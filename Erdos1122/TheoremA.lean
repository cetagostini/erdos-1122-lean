module

public import Erdos1122.MeanSquareHypothesis
public import Erdos1122.WindowAssembly
public import Erdos1122.HildebrandStatements

/-! # Theorem A: additive functions with few large descents

The window length is fixed before choosing arbitrarily large cutoffs with few
large descents. The variance lower bound holds eventually, so it applies at
these same cutoffs without a natural-density-zero hypothesis.
-/

@[expose] public section

namespace Erdos1122.TheoremA

open Finset Real Filter Topology

set_option autoImplicit false
noncomputable section

attribute [local instance] Classical.propDecidable

/-- Number of descents of size `> δ` up to `X`. -/
def bigDescentCount (f : ℕ → ℝ) (δ X : ℝ) : ℕ := #{n ∈ Finset.Ioc 0 ⌊X⌋₊ | f (n + 1) < f n - δ}

def RigidityInput : Prop := ∀ f : ℕ → ℝ, Statements.IsAdditive f → ∀ c : ℝ,
  Statements.TruncatedPrimeSummable f c →
  (∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℝ in Filter.atTop,
    (bigDescentCount f η X : ℝ) ≤ ε * X) →
  ∀ n : ℕ, 0 < n → f n = c * Real.log n

def NormalizationInput : Prop := ∀ f : ℕ → ℝ, Statements.IsAdditive f →
  (∀ c : ℝ, ¬ Statements.TruncatedPrimeSummable f c) → ∀ M : ℝ, 0 < M → Nonempty (NormalizedFamily f M)

def ProjectionInput : Prop := ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 ≤ C₀ ∧
  ∀ f : ℕ → ℝ, Statements.IsAdditive f → ∀ K M : ℝ, 1 < K → 0 < M → M < 1 / 4 →
    ∀ N : NormalizedFamily f M,
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (N.variance K) ∧
      c₀ * M - C₀ * K ^ 2 * M ^ 2 ≤ Filter.liminf (N.variance K) Filter.atTop

/-- Outside the large descents, clipping costs at most `δ / s` extra per step. -/
private theorem observable_variation_bound (f : ℕ → ℝ) (X K s c a δ : ℝ)
    (hX : 0 ≤ X) (hK : 0 ≤ K) (hs : 0 < s) (hδ : 0 ≤ δ) :
    totalVariation (fun n => clip K (f n / s - c * log n - a)) (⌊X⌋₊ + 1) ≤
      6 * K + 4 * K * (bigDescentCount f δ X : ℝ) + 2 * (δ / s) * X +
        2 * |c| * log ((⌊X⌋₊ : ℝ) + 1) := by
  let Y := fun n => clip K (f n / s - c * log n - a)
  let e := fun n => if n = 0 then 2 * K else
    2 * K * (if f (n + 1) < f n - δ then 1 else 0) + δ / s +
      |c| * (log ((n : ℝ) + 1) - log n)
  have hsδ : 0 ≤ δ / s := div_nonneg hδ hs.le
  have hy (n : ℕ) : |Y n| ≤ K := abs_clip_le hK _
  have hdrop (n : ℕ) : Y n - Y (n + 1) ≤ 2 * K := by
    linarith only [(abs_le.1 (hy n)).2, (abs_le.1 (hy (n + 1))).1]
  have hneg (n : ℕ) (_hn : n < ⌊X⌋₊ + 1) : max (Y n - Y (n + 1)) 0 ≤ e n := by
    by_cases hn : n = 0
    · simpa only [e, ite_eq_left hn] using max_le (hdrop n) (show 0 ≤ 2 * K by positivity)
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hlog : 0 ≤ log ((n : ℝ) + 1) - log n :=
        sub_nonneg.2 (log_le_log hn0 (by linarith))
      have hc0 := mul_nonneg (abs_nonneg c) hlog
      dsimp only [e]
      rw [ite_eq_right hn]
      by_cases hd : f (n + 1) < f n - δ
      · rw [ite_eq_left hd, mul_one]
        exact (max_le (hdrop n) (show 0 ≤ 2 * K by positivity)).trans (by linarith)
      · rw [ite_eq_right hd, mul_zero, zero_add]
        apply clip_negative_increment_le _ _ _ _ (add_nonneg hsδ hc0)
        have hf := div_le_div_of_nonneg_right (le_of_not_gt hd) hs.le
        have hc := mul_le_mul_of_nonneg_right (le_abs_self c) hlog
        rw [sub_div] at hf
        simp only [Nat.cast_add, Nat.cast_one]
        nlinarith only [hf, hc]
  have hv := total_variation_le Y e (⌊X⌋₊ + 1) K (hy 0) (hy _) hneg
  have hrange : range (⌊X⌋₊ + 1) = insert 0 (Ioc 0 ⌊X⌋₊) := by
    ext n
    simp only [mem_range, mem_insert, mem_Ioc]
    omega
  have he : (∑ n ∈ Ioc 0 ⌊X⌋₊, e n) =
      2 * K * (bigDescentCount f δ X : ℝ) + (⌊X⌋₊ : ℝ) * (δ / s) +
        |c| * log ((⌊X⌋₊ : ℝ) + 1) := by
    calc
      _ = ∑ n ∈ Ioc 0 ⌊X⌋₊,
          (2 * K * (if f (n + 1) < f n - δ then 1 else 0) + δ / s +
            |c| * (log ((n : ℝ) + 1) - log n)) := by
        apply sum_congr rfl
        intro n hn
        simp only [e, ite_eq_right (mem_Ioc.1 hn).1.ne']
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_log_increment]
        simp [bigDescentCount]
  have hesum : (∑ n ∈ range (⌊X⌋₊ + 1), e n) =
      2 * K + (2 * K * (bigDescentCount f δ X : ℝ) + (⌊X⌋₊ : ℝ) * (δ / s) +
        |c| * log ((⌊X⌋₊ : ℝ) + 1)) := by
    rw [hrange, sum_insert (by simp), he, show e 0 = 2 * K by simp [e]]
  rw [hesum] at hv
  have hfloor := mul_le_mul_of_nonneg_right (Nat.floor_le hX) hsδ
  change (∑ n ∈ range (⌊X⌋₊ + 1), |Y (n + 1) - Y n|) ≤ _
  linarith only [hv, hfloor]

private theorem frequently_observable_variation_lt {f : ℕ → ℝ} {M : ℝ}
    (N : NormalizedFamily f M) {K δ η : ℝ} (hK : 0 < K) (hδ : 0 < δ) (hη : 0 < η)
    (hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℝ in atTop, (bigDescentCount f δ X : ℝ) ≤ ε * X) :
    ∃ᶠ X : ℝ in atTop, totalVariation (N.observable K X) (⌊X⌋₊ + 1) / X < η := by
  let B : ℝ → ℝ := fun X =>
    6 * K / X + 2 * (δ / N.scale X) + 2 * |N.slope X| * (log ((⌊X⌋₊ : ℝ) + 1) / X)
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa [B] using ((tendsto_id.const_div_atTop (6 * K)).add
      ((N.scale_tendsto.const_div_atTop δ).const_mul 2)).add
      ((N.slope_tendsto.abs.const_mul 2).mul log_floor_ratio_tendsto_zero)
  apply (hfreq (η / (8 * K)) (by positivity)).mp
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hB.eventually (eventually_lt_nhds (show 0 < η / 2 by positivity))] with X hX hBX hd
  have hv := div_le_div_of_nonneg_right
    (observable_variation_bound f X K (N.scale X) (N.slope X) (N.offset X) δ
      hX.le hK.le (N.scale_pos X) hδ.le) hX.le
  have he : (6 * K + 4 * K * (bigDescentCount f δ X : ℝ) + 2 * (δ / N.scale X) * X +
      2 * |N.slope X| * log ((⌊X⌋₊ : ℝ) + 1)) / X =
      4 * K * ((bigDescentCount f δ X : ℝ) / X) + B X := by
    dsimp [B]
    rw [add_div, add_div, add_div, mul_div_cancel_right₀ _ hX.ne']
    ring
  rw [he] at hv
  have hcount : 4 * K * ((bigDescentCount f δ X : ℝ) / X) ≤ η / 2 := by
    calc
      _ ≤ 4 * K * (η / (8 * K)) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hX).2 hd) (by positivity)
      _ = _ := by field_simp [hK.ne']; ring
  exact hv.trans_lt (by linarith only [hcount, hBX])

private theorem observable_window_le {f : ℕ → ℝ} {M : ℝ} (N : NormalizedFamily f M)
    {K X : ℝ} {H : ℕ} (hK : 0 ≤ K) (hH : 0 < H) (hX : 0 < X) (hHX : (H : ℝ) ≤ X) :
    N.observableWindowMoment K H X ≤
      2 * K * (H : ℝ) * (totalVariation (N.observable K X) (⌊X⌋₊ + 1) / X) := by
  have hHN : H ≤ ⌊X⌋₊ := (Nat.le_floor_iff hX.le).2 hHX
  have he : ⌊X⌋₊ + 1 - H + H = ⌊X⌋₊ + 1 := by omega
  have hh := sum_square_backward_discrepancy_le (N.observable K X) (⌊X⌋₊ + 1 - H) H hH K hK
    (fun _ _ => abs_clip_le hK _)
  rw [he] at hh
  unfold NormalizedFamily.observableWindowMoment
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  exact (div_le_div_of_nonneg_right hh hX.le).trans_eq (by ring)

private theorem frequently_observable_window_lt {f : ℕ → ℝ} {M : ℝ}
    (N : NormalizedFamily f M) {K δ η : ℝ} {H : ℕ}
    (hK : 0 < K) (hH : 0 < H) (hδ : 0 < δ) (hη : 0 < η)
    (hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℝ in atTop, (bigDescentCount f δ X : ℝ) ≤ ε * X) :
    ∃ᶠ X : ℝ in atTop, N.observableWindowMoment K H X < η := by
  have hA : 0 < 2 * K * (H : ℝ) := by positivity
  apply (frequently_observable_variation_lt N hK hδ
    (div_pos hη hA) hfreq).mp
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (H : ℝ)] with X hX hHX hv
  exact (observable_window_le N hK.le hH hX hHX).trans_lt (by
    simpa only [mul_comm (2 * K * (H : ℝ))] using (lt_div_iff₀ hA).1 hv)

private theorem frequently_variance_lt (hS : ShortIntervalMeanSquare)
    {f : ℕ → ℝ} {K M δ η : ℝ} (N : NormalizedFamily f M)
    (hK : 1 < K) (hMpos : 0 < M) (hδ : 0 < δ) (hη : 0 < η)
    (hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℝ in atTop, (bigDescentCount f δ X : ℝ) ≤ ε * X)
    (hdiscrep : IsBoundedUnder (· ≤ ·) atTop (N.discrepancy K)) :
    ∃ᶠ X : ℝ in atTop, N.variance K X < 8 * limsup (N.discrepancy K) atTop + η := by
  have hK0 : 0 < K := zero_lt_one.trans hK
  have hε : 0 < η / 17 := by positivity
  have hshort := N.comparison_short_intervals_of_meanSquare hS K hK hMpos
  obtain ⟨H, hH, hshortH⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hshort.eventually (eventually_lt_nhds hε))).exists
  obtain ⟨C, _hC, hfourth⟩ := stronglyAdditive_fourth_moment K (K ^ 2 * M) hK0.le (by positivity)
  have h4 : ∀ᶠ X in atTop, Statements.initialMean
      (fun n => (N.comparison K X n - primeCenter (N.comparison K X) X) ^ 4) X ≤ C := by
    filter_upwards [N.comparison_mass K hK.le, eventually_ge_atTop (2 : ℝ)] with X hm hX
    exact hfourth _ (N.comparison_stronglyAdditive K X) X hX
      (fun p hp => N.comparison_coeff K hK0.le X p (Nat.prime_of_mem_primesLE hp)) hm
  have hshortBound : IsBoundedUnder (· ≤ ·) atTop
      (fun X : ℝ => shortIntervalMoment H (N.comparison K X) X 2) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
    refine ⟨C + 1, ?_⟩
    change ∀ᶠ X in atTop, shortIntervalMoment (j + 1) (N.comparison K X) X 2 ≤ C + 1
    filter_upwards [h4, eventually_gt_atTop (0 : ℝ)] with X hh hX
    exact shortInterval_second_bound j _ X C hX (shortInterval_fourth_bound j _ X C hX hh)
  have hprefix : Tendsto (fun X : ℝ => sqrt (((H : ℝ) / X) * C)) atTop (𝓝 0) := by
    simpa only [zero_mul, sqrt_zero, id_eq] using ((tendsto_id.const_div_atTop (H : ℝ)).mul_const C).sqrt
  have herr := eventually_lt_of_limsup_lt
    (show limsup (N.discrepancy K) atTop < limsup (N.discrepancy K) atTop + η / 17 by linarith) hdiscrep
  apply (frequently_observable_window_lt N hK0 hH hδ hε hfreq).mp
  filter_upwards [h4, eventually_ge_atTop (H : ℝ), eventually_gt_atTop (0 : ℝ), herr,
    eventually_lt_of_limsup_lt hshortH hshortBound, hprefix.eventually (eventually_lt_nhds hε)]
    with X h4X hHX hX hEX hSX hBX hWX
  have hc := window_variance_full (N.comparison K X) (N.observable K X) (N.offset X) X C H hH hX hHX h4X
  change N.variance K X ≤ 8 * N.discrepancy K X + 4 * N.observableWindowMoment K H X +
    4 * shortIntervalMoment H (N.comparison K X) X 2 + sqrt (((H : ℝ) / X) * C) at hc
  linarith only [hc, hEX, hWX, hSX, hBX]

/-- Proposition D (one `δ`, lower density). -/
theorem summable_of_bigDescents (hS : ShortIntervalMeanSquare) (hN : NormalizationInput)
    (hP : ProjectionInput) (hE : Statements.Estimate55)
    (f : ℕ → ℝ) (hf : Statements.IsAdditive f) (δ : ℝ) (hδ : 0 < δ)
    (hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℝ in Filter.atTop, (bigDescentCount f δ X : ℝ) ≤ ε * X) :
    ∃ c : ℝ, Statements.TruncatedPrimeSummable f c := by
  by_contra hno
  obtain ⟨c₀, C₀, hc₀, _hC₀, hlower⟩ := hP
  obtain ⟨C, _hC, hupper⟩ := clipped_comparison hE
  obtain ⟨K, M, hK, hMpos, hquarter, hstrict⟩ := choose_constants c₀ C₀ (8 * C) hc₀
  obtain ⟨N⟩ := hN f hf (fun c hc => hno ⟨c, hc⟩) M hMpos
  have hlow := (hlower f hf K M hK hMpos hquarter N).2
  obtain ⟨herrBound, herr⟩ := hupper f hf K M hK hMpos hquarter N
  let L := c₀ * M - C₀ * K ^ 2 * M ^ 2
  let U := 8 * limsup (N.discrepancy K) atTop
  have hgap : U < L := calc
    _ ≤ 8 * (C * (M / K ^ 2 + M ^ 2 * log (2 / M) + K ^ 2 * M ^ 2)) :=
      mul_le_mul_of_nonneg_left herr (by norm_num)
    _ = (8 * C) * M / K ^ 2 + (8 * C) * M ^ 2 * log (2 / M) + (8 * C) * K ^ 2 * M ^ 2 := by ring
    _ < _ := hstrict
  have hbelow : IsBoundedUnder (· ≥ ·) atTop (N.variance K) := by
    refine ⟨0, ?_⟩
    change ∀ᶠ X : ℝ in atTop, 0 ≤ N.variance K X
    exact Eventually.of_forall (fun X => initialMean_square_nonneg _ X)
  have hmid : U + (L - U) / 2 < liminf (N.variance K) atTop :=
    (show U + (L - U) / 2 < L by linarith).trans_le hlow
  have hlarge := eventually_lt_of_lt_liminf hmid hbelow
  have hsmall := frequently_variance_lt hS N hK hMpos hδ
    (show 0 < (L - U) / 2 by linarith) hfreq herrBound
  obtain ⟨X, hsmallX, hlargeX⟩ := (hsmall.and_eventually hlarge).exists
  exact (not_lt_of_ge hsmallX.le) hlargeX

/-- Theorem A, (2) → (1). -/
theorem theoremA (hS : ShortIntervalMeanSquare) (hN : NormalizationInput) (hP : ProjectionInput)
    (hE : Statements.Estimate55) (hR : RigidityInput) (f : ℕ → ℝ) (hf : Statements.IsAdditive f)
    (h : ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℝ in Filter.atTop,
      (bigDescentCount f δ X : ℝ) ≤ ε * X) :
    ∃ c : ℝ, ∀ n : ℕ, 0 < n → f n = c * Real.log n := by
  obtain ⟨c, hc⟩ := summable_of_bigDescents hS hN hP hE f hf 1 zero_lt_one (h 1 zero_lt_one)
  exact ⟨c, hR f hf c hc h⟩

/-- Theorem A, last clause: lower density zero of all descents gives `c ≥ 0`. -/
theorem theoremA_nonneg (hS : ShortIntervalMeanSquare) (hN : NormalizationInput) (hP : ProjectionInput)
    (hE : Statements.Estimate55) (hR : RigidityInput) (f : ℕ → ℝ) (hf : Statements.IsAdditive f)
    (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℝ in Filter.atTop, (Statements.decreaseCount f X : ℝ) ≤ ε * X) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n → f n = c * Real.log n := by
  have hbig (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) :
      ∃ᶠ X : ℝ in atTop, (bigDescentCount f δ X : ℝ) ≤ ε * X := by
    apply (h ε hε).mono
    intro X hX
    apply le_trans _ hX
    apply Nat.cast_le.2 (card_le_card ?_)
    intro n hn
    obtain ⟨hnX, hnd⟩ := mem_filter.1 hn
    exact mem_filter.2 ⟨hnX, by linarith⟩
  obtain ⟨c, hc⟩ := theoremA hS hN hP hE hR f hf hbig
  refine ⟨c, ?_, hc⟩
  by_contra hneg
  have hd (n : ℕ) (hn : 0 < n) : f (n + 1) < f n := by
    rw [hc (n + 1) (by omega), hc n hn]
    apply mul_lt_mul_of_neg_left _ (lt_of_not_ge hneg)
    exact log_lt_log (by exact_mod_cast hn) (by exact_mod_cast Nat.lt_succ_self n)
  have hfull (X : ℝ) : Statements.decreaseCount f X = ⌊X⌋₊ := by
    unfold Statements.decreaseCount
    rw [filter_eq_self.2 (fun n hn => hd n (mem_Ioc.1 hn).1)]
    simp
  obtain ⟨X, hsmall, hX⟩ := ((h (1 / 2) (by norm_num)).and_eventually (eventually_ge_atTop (2 : ℝ))).exists
  rw [hfull] at hsmall
  linarith [Nat.lt_floor_add_one X]

/-- Corollary C (Hildebrand's theorem) from the same inputs, in the archive's form. -/
theorem hildebrandCorollary_of_inputs (hS : ShortIntervalMeanSquare) (hN : NormalizationInput)
    (hP : ProjectionInput) (hE : Statements.Estimate55) (hR : RigidityInput) :
    Statements.HildebrandCorollary := by
  intro f hf hdens
  obtain ⟨S, hcomplement, hconv⟩ := hdens
  apply theoremA hS hN hP hE hR f hf
  intro δ hδ ε hε
  obtain ⟨N, hNcut⟩ := eventually_atTop.1
    (eventually_inf_principal.1 (hconv.eventually (eventually_gt_nhds (neg_lt_zero.mpr hδ))))
  have hhalf : 0 < ε / 2 := by positivity
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0 : ℝ), hcomplement.eventually (eventually_le_nhds hhalf),
    (tendsto_id.const_div_atTop (N : ℝ)).eventually (eventually_le_nhds hhalf)] with X hX hSX hNX
  let T := (Ioc 0 ⌊X⌋₊).filter (fun n => n ∉ S)
  have hsub : (Ioc 0 ⌊X⌋₊).filter (fun n => f (n + 1) < f n - δ) ⊆ T ∪ Ioc 0 N := by
    intro n hn
    obtain ⟨hnX, hnd⟩ := mem_filter.1 hn
    by_cases hnS : n ∈ S
    · have hnN : n < N := by
        by_contra! h_ge
        have hclose : -δ < f (n + 1) - f n := hNcut n h_ge hnS
        linarith
      exact mem_union.2 (.inr (mem_Ioc.2 ⟨(mem_Ioc.1 hnX).1, hnN.le⟩))
    · exact mem_union.2 (.inl (mem_filter.2 ⟨hnX, hnS⟩))
  have hcount : (bigDescentCount f δ X : ℝ) ≤ (#T : ℝ) + N := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.2 ((card_le_card hsub).trans (by simpa using card_union_le T (Ioc 0 N)))
  have hratio := div_le_div_of_nonneg_right hcount hX.le
  rw [add_div] at hratio
  change (#T : ℝ) / X ≤ ε / 2 at hSX
  change (N : ℝ) / X ≤ ε / 2 at hNX
  exact (div_le_iff₀ hX).1 (by linarith only [hratio, hSX, hNX])

end

end Erdos1122.TheoremA
