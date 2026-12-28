module

public import Erdos1122.Final

/-! # Theorems E and F: uniform density and the descent trichotomy -/

@[expose] public section

namespace Erdos1122.TheoremE

open Finset Real Filter Topology Statements
open TheoremA (bigDescentCount)

set_option autoImplicit false
noncomputable section

attribute [local instance] Classical.propDecidable

private theorem large_descent_variation_bound (f : ℕ → ℝ) (X K s c a δ : ℝ)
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
  have hesum : (∑ n ∈ range (⌊X⌋₊ + 1), e n) = e 0 + ∑ n ∈ Ioc 0 ⌊X⌋₊, e n := by
    rw [hrange, sum_insert (by simp)]
  rw [hesum, he, show e 0 = 2 * K by simp [e]] at hv
  have hfloor := mul_le_mul_of_nonneg_right (Nat.floor_le hX) hsδ
  change (∑ n ∈ range (⌊X⌋₊ + 1), |Y (n + 1) - Y n|) ≤ _
  linarith only [hv, hfloor]

private theorem observable_window_eventually_lt {f : ℕ → ℝ} {M : ℝ}
    (N : NormalizedFamily f M) {K δ η : ℝ} {H : ℕ}
    (hK : 0 < K) (hH : 0 < H) (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, N.observableWindowMoment K H X <
      8 * K ^ 2 * (H : ℝ) * ((bigDescentCount f δ X : ℝ) / X) + η := by
  let B : ℝ → ℝ := fun X =>
    6 * K / X + 2 * (δ / N.scale X) + 2 * |N.slope X| * (log ((⌊X⌋₊ : ℝ) + 1) / X)
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa [B] using ((tendsto_id.const_div_atTop (6 * K)).add
      ((N.scale_tendsto.const_div_atTop δ).const_mul 2)).add
      ((N.slope_tendsto.abs.const_mul 2).mul log_floor_ratio_tendsto_zero)
  have hKH : 0 < 2 * K * (H : ℝ) := by positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (H : ℝ),
    hB.eventually (eventually_lt_nhds (div_pos hη hKH))] with X hX hHX hBX
  have hv := div_le_div_of_nonneg_right
    (large_descent_variation_bound f X K (N.scale X) (N.slope X) (N.offset X) δ
      hX.le hK.le (N.scale_pos X) hδ.le) hX.le
  have he : (6 * K + 4 * K * (bigDescentCount f δ X : ℝ) + 2 * (δ / N.scale X) * X +
      2 * |N.slope X| * log ((⌊X⌋₊ : ℝ) + 1)) / X =
      4 * K * ((bigDescentCount f δ X : ℝ) / X) + B X := by
    dsimp [B]
    rw [add_div, add_div, add_div, mul_div_cancel_right₀ _ hX.ne']
    ring
  rw [he] at hv
  have hHN : H ≤ ⌊X⌋₊ := (Nat.le_floor_iff hX.le).2 hHX
  have hIdx : ⌊X⌋₊ + 1 - H + H = ⌊X⌋₊ + 1 := by omega
  have hh := sum_square_backward_discrepancy_le (N.observable K X) (⌊X⌋₊ + 1 - H) H hH K hK.le
    (fun _ _ => abs_clip_le hK.le _)
  rw [hIdx] at hh
  calc
    N.observableWindowMoment K H X ≤
        2 * K * (H : ℝ) * (totalVariation (N.observable K X) (⌊X⌋₊ + 1) / X) := by
      unfold NormalizedFamily.observableWindowMoment
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
      exact (div_le_div_of_nonneg_right hh hX.le).trans_eq (by ring)
    _ ≤ 2 * K * (H : ℝ) * (4 * K * ((bigDescentCount f δ X : ℝ) / X) + B X) :=
      mul_le_mul_of_nonneg_left hv hKH.le
    _ = 8 * K ^ 2 * (H : ℝ) * ((bigDescentCount f δ X : ℝ) / X) + B X * (2 * K * (H : ℝ)) := by
      ring
    _ < _ := add_lt_add_right ((lt_div_iff₀ hKH).1 hBX) _

/-- The uniform lower bound for large descents in the nonsummable case.
The constant is fixed before the additive function and the positive descent size. -/
theorem theoremE_of_meanSquare (hS : ShortIntervalMeanSquare) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ f : ℕ → ℝ, Statements.IsAdditive f →
      (∀ c : ℝ, ¬ Statements.TruncatedPrimeSummable f c) →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℝ in Filter.atTop, ε₀ * X < (TheoremA.bigDescentCount f δ X : ℝ) := by
  obtain ⟨c₀, C₀, hc₀, _, hlower⟩ := Final.projectionInput
  obtain ⟨C₁, _, hupper⟩ := clipped_comparison TK.estimate55_elementary
  obtain ⟨K, M, hK, hMpos, hquarter, hstrict⟩ := choose_constants c₀ C₀ (8 * C₁) hc₀
  have hKpos : 0 < K := zero_lt_one.trans hK
  let L := c₀ * M - C₀ * K ^ 2 * M ^ 2
  let D := C₁ * (M / K ^ 2 + M ^ 2 * log (2 / M) + K ^ 2 * M ^ 2)
  have hgap : 8 * D < L := calc
    _ = (8 * C₁) * M / K ^ 2 + (8 * C₁) * M ^ 2 * log (2 / M) + (8 * C₁) * K ^ 2 * M ^ 2 := by
      dsimp [D]
      ring
    _ < _ := hstrict
  let η := (L - 8 * D) / 32
  have hη : 0 < η := div_pos (sub_pos.2 hgap) (by norm_num)
  have hmargin : 8 * D + 25 * η < L - η := by
    dsimp only [η]
    linarith only [hgap]
  obtain ⟨C, _, hC⟩ := short_interval_second_moment_uniform_of_meanSquare hS K (K ^ 2 * M)
    hKpos.le (by positivity)
  obtain ⟨H, hH, huniform⟩ := (hC η hη).exists
  have hHpos : 0 < H := by omega
  have hscale : 0 < 8 * K ^ 2 * (H : ℝ) := by positivity
  let ε₀ := η / (8 * K ^ 2 * (H : ℝ))
  refine ⟨ε₀, div_pos hη hscale, ?_⟩
  intro f hf hns δ hδ
  obtain ⟨N⟩ := Final.normalizationInput f hf hns M hMpos
  obtain ⟨h4, hshortBound, hshort⟩ := huniform (N.comparison K)
    (N.comparison_stronglyAdditive K) (N.comparison_coeff K hKpos.le) (N.comparison_mass K hK.le)
  obtain ⟨hdiscBound, hdisc⟩ := hupper f hf K M hK hMpos hquarter N
  have hlower' : L ≤ liminf (N.variance K) atTop := (hlower f hf K M hK hMpos hquarter N).2
  have hbelow : IsBoundedUnder (· ≥ ·) atTop (N.variance K) := by
    refine ⟨0, ?_⟩
    change ∀ᶠ X : ℝ in atTop, 0 ≤ N.variance K X
    exact Eventually.of_forall (fun X => initialMean_square_nonneg _ X)
  have hlowerEv := eventually_lt_of_lt_liminf ((sub_lt_self L hη).trans_le hlower') hbelow
  have hdiscEv := eventually_lt_of_limsup_lt (hdisc.trans_lt (lt_add_of_pos_right D hη)) hdiscBound
  have hshortEv := eventually_lt_of_limsup_lt (hshort.trans_lt (by linarith : η < 2 * η)) hshortBound
  have hprefix : Tendsto (fun X : ℝ => sqrt (((H : ℝ) / X) * C)) atTop (𝓝 0) := by
    simpa only [zero_mul, sqrt_zero, id_eq] using ((tendsto_id.const_div_atTop (H : ℝ)).mul_const C).sqrt
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (H : ℝ), h4, hlowerEv,
    hdiscEv, hshortEv, hprefix.eventually (eventually_lt_nhds hη),
    observable_window_eventually_lt N hKpos hHpos hδ hη] with X hX hHX h4X hLX hDX hSX hPX hWX
  by_contra hcount
  have hscaledCount : 8 * K ^ 2 * (H : ℝ) * ((bigDescentCount f δ X : ℝ) / X) ≤ η := calc
    _ ≤ 8 * K ^ 2 * (H : ℝ) * ε₀ :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hX).2 (le_of_not_gt hcount)) hscale.le
    _ = η := (mul_comm _ _).trans (div_mul_cancel₀ _ hscale.ne')
  have hc := window_variance_full (N.comparison K X) (N.observable K X) (N.offset X) X C H hHpos hX hHX h4X
  change N.variance K X ≤ 8 * N.discrepancy K X + 4 * N.observableWindowMoment K H X +
    4 * shortIntervalMoment H (N.comparison K X) X 2 + sqrt (((H : ℝ) / X) * C) at hc
  linarith only [hLX, hDX, hSX, hPX, hWX, hscaledCount, hc, hmargin]

/-- Theorem E from Mangerel's Theorem 1.1. -/
theorem theoremE (hM : Statements.Mangerel) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ f : ℕ → ℝ, Statements.IsAdditive f →
      (∀ c : ℝ, ¬ Statements.TruncatedPrimeSummable f c) →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℝ in Filter.atTop, ε₀ * X < (TheoremA.bigDescentCount f δ X : ℝ) :=
  theoremE_of_meanSquare (shortIntervalMeanSquare_of_mangerel hM)

/-- Logarithmic functions belong to the summable regime, so case (i) of the
trichotomy is incompatible with case (iii). -/
theorem truncatedPrimeSummable_of_logarithmic {f : ℕ → ℝ} {c : ℝ}
    (hlog : ∀ n : ℕ, 0 < n → f n = c * Real.log n) : TruncatedPrimeSummable f c := by
  have he (p : {p : ℕ // p.Prime}) : f p.val = c * Real.log p.val := hlog p.val p.property.pos
  simp [TruncatedPrimeSummable, he]

private theorem positive_descent_density_of_summable {f : ℕ → ℝ} {c : ℝ} (hf : IsAdditive f)
    (hs : TruncatedPrimeSummable f c)
    (hno : ¬ (∃ d : ℝ, 0 ≤ d ∧ ∀ n : ℕ, 0 < n → f n = d * Real.log n)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℝ in atTop, ε * X ≤ (decreaseCount f X : ℝ) := by
  by_cases hlog : ∀ n : ℕ, 0 < n → f n = c * Real.log n
  · have hc : c < 0 := lt_of_not_ge (fun hn => hno ⟨c, hn, hlog⟩)
    have hfull (X : ℝ) : decreaseCount f X = ⌊X⌋₊ := by
      unfold decreaseCount
      rw [filter_eq_self.2 (fun n hn => ?_)]
      · simp
      · have hn0 := (mem_Ioc.1 hn).1
        rw [hlog (n + 1) (by omega), hlog n hn0]
        exact mul_lt_mul_of_neg_left
          (log_lt_log (by exact_mod_cast hn0) (by exact_mod_cast Nat.lt_succ_self n)) hc
    refine ⟨1 / 2, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
    rw [hfull]
    linarith only [Nat.lt_floor_add_one X, hX]
  · have hbig : ∃ η : ℝ, 0 < η ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ᶠ X : ℝ in atTop, ε * X < (bigDescentCount f η X : ℝ) := by
      by_contra hn
      apply hlog
      apply Rigidity.rigidity_of_summable f hf c hs
      intro η hη ε hε
      change ∃ᶠ X : ℝ in atTop, (bigDescentCount f η X : ℝ) ≤ ε * X
      by_contra hfreq
      exact hn ⟨η, hη, ε, hε, (not_frequently.1 hfreq).mono fun _ h => lt_of_not_ge h⟩
    obtain ⟨η, hη, ε, hε, hev⟩ := hbig
    refine ⟨ε, hε, hev.mono fun X hX => hX.le.trans ?_⟩
    apply Nat.cast_le.2 (card_le_card ?_)
    intro n hn
    obtain ⟨hnX, hnd⟩ := mem_filter.1 hn
    exact mem_filter.2 ⟨hnX, by linarith only [hnd, hη]⟩

/-- The trichotomy uses ordinary descents in case (ii): a negative multiple of
`log` descends everywhere but need not have many descents of a fixed positive size. -/
theorem theoremF_of_meanSquare (hS : ShortIntervalMeanSquare) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ f : ℕ → ℝ, Statements.IsAdditive f →
      (∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n → f n = c * Real.log n) ∨
      ((∃ c : ℝ, Statements.TruncatedPrimeSummable f c) ∧
        ¬ (∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n → f n = c * Real.log n) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℝ in Filter.atTop, ε * X ≤ (Statements.decreaseCount f X : ℝ)) ∨
      ((∀ c : ℝ, ¬ Statements.TruncatedPrimeSummable f c) ∧ ∀ δ : ℝ, 0 < δ →
        ∀ᶠ X : ℝ in Filter.atTop, ε₀ * X < (TheoremA.bigDescentCount f δ X : ℝ)) := by
  obtain ⟨ε₀, hε₀, hE⟩ := theoremE_of_meanSquare hS
  refine ⟨ε₀, hε₀, fun f hf => ?_⟩
  by_cases hlog : ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n → f n = c * Real.log n
  · exact Or.inl hlog
  by_cases hs : ∃ c : ℝ, TruncatedPrimeSummable f c
  · obtain ⟨c, hc⟩ := hs
    exact Or.inr (Or.inl ⟨⟨c, hc⟩, hlog, positive_descent_density_of_summable hf hc hlog⟩)
  · have hns (c : ℝ) : ¬ TruncatedPrimeSummable f c := fun hc => hs ⟨c, hc⟩
    exact Or.inr (Or.inr ⟨hns, hE f hf hns⟩)

/-- Theorem F from Mangerel's Theorem 1.1. -/
theorem theoremF (hM : Statements.Mangerel) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ f : ℕ → ℝ, Statements.IsAdditive f →
      (∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n → f n = c * Real.log n) ∨
      ((∃ c : ℝ, Statements.TruncatedPrimeSummable f c) ∧
        ¬ (∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n → f n = c * Real.log n) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℝ in Filter.atTop, ε * X ≤ (Statements.decreaseCount f X : ℝ)) ∨
      ((∀ c : ℝ, ¬ Statements.TruncatedPrimeSummable f c) ∧ ∀ δ : ℝ, 0 < δ →
        ∀ᶠ X : ℝ in Filter.atTop, ε₀ * X < (TheoremA.bigDescentCount f δ X : ℝ)) :=
  theoremF_of_meanSquare (shortIntervalMeanSquare_of_mangerel hM)

end

end Erdos1122.TheoremE
