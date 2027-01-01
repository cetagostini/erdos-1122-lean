module

public import Erdos1122.Descent.Setup

/-! # Variation, prime-power comparison, and transport of the observable -/

@[expose] public section

namespace Erdos1122.Descent

open Finset Filter Real Topology Statements

set_option autoImplicit false
noncomputable section

variable {f : ℕ → ℝ} {M K : ℝ}

/-- The sublinear variation bound also holds at moving integer cutoffs and offsets. -/
theorem obs_tv (N : NormalizedFamily f M) (hK : 1 < K) (Y : ℕ → ℕ) (a : ℕ → ℝ)
    (hY : Tendsto Y atTop atTop) (hs : Sparse f) :
    Tendsto (fun i => totalVariation (obs N K i (a i)) (Y i + 1) / (Y i : ℝ))
      atTop (𝓝 0) := by
  have hcast : Tendsto (fun i : ℕ => (i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hYR := hcast.comp hY
  have hsR := hs.comp hYR
  have hlog := log_floor_ratio_tendsto_zero.comp hYR
  have hnorm := (N.slope_tendsto.comp hcast).abs.const_mul 2
  have hb : Tendsto (fun i => (6 * K + 4 * K * (decreaseCount f (Y i) : ℝ) +
      2 * |N.slope i| * log ((Y i : ℝ) + 1)) / (Y i : ℝ)) atTop (𝓝 0) := by
    have hc := ((hYR.const_div_atTop (6 * K)).add (hsR.const_mul (4 * K))).add (hnorm.mul hlog)
    simpa [Function.comp_def, add_div, mul_div_assoc] using hc
  apply squeeze_zero' (Eventually.of_forall fun i =>
    div_nonneg (totalVariation_nonneg _ _) (Nat.cast_nonneg (Y i))) _ hb
  refine Eventually.of_forall fun i => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (Y i))
  have he : obs N K i (a i) = fun n => clip K (f n / N.scale i - N.slope i * log n - a i) := by
    funext n
    rw [obs, NormalizedFamily.residual]
  have hK0 : 0 ≤ K := by linarith
  rw [he]
  simpa only [Nat.floor_natCast] using
    observable_variation_bound f (Y i) K (N.scale i) (N.slope i) (a i) hK0 (N.scale_pos i)

/-- Removing higher prime powers in the clipped observable costs a vanishing
mean-square error, with normalization and averaging cutoffs allowed to differ. -/
theorem obs_error (N : NormalizedFamily f M) (hK : 1 < K) (Y : ℕ → ℕ) (a : ℕ → ℝ)
    (hY : Tendsto Y atTop atTop) (hf : IsAdditive f) :
    Tendsto (fun i => avg (Y i) (fun n =>
      (obs N K i (a i) n - clip K ((∑ p ∈ n.primeFactors, N.residual i p) - a i)) ^ 2))
      atTop (𝓝 0) := by
  classical
  -- Adapted from `higher_power_clipped_mean_tendsto` in `HigherPowerComparison.lean`.
  let g := fun i n => obs N K i (a i) n - clip K ((∑ p ∈ n.primeFactors, N.residual i p) - a i)
  have hK0 : 0 < K := by linarith
  have hg (i n : ℕ) : |g i n| ≤ 2 * K := by
    dsimp only [g, obs]
    exact (abs_sub _ _).trans
      (by linarith only [abs_clip_le hK0.le (N.residual i n - a i),
        abs_clip_le hK0.le ((∑ p ∈ n.primeFactors, N.residual i p) - a i)])
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨F, hF⟩ := higher_power_small_tail (ε / (8 * K ^ 2)) (by positivity)
  let T : ℝ := ∑' q : {q : ℕ × ℕ // q.1.Prime ∧ 2 ≤ q.2 ∧ q ∉ F},
    1 / ((q.val.1 : ℝ) ^ q.val.2)
  let B := fun i : ℕ => ∑ q ∈ F,
    |(f (q.1 ^ q.2) - f q.1) / N.scale i - N.slope i * ((q.2 : ℝ) - 1) * log q.1|
  have hcast : Tendsto (fun i : ℕ => (i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := N.scale_tendsto.comp hcast
  have hc := N.slope_tendsto.comp hcast
  have hB : Tendsto B atTop (𝓝 0) := by
    have hh := tendsto_finsetSum F (fun q _ =>
      ((hs.const_div_atTop (f (q.1 ^ q.2) - f q.1)).sub
        ((hc.mul_const ((q.2 : ℝ) - 1)).mul_const (log q.1))).abs)
    simpa only [Function.comp_apply, sub_zero, zero_mul, abs_zero, sum_const_zero] using hh
  have hB2 : Tendsto (fun i => (B i) ^ 2) atTop (𝓝 0) := by simpa using hB.pow 2
  filter_upwards [hY.eventually (eventually_ge_atTop (1 : ℕ)),
    hB2.eventually (eventually_lt_nhds (show 0 < ε / 2 by positivity))] with i hi hBi
  let bad := fun n => ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ (p, k) ∉ F ∧ p ^ k ∣ n
  have hpoint (n : ℕ) (hn : n ∈ Ioc 0 (Y i)) :
      (g i n) ^ 2 ≤ (B i) ^ 2 + if bad n then 4 * K ^ 2 else 0 := by
    by_cases hb : bad n
    · rw [ite_eq_left hb]
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hg i n) 2
      rw [sq_abs] at hh
      nlinarith [sq_nonneg (B i)]
    · rw [ite_eq_right hb, add_zero]
      have hh := higher_power_retained_bound f hf F n (mem_Ioc.1 hn).1 K
        (N.scale i) (N.slope i) (a i) hb
      dsimp only [g, obs, NormalizedFamily.residual, B]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hcount : (#{n ∈ Ioc 0 (Y i) | bad n} : ℝ) ≤ (Y i : ℝ) * T :=
    higher_prime_power_union_bound (Y i) F
  have hsum := sum_le_sum hpoint
  have hconst : (∑ n ∈ Ioc 0 (Y i), if bad n then 4 * K ^ 2 else 0) =
      (#{n ∈ Ioc 0 (Y i) | bad n} : ℝ) * (4 * K ^ 2) := by
    rw [← sum_filter]
    simp
  rw [sum_add_distrib, hconst] at hsum
  simp only [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero] at hsum
  have hy : (0 : ℝ) < Y i := by exact_mod_cast hi
  have hh : avg (Y i) (fun n => (g i n) ^ 2) ≤ (B i) ^ 2 + 4 * K ^ 2 * T := by
    apply (div_le_iff₀ hy).2
    have ht := mul_le_mul_of_nonneg_right hcount (show 0 ≤ 4 * K ^ 2 by positivity)
    nlinarith only [hsum, ht]
  have hn : 0 ≤ avg (Y i) (fun n => (g i n) ^ 2) :=
    div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) hy.le
  change dist (avg (Y i) (fun n => (g i n) ^ 2)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  have htail := (lt_div_iff₀ (show 0 < 8 * K ^ 2 by positivity)).1 hF
  change T * (8 * K ^ 2) < ε at htail
  nlinarith only [hh, hBi, htail]

private theorem avg_abs_le (y : ℕ) (u : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hu : ∀ n ∈ Ioc 0 y, |u n| ≤ C) : |avg y u| ≤ C := by
  by_cases hy : y = 0
  · simpa [avg, hy] using hC
  have hyR : (0 : ℝ) < y := by exact_mod_cast Nat.pos_of_ne_zero hy
  rw [abs_div, abs_of_nonneg hyR.le, div_le_iff₀ hyR]
  calc
    _ ≤ ∑ n ∈ Ioc 0 y, |u n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Ioc 0 y, C := sum_le_sum hu
    _ = _ := by simp [mul_comm]

/-- Functions that agree off the multiples of `p` differ in mean by at most
`B / p`, even if the averaging interval is empty. -/
private theorem avg_sub_le_of_eq_off_multiples (y p : ℕ) (u v : ℕ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (h : ∀ n ∈ Ioc 0 y, |u n - v n| ≤ B)
    (he : ∀ n ∈ Ioc 0 y, ¬ p ∣ n → u n = v n) :
    |avg y u - avg y v| ≤ B / (p : ℝ) := by
  by_cases hy : y = 0
  · simpa [avg, hy] using div_nonneg hB (Nat.cast_nonneg p)
  have hyR : (0 : ℝ) < y := by exact_mod_cast Nat.pos_of_ne_zero hy
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_nonneg hyR.le, div_le_iff₀ hyR]
  calc
    _ ≤ ∑ n ∈ Ioc 0 y, |u n - v n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Ioc 0 y, if p ∣ n then B else 0 := by
      apply sum_le_sum
      intro n hn
      by_cases hp : p ∣ n
      · simpa only [ite_eq_left hp] using h n hn
      · simp [hp, he n hn hp]
    _ = ((y / p : ℕ) : ℝ) * B := by rw [← sum_filter]; simp [Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ (y : ℝ) / (p : ℝ) * B := mul_le_mul_of_nonneg_right Nat.cast_div_le hB
    _ = _ := by ring

private theorem obs_mul_eq_shift (N : NormalizedFamily f M) (hf : IsAdditive f)
    (i p n : ℕ) (a : ℝ) (hp : p.Prime) (hn : 0 < n) (hpn : ¬ p ∣ n) :
    obs N K i a (p * n) = obs N K i (a - N.residual i p) n := by
  rw [obs, obs, NormalizedFamily.residual, NormalizedFamily.residual, NormalizedFamily.residual,
    hf p n hp.pos hn (hp.coprime_iff_not_dvd.mpr hpn), Nat.cast_mul,
    Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hn.ne')]
  congr 1
  ring

private theorem sq_sub_tendsto_of_bounded {u v : ℕ → ℝ} {C : ℝ}
    (hu : ∀ i, |u i| ≤ C) (hv : ∀ i, |v i| ≤ C)
    (ht : Tendsto (fun i => u i - v i) atTop (𝓝 0)) :
    Tendsto (fun i => u i ^ 2 - v i ^ 2) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (by simpa using ht.abs.const_mul (2 * C))
  refine Eventually.of_forall fun i => ?_
  rw [Real.norm_eq_abs, sq_sub_sq, abs_mul, two_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (hu i) (hv i))) (abs_nonneg _)

/-- Matching the first two moments on the multiples of a diverging prime
preserves variance after the corresponding shift of the offset. -/
theorem transport (N : NormalizedFamily f M) (hK : 1 < K) (Y : ℕ → ℕ) (a : ℕ → ℝ)
    (hf : IsAdditive f) (p : ℕ → ℕ) (hp : ∀ᶠ i in atTop, (p i).Prime) (ht : Tendsto p atTop atTop)
    (h1 : Tendsto (fun i => avg (Y i / p i) (fun n => obs N K i (a i) (p i * n)) -
      avg (Y i) (obs N K i (a i))) atTop (𝓝 0))
    (h2 : Tendsto (fun i => avg (Y i / p i) (fun n => obs N K i (a i) (p i * n) ^ 2) -
      avg (Y i) (fun n => obs N K i (a i) n ^ 2)) atTop (𝓝 0)) :
    Tendsto (fun i => variance (Y i / p i) (obs N K i (a i - N.residual i (p i))) -
      variance (Y i) (obs N K i (a i))) atTop (𝓝 0) := by
  let Z := fun i => Y i / p i
  let shifted := fun i => obs N K i (a i - N.residual i (p i))
  let base := fun i => obs N K i (a i)
  have hK0 : 0 ≤ K := by linarith
  have hpR : Tendsto (fun i => (p i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  have hstep (q : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hq : ∀ x, |q (clip K x)| ≤ C)
      (hm : Tendsto (fun i => avg (Z i) (fun n => q (base i (p i * n))) -
        avg (Y i) (fun n => q (base i n))) atTop (𝓝 0)) :
      Tendsto (fun i => avg (Z i) (fun n => q (shifted i n)) -
        avg (Y i) (fun n => q (base i n))) atTop (𝓝 0) := by
    have herr : Tendsto (fun i => avg (Z i) (fun n => q (shifted i n)) -
        avg (Z i) (fun n => q (base i (p i * n)))) atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ (hpR.const_div_atTop (2 * C))
      filter_upwards [hp] with i hpi
      rw [Real.norm_eq_abs]
      apply avg_sub_le_of_eq_off_multiples (Z i) (p i) _ _ _ (by positivity)
      · intro n _
        dsimp only [shifted, base, obs]
        exact (abs_sub _ _).trans ((add_le_add (hq _) (hq _)).trans_eq (by ring))
      · intro n hn hpn
        exact congrArg q (obs_mul_eq_shift N hf i (p i) n (a i) hpi (mem_Ioc.1 hn).1 hpn).symm
    convert herr.add hm using 1
    · funext i
      ring
    · simp
  have hm₁ : Tendsto (fun i => avg (Z i) (shifted i) - avg (Y i) (base i)) atTop (𝓝 0) :=
    hstep id K hK0 (abs_clip_le hK0) h1
  have hm₂ := hstep (fun x => x ^ 2) (K ^ 2) (sq_nonneg K) (fun x => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (clip K x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_clip_le hK0 _) 2) h2
  have hs := sq_sub_tendsto_of_bounded
    (fun i => avg_abs_le (Z i) (shifted i) K hK0 (fun _ _ => abs_clip_le hK0 _))
    (fun i => avg_abs_le (Y i) (base i) K hK0 (fun _ _ => abs_clip_le hK0 _)) hm₁
  change Tendsto (fun i => variance (Z i) (shifted i) - variance (Y i) (base i)) atTop (𝓝 0)
  convert hm₂.sub hs using 1
  · funext i
    unfold variance
    ring
  · simp

end
end Erdos1122.Descent
