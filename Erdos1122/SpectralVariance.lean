module

public import Erdos1122.SpectralBlocks
public import Erdos1122.SpectralErrors
public import Erdos1122.PrimeProjection

/-! # The variance lower bound in Lemma 5.2, without Ruzsa -/

@[expose] public section

namespace Erdos1122.Spectral

open Finset Real Filter Topology Statements

set_option autoImplicit false
noncomputable section

variable {f : ℕ → ℝ} {M : ℝ}

private abbrev coeff (N : NormalizedFamily f M) (K x : ℝ) (p : ℕ) : ℝ :=
  clip K (N.residual x p)

private theorem comparison_center_eq (N : NormalizedFamily f M) (K x : ℝ) :
    primeCenter (N.comparison K x) x = coeffCenter x (coeff N K x) := by
  unfold primeCenter coeffCenter
  apply sum_congr rfl
  intro p hp
  rw [N.comparison_prime K x p (Nat.prime_of_mem_primesLE hp), ite_eq_left hp]

private theorem variance_eq (N : NormalizedFamily f M) (K : ℝ) (hK : 0 ≤ K) (x : ℝ) (hx : 0 < x) :
    N.variance K x = floorRatio x * (normSq x (coeff N K x) - largePrimeForm x (coeff N K x)) +
      momentError x (coeff N K x) / x := by
  unfold NormalizedFamily.variance initialMean
  rw [comparison_center_eq]
  change (∑ m ∈ Ioc 0 ⌊x⌋₊, (divisorSum (primes x) (coeff N K x) m - coeffCenter x (coeff N K x)) ^ 2) / x = _
  rw [(second_moment_identity x hx.le (coeff N K x) K hK (fun _ _ => abs_clip_le hK _)).1, add_div, floorRatio]
  ring

private theorem comparison_norm_lower (N : NormalizedFamily f M) (K : ℝ) (hK : 1 ≤ K) :
    ∀ᶠ x in atTop, (1 / 2) * (M - N.slope x ^ 2) ≤ normSq x (coeff N K x) := by
  filter_upwards [N.minimum] with x hx
  have hm := hx.1
  dsimp only [cappedQuadratic] at hm
  have he : M - N.slope x ^ 2 = ∑ p ∈ primes x, (1 / (p : ℝ)) * min (N.residual x p ^ 2) 1 := by
    dsimp only [NormalizedFamily.residual]
    linarith only [hm]
  have hc := (weighted_clipped_square_bounds (primes x) (fun p => 1 / (p : ℝ)) (N.residual x)
    (fun _ _ => by positivity) hK).1
  rw [he]
  calc
    _ ≤ (1 / 2 : ℝ) * (∑ p ∈ primes x, (1 / (p : ℝ)) * (coeff N K x p) ^ 2) :=
      mul_le_mul_of_nonneg_left hc (by norm_num)
    _ ≤ _ := by
      rw [mul_sum, normSq]
      apply sum_le_sum
      intro p hp
      calc
        _ = (1 / (2 * (p : ℝ))) * (coeff N K x p) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (weight_ge_half (Nat.prime_of_mem_primesLE hp)) (sq_nonneg _)

private theorem comparison_norm_upper (N : NormalizedFamily f M) (K : ℝ) (hK : 1 ≤ K) :
    ∀ᶠ x in atTop, normSq x (coeff N K x) ≤ K ^ 2 * M := by
  filter_upwards [N.comparison_mass K hK] with x hx
  refine le_trans ?_ hx
  unfold normSq primeMoment
  apply sum_le_sum
  intro p hp
  rw [N.comparison_prime K x p (Nat.prime_of_mem_primesLE hp), ite_eq_left hp, sq_abs]
  exact (mul_le_mul_of_nonneg_right (weight_le_reciprocal p) (sq_nonneg (coeff N K x p))).trans_eq (by ring)

private theorem logPairing_correction (x : ℝ) (v : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hv : ∀ p ∈ primes x, |v p| ≤ K) :
    |logPairing x v - ∑ p ∈ primes x, v p * log p / (p : ℝ)| ≤ K * logTailBound := by
  have he : logPairing x v - (∑ p ∈ primes x, v p * log p / (p : ℝ)) =
      -(∑ p ∈ primes x, v p * (log p / (p : ℝ) ^ 2)) := by
    rw [logPairing, ← sum_sub_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun p _ => by unfold weight; ring
  rw [he, abs_neg]
  calc
    _ ≤ ∑ p ∈ primes x, |v p * (log p / (p : ℝ) ^ 2)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ primes x, K * ((2 * log p + (log p) ^ 2) / (p : ℝ) ^ 2) := by
      apply sum_le_sum
      intro p hp
      have hl := log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le)
      rw [abs_mul, abs_of_nonneg (div_nonneg hl (sq_nonneg _))]
      refine mul_le_mul (hv p hp) (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
        (div_nonneg hl (sq_nonneg _)) hK
      linarith only [hl, sq_nonneg (log p)]
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (prime_log_tail_bound x) hK

private def projectionMajorant (N : NormalizedFamily f M) (K x : ℝ) : ℝ :=
  (16 / log 2) * (((|N.slope x| + K * logTailBound) / log x) + K * M) ^ 2

private theorem comparison_projection_upper (N : NormalizedFamily f M) (K : ℝ) (hK : 1 ≤ K) :
    ∀ᶠ x : ℝ in atTop,
      (logPairing x (coeff N K x)) ^ 2 / normSq x logVector ≤ projectionMajorant N K x := by
  have hK0 : 0 ≤ K := by linarith
  filter_upwards [N.comparison_log_pairing K hK, logNorm_eventually_lower, eventually_ge_atTop (2 : ℝ)] with x hx hd hX
  have hl := log_pos (show 1 < x by linarith)
  have hD : 0 < (log 2 / 16) * (log x) ^ 2 := by positivity
  have hb : |logPairing x (coeff N K x)| ≤ |N.slope x| + K * M * log x + K * logTailBound := by
    have h := abs_sub_le (logPairing x (coeff N K x))
      (∑ p ∈ primes x, coeff N K x p * log p / (p : ℝ)) 0
    simp only [sub_zero] at h
    have hcorr := logPairing_correction x (coeff N K x) K hK0 (fun _ _ => abs_clip_le hK0 _)
    exact h.trans (by linarith only [hx, hcorr])
  have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hs
  calc
    _ ≤ (|N.slope x| + K * M * log x + K * logTailBound) ^ 2 / normSq x logVector :=
      div_le_div_of_nonneg_right hs (hD.trans_le hd).le
    _ ≤ (|N.slope x| + K * M * log x + K * logTailBound) ^ 2 / ((log 2 / 16) * (log x) ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hD hd
    _ = _ := by
      unfold projectionMajorant
      have h2 := (log_pos (show (1 : ℝ) < 2 by norm_num)).ne'
      field_simp
      ring

private theorem projectionMajorant_tendsto (N : NormalizedFamily f M) (K : ℝ) :
    Tendsto (projectionMajorant N K) atTop (𝓝 ((16 / log 2) * K ^ 2 * M ^ 2)) := by
  have htop := N.slope_tendsto.abs.add_const (K * logTailBound)
  have h := (htop.mul tendsto_log_atTop.inv_tendsto_atTop).add_const (K * M)
  unfold projectionMajorant
  simpa only [abs_zero, zero_add, mul_zero, mul_pow, mul_assoc, div_eq_mul_inv, Pi.inv_apply] using
    (h.pow 2).const_mul (16 / log 2)

private theorem sigma_eventually_le : ∀ᶠ x : ℝ in atTop, sigma x ≤ 24 / 25 := by
  filter_upwards [hsSq_eventually_le, rho_tendsto_one.eventually_const_le (by norm_num : (99 / 100 : ℝ) < 1)] with x hhs hr
  exact (sqrt_le_left (by norm_num : (0 : ℝ) ≤ 24 / 25)).2 (by linarith only [hhs, hr])

private theorem variance_bounded (N : NormalizedFamily f M) (K : ℝ) (hK : 1 ≤ K) (hM : 0 < M) :
    IsBoundedUnder (· ≤ ·) atTop (N.variance K) := by
  have hK0 : 0 ≤ K := by linarith
  refine ⟨3 * (K ^ 2 * M) + K ^ 2, ?_⟩
  change ∀ᶠ x in atTop, N.variance K x ≤ 3 * (K ^ 2 * M) + K ^ 2
  filter_upwards [comparison_norm_upper N K hK, hsSq_eventually_le, eventually_ge_atTop (2 : ℝ),
    errorRate_tendsto_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with x hm hh hx he
  have hx0 : 0 < x := by linarith
  have hhs : √(hsSq x) ≤ 2 := (sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)).2 (by linarith only [hh])
  have hnorm := normSq_nonneg x (coeff N K x)
  have hQ := (abs_largePrimeForm_le x (coeff N K x)).trans (mul_le_mul_of_nonneg_right hhs hnorm)
  have hv : normSq x (coeff N K x) - largePrimeForm x (coeff N K x) ≤ 3 * (K ^ 2 * M) := by
    linarith only [(abs_le.1 hQ).1, hm]
  have herr := (le_abs_self _).trans
    (normalized_momentError_bound x hx0 (coeff N K x) K hK0 (fun _ _ => abs_clip_le hK0 _))
  rw [variance_eq N K hK0 x hx0]
  calc
    _ ≤ floorRatio x * (3 * (K ^ 2 * M)) + K ^ 2 * errorRate x :=
      add_le_add (mul_le_mul_of_nonneg_left hv (floorRatio_nonneg hx0.le)) herr
    _ ≤ _ := add_le_add (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (floorRatio_le_one hx0) (by positivity : 0 ≤ 3 * (K ^ 2 * M)))
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he.le (sq_nonneg K))

/-- The variance lower bound of Lemma 5.2 with no cited Ruzsa hypothesis. -/
theorem projection_instance_elementary :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 ≤ C₀ ∧
      ∀ f : ℕ → ℝ, Statements.IsAdditive f → ∀ K M : ℝ, 1 < K → 0 < M → M < 1 / 4 →
        ∀ N : NormalizedFamily f M,
          Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (N.variance K) ∧
          c₀ * M - C₀ * K ^ 2 * M ^ 2 ≤ Filter.liminf (N.variance K) Filter.atTop := by
  refine ⟨1 / 50, 16 / log 2, by norm_num, by positivity, ?_⟩
  intro f _hf K M hK hM _hM4 N
  have hK0 : 0 ≤ K := by linarith
  have hbound := variance_bounded N K hK.le hM
  refine ⟨hbound, ?_⟩
  let A := fun x : ℝ => floorRatio x * ((1 / 50) * (M - N.slope x ^ 2) - projectionMajorant N K x) -
    K ^ 2 * errorRate x
  have hA : Tendsto A atTop (𝓝 ((1 / 50) * M - (16 / log 2) * K ^ 2 * M ^ 2)) := by
    have hm : Tendsto (fun x => (1 / 50) * (M - N.slope x ^ 2)) atTop (𝓝 ((1 / 50) * M)) := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] using
        ((N.slope_tendsto.pow 2).const_sub M).const_mul (1 / 50 : ℝ)
    have he := errorRate_tendsto_zero.const_mul (K ^ 2)
    simpa only [A, one_mul, mul_zero, sub_zero] using
      (floorRatio_tendsto_one.mul (hm.sub (projectionMajorant_tendsto N K))).sub he
  have hpoint : ∀ᶠ x in atTop, A x ≤ N.variance K x := by
    filter_upwards [comparison_norm_lower N K hK.le, comparison_projection_upper N K hK.le,
      sigma_eventually_le, logNorm_eventually_lower, eventually_ge_atTop (2 : ℝ)] with x hnorm hp hs hd hx
    have hx0 : 0 < x := by linarith
    have hl := log_pos (show 1 < x by linarith)
    have hL : 0 < normSq x logVector := (show 0 < (log 2 / 16) * (log x) ^ 2 by positivity).trans_le hd
    have hQ := (spectral_inequality x (coeff N K x) hL).2.trans <|
      add_le_add hp (mul_le_mul_of_nonneg_right hs (normSq_nonneg x (coeff N K x)))
    have hm := mul_le_mul_of_nonneg_left hnorm (show (0 : ℝ) ≤ 1 / 25 by norm_num)
    have hv : (1 / 50) * (M - N.slope x ^ 2) - projectionMajorant N K x ≤
        normSq x (coeff N K x) - largePrimeForm x (coeff N K x) := by
      linarith only [hQ, hm]
    have he := (abs_le.1 (normalized_momentError_bound x hx0 (coeff N K x) K hK0
      (fun _ _ => abs_clip_le hK0 _))).1
    rw [variance_eq N K hK0 x hx0]
    exact add_le_add (mul_le_mul_of_nonneg_left hv (floorRatio_nonneg hx0.le)) he
  have hlim := liminf_le_liminf hpoint hA.isBoundedUnder_ge hbound.isCoboundedUnder_ge
  rwa [hA.liminf_eq] at hlim

end

end Erdos1122.Spectral
