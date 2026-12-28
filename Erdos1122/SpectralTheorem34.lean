module

public import Erdos1122.SpectralBlocks
public import Erdos1122.SpectralErrors

/-! # The uniform spectral variance bound (Theorem 3.4) -/

@[expose] public section

namespace Erdos1122.Spectral

open Finset Real Filter Topology Statements

set_option autoImplicit false
noncomputable section

/-- The numerical bound corresponding to Lemma 3.3: the formal bound `1.9`
for the squared Hilbert–Schmidt norm gives a residual norm at most `0.95` eventually. -/
theorem sigma_eventually_le : ∀ᶠ x : ℝ in atTop, sigma x ≤ 19 / 20 := by
  filter_upwards [hsSq_eventually_le,
    rho_tendsto_one.eventually_const_le (by norm_num : (999 / 1000 : ℝ) < 1)] with x hhs hr
  exact (sqrt_le_left (by norm_num : (0 : ℝ) ≤ 19 / 20)).2 (by linarith only [hhs, hr])

private theorem normSq_le_primeCount (x K : ℝ) (v : ℕ → ℝ)
    (hv : ∀ p ∈ primes x, |v p| ≤ K) : normSq x v ≤ K ^ 2 * primeCount x := by
  calc
    _ ≤ ∑ _p ∈ primes x, K ^ 2 := by
      unfold normSq
      apply sum_le_sum
      intro p hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le
      have hw : weight p ≤ 1 :=
        (weight_le_reciprocal p).trans ((div_le_one (zero_lt_one.trans_le hp1)).2 hp1)
      calc
        _ ≤ 1 * v p ^ 2 := mul_le_mul_of_nonneg_right hw (sq_nonneg _)
        _ ≤ _ := by
          rw [one_mul, ← sq_abs (v p)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hv p hp) 2
    _ = _ := by simp [primeCount, mul_comm]

private theorem floorRatio_loss_le {x : ℝ} (hx : 0 < x) (K A : ℝ)
    (hA : A ≤ K ^ 2 * primeCount x) : (1 - floorRatio x) * A ≤ K ^ 2 * errorRate x := by
  have hf : 1 - floorRatio x ≤ 1 / x := by
    rw [sub_le_iff_le_add, floorRatio, ← add_div, le_div_iff₀ hx, one_mul]
    linarith only [Nat.lt_floor_add_one x]
  have hd : 0 ≤ diagonalTail x := sum_nonneg fun _ _ => by positivity
  have hp : 0 ≤ ((smallPairs x).card : ℝ) / x := by positivity
  have hcount : 0 ≤ primeCount x := Nat.cast_nonneg _
  have hc : 0 ≤ 2 * (primeCount x / x) * primeHarmonic x :=
    mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hcount hx.le)) (harmonic_nonneg x)
  have he : primeCount x / x ≤ errorRate x := by
    unfold errorRate
    linarith only [hd, hp, hc]
  calc
    _ ≤ (1 - floorRatio x) * (K ^ 2 * primeCount x) :=
      mul_le_mul_of_nonneg_left hA (sub_nonneg.2 (floorRatio_le_one hx))
    _ ≤ (1 / x) * (K ^ 2 * primeCount x) := mul_le_mul_of_nonneg_right hf (mul_nonneg (sq_nonneg K) hcount)
    _ = K ^ 2 * (primeCount x / x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (sq_nonneg K)

/-- Theorem 3.4: the prime-centered second moment has a spectral lower bound
with error `2 * K ^ 2 * errorRate x`, uniformly over the bounded coefficients. -/
theorem theorem34 (K : ℝ) (hK : 0 ≤ K) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ x : ℝ in atTop, ∀ v : ℕ → ℝ, (∀ p ∈ primes x, |v p| ≤ K) →
        (1 - sigma x) * normSq x v - (logPairing x v) ^ 2 / normSq x logVector - e x ≤
          (∑ n ∈ Ioc 0 ⌊x⌋₊, (divisorSum (primes x) v n - coeffCenter x v) ^ 2) / x := by
  refine ⟨fun x => 2 * K ^ 2 * errorRate x, ?_, ?_⟩
  · simpa only [mul_zero] using errorRate_tendsto_zero.const_mul (2 * K ^ 2)
  filter_upwards [eventually_ge_atTop (2 : ℝ), logNorm_eventually_lower] with x hx hd
  intro v hv
  have hx0 : 0 < x := by linarith
  have hl := log_pos (show 1 < x by linarith)
  have hL : 0 < normSq x logVector := (show 0 < (log 2 / 16) * (log x) ^ 2 by positivity).trans_le hd
  let A := (1 - sigma x) * normSq x v - (logPairing x v) ^ 2 / normSq x logVector
  have hS : A ≤ normSq x v - largePrimeForm x v := by
    dsimp only [A]
    linarith only [(spectral_inequality x v hL).2]
  have hA : A ≤ normSq x v := by
    have hs : 0 ≤ sigma x := sqrt_nonneg _
    exact (sub_le_self _ (div_nonneg (sq_nonneg _) hL.le)).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (sub_le_self 1 hs) (normSq_nonneg x v))
  have hF := floorRatio_loss_le hx0 K A (hA.trans (normSq_le_primeCount x K v hv))
  have hE := (abs_le.1 (normalized_momentError_bound x hx0 v K hK hv)).1
  change A - 2 * K ^ 2 * errorRate x ≤ _
  calc
    _ ≤ floorRatio x * A - K ^ 2 * errorRate x := by linarith only [hF]
    _ ≤ floorRatio x * (normSq x v - largePrimeForm x v) + momentError x v / x := by
      rw [sub_eq_add_neg]
      exact add_le_add (mul_le_mul_of_nonneg_left hS (floorRatio_nonneg hx0.le)) hE
    _ = _ := by
      rw [(second_moment_identity x hx0.le v K hK hv).1, add_div, floorRatio]
      ring

end

end Erdos1122.Spectral
