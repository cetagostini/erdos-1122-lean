module

public import Erdos1122.SpectralMertens
public import Erdos1122.PrimeLogSquare

/-! # The finite large-prime operator and its logarithmic direction -/

@[expose] public section

namespace Erdos1122.Spectral

open Finset Real Filter Topology

set_option autoImplicit false
noncomputable section

abbrev primePairs (x : ℝ) : Finset (ℕ × ℕ) := primes x ×ˢ primes x

def largePairs (x : ℝ) : Finset (ℕ × ℕ) :=
  (primePairs x).filter fun z => x < (z.1 : ℝ) * z.2

def weight (p : ℕ) : ℝ := (1 - 1 / (p : ℝ)) / p

theorem weight_ge_half {p : ℕ} (hp : p.Prime) : 1 / (2 * (p : ℝ)) ≤ weight p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2
  unfold weight
  rw [← div_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem weight_le_reciprocal (p : ℕ) : weight p ≤ 1 / (p : ℝ) :=
  div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)

def normSq (x : ℝ) (v : ℕ → ℝ) : ℝ := ∑ p ∈ primes x, weight p * v p ^ 2

def logPairing (x : ℝ) (v : ℕ → ℝ) : ℝ := ∑ p ∈ primes x, weight p * v p * log p

def largePrimeForm (x : ℝ) (v : ℕ → ℝ) : ℝ :=
  ∑ z ∈ largePairs x, (v z.1 / z.1) * (v z.2 / z.2)

def hsSq (x : ℝ) : ℝ :=
  ∑ z ∈ largePairs x, (1 / ((z.1 : ℝ) - 1)) * (1 / ((z.2 : ℝ) - 1))

def logVector (p : ℕ) : ℝ := log p

def rho (x : ℝ) : ℝ := largePrimeForm x logVector / normSq x logVector

def sigma (x : ℝ) : ℝ := √(hsSq x - 2 * rho x + 1)

private def coord (v : ℕ → ℝ) (p : ℕ) : ℝ := √((p : ℝ) - 1) * (v p / p)

private def kernel (x : ℝ) (z : ℕ × ℕ) : ℝ :=
  if x < (z.1 : ℝ) * z.2 then (√((z.1 : ℝ) - 1))⁻¹ * (√((z.2 : ℝ) - 1))⁻¹ else 0

private theorem weight_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ weight p :=
  le_trans (by positivity) (weight_ge_half hp)

theorem normSq_nonneg (x : ℝ) (v : ℕ → ℝ) : 0 ≤ normSq x v :=
  sum_nonneg fun _ hp => mul_nonneg (weight_nonneg (Nat.prime_of_mem_primesLE hp)) (sq_nonneg _)

private theorem prime_coord_pos {p : ℕ} (hp : p.Prime) : 0 < (p : ℝ) - 1 := by
  have hh : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  linarith

private theorem coord_mul {p : ℕ} (hp : p.Prime) (u v : ℕ → ℝ) :
    coord u p * coord v p = weight p * u p * v p := by
  unfold coord weight
  calc
    _ = √((p : ℝ) - 1) ^ 2 * ((u p / p) * (v p / p)) := by ring
    _ = _ := by
      rw [sq_sqrt (prime_coord_pos hp).le]
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp

private theorem sum_coord_sq (x : ℝ) (v : ℕ → ℝ) :
    (∑ p ∈ primes x, coord v p ^ 2) = normSq x v := by
  apply sum_congr rfl
  intro p hp
  rw [pow_two, coord_mul (Nat.prime_of_mem_primesLE hp), pow_two, mul_assoc]

private theorem sum_coord_log (x : ℝ) (v : ℕ → ℝ) :
    (∑ p ∈ primes x, coord v p * coord logVector p) = logPairing x v :=
  sum_congr rfl fun _ hp => coord_mul (Nat.prime_of_mem_primesLE hp) _ _

private theorem sum_rank_one (P : Finset ℕ) (u v : ℕ → ℝ) :
    (∑ z ∈ P ×ˢ P, u z.1 * v z.2) = (∑ p ∈ P, u p) * (∑ p ∈ P, v p) := by
  rw [sum_product, sum_mul]
  exact sum_congr rfl fun p _ => (mul_sum P v (u p)).symm

private theorem sum_rank_one_sq (P : Finset ℕ) (u : ℕ → ℝ) :
    (∑ z ∈ P ×ˢ P, (u z.1 * u z.2) ^ 2) = (∑ p ∈ P, u p ^ 2) ^ 2 := by
  simp_rw [mul_pow]
  rw [sum_rank_one P (fun p => u p ^ 2) (fun p => u p ^ 2), pow_two]

private theorem sq_kernel_sum (x : ℝ) :
    (∑ z ∈ primePairs x, kernel x z ^ 2) = hsSq x := by
  unfold hsSq largePairs
  rw [sum_filter]
  apply sum_congr rfl
  intro z hz
  obtain ⟨hp, hq⟩ := mem_product.1 hz
  unfold kernel
  split_ifs
  · rw [mul_pow, inv_pow, inv_pow, sq_sqrt (prime_coord_pos (Nat.prime_of_mem_primesLE hp)).le,
      sq_sqrt (prime_coord_pos (Nat.prime_of_mem_primesLE hq)).le]
    simp only [one_div]
  · simp

private theorem kernel_form (x : ℝ) (v : ℕ → ℝ) :
    (∑ z ∈ primePairs x, kernel x z * (coord v z.1 * coord v z.2)) = largePrimeForm x v := by
  unfold largePrimeForm largePairs
  rw [sum_filter]
  apply sum_congr rfl
  intro z hz
  obtain ⟨hp, hq⟩ := mem_product.1 hz
  unfold kernel coord
  split_ifs
  · have hp0 := (Real.sqrt_pos.2 (prime_coord_pos (Nat.prime_of_mem_primesLE hp))).ne'
    have hq0 := (Real.sqrt_pos.2 (prime_coord_pos (Nat.prime_of_mem_primesLE hq))).ne'
    rw [mul_mul_mul_comm, ← mul_assoc ((√((z.1 : ℝ) - 1))⁻¹),
      ← mul_assoc ((√((z.2 : ℝ) - 1))⁻¹), inv_mul_cancel₀ hp0, inv_mul_cancel₀ hq0, one_mul, one_mul]
  · simp

private theorem abs_pairing_le {ι : Type*} (P : Finset ι) (u v : ι → ℝ) :
    |∑ z ∈ P, u z * v z| ≤ √(∑ z ∈ P, u z ^ 2) * √(∑ z ∈ P, v z ^ 2) := by
  have h := Real.sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq P u v)
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)] using h

/-- The uncentered Hilbert–Schmidt estimate for the large-prime form. -/
theorem abs_largePrimeForm_le (x : ℝ) (v : ℕ → ℝ) :
    |largePrimeForm x v| ≤ √(hsSq x) * normSq x v := by
  have h := abs_pairing_le (primePairs x) (kernel x) (fun z => coord v z.1 * coord v z.2)
  rw [kernel_form, sq_kernel_sum, sum_rank_one_sq (primes x) (coord v), sum_coord_sq,
    Real.sqrt_sq (normSq_nonneg _ _)] at h
  exact h

/-- Subtract the rank-one projector onto the logarithmic direction before applying
Cauchy–Schwarz. The residual kernel's squared Hilbert–Schmidt norm is nonnegative. -/
theorem spectral_inequality (x : ℝ) (v : ℕ → ℝ) (hL : 0 < normSq x logVector) :
    0 ≤ hsSq x - 2 * rho x + 1 ∧
      largePrimeForm x v ≤ (logPairing x v) ^ 2 / normSq x logVector + sigma x * normSq x v := by
  let u := coord v
  let d := normSq x logVector
  let l := fun p => coord logVector p / √d
  let R : ℕ × ℕ → ℝ := fun z => l z.1 * l z.2
  let U : ℕ × ℕ → ℝ := fun z => u z.1 * u z.2
  have hl : (∑ p ∈ primes x, l p ^ 2) = 1 := by
    simp only [l, div_pow, ← sum_div, sq_sqrt hL.le, sum_coord_sq, d, div_self hL.ne']
  have hR : (∑ z ∈ primePairs x, R z ^ 2) = 1 := by
    rw [show (∑ z ∈ primePairs x, R z ^ 2) = (∑ p ∈ primes x, l p ^ 2) ^ 2 from
      sum_rank_one_sq (primes x) l, hl, one_pow]
  have hx : (∑ z ∈ primePairs x, U z ^ 2) = normSq x v ^ 2 := by
    rw [show (∑ z ∈ primePairs x, U z ^ 2) = (∑ p ∈ primes x, coord v p ^ 2) ^ 2 from
      sum_rank_one_sq (primes x) (coord v), sum_coord_sq]
  have hr : (∑ z ∈ primePairs x, kernel x z * R z) = rho x := by
    have he (z : ℕ × ℕ) : kernel x z * R z =
        (kernel x z * (coord logVector z.1 * coord logVector z.2)) / d := by
      dsimp only [R, l]
      rw [div_mul_div_comm, ← pow_two, sq_sqrt hL.le]
      exact (mul_div_assoc _ _ _).symm
    simp only [he, ← sum_div, kernel_form, d, rho]
  have hproj : (∑ z ∈ primePairs x, R z * U z) = (logPairing x v) ^ 2 / d := by
    have he (z : ℕ × ℕ) : R z * U z = (u z.1 * l z.1) * (u z.2 * l z.2) := by
      dsimp [R, U]
      ring
    have hpair : (∑ p ∈ primes x, u p * l p) = logPairing x v / √d := by
      simp only [l, u, ← mul_div_assoc, ← sum_div, sum_coord_log]
    simp_rw [he]
    rw [sum_rank_one (primes x) (fun p => u p * l p) (fun p => u p * l p),
      hpair, ← pow_two, div_pow, sq_sqrt hL.le]
  have hsq : (∑ z ∈ primePairs x, (kernel x z - R z) ^ 2) = hsSq x - 2 * rho x + 1 := by
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc (2 : ℝ), ← mul_sum,
      sq_kernel_sum, hr, hR]
  have hsum : (∑ z ∈ primePairs x, (kernel x z - R z) * U z) =
      largePrimeForm x v - (logPairing x v) ^ 2 / d := by
    simp_rw [sub_mul, sum_sub_distrib, hproj]
    rw [show (∑ z ∈ primePairs x, kernel x z * U z) = largePrimeForm x v from kernel_form x v]
  have h := abs_pairing_le (primePairs x) (fun z => kernel x z - R z) U
  rw [hsum, hsq, hx, Real.sqrt_sq (normSq_nonneg x v)] at h
  constructor
  · rw [← hsq]
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  · have hh := (le_abs_self _).trans h
    change largePrimeForm x v - (logPairing x v) ^ 2 / d ≤ sigma x * normSq x v at hh
    linarith only [hh]

theorem sum_prime_interval (g : ℕ → ℝ) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    (∑ p ∈ primes x, if y < (p : ℝ) then g p else 0) =
      (∑ p ∈ primes x, g p) - ∑ p ∈ primes y, g p := by
  have he : (primes x).filter (fun p : ℕ => y < (p : ℝ)) = primes x \ primes y := by
    ext p
    rw [mem_filter, Finset.mem_sdiff, mem_primes_iff (hy.trans hyx), mem_primes_iff hy]
    by_cases hp : p.Prime <;> simp [hp, not_le]
  rw [← sum_filter, he, sum_sdiff_eq_sub (primes_mono hyx)]

theorem logNorm_eventually_lower :
    ∀ᶠ x : ℝ in atTop, (log 2 / 16) * (log x) ^ 2 ≤ normSq x logVector := by
  filter_upwards [primeLogSquare_eventually_lower] with x hx
  calc
    _ = (1 / 2 : ℝ) * ((log 2 / 8) * (log x) ^ 2) := by ring
    _ ≤ (1 / 2 : ℝ) * primeLogSquare x := mul_le_mul_of_nonneg_left hx (by norm_num)
    _ ≤ _ := by
      unfold primeLogSquare normSq logVector
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      calc
        _ = (1 / (2 * (p : ℝ))) * log p ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (weight_ge_half (Nat.prime_of_mem_primesLE hp)) (sq_nonneg _)

private theorem logNorm_near_square (x : ℝ) :
    |normSq x logVector - primeLogSquare x| ≤ logTailBound := by
  have he : normSq x logVector - primeLogSquare x =
      -(∑ p ∈ primes x, log p ^ 2 / (p : ℝ) ^ 2) := by
    unfold normSq logVector primeLogSquare
    rw [← sum_sub_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun p _ => by unfold weight; ring
  rw [he, abs_neg, abs_of_nonneg (sum_nonneg fun _ _ => by positivity)]
  refine le_trans ?_ (prime_log_tail_bound x)
  exact sum_le_sum fun p hp => div_le_div_of_nonneg_right
    (le_add_of_nonneg_left (mul_nonneg (by norm_num)
      (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le)))) (sq_nonneg _)

private theorem largePrimeForm_log_rows (x : ℝ) (hx : 0 ≤ x) :
    largePrimeForm x logVector = ∑ p ∈ primes x, (log p / (p : ℝ)) *
      (primeLogMoment x - primeLogMoment (x / p)) := by
  unfold largePrimeForm largePairs
  rw [sum_filter, sum_product (primes x) (primes x)]
  apply sum_congr rfl
  intro p hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le
  have hp0 : 0 < (p : ℝ) := by linarith
  unfold primeLogMoment
  rw [← sum_prime_interval (fun q => log q / (q : ℝ)) (div_nonneg hx hp0.le)
      ((div_le_iff₀ hp0).2 (le_mul_of_one_le_right hx hp1)), mul_sum]
  apply sum_congr rfl
  intro q _
  have he : x / (p : ℝ) < q ↔ x < (p : ℝ) * q := by rw [div_lt_iff₀ hp0, mul_comm]
  simp only [he, logVector, mul_ite, mul_zero]

private theorem logForm_near_square (x : ℝ) (hx : 1 ≤ x) :
    |largePrimeForm x logVector - primeLogSquare x| ≤ 2 * mertensConstant * primeLogMoment x := by
  have he : largePrimeForm x logVector - primeLogSquare x =
      ∑ p ∈ primes x, (log p / (p : ℝ)) *
        (primeLogMoment x - primeLogMoment (x / p) - log p) := by
    rw [largePrimeForm_log_rows x (by linarith), primeLogSquare, ← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by ring
  rw [he, primeLogMoment, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  have hp' := Nat.prime_of_mem_primesLE hp
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp'.pos
  have hpx := (mem_primes_iff (by linarith : 0 ≤ x)).1 hp |>.1
  have hlog : log x - log (x / (p : ℝ)) = log p := by
    rw [log_div (by linarith : x ≠ 0) hp0.ne']
    ring
  have habs : |primeLogMoment x - primeLogMoment (x / p) - log p| ≤ 2 * mertensConstant := by
    rw [← hlog]
    have heq : primeLogMoment x - primeLogMoment (x / p) - (log x - log (x / (p : ℝ))) =
        (primeLogMoment x - log x) - (primeLogMoment (x / p) - log (x / (p : ℝ))) := by ring
    rw [heq]
    have hh := abs_sub_le (primeLogMoment x - log x) 0 (primeLogMoment (x / p) - log (x / (p : ℝ)))
    simp only [sub_zero, zero_sub, abs_neg] at hh
    exact hh.trans (by
      linarith [mertens_first x hx, mertens_first (x / p) ((le_div_iff₀ hp0).2 (by simpa using hpx))])
  rw [abs_mul, abs_of_nonneg (div_nonneg (log_nonneg (by exact_mod_cast hp'.one_lt.le)) hp0.le)]
  rw [mul_comm (2 * mertensConstant)]
  exact mul_le_mul_of_nonneg_left habs (div_nonneg (log_nonneg (by exact_mod_cast hp'.one_lt.le)) hp0.le)

/-- The logarithmic Rayleigh quotient tends to one at real cutoffs. -/
theorem rho_tendsto_one : Tendsto rho atTop (𝓝 1) := by
  let A := log 2 / 16
  let B := 2 * mertensConstant * (1 + mertensConstant) + logTailBound
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by
    dsimp only [B]
    have h := mertensConstant_pos
    exact add_nonneg (by positivity) logTailBound_nonneg
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (g := fun x => (B / A) / log x)
  · filter_upwards [logNorm_eventually_lower, tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      eventually_ge_atTop (1 : ℝ)] with x hd hl hx
    have hl0 : 0 < log x := by linarith
    have hD := (mul_pos hA (sq_pos_of_pos hl0)).trans_le hd
    have hdiff : |largePrimeForm x logVector - normSq x logVector| ≤ B * log x := by
      have h := abs_sub_le (largePrimeForm x logVector) (primeLogSquare x) (normSq x logVector)
      rw [abs_sub_comm (primeLogSquare x)] at h
      refine h.trans ((add_le_add (logForm_near_square x hx) (logNorm_near_square x)).trans ?_)
      have hM := mul_le_mul_of_nonneg_left ((abs_le.1 (mertens_first x hx)).2)
        (show 0 ≤ 2 * mertensConstant by linarith [mertensConstant_pos])
      have hM' := mul_le_mul_of_nonneg_left hl
        (show 0 ≤ 2 * mertensConstant ^ 2 + logTailBound from add_nonneg (by positivity) logTailBound_nonneg)
      dsimp only [B]
      nlinarith only [hM, hM']
    have he : rho x - 1 = (largePrimeForm x logVector - normSq x logVector) / normSq x logVector := by
      rw [rho, sub_div, div_self hD.ne']
    rw [Real.dist_eq, he, abs_div, abs_of_pos hD]
    calc
      _ ≤ (B * log x) / normSq x logVector := div_le_div_of_nonneg_right hdiff hD.le
      _ ≤ (B * log x) / (A * (log x) ^ 2) :=
        div_le_div_of_nonneg_left (mul_nonneg hB hl0.le) (mul_pos hA (sq_pos_of_pos hl0)) hd
      _ = _ := by field_simp
  · exact tendsto_log_atTop.const_div_atTop _

end

end Erdos1122.Spectral
