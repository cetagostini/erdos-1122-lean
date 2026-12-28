module

public import Erdos1122.SpectralOperator
public import Erdos1122.FiniteCounting

/-! # Exact second moment with all floor errors retained -/

@[expose] public section

namespace Erdos1122.Spectral

open Finset Real Statements

set_option autoImplicit false
noncomputable section

def smallPairs (x : ℝ) : Finset (ℕ × ℕ) :=
  (primePairs x).filter fun z => z.1 ≠ z.2 ∧ (z.1 : ℝ) * z.2 ≤ x

def largeDiagonal (x : ℝ) : Finset ℕ := (primes x).filter fun p => x < (p : ℝ) ^ 2

def primeCount (x : ℝ) : ℝ := (primes x).card

def diagonalTail (x : ℝ) : ℝ := ∑ p ∈ largeDiagonal x, 1 / (p : ℝ) ^ 2

def errorRate (x : ℝ) : ℝ :=
  diagonalTail x + primeCount x / x + ((smallPairs x).card : ℝ) / x +
    2 * (primeCount x / x) * primeHarmonic x

def coeffCenter (x : ℝ) (v : ℕ → ℝ) : ℝ := ∑ p ∈ primes x, v p / (p : ℝ)

private def indicator (d n : ℕ) : ℝ := if d ∣ n then 1 else 0

def multipleCount (n d : ℕ) : ℝ := ((n / d : ℕ) : ℝ)

def roundingError (n d : ℕ) : ℝ := multipleCount n d - (n : ℝ) / (d : ℝ)

private theorem roundingError_abs_le (n d : ℕ) : |roundingError n d| ≤ 1 := by
  have h := Nat.lt_floor_add_one ((n : ℝ) / (d : ℝ))
  rw [Nat.floor_div_natCast, Nat.floor_natCast] at h
  have hb : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := Nat.cast_div_le
  unfold roundingError multipleCount
  exact abs_le.2 ⟨by linarith, by linarith⟩

def linearError (x : ℝ) (v : ℕ → ℝ) : ℝ :=
  ∑ p ∈ primes x, v p * roundingError ⌊x⌋₊ p

def diagonalError (x : ℝ) (v : ℕ → ℝ) : ℝ :=
  ∑ p ∈ primes x, v p ^ 2 * roundingError ⌊x⌋₊ p

def pairError (x : ℝ) (v : ℕ → ℝ) : ℝ :=
  ∑ z ∈ smallPairs x, v z.1 * v z.2 * roundingError ⌊x⌋₊ (z.1 * z.2)

def diagonalCorrection (x : ℝ) (v : ℕ → ℝ) : ℝ :=
  ∑ p ∈ largeDiagonal x, (v p / (p : ℝ)) ^ 2

/-- The diagonal and off-diagonal floor errors, the missing diagonal of the
large-prime form, and the cross term from subtracting the prime center. -/
def momentError (x : ℝ) (v : ℕ → ℝ) : ℝ :=
  diagonalError x v + pairError x v + (⌊x⌋₊ : ℝ) * diagonalCorrection x v -
    2 * coeffCenter x v * linearError x v

private theorem sum_indicator (n d : ℕ) : (∑ m ∈ Ioc 0 n, indicator d m) = multipleCount n d := by
  unfold indicator multipleCount
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.Ioc_filter_dvd_card_eq_div]

private theorem indicator_pair_sum (n p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (∑ m ∈ Ioc 0 n, indicator p m * indicator q m) =
      if p = q then multipleCount n p else multipleCount n (p * q) := by
  by_cases he : p = q
  · subst q
    rw [ite_eq_left rfl, ← sum_indicator]
    apply sum_congr rfl
    intro m _
    unfold indicator
    split_ifs <;> norm_num
  · rw [ite_eq_right he, ← sum_indicator]
    apply sum_congr rfl
    intro m _
    have hd : p * q ∣ m ↔ p ∣ m ∧ q ∣ m := by
      refine ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩, fun h => ?_⟩
      exact ((Nat.coprime_primes hp hq).2 he).mul_dvd_of_dvd_of_dvd h.1 h.2
    simp only [indicator, hd]
    split_ifs <;> simp_all

private theorem divisorSum_indicator (P : Finset ℕ) (v : ℕ → ℝ) (m : ℕ) :
    divisorSum P v m = ∑ p ∈ P, v p * indicator p m := by
  rw [divisorSum]
  simp only [indicator, mul_ite, mul_one, mul_zero]

private theorem sum_diagonal (P : Finset ℕ) (a : ℕ → ℝ) :
    (∑ z ∈ P ×ˢ P, if z.1 = z.2 then a z.1 else 0) = ∑ p ∈ P, a p := by
  rw [sum_product]
  exact sum_congr rfl fun p hp => by simp [hp]

private theorem sum_raw (x : ℝ) (v : ℕ → ℝ) :
    (∑ m ∈ Ioc 0 ⌊x⌋₊, divisorSum (primes x) v m) =
      (⌊x⌋₊ : ℝ) * coeffCenter x v + linearError x v := by
  simp_rw [divisorSum_indicator]
  rw [sum_comm]
  simp_rw [← mul_sum, sum_indicator]
  unfold coeffCenter linearError roundingError
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => by ring

private theorem sum_raw_square (x : ℝ) (hx : 0 ≤ x) (v : ℕ → ℝ) :
    (∑ m ∈ Ioc 0 ⌊x⌋₊, (divisorSum (primes x) v m) ^ 2) =
      (∑ p ∈ primes x, v p ^ 2 * multipleCount ⌊x⌋₊ p) +
        ∑ z ∈ smallPairs x, v z.1 * v z.2 * multipleCount ⌊x⌋₊ (z.1 * z.2) := by
  have hsq (m : ℕ) : (divisorSum (primes x) v m) ^ 2 =
      ∑ z ∈ primePairs x, (v z.1 * v z.2) * (indicator z.1 m * indicator z.2 m) := by
    rw [divisorSum_indicator, pow_two, sum_mul, sum_product (primes x) (primes x)]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    exact sum_congr rfl fun q _ => by dsimp only; ring
  simp_rw [hsq]
  rw [sum_comm]
  simp_rw [← mul_sum]
  have he (z : ℕ × ℕ) (hz : z ∈ primePairs x) :
      v z.1 * v z.2 * (∑ m ∈ Ioc 0 ⌊x⌋₊, indicator z.1 m * indicator z.2 m) =
        (if z.1 = z.2 then v z.1 ^ 2 * multipleCount ⌊x⌋₊ z.1 else 0) +
        (if z.1 ≠ z.2 ∧ (z.1 : ℝ) * z.2 ≤ x then v z.1 * v z.2 * multipleCount ⌊x⌋₊ (z.1 * z.2) else 0) := by
    obtain ⟨hp, hq⟩ := mem_product.1 hz
    rw [indicator_pair_sum _ _ _ (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq)]
    by_cases h : z.1 = z.2
    · simp [h, pow_two]
    by_cases hle : (z.1 : ℝ) * z.2 ≤ x
    · simp [h, hle]
    have hlt : ⌊x⌋₊ < z.1 * z.2 := by
      apply lt_of_not_ge
      intro hge
      apply hle
      simpa only [Nat.cast_mul] using (Nat.le_floor_iff hx).1 hge
    simp [h, hle, multipleCount, Nat.div_eq_of_lt hlt]
  calc
    _ = ∑ z ∈ primePairs x,
        ((if z.1 = z.2 then v z.1 ^ 2 * multipleCount ⌊x⌋₊ z.1 else 0) +
          (if z.1 ≠ z.2 ∧ (z.1 : ℝ) * z.2 ≤ x then v z.1 * v z.2 * multipleCount ⌊x⌋₊ (z.1 * z.2) else 0)) :=
      sum_congr rfl he
    _ = _ := by
      rw [sum_add_distrib, sum_diagonal (primes x) (fun p => v p ^ 2 * multipleCount ⌊x⌋₊ p), ← sum_filter]
      rfl

private theorem square_center_parts (x : ℝ) (v : ℕ → ℝ) :
    coeffCenter x v ^ 2 + diagonalCorrection x v =
      largePrimeForm x v + (∑ z ∈ smallPairs x, (v z.1 / z.1) * (v z.2 / z.2)) +
        ∑ p ∈ primes x, (v p / (p : ℝ)) ^ 2 := by
  let a := fun p : ℕ => v p / (p : ℝ)
  have hcenter : coeffCenter x v ^ 2 = ∑ z ∈ primePairs x, a z.1 * a z.2 := by
    rw [coeffCenter, pow_two, sum_mul, sum_product (primes x) (primes x)]
    exact sum_congr rfl fun p _ => mul_sum _ a (a p)
  rw [hcenter, largePrimeForm, largePairs, smallPairs, sum_filter, sum_filter]
  rw [← sum_diagonal (primes x) (fun p => (v p / (p : ℝ)) ^ 2)]
  rw [diagonalCorrection, largeDiagonal, sum_filter,
    ← sum_diagonal (primes x) (fun p => if x < (p : ℝ) ^ 2 then (v p / (p : ℝ)) ^ 2 else 0)]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  by_cases he : z.1 = z.2
  · simp [he, a, pow_two, add_comm]
  · by_cases h : x < (z.1 : ℝ) * z.2
    · simp [he, h, h.not_ge, a]
    · simp [he, h, le_of_not_gt h, a]

private theorem normSq_eq_sub (x : ℝ) (v : ℕ → ℝ) :
    normSq x v = (∑ p ∈ primes x, v p ^ 2 / (p : ℝ)) - ∑ p ∈ primes x, (v p / (p : ℝ)) ^ 2 := by
  rw [normSq, ← sum_sub_distrib]
  exact sum_congr rfl fun p _ => by unfold weight; ring

private theorem exact_second_moment (x : ℝ) (hx : 0 ≤ x) (v : ℕ → ℝ) :
    (∑ m ∈ Ioc 0 ⌊x⌋₊, (divisorSum (primes x) v m - coeffCenter x v) ^ 2) =
      (⌊x⌋₊ : ℝ) * (normSq x v - largePrimeForm x v) + momentError x v := by
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc (2 : ℝ), ← mul_sum,
    sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
  rw [sum_raw_square x hx v, ← sum_mul, sum_raw, normSq_eq_sub, momentError]
  have hd : (∑ p ∈ primes x, v p ^ 2 * multipleCount ⌊x⌋₊ p) =
      (⌊x⌋₊ : ℝ) * (∑ p ∈ primes x, v p ^ 2 / (p : ℝ)) + diagonalError x v := by
    rw [diagonalError, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by unfold roundingError; ring
  have hq : (∑ z ∈ smallPairs x, v z.1 * v z.2 * multipleCount ⌊x⌋₊ (z.1 * z.2)) =
      (⌊x⌋₊ : ℝ) * (∑ z ∈ smallPairs x, (v z.1 / z.1) * (v z.2 / z.2)) + pairError x v := by
    rw [pairError, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    rw [roundingError, div_mul_div_comm, Nat.cast_mul]
    ring
  rw [hd, hq]
  have hh := congrArg (fun t : ℝ => (⌊x⌋₊ : ℝ) * t) (square_center_parts x v)
  linear_combination -hh

private theorem momentError_bound (x : ℝ) (v : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hv : ∀ p ∈ primes x, |v p| ≤ K) :
    |momentError x v| ≤ K ^ 2 * ((⌊x⌋₊ : ℝ) * diagonalTail x + primeCount x +
      (smallPairs x).card + 2 * primeCount x * primeHarmonic x) := by
  have hcenter : |coeffCenter x v| ≤ K * primeHarmonic x := by
    rw [coeffCenter, primeHarmonic, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => by
      rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ p from Nat.cast_nonneg p), ← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (hv p hp) (by positivity))
  have hl : |linearError x v| ≤ K * primeCount x := by
    unfold linearError primeCount
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _p ∈ primes x, K := sum_le_sum fun p hp => by
        rw [abs_mul]
        simpa using mul_le_mul (hv p hp) (roundingError_abs_le _ _) (abs_nonneg _) hK
      _ = _ := by simp [mul_comm]
  have hd : |diagonalError x v| ≤ K ^ 2 * primeCount x := by
    unfold diagonalError primeCount
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _p ∈ primes x, K ^ 2 := sum_le_sum fun p hp => by
        rw [abs_mul, ← sq_abs, abs_of_nonneg (sq_nonneg _)]
        simpa using mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hv p hp) 2)
          (roundingError_abs_le _ _) (abs_nonneg _) (sq_nonneg K)
      _ = _ := by simp [mul_comm]
  have hq : |pairError x v| ≤ K ^ 2 * ((smallPairs x).card : ℝ) := by
    unfold pairError
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _z ∈ smallPairs x, K ^ 2 := sum_le_sum fun z hz => by
        obtain ⟨hp, hq⟩ := mem_product.1 (mem_filter.1 hz).1
        rw [abs_mul, abs_mul, pow_two]
        simpa using mul_le_mul (mul_le_mul (hv _ hp) (hv _ hq) (abs_nonneg _) hK)
          (roundingError_abs_le _ _) (abs_nonneg _) (mul_nonneg hK hK)
      _ = _ := by simp [mul_comm]
  have hc : diagonalCorrection x v ≤ K ^ 2 * diagonalTail x := by
    rw [diagonalCorrection, diagonalTail, mul_sum]
    apply sum_le_sum
    intro p hp
    rw [div_pow, ← sq_abs, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hv p (mem_filter.1 hp).1) 2) (sq_nonneg _)
  have hcross : |2 * coeffCenter x v * linearError x v| ≤ 2 * (K * primeHarmonic x) * (K * primeCount x) := by
    simp only [abs_mul, Nat.abs_ofNat]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hcenter (by norm_num)) hl (abs_nonneg _)
      (mul_nonneg (by norm_num) ((abs_nonneg _).trans hcenter))
  unfold momentError
  calc
    _ ≤ |diagonalError x v + pairError x v + (⌊x⌋₊ : ℝ) * diagonalCorrection x v| +
        |2 * coeffCenter x v * linearError x v| := by
      simpa only [abs_neg, sub_eq_add_neg] using abs_add_le
        (diagonalError x v + pairError x v + (⌊x⌋₊ : ℝ) * diagonalCorrection x v)
        (-(2 * coeffCenter x v * linearError x v))
    _ ≤ (K ^ 2 * primeCount x + K ^ 2 * (smallPairs x).card +
          (⌊x⌋₊ : ℝ) * (K ^ 2 * diagonalTail x)) + 2 * (K * primeHarmonic x) * (K * primeCount x) := by
      apply add_le_add _ hcross
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hd hq)) ?_)
      rw [abs_of_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

/-- The exact prime-centered second moment for bounded coefficients. The count
of ordered off-diagonal pairs enters only when the product is at most the cutoff. -/
theorem second_moment_identity (x : ℝ) (hx : 0 ≤ x) (v : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hv : ∀ p ∈ primes x, |v p| ≤ K) :
    (∑ m ∈ Ioc 0 ⌊x⌋₊, (divisorSum (primes x) v m - coeffCenter x v) ^ 2) =
      (⌊x⌋₊ : ℝ) * (normSq x v - largePrimeForm x v) + momentError x v ∧
    |momentError x v| ≤ K ^ 2 * ((⌊x⌋₊ : ℝ) * diagonalTail x + primeCount x +
      (smallPairs x).card + 2 * primeCount x * primeHarmonic x) :=
  ⟨exact_second_moment x hx v, momentError_bound x v K hK hv⟩

theorem normalized_momentError_bound (x : ℝ) (hx : 0 < x) (v : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hv : ∀ p ∈ primes x, |v p| ≤ K) :
    |momentError x v / x| ≤ K ^ 2 * errorRate x := by
  rw [abs_div, abs_of_pos hx]
  apply (div_le_iff₀ hx).2
  apply (momentError_bound x v K hK hv).trans
  have h := mul_le_mul_of_nonneg_right (Nat.floor_le hx.le)
    (show 0 ≤ diagonalTail x from sum_nonneg fun _ _ => by positivity)
  have hid : K ^ 2 * errorRate x * x = K ^ 2 * (x * diagonalTail x + primeCount x +
      (smallPairs x).card + 2 * primeCount x * primeHarmonic x) := by
    unfold errorRate
    field_simp
  rw [hid]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [h]

end

end Erdos1122.Spectral
