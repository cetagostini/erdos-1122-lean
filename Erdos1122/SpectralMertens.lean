module

public import Erdos1122.PrimeReciprocal
public import Erdos1122.AdditiveExpansion
public import Erdos1122.StrongAdditive
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Prime.Factorial

/-! # Mertens' first estimate and reciprocal-prime intervals -/

@[expose] public section

namespace Erdos1122.Spectral

open Finset Real Filter Topology MeasureTheory intervalIntegral

set_option autoImplicit false
noncomputable section

abbrev primes (x : ℝ) := Nat.primesLE ⌊x⌋₊

theorem mem_primes_iff {p : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    p ∈ primes x ↔ (p : ℝ) ≤ x ∧ p.Prime := by
  simp only [Nat.mem_primesLE, Nat.le_floor_iff hx]

theorem primes_mono : Monotone primes := fun _ _ h _ hp =>
  Nat.mem_primesLE.2 ⟨(Nat.mem_primesLE.1 hp).1.trans (Nat.floor_le_floor h),
    Nat.prime_of_mem_primesLE hp⟩

def logTailBound : ℝ := 24 * ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ)

theorem logTailBound_nonneg : 0 ≤ logTailBound := by
  unfold logTailBound
  exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)

theorem prime_log_tail_bound (x : ℝ) :
    (∑ p ∈ primes x, (2 * log p + (log p) ^ 2) / (p : ℝ) ^ 2) ≤ logTailBound := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.2 (by norm_num)
  calc
    _ ≤ ∑ p ∈ primes x, 24 * (1 / (p : ℝ) ^ (3 / 2 : ℝ)) := by
      apply sum_le_sum
      intro p hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le
      have hp0 : 0 < (p : ℝ) := by linarith
      have hlog := log_le_rpow_div hp0.le (by norm_num : (0 : ℝ) < 1 / 4)
      have hroot := Real.one_le_rpow hp1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hroot_sq : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (p : ℝ) ^ (1 / 2 : ℝ) := by
        rw [pow_two, ← Real.rpow_add hp0]
        norm_num
      have hnum : 2 * log p + (log p) ^ 2 ≤ 24 * (p : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← hroot_sq]
        have hsq := pow_le_pow_left₀ (log_nonneg hp1)
          (show log p ≤ 4 * (p : ℝ) ^ (1 / 4 : ℝ) by linarith) 2
        nlinarith only [hlog, hroot, hsq,
          mul_nonneg (sub_nonneg.mpr hroot) (Real.rpow_nonneg hp0.le (1 / 4 : ℝ))]
      refine (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans_eq ?_
      have he : (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) ^ 2 := by
        rw [← Real.rpow_add hp0]
        norm_num
      have hpow : 0 < (p : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hp0 _
      field_simp
      linarith only [he]
    _ ≤ logTailBound := by
      rw [← mul_sum, logTailBound]
      exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun _ _ => by positivity)) (by norm_num)

private theorem log_factorial_bounds (n : ℕ) :
    (n : ℝ) * log n - n ≤ log (n.factorial : ℝ) ∧
      log (n.factorial : ℝ) ≤ (n : ℝ) * log n := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      norm_num
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hsucc : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hdiff := log_le_sub_one_of_pos (div_pos hsucc hn0)
    rw [log_div hsucc.ne' hn0.ne', add_div, div_self hn0.ne', add_sub_cancel_left] at hdiff
    have hdiff' := (le_div_iff₀ hn0).1 hdiff
    have hmono := log_le_log hn0 (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)
    have hmono' := mul_le_mul_of_nonneg_left hmono hn0.le
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      log_mul hsucc.ne' (by exact_mod_cast (Nat.factorial_pos n).ne')]
    constructor <;> nlinarith only [ih.1, ih.2, hdiff', hmono']

private theorem factorial_prime_sum (n : ℕ) :
    log (n.factorial : ℝ) = ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p : ℝ) * log p := by
  rw [log_factorization_sum _ (Nat.factorial_pos n)]
  apply sum_subset
  · intro p hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.1 hp
    exact Nat.mem_primesLE.2 ⟨hpp.dvd_factorial.1 hpd, hpp⟩
  · intro p _ hp
    rw [Finsupp.notMem_support_iff.1 hp, Nat.cast_zero, zero_mul]

private theorem legendre_bounds {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    (n : ℝ) / p - 1 ≤ n.factorial.factorization p ∧
      (n.factorial.factorization p : ℝ) ≤ (n : ℝ) / p + (n : ℝ) * (2 / (p : ℝ) ^ 2) := by
  have hlog : Nat.log p n < n + 1 :=
    (Nat.log_lt_of_lt_pow hn.ne' (Nat.lt_pow_self hp.one_lt)).trans_le (Nat.le_succ n)
  have he : Ico 1 (n + 1) = {1} ∪ Icc 2 n := by
    ext k
    simp only [mem_Ico, mem_union, mem_singleton, mem_Icc]
    omega
  rw [Nat.factorization_factorial hp hlog, he, sum_union (by simp), sum_singleton, pow_one, Nat.cast_add]
  constructor
  · have hh := Nat.lt_floor_add_one ((n : ℝ) / p)
    rw [Nat.floor_div_natCast, Nat.floor_natCast] at hh
    linarith [show (0 : ℝ) ≤ (∑ i ∈ Icc 2 n, n / p ^ i : ℕ) by positivity]
  · have htail : ((∑ i ∈ Icc 2 n, n / p ^ i : ℕ) : ℝ) ≤ (n : ℝ) * (2 / (p : ℝ) ^ 2) := by
      calc
        _ ≤ ∑ i ∈ Icc 2 n, (n : ℝ) / (p : ℝ) ^ i := by
          rw [Nat.cast_sum]
          exact sum_le_sum fun i _ => by simpa only [Nat.cast_pow] using (Nat.cast_div_le (m := n) (n := p ^ i))
        _ = (n : ℝ) * ∑ i ∈ Icc 2 n, 1 / (p : ℝ) ^ i := by simp [mul_sum, div_eq_mul_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_prime_power_sum_le p 2 n hp.two_le) (by positivity)
    exact add_le_add Nat.cast_div_le htail

def mertensConstant : ℝ := log 4 + logTailBound + 2

theorem mertensConstant_pos : 0 < mertensConstant := by
  unfold mertensConstant
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4), logTailBound_nonneg]

/-- Mertens' first theorem, with a uniform additive error. -/
theorem mertens_first (x : ℝ) (hx : 1 ≤ x) :
    |primeLogMoment x - log x| ≤ mertensConstant := by
  let n := ⌊x⌋₊
  have hn : 0 < n := Nat.one_le_floor_iff x |>.2 hx
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hfloor : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hdiff : log x - log n ≤ 1 := by
    have h := log_le_sub_one_of_pos (div_pos (by linarith : 0 < x) hn0)
    rw [log_div (by linarith : x ≠ 0) hn0.ne'] at h
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hxdiv : x / (n : ℝ) ≤ 2 := (div_le_iff₀ hn0).2 (by linarith)
    linarith
  have hlog := log_le_log hn0 hnx
  have hf := log_factorial_bounds n
  have hF := factorial_prime_sum n
  have hθ : (∑ p ∈ Nat.primesLE n, log (p : ℝ)) ≤ log 4 * (n : ℝ) := by
    rw [← show Chebyshev.theta (n : ℝ) = ∑ p ∈ Nat.primesLE n, log (p : ℝ) from by
      simp [Chebyshev.theta_eq_sum_primesLE]]
    exact Chebyshev.theta_le_log4_mul_x hn0.le
  have hlower : (n : ℝ) * primeLogMoment x - ∑ p ∈ Nat.primesLE n, log (p : ℝ) ≤
      log (n.factorial : ℝ) := by
    rw [hF, primeLogMoment, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro p hp
    have hp' := Nat.prime_of_mem_primesLE hp
    have h := mul_le_mul_of_nonneg_right (legendre_bounds hn hp').1
      (log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp'.one_lt.le))
    convert h using 1
    ring
  have hupper : log (n.factorial : ℝ) ≤ (n : ℝ) * (primeLogMoment x + logTailBound) := by
    rw [hF, primeLogMoment, mul_add, mul_sum]
    calc
      _ ≤ ∑ p ∈ Nat.primesLE n, ((n : ℝ) / p + (n : ℝ) * (2 / (p : ℝ) ^ 2)) * log p := by
        exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (legendre_bounds hn (Nat.prime_of_mem_primesLE hp)).2
          (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le))
      _ = (∑ p ∈ Nat.primesLE n, (n : ℝ) * (log p / p)) +
          (n : ℝ) * ∑ p ∈ Nat.primesLE n, 2 * log p / (p : ℝ) ^ 2 := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_left _ hn0.le
        refine le_trans ?_ (prime_log_tail_bound x)
        exact sum_le_sum fun p _ => div_le_div_of_nonneg_right
          (le_add_of_nonneg_right (sq_nonneg (log p))) (sq_nonneg (p : ℝ))
  have ha : primeLogMoment x ≤ log n + log 4 := by
    apply le_of_mul_le_mul_left ?_ hn0
    linarith [hf.2, hlower, hθ]
  have hb : log n - 1 ≤ primeLogMoment x + logTailBound := by
    apply le_of_mul_le_mul_left ?_ hn0
    linarith [hf.1, hupper]
  unfold mertensConstant
  exact abs_le.2 ⟨by linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 4)],
    by linarith [logTailBound_nonneg]⟩

private theorem primeLogMoment_mono : Monotone primeLogMoment := by
  intro x y hxy
  unfold primeLogMoment
  exact sum_le_sum_of_subset_of_nonneg (primes_mono hxy) fun p hp _ =>
    div_nonneg (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le)) (by positivity)

private theorem primeHarmonic_eq_sum (x : ℝ) :
    primeHarmonic x = ∑ n ∈ Icc 0 ⌊x⌋₊,
      (log n)⁻¹ * (if n.Prime then log n / (n : ℝ) else 0) := by
  unfold primeHarmonic
  rw [Nat.primesLE_eq_filter_Icc_zero, sum_filter]
  apply sum_congr rfl
  intro n _
  split_ifs with h
  · have hl := (log_pos (by exact_mod_cast h.one_lt : (1 : ℝ) < n)).ne'
    field_simp
  · simp

private theorem harmonic_abel (x y : ℝ) (hy : 2 ≤ y) (hyx : y ≤ x) :
    primeHarmonic x - primeHarmonic y =
      primeLogMoment x / log x - primeLogMoment y / log y +
        ∫ t in y..x, primeLogMoment t * (t⁻¹ / (log t) ^ 2) := by
  let a : ℕ → ℝ := fun n => if n.Prime then log n / (n : ℝ) else 0
  have he : Icc 0 ⌊x⌋₊ = Icc 0 ⌊y⌋₊ ∪ Ioc ⌊y⌋₊ ⌊x⌋₊ := by
    ext n
    simp only [mem_union, mem_Icc, mem_Ioc]
    have := Nat.floor_le_floor hyx
    omega
  have hd : Disjoint (Icc 0 ⌊y⌋₊) (Ioc ⌊y⌋₊ ⌊x⌋₊) := by
    apply disjoint_left.2
    intro n hn hm
    simp only [mem_Icc, mem_Ioc] at hn hm
    omega
  have hdif (t : ℝ) (ht : t ∈ Set.Icc y x) :
      HasDerivAt (fun t : ℝ => (log t)⁻¹) (-(t⁻¹ / (log t) ^ 2)) t := by
    have ht1 : 1 < t := by linarith [ht.1]
    have h := (hasDerivAt_log (show t ≠ 0 by linarith)).inv (log_pos ht1).ne'
    change HasDerivAt ((log : ℝ → ℝ)⁻¹) (-(t⁻¹ / (log t) ^ 2)) t
    simpa only [neg_div] using h
  have hc : ContinuousOn (fun t : ℝ => -(t⁻¹ / (log t) ^ 2)) (Set.Icc y x) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
    have hl2 := pow_ne_zero 2 hl
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  rw [primeHarmonic_eq_sum, primeHarmonic_eq_sum, he, sum_union hd, add_sub_cancel_left]
  rw [sum_mul_eq_sub_sub_integral_mul a (by linarith : 0 ≤ y) hyx
    (fun t ht => (hdif t ht).differentiableAt)
    (hc.integrableOn_Icc.congr_fun (fun t ht => (hdif t ht).deriv.symm) measurableSet_Icc)]
  rw [← intervalIntegral.integral_of_le hyx]
  have hsum (t : ℝ) : (∑ n ∈ Icc 0 ⌊t⌋₊, a n) = primeLogMoment t := by
    simp only [a, primeLogMoment, Nat.primesLE_eq_filter_Icc_zero, sum_filter]
  simp_rw [hsum]
  have hi : (∫ t in y..x, deriv (fun t : ℝ => (log t)⁻¹) t * primeLogMoment t) =
      -(∫ t in y..x, primeLogMoment t * (t⁻¹ / (log t) ^ 2)) := by
    rw [← intervalIntegral.integral_neg]
    apply integral_congr
    intro t ht
    dsimp only
    rw [(hdif t (by simpa [Set.uIcc_of_le hyx] using ht)).deriv]
    ring
  rw [hi]
  simp [div_eq_mul_inv, mul_comm]

/-- Partial summation retains the leading constant one in reciprocal-prime intervals. -/
theorem harmonic_interval_upper (x y : ℝ) (hy : 2 ≤ y) (hyx : y ≤ x) :
    primeHarmonic x - primeHarmonic y ≤ log (log x / log y) + 2 * mertensConstant / log y := by
  have hy1 : 1 < y := by linarith
  have hx1 := hy1.trans_le hyx
  have hlx := log_pos hx1
  have hly := log_pos hy1
  have hc (j : ℕ) : ContinuousOn (fun t : ℝ => t⁻¹ / (log t) ^ j) (Set.uIcc y x) := by
    rw [Set.uIcc_of_le hyx]
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog := pow_ne_zero j (log_pos (hy1.trans_le ht.1)).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hc1 : ContinuousOn (fun t : ℝ => t⁻¹ / log t) (Set.uIcc y x) := by simpa using hc 1
  have hi := integral_mono_on (μ := volume) hyx
    (primeLogMoment_mono.intervalIntegrable.mul_continuousOn (hc 2))
    (hc1.add ((hc 2).const_mul mertensConstant)).intervalIntegrable (fun t ht => by
      have ht1 := hy1.trans_le ht.1
      have ht0 : 0 < t := by linarith
      have htlog := log_pos ht1
      have h := (abs_le.1 (mertens_first t ht1.le)).2
      calc
        _ ≤ (log t + mertensConstant) * (t⁻¹ / (log t) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by dsimp; field_simp)
  simp only [Pi.add_apply] at hi
  rw [intervalIntegral.integral_add hc1.intervalIntegrable ((hc 2).const_mul mertensConstant).intervalIntegrable,
    intervalIntegral.integral_const_mul, integral_inv_div_log hy1 hx1, integral_inv_div_log_sq hy1 hx1] at hi
  have hxup := (div_le_div_of_nonneg_right (abs_le.1 (mertens_first x hx1.le)).2 hlx.le)
  have hylow := (div_le_div_of_nonneg_right (abs_le.1 (mertens_first y hy1.le)).1 hly.le)
  rw [sub_div, div_self hlx.ne'] at hxup
  rw [sub_div, div_self hly.ne'] at hylow
  rw [harmonic_abel x y hy hyx, log_div hlx.ne' hly.ne']
  simp only [div_eq_mul_inv] at hi hxup hylow ⊢
  linarith

theorem harmonic_nonneg (x : ℝ) : 0 ≤ primeHarmonic x :=
  sum_nonneg fun _ _ => by positivity

theorem harmonic_mono : Monotone primeHarmonic := by
  intro x y hxy
  exact sum_le_sum_of_subset_of_nonneg (primes_mono hxy) fun _ _ _ => by positivity

theorem harmonic_upper (x : ℝ) (hx : 2 ≤ x) :
    primeHarmonic x ≤ log (log x) + (primeHarmonic 2 - log (log 2) + 2 * mertensConstant / log 2) := by
  have hb := harmonic_interval_upper x 2 le_rfl hx
  rw [log_div (log_pos (show 1 < x by linarith)).ne' (by positivity)] at hb
  linarith

private theorem log_div_self_tendsto_zero : Tendsto (fun y : ℝ => log y / y) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun y : ℝ => 2 / y ^ (1 / 2 : ℝ))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    exact div_nonneg (log_nonneg hy) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hy0 : 0 < y := by linarith
    calc
      _ ≤ (y ^ (1 / 2 : ℝ) / (1 / 2)) / y := div_le_div_of_nonneg_right
        (log_le_rpow_div hy0.le (by norm_num)) hy0.le
      _ = _ := by
        have he : y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = y := by
          rw [← Real.rpow_add hy0]
          norm_num
        have hy' := (Real.rpow_pos_of_pos hy0 (1 / 2 : ℝ)).ne'
        field_simp
        linarith only [he]
  · exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_div_atTop 2

theorem harmonic_div_log_tendsto_zero :
    Tendsto (fun x : ℝ => primeHarmonic x / log x) atTop (𝓝 0) := by
  let C := primeHarmonic 2 - log (log 2) + 2 * mertensConstant / log 2
  apply squeeze_zero' (g := fun x => log (log x) / log x + C / log x)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact div_nonneg (harmonic_nonneg x) (log_nonneg (by linarith))
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [← add_div]
    exact div_le_div_of_nonneg_right (harmonic_upper x hx) (log_nonneg (by linarith))
  · simpa only [add_zero, Function.comp_apply] using
      (log_div_self_tendsto_zero.comp tendsto_log_atTop).add (tendsto_log_atTop.const_div_atTop C)

end

end Erdos1122.Spectral
