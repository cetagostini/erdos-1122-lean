module

public import Erdos1122.MixedMoment
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Turán–Kubilius and the mixed tail-prime moment without Ruzsa -/

@[expose] public section

namespace Erdos1122.TK

open Finset Real Filter Topology
open Statements

set_option autoImplicit false
noncomputable section

attribute [local instance] Classical.propDecidable

private theorem primesLE_subset_interval (N : ℕ) : Nat.primesLE N ⊆ Icc 1 N := by
  intro p hp
  exact mem_Icc.2 ⟨(Nat.prime_of_mem_primesLE hp).pos, (Nat.mem_primesLE.1 hp).1⟩

private theorem interval_card_le {P : Finset ℕ} {X : ℝ} (hX : 0 ≤ X)
    (hP : P ⊆ Icc 1 ⌊X⌋₊) : (P.card : ℝ) ≤ X := by
  have hcard : P.card ≤ ⌊X⌋₊ := by simpa [Nat.card_Icc] using card_le_card hP
  exact (show (P.card : ℝ) ≤ (⌊X⌋₊ : ℝ) by exact_mod_cast hcard).trans (Nat.floor_le hX)

private theorem prime_reciprocal_sum_le (X : ℝ) (hX : 1 ≤ X) :
    (∑ p ∈ Nat.primesLE ⌊X⌋₊, 1 / (p : ℝ)) ≤ 1 + log X := by
  have hX0 : 0 ≤ X := by linarith
  have hN : 1 ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast (Nat.le_floor_iff hX0).2 (by exact_mod_cast hX)
  calc
    _ ≤ ∑ p ∈ Icc 1 ⌊X⌋₊, 1 / (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (primesLE_subset_interval _) (fun _ _ _ => by positivity)
    _ ≤ 1 + log (⌊X⌋₊ : ℝ) := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
        using harmonic_le_one_add_log ⌊X⌋₊
    _ ≤ _ := add_le_add_right (log_le_log (by linarith) (Nat.floor_le hX0)) 1

/-- The factor in the error term is bounded using Chebyshev, not the prime number theorem. -/
private theorem prime_card_mul_reciprocal_sum_le (X : ℝ) (hX : 1 ≤ X) :
    ((Nat.primesLE ⌊X⌋₊).card : ℝ) * (∑ p ∈ Nat.primesLE ⌊X⌋₊, 1 / (p : ℝ)) ≤ 9 * X := by
  let P := Nat.primesLE ⌊X⌋₊
  let S := P.filter (fun p : ℕ => (p : ℝ) ≤ sqrt X)
  let L := P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ sqrt X)
  have hX0 : 0 ≤ X := by linarith
  have hroot : 0 < sqrt X := sqrt_pos.2 (by linarith)
  have hlogroot := log_sqrt hX0
  have hsmall : (S.card : ℝ) ≤ sqrt X := by
    apply interval_card_le hroot.le
    intro p hp
    obtain ⟨hp, hpX⟩ := mem_filter.1 hp
    exact mem_Icc.2 ⟨(Nat.prime_of_mem_primesLE hp).pos, (Nat.le_floor_iff hroot.le).2 hpX⟩
  have hsmall_log : (S.card : ℝ) * log X ≤ 2 * X := by
    have hl : log X ≤ 2 * sqrt X := by linarith [log_le_sub_one_of_pos hroot]
    have hb := mul_le_mul hsmall hl (log_nonneg hX) hroot.le
    nlinarith only [hb, sq_sqrt hX0]
  have hlarge_log : (L.card : ℝ) * log X ≤ 2 * Chebyshev.theta X := by
    calc
      _ = ∑ p ∈ L, log X := by simp [nsmul_eq_mul]
      _ ≤ ∑ p ∈ L, 2 * log (p : ℝ) := by
        apply sum_le_sum
        intro p hp
        have hl := log_le_log hroot (le_of_lt (lt_of_not_ge (mem_filter.1 hp).2))
        linarith
      _ ≤ ∑ p ∈ P, 2 * log (p : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro p hp _
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le
        exact mul_nonneg (by norm_num) (log_nonneg hp1)
      _ = _ := by rw [Chebyshev.theta_eq_sum_primesLE, mul_sum]
  have htheta : Chebyshev.theta X ≤ 3 * X := by
    have hl := log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    norm_num at hl
    exact (Chebyshev.theta_le_log4_mul_x hX0).trans (mul_le_mul_of_nonneg_right hl hX0)
  have hsplit : (S.card : ℝ) + (L.card : ℝ) = (P.card : ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := P) (fun p : ℕ => (p : ℝ) ≤ sqrt X))
  have hcount_log : (P.card : ℝ) * log X ≤ 8 * X := by
    rw [← hsplit, add_mul]
    linarith only [hsmall_log, hlarge_log, htheta]
  have hcount : (P.card : ℝ) ≤ X := interval_card_le hX0 (primesLE_subset_interval _)
  calc
    _ ≤ (P.card : ℝ) * (1 + log X) :=
      mul_le_mul_of_nonneg_left (prime_reciprocal_sum_le X hX) (by positivity)
    _ ≤ _ := by rw [mul_add, mul_one]; linarith only [hcount, hcount_log]

private theorem sum_multiples_le (X : ℝ) (hX : 0 ≤ X) (d : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (∑ n ∈ Ioc 0 ⌊X⌋₊, if d ∣ n then c else 0) ≤ c * (X / (d : ℝ)) := by
  have he : (∑ n ∈ Ioc 0 ⌊X⌋₊, if d ∣ n then c else 0) = c * (⌊X / (d : ℝ)⌋₊ : ℝ) := by
    simpa only [divisorSum, sum_singleton, Nat.floor_div_natCast] using
      divisorSum_initial_sum {d} (fun _ => c) ⌊X⌋₊
  rw [he]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hc

private theorem divisorSum_square_sum_le (P : Finset ℕ) (a : ℕ → ℝ)
    (hP : ∀ p ∈ P, p.Prime) (ha : ∀ p, 0 ≤ a p) (X : ℝ) (hX : 0 ≤ X) :
    (∑ n ∈ Ioc 0 ⌊X⌋₊, divisorSum P a n ^ 2) ≤
      X * ((∑ p ∈ P, a p ^ 2 / (p : ℝ)) + (∑ p ∈ P, a p / (p : ℝ)) ^ 2) := by
  calc
    _ = ∑ n ∈ Ioc 0 ⌊X⌋₊, ∑ p ∈ P, ∑ q ∈ P,
        if p ∣ n ∧ q ∣ n then a p * a q else 0 := by
      apply sum_congr rfl
      intro n _
      rw [divisorSum, pow_two, sum_mul_sum]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      by_cases hp : p ∣ n <;> by_cases hq : q ∣ n <;> simp [hp, hq]
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Ioc 0 ⌊X⌋₊,
        if p ∣ n ∧ q ∣ n then a p * a q else 0 := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ p ∈ P, ∑ q ∈ P,
        ((if p = q then X * (a p ^ 2 / (p : ℝ)) else 0) + X * (a p / (p : ℝ) * (a q / (q : ℝ)))) := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      by_cases hpq : p = q
      · subst q
        simp only [and_self]
        have hquot := div_nonneg (ha p) (Nat.cast_nonneg p)
        calc
          _ ≤ (a p * a p) * (X / (p : ℝ)) := sum_multiples_le X hX p _ (mul_nonneg (ha p) (ha p))
          _ = X * (a p ^ 2 / (p : ℝ)) := by ring
          _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hX (mul_nonneg hquot hquot))
      · have hc := (Nat.coprime_primes (hP p hp) (hP q hq)).2 hpq
        have hd (n : ℕ) : p ∣ n ∧ q ∣ n ↔ p * q ∣ n :=
          ⟨fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2,
            fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩⟩
        simp only [hd, ite_eq_right hpq, zero_add]
        calc
          _ ≤ (a p * a q) * (X / ((p * q : ℕ) : ℝ)) :=
            sum_multiples_le X hX _ _ (mul_nonneg (ha p) (ha q))
          _ = _ := by push_cast; ring
    _ = _ := by
      rw [mul_add, pow_two (∑ p ∈ P, a p / (p : ℝ)), sum_mul_sum, mul_sum, mul_sum,
        ← sum_add_distrib]
      apply sum_congr rfl
      intro p hp
      rw [sum_add_distrib, sum_ite_eq, ite_eq_left hp, mul_sum]

private theorem divisorSum_sum_lower (P : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) (X : ℝ) :
    X * (∑ p ∈ P, a p / (p : ℝ)) - (∑ p ∈ P, a p) ≤
      ∑ n ∈ Ioc 0 ⌊X⌋₊, divisorSum P a n := by
  rw [divisorSum_initial_sum, mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro p _
  have hf := (Nat.lt_floor_add_one (X / (p : ℝ))).le
  rw [Nat.floor_div_natCast] at hf
  calc
    _ = a p * (X / (p : ℝ) - 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.2 hf) (ha p)

private theorem center_mul_coeff_sum_le (a : ℕ → ℝ) (X : ℝ) (hX : 1 ≤ X) :
    primeCenter a X * (∑ p ∈ Nat.primesLE ⌊X⌋₊, a p) ≤ 3 * X * primeMoment a X 2 := by
  let P := Nat.primesLE ⌊X⌋₊
  let V := primeMoment a X 2
  let W := ∑ p ∈ P, 1 / (p : ℝ)
  have hX0 : 0 ≤ X := by linarith
  have hV : 0 ≤ V := by unfold V primeMoment; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  have hcenter : (primeCenter a X) ^ 2 ≤ V * W := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul P (fun _ _ => by positivity) (fun _ _ => by positivity)
    intro p _
    rw [sq_abs]
    exact le_of_eq (by ring)
  have hcoeff : (∑ p ∈ P, a p) ^ 2 ≤ V * ((P.card : ℝ) * X) := by
    have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul P (r := a)
      (f := fun p => |a p| ^ 2 / (p : ℝ)) (g := fun _ => X)
      (fun _ _ => by positivity) (fun _ _ => hX0) (fun p hp => by
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero
        have hpX : (p : ℝ) ≤ X := (Nat.le_floor_iff hX0).1 (Nat.mem_primesLE.1 hp).1
        rw [sq_abs]
        calc
          _ = a p ^ 2 / (p : ℝ) * (p : ℝ) := (div_mul_cancel₀ _ hp0).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hpX (by positivity))
    simpa only [V, primeMoment, P, sum_const, nsmul_eq_mul] using hc
  change primeCenter a X * (∑ p ∈ P, a p) ≤ 3 * X * V
  refine le_of_sq_le_sq ?_ (by positivity)
  calc
    _ = primeCenter a X ^ 2 * (∑ p ∈ P, a p) ^ 2 := by ring
    _ ≤ (V * W) * (V * ((P.card : ℝ) * X)) :=
      mul_le_mul hcenter hcoeff (sq_nonneg _) (mul_nonneg hV hW)
    _ = ((P.card : ℝ) * W) * (X * V ^ 2) := by ring
    _ ≤ (9 * X) * (X * V ^ 2) :=
      mul_le_mul_of_nonneg_right (prime_card_mul_reciprocal_sum_le X hX) (by positivity)
    _ = _ := by ring

private theorem centered_divisorSum_nonneg_coeffs (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p)
    (X : ℝ) (hX : 1 ≤ X) :
    initialMean (fun n => (divisorSum (Nat.primesLE ⌊X⌋₊) a n - primeCenter a X) ^ 2) X ≤
      7 * primeMoment a X 2 := by
  let P := Nat.primesLE ⌊X⌋₊
  let y := divisorSum P a
  let ν := primeCenter a X
  let V := primeMoment a X 2
  have hX0 : 0 ≤ X := by linarith
  have hν : 0 ≤ ν := sum_nonneg (fun p _ => div_nonneg (ha p) (by positivity))
  have hfirst : X * ν - (∑ p ∈ P, a p) ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, y n :=
    divisorSum_sum_lower P a ha X
  have hsecond : (∑ n ∈ Ioc 0 ⌊X⌋₊, y n ^ 2) ≤ X * (V + ν ^ 2) := by
    simpa only [V, ν, primeMoment, primeCenter, sq_abs] using
      divisorSum_square_sum_le P a (fun _ => Nat.prime_of_mem_primesLE) ha X hX0
  have herror : ν * (∑ p ∈ P, a p) ≤ 3 * X * V := center_mul_coeff_sum_le a X hX
  have hconst := mul_le_mul_of_nonneg_right (Nat.floor_le hX0) (sq_nonneg ν)
  change (∑ n ∈ Ioc 0 ⌊X⌋₊, (y n - ν) ^ 2) / X ≤ 7 * V
  apply (div_le_iff₀ (by linarith : 0 < X)).2
  calc
    _ = ∑ n ∈ Ioc 0 ⌊X⌋₊, (y n ^ 2 - (2 * ν) * y n + ν ^ 2) := by
      exact sum_congr rfl (fun _ _ => by ring)
    _ = (∑ n ∈ Ioc 0 ⌊X⌋₊, y n ^ 2) - (2 * ν) * (∑ n ∈ Ioc 0 ⌊X⌋₊, y n) +
        (⌊X⌋₊ : ℝ) * ν ^ 2 := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
        Nat.card_Ioc, Nat.sub_zero]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hfirst (show 0 ≤ 2 * ν by positivity)
      nlinarith only [hsecond, h, hconst, herror]

/-- The prime-centered second moment is bounded at every real scale `X ≥ 1`. -/
theorem stronglyAdditive_second_moment_elementary :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℝ, IsStronglyAdditive f → ∀ X : ℝ, 1 ≤ X →
      initialMean (fun n => (f n - primeCenter f X) ^ 2) X ≤ C * primeMoment f X 2 := by
  refine ⟨14, by norm_num, ?_⟩
  intro f hf X hX
  let P := Nat.primesLE ⌊X⌋₊
  let a := fun p => max (f p) 0
  let b := fun p => max (-f p) 0
  have hcoeff (p : ℕ) : f p = a p - b p ∧ a p ^ 2 + b p ^ 2 = |f p| ^ 2 := by
    by_cases h : 0 ≤ f p
    · simp [a, b, max_eq_left h, max_eq_right (neg_nonpos.2 h)]
    · have hp := le_of_not_ge h
      simp [a, b, max_eq_right hp, max_eq_left (neg_nonneg.2 hp)]
  have hdivisor (n : ℕ) (hn : n ∈ Ioc 0 ⌊X⌋₊) :
      f n = divisorSum P a n - divisorSum P b n := by
    rw [hf.eq_divisorSum X n (mem_Ioc.1 hn).1 (mem_Ioc.1 hn).2, divisorSum, divisorSum, divisorSum,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    by_cases hd : p ∣ n <;> simp [hd, (hcoeff p).1]
  have hcenter : primeCenter f X = primeCenter a X - primeCenter b X := by
    unfold primeCenter
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by rw [(hcoeff p).1, sub_div]
  have hmass : primeMoment a X 2 + primeMoment b X 2 = primeMoment f X 2 := by
    unfold primeMoment
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    simp only [sq_abs (a p), sq_abs (b p), ← add_div, (hcoeff p).2]
  have ha := centered_divisorSum_nonneg_coeffs a (fun _ => le_max_right _ _) X hX
  have hb := centered_divisorSum_nonneg_coeffs b (fun _ => le_max_right _ _) X hX
  calc
    _ ≤ 2 * initialMean (fun n => (divisorSum P a n - primeCenter a X) ^ 2) X +
        2 * initialMean (fun n => (divisorSum P b n - primeCenter b X) ^ 2) X := by
      unfold initialMean
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_sum, mul_sum, ← sum_add_distrib]
      apply div_le_div_of_nonneg_right _ (by linarith)
      apply sum_le_sum
      intro n hn
      rw [hdivisor n hn, hcenter]
      nlinarith only [sq_nonneg ((divisorSum P a n - primeCenter a X) +
        (divisorSum P b n - primeCenter b X))]
    _ ≤ _ := by linarith only [ha, hb, hmass]

/-- The mixed moment (5.5) holds unconditionally. The finite-to-asymptotic
argument is adapted from Qiyuan Gu's `estimate55_of_ruzsa` (CC BY 4.0). -/
theorem estimate55_elementary : Statements.Estimate55 := by
  obtain ⟨C, hC, hTK⟩ := stronglyAdditive_second_moment_elementary
  have hA : 0 < primeTailConstant := by unfold primeTailConstant; positivity
  have hlog2 : 0 < log (2 : ℝ) := by positivity
  refine ⟨2 * C / log 2 + 2 * primeTailConstant + 1, by positivity, ?_⟩
  intro M hM hMq
  have hlog : log 2 ≤ log (2 / M) := log_le_log (by norm_num)
    ((le_div_iff₀ hM).2 (by linarith))
  have htarget : 0 < M ^ 2 * log (2 / M) := mul_pos (sq_pos_of_pos hM) (hlog2.trans_le hlog)
  have herr : Tendsto (fun X : ℝ => 2 * M * (log 4 / log X)) atTop (𝓝 0) := by
    simpa using primeTailKernel_error_tendsto.const_mul (2 * M)
  filter_upwards [primeTailKernel_eventually M hM hMq, eventually_ge_atTop (2 : ℝ),
    herr.eventually (eventually_lt_nhds htarget)] with X htail hX he
  intro u hmass
  let P := Nat.primesLE ⌊X⌋₊
  let a := fun p => if |u p| ≤ 1 then u p else 0
  let T := P.filter (fun p => 1 < |u p|)
  let f := divisorSum P a
  have hp (p : ℕ) (hp : p ∈ P) : f p = a p := by
    exact (divisorSum_prime P a (fun _ hq => Nat.prime_of_mem_primesLE hq)
      p (Nat.prime_of_mem_primesLE hp)).trans (ite_eq_left hp)
  have hsmall (p : ℕ) : |a p| ^ 2 ≤ min ((u p) ^ 2) 1 := by
    dsimp [a]
    split_ifs with h
    · rw [sq_abs, min_eq_left (by nlinarith [sq_abs (u p), abs_nonneg (u p)] : (u p) ^ 2 ≤ 1)]
    · simpa only [abs_zero, zero_pow (by decide : 2 ≠ 0)] using
        (le_min (sq_nonneg (u p)) zero_le_one)
  have hm : primeMoment f X 2 ≤ M := by
    apply le_trans _ hmass
    apply sum_le_sum
    intro p hpp
    rw [hp p hpp]
    exact div_le_div_of_nonneg_right (hsmall p) (by positivity)
  have hT : T ⊆ Nat.primesLE ⌊X⌋₊ := filter_subset _ _
  have hz (p : ℕ) (hpp : p ∈ T) : a p = 0 := by
    simp [a, not_le_of_gt (mem_filter.1 hpp).2]
  have hmassT : (∑ p ∈ T, 1 / (p : ℝ)) ≤ M := by
    calc
      _ = ∑ p ∈ T, min ((u p) ^ 2) 1 / (p : ℝ) := by
        apply sum_congr rfl
        intro p hpp
        have hu := (mem_filter.1 hpp).2
        rw [min_eq_right (by nlinarith [sq_abs (u p)] : 1 ≤ (u p) ^ 2)]
      _ ≤ ∑ p ∈ P, min ((u p) ^ 2) 1 / (p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => div_nonneg (le_min (sq_nonneg _) zero_le_one) (by positivity))
      _ ≤ M := hmass
  have hcenter : primeCenter f X = ∑ p ∈ P, a p / (p : ℝ) := by
    apply sum_congr rfl
    intro p hpp
    rw [hp p hpp]
  have hiff (n : ℕ) : (∃ p ∈ T, p ∣ n) ↔ ∃ p ∈ P, 1 < |u p| ∧ p ∣ n := by
    simp only [T, mem_filter]
    constructor
    · rintro ⟨p, ⟨hp, hu⟩, hd⟩
      exact ⟨p, hp, hu, hd⟩
    · rintro ⟨p, hp, hu, hd⟩
      exact ⟨p, ⟨hp, hu⟩, hd⟩
  have hh := mixed_moment_finite C hC hTK X M hX hM.le P T a
    (fun _ hq => Nat.prime_of_mem_primesLE hq) hT hz hm
  change initialMean (fun n => (f n - primeCenter f X) ^ 2 *
    if ∃ p ∈ T, p ∣ n then 1 else 0) X ≤ _ at hh
  simp only [hiff, hcenter] at hh
  have h₁ := mul_le_mul_of_nonneg_left hmassT (show 0 ≤ 2 * C * M by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (htail T hT hmassT) (show 0 ≤ 2 * M by positivity)
  have hlogmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (2 * C / log 2) * M ^ 2 by positivity)
  have hcancel : (2 * C / log 2) * M ^ 2 * log 2 = 2 * C * M ^ 2 := by field_simp
  rw [hcancel] at hlogmul
  have herror : 0 ≤ 1 / log X := div_nonneg zero_le_one (log_pos (by linarith)).le
  change initialMean (fun n => (f n - ∑ p ∈ P, a p / (p : ℝ)) ^ 2 *
    if ∃ p ∈ P, 1 < |u p| ∧ p ∣ n then 1 else 0) X ≤ _
  nlinarith only [hh, h₁, h₂, he, hlogmul, herror]

end

end Erdos1122.TK
