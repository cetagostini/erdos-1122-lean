/-
Apache-2.0 (see ../../LICENSES/Apache-2.0.txt). Adapted for Lean 4.37.1 from
CGandGameEngineLearner/goldbach-proofs@99902c2bc14b6f097f42b8fc63f0ecc4a78bc697,
lean/Conjectures/Erdos/P1201.lean by kingsznhone, lines 28173–29356.
Extracted sections, module boundaries and local API repairs for Erdős #1122.

Adapted under Apache-2.0 from OpenAI math revision
3344da59991ed94f9ba711217b29c1d760badfa6,
PrimeNumberTheoremAnd MertensClassical, and Chojecki 2026.
-/
module

public import Erdos1122.Intervals.Halasz

@[expose] public section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open scoped Topology

section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
theorem log_sq_le_two_mul (x : ℝ) (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 2 * x := by
  have hh := Real.pow_div_factorial_le_exp (Real.log x) (Real.log_nonneg hx) 2
  norm_num at hh
  rw [Real.exp_log (zero_lt_one.trans_le hx)] at hh
  linarith
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open scoped ComplexConjugate
theorem halasz_log_one_add_small (u : ℝ) (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ u ^ 2 ∧ |Real.log (1 + u)| ≤ 3 / 2 * |u| := by
  have hp : 0 ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  have hn : ‖(u : ℂ)‖ ≤ 1 / 2 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hu
  have he : Complex.log (1 + (u : ℂ)) = (Real.log (1 + u) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_log hp]
  have hfirst := Complex.norm_log_one_add_sub_self_le (lt_of_le_of_lt hn (by norm_num))
  have hsecond := Complex.norm_log_one_add_half_le_self hn
  rw [he, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs] at hfirst
  rw [he, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at hsecond
  refine ⟨hfirst.trans ?_, hsecond⟩
  have hi : (1 - |u|)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1 - |u|)).mpr
    linarith
  rw [sq_abs]
  nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg u)]
theorem halasz_phase_linear_error (t u : ℝ) (hu : |u| ≤ 1 / 2)
    (htu : |t * u| ≤ 1 / 2) :
    ‖Complex.exp (((-t * Real.log (1 + u) : ℝ) : ℂ) * Complex.I) - 1 -
        (((-t * u : ℝ) : ℂ) * Complex.I)‖ ≤ 4 * (t ^ 2 + |t|) * u ^ 2 := by
  obtain ⟨hlog, hsize⟩ := halasz_log_one_add_small u hu
  let a : ℝ := -t * Real.log (1 + u)
  let b : ℝ := -t * u
  have ha : |a| ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hsize (abs_nonneg t)
    rw [abs_mul] at htu
    dsimp [a]
    rw [abs_mul, abs_neg]
    nlinarith
  have hcn : ‖(a : ℂ) * Complex.I‖ ≤ 1 := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] using ha
  have hexp := Complex.norm_exp_sub_one_sub_id_le hcn
  have hab : |a - b| ≤ |t| * u ^ 2 := by
    have he : a - b = -t * (Real.log (1 + u) - u) := by dsimp [a, b]; ring
    rw [he, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left hlog (abs_nonneg t)
  have ha2 : a ^ 2 ≤ 9 / 4 * t ^ 2 * u ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg (Real.log (1 + u))) hsize 2
    rw [sq_abs, mul_pow, sq_abs] at hh
    have hm := mul_le_mul_of_nonneg_left hh (sq_nonneg t)
    dsimp [a]
    nlinarith
  have hsplit : Complex.exp ((a : ℂ) * Complex.I) - 1 - (b : ℂ) * Complex.I =
      (Complex.exp ((a : ℂ) * Complex.I) - 1 - (a : ℂ) * Complex.I) +
        ((a - b : ℝ) : ℂ) * Complex.I := by push_cast; ring
  change ‖Complex.exp ((a : ℂ) * Complex.I) - 1 - (b : ℂ) * Complex.I‖ ≤ _
  rw [hsplit]
  apply (norm_add_le _ _).trans
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
    sq_abs] at hexp ⊢
  have hn : 0 ≤ |t| * u ^ 2 := by positivity
  have hn2 : 0 ≤ t ^ 2 * u ^ 2 := by positivity
  nlinarith
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open MeasureTheory Finset
noncomputable def halaszPowerPhase (t x : ℝ) : ℂ :=
  Complex.exp (((-t * Real.log x : ℝ) : ℂ) * Complex.I)
@[simp] lemma halasz_power_phase_norm (t x : ℝ) : ‖halaszPowerPhase t x‖ = 1 := by
  simp [halaszPowerPhase, Complex.norm_exp, Complex.mul_re]
theorem halasz_power_phase_add (t x y : ℝ) (hx : 0 < x) (hxy : 0 < x + y) :
    halaszPowerPhase t (x + y) = halaszPowerPhase t x *
      Complex.exp (((-t * Real.log (1 + y / x) : ℝ) : ℂ) * Complex.I) := by
  have he : x + y = x * (1 + y / x) := by field_simp
  have hp : 0 < 1 + y / x := by rw [← mul_pos_iff_of_pos_left hx, ← he]; exact hxy
  rw [halaszPowerPhase, he, Real.log_mul hx.ne' hp.ne', mul_add,
    Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl
theorem halasz_power_phase_cell_error (t x y : ℝ) (hx : 1 ≤ x)
    (ht : |t| ≤ x) (hy : |y| ≤ 1 / 2) :
    ‖halaszPowerPhase t (x + y) -
      halaszPowerPhase t x * (1 + (((-t * (y / x) : ℝ) : ℂ) * Complex.I))‖ ≤
      (t ^ 2 + |t|) / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hxy : 0 < x + y := by linarith [(abs_le.mp hy).1]
  have hratio : |y / x| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hx0]
    apply (div_le_iff₀ hx0).mpr
    linarith
  have htratio : |t * (y / x)| ≤ 1 / 2 := by
    rw [abs_mul, abs_div, abs_of_pos hx0]
    calc
      _ ≤ x * ((1 / 2) / x) := mul_le_mul ht
        (div_le_div_of_nonneg_right hy hx0.le) (by positivity) hx0.le
      _ = 1 / 2 := by field_simp
  have hh := halasz_phase_linear_error t (y / x) hratio htratio
  have he : halaszPowerPhase t (x + y) -
      halaszPowerPhase t x * (1 + (((-t * (y / x) : ℝ) : ℂ) * Complex.I)) =
      halaszPowerPhase t x *
        (Complex.exp (((-t * Real.log (1 + y / x) : ℝ) : ℂ) * Complex.I) - 1 -
          (((-t * (y / x) : ℝ) : ℂ) * Complex.I)) := by
    rw [halasz_power_phase_add t x y hx0 hxy]
    ring
  rw [he, norm_mul, halasz_power_phase_norm, one_mul]
  apply hh.trans
  have hy2 : y ^ 2 ≤ 1 / 4 := by
    have hh := pow_le_pow_left₀ (abs_nonneg y) hy 2
    norm_num [sq_abs] at hh
    exact hh
  rw [div_pow]
  calc
    _ ≤ 4 * (t ^ 2 + |t|) * ((1 / 4) / x ^ 2) := by gcongr
    _ = _ := by ring
theorem halasz_power_phase_cell_integral (t x : ℝ) (hx : 1 ≤ x) (ht : |t| ≤ x) :
    ‖(∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), halaszPowerPhase t (x + y)) -
      halaszPowerPhase t x‖ ≤ (t ^ 2 + |t|) / x ^ 2 := by
  let lin : ℝ → ℂ := fun y =>
    halaszPowerPhase t x * (1 + (((-t * (y / x) : ℝ) : ℂ) * Complex.I))
  have hlin : Continuous lin := by dsimp [lin]; fun_prop
  have hf : ContinuousOn (fun y => halaszPowerPhase t (x + y))
      (Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ)) := by
    have hne : ∀ y ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ), x + y ≠ 0 := by
      intro y hy
      rw [Set.uIcc_of_le (by norm_num)] at hy
      have hp : 0 < x + y := by linarith [hy.1]
      exact hp.ne'
    unfold halaszPowerPhase
    fun_prop (disch := assumption)
  have hli : (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), lin y) = halaszPowerPhase t x := by
    dsimp [lin]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
    · rw [intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_div, integral_id]
      norm_num
    · exact continuous_const.intervalIntegrable _ _
    · exact (by fun_prop : Continuous (fun y : ℝ =>
        (((-t * (y / x) : ℝ) : ℂ) * Complex.I))).intervalIntegrable _ _
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (f := fun y => halaszPowerPhase t (x + y) - lin y)
    (C := (t ^ 2 + |t|) / x ^ 2) (fun y hy => by
      apply halasz_power_phase_cell_error t x y hx ht
      rw [Set.uIoc_of_le (by norm_num)] at hy
      exact abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)
  rw [intervalIntegral.integral_sub hf.intervalIntegrable (hlin.intervalIntegrable _ _), hli] at hh
  norm_num at hh ⊢
  exact hh
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open MeasureTheory
theorem halasz_power_phase_eq_cpow (t x : ℝ) (hx : 0 < x) :
    halaszPowerPhase t x = (x : ℂ) ^ ((-t : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
    ← Complex.ofReal_log hx.le]
  unfold halaszPowerPhase
  congr 1
  push_cast
  ring
theorem halasz_power_phase_cpow_primitive (t x : ℝ) (hx : 0 ≤ x) :
    (x : ℂ) ^ ((-t : ℂ) * Complex.I + 1) = (x : ℂ) * halaszPowerPhase t x := by
  by_cases hx0 : x = 0
  · subst x
    simp only [Complex.ofReal_zero, zero_mul]
    apply Complex.zero_cpow
    intro h
    have hr := congrArg Complex.re h
    norm_num [Complex.mul_re] at hr
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    rw [Complex.cpow_add _ _ (by exact_mod_cast hx0), Complex.cpow_one,
      halasz_power_phase_eq_cpow t x hxp, mul_comm]
theorem halasz_power_phase_integral (t a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ x in a..b, halaszPowerPhase t x) =
      ((b : ℂ) * halaszPowerPhase t b - (a : ℂ) * halaszPowerPhase t a) /
        (1 + (-t : ℂ) * Complex.I) := by
  have he : (∫ x in a..b, halaszPowerPhase t x) =
      ∫ x : ℝ in a..b, (x : ℂ) ^ ((-t : ℂ) * Complex.I) := by
    apply intervalIntegral.integral_congr_uIoo
    intro x hx
    exact halasz_power_phase_eq_cpow t x
      (lt_of_le_of_lt (le_min ha hb) hx.1)
  rw [he, integral_cpow (Or.inl (by norm_num [Complex.mul_re])),
    halasz_power_phase_cpow_primitive t b hb,
    halasz_power_phase_cpow_primitive t a ha, add_comm ((-t : ℂ) * Complex.I) 1]
theorem halasz_power_phase_intervalIntegrable (t a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (halaszPowerPhase t) volume a b := by
  apply (intervalIntegral.intervalIntegrable_cpow' (r := (-t : ℂ) * Complex.I)
    (by norm_num [Complex.mul_re])).congr_uIoo
  intro x hx
  exact (halasz_power_phase_eq_cpow t x
    (lt_of_le_of_lt (le_min ha hb) hx.1)).symm
theorem halasz_power_phase_integral_norm (t a b : ℝ) :
    ‖∫ x in a..b, halaszPowerPhase t x‖ ≤ |b - a| := by
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := 1) (f := halaszPowerPhase t)
    (fun x _ => (halasz_power_phase_norm t x).le)
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open MeasureTheory Finset
theorem halasz_phase_cells_telescope (t : ℝ) (A N : ℕ) (hA : 1 ≤ A) (hAN : A ≤ N) :
    (∑ n ∈ Ioc A N, ∫ x in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2),
      halaszPowerPhase t x) =
      ∫ x in ((A : ℝ) + 1 / 2)..((N : ℝ) + 1 / 2), halaszPowerPhase t x := by
  induction N, hAN using Nat.le_induction with
  | base => simp
  | succ N hAN ih =>
    rw [sum_Ioc_succ_top hAN, ih]
    have he : ((N + 1 : ℕ) : ℝ) - 1 / 2 = (N : ℝ) + 1 / 2 := by push_cast; ring
    rw [he]
    apply intervalIntegral.integral_add_adjacent_intervals
    · exact halasz_power_phase_intervalIntegrable t ((A : ℝ) + 1 / 2)
        ((N : ℝ) + 1 / 2) (by positivity) (by positivity)
    · exact halasz_power_phase_intervalIntegrable t ((N : ℝ) + 1 / 2)
        (((N + 1 : ℕ) : ℝ) + 1 / 2) (by positivity) (by positivity)
theorem halasz_phase_cell_sum_error (t : ℝ) (A N : ℕ) (hA : 1 ≤ A)
    (hAN : A ≤ N) (ht : |t| ≤ (A : ℝ)) :
    ‖(∑ n ∈ Ioc A N, halaszPowerPhase t n) -
      ∫ x in ((A : ℝ) + 1 / 2)..((N : ℝ) + 1 / 2), halaszPowerPhase t x‖ ≤
      (t ^ 2 + |t|) / A := by
  rw [← halasz_phase_cells_telescope t A N hA hAN, ← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Ioc A N,
        ‖halaszPowerPhase t n -
          ∫ x in ((n : ℝ) - 1 / 2)..((n : ℝ) + 1 / 2), halaszPowerPhase t x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ Ioc A N, (t ^ 2 + |t|) / (n : ℝ) ^ 2 := by
      apply sum_le_sum
      intro n hn
      have hnA := (mem_Ioc.mp hn).1
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hA.trans hnA.le
      have htn : |t| ≤ (n : ℝ) := ht.trans (by exact_mod_cast hnA.le)
      have hh := halasz_power_phase_cell_integral t n hn1 htn
      rw [intervalIntegral.integral_comp_add_left] at hh
      have he : (n : ℝ) + (-1 / 2) = (n : ℝ) - 1 / 2 := by ring
      rw [he] at hh
      simpa only [norm_sub_rev] using hh
    _ = (t ^ 2 + |t|) * ∑ n ∈ Ioc A N, ((n : ℝ) ^ 2)⁻¹ := by
      simp_rw [div_eq_mul_inv, mul_sum]
    _ ≤ (t ^ 2 + |t|) * ((A : ℝ)⁻¹ - (N : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub (by omega : A ≠ 0) hAN) (by positivity)
    _ ≤ (t ^ 2 + |t|) / A := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
theorem halasz_power_phase_prefix_norm (t : ℝ) (N : ℕ) :
    ‖∑ n ∈ Ioc 0 N, halaszPowerPhase t n‖ ≤ N := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, ‖halaszPowerPhase t n‖ := norm_sum_le _ _
    _ = _ := by simp
theorem halasz_power_phase_sum_integral (t : ℝ) (N : ℕ) :
    ‖(∑ n ∈ Ioc 0 N, halaszPowerPhase t n) -
      ∫ x in (0 : ℝ)..(N : ℝ), halaszPowerPhase t x‖ ≤ 8 * (1 + |t|) := by
  let A : ℕ := ⌈1 + |t|⌉₊
  have hAlo : 1 + |t| ≤ (A : ℝ) := Nat.le_ceil _
  have hAhi : (A : ℝ) < 2 + |t| := by
    have hh : (A : ℝ) < 1 + |t| + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hA1 : 1 ≤ A := by exact_mod_cast (show (1 : ℝ) ≤ A by linarith [abs_nonneg t])
  have hi (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :=
    halasz_power_phase_intervalIntegrable t a b ha hb
  have hb : ∀ M : ℕ,
      ‖(∑ n ∈ Ioc 0 M, halaszPowerPhase t n) -
        ∫ x in (0 : ℝ)..(M : ℝ), halaszPowerPhase t x‖ ≤ 2 * M := by
    intro M
    calc
      _ ≤ ‖∑ n ∈ Ioc 0 M, halaszPowerPhase t n‖ +
          ‖∫ x in (0 : ℝ)..(M : ℝ), halaszPowerPhase t x‖ := norm_sub_le _ _
      _ ≤ (M : ℝ) + M := add_le_add (halasz_power_phase_prefix_norm t M)
        (by simpa using halasz_power_phase_integral_norm t 0 M)
      _ = _ := by ring
  by_cases hNA : N ≤ A
  · have hNr : (N : ℝ) ≤ A := by exact_mod_cast hNA
    exact (hb N).trans (by linarith [abs_nonneg t])
  · have hAN : A ≤ N := by omega
    have hs := sum_Ioc_consecutive (fun n : ℕ => halaszPowerPhase t n)
      (Nat.zero_le A) hAN
    have hj := intervalIntegral.integral_add_adjacent_intervals
      (hi 0 ((A : ℝ) + 1 / 2) (by norm_num) (by positivity))
      (hi ((A : ℝ) + 1 / 2) ((N : ℝ) + 1 / 2) (by positivity) (by positivity))
    have hk := intervalIntegral.integral_add_adjacent_intervals
      (hi 0 N (by norm_num) (by positivity))
      (hi N ((N : ℝ) + 1 / 2) (by positivity) (by positivity))
    have he : (∑ n ∈ Ioc 0 N, halaszPowerPhase t n) -
        ∫ x in (0 : ℝ)..(N : ℝ), halaszPowerPhase t x =
        ((∑ n ∈ Ioc 0 A, halaszPowerPhase t n) -
          ∫ x in (0 : ℝ)..((A : ℝ) + 1 / 2), halaszPowerPhase t x) +
        ((∑ n ∈ Ioc A N, halaszPowerPhase t n) -
          ∫ x in ((A : ℝ) + 1 / 2)..((N : ℝ) + 1 / 2), halaszPowerPhase t x) +
        ∫ x in (N : ℝ)..((N : ℝ) + 1 / 2), halaszPowerPhase t x := by
      rw [← hs]
      linear_combination hj - hk
    have hhead : ‖(∑ n ∈ Ioc 0 A, halaszPowerPhase t n) -
        ∫ x in (0 : ℝ)..((A : ℝ) + 1 / 2), halaszPowerPhase t x‖ ≤ 2 * A + 1 / 2 := by
      calc
        _ ≤ ‖∑ n ∈ Ioc 0 A, halaszPowerPhase t n‖ +
            ‖∫ x in (0 : ℝ)..((A : ℝ) + 1 / 2), halaszPowerPhase t x‖ := norm_sub_le _ _
        _ ≤ (A : ℝ) + ((A : ℝ) + 1 / 2) := add_le_add (halasz_power_phase_prefix_norm t A)
          (by
            have hh := halasz_power_phase_integral_norm t 0 ((A : ℝ) + 1 / 2)
            rw [sub_zero, abs_of_nonneg (by positivity)] at hh
            exact hh)
        _ = _ := by ring
    have htail := halasz_phase_cell_sum_error t A N hA1 hAN (by linarith)
    have hend : ‖∫ x in (N : ℝ)..((N : ℝ) + 1 / 2), halaszPowerPhase t x‖ ≤ 1 / 2 := by
      simpa using halasz_power_phase_integral_norm t N ((N : ℝ) + 1 / 2)
    have hratio : (t ^ 2 + |t|) / (A : ℝ) ≤ |t| := by
      apply (div_le_iff₀ (by exact_mod_cast (show 0 < A by omega))).mpr
      have hm := mul_le_mul_of_nonneg_left hAlo (abs_nonneg t)
      nlinarith [sq_abs t]
    rw [he]
    exact ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hhead htail)) hend)).trans
        (by linarith [abs_nonneg t])
theorem halasz_power_phase_sum_real (t x : ℝ) (hx : 0 ≤ x) :
    ‖(∑ n ∈ Icc 1 ⌊x⌋₊, halaszPowerPhase t n) -
      (x : ℂ) * halaszPowerPhase t x / (1 + (-t : ℂ) * Complex.I)‖ ≤
        9 * (1 + |t|) := by
  have hN : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hN' : x - (⌊x⌋₊ : ℝ) < 1 := by linarith [Nat.lt_floor_add_one x]
  have hj := intervalIntegral.integral_add_adjacent_intervals
    (halasz_power_phase_intervalIntegrable t 0 ⌊x⌋₊ (by norm_num) (by positivity))
    (halasz_power_phase_intervalIntegrable t ⌊x⌋₊ x (by positivity) hx)
  have he : (∑ n ∈ Icc 1 ⌊x⌋₊, halaszPowerPhase t n) -
      ∫ y in (0 : ℝ)..x, halaszPowerPhase t y =
      ((∑ n ∈ Icc 1 ⌊x⌋₊, halaszPowerPhase t n) -
        ∫ y in (0 : ℝ)..(⌊x⌋₊ : ℝ), halaszPowerPhase t y) -
      ∫ y in (⌊x⌋₊ : ℝ)..x, halaszPowerPhase t y := by
    rw [← hj]
    ring
  have hset : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by ext n; simp; omega
  have hh := halasz_power_phase_sum_integral t ⌊x⌋₊
  rw [← hset] at hh
  have ht : ‖∫ y in (⌊x⌋₊ : ℝ)..x, halaszPowerPhase t y‖ ≤ 1 := by
    apply (halasz_power_phase_integral_norm t ⌊x⌋₊ x).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hN)]
    exact hN'.le
  have h := ((norm_sub_le _ _).trans (add_le_add hh ht)).trans
    (show 8 * (1 + |t|) + 1 ≤ 9 * (1 + |t|) by linarith [abs_nonneg t])
  rw [← he, halasz_power_phase_integral t 0 x (by norm_num) hx] at h
  simpa using h
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def halaszUnitCorrectionLocal (F : ℕ → ℂ) (p k : ℕ) : ℂ :=
  if k = 0 then 1 else F (p ^ k) - F (p ^ (k - 1))
noncomputable def halaszUnitCorrection (F : ℕ → ℂ) : ℕ → ℂ :=
  fromPrimePowers (halaszUnitCorrectionLocal F)
@[simp] lemma halaszUnitCorrectionLocal_zero (F : ℕ → ℂ) (p : ℕ) :
    halaszUnitCorrectionLocal F p 0 = 1 := by simp [halaszUnitCorrectionLocal]
theorem halaszUnitCorrectionLocal_succ (F : ℕ → ℂ) (p k : ℕ) :
    halaszUnitCorrectionLocal F p (k + 1) = F (p ^ (k + 1)) - F (p ^ k) := by
  simp [halaszUnitCorrectionLocal]
theorem halasz_unit_correction_prime_pow (F : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    halaszUnitCorrection F (p ^ k) = halaszUnitCorrectionLocal F p k :=
  fromPrimePowers_prime_pow _ (halaszUnitCorrectionLocal_zero F) hp k
theorem halasz_unit_correction_local_sum (F : ℕ → ℂ) (hF : F 1 = 1) (p k : ℕ) :
    (∑ i ∈ range (k + 1), halaszUnitCorrectionLocal F p i) = F (p ^ k) := by
  induction k with
  | zero => simp [hF]
  | succ k ih =>
    rw [sum_range_succ, ih, halaszUnitCorrectionLocal_succ]
    ring
theorem halasz_unit_correction_convolution (F : ℕ → ℂ) (hF : Multiplicative F)
    (hF1 : F 1 = 1) :
    mrtArithmetic (halaszUnitCorrection F) * mrtArithmetic (fun _ => 1) = mrtArithmetic F := by
  have hh : (mrtArithmetic (halaszUnitCorrection F)).IsMultiplicative :=
    mrtArithmetic_isMultiplicative _ (fromPrimePowers_multiplicative _) (fromPrimePowers_one _)
  have hu : (mrtArithmetic (fun _ => (1 : ℂ))).IsMultiplicative :=
    mrtArithmetic_isMultiplicative _ (fun _ _ _ _ _ => (one_mul (1 : ℂ)).symm) rfl
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (hh.mul hu)
    _ (mrtArithmetic_isMultiplicative F hF hF1)).mpr
  intro p k hp
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b => mrtArithmetic (halaszUnitCorrection F) a * mrtArithmetic (fun _ => 1) b),
    Nat.sum_divisors_prime_pow hp]
  calc
    _ = ∑ i ∈ range (k + 1), halaszUnitCorrectionLocal F p i := by
      apply sum_congr rfl
      intro i hi
      have hik : i ≤ k := by have := mem_range.mp hi; omega
      rw [mrtArithmetic_apply_pos _ (pow_pos hp.pos i), Nat.pow_div hik hp.pos,
        mrtArithmetic_apply_pos _ (pow_pos hp.pos (k - i)), mul_one,
        halasz_unit_correction_prime_pow F hp]
    _ = _ := by rw [halasz_unit_correction_local_sum F hF1,
      mrtArithmetic_apply_pos _ (pow_pos hp.pos k)]
theorem halasz_unit_correction_divisor_sum (F : ℕ → ℂ) (hF : Multiplicative F)
    (hF1 : F 1 = 1) {n : ℕ} (hn : 0 < n) :
    F n = ∑ d ∈ n.divisors, halaszUnitCorrection F d := by
  have he := congrArg (fun a : ArithmeticFunction ℂ => a n)
    (halasz_unit_correction_convolution F hF hF1)
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b => mrtArithmetic (halaszUnitCorrection F) a * mrtArithmetic (fun _ => 1) b),
    mrtArithmetic_apply_pos _ hn] at he
  rw [← he]
  apply sum_congr rfl
  intro d hd
  have hdn := (Nat.mem_divisors.mp hd).1
  have hd0 := Nat.pos_of_dvd_of_pos hdn hn
  have hquot : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hd0
  rw [mrtArithmetic_apply_pos _ hd0, mrtArithmetic_apply_pos _ hquot, mul_one]
theorem halasz_unit_correction_local_bound (F : ℕ → ℂ) (hF : OneBounded F)
    {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ‖halaszUnitCorrectionLocal F p k‖ ≤ 2 := by
  rw [halaszUnitCorrectionLocal, ite_eq_right hk.ne']
  exact (norm_sub_le _ _).trans (by
    linarith [hF (p ^ k) (pow_pos hp.pos k), hF (p ^ (k - 1)) (pow_pos hp.pos _)])
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def halaszPrimePowerLog (n : ℕ) : ℝ :=
  if IsPrimePow n then 2 * Real.log n else 0
theorem halaszPrimePowerLog_nonneg (n : ℕ) : 0 ≤ halaszPrimePowerLog n := by
  unfold halaszPrimePowerLog
  split_ifs with h
  · exact mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast h.one_lt.le))
  · exact le_rfl
theorem halasz_log_factorization (n : ℕ) (hn : n ≠ 0) :
    Real.log n = ∑ p ∈ n.factorization.support, Real.log ((p ^ n.factorization p : ℕ) : ℝ) := by
  have he := Nat.prod_factorization_pow_eq_self hn
  calc
    _ = Real.log ((n.factorization.prod (fun p k => p ^ k) : ℕ) : ℝ) := by rw [he]
    _ = Real.log (∏ p ∈ n.factorization.support, ((p ^ n.factorization p : ℕ) : ℝ)) := by
      simp only [Finsupp.prod, Nat.cast_prod]
    _ = _ := Real.log_prod (fun p hp => by
      exact_mod_cast pow_ne_zero (n.factorization p) (Nat.prime_of_mem_primeFactors
        (by simpa only [Nat.support_factorization] using hp)).ne_zero)
theorem halasz_unit_correction_log_bound (F : ℕ → ℂ) (hF : OneBounded F) (n : ℕ) :
    ‖halaszUnitCorrection F n‖ * Real.log n ≤
      ∑ d ∈ n.divisors, halaszPrimePowerLog d * ‖halaszUnitCorrection F (n / d)‖ := by
  by_cases hn : n = 0
  · subst n
    simp
  let S := n.factorization.support
  let v := fun p => p ^ n.factorization p
  have hp (p : ℕ) (h : p ∈ S) : p.Prime :=
    Nat.prime_of_mem_primeFactors (by simpa only [S, Nat.support_factorization] using h)
  have hk (p : ℕ) (h : p ∈ S) : 0 < n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
  have hpower (p : ℕ) (h : p ∈ S) : IsPrimePow (v p) :=
    ⟨p, n.factorization p, (hp p h).prime, hk p h, rfl⟩
  have hvpos (p : ℕ) (h : p ∈ S) : 0 < v p := pow_pos (hp p h).pos _
  have hnorm (p : ℕ) (h : p ∈ S) :
      ‖halaszUnitCorrection F n‖ ≤ 2 * ‖halaszUnitCorrection F (n / v p)‖ := by
    have hquot : 0 < n / v p := Nat.ordCompl_pos p hn
    have hcop := (Nat.coprime_ordCompl (hp p h) hn).pow_left (n.factorization p)
    have he := fromPrimePowers_multiplicative (halaszUnitCorrectionLocal F)
      (v p) (n / v p) (hvpos p h) hquot hcop
    change halaszUnitCorrection F (v p * (n / v p)) =
      halaszUnitCorrection F (v p) * halaszUnitCorrection F (n / v p) at he
    rw [Nat.mul_div_cancel' (Nat.ordProj_dvd n p)] at he
    rw [he, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (by rw [halasz_unit_correction_prime_pow F (hp p h)];
          exact halasz_unit_correction_local_bound F hF (hp p h) (hk p h)) (norm_nonneg _)
  have hinj : Set.InjOn v (S : Set ℕ) := by
    intro p hpS q hqS he
    exact ((hp p hpS).pow_inj' (hp q hqS) (hk p hpS).ne' (hk q hqS).ne' he).1
  have hsub : S.image v ⊆ n.divisors.filter IsPrimePow := by
    intro d hd
    obtain ⟨p, hpS, rfl⟩ := mem_image.mp hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.ordProj_dvd n p, hn⟩, hpower p hpS⟩
  calc
    _ = ∑ p ∈ S, ‖halaszUnitCorrection F n‖ * Real.log (v p) := by
      rw [halasz_log_factorization n hn, mul_sum]
    _ ≤ ∑ p ∈ S, halaszPrimePowerLog (v p) * ‖halaszUnitCorrection F (n / v p)‖ := by
      apply sum_le_sum
      intro p hpS
      rw [halaszPrimePowerLog, ite_eq_left (hpower p hpS)]
      have hl : 0 ≤ Real.log (v p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (hpower p hpS).one_lt.le)
      nlinarith [mul_le_mul_of_nonneg_right (hnorm p hpS) hl]
    _ = ∑ d ∈ S.image v, halaszPrimePowerLog d * ‖halaszUnitCorrection F (n / d)‖ :=
      (sum_image (f := fun d : ℕ => halaszPrimePowerLog d * ‖halaszUnitCorrection F (n / d)‖) hinj).symm
    _ ≤ ∑ d ∈ n.divisors.filter IsPrimePow,
        halaszPrimePowerLog d * ‖halaszUnitCorrection F (n / d)‖ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => mul_nonneg
        (halaszPrimePowerLog_nonneg d) (norm_nonneg _))
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro d _
      by_cases hd : IsPrimePow d <;> simp [halaszPrimePowerLog, hd]
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def halaszPrimePowerLogConstant : ℝ :=
  2 * Real.log 4 + 32 / Real.log 2
theorem halasz_log_sq_sqrt (x : ℝ) (hx : 1 ≤ x) :
    Real.sqrt x * Real.log x ^ 2 ≤ 8 * x := by
  have hs1 : 1 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using hx)
  have hh := log_sq_le_two_mul (Real.sqrt x) hs1
  rw [Real.log_sqrt (by linarith : 0 ≤ x)] at hh
  have hm := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg x)
  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ x)]
theorem halasz_prime_power_log_term (N n : ℕ) (hN : 1 ≤ N)
    (hn : n ∈ Icc 1 N) :
    halaszPrimePowerLog n ≤ (2 * Real.log N / Real.log 2) * ArithmeticFunction.vonMangoldt n := by
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hnpp : IsPrimePow n
  · have hn1 : n ≠ 1 := (ne_of_gt hnpp.one_lt)
    have hmin : 2 ≤ n.minFac := (Nat.minFac_prime hn1).two_le
    have hΛ : Real.log 2 ≤ ArithmeticFunction.vonMangoldt n := by
      rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left hnpp]
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hmin)
    have hln : Real.log (n : ℝ) ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast (mem_Icc.mp hn).1) (by exact_mod_cast (mem_Icc.mp hn).2)
    rw [halaszPrimePowerLog, ite_eq_left hnpp]
    have hh := mul_le_mul_of_nonneg_left hΛ (show 0 ≤ 2 * Real.log N / Real.log 2 by positivity)
    have he : (2 * Real.log N / Real.log 2) * Real.log 2 = 2 * Real.log N := by field_simp
    rw [he] at hh
    linarith
  · rw [halaszPrimePowerLog, ite_eq_right hnpp]
    exact mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg
theorem halasz_prime_power_log_sum (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, halaszPrimePowerLog n) ≤ halaszPrimePowerLogConstant * N := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNr
  have hset : Ioc 0 N = Icc 1 N := by ext n; simp only [mem_Ioc, mem_Icc]; omega
  have hsplit : (∑ n ∈ Icc 1 N, halaszPrimePowerLog n) ≤
      2 * Chebyshev.theta N + (2 * Real.log N / Real.log 2) *
        (Chebyshev.psi N - Chebyshev.theta N) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Chebyshev.theta,
      Nat.floor_natCast, hset, mul_sum, mul_sum, sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro n hn
    by_cases hp : n.Prime
    · simp [hp, halaszPrimePowerLog, hp.prime.isPrimePow]
    · simpa only [hp, not_false_eq_true, ite_false, ite_true, zero_add] using
        halasz_prime_power_log_term N n hN hn
  have htheta := Chebyshev.theta_le_log4_mul_x (x := (N : ℝ)) (by positivity)
  have htail := Chebyshev.psi_sub_theta_le hNr
  have hsq := halasz_log_sq_sqrt N hNr
  calc
    _ ≤ 2 * Chebyshev.theta N + (2 * Real.log N / Real.log 2) *
        (Chebyshev.psi N - Chebyshev.theta N) := hsplit
    _ ≤ 2 * (Real.log 4 * N) + (2 * Real.log N / Real.log 2) *
        (2 * Real.sqrt N * Real.log N) := by gcongr
    _ = 2 * (Real.log 4 * N) + (4 / Real.log 2) * (Real.sqrt N * Real.log N ^ 2) := by ring
    _ ≤ 2 * (Real.log 4 * N) + (4 / Real.log 2) * (8 * N) := by gcongr
    _ = _ := by unfold halaszPrimePowerLogConstant; ring
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped ComplexConjugate Classical
noncomputable def halaszPrimeDiscrepancy (F : ℕ → ℂ) (t : ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo N, ‖1 - F p * conj (mrtArchimedeanTwist t p)‖ / p
theorem halasz_one_sub_norm_sq {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖1 - z‖ ^ 2 ≤ 2 * (1 - z.re) := by
  have hs : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im] at hs ⊢
  nlinarith
theorem halasz_prime_unit_bound (F : ℕ → ℂ) (hF : OneBounded F)
    (t : ℝ) {N p : ℕ} (hp : p ∈ primesUpTo N) :
    ‖F p * conj (mrtArchimedeanTwist t p)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_conj, mrtArchimedeanTwist_norm, mul_one]
  exact hF p (mem_filter.mp hp).2.pos
theorem halasz_masked_discrepancy_split (F : ℕ → ℂ) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (t : ℝ) (N : ℕ) :
    halaszPrimeDiscrepancy (mrtMissingCoefficient F Q) t N =
      (∑ p ∈ (primesUpTo N).filter (fun p => p ∈ Q), (1 : ℝ) / p) +
      ∑ p ∈ (primesUpTo N).filter (fun p => p ∉ Q),
        ‖1 - F p * conj (mrtArchimedeanTwist t p)‖ / p := by
  unfold halaszPrimeDiscrepancy
  rw [← sum_filter_add_sum_filter_not (primesUpTo N) (fun p => p ∈ Q)]
  congr 1 <;> apply sum_congr rfl
  · intro p hp
    obtain ⟨hpN, hpQ⟩ := mem_filter.mp hp
    rw [mrtMissingCoefficient, mrtPrimeMask_prime Q hQ (mem_filter.mp hpN).2,
      ite_eq_left hpQ]
    simp
  · intro p hp
    obtain ⟨hpN, hpQ⟩ := mem_filter.mp hp
    rw [mrtMissingCoefficient, mrtPrimeMask_prime Q hQ (mem_filter.mp hpN).2,
      ite_eq_right hpQ]
    simp
theorem halasz_undeleted_discrepancy_sq (F : ℕ → ℂ) (hF : OneBounded F)
    (Q : Finset ℕ) (t : ℝ) (N : ℕ) :
    (∑ p ∈ (primesUpTo N).filter (fun p => p ∉ Q),
      ‖1 - F p * conj (mrtArchimedeanTwist t p)‖ / p) ^ 2 ≤
      2 * (∑ p ∈ (primesUpTo N).filter (fun p => p ∉ Q), (1 : ℝ) / p) *
        squaredDistance F (mrtArchimedeanTwist t) N := by
  let S := (primesUpTo N).filter (fun p => p ∉ Q)
  have hdef (p : ℕ) (hp : p ∈ primesUpTo N) :
      0 ≤ 1 - (F p * conj (mrtArchimedeanTwist t p)).re :=
    sub_nonneg.mpr ((Complex.re_le_norm _).trans (halasz_prime_unit_bound F hF t hp))
  have hh := sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r := fun p => ‖1 - F p * conj (mrtArchimedeanTwist t p)‖ / (p : ℝ))
    (f := fun p => (1 : ℝ) / p)
    (g := fun p => 2 * (1 - (F p * conj (mrtArchimedeanTwist t p)).re) / p)
    (fun _ _ => by positivity)
    (fun p hp => div_nonneg (mul_nonneg (by norm_num) (hdef p (mem_filter.mp hp).1))
      (Nat.cast_nonneg p)) (fun p hp => ?_)
  · have hd : (∑ p ∈ S, (1 - (F p * conj (mrtArchimedeanTwist t p)).re) / p) ≤
        squaredDistance F (mrtArchimedeanTwist t) N := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro p hp _
      exact div_nonneg (hdef p hp) (Nat.cast_nonneg p)
    have he : (∑ p ∈ S, 2 * (1 - (F p * conj (mrtArchimedeanTwist t p)).re) / p) =
        2 * ∑ p ∈ S, (1 - (F p * conj (mrtArchimedeanTwist t p)).re) / p := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    rw [he] at hh
    exact hh.trans (by
      have h := mul_le_mul_of_nonneg_left hd
        (show 0 ≤ 2 * ∑ p ∈ S, (1 : ℝ) / p by positivity)
      convert h using 1
      ring)
  · have hsq := halasz_one_sub_norm_sq (halasz_prime_unit_bound F hF t (mem_filter.mp hp).1)
    rw [div_pow]
    apply (div_le_div_of_nonneg_right hsq (sq_nonneg (p : ℝ))).trans_eq
    ring
theorem halasz_near_discrepancy_numeric (L A B Z D : ℝ) (hL : 0 ≤ L)
    (hAB : A ≤ B)
    (hAhi : A ≤ 51 / 100 * L) (hBhi : B ≤ 101 / 100 * L)
    (hD : D ≤ L / 8) (hZsq : Z ^ 2 ≤ 2 * (B - A) * D) :
    A + Z ≤ 7 / 8 * L := by
  have hm := mul_le_mul_of_nonneg_left hD (by linarith : 0 ≤ 2 * (B - A))
  have hprod : 0 ≤ (A - 51 / 100 * L) * (A - 99 / 100 * L) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  by_contra hh
  have hz : 7 / 8 * L - A < Z := by linarith
  have hz0 : 0 ≤ 7 / 8 * L - A := by linarith
  have hs := mul_self_lt_mul_self hz0 hz
  nlinarith
theorem halasz_near_masked_discrepancy :
    ∀ᶠ N : ℕ in atTop, ∀ (F : ℕ → ℂ), OneBounded F →
      ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p : ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ t : ℝ, squaredDistance F (mrtArchimedeanTwist t) N ≤
        Real.log (Real.log N) / 8 →
      halaszPrimeDiscrepancy (mrtMissingCoefficient F Q) t N ≤
        7 / 8 * Real.log (Real.log N) := by
  obtain ⟨C, hC⟩ := primeReciprocalInput
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll := (Real.tendsto_log_atTop.comp hlog).eventually
    (eventually_ge_atTop (100 * |C|))
  filter_upwards [hlog.eventually (eventually_ge_atTop (4 : ℝ)), hll] with N hl hllN
  dsimp only [Function.comp_def] at hllN
  intro F hF Q hQ hcut t hD
  let L := Real.log (Real.log N)
  let A := ∑ p ∈ (primesUpTo N).filter (fun p => p ∈ Q), (1 : ℝ) / p
  let B := ∑ p ∈ primesUpTo N, (1 : ℝ) / p
  let Z := ∑ p ∈ (primesUpTo N).filter (fun p => p ∉ Q),
    ‖1 - F p * conj (mrtArchimedeanTwist t p)‖ / p
  have hL : 0 ≤ L := by dsimp [L]; linarith [abs_nonneg C]
  have hCsmall : C ≤ L / 100 := by dsimp [L]; linarith [le_abs_self C]
  have hN1 : 1 < (N : ℝ) := (Real.log_pos_iff (Nat.cast_nonneg N)).mp (by linarith)
  have hN2 : (2 : ℝ) ≤ N := by
    have : 2 ≤ N := by exact_mod_cast hN1
    exact_mod_cast this
  have hB : B ≤ 101 / 100 * L := by
    have hh := (abs_le.mp (hC N hN2)).2
    rw [mrt_sievePrimesUpTo_nat] at hh
    dsimp [B, L]
    linarith
  have hsqrt : 2 ≤ Real.sqrt (Real.log N) := by
    have hs := Real.sq_sqrt (by linarith : 0 ≤ Real.log N)
    have hn := Real.sqrt_nonneg (Real.log N)
    nlinarith
  have hY2 : 2 ≤ Real.exp (Real.sqrt (Real.log N)) := by
    linarith [Real.add_one_le_exp (Real.sqrt (Real.log N))]
  have hA : A ≤ 51 / 100 * L := by
    have hsub : (primesUpTo N).filter (fun p => p ∈ Q) ⊆
        sievePrimesUpTo (Real.exp (Real.sqrt (Real.log N))) := by
      intro p hp
      obtain ⟨hpN, hpQ⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff (by positivity)).mpr
        (hcut p hpQ)), (mem_filter.mp hpN).2⟩
    have ha := sum_le_sum_of_subset_of_nonneg hsub
      (f := fun p : ℕ => (1 : ℝ) / p) (by intros; positivity)
    have hb := (abs_le.mp (hC _ hY2)).2
    rw [Real.log_exp, Real.log_sqrt (by linarith : 0 ≤ Real.log N)] at hb
    dsimp [A, L] at *
    linarith
  have hmass : (∑ p ∈ (primesUpTo N).filter (fun p => p ∉ Q), (1 : ℝ) / p) = B - A := by
    have hh := sum_filter_add_sum_filter_not (primesUpTo N) (fun p => p ∈ Q)
      (fun p : ℕ => (1 : ℝ) / p)
    dsimp [A, B]
    linarith
  have hAB : A ≤ B := by
    have hh : 0 ≤ ∑ p ∈ (primesUpTo N).filter (fun p => p ∉ Q), (1 : ℝ) / p := by positivity
    rw [hmass] at hh
    linarith
  have hZ := halasz_undeleted_discrepancy_sq F hF Q t N
  rw [hmass] at hZ
  have hh := halasz_near_discrepancy_numeric L A B Z
    (squaredDistance F (mrtArchimedeanTwist t) N) hL hAB hA hB hD hZ
  simpa only [halasz_masked_discrepancy_split F Q hQ t N, A, Z] using hh
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def halaszUnitReciprocal (F : ℕ → ℂ) (n : ℕ) : ℝ :=
  ‖mrtArithmetic (halaszUnitCorrection F) n‖ / (n : ℝ)
theorem halasz_unit_reciprocal_nonneg (F : ℕ → ℂ) (n : ℕ) :
    0 ≤ halaszUnitReciprocal F n := by unfold halaszUnitReciprocal; positivity
theorem halasz_unit_reciprocal_one (F : ℕ → ℂ) : halaszUnitReciprocal F 1 = 1 := by
  simp [halaszUnitReciprocal, halaszUnitCorrection, mrtArithmetic]
theorem halasz_unit_reciprocal_mul (F : ℕ → ℂ) {m n : ℕ} (hcop : m.Coprime n) :
    halaszUnitReciprocal F (m * n) = halaszUnitReciprocal F m * halaszUnitReciprocal F n := by
  have hh := mrtArithmetic_isMultiplicative (halaszUnitCorrection F)
    (fromPrimePowers_multiplicative _) (fromPrimePowers_one _)
  unfold halaszUnitReciprocal
  rw [hh.map_mul_of_coprime hcop, norm_mul, Nat.cast_mul, mul_div_mul_comm]
theorem halasz_unit_reciprocal_prime_pow (F : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    halaszUnitReciprocal F (p ^ k) =
      ‖halaszUnitCorrectionLocal F p k‖ * ((p : ℝ)⁻¹) ^ k := by
  unfold halaszUnitReciprocal
  rw [mrtArithmetic_apply_pos _ (pow_pos hp.pos k), halasz_unit_correction_prime_pow F hp,
    Nat.cast_pow, div_eq_mul_inv, inv_pow]
theorem halasz_unit_reciprocal_local_summable (F : ℕ → ℂ) (hF : OneBounded F)
    {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => halaszUnitReciprocal F (p ^ k)) := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hr : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr hp1
  apply Summable.of_nonneg_of_le (fun k => halasz_unit_reciprocal_nonneg F (p ^ k))
    (f := fun k => 2 * ((p : ℝ)⁻¹) ^ k)
  · intro k
    rw [halasz_unit_reciprocal_prime_pow F hp]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rcases k with _ | k
    · simp
    · exact halasz_unit_correction_local_bound F hF hp (Nat.succ_pos k)
  · exact (summable_geometric_of_lt_one (by positivity) hr).mul_left 2
theorem halasz_unit_reciprocal_local_bound (F : ℕ → ℂ) (hF : OneBounded F)
    (hF1 : F 1 = 1) {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, halaszUnitReciprocal F (p ^ k)) ≤
      Real.exp (‖1 - F p‖ / p + 4 / (p : ℝ) ^ 2) := by
  let r : ℝ := (p : ℝ)⁻¹
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hrhalf : r ≤ 1 / 2 := by simpa only [one_div] using inv_anti₀ (by norm_num) hp2
  have hr1 : r < 1 := by linarith
  have hs := halasz_unit_reciprocal_local_summable F hF hp
  have ht : (∑' k : ℕ, halaszUnitReciprocal F (p ^ (k + 2))) ≤
      2 * r ^ 2 * (1 - r)⁻¹ := by
    have hgeom := (summable_geometric_of_lt_one hr0 hr1).mul_left (2 * r ^ 2)
    rw [← tsum_geometric_of_lt_one hr0 hr1, ← tsum_mul_left]
    apply (hs.comp_injective (fun _ _ h => Nat.add_right_cancel h)).tsum_le_tsum _ hgeom
    intro k
    change halaszUnitReciprocal F (p ^ (k + 2)) ≤ _
    rw [halasz_unit_reciprocal_prime_pow F hp]
    have hh := halasz_unit_correction_local_bound F hF hp (by omega : 0 < k + 2)
    calc
      _ ≤ 2 * r ^ (k + 2) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by rw [pow_add]; ring
  have he : (∑' k : ℕ, halaszUnitReciprocal F (p ^ k)) =
      1 + ‖1 - F p‖ / p + ∑' k : ℕ, halaszUnitReciprocal F (p ^ (k + 2)) := by
    have hh := (hs.sum_add_tsum_nat_add 2).symm
    simpa [sum_range_succ, halasz_unit_reciprocal_prime_pow F hp,
      halaszUnitCorrectionLocal, hF1, norm_sub_rev, div_eq_mul_inv] using hh
  have hinv : (1 - r)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1 - r)).mpr
    linarith
  have htail : 2 * r ^ 2 * (1 - r)⁻¹ ≤ 4 / (p : ℝ) ^ 2 := by
    calc
      _ ≤ 2 * r ^ 2 * 2 := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by dsimp [r]; simp only [inv_pow, div_eq_mul_inv]; ring
  calc
    _ ≤ 1 + ‖1 - F p‖ / p + 4 / (p : ℝ) ^ 2 := by rw [he]; linarith
    _ ≤ _ := by
      have hh := Real.add_one_le_exp (‖1 - F p‖ / p + 4 / (p : ℝ) ^ 2)
      linarith
theorem halasz_unit_reciprocal_prefix_le_prod (F : ℕ → ℂ) (hF : OneBounded F) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ‖halaszUnitCorrection F n‖ / (n : ℝ)) ≤
      ∏ p ∈ (N + 1).primesBelow, ∑' k : ℕ, halaszUnitReciprocal F (p ^ k) := by
  have hlocal : ∀ {p : ℕ}, p.Prime →
      Summable (fun k : ℕ => ‖halaszUnitReciprocal F (p ^ k)‖) := by
    intro p hp
    simpa only [Real.norm_eq_abs, abs_of_nonneg (halasz_unit_reciprocal_nonneg F _)] using
      halasz_unit_reciprocal_local_summable F hF hp
  obtain ⟨_, he⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := halaszUnitReciprocal F) (halasz_unit_reciprocal_one F) (fun {_ _} h => halasz_unit_reciprocal_mul F h)
    hlocal (N + 1)
  have hi : HasSum ((Nat.smoothNumbers (N + 1)).indicator (halaszUnitReciprocal F))
      (∏ p ∈ (N + 1).primesBelow, ∑' k : ℕ, halaszUnitReciprocal F (p ^ k)) :=
    (hasSum_subtype_iff_indicator (f := halaszUnitReciprocal F)
      (s := Nat.smoothNumbers (N + 1))).mp he
  have hsum : (∑ n ∈ Icc 1 N, ‖halaszUnitCorrection F n‖ / (n : ℝ)) =
      ∑ n ∈ Icc 1 N, (Nat.smoothNumbers (N + 1)).indicator (halaszUnitReciprocal F) n := by
    apply sum_congr rfl
    intro n hn
    have hn' := mem_Icc.mp hn
    rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt hn'.1 (by omega))]
    unfold halaszUnitReciprocal
    rw [mrtArithmetic_apply_pos _ hn'.1]
  rw [hsum]
  have hfirst := hi.summable.sum_le_tsum (Icc 1 N)
    (fun n _ => Set.indicator_nonneg (fun n _ => halasz_unit_reciprocal_nonneg F n) n)
  rw [hi.tsum_eq] at hfirst
  exact hfirst
theorem halasz_unit_reciprocal_prod_bound (F : ℕ → ℂ) (hF : OneBounded F)
    (hF1 : F 1 = 1) (N : ℕ) :
    (∏ p ∈ primesUpTo N, ∑' k : ℕ, halaszUnitReciprocal F (p ^ k)) ≤
      Real.exp (halaszPrimeDiscrepancy F 0 N + 8) := by
  calc
    _ ≤ ∏ p ∈ primesUpTo N, Real.exp (‖1 - F p‖ / p + 4 / (p : ℝ) ^ 2) := by
      apply prod_le_prod₀
      · intro p _
        exact tsum_nonneg (fun _ => halasz_unit_reciprocal_nonneg F _)
      · intro p hp
        exact halasz_unit_reciprocal_local_bound F hF hF1 (mem_filter.mp hp).2
    _ = Real.exp ((∑ p ∈ primesUpTo N, ‖1 - F p‖ / p) +
        4 * ∑ p ∈ primesUpTo N, 1 / (p : ℝ) ^ 2) := by
      rw [← Real.exp_sum, sum_add_distrib, mul_sum]
      congr 2
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ Real.exp ((∑ p ∈ primesUpTo N, ‖1 - F p‖ / p) + 8) := by
      apply Real.exp_le_exp.mpr
      linarith [mrt_prime_inverse_square_sum N]
    _ = _ := by simp [halaszPrimeDiscrepancy, mrtArchimedeanTwist]
theorem halasz_unit_correction_reciprocal (F : ℕ → ℂ) (hF : OneBounded F)
    (hF1 : F 1 = 1) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ‖halaszUnitCorrection F n‖ / (n : ℝ)) ≤
      Real.exp (halaszPrimeDiscrepancy F 0 N + 8) :=
  (halasz_unit_reciprocal_prefix_le_prod F hF N).trans
    (halasz_unit_reciprocal_prod_bound F hF hF1 N)
theorem halasz_twisted_prime_discrepancy (F : ℕ → ℂ) (t : ℝ) (N : ℕ) :
    halaszPrimeDiscrepancy (halaszTwistedFunction F t) 0 N =
      halaszPrimeDiscrepancy F t N := by
  simp [halaszPrimeDiscrepancy, halaszTwistedFunction, mrtArchimedeanTwist]
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
theorem halasz_real_hyperbola (G : ℕ → ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal, G p.1 p.2) =
      ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d), G d m := by
  have hh := (halasz_sum_divisorsAntidiagonal (fun d m => (G d m : ℂ)) N).trans
    (halasz_hyperbola_rows (fun d m => (G d m : ℂ)) N)
  exact_mod_cast hh
theorem halasz_unit_logarithmic_sum (F : ℕ → ℂ) (hF : OneBounded F) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ‖halaszUnitCorrection F n‖ * Real.log n) ≤
      halaszPrimePowerLogConstant * N *
        ∑ n ∈ Icc 1 N, ‖halaszUnitCorrection F n‖ / (n : ℝ) := by
  have hC : 0 ≤ halaszPrimePowerLogConstant := by
    unfold halaszPrimePowerLogConstant
    positivity
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors,
        halaszPrimePowerLog d * ‖halaszUnitCorrection F (n / d)‖ :=
      sum_le_sum (fun n _ => halasz_unit_correction_log_bound F hF n)
    _ = ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d),
        halaszPrimePowerLog m * ‖halaszUnitCorrection F d‖ := by
      calc
        _ = ∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal,
            halaszPrimePowerLog p.2 * ‖halaszUnitCorrection F p.1‖ := by
          apply sum_congr rfl
          intro n _
          exact (Nat.sum_divisorsAntidiagonal' (fun d m =>
            halaszPrimePowerLog m * ‖halaszUnitCorrection F d‖)).symm
        _ = _ := halasz_real_hyperbola (fun d m => halaszPrimePowerLog m * ‖halaszUnitCorrection F d‖) N
    _ ≤ ∑ d ∈ Icc 1 N, (halaszPrimePowerLogConstant * N) *
        (‖halaszUnitCorrection F d‖ / (d : ℝ)) := by
      apply sum_le_sum
      intro d hd
      have hd0 : 0 < d := (mem_Icc.mp hd).1
      have hq : 1 ≤ N / d := (Nat.le_div_iff_mul_le hd0).mpr (by simpa using (mem_Icc.mp hd).2)
      rw [← sum_mul]
      calc
        _ ≤ (halaszPrimePowerLogConstant * (N / d : ℕ)) * ‖halaszUnitCorrection F d‖ :=
          mul_le_mul_of_nonneg_right (halasz_prime_power_log_sum (N / d) hq) (norm_nonneg _)
        _ ≤ (halaszPrimePowerLogConstant * ((N : ℝ) / d)) * ‖halaszUnitCorrection F d‖ := by
          gcongr
          exact Nat.cast_div_le
        _ = _ := by ring
    _ = _ := (mul_sum _ _ _).symm
theorem halasz_positive_log_to_mean (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    (N : ℕ) (hN : 1 ≤ N) :
    Real.log N * (∑ n ∈ Icc 1 N, g n) ≤
      (∑ n ∈ Icc 1 N, g n * Real.log n) +
        (N : ℝ) * ∑ n ∈ Icc 1 N, g n / n := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hh := Real.log_le_sub_one_of_pos (div_pos hN0 hn0)
  rw [Real.log_div hN0.ne' hn0.ne'] at hh
  have hm := mul_le_mul_of_nonneg_left hh (hg n)
  have he : (N : ℝ) * (g n / n) = g n * ((N : ℝ) / n) := by ring
  rw [he]
  nlinarith [hg n]
theorem halasz_unit_correction_mean (F : ℕ → ℂ) (hF : OneBounded F)
    (hF1 : F 1 = 1) (N : ℕ) (hN : 2 ≤ N) :
    (∑ n ∈ Icc 1 N, ‖halaszUnitCorrection F n‖) ≤
      (halaszPrimePowerLogConstant + 1) * N / Real.log N *
        Real.exp (halaszPrimeDiscrepancy F 0 N + 8) := by
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC : 0 ≤ halaszPrimePowerLogConstant + 1 := by
    unfold halaszPrimePowerLogConstant
    positivity
  have hh := halasz_positive_log_to_mean (fun n => ‖halaszUnitCorrection F n‖)
    (fun _ => norm_nonneg _) N (by omega)
  have hw := halasz_unit_logarithmic_sum F hF N
  have he := halasz_unit_correction_reciprocal F hF hF1 N
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hl).mpr
  have hmul := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (halaszPrimePowerLogConstant + 1) * (N : ℝ) by positivity)
  calc
    _ ≤ (halaszPrimePowerLogConstant + 1) * N *
        ∑ n ∈ Icc 1 N, ‖halaszUnitCorrection F n‖ / (n : ℝ) := by nlinarith
    _ ≤ (halaszPrimePowerLogConstant + 1) * N *
        Real.exp (halaszPrimeDiscrepancy F 0 N + 8) := hmul
    _ = _ := by ring
theorem halasz_near_correction_mean :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (F : ℕ → ℂ), F 1 = 1 → OneBounded F →
      ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p : ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ t : ℝ, squaredDistance F (mrtArchimedeanTwist t) N ≤
        Real.log (Real.log N) / 8 →
      (∑ n ∈ Icc 1 N,
        ‖halaszUnitCorrection (halaszTwistedFunction (mrtMissingCoefficient F Q) t) n‖) ≤
          ((halaszPrimePowerLogConstant + 1) * Real.exp 8) * N *
            (Real.log N) ^ (-1 / (8 : ℝ)) := by
  filter_upwards [halasz_near_masked_discrepancy, Filter.eventually_ge_atTop 2]
    with N hN hN2
  intro F hF1 hF Q hQ hcut t hD
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC : 0 ≤ halaszPrimePowerLogConstant + 1 := by
    unfold halaszPrimePowerLogConstant
    positivity
  have hmean := halasz_unit_correction_mean (halaszTwistedFunction (mrtMissingCoefficient F Q) t)
    (halasz_twisted_oneBounded _ (mrtMissingCoefficient_oneBounded F hF Q) t)
    (halasz_twisted_one _ (mrtMissingCoefficient_one F hF1 Q hQ) t) N hN2
  rw [halasz_twisted_prime_discrepancy] at hmean
  apply hmean.trans
  have hdis := hN F hF Q hQ hcut t hD
  have he : Real.exp (7 / 8 * Real.log (Real.log N) + 8) =
      Real.exp 8 * (Real.log N) ^ (7 / (8 : ℝ)) := by
    rw [Real.rpow_def_of_pos hl, ← Real.exp_add]
    congr 1
    ring
  have hp : (Real.log N) ^ (7 / (8 : ℝ)) / Real.log N =
      (Real.log N) ^ (-1 / (8 : ℝ)) := by
    calc
      _ = (Real.log N) ^ (7 / (8 : ℝ)) / (Real.log N) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      _ = (Real.log N) ^ (7 / (8 : ℝ) - 1) := (Real.rpow_sub hl _ _).symm
      _ = _ := by norm_num
  calc
    _ ≤ (halaszPrimePowerLogConstant + 1) * N / Real.log N *
        Real.exp (7 / 8 * Real.log (Real.log N) + 8) := by gcongr
    _ = ((halaszPrimePowerLogConstant + 1) * Real.exp 8) * N *
        ((Real.log N) ^ (7 / (8 : ℝ)) / Real.log N) := by rw [he]; ring
    _ = _ := by rw [hp]
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
noncomputable def halaszPhaseMean (F : ℕ → ℂ) (t : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 N, F n * halaszPowerPhase t n
noncomputable def halaszUnitMain (F : ℕ → ℂ) (N : ℕ) : ℂ :=
  (N : ℂ) * ∑ d ∈ Icc 1 N, halaszUnitCorrection F d / (d : ℂ)
theorem halasz_power_phase_mul (t x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    halaszPowerPhase t (x * y) = halaszPowerPhase t x * halaszPowerPhase t y := by
  simp only [halaszPowerPhase, Real.log_mul hx.ne' hy.ne', mul_add,
    Complex.ofReal_add, add_mul, Complex.exp_add]
theorem halasz_phase_factor_norm (t x : ℝ) :
    ‖halaszPowerPhase t x / (1 + (-t : ℂ) * Complex.I)‖ ≤ 1 := by
  have hd : 1 ≤ ‖(1 : ℂ) + (-t : ℂ) * Complex.I‖ := by
    simpa [Complex.mul_re] using Complex.re_le_norm ((1 : ℂ) + (-t : ℂ) * Complex.I)
  rw [norm_div, halasz_power_phase_norm]
  exact (div_le_one (by linarith)).mpr hd
theorem halasz_phase_mean_hyperbola (F : ℕ → ℂ) (hF : Multiplicative F)
    (hF1 : F 1 = 1) (t : ℝ) (N : ℕ) :
    halaszPhaseMean F t N = ∑ d ∈ Icc 1 N,
      halaszUnitCorrection F d * halaszPowerPhase t d *
        ∑ m ∈ Icc 1 (N / d), halaszPowerPhase t m := by
  unfold halaszPhaseMean
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal,
        halaszUnitCorrection F p.1 * halaszPowerPhase t (p.1 * p.2) := by
      apply sum_congr rfl
      intro n hn
      rw [halasz_unit_correction_divisor_sum F hF hF1 (mem_Icc.mp hn).1, sum_mul,
        Nat.sum_divisorsAntidiagonal (fun a b =>
          halaszUnitCorrection F a * halaszPowerPhase t (a * b))]
      apply sum_congr rfl
      intro d hd
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
    _ = ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d),
        halaszUnitCorrection F d * halaszPowerPhase t (d * m) :=
      (halasz_sum_divisorsAntidiagonal (fun d m =>
        halaszUnitCorrection F d * halaszPowerPhase t (d * m)) N).trans
          (halasz_hyperbola_rows (fun d m =>
            halaszUnitCorrection F d * halaszPowerPhase t (d * m)) N)
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      rw [mul_sum]
      apply sum_congr rfl
      intro m hm
      rw [halasz_power_phase_mul t d m
        (by exact_mod_cast (mem_Icc.mp hd).1) (by exact_mod_cast (mem_Icc.mp hm).1)]
      ring
theorem halasz_phase_main_local (t : ℝ) (N d : ℕ) (hd : 0 < d) :
    halaszPowerPhase t d *
      (((N : ℝ) / d : ℝ) * halaszPowerPhase t ((N : ℝ) / d) /
        (1 + (-t : ℂ) * Complex.I)) =
      (halaszPowerPhase t N / (1 + (-t : ℂ) * Complex.I)) * (N : ℂ) / d := by
  by_cases hN : N = 0
  · subst N; simp
  have hdp : 0 < (d : ℝ) := by exact_mod_cast hd
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hN)
  have he := halasz_power_phase_mul t d ((N : ℝ) / d) hdp (div_pos hNp hdp)
  rw [mul_div_cancel₀ _ hdp.ne'] at he
  push_cast
  rw [he]
  ring
theorem halasz_phase_mean_main_error (F : ℕ → ℂ) (hF : Multiplicative F)
    (hF1 : F 1 = 1) (t : ℝ) (N : ℕ) :
    ‖halaszPhaseMean F t N -
      (halaszPowerPhase t N / (1 + (-t : ℂ) * Complex.I)) * halaszUnitMain F N‖ ≤
      9 * (1 + |t|) * ∑ d ∈ Icc 1 N, ‖halaszUnitCorrection F d‖ := by
  have he : halaszPhaseMean F t N -
      (halaszPowerPhase t N / (1 + (-t : ℂ) * Complex.I)) * halaszUnitMain F N =
      ∑ d ∈ Icc 1 N, halaszUnitCorrection F d * halaszPowerPhase t d *
        ((∑ m ∈ Icc 1 (N / d), halaszPowerPhase t m) -
          (((N : ℝ) / d : ℝ) * halaszPowerPhase t ((N : ℝ) / d) /
            (1 + (-t : ℂ) * Complex.I))) := by
    rw [halasz_phase_mean_hyperbola F hF hF1, halaszUnitMain, ← mul_assoc, mul_sum,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro d hd
    have hh := halasz_phase_main_local t N d (mem_Icc.mp hd).1
    calc
      _ = halaszUnitCorrection F d * halaszPowerPhase t d *
          (∑ m ∈ Icc 1 (N / d), halaszPowerPhase t m) -
          halaszUnitCorrection F d *
            ((halaszPowerPhase t N / (1 + (-t : ℂ) * Complex.I)) * (N : ℂ) / d) := by ring
      _ = _ := by rw [← hh]; ring
  rw [he]
  calc
    _ ≤ ∑ d ∈ Icc 1 N, ‖halaszUnitCorrection F d * halaszPowerPhase t d *
        ((∑ m ∈ Icc 1 (N / d), halaszPowerPhase t m) -
          (((N : ℝ) / d : ℝ) * halaszPowerPhase t ((N : ℝ) / d) /
            (1 + (-t : ℂ) * Complex.I)))‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Icc 1 N, ‖halaszUnitCorrection F d‖ * (9 * (1 + |t|)) := by
      apply sum_le_sum
      intro d hd
      have hh := halasz_power_phase_sum_real t ((N : ℝ) / d) (by positivity)
      rw [Nat.floor_div_natCast, Nat.floor_natCast] at hh
      simpa only [norm_mul, halasz_power_phase_norm, mul_one] using
        mul_le_mul_of_nonneg_left hh (norm_nonneg (halaszUnitCorrection F d))
    _ = _ := by rw [← sum_mul]; ring
theorem halasz_unit_renormalization (F : ℕ → ℂ) (hF : Multiplicative F)
    (hF1 : F 1 = 1) (t : ℝ) (N : ℕ) :
    ‖halaszPhaseMean F t N -
      (halaszPowerPhase t N / (1 + (-t : ℂ) * Complex.I)) * halaszPhaseMean F 0 N‖ ≤
      18 * (1 + |t|) * ∑ d ∈ Icc 1 N, ‖halaszUnitCorrection F d‖ := by
  have hzero : halaszPowerPhase 0 N / (1 + (-(0 : ℝ) : ℂ) * Complex.I) = 1 := by
    simp [halaszPowerPhase]
  have h0 := halasz_phase_mean_main_error F hF hF1 0 N
  rw [hzero, one_mul] at h0
  norm_num at h0
  have ht := halasz_phase_mean_main_error F hF hF1 t N
  have he : halaszPhaseMean F t N -
      (halaszPowerPhase t N / (1 + (-t : ℂ) * Complex.I)) * halaszPhaseMean F 0 N =
      (halaszPhaseMean F t N -
        (halaszPowerPhase t N / (1 + (-t : ℂ) * Complex.I)) * halaszUnitMain F N) +
      (halaszPowerPhase t N / (1 + (-t : ℂ) * Complex.I)) *
        (halaszUnitMain F N - halaszPhaseMean F 0 N) := by ring
  rw [he]
  apply (norm_add_le _ _).trans
  have hh : ‖(halaszPowerPhase t N / (1 + (-t : ℂ) * Complex.I)) *
        (halaszUnitMain F N - halaszPhaseMean F 0 N)‖ ≤
      9 * ∑ d ∈ Icc 1 N, ‖halaszUnitCorrection F d‖ := by
    rw [norm_mul, norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right (halasz_phase_factor_norm t N) (norm_nonneg _)).trans
      (by simpa using h0)
  have hmass : 0 ≤ ∑ d ∈ Icc 1 N, ‖halaszUnitCorrection F d‖ := sum_nonneg (fun _ _ => norm_nonneg _)
  nlinarith [abs_nonneg t]
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset Filter
theorem halasz_near_renormalization :
    ∀ᶠ N : ℕ in atTop, ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p : ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ t : ℝ, squaredDistance F (mrtArchimedeanTwist t) N ≤
        Real.log (Real.log N) / 8 →
      ∀ u : ℝ, |u| ≤ (Real.log N) ^ (1 / (16 : ℝ)) →
      let G := halaszTwistedFunction (mrtMissingCoefficient F Q) t
      ‖halaszPhaseMean G u N -
        (halaszPowerPhase u N / (1 + (-u : ℂ) * Complex.I)) * halaszPhaseMean G 0 N‖ ≤
      (36 * (halaszPrimePowerLogConstant + 1) * Real.exp 8) * N *
        (Real.log N) ^ (-1 / (16 : ℝ)) := by
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [halasz_near_correction_mean, hlog] with N hmean hlogN
  intro F hF1 hFm hFb Q hQ hcut t hD u hu
  dsimp only
  let G := halaszTwistedFunction (mrtMissingCoefficient F Q) t
  have hGm : Multiplicative G := halasz_twisted_multiplicative _
    (mrtMissingCoefficient_multiplicative F hFm Q hQ) t
  have hG1 : G 1 = 1 := halasz_twisted_one _ (mrtMissingCoefficient_one F hF1 Q hQ) t
  have hh := halasz_unit_renormalization G hGm hG1 u N
  have hm := hmean F hF1 hFb Q hQ hcut t hD
  have hl : 0 < Real.log (N : ℝ) := by linarith
  have hp : 1 ≤ (Real.log N) ^ (1 / (16 : ℝ)) := Real.one_le_rpow hlogN (by norm_num)
  have hb : 18 * (1 + |u|) ≤ 36 * (Real.log N) ^ (1 / (16 : ℝ)) := by linarith
  have hc : 0 ≤ (halaszPrimePowerLogConstant + 1) * Real.exp 8 := by
    unfold halaszPrimePowerLogConstant
    positivity
  have he : (Real.log N) ^ (1 / (16 : ℝ)) * (Real.log N) ^ (-1 / (8 : ℝ)) =
      (Real.log N) ^ (-1 / (16 : ℝ)) := by
    rw [← Real.rpow_add hl]
    norm_num
  apply hh.trans
  calc
    _ ≤ (36 * (Real.log N) ^ (1 / (16 : ℝ))) *
        (((halaszPrimePowerLogConstant + 1) * Real.exp 8) * N *
          (Real.log N) ^ (-1 / (8 : ℝ))) := by
      exact mul_le_mul hb hm (sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
    _ = (36 * (halaszPrimePowerLogConstant + 1) * Real.exp 8) * N *
        ((Real.log N) ^ (1 / (16 : ℝ)) * (Real.log N) ^ (-1 / (8 : ℝ))) := by ring
    _ = _ := by rw [he]
end TwoPointCorrelations
end OAI
end
