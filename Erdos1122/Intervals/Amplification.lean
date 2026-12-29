/-
Apache-2.0 (see ../../LICENSES/Apache-2.0.txt). Adapted for Lean 4.37.1 from
CGandGameEngineLearner/goldbach-proofs@99902c2bc14b6f097f42b8fc63f0ecc4a78bc697,
lean/Conjectures/Erdos/P1201.lean by kingsznhone, lines 15607–17320.
Extracted sections, module boundaries and local API repairs for Erdős #1122.

Adapted under Apache-2.0 from OpenAI math revision
3344da59991ed94f9ba711217b29c1d760badfa6,
PrimeNumberTheoremAnd MertensClassical, and Chojecki 2026.
-/
module

public import Erdos1122.Intervals.MellinBands
public import Erdos1122.Intervals.PrimeBands

@[expose] public section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open scoped Topology

section
namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped Classical
noncomputable def mrtBandLower (P Q : ℝ) (j : ℕ) : ℝ :=
  Real.exp ((j : ℝ) ^ (4 * j) * (Real.log Q) ^ (j - 1) * Real.log P)
noncomputable def mrtBandUpper (Q : ℝ) (j : ℕ) : ℝ :=
  Real.exp ((j : ℝ) ^ (4 * j + 2) * (Real.log Q) ^ j)
theorem mrtBandLower_one (P Q : ℝ) (hP : 0 < P) : mrtBandLower P Q 1 = P := by
  simp [mrtBandLower, Real.exp_log hP]
theorem mrtBandUpper_one (Q : ℝ) (hQ : 0 < Q) : mrtBandUpper Q 1 = Q := by
  simp [mrtBandUpper, Real.exp_log hQ]
theorem mrt_band_log_ratio (P Q : ℝ) (j : ℕ) (hj : 1 ≤ j) (hQ : 1 < Q) :
    Real.log (mrtBandLower P Q j) / Real.log (mrtBandUpper Q j) =
      (Real.log P / Real.log Q) / (j : ℝ) ^ 2 := by
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have hq0 : Real.log Q ≠ 0 := (Real.log_pos hQ).ne'
  have hpow : (Real.log Q) ^ j = (Real.log Q) ^ (j - 1) * Real.log Q := by
    rw [← pow_succ]
    congr 1
    omega
  simp only [mrtBandLower, mrtBandUpper, Real.log_exp]
  rw [pow_add, hpow]
  field_simp [hj0, hq0]
theorem mrt_band_endpoints (P Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogQ : 1 ≤ Real.log Q) :
    2 ≤ mrtBandLower P Q j ∧ mrtBandLower P Q j ≤ mrtBandUpper Q j := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hp0 : 0 < P := by linarith
  have hq0 : 0 < Q := hp0.trans_le hPQ
  have hlp : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have hlpq : Real.log P ≤ Real.log Q := Real.log_le_log hp0 hPQ
  have hc : 1 ≤ (j : ℝ) ^ (4 * j) * Real.log Q ^ (j - 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hj1) (one_le_pow₀ hlogQ)
  constructor
  · calc
      2 ≤ P := hP
      _ = Real.exp (Real.log P) := (Real.exp_log hp0).symm
      _ ≤ mrtBandLower P Q j := by
        apply Real.exp_le_exp.mpr
        nlinarith
  · apply Real.exp_le_exp.mpr
    have hpow : (Real.log Q) ^ j = (Real.log Q) ^ (j - 1) * Real.log Q := by
      rw [← pow_succ]
      congr 1
      omega
    calc
      (j : ℝ) ^ (4 * j) * Real.log Q ^ (j - 1) * Real.log P ≤
          (j : ℝ) ^ (4 * j) * Real.log Q ^ (j - 1) * Real.log Q :=
        mul_le_mul_of_nonneg_left hlpq (by positivity)
      _ = (j : ℝ) ^ (4 * j) * Real.log Q ^ j := by rw [hpow]; ring
      _ ≤ (j : ℝ) ^ (4 * j + 2) * Real.log Q ^ j :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hj1 (by omega)) (by positivity)
theorem mrt_band_index_le_log_upper (Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hlogQ : 1 ≤ Real.log Q) : (j : ℝ) ≤ Real.log (mrtBandUpper Q j) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  simp only [mrtBandUpper, Real.log_exp]
  calc
    (j : ℝ) ≤ (j : ℝ) ^ (4 * j + 2) := by
      simpa using pow_le_pow_right₀ hj1 (show 1 ≤ 4 * j + 2 by omega)
    _ ≤ (j : ℝ) ^ (4 * j + 2) * Real.log Q ^ j := by
      have hh := one_le_pow₀ (n := j) hlogQ
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ j) (4 * j + 2)]
theorem mrt_band_ratio_sum (P Q : ℝ) (J : ℕ) (hP : 1 ≤ P) (hQ : 1 < Q) :
    (∑ j ∈ Icc 1 J, Real.log (mrtBandLower P Q j) /
      Real.log (mrtBandUpper Q j)) ≤ 2 * Real.log P / Real.log Q := by
  have hr : 0 ≤ Real.log P / Real.log Q := div_nonneg
    (Real.log_nonneg hP) (Real.log_pos hQ).le
  have hs : (∑ j ∈ Icc 1 J, ((j : ℝ) ^ 2)⁻¹) ≤ 2 := by
    have he : Icc 1 J = Ioo 0 (J + 1) := by ext j; simp; omega
    rw [he]
    simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 (J + 1))
  calc
    _ = (Real.log P / Real.log Q) * ∑ j ∈ Icc 1 J, ((j : ℝ) ^ 2)⁻¹ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [mrt_band_log_ratio P Q j (mem_Icc.mp hj).1 hQ]
      ring
    _ ≤ (Real.log P / Real.log Q) * 2 := mul_le_mul_of_nonneg_left hs hr
    _ = _ := by ring
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
noncomputable def mrtFrequencyExponent (η : ℝ) (j : ℕ) : ℝ :=
  1 / 4 - η * (1 + 1 / (2 * ((j : ℝ) + 1)))
theorem mrtFrequencyExponent_zero (η : ℝ) :
    mrtFrequencyExponent η 0 = 1 / 4 - 3 * η / 2 := by
  unfold mrtFrequencyExponent
  norm_num
  ring
theorem mrtFrequencyExponent_bounds {η : ℝ} (hη : 0 ≤ η) (j : ℕ) :
    1 / 4 - 3 * η / 2 ≤ mrtFrequencyExponent η j ∧
      mrtFrequencyExponent η j ≤ 1 / 4 - η := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hi : (1 : ℝ) / (2 * ((j : ℝ) + 1)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hi0 : (0 : ℝ) ≤ 1 / (2 * ((j : ℝ) + 1)) := by positivity
  unfold mrtFrequencyExponent
  constructor
  · have hh := mul_le_mul_of_nonneg_left hi hη
    nlinarith
  · have hh := mul_nonneg hη hi0
    nlinarith
theorem mrtFrequencyExponent_nonneg {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1 / 6)
    (j : ℕ) : 0 ≤ mrtFrequencyExponent η j := by
  have hh := (mrtFrequencyExponent_bounds hη j).1
  linarith
theorem mrtFrequencyExponent_gap (η : ℝ) (j : ℕ) :
    mrtFrequencyExponent η (j + 1) - mrtFrequencyExponent η j =
      η / (2 * ((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
  have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (j : ℝ) + 2 ≠ 0 := by positivity
  unfold mrtFrequencyExponent
  push_cast
  field_simp [h1, h2]
  ring
theorem mrtFrequencyExponent_gap_lower {η : ℝ} (hη : 0 ≤ η) (j : ℕ) :
    η / (2 * ((j : ℝ) + 2) ^ 2) ≤
      mrtFrequencyExponent η (j + 1) - mrtFrequencyExponent η j := by
  rw [mrtFrequencyExponent_gap]
  apply div_le_div_of_nonneg_left hη (by positivity)
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith
theorem mrt_frequency_gap_saving {η x : ℝ} (hη : 0 ≤ η) (hx : 0 ≤ x) (j : ℕ) :
    2 * x * (mrtFrequencyExponent η j - mrtFrequencyExponent η (j + 1) +
      η / (4 * ((j : ℝ) + 2) ^ 2)) ≤ -η * x / (2 * ((j : ℝ) + 2) ^ 2) := by
  have hh := mul_le_mul_of_nonneg_left (mrtFrequencyExponent_gap_lower hη j)
    (show 0 ≤ 2 * x by positivity)
  have he : 2 * (η / (4 * ((j : ℝ) + 2) ^ 2)) =
      η / (2 * ((j : ℝ) + 2) ^ 2) := by
    field_simp
    ring
  rw [show -η * x / (2 * ((j : ℝ) + 2) ^ 2) =
      -x * (η / (2 * ((j : ℝ) + 2) ^ 2)) by ring]
  nlinarith
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
theorem mrt_factorial_square_exp (r : ℕ) :
    (r.factorial : ℝ) ^ 2 ≤
      Real.exp (2 * (r : ℝ) * Real.log (max 1 (r : ℝ))) := by
  by_cases hr : r = 0
  · subst r
    norm_num
  · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have hf : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
    calc
      _ ≤ ((r : ℝ) ^ r) ^ 2 := pow_le_pow_left₀ (by positivity) hf 2
      _ = _ := by
        rw [max_eq_right hrR, mrt_nat_pow_eq_exp (by positivity : (0 : ℝ) < r),
          ← Real.exp_natCast_mul]
        congr 1
        ring
theorem mrt_amplification_log_cost {Y u : ℝ}
    (hY : 1 ≤ Real.log Y) (hu : 1 ≤ Real.log u) (hY0 : 0 < Y) (hu0 : 0 < u) :
    (mrtAmplificationOrder Y u : ℝ) *
        Real.log (max 1 (mrtAmplificationOrder Y u : ℝ)) ≤
      (Real.log u / Real.log Y + 1) * (Real.log (Real.log u) + 1) := by
  have hY1 : 1 < Y := (Real.log_pos_iff hY0.le).mp (by linarith)
  have hu1 : 1 ≤ u := (Real.log_nonneg_iff hu0).mp (by linarith)
  let r : ℕ := mrtAmplificationOrder Y u
  have hr := (mrt_amplification_order_bounds hY1 hu1).2.2.le
  change (r : ℝ) ≤ Real.log u / Real.log Y + 1 at hr
  have hx0 : 0 < Real.log u := by linarith
  have hquot : Real.log u / Real.log Y ≤ Real.log u :=
    div_le_self hx0.le hY
  have hmax : max 1 (r : ℝ) ≤ 2 * Real.log u := by
    apply max_le
    · linarith
    · linarith
  have hlog : Real.log (max 1 (r : ℝ)) ≤ Real.log (Real.log u) + 1 := by
    calc
      _ ≤ Real.log (2 * Real.log u) := Real.log_le_log (by positivity) hmax
      _ = Real.log 2 + Real.log (Real.log u) := Real.log_mul (by norm_num) hx0.ne'
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul hr hlog (Real.log_nonneg (le_max_left _ _))
    (by positivity)
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
noncomputable def mrtAmplificationCost (r : ℕ) (y a : ℝ) : ℝ :=
  ((r : ℝ) + 1) * Real.log 2 + y +
    2 * (r : ℝ) * Real.log (max 1 (r : ℝ)) + 2 * a * y
theorem mrt_mixed_threshold_exponent {η x y : ℝ} (hη : 0 ≤ η)
    (hη' : η ≤ 1 / 6) (hx : 0 ≤ x) (j r : ℕ)
    (hr : (r : ℝ) * y ≤ x + y)
    (hcost : mrtAmplificationCost r y (mrtFrequencyExponent η j) ≤
      η * x / (2 * ((j : ℝ) + 2) ^ 2)) :
    -2 * mrtFrequencyExponent η (j + 1) * x +
      (((r : ℝ) + 1) * Real.log 2 + y) +
      2 * (r : ℝ) * Real.log (max 1 (r : ℝ)) +
      2 * (r : ℝ) * mrtFrequencyExponent η j * y ≤
      -η * x / (2 * ((j : ℝ) + 2) ^ 2) := by
  have ha := mrtFrequencyExponent_nonneg hη hη' j
  have hr' := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 * mrtFrequencyExponent η j
    by positivity)
  have hg := mrt_frequency_gap_saving hη hx j
  have he : 2 * x * (η / (4 * ((j : ℝ) + 2) ^ 2)) =
      η * x / (2 * ((j : ℝ) + 2) ^ 2) := by field_simp; ring
  unfold mrtAmplificationCost at hcost
  nlinarith
theorem mrt_mixed_threshold_bound {η x y τ : ℝ} (hη : 0 ≤ η)
    (hη' : η ≤ 1 / 6) (hx : 0 ≤ x) (hy : 0 ≤ y) (hτ : 0 ≤ τ)
    (j r : ℕ) (hr : (r : ℝ) * y ≤ x + y)
    (hcost : mrtAmplificationCost r y (mrtFrequencyExponent η j) ≤
      η * x / (2 * ((j : ℝ) + 2) ^ 2)) :
    Real.exp (-2 * mrtFrequencyExponent η (j + 1) * x) *
        (τ + (2 : ℝ) ^ (r + 1) * Real.exp y) * (r.factorial : ℝ) ^ 2 /
        Real.exp (-mrtFrequencyExponent η j * y) ^ (2 * r) ≤
      (τ + 1) * Real.exp (-η * x / (2 * ((j : ℝ) + 2) ^ 2)) := by
  let g := ((r : ℝ) + 1) * Real.log 2 + y
  let f := 2 * (r : ℝ) * Real.log (max 1 (r : ℝ))
  let d := -(2 * (r : ℝ) * mrtFrequencyExponent η j * y)
  have hpow : (2 : ℝ) ^ (r + 1) * Real.exp y = Real.exp g := by
    rw [mrt_nat_pow_eq_exp (by norm_num), ← Real.exp_add]
    congr 1
    simp only [Nat.cast_add, Nat.cast_one]
    rfl
  have hden : Real.exp (-mrtFrequencyExponent η j * y) ^ (2 * r) =
      Real.exp d := by
    rw [← Real.exp_natCast_mul]
    congr 1
    dsimp [d]
    push_cast
    ring
  have hg0 : 0 ≤ g := by
    dsimp [g]
    positivity
  have hg1 : 1 ≤ Real.exp g := Real.one_le_exp_iff.mpr hg0
  have hsum : τ + Real.exp g ≤ (τ + 1) * Real.exp g := by nlinarith
  rw [hpow, hden]
  calc
    _ ≤ Real.exp (-2 * mrtFrequencyExponent η (j + 1) * x) *
        ((τ + 1) * Real.exp g) * Real.exp f / Real.exp d := by
      apply div_le_div_of_nonneg_right _ (Real.exp_pos d).le
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      · exact mrt_factorial_square_exp r
      · positivity
      · positivity
    _ = (τ + 1) * Real.exp
        (-2 * mrtFrequencyExponent η (j + 1) * x + g + f - d) := by
      have he : Real.exp (-2 * mrtFrequencyExponent η (j + 1) * x + g + f - d) =
          Real.exp (-2 * mrtFrequencyExponent η (j + 1) * x) *
            Real.exp g * Real.exp f / Real.exp d := by
        rw [Real.exp_sub, Real.exp_add, Real.exp_add]
      rw [he]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ τ + 1)
      apply Real.exp_le_exp.mpr
      dsimp [g, f, d]
      convert mrt_mixed_threshold_exponent hη hη' hx j r hr hcost using 1
      ring
theorem mrt_amplification_cost_bound {Y u a : ℝ}
    (hY : 1 ≤ Real.log Y) (hu : 1 ≤ Real.log u) (hY0 : 0 < Y) (hu0 : 0 < u) :
    mrtAmplificationCost (mrtAmplificationOrder Y u) (Real.log Y) a ≤
      (Real.log u / Real.log Y + 2) * Real.log 2 + Real.log Y +
        2 * (Real.log u / Real.log Y + 1) * (Real.log (Real.log u) + 1) +
        2 * a * Real.log Y := by
  have hY1 : 1 < Y := (Real.log_pos_iff hY0.le).mp (by linarith)
  have hu1 : 1 ≤ u := (Real.log_nonneg_iff hu0).mp (by linarith)
  have hr := (mrt_amplification_order_bounds hY1 hu1).2.2.le
  have hc := mrt_amplification_log_cost hY hu hY0 hu0
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hh := mul_le_mul_of_nonneg_right (add_le_add_right hr 1) hlog2
  unfold mrtAmplificationCost
  nlinarith
theorem mrt_mixed_threshold_amplification {η Y u τ : ℝ} (hη : 0 ≤ η)
    (hη' : η ≤ 1 / 6) (hY : 1 < Y) (hu : 1 ≤ u) (hτ : 0 ≤ τ) (j : ℕ)
    (hcost : mrtAmplificationCost (mrtAmplificationOrder Y u) (Real.log Y)
        (mrtFrequencyExponent η j) ≤
      η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2)) :
    Real.exp (-2 * mrtFrequencyExponent η (j + 1) * Real.log u) *
        (τ + (2 : ℝ) ^ (mrtAmplificationOrder Y u + 1) * Y) *
        ((mrtAmplificationOrder Y u).factorial : ℝ) ^ 2 /
        Real.exp (-mrtFrequencyExponent η j * Real.log Y) ^
          (2 * mrtAmplificationOrder Y u) ≤
      (τ + 1) * Real.exp (-η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2)) := by
  have hy := Real.log_pos hY
  have hr := mul_le_mul_of_nonneg_right
    (mrt_amplification_order_bounds hY hu).2.2.le hy.le
  rw [add_mul, div_mul_cancel₀ _ hy.ne', one_mul] at hr
  simpa only [Real.exp_log (by linarith : 0 < Y)] using
    mrt_mixed_threshold_bound hη hη' (Real.log_nonneg hu) hy.le hτ j
      (mrtAmplificationOrder Y u) hr hcost
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
theorem mrt_amplification_cost_coarse {Y u a : ℝ}
    (hY0 : 0 < Y) (hu0 : 0 < u) (hY : 1 ≤ Real.log Y)
    (hYu : Real.log Y ≤ Real.log u) (ha : a ≤ 1 / 4) :
    mrtAmplificationCost (mrtAmplificationOrder Y u) (Real.log Y) a ≤
      8 * (Real.log u / Real.log Y) * (Real.log (Real.log u) + 1) +
        2 * Real.log Y := by
  have hu : 1 ≤ Real.log u := hY.trans hYu
  have hx0 : 0 ≤ Real.log u := by linarith
  have hy0 : 0 < Real.log Y := by linarith
  have hq : 1 ≤ Real.log u / Real.log Y := (le_div_iff₀ hy0).mpr (by simpa using hYu)
  have hl : 1 ≤ Real.log (Real.log u) + 1 := by
    linarith [Real.log_nonneg hu]
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hm := mul_le_mul_of_nonneg_left hlog1
    (show 0 ≤ Real.log u / Real.log Y + 2 by positivity)
  have hql := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ Real.log u / Real.log Y by positivity)
  have hq1 := mul_le_mul_of_nonneg_right hq
    (show 0 ≤ Real.log (Real.log u) + 1 by positivity)
  have hay := mul_le_mul_of_nonneg_right ha hy0.le
  have hc := mrt_amplification_cost_bound hY hu hY0 hu0 (a := a)
  nlinarith
theorem mrt_mixed_scale_guard {η x y d : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y) (hd : 0 < d)
    (hsep : 32 * d * (Real.log x + 1) ≤ η * y)
    (hsize : 8 * d * y ≤ η * x) :
    8 * (x / y) * (Real.log x + 1) + 2 * y ≤ η * x / (2 * d) := by
  have hh := mul_le_mul_of_nonneg_left hsep (div_nonneg hx hy.le)
  have he : x / y * (η * y) = η * x := by field_simp
  rw [he] at hh
  apply (le_div_iff₀ (by positivity : 0 < 2 * d)).mpr
  nlinarith
theorem mrt_amplification_cost_of_separation {η Y u : ℝ}
    (hη : 0 ≤ η) (j : ℕ) (hY0 : 0 < Y) (hu0 : 0 < u)
    (hY : 1 ≤ Real.log Y) (hYu : Real.log Y ≤ Real.log u)
    (hsep : 32 * ((j : ℝ) + 2) ^ 2 * (Real.log (Real.log u) + 1) ≤
      η * Real.log Y)
    (hsize : 8 * ((j : ℝ) + 2) ^ 2 * Real.log Y ≤ η * Real.log u) :
    mrtAmplificationCost (mrtAmplificationOrder Y u) (Real.log Y)
        (mrtFrequencyExponent η j) ≤
      η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2) := by
  apply (mrt_amplification_cost_coarse hY0 hu0 hY hYu
    (show mrtFrequencyExponent η j ≤ 1 / 4 by
      have hh := (mrtFrequencyExponent_bounds hη j).2
      linarith)).trans
  exact mrt_mixed_scale_guard (by linarith : 0 ≤ Real.log u)
    (by linarith : 0 < Real.log Y) (by positivity) hsep hsize
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
theorem mrt_mixed_real_bin_threshold {η Y u τ : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 6) (j : ℕ) (hY : 1 < Y)
    (hu : 1 ≤ u) (hτ : 0 ≤ τ)
    (hcost : mrtAmplificationCost (mrtAmplificationOrder ⌈Y⌉₊ u)
        (Real.log (⌈Y⌉₊ : ℝ)) (mrtFrequencyExponent η j) ≤
      η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2)) :
    Real.exp (-2 * mrtFrequencyExponent η (j + 1) * Real.log u) *
        (τ + (2 : ℝ) ^ (mrtAmplificationOrder ⌈Y⌉₊ u + 1) * ⌈Y⌉₊) *
        ((mrtAmplificationOrder ⌈Y⌉₊ u).factorial : ℝ) ^ 2 /
        Real.exp (-mrtFrequencyExponent η j * Real.log Y) ^
          (2 * mrtAmplificationOrder ⌈Y⌉₊ u) ≤
      (τ + 1) * Real.exp (-η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2)) := by
  have hc := mrt_real_prime_bin_ceil hY
  have hlog : Real.log Y ≤ Real.log (⌈Y⌉₊ : ℝ) :=
    Real.log_le_log (by linarith) hc.2.1
  have ha := mrtFrequencyExponent_nonneg hη hη' j
  have hden : Real.exp (-mrtFrequencyExponent η j * Real.log (⌈Y⌉₊ : ℝ)) ≤
      Real.exp (-mrtFrequencyExponent η j * Real.log Y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlog (by linarith))
  have hp := pow_le_pow_left₀ (Real.exp_pos _).le hden
    (2 * mrtAmplificationOrder ⌈Y⌉₊ u)
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hp).trans
  exact mrt_mixed_threshold_amplification hη hη'
    (by exact_mod_cast hc.1) hu hτ j hcost
theorem mrt_mixed_real_bin_separation {η Y u τ : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 6) (j : ℕ) (hY : 1 < Y)
    (hlogY : 1 ≤ Real.log Y)
    (hYu : Real.log (⌈Y⌉₊ : ℝ) ≤ Real.log u) (hu0 : 0 < u) (hτ : 0 ≤ τ)
    (hsep : 32 * ((j : ℝ) + 2) ^ 2 * (Real.log (Real.log u) + 1) ≤
      η * Real.log Y)
    (hsize : 8 * ((j : ℝ) + 2) ^ 2 * (Real.log Y + Real.log 2) ≤
      η * Real.log u) :
    Real.exp (-2 * mrtFrequencyExponent η (j + 1) * Real.log u) *
        (τ + (2 : ℝ) ^ (mrtAmplificationOrder ⌈Y⌉₊ u + 1) * ⌈Y⌉₊) *
        ((mrtAmplificationOrder ⌈Y⌉₊ u).factorial : ℝ) ^ 2 /
        Real.exp (-mrtFrequencyExponent η j * Real.log Y) ^
          (2 * mrtAmplificationOrder ⌈Y⌉₊ u) ≤
      (τ + 1) * Real.exp (-η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2)) := by
  have hc := mrt_real_prime_bin_ceil hY
  have hlog : Real.log Y ≤ Real.log (⌈Y⌉₊ : ℝ) :=
    Real.log_le_log (by linarith) hc.2.1
  apply mrt_mixed_real_bin_threshold hη hη' j hY
    ((Real.log_nonneg_iff hu0).mp (by linarith)) hτ
  apply mrt_amplification_cost_of_separation hη j
    (by exact_mod_cast (show 0 < ⌈Y⌉₊ by omega)) hu0 (hlogY.trans hlog) hYu
  · exact hsep.trans (mul_le_mul_of_nonneg_left hlog hη)
  · exact (mul_le_mul_of_nonneg_left hc.2.2.2 (by positivity)).trans hsize
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
theorem mrt_log_log_band_upper (Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hQ : 1 ≤ Real.log Q) :
    Real.log (Real.log (mrtBandUpper Q j)) + 1 ≤
      8 * (j : ℝ) ^ 2 * (Real.log (Real.log Q) + 1) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  have hq0 : 0 < Real.log Q := by linarith
  have hl0 : 0 ≤ Real.log (Real.log Q) := Real.log_nonneg hQ
  have hlj : Real.log (j : ℝ) ≤ j :=
    (Real.log_le_sub_one_of_pos hj0).trans (by linarith)
  have hj2 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
  have hp := mul_le_mul_of_nonneg_left hlj
    (show 0 ≤ 4 * (j : ℝ) + 2 by positivity)
  have hq := mul_le_mul_of_nonneg_right hj2 hl0
  simp only [mrtBandUpper, Real.log_exp]
  rw [Real.log_mul (pow_ne_zero _ hj0.ne') (pow_ne_zero _ hq0.ne'),
    Real.log_pow, Real.log_pow]
  push_cast
  nlinarith
theorem mrt_log_band_lower_fourth (P Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hP : 0 ≤ Real.log P) (hQ : 1 ≤ Real.log Q) :
    (j : ℝ) ^ 4 * Real.log P ≤ Real.log (mrtBandLower P Q j) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hp : (j : ℝ) ^ 4 ≤ (j : ℝ) ^ (4 * j) :=
    pow_le_pow_right₀ hj1 (by omega)
  have hq : 1 ≤ Real.log Q ^ (j - 1) := one_le_pow₀ hQ
  simp only [mrtBandLower, Real.log_exp]
  apply mul_le_mul_of_nonneg_right _ hP
  exact hp.trans (le_mul_of_one_le_right (by positivity) hq)
theorem mrt_band_adjacent_log_product (P Q : ℝ) (j : ℕ)
    (hP : 0 ≤ Real.log P) (hQ : 0 ≤ Real.log Q) :
    ((j : ℝ) + 1) ^ 2 * Real.log (mrtBandUpper Q j) * Real.log P ≤
      Real.log (mrtBandLower P Q (j + 1)) := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hp : (j : ℝ) ^ (4 * j + 2) ≤ ((j : ℝ) + 1) ^ (4 * j + 2) :=
    pow_le_pow_left₀ hj0 (by linarith) _
  have he : ((j : ℝ) + 1) ^ 2 * (j : ℝ) ^ (4 * j + 2) ≤
      ((j : ℝ) + 1) ^ (4 * (j + 1)) := by
    calc
      _ ≤ ((j : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ (4 * j + 2) :=
        mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (pow_nonneg hQ j)) hP
  simpa only [mrtBandUpper, mrtBandLower, Real.log_exp,
    Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_assoc] using hh
theorem mrt_band_factorial_separation {η P Q : ℝ} (hη : 0 ≤ η)
    (j : ℕ) (hj : 1 ≤ j) (hP : 0 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 4096 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P) :
    32 * ((j : ℝ) + 1) ^ 2 *
        (Real.log (Real.log (mrtBandUpper Q (j + 1))) + 1) ≤
      η * Real.log (mrtBandLower P Q j) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hl : 0 ≤ Real.log (Real.log Q) + 1 := by
    linarith [Real.log_nonneg hQ]
  have hu := mrt_log_log_band_upper Q (j + 1) (by omega) hQ
  simp only [Nat.cast_add, Nat.cast_one] at hu
  have hp : ((j : ℝ) + 1) ^ 4 ≤ 16 * (j : ℝ) ^ 4 := by
    calc
      _ ≤ (2 * (j : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by ring
  calc
    _ ≤ 32 * ((j : ℝ) + 1) ^ 2 *
        (8 * ((j : ℝ) + 1) ^ 2 * (Real.log (Real.log Q) + 1)) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = 256 * ((j : ℝ) + 1) ^ 4 * (Real.log (Real.log Q) + 1) := by ring
    _ ≤ 4096 * (j : ℝ) ^ 4 * (Real.log (Real.log Q) + 1) := by
      nlinarith [mul_le_mul_of_nonneg_right hp hl]
    _ = (j : ℝ) ^ 4 * (4096 * (Real.log (Real.log Q) + 1)) := by ring
    _ ≤ (j : ℝ) ^ 4 * (η * Real.log P) :=
      mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ = η * ((j : ℝ) ^ 4 * Real.log P) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mrt_log_band_lower_fourth P Q j hj hP hQ) hη
theorem mrt_band_support_separation {η P Q : ℝ} (hη : 0 ≤ η)
    (j : ℕ) (hj : 1 ≤ j) (hP : 0 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 16 ≤ η * Real.log P) :
    8 * ((j : ℝ) + 1) ^ 2 * (Real.log (mrtBandUpper Q j) + Real.log 2) ≤
      η * Real.log (mrtBandLower P Q (j + 1)) := by
  have hy : 1 ≤ Real.log (mrtBandUpper Q j) := by
    have hh := mrt_band_index_le_log_upper Q j hj hQ
    exact (show (1 : ℝ) ≤ j by exact_mod_cast hj).trans hh
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hp := mul_le_mul_of_nonneg_left hbudget
    (show 0 ≤ ((j : ℝ) + 1) ^ 2 * Real.log (mrtBandUpper Q j) by positivity)
  calc
    _ ≤ 16 * ((j : ℝ) + 1) ^ 2 * Real.log (mrtBandUpper Q j) := by
      nlinarith [mul_le_mul_of_nonneg_left (show Real.log 2 ≤
        Real.log (mrtBandUpper Q j) by linarith)
        (show 0 ≤ 8 * ((j : ℝ) + 1) ^ 2 by positivity)]
    _ ≤ η * (((j : ℝ) + 1) ^ 2 * Real.log (mrtBandUpper Q j) * Real.log P) := by
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mrt_band_adjacent_log_product P Q j hP (by linarith)) hη
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
theorem mrt_actual_band_mixed_bound {η P Q Y u τ : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 6) (j : ℕ)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P)
    (hYlo : Real.exp (-1) * mrtBandLower P Q (j + 1) ≤ Y)
    (hYhi : Y ≤ mrtBandUpper Q (j + 1))
    (hulo : Real.exp (-1) * mrtBandLower P Q (j + 2) ≤ u)
    (huhi : u ≤ mrtBandUpper Q (j + 2)) (hτ : 0 ≤ τ) :
    Real.exp (-2 * mrtFrequencyExponent η (j + 1) * Real.log u) *
        (τ + (2 : ℝ) ^ (mrtAmplificationOrder ⌈Y⌉₊ u + 1) * ⌈Y⌉₊) *
        ((mrtAmplificationOrder ⌈Y⌉₊ u).factorial : ℝ) ^ 2 /
        Real.exp (-mrtFrequencyExponent η j * Real.log Y) ^
          (2 * mrtAmplificationOrder ⌈Y⌉₊ u) ≤
      (τ + 1) * Real.exp (-η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2)) := by
  have hP0 : 0 ≤ Real.log P := by linarith
  have hbase (k : ℕ) (hk : 1 ≤ k) :
      2 ≤ Real.log (mrtBandLower P Q k) := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hh := mrt_log_band_lower_fourth P Q k hk hP0 hQ
    have hp : 1 ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
    have hp2 : (2 : ℝ) ≤ (k : ℝ) ^ 4 * Real.log P := by
      have hmul := mul_le_mul hp hP (by norm_num : (0 : ℝ) ≤ 2) (by positivity)
      norm_num at hmul
      exact hmul
    exact hp2.trans hh
  have hY0 : 0 < Y := (mul_pos (Real.exp_pos _) (Real.exp_pos _)).trans_le hYlo
  have hu0 : 0 < u := (mul_pos (Real.exp_pos _) (Real.exp_pos _)).trans_le hulo
  have hlogYlo : Real.log (mrtBandLower P Q (j + 1)) - 1 ≤ Real.log Y := by
    have hh := Real.log_le_log (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hYlo
    rw [Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _), Real.log_exp] at hh
    change -1 + Real.log (mrtBandLower P Q (j + 1)) ≤ Real.log Y at hh
    linarith
  have hlogulo : Real.log (mrtBandLower P Q (j + 2)) - 1 ≤ Real.log u := by
    have hh := Real.log_le_log (mul_pos (Real.exp_pos _) (Real.exp_pos _)) hulo
    rw [Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _), Real.log_exp] at hh
    change -1 + Real.log (mrtBandLower P Q (j + 2)) ≤ Real.log u at hh
    linarith
  have hybase := hbase (j + 1) (by omega)
  have hubase := hbase (j + 2) (by omega)
  have hlogY : 1 ≤ Real.log Y := by linarith
  have hlogu : 1 ≤ Real.log u := by linarith
  have hYhalf : Real.log (mrtBandLower P Q (j + 1)) / 2 ≤ Real.log Y := by linarith
  have huhalf : Real.log (mrtBandLower P Q (j + 2)) / 2 ≤ Real.log u := by linarith
  have hY1 : 1 < Y := (Real.log_pos_iff hY0.le).mp (by linarith)
  have hlogYhi : Real.log Y ≤ Real.log (mrtBandUpper Q (j + 1)) :=
    Real.log_le_log hY0 hYhi
  have hloguhi : Real.log u ≤ Real.log (mrtBandUpper Q (j + 2)) :=
    Real.log_le_log hu0 huhi
  have hhalfBudget : 4096 * (Real.log (Real.log Q) + 1) ≤ (η / 2) * Real.log P := by
    linarith
  have hsep0 := mrt_band_factorial_separation (show 0 ≤ η / 2 by positivity)
    (j + 1) (by omega) hP0 hQ hhalfBudget
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_assoc, show 1 + 1 = 2 by decide] at hsep0
  have hsep : 32 * ((j : ℝ) + 2) ^ 2 * (Real.log (Real.log u) + 1) ≤
      η * Real.log Y := by
    calc
      _ ≤ 32 * ((j : ℝ) + 2) ^ 2 *
          (Real.log (Real.log (mrtBandUpper Q (j + 2))) + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add (Real.log_le_log (by linarith) hloguhi) le_rfl
      _ ≤ (η / 2) * Real.log (mrtBandLower P Q (j + 1)) := by
        convert hsep0 using 1
        ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hYhalf hη]
  have h16 : 16 ≤ (η / 2) * Real.log P := by
    have hl := Real.log_nonneg hQ
    linarith
  have hsize0 := mrt_band_support_separation (show 0 ≤ η / 2 by positivity)
    (j + 1) (by omega) hP0 hQ h16
  simp only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 by decide,
    Nat.cast_add, Nat.cast_one] at hsize0
  have hsize : 8 * ((j : ℝ) + 2) ^ 2 * (Real.log Y + Real.log 2) ≤
      η * Real.log u := by
    calc
      _ ≤ 8 * ((j : ℝ) + 2) ^ 2 *
          (Real.log (mrtBandUpper Q (j + 1)) + Real.log 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hlogYhi le_rfl) (by positivity)
      _ ≤ (η / 2) * Real.log (mrtBandLower P Q (j + 2)) := by
        convert hsize0 using 1
        ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left huhalf hη]
  have hc := mrt_real_prime_bin_ceil hY1
  have hYu : Real.log (⌈Y⌉₊ : ℝ) ≤ Real.log u := by
    have hmult : 1 ≤ 8 * ((j : ℝ) + 2) ^ 2 := by
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith [sq_nonneg (j : ℝ)]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hh := le_mul_of_one_le_left
      (show 0 ≤ Real.log Y + Real.log 2 by linarith) hmult
    have he : η * Real.log u ≤ Real.log u :=
      mul_le_of_le_one_left (by linarith) (by linarith)
    exact hc.2.2.2.trans (hh.trans (hsize.trans he))
  exact mrt_mixed_real_bin_separation hη hη' j hY1 hlogY hYu hu0 hτ hsep hsize
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
theorem mrt_exp_geometric_sum {β H : ℝ} (hβ : 0 < β) (hH : 0 < H) (m n : ℕ) :
    (∑ k ∈ Icc m n, Real.exp (-β * (k : ℝ) / H)) ≤
      Real.exp (-β * (m : ℝ) / H) / (1 - Real.exp (-β / H)) := by
  let q := Real.exp (-β / H)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    apply Real.exp_lt_one_iff.mpr
    exact div_neg_of_neg_of_pos (by linarith : -β < 0) hH
  have he (k : ℕ) : Real.exp (-β * (k : ℝ) / H) = q ^ k := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have hs : Icc m n = Ico m (n + 1) := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  simp_rw [he]
  rw [hs]
  exact geom_sum_Ico_le_of_lt_one hq0 hq1
theorem mrt_geometric_denominator_bound {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    1 / (1 - Real.exp (-x)) ≤ 2 / x := by
  have hex : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hinv : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hex
  have hgap : x / 2 ≤ 1 - Real.exp (-x) := by
    calc
      _ ≤ x / (1 + x) := div_le_div_of_nonneg_left hx.le (by positivity) (by linarith)
      _ = 1 - 1 / (1 + x) := by
        field_simp [show (1 : ℝ) + x ≠ 0 by positivity]
        ring
      _ ≤ _ := sub_le_sub_left hinv 1
  calc
    _ ≤ 1 / (x / 2) := one_div_le_one_div_of_le (by positivity) hgap
    _ = _ := by ring
theorem mrt_first_band_exponential_sum {β H P : ℝ}
    (hβ : 0 < β) (hH : 0 < H) (hβH : β ≤ H) (hP : 1 ≤ P) (n : ℕ) :
    (∑ k ∈ Icc ⌊H * Real.log P⌋₊ n, Real.exp (-β * (k : ℝ) / H)) ≤
      (2 * Real.exp 1 * H / β) * P ^ (-β) := by
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  let m : ℕ := ⌊H * Real.log P⌋₊
  have hfloor : H * Real.log P < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hbase : -β * (m : ℝ) / H ≤ -β * Real.log P + β / H := by
    apply (div_le_iff₀ hH).mpr
    have hh := mul_le_mul_of_nonneg_left hfloor.le hβ.le
    field_simp [hH.ne']
    nlinarith
  have hpower : Real.exp (-β * (m : ℝ) / H) ≤ Real.exp 1 * P ^ (-β) := by
    calc
      _ ≤ Real.exp (-β * Real.log P + β / H) := Real.exp_le_exp.mpr hbase
      _ = Real.exp (β / H) * P ^ (-β) := by
        rw [Real.exp_add, Real.rpow_def_of_pos hP0]
        rw [show -β * Real.log P = Real.log P * (-β) by ring, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr ((div_le_one hH).mpr hβH)) (Real.rpow_nonneg hP0.le _)
  have hgap : 0 < 1 - Real.exp (-β / H) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith : -β < 0) hH))
  have hden : 1 / (1 - Real.exp (-β / H)) ≤ 2 / (β / H) := by
    simpa only [neg_div] using mrt_geometric_denominator_bound (div_pos hβ hH)
      ((div_le_one hH).mpr hβH)
  calc
    _ ≤ Real.exp (-β * (m : ℝ) / H) / (1 - Real.exp (-β / H)) :=
      mrt_exp_geometric_sum hβ hH m n
    _ ≤ (Real.exp 1 * P ^ (-β)) * (2 / (β / H)) := by
      rw [div_eq_mul_inv, ← one_div]
      exact mul_le_mul hpower hden (le_of_lt (one_div_pos.mpr hgap)) (by positivity)
    _ = _ := by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def mrtPrimeLogBin (H : ℝ) (p : ℕ) : ℕ :=
  ⌊H * Real.log (p : ℝ)⌋₊
noncomputable def mrtPrimeLogLower (H : ℝ) (k : ℕ) : ℝ :=
  Real.exp ((k : ℝ) / H)
theorem mrt_prime_log_lower_one {H : ℝ} (hH : 0 < H) (k : ℕ) :
    1 ≤ mrtPrimeLogLower H k :=
  Real.one_le_exp (div_nonneg (Nat.cast_nonneg k) hH.le)
theorem mrt_prime_log_bin_bounds {H : ℝ} (hH : 0 < H) {p : ℕ} (hp : 1 ≤ p) :
    mrtPrimeLogLower H (mrtPrimeLogBin H p) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (1 / H) * mrtPrimeLogLower H (mrtPrimeLogBin H p) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le hp1
  have hlo : (mrtPrimeLogBin H p : ℝ) ≤ H * Real.log p :=
    Nat.floor_le (mul_nonneg hH.le (Real.log_nonneg hp1))
  have hhi : H * Real.log p < (mrtPrimeLogBin H p : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · calc
      _ ≤ Real.exp (Real.log p) := Real.exp_le_exp.mpr
        ((div_le_iff₀ hH).mpr (by nlinarith))
      _ = _ := Real.exp_log hp0
  · calc
      (p : ℝ) = Real.exp (Real.log p) := (Real.exp_log hp0).symm
      _ ≤ Real.exp (1 / H + (mrtPrimeLogBin H p : ℝ) / H) := by
        apply Real.exp_le_exp.mpr
        rw [← add_div]
        apply (le_div_iff₀ hH).mpr
        nlinarith
      _ = _ := by rw [Real.exp_add]; rfl
theorem mrt_prime_log_bin_range {H P Q : ℝ} (hH : 0 ≤ H)
    (hP : 0 < P) {p : ℕ} (hp : P ≤ p) (hq : (p : ℝ) ≤ Q) :
    mrtPrimeLogBin H p ∈ Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊ := by
  have hp0 : (0 : ℝ) < p := hP.trans_le hp
  apply mem_Icc.mpr
  constructor
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log hP hp) hH)
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log hp0 hq) hH)
theorem mrt_prime_log_width {H : ℝ} (hH : 2 ≤ H) :
    1 ≤ Real.exp (1 / H) ∧ Real.exp (1 / H) ≤ 2 ∧
      Real.exp (1 / H) - 1 ≤ 2 / H := by
  have hH0 : 0 < H := by linarith
  have hi0 : (0 : ℝ) ≤ 1 / H := by positivity
  have hi : (1 : ℝ) / H ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hH
  have he := Real.exp_bound' hi0 (show (1 : ℝ) / H ≤ 1 by linarith) (n := 1) (by norm_num)
  norm_num at he
  have he' : Real.exp (1 / H) ≤ 1 + (1 / H) * 2 := by simpa only [one_div] using he
  refine ⟨Real.one_le_exp hi0, ?_, ?_⟩
  · nlinarith [he']
  · simpa only [div_eq_mul_inv, one_mul] using
      (show Real.exp (1 / H) - 1 ≤ 2 * (1 / H) by linarith [he'])
theorem mrt_prime_log_lower_le_upper {H Q : ℝ} (hH : 0 < H) (hQ : 1 ≤ Q)
    {k : ℕ} (hk : k ≤ ⌊H * Real.log Q⌋₊) : mrtPrimeLogLower H k ≤ Q := by
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hf : (⌊H * Real.log Q⌋₊ : ℝ) ≤ H * Real.log Q :=
    Nat.floor_le (mul_nonneg hH.le (Real.log_nonneg hQ))
  have hkR : (k : ℝ) ≤ ⌊H * Real.log Q⌋₊ := by exact_mod_cast hk
  calc
    _ ≤ Real.exp (Real.log Q) := Real.exp_le_exp.mpr
      ((div_le_iff₀ hH).mpr (by nlinarith))
    _ = _ := Real.exp_log hQ0
theorem mrt_log_bin_weighted_sum {β H P Q N T : ℝ}
    (hβ : 0 < β) (hH : 0 < H) (hβH : β ≤ H)
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hN : 0 < N) (hT : 0 ≤ T) :
    (∑ k ∈ Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊,
      Real.exp (-β * (k : ℝ) / H) * (T * mrtPrimeLogLower H k / N + 1)) ≤
      ((2 * Real.exp 1 * H / β) * P ^ (-β)) * (T * Q / N + 1) := by
  calc
    _ ≤ ∑ k ∈ Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊,
        Real.exp (-β * (k : ℝ) / H) * (T * Q / N + 1) := by
      apply sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply add_le_add _ le_rfl
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mrt_prime_log_lower_le_upper hH hQ (mem_Icc.mp hk).2) hT)
        hN.le
    _ = (∑ k ∈ Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊,
        Real.exp (-β * (k : ℝ) / H)) * (T * Q / N + 1) := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mrt_first_band_exponential_sum hβ hH hβH hP _) (by positivity)
theorem mrt_log_bin_card {H Q P : ℝ} (hH : 0 ≤ H) (hQ : 1 ≤ Q) :
    ((Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊).card : ℝ) ≤ H * Real.log Q + 1 := by
  have hc : (Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊).card ≤ ⌊H * Real.log Q⌋₊ + 1 := by
    rw [Nat.card_Icc]
    omega
  have hf : (⌊H * Real.log Q⌋₊ : ℝ) ≤ H * Real.log Q :=
    Nat.floor_le (mul_nonneg hH (Real.log_nonneg hQ))
  have hcR : ((Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊).card : ℝ) ≤
      (⌊H * Real.log Q⌋₊ : ℝ) + 1 := by exact_mod_cast hc
  linarith
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
theorem mrt_log_bin_lower_endpoint {H P : ℝ} (hH : 1 ≤ H) (hP : 0 < P)
    {k : ℕ} (hk : ⌊H * Real.log P⌋₊ ≤ k) :
    Real.exp (-1) * P ≤ mrtPrimeLogLower H k := by
  have hH0 : 0 < H := by linarith
  have hkR : (⌊H * Real.log P⌋₊ : ℝ) ≤ k := by exact_mod_cast hk
  have hf : H * Real.log P < (k : ℝ) + 1 :=
    (Nat.lt_floor_add_one (H * Real.log P)).trans_le (by linarith)
  have hi : (1 : ℝ) / H ≤ 1 := (div_le_one hH0).mpr hH
  have hl : Real.log P - 1 ≤ (k : ℝ) / H := by
    have hh : Real.log P < ((k : ℝ) + 1) / H :=
      (lt_div_iff₀ hH0).mpr (by nlinarith)
    rw [add_div] at hh
    linarith
  calc
    _ = Real.exp (Real.log P - 1) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hP]
      ring
    _ ≤ _ := Real.exp_le_exp.mpr hl
theorem mrt_log_bin_endpoints {H P Q : ℝ} (hH : 1 ≤ H) (hP : 0 < P) (hQ : 1 ≤ Q)
    {k : ℕ} (hk : k ∈ Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊) :
    Real.exp (-1) * P ≤ mrtPrimeLogLower H k ∧ mrtPrimeLogLower H k ≤ Q :=
  ⟨mrt_log_bin_lower_endpoint hH hP (mem_Icc.mp hk).1,
    mrt_prime_log_lower_le_upper (by linarith) hQ (mem_Icc.mp hk).2⟩
theorem mrt_log_bin_prime_support {H : ℝ} (hH : 2 ≤ H) {p : ℕ} (hp : 1 ≤ p) :
    mrtPrimeLogLower H (mrtPrimeLogBin H p) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ 2 * mrtPrimeLogLower H (mrtPrimeLogBin H p) := by
  have hb := mrt_prime_log_bin_bounds (by linarith : 0 < H) hp
  refine ⟨hb.1, hb.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mrt_prime_log_width hH).2.1
    (Real.exp_pos _).le
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def mrtMixedBinCost (η : ℝ) (j : ℕ) (τ Y u : ℝ) : ℝ :=
  Real.exp (-mrtFrequencyExponent η (j + 1) * Real.log u) ^ 2 *
    ((16 * Real.exp 10 *
      (τ + (2 : ℝ) ^ (mrtAmplificationOrder ⌈Y⌉₊ u + 1) * ⌈Y⌉₊) *
        ((mrtAmplificationOrder ⌈Y⌉₊ u).factorial : ℝ) ^ 2) /
      Real.exp (-mrtFrequencyExponent η j * Real.log Y) ^
        (2 * mrtAmplificationOrder ⌈Y⌉₊ u))
theorem mrt_mixed_bin_cost_bound {η P Q Y u τ : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 6) (j : ℕ)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P)
    (hYlo : Real.exp (-1) * mrtBandLower P Q (j + 1) ≤ Y)
    (hYhi : Y ≤ mrtBandUpper Q (j + 1))
    (hulo : Real.exp (-1) * mrtBandLower P Q (j + 2) ≤ u)
    (huhi : u ≤ mrtBandUpper Q (j + 2)) (hτ : 0 ≤ τ) :
    mrtMixedBinCost η j τ Y u ≤ 16 * Real.exp 10 * (τ + 1) *
      Real.exp (-η * Real.log u / (2 * ((j : ℝ) + 2) ^ 2)) := by
  have he : Real.exp (-mrtFrequencyExponent η (j + 1) * Real.log u) ^ 2 =
      Real.exp (-2 * mrtFrequencyExponent η (j + 1) * Real.log u) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    norm_num
    ring
  have hb := mul_le_mul_of_nonneg_left
    (mrt_actual_band_mixed_bound hη hη' j hP hQ hbudget hYlo hYhi hulo huhi hτ)
    (show 0 ≤ 16 * Real.exp 10 by positivity)
  unfold mrtMixedBinCost
  rw [he]
  convert hb using 1 <;> ring
theorem mrt_mixed_bin_cost_sum {β κ : Type*} (B : Finset β) (K : Finset κ)
    (Y : β → ℝ) (u : κ → ℝ) {η P Q τ : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 6) (j : ℕ)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P)
    (hY : ∀ b ∈ B, Real.exp (-1) * mrtBandLower P Q (j + 1) ≤ Y b ∧
      Y b ≤ mrtBandUpper Q (j + 1))
    (hu : ∀ k ∈ K, Real.exp (-1) * mrtBandLower P Q (j + 2) ≤ u k ∧
      u k ≤ mrtBandUpper Q (j + 2)) (hτ : 0 ≤ τ) :
    2 * ∑ b ∈ B, (K.card : ℝ) * ∑ k ∈ K, mrtMixedBinCost η j τ (Y b) (u k) ≤
      32 * Real.exp 10 * (τ + 1) * B.card * K.card *
        ∑ k ∈ K, Real.exp (-η * Real.log (u k) / (2 * ((j : ℝ) + 2) ^ 2)) := by
  have hb (b : β) (hmem : b ∈ B) :
      (K.card : ℝ) * ∑ k ∈ K, mrtMixedBinCost η j τ (Y b) (u k) ≤
      (K.card : ℝ) * (16 * Real.exp 10 * (τ + 1) *
        ∑ k ∈ K, Real.exp (-η * Real.log (u k) / (2 * ((j : ℝ) + 2) ^ 2))) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    exact mrt_mixed_bin_cost_bound hη hη' j hP hQ hbudget
      (hY b hmem).1 (hY b hmem).2 (hu k hk).1 (hu k hk).2 hτ
  calc
    _ ≤ 2 * ∑ b ∈ B, (K.card : ℝ) * (16 * Real.exp 10 * (τ + 1) *
        ∑ k ∈ K, Real.exp (-η * Real.log (u k) / (2 * ((j : ℝ) + 2) ^ 2))) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hb) (by norm_num)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def mrtLogBins (H P Q : ℝ) : Finset ℕ :=
  Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊
theorem mrt_actual_bin_moment_sum {η P Q τ H₀ H₁ : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1 / 6) (j : ℕ)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P)
    (hH₀ : 2 ≤ H₀) (hH₁ : 2 ≤ H₁) (hτ : 0 ≤ τ) :
    2 * ∑ b ∈ mrtLogBins H₀ (mrtBandLower P Q (j + 1)) (mrtBandUpper Q (j + 1)),
      ((mrtLogBins H₁ (mrtBandLower P Q (j + 2)) (mrtBandUpper Q (j + 2))).card : ℝ) *
        ∑ k ∈ mrtLogBins H₁ (mrtBandLower P Q (j + 2)) (mrtBandUpper Q (j + 2)),
          mrtMixedBinCost η j τ (mrtPrimeLogLower H₀ b) (mrtPrimeLogLower H₁ k) ≤
      64 * Real.exp 11 * (τ + 1) *
        (H₀ * Real.log (mrtBandUpper Q (j + 1)) + 1) *
        (H₁ * Real.log (mrtBandUpper Q (j + 2)) + 1) *
        (H₁ / (η / (2 * ((j : ℝ) + 2) ^ 2))) *
        (mrtBandLower P Q (j + 2)) ^ (-(η / (2 * ((j : ℝ) + 2) ^ 2))) := by
  let B := mrtLogBins H₀ (mrtBandLower P Q (j + 1)) (mrtBandUpper Q (j + 1))
  let K := mrtLogBins H₁ (mrtBandLower P Q (j + 2)) (mrtBandUpper Q (j + 2))
  let β : ℝ := η / (2 * ((j : ℝ) + 2) ^ 2)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβH : β ≤ H₁ := by
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hd : 1 ≤ 2 * ((j : ℝ) + 2) ^ 2 := by nlinarith [sq_nonneg (j : ℝ)]
    have hh := div_le_self hη.le hd
    dsimp [β]
    linarith
  have hUpper (k : ℕ) : 1 ≤ mrtBandUpper Q (k + 1) := by
    apply Real.one_le_exp
    have hk : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _
    exact mul_nonneg (pow_nonneg hk _) (pow_nonneg (by linarith : 0 ≤ Real.log Q) _)
  have hLower (k : ℕ) : 1 ≤ mrtBandLower P Q (k + 1) := by
    apply Real.one_le_exp
    positivity
  have hU₂ : 1 ≤ mrtBandUpper Q (j + 2) := by
    simpa only [Nat.add_assoc] using hUpper (j + 1)
  have hL₂ : 1 ≤ mrtBandLower P Q (j + 2) := by
    simpa only [Nat.add_assoc] using hLower (j + 1)
  have hcB := mrt_log_bin_card (P := mrtBandLower P Q (j + 1))
    (by linarith : 0 ≤ H₀) (hUpper j)
  have hcK := mrt_log_bin_card (P := mrtBandLower P Q (j + 2))
    (by linarith : 0 ≤ H₁) hU₂
  have hh := mrt_mixed_bin_cost_sum B K (mrtPrimeLogLower H₀) (mrtPrimeLogLower H₁)
    hη.le hη' j hP hQ hbudget
    (fun b hb => mrt_log_bin_endpoints (by linarith) (Real.exp_pos _) (hUpper j) hb)
    (fun k hk => mrt_log_bin_endpoints (by linarith) (Real.exp_pos _) hU₂ hk) hτ
  have hs := mrt_first_band_exponential_sum hβ (by linarith : 0 < H₁)
    hβH hL₂ ⌊H₁ * Real.log (mrtBandUpper Q (j + 2))⌋₊
  have he (k : ℕ) :
      -η * Real.log (mrtPrimeLogLower H₁ k) / (2 * ((j : ℝ) + 2) ^ 2) =
        -β * (k : ℝ) / H₁ := by
    simp only [mrtPrimeLogLower, Real.log_exp]
    dsimp [β]
    ring
  simp_rw [he] at hh
  apply hh.trans
  have hnB : 0 ≤ H₀ * Real.log (mrtBandUpper Q (j + 1)) + 1 :=
    (Nat.cast_nonneg B.card).trans hcB
  have hnK : 0 ≤ H₁ * Real.log (mrtBandUpper Q (j + 2)) + 1 :=
    (Nat.cast_nonneg K.card).trans hcK
  calc
    _ ≤ 32 * Real.exp 10 * (τ + 1) *
        (H₀ * Real.log (mrtBandUpper Q (j + 1)) + 1) *
        (H₁ * Real.log (mrtBandUpper Q (j + 2)) + 1) *
        ((2 * Real.exp 1 * H₁ / β) * (mrtBandLower P Q (j + 2)) ^ (-β)) := by
      apply mul_le_mul
      · apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hcB (by positivity)
        · exact hcK
        · exact Nat.cast_nonneg K.card
        · positivity
      · exact hs
      · exact sum_nonneg (fun _ _ => (Real.exp_pos _).le)
      · positivity
    _ = _ := by
      rw [show Real.exp 11 = Real.exp 10 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
      dsimp [β]
      ring
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
noncomputable def mrtBaseResolution (P Q η : ℝ) : ℝ :=
  Real.exp ((1 / 6 - η) * Real.log P - (1 / 3) * Real.log (Real.log Q))
noncomputable def mrtResolution (P Q η : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) ^ 2 * mrtBaseResolution P Q η
theorem mrtBaseResolution_pos (P Q η : ℝ) : 0 < mrtBaseResolution P Q η :=
  Real.exp_pos _
theorem mrtResolution_one (P Q η : ℝ) : mrtResolution P Q η 1 = mrtBaseResolution P Q η := by
  simp [mrtResolution]
theorem mrtResolution_pos (P Q η : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    0 < mrtResolution P Q η j := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  exact mul_pos (sq_pos_of_pos hj0) (mrtBaseResolution_pos P Q η)
theorem mrt_base_resolution_le {P Q η : ℝ} (hP : 1 ≤ P)
    (hQ : 1 ≤ Real.log Q) (hη : 0 ≤ η) : mrtBaseResolution P Q η ≤ P := by
  have hp0 : 0 < P := by linarith
  have hlp := Real.log_nonneg hP
  have hlq := Real.log_nonneg hQ
  have he : (1 / 6 - η) * Real.log P - (1 / 3) * Real.log (Real.log Q) ≤
      Real.log P := by nlinarith [mul_nonneg hη hlp]
  exact (Real.exp_le_exp.mpr he).trans_eq (Real.exp_log hp0)
theorem mrt_resolution_le {P Q η : ℝ} (hP : 1 ≤ P)
    (hQ : 1 ≤ Real.log Q) (hη : 0 ≤ η) (j : ℕ) :
    mrtResolution P Q η j ≤ (j : ℝ) ^ 2 * P :=
  mul_le_mul_of_nonneg_left (mrt_base_resolution_le hP hQ hη) (sq_nonneg _)
theorem mrt_base_resolution_balance (P Q η : ℝ) (hQ : 1 < Q) :
    mrtBaseResolution P Q η ^ 3 * Real.log Q *
        Real.exp (-2 * mrtFrequencyExponent η 0 * Real.log P) = 1 := by
  have hq : 0 < Real.log Q := Real.log_pos hQ
  unfold mrtBaseResolution
  rw [← Real.exp_natCast_mul]
  have he : (3 : ℝ) * ((1 / 6 - η) * Real.log P -
      (1 / 3) * Real.log (Real.log Q)) + Real.log (Real.log Q) +
      (-2 * mrtFrequencyExponent η 0 * Real.log P) = 0 := by
    rw [mrtFrequencyExponent_zero]
    ring
  calc
    _ = Real.exp (3 * ((1 / 6 - η) * Real.log P -
          (1 / 3) * Real.log (Real.log Q))) * Real.exp (Real.log (Real.log Q)) *
        Real.exp (-2 * mrtFrequencyExponent η 0 * Real.log P) := by
      rw [Real.exp_log hq]
      norm_num
    _ = Real.exp (3 * ((1 / 6 - η) * Real.log P -
          (1 / 3) * Real.log (Real.log Q)) + Real.log (Real.log Q) +
          (-2 * mrtFrequencyExponent η 0 * Real.log P)) := by
      rw [Real.exp_add, Real.exp_add]
    _ = 1 := by rw [he, Real.exp_zero]
theorem mrt_base_resolution_first_cost (P Q η : ℝ) (hQ : 1 < Q) :
    mrtBaseResolution P Q η ^ 2 * Real.log Q *
        Real.exp (-2 * mrtFrequencyExponent η 0 * Real.log P) =
      (mrtBaseResolution P Q η)⁻¹ := by
  have hh := mrt_base_resolution_balance P Q η hQ
  have hH := mrtBaseResolution_pos P Q η
  rw [← one_div]
  apply (eq_div_iff hH.ne').mpr
  convert hh using 1
  ring
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
theorem mrt_first_bin_moment_sum {η P Q N T : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 12) (hP : 1 ≤ P) (hQ0 : 0 < Q) (hQ : 1 ≤ Real.log Q)
    (hH : 2 ≤ mrtBaseResolution P Q η) (hN : 0 < N) (hT : 0 ≤ T) :
    64 * Real.exp 1 * ((mrtLogBins (mrtBaseResolution P Q η) P Q).card : ℝ) *
        ∑ k ∈ mrtLogBins (mrtBaseResolution P Q η) P Q,
          (Real.exp (-mrtFrequencyExponent η 0 *
              Real.log (mrtPrimeLogLower (mrtBaseResolution P Q η) k))) ^ 2 *
            (T * mrtPrimeLogLower (mrtBaseResolution P Q η) k / N + 1) ≤
      1024 * Real.exp 2 * (T * Q / N + 1) * (mrtBaseResolution P Q η)⁻¹ := by
  let H := mrtBaseResolution P Q η
  let β := 2 * mrtFrequencyExponent η 0
  have hβ : 1 / 4 ≤ β := by
    dsimp [β]
    rw [mrtFrequencyExponent_zero]
    linarith
  have hβ' : β ≤ 1 / 2 := by
    dsimp [β]
    rw [mrtFrequencyExponent_zero]
    linarith
  have hH0 : 0 < H := mrtBaseResolution_pos P Q η
  have hQ1 : 1 < Q := by
    have hh : 1 < Real.exp (Real.log Q) := Real.one_lt_exp_iff.mpr (by linarith)
    simpa only [Real.exp_log hQ0] using hh
  have he (k : ℕ) :
      (Real.exp (-mrtFrequencyExponent η 0 * Real.log (mrtPrimeLogLower H k))) ^ 2 =
        Real.exp (-β * (k : ℝ) / H) := by
    rw [← Real.exp_natCast_mul]
    simp only [mrtPrimeLogLower, Real.log_exp]
    dsimp [β]
    congr 1
    ring
  dsimp only [H] at he
  simp_rw [he]
  have hs := mrt_log_bin_weighted_sum (by linarith : 0 < β) hH0
    (by dsimp [H]; linarith : β ≤ H) hP hQ1.le hN hT
  have hc := mrt_log_bin_card (P := P) hH0.le hQ1.le
  have hc' : ((mrtLogBins H P Q).card : ℝ) ≤ 2 * H * Real.log Q := by
    have hh : 1 ≤ H * Real.log Q := by dsimp [H]; nlinarith
    change ((Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊).card : ℝ) ≤ _
    linarith
  have hi : 1 / β ≤ 4 := (div_le_iff₀ (by linarith : 0 < β)).mpr (by linarith)
  have hbalance : H ^ 2 * Real.log Q * P ^ (-β) = H⁻¹ := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < P)]
    dsimp [β, H]
    rw [show Real.log P * -(2 * mrtFrequencyExponent η 0) =
      -2 * mrtFrequencyExponent η 0 * Real.log P by ring]
    exact mrt_base_resolution_first_cost P Q η hQ1
  calc
    _ ≤ 64 * Real.exp 1 * (2 * H * Real.log Q) *
        (((2 * Real.exp 1 * H / β) * P ^ (-β)) * (T * Q / N + 1)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hc' (by positivity)
      · exact hs
      · exact sum_nonneg (fun _ _ => mul_nonneg (Real.exp_pos _).le
          (by unfold mrtPrimeLogLower; positivity))
      · positivity
    _ = 256 * Real.exp 2 * (T * Q / N + 1) *
        (H ^ 2 * Real.log Q * P ^ (-β)) * (1 / β) := by
      rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
      ring
    _ ≤ 256 * Real.exp 2 * (T * Q / N + 1) * H⁻¹ * 4 := by
      rw [hbalance]
      exact mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by dsimp [H]; ring
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
theorem mrt_log_later_band_lower (P Q : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hP : 0 ≤ Real.log P) (hQ : 1 ≤ Real.log Q) :
    (k : ℝ) ^ 8 * Real.log Q * Real.log P ≤
      Real.log (mrtBandLower P Q k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hpow : (k : ℝ) ^ 8 ≤ (k : ℝ) ^ (4 * k) :=
    pow_le_pow_right₀ hk1 (by omega)
  have hq : Real.log Q ≤ Real.log Q ^ (k - 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hQ (show 1 ≤ k - 1 by omega)
  simp only [mrtBandLower, Real.log_exp]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hpow hq (by linarith) (by positivity)) hP
theorem mrt_later_band_exponential_budget {η P Q : ℝ} (hη : 0 ≤ η)
    (k : ℕ) (hk : 2 ≤ k) (hP : 0 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 8192 ≤ η * Real.log Q) :
    2048 * (k : ℝ) ^ 6 * Real.log P ≤
      η * Real.log (mrtBandLower P Q k) / (4 * (k : ℝ) ^ 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h1 := mul_le_mul_of_nonneg_left (mrt_log_later_band_lower P Q k hk hP hQ) hη
  have h2 := mul_le_mul_of_nonneg_left hbudget
    (show 0 ≤ (k : ℝ) ^ 8 * Real.log P by positivity)
  apply (le_div_iff₀ (by positivity : 0 < 4 * (k : ℝ) ^ 2)).mpr
  have he : (2048 * (k : ℝ) ^ 6 * Real.log P) * (4 * (k : ℝ) ^ 2) =
      8192 * (k : ℝ) ^ 8 * Real.log P := by ring
  rw [he]
  nlinarith
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
theorem mrt_log_band_upper_mono {Q : ℝ} (hQ : 1 ≤ Real.log Q)
    {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    Real.log (mrtBandUpper Q i) ≤ Real.log (mrtBandUpper Q k) := by
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (hi.trans hik)
  have hik' : (i : ℝ) ≤ k := by exact_mod_cast hik
  simp only [mrtBandUpper, Real.log_exp]
  apply mul_le_mul
  · exact (pow_le_pow_left₀ hi0 hik' _).trans
      (pow_le_pow_right₀ hk1 (by omega))
  · exact pow_le_pow_right₀ hQ hik
  · positivity
  · positivity
theorem mrt_bin_prefactor_exponential {P L η k : ℝ}
    (hk : 2 ≤ k) (hP0 : 0 < P) (hP : 2 ≤ Real.log P) (hL : 1 ≤ L) (hη : 0 < η)
    (hlogL : Real.log L ≤ 8 * k ^ 2 * Real.log P)
    (hinv : η⁻¹ ≤ Real.log P) :
    512 * Real.exp 11 * k ^ 8 * P ^ 3 * L ^ 2 / η ≤
      Real.exp (1024 * k ^ 2 * Real.log P) := by
  have hk0 : 0 ≤ k := by linarith
  have hc : (512 : ℝ) ≤ Real.exp 512 := by
    linarith [Real.add_one_le_exp (512 : ℝ)]
  have hkexp : k ^ 8 ≤ Real.exp (8 * k) := by
    have hh : k ≤ Real.exp k := by linarith [Real.add_one_le_exp k]
    exact (pow_le_pow_left₀ hk0 hh 8).trans_eq (Real.exp_natCast_mul 8 k).symm
  have hpexp : P ^ 3 = Real.exp (3 * Real.log P) := by
    rw [show Real.exp (3 * Real.log P) = (Real.exp (Real.log P)) ^ 3 by
      simpa using Real.exp_natCast_mul 3 (Real.log P), Real.exp_log hP0]
  have hLexp : L ^ 2 ≤ Real.exp (16 * k ^ 2 * Real.log P) := by
    calc
      L ^ 2 = Real.exp (2 * Real.log L) := by
        rw [show Real.exp (2 * Real.log L) = (Real.exp (Real.log L)) ^ 2 by
          simpa using Real.exp_natCast_mul 2 (Real.log L), Real.exp_log (by linarith : 0 < L)]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have hPexp := hpexp.le
  have hηexp : η⁻¹ ≤ Real.exp (Real.log P) :=
    hinv.trans (by linarith [Real.add_one_le_exp (Real.log P)])
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have hk2p : k ≤ k ^ 2 * Real.log P := by nlinarith
  have hpp : Real.log P ≤ k ^ 2 * Real.log P := by
    nlinarith [mul_nonneg (show 0 ≤ k ^ 2 - 1 by nlinarith) (by linarith : 0 ≤ Real.log P)]
  have hbase : 8 ≤ k ^ 2 * Real.log P := by
    nlinarith [mul_nonneg (show 0 ≤ k ^ 2 - 4 by nlinarith) (by linarith : 0 ≤ Real.log P - 2)]
  calc
    _ = 512 * Real.exp 11 * k ^ 8 * P ^ 3 * L ^ 2 * η⁻¹ := by ring
    _ ≤ Real.exp 512 * Real.exp 11 * Real.exp (8 * k) *
        Real.exp (3 * Real.log P) * Real.exp (16 * k ^ 2 * Real.log P) *
        Real.exp (Real.log P) := by gcongr
    _ = Real.exp (523 + 8 * k + 4 * Real.log P + 16 * k ^ 2 * Real.log P) := by
      simp only [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
theorem mrt_actual_bin_prefactor {η P Q : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 6)
    (k : ℕ) (hk : 2 ≤ k) (hP0 : 0 < P) (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P) :
    64 * Real.exp 11 *
        (mrtResolution P Q η (k - 1) * Real.log (mrtBandUpper Q (k - 1)) + 1) *
        (mrtResolution P Q η k * Real.log (mrtBandUpper Q k) + 1) *
        (mrtResolution P Q η k / (η / (2 * (k : ℝ) ^ 2))) ≤
      Real.exp (1024 * (k : ℝ) ^ 2 * Real.log P) := by
  have hk1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hP1 : 1 ≤ P := (Real.one_lt_exp_iff.mpr (by linarith : 0 < Real.log P)).le.trans_eq
    (Real.exp_log hP0)
  have hy : 1 ≤ Real.log (Real.log Q) + 1 := by linarith [Real.log_nonneg hQ]
  have hpη : 1 ≤ η * Real.log P := by nlinarith
  have hinv : η⁻¹ ≤ Real.log P := by
    rw [← one_div, div_le_iff₀ hη]
    nlinarith
  have hyP : Real.log (Real.log Q) + 1 ≤ Real.log P := by
    nlinarith [mul_le_mul_of_nonneg_right hη' (by linarith : 0 ≤ Real.log P)]
  have hL : 1 ≤ Real.log (mrtBandUpper Q k) :=
    (show (1 : ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega)).trans
      (mrt_band_index_le_log_upper Q k (by omega) hQ)
  have hlogL : Real.log (Real.log (mrtBandUpper Q k)) ≤
      8 * (k : ℝ) ^ 2 * Real.log P := by
    have hh := mrt_log_log_band_upper Q k (by omega) hQ
    have hh' := mul_le_mul_of_nonneg_left hyP (show 0 ≤ 8 * (k : ℝ) ^ 2 by positivity)
    linarith
  have hH₁ := mrt_resolution_le hP1 hQ hη.le k
  have hH₀ : mrtResolution P Q η (k - 1) ≤ (k : ℝ) ^ 2 * P := by
    apply (mrt_resolution_le hP1 hQ hη.le (k - 1)).trans
    gcongr
    exact_mod_cast Nat.sub_le k 1
  have hU := mrt_log_band_upper_mono hQ (show 1 ≤ k - 1 by omega) (Nat.sub_le k 1)
  have hH₀0 : 0 ≤ mrtResolution P Q η (k - 1) := (mrtResolution_pos P Q η (by omega)).le
  have hH₁0 : 0 ≤ mrtResolution P Q η k := (mrtResolution_pos P Q η (by omega)).le
  have hU₀0 : 0 ≤ Real.log (mrtBandUpper Q (k - 1)) := by
    have hh := mrt_band_index_le_log_upper Q (k - 1) (by omega) hQ
    exact (Nat.cast_nonneg _).trans hh
  have hB : 1 ≤ (k : ℝ) ^ 2 * P * Real.log (mrtBandUpper Q k) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by nlinarith) hP1) hL
  have hF₀ : mrtResolution P Q η (k - 1) * Real.log (mrtBandUpper Q (k - 1)) + 1 ≤
      2 * (k : ℝ) ^ 2 * P * Real.log (mrtBandUpper Q k) := by
    have hh := mul_le_mul hH₀ hU hU₀0 (by positivity : 0 ≤ (k : ℝ) ^ 2 * P)
    nlinarith
  have hF₁ : mrtResolution P Q η k * Real.log (mrtBandUpper Q k) + 1 ≤
      2 * (k : ℝ) ^ 2 * P * Real.log (mrtBandUpper Q k) := by
    have hh := mul_le_mul_of_nonneg_right hH₁ (by linarith : 0 ≤ Real.log (mrtBandUpper Q k))
    nlinarith
  calc
    _ ≤ 64 * Real.exp 11 *
        (2 * (k : ℝ) ^ 2 * P * Real.log (mrtBandUpper Q k)) *
        (2 * (k : ℝ) ^ 2 * P * Real.log (mrtBandUpper Q k)) *
        (((k : ℝ) ^ 2 * P) / (η / (2 * (k : ℝ) ^ 2))) := by gcongr
    _ = 512 * Real.exp 11 * (k : ℝ) ^ 8 * P ^ 3 *
        Real.log (mrtBandUpper Q k) ^ 2 / η := by field_simp; ring
    _ ≤ _ := mrt_bin_prefactor_exponential hk1 hP0 hP hL hη hlogL hinv
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
theorem mrt_later_bin_prefactor_saving {η P Q : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 6)
    (k : ℕ) (hk : 2 ≤ k) (hP0 : 0 < P) (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hPQ : Real.log P ≤ Real.log Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P) :
    (64 * Real.exp 11 *
        (mrtResolution P Q η (k - 1) * Real.log (mrtBandUpper Q (k - 1)) + 1) *
        (mrtResolution P Q η k * Real.log (mrtBandUpper Q k) + 1) *
        (mrtResolution P Q η k / (η / (2 * (k : ℝ) ^ 2)))) *
        (mrtBandLower P Q k) ^ (-(η / (2 * (k : ℝ) ^ 2))) ≤
      P⁻¹ * ((k : ℝ) ^ 2)⁻¹ := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hy : 1 ≤ Real.log (Real.log Q) + 1 := by linarith [Real.log_nonneg hQ]
  have hηQ : 8192 ≤ η * Real.log Q := by
    have hh := mul_le_mul_of_nonneg_left hPQ hη.le
    nlinarith
  have hlarge := mrt_later_band_exponential_budget (P := P) (Q := Q) hη.le k hk
    (by linarith) hQ hηQ
  have hkpow : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 6 := pow_le_pow_right₀ hk1 (by norm_num)
  have hkp : (k : ℝ) ≤ (k : ℝ) ^ 2 * Real.log P := by
    have hh : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hpp : Real.log P ≤ (k : ℝ) ^ 2 * Real.log P := by
    have hh : 1 ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
    nlinarith
  have hlogk : Real.log (k : ℝ) ≤ k :=
    (Real.log_le_sub_one_of_pos hk0).trans (by linarith)
  have hsave : 1024 * (k : ℝ) ^ 2 * Real.log P + Real.log P + 2 * Real.log (k : ℝ) ≤
      η * Real.log (mrtBandLower P Q k) / (2 * (k : ℝ) ^ 2) := by
    have hh := mul_le_mul_of_nonneg_right hkpow (by linarith : 0 ≤ Real.log P)
    have he : η * Real.log (mrtBandLower P Q k) / (2 * (k : ℝ) ^ 2) =
        2 * (η * Real.log (mrtBandLower P Q k) / (4 * (k : ℝ) ^ 2)) := by ring
    rw [he]
    nlinarith
  have hL0 : 0 < mrtBandLower P Q k := Real.exp_pos _
  calc
    _ ≤ Real.exp (1024 * (k : ℝ) ^ 2 * Real.log P) *
        (mrtBandLower P Q k) ^ (-(η / (2 * (k : ℝ) ^ 2))) :=
      mul_le_mul_of_nonneg_right (mrt_actual_bin_prefactor hη hη' k hk hP0 hP hQ hbudget)
        (Real.rpow_nonneg hL0.le _)
    _ = Real.exp (1024 * (k : ℝ) ^ 2 * Real.log P -
        η * Real.log (mrtBandLower P Q k) / (2 * (k : ℝ) ^ 2)) := by
      rw [Real.rpow_def_of_pos hL0, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-Real.log P - 2 * Real.log (k : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = P⁻¹ * ((k : ℝ) ^ 2)⁻¹ := by
      rw [Real.exp_sub, Real.exp_neg, Real.exp_log hP0,
        show Real.exp (2 * Real.log (k : ℝ)) = (Real.exp (Real.log (k : ℝ))) ^ 2 by
          simpa using Real.exp_natCast_mul 2 (Real.log (k : ℝ)),
        Real.exp_log hk0]
      ring
theorem mrt_later_bin_moment_sum {η P Q τ : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1 / 6) (j : ℕ)
    (hP0 : 0 < P) (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hPQ : Real.log P ≤ Real.log Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P)
    (hH : 2 ≤ mrtBaseResolution P Q η) (hτ : 0 ≤ τ) :
    2 * ∑ b ∈ mrtLogBins (mrtResolution P Q η (j + 1))
        (mrtBandLower P Q (j + 1)) (mrtBandUpper Q (j + 1)),
      ((mrtLogBins (mrtResolution P Q η (j + 2))
        (mrtBandLower P Q (j + 2)) (mrtBandUpper Q (j + 2))).card : ℝ) *
      ∑ k ∈ mrtLogBins (mrtResolution P Q η (j + 2))
        (mrtBandLower P Q (j + 2)) (mrtBandUpper Q (j + 2)),
        mrtMixedBinCost η j τ
          (mrtPrimeLogLower (mrtResolution P Q η (j + 1)) b)
          (mrtPrimeLogLower (mrtResolution P Q η (j + 2)) k) ≤
      (τ + 1) * P⁻¹ * (((j : ℝ) + 2) ^ 2)⁻¹ := by
  have hresolution (k : ℕ) (hk : 1 ≤ k) : 2 ≤ mrtResolution P Q η k := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hpow : 1 ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
    dsimp [mrtResolution]
    nlinarith [mrtBaseResolution_pos P Q η]
  have hh := mrt_actual_bin_moment_sum hη hη' j hP hQ hbudget
    (hresolution (j + 1) (by omega)) (hresolution (j + 2) (by omega)) hτ
  apply hh.trans
  have hs := mul_le_mul_of_nonneg_left
    (mrt_later_bin_prefactor_saving hη hη' (j + 2) (by omega) hP0 hP hQ hPQ hbudget)
    (show 0 ≤ τ + 1 by linarith)
  have hj : j + 2 - 1 = j + 1 := by omega
  simp only [hj, Nat.cast_add, Nat.cast_ofNat] at hs
  convert hs using 1 <;> ring
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
theorem mrt_adjacent_band_gap (P Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogP : 1 < Real.log P) :
    mrtBandUpper Q j < mrtBandLower P Q (j + 1) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hpow : (j : ℝ) ^ (4 * j + 2) ≤ ((j : ℝ) + 1) ^ (4 * (j + 1)) := by
    calc
      _ ≤ ((j : ℝ) + 1) ^ (4 * j + 2) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  apply Real.exp_lt_exp.mpr
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hmul := mul_le_mul_of_nonneg_right hpow (pow_nonneg hlogQ.le j)
  have hp : 0 < (j : ℝ) ^ (4 * j + 2) * Real.log Q ^ j := by positivity
  nlinarith
theorem mrt_band_lower_monotone (P Q : ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogP : 1 < Real.log P) :
    mrtBandLower P Q i ≤ mrtBandLower P Q j := by
  have hlogQ : 1 ≤ Real.log Q :=
    hlogP.le.trans (Real.log_le_log (by linarith) hPQ)
  refine Nat.le_induction le_rfl (fun k hk ih => ?_) j hij
  exact ih.trans (((mrt_band_endpoints P Q k (hi.trans hk) hP hPQ hlogQ).2).trans
    (mrt_adjacent_band_gap P Q k (hi.trans hk) hP hPQ hlogP).le)
theorem mrt_band_gap (P Q : ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i < j)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hlogP : 1 < Real.log P) :
    mrtBandUpper Q i < mrtBandLower P Q j :=
  (mrt_adjacent_band_gap P Q i hi hP hPQ hlogP).trans_le
    (mrt_band_lower_monotone P Q (i + 1) j (by omega) (by omega) hP hPQ hlogP)
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
noncomputable def canonicalMellinBands (P Q η : ℝ) : MellinPrimeBands where
  primes j := mrtPrimeBand (mrtBandLower P Q (j+1)) (mrtBandUpper Q (j+1))
  bins j := mrtLogBins (mrtResolution P Q η (j+1))
    (mrtBandLower P Q (j+1)) (mrtBandUpper Q (j+1))
  bin j := mrtPrimeLogBin (mrtResolution P Q η (j+1))
  lower j := mrtPrimeLogLower (mrtResolution P Q η (j+1))
  resolution j := Real.exp (1 / mrtResolution P Q η (j+1))
  threshold j k := Real.exp (-mrtFrequencyExponent η j *
    Real.log (mrtPrimeLogLower (mrtResolution P Q η (j+1)) k))
theorem canonical_resolution_ge_two {P Q η : ℝ}
    (hH : 2 ≤ mrtBaseResolution P Q η) (j : ℕ) :
    2 ≤ mrtResolution P Q η (j+1) := by
  have hj : (1 : ℝ) ≤ (j+1 : ℕ) := by exact_mod_cast (show 1 ≤ j+1 by omega)
  have hp := one_le_pow₀ (n := 2) hj
  unfold mrtResolution
  nlinarith [mrtBaseResolution_pos P Q η]
theorem canonical_band_lower_ge {P Q : ℝ} (hP : 2 ≤ P) (hPQ : P ≤ Q)
    (hlogP : 1 < Real.log P) (j : ℕ) : P ≤ mrtBandLower P Q (j+1) := by
  have hh := mrt_band_lower_monotone P Q 1 (j+1) (by omega) (by omega) hP hPQ hlogP
  simpa only [mrtBandLower_one P Q (by linarith)] using hh
theorem canonicalMellinBands_valid {P Q η : ℝ} {J N : ℕ}
    (hP : 2 * Real.exp 1 ≤ P) (hPQ : P ≤ Q)
    (hlogP : 1 < Real.log P) (hH : 2 ≤ mrtBaseResolution P Q η)
    (hN : ∀ j ∈ range J, 2 * mrtBandUpper Q (j+1) ≤ N) :
    (canonicalMellinBands P Q η).Valid J N := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hP2 : 2 ≤ P := by nlinarith
  have hP0 : 0 < P := by linarith
  have hlogQ : 1 ≤ Real.log Q :=
    hlogP.le.trans (Real.log_le_log hP0 hPQ)
  have hHj (j : ℕ) := canonical_resolution_ge_two hH j
  have hL (j : ℕ) := canonical_band_lower_ge hP2 hPQ hlogP j
  have hU (j : ℕ) : 1 ≤ mrtBandUpper Q (j+1) :=
    (show 1 ≤ (2:ℝ) by norm_num).trans
      ((mrt_band_endpoints P Q (j+1) (by omega) hP2 hPQ hlogQ).1.trans
        (mrt_band_endpoints P Q (j+1) (by omega) hP2 hPQ hlogQ).2)
  constructor
  · intro j _ p hp
    exact mrtPrimeBand_prime hp
  · intro i hi j hj hij
    apply disjoint_left.mpr
    intro p hpi hpj
    have hip := mrtPrimeBand_bounds (Real.exp_pos _).le (Real.exp_pos _).le hpi
    have hjp := mrtPrimeBand_bounds (Real.exp_pos _).le (Real.exp_pos _).le hpj
    change mrtBandLower P Q (i+1) < (p : ℝ) ∧ (p : ℝ) ≤ mrtBandUpper Q (i+1) at hip
    change mrtBandLower P Q (j+1) < (p : ℝ) ∧ (p : ℝ) ≤ mrtBandUpper Q (j+1) at hjp
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hh := mrt_band_gap P Q (i+1) (j+1) (by omega) (by omega) hP2 hPQ hlogP
      linarith
    · have hh := mrt_band_gap P Q (j+1) (i+1) (by omega) (by omega) hP2 hPQ hlogP
      linarith
  · intro j _ p hp
    have hb := mrtPrimeBand_bounds (Real.exp_pos _).le (Real.exp_pos _).le hp
    exact mrt_prime_log_bin_range (by linarith [hHj j]) (Real.exp_pos _) hb.1.le hb.2
  · intro j _
    exact (mrt_prime_log_width (hHj j)).1
  · intro j _
    exact (mrt_prime_log_width (hHj j)).2.1
  · intro j _ p hp
    exact mrt_prime_log_bin_bounds (by linarith [hHj j]) (mrtPrimeBand_prime hp).one_le
  · intro j _ k hk
    have hh := mrt_log_bin_lower_endpoint (by linarith [hHj j])
      (Real.exp_pos ((j+1 : ℕ) ^ (4*(j+1)) * Real.log Q ^ j * Real.log P))
      (mem_Icc.mp hk).1
    have heq : Real.exp (-1) * (2 * Real.exp 1) = 2 := by
      rw [mul_left_comm, ← Real.exp_add]
      norm_num
    calc
      2 = Real.exp (-1) * (2 * Real.exp 1) := heq.symm
      _ ≤ Real.exp (-1) * mrtBandLower P Q (j+1) :=
        mul_le_mul_of_nonneg_left (hP.trans (hL j)) (Real.exp_pos _).le
      _ ≤ _ := hh
  · intro j hj k hk
    have hh := mrt_prime_log_lower_le_upper (by linarith [hHj j]) (hU j) (mem_Icc.mp hk).2
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    exact (mul_le_mul_of_nonneg_left hh (by norm_num)).trans (hN j hj)
  · intro j _ k _
    exact Real.exp_pos _
theorem canonical_initialCost_le {P Q η : ℝ} (N : ℕ) {T : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1/12) (hP : 1 ≤ P) (hQ0 : 0 < Q)
    (hQ : 1 ≤ Real.log Q) (hH : 2 ≤ mrtBaseResolution P Q η)
    (hN : 0 < (N : ℝ)) (hT : 0 ≤ T) :
    (canonicalMellinBands P Q η).initialCost N T ≤
      1024 * Real.exp 2 * (T * Q / N + 1) * (mrtBaseResolution P Q η)⁻¹ := by
  simpa only [MellinPrimeBands.initialCost, canonicalMellinBands,
    Nat.zero_add, mrtResolution_one, mrtBandLower_one P Q (by linarith),
    mrtBandUpper_one Q hQ0] using mrt_first_bin_moment_sum hη hη' hP hQ0 hQ hH hN hT
theorem canonical_laterCost_eq (P Q η : ℝ) (j N : ℕ) (T : ℝ) :
    (canonicalMellinBands P Q η).laterCost (j+1) N T =
      2 * ∑ b ∈ mrtLogBins (mrtResolution P Q η (j+1))
        (mrtBandLower P Q (j+1)) (mrtBandUpper Q (j+1)),
      ((mrtLogBins (mrtResolution P Q η (j+2))
        (mrtBandLower P Q (j+2)) (mrtBandUpper Q (j+2))).card : ℝ) *
        ∑ k ∈ mrtLogBins (mrtResolution P Q η (j+2))
          (mrtBandLower P Q (j+2)) (mrtBandUpper Q (j+2)),
        mrtMixedBinCost η j (T / N)
          (mrtPrimeLogLower (mrtResolution P Q η (j+1)) b)
          (mrtPrimeLogLower (mrtResolution P Q η (j+2)) k) := by
  dsimp only [MellinPrimeBands.laterCost, canonicalMellinBands]
  simp only [Nat.add_sub_cancel, show j+1+1 = j+2 by omega]
  congr 1
theorem canonical_laterCost_le {P Q η : ℝ} (j N : ℕ) {T : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1/6) (hP0 : 0 < P) (hP : 2 ≤ Real.log P)
    (hQ : 1 ≤ Real.log Q) (hPQ : Real.log P ≤ Real.log Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P)
    (hH : 2 ≤ mrtBaseResolution P Q η) (hT : 0 ≤ T) :
    (canonicalMellinBands P Q η).laterCost (j+1) N T ≤
      (T / N + 1) * P⁻¹ * (((j : ℝ)+2)^2)⁻¹ := by
  rw [canonical_laterCost_eq]
  exact mrt_later_bin_moment_sum hη hη' j hP0 hP hQ hPQ hbudget hH
    (div_nonneg hT (Nat.cast_nonneg N))
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
theorem sum_range_succ_eq_Icc (f : ℕ → ℝ) (J : ℕ) :
    (∑ j ∈ range J, f (j+1)) = ∑ j ∈ Icc 1 J, f j := by
  apply sum_bij (fun j _ => j+1)
  · intro j hj
    exact mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩
  · intro j _ k _ hjk
    omega
  · intro j hj
    refine ⟨j-1, mem_range.mpr (by have := mem_Icc.mp hj; omega), ?_⟩
    have := mem_Icc.mp hj
    omega
  · intro j _
    rfl
theorem sum_range_succ_inv_sq_le (J : ℕ) :
    (∑ j ∈ range J, (((j+1 : ℕ) : ℝ)^2)⁻¹) ≤ 2 := by
  rw [sum_range_succ_eq_Icc (fun j => ((j : ℝ)^2)⁻¹) J]
  have he : Icc 1 J = Ioo 0 (J+1) := by ext j; simp; omega
  rw [he]
  simpa using sum_Ioo_inv_sq_le (α := ℝ) 0 (J+1)
theorem primeBand_square_mass_le {L U : ℝ} (hL : 2 ≤ L) (hLU : L ≤ U) :
    (∑ p ∈ mrtPrimeBand L U, 1 / (p : ℝ)^2) ≤ 2/L := by
  have hL0 : 0 < L := by linarith
  have hM : 0 < ⌊L⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hMN : ⌊L⌋₊ ≤ ⌊U⌋₊ := Nat.floor_mono hLU
  have hsub : mrtPrimeBand L U ⊆ Ioc ⌊L⌋₊ ⌊U⌋₊ := by
    intro p hp
    have hh := mrtPrimeBand_bounds hL0.le (hL0.le.trans hLU) hp
    exact mem_Ioc.mpr ⟨(Nat.floor_lt hL0.le).mpr hh.1,
      (Nat.le_floor_iff (hL0.le.trans hLU)).mpr hh.2⟩
  have hs : (∑ p ∈ mrtPrimeBand L U, 1 / (p : ℝ)^2) ≤ (⌊L⌋₊ : ℝ)⁻¹ := by
    calc
      _ ≤ ∑ p ∈ Ioc ⌊L⌋₊ ⌊U⌋₊, 1 / (p : ℝ)^2 :=
        sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ (⌊L⌋₊ : ℝ)⁻¹ - (⌊U⌋₊ : ℝ)⁻¹ := by
        simpa only [one_div] using sum_Ioc_inv_sq_le_sub (α := ℝ) hM.ne' hMN
      _ ≤ _ := sub_le_self _ (by positivity)
  apply hs.trans
  rw [← one_div]
  apply (div_le_div_iff₀ (by exact_mod_cast hM) hL0).mpr
  have hh := Nat.lt_floor_add_one L
  nlinarith
theorem mrt_band_lower_ge_square {P Q : ℝ} (hP0 : 0 < P) (hP : 2 ≤ Real.log P)
    (hQ : 1 ≤ Real.log Q) (j : ℕ) (hj : 1 ≤ j) :
    P * (j : ℝ)^2 ≤ mrtBandLower P Q j := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  have hp : (j : ℝ)^2 ≤ (j : ℝ)^(4*j) :=
    pow_le_pow_right₀ hj1 (by omega)
  have hq : 1 ≤ Real.log Q^(j-1) := one_le_pow₀ hQ
  have hexp : Real.log P + 2*Real.log (j : ℝ) ≤
      (j : ℝ)^(4*j) * Real.log Q^(j-1) * Real.log P := by
    have hjlog := Real.log_le_sub_one_of_pos hj0
    have hm : (j : ℝ)^2 ≤ (j : ℝ)^(4*j) * Real.log Q^(j-1) := by
      nlinarith [pow_nonneg hj0.le (4*j)]
    have hh := mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ Real.log P)
    have hz : 0 ≤ ((j : ℝ)^2-1)*(Real.log P-2) :=
      mul_nonneg (by nlinarith) (by linarith)
    nlinarith [sq_nonneg ((j : ℝ)-1)]
  calc
    _ = Real.exp (Real.log P + 2*Real.log (j : ℝ)) := by
      rw [Real.exp_add, Real.exp_log hP0, show Real.exp (2*Real.log (j : ℝ)) =
        (Real.exp (Real.log (j : ℝ)))^2 by simpa using Real.exp_natCast_mul 2 (Real.log (j : ℝ)),
        Real.exp_log hj0]
    _ ≤ _ := Real.exp_le_exp.mpr hexp
theorem canonical_square_mass_le {P Q η : ℝ} (hP0 : 0 < P)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q) (hPQ : P ≤ Q) (j : ℕ) :
    (∑ p ∈ (canonicalMellinBands P Q η).primes j, 1/(p : ℝ)^2) ≤
      (2/P) * (((j+1 : ℕ) : ℝ)^2)⁻¹ := by
  have he2 : 2 ≤ P := by
    have he := Real.add_one_le_exp (2 : ℝ)
    have hh := Real.exp_le_exp.mpr hP
    rw [Real.exp_log hP0] at hh
    linarith
  have hL := mrt_band_lower_ge_square hP0 hP hQ (j+1) (by omega)
  have hl := mrt_band_endpoints P Q (j+1) (by omega) he2 hPQ hQ
  have hsq : (0 : ℝ) < ((j+1 : ℕ) : ℝ)^2 := by positivity
  apply (primeBand_square_mass_le hl.1 hl.2).trans
  calc
    _ ≤ 2/(P*((j+1 : ℕ) : ℝ)^2) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hP0 hsq) hL
    _ = _ := by ring
theorem canonical_square_mass_le_one {P Q η : ℝ} (hP0 : 0 < P)
    (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q) (hPQ : P ≤ Q) (j : ℕ) :
    (∑ p ∈ (canonicalMellinBands P Q η).primes j, 1/(p : ℝ)^2) ≤ 1 := by
  have hh := canonical_square_mass_le (η := η) hP0 hP hQ hPQ j
  have hP2 : 2 ≤ P := by
    have hh := Real.exp_le_exp.mpr hP
    rw [Real.exp_log hP0] at hh
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have hj : (1 : ℝ) ≤ ((j+1 : ℕ) : ℝ)^2 := by
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ j+1 by omega))
  have h1 : 2/P ≤ 1 := (div_le_one hP0).mpr hP2
  have h2 : (((j+1 : ℕ) : ℝ)^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hj
  exact hh.trans ((mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1))
theorem canonical_extraction_sum_le {P Q η : ℝ} (J N : ℕ) {T : ℝ}
    (hP0 : 0 < P) (hP : 2 ≤ Real.log P) (hQ : 1 ≤ Real.log Q) (hPQ : P ≤ Q)
    (hH : 2 ≤ mrtBaseResolution P Q η) (hT : 0 ≤ T) :
    (∑ j ∈ range J, (canonicalMellinBands P Q η).extractionCost j N T) ≤
      2816 * Real.exp 1 * (T/N+1) * (8/P + 4/(mrtBaseResolution P Q η)) := by
  let D := canonicalMellinBands P Q η
  have hterm (j : ℕ) : D.extractionCost j N T ≤
      (2816 * Real.exp 1 * (T/N+1)) *
        ((4/P + 2/(mrtBaseResolution P Q η)) * (((j+1 : ℕ) : ℝ)^2)⁻¹) := by
    have hm0 : 0 ≤ ∑ p ∈ D.primes j, 1/(p : ℝ)^2 := by positivity
    have hm1 := canonical_square_mass_le_one (η := η) hP0 hP hQ hPQ j
    have hm := canonical_square_mass_le (η := η) hP0 hP hQ hPQ j
    have hw := (mrt_prime_log_width (canonical_resolution_ge_two hH j)).2.2
    change D.resolution j - 1 ≤ 2 / mrtResolution P Q η (j+1) at hw
    have he : 2 / mrtResolution P Q η (j+1) =
        (2 / mrtBaseResolution P Q η) * (((j+1 : ℕ) : ℝ)^2)⁻¹ := by
      unfold mrtResolution
      ring
    rw [he] at hw
    unfold MellinPrimeBands.extractionCost
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change 0 ≤ _ at hm0
    change _ ≤ 1 at hm1
    change _ ≤ _ at hm
    dsimp only [D] at *
    have hec : (4/P + 2/(mrtBaseResolution P Q η)) * (((j+1 : ℕ) : ℝ)^2)⁻¹ =
        2 * ((2/P) * (((j+1 : ℕ) : ℝ)^2)⁻¹) +
          (2/(mrtBaseResolution P Q η)) * (((j+1 : ℕ) : ℝ)^2)⁻¹ := by ring
    rw [hec]
    nlinarith [mul_nonneg hm0 (sub_nonneg.mpr hm1)]
  calc
    _ ≤ ∑ j ∈ range J, (2816 * Real.exp 1 * (T/N+1)) *
        ((4/P + 2/(mrtBaseResolution P Q η)) * (((j+1 : ℕ) : ℝ)^2)⁻¹) :=
      sum_le_sum (fun j _ => hterm j)
    _ = (2816 * Real.exp 1 * (T/N+1)) * (4/P + 2/(mrtBaseResolution P Q η)) *
        ∑ j ∈ range J, (((j+1 : ℕ) : ℝ)^2)⁻¹ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ (2816 * Real.exp 1 * (T/N+1)) * (4/P + 2/(mrtBaseResolution P Q η)) * 2 :=
      mul_le_mul_of_nonneg_left (sum_range_succ_inv_sq_le J) (by positivity)
    _ = _ := by ring
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
theorem canonical_small_cost_sum_le {P Q η : ℝ} (J N : ℕ) (hJ : 0 < J) {T : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1/12) (hP0 : 0 < P) (hP : 2 ≤ Real.log P)
    (hQ : 1 ≤ Real.log Q) (hPQ : P ≤ Q)
    (hbudget : 8192 * (Real.log (Real.log Q) + 1) ≤ η * Real.log P)
    (hH : 2 ≤ mrtBaseResolution P Q η) (hN : 0 < (N : ℝ)) (hT : 0 ≤ T) :
    (∑ j ∈ range J, if j = 0 then (canonicalMellinBands P Q η).initialCost N T
      else (canonicalMellinBands P Q η).laterCost j N T) ≤
      1024 * Real.exp 2 * (T*Q/N+1) * (mrtBaseResolution P Q η)⁻¹ +
        2*(T/N+1)/P := by
  let D := canonicalMellinBands P Q η
  let C : ℝ := (T/N+1)*P⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hterm (j : ℕ) : (if j = 0 then D.initialCost N T else D.laterCost j N T) ≤
      (if j = 0 then D.initialCost N T else 0) + C * (((j+1 : ℕ) : ℝ)^2)⁻¹ := by
    by_cases hj : j = 0
    · simp only [hj, ite_true]
      exact le_add_of_nonneg_right (mul_nonneg hC (by positivity))
    · simp only [hj, ite_false, zero_add]
      have hh := canonical_laterCost_le (j-1) N hη (by linarith) hP0 hP hQ
        (Real.log_le_log hP0 hPQ) hbudget hH hT
      have hn : j-1+1 = j := by omega
      have he : ((j-1 : ℕ) : ℝ)+2 = (j+1 : ℕ) := by
        have hh : j-1+2 = j+1 := by omega
        exact_mod_cast hh
      simpa only [hn, he, C, D] using hh
  have hP1 : 1 ≤ P := by
    have hh := Real.exp_le_exp.mpr hP
    rw [Real.exp_log hP0] at hh
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have hmain := canonical_initialCost_le N hη.le hη' hP1 (hP0.trans_le hPQ)
    hQ hH hN hT
  calc
    _ ≤ ∑ j ∈ range J, ((if j = 0 then D.initialCost N T else 0) +
        C * (((j+1 : ℕ) : ℝ)^2)⁻¹) := sum_le_sum (fun j _ => hterm j)
    _ = D.initialCost N T + C * ∑ j ∈ range J, (((j+1 : ℕ) : ℝ)^2)⁻¹ := by
      rw [sum_add_distrib, ← mul_sum]
      simp only [sum_ite_eq', mem_range, hJ, ite_true]
    _ ≤ D.initialCost N T + C * 2 := add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_range_succ_inv_sq_le J) hC)
    _ ≤ _ := by
      change D.initialCost N T ≤ _ at hmain
      dsimp only [C]
      linarith [show (T/N+1)*P⁻¹*2 = 2*(T/N+1)/P by ring]
theorem canonical_mellin_energy_bound {P Q η : ℝ} {J N : ℕ} (hJ : 0 < J)
    (hPbig : 2*Real.exp 1 ≤ P) (hP : 2 ≤ Real.log P) (hPQ : P ≤ Q)
    (hη : 0 < η) (hη' : η ≤ 1/12)
    (hbudget : 8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hH : 2 ≤ mrtBaseResolution P Q η) (hN : 0 < N)
    (hupper : ∀ j ∈ range J, 2*mrtBandUpper Q (j+1) ≤ N)
    (f : ℕ → ℂ) (hf : Multiplicative f) (hb : OneBounded f)
    {T : ℝ} (hT : 0 < T) {S : Set ℝ} (hSm : MeasurableSet S)
    (hS : S ⊆ Set.Ioc (-T) T) :
    (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N))
      (mrtTypicalCoefficient (range J) (canonicalMellinBands P Q η).primes f) t‖^2) ≤
    (∫ t in S ∩ mrtNoSmallBand (canonicalMellinBands P Q η).bins
        ((canonicalMellinBands P Q η).polynomial f) (canonicalMellinBands P Q η).threshold J,
      ‖angularMellinPolynomial (Ioc N (2*N))
        (mrtTypicalCoefficient (range J) (canonicalMellinBands P Q η).primes f) t‖^2) +
    2816*Real.exp 1*(T/N+1)*(8/P+4/(mrtBaseResolution P Q η)) +
    1024*Real.exp 2*(T*Q/N+1)*(mrtBaseResolution P Q η)⁻¹ + 2*(T/N+1)/P := by
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hPbig
  have hQ : 1 ≤ Real.log Q :=
    (show 1 ≤ Real.log P by linarith).trans (Real.log_le_log hP0 hPQ)
  have hd := canonicalMellinBands_valid hPbig hPQ (by linarith) hH hupper
  have hh := (canonicalMellinBands P Q η).partition_energy_le hd hN f hf hb hT hSm hS
  rw [sum_add_distrib] at hh
  have he := canonical_extraction_sum_le (η := η) J N hP0 hP hQ hPQ hH hT.le
  have hc := canonical_small_cost_sum_le J N hJ hη hη' hP0 hP hQ hPQ hbudget hH
    (by exact_mod_cast hN) hT.le
  linarith
end JointDickman
end OAI
end
