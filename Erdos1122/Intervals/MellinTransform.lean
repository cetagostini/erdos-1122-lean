/-
Apache-2.0 (see ../../LICENSES/Apache-2.0.txt). Adapted for Lean 4.37.1 from
CGandGameEngineLearner/goldbach-proofs@99902c2bc14b6f097f42b8fc63f0ecc4a78bc697,
lean/Conjectures/Erdos/P1201.lean by kingsznhone, lines 325–689, 17702–17736, 17753–17906, 18530–19286, 32279–32336, 32611–32792, 32959–32994.
Extracted sections, module boundaries and local API repairs for Erdős #1122.

Adapted under Apache-2.0 from OpenAI math revision
3344da59991ed94f9ba711217b29c1d760badfa6,
PrimeNumberTheoremAnd MertensClassical, and Chojecki 2026.
-/
module

public import Erdos1122.Intervals.PrimeMeans

@[expose] public section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open scoped Topology

section
namespace OAI
namespace JointDickman
open Finset MeasureTheory
open scoped SchwartzMap FourierTransform
noncomputable def mellinPolynomial (S : Finset ℕ) (a : ℕ → ℂ) (ξ : ℝ) : ℂ :=
  ∑ n ∈ S, (a n / (n : ℂ)) * additivePhase (-ξ * Real.log (n : ℝ))
noncomputable def mellinPacket (S : Finset ℕ) (a : ℕ → ℂ) (w : 𝓢(ℝ, ℂ)) :
    𝓢(ℝ, ℂ) :=
  ∑ n ∈ S, (a n / (n : ℂ)) • w.compSubConstCLM ℂ (Real.log (n : ℝ))
theorem mellinPacket_apply (S : Finset ℕ) (a : ℕ → ℂ) (w : 𝓢(ℝ, ℂ)) (v : ℝ) :
    mellinPacket S a w v =
      ∑ n ∈ S, (a n / (n : ℂ)) * w (v - Real.log (n : ℝ)) := by
  simp [mellinPacket, smul_eq_mul]
theorem fourier_schwartz_translate (w : 𝓢(ℝ, ℂ)) (u ξ : ℝ) :
    (𝓕 (w.compSubConstCLM ℂ u) : 𝓢(ℝ, ℂ)) ξ =
      additivePhase (-ξ * u) * (𝓕 w : 𝓢(ℝ, ℂ)) ξ := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq]
  change (∫ v : ℝ, Real.fourierChar (-(v * ξ)) • w (v - u)) = _
  rw [← integral_add_right_eq_self (fun v : ℝ =>
    Real.fourierChar (-(v * ξ)) • w (v - u)) u]
  simp only [add_sub_cancel_right]
  have hphase (v : ℝ) : Real.fourierChar (-((v + u) * ξ)) =
      Real.fourierChar (-(u * ξ)) * Real.fourierChar (-(v * ξ)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hphase, Circle.smul_def, Circle.coe_mul, smul_eq_mul, mul_assoc]
  rw [integral_const_mul]
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq]
  have he : (Real.fourierChar (-(u * ξ)) : ℂ) = additivePhase (-ξ * u) := by
    simp only [Real.fourierChar_apply, additivePhase]
    congr 1
    push_cast
    ring
  simp only [Circle.smul_def, he, smul_eq_mul]
theorem mellinPacket_fourier (S : Finset ℕ) (a : ℕ → ℂ) (w : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    (𝓕 (mellinPacket S a w) : 𝓢(ℝ, ℂ)) ξ =
      (𝓕 w : 𝓢(ℝ, ℂ)) ξ * mellinPolynomial S a ξ := by
  change (SchwartzMap.fourierTransformCLM ℂ (mellinPacket S a w)) ξ = _
  simp only [mellinPacket, map_sum, map_smul, SchwartzMap.fourierTransformCLM_apply,
    sum_apply, smul_apply, smul_eq_mul,
    fourier_schwartz_translate, mellinPolynomial, mul_sum]
  apply sum_congr rfl
  intro n _
  ring
theorem mellinPacket_energy (S : Finset ℕ) (a : ℕ → ℂ) (w : 𝓢(ℝ, ℂ)) :
    (∫ v : ℝ, ‖mellinPacket S a w v‖ ^ 2) =
      ∫ ξ : ℝ, ‖(𝓕 w : 𝓢(ℝ, ℂ)) ξ‖ ^ 2 * ‖mellinPolynomial S a ξ‖ ^ 2 := by
  rw [← SchwartzMap.integral_norm_sq_fourier (mellinPacket S a w)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ξ => by
    dsimp only
    rw [mellinPacket_fourier, norm_mul, mul_pow])
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open MeasureTheory
open scoped SchwartzMap FourierTransform
noncomputable def normalizedSchwartzScale (w : 𝓢(ℝ, ℂ)) (δ : ℝ) (hδ : 0 < δ) :
    𝓢(ℝ, ℂ) :=
  ((δ : ℂ)⁻¹) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 δ hδ.ne')).symm w
theorem normalizedSchwartzScale_apply (w : 𝓢(ℝ, ℂ)) {δ : ℝ} (hδ : 0 < δ) (v : ℝ) :
    normalizedSchwartzScale w δ hδ v = w (v / δ) / (δ : ℂ) := by
  simp only [normalizedSchwartzScale, smul_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.unitsEquivAut_apply_symm, Units.val_inv_eq_inv_val,
    Units.val_mk0, smul_eq_mul, div_eq_mul_inv]
  ring
theorem normalizedSchwartzScale_fourier (w : 𝓢(ℝ, ℂ)) {δ : ℝ} (hδ : 0 < δ) (ξ : ℝ) :
    (𝓕 (normalizedSchwartzScale w δ hδ) : 𝓢(ℝ, ℂ)) ξ =
      (𝓕 w : 𝓢(ℝ, ℂ)) (δ * ξ) := by
  let F : ℝ → ℂ := fun v =>
    Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I) * w (v / δ)
  have hchange := Measure.integral_comp_mul_left F δ
  have hpoint (v : ℝ) : F (δ * v) =
      Complex.exp (((-2 * Real.pi * v * (δ * ξ) : ℝ) : ℂ) * Complex.I) * w v := by
    dsimp [F]
    rw [mul_div_cancel_left₀ v hδ.ne']
    congr 2
    push_cast
    ring
  have hfactor : (|δ⁻¹| : ℝ) = δ⁻¹ := abs_of_pos (inv_pos.mpr hδ)
  simp_rw [hpoint] at hchange
  rw [hfactor] at hchange
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
    SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  calc
    _ = (δ : ℂ)⁻¹ * ∫ v : ℝ, F v := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun v => by
        dsimp only
        rw [normalizedSchwartzScale_apply]
        dsimp [F]
        ring)
    _ = _ := by
      simpa only [smul_eq_mul, Complex.real_smul, Complex.ofReal_inv] using hchange.symm
theorem scaled_mellinPacket_energy (S : Finset ℕ) (a : ℕ → ℂ)
    (w : 𝓢(ℝ, ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    (∫ v : ℝ, ‖mellinPacket S a (normalizedSchwartzScale w δ hδ) v‖ ^ 2) =
      ∫ ξ : ℝ, ‖(𝓕 w : 𝓢(ℝ, ℂ)) (δ * ξ)‖ ^ 2 *
        ‖mellinPolynomial S a ξ‖ ^ 2 := by
  rw [mellinPacket_energy]
  simp only [normalizedSchwartzScale_fourier]
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open scoped SchwartzMap
theorem schwartz_cell_norm_sq_bound (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℤ) (u : ℝ), (n : ℝ) ≤ u → u ≤ n + 1 →
      ‖w u‖ ^ 2 ≤ C / (1 + |(n : ℝ)|) ^ 4 := by
  let C := 2 * (SchwartzMap.seminorm ℝ 0 0 w + SchwartzMap.seminorm ℝ 2 0 w) + 1
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨16 * C ^ 2, by positivity, ?_⟩
  intro n u hnu hun
  have h0 := SchwartzMap.norm_le_seminorm ℝ w u
  have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℝ w 2 u
  rw [Real.norm_eq_abs] at h2
  have hw : (1 + |u|) ^ 2 * ‖w u‖ ≤ C := by
    have hh := mul_nonneg (sq_nonneg (|u| - 1)) (norm_nonneg (w u))
    dsimp [C]
    nlinarith
  have hnu' : |(n : ℝ)| ≤ |u| + 1 := by
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self u, neg_abs_le u]
  have hq : 0 < 1 + |(n : ℝ)| := by positivity
  have hrel : (1 + |(n : ℝ)|) ^ 2 ≤ (2 * (1 + |u|)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg u]) 2
  have hprod : (1 + |(n : ℝ)|) ^ 2 * ‖w u‖ ≤ 4 * C := by
    have hh := mul_le_mul_of_nonneg_right hrel (norm_nonneg (w u))
    nlinarith
  have hs := pow_le_pow_left₀
    (mul_nonneg (sq_nonneg (1 + |(n : ℝ)|)) (norm_nonneg (w u))) hprod 2
  apply (le_div_iff₀ (pow_pos hq 4)).mpr
  convert hs using 1 <;> ring
theorem summable_integer_window_weights :
    Summable (fun n : ℤ => 1 / (1 + |(n : ℝ)|) ^ 3) := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have ht := (summable_nat_add_iff 1).mpr hs
  apply Summable.of_nat_of_neg
  · apply ht.congr
    intro n
    simp only [Int.cast_natCast, Nat.cast_add, Nat.cast_one,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), add_comm]
  · apply ht.congr
    intro n
    simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.cast_add, Nat.cast_one,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), add_comm]
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open MeasureTheory
open scoped SchwartzMap
theorem schwartz_weighted_energy_bound (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℝ → ℂ), Continuous F → ∀ A B : ℝ,
      0 ≤ A → 0 ≤ B →
      Integrable (fun t : ℝ => ‖w t‖ ^ 2 * ‖F t‖ ^ 2) →
      (∀ T : ℝ, 1 ≤ T → (∫ t in -T..T, ‖F t‖ ^ 2) ≤ A + B * T) →
      (∫ t : ℝ, ‖w t‖ ^ 2 * ‖F t‖ ^ 2) ≤ C * (A + B) := by
  obtain ⟨K, hK, hweight⟩ := schwartz_cell_norm_sq_bound w
  let W : ℝ := ∑' n : ℤ, 1 / (1 + |(n : ℝ)|) ^ 3
  have hW : 0 ≤ W := tsum_nonneg (fun _ => by positivity)
  refine ⟨2 * K * W + 1, by positivity, ?_⟩
  intro F hF A B hA hB hI henergy
  let G : ℝ → ℝ := fun t => ‖w t‖ ^ 2 * ‖F t‖ ^ 2
  have hG : Continuous G := (w.continuous.norm.pow 2).mul (hF.norm.pow 2)
  have hcell (n : ℤ) :
      (∫ t in (n : ℝ)..n + 1, G t) ≤
        (2 * K * (A + B)) * (1 / (1 + |(n : ℝ)|) ^ 3) := by
    let q : ℝ := 1 + |(n : ℝ)|
    let T : ℝ := |(n : ℝ)| + 2
    have hq : 0 < q := by dsimp [q]; linarith [abs_nonneg (n : ℝ)]
    have hT : 1 ≤ T := by dsimp [T]; linarith [abs_nonneg (n : ℝ)]
    have hnT : -T ≤ (n : ℝ) := by dsimp [T]; linarith [neg_abs_le (n : ℝ)]
    have hnT' : (n : ℝ) + 1 ≤ T := by dsimp [T]; linarith [le_abs_self (n : ℝ)]
    have hmean : (∫ t in (n : ℝ)..n + 1, ‖F t‖ ^ 2) ≤ A + B * T :=
      (intervalIntegral.integral_mono_interval hnT (by linarith) hnT'
        (Filter.Eventually.of_forall (fun t => sq_nonneg ‖F t‖))
        ((hF.norm.pow 2).intervalIntegrable (-T) T)).trans (henergy T hT)
    have hlinear : A + B * T ≤ 2 * (A + B) * q := by
      have hq1 : 1 ≤ q := by dsimp [q]; linarith [abs_nonneg (n : ℝ)]
      have hAq := mul_le_mul_of_nonneg_left hq1 hA
      have hBq := mul_le_mul_of_nonneg_left hq1 hB
      dsimp [q, T] at *
      nlinarith
    calc
      _ ≤ ∫ t in (n : ℝ)..n + 1, (K / q ^ 4) * ‖F t‖ ^ 2 := by
        apply intervalIntegral.integral_mono_on (by linarith)
          (hG.intervalIntegrable _ _) ((continuous_const.mul (hF.norm.pow 2)).intervalIntegrable _ _)
        intro t ht
        exact mul_le_mul_of_nonneg_right (hweight n t ht.1 ht.2) (sq_nonneg _)
      _ = (K / q ^ 4) * (∫ t in (n : ℝ)..n + 1, ‖F t‖ ^ 2) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ (K / q ^ 4) * (A + B * T) :=
        mul_le_mul_of_nonneg_left hmean (by positivity)
      _ ≤ (K / q ^ 4) * (2 * (A + B) * q) :=
        mul_le_mul_of_nonneg_left hlinear (by positivity)
      _ = _ := by dsimp [q]; field_simp
  have hsum := hI.hasSum_intervalIntegral 0
  have hsum' : HasSum (fun n : ℤ => ∫ t in (n : ℝ)..n + 1, G t) (∫ t, G t) := by
    simpa only [zero_add] using hsum
  have hmajor := summable_integer_window_weights.mul_left (2 * K * (A + B))
  calc
    _ = ∑' n : ℤ, ∫ t in (n : ℝ)..n + 1, G t := hsum'.tsum_eq.symm
    _ ≤ ∑' n : ℤ, (2 * K * (A + B)) * (1 / (1 + |(n : ℝ)|) ^ 3) :=
      hsum'.summable.tsum_le_tsum hcell hmajor
    _ = (2 * K * (A + B)) * W := tsum_mul_left
    _ ≤ (2 * K * W + 1) * (A + B) := by nlinarith
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset MeasureTheory
open scoped SchwartzMap FourierTransform
theorem continuous_mellinPolynomial (S : Finset ℕ) (a : ℕ → ℂ) :
    Continuous (mellinPolynomial S a) := by
  apply continuous_finsetSum
  intro n _
  exact continuous_const.mul
    (continuous_additivePhase.comp (continuous_id.neg.mul_const _))
theorem mellinPacket_energy_of_spectral_bound (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) (a : ℕ → ℂ)
      (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 → ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      (∀ T : ℝ, 1 ≤ T →
        (∫ t in -T..T, ‖mellinPolynomial S a t‖ ^ 2) ≤ A + B * T) →
      (∫ v : ℝ, ‖mellinPacket S a (normalizedSchwartzScale w δ hδ) v‖ ^ 2) ≤
        C * (A + B / δ) := by
  obtain ⟨C, hC, hCbound⟩ := schwartz_weighted_energy_bound (𝓕 w : 𝓢(ℝ, ℂ))
  refine ⟨C, hC, ?_⟩
  intro S a δ hδ hδ1 A B hA hB henergy
  let D := mellinPolynomial S a
  let F : ℝ → ℂ := fun u => D (u / δ)
  let G : ℝ → ℝ := fun t => ‖(𝓕 w : 𝓢(ℝ, ℂ)) (δ * t)‖ ^ 2 * ‖D t‖ ^ 2
  let p := mellinPacket S a (normalizedSchwartzScale w δ hδ)
  have hF : Continuous F := (continuous_mellinPolynomial S a).comp (continuous_id.div_const δ)
  have hi : Integrable G := by
    have hp := ((𝓕 p : 𝓢(ℝ, ℂ)).memLp 2 (by norm_num)).integrable_norm_pow
      (by norm_num : (2 : ℕ) ≠ 0)
    apply hp.congr
    filter_upwards [] with t
    dsimp only [G, p, D]
    rw [mellinPacket_fourier, normalizedSchwartzScale_fourier, norm_mul, mul_pow]
  have hscaledI : Integrable (fun u : ℝ =>
      ‖(𝓕 w : 𝓢(ℝ, ℂ)) u‖ ^ 2 * ‖F u‖ ^ 2) := by
    apply (hi.comp_div hδ.ne').congr
    filter_upwards [] with u
    dsimp only [G, F]
    rw [mul_div_cancel₀ u hδ.ne']
  have hscaled : ∀ T : ℝ, 1 ≤ T →
      (∫ u in -T..T, ‖F u‖ ^ 2) ≤ δ * A + B * T := by
    intro T hT
    have hTδ : 1 ≤ T / δ := (le_div_iff₀ hδ).mpr (by linarith)
    change (∫ u in -T..T, ‖D (u / δ)‖ ^ 2) ≤ _
    rw [intervalIntegral.integral_comp_div (fun u => ‖D u‖ ^ 2) hδ.ne']
    simp only [smul_eq_mul, neg_div]
    calc
      _ ≤ δ * (A + B * (T / δ)) := mul_le_mul_of_nonneg_left (henergy _ hTδ) hδ.le
      _ = _ := by field_simp
  have hb := hCbound F hF (δ * A) B (mul_nonneg hδ.le hA) hB hscaledI hscaled
  have hchange : (∫ u : ℝ, ‖(𝓕 w : 𝓢(ℝ, ℂ)) u‖ ^ 2 * ‖F u‖ ^ 2) =
      δ * ∫ t : ℝ, G t := by
    have hh := Measure.integral_comp_div G δ
    simpa only [G, F, mul_div_cancel₀ _ hδ.ne', abs_of_pos hδ, smul_eq_mul] using hh
  rw [scaled_mellinPacket_energy]
  change (∫ t : ℝ, G t) ≤ _
  calc
    _ = (∫ u : ℝ, ‖(𝓕 w : 𝓢(ℝ, ℂ)) u‖ ^ 2 * ‖F u‖ ^ 2) / δ := by
      rw [hchange, mul_div_cancel_left₀ _ hδ.ne']
    _ ≤ (C * (δ * A + B)) / δ := div_le_div_of_nonneg_right hb hδ.le
    _ = _ := by field_simp
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset MeasureTheory
noncomputable def angularMellinPolynomial (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, (a n / (n : ℂ)) * Complex.exp (((-Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I)
theorem mellinPolynomial_eq_angular (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    mellinPolynomial S a t = angularMellinPolynomial S a (2 * Real.pi * t) := by
  unfold mellinPolynomial angularMellinPolynomial
  apply sum_congr rfl
  intro n _
  congr 1
  unfold additivePhase
  congr 1
  push_cast
  ring
theorem mellinPolynomial_energy_of_angular (S : Finset ℕ) (a : ℕ → ℂ)
    {A B : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hbound : ∀ T : ℝ, 1 ≤ T →
      (∫ t in -T..T, ‖angularMellinPolynomial S a t‖ ^ 2) ≤ A + B * T) :
    ∀ T : ℝ, 1 ≤ T →
      (∫ t in -T..T, ‖mellinPolynomial S a t‖ ^ 2) ≤ A + B * T := by
  intro T hT
  have hp : 0 < 2 * Real.pi := by positivity
  have hp1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hTp : 1 ≤ 2 * Real.pi * T := by nlinarith
  simp_rw [mellinPolynomial_eq_angular]
  rw [intervalIntegral.integral_comp_mul_left (f := fun t => ‖angularMellinPolynomial S a t‖ ^ 2) hp.ne']
  simp only [smul_eq_mul, mul_neg]
  calc
    _ ≤ (2 * Real.pi)⁻¹ * (A + B * (2 * Real.pi * T)) :=
      mul_le_mul_of_nonneg_left (hbound _ hTp) (inv_nonneg.mpr hp.le)
    _ = A / (2 * Real.pi) + B * T := by field_simp
    _ ≤ A + B * T := add_le_add (div_le_self hA hp1) le_rfl
theorem angularMellinPolynomial_consecutive (a : ℕ → ℂ) {K L N : ℕ}
    (hKL : K ≤ L) (hLN : L ≤ N) (t : ℝ) :
    angularMellinPolynomial (Ioc K N) a t =
      angularMellinPolynomial (Ioc K L) a t + angularMellinPolynomial (Ioc L N) a t := by
  unfold angularMellinPolynomial
  rw [← Ioc_union_Ioc_eq_Ioc hKL hLN, sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
theorem mellinPolynomial_two_dyadic_energy (a : ℕ → ℂ) (N : ℕ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfirst : ∀ T : ℝ, 1 ≤ T →
      (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2 * N)) a t‖ ^ 2) ≤ A + B * T)
    (hsecond : ∀ T : ℝ, 1 ≤ T →
      (∫ t in -T..T, ‖angularMellinPolynomial (Ioc (2 * N) (4 * N)) a t‖ ^ 2) ≤ A + B * T) :
    ∀ T : ℝ, 1 ≤ T →
      (∫ t in -T..T, ‖mellinPolynomial (Ioc N (4 * N)) a t‖ ^ 2) ≤ 4 * A + (4 * B) * T := by
  apply mellinPolynomial_energy_of_angular _ _ (by positivity) (by positivity)
  intro T hT
  have hc (S : Finset ℕ) : Continuous (angularMellinPolynomial S a) := by
    apply continuous_finsetSum
    intro n _
    exact continuous_const.mul (Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).mul_const Complex.I))
  have hp (t : ℝ) : ‖angularMellinPolynomial (Ioc N (4 * N)) a t‖ ^ 2 ≤
      2 * ‖angularMellinPolynomial (Ioc N (2 * N)) a t‖ ^ 2 +
        2 * ‖angularMellinPolynomial (Ioc (2 * N) (4 * N)) a t‖ ^ 2 := by
    rw [angularMellinPolynomial_consecutive a (by omega : N ≤ 2 * N) (by omega : 2 * N ≤ 4 * N)]
    have hh := norm_add_le (angularMellinPolynomial (Ioc N (2 * N)) a t)
      (angularMellinPolynomial (Ioc (2 * N) (4 * N)) a t)
    nlinarith [norm_nonneg (angularMellinPolynomial (Ioc N (2 * N)) a t),
      norm_nonneg (angularMellinPolynomial (Ioc (2 * N) (4 * N)) a t),
      norm_nonneg (angularMellinPolynomial (Ioc N (2 * N)) a t + angularMellinPolynomial (Ioc (2 * N) (4 * N)) a t),
      sq_nonneg (‖angularMellinPolynomial (Ioc N (2 * N)) a t‖ -
        ‖angularMellinPolynomial (Ioc (2 * N) (4 * N)) a t‖)]
  have hI (S : Finset ℕ) : IntervalIntegrable
      (fun t => ‖angularMellinPolynomial S a t‖ ^ 2) volume (-T) T :=
    ((hc S).norm.pow 2).intervalIntegrable _ _
  have hi := intervalIntegral.integral_mono (by linarith : -T ≤ T)
    (hI _) (((hI _).const_mul 2).add ((hI _).const_mul 2)) hp
  rw [intervalIntegral.integral_add ((hI _).const_mul 2) ((hI _).const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
  nlinarith [hfirst T hT, hsecond T hT]
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Finset Complex
theorem angularMellinPolynomial_cpow (S : Finset ℕ) (a : ℕ → ℂ)
    (hS : ∀ n ∈ S, 0 < n) (t : ℝ) :
    angularMellinPolynomial S a t =
      ∑ n ∈ S, (n : ℂ) ^ (-((1 : ℂ) + (t : ℂ) * I)) * a n := by
  unfold angularMellinPolynomial
  apply sum_congr rfl
  intro n hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (hS n hn).ne'
  have hexp : -((1 : ℂ) + (t : ℂ) * I) = (-1 : ℂ) + (-((t : ℂ) * I)) := by ring
  rw [hexp, cpow_add _ _ hn0, cpow_neg_one, cpow_def_of_ne_zero hn0, ← Complex.natCast_log]
  have he : (Real.log (n : ℝ) : ℂ) * -((t : ℂ) * I) =
      ((-Real.log (n : ℝ) * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [he]
  ring
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman.PublishedInputs
open Filter MeasureTheory
open scoped Topology
noncomputable def complexShortAverage (f : ArithmeticFunction ℂ) (H z : ℝ) : ℂ :=
  (∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊z + H⌋₊, f n) / (H : ℂ)
noncomputable def primeDistanceSquared (f : ArithmeticFunction ℂ) (X t : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
    (1 - (f p * Complex.exp (-((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)).re) /
      (p : ℝ)
end JointDickman.PublishedInputs
end OAI
end

section
namespace OAI
namespace JointDickman.PublishedInputs
open Finset Filter MeasureTheory
open scoped Topology
theorem measurable_complexShortAverage (f : ArithmeticFunction ℂ) (H : ℝ) :
    Measurable (complexShortAverage f H) := by
  have hm : Measurable (fun p : ℕ × ℕ => ∑ n ∈ Ioc p.1 p.2, f n) := measurable_of_countable _
  exact (hm.comp (Nat.measurable_floor.prodMk
    (measurable_id.add_const H).nat_floor)).div_const (H : ℂ)
theorem norm_complexShortAverage_le (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {H z b : ℝ} (hH : 0 < H) (hz : z ≤ b) :
    ‖complexShortAverage f H z‖ ≤ (⌊b+H⌋₊ : ℝ)/H := by
  rw [complexShortAverage,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hH]
  apply div_le_div_of_nonneg_right _ hH.le
  calc
    _ ≤ ∑ n ∈ Ioc ⌊z⌋₊ ⌊z+H⌋₊, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ioc ⌊z⌋₊ ⌊z+H⌋₊, (1 : ℝ) := sum_le_sum (fun n _ => hf n)
    _ = ((Ioc ⌊z⌋₊ ⌊z+H⌋₊).card : ℝ) := by simp
    _ ≤ (⌊b+H⌋₊ : ℝ) := by
      exact_mod_cast (show (Ioc ⌊z⌋₊ ⌊z+H⌋₊).card ≤ ⌊b+H⌋₊ from by
        simpa only [Nat.card_Ioc] using (Nat.sub_le ⌊z+H⌋₊ ⌊z⌋₊).trans
          (Nat.floor_mono (by linarith : z+H ≤ b+H)))
theorem complexShortAverage_sq_integrable (f : ArithmeticFunction ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {H : ℝ} (hH : 0 < H) (a b : ℝ) :
    IntervalIntegrable (fun z => ‖complexShortAverage f H z‖^2) volume a b := by
  let K : ℝ := (⌊max a b+H⌋₊ : ℝ)/H
  refine (intervalIntegrable_const (c := K^2)).mono_fun'
    (((measurable_complexShortAverage f H).norm.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with z hz
  have hh := norm_complexShortAverage_le f hf hH hz.2
  simpa only [Real.norm_eq_abs,abs_pow,abs_norm] using
    pow_le_pow_left₀ (norm_nonneg _) hh 2
end JointDickman.PublishedInputs
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset PublishedInputs
noncomputable def reciprocalShortAverage (f : ArithmeticFunction ℂ) (H x : ℝ) : ℂ :=
  (x : ℂ) * (∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, f n / (n : ℂ)) / (H : ℂ)
theorem mellin_short_interval_card_le {x H : ℝ} (hx : 0 ≤ x) (hH : 0 ≤ H) :
    ((Ioc ⌊x⌋₊ ⌊x + H⌋₊).card : ℝ) ≤ H + 1 := by
  have hfloor : ⌊x⌋₊ ≤ ⌊x + H⌋₊ := Nat.floor_mono (by linarith)
  rw [Nat.card_Ioc, Nat.cast_sub hfloor]
  have hl := Nat.lt_floor_add_one x
  have hu := Nat.floor_le (show 0 ≤ x + H by linarith)
  have hl' : x < (⌊x⌋₊ : ℝ) + 1 := hl
  linarith
theorem short_average_reciprocal_error (f : ArithmeticFunction ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {x H : ℝ} (hx : 0 < x) (hH : 0 < H) :
    ‖complexShortAverage f H x - reciprocalShortAverage f H x‖ ≤ (H + 1) / x := by
  let S := Ioc ⌊x⌋₊ ⌊x + H⌋₊
  have hn (n : ℕ) (hn : n ∈ S) : x < (n : ℝ) ∧ (n : ℝ) ≤ x + H := by
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
    exact ⟨Nat.lt_of_floor_lt hl, (Nat.le_floor_iff (by linarith : 0 ≤ x + H)).mp hu⟩
  have hweight (n : ℕ) (hnS : n ∈ S) : |1 - x / (n : ℝ)| ≤ H / x := by
    have hn' := hn n hnS
    have hn0 : (0 : ℝ) < n := hx.trans hn'.1
    have hratio : x / (n : ℝ) ≤ 1 := (div_le_one hn0).mpr hn'.1.le
    rw [abs_of_nonneg (by linarith)]
    apply (le_div_iff₀ hx).mpr
    have hdiv := (div_mul_cancel₀ x hn0.ne')
    have hh : (1 - x / (n : ℝ)) * x ≤ H := by
      have hsmall : (1 - x / (n : ℝ)) * x ≤
          (1 - x / (n : ℝ)) * n :=
        mul_le_mul_of_nonneg_left hn'.1.le (by linarith)
      nlinarith
    exact hh
  have heq : complexShortAverage f H x - reciprocalShortAverage f H x =
      (∑ n ∈ S, ((1 - x / (n : ℝ) : ℝ) : ℂ) * f n) / (H : ℂ) := by
    unfold complexShortAverage reciprocalShortAverage
    rw [← sub_div, mul_sum, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro n _
    push_cast
    ring
  rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH]
  have hs : ‖∑ n ∈ S, ((1 - x / (n : ℝ) : ℝ) : ℂ) * f n‖ ≤
      (S.card : ℝ) * (H / x) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _n ∈ S, H / x := by
        apply sum_le_sum
        intro n hnS
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (hweight n hnS) (hf n) (norm_nonneg _) (by positivity)).trans_eq
          (mul_one _)
      _ = _ := by simp
  calc
    _ ≤ ((S.card : ℝ) * (H / x)) / H :=
      div_le_div_of_nonneg_right hs hH.le
    _ = (S.card : ℝ) / x := by field_simp [hH.ne', hx.ne']
    _ ≤ (H + 1) / x := div_le_div_of_nonneg_right (mellin_short_interval_card_le hx.le hH.le) hx.le
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
theorem logarithmic_boundary_widths {x η δ : ℝ} (hx : 0 ≤ x)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    x * (Real.exp (η * δ) - 1) ≤ 2 * η * δ * x ∧
      x * Real.exp δ - x * Real.exp ((1 - η) * δ) ≤ 6 * η * δ * x := by
  have ht : 0 ≤ η * δ := mul_nonneg hη hδ
  have ht1 : η * δ ≤ 1 := (mul_le_mul hη1 hδ1 hδ (by norm_num)).trans_eq (one_mul 1)
  have hp := Real.abs_exp_sub_one_le (show |η * δ| ≤ 1 by rwa [abs_of_nonneg ht])
  have hm := Real.abs_exp_sub_one_le (show |-(η * δ)| ≤ 1 by simpa only [abs_neg, abs_of_nonneg ht] using ht1)
  have hlo : Real.exp (η * δ) - 1 ≤ 2 * η * δ := by
    rw [abs_of_nonneg ht] at hp
    exact (le_abs_self _).trans (by simpa only [mul_assoc] using hp)
  have hhi : 1 - Real.exp (-(η * δ)) ≤ 2 * η * δ := by
    rw [abs_neg, abs_of_nonneg ht] at hm
    have hh := (neg_le_abs (Real.exp (-(η * δ)) - 1)).trans hm
    linarith
  have hexp : Real.exp δ ≤ 3 :=
    (Real.exp_le_exp.mpr hδ1).trans Real.exp_one_lt_three.le
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hlo hx]
  · have he : Real.exp ((1 - η) * δ) = Real.exp δ * Real.exp (-(η * δ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    have hmul := mul_le_mul_of_nonneg_left hhi (mul_nonneg hx (Real.exp_pos δ).le)
    have hcap := mul_le_mul_of_nonneg_right hexp (mul_nonneg hx ht)
    nlinarith
theorem nat_interval_card_le_length {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ((Ioc ⌊a⌋₊ ⌊b⌋₊).card : ℝ) ≤ b - a + 1 := by
  have he : a + (b - a) = b := by ring
  simpa only [he] using mellin_short_interval_card_le ha (sub_nonneg.mpr hab)
theorem logarithmic_boundary_card {x η δ : ℝ} (hx : 0 ≤ x)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ((Ioc ⌊x⌋₊ ⌊x * Real.exp (η * δ)⌋₊).card : ℝ) +
      ((Ioc ⌊x * Real.exp ((1 - η) * δ)⌋₊ ⌊x * Real.exp δ⌋₊).card : ℝ) ≤
        8 * η * δ * x + 2 := by
  have hlo : x ≤ x * Real.exp (η * δ) := by
    have hh : 1 ≤ Real.exp (η * δ) := Real.one_le_exp_iff.mpr (mul_nonneg hη hδ)
    nlinarith
  have hhi : x * Real.exp ((1 - η) * δ) ≤ x * Real.exp δ := by
    apply mul_le_mul_of_nonneg_left _ hx
    apply Real.exp_le_exp.mpr
    nlinarith
  have hcount1 := nat_interval_card_le_length hx hlo
  have hcount2 := nat_interval_card_le_length
    (mul_nonneg hx (Real.exp_pos _).le) hhi
  obtain ⟨hw1, hw2⟩ := logarithmic_boundary_widths hx hη hη1 hδ hδ1
  nlinarith
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology
theorem angularMellinPolynomial_continuous (S : Finset ℕ) (a : ℕ → ℂ) :
    Continuous (angularMellinPolynomial S a) := by
  unfold angularMellinPolynomial
  fun_prop
theorem angularMellin_bounded_energy_le (S : Finset ℕ) (a : ℕ → ℂ)
    {T δ : ℝ} (hT : 0 ≤ T) (_hδ : 0 ≤ δ)
    (hbound : ∀ t : ℝ, |t| ≤ T → ‖angularMellinPolynomial S a t‖ ≤ δ) :
    (∫ t in -T..T, ‖angularMellinPolynomial S a t‖ ^ 2) ≤ 2*T*δ^2 := by
  have hi : IntervalIntegrable (fun t => ‖angularMellinPolynomial S a t‖^2) volume (-T) T :=
    ((angularMellinPolynomial_continuous S a).norm.pow 2).intervalIntegrable (-T) T
  have hh := intervalIntegral.integral_mono_on (by linarith : -T ≤ T) hi
    (intervalIntegrable_const (c := δ^2)) (fun t ht =>
      pow_le_pow_left₀ (norm_nonneg _) (hbound t (abs_le.mpr ht)) 2)
  simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add,
    ←two_mul] using hh
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset PublishedInputs
noncomputable def logarithmicWindowAverage (f : ArithmeticFunction ℂ) (δ v : ℝ) : ℂ :=
  (∑ n ∈ Ioc ⌊Real.exp v⌋₊ ⌊Real.exp (v + δ)⌋₊,
    f n / (n : ℂ)) / (δ : ℂ)
theorem logarithmic_window_width {x H : ℝ} (hx : 0 < x) (hH : 0 < H) :
    0 < Real.log ((x + H) / x) ∧
      H / (x + H) ≤ Real.log ((x + H) / x) ∧
      Real.log ((x + H) / x) ≤ H / x := by
  have hsum : 0 < x + H := by positivity
  have hr : 0 < (x + H) / x := div_pos hsum hx
  have hr1 : 1 < (x + H) / x := (lt_div_iff₀ hx).mpr (by linarith)
  refine ⟨Real.log_pos hr1, ?_, ?_⟩
  · calc
      H / (x + H) = 1 - ((x + H) / x)⁻¹ := by field_simp [hx.ne', hsum.ne']; ring
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos hr
  · calc
      _ ≤ (x + H) / x - 1 := Real.log_le_sub_one_of_pos hr
      _ = H / x := by field_simp [hx.ne']; ring
theorem logarithmicWindowAverage_endpoints (f : ArithmeticFunction ℂ)
    {x H : ℝ} (hx : 0 < x) (hH : 0 < H) :
    logarithmicWindowAverage f (Real.log ((x + H) / x)) (Real.log x) =
      (∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, f n / (n : ℂ)) /
        (Real.log ((x + H) / x) : ℂ) := by
  have hsum : 0 < x + H := by positivity
  have he : Real.log x + Real.log ((x + H) / x) = Real.log (x + H) := by
    rw [Real.log_div hsum.ne' hx.ne']
    ring
  simp only [logarithmicWindowAverage, he, Real.exp_log hx, Real.exp_log hsum]
theorem reciprocalShortAverage_eq_logarithmic (f : ArithmeticFunction ℂ)
    {x H : ℝ} (hx : 0 < x) (hH : 0 < H) :
    reciprocalShortAverage f H x =
      ((x * Real.log ((x + H) / x) / H : ℝ) : ℂ) *
        logarithmicWindowAverage f (Real.log ((x + H) / x)) (Real.log x) := by
  rw [logarithmicWindowAverage_endpoints f hx hH]
  have hδ := (logarithmic_window_width hx hH).1
  unfold reciprocalShortAverage
  push_cast
  field_simp [show (Real.log ((x + H) / x) : ℂ) ≠ 0 by exact_mod_cast hδ.ne',
    show (H : ℂ) ≠ 0 by exact_mod_cast hH.ne']
theorem norm_shortAverage_le_logarithmic (f : ArithmeticFunction ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {x H : ℝ} (hx : 0 < x) (hH : 0 < H) :
    ‖complexShortAverage f H x‖ ≤
      ‖logarithmicWindowAverage f (Real.log ((x + H) / x)) (Real.log x)‖ +
        (H + 1) / x := by
  have hδ := logarithmic_window_width hx hH
  have hfactor0 : 0 ≤ x * Real.log ((x + H) / x) / H :=
    div_nonneg (mul_nonneg hx.le hδ.1.le) hH.le
  have hfactor1 : x * Real.log ((x + H) / x) / H ≤ 1 := by
    apply (div_le_one hH).mpr
    have ht := mul_le_mul_of_nonneg_left hδ.2.2 hx.le
    simpa only [mul_div_cancel₀ _ hx.ne'] using ht
  have hrecip : ‖reciprocalShortAverage f H x‖ ≤
      ‖logarithmicWindowAverage f (Real.log ((x + H) / x)) (Real.log x)‖ := by
    rw [reciprocalShortAverage_eq_logarithmic f hx hH, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hfactor0]
    exact mul_le_of_le_one_left (norm_nonneg _) hfactor1
  calc
    _ = ‖(complexShortAverage f H x - reciprocalShortAverage f H x) +
        reciprocalShortAverage f H x‖ := by rw [sub_add_cancel]
    _ ≤ ‖complexShortAverage f H x - reciprocalShortAverage f H x‖ +
        ‖reciprocalShortAverage f H x‖ := norm_add_le _ _
    _ ≤ (H + 1) / x +
        ‖logarithmicWindowAverage f (Real.log ((x + H) / x)) (Real.log x)‖ := add_le_add (short_average_reciprocal_error f hf hx hH) hrecip
    _ = _ := add_comm _ _
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset PublishedInputs
theorem norm_short_sum_le (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {x H : ℝ} (hx : 0 ≤ x) (hH : 0 ≤ H) :
    ‖∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, f n‖ ≤ H + 1 := by
  calc
    _ ≤ ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, (1 : ℝ) := sum_le_sum (fun n _ => hf n)
    _ = ((Ioc ⌊x⌋₊ ⌊x + H⌋₊).card : ℝ) := by simp
    _ ≤ _ := mellin_short_interval_card_le hx hH
theorem norm_short_sum_length_difference (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {x H K : ℝ} (hx : 0 ≤ x) (hH : 0 ≤ H) (hHK : H ≤ K) :
    ‖(∑ n ∈ Ioc ⌊x⌋₊ ⌊x + K⌋₊, f n) -
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, f n‖ ≤ K - H + 1 := by
  have hab : ⌊x⌋₊ ≤ ⌊x + H⌋₊ := Nat.floor_mono (by linarith)
  have hbc : ⌊x + H⌋₊ ≤ ⌊x + K⌋₊ := Nat.floor_mono (by linarith)
  have hsub : Ioc ⌊x⌋₊ ⌊x + H⌋₊ ⊆ Ioc ⌊x⌋₊ ⌊x + K⌋₊ :=
    fun _ hn => mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans hbc⟩
  have hset : Ioc ⌊x⌋₊ ⌊x + K⌋₊ \ Ioc ⌊x⌋₊ ⌊x + H⌋₊ =
      Ioc ⌊x + H⌋₊ ⌊x + K⌋₊ := by
    ext n
    simp only [mem_sdiff, mem_Ioc]
    omega
  rw [← sum_sdiff hsub, add_sub_cancel_right, hset]
  have he : x + H + (K - H) = x + K := by ring
  simpa only [he] using norm_short_sum_le f hf (by linarith : 0 ≤ x + H)
    (sub_nonneg.mpr hHK)
theorem norm_shortAverage_le_two (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {x H : ℝ} (hx : 0 ≤ x) (hH : 1 ≤ H) : ‖complexShortAverage f H x‖ ≤ 2 := by
  have hH0 : 0 < H := by linarith
  rw [complexShortAverage, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH0]
  apply (div_le_iff₀ hH0).mpr
  exact (norm_short_sum_le f hf hx hH0.le).trans (by linarith)
theorem shortAverage_length_difference (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {x H K : ℝ} (hx : 0 ≤ x) (hH : 1 ≤ H) (hHK : H ≤ K) :
    ‖complexShortAverage f H x - complexShortAverage f K x‖ ≤
      3 * (K - H + 1) / H := by
  have hH0 : 0 < H := by linarith
  have hK0 : 0 < K := hH0.trans_le hHK
  let S := ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, f n
  let T := ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + K⌋₊, f n
  have he : complexShortAverage f H x - complexShortAverage f K x =
      (S - T) / (H : ℂ) + (((K - H) / H : ℝ) : ℂ) * complexShortAverage f K x := by
    dsimp [S, T, complexShortAverage]
    push_cast
    field_simp [show (H : ℂ) ≠ 0 by exact_mod_cast hH0.ne',
      show (K : ℂ) ≠ 0 by exact_mod_cast hK0.ne']
    ring
  have htail : ‖S - T‖ ≤ K - H + 1 := by
    rw [norm_sub_rev]
    exact norm_short_sum_length_difference f hf hx hH0.le hHK
  have hcoef : 0 ≤ (K - H) / H := div_nonneg (sub_nonneg.mpr hHK) hH0.le
  rw [he]
  calc
    _ ≤ ‖(S - T) / (H : ℂ)‖ +
        ‖(((K - H) / H : ℝ) : ℂ) * complexShortAverage f K x‖ := norm_add_le _ _
    _ = ‖S - T‖ / H + ((K - H) / H) * ‖complexShortAverage f K x‖ := by
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hH0, Real.norm_eq_abs, abs_of_nonneg hcoef]
    _ ≤ (K - H + 1) / H + ((K - H) / H) * 2 := add_le_add (div_le_div_of_nonneg_right htail hH0.le)
        (mul_le_mul_of_nonneg_left (norm_shortAverage_le_two f hf hx (hH.trans hHK)) hcoef)
    _ = (3 * (K - H) + 1) / H := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hH0.le
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open PublishedInputs
theorem shortAverage_le_fixed_logarithmic_window (f : ArithmeticFunction ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {X H ε x : ℝ} (hX : 0 < X) (hH : 1 ≤ H)
    (hx : x ∈ Set.Icc X ((1 + ε) * X)) :
    ‖complexShortAverage f H x‖ ≤
      ‖logarithmicWindowAverage f (Real.log ((X + H) / X)) (Real.log x)‖ +
        (3 * ε + 3 / H + H / X + 1 / X) := by
  have hx0 : 0 < x := hX.trans_le hx.1
  have hH0 : 0 < H := by linarith
  let K : ℝ := H * x / X
  have hK0 : 0 < K := div_pos (mul_pos hH0 hx0) hX
  have hHK : H ≤ K := by
    apply (le_div_iff₀ hX).mpr
    nlinarith [mul_le_mul_of_nonneg_left hx.1 hH0.le]
  have hKupper : K ≤ (1 + ε) * H := by
    apply (div_le_iff₀ hX).mpr
    nlinarith [mul_le_mul_of_nonneg_left hx.2 hH0.le]
  have hratio : (x + K) / x = (X + H) / X := by
    dsimp [K]
    field_simp
  have hlog := norm_shortAverage_le_logarithmic f hf hx0 hK0
  rw [hratio] at hlog
  have hdiff := shortAverage_length_difference f hf hx0.le hH hHK
  have herror : 3 * (K - H + 1) / H ≤ 3 * ε + 3 / H := by
    calc
      _ ≤ 3 * (ε * H + 1) / H := by gcongr; linarith
      _ = _ := by field_simp
  have hweight : (K + 1) / x = H / X + 1 / x := by
    dsimp [K]
    field_simp
  have hinv : 1 / x ≤ 1 / X := one_div_le_one_div_of_le hX hx.1
  calc
    _ = ‖(complexShortAverage f H x - complexShortAverage f K x) +
        complexShortAverage f K x‖ := by rw [sub_add_cancel]
    _ ≤ ‖complexShortAverage f H x - complexShortAverage f K x‖ +
        ‖complexShortAverage f K x‖ := norm_add_le _ _
    _ ≤ 3 * (K - H + 1) / H +
        (‖logarithmicWindowAverage f (Real.log ((X + H) / X)) (Real.log x)‖ +
          (K + 1) / x) := add_le_add hdiff hlog
    _ ≤ _ := by rw [hweight]; linarith
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open scoped SchwartzMap
noncomputable def logarithmicWindowBump (η : ℝ) (hη : 0 < η) (hηhalf : η < 1/2) :
    ContDiffBump (1/2 : ℝ) where
  rIn := 1/2 - η
  rOut := 1/2
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith
noncomputable def logarithmicWindowProfile (η : ℝ) (hη : 0 < η) (hηhalf : η < 1/2) :
    𝓢(ℝ, ℂ) :=
  ((logarithmicWindowBump η hη hηhalf).hasCompactSupport.toSchwartzMap
    (logarithmicWindowBump η hη hηhalf).contDiff).postcompCLM Complex.ofRealCLM
theorem logarithmicWindowProfile_apply (η : ℝ) (hη : 0 < η) (hηhalf : η < 1/2)
    (v : ℝ) : logarithmicWindowProfile η hη hηhalf v =
      ((logarithmicWindowBump η hη hηhalf v : ℝ) : ℂ) := rfl
theorem logarithmicWindowProfile_norm_le (η : ℝ) (hη : 0 < η)
    (hηhalf : η < 1/2) (v : ℝ) : ‖logarithmicWindowProfile η hη hηhalf v‖ ≤ 1 := by
  rw [logarithmicWindowProfile_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (logarithmicWindowBump η hη hηhalf).nonneg]
  exact (logarithmicWindowBump η hη hηhalf).le_one
theorem logarithmicWindowProfile_one (η : ℝ) (hη : 0 < η)
    (hηhalf : η < 1/2) {v : ℝ} (hv : v ∈ Set.Icc η (1 - η)) :
    logarithmicWindowProfile η hη hηhalf v = 1 := by
  rw [logarithmicWindowProfile_apply]
  have hh : logarithmicWindowBump η hη hηhalf v = 1 := by
    apply (logarithmicWindowBump η hη hηhalf).one_of_mem_closedBall
    change dist v (1/2 : ℝ) ≤ 1/2 - η
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hv.1, hv.2]
  rw [hh, Complex.ofReal_one]
theorem logarithmicWindowProfile_zero (η : ℝ) (hη : 0 < η)
    (hηhalf : η < 1/2) {v : ℝ} (hv : v ≤ 0 ∨ 1 ≤ v) :
    logarithmicWindowProfile η hη hηhalf v = 0 := by
  rw [logarithmicWindowProfile_apply]
  have hh : logarithmicWindowBump η hη hηhalf v = 0 := by
    apply (logarithmicWindowBump η hη hηhalf).zero_of_le_dist
    change (1/2 : ℝ) ≤ dist v (1/2 : ℝ)
    rw [Real.dist_eq]
    rcases hv with hv | hv
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith
  rw [hh, Complex.ofReal_zero]
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
open scoped SchwartzMap
theorem logarithmicWindowProfile_zero_of_outside {η δ x y : ℝ}
    (hη : 0 < η) (hηhalf : η < 1/2) (hδ : 0 < δ) (hx : 0 < x) (hy : 0 < y)
    (hout : y ≤ x ∨ x * Real.exp δ ≤ y) :
    logarithmicWindowProfile η hη hηhalf ((Real.log x + δ - Real.log y) / δ) = 0 := by
  apply logarithmicWindowProfile_zero
  rcases hout with hlo | hhi
  · right
    apply (le_div_iff₀ hδ).mpr
    have hh := Real.log_le_log hy hlo
    linarith
  · left
    apply div_nonpos_of_nonpos_of_nonneg _ hδ.le
    have hh := Real.log_le_log (mul_pos hx (Real.exp_pos δ)) hhi
    rw [Real.log_mul hx.ne' (Real.exp_ne_zero δ), Real.log_exp] at hh
    linarith
theorem logarithmicWindowProfile_one_of_inside {η δ x y : ℝ}
    (hη : 0 < η) (hηhalf : η < 1/2) (hδ : 0 < δ) (hx : 0 < x) (hy : 0 < y)
    (hlo : x * Real.exp (η * δ) ≤ y)
    (hhi : y ≤ x * Real.exp ((1 - η) * δ)) :
    logarithmicWindowProfile η hη hηhalf ((Real.log x + δ - Real.log y) / δ) = 1 := by
  apply logarithmicWindowProfile_one
  constructor
  · apply (le_div_iff₀ hδ).mpr
    have hh := Real.log_le_log hy hhi
    rw [Real.log_mul hx.ne' (Real.exp_ne_zero _), Real.log_exp] at hh
    nlinarith
  · apply (div_le_iff₀ hδ).mpr
    have hh := Real.log_le_log (mul_pos hx (Real.exp_pos _)) hlo
    rw [Real.log_mul hx.ne' (Real.exp_ne_zero _), Real.log_exp] at hh
    nlinarith
theorem mellinPacket_logarithmicWindow_support (f : ℕ → ℂ) {K N : ℕ} {η δ x : ℝ}
    (hη : 0 < η) (hηhalf : η < 1/2) (hδ : 0 < δ) (hx : 0 < x)
    (hK : K ≤ ⌊x⌋₊) (hN : ⌊x * Real.exp δ⌋₊ ≤ N) :
    mellinPacket (Ioc K N) f
      (normalizedSchwartzScale (logarithmicWindowProfile η hη hηhalf) δ hδ)
      (Real.log x + δ) =
    (∑ n ∈ Ioc ⌊x⌋₊ ⌊x * Real.exp δ⌋₊,
      (f n / (n : ℂ)) * logarithmicWindowProfile η hη hηhalf
        ((Real.log x + δ - Real.log (n : ℝ)) / δ)) / (δ : ℂ) := by
  rw [mellinPacket_apply]
  simp_rw [normalizedSchwartzScale_apply, ← mul_div_assoc]
  rw [← sum_div]
  congr 1
  symm
  apply sum_subset
  · intro n hn
    rcases mem_Ioc.mp hn with ⟨hlo, hhi⟩
    exact mem_Ioc.mpr ⟨hK.trans_lt hlo, hhi.trans hN⟩
  · intro n hn hnout
    have hn0 : 0 < (n : ℝ) := by
      have hh := (Nat.zero_le K).trans_lt (mem_Ioc.mp hn).1
      exact_mod_cast hh
    have hout : (n : ℝ) ≤ x ∨ x * Real.exp δ ≤ (n : ℝ) := by
      by_cases hnx : n ≤ ⌊x⌋₊
      · left
        exact (show (n : ℝ) ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast hnx).trans (Nat.floor_le hx.le)
      · right
        have hnupper : ⌊x * Real.exp δ⌋₊ < n := by
          have : ¬ n ≤ ⌊x * Real.exp δ⌋₊ := by
            intro hh
            exact hnout (mem_Ioc.mpr ⟨Nat.lt_of_not_ge hnx, hh⟩)
          omega
        exact (Nat.lt_of_floor_lt hnupper).le
    rw [logarithmicWindowProfile_zero_of_outside hη hηhalf hδ hx hn0 hout, mul_zero]
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
theorem logarithmicWindowProfile_bad_card {η δ x : ℝ}
    (hη : 0 < η) (hηhalf : η < 1/2) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < x) :
    (((Ioc ⌊x⌋₊ ⌊x * Real.exp δ⌋₊).filter fun n : ℕ =>
      logarithmicWindowProfile η hη hηhalf
        ((Real.log x + δ - Real.log (n : ℝ)) / δ) ≠ 1).card : ℝ) ≤
          8 * η * δ * x + 2 := by
  let W := Ioc ⌊x⌋₊ ⌊x * Real.exp δ⌋₊
  let B := W.filter fun n : ℕ => logarithmicWindowProfile η hη hηhalf
    ((Real.log x + δ - Real.log (n : ℝ)) / δ) ≠ 1
  let L := Ioc ⌊x⌋₊ ⌊x * Real.exp (η * δ)⌋₊
  let U := Ioc ⌊x * Real.exp ((1 - η) * δ)⌋₊ ⌊x * Real.exp δ⌋₊
  have hsub : B ⊆ L ∪ U := by
    intro n hn
    obtain ⟨hnW, hnB⟩ := mem_filter.mp hn
    obtain ⟨hnlo, hnhi⟩ := mem_Ioc.mp hnW
    have hxn : x < (n : ℝ) := Nat.lt_of_floor_lt hnlo
    have hn0 : 0 < (n : ℝ) := hx.trans hxn
    by_cases hlo : (n : ℝ) ≤ x * Real.exp (η * δ)
    · exact mem_union_left U (mem_Ioc.mpr ⟨hnlo, Nat.le_floor hlo⟩)
    · by_cases hhi : x * Real.exp ((1 - η) * δ) < (n : ℝ)
      · exact mem_union_right L (mem_Ioc.mpr
          ⟨(Nat.floor_lt (mul_nonneg hx.le (Real.exp_pos _).le)).mpr hhi, hnhi⟩)
      · exact False.elim (hnB (logarithmicWindowProfile_one_of_inside
          hη hηhalf hδ hx hn0 (le_of_not_ge hlo) (le_of_not_gt hhi)))
  have hcard : (B.card : ℝ) ≤ (L.card : ℝ) + (U.card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le L U)
  exact hcard.trans (logarithmic_boundary_card hx.le hη.le (by linarith) hδ.le hδ1)
theorem logarithmicWindowAverage_mellinPacket_error (f : ArithmeticFunction ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {K N : ℕ} {η δ x : ℝ}
    (hη : 0 < η) (hηhalf : η < 1/2) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < x)
    (hK : K ≤ ⌊x⌋₊) (hN : ⌊x * Real.exp δ⌋₊ ≤ N) :
    ‖logarithmicWindowAverage f δ (Real.log x) -
      mellinPacket (Ioc K N) f
        (normalizedSchwartzScale (logarithmicWindowProfile η hη hηhalf) δ hδ)
        (Real.log x + δ)‖ ≤ 16 * η + 4 / (δ * x) := by
  let W := Ioc ⌊x⌋₊ ⌊x * Real.exp δ⌋₊
  let w := fun n : ℕ => logarithmicWindowProfile η hη hηhalf
    ((Real.log x + δ - Real.log (n : ℝ)) / δ)
  let B := W.filter fun n : ℕ => w n ≠ 1
  have hsum : (∑ n ∈ W, (f n / (n : ℂ) - (f n / (n : ℂ)) * w n)) =
      ∑ n ∈ B, (f n / (n : ℂ) - (f n / (n : ℂ)) * w n) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn hnB
    have hw : w n = 1 := by
      by_contra h
      exact hnB (mem_filter.mpr ⟨hn, h⟩)
    rw [hw, mul_one, sub_self]
  have hterm (n : ℕ) (hn : n ∈ B) :
      ‖f n / (n : ℂ) - (f n / (n : ℂ)) * w n‖ ≤ 2 / x := by
    have hxn : x < (n : ℝ) := Nat.lt_of_floor_lt (mem_Ioc.mp (mem_filter.mp hn).1).1
    have hn0 : 0 < (n : ℝ) := hx.trans hxn
    have hrecip : ‖f n / (n : ℂ)‖ ≤ 1 / x := by
      rw [norm_div, Complex.norm_natCast]
      exact (div_le_div_of_nonneg_right (hf n) hn0.le).trans
        (one_div_le_one_div_of_le hx hxn.le)
    have hw : ‖w n‖ ≤ 1 := logarithmicWindowProfile_norm_le _ _ _ _
    calc
      _ ≤ ‖f n / (n : ℂ)‖ + ‖(f n / (n : ℂ)) * w n‖ := norm_sub_le _ _
      _ ≤ 1 / x + (1 / x) * 1 := by
        rw [norm_mul]
        exact add_le_add hrecip (mul_le_mul hrecip hw (norm_nonneg _) (by positivity))
      _ = 2 / x := by ring
  have hnorm : ‖∑ n ∈ W, (f n / (n : ℂ) - (f n / (n : ℂ)) * w n)‖ ≤
      (B.card : ℝ) * (2 / x) := by
    rw [hsum]
    exact (norm_sum_le _ _).trans ((sum_le_sum hterm).trans_eq (by simp))
  have hcard : (B.card : ℝ) ≤ 8 * η * δ * x + 2 :=
    logarithmicWindowProfile_bad_card hη hηhalf hδ hδ1 hx
  rw [mellinPacket_logarithmicWindow_support f hη hηhalf hδ hx hK hN]
  unfold logarithmicWindowAverage
  rw [Real.exp_add, Real.exp_log hx, ← sub_div, ← sum_sub_distrib,
    norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  calc
    _ ≤ ((B.card : ℝ) * (2 / x)) / δ := div_le_div_of_nonneg_right hnorm hδ.le
    _ ≤ ((8 * η * δ * x + 2) * (2 / x)) / δ := by gcongr
    _ = 16 * η + 4 / (δ * x) := by field_simp; ring
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset PublishedInputs
theorem shortAverage_le_mellinPacket_of_support (f : ArithmeticFunction ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {K N : ℕ} {X H ε η x : ℝ}
    (hX : 0 < X) (hH : 1 ≤ H) (hHX : H ≤ X)
    (hη : 0 < η) (hηhalf : η < 1/2)
    (hx : x ∈ Set.Icc X ((1 + ε) * X))
    (hK : K ≤ ⌊X⌋₊) (hN : ⌊(1 + ε) * (X + H)⌋₊ ≤ N) :
    let δ := Real.log ((X + H) / X)
    let hδ := (logarithmic_window_width hX (by linarith : 0 < H)).1
    ‖complexShortAverage f H x‖ ≤
      ‖mellinPacket (Ioc K N) f
        (normalizedSchwartzScale (logarithmicWindowProfile η hη hηhalf) δ hδ)
        (Real.log x + δ)‖ +
      (3 * ε + 11 / H + H / X + 1 / X + 16 * η) := by
  dsimp only
  let δ := Real.log ((X + H) / X)
  have hH0 : 0 < H := by linarith
  obtain ⟨hδ, hδlo, hδhi⟩ := logarithmic_window_width hX hH0
  have hδ1 : δ ≤ 1 := hδhi.trans ((div_le_one hX).mpr hHX)
  have hx0 : 0 < x := hX.trans_le hx.1
  have htop : x * Real.exp δ ≤ (1 + ε) * (X + H) := by
    dsimp [δ]
    rw [Real.exp_log (div_pos (by linarith) hX)]
    calc
      _ ≤ ((1 + ε) * X) * ((X + H) / X) :=
        mul_le_mul_of_nonneg_right hx.2 (by positivity)
      _ = _ := by field_simp
  have happrox := logarithmicWindowAverage_mellinPacket_error f hf hη hηhalf hδ hδ1 hx0
    (hK.trans (Nat.floor_mono hx.1)) ((Nat.floor_mono htop).trans hN)
  have hwindow := shortAverage_le_fixed_logarithmic_window f hf hX hH hx
  have hlower : H ≤ 2 * δ * x := by
    have hbase := (div_le_iff₀ (show 0 < X + H by linarith)).mp hδlo
    have hdouble : δ * (X + H) ≤ 2 * δ * X := by nlinarith
    have hxmul := mul_le_mul_of_nonneg_left hx.1 hδ.le
    nlinarith
  have hendpoint : 4 / (δ * x) ≤ 8 / H := by
    apply (div_le_div_iff₀ (mul_pos hδ hx0) hH0).mpr
    nlinarith
  have htriangle := norm_add_le
    (logarithmicWindowAverage f δ (Real.log x) -
      mellinPacket (Ioc K N) f
        (normalizedSchwartzScale (logarithmicWindowProfile η hη hηhalf) δ hδ)
        (Real.log x + δ))
    (mellinPacket (Ioc K N) f
      (normalizedSchwartzScale (logarithmicWindowProfile η hη hηhalf) δ hδ)
      (Real.log x + δ))
  rw [sub_add_cancel] at htriangle
  change ‖complexShortAverage f H x‖ ≤ _
  change ‖complexShortAverage f H x‖ ≤
    ‖logarithmicWindowAverage f δ (Real.log x)‖ + _ at hwindow
  dsimp only [δ] at hendpoint htriangle hwindow
  simp only [div_eq_mul_inv] at hwindow hendpoint happrox htriangle ⊢
  linarith only [hwindow, hendpoint, happrox, htriangle]
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open MeasureTheory
open scoped SchwartzMap
theorem schwartz_logarithmic_energy_le (P : 𝓢(ℝ, ℂ)) {X Y : ℝ}
    (hX : 0 < X) (hXY : X ≤ Y) (δ : ℝ) :
    (∫ x in X..Y, ‖P (Real.log x + δ)‖ ^ 2) ≤
      Y * ∫ v : ℝ, ‖P v‖ ^ 2 := by
  let Q : ℝ → ℝ := fun v => ‖P (v + δ)‖ ^ 2
  have hQ : Continuous Q := (P.continuous.comp (continuous_id.add_const δ)).norm.pow 2
  have hlog : ContinuousOn Real.log (Set.uIcc X Y) := by
    rw [Set.uIcc_of_le hXY]
    intro x hx
    exact (Real.continuousAt_log (hX.trans_le hx.1).ne').continuousWithinAt
  have hinv : ContinuousOn (fun x : ℝ => x⁻¹) (Set.uIcc X Y) := by
    apply continuousOn_id.inv₀
    intro x hx
    rw [Set.uIcc_of_le hXY] at hx
    exact (hX.trans_le hx.1).ne'
  have hG : ContinuousOn (fun x => Q (Real.log x)) (Set.uIcc X Y) :=
    hQ.comp_continuousOn hlog
  have hchange : (∫ x in X..Y, Q (Real.log x) * x⁻¹) =
      ∫ v in Real.log X..Real.log Y, Q v := by
    apply intervalIntegral.integral_comp_mul_deriv (f := Real.log) (f' := fun x => x⁻¹) (g := Q)
    · intro x hx
      rw [Set.uIcc_of_le hXY] at hx
      exact Real.hasDerivAt_log (hX.trans_le hx.1).ne'
    · exact hinv
    · exact hQ
  have hbound : (∫ x in X..Y, Q (Real.log x)) ≤
      Y * ∫ v in Real.log X..Real.log Y, Q v := by
    rw [← hchange, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hXY hG.intervalIntegrable
      ((continuousOn_const.mul (hG.mul hinv)).intervalIntegrable)
    intro x hx
    have hx0 : 0 < x := hX.trans_le hx.1
    have hratio : 1 ≤ Y * x⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (one_le_div hx0).mpr hx.2
    have hq : 0 ≤ Q (Real.log x) := sq_nonneg _
    change Q (Real.log x) ≤ Y * (Q (Real.log x) * x⁻¹)
    nlinarith [mul_le_mul_of_nonneg_left hratio hq]
  have hI : Integrable Q := by
    have hp := (P.memLp 2 (by norm_num)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    exact hp.comp_add_right δ
  have hwhole : (∫ v in Real.log X..Real.log Y, Q v) ≤ ∫ v : ℝ, Q v := by
    rw [intervalIntegral.integral_of_le (Real.log_le_log hX hXY)]
    exact setIntegral_le_integral hI (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
  have heq : (∫ v : ℝ, Q v) = ∫ v : ℝ, ‖P v‖ ^ 2 :=
    integral_add_right_eq_self (fun v : ℝ => ‖P v‖ ^ 2) δ
  exact hbound.trans ((mul_le_mul_of_nonneg_left hwhole (hX.trans_le hXY).le).trans_eq
    (congrArg (Y * ·) heq))
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset MeasureTheory PublishedInputs
theorem shortAverage_block_energy_of_support (η : ℝ) (hη : 0 < η) (hηhalf : η < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ArithmeticFunction ℂ), (∀ n, ‖f n‖ ≤ 1) →
      ∀ (K N : ℕ) (X H ε : ℝ), 0 < X → 1 ≤ H → H ≤ X → 0 ≤ ε → ε ≤ 1 →
      K ≤ ⌊X⌋₊ → ⌊(1 + ε) * (X + H)⌋₊ ≤ N →
      ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      (∀ T : ℝ, 1 ≤ T →
        (∫ t in -T..T, ‖mellinPolynomial
          (Ioc K N) f t‖ ^ 2) ≤ A + B * T) →
      (1 / X) * (∫ x in X..(1 + ε) * X, ‖complexShortAverage f H x‖ ^ 2) ≤
        C * (A + B * X / H) +
          2 * ε * (3 * ε + 11 / H + H / X + 1 / X + 16 * η) ^ 2 := by
  obtain ⟨C, hC, hCbound⟩ :=
    mellinPacket_energy_of_spectral_bound (logarithmicWindowProfile η hη hηhalf)
  refine ⟨8 * C, by positivity, ?_⟩
  intro f hf K N X H ε hX hH hHX hε hε1 hK hN A B hA hB hspectral
  have hH0 : 0 < H := by linarith
  let δ := Real.log ((X + H) / X)
  have hwidth := logarithmic_window_width hX hH0
  have hδ : 0 < δ := hwidth.1
  have hδ1 : δ ≤ 1 := hwidth.2.2.trans ((div_le_one hX).mpr hHX)
  let Y := (1 + ε) * X
  have hXY : X ≤ Y := by dsimp [Y]; nlinarith
  have hY2 : Y ≤ 2 * X := by dsimp [Y]; nlinarith
  let P := mellinPacket (Ioc K N) f
    (normalizedSchwartzScale (logarithmicWindowProfile η hη hηhalf) δ hδ)
  let E := 3 * ε + 11 / H + H / X + 1 / X + 16 * η
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hP : (∫ v : ℝ, ‖P v‖ ^ 2) ≤ C * (A + B / δ) :=
    hCbound _ _ δ hδ hδ1 A B hA hB hspectral
  have hPnonneg : 0 ≤ ∫ v : ℝ, ‖P v‖ ^ 2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hlog : ContinuousOn (fun x => ‖P (Real.log x + δ)‖ ^ 2) (Set.uIcc X Y) := by
    rw [Set.uIcc_of_le hXY]
    intro x hx
    exact ((P.continuous.continuousAt.comp ((Real.continuousAt_log
      (hX.trans_le hx.1).ne').add_const δ)).norm.pow 2).continuousWithinAt
  have hpoint (x : ℝ) (hx : x ∈ Set.Icc X Y) :
      ‖complexShortAverage f H x‖ ^ 2 ≤ 2 * ‖P (Real.log x + δ)‖ ^ 2 + 2 * E ^ 2 := by
    have hh := shortAverage_le_mellinPacket_of_support f hf hX hH hHX hη hηhalf hx hK hN
    change ‖complexShortAverage f H x‖ ≤ ‖P (Real.log x + δ)‖ + E at hh
    have hn := norm_nonneg (complexShortAverage f H x)
    have hp := norm_nonneg (P (Real.log x + δ))
    nlinarith [sq_nonneg (‖P (Real.log x + δ)‖ - E)]
  have hshort : (∫ x in X..Y, ‖complexShortAverage f H x‖ ^ 2) ≤
      2 * Y * (C * (A + B / δ)) + 2 * (Y - X) * E ^ 2 := by
    calc
      _ ≤ ∫ x in X..Y, 2 * ‖P (Real.log x + δ)‖ ^ 2 + 2 * E ^ 2 :=
        intervalIntegral.integral_mono_on hXY (complexShortAverage_sq_integrable f hf hH0 X Y)
          ((hlog.const_mul 2).add continuousOn_const).intervalIntegrable hpoint
      _ = 2 * (∫ x in X..Y, ‖P (Real.log x + δ)‖ ^ 2) + 2 * (Y - X) * E ^ 2 := by
        rw [intervalIntegral.integral_add (hlog.const_mul 2).intervalIntegrable intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        ring
      _ ≤ 2 * (Y * ∫ v : ℝ, ‖P v‖ ^ 2) + 2 * (Y - X) * E ^ 2 := by
        gcongr
        exact schwartz_logarithmic_energy_le P hX hXY δ
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hP (show 0 ≤ 2 * Y by positivity)
        nlinarith only [hh]
  have hlow : H ≤ 2 * δ * X := by
    have hh := (div_le_iff₀ (show 0 < X + H by linarith)).mp hwidth.2.1
    have hmul := mul_le_mul_of_nonneg_left hHX hδ.le
    nlinarith
  have hBδ : B / δ ≤ 2 * (B * X / H) := by
    calc
      B / δ ≤ (2 * B * X) / H := by
        apply (div_le_div_iff₀ hδ hH0).mpr
        nlinarith [mul_le_mul_of_nonneg_left hlow hB]
      _ = _ := by ring
  have hbudget : 2 * Y * (C * (A + B / δ)) ≤ 8 * C * X * (A + B * X / H) := by
    have hsmall : 0 ≤ B * X / H := by positivity
    have hfirst : 2 * Y * (C * (A + B / δ)) ≤
        2 * (2 * X) * (C * (A + 2 * (B * X / H))) := by gcongr
    nlinarith [mul_nonneg (by positivity : 0 ≤ C * X) hA]
  have hscaled := mul_le_mul_of_nonneg_left (hshort.trans (add_le_add hbudget (le_refl (2 * (Y - X) * E ^ 2))))
    (show 0 ≤ 1 / X by positivity)
  have hright : (1 / X) * (8 * C * X * (A + B * X / H) + 2 * (Y - X) * E ^ 2) =
      8 * C * (A + B * X / H) + 2 * ε * E ^ 2 := by
    dsimp [Y]
    field_simp
    ring
  rw [hright] at hscaled
  exact hscaled
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset MeasureTheory PublishedInputs
theorem shortAverage_dyadic_energy (η : ℝ) (hη : 0 < η) (hηhalf : η < 1/2)
    (m : ℕ) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ArithmeticFunction ℂ), (∀ n, ‖f n‖ ≤ 1) →
      ∀ X H : ℝ, 0 < X → 1 ≤ H → H ≤ X → ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      (∀ T : ℝ, 1 ≤ T →
        (∫ t in -T..T, ‖mellinPolynomial (Ioc ⌊X⌋₊ ⌊4 * X⌋₊) f t‖ ^ 2) ≤ A + B * T) →
      (1 / X) * (∫ x in X..2 * X, ‖complexShortAverage f H x‖ ^ 2) ≤
        C * (A + B * X / H) +
          2 * (3 / (m : ℝ) + 11 / H + H / X + 1 / X + 16 * η) ^ 2 := by
  obtain ⟨C, hC, hblock⟩ := shortAverage_block_energy_of_support η hη hηhalf
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨4 * (m : ℝ) * C, by positivity, ?_⟩
  intro f hf X H hX hH hHX A B hA hB hspectral
  have hH0 : 0 < H := by linarith
  let a : ℕ → ℝ := fun j => X + (j : ℝ) * (X / m)
  let e : ℕ → ℝ := fun j => (X / m) / a j
  let E : ℝ := 3 / (m : ℝ) + 11 / H + H / X + 1 / X + 16 * η
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have ha0 : a 0 = X := by simp [a]
  have ham : a m = 2 * X := by dsimp [a]; field_simp; ring
  have ha (j : ℕ) (hj : j ≤ m) : a j ∈ Set.Icc X (2 * X) := by
    have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
    dsimp [a]
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · have hh := mul_le_mul_of_nonneg_right hj' (show 0 ≤ X / m by positivity)
      rw [mul_div_cancel₀ X hm0.ne'] at hh
      linarith
  have hap (j : ℕ) (hj : j ≤ m) : 0 < a j := hX.trans_le (ha j hj).1
  have he (j : ℕ) (hj : j ≤ m) : e j ∈ Set.Icc (0 : ℝ) (1 / (m : ℝ)) := by
    constructor
    · dsimp [e]; positivity
    · dsimp [e]
      apply (div_le_iff₀ (hap j hj)).mpr
      have hh := div_le_div_of_nonneg_right (ha j hj).1 hm0.le
      simpa only [one_div_mul_eq_div] using hh
  have hstep (j : ℕ) (hj : j ≤ m) : (1 + e j) * a j = a (j + 1) := by
    dsimp [e]
    rw [add_mul, one_mul, div_mul_cancel₀ _ (hap j hj).ne']
    simp only [a, Nat.cast_add, Nat.cast_one]
    ring
  have hcell (j : ℕ) (hj : j < m) :
      (∫ x in a j..a (j + 1), ‖complexShortAverage f H x‖ ^ 2) ≤
        2 * X * C * (A + 2 * (B * X / H)) + 2 * (X / m) * E ^ 2 := by
    have hjle := hj.le
    have hU := ha j hjle
    have hU0 := hap j hjle
    have he' := he j hjle
    have he1 : e j ≤ 1 := he'.2.trans ((one_div_le_one_div_of_le (by norm_num) hm1).trans_eq (one_div_one))
    have hHU : H ≤ a j := hHX.trans hU.1
    let Ej := 3 * e j + 11 / H + H / a j + 1 / a j + 16 * η
    have hEj0 : 0 ≤ Ej := by dsimp [Ej]; positivity
    have hEj : Ej ≤ E := by
      have h3 := mul_le_mul_of_nonneg_left he'.2 (by norm_num : (0 : ℝ) ≤ 3)
      have hratio := div_le_div_of_nonneg_left hH0.le hX hU.1
      have hinv := one_div_le_one_div_of_le hX hU.1
      dsimp [Ej, E]
      simp only [div_eq_mul_inv] at h3 hratio hinv ⊢
      linarith only [h3, hratio, hinv]
    have hupper : (1 + e j) * (a j + H) ≤ 4 * X := by
      have hh := (ha (j + 1) (by omega)).2
      have heH := mul_le_mul_of_nonneg_right he1 hH0.le
      have hstep' := hstep j hjle
      nlinarith
    have hb := hblock f hf ⌊X⌋₊ ⌊4 * X⌋₊ (a j) H (e j) hU0 hH hHU he'.1 he1
      (Nat.floor_mono hU.1) (Nat.floor_mono hupper) A B hA hB hspectral
    rw [hstep j hjle] at hb
    have hraw : (∫ x in a j..a (j + 1), ‖complexShortAverage f H x‖ ^ 2) ≤
        a j * (C * (A + B * a j / H) + 2 * e j * Ej ^ 2) := by
      have hh : (∫ x in a j..a (j + 1), ‖complexShortAverage f H x‖ ^ 2) / a j ≤
          C * (A + B * a j / H) + 2 * e j * Ej ^ 2 := by
        simpa only [one_div_mul_eq_div, Ej] using hb
      simpa only [mul_comm] using (div_le_iff₀ hU0).mp hh
    have hmain : a j * (C * (A + B * a j / H)) ≤
        2 * X * C * (A + 2 * (B * X / H)) := by
      have hr : B * a j / H ≤ 2 * (B * X / H) := by
        calc
          _ ≤ B * (2 * X) / H := by gcongr; exact hU.2
          _ = _ := by ring
      calc
        _ ≤ (2 * X) * (C * (A + 2 * (B * X / H))) := by gcongr; exact hU.2
        _ = _ := by ring
    have herr : a j * (2 * e j * Ej ^ 2) ≤ 2 * (X / m) * E ^ 2 := by
      have heq : a j * (2 * e j * Ej ^ 2) = 2 * (X / m) * Ej ^ 2 := by
        dsimp [e]
        field_simp
      rw [heq]
      gcongr
    calc
      _ ≤ a j * (C * (A + B * a j / H)) + a j * (2 * e j * Ej ^ 2) := by
        simpa only [mul_add] using hraw
      _ ≤ _ := add_le_add hmain herr
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals
    (a := a) (n := m) (fun j _ => complexShortAverage_sq_integrable f hf hH0 (a j) (a (j + 1)))
  rw [ha0, ham] at hsplit
  have hsum := sum_le_sum (fun j hj => hcell j (mem_range.mp hj))
  rw [hsplit, sum_const, nsmul_eq_mul, card_range] at hsum
  have hscale := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / X by positivity)
  have hright : (1 / X) * ((m : ℝ) *
      (2 * X * C * (A + 2 * (B * X / H)) + 2 * (X / m) * E ^ 2)) =
      2 * (m : ℝ) * C * (A + 2 * (B * X / H)) + 2 * E ^ 2 := by field_simp
  rw [hright] at hscale
  have hlast : 2 * (m : ℝ) * C * (A + 2 * (B * X / H)) ≤
      4 * (m : ℝ) * C * (A + B * X / H) := by
    nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) * C by positivity) hA]
  exact hscale.trans (add_le_add hlast le_rfl)
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman.PublishedInputs
open Finset Filter MeasureTheory Classical
theorem complexShortAverage_sq_integrable_any (f : ArithmeticFunction ℂ)
    {H : ℝ} (hH : 0 < H) (a b : ℝ) :
    IntervalIntegrable (fun z => ‖complexShortAverage f H z‖^2) volume a b := by
  let S := range (⌊max a b+H⌋₊+1)
  let K := (∑ n ∈ S, ‖f n‖)/H
  have hK : 0 ≤ K := div_nonneg (sum_nonneg (fun _ _ => norm_nonneg _)) hH.le
  refine (intervalIntegrable_const (c := K^2)).mono_fun'
    (((measurable_complexShortAverage f H).norm.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with z hz
  have hbnd : ‖complexShortAverage f H z‖ ≤ K := by
    rw [complexShortAverage,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hH]
    apply div_le_div_of_nonneg_right _ hH.le
    refine (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _))
    intro n hn
    apply mem_range.mpr
    exact Nat.lt_succ_of_le ((mem_Ioc.mp hn).2.trans (Nat.floor_mono (by linarith [hz.2])))
  simpa only [Real.norm_eq_abs,abs_pow,abs_norm,abs_of_nonneg hK] using
    pow_le_pow_left₀ (norm_nonneg _) hbnd 2
end JointDickman.PublishedInputs
end OAI
end

section
namespace OAI
namespace JointDickman
open Finset Complex
theorem angularMellinPolynomial_le_of_prefix_interval (a : ℕ → ℂ) {X Y T D t : ℝ}
    (hX : 0 < X) (hXY : X ≤ Y) (hY : Y ≤ 4*X) (hT : 0 ≤ T) (hD : 0 ≤ D) (ht : |t| ≤ T)
    (hprefix : ∀ u ∈ Set.Icc X Y, ‖∑ n ∈ Icc 0 ⌊u⌋₊, a n‖ ≤ D) :
    ‖angularMellinPolynomial (Ioc ⌊X⌋₊ ⌊Y⌋₊) a t‖ ≤
      (5 + 3 * T) * D / X := by
  let s : ℂ := 1 + (t : ℂ) * I
  let φ : ℝ → ℂ := fun u => (u : ℂ) ^ (-s)
  let φ' : ℝ → ℂ := fun u => (-s) * (u : ℂ) ^ (-(s + 1))
  have hs : s.re = 1 := by simp [s]
  have hs0 : s ≠ 0 := by intro hh; rw [hh] at hs; simp at hs
  have hsnorm : ‖s‖ ≤ 1 + T := by
    have hh := norm_add_le (1 : ℂ) ((t : ℂ) * I)
    simp only [norm_one, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hh
    exact hh.trans (by linarith)
  have hd (u : ℝ) (hu : u ∈ Set.Icc X Y) : HasDerivAt φ (φ' u) u := by
    have hu0 : 0 < u := hX.trans_le hu.1
    dsimp [φ, φ']
    rw [show -(s + 1) = -s - 1 by ring]
    exact hasDerivAt_ofReal_cpow_const hu0.ne' (neg_ne_zero.mpr hs0)
  have hc : ContinuousOn φ' (Set.Icc X Y) := by
    intro u hu
    exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
      (.inr (hX.trans_le hu.1).ne'))).continuousWithinAt
  have hv (u : ℝ) (hu : u ∈ Set.Icc X Y) : ‖φ u‖ ≤ 1 / X := by
    have hu0 : 0 < u := hX.trans_le hu.1
    dsimp [φ]
    rw [norm_cpow_eq_rpow_re_of_pos hu0, neg_re, hs]
    simpa only [Real.rpow_neg_one, one_div] using one_div_le_one_div_of_le hX hu.1
  have hv' (u : ℝ) (hu : u ∈ Set.Icc X Y) : ‖φ' u‖ ≤ (1 + T) / X ^ 2 := by
    have hu0 : 0 < u := hX.trans_le hu.1
    have hp : X ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hX.le hu.1 2
    dsimp [φ']
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hu0]
    have he : (-(s + 1)).re = (-2 : ℝ) := by norm_num [hs]
    rw [he]
    have hpow : u ^ (-2 : ℝ) = 1 / u ^ 2 := by
      rw [Real.rpow_neg hu0.le, Real.rpow_two, one_div]
    rw [hpow, one_div, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right hsnorm (sq_nonneg u)).trans
      (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hX) hp)
  have hb := complex_partial_summation_bound a φ φ' hX.le hXY hD
    (show 0 ≤ 1 / X by positivity) (show 0 ≤ (1 + T) / X ^ 2 by positivity)
    hd hc hv hv' hprefix
  rw [angularMellinPolynomial_cpow _ _ (by
    intro n hn
    exact (Nat.zero_le ⌊X⌋₊).trans_lt (mem_Ioc.mp hn).1)]
  change ‖∑ n ∈ Ioc ⌊X⌋₊ ⌊Y⌋₊, φ n * a n‖ ≤ _
  apply hb.trans
  calc
    _ ≤ D*(2*(1/X)+(1+T)/X^2*(4*X-X)) := by gcongr
    _ = _ := by field_simp; ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Finset MeasureTheory
theorem mellinPolynomial_consecutive (a : ℕ → ℂ) {K L N : ℕ}
    (hKL : K ≤ L) (hLN : L ≤ N) (t : ℝ) :
    mellinPolynomial (Ioc K N) a t =
      mellinPolynomial (Ioc K L) a t + mellinPolynomial (Ioc L N) a t := by
  simp only [mellinPolynomial_eq_angular]
  exact angularMellinPolynomial_consecutive a hKL hLN _
theorem norm_mellinPolynomial_interval_le (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    {K L : ℕ} (hK : 0 < K) (_hKL : K ≤ L) (t : ℝ) :
    ‖mellinPolynomial (Ioc K L) a t‖ ≤ (L - K : ℕ) / (K : ℝ) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  unfold mellinPolynomial
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _n ∈ Ioc K L, 1 / (K : ℝ) := by
      apply sum_le_sum
      intro n hn
      have hKn : K ≤ n := (mem_Ioc.mp hn).1.le
      have hnr : (0 : ℝ) < n := hKr.trans_le (by exact_mod_cast hKn)
      rw [norm_mul, norm_additivePhase, mul_one, norm_div, Complex.norm_natCast]
      exact (div_le_div_of_nonneg_right (ha n) hnr.le).trans
        (one_div_le_one_div_of_le hKr (by exact_mod_cast hKn))
    _ = _ := by simp [Nat.card_Ioc, div_eq_mul_inv]
theorem nat_floor_four_bounds {X : ℝ} (hX : 0 ≤ X) :
    4 * ⌊X⌋₊ ≤ ⌊4 * X⌋₊ ∧ ⌊4 * X⌋₊ ≤ 4 * ⌊X⌋₊ + 3 := by
  have hlo := Nat.floor_le hX
  have hhi := Nat.lt_floor_add_one X
  constructor
  · apply Nat.le_floor
    push_cast
    linarith
  · have hh : ⌊4 * X⌋₊ < 4 * ⌊X⌋₊ + 4 := by
      apply (Nat.floor_lt (by positivity : (0 : ℝ) ≤ 4 * X)).mpr
      push_cast
      linarith
    omega
theorem mellinPolynomial_real_cutoff_energy (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    {X A B : ℝ} (hX : 1 ≤ X)
    (hbound : ∀ T : ℝ, 1 ≤ T →
      (∫ t in -T..T, ‖mellinPolynomial (Ioc ⌊X⌋₊ (4 * ⌊X⌋₊)) a t‖ ^ 2) ≤ A + B * T) :
    ∀ T : ℝ, 1 ≤ T →
      (∫ t in -T..T, ‖mellinPolynomial (Ioc ⌊X⌋₊ ⌊4 * X⌋₊) a t‖ ^ 2) ≤
        2 * A + (2 * B + 3 / (⌊X⌋₊ : ℝ) ^ 2) * T := by
  let N := ⌊X⌋₊
  have hN : 0 < N := by
    change 0 < ⌊X⌋₊
    exact Nat.floor_pos.mpr hX
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hlo, hhi⟩ := nat_floor_four_bounds (show 0 ≤ X by linarith)
  have htail (t : ℝ) : ‖mellinPolynomial (Ioc (4 * N) ⌊4 * X⌋₊) a t‖ ≤ 3 / (4 * (N : ℝ)) := by
    have hh := norm_mellinPolynomial_interval_le a ha
      (show 0 < 4 * N by omega) hlo t
    have hdiff : ⌊4 * X⌋₊ - 4 * N ≤ 3 := by omega
    have hdiff' : ((⌊4 * X⌋₊ - 4 * N : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hdiff
    apply hh.trans
    push_cast
    exact div_le_div_of_nonneg_right hdiff' (by positivity)
  intro T hT
  have hpoint (t : ℝ) : ‖mellinPolynomial (Ioc N ⌊4 * X⌋₊) a t‖ ^ 2 ≤
      2 * ‖mellinPolynomial (Ioc N (4 * N)) a t‖ ^ 2 + 2 * (3 / (4 * (N : ℝ))) ^ 2 := by
    rw [mellinPolynomial_consecutive a (by omega : N ≤ 4 * N) hlo]
    have hh := norm_add_le (mellinPolynomial (Ioc N (4 * N)) a t)
      (mellinPolynomial (Ioc (4 * N) ⌊4 * X⌋₊) a t)
    have hb := htail t
    have hn := norm_nonneg (mellinPolynomial (Ioc N (4 * N)) a t)
    have ht := norm_nonneg (mellinPolynomial (Ioc (4 * N) ⌊4 * X⌋₊) a t)
    have hs := norm_nonneg (mellinPolynomial (Ioc N (4 * N)) a t +
      mellinPolynomial (Ioc (4 * N) ⌊4 * X⌋₊) a t)
    have he : 0 ≤ 3 / (4 * (N : ℝ)) := by positivity
    nlinarith [sq_nonneg (‖mellinPolynomial (Ioc N (4 * N)) a t‖ - 3 / (4 * (N : ℝ)))]
  have hI (L U : ℕ) : IntervalIntegrable
      (fun t => ‖mellinPolynomial (Ioc L U) a t‖ ^ 2) volume (-T) T :=
    ((continuous_mellinPolynomial _ _).norm.pow 2).intervalIntegrable _ _
  have hi := intervalIntegral.integral_mono (by linarith : -T ≤ T) (hI _ _)
    (((hI _ _).const_mul 2).add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_add ((hI _ _).const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hi
  simp only [smul_eq_mul] at hi
  have herr : (T - -T) * (2 * (3 / (4 * (N : ℝ))) ^ 2) ≤ 3 / (N : ℝ) ^ 2 * T := by
    field_simp
    nlinarith
  have hb := hbound T hT
  change (∫ t in -T..T, ‖mellinPolynomial (Ioc N (4 * N)) a t‖ ^ 2) ≤ A + B * T at hb
  change (∫ t in -T..T, ‖mellinPolynomial (Ioc N ⌊4 * X⌋₊) a t‖ ^ 2) ≤ _
  nlinarith
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset MeasureTheory PublishedInputs
theorem short_affine_budget {X H a b : ℝ} {N : ℕ}
    (hN : 1≤(N:ℝ)) (hXN : X≤2*N) (hH : 0<H) (_ha : 0≤a) (hb : 0≤b) :
    8*a+(8*b/(N:ℝ)+3/(N:ℝ)^2)*X/H ≤ 8*a+16*b/H+6/H := by
  have hn : (0:ℝ)<N := by linarith
  have h1 : X/(N:ℝ)≤2 := (div_le_iff₀ hn).mpr (by nlinarith only [hXN])
  have h2 : X/(N:ℝ)^2≤2 := (div_le_iff₀ (sq_pos_of_pos hn)).mpr (by
    nlinarith only [hXN,hN])
  have hb' := mul_le_mul_of_nonneg_left h1 (show 0≤8*b/H by positivity)
  have hc' := mul_le_mul_of_nonneg_left h2 (show 0≤3/H by positivity)
  linear_combination hb'+hc'
theorem shortAverage_of_dyadic_affine (η : ℝ) (hη : 0<η) (hηhalf : η<1/2)
    (m : ℕ) (hm : 0 < m) :
    ∃ C : ℝ, 0<C ∧ ∀ f : ArithmeticFunction ℂ, (∀ n, ‖f n‖≤1) →
      ∀ X H a b : ℝ, 2≤X → 1≤H → H^2≤X → 0≤a → 0≤b →
      (∀ (N : ℕ), N=⌊X⌋₊ ∨ N=2*⌊X⌋₊ → ∀ T : ℝ, 1≤T →
        (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2) ≤ a+b*T/N) →
      (1/X)*(∫ x in X..2*X, ‖complexShortAverage f H x‖^2) ≤
        C*(8*a+16*b/H+6/H)+2*(3/(m:ℝ)+13/H+16*η)^2 := by
  obtain ⟨C,hC,hshort⟩ := shortAverage_dyadic_energy η hη hηhalf m hm
  refine ⟨C,hC,?_⟩
  intro f hf X H a b hX hH hHX ha hb hspec
  let N := ⌊X⌋₊
  have hXp : 0<X := by linarith
  have hHp : 0<H := by linarith
  have hNnat : 1≤N := (Nat.le_floor_iff hXp.le).mpr (by simp only [Nat.cast_one]; linarith)
  have hN : 1≤(N:ℝ) := by exact_mod_cast hNnat
  have hNp : (0:ℝ)<N := by linarith
  have hXN : X≤2*N := by
    have hh := Nat.lt_floor_add_one X
    change X<(N:ℝ)+1 at hh
    linarith
  have hNX : H≤X := by nlinarith only [hH,hHX]
  have htwo := mellinPolynomial_two_dyadic_energy f N ha (by positivity : 0≤b/(N:ℝ))
    (by intro T hT; convert hspec N (Or.inl rfl) T hT using 1; ring)
    (by
      intro T hT
      have hh := hspec (2*N) (Or.inr rfl) T hT
      rw [show 2*(2*N)=4*N by omega] at hh
      have hn2 : (N:ℝ)≤((2*N:ℕ):ℝ) := by push_cast; linarith
      have hbT : 0≤b*T := by positivity
      apply hh.trans
      have hd := div_le_div_of_nonneg_left hbT hNp hn2
      convert add_le_add_left hd a using 1 <;> ring)
  have hfull := mellinPolynomial_real_cutoff_energy f hf (by linarith : 1≤X) htwo
  have hi := hshort f hf X H hXp hH hNX
    (8*a) (8*b/(N:ℝ)+3/(N:ℝ)^2) (by positivity) (by positivity) (by
      intro T hT
      convert hfull T hT using 1; ring)
  have hbgt := short_affine_budget hN hXN hHp ha hb
  have hHratio : H/X≤1/H := by
    apply (div_le_div_iff₀ hXp hHp).mpr
    nlinarith only [hHX]
  have hXinv : 1/X≤1/H := one_div_le_one_div_of_le hHp hNX
  have hsmooth : 2*(3/(m:ℝ)+11/H+H/X+1/X+16*η)^2 ≤
      2*(3/(m:ℝ)+13/H+16*η)^2 := by
    have hsum : 3/(m:ℝ)+11/H+H/X+1/X+16*η ≤ 3/(m:ℝ)+13/H+16*η := by
      linear_combination hHratio+hXinv
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum 2) (by norm_num)
  exact hi.trans (add_le_add (mul_le_mul_of_nonneg_left hbgt hC.le) hsmooth)
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory PublishedInputs
open scoped Topology
theorem exists_mellin_smoothing_parameters {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ ∃ m : ℕ, 0 < m ∧
      2 * (3 / (m : ℝ) + 16 * η) ^ 2 < ε := by
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 3) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hi := tendsto_inv_atTop_zero.comp hden
  have ht : Tendsto (fun n : ℕ => 2 * (19 / ((n : ℝ) + 3)) ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero, zero_pow (by norm_num : 2 ≠ 0)] using
      ((hi.const_mul 19).pow 2).const_mul 2
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨1 / ((n : ℝ) + 3), by positivity, ?_, n + 3, by omega, ?_⟩
  · apply (div_lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3) (by norm_num : (0 : ℝ) < 2)).mpr
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  · convert hn using 1
    push_cast
    ring
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology
theorem complexShortAverage_integer_cell (f : ArithmeticFunction ℂ) (H u : ℕ)
    {z : ℝ} (hz : (u : ℝ) < z ∧ z < (u : ℝ)+1) :
    complexShortAverage f H z = complexShortAverage f H u := by
  have hz0 : 0 ≤ z := (Nat.cast_nonneg u).trans hz.1.le
  have hf : ⌊z⌋₊ = u := (Nat.floor_eq_iff hz0).mpr ⟨hz.1.le,hz.2⟩
  have hfH : ⌊z+(H : ℝ)⌋₊ = u+H := by rw [Nat.floor_add_natCast hz0,hf]
  simp only [complexShortAverage,hf,hfH,Nat.floor_natCast,← Nat.cast_add]
theorem complexShortAverage_cell_integral (f : ArithmeticFunction ℂ) (H u : ℕ) :
    (∫ z in (u : ℝ)..(u+1 : ℕ), ‖complexShortAverage f H z‖^2) =
      ‖complexShortAverage f H u‖^2 := by
  calc
    _ = ∫ _z in (u : ℝ)..(u+1 : ℕ), ‖complexShortAverage f H u‖^2 := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_cast; omega)
      intro z hz
      exact congrArg (fun w : ℂ => ‖w‖^2)
        (complexShortAverage_integer_cell f H u (z := z) (by simpa using hz))
    _ = _ := by simp
theorem complexShortAverage_discrete_energy (f : ArithmeticFunction ℂ) {H : ℕ}
    (hH : 0 < H) (a b : ℕ) (hab : a ≤ b) :
    (∑ u ∈ Ico a b, ‖complexShortAverage f H u‖^2) =
      ∫ z in (a : ℝ)..(b : ℝ), ‖complexShortAverage f H z‖^2 := by
  have h := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := fun u : ℕ => (u : ℝ))
    (f := fun z => ‖complexShortAverage f (H : ℝ) z‖^2) (μ := volume) hab
    (fun u _ => by
      simpa only [Nat.cast_add,Nat.cast_one] using
        complexShortAverage_sq_integrable_any f (H := (H : ℝ)) (by exact_mod_cast hH) u (u+1))
  simpa only [complexShortAverage_cell_integral] using h
end JointDickman
end OAI
end
