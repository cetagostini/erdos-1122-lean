/-
Apache-2.0 (see ../../LICENSES/Apache-2.0.txt). Adapted for Lean 4.37.1 from
CGandGameEngineLearner/goldbach-proofs@99902c2bc14b6f097f42b8fc63f0ecc4a78bc697,
lean/Conjectures/Erdos/P1201.lean by kingsznhone, lines 17737–17752, 29357–30820.
Extracted sections, module boundaries and local API repairs for Erdős #1122.

Adapted under Apache-2.0 from OpenAI math revision
3344da59991ed94f9ba711217b29c1d760badfa6,
PrimeNumberTheoremAnd MertensClassical, and Chojecki 2026.
-/
module

public import Erdos1122.Intervals.LocalCorrection
public import Erdos1122.Intervals.MellinTransform

@[expose] public section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open scoped Topology

section
namespace OAI
namespace JointDickman.PublishedInputs
open Filter MeasureTheory
open scoped Topology
noncomputable def distanceError (M : ℝ) : ℝ := (1 + M) * Real.exp (-M)
theorem tendsto_distanceError : Tendsto distanceError atTop (𝓝 0) := by
  change Tendsto (fun M : ℝ => (1 + M) * Real.exp (-M)) atTop (𝓝 0)
  have hzero : Tendsto (fun M : ℝ => Real.exp (-M)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have hone : Tendsto (fun M : ℝ => M * Real.exp (-M)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  simpa [distanceError, add_mul] using hzero.add hone
end JointDickman.PublishedInputs
end OAI
end

section
namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
open scoped Classical ComplexConjugate
theorem count_mask_distance_zero_le (F : ℕ → ℂ) (hF : OneBounded F)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {u : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (N : ℕ) :
    squaredDistance (mrtCountMaskedCoefficient F P u) (mrtArchimedeanTwist 0) N ≤
      squaredDistance F (mrtArchimedeanTwist 0) N + ∑ p ∈ P, 1/(p:ℝ) := by
  have hpoint (p : ℕ) (hp : p ∈ primesUpTo N) :
      (1-(mrtCountMaskedCoefficient F P u p * conj (mrtArchimedeanTwist 0 p)).re)/(p:ℝ) ≤
      (1-(F p * conj (mrtArchimedeanTwist 0 p)).re)/(p:ℝ) +
        (if p ∈ P then 1/(p:ℝ) else 0) := by
    have hprime := (mem_filter.mp hp).2
    simp only [mrtArchimedeanTwist, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
      map_one, mul_one, mrtCountMaskedCoefficient, mrtCountMask_prime P hP u hprime]
    by_cases hpP : p ∈ P
    · simp only [hpP, ite_true, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
      have hr := (Complex.re_le_norm (F p)).trans (hF p hprime.pos)
      have hm := mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hr)
      nlinarith
    · simp only [hpP, ite_false, Complex.ofReal_one, mul_one, add_zero, le_refl]
  have hs := sum_le_sum hpoint
  simp only [sum_add_distrib] at hs
  change squaredDistance (mrtCountMaskedCoefficient F P u) (mrtArchimedeanTwist 0) N ≤
    squaredDistance F (mrtArchimedeanTwist 0) N + _ at hs
  apply hs.trans
  apply add_le_add le_rfl
  calc
    (∑ p ∈ primesUpTo N, if p ∈ P then 1/(p:ℝ) else 0) =
        ∑ p ∈ (primesUpTo N) ∩ P, 1/(p:ℝ) := by
      rw [sum_ite_mem]
    _ ≤ ∑ p ∈ P, 1/(p:ℝ) := sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun p _ _ => by positivity)
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology ComplexConjugate
theorem halasz_phase_factor_decay (t x : ℝ) :
    ‖halaszPowerPhase t x / (1+(-t:ℂ)*Complex.I)‖ ≤ 2/(1+|t|) := by
  have h1 : 1 ≤ ‖(1:ℂ)+(-t:ℂ)*Complex.I‖ := by
    simpa [Complex.mul_re] using Complex.re_le_norm ((1:ℂ)+(-t:ℂ)*Complex.I)
  have ht : |t| ≤ ‖(1:ℂ)+(-t:ℂ)*Complex.I‖ := by
    simpa [Complex.mul_im] using Complex.abs_im_le_norm ((1:ℂ)+(-t:ℂ)*Complex.I)
  rw [norm_div, halasz_power_phase_norm]
  apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
  linarith
theorem halasz_phase_mean_norm (F : ℕ → ℂ) (hF : OneBounded F) (t : ℝ) (N : ℕ) :
    ‖halaszPhaseMean F t N‖ ≤ N := by
  unfold halaszPhaseMean
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖F n * halaszPowerPhase t n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc 1 N, (1:ℝ) := by
      apply sum_le_sum
      intro n hn
      simpa only [norm_mul, halasz_power_phase_norm, mul_one] using hF n (mem_Icc.mp hn).1
    _ = _ := by simp
theorem near_zero_masked_mean : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ F : ℕ → ℂ,
      F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p:ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      squaredDistance F (mrtArchimedeanTwist 0) N ≤ Real.log (Real.log N)/8 →
      ∀ t : ℝ, |t| ≤ (Real.log N)^((1:ℝ)/16) →
      ‖halaszPhaseMean (mrtMissingCoefficient F Q) t N‖ ≤
        (2/(1+|t|)+C*(Real.log N)^(-(1:ℝ)/16))*N := by
  let C := 36*(halaszPrimePowerLogConstant+1)*Real.exp 8
  have hC : 0 < C := by dsimp [C, halaszPrimePowerLogConstant]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [halasz_near_renormalization] with N hN
  intro F hF1 hFm hFb Q hQ hcut hdist t ht
  have hh := hN F hF1 hFm hFb Q hQ hcut 0 hdist t ht
  have hzero : halaszTwistedFunction (mrtMissingCoefficient F Q) 0 =
      mrtMissingCoefficient F Q := by
    funext n
    simp only [halaszTwistedFunction, mrtArchimedeanTwist, zero_mul,
      Complex.ofReal_zero, Complex.exp_zero, map_one, mul_one]
  dsimp only at hh
  rw [hzero] at hh
  have hm := halasz_phase_mean_norm (mrtMissingCoefficient F Q)
    (mrtMissingCoefficient_oneBounded F hFb Q) 0 N
  have hmain : ‖(halaszPowerPhase t N/(1+(-t:ℂ)*Complex.I))*
      halaszPhaseMean (mrtMissingCoefficient F Q) 0 N‖ ≤ 2/(1+|t|)*N := by
    rw [norm_mul]
    exact mul_le_mul (halasz_phase_factor_decay t N) hm (norm_nonneg _) (by positivity)
  have hnorm := norm_sub_le_norm_sub_add_norm_sub
    (halaszPhaseMean (mrtMissingCoefficient F Q) t N)
    ((halaszPowerPhase t N/(1+(-t:ℂ)*Complex.I))*
      halaszPhaseMean (mrtMissingCoefficient F Q) 0 N) 0
  simp only [sub_zero] at hnorm
  change ‖halaszPhaseMean (mrtMissingCoefficient F Q) t N - _‖ ≤
    C*N*(Real.log N)^(-(1:ℝ)/16) at hh
  nlinarith
theorem near_zero_count_prefix : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ F : ℕ → ℂ,
      F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ Q P : Finset ℕ, (∀ p ∈ Q, p.Prime) → (∀ p ∈ P, p.Prime) →
      (∀ p ∈ Q, (p:ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      squaredDistance F (mrtArchimedeanTwist 0) N +
        (∑ p ∈ P, 1/(p:ℝ)) ≤ Real.log (Real.log N)/8 →
      ∀ t : ℝ, |t| ≤ (Real.log N)^((1:ℝ)/16) →
      ‖∑ n ∈ Icc 1 N,
        (mrtMissingCoefficient F Q n * conj (mrtArchimedeanTwist t n))/
          ((finitePrimeDivisorCount P n:ℂ)+1)‖ ≤
        (2/(1+|t|)+C*(Real.log N)^(-(1:ℝ)/16))*N := by
  obtain ⟨C,hC,hmean⟩ := near_zero_masked_mean
  refine ⟨C,hC,?_⟩
  filter_upwards [hmean] with N hN
  intro F hF1 hFm hFb Q P hQ hP hcut hdist t ht
  apply mrt_reciprocal_count_polynomial_bound (Icc 1 N) P
    (fun n => mrtMissingCoefficient F Q n * conj (mrtArchimedeanTwist t n))
  intro u hu hu1
  let G := mrtCountMaskedCoefficient F P u
  have hG1 : G 1 = 1 := by
    simp only [G,mrtCountMaskedCoefficient,hF1,mrtCountMask_one P hP,Complex.ofReal_one,mul_one]
  have hGm : Multiplicative G := hFm.mrtCountMaskedCoefficient P hP u
  have hGb : OneBounded G := hFb.mrtCountMaskedCoefficient P hu hu1
  have hd : squaredDistance G (mrtArchimedeanTwist 0) N ≤ Real.log (Real.log N)/8 :=
    (count_mask_distance_zero_le F hFb P hP hu hu1 N).trans hdist
  have hh := hN G hG1 hGm hGb Q hQ hcut hd t ht
  convert hh using 1
  congr 1
  apply sum_congr rfl
  intro n _
  simp only [G, mrtCountMaskedCoefficient, mrtMissingCoefficient,
    halaszPowerPhase, mrtArchimedeanTwist, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul]
  ring
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
noncomputable def primePresence (P : Finset ℕ) (z : ℕ → ℂ) (n : ℕ) : ℂ := by
  classical
  exact ∏ p ∈ P, if p ∣ n then z p else 1
theorem primePresence_expansion (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℕ → ℂ) (n : ℕ) :
    primePresence P z n = ∑ D ∈ P.powerset,
      if (∏ p ∈ D, p) ∣ n then ∏ p ∈ D, (z p-1) else 0 := by
  classical
  have he (p : ℕ) : (if p ∣ n then z p else 1) =
      1 + (if p ∣ n then z p-1 else 0) := by split_ifs <;> simp
  simp_rw [primePresence,he]
  rw [prod_one_add]
  apply sum_congr rfl
  intro D hD
  rw [prod_ite_zero]
  simp only [primeProduct_dvd_iff D (fun p hp => hP p (mem_powerset.mp hD hp))]
theorem sum_Icc_dvd_reindex {M : Type*} [AddCommMonoid M]
    {d : ℕ} (hd : 0 < d) (N : ℕ) (F : ℕ → M) :
    (∑ n ∈ Icc 1 N, if d ∣ n then F n else 0) =
      ∑ m ∈ Icc 1 (N/d), F (d*m) := by
  classical
  rw [← sum_filter]
  apply sum_bij (fun n _ => n/d)
  · intro n hn
    obtain ⟨hn,hdn⟩ := mem_filter.mp hn
    have hp : 0 < n := (mem_Icc.mp hn).1
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hdn) hd,
      Nat.div_le_div_right (mem_Icc.mp hn).2⟩
  · intro n hn m hm he
    have hdn := (mem_filter.mp hn).2
    have hdm := (mem_filter.mp hm).2
    simpa only [Nat.mul_div_cancel' hdn,Nat.mul_div_cancel' hdm] using congrArg (d*·) he
  · intro m hm
    obtain ⟨hm1,hmN⟩ := mem_Icc.mp hm
    refine ⟨d*m,mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith,
      by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd).mp hmN⟩,
      dvd_mul_right d m⟩,Nat.mul_div_cancel_left m hd⟩
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]
theorem primePresence_phase_expansion (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℕ → ℂ) (t : ℝ) (N : ℕ) :
    halaszPhaseMean (primePresence P z) t N =
      ∑ D ∈ boundedPrimeSubsets P N,
        (∏ p ∈ D, (z p-1))*halaszPowerPhase t (∏ p ∈ D, (p:ℝ))*
          ∑ m ∈ Icc 1 (N/(∏ p ∈ D, p)), halaszPowerPhase t m := by
  classical
  have he : halaszPhaseMean (primePresence P z) t N =
      ∑ D ∈ P.powerset,
        (∏ p ∈ D, (z p-1))*halaszPowerPhase t (∏ p ∈ D, (p:ℝ))*
          ∑ m ∈ Icc 1 (N/(∏ p ∈ D, p)), halaszPowerPhase t m := by
    simp only [halaszPhaseMean,primePresence_expansion P hP z,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro D hD
    have hd : 0 < ∏ p ∈ D, p := prod_pos (fun p hp => (hP p (mem_powerset.mp hD hp)).pos)
    have hi : (∑ n ∈ Icc 1 N,
        (if (∏ p ∈ D, p) ∣ n then ∏ p ∈ D, (z p-1) else 0)*halaszPowerPhase t n) =
        ∑ n ∈ Icc 1 N, if (∏ p ∈ D, p) ∣ n then
          (∏ p ∈ D, (z p-1))*halaszPowerPhase t n else 0 := by
      apply sum_congr rfl
      intro n _
      split_ifs <;> simp
    rw [hi,sum_Icc_dvd_reindex hd,mul_sum]
    apply sum_congr rfl
    intro m hm
    rw [Nat.cast_mul,halasz_power_phase_mul t _ _ (by exact_mod_cast hd)
      (by exact_mod_cast (mem_Icc.mp hm).1),Nat.cast_prod,mul_assoc]
  rw [he]
  symm
  apply sum_subset (filter_subset _ _)
  intro D hDP hD
  have hd : N < ∏ p ∈ D, p := by
    exact lt_of_not_ge (fun h => hD (mem_filter.mpr ⟨hDP,h⟩))
  simp only [Nat.div_eq_of_lt hd,show Icc 1 (0:ℕ) = ∅ by decide,sum_empty,mul_zero]
theorem power_phase_sum_bound (t : ℝ) (x : ℝ) (hx : 0 ≤ x) :
    ‖∑ m ∈ Icc 1 ⌊x⌋₊, halaszPowerPhase t m‖ ≤
      2*x/(1+|t|)+9*(1+|t|) := by
  have he := halasz_power_phase_sum_real t x hx
  have hm : ‖(x:ℂ)*halaszPowerPhase t x/(1+(-t:ℂ)*Complex.I)‖ ≤ 2*x/(1+|t|) := by
    rw [mul_div_assoc,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
    calc
      _ ≤ x*(2/(1+|t|)) := mul_le_mul_of_nonneg_left (halasz_phase_factor_decay t x) hx
      _ = _ := by ring
  exact (norm_le_norm_sub_add _ _).trans
    ((add_le_add he hm).trans_eq (add_comm _ _))
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
theorem prime_reciprocal_interval_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ L U R : ℝ, 2 ≤ L → L ≤ U → 1 ≤ R → U ≤ R*L →
      (∑ p ∈ largePrimeSet U L, 1/(p:ℝ)) ≤ (Real.log R+C)/Real.log L := by
  obtain ⟨M,C,hC,hM⟩ := primeReciprocalMertensInput
  refine ⟨2*C,by positivity,?_⟩
  intro L U R hL hLU hR hU
  have hL0 : 0 < L := by linarith
  have hU0 : 0 < U := hL0.trans_le hLU
  have hR0 : 0 < R := by linarith
  have hl : 0 < Real.log L := Real.log_pos (by linarith)
  have hu : 0 < Real.log U := Real.log_pos (by linarith)
  have hlu : Real.log L ≤ Real.log U := Real.log_le_log hL0 hLU
  have hmL := hM L hL
  have hmU := hM U (hL.trans hLU)
  simp only [← primesLE_eq_filter] at hmL hmU
  change |primeReciprocalSum L-Real.log (Real.log L)-M| ≤ C/Real.log L at hmL
  change |primeReciprocalSum U-Real.log (Real.log U)-M| ≤ C/Real.log U at hmU
  have herror : C/Real.log U ≤ C/Real.log L := div_le_div_of_nonneg_left hC hl hlu
  have hlog : Real.log (Real.log U)-Real.log (Real.log L) ≤ Real.log R/Real.log L := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu hl)
    rw [Real.log_div hu.ne' hl.ne'] at h1
    have h2 := Real.log_le_log hU0 hU
    rw [Real.log_mul hR0.ne' hL0.ne'] at h2
    have h3 : Real.log U/Real.log L-1 ≤ Real.log R/Real.log L := by
      calc
        _ = (Real.log U-Real.log L)/Real.log L := by field_simp
        _ ≤ Real.log R/Real.log L := div_le_div_of_nonneg_right (by linarith) hl.le
    exact h1.trans h3
  rw [largePrimeSet_reciprocal_eq hL0.le hLU]
  have hLo := (abs_le.mp hmL).1
  have hHi := (abs_le.mp hmU).2
  calc
    _ ≤ (Real.log (Real.log U)-Real.log (Real.log L))+2*C/Real.log L := by
      have he : 2*C/Real.log L = C/Real.log L+C/Real.log L := by ring
      rw [he]
      linarith
    _ ≤ Real.log R/Real.log L+2*C/Real.log L := add_le_add hlog le_rfl
    _ = _ := by ring
theorem prime_reciprocal_interval_subset : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Finset ℕ) (L U R : ℝ), 2 ≤ L → 1 ≤ R → U ≤ R*L →
      (∀ p ∈ P, p.Prime ∧ L < (p:ℝ) ∧ (p:ℝ) ≤ U) →
      (∑ p ∈ P, 1/(p:ℝ)) ≤ (Real.log R+C)/Real.log L := by
  obtain ⟨C,hC,hbound⟩ := prime_reciprocal_interval_bound
  refine ⟨C,hC,?_⟩
  intro P L U R hL hR hU hP
  by_cases hLU : L ≤ U
  · apply le_trans (b := ∑ p ∈ largePrimeSet U L, 1/(p:ℝ))
    · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro p hp
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨Nat.le_floor (hP p hp).2.2,(hP p hp).1⟩,(hP p hp).2.1⟩
    · exact hbound L U R hL hLU hR hU
  · have he : P = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro p hp
      exact hLU (le_trans (hP p hp).2.1.le (hP p hp).2.2))
    rw [he,sum_empty]
    exact div_nonneg (add_nonneg (Real.log_nonneg hR) hC) (Real.log_nonneg (by linarith))
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
theorem prime_reciprocal_product_fiber : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Finset ℕ) (y Y N r : ℝ), 2 ≤ y → 0 < Y → Y ≤ N → 0 < r →
      (∀ p ∈ P, p.Prime ∧ y < (p:ℝ)) →
      (∑ p ∈ P.filter (fun p : ℕ => Y < r*(p:ℝ) ∧ r*(p:ℝ) ≤ N), 1/(p:ℝ)) ≤
        (Real.log (N/Y)+C)/Real.log y := by
  classical
  obtain ⟨C,hC,hbound⟩ := prime_reciprocal_interval_subset
  refine ⟨C,hC,?_⟩
  intro P y Y N r hy hY hYN hr hP
  have hN : 0 < N := hY.trans_le hYN
  have hR : 1 ≤ N/Y := (le_div_iff₀ hY).mpr (by simpa using hYN)
  have hL : 2 ≤ max y (Y/r) := hy.trans (le_max_left _ _)
  have hU : N/r ≤ (N/Y)*max y (Y/r) := by
    calc
      N/r = (N/Y)*(Y/r) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hN.le hY.le)
  have hb := hbound (P.filter (fun p : ℕ => Y < r*(p:ℝ) ∧ r*(p:ℝ) ≤ N))
    (max y (Y/r)) (N/r) (N/Y) hL hR hU (by
      intro p hp
      obtain ⟨hp,hlo,hhi⟩ := mem_filter.mp hp
      refine ⟨(hP p hp).1,max_lt (hP p hp).2 ?_,?_⟩
      · exact (div_lt_iff₀ hr).mpr (by simpa [mul_comm] using hlo)
      · exact (le_div_iff₀ hr).mpr (by simpa [mul_comm] using hhi))
  apply hb.trans
  exact div_le_div_of_nonneg_left (add_nonneg (Real.log_nonneg hR) hC)
    (Real.log_pos (by linarith))
    (Real.log_le_log (by linarith) (le_max_left _ _))
noncomputable def reciprocalPrimeTupleTail (P : Finset ℕ) (h : ℕ) (Y N : ℝ) : ℝ := by
  classical
  exact ∑ v ∈ (Fintype.piFinset (fun _ : Fin h => P)).filter
    (fun v => Y < ∏ i, (v i:ℝ) ∧ (∏ i, (v i:ℝ)) ≤ N), 1/(∏ i, (v i:ℝ))
theorem reciprocalPrimeTupleTail_fibers (P : Finset ℕ) (h : ℕ) (Y N : ℝ) :
    reciprocalPrimeTupleTail P (h+1) Y N =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin h => P),
        (1/(∏ i, (v i:ℝ))) *
          ∑ p ∈ P.filter (fun p : ℕ => Y < (∏ i, (v i:ℝ))*(p:ℝ) ∧
            (∏ i, (v i:ℝ))*(p:ℝ) ≤ N), 1/(p:ℝ) := by
  classical
  have he := filter_piFinset_eq_map_consEquiv
    (fun _ : Fin (h+1) => P) (fun _ => True)
  simp only [filter_true] at he
  rw [reciprocalPrimeTupleTail,sum_filter,he,sum_map,sum_product,sum_comm]
  apply sum_congr rfl
  intro v _
  rw [mul_sum,sum_filter]
  apply sum_congr rfl
  intro p _
  simp only [Function.Embedding.coeFn_mk, Fin.consEquiv_apply,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [mul_comm (p:ℝ)]
  split_ifs <;> simp [div_mul_eq_div_mul_one_div, mul_comm]
theorem reciprocalPrimeTupleTail_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Finset ℕ) (h : ℕ) (y Y N : ℝ), 2 ≤ y → 0 < Y → Y ≤ N →
      (∀ p ∈ P, p.Prime ∧ y < (p:ℝ)) →
      reciprocalPrimeTupleTail P (h+1) Y N ≤
        ((Real.log (N/Y)+C)/Real.log y)*(∑ p ∈ P, 1/(p:ℝ))^h := by
  classical
  obtain ⟨C,hC,hbound⟩ := prime_reciprocal_product_fiber
  refine ⟨C,hC,?_⟩
  intro P h y Y N hy hY hYN hP
  rw [reciprocalPrimeTupleTail_fibers]
  calc
    _ ≤ ∑ v ∈ Fintype.piFinset (fun _ : Fin h => P),
        (1/(∏ i, (v i:ℝ))) * ((Real.log (N/Y)+C)/Real.log y) := by
      apply sum_le_sum
      intro v hv
      have hprod : 0 < ∏ i, (v i:ℝ) := prod_pos (fun i _ => by
        have := (hP (v i) (Fintype.mem_piFinset.mp hv i)).2
        linarith)
      exact mul_le_mul_of_nonneg_left (hbound P y Y N _ hy hY hYN hprod hP)
        (by positivity)
    _ = _ := by
      rw [← sum_mul, sum_pow']
      have he : (∑ v ∈ Fintype.piFinset (fun _ : Fin h => P), 1/(∏ i, (v i:ℝ))) =
          ∑ v ∈ Fintype.piFinset (fun _ : Fin h => P), ∏ i, 1/(v i:ℝ) := by
        apply sum_congr rfl
        intro v _
        simp only [one_div,prod_inv_distrib]
      rw [he,mul_comm]
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
noncomputable def primeSubsetTail (P : Finset ℕ) (Y N : ℝ) : ℝ := by
  classical
  exact ∑ D ∈ P.powerset.filter
    (fun D : Finset ℕ => Y < (∏ p ∈ D, (p:ℝ)) ∧ (∏ p ∈ D, (p:ℝ)) ≤ N),
      1/(∏ p ∈ D, (p:ℝ))
theorem primeSubsetTail_degree_le (P : Finset ℕ) (h : ℕ) (Y N : ℝ) :
    (∑ D ∈ P.powersetCard h,
      if Y < (∏ p ∈ D, (p:ℝ)) ∧ (∏ p ∈ D, (p:ℝ)) ≤ N
      then 1/(∏ p ∈ D, (p:ℝ)) else 0) ≤ reciprocalPrimeTupleTail P h Y N := by
  classical
  rw [sum_powersetCard_eq_ordered_tuples,reciprocalPrimeTupleTail,sum_filter]
  calc
    _ = ∑ v ∈ orderedPrimeTuples P h,
        if Y < (∏ i, (v i:ℝ)) ∧ (∏ i, (v i:ℝ)) ≤ N
        then 1/(∏ i, (v i:ℝ)) else 0 := by
      apply sum_congr rfl
      intro v hv
      rw [ordered_tuple_prod (orderedPrimeTuples_mem.mp hv).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
      intro v _ _
      split_ifs <;> positivity)
theorem primeSubsetTail_sum_degree (P : Finset ℕ) (J : ℕ) (Y N : ℝ)
    (hcard : ∀ D ∈ P.powerset, (∏ p ∈ D, (p:ℝ)) ≤ N → D.card ≤ J) :
    primeSubsetTail P Y N = ∑ h ∈ range (J+1), ∑ D ∈ P.powersetCard h,
      if Y < (∏ p ∈ D, (p:ℝ)) ∧ (∏ p ∈ D, (p:ℝ)) ≤ N
      then 1/(∏ p ∈ D, (p:ℝ)) else 0 := by
  classical
  let T := P.powerset.filter
    (fun D : Finset ℕ => Y < (∏ p ∈ D, (p:ℝ)) ∧ (∏ p ∈ D, (p:ℝ)) ≤ N)
  have hf := sum_fiberwise_of_maps_to (g := Finset.card) (s := T)
    (t := range (J+1)) (fun D hD => mem_range.mpr (Nat.lt_succ_of_le
      (hcard D (mem_filter.mp hD).1 (mem_filter.mp hD).2.2)))
    (fun D : Finset ℕ => 1/(∏ p ∈ D, (p:ℝ)))
  change (∑ D ∈ T, 1/(∏ p ∈ D, (p:ℝ))) = _
  rw [← hf]
  apply sum_congr rfl
  intro h _
  have he : T.filter (fun D : Finset ℕ => D.card = h) = (P.powersetCard h).filter
      (fun D : Finset ℕ => Y < (∏ p ∈ D, (p:ℝ)) ∧ (∏ p ∈ D, (p:ℝ)) ≤ N) := by
    ext D
    simp only [T,mem_filter,mem_powersetCard,mem_powerset]
    tauto
  rw [he,sum_filter]
theorem primeSubsetTail_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Finset ℕ) (J : ℕ) (y Y N : ℝ), 2 ≤ y → 1 ≤ Y → Y ≤ N →
      (∀ p ∈ P, p.Prime ∧ y < (p:ℝ)) →
      (∀ D ∈ P.powerset, (∏ p ∈ D, (p:ℝ)) ≤ N → D.card ≤ J) →
      primeSubsetTail P Y N ≤ ((Real.log (N/Y)+C)/Real.log y)*
        ∑ h ∈ range J, (∑ p ∈ P, 1/(p:ℝ))^h := by
  classical
  obtain ⟨C,hC,hbound⟩ := reciprocalPrimeTupleTail_bound
  refine ⟨C,hC,?_⟩
  intro P J y Y N hy hY hYN hP hcard
  rw [primeSubsetTail_sum_degree P J Y N hcard,sum_range_succ']
  have hz : (∑ D ∈ P.powersetCard 0,
      if Y < (∏ p ∈ D, (p:ℝ)) ∧ (∏ p ∈ D, (p:ℝ)) ≤ N
      then 1/(∏ p ∈ D, (p:ℝ)) else 0) = 0 := by
    simp [not_lt_of_ge hY]
  rw [hz,add_zero,mul_sum]
  apply sum_le_sum
  intro h _
  exact (primeSubsetTail_degree_le P (h+1) Y N).trans
    (hbound P h y Y N hy (by linarith) hYN hP)
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Classical
theorem prod_one_add_le_exp_sum {ι : Type*} (S : Finset ι) (b : ι → ℝ)
    (hb : ∀ i ∈ S, 0 ≤ b i) :
    (∏ i ∈ S, (1+b i)) ≤ Real.exp (∑ i ∈ S, b i) := by
  rw [Real.exp_sum]
  apply prod_le_prod₀
  · intro i hi
    linarith [hb i hi]
  · intro i _
    simpa only [add_comm] using Real.add_one_le_exp (b i)
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
theorem prime_presence_coefficient_mass (P : Finset ℕ) (z : ℕ → ℂ)
    (hz : ∀ p ∈ P, ‖z p‖ ≤ 1) :
    (∑ D ∈ P.powerset, ‖∏ p ∈ D, (z p-1)‖/(∏ p ∈ D, (p:ℝ))) ≤
      Real.exp (2*∑ p ∈ P, 1/(p:ℝ)) := by
  have he : (∑ D ∈ P.powerset, ‖∏ p ∈ D, (z p-1)‖/(∏ p ∈ D, (p:ℝ))) =
      ∏ p ∈ P, (1+‖z p-1‖/(p:ℝ)) := by
    simp_rw [norm_prod,← prod_div_distrib]
    exact (prod_one_add _).symm
  rw [he]
  apply (prod_one_add_le_exp_sum P (fun p => ‖z p-1‖/(p:ℝ))
    (fun p _ => by positivity)).trans
  apply Real.exp_le_exp.mpr
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hb : ‖z p-1‖ ≤ 2 := by
    have hh := norm_sub_le (z p) 1
    norm_num only [norm_one] at hh
    linarith [hz p hp]
  simpa only [mul_one_div] using div_le_div_of_nonneg_right hb (Nat.cast_nonneg p)
theorem prime_presence_coefficient_bound (P D : Finset ℕ) (hDP : D ⊆ P)
    (z : ℕ → ℂ) (hz : ∀ p ∈ P, ‖z p‖ ≤ 1) {J : ℕ} (hD : D.card ≤ J) :
    ‖∏ p ∈ D, (z p-1)‖ ≤ (2:ℝ)^J := by
  rw [norm_prod]
  calc
    _ ≤ ∏ _p ∈ D, (2:ℝ) := prod_le_prod₀ (fun _ _ => norm_nonneg _) (by
      intro p hp
      have hh := norm_sub_le (z p) 1
      norm_num only [norm_one] at hh
      linarith [hz p (hDP hp)])
    _ = (2:ℝ)^D.card := by simp
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hD
theorem power_phase_divisor_bound (t : ℝ) (N d : ℕ) (hd : 0 < d)
    {Y : ℝ} (hY : 0 ≤ Y) :
    ‖∑ m ∈ Icc 1 (N/d), halaszPowerPhase t m‖ ≤
      (2*(N:ℝ)/(1+|t|)+9*(1+|t|)*Y)/(d:ℝ) +
        if Y < (d:ℝ) then (N:ℝ)/d else 0 := by
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < 1+|t| := by positivity
  have hA : 0 ≤ 2*(N:ℝ)/(1+|t|)+9*(1+|t|)*Y := by positivity
  by_cases hs : (d:ℝ) ≤ Y
  · rw [ite_eq_right (not_lt_of_ge hs),add_zero]
    have hb := power_phase_sum_bound t ((N:ℝ)/d) (by positivity)
    rw [Nat.floor_div_eq_div] at hb
    apply hb.trans
    have hq : 1 ≤ Y/(d:ℝ) := (le_div_iff₀ hd0).mpr (by simpa using hs)
    calc
      _ ≤ 2*((N:ℝ)/d)/(1+|t|)+9*(1+|t|)*(Y/d) := by
        nlinarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ 9*(1+|t|) by positivity)]
      _ = _ := by ring
  · rw [ite_eq_left (lt_of_not_ge hs)]
    have hb : ‖∑ m ∈ Icc 1 (N/d), halaszPowerPhase t m‖ ≤ (N:ℝ)/d := by
      calc
        _ ≤ ∑ m ∈ Icc 1 (N/d), ‖halaszPowerPhase t m‖ := norm_sum_le _ _
        _ = (N/d:ℕ) := by simp
        _ ≤ _ := Nat.cast_div_le
    exact hb.trans (le_add_of_nonneg_left (div_nonneg hA hd0.le))
theorem primePresence_phase_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (z : ℕ → ℂ) (hz : ∀ p ∈ P, ‖z p‖ ≤ 1) (t : ℝ) (N J : ℕ)
    {Y : ℝ} (hY : 0 ≤ Y)
    (hcard : ∀ D ∈ boundedPrimeSubsets P N, D.card ≤ J) :
    ‖halaszPhaseMean (primePresence P z) t N‖ ≤
      (2*(N:ℝ)/(1+|t|)+9*(1+|t|)*Y)*Real.exp (2*∑ p ∈ P, 1/(p:ℝ)) +
        (N:ℝ)*2^J*primeSubsetTail P Y N := by
  classical
  let A := 2*(N:ℝ)/(1+|t|)+9*(1+|t|)*Y
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let B := boundedPrimeSubsets P N
  let w (D : Finset ℕ) := ‖∏ p ∈ D, (z p-1)‖/(∏ p ∈ D, (p:ℝ))
  have hterm (D : Finset ℕ) (hD : D ∈ B) :
      ‖(∏ p ∈ D, (z p-1))*halaszPowerPhase t (∏ p ∈ D, (p:ℝ))*
        ∑ m ∈ Icc 1 (N/(∏ p ∈ D, p)), halaszPowerPhase t m‖ ≤
      A*w D+(if Y < ∏ p ∈ D, (p:ℝ) then (N:ℝ)*w D else 0) := by
    have hd : 0 < ∏ p ∈ D, p := prod_pos (fun p hp =>
      (hP p (mem_powerset.mp (mem_filter.mp hD).1 hp)).pos)
    have hb := mul_le_mul_of_nonneg_left (power_phase_divisor_bound t N _ hd hY)
      (norm_nonneg (∏ p ∈ D, (z p-1)))
    rw [norm_mul,norm_mul,halasz_power_phase_norm,mul_one]
    apply hb.trans_eq
    rw [Nat.cast_prod]
    dsimp only [A,w]
    split_ifs <;> ring
  have hmass : (∑ D ∈ B, w D) ≤ Real.exp (2*∑ p ∈ P, 1/(p:ℝ)) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by dsimp [w]; positivity)).trans
      (prime_presence_coefficient_mass P z hz)
  have htail : (∑ D ∈ B, if Y < ∏ p ∈ D, (p:ℝ) then (N:ℝ)*w D else 0) ≤
      (N:ℝ)*2^J*primeSubsetTail P Y N := by
    rw [← sum_filter]
    have he : B.filter (fun D : Finset ℕ => Y < ∏ p ∈ D, (p:ℝ)) =
        P.powerset.filter (fun D : Finset ℕ =>
          Y < (∏ p ∈ D, (p:ℝ)) ∧ (∏ p ∈ D, (p:ℝ)) ≤ N) := by
      ext D
      simp only [B,boundedPrimeSubsets,mem_filter,mem_powerset]
      rw [← Nat.cast_le (α := ℝ)]
      simp only [Nat.cast_prod]
      tauto
    rw [he,primeSubsetTail,mul_sum]
    apply sum_le_sum
    intro D hD
    have hDP := mem_powerset.mp (mem_filter.mp hD).1
    have hDB : D ∈ B := mem_filter.mpr ⟨(mem_filter.mp hD).1,by
      have hh : ((∏ p ∈ D, p : ℕ):ℝ) ≤ N := by
        simpa only [Nat.cast_prod] using (mem_filter.mp hD).2.2
      exact_mod_cast hh⟩
    have hb := prime_presence_coefficient_bound P D hDP z hz (hcard D hDB)
    dsimp [w]
    calc
      _ ≤ (N:ℝ)*((2:ℝ)^J/(∏ p ∈ D, (p:ℝ))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (by positivity)) (Nat.cast_nonneg N)
      _ = _ := by ring
  rw [primePresence_phase_expansion P hP]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum hterm).trans
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hmass hA) htail
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
theorem primePresence_norm_le_one (P : Finset ℕ) (F : ℕ → ℂ)
    (hF : ∀ p ∈ P, ‖F p‖ ≤ 1) (n : ℕ) : ‖primePresence P F n‖ ≤ 1 := by
  classical
  unfold primePresence
  rw [norm_prod]
  apply prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro p hp
  split_ifs <;> simp_all
theorem rough_eq_primePresence (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (F : ℕ → ℂ) (hF1 : F 1 = 1) (hFm : Multiplicative F)
    {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N)
    (hlocal : ∀ p k : ℕ, p.Prime → p ∉ P → p^k ≤ N → F (p^k) = 1)
    (hsq : ∀ p ∈ P, ¬p^2 ∣ n) : F n = primePresence P F n := by
  classical
  rw [← fromPrimePowers_reconstruct F hFm hF1 hn]
  unfold fromPrimePowers primePresence
  rw [Finsupp.prod,Nat.support_factorization]
  apply prod_congr_of_eq_on_inter
  · intro p hp hpP
    exact hlocal p (n.factorization p) (Nat.prime_of_mem_primeFactors hp) hpP
      ((Nat.le_of_dvd hn (Nat.ordProj_dvd n p)).trans hnN)
  · intro p hp hpn
    have hnd : ¬p ∣ n := fun hd => hpn ((hP p hp).mem_primeFactors hd hn.ne')
    simp only [hnd,ite_false]
  · intro p hpn hp
    have hprime := hP p hp
    have hd := Nat.dvd_of_mem_primeFactors hpn
    have hlo := hprime.factorization_pos_of_dvd hn.ne' hd
    have hhi : ¬2 ≤ n.factorization p := fun h => hsq p hp
      ((hprime.pow_dvd_iff_le_factorization hn.ne').mpr h)
    have he : n.factorization p = 1 := by omega
    simp only [he,pow_one,hd,ite_true]
theorem rough_primePresence_phase_error (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (F : ℕ → ℂ) (hF1 : F 1 = 1) (hFm : Multiplicative F) (hFb : OneBounded F)
    (t : ℝ) (N : ℕ)
    (hlocal : ∀ p k : ℕ, p.Prime → p ∉ P → p^k ≤ N → F (p^k) = 1) :
    ‖halaszPhaseMean F t N-halaszPhaseMean (primePresence P F) t N‖ ≤
      2*((repeatedPrimeExceptions P N).card:ℝ) := by
  classical
  have hpF : ∀ p ∈ P, ‖F p‖ ≤ 1 := fun p hp => hFb p (hP p hp).pos
  rw [halaszPhaseMean,halaszPhaseMean,← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Icc 1 N,
        ‖F n*halaszPowerPhase t n-primePresence P F n*halaszPowerPhase t n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 N, if ∃ p ∈ P, p^2 ∣ n then (2:ℝ) else 0 := by
      apply sum_le_sum
      intro n hn
      by_cases he : ∃ p ∈ P, p^2 ∣ n
      · rw [ite_eq_left he,← sub_mul,norm_mul,halasz_power_phase_norm,mul_one]
        have hbn := hFb n (mem_Icc.mp hn).1
        have hbp := primePresence_norm_le_one P F hpF n
        exact (norm_sub_le _ _).trans (by linarith)
      · rw [ite_eq_right he,rough_eq_primePresence P hP F hF1 hFm
          (mem_Icc.mp hn).1 (mem_Icc.mp hn).2 hlocal
          (fun p hp hd => he ⟨p,hp,hd⟩),sub_self,norm_zero]
    _ = _ := by
      have he : (Icc 1 N).filter (fun n => ∃ p ∈ P, p^2 ∣ n) =
          repeatedPrimeExceptions P N := by
        ext n
        simp only [repeatedPrimeExceptions,mem_filter,mem_Icc,mem_Ioc,Nat.succ_le_iff]
      rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_comm]
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
theorem power_lower_subset_card {X c : ℝ} (hX : 1 < X) (hc : 0 < c)
    (D : Finset ℕ) (hD : ∀ p ∈ D, X^c ≤ (p:ℝ))
    (hprod : (∏ p ∈ D, (p:ℝ)) ≤ X) : D.card ≤ ⌈1/c⌉₊ := by
  have hp : (X^c)^D.card ≤ ∏ p ∈ D, (p:ℝ) := by
    calc
      _ = ∏ _p ∈ D, X^c := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (by linarith) _) hD
  have he : X^(c*(D.card:ℝ)) ≤ X^(1:ℝ) := by
    rw [Real.rpow_one]
    rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith : 0 ≤ X)] at hp
    exact hp.trans hprod
  have hh := (Real.rpow_le_rpow_left_iff hX).mp he
  have hh' : (D.card:ℝ) ≤ 1/c := (le_div_iff₀ hc).mpr (by nlinarith)
  exact_mod_cast hh'.trans (Nat.le_ceil _)
theorem rough_phase_mean_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Finset ℕ) (F : ℕ → ℂ) (t y Y : ℝ) (N J K : ℕ),
      0 < N → K ≠ 0 → 2 ≤ y → 1 ≤ Y → Y ≤ N →
      (∀ p ∈ P, p.Prime ∧ y < (p:ℝ) ∧ K < p) →
      F 1 = 1 → Multiplicative F → OneBounded F →
      (∀ p k : ℕ, p.Prime → p ∉ P → p^k ≤ N → F (p^k) = 1) →
      (∀ D ∈ P.powerset, (∏ p ∈ D, (p:ℝ)) ≤ N → D.card ≤ J) →
      ‖halaszPhaseMean F t N‖/(N:ℝ) ≤
        (2/(1+|t|)+9*(1+|t|)*Y/N)*Real.exp (2*∑ p ∈ P, 1/(p:ℝ))+
        2^J*((Real.log ((N:ℝ)/Y)+C)/Real.log y)*
          (∑ h ∈ range J, (∑ p ∈ P, 1/(p:ℝ))^h)+2/(K:ℝ) := by
  obtain ⟨C,hC,htail⟩ := primeSubsetTail_bound
  refine ⟨C,hC,?_⟩
  intro P F t y Y N J K hN hK hy hY hYN hP hF1 hFm hFb hlocal hcard
  have hNp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hp : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hcoef : ∀ p ∈ P, ‖F p‖ ≤ 1 := fun p h => hFb p (hp p h).pos
  have hbounded : ∀ D ∈ boundedPrimeSubsets P N, D.card ≤ J := by
    intro D hD
    apply hcard D (mem_filter.mp hD).1
    have hh : ((∏ p ∈ D, p : ℕ):ℝ) ≤ N := by exact_mod_cast (mem_filter.mp hD).2
    simpa only [Nat.cast_prod] using hh
  have hpres := primePresence_phase_bound P hp F hcoef t N J (by linarith : 0 ≤ Y) hbounded
  have he := rough_primePresence_phase_error P hp F hF1 hFm hFb t N hlocal
  have hrep := repeatedPrimeExceptions_bound P N hK (fun p h => (hP p h).2.2)
  have htailP := htail P J y Y N hy hY hYN (fun p h => ⟨hp p h,(hP p h).2.1⟩) hcard
  have hm := norm_le_norm_sub_add (halaszPhaseMean F t N)
    (halaszPhaseMean (primePresence P F) t N)
  have hb : ‖halaszPhaseMean F t N‖ ≤
      (2*(N:ℝ)/(1+|t|)+9*(1+|t|)*Y)*Real.exp (2*∑ p ∈ P, 1/(p:ℝ))+
      (N:ℝ)*2^J*(((Real.log ((N:ℝ)/Y)+C)/Real.log y)*
        ∑ h ∈ range J, (∑ p ∈ P, 1/(p:ℝ))^h)+2*((N:ℝ)/K) := by
    have htail' := mul_le_mul_of_nonneg_left htailP
      (show 0 ≤ (N:ℝ)*2^J by positivity)
    linarith
  apply (div_le_div_of_nonneg_right hb hNp.le).trans_eq
  field_simp
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem rough_logarithmic_cutoff : ∀ᶠ x : ℝ in atTop,
    1 < x ∧ 1 ≤ Real.log x ∧
    1 ≤ x/(Real.log x)^10 ∧ x/(Real.log x)^10 ≤ x ∧
    Real.log (x/(x/(Real.log x)^10)) = 10*Real.log (Real.log x) := by
  have hsmall := (log_power_div_power_tendsto_zero 10 (by norm_num : (0:ℝ)<1)).eventually
    (eventually_le_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [hsmall,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x hx hx1 hl
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := by linarith
  have hp : (Real.log x)^10 ≤ x := by
    simp only [Real.rpow_one,Real.rpow_ofNat] at hx
    exact (div_le_one hx0).mp hx
  refine ⟨hx1,hl,(le_div_iff₀ (pow_pos hl0 10)).mpr (by simpa using hp),?_,?_⟩
  · exact div_le_self hx0.le (one_le_pow₀ hl)
  · have he : x/(x/(Real.log x)^10) = (Real.log x)^10 := by field_simp
    rw [he,Real.log_pow]
    norm_num
theorem rough_cutoff_phase_loss {x t : ℝ} (hx : 0 < x) (hl : 1 ≤ Real.log x)
    (ht : |t| ≤ 4*(Real.log x)^8) :
    (1+|t|)*(x/(Real.log x)^10)/x ≤ 5/(Real.log x)^2 := by
  have hl0 : 0 < Real.log x := by linarith
  have h8 : 1 ≤ (Real.log x)^8 := one_le_pow₀ hl
  have hnum : 1+|t| ≤ 5*(Real.log x)^8 := by linarith
  calc
    _ = (1+|t|)/(Real.log x)^10 := by field_simp
    _ ≤ (5*(Real.log x)^8)/(Real.log x)^10 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = _ := by field_simp
theorem rough_prime_mass_bounded {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∀ᶠ x : ℝ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ x^c < (p:ℝ) ∧ (p:ℝ) ≤ x) →
      (∑ p ∈ P, 1/(p:ℝ)) ≤ -Real.log c+1 := by
  have hh := (largePrimeSet_reciprocal_tendsto primeReciprocalMertensInput hc hc1).eventually
    (eventually_le_nhds (lt_add_one (-Real.log c)))
  filter_upwards [hh] with x hx P hP
  apply le_trans (b := ∑ p ∈ largePrimeSet x (x^c), 1/(p:ℝ))
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro p hp
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨Nat.le_floor (hP p hp).2.2,(hP p hp).1⟩,(hP p hp).2.1⟩
  · exact hx
theorem rough_phase_budget_tendsto (c M C : ℝ) (hc : 0 < c) (J : ℕ) :
    Tendsto (fun x : ℝ =>
      (2*(Real.log x)^(-(1:ℝ)/16)+45/(Real.log x)^2)*Real.exp (2*M)+
      2^J*((10*Real.log (Real.log x)+C)/(c*Real.log x))*(∑ h ∈ range J, M^h)+
      2/(⌊x^c⌋₊:ℝ)) atTop (𝓝 0) := by
  have hlog := Real.tendsto_log_atTop
  have hn : Tendsto (fun x : ℝ => x^(-(1/16:ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hnear : Tendsto (fun x : ℝ => (Real.log x)^(-(1:ℝ)/16)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_div] using hn.comp hlog
  have hpow : Tendsto (fun x : ℝ => (Real.log x)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hlog
  have hinv : Tendsto (fun x : ℝ => 45/(Real.log x)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpow
  have hloglog : Tendsto (fun x : ℝ => Real.log (Real.log x)/Real.log x) atTop (𝓝 0) := by
    have hh := (log_power_div_power_tendsto_zero 1 (by norm_num : (0:ℝ)<1)).comp hlog
    simpa only [Function.comp_def,Real.rpow_one] using hh
  have hconst : Tendsto (fun x : ℝ => C/Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hratio : Tendsto (fun x : ℝ => (10*Real.log (Real.log x)+C)/(c*Real.log x))
      atTop (𝓝 0) := by
    have hh := ((hloglog.const_mul 10).add hconst).div_const c
    simpa only [mul_zero,add_zero,zero_div] using hh.congr (fun x => by ring)
  have hfloor : Tendsto (fun x : ℝ => (⌊x^c⌋₊:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop hc))
  have hlast : Tendsto (fun x : ℝ => 2/(⌊x^c⌋₊:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hfloor
  simpa only [mul_zero,add_zero,zero_mul] using
    ((((hnear.const_mul 2).add hinv).mul_const (Real.exp (2*M))).add
      ((hratio.const_mul (2^J)).mul_const (∑ h ∈ range J, M^h))).add hlast
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology
theorem rough_middle_frequency {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (P : Finset ℕ) (F : ℕ → ℂ),
      (∀ p ∈ P, p.Prime ∧ (N:ℝ)^c < (p:ℝ) ∧ (p:ℝ) ≤ N) →
      F 1 = 1 → Multiplicative F → OneBounded F →
      (∀ p k : ℕ, p.Prime → p ∉ P → p^k ≤ N → F (p^k) = 1) →
      ∀ t : ℝ, (Real.log N)^((1:ℝ)/16) ≤ |t| → |t| ≤ 4*(Real.log N)^8 →
      ‖halaszPhaseMean F t N‖/(N:ℝ) ≤ ε := by
  obtain ⟨C,hC,hbound⟩ := rough_phase_mean_bound
  let M : ℝ := -Real.log c+1
  let J : ℕ := ⌈1/c⌉₊
  have hM : 0 ≤ M := by
    have hh := Real.log_nonpos hc.le hc1
    dsimp [M]
    linarith
  have hbudget := ((rough_phase_budget_tendsto c M C hc J).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_le_nhds hε)
  have hscales := tendsto_natCast_atTop_atTop.eventually rough_logarithmic_cutoff
  have hmass := tendsto_natCast_atTop_atTop.eventually (rough_prime_mass_bounded hc hc1)
  have hpower := (tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop
  filter_upwards [hbudget,hscales,hmass,hpower.eventually (eventually_ge_atTop 2)]
    with N hbudgetN hs hm hpow
  intro P F hP hF1 hFm hFb hlocal t htlo hthi
  have hN : 0 < N := by exact_mod_cast (show (0:ℝ) < N by linarith [hs.1])
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hl : 0 < Real.log N := by linarith [hs.2.1]
  let Y : ℝ := (N:ℝ)/(Real.log N)^10
  let K : ℕ := ⌊(N:ℝ)^c⌋₊
  have hK : K ≠ 0 := by
    have hh : 2 ≤ K := Nat.le_floor hpow
    omega
  have hmass0 : 0 ≤ ∑ p ∈ P, 1/(p:ℝ) := sum_nonneg (fun _ _ => by positivity)
  have hmassM : (∑ p ∈ P, 1/(p:ℝ)) ≤ M := hm P hP
  have hcard : ∀ D ∈ P.powerset, (∏ p ∈ D, (p:ℝ)) ≤ N → D.card ≤ J := by
    intro D hD hDN
    exact power_lower_subset_card hs.1 hc D
      (fun p hp => (hP p (mem_powerset.mp hD hp)).2.1.le) hDN
  have hb := hbound P F t ((N:ℝ)^c) Y N J K hN hK hpow hs.2.2.1 hs.2.2.2.1
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1,
      (Nat.floor_lt (Real.rpow_nonneg hNr.le c)).mpr (hP p hp).2.1⟩)
    hF1 hFm hFb hlocal hcard
  have hnear : 2/(1+|t|) ≤ 2*(Real.log N)^(-(1:ℝ)/16) := by
    have hp : 0 < (Real.log N)^((1:ℝ)/16) := Real.rpow_pos_of_pos hl _
    rw [show -(1:ℝ)/16 = -(1/16:ℝ) by ring,Real.rpow_neg hl.le,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) hp (by linarith [abs_nonneg t])
  have hloss := rough_cutoff_phase_loss hNr hs.2.1 hthi
  have hfirst : (2/(1+|t|)+9*(1+|t|)*Y/N) ≤
      2*(Real.log N)^(-(1:ℝ)/16)+45/(Real.log N)^2 := by
    have h9 : 9*(1+|t|)*Y/N ≤ 45/(Real.log N)^2 := by
      calc
        _ = 9*((1+|t|)*((N:ℝ)/(Real.log N)^10)/N) := by dsimp [Y]; ring
        _ ≤ 9*(5/(Real.log N)^2) := mul_le_mul_of_nonneg_left hloss (by norm_num)
        _ = _ := by ring
    exact add_le_add hnear h9
  have hexp : Real.exp (2*∑ p ∈ P, 1/(p:ℝ)) ≤ Real.exp (2*M) :=
    Real.exp_le_exp.mpr (by linarith)
  have hsum : (∑ h ∈ range J, (∑ p ∈ P, 1/(p:ℝ))^h) ≤ ∑ h ∈ range J, M^h :=
    sum_le_sum (fun h _ => pow_le_pow_left₀ hmass0 hmassM h)
  have hratio : (Real.log ((N:ℝ)/Y)+C)/Real.log ((N:ℝ)^c) =
      (10*Real.log (Real.log N)+C)/(c*Real.log N) := by
    rw [Real.log_rpow hNr]
    dsimp [Y]
    rw [hs.2.2.2.2]
  have hratio0 : 0 ≤ (10*Real.log (Real.log N)+C)/(c*Real.log N) :=
    div_nonneg (by have := Real.log_nonneg hs.2.1; positivity) (mul_pos hc hl).le
  rw [hratio] at hb
  apply hb.trans
  apply le_trans _ hbudgetN
  exact add_le_add
    (add_le_add (mul_le_mul hfirst hexp (Real.exp_pos _).le (by positivity))
      (mul_le_mul_of_nonneg_left hsum (mul_nonneg (by positivity) hratio0))) le_rfl
theorem rough_middle_frequency_small_primes {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ F : ℕ → ℂ,
      F 1 = 1 → Multiplicative F → OneBounded F →
      (∀ p k : ℕ, p.Prime → (p:ℝ) ≤ (N:ℝ)^c → p^k ≤ N → F (p^k) = 1) →
      ∀ t : ℝ, (Real.log N)^((1:ℝ)/16) ≤ |t| → |t| ≤ 4*(Real.log N)^8 →
      ‖halaszPhaseMean F t N‖/(N:ℝ) ≤ ε := by
  classical
  filter_upwards [rough_middle_frequency hc hc1 hε] with N hN
  intro F hF1 hFm hFb hlocal t htlo hthi
  apply hN (largePrimeSet N ((N:ℝ)^c)) F _ hF1 hFm hFb _ t htlo hthi
  · intro p hp
    obtain ⟨hp,hl⟩ := mem_filter.mp hp
    obtain ⟨hpN,hp⟩ := Nat.mem_primesLE.mp hp
    exact ⟨hp,hl,by exact_mod_cast hpN.trans_eq (Nat.floor_natCast N)⟩
  · intro p k hp hpP hpk
    by_cases hk : k = 0
    · simpa [hk] using hF1
    have hpN : p ≤ N := (le_self_pow hp.one_le hk).trans hpk
    have hsmall : (p:ℝ) ≤ (N:ℝ)^c := by
      by_contra h
      apply hpP
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by simpa using hpN,hp⟩,lt_of_not_ge h⟩
    exact hlocal p k hp hsmall hpk
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology Classical
theorem prime_divisor_count_prime_pow_outside (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hp : p.Prime) (hpP : p ∉ P) (k : ℕ) :
    finitePrimeDivisorCount P (p^k) = 0 := by
  unfold finitePrimeDivisorCount
  apply sum_eq_zero
  intro q hq
  apply ite_eq_right
  intro hd
  have hqp : q ∣ p := (hP q hq).dvd_of_dvd_pow hd
  have he : q = p := ((Nat.dvd_prime hp).mp hqp).resolve_left (hP q hq).ne_one
  exact hpP (he ▸ hq)
theorem middle_frequency_count_prefix {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (F : ℕ → ℂ) (P : Finset ℕ),
      F 1 = 1 → Multiplicative F → OneBounded F →
      (∀ p k : ℕ, p.Prime → (p:ℝ) ≤ (N:ℝ)^c → p^k ≤ N → F (p^k) = 1) →
      (∀ p ∈ P, p.Prime ∧ (N:ℝ)^c < (p:ℝ)) →
      ∀ t : ℝ, (Real.log N)^((1:ℝ)/16) ≤ |t| → |t| ≤ 4*(Real.log N)^8 →
      ‖∑ n ∈ Icc 1 N, (F n*halaszPowerPhase t n)/
        ((finitePrimeDivisorCount P n:ℂ)+1)‖/(N:ℝ) ≤ ε := by
  filter_upwards [rough_middle_frequency_small_primes hc hc1 hε,eventually_ge_atTop 1]
    with N hN hN1
  intro F P hF1 hFm hFb hsmall hP t htlo hthi
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  apply (div_le_iff₀ hNp).mpr
  apply mrt_reciprocal_count_polynomial_bound
  intro u hu hu1
  let G := mrtCountMaskedCoefficient F P u
  have hG1 : G 1 = 1 := by
    simp only [G,mrtCountMaskedCoefficient,hF1,mrtCountMask_one P (fun p hp => (hP p hp).1),
      Complex.ofReal_one,mul_one]
  have hGm : Multiplicative G := hFm.mrtCountMaskedCoefficient P (fun p hp => (hP p hp).1) u
  have hGb : OneBounded G := hFb.mrtCountMaskedCoefficient P hu hu1
  have hGl : ∀ p k : ℕ, p.Prime → (p:ℝ) ≤ (N:ℝ)^c → p^k ≤ N → G (p^k) = 1 := by
    intro p k hp hpc hpk
    have hpP : p ∉ P := fun h => (not_lt_of_ge hpc) (hP p h).2
    simp only [G,mrtCountMaskedCoefficient,mrtCountMask,
      prime_divisor_count_prime_pow_outside P (fun p hp => (hP p hp).1) hp hpP k,
      pow_zero,Complex.ofReal_one,mul_one,hsmall p k hp hpc hpk]
  have hb := (div_le_iff₀ hNp).mp (hN G hG1 hGm hGb hGl t htlo hthi)
  convert hb using 1
  congr 1
  unfold halaszPhaseMean
  apply sum_congr rfl
  intro n _
  dsimp [G,mrtCountMaskedCoefficient]
  ring
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Classical
noncomputable def characterArithmetic {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else χ (n : ZMod q),by simp⟩
theorem characterArithmetic_prime {q p : ℕ} (χ : DirichletCharacter ℂ q) (hp : p.Prime) :
    characterArithmetic χ p = χ (p : ZMod q) := by
  simp only [characterArithmetic,ArithmeticFunction.coe_mk,hp.ne_zero,ite_false]
theorem characterArithmetic_norm_le_one {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ℕ) : ‖characterArithmetic χ n‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · simpa only [characterArithmetic,ArithmeticFunction.coe_mk,hn,ite_false] using χ.norm_le_one (n : ZMod q)
namespace PublishedInputs
end PublishedInputs
open Filter PublishedInputs
open scoped Topology
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology
theorem primeDistance_phase_norm (p : ℕ) (t : ℝ) :
    ‖Complex.exp (-((t*Real.log (p : ℝ) : ℝ) : ℂ)*Complex.I)‖ = 1 := by
  simp only [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
    Complex.neg_im,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
    sub_self,neg_zero,Real.exp_zero]
theorem primeDistance_term_sub_le (f g : ArithmeticFunction ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) (p : ℕ) (t : ℝ) :
    (1-(g p*Complex.exp (-((t*Real.log (p : ℝ) : ℝ) : ℂ)*Complex.I)).re)/(p : ℝ)-
      (1-(f p*Complex.exp (-((t*Real.log (p : ℝ) : ℝ) : ℂ)*Complex.I)).re)/(p : ℝ) ≤
        2/(p : ℝ) := by
  let e := Complex.exp (-((t*Real.log (p : ℝ) : ℝ) : ℂ)*Complex.I)
  have he : ‖e‖ = 1 := primeDistance_phase_norm p t
  have hfn : ‖f p*e‖ ≤ 1 := by simpa only [norm_mul,he,mul_one] using hf p
  have hgn : ‖g p*e‖ ≤ 1 := by simpa only [norm_mul,he,mul_one] using hg p
  have hl : -1 ≤ (g p*e).re := by
    have hh := (Complex.abs_re_le_norm (g p*e)).trans hgn
    exact (abs_le.mp hh).1
  have hu : (f p*e).re ≤ 1 := (Complex.re_le_norm _).trans hfn
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (by dsimp [e] at hl hu; linarith) (Nat.cast_nonneg _)
theorem primeDistanceSquared_lower_of_agree (f g : ArithmeticFunction ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (P : Finset ℕ) (X Y t : ℝ)
    (heq : ∀ p : ℕ, p.Prime → p ∉ P → (p : ℝ) ≤ Y → f p = g p) :
    primeDistanceSquared g X t-2*((∑ p ∈ largePrimeSet X Y, 1/(p : ℝ))+
      ∑ p ∈ P, 1/(p : ℝ)) ≤ primeDistanceSquared f X t := by
  let S := (Icc 2 ⌊X⌋₊).filter Nat.Prime
  have hb : primeDistanceSquared g X t-primeDistanceSquared f X t ≤
      ∑ p ∈ S, ((if Y < (p : ℝ) then 2/(p : ℝ) else 0)+
        (if p ∈ P then 2/(p : ℝ) else 0)) := by
    unfold primeDistanceSquared
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro p hp
    have hp' : p.Prime := (mem_filter.mp hp).2
    by_cases hP : p ∈ P
    · have hh := primeDistance_term_sub_le f g hf hg p t
      rw [ite_eq_left hP]
      split_ifs <;> linarith [show (0 : ℝ) ≤ 2/(p : ℝ) by positivity]
    · rw [ite_eq_right hP,add_zero]
      by_cases hY : Y < (p : ℝ)
      · rw [ite_eq_left hY]
        exact primeDistance_term_sub_le f g hf hg p t
      · rw [ite_eq_right hY,heq p hp' hP (le_of_not_gt hY),sub_self]
  have hl : (∑ p ∈ S, if Y < (p : ℝ) then 2/(p : ℝ) else 0) =
      2*∑ p ∈ largePrimeSet X Y, 1/(p : ℝ) := by
    rw [← sum_filter]
    change (∑ p ∈ ((Icc 2 ⌊X⌋₊).filter Nat.Prime).filter (fun p : ℕ => Y < (p : ℝ)), 2/(p : ℝ)) = _
    rw [← primesLE_eq_filter]
    change (∑ p ∈ largePrimeSet X Y, 2/(p : ℝ)) = _
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    ring
  have hp : (∑ p ∈ S, if p ∈ P then 2/(p : ℝ) else 0) ≤ 2*∑ p ∈ P, 1/(p : ℝ) := by
    rw [← sum_filter,mul_sum]
    calc
      _ ≤ ∑ p ∈ P, 2/(p : ℝ) := sum_le_sum_of_subset_of_nonneg
        (fun p hp => (mem_filter.mp hp).2) (fun p _ _ => by positivity)
      _ = _ := by apply sum_congr rfl; intro p _; ring
  rw [sum_add_distrib,hl] at hb
  linarith
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology
theorem zeta_prime_distance_zero (X : ℝ) :
    primeDistanceSquared (ArithmeticFunction.zeta : ArithmeticFunction ℂ) X 0 = 0 := by
  unfold primeDistanceSquared
  apply sum_eq_zero
  intro p hp
  have hp0 := (mem_filter.mp hp).2.ne_zero
  simp [ArithmeticFunction.zeta_apply, hp0]
theorem prime_agreement_zero_distance_bounded {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (P : Finset ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ X : ℝ in atTop, ∀ f : ArithmeticFunction ℂ,
      (∀ n, ‖f n‖ ≤ 1) →
      (∀ p : ℕ, p.Prime → p ∉ P → (p:ℝ) ≤ X^c → f p = 1) →
      primeDistanceSquared f X 0 ≤ C := by
  let C := 2*(-Real.log c+1+∑ p ∈ P, 1/(p:ℝ))
  have hcLog : Real.log c ≤ 0 := Real.log_nonpos hc.le hc1
  have hC : 0 ≤ C := by
    have hs : 0 ≤ ∑ p ∈ P, 1/(p:ℝ) := sum_nonneg (fun p _ => by positivity)
    dsimp [C]
    linarith
  refine ⟨C,hC,?_⟩
  have htail := (largePrimeSet_reciprocal_tendsto primeReciprocalMertensInput hc hc1).eventually
    (eventually_le_nhds (lt_add_one (-Real.log c)))
  filter_upwards [htail] with X hX
  intro f hf heq
  have hz : ∀ n : ℕ, ‖(ArithmeticFunction.zeta : ArithmeticFunction ℂ) n‖ ≤ 1 := by
    intro n
    by_cases hn : n=0 <;> simp [ArithmeticFunction.zeta_apply, hn]
  have hh := primeDistanceSquared_lower_of_agree
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ) f hz hf P X (X^c) 0 (by
      intro p hp hpP hpX
      rw [heq p hp hpP hpX]
      simp [ArithmeticFunction.zeta_apply,hp.ne_zero])
  rw [zeta_prime_distance_zero] at hh
  dsimp [C]
  linarith
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Complex Finset PublishedInputs
open scoped ComplexConjugate
theorem halasz_distance_eq (f : ArithmeticFunction ℂ) (N : ℕ) (t : ℝ) :
    TwoPointCorrelations.squaredDistance f (TwoPointCorrelations.mrtArchimedeanTwist t) N =
      primeDistanceSquared f N t := by
  have hS : TwoPointCorrelations.primesUpTo N = (Icc 2 N).filter Nat.Prime := by
    ext p
    simp only [TwoPointCorrelations.primesUpTo, mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨hp, hprime⟩
      exact ⟨⟨hprime.two_le, by omega⟩, hprime⟩
    · rintro ⟨⟨_, hp⟩, hprime⟩
      exact ⟨by omega, hprime⟩
  unfold TwoPointCorrelations.squaredDistance primeDistanceSquared
  rw [hS, Nat.floor_natCast]
  apply sum_congr rfl
  intro p _
  unfold TwoPointCorrelations.mrtArchimedeanTwist
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [neg_mul]
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology ComplexConjugate
theorem halaszPowerPhase_eq_conj_twist (t : ℝ) (n : ℕ) :
    halaszPowerPhase t n = conj (mrtArchimedeanTwist t n) := by
  simp only [halaszPowerPhase,mrtArchimedeanTwist,← Complex.exp_conj,
    map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,Complex.ofReal_neg,neg_mul]
theorem rough_count_prefix_away_zero {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    {ε : ℝ} (hε : 0 < ε) : ∃ T : ℝ, 0 < T ∧
    ∀ᶠ N : ℕ in atTop, ∀ (f : ArithmeticFunction ℂ) (P : Finset ℕ),
      f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      (∀ p k : ℕ, p.Prime → (p:ℝ) ≤ (N:ℝ)^c → p^k ≤ N → f (p^k) = 1) →
      (∀ p ∈ P, p.Prime ∧ (N:ℝ)^c < (p:ℝ) ∧ (p:ℝ) ≤ N) →
      ∀ t : ℝ, T ≤ |t| → |t| ≤ 4*(Real.log N)^8 →
      ‖∑ n ∈ Icc 1 N, (f n*halaszPowerPhase t n)/
        ((finitePrimeDivisorCount P n:ℂ)+1)‖/(N:ℝ) ≤ ε := by
  obtain ⟨C,hC,hnear⟩ := near_zero_count_prefix
  obtain ⟨D,hD,hzero⟩ := prime_agreement_zero_distance_bounded hc hc1 ∅
  let M : ℝ := -Real.log c+1
  let T : ℝ := max 1 (4/ε)
  have hT : 0 < T := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left _ _)
  refine ⟨T,hT,?_⟩
  have hn : Tendsto (fun N : ℕ => (Real.log N)^(-(1:ℝ)/16)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/16)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def,neg_div] using hh
  have herror : ∀ᶠ N : ℕ in atTop, C*(Real.log N)^(-(1:ℝ)/16) ≤ ε/2 :=
    (hn.const_mul C).eventually (eventually_le_nhds (by simpa using (show 0<ε/2 by positivity)))
  have hloglog := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [hnear,middle_frequency_count_prefix hc hc1 hε,herror,
    tendsto_natCast_atTop_atTop.eventually hzero,
    tendsto_natCast_atTop_atTop.eventually (rough_prime_mass_bounded hc hc1),
    hloglog.eventually (eventually_ge_atTop (8*(D+M))),eventually_ge_atTop 1]
    with N hnearN hmiddleN herrorN hzeroN hmassN hlogN hN1
  intro f P hf hfb hsmall hP t htlo hthi
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hFm : Multiplicative (f : ℕ → ℂ) := fun x y _ _ hxy => hf.2 hxy
  have hFb : OneBounded (f : ℕ → ℂ) := fun n _ => hfb n
  by_cases ht : |t| ≤ (Real.log N)^((1:ℝ)/16)
  · have hpow : (N:ℝ)^c ≤ N := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1 : (1:ℝ)≤N) hc1
    have hdist : squaredDistance f (mrtArchimedeanTwist 0) N ≤ D := by
      rw [halasz_distance_eq]
      apply hzeroN f hfb
      intro p hp _ hpc
      simpa only [pow_one] using hsmall p 1 hp hpc (by rw [pow_one]; exact_mod_cast hpc.trans hpow)
    have hmass : (∑ p ∈ P, 1/(p:ℝ)) ≤ M := hmassN P hP
    change 8*(D+M) ≤ Real.log (Real.log (N:ℝ)) at hlogN
    have hd : squaredDistance f (mrtArchimedeanTwist 0) N +
        (∑ p ∈ P, 1/(p:ℝ)) ≤ Real.log (Real.log N)/8 := by linarith
    have hh := hnearN f hf.1 hFm hFb ∅ P (by simp) (fun p hp => (hP p hp).1)
      (by simp) hd t ht
    have he : mrtMissingCoefficient f ∅ = (f : ℕ → ℂ) := by
      funext n
      simp [mrtMissingCoefficient,mrtPrimeMask,mrtPrimeAvoids]
    rw [he] at hh
    simp_rw [← halaszPowerPhase_eq_conj_twist] at hh
    apply (div_le_iff₀ hNp).mpr
    apply hh.trans
    have hmain : 2/(1+|t|) ≤ ε/2 := by
      apply (div_le_iff₀ (by positivity : 0<1+|t|)).mpr
      have hlow : 4/ε ≤ |t| := (le_max_right _ _).trans htlo
      have hm := (div_le_iff₀ hε).mp hlow
      nlinarith
    exact mul_le_mul_of_nonneg_right (by linarith) hNp.le
  · exact hmiddleN f P hf.1 hFm hFb hsmall (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩)
      t (le_of_not_ge ht) hthi
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
theorem finitePrimeDivisorCount_truncate (P : Finset ℕ) (N n : ℕ)
    (hn : 0 < n) (hnN : n ≤ N) :
    finitePrimeDivisorCount (P.filter (fun p => p ≤ N)) n =
      finitePrimeDivisorCount P n := by
  unfold finitePrimeDivisorCount
  rw [sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases hd : p ∣ n
  · simp [hd,Nat.le_of_dvd hn hd |>.trans hnN]
  · simp [hd]
theorem rough_count_prefix_unrestricted {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    {ε : ℝ} (hε : 0 < ε) : ∃ T : ℝ, 0 < T ∧
    ∀ᶠ N : ℕ in atTop, ∀ (f : ArithmeticFunction ℂ) (P : Finset ℕ),
      f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      (∀ p k : ℕ, p.Prime → (p:ℝ) ≤ (N:ℝ)^c → p^k ≤ N → f (p^k) = 1) →
      (∀ p ∈ P, p.Prime ∧ (N:ℝ)^c < (p:ℝ)) →
      ∀ t : ℝ, T ≤ |t| → |t| ≤ 4*(Real.log N)^8 →
      ‖∑ n ∈ Icc 1 N, (f n*halaszPowerPhase t n)/
        ((finitePrimeDivisorCount P n:ℂ)+1)‖/(N:ℝ) ≤ ε := by
  obtain ⟨T,hT,hprefix⟩ := rough_count_prefix_away_zero hc hc1 hε
  refine ⟨T,hT,?_⟩
  filter_upwards [hprefix] with N hN
  intro f P hf hfb hlocal hP t htlo hthi
  have hh := hN f (P.filter (fun p => p ≤ N)) hf hfb hlocal
    (fun p hp => ⟨(hP p (mem_filter.mp hp).1).1,
      (hP p (mem_filter.mp hp).1).2,by exact_mod_cast (mem_filter.mp hp).2⟩) t htlo hthi
  convert hh using 1
  congr 2
  apply sum_congr rfl
  intro n hn
  rw [finitePrimeDivisorCount_truncate P N n (mem_Icc.mp hn).1 (mem_Icc.mp hn).2]
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem fixed_divisor_logarithmic_window {d : ℕ} (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ N/d ∧
      3*(Real.log (N:ℝ))^8 ≤ 4*(Real.log (N/d:ℕ))^8 := by
  have hdiv := Nat.tendsto_div_const_atTop hd.ne'
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hdiv)
  filter_upwards [hdiv.eventually (eventually_ge_atTop 1),
    hlog.eventually (eventually_ge_atTop (31*Real.log (2*d:ℝ)))] with N hk hlogk
  refine ⟨hk,?_⟩
  change 31*Real.log (2*d:ℝ) ≤ Real.log (N/d:ℕ) at hlogk
  have hN1 : 1 ≤ N := hk.trans (Nat.div_le_self N d)
  have hkr : 0 < (N/d:ℕ) := by omega
  have hNr : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hbound : (N:ℝ) ≤ (2*d:ℝ)*(N/d:ℕ) := by
    have he := Nat.div_add_mod N d
    have hm := Nat.mod_lt N hd
    have hs : N ≤ 2*d*(N/d) := by nlinarith
    exact_mod_cast hs
  have hlogN : Real.log (N:ℝ) ≤ (32/31:ℝ)*Real.log (N/d:ℕ) := by
    have hh := Real.log_le_log hNr hbound
    rw [Real.log_mul (by positivity : (2*d:ℝ)≠0) (by exact_mod_cast hkr.ne')] at hh
    linarith
  have hnlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hklog : 0 ≤ Real.log (N/d:ℕ) := Real.log_nonneg (by exact_mod_cast hk)
  have hp := pow_le_pow_left₀ hnlog hlogN 8
  rw [mul_pow] at hp
  have hnum : 3*(32/31:ℝ)^8 ≤ 4 := by norm_num
  have hm := mul_le_mul_of_nonneg_right hnum (pow_nonneg hklog 8)
  nlinarith
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
open scoped Classical
theorem finitePrimeDivisorCount_mul_invariant (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {d : ℕ} (hd : ∀ p ∈ P, ¬p ∣ d) (n : ℕ) :
    finitePrimeDivisorCount P (d*n) = finitePrimeDivisorCount P n := by
  unfold finitePrimeDivisorCount
  apply sum_congr rfl
  intro p hp
  simp only [(hP p hp).dvd_mul, hd p hp, false_or]
theorem finite_weight_count_phase_expansion (E P : Finset ℕ)
    (hE : ∀ p ∈ E, p.Prime) (hP : ∀ p ∈ P, p.Prime)
    (hdis : Disjoint E P) (w : ℕ → ℝ) (F : ℕ → ℂ)
    (hF : ∀ D ∈ E.powerset, ∀ n : ℕ, 0 < n →
      F ((∏ p ∈ D, p)*n) = F n) (t : ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (F n*(finitePrimeWeight E w n:ℂ)*halaszPowerPhase t n)/
      ((finitePrimeDivisorCount P n:ℂ)+1)) =
    ∑ D ∈ E.powerset, ((∏ p ∈ D, (w p-1):ℝ):ℂ)*
      halaszPowerPhase t (∏ p ∈ D, (p:ℝ))*
      ∑ n ∈ Icc 1 (N/(∏ p ∈ D, p)),
        (F n*halaszPowerPhase t n)/((finitePrimeDivisorCount P n:ℂ)+1) := by
  have he n (hn : n ∈ Icc 1 N) : (finitePrimeWeight E w n:ℂ) =
      ∑ D ∈ E.powerset, if (∏ p ∈ D, p) ∣ n then
        ((∏ p ∈ D, (w p-1):ℝ):ℂ) else 0 := by
    rw [finitePrimeWeight_expansion hE w (by have := (mem_Icc.mp hn).1; omega)]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    apply sum_congr rfl
    intro D _
    split_ifs <;> simp
  trans ∑ n ∈ Icc 1 N,
    (F n*(∑ D ∈ E.powerset, if (∏ p ∈ D, p) ∣ n then
      ((∏ p ∈ D, (w p-1):ℝ):ℂ) else 0)*halaszPowerPhase t n)/
        ((finitePrimeDivisorCount P n:ℂ)+1)
  · apply sum_congr rfl
    intro n hn
    rw [he n hn]
  simp only [mul_sum, sum_mul, sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro D hD
  let d := ∏ p ∈ D, p
  have hd : 0 < d := prod_pos (fun p hp => (hE p (mem_powerset.mp hD hp)).pos)
  have hnot : ∀ p ∈ P, ¬p ∣ d := by
    intro p hp hpd
    obtain ⟨q,hq,hpq⟩ := ((hP p hp).prime.dvd_finsetProd_iff id).mp hpd
    have heq : p=q := ((Nat.dvd_prime (hE q (mem_powerset.mp hD hq))).mp hpq).resolve_left
      (hP p hp).ne_one
    exact (disjoint_left.mp hdis (mem_powerset.mp hD hq) (heq ▸ hp))
  have hs : (∑ n ∈ Icc 1 N,
      F n*(if d ∣ n then ((∏ p ∈ D, (w p-1):ℝ):ℂ) else 0)*halaszPowerPhase t n /
        ((finitePrimeDivisorCount P n:ℂ)+1)) =
      ∑ n ∈ Icc 1 N, if d ∣ n then
        ((∏ p ∈ D, (w p-1):ℝ):ℂ)*
          (F n*halaszPowerPhase t n / ((finitePrimeDivisorCount P n:ℂ)+1)) else 0 := by
    apply sum_congr rfl
    intro n _
    split_ifs <;> ring
  rw [hs,sum_Icc_dvd_reindex hd]
  apply sum_congr rfl
  intro n hn
  have hn0 : 0 < n := (mem_Icc.mp hn).1
  rw [hF D hD n hn0,finitePrimeDivisorCount_mul_invariant P hP hnot,
    Nat.cast_mul,halasz_power_phase_mul t _ _ (by exact_mod_cast hd)
      (by exact_mod_cast hn0),Nat.cast_prod]
  ring
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology Classical
theorem finite_weight_count_prefix {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ N : ℕ in atTop,
      ∀ f : ArithmeticFunction ℂ, f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      (∀ p k : ℕ, p.Prime → (p:ℝ) ≤ (N:ℝ)^c → p^k ≤ N → f (p^k) = 1) →
      (∀ D ∈ E.powerset, ∀ n : ℕ, 0 < n → f ((∏ p ∈ D, p)*n) = f n) →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ (N:ℝ)^c < (p:ℝ)) → Disjoint E P →
      ∀ w : ℕ → ℝ, (∀ p ∈ E, 0 ≤ w p ∧ w p ≤ 1) →
      ∀ t : ℝ, T ≤ |t| → |t| ≤ 3*(Real.log N)^8 →
      ‖∑ n ∈ Icc 1 N, (f n*(finitePrimeWeight E w n:ℂ)*halaszPowerPhase t n)/
        ((finitePrimeDivisorCount P n:ℂ)+1)‖/(N:ℝ) ≤ ε := by
  let C : ℝ := E.powerset.card
  have hC : 0 < C := by dsimp [C]; exact_mod_cast (card_pos.mpr ⟨∅,empty_mem_powerset E⟩)
  let δ := ε/C
  have hδ : 0 < δ := div_pos hε hC
  obtain ⟨T,hT,hprefix⟩ := rough_count_prefix_unrestricted hc hc1 hδ
  refine ⟨T,hT,?_⟩
  have hlocals : ∀ D ∈ E.powerset, ∀ᶠ N : ℕ in atTop,
      (1 ≤ N/(∏ p ∈ D,p) ∧ 3*(Real.log N)^8 ≤ 4*(Real.log (N/(∏ p ∈ D,p):ℕ))^8) ∧
      ∀ (f : ArithmeticFunction ℂ) (P : Finset ℕ),
      f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      (∀ p k : ℕ, p.Prime → (p:ℝ) ≤ (N/(∏ p ∈ D,p):ℕ)^c →
        p^k ≤ N/(∏ p ∈ D,p) → f (p^k) = 1) →
      (∀ p ∈ P, p.Prime ∧ (N/(∏ p ∈ D,p):ℕ)^c < (p:ℝ)) →
      ∀ t : ℝ, T ≤ |t| → |t| ≤ 4*(Real.log (N/(∏ p ∈ D,p):ℕ))^8 →
        ‖∑ n ∈ Icc 1 (N/(∏ p ∈ D,p)), (f n*halaszPowerPhase t n)/
          ((finitePrimeDivisorCount P n:ℂ)+1)‖/(N/(∏ p ∈ D,p):ℕ) ≤ δ := by
    intro D hD
    have hd : 0 < ∏ p ∈ D,p := prod_pos (fun p hp => (hE p (mem_powerset.mp hD hp)).pos)
    exact (fixed_divisor_logarithmic_window hd).and
      ((Nat.tendsto_div_const_atTop hd.ne').eventually hprefix)
  filter_upwards [(eventually_all_finset E.powerset).mpr hlocals,eventually_ge_atTop 1]
    with N hN hN1
  intro f hf hfb hsmall hinv P hP hdis w hw t htlo hthi
  have hNr : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [finite_weight_count_phase_expansion E P hE (fun p hp => (hP p hp).1)
    hdis w f hinv]
  apply (div_le_iff₀ hNr).mpr
  calc
    _ ≤ ∑ D ∈ E.powerset, ‖((∏ p ∈ D, (w p-1):ℝ):ℂ)*
        halaszPowerPhase t (∏ p ∈ D, (p:ℝ))*
        ∑ n ∈ Icc 1 (N/(∏ p ∈ D,p)), (f n*halaszPowerPhase t n)/
          ((finitePrimeDivisorCount P n:ℂ)+1)‖ := norm_sum_le _ _
    _ ≤ ∑ _D ∈ E.powerset, δ*(N:ℝ) := by
      apply sum_le_sum
      intro D hD
      let k := N/(∏ p ∈ D,p)
      obtain ⟨⟨hk1,hkt⟩,hk⟩ := hN D hD
      have hkN : k ≤ N := Nat.div_le_self _ _
      have hkr : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hkc : (k:ℝ)^c ≤ (N:ℝ)^c :=
        Real.rpow_le_rpow hkr.le (by exact_mod_cast hkN) hc.le
      have hb := hk f P hf hfb
        (fun p j hp hpc hpj => hsmall p j hp (hpc.trans hkc) (hpj.trans hkN))
        (fun p hp => ⟨(hP p hp).1,hkc.trans_lt (hP p hp).2⟩) t htlo (hthi.trans hkt)
      have hb' : ‖∑ n ∈ Icc 1 k, (f n*halaszPowerPhase t n)/
          ((finitePrimeDivisorCount P n:ℂ)+1)‖ ≤ δ*(N:ℝ) :=
        ((div_le_iff₀ hkr).mp hb).trans
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hkN) hδ.le)
      have hwD : ‖((∏ p ∈ D, (w p-1):ℝ):ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_prod]
        apply prod_le_one₀ (fun _ _ => abs_nonneg _)
        intro p hp
        have hwP := hw p (mem_powerset.mp hD hp)
        apply abs_le.mpr
        constructor <;> linarith
      rw [norm_mul,norm_mul,halasz_power_phase_norm,mul_one]
      exact (mul_le_mul_of_nonneg_right hwD (norm_nonneg _)).trans (by simpa using hb')
    _ = ε*(N:ℝ) := by
      simp only [sum_const,nsmul_eq_mul]
      change C*(ε/C*N)=ε*N
      field_simp
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
open scoped Classical
noncomputable def finiteWeightedCoefficient (f : ArithmeticFunction ℂ)
    (E : Finset ℕ) (w : ℕ → ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => f n*(finitePrimeWeight E w n:ℂ),by simp⟩
theorem finiteWeightedCoefficient_multiplicative (f : ArithmeticFunction ℂ)
    (hf : f.IsMultiplicative) {E : Finset ℕ} (hE : ∀ p ∈ E, p.Prime) (w : ℕ → ℝ) :
    (finiteWeightedCoefficient f E w).IsMultiplicative := by
  have hw := finitePrimeWeight_multiplicative hE w
  refine ⟨?_,?_⟩
  · change f 1*(finitePrimeWeight E w 1:ℂ)=1
    rw [hf.1,hw.1]
    simp
  · intro m n hcop
    change f (m*n)*(finitePrimeWeight E w (m*n):ℂ)=
      (f m*(finitePrimeWeight E w m:ℂ))*(f n*(finitePrimeWeight E w n:ℂ))
    rw [hf.2 hcop,hw.2 hcop,Complex.ofReal_mul]
    ring
theorem finiteWeightedCoefficient_norm (f : ArithmeticFunction ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {E : Finset ℕ} {w : ℕ → ℝ}
    (hw : ∀ p ∈ E, 0 ≤ w p ∧ w p ≤ 1) (n : ℕ) :
    ‖finiteWeightedCoefficient f E w n‖ ≤ 1 := by
  change ‖f n*(finitePrimeWeight E w n:ℂ)‖ ≤ 1
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (finitePrimeWeight_bounds hw n).1]
  exact (mul_le_mul (hf n) (finitePrimeWeight_bounds hw n).2
    (finitePrimeWeight_bounds hw n).1 zero_le_one).trans_eq (mul_one 1)
theorem finitePrimeWeight_prime_outside {E : Finset ℕ} (hE : ∀ p ∈ E, p.Prime)
    (w : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (hpE : p ∉ E) :
    finitePrimeWeight E w p = 1 := by
  simp only [finitePrimeWeight,ArithmeticFunction.coe_mk,hp.ne_zero,ite_false]
  apply prod_eq_one
  intro q hq
  apply ite_eq_right
  intro hd
  have he : q=p := ((Nat.dvd_prime hp).mp hd).resolve_left (hE q hq).ne_one
  exact hpE (he ▸ hq)
theorem finiteWeightedCoefficient_prime_outside {f : ArithmeticFunction ℂ}
    {E : Finset ℕ} (hE : ∀ p ∈ E, p.Prime) (w : ℕ → ℝ)
    {p : ℕ} (hp : p.Prime) (hpE : p ∉ E) :
    finiteWeightedCoefficient f E w p = f p := by
  change f p*(finitePrimeWeight E w p:ℂ)=f p
  rw [finitePrimeWeight_prime_outside hE w hp hpE]
  simp
end JointDickman
end OAI
end
