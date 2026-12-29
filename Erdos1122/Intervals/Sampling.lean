/-
Apache-2.0 (see ../../LICENSES/Apache-2.0.txt). Adapted for Lean 4.37.1 from
CGandGameEngineLearner/goldbach-proofs@99902c2bc14b6f097f42b8fc63f0ecc4a78bc697,
lean/Conjectures/Erdos/P1201.lean by kingsznhone, lines 19925–20141, 20439–20875, 26668–27781.
Extracted sections, module boundaries and local API repairs for Erdős #1122.

Adapted under Apache-2.0 from OpenAI math revision
3344da59991ed94f9ba711217b29c1d760badfa6,
PrimeNumberTheoremAnd MertensClassical, and Chojecki 2026.
-/
module

public import Erdos1122.Intervals.BandEnergy
public import Erdos1122.Intervals.PrimeSampling

@[expose] public section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open scoped Topology

section
namespace OAI
namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
open scoped Classical
theorem integral_norm_sum_sq_le_card {ι : Type*} (K : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ k ∈ K, Continuous (F k)) {T : ℝ} (hT : 0 ≤ T)
    {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T) :
    (∫ t in E, ‖∑ k ∈ K, F k t‖^2) ≤
      (K.card:ℝ)*∑ k ∈ K, ∫ t in E, ‖F k t‖^2 := by
  have hi k hk := mrt_continuous_square_integrable (hF k hk) hT hE
  calc
    _ ≤ ∫ t in E, (K.card:ℝ)*∑ k ∈ K, ‖F k t‖^2 := by
      apply setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _) _
        ((integrable_finsetSum K hi).const_mul _)
      intro t _
      exact mrt_norm_sum_sq_le_card K (fun k => F k t)
    _ = _ := by rw [integral_const_mul,integral_finsetSum K hi]
theorem auxiliary_band_energy {κ : Type*} [DecidableEq κ]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (K : Finset κ) (bin : ℕ → κ) (hbin : ∀ p ∈ P, bin p ∈ K)
    (lower : κ → ℝ) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P, lower (bin p) ≤ p ∧ (p:ℝ) ≤ δ*lower (bin p))
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : OneBounded F)
    {T : ℝ} (hT : 0 < T) {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T) :
    (∫ t in E, ‖angularMellinPolynomial (Ioc N (2*N))
      (mrtTypicalCoefficient ({()} : Finset Unit) (fun _ => P) F) t‖^2) ≤
      2816*Real.exp 1*(T/N+1)*
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2+(δ-1))+
      2*(K.card:ℝ)*∑ k ∈ K, ∫ t in E,
        ‖mrtExponentialPolynomial (P.filter (fun p => bin p=k))
          (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t*
          mrtCofactorPolynomial P F N (lower k) t‖^2 := by
  let G : κ → ℝ → ℂ := fun k t =>
    mrtExponentialPolynomial (P.filter (fun p => bin p=k))
      (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t*
      mrtCofactorPolynomial P F N (lower k) t
  have hG k : Continuous (G k) :=
    (mrtExponentialPolynomial_continuous _ _ _).mul (mrtCofactorPolynomial_continuous _ _ _ _)
  have herr := mrt_typical_general_prime_mean_square ({()} : Finset Unit) (fun _ => P)
    (fun _ _ => hP) (by simpa only [coe_singleton] using Set.pairwiseDisjoint_singleton () (fun _ : Unit => P))
    (mem_singleton_self ()) (fun p => lower (bin p)) hN hδ hδ2 hL F hF hFb hT
  have hempty : mrtTypicalCoefficient (∅ : Finset Unit) (fun _ => P) F=F := by
    funext n
    simp [mrtTypicalCoefficient,mrtTypical]
  simp only [Finset.erase_singleton] at herr
  rw [hempty] at herr
  simp_rw [mrt_extracted_prime_bins K P bin hbin lower N F F] at herr
  have hs := mrt_restricted_energy_split
    (angularMellinPolynomial (Ioc N (2*N))
      (mrtTypicalCoefficient ({()} : Finset Unit) (fun _ => P) F))
    (fun t => ∑ k ∈ K,G k t) (angularMellinPolynomial_continuous _ _)
    (continuous_finsetSum K (fun k _ => hG k)) hT.le hE
  have hsum := integral_norm_sum_sq_le_card K G (fun k _ => hG k) hT.le hE
  change (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N))
    (mrtTypicalCoefficient ({()} : Finset Unit) (fun _ => P) F) t-
    ∑ k ∈ K,G k t‖^2) ≤ _ at herr
  change _ ≤ _ + 2*(K.card:ℝ)*∑ k ∈ K, ∫ t in E, ‖G k t‖^2
  linarith
theorem auxiliary_band_full_energy {κ : Type*} [DecidableEq κ]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (K : Finset κ) (bin : ℕ → κ) (hbin : ∀ p ∈ P, bin p ∈ K)
    (lower : κ → ℝ) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P, lower (bin p) ≤ p ∧ (p:ℝ) ≤ δ*lower (bin p))
    (F : ℕ → ℂ) (hF : Multiplicative F) (hFb : ∀ n, ‖F n‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T) :
    (∫ t in E, ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2) ≤
      5632*Real.exp 1*(T/N+1)*
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2+(δ-1))+
      4*(K.card:ℝ)*(∑ k ∈ K, ∫ t in E,
        ‖mrtExponentialPolynomial (P.filter (fun p => bin p=k))
          (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t*
          mrtCofactorPolynomial P F N (lower k) t‖^2)+
      16*Real.exp 1*(T/N+2)*
        (((Ioc N (2*N)).filter (mrtPrimeAvoids P)).card:ℝ)/N := by
  classical
  have heq : (fun n => @ite ℂ (¬mrtPrimeAvoids P n) (Classical.propDecidable _) (F n) 0) =
      mrtTypicalCoefficient ({()} : Finset Unit) (fun _ => P) F := by
    funext n
    have hh : mrtTypical ({()} : Finset Unit) (fun _ => P) n ↔ ¬mrtPrimeAvoids P n := by
      simp [mrtTypical,mrtPrimeAvoids]
    by_cases h : mrtPrimeAvoids P n <;> simp [mrtTypicalCoefficient,hh,h]
  have hrestore := angularMellin_energy_of_restriction (fun n => ¬mrtPrimeAvoids P n)
    F hFb hN hT hE
  rw [heq] at hrestore
  simp only [not_not] at hrestore
  have haux := auxiliary_band_energy P hP K bin hbin lower hN hδ hδ2 hL
    F hF (fun n _ => hFb n) hT hE
  linarith
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology
theorem next_band_log_le_lower_sq {P Q : ℝ} (hP : 1 ≤ Real.log P)
    (hQ : 1 ≤ Real.log Q) {j : ℕ} (hj : 8 ≤ j) :
    Real.log (mrtBandUpper Q (j+1)) ≤ (Real.log (mrtBandLower P Q j))^2 := by
  have hj4 : (4:ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
  have hj0 : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
  have hstep : ((j+1:ℕ):ℝ) ≤ 2*(j:ℝ) := by push_cast; linarith
  have htwo : (2:ℝ)^(4*j+6) ≤ (j:ℝ)^(4*j-6) := by
    calc
      _ ≤ (2:ℝ)^(2*(4*j-6)) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (4:ℝ)^(4*j-6) := by rw [pow_mul]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hj4 _
  have hp : ((j+1:ℕ):ℝ)^(4*(j+1)+2) ≤ (j:ℝ)^(8*j) := by
    calc
      _ = ((j+1:ℕ):ℝ)^(4*j+6) := by congr 1
      _ ≤ (2*(j:ℝ))^(4*j+6) := pow_le_pow_left₀ (by positivity) hstep _
      _ = (2:ℝ)^(4*j+6)*(j:ℝ)^(4*j+6) := mul_pow _ _ _
      _ ≤ (j:ℝ)^(4*j-6)*(j:ℝ)^(4*j+6) :=
        mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = (j:ℝ)^(8*j) := by rw [← pow_add]; congr 1; omega
  have hqpow : (Real.log Q)^(j+1) ≤ (Real.log Q)^(2*(j-1)) :=
    pow_le_pow_right₀ hQ (by omega)
  have hpp : 1 ≤ (Real.log P)^2 := one_le_pow₀ hP
  simp only [mrtBandUpper,mrtBandLower,Real.log_exp]
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
  have hprod := mul_le_mul hp hqpow (by positivity) (by positivity)
  have he1 : 4*j*2=8*j := by omega
  rw [he1]
  simpa only [Nat.mul_comm] using hprod.trans
    (le_mul_of_one_le_right
      (show 0 ≤ (j:ℝ)^(8*j)*(Real.log Q)^(2*(j-1)) by positivity) hpp)
theorem last_selected_band_lower (P Q : ℝ) (hP : 1 ≤ Real.log P)
    (hQ : 1 ≤ Real.log Q) :
    ∀ᶠ X : ℝ in atTop, let J := mellinBandCount Q (Real.sqrt (Real.log X)) hQ
      8 ≤ J ∧ (Real.log X)^(1/4:ℝ) ≤ Real.log (mrtBandLower P Q J) := by
  have hJ := (mellinBandCount_tendsto Q hQ).comp
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [hJ.eventually (eventually_ge_atTop 8),eventually_ge_atTop 1]
    with X hXJ hX
  dsimp only
  let J := mellinBandCount Q (Real.sqrt (Real.log X)) hQ
  refine ⟨hXJ,?_⟩
  have hl := (mellinBandCount_next Q (Real.sqrt (Real.log X)) hQ).le.trans
    (next_band_log_le_lower_sq hP hQ hXJ)
  have hL : 0 ≤ Real.log (mrtBandLower P Q J) := by
    simp only [mrtBandLower,Real.log_exp]
    positivity
  have hs : Real.sqrt (Real.sqrt (Real.log X)) ≤ Real.log (mrtBandLower P Q J) :=
    (Real.sqrt_le_iff).mpr ⟨hL,hl⟩
  have he : Real.sqrt (Real.sqrt (Real.log X)) = (Real.log X)^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (Real.log_nonneg hX)]
    norm_num
  rwa [he] at hs
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem mellin_endpoint_scales : ∀ᶠ X : ℝ in atTop, ∀ L : ℝ,
    Real.exp ((Real.log X)^(1/4:ℝ)-1) ≤ L → L ≤ Real.exp (Real.sqrt (Real.log X)) →
    let M := ⌈2*L⌉₊
    2 ≤ M ∧ 1 ≤ Real.log (M:ℝ) ∧ (Real.log X)^100 ≤ (M:ℝ) ∧
      (M:ℝ) ≤ X^(1/100:ℝ) := by
  have hpow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp Real.tendsto_log_atTop
  have hlim : Tendsto (fun X : ℝ => 100*Real.log (Real.log X)/(Real.log X)^(1/4:ℝ))
      atTop (𝓝 0) := by
    have hh := ((log_power_div_power_tendsto_zero 1 (by norm_num : (0:ℝ)<1/4)).comp
      Real.tendsto_log_atTop).const_mul 100
    simpa only [Function.comp_def,Real.rpow_one,mul_zero,mul_div_assoc] using hh
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 100000),
    hpow.eventually (eventually_ge_atTop 2),
    hlim.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1/2)),
    eventually_gt_atTop (0:ℝ)] with X hlog hpowX hlimX hX
  change 2 ≤ (Real.log X)^(1/4:ℝ) at hpowX
  intro L hLlo hLhi M
  have hlog0 : 0 < Real.log X := by linarith
  have hp0 : 0 < (Real.log X)^(1/4:ℝ) := Real.rpow_pos_of_pos hlog0 _
  have hb := (div_le_iff₀ hp0).mp hlimX
  have hlowlog : 100*Real.log (Real.log X) ≤ (Real.log X)^(1/4:ℝ)-1 := by
    linarith
  have hLe : Real.exp 1 ≤ L := (Real.exp_le_exp.mpr (by linarith)).trans hLlo
  have hL1 : 1 ≤ L := (Real.one_le_exp (by norm_num : (0:ℝ)≤1)).trans hLe
  have hMlo : 2*L ≤ (M:ℝ) := Nat.le_ceil _
  have hMhi : (M:ℝ) ≤ 3*L := by
    have hh := Nat.ceil_lt_add_one (show 0≤2*L by positivity)
    dsimp [M]
    linarith
  have hM0 : 0 < (M:ℝ) := by linarith
  refine ⟨by exact_mod_cast (show (2:ℝ)≤M by linarith),?_,?_,?_⟩
  · have hh := Real.log_le_log (Real.exp_pos 1) (hLe.trans (by linarith : L≤(M:ℝ)))
    simpa only [Real.log_exp] using hh
  · have he : (Real.log X)^100 = Real.exp (100*Real.log (Real.log X)) := by
      rw [show Real.exp (100*Real.log (Real.log X)) =
        (Real.exp (Real.log (Real.log X)))^100 by
          simpa using Real.exp_natCast_mul 100 (Real.log (Real.log X)),
        Real.exp_log hlog0]
    rw [he]
    exact ((Real.exp_le_exp.mpr hlowlog).trans hLlo).trans (by linarith)
  · have hs : Real.sqrt (Real.log X) ≤ Real.log X/200 := by
      apply (Real.sqrt_le_iff).mpr
      constructor
      · positivity
      · have hm := mul_nonneg (show 0≤Real.log X-40000 by linarith) hlog0.le
        nlinarith
    have hlog3 : Real.log 3 ≤ 2 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
      linarith
    have he : 3*Real.exp (Real.sqrt (Real.log X)) ≤ X^(1/100:ℝ) := by
      rw [Real.rpow_def_of_pos hX,show (3:ℝ)=Real.exp (Real.log 3) by
        rw [Real.exp_log (by norm_num : (0:ℝ)<3)],← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    exact hMhi.trans ((mul_le_mul_of_nonneg_left hLhi (by norm_num)).trans he)
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
open scoped Classical
theorem fixed_prime_moment_large_bound (r : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ a : ℝ, Real.exp 1 ≤ a → ∀ Q : Finset ℕ,
      (∀ p ∈ Q, p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*a) →
      ∀ f : ℕ → ℂ, OneBounded f → ∀ U : Finset ℝ,
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → 1 ≤ |x-y|) →
      (∀ t ∈ U, |t| ≤ a^r) → ∀ V : ℝ, 0 < V →
      (∀ t ∈ U, V ≤ ‖mrtExponentialPolynomial Q (fun p => f p/(p:ℂ))
        (fun p => -Real.log (p:ℝ)) t‖) →
      (U.card:ℝ) ≤ C*(Real.log a)^2/V^(2*r) := by
  obtain ⟨D,hD,hmass⟩ := prime_reciprocal_square_mass
  let C := 8*Real.exp 1*(2+(3:ℝ)^r)*(2+9*(r:ℝ)^2)*(r.factorial:ℝ)*D^r
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro a ha Q hQ f hf U hsep hU V hV hlarge
  have ha1 : 1 ≤ a := (Real.one_le_exp (by norm_num : (0:ℝ)≤1)).trans ha
  have ha0 : 0 < a := by linarith
  have ha2 : 2 ≤ a := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hlog : 1 ≤ Real.log a := by simpa using Real.log_le_log (Real.exp_pos 1) ha
  let M := ⌈2*a⌉₊
  have hMlo : 2*a ≤ (M:ℝ) := Nat.le_ceil _
  have hMhi : (M:ℝ) ≤ 3*a := by
    have hh := Nat.ceil_lt_add_one (show 0≤2*a by positivity)
    dsimp [M]
    linarith
  have hM0 : 0 < (M:ℝ) := by linarith
  have hcoeff : (∑ p ∈ Q, ‖f p/(p:ℂ)‖^2) ≤ D/a := by
    calc
      _ ≤ ∑ p ∈ Q, 1/(p:ℝ)^2 := by
        apply sum_le_sum
        intro p hp
        rw [norm_div,Complex.norm_natCast,div_pow]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        nlinarith [hf p (hQ p hp).1.pos,norm_nonneg (f p)]
      _ ≤ D/(a*Real.log a) := hmass a ha2 Q hQ
      _ ≤ D/a := div_le_div_of_nonneg_left hD.le ha0 (by nlinarith)
  have hbound := mrt_prime_large_values Q (fun p => f p/(p:ℂ)) M r
    (fun p hp => (hQ p hp).1)
    (fun p hp => by exact_mod_cast (hQ p hp).2.2.trans hMlo) U
    (show 0 ≤ a^r by positivity) hV hU hsep hlarge
  have hpow : ((M^r:ℕ):ℝ) ≤ (3:ℝ)^r*a^r := by
    simpa only [Nat.cast_pow,mul_pow] using pow_le_pow_left₀ hM0.le hMhi r
  have hfirst : a^r+1+((M^r:ℕ):ℝ) ≤ (2+(3:ℝ)^r)*a^r := by
    have hh : 1 ≤ a^r := one_le_pow₀ ha1
    nlinarith
  have hlogM : 0 ≤ Real.log (M:ℝ) := Real.log_nonneg (by linarith)
  have hlogMu : Real.log (M:ℝ) ≤ 3*Real.log a := by
    have hh := Real.log_le_log hM0 hMhi
    rw [Real.log_mul (by norm_num : (3:ℝ)≠0) ha0.ne'] at hh
    have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
    linarith
  have hsecond : 2+(Real.log ((M^r:ℕ):ℝ))^2 ≤ (2+9*(r:ℝ)^2)*(Real.log a)^2 := by
    rw [Nat.cast_pow,Real.log_pow]
    have hp := pow_le_pow_left₀ hlogM hlogMu 2
    have hm := mul_le_mul_of_nonneg_left hp (sq_nonneg (r:ℝ))
    nlinarith [sq_nonneg (Real.log a-1),sq_nonneg (r:ℝ)]
  apply hbound.trans
  apply div_le_div_of_nonneg_right _ (pow_nonneg hV.le _)
  calc
    _ ≤ (8*Real.exp 1*((2+(3:ℝ)^r)*a^r)*
        ((2+9*(r:ℝ)^2)*(Real.log a)^2)*(r.factorial:ℝ))*(D/a)^r := by
      gcongr
    _ = C*(Real.log a)^2 := by
      dsimp [C]
      rw [div_pow]
      field_simp
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
theorem subsquare_prime_samples : ∀ᶠ X : ℝ in atTop,
    ∀ (M r : ℕ), 2 ≤ M → (M:ℝ)^r ≤ X → X ≤ (M:ℝ)^(r+1) →
      (M:ℝ) ≤ X^(1/100:ℝ) →
      ∀ (P : Finset ℕ) (a : ℕ → ℂ), (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ M) →
      ∀ (T V : ℝ), 0 ≤ T → T ≤ X → 0 < V →
      (r:ℝ)*(∑ p ∈ P, ‖a p‖^2) ≤ (M:ℝ)^(-5/8:ℝ)*V^2 →
      ∀ U : Finset ℝ, (∀ t ∈ U, |t| ≤ T) →
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → 1 ≤ |x-y|) →
      (∀ t ∈ U, V ≤ ‖mrtExponentialPolynomial P a (fun p => -Real.log (p:ℝ)) t‖) →
      (U.card:ℝ) ≤ X^(5/12:ℝ) := by
  have hlim : Tendsto (fun X : ℝ => 72*Real.exp 1*(Real.log X)^2/X^(17/480:ℝ))
      atTop (𝓝 0) := by
    have hh := (log_power_div_power_tendsto_zero 2 (by norm_num : (0:ℝ)<17/480)).const_mul
      (72*Real.exp 1)
    simpa only [Real.rpow_ofNat,mul_zero,mul_div_assoc] using hh
  filter_upwards [eventually_ge_atTop (Real.exp 1),
    hlim.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1))] with X hX hbudget
  intro M r hM hMX hXM hscale P a hP ha T V hT hTX hV hmass U hU hsep hlarge
  have hX0 : 0 < X := (Real.exp_pos 1).trans_le hX
  have hX1 : 1 ≤ X := (Real.one_le_exp (by norm_num : (0:ℝ)≤1)).trans hX
  have hlog : 1 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos 1) hX
  have hM0 : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hM1 : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1≤M by omega)
  have hp1 : 1 ≤ (M:ℝ)^r := one_le_pow₀ hM1
  have hlogM : 0 ≤ Real.log ((M:ℝ)^r) := Real.log_nonneg hp1
  have hlogMX : Real.log ((M:ℝ)^r) ≤ Real.log X :=
    Real.log_le_log (by positivity) hMX
  have hs : 2+(Real.log ((M:ℝ)^r))^2 ≤ 3*(Real.log X)^2 := by
    nlinarith [pow_le_pow_left₀ hlogM hlogMX 2]
  have hquot : X/(M:ℝ) ≤ (M:ℝ)^r := by
    apply (div_le_iff₀ hM0).mpr
    simpa only [pow_succ] using hXM
  have hdecay : ((M:ℝ)^(-5/8:ℝ))^r ≤ X^(-99/160:ℝ) := by
    rw [Real.rpow_pow_comm hM0.le]
    calc
      _ ≤ (X/(M:ℝ))^(-5/8:ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hquot (by norm_num)
      _ = X^(-5/8:ℝ)*(M:ℝ)^(5/8:ℝ) := by
        rw [Real.div_rpow hX0.le hM0.le,div_eq_mul_inv,← Real.rpow_neg hM0.le]
        norm_num
      _ ≤ X^(-5/8:ℝ)*(X^(1/100:ℝ))^(5/8:ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM0.le hscale (by norm_num)) (by positivity)
      _ = _ := by rw [← Real.rpow_mul hX0.le,← Real.rpow_add hX0]; norm_num
  have hh := mrt_prime_large_values_geometric P a M r hP ha U hT hV hmass hU hsep hlarge
  simp only [Nat.cast_pow] at hh
  apply hh.trans
  calc
    _ ≤ (8*Real.exp 1*(3*X)*(3*(Real.log X)^2))*X^(-99/160:ℝ) := by
      gcongr
      linarith
    _ = (72*Real.exp 1*(Real.log X)^2/X^(17/480:ℝ))*X^(5/12:ℝ) := by
      have hd : (72*Real.exp 1*(Real.log X)^2/X^(17/480:ℝ)) =
          (72*Real.exp 1*(Real.log X)^2)*X^(-17/480:ℝ) := by
        rw [show (-17/480:ℝ)= -(17/480:ℝ) by ring,Real.rpow_neg hX0.le]
        rfl
      rw [hd]
      have he : X*X^(-99/160:ℝ)=X^(-17/480:ℝ)*X^(5/12:ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one X]
        rw [← Real.rpow_add hX0,← Real.rpow_add hX0]
        norm_num
      linear_combination (norm := ring_nf) (72*Real.exp 1*(Real.log X)^2)*he
    _ ≤ X^(5/12:ℝ) := mul_le_of_le_one_left (by positivity) hbudget
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
open scoped Classical
noncomputable def growingPrimeMoment (X M : ℝ) : ℕ := ⌊Real.log X/Real.log M⌋₊
theorem growingPrimeMoment_bounds {X M : ℝ} (hX : 1 ≤ X) (hM : 1 ≤ Real.log M)
    (hM0 : 0 < M) :
    M^(growingPrimeMoment X M) ≤ X ∧
      X ≤ M^(growingPrimeMoment X M+1) ∧
      (growingPrimeMoment X M:ℝ) ≤ Real.log X := by
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hlogM : 0 < Real.log M := by linarith
  have hX0 : 0 < X := by linarith
  have hfloor := Nat.floor_le (div_nonneg hlogX hlogM.le)
  have hceil := Nat.lt_floor_add_one (Real.log X/Real.log M)
  refine ⟨?_,?_,?_⟩
  · rw [← Real.rpow_natCast,Real.rpow_def_of_pos hM0]
    calc
      _ ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr (by
        have hh := (le_div_iff₀ hlogM).mp hfloor
        dsimp [growingPrimeMoment]
        nlinarith)
      _ = X := Real.exp_log hX0
  · rw [← Real.rpow_natCast,Real.rpow_def_of_pos hM0]
    calc
      X = Real.exp (Real.log X) := (Real.exp_log hX0).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have hh := (div_lt_iff₀ hlogM).mp hceil
        dsimp [growingPrimeMoment]
        push_cast
        linarith)
  · exact hfloor.trans (div_le_self hlogX hM)
theorem growing_moment_mass {X M V : ℝ} {r : ℕ}
    (hlog : 3 ≤ Real.log X) (hM : 0 < M) (hlarge : (Real.log X)^100 ≤ M)
    (hr : (r:ℝ) ≤ Real.log X) (hV : M^(-1/6:ℝ) ≤ V)
    {A : ℝ} (hA : A ≤ 9/M) :
    (r:ℝ)*A ≤ M^(-5/8:ℝ)*V^2 := by
  have hl0 : 0 < Real.log X := by linarith
  have hroot : (Real.log X)^(25/6:ℝ) ≤ M^(1/24:ℝ) := by
    have hh := Real.rpow_le_rpow (pow_nonneg hl0.le 100) hlarge (by norm_num : (0:ℝ)≤1/24)
    rw [← Real.rpow_natCast,← Real.rpow_mul hl0.le] at hh
    norm_num at hh
    exact hh
  have hcube : (Real.log X)^3 ≤ (Real.log X)^(25/6:ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hlow : 9*Real.log X ≤ M^(1/24:ℝ) := by
    have hp : 0 ≤ (Real.log X)*((Real.log X)-3)*((Real.log X)+3) := by positivity
    have hh : 9*Real.log X ≤ (Real.log X)^3 := by nlinarith
    exact hh.trans (hcube.trans hroot)
  have hnum : (r:ℝ)*9 ≤ M^(1/24:ℝ) := by linarith
  have hpow : M^(-1/3:ℝ) ≤ V^2 := by
    have hh := pow_le_pow_left₀ (Real.rpow_nonneg hM.le (-1/6:ℝ)) hV 2
    rw [← Real.rpow_mul_natCast hM.le] at hh
    norm_num at hh
    simpa only [neg_div] using hh
  calc
    (r:ℝ)*A ≤ (r:ℝ)*(9/M) := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg r)
    _ ≤ M^(1/24:ℝ)/M := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hnum hM.le
    _ = M^(-5/8:ℝ)*M^(-1/3:ℝ) := by
      rw [← Real.rpow_sub_one hM.ne',← Real.rpow_add hM]
      norm_num
    _ ≤ M^(-5/8:ℝ)*V^2 := mul_le_mul_of_nonneg_left hpow (by positivity)
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
theorem prime_block_reciprocal_mass (M : ℕ) (hM : 0 < M) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ (M:ℝ)/3 ≤ (p:ℝ) ∧ p ≤ M)
    (f : ℕ → ℂ) (hf : OneBounded f) :
    (∑ p ∈ P, ‖f p/(p:ℂ)‖^2) ≤ 9/(M:ℝ) := by
  have hMr : 0 < (M:ℝ) := by exact_mod_cast hM
  have hcard : (P.card:ℝ) ≤ M := by
    have hs : P ⊆ Icc 1 M := fun p hp => mem_Icc.mpr ⟨(hP p hp).1.pos,(hP p hp).2.2⟩
    have hh := card_le_card hs
    simpa using (show (P.card:ℝ) ≤ ((Icc 1 M).card:ℝ) by exact_mod_cast hh)
  calc
    _ ≤ ∑ _p ∈ P, (3/(M:ℝ))^2 := by
      apply sum_le_sum
      intro p hp
      have hpr : 0 < (p:ℝ) := by exact_mod_cast (hP p hp).1.pos
      rw [norm_div,Complex.norm_natCast]
      apply pow_le_pow_left₀ (by positivity)
      apply (div_le_div_of_nonneg_right (hf p (hP p hp).1.pos) hpr.le).trans
      apply (div_le_div_iff₀ hpr hMr).mpr
      linarith [(hP p hp).2.1]
    _ = (P.card:ℝ)*(3/(M:ℝ))^2 := by simp
    _ ≤ (M:ℝ)*(3/(M:ℝ))^2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = 9/(M:ℝ) := by field_simp; norm_num
theorem growing_prime_samples : ∀ᶠ X : ℝ in atTop,
    ∀ M : ℕ, 2 ≤ M → 1 ≤ Real.log (M:ℝ) →
      (Real.log X)^100 ≤ (M:ℝ) → (M:ℝ) ≤ X^(1/100:ℝ) →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ (M:ℝ)/3 ≤ (p:ℝ) ∧ p ≤ M) →
      ∀ f : ℕ → ℂ, OneBounded f → ∀ V : ℝ, 0 < V → (M:ℝ)^(-1/6:ℝ) ≤ V →
      ∀ U : Finset ℝ, (∀ t ∈ U, |t| ≤ X) →
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → 1 ≤ |x-y|) →
      (∀ t ∈ U, V ≤ ‖mrtExponentialPolynomial P (fun p => f p/(p:ℂ))
        (fun p => -Real.log (p:ℝ)) t‖) → (U.card:ℝ) ≤ X^(5/12:ℝ) := by
  filter_upwards [subsquare_prime_samples,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 3),eventually_ge_atTop 1]
    with X hX hlogX hX1
  intro M hM hlogM hlarge hscale P hP f hf V hV hMV U hU hsep hlargeU
  have hM0 : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by omega)
  obtain ⟨hlo,hhi,hr⟩ := growingPrimeMoment_bounds hX1 hlogM hM0
  apply hX M (growingPrimeMoment X M) hM hlo hhi hscale P
    (fun p => f p/(p:ℂ)) (fun p hp => (hP p hp).1) (fun p hp => (hP p hp).2.2)
    X V (by linarith) le_rfl hV _ U hU hsep hlargeU
  exact growing_moment_mass hlogX hM0 hlarge hr hMV
    (prime_block_reciprocal_mass M (by omega) P hP f hf)
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
set_option maxRecDepth 10000 in
theorem last_band_bin_samples (P Q : ℝ) (_hP : 2*Real.exp 1 ≤ P)
    (_hPQ : P ≤ Q) (hlogP : 1 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hH : 2 ≤ mrtBaseResolution P Q (1/12)) :
    ∀ᶠ X : ℝ in atTop, let J := mellinBandCount Q (Real.sqrt (Real.log X)) hQ
      let D := canonicalMellinBands P Q (1/12)
      0 < J ∧ ∀ k ∈ D.bins (J-1), ∀ f : ℕ → ℂ, OneBounded f →
        ∀ U : Finset ℝ, (∀ t ∈ U, |t| ≤ X) →
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → 1 ≤ |x-y|) →
        (∀ t ∈ U, D.threshold (J-1) k ≤ ‖D.polynomial f (J-1) k t‖) →
        (U.card:ℝ) ≤ X^(5/12:ℝ) := by
  filter_upwards [last_selected_band_lower P Q hlogP hQ,mellin_endpoint_scales,
    growing_prime_samples,eventually_ge_atTop 1] with X hlast hscale hsamples hX1
  let J := mellinBandCount Q (Real.sqrt (Real.log X)) hQ
  let D := canonicalMellinBands P Q (1/12)
  change 8 ≤ J ∧ (Real.log X)^(1/4:ℝ) ≤ Real.log (mrtBandLower P Q J) at hlast
  have hJ : 0 < J := by omega
  have hJid : J-1+1=J := by omega
  refine ⟨hJ,?_⟩
  intro k hk f hf U hU hsep hlarge
  change k ∈ D.bins (J-1) at hk
  change ∀ t ∈ U, D.threshold (J-1) k ≤ ‖D.polynomial f (J-1) k t‖ at hlarge
  let H := mrtResolution P Q (1/12) J
  let L := mrtPrimeLogLower H k
  let M := ⌈2*L⌉₊
  have hH2 : 2 ≤ H := by
    simpa only [hJid] using canonical_resolution_ge_two hH (J-1)
  have hH0 : 0 < H := by linarith
  have hk' : k ∈ mrtLogBins H (mrtBandLower P Q J) (mrtBandUpper Q J) := by
    change k ∈ mrtLogBins (mrtResolution P Q (1/12) (J-1+1))
      (mrtBandLower P Q (J-1+1)) (mrtBandUpper Q (J-1+1)) at hk
    simpa only [hJid] using hk
  have hp0 : 0 < mrtBandLower P Q J := Real.exp_pos _
  have hu1 : 1 ≤ mrtBandUpper Q J := by
    unfold mrtBandUpper
    apply Real.one_le_exp
    positivity
  have hends := mrt_log_bin_endpoints (show 1≤H by linarith) hp0 hu1 hk'
  change Real.exp (-1)*mrtBandLower P Q J ≤ L ∧ L ≤ mrtBandUpper Q J at hends
  have hLl : Real.exp ((Real.log X)^(1/4:ℝ)-1) ≤ L := by
    apply le_trans (b := Real.exp (Real.log (mrtBandLower P Q J)-1))
    · exact Real.exp_le_exp.mpr (by linarith [hlast.2])
    · have he : Real.exp (Real.log (mrtBandLower P Q J)-1) =
          Real.exp (-1)*mrtBandLower P Q J := by
        rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hp0,mul_comm]
      rw [he]
      exact hends.1
  have hLu : L ≤ Real.exp (Real.sqrt (Real.log X)) := hends.2.trans
    (by simpa only [hJid] using mellinBandCount_good Q _ hQ (show J-1<J by omega))
  obtain ⟨hM2,hlogM,hMlarge,hMsmall⟩ := hscale L hLl hLu
  have hMlo : 2*L ≤ (M:ℝ) := Nat.le_ceil _
  have hL1 : 1 ≤ L := mrt_prime_log_lower_one hH0 k
  have hMhi : (M:ℝ) ≤ 3*L := by
    have hh := Nat.ceil_lt_add_one (show 0≤2*L by positivity)
    dsimp [M]
    linarith
  have hV : (M:ℝ)^(-1/6:ℝ) ≤ D.threshold (J-1) k := by
    have hM0 : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by omega)
    have hl0 : 0 ≤ Real.log L := Real.log_nonneg hL1
    have hlM : Real.log L ≤ Real.log (M:ℝ) := Real.log_le_log (by linarith) (by linarith)
    have he := (mrtFrequencyExponent_bounds (by norm_num : (0:ℝ)≤1/12) (J-1)).2
    dsimp only [D,canonicalMellinBands]
    rw [hJid]
    change (M:ℝ)^(-1/6:ℝ) ≤ Real.exp (-mrtFrequencyExponent (1/12) (J-1)*Real.log L)
    rw [Real.rpow_def_of_pos hM0]
    apply Real.exp_le_exp.mpr
    nlinarith
  apply hsamples M hM2 hlogM hMlarge hMsmall
    ((D.primes (J-1)).filter (fun p => D.bin (J-1) p=k)) _ f hf
    (D.threshold (J-1) k) (Real.exp_pos _) hV U hU hsep hlarge
  intro p hp
  obtain ⟨hp,hpk⟩ := mem_filter.mp hp
  have hpprime : p.Prime := mrtPrimeBand_prime hp
  have hb := mrt_log_bin_prime_support hH2 hpprime.one_le
  have hpk' : mrtPrimeLogBin H p=k := by simpa only [D,canonicalMellinBands,hJid,H] using hpk
  rw [hpk'] at hb
  change L ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*L at hb
  refine ⟨hpprime,by linarith,?_⟩
  exact_mod_cast hb.2.trans hMlo
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
theorem last_selected_bin_count (P Q η : ℝ) (hQ : 1 ≤ Real.log Q) :
    ∀ᶠ X : ℝ in atTop, let J := mellinBandCount Q (Real.sqrt (Real.log X)) hQ
      ((canonicalMellinBands P Q η).bins (J-1)).card ≤
        mrtBaseResolution P Q η*(Real.log X)^2+1 := by
  have hJ := (mellinBandCount_tendsto Q hQ).comp
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [hJ.eventually (eventually_ge_atTop 1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X hJX hlogX
  let J := mellinBandCount Q (Real.sqrt (Real.log X)) hQ
  have hJ1 : 1 ≤ J := hJX
  have hJid : J-1+1=J := by omega
  let U := mrtBandUpper Q J
  let H := mrtResolution P Q η J
  have hH0 : 0 ≤ H := (mrtResolution_pos P Q η hJ1).le
  have hU1 : 1 ≤ U := by
    dsimp [U,mrtBandUpper]
    apply Real.one_le_exp
    positivity
  have hsmallU : U ≤ Real.exp (Real.sqrt (Real.log X)) := by
    simpa only [hJid] using mellinBandCount_good Q _ hQ (show J-1<J by omega)
  have hlogU : Real.log U ≤ Real.sqrt (Real.log X) := by
    have hh := Real.log_le_log (by linarith : 0<U) hsmallU
    simpa only [Real.log_exp] using hh
  have hJs : (J:ℝ) ≤ Real.sqrt (Real.log X) :=
    (mrt_band_index_le_log_upper Q J hJ1 hQ).trans hlogU
  have hJsq : (J:ℝ)^2 ≤ Real.log X := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg J) hJs 2
    simpa only [Real.sq_sqrt (by linarith : 0≤Real.log X)] using hh
  have hsqrt : Real.sqrt (Real.log X) ≤ Real.log X := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · linarith
    · nlinarith
  have hHle : H ≤ mrtBaseResolution P Q η*Real.log X := by
    dsimp [H,mrtResolution]
    nlinarith [mrtBaseResolution_pos P Q η]
  have hc := mrt_log_bin_card (P := mrtBandLower P Q J) hH0 hU1
  change ((Icc ⌊H*Real.log (mrtBandLower P Q J)⌋₊ ⌊H*Real.log U⌋₊).card:ℝ) ≤
    H*Real.log U+1 at hc
  change (((canonicalMellinBands P Q η).bins (J-1)).card:ℝ) ≤ _
  simp only [canonicalMellinBands,hJid]
  change ((Icc ⌊H*Real.log (mrtBandLower P Q J)⌋₊ ⌊H*Real.log U⌋₊).card:ℝ) ≤ _
  apply hc.trans
  have hb := mul_le_mul hHle (hlogU.trans hsqrt) (Real.log_nonneg hU1)
    (mul_nonneg (mrtBaseResolution_pos P Q η).le (by linarith : 0≤Real.log X))
  nlinarith
theorem canonical_exceptional_samples (P Q : ℝ) (hP : 2*Real.exp 1 ≤ P)
    (hPQ : P ≤ Q) (hlogP : 1 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hH : 2 ≤ mrtBaseResolution P Q (1/12)) :
    ∀ᶠ X : ℝ in atTop, let J := mellinBandCount Q (Real.sqrt (Real.log X)) hQ
      let D := canonicalMellinBands P Q (1/12)
      ∀ f : ℕ → ℂ, OneBounded f → ∀ S : Finset ℝ,
      (∀ t ∈ S, |t| ≤ X) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|) →
      (∀ t ∈ S, t ∈ mrtNoSmallBand D.bins (D.polynomial f) D.threshold J) →
      (S.card:ℝ) ≤ (mrtBaseResolution P Q (1/12)*(Real.log X)^2+1)*X^(5/12:ℝ) := by
  filter_upwards [last_band_bin_samples P Q hP hPQ hlogP hQ hH,
    last_selected_bin_count P Q (1/12) hQ, eventually_ge_atTop (1 : ℝ)] with X hbin hcount hX
  let J := mellinBandCount Q (Real.sqrt (Real.log X)) hQ
  let D := canonicalMellinBands P Q (1/12)
  change 0<J ∧ _ at hbin
  dsimp only
  intro f hf S hS hsep hres
  let E := fun k => S.filter (fun t => D.threshold (J-1) k ≤ ‖D.polynomial f (J-1) k t‖)
  have hcover : S ⊆ (D.bins (J-1)).biUnion E := by
    intro t ht
    obtain ⟨k,hk,hkt⟩ := mrt_no_small_band_large_witness D.bins (D.polynomial f) D.threshold
      (show J-1<J by omega) (hres t ht)
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨ht,hkt.le⟩⟩
  have hbound (k : ℕ) (hk : k ∈ D.bins (J-1)) : ((E k).card:ℝ) ≤ X^(5/12:ℝ) := by
    apply hbin.2 k hk f hf (E k)
    · intro t ht
      exact hS t (mem_filter.mp ht).1
    · intro x hx y hy hxy
      exact hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
    · intro t ht
      exact (mem_filter.mp ht).2
  calc
    (S.card:ℝ) ≤ (((D.bins (J-1)).biUnion E).card:ℝ) := by exact_mod_cast card_le_card hcover
    _ ≤ ∑ k ∈ D.bins (J-1), ((E k).card:ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _k ∈ D.bins (J-1), X^(5/12:ℝ) := sum_le_sum hbound
    _ = ((D.bins (J-1)).card:ℝ)*X^(5/12:ℝ) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (Real.rpow_nonneg (by linarith) _)
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Finset Problem337
theorem log_step_bounds {x : ℝ} (hx : 0 < x) :
    1/(x+1) ≤ Real.log (x+1)-Real.log x ∧
      Real.log (x+1)-Real.log x ≤ 1/x := by
  have hx1 : 0 < x+1 := by positivity
  rw [← Real.log_div hx1.ne' hx.ne']
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos hx1 hx)
    convert h using 1
    field_simp
    ring
  · have h := Real.log_le_sub_one_of_pos (div_pos hx1 hx)
    convert h using 1
    field_simp
    ring
theorem log_step_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.log (y+1)-Real.log y ≤ Real.log (x+1)-Real.log x := by
  have hy : 0 < y := hx.trans_le hxy
  rw [← Real.log_div (by positivity : x+1 ≠ 0) hx.ne',
    ← Real.log_div (by positivity : y+1 ≠ 0) hy.ne']
  apply Real.log_le_log (by positivity)
  apply (div_le_div_iff₀ hy hx).mpr
  nlinarith
theorem positive_log_phase_first_bound {U Z : ℝ} (hU : 1 ≤ U)
    (hZ : 0 < Z) (hZU : Z ≤ U/4) (L R : ℕ)
    (hL : U ≤ (L:ℝ)) (hR : (R:ℝ) ≤ 2*U) :
    ‖∑ n ∈ Icc L R, ExponentialSum.phase (Z*Real.log (n:ℝ))‖ ≤ 8*U/Z := by
  have hU0 : 0 < U := by linarith
  have hβ : 0 < Z/(4*U) := by positivity
  have hd (i : ℕ) (hiL : L ≤ i) (hiR : i ≤ R) :
      Z/(4*U) ≤ Z*Real.log ((i+1:ℕ):ℝ)-Z*Real.log (i:ℝ) ∧
      Z*Real.log ((i+1:ℕ):ℝ)-Z*Real.log (i:ℝ) ≤ 1-Z/(4*U) := by
    have hi : U ≤ (i:ℝ) := hL.trans (by exact_mod_cast hiL)
    have hi2 : (i:ℝ) ≤ 2*U := (by exact_mod_cast hiR : (i:ℝ) ≤ R).trans hR
    have hi0 : (0:ℝ) < i := hU0.trans_le hi
    obtain ⟨hlo,hhi⟩ := log_step_bounds hi0
    push_cast
    rw [← mul_sub]
    constructor
    · apply (div_le_div_of_nonneg_left hZ.le (by positivity : (0:ℝ) < i+1)
        (by linarith : (i:ℝ)+1 ≤ 4*U)).trans
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hlo hZ.le
    · have hu : Z*((1:ℝ)/i) ≤ Z/U := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left hZ.le hU0 hi
      have hh : Z/U ≤ 1/4 := (div_le_iff₀ hU0).mpr (by linarith)
      have hb : Z/(4*U) ≤ 1/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hhi hZ.le]
  have hmono : AntitoneOn (fun i : ℕ => Z*Real.log ((i+1:ℕ):ℝ)-
      Z*Real.log (i:ℝ)) (Set.Icc L R) := by
    intro i hi j _ hij
    push_cast
    rw [← mul_sub, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ hZ.le
    exact log_step_antitone (hU0.trans_le (hL.trans (by exact_mod_cast hi.1)))
      (by exact_mod_cast hij)
  have hh := ExponentialSum.first_derivative_sum_bound_Icc
    (fun n => Z*Real.log (n:ℝ)) L R (Z/(4*U)) 0 hβ
    (fun i hiL hiR => by simpa using (hd i hiL hiR).1)
    (fun i hiL hiR => by simpa using (hd i hiL hiR).2) (Or.inr hmono)
  convert hh using 1
  field_simp
  norm_num
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Problem337
open scoped ComplexConjugate
theorem log_phase_sum_neg (Z : ℝ) (L R : ℕ) :
    (∑ n ∈ Icc L R, ExponentialSum.phase (-Z*Real.log (n:ℝ))) =
      conj (∑ n ∈ Icc L R, ExponentialSum.phase (Z*Real.log (n:ℝ))) := by
  simp only [map_sum, neg_mul, ExponentialSum.phase_neg]
theorem log_phase_sum_trivial {U : ℝ} (hU : 1 ≤ U) (Z : ℝ) (L R : ℕ)
    (hR : (R:ℝ) ≤ 2*U) :
    ‖∑ n ∈ Icc L R, ExponentialSum.phase (Z*Real.log (n:ℝ))‖ ≤ 3*U := by
  calc
    _ ≤ ∑ n ∈ Icc L R, ‖ExponentialSum.phase (Z*Real.log (n:ℝ))‖ := norm_sum_le _ _
    _ = ((Icc L R).card:ℝ) := by simp only [ExponentialSum.phase_norm, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (R:ℝ)+1 := by
      exact_mod_cast (show (Icc L R).card ≤ R+1 by rw [Nat.card_Icc]; omega)
    _ ≤ 3*U := by linarith
theorem log_phase_second_bound {U Z : ℝ} (hU : 1 ≤ U)
    (hZ : U/4 ≤ |Z|) (L R : ℕ)
    (hL : U ≤ (L:ℝ)) (hR : (R:ℝ) ≤ 2*U) :
    ‖∑ n ∈ Icc L R, ExponentialSum.phase (Z*Real.log (n:ℝ))‖ ≤
      2000*Real.sqrt |Z| := by
  have hU0 : 0 < U := by linarith
  have hZ0 : 0 < |Z| := by linarith
  by_cases hLR : L ≤ R
  · let N := R+1-L
    have hN : (L:ℝ)+(N:ℝ) = (R:ℝ)+1 := by
      exact_mod_cast (show L+N=R+1 by dsimp [N]; omega)
    have hNle : (N:ℝ) ≤ 2*U := by linarith
    have hh := logarithmic_difference_sum_bound [] (by simp) 0 Z U L N
      (abs_pos.mp hZ0) hU0 hL (by simp only [List.sum_nil, add_zero]; linarith)
    simp only [List.prod_nil, List.length_nil, zero_add, Nat.factorial_one,
      Nat.cast_one, one_mul, forwardDifference, zero_mul] at hh
    norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at hh
    have hs : Real.sqrt (|Z|/(4*U)^2) = Real.sqrt |Z|/(4*U) := by
      rw [Real.sqrt_div (abs_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hs] at hh
    have hsq : (Real.sqrt |Z|)^2 = |Z| := Real.sq_sqrt hZ0.le
    have hsqrt : 0 < Real.sqrt |Z| := Real.sqrt_pos.mpr hZ0
    have hn : (N:ℝ)*(Real.sqrt |Z|/(4*U)) ≤ Real.sqrt |Z| := by
      calc
        _ = ((N:ℝ)/(4*U))*Real.sqrt |Z| := by ring
        _ ≤ 1*Real.sqrt |Z| := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) (Real.sqrt_nonneg |Z|)
        _ = _ := one_mul _
    have hi : 1/(Real.sqrt |Z|/(4*U)) ≤ 16*Real.sqrt |Z| := by
      rw [one_div_div]
      apply (div_le_iff₀ hsqrt).mpr
      nlinarith
    have hset : Icc L R = Ico L (R+1) := by ext n; simp
    rw [hset, sum_Ico_eq_sum_range]
    have he : (∑ k ∈ range (R+1-L), ExponentialSum.phase (Z*Real.log ((L+k:ℕ):ℝ))) =
        ∑ j ∈ range N, ExponentialSum.phase (Z*Real.log ((j:ℝ)+(L:ℝ))) := by
      apply sum_congr rfl
      intro j _
      simp only [Nat.cast_add, add_comm]
    rw [he]
    apply hh.trans
    nlinarith
  · rw [Icc_eq_empty (by omega), sum_empty, norm_zero]
    positivity
theorem log_phase_sharp_bound {U : ℝ} (hU : 1 ≤ U) (Z : ℝ) (L R : ℕ)
    (hL : U ≤ (L:ℝ)) (hR : (R:ℝ) ≤ 2*U) :
    ‖∑ n ∈ Icc L R, ExponentialSum.phase (Z*Real.log (n:ℝ))‖ ≤
      2000*(U/(1+|Z|)+Real.sqrt |Z|) := by
  have hU0 : 0 < U := by linarith
  by_cases hz : |Z| ≤ 1
  · have hu : 3*U ≤ 2000*(U/(1+|Z|)+Real.sqrt |Z|) := by
      have hd : U/2 ≤ U/(1+|Z|) :=
        div_le_div_of_nonneg_left hU0.le (by positivity) (by linarith)
      nlinarith [Real.sqrt_nonneg |Z|]
    exact (log_phase_sum_trivial hU Z L R hR).trans hu
  · by_cases hhi : U/4 ≤ |Z|
    · apply (log_phase_second_bound hU hhi L R hL hR).trans
      have hd : 0 ≤ U/(1+|Z|) := by positivity
      nlinarith
    · have hpos : 0 < |Z| := lt_trans zero_lt_one (lt_of_not_ge hz)
      have hh : ‖∑ n ∈ Icc L R, ExponentialSum.phase (Z*Real.log (n:ℝ))‖ ≤ 8*U/|Z| := by
        by_cases hp : 0 ≤ Z
        · simpa only [abs_of_nonneg hp] using
            positive_log_phase_first_bound hU (by simpa only [abs_of_nonneg hp] using hpos)
              (by simpa only [abs_of_nonneg hp] using le_of_not_ge hhi) L R hL hR
        · have hn : |Z| = -Z := abs_of_neg (lt_of_not_ge hp)
          have hh := positive_log_phase_first_bound hU hpos (le_of_not_ge hhi) L R hL hR
          rw [hn, log_phase_sum_neg, Complex.norm_conj] at hh
          simpa only [hn] using hh
      apply hh.trans
      have hd : U/|Z| ≤ 2*(U/(1+|Z|)) := by
        rw [show 2*(U/(1+|Z|)) = (2*U)/(1+|Z|) by ring]
        apply (div_le_div_iff₀ hpos (by positivity)).mpr
        nlinarith [mul_le_mul_of_nonneg_left (show 1+|Z| ≤ 2*|Z| by linarith) hU0.le]
      have hd0 : 0 ≤ U/(1+|Z|) := by positivity
      calc
        _ = 8*(U/|Z|) := by ring
        _ ≤ 8*(2*(U/(1+|Z|))) := mul_le_mul_of_nonneg_left hd (by norm_num)
        _ ≤ _ := by nlinarith [Real.sqrt_nonneg |Z|]
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
open scoped Classical
private theorem interval_sample_card (S : Finset ℝ) (x : ℝ → ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |x i-x j|) (b : ℝ) :
    (S.filter (fun i => b ≤ x i ∧ x i < b+1)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hiS,hi⟩ := mem_filter.mp hi
  obtain ⟨hjS,hj⟩ := mem_filter.mp hj
  by_contra hne
  have hh := hsep i hiS j hjS hne
  have ht : |x i-x j| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith
private theorem absolute_sample_card (S : Finset ℝ) (x : ℝ → ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |x i-x j|) (b : ℝ) :
    (S.filter (fun i => b ≤ |x i| ∧ |x i| < b+1)).card ≤ 2 := by
  let P := S.filter (fun i => b ≤ x i ∧ x i < b+1)
  let Q := S.filter (fun i => b ≤ -x i ∧ -x i < b+1)
  have hp : P.card ≤ 1 := interval_sample_card S x hsep b
  have hq : Q.card ≤ 1 := interval_sample_card S (fun i => -x i)
    (by intro i hi j hj hne; simpa only [neg_sub_neg, abs_sub_comm] using hsep i hi j hj hne) b
  have hsub : S.filter (fun i => b ≤ |x i| ∧ |x i| < b+1) ⊆ P ∪ Q := by
    intro i hi
    obtain ⟨hiS,hi⟩ := mem_filter.mp hi
    by_cases hx : 0 ≤ x i
    · exact mem_union_left Q (mem_filter.mpr ⟨hiS, by simpa only [abs_of_nonneg hx] using hi⟩)
    · exact mem_union_right P (mem_filter.mpr ⟨hiS, by simpa only [abs_of_neg (lt_of_not_ge hx)] using hi⟩)
  have hu := (card_le_card hsub).trans (card_union_le P Q)
  omega
theorem separated_harmonic_kernel_sum (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|)
    (t T : ℝ) (hT : 0 ≤ T) (hdiam : ∀ u ∈ S, |t-u| ≤ T) :
    (∑ u ∈ S, 1/(1+|t-u|)) ≤ 2*(1+Real.log (T+1)) := by
  let b : ℝ → ℕ := fun u => ⌊|t-u|⌋₊
  let K := ⌊T⌋₊
  let F : ℕ → Finset ℝ := fun j => S.filter (fun u => b u=j)
  have hpart : (∑ u ∈ S, 1/(1+|t-u|)) =
      ∑ j ∈ range (K+1), ∑ u ∈ F j, 1/(1+|t-u|) := by
    symm
    apply sum_fiberwise_of_maps_to
    intro u hu
    apply mem_range.mpr
    have hh : b u ≤ K := Nat.floor_le_floor (hdiam u hu)
    omega
  have hband (j : ℕ) (u : ℝ) (hu : u ∈ F j) :
      (j:ℝ) ≤ |t-u| ∧ |t-u| < (j:ℝ)+1 := by
    have he := (mem_filter.mp hu).2
    have hl := Nat.floor_le (abs_nonneg (t-u))
    have hh := Nat.lt_floor_add_one |t-u|
    change (b u:ℝ) ≤ |t-u| at hl
    change |t-u| < (b u:ℝ)+1 at hh
    rw [he] at hl hh
    exact ⟨hl,hh⟩
  have hc (j : ℕ) : (F j).card ≤ 2 := by
    apply (card_le_card (s := F j) (t := S.filter
      (fun u => (j:ℝ) ≤ |t-u| ∧ |t-u| < (j:ℝ)+1)) ?_).trans
      (absolute_sample_card S (fun u => t-u)
        (by intro u hu v hv hne; simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using hsep u hu v hv hne) j)
    intro u hu
    exact mem_filter.mpr ⟨(mem_filter.mp hu).1,hband j u hu⟩
  have hj (j : ℕ) : (∑ u ∈ F j, 1/(1+|t-u|)) ≤ 2/(1+(j:ℝ)) := by
    calc
      _ ≤ ∑ _u ∈ F j, 1/(1+(j:ℝ)) := sum_le_sum fun u hu =>
        one_div_le_one_div_of_le (by positivity) (by linarith [(hband j u hu).1])
      _ = ((F j).card:ℝ)/(1+(j:ℝ)) := by simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hc j) (by positivity)
  rw [hpart]
  apply (sum_le_sum fun j _ => hj j).trans
  have he : (∑ j ∈ range (K+1), 2/(1+(j:ℝ))) = 2*(harmonic (K+1):ℝ) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_one,
      Rat.cast_natCast, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [add_comm]
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (harmonic_le_one_add_log (K+1)).trans
  have hk : ((K+1:ℕ):ℝ) ≤ T+1 := by
    push_cast
    exact add_le_add (Nat.floor_le hT) le_rfl
  gcongr
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Problem337 TwoPointCorrelations
theorem mellin_integer_kernel_phase (L R : ℕ) (t : ℝ) :
    mellinSampleKernel (Icc L R) (fun _ => 1) t =
      ∑ n ∈ Icc L R, ExponentialSum.phase ((-t/(2*Real.pi))*Real.log (n:ℝ)) := by
  unfold mellinSampleKernel ExponentialSum.phase
  apply sum_congr rfl
  intro n _
  simp only [Complex.ofReal_one, one_mul]
  congr 2
  push_cast
  field_simp
theorem mellin_integer_kernel_bound {U : ℝ} (hU : 1 ≤ U) (L R : ℕ)
    (hL : U ≤ (L:ℝ)) (hR : (R:ℝ) ≤ 2*U) (t : ℝ) :
    ‖mellinSampleKernel (Icc L R) (fun _ => 1) t‖ ≤
      16000*(U/(1+|t|)+Real.sqrt |t|) := by
  have hp : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hp8 : 2*Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
  have hp0 : 0 < 2*Real.pi := by positivity
  have habs : |-t/(2*Real.pi)| = |t|/(2*Real.pi) := by
    rw [abs_div, abs_neg, abs_of_pos hp0]
  have hd : U/(1+|t|/(2*Real.pi)) ≤ (2*Real.pi)*(U/(1+|t|)) := by
    rw [show (2*Real.pi)*(U/(1+|t|)) = ((2*Real.pi)*U)/(1+|t|) by ring]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have he : (2*Real.pi)*U*(1+|t|/(2*Real.pi)) = U*(2*Real.pi+|t|) := by field_simp
    rw [he]
    nlinarith
  have hs : Real.sqrt (|t|/(2*Real.pi)) ≤ Real.sqrt |t| := by
    apply Real.sqrt_le_sqrt
    exact div_le_self (abs_nonneg t) hp
  rw [mellin_integer_kernel_phase]
  have hh := log_phase_sharp_bound hU (-t/(2*Real.pi)) L R hL hR
  rw [habs] at hh
  apply hh.trans
  have hd0 : 0 ≤ U/(1+|t|) := by positivity
  have hsq0 := Real.sqrt_nonneg |t|
  nlinarith
theorem mellin_integer_kernel_rows {U : ℝ} (hU : 1 ≤ U) (L R : ℕ)
    (hL : U ≤ (L:ℝ)) (hR : (R:ℝ) ≤ 2*U)
    (S : Finset ℝ) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|)
    {T : ℝ} (hT : 0 ≤ T)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ T) (t : ℝ) (ht : t ∈ S) :
    (∑ u ∈ S, ‖mellinSampleKernel (Icc L R) (fun _ => 1) (t-u)‖) ≤
      16000*(2*U*(1+Real.log (T+1))+(S.card:ℝ)*Real.sqrt T) := by
  calc
    _ ≤ ∑ u ∈ S, 16000*(U/(1+|t-u|)+Real.sqrt T) := by
      apply sum_le_sum
      intro u hu
      apply (mellin_integer_kernel_bound hU L R hL hR (t-u)).trans
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (Real.sqrt_le_sqrt (hdiam t ht u hu))) (by norm_num)
    _ = 16000*(U*(∑ u ∈ S, 1/(1+|t-u|))+(S.card:ℝ)*Real.sqrt T) := by
      simp only [div_eq_mul_inv, mul_add, mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
      ring_nf
    _ ≤ _ := by
      have hh := separated_harmonic_kernel_sum S hsep t T hT (hdiam t ht)
      nlinarith
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
theorem sparse_integer_mellin_sampling {U : ℝ} (hU : 1 ≤ U) (L R : ℕ)
    (hL : U ≤ (L:ℝ)) (hR : (R:ℝ) ≤ 2*U)
    (S : Finset ℝ) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|)
    {T : ℝ} (hT : 0 ≤ T) (hdiam : ∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ T)
    (a : ℕ → ℂ) :
    (∑ t ∈ S, ‖mrtExponentialPolynomial (Icc L R) a
      (fun n => -Real.log (n:ℝ)) t‖^2) ≤
      16000*(2*U*(1+Real.log (T+1))+(S.card:ℝ)*Real.sqrt T)*
        ∑ n ∈ Icc L R, ‖a n‖^2 := by
  have hlog : 0 ≤ Real.log (T+1) := Real.log_nonneg (by linarith)
  apply mellin_samples_of_dual _ S a (by positivity)
  intro b
  simpa only [one_mul] using mellin_weighted_dual_rows (Icc L R) S (fun _ => 1)
    (mellin_integer_kernel_rows hU L R hL hR S hsep hT hdiam) b
theorem reciprocal_cofactor_mass {U : ℝ} (hU : 1 ≤ U) (L R : ℕ)
    (hL : U ≤ (L:ℝ)) (hR : (R:ℝ) ≤ 2*U)
    (a : ℕ → ℂ) (ha : ∀ n ∈ Icc L R, ‖a n‖ ≤ 1/(n:ℝ)) :
    (∑ n ∈ Icc L R, ‖a n‖^2) ≤ 3/U := by
  have hU0 : 0 < U := by linarith
  have hm : (∑ n ∈ Icc L R, ‖a n‖^2) ≤ ((Icc L R).card:ℝ)/U^2 := by
    calc
      _ ≤ ∑ _n ∈ Icc L R, (1/U)^2 := by
        apply sum_le_sum
        intro n hn
        have hnU : U ≤ (n:ℝ) := hL.trans (by exact_mod_cast (mem_Icc.mp hn).1)
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact (ha n hn).trans (one_div_le_one_div_of_le hU0 hnU)
      _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
  have hc : ((Icc L R).card:ℝ) ≤ 3*U := by
    have hh : ((Icc L R).card:ℝ) ≤ (R:ℝ)+1 := by
      exact_mod_cast (show (Icc L R).card ≤ R+1 by rw [Nat.card_Icc]; omega)
    linarith
  calc
    _ ≤ ((Icc L R).card:ℝ)/U^2 := hm
    _ ≤ 3*U/U^2 := div_le_div_of_nonneg_right hc (sq_nonneg _)
    _ = _ := by field_simp
theorem sparse_reciprocal_cofactor_sampling {U : ℝ} (hU : 1 ≤ U) (L R : ℕ)
    (hL : U ≤ (L:ℝ)) (hR : (R:ℝ) ≤ 2*U)
    (S : Finset ℝ) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|)
    {T : ℝ} (hT : 0 ≤ T) (hdiam : ∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ T)
    (a : ℕ → ℂ) (ha : ∀ n ∈ Icc L R, ‖a n‖ ≤ 1/(n:ℝ)) :
    (∑ t ∈ S, ‖mrtExponentialPolynomial (Icc L R) a
      (fun n => -Real.log (n:ℝ)) t‖^2) ≤
      48000*(2*(1+Real.log (T+1))+(S.card:ℝ)*Real.sqrt T/U) := by
  have hlog : 0 ≤ Real.log (T+1) := Real.log_nonneg (by linarith)
  have hh := sparse_integer_mellin_sampling hU L R hL hR S hsep hT hdiam a
  apply hh.trans
  calc
    _ ≤ 16000*(2*U*(1+Real.log (T+1))+(S.card:ℝ)*Real.sqrt T)*(3/U) :=
      mul_le_mul_of_nonneg_left (reciprocal_cofactor_mass hU L R hL hR a ha) (by positivity)
    _ = _ := by field_simp; ring
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
theorem sparse_ramare_cofactor_sampling (P : Finset ℕ) (F : ℕ → ℂ)
    (hF : OneBounded F) (N : ℕ) {a : ℝ} (ha : 1 ≤ a)
    (hx : 2 ≤ (N:ℝ)/a) (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|)
    {T : ℝ} (hT : 0 ≤ T) (hdiam : ∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ T) :
    (∑ t ∈ S, ‖mrtCofactorPolynomial P F N a t‖^2) ≤
      48000*(2*(1+Real.log (T+1))+(S.card:ℝ)*Real.sqrt T*a/N) := by
  let L := ⌊(N:ℝ)/a⌋₊+1
  let R := ⌊(2*N:ℝ)/a⌋₊
  have ha0 : 0 < a := by linarith
  have hU0 : 0 < (N:ℝ)/a := by linarith
  have hL : (N:ℝ)/a ≤ (L:ℝ) := by
    simpa only [L, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one ((N:ℝ)/a)).le
  have hR : (R:ℝ) ≤ 2*((N:ℝ)/a) := by
    change (⌊(2*N:ℝ)/a⌋₊:ℝ) ≤ _
    exact (Nat.floor_le (by positivity)).trans_eq (by ring)
  have hcoeff := mrt_reciprocal_count_oneBounded P F hF
  have hh := sparse_reciprocal_cofactor_sampling (U := (N:ℝ)/a) (by linarith)
    L R hL hR S hsep hT hdiam
    (fun n => (F n / ((finitePrimeDivisorCount P n + 1:ℕ):ℂ))/(n:ℂ)) (by
      intro n hn
      have hn0 : 0 < n := by
        have hl : 0 < L := by dsimp [L]; omega
        exact hl.trans_le (mem_Icc.mp hn).1
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (hcoeff n hn0) (Nat.cast_nonneg n))
  have he (t : ℝ) : mrtCofactorPolynomial P F N a t =
      mrtExponentialPolynomial (Icc L R)
        (fun n => (F n / ((finitePrimeDivisorCount P n + 1:ℕ):ℂ))/(n:ℂ))
        (fun n => -Real.log (n:ℝ)) t := by
    rw [mrt_cofactor_exponential_polynomial P F N ha]
    congr 1
    ext n
    simp only [mem_Ioc, mem_Icc, L, R]
    omega
  simp_rw [he]
  convert hh using 1
  congr 2
  field_simp
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
theorem mellin_product_sample_split (S : Finset ℝ) (Q R : ℝ → ℂ)
    {τ b : ℝ} (_hτ : 0 ≤ τ)
    (hR : ∀ t ∈ S, τ < ‖Q t‖ → ‖R t‖ ≤ b) :
    (∑ t ∈ S, ‖Q t*R t‖^2) ≤
      τ^2*(∑ t ∈ S, ‖R t‖^2)+
        b^2*(∑ t ∈ S.filter (fun t => τ < ‖Q t‖), ‖Q t‖^2) := by
  let E := S.filter (fun t => τ < ‖Q t‖)
  have he : (∑ t ∈ S, ‖Q t*R t‖^2) =
      (∑ t ∈ E, ‖Q t*R t‖^2)+
        (∑ t ∈ S.filter (fun t => ¬τ < ‖Q t‖), ‖Q t*R t‖^2) := by
    exact (sum_filter_add_sum_filter_not S (fun t => τ < ‖Q t‖) _).symm
  have hlarge : (∑ t ∈ E, ‖Q t*R t‖^2) ≤ b^2*∑ t ∈ E, ‖Q t‖^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro t ht
    rw [norm_mul, mul_pow, mul_comm (b^2)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hR t (mem_filter.mp ht).1 (mem_filter.mp ht).2) 2)
      (sq_nonneg _)
  have hsmall : (∑ t ∈ S.filter (fun t => ¬τ < ‖Q t‖), ‖Q t*R t‖^2) ≤
      τ^2*∑ t ∈ S, ‖R t‖^2 := by
    apply le_trans (b := τ^2*∑ t ∈ S.filter (fun t => ¬τ < ‖Q t‖), ‖R t‖^2)
    · rw [mul_sum]
      apply sum_le_sum
      intro t ht
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt (mem_filter.mp ht).2) 2)
        (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)) (sq_nonneg τ)
  rw [he]
  linarith
theorem ramare_product_sparse_samples (B : ℝ) (hB : 1 ≤ B) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ᶠ a : ℝ in atTop, ∀ (N : ℕ) (P Q : Finset ℕ) (F f : ℕ → ℂ),
      1 ≤ a → 2 ≤ (N:ℝ)/a → OneBounded F → OneBounded f →
      (∀ p ∈ Q, p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*a) →
      ∀ (S : Finset ℝ) (T τ b : ℝ), 0 ≤ T → 0 ≤ τ →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|) →
      (∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ T) → T ≤ a^B →
      let Qf := mrtExponentialPolynomial Q (fun p => f p/(p:ℂ))
        (fun p => -Real.log (p:ℝ))
      ((S.filter (fun t => τ < ‖Qf t‖)).card:ℝ) ≤ a^γ →
      (∀ t ∈ S, τ < ‖Qf t‖ → ‖mrtCofactorPolynomial P F N a t‖ ≤ b) →
      (∑ t ∈ S, ‖Qf t*mrtCofactorPolynomial P F N a t‖^2) ≤
        τ^2*(48000*(2*(1+Real.log (T+1))+(S.card:ℝ)*Real.sqrt T*a/N))+
          b^2*(C/(Real.log a)^2) := by
  obtain ⟨C,γ,hC,hγ,hprime⟩ := sparse_prime_reciprocal_real B hB
  refine ⟨C,γ,hC,hγ,?_⟩
  filter_upwards [hprime] with a haPrime
  intro N P Q F f ha hx hF hf hQ S T τ b hT hτ hsep hdiam hTB Qf hcard hb
  have hsmall := sparse_ramare_cofactor_sampling P F hF N ha hx S hsep hT hdiam
  have hlarge := haPrime Q (S.filter (fun t => τ < ‖Qf t‖)) hQ
    (fun x hx y hy hxy => hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy)
    (fun x hx y hy => (hdiam x (mem_filter.mp hx).1 y (mem_filter.mp hy).1).trans hTB)
    hcard f hf
  apply (mellin_product_sample_split S Qf (mrtCofactorPolynomial P F N a) hτ hb).trans
  exact add_le_add (mul_le_mul_of_nonneg_left hsmall (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hlarge (sq_nonneg _))
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology
theorem ramare_product_sparse_integral (B : ℝ) (hB : 1 ≤ B) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ᶠ a : ℝ in atTop, ∀ (N : ℕ) (P Q : Finset ℕ) (F f : ℕ → ℂ),
      1 ≤ a → 2 ≤ (N:ℝ)/a → OneBounded F → OneBounded f →
      (∀ p ∈ Q, p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*a) →
      ∀ (E : Set ℝ) (T τ b K : ℝ), MeasurableSet E → 0 ≤ T → 0 ≤ τ →
      E ⊆ Set.Ioc (-T) T → 2*T ≤ a^B →
      let Qf := mrtExponentialPolynomial Q (fun p => f p/(p:ℂ))
        (fun p => -Real.log (p:ℝ))
      (∀ U : Finset ℝ, (∀ t ∈ U, t ∈ E) →
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → 1 ≤ |x-y|) →
        (U.card:ℝ) ≤ K ∧ ((U.filter (fun t => τ < ‖Qf t‖)).card:ℝ) ≤ a^γ) →
      (∀ t ∈ E, τ < ‖Qf t‖ → ‖mrtCofactorPolynomial P F N a t‖ ≤ b) →
      (∫ t in E, ‖Qf t*mrtCofactorPolynomial P F N a t‖^2) ≤
        2*(τ^2*(48000*(2*(1+Real.log (2*T+1))+K*Real.sqrt (2*T)*a/N))+
          b^2*(C/(Real.log a)^2)) := by
  obtain ⟨C,γ,hC,hγ,hsample⟩ := ramare_product_sparse_samples B hB
  refine ⟨C,γ,hC,hγ,?_⟩
  filter_upwards [hsample] with a haSample
  intro N P Q F f ha hx hF hf hQ E T τ b K hEm hT hτ hET hTB Qf hcard hb
  apply bounded_integral_le_twice_samples E hEm _
    (((mrtExponentialPolynomial_continuous _ _ _).mul
      (mrtCofactorPolynomial_continuous P F N a)).norm.pow 2)
    (fun _ _ => sq_nonneg _) hT hET
  intro U hUE hsep
  obtain ⟨hK,hγU⟩ := hcard U hUE hsep
  have hdiam : ∀ x ∈ U, ∀ y ∈ U, |x-y| ≤ 2*T := by
    intro x hx y hy
    obtain ⟨hxlo,hxhi⟩ := hET (hUE x hx)
    obtain ⟨hylo,hyhi⟩ := hET (hUE y hy)
    apply abs_le.mpr
    constructor <;> linarith
  have hh := haSample N P Q F f ha hx hF hf hQ U (2*T) τ b
    (by positivity) hτ hsep hdiam hTB hγU
    (fun t ht hqt => hb t (hUE t ht) hqt)
  apply hh.trans
  gcongr
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
theorem auxiliary_large_samples (B : ℝ) (_hB : 1 ≤ B) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ a : ℝ in atTop, ∀ Q : Finset ℕ,
      (∀ p ∈ Q, p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*a) →
      ∀ f : ℕ → ℂ, OneBounded f → ∀ U : Finset ℝ,
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → 1 ≤ |x-y|) →
      (∀ t ∈ U, |t| ≤ a^B) →
      (((U.filter (fun t => ((Real.log a)^10)⁻¹ <
        ‖mrtExponentialPolynomial Q (fun p => f p/(p:ℂ))
          (fun p => -Real.log (p:ℝ)) t‖)).card):ℝ) ≤ a^γ := by
  let r := ⌈B⌉₊
  obtain ⟨C,hC,hbound⟩ := fixed_prime_moment_large_bound r
  let k : ℕ := 2+10*(2*r)
  have hlim : Tendsto (fun a : ℝ => C*(Real.log a)^k/a^γ) atTop (𝓝 0) := by
    have hh := (log_power_div_power_tendsto_zero (k:ℝ) hγ).const_mul C
    simpa only [Real.rpow_natCast,mul_zero,mul_div_assoc] using hh
  filter_upwards [eventually_ge_atTop (Real.exp 1),
    hlim.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1))] with a ha hsmall
  intro Q hQ f hf U hsep hU
  have ha1 : 1 ≤ a := (Real.one_le_exp (by norm_num : (0:ℝ)≤1)).trans ha
  have hlog : 0 < Real.log a := lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
    (by simpa using Real.log_le_log (Real.exp_pos 1) ha)
  have hheight : a^B ≤ a^r := by
    have hh := Real.rpow_le_rpow_of_exponent_le ha1 (Nat.le_ceil B)
    simpa only [Real.rpow_natCast] using hh
  let V := ((Real.log a)^10)⁻¹
  let S := U.filter (fun t => V < ‖mrtExponentialPolynomial Q (fun p => f p/(p:ℂ))
    (fun p => -Real.log (p:ℝ)) t‖)
  have hh := hbound a ha Q hQ f hf S
    (fun x hx y hy hxy => hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy)
    (fun t ht => (hU t (mem_filter.mp ht).1).trans hheight) V (by dsimp [V]; positivity)
    (fun t ht => (mem_filter.mp ht).2.le)
  have he : C*(Real.log a)^2/V^(2*r) = C*(Real.log a)^k := by
    dsimp [V,k]
    rw [inv_pow,div_inv_eq_mul,mul_assoc,← pow_mul,← pow_add]
  apply hh.trans
  rw [he]
  exact (div_le_one (Real.rpow_pos_of_pos (by linarith : 0<a) γ)).mp hsmall
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology
theorem ramare_product_integral_bound (B : ℝ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : ℝ in atTop,
      ∀ (N : ℕ) (P Q : Finset ℕ) (F f : ℕ → ℂ),
      1 ≤ a → 2 ≤ (N:ℝ)/a → OneBounded F → OneBounded f →
      (∀ p ∈ Q, p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*a) →
      ∀ (E : Set ℝ) (T b K : ℝ), MeasurableSet E → 0 ≤ T →
      E ⊆ Set.Ioc (-T) T → 2*T ≤ a^B →
      (∀ U : Finset ℝ, (∀ t ∈ U, t ∈ E) →
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → 1 ≤ |x-y|) → (U.card:ℝ) ≤ K) →
      (∀ t ∈ E, ‖mrtCofactorPolynomial P F N a t‖ ≤ b) →
      (∫ t in E, ‖mrtExponentialPolynomial Q (fun p => f p/(p:ℂ))
        (fun p => -Real.log (p:ℝ)) t*mrtCofactorPolynomial P F N a t‖^2) ≤
        2*((((Real.log a)^10)⁻¹)^2*
          (48000*(2*(1+Real.log (2*T+1))+K*Real.sqrt (2*T)*a/N))+
          b^2*(C/(Real.log a)^2)) := by
  obtain ⟨C,γ,hC,hγ,hbound⟩ := ramare_product_sparse_integral B hB
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,auxiliary_large_samples B hB hγ] with a haBound haLarge
  intro N P Q F f ha hx hF hf hQ E T b K hEm hT hET hTB hcard hb
  apply haBound N P Q F f ha hx hF hf hQ E T (((Real.log a)^10)⁻¹) b K
    hEm hT (by positivity) hET hTB
  · intro U hUE hsep
    refine ⟨hcard U hUE hsep,?_⟩
    apply haLarge Q hQ f hf U hsep
    intro t ht
    obtain ⟨hlo,hhi⟩ := hET (hUE t ht)
    have htT : |t| ≤ T := abs_le.mpr ⟨by linarith,by linarith⟩
    exact htT.trans (by linarith)
  · intro t ht _
    exact hb t ht
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology
noncomputable def auxiliarySampleCost (C H₀ X : ℝ) (N : ℕ) (T a b : ℝ) : ℝ :=
  (((Real.log a)^10)⁻¹)^2*
    (48000*(2*(1+Real.log (2*T+1))+
      ((H₀*(Real.log X)^2+1)*X^(5/12:ℝ))*Real.sqrt (2*T)*a/N))+
    b^2*(C/(Real.log a)^2)
theorem auxiliary_exceptional_energy (P₀ Q₀ B : ℝ)
    (hP₀ : 2*Real.exp 1 ≤ P₀) (hPQ : P₀ ≤ Q₀)
    (hlogP : 1 ≤ Real.log P₀) (hQ₀ : 1 ≤ Real.log Q₀)
    (hH : 2 ≤ mrtBaseResolution P₀ Q₀ (1/12)) (hB : 1 ≤ B) :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧ ∀ᶠ X : ℝ in atTop,
      let J := mellinBandCount Q₀ (Real.sqrt (Real.log X)) hQ₀
      let D := canonicalMellinBands P₀ Q₀ (1/12)
      ∀ (N : ℕ) (P K : Finset ℕ) (bin : ℕ → ℕ) (lower : ℕ → ℝ) (δ : ℝ),
      0 < N → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, bin p ∈ K) →
      1 ≤ δ → δ ≤ 2 →
      (∀ p ∈ P, lower (bin p) ≤ p ∧ (p:ℝ) ≤ δ*lower (bin p)) →
      (∀ k ∈ K, A ≤ lower k ∧ 2 ≤ (N:ℝ)/lower k) →
      ∀ (F : ℕ → ℂ), Multiplicative F → (∀ n, ‖F n‖ ≤ 1) →
      ∀ (E : Set ℝ) (T b : ℝ), MeasurableSet E → 0 < T → T ≤ X →
      E ⊆ Set.Ioc (-T) T → E ⊆ mrtNoSmallBand D.bins (D.polynomial F) D.threshold J →
      (∀ k ∈ K, 2*T ≤ (lower k)^B) →
      (∀ k ∈ K, ∀ t ∈ E, ‖mrtCofactorPolynomial P F N (lower k) t‖ ≤ b) →
      (∫ t in E, ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2) ≤
        5632*Real.exp 1*(T/N+1)*
          ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2+(δ-1))+
        8*(K.card:ℝ)*(∑ k ∈ K,
          auxiliarySampleCost C (mrtBaseResolution P₀ Q₀ (1/12)) X N T (lower k) b)+
        16*Real.exp 1*(T/N+2)*
          (((Ioc N (2*N)).filter (mrtPrimeAvoids P)).card:ℝ)/N := by
  obtain ⟨C,hC,hbound⟩ := ramare_product_integral_bound B hB
  obtain ⟨A,hA⟩ := eventually_atTop.mp hbound
  refine ⟨C,max 1 A,hC,le_max_left _ _,?_⟩
  filter_upwards [canonical_exceptional_samples P₀ Q₀ hP₀ hPQ hlogP hQ₀ hH] with X hX
  dsimp only at hX ⊢
  intro N P K bin lower δ hN hP hbin hδ hδ2 hL hlow F hF hFb E T b
    hEm hT hTX hET hEres hTB hb
  have hfull := auxiliary_band_full_energy P hP K bin hbin lower hN hδ hδ2 hL
    F hF hFb hT hET
  have hsum := sum_le_sum (s := K) (fun k hk => show
      (∫ t in E, ‖mrtExponentialPolynomial (P.filter (fun p => bin p=k))
        (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t*
        mrtCofactorPolynomial P F N (lower k) t‖^2) ≤
      2*auxiliarySampleCost C (mrtBaseResolution P₀ Q₀ (1/12)) X N T (lower k) b from by
    apply hA (lower k) ((le_max_right 1 A).trans (hlow k hk).1)
      N P (P.filter (fun p => bin p=k)) F F
      ((le_max_left 1 A).trans (hlow k hk).1) (hlow k hk).2
      (fun n _ => hFb n) (fun n _ => hFb n) ?_ E T b
      ((mrtBaseResolution P₀ Q₀ (1/12)*(Real.log X)^2+1)*X^(5/12:ℝ))
      hEm hT.le hET (hTB k hk) ?_ (hb k hk)
    · intro p hp
      obtain ⟨hp,hpk⟩ := mem_filter.mp hp
      have hl := hL p hp
      rw [hpk] at hl
      exact ⟨hP p hp,hl.1,hl.2.trans
        (mul_le_mul_of_nonneg_right hδ2 (by linarith [(hlow k hk).1,le_max_left 1 A]))⟩
    · intro U hUE hsep
      refine hX F (fun n _ => hFb n) U ?_ hsep ?_
      · intro t ht
        obtain ⟨hlo,hhi⟩ := hET (hUE t ht)
        exact (abs_le.mpr ⟨by linarith,by linarith⟩).trans hTX
      · intro t ht
        exact hEres (hUE t ht))
  rw [← mul_sum] at hsum
  have hc : (0:ℝ) ≤ K.card := Nat.cast_nonneg _
  nlinarith
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem auxiliary_threshold_bounds {v : ℝ} (hv : 1 ≤ v) :
    ((v^10)⁻¹)^2 ≤ 1 ∧ ((v^10)⁻¹)^2 ≤ 1/v^4 := by
  have hv0 : 0 < v := by linarith
  have hp : v^2 ≤ v^10 := pow_le_pow_right₀ hv (by norm_num)
  have hi : (v^10)⁻¹ ≤ (v^2)⁻¹ := (inv_le_inv₀ (by positivity) (by positivity)).mpr hp
  constructor
  · have h10 : 1 ≤ v^10 := one_le_pow₀ hv
    have h1 : (v^10)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr h10
    nlinarith [inv_nonneg.mpr (pow_nonneg hv0.le 10)]
  · have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (v^10)⁻¹) hi 2
    simpa only [← inv_pow,← pow_mul,one_div] using hh
theorem auxiliary_frequency_log {X T : ℝ} (hX : 1 ≤ Real.log X)
    (hX0 : 0 < X) (hT : 0 ≤ T) (hTX : T ≤ X) :
    2*(1+Real.log (2*T+1)) ≤ 8*Real.log X := by
  have hX1 : 1 ≤ X := by
    have hh := Real.log_le_sub_one_of_pos hX0
    linarith
  have hl := Real.log_le_log (by linarith : 0<2*T+1)
    (show 2*T+1 ≤ 3*X by linarith)
  rw [Real.log_mul (by norm_num : (3:ℝ)≠0) hX0.ne'] at hl
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  nlinarith
theorem auxiliary_exceptional_power {X a β : ℝ} (hX : 0 < X) (ha : 0 ≤ a)
    (hab : a ≤ X^β) :
    X^(5/12:ℝ)*Real.sqrt (2*X)*a/X ≤ 2*X^(β-1/12) := by
  have hs : Real.sqrt (2*X) ≤ 2*X^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hX.le]
  have hb := mul_le_mul
    (mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hX.le _)) hab ha
    (by positivity : 0 ≤ X^(5/12:ℝ)*(2*X^(1/2:ℝ)))
  apply (div_le_div_of_nonneg_right hb hX.le).trans_eq
  calc
    _ = 2*(X^(5/12:ℝ)*X^(1/2:ℝ)*X^β/X) := by ring
    _ = 2*X^(β-1/12) := by
      rw [← Real.rpow_add hX,← Real.rpow_add hX,← Real.rpow_sub_one hX.ne']
      congr 2
      ring
theorem eventually_auxiliary_log_lower {α : ℝ} (hα : 0 < α) :
    ∀ᶠ X : ℝ in atTop, ∀ a : ℝ, Real.exp (-1)*X^α ≤ a →
      1 ≤ Real.log a ∧ (α/2)*Real.log X ≤ Real.log a := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4/α)),
    eventually_gt_atTop (0:ℝ)] with X hlog hX a ha
  have hprod : 0 < Real.exp (-1)*X^α := by positivity
  have hh := Real.log_le_log hprod ha
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hX _).ne',
    Real.log_exp,Real.log_rpow hX] at hh
  have hlarge := (div_le_iff₀ hα).mp hlog
  constructor <;> nlinarith
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
theorem auxiliary_threshold_log_weight {k L c u v : ℝ}
    (hk0 : 0 ≤ k) (hk : k ≤ L*u) (hc : 0 < c) (hu : 1 ≤ u)
    (hv : 1 ≤ v) (hcv : c*u ≤ v) :
    k^2*((v^10)⁻¹)^2*u ≤ L^2/c^4/u := by
  have hu0 : 0 < u := by linarith
  have hcu : 0 < c*u := mul_pos hc hu0
  have ht := (auxiliary_threshold_bounds hv).2.trans
    (one_div_le_one_div_of_le (pow_pos hcu 4)
      (pow_le_pow_left₀ hcu.le hcv 4))
  calc
    _ ≤ (L*u)^2*(1/(c*u)^4)*u := by gcongr
    _ = _ := by field_simp
theorem auxiliary_cofactor_log_weight {k L c u v : ℝ}
    (hk0 : 0 ≤ k) (hk : k ≤ L*u) (hc : 0 < c) (hu : 1 ≤ u)
    (hcv : c*u ≤ v) : k^2/v^2 ≤ L^2/c^2 := by
  have hu0 : 0 < u := by linarith
  have hcu : 0 < c*u := mul_pos hc hu0
  calc
    _ ≤ (L*u)^2/(c*u)^2 := by gcongr
    _ = _ := by field_simp
theorem auxiliary_cross_log_weight {k L u v H : ℝ}
    (hk0 : 0 ≤ k) (hk : k ≤ L*u) (hu : 1 ≤ u) (hv : 1 ≤ v) (hH : 0 ≤ H) :
    k^2*((v^10)⁻¹)^2*(H*u^2+1) ≤ L^2*(H+1)*u^4 := by
  have hhu : H*u^2+1 ≤ (H+1)*u^2 := by nlinarith
  calc
    _ ≤ (L*u)^2*1*((H+1)*u^2) := by
      gcongr
      exact (auxiliary_threshold_bounds hv).1
    _ = _ := by ring
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
theorem auxiliary_cost_bound {N : ℕ} {T a b C H L c β k : ℝ}
    (hN : 0 < (N:ℝ)) (hlog : 1 ≤ Real.log (N:ℝ))
    (hT : 0 ≤ T) (hTN : T ≤ N) (ha : 0 ≤ a) (haβ : a ≤ (N:ℝ)^β)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hc : 0 < c)
    (hv : 1 ≤ Real.log a) (hcv : c*Real.log (N:ℝ) ≤ Real.log a)
    (hk0 : 0 ≤ k) (hk : k ≤ L*Real.log (N:ℝ)) :
    k^2*auxiliarySampleCost C H N N T a b ≤
      48000*(8*L^2/c^4/Real.log (N:ℝ)+
        2*L^2*(H+1)*(Real.log (N:ℝ))^4*(N:ℝ)^(β-1/12))+
      L^2*b^2*C/c^2 := by
  let u := Real.log (N:ℝ)
  let v := Real.log a
  let τ := ((v^10)⁻¹)^2
  have hu : 1 ≤ u := hlog
  have ht0 : 0 ≤ τ := by dsimp [τ]; positivity
  have hfreq := auxiliary_frequency_log hlog hN hT hTN
  have hfirst : k^2*τ*(2*(1+Real.log (2*T+1))) ≤ 8*L^2/c^4/u := by
    calc
      _ ≤ k^2*τ*(8*u) := mul_le_mul_of_nonneg_left hfreq (by positivity)
      _ = 8*(k^2*τ*u) := by ring
      _ ≤ 8*(L^2/c^4/u) := mul_le_mul_of_nonneg_left
        (auxiliary_threshold_log_weight hk0 hk hc hu hv hcv) (by norm_num)
      _ = _ := by ring
  have hscale : (N:ℝ)^(5/12:ℝ)*Real.sqrt (2*T)*a/N ≤ 2*(N:ℝ)^(β-1/12) := by
    apply le_trans _ (auxiliary_exceptional_power hN ha haβ)
    gcongr
  have hsecond : k^2*τ*((H*u^2+1)*(N:ℝ)^(5/12:ℝ)*Real.sqrt (2*T)*a/N) ≤
      2*L^2*(H+1)*u^4*(N:ℝ)^(β-1/12) := by
    calc
      _ = (k^2*τ*(H*u^2+1))*((N:ℝ)^(5/12:ℝ)*Real.sqrt (2*T)*a/N) := by ring
      _ ≤ (L^2*(H+1)*u^4)*(2*(N:ℝ)^(β-1/12)) := by
        apply mul_le_mul (auxiliary_cross_log_weight hk0 hk hu hv hH) hscale
        · positivity
        · positivity
      _ = _ := by ring
  have hthird : k^2*(b^2*(C/v^2)) ≤ L^2*b^2*C/c^2 := by
    calc
      _ = b^2*C*(k^2/v^2) := by ring
      _ ≤ b^2*C*(L^2/c^2) := mul_le_mul_of_nonneg_left
        (auxiliary_cofactor_log_weight hk0 hk hc hu hcv) (by positivity)
      _ = _ := by ring
  calc
    _ = 48000*(k^2*τ*(2*(1+Real.log (2*T+1)))+
      k^2*τ*((H*u^2+1)*(N:ℝ)^(5/12:ℝ)*Real.sqrt (2*T)*a/N))+
      k^2*(b^2*(C/v^2)) := by dsimp [auxiliarySampleCost,u,v,τ]; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond)
      (by norm_num)) hthird
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Filter
open scoped Topology
noncomputable def auxiliaryVanishingCost (H L c β X : ℝ) : ℝ :=
  48000*(8*L^2/c^4/Real.log X+
    2*L^2*(H+1)*(Real.log X)^4*X^(β-1/12))
theorem auxiliaryVanishingCost_nonneg {H L c β X : ℝ} (hH : 0 ≤ H)
    (hX : 1 ≤ X) : 0 ≤ auxiliaryVanishingCost H L c β X := by
  unfold auxiliaryVanishingCost
  have hl := Real.log_nonneg hX
  positivity
theorem auxiliaryVanishingCost_tendsto (H L c : ℝ) {β : ℝ} (hβ : β < 1/12) :
    Tendsto (auxiliaryVanishingCost H L c β) atTop (𝓝 0) := by
  have hlog := tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hp := log_power_div_power_tendsto_zero 4 (show 0 < 1/12-β by linarith)
  have hp' : Tendsto (fun X : ℝ => (Real.log X)^4*X^(β-1/12)) atTop (𝓝 0) := by
    apply hp.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    rw [show β-1/12=-(1/12-β) by ring,Real.rpow_neg hX.le]
    norm_num [div_eq_mul_inv]
  have h1 := hlog.const_mul (8*L^2/c^4)
  have h2 := hp'.const_mul (2*L^2*(H+1))
  have hh := (h1.add h2).const_mul 48000
  unfold auxiliaryVanishingCost
  simpa only [Function.comp_apply,div_eq_mul_inv,mul_assoc,mul_zero,add_zero] using hh
theorem auxiliary_cost_eventually_bound (C H L : ℝ) (hC : 0 ≤ C) (hH : 0 ≤ H)
    {α β : ℝ} (hα : 0 < α) :
    ∀ᶠ N : ℕ in atTop, ∀ T a b k : ℝ,
      0 ≤ T → T ≤ N → Real.exp (-1)*(N:ℝ)^α ≤ a → a ≤ (N:ℝ)^β →
      0 ≤ k → k ≤ L*Real.log (N:ℝ) →
      k^2*auxiliarySampleCost C H N N T a b ≤
        auxiliaryVanishingCost H L (α/2) β N+L^2*b^2*C/(α/2)^2 := by
  have hlow := (eventually_auxiliary_log_lower hα).filter_mono tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)
  filter_upwards [hlow,hlog,eventually_gt_atTop (0:ℕ)] with N hlow hlog hN
  intro T a b k hT hTN ha haβ hk0 hk
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hh := hlow a ha
  have ha0 : 0 ≤ a := le_trans (by positivity : 0 ≤ Real.exp (-1)*(N:ℝ)^α) ha
  exact auxiliary_cost_bound hn hlog hT hTN ha0 haβ hC hH
    (by positivity : 0<α/2) hh.1 hh.2 hk0 hk
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter
open scoped Classical Topology
theorem card_mul_sum_le_of_square {ι : Type*} (K : Finset ι) (F : ι → ℝ)
    {R : ℝ} (hR : 0 ≤ R) (hF : ∀ k ∈ K, (K.card:ℝ)^2*F k ≤ R) :
    (K.card:ℝ)*(∑ k ∈ K,F k) ≤ R := by
  by_cases hK : K.Nonempty
  · have hc : (0:ℝ)<K.card := by exact_mod_cast hK.card_pos
    apply (mul_le_mul_iff_right₀ hc).mp
    calc
      _ = ∑ k ∈ K,(K.card:ℝ)^2*F k := by rw [← mul_sum]; ring
      _ ≤ ∑ _k ∈ K,R := sum_le_sum hF
      _ = _ := by simp
  · have he : K=∅ := not_nonempty_iff_eq_empty.mp hK
    simpa only [he,card_empty,Nat.cast_zero,zero_mul] using hR
theorem auxiliary_cost_sum_bound (C H L : ℝ) (hC : 0 ≤ C) (hH : 0 ≤ H)
    {α β : ℝ} (hα : 0 < α) :
    ∀ᶠ N : ℕ in atTop, ∀ (K : Finset ℕ) (a : ℕ → ℝ) (T b : ℝ),
      (K.card:ℝ) ≤ L*Real.log (N:ℝ) → 0 ≤ T → T ≤ N →
      (∀ k ∈ K, Real.exp (-1)*(N:ℝ)^α ≤ a k ∧ a k ≤ (N:ℝ)^β) →
      (K.card:ℝ)*(∑ k ∈ K,auxiliarySampleCost C H N N T (a k) b) ≤
        auxiliaryVanishingCost H L (α/2) β N+L^2*b^2*C/(α/2)^2 := by
  filter_upwards [auxiliary_cost_eventually_bound C H L hC hH hα,
    eventually_ge_atTop (1:ℕ)] with N hN hN1
  intro K a T b hK hT hTN ha
  apply card_mul_sum_le_of_square K _
  · exact add_nonneg (auxiliaryVanishingCost_nonneg hH (by exact_mod_cast hN1))
      (by positivity)
  · intro k hk
    exact hN T (a k) b K.card hT hTN (ha k hk).1 (ha k hk).2 (by positivity) hK
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
open scoped Classical
noncomputable def auxiliaryLogBins (H α β X : ℝ) : Finset ℕ :=
  Icc ⌊H*Real.log (X^α)⌋₊ ⌊H*Real.log (X^β)⌋₊
theorem auxiliary_log_bins_card {H α β X : ℝ} (hH : 0 ≤ H)
    (hβ : 0 ≤ β) (hX : 0 < X) (hlog : 1 ≤ Real.log X) :
    ((auxiliaryLogBins H α β X).card:ℝ) ≤ (H*β+1)*Real.log X := by
  have hX1 : 1 ≤ X := by linarith [Real.log_le_sub_one_of_pos hX]
  have hQ : 1 ≤ X^β := Real.one_le_rpow hX1 hβ
  have hh := mrt_log_bin_card (P := X^α) hH hQ
  change ((auxiliaryLogBins H α β X).card:ℝ) ≤ _ at hh
  rw [Real.log_rpow hX] at hh
  nlinarith
theorem auxiliary_log_bins_endpoints {H α β X : ℝ} (hH : 1 ≤ H)
    (hβ : 0 ≤ β) (hX : 1 ≤ X) {k : ℕ} (hk : k ∈ auxiliaryLogBins H α β X) :
    Real.exp (-1)*X^α ≤ mrtPrimeLogLower H k ∧ mrtPrimeLogLower H k ≤ X^β := by
  exact mrt_log_bin_endpoints hH (Real.rpow_pos_of_pos (by linarith) _)
    (Real.one_le_rpow hX hβ) hk
theorem auxiliary_log_bins_mem {H α β X : ℝ} (hH : 0 ≤ H) (hX : 0 < X)
    {p : ℕ} (hp : p ∈ mrtPrimeBand (X^α) (X^β)) :
    mrtPrimeLogBin H p ∈ auxiliaryLogBins H α β X := by
  have ha := Real.rpow_pos_of_pos hX α
  have hb := Real.rpow_pos_of_pos hX β
  have hh := mrtPrimeBand_bounds ha.le hb.le hp
  exact mrt_prime_log_bin_range hH ha hh.1.le hh.2
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem auxiliary_range_scales (A : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : β < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℝ,
      Real.exp (-1)*(N:ℝ)^α ≤ a → a ≤ (N:ℝ)^β →
      A ≤ a ∧ 1 ≤ a ∧ 2 ≤ (N:ℝ)/a ∧ 2*(N:ℝ) ≤ a^(4/α) := by
  have hgrow := ((tendsto_rpow_atTop hα).const_mul_atTop (Real.exp_pos (-1))).comp
    tendsto_natCast_atTop_atTop
  have hratio := (tendsto_rpow_atTop (show 0<1-β by linarith)).comp
    tendsto_natCast_atTop_atTop
  have hlog := (eventually_auxiliary_log_lower hα).filter_mono tendsto_natCast_atTop_atTop
  filter_upwards [hgrow.eventually (eventually_ge_atTop (max A 1)),
    hratio.eventually (eventually_ge_atTop 2),hlog,eventually_ge_atTop (2:ℕ)] with
    N hA hr hlog hN a ha haβ
  have hn : (0:ℝ)<N := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0<2) hN
  have ha1 : 1 ≤ a := (le_max_right A 1).trans (hA.trans ha)
  have ha0 : 0 < a := by linarith
  have htwo : 2*(N:ℝ)^β ≤ N := by
    calc
      _ ≤ (N:ℝ)^(1-β)*(N:ℝ)^β := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = _ := by rw [← Real.rpow_add hn]; norm_num
  have hlogA := (hlog a ha).2
  have hpow : (N:ℝ)^2 ≤ a^(4/α) := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hn,Real.rpow_def_of_pos ha0]
    apply Real.exp_le_exp.mpr
    calc
      _ = (4/α)*((α/2)*Real.log (N:ℝ)) := by field_simp; ring
      _ ≤ (4/α)*Real.log a := mul_le_mul_of_nonneg_left hlogA (by positivity)
      _ = _ := mul_comm _ _
  refine ⟨(le_max_left A 1).trans (hA.trans ha),ha1,?_,?_⟩
  · apply (le_div_iff₀ ha0).mpr
    linarith
  · apply le_trans _ hpow
    have hn2 : (2:ℝ)≤N := by exact_mod_cast hN
    nlinarith
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology
noncomputable def auxiliarySquareError (α X : ℝ) : ℝ :=
  11264*Real.exp 1*(2/X^α+(2/X^α)^2)
theorem auxiliarySquareError_tendsto {α : ℝ} (hα : 0 < α) :
    Tendsto (auxiliarySquareError α) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hα)).const_mul 2
  have hh := (h.add (h.pow 2)).const_mul (11264*Real.exp 1)
  unfold auxiliarySquareError
  simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero,
    zero_pow (by omega : (2:ℕ)≠0),add_zero] using hh
theorem auxiliary_power_energy (P₀ Q₀ H : ℝ)
    (hP₀ : 2*Real.exp 1 ≤ P₀) (hPQ : P₀ ≤ Q₀)
    (hlogP : 1 ≤ Real.log P₀) (hQ₀ : 1 ≤ Real.log Q₀)
    (hH₀ : 2 ≤ mrtBaseResolution P₀ Q₀ (1/12)) (hH : 2 ≤ H)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hβ : β < 1/12) :
    ∃ D : ℝ, 0 < D ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      let P := mrtPrimeBand ((N:ℝ)^α) ((N:ℝ)^β)
      let K := auxiliaryLogBins H α β N
      let J := mellinBandCount Q₀ (Real.sqrt (Real.log (N:ℝ))) hQ₀
      let B := canonicalMellinBands P₀ Q₀ (1/12)
      ∀ (F : ℕ → ℂ), Multiplicative F → (∀ n, ‖F n‖ ≤ 1) →
      ∀ (E : Set ℝ) (T b : ℝ), MeasurableSet E → 0 < T → T ≤ N →
      E ⊆ Set.Ioc (-T) T → E ⊆ mrtNoSmallBand B.bins (B.polynomial F) B.threshold J →
      (∀ k ∈ K, ∀ t ∈ E, ‖mrtCofactorPolynomial P F N (mrtPrimeLogLower H k) t‖ ≤ b) →
      (∫ t in E, ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2) ≤
        ε+22528*Real.exp 1/H+D*b^2+
        48*Real.exp 1*(((Ioc N (2*N)).filter (mrtPrimeAvoids P)).card:ℝ)/N := by
  have hB : 1 ≤ 4/α := (le_div_iff₀ hα).mpr (by linarith)
  obtain ⟨C,A,hC,hA,henergy⟩ := auxiliary_exceptional_energy P₀ Q₀ (4/α)
    hP₀ hPQ hlogP hQ₀ hH₀ hB
  let L := H*β+1
  have hL : 0 < L := by dsimp [L]; nlinarith
  let D := 8*L^2*C/(α/2)^2
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro ε hε
  have herr := (auxiliarySquareError_tendsto hα).add
    ((auxiliaryVanishingCost_tendsto (mrtBaseResolution P₀ Q₀ (1/12)) L (α/2) hβ).const_mul 8)
  simp only [mul_zero,add_zero] at herr
  have hevent := henergy.filter_mono tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)
  have hprime := ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 2)
  have hsmall := (herr.eventually (eventually_lt_nhds hε)).filter_mono tendsto_natCast_atTop_atTop
  filter_upwards [hevent,auxiliary_range_scales A hα (show β<1 by linarith),
    auxiliary_cost_sum_bound C (mrtBaseResolution P₀ Q₀ (1/12)) L hC.le
      (mrtBaseResolution_pos _ _ _).le hα,hlog,hprime,hsmall,
    eventually_ge_atTop (2:ℕ)] with N hevent hrange hcost hlog hprime hsmall hN
  dsimp only at hevent ⊢
  intro F hF hFb E T b hEm hT hTN hET hEres hb
  let P := mrtPrimeBand ((N:ℝ)^α) ((N:ℝ)^β)
  let K := auxiliaryLogBins H α β N
  have hn : (0:ℝ)<N := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0<2) hN
  have hn1 : (1:ℝ)≤N := by exact_mod_cast le_trans (by norm_num : 1≤2) hN
  have heps := mrt_prime_log_width hH
  have hend k (hk : k∈K) := auxiliary_log_bins_endpoints (show 1≤H by linarith)
    (show 0≤β by linarith) hn1 hk
  have hr k (hk : k∈K) := hrange (mrtPrimeLogLower H k) (hend k hk).1 (hend k hk).2
  have hbound := hevent N P K (mrtPrimeLogBin H) (mrtPrimeLogLower H) (Real.exp (1/H))
    (by omega) (fun _ hp => mrtPrimeBand_prime hp)
    (fun _ hp => auxiliary_log_bins_mem (by linarith) hn hp) heps.1 heps.2.1
    (fun p hp => mrt_prime_log_bin_bounds (by linarith) (mrtPrimeBand_prime hp).one_le)
    (fun k hk => ⟨(hr k hk).1,(hr k hk).2.2.1⟩) F hF hFb E T b hEm hT hTN hET hEres
    (fun k hk => (show 2*T≤2*(N:ℝ) by linarith).trans (hr k hk).2.2.2) hb
  have hc := hcost K (mrtPrimeLogLower H) T b
    (auxiliary_log_bins_card (by linarith) (show 0≤β by linarith) hn hlog) hT.le hTN hend
  have hpq : (N:ℝ)^α ≤ (N:ℝ)^β := Real.rpow_le_rpow_of_exponent_le hn1 hαβ
  have hs := primeBand_square_mass_le hprime hpq
  change (∑ p ∈ P,1/(p:ℝ)^2) ≤ 2/(N:ℝ)^α at hs
  have hs0 : 0 ≤ ∑ p ∈ P,1/(p:ℝ)^2 := sum_nonneg (fun _ _ => by positivity)
  have hratio : T/(N:ℝ) ≤ 1 := (div_le_one hn).mpr hTN
  have hbase : 5632*Real.exp 1*(T/N+1)*
      ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2+(Real.exp (1/H)-1)) ≤
      auxiliarySquareError α N+22528*Real.exp 1/H := by
    calc
      _ ≤ 11264*Real.exp 1*(2/(N:ℝ)^α+(2/(N:ℝ)^α)^2+2/H) := by
        apply mul_le_mul
        · calc
            _ ≤ 5632*Real.exp 1*2 := mul_le_mul_of_nonneg_left
              (by linarith only [hratio]) (by positivity)
            _ = _ := by ring
        · exact add_le_add (add_le_add hs (pow_le_pow_left₀ hs0 hs 2)) heps.2.2
        · exact add_nonneg (add_nonneg hs0 (sq_nonneg _)) (sub_nonneg.mpr heps.1)
        · positivity
      _ = _ := by dsimp [auxiliarySquareError]; ring
  have hbad : 16*Real.exp 1*(T/N+2)*
      (((Ioc N (2*N)).filter (mrtPrimeAvoids P)).card:ℝ)/N ≤
      48*Real.exp 1*(((Ioc N (2*N)).filter (mrtPrimeAvoids P)).card:ℝ)/N := by
    have hcoef : 16*Real.exp 1*(T/N+2) ≤ 48*Real.exp 1 := by
      calc
        _ ≤ 16*Real.exp 1*3 := mul_le_mul_of_nonneg_left
          (by linarith only [hratio]) (by positivity)
        _ = _ := by ring
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)) hn.le
  have hmul := mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤8)
  change (∫ t in E, ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2) ≤
    ε+22528*Real.exp 1/H+D*b^2+
      48*Real.exp 1*(((Ioc N (2*N)).filter (mrtPrimeAvoids P)).card:ℝ)/N
  change auxiliarySquareError α N+
    8*auxiliaryVanishingCost (mrtBaseResolution P₀ Q₀ (1/12)) L (α/2) β N<ε at hsmall
  calc
    _ ≤ _ := hbound
    _ ≤ (auxiliarySquareError α N+22528*Real.exp 1/H)+
        8*(auxiliaryVanishingCost (mrtBaseResolution P₀ Q₀ (1/12)) L (α/2) β N+
          L^2*b^2*C/(α/2)^2)+
        48*Real.exp 1*(((Ioc N (2*N)).filter (mrtPrimeAvoids P)).card:ℝ)/N := add_le_add (add_le_add hbase (by simpa only [mul_assoc] using hmul)) hbad
    _ = (auxiliarySquareError α N+
        8*auxiliaryVanishingCost (mrtBaseResolution P₀ Q₀ (1/12)) L (α/2) β N)+
        22528*Real.exp 1/H+D*b^2+
        48*Real.exp 1*(((Ioc N (2*N)).filter (mrtPrimeAvoids P)).card:ℝ)/N := by
      dsimp only [D]
      ring
    _ ≤ _ := by gcongr
end JointDickman
end OAI
end
