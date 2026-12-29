/-
Apache-2.0 (see ../../LICENSES/Apache-2.0.txt). Adapted for Lean 4.37.1 from
CGandGameEngineLearner/goldbach-proofs@99902c2bc14b6f097f42b8fc63f0ecc4a78bc697,
lean/Conjectures/Erdos/P1122.lean by luo-xiaohui, lines 452–1294.
Extracted sections, module boundaries and local API repairs for Erdős #1122.
-/
module

public import Erdos1122.Intervals.PrimeWindows
public import Erdos1122.Intervals.Sampling
public import Erdos1122.Intervals.Cofactors

@[expose] public section

namespace P1122

open Finset Filter
open scoped Classical Topology

noncomputable section

namespace LargePrimes

def phase (P : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else Complex.exp ((↑(t * additiveOn P a n) : ℂ) * Complex.I),
    by simp⟩

theorem phase_norm (P : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    ‖phase P a t n‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    simp
  · change ‖(if n = 0 then 0 else
        Complex.exp ((↑(t * additiveOn P a n) : ℂ) * Complex.I))‖ ≤ 1
    simp [hn, Complex.norm_exp, Complex.mul_re]

theorem phase_multiplicative (P : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :
    (phase P a t).IsMultiplicative := by
  constructor
  · change (if (1 : ℕ) = 0 then 0 else
        Complex.exp ((↑(t * additiveOn P a 1) : ℂ) * Complex.I)) = 1
    simp
  · intro m n hcop
    by_cases hm : m = 0
    · subst m
      simp
    by_cases hn : n = 0
    · subst n
      simp
    change (if m*n = 0 then 0 else
      Complex.exp ((↑(t * additiveOn P a (m*n)) : ℂ) * Complex.I)) = _
    rw [ite_eq_right (mul_ne_zero hm hn), additiveOn_coprime P a hcop, mul_add,
      Complex.ofReal_add, add_mul, Complex.exp_add]
    change _ = (if m = 0 then 0 else
      Complex.exp ((↑(t * additiveOn P a m) : ℂ) * Complex.I)) *
      (if n = 0 then 0 else Complex.exp ((↑(t * additiveOn P a n) : ℂ) * Complex.I))
    rw [ite_eq_right hm, ite_eq_right hn]

theorem phase_prime_pow_of_notMem {P : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hpP : p ∉ P) (a : ℕ → ℝ) (t : ℝ) (k : ℕ) :
    phase P a t (p^k) = 1 := by
  change (if p^k = 0 then 0 else
      Complex.exp ((↑(t * additiveOn P a (p^k)) : ℂ) * Complex.I)) = 1
  rw [ite_eq_right (pow_ne_zero k hp.ne_zero)]
  by_cases hk : k = 0
  · subst k
    simp
  · have hz : additiveOn P a (p^k) = 0 := by
      unfold additiveOn
      rw [Nat.primeFactors_prime_pow hk hp, filter_singleton, ite_eq_right hpP, sum_empty]
    simp [hz]

open OAI.JointDickman OAI.TwoPointCorrelations
open MeasureTheory

private theorem empty_weight (f : ArithmeticFunction ℂ) :
    finiteWeightedCoefficient f ∅ (fun _ => 1) = f := by
  apply ArithmeticFunction.ext
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · simp [finiteWeightedCoefficient, finitePrimeWeight, hn]

private theorem cofactor_away {A H α β : ℝ}
    (hA : 0 < A) (hH : 2 ≤ H) (hα : 0 < α) (hαβ : α ≤ β)
    (hβ : β < 1/12) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ N : ℕ in atTop,
      ∀ x : ℝ, (N:ℝ)/A ≤ x →
      ∀ f : ArithmeticFunction ℂ, f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      (∀ p k : ℕ, p.Prime → (p:ℝ) ≤ x^(1/4:ℝ) → f (p^k) = 1) →
      ∀ k ∈ auxiliaryLogBins H α β N, ∀ t : ℝ, U ≤ |t| → |t| ≤ N →
        ‖mrtCofactorPolynomial (mrtPrimeBand ((N:ℝ)^α) ((N:ℝ)^β))
          f N (mrtPrimeLogLower H k) t‖ ≤ ε := by
  have hc : 0 < α/4 := by positivity
  have hc1 : α/4 ≤ 1 := by linarith
  obtain ⟨U,K,hU,_,hbound⟩ :=
    finite_weight_count_window_away_zero hc hc1 ∅ (by simp) hε
  refine ⟨U,hU,?_⟩
  have hdiv : Tendsto (fun N : ℕ => (N:ℝ)/A) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hA
  have hcut := (eventually_scaled_power_lt (show α/4 < α by linarith)
    (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<1)).filter_mono
      tendsto_natCast_atTop_atTop
  have hscale := (eventually_scaled_power_lt (show α/4 < (1/4:ℝ) by linarith)
    (by norm_num : (0:ℝ)<2) hA).filter_mono tendsto_natCast_atTop_atTop
  filter_upwards [hcut,hscale,auxiliary_cofactor_floor_scales,
    auxiliary_range_scales 1 hα (show β<1 by linarith),
    hdiv.eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (K:ℝ)),eventually_ge_atTop (1:ℕ)] with
    N hcut hscale hfloor hrange hdiv1 hKroot hN
  intro x hx f hf hfb hlocal k hk t htlo hthi
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hend := auxiliary_log_bins_endpoints (show 1≤H by linarith)
    (show 0≤β by linarith) hn1 hk
  have ha := (hrange _ hend.1 hend.2).2.1
  have haQuarter : mrtPrimeLogLower H k ≤ (N:ℝ)^(1/4:ℝ) := hend.2.trans
    (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  obtain ⟨hm,hnorm,hnupper⟩ := hfloor _ ha haQuarter
  have hmK : K ≤ ⌊(N:ℝ)/mrtPrimeLogLower H k⌋₊ := by exact_mod_cast hKroot.trans hm
  have hcupper : (⌊(2*N:ℝ)/mrtPrimeLogLower H k⌋₊:ℝ)^(α/4) ≤ (2*(N:ℝ))^(α/4) :=
    Real.rpow_le_rpow (by positivity) hnupper hc.le
  have hrootx : ((N:ℝ)/A)^(1/4:ℝ) ≤ x^(1/4:ℝ) :=
    Real.rpow_le_rpow (by positivity) hx (by norm_num)
  rw [← empty_weight f]
  apply hbound N (mrtPrimeLogLower H k) ha hmK f hf hfb
    ?_ ?_ _ ?_ (disjoint_empty_left _) (fun _ => 1) (by simp) t htlo (hthi.trans hnorm)
  · intro p k hp hpc _
    exact hlocal p k hp (hpc.trans (hcupper.trans (hscale.le.trans hrootx)))
  · intro D hD n _
    have hDe : D = ∅ := by simpa using hD
    simp [hDe]
  · intro p hp
    have hb := mrtPrimeBand_bounds (Real.rpow_nonneg hn.le α) (Real.rpow_nonneg hn.le β) hp
    refine ⟨mrtPrimeBand_prime hp, ?_, ?_⟩
    · exact hcupper.trans_lt ((show (2*(N:ℝ))^(α/4)<(N:ℝ)^α by simpa using hcut).trans hb.1)
    · exact hb.2.trans ((Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : β≤1/2)).trans hm)

private theorem exceptional_energy (P₀ Q₀ : ℝ)
    (hP : 2*Real.exp 1 ≤ P₀) (hPQ : P₀ ≤ Q₀)
    (hlogP : 1 ≤ Real.log P₀) (hQ : 1 ≤ Real.log Q₀)
    (hRes : 2 ≤ mrtBaseResolution P₀ Q₀ (1/12))
    {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ N : ℕ in atTop,
      let B := canonicalMellinBands P₀ Q₀ (1/12)
      let J := mellinBandCount Q₀ (Real.sqrt (Real.log (N:ℝ))) hQ
      ∀ x : ℝ, (N:ℝ)/A ≤ x →
      ∀ f : ArithmeticFunction ℂ, f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      (∀ p k : ℕ, p.Prime → (p:ℝ) ≤ x^(1/4:ℝ) → f (p^k) = 1) →
      ∀ S : Set ℝ, MeasurableSet S → S ⊆ Set.Ioc (-(N:ℝ)) N →
      S ⊆ mrtNoSmallBand B.bins (B.polynomial f) B.threshold J →
      (∀ t ∈ S, U ≤ |t|) →
      (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2) ≤ ε := by
  let H := max 2 (90112*Real.exp 1/ε)
  have hH : 2 ≤ H := le_max_left _ _
  have hHpos : 0 < H := by linarith
  have hwidth : 22528*Real.exp 1/H ≤ ε/4 := by
    apply (div_le_iff₀ hHpos).mpr
    have hh := (div_le_iff₀ hε).mp (show 90112*Real.exp 1/ε ≤ H from le_max_right _ _)
    nlinarith only [hh]
  obtain ⟨α,β,hα,hαβ,hβ,hdensity⟩ :=
    exists_auxiliary_power_band (show 0<ε/(192*Real.exp 1) by positivity)
      (by norm_num : (0:ℝ)<1/12)
  obtain ⟨D,hD,henergy⟩ := auxiliary_power_energy P₀ Q₀ H hP hPQ hlogP hQ hRes hH hα hαβ hβ
  let b := min 1 (ε/(4*D))
  have hb : 0 < b := lt_min (by norm_num) (by positivity)
  have hbcost : D*b^2 ≤ ε/4 := by
    have hh := (le_div_iff₀ (by positivity : 0<4*D)).mp
      (show b ≤ ε/(4*D) from min_le_right _ _)
    have hb1 : b ≤ 1 := min_le_left _ _
    have hb2 : b^2 ≤ b := by nlinarith only [hb,hb1]
    nlinarith only [hh,mul_le_mul_of_nonneg_left hb2 hD.le]
  obtain ⟨U,hU,hcofactor⟩ := cofactor_away hA hH hα hαβ hβ hb
  refine ⟨U,hU,?_⟩
  filter_upwards [henergy (ε/4) (by positivity),hcofactor,hdensity,
    eventually_gt_atTop (0:ℕ)] with N henergy hcofactor hdensity hN
  dsimp only at henergy ⊢
  intro x hx f hf hfb hlocal S hSm hSN hSres hSU
  have he := henergy f (fun _ _ _ _ hcop => hf.2 hcop) hfb
    S N b hSm (by exact_mod_cast hN) le_rfl hSN hSres (by
      intro k hk t ht
      exact hcofactor x hx f hf hfb hlocal k hk t (hSU t ht)
        (abs_le.mpr ⟨(hSN ht).1.le,(hSN ht).2⟩))
  have hdensity' : 48*Real.exp 1*
      (((Ioc N (2*N)).filter (mrtPrimeAvoids (mrtPrimeBand ((N:ℝ)^α) ((N:ℝ)^β)))).card:ℝ)/N ≤
        ε/4 := by
    have hh := mul_le_mul_of_nonneg_left hdensity (by positivity : 0 ≤ 48*Real.exp 1)
    convert hh using 1 <;> field_simp
    norm_num
  linarith only [he,hwidth,hbcost,hdensity']

theorem phase_away_spectral :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ A : ℝ, 0 < A →
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ N : ℕ in atTop,
      ∀ x : ℝ, (N:ℝ)/A ≤ x →
      ∀ f : ArithmeticFunction ℂ, f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      (∀ p k : ℕ, p.Prime → (p:ℝ) ≤ x^(1/4:ℝ) → f (p^k) = 1) →
      ∀ S : Set ℝ, MeasurableSet S → ∀ T : ℝ, 0 < T → T ≤ N →
      S ⊆ Set.Ioc (-T) T → (∀ t ∈ S, U ≤ |t|) →
      (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2) ≤
        4/L+canonicalAffineBase C L+canonicalAffineSlope C L*T/N := by
  obtain ⟨C,hC,hcanonical⟩ := canonical_affine_energy
  refine ⟨C,hC,?_⟩
  filter_upwards [hcanonical,eventually_mellin_application_scales,
    eventually_gt_atTop (0:ℝ)] with L hcan hscale hL
  obtain ⟨hP,hPQ,hlogP,hQ,_,hRes⟩ := hscale
  intro A hA
  obtain ⟨U,hU,hex⟩ := exceptional_energy (mellinFirstPrime L) (mellinLastPrime L)
    hP hPQ (by linarith) hQ hRes hA (by positivity : 0<(1:ℝ)/L)
  refine ⟨U,hU,?_⟩
  filter_upwards [hcan hQ,hex] with N hcan hex
  dsimp only at hcan hex
  intro x hx f hf hfb hlocal S hSm T hT hTN hS hSU
  let B := canonicalMellinBands (mellinFirstPrime L) (mellinLastPrime L) (1/12)
  let J := mellinBandCount (mellinLastPrime L) (Real.sqrt (Real.log (N:ℝ))) hQ
  let R := S ∩ mrtNoSmallBand B.bins (B.polynomial f) B.threshold J
  have hRm : MeasurableSet R := hSm.inter
    (mrt_no_small_band_measurable _ _ _ (B.polynomial_continuous f) J)
  have hRN : R ⊆ Set.Ioc (-(N:ℝ)) N := by
    intro t ht
    have h := hS ht.1
    exact ⟨by linarith [h.1],h.2.trans hTN⟩
  have he := hex x hx f hf hfb hlocal R hRm hRN Set.inter_subset_right
    (fun t ht => hSU t ht.1)
  have hc := hcan f (fun _ _ _ _ hcop => hf.2 hcop) hfb S T hSm hT hS
  dsimp only [R,B,J] at he
  linear_combination hc + 4*he

def band (X : ℕ) : Finset ℕ :=
  OAI.JointDickman.largePrimeSet X ((X:ℝ)^(1/4:ℝ))

theorem mem_band {X p : ℕ} :
    p ∈ band X ↔ p ≤ X ∧ p.Prime ∧ (X:ℝ)^(1/4:ℝ) < (p:ℝ) := by
  simp only [band,largePrimeSet,Nat.floor_natCast, mem_filter,Nat.mem_primesLE,and_assoc]

private theorem prefix_sum (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (a : ℕ → ℝ) (M : ℕ) :
    (∑ n ∈ Icc 1 M, (additiveOn P a n - primeMeanOn P a)) =
      ∑ p ∈ P, a p * (((M/p : ℕ):ℝ)-(M:ℝ)/p) := by
  have hsum : (∑ n ∈ Icc 1 M, additiveOn P a n) =
      ∑ p ∈ P, a p * ((M/p : ℕ):ℝ) := by
    calc
      _ = ∑ n ∈ Icc 1 M, ∑ p ∈ P, a p * (if p ∣ n then 1 else 0) := by
        apply sum_congr rfl
        intro n hn
        rw [additiveOn_eq_sum_dvd hP a ((mem_Icc.mp hn).1), sum_filter]
        exact sum_congr rfl (fun p _ => by split_ifs <;> simp)
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro p hp
        rw [← mul_sum, mrt_count_multiples (hP p hp).pos]
  rw [sum_sub_distrib,hsum,sum_const,Nat.card_Icc]
  simp only [Nat.add_sub_cancel,nsmul_eq_mul,primeMeanOn,mul_sum, mul_sub,sum_sub_distrib]
  congr 1
  exact sum_congr rfl (fun _ _ => by ring)

theorem prefix_error (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (a : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K) (ha : ∀ p ∈ P, |a p| ≤ K) (M : ℕ) :
    |∑ n ∈ Icc 1 M, (additiveOn P a n - primeMeanOn P a)| ≤ K*(P.card:ℝ) := by
  rw [prefix_sum P hP a M]
  calc
    _ ≤ ∑ p ∈ P, |a p * (((M/p : ℕ):ℝ)-(M:ℝ)/p)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ P, K := by
      apply sum_le_sum
      intro p hp
      have hlo := Nat.floor_le (show (0:ℝ) ≤ (M:ℝ)/p by positivity)
      have hhi := Nat.lt_floor_add_one ((M:ℝ)/p)
      rw [Nat.floor_div_eq_div] at hlo hhi
      have he : |((M/p : ℕ):ℝ)-(M:ℝ)/p| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      rw [abs_mul]
      simpa using mul_le_mul (ha p hp) he (abs_nonneg _) hK
    _ = _ := by simp [mul_comm]

private theorem additive_abs_of_card (P : Finset ℕ) (a : ℕ → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (ha : ∀ p ∈ P, |a p| ≤ K) {n J : ℕ}
    (hJ : (n.primeFactors.filter (· ∈ P)).card ≤ J) :
    |additiveOn P a n| ≤ K*(J:ℝ) := by
  unfold additiveOn
  calc
    _ ≤ ∑ p ∈ n.primeFactors.filter (· ∈ P), |a p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ n.primeFactors.filter (· ∈ P), K :=
      sum_le_sum (fun p hp => ha p (mem_filter.mp hp).2)
    _ ≤ _ := by
      simpa only [sum_const,nsmul_eq_mul,mul_comm] using
        mul_le_mul_of_nonneg_left (by exact_mod_cast hJ : (↑(n.primeFactors.filter (· ∈ P)).card:ℝ)≤J) hK

private theorem mean_abs (P : Finset ℕ) (a : ℕ → ℝ)
    {K : ℝ} (ha : ∀ p ∈ P, |a p| ≤ K) :
    |primeMeanOn P a| ≤ K * ∑ p ∈ P, (1:(ℝ))/(p:ℝ) := by
  unfold primeMeanOn
  calc
    _ ≤ ∑ p ∈ P, |a p/(p:ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ P, K*(1/(p:ℝ)) := by
      apply sum_le_sum
      intro p hp
      rw [abs_div,abs_of_nonneg (show (0:ℝ) ≤ (p:ℝ) from Nat.cast_nonneg p), mul_one_div]
      exact div_le_div_of_nonneg_right (ha p hp) (Nat.cast_nonneg p)
    _ = _ := (mul_sum _ _ _).symm

theorem bounded_large_values {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ X : ℕ in atTop, ∀ a : ℕ → ℝ, (∀ p ∈ band X, |a p| ≤ K) →
      |primeMeanOn (band X) a| ≤ K*(-Real.log (1/4)+1) ∧
        ∀ n : ℕ, 0 < n → n ≤ 8*X → |additiveOn (band X) a n| ≤ 5*K := by
  have hm := (rough_prime_mass_bounded (show (0:ℝ) < 1/4 by norm_num)
    (show (1/4:ℝ) ≤ 1 by norm_num)).filter_mono tendsto_natCast_atTop_atTop
  have ht := (eventually_scaled_power_lt (show (1/5:ℝ) < 1/4 by norm_num)
    (show (0:ℝ) < 8 by norm_num) (show (0:ℝ) < 1 by norm_num)).filter_mono
      tendsto_natCast_atTop_atTop
  filter_upwards [hm,ht,eventually_ge_atTop (1:ℕ)] with X hm ht hX
  intro a ha
  refine ⟨(mean_abs _ _ ha).trans
    (mul_le_mul_of_nonneg_left (hm (band X) ?_) hK),?_⟩
  · intro p hp
    obtain ⟨hpx,hp,hy⟩ := mem_band.mp hp
    exact ⟨hp,hy,by exact_mod_cast hpx⟩
  · intro n hn hnX
    let D := n.primeFactors.filter (· ∈ band X)
    have hXr : (1:ℝ) < 8*(X:ℝ) := by
      have hh : (1:ℝ) ≤ X := by exact_mod_cast hX
      linarith
    have hd (p : ℕ) (hp : p ∈ D) : (8*(X:ℝ))^(1/5:ℝ) ≤ (p:ℝ) := by
      have hpp := (mem_band.mp (mem_filter.mp hp).2).2.2
      exact (show (8*(X:ℝ))^(1/5:ℝ) < (X:ℝ)^(1/4:ℝ) by simpa using ht).le.trans hpp.le
    have hprod : (∏ p ∈ D, (p:ℝ)) ≤ 8*(X:ℝ) := by
      have hdvd : (∏ p ∈ D,p) ∣ n :=
        (prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
      rw [← Nat.cast_prod, ← Nat.cast_ofNat (R := ℝ), ← Nat.cast_mul]
      exact_mod_cast (Nat.le_of_dvd hn hdvd).trans hnX
    have hJ := power_lower_subset_card hXr (show (0:ℝ)<1/5 by norm_num) D hd hprod
    have hJ' : D.card ≤ 5 := hJ.trans (by norm_num)
    simpa only [Nat.cast_ofNat,mul_comm] using additive_abs_of_card _ _ hK ha hJ'

def centeredCoefficient (X : ℕ) (D : ℝ) (a : ℕ → ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => if 0 < n ∧ n ≤ 8*X then
      (↑((additiveOn (band X) a n - primeMeanOn (band X) a)/D) : ℂ) else 0,
    by simp⟩

private theorem centeredCoefficient_norm {X : ℕ} {D : ℝ} {a : ℕ → ℝ}
    (hD : 0 < D)
    (hbounded : ∀ n : ℕ, 0 < n → n ≤ 8*X →
      |additiveOn (band X) a n| + |primeMeanOn (band X) a| ≤ D) :
    ∀ n, ‖centeredCoefficient X D a n‖ ≤ 1 := by
  intro n
  change ‖(if 0 < n ∧ n ≤ 8*X then
    (↑((additiveOn (band X) a n - primeMeanOn (band X) a)/D) : ℂ) else 0)‖ ≤ 1
  split_ifs with hn
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hD]
    exact (div_le_one hD).mpr ((abs_sub _ _).trans (hbounded n hn.1 hn.2))
  · simp

private theorem phase_taylor {x D s : ℝ} (hD : 0 < D) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hx : |x| ≤ D) :
    ‖Complex.exp ((↑(s/D*x):ℂ)*Complex.I) - 1 - (↑(s/D*x):ℂ)*Complex.I‖ ≤ s^2 := by
  have hw : ‖(↑(s/D*x):ℂ)*Complex.I‖ ≤ s := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg (div_nonneg hs hD.le)]
    calc
      _ ≤ (s/D)*D := mul_le_mul_of_nonneg_left hx (div_nonneg hs hD.le)
      _ = s := div_mul_cancel₀ _ hD.ne'
  exact (Complex.norm_exp_sub_one_sub_id_le (hw.trans hs1)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hw 2)

private theorem angular_congr {S : Finset ℕ} {f g : ℕ → ℂ}
    (h : ∀ n ∈ S, f n = g n) (t : ℝ) :
    angularMellinPolynomial S f t = angularMellinPolynomial S g t := by
  unfold angularMellinPolynomial
  exact sum_congr rfl (fun n hn => by rw [h n hn])

private theorem set_energy_le_interval (f : ℕ → ℂ) (N : ℕ) {T : ℝ}
    (hT : 0 ≤ T) {S : Set ℝ} (hS : S ⊆ Set.Ioc (-T) T) :
    (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2) ≤
      ∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2 :=
  mrt_restricted_square_le_interval (angularMellinPolynomial_continuous _ _) hT hS

private theorem high_transfer {X N : ℕ} {D s A B T : ℝ} {a : ℕ → ℝ}
    (hN : 0 < N) (hNX : N ≤ 4*X) (hD : 0 < D) (hs : 0 < s) (hs1 : s ≤ 1)
    (hbounded : ∀ n : ℕ, 0 < n → n ≤ 8*X →
      |additiveOn (band X) a n| + |primeMeanOn (band X) a| ≤ D)
    {S : Set ℝ} (hT : 0 < T) (hS : S ⊆ Set.Ioc (-T) T)
    (hphase : (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N))
        (phase (band X) a (s/D)) t‖^2) ≤ A+B*T/N)
    (hone : (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N))
        (phase ∅ a (s/D)) t‖^2) ≤ A+B*T/N) :
    (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N))
        (centeredCoefficient X D a) t‖^2) ≤
      8/s^2*(A+B*T/N)+128*Real.exp 1*s^2*(T/N+1) := by
  let P := band X
  let g := centeredCoefficient X D a
  let F := phase P a (s/D)
  let G := phase ∅ a (s/D)
  let c := Complex.exp ((↑(s/D*primeMeanOn P a):ℂ)*Complex.I)
  let ω := (s:ℂ)*Complex.I
  let K := Ioc N (2*N)
  let r : ℕ → ℂ := fun n => if n ∈ K then F n-c*G n-ω*g n else 0
  have hc : ‖c‖ ≤ 1 := by simp [c,Complex.norm_exp,Complex.mul_re]
  have hw : ‖ω‖ = s := by simp [ω,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  have hr (n : ℕ) : ‖r n‖ ≤ 2*s^2 := by
    by_cases hn : n ∈ K
    · have hnp : 0 < n := hN.trans (mem_Ioc.mp hn).1
      have hnx : n ≤ 8*X := by have hh := (mem_Ioc.mp hn).2; omega
      have hz := hbounded n hnp hnx
      have hzn : |additiveOn P a n| ≤ D := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hz
      have hm : |primeMeanOn P a| ≤ D := le_trans (le_add_of_nonneg_left (abs_nonneg _)) hz
      have hF : F n = Complex.exp ((↑(s/D*additiveOn P a n):ℂ)*Complex.I) := by
        simp [F,phase,hnp.ne']
      have hG : G n = 1 := by simp [G,phase,hnp.ne',additiveOn]
      have hg : g n = (↑((additiveOn P a n-primeMeanOn P a)/D):ℂ) := by
        simp [g,P,centeredCoefficient,hnp,hnx]
      have heq : r n =
          (F n-1-(↑(s/D*additiveOn P a n):ℂ)*Complex.I) -
          (c-1-(↑(s/D*primeMeanOn P a):ℂ)*Complex.I) := by
        simp only [r,hn,ite_true,hG,mul_one,hg,ω]
        push_cast
        ring
      rw [heq,hF]
      exact (norm_sub_le _ _).trans (by
        change _ + ‖Complex.exp ((↑(s/D*primeMeanOn P a):ℂ)*Complex.I) -
          1 - (↑(s/D*primeMeanOn P a):ℂ)*Complex.I‖ ≤ _
        linarith [phase_taylor hD hs.le hs1 hzn,phase_taylor hD hs.le hs1 hm])
    · simp [r,hn,sq_nonneg]
  have hid (t : ℝ) :
      angularMellinPolynomial K (fun n => (F n-c*G n)-(1:ℂ)*r n) t =
        ω*angularMellinPolynomial K g t := by
    rw [← angularMellinPolynomial_const_mul]
    apply angular_congr
    intro n hn
    simp only [r,hn,ite_true,one_mul,sub_sub_cancel]
  have he₁ := angularMellin_centered_energy K F G hc hT.le hS
  have he₂ := angularMellin_centered_energy K (fun n => F n-c*G n) r
    (norm_one.le : ‖(1:ℂ)‖ ≤ 1) hT.le hS
  simp_rw [hid,norm_mul,hw,mul_pow,MeasureTheory.integral_const_mul] at he₂
  have he₃ := (set_energy_le_interval r N hT.le hS).trans
    (angularMellin_dyadic_mean_square r (by positivity) hr hN hT)
  change (∫ t in S, ‖angularMellinPolynomial K g t‖^2) ≤ _
  have hcost : s^2*(∫ t in S, ‖angularMellinPolynomial K g t‖^2) ≤
      8*(A+B*T/N)+128*Real.exp 1*s^4*(T/N+1) := by
    linear_combination he₂ + 2*he₁ + 4*hphase + 4*hone + 2*he₃
  calc
    _ ≤ (8*(A+B*T/N)+128*Real.exp 1*s^4*(T/N+1))/s^2 :=
      (le_div_iff₀ (sq_pos_of_pos hs)).mpr (by simpa [mul_comm] using hcost)
    _ = _ := by field_simp

private theorem small_frequency_energy {K D c U δ : ℝ}
    (hK : 0 ≤ K) (hD : 0 < D) (hc : 0 < c) (hU : 0 < U) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ a : ℕ → ℝ, (∀ p ∈ band X, |a p| ≤ K) →
      ∀ N : ℕ, c*(X:ℝ) ≤ N → N ≤ 4*X →
      (∫ t in -U..U, ‖angularMellinPolynomial (Ioc N (2*N))
        (centeredCoefficient X D a) t‖^2) ≤ δ := by
  obtain ⟨C,hC,hcheb⟩ := PrimeSums.chebyshev
  let e := Real.sqrt (δ/(2*U))
  have he : 0 < e := Real.sqrt_pos.mpr (by positivity)
  have hlim : Tendsto (fun X : ℕ => (5+3*U)*K*C/(D*c*Real.log X)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (mul_pos hD hc)
  filter_upwards [hlim.eventually (eventually_le_nhds he),eventually_ge_atTop (2:ℕ)]
    with X herr hX
  intro a ha N hNX hNX'
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0<X by omega)
  have hn : (0:ℝ) < N := (mul_pos hc hx).trans_le hNX
  have hX2 : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hlog : 0 < Real.log (X:ℝ) := Real.log_pos (by linarith)
  let f := centeredCoefficient X D a
  let P := band X
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (mem_band.mp hp).2.1
  have hcP : (P.card:ℝ) ≤ C*(X:ℝ)/Real.log X := by
    have hh : P.card ≤ Nat.primeCounting X := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact card_le_card (fun p hp =>
        Nat.mem_primesLE.mpr ⟨(mem_band.mp hp).1,hP p hp⟩)
    exact (show (P.card:ℝ) ≤ Nat.primeCounting X by exact_mod_cast hh).trans
      (by simpa only [Nat.floor_natCast] using hcheb (X:ℝ) hX2)
  have hprefix (u : ℝ) (hu : u ∈ Set.Icc (N:ℝ) (2*(N:ℝ))) :
      ‖∑ n ∈ Icc 0 ⌊u⌋₊, f n‖ ≤ K*(P.card:ℝ)/D := by
    have hu0 : 0 ≤ u := hn.le.trans hu.1
    have huX : ⌊u⌋₊ ≤ 8*X := by
      have hh : (N:ℝ) ≤ 4*(X:ℝ) := by exact_mod_cast hNX'
      exact_mod_cast (Nat.floor_le hu0).trans (hu.2.trans (by linarith : 2*(N:ℝ) ≤ 8*(X:ℝ)))
    rw [← insert_left_Ioc (Nat.zero_le ⌊u⌋₊),sum_insert (by simp),f.map_zero,zero_add]
    have hi : Ioc 0 ⌊u⌋₊ = Icc 1 ⌊u⌋₊ := by
      ext n
      simp only [mem_Ioc,mem_Icc]
      omega
    rw [hi]
    have hd (n : ℕ) (hn' : n ∈ Icc 1 ⌊u⌋₊) :
        f n = (↑((additiveOn P a n-primeMeanOn P a)/D):ℂ) := by
      obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn'
      simp [f,P,centeredCoefficient,show 0<n by omega,hn₂.trans huX]
    rw [sum_congr rfl hd,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
      ← sum_div,abs_div,abs_of_pos hD]
    exact div_le_div_of_nonneg_right (prefix_error P hP a hK ha _) hD.le
  have hamp (t : ℝ) (ht : |t| ≤ U) :
      ‖angularMellinPolynomial (Ioc N (2*N)) f t‖ ≤ e := by
    have hh := angularMellinPolynomial_le_of_prefix_interval f hn
      (by linarith : (N:ℝ) ≤ 2*N) (by linarith : 2*(N:ℝ) ≤ 4*N)
      hU.le (by positivity : 0 ≤ K*(P.card:ℝ)/D) ht hprefix
    have hcast : 2*(N:ℝ) = ((2*N:ℕ):ℝ) := by simp only [Nat.cast_mul,Nat.cast_ofNat]
    rw [hcast,Nat.floor_natCast,Nat.floor_natCast] at hh
    apply hh.trans
    calc
      _ ≤ (5+3*U)*(K*(C*(X:ℝ)/Real.log X)/D)/(c*(X:ℝ)) := by
        calc
          _ ≤ (5+3*U)*(K*(C*(X:ℝ)/Real.log X)/D)/N := by
            gcongr
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (mul_pos hc hx) hNX
      _ = (5+3*U)*K*C/(D*c*Real.log X) := by field_simp [hx.ne']
      _ ≤ _ := herr
  have hh := angularMellin_bounded_energy_le _ f hU.le he.le hamp
  apply hh.trans_eq
  dsimp [e]
  rw [Real.sq_sqrt (by positivity)]
  field_simp

def valueBound (K : ℝ) : ℝ :=
  5*K+K*(-Real.log (1/4)+1)+1

private theorem valueBound_pos {K : ℝ} (hK : 0 ≤ K) : 0 < valueBound K := by
  have hlog : Real.log (1/4:ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  have hm : 0 ≤ K*(-Real.log (1/4)+1) := mul_nonneg hK (by linarith)
  unfold valueBound
  linarith

private theorem valueBound_eventually {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ X : ℕ in atTop, ∀ a : ℕ → ℝ, (∀ p ∈ band X, |a p| ≤ K) →
      ∀ n : ℕ, 0 < n → n ≤ 8*X →
        |additiveOn (band X) a n| + |primeMeanOn (band X) a| ≤ valueBound K := by
  filter_upwards [bounded_large_values hK] with X hX a ha n hn hnX
  obtain ⟨hμ,hz⟩ := hX a ha
  unfold valueBound
  linarith [hz n hn hnX]

theorem uniform_affine {K c δ : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ X : ℕ in atTop,
      ∀ a : ℕ → ℝ, (∀ p ∈ band X, |a p| ≤ K) →
      ∀ N : ℕ, c*(X:ℝ) ≤ N → N ≤ 4*X → ∀ T : ℝ, 1 ≤ T →
      (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N))
        (centeredCoefficient X (valueBound K) a) t‖^2) ≤ δ+b*T/N := by
  let s := min 1 (δ/(384*Real.exp 1))
  have hs : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  let q := 8/s^2
  have hq : 0 < q := by positivity
  have hcost : 128*Real.exp 1*s^2 ≤ δ/3 := by
    have hs2 : s^2 ≤ s := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs1)]
    have hsmall := (le_div_iff₀ (show 0 < 384*Real.exp 1 by positivity)).mp
      (show s ≤ δ/(384*Real.exp 1) from min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left hs2 (show 0 ≤ 128*Real.exp 1 by positivity)]
  obtain ⟨C,hC,hhigh⟩ := phase_away_spectral
  have hlim := (canonical_affine_application_budget C 4 1 0).const_mul q
  simp only [mul_zero,one_mul,add_zero] at hlim
  obtain ⟨L,hL,hLpos,hLsmall,hhigh⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((canonical_affine_nonneg hC.le).and
    (((hlim.eventually (eventually_le_nhds (show 0 < δ/3 by positivity)))).and hhigh))).exists
  let A := 4/L+canonicalAffineBase C L
  let B := canonicalAffineSlope C L
  have hB : 0 ≤ B := hLpos.2
  have hAq : q*A ≤ δ/3 := by
    have hterm : 0 ≤ q*(B/L) := by positivity
    linarith only [hLsmall,hterm,show q*(A+B/L)=q*A+q*(B/L) by ring]
  obtain ⟨U,hU,hhigh⟩ := hhigh 4 (by norm_num)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hhigh
  let b := q*B+128*Real.exp 1*s^2
  have hb : 0 ≤ b := by positivity
  refine ⟨b+32*Real.exp 1*(1:ℝ)^2,by positivity,?_⟩
  have hxlim : Tendsto (fun X : ℕ => c*(X:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  filter_upwards [small_frequency_energy hK (valueBound_pos hK) hc hU
      (show 0 < δ/3 by positivity),valueBound_eventually hK,
      hxlim.eventually (eventually_ge_atTop (M:ℝ)),eventually_gt_atTop (0:ℕ)]
    with X hlo hbounded hXM hX
  intro a ha N hNX hNX'
  have hN : 0 < N := by
    have hh : (0:ℝ) < N := (mul_pos hc (by exact_mod_cast hX)).trans_le hNX
    exact_mod_cast hh
  have hNM : M ≤ N := by exact_mod_cast hXM.trans hNX
  have hNXr : (N:ℝ)/4 ≤ X := by
    have hh : (N:ℝ) ≤ 4*(X:ℝ) := by exact_mod_cast hNX'
    linarith
  let g := centeredCoefficient X (valueBound K) a
  apply angularMellin_extend_affine g (by norm_num : (0:ℝ)≤1)
    (centeredCoefficient_norm (valueBound_pos hK) (hbounded a ha)) hδ.le hb hN
  intro T hT hTN
  let S := Set.Ioc (-T) T \ Set.Ioc (-U) U
  have hSm : MeasurableSet S := measurableSet_Ioc.diff measurableSet_Ioc
  have hST : ∀ t ∈ S, U ≤ |t| := by
    intro t ht
    by_contra h
    have ht' := abs_lt.mp (lt_of_not_ge h)
    exact ht.2 ⟨ht'.1,ht'.2.le⟩
  have hTpos : 0 < T := by linarith
  have hphase (P : Finset ℕ) (hP : ∀ p ∈ P, (X:ℝ)^(1/4:ℝ)<(p:ℝ)) :=
    hM N hNM X hNXr (phase P a (s/valueBound K))
      (phase_multiplicative _ _ _) (phase_norm _ _ _)
      (fun p k hp hpx => phase_prime_pow_of_notMem hp
        (fun hpP => (not_lt_of_ge hpx) (hP p hpP)) a _ k)
      S hSm T hTpos hTN Set.sdiff_subset hST
  have hupper := high_transfer hN hNX' (valueBound_pos hK) hs hs1
    (hbounded a ha) hTpos Set.sdiff_subset
    (hphase (band X) (fun p hp => (mem_band.mp hp).2.2)) (hphase ∅ (by simp))
  have hlo' := hlo a ha N hNX hNX'
  have hsplit := angularMellin_frequency_split (Ioc N (2*N)) g hTpos.le hU.le
  have hexpand : q*(A+B*T/N)+128*Real.exp 1*s^2*(T/N+1) =
      q*A+128*Real.exp 1*s^2+b*T/N := by unfold b; ring
  change (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) g t‖^2) ≤
    q*(A+B*T/N)+128*Real.exp 1*s^2*(T/N+1) at hupper
  rw [hexpand] at hupper
  linear_combination hsplit+hlo'+hupper+hAq+hcost

open OAI.JointDickman.PublishedInputs

private theorem centered_window_eq {X H n : ℕ} {D : ℝ} {a : ℕ → ℝ}
    (hH : 0 < H) (hHX : H ≤ X) (hnX : n ≤ X) :
    complexShortAverage (centeredCoefficient X D a) H n =
      (↑((shortAverage H (additiveOn (band X) a) n - primeMeanOn (band X) a)/D) : ℂ) := by
  have hi : Ioc n (n+H) = Ico (n+1) (n+H+1) := by
    ext m
    simp only [mem_Ioc,mem_Ico]
    omega
  simp only [complexShortAverage,← Nat.cast_add,Nat.floor_natCast,Complex.ofReal_natCast]
  rw [hi,sum_Ico_eq_sum_range,show n+H+1-(n+1)=H by omega]
  have ht (h : ℕ) (hh : h ∈ range H) :
      centeredCoefficient X D a (n+1+h) =
        (↑((additiveOn (band X) a (n+(h+1))-primeMeanOn (band X) a)/D) : ℂ) := by
    have hh' := mem_range.mp hh
    rw [show n+1+h=n+(h+1) by omega]
    simp [centeredCoefficient,show 0<n+(h+1) by omega,
      show n+(h+1)≤8*X by omega]
  rw [sum_congr rfl ht,← Complex.ofReal_sum,← Complex.ofReal_natCast,← Complex.ofReal_div]
  congr 1
  simp only [← sum_div,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,shortAverage]
  field_simp [show (H:ℝ) ≠ 0 by exact_mod_cast hH.ne']

private theorem integerWindow_norm (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {H : ℕ} (hH : 0 < H) {z : ℝ} (hz : 0 ≤ z) :
    ‖complexShortAverage f H z‖ ≤ 1 := by
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  rw [complexShortAverage,Nat.floor_add_natCast hz,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hHr]
  apply (div_le_one hHr).mpr
  calc
    _ ≤ ∑ n ∈ Ioc ⌊z⌋₊ (⌊z⌋₊+H), ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ioc ⌊z⌋₊ (⌊z⌋₊+H), (1:ℝ) := sum_le_sum (fun n _ => hf n)
    _ = _ := by simp

private theorem dyadic_cover (f : ℝ → ℝ)
    (hi : ∀ a b : ℝ, IntervalIntegrable f volume a b)
    (hinit : ∀ M : ℝ, 0 ≤ M → (∫ z in (0:ℝ)..M, f z) ≤ M)
    {X e : ℝ} (he : 0 ≤ e) (r : ℕ)
    (hb : ∀ j : ℕ, j < r →
      (∫ z in ((1/2:ℝ)^(j+1)*X)..(2*((1/2:ℝ)^(j+1)*X)), f z) ≤
        e*((1/2:ℝ)^(j+1)*X)) (hX : 0 ≤ X) :
    (∫ z in (0:ℝ)..X, f z) ≤ ((1/2:ℝ)^r+e)*X := by
  let y (j : ℕ) := (1/2:ℝ)^j*X
  have htop : ∀ j : ℕ, j ≤ r → (∫ z in (y j)..X, f z) ≤ e*(X-y j) := by
    intro j
    induction j with
    | zero => simp [y]
    | succ j ih =>
      intro hj
      have hy : 2*y (j+1) = y j := by dsimp [y]; rw [pow_succ]; ring
      have hstep := hb j (by omega : j < r)
      change (∫ z in (y (j+1))..(2*y (j+1)), f z) ≤ e*y (j+1) at hstep
      rw [hy] at hstep
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi (y (j+1)) (y j)) (hi (y j) X)]
      nlinarith only [hstep,ih (by omega : j ≤ r),congrArg (fun x : ℝ => e*x) hy]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (y r)) (hi (y r) X)]
  have hy0 : 0 ≤ y r := by dsimp [y]; positivity
  have heq : ((1/2:ℝ)^r+e)*X = y r+e*X := by dsimp [y]; ring
  rw [heq]
  nlinarith only [hinit (y r) hy0,htop r le_rfl,mul_nonneg he hy0]

private theorem window_energy {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) (Hmin : ℕ) :
    ∃ H : ℕ, Hmin ≤ H ∧ 0 < H ∧ ∀ᶠ X : ℕ in atTop,
      ∀ a : ℕ → ℝ, (∀ p ∈ band X, |a p| ≤ K) →
        (1/(X:ℝ))*(∑ n ∈ Icc H X,
          ‖complexShortAverage (centeredCoefficient X (valueBound K) a) H n‖^2) < ε := by
  obtain ⟨r,hr⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)).eventually
      (eventually_lt_nhds (show 0 < ε/4 by positivity))).exists
  let c := (1/2:ℝ)^r/2
  have hc : 0 < c := by positivity
  obtain ⟨η,hη,hηhalf,m,hm,hparam⟩ :=
    exists_mellin_smoothing_parameters (show 0 < ε/8 by positivity)
  obtain ⟨C,hC,hwindow⟩ := shortAverage_of_dyadic_affine η hη hηhalf m hm
  let d := ε/(64*C)
  have hd : 0 < d := by positivity
  obtain ⟨b,hb,haffine⟩ := uniform_affine hK hc hd
  have hlim : Tendsto (fun H : ℝ =>
      C*(8*d+16*b/H+6/H)+2*(3/(m:ℝ)+13/H+16*η)^2)
      atTop (𝓝 (C*(8*d)+2*(3/(m:ℝ)+16*η)^2)) := by
    have h₁ := tendsto_inv_atTop_zero.const_mul (16*b : ℝ)
    have h₂ := tendsto_inv_atTop_zero.const_mul (6:ℝ)
    have h₃ := tendsto_inv_atTop_zero.const_mul (13:ℝ)
    convert (((h₁.const_add (8*d)).add h₂).const_mul C).add
      ((((h₃.const_add (3/(m:ℝ))).add_const (16*η)).pow 2).const_mul 2) using 1 <;>
      simp [div_eq_mul_inv]
  have hlimsmall : C*(8*d)+2*(3/(m:ℝ)+16*η)^2 < ε/4 := by
    have hdC : C*(8*d) = ε/8 := by unfold d; field_simp; norm_num
    linarith only [hdC,hparam]
  obtain ⟨H,hHmin,hH,hbudget⟩ := ((eventually_ge_atTop Hmin).and
    ((eventually_gt_atTop (0:ℕ)).and
      ((hlim.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_le_nhds hlimsmall)))).exists
  refine ⟨H,hHmin,hH,?_⟩
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hH1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hxlim : Tendsto (fun X : ℕ => c*(X:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have hinv : Tendsto (fun X : ℕ => 1/(X:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [haffine,valueBound_eventually hK,
    hxlim.eventually (eventually_ge_atTop (max 2 ((H:ℝ)^2))),
    hinv.eventually (eventually_lt_nhds (show 0 < ε/4 by positivity)),
    eventually_gt_atTop (0:ℕ)] with X haff hbounded hcX hinvX hX
  intro a ha
  have hXr : (0:ℝ) < X := by exact_mod_cast hX
  let g := centeredCoefficient X (valueBound K) a
  have hg := centeredCoefficient_norm (valueBound_pos hK) (hbounded a ha)
  let W (z : ℝ) := ‖complexShortAverage g H z‖^2
  have hW (z : ℝ) (hz : 0 ≤ z) : W z ≤ 1 := by
    exact (pow_le_pow_left₀ (norm_nonneg _) (integerWindow_norm g hg hH hz) 2).trans_eq (by norm_num)
  have hi := complexShortAverage_sq_integrable_any g hHr
  have hinit (M : ℝ) (hM : 0 ≤ M) : (∫ z in (0:ℝ)..M, W z) ≤ M := by
    have hh := intervalIntegral.integral_mono_on hM (hi 0 M)
      (intervalIntegrable_const (c := (1:ℝ))) (fun z hz => hW z hz.1)
    simpa using hh
  have hdyad (j : ℕ) (hj : j < r) :
      let Y := (1/2:ℝ)^(j+1)*(X:ℝ)
      (∫ z in Y..2*Y, W z) ≤ (ε/4)*Y := by
    dsimp only
    let Y := (1/2:ℝ)^(j+1)*(X:ℝ)
    change (∫ z in Y..2*Y, W z) ≤ (ε/4)*Y
    have hry : (1/2:ℝ)^r ≤ (1/2:ℝ)^(j+1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hYlo : 2*(c*(X:ℝ)) ≤ Y := by
      have hh := mul_le_mul_of_nonneg_right hry hXr.le
      unfold Y c
      linarith
    have hYhi : Y ≤ X := by
      exact mul_le_of_le_one_left hXr.le (pow_le_one₀ (by norm_num) (by norm_num))
    have hY2 : 2 ≤ Y := by linarith [le_max_left (2:ℝ) ((H:ℝ)^2)]
    have hYH : (H:ℝ)^2 ≤ Y := by
      linarith [le_max_right (2:ℝ) ((H:ℝ)^2),sq_nonneg (H:ℝ)]
    have hYpos : 0 < Y := by linarith
    have hflo : c*(X:ℝ) ≤ (⌊Y⌋₊:ℝ) := by
      have h := Nat.lt_floor_add_one Y
      linarith [le_max_left (2:ℝ) ((H:ℝ)^2)]
    have hfhi : (⌊Y⌋₊:ℝ) ≤ X := (Nat.floor_le hYpos.le).trans hYhi
    have hcX0 : 0 ≤ c*(X:ℝ) := by positivity
    have hspec (N : ℕ) (hN : N=⌊Y⌋₊ ∨ N=2*⌊Y⌋₊) (T : ℝ) (hT : 1 ≤ T) :
        (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N)) g t‖^2) ≤ d+b*T/N := by
      apply haff a ha N _ _ T hT
      · rcases hN with rfl | rfl
        · exact hflo
        · push_cast
          linarith
      · have hh : (N:ℝ) ≤ 4*(X:ℝ) := by
          rcases hN with rfl | rfl <;> push_cast <;> linarith
        exact_mod_cast hh
    have hh := (hwindow g hg Y H d b hY2 hH1 hYH hd.le hb hspec).trans hbudget
    apply (div_le_iff₀ hYpos).mp
    simpa only [div_eq_mul_inv,one_mul,mul_comm (Y⁻¹)] using hh
  have hcover := dyadic_cover W hi hinit (show 0 ≤ ε/4 by positivity) r hdyad hXr.le
  have hsum : (∑ n ∈ Icc H X, W n) ≤ ((1/2:ℝ)^r+ε/4)*(X:ℝ)+1 := by
    have hsub : Icc H X ⊆ insert X (Ico 0 X) := by
      intro n hn
      have hh := (mem_Icc.mp hn).2
      simp only [mem_insert,mem_Ico]
      omega
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
    rw [sum_insert (by simp)]
    change W X + (∑ n ∈ Ico 0 X, ‖complexShortAverage g H n‖^2) ≤ _
    rw [complexShortAverage_discrete_energy g hH 0 X (Nat.zero_le X)]
    norm_num only [Nat.cast_zero]
    linarith only [hcover,hW X (Nat.cast_nonneg X)]
  calc
    _ ≤ (1/(X:ℝ))*(((1/2:ℝ)^r+ε/4)*(X:ℝ)+1) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1/2:ℝ)^r+ε/4+1/(X:ℝ) := by field_simp
    _ < ε := by linarith only [hr,hinvX,hε]

theorem large_eventual {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) (Hmin : ℕ) :
    ∃ H : ℕ, Hmin ≤ H ∧ 0 < H ∧ ∀ᶠ X : ℕ in atTop,
      ∀ a : ℕ → ℝ, (∀ p ∈ band X, |a p| ≤ K) →
      (1/(X:ℝ))*(∑ n ∈ Icc H X,
        (shortAverage H (additiveOn (band X) a) n-primeMeanOn (band X) a)^2) < ε := by
  let D := valueBound K
  have hD : 0 < D := valueBound_pos hK
  obtain ⟨H,hHmin,hH,henergy⟩ := window_energy hK (show 0 < ε/D^2 by positivity) Hmin
  refine ⟨H,hHmin,hH,?_⟩
  filter_upwards [henergy,eventually_ge_atTop H] with X henergy hHX
  intro a ha
  have h := henergy a ha
  have heq (n : ℕ) (hn : n ∈ Icc H X) :
      ‖complexShortAverage (centeredCoefficient X D a) H n‖^2 =
        (shortAverage H (additiveOn (band X) a) n-primeMeanOn (band X) a)^2/D^2 := by
    rw [centered_window_eq hH hHX (mem_Icc.mp hn).2,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,div_pow]
  change (1/(X:ℝ))*(∑ n ∈ Icc H X,
    ‖complexShortAverage (centeredCoefficient X D a) H n‖^2) < ε/D^2 at h
  rw [sum_congr rfl heq,← sum_div,← mul_div_assoc] at h
  exact (div_lt_div_iff_of_pos_right (sq_pos_of_pos hD)).mp h

end LargePrimes

theorem weak_mangerel_short_interval {K V ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε)
    (Hmin : ℕ) :
    ∃ H : ℕ, Hmin ≤ H ∧ 0 < H ∧ ∀ᶠ X : ℕ in atTop,
      ∀ a : ℕ → ℝ, (∀ p ∈ Nat.primesLE X, |a p| ≤ K) →
      primeVariance X a ≤ V →
      (1/(X:ℝ))*(∑ n ∈ Icc H X,
        (shortAverage H (truncatedAdditive X a) n-primeMean X a)^2) < ε := by
  have hε' : 0 < ε/4 := by positivity
  obtain ⟨H₀,hH₀⟩ := exists_nat_gt (8*V/(ε/4))
  obtain ⟨H,hmin,hH,hlarge⟩ := LargePrimes.large_eventual hK hε' (max Hmin H₀)
  have hsize : 8*V ≤ (ε/4)*(H:ℝ) := by
    have hle : (H₀:ℝ) ≤ H := by exact_mod_cast (le_max_right Hmin H₀).trans hmin
    rw [mul_comm (ε/4) (H:ℝ)]
    exact ((div_lt_iff₀ hε').mp hH₀).le.trans (mul_le_mul_of_nonneg_right hle hε'.le)
  refine ⟨H,(le_max_left Hmin H₀).trans hmin,hH,?_⟩
  filter_upwards [SmallPrimes.small_eventual hK hε' hH hsize,hlarge] with X hsmall hlarge
  intro a ha hv
  let P := Nat.primesLE X
  let s (p : ℕ) := (p:ℝ) ≤ (X:ℝ)^(1/4:ℝ)
  have hband : LargePrimes.band X = P.filter (fun p => ¬s p) := by
    ext p
    simp only [LargePrimes.mem_band,P,s,mem_filter,Nat.mem_primesLE,not_le,and_assoc]
  have hmean : primeMeanOn (SmallPrimes.band X) a + primeMeanOn (LargePrimes.band X) a =
      primeMean X a := by
    rw [hband]
    exact sum_filter_add_sum_filter_not P s _
  have hadd (n : ℕ) :
      additiveOn (SmallPrimes.band X) a n + additiveOn (LargePrimes.band X) a n =
        truncatedAdditive X a n := by
    rw [hband]
    exact additiveOn_partition P s a n
  let u n := shortAverage H (additiveOn (SmallPrimes.band X) a) n -
    primeMeanOn (SmallPrimes.band X) a
  let v n := shortAverage H (additiveOn (LargePrimes.band X) a) n -
    primeMeanOn (LargePrimes.band X) a
  have hpoint (n : ℕ) :
      (shortAverage H (truncatedAdditive X a) n-primeMean X a)^2 ≤ 2*(u n)^2+2*(v n)^2 := by
    have havg := (shortAverage_add H (additiveOn (SmallPrimes.band X) a)
      (additiveOn (LargePrimes.band X) a) n).symm
    simp only [hadd] at havg
    have heq : shortAverage H (truncatedAdditive X a) n-primeMean X a = u n+v n := by
      dsimp only [u,v]
      linarith only [havg,hmean]
    rw [heq]
    nlinarith only [sq_nonneg (u n-v n)]
  have hu : (1/(X:ℝ))*(∑ n ∈ Icc H X, (u n)^2) < ε/4 := hsmall a ha hv
  have hv' : (1/(X:ℝ))*(∑ n ∈ Icc H X, (v n)^2) < ε/4 :=
    hlarge a (fun p hp => ha p (mem_filter.mp (hband ▸ hp)).1)
  calc
    _ ≤ (1/(X:ℝ))*(∑ n ∈ Icc H X, (2*(u n)^2+2*(v n)^2)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => hpoint n) (by positivity)
    _ < ε := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith only [hu,hv']

end

end P1122
