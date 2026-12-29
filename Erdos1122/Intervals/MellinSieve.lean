/-
Apache-2.0 (see ../../LICENSES/Apache-2.0.txt). Adapted for Lean 4.37.1 from
CGandGameEngineLearner/goldbach-proofs@99902c2bc14b6f097f42b8fc63f0ecc4a78bc697,
lean/Conjectures/Erdos/P1201.lean by kingsznhone, lines 17321–17701, 21220–21435, 23762–24134, 24196–24569, 25770–25821, 25870–25906.
Extracted sections, module boundaries and local API repairs for Erdős #1122.

Adapted under Apache-2.0 from OpenAI math revision
3344da59991ed94f9ba711217b29c1d760badfa6,
PrimeNumberTheoremAnd MertensClassical, and Chojecki 2026.
-/
module

public import Erdos1122.Intervals.Differencing
public import Erdos1122.Intervals.DirichletPolynomials

@[expose] public section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open scoped Topology

section
namespace OAI
namespace LargePrimeGaps
noncomputable def average (X : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ m ∈ Finset.Ioc X (2 * X), f m) / (X : ℝ)
open Filter
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
theorem average_const {X : ℕ} (hX : X≠0) (c : ℝ) : average X (fun _ => c)=c := by
  unfold average
  simp only [Finset.sum_const,Nat.card_Ioc,nsmul_eq_mul]
  rw [show 2*X-X=X by omega]
  simp [hX]
end LargePrimeGaps
end OAI
end
section
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
noncomputable def discrepancyTail (A : ℝ → ℂ) (u : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi u, A t * (t:ℂ)^(-(s+1))
theorem discrepancyTail_integrable {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t => A t * (t:ℂ)^(-(s+1))) (Ioi u) := by
  have hp : (-(s+1)).re < -1 := by simp only [neg_re,add_re,one_re]; linarith
  have hi := (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
  have hm := (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
  refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)
theorem discrepancyTail_norm_le {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (_hD : 0 ≤ D)
    (_hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    ‖discrepancyTail A u s‖ ≤ D * u^(-s.re)/s.re := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu).const_mul D
  calc
    _ ≤ ∫ t in Ioi u, D*t^(-s.re-1) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
      simp only [neg_re,add_re,one_re,neg_add_rev]
      have he : -1 + -s.re = -s.re-1 := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (hbound t ht) (Real.rpow_nonneg (hu.trans ht).le _)
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu]
      ring_nf
open Finset
noncomputable def seriesDiscrepancy (f : ℕ → ℂ) (c : ℂ) (t : ℝ) : ℂ :=
  (∑ n ∈ Icc 1 ⌊t⌋₊, f n) - c*t
theorem measurable_seriesDiscrepancy (f : ℕ → ℂ) (c : ℂ) :
    Measurable (seriesDiscrepancy f c) := by
  exact ((measurable_of_countable (fun N : ℕ => ∑ n ∈ Icc 1 N, f n)).comp
    Nat.measurable_floor).sub (measurable_const.mul Complex.continuous_ofReal.measurable)
noncomputable def regularSeries (f : ℕ → ℂ) (c : ℂ) (s : ℂ) : ℂ :=
  c+s*discrepancyTail (seriesDiscrepancy f c) 1 s
theorem regularSeries_eq_LSeries_sub {f : ℕ → ℂ} {c : ℂ} {D : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ 1) (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 1 < s.re) :
    regularSeries f c s = LSeries f s - c/(s-1) := by
  have hO : (fun n => ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)) := by
    refine isBigO_iff.mpr ⟨1, .of_forall (fun n => ?_)⟩
    simp only [Real.rpow_one, one_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
    calc
      _ ≤ ∑ _k ∈ Icc 1 n, (1:ℝ) := sum_le_sum (fun n _ => hf n)
      _ ≤ |(n:ℝ)| := by simp
  rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
  have hiA := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb
    (zero_lt_one.trans hs)
  have hi := integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one
  have he (t : ℝ) (ht : 1 < t) :
      (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t:ℂ)^(-(s+1)) =
      seriesDiscrepancy f c t * (t:ℂ)^(-(s+1)) + c*(t:ℂ)^(-s) := by
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    have ht1 : (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s) := by
      nth_rw 1 [←Complex.cpow_one (t:ℂ)]
      rw [←Complex.cpow_add _ _ ht0]
      congr 1
      ring
    dsimp [seriesDiscrepancy]
    rw [sub_mul, mul_assoc c, ht1]
    ring
  have hs0 : s-1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hv : ∫ t in Ioi (1:ℝ), (t:ℂ)^(-s) = 1/(s-1) := by
    rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one]
    simp only [ofReal_one, one_cpow]
    have he : -s+1 = -(s-1) := by ring
    rw [he, neg_div_neg_eq]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t (ht : t ∈ Set.Ioi (1 : ℝ)) => he t ht),
    integral_add hiA (hi.const_mul c), integral_const_mul, hv]
  dsimp [regularSeries,discrepancyTail]
  field_simp [hs0]
  ring
theorem sum_Icc_zero_eq {f : ℕ → ℂ} (hf : f 0 = 0) (N : ℕ) :
    ∑ k ∈ Icc 0 N, f k = ∑ k ∈ Icc 1 N, f k := by
  rw [←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)]
  simp [hf]
theorem weighted_sum_abel {f : ℕ → ℂ} (hf : f 0 = 0) {N : ℕ} (hN : 1 ≤ N)
    {s : ℂ} (hs : 0 < s.re) :
    ∑ n ∈ Icc 1 N, f n * (n:ℂ)^(-s) =
      (∑ n ∈ Icc 1 N, f n)*(N:ℂ)^(-s) +
        s*∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1)) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hd (t:ℝ) (ht : t ∈ Set.Icc 1 (N:ℝ)) :
      HasDerivAt (fun t : ℝ => (t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t := by
    rw [show -(s+1) = -s-1 by ring]
    exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
  have hcont : ContinuousOn (fun t : ℝ => (-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)) := by
    intro t ht
    exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
      (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
  have hi : IntegrableOn (deriv (fun t:ℝ => (t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
  have ha := sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht => (hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
  have he : (insert 1 (Finset.Ioc 1 N) : Finset ℕ) = Finset.Icc 1 N := by
    ext k
    simp only [Finset.mem_insert,Finset.mem_Ioc,Finset.mem_Icc]
    omega
  have hint : (∫ t in Set.Ioc (1:ℝ) (N:ℝ),
      deriv (fun t:ℝ => (t:ℂ)^(-s)) t * ∑ k ∈ Icc 0 ⌊t⌋₊, f k) =
      (-s)*∫ t in (1:ℝ)..N, (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)) := by
    rw [intervalIntegral.integral_of_le hNR, ←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,sum_Icc_zero_eq hf]
    ring
  simp only [Nat.cast_one, Complex.ofReal_natCast, Complex.ofReal_one] at ha
  rw [hint] at ha
  simp only [one_cpow,one_mul,sum_Icc_zero_eq hf,Finset.Icc_self,sum_singleton] at ha
  conv_lhs => rw [←he,sum_insert (by simp)]
  simp only [Nat.cast_one,one_cpow,mul_one]
  simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
  rw [ha]
  ring
theorem cpow_sub_eq_mul_intervalIntegral {N : ℝ} (hN : 1 ≤ N) (s : ℂ) :
    (N:ℂ)^(1-s)-1 = (1-s)*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
  by_cases hs : s = 1
  · subst s
    simp
  · have hn : (0:ℝ) ∉ Set.uIcc 1 N := by rw [Set.uIcc_of_le hN]; simp
    rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
    simp only [Complex.ofReal_one,one_cpow]
    have he : -s+1 = 1-s := by ring
    rw [he]
    field_simp
theorem regularSeries_cutoff {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hf : f 0 = 0)
    (hD : 0 ≤ D) (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D)
    {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    regularSeries f c s = (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) -
      seriesDiscrepancy f c N * (N:ℂ)^(-s) +
      s*discrepancyTail (seriesDiscrepancy f c) N s -
      c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (N:ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
  have hi := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs
  have htail := intervalIntegral.integral_Ioi_sub_Ioi hi hNR
  have hp : ∀ t ∈ Set.Icc (1:ℝ) (N:ℝ),
      (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s) := by
    intro t ht
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
    nth_rw 1 [←Complex.cpow_one (t:ℂ)]
    rw [←Complex.cpow_add _ _ ht0]
    congr 1
    ring
  have hip : IntervalIntegrable (fun t:ℝ => (t:ℂ)^(-s)) volume 1 N :=
    intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le hNR]; simp))
  have hiA : IntervalIntegrable (fun t:ℝ => seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) volume 1 N :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
  have hint : (∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1))) =
      (∫ t in (1:ℝ)..N, seriesDiscrepancy f c t*(t:ℂ)^(-(s+1))) +
        c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s) := by
    rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_add hiA (hip.const_mul c)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hNR] at ht
    dsimp [seriesDiscrepancy]
    rw [sub_mul,mul_assoc c,hp t ht]
    ring
  have hab := weighted_sum_abel hf hN hs
  rw [hint, ←htail] at hab
  have hpow : (N:ℂ)*(N:ℂ)^(-s) = (N:ℂ)^(1-s) := by
    nth_rw 1 [←Complex.cpow_one (N:ℂ)]
    rw [←Complex.cpow_add _ _ hn0]
    congr 1
  have hc := cpow_sub_eq_mul_intervalIntegral hNR s
  simp only [Complex.ofReal_natCast] at hc
  dsimp [regularSeries,discrepancyTail]
  rw [hab]
  simp only [seriesDiscrepancy,Nat.floor_natCast,Complex.ofReal_natCast]
  rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
  ring
theorem sum_cpow_norm_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    {s : ℂ} (hs : 1-ε ≤ s.re) {N : ℕ} (_hN : 1 ≤ N) :
    ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ ≤
      (∑' n : ℕ, (n:ℝ)^(-1-ε)) * (N:ℝ)^(2*ε) := by
  have hsumm : Summable (fun n : ℕ => (n:ℝ)^(-1-ε)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖f n*(n:ℂ)^(-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε) := by
      apply sum_le_sum
      intro n hn
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      have hnN : (n:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hn).2
      have hn0 := zero_lt_one.trans_le hn1
      rw [norm_mul]
      have hn0C : (n:ℂ) = ((n:ℝ):ℂ) := by simp
      rw [hn0C,Complex.norm_cpow_eq_rpow_re_of_pos hn0,Complex.neg_re]
      calc
        _ ≤ (n:ℝ)^(-s.re) := by
          simpa using mul_le_mul_of_nonneg_right (hf n) (Real.rpow_nonneg hn0.le (-s.re))
        _ ≤ (n:ℝ)^(-1+ε) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _ = (n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε) := by rw [←Real.rpow_add hn0]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0.le hnN (by positivity))
          (Real.rpow_nonneg hn0.le _)
    _ = (∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε) := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hsumm.sum_le_tsum _ (fun n _ => Real.rpow_nonneg n.cast_nonneg _))
      (Real.rpow_nonneg N.cast_nonneg _)
theorem norm_intervalIntegral_cpow_le {ε N : ℝ} (hε : 0 < ε) (hN : 1 ≤ N)
    {s : ℂ} (hs : 1-ε ≤ s.re) :
    ‖∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ N^ε/ε := by
  have hn : (0:ℝ) ∉ Set.uIcc 1 N := by rw [Set.uIcc_of_le hN]; simp
  calc
    _ ≤ ∫ t in (1:ℝ)..N, t^(-1+ε) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hN
        (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht.1),Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le ht.1.le (by linarith)
    _ = (N^ε-1)/ε := by
      rw [integral_rpow (.inl (by linarith : -1 < -1+ε))]
      have he : -1+ε+1 = ε := by ring
      simp [he]
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hε.le
theorem regularSeries_norm_cutoff {f : ℕ → ℂ} {c : ℂ} {D ε : ℝ}
    (hf0 : f 0 = 0) (hf : ∀ n, ‖f n‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hD : 0 ≤ D)
    (hb : ∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D)
    (hε : 0 < ε) (hε1 : ε ≤ 1/2) {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 1-ε ≤ s.re) (hNs : D*(1+‖s‖) ≤ N) :
    ‖regularSeries f c s‖ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNP := zero_lt_one.trans_le hNR
  have hs0 : 0 < s.re := by linarith
  have hhalf : 1/2 ≤ s.re := by linarith
  have htail := discrepancyTail_norm_le hNP hD (measurable_seriesDiscrepancy f c)
    (fun t ht => hb t (hNR.trans ht.le)) hs0
  have hboundary : ‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ ≤ D*(N:ℝ)^(-s.re) := by
    rw [norm_mul, ←Complex.ofReal_natCast N, Complex.norm_cpow_eq_rpow_re_of_pos hNP,Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (hb _ hNR) (Real.rpow_nonneg hNP.le _)
  have hsmall : ‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
      ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖ ≤ 2*(N:ℝ)^ε := by
    have ht : D*(N:ℝ)^(-s.re)/s.re ≤ 2*D*(N:ℝ)^(-s.re) := by
      apply (div_le_iff₀ hs0).mpr
      have hn := Real.rpow_nonneg hNP.le (-s.re)
      nlinarith [mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
    have he : (N:ℝ)*(N:ℝ)^(-s.re) ≤ (N:ℝ)^ε := by
      nth_rw 1 [←Real.rpow_one (N:ℝ)]
      rw [←Real.rpow_add hNP]
      apply Real.rpow_le_rpow_of_exponent_le hNR
      linarith
    calc
      _ ≤ D*(N:ℝ)^(-s.re) + ‖s‖*(2*D*(N:ℝ)^(-s.re)) := by
        nth_rw 2 [norm_mul]
        exact add_le_add hboundary (mul_le_mul_of_nonneg_left (htail.trans ht) (norm_nonneg s))
      _ ≤ 2*(N:ℝ)*(N:ℝ)^(-s.re) := by
        have hcoeff : D+2*‖s‖*D ≤ 2*(N:ℝ) := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hcoeff) (Real.rpow_nonneg hNP.le (-s.re))]
      _ ≤ _ := by nlinarith [he]
  have hi : ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ (N:ℝ)^ε/ε := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by
      simpa using norm_intervalIntegral_cpow_le hε hNR hs)
  have hp : (N:ℝ)^ε ≤ (N:ℝ)^(2*ε) := Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
  rw [regularSeries_cutoff hf0 hD (fun t ht => hb t ht.le) hN hs0]
  calc
    _ ≤ ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ +
        (‖seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
        ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖) +
        ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := by
      calc
        _ ≤ ‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) - seriesDiscrepancy f c N * (N:ℂ)^(-s) +
             s*discrepancyTail (seriesDiscrepancy f c) N s‖ +
             ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := norm_sub_le _ _
        _ ≤ (‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) - seriesDiscrepancy f c N * (N:ℂ)^(-s)‖ +
             ‖s*discrepancyTail (seriesDiscrepancy f c) N s‖) +
             ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ _ := by
          have htri := norm_sub_le (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) (seriesDiscrepancy f c N * (N:ℂ)^(-s))
          linarith
    _ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^ε+(N:ℝ)^ε/ε := add_le_add (add_le_add (sum_cpow_norm_le hf hε hs hN) hsmall) hi
    _ ≤ ((∑' n : ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε := by
        linarith [div_le_div_of_nonneg_right hp hε.le]
    _ = _ := by ring
theorem regularSeries_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℕ → ℂ) (c : ℂ) (D : ℝ),
      f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
      (∀ t, 1 ≤ t → ‖seriesDiscrepancy f c t‖ ≤ D) →
      ∀ s : ℂ, 1-ε ≤ s.re →
      ‖regularSeries f c s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε) := by
  let K₀ := (∑' n : ℕ, (n:ℝ)^(-1-ε))+2+1/ε
  have hK₀ : 0 < K₀ := by
    have ht : 0 ≤ ∑' n : ℕ, (n:ℝ)^(-1-ε) := tsum_nonneg (fun n => Real.rpow_nonneg n.cast_nonneg _)
    dsimp [K₀]
    positivity
  refine ⟨K₀*2^(2*ε), by positivity, ?_⟩
  intro f c D hf0 hf hc hD hb s hs
  let B := (D+1)*(‖s‖+2)
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [norm_nonneg s]
  let N := ⌈B⌉₊
  have hBN : B ≤ (N:ℝ) := Nat.le_ceil B
  have hN : 1 ≤ N := by exact_mod_cast (hB.trans hBN)
  have hN2 : (N:ℝ) ≤ 2*B := by
    have := Nat.ceil_lt_add_one (zero_lt_one.trans_le hB).le
    change (N:ℝ) < B+1 at this
    linarith
  have hcut := regularSeries_norm_cutoff hf0 hf hc hD hb hε hε1 hN hs
    (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at hBN; nlinarith [norm_nonneg s]))
  calc
    _ ≤ K₀*(N:ℝ)^(2*ε) := hcut
    _ ≤ K₀*(2*B)^(2*ε) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow N.cast_nonneg hN2 (by positivity)) hK₀.le
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ B)]; ring
def positiveCoefficients (f : ℕ → ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else f n
theorem positiveCoefficients_zero (f : ℕ → ℂ) : positiveCoefficients f 0 = 0 := by simp [positiveCoefficients]
theorem positiveCoefficients_norm_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (n : ℕ) :
    ‖positiveCoefficients f n‖ ≤ 1 := by
  by_cases hn : n=0 <;> simp [positiveCoefficients,hn,hf]
theorem sum_positiveCoefficients (f : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, positiveCoefficients f n = ∑ n ∈ Icc 1 N, f n := by
  apply sum_congr rfl
  intro n hn
  simp [positiveCoefficients,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
theorem LSeries_positiveCoefficients (f : ℕ → ℂ) (s : ℂ) :
    LSeries (positiveCoefficients f) s = LSeries f s := by
  apply LSeries_congr
  intro n hn
  simp [positiveCoefficients,hn]
theorem discrepancy_constant_bound {t : ℝ} (ht : 1 ≤ t) :
    ‖seriesDiscrepancy (positiveCoefficients (fun _ => 1)) 1 t‖ ≤ 1 := by
  simp only [seriesDiscrepancy,sum_positiveCoefficients,Finset.sum_const,nsmul_eq_mul,
    mul_one,Nat.card_Icc,Nat.add_sub_cancel,one_mul]
  rw [←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have ht0 := (show (0:ℝ) ≤ t by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht0))]
  have := Nat.lt_floor_add_one t
  linarith
end LargePrimeGaps
end OAI
end

section
namespace OAI
namespace JointDickman
open MeasureTheory TwoPointCorrelations
noncomputable def mellinSieveWeight (N x : ℝ) : ℝ :=
  (N/x)*Real.exp (-2*|Real.log x-Real.log N|)
noncomputable def mellinSieveAtom (N t x : ℝ) : ℂ :=
  (mellinSieveWeight N x : ℂ)*
    Complex.exp (((-t*(Real.log x-Real.log N) : ℝ) : ℂ)*Complex.I)
theorem mellinSieveWeight_nonneg {N x : ℝ} (hN : 0 ≤ N) (hx : 0 ≤ x) :
    0 ≤ mellinSieveWeight N x := by
  unfold mellinSieveWeight
  positivity
theorem mellinSieveWeight_left {N x : ℝ} (hN : 0 < N) (hx : 0 < x) (hxN : x ≤ N) :
    mellinSieveWeight N x = x/N := by
  have hl := Real.log_le_log hx hxN
  have he : Real.exp (2*(Real.log x-Real.log N)) = (x/N)^2 := by
    rw [← Real.log_div hx.ne' hN.ne', two_mul, Real.exp_add, Real.exp_log (div_pos hx hN), sq]
  unfold mellinSieveWeight
  rw [abs_of_nonpos (sub_nonpos.mpr hl), show -2* -(Real.log x-Real.log N) =
    2*(Real.log x-Real.log N) by ring, he]
  field_simp
theorem mellinSieveWeight_right {N x : ℝ} (hN : 0 < N) (hxN : N ≤ x) :
    mellinSieveWeight N x = (N/x)^3 := by
  have hx : 0 < x := hN.trans_le hxN
  have hl := Real.log_le_log hN hxN
  have he : Real.exp (-2*(Real.log x-Real.log N)) = (N/x)^2 := by
    rw [show -2*(Real.log x-Real.log N) = 2*(Real.log N-Real.log x) by ring,
      ← Real.log_div hN.ne' hx.ne', two_mul, Real.exp_add, Real.exp_log (div_pos hN hx), sq]
  unfold mellinSieveWeight
  rw [abs_of_nonneg (sub_nonneg.mpr hl), he]
  ring
theorem mellinSieveWeight_interval {N x : ℝ} (hN : 0 < N) (hx : N ≤ x) (hx2 : x ≤ 2*N) :
    (1/8 : ℝ) ≤ mellinSieveWeight N x := by
  rw [mellinSieveWeight_right hN hx]
  have hxp : 0 < x := hN.trans_le hx
  have hr : (1/2 : ℝ) ≤ N/x := (le_div_iff₀ hxp).mpr (by linarith)
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hr 3
  norm_num at hh ⊢
  exact hh
theorem mellinSieveAtom_log (N t x : ℝ) :
    mellinSieveAtom N t x = x⁻¹ •
      ((N : ℂ)*mrtMeanSquareKernel (1/2) (-t) (Real.log x-Real.log N)) := by
  change _ = ((x⁻¹ : ℝ) : ℂ)*_
  unfold mellinSieveAtom mellinSieveWeight mrtMeanSquareKernel
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv]
  norm_num
  ring_nf
theorem integral_mellinSieveAtom (N t : ℝ) :
    (∫ x in Set.Ioi (0 : ℝ), mellinSieveAtom N t x) =
      ((4*N/(4+t^2) : ℝ) : ℂ) := by
  simp_rw [mellinSieveAtom_log]
  rw [integral_comp_log_Ioi_zero (fun v =>
    (N : ℂ)*mrtMeanSquareKernel (1/2) (-t) (v-Real.log N)), integral_const_mul]
  have he := integral_add_right_eq_self (μ := volume)
    (fun v : ℝ => mrtMeanSquareKernel (1/2) (-t) v) (-Real.log N)
  change (∫ v : ℝ, mrtMeanSquareKernel (1/2) (-t) (v-Real.log N)) = _ at he
  rw [he, integral_mrtMeanSquareKernel (by norm_num : (0:ℝ) < 1/2)]
  push_cast
  field_simp
  ring
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Complex
noncomputable def mellinSieveFunction (N t x : ℝ) : ℂ :=
  (mellinSieveWeight N x : ℂ)*Complex.exp (((-Real.log x*t : ℝ) : ℂ)*I)
theorem mellin_power_phase {x : ℝ} (hx : 0 < x) (r t : ℝ) :
    (x : ℂ)^((r : ℂ)-(t : ℂ)*I) =
      ((x^r : ℝ) : ℂ)*Complex.exp (((-Real.log x*t : ℝ) : ℂ)*I) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
    ← Complex.ofReal_log hx.le]
  rw [show (Real.log x : ℂ)*((r : ℂ)-(t : ℂ)*I) =
    ((Real.log x*r : ℝ) : ℂ)+(((-Real.log x*t : ℝ) : ℂ)*I) by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, Real.rpow_def_of_pos hx]
theorem mellinSieveFunction_left {N x : ℝ} (hN : 0 < N) (hx : 0 < x)
    (hxN : x ≤ N) (t : ℝ) :
    mellinSieveFunction N t x = (1/(N : ℂ))*(x : ℂ)^((1 : ℂ)-(t : ℂ)*I) := by
  rw [mellinSieveFunction, mellinSieveWeight_left hN hx hxN,
    (show (x : ℂ)^((1 : ℂ)-(t : ℂ)*I) = _ from
      by simpa only [Complex.ofReal_one] using mellin_power_phase hx 1 t), Real.rpow_one]
  push_cast
  ring
theorem mellinSieveFunction_right {N x : ℝ} (hN : 0 < N) (hxN : N ≤ x) (t : ℝ) :
    mellinSieveFunction N t x = (N : ℂ)^3*(x : ℂ)^((-3 : ℂ)-(t : ℂ)*I) := by
  have hx := hN.trans_le hxN
  rw [mellinSieveFunction, mellinSieveWeight_right hN hxN,
    show ((-3 : ℂ)-(t : ℂ)*I) = (((-3 : ℝ) : ℂ)-(t : ℂ)*I) by norm_num,
    mellin_power_phase hx, Real.rpow_neg hx.le]
  simp only [Real.rpow_ofNat, Complex.ofReal_inv, Complex.ofReal_pow]
  push_cast
  ring
theorem norm_mellin_exponent (r t : ℝ) :
    ‖(r : ℂ)-(t : ℂ)*I‖ ≤ |r|+|t| := by
  simpa only [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] using
    norm_sub_le (r : ℂ) ((t : ℂ)*I)
theorem mellinSieveFunction_left_sub {N a b : ℝ} (hN : 0 < N)
    (ha : 0 < a) (hab : a ≤ b) (hbN : b ≤ N) (t : ℝ) :
    ‖mellinSieveFunction N t b-mellinSieveFunction N t a‖ ≤
      ((3+|t|)/N)*(b-a) := by
  let s : ℂ := 1-(t : ℂ)*I
  have hs : s.re = 1 := by simp [s]
  have hs0 : s ≠ 0 := by intro he; rw [he] at hs; simp at hs
  have hder (x : ℝ) (hx : x ∈ Set.Icc a b) :
      HasDerivAt (fun x : ℝ => (1/(N : ℂ))*(x : ℂ)^s)
        ((1/(N : ℂ))*(s*(x : ℂ)^(s-1))) x := by
    exact (hasDerivAt_ofReal_cpow_const (ha.trans_le hx.1).ne' hs0).const_mul _
  have hbound (x : ℝ) (hx : x ∈ Set.Icc a b) :
      ‖(1/(N : ℂ))*(s*(x : ℂ)^(s-1))‖ ≤ (3+|t|)/N := by
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos (ha.trans_le hx.1)]
    simp only [Complex.sub_re, hs, one_re, sub_self, Real.rpow_zero, mul_one,
      norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
    have hh := norm_mellin_exponent 1 t
    norm_num at hh
    dsimp [s]
    apply (show (1/N)*‖(1 : ℂ)-(t : ℂ)*I‖ = ‖(1 : ℂ)-(t : ℂ)*I‖/N by ring).trans_le
    exact div_le_div_of_nonneg_right (hh.trans (by linarith)) hN.le
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hder x hx).hasDerivWithinAt) hbound (convex_Icc a b)
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hh
  rw [mellinSieveFunction_left hN (ha.trans_le hab) hbN,
    mellinSieveFunction_left hN ha (hab.trans hbN)]
  exact hh
theorem mellinSieveFunction_right_sub {N a b : ℝ} (hN : 0 < N)
    (hNa : N ≤ a) (hab : a ≤ b) (t : ℝ) :
    ‖mellinSieveFunction N t b-mellinSieveFunction N t a‖ ≤
      ((3+|t|)/N)*(b-a) := by
  let s : ℂ := -3-(t : ℂ)*I
  have hs : s.re = -3 := by simp [s]
  have hs0 : s ≠ 0 := by intro he; rw [he] at hs; norm_num at hs
  have hder (x : ℝ) (hx : x ∈ Set.Icc a b) :
      HasDerivAt (fun x : ℝ => (N : ℂ)^3*(x : ℂ)^s)
        ((N : ℂ)^3*(s*(x : ℂ)^(s-1))) x := by
    exact (hasDerivAt_ofReal_cpow_const (hN.trans_le (hNa.trans hx.1)).ne' hs0).const_mul _
  have hbound (x : ℝ) (hx : x ∈ Set.Icc a b) :
      ‖(N : ℂ)^3*(s*(x : ℂ)^(s-1))‖ ≤ (3+|t|)/N := by
    have hxN : N ≤ x := hNa.trans hx.1
    have hx0 : 0 < x := hN.trans_le hxN
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx0]
    simp only [Complex.sub_re, hs, one_re, show (-3:ℝ)-1 = -4 by norm_num,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
    rw [Real.rpow_neg hx0.le, show (4:ℝ) = (4:ℕ) by norm_num, Real.rpow_natCast]
    have hh : ‖s‖ ≤ 3+|t| := by simpa [s] using norm_mellin_exponent (-3) t
    have hp : N^4 ≤ x^4 := pow_le_pow_left₀ hN.le hxN 4
    have hfrac : N^3*(x^4)⁻¹ ≤ 1/N := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hx0 4) hN]
      nlinarith
    calc
      _ = (N^3*(x^4)⁻¹)*‖s‖ := by ring
      _ ≤ (1/N)*(3+|t|) := mul_le_mul hfrac hh (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hder x hx).hasDerivWithinAt) hbound (convex_Icc a b)
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hh
  rw [mellinSieveFunction_right hN (hNa.trans hab), mellinSieveFunction_right hN hNa]
  exact hh
theorem norm_mellinSieveFunction (N t x : ℝ) :
    ‖mellinSieveFunction N t x‖ = |mellinSieveWeight N x| := by
  rw [mellinSieveFunction, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
theorem mellinSieveFunction_zero (N t : ℝ) : mellinSieveFunction N t 0 = 0 := by
  simp [mellinSieveFunction, mellinSieveWeight]
theorem norm_mellinSieveFunction_le {N x : ℝ} (hN : 0 < N) (hx : 0 ≤ x) (t : ℝ) :
    ‖mellinSieveFunction N t x‖ ≤ x/N := by
  rw [norm_mellinSieveFunction, abs_of_nonneg (mellinSieveWeight_nonneg hN.le hx)]
  rcases eq_or_lt_of_le hx with rfl | hx
  · simp [mellinSieveWeight]
  by_cases hxN : x ≤ N
  · exact (mellinSieveWeight_left hN hx hxN).le
  · have hNx : N ≤ x := le_of_not_ge hxN
    rw [mellinSieveWeight_right hN hNx]
    have hr : N/x ≤ 1 := (div_le_one hx).mpr hNx
    exact (pow_le_one₀ (by positivity) hr).trans ((one_le_div hN).mpr hNx)
theorem mellinSieveFunction_sub {N a b : ℝ} (hN : 0 < N)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    ‖mellinSieveFunction N t b-mellinSieveFunction N t a‖ ≤
      ((3+|t|)/N)*|b-a| := by
  suffices hh : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ‖mellinSieveFunction N t b-mellinSieveFunction N t a‖ ≤
        ((3+|t|)/N)*(b-a) by
    rcases le_total a b with hab | hba
    · simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hh a b ha hab
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba)]
      exact hh b a hb hba
  intro a b ha hab
  rcases eq_or_lt_of_le ha with rfl | ha
  · rw [mellinSieveFunction_zero, sub_zero, sub_zero]
    apply (norm_mellinSieveFunction_le hN hab t).trans
    have hc : 1/N ≤ (3+|t|)/N :=
      div_le_div_of_nonneg_right (by linarith [abs_nonneg t]) hN.le
    simpa only [one_mul, div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right hc hab
  · by_cases hbN : b ≤ N
    · exact mellinSieveFunction_left_sub hN ha hab hbN t
    · by_cases hNa : N ≤ a
      · exact mellinSieveFunction_right_sub hN hNa hab t
      · have haN : a ≤ N := le_of_not_ge hNa
        have hNb : N ≤ b := le_of_not_ge hbN
        calc
          _ ≤ ‖mellinSieveFunction N t b-mellinSieveFunction N t N‖ +
              ‖mellinSieveFunction N t N-mellinSieveFunction N t a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ((3+|t|)/N)*(b-N)+((3+|t|)/N)*(N-a) := add_le_add
            (mellinSieveFunction_right_sub hN le_rfl hNb t)
            (mellinSieveFunction_left_sub hN ha haN le_rfl t)
          _ = _ := by ring
theorem mellinSieveFunction_continuousOn {N : ℝ} (hN : 0 < N) (t : ℝ) :
    ContinuousOn (mellinSieveFunction N t) (Set.Ici 0) := by
  exact (LipschitzOnWith.of_dist_le' (fun a ha b hb => by
    simpa only [dist_eq_norm, Real.norm_eq_abs] using mellinSieveFunction_sub hN hb ha t)).continuousOn
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Finset Complex Problem337
noncomputable def characterFourierCoefficient {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (k : ZMod q) : ℂ :=
  (q:ℂ)⁻¹ * ZMod.dft (fun n => χ n) k
theorem characterFourierCoefficient_norm_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (k : ZMod q) :
    ‖characterFourierCoefficient χ k‖ ≤ 1 := by
  have hsum : ‖ZMod.dft (fun n => χ n) k‖ ≤ (q:ℝ) := by
    rw [ZMod.dft_apply]
    calc
      _ ≤ ∑ n : ZMod q, ‖ZMod.stdAddChar (-(n*k)) • χ n‖ := norm_sum_le _ _
      _ ≤ ∑ _n : ZMod q, (1:ℝ) := by
        apply sum_le_sum
        intro n _
        simpa [smul_eq_mul,norm_mul,ZMod.stdAddChar_apply] using χ.norm_le_one n
      _ = q := by simp
  rw [characterFourierCoefficient,norm_mul,norm_inv,Complex.norm_natCast]
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hq.le)).trans_eq
    (inv_mul_cancel₀ hq.ne')
theorem character_fourier_expansion {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (n : ZMod q) :
    χ n = ∑ k : ZMod q, characterFourierCoefficient χ k * ZMod.stdAddChar (k*n) := by
  have h := congrFun ((ZMod.dft (N := q) (E := ℂ)).symm_apply_apply (fun n => χ n)) n
  rw [ZMod.invDFT_apply] at h
  rw [←h,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [characterFourierCoefficient,smul_eq_mul]
  ring
theorem stdAddChar_mul_int_as_phase {q : ℕ} [NeZero q] (k : ZMod q) (n : ℤ) :
    ZMod.stdAddChar (k*(n:ZMod q)) =
      differencingPhase ((k.val:ℝ)/q*(n:ℝ)) := by
  conv_lhs => rw [←ZMod.natCast_zmod_val k]
  have he : (k.val:ZMod q)*(n:ZMod q) = ((k.val:ℤ)*n:ℤ) := by push_cast; rfl
  rw [he,ZMod.stdAddChar_coe]
  unfold differencingPhase
  congr 1
  push_cast
  ring
theorem differencingPhase_add (x y : ℝ) :
    differencingPhase (x+y) = differencingPhase x*differencingPhase y :=
  additivePhase_add x y
theorem character_log_sum_fourier {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (S : Finset ℤ) (Z : ℝ) :
    (∑ n ∈ S, χ (n:ZMod q)*differencingPhase (Z*Real.log (n:ℝ))) =
      ∑ k : ZMod q, characterFourierCoefficient χ k *
        ∑ n ∈ S, differencingPhase ((k.val:ℝ)/q*(n:ℝ)+Z*Real.log (n:ℝ)) := by
  conv_lhs => arg 2; ext n; rw [character_fourier_expansion χ (n:ZMod q),sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  rw [stdAddChar_mul_int_as_phase,differencingPhase_add,mul_assoc]
theorem character_log_sum_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (S : Finset ℤ) (Z K : ℝ) (_hK : 0 ≤ K)
    (hbound : ∀ a : ℝ, ‖∑ n ∈ S,
      differencingPhase (a*(n:ℝ)+Z*Real.log (n:ℝ))‖ ≤ K) :
    ‖∑ n ∈ S, χ (n:ZMod q)*differencingPhase (Z*Real.log (n:ℝ))‖ ≤ (q:ℝ)*K := by
  rw [character_log_sum_fourier]
  calc
    _ ≤ ∑ k : ZMod q, ‖characterFourierCoefficient χ k *
        ∑ n ∈ S, differencingPhase ((k.val:ℝ)/q*(n:ℝ)+Z*Real.log (n:ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ _k : ZMod q, K := by
      apply sum_le_sum
      intro k _
      rw [norm_mul]
      exact (mul_le_mul (characterFourierCoefficient_norm_le χ k)
        (hbound _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    _ = (q:ℝ)*K := by simp
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Complex Filter Problem337
open scoped Topology
theorem imaginary_power_as_log_phase (t : ℝ) {n : ℤ} (hn : 0 < n) :
    (n:ℂ)^(-((t:ℂ)*I)) =
      differencingPhase ((-t/(2*Real.pi))*Real.log (n:ℝ)) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  rw [Complex.cpow_def_of_ne_zero hnC]
  rw [show (n:ℂ) = ((n:ℝ):ℂ) by simp,←Complex.ofReal_log hn0.le]
  unfold differencingPhase
  congr 1
  push_cast
  field_simp
theorem character_log_phase_uniform (B : ℝ) (hB : 1/2 ≤ B) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
      ∀ᶠ U : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (t : ℝ) (L R : ℤ),
        U^(1/2:ℝ) ≤ |t/(2*Real.pi)| → |t/(2*Real.pi)| ≤ U^B →
        U ≤ (L:ℝ) → (R:ℝ) ≤ 2*U →
        ‖∑ n ∈ Finset.Icc L R, χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))‖ ≤
          (q:ℝ)*A*U^(1-δ) := by
  obtain ⟨A,δ,hA,hδ,hbound⟩ := logarithmic_phase_uniform B hB
  refine ⟨A,δ,hA,hδ,?_⟩
  filter_upwards [hbound,eventually_gt_atTop (0:ℝ)] with U hbound hU
  intro q _ χ t L R hlo hhi hL hR
  have he : (∑ n ∈ Finset.Icc L R, χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))) =
      ∑ n ∈ Finset.Icc L R, χ (n:ZMod q)*
        differencingPhase ((-t/(2*Real.pi))*Real.log (n:ℝ)) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hLn : (L:ℝ) ≤ (n:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn0 : (0:ℝ) < n := hU.trans_le (hL.trans hLn)
    rw [imaginary_power_as_log_phase t (by exact_mod_cast hn0)]
  rw [he]
  have hh := character_log_sum_bound χ (Finset.Icc L R) (-t/(2*Real.pi))
    (A*U^(1-δ)) (by positivity) (fun a => hbound a (-t/(2*Real.pi)) L R
      (by simpa only [neg_div,abs_neg] using hlo)
      (by simpa only [neg_div,abs_neg] using hhi) hL hR)
  simpa only [mul_assoc] using hh
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter Complex Problem337
open scoped Topology
theorem mellinSieveFunction_dilate {N d x : ℝ} (hN : 0 < N) (hd : 0 < d)
    (hx : 0 < x) (t : ℝ) :
    mellinSieveFunction N t (d*x) =
      Complex.exp (((-Real.log d*t : ℝ) : ℂ)*I)*mellinSieveFunction (N/d) t x := by
  have hw : mellinSieveWeight N (d*x) = mellinSieveWeight (N/d) x := by
    unfold mellinSieveWeight
    rw [Real.log_mul hd.ne' hx.ne', Real.log_div hN.ne' hd.ne']
    rw [show Real.log d+Real.log x-Real.log N =
      Real.log x-(Real.log N-Real.log d) by ring]
    congr 1
    field_simp
  unfold mellinSieveFunction
  rw [hw, Real.log_mul hd.ne' hx.ne', mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring
theorem linear_log_phase_sum_bound (t : ℝ) (L R : ℤ) (hL : 0 < L) (hLR : L ≤ R)
    {D : ℝ} (hD : 0 ≤ D)
    (hpartial : ∀ V, L ≤ V → V ≤ R →
      ‖∑ n ∈ Icc L V, (n:ℂ)^(-((t:ℂ)*I))‖ ≤ D) :
    ‖∑ n ∈ Icc L R, (n:ℂ)*(n:ℂ)^(-((t:ℂ)*I))‖ ≤ 2*D*((R:ℝ)+1) := by
  have hh := increasing_weighted_sum_Icc_bound
    (fun n => (n:ℂ)^(-((t:ℂ)*I))) (fun n => (n:ℝ)) L R hLR hD
    (fun n hn => by exact_mod_cast (hL.le.trans hn))
    (fun i _ j _ hij => by change (i:ℝ) ≤ (j:ℝ); exact_mod_cast hij) hpartial
  simpa only [Complex.real_smul, Complex.ofReal_intCast, Int.cast_add, Int.cast_one] using hh
theorem mellinSieveFunction_left_sum {N : ℝ} (hN : 0 < N) (t : ℝ)
    (L R : ℤ) (hL : 0 < L) (hLR : L ≤ R) (hRN : (R:ℝ) ≤ N)
    {D : ℝ} (hD : 0 ≤ D)
    (hpartial : ∀ V, L ≤ V → V ≤ R →
      ‖∑ n ∈ Icc L V, (n:ℂ)^(-((t:ℂ)*I))‖ ≤ D) :
    ‖∑ n ∈ Icc L R, mellinSieveFunction N t n‖ ≤ 2*D*((R:ℝ)+1)/N := by
  have he : (∑ n ∈ Icc L R, mellinSieveFunction N t n) =
      (1/(N:ℂ))*(∑ n ∈ Icc L R, (n:ℂ)*(n:ℂ)^(-((t:ℂ)*I))) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hL.trans_le (mem_Icc.mp hn).1
    rw [mellinSieveFunction_left hN hn0 (le_trans (by exact_mod_cast (mem_Icc.mp hn).2) hRN),
      show (1:ℂ)-(t:ℂ)*I = 1+(-((t:ℂ)*I)) by ring,
      cpow_add _ _ (by exact_mod_cast hn0.ne'), cpow_one]
    push_cast
    ring
  rw [he, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  have hh := linear_log_phase_sum_bound t L R hL hLR hD hpartial
  have := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1/N by positivity)
  simpa only [one_div_mul_eq_div] using this
theorem mellinSieveFunction_right_sum {N : ℝ} (hN : 0 < N) (t : ℝ)
    (L R : ℤ) (hL : 0 < L) (hNL : N ≤ (L:ℝ))
    {D : ℝ} (hD : 0 ≤ D)
    (hpartial : ∀ V, L ≤ V → V ≤ R →
      ‖∑ n ∈ Icc L V, (n:ℂ)^(-((t:ℂ)*I))‖ ≤ D) :
    ‖∑ n ∈ Icc L R, mellinSieveFunction N t n‖ ≤ N^3*D*(L:ℝ)^(-3:ℝ) := by
  have he : (∑ n ∈ Icc L R, mellinSieveFunction N t n) =
      (N:ℂ)^3*(∑ n ∈ Icc L R, (((n:ℝ)^(-3:ℝ):ℝ):ℂ)*(n:ℂ)^(-((t:ℂ)*I))) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hL.trans_le (mem_Icc.mp hn).1
    have hNn : N ≤ (n:ℝ) := hNL.trans (by exact_mod_cast (mem_Icc.mp hn).1)
    rw [mellinSieveFunction_right hN hNn,
      show (-3:ℂ)-(t:ℂ)*I = ((-3:ℝ):ℂ)+(-((t:ℂ)*I)) by push_cast; ring,
      cpow_add _ _ (by exact_mod_cast hn0.ne')]
    rw [show (n:ℂ) = ((n:ℝ):ℂ) by simp, ← ofReal_cpow hn0.le]
  rw [he, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  have hh := rpow_weighted_sum_Icc_bound
    (fun n => (n:ℂ)^(-((t:ℂ)*I))) L R (σ := 3) hL hD (by norm_num) hpartial
  have := mul_le_mul_of_nonneg_left hh (show 0 ≤ N^3 by positivity)
  simpa only [mul_assoc] using this
theorem angular_log_phase_uniform (B : ℝ) (hB : 1/2 ≤ B) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
      ∀ᶠ U : ℝ in atTop, ∀ (t : ℝ) (L R : ℤ),
        U^(1/2:ℝ) ≤ |t/(2*Real.pi)| → |t/(2*Real.pi)| ≤ U^B →
        U ≤ (L:ℝ) → (R:ℝ) ≤ 2*U →
        ‖∑ n ∈ Icc L R, (n:ℂ)^(-((t:ℂ)*I))‖ ≤ A*U^(1-δ) := by
  obtain ⟨A,δ,hA,hδ,hbound⟩ := logarithmic_phase_uniform B hB
  refine ⟨A,δ,hA,hδ,?_⟩
  filter_upwards [hbound, eventually_gt_atTop (0:ℝ)] with U hbound hU
  intro t L R hlo hhi hL hR
  have he : (∑ n ∈ Icc L R, (n:ℂ)^(-((t:ℂ)*I))) =
      ∑ n ∈ Icc L R, differencingPhase (0*n+(-t/(2*Real.pi))*Real.log (n:ℝ)) := by
    apply sum_congr rfl
    intro n hn
    have hn0 : (0:ℝ) < n := hU.trans_le (hL.trans (by exact_mod_cast (mem_Icc.mp hn).1))
    simpa only [zero_mul, zero_add] using imaginary_power_as_log_phase t (by exact_mod_cast hn0)
  rw [he]
  exact hbound 0 (-t/(2*Real.pi)) L R
    (by simpa only [neg_div, abs_neg] using hlo)
    (by simpa only [neg_div, abs_neg] using hhi) hL hR
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem mellin_sum_Icc_split (f : ℤ → ℂ) {L K R : ℤ} (hLK : L ≤ K) (hKR : K < R) :
    (∑ n ∈ Icc L R, f n) = (∑ n ∈ Icc L K, f n)+(∑ n ∈ Icc (K+1) R, f n) := by
  have he : Icc L R = Icc L K ∪ Icc (K+1) R := by
    ext n
    simp only [mem_Icc, mem_union]
    omega
  rw [he, sum_union]
  apply disjoint_left.mpr
  intro n hn hn'
  simp only [mem_Icc] at hn hn'
  omega
theorem mellin_profile_crossing_bound {N : ℝ} (hN : 1 ≤ N) (t : ℝ) (L R : ℤ)
    (hL : 0 < L) (hLN : (L:ℝ) ≤ N) (hNR : N < (R:ℝ))
    {D : ℝ} (hD : 0 ≤ D)
    (hpartial : ∀ A B : ℤ, L ≤ A → B ≤ R →
      ‖∑ n ∈ Icc A B, (n:ℂ)^(-((t:ℂ)*Complex.I))‖ ≤ D) :
    ‖∑ n ∈ Icc L R, mellinSieveFunction N t n‖ ≤ 6*D := by
  let K : ℤ := ⌊N⌋
  have hLK : L ≤ K := Int.le_floor.mpr hLN
  have hKN : (K:ℝ) ≤ N := Int.floor_le N
  have hNK : N < (K:ℝ)+1 := Int.lt_floor_add_one N
  have hKR : K < R := by exact_mod_cast hKN.trans_lt hNR
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hl := mellinSieveFunction_left_sum hN0 t L K hL hLK hKN hD
    (fun V _ hVK => hpartial L V le_rfl (hVK.trans hKR.le))
  have hr := mellinSieveFunction_right_sum hN0 t (K+1) R (by omega)
    (by exact_mod_cast hNK.le) hD (fun V _ hVR => hpartial (K+1) V (by omega) hVR)
  have hlb : 2*D*((K:ℝ)+1)/N ≤ 4*D := by
    apply (div_le_iff₀ hN0).mpr
    nlinarith
  have hrb : N^3*D*((K+1:ℤ):ℝ)^(-3:ℝ) ≤ D := by
    have hK0 : (0:ℝ) < (K+1:ℤ) := by exact_mod_cast (show 0 < K+1 by omega)
    have hK : N ≤ ((K+1:ℤ):ℝ) := by exact_mod_cast hNK.le
    rw [Real.rpow_neg hK0.le, Real.rpow_ofNat]
    have hc : N^3*((((K+1:ℤ):ℝ)^3)⁻¹) ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (pow_pos hK0 3)]
      exact pow_le_pow_left₀ hN0.le hK 3
    nlinarith
  rw [mellin_sum_Icc_split _ hLK hKR]
  exact (norm_add_le _ _).trans (by linarith [hl,hr])
theorem mellin_profile_block_bound {N U A δ : ℝ} (hN : 1 ≤ N) (hU : 1 ≤ U)
    (hA : 0 ≤ A) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (t : ℝ) (L R : ℤ)
    (hUL : U ≤ (L:ℝ)) (hRU : (R:ℝ) ≤ 2*U)
    (hpartial : ∀ l r : ℤ, L ≤ l → r ≤ R →
      ‖∑ n ∈ Icc l r, (n:ℂ)^(-((t:ℂ)*Complex.I))‖ ≤ A*U^(1-δ)) :
    ‖∑ n ∈ Icc L R, mellinSieveFunction N t n‖ ≤ 6*A*N^(1-δ) := by
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hU0 : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have hL : 0 < L := by exact_mod_cast (hU0.trans_le hUL)
  have hD : 0 ≤ A*U^(1-δ) := by positivity
  by_cases hLR : L ≤ R
  swap
  · simp only [Icc_eq_empty_of_lt (lt_of_not_ge hLR), sum_empty, norm_zero]
    positivity
  by_cases hRN : (R:ℝ) ≤ N
  · have hUN : U ≤ N := hUL.trans ((by exact_mod_cast hLR : (L:ℝ) ≤ R).trans hRN)
    have hh := mellinSieveFunction_left_sum hN0 t L R hL hLR hRN hD
      (fun V _ hVR => hpartial L V le_rfl hVR)
    have hp : U^(1-δ) ≤ N^(1-δ) := Real.rpow_le_rpow hU0.le hUN (by linarith)
    apply hh.trans
    apply (div_le_iff₀ hN0).mpr
    have hR : (R:ℝ)+1 ≤ 3*U := by linarith
    calc
      2*(A*U^(1-δ))*((R:ℝ)+1) ≤ 6*A*U^(1-δ)*U := by nlinarith [mul_nonneg hA (Real.rpow_nonneg hU0.le (1-δ))]
      _ ≤ 6*A*N^(1-δ)*N := mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hUN hU0.le (by positivity)
  by_cases hNL : N ≤ (L:ℝ)
  · have hh := mellinSieveFunction_right_sum hN0 t L R hL hNL hD
      (fun V _ hVR => hpartial L V le_rfl hVR)
    have hL0 : (0:ℝ) < L := by exact_mod_cast hL
    have hc : N^3*(L:ℝ)^(-3:ℝ) ≤ 1 := by
      rw [Real.rpow_neg hL0.le, Real.rpow_ofNat, ← div_eq_mul_inv,
        div_le_one (pow_pos hL0 3)]
      exact pow_le_pow_left₀ hN0.le hNL 3
    have hcore : N^3*(U^(1-δ)*(L:ℝ)^(-3:ℝ)) ≤ N^(1-δ) := by
      by_cases hUN : U ≤ N
      · have hp := Real.rpow_le_rpow hU0.le hUN (show 0 ≤ 1-δ by linarith)
        calc
          _ = (N^3*(L:ℝ)^(-3:ℝ))*U^(1-δ) := by ring
          _ ≤ 1*N^(1-δ) := mul_le_mul hc hp (Real.rpow_nonneg hU0.le _) (by norm_num)
          _ = _ := one_mul _
      · have hNU : N ≤ U := le_of_not_ge hUN
        calc
          _ ≤ N^3*(U^(1-δ)*U^(-3:ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg hN0.le 3)
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hU0.le _)
            exact Real.rpow_le_rpow_of_nonpos hU0 hUL (by norm_num)
          _ = N^3*U^(-2-δ) := by rw [← Real.rpow_add hU0]; congr 2; ring
          _ ≤ N^3*N^(-2-δ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hN0 hNU (by linarith)) (by positivity)
          _ = N^(1-δ) := by rw [← Real.rpow_natCast N 3, ← Real.rpow_add hN0]; congr 1; norm_num; ring
    have hb : N^3*(A*U^(1-δ))*(L:ℝ)^(-3:ℝ) ≤ A*N^(1-δ) := by
      calc
        _ = A*(N^3*(U^(1-δ)*(L:ℝ)^(-3:ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hcore hA
    exact hh.trans (hb.trans (by nlinarith [mul_nonneg hA (Real.rpow_nonneg hN0.le (1-δ))]))
  · have hLN : (L:ℝ) ≤ N := le_of_not_ge hNL
    have hUN := hUL.trans hLN
    have hh := mellin_profile_crossing_bound hN t L R hL hLN (lt_of_not_ge hRN) hD hpartial
    exact hh.trans (by
      have hp := Real.rpow_le_rpow hU0.le hUN (show 0 ≤ 1-δ by linarith)
      calc
        6*(A*U^(1-δ)) = (6*A)*U^(1-δ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity))
theorem mellin_profile_block_uniform (B : ℝ) (hB : 1/2 ≤ B) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ᶠ U : ℝ in atTop, ∀ (N t : ℝ) (L R : ℤ), 1 ≤ N →
        U^(1/2:ℝ) ≤ |t/(2*Real.pi)| → |t/(2*Real.pi)| ≤ U^B →
        U ≤ (L:ℝ) → (R:ℝ) ≤ 2*U →
        ‖∑ n ∈ Icc L R, mellinSieveFunction N t n‖ ≤ A*N^(1-δ) := by
  obtain ⟨A,δ,hA,hδ,hbound⟩ := angular_log_phase_uniform B hB
  let ε : ℝ := min δ 1
  have hε : 0 < ε := lt_min hδ zero_lt_one
  have hεδ : ε ≤ δ := min_le_left _ _
  have hε1 : ε ≤ 1 := min_le_right _ _
  refine ⟨6*A,ε,by positivity,hε,hε1,?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1:ℝ)] with U hbound hU
  intro N t L R hN hlo hhi hL hR
  have hh := mellin_profile_block_bound hN hU hA.le hε hε1 t L R hL hR (by
    intro l r hLl hrR
    apply (hbound t l r hlo hhi (hL.trans (by exact_mod_cast hLl))
      ((by exact_mod_cast hrR : (r:ℝ) ≤ R).trans hR)).trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hU (by linarith)) hA.le)
  simpa only [mul_assoc] using hh
theorem mellin_dilated_profile_block_uniform (B : ℝ) (hB : 1/2 ≤ B) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ᶠ U : ℝ in atTop, ∀ (N d t : ℝ) (L R : ℤ), 0 < d → d ≤ N →
        U^(1/2:ℝ) ≤ |t/(2*Real.pi)| → |t/(2*Real.pi)| ≤ U^B →
        U ≤ (L:ℝ) → (R:ℝ) ≤ 2*U →
        ‖∑ n ∈ Icc L R, mellinSieveFunction N t (d*n)‖ ≤ A*(N/d)^(1-δ) := by
  obtain ⟨A,δ,hA,hδ,hδ1,hbound⟩ := mellin_profile_block_uniform B hB
  refine ⟨A,δ,hA,hδ,hδ1,?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1:ℝ)] with U hbound hU
  intro N d t L R hd hdN hlo hhi hL hR
  have hN : 0 < N := hd.trans_le hdN
  have he : (∑ n ∈ Icc L R, mellinSieveFunction N t (d*n)) =
      Complex.exp (((-Real.log d*t:ℝ):ℂ)*Complex.I)*
        ∑ n ∈ Icc L R, mellinSieveFunction (N/d) t n := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    exact mellinSieveFunction_dilate hN hd
      (lt_of_lt_of_le zero_lt_one (hU.trans (hL.trans (by exact_mod_cast (mem_Icc.mp hn).1)))) t
  rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact hbound (N/d) t L R ((one_le_div hd).mpr hdN) hlo hhi hL hR
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
open scoped ComplexConjugate
theorem norm_finite_complex_pairing_sq {ι : Type*} (S : Finset ι) (a b : ι → ℂ) :
    ‖∑ n ∈ S, a n*b n‖^2 ≤
      (∑ n ∈ S, ‖a n‖^2)*(∑ n ∈ S, ‖b n‖^2) := by
  have h := norm_sum_le S (fun n => a n*b n)
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq S (fun n => ‖a n‖) (fun n => ‖b n‖))
theorem mellin_samples_of_dual (P : Finset ℕ) (S : Finset ℝ)
    (a : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hdual : ∀ b : ℝ → ℂ,
      (∑ n ∈ P, ‖∑ t ∈ S, b t *
        Complex.exp (((-Real.log (n : ℝ)*t : ℝ) : ℂ)*Complex.I)‖^2) ≤
          C*∑ t ∈ S, ‖b t‖^2) :
    (∑ t ∈ S, ‖mrtExponentialPolynomial P a (fun n => -Real.log (n : ℝ)) t‖^2) ≤
      C*∑ n ∈ P, ‖a n‖^2 := by
  let q := mrtExponentialPolynomial P a (fun n => -Real.log (n : ℝ))
  let d : ℕ → ℂ := fun n => ∑ t ∈ S, conj (q t)*
    Complex.exp (((-Real.log (n : ℝ)*t : ℝ) : ℂ)*Complex.I)
  let E : ℝ := ∑ t ∈ S, ‖q t‖^2
  let F : ℝ := ∑ n ∈ P, ‖a n‖^2
  have hE : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have hF : 0 ≤ F := sum_nonneg fun _ _ => sq_nonneg _
  have hpair : (∑ n ∈ P, a n*d n) = (E : ℂ) := by
    dsimp only [d, E]
    simp only [mul_sum, Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj']
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    dsimp only [q, mrtExponentialPolynomial]
    rw [sum_mul]
    apply sum_congr rfl
    intro n _
    ring
  have hD : (∑ n ∈ P, ‖d n‖^2) ≤ C*E := by
    simpa only [d, E, Complex.norm_conj] using hdual (fun t => conj (q t))
  have hsq := norm_finite_complex_pairing_sq P a d
  rw [hpair, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hsq
  change E^2 ≤ F*∑ n ∈ P, ‖d n‖^2 at hsq
  have hh := hsq.trans (mul_le_mul_of_nonneg_left hD hF)
  change E ≤ C*F
  by_cases hz : E = 0
  · rw [hz]
    positivity
  · have hp : 0 < E := lt_of_le_of_ne hE (Ne.symm hz)
    nlinarith
noncomputable def mellinSampleKernel (P : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ P, (w n : ℂ)*Complex.exp (((-Real.log (n : ℝ)*t : ℝ) : ℂ)*Complex.I)
theorem mellinSampleKernel_neg (P : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) :
    mellinSampleKernel P w (-t) = conj (mellinSampleKernel P w t) := by
  unfold mellinSampleKernel
  simp only [map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  apply sum_congr rfl
  intro n _
  congr 2
  simp only [Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_neg]
  ring
theorem mellin_weighted_dual_identity (P : Finset ℕ) (S : Finset ℝ)
    (w : ℕ → ℝ) (b : ℝ → ℂ) :
    (∑ n ∈ P, w n*‖∑ t ∈ S, b t *
      Complex.exp (((-Real.log (n : ℝ)*t : ℝ) : ℂ)*Complex.I)‖^2) =
      ∑ t ∈ S, ∑ u ∈ S,
        ((b t*conj (b u))*mellinSampleKernel P w (t-u)).re := by
  have he : ((∑ n ∈ P, w n*‖∑ t ∈ S, b t *
      Complex.exp (((-Real.log (n : ℝ)*t : ℝ) : ℂ)*Complex.I)‖^2 : ℝ) : ℂ) =
      ∑ t ∈ S, ∑ u ∈ S,
        (b t*conj (b u))*mellinSampleKernel P w (t-u) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
      ← Complex.mul_conj', map_sum, map_mul, sum_mul, mul_sum]
    rw [sum_comm]
    conv_lhs => arg 2; ext t; rw [sum_comm]
    rw [sum_comm (s := S) (t := S)]
    apply sum_congr rfl
    intro t _
    apply sum_congr rfl
    intro u _
    unfold mellinSampleKernel
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    have hh := mrt_phase_pair (-Real.log (n : ℝ)*t) (-Real.log (n : ℝ)*u)
    rw [show -Real.log (n : ℝ)*t - -Real.log (n : ℝ)*u =
      -Real.log (n : ℝ)*(t-u) by ring] at hh
    rw [← hh]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, mul_assoc, mul_comm, mul_left_comm]
  simpa only [Complex.ofReal_re, Complex.re_sum] using congrArg Complex.re he
theorem mellin_weighted_dual_rows (P : Finset ℕ) (S : Finset ℝ)
    (w : ℕ → ℝ) {C : ℝ}
    (hrow : ∀ t ∈ S, ∑ u ∈ S, ‖mellinSampleKernel P w (t-u)‖ ≤ C)
    (b : ℝ → ℂ) :
    (∑ n ∈ P, w n*‖∑ t ∈ S, b t *
      Complex.exp (((-Real.log (n : ℝ)*t : ℝ) : ℂ)*Complex.I)‖^2) ≤
        C*∑ t ∈ S, ‖b t‖^2 := by
  rw [mellin_weighted_dual_identity]
  apply le_trans (b := ∑ t ∈ S, ∑ u ∈ S,
    ‖b t‖*‖b u‖*‖mellinSampleKernel P w (t-u)‖)
  · apply sum_le_sum
    intro t _
    apply sum_le_sum
    intro u _
    simpa only [norm_mul, Complex.norm_conj] using Complex.re_le_norm
      ((b t*conj (b u))*mellinSampleKernel P w (t-u))
  · apply mrt_symmetric_row_bound S _ (fun t => ‖b t‖) C
      (fun _ _ _ _ => norm_nonneg _) _ hrow
    intro t _ u _
    have hh := mellinSampleKernel_neg P w (t-u)
    rw [neg_sub] at hh
    rw [hh, Complex.norm_conj]
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
theorem separated_cauchy_kernel_sum (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|) (t : ℝ) :
    (∑ u ∈ S, 1/(1+(u-t)^2)) ≤ 8 := by
  let F : ℝ → ℝ := fun x => 1/(1+(x-t)^2)
  let F' : ℝ → ℝ := fun x => -2*(x-t)/(1+(x-t)^2)^2
  have hD (x : ℝ) : 0 < 1+(x-t)^2 := by positivity
  have hF : Continuous F := continuous_const.div
    (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
    (fun x => (hD x).ne')
  have hder (x : ℝ) : HasDerivAt F (F' x) x := by
    have hh := ((hasDerivAt_id x).sub_const t).pow 2
    have hi := (hh.const_add 1).inv (hD x).ne'
    convert hi using 1
    · funext y
      simp [F, one_div]
    · dsimp [F']
      ring
  have hb (x : ℝ) : |F' x| ≤ F x := by
    dsimp [F', F]
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_pow, abs_of_pos (hD x)]
    apply (div_le_div_iff₀ (sq_pos_of_pos (hD x)) (hD x)).mpr
    have ha := sq_nonneg (|x-t|-1)
    rw [sub_sq, sq_abs] at ha
    nlinarith [hD x]
  have hval (u : ℝ) : F u ≤ ∫ x in u..(u+1), 2*F x := by
    have hh := mrt_value_le_unit_integral F F' F hF hder hF
      (fun x => by dsimp [F]; positivity) hb u
    convert hh using 1
    congr 1
    funext x
    ring
  let M : ℝ := (∑ u ∈ S, |u|)+1
  have hM : 0 < M := by dsimp [M]; positivity
  have hrange : ∀ u ∈ S, -M ≤ u ∧ u+1 ≤ M := by
    intro u hu
    have hh : |u| ≤ ∑ v ∈ S, |v| := single_le_sum (fun v _ => abs_nonneg v) hu
    have hh' := abs_le.mp hh
    dsimp [M]
    constructor <;> linarith
  have hs := mrt_sum_unit_integrals_le S (fun x => 2*F x) (hF.const_mul 2)
    (fun x => by dsimp [F]; positivity) hsep (-M) M (by linarith) hrange
  have hint : (∫ x in -M..M, F x) ≤ Real.pi := by
    change (∫ x in -M..M, (fun y : ℝ => 1/(1+y^2)) (x-t)) ≤ _
    rw [intervalIntegral.integral_comp_sub_right (fun y : ℝ => 1/(1+y^2)) t, integral_one_div_one_add_sq]
    linarith [Real.arctan_lt_pi_div_two (M-t), Real.neg_pi_div_two_lt_arctan (-M-t)]
  calc
    _ = ∑ u ∈ S, F u := rfl
    _ ≤ ∑ u ∈ S, ∫ x in u..(u+1), 2*F x := sum_le_sum fun u _ => hval u
    _ ≤ ∫ x in -M..M, 2*F x := hs
    _ = 2*(∫ x in -M..M, F x) := intervalIntegral.integral_const_mul _ _
    _ ≤ 2*Real.pi := mul_le_mul_of_nonneg_left hint (by norm_num)
    _ ≤ 8 := by linarith [Real.pi_lt_four]
theorem separated_mellin_profile_rows (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|) {N : ℝ} (hN : 0 ≤ N) (t : ℝ) :
    (∑ u ∈ S, 4*N/(4+(t-u)^2)) ≤ 32*N := by
  calc
    _ ≤ ∑ u ∈ S, 4*N*(1/(1+(u-t)^2)) := by
      apply sum_le_sum
      intro u _
      rw [mul_one_div, show (t-u)^2 = (u-t)^2 by ring]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
    _ = 4*N*(∑ u ∈ S, 1/(1+(u-t)^2)) := (mul_sum _ _ _).symm
    _ ≤ 4*N*8 := mul_le_mul_of_nonneg_left (separated_cauchy_kernel_sum S hsep t)
      (by positivity)
    _ = _ := by ring
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
open scoped ComplexConjugate
noncomputable def mellinSieveMainKernel (N t : ℝ) : ℂ :=
  Complex.exp (((-Real.log N*t : ℝ) : ℂ)*Complex.I) * ((4*N/(4+t^2) : ℝ) : ℂ)
noncomputable def mellinSieveMain (N : ℝ) (S : Finset ℝ) (b : ℝ → ℂ) : ℝ :=
  N * ∫ v : ℝ, Real.exp (-|v|/(1/2)) *
    ‖mrtExponentialPolynomial S (fun t => b t *
      Complex.exp (((-Real.log N*t : ℝ) : ℂ)*Complex.I)) (fun t => -t) v‖^2
theorem mellinSieveMain_nonneg {N : ℝ} (hN : 0 ≤ N) (S : Finset ℝ) (b : ℝ → ℂ) :
    0 ≤ mellinSieveMain N S b := by
  unfold mellinSieveMain
  apply mul_nonneg hN
  exact integral_nonneg (fun _ => by positivity)
theorem norm_mellinSieveMainKernel {N : ℝ} (hN : 0 ≤ N) (t : ℝ) :
    ‖mellinSieveMainKernel N t‖ = 4*N/(4+t^2) := by
  unfold mellinSieveMainKernel
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
theorem mellinSieveMain_eq (N : ℝ) (S : Finset ℝ) (b : ℝ → ℂ) :
    mellinSieveMain N S b = ∑ t ∈ S, ∑ u ∈ S,
      ((b t*conj (b u))*mellinSieveMainKernel N (t-u)).re := by
  unfold mellinSieveMain
  rw [mrt_weighted_mean_square S _ _ (by norm_num : (0:ℝ) < 1/2), mul_sum]
  apply sum_congr rfl
  intro t _
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  have hp := mrt_phase_pair (-Real.log N*t) (-Real.log N*u)
  rw [show -Real.log N*t - -Real.log N*u = -Real.log N*(t-u) by ring] at hp
  have he : (b t*Complex.exp (((-Real.log N*t : ℝ) : ℂ)*Complex.I))*
      conj (b u*Complex.exp (((-Real.log N*u : ℝ) : ℂ)*Complex.I)) =
      (b t*conj (b u))*Complex.exp (((-Real.log N*(t-u) : ℝ) : ℂ)*Complex.I) := by
    rw [map_mul, ← hp]
    ring
  rw [he]
  unfold mellinSieveMainKernel
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hden : 0 < 4+(t-u)^2 := by positivity
  field_simp
  ring
theorem mellinSieveMain_bound {N : ℝ} (hN : 0 ≤ N) (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|) (b : ℝ → ℂ) :
    mellinSieveMain N S b ≤ 32*N*∑ t ∈ S, ‖b t‖^2 := by
  rw [mellinSieveMain_eq]
  calc
    _ ≤ ∑ t ∈ S, ∑ u ∈ S, ‖b t‖*‖b u‖*(4*N/(4+(t-u)^2)) := by
      apply sum_le_sum
      intro t _
      apply sum_le_sum
      intro u _
      simpa only [norm_mul, Complex.norm_conj, norm_mellinSieveMainKernel hN] using
        Complex.re_le_norm ((b t*conj (b u))*mellinSieveMainKernel N (t-u))
    _ ≤ _ := by
      apply mrt_symmetric_row_bound S _ (fun t => ‖b t‖) (32*N)
        (fun _ _ _ _ => by positivity) _ (fun t _ => separated_mellin_profile_rows S hsep hN t)
      intro t _ u _
      rw [show (t-u)^2 = (u-t)^2 by ring]
theorem mellin_quadratic_kernel_error (S : Finset ℝ) (b : ℝ → ℂ)
    (K L : ℝ → ℝ → ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (herror : ∀ t ∈ S, ∀ u ∈ S, ‖K t u-L t u‖ ≤ δ) :
    |(∑ t ∈ S, ∑ u ∈ S, ((b t*conj (b u))*K t u).re) -
      (∑ t ∈ S, ∑ u ∈ S, ((b t*conj (b u))*L t u).re)| ≤
        δ*S.card*∑ t ∈ S, ‖b t‖^2 := by
  have he : (∑ t ∈ S, ∑ u ∈ S, ((b t*conj (b u))*K t u).re) -
      (∑ t ∈ S, ∑ u ∈ S, ((b t*conj (b u))*L t u).re) =
      (∑ t ∈ S, ∑ u ∈ S, (b t*conj (b u))*(K t u-L t u)).re := by
    simp only [Complex.re_sum, mul_sub, Complex.sub_re, sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ‖∑ t ∈ S, ∑ u ∈ S, (b t*conj (b u))*(K t u-L t u)‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ t ∈ S, ∑ u ∈ S, ‖(b t*conj (b u))*(K t u-L t u)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun t _ => norm_sum_le _ _)
    _ ≤ ∑ t ∈ S, ∑ u ∈ S, ‖b t‖*‖b u‖*δ := by
      apply sum_le_sum
      intro t ht
      apply sum_le_sum
      intro u hu
      simp only [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (herror t ht u hu) (by positivity)
    _ = δ*(∑ t ∈ S, ‖b t‖)^2 := by
      simp only [← sum_mul, ← mul_sum]
      ring
    _ ≤ _ := by
      have hh := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun t => ‖b t‖)
      simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hh
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh hδ
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open MeasureTheory Complex
theorem mellinSieveFunction_atom (N t x : ℝ) :
    mellinSieveFunction N t x =
      Complex.exp (((-Real.log N*t : ℝ) : ℂ)*I)*mellinSieveAtom N t x := by
  unfold mellinSieveFunction mellinSieveAtom
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring
theorem integral_mellinSieveFunction (N t : ℝ) :
    (∫ x in Set.Ioi (0:ℝ), mellinSieveFunction N t x) = mellinSieveMainKernel N t := by
  simp_rw [mellinSieveFunction_atom]
  rw [integral_const_mul, integral_mellinSieveAtom]
  rfl
theorem mellinSieveFunction_tail_norm {N B : ℝ} (hN : 0 < N) (hNB : N ≤ B) (t : ℝ) :
    (∫ x in Set.Ioi B, ‖mellinSieveFunction N t x‖) = N^3/(2*B^2) := by
  have hB : 0 < B := hN.trans_le hNB
  have he (x : ℝ) (hx : x ∈ Set.Ioi B) :
      ‖mellinSieveFunction N t x‖ = N^3*x^(-3:ℝ) := by
    have hNx := hNB.trans hx.le
    rw [norm_mellinSieveFunction, abs_of_nonneg (mellinSieveWeight_nonneg hN.le
      (hN.le.trans hNx)), mellinSieveWeight_right hN hNx,
      Real.rpow_neg (hN.le.trans hNx), Real.rpow_ofNat]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x (hx : x ∈ Set.Ioi B) => he x hx), integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) hB]
  norm_num only [neg_add_cancel_left, show (-3:ℝ)+1 = -2 by norm_num]
  rw [Real.rpow_neg hB.le, Real.rpow_two]
  ring
theorem mellinSieveFunction_tail_integrable {N B : ℝ} (hN : 0 < N) (hNB : N ≤ B) (t : ℝ) :
    IntegrableOn (mellinSieveFunction N t) (Set.Ioi B) := by
  have hB : 0 < B := hN.trans_le hNB
  have hm : AEStronglyMeasurable (mellinSieveFunction N t) (volume.restrict (Set.Ioi B)) :=
    ((mellinSieveFunction_continuousOn hN t).mono (by
      intro x hx
      exact (hB.trans hx).le)).aestronglyMeasurable measurableSet_Ioi
  apply (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) hB).const_mul (N^3) |>.mono' hm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mellinSieveFunction, abs_of_nonneg (mellinSieveWeight_nonneg hN.le
    (hB.trans hx).le), mellinSieveWeight_right hN (hNB.trans hx.le),
    Real.rpow_neg (hB.trans hx).le, Real.rpow_ofNat]
  exact le_of_eq (by ring)
theorem mellinSieveFunction_integrable {N : ℝ} (hN : 0 < N) (t : ℝ) :
    IntegrableOn (mellinSieveFunction N t) (Set.Ioi 0) := by
  have hleft : IntegrableOn (mellinSieveFunction N t) (Set.Ioc 0 N) :=
    ((mellinSieveFunction_continuousOn hN t).mono Set.Icc_subset_Ici_self).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hright := mellinSieveFunction_tail_integrable hN le_rfl t
  have hu : Set.Ioc (0:ℝ) N ∪ Set.Ioi N = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (h | h) <;> linarith [hN]
    · intro hx
      by_cases hxN : x ≤ N
      · exact Or.inl ⟨hx,hxN⟩
      · exact Or.inr (lt_of_not_ge hxN)
  rw [← hu]
  exact hleft.union hright
theorem mellinSieveFunction_integral_error {N B : ℝ} (hN : 0 < N) (hNB : N ≤ B) (t : ℝ) :
    ‖(∫ x in (0:ℝ)..B, mellinSieveFunction N t x) - mellinSieveMainKernel N t‖ ≤
      N^3/(2*B^2) := by
  have hB := hN.trans_le hNB
  have hi := mellinSieveFunction_integrable hN t
  have hu : Set.Ioc (0:ℝ) B ∪ Set.Ioi B = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (h | h) <;> linarith [hB]
    · intro hx
      by_cases hxB : x ≤ B
      · exact Or.inl ⟨hx,hxB⟩
      · exact Or.inr (lt_of_not_ge hxB)
  have he := setIntegral_union (f := mellinSieveFunction N t)
    (s := Set.Ioc 0 B) (t := Set.Ioi B) (by
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact (not_lt_of_ge hx.2) hy)
    measurableSet_Ioi (hi.mono_set Set.Ioc_subset_Ioi_self)
    (hi.mono_set (Set.Ioi_subset_Ioi hB.le))
  rw [hu, integral_mellinSieveFunction] at he
  rw [intervalIntegral.integral_of_le hB.le, he,
    show ((∫ x in Set.Ioc (0:ℝ) B, mellinSieveFunction N t x) -
      ((∫ x in Set.Ioc (0:ℝ) B, mellinSieveFunction N t x)+
        ∫ x in Set.Ioi B, mellinSieveFunction N t x)) =
      -(∫ x in Set.Ioi B, mellinSieveFunction N t x) by ring, norm_neg]
  exact (norm_integral_le_integral_norm _).trans_eq (mellinSieveFunction_tail_norm hN hNB t)
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex Filter Finset
open scoped Topology
theorem character_cpow_split {q : ℕ} (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) {n : ℤ} (hn : 0 < n) :
    χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)) =
      (((n:ℝ)^(-σ):ℝ):ℂ)*(χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  rw [show -((σ:ℂ)+(t:ℂ)*I) = ((-σ:ℝ):ℂ)+(-((t:ℂ)*I)) by push_cast; ring]
  rw [cpow_add _ _ (by exact_mod_cast (ne_of_gt hn))]
  rw [show (n:ℂ) = ((n:ℝ):ℂ) by simp, ←ofReal_cpow hnR.le]
  ring
theorem rpow_weight_dyadic_bound {U L σ δ D : ℝ}
    (hU : 1 ≤ U) (hUL : U ≤ L) (hσ : 1 ≤ σ) (hD : 0 ≤ D) :
    D*U^(1-δ)*L^(-σ) ≤ D*U^(-δ) := by
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (hU.trans hUL)
  have hw : L^(-σ) ≤ U^(-1:ℝ) := by
    exact (Real.rpow_le_rpow_of_exponent_le (hU.trans hUL) (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hU) hUL (by norm_num))
  calc
    _ ≤ D*U^(1-δ)*U^(-1:ℝ) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = D*U^(-δ) := by rw [mul_assoc, ←Real.rpow_add (by linarith)]; congr 2; ring
theorem character_dyadic_sum_uniform (B : ℝ) (hB : 1/2 ≤ B) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
      ∀ᶠ U : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (σ t : ℝ) (L R : ℤ), 1 ≤ σ →
        U^(1/2:ℝ) ≤ |t/(2*Real.pi)| → |t/(2*Real.pi)| ≤ U^B →
        U ≤ (L:ℝ) → (R:ℝ) ≤ 2*U →
        ‖∑ n ∈ Icc L R, χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))‖ ≤
          (q:ℝ)*A*U^(-δ) := by
  obtain ⟨A,δ,hA,hδ,hh⟩ := character_log_phase_uniform B hB
  refine ⟨A,δ,hA,hδ,?_⟩
  filter_upwards [hh,eventually_ge_atTop (1:ℝ)] with U hh hU
  intro q _ χ σ t L R hσ hlo hhi hL hR
  have hL0 : 0 < L := by exact_mod_cast (lt_of_lt_of_le zero_lt_one (hU.trans hL))
  have he : (∑ n ∈ Icc L R, χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))) =
      ∑ n ∈ Icc L R, (((n:ℝ)^(-σ):ℝ):ℂ)*
        (χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))) := by
    apply sum_congr rfl
    intro n hn
    exact character_cpow_split χ σ t (hL0.trans_le (mem_Icc.mp hn).1)
  rw [he]
  have hb := rpow_weighted_sum_Icc_bound
    (fun n => χ (n:ZMod q)*(n:ℂ)^(-((t:ℂ)*I))) L R hL0
    (D := (q:ℝ)*A*U^(1-δ)) (by positivity) (by linarith : 0 ≤ σ)
    (fun V _ hV => hh q χ t L V hlo hhi hL ((by exact_mod_cast hV : (V:ℝ) ≤ R).trans hR))
  exact hb.trans (rpow_weight_dyadic_bound hU hL hσ (by positivity))
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex Finset LargePrimeGaps
theorem sum_nat_Icc_int_cast {E : Type*} [AddCommMonoid E] (f : ℤ → E) (a b : ℕ) :
    (∑ n ∈ Icc a b, f (n:ℤ)) = ∑ n ∈ Icc (a:ℤ) (b:ℤ), f n := by
  apply sum_bij (fun (n : ℕ) _ => (n:ℤ))
  · intro n hn
    exact mem_Icc.mpr ⟨by exact_mod_cast (mem_Icc.mp hn).1,
      by exact_mod_cast (mem_Icc.mp hn).2⟩
  · intro n _ m _ h
    exact_mod_cast h
  · intro m hm
    have hm0 : 0 ≤ m := (Nat.cast_nonneg a).trans (mem_Icc.mp hm).1
    refine ⟨m.toNat, mem_Icc.mpr ⟨?_,?_⟩, Int.toNat_of_nonneg hm0⟩
    · exact_mod_cast (show (a:ℤ) ≤ (m.toNat:ℤ) by simpa [Int.toNat_of_nonneg hm0] using (mem_Icc.mp hm).1)
    · exact_mod_cast (show (m.toNat:ℤ) ≤ (b:ℤ) by simpa [Int.toNat_of_nonneg hm0] using (mem_Icc.mp hm).2)
  · intro n hn
    rfl
theorem character_LFunction_head_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : 1 ≤ s.re) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ (n:ZMod q)*(n:ℂ)^(-s)‖ ≤ 1+Real.log N := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ‖χ (n:ZMod q)*(n:ℂ)^(-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 N, (n:ℝ)⁻¹ := by
      apply sum_le_sum
      intro n hn
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      rw [norm_mul, show (n:ℂ) = ((n:ℝ):ℂ) by simp,
        norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re]
      exact (mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)).trans
        (by simpa only [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le hn1 (show -s.re ≤ -1 by linarith))
    _ = (harmonic N:ℝ) := by simp [harmonic_eq_sum_Icc]
    _ ≤ _ := harmonic_le_one_add_log N
end JointDickman
end OAI
end
