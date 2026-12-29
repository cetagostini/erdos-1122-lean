/-
Apache-2.0 (see ../../LICENSES/Apache-2.0.txt). Adapted for Lean 4.37.1 from
CGandGameEngineLearner/goldbach-proofs@99902c2bc14b6f097f42b8fc63f0ecc4a78bc697,
lean/Conjectures/Erdos/P1201.lean by kingsznhone, lines 30821–30951, 31012–32012.
Extracted sections, module boundaries and local API repairs for Erdős #1122.

Adapted under Apache-2.0 from OpenAI math revision
3344da59991ed94f9ba711217b29c1d760badfa6,
PrimeNumberTheoremAnd MertensClassical, and Chojecki 2026.
-/
module

public import Erdos1122.Intervals.MellinSieve
public import Erdos1122.Intervals.PhaseMean

@[expose] public section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open scoped Topology

section
namespace OAI
namespace JointDickman
open Complex Filter Finset
open scoped Topology
theorem int_Ioc_eq_Icc_succ (a b : ℤ) : Ioc a b = Icc (a+1) b := by
  ext n
  simp only [mem_Ioc, mem_Icc]
  omega
theorem character_middle_sum_bound (B : ℝ) (hB : 1/2 ≤ B) :
    ∃ A δ U₀ : ℝ, 0 < A ∧ 0 < δ ∧ 1 ≤ U₀ ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (σ t : ℝ) (N : ℤ) (K : ℕ),
        U₀ ≤ (N:ℝ) → 1 ≤ σ →
        ((2:ℝ)^K*(N:ℝ))^(1/2:ℝ) ≤ |t/(2*Real.pi)| →
        |t/(2*Real.pi)| ≤ (N:ℝ)^B →
        ‖∑ n ∈ Ioc N ((2:ℤ)^K*N), χ (n:ZMod q)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))‖ ≤
          ((q:ℝ)*A)*(N:ℝ)^(-δ)/(1-(2:ℝ)^(-δ)) := by
  obtain ⟨A,δ,hA,hδ,hh⟩ := character_dyadic_sum_uniform B hB
  obtain ⟨U₀,hU₀⟩ := eventually_atTop.mp hh
  refine ⟨A,δ,max 1 U₀,hA,hδ,le_max_left _ _,?_⟩
  intro q _ χ σ t N K hN hσ hlo hhi
  have hN1 : (1:ℝ) ≤ N := (le_max_left _ _).trans hN
  have hN0 : 0 < N := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN1)
  apply norm_dyadic_sum_bound _ hN0 (by positivity) hδ
  intro j hj
  have hNj : (N:ℝ) ≤ (2:ℝ)^j*(N:ℝ) := by
    nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)]
  have hUj : U₀ ≤ (2:ℝ)^j*(N:ℝ) := ((le_max_right _ _).trans hN).trans hNj
  have hpow : (2:ℝ)^j*(N:ℝ) ≤ (2:ℝ)^K*(N:ℝ) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj.le) (by linarith)
  rw [int_Ioc_eq_Icc_succ]
  have hc := hU₀ _ hUj q χ σ t (((2:ℤ)^j*N)+1) ((2:ℤ)^(j+1)*N) hσ
    ((Real.rpow_le_rpow (by positivity) hpow (by norm_num)).trans hlo)
    (hhi.trans (Real.rpow_le_rpow (by linarith) hNj (by linarith)))
    (by push_cast; linarith)
    (by push_cast; rw [pow_succ]; ring_nf; exact le_rfl)
  simpa only [mul_assoc] using hc
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Complex Finset LargePrimeGaps
theorem regularSeries_constant_eq {s : ℂ} (hs : 1 < s.re) :
    regularSeries (positiveCoefficients (fun _ => 1)) 1 s =
      riemannZeta s - 1 / (s - 1) := by
  rw [regularSeries_eq_LSeries_sub
    (positiveCoefficients_norm_le (by intro n; simp)) (by norm_num : (0 : ℝ) ≤ 1)
    (fun t ht => discrepancy_constant_bound ht.le) hs,
    LSeries_positiveCoefficients]
  change LSeries (1 : ℕ → ℂ) s - 1 / (s - 1) = _
  rw [LSeries_one_eq_riemannZeta hs]
theorem zeta_cutoff_bound {s : ℂ} (hs : 1 < s.re) (hs2 : s.re ≤ 2)
    {N : ℕ} (hN : 1 ≤ N) (htlo : 1 ≤ |s.im|) (hthi : |s.im| ≤ N) :
    ‖riemannZeta s - ∑ n ∈ Icc 1 N, (n : ℂ)^(-s)‖ ≤ 5 := by
  have hs0 : 0 < s.re := by linarith
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hsne : s - 1 ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp only [sub_re, one_re, zero_re] at hr
    linarith
  let A := seriesDiscrepancy (positiveCoefficients (fun _ => 1)) 1
  have he := regularSeries_cutoff (positiveCoefficients_zero (fun _ => 1))
    (D := 1) (by norm_num) (fun t ht => discrepancy_constant_bound ht.le) hN hs0
  rw [regularSeries_constant_eq hs] at he
  have hp : (∑ n ∈ Icc 1 N, positiveCoefficients (fun _ => 1) n * (n : ℂ)^(-s)) =
      ∑ n ∈ Icc 1 N, (n : ℂ)^(-s) := by
    apply sum_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    simp [positiveCoefficients, hn0]
  rw [hp, one_mul] at he
  have hi : (1 / (s - 1) : ℂ) - (∫ t in (1 : ℝ)..N, (t : ℂ)^(-s)) =
      (N : ℂ)^(1-s)/(s-1) := by
    have hc := cpow_sub_eq_mul_intervalIntegral hNR s
    simp only [Complex.ofReal_natCast] at hc
    apply (eq_div_iff hsne).mpr
    calc
      _ = 1 + (1-s)*(∫ t in (1 : ℝ)..N, (t : ℂ)^(-s)) := by field_simp; ring
      _ = _ := by rw [←hc]; ring
  have herr : riemannZeta s - ∑ n ∈ Icc 1 N, (n : ℂ)^(-s) =
      -(A N * (N : ℂ)^(-s)) + s * discrepancyTail A N s + (N : ℂ)^(1-s)/(s-1) := by
    dsimp [A]
    rw [←hi]
    linear_combination he
  have hpow : (N : ℝ)^(-s.re) ≤ (N : ℝ)⁻¹ := by
    simpa only [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le hNR
      (show -s.re ≤ -1 by linarith)
  have htail : ‖discrepancyTail A N s‖ ≤ (N : ℝ)⁻¹ := by
    have hh := discrepancyTail_norm_le hN0 (by norm_num : (0 : ℝ) ≤ 1)
      (measurable_seriesDiscrepancy _ (1 : ℂ))
      (fun t (ht : (N : ℝ) < t) => discrepancy_constant_bound (hNR.trans ht.le)) hs0
    apply hh.trans
    simp only [one_mul]
    exact (div_le_self (by positivity) hs.le).trans hpow
  have hc : ‖A N * (N : ℂ)^(-s)‖ ≤ (N : ℝ)⁻¹ := by
    rw [norm_mul, show (N : ℂ) = ((N : ℝ) : ℂ) by simp,
      norm_cpow_eq_rpow_re_of_pos hN0, neg_re]
    exact (mul_le_of_le_one_left (by positivity) (discrepancy_constant_bound hNR)).trans hpow
  have hnorm : ‖s‖ ≤ 2 + (N : ℝ) := by
    have hh := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hs0] at hh
    linarith
  have hpole : ‖(N : ℂ)^(1-s)/(s-1)‖ ≤ 1 := by
    rw [norm_div, show (N : ℂ) = ((N : ℝ) : ℂ) by simp,
      norm_cpow_eq_rpow_re_of_pos hN0]
    apply (div_le_one (norm_pos_iff.mpr hsne)).mpr
    have hnum : (N : ℝ)^((1-s).re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hNR (by simp only [sub_re, one_re]; linarith)
    have him : |s.im| ≤ ‖s - 1‖ := by simpa using Complex.abs_im_le_norm (s-1)
    linarith
  rw [herr]
  calc
    _ ≤ (‖A N * (N : ℂ)^(-s)‖ + ‖s‖ * ‖discrepancyTail A N s‖) +
        ‖(N : ℂ)^(1-s)/(s-1)‖ := by
      simpa only [norm_neg, norm_mul] using
        (norm_add_le (-(A N * (N : ℂ)^(-s)) + s * discrepancyTail A N s)
          ((N : ℂ)^(1-s)/(s-1))).trans
          (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (N : ℝ)⁻¹ + (2 + (N : ℝ)) * (N : ℝ)⁻¹ + 1 := add_le_add (add_le_add hc (mul_le_mul hnorm htail (norm_nonneg _) (by positivity))) hpole
    _ ≤ 5 := by
      have hNi : (N : ℝ)*(N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN0.ne'
      have hile : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hNR
      nlinarith
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Complex Filter Finset
open scoped Topology
theorem zeta_logarithmic_bound {B : ℝ} (hB : 2 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ t σ : ℝ,
      |t| = T → 1 < σ → σ ≤ 2 →
      ‖riemannZeta ((σ:ℂ)+(t:ℂ)*I)‖ ≤ (1/B)*Real.log T+C := by
  obtain ⟨A,δ,U₀,hA,hδ,hU₀,hmid⟩ := character_middle_sum_bound B (by linarith)
  have hden : 0 < 1-(2:ℝ)^(-δ) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  let C : ℝ := 1+Real.log 2+5+A/(1-(2:ℝ)^(-δ))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  let χ : DirichletCharacter ℂ 1 := 1
  filter_upwards [character_frequency_scales hB U₀, eventually_ge_atTop (1 : ℝ)] with T hscale hT
  intro t σ ht hσ hσ2
  obtain ⟨N,K,hN,hNU,hNT,hlog,hcover,hcap,hlo,hhi⟩ := hscale
  let M : ℕ := 2^K*N
  have hNM : N ≤ M := by
    dsimp [M]
    nlinarith [one_le_pow₀ (by norm_num : (1:ℕ) ≤ 2) (n := K)]
  have hM : 1 ≤ M := hN.trans hNM
  have hMR : (M:ℝ) = (2:ℝ)^K*(N:ℝ) := by simp [M]
  have hMI : (M:ℤ) = (2:ℤ)^K*(N:ℤ) := by simp [M]
  have hN0 : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hfreq : |t/(2*Real.pi)| = T/(2*Real.pi) := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi),ht]
  have hsre : ((σ:ℂ)+(t:ℂ)*I).re = σ := by simp
  have hsim : ((σ:ℂ)+(t:ℂ)*I).im = t := by simp
  have htail₀ := zeta_cutoff_bound (s := (σ:ℂ)+(t:ℂ)*I)
    (by simpa only [hsre] using hσ) (by simpa only [hsre] using hσ2) hM
    (by simpa only [hsim, ht] using hT)
    (by simpa only [hsim,ht,hMR] using hcover)
  have hχn (n : ZMod 1) : χ n = 1 := by
    rw [show n = 1 from Subsingleton.elim _ _]; exact map_one χ
  have htail : ‖riemannZeta ((σ:ℂ)+(t:ℂ)*I) -
      ∑ n ∈ Icc 1 M, χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))‖ ≤ 5 := by
    simpa only [hχn, one_mul] using htail₀
  have hmiddle := hmid 1 χ σ t (N:ℤ) K (by exact_mod_cast hNU) hσ.le
    (by simpa only [Int.cast_natCast,hfreq] using hlo)
    (by simpa only [Int.cast_natCast,hfreq] using hhi)
  have hpow : (N:ℝ)^(-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hN) (by linarith)
  have hmiddle' : ‖∑ n ∈ Ioc (N:ℤ) (M:ℤ),
      χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))‖ ≤ A/(1-(2:ℝ)^(-δ)) := by
    rw [hMI]
    have hm : ‖∑ n ∈ Ioc (N:ℤ) ((2:ℤ)^K*(N:ℤ)),
        χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))‖ ≤ A*(N:ℝ)^(-δ)/(1-(2:ℝ)^(-δ)) := by
      simpa only [Nat.cast_one, Int.cast_natCast, one_mul] using hmiddle
    exact hm.trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hpow) hden.le)
  let f : ℤ → ℂ := fun n => χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))
  have hsplit : (∑ n ∈ Icc 1 N, χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)))+
      (∑ n ∈ Ioc (N:ℤ) (M:ℤ), f n) =
      ∑ n ∈ Icc 1 M, χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)) := by
    have hh := sum_int_Ioc_consecutive f (a := 0) (b := N) (c := M)
      (by exact_mod_cast (Nat.zero_le N)) (by exact_mod_cast hNM)
    rw [int_Ioc_eq_Icc_succ 0, int_Ioc_eq_Icc_succ 0] at hh
    simp only [zero_add] at hh
    have heN := sum_nat_Icc_int_cast f 1 N
    have heM := sum_nat_Icc_int_cast f 1 M
    simp only [Nat.cast_one] at heN heM
    rw [←heN,←heM] at hh
    simpa [f] using hh
  have hhead := character_LFunction_head_bound χ ((σ:ℂ)+(t:ℂ)*I)
    (by simpa only [hsre] using hσ.le) N
  have hfull := norm_add_le
    (riemannZeta ((σ:ℂ)+(t:ℂ)*I)-∑ n ∈ Icc 1 M, χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)))
    (∑ n ∈ Icc 1 M, χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)))
  rw [sub_add_cancel] at hfull
  have htail' : ‖riemannZeta ((σ:ℂ)+(t:ℂ)*I) -
      ((∑ n ∈ Icc 1 N, χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I))) +
      ∑ n ∈ Ioc (N:ℤ) (M:ℤ), f n)‖ ≤ 5 := by
    rw [hsplit]
    exact htail
  rw [←hsplit] at hfull
  have hsum := norm_add_le
    (∑ n ∈ Icc 1 N, χ (n:ZMod 1)*(n:ℂ)^(-((σ:ℂ)+(t:ℂ)*I)))
    (∑ n ∈ Ioc (N:ℤ) (M:ℤ), f n)
  change ‖∑ n ∈ Ioc (N:ℤ) (M:ℤ), f n‖ ≤ _ at hmiddle'
  dsimp only [C]
  linarith
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Complex
theorem zeta_log_frequency_norm {A : ℝ} (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℝ, Real.exp 1 ≤ X → ∀ t : ℝ,
      1 ≤ |t| → |t| ≤ (Real.log X)^A →
      ‖riemannZeta (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖ ≤
        K*(Real.log X)^(1/4:ℝ) := by
  let ε : ℝ := 1/(8*(A+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1/2 := by
    dsimp [ε]
    apply (div_le_iff₀ (by positivity : 0<8*(A+1))).mpr
    linarith
  have hAε : A*(2*ε) ≤ (1/4:ℝ) := by
    dsimp [ε]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    have he : A*(2*(1/(8*(A+1))))*4 = A/(A+1) := by
      field_simp
      ring
    rw [he]
    exact (div_le_one (by positivity : 0<A+1)).mpr (by linarith)
  obtain ⟨K,hK,hbound⟩ := LargePrimeGaps.regularSeries_norm_small_power hε hε1
  refine ⟨(K+1)*(10:ℝ)^(2*ε),by positivity,?_⟩
  intro X hX t htlo ht
  have hlog1 : 1 ≤ Real.log X := by
    simpa using Real.log_le_log (Real.exp_pos 1) hX
  have hlog : 0 < Real.log X := by linarith
  have hp : 1 ≤ (Real.log X)^A := Real.one_le_rpow hlog1 hA
  have hσ : 0 < 1+1/Real.log X := by positivity
  have hσ2 : 1+1/Real.log X ≤ 2 := by
    have h := (div_le_one hlog).mpr hlog1
    linarith
  have hs : 1-ε ≤ (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I).re := by
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.I_im,Complex.ofReal_im,mul_zero,sub_zero,zero_mul,add_zero]
    linarith [one_div_pos.mpr hlog]
  have hnorm : ‖(((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖+2 ≤ 5*(Real.log X)^A := by
    have h := norm_add_le (((1+1/Real.log X:ℝ):ℂ)) ((t:ℂ)*I)
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hσ,Complex.norm_real,Real.norm_eq_abs] at h
    linarith
  have hs1 : 1 < (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I).re := by
    simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im,
      mul_zero, sub_zero, zero_mul, add_zero]
    linarith [one_div_pos.mpr hlog]
  have hreg := hbound (LargePrimeGaps.positiveCoefficients (fun _ => 1)) 1 1
    (LargePrimeGaps.positiveCoefficients_zero _)
    (LargePrimeGaps.positiveCoefficients_norm_le (by intro n; simp))
    (by simp) (by norm_num) (fun u hu => LargePrimeGaps.discrepancy_constant_bound hu)
    (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I) hs
  have hpole : ‖(1 : ℂ) / ((((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)-1)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    have hh := Complex.abs_im_le_norm ((((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)-1)
    have hn : 1 ≤ ‖(((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)-1‖ :=
      htlo.trans (by simpa using hh)
    exact (div_le_one (lt_of_lt_of_le zero_lt_one hn)).mpr hn
  have hpower : 1 ≤ (2*(‖(((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖+2))^(2*ε) :=
    Real.one_le_rpow (by nlinarith [norm_nonneg (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)])
      (by positivity)
  have hzeta : ‖riemannZeta (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖ ≤
      (K+1)*(2*(‖(((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖+2))^(2*ε) := by
    have he := regularSeries_constant_eq hs1
    have htri := norm_add_le
      (LargePrimeGaps.regularSeries (LargePrimeGaps.positiveCoefficients (fun _ => 1)) 1
        (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I))
      (1 / ((((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)-1))
    rw [he, sub_add_cancel] at htri
    norm_num only [one_add_one_eq_two] at hreg
    rw [he] at hreg
    nlinarith
  calc
    _ ≤ (K+1)*(2*(‖(((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖+2))^(2*ε) := hzeta
    _ ≤ (K+1)*((10:ℝ)*(Real.log X)^A)^(2*ε) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      linarith
    _ = ((K+1)*(10:ℝ)^(2*ε))*(Real.log X)^(A*(2*ε)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul hlog.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hlog1 hAε) (by positivity)
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Complex Filter
open scoped Topology
theorem zeta_uniform_sublog {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, 1 ≤ |t| → |t| ≤ 2*X →
      ‖riemannZeta (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖ ≤ η*Real.log X := by
  let B : ℝ := 2+4/η
  have hB : 2 ≤ B := by dsimp [B]; linarith [div_pos (show (0:ℝ) < 4 by norm_num) hη]
  have hB0 : 0 < B := by linarith
  have hBcoef : 1/B ≤ η/4 := by
    apply (div_le_iff₀ hB0).mpr
    have he : (η/4)*B = η/2+1 := by dsimp [B]; field_simp; ring
    rw [he]
    linarith
  obtain ⟨C,hC,hlarge⟩ := zeta_logarithmic_bound hB
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp hlarge
  obtain ⟨K,hK,hsmall⟩ := zeta_log_frequency_norm (show (0:ℝ) ≤ 1 by norm_num)
  have hlog := Real.tendsto_log_atTop
  have hpower := (tendsto_rpow_atTop (show (0:ℝ) < 3/4 by norm_num)).comp hlog
  filter_upwards [eventually_ge_atTop (Real.exp 1), eventually_ge_atTop (2 : ℝ),hlog.eventually_ge_atTop T₀,
    hlog.eventually_ge_atTop (2*C/η),hpower.eventually_ge_atTop (K/η)]
    with X hX hX2 hXT hXC hXK
  intro t htlo ht
  have hlog1 : 1 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos 1) hX
  have hlog0 : 0 < Real.log X := by linarith
  have hσ1 : 1 < 1+1/Real.log X := by linarith [one_div_pos.mpr hlog0]
  have hσ2 : 1+1/Real.log X ≤ 2 := by
    have hh := (div_le_one hlog0).mpr hlog1
    linarith
  by_cases htlog : |t| ≤ Real.log X
  · have hb := hsmall X hX t htlo (by simpa using htlog)
    have hKbound : K ≤ η*(Real.log X)^(3/4:ℝ) := by
      simpa only [Function.comp_def, mul_comm] using (div_le_iff₀ hη).mp hXK
    have he : (Real.log X)^(3/4:ℝ)*(Real.log X)^(1/4:ℝ) = Real.log X := by
      rw [←Real.rpow_add hlog0]
      norm_num
    exact hb.trans (by
      calc
        _ ≤ (η*(Real.log X)^(3/4:ℝ))*(Real.log X)^(1/4:ℝ) :=
          mul_le_mul_of_nonneg_right hKbound (by positivity)
        _ = _ := by rw [mul_assoc,he])
  · have ht0 : 0 < |t| := hlog0.trans (lt_of_not_ge htlog)
    have hb := hT₀ |t| (hXT.trans (lt_of_not_ge htlog).le) t (1+1/Real.log X) rfl hσ1 hσ2
    have hCbound : C ≤ (η/2)*Real.log X := by
      have hh := (div_le_iff₀ hη).mp hXC
      nlinarith
    have hlt₀ := Real.log_le_log ht0 ht
    have hlt : Real.log |t| ≤ 2*Real.log X := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : X ≠ 0)] at hlt₀
      have hlog2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX2
      linarith
    calc
      _ ≤ (1/B)*Real.log |t|+C := hb
      _ ≤ (1/B)*(2*Real.log X)+C := add_le_add (mul_le_mul_of_nonneg_left hlt (by positivity : 0 ≤ 1/B)) le_rfl
      _ ≤ (η/4)*(2*Real.log X)+(η/2)*Real.log X := add_le_add (mul_le_mul_of_nonneg_right hBcoef (by positivity)) hCbound
      _ = _ := by ring
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
 theorem complex_log_error_bound {v : ℂ} {r : ℝ} (hr : r < 1) (hv : ‖v‖ ≤ r) :
    ‖Complex.log (1+v)-v‖ ≤ ‖v‖^2/(1-r) := by
  have hv1 : ‖v‖ < 1 := hv.trans_lt hr
  have hinv : (1-‖v‖)⁻¹ ≤ (1-r)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  calc
    _ ≤ ‖v‖^2*(1-‖v‖)⁻¹/2 := Complex.norm_log_one_add_sub_self_le hv1
    _ ≤ ‖v‖^2*(1-‖v‖)⁻¹ := div_le_self (by positivity) (by norm_num)
    _ ≤ ‖v‖^2*(1-r)⁻¹ := mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
    _ = _ := rfl
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
noncomputable def characterPrimePower {q : ℕ} (χ : DirichletCharacter ℂ q)
    (s : ℂ) (p : Nat.Primes) : ℂ := χ (p.val : ZMod q) * (p.val:ℂ)^(-s)
theorem characterPrimePower_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (p : Nat.Primes) :
    ‖characterPrimePower χ s p‖ ≤ ‖(p.val:ℂ)^(-s)‖ := by
  rw [characterPrimePower, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
noncomputable def primeCharacterLog {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, -Complex.log (1-characterPrimePower χ s p)
theorem primeCharacterLog_summable {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => -Complex.log (1-characterPrimePower χ s p)) := by
  convert! (summable_dirichletSummand χ hs).of_norm.clog_one_sub.neg.subtype Nat.Prime using 1
theorem primeCharacterLog_exp {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : Complex.exp (primeCharacterLog χ s) = χ.LFunction s := by
  rw [χ.LFunction_eq_LSeries hs]
  exact χ.LSeries_eulerProduct_exp_log hs
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Complex
noncomputable def primeCharacterLinearSum {q : ℕ}
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, characterPrimePower χ s p
noncomputable def primeEulerRemainderConstant : ℝ :=
  ∑' p : Nat.Primes, 2 * (p.val : ℝ)^(-2:ℝ)
theorem primeCharacterLinearSum_summable {q : ℕ}
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => characterPrimePower χ s p) := by
  apply Summable.of_norm
  convert! (summable_dirichletSummand χ hs).subtype Nat.Prime using 1
theorem primeCharacterLog_linear_error {q : ℕ}
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    ‖primeCharacterLog χ s - primeCharacterLinearSum χ s‖ ≤
      primeEulerRemainderConstant := by
  have hsum : Summable (fun p : Nat.Primes => 2*(p.val:ℝ)^(-2:ℝ)) :=
    ((Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ) < -1)).subtype Nat.Prime).mul_left 2
  have hpoint (p : Nat.Primes) :
      ‖-Complex.log (1-characterPrimePower χ s p)-characterPrimePower χ s p‖ ≤
        2*(p.val:ℝ)^(-2:ℝ) := by
    have hhalf : ‖characterPrimePower χ s p‖ ≤ 1/2 :=
      (characterPrimePower_norm_le χ p).trans (Complex.norm_prime_cpow_le_one_half p hs)
    have hnorm : ‖characterPrimePower χ s p‖ ≤ (p.val:ℝ)^(-1:ℝ) := by
      calc
        _ ≤ ‖(p.val:ℂ)^(-s)‖ := characterPrimePower_norm_le χ p
        _ = (p.val:ℝ)^(-s.re) := by
          rw [Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast p.property.one_le) (by linarith)
    have hlog := complex_log_error_bound (by norm_num : (1/2:ℝ) < 1)
      (show ‖-characterPrimePower χ s p‖ ≤ 1/2 by simpa using hhalf)
    have he : -Complex.log (1-characterPrimePower χ s p)-characterPrimePower χ s p =
        -(Complex.log (1+(-characterPrimePower χ s p))-(-characterPrimePower χ s p)) := by
      simp only [sub_eq_add_neg]; ring
    rw [he, norm_neg]
    calc
      _ ≤ ‖characterPrimePower χ s p‖^2/(1-(1/2:ℝ)) := by simpa using hlog
      _ ≤ ((p.val:ℝ)^(-1:ℝ))^2/(1-(1/2:ℝ)) := by gcongr
      _ = 2*(p.val:ℝ)^(-2:ℝ) := by
        rw [←Real.rpow_mul_natCast (by positivity)]
        norm_num
        ring
  rw [primeCharacterLog, primeCharacterLinearSum,
    ←Summable.tsum_sub (primeCharacterLog_summable χ hs)
      (primeCharacterLinearSum_summable χ hs)]
  have herror := hsum.of_norm_bounded hpoint
  exact (norm_tsum_le_tsum_norm herror.norm).trans
    (herror.norm.tsum_le_tsum hpoint hsum)
theorem primeCharacterLog_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    (primeCharacterLog χ s).re = Real.log ‖χ.LFunction s‖ := by
  rw [←primeCharacterLog_exp χ hs, Complex.norm_exp, Real.log_exp]
theorem primeCharacterLinearSum_re_error {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    |(primeCharacterLinearSum χ s).re - Real.log ‖χ.LFunction s‖| ≤
      primeEulerRemainderConstant := by
  rw [←primeCharacterLog_re χ hs, abs_sub_comm]
  exact (Complex.abs_re_le_norm (primeCharacterLog χ s-primeCharacterLinearSum χ s)).trans
    (primeCharacterLog_linear_error χ hs)
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Complex Finset
open scoped BigOperators
theorem finite_distance_lower {ι : Type*} (S : Finset ι) (a b v : ι → ℝ)
    (hb : Summable b) (hb0 : ∀ i, 0 ≤ b i)
    (hv : ∀ i, |v i| ≤ 1) (hba : ∀ i ∈ S, b i ≤ a i) :
    2*(∑ i ∈ S, b i) - ∑' i, b i - ∑' i, v i*b i ≤
      ∑ i ∈ S, (1-v i)*a i := by
  have hprod : Summable (fun i => v i*b i) := hb.of_norm_bounded
    (fun i => by rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hb0 i)]
                 exact mul_le_of_le_one_left (hb0 i) (hv i))
  have hp : ∀ i, 0 ≤ b i+v i*b i := by
    intro i
    have h := (abs_le.mp (hv i)).1
    nlinarith [hb0 i]
  have hsum := (hb.add hprod).sum_le_tsum S (fun i _ => hp i)
  rw [Summable.tsum_add hb hprod, sum_add_distrib] at hsum
  have hlocal : (∑ i ∈ S, b i) - (∑ i ∈ S, v i*b i) ≤
      ∑ i ∈ S, (1-v i)*a i := by
    rw [←sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    have h := (abs_le.mp (hv i)).2
    nlinarith [hba i hi]
  linarith
noncomputable def characterPrimePhase {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (p : Nat.Primes) : ℂ :=
  χ (p.val : ZMod q)*Complex.exp (-((t*Real.log p.val:ℝ):ℂ)*Complex.I)
theorem characterPrimePhase_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (p : Nat.Primes) : ‖characterPrimePhase χ t p‖ ≤ 1 := by
  rw [characterPrimePhase, norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re,Complex.neg_im,Complex.ofReal_im,
    Complex.I_re,Complex.I_im, mul_zero, zero_sub, neg_zero, Real.exp_zero, mul_one]
  exact χ.norm_le_one (p.val:ZMod q)
theorem characterPrimePower_eq_phase {q : ℕ} (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) (p : Nat.Primes) :
    characterPrimePower χ ((σ:ℂ)+(t:ℂ)*I) p =
      characterPrimePhase χ t p*((p.val:ℝ)^(-σ):ℝ) := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  have hpC : (p.val:ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  rw [characterPrimePower, Complex.cpow_def_of_ne_zero hpC]
  rw [show (p.val:ℂ) = ((p.val:ℝ):ℂ) by simp,
    ←Complex.ofReal_log hp.le]
  have he : (Real.log (p.val:ℝ):ℂ)*(-((σ:ℂ)+(t:ℂ)*I)) =
      -((t*Real.log p.val:ℝ):ℂ)*I + ((Real.log p.val*(-σ):ℝ):ℂ) := by
    push_cast; ring
  rw [he,Complex.exp_add,←Complex.ofReal_exp,←Real.rpow_def_of_pos hp]
  simp only [characterPrimePhase]
  ring
noncomputable def primeCutoff (X : ℝ) : Finset Nat.Primes :=
  (Icc 2 ⌊X⌋₊).subtype Nat.Prime
theorem primeCutoff_sum (f : ℕ → ℝ) (X : ℝ) :
    (∑ p ∈ primeCutoff X, f p.val) = ∑ p ∈ (Icc 2 ⌊X⌋₊).filter Nat.Prime, f p := by
  exact sum_subtype_eq_sum_filter f
theorem characterDistance_primeCutoff {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X t : ℝ) :
    PublishedInputs.primeDistanceSquared (characterArithmetic χ) X t =
      ∑ p ∈ primeCutoff X, (1-(characterPrimePhase χ t p).re)/(p.val:ℝ) := by
  unfold PublishedInputs.primeDistanceSquared
  rw [←primeCutoff_sum]
  apply sum_congr rfl
  intro p _
  rw [characterArithmetic_prime χ p.property]
  rfl
theorem characterDistance_damped_lower {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X t : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    2*(∑ p ∈ primeCutoff X, (p.val:ℝ)^(-σ)) -
      (∑' p : Nat.Primes, (p.val:ℝ)^(-σ)) -
      (primeCharacterLinearSum χ ((σ:ℂ)+(t:ℂ)*I)).re ≤
      PublishedInputs.primeDistanceSquared (characterArithmetic χ) X t := by
  have hs : 1 < ((σ:ℂ)+(t:ℂ)*I).re := by simpa using hσ
  have hb : Summable (fun p : Nat.Primes => (p.val:ℝ)^(-σ)) :=
    (Real.summable_nat_rpow.mpr (by linarith : -σ < -1)).subtype Nat.Prime
  have hlin : (∑' p : Nat.Primes, (characterPrimePhase χ t p).re*(p.val:ℝ)^(-σ)) =
      (primeCharacterLinearSum χ ((σ:ℂ)+(t:ℂ)*I)).re := by
    rw [primeCharacterLinearSum,Complex.re_tsum (primeCharacterLinearSum_summable χ hs)]
    apply tsum_congr
    intro p
    rw [characterPrimePower_eq_phase,Complex.mul_re]
    simp
  rw [characterDistance_primeCutoff]
  simp_rw [div_eq_mul_inv]
  rw [←hlin]
  apply finite_distance_lower (primeCutoff X)
    (fun p => (p.val:ℝ)⁻¹) (fun p => (p.val:ℝ)^(-σ))
    (fun p => (characterPrimePhase χ t p).re) hb
    (fun _ => by positivity)
    (fun p => (Complex.abs_re_le_norm _).trans (characterPrimePhase_norm_le χ t p))
  intro p _
  rw [←Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast p.property.one_le) (by linarith)
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
theorem prime_reciprocal_damping {p δ : ℝ} (hp : 1 ≤ p) (_hδ : 0 ≤ δ) :
    p⁻¹ - p^(-(1+δ)) ≤ δ*(Real.log p/p) := by
  have hp0 : 0 < p := by linarith
  have he := Real.add_one_le_exp (-(δ*Real.log p))
  have hr : p^(-(1+δ)) = p⁻¹*Real.exp (-(δ*Real.log p)) := by
    rw [show -(1+δ) = -1 + -δ by ring,Real.rpow_add hp0,Real.rpow_neg_one,
      Real.rpow_def_of_pos hp0]
    congr 2
    ring
  rw [hr]
  have hm := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hp0.le)
  change p⁻¹ * (-(δ*Real.log p)+1) ≤ p⁻¹ * Real.exp (-(δ*Real.log p)) at hm
  rw [div_eq_mul_inv]
  nlinarith
theorem primeCutoff_log_reciprocal_bound {X : ℝ} (hX : 1 ≤ X) :
    (∑ p ∈ primeCutoff X, Real.log p.val/(p.val:ℝ)) ≤
      Real.log X + (Real.log 4+4) := by
  rw [primeCutoff_sum (fun p : ℕ => Real.log (p:ℝ)/(p:ℝ)),prime_filter_Icc_eq_Ioc,
    ExternalArithmetic.Mertens.sum_log_prime_div_eq]
  linarith [ExternalArithmetic.Mertens.E₁p.le hX]
theorem primeCutoff_damping_bound {X δ : ℝ} (hX : 1 ≤ X) (hδ : 0 ≤ δ) :
    (∑ p ∈ primeCutoff X, (p.val:ℝ)⁻¹) -
      (∑ p ∈ primeCutoff X, (p.val:ℝ)^(-(1+δ))) ≤
      δ*(Real.log X+(Real.log 4+4)) := by
  calc
    _ = ∑ p ∈ primeCutoff X, ((p.val:ℝ)⁻¹-(p.val:ℝ)^(-(1+δ))) := by
      rw [sum_sub_distrib]
    _ ≤ ∑ p ∈ primeCutoff X, δ*(Real.log p.val/(p.val:ℝ)) := by
      apply sum_le_sum
      intro p _
      exact prime_reciprocal_damping (by exact_mod_cast p.property.one_le) hδ
    _ = δ*∑ p ∈ primeCutoff X, Real.log p.val/(p.val:ℝ) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (primeCutoff_log_reciprocal_bound hX) hδ
theorem primeCutoff_log_scale_damping {X : ℝ} (hX : 2 ≤ X) :
    (∑ p ∈ primeCutoff X, (p.val:ℝ)⁻¹) -
      (∑ p ∈ primeCutoff X, (p.val:ℝ)^(-(1+1/Real.log X))) ≤
      1+(Real.log 4+4)/Real.log 2 := by
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 ≤ Real.log 4+4 := by positivity
  calc
    _ ≤ (1/Real.log X)*(Real.log X+(Real.log 4+4)) :=
      primeCutoff_damping_bound (by linarith) (by positivity)
    _ = 1+(Real.log 4+4)/Real.log X := by field_simp
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left hC hlog2
      (Real.log_le_log (by norm_num) hX)) _
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Filter
open scoped Topology
noncomputable def zetaPoleFactor (s : ℂ) : ℂ :=
  if s = 1 then 1 else (s-1)*riemannZeta s
@[simp] theorem zetaPoleFactor_one : zetaPoleFactor 1 = 1 := by simp [zetaPoleFactor]
 theorem zetaPoleFactor_eq {s : ℂ} (hs : s ≠ 1) : zetaPoleFactor s = (s-1)*riemannZeta s := by
  simp only [zetaPoleFactor,hs,ite_false]
 theorem zetaPoleFactor_continuousAt_one : ContinuousAt zetaPoleFactor 1 := by
  rw [← continuousWithinAt_compl_self,ContinuousWithinAt,zetaPoleFactor_one]
  apply riemannZeta_residue_one.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (zetaPoleFactor_eq hs).symm
 theorem zetaPoleFactor_differentiableAt {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ zetaPoleFactor s := by
  have heq : zetaPoleFactor =ᶠ[𝓝 s] (fun t => (t-1)*riemannZeta t) := by
    filter_upwards [eventually_ne_nhds hs] with t ht
    exact zetaPoleFactor_eq ht
  exact ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq heq
 theorem zetaPoleFactor_analyticAt_one : AnalyticAt ℂ zetaPoleFactor 1 := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ zetaPoleFactor_continuousAt_one
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact zetaPoleFactor_differentiableAt hs
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Set
theorem zetaPoleFactor_differentiable : Differentiable ℂ zetaPoleFactor := by
  intro s
  by_cases hs : s = 1
  · subst s
    exact zetaPoleFactor_analyticAt_one.differentiableAt
  · exact zetaPoleFactor_differentiableAt hs
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Set Complex
theorem zetaPole_compact_bound : ∃ C : ℝ, 0 < C ∧
    ∀ s : ℂ, ‖s‖ ≤ 6 → s ≠ 1 → ‖riemannZeta s‖ ≤ C/‖s-1‖ := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) 6).exists_bound_of_continuousOn
    zetaPoleFactor_differentiable.continuous.continuousOn
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun s hs hs1 => ?_⟩
  have hbound := hC s (by simpa only [Metric.mem_closedBall,dist_zero_right] using hs)
  rw [zetaPoleFactor_eq hs1,norm_mul] at hbound
  apply (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr
  calc
    _ = ‖s-1‖*‖riemannZeta s‖ := mul_comm _ _
    _ ≤ C := hbound
    _ ≤ max C 1 := le_max_left _ _
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Complex Finset
theorem dampedPrimeMass_le_log_zeta {σ : ℝ} (hσ : 1 < σ) :
    (∑' p : Nat.Primes, (p.val:ℝ)^(-σ)) ≤
      Real.log ‖riemannZeta (σ:ℂ)‖+primeEulerRemainderConstant := by
  let χ : DirichletCharacter ℂ 1 := 1
  have hs : 1 < (σ:ℂ).re := hσ
  have hlin : (primeCharacterLinearSum χ (σ:ℂ)).re =
      ∑' p : Nat.Primes, (p.val:ℝ)^(-σ) := by
    rw [primeCharacterLinearSum,Complex.re_tsum (primeCharacterLinearSum_summable χ hs)]
    apply tsum_congr
    intro p
    have hp := characterPrimePower_eq_phase χ σ 0 p
    have hpone : (p.val:ZMod 1) = 1 := Subsingleton.elim _ _
    simpa [characterPrimePhase,χ,hpone] using congrArg Complex.re hp
  have h := (abs_le.mp (primeCharacterLinearSum_re_error χ hs)).2
  rw [hlin] at h
  simpa using (show (∑' p : Nat.Primes, (p.val:ℝ)^(-σ)) ≤
    Real.log ‖χ.LFunction (σ:ℂ)‖+primeEulerRemainderConstant by linarith)
theorem dampedPrimeMass_log_bound : ∃ C : ℝ, ∀ X : ℝ, Real.exp 1 ≤ X →
    (∑' p : Nat.Primes, (p.val:ℝ)^(-(1+1/Real.log X))) ≤
      Real.log (Real.log X)+C := by
  obtain ⟨K,hK,hbound⟩ := zetaPole_compact_bound
  refine ⟨Real.log K+primeEulerRemainderConstant,?_⟩
  intro X hX
  have hX0 : 0 < X := (Real.exp_pos 1).trans_le hX
  have hlog1 : 1 ≤ Real.log X := by
    simpa using Real.log_le_log (Real.exp_pos 1) hX
  have hlog : 0 < Real.log X := by linarith
  let σ : ℝ := 1+1/Real.log X
  have hσ : 1 < σ := by dsimp [σ]; linarith [one_div_pos.mpr hlog]
  have hσ2 : σ ≤ 2 := by
    dsimp [σ]
    have := (div_le_one hlog).mpr hlog1
    linarith
  have hsne : (σ:ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.ofReal_re,Complex.one_re] at this
    linarith
  have hζ := hbound (σ:ℂ) (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<σ)]; linarith) hsne
  have hnorm : ‖(σ:ℂ)-1‖ = 1/Real.log X := by
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by dsimp [σ]; positivity : 0<σ-1)]
    dsimp [σ]
    ring
  rw [hnorm] at hζ
  have hζ' : ‖riemannZeta (σ:ℂ)‖ ≤ K*Real.log X := by
    convert hζ using 1; field_simp
  have hz0 : 0 < ‖riemannZeta (σ:ℂ)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hσ)
  have hlogbound := Real.log_le_log hz0 hζ'
  rw [Real.log_mul hK.ne' hlog.ne'] at hlogbound
  have h := dampedPrimeMass_le_log_zeta hσ
  dsimp [σ] at h hlogbound
  linarith
theorem primeCutoff_mass_lower : ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X →
    Real.log (Real.log X)-C ≤ ∑ p ∈ primeCutoff X, (p.val:ℝ)⁻¹ := by
  obtain ⟨C,hC⟩ := ExternalArithmetic.Mertens.sum_prime_div_eq_log_log
  refine ⟨C,?_⟩
  intro X hX
  have h := (abs_le.mp (hC X hX)).1
  rw [primeCutoff_sum (fun p : ℕ => (p:ℝ)⁻¹),prime_filter_Icc_eq_Ioc]
  simp only [one_div] at h
  linarith
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Complex
theorem characterDistance_ge_log_sub_L : ∃ C : ℝ,
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (X : ℝ), max 2 (Real.exp 1) ≤ X → ∀ t : ℝ,
      Real.log (Real.log X) -
        Real.log ‖χ.LFunction ((1+1/Real.log X:ℝ)+(t:ℂ)*I)‖ - C ≤
        PublishedInputs.primeDistanceSquared (characterArithmetic χ) X t := by
  obtain ⟨K,hK⟩ := dampedPrimeMass_log_bound
  obtain ⟨M,hM⟩ := primeCutoff_mass_lower
  let E : ℝ := 1+(Real.log 4+4)/Real.log 2
  refine ⟨2*M+2*E+K+primeEulerRemainderConstant,?_⟩
  intro q _ χ X hX t
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hXe : Real.exp 1 ≤ X := (le_max_right _ _).trans hX
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hs : 1 < 1+1/Real.log X := by linarith [one_div_pos.mpr hlog]
  have hdist := characterDistance_damped_lower χ X t hs
  have hmass := hM X hX2
  have hdamp := primeCutoff_log_scale_damping hX2
  have htotal := hK X hXe
  have hsC : 1 < (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I).re := by simpa using hs
  have hlinear := (abs_le.mp (primeCharacterLinearSum_re_error χ hsC)).2
  dsimp [E]
  linarith
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Complex Filter Finset PublishedInputs
open scoped Topology
theorem principalDistance_eq_cosine (X t : ℝ) :
    primeDistanceSquared (characterArithmetic (1 : DirichletCharacter ℂ 1)) X t =
      ∑ p ∈ (Icc 2 ⌊X⌋₊).filter Nat.Prime,
        (1 - Real.cos (t * Real.log (p : ℝ))) / (p : ℝ) := by
  unfold primeDistanceSquared
  apply sum_congr rfl
  intro p hp
  rw [characterArithmetic_prime _ (mem_filter.mp hp).2]
  have hc : (1 : DirichletCharacter ℂ 1) (p : ZMod 1) = 1 := by
    rw [show (p : ZMod 1) = 1 from Subsingleton.elim _ _]; exact map_one _
  simp only [hc, one_mul, Complex.exp_re, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
    neg_zero, add_zero, Real.exp_zero, Real.cos_neg]
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Complex Filter Finset
open scoped Topology
theorem zeta_uniform_sublog_polynomial (A : ℝ) (hA : 1 ≤ A) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, 1 ≤ |t| → |t| ≤ X^A →
      ‖riemannZeta (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖ ≤ η*Real.log X := by
  let B : ℝ := 2+2*A/η
  have hA0 : 0 < A := by linarith
  have hB : 2 ≤ B := by dsimp [B]; linarith [div_pos (mul_pos (by norm_num : (0:ℝ)<2) hA0) hη]
  have hB0 : 0 < B := by linarith
  have hcoef : 1/B ≤ η/(2*A) := by
    apply (div_le_iff₀ hB0).mpr
    have he : (η/(2*A))*B = η/A+1 := by dsimp [B]; field_simp
    rw [he]
    linarith [div_pos hη hA0]
  obtain ⟨C,hC,hlarge⟩ := zeta_logarithmic_bound hB
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp hlarge
  filter_upwards [zeta_uniform_sublog hη,eventually_ge_atTop (max T₀ (Real.exp 1)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2*C/η))]
    with X hbase hX hXC
  intro t htlo ht
  by_cases hsmall : |t| ≤ 2*X
  · exact hbase t htlo hsmall
  have hXe : Real.exp 1 ≤ X := (le_max_right _ _).trans hX
  have hXT : T₀ ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := (Real.exp_pos 1).trans_le hXe
  have hlog1 : 1 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos 1) hXe
  have hlog0 : 0 < Real.log X := by linarith
  have ht0 : 0 < |t| := by linarith
  have hσ1 : 1 < 1+1/Real.log X := by linarith [one_div_pos.mpr hlog0]
  have hσ2 : 1+1/Real.log X ≤ 2 := by
    have := (div_le_one hlog0).mpr hlog1
    linarith
  have hb := hT₀ |t| (by linarith) t (1+1/Real.log X) rfl hσ1 hσ2
  have hCbound : C ≤ (η/2)*Real.log X := by
    have hh := (div_le_iff₀ hη).mp hXC
    nlinarith
  have hlt : Real.log |t| ≤ A*Real.log X := by
    have hh := Real.log_le_log ht0 ht
    rwa [Real.log_rpow hX0] at hh
  calc
    _ ≤ (1/B)*Real.log |t|+C := hb
    _ ≤ (1/B)*(A*Real.log X)+C := add_le_add (mul_le_mul_of_nonneg_left hlt (by positivity)) le_rfl
    _ ≤ (η/(2*A))*(A*Real.log X)+(η/2)*Real.log X := add_le_add (mul_le_mul_of_nonneg_right hcoef (by positivity)) hCbound
    _ = _ := by field_simp; ring
theorem prime_cosine_defect_polynomial (A : ℝ) (hA : 1 ≤ A) (R : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, 1 ≤ |t| → |t| ≤ X^A →
      R ≤ ∑ p ∈ (Icc 2 ⌊X⌋₊).filter Nat.Prime,
        (1-Real.cos (t*Real.log (p:ℝ)))/(p:ℝ) := by
  obtain ⟨C,hC⟩ := characterDistance_ge_log_sub_L
  let η := Real.exp (-(R+C+1))
  filter_upwards [zeta_uniform_sublog_polynomial A hA (Real.exp_pos (-(R+C+1))),
    eventually_ge_atTop (max 2 (Real.exp 1))] with X hbound hX
  intro t htlo ht
  have hXe : Real.exp 1 ≤ X := (le_max_right _ _).trans hX
  have hlog1 : 1 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos 1) hXe
  have hlog : 0 < Real.log X := by linarith
  have hs : 1 < (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I).re := by
    simp only [add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,mul_zero,sub_zero,zero_mul,add_zero]
    linarith [one_div_pos.mpr hlog]
  have hn : 0 < ‖riemannZeta (((1+1/Real.log X:ℝ):ℂ)+(t:ℂ)*I)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hs)
  have hl := Real.log_le_log hn (hbound t htlo ht)
  rw [Real.log_mul (Real.exp_pos _).ne' hlog.ne',Real.log_exp] at hl
  have hd := hC 1 (1 : DirichletCharacter ℂ 1) X hX t
  rw [DirichletCharacter.LFunction_modOne_eq,principalDistance_eq_cosine] at hd
  linarith
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter PublishedInputs
open scoped Topology
theorem prime_agreement_distance_polynomial {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (P : Finset ℕ) (A : ℝ) (hA : 1 ≤ A) (R : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ f : ArithmeticFunction ℂ,
      (∀ n, ‖f n‖ ≤ 1) →
      (∀ p : ℕ, p.Prime → p ∉ P → (p:ℝ) ≤ X^c → f p = 1) →
      ∀ t : ℝ, 1 ≤ |t| → |t| ≤ X^A → R ≤ primeDistanceSquared f X t := by
  let M : ℝ := -Real.log c+1+∑ p ∈ P, 1/(p:ℝ)
  have htail := (largePrimeSet_reciprocal_tendsto primeReciprocalMertensInput hc hc1).eventually
    (eventually_le_nhds (lt_add_one (-Real.log c)))
  filter_upwards [prime_cosine_defect_polynomial A hA (R+2*M),htail]
    with X hX htailX
  intro f hf heq t htlo ht
  let g := characterArithmetic (1 : DirichletCharacter ℂ 1)
  have hg : ∀ n, ‖g n‖ ≤ 1 := characterArithmetic_norm_le_one _
  have hgp (p : ℕ) (hp : p.Prime) : g p = 1 := by
    dsimp [g]
    rw [characterArithmetic_prime _ hp,
      show (p:ZMod 1) = 1 from Subsingleton.elim _ _]
    exact map_one _
  have hh := primeDistanceSquared_lower_of_agree f g hf hg P X (X^c) t (by
    intro p hp hpP hpX
    rw [heq p hp hpP hpX,hgp p hp])
  have hd := hX t htlo ht
  rw [← principalDistance_eq_cosine] at hd
  change R+2*M ≤ primeDistanceSquared g X t at hd
  dsimp only [M] at hd
  linarith
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations PublishedInputs
open scoped Topology
theorem high_frequency_count_window {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (E : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ (N : ℕ) (a : ℝ), 1 ≤ a → K ≤ ⌊(N:ℝ)/a⌋₊ →
      ∀ f : ArithmeticFunction ℂ, f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      (∀ p : ℕ, p.Prime → p ∉ E → (p:ℝ) ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ)^c → f p = 1) →
      ∀ Q P : Finset ℕ, (∀ p ∈ Q, p.Prime) → (∀ p ∈ P, p.Prime) →
      ∀ t : ℝ, 2*(Real.log (⌊(2*N:ℝ)/a⌋₊:ℝ))^8 ≤ |t| →
        |t| ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ)^2 →
        ‖mrtCofactorPolynomial P (mrtMissingCoefficient f Q) N a t‖ ≤ ε := by
  obtain ⟨C,D,X₀,hC,_,hbound⟩ := halasz_local_count_window
  have hMsmall : ∀ᶠ M : ℝ in atTop, C*distanceError M < ε/2 := (tendsto_distanceError.const_mul C).eventually
    (eventually_lt_nhds (by simpa using (show 0 < ε/2 by positivity)))
  obtain ⟨M,hM,hMsmall⟩ := ((eventually_ge_atTop (0:ℝ)).and hMsmall).exists
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have herr : Tendsto (fun n : ℕ => C*(Real.log (Real.log (n:ℝ))/Real.log n))
      atTop (𝓝 0) := by
    have hh := (log_power_div_power_tendsto_zero 1 (by norm_num : (0:ℝ)<1)).comp hlog
    simpa only [Function.comp_def,Real.rpow_one,mul_zero] using hh.const_mul C
  have hheight : ∀ᶠ n : ℕ in atTop, (Real.log n)^8 ≤ (n:ℝ) := by
    have hh := ((log_power_div_power_tendsto_zero 8 (by norm_num : (0:ℝ)<1)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1))
    filter_upwards [hh,eventually_ge_atTop 1] with n hn hn1
    simp only [Function.comp_def,Real.rpow_one,Real.rpow_ofNat] at hn
    exact (div_le_one (by exact_mod_cast (show 0<n by omega))).mp hn
  have hevent := (tendsto_natCast_atTop_atTop.eventually
    (prime_agreement_distance_polynomial hc hc1 E 3 (by norm_num) (2*M+D))).and
    ((herr.eventually (eventually_lt_nhds (show 0<ε/2 by positivity))).and
    ((hlog.eventually (eventually_ge_atTop 1)).and hheight))
  obtain ⟨K₀,hK₀⟩ := eventually_atTop.mp hevent
  let K := max K₀ (max ⌈X₀⌉₊ 3)
  refine ⟨K,by dsimp [K]; omega,?_⟩
  intro N a ha hm f hf hfb heq Q P hQ hP t htlo hthi
  let m := ⌊(N:ℝ)/a⌋₊
  let n := ⌊(2*N:ℝ)/a⌋₊
  have hm3 : 3 ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have ha0 : 0 < a := by linarith
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hx : 2 ≤ (N:ℝ)/a := hm2.trans (Nat.floor_le (by positivity))
  obtain ⟨_,hmn,_⟩ := mrt_cofactor_window_ratio N ha0 hx
  change m ≤ n at hmn
  have hnK : K₀ ≤ n := (le_max_left _ _).trans (hm.trans hmn)
  obtain ⟨hdis,herrn,hlogn,hheightn⟩ := hK₀ n hnK
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hm3.trans hmn
  have hmX : X₀ ≤ (m:ℝ) := (Nat.le_ceil X₀).trans (by
    exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hm))
  have hdist : ∀ v : ℝ, |v-t| ≤ (Real.log (n:ℝ))^8 →
      2*M+D ≤ squaredDistance f (mrtArchimedeanTwist v) n := by
    intro v hv
    have hl8 : 1 ≤ (Real.log (n:ℝ))^8 := one_le_pow₀ hlogn
    have htri : |t| ≤ |v-t|+|v| := by
      calc
        _ = |(t-v)+v| := by congr 1; ring
        _ ≤ |t-v|+|v| := abs_add_le _ _
        _ = _ := by rw [abs_sub_comm]
    have hvlo : 1 ≤ |v| := by dsimp [n] at hv hl8; linarith
    have hvhi : |v| ≤ (n:ℝ)^(3:ℝ) := by
      have htri' : |v| ≤ |v-t|+|t| := by
        calc
          _ = |(v-t)+t| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      rw [Real.rpow_ofNat]
      change |t| ≤ (n:ℝ)^2 at hthi
      nlinarith
    rw [halasz_distance_eq]
    exact hdis f hfb heq v hvlo hvhi
  have hb := hbound N a ha hmX f hf.1
    (fun x y _ _ hxy => hf.2 hxy) (fun n _ => hfb n) Q P hQ hP t M hM hdist
  apply hb.trans
  dsimp only [distanceError] at hMsmall
  change C*(Real.log (Real.log (n:ℝ))/Real.log n) < ε/2 at herrn
  change _ ≤ C*((M+1)*Real.exp (-M)+Real.log (Real.log (n:ℝ))/Real.log n) at hb
  linarith
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology
theorem finite_weight_count_window_logarithmic {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime) {ε : ℝ} (hε : 0 < ε) : ∃ T : ℝ, ∃ K : ℕ, 0 < T ∧ 2 ≤ K ∧
    ∀ (N : ℕ) (a : ℝ), 1 ≤ a → K ≤ ⌊(N:ℝ)/a⌋₊ →
      ∀ f : ArithmeticFunction ℂ, f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      (∀ p k : ℕ, p.Prime → (p:ℝ) ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ)^c →
        p^k ≤ ⌊(2*N:ℝ)/a⌋₊ → f (p^k) = 1) →
      (∀ D ∈ E.powerset, ∀ n : ℕ, 0 < n → f ((∏ p ∈ D,p)*n) = f n) →
      ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ (⌊(2*N:ℝ)/a⌋₊:ℝ)^c < (p:ℝ) ∧
        (p:ℝ) ≤ (⌊(N:ℝ)/a⌋₊:ℝ)) → Disjoint E P →
      ∀ w : ℕ → ℝ, (∀ p ∈ E, 0 ≤ w p ∧ w p ≤ 1) →
      ∀ t : ℝ, T ≤ |t| → |t| ≤ 3*(Real.log (⌊(N:ℝ)/a⌋₊:ℝ))^8 →
        ‖mrtCofactorPolynomial P (finiteWeightedCoefficient f E w) N a t‖ ≤ ε := by
  obtain ⟨T,hT,hprefix⟩ := finite_weight_count_prefix hc hc1 E hE (show 0<ε/5 by positivity)
  obtain ⟨K,hK⟩ := eventually_atTop.mp hprefix
  refine ⟨T,max K 2,hT,le_max_right _ _,?_⟩
  intro N a ha hm f hf hfb hsmall hinv P hP hdis w hw t htlo hthi
  let m := ⌊(N:ℝ)/a⌋₊
  let n := ⌊(2*N:ℝ)/a⌋₊
  have hm2 : 2 ≤ m := (le_max_right _ _).trans hm
  have hmr : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm2r : (2:ℝ) ≤ m := by exact_mod_cast hm2
  have hx : 2 ≤ (N:ℝ)/a := hm2r.trans (Nat.floor_le (by positivity))
  have hb := mrt_cofactor_bound_of_prefix P (finiteWeightedCoefficient f E w) N ha hx t (A := ε/5) (by positivity) (by
    intro k hk
    change k ∈ Icc m n at hk
    obtain ⟨hmk,hkn⟩ := mem_Icc.mp hk
    have hkr : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hkN : K ≤ k := (le_max_left _ _).trans (hm.trans hmk)
    have hknr : (k:ℝ) ≤ n := by exact_mod_cast hkn
    have hsmallk : ∀ p j : ℕ, p.Prime → (p:ℝ) ≤ (k:ℝ)^c → p^j ≤ k → f (p^j) = 1 := by
      intro p j hp hpc hpj
      exact hsmall p j hp (hpc.trans (Real.rpow_le_rpow hkr.le hknr hc.le)) (hpj.trans hkn)
    have hPk : ∀ p ∈ P, p.Prime ∧ (k:ℝ)^c < (p:ℝ)  := by
      intro p hp
      refine ⟨(hP p hp).1,?_⟩
      · exact (Real.rpow_le_rpow hkr.le hknr hc.le).trans_lt (hP p hp).2.1
    have hlogm : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
    have hlogk : Real.log (m:ℝ) ≤ Real.log (k:ℝ) :=
      Real.log_le_log hmr (by exact_mod_cast hmk)
    have htk : |t| ≤ 3*(Real.log (k:ℝ))^8 := hthi.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogm hlogk 8) (by norm_num))
    have hh := (div_le_iff₀ hkr).mp (hK k hkN f hf hfb hsmallk hinv P hPk hdis w hw t htlo htk)
    simpa only [halaszPowerPhase_eq_conj_twist,finiteWeightedCoefficient,ArithmeticFunction.coe_mk] using hh)
  exact hb.trans_eq (by ring)
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology
theorem finite_weight_cofactor_logarithmic_overlap : ∃ K : ℕ, 2 ≤ K ∧
    ∀ m : ℕ, K ≤ m → ∀ n : ℕ, m ≤ n → n ≤ 3*m →
      2*(Real.log (n:ℝ))^8 ≤ 3*(Real.log (m:ℝ))^8 := by
  have hh := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (31*Real.log 3))
  obtain ⟨K,hK⟩ := eventually_atTop.mp hh
  refine ⟨max K 2,le_max_right _ _,?_⟩
  intro m hm n hmn hn
  have hm2 : 2 ≤ m := (le_max_right _ _).trans hm
  have hmr : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hnr : 0 < (n:ℝ) := hmr.trans_le (by exact_mod_cast hmn)
  have hlogm : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have hlm := hK m ((le_max_left _ _).trans hm)
  change 31 * Real.log 3 ≤ Real.log (m:ℝ) at hlm
  have hln : Real.log (n:ℝ) ≤ (32/31:ℝ)*Real.log m := by
    have hs : (n:ℝ) ≤ 3*(m:ℝ) := by exact_mod_cast hn
    have hb := Real.log_le_log hnr hs
    rw [Real.log_mul (by norm_num : (3:ℝ)≠0) hmr.ne'] at hb
    linarith
  have hlogn : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hp := pow_le_pow_left₀ hlogn hln 8
  rw [mul_pow] at hp
  have he : 2*(32/31:ℝ)^8 ≤ 3 := by norm_num
  nlinarith [pow_nonneg hlogm 8]
theorem finite_weight_count_window_away_zero {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (E : Finset ℕ) (hE : ∀ p ∈ E, p.Prime) {ε : ℝ} (hε : 0 < ε) : ∃ T : ℝ, ∃ K : ℕ, 0 < T ∧ 2 ≤ K ∧
    ∀ (N : ℕ) (a : ℝ), 1 ≤ a → K ≤ ⌊(N:ℝ)/a⌋₊ →
      ∀ f : ArithmeticFunction ℂ, f.IsMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
      (∀ p k : ℕ, p.Prime → (p:ℝ) ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ)^c →
        p^k ≤ ⌊(2*N:ℝ)/a⌋₊ → f (p^k) = 1) →
      (∀ D ∈ E.powerset, ∀ n : ℕ, 0 < n → f ((∏ p ∈ D,p)*n) = f n) →
      ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ (⌊(2*N:ℝ)/a⌋₊:ℝ)^c < (p:ℝ) ∧
        (p:ℝ) ≤ (⌊(N:ℝ)/a⌋₊:ℝ)) → Disjoint E P →
      ∀ w : ℕ → ℝ, (∀ p ∈ E, 0 ≤ w p ∧ w p ≤ 1) →
      ∀ t : ℝ, T ≤ |t| → |t| ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ)^2 →
        ‖mrtCofactorPolynomial P (finiteWeightedCoefficient f E w) N a t‖ ≤ ε := by
  obtain ⟨T,K₁,hT,hK₁,hsmall⟩ := finite_weight_count_window_logarithmic hc hc1 E hE hε
  obtain ⟨K₂,_,hlarge⟩ := high_frequency_count_window hc hc1 E hε
  obtain ⟨K₃,_,hoverlap⟩ := finite_weight_cofactor_logarithmic_overlap
  refine ⟨T,max K₁ (max K₂ K₃),hT,hK₁.trans (le_max_left _ _),?_⟩
  intro N a ha hm f hf hfb hlocal hinv P hP hdis w hw t htlo hthi
  let m := ⌊(N:ℝ)/a⌋₊
  let n := ⌊(2*N:ℝ)/a⌋₊
  have hm₁ : K₁ ≤ m := (le_max_left _ _).trans hm
  have hm₂ : K₂ ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hm₃ : K₃ ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  by_cases ht : |t| ≤ 3*(Real.log (m:ℝ))^8
  · exact hsmall N a ha hm₁ f hf hfb hlocal hinv P hP hdis w hw t htlo ht
  have hm2 : 2 ≤ m := hK₁.trans hm₁
  have hm2r : (2:ℝ) ≤ m := by exact_mod_cast hm2
  have hx : 2 ≤ (N:ℝ)/a := hm2r.trans (Nat.floor_le (by positivity))
  obtain ⟨_,hmn,hnm⟩ := mrt_cofactor_window_ratio N (by linarith : 0 < a) hx
  change m ≤ n at hmn
  change n ≤ 3*m at hnm
  have ho := hoverlap m hm₃ n hmn hnm
  have hlo : 2*(Real.log (n:ℝ))^8 ≤ |t| := ho.trans (le_of_not_ge ht)
  have heq : ∀ p : ℕ, p.Prime → p ∉ E → (p:ℝ) ≤ (n:ℝ)^c → finiteWeightedCoefficient f E w p = 1 := by
    intro p hp hpE hpc
    rw [finiteWeightedCoefficient_prime_outside hE w hp hpE]
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hpn : (p:ℝ) ≤ n := hpc.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 hc1)
    have hpcast : p ≤ n := by exact_mod_cast hpn
    have hpow : p^1 ≤ ⌊(2*N:ℝ)/a⌋₊ := by
      simpa only [pow_one] using hpcast
    have hh := hlocal p 1 hp (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hpc)
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hpow)
    simpa only [pow_one] using hh
  have hb := hlarge N a ha hm₂ (finiteWeightedCoefficient f E w)
    (finiteWeightedCoefficient_multiplicative f hf hE w)
    (finiteWeightedCoefficient_norm f hfb hw) heq ∅ P (by simp) (fun p hp => (hP p hp).1) t hlo hthi
  have he : mrtMissingCoefficient (finiteWeightedCoefficient f E w) ∅ =
      (finiteWeightedCoefficient f E w : ℕ → ℂ) := by
    funext n
    simp [mrtMissingCoefficient,mrtPrimeMask,mrtPrimeAvoids]
  rwa [he] at hb
end JointDickman
end OAI
end
