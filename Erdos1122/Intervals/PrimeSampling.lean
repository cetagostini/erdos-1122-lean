/-
Apache-2.0 (see ../../LICENSES/Apache-2.0.txt). Adapted for Lean 4.37.1 from
CGandGameEngineLearner/goldbach-proofs@99902c2bc14b6f097f42b8fc63f0ecc4a78bc697,
lean/Conjectures/Erdos/P1201.lean by kingsznhone, lines 25579–25716, 25907–26667.
Extracted sections, module boundaries and local API repairs for Erdős #1122.

Adapted under Apache-2.0 from OpenAI math revision
3344da59991ed94f9ba711217b29c1d760badfa6,
PrimeNumberTheoremAnd MertensClassical, and Chojecki 2026.
-/
module

public import Erdos1122.Intervals.Brun
public import Erdos1122.Intervals.MellinSieve

@[expose] public section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open scoped Topology

section
namespace OAI
namespace JointDickman
open Finset
open scoped Classical ComplexConjugate
theorem primeDivisorEvents_subset_iff {P D : Finset ℕ}
    (hD : D ⊆ P) (hprime : ∀ p ∈ D, p.Prime) (n : ℕ) :
    D ⊆ primeDivisorEvents P n ↔ (∏ p ∈ D, p) ∣ n := by
  rw [primeProduct_dvd_iff D hprime]
  constructor
  · intro h p hp
    exact (mem_filter.mp (h hp)).2
  · intro h p hp
    exact mem_filter.mpr ⟨hD hp, h p hp⟩
noncomputable def mellinSieveDiscreteKernel (K d : ℕ) (N t : ℝ) : ℂ :=
  mellinSampleKernel ((Icc 1 K).filter (fun n => d ∣ n)) (fun n => mellinSieveWeight N n) t
noncomputable def mellinSieveSquareWeight (N : ℝ) (S : Finset ℝ) (b : ℝ → ℂ) (n : ℕ) : ℝ :=
  mellinSieveWeight N n * ‖∑ t ∈ S, b t *
    Complex.exp (((-Real.log (n : ℝ)*t : ℝ) : ℂ)*Complex.I)‖^2
theorem mellinSieveSquareWeight_nonneg {N : ℝ} (hN : 0 ≤ N)
    (S : Finset ℝ) (b : ℝ → ℂ) (n : ℕ) : 0 ≤ mellinSieveSquareWeight N S b n := by
  exact mul_nonneg (mellinSieveWeight_nonneg hN (Nat.cast_nonneg n)) (sq_nonneg _)
theorem mellinSieveMain_div (N : ℝ) (S : Finset ℝ) (b : ℝ → ℂ) (d : ℕ) :
    mellinSieveMain N S b / d = ∑ t ∈ S, ∑ u ∈ S,
      ((b t*conj (b u))*(mellinSieveMainKernel N (t-u)/(d : ℂ))).re := by
  rw [mellinSieveMain_eq, sum_div]
  apply sum_congr rfl
  intro t _
  rw [sum_div]
  apply sum_congr rfl
  intro u _
  rw [← mul_div_assoc]
  simp only [div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
theorem mellin_sieve_remainder_bound {P D : Finset ℕ}
    (hD : D ⊆ P) (hprime : ∀ p ∈ D, p.Prime)
    (K : ℕ) (N : ℝ) (S : Finset ℝ) (b : ℝ → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hkernel : ∀ t ∈ S, ∀ u ∈ S,
      ‖mellinSieveDiscreteKernel K (∏ p ∈ D, p) N (t-u) -
        mellinSieveMainKernel N (t-u)/((∏ p ∈ D, p : ℕ) : ℂ)‖ ≤ δ) :
    |sieveRemainder (fun n : Icc 1 K => primeDivisorEvents P n)
      (fun n => mellinSieveSquareWeight N S b n) (mellinSieveMain N S b)
      (fun p => 1/(p : ℝ)) D| ≤ δ*S.card*∑ t ∈ S, ‖b t‖^2 := by
  have hcond (n : Icc 1 K) := primeDivisorEvents_subset_iff hD hprime n
  have hi : sieveIntersection (fun n : Icc 1 K => primeDivisorEvents P n)
      (fun n => mellinSieveSquareWeight N S b n) D =
      ∑ n ∈ (Icc 1 K).filter (fun n => (∏ p ∈ D, p) ∣ n), mellinSieveSquareWeight N S b n := by
    unfold sieveIntersection
    simp_rw [hcond]
    rw [(Icc 1 K).sum_coe_sort (fun n : ℕ => if (∏ p ∈ D, p) ∣ n then
      mellinSieveSquareWeight N S b n else 0), sum_filter]
  have hp : (∏ p ∈ D, 1/(p : ℝ)) = 1/((∏ p ∈ D, p : ℕ) : ℝ) := by
    rw [prod_div_distrib]
    simp
  unfold sieveRemainder
  rw [hi, hp, mul_one_div, mellinSieveMain_div]
  rw [show (∑ n ∈ (Icc 1 K).filter (fun n => (∏ p ∈ D, p) ∣ n),
      mellinSieveSquareWeight N S b n) = ∑ t ∈ S, ∑ u ∈ S,
      ((b t*conj (b u))*mellinSieveDiscreteKernel K (∏ p ∈ D, p) N (t-u)).re from
    mellin_weighted_dual_identity _ S (fun n => mellinSieveWeight N n) b]
  exact mellin_quadratic_kernel_error S b _ _ hδ hkernel
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset MeasureTheory
theorem sum_grid_eq_filter {E : Type*} [AddCommMonoid E] (f : ℕ → E)
    (K d : ℕ) (hd : 0 < d) :
    (∑ m ∈ range (K/d), f (d*(m+1))) =
      ∑ n ∈ (Icc 1 K).filter (fun n => d ∣ n), f n := by
  rw [riemann_sum_range_succ_eq_Icc (fun m => f (d*m))]
  apply sum_bij (fun m _ => d*m)
  · intro m hm
    obtain ⟨hm1, hmK⟩ := mem_Icc.mp hm
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by nlinarith, ?_⟩, dvd_mul_right _ _⟩
    have hh := (Nat.le_div_iff_mul_le hd).mp hmK
    simpa only [Nat.mul_comm] using hh
  · intro m hm n hn he
    exact Nat.eq_of_mul_eq_mul_left hd he
  · intro n hn
    obtain ⟨hnK, hdn⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnK⟩ := mem_Icc.mp hnK
    have he : d*(n/d) = n := Nat.mul_div_cancel' hdn
    refine ⟨n/d, mem_Icc.mpr ⟨?_, Nat.div_le_div_right hnK⟩, he⟩
    have hdle := Nat.le_of_dvd (by omega : 0 < n) hdn
    exact Nat.div_pos hdle hd
  · intro m hm
    rfl
theorem mellinSieve_grid_riemann {N d : ℝ} (hN : 0 < N) (hd : 0 < d)
    (M : ℕ) (t : ℝ) :
    ‖(∑ m ∈ range M, mellinSieveFunction N t (d*(m+1))) -
      (d⁻¹ : ℂ)*(∫ x in (0:ℝ)..d*M, mellinSieveFunction N t x)‖ ≤
        (M:ℝ)*d*((3+|t|)/N) := by
  have hh := lipschitz_riemann_sum_error
    (fun x => mellinSieveFunction N t (d*x)) M
    (L := d*((3+|t|)/N)) (by positivity) (by
      intro x hx y hy
      have hb := mellinSieveFunction_sub hN (mul_nonneg hd.le hx.1)
        (mul_nonneg hd.le hy.1) t
      rw [← mul_sub, abs_mul, abs_of_pos hd] at hb
      exact hb.trans_eq (by ring))
  rw [intervalIntegral.integral_comp_mul_left (f := mellinSieveFunction N t) hd.ne', mul_zero,
    Complex.real_smul] at hh
  simpa only [mul_assoc, Complex.ofReal_inv] using hh
theorem mellinSieve_grid_error {N : ℝ} (hN : 0 < N) (K d : ℕ) (hd : 0 < d)
    (hB : N ≤ (d:ℝ)*(K/d:ℕ)) (t : ℝ) :
    ‖mellinSieveDiscreteKernel K d N t-mellinSieveMainKernel N t/(d:ℂ)‖ ≤
      (K/d:ℕ)*(d:ℝ)*((3+|t|)/N) + N^3/((d:ℝ)*2*((d:ℝ)*(K/d:ℕ))^2) := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have he : mellinSieveDiscreteKernel K d N t =
      ∑ m ∈ range (K/d), mellinSieveFunction N t ((d:ℝ)*(m+1)) := by
    unfold mellinSieveDiscreteKernel mellinSampleKernel
    change (∑ n ∈ (Icc 1 K).filter (fun n => d ∣ n), mellinSieveFunction N t n) = _
    rw [← sum_grid_eq_filter (fun n => mellinSieveFunction N t n) K d hd]
    apply sum_congr rfl
    intro m hm
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [he]
  have hg := mellinSieve_grid_riemann hN hdR (K/d) t
  have ht := mellinSieveFunction_integral_error hN hB t
  let I : ℂ := ∫ x in (0:ℝ)..(d:ℝ)*(K/d:ℕ), mellinSieveFunction N t x
  calc
    _ ≤ ‖(∑ m ∈ range (K/d), mellinSieveFunction N t ((d:ℝ)*(m+1))) - (d:ℂ)⁻¹*I‖ +
        ‖(d:ℂ)⁻¹*I-mellinSieveMainKernel N t/(d:ℂ)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (K/d:ℕ)*(d:ℝ)*((3+|t|)/N) + N^3/((d:ℝ)*2*((d:ℝ)*(K/d:ℕ))^2) := by
      apply add_le_add hg
      rw [div_eq_mul_inv, mul_comm (mellinSieveMainKernel N t), ← mul_sub,
        norm_mul, norm_inv, Complex.norm_natCast]
      have hh := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hdR.le)
      exact hh.trans_eq (by ring)
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem mellin_profile_high_blocks (B : ℝ) (hB : 1/2 ≤ B) :
    ∃ A δ V : ℝ, 0 < A ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (N d t : ℝ) (Z K J : ℕ), 0 < d → d ≤ N → 0 < Z → V ≤ Z →
        K ≤ 2^J*Z → ((2^J*Z:ℕ):ℝ)^(1/2:ℝ) ≤ |t/(2*Real.pi)| →
        |t/(2*Real.pi)| ≤ (Z:ℝ)^B →
        ‖∑ n ∈ Ioc Z K, mellinSieveFunction N t (d*n)‖ ≤
          (J:ℝ)*A*(N/d)^(1-δ) := by
  obtain ⟨A,δ,hA,hδ,hδ1,hbound⟩ := mellin_dilated_profile_block_uniform B hB
  obtain ⟨V,hV⟩ := eventually_atTop.mp hbound
  refine ⟨A,δ,V,hA,hδ,hδ1,?_⟩
  intro N d t Z K J hd hdN hZ hVZ hK hlo hhi
  have hblocks := sum_dyadic_blocks (Ioc Z K)
    (fun n => mellinSieveFunction N t (d*n)) Z J (by
      intro n hn
      exact ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans hK⟩)
  rw [hblocks]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ range J, A*(N/d)^(1-δ) := by
      apply sum_le_sum
      intro j hj
      have hjJ : j ≤ J := (mem_range.mp hj).le
      have hZU : Z ≤ 2^j*Z := by
        simpa only [one_mul] using Nat.mul_le_mul_right Z (Nat.one_le_pow j 2 (by norm_num))
      have hUU : 2^j*Z ≤ 2^J*Z := Nat.mul_le_mul_right Z
        (Nat.pow_le_pow_right (by norm_num) hjJ)
      have he : ((Ioc Z K).filter (fun n => 2^j*Z < n ∧ n ≤ 2^(j+1)*Z)) =
          Icc (2^j*Z+1) (min K (2^(j+1)*Z)) := by
        ext n
        simp only [mem_filter, mem_Ioc, mem_Icc, le_min_iff]
        omega
      rw [he]
      have hcast := sum_nat_Icc_int_cast (fun n : ℤ => mellinSieveFunction N t (d*n))
        (2^j*Z+1) (min K (2^(j+1)*Z))
      simp only [Int.cast_natCast] at hcast
      rw [hcast]
      apply hV ((2^j*Z:ℕ):ℝ) (hVZ.trans (by exact_mod_cast hZU)) N d t _ _ hd hdN
      · exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hUU) (by norm_num)).trans hlo
      · exact hhi.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hZU) (by linarith))
      · push_cast
        linarith
      · have hh : min K (2^(j+1)*Z) ≤ 2*(2^j*Z) := by
          have hm := min_le_right K (2^(j+1)*Z)
          simpa only [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hm
        exact_mod_cast hh
    _ = _ := by simp; ring
theorem mellin_profile_small_sum {N d : ℝ} (hN : 0 < N) (hd : 0 ≤ d)
    (t : ℝ) (M Z : ℕ) (hMZ : M ≤ Z) :
    ‖∑ m ∈ Icc 1 M, mellinSieveFunction N t (d*m)‖ ≤ d*(Z:ℝ)^2/N := by
  have hpoint (m : ℕ) (hm : m ∈ Icc 1 M) :
      ‖mellinSieveFunction N t (d*m)‖ ≤ d*(Z:ℝ)/N := by
    apply (norm_mellinSieveFunction_le hN (mul_nonneg hd (Nat.cast_nonneg m)) t).trans
    apply div_le_div_of_nonneg_right _ hN.le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_Icc.mp hm).2.trans hMZ) hd
  calc
    _ ≤ ∑ m ∈ Icc 1 M, ‖mellinSieveFunction N t (d*m)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Icc 1 M, d*(Z:ℝ)/N := sum_le_sum hpoint
    _ = (M:ℝ)*(d*(Z:ℝ)/N) := by simp
    _ ≤ (Z:ℝ)*(d*(Z:ℝ)/N) := mul_le_mul_of_nonneg_right (by exact_mod_cast hMZ) (by positivity)
    _ = _ := by ring
theorem mellinSieveDiscreteKernel_grid (N t : ℝ) (K d : ℕ) (hd : 0 < d) :
    mellinSieveDiscreteKernel K d N t =
      ∑ m ∈ Icc 1 (K/d), mellinSieveFunction N t ((d:ℝ)*m) := by
  unfold mellinSieveDiscreteKernel mellinSampleKernel
  change (∑ n ∈ (Icc 1 K).filter (fun n => d ∣ n), mellinSieveFunction N t n) = _
  rw [← sum_grid_eq_filter (fun n => mellinSieveFunction N t n) K d hd,
    riemann_sum_range_succ_eq_Icc (fun m => mellinSieveFunction N t ((d*m:ℕ):ℝ))]
  apply sum_congr rfl
  intro m hm
  simp only [Nat.cast_mul]
theorem mellinSieve_high_error (B : ℝ) (hB : 1/2 ≤ B) :
    ∃ A δ V : ℝ, 0 < A ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (N t : ℝ) (d K Z J : ℕ), 0 < d → (d:ℝ) ≤ N → 0 < Z → V ≤ Z →
        K/d ≤ 2^J*Z → ((2^J*Z:ℕ):ℝ)^(1/2:ℝ) ≤ |t/(2*Real.pi)| →
        |t/(2*Real.pi)| ≤ (Z:ℝ)^B →
        ‖mellinSieveDiscreteKernel K d N t-mellinSieveMainKernel N t/(d:ℂ)‖ ≤
          (d:ℝ)*(Z:ℝ)^2/N + (J:ℝ)*A*(N/d)^(1-δ) + 4*N/((d:ℝ)*(4+t^2)) := by
  obtain ⟨A,δ,V,hA,hδ,hδ1,hbound⟩ := mellin_profile_high_blocks B hB
  refine ⟨A,δ,V,hA,hδ,hδ1,?_⟩
  intro N t d K Z J hd hdN hZ hV hK hlo hhi
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hN : 0 < N := hdR.trans_le hdN
  have hb := hbound N d t Z (K/d) J hdR hdN hZ hV hK hlo hhi
  have he : (∑ m ∈ Icc 1 (K/d), mellinSieveFunction N t ((d:ℝ)*m)) =
      (∑ m ∈ Icc 1 (min Z (K/d)), mellinSieveFunction N t ((d:ℝ)*m)) +
        ∑ m ∈ Ioc Z (K/d), mellinSieveFunction N t ((d:ℝ)*m) := by
    have hu : Icc 1 (K/d) = Icc 1 (min Z (K/d)) ∪ Ioc Z (K/d) := by
      ext m
      simp only [mem_Icc, mem_Ioc, mem_union, le_min_iff]
      omega
    rw [hu, sum_union]
    apply disjoint_left.mpr
    intro m hm hm'
    have := (mem_Icc.mp hm).2
    have := (mem_Ioc.mp hm').1
    omega
  rw [mellinSieveDiscreteKernel_grid N t K d hd, he]
  have hs := mellin_profile_small_sum hN hdR.le t (min Z (K/d)) Z (min_le_left _ _)
  have hm : ‖mellinSieveMainKernel N t/(d:ℂ)‖ = 4*N/((d:ℝ)*(4+t^2)) := by
    rw [norm_div, norm_mellinSieveMainKernel hN.le, Complex.norm_natCast]
    field_simp
  calc
    _ ≤ ‖∑ m ∈ Icc 1 (min Z (K/d)), mellinSieveFunction N t ((d:ℝ)*m)‖ +
        ‖∑ m ∈ Ioc Z (K/d), mellinSieveFunction N t ((d:ℝ)*m)‖ +
          ‖mellinSieveMainKernel N t/(d:ℂ)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by rw [hm]; exact add_le_add (add_le_add hs hb) le_rfl
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
theorem mellinSieve_grid_error_coarse {N : ℝ} (hN : 0 < N) (K d : ℕ) (hd : 0 < d)
    (hNK : N ≤ (K:ℝ)/2) (hdK : (d:ℝ) ≤ (K:ℝ)/2) (t : ℝ) :
    ‖mellinSieveDiscreteKernel K d N t-mellinSieveMainKernel N t/(d:ℂ)‖ ≤
      (K:ℝ)*(3+|t|)/N + 2*N^3/((d:ℝ)*(K:ℝ)^2) := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hK0 : (0:ℝ) < K := by linarith
  let L : ℝ := (d:ℝ)*(K/d:ℕ)
  have hL : (K:ℝ)/2 ≤ L := by
    have hmod : K % d < d := Nat.mod_lt K hd
    have he := Nat.mod_add_div K d
    have heR : (K:ℝ) = ((K % d):ℕ)+(d:ℝ)*(K/d:ℕ) := by exact_mod_cast he.symm
    have hmR : (((K % d):ℕ):ℝ) < d := by exact_mod_cast hmod
    dsimp [L]
    linarith
  have hLK : L ≤ K := by dsimp [L]; exact_mod_cast Nat.mul_div_le K d
  have hL0 : 0 < L := (by linarith : 0 < (K:ℝ)/2).trans_le hL
  have hh := mellinSieve_grid_error hN K d hd (hNK.trans hL) t
  apply hh.trans
  apply add_le_add
  · have ht : 0 ≤ (3+|t|)/N := by positivity
    calc
      _ = L*((3+|t|)/N) := by dsimp [L]; ring
      _ ≤ _ := by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right hLK ht
  · change N^3/((d:ℝ)*2*L^2) ≤ _
    calc
      _ ≤ N^3/((d:ℝ)*2*((K:ℝ)/2)^2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL 2) (by positivity)
      _ = _ := by field_simp
theorem mellinSieve_integer_scale_low (q d : ℕ) (hq : 2 ≤ q) (hd : 0 < d) (hdq : d ≤ q)
    {N t : ℝ} (hNlo : (q:ℝ)^10 ≤ N) (hNhi : N ≤ (q:ℝ)^11)
    (ht : |t| ≤ (q:ℝ)^7) :
    ‖mellinSieveDiscreteKernel (q^12) d N t-mellinSieveMainKernel N t/(d:ℂ)‖ ≤
      6*(q:ℝ)^9 := by
  have hqR : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have hq1 : (1:ℝ) ≤ q := by linarith
  have hN : 0 < N := (pow_pos hq0 10).trans_le hNlo
  have hNK : N ≤ ((q^12:ℕ):ℝ)/2 := by
    push_cast
    apply hNhi.trans
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), pow_succ]
    nlinarith [pow_pos hq0 11]
  have hdK : (d:ℝ) ≤ ((q^12:ℕ):ℝ)/2 := by
    have hdR : (d:ℝ) ≤ q := by exact_mod_cast hdq
    have hp : (q:ℝ)^2 ≤ (q:ℝ)^12 := pow_le_pow_right₀ hq1 (by norm_num)
    push_cast
    linarith [sq_nonneg ((q:ℝ)-2)]
  have hh := mellinSieve_grid_error_coarse hN (q^12) d hd hNK hdK t
  have hfirst : ((q^12:ℕ):ℝ)*(3+|t|)/N ≤ 4*(q:ℝ)^9 := by
    calc
      _ ≤ (q:ℝ)^12*(3+(q:ℝ)^7)/(q:ℝ)^10 := by push_cast; gcongr
      _ = (q:ℝ)^2*(3+(q:ℝ)^7) := by field_simp
      _ ≤ 4*(q:ℝ)^9 := by
        have hp := one_le_pow₀ hq1 (n := 7)
        nlinarith [mul_nonneg (sq_nonneg (q:ℝ)) (sub_nonneg.mpr hp)]
  have hsecond : 2*N^3/((d:ℝ)*((q^12:ℕ):ℝ)^2) ≤ 2*(q:ℝ)^9 := by
    have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
    calc
      _ ≤ 2*((q:ℝ)^11)^3/(1*((q:ℝ)^12)^2) := by push_cast; gcongr
      _ = _ := by field_simp
  exact hh.trans (by linarith)
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
theorem mellin_integer_dyadic_scale (q : ℕ) (hq : 0 < q) :
    q^12 ≤ 2^(Nat.log 2 (q^3)+1)*q^9 ∧
      2^(Nat.log 2 (q^3)+1)*q^9 ≤ 2*q^12 := by
  have hlo := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (q^3)).le
  have hhi := Nat.pow_log_le_self 2 (pow_ne_zero 3 hq.ne')
  constructor
  · convert Nat.mul_le_mul_right (q^9) hlo using 1; ring
  · rw [pow_succ]
    have hh := Nat.mul_le_mul_right (2*q^9) hhi
    convert hh using 1 <;> ring
theorem mellin_integer_frequency_scale (q : ℕ) (hq : 16 ≤ q) {t : ℝ}
    (ht : (q:ℝ)^7 ≤ |t|) :
    (((2^(Nat.log 2 (q^3)+1)*q^9:ℕ):ℝ))^(1/2:ℝ) ≤ |t/(2*Real.pi)| := by
  have hqR : (16:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have hs := (mellin_integer_dyadic_scale q (by omega)).2
  have hsR : (((2^(Nat.log 2 (q^3)+1)*q^9:ℕ):ℝ)) ≤ 2*(q:ℝ)^12 := by exact_mod_cast hs
  have hroot : (((2^(Nat.log 2 (q^3)+1)*q^9:ℕ):ℝ))^(1/2:ℝ) ≤ 2*(q:ℝ)^6 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity)]
    nlinarith [pow_nonneg hq0.le 12]
  apply hroot.trans
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2*Real.pi), le_div_iff₀ (by positivity)]
  have hp : 2*Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
  have h1 : 2*(q:ℝ)^6*(2*Real.pi) ≤ 16*(q:ℝ)^6 := by nlinarith [pow_nonneg hq0.le 6]
  have h2 : 16*(q:ℝ)^6 ≤ (q:ℝ)^7 := by
    calc
      16*(q:ℝ)^6 ≤ (q:ℝ)*(q:ℝ)^6 := mul_le_mul_of_nonneg_right hqR (pow_nonneg hq0.le 6)
      _ = (q:ℝ)^7 := by ring
  exact h1.trans (h2.trans ht)
theorem mellinSieve_integer_scale_uniform (B : ℝ) (hB : 1 ≤ B) :
    ∃ A δ V : ℝ, 0 < A ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (q d : ℕ), 16 ≤ q → 0 < d → d ≤ q → V ≤ (q:ℝ)^9 →
      ∀ (N t : ℝ), (q:ℝ)^10 ≤ N → N ≤ (q:ℝ)^11 → |t| ≤ (q:ℝ)^B →
      ‖mellinSieveDiscreteKernel (q^12) d N t-mellinSieveMainKernel N t/(d:ℂ)‖ ≤
        6*(q:ℝ)^9 + (Nat.log 2 (q^3)+1:ℕ)*A*N^(1-δ) := by
  obtain ⟨A,δ,V,hA,hδ,hδ1,hhigh⟩ := mellinSieve_high_error B (by linarith)
  refine ⟨A,δ,V,hA,hδ,hδ1,?_⟩
  intro q d hq hd hdq hV N t hNlo hNhi ht
  have hqR : (16:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have hq1 : (1:ℝ) ≤ q := by linarith
  have hN : 0 < N := (pow_pos hq0 10).trans_le hNlo
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdR : (d:ℝ) ≤ q := by exact_mod_cast hdq
  have hdN : (d:ℝ) ≤ N := hdR.trans ((le_self_pow₀ hq1 (by norm_num : 10 ≠ 0)).trans hNlo)
  have hrest : 0 ≤ (Nat.log 2 (q^3)+1:ℕ)*A*N^(1-δ) := by positivity
  by_cases htlow : |t| ≤ (q:ℝ)^7
  · exact (mellinSieve_integer_scale_low q d (by omega) hd hdq hNlo hNhi htlow).trans (le_add_of_nonneg_right hrest)
  have htbig : (q:ℝ)^7 ≤ |t| := le_of_not_ge htlow
  have hlo := mellin_integer_frequency_scale q hq htbig
  have hhi : |t/(2*Real.pi)| ≤ (((q^9:ℕ):ℝ))^B := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2*Real.pi)]
    apply (div_le_self (abs_nonneg t) (by linarith [Real.pi_gt_three] : 1 ≤ 2*Real.pi)).trans
    apply ht.trans
    exact Real.rpow_le_rpow hq0.le (by
      simpa only [Nat.cast_pow] using le_self_pow₀ hq1 (by norm_num : 9 ≠ 0)) (by linarith)
  have hk : q^12/d ≤ 2^(Nat.log 2 (q^3)+1)*q^9 :=
    (Nat.div_le_self _ _).trans (mellin_integer_dyadic_scale q (by omega)).1
  have hh := hhigh N t d (q^12) (q^9) (Nat.log 2 (q^3)+1) hd hdN
    (pow_pos (by omega : 0 < q) 9) (by simpa only [Nat.cast_pow] using hV) hk hlo hhi
  have hs : (d:ℝ)*((q^9:ℕ):ℝ)^2/N ≤ (q:ℝ)^9 := by
    calc
      _ ≤ (q:ℝ)*((q:ℝ)^9)^2/(q:ℝ)^10 := by push_cast; gcongr
      _ = _ := by field_simp
  have hm : 4*N/((d:ℝ)*(4+t^2)) ≤ (q:ℝ)^9 := by
    have ht2 : (q:ℝ)^14 ≤ t^2 := by
      have hp := pow_le_pow_left₀ (pow_nonneg hq0.le 7) htbig 2
      simpa only [sq_abs, ← pow_mul] using hp
    have hq3 : (4:ℝ) ≤ (q:ℝ)^3 := by nlinarith [one_le_pow₀ hq1 (n := 2)]
    have hq14 : 4*(q:ℝ)^11 ≤ (q:ℝ)^14 := by
      have hp := mul_le_mul_of_nonneg_left hq3 (pow_nonneg hq0.le 11)
      convert hp using 1 <;> ring
    have hx : 4*N ≤ (d:ℝ)*(4+t^2) := by nlinarith [hNhi, hd1, sq_nonneg t]
    exact ((div_le_one (by positivity)).mpr hx).trans (one_le_pow₀ hq1)
  have hp : (N/(d:ℝ))^(1-δ) ≤ N^(1-δ) :=
    Real.rpow_le_rpow (by positivity) (div_le_self hN.le hd1) (by linarith)
  have hj : (Nat.log 2 (q^3)+1:ℕ)*A*(N/d)^(1-δ) ≤
      (Nat.log 2 (q^3)+1:ℕ)*A*N^(1-δ) := mul_le_mul_of_nonneg_left hp (by positivity)
  exact hh.trans (by linarith [pow_nonneg hq0.le 9])
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
open scoped Classical
theorem mellin_prime_sampling : ∃ C : ℝ, 0 < C ∧
    ∀ (K Z : ℕ) (P Q : Finset ℕ) (N : ℝ) (S : Finset ℝ) (δ : ℝ),
      2 ≤ Z → 0 < N → 0 ≤ δ →
      (∀ p ∈ P, p.Prime ∧ p ≤ Z) →
      Q ⊆ Icc 1 K → (∀ q ∈ Q, q.Prime ∧ Z < q) →
      (∀ q ∈ Q, N ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*N) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|) →
      (∀ D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ Z),
        ∀ t ∈ S, ∀ u ∈ S,
          ‖mellinSieveDiscreteKernel K (∏ p ∈ D, p) N (t-u) -
            mellinSieveMainKernel N (t-u)/((∏ p ∈ D, p : ℕ) : ℂ)‖ ≤ δ) →
      ∀ a : ℕ → ℂ,
      (∑ t ∈ S, ‖mrtExponentialPolynomial Q a (fun n => -Real.log (n : ℝ)) t‖^2) ≤
        8*(32*C*N*(∏ p ∈ P, (1-1/(p : ℝ))) + (Z+1:ℕ)*δ*S.card)*
          ∑ q ∈ Q, ‖a q‖^2 := by
  obtain ⟨C, hC, hsieve⟩ := prime_weighted_sieve
  refine ⟨C, hC, ?_⟩
  intro K Z P Q N S δ hZ hN hδ hP hQ hQprime hQN hsep hkernel a
  have hprod : 0 ≤ ∏ p ∈ P, (1-1/(p : ℝ)) := by
    apply prod_nonneg
    intro p hp
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (hP p hp).1.one_lt.le
    exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ) < p)).mpr hp1)
  have hcost : 0 ≤ 8*(32*C*N*(∏ p ∈ P, (1-1/(p : ℝ))) +
      (Z+1:ℕ)*δ*S.card) := by positivity
  apply mellin_samples_of_dual Q S a hcost
  intro b
  let B : ℝ := ∑ t ∈ S, ‖b t‖^2
  have hB : 0 ≤ B := sum_nonneg (fun _ _ => sq_nonneg _)
  have hR : 0 ≤ δ*S.card*B := by positivity
  have hrem (D : Finset ℕ)
      (hD : D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ Z)) :
      |sieveRemainder (fun n : Icc 1 K => primeDivisorEvents P n)
        (fun n => mellinSieveSquareWeight N S b n) (mellinSieveMain N S b)
        (fun p => 1/(p : ℝ)) D| ≤ δ*S.card*B := by
    have hDP := mem_powerset.mp (mem_filter.mp hD).1
    exact mellin_sieve_remainder_bound hDP (fun p hp => (hP p (hDP hp)).1)
      K N S b hδ (hkernel D hD)
  have hs := hsieve K Z P Q (mellinSieveSquareWeight N S b)
    (mellinSieveMain N S b) (δ*S.card*B) hZ
    (mellinSieveMain_nonneg hN.le S b) hR hP hQ hQprime
    (fun n _ => mellinSieveSquareWeight_nonneg hN.le S b n) hrem
  have hmain := mellinSieveMain_bound hN.le S hsep b
  have hupper : (∑ q ∈ Q, mellinSieveSquareWeight N S b q) ≤
      (32*C*N*(∏ p ∈ P, (1-1/(p : ℝ))) + (Z+1:ℕ)*δ*S.card)*B := by
    apply hs.trans
    calc
      _ ≤ C*(32*N*B)*(∏ p ∈ P, (1-1/(p : ℝ))) + (Z+1:ℕ)*(δ*S.card*B) := by
        apply add_le_add _ le_rfl
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmain hC.le) hprod
      _ = _ := by ring
  have hlower : (1/8:ℝ)*(∑ q ∈ Q, ‖∑ t ∈ S, b t *
      Complex.exp (((-Real.log (q : ℝ)*t : ℝ) : ℂ)*Complex.I)‖^2) ≤
        ∑ q ∈ Q, mellinSieveSquareWeight N S b q := by
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    exact mul_le_mul_of_nonneg_right
      (mellinSieveWeight_interval hN (hQN q hq).1 (hQN q hq).2) (sq_nonneg _)
  have hh := hlower.trans hupper
  change _ ≤ _*B
  nlinarith
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
open scoped Classical
theorem mellin_prime_sampling_arithmetic (B : ℝ) (hB : 1 ≤ B) :
    ∃ C A δ V : ℝ, 0 < C ∧ 0 < A ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (q Z : ℕ) (P Q : Finset ℕ) (N : ℝ) (S : Finset ℝ),
      16 ≤ q → 2 ≤ Z → Z ≤ q → V ≤ (q:ℝ)^9 →
      (q:ℝ)^10 ≤ N → N ≤ (q:ℝ)^11 →
      (∀ p ∈ P, p.Prime ∧ p ≤ Z) →
      (∀ p ∈ Q, p.Prime ∧ Z < p ∧ N ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*N) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|) →
      (∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ (q:ℝ)^B) →
      ∀ a : ℕ → ℂ,
      (∑ t ∈ S, ‖mrtExponentialPolynomial Q a (fun n => -Real.log (n:ℝ)) t‖^2) ≤
        8*(32*C*N*(∏ p ∈ P, (1-1/(p:ℝ))) + (Z+1:ℕ)*
          (6*(q:ℝ)^9 + (Nat.log 2 (q^3)+1:ℕ)*A*N^(1-δ))*S.card)*
            ∑ p ∈ Q, ‖a p‖^2 := by
  obtain ⟨C,hC,hsample⟩ := mellin_prime_sampling
  obtain ⟨A,δ,V,hA,hδ,hδ1,hkernel⟩ := mellinSieve_integer_scale_uniform B hB
  refine ⟨C,A,δ,V,hC,hA,hδ,hδ1,?_⟩
  intro q Z P Q N S hq hZ hZq hV hNl hNu hP hQ hsep hdiam a
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hN : 0 < N := (pow_pos hq0 10).trans_le hNl
  have hQK : Q ⊆ Icc 1 (q^12) := by
    intro p hp
    apply mem_Icc.mpr
    refine ⟨(hQ p hp).1.one_le, ?_⟩
    have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
    have hcut : 2*N ≤ (q:ℝ)^12 := by
      apply (mul_le_mul_of_nonneg_left hNu (by norm_num : (0:ℝ) ≤ 2)).trans
      calc
        2*(q:ℝ)^11 ≤ (q:ℝ)*(q:ℝ)^11 := mul_le_mul_of_nonneg_right hq2 (pow_nonneg hq0.le 11)
        _ = _ := by ring
    exact_mod_cast (hQ p hp).2.2.2.trans hcut
  apply hsample (q^12) Z P Q N S _ hZ hN (by positivity) hP hQK
    (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩)
    (fun p hp => (hQ p hp).2.2) hsep _ a
  intro D hD x hx y hy
  have hDP : D ⊆ P := mem_powerset.mp (mem_filter.mp hD).1
  have hd : 0 < ∏ p ∈ D, p := prod_pos (fun p hp => (hP p (hDP hp)).1.pos)
  have hdq : (∏ p ∈ D, p) ≤ q := (mem_filter.mp hD).2.trans hZq
  exact hkernel q (∏ p ∈ D, p) hq hd hdq hV N (x-y) hNl hNu (hdiam x hx y hy)
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem prime_survival_eventually_le : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ x : ℝ in atTop,
      (∏ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime, (1-1/(p:ℝ))) ≤ C/Real.log x := by
  let C := Real.exp (-Real.eulerMascheroniConstant)+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  have hh := primeProductMertensInput.eventually
    (eventually_lt_nhds (lt_add_one (Real.exp (-Real.eulerMascheroniConstant))))
  filter_upwards [hh, eventually_gt_atTop (1:ℝ)] with x hx hx1
  rw [le_div_iff₀ (Real.log_pos hx1)]
  simpa only [mul_comm] using hx.le
theorem logarithmic_power_decay (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => (Real.log x)^k*x^(-a)) atTop (𝓝 0) := by
  have hh := (isLittleO_log_rpow_rpow_atTop (k:ℝ) ha).tendsto_div_nhds_zero
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Real.rpow_natCast, Real.rpow_neg hx.le, div_eq_mul_inv]
noncomputable def mellinSparseBudget (A δ κ q : ℝ) : ℝ :=
  132*q^(2*κ-1)*Real.log q + 176*A*q^(2*κ-10*δ)*(Real.log q)^2
theorem mellinSparseBudget_tendsto (A : ℝ) {δ κ : ℝ} (hδ : 0 < δ)
    (hκ : κ ≤ 1/8) (hκδ : κ ≤ δ) :
    Tendsto (mellinSparseBudget A δ κ) atTop (𝓝 0) := by
  have h1 : 0 < 1-2*κ := by linarith
  have h2 : 0 < 10*δ-2*κ := by linarith
  have ha := (logarithmic_power_decay 1 h1).const_mul 132
  have hb := (logarithmic_power_decay 2 h2).const_mul (176*A)
  have hh := ha.add hb
  simp only [mul_zero, add_zero] at hh
  apply hh.congr
  intro q
  dsimp [mellinSparseBudget]
  rw [show -(1-2*κ) = 2*κ-1 by ring, show -(10*δ-2*κ) = 2*κ-10*δ by ring]
  ring
theorem mellin_dyadic_count_le {q : ℕ} (hq : 2 ≤ q) :
    ((Nat.log 2 (q^3)+1:ℕ):ℝ) ≤ 8*Real.log q := by
  have hqR : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hh ⊢
    exact hh
  have hlog : (1/2:ℝ) ≤ Real.log q := hlog2.trans
    (Real.log_le_log (by norm_num) hqR)
  have hh := dyadic_block_count_le (q^3)
  rw [Nat.cast_pow, Real.log_pow] at hh
  have hd : Real.log ((q:ℝ)) * 3 / Real.log 2 ≤ 6*Real.log q := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    nlinarith
  have hd' : 3*Real.log (q:ℝ)/Real.log 2 ≤ 6*Real.log q := by simpa only [mul_comm] using hd
  norm_num only [Nat.cast_ofNat] at hh
  linarith
theorem mellin_sieve_remainder_ratio {q N A δ κ z s j : ℝ}
    (hq : 2 ≤ q) (hA : 0 ≤ A) (hδ : 0 < δ)
    (hNlo : q^10 ≤ N) (hNhi : N ≤ q^11)
    (_hz : 0 ≤ z) (hzq : z ≤ 2*q^κ) (hs : 0 ≤ s) (hsq : s ≤ q^κ)
    (hj : 0 ≤ j) (hjq : j ≤ 8*Real.log q) :
    z*(6*q^9+j*A*N^(1-δ))*s/N*Real.log N ≤ mellinSparseBudget A δ κ q := by
  have hq0 : 0 < q := by linarith
  have hN : 0 < N := (pow_pos hq0 10).trans_le hNlo
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg ((one_le_pow₀ (by linarith : 1 ≤ q)).trans hNlo)
  have hl : Real.log N ≤ 11*Real.log q := by
    have hh := Real.log_le_log hN hNhi
    rwa [Real.log_pow] at hh
  have hf : q^9/N ≤ q^(-1:ℝ) := by
    calc
      _ ≤ q^9/q^10 := div_le_div_of_nonneg_left (by positivity) (by positivity) hNlo
      _ = _ := by rw [← Real.rpow_natCast q 9, ← Real.rpow_natCast q 10, ← Real.rpow_sub hq0]; norm_num
  have hn : N^(1-δ)/N ≤ q^(-10*δ) := by
    have he : N^(1-δ)/N = N^(-δ) := by
      calc
        _ = N^(1-δ)/N^(1:ℝ) := by rw [Real.rpow_one]
        _ = N^((1-δ)-1) := (Real.rpow_sub hN _ _).symm
        _ = _ := by congr 1; ring
    rw [he]
    apply (Real.rpow_le_rpow_of_nonpos (pow_pos hq0 10) hNlo (by linarith)).trans_eq
    rw [← Real.rpow_natCast q 10, ← Real.rpow_mul hq0.le]
    congr 1
    ring
  have he : (6*q^9+j*A*N^(1-δ))/N ≤ 6*q^(-1:ℝ)+8*Real.log q*A*q^(-10*δ) := by
    calc
      _ = 6*(q^9/N)+(j*A)*(N^(1-δ)/N) := by ring
      _ ≤ 6*q^(-1:ℝ)+(8*Real.log q*A)*q^(-10*δ) := by
        apply add_le_add (mul_le_mul_of_nonneg_left hf (by norm_num))
        exact mul_le_mul (mul_le_mul_of_nonneg_right hjq hA) hn
          (by positivity) (by positivity)
      _ = _ := by ring
  have hzs : z*s ≤ 2*q^(2*κ) := by
    calc
      _ ≤ (2*q^κ)*q^κ := mul_le_mul hzq hsq hs (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hq0]; congr 2; ring
  have hE : 0 ≤ (6*q^9+j*A*N^(1-δ))/N := by positivity
  have hp1 : q^(2*κ)*q^(-1:ℝ) = q^(2*κ-1) := by rw [← Real.rpow_add hq0]; congr 1
  have hp2 : q^(2*κ)*q^(-10*δ) = q^(2*κ-10*δ) := by rw [← Real.rpow_add hq0]; congr 1; ring
  calc
    _ = (z*s)*((6*q^9+j*A*N^(1-δ))/N)*Real.log N := by ring
    _ ≤ (2*q^(2*κ))*(6*q^(-1:ℝ)+8*Real.log q*A*q^(-10*δ))*(11*Real.log q) :=
      mul_le_mul (mul_le_mul hzs he hE (by positivity)) hl hlogN (by positivity)
    _ = 132*(q^(2*κ)*q^(-1:ℝ))*Real.log q+
        176*A*(q^(2*κ)*q^(-10*δ))*(Real.log q)^2 := by ring
    _ = _ := by rw [hp1,hp2]; rfl
theorem mellin_sieve_remainder_absorption (A : ℝ) (hA : 0 ≤ A)
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : κ ≤ 1/8) (hκδ : κ ≤ δ) :
    ∀ᶠ q : ℝ in atTop, ∀ N z s j : ℝ,
      q^10 ≤ N → N ≤ q^11 →
      0 ≤ z → z ≤ 2*q^κ → 0 ≤ s → s ≤ q^κ →
      0 ≤ j → j ≤ 8*Real.log q →
      z*(6*q^9+j*A*N^(1-δ))*s ≤ N/Real.log N := by
  have hlim := mellinSparseBudget_tendsto A hδ hκ hκδ
  filter_upwards [eventually_ge_atTop (2:ℝ), hlim.eventually (eventually_lt_nhds zero_lt_one)] with q hq hb
  intro N z s j hNlo hNhi hz hzq hs hsq hj hjq
  have hN1 : 1 < N := (one_lt_pow₀ (by linarith : 1 < q) (by norm_num : 10 ≠ 0)).trans_le hNlo
  have hratio := (mellin_sieve_remainder_ratio hq hA hδ hNlo hNhi hz hzq hs hsq hj hjq).trans hb.le
  apply (le_div_iff₀ (Real.log_pos hN1)).mpr
  apply (div_le_one (by linarith : 0 < N)).mp
  convert hratio using 1; ring
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem mellin_small_sieve_level {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∀ᶠ q : ℝ in atTop,
      2 ≤ ⌊q^κ⌋₊ ∧ (⌊q^κ⌋₊ : ℝ) ≤ q ∧
      ((⌊q^κ⌋₊+1:ℕ):ℝ) ≤ 2*q^κ ∧
      (κ/2)*Real.log q ≤ Real.log (⌊q^κ⌋₊ : ℝ) := by
  have hp := (tendsto_rpow_atTop (show 0 < κ/2 by positivity)).eventually_ge_atTop 2
  filter_upwards [eventually_gt_atTop (1:ℝ),hp] with q hq hpow
  have hq0 : 0 < q := by linarith
  have he : (q^(κ/2))^2 = q^κ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq0.le]
    congr 1
    ring
  have hfloor : q^(κ/2) ≤ (⌊q^κ⌋₊ : ℝ) := by
    have hh := Nat.lt_floor_add_one (q^κ)
    nlinarith [sq_nonneg (q^(κ/2)-1)]
  have hfloor2 : 2 ≤ ⌊q^κ⌋₊ := by exact_mod_cast hpow.trans hfloor
  have hle := Nat.floor_le (Real.rpow_nonneg hq0.le κ)
  refine ⟨hfloor2, hle.trans ?_, ?_, ?_⟩
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq.le hκ1
  · push_cast
    have hp1 : 1 ≤ q^κ := by
      rw [← he]
      nlinarith
    linarith
  · have hh := Real.log_le_log (Real.rpow_pos_of_pos hq0 _) hfloor
    rwa [Real.log_rpow hq0] at hh
theorem mellin_sieve_level_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun q : ℝ => (⌊q^κ⌋₊ : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop hκ))
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology Classical
theorem sparse_prime_mellin_sampling (B : ℝ) (hB : 1 ≤ B) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ᶠ q : ℕ in atTop, ∀ (N : ℝ) (Q : Finset ℕ) (S : Finset ℝ),
      (q:ℝ)^10 ≤ N → N ≤ (q:ℝ)^11 →
      (∀ p ∈ Q, p.Prime ∧ N ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*N) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|) →
      (∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ (q:ℝ)^B) →
      (S.card:ℝ) ≤ (q:ℝ)^κ →
      ∀ a : ℕ → ℂ,
      (∑ t ∈ S, ‖mrtExponentialPolynomial Q a (fun n => -Real.log (n:ℝ)) t‖^2) ≤
        C*N/Real.log N * ∑ p ∈ Q, ‖a p‖^2 := by
  obtain ⟨C,A,δ,V,hC,hA,hδ,hδ1,hbound⟩ := mellin_prime_sampling_arithmetic B hB
  obtain ⟨D,hD,hprod⟩ := prime_survival_eventually_le
  let κ : ℝ := min (1/8) δ
  have hκ : 0 < κ := lt_min (by norm_num) hδ
  have hκ8 : κ ≤ 1/8 := min_le_left _ _
  have hκδ : κ ≤ δ := min_le_right _ _
  have hκ1 : κ ≤ 1 := hκ8.trans (by norm_num)
  let E : ℝ := 8*(32*C*(22*D/κ)+1)
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨E,κ,hE,hκ,?_⟩
  have hlevel := tendsto_natCast_atTop_atTop.eventually (mellin_small_sieve_level hκ hκ1)
  have herr := tendsto_natCast_atTop_atTop.eventually
    (mellin_sieve_remainder_absorption A hA.le hδ hκ8 hκδ)
  have hp := ((mellin_sieve_level_tendsto hκ).comp tendsto_natCast_atTop_atTop).eventually hprod
  have hv := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop V
  filter_upwards [eventually_ge_atTop 16,hlevel,herr,hp,hv] with q hq hlevel herr hp hv
  simp only [Function.comp_apply, Real.rpow_ofNat] at hv
  simp only [Function.comp_apply, Nat.floor_natCast] at hp
  intro N Q S hNlo hNhi hQ hsep hdiam hcard a
  let Z := ⌊(q:ℝ)^κ⌋₊
  let P := (Icc 2 Z).filter Nat.Prime
  have hqR : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  have hq0 : (0:ℝ) < q := by linarith
  have hq1 : (1:ℝ) ≤ q := by linarith
  have hN1 : 1 < N := (one_lt_pow₀ (by linarith : (1:ℝ) < q) (by norm_num : 10 ≠ 0)).trans_le hNlo
  have hN0 : 0 < N := by linarith
  have hZ : 2 ≤ Z := hlevel.1
  have hZq : Z ≤ q := by exact_mod_cast hlevel.2.1
  have hP : ∀ p ∈ P, p.Prime ∧ p ≤ Z := by
    intro p hp
    exact ⟨(mem_filter.mp hp).2, (mem_Icc.mp (mem_filter.mp hp).1).2⟩
  have hQN : ∀ p ∈ Q, p.Prime ∧ Z < p ∧ N ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*N := by
    intro p hp
    have hpow : (q:ℝ) < (q:ℝ)^10 := by
      have hh := pow_le_pow_right₀ hq1 (show 2 ≤ 10 by norm_num)
      nlinarith
    have hZp : (Z:ℝ) < p := hlevel.2.1.trans_lt (hpow.trans_le (hNlo.trans (hQ p hp).2.1))
    exact ⟨(hQ p hp).1, by exact_mod_cast hZp, (hQ p hp).2⟩
  have hs := hbound q Z P Q N S hq hZ hZq hv hNlo hNhi hP hQN hsep hdiam a
  have herror := herr N (↑(Z+1)) S.card (↑(Nat.log 2 (q^3)+1)) hNlo hNhi
    (by positivity) hlevel.2.2.1 (by positivity) hcard (by positivity)
    (mellin_dyadic_count_le (by omega))
  have hlogZ : (κ/22)*Real.log N ≤ Real.log (Z:ℝ) := by
    have hl := Real.log_le_log hN0 hNhi
    rw [Real.log_pow] at hl
    have hzlog : (κ/2)*Real.log (q:ℝ) ≤ Real.log (Z:ℝ) := hlevel.2.2.2
    norm_num only [Nat.cast_ofNat] at hl
    nlinarith
  have hlogZ0 : 0 < Real.log (Z:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hlogN0 := Real.log_pos hN1
  have hPbound : (∏ p ∈ P, (1-1/(p:ℝ))) ≤ (22*D/κ)/Real.log N := by
    have hp' : (∏ p ∈ P, (1-1/(p:ℝ))) ≤ D/Real.log (Z:ℝ) := by
      simpa only [Nat.floor_natCast] using hp
    apply hp'.trans
    apply (div_le_div_iff₀ hlogZ0 hlogN0).mpr
    have hh := mul_le_mul_of_nonneg_left hlogZ (show 0 ≤ 22*D/κ by positivity)
    have he : (22*D/κ)*((κ/22)*Real.log N) = D*Real.log N := by field_simp
    rw [he] at hh
    exact hh
  apply hs.trans
  have hmain : 32*C*N*(∏ p ∈ P, (1-1/(p:ℝ))) ≤ 32*C*(22*D/κ)*(N/Real.log N) := by
    apply (mul_le_mul_of_nonneg_left hPbound (by positivity : 0 ≤ 32*C*N)).trans_eq
    ring
  have htotal : 8*(32*C*N*(∏ p ∈ P, (1-1/(p:ℝ))) + (Z+1:ℕ)*
      (6*(q:ℝ)^9+(Nat.log 2 (q^3)+1:ℕ)*A*N^(1-δ))*S.card) ≤ E*N/Real.log N := by
    dsimp only [E]
    calc
      _ ≤ 8*(32*C*(22*D/κ)*(N/Real.log N)+N/Real.log N) :=
        mul_le_mul_of_nonneg_left (add_le_add hmain herror) (by norm_num)
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_right htotal (sum_nonneg (fun _ _ => sq_nonneg _))
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology
theorem sparse_prime_reciprocal_sampling (B : ℝ) (hB : 1 ≤ B) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ᶠ q : ℕ in atTop, ∀ (N : ℝ) (Q : Finset ℕ) (S : Finset ℝ),
      (q:ℝ)^10 ≤ N → N ≤ (q:ℝ)^11 →
      (∀ p ∈ Q, p.Prime ∧ N ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*N) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|) →
      (∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ (q:ℝ)^B) →
      (S.card:ℝ) ≤ (q:ℝ)^κ →
      ∀ f : ℕ → ℂ, OneBounded f →
      (∑ t ∈ S, ‖mrtExponentialPolynomial Q (fun p => f p/(p:ℂ))
        (fun n => -Real.log (n:ℝ)) t‖^2) ≤ C/(Real.log N)^2 := by
  obtain ⟨C,κ,hC,hκ,hbound⟩ := sparse_prime_mellin_sampling B hB
  obtain ⟨D,hD,hmass⟩ := prime_reciprocal_square_mass
  refine ⟨C*D,κ,mul_pos hC hD,hκ,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 2] with q hq hq2
  intro N Q S hNlo hNhi hQ hsep hdiam hcard f hf
  have hqr : (2:ℝ) ≤ q := by exact_mod_cast hq2
  have hN2 : 2 ≤ N := by
    have hh : (q:ℝ) ≤ (q:ℝ)^10 := le_self_pow₀ (by linarith) (by norm_num)
    exact hqr.trans (hh.trans hNlo)
  have hN0 : 0 < N := by linarith
  have hl : 0 < Real.log N := Real.log_pos (by linarith)
  have hm : (∑ p ∈ Q, ‖f p/(p:ℂ)‖^2) ≤ D/(N*Real.log N) := by
    apply le_trans (b := ∑ p ∈ Q, 1/(p:ℝ)^2)
    · apply sum_le_sum
      intro p hp
      rw [norm_div, Complex.norm_natCast, div_pow]
      exact div_le_div_of_nonneg_right
        (by nlinarith [hf p (hQ p hp).1.pos, norm_nonneg (f p)]) (sq_nonneg _)
    · exact hmass N hN2 Q hQ
  apply (hq N Q S hNlo hNhi hQ hsep hdiam hcard _).trans
  calc
    _ ≤ C*N/Real.log N*(D/(N*Real.log N)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by field_simp
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Filter Finset TwoPointCorrelations
open scoped Topology
theorem floor_rpow_eventually_lower {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, x^a ≤ (⌊x^b⌋₊:ℝ) := by
  have hg := (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop (1:ℝ),hg] with x hx hg
  have hx0 : 0 < x := by linarith
  have ha1 : 1 ≤ x^a := Real.one_le_rpow hx ha.le
  have he : x^b = x^a*x^(b-a) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hf := Nat.lt_floor_add_one (x^b)
  have hh : 2*x^a ≤ x^b := by rw [he]; nlinarith
  nlinarith
theorem mellin_real_scale_eventually : ∀ᶠ x : ℝ in atTop,
    let q := ⌊x^((1:ℝ)/10)⌋₊
    2 ≤ q ∧ (q:ℝ)^10 ≤ x ∧ x ≤ (q:ℝ)^11 ∧ x^((1:ℝ)/20) ≤ (q:ℝ) := by
  have h11 := floor_rpow_eventually_lower (a := (1:ℝ)/11) (b := 1/10)
    (by norm_num) (by norm_num)
  have h20 := floor_rpow_eventually_lower (a := (1:ℝ)/20) (b := 1/10)
    (by norm_num) (by norm_num)
  have hg := (tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10))).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop (1:ℝ),h11,h20,hg] with x hx h11 h20 hg
  dsimp only
  have hx0 : 0 < x := by linarith
  refine ⟨hg,?_,?_,h20⟩
  · have hf := Nat.floor_le (Real.rpow_nonneg hx0.le ((1:ℝ)/10))
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg ⌊x^((1:ℝ)/10)⌋₊) hf 10
    have he : (x^((1:ℝ)/10))^10=x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num
    rwa [he] at hh
  · have hh := pow_le_pow_left₀ (Real.rpow_nonneg hx0.le ((1:ℝ)/11)) h11 11
    have he : (x^((1:ℝ)/11))^11=x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      norm_num
    rwa [he] at hh
theorem sparse_prime_reciprocal_real (B : ℝ) (hB : 1 ≤ B) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ᶠ N : ℝ in atTop, ∀ (Q : Finset ℕ) (S : Finset ℝ),
      (∀ p ∈ Q, p.Prime ∧ N ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*N) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|) →
      (∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ N^B) →
      (S.card:ℝ) ≤ N^γ →
      ∀ f : ℕ → ℂ, OneBounded f →
      (∑ t ∈ S, ‖mrtExponentialPolynomial Q (fun p => f p/(p:ℂ))
        (fun n => -Real.log (n:ℝ)) t‖^2) ≤ C/(Real.log N)^2 := by
  obtain ⟨C,κ,hC,hκ,hbound⟩ := sparse_prime_reciprocal_sampling (20*B) (by linarith)
  refine ⟨C,κ/20,hC,by positivity,?_⟩
  have hscale : Tendsto (fun x : ℝ => ⌊x^((1:ℝ)/10)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (by norm_num))
  filter_upwards [mellin_real_scale_eventually,hscale.eventually hbound,
    eventually_ge_atTop (1:ℝ)] with N hscale hbound hN
  let q := ⌊N^((1:ℝ)/10)⌋₊
  have hq0 : (0:ℝ) ≤ q := Nat.cast_nonneg _
  have hN0 : 0 < N := by linarith
  intro Q S hQ hsep hdiam hcard f hf
  apply hbound N Q S hscale.2.1 hscale.2.2.1 hQ hsep _ _ f hf
  · intro x hx y hy
    apply (hdiam x hx y hy).trans
    calc
      N^B = (N^((1:ℝ)/20))^(20*B) := by
        rw [← Real.rpow_mul hN0.le]
        congr 1
        ring
      _ ≤ (q:ℝ)^(20*B) := Real.rpow_le_rpow (by positivity) hscale.2.2.2 (by linarith)
  · apply hcard.trans
    calc
      N^(κ/20) = (N^((1:ℝ)/20))^κ := by
        rw [← Real.rpow_mul hN0.le]
        congr 1
        ring
      _ ≤ (q:ℝ)^κ := Real.rpow_le_rpow (by positivity) hscale.2.2.2 hκ.le
end JointDickman
end OAI
end
