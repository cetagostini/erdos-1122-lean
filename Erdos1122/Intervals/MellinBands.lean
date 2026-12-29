/-
Apache-2.0 (see ../../LICENSES/Apache-2.0.txt). Adapted for Lean 4.37.1 from
CGandGameEngineLearner/goldbach-proofs@99902c2bc14b6f097f42b8fc63f0ecc4a78bc697,
lean/Conjectures/Erdos/P1201.lean by kingsznhone, lines 13412–14710.
Extracted sections, module boundaries and local API repairs for Erdős #1122.

Adapted under Apache-2.0 from OpenAI math revision
3344da59991ed94f9ba711217b29c1d760badfa6,
PrimeNumberTheoremAnd MertensClassical, and Chojecki 2026.
-/
module

public import Erdos1122.Intervals.MellinTransform
public import Erdos1122.Intervals.Ramare

@[expose] public section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open scoped Topology

section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
def mrtGcdTriple (v : ℕ × ℕ) : ℕ × (ℕ × ℕ) :=
  (Nat.gcd v.1 v.2, (v.1 / Nat.gcd v.1 v.2, v.2 / Nat.gcd v.1 v.2))
theorem mrt_gcd_triple_left (v : ℕ × ℕ) :
    (mrtGcdTriple v).1 * (mrtGcdTriple v).2.1 = v.1 :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
theorem mrt_gcd_triple_right (v : ℕ × ℕ) :
    (mrtGcdTriple v).1 * (mrtGcdTriple v).2.2 = v.2 :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
theorem mrt_gcd_triple_injective : Function.Injective mrtGcdTriple := by
  intro v w h
  apply Prod.ext
  · rw [← mrt_gcd_triple_left v, ← mrt_gcd_triple_left w, h]
  · rw [← mrt_gcd_triple_right v, ← mrt_gcd_triple_right w, h]
theorem mrt_gcd_triple_product {d e : ℕ} (hd : 0 < d) :
    (mrtGcdTriple (d, e)).1 *
      ((mrtGcdTriple (d, e)).2.1 * (mrtGcdTriple (d, e)).2.2) = Nat.lcm d e := by
  change Nat.gcd d e * (d / Nat.gcd d e * (e / Nat.gcd d e)) = _
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left e hd)
  calc
    _ = (Nat.gcd d e * (d / Nat.gcd d e)) *
        (Nat.gcd d e * (e / Nat.gcd d e)) := by ring
    _ = d * e := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d e),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)]
    _ = Nat.gcd d e * Nat.lcm d e := (Nat.gcd_mul_lcm d e).symm
theorem mrt_divisor_pair_card (S : Finset ℕ)
    (hS : ∀ d ∈ S, 0 < d)
    (hclosed : ∀ d ∈ S, ∀ e : ℕ, 0 < e → e ∣ d → e ∈ S) (n : ℕ) :
    ((S.filter (fun d => d ∣ n)).card) ^ 2 ≤
      ((S ×ˢ (S ×ˢ S)).filter (fun v => v.1 * (v.2.1 * v.2.2) ∣ n)).card := by
  let D := S.filter (fun d => d ∣ n)
  have hm : ∀ v ∈ D ×ˢ D,
      mrtGcdTriple v ∈ (S ×ˢ (S ×ˢ S)).filter
        (fun w => w.1 * (w.2.1 * w.2.2) ∣ n) := by
    rintro ⟨d, e⟩ hv
    obtain ⟨hd, he⟩ := mem_product.mp hv
    obtain ⟨hdS, hdn⟩ := mem_filter.mp hd
    obtain ⟨heS, hen⟩ := mem_filter.mp he
    have hd0 := hS d hdS
    have he0 := hS e heS
    have hg0 := Nat.gcd_pos_of_pos_left e hd0
    have hgd := Nat.gcd_dvd_left d e
    have hge := Nat.gcd_dvd_right d e
    have hqd : 0 < d / Nat.gcd d e := Nat.div_pos (Nat.le_of_dvd hd0 hgd) hg0
    have hqe : 0 < e / Nat.gcd d e := Nat.div_pos (Nat.le_of_dvd he0 hge) hg0
    apply mem_filter.mpr
    constructor
    · exact mem_product.mpr ⟨hclosed d hdS _ hg0 hgd, mem_product.mpr
        ⟨hclosed d hdS _ hqd (Nat.div_dvd_of_dvd hgd),
          hclosed e heS _ hqe (Nat.div_dvd_of_dvd hge)⟩⟩
    · rw [mrt_gcd_triple_product hd0]
      exact Nat.lcm_dvd hdn hen
  have hc := card_le_card_of_injOn mrtGcdTriple hm
    (fun _ _ _ _ h => mrt_gcd_triple_injective h)
  simpa only [card_product, pow_two] using hc
theorem mrt_divisor_count_second_moment (S : Finset ℕ)
    (hS : ∀ d ∈ S, 0 < d)
    (hclosed : ∀ d ∈ S, ∀ e : ℕ, 0 < e → e ∣ d → e ∈ S) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ((S.filter (fun d => d ∣ n)).card : ℝ) ^ 2) ≤
      (N : ℝ) * (∑ d ∈ S, 1 / (d : ℝ)) ^ 3 := by
  let K := S ×ˢ (S ×ˢ S)
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ∑ v ∈ K,
        if v.1 * (v.2.1 * v.2.2) ∣ n then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro n _
      have hc := mrt_divisor_pair_card S hS hclosed n
      have hcR : ((S.filter (fun d => d ∣ n)).card : ℝ) ^ 2 ≤
          (((S ×ˢ (S ×ˢ S)).filter
            (fun v => v.1 * (v.2.1 * v.2.2) ∣ n)).card : ℝ) := by exact_mod_cast hc
      simpa only [sum_boole] using hcR
    _ = ∑ v ∈ K, ∑ n ∈ Icc 1 N,
        if v.1 * (v.2.1 * v.2.2) ∣ n then (1 : ℝ) else 0 := sum_comm
    _ ≤ ∑ v ∈ K, (N : ℝ) / (v.1 * (v.2.1 * v.2.2) : ℕ) := by
      apply sum_le_sum
      intro v hv
      obtain ⟨h1, h23⟩ := mem_product.mp hv
      obtain ⟨h2, h3⟩ := mem_product.mp h23
      rw [mrt_count_multiples (Nat.mul_pos (hS _ h1) (Nat.mul_pos (hS _ h2) (hS _ h3)))]
      exact Nat.cast_div_le
    _ = (N : ℝ) * (∑ d ∈ S, 1 / (d : ℝ)) ^ 3 := by
      simp only [K, sum_product, Nat.cast_mul, ← div_div]
      simp_rw [div_eq_mul_inv]
      simp only [← mul_sum, ← sum_mul]
      ring
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def mrtFactoredUpTo (P : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun n => n ∈ Nat.factoredNumbers P)
theorem mrtFactoredUpTo_pos (P : Finset ℕ) (N : ℕ)
    {d : ℕ} (hd : d ∈ mrtFactoredUpTo P N) : 0 < d :=
  (mem_Icc.mp (mem_filter.mp hd).1).1
theorem mrtFactoredUpTo_divisor_closed (P : Finset ℕ) (N : ℕ)
    {d : ℕ} (hd : d ∈ mrtFactoredUpTo P N)
    {e : ℕ} (he : 0 < e) (hed : e ∣ d) : e ∈ mrtFactoredUpTo P N := by
  obtain ⟨hdN, hdP⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨mem_Icc.mpr
    ⟨he, (Nat.le_of_dvd (mem_Icc.mp hdN).1 hed).trans (mem_Icc.mp hdN).2⟩,
    Nat.mem_factoredNumbers_of_dvd hdP hed⟩
theorem mrt_reciprocal_prime_power_series {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => (1 : ℝ) / (p ^ k : ℕ)) (1 - (1 : ℝ) / p)⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hi : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr hp1
  simpa only [Nat.cast_pow, one_div, inv_pow] using
    hasSum_geometric_of_lt_one (by positivity : 0 ≤ (p : ℝ)⁻¹) hi
theorem mrt_reciprocal_prime_power_norm {p : ℕ} (hp : p.Prime) :
    Summable (fun k : ℕ => ‖(1 : ℝ) / (p ^ k : ℕ)‖) := by
  have he (k : ℕ) : ‖(1 : ℝ) / (p ^ k : ℕ)‖ = 1 / (p ^ k : ℕ) :=
    Real.norm_of_nonneg (by positivity)
  simpa only [he] using (mrt_reciprocal_prime_power_series hp).summable
theorem mrt_factored_reciprocal_series (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    HasSum (fun n : Nat.factoredNumbers P => (1 : ℝ) / (n.val : ℕ))
      (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) := by
  have h1 : (1 : ℝ) / (1 : ℕ) = 1 := by norm_num
  have hm {m n : ℕ} (_h : m.Coprime n) :
      (1 : ℝ) / (m * n : ℕ) = (1 / (m : ℝ)) * (1 / (n : ℝ)) := by
    simp only [Nat.cast_mul, one_div, mul_inv_rev]
    ring
  obtain ⟨_, he⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := fun n : ℕ => (1 : ℝ) / n) h1 (fun {_ _} h => hm h)
    (fun {_} h => mrt_reciprocal_prime_power_norm h) P
  have hf : P.filter Nat.Prime = P := filter_true_of_mem hP
  rw [hf] at he
  have hprod : (∏ p ∈ P, ∑' k : ℕ, (1 : ℝ) / (p ^ k : ℕ)) =
      ∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹ :=
    prod_congr rfl (fun p hp => (mrt_reciprocal_prime_power_series (hP p hp)).tsum_eq)
  exact hprod ▸ he
theorem mrt_factored_reciprocal_sum (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    (∑ d ∈ mrtFactoredUpTo P N, 1 / (d : ℝ)) ≤
      ∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹ := by
  have hi : HasSum ((Nat.factoredNumbers P).indicator (fun n : ℕ => (1 : ℝ) / n))
      (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) :=
    (hasSum_subtype_iff_indicator (s := Nat.factoredNumbers P)
      (f := fun n : ℕ => (1 : ℝ) / n)).mp (mrt_factored_reciprocal_series P hP)
  rw [← hi.tsum_eq]
  calc
    _ = ∑ d ∈ mrtFactoredUpTo P N,
        (Nat.factoredNumbers P).indicator (fun n : ℕ => (1 : ℝ) / n) d := by
      apply sum_congr rfl
      intro d hd
      exact (Set.indicator_of_mem (mem_filter.mp hd).2 (fun n : ℕ => (1 : ℝ) / n)).symm
    _ ≤ _ := hi.summable.sum_le_tsum _ (fun d _ =>
      Set.indicator_nonneg (fun n _ => by positivity) d)
theorem mrt_prime_reciprocal_euler_bound {p : ℕ} (hp : p.Prime) :
    (1 - (1 : ℝ) / p)⁻¹ ≤ Real.exp (1 / (p : ℝ) + (1 / (p : ℝ)) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hnon : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  have hhalf : (1 : ℝ) / p ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hp2
  have hz : ‖(((1 : ℝ) / p : ℝ) : ℂ)‖ ≤ 1 / 2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnon] using hhalf
  have he := mrt_local_euler_bound hz
  have hpos : 0 < 1 - (1 : ℝ) / p := by linarith
  have hn : ‖(1 - (((1 : ℝ) / p : ℝ) : ℂ))⁻¹‖ = (1 - (1 : ℝ) / p)⁻¹ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity :
        0 ≤ (1 - (1 : ℝ) / p)⁻¹)]
  simpa only [hn, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hnon] using he
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
theorem mrt_prime_tuple_factored {r : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (v : Fin r → ℕ)
    (hv : v ∈ Fintype.piFinset (fun _ : Fin r => P)) :
    (∏ i, v i) ∈ Nat.factoredNumbers P := by
  apply Nat.mem_factoredNumbers'.mpr
  intro p hp hdiv
  obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff v).mp hdiv
  have hvi := Fintype.mem_piFinset.mp hv i
  have he := (Nat.prime_dvd_prime_iff_eq hp (hP _ hvi)).mp hi
  exact he.symm ▸ hvi
noncomputable def mrtMixedPrimeFiber (P M : Finset ℕ) (r n : ℕ) :
    Finset ((Fin r → ℕ) × ℕ) :=
  ((Fintype.piFinset (fun _ : Fin r => P)) ×ˢ M).filter
    (fun v => (∏ i, v.1 i) * v.2 = n)
theorem mrt_mixed_prime_fiber_card (P M : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (r : ℕ) {n U : ℕ} (hn : 0 < n) (hnU : n ≤ U) :
    (mrtMixedPrimeFiber P M r n).card ≤ r.factorial *
      (((mrtFactoredUpTo P U).filter (fun d => d ∣ n)).card) := by
  let V := Fintype.piFinset (fun _ : Fin r => P)
  let S := mrtMixedPrimeFiber P M r n
  let D := (mrtFactoredUpTo P U).filter (fun d => d ∣ n)
  have htuple (v : Fin r → ℕ) (hv : v ∈ V) : 0 < ∏ i, v i :=
    prod_pos (fun i _ => (hP _ (Fintype.mem_piFinset.mp hv i)).pos)
  have hmap : ∀ v ∈ S, (∏ i, v.1 i) ∈ D := by
    intro v hv
    obtain ⟨hvm, hprod⟩ := mem_filter.mp hv
    obtain ⟨hvP, _⟩ := mem_product.mp hvm
    have hd : (∏ i, v.1 i) ∣ n := hprod ▸ dvd_mul_right _ _
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨htuple _ hvP, (Nat.le_of_dvd hn hd).trans hnU⟩,
      mrt_prime_tuple_factored P hP v.1 hvP⟩, hd⟩
  have hfiber (d : ℕ) : (S.filter (fun v => (∏ i, v.1 i) = d)).card ≤ r.factorial := by
    apply le_trans (card_le_card_of_injOn Prod.fst ?_ ?_)
      (mrt_prime_product_fiber_card V (fun v hv i =>
        hP _ (Fintype.mem_piFinset.mp hv i)) d)
    · intro v hv
      obtain ⟨hvS, hvd⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hvS).1).1, hvd⟩
    · intro v hv w hw he
      obtain ⟨hvS, _⟩ := mem_filter.mp hv
      obtain ⟨hwS, _⟩ := mem_filter.mp hw
      have hvp := (mem_filter.mp hvS).2
      have hwp := (mem_filter.mp hwS).2
      apply Prod.ext he
      apply Nat.eq_of_mul_eq_mul_left
        (htuple v.1 (mem_product.mp (mem_filter.mp hvS).1).1)
      calc
        _ = n := hvp
        _ = _ := by rw [he]; exact hwp.symm
  have hcount : (∑ d ∈ D, (S.filter (fun v => (∏ i, v.1 i) = d)).card) = S.card := by
    simpa using (sum_fiberwise_of_maps_to hmap (fun _ => (1 : ℕ)))
  rw [← hcount]
  calc
    _ ≤ ∑ _d ∈ D, r.factorial := sum_le_sum (fun d _ => hfiber d)
    _ = _ := by simp [D, Nat.mul_comm]
noncomputable def mrtMixedPrimeCoefficient (P M : Finset ℕ)
    (a b : ℕ → ℂ) (r n : ℕ) : ℂ :=
  ∑ v ∈ mrtMixedPrimeFiber P M r n, (∏ i, a (v.1 i)) * b v.2
theorem mrt_mixed_prime_coefficient_bound (P M : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (a b : ℕ → ℂ)
    (ha : ∀ p ∈ P, ‖a p‖ ≤ 1) (hb : ∀ m ∈ M, ‖b m‖ ≤ 1)
    (r : ℕ) {n U : ℕ} (hn : 0 < n) (hnU : n ≤ U) :
    ‖mrtMixedPrimeCoefficient P M a b r n‖ ≤ (r.factorial : ℝ) *
      (((mrtFactoredUpTo P U).filter (fun d => d ∣ n)).card : ℝ) := by
  have ht (v : (Fin r → ℕ) × ℕ) (hv : v ∈ mrtMixedPrimeFiber P M r n) :
      ‖(∏ i, a (v.1 i)) * b v.2‖ ≤ 1 := by
    obtain ⟨hvm, _⟩ := mem_filter.mp hv
    obtain ⟨hvP, hvM⟩ := mem_product.mp hvm
    rw [norm_mul, norm_prod]
    have hp : (∏ i, ‖a (v.1 i)‖) ≤ 1 :=
      prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun i _ => ha _ (Fintype.mem_piFinset.mp hvP i))
    exact (mul_le_mul hp (hb _ hvM) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  calc
    _ ≤ ∑ _v ∈ mrtMixedPrimeFiber P M r n, (1 : ℝ) :=
      (norm_sum_le _ _).trans (sum_le_sum ht)
    _ = ((mrtMixedPrimeFiber P M r n).card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast mrt_mixed_prime_fiber_card P M hP r hn hnU
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
theorem mrt_real_prefix_zero_extension (a : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n + 1), if i = 0 then 0 else a i) = ∑ i ∈ Icc 1 n, a i := by
  rw [Nat.range_succ_eq_Icc_zero, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
  simp only [ite_true, zero_add]
  have he : Ioc 0 n = Icc 1 n := by ext i; simp only [mem_Ioc, mem_Icc]; omega
  rw [he]
  apply sum_congr rfl
  intro i hi
  rw [ite_eq_right (by have := (mem_Icc.mp hi).1; omega)]
theorem mrt_square_reciprocal_partial_sum (a : ℕ → ℝ) {m n : ℕ} (hmn : m < n) :
    (∑ i ∈ Ioc m n, a i / (i : ℝ) ^ 2) =
      (∑ i ∈ Icc 1 n, a i) / (n : ℝ) ^ 2 -
      (∑ i ∈ Icc 1 m, a i) / (m + 1 : ℕ) ^ 2 +
      ∑ i ∈ Ioc m (n - 1), (∑ j ∈ Icc 1 i, a j) *
        (1 / (i : ℝ) ^ 2 - 1 / (i + 1 : ℕ) ^ 2) := by
  have he := sum_Ioc_by_parts (fun i : ℕ => (1 : ℝ) / (i : ℝ) ^ 2)
    (fun i : ℕ => if i = 0 then 0 else a i) hmn
  simp only [smul_eq_mul, mrt_real_prefix_zero_extension] at he
  have hl : (∑ i ∈ Ioc m n, 1 / (i : ℝ) ^ 2 * (if i = 0 then 0 else a i)) =
      ∑ i ∈ Ioc m n, a i / (i : ℝ) ^ 2 := by
    apply sum_congr rfl
    intro i hi
    rw [ite_eq_right (by have := (mem_Ioc.mp hi).1; omega)]
    ring
  rw [hl] at he
  rw [he]
  have hs : (∑ i ∈ Ioc m (n - 1),
      (1 / (i + 1 : ℕ) ^ 2 - 1 / (i : ℝ) ^ 2) * (∑ j ∈ Icc 1 i, a j)) =
      -(∑ i ∈ Ioc m (n - 1), (∑ j ∈ Icc 1 i, a j) *
        (1 / (i : ℝ) ^ 2 - 1 / (i + 1 : ℕ) ^ 2)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hs]
  ring
theorem mrt_weighted_square_tail (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    {L U : ℕ} (hL : 0 < L) (hLU : L ≤ U) {C : ℝ} (hC : 0 ≤ C)
    (hprefix : ∀ n ≤ U, (∑ i ∈ Icc 1 n, a i) ≤ C * n) :
    (∑ i ∈ Ioc L U, a i / (i : ℝ) ^ 2) ≤ 2 * C / L := by
  by_cases heq : L = U
  · subst U
    simp only [Ioc_eq_empty_of_le le_rfl, sum_empty]
    positivity
  have hlt : L < U := lt_of_le_of_ne hLU heq
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hUR : (0 : ℝ) < U := by exact_mod_cast hL.trans_le hLU
  have hgap (i : ℕ) (hi : i ∈ Ioc L (U - 1)) :
      (∑ j ∈ Icc 1 i, a j) * (1 / (i : ℝ) ^ 2 - 1 / (i + 1 : ℕ) ^ 2) ≤
        2 * C * (1 / (i : ℝ) - 1 / (i + 1 : ℕ)) := by
    have hi0 : (0 : ℝ) < i := by exact_mod_cast hL.trans (mem_Ioc.mp hi).1
    have hiU : i ≤ U := (mem_Ioc.mp hi).2.trans (Nat.sub_le _ _)
    have hnon : 0 ≤ 1 / (i : ℝ) ^ 2 - 1 / (i + 1 : ℕ) ^ 2 := by
      apply sub_nonneg.mpr
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      nlinarith
    calc
      _ ≤ (C * i) * (1 / (i : ℝ) ^ 2 - 1 / (i + 1 : ℕ) ^ 2) :=
        mul_le_mul_of_nonneg_right (hprefix i hiU) hnon
      _ ≤ _ := by
        have hg : (i : ℝ) * (1 / (i : ℝ) ^ 2 - 1 / (i + 1 : ℕ) ^ 2) ≤
            2 * (1 / (i : ℝ) - 1 / (i + 1 : ℕ)) := by
          push_cast
          field_simp
          nlinarith
        nlinarith
  have htel : (∑ i ∈ Ioc L (U - 1), (1 / (i : ℝ) - 1 / (i + 1 : ℕ))) =
      1 / (L + 1 : ℕ) - 1 / (U : ℝ) := by
    have hset : Ioc L (U - 1) = Ico (L + 1) U := by
      ext i
      simp only [mem_Ioc, mem_Ico]
      omega
    rw [hset]
    calc
      _ = -(∑ i ∈ Ico (L + 1) U, (1 / (i + 1 : ℕ) - 1 / (i : ℝ))) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [sum_Ico_sub (fun i : ℕ => (1 : ℝ) / i) (show L + 1 ≤ U by omega)]
        ring
  rw [mrt_square_reciprocal_partial_sum a hlt]
  have htop : (∑ i ∈ Icc 1 U, a i) / (U : ℝ) ^ 2 ≤ C / U := by
    apply (div_le_div_of_nonneg_right (hprefix U le_rfl) (sq_nonneg _)).trans_eq
    field_simp
  have hbot : 0 ≤ (∑ i ∈ Icc 1 L, a i) / (L + 1 : ℕ) ^ 2 :=
    div_nonneg (sum_nonneg (fun i _ => ha i)) (sq_nonneg _)
  have hsum := sum_le_sum hgap
  rw [← mul_sum, htel] at hsum
  have hn : 0 ≤ C / (U : ℝ) := div_nonneg hC hUR.le
  calc
    _ ≤ C / U + 2 * C * (1 / (L + 1 : ℕ) - 1 / (U : ℝ)) := by linarith
    _ = 2 * C / (L + 1 : ℕ) - C / U := by ring
    _ ≤ 2 * C / (L + 1 : ℕ) := sub_le_self _ hn
    _ ≤ 2 * C / L := div_le_div_of_nonneg_left (by positivity) hLR
      (by exact_mod_cast Nat.le_add_right L 1)
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
theorem mrt_factored_coefficient_mass (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (b : ℕ → ℂ) {L U : ℕ}
    (hL : 0 < L) (hLU : L ≤ U) {A : ℝ}
    (hb : ∀ n ∈ Ioc L U, ‖b n‖ ≤ A *
      (((mrtFactoredUpTo P U).filter (fun d => d ∣ n)).card : ℝ)) :
    (∑ n ∈ Ioc L U, ‖b n / (n : ℂ)‖ ^ 2) ≤
      (2 / (L : ℝ)) * A ^ 2 * (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) ^ 3 := by
  let S := mrtFactoredUpTo P U
  let g : ℕ → ℝ := fun n => ((S.filter (fun d => d ∣ n)).card : ℝ) ^ 2
  let E := ∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹
  have hE : 0 ≤ E := by
    apply prod_nonneg
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    have hi : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    exact inv_nonneg.mpr (by linarith)
  have hpref (n : ℕ) (_hn : n ≤ U) : (∑ i ∈ Icc 1 n, g i) ≤ E ^ 3 * n := by
    have hc := mrt_divisor_count_second_moment S
      (fun _ hd => mrtFactoredUpTo_pos P U hd)
      (fun _ hd _ he hed => mrtFactoredUpTo_divisor_closed P U hd he hed) n
    calc
      _ ≤ (n : ℝ) * (∑ d ∈ S, 1 / (d : ℝ)) ^ 3 := hc
      _ ≤ (n : ℝ) * E ^ 3 := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
        exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity))
          (mrt_factored_reciprocal_sum P hP U) 3
      _ = _ := mul_comm _ _
  have ht := mrt_weighted_square_tail g (fun _ => sq_nonneg _) hL hLU
    (pow_nonneg hE 3) hpref
  calc
    _ ≤ ∑ n ∈ Ioc L U, A ^ 2 * (g n / (n : ℝ) ^ 2) := by
      apply sum_le_sum
      intro n hn
      rw [norm_div, Complex.norm_natCast, div_pow]
      apply (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hb n hn) 2) (sq_nonneg _)).trans_eq
      dsimp [g]
      ring
    _ = A ^ 2 * ∑ n ∈ Ioc L U, g n / (n : ℝ) ^ 2 := (mul_sum _ _ _).symm
    _ ≤ A ^ 2 * (2 * E ^ 3 / L) :=
      mul_le_mul_of_nonneg_left ht (sq_nonneg A)
    _ = _ := by ring
theorem mrt_mixed_coefficient_mean_square (P M : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (a b : ℕ → ℂ)
    (ha : ∀ p ∈ P, ‖a p‖ ≤ 1) (hb : ∀ m ∈ M, ‖b m‖ ≤ 1)
    (r : ℕ) {L U : ℕ} (hL : 0 < L) (hLU : L ≤ U)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖mrtExponentialPolynomial (Ioc L U)
      (fun n => mrtMixedPrimeCoefficient P M a b r n / (n : ℂ))
      (fun n => -Real.log (n : ℝ)) t‖ ^ 2) ≤
      16 * Real.exp 1 * ((T + U) / (L : ℝ)) * (r.factorial : ℝ) ^ 2 *
        (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) ^ 3 := by
  have hs : Ioc L U ⊆ Ioc 0 U := by
    intro n hn
    exact mem_Ioc.mpr ⟨lt_of_lt_of_le hL (mem_Ioc.mp hn).1.le, (mem_Ioc.mp hn).2⟩
  apply (mrt_dirichlet_mean_square_subset (Ioc L U) (N := U) hs
    (fun n => mrtMixedPrimeCoefficient P M a b r n / (n : ℂ)) hT).trans
  have hmass := mrt_factored_coefficient_mass P hP
    (mrtMixedPrimeCoefficient P M a b r) hL hLU
    (fun n hn => mrt_mixed_prime_coefficient_bound P M hP a b ha hb r
      (lt_of_lt_of_le hL (mem_Ioc.mp hn).1.le) (mem_Ioc.mp hn).2)
  calc
    _ ≤ (8 * Real.exp 1 * (T + U)) *
        ((2 / (L : ℝ)) * (r.factorial : ℝ) ^ 2 *
          (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) ^ 3) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by ring
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
theorem mrt_multiplicative_phase {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : ℝ) :
    Complex.exp (((-Real.log (m : ℝ) * t : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((-Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-Real.log ((m * n : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add, Nat.cast_mul, Real.log_mul
    (by exact_mod_cast hm.ne') (by exact_mod_cast hn.ne')]
  congr 1
  push_cast
  ring
theorem mrt_mixed_tuple_term {r : ℕ} (v : Fin r → ℕ)
    (hv : ∀ i, 0 < v i) {m : ℕ} (hm : 0 < m) (a b : ℕ → ℂ) (t : ℝ) :
    (∏ i, (a (v i) / (v i : ℂ)) *
      Complex.exp (((-Real.log (v i : ℝ) * t : ℝ) : ℂ) * Complex.I)) *
      ((b m / (m : ℂ)) *
        Complex.exp (((-Real.log (m : ℝ) * t : ℝ) : ℂ) * Complex.I)) =
      ((∏ i, a (v i)) * b m) / ((∏ i, v i) * m : ℕ) *
        Complex.exp (((-Real.log (((∏ i, v i) * m : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
  rw [prod_mul_distrib, prod_div_distrib, mrt_prime_tuple_phase v hv t]
  have hprod : 0 < ∏ i, v i := prod_pos (fun i _ => hv i)
  have he := mrt_multiplicative_phase hprod hm t
  rw [← he]
  push_cast
  ring
theorem mrt_mixed_polynomial_identity (P M : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hM : ∀ m ∈ M, 0 < m)
    (a b : ℕ → ℂ) (r L U : ℕ)
    (hsupport : ∀ v ∈ Fintype.piFinset (fun _ : Fin r => P), ∀ m ∈ M,
      L < (∏ i, v i) * m ∧ (∏ i, v i) * m ≤ U) (t : ℝ) :
    (mrtExponentialPolynomial P (fun p => a p / (p : ℂ))
      (fun p => -Real.log (p : ℝ)) t) ^ r *
      mrtExponentialPolynomial M (fun m => b m / (m : ℂ))
        (fun m => -Real.log (m : ℝ)) t =
      mrtExponentialPolynomial (Ioc L U)
        (fun n => mrtMixedPrimeCoefficient P M a b r n / (n : ℂ))
        (fun n => -Real.log (n : ℝ)) t := by
  let V := Fintype.piFinset (fun _ : Fin r => P)
  let S := V ×ˢ M
  let mult : ((Fin r → ℕ) × ℕ) → ℕ := fun v => (∏ i, v.1 i) * v.2
  let coeff : ((Fin r → ℕ) × ℕ) → ℂ := fun v => (∏ i, a (v.1 i)) * b v.2
  let term : ℕ → ℂ := fun n => (n : ℂ)⁻¹ *
    Complex.exp (((-Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I)
  have hmap : ∀ v ∈ S, mult v ∈ Ioc L U := by
    intro v hv
    exact mem_Ioc.mpr (hsupport v.1 (mem_product.mp hv).1 v.2 (mem_product.mp hv).2)
  have hgroup : (∑ n ∈ Ioc L U, ∑ v ∈ S.filter (fun v => mult v = n),
      coeff v * term (mult v)) = ∑ v ∈ S, coeff v * term (mult v) :=
    sum_fiberwise_of_maps_to hmap _
  have hright : mrtExponentialPolynomial (Ioc L U)
      (fun n => mrtMixedPrimeCoefficient P M a b r n / (n : ℂ))
      (fun n => -Real.log (n : ℝ)) t = ∑ v ∈ S, coeff v * term (mult v) := by
    rw [← hgroup]
    unfold mrtExponentialPolynomial mrtMixedPrimeCoefficient mrtMixedPrimeFiber
    apply sum_congr rfl
    intro n _
    simp only [sum_div, sum_mul]
    apply sum_congr rfl
    intro v hv
    have he : mult v = n := (mem_filter.mp hv).2
    change coeff v / (n : ℂ) * _ = coeff v * term (mult v)
    rw [he]
    dsimp [term]
    ring
  rw [hright]
  unfold mrtExponentialPolynomial
  rw [sum_pow', sum_mul]
  simp_rw [mul_sum]
  rw [sum_product]
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro m hm
  simpa only [coeff, term, mult, div_eq_mul_inv, mul_assoc] using
    mrt_mixed_tuple_term v
      (fun i => (hP _ (Fintype.mem_piFinset.mp hv i)).pos) (hM m hm) a b t
theorem mrt_mixed_prime_cofactor_mean_square (P M : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hM : ∀ m ∈ M, 0 < m)
    (a b : ℕ → ℂ) (ha : ∀ p ∈ P, ‖a p‖ ≤ 1) (hb : ∀ m ∈ M, ‖b m‖ ≤ 1)
    (r : ℕ) {L U : ℕ} (hL : 0 < L) (hLU : L ≤ U)
    (hsupport : ∀ v ∈ Fintype.piFinset (fun _ : Fin r => P), ∀ m ∈ M,
      L < (∏ i, v i) * m ∧ (∏ i, v i) * m ≤ U)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖(mrtExponentialPolynomial P (fun p => a p / (p : ℂ))
      (fun p => -Real.log (p : ℝ)) t) ^ r *
        mrtExponentialPolynomial M (fun m => b m / (m : ℂ))
          (fun m => -Real.log (m : ℝ)) t‖ ^ 2) ≤
      16 * Real.exp 1 * ((T + U) / (L : ℝ)) * (r.factorial : ℝ) ^ 2 *
        (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) ^ 3 := by
  simp_rw [mrt_mixed_polynomial_identity P M hP hM a b r L U hsupport]
  exact mrt_mixed_coefficient_mean_square P M hP a b ha hb r hL hLU hT
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
theorem mrt_short_bin_reciprocal_mass (P : Finset ℕ) {Y : ℕ} (hY : 0 < Y)
    (hP : P ⊆ Icc Y (2 * Y)) :
    (∑ p ∈ P, (1 : ℝ) / p) ≤ 2 := by
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
  have hc : P.card ≤ 2 * Y := by
    have hh := card_le_card hP
    rw [Nat.card_Icc] at hh
    omega
  calc
    _ ≤ ∑ _p ∈ P, (1 : ℝ) / Y := by
      apply sum_le_sum
      intro p hp
      exact one_div_le_one_div_of_le hYR (by exact_mod_cast (mem_Icc.mp (hP hp)).1)
    _ = (P.card : ℝ) / Y := by simp [div_eq_mul_inv]
    _ ≤ 2 := (div_le_iff₀ hYR).mpr (by exact_mod_cast hc)
theorem mrt_short_bin_reciprocal_square_mass (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) {Y : ℕ} (hY : 0 < Y)
    (hP : P ⊆ Icc Y (2 * Y)) :
    (∑ p ∈ P, ((1 : ℝ) / p) ^ 2) ≤ 1 := by
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hmem
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p hmem).two_le
      have hi : (1 : ℝ) / p ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hp2
      nlinarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
    _ ≤ (1 / 2 : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left (mrt_short_bin_reciprocal_mass P hY hP) (by norm_num)
    _ = 1 := by norm_num
theorem mrt_short_bin_euler_cube (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) {Y : ℕ} (hY : 0 < Y)
    (hP : P ⊆ Icc Y (2 * Y)) :
    (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) ^ 3 ≤ Real.exp 9 := by
  have hprod : (∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹) ≤
      Real.exp (∑ p ∈ P, (1 / (p : ℝ) + (1 / (p : ℝ)) ^ 2)) := by
    rw [Real.exp_sum]
    apply prod_le_prod₀
    · intro p hmem
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p hmem).two_le
      have hi : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      exact inv_nonneg.mpr (by linarith)
    · exact fun p hmem => mrt_prime_reciprocal_euler_bound (hp p hmem)
  have hn : 0 ≤ ∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹ := by
    apply prod_nonneg
    intro p hmem
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p hmem).two_le
    have hi : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    exact inv_nonneg.mpr (by linarith)
  calc
    _ ≤ (Real.exp (∑ p ∈ P, (1 / (p : ℝ) + (1 / (p : ℝ)) ^ 2))) ^ 3 :=
      pow_le_pow_left₀ hn hprod 3
    _ = Real.exp (3 * ∑ p ∈ P, (1 / (p : ℝ) + (1 / (p : ℝ)) ^ 2)) := by
      rw [← Real.exp_natCast_mul]
      norm_num
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [sum_add_distrib]
      linarith [mrt_short_bin_reciprocal_mass P hY hP,
        mrt_short_bin_reciprocal_square_mass P hp hY hP]
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
theorem mrt_short_prime_cofactor_moment (P Q : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {Y N : ℕ} (hY : 0 < Y) (hN : 0 < N)
    (hbin : P ⊆ Icc Y (2 * Y)) (a : ℕ → ℂ) (ha : ∀ p ∈ P, ‖a p‖ ≤ 1)
    (F : ℕ → ℂ) (hF : OneBounded F) {u : ℝ} (hu : 1 ≤ u)
    (r : ℕ) (hpowlo : u ≤ (Y : ℝ) ^ r) (hpowhi : (Y : ℝ) ^ r ≤ u * Y)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖(mrtExponentialPolynomial P (fun p => a p / (p : ℂ))
      (fun p => -Real.log (p : ℝ)) t) ^ r *
        mrtCofactorPolynomial Q F N u t‖ ^ 2) ≤
      16 * Real.exp 10 * (T / (N : ℝ) + (2 : ℝ) ^ (r + 1) * Y) *
        (r.factorial : ℝ) ^ 2 := by
  let M := Ioc ⌊(N : ℝ) / u⌋₊ ⌊(2 * N : ℝ) / u⌋₊
  let B : ℕ → ℂ := fun n => F n / ((finitePrimeDivisorCount Q n + 1 : ℕ) : ℂ)
  let U : ℕ := 2 ^ (r + 1) * Y * N
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hM (m : ℕ) (hm : m ∈ M) : 0 < m := by
    have := (mem_Ioc.mp hm).1
    omega
  have hwindow (m : ℕ) (hm : m ∈ M) : (N : ℝ) < u * m ∧ u * m ≤ 2 * N := by
    change m ∈ Ioc ⌊(N : ℝ) / u⌋₊ ⌊(2 * N : ℝ) / u⌋₊ at hm
    rw [← mrt_cofactor_window_set N hu] at hm
    exact (mem_filter.mp hm).2
  have hsupport : ∀ v ∈ Fintype.piFinset (fun _ : Fin r => P), ∀ m ∈ M,
      N < (∏ i, v i) * m ∧ (∏ i, v i) * m ≤ U := by
    intro v hv m hm
    have hlo : Y ^ r ≤ ∏ i, v i := by
      calc
        _ = ∏ _i : Fin r, Y := by simp
        _ ≤ _ := prod_le_prod (fun i _ =>
          (mem_Icc.mp (hbin (Fintype.mem_piFinset.mp hv i))).1)
    have hhi : (∏ i, v i) ≤ (2 * Y) ^ r := by
      calc
        _ ≤ ∏ _i : Fin r, 2 * Y := prod_le_prod (fun i _ =>
          (mem_Icc.mp (hbin (Fintype.mem_piFinset.mp hv i))).2)
        _ = _ := by simp
    have hloR : u ≤ ((∏ i, v i : ℕ) : ℝ) := hpowlo.trans (by exact_mod_cast hlo)
    have hhiR : ((∏ i, v i : ℕ) : ℝ) ≤ (2 : ℝ) ^ r * u * Y := by
      calc
        _ ≤ ((2 : ℝ) * Y) ^ r := by exact_mod_cast hhi
        _ = (2 : ℝ) ^ r * (Y : ℝ) ^ r := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ r * (u * Y) :=
          mul_le_mul_of_nonneg_left hpowhi (by positivity)
        _ = _ := by ring
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hw := hwindow m hm
    constructor
    · have hh := hw.1.trans_le (mul_le_mul_of_nonneg_right hloR hm0)
      exact_mod_cast hh
    · have hh : ((∏ i, v i : ℕ) : ℝ) * m ≤
          (2 : ℝ) ^ (r + 1) * Y * N := by
        calc
          _ ≤ ((2 : ℝ) ^ r * u * Y) * m := mul_le_mul_of_nonneg_right hhiR hm0
          _ = ((2 : ℝ) ^ r * Y) * (u * m) := by ring
          _ ≤ ((2 : ℝ) ^ r * Y) * (2 * N) :=
            mul_le_mul_of_nonneg_left hw.2 (by positivity)
          _ = _ := by rw [pow_succ]; ring
      exact_mod_cast hh
  have hNU : N ≤ U := by
    have hp : 1 ≤ 2 ^ (r + 1) := one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))
    have hfactor : 1 ≤ 2 ^ (r + 1) * Y := one_le_mul_of_one_le_of_one_le hp hY
    simpa only [U, one_mul] using Nat.mul_le_mul_right N hfactor
  have hbound := mrt_mixed_prime_cofactor_mean_square P M hP hM a B ha
    (fun m hm => mrt_reciprocal_count_oneBounded Q F hF m (hM m hm))
    r hN hNU hsupport hT
  have he (t : ℝ) : mrtCofactorPolynomial Q F N u t =
      mrtExponentialPolynomial M (fun m => B m / (m : ℂ))
        (fun m => -Real.log (m : ℝ)) t := mrt_cofactor_exponential_polynomial Q F N hu t
  simp_rw [he]
  apply hbound.trans
  have hratio : (T + (U : ℝ)) / (N : ℝ) =
      T / (N : ℝ) + (2 : ℝ) ^ (r + 1) * Y := by
    dsimp [U]
    push_cast
    field_simp [hNR.ne']
  rw [hratio]
  calc
    _ ≤ 16 * Real.exp 1 * (T / (N : ℝ) + (2 : ℝ) ^ (r + 1) * Y) *
        (r.factorial : ℝ) ^ 2 * Real.exp 9 :=
      mul_le_mul_of_nonneg_left (mrt_short_bin_euler_cube P hP hY hbin) (by positivity)
    _ = _ := by
      rw [show Real.exp 10 = Real.exp 1 * Real.exp 9 by rw [← Real.exp_add]; norm_num]
      ring
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
theorem mrt_amplified_energy (Q R : ℝ → ℂ) (hQ : Continuous Q) (hR : Continuous R)
    (r : ℕ) {T V : ℝ} (hT : 0 ≤ T) (hV : 0 < V)
    {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T)
    (hlarge : ∀ t ∈ E, V ≤ ‖Q t‖) :
    (∫ t in E, ‖R t‖ ^ 2) ≤
      (∫ t in -T..T, ‖Q t ^ r * R t‖ ^ 2) / V ^ (2 * r) := by
  have hprod : Continuous (fun t => Q t ^ r * R t) := (hQ.pow r).mul hR
  have hi := mrt_continuous_square_integrable hprod hT hE
  apply (le_div_iff₀ (pow_pos hV _)).mpr
  calc
    _ = ∫ t in E, V ^ (2 * r) * ‖R t‖ ^ 2 := by
      rw [integral_const_mul]
      ring
    _ ≤ ∫ t in E, ‖Q t ^ r * R t‖ ^ 2 := by
      apply setIntegral_mono_of_nonneg (fun _ _ => by positivity) _ hi
      intro t ht
      rw [norm_mul, norm_pow, mul_pow, ← pow_mul, Nat.mul_comm r 2]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hV.le (hlarge t ht) _) (sq_nonneg _)
    _ ≤ _ := mrt_restricted_square_le_interval hprod hT hE
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
theorem mrt_restricted_product_sum_energy_local {ι : Type*} (J : Finset ι)
    (Q R : ι → ℝ → ℂ) (hR : ∀ j ∈ J, Continuous (R j)) (A : ι → ℝ)
    {T : ℝ} (hT : 0 ≤ T) {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T)
    (hQ : ∀ j ∈ J, ∀ t ∈ E, ‖Q j t‖ ≤ A j) :
    (∫ t in E, ‖∑ j ∈ J, Q j t * R j t‖ ^ 2) ≤
      (J.card : ℝ) * ∑ j ∈ J, (A j) ^ 2 * (∫ t in E, ‖R j t‖ ^ 2) := by
  have hi (j : ι) (hj : j ∈ J) := mrt_continuous_square_integrable (hR j hj) hT hE
  calc
    _ ≤ ∫ t in E, (J.card : ℝ) * ∑ j ∈ J, (A j) ^ 2 * ‖R j t‖ ^ 2 := by
      apply setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _) _
        ((integrable_finsetSum J (fun j hj => (hi j hj).const_mul ((A j) ^ 2))).const_mul _)
      intro t ht
      apply (mrt_norm_sum_sq_le_card J (fun j => Q j t * R j t)).trans
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro j hj
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hQ j hj t ht) 2) (sq_nonneg _)
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum J (fun j hj => (hi j hj).const_mul ((A j) ^ 2))]
      simp only [integral_const_mul]
theorem mrt_short_class_cofactor_energy (P Q : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {Y N : ℕ} (hY : 0 < Y) (hN : 0 < N)
    (hbin : P ⊆ Icc Y (2 * Y)) (a : ℕ → ℂ) (ha : ∀ p ∈ P, ‖a p‖ ≤ 1)
    (F : ℕ → ℂ) (hF : OneBounded F) {u : ℝ} (hu : 1 ≤ u)
    (r : ℕ) (hpowlo : u ≤ (Y : ℝ) ^ r) (hpowhi : (Y : ℝ) ^ r ≤ u * Y)
    {T V : ℝ} (hT : 0 < T) (hV : 0 < V)
    {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T)
    (hlarge : ∀ t ∈ E, V ≤ ‖mrtExponentialPolynomial P
      (fun p => a p / (p : ℂ)) (fun p => -Real.log (p : ℝ)) t‖) :
    (∫ t in E, ‖mrtCofactorPolynomial Q F N u t‖ ^ 2) ≤
      (16 * Real.exp 10 * (T / (N : ℝ) + (2 : ℝ) ^ (r + 1) * Y) *
        (r.factorial : ℝ) ^ 2) / V ^ (2 * r) := by
  have hR : Continuous (mrtCofactorPolynomial Q F N u) := by
    have he : mrtCofactorPolynomial Q F N u =
        mrtExponentialPolynomial (Ioc ⌊(N : ℝ) / u⌋₊ ⌊(2 * N : ℝ) / u⌋₊)
          (fun n => (F n / ((finitePrimeDivisorCount Q n + 1 : ℕ) : ℂ)) / (n : ℂ))
          (fun n => -Real.log (n : ℝ)) :=
      funext (mrt_cofactor_exponential_polynomial Q F N hu)
    rw [he]
    exact mrtExponentialPolynomial_continuous _ _ _
  apply (mrt_amplified_energy _ _ (mrtExponentialPolynomial_continuous _ _ _) hR
    r hT.le hV hE hlarge).trans
  exact div_le_div_of_nonneg_right
    (mrt_short_prime_cofactor_moment P Q hP hY hN hbin a ha F hF hu r hpowlo hpowhi hT)
    (pow_nonneg hV.le _)
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
noncomputable def mrtSmallFrequencyBand {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) (j : ℕ) : Set ℝ :=
  {t | ∀ k ∈ K j, ‖Q j k t‖ ≤ A j k}
noncomputable def mrtFirstSmallBand {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) (j : ℕ) : Set ℝ :=
  mrtSmallFrequencyBand K Q A j \ ⋃ i ∈ range j, mrtSmallFrequencyBand K Q A i
noncomputable def mrtNoSmallBand {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) (J : ℕ) : Set ℝ :=
  (⋃ j ∈ range J, mrtSmallFrequencyBand K Q A j)ᶜ
theorem mrt_small_frequency_band_measurable {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ)
    (hQ : ∀ j k, Continuous (Q j k)) (j : ℕ) :
    MeasurableSet (mrtSmallFrequencyBand K Q A j) := by
  have he : mrtSmallFrequencyBand K Q A j =
      ⋂ k ∈ K j, {t | ‖Q j k t‖ ≤ A j k} := by
    ext t
    simp [mrtSmallFrequencyBand]
  rw [he]
  exact (K j).measurableSet_biInter (fun k _ =>
    (isClosed_le (hQ j k).norm continuous_const).measurableSet)
theorem mrt_first_small_band_measurable {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ)
    (hQ : ∀ j k, Continuous (Q j k)) (j : ℕ) :
    MeasurableSet (mrtFirstSmallBand K Q A j) :=
  (mrt_small_frequency_band_measurable K Q A hQ j).diff
    ((range j).measurableSet_biUnion (fun i _ =>
      mrt_small_frequency_band_measurable K Q A hQ i))
theorem mrt_no_small_band_measurable {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ)
    (hQ : ∀ j k, Continuous (Q j k)) (J : ℕ) :
    MeasurableSet (mrtNoSmallBand K Q A J) :=
  ((range J).measurableSet_biUnion (fun j _ =>
    mrt_small_frequency_band_measurable K Q A hQ j)).compl
theorem mrt_first_small_band_disjoint {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (mrtFirstSmallBand K Q A i) (mrtFirstSmallBand K Q A j) := by
  apply Set.disjoint_left.mpr
  intro t hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hj.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨mem_range.mpr hlt, hi.1⟩⟩)
  · exact hi.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨mem_range.mpr hgt, hj.1⟩⟩)
theorem mrt_frequency_partition {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) (J : ℕ) (S : Set ℝ) :
    S = (S ∩ mrtNoSmallBand K Q A J) ∪
      ⋃ j ∈ range J, S ∩ mrtFirstSmallBand K Q A j := by
  ext t
  constructor
  · intro ht
    by_cases he : ∃ j < J, t ∈ mrtSmallFrequencyBand K Q A j
    · right
      let j := Nat.find he
      have hj := Nat.find_spec he
      apply Set.mem_iUnion.mpr
      refine ⟨j, Set.mem_iUnion.mpr ⟨mem_range.mpr hj.1, ht, hj.2, ?_⟩⟩
      intro hprev
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hprev
      obtain ⟨hij, hit⟩ := Set.mem_iUnion.mp hi
      have hil : i < j := mem_range.mp hij
      exact Nat.find_min he hil ⟨hil.trans hj.1, hit⟩
    · left
      refine ⟨ht, ?_⟩
      intro hsmall
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hsmall
      obtain ⟨hjJ, hjt⟩ := Set.mem_iUnion.mp hj
      exact he ⟨j, mem_range.mp hjJ, hjt⟩
  · rintro (ht | ht)
    · exact ht.1
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ht
      obtain ⟨_, hjt⟩ := Set.mem_iUnion.mp hj
      exact hjt.1
theorem mrt_later_band_large_witness {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) {j : ℕ} (hj : 0 < j)
    {t : ℝ} (ht : t ∈ mrtFirstSmallBand K Q A j) :
    ∃ k ∈ K (j - 1), A (j - 1) k < ‖Q (j - 1) k t‖ := by
  have hn : t ∉ mrtSmallFrequencyBand K Q A (j - 1) := by
    intro hsmall
    exact ht.2 (Set.mem_iUnion.mpr ⟨j - 1,
      Set.mem_iUnion.mpr ⟨mem_range.mpr (by omega), hsmall⟩⟩)
  simp only [mrtSmallFrequencyBand, Set.mem_ofPred_eq, not_forall, not_le, exists_prop] at hn
  exact hn
theorem mrt_no_small_band_large_witness {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) {J j : ℕ} (hj : j < J)
    {t : ℝ} (ht : t ∈ mrtNoSmallBand K Q A J) :
    ∃ k ∈ K j, A j k < ‖Q j k t‖ := by
  have hn : t ∉ mrtSmallFrequencyBand K Q A j := by
    intro hsmall
    exact ht (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨mem_range.mpr hj, hsmall⟩⟩)
  simp only [mrtSmallFrequencyBand, Set.mem_ofPred_eq, not_forall, not_le, exists_prop] at hn
  exact hn
theorem mrt_frequency_partition_integral {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ)
    (hQ : ∀ j k, Continuous (Q j k)) (J : ℕ) {S : Set ℝ}
    (hS : MeasurableSet S) (f : ℝ → ℝ) (hf : IntegrableOn f S) :
    (∫ t in S, f t) = (∫ t in S ∩ mrtNoSmallBand K Q A J, f t) +
      ∑ j ∈ range J, ∫ t in S ∩ mrtFirstSmallBand K Q A j, f t := by
  let E := S ∩ mrtNoSmallBand K Q A J
  let B := fun j => S ∩ mrtFirstSmallBand K Q A j
  have hBsub (j : ℕ) : B j ⊆ S := Set.inter_subset_left
  have hBmeas (j : ℕ) : MeasurableSet (B j) :=
    hS.inter (mrt_first_small_band_measurable K Q A hQ j)
  have hBdis : Set.Pairwise (↑(range J)) (fun i j => Disjoint (B i) (B j)) := by
    intro i _ j _ hij
    exact (mrt_first_small_band_disjoint K Q A hij).mono
      Set.inter_subset_right Set.inter_subset_right
  have hsum := integral_biUnion_finset (range J) (fun j _ => hBmeas j) hBdis
    (fun j _ => hf.mono_set (hBsub j))
  have hdis : Disjoint E (⋃ j ∈ range J, B j) := by
    apply Set.disjoint_left.mpr
    intro t ht hU
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hU
    obtain ⟨hjJ, hjt⟩ := Set.mem_iUnion.mp hj
    exact ht.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hjJ, hjt.2.1⟩⟩)
  have hUsub : (⋃ j ∈ range J, B j) ⊆ S := by
    intro t ht
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ht
    obtain ⟨_, hjt⟩ := Set.mem_iUnion.mp hj
    exact hjt.1
  conv_lhs => rw [mrt_frequency_partition K Q A J S]
  rw [setIntegral_union hdis ((range J).measurableSet_biUnion (fun j _ => hBmeas j))
    (hf.mono_set Set.inter_subset_left) (hf.mono_set hUsub), hsum]
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
theorem mrt_nonnegative_integral_cover {ι : Type*} (I : Finset ι)
    (E : ι → Set ℝ) (hE : ∀ i ∈ I, MeasurableSet (E i)) {S : Set ℝ}
    (hS : MeasurableSet S) (f : ℝ → ℝ) (hf : IntegrableOn f S)
    (hf0 : ∀ t ∈ S, 0 ≤ f t) (hcover : ∀ t ∈ S, ∃ i ∈ I, t ∈ E i) :
    (∫ t in S, f t) ≤ ∑ i ∈ I, ∫ t in S ∩ E i, f t := by
  have hi (i : ι) (hmem : i ∈ I) : IntegrableOn ((E i).indicator f) S :=
    hf.indicator (hE i hmem)
  calc
    _ ≤ ∫ t in S, ∑ i ∈ I, (E i).indicator f t := by
      apply setIntegral_mono_on hf (integrable_finsetSum I hi) hS
      intro t ht
      obtain ⟨i, hiI, hit⟩ := hcover t ht
      calc
        f t = (E i).indicator f t := (Set.indicator_of_mem hit f).symm
        _ ≤ ∑ i ∈ I, (E i).indicator f t := by
          apply single_le_sum _ hiI
          intro k _
          by_cases hk : t ∈ E k
          · rw [Set.indicator_of_mem hk f]
            exact hf0 t ht
          · rw [Set.indicator_of_notMem hk f]
    _ = ∑ i ∈ I, ∫ t in S, (E i).indicator f t := integral_finsetSum I hi
    _ = _ := by
      apply sum_congr rfl
      intro i hiI
      exact setIntegral_indicator (hE i hiI)
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
noncomputable def mrtAmplificationOrder (Y u : ℝ) : ℕ :=
  ⌈Real.log u / Real.log Y⌉₊
theorem mrt_nat_pow_eq_exp {Y : ℝ} (hY : 0 < Y) (r : ℕ) :
    Y ^ r = Real.exp ((r : ℝ) * Real.log Y) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hY]
  congr 1
  ring
theorem mrt_amplification_order_bounds {Y u : ℝ} (hY : 1 < Y) (hu : 1 ≤ u) :
    u ≤ Y ^ mrtAmplificationOrder Y u ∧
      Y ^ mrtAmplificationOrder Y u ≤ u * Y ∧
      (mrtAmplificationOrder Y u : ℝ) < Real.log u / Real.log Y + 1 := by
  have hY0 : 0 < Y := by linarith
  have hu0 : 0 < u := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hquot : 0 ≤ Real.log u / Real.log Y :=
    div_nonneg (Real.log_nonneg hu) hlogY.le
  have hlo : Real.log u / Real.log Y ≤ (mrtAmplificationOrder Y u : ℝ) :=
    Nat.le_ceil _
  have hhi : (mrtAmplificationOrder Y u : ℝ) < Real.log u / Real.log Y + 1 :=
    Nat.ceil_lt_add_one hquot
  refine ⟨?_, ?_, hhi⟩
  · calc
      u = Real.exp (Real.log u) := (Real.exp_log hu0).symm
      _ ≤ Real.exp ((mrtAmplificationOrder Y u : ℝ) * Real.log Y) :=
        Real.exp_le_exp.mpr ((div_le_iff₀ hlogY).mp hlo)
      _ = _ := (mrt_nat_pow_eq_exp hY0 _).symm
  · have hh : (mrtAmplificationOrder Y u : ℝ) * Real.log Y <
        Real.log u + Real.log Y := by
      have hh := (mul_lt_mul_of_pos_right hhi hlogY)
      rw [add_mul, div_mul_cancel₀ _ hlogY.ne', one_mul] at hh
      exact hh
    calc
      _ = Real.exp ((mrtAmplificationOrder Y u : ℝ) * Real.log Y) :=
        mrt_nat_pow_eq_exp hY0 _
      _ ≤ Real.exp (Real.log u + Real.log Y) := Real.exp_le_exp.mpr hh.le
      _ = u * Y := by rw [Real.exp_add, Real.exp_log hu0, Real.exp_log hY0]
theorem mrt_short_class_cofactor_energy_chosen (P Q : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {Y N : ℕ} (hY : 1 < Y) (hN : 0 < N)
    (hbin : P ⊆ Icc Y (2 * Y)) (a : ℕ → ℂ) (ha : ∀ p ∈ P, ‖a p‖ ≤ 1)
    (F : ℕ → ℂ) (hF : OneBounded F) {u : ℝ} (hu : 1 ≤ u)
    {T V : ℝ} (hT : 0 < T) (hV : 0 < V)
    {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T)
    (hlarge : ∀ t ∈ E, V ≤ ‖mrtExponentialPolynomial P
      (fun p => a p / (p : ℂ)) (fun p => -Real.log (p : ℝ)) t‖) :
    (∫ t in E, ‖mrtCofactorPolynomial Q F N u t‖ ^ 2) ≤
      (16 * Real.exp 10 *
        (T / (N : ℝ) + (2 : ℝ) ^ (mrtAmplificationOrder Y u + 1) * Y) *
          ((mrtAmplificationOrder Y u).factorial : ℝ) ^ 2) /
        V ^ (2 * mrtAmplificationOrder Y u) := by
  obtain ⟨hlo, hhi, _⟩ := mrt_amplification_order_bounds
    (show (1 : ℝ) < Y by exact_mod_cast hY) hu
  exact mrt_short_class_cofactor_energy P Q hP (by omega) hN hbin a ha F hF hu _
    hlo hhi hT hV hE hlarge
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
theorem mrt_real_prime_bin_subset (P : Finset ℕ) {Y : ℝ}
    (hbin : ∀ p ∈ P, Y ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y) :
    P ⊆ Icc ⌈Y⌉₊ (2 * ⌈Y⌉₊) := by
  intro p hp
  refine mem_Icc.mpr ⟨Nat.ceil_le.mpr (hbin p hp).1, ?_⟩
  have hh : (p : ℝ) ≤ 2 * (⌈Y⌉₊ : ℝ) :=
    (hbin p hp).2.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil Y) (by norm_num))
  exact_mod_cast hh
theorem mrt_real_prime_bin_ceil {Y : ℝ} (hY : 1 < Y) :
    1 < ⌈Y⌉₊ ∧ Y ≤ (⌈Y⌉₊ : ℝ) ∧ (⌈Y⌉₊ : ℝ) ≤ 2 * Y ∧
      Real.log (⌈Y⌉₊ : ℝ) ≤ Real.log Y + Real.log 2 := by
  have hY0 : 0 < Y := by linarith
  have hlo : Y ≤ (⌈Y⌉₊ : ℝ) := Nat.le_ceil Y
  have hhi : (⌈Y⌉₊ : ℝ) ≤ 2 * Y := by
    have hh := Nat.ceil_lt_add_one hY0.le
    linarith
  refine ⟨Nat.lt_ceil.mpr (by simpa using hY), hlo, hhi, ?_⟩
  calc
    _ ≤ Real.log (2 * Y) := Real.log_le_log (hY0.trans_le hlo) hhi
    _ = _ := by rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hY0.ne']; ring
theorem mrt_real_short_class_cofactor_energy (P Q : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {Y : ℝ} (hY : 1 < Y)
    (hbin : ∀ p ∈ P, Y ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y)
    {N : ℕ} (hN : 0 < N) (a : ℕ → ℂ) (ha : ∀ p ∈ P, ‖a p‖ ≤ 1)
    (F : ℕ → ℂ) (hF : OneBounded F) {u : ℝ} (hu : 1 ≤ u)
    {T V : ℝ} (hT : 0 < T) (hV : 0 < V)
    {E : Set ℝ} (hE : E ⊆ Set.Ioc (-T) T)
    (hlarge : ∀ t ∈ E, V ≤ ‖mrtExponentialPolynomial P
      (fun p => a p / (p : ℂ)) (fun p => -Real.log (p : ℝ)) t‖) :
    (∫ t in E, ‖mrtCofactorPolynomial Q F N u t‖ ^ 2) ≤
      (16 * Real.exp 10 *
        (T / (N : ℝ) + (2 : ℝ) ^ (mrtAmplificationOrder ⌈Y⌉₊ u + 1) * ⌈Y⌉₊) *
          ((mrtAmplificationOrder ⌈Y⌉₊ u).factorial : ℝ) ^ 2) /
        V ^ (2 * mrtAmplificationOrder ⌈Y⌉₊ u) := by
  exact mrt_short_class_cofactor_energy_chosen P Q hP
    (mrt_real_prime_bin_ceil hY).1 hN
    (mrt_real_prime_bin_subset P hbin) a ha F hF hu hT hV hE hlarge
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
theorem mrt_witnessed_cofactor_energy {κ β : Type*}
    (K : Finset κ) (Q : κ → ℝ → ℂ) (A lower : κ → ℝ)
    (P : Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F)
    {N : ℕ} (hN : 0 < N) (hlower : ∀ k ∈ K, 1 ≤ lower k)
    (B : Finset β) (Pprev : β → Finset ℕ) (Y : β → ℝ)
    (hY : ∀ b ∈ B, 1 < Y b)
    (hPprev : ∀ b ∈ B, ∀ p ∈ Pprev b, p.Prime)
    (hprevbin : ∀ b ∈ B, ∀ p ∈ Pprev b, Y b ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y b)
    (a : β → ℕ → ℂ) (ha : ∀ b ∈ B, ∀ p ∈ Pprev b, ‖a b p‖ ≤ 1)
    (V : β → ℝ) (hV : ∀ b ∈ B, 0 < V b)
    {T : ℝ} (hT : 0 < T) {S : Set ℝ} (hS : MeasurableSet S)
    (hST : S ⊆ Set.Ioc (-T) T) (hQ : ∀ k ∈ K, Continuous (Q k))
    (hsmall : ∀ k ∈ K, ∀ t ∈ S, ‖Q k t‖ ≤ A k)
    (hcover : ∀ t ∈ S, ∃ b ∈ B, V b ≤
      ‖mrtExponentialPolynomial (Pprev b) (fun p => a b p / (p : ℂ))
        (fun p => -Real.log (p : ℝ)) t‖) :
    (∫ t in S, ‖∑ k ∈ K, Q k t * mrtCofactorPolynomial P F N (lower k) t‖ ^ 2) ≤
      ∑ b ∈ B, (K.card : ℝ) * ∑ k ∈ K, (A k) ^ 2 *
        ((16 * Real.exp 10 *
          (T / (N : ℝ) + (2 : ℝ) ^ (mrtAmplificationOrder ⌈Y b⌉₊ (lower k) + 1) * ⌈Y b⌉₊) *
            ((mrtAmplificationOrder ⌈Y b⌉₊ (lower k)).factorial : ℝ) ^ 2) /
          (V b) ^ (2 * mrtAmplificationOrder ⌈Y b⌉₊ (lower k))) := by
  let R : κ → ℝ → ℂ := fun k => mrtCofactorPolynomial P F N (lower k)
  let G : ℝ → ℂ := fun t => ∑ k ∈ K, Q k t * R k t
  let E : β → Set ℝ := fun b => {t | V b ≤
    ‖mrtExponentialPolynomial (Pprev b) (fun p => a b p / (p : ℂ))
      (fun p => -Real.log (p : ℝ)) t‖}
  have hR (k : κ) (hk : k ∈ K) : Continuous (R k) := by
    have he : R k = mrtExponentialPolynomial
        (Ioc ⌊(N : ℝ) / lower k⌋₊ ⌊(2 * N : ℝ) / lower k⌋₊)
        (fun n => (F n / ((finitePrimeDivisorCount P n + 1 : ℕ) : ℂ)) / (n : ℂ))
        (fun n => -Real.log (n : ℝ)) :=
      funext (mrt_cofactor_exponential_polynomial P F N (hlower k hk))
    rw [he]
    exact mrtExponentialPolynomial_continuous _ _ _
  have hG : Continuous G := continuous_finsetSum K (fun k hk => (hQ k hk).mul (hR k hk))
  have hE (b : β) : MeasurableSet (E b) :=
    (isClosed_le continuous_const
      (mrtExponentialPolynomial_continuous _ _ _).norm).measurableSet
  have hiG : IntegrableOn (fun t => ‖G t‖ ^ 2) S :=
    mrt_continuous_square_integrable hG hT.le hST
  change (∫ t in S, ‖G t‖ ^ 2) ≤ _
  apply (mrt_nonnegative_integral_cover B E (fun b _ => hE b) hS
    (fun t => ‖G t‖ ^ 2) hiG (fun _ _ => sq_nonneg _) hcover).trans
  apply sum_le_sum
  intro b hb
  change (∫ t in S ∩ E b, ‖∑ k ∈ K, Q k t * R k t‖ ^ 2) ≤ _
  have hsub : S ∩ E b ⊆ Set.Ioc (-T) T := Set.inter_subset_left.trans hST
  apply (mrt_restricted_product_sum_energy_local K Q R hR A hT.le hsub
    (fun k hk t ht => hsmall k hk t ht.1)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact mrt_real_short_class_cofactor_energy (Pprev b) P (hPprev b hb) (hY b hb)
    (hprevbin b hb) hN (a b) (ha b hb) F hF (hlower k hk) hT (hV b hb)
    hsub (fun t ht => ht.2)
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
theorem mrt_general_typical_witnessed_energy {ι κ β : Type*} [DecidableEq κ]
    (J : Finset ι) (P : ι → Finset ℕ)
    (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) P) {j : ι} (hj : j ∈ J)
    (K : Finset κ) (bin : ℕ → κ) (hbin : ∀ p ∈ P j, bin p ∈ K)
    (lower : κ → ℝ) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P j, lower (bin p) ≤ p ∧ (p : ℝ) ≤ δ * lower (bin p))
    (hlow : ∀ k ∈ K, 1 ≤ lower k)
    (F : ℕ → ℂ)
    (hF : Multiplicative F)
    (hFb : OneBounded F)
    (B : Finset β) (Pprev : β → Finset ℕ) (Y : β → ℝ)
    (hY : ∀ b ∈ B, 1 < Y b)
    (hprev : ∀ b ∈ B, ∀ p ∈ Pprev b, p.Prime)
    (hprevbin : ∀ b ∈ B, ∀ p ∈ Pprev b, Y b ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y b)
    (V : β → ℝ) (hV : ∀ b ∈ B, 0 < V b)
    {T : ℝ} (hT : 0 < T) {E : Set ℝ} (hE : MeasurableSet E)
    (hET : E ⊆ Set.Ioc (-T) T) (A : κ → ℝ)
    (hsmall : ∀ k ∈ K, ∀ t ∈ E,
      ‖mrtExponentialPolynomial ((P j).filter (fun p => bin p = k))
        (fun p => F p / (p : ℂ)) (fun p => -Real.log (p : ℝ)) t‖ ≤ A k)
    (hcover : ∀ t ∈ E, ∃ b ∈ B, V b ≤
      ‖mrtExponentialPolynomial (Pprev b) (fun p => F p / (p : ℂ))
        (fun p => -Real.log (p : ℝ)) t‖) :
    (∫ t in E, ‖mrtDyadicPolynomial (mrtTypicalCoefficient J P F) N t‖ ^ 2) ≤
      2816 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P j, 1 / (p : ℝ) ^ 2) +
          (∑ p ∈ P j, 1 / (p : ℝ) ^ 2) ^ 2 + (δ - 1)) +
      2 * ∑ b ∈ B, (K.card : ℝ) * ∑ k ∈ K, (A k) ^ 2 *
        ((16 * Real.exp 10 *
          (T / (N : ℝ) + (2 : ℝ) ^ (mrtAmplificationOrder ⌈Y b⌉₊ (lower k) + 1) * ⌈Y b⌉₊) *
            ((mrtAmplificationOrder ⌈Y b⌉₊ (lower k)).factorial : ℝ) ^ 2) /
          (V b) ^ (2 * mrtAmplificationOrder ⌈Y b⌉₊ (lower k))) := by
  let C := mrtTypicalCoefficient (J.erase j) P F
  let Q : κ → ℝ → ℂ := fun k =>
    mrtExponentialPolynomial ((P j).filter (fun p => bin p = k))
      (fun p => F p / (p : ℂ)) (fun p => -Real.log (p : ℝ))
  let G : ℝ → ℂ := fun t => ∑ k ∈ K, Q k t * mrtCofactorPolynomial (P j) C N (lower k) t
  let D := mrtDyadicPolynomial (mrtTypicalCoefficient J P F) N
  have hG : Continuous G := continuous_finsetSum K (fun k _ =>
    (mrtExponentialPolynomial_continuous _ _ _).mul
      (mrtCofactorPolynomial_continuous (P j) C N (lower k)))
  have hc := mrt_witnessed_cofactor_energy K Q A lower (P j) C
    (mrtTypicalCoefficient_oneBounded _ _ _ hFb) hN hlow B Pprev Y hY hprev hprevbin
    (fun _ => F) (fun b hb p hp => hFb p (hprev b hb p hp).pos) V hV hT hE hET
    (fun _ _ => mrtExponentialPolynomial_continuous _ _ _) hsmall hcover
  change (∫ t in E, ‖G t‖ ^ 2) ≤ _ at hc
  have herr := mrt_typical_general_prime_mean_square J P hP hdis hj
    (fun p => lower (bin p)) hN hδ hδ2 hL F hF hFb hT
  simp_rw [mrt_extracted_prime_bins K (P j) bin hbin lower N F
    (mrtTypicalCoefficient (J.erase j) P F)] at herr
  change (∫ t in -T..T, ‖D t - G t‖ ^ 2) ≤ _ at herr
  apply (mrt_restricted_energy_split D G
    (mrtExponentialPolynomial_continuous _ _ _) hG hT.le hET).trans
  have hh := add_le_add (mul_le_mul_of_nonneg_left herr (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2))
  convert hh using 1; ring
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset MeasureTheory
open TwoPointCorrelations
structure MellinPrimeBands where
  primes : ℕ → Finset ℕ
  bins : ℕ → Finset ℕ
  bin : ℕ → ℕ → ℕ
  lower : ℕ → ℕ → ℝ
  resolution : ℕ → ℝ
  threshold : ℕ → ℕ → ℝ
namespace MellinPrimeBands
noncomputable def polynomial (D : MellinPrimeBands) (f : ℕ → ℂ)
    (j k : ℕ) (t : ℝ) : ℂ :=
  mrtExponentialPolynomial ((D.primes j).filter (fun p => D.bin j p = k))
    (fun p => f p / (p : ℂ)) (fun p => -Real.log (p : ℝ)) t
structure Valid (D : MellinPrimeBands) (J N : ℕ) : Prop where
  prime : ∀ j ∈ range J, ∀ p ∈ D.primes j, p.Prime
  disjoint : Set.PairwiseDisjoint (range J : Set ℕ) D.primes
  bin_mem : ∀ j ∈ range J, ∀ p ∈ D.primes j, D.bin j p ∈ D.bins j
  resolution_one : ∀ j ∈ range J, 1 ≤ D.resolution j
  resolution_two : ∀ j ∈ range J, D.resolution j ≤ 2
  prime_bounds : ∀ j ∈ range J, ∀ p ∈ D.primes j,
    D.lower j (D.bin j p) ≤ p ∧ (p : ℝ) ≤ D.resolution j * D.lower j (D.bin j p)
  lower_two : ∀ j ∈ range J, ∀ k ∈ D.bins j, 2 ≤ D.lower j k
  upper : ∀ j ∈ range J, ∀ k ∈ D.bins j, 2 ≤ (N : ℝ) / D.lower j k
  threshold_pos : ∀ j ∈ range J, ∀ k ∈ D.bins j, 0 < D.threshold j k
noncomputable def extractionCost (D : MellinPrimeBands) (j N : ℕ) (T : ℝ) : ℝ :=
  2816 * Real.exp 1 * (T / N + 1) *
    ((∑ p ∈ D.primes j, 1 / (p : ℝ)^2) +
      (∑ p ∈ D.primes j, 1 / (p : ℝ)^2)^2 + (D.resolution j - 1))
noncomputable def initialCost (D : MellinPrimeBands) (N : ℕ) (T : ℝ) : ℝ :=
  64 * Real.exp 1 * ((D.bins 0).card : ℝ) *
    ∑ k ∈ D.bins 0, (D.threshold 0 k)^2 * (T * D.lower 0 k / N + 1)
noncomputable def laterCost (D : MellinPrimeBands) (j N : ℕ) (T : ℝ) : ℝ :=
  2 * ∑ b ∈ D.bins (j-1), ((D.bins j).card : ℝ) *
    ∑ k ∈ D.bins j, (D.threshold j k)^2 *
      ((16 * Real.exp 10 *
        (T / N + (2 : ℝ)^(mrtAmplificationOrder ⌈D.lower (j-1) b⌉₊ (D.lower j k)+1) *
          ⌈D.lower (j-1) b⌉₊) *
        ((mrtAmplificationOrder ⌈D.lower (j-1) b⌉₊ (D.lower j k)).factorial : ℝ)^2) /
        (D.threshold (j-1) b)^(2*mrtAmplificationOrder ⌈D.lower (j-1) b⌉₊ (D.lower j k)))
theorem angular_eq_dyadic (f : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    angularMellinPolynomial (Ioc N (2*N)) f t = mrtDyadicPolynomial f N t := rfl
theorem polynomial_continuous (D : MellinPrimeBands) (f : ℕ → ℂ) (j k : ℕ) :
    Continuous (D.polynomial f j k) := mrtExponentialPolynomial_continuous _ _ _
theorem firstSmallBand_energy_le (D : MellinPrimeBands) {J N : ℕ}
    (hD : D.Valid J N) (hJ : 0 < J) (hN : 0 < N)
    (f : ℕ → ℂ) (hf : Multiplicative f) (hb : OneBounded f)
    {T : ℝ} (hT : 0 < T) {S : Set ℝ} (hS : S ⊆ Set.Ioc (-T) T) :
    (∫ t in S ∩ mrtFirstSmallBand D.bins (D.polynomial f) D.threshold 0,
      ‖mrtDyadicPolynomial (mrtTypicalCoefficient (range J) D.primes f) N t‖^2) ≤
      D.extractionCost 0 N T + D.initialCost N T := by
  have hj : 0 ∈ range J := mem_range.mpr hJ
  apply mrt_general_typical_small_prime_energy (range J) D.primes hD.prime hD.disjoint hj
    (D.bins 0) (D.bin 0) (hD.bin_mem 0 hj) (D.lower 0) hN
    (hD.resolution_one 0 hj) (hD.resolution_two 0 hj) (hD.prime_bounds 0 hj)
    (fun k hk => le_trans (by norm_num) (hD.lower_two 0 hj k hk))
    (hD.upper 0 hj) f hf hb hT _ (Set.inter_subset_left.trans hS)
  intro k hk t ht
  exact ht.2.1 k hk
theorem laterSmallBand_energy_le (D : MellinPrimeBands) {J N j : ℕ}
    (hD : D.Valid J N) (hj : j ∈ range J) (hj0 : 0 < j) (hN : 0 < N)
    (f : ℕ → ℂ) (hf : Multiplicative f) (hb : OneBounded f)
    {T : ℝ} (hT : 0 < T) {S : Set ℝ} (hSm : MeasurableSet S)
    (hS : S ⊆ Set.Ioc (-T) T) :
    (∫ t in S ∩ mrtFirstSmallBand D.bins (D.polynomial f) D.threshold j,
      ‖mrtDyadicPolynomial (mrtTypicalCoefficient (range J) D.primes f) N t‖^2) ≤
      D.extractionCost j N T + D.laterCost j N T := by
  have hp : j-1 ∈ range J := mem_range.mpr (by have := mem_range.mp hj; omega)
  apply mrt_general_typical_witnessed_energy (range J) D.primes hD.prime hD.disjoint hj
    (D.bins j) (D.bin j) (hD.bin_mem j hj) (D.lower j) hN
    (hD.resolution_one j hj) (hD.resolution_two j hj) (hD.prime_bounds j hj)
    (fun k hk => le_trans (by norm_num) (hD.lower_two j hj k hk)) f hf hb
    (D.bins (j-1)) (fun b => (D.primes (j-1)).filter (fun p => D.bin (j-1) p = b))
    (D.lower (j-1)) (fun b hb => lt_of_lt_of_le (by norm_num) (hD.lower_two _ hp b hb))
    (fun b _ p hpb => hD.prime _ hp p (mem_filter.mp hpb).1) ?_
    (D.threshold (j-1)) (hD.threshold_pos _ hp) hT
    (hSm.inter (mrt_first_small_band_measurable _ _ _ (D.polynomial_continuous f) j))
    (Set.inter_subset_left.trans hS) (D.threshold j) ?_ ?_
  · intro b _ p hpb
    obtain ⟨hmem, heq⟩ := mem_filter.mp hpb
    have hbounds := hD.prime_bounds (j-1) hp p hmem
    rw [heq] at hbounds
    exact ⟨hbounds.1, hbounds.2.trans (mul_le_mul_of_nonneg_right
      (hD.resolution_two _ hp) (by have := hD.lower_two _ hp b (heq ▸ hD.bin_mem _ hp p hmem); linarith))⟩
  · intro k hk t ht
    exact ht.2.1 k hk
  · intro t ht
    obtain ⟨b, hb, hlarge⟩ := mrt_later_band_large_witness D.bins (D.polynomial f)
      D.threshold hj0 ht.2
    exact ⟨b, hb, hlarge.le⟩
theorem partition_energy_le (D : MellinPrimeBands) {J N : ℕ}
    (hD : D.Valid J N) (hN : 0 < N)
    (f : ℕ → ℂ) (hf : Multiplicative f) (hb : OneBounded f)
    {T : ℝ} (hT : 0 < T) {S : Set ℝ} (hSm : MeasurableSet S)
    (hS : S ⊆ Set.Ioc (-T) T) :
    (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N))
      (mrtTypicalCoefficient (range J) D.primes f) t‖^2) ≤
    (∫ t in S ∩ mrtNoSmallBand D.bins (D.polynomial f) D.threshold J,
      ‖angularMellinPolynomial (Ioc N (2*N))
        (mrtTypicalCoefficient (range J) D.primes f) t‖^2) +
    ∑ j ∈ range J, (D.extractionCost j N T +
      if j = 0 then D.initialCost N T else D.laterCost j N T) := by
  simp_rw [angular_eq_dyadic]
  rw [mrt_frequency_partition_integral D.bins (D.polynomial f) D.threshold
    (D.polynomial_continuous f) J hSm
    (fun t => ‖mrtDyadicPolynomial (mrtTypicalCoefficient (range J) D.primes f) N t‖^2)
    (mrt_continuous_square_integrable (mrtExponentialPolynomial_continuous _ _ _) hT.le hS)]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro j hj
  split_ifs with hj0
  · subst j
    exact D.firstSmallBand_energy_le hD (mem_range.mp hj) hN f hf hb hT hS
  · exact D.laterSmallBand_energy_le hD hj (Nat.pos_of_ne_zero hj0) hN f hf hb hT hSm hS
end MellinPrimeBands
end JointDickman
end OAI
end
