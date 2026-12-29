/-
Apache-2.0 (see ../../LICENSES/Apache-2.0.txt). Adapted for Lean 4.37.1 from
CGandGameEngineLearner/goldbach-proofs@99902c2bc14b6f097f42b8fc63f0ecc4a78bc697,
lean/Conjectures/Erdos/P1201.lean by kingsznhone, lines 5051–5271, 8212–8643, 18379–18416.
Extracted sections, module boundaries and local API repairs for Erdős #1122.

Adapted under Apache-2.0 from OpenAI math revision
3344da59991ed94f9ba711217b29c1d760badfa6,
PrimeNumberTheoremAnd MertensClassical, and Chojecki 2026.
-/
module

public import Erdos1122.Intervals.AffineSieve
public import Erdos1122.Intervals.Mertens
public import Erdos1122.Intervals.PrimeMeans

@[expose] public section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open scoped Topology

section
namespace OAI
namespace TwoPointCorrelations
open Finset
theorem sievePrimesUpTo_eq_Ioc (x : ℝ) :
    sievePrimesUpTo x = (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
  ext p
  simp only [sievePrimesUpTo, mem_filter, mem_Iic, mem_Ioc]
  constructor
  · rintro ⟨hp, hprime⟩
    exact ⟨⟨hprime.pos, hp⟩, hprime⟩
  · rintro ⟨⟨_, hp⟩, hprime⟩
    exact ⟨hp, hprime⟩
theorem primeReciprocalInput : PrimeReciprocalInput := by
  obtain ⟨C, hC⟩ := ExternalArithmetic.Mertens.sum_prime_div_eq_log_log
  refine ⟨C, fun x hx => ?_⟩
  rw [sievePrimesUpTo_eq_Ioc]
  exact hC x hx
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def mrtPrimeBand (P Q : ℝ) : Finset ℕ :=
  sievePrimesUpTo Q \ sievePrimesUpTo P
theorem mrt_sievePrimesUpTo_mono {P Q : ℝ} (hPQ : P ≤ Q) :
    sievePrimesUpTo P ⊆ sievePrimesUpTo Q := by
  intro p hp
  rcases mem_filter.mp hp with ⟨hp, hprime⟩
  exact mem_filter.mpr ⟨mem_Iic.mpr ((mem_Iic.mp hp).trans (Nat.floor_mono hPQ)), hprime⟩
theorem mrtPrimeBand_prime {P Q : ℝ} {p : ℕ} (hp : p ∈ mrtPrimeBand P Q) : p.Prime :=
  sievePrimesUpTo_prime Q p (mem_sdiff.mp hp).1
theorem mrtPrimeBand_bounds {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    {p : ℕ} (hp : p ∈ mrtPrimeBand P Q) : P < p ∧ (p : ℝ) ≤ Q := by
  have hpQ := (mem_sdiff.mp hp).1
  have hpP := (mem_sdiff.mp hp).2
  refine ⟨?_, sievePrimesUpTo_le Q hQ p hpQ⟩
  by_contra hnot
  have hple : (p : ℝ) ≤ P := le_of_not_gt hnot
  exact hpP (mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff hP).mpr hple),
    mrtPrimeBand_prime hp⟩)
theorem mrtPrimeBand_mass {P Q : ℝ} (hPQ : P ≤ Q) :
    (∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ)) =
      (∑ p ∈ sievePrimesUpTo Q, 1 / (p : ℝ)) -
        ∑ p ∈ sievePrimesUpTo P, 1 / (p : ℝ) := by
  exact sum_sdiff_eq_sub (f := fun p : ℕ => (1 : ℝ) / p) (mrt_sievePrimesUpTo_mono hPQ)
theorem mrt_prime_band_mertens : ∃ C : ℝ, 0 ≤ C ∧
    ∀ P Q : ℝ, 2 ≤ P → P ≤ Q →
      |(∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ)) -
        (Real.log (Real.log Q) - Real.log (Real.log P))| ≤ C := by
  obtain ⟨C, hC⟩ := primeReciprocalInput
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 2 (by norm_num))
  refine ⟨2 * C, by positivity, ?_⟩
  intro P Q hP hPQ
  rw [mrtPrimeBand_mass hPQ]
  have hQ := hP.trans hPQ
  have he : (∑ p ∈ sievePrimesUpTo Q, 1 / (p : ℝ)) -
      (∑ p ∈ sievePrimesUpTo P, 1 / (p : ℝ)) -
      (Real.log (Real.log Q) - Real.log (Real.log P)) =
      ((∑ p ∈ sievePrimesUpTo Q, 1 / (p : ℝ)) - Real.log (Real.log Q)) -
      ((∑ p ∈ sievePrimesUpTo P, 1 / (p : ℝ)) - Real.log (Real.log P)) := by ring
  rw [he]
  exact (abs_sub _ _).trans (by linarith [hC Q hQ, hC P hP])
theorem mrt_prime_band_product : ∃ C : ℝ, 0 < C ∧
    ∀ P Q : ℝ, 2 ≤ P → P ≤ Q →
      Real.exp (-(∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ))) ≤
        C * Real.log P / Real.log Q := by
  obtain ⟨C, hC0, hC⟩ := mrt_prime_band_mertens
  refine ⟨Real.exp C, Real.exp_pos C, ?_⟩
  intro P Q hP hPQ
  have hP1 : 1 < P := lt_of_lt_of_le (by norm_num) hP
  have hQ1 : 1 < Q := hP1.trans_le hPQ
  have hm := (abs_le.mp (hC P Q hP hPQ)).1
  calc
    _ ≤ Real.exp (C + Real.log (Real.log P) - Real.log (Real.log Q)) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = _ := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_log (Real.log_pos hP1),
        Real.exp_log (Real.log_pos hQ1)]
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def halaszMertensConstant : ℝ := Real.log 4 + 4
theorem halaszMertensConstant_nonneg : 0 ≤ halaszMertensConstant := by
  unfold halaszMertensConstant
  positivity
theorem halasz_prime_prefix_mass {x : ℝ} (hx : 1 ≤ x) :
    |(∑ p ∈ sievePrimesUpTo x, Real.log (p : ℝ) / p) - Real.log x| ≤
      halaszMertensConstant := by
  rw [sievePrimesUpTo_eq_Ioc]
  exact ExternalArithmetic.Mertens.sum_log_prime_div_eq_log hx
theorem halasz_prime_band_mass {P Q : ℝ} (hPQ : P ≤ Q) :
    (∑ p ∈ mrtPrimeBand P Q, Real.log (p : ℝ) / p) =
      (∑ p ∈ sievePrimesUpTo Q, Real.log (p : ℝ) / p) -
        ∑ p ∈ sievePrimesUpTo P, Real.log (p : ℝ) / p := by
  exact sum_sdiff_eq_sub (f := fun p : ℕ => Real.log (p : ℝ) / p)
    (mrt_sievePrimesUpTo_mono hPQ)
theorem halasz_prime_band_mertens {P Q : ℝ} (hP : 1 ≤ P) (hPQ : P ≤ Q) :
    |(∑ p ∈ mrtPrimeBand P Q, Real.log (p : ℝ) / p) -
        (Real.log Q - Real.log P)| ≤ 2 * halaszMertensConstant := by
  rw [halasz_prime_band_mass hPQ]
  have he : (∑ p ∈ sievePrimesUpTo Q, Real.log (p : ℝ) / p) -
      (∑ p ∈ sievePrimesUpTo P, Real.log (p : ℝ) / p) -
      (Real.log Q - Real.log P) =
      ((∑ p ∈ sievePrimesUpTo Q, Real.log (p : ℝ) / p) - Real.log Q) -
      ((∑ p ∈ sievePrimesUpTo P, Real.log (p : ℝ) / p) - Real.log P) := by ring
  rw [he]
  exact (abs_sub _ _).trans (by
    linarith [halasz_prime_prefix_mass hP, halasz_prime_prefix_mass (hP.trans hPQ)])
theorem halasz_prime_prefix_mass_le {x : ℝ} (hx : 1 ≤ x) :
    (∑ p ∈ sievePrimesUpTo x, Real.log (p : ℝ) / p) ≤
      Real.log x + halaszMertensConstant := by
  linarith [(abs_le.mp (halasz_prime_prefix_mass hx)).2]
theorem halasz_prime_band_mass_le {P Q : ℝ} (hP : 1 ≤ P) (hPQ : P ≤ Q) :
    (∑ p ∈ mrtPrimeBand P Q, Real.log (p : ℝ) / p) ≤
      Real.log Q - Real.log P + 2 * halaszMertensConstant := by
  linarith [(abs_le.mp (halasz_prime_band_mertens hP hPQ)).2]
theorem halasz_upper_half_prime_mass {x : ℝ} (hx : 2 ≤ x) :
    (∑ p ∈ mrtPrimeBand (x / 2) x, Real.log (p : ℝ) / p) ≤
      Real.log 2 + 2 * halaszMertensConstant := by
  have hx0 : 0 < x := by linarith
  have hm := halasz_prime_band_mass_le (P := x / 2) (Q := x)
    (by linarith) (by linarith)
  rw [Real.log_div (ne_of_gt hx0) (by norm_num)] at hm
  linarith
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
theorem halasz_mem_prime_band {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {p : ℕ} (hp : p.Prime) (hap : a < p) (hpb : (p : ℝ) ≤ b) :
    p ∈ mrtPrimeBand a b := by
  apply mem_sdiff.mpr
  constructor
  · exact mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff hb).mpr hpb), hp⟩
  · intro h
    have hpa := (Nat.le_floor_iff ha).mp (mem_Iic.mp (mem_filter.mp h).1)
    linarith
theorem halasz_log_band_endpoints {X v : ℝ} (hX : 0 < X)
    {p : ℕ} (hp : p.Prime)
    (hlo : v ≤ Real.log (X / p)) (hhi : Real.log (X / p) < 2 * v) :
    X / Real.exp (2 * v) < p ∧ (p : ℝ) ≤ X / Real.exp v := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hxquot : 0 < X / p := div_pos hX hp0
  have hexlo : Real.exp v ≤ X / p := (Real.le_log_iff_exp_le hxquot).mp hlo
  have hexhi : X / p < Real.exp (2 * v) := (Real.log_lt_iff_lt_exp hxquot).mp hhi
  constructor
  · apply (div_lt_iff₀ (Real.exp_pos _)).mpr
    have h := (div_lt_iff₀ hp0).mp hexhi
    nlinarith
  · apply (le_div_iff₀ (Real.exp_pos _)).mpr
    have h := (le_div_iff₀ hp0).mp hexlo
    nlinarith
theorem halasz_log_band_mass {X v : ℝ} (hX : 0 < X) (hv : 0 < v)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧
      v ≤ Real.log (X / p) ∧ Real.log (X / p) < 2 * v) :
    (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ v + 2 * halaszMertensConstant := by
  let a := max 1 (X / Real.exp (2 * v))
  let b := X / Real.exp v
  have hb0 : 0 < b := div_pos hX (Real.exp_pos _)
  by_cases hb : 1 ≤ b
  · have hlower : X / Real.exp (2 * v) ≤ b :=
      div_le_div_of_nonneg_left hX.le (Real.exp_pos _)
        (Real.exp_le_exp.mpr (by linarith))
    have ha : 1 ≤ a := le_max_left _ _
    have hab : a ≤ b := max_le hb hlower
    have hsub : P ⊆ mrtPrimeBand a b := by
      intro p hp
      obtain ⟨hprime, hlo, hhi⟩ := hP p hp
      obtain ⟨hpa, hpb⟩ := halasz_log_band_endpoints hX hprime hlo hhi
      exact halasz_mem_prime_band (by dsimp [a]; positivity) hb0.le hprime
        (max_lt (by exact_mod_cast hprime.one_lt) hpa) hpb
    have hsum := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log (p : ℝ) / p)
      hsub (fun p hp _ =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (mrtPrimeBand_prime hp).one_le))
        (Nat.cast_nonneg _))
    have hlog : Real.log b - Real.log a ≤ v := by
      have hloga : Real.log (X / Real.exp (2 * v)) ≤ Real.log a :=
        Real.log_le_log (div_pos hX (Real.exp_pos _)) (le_max_right _ _)
      rw [Real.log_div hX.ne' (Real.exp_ne_zero _), Real.log_exp] at hloga
      dsimp [b]
      rw [Real.log_div hX.ne' (Real.exp_ne_zero _), Real.log_exp]
      linarith
    exact hsum.trans ((halasz_prime_band_mass_le ha hab).trans (by linarith))
  · have hempty : P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hprime, hlo, hhi⟩ := hP p hp
      have hpb := (halasz_log_band_endpoints hX hprime hlo hhi).2
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
      linarith
    rw [hempty, sum_empty]
    exact add_nonneg hv.le (mul_nonneg (by norm_num) halaszMertensConstant_nonneg)
theorem halasz_log_band_mass_linear {X v : ℝ} (hX : 0 < X) (hv : Real.log 2 ≤ v)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧
      v ≤ Real.log (X / p) ∧ Real.log (X / p) < 2 * v) :
    (∑ p ∈ P, Real.log (p : ℝ) / p) ≤
      (1 + 2 * halaszMertensConstant / Real.log 2) * v := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (halasz_log_band_mass hX (htwo.trans_le hv) P hP).trans
  have hm := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ 2 * halaszMertensConstant / Real.log 2 from
      div_nonneg (mul_nonneg (by norm_num) halaszMertensConstant_nonneg) htwo.le)
  rw [div_mul_cancel₀ _ htwo.ne'] at hm
  nlinarith
end TwoPointCorrelations
end OAI
end

section
namespace OAI
namespace Erdos970
section
namespace ErdosPrimeInputs.PrimeProductOmissions
open Finset
open NumberTheoryLean.LargePrimeDeletion SubsetPrimeSieve MertensStrong
noncomputable def reducedPrimes (z q : ℕ) : Finset ℕ := cutoffPrimes z \ q.primeFactors
theorem factor_bounds {p : ℕ} (hp : p.Prime) :
    0 < 1 - (p : ℝ)⁻¹ ∧ 1 - (p : ℝ)⁻¹ ≤ 1 := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1), sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _))⟩
theorem totient_euler (q : ℕ) : (q.totient : ℝ) = (q : ℝ) * euler q.primeFactors := by
  unfold euler
  have h := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors q)
  push_cast at h
  exact h
theorem euler_omissions_le (P : Finset ℕ) (q : ℕ) (hq : 0 < q)
    (hP : ∀ p ∈ P, p.Prime) : euler (P \ q.primeFactors) ≤ euler P * q / q.totient := by
  have hQ : ∀ p ∈ q.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hsmall : euler q.primeFactors ≤ euler (P ∩ q.primeFactors) := by
    apply prod_le_prod_of_subset_of_le_one₀ inter_subset_right
    · intro p hp
      exact (factor_bounds (hQ p hp)).1.le
    · intro p hp _
      exact (factor_bounds (hQ p hp)).2
  have hdiff : P \ (P ∩ q.primeFactors) = P \ q.primeFactors := by
    ext p
    simp
  have hprod : euler (P \ q.primeFactors) * euler (P ∩ q.primeFactors) = euler P := by
    unfold euler
    rw [← hdiff]
    exact prod_sdiff inter_subset_left
  have he : euler (P \ q.primeFactors) * euler q.primeFactors ≤ euler P :=
    (mul_le_mul_of_nonneg_left hsmall
      (euler_pos (fun p hp => hP p (mem_sdiff.mp hp).1)).le).trans_eq hprod
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have htR : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  apply (le_div_iff₀ htR).mpr
  rw [totient_euler q]
  nlinarith [mul_le_mul_of_nonneg_right he hqR.le]
theorem cutoff_euler_eq (x : ℝ) : euler (cutoffPrimes ⌊x⌋₊) = primeProduct x := by
  have hs : cutoffPrimes ⌊x⌋₊ = (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
    ext p
    simp only [mem_cutoffPrimes,mem_filter,mem_Ioc]
    constructor
    · rintro ⟨hp,hle⟩
      exact ⟨⟨hp.pos,hle⟩,hp⟩
    · rintro ⟨⟨_,hle⟩,hp⟩
      exact ⟨hp,hle⟩
  unfold euler primeProduct
  rw [hs]
  simp only [one_div]
theorem prime_product_upper : ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → primeProduct x ≤ C / Real.log x := by
  have ht : Filter.Tendsto ExternalArithmetic.Mertens.E₃ Filter.atTop (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp ExternalArithmetic.Mertens.E₃.bound'
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  refine ⟨Real.exp (-Real.eulerMascheroniConstant) * Real.exp 1,
    max x₀ 2, by positivity, le_max_right _ _, ?_⟩
  intro x hx
  have hx2 : 2 ≤ x := (le_max_right x₀ 2).trans hx
  have hx1 : 1 < x := by linarith
  have hE : ExternalArithmetic.Mertens.E₃ x < 1 := hx₀ x ((le_max_left x₀ 2).trans hx)
  rw [primeProduct, ExternalArithmetic.Mertens.prod_one_minus_div_prime_eq hx1]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE.le) (Real.exp_pos _).le)
    (Real.log_pos hx1).le
theorem reduced_product_upper : ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ q : ℕ, 0 < q →
      euler (reducedPrimes ⌊x⌋₊ q) ≤ C * ((q : ℝ) / q.totient) / Real.log x := by
  obtain ⟨C,x₀,hC,hx₀,h⟩ := prime_product_upper
  refine ⟨C,x₀,hC,hx₀,?_⟩
  intro x hx q hq
  have ht0 : 0 ≤ (q.totient : ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ euler (cutoffPrimes ⌊x⌋₊) * q / q.totient :=
      euler_omissions_le _ q hq (fun p hp => (mem_cutoffPrimes.mp hp).1)
    _ = primeProduct x * q / q.totient := by rw [cutoff_euler_eq]
    _ ≤ (C / Real.log x) * q / q.totient := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h x hx) (Nat.cast_nonneg _)) ht0
    _ = _ := by ring
end ErdosPrimeInputs.PrimeProductOmissions
end
end Erdos970
end OAI
end
section
namespace OAI
namespace Erdos970
section
namespace ErdosPrimeInputs.AffinePrimeSieve
open Finset
open NumberTheoryLean IntervalBoundingSieve SubsetPrimeSieve PrimeProductOmissions
noncomputable def value (a : ℤ) (q i : ℕ) : ℤ := a + (q:ℤ)*i
noncomputable def survivors (N : ℕ) (a : ℤ) (q : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (range N).filter (fun i => ∀ p ∈ P, ¬Int.ModEq (p:ℤ) (value a q i) 0)
noncomputable def primeIndices (N : ℕ) (a : ℤ) (q : ℕ) : Finset ℕ :=
  (range N).filter (fun i => (value a q i).natAbs.Prime ∧ 0 ≤ value a q i)
noncomputable def smallPrimeIndices (N : ℕ) (a : ℤ) (q : ℕ) (u : ℝ) : Finset ℕ :=
  (primeIndices N a q).filter (fun i => ((value a q i).natAbs : ℝ) ≤ u)
theorem exists_coordinate_residues (N : ℕ) (a : ℤ) (q : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hcop : ∀ p ∈ P, q.Coprime p) :
    ∃ r : ℕ → ℕ, survivors N a q P = residueAvoidingOffsets N (∏ p ∈ P, p) r := by
  classical
  have hc : ∀ p : ℕ, ∃ r : ℕ, p ∈ P → ∀ i : ℕ,
      Int.ModEq (p:ℤ) (value a q i) 0 ↔ Nat.ModEq p i r := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨r,hr⟩ := ProgressionSmallSieve.exists_integer_affine_residue a q 0 (hP p hp) (hcop p hp)
      exact ⟨r,fun _ i => hr i⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose r hr using hc
  refine ⟨r,?_⟩
  ext i
  simp only [survivors,residueAvoidingOffsets,mem_filter,Nat.primeFactors_prod hP]
  apply and_congr_right
  intro _
  apply forall₂_congr
  intro p hp
  exact not_congr (hr p hp i)
theorem affine_sieve_error (N : ℕ) (a : ℤ) (q : ℕ) (u s J : ℝ) (P : Finset ℕ)
    (hu : 2 ≤ u) (hs : 480024 ≤ s) (hJ : 0 ≤ J) (hNJ : |(N:ℝ)-J| ≤ 1)
    (hP : ∀ p ∈ P, p.Prime) (hsize : ∀ p ∈ P, (p:ℝ) ≤ u)
    (hcop : ∀ p ∈ P, q.Coprime p) :
    |((survivors N a q P).card : ℝ) - J*euler P| ≤
      J*euler P*Real.exp (-s/96) + 2*u^s := by
  obtain ⟨r,hr⟩ := exists_coordinate_residues N a q P hP hcop
  rw [hr]
  exact finite_subset_sieve_bound N u s J P r hu hs hJ hNJ hP hsize
theorem natAbs_cast_of_nonneg {x : ℤ} (hx : 0 ≤ x) : (x.natAbs : ℤ) = x := by
  simpa only [abs_of_nonneg hx] using Int.natCast_natAbs x
theorem prime_above_survives (N : ℕ) (a : ℤ) (q : ℕ) (u : ℝ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hsize : ∀ p ∈ P, (p:ℝ) ≤ u)
    {i : ℕ} (hi : i ∈ primeIndices N a q) (hbig : u < ((value a q i).natAbs : ℝ)) :
    i ∈ survivors N a q P := by
  obtain ⟨hiN,hprime,hpos⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hiN,?_⟩
  intro p hp hmod
  have hd : (p:ℤ) ∣ value a q i := Int.modEq_zero_iff_dvd.mp hmod
  rw [← natAbs_cast_of_nonneg hpos] at hd
  have hdN : p ∣ (value a q i).natAbs := Int.natCast_dvd_natCast.mp hd
  have heq : p = (value a q i).natAbs := ((hprime.dvd_iff_eq (hP p hp).ne_one).mp hdN).symm
  have hle := hsize p hp
  rw [heq] at hle
  exact (not_lt_of_ge hle) hbig
theorem value_injective (a : ℤ) {q : ℕ} (hq : 0 < q) : Function.Injective (value a q) := by
  intro m n h
  have hq0 : (q:ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  have he : (m:ℤ)=(n:ℤ) := mul_left_cancel₀ hq0 (add_left_cancel h)
  exact_mod_cast he
theorem small_prime_count_le (N : ℕ) (a : ℤ) (q : ℕ) (u : ℝ) (hq : 0 < q) (hu : 0 ≤ u) :
    ((smallPrimeIndices N a q u).card : ℝ) ≤ u := by
  classical
  let S := smallPrimeIndices N a q u
  let f := fun i : ℕ => (value a q i).natAbs
  have hinj : Set.InjOn f S := by
    intro m hm n hn hmn
    have hmpos := ((mem_filter.mp (mem_filter.mp hm).1).2).2
    have hnpos := ((mem_filter.mp (mem_filter.mp hn).1).2).2
    apply value_injective a hq
    rw [← natAbs_cast_of_nonneg hmpos,← natAbs_cast_of_nonneg hnpos]
    exact congrArg (fun v : ℕ => (v:ℤ)) hmn
  have hsub : S.image f ⊆ Icc 1 ⌊u⌋₊ := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨hip,hsmall⟩ := mem_filter.mp hi
    have hprime := (mem_filter.mp hip).2.1
    exact mem_Icc.mpr ⟨hprime.pos,(Nat.le_floor_iff hu).mpr hsmall⟩
  have hc : S.card ≤ ⌊u⌋₊ := by
    calc
      _ = (S.image f).card := (card_image_iff.mpr hinj).symm
      _ ≤ (Icc 1 ⌊u⌋₊).card := card_le_card hsub
      _ = ⌊u⌋₊ := by simp
  exact (show (S.card:ℝ) ≤ (⌊u⌋₊:ℝ) by exact_mod_cast hc).trans (Nat.floor_le hu)
theorem prime_count_le_sifted_add (N : ℕ) (a : ℤ) (q : ℕ) (u : ℝ) (P : Finset ℕ)
    (hq : 0 < q) (hu : 0 ≤ u) (hP : ∀ p ∈ P, p.Prime) (hsize : ∀ p ∈ P, (p:ℝ) ≤ u) :
    ((primeIndices N a q).card : ℝ) ≤ ((survivors N a q P).card : ℝ) + u := by
  classical
  have hsub : primeIndices N a q ⊆ survivors N a q P ∪ smallPrimeIndices N a q u := by
    intro i hi
    by_cases hsmall : ((value a q i).natAbs : ℝ) ≤ u
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi,hsmall⟩))
    · exact mem_union.mpr (Or.inl (prime_above_survives N a q u P hP hsize hi (lt_of_not_ge hsmall)))
  have hc : (primeIndices N a q).card ≤ (survivors N a q P).card + (smallPrimeIndices N a q u).card :=
    (card_le_card hsub).trans (card_union_le _ _)
  calc
    _ ≤ ((survivors N a q P).card:ℝ) + ((smallPrimeIndices N a q u).card:ℝ) := by exact_mod_cast hc
    _ ≤ _ := add_le_add le_rfl (small_prime_count_le N a q u hq hu)
end ErdosPrimeInputs.AffinePrimeSieve
end
section
namespace ErdosPrimeInputs.SieveScale
open Filter
open scoped Topology
noncomputable def level : ℝ := 480024
noncomputable def exponent : ℝ := 1 / (2*level)
noncomputable def cutoff (J : ℝ) : ℝ := J ^ exponent
theorem exponent_pos : 0 < exponent := by norm_num [exponent,level]
theorem exponent_le_half : exponent ≤ 1/2 := by norm_num [exponent,level]
theorem cutoff_tendsto : Tendsto cutoff atTop atTop := tendsto_rpow_atTop exponent_pos
theorem cutoff_eventually_ge (u₀ : ℝ) : ∃ J₀ : ℝ, 1 < J₀ ∧ ∀ J : ℝ, J₀ ≤ J → u₀ ≤ cutoff J := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (cutoff_tendsto.eventually (eventually_ge_atTop u₀))
  refine ⟨max 2 b,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro J hJ
  exact hb J ((le_max_right _ _).trans hJ)
theorem cutoff_power {J : ℝ} (hJ : 0 ≤ J) : cutoff J ^ level = Real.sqrt J := by
  rw [cutoff,← Real.rpow_mul hJ]
  have h : exponent * level = 1/2 := by norm_num [exponent,level]
  rw [h,Real.sqrt_eq_rpow]
theorem log_cutoff {J : ℝ} (hJ : 0 < J) : Real.log (cutoff J) = exponent * Real.log J :=
  Real.log_rpow hJ exponent
theorem cutoff_le_sqrt {J : ℝ} (hJ : 1 ≤ J) : cutoff J ≤ Real.sqrt J := by
  rw [cutoff,Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hJ exponent_le_half
theorem sqrt_le_log_scale {J : ℝ} (hJ : 1 < J) : Real.sqrt J ≤ 2*J/Real.log J := by
  have hJ0 : 0 < J := by linarith
  have hl0 := Real.log_pos hJ
  have hs0 := Real.sqrt_pos.mpr hJ0
  have hs2 := Real.sq_sqrt hJ0.le
  have hlog : Real.log J ≤ 2 * Real.sqrt J := by
    have h := Real.log_le_sub_one_of_pos hs0
    rw [Real.log_sqrt hJ0.le] at h
    linarith
  apply (le_div_iff₀ hl0).mpr
  nlinarith [mul_le_mul_of_nonneg_left hlog hs0.le]
end ErdosPrimeInputs.SieveScale
end
end Erdos970
end OAI
end
section
namespace OAI
namespace Erdos970
section
namespace ErdosPrimeInputs.ProgressionPrimeUpper
open Finset
open NumberTheoryLean.LargePrimeDeletion
open SubsetPrimeSieve PrimeProductOmissions AffinePrimeSieve SieveScale
theorem reduced_coprime {z q p : ℕ} (hq : 0 < q) (hp : p ∈ reducedPrimes z q) : q.Coprime p := by
  obtain ⟨hpz,hpq⟩ := mem_sdiff.mp hp
  have hprime := (mem_cutoffPrimes.mp hpz).1
  apply (hprime.coprime_iff_not_dvd.mpr ?_).symm
  intro hd
  exact hpq (Nat.mem_primeFactors.mpr ⟨hprime,hd,Nat.ne_of_gt hq⟩)
theorem modulus_factor_ge_one {q : ℕ} (hq : 0 < q) : 1 ≤ (q:ℝ)/q.totient := by
  have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  apply (le_div_iff₀ ht).mpr
  simpa only [one_mul] using (show (q.totient:ℝ) ≤ q by exact_mod_cast Nat.totient_le q)
theorem progression_prime_upper : ∃ C J₀ : ℝ, 0 < C ∧ 1 < J₀ ∧
    ∀ (N : ℕ) (a : ℤ) (q : ℕ) (J : ℝ), J₀ ≤ J → 0 < q → |(N:ℝ)-J| ≤ 1 →
      ((primeIndices N a q).card:ℝ) ≤ C * J * ((q:ℝ)/q.totient) / Real.log J := by
  obtain ⟨K,u₀,hK,hu₀,hEuler⟩ := reduced_product_upper
  obtain ⟨J₀,hJ₀,hcut⟩ := cutoff_eventually_ge u₀
  have hα := exponent_pos
  refine ⟨2*K/exponent+6,J₀,by positivity,hJ₀,?_⟩
  intro N a q J hJ hq hNJ
  have hJ1 : 1 < J := hJ₀.trans_le hJ
  have hJ0 : 0 < J := by linarith
  have hlog := Real.log_pos hJ1
  let u := cutoff J
  have huBase : u₀ ≤ u := hcut J hJ
  have hu2 : 2 ≤ u := hu₀.trans huBase
  have hu0 : 0 ≤ u := by linarith
  let P := reducedPrimes ⌊u⌋₊ q
  let R : ℝ := (q:ℝ)/q.totient
  have hR : 1 ≤ R := modulus_factor_ge_one hq
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (mem_cutoffPrimes.mp (mem_sdiff.mp hp).1).1
  have hsize : ∀ p ∈ P, (p:ℝ) ≤ u := by
    intro p hp
    have hh := (mem_cutoffPrimes.mp (mem_sdiff.mp hp).1).2
    exact (show (p:ℝ) ≤ (⌊u⌋₊:ℝ) by exact_mod_cast hh).trans (Nat.floor_le hu0)
  have hcop : ∀ p ∈ P, q.Coprime p := fun p hp => reduced_coprime hq hp
  have hEpos := (euler_pos hP).le
  have hsieve := affine_sieve_error N a q u level J P hu2 (by norm_num [level]) hJ0.le hNJ hP hsize hcop
  have hpow : u ^ level = Real.sqrt J := cutoff_power hJ0.le
  rw [hpow] at hsieve
  have hexp : Real.exp (-level/96) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num [level])
  have hsurv : ((survivors N a q P).card:ℝ) ≤ 2*J*euler P + 2*Real.sqrt J := by
    have hh := (abs_le.mp hsieve).2
    have hm := mul_le_mul_of_nonneg_left hexp (mul_nonneg hJ0.le hEpos)
    nlinarith
  have hcount : ((primeIndices N a q).card:ℝ) ≤ 2*J*euler P + 3*Real.sqrt J := by
    have hh := prime_count_le_sifted_add N a q u P hq hu0 hP hsize
    have hu := cutoff_le_sqrt hJ1.le
    change u ≤ Real.sqrt J at hu
    linarith
  have hEuler' : euler P ≤ K*R/Real.log u := hEuler u huBase q hq
  have hmain : 2*J*euler P ≤ (2*K/exponent)*J*R/Real.log J := by
    calc
      _ ≤ 2*J*(K*R/Real.log u) := mul_le_mul_of_nonneg_left hEuler' (by positivity)
      _ = _ := by
        change 2*J*(K*R/Real.log (cutoff J)) = _
        rw [log_cutoff hJ0]
        field_simp
  have hsqrt : Real.sqrt J ≤ 2*J*R/Real.log J := by
    calc
      _ ≤ 2*J/Real.log J := sqrt_le_log_scale hJ1
      _ = (2*J/Real.log J)*1 := by ring
      _ ≤ (2*J/Real.log J)*R := mul_le_mul_of_nonneg_left hR (by positivity)
      _ = _ := by ring
  have herr : 3*Real.sqrt J ≤ 6*J*R/Real.log J := by
    calc
      _ ≤ 3*(2*J*R/Real.log J) := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ 2*J*euler P + 3*Real.sqrt J := hcount
    _ ≤ (2*K/exponent)*J*R/Real.log J + 6*J*R/Real.log J := add_le_add hmain herr
    _ = _ := by ring
end ErdosPrimeInputs.ProgressionPrimeUpper
end
end Erdos970
end OAI
end
section
namespace OAI
namespace Erdos970
section
namespace ErdosPrimeInputs.RealProgressionCoordinates
open AffinePrimeSieve
theorem exists_coordinates (x H : ℝ) (q : ℕ) (r : ℤ) (hq : 0 < q) (hH : 0 ≤ H) :
    ∃ (N : ℕ) (a : ℤ) (index : ℤ → ℕ),
      |(N:ℝ)-H/q| ≤ 1 ∧
      ∀ z : ℤ, x < (z:ℝ) → (z:ℝ) ≤ x+H → Int.ModEq (q:ℤ) z r →
        index z < N ∧ value a q (index z) = z := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  let low : ℝ := (x-r)/q
  let high : ℝ := (x+H-r)/q
  let L : ℤ := ⌊low⌋
  let U : ℤ := ⌊high⌋
  have hLH : low ≤ high := div_le_div_of_nonneg_right (by linarith) hqR.le
  have hLU : L ≤ U := Int.floor_mono hLH
  let N : ℕ := (U-L).toNat
  let a : ℤ := r+(q:ℤ)*(L+1)
  let index : ℤ → ℕ := fun z => ((z-r)/(q:ℤ)-(L+1)).toNat
  have hN : (N:ℤ)=U-L := Int.toNat_of_nonneg (sub_nonneg.mpr hLU)
  have hNR : (N:ℝ)=(U:ℝ)-(L:ℝ) := by
    have hh := congrArg (fun t : ℤ => (t:ℝ)) hN
    push_cast at hh
    exact hh
  have hlength : high-low=H/q := by dsimp [high,low]; ring
  have hcount : |(N:ℝ)-H/q| ≤ 1 := by
    have hL := Int.floor_le low
    have hL' := Int.lt_floor_add_one low
    have hU := Int.floor_le high
    have hU' := Int.lt_floor_add_one high
    change (L:ℝ) ≤ low at hL
    change low < (L:ℝ)+1 at hL'
    change (U:ℝ) ≤ high at hU
    change high < (U:ℝ)+1 at hU'
    rw [hNR,← hlength,abs_le]
    constructor <;> linarith
  refine ⟨N,a,index,hcount,?_⟩
  intro z hzlo hzhi hzmod
  let k : ℤ := (z-r)/(q:ℤ)
  have hdiv : (q:ℤ) ∣ z-r := Int.modEq_iff_dvd.mp hzmod.symm
  have hk : z=r+(q:ℤ)*k := by
    have hh := Int.ediv_mul_cancel hdiv
    change k*(q:ℤ)=z-r at hh
    nlinarith
  have hkR : (z:ℝ)=(r:ℝ)+(q:ℝ)*(k:ℝ) := by exact_mod_cast hk
  have hlow : low < (k:ℝ) := by
    apply (div_lt_iff₀ hqR).mpr
    linarith
  have hhigh : (k:ℝ) ≤ high := by
    apply (le_div_iff₀ hqR).mpr
    linarith
  have hLk : L < k := Int.floor_lt.mpr hlow
  have hkU : k ≤ U := Int.le_floor.mpr hhigh
  have hnonneg : 0 ≤ k-(L+1) := by omega
  have hi : (index z : ℤ)=k-(L+1) := Int.toNat_of_nonneg hnonneg
  constructor
  · have hh : (index z : ℤ) < (N:ℤ) := by rw [hi,hN]; omega
    exact_mod_cast hh
  · calc
      value a q (index z) = r+(q:ℤ)*k := by
        dsimp [value,a]
        rw [hi]
        ring
      _ = z := hk.symm
end ErdosPrimeInputs.RealProgressionCoordinates
end
end Erdos970
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open Erdos970.ErdosPrimeInputs ExternalArithmetic
theorem halasz_prime_interval_bound : ∃ C B : ℝ, 0 < C ∧ 1 < B ∧
    ∀ (x H : ℝ) (P : Finset ℕ), B ≤ H →
      (∀ p ∈ P, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + H) →
      (P.card : ℝ) ≤ C * H / Real.log H := by
  classical
  obtain ⟨C, B, hC, hB, hupper⟩ := ProgressionPrimeUpper.progression_prime_upper
  refine ⟨C, B, hC, hB, ?_⟩
  intro x H P hBH hP
  have hH : 0 < H := lt_trans zero_lt_one (hB.trans_le hBH)
  obtain ⟨N, a, index, hcount, hcoord⟩ :=
    RealProgressionCoordinates.exists_coordinates x H 1 0 (by norm_num) hH.le
  let f : ℕ → ℕ := fun p => index (p : ℤ)
  have hdata : ∀ p ∈ P, f p < N ∧ AffinePrimeSieve.value a 1 (f p) = (p : ℤ) := by
    intro p hp
    obtain ⟨_, hlo, hhi⟩ := hP p hp
    exact hcoord (p : ℤ) (by exact_mod_cast hlo) (by exact_mod_cast hhi) (by
      rw [Int.modEq_iff_dvd]
      exact one_dvd _)
  have hinj : Set.InjOn f P := by
    intro p hp t ht heq
    have hz : (p : ℤ) = (t : ℤ) := (hdata p hp).2.symm.trans
      ((congrArg (AffinePrimeSieve.value a 1) heq).trans (hdata t ht).2)
    exact_mod_cast hz
  have hsub : P.image f ⊆ AffinePrimeSieve.primeIndices N a 1 := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (hdata p hp).1, ?_⟩
    rw [(hdata p hp).2]
    simpa only [Int.natAbs_natCast] using And.intro (hP p hp).1 (Int.natCast_nonneg p)
  have hc : P.card ≤ (AffinePrimeSieve.primeIndices N a 1).card := by
    calc
      _ = (P.image f).card := (card_image_iff.mpr hinj).symm
      _ ≤ _ := card_le_card hsub
  calc
    (P.card : ℝ) ≤ ((AffinePrimeSieve.primeIndices N a 1).card : ℝ) := by exact_mod_cast hc
    _ ≤ C * H / Real.log H := by
      simpa using hupper N a 1 H hBH (by norm_num) (by simpa using hcount)
end TwoPointCorrelations
end OAI
end

section
namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem prime_filter_Icc_eq_Ioc (N : ℕ) :
    (Icc 2 N).filter Nat.Prime = (Ioc 0 N).filter Nat.Prime := by
  ext p
  simp only [mem_filter,mem_Icc,mem_Ioc]
  constructor
  · rintro ⟨⟨hp,hN⟩,hprime⟩
    exact ⟨⟨by omega,hN⟩,hprime⟩
  · rintro ⟨⟨_,hN⟩,hprime⟩
    exact ⟨⟨hprime.two_le,hN⟩,hprime⟩
theorem primeReciprocalMertensInput : PublishedInputs.PrimeReciprocalMertensInput := by
  refine ⟨ExternalArithmetic.Mertens.M,Real.log 4 + 6 + ExternalArithmetic.Mertens.E₁,?_,?_⟩
  · have hE := ExternalArithmetic.Mertens.E₁.nonneg
    positivity
  · intro x hx
    rw [prime_filter_Icc_eq_Ioc]
    exact ExternalArithmetic.Mertens.E₂p.abs_le hx
theorem primeProductMertensInput : PublishedInputs.PrimeProductMertensInput := by
  have hE : Tendsto ExternalArithmetic.Mertens.E₃ atTop (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp ExternalArithmetic.Mertens.E₃.bound'
  have hlim : Tendsto (fun x : ℝ => Real.exp (-Real.eulerMascheroniConstant) *
      Real.exp (ExternalArithmetic.Mertens.E₃ x)) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant) * Real.exp 0)) :=
    tendsto_const_nhds.mul (Real.continuous_exp.tendsto 0 |>.comp hE)
  simp only [Real.exp_zero,mul_one] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  rw [prime_filter_Icc_eq_Ioc,
    ExternalArithmetic.Mertens.prod_one_minus_div_prime_eq (by linarith : 1 < x)]
  have hlog : Real.log x ≠ 0 := (Real.log_pos (by linarith : 1 < x)).ne'
  field_simp
end JointDickman
end OAI
end
