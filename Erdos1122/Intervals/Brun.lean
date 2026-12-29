/-
Apache-2.0 (see ../../LICENSES/Apache-2.0.txt). Adapted for Lean 4.37.1 from
CGandGameEngineLearner/goldbach-proofs@99902c2bc14b6f097f42b8fc63f0ecc4a78bc697,
lean/Conjectures/Erdos/P1201.lean by kingsznhone, lines 24570–25578.
Extracted sections, module boundaries and local API repairs for Erdős #1122.

Adapted under Apache-2.0 from OpenAI math revision
3344da59991ed94f9ba711217b29c1d760badfa6,
PrimeNumberTheoremAnd MertensClassical, and Chojecki 2026.
-/
module

public import Erdos1122.Intervals.PrimeBands

@[expose] public section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open scoped Topology

section
namespace OAI
namespace JointDickman
open Finset
noncomputable def avoidsSelected {ι : Type*} [DecidableEq ι]
    (S E : Finset ι) : ℝ := if Disjoint S E then 1 else 0
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
noncomputable def sieveIntersection {X : Type*} [Fintype X]
    (E : X → Finset ℕ) (w : X → ℝ) (D : Finset ℕ) : ℝ :=
  ∑ x, if D ⊆ E x then w x else 0
noncomputable def sieveRemainder {X : Type*} [Fintype X]
    (E : X → Finset ℕ) (w : X → ℝ) (M : ℝ) (g : ℕ → ℝ)
    (D : Finset ℕ) : ℝ := sieveIntersection E w D - M * ∏ p ∈ D, g p
def SieveDimension (P : Finset ℕ) (g : ℕ → ℝ) (κ A z : ℝ) : Prop :=
  ∀ y v : ℝ, 2 ≤ y → y ≤ v → v ≤ z →
    (∏ p ∈ P.filter (fun p : ℕ => y ≤ (p : ℝ) ∧ (p : ℝ) ≤ v), (1 - g p)⁻¹) ≤
      (Real.log v / Real.log y) ^ κ * Real.exp (A / Real.log y)
namespace PublishedInputs
def FordUpperSieveInput : Prop :=
  ∀ κ A : ℝ, 0 < κ → 0 ≤ A → ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type) [Fintype X] (P : Finset ℕ) (E : X → Finset ℕ)
      (w : X → ℝ) (M z : ℝ) (g : ℕ → ℝ),
      2 ≤ z → 0 ≤ M → (∀ x, 0 ≤ w x) →
      (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ z) →
      (∀ p ∈ P, 0 ≤ g p ∧ g p < 1) →
      SieveDimension P g κ A z →
      (∑ x, w x * avoidsSelected P (E x)) ≤
        C * M * (∏ p ∈ P, (1 - g p)) +
          ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p : ℕ) ≤ z),
            |sieveRemainder E w M g D|
end PublishedInputs
theorem SieveDimension.mono {P : Finset ℕ} {g h : ℕ → ℝ} {κ A z : ℝ}
    (hd : SieveDimension P g κ A z)
    (hgh : ∀ p ∈ P, h p ≤ g p) (hg : ∀ p ∈ P, g p < 1) :
    SieveDimension P h κ A z := by
  intro y v hy hyv hvz
  apply le_trans _ (hd y v hy hyv hvz)
  apply prod_le_prod₀
  · intro p hp
    have hpg := hg p (mem_filter.mp hp).1
    exact inv_nonneg.mpr (by linarith [hgh p (mem_filter.mp hp).1])
  · intro p hp
    have hpg := hg p (mem_filter.mp hp).1
    exact inv_anti₀ (by linarith) (by linarith [hgh p (mem_filter.mp hp).1])
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
noncomputable def brunTruncation (S : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ D ∈ S.powerset.filter (fun D => D.card ≤ m), (-1 : ℝ)^D.card
 theorem brunTruncation_eq_choose_sum (S : Finset ℕ) (m : ℕ) :
    brunTruncation S m = ∑ k ∈ range (m+1), (-1 : ℝ)^k*(S.card.choose k) := by
  classical
  have hf := sum_fiberwise_of_maps_to (g := Finset.card)
    (s := S.powerset.filter (fun D => D.card ≤ m)) (t := range (m+1))
    (fun D hD => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hD).2))
    (fun D => (-1 : ℝ)^D.card)
  rw [brunTruncation, ← hf]
  apply sum_congr rfl
  intro k hk
  have hkm : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
  have he : (S.powerset.filter (fun D => D.card ≤ m)).filter (fun D => D.card = k) =
      S.powersetCard k := by
    ext D
    simp only [mem_filter, mem_powerset, mem_powersetCard]
    constructor
    · rintro ⟨⟨hDS,_⟩,hDk⟩
      exact ⟨hDS,hDk⟩
    · rintro ⟨hDS,hDk⟩
      exact ⟨⟨hDS,hDk.trans_le hkm⟩,hDk⟩
  rw [he]
  trans ∑ _D ∈ S.powersetCard k, (-1 : ℝ)^k
  · apply sum_congr rfl
    intro D hD
    rw [(mem_powersetCard.mp hD).2]
  · simp [mul_comm]
 theorem brunTruncation_even (S : Finset ℕ) (r : ℕ) :
    brunTruncation S (2*r) = if S = ∅ then 1 else ((S.card-1).choose (2*r) : ℝ) := by
  classical
  rw [brunTruncation_eq_choose_sum]
  by_cases hS : S = ∅
  · subst S
    rw [ite_eq_left rfl, sum_eq_single 0]
    · simp
    · intro k _ hk
      simp only [card_empty]
      rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
      simp
    · simp
  · rw [ite_eq_right hS]
    have hs : S.card = (S.card-1)+1 := by have := card_pos.mpr (nonempty_iff_ne_empty.mpr hS); omega
    have h := Int.alternating_sum_range_choose_eq_choose (n := S.card-1) (m := 2*r)
    have hr : (-1 : ℤ)^(2*r) = 1 := by simp [pow_mul]
    rw [← hs,hr,one_mul] at h
    exact_mod_cast h
 theorem brunTruncation_nonneg (S : Finset ℕ) (r : ℕ) : 0 ≤ brunTruncation S (2*r) := by
  rw [brunTruncation_even]
  split_ifs <;> positivity
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
 theorem brunTruncation_error (S : Finset ℕ) (r : ℕ) :
    brunTruncation S (2*r) ≤ (if S = ∅ then 1 else 0) + (4 : ℝ)^S.card/(4 : ℝ)^r := by
  classical
  rw [brunTruncation_even]
  by_cases hS : S = ∅
  · simp only [hS, ite_true, card_empty, pow_zero]
    have h : 0 ≤ (1 : ℝ)/4^r := by positivity
    linarith
  · simp only [hS, ite_false, zero_add]
    by_cases hcard : S.card ≤ 2*r
    · have hlt : S.card-1 < 2*r := by
        have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hS)
        omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
      positivity
    · have hcr : 2*r ≤ S.card := by omega
      have hchoose : ((S.card-1).choose (2*r) : ℝ) ≤ (2 : ℝ)^(S.card-1) := by
        exact_mod_cast Nat.choose_le_two_pow (S.card-1) (2*r)
      apply hchoose.trans
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4^r)).mpr
      calc
        (2 : ℝ)^(S.card-1)*4^r = 2^(S.card-1+2*r) := by
          rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add]
        _ ≤ 2^(2*S.card) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4^S.card := by rw [show (4 : ℝ) = 2^2 by norm_num, pow_mul]
noncomputable def brunMean (P : Finset ℕ) (g : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ E ∈ P.powerset, bernoulliSubsetMass P g E * brunTruncation E (2*r)
 theorem brunMean_le (P : Finset ℕ) (g : ℕ → ℝ) (r : ℕ)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1) {B : ℝ} (hB : ∑ p ∈ P, g p ≤ B) :
    brunMean P g r ≤ (∏ p ∈ P, (1-g p)) + Real.exp (3*B)/(4 : ℝ)^r := by
  classical
  have he : (∑ E ∈ P.powerset, bernoulliSubsetMass P g E * (if E = ∅ then 1 else 0)) =
      ∏ p ∈ P, (1-g p) := by
    rw [sum_eq_single ∅]
    · simp [bernoulliSubsetMass]
    · intro E _ hE
      simp [hE]
    · simp
  have hm : (∑ E ∈ P.powerset, bernoulliSubsetMass P g E * (4 : ℝ)^E.card) =
      ∏ p ∈ P, (1+3*g p) := by
    simpa only [prod_const, show ∀ p, 1-g p+g p*4 = 1+3*g p by intro p; ring] using
      bernoulliSubsetMass_tilt P g (fun _ => 4)
  have hp : (∏ p ∈ P, (1+3*g p)) ≤ Real.exp (3*B) := by
    calc
      _ ≤ ∏ p ∈ P, Real.exp (3*g p) := prod_le_prod₀
        (fun p hp => by linarith [(hg p hp).1])
        (fun p _ => by simpa only [add_comm] using Real.add_one_le_exp (3*g p))
      _ = Real.exp (3*∑ p ∈ P, g p) := by rw [mul_sum, Real.exp_sum]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ ∑ E ∈ P.powerset, bernoulliSubsetMass P g E *
        ((if E = ∅ then 1 else 0)+(4 : ℝ)^E.card/(4 : ℝ)^r) := by
      apply sum_le_sum
      intro E hE
      exact mul_le_mul_of_nonneg_left (brunTruncation_error E r)
        (bernoulliSubsetMass_nonneg (mem_powerset.mp hE) hg)
    _ = (∏ p ∈ P, (1-g p)) + (∏ p ∈ P, (1+3*g p))/(4 : ℝ)^r := by
      simp only [mul_add, ← mul_div_assoc, sum_add_distrib, ← sum_div, he, hm]
    _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right hp (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) r))
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem bernoulliSubsetMass_required {α : Type*} [DecidableEq α]
    (P A : Finset α) (q : α → ℝ) (hA : A ⊆ P) :
    (∑ S ∈ P.powerset, if A ⊆ S then bernoulliSubsetMass P q S else 0) =
      ∏ p ∈ A, q p := by
  have hm {S : Finset α} (hS : S ⊆ P) (hAS : A ⊆ S) :
      bernoulliSubsetMass P q S =
        (∏ p ∈ A, q p)*bernoulliSubsetMass (P \ A) q (S \ A) := by
    have he : (P \ A) \ (S \ A) = P \ S := by
      ext p
      simp only [mem_sdiff]
      constructor
      · rintro ⟨⟨hp, ha⟩, hs⟩
        exact ⟨hp, fun h => hs ⟨h,ha⟩⟩
      · rintro ⟨hp, hs⟩
        exact ⟨⟨hp, fun h => hs (hAS h)⟩, fun h => hs h.1⟩
    unfold bernoulliSubsetMass
    rw [he, ← prod_sdiff hAS]
    ring
  calc
    _ = ∑ S ∈ P.powerset.filter (fun S => A ⊆ S), bernoulliSubsetMass P q S := by
      rw [sum_filter]
    _ = ∑ T ∈ (P \ A).powerset, (∏ p ∈ A, q p)*bernoulliSubsetMass (P \ A) q T := by
      apply sum_bij (fun S _ => S \ A)
      · intro S hS
        apply mem_powerset.mpr
        intro p hp
        exact mem_sdiff.mpr ⟨(mem_powerset.mp (mem_filter.mp hS).1)
          (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩
      · intro S hS T hT he
        have hAS := (mem_filter.mp hS).2
        have hAT := (mem_filter.mp hT).2
        have hs := sdiff_union_of_subset hAS
        have ht := sdiff_union_of_subset hAT
        rw [he] at hs
        exact hs.symm.trans ht
      · intro T hT
        have ht := mem_powerset.mp hT
        refine ⟨A ∪ T, mem_filter.mpr ⟨mem_powerset.mpr (union_subset hA (ht.trans sdiff_subset)),
          subset_union_left⟩, ?_⟩
        ext p
        have hp : p ∈ T → p ∉ A := fun h => (mem_sdiff.mp (ht h)).2
        simp only [mem_sdiff, mem_union]
        tauto
      · intro S hS
        exact hm (mem_powerset.mp (mem_filter.mp hS).1) (mem_filter.mp hS).2
    _ = _ := by rw [← mul_sum,bernoulliSubsetMass_sum,mul_one]
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
 theorem brunTruncation_inter (P E : Finset ℕ) (m : ℕ) :
    brunTruncation (P ∩ E) m = ∑ D ∈ P.powerset.filter (fun D => D.card ≤ m),
      if D ⊆ E then (-1 : ℝ)^D.card else 0 := by
  classical
  rw [brunTruncation, ← sum_filter]
  apply sum_congr
  · ext D
    simp only [mem_filter, mem_powerset, subset_inter_iff]
    tauto
  · intros; rfl
 theorem brunMean_eq (P : Finset ℕ) (g : ℕ → ℝ) (r : ℕ) :
    brunMean P g r = ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2*r),
      (-1 : ℝ)^D.card * ∏ p ∈ D, g p := by
  classical
  have he (E : Finset ℕ) (hE : E ∈ P.powerset) : E = P ∩ E := by
    symm
    exact inter_eq_right.mpr (mem_powerset.mp hE)
  have hexp (E : Finset ℕ) (hE : E ∈ P.powerset) : brunTruncation E (2*r) =
      ∑ D ∈ P.powerset.filter (fun D => D.card ≤ 2*r),
        if D ⊆ E then (-1 : ℝ)^D.card else 0 :=
    (congrArg (fun T => brunTruncation T (2*r)) (he E hE)).trans (brunTruncation_inter P E (2*r))
  unfold brunMean
  rw [sum_congr rfl (fun E hE => congrArg (fun t => bernoulliSubsetMass P g E*t) (hexp E hE))]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D hD
  calc
    _ = (-1 : ℝ)^D.card * ∑ E ∈ P.powerset,
        if D ⊆ E then bernoulliSubsetMass P g E else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro E _
      split_ifs <;> ring
    _ = _ := by rw [bernoulliSubsetMass_required P D g (mem_powerset.mp (mem_filter.mp hD).1)]
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
noncomputable def brunBlockChoices {ι : Type*} [Fintype ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) : Finset (ι → Finset ℕ) := by
  classical
  exact Fintype.piFinset (fun i => (P i).powerset.filter (fun D => D.card ≤ 2*r i))
noncomputable def brunBlockUnion {ι : Type*} [Fintype ι] (D : ι → Finset ℕ) : Finset ℕ :=
  univ.biUnion D
noncomputable def brunBlockSign {ι : Type*} [Fintype ι] (D : ι → Finset ℕ) : ℝ :=
  ∏ i, (-1 : ℝ)^(D i).card
 theorem brunBlockChoices_mem {ι : Type*} [Fintype ι] (P : ι → Finset ℕ) (r : ι → ℕ)
    (D : ι → Finset ℕ) : D ∈ brunBlockChoices P r ↔ ∀ i, D i ⊆ P i ∧ (D i).card ≤ 2*r i := by
  classical
  simp only [brunBlockChoices, Fintype.mem_piFinset, mem_filter, mem_powerset]
 theorem brunBlockSign_abs {ι : Type*} [Fintype ι] (D : ι → Finset ℕ) : |brunBlockSign D| = 1 := by
  simp [brunBlockSign, abs_prod, abs_pow]
 theorem brunBlockUnion_inter {ι : Type*} [Fintype ι] (P D : ι → Finset ℕ)
    (hP : Pairwise (fun i j => Disjoint (P i) (P j))) (hD : ∀ i, D i ⊆ P i) (i : ι) :
    brunBlockUnion D ∩ P i = D i := by
  classical
  ext p
  simp only [mem_inter]
  constructor
  · rintro ⟨hp,hpi⟩
    obtain ⟨j,_,hpj⟩ := mem_biUnion.mp hp
    by_cases hji : j = i
    · simpa [hji] using hpj
    · exact False.elim (disjoint_left.mp (hP hji) (hD j hpj) hpi)
  · intro hp
    exact ⟨mem_biUnion.mpr ⟨i,mem_univ i,hp⟩,hD i hp⟩
 theorem brunBlockUnion_injOn {ι : Type*} [Fintype ι] (P : ι → Finset ℕ) (r : ι → ℕ)
    (hP : Pairwise (fun i j => Disjoint (P i) (P j))) :
    Set.InjOn brunBlockUnion (brunBlockChoices P r : Set (ι → Finset ℕ)) := by
  intro D hD F hF he
  funext i
  rw [← brunBlockUnion_inter P D hP (fun i => (brunBlockChoices_mem P r D).mp hD i |>.1),
    ← brunBlockUnion_inter P F hP (fun i => (brunBlockChoices_mem P r F).mp hF i |>.1), he]
 theorem brunBlock_upper {ι : Type*} [Fintype ι] (P : ι → Finset ℕ) (r : ι → ℕ)
    (E : Finset ℕ) : avoidsSelected (brunBlockUnion P) E ≤
      ∏ i, brunTruncation (P i ∩ E) (2*r i) := by
  classical
  by_cases hd : Disjoint (brunBlockUnion P) E
  · have he (i : ι) : P i ∩ E = ∅ := by
      apply disjoint_iff_inter_eq_empty.mp
      apply disjoint_left.mpr
      intro p hp hpe
      exact disjoint_left.mp hd (mem_biUnion.mpr ⟨i,mem_univ i,hp⟩) hpe
    simp [avoidsSelected,hd,he,brunTruncation_even]
  · simp only [avoidsSelected,hd,ite_false]
    exact prod_nonneg (fun i _ => brunTruncation_nonneg _ _)
 theorem brunBlock_expansion {ι : Type*} [Fintype ι] (P : ι → Finset ℕ) (r : ι → ℕ)
    (E : Finset ℕ) :
    (∏ i, brunTruncation (P i ∩ E) (2*r i)) =
      ∑ D ∈ brunBlockChoices P r, if brunBlockUnion D ⊆ E then brunBlockSign D else 0 := by
  classical
  simp_rw [brunTruncation_inter]
  rw [prod_univ_sum]
  unfold brunBlockChoices
  apply sum_congr rfl
  intro D _
  rw [Fintype.prod_ite_zero]
  have he : (∀ i, D i ⊆ E) ↔ brunBlockUnion D ⊆ E := by
    simp only [brunBlockUnion, biUnion_subset, mem_univ, forall_true_left]
  simp only [he,brunBlockSign]
 theorem brunBlock_main {ι : Type*} [Fintype ι] (P : ι → Finset ℕ) (r : ι → ℕ)
    (hP : Pairwise (fun i j => Disjoint (P i) (P j))) (g : ℕ → ℝ) :
    (∑ D ∈ brunBlockChoices P r, brunBlockSign D * ∏ p ∈ brunBlockUnion D, g p) =
      ∏ i, brunMean (P i) g (r i) := by
  classical
  simp_rw [brunMean_eq]
  rw [prod_univ_sum]
  unfold brunBlockChoices
  apply sum_congr rfl
  intro D hD
  have hDP (i : ι) : D i ⊆ P i := ((brunBlockChoices_mem P r D).mp hD i).1
  have hd : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint D := by
    intro i _ j _ hij
    exact (hP hij).mono (hDP i) (hDP j)
  rw [brunBlockUnion, prod_biUnion hd, brunBlockSign, ← prod_mul_distrib]
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
 theorem avoidsSelected_antitone {P Q E : Finset ℕ} (hQP : Q ⊆ P) :
    avoidsSelected P E ≤ avoidsSelected Q E := by
  classical
  by_cases h : Disjoint P E
  · simp [avoidsSelected,h,h.mono_left hQP]
  · simp only [avoidsSelected,h,ite_false]
    split_ifs <;> norm_num
 theorem brunBlock_population_sum {X ι : Type*} [Fintype X] [Fintype ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (E : X → Finset ℕ) (w : X → ℝ) :
    (∑ x, w x * ∏ i, brunTruncation (P i ∩ E x) (2*r i)) =
      ∑ D ∈ brunBlockChoices P r, brunBlockSign D * sieveIntersection E w (brunBlockUnion D) := by
  classical
  simp_rw [brunBlock_expansion,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  rw [sieveIntersection,mul_sum]
  apply sum_congr rfl
  intro x _
  split_ifs <;> ring
 theorem brunBlock_population_bound {X ι : Type*} [Fintype X] [Fintype ι]
    (Q : Finset ℕ) (P : ι → Finset ℕ) (r : ι → ℕ)
    (hP : Pairwise (fun i j => Disjoint (P i) (P j))) (hPQ : ∀ i, P i ⊆ Q)
    (E : X → Finset ℕ) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (M z : ℝ) (g : ℕ → ℝ)
    (hcut : ∀ D ∈ brunBlockChoices P r, (∏ p ∈ brunBlockUnion D, p : ℕ) ≤ z) :
    (∑ x, w x * avoidsSelected Q (E x)) ≤
      M*(∏ i, brunMean (P i) g (r i)) +
      ∑ D ∈ Q.powerset.filter (fun D => (∏ p ∈ D, p : ℕ) ≤ z), |sieveRemainder E w M g D| := by
  classical
  have hUQ : brunBlockUnion P ⊆ Q := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact hPQ i hi
  calc
    _ ≤ ∑ x, w x * ∏ i, brunTruncation (P i ∩ E x) (2*r i) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hw x)
      exact (avoidsSelected_antitone hUQ).trans (brunBlock_upper P r (E x))
    _ = M*(∏ i, brunMean (P i) g (r i)) +
        ∑ D ∈ brunBlockChoices P r, brunBlockSign D*sieveRemainder E w M g (brunBlockUnion D) := by
      rw [brunBlock_population_sum, ← brunBlock_main P r hP, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro D _
      rw [sieveRemainder]
      ring
    _ ≤ M*(∏ i, brunMean (P i) g (r i)) +
        ∑ D ∈ brunBlockChoices P r, |sieveRemainder E w M g (brunBlockUnion D)| := by
      apply add_le_add le_rfl
      apply sum_le_sum
      intro D _
      calc
        _ ≤ |brunBlockSign D*sieveRemainder E w M g (brunBlockUnion D)| := le_abs_self _
        _ = _ := by rw [abs_mul,brunBlockSign_abs,one_mul]
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply sum_le_sum_of_injOn brunBlockUnion (brunBlockUnion_injOn P r hP)
      · intro F hF
        obtain ⟨D,hD,rfl⟩ := mem_image.mp hF
        apply mem_filter.mpr
        refine ⟨mem_powerset.mpr ?_,hcut D hD⟩
        intro p hp
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
        exact hPQ i (((brunBlockChoices_mem P r D).mp hD i).1 hi)
      · intro D _
        exact le_rfl
      · intro D _ _
        exact abs_nonneg _
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
 theorem sum_le_log_inverse_product (P : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) :
    (∑ p ∈ P, g p) ≤ Real.log (∏ p ∈ P, (1-g p)⁻¹) := by
  rw [Real.log_prod (fun p hp => inv_ne_zero (by linarith [(hg p hp).2]))]
  apply sum_le_sum
  intro p hp
  rw [Real.log_inv]
  have h := Real.log_le_sub_one_of_pos (show 0 < 1-g p by linarith [(hg p hp).2])
  linarith
 theorem brunMean_nonneg (P : Finset ℕ) (g : ℕ → ℝ) (r : ℕ)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1) : 0 ≤ brunMean P g r := by
  classical
  apply sum_nonneg
  intro E hE
  exact mul_nonneg (bernoulliSubsetMass_nonneg (mem_powerset.mp hE) hg)
    (brunTruncation_nonneg E r)
 theorem brunMean_relative (P : Finset ℕ) (g : ℕ → ℝ) (r : ℕ)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) {B : ℝ}
    (hB : (∏ p ∈ P, (1-g p)⁻¹) ≤ Real.exp B) :
    brunMean P g r ≤ (∏ p ∈ P, (1-g p)) * (1+Real.exp (4*B)/(4:ℝ)^r) := by
  have hpos : 0 < ∏ p ∈ P, (1-g p) := prod_pos (fun p hp => by linarith [(hg p hp).2])
  have hsum : (∑ p ∈ P, g p) ≤ B := by
    apply (sum_le_log_inverse_product P g hg).trans
    exact (Real.log_le_log (prod_pos (fun p hp => inv_pos.mpr (by linarith [(hg p hp).2]))) hB).trans_eq (Real.log_exp B)
  have hmul : 1 ≤ (∏ p ∈ P, (1-g p))*Real.exp B := by
    rw [prod_inv_distrib] at hB
    have h := mul_le_mul_of_nonneg_left hB hpos.le
    rwa [mul_inv_cancel₀ hpos.ne'] at h
  have he : Real.exp (3*B) ≤ (∏ p ∈ P, (1-g p))*Real.exp (4*B) := by
    have h := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (3*B)).le
    rw [show 4*B = B+3*B by ring, Real.exp_add]
    nlinarith
  calc
    _ ≤ (∏ p ∈ P, (1-g p)) + Real.exp (3*B)/(4:ℝ)^r :=
      brunMean_le P g r (fun p hp => ⟨(hg p hp).1,(hg p hp).2.le⟩) hsum
    _ ≤ (∏ p ∈ P, (1-g p)) + ((∏ p ∈ P, (1-g p))*Real.exp (4*B))/(4:ℝ)^r := add_le_add le_rfl (div_le_div_of_nonneg_right he (by positivity))
    _ = _ := by ring
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
 theorem brun_weighted_geometric (N : ℕ) :
    (∑ j ∈ range N, ((j:ℝ)+1)/(2:ℝ)^j) = 4-2*((N:ℝ)+2)/(2:ℝ)^N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ]
    push_cast
    field_simp
    ring
 theorem brun_weighted_geometric_le (N : ℕ) :
    (∑ j ∈ range N, ((j:ℝ)+1)/(2:ℝ)^j) ≤ 4 := by
  rw [brun_weighted_geometric]
  have : 0 ≤ 2*((N:ℝ)+2)/(2:ℝ)^N := by positivity
  linarith
 theorem brun_geometric (N : ℕ) :
    (∑ j ∈ range N, 1/(4:ℝ)^(j+1)) = (1-1/(4:ℝ)^N)/3 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ]
    field_simp
    ring
 theorem brun_geometric_le (N : ℕ) : (∑ j ∈ range N, 1/(4:ℝ)^(j+1)) ≤ 1 := by
  rw [brun_geometric]
  have : 0 ≤ 1/(4:ℝ)^N := by positivity
  linarith
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
 theorem brun_exp_product_bound {ι : Type*} [Fintype ι] (e : ι → ℝ)
    (he : ∀ i, 0 ≤ e i) : (∏ i, (1+e i)) ≤ Real.exp (∑ i, e i) := by
  calc
    _ ≤ ∏ i, Real.exp (e i) := prod_le_prod₀ (fun i _ => by linarith [he i])
      (fun i _ => by simpa only [add_comm] using Real.add_one_le_exp (e i))
    _ = _ := (Real.exp_sum _ _).symm
 theorem brun_geometric_fin (N : ℕ) : (∑ i : Fin N, 1/(4:ℝ)^(i.val+1)) ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => 1/(4:ℝ)^(j+1)) N]
  exact brun_geometric_le N
 theorem brun_error_product (N : ℕ) (B : ℝ) :
    (∏ i : Fin N, (1+Real.exp (4*B)/(4:ℝ)^(i.val+1))) ≤ Real.exp (Real.exp (4*B)) := by
  have hs : (∑ i : Fin N, Real.exp (4*B)/(4:ℝ)^(i.val+1)) ≤ Real.exp (4*B) := by
    calc
      _ = Real.exp (4*B)*(∑ i : Fin N, 1/(4:ℝ)^(i.val+1)) := by rw [mul_sum]; simp only [mul_one_div]
      _ ≤ _ := mul_le_of_le_one_right (Real.exp_pos _).le (brun_geometric_fin N)
  exact (brun_exp_product_bound (fun i : Fin N => Real.exp (4*B)/(4:ℝ)^(i.val+1))
    (fun i => by positivity)).trans (Real.exp_le_exp.mpr hs)
 theorem brun_absence_product_nonneg {ι : Type*} [Fintype ι]
    (P : ι → Finset ℕ) (g : ℕ → ℝ) (hg : ∀ i p, p ∈ P i → g p ≤ 1) :
    0 ≤ ∏ i, ∏ p ∈ P i, (1-g p) := by
  apply prod_nonneg
  intro i _
  exact prod_nonneg (fun p hp => sub_nonneg.mpr (hg i p hp))
 theorem brunBlockMean_product_bound {ι : Type*} [Fintype ι]
    (P : ι → Finset ℕ) (g : ℕ → ℝ) (r : ι → ℕ) {B : ℝ}
    (hg : ∀ i p, p ∈ P i → 0 ≤ g p ∧ g p < 1)
    (hB : ∀ i, (∏ p ∈ P i, (1-g p)⁻¹) ≤ Real.exp B) :
    (∏ i, brunMean (P i) g (r i)) ≤
      (∏ i, ∏ p ∈ P i, (1-g p)) * ∏ i, (1+Real.exp (4*B)/(4:ℝ)^(r i)) := by
  rw [← prod_mul_distrib]
  apply prod_le_prod₀
  · intro i _
    exact brunMean_nonneg (P i) g (r i) (fun p hp => ⟨(hg i p hp).1,(hg i p hp).2.le⟩)
  · intro i _
    exact brunMean_relative (P i) g (r i) (hg i) (hB i)
 theorem brunBlockMean_product (N : ℕ) (P : Fin N → Finset ℕ) (g : ℕ → ℝ) {B : ℝ}
    (hg : ∀ i p, p ∈ P i → 0 ≤ g p ∧ g p < 1)
    (hB : ∀ i, (∏ p ∈ P i, (1-g p)⁻¹) ≤ Real.exp B) :
    (∏ i, brunMean (P i) g (i.val+1)) ≤
      (∏ i, ∏ p ∈ P i, (1-g p))*Real.exp (Real.exp (4*B)) := by
  exact (brunBlockMean_product_bound P g (fun i => i.val+1) hg hB).trans
    (mul_le_mul_of_nonneg_left (brun_error_product N B)
      (brun_absence_product_nonneg P g (fun i p hp => (hg i p hp).2.le)))
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
 theorem sieveDimension_log_interval {P Q : Finset ℕ} {g : ℕ → ℝ} {κ A z a b R : ℝ}
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hp : ∀ p ∈ P, 0 < (p:ℝ)) (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (hd : SieveDimension P g κ A z) (hQP : Q ⊆ P)
    (ha : Real.log 2 ≤ a) (hab : a ≤ b) (hbz : b ≤ Real.log z) (hz : 0 < z)
    (hQ : ∀ p ∈ Q, a ≤ Real.log p ∧ Real.log p ≤ b)
    (hR : 0 < R) (hba : b ≤ R*a) :
    (∏ p ∈ Q, (1-g p)⁻¹) ≤ Real.exp (κ*Real.log R+A/Real.log 2) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha0 : 0 < a := h2.trans_le ha
  have hsub : Q ⊆ P.filter (fun p : ℕ => Real.exp a ≤ (p:ℝ) ∧ (p:ℝ) ≤ Real.exp b) := by
    intro p hq
    refine mem_filter.mpr ⟨hQP hq,?_,?_⟩
    · exact (Real.exp_le_exp.mpr (hQ p hq).1).trans_eq (Real.exp_log (hp p (hQP hq)))
    · exact (Real.exp_log (hp p (hQP hq))).symm.trans_le (Real.exp_le_exp.mpr (hQ p hq).2)
  calc
    _ ≤ ∏ p ∈ P.filter (fun p : ℕ => Real.exp a ≤ (p:ℝ) ∧ (p:ℝ) ≤ Real.exp b), (1-g p)⁻¹ := by
      apply prod_le_prod_of_subset_of_one_le₀ hsub
      · intro p hq
        exact inv_nonneg.mpr (by linarith [(hg p (hQP hq)).2])
      · intro p hq _
        exact (one_le_inv₀ (by linarith [(hg p (mem_filter.mp hq).1).2])).mpr
          (by linarith [(hg p (mem_filter.mp hq).1).1])
    _ ≤ (Real.log (Real.exp b)/Real.log (Real.exp a))^κ *
        Real.exp (A/Real.log (Real.exp a)) := by
      apply hd
      · calc (2:ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
             _ ≤ _ := Real.exp_le_exp.mpr ha
      · exact Real.exp_le_exp.mpr hab
      · exact (Real.exp_le_exp.mpr hbz).trans_eq (Real.exp_log hz)
    _ ≤ R^κ * Real.exp (A/Real.log 2) := by
      simp only [Real.log_exp]
      apply mul_le_mul
      · exact Real.rpow_le_rpow (div_nonneg (ha0.le.trans hab) ha0.le)
          ((div_le_iff₀ ha0).mpr hba) hκ
      · exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hA h2 ha)
      · exact (Real.exp_pos _).le
      · exact Real.rpow_nonneg hR.le κ
    _ = _ := by rw [Real.rpow_def_of_pos hR, ← Real.exp_add]; congr 1; ring
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
noncomputable def brunPrimeBlock (P : Finset ℕ) (L : ℝ) (j : ℕ) : Finset ℕ :=
  P.filter (fun p => L/(2:ℝ)^(j+1) < Real.log p ∧ Real.log p ≤ L/(2:ℝ)^j)
 theorem brunPrimeBlock_subset (P : Finset ℕ) (L : ℝ) (j : ℕ) : brunPrimeBlock P L j ⊆ P :=
  filter_subset _ _
 theorem brun_level_antitone {L : ℝ} (hL : 0 ≤ L) {i j : ℕ} (hij : i ≤ j) :
    L/(2:ℝ)^j ≤ L/(2:ℝ)^i := by
  exact div_le_div_of_nonneg_left hL (by positivity)
    (pow_le_pow_right₀ (by norm_num) hij)
 theorem brunPrimeBlock_disjoint (P : Finset ℕ) {L : ℝ} (hL : 0 ≤ L) :
    Pairwise (fun i j : ℕ => Disjoint (brunPrimeBlock P L i) (brunPrimeBlock P L j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro p hpi hpj
  have hi := (mem_filter.mp hpi).2
  have hj := (mem_filter.mp hpj).2
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (not_lt_of_ge (hj.2.trans (brun_level_antitone hL hlt))) hi.1
  · exact (not_lt_of_ge (hi.2.trans (brun_level_antitone hL hgt))) hj.1
 theorem brunPrimeBlocks_disjoint (P : Finset ℕ) {L : ℝ} (hL : 0 ≤ L) (N : ℕ) :
    Pairwise (fun i j : Fin N => Disjoint (brunPrimeBlock P L i.val) (brunPrimeBlock P L j.val)) := by
  intro i j hij
  exact brunPrimeBlock_disjoint P hL (fun h => hij (Fin.ext h))
 theorem brunPrimeBlocks_union (P : Finset ℕ) {L : ℝ} (hL : 0 ≤ L) (N : ℕ)
    (hN : ∀ p ∈ P, L/(2:ℝ)^N < Real.log p) :
    brunBlockUnion (fun j : Fin N => brunPrimeBlock P L j.val) =
      P.filter (fun p : ℕ => Real.log p ≤ L) := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    obtain ⟨hp,hlo,hhi⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hp,hhi.trans (by simpa using brun_level_antitone hL (Nat.zero_le i.val))⟩
  · intro hp
    obtain ⟨hp,hpL⟩ := mem_filter.mp hp
    have hex : ∃ n : ℕ, L/(2:ℝ)^n < Real.log p := ⟨N,hN p hp⟩
    let n := Nat.find hex
    have hn : L/(2:ℝ)^n < Real.log p := Nat.find_spec hex
    have hnN : n ≤ N := Nat.find_min' hex (hN p hp)
    have hn0 : n ≠ 0 := by
      intro he
      simp only [he,pow_zero,div_one] at hn
      exact (not_lt_of_ge hpL) hn
    have hj : n-1 < N := by omega
    have hjp : Real.log p ≤ L/(2:ℝ)^(n-1) := by
      exact le_of_not_gt (Nat.find_min hex (show n-1 < n by omega))
    apply mem_biUnion.mpr
    refine ⟨⟨n-1,hj⟩,mem_univ _,mem_filter.mpr ⟨hp,?_,hjp⟩⟩
    simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0)] using hn
 theorem exists_brun_block_depth (L : ℝ) : ∃ N : ℕ, L/(2:ℝ)^N < Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (L/Real.log 2) (by norm_num : (1:ℝ)<2)
  refine ⟨N,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  exact (div_lt_iff₀ hlog).mp hN |>.trans_eq (mul_comm _ _)
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
 theorem prime_log_two_le {p : ℕ} (hp : p.Prime) : Real.log 2 ≤ Real.log p :=
  Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
 theorem brunPrimeBlock_inverse_bound {P : Finset ℕ} {g : ℕ → ℝ} {κ A z L : ℝ}
    (hP : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (hd : SieveDimension P g κ A z) (hz : 2 ≤ z) (hL : 0 ≤ L) (hLz : L ≤ Real.log z)
    (j : ℕ) :
    (∏ p ∈ brunPrimeBlock P L j, (1-g p)⁻¹) ≤ Real.exp (κ*Real.log 2+A/Real.log 2) := by
  let a := max (Real.log 2) (L/(2:ℝ)^(j+1))
  let b := max (Real.log 2) (L/(2:ℝ)^j)
  have ha0 : 0 ≤ a := (Real.log_pos (by norm_num : (1:ℝ)<2)).le.trans (le_max_left _ _)
  have hb : b ≤ Real.log z := max_le
    (Real.log_le_log (by norm_num) hz)
    ((brun_level_antitone hL (Nat.zero_le j)).trans (by simpa using hLz))
  have hba : b ≤ 2*a := by
    apply max_le
    · have := le_max_left (Real.log 2) (L/(2:ℝ)^(j+1))
      dsimp [a] at ha0 ⊢
      linarith
    · have hh : L/(2:ℝ)^j = 2*(L/(2:ℝ)^(j+1)) := by rw [pow_succ]; field_simp
      rw [hh]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  apply sieveDimension_log_interval hg (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    hκ hA hd (brunPrimeBlock_subset P L j) (le_max_left _ _)
    (max_le_max le_rfl (brun_level_antitone hL (Nat.le_succ j))) hb (by linarith) _ (by norm_num) hba
  intro p hp
  have hh := mem_filter.mp hp
  exact ⟨max_le (prime_log_two_le (hP p hh.1).1) hh.2.1.le,hh.2.2.trans (le_max_right _ _)⟩
 theorem brunPrimeTail_inverse_bound {P : Finset ℕ} {g : ℕ → ℝ} {κ A z : ℝ}
    (hP : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (hd : SieveDimension P g κ A z) (hz : 2 ≤ z) :
    (∏ p ∈ P \ P.filter (fun p : ℕ => Real.log p ≤ Real.log z/8), (1-g p)⁻¹) ≤
      Real.exp (κ*Real.log 8+A/Real.log 2) := by
  have hz0 : 0 < z := by linarith
  have hlz : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
  apply sieveDimension_log_interval (a := max (Real.log 2) (Real.log z/8)) (b := Real.log z) (R := 8)
    hg (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    hκ hA hd sdiff_subset (le_max_left _ _)
    (max_le (Real.log_le_log (by norm_num) hz) (by linarith)) le_rfl hz0 _ (by norm_num) _
  · intro p hp
    have hh := mem_sdiff.mp hp
    have hlo : Real.log z/8 ≤ Real.log p := by
      have hn : ¬ Real.log p ≤ Real.log z/8 := fun h => hh.2 (mem_filter.mpr ⟨hh.1,h⟩)
      linarith
    exact ⟨max_le (prime_log_two_le (hP p hh.1).1) hlo,
      Real.log_le_log (by exact_mod_cast (hP p hh.1).1.pos) (hP p hh.1).2⟩
  · have hh := le_max_right (Real.log 2) (Real.log z/8)
    linarith
 theorem sieve_survival_subset {P Q : Finset ℕ} {g : ℕ → ℝ} {C : ℝ}
    (hQP : Q ⊆ P) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hC : (∏ p ∈ P \ Q, (1-g p)⁻¹) ≤ C) :
    (∏ p ∈ Q, (1-g p)) ≤ C*(∏ p ∈ P, (1-g p)) := by
  have hpos : 0 < ∏ p ∈ P, (1-g p) := prod_pos (fun p hp => by linarith [(hg p hp).2])
  have hne : (∏ p ∈ P \ Q, (1-g p)) ≠ 0 :=
    (prod_pos (fun p hp => by linarith [(hg p (mem_sdiff.mp hp).1).2])).ne'
  have heq : (∏ p ∈ P, (1-g p))*(∏ p ∈ P \ Q, (1-g p)⁻¹) = ∏ p ∈ Q, (1-g p) := by
    rw [prod_inv_distrib, ← prod_sdiff hQP]
    field_simp
  calc
    _ = (∏ p ∈ P, (1-g p))*(∏ p ∈ P \ Q, (1-g p)⁻¹) := heq.symm
    _ ≤ (∏ p ∈ P, (1-g p))*C := mul_le_mul_of_nonneg_left hC hpos.le
    _ = _ := mul_comm _ _
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
 theorem brunPrimeBlocks_cutoff (P : Finset ℕ) {L z : ℝ} (hL : 0 ≤ L)
    (hscale : 8*L ≤ Real.log z) (hz : 0 < z) (hp : ∀ p ∈ P, 0 < (p:ℝ)) (N : ℕ)
    (D : Fin N → Finset ℕ)
    (hD : D ∈ brunBlockChoices (fun j : Fin N => brunPrimeBlock P L j.val) (fun j => j.val+1)) :
    (∏ p ∈ brunBlockUnion D, p : ℕ) ≤ z := by
  classical
  have hchoice := (brunBlockChoices_mem _ _ D).mp hD
  have hd : (↑(univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint D := by
    intro i _ j _ hij
    exact (brunPrimeBlocks_disjoint P hL N hij).mono (hchoice i).1 (hchoice j).1
  have hDP (p : ℕ) (hpu : p ∈ brunBlockUnion D) : p ∈ P := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hpu
    exact brunPrimeBlock_subset P L i.val ((hchoice i).1 hi)
  have hpos : 0 < (∏ p ∈ brunBlockUnion D, (p:ℝ)) := prod_pos (fun p hpu => hp p (hDP p hpu))
  have heq : ((∏ p ∈ brunBlockUnion D, p : ℕ):ℝ) = ∏ p ∈ brunBlockUnion D, (p:ℝ) := by simp only [Nat.cast_prod]
  rw [heq]
  apply (Real.log_le_log_iff hpos hz).mp
  calc
    _ = ∑ i : Fin N, ∑ p ∈ D i, Real.log p := by
      rw [Real.log_prod (fun p hpu => (hp p (hDP p hpu)).ne'),brunBlockUnion,sum_biUnion hd]
    _ ≤ ∑ i : Fin N, (2*((i.val:ℝ)+1))*(L/(2:ℝ)^i.val) := by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ ∑ _p ∈ D i, L/(2:ℝ)^i.val := by
          apply sum_le_sum
          intro p hpi
          exact (mem_filter.mp ((hchoice i).1 hpi)).2.2
        _ = (D i).card*(L/(2:ℝ)^i.val) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (hchoice i).2) (by positivity)
    _ = 2*L*(∑ j ∈ range N, ((j:ℝ)+1)/(2:ℝ)^j) := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (2*((i:ℝ)+1))*(L/(2:ℝ)^i)) N,mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ 2*L*4 := mul_le_mul_of_nonneg_left (brun_weighted_geometric_le N) (by positivity)
    _ ≤ Real.log z := by linarith
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
noncomputable def brunSieveConstant (κ A : ℝ) : ℝ :=
  Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2)) + (κ*Real.log 8+A/Real.log 2))
 theorem brunPrimeBlocks_survival {P : Finset ℕ} {g : ℕ → ℝ} {κ A z : ℝ}
    (hP : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (hd : SieveDimension P g κ A z) (hz : 2 ≤ z) (N : ℕ)
    (hN : ∀ p ∈ P, (Real.log z/8)/(2:ℝ)^N < Real.log p) :
    (∏ i : Fin N, ∏ p ∈ brunPrimeBlock P (Real.log z/8) i.val, (1-g p)) ≤
      Real.exp (κ*Real.log 8+A/Real.log 2)*(∏ p ∈ P, (1-g p)) := by
  have hL : 0 ≤ Real.log z/8 := div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have hdj : (↑(univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint
      (fun i : Fin N => brunPrimeBlock P (Real.log z/8) i.val) := by
    intro i _ j _ hij
    exact brunPrimeBlocks_disjoint P hL N hij
  rw [← prod_biUnion hdj]
  change (∏ p ∈ brunBlockUnion (fun i : Fin N => brunPrimeBlock P (Real.log z/8) i.val), (1-g p)) ≤ _
  rw [brunPrimeBlocks_union P hL N hN]
  exact sieve_survival_subset (filter_subset _ _) hg (brunPrimeTail_inverse_bound hP hg hκ hA hd hz)
 theorem brunPrimeBlocks_mean_bound {P : Finset ℕ} {g : ℕ → ℝ} {κ A z : ℝ}
    (hP : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ z)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (hκ : 0 ≤ κ) (hA : 0 ≤ A)
    (hd : SieveDimension P g κ A z) (hz : 2 ≤ z) (N : ℕ)
    (hN : ∀ p ∈ P, (Real.log z/8)/(2:ℝ)^N < Real.log p) :
    (∏ i : Fin N, brunMean (brunPrimeBlock P (Real.log z/8) i.val) g (i.val+1)) ≤
      brunSieveConstant κ A*(∏ p ∈ P, (1-g p)) := by
  have hlog : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
  have hL : 0 ≤ Real.log z/8 := by positivity
  have hLz : Real.log z/8 ≤ Real.log z := by linarith
  calc
    _ ≤ (∏ i : Fin N, ∏ p ∈ brunPrimeBlock P (Real.log z/8) i.val, (1-g p))*
        Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))) := by
      apply brunBlockMean_product
      · intro i p hp
        exact hg p (brunPrimeBlock_subset _ _ _ hp)
      · intro i
        exact brunPrimeBlock_inverse_bound hP hg hκ hA hd hz hL hLz i.val
    _ ≤ (Real.exp (κ*Real.log 8+A/Real.log 2)*(∏ p ∈ P, (1-g p)))*
        Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))) :=
      mul_le_mul_of_nonneg_right (brunPrimeBlocks_survival hP hg hκ hA hd hz N hN) (Real.exp_pos _).le
    _ = _ := by
      conv_rhs => rw [brunSieveConstant,Real.exp_add]
      ring
 theorem fordUpperSieveInput : PublishedInputs.FordUpperSieveInput := by
  intro κ A hκ hA
  refine ⟨brunSieveConstant κ A,Real.exp_pos _,?_⟩
  intro X _ P E w M z g hz hM hw hP hg hd
  have hlog : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
  have hL : 0 ≤ Real.log z/8 := by positivity
  obtain ⟨N,hN⟩ := exists_brun_block_depth (Real.log z/8)
  have hNP : ∀ p ∈ P, (Real.log z/8)/(2:ℝ)^N < Real.log p :=
    fun p hp => hN.trans_le (prime_log_two_le (hP p hp).1)
  have hpop := brunBlock_population_bound P (fun i : Fin N => brunPrimeBlock P (Real.log z/8) i.val)
    (fun i => i.val+1) (brunPrimeBlocks_disjoint P hL N)
    (fun i => brunPrimeBlock_subset _ _ _) E w hw M z g
    (fun D hD => brunPrimeBlocks_cutoff P hL (by linarith) (by linarith)
      (fun p hp => by exact_mod_cast (hP p hp).1.pos) N D hD)
  apply hpop.trans
  apply add_le_add _ le_rfl
  calc
    _ ≤ M*(brunSieveConstant κ A*(∏ p ∈ P, (1-g p))) :=
      mul_le_mul_of_nonneg_left (brunPrimeBlocks_mean_bound hP hg hκ.le hA hd hz N hNP) hM
    _ = _ := by ring
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
theorem closed_prime_interval_sum_le
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : Finset ℕ) (y v : ℝ),
      (∀ p ∈ P, p.Prime) → 2 ≤ y → y ≤ v →
      (∑ p ∈ P.filter (fun p : ℕ => y ≤ (p : ℝ) ∧ (p : ℝ) ≤ v),
        1 / (p : ℝ)) ≤ Real.log (Real.log v / Real.log y) + K / Real.log y := by
  obtain ⟨C, hC, hbound⟩ := prime_interval_mertens_error hM
  refine ⟨2 * C + 1, by positivity, ?_⟩
  intro P y v hP hy hyv
  have hy0 : 0 ≤ y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hlv : 0 < Real.log v := Real.log_pos (by linarith)
  have hlogle : Real.log y ≤ Real.log v := Real.log_le_log (by linarith) hyv
  have hnle : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
  have hln : Real.log y ≤ (⌊y⌋₊ : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < y by linarith), Nat.lt_floor_add_one y]
  have hnpos : (0 : ℝ) < ⌊y⌋₊ := hly.trans_le hln
  have hnot : ⌊y⌋₊ ∉ largePrimeSet v y := by
    intro hn
    exact (not_lt_of_ge hnle) (mem_filter.mp hn).2
  have hsub : P.filter (fun p : ℕ => y ≤ (p : ℝ) ∧ (p : ℝ) ≤ v) ⊆
      insert ⌊y⌋₊ (largePrimeSet v y) := by
    intro p hp
    obtain ⟨hpP, hpy, hpv⟩ := mem_filter.mp hp
    by_cases hlt : y < (p : ℝ)
    · apply mem_insert_of_mem
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpv, hP p hpP⟩, hlt⟩
    · have heq : (p : ℝ) = y := le_antisymm (le_of_not_gt hlt) hpy
      apply mem_insert.mpr
      left
      rw [← heq, Nat.floor_natCast]
  calc
    _ ≤ ∑ p ∈ insert ⌊y⌋₊ (largePrimeSet v y), 1 / (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = 1 / (⌊y⌋₊ : ℝ) + ∑ p ∈ largePrimeSet v y, 1 / (p : ℝ) := sum_insert hnot
    _ ≤ 1 / Real.log y +
        ((Real.log (Real.log v) - Real.log (Real.log y)) +
          (C / Real.log v + C / Real.log y)) := by
      apply add_le_add
      · exact one_div_le_one_div_of_le hly hln
      · linarith [(abs_le.mp (hbound y v hy hyv)).2]
    _ ≤ Real.log (Real.log v / Real.log y) + (2 * C + 1) / Real.log y := by
      rw [Real.log_div hlv.ne' hly.ne']
      have hd := div_le_div_of_nonneg_left hC hly hlogle
      simp only [add_div, mul_div_assoc]
      linarith
theorem sieveDimension_of_reciprocal_bound
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {k : ℝ} (hk : 0 < k) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (P : Finset ℕ) (g : ℕ → ℝ) (z : ℝ),
      (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1 / 2 ∧ g p ≤ k / (p : ℝ)) →
      SieveDimension P g (2 * k) A z := by
  obtain ⟨K, hK, hbound⟩ := closed_prime_interval_sum_le hM
  refine ⟨2 * k * K, by positivity, ?_⟩
  intro P g z hP hg y v hy hyv _
  let S := P.filter (fun p : ℕ => y ≤ (p : ℝ) ∧ (p : ℝ) ≤ v)
  have hsub : S ⊆ P := filter_subset _ _
  have hsum : (∑ p ∈ S, g p) ≤ k * ∑ p ∈ S, 1 / (p : ℝ) := by
    rw [mul_sum]
    exact sum_le_sum (fun p hp => by simpa only [mul_one_div] using (hg p (hsub hp)).2.2)
  calc
    _ ≤ Real.exp (2 * ∑ p ∈ S, g p) :=
      inverse_product_le_exp S g (fun p hp => ⟨(hg p (hsub hp)).1, (hg p (hsub hp)).2.1⟩)
    _ ≤ Real.exp (2 * k *
        (Real.log (Real.log v / Real.log y) + K / Real.log y)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (hbound P y v hP hy hyv) hk.le]
    _ = (Real.log v / Real.log y) ^ (2 * k) *
        Real.exp ((2 * k * K) / Real.log y) := by
      have hp : 0 < Real.log v / Real.log y :=
        div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith))
      rw [Real.rpow_def_of_pos hp, ← Real.exp_add]
      congr 1
      ring
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset
open scoped Classical
theorem sieve_level_card_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Z : ℕ) :
    (P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ Z)).card ≤ Z+1 := by
  rw [← card_range (Z+1)]
  apply card_le_card_of_injOn (fun D => ∏ p ∈ D, p)
  · intro D hD
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hD).2)
  · intro D hD E hE hDE
    exact primeProduct_injective hP (mem_powerset.mp (mem_filter.mp hD).1)
      (mem_powerset.mp (mem_filter.mp hE).1) hDE
noncomputable def primeDivisorEvents (P : Finset ℕ) (n : ℕ) : Finset ℕ :=
  P.filter (fun p => p ∣ n)
theorem primeDivisorEvents_prime {P : Finset ℕ} {Z n : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ Z) (hn : n.Prime) (hZn : Z < n) :
    primeDivisorEvents P n = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hpP, hpn⟩ := mem_filter.mp hp
  have he := (Nat.prime_dvd_prime_iff_eq (hP p hpP).1 hn).mp hpn
  have := (hP p hpP).2
  omega
theorem prime_weighted_sieve : ∃ C : ℝ, 0 < C ∧
    ∀ (K Z : ℕ) (P Q : Finset ℕ) (w : ℕ → ℝ) (M R : ℝ),
      2 ≤ Z → 0 ≤ M → 0 ≤ R →
      (∀ p ∈ P, p.Prime ∧ p ≤ Z) →
      Q ⊆ Icc 1 K → (∀ q ∈ Q, q.Prime ∧ Z < q) →
      (∀ n ∈ Icc 1 K, 0 ≤ w n) →
      (∀ D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ Z),
        |sieveRemainder (fun n : Icc 1 K => primeDivisorEvents P n)
          (fun n => w n) M (fun p => 1/(p : ℝ)) D| ≤ R) →
      (∑ q ∈ Q, w q) ≤ C*M*(∏ p ∈ P, (1-1/(p : ℝ))) + (Z+1:ℕ)*R := by
  obtain ⟨A, hA, hdim⟩ := sieveDimension_of_reciprocal_bound primeReciprocalMertensInput
    (k := 1) (by norm_num)
  obtain ⟨C, hC, hbound⟩ := fordUpperSieveInput 2 A (by norm_num) hA
  refine ⟨C, hC, ?_⟩
  intro K Z P Q w M R hZ hM hR hP hQ hQprime hw herr
  have hg : ∀ p ∈ P, 0 ≤ 1/(p : ℝ) ∧ 1/(p : ℝ) ≤ 1/2 ∧
      1/(p : ℝ) ≤ 1/(p : ℝ) := by
    intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (hP p hp).1.two_le
    exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hp2, le_rfl⟩
  have hs := hbound (Icc 1 K) P (fun n => primeDivisorEvents P n)
    (fun n => w n) M Z (fun p => 1/(p : ℝ)) (by exact_mod_cast hZ) hM
    (fun n => hw n n.property)
    (fun p hp => ⟨(hP p hp).1, by exact_mod_cast (hP p hp).2⟩)
    (fun p hp => ⟨(hg p hp).1, lt_of_le_of_lt (hg p hp).2.1 (by norm_num)⟩)
    (by simpa only [mul_one] using hdim P _ Z (fun p hp => (hP p hp).1) hg)
  simp only [Nat.cast_le] at hs
  have havoid (q : ℕ) (hq : q ∈ Q) : avoidsSelected P (primeDivisorEvents P q) = 1 := by
    rw [primeDivisorEvents_prime hP (hQprime q hq).1 (hQprime q hq).2]
    simp [avoidsSelected]
  have hleft : (∑ q ∈ Q, w q) ≤
      ∑ n : Icc 1 K, w n*avoidsSelected P (primeDivisorEvents P n) := by
    rw [(Icc 1 K).sum_coe_sort (fun n : ℕ => w n*avoidsSelected P (primeDivisorEvents P n))]
    calc
      _ = ∑ q ∈ Q, w q*avoidsSelected P (primeDivisorEvents P q) := by
        apply sum_congr rfl
        intro q hq
        rw [havoid q hq, mul_one]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hQ (by
        intro n hn _
        exact mul_nonneg (hw n hn) (by unfold avoidsSelected; split_ifs <;> norm_num))
  apply hleft.trans (hs.trans _)
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ Z), R :=
      sum_le_sum herr
    _ = ((P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ Z)).card : ℝ)*R := by simp
    _ ≤ _ := by
      have hh : ((P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ Z)).card : ℝ) ≤ (Z+1 : ℕ) := by
        exact_mod_cast sieve_level_card_le P (fun p hp => (hP p hp).1) Z
      exact mul_le_mul_of_nonneg_right hh hR
end JointDickman
end OAI
end
