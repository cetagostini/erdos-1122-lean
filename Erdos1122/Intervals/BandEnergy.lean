/-
Apache-2.0 (see ../../LICENSES/Apache-2.0.txt). Adapted for Lean 4.37.1 from
CGandGameEngineLearner/goldbach-proofs@99902c2bc14b6f097f42b8fc63f0ecc4a78bc697,
lean/Conjectures/Erdos/P1201.lean by kingsznhone, lines 14711–15606, 19287–19924, 27782–28037, 32417–32526, 32843–32859.
Extracted sections, module boundaries and local API repairs for Erdős #1122.

Adapted under Apache-2.0 from OpenAI math revision
3344da59991ed94f9ba711217b29c1d760badfa6,
PrimeNumberTheoremAnd MertensClassical, and Chojecki 2026.
-/
module

public import Erdos1122.Intervals.Amplification

@[expose] public section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open scoped Topology

section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
def avoidsEvents {ι α : Type*} (P : Finset ι) (E : ι → α → Prop) (x : α) : Prop :=
  ∀ i ∈ P, ¬E i x
def eventIntersection {ι α : Type*} (E : ι → α → Prop) (S : Finset ι) (x : α) : Prop :=
  ∀ i ∈ S, E i x
noncomputable def eventIntersectionCount {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (j : ℕ) (x : α) : ℝ :=
  ∑ S ∈ P.powersetCard j, if eventIntersection E S x then 1 else 0
noncomputable def truncatedEventCount {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) : ℝ :=
  ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * eventIntersectionCount P E j x
theorem eventIntersectionCount_eq_choose {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (j : ℕ) (x : α) :
    eventIntersectionCount P E j x = ((P.filter (fun i => E i x)).card.choose j : ℝ) := by
  have hfilter : (P.powersetCard j).filter (fun S => eventIntersection E S x) =
      (P.filter (fun i => E i x)).powersetCard j := by
    apply Finset.ext
    intro S
    rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powersetCard]
    simp only [eventIntersection]
    constructor
    · rintro ⟨⟨hS, hcard⟩, hE⟩
      exact ⟨fun i hi => mem_filter.mpr ⟨hS hi, hE i hi⟩, hcard⟩
    · rintro ⟨hS, hcard⟩
      exact ⟨⟨fun i hi => (mem_filter.mp (hS hi)).1, hcard⟩,
        fun i hi => (mem_filter.mp (hS hi)).2⟩
  unfold eventIntersectionCount
  rw [← sum_filter, hfilter]
  simp
theorem truncatedEventCount_eq_choose {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    truncatedEventCount P E r x =
      ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j *
        ((P.filter (fun i => E i x)).card.choose j : ℝ) := by
  simp only [truncatedEventCount, eventIntersectionCount_eq_choose]
theorem avoidsEvents_iff_card_zero {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (x : α) :
    avoidsEvents P E x ↔ (P.filter (fun i => E i x)).card = 0 := by
  simp only [avoidsEvents, card_eq_zero, filter_eq_empty_iff]
theorem real_alternating_choose (n r : ℕ) :
    (∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ)) =
      (-1 : ℝ) ^ r * (n.choose r : ℝ) := by
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := n) (m := r))
theorem alternating_choose_zero (r : ℕ) :
    (∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * (Nat.choose 0 j : ℝ)) = 1 := by
  rw [sum_eq_single 0]
  · simp
  · intro j _ hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp
  · intro h
    exact False.elim (h (mem_range.mpr (Nat.zero_lt_succ r)))
theorem even_binomial_lower (k r : ℕ) :
    (if k = 0 then (1 : ℝ) else 0) ≤
      ∑ j ∈ range (2 * r + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) := by
  cases k with
  | zero => simp only [ite_true]; rw [alternating_choose_zero]
  | succ k =>
      rw [real_alternating_choose k (2 * r)]
      have he : (-1 : ℝ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
      simp only [Nat.succ_ne_zero, ite_false, he, one_mul]
      positivity
theorem odd_binomial_upper (k r : ℕ) :
    (∑ j ∈ range ((2 * r + 1) + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ)) ≤
      if k = 0 then (1 : ℝ) else 0 := by
  cases k with
  | zero => simp only [ite_true]; rw [alternating_choose_zero]
  | succ k =>
      rw [real_alternating_choose k (2 * r + 1)]
      have he : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
        rw [pow_succ, pow_mul]
        norm_num
      simp only [Nat.succ_ne_zero, ite_false, he, neg_one_mul]
      exact neg_nonpos.mpr (Nat.cast_nonneg _)
theorem bonferroni_even_pointwise {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    (if avoidsEvents P E x then (1 : ℝ) else 0) ≤ truncatedEventCount P E (2 * r) x := by
  rw [truncatedEventCount_eq_choose, avoidsEvents_iff_card_zero]
  simpa using even_binomial_lower (P.filter (fun i => E i x)).card r
theorem bonferroni_odd_pointwise {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    truncatedEventCount P E (2 * r + 1) x ≤
      if avoidsEvents P E x then (1 : ℝ) else 0 := by
  rw [truncatedEventCount_eq_choose, avoidsEvents_iff_card_zero]
  simpa using odd_binomial_upper (P.filter (fun i => E i x)).card r
theorem truncatedEventCount_odd {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    truncatedEventCount P E (2 * r + 1) x =
      truncatedEventCount P E (2 * r) x - eventIntersectionCount P E (2 * r + 1) x := by
  unfold truncatedEventCount
  rw [sum_range_succ]
  have he : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [he]
  ring
theorem bonferroni_remainder_pointwise {ι α : Type*}
    (P : Finset ι) (E : ι → α → Prop) (r : ℕ) (x : α) :
    truncatedEventCount P E (2 * r) x ≤
      (if avoidsEvents P E x then (1 : ℝ) else 0) +
        eventIntersectionCount P E (2 * r + 1) x := by
  have hh := bonferroni_odd_pointwise P E r x
  rw [truncatedEventCount_odd] at hh
  linarith
noncomputable def eventIntersectionMass {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (j : ℕ) : ℝ :=
  ∑ S ∈ P.powersetCard j, μ.probability (eventIntersection E S)
noncomputable def truncatedEventMass {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (r : ℕ) : ℝ :=
  ∑ j ∈ range (r + 1), (-1 : ℝ) ^ j * eventIntersectionMass μ P E j
theorem average_eventIntersectionCount {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (j : ℕ) :
    μ.average (eventIntersectionCount P E j) = eventIntersectionMass μ P E j := by
  unfold eventIntersectionCount eventIntersectionMass FiniteLaw.probability FiniteLaw.average
  simp only [mul_sum]
  rw [sum_comm]
theorem average_truncatedEventCount {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (r : ℕ) :
    μ.average (truncatedEventCount P E r) = truncatedEventMass μ P E r := by
  unfold truncatedEventCount truncatedEventMass FiniteLaw.average
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  calc
    _ = (-1 : ℝ) ^ j * μ.average (eventIntersectionCount P E j) := by
      unfold FiniteLaw.average
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [average_eventIntersectionCount]
theorem bonferroni_even {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (r : ℕ) :
    μ.probability (avoidsEvents P E) ≤ truncatedEventMass μ P E (2 * r) := by
  rw [← average_truncatedEventCount]
  exact μ.average_mono (bonferroni_even_pointwise P E r)
theorem bonferroni_remainder {ι α : Type*} [Fintype α]
    (μ : FiniteLaw α) (P : Finset ι) (E : ι → α → Prop) (r : ℕ) :
    truncatedEventMass μ P E (2 * r) ≤ μ.probability (avoidsEvents P E) +
      eventIntersectionMass μ P E (2 * r + 1) := by
  rw [← average_truncatedEventCount, ← average_eventIntersectionCount]
  have hh := μ.average_mono (bonferroni_remainder_pointwise P E r)
  simpa only [FiniteLaw.probability, FiniteLaw.average, mul_add, sum_add_distrib] using hh
noncomputable def sieveIntersectionError {ι : Type*}
    (P : Finset ι) (err : Finset ι → ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ range (r + 1), ∑ S ∈ P.powersetCard j, err S
theorem truncatedEventMass_comparison {ι α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteLaw α) (ν : FiniteLaw β) (P : Finset ι)
    (E : ι → α → Prop) (F : ι → β → Prop) (r : ℕ) (err : Finset ι → ℝ)
    (herr : ∀ S ∈ P.powerset, S.card ≤ r →
      |μ.probability (eventIntersection E S) -
        ν.probability (eventIntersection F S)| ≤ err S) :
    truncatedEventMass μ P E r ≤ truncatedEventMass ν P F r +
      sieveIntersectionError P err r := by
  have heq : truncatedEventMass μ P E r - truncatedEventMass ν P F r =
      ∑ j ∈ range (r + 1), ∑ S ∈ P.powersetCard j,
        (-1 : ℝ) ^ j * (μ.probability (eventIntersection E S) -
          ν.probability (eventIntersection F S)) := by
    simp only [truncatedEventMass, eventIntersectionMass, mul_sum,
      mul_sub, sum_sub_distrib]
  have hb : truncatedEventMass μ P E r - truncatedEventMass ν P F r ≤
      sieveIntersectionError P err r := by
    rw [heq]
    apply sum_le_sum
    intro j hj
    apply sum_le_sum
    intro S hS
    obtain ⟨hSP, hcard⟩ := mem_powersetCard.mp hS
    calc
      _ ≤ |(-1 : ℝ) ^ j * (μ.probability (eventIntersection E S) -
          ν.probability (eventIntersection F S))| := le_abs_self _
      _ = |μ.probability (eventIntersection E S) -
          ν.probability (eventIntersection F S)| := by
        simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ err S := herr S (mem_powerset.mpr hSP)
        (by rw [hcard]; exact Nat.le_of_lt_succ (mem_range.mp hj))
  linarith
theorem bonferroni_transfer {ι α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteLaw α) (ν : FiniteLaw β) (P : Finset ι)
    (E : ι → α → Prop) (F : ι → β → Prop) (r : ℕ) (err : Finset ι → ℝ)
    (herr : ∀ S ∈ P.powerset, S.card ≤ 2 * r →
      |μ.probability (eventIntersection E S) -
        ν.probability (eventIntersection F S)| ≤ err S) :
    μ.probability (avoidsEvents P E) ≤ ν.probability (avoidsEvents P F) +
      eventIntersectionMass ν P F (2 * r + 1) + sieveIntersectionError P err (2 * r) := by
  have h₁ := bonferroni_even μ P E r
  have h₂ := truncatedEventMass_comparison μ ν P E F (2 * r) err herr
  have h₃ := bonferroni_remainder ν P F r
  linarith
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
namespace FiniteLaw
noncomputable def dependentIndependent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i)) :
    FiniteLaw (∀ i, A i) where
  weight x := ∏ i, (μ i).weight (x i)
  nonneg x := prod_nonneg (fun i _ => (μ i).nonneg (x i))
  total := by
    rw [← Fintype.prod_sum (fun i x => (μ i).weight x)]
    simp only [FiniteLaw.total, prod_const_one]
theorem dependentIndependent_average_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (f : ∀ i, A i → ℝ) :
    (dependentIndependent μ).average (fun x => ∏ i, f i (x i)) =
      ∏ i, (μ i).average (f i) := by
  simp only [average, dependentIndependent, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (μ i).weight x * f i x)).symm
theorem dependentIndependent_probability_all {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (E : ∀ i, A i → Prop) :
    (dependentIndependent μ).probability (fun x => ∀ i, E i (x i)) =
      ∏ i, (μ i).probability (E i) := by
  unfold probability
  calc
    _ = (dependentIndependent μ).average
        (fun x => ∏ i, if E i (x i) then (1 : ℝ) else 0) := by
      congr 1
      funext x
      by_cases hx : ∀ i, E i (x i) <;> simp [Fintype.prod_boole, hx]
    _ = _ := dependentIndependent_average_product μ
      (fun i x => if E i x then (1 : ℝ) else 0)
theorem probability_complement {α : Type*} [Fintype α] (μ : FiniteLaw α) (E : α → Prop) :
    μ.probability (fun x => ¬E x) = 1 - μ.probability E := by
  have hsum : μ.probability E + μ.probability (fun x => ¬E x) = 1 := by
    unfold probability average
    rw [← sum_add_distrib]
    calc
      _ = ∑ x, μ.weight x := by
        apply sum_congr rfl
        intro x _
        by_cases hx : E x <;> simp [hx]
      _ = 1 := μ.total
  linarith
theorem dependentIndependent_intersection {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (E : ∀ i, A i → Prop) (S : Finset ι) :
    (dependentIndependent μ).probability (eventIntersection (fun i x => E i (x i)) S) =
      ∏ i ∈ S, (μ i).probability (E i) := by
  have he : eventIntersection (fun i (x : ∀ i, A i) => E i (x i)) S =
      (fun (x : ∀ i, A i) => ∀ i, i ∈ S → E i (x i)) := rfl
  rw [he, dependentIndependent_probability_all μ (fun i a => i ∈ S → E i a)]
  have hi (i : ι) : (μ i).probability (fun x => i ∈ S → E i x) =
      if i ∈ S then (μ i).probability (E i) else 1 := by
    by_cases h : i ∈ S
    · simp [h]
    · simp [probability, h]
  simp only [hi]
  simp
theorem dependentIndependent_avoid {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (E : ∀ i, A i → Prop) :
    (dependentIndependent μ).probability (avoidsEvents univ (fun i x => E i (x i))) =
      ∏ i, (1 - (μ i).probability (E i)) := by
  have he : avoidsEvents univ (fun i (x : ∀ i, A i) => E i (x i)) =
      (fun (x : ∀ i, A i) => ∀ i, ¬E i (x i)) := by funext x; simp [avoidsEvents]
  rw [he, dependentIndependent_probability_all μ (fun i a => ¬E i a)]
  simp only [probability_complement]
end FiniteLaw
noncomputable def elementarySymmetric {ι : Type*} (P : Finset ι) (a : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ S ∈ P.powersetCard j, ∏ i ∈ S, a i
theorem independent_intersectionMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : ∀ i, FiniteLaw (A i))
    (E : ∀ i, A i → Prop) (P : Finset ι) (j : ℕ) :
    eventIntersectionMass (FiniteLaw.dependentIndependent μ) P
      (fun i x => E i (x i)) j = elementarySymmetric P
        (fun i => (μ i).probability (E i)) j := by
  simp only [eventIntersectionMass, elementarySymmetric,
    FiniteLaw.dependentIndependent_intersection]
theorem elementarySymmetric_exp_bound {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ P, 0 ≤ a i) (j : ℕ) (t : ℝ) (ht : 0 < t) :
    elementarySymmetric P a j ≤ Real.exp (t * ∑ i ∈ P, a i) / t ^ j := by
  have hm : t ^ j * elementarySymmetric P a j =
      ∑ S ∈ P.powersetCard j, ∏ i ∈ S, t * a i := by
    unfold elementarySymmetric
    rw [mul_sum]
    apply sum_congr rfl
    intro S hS
    rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hS).2]
  have hsub : P.powersetCard j ⊆ P.powerset := by
    intro S hS
    exact mem_powerset.mpr (mem_powersetCard.mp hS).1
  have hb : t ^ j * elementarySymmetric P a j ≤ Real.exp (t * ∑ i ∈ P, a i) := by
    rw [hm]
    calc
      _ ≤ ∑ S ∈ P.powerset, ∏ i ∈ S, t * a i := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro S hS _
        exact prod_nonneg (fun i hi => mul_nonneg ht.le
          (ha i ((mem_powerset.mp hS) hi)))
      _ = ∏ i ∈ P, (1 + t * a i) := (prod_one_add P).symm
      _ ≤ ∏ i ∈ P, Real.exp (t * a i) := by
        apply prod_le_prod₀
        · intro i hi
          exact add_nonneg zero_le_one (mul_nonneg ht.le (ha i hi))
        · intro i _
          linarith [Real.add_one_le_exp (t * a i)]
      _ = Real.exp (∑ i ∈ P, t * a i) := (Real.exp_sum P _).symm
      _ = _ := by rw [mul_sum]
  exact (le_div_iff₀ (pow_pos ht j)).mpr (by simpa [mul_comm] using hb)
theorem finite_independent_sieve_bound {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (actual : FiniteLaw α) (E : ι → α → Prop)
    (laws : ∀ i, FiniteLaw (A i)) (bad : ∀ i, A i → Prop)
    (r : ℕ) (err : Finset ι → ℝ)
    (herr : ∀ S ∈ (univ : Finset ι).powerset, S.card ≤ 2 * r →
      |actual.probability (eventIntersection E S) -
        ∏ i ∈ S, (laws i).probability (bad i)| ≤ err S) :
    actual.probability (avoidsEvents univ E) ≤
      (∏ i, (1 - (laws i).probability (bad i))) +
      elementarySymmetric univ (fun i => (laws i).probability (bad i)) (2 * r + 1) +
      sieveIntersectionError univ err (2 * r) := by
  have hh := bonferroni_transfer actual (FiniteLaw.dependentIndependent laws) univ
    E (fun i x => bad i (x i)) r err (fun S hS hcard => by
      rw [FiniteLaw.dependentIndependent_intersection]
      exact herr S hS hcard)
  simpa only [FiniteLaw.dependentIndependent_avoid, independent_intersectionMass] using hh
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
theorem FiniteLaw.probability_equiv {α β : Type*} [Fintype α] [Fintype β]
    (μ : FiniteLaw α) (ν : FiniteLaw β) (e : α ≃ β)
    (hweight : ∀ x, μ.weight x = ν.weight (e x)) (E : β → Prop) :
    μ.probability (fun x => E (e x)) = ν.probability E := by
  unfold FiniteLaw.probability FiniteLaw.average
  simp_rw [hweight]
  exact e.sum_comp (fun y => ν.weight y * if E y then 1 else 0)
theorem uniformZModLaw_crt_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j))) (x : ZMod (∏ i, s i)) :
    (uniformZModLaw (∏ i, s i)).weight x =
      (FiniteLaw.dependentIndependent (fun i => uniformZModLaw (s i))).weight
        (ZMod.prodEquivPi s hcop x) := by
  simp [uniformZModLaw, FiniteLaw.dependentIndependent, one_div,
    prod_inv_distrib, Nat.cast_prod]
theorem sieveCRT_one_probability {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (E : ∀ i, ZMod (s i) → Prop) :
    (uniformZModLaw (∏ i, s i)).probability
      (fun x => ∀ i, E i (ZMod.prodEquivPi s hcop x i)) =
      ∏ i, (uniformZModLaw (s i)).probability (E i) := by
  calc
    _ = (FiniteLaw.dependentIndependent (fun i => uniformZModLaw (s i))).probability
        (fun x => ∀ i, E i (x i)) :=
      FiniteLaw.probability_equiv _ _ (ZMod.prodEquivPi s hcop).toEquiv
        (uniformZModLaw_crt_weight s hcop) (fun x => ∀ i, E i (x i))
    _ = _ := FiniteLaw.dependentIndependent_probability_all
      (fun i => uniformZModLaw (s i)) E
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
noncomputable def uniformAverage {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def uniformFiniteLaw (α : Type*) [Fintype α] [Nonempty α] : FiniteLaw α where
  weight _ := 1 / Fintype.card α
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]
theorem uniformFiniteLaw_average {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (uniformFiniteLaw α).average f = uniformAverage f := by
  simp only [FiniteLaw.average, uniformFiniteLaw, ← mul_sum, uniformAverage]
  ring
theorem intervalResidueLaw_average_uniform {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) (f : ZMod D → ℝ) :
    (intervalResidueLaw A N hN).average f =
      uniformAverage (fun j : Fin N => f (A + (j.val : ZMod D))) := by
  rw [intervalResidueLaw_average]
  unfold uniformAverage
  rw [Fintype.card_fin]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun j : ℕ => f (A + (j : ZMod D))) N).symm
theorem uniformInterval_probability_residues {D N : ℕ} [NeZero D] [NeZero N]
    (A : ZMod D) (E : ZMod D → Prop) :
    (uniformFiniteLaw (Fin N)).probability (fun j => E (A + (j.val : ZMod D))) =
      (intervalResidueLaw A N (NeZero.pos N)).probability E := by
  unfold FiniteLaw.probability
  rw [uniformFiniteLaw_average, intervalResidueLaw_average_uniform]
theorem interval_probability_discrepancy {D : ℕ} [NeZero D]
    (A : ZMod D) (N : ℕ) (hN : 0 < N) (E : ZMod D → Prop) :
    |(intervalResidueLaw A N hN).probability E - (uniformZModLaw D).probability E| ≤
      (D : ℝ) / N := by
  have hd := finite_observable_difference (intervalResidueLaw A N hN).weight
    (uniformZModLaw D).weight (fun x => if E x then 1 else 0)
    (fun x => by split_ifs <;> norm_num)
  have hv := intervalResidueLaw_totalVariation A N hN
  change |(intervalResidueLaw A N hN).probability E -
    (uniformZModLaw D).probability E| ≤ _ at hd
  calc
    _ ≤ 2 * finiteTotalVariation (intervalResidueLaw A N hN).weight
        (uniformZModLaw D).weight := hd
    _ ≤ 2 * ((D : ℝ) / (2 * N)) := mul_le_mul_of_nonneg_left hv (by norm_num)
    _ = _ := by ring
theorem sieveCRT_one_sample_discrepancy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A : ZMod (∏ i, s i)) (N : ℕ) [NeZero N] (E : ∀ i, ZMod (s i) → Prop) :
    |(uniformFiniteLaw (Fin N)).probability
        (fun j => ∀ i, E i (ZMod.prodEquivPi s hcop (A + (j.val : ZMod (∏ i, s i))) i)) -
      ∏ i, (uniformZModLaw (s i)).probability (E i)| ≤ (∏ i, s i : ℕ) / (N : ℝ) := by
  rw [uniformInterval_probability_residues A
    (fun x => ∀ i, E i (ZMod.prodEquivPi s hcop x i)), ← sieveCRT_one_probability s hcop E]
  exact interval_probability_discrepancy A N (NeZero.pos N) _
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
theorem selected_pairwise_coprime {ι : Type*} [DecidableEq ι]
    (s : ι → ℕ) (hcop : Pairwise (fun i j => (s i).Coprime (s j))) (S : Finset ι) :
    Pairwise (fun i j : S => (s i).Coprime (s j)) := by
  intro i j hij
  exact hcop (fun h => hij (Subtype.ext h))
theorem sieve_one_intersection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A N : ℕ) [NeZero N] (E : ∀ i, ZMod (s i) → Prop) (S : Finset ι) :
    |(uniformFiniteLaw (Fin N)).probability
        (eventIntersection (fun i (j : Fin N) => E i ((A + j.val : ℕ) : ZMod (s i))) S) -
      ∏ i ∈ S, (uniformZModLaw (s i)).probability (E i)| ≤
        (∏ i ∈ S, (s i : ℝ)) / N := by
  let q : S → ℕ := fun i => s i
  have hc := selected_pairwise_coprime s hcop S
  have hmap (j : Fin N) (i : S) :
      ZMod.prodEquivPi q hc ((A : ZMod (∏ i, q i)) + (j.val : ZMod (∏ i, q i))) i =
        ((A + j.val : ℕ) : ZMod (s i)) := by
    rw [← Nat.cast_add]
    simp only [ZMod.prodEquivPi_apply, map_natCast]
  have hh := sieveCRT_one_sample_discrepancy q hc (A : ZMod (∏ i, q i)) N
    (fun i => E i)
  simp_rw [hmap] at hh
  have he : (fun j : Fin N => ∀ i : S, E i ((A + j.val : ℕ) : ZMod (s i))) =
      eventIntersection (fun i (j : Fin N) => E i ((A + j.val : ℕ) : ZMod (s i))) S := by
    funext j
    simp only [eventIntersection, Subtype.forall]
  rw [he, Nat.cast_prod] at hh
  rw [← prod_subtype (p := fun i => i ∈ S) S (fun _ => Iff.rfl)
      (fun i => (uniformZModLaw (s i)).probability (E i)),
    ← prod_subtype (p := fun i => i ∈ S) S (fun _ => Iff.rfl)
      (fun i => (s i : ℝ))] at hh
  exact hh
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
theorem elementarySymmetric_crude {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (Y : ℝ) (hY : 0 ≤ Y) (ha : ∀ i ∈ P, 0 ≤ a i ∧ a i ≤ Y) (j : ℕ) :
    elementarySymmetric P a j ≤ ((P.card : ℝ) * Y) ^ j := by
  calc
    _ ≤ ∑ _S ∈ P.powersetCard j, Y ^ j := by
      apply sum_le_sum
      intro S hS
      obtain ⟨hSP, hcard⟩ := mem_powersetCard.mp hS
      have hh : (∏ i ∈ S, a i) ≤ ∏ _i ∈ S, Y := by
        exact prod_le_prod₀ (fun i hi => (ha i (hSP hi)).1)
          (fun i hi => (ha i (hSP hi)).2)
      simpa only [prod_const, hcard] using hh
    _ = (P.card.choose j : ℝ) * Y ^ j := by
      simp only [sum_const, card_powersetCard, nsmul_eq_mul]
    _ ≤ (P.card : ℝ) ^ j * Y ^ j := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hY j)
      exact_mod_cast Nat.choose_le_pow P.card j
    _ = _ := (mul_pow _ _ _).symm
theorem truncatedElementary_crude {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (Y : ℝ) (hY : 0 ≤ Y) (ha : ∀ i ∈ P, 0 ≤ a i ∧ a i ≤ Y) (R : ℕ) :
    (∑ j ∈ range (R + 1), elementarySymmetric P a j) ≤
      (R + 1 : ℕ) * ((P.card : ℝ) * Y + 1) ^ R := by
  have hb : 1 ≤ (P.card : ℝ) * Y + 1 := by
    linarith [show 0 ≤ (P.card : ℝ) * Y by positivity]
  calc
    _ ≤ ∑ _j ∈ range (R + 1), ((P.card : ℝ) * Y + 1) ^ R := by
      apply sum_le_sum
      intro j hj
      calc
        _ ≤ ((P.card : ℝ) * Y) ^ j := elementarySymmetric_crude P a Y hY ha j
        _ ≤ ((P.card : ℝ) * Y + 1) ^ j := by gcongr; linarith
        _ ≤ ((P.card : ℝ) * Y + 1) ^ R :=
          pow_le_pow_right₀ hb (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]
theorem sieveIntersectionError_factor {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (C : ℝ) (N R : ℕ) :
    sieveIntersectionError P (fun S => C / N * ∏ i ∈ S, a i) R =
      C / N * ∑ j ∈ range (R + 1), elementarySymmetric P a j := by
  simp only [sieveIntersectionError, elementarySymmetric, mul_sum]
theorem sieveIntersectionError_crude {ι : Type*} (P : Finset ι) (a : ι → ℝ)
    (Y C : ℝ) (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (ha : ∀ i ∈ P, 0 ≤ a i ∧ a i ≤ Y) (N R : ℕ) :
    sieveIntersectionError P (fun S => C / N * ∏ i ∈ S, a i) R ≤
      C / N * (R + 1 : ℕ) * ((P.card : ℝ) * Y + 1) ^ R := by
  rw [sieveIntersectionError_factor]
  exact (mul_le_mul_of_nonneg_left (truncatedElementary_crude P a Y hY ha R)
    (div_nonneg hC (Nat.cast_nonneg N))).trans_eq (by ring)
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
theorem finite_interval_sieve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (A N : ℕ) [NeZero N] (E : ∀ i, ZMod (s i) → Prop) (r : ℕ) (Y : ℝ)
    (hY : 0 ≤ Y) (hs : ∀ i, (s i : ℝ) ≤ Y) :
    (uniformFiniteLaw (Fin N)).probability
      (avoidsEvents univ (fun i (j : Fin N) => E i ((A + j.val : ℕ) : ZMod (s i)))) ≤
      (∏ i, (1 - (uniformZModLaw (s i)).probability (E i))) +
        elementarySymmetric univ (fun i => (uniformZModLaw (s i)).probability (E i))
          (2 * r + 1) +
        1 / (N : ℝ) * (2 * r + 1 : ℕ) * ((Fintype.card ι : ℝ) * Y + 1) ^ (2 * r) := by
  have hh := finite_independent_sieve_bound (uniformFiniteLaw (Fin N))
    (fun i (j : Fin N) => E i ((A + j.val : ℕ) : ZMod (s i)))
    (fun i => uniformZModLaw (s i)) E r
    (fun S => 1 / (N : ℝ) * ∏ i ∈ S, (s i : ℝ)) (fun S _ _ => by
      exact (sieve_one_intersection s hcop A N E S).trans_eq (by ring))
  apply hh.trans
  gcongr
  simpa only [card_univ] using sieveIntersectionError_crude univ (fun i => (s i : ℝ))
    Y 1 hY zero_le_one (fun i _ => ⟨Nat.cast_nonneg _, hs i⟩) N (2 * r)
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
theorem primeSet_pairwise_coprime (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    Pairwise (fun p q : P => (p : ℕ).Coprime (q : ℕ)) := by
  intro p q hpq
  exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
    (fun h => hpq (Subtype.ext h))
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
theorem FiniteLaw.probability_exists_le {A I : Type*} [Fintype A] [Fintype I]
    (μ : FiniteLaw A) (E : I → A → Prop) :
    μ.probability (fun x => ∃ i, E i x) ≤ ∑ i, μ.probability (E i) := by
  classical
  unfold FiniteLaw.probability
  rw [← μ.average_sum]
  apply μ.average_mono
  intro x
  by_cases hx : ∃ i, E i x
  · obtain ⟨i, hi⟩ := hx
    simp only [ite_eq_left (show ∃ j, E j x from ⟨i, hi⟩)]
    apply (le_trans ?_ (single_le_sum (f := fun i => if E i x then (1 : ℝ) else 0)
      (fun j _ => by split_ifs <;> norm_num) (mem_univ i)))
    simp [hi]
  · simp only [ite_eq_right hx]
    exact sum_nonneg (fun i _ => by split_ifs <;> norm_num)
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical BigOperators
theorem mrt_prime_avoidance_probability (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (A N : ℕ) [NeZero N] (r : ℕ) (Y : ℝ)
    (hY : 0 ≤ Y) (hmax : ∀ p ∈ P, (p : ℝ) ≤ Y) :
    (uniformFiniteLaw (Fin N)).probability (fun j => mrtPrimeAvoids P (A + j.val)) ≤
      Real.exp (-(∑ p ∈ P, 1 / (p : ℝ))) +
        Real.exp (2 * ∑ p ∈ P, 1 / (p : ℝ)) / (2 : ℝ) ^ (2 * r + 1) +
        1 / (N : ℝ) * (2 * r + 1 : ℕ) * ((P.card : ℝ) * Y + 1) ^ (2 * r) := by
  let (p : P) : NeZero (p : ℕ) := ⟨(hP p p.property).ne_zero⟩
  have hh := finite_interval_sieve (fun p : P => (p : ℕ)) (primeSet_pairwise_coprime P hP)
    A N (fun _ x => x = 0) r Y hY (fun p => hmax p p.property)
  have he : avoidsEvents univ (fun p : P => fun j : Fin N =>
      ((A + j.val : ℕ) : ZMod (p : ℕ)) = 0) =
      (fun j => mrtPrimeAvoids P (A + j.val)) := by
    funext j
    simp only [avoidsEvents, mem_univ, forall_true_left, mrtPrimeAvoids,
      Subtype.forall, ZMod.natCast_eq_zero_iff]
  simp only [he, oneFormBadDensity, Fintype.card_coe] at hh
  have ht := elementarySymmetric_exp_bound (univ : Finset P)
    (fun p => 1 / (p : ℝ)) (fun p _ => by positivity) (2 * r + 1) 2 (by norm_num)
  have hp := oneForm_product_bound P (fun p hp => (hP p hp).two_le)
  rw [prod_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)] at hp
  have hsum : (∑ p : P, 1 / (p : ℝ)) = ∑ p ∈ P, 1 / (p : ℝ) :=
    (sum_subtype (p := fun p : ℕ => p ∈ P) P (fun _ => Iff.rfl)
      (fun p => (1 : ℝ) / p)).symm
  rw [hsum] at ht
  exact hh.trans (add_le_add (add_le_add hp ht) le_rfl)
theorem mrt_missing_band_probability : ∃ C : ℝ, 0 < C ∧
    ∀ (P Q : ℝ), 2 ≤ P → P ≤ Q → ∀ (A N : ℕ) [NeZero N] (r : ℕ),
    (uniformFiniteLaw (Fin N)).probability
      (fun j => mrtPrimeAvoids (mrtPrimeBand P Q) (A + j.val)) ≤
      C * Real.log P / Real.log Q +
        Real.exp (2 * ∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ)) / (2 : ℝ) ^ (2 * r + 1) +
        1 / (N : ℝ) * (2 * r + 1 : ℕ) *
          (((mrtPrimeBand P Q).card : ℝ) * Q + 1) ^ (2 * r) := by
  obtain ⟨C, hC, hprod⟩ := mrt_prime_band_product
  refine ⟨C, hC, ?_⟩
  intro P Q hP hPQ A N _ r
  have hQ : 0 ≤ Q := (by linarith : (0 : ℝ) ≤ P).trans hPQ
  have hh := mrt_prime_avoidance_probability (mrtPrimeBand P Q)
    (fun _ hp => mrtPrimeBand_prime hp) A N r Q hQ
    (fun _ hp => (mrtPrimeBand_bounds (by linarith) hQ hp).2)
  exact hh.trans (add_le_add (add_le_add (hprod P Q hP hPQ) le_rfl) le_rfl)
theorem mrtTypical_missing_union {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ι → Finset ℕ) (μ : FiniteLaw α) (n : α → ℕ) :
    μ.probability (fun x => ¬mrtTypical univ P (n x)) ≤
      ∑ i, μ.probability (fun x => mrtPrimeAvoids (P i) (n x)) := by
  have he : (fun x => ¬mrtTypical univ P (n x)) =
      (fun x => ∃ i, mrtPrimeAvoids (P i) (n x)) := by
    funext x
    simp only [mrtTypical, mem_univ, forall_true_left, mrtPrimeAvoids]
    push Not
    rfl
  rw [he]
  exact μ.probability_exists_le _
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Filter
theorem eventually_sieve_boundary_exponent (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (K * L ^ (99 / 100 : ℝ) * Real.log L - L ^ (199 / 200 : ℝ)) ≤
        L ^ (-100 : ℝ) := by
  have hden : 0 < K + 100 := by linarith
  have hs := (isLittleO_log_rpow_atTop
    (show 0 < (1 / 200 : ℝ) by norm_num)).bound (show 0 < 1 / (K + 100) by positivity)
  filter_upwards [eventually_ge_atTop 1, hs] with L hL hsL
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  rw [Real.norm_eq_abs, abs_of_nonneg hlog, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hLp _)] at hsL
  have hc : Real.log L * (K + 100) ≤ L ^ (1 / 200 : ℝ) := by
    apply (le_div_iff₀ hden).mp
    convert hsL using 1
    ring
  have hm := mul_le_mul_of_nonneg_right hc
    (Real.rpow_nonneg hLp.le (99 / 100 : ℝ))
  have he : L ^ (1 / 200 : ℝ) * L ^ (99 / 100 : ℝ) = L ^ (199 / 200 : ℝ) := by
    rw [← Real.rpow_add hLp]
    norm_num
  rw [he] at hm
  have hx : 1 ≤ L ^ (99 / 100 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hlogx : 100 * Real.log L ≤ 100 * L ^ (99 / 100 : ℝ) * Real.log L := by
    have hh := mul_le_mul_of_nonneg_right hx (show 0 ≤ 100 * Real.log L by positivity)
    nlinarith only [hh]
  rw [Real.rpow_def_of_pos hLp (-100 : ℝ)]
  apply Real.exp_le_exp.mpr
  nlinarith
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Filter
theorem sieve_boundary_numerator (X T C C₀ B : ℝ) (R : ℕ)
    (hX : 1 ≤ X) (hT : 1 ≤ T) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    (hB : 0 ≤ B) (hBexp : B ≤ Real.exp (3 * X)) (hR : (R : ℝ) ≤ C * T) :
    C₀ * (R + 1 : ℕ) * B ^ R ≤ Real.exp ((C₀ + 4 * C) * X * T) := by
  have hXT : 1 ≤ X * T := by nlinarith
  have hpow : B ^ R ≤ Real.exp ((R : ℝ) * (3 * X)) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hB hBexp R
  have hRexp : (R + 1 : ℕ) ≤ Real.exp (R : ℝ) := by
    exact_mod_cast Real.add_one_le_exp (R : ℝ)
  have hCexp : C₀ ≤ Real.exp C₀ := by linarith [Real.add_one_le_exp C₀]
  calc
    _ ≤ Real.exp C₀ * Real.exp (R : ℝ) * Real.exp ((R : ℝ) * (3 * X)) := by
      gcongr
    _ = Real.exp (C₀ + (R : ℝ) + (R : ℝ) * (3 * X)) := by
      rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h₀ : C₀ ≤ C₀ * (X * T) := by nlinarith
      have h₁ : (R : ℝ) ≤ C * X * T := by
        have hh := mul_le_mul_of_nonneg_left hX (mul_nonneg hC (by linarith : 0 ≤ T))
        nlinarith
      have h₂ := mul_le_mul_of_nonneg_right hR (show 0 ≤ 3 * X by linarith)
      nlinarith
theorem sieve_base_le_exp (X Y n : ℝ) (hX : 1 ≤ X)
    (hY : 0 ≤ Y) (_hn : 0 ≤ n) (hnY : n ≤ Y) (hYexp : Y ≤ Real.exp X) :
    n * Y + 1 ≤ Real.exp (3 * X) := by
  have he : 2 ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
  have he₂ : 1 ≤ Real.exp (2 * X) := Real.one_le_exp (by linarith)
  calc
    _ ≤ Real.exp X * Real.exp X + 1 := by
      gcongr
      exact hnY.trans hYexp
    _ = Real.exp (2 * X) + 1 := by rw [← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (2 * X) * Real.exp X := by nlinarith
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
theorem eventually_sieve_boundary_cost (C C₀ : ℝ) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) :
    ∀ᶠ L : ℝ in atTop, ∀ (Y n : ℝ) (N R : ℕ),
      0 ≤ Y → 0 ≤ n → n ≤ Y → Y ≤ Real.exp (L ^ (99 / 100 : ℝ)) →
      (R : ℝ) ≤ C * Real.log L →
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ N →
      C₀ / (N : ℝ) * (R + 1 : ℕ) * (n * Y + 1) ^ R ≤ L ^ (-100 : ℝ) := by
  have hK : 0 ≤ C₀ + 4 * C + 1 := by positivity
  filter_upwards [eventually_ge_atTop (Real.exp 1),
    eventually_sieve_boundary_exponent (C₀ + 4 * C + 1) hK] with L hL hsmall
  intro Y n N R hY hn hnY hYexp hR hN
  have hL₁ : 1 ≤ L := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hL
  have hLp : 0 < L := zero_lt_one.trans_le hL₁
  have hlog : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hL
  have hX : 1 ≤ L ^ (99 / 100 : ℝ) := Real.one_le_rpow hL₁ (by norm_num)
  have hXT : 1 ≤ L ^ (99 / 100 : ℝ) * Real.log L := by nlinarith
  have hnum := sieve_boundary_numerator (L ^ (99 / 100 : ℝ)) (Real.log L) C C₀
    (n * Y + 1) R hX hlog hC hC₀ (by positivity)
    (sieve_base_le_exp _ _ _ hX hY hn hnY hYexp) hR
  have hNp : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hdiv : (1 / (N : ℝ)) ≤ 2 * Real.exp (-(L ^ (199 / 200 : ℝ))) := by
    apply (div_le_iff₀ hNp).mpr
    have hh := mul_le_mul_of_nonneg_left hN
      (show 0 ≤ 2 * Real.exp (-(L ^ (199 / 200 : ℝ))) by positivity)
    have hc : (2 * Real.exp (-(L ^ (199 / 200 : ℝ)))) *
        ((1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ))) = 1 := by
      calc
        _ = Real.exp (-(L ^ (199 / 200 : ℝ))) *
            Real.exp (L ^ (199 / 200 : ℝ)) := by ring
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hc] at hh
    nlinarith only [hh]
  calc
    _ = (C₀ * (R + 1 : ℕ) * (n * Y + 1) ^ R) * (1 / (N : ℝ)) := by ring
    _ ≤ Real.exp ((C₀ + 4 * C) * L ^ (99 / 100 : ℝ) * Real.log L) *
        (2 * Real.exp (-(L ^ (199 / 200 : ℝ)))) := by gcongr
    _ ≤ Real.exp (L ^ (99 / 100 : ℝ) * Real.log L) *
        Real.exp ((C₀ + 4 * C) * L ^ (99 / 100 : ℝ) * Real.log L) *
          Real.exp (-(L ^ (199 / 200 : ℝ))) := by
      have he : 2 ≤ Real.exp (L ^ (99 / 100 : ℝ) * Real.log L) := by
        linarith [Real.add_one_le_exp (L ^ (99 / 100 : ℝ) * Real.log L)]
      calc
        _ = 2 * (Real.exp ((C₀ + 4 * C) * L ^ (99 / 100 : ℝ) * Real.log L) *
            Real.exp (-(L ^ (199 / 200 : ℝ)))) := by ring
        _ ≤ Real.exp (L ^ (99 / 100 : ℝ) * Real.log L) *
            (Real.exp ((C₀ + 4 * C) * L ^ (99 / 100 : ℝ) * Real.log L) *
              Real.exp (-(L ^ (199 / 200 : ℝ)))) :=
          mul_le_mul_of_nonneg_right he (by positivity)
        _ = _ := by ring
    _ = Real.exp ((C₀ + 4 * C + 1) * L ^ (99 / 100 : ℝ) * Real.log L -
        L ^ (199 / 200 : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := hsmall
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped Classical
theorem mrt_exponential_sieve_tail (M L : ℝ) (j : ℕ) (hL : 1 ≤ L)
    (hM : M ≤ 5 * Real.log L) (hj : 220 * Real.log L ≤ (j : ℝ)) :
    Real.exp (2 * M) / (2 : ℝ) ^ j ≤ L ^ (-100 : ℝ) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hh
    linarith
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num),
    ← Real.exp_sub, Real.rpow_def_of_pos hLp]
  apply Real.exp_le_exp.mpr
  have horder : 110 * Real.log L ≤ (j : ℝ) * Real.log 2 := by
    calc
      _ = (220 * Real.log L) * (1 / 2 : ℝ) := by ring
      _ ≤ (j : ℝ) * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hj (by norm_num)
      _ ≤ (j : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg j)
  nlinarith
theorem mrt_prime_band_card_le (P Q : ℝ) (hQ : 0 ≤ Q) :
    ((mrtPrimeBand P Q).card : ℝ) ≤ Q := by
  have hc : (mrtPrimeBand P Q).card ≤ (sievePrimesUpTo Q).card :=
    card_le_card sdiff_subset
  exact (show ((mrtPrimeBand P Q).card : ℝ) ≤ (sievePrimesUpTo Q).card by
    exact_mod_cast hc).trans (sievePrimesUpTo_card_le Q hQ)
theorem mrt_eventually_missing_band : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L : ℝ in atTop, ∀ P Q : ℝ, 2 ≤ P → P ≤ Q →
      Q ≤ Real.exp (L ^ (99 / 100 : ℝ)) →
      ∀ (A N : ℕ) [NeZero N],
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ N →
      (uniformFiniteLaw (Fin N)).probability
        (fun j => mrtPrimeAvoids (mrtPrimeBand P Q) (A + j.val)) ≤
        C * Real.log P / Real.log Q + 2 * L ^ (-100 : ℝ) := by
  obtain ⟨C, hC, hband⟩ := mrt_missing_band_probability
  obtain ⟨CM, _, hmass⟩ := primeReciprocalInput.rough_scale
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1), hmass,
    eventually_sieve_boundary_cost 222 1 (by norm_num) (by norm_num)] with
      L hL hmass hboundary
  intro P Q hP hPQ hQmax A N _ hN
  have hL1 : 1 ≤ L := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hL
  have hLp : 0 < L := zero_lt_one.trans_le hL1
  have hlog : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hL
  let r : ℕ := ⌈110 * Real.log L⌉₊
  have hrlo : 110 * Real.log L ≤ (r : ℝ) := Nat.le_ceil _
  have hrhi : (r : ℝ) < 110 * Real.log L + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hR : ((2 * r : ℕ) : ℝ) ≤ 222 * Real.log L := by
    push_cast
    nlinarith
  have hj : 220 * Real.log L ≤ ((2 * r + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hsub : mrtPrimeBand P Q ⊆
      sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ))) :=
    sdiff_subset.trans (mrt_sievePrimesUpTo_mono hQmax)
  have hM : (∑ p ∈ mrtPrimeBand P Q, 1 / (p : ℝ)) ≤ 5 * Real.log L := by
    calc
      _ ≤ ∑ p ∈ sievePrimesUpTo (Real.exp (L ^ (99 / 100 : ℝ))), 1 / (p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ (5 / 4 : ℝ) * Real.log L := hmass.2
      _ ≤ _ := by nlinarith
  have ht := mrt_exponential_sieve_tail _ L (2 * r + 1) hL1 hM hj
  have hb := hboundary Q ((mrtPrimeBand P Q).card : ℝ) N (2 * r) hQ0
    (Nat.cast_nonneg _) (mrt_prime_band_card_le P Q hQ0) hQmax hR hN
  have hh := hband P Q hP hPQ A N r
  simp only [one_div] at hb hh ht
  linarith
theorem mrt_eventually_atypical_family : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L : ℝ in atTop, ∀ (ι : Type*) [Fintype ι] (P Q : ι → ℝ),
      (∀ i, 2 ≤ P i) → (∀ i, P i ≤ Q i) →
      (∀ i, Q i ≤ Real.exp (L ^ (99 / 100 : ℝ))) →
      ∀ (A N : ℕ) [NeZero N],
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ N →
      (uniformFiniteLaw (Fin N)).probability
        (fun j => ¬mrtTypical univ (fun i => mrtPrimeBand (P i) (Q i)) (A + j.val)) ≤
        C * ∑ i, Real.log (P i) / Real.log (Q i) +
          2 * Fintype.card ι * L ^ (-100 : ℝ) := by
  obtain ⟨C, hC, hband⟩ := mrt_eventually_missing_band
  refine ⟨C, hC, ?_⟩
  filter_upwards [hband] with L hband
  intro ι _ P Q hP hPQ hQ A N _ hN
  calc
    _ ≤ ∑ i, (uniformFiniteLaw (Fin N)).probability
        (fun j => mrtPrimeAvoids (mrtPrimeBand (P i) (Q i)) (A + j.val)) :=
      mrtTypical_missing_union _ _ _
    _ ≤ ∑ i, (C * Real.log (P i) / Real.log (Q i) + 2 * L ^ (-100 : ℝ)) :=
      sum_le_sum (fun i _ => hband (P i) (Q i) (hP i) (hPQ i) (hQ i) A N hN)
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      rw [mul_sum]
      congr 1
      · apply sum_congr rfl
        intro i _
        ring
      · ring
end TwoPointCorrelations
end OAI
end

section
namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped Classical
theorem mrt_band_count_le_scale (Q L : ℝ) (J : ℕ) (hL : 1 ≤ L)
    (hlogQ : 1 ≤ Real.log Q)
    (hmax : ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (L ^ (99 / 100 : ℝ))) :
    (J : ℝ) ≤ L := by
  by_cases hJ : J = 0
  · simp [hJ, le_trans zero_le_one hL]
  have hJ1 : 1 ≤ J := by omega
  calc
    (J : ℝ) ≤ Real.log (mrtBandUpper Q J) :=
      mrt_band_index_le_log_upper Q J hJ1 hlogQ
    _ ≤ Real.log (Real.exp (L ^ (99 / 100 : ℝ))) :=
      Real.log_le_log (Real.exp_pos _)
        (hmax J (mem_Icc.mpr ⟨hJ1, le_rfl⟩))
    _ = L ^ (99 / 100 : ℝ) := Real.log_exp _
    _ ≤ L := Real.rpow_le_self_of_one_le hL (by norm_num)
theorem mrt_band_small_error (P Q L : ℝ) (J : ℕ) (hL : 1 ≤ L)
    (hP : 2 ≤ P) (hQ : 1 < Q) (hlogQ : Real.log Q ≤ L) (hJ : (J : ℝ) ≤ L) :
    2 * J * L ^ (-100 : ℝ) ≤ 4 * Real.log P / Real.log Q := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hlP : (1 / 2 : ℝ) ≤ Real.log P := by
    have hh := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    have hmono := Real.log_le_log (show (0 : ℝ) < 2 by norm_num) hP
    norm_num at hh
    linarith
  have hp : L ^ (-100 : ℝ) ≤ (L ^ 2)⁻¹ := by
    calc
      _ ≤ L ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = _ := by rw [Real.rpow_neg hLp.le, Real.rpow_two]
  calc
    _ ≤ 2 * L * (L ^ 2)⁻¹ := by gcongr
    _ = 2 / L := by field_simp
    _ ≤ _ := by
      apply (div_le_div_iff₀ hLp (Real.log_pos hQ)).mpr
      nlinarith
theorem mrt_typical_density : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L : ℝ in atTop, ∀ (P Q : ℝ) (J : ℕ),
      2 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
      (∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (L ^ (99 / 100 : ℝ))) →
      ∀ (A N : ℕ) [NeZero N],
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ N →
      (uniformFiniteLaw (Fin N)).probability
        (fun n => ¬mrtTypical univ
          (fun j : {j : ℕ // j ∈ (Icc 1 J : Finset ℕ)} =>
            mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) (A + n.val)) ≤
        C * Real.log P / Real.log Q := by
  obtain ⟨C, hC, hfamily⟩ := mrt_eventually_atypical_family
  refine ⟨2 * C + 4, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hfamily] with L hL hfamily
  intro P Q J hP hPQ hlogQ hmax A N _ hN
  have hQ : 1 < Q := lt_of_lt_of_le (by norm_num) (hP.trans hPQ)
  let ι := {j : ℕ // j ∈ (Icc 1 J : Finset ℕ)}
  have hh := hfamily ι (fun j => mrtBandLower P Q j) (fun j => mrtBandUpper Q j)
    (fun j => (mrt_band_endpoints P Q j (mem_Icc.mp j.property).1 hP hPQ hlogQ).1)
    (fun j => (mrt_band_endpoints P Q j (mem_Icc.mp j.property).1 hP hPQ hlogQ).2)
    (fun j => hmax j j.property) A N hN
  have hcard : Fintype.card ι = J := by simp [ι]
  have hsum : (∑ j : ι, Real.log (mrtBandLower P Q j) /
      Real.log (mrtBandUpper Q j)) =
      ∑ j ∈ Icc 1 J, Real.log (mrtBandLower P Q j) /
        Real.log (mrtBandUpper Q j) := by
    exact (sum_subtype (p := fun j : ℕ => j ∈ Icc 1 J) (Icc 1 J)
      (fun _ => Iff.rfl) (fun j => Real.log (mrtBandLower P Q j) /
        Real.log (mrtBandUpper Q j))).symm
  rw [hcard, hsum] at hh
  have hmain := mrt_band_ratio_sum P Q J (by linarith) hQ
  have hcount := mrt_band_count_le_scale Q L J hL hlogQ hmax
  by_cases hJ : J = 0
  · have hnonneg : 0 ≤ (2 * C + 4) * Real.log P / Real.log Q := by
      exact div_nonneg (mul_nonneg (by positivity)
        (Real.log_nonneg (by linarith))) (Real.log_pos hQ).le
    exact hh.trans (by simpa [hJ] using hnonneg)
  have hQmax : Q ≤ Real.exp (L ^ (99 / 100 : ℝ)) := by
    have hx := hmax 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rwa [mrtBandUpper_one Q (by linarith)] at hx
  have hlogmax : Real.log Q ≤ L := by
    calc
      _ ≤ Real.log (Real.exp (L ^ (99 / 100 : ℝ))) :=
        Real.log_le_log (by linarith) hQmax
      _ = L ^ (99 / 100 : ℝ) := Real.log_exp _
      _ ≤ L := Real.rpow_le_self_of_one_le hL (by norm_num)
  have herr := mrt_band_small_error P Q L J hL hP hQ hlogmax hcount
  have hscaled := mul_le_mul_of_nonneg_left hmain hC.le
  convert hh.trans (add_le_add hscaled herr) using 1
  ring
end TwoPointCorrelations
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical
theorem canonical_typical_iff (P Q η : ℝ) (J n : ℕ) :
    mrtTypical (range J) (canonicalMellinBands P Q η).primes n ↔
      mrtTypical univ
        (fun j : {j : ℕ // j ∈ (Icc 1 J : Finset ℕ)} =>
          mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)) n := by
  constructor
  · intro h j _
    have hj : j.val-1 ∈ range J := mem_range.mpr (by have := mem_Icc.mp j.property; omega)
    have he : j.val-1+1 = j.val := by have := mem_Icc.mp j.property; omega
    simpa only [canonicalMellinBands, he] using h (j.val-1) hj
  · intro h j hj
    have hj' : j+1 ∈ Icc 1 J := mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩
    exact h ⟨j+1, hj'⟩ (mem_univ _)
theorem uniformFiniteLaw_nat_count (N : ℕ) [NeZero N] (E : ℕ → Prop) :
    (uniformFiniteLaw (Fin N)).probability (fun j => E j.val) =
      (((range N).filter E).card : ℝ) / N := by
  unfold TwoPointCorrelations.FiniteLaw.probability TwoPointCorrelations.FiniteLaw.average
    uniformFiniteLaw
  simp only [Fintype.card_fin]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun n : ℕ => if E n then (1 : ℝ) else 0) N]
  rw [sum_boole]
  ring
theorem canonical_typical_count : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L : ℝ in atTop, ∀ (P Q η : ℝ) (J N : ℕ),
      2 ≤ P → P ≤ Q → 1 ≤ Real.log Q →
      (∀ j ∈ range J, mrtBandUpper Q (j+1) ≤ Real.exp (L^(99/100 : ℝ))) →
      0 < N → (1/2 : ℝ)*Real.exp (L^(199/200 : ℝ)) ≤ N →
      (((range N).filter fun n =>
          ¬mrtTypical (range J) (canonicalMellinBands P Q η).primes n).card : ℝ) / N ≤
        C*Real.log P/Real.log Q := by
  obtain ⟨C, hC, hbound⟩ := mrt_typical_density
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with L hL
  intro P Q η J N hP hPQ hQ hmax hN hsize
  let : NeZero N := ⟨hN.ne'⟩
  have hmax' : ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (L^(99/100 : ℝ)) := by
    intro j hj
    have hj' : j-1 ∈ range J := mem_range.mpr (by have := mem_Icc.mp hj; omega)
    simpa only [show j-1+1 = j by have := mem_Icc.mp hj; omega] using hmax (j-1) hj'
  have hh := hL P Q J hP hPQ hQ hmax' 0 N hsize
  simp only [Nat.zero_add, ← canonical_typical_iff P Q η J] at hh
  rw [uniformFiniteLaw_nat_count N (fun n =>
    ¬mrtTypical (range J) (canonicalMellinBands P Q η).primes n)] at hh
  convert hh using 2
  apply congrArg (fun k : ℕ => (k : ℝ))
  apply congrArg Finset.card
  ext n
  simp only [mem_filter]
theorem canonical_typical_prefix_count : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L : ℝ in atTop, ∀ (P Q η X : ℝ) (J : ℕ),
      2 ≤ P → P ≤ Q → 1 ≤ Real.log Q → 1 ≤ X →
      (∀ j ∈ range J, mrtBandUpper Q (j+1) ≤ Real.exp (L^(99/100 : ℝ))) →
      (1/2 : ℝ)*Real.exp (L^(199/200 : ℝ)) ≤ 3*X →
      (((range (⌊3*X⌋₊+1)).filter fun n =>
          ¬mrtTypical (range J) (canonicalMellinBands P Q η).primes n).card : ℝ) / X ≤
        C*Real.log P/Real.log Q := by
  obtain ⟨C, hC, hbound⟩ := canonical_typical_count
  refine ⟨4*C, by positivity, ?_⟩
  filter_upwards [hbound] with L hL
  intro P Q η X J hP hPQ hQ hX hmax hsize
  have hX0 : 0 < X := by linarith
  have hfloor := Nat.lt_floor_add_one (3*X)
  have hsize' : (1/2 : ℝ)*Real.exp (L^(199/200 : ℝ)) ≤ (⌊3*X⌋₊+1 : ℕ) := by
    push_cast
    linarith
  have hh := hL P Q η J (⌊3*X⌋₊+1) hP hPQ hQ hmax (by omega) hsize'
  have hmaxN : (⌊3*X⌋₊+1 : ℕ) ≤ 4*X := by
    have hf := Nat.floor_le (by linarith : 0 ≤ 3*X)
    push_cast
    linarith
  have hR : 0 ≤ C*Real.log P/Real.log Q := by
    exact div_nonneg (mul_nonneg hC.le (Real.log_nonneg (by linarith))) (by linarith)
  have hn0 : (0 : ℝ) < (⌊3*X⌋₊+1 : ℕ) := by positivity
  apply (div_le_iff₀ hX0).mpr
  have hh' := (div_le_iff₀ hn0).mp hh
  calc
    _ ≤ (C*Real.log P/Real.log Q)*(⌊3*X⌋₊+1 : ℕ) := hh'
    _ ≤ (C*Real.log P/Real.log Q)*(4*X) := mul_le_mul_of_nonneg_left hmaxN hR
    _ = _ := by ring
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset MeasureTheory
open scoped Classical
theorem angularMellinPolynomial_sub (S : Finset ℕ) (a b : ℕ → ℂ) (t : ℝ) :
    angularMellinPolynomial S (fun n => a n-b n) t =
      angularMellinPolynomial S a t-angularMellinPolynomial S b t := by
  unfold angularMellinPolynomial
  simp_rw [sub_div, sub_mul]
  rw [Finset.sum_sub_distrib]
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
open scoped Classical
theorem angularMellin_restriction_error_energy (E : ℕ → Prop) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N))
      (fun n => (if E n then f n else 0)-f n) t‖^2) ≤
      8*Real.exp 1*(T/N+2)*(((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/N := by
  classical
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hs : (∑ n ∈ Ioc N (2*N),
      ‖((if E n then f n else 0)-f n)/(n:ℂ)‖^2) ≤
      (((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/(N:ℝ)^2 := by
    calc
      _ ≤ ∑ n ∈ Ioc N (2*N), if ¬E n then (1/(N:ℝ))^2 else 0 := by
        apply sum_le_sum
        intro n hn
        have hnr : 0 < (n:ℝ) := by exact_mod_cast hN.trans (mem_Ioc.mp hn).1
        by_cases he : E n
        · simp [he]
        · simp only [he,ite_false,not_false_eq_true,ite_true,zero_sub,norm_div,
            norm_neg,Complex.norm_natCast]
          apply pow_le_pow_left₀ (by positivity)
          exact (div_le_div_of_nonneg_right (hf n) hnr.le).trans
            (one_div_le_one_div_of_le hNr (by exact_mod_cast (mem_Ioc.mp hn).1.le))
      _ = _ := by
        rw [← sum_filter,sum_const,nsmul_eq_mul,div_pow]
        ring
  have hb := mrt_dirichlet_mean_square_subset (Ioc N (2*N)) (N := 2*N) (by
    intro n hn
    exact mem_Ioc.mpr ⟨hN.trans (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2⟩)
    (fun n => ((if E n then f n else 0)-f n)/(n:ℂ)) hT
  change (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N))
    (fun n => (if E n then f n else 0)-f n) t‖^2) ≤ _ at hb
  apply hb.trans
  calc
    _ ≤ 8*Real.exp 1*(T+((2*N:ℕ):ℝ))*
        ((((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/(N:ℝ)^2) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by push_cast; field_simp
theorem angularMellin_restriction_energy (E : ℕ → Prop) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {S : Set ℝ} (hS : S ⊆ Set.Ioc (-T) T) :
    (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N))
      (fun n => if E n then f n else 0) t‖^2) ≤
      2*(∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2)+
        16*Real.exp 1*(T/N+2)*(((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/N := by
  classical
  have hs := mrt_restricted_energy_split
    (angularMellinPolynomial (Ioc N (2*N)) (fun n => if E n then f n else 0))
    (angularMellinPolynomial (Ioc N (2*N)) f)
    (angularMellinPolynomial_continuous _ _) (angularMellinPolynomial_continuous _ _) hT.le hS
  simp_rw [← angularMellinPolynomial_sub] at hs
  have he := angularMellin_restriction_error_energy E f hf hN hT
  calc
    _ ≤ _ := hs
    _ ≤ 2*(8*Real.exp 1*(T/N+2)*
        (((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/N)+
        2*(∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2) := by
      gcongr
    _ = _ := by ring
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
open scoped Classical
theorem angularMellin_energy_of_restriction (E : ℕ → Prop) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {S : Set ℝ} (hS : S ⊆ Set.Ioc (-T) T) :
    (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2) ≤
      2*(∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N))
        (fun n => if E n then f n else 0) t‖^2)+
      16*Real.exp 1*(T/N+2)*(((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/N := by
  classical
  have hs := mrt_restricted_energy_split
    (angularMellinPolynomial (Ioc N (2*N)) f)
    (angularMellinPolynomial (Ioc N (2*N)) (fun n => if E n then f n else 0))
    (angularMellinPolynomial_continuous _ _) (angularMellinPolynomial_continuous _ _) hT.le hS
  have he := angularMellin_restriction_error_energy E f hf hN hT
  simp_rw [angularMellinPolynomial_sub, norm_sub_rev] at he
  calc
    _ ≤ _ := hs
    _ ≤ 2*(8*Real.exp 1*(T/N+2)*
        (((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/N)+
        2*(∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N))
          (fun n => if E n then f n else 0) t‖^2) := by gcongr
    _ = _ := by ring
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
open scoped Classical
theorem canonical_full_energy {P Q η : ℝ} {J N : ℕ} (hJ : 0 < J)
    (hPbig : 2*Real.exp 1 ≤ P) (hP : 2 ≤ Real.log P) (hPQ : P ≤ Q)
    (hη : 0 < η) (hη' : η ≤ 1/12)
    (hbudget : 8192*(Real.log (Real.log Q)+1) ≤ η*Real.log P)
    (hH : 2 ≤ mrtBaseResolution P Q η) (hN : 0 < N)
    (hupper : ∀ j ∈ range J, 2*mrtBandUpper Q (j+1) ≤ N)
    (F : ℕ → ℂ) (hF : Multiplicative F) (hb : ∀ n, ‖F n‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) {S : Set ℝ} (hSm : MeasurableSet S)
    (hS : S ⊆ Set.Ioc (-T) T) :
    (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2) ≤
      4*(∫ t in S ∩ mrtNoSmallBand (canonicalMellinBands P Q η).bins
        ((canonicalMellinBands P Q η).polynomial F) (canonicalMellinBands P Q η).threshold J,
        ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2)+
      2*(2816*Real.exp 1*(T/N+1)*(8/P+4/(mrtBaseResolution P Q η))+
        1024*Real.exp 2*(T*Q/N+1)*(mrtBaseResolution P Q η)⁻¹+2*(T/N+1)/P)+
      48*Real.exp 1*(T/N+2)*
        (((Ioc N (2*N)).filter fun n =>
          ¬mrtTypical (range J) (canonicalMellinBands P Q η).primes n).card:ℝ)/N := by
  classical
  let E := mrtTypical (range J) (canonicalMellinBands P Q η).primes
  let R := S ∩ mrtNoSmallBand (canonicalMellinBands P Q η).bins
    ((canonicalMellinBands P Q η).polynomial F) (canonicalMellinBands P Q η).threshold J
  have hr := angularMellin_energy_of_restriction E F hb hN hT hS
  have hm := angularMellin_restriction_energy E F hb hN hT
    (Set.inter_subset_left.trans hS : R ⊆ Set.Ioc (-T) T)
  have hc := canonical_mellin_energy_bound hJ hPbig hP hPQ hη hη' hbudget hH hN hupper
    F hF (fun n _ => hb n) hT hSm hS
  change (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2) ≤
    2*(∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N))
      (mrtTypicalCoefficient (range J) (canonicalMellinBands P Q η).primes F) t‖^2)+_ at hr
  change (∫ t in R, ‖angularMellinPolynomial (Ioc N (2*N))
    (mrtTypicalCoefficient (range J) (canonicalMellinBands P Q η).primes F) t‖^2) ≤ _ at hm
  dsimp only [E,R] at hr hm
  linear_combination hr + 2*hm + 2*hc
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology Classical
theorem exists_mellin_band_above (Q Y : ℝ) (hQ : 1 ≤ Real.log Q) :
    ∃ j : ℕ, Y < Real.log (mrtBandUpper Q (j+1)) := by
  obtain ⟨j, hj⟩ := exists_nat_gt Y
  refine ⟨j, hj.trans_le ?_⟩
  have hjs : (j : ℝ) ≤ (j+1 : ℕ) := by exact_mod_cast (show j ≤ j+1 by omega)
  exact hjs.trans (mrt_band_index_le_log_upper Q (j+1) (by omega) hQ)
noncomputable def mellinBandCount (Q Y : ℝ) (hQ : 1 ≤ Real.log Q) : ℕ :=
  Nat.find (exists_mellin_band_above Q Y hQ)
theorem mellinBandCount_next (Q Y : ℝ) (hQ : 1 ≤ Real.log Q) :
    Y < Real.log (mrtBandUpper Q (mellinBandCount Q Y hQ+1)) :=
  Nat.find_spec (exists_mellin_band_above Q Y hQ)
theorem mellinBandCount_good (Q Y : ℝ) (hQ : 1 ≤ Real.log Q)
    {j : ℕ} (hj : j < mellinBandCount Q Y hQ) :
    mrtBandUpper Q (j+1) ≤ Real.exp Y := by
  have hh : ¬Y < Real.log (mrtBandUpper Q (j+1)) :=
    Nat.find_min (exists_mellin_band_above Q Y hQ) hj
  have hl := le_of_not_gt hh
  have hup : 0 < mrtBandUpper Q (j+1) := Real.exp_pos _
  calc
    _ = Real.exp (Real.log (mrtBandUpper Q (j+1))) := (Real.exp_log hup).symm
    _ ≤ _ := Real.exp_le_exp.mpr hl
theorem mellinBandCount_tendsto (Q : ℝ) (hQ : 1 ≤ Real.log Q) :
    Tendsto (fun Y => mellinBandCount Q Y hQ) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (Real.log (mrtBandUpper Q (b+1)))] with Y hY
  by_contra hnot
  have hb : mellinBandCount Q Y hQ+1 ≤ b+1 := by omega
  have hh := mrt_log_band_upper_mono hQ (by omega) hb
  linarith [mellinBandCount_next Q Y hQ]
theorem twice_exp_sqrt_log_le {X : ℝ} (hX : 0 < X) (hL : 4 ≤ Real.log X) :
    2*Real.exp (Real.sqrt (Real.log X)) ≤ X := by
  have hs : Real.sqrt (Real.log X) ≤ Real.log X/2 := by
    apply (Real.sqrt_le_iff).mpr
    constructor <;> nlinarith
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ = Real.exp (Real.log 2 + Real.sqrt (Real.log X)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr (by linarith)
    _ = X := Real.exp_log hX
theorem selected_mellin_bands_fit (Q X : ℝ) (hQ : 1 ≤ Real.log Q)
    (hX : 0 < X) (hL : 4 ≤ Real.log X) :
    ∀ j ∈ range (mellinBandCount Q (Real.sqrt (Real.log X)) hQ),
      2*mrtBandUpper Q (j+1) ≤ X := by
  intro j hj
  exact (mul_le_mul_of_nonneg_left
    (mellinBandCount_good Q _ hQ (mem_range.mp hj)) (by norm_num)).trans
    (twice_exp_sqrt_log_le hX hL)
theorem selected_mellin_bands_sieve (Q X : ℝ) (hQ : 1 ≤ Real.log Q)
    (hL : 1 ≤ Real.log X) :
    ∀ j ∈ range (mellinBandCount Q (Real.sqrt (Real.log X)) hQ),
      mrtBandUpper Q (j+1) ≤ Real.exp ((Real.log X)^(99/100 : ℝ)) := by
  intro j hj
  apply (mellinBandCount_good Q _ hQ (mem_range.mp hj)).trans
  apply Real.exp_le_exp.mpr
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
theorem selected_mellin_count : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ X : ℝ in atTop, ∀ P Q η : ℝ, 2 ≤ P → P ≤ Q →
      ∀ hQ : 1 ≤ Real.log Q,
      (((range (⌊3*X⌋₊+1)).filter fun n =>
        ¬mrtTypical (range (mellinBandCount Q (Real.sqrt (Real.log X)) hQ))
          (canonicalMellinBands P Q η).primes n).card : ℝ) / X ≤ C*Real.log P/Real.log Q := by
  obtain ⟨C, hC, hbound⟩ := canonical_typical_prefix_count
  refine ⟨C, hC, ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually hbound,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 4),
    eventually_ge_atTop (1 : ℝ)] with X hbound hL hX
  intro P Q η hP hPQ hQ
  apply hbound P Q η X _ hP hPQ hQ hX (selected_mellin_bands_sieve Q X hQ (by linarith))
  have hX0 : 0 < X := by linarith
  have hr : (Real.log X)^(199/200 : ℝ) ≤ Real.log X :=
    Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
  have he := Real.exp_le_exp.mpr hr
  rw [Real.exp_log hX0] at he
  linarith
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
theorem selected_dyadic_missing : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ P Q η : ℝ, 2 ≤ P → P ≤ Q →
      ∀ hQ : 1 ≤ Real.log Q,
      (((Ioc N (2*N)).filter fun n =>
        ¬mrtTypical (range (mellinBandCount Q (Real.sqrt (Real.log (N:ℝ))) hQ))
          (canonicalMellinBands P Q η).primes n).card:ℝ)/N ≤ C*Real.log P/Real.log Q := by
  obtain ⟨C,hC,hbound⟩ := selected_mellin_count
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound.filter_mono tendsto_natCast_atTop_atTop] with N hN
  intro P Q η hP hPQ hQ
  apply le_trans _ (hN P Q η hP hPQ hQ)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hn,hbad⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨mem_range.mpr ?_,hbad⟩
  have hle : (n:ℝ) ≤ 3*(N:ℝ) := by
    have hh : (n:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast (mem_Ioc.mp hn).2
    linarith [show (0:ℝ)≤N by positivity]
  have hlt : (n:ℝ) < (⌊3*(N:ℝ)⌋₊:ℝ)+1 :=
    hle.trans_lt (Nat.lt_floor_add_one (3*(N:ℝ)))
  exact_mod_cast hlt
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Filter TwoPointCorrelations
open scoped Topology
noncomputable def mellinFirstPrime (H : ℝ) : ℝ := (Real.log H)^(300000 : ℝ)
noncomputable def mellinLastPrime (H : ℝ) : ℝ := H^(1/2 : ℝ)
noncomputable def mellinResolution (H : ℝ) : ℝ :=
  mrtBaseResolution (mellinFirstPrime H) (mellinLastPrime H) (1/12)
theorem mellinFirstPrime_tendsto : Tendsto mellinFirstPrime atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 300000)).comp Real.tendsto_log_atTop
theorem mellinLastPrime_tendsto : Tendsto mellinLastPrime atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)
theorem mellinFirstPrime_div_last_tendsto :
    Tendsto (fun H => mellinFirstPrime H / mellinLastPrime H) atTop (𝓝 0) :=
  log_power_div_power_tendsto_zero 300000 (by norm_num)
theorem mellinLastPrime_div_length_tendsto :
    Tendsto (fun H => mellinLastPrime H / H) atTop (𝓝 0) := by
  have hh := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
  dsimp [mellinLastPrime]
  have he : H^(1/2 : ℝ)/H = H^(-1/2 : ℝ) := by
    calc
      _ = H^(1/2 : ℝ)/H^(1 : ℝ) := by rw [Real.rpow_one]
      _ = H^((1/2 : ℝ)-1) := (Real.rpow_sub hH _ _).symm
      _ = _ := by norm_num
  simpa only [neg_div] using he.symm
theorem mellinResolution_eventually :
    ∀ᶠ H : ℝ in atTop, mellinResolution H =
      Real.exp ((74999/3 : ℝ)*Real.log (Real.log H) - (1/3 : ℝ)*Real.log (1/2 : ℝ)) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    eventually_gt_atTop (0 : ℝ)] with H hH hH0
  unfold mellinResolution mrtBaseResolution mellinFirstPrime mellinLastPrime
  rw [Real.log_rpow hH, Real.log_rpow hH0,
    Real.log_mul (by norm_num : (1/2 : ℝ) ≠ 0) hH.ne']
  congr 1
  ring
theorem mellinResolution_tendsto : Tendsto mellinResolution atTop atTop := by
  have hm := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).const_mul_atTop
    (by norm_num : (0 : ℝ) < 74999/3)
  have hl : Tendsto (fun H : ℝ => (74999/3 : ℝ)*Real.log (Real.log H) -
      (1/3 : ℝ)*Real.log (1/2 : ℝ)) atTop atTop := by
    simpa only [sub_eq_add_neg, Function.comp_apply] using
      tendsto_atTop_add_const_right atTop (-((1/3 : ℝ)*Real.log (1/2 : ℝ))) hm
  have hh := Real.tendsto_exp_atTop.comp hl
  exact hh.congr' (mellinResolution_eventually.mono fun _ h => h.symm)
theorem eventually_mellin_application_scales :
    ∀ᶠ H : ℝ in atTop,
      2*Real.exp 1 ≤ mellinFirstPrime H ∧
      mellinFirstPrime H ≤ mellinLastPrime H ∧
      2 ≤ Real.log (mellinFirstPrime H) ∧ 1 ≤ Real.log (mellinLastPrime H) ∧
      8192*(Real.log (Real.log (mellinLastPrime H))+1) ≤
        (1/12 : ℝ)*Real.log (mellinFirstPrime H) ∧
      2 ≤ mellinResolution H := by
  have hPlog := Real.tendsto_log_atTop.comp mellinFirstPrime_tendsto
  have hQlog := Real.tendsto_log_atTop.comp mellinLastPrime_tendsto
  filter_upwards [mellinFirstPrime_tendsto.eventually (eventually_ge_atTop (2*Real.exp 1)),
    mellinFirstPrime_div_last_tendsto.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    hPlog.eventually (eventually_ge_atTop 2), hQlog.eventually (eventually_ge_atTop 1),
    mellinResolution_tendsto.eventually (eventually_ge_atTop 2),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (1 : ℝ)] with H hP hPQ hLP hLQ hR hLL hH
  have hH0 : 0 < H := by linarith
  have hlogH : 0 < Real.log H := Real.log_pos hH
  refine ⟨hP, (div_le_one (Real.rpow_pos_of_pos hH0 _)).mp hPQ, hLP, hLQ, ?_, hR⟩
  rw [mellinFirstPrime, mellinLastPrime, Real.log_rpow hlogH, Real.log_rpow hH0,
    Real.log_mul (by norm_num : (1/2 : ℝ) ≠ 0) hlogH.ne']
  simp only [Function.comp_apply] at hLL
  have hhalf : Real.log (1/2 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  nlinarith
theorem mellin_typical_cost_tendsto_zero :
    Tendsto (fun H => Real.log (mellinFirstPrime H) / Real.log (mellinLastPrime H))
      atTop (𝓝 0) := by
  have hh := (log_power_div_power_tendsto_zero 1 (by norm_num : (0 : ℝ) < 1)).comp
    Real.tendsto_log_atTop
  simp only [Real.rpow_one] at hh
  have hs := hh.const_mul 600000
  simp only [mul_zero] at hs
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with H hH
  have hH0 : 0 < H := by linarith
  have hlog : 0 < Real.log H := Real.log_pos hH
  rw [mellinFirstPrime, mellinLastPrime, Real.log_rpow hlog, Real.log_rpow hH0]
  dsimp only [Function.comp_apply]
  ring
noncomputable def mellinWindowCost (H : ℝ) : ℝ :=
  2816*Real.exp 1*(H⁻¹+1)*(8/(mellinFirstPrime H)+4/(mellinResolution H)) +
  1024*Real.exp 2*(mellinLastPrime H/H+1)/(mellinResolution H) +
  2*(H⁻¹+1)/(mellinFirstPrime H)
theorem mellinWindowCost_tendsto_zero : Tendsto mellinWindowCost atTop (𝓝 0) := by
  have hH : Tendsto (fun H : ℝ => H⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hP := tendsto_inv_atTop_zero.comp mellinFirstPrime_tendsto
  have hR := tendsto_inv_atTop_zero.comp mellinResolution_tendsto
  have hQ := mellinLastPrime_div_length_tendsto
  have h1 := ((hH.add_const 1).const_mul (2816*Real.exp 1)).mul
    ((hP.const_mul 8).add (hR.const_mul 4))
  have h2 := ((hQ.add_const 1).const_mul (1024*Real.exp 2)).mul hR
  have h3 := ((hH.add_const 1).const_mul 2).mul hP
  unfold mellinWindowCost
  simpa only [Function.comp_apply, mul_zero, add_zero, div_eq_mul_inv, mul_assoc]
    using (h1.add h2).add h3
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Filter TwoPointCorrelations
open scoped Topology
noncomputable def canonicalAffineBase (C H : ℝ) : ℝ :=
  5632*Real.exp 1*(8/mellinFirstPrime H+4/mellinResolution H)+
    2048*Real.exp 2/mellinResolution H+4/mellinFirstPrime H+
    96*Real.exp 1*C*Real.log (mellinFirstPrime H)/Real.log (mellinLastPrime H)
noncomputable def canonicalAffineSlope (C H : ℝ) : ℝ :=
  5632*Real.exp 1*(8/mellinFirstPrime H+4/mellinResolution H)+
    2048*Real.exp 2*mellinLastPrime H/mellinResolution H+4/mellinFirstPrime H+
    48*Real.exp 1*C*Real.log (mellinFirstPrime H)/Real.log (mellinLastPrime H)
theorem canonical_affine_budget (C : ℝ) :
    Tendsto (fun H => canonicalAffineBase C H+canonicalAffineSlope C H/H) atTop (𝓝 0) := by
  have h1 := mellinWindowCost_tendsto_zero.const_mul 2
  have h2 := ((tendsto_inv_atTop_zero.add_const 2).mul mellin_typical_cost_tendsto_zero).const_mul
    (48*Real.exp 1*C)
  have hh := h1.add h2
  simp only [mul_zero,add_zero] at hh
  convert hh using 1
  funext H
  dsimp only [canonicalAffineBase,canonicalAffineSlope,mellinWindowCost]
  ring
theorem canonical_affine_nonneg {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ H : ℝ in atTop, 0 ≤ canonicalAffineBase C H ∧ 0 ≤ canonicalAffineSlope C H := by
  filter_upwards [eventually_mellin_application_scales] with H hH
  have hP : 0 ≤ mellinFirstPrime H := by linarith [hH.1,Real.exp_pos 1]
  have hQ : 0 ≤ mellinLastPrime H := hP.trans hH.2.1
  have hR : 0 ≤ mellinResolution H := by linarith [hH.2.2.2.2.2]
  have hlogP : 0 ≤ Real.log (mellinFirstPrime H) := by linarith [hH.2.2.1]
  have hlogQ : 0 ≤ Real.log (mellinLastPrime H) := by linarith [hH.2.2.2.1]
  constructor <;> dsimp [canonicalAffineBase,canonicalAffineSlope] <;> positivity
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology
theorem canonical_affine_energy : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ H : ℝ in atTop, ∀ hQ : 1 ≤ Real.log (mellinLastPrime H),
    ∀ᶠ N : ℕ in atTop,
      let B := canonicalMellinBands (mellinFirstPrime H) (mellinLastPrime H) (1/12)
      let J := mellinBandCount (mellinLastPrime H) (Real.sqrt (Real.log (N:ℝ))) hQ
      ∀ (F : ℕ → ℂ), Multiplicative F → (∀ n, ‖F n‖ ≤ 1) →
      ∀ (S : Set ℝ) (T : ℝ), MeasurableSet S → 0 < T →
      S ⊆ Set.Ioc (-T) T →
      (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2) ≤
        4*(∫ t in S ∩ mrtNoSmallBand B.bins (B.polynomial F) B.threshold J,
          ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2)+
        canonicalAffineBase C H+canonicalAffineSlope C H*T/N := by
  obtain ⟨C,hC,hcount⟩ := selected_dyadic_missing
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_mellin_application_scales,eventually_ge_atTop (1:ℝ)] with H hscale hH
  intro hQ
  obtain ⟨hPbig,hPQ,hlogP,_hlogQ,hbudget,hR⟩ := hscale
  have hJ := ((mellinBandCount_tendsto (mellinLastPrime H) hQ).comp
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).eventually
    (eventually_ge_atTop 1)
  filter_upwards [hcount,hJ,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 4),eventually_gt_atTop (0:ℕ)] with N hcount hJ hlogN hN
  dsimp only
  intro F hF hb S T hSm hT hS
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hP0 : 0 < mellinFirstPrime H := lt_of_lt_of_le (by positivity) hPbig
  have hP2 : 2 ≤ mellinFirstPrime H := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hh := canonical_full_energy (by exact hJ) hPbig hlogP hPQ
    (by norm_num : (0:ℝ)<1/12) (by norm_num) hbudget hR hN
    (selected_mellin_bands_fit _ _ hQ hn hlogN) F hF hb hT hSm hS
  have hd := hcount (mellinFirstPrime H) (mellinLastPrime H) (1/12) hP2 hPQ hQ
  have hbad := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 48*Real.exp 1*(T/N+2) by positivity)
  have hbad' : 48*Real.exp 1*(T/N+2)*
      (((Ioc N (2*N)).filter fun n =>
        ¬mrtTypical (range (mellinBandCount (mellinLastPrime H) (Real.sqrt (Real.log (N:ℝ))) hQ))
          (canonicalMellinBands (mellinFirstPrime H) (mellinLastPrime H) (1/12)).primes n).card:ℝ)/N ≤
      48*Real.exp 1*(T/N+2)*(C*Real.log (mellinFirstPrime H)/Real.log (mellinLastPrime H)) := by
    convert hbad using 1; ring
  dsimp only [canonicalAffineBase,canonicalAffineSlope,mellinResolution]
  linear_combination hh + hbad'
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
theorem auxiliary_band_missing_bound : ∃ C M : ℝ, 0 < C ∧ 0 ≤ M ∧
    ∀ P Q R : ℝ, 2 ≤ P → P ≤ Q → 1 ≤ R → Real.log Q=R*Real.log P →
    ∀ (A N : ℕ) [NeZero N] (r : ℕ),
      (uniformFiniteLaw (Fin N)).probability
        (fun j => mrtPrimeAvoids (mrtPrimeBand P Q) (A+j.val)) ≤
        C/R+Real.exp (2*(Real.log R+M))/(2:ℝ)^(2*r+1)+
        ((2*r+1:ℕ):ℝ)*2^(2*r)*Q^(4*r)/(N:ℝ) := by
  obtain ⟨C,hC,hbound⟩ := mrt_missing_band_probability
  obtain ⟨M,hM,hmass⟩ := mrt_prime_band_mertens
  refine ⟨C,M,hC,hM,?_⟩
  intro P Q R hP hPQ hR hrel A N _ r
  have hP0 : 0 < P := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hR0 : 0 < R := by linarith
  have hlP : 0 < Real.log P := Real.log_pos (by linarith)
  have he : Real.log (Real.log Q)-Real.log (Real.log P)=Real.log R := by
    rw [hrel,Real.log_mul hR0.ne' hlP.ne']
    ring
  have hm : (∑ p ∈ mrtPrimeBand P Q,1/(p:ℝ)) ≤ Real.log R+M := by
    have hh := (abs_le.mp (hmass P Q hP hPQ)).2
    rw [he] at hh
    linarith
  have hmain : C*Real.log P/Real.log Q=C/R := by
    rw [hrel]
    field_simp
  have hb : ((mrtPrimeBand P Q).card:ℝ)*Q+1 ≤ 2*Q^2 := by
    have hc := mrt_prime_band_card_le P Q (by linarith)
    have hh := mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ Q)
    nlinarith [sq_nonneg (Q-1)]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ ((mrtPrimeBand P Q).card:ℝ)*Q+1) hb (2*r)
  have hpow' : (((mrtPrimeBand P Q).card:ℝ)*Q+1)^(2*r) ≤ 2^(2*r)*Q^(4*r) := by
    convert hpow using 1
    rw [mul_pow,← pow_mul]
    congr 2
    omega
  have hh := hbound P Q hP hPQ A N r
  rw [hmain] at hh
  apply hh.trans
  apply add_le_add
  · exact add_le_add le_rfl
      (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity))
  · have hp := mul_le_mul_of_nonneg_left hpow'
      (by positivity : 0 ≤ 1/(N:ℝ)*((2*r+1:ℕ):ℝ))
    convert hp using 1; ring
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
theorem auxiliary_power_boundary_tendsto {β : ℝ} (r : ℕ)
    (hβ : β*(4*r:ℕ)<1) :
    Tendsto (fun X : ℝ => ((2*r+1:ℕ):ℝ)*2^(2*r)*(X^β)^(4*r)/X)
      atTop (𝓝 0) := by
  have hpow := tendsto_rpow_neg_atTop (show 0 < 1-β*(4*r:ℕ) by linarith)
  have hh := hpow.const_mul (((2*r+1:ℕ):ℝ)*2^(2*r))
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  rw [← Real.rpow_mul_natCast hX.le,
    show -(1-β*(4*r:ℕ))=β*(4*r:ℕ)-1 by ring,Real.rpow_sub_one hX.ne']
  ring
theorem auxiliary_power_missing : ∃ C M : ℝ, 0 < C ∧ 0 ≤ M ∧
    ∀ R β : ℝ, 1 ≤ R → 0 < β → ∀ r : ℕ, β*(4*r:ℕ)<1 →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ (A N : ℕ) [NeZero N], X ≤ (N:ℝ) →
      (uniformFiniteLaw (Fin N)).probability
        (fun j => mrtPrimeAvoids (mrtPrimeBand (X^(β/R)) (X^β)) (A+j.val)) ≤
        C/R+Real.exp (2*(Real.log R+M))/(2:ℝ)^(2*r+1)+ε := by
  obtain ⟨C,M,hC,hM,hbound⟩ := auxiliary_band_missing_bound
  refine ⟨C,M,hC,hM,?_⟩
  intro R β hR hβ r hsmall ε hε
  have hR0 : 0 < R := by linarith
  have hleft := tendsto_rpow_atTop (div_pos hβ hR0)
  filter_upwards [hleft.eventually (eventually_ge_atTop 2),eventually_gt_atTop (1:ℝ),
    (auxiliary_power_boundary_tendsto r hsmall).eventually (eventually_lt_nhds hε)] with
    X hP hX herr
  intro A N _ hXN
  have hN0 : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
  have hPQ : X^(β/R) ≤ X^β := by
    apply Real.rpow_le_rpow_of_exponent_le hX.le
    exact (div_le_self hβ.le hR)
  have hlog : Real.log (X^β)=R*Real.log (X^(β/R)) := by
    rw [Real.log_rpow (by linarith : 0<X),Real.log_rpow (by linarith : 0<X)]
    field_simp
  have hh := hbound (X^(β/R)) (X^β) R hP hPQ hR hlog A N r
  apply hh.trans
  apply add_le_add le_rfl
  calc
    _ ≤ ((2*r+1:ℕ):ℝ)*2^(2*r)*(X^β)^(4*r)/X :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hXN
    _ ≤ ε := herr.le
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
theorem uniformFiniteLaw_shifted_count (A N : ℕ) [NeZero N] (E : ℕ → Prop) :
    (uniformFiniteLaw (Fin N)).probability (fun j => E (A+j.val)) =
      (((Ico A (A+N)).filter E).card:ℝ)/N := by
  rw [uniformFiniteLaw_nat_count N (fun n => E (A+n))]
  have he : (((range N).filter (fun n => E (A+n))).image (fun n => A+n)) =
      (Ico A (A+N)).filter E := by
    ext n
    simp only [mem_image,mem_filter,mem_range,mem_Ico]
    constructor
    · rintro ⟨k,⟨hk,hEk⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,hEk⟩
    · rintro ⟨⟨hlo,hhi⟩,hEn⟩
      refine ⟨n-A,⟨by omega,?_⟩,by omega⟩
      simpa only [Nat.add_sub_of_le hlo] using hEn
  rw [← he,card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]
theorem uniformFiniteLaw_dyadic_count (N : ℕ) [NeZero N] (E : ℕ → Prop) :
    (uniformFiniteLaw (Fin N)).probability (fun j => E (N+1+j.val)) =
      (((Ioc N (2*N)).filter E).card:ℝ)/N := by
  rw [uniformFiniteLaw_shifted_count]
  have he : Ico (N+1) (N+1+N)=Ioc N (2*N) := by
    ext n
    simp only [mem_Ico,mem_Ioc]
    omega
  rw [he]
theorem auxiliary_power_missing_count : ∃ C M : ℝ, 0 < C ∧ 0 ≤ M ∧
    ∀ R β : ℝ, 1 ≤ R → 0 < β → ∀ r : ℕ, β*(4*r:ℕ)<1 →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (((Ioc N (2*N)).filter fun n =>
        mrtPrimeAvoids (mrtPrimeBand ((N:ℝ)^(β/R)) ((N:ℝ)^β)) n).card:ℝ)/N ≤
        C/R+Real.exp (2*(Real.log R+M))/(2:ℝ)^(2*r+1)+ε := by
  obtain ⟨C,M,hC,hM,hbound⟩ := auxiliary_power_missing
  refine ⟨C,M,hC,hM,?_⟩
  intro R β hR hβ r hsmall ε hε
  have hh := (hbound R β hR hβ r hsmall ε hε).filter_mono tendsto_natCast_atTop_atTop
  filter_upwards [hh,eventually_gt_atTop (0:ℕ)] with N hN hN0
  let : NeZero N := ⟨hN0.ne'⟩
  have hb := hN (N+1) N le_rfl
  rwa [uniformFiniteLaw_dyadic_count] at hb
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
theorem exists_auxiliary_power_band {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) :
    ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ β < d ∧
      ∀ᶠ N : ℕ in atTop,
        (((Ioc N (2*N)).filter fun n =>
          mrtPrimeAvoids (mrtPrimeBand ((N:ℝ)^α) ((N:ℝ)^β)) n).card:ℝ)/N ≤ ε := by
  obtain ⟨C,M,hC,_hM,hbound⟩ := auxiliary_power_missing_count
  let R := max 1 (3*C/ε)
  have hR : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hmain : C/R ≤ ε/3 := by
    apply (div_le_iff₀ hR0).mpr
    have hh := (div_le_iff₀ hε).mp (show 3*C/ε ≤ R from le_max_right _ _)
    nlinarith
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt
    (3*Real.exp (2*(Real.log R+M))/ε) (by norm_num : (1:ℝ)<2)
  have htail : Real.exp (2*(Real.log R+M))/(2:ℝ)^(2*r+1) ≤ ε/3 := by
    have hp : (2:ℝ)^r ≤ 2^(2*r+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hh := (div_lt_iff₀ hε).mp (hr.trans_le hp)
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2^(2*r+1))).mpr
    nlinarith
  let β := min (d/2) (1/(8*((r:ℝ)+1)))
  have hβ : 0 < β := lt_min (by positivity) (by positivity)
  have hβd : β < d := (min_le_left _ _).trans_lt (by linarith)
  have hsmall : β*(4*r:ℕ)<1 := by
    have hb := min_le_right (d/2) (1/(8*((r:ℝ)+1)))
    change β ≤ _ at hb
    have hh := (le_div_iff₀ (by positivity : 0<8*((r:ℝ)+1))).mp hb
    push_cast
    nlinarith [show (0:ℝ)≤r by positivity]
  refine ⟨β/R,β,div_pos hβ hR0,div_le_self hβ.le hR,hβd,?_⟩
  filter_upwards [hbound R β hR hβ r hsmall (ε/3) (by positivity)] with N hN
  linarith
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem auxiliary_cofactor_floor_scales :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℝ, 1 ≤ a → a ≤ (N:ℝ)^(1/4:ℝ) →
      (N:ℝ)^(1/2:ℝ) ≤ (⌊(N:ℝ)/a⌋₊:ℝ) ∧
      (N:ℝ) ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ)^2 ∧
      (⌊(2*N:ℝ)/a⌋₊:ℝ) ≤ 2*(N:ℝ) := by
  have hg := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  filter_upwards [hg,eventually_ge_atTop (1:ℕ)] with N hquarter hN a ha haN
  have hn : (0:ℝ)<N := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0<1) hN
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
  have ha0 : 0<a := by linarith
  have hs : 1 ≤ (N:ℝ)^(1/2:ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hidentity : (N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/4:ℝ)*(N:ℝ)^(1/4:ℝ)=N := by
    rw [← Real.rpow_add hn,← Real.rpow_add hn]
    norm_num
  have hx : 2*(N:ℝ)^(1/2:ℝ) ≤ (N:ℝ)/a := by
    apply (le_div_iff₀ ha0).mpr
    calc
      _ ≤ 2*(N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/4:ℝ) := by gcongr
      _ ≤ (N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/4:ℝ)*(N:ℝ)^(1/4:ℝ) := by
        change 2 ≤ (N:ℝ)^(1/4:ℝ) at hquarter
        nlinarith only [hquarter,show 0 ≤ (N:ℝ)^(1/2:ℝ)*(N:ℝ)^(1/4:ℝ) by positivity]
      _ = _ := hidentity
  have hfloor := Nat.lt_floor_add_one ((N:ℝ)/a)
  have hm : (N:ℝ)^(1/2:ℝ) ≤ (⌊(N:ℝ)/a⌋₊:ℝ) := by nlinarith
  have hmn : ⌊(N:ℝ)/a⌋₊ ≤ ⌊(2*N:ℝ)/a⌋₊ := by
    apply Nat.floor_mono
    gcongr
    linarith
  have hns : (N:ℝ)^(1/2:ℝ) ≤ (⌊(2*N:ℝ)/a⌋₊:ℝ) :=
    hm.trans (by exact_mod_cast hmn)
  refine ⟨hm,?_,?_⟩
  · have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (N:ℝ)^(1/2:ℝ)) hns 2
    have he : ((N:ℝ)^(1/2:ℝ))^2=N := by rw [← Real.rpow_mul_natCast hn.le]; norm_num
    rwa [he] at hh
  · have hf := Nat.floor_le (by positivity : 0 ≤ (2*N:ℝ)/a)
    apply hf.trans
    apply (div_le_iff₀ ha0).mpr
    nlinarith
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem eventually_scaled_power_lt {c d A B : ℝ} (hcd : c < d)
    (hA : 0 < A) (hB : 0 < B) :
    ∀ᶠ X : ℝ in atTop, (A*X)^c < (X/B)^d := by
  have hh := (tendsto_rpow_neg_atTop (sub_pos.mpr hcd)).const_mul (A^c*B^d)
  simp only [mul_zero] at hh
  filter_upwards [hh.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1)),
    eventually_gt_atTop (0:ℝ)] with X hsmall hX
  have he : (A*X)^c/(X/B)^d=(A^c*B^d)*X^(-(d-c)) := by
    rw [Real.mul_rpow hA.le hX.le,Real.div_rpow hX.le hB.le,
      show -(d-c)=c-d by ring,Real.rpow_sub hX]
    field_simp
  rw [← he] at hsmall
  exact (div_lt_one (Real.rpow_pos_of_pos (div_pos hX hB) d)).mp hsmall
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
theorem angularMellinPolynomial_const_mul (K : Finset ℕ) (f : ℕ → ℂ) (c : ℂ) (t : ℝ) :
    angularMellinPolynomial K (fun n => c*f n) t = c*angularMellinPolynomial K f t := by
  simp only [angularMellinPolynomial,mul_div_assoc,mul_assoc,mul_sum]
theorem angularMellin_centered_energy (K : Finset ℕ) (f g : ℕ → ℂ) {c : ℂ}
    (hc : ‖c‖ ≤ 1) {T : ℝ} (hT : 0 ≤ T) {S : Set ℝ}
    (hS : S ⊆ Set.Ioc (-T) T) :
    (∫ t in S, ‖angularMellinPolynomial K (fun n => f n-c*g n) t‖^2) ≤
      2*(∫ t in S, ‖angularMellinPolynomial K f t‖^2)+
      2*(∫ t in S, ‖angularMellinPolynomial K g t‖^2) := by
  have hi (a : ℕ → ℂ) := mrt_continuous_square_integrable
    (angularMellinPolynomial_continuous K a) hT hS
  calc
    _ ≤ ∫ t in S, (2*‖angularMellinPolynomial K f t‖^2+
        2*‖angularMellinPolynomial K g t‖^2) := by
      apply setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _) _
        (((hi f).const_mul 2).add ((hi g).const_mul 2))
      intro t _
      rw [angularMellinPolynomial_sub,angularMellinPolynomial_const_mul]
      have hn := norm_sub_le (angularMellinPolynomial K f t) (c*angularMellinPolynomial K g t)
      have hm : ‖c*angularMellinPolynomial K g t‖ ≤ ‖angularMellinPolynomial K g t‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hc
      change ‖angularMellinPolynomial K f t-c*angularMellinPolynomial K g t‖^2 ≤
        2*‖angularMellinPolynomial K f t‖^2+2*‖angularMellinPolynomial K g t‖^2
      nlinarith [norm_nonneg (angularMellinPolynomial K f t),
        norm_nonneg (angularMellinPolynomial K g t),
        norm_nonneg (angularMellinPolynomial K f t-c*angularMellinPolynomial K g t),
        sq_nonneg (‖angularMellinPolynomial K f t‖-‖angularMellinPolynomial K g t‖)]
    _ = _ := by
      rw [integral_add ((hi f).const_mul 2) ((hi g).const_mul 2),
        integral_const_mul,integral_const_mul]
theorem angularMellin_frequency_split (K : Finset ℕ) (f : ℕ → ℂ)
    {T U : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U) :
    (∫ t in -T..T, ‖angularMellinPolynomial K f t‖^2) ≤
      (∫ t in -U..U, ‖angularMellinPolynomial K f t‖^2)+
      (∫ t in Set.Ioc (-T) T \ Set.Ioc (-U) U, ‖angularMellinPolynomial K f t‖^2) := by
  have hi := mrt_continuous_square_integrable
    (angularMellinPolynomial_continuous K f) hT (Set.Subset.refl (Set.Ioc (-T) T))
  have he := integral_inter_add_sdiff measurableSet_Ioc hi (t:=Set.Ioc (-U) U)
  have hb := mrt_restricted_square_le_interval (angularMellinPolynomial_continuous K f)
    hU (Set.inter_subset_right : Set.Ioc (-T) T ∩ Set.Ioc (-U) U ⊆ Set.Ioc (-U) U)
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  rw [←he]
  exact add_le_add hb le_rfl
end JointDickman
end OAI
end
section
namespace OAI
namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
theorem angularMellin_dyadic_mean_square (f : ℕ → ℂ) {C : ℝ}
    (_hC : 0 ≤ C) (hf : ∀ n, ‖f n‖ ≤ C) {N : ℕ} (hN : 0 < N)
    {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2) ≤
      16*Real.exp 1*C^2*(T/N+1) := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hs : (∑ n ∈ Ioc N (2*N), ‖f n/(n:ℂ)‖^2) ≤ C^2/(N:ℝ) := by
    calc
      _ ≤ ∑ n ∈ Ioc N (2*N), C^2*((n:ℝ)^2)⁻¹ := by
        apply sum_le_sum
        intro n hmem
        have hnr : (0:ℝ)<n := by exact_mod_cast hN.trans (mem_Ioc.mp hmem).1
        rw [norm_div,Complex.norm_natCast,div_pow]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf n) 2) (by positivity)
      _ = C^2*(∑ n ∈ Ioc N (2*N), ((n:ℝ)^2)⁻¹) := (mul_sum _ _ _).symm
      _ ≤ C^2*((N:ℝ)⁻¹-((2*N:ℕ):ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub (α:=ℝ) hN.ne' (by omega)) (sq_nonneg _)
      _ ≤ C^2/(N:ℝ) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (sq_nonneg _)
  have hb := mrt_dirichlet_mean_square_subset (Ioc N (2*N)) (N:=2*N) (by
    intro n hn'
    exact mem_Ioc.mpr ⟨hN.trans (mem_Ioc.mp hn').1,(mem_Ioc.mp hn').2⟩)
    (fun n => f n/(n:ℂ)) hT
  change (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2) ≤ _ at hb
  calc
    _ ≤ 8*Real.exp 1*(T+((2*N:ℕ):ℝ))*(C^2/N) :=
      hb.trans (mul_le_mul_of_nonneg_left hs (by positivity))
    _ = 8*Real.exp 1*C^2*(T/N+2) := by push_cast; field_simp
    _ ≤ _ := by
      have hd : 0 ≤ T/(N:ℝ) := by positivity
      nlinarith only [mul_nonneg (show 0 ≤ Real.exp 1*C^2 by positivity) hd]
theorem angularMellin_extend_affine (f : ℕ → ℂ) {C A B : ℝ}
    (hC : 0 ≤ C) (hf : ∀ n, ‖f n‖ ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {N : ℕ} (hN : 0 < N)
    (hb : ∀ T : ℝ, 1 ≤ T → T ≤ N →
      (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2) ≤ A+B*T/N) :
    ∀ T : ℝ, 1 ≤ T →
      (∫ t in -T..T, ‖angularMellinPolynomial (Ioc N (2*N)) f t‖^2) ≤
        A+(B+32*Real.exp 1*C^2)*T/N := by
  intro T hT
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  by_cases hTN : T ≤ N
  · apply (hb T hT hTN).trans
    have hpos : 0 ≤ 32*Real.exp 1*C^2*T/N := by positivity
    linear_combination hpos
  · have ht : (N:ℝ)<T := lt_of_not_ge hTN
    have hratio : 1 ≤ T/(N:ℝ) := (le_div_iff₀ hn).mpr (by simpa using ht.le)
    have he := angularMellin_dyadic_mean_square f hC hf hN (by linarith : 0<T)
    have hc := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 16*Real.exp 1*C^2 by positivity)
    have hbt : 0 ≤ B*T/N := by positivity
    linear_combination he + hc + hbt + hA
end JointDickman
end OAI
end

section
namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem canonical_affine_application_budget (C d k e : ℝ) :
    Tendsto (fun H => d/H+k*canonicalAffineBase C H+
      (k*canonicalAffineSlope C H+e)/H) atTop (𝓝 0) := by
  have hh := ((canonical_affine_budget C).const_mul k).add
    (tendsto_inv_atTop_zero.const_mul (d+e))
  simp only [mul_zero,add_zero] at hh
  convert hh using 1
  funext H
  ring
end JointDickman
end OAI
end
