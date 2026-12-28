module

public import Erdos1122.Goal
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Lower logarithmic density zero implies lower density zero -/

@[expose] public section

namespace Erdos1122.LogDensity

open Finset Filter Topology

set_option autoImplicit false
noncomputable section

attribute [local instance] Classical.propDecidable

/-- The positive integers in `A` have lower logarithmic density zero. -/
def LowerLogDensityZero (A : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℝ in atTop,
    (∑ n ∈ (Ioc 0 ⌊X⌋₊).filter (· ∈ A), (1 : ℝ) / n) ≤ ε * Real.log X

private def pointMass (A : Set ℕ) (n : ℕ) : ℝ := if n ∈ A then 1 else 0

private def prefixCount (A : Set ℕ) (b : ℕ) : ℝ := ∑ n ∈ range b, pointMass A n

private def weight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- Shifting the reciprocal avoids the singularity at zero in the pinned prefix count. -/
private def shiftedWeight (A : Set ℕ) (b : ℕ) : ℝ := ∑ n ∈ range b, weight n * pointMass A n

private theorem partialDensity_eq (A : Set ℕ) (b : ℕ) :
    Pinned.partialDensity A b = prefixCount A b / b := by
  have hset : (A ∩ Set.univ) ∩ Set.Iio b = ↑((range b).filter (· ∈ A)) := by
    ext n
    simp [and_comm]
  unfold Pinned.partialDensity prefixCount pointMass
  rw [hset, Set.ncard_coe_finset, Set.univ_inter, ← coe_range, Set.ncard_coe_finset,
    card_range, ← sum_filter]
  simp

private theorem prefixCount_nonneg (A : Set ℕ) (b : ℕ) : 0 ≤ prefixCount A b := by
  apply sum_nonneg
  intro n _
  unfold pointMass
  split_ifs <;> norm_num

private theorem shiftedWeight_le (A : Set ℕ) (N : ℕ) :
    shiftedWeight A (N + 1) ≤ 1 + ∑ n ∈ (Ioc 0 N).filter (· ∈ A), (1 : ℝ) / n := by
  have hset : range (N + 1) = insert 0 (Ioc 0 N) := by
    ext n
    simp only [mem_range, mem_insert, mem_Ioc]
    omega
  rw [shiftedWeight, hset, sum_insert (by simp), sum_filter]
  refine add_le_add ?_ (sum_le_sum fun n hn => ?_)
  · unfold weight pointMass
    split_ifs <;> norm_num
  · by_cases h : n ∈ A
    · simp only [pointMass, ite_eq_left h, mul_one, weight]
      exact one_div_le_one_div_of_le (by exact_mod_cast (mem_Ioc.1 hn).1) (by linarith)
    · simp [pointMass, h]

private theorem shiftedWeight_succ (A : Set ℕ) (N : ℕ) :
    shiftedWeight A (N + 1) = weight N * prefixCount A (N + 1) +
      ∑ i ∈ range N, (weight i - weight (i + 1)) * prefixCount A (i + 1) := by
  change (∑ i ∈ range (N + 1), weight i • pointMass A i) = _
  rw [sum_range_by_parts]
  simp only [Nat.add_sub_cancel, smul_eq_mul, prefixCount]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  simp only [← neg_mul, neg_sub]

private theorem weight_sub_nonneg (i : ℕ) : 0 ≤ weight i - weight (i + 1) := by
  unfold weight
  exact sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))

private theorem log_step_le {x : ℝ} (hx : 0 < x) :
    Real.log (x + 1) - Real.log x ≤ 1 / x := by
  rw [← Real.log_div (by positivity) hx.ne', add_div, div_self hx.ne']
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / x)
  linarith

private theorem shiftedWeight_lower_bound (A : Set ℕ) {ε : ℝ} (hε : 0 ≤ ε) {B N : ℕ}
    (hBN : B ≤ N) (hprefix : ∀ i ≥ B, ε * ((i + 1 : ℕ) : ℝ) ≤ prefixCount A (i + 1)) :
    ε * (Real.log ((N : ℝ) + 2) - Real.log ((B : ℝ) + 2)) ≤ shiftedWeight A (N + 1) := by
  rw [shiftedWeight_succ]
  calc
    _ = ∑ i ∈ Ico B N, ε * (Real.log (((i + 1 : ℕ) : ℝ) + 2) - Real.log ((i : ℝ) + 2)) := by
      rw [← mul_sum, sum_Ico_sub (fun k : ℕ => Real.log ((k : ℝ) + 2)) hBN]
    _ ≤ ∑ i ∈ Ico B N, (weight i - weight (i + 1)) * prefixCount A (i + 1) := by
      apply sum_le_sum
      intro i hi
      have hlog : Real.log (((i + 1 : ℕ) : ℝ) + 2) - Real.log ((i : ℝ) + 2) ≤ weight (i + 1) := by
        simp only [weight, Nat.cast_add, Nat.cast_one]
        rw [show (i : ℝ) + 1 + 2 = ((i : ℝ) + 2) + 1 by ring,
          show (i : ℝ) + 1 + 1 = (i : ℝ) + 2 by ring]
        exact log_step_le (by positivity)
      have heq : (weight i - weight (i + 1)) * ((i + 1 : ℕ) : ℝ) = weight (i + 1) := by
        unfold weight
        push_cast
        field_simp
        ring
      calc
        _ ≤ ε * weight (i + 1) := mul_le_mul_of_nonneg_left hlog hε
        _ = (weight i - weight (i + 1)) * (ε * ((i + 1 : ℕ) : ℝ)) := by
          rw [mul_left_comm (weight i - weight (i + 1)) ε, heq]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hprefix i (mem_Ico.1 hi).1) (weight_sub_nonneg i)
    _ ≤ ∑ i ∈ range N, (weight i - weight (i + 1)) * prefixCount A (i + 1) :=
      sum_le_sum_of_subset_of_nonneg (fun _ hi => mem_range.2 (mem_Ico.1 hi).2)
        (fun i _ _ => mul_nonneg (weight_sub_nonneg i) (prefixCount_nonneg A (i + 1)))
    _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by unfold weight; positivity) (prefixCount_nonneg A (N + 1)))

/-- Lower logarithmic density zero implies the lower-density hypothesis in the pinned
Formal Conjectures normalization, whether or not `0 ∈ A`. -/
theorem lowerDensity_zero_of_lowerLogDensityZero {A : Set ℕ} (hA : LowerLogDensityZero A) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ b : ℕ in atTop, Pinned.partialDensity A b ≤ ε := by
  intro ε hε
  by_contra hfreq
  obtain ⟨B, hB⟩ := eventually_atTop.1 (not_frequently.1 hfreq)
  have hprefix (i : ℕ) (hi : B ≤ i) : ε * ((i + 1 : ℕ) : ℝ) ≤ prefixCount A (i + 1) := by
    have h := lt_of_not_ge (hB (i + 1) (by omega))
    rw [partialDensity_eq] at h
    exact ((lt_div_iff₀ (by positivity)).1 h).le
  have hε₂ : 0 < ε / 2 := by positivity
  have hev := Real.tendsto_log_atTop.eventually
    (eventually_gt_atTop ((ε * Real.log ((B : ℝ) + 2) + 1) / (ε / 2)))
  obtain ⟨X, hX, hXB, hlarge⟩ :=
    ((hA (ε / 2) hε₂).and_eventually ((eventually_ge_atTop ((B : ℝ) + 1)).and hev)).exists
  have hX₀ : 0 < X := (by positivity : 0 < (B : ℝ) + 1).trans_le hXB
  have hBN : B ≤ ⌊X⌋₊ := (Nat.le_floor_iff hX₀.le).2 (by linarith)
  have hlog : Real.log X ≤ Real.log ((⌊X⌋₊ : ℝ) + 2) :=
    Real.log_le_log hX₀ (by linarith only [Nat.lt_floor_add_one X])
  have hlower := (mul_le_mul_of_nonneg_left (sub_le_sub_right hlog (Real.log ((B : ℝ) + 2))) hε.le).trans
    (shiftedWeight_lower_bound A hε.le hBN hprefix)
  have hupper := shiftedWeight_le A ⌊X⌋₊
  have hlarge' := (div_lt_iff₀ hε₂).1 hlarge
  linarith only [hlower, hupper, hX, hlarge']

/-- Logarithmic density zero implies lower logarithmic density zero. -/
theorem lowerLogDensityZero_of_tendsto {A : Set ℕ}
    (h : Tendsto (fun X : ℝ =>
      (∑ n ∈ (Ioc 0 ⌊X⌋₊).filter (· ∈ A), (1 : ℝ) / n) / Real.log X) atTop (𝓝 0)) :
    LowerLogDensityZero A := by
  intro ε hε
  apply Eventually.frequently
  filter_upwards [h.eventually (eventually_lt_nhds hε), eventually_gt_atTop (1 : ℝ)] with X hX hX₁
  exact ((div_lt_iff₀ (Real.log_pos hX₁)).1 hX).le

end

end Erdos1122.LogDensity
