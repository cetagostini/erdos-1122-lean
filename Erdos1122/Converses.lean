module

public import Erdos1122.TheoremE

/-! # Converses for Theorem A and exclusivity in Theorem F -/

@[expose] public section

namespace Erdos1122.Converses

open Finset Filter Topology Statements
open TheoremA (bigDescentCount)

set_option autoImplicit false
noncomputable section

private theorem increment_tendsto_zero_of_logarithmic {f : ℕ → ℝ} {c : ℝ}
    (hlog : ∀ n : ℕ, 0 < n → f n = c * Real.log n) :
    Tendsto (fun n : ℕ => f (n + 1) - f n) atTop (𝓝 0) := by
  have hrecip : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    (tendsto_id.const_div_atTop (1 : ℝ)).comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using hrecip.const_add 1
  have hl := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  have hstep : Tendsto (fun n : ℕ => c * Real.log (1 + 1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one, mul_zero] using hl.const_mul c
  apply hstep.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [hlog (n + 1) (by omega), hlog n hn, ← mul_sub,
    ← Real.log_div (by positivity) hnR, Nat.cast_add, Nat.cast_one, add_div, div_self hnR]

/-- Every fixed positive descent size occurs only in a bounded initial interval. -/
theorem bigDescentCount_bounded_of_logarithmic {f : ℕ → ℝ} {c : ℝ}
    (hlog : ∀ n : ℕ, 0 < n → f n = c * Real.log n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℕ, ∀ X : ℝ, bigDescentCount f δ X ≤ B := by
  have hev := (increment_tendsto_zero_of_logarithmic hlog).eventually
    (eventually_gt_nhds (neg_neg_of_pos hδ))
  obtain ⟨B, hB⟩ := eventually_atTop.1 hev
  refine ⟨B, fun X => ?_⟩
  calc
    _ ≤ (Ioc 0 B).card := by
      apply card_le_card
      intro n hn
      obtain ⟨hnX, hnd⟩ := mem_filter.1 hn
      refine mem_Ioc.2 ⟨(mem_Ioc.1 hnX).1, ?_⟩
      by_contra! hBn
      have := hB n hBn.le
      linarith
    _ = B := by simp

/-- The converse to `Final.theoremA`, in its real-cutoff lower-density formulation. -/
theorem sparse_bigDescents_of_logarithmic {f : ℕ → ℝ} {c : ℝ}
    (hlog : ∀ n : ℕ, 0 < n → f n = c * Real.log n) :
    ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
      ∃ᶠ X : ℝ in atTop, (bigDescentCount f δ X : ℝ) ≤ ε * X := by
  intro δ hδ ε hε
  obtain ⟨B, hB⟩ := bigDescentCount_bounded_of_logarithmic hlog hδ
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop ((B : ℝ) / ε)] with X hX
  exact (Nat.cast_le.2 (hB X)).trans (by simpa only [mul_comm] using (div_le_iff₀ hε).1 hX)

private theorem no_descent_of_logarithmic_nonneg {f : ℕ → ℝ} {c : ℝ}
    (hlog : ∀ n : ℕ, 0 < n → f n = c * Real.log n) (hc : 0 ≤ c) {n : ℕ} (hn : 0 < n) :
    ¬ f (n + 1) < f n := by
  rw [hlog (n + 1) (by omega), hlog n hn, not_lt]
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast Nat.le_succ n)) hc

theorem decreaseCount_eq_zero_of_logarithmic_nonneg {f : ℕ → ℝ} {c : ℝ}
    (hlog : ∀ n : ℕ, 0 < n → f n = c * Real.log n) (hc : 0 ≤ c) (X : ℝ) :
    decreaseCount f X = 0 := by
  unfold decreaseCount
  exact card_eq_zero.2 (filter_eq_empty_iff.2 fun _ hn =>
    no_descent_of_logarithmic_nonneg hlog hc (mem_Ioc.1 hn).1)

/-- The converse to `Pinned.goal_of_lowerDensity`, in the pinned normalization. -/
theorem lowerDensity_zero_of_logarithmic_nonneg {f : ℕ → ℝ} {c : ℝ}
    (hlog : ∀ n : ℕ, 0 < n → f n = c * Real.log n) (hc : 0 ≤ c) :
    ∀ ε : ℝ, 0 < ε →
      ∃ᶠ b : ℕ in atTop, Pinned.partialDensity {n | 1 ≤ n ∧ f (n + 1) < f n} b ≤ ε := by
  intro ε hε
  have hset : {n : ℕ | 1 ≤ n ∧ f (n + 1) < f n} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun ⟨hn, hd⟩ => no_descent_of_logarithmic_nonneg hlog hc (by omega) hd
  exact (Eventually.of_forall fun b : ℕ => by simp [hset, Pinned.partialDensity, hε.le]).frequently

/-- The first case of Theorem F: a nonnegative multiple of the logarithm. -/
def caseI (f : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n → f n = c * Real.log n

/-- The second case of Theorem F: truncation is summable, but case I fails. -/
def caseII (f : ℕ → ℝ) : Prop :=
  (∃ c : ℝ, TruncatedPrimeSummable f c) ∧ ¬ caseI f ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℝ in atTop, ε * X ≤ (decreaseCount f X : ℝ)

/-- The third case of Theorem F: nonsummability and a uniform lower bound for large descents. -/
def caseIII (ε₀ : ℝ) (f : ℕ → ℝ) : Prop :=
  (∀ c : ℝ, ¬ TruncatedPrimeSummable f c) ∧ ∀ δ : ℝ, 0 < δ →
    ∀ᶠ X : ℝ in atTop, ε₀ * X < (bigDescentCount f δ X : ℝ)

example (hM : Mangerel) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ f : ℕ → ℝ, IsAdditive f →
    caseI f ∨ caseII f ∨ caseIII ε₀ f :=
  TheoremE.theoremF hM

theorem caseI_excludes_caseII {f : ℕ → ℝ} (hI : caseI f) : ¬ caseII f :=
  fun hII => hII.2.1 hI

theorem caseI_excludes_caseIII {f : ℕ → ℝ} {ε₀ : ℝ} (hI : caseI f) : ¬ caseIII ε₀ f := by
  rintro hIII
  obtain ⟨c, -, hlog⟩ := hI
  exact hIII.1 c (TheoremE.truncatedPrimeSummable_of_logarithmic hlog)

theorem caseII_excludes_caseIII {f : ℕ → ℝ} {ε₀ : ℝ} (hII : caseII f) : ¬ caseIII ε₀ f := by
  rintro hIII
  obtain ⟨c, hc⟩ := hII.1
  exact hIII.1 c hc

end

end Erdos1122.Converses
