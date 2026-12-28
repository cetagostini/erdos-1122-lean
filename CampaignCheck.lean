module

public import Erdos1122

/-! Campaign check: the pinned goal and the axioms behind each conditional result. -/

@[expose] public section

open Erdos1122.Statements Erdos1122.Pinned

/-- The goal is Formal Conjectures' `erdos_1122` statement (restated helpers). -/
example : Goal = ∀ f : ℕ → ℝ,
    (∀ a > 0, ∀ b > 0, a.Coprime b → f (a * b) = f a + f b) →
    HasDensity {n | 1 ≤ n ∧ f (n + 1) < f n} 0 →
    ∃ c : ℝ, ∀ n > 0, f n = c * Real.log n := rfl

/-- The verbatim Formal Conjectures statement is the pinned goal. -/
example : Erdos1122.FC.erdos_1122_statement = Goal := Erdos1122.FC.statement_eq_goal

/-- info: 'Erdos1122.FC.statement_eq_goal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.FC.statement_eq_goal

/-- info: 'Erdos1122.FC.erdos_1122_of_mangerel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.FC.erdos_1122_of_mangerel

/-- info: 'Erdos1122.Pinned.goal_of_mangerel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.Pinned.goal_of_mangerel

/-- info: 'Erdos1122.Pinned.goal_of_lowerDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.Pinned.goal_of_lowerDensity

/-- info: 'Erdos1122.Final.theoremA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.Final.theoremA

/-- info: 'Erdos1122.Final.hildebrandCorollary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.Final.hildebrandCorollary

/-- info: 'Erdos1122.Pinned.goal_of_cited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.Pinned.goal_of_cited

/-- info: 'Erdos1122.TheoremE.theoremE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.TheoremE.theoremE

/-- info: 'Erdos1122.TheoremE.theoremF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.TheoremE.theoremF

/-- Theorem E: one absolute `ε₀` for every non-concentrated additive `f` and every `δ > 0`. -/
example : Mangerel → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ f : ℕ → ℝ, IsAdditive f →
    (∀ c : ℝ, ¬ TruncatedPrimeSummable f c) → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ X : ℝ in Filter.atTop, ε₀ * X < (Erdos1122.TheoremA.bigDescentCount f δ X : ℝ) :=
  Erdos1122.TheoremE.theoremE

/-- The single remaining hypothesis is Mangerel's Theorem 1.1, as stated in `Statements.lean`. -/
example : Mangerel → Goal := goal_of_mangerel

example : Mangerel → ∀ f : ℕ → ℝ, IsAdditive f →
    (∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
      ∃ᶠ X : ℝ in Filter.atTop, (Erdos1122.TheoremA.bigDescentCount f δ X : ℝ) ≤ ε * X) →
    ∃ c : ℝ, ∀ n : ℕ, 0 < n → f n = c * Real.log n := Erdos1122.Final.theoremA

example : Mangerel → HildebrandCorollary := Erdos1122.Final.hildebrandCorollary

/-! ## Wave 4: the weaker hypothesis and the manuscript map (`MainTheorems.lean`) -/

/-- The hypothesis (MS): bounded strongly additive functions are close to their prime mean
in mean square on short windows, uniformly in the function. -/
example : Erdos1122.ShortIntervalMeanSquare =
    ∀ L V η : ℝ, 0 ≤ L → 0 ≤ V → 0 < η → ∀ᶠ H : ℕ in Filter.atTop, ∀ᶠ X : ℝ in Filter.atTop,
      ∀ f : ℕ → ℝ, Erdos1122.IsStronglyAdditive f → (∀ p : ℕ, p.Prime → |f p| ≤ L) →
        Erdos1122.primeMoment f X 2 ≤ V → Erdos1122.shortIntervalMoment H f X 2 ≤ η := rfl

/-- Mangerel's Theorem 1.1 implies (MS), and (MS) implies the Formal Conjectures statement. -/
example : Mangerel → Erdos1122.ShortIntervalMeanSquare := Erdos1122.shortIntervalMeanSquare_of_mangerel
example : Erdos1122.ShortIntervalMeanSquare → Erdos1122.FC.erdos_1122_statement :=
  Erdos1122.FC.erdos_1122_of_meanSquare

/-- info: 'Erdos1122.shortIntervalMeanSquare_of_mangerel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.shortIntervalMeanSquare_of_mangerel

/-- info: 'Erdos1122.FC.erdos_1122_of_meanSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.FC.erdos_1122_of_meanSquare

/-- info: 'Erdos1122.Main.meanSquare_of_mangerel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.Main.meanSquare_of_mangerel

/-- info: 'Erdos1122.Main.erdos_1122' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.Main.erdos_1122

/-- info: 'Erdos1122.Main.theoremA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.Main.theoremA

/-- info: 'Erdos1122.Main.theoremA_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.Main.theoremA_nonneg

/-- info: 'Erdos1122.Main.theoremE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.Main.theoremE

/-- info: 'Erdos1122.Main.theoremF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.Main.theoremF

/-- info: 'Erdos1122.Main.theoremF_caseII_arbitrarily_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.Main.theoremF_caseII_arbitrarily_small

/-- info: 'Erdos1122.Main.theoremA_every_delta_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.Main.theoremA_every_delta_needed

/-- info: 'Erdos1122.Main.corollaryB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.Main.corollaryB

/-- info: 'Erdos1122.Main.corollaryB_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.Main.corollaryB_nonneg

/-- info: 'Erdos1122.Main.corollaryB_lowerDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.Main.corollaryB_lowerDensity

/-- info: 'Erdos1122.Main.corollaryB_logDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.Main.corollaryB_logDensity

/-- info: 'Erdos1122.Main.corollaryC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.Main.corollaryC

/-- info: 'Erdos1122.Main.theoremR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.Main.theoremR

/-- info: 'Erdos1122.Main.theorem34' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.Main.theorem34

/-- info: 'Erdos1122.Main.sigma_eventually_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.Main.sigma_eventually_le

/-- info: 'Erdos1122.Main.turanKubilius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1122.Main.turanKubilius
