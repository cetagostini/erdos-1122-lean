/-
Portions of this file are copied from google-deepmind/formal-conjectures: the definitions
`Set.partialDensity` and `Set.HasDensity` from FormalConjecturesForMathlib/Data/Set/Density.lean
(commit 4266d98; Copyright 2025 The Formal Conjectures Authors) and the proposition of
`Erdos1122.erdos_1122` from FormalConjectures/ErdosProblems/1122.lean (commit e67fd72;
Copyright 2026 The Formal Conjectures Authors).

Those portions are licensed under the Apache License, Version 2.0 (the "License"); you may not use
them except in compliance with the License. You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

and in ../LICENSES/Apache-2.0.txt. Unless required by applicable law or agreed to in writing,
software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language
governing permissions and limitations under the License.
-/
module

public import Erdos1122.Final

/-!
# The Formal Conjectures statement, copied verbatim

`Set.partialDensity` and `Set.HasDensity` below are copied verbatim from
`FormalConjecturesForMathlib/Data/Set/Density.lean`, and `erdos_1122_statement` is the
statement of `Erdos1122.erdos_1122` in `FormalConjectures/ErdosProblems/1122.lean`
(google-deepmind/formal-conjectures, read from `main` on 2026-12-27: `1122.lean` as of commit e67fd72,
`Density.lean` as of commit 4266d98; Apache-2.0). The pinned
mathlib has no `Set.partialDensity` or `Set.HasDensity`, so the copies live in the same
namespace as the originals and the statement elaborates exactly as upstream, including
the dot notation `{n | …}.HasDensity 0` and the default argument `A = Set.univ`.

`statement_eq_goal` shows that the campaign's `Pinned.Goal` is this statement by `rfl`.
-/

@[expose] public section

open Filter Topology

namespace Set

/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.

This definition was inspired from https://github.com/b-mehta/unit-fractions
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/--
A set `S` in an order `β` where all intervals bounded above are finite is said to have
density `α : ℝ` (relative to a set `A`) if the proportion of `x ∈ S` such that `x < n`
in `A` tends to `α` as `n → ∞`.

When `β = ℕ` this by default defines the natural density of a set
(i.e., relative to all of `ℕ`).
-/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace Erdos1122.FC

/-- The statement of Formal Conjectures' `Erdos1122.erdos_1122`, verbatim. -/
def erdos_1122_statement : Prop :=
  ∀ f : ℕ → ℝ,
    (∀ a > 0, ∀ b > 0, a.Coprime b → f (a * b) = f a + f b) →
    {n | 1 ≤ n ∧ f (n + 1) < f n}.HasDensity 0 →
    ∃ c : ℝ, ∀ n > 0, f n = c * Real.log n

/-- The campaign's pinned goal is the upstream statement. -/
theorem statement_eq_goal : erdos_1122_statement = Pinned.Goal := rfl

/-- Formal Conjectures' `erdos_1122`, from the short-interval mean-square estimate. -/
theorem erdos_1122_of_meanSquare (hS : ShortIntervalMeanSquare) : erdos_1122_statement :=
  Pinned.goal_of_meanSquare hS

/-- Formal Conjectures' `erdos_1122`, from Mangerel's Theorem 1.1 alone. -/
theorem erdos_1122_of_mangerel (hM : Statements.Mangerel) : erdos_1122_statement :=
  erdos_1122_of_meanSquare (shortIntervalMeanSquare_of_mangerel hM)

end Erdos1122.FC
