/-
`Set.partialDensity`, `Set.HasDensity` and the proposition of `Erdos1122.FC.erdos_1122_statement` are copied
from google-deepmind/formal-conjectures: FormalConjecturesForMathlib/Data/Set/Density.lean (commit 4266d98;
Copyright 2025 The Formal Conjectures Authors) and FormalConjectures/ErdosProblems/1122.lean (commit e67fd72;
Copyright 2026 The Formal Conjectures Authors). Those portions are licensed under the Apache License, Version
2.0; you may not use them except in compliance with the License. You may obtain a copy of the License at
https://www.apache.org/licenses/LICENSE-2.0 and in LICENSES/Apache-2.0.txt. Unless required by applicable law
or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT
WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-/
module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Set.Card

/-!
# Erdős Problem #1122 and stronger forms: the statements

`f : ℕ → ℝ` is *additive* if `f (a * b) = f a + f b` for coprime `a, b > 0`; a *descent* is an `n ≥ 1`
with `f (n + 1) < f n`. Erdős conjectured (1946; Erdős Problem #1122) that if the descents have density
zero, then `f n = c * log n`. The ten theorems in `Erdos1122.Main` state:
* #1122 in the Formal Conjectures form (`erdos_1122`), from Theorem 1.1 of A. P. Mangerel, Ramanujan J.
  59 (2022), transcribed for real-valued functions as `Statements.Mangerel`: assumed, not formalized;
* that this theorem implies the uniform short-window estimate `ShortIntervalMeanSquare` (MS)
  (`meanSquare_of_mangerel`), and, from (MS): #1122 again (`corollaryB`), Theorem A (`theoremA`,
  `theoremA_nonneg`), Theorem E (`theoremE`) and Theorem F (`theoremF`);
* with neither hypothesis: Theorem R (`theoremR`), rigidity when `∑_p min((f p - c log p)², 1) / p`
  converges and, for every `η > 0`, the descents of size more than `η` have lower density `0`; and
  two sharpness results (`theoremF_caseII_arbitrarily_small`, `theoremA_every_delta_needed`).
The definitions are restated exactly as in the proof development, with the same names and namespaces.
-/

@[expose] public section

namespace Erdos1122
open Finset
noncomputable section

/-- The average of `f (n), f (n - 1), …, f (n - H + 1)`, the window of length `H` ending at `n`.
Subtraction is natural subtraction, so for `n + 1 < H` the window repeats `f 0`; in every statement
below the windows lie in the positive integers. -/
def backwardWindowAverage (H : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ range H, f (n - j)) / (H : ℝ)

end
end Erdos1122

namespace Erdos1122.Statements
open Finset Filter Topology Real
noncomputable section
attribute [local instance] Classical.propDecidable

/-- `f` is additive: `f (a * b) = f a + f b` for coprime positive integers `a` and `b`. -/
def IsAdditive (f : ℕ → ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → f (a * b) = f a + f b

/-- `D(X)`: the number of descents `1 ≤ n ≤ X`, `f (n + 1) < f n`. -/
def decreaseCount (f : ℕ → ℝ) (X : ℝ) : ℕ :=
  #{n ∈ Ioc 0 ⌊X⌋₊ | f (n + 1) < f n}

/-- The mean of `f` over `X/2 < n ≤ X`, normalized by `2 / X`. -/
def dyadicMean (f : ℕ → ℝ) (X : ℝ) : ℝ :=
  (2 / X) * ∑ n ∈ Ioc ⌊X / 2⌋₊ ⌊X⌋₊, f n

/-- The pairs `(p, k)` with `p` prime, `k ≥ 1` and `p ^ k ≤ X`. -/
def primePowerIndices (X : ℝ) : Finset (ℕ × ℕ) :=
  ((Nat.primesLE ⌊X⌋₊).product (Icc 1 ⌊X⌋₊)).filter
    (fun q => ((q.1 ^ q.2 : ℕ) : ℝ) ≤ X)

/-- `∑_{p^k ≤ X} |f (p^k)|^j / p^k`; for `j = 2` this is Mangerel's `B_f(X)²`. -/
def primePowerMoment (f : ℕ → ℝ) (X : ℝ) (j : ℕ) : ℝ :=
  ∑ q ∈ primePowerIndices X, |f (q.1 ^ q.2)| ^ j / ((q.1 ^ q.2 : ℕ) : ℝ)

/-- **Mangerel's Theorem 1.1** (Ramanujan J. 59 (2022) 1023–1090), for real-valued functions: one
absolute constant `C` such that for every additive `f`, every real `X ≥ 2` and every integer
`10 ≤ H ≤ X / 100`,
`(2/X) ∑_{X/2 < n ≤ X} |(1/H) ∑_{n-H < m ≤ n} f m - (2/X) ∑_{X/2 < m ≤ X} f m|`
`≤ C (√(log log H / log H) + (log X)^(-1/800)) B_f(X)`.
It is a hypothesis of the results that assume it, not a proved statement. -/
def Mangerel : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℝ, IsAdditive f →
    ∀ X : ℝ, 2 ≤ X → ∀ H : ℕ, 10 ≤ H → (H : ℝ) ≤ X / 100 →
      dyadicMean (fun n => |backwardWindowAverage H f n - dyadicMean f X|) X ≤
        C * (sqrt (log (log H) / log H) + (log X) ^ (-(1 : ℝ) / 800)) *
          sqrt (primePowerMoment f X 2)

/-- `Σ_f(c) < ∞`: the series `∑_p min((f p - c log p)², 1) / p` over the primes converges. -/
def TruncatedPrimeSummable (f : ℕ → ℝ) (c : ℝ) : Prop :=
  Summable (fun p : {p : ℕ // p.Prime} =>
    min ((f p.val - c * log p.val) ^ 2) 1 / (p.val : ℝ))

end
end Erdos1122.Statements

namespace Erdos1122
open Finset Real Filter Topology
open Statements
noncomputable section

/-- `f` is strongly additive: `f n = ∑_{p ∣ n} f p` for `n ≥ 1` (`f 0` is unconstrained). -/
def IsStronglyAdditive (f : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → f n = ∑ p ∈ n.primeFactors, f p

/-- `∑_{p ≤ X} f p / p`. For strongly additive `f` with bounded values at the primes it is the mean
of `f` over `n ≤ X` up to a bounded error. -/
def primeCenter (f : ℕ → ℝ) (X : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊X⌋₊, f p / (p : ℝ)

/-- `∑_{p ≤ X} |f p|^j / p`. -/
def primeMoment (f : ℕ → ℝ) (X : ℝ) (j : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊X⌋₊, |f p| ^ j / (p : ℝ)

/-- `(1/X) ∑_{H ≤ n ≤ X} (A_H f(n) - ∑_{p ≤ X} f p / p)^k`, with `A_H f(n)` the backward window
average of length `H`. -/
def shortIntervalMoment (H : ℕ) (f : ℕ → ℝ) (X : ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ Icc H ⌊X⌋₊, (1 / X) *
    (backwardWindowAverage H f n - primeCenter f X) ^ k

end
end Erdos1122

namespace Erdos1122
open Filter Topology
set_option autoImplicit false
noncomputable section

/-- **(MS)**: for all `L, V ≥ 0` and `η > 0`, for every large window length `H` and then every large
`X`, every strongly additive `f` with `|f p| ≤ L` at every prime and `∑_{p ≤ X} f(p)² / p ≤ V` has
`(1/X) ∑_{H ≤ n ≤ X} (A_H f(n) - ∑_{p ≤ X} f p / p)² ≤ η`. The threshold for `H` depends only on
`L`, `V` and `η`; the threshold for `X` also depends on `H`; neither depends on `f`. -/
def ShortIntervalMeanSquare : Prop :=
  ∀ L V η : ℝ, 0 ≤ L → 0 ≤ V → 0 < η → ∀ᶠ H : ℕ in Filter.atTop, ∀ᶠ X : ℝ in Filter.atTop,
    ∀ f : ℕ → ℝ, IsStronglyAdditive f → (∀ p : ℕ, p.Prime → |f p| ≤ L) →
      primeMoment f X 2 ≤ V → shortIntervalMoment H f X 2 ≤ η

end
end Erdos1122

namespace Erdos1122.TheoremA
open Finset Real Filter Topology
set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.propDecidable

/-- `D_δ(X)`: the number of `1 ≤ n ≤ X` with `f (n + 1) < f n - δ`, the descents of size more
than `δ`. -/
def bigDescentCount (f : ℕ → ℝ) (δ X : ℝ) : ℕ := #{n ∈ Finset.Ioc 0 ⌊X⌋₊ | f (n + 1) < f n - δ}

end
end Erdos1122.TheoremA

namespace Erdos1122.Converses
open Finset Filter Topology Statements
open TheoremA (bigDescentCount)
set_option autoImplicit false
noncomputable section

/-- Case I of Theorem F: `f = c log` with `c ≥ 0`. -/
def caseI (f : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n → f n = c * Real.log n

/-- Case II of Theorem F: `Σ_f(c) < ∞` for some `c`, case I fails, and for some `ε > 0` there are
at least `ε X` descents up to `X` for all large `X`. -/
def caseII (f : ℕ → ℝ) : Prop :=
  (∃ c : ℝ, TruncatedPrimeSummable f c) ∧ ¬ caseI f ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℝ in atTop, ε * X ≤ (decreaseCount f X : ℝ)

/-- Case III of Theorem F: `Σ_f(c) = ∞` for every `c`, and for every `δ > 0` more than `ε₀ X`
descents of size more than `δ` up to `X`, for all large `X`. -/
def caseIII (ε₀ : ℝ) (f : ℕ → ℝ) : Prop :=
  (∀ c : ℝ, ¬ TruncatedPrimeSummable f c) ∧ ∀ δ : ℝ, 0 < δ →
    ∀ᶠ X : ℝ in atTop, ε₀ * X < (bigDescentCount f δ X : ℝ)

end
end Erdos1122.Converses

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

/-- Formal Conjectures' `Erdos1122.erdos_1122` (Erdős Problem #1122), verbatim: an additive
`f : ℕ → ℝ` whose descent set `{n ≥ 1 | f (n + 1) < f n}` has natural density `0` is `c log n`
on the positive integers. -/
def erdos_1122_statement : Prop :=
  ∀ f : ℕ → ℝ,
    (∀ a > 0, ∀ b > 0, a.Coprime b → f (a * b) = f a + f b) →
    {n | 1 ≤ n ∧ f (n + 1) < f n}.HasDensity 0 →
    ∃ c : ℝ, ∀ n > 0, f n = c * Real.log n

end Erdos1122.FC

namespace Erdos1122.Main
open Filter Topology Statements
open TheoremA (bigDescentCount)
set_option autoImplicit false

/-- Mangerel's Theorem 1.1 implies (MS). -/
theorem meanSquare_of_mangerel (hM : Mangerel) : ShortIntervalMeanSquare := by
  sorry

/-- **Erdős Problem #1122**, in the Formal Conjectures formulation, from Mangerel's Theorem 1.1. -/
theorem erdos_1122 (hM : Mangerel) : FC.erdos_1122_statement := by
  sorry

/-- **Erdős Problem #1122** in the Formal Conjectures formulation (natural density zero; the
conclusion has no sign condition on `c`), from (MS). The manuscript's Corollary B, with `c ≥ 0` and
lower density, is the last clause of Theorem A, `theoremA_nonneg`. -/
theorem corollaryB (hS : ShortIntervalMeanSquare) : FC.erdos_1122_statement := by
  sorry

/-- **Theorem A**, from (MS): an additive `f` is `c log` (on `n ≥ 1`) if and only if, for every
`δ > 0` and `ε > 0`, there are arbitrarily large `X` with `D_δ(X) ≤ ε X`; that is, for every
`δ > 0` the descents of size more than `δ` have lower density `0`. -/
theorem theoremA (hS : ShortIntervalMeanSquare) (f : ℕ → ℝ) (hf : IsAdditive f) :
    (∃ c : ℝ, ∀ n : ℕ, 0 < n → f n = c * Real.log n) ↔
      ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℝ in atTop, (bigDescentCount f δ X : ℝ) ≤ ε * X := by
  sorry

/-- **Theorem A**, last clause, from (MS): an additive `f` is `c log` with `c ≥ 0` if and only if
the descents have lower density `0`. -/
theorem theoremA_nonneg (hS : ShortIntervalMeanSquare) (f : ℕ → ℝ) (hf : IsAdditive f) :
    (∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n → f n = c * Real.log n) ↔
      ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℝ in atTop, (decreaseCount f X : ℝ) ≤ ε * X := by
  sorry

/-- **Theorem E**, from (MS): there is one `ε₀ > 0` such that every additive `f` with `Σ_f(c) = ∞`
for every `c` has, for every `δ > 0`, more than `ε₀ X` descents of size more than `δ` up to `X`,
for all large `X`. `ε₀` does not depend on `f` or `δ`. -/
theorem theoremE (hS : ShortIntervalMeanSquare) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ f : ℕ → ℝ, IsAdditive f → (∀ c : ℝ, ¬ TruncatedPrimeSummable f c) →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℝ in atTop, ε₀ * X < (bigDescentCount f δ X : ℝ) := by
  sorry

/-- **Theorem F**, from (MS): there is one `ε₀ > 0` such that every additive `f` lies in exactly one
of the cases `Converses.caseI`, `Converses.caseII`, `Converses.caseIII ε₀`. -/
theorem theoremF (hS : ShortIntervalMeanSquare) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ f : ℕ → ℝ, IsAdditive f →
      (Converses.caseI f ∨ Converses.caseII f ∨ Converses.caseIII ε₀ f) ∧
        ¬ (Converses.caseI f ∧ Converses.caseII f) ∧
        ¬ (Converses.caseI f ∧ Converses.caseIII ε₀ f) ∧
        ¬ (Converses.caseII f ∧ Converses.caseIII ε₀ f) := by
  sorry

/-- **Theorem F (ii) is sharp**, no hypothesis: for every `ε > 0` some additive `f` in case II has
descent density `d` with `0 < d ≤ ε` (the descent proportion `D(X)/X` tends to `d`). -/
theorem theoremF_caseII_arbitrarily_small (ε : ℝ) (hε : 0 < ε) :
    ∃ f : ℕ → ℝ, IsAdditive f ∧ Converses.caseII f ∧ ∃ d : ℝ, 0 < d ∧ d ≤ ε ∧
      Tendsto (fun X : ℝ => (decreaseCount f X : ℝ) / X) atTop (𝓝 d) := by
  sorry

/-- **"For every δ" is needed in Theorem A**, no hypothesis: some additive `f` is not `c log`, has
no descent of size more than `1/2` (`D_δ(X) = 0` for every `δ ≥ 1/2`), and has descent density
`1/2`. -/
theorem theoremA_every_delta_needed :
    ∃ f : ℕ → ℝ, IsAdditive f ∧ (¬ ∃ c : ℝ, ∀ n : ℕ, 0 < n → f n = c * Real.log n) ∧
      (∀ δ : ℝ, 1 / 2 ≤ δ → ∀ X : ℝ, bigDescentCount f δ X = 0) ∧
      Tendsto (fun X : ℝ => (decreaseCount f X : ℝ) / X) atTop (𝓝 (1 / 2)) := by
  sorry

/-- **Theorem R**, no hypothesis: if `Σ_f(c) < ∞` and, for every `η > 0`, the descents of size
more than `η` have lower density `0`, then `f = c log` with this `c`. -/
theorem theoremR (f : ℕ → ℝ) (hf : IsAdditive f) (c : ℝ) (hs : TruncatedPrimeSummable f c)
    (hdesc : ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε →
      ∃ᶠ X : ℝ in atTop, (bigDescentCount f η X : ℝ) ≤ ε * X) :
    ∀ n : ℕ, 0 < n → f n = c * Real.log n := by
  sorry

end Erdos1122.Main
