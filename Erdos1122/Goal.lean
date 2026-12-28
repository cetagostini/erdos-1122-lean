/-
The definitions `partialDensity` and `HasDensity` and the proposition `Goal` in this file are adapted from
google-deepmind/formal-conjectures: FormalConjecturesForMathlib/Data/Set/Density.lean (commit 4266d98;
Copyright 2025 The Formal Conjectures Authors) and FormalConjectures/ErdosProblems/1122.lean (commit e67fd72;
Copyright 2026 The Formal Conjectures Authors). Changes: specialized to `β = ℕ` and `A = Set.univ`, and moved
into the namespace `Erdos1122.Pinned`.

Those portions are licensed under the Apache License, Version 2.0 (the "License"); you may not use them
except in compliance with the License. You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

and in ../LICENSES/Apache-2.0.txt. Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY
KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Erdos1122.Main

/-!
# The pinned goal of the campaign

`Goal` is the statement `Erdos1122.erdos_1122` of Google DeepMind's Formal Conjectures
(`FormalConjectures/ErdosProblems/1122.lean`), with the helper `Set.HasDensity` of
`FormalConjecturesForMathlib/Data/Set/Density.lean` restated here for `β = ℕ` and the
default `A = Set.univ`, verbatim up to namespaces:

* `Set.partialDensity S A b = ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard`,
* `Set.HasDensity S α A = Tendsto (fun b => S.partialDensity A b) atTop (𝓝 α)`.

`goal_of_problem` derives `Goal` from the archive's `ErdosProblem1122`, whose hypothesis is
`decreaseCount f X / X → 0` along real `X` and whose conclusion adds `0 ≤ c`.
-/

@[expose] public section

namespace Erdos1122.Pinned

open Filter Topology Set
open Erdos1122.Statements

noncomputable section

/-- `Set.partialDensity S Set.univ b` from Formal Conjectures, for `β = ℕ`.

Formal Conjectures' definition was inspired from https://github.com/b-mehta/unit-fractions
-/
def partialDensity (S : Set ℕ) (b : ℕ) : ℝ :=
  (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) / ((Set.univ ∩ Set.Iio b).ncard : ℝ)

/-- `Set.HasDensity S α` from Formal Conjectures, for `β = ℕ` and `A = Set.univ`. -/
def HasDensity (S : Set ℕ) (α : ℝ) : Prop :=
  Tendsto (fun b : ℕ => partialDensity S b) atTop (𝓝 α)

/-- Formal Conjectures' `Erdos1122.erdos_1122`, the open problem as stated there. -/
def Goal : Prop :=
  ∀ f : ℕ → ℝ,
    (∀ a > 0, ∀ b > 0, a.Coprime b → f (a * b) = f a + f b) →
    HasDensity {n | 1 ≤ n ∧ f (n + 1) < f n} 0 →
    ∃ c : ℝ, ∀ n > 0, f n = c * Real.log n

theorem descent_set_inter_Iio (f : ℕ → ℝ) (m : ℕ) :
    (({n | 1 ≤ n ∧ f (n + 1) < f n} ∩ Set.univ) ∩ Set.Iio (m + 1) : Set ℕ) =
      ↑(Finset.filter (fun n => f (n + 1) < f n) (Finset.Ioc 0 m)) := by
  ext n
  simp only [Set.inter_univ, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio,
    Finset.coe_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨by omega, by omega⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨by omega, h3⟩, by omega⟩

theorem decreaseCount_eq_ncard (f : ℕ → ℝ) (X : ℝ) :
    decreaseCount f X =
      ((({n | 1 ≤ n ∧ f (n + 1) < f n} ∩ Set.univ) ∩ Set.Iio (⌊X⌋₊ + 1) : Set ℕ)).ncard := by
  rw [descent_set_inter_Iio, Set.ncard_coe_finset]
  rfl

theorem partialDensity_succ_floor (S : Set ℕ) (X : ℝ) :
    partialDensity S (⌊X⌋₊ + 1) =
      (((S ∩ Set.univ) ∩ Set.Iio (⌊X⌋₊ + 1)).ncard : ℝ) / ((⌊X⌋₊ : ℝ) + 1) := by
  unfold partialDensity
  rw [Set.univ_inter, Set.ncard_eq_toFinset_card' (Set.Iio (⌊X⌋₊ + 1))]
  simp

/-- The Formal Conjectures density hypothesis gives the archive's density hypothesis. -/
theorem decreaseCount_tendsto_of_hasDensity (f : ℕ → ℝ)
    (h : HasDensity {n | 1 ≤ n ∧ f (n + 1) < f n} 0) :
    Tendsto (fun X : ℝ => (decreaseCount f X : ℝ) / X) atTop (𝓝 0) := by
  set S : Set ℕ := {n | 1 ≤ n ∧ f (n + 1) < f n}
  have hb : Tendsto (fun X : ℝ => ⌊X⌋₊ + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop
  have hpd : Tendsto (fun X : ℝ => partialDensity S (⌊X⌋₊ + 1)) atTop (𝓝 0) := h.comp hb
  have hup : Tendsto (fun X : ℝ => 2 * partialDensity S (⌊X⌋₊ + 1)) atTop (𝓝 0) := by
    simpa using hpd.const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have hX0 : (0 : ℝ) < X := by linarith
    have hfl : (⌊X⌋₊ : ℝ) + 1 ≤ 2 * X := by
      have := Nat.floor_le (le_of_lt hX0)
      linarith
    have hpos : (0 : ℝ) < (⌊X⌋₊ : ℝ) + 1 := by positivity
    rw [partialDensity_succ_floor, decreaseCount_eq_ncard]
    set N : ℝ := ((((S ∩ Set.univ) ∩ Set.Iio (⌊X⌋₊ + 1)) : Set ℕ).ncard : ℝ)
    have hN : 0 ≤ N := by positivity
    rw [div_le_iff₀ hX0, mul_comm 2, mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hpos]
    nlinarith

/-- The archive's form of the problem implies the Formal Conjectures statement. -/
theorem goal_of_problem (hP : ErdosProblem1122) : Goal := by
  intro f hadd hdens
  have hf : IsAdditive f := fun a b ha hb hab => hadd a ha b hb hab
  obtain ⟨c, -, hc⟩ := hP f hf (decreaseCount_tendsto_of_hasDensity f hdens)
  exact ⟨c, fun n hn => hc n hn⟩

/-- Gu's reduction, restated for the pinned goal. -/
theorem goal_of_cited (hM : Mangerel) (hR : Ruzsa) (hV : ErdosV) (hH : Hildebrand) : Goal :=
  goal_of_problem (main_of_cited hM hR hV hH)

end

end Erdos1122.Pinned
