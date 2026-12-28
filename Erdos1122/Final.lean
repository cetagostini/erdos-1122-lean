module

public import Erdos1122.TheoremA
public import Erdos1122.MainNoV
public import Erdos1122.TuranKubilius
public import Erdos1122.SpectralVariance
public import Erdos1122.Goal

/-!
# Erdős #1122 from a short-interval mean-square estimate

The archive's `main_of_cited` used four cited results. The campaign modules prove the
elementary inputs that replace three of them:

* `Rigidity.rigidity_of_summable` and `Rigidity.normalization_exists'` replace Erdős's
  Theorem V and Hildebrand's theorem;
* `TK.estimate55_elementary` and `Spectral.projection_instance_elementary` replace Ruzsa's
  variance estimate.

`TheoremA` assembles them parametrically. Here they are plugged in, leaving
`ShortIntervalMeanSquare` as the only hypothesis. Mangerel's Theorem 1.1 implies it.
-/

@[expose] public section

namespace Erdos1122

open Filter Topology Statements

namespace Final

theorem rigidityInput : TheoremA.RigidityInput :=
  fun f hf c hs h => Rigidity.rigidity_of_summable f hf c hs h

theorem normalizationInput : TheoremA.NormalizationInput :=
  Rigidity.normalization_exists'

theorem projectionInput : TheoremA.ProjectionInput :=
  Spectral.projection_instance_elementary

/-- **Theorem A**, (2) ⇒ (1): if for every `δ > 0` the descents of size `> δ` have lower
density zero, then `f` is a multiple of `log`. -/
theorem theoremA_of_meanSquare (hS : ShortIntervalMeanSquare) (f : ℕ → ℝ) (hf : IsAdditive f)
    (h : ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
      ∃ᶠ X : ℝ in atTop, (TheoremA.bigDescentCount f δ X : ℝ) ≤ ε * X) :
    ∃ c : ℝ, ∀ n : ℕ, 0 < n → f n = c * Real.log n :=
  TheoremA.theoremA hS normalizationInput projectionInput TK.estimate55_elementary
    rigidityInput f hf h

/-- Theorem A from Mangerel's Theorem 1.1. -/
theorem theoremA (hM : Mangerel) (f : ℕ → ℝ) (hf : IsAdditive f)
    (h : ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
      ∃ᶠ X : ℝ in atTop, (TheoremA.bigDescentCount f δ X : ℝ) ≤ ε * X) :
    ∃ c : ℝ, ∀ n : ℕ, 0 < n → f n = c * Real.log n :=
  theoremA_of_meanSquare (shortIntervalMeanSquare_of_mangerel hM) f hf h

/-- **Theorem A**, last clause: lower density zero of the descents gives `c ≥ 0`. -/
theorem theoremA_nonneg_of_meanSquare (hS : ShortIntervalMeanSquare) (f : ℕ → ℝ) (hf : IsAdditive f)
    (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℝ in atTop, (decreaseCount f X : ℝ) ≤ ε * X) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n → f n = c * Real.log n :=
  TheoremA.theoremA_nonneg hS normalizationInput projectionInput TK.estimate55_elementary
    rigidityInput f hf h

/-- The nonnegative conclusion of Theorem A from Mangerel's Theorem 1.1. -/
theorem theoremA_nonneg (hM : Mangerel) (f : ℕ → ℝ) (hf : IsAdditive f)
    (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℝ in atTop, (decreaseCount f X : ℝ) ≤ ε * X) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n → f n = c * Real.log n :=
  theoremA_nonneg_of_meanSquare (shortIntervalMeanSquare_of_mangerel hM) f hf h

/-- **Corollary C** (Hildebrand's theorem, Erdős's conjecture (ii)). -/
theorem hildebrandCorollary_of_meanSquare (hS : ShortIntervalMeanSquare) : HildebrandCorollary :=
  TheoremA.hildebrandCorollary_of_inputs hS normalizationInput projectionInput
    TK.estimate55_elementary rigidityInput

/-- Hildebrand's corollary from Mangerel's Theorem 1.1. -/
theorem hildebrandCorollary (hM : Mangerel) : HildebrandCorollary :=
  hildebrandCorollary_of_meanSquare (shortIntervalMeanSquare_of_mangerel hM)

end Final

/-- Erdős Problem #1122 (archive form) from the short-interval mean-square estimate. -/
theorem Statements.main_of_meanSquare (hS : ShortIntervalMeanSquare) : ErdosProblem1122 := by
  intro f hf hdec
  apply Final.theoremA_nonneg_of_meanSquare hS f hf
  intro ε hε
  have hev : ∀ᶠ X : ℝ in atTop, (decreaseCount f X : ℝ) ≤ ε * X := by
    filter_upwards [hdec.eventually (eventually_lt_nhds hε), eventually_gt_atTop (0 : ℝ)]
      with X hX hX0
    exact ((div_lt_iff₀ hX0).1 hX).le
  exact hev.frequently

/-- Erdős Problem #1122 (archive form) from Mangerel's Theorem 1.1 alone. -/
theorem Statements.main_of_mangerel (hM : Mangerel) : ErdosProblem1122 :=
  Statements.main_of_meanSquare (shortIntervalMeanSquare_of_mangerel hM)

namespace Pinned

/-- The pinned Formal Conjectures goal from the short-interval mean-square estimate. -/
theorem goal_of_meanSquare (hS : ShortIntervalMeanSquare) : Goal :=
  goal_of_problem (Statements.main_of_meanSquare hS)

/-- **Main result.** The Formal Conjectures statement `erdos_1122` follows from
Mangerel's Theorem 1.1 alone. -/
theorem goal_of_mangerel (hM : Statements.Mangerel) : Goal :=
  goal_of_meanSquare (shortIntervalMeanSquare_of_mangerel hM)

/-- Lower density zero, in the Formal Conjectures normalization, already suffices. -/
theorem goal_of_lowerDensity_meanSquare (hS : ShortIntervalMeanSquare) (f : ℕ → ℝ)
    (hadd : ∀ a > 0, ∀ b > 0, a.Coprime b → f (a * b) = f a + f b)
    (hlow : ∀ ε : ℝ, 0 < ε →
      ∃ᶠ b : ℕ in atTop, partialDensity {n | 1 ≤ n ∧ f (n + 1) < f n} b ≤ ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n → f n = c * Real.log n := by
  have hf : Statements.IsAdditive f := fun a b ha hb hab => hadd a ha b hb hab
  apply Final.theoremA_nonneg_of_meanSquare hS f hf
  intro ε hε
  rw [Filter.frequently_atTop]
  intro A
  obtain ⟨b, hb, hpb⟩ := Filter.frequently_atTop.1 (hlow (ε / 2) (by positivity))
    (⌈A⌉₊ + 2)
  refine ⟨(b : ℝ) - 1, ?_, ?_⟩
  · have hA : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
    have hb' : ((⌈A⌉₊ + 2 : ℕ) : ℝ) ≤ b := by exact_mod_cast hb
    push_cast at hb'
    linarith
  · have hb2 : 2 ≤ b := by omega
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    have hfl : ⌊((m + 1 : ℕ) : ℝ) - 1⌋₊ = m := by
      rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring, Nat.floor_natCast]
    have hcount := decreaseCount_eq_ncard f (((m + 1 : ℕ) : ℝ) - 1)
    rw [hfl] at hcount
    have hpd := partialDensity_succ_floor {n | 1 ≤ n ∧ f (n + 1) < f n} (m : ℝ)
    rw [Nat.floor_natCast] at hpd
    rw [hpd] at hpb
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hpos] at hpb
    rw [hcount, show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring]
    nlinarith

/-- The lower-density result from Mangerel's Theorem 1.1. -/
theorem goal_of_lowerDensity (hM : Statements.Mangerel) (f : ℕ → ℝ)
    (hadd : ∀ a > 0, ∀ b > 0, a.Coprime b → f (a * b) = f a + f b)
    (hlow : ∀ ε : ℝ, 0 < ε →
      ∃ᶠ b : ℕ in atTop, partialDensity {n | 1 ≤ n ∧ f (n + 1) < f n} b ≤ ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n → f n = c * Real.log n :=
  goal_of_lowerDensity_meanSquare (shortIntervalMeanSquare_of_mangerel hM) f hadd hlow

end Pinned

end Erdos1122
