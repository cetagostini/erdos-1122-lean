module

public import Erdos1122.ComparisonFamily
public import Erdos1122.TheoremEUniform

/-! # The short-interval mean-square estimate (MS) -/

@[expose] public section

namespace Erdos1122

open Filter Topology
open Statements (initialMean)

set_option autoImplicit false
noncomputable section

/-- Mean-square equidistribution of bounded strongly additive functions in short windows,
uniformly in the function. `Main.meanSquare` proves it without hypotheses; the theorem below gives
the earlier derivation from Mangerel's Theorem 1.1. -/
def ShortIntervalMeanSquare : Prop :=
  ∀ L V η : ℝ, 0 ≤ L → 0 ≤ V → 0 < η → ∀ᶠ H : ℕ in Filter.atTop, ∀ᶠ X : ℝ in Filter.atTop,
    ∀ f : ℕ → ℝ, IsStronglyAdditive f → (∀ p : ℕ, p.Prime → |f p| ≤ L) →
      primeMoment f X 2 ≤ V → shortIntervalMoment H f X 2 ≤ η

/-- Choosing a counterexample at each bad cutoff would contradict the family bound. -/
theorem shortIntervalMeanSquare_of_mangerel (hM : Statements.Mangerel) : ShortIntervalMeanSquare := by
  classical
  intro L V η hL hV hη
  obtain ⟨_, _, huniform⟩ := TheoremE.short_interval_second_moment_uniform hM L V hL hV
  filter_upwards [huniform (η / 2) (by positivity)] with H hH
  let Bad (X : ℝ) (f : ℕ → ℝ) :=
    IsStronglyAdditive f ∧ (∀ p : ℕ, p.Prime → |f p| ≤ L) ∧
      primeMoment f X 2 ≤ V ∧ η < shortIntervalMoment H f X 2
  let z (X : ℝ) : ℕ → ℝ := if h : ∃ f, Bad X f then Classical.choose h else fun _ => 0
  have hchoice (X : ℝ) (h : ∃ f, Bad X f) : Bad X (z X) := by
    simpa only [z, dite_eq_left h] using Classical.choose_spec h
  have hgood (X : ℝ) : IsStronglyAdditive (z X) ∧
      (∀ p : ℕ, p.Prime → |z X p| ≤ L) ∧ primeMoment (z X) X 2 ≤ V := by
    by_cases h : ∃ f, Bad X f
    · have hb := hchoice X h
      exact ⟨hb.1, hb.2.1, hb.2.2.1⟩
    · rw [show z X = (fun _ => 0) by simp only [z, dite_eq_right h]]
      exact ⟨(by intro n _; simp), (fun _ _ => by simpa using hL), by simpa [primeMoment] using hV⟩
  obtain ⟨_, hbound, hlim⟩ := hH.2 z (fun X => (hgood X).1) (fun X => (hgood X).2.1)
    (Eventually.of_forall fun X => (hgood X).2.2)
  filter_upwards [eventually_lt_of_limsup_lt (hlim.trans_lt (half_lt_self hη)) hbound] with X hX
  intro f hf hc hm
  by_contra! hbad
  exact (not_lt_of_ge hX.le) (hchoice X ⟨f, hf, hc, hm, hbad⟩).2.2.2

namespace TheoremE

/-- The window threshold is uniform in the family, and the fourth-moment bound is unconditional. -/
theorem short_interval_second_moment_uniform_of_meanSquare (hS : ShortIntervalMeanSquare)
    (L V : ℝ) (hL : 0 ≤ L) (hV : 0 ≤ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η →
      ∀ᶠ H : ℕ in atTop, 10 ≤ H ∧
        ∀ z : ℝ → ℕ → ℝ, (∀ X, IsStronglyAdditive (z X)) →
          (∀ X p, p.Prime → |z X p| ≤ L) →
          (∀ᶠ X : ℝ in atTop, primeMoment (z X) X 2 ≤ V) →
          (∀ᶠ X : ℝ in atTop,
            initialMean (fun n => (z X n - primeCenter (z X) X) ^ 4) X ≤ C) ∧
          IsBoundedUnder (· ≤ ·) atTop (fun X : ℝ => shortIntervalMoment H (z X) X 2) ∧
          limsup (fun X : ℝ => shortIntervalMoment H (z X) X 2) atTop ≤ η := by
  obtain ⟨C, hC, hfourth⟩ := stronglyAdditive_fourth_moment L V hL hV
  refine ⟨C, hC, fun η hη => ?_⟩
  filter_upwards [eventually_ge_atTop (10 : ℕ), hS L V η hL hV hη] with H hH hshort
  refine ⟨hH, ?_⟩
  intro z hz hcoeff hmass
  have h4 : ∀ᶠ X : ℝ in atTop,
      initialMean (fun n => (z X n - primeCenter (z X) X) ^ 4) X ≤ C := by
    filter_upwards [hmass, eventually_ge_atTop (2 : ℝ)] with X hm hX
    exact hfourth (z X) (hz X) X hX (fun p hp => hcoeff X p (Nat.prime_of_mem_primesLE hp)) hm
  have hle : ∀ᶠ X : ℝ in atTop, shortIntervalMoment H (z X) X 2 ≤ η := by
    filter_upwards [hshort, hmass] with X hX hm
    exact hX (z X) (hz X) (hcoeff X) hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show H ≠ 0 by omega)
  exact ⟨h4, ⟨η, hle⟩, limsup_le_of_le
    (isCoboundedUnder_le_of_le atTop fun X => shortIntervalMoment_nonneg k (z X) X) hle⟩

end TheoremE

namespace NormalizedFamily

variable {f : ℕ → ℝ} {M : ℝ}

/-- Lemma 2.1 for the comparison family, using only the mean-square hypothesis. -/
theorem comparison_short_intervals_of_meanSquare (hS : ShortIntervalMeanSquare)
    (N : NormalizedFamily f M) (K : ℝ) (hK : 1 < K) (hMpos : 0 < M) :
    Tendsto (fun H : ℕ => limsup (fun X : ℝ =>
      shortIntervalMoment H (N.comparison K X) X 2) atTop) atTop (𝓝 0) := by
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨_, _, hshort⟩ := TheoremE.short_interval_second_moment_uniform_of_meanSquare hS K (K ^ 2 * M)
    hK0 (by positivity)
  let F (H : ℕ) := limsup (fun X : ℝ => shortIntervalMoment H (N.comparison K X) X 2) atTop
  change Tendsto F atTop (𝓝 0)
  have hmoment (η : ℝ) (hη : 0 < η) : ∀ᶠ H : ℕ in atTop, 0 ≤ F H ∧ F H ≤ η := by
    filter_upwards [hshort η hη] with H hH
    obtain ⟨_, hb, hlim⟩ := hH.2 (N.comparison K) (N.comparison_stronglyAdditive K)
      (N.comparison_coeff K hK0) (N.comparison_mass K hK.le)
    have hH10 := hH.1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show H ≠ 0 by omega)
    exact ⟨limsup_nonneg (fun X => shortIntervalMoment_nonneg k (N.comparison K X) X) hb, hlim⟩
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact (hmoment 1 zero_lt_one).mono fun _ h => ha.trans_le h.1
  · intro a ha
    exact (hmoment (a / 2) (by positivity)).mono fun _ h => h.2.trans_lt (half_lt_self ha)

end NormalizedFamily

end

end Erdos1122
