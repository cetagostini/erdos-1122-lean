module

public import Erdos1122.FCStatement
public import Erdos1122.Converses
public import Erdos1122.Sharpness
public import Erdos1122.LogDensity
public import Erdos1122.SpectralTheorem34

/-!
# The results of the manuscript, one statement each

Each result of the manuscript is stated once below, with its numbering. The statements use definitions
from other modules, among them `IsAdditive`, `TruncatedPrimeSummable`, `bigDescentCount`, the case
predicates `Converses.caseI`, `caseII` and `caseIII` of Theorem F, `FC.erdos_1122_statement` (the
Formal Conjectures proposition), `Pinned.partialDensity`, `HildebrandCorollary` and the `Spectral`
quantities of Theorem 3.4.
The conditional results assume `ShortIntervalMeanSquare` (statement (MS) of the manuscript, §2):
short windows of bounded strongly additive functions are close to their mean in mean square,
uniformly in the function. `shortIntervalMeanSquare_of_mangerel` proves (MS) from
`Statements.Mangerel`, which is Theorem 1.1 of A. P. Mangerel, *Additive functions in short
intervals, gaps and a conjecture of Erdős*, Ramanujan J. 59 (2022) 1023–1090, for real-valued
functions. Results marked *unconditional* use neither hypothesis.

Notation: `bigDescentCount f δ X = #{1 ≤ n ≤ X : f (n+1) < f n - δ}` (the manuscript's `D_δ(X)`),
`decreaseCount f X = #{1 ≤ n ≤ X : f (n+1) < f n}` (`D(X)`), and
`TruncatedPrimeSummable f c` means `∑_p min((f p - c log p)², 1)/p < ∞` (`Σ_f(c) < ∞`).
-/

@[expose] public section

namespace Erdos1122.Main

open Filter Topology Statements
open TheoremA (bigDescentCount)

set_option autoImplicit false

/-- (MS) follows from Mangerel's Theorem 1.1. -/
theorem meanSquare_of_mangerel (hM : Mangerel) : ShortIntervalMeanSquare :=
  shortIntervalMeanSquare_of_mangerel hM

/-- **Theorem A.** `f = c log` if and only if, for every `δ > 0`, the descents of size more than `δ`
have lower density `0`. -/
theorem theoremA (hS : ShortIntervalMeanSquare) (f : ℕ → ℝ) (hf : IsAdditive f) :
    (∃ c : ℝ, ∀ n : ℕ, 0 < n → f n = c * Real.log n) ↔
      ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℝ in atTop, (bigDescentCount f δ X : ℝ) ≤ ε * X :=
  ⟨fun ⟨_, hc⟩ => Converses.sparse_bigDescents_of_logarithmic hc,
    Final.theoremA_of_meanSquare hS f hf⟩

/-- **Theorem A**, last clause. `f = c log` with `c ≥ 0` if and only if the descents have lower
density `0`. -/
theorem theoremA_nonneg (hS : ShortIntervalMeanSquare) (f : ℕ → ℝ) (hf : IsAdditive f) :
    (∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n → f n = c * Real.log n) ↔
      ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℝ in atTop, (decreaseCount f X : ℝ) ≤ ε * X := by
  refine ⟨fun ⟨c, hc0, hc⟩ ε hε => ?_, Final.theoremA_nonneg_of_meanSquare hS f hf⟩
  refine (eventually_ge_atTop (0 : ℝ)).frequently.mono fun X hX => ?_
  rw [Converses.decreaseCount_eq_zero_of_logarithmic_nonneg hc hc0 X, Nat.cast_zero]
  exact mul_nonneg hε.le hX

/-- **Theorem E.** One absolute `ε₀ > 0`: if `Σ_f(c) = ∞` for every `c`, then for every `δ > 0`,
more than `ε₀ X` of the `n ≤ X` are descents of size more than `δ`, for all large `X`. -/
theorem theoremE (hS : ShortIntervalMeanSquare) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ f : ℕ → ℝ, IsAdditive f → (∀ c : ℝ, ¬ TruncatedPrimeSummable f c) →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℝ in atTop, ε₀ * X < (bigDescentCount f δ X : ℝ) :=
  TheoremE.theoremE_of_meanSquare hS

/-- **Theorem F.** Every additive function lies in exactly one of the three cases
`Converses.caseI` (`f = c log`, `c ≥ 0`), `Converses.caseII` (`Σ_f(c) < ∞` for some `c`, not
case I, descents of positive lower density) and `Converses.caseIII ε₀` (`Σ_f(c) = ∞` for every
`c`, and Theorem E's bound). -/
theorem theoremF (hS : ShortIntervalMeanSquare) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ f : ℕ → ℝ, IsAdditive f →
      (Converses.caseI f ∨ Converses.caseII f ∨ Converses.caseIII ε₀ f) ∧
        ¬ (Converses.caseI f ∧ Converses.caseII f) ∧
        ¬ (Converses.caseI f ∧ Converses.caseIII ε₀ f) ∧
        ¬ (Converses.caseII f ∧ Converses.caseIII ε₀ f) := by
  obtain ⟨ε₀, hε₀, hF⟩ := TheoremE.theoremF_of_meanSquare hS
  exact ⟨ε₀, hε₀, fun f hf => ⟨hF f hf, fun h => Converses.caseI_excludes_caseII h.1 h.2,
    fun h => Converses.caseI_excludes_caseIII h.1 h.2,
    fun h => Converses.caseII_excludes_caseIII h.1 h.2⟩⟩

/-- A function with summable truncated series, not a multiple of `log`, whose descents have a
positive density, is in case II. -/
theorem caseII_of_density {f : ℕ → ℝ} (hs : ∃ c : ℝ, TruncatedPrimeSummable f c)
    (hno : ¬ ∃ c : ℝ, ∀ n : ℕ, 0 < n → f n = c * Real.log n) {d : ℝ} (hd : 0 < d)
    (hlim : Tendsto (fun X : ℝ => (decreaseCount f X : ℝ) / X) atTop (𝓝 d)) :
    Converses.caseII f := by
  refine ⟨hs, fun ⟨c, _, hc⟩ => hno ⟨c, hc⟩, d / 2, by positivity, ?_⟩
  filter_upwards [hlim.eventually (lt_mem_nhds (half_lt_self hd)), eventually_gt_atTop (0 : ℝ)]
    with X hX hX0
  rw [lt_div_iff₀ hX0] at hX
  exact hX.le

/-- **Theorem F (ii) is sharp**, unconditional: case II contains functions whose descent density
is positive and as small as we like (`log n + 1_{p ∣ n}` for a large prime `p`). -/
theorem theoremF_caseII_arbitrarily_small (ε : ℝ) (hε : 0 < ε) :
    ∃ f : ℕ → ℝ, IsAdditive f ∧ Converses.caseII f ∧ ∃ d : ℝ, 0 < d ∧ d ≤ ε ∧
      Tendsto (fun X : ℝ => (decreaseCount f X : ℝ) / X) atTop (𝓝 d) := by
  obtain ⟨f, hf, hs, hno, d, hd, hdε, hlim⟩ := Sharpness.caseTwo_density_arbitrarily_small ε hε
  exact ⟨f, hf, caseII_of_density hs hno hd hlim, d, hd, hdε, hlim⟩

/-- **"For every δ" is needed in Theorem A**, unconditional: `log n + (1/2)·1_{2 ∣ n}` is not a
multiple of `log`, has no descent of size more than `1/2` (`D_δ(X) = 0` for every `δ ≥ 1/2`), and
descends on a set of density `1/2`. -/
theorem theoremA_every_delta_needed :
    ∃ f : ℕ → ℝ, IsAdditive f ∧ (¬ ∃ c : ℝ, ∀ n : ℕ, 0 < n → f n = c * Real.log n) ∧
      (∀ δ : ℝ, 1 / 2 ≤ δ → ∀ X : ℝ, bigDescentCount f δ X = 0) ∧
      Tendsto (fun X : ℝ => (decreaseCount f X : ℝ) / X) atTop (𝓝 (1 / 2)) :=
  Sharpness.every_delta_needed

/-- **Corollary B** (Erdős Problem #1122), in the verbatim Formal Conjectures formulation:
descent set of natural density `0` implies `f = c log`. -/
theorem corollaryB (hS : ShortIntervalMeanSquare) : FC.erdos_1122_statement :=
  FC.erdos_1122_of_meanSquare hS

/-- **Corollary B**, natural density, with the sign: `D(X) = o(X)` forces `f = c log` with `c ≥ 0`. -/
theorem corollaryB_nonneg (hS : ShortIntervalMeanSquare) (f : ℕ → ℝ) (hf : IsAdditive f)
    (h : Tendsto (fun X : ℝ => (decreaseCount f X : ℝ) / X) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n → f n = c * Real.log n :=
  Statements.main_of_meanSquare hS f hf h

/-- **Corollary B**, lower density: if the descent set has lower density `0` (in the Formal
Conjectures normalization), then `f = c log` with `c ≥ 0`. -/
theorem corollaryB_lowerDensity (hS : ShortIntervalMeanSquare) (f : ℕ → ℝ)
    (hadd : ∀ a > 0, ∀ b > 0, a.Coprime b → f (a * b) = f a + f b)
    (hlow : ∀ ε : ℝ, 0 < ε → ∃ᶠ b : ℕ in atTop,
      Pinned.partialDensity {n | 1 ≤ n ∧ f (n + 1) < f n} b ≤ ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n → f n = c * Real.log n :=
  Pinned.goal_of_lowerDensity_meanSquare hS f hadd hlow

/-- **Corollary B**, logarithmic density: lower logarithmic density `0` of the descent set
already forces `f = c log` with `c ≥ 0`. -/
theorem corollaryB_logDensity (hS : ShortIntervalMeanSquare) (f : ℕ → ℝ)
    (hadd : ∀ a > 0, ∀ b > 0, a.Coprime b → f (a * b) = f a + f b)
    (hlog : LogDensity.LowerLogDensityZero {n | 1 ≤ n ∧ f (n + 1) < f n}) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n → f n = c * Real.log n :=
  Pinned.goal_of_lowerDensity_meanSquare hS f hadd
    (LogDensity.lowerDensity_zero_of_lowerLogDensityZero hlog)

/-- **Corollary C** (Hildebrand's theorem): if `f (n+1) - f n → 0` along a set of density one,
then `f = c log`. -/
theorem corollaryC (hS : ShortIntervalMeanSquare) : HildebrandCorollary :=
  Final.hildebrandCorollary_of_meanSquare hS

/-- **Theorem R**, unconditional: if `Σ_f(c) < ∞` and for every `η > 0` the descents of size more
than `η` have lower density `0`, then `f = c log` with this `c`. -/
theorem theoremR (f : ℕ → ℝ) (hf : IsAdditive f) (c : ℝ) (hs : TruncatedPrimeSummable f c)
    (hdesc : ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε →
      ∃ᶠ X : ℝ in atTop, (bigDescentCount f η X : ℝ) ≤ ε * X) :
    ∀ n : ℕ, 0 < n → f n = c * Real.log n :=
  Rigidity.rigidity_of_summable f hf c hs hdesc

/-- **Theorem 3.4**, unconditional: for bounded coefficients `|v_p| ≤ K` on the primes `p ≤ x`,
`E_x |z_v - μ_v|² ≥ (1 - σ(x)) ‖v‖² - ⟨v, log⟩² / ‖log‖² - e(x)` with `e(x) → 0` uniformly in `v`. -/
theorem theorem34 (K : ℝ) (hK : 0 ≤ K) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ x : ℝ in atTop, ∀ v : ℕ → ℝ, (∀ p ∈ Spectral.primes x, |v p| ≤ K) →
        (1 - Spectral.sigma x) * Spectral.normSq x v -
            (Spectral.logPairing x v) ^ 2 / Spectral.normSq x Spectral.logVector - e x ≤
          (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
              (divisorSum (Spectral.primes x) v n - Spectral.coeffCenter x v) ^ 2) / x :=
  Spectral.theorem34 K hK

/-- **Lemma 3.3** in the weaker form the formalization uses: `σ(x) ≤ 19/20` for large `x`
(the manuscript proves `limsup σ < 0.89`; any bound below `1` suffices). -/
theorem sigma_eventually_le : ∀ᶠ x : ℝ in atTop, Spectral.sigma x ≤ 19 / 20 :=
  Spectral.sigma_eventually_le

/-- **Lemma 2.2** (Turán–Kubilius for strongly additive functions), unconditional. -/
theorem turanKubilius :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℝ, IsStronglyAdditive f → ∀ X : ℝ, 1 ≤ X →
      initialMean (fun n => (f n - primeCenter f X) ^ 2) X ≤ C * primeMoment f X 2 :=
  TK.stronglyAdditive_second_moment_elementary

/-- Erdős Problem #1122 (Formal Conjectures statement) from Mangerel's Theorem 1.1. -/
theorem erdos_1122 (hM : Mangerel) : FC.erdos_1122_statement :=
  corollaryB (meanSquare_of_mangerel hM)

end Erdos1122.Main
