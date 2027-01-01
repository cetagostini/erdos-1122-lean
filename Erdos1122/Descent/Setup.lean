module

public import Erdos1122.Final
public import Erdos1122.Intervals.PrimeWindows

/-! # The cutoffs used in the natural-density proof

The index `i` fixes the original normalization. The shorter cutoff `Y i` and
translation `a i` can change at each step. We take integer cutoffs so that
averaging on multiples of a prime gives an exact uniform probability.
-/

@[expose] public section

namespace Erdos1122.Descent

open Finset Filter Real Topology Statements

set_option autoImplicit false
noncomputable section

abbrev avg (y : ℕ) (g : ℕ → ℝ) : ℝ := (∑ n ∈ Ioc 0 y, g n) / (y : ℝ)

def variance (y : ℕ) (g : ℕ → ℝ) : ℝ := avg y (fun n => g n ^ 2) - (avg y g) ^ 2

abbrev small (y : ℕ) := P1122.SmallPrimes.band y

def centered (P : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  divisorSum P w n - ∑ p ∈ P, w p / (p : ℝ)

def mass (P : Finset ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ p ∈ P, min ((u p) ^ 2) 1 / (p : ℝ)

def obs {f : ℕ → ℝ} {M : ℝ} (N : NormalizedFamily f M) (K : ℝ) (i : ℕ) (a : ℝ) (n : ℕ) : ℝ :=
  clip K (N.residual i n - a)

def Sparse (f : ℕ → ℝ) : Prop :=
  Tendsto (fun X : ℝ => (decreaseCount f X : ℝ) / X) atTop (𝓝 0)

/-- Small primes decorrelate from an observable of sublinear total variation. -/
def SmallTest : Prop :=
  ∀ (Y : ℕ → ℕ) (F w : ℕ → ℕ → ℝ) (K L V : ℝ),
    Tendsto Y atTop atTop → 0 < K → 0 < L → 0 < V →
    (∀ᶠ i in atTop, ∀ n, |F i n| ≤ K) →
    Tendsto (fun i => totalVariation (F i) (Y i + 1) / (Y i : ℝ)) atTop (𝓝 0) →
    (∀ᶠ i in atTop, ∀ p ∈ small (Y i), |w i p| ≤ L) →
    (∀ᶠ i in atTop, (∑ p ∈ small (Y i), (w i p)^2 / (p : ℝ)) ≤ V) →
    Tendsto (fun i => avg (Y i) (fun n => F i n * centered (small (Y i)) (w i) n)) atTop (𝓝 0)

end
end Erdos1122.Descent
