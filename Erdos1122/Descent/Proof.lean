module

public import Erdos1122.Descent.Chain
public import Erdos1122.Descent.Selection
public import Erdos1122.Descent.Start
public import Erdos1122.Descent.Test
public import Erdos1122.Descent.Transport
public import Erdos1122.Descent.Upper
public import Erdos1122.FCStatement

/-! # A second proof of Erdős 1122 by descent through prime multiples

Unlike the proof of Theorem A, this route needs sparsity at every large
cutoff. Its small-prime test uses counting in residue classes, not the
short-interval mean-square theorem for arbitrary prime weights.
-/

@[expose] public section

namespace Erdos1122.Descent

open Finset Filter Real Topology Statements

set_option autoImplicit false
noncomputable section

private theorem move {f : ℕ → ℝ} (hf : IsAdditive f) (hs : Sparse f)
    {M K b : ℝ} {N : NormalizedFamily f M} (hK : 1 < K) (S : Cut N K b) :
    ∃ T : Cut N K b, ∀ᶠ i in atTop, (T.Y i : ℝ) ≤ (S.Y i : ℝ) ^ (7/8:ℝ) := by
  have hk := zero_lt_one.trans hK
  obtain ⟨p, hp, h₁, h₂⟩ := select_prime smallTest S.Y (fun i => obs N K i (S.a i)) K
    S.grows hk (fun _ _ => abs_clip_le hk.le _) (obs_tv N hK S.Y S.a S.grows hs)
  obtain ⟨ht, hg, hu⟩ := S.reduce p hp
  have hv := transport N hK S.Y S.a hf p (hp.mono fun _ h => h.1) ht h₁ h₂
  obtain ⟨T, he⟩ := S.transfer (fun i => S.Y i / p i)
    (fun i => S.a i - N.residual i (p i)) hg (Eventually.of_forall fun _ => Nat.div_le_self _ _) hv
  exact ⟨T, he.symm ▸ hu⟩

/-- Natural density zero forces convergence of the capped prime sum at some slope. -/
theorem summable_of_sparse (f : ℕ → ℝ) (hf : IsAdditive f) (hs : Sparse f) :
    ∃ r : ℝ, TruncatedPrimeSummable f r := by
  by_contra! hn
  obtain ⟨c, K, hc, hK, hinit⟩ := start f hf hn
  obtain ⟨M, ⟨hM, _, N, hspread⟩, d, hd, hcost⟩ :=
    (hinit.and (upper smallTest (c / 2) K (by positivity) hK)).exists
  let S₀ : Cut N K (c / 2 * M) := {
    Y := id
    a := fun i => N.offset i
    grows := tendsto_id
    sub := Eventually.of_forall fun _ => le_rfl
    spread := ⟨c / 2 * M, by positivity, hspread.mono fun _ h => by
      rw [show c / 2 * M + c / 2 * M = c * M by ring]; exact h⟩ }
  apply chain_contradiction S₀ (move hf hs hK) d hd
  intro S
  obtain ⟨ε, hε, hvar⟩ := S.spread
  have ht := hcost S.Y (fun i => obs N K i (S.a i)) (fun i => N.residual i) S.a S.grows
    (fun _ _ => abs_clip_le (zero_lt_one.trans hK).le _)
    (obs_tv N hK S.Y S.a S.grows hs) S.budget (obs_error N hK S.Y S.a S.grows hf)
  filter_upwards [ht, hvar] with i hi hv
  exact hi ((le_add_of_nonneg_right hε.le).trans hv)

/-- Section 9, including the sign of the coefficient. -/
theorem natural_density : ErdosProblem1122 := by
  intro f hf hs
  obtain ⟨r, hr⟩ := summable_of_sparse f hf hs
  exact Rigidity.logarithmic_of_summable f hf r hr hs

/-- The same proof in the verbatim Formal Conjectures formulation. -/
theorem erdos_1122 : FC.erdos_1122_statement := Pinned.goal_of_problem natural_density

end
end Erdos1122.Descent
