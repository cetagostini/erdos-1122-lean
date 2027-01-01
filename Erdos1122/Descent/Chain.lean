module

public import Erdos1122.Descent.Setup

/-! # Appendix E.4: eleven steps expose a fresh range of primes

A cutoff is a sequence, not one number. We never need a rate of convergence:
we make a fixed finite number of moves, each preserving a strict margin in
the variance. A lower bound on the mass of every exposed range then contradicts
the original bound `M` by telescoping.
-/

@[expose] public section

namespace Erdos1122.Descent

open Finset Filter Real Topology Statements

set_option autoImplicit false
noncomputable section

variable {f : ℕ → ℝ} {M K b : ℝ} {N : NormalizedFamily f M}

structure Cut (N : NormalizedFamily f M) (K b : ℝ) where
  Y : ℕ → ℕ
  a : ℕ → ℝ
  grows : Tendsto Y atTop atTop
  sub : ∀ᶠ i in atTop, Y i ≤ i
  spread : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in atTop, b + ε ≤ variance (Y i) (obs N K i (a i))

theorem mass_mono {P Q : Finset ℕ} (h : P ⊆ Q) (u : ℕ → ℝ) : mass P u ≤ mass Q u :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ =>
    div_nonneg (le_min (sq_nonneg _) zero_le_one) (by positivity))

theorem Cut.budget (S : Cut N K b) :
    ∀ᶠ i in atTop, mass (Nat.primesLE (S.Y i)) (N.residual i) ≤ M := by
  filter_upwards [S.sub, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually N.minimum]
    with i hi hmin
  have hsub : Nat.primesLE (S.Y i) ⊆ Nat.primesLE i := by
    intro p hp
    obtain ⟨hl, hp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hl.trans hi, hp⟩
  refine (mass_mono hsub _).trans ?_
  have he := hmin.1
  simp only [cappedQuadratic, Nat.floor_natCast, one_div, inv_mul_eq_div] at he
  unfold mass NormalizedFamily.residual
  linarith only [he, sq_nonneg (N.slope i)]

/-- The factor `p` escapes to infinity, as does the length left after division. -/
theorem Cut.reduce (S : Cut N K b) (p : ℕ → ℕ)
    (hp : ∀ᶠ i in atTop, (p i).Prime ∧ (S.Y i : ℝ) ^ (1/8:ℝ) < p i ∧
      (p i : ℝ) ≤ (S.Y i : ℝ) ^ (1/4:ℝ)) :
    Tendsto p atTop atTop ∧ Tendsto (fun i => S.Y i / p i) atTop atTop ∧
    ∀ᶠ i in atTop, ((S.Y i / p i : ℕ) : ℝ) ≤ (S.Y i : ℝ) ^ (7/8:ℝ) := by
  have hY : Tendsto (fun i => (S.Y i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp S.grows
  refine ⟨tendsto_atTop.2 fun m => ?_, tendsto_atTop.2 fun m => ?_, ?_⟩
  · filter_upwards [hp, ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp hY).eventually
      (eventually_ge_atTop (m:ℝ))] with i h hi
    exact_mod_cast (show (m:ℝ) ≤ p i from le_trans hi h.2.1.le)
  · filter_upwards [hp, ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).comp hY).eventually
      (eventually_ge_atTop (m:ℝ))] with i h hi
    rw [Nat.le_div_iff_mul_le h.1.pos]
    have hb : (m:ℝ) * p i ≤ S.Y i := calc
      _ ≤ (S.Y i : ℝ) ^ (3/4:ℝ) * (S.Y i : ℝ) ^ (1/4:ℝ) :=
        mul_le_mul hi h.2.2 (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num)]; norm_num
    exact_mod_cast hb
  · filter_upwards [hp, S.grows.eventually (eventually_gt_atTop 0)] with i h hi
    have hpos : (0:ℝ) < S.Y i := by exact_mod_cast hi
    have hp0 : (0:ℝ) < p i := by exact_mod_cast h.1.pos
    apply le_of_mul_le_mul_right _ hp0
    calc
      _ ≤ (S.Y i : ℝ) := by exact_mod_cast Nat.div_mul_le_self (S.Y i) (p i)
      _ = (S.Y i : ℝ) ^ (7/8:ℝ) * (S.Y i : ℝ) ^ (1/8:ℝ) := by
        rw [← Real.rpow_add hpos]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h.2.1.le (by positivity)

/-- A vanishing loss preserves a strictly positive margin above `b`. -/
theorem Cut.transfer (S : Cut N K b) (Y : ℕ → ℕ) (a : ℕ → ℝ)
    (hg : Tendsto Y atTop atTop) (hle : ∀ᶠ i in atTop, Y i ≤ S.Y i)
    (hv : Tendsto (fun i => variance (Y i) (obs N K i (a i)) -
      variance (S.Y i) (obs N K i (S.a i))) atTop (𝓝 0)) :
    ∃ T : Cut N K b, T.Y = Y := by
  obtain ⟨e, he, hs⟩ := S.spread
  refine ⟨⟨Y, a, hg, hle.mp (S.sub.mono fun _ h h' => h'.trans h), e / 2, by positivity, ?_⟩, rfl⟩
  filter_upwards [hs, hv.eventually (eventually_gt_nhds (show -(e / 2) < 0 by linarith))]
    with i h hi
  linarith only [h, hi]

private theorem many_moves
    (move : ∀ S : Cut N K b, ∃ T : Cut N K b,
      ∀ᶠ i in atTop, (T.Y i : ℝ) ≤ (S.Y i : ℝ) ^ (7/8:ℝ))
    (S : Cut N K b) (k : ℕ) :
    ∃ T : Cut N K b, ∀ᶠ i in atTop, (T.Y i : ℝ) ≤ (S.Y i : ℝ) ^ ((7/8:ℝ)^k) := by
  induction k with
  | zero => exact ⟨S, Eventually.of_forall fun i => by simp⟩
  | succ k ih =>
    obtain ⟨T, ht⟩ := ih
    obtain ⟨U, hu⟩ := move T
    refine ⟨U, ?_⟩
    filter_upwards [ht, hu] with i h h'
    rw [pow_succ, Real.rpow_mul (by positivity)]
    exact h'.trans (Real.rpow_le_rpow (by positivity) h (by norm_num))

/-- Each block of eleven steps costs at least `d` from the same finite budget. -/
theorem chain_contradiction (S₀ : Cut N K b)
    (move : ∀ S : Cut N K b, ∃ T : Cut N K b,
      ∀ᶠ i in atTop, (T.Y i : ℝ) ≤ (S.Y i : ℝ) ^ (7/8:ℝ))
    (d : ℝ) (hd : 0 < d)
    (cost : ∀ S : Cut N K b, ∀ᶠ i in atTop,
      d ≤ mass (Nat.primesLE (S.Y i) \ small (S.Y i)) (N.residual i)) : False := by
  have spend (k : ℕ) (S : Cut N K b) :
      ∀ᶠ i in atTop, (k:ℝ) * d ≤ mass (Nat.primesLE (S.Y i)) (N.residual i) := by
    induction k generalizing S with
    | zero =>
      exact Eventually.of_forall fun i => by
        simp only [Nat.cast_zero, zero_mul]
        exact sum_nonneg fun _ _ => div_nonneg (le_min (sq_nonneg _) zero_le_one) (by positivity)
    | succ k ih =>
      obtain ⟨T, ht⟩ := many_moves move S 11
      filter_upwards [ht, cost S, ih T, S.grows.eventually (eventually_ge_atTop 1)] with i hi ha hb hy
      have hy1 : (1:ℝ) ≤ S.Y i := by exact_mod_cast hy
      have hq := hi.trans (Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num : (7/8:ℝ)^11 ≤ 1/4))
      have ht' : Nat.primesLE (T.Y i) ⊆ small (S.Y i) := by
        intro p hp
        obtain ⟨hl, hpr⟩ := Nat.mem_primesLE.mp hp
        have hl' : (p:ℝ) ≤ (S.Y i : ℝ) ^ (1/4:ℝ) := (Nat.cast_le.mpr hl).trans hq
        exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.cast_le.mp (hl'.trans
          (Real.rpow_le_self_of_one_le hy1 (by norm_num))), hpr⟩, hl'⟩
      have hsmall : small (S.Y i) ⊆ Nat.primesLE (S.Y i) := filter_subset _ _
      have hadd : mass (Nat.primesLE (S.Y i) \ small (S.Y i)) (N.residual i) +
          mass (small (S.Y i)) (N.residual i) = mass (Nat.primesLE (S.Y i)) (N.residual i) :=
        sum_sdiff hsmall
      rw [Nat.cast_succ, ← hadd]
      linarith only [ha, hb.trans (mass_mono ht' _)]
  obtain ⟨k, hk⟩ := exists_nat_gt (M / d)
  obtain ⟨i, hi, hi'⟩ := ((spend k S₀).and S₀.budget).exists
  exact (not_le_of_gt ((div_lt_iff₀ hd).mp hk)) (hi.trans hi')

end
end Erdos1122.Descent
