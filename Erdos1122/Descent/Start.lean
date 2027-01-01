module

public import Erdos1122.Descent.Setup

/-! # The starting variance for the natural-density proof -/

@[expose] public section

namespace Erdos1122.Descent

open Finset Filter Real Topology Statements

set_option autoImplicit false
noncomputable section

private theorem avg_center_sq (i : ℕ) (hi : 0 < i) (g : ℕ → ℝ) (a : ℝ) :
    avg i (fun n => (g n - a) ^ 2) = variance i g + (avg i g - a) ^ 2 := by
  have hiR : (0 : ℝ) < i := by exact_mod_cast hi
  unfold variance
  change (∑ n ∈ Ioc 0 i, (g n - a) ^ 2) / (i : ℝ) = _
  simp_rw [show ∀ x : ℝ, (x - a) ^ 2 = x ^ 2 - 2 * a * x + a ^ 2 by intro x; ring,
    sum_add_distrib, sum_sub_distrib, ← mul_sum]
  simp only [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, avg]
  field_simp [hiR.ne']
  ring

private theorem comparison_mean_error_le {f : ℕ → ℝ} {M : ℝ} (N : NormalizedFamily f M)
    (K : ℝ) (hK : 0 ≤ K) (i : ℕ) (hi : 0 < i) :
    |avg i (N.comparison K i) - primeCenter (N.comparison K i) i| ≤
      K * ((Nat.primeCounting i : ℝ) / i) := by
  have hiR : (0 : ℝ) < i := by exact_mod_cast hi
  let P := Nat.primesLE i
  let w := fun p => clip K (N.residual i p)
  have hcomp : N.comparison K i = divisorSum P w := by
    simp [NormalizedFamily.comparison, P, w]
  rw [hcomp]
  have hcenter : primeCenter (divisorSum P w) i = ∑ p ∈ P, w p / (p : ℝ) := by
    unfold primeCenter
    rw [Nat.floor_natCast]
    apply sum_congr rfl
    intro p hp
    rw [divisorSum_prime P w (fun _ hq => Nat.prime_of_mem_primesLE hq) p
      (Nat.prime_of_mem_primesLE hp), ite_eq_left hp]
  rw [hcenter]
  change |(∑ n ∈ Ioc 0 i, divisorSum P w n) / (i : ℝ) - ∑ p ∈ P, w p / (p : ℝ)| ≤ _
  rw [divisorSum_initial_sum, sum_div, ← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ P, |w p * ((i / p : ℕ) : ℝ) / i - w p / (p : ℝ)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ P, K / (i : ℝ) := by
      apply sum_le_sum
      intro p hp
      have hpR : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
      have hlow := Nat.lt_floor_add_one ((i : ℝ) / (p : ℝ))
      rw [Nat.floor_div_natCast, Nat.floor_natCast] at hlow
      have hu : ((i / p : ℕ) : ℝ) ≤ (i : ℝ) / (p : ℝ) := Nat.cast_div_le
      have hr : |((i / p : ℕ) : ℝ) - (i : ℝ) / (p : ℝ)| ≤ 1 :=
        abs_le.2 ⟨by linarith, by linarith⟩
      rw [show w p * ((i / p : ℕ) : ℝ) / i - w p / (p : ℝ) =
        w p * (((i / p : ℕ) : ℝ) - (i : ℝ) / (p : ℝ)) / i by
          field_simp [hiR.ne', hpR.ne'], abs_div, abs_of_pos hiR, abs_mul]
      apply div_le_div_of_nonneg_right _ hiR.le
      exact (mul_le_mul (abs_clip_le hK _) hr (abs_nonneg _) hK).trans_eq (mul_one K)
    _ = _ := by simp [P, Nat.primesLE_card_eq_primeCounting]; ring

private theorem comparison_variance_le {f : ℕ → ℝ} {M : ℝ} (N : NormalizedFamily f M)
    (K : ℝ) (i : ℕ) (hi : 0 < i) :
    N.variance K i ≤ 2 * variance i (obs N K i (N.offset i)) + 2 * N.discrepancy K i +
      (avg i (N.comparison K i) - primeCenter (N.comparison K i) i) ^ 2 := by
  let z := N.comparison K i
  let g := obs N K i (N.offset i)
  let a := N.offset i
  have hpoint (n : ℕ) : (z n - (a + avg i g)) ^ 2 ≤
      2 * (g n - avg i g) ^ 2 + 2 * (g n - (z n - a)) ^ 2 := by
    nlinarith only [sq_nonneg ((g n - avg i g) + (g n - (z n - a)))]
  have hsum := div_le_div_of_nonneg_right
    (sum_le_sum (s := Ioc 0 i) fun n _ => hpoint n) (show (0 : ℝ) ≤ i by positivity)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, add_div, mul_div_assoc, mul_div_assoc] at hsum
  change avg i (fun n => (z n - (a + avg i g)) ^ 2) ≤
    2 * avg i (fun n => (g n - avg i g) ^ 2) + 2 * avg i (fun n => (g n - (z n - a)) ^ 2) at hsum
  have hd : avg i (fun n => (g n - (z n - a)) ^ 2) = N.discrepancy K i := by
    simp [NormalizedFamily.discrepancy, initialMean, g, z, a, obs,
      NormalizedFamily.observable, NormalizedFamily.residual]
  rw [avg_center_sq i hi z, avg_center_sq i hi g, sub_self, zero_pow (by decide : 2 ≠ 0),
    add_zero, hd] at hsum
  have hv : N.variance K i = variance i z + (avg i z - primeCenter z i) ^ 2 := by
    simpa [NormalizedFamily.variance, initialMean, z] using
      avg_center_sq i hi z (primeCenter z i)
  rw [hv]
  linarith only [hsum, sq_nonneg (avg i z - (a + avg i g))]

/-- The normalized clipped observable has a positive initial variance of order `M`. -/
theorem start (f : ℕ → ℝ) (hf : IsAdditive f) (hn : ∀ c, ¬ TruncatedPrimeSummable f c) :
    ∃ c K : ℝ, 0 < c ∧ 1 < K ∧ ∀ᶠ M : ℝ in 𝓝[>] 0,
      0 < M ∧ M < 1 / 4 ∧ ∃ N : NormalizedFamily f M,
      ∀ᶠ i : ℕ in atTop, c * M ≤ variance i (obs N K i (N.offset i)) := by
  obtain ⟨c₀, C₀, hc₀, _, hproj⟩ := Final.projectionInput
  obtain ⟨C, _, hcomp⟩ := clipped_comparison TK.estimate55_elementary
  -- Reserve half the linear term for the eventual variance bound.
  obtain ⟨K, hK, hparam⟩ := choose_constants_eventually (c₀ / 2) C₀ (2 * C) (by positivity)
  refine ⟨c₀ / 8, K, by positivity, hK, ?_⟩
  filter_upwards [hparam] with M hM
  obtain ⟨hpos, hquarter, hfit⟩ := hM
  obtain ⟨N⟩ := Final.normalizationInput f hf hn M hpos
  refine ⟨hpos, hquarter, N, ?_⟩
  let L := c₀ * M - C₀ * K ^ 2 * M ^ 2
  let E := C * (M / K ^ 2 + M ^ 2 * log (2 / M) + K ^ 2 * M ^ 2)
  let δ := c₀ * M / 12
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hgap : 2 * E < L - c₀ * M / 2 := by
    dsimp [L, E]
    convert hfit using 1 <;> ring
  have hbelow : IsBoundedUnder (· ≥ ·) atTop (N.variance K) := by
    refine ⟨0, ?_⟩
    change ∀ᶠ X : ℝ in atTop, 0 ≤ N.variance K X
    exact Eventually.of_forall (fun X => initialMean_square_nonneg _ X)
  have hV : L ≤ liminf (N.variance K) atTop := (hproj f hf K M hK hpos hquarter N).2
  obtain ⟨hEbound, hE⟩ := hcomp f hf K M hK hpos hquarter N
  have hlarge := eventually_lt_of_lt_liminf ((sub_lt_self L hδ).trans_le hV) hbelow
  have hsmall := eventually_lt_of_limsup_lt (hE.trans_lt (lt_add_of_pos_right E (half_pos hδ))) hEbound
  have hnat : Tendsto (fun i : ℕ => (i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hcenter : Tendsto (fun i : ℕ => (K * ((Nat.primeCounting i : ℝ) / i)) ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Nat.floor_natCast, mul_zero, zero_pow (by decide : 2 ≠ 0)] using
      ((primeCounting_ratio_tendsto_zero.comp hnat).const_mul K).pow 2
  filter_upwards [hnat.eventually hlarge, hnat.eventually hsmall,
      hcenter.eventually (eventually_lt_nhds hδ), eventually_gt_atTop (0 : ℕ)]
    with i hVi hEi hci hi
  have hsquare := (pow_le_pow_left₀ (abs_nonneg _) (comparison_mean_error_le N K
    (zero_lt_one.trans hK).le i hi) 2).trans_lt hci
  rw [sq_abs] at hsquare
  have hvar := comparison_variance_le N K i hi
  dsimp only [δ] at hVi hEi hsquare
  linarith only [hVi, hEi, hsquare, hvar, hgap]

end
end Erdos1122.Descent
