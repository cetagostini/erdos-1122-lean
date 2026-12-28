module

public import Erdos1122.RigidityTail
public import Erdos1122.ConcentrationConclusion

/-! # Rigidity from truncated prime summability -/

@[expose] public section

namespace Erdos1122.Rigidity

open Finset Filter Real Topology
open Statements

set_option autoImplicit false
noncomputable section

attribute [local instance] Classical.propDecidable

private def SparseDescents (g : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε → ∃ᶠ X : ℝ in atTop,
    count (fun n => increment g n < -η) ⌊X⌋₊ ≤ ε * X

private theorem descent_count (f : ℕ → ℝ) (η : ℝ) (N : ℕ) :
    count (fun n => increment f n < -η) N =
      ((Finset.filter (fun n => f (n + 1) < f n - η) (Ioc 0 N)).card : ℝ) := by
  unfold count
  congr 2
  apply filter_congr
  intro n _
  dsimp only [increment]
  constructor <;> intro h <;> linarith

private theorem residual_additive (f : ℕ → ℝ) (hf : IsAdditive f) (c : ℝ) :
    IsAdditive (logarithmicResidual f c) := by
  intro a b ha hb hab
  rw [logarithmicResidual, hf a b ha hb hab, Nat.cast_mul,
    log_mul (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne')]
  dsimp only [logarithmicResidual]
  ring

private theorem log_increment_bound (c : ℝ) {n : ℕ} (hn : 0 < n) :
    |increment (fun m => c * log m) n| ≤ |c| / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsR : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlog₀ : 0 ≤ log ((n + 1 : ℕ) : ℝ) - log (n : ℝ) := by
    apply sub_nonneg.2 (log_le_log hnR _)
    exact_mod_cast (Nat.le_succ n)
  have hlog : log ((n + 1 : ℕ) : ℝ) - log (n : ℝ) ≤ 1 / (n : ℝ) := by
    rw [← log_div hsR.ne' hnR.ne', Nat.cast_add, Nat.cast_one]
    have he : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
    simpa only [he] using
      (log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1) / n by positivity))
  have he : increment (fun m => c * log m) n =
      c * (log ((n + 1 : ℕ) : ℝ) - log (n : ℝ)) := by unfold increment; ring
  rw [he, abs_mul, abs_of_nonneg hlog₀, ← mul_one_div]
  exact mul_le_mul_of_nonneg_left hlog (abs_nonneg _)

/-- The logarithmic term cannot affect the lower density of fixed-size descents. -/
private theorem residual_sparse_descents (f : ℕ → ℝ) (c : ℝ) (hf : SparseDescents f) :
    SparseDescents (logarithmicResidual f c) := by
  intro η hη ε hε
  obtain ⟨B, hB⟩ := exists_nat_gt (2 * |c| / η)
  have hF := (hf (η / 2) (by positivity) (ε / 2) (by positivity)).and_eventually
    (eventually_ge_atTop (2 * (B : ℝ) / ε))
  apply hF.mono
  intro X hX
  have hεX := (div_le_iff₀ hε).1 hX.2
  have h₁ := count_le_add_of_imp (N := ⌊X⌋₊)
    (P := fun n => increment (logarithmicResidual f c) n < -η)
    (R := fun n => increment f n < -(η / 2)) (S := fun n => n ≤ B)
    (by
      intro n hn _ hg
      by_cases h : n ≤ B
      · exact Or.inr h
      · left
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn
        have hBn : (B : ℝ) < n := by exact_mod_cast lt_of_not_ge h
        have hb := (div_lt_iff₀ hη).1 (hB.trans hBn)
        have hlog := (log_increment_bound c hn).trans ((div_le_iff₀ hnR).2 (by linarith only [hb] :
          |c| ≤ (η / 2) * n))
        have he : increment (logarithmicResidual f c) n =
            increment f n - increment (fun m => c * log m) n := by
          simp only [increment, logarithmicResidual]
          ring
        linarith only [hg, he, hlog, le_abs_self (increment (fun m => c * log m) n)])
  have h₂ := count_le_of_bound (N := ⌊X⌋₊) (B := B) (fun _ h => h)
  nlinarith only [h₁, h₂, hX.1, hεX]

private theorem increment_split (g : ℕ → ℝ) (y k n : ℕ) :
    increment (model g y k) n + increment (fun m => g m - model g y k m) n = increment g n := by
  unfold increment
  ring

/-- Frequent small descent counts bound the negative part of the periodic model. -/
private theorem model_negative_density_le (g : ℕ → ℝ) (y k : ℕ) {η ε : ℝ}
    (hη : 0 < η) (hε : 0 < ε) (hd : SparseDescents g)
    (ht : ∀ᶠ X : ℝ in atTop,
      count (fun n => η < |increment (fun m => g m - model g y k m) n|) ⌊X⌋₊ ≤ ε * X) :
    periodicDensity (fun n => increment (model g y k) n < -(2 * η)) (modulus y k) ≤ 3 * ε := by
  let P := fun n => increment (model g y k) n < -(2 * η)
  let R := fun n => increment g n < -η
  let T := fun n => η < |increment (fun m => g m - model g y k m) n|
  have hper (n : ℕ) : P (n + modulus y k) ↔ P n := by
    simp only [P, model_increment_periodic]
  have hev := periodicDensity_eventually P (modulus_pos y k) hper ε hε
  obtain ⟨X, hR, hT, hP, hX⟩ := ((hd η hη ε hε).and_eventually
    (ht.and (hev.and (eventually_gt_atTop (0 : ℝ))))).exists
  have hbound := count_le_add_of_imp (P := P) (R := R) (S := T) (N := ⌊X⌋₊)
    (by
      intro n _ _ hp
      by_cases ht : T n
      · exact Or.inr ht
      · left
        have hsmall : |increment (fun m => g m - model g y k m) n| ≤ η := le_of_not_gt ht
        have hupper := (abs_le.1 hsmall).2
        dsimp only [P] at hp
        dsimp only [R]
        linarith only [hp, hupper, increment_split g y k n])
  have hR' : count R ⌊X⌋₊ ≤ ε * X := hR
  have hT' : count T ⌊X⌋₊ ≤ ε * X := hT
  change periodicDensity P (modulus y k) ≤ 3 * ε
  apply le_of_mul_le_mul_left _ hX
  nlinarith only [hP.1, hbound, hR', hT']

/-- On every large scale the count of fixed-size ascents is small. -/
private theorem ascents_eventually_small (g : ℕ → ℝ) (hg : IsAdditive g)
    (hs : TruncatedPrimeSummable g 0) (hd : SparseDescents g) {η ε : ℝ}
    (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, count (fun n => 3 * η < increment g n) ⌊X⌋₊ ≤ ε * X := by
  let δ := ε / 5
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨y, k, ht⟩ := tail_eventually_small g hg hs η δ hη hδ
  have htail := ht y le_rfl k le_rfl
  let P := fun n => 2 * η < increment (model g y k) n
  let R := fun n => 3 * η < increment g n
  let T := fun n => η < |increment (fun m => g m - model g y k m) n|
  have hper (n : ℕ) : P (n + modulus y k) ↔ P n := by simp only [P, model_increment_periodic]
  have hpos : periodicDensity P (modulus y k) ≤ 3 * δ := by
    dsimp only [P]
    rw [model_density_symmetric]
    exact model_negative_density_le g y k hη hδ hd htail
  filter_upwards [htail, periodicDensity_eventually P (modulus_pos y k) hper δ hδ,
    eventually_ge_atTop (0 : ℝ)] with X hT hP hX
  have hbound := count_le_add_of_imp (P := R) (R := P) (S := T) (N := ⌊X⌋₊)
    (by
      intro n _ _ hr
      by_cases ht : T n
      · exact Or.inr ht
      · left
        have hsmall : |increment (fun m => g m - model g y k m) n| ≤ η := le_of_not_gt ht
        have hupper := (abs_le.1 hsmall).2
        dsimp only [P]
        dsimp only [R] at hr
        linarith only [hr, hupper, increment_split g y k n])
  have hT' : count T ⌊X⌋₊ ≤ δ * X := hT
  have hP' := hP.2.trans (mul_le_mul_of_nonneg_left (add_le_add_left hpos δ) hX)
  change count R ⌊X⌋₊ ≤ ε * X
  dsimp only [δ] at hP' hT'
  nlinarith only [hbound, hT', hP']

private theorem vanishes_on_prime_powers (g : ℕ → ℝ) (hg : IsAdditive g)
    (hs : TruncatedPrimeSummable g 0) (hd : SparseDescents g) {p j : ℕ} (hp : p.Prime) (hj : 0 < j) :
    g (p ^ j) = 0 := by
  by_contra hv
  let a := |g (p ^ j)|
  have ha : 0 < a := abs_pos.2 hv
  let b := a / 4
  have hb : 0 < b := by dsimp [b]; positivity
  let κ := ((p : ℝ) - 1) / (2 * (p : ℝ) ^ (j + 1))
  have hκ : 0 < κ := by
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    exact div_pos (by linarith) (by positivity)
  let δ := κ / 10
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨y₀, k₀, ht⟩ := tail_eventually_small g hg hs b δ hb hδ
  let y := max p y₀
  let k := max (j + 1) k₀
  have hpY : p ∈ Nat.primesLE y := Nat.mem_primesLE.2 ⟨le_max_left _ _, hp⟩
  have hjk : j < k := lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_left _ _)
  let P := fun n => a ≤ |increment (model g y k) n|
  let U := fun n => b < increment g n
  let R := fun n => increment g n < -b
  let T := fun n => b < |increment (fun m => g m - model g y k m) n|
  have hP : κ ≤ periodicDensity P (modulus y k) := model_density_lower g hg.map_one hpY hj hjk
  have hper (n : ℕ) : P (n + modulus y k) ↔ P n := by simp only [P, model_increment_periodic]
  have hUpper : ∀ᶠ X : ℝ in atTop, count U ⌊X⌋₊ ≤ δ * X := by
    have he : 3 * (b / 3) = b := by ring
    simpa only [U, he] using (ascents_eventually_small g hg hs hd (η := b / 3) (by positivity) hδ)
  have hTail : ∀ᶠ X : ℝ in atTop, count T ⌊X⌋₊ ≤ δ * X :=
    ht y (le_max_right _ _) k (le_max_right _ _)
  have hLower := periodicDensity_eventually P (modulus_pos y k) hper δ hδ
  obtain ⟨X, hneg, hpos, htX, hlow, hX⟩ := ((hd b hb δ hδ).and_eventually
    (hUpper.and (hTail.and (hLower.and (eventually_gt_atTop (0 : ℝ)))))).exists
  have hcover := count_le_add_of_imp (P := P) (R := fun n => U n ∨ R n) (S := T) (N := ⌊X⌋₊)
    (by
      intro n _ _ hlarge
      by_contra hn
      have hu : increment g n ≤ b := le_of_not_gt (fun h => hn (Or.inl (Or.inl h)))
      have hr : -b ≤ increment g n := le_of_not_gt (fun h => hn (Or.inl (Or.inr h)))
      have ht : |increment (fun m => g m - model g y k m) n| ≤ b := le_of_not_gt (fun h => hn (Or.inr h))
      have hab := abs_sub (increment g n) (increment (fun m => g m - model g y k m) n)
      have he : increment g n - increment (fun m => g m - model g y k m) n =
          increment (model g y k) n := by linarith only [increment_split g y k n]
      rw [he] at hab
      have hg := abs_le.2 ⟨hr, hu⟩
      dsimp only [P] at hlarge
      dsimp only [b] at hg ht
      linarith only [hlarge, hab, hg, ht, ha])
  have hcov' := count_le_add_of_imp (P := fun n => U n ∨ R n) (N := ⌊X⌋₊) (fun _ _ _ h => h)
  have hneg' : count R ⌊X⌋₊ ≤ δ * X := hneg
  have hlow' := (mul_le_mul_of_nonneg_left (sub_le_sub_right hP δ) hX.le).trans hlow.1
  have hκδ : κ ≤ 4 * δ := by
    apply le_of_mul_le_mul_left _ hX
    nlinarith only [hcover, hcov', hneg', hpos, htX, hlow']
  dsimp only [δ] at hκδ
  linarith only [hκδ, hκ]

/-- Lower density zero of descents of each fixed size suffices for rigidity. -/
theorem rigidity_of_summable (f : ℕ → ℝ) (hf : Statements.IsAdditive f) (c : ℝ)
    (hs : Statements.TruncatedPrimeSummable f c)
    (hdesc : ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε →
      ∃ᶠ X : ℝ in Filter.atTop, ((Finset.filter (fun n => f (n + 1) < f n - η) (Finset.Ioc 0 ⌊X⌋₊)).card : ℝ) ≤ ε * X) :
    ∀ n : ℕ, 0 < n → f n = c * Real.log n := by
  let g := logarithmicResidual f c
  have hg : IsAdditive g := residual_additive f hf c
  have hs₀ : TruncatedPrimeSummable g 0 := by
    simpa only [g, TruncatedPrimeSummable, zero_mul, sub_zero, logarithmicResidual] using hs
  have hdf : SparseDescents f := by
    intro η hη ε hε
    simpa only [descent_count] using hdesc η hη ε hε
  have hd := residual_sparse_descents f c hdf
  intro n hn
  have hzero : g n = 0 := by
    rw [hg.factorization_sum n hn]
    apply sum_eq_zero
    intro p hp
    obtain ⟨hp', hpn, _⟩ := Nat.mem_primeFactors.1 hp
    have hj : 0 < n.factorization p := (hp'.pow_dvd_iff_le_factorization (k := 1) hn.ne').1
      (by simpa only [pow_one] using hpn)
    exact vanishes_on_prime_powers g hg hs₀ hd hp' hj
  exact sub_eq_zero.1 hzero

/-- Density zero of descents gives in addition a nonnegative coefficient. -/
theorem logarithmic_of_summable (f : ℕ → ℝ) (hf : IsAdditive f) (c : ℝ)
    (hs : TruncatedPrimeSummable f c)
    (hdec : Tendsto (fun X : ℝ => (decreaseCount f X : ℝ) / X) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, 0 < n → f n = c * log n := by
  have hlog := rigidity_of_summable f hf c hs (by
    intro η hη ε hε
    apply Eventually.frequently
    filter_upwards [hdec.eventually (eventually_lt_nhds hε), eventually_gt_atTop (0 : ℝ)]
      with X hX hX₀
    apply le_trans _ ((div_lt_iff₀ hX₀).1 hX).le
    apply Nat.cast_le.2 (card_le_card ?_)
    intro n hn
    simp only [mem_filter] at hn ⊢
    exact ⟨hn.1, by linarith only [hn.2, hη]⟩)
  exact ⟨c, logarithmic_coefficient_nonnegative f c hlog hdec, hlog⟩

end

end Erdos1122.Rigidity
