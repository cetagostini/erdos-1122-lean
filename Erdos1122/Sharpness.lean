module

public import Erdos1122.TheoremA
public import Erdos1122.SpectralErrors

/-! # Sharpness of the density and descent-size hypotheses -/

@[expose] public section

namespace Erdos1122.Sharpness

open Finset Filter Topology Statements

set_option autoImplicit false
noncomputable section

/-- The logarithm with a constant added at the multiples of `p`. -/
def logPlusIndicator (p : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  Real.log n + if p ∣ n then t else 0

theorem logPlusIndicator_additive {p : ℕ} (hp : p.Prime) (t : ℝ) :
    IsAdditive (logPlusIndicator p t) := by
  intro a b ha hb hab
  unfold logPlusIndicator
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne')]
  simp only [hp.dvd_mul]
  by_cases hpa : p ∣ a
  · have hpb : ¬ p ∣ b := by
      intro hpb
      have hd := Nat.dvd_gcd hpa hpb
      rw [hab.gcd_eq_one] at hd
      exact hp.ne_one (Nat.dvd_one.mp hd)
    simp [hpa, hpb]
    ring
  · simp [hpa, add_assoc]

theorem logPlusIndicator_truncatedPrimeSummable {p : ℕ} (hp : p.Prime) (t : ℝ) :
    TruncatedPrimeSummable (logPlusIndicator p t) 1 := by
  unfold TruncatedPrimeSummable
  refine summable_of_ne_finset_zero (s := {⟨p, hp⟩}) ?_
  intro q hq
  have hne : p ≠ q.val := by
    intro h
    apply hq
    exact mem_singleton.2 (Subtype.ext h.symm)
  simp [logPlusIndicator, Nat.prime_dvd_prime_iff_eq hp q.property, hne]

theorem logPlusIndicator_not_logarithmic {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : t ≠ 0) :
    ¬ (∃ c : ℝ, ∀ n : ℕ, 0 < n → logPlusIndicator p t n = c * Real.log n) := by
  rintro ⟨c, hlog⟩
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h₁ := hlog p hp.pos
  have h₂ := hlog (p * p) (Nat.mul_pos hp.pos hp.pos)
  rw [logPlusIndicator, ite_eq_left (dvd_refl p)] at h₁
  rw [logPlusIndicator, ite_eq_left (dvd_mul_right p p), Nat.cast_mul,
    Real.log_mul hpR.ne' hpR.ne'] at h₂
  apply ht
  linear_combination 2 * h₁ - h₂

private theorem log_succ_sub (n : ℕ) (hn : 0 < n) :
    Real.log ((n + 1 : ℕ) : ℝ) - Real.log n = Real.log (1 + 1 / (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.log_div (by positivity) hnR.ne', Nat.cast_add, Nat.cast_one, add_div, div_self hnR.ne']

private theorem log_lt_one_div {p : ℕ} (hp : 0 < p) :
    Real.log (1 + 1 / (p : ℝ)) < 1 / (p : ℝ) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have h : (0 : ℝ) < 1 / p := one_div_pos.2 hpR
  have hlog := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + 1 / (p : ℝ))
    (by linarith : 1 + 1 / (p : ℝ) ≠ 1)
  linarith

theorem logPlusIndicator_descent_iff {p : ℕ} (hp : p.Prime) {t : ℝ}
    (ht : Real.log (1 + 1 / (p : ℝ)) < t) {n : ℕ} (hn : 0 < n) :
    logPlusIndicator p t (n + 1) < logPlusIndicator p t n ↔ p ∣ n := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ht₀ : 0 < t := (Real.log_pos (lt_add_of_pos_right _ (one_div_pos.2 hpR))).trans ht
  unfold logPlusIndicator
  by_cases hpn : p ∣ n
  · have hpns : ¬ p ∣ n + 1 := by
      intro hd
      exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_iff_right hpn).2 hd))
    simp only [hpn, hpns, ite_true, ite_false, add_zero, iff_true]
    have hle : (p : ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd hn hpn
    have hlog := Real.log_le_log (by positivity : 0 < 1 + 1 / (n : ℝ))
      (add_le_add (le_refl 1) (one_div_le_one_div_of_le hpR hle))
    have hstep := (log_succ_sub n hn).trans_le hlog
    linarith
  · simp only [hpn, ite_false, add_zero, iff_false, not_lt]
    have hlog : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log hnR (by exact_mod_cast Nat.le_succ n)
    exact hlog.trans (le_add_of_nonneg_right (by split_ifs <;> positivity))

theorem logPlusIndicator_decreaseCount {p : ℕ} (hp : p.Prime) {t : ℝ}
    (ht : Real.log (1 + 1 / (p : ℝ)) < t) (X : ℝ) :
    decreaseCount (logPlusIndicator p t) X = ⌊X⌋₊ / p := by
  unfold decreaseCount
  rw [show (Ioc 0 ⌊X⌋₊).filter (fun n => logPlusIndicator p t (n + 1) < logPlusIndicator p t n) =
      (Ioc 0 ⌊X⌋₊).filter (fun n => p ∣ n) from
        filter_congr fun n hn => logPlusIndicator_descent_iff hp ht (mem_Ioc.1 hn).1]
  exact Nat.Ioc_filter_dvd_card_eq_div _ _

theorem logPlusIndicator_descentDensity {p : ℕ} (hp : p.Prime) {t : ℝ}
    (ht : Real.log (1 + 1 / (p : ℝ)) < t) :
    Tendsto (fun X : ℝ => (decreaseCount (logPlusIndicator p t) X : ℝ) / X) atTop (𝓝 (1 / (p : ℝ))) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hdiv : Tendsto (fun X : ℝ => X / (p : ℝ)) atTop atTop := tendsto_id.atTop_div_const hpR
  apply ((Spectral.floorRatio_tendsto_one.comp hdiv).div_const (p : ℝ)).congr
  intro X
  change (⌊X / (p : ℝ)⌋₊ : ℝ) / (X / (p : ℝ)) / p = _
  rw [Nat.floor_div_natCast, logPlusIndicator_decreaseCount hp ht, div_div,
    div_mul_cancel₀ _ hpR.ne']

theorem logPlusIndicator_bigDescentCount_eq_zero (p : ℕ) {t δ : ℝ} (ht : 0 ≤ t) (hδ : t ≤ δ) (X : ℝ) :
    TheoremA.bigDescentCount (logPlusIndicator p t) δ X = 0 := by
  unfold TheoremA.bigDescentCount
  apply card_eq_zero.2
  apply filter_eq_empty_iff.2
  intro n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
  have hlog : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log hnR (by exact_mod_cast Nat.le_succ n)
  have h₁ : logPlusIndicator p t n ≤ Real.log n + t := by
    unfold logPlusIndicator
    exact add_le_add (le_refl _) (by split_ifs; exacts [le_rfl, ht])
  have h₂ : Real.log ((n + 1 : ℕ) : ℝ) ≤ logPlusIndicator p t (n + 1) := by
    unfold logPlusIndicator
    exact le_add_of_nonneg_right (by split_ifs <;> positivity)
  linarith

/-- The non-logarithmic summable regime has examples with any prescribed positive upper bound
on the descent density. -/
theorem caseTwo_density_arbitrarily_small : ∀ ε : ℝ, 0 < ε →
    ∃ f : ℕ → ℝ, IsAdditive f ∧ (∃ c, TruncatedPrimeSummable f c) ∧
      ¬ (∃ c : ℝ, ∀ n : ℕ, 0 < n → f n = c * Real.log n) ∧
      ∃ d : ℝ, 0 < d ∧ d ≤ ε ∧
        Tendsto (fun X : ℝ => (decreaseCount f X : ℝ) / X) atTop (𝓝 d) := by
  intro ε hε
  obtain ⟨p, hbound, hp⟩ := Nat.exists_infinite_primes ⌈1 / ε⌉₊
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpos : (0 : ℝ) < 1 / p := one_div_pos.2 hpR
  have hεp : 1 / ε ≤ (p : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hbound)
  have hle : (1 : ℝ) / p ≤ ε := (div_le_iff₀ hpR).2 (by
    simpa only [mul_comm] using (div_le_iff₀ hε).1 hεp)
  exact ⟨logPlusIndicator p (1 / (p : ℝ)), logPlusIndicator_additive hp _,
    ⟨1, logPlusIndicator_truncatedPrimeSummable hp _⟩,
    logPlusIndicator_not_logarithmic hp hpos.ne', 1 / (p : ℝ), hpos, hle,
    logPlusIndicator_descentDensity hp (log_lt_one_div hp.pos)⟩

/-- Requiring sparsity only for thresholds `δ ≥ 1/2` misses an additive function
whose descent density is `1/2`. -/
theorem every_delta_needed :
    ∃ f : ℕ → ℝ, IsAdditive f ∧
      ¬ (∃ c : ℝ, ∀ n : ℕ, 0 < n → f n = c * Real.log n) ∧
      (∀ δ : ℝ, 1 / 2 ≤ δ → ∀ X : ℝ, TheoremA.bigDescentCount f δ X = 0) ∧
      Tendsto (fun X : ℝ => (decreaseCount f X : ℝ) / X) atTop (𝓝 (1 / 2)) := by
  refine ⟨logPlusIndicator 2 (1 / 2), logPlusIndicator_additive Nat.prime_two _,
    logPlusIndicator_not_logarithmic Nat.prime_two (by norm_num),
    fun δ hδ X => logPlusIndicator_bigDescentCount_eq_zero 2 (by norm_num) hδ X, ?_⟩
  exact logPlusIndicator_descentDensity Nat.prime_two (log_lt_one_div (by decide))

end

end Erdos1122.Sharpness
