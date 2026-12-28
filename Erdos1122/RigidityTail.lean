module

public import Erdos1122.RigidityLocal
public import Erdos1122.AdditiveExpansion
public import Erdos1122.StrongFourthMoment

/-! # The discarded part of the local model has few large increments -/

@[expose] public section

namespace Erdos1122.Rigidity

open Finset Filter Topology
open Statements

set_option autoImplicit false
noncomputable section

attribute [local instance] Classical.propDecidable

private def primeWeight (g : ℕ → ℝ) (p : ℕ) : ℝ := min (g p ^ 2) 1 / (p : ℝ)

private theorem primeWeight_nonneg (g : ℕ → ℝ) (p : ℕ) : 0 ≤ primeWeight g p :=
  div_nonneg (le_min (sq_nonneg _) zero_le_one) (Nat.cast_nonneg _)

private theorem primeWeight_small {g : ℕ → ℝ} {p : ℕ} (h : |g p| ≤ 1) :
    primeWeight g p = |g p| ^ 2 / (p : ℝ) := by
  have h₂ : |g p| ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [primeWeight, ← sq_abs, min_eq_left h₂]

private theorem primeWeight_large {g : ℕ → ℝ} {p : ℕ} (h : 1 < |g p|) :
    primeWeight g p = 1 / (p : ℝ) := by
  have h₂ : 1 ≤ g p ^ 2 := by
    simpa only [one_pow, sq_abs] using pow_le_pow_left₀ zero_le_one h.le 2
  rw [primeWeight, min_eq_right h₂]

private theorem finite_prime_tail (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hs : Summable (fun p : Nat.Primes => w p.val)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y₀ : ℕ, ∀ y ≥ y₀, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ y < p) →
      (∑ p ∈ P, w p) ≤ δ := by
  have ht := tendsto_tsum_compl_atTop_zero (fun p : Nat.Primes => w p.val)
  obtain ⟨F, hF⟩ := (ht.eventually (eventually_lt_nhds hδ)).exists
  refine ⟨F.sup Subtype.val, ?_⟩
  intro y hy P hP
  let e (p : P) : {q : Nat.Primes // q ∉ F} := ⟨⟨p.val, (hP p.val p.property).1⟩, by
    intro hp
    have hl : p.val ≤ F.sup Subtype.val := le_sup (f := Subtype.val) hp
    exact (not_le_of_gt (hP p.val p.property).2) (hl.trans hy)⟩
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun q => q.val.val) h)
  have hs' := hs.comp_injective (Subtype.val_injective : Function.Injective
    (fun p : {q : Nat.Primes // q ∉ F} => p.val))
  calc
    (∑ p ∈ P, w p) = ∑ p ∈ P.attach, w p.val := (sum_attach P w).symm
    _ = ∑ p ∈ P.attach.image e, w p.val.val :=
      (sum_image (s := P.attach) (f := fun p : {q : Nat.Primes // q ∉ F} => w p.val.val) he.injOn).symm
    _ ≤ ∑' p : {q : Nat.Primes // q ∉ F}, w p.val.val :=
      hs'.sum_le_tsum _ (fun p _ => hw p.val.val)
    _ ≤ δ := hF.le

private theorem small_prime_powers {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ y : ℕ, (∑ p ∈ Nat.primesLE y, 1 / (p : ℝ) ^ k) ≤ δ := by
  let S := ∑' p : ℕ, 1 / (p : ℝ) ^ 2
  have hS : Summable (fun p : ℕ => 1 / (p : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.2 (by decide : 1 < 2)
  have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * S) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
        (by norm_num)).mul_const S
  obtain ⟨K, hK⟩ := eventually_atTop.1 (ht.eventually (eventually_lt_nhds hδ))
  refine ⟨K + 2, ?_⟩
  intro k hk y
  have hk₂ : 2 ≤ k := by omega
  calc
    (∑ p ∈ Nat.primesLE y, 1 / (p : ℝ) ^ k) ≤
        ∑ p ∈ Nat.primesLE y, (1 / 2 : ℝ) ^ (k - 2) * (1 / (p : ℝ) ^ 2) := by
      apply sum_le_sum
      intro p hp
      have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
      have hb : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp₂
      have he : 1 / (p : ℝ) ^ k = (1 / (p : ℝ)) ^ (k - 2) * (1 / (p : ℝ) ^ 2) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk₂]
        rw [pow_add, one_div_pow, div_mul_div_comm, one_mul]
      rw [he]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb _) (by positivity)
    _ ≤ (1 / 2 : ℝ) ^ (k - 2) * S := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hS.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)
    _ ≤ δ := (hK (k - 2) (by omega)).le

private def tailCoeff (g : ℕ → ℝ) (y p : ℕ) : ℝ := if y < p ∧ |g p| ≤ 1 then g p else 0

private def tailModel (g : ℕ → ℝ) (y n : ℕ) : ℝ := ∑ p ∈ n.primeFactors, tailCoeff g y p

private theorem tailModel_prime (g : ℕ → ℝ) (y : ℕ) {p : ℕ} (hp : p.Prime) :
    tailModel g y p = tailCoeff g y p := by rw [tailModel, hp.primeFactors, sum_singleton]

private theorem tailModel_stronglyAdditive (g : ℕ → ℝ) (y : ℕ) :
    IsStronglyAdditive (tailModel g y) := by
  intro n _
  apply sum_congr rfl
  intro p hp
  exact (tailModel_prime g y (Nat.mem_primeFactors.1 hp).1).symm

private def badSmall (y k n : ℕ) : Prop := ∃ p ∈ Nat.primesLE y, p ^ k ∣ n

private def badSquare (y n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ y < p ∧ p ^ 2 ∣ n

private def badLarge (g : ℕ → ℝ) (y n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ y < p ∧ 1 < |g p| ∧ p ∣ n

private theorem model_remainder (g : ℕ → ℝ) (hg : IsAdditive g) {y k n : ℕ} (hn : 0 < n)
    (hsmall : ¬ badSmall y k n) (hsq : ¬ badSquare y n) (hlarge : ¬ badLarge g y n) :
    g n - model g y k n = tailModel g y n := by
  have hsets : (Nat.primesLE y).filter (fun p => p ∣ n) =
      n.primeFactors.filter (fun p => p ≤ y) := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    have hn0 : n ≠ 0 := hn.ne'
    tauto
  have hG : model g y k n = ∑ p ∈ n.primeFactors, if p ≤ y then g (p ^ n.factorization p) else 0 := by
    rw [← sum_filter, ← hsets, sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases hd : p ∣ n
    · rw [localValue, ite_eq_right (fun hk => hsmall ⟨p, hp, hk⟩), ite_eq_left hd]
    · simp [localValue, Nat.factorization_eq_zero_of_not_dvd hd, hg.map_one, hd]
  rw [hg.factorization_sum n hn, hG, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  by_cases hy : p ≤ y
  · simp [tailCoeff, hy, not_lt_of_ge hy]
  · have hy' := lt_of_not_ge hy
    obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.1 hp
    have hval : n.factorization p = 1 := by
      have hl := (hp'.pow_dvd_iff_le_factorization (k := 1) hn.ne').1 (by simpa only [pow_one] using hd)
      have hu := (not_congr (hp'.pow_dvd_iff_le_factorization (k := 2) hn.ne')).1
        (fun hd₂ => hsq ⟨p, hp', hy', hd₂⟩)
      omega
    have ha : |g p| ≤ 1 := le_of_not_gt (fun hl => hlarge ⟨p, hp', hy', hl, hd⟩)
    simp [tailCoeff, hy, hy', hval, ha]

private theorem count_divisor_union_bound (P : Finset ℕ) (d : ℕ → ℕ) (N : ℕ) :
    count (fun n => ∃ p ∈ P, d p ∣ n) N ≤ (N : ℝ) * ∑ p ∈ P, 1 / (d p : ℝ) := by
  refine le_trans ?_ (finite_divisor_union_bound P d N)
  unfold count
  apply Nat.cast_le.2 (card_le_card ?_)
  intro n hn
  simp only [mem_filter] at hn ⊢
  exact hn

private theorem count_badSquare (y N : ℕ) :
    count (badSquare y) N ≤ (N : ℝ) * ∑ p ∈ (Nat.primesLE N).filter (fun p => y < p),
      1 / (p : ℝ) ^ 2 := by
  let P := (Nat.primesLE N).filter (fun p => y < p)
  have hl := count_le_of_imp (P := badSquare y) (R := fun n => ∃ p ∈ P, p ^ 2 ∣ n) (N := N)
    (by
      intro n hn hnN h
      obtain ⟨p, hp, hy, hd⟩ := h
      have hpn := Nat.le_of_dvd hn ((Nat.pow_dvd_pow p (by decide : 1 ≤ 2)).trans hd)
      rw [pow_one] at hpn
      exact ⟨p, mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨hpn.trans hnN, hp⟩, hy⟩, hd⟩)
  have hdiv := count_divisor_union_bound P (fun p : ℕ => p ^ 2) N
  simp only [Nat.cast_pow] at hdiv
  exact hl.trans hdiv

private theorem count_badLarge (g : ℕ → ℝ) (y N : ℕ) :
    count (badLarge g y) N ≤ (N : ℝ) * ∑ p ∈ (Nat.primesLE N).filter (fun p => y < p ∧ 1 < |g p|),
      primeWeight g p := by
  let P := (Nat.primesLE N).filter (fun p => y < p ∧ 1 < |g p|)
  have hl := count_le_of_imp (P := badLarge g y) (R := fun n => ∃ p ∈ P, p ∣ n) (N := N)
    (by
      intro n hn hnN h
      obtain ⟨p, hp, hy, hg, hd⟩ := h
      exact ⟨p, mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨(Nat.le_of_dvd hn hd).trans hnN, hp⟩, hy, hg⟩, hd⟩)
  apply hl.trans
  apply (count_divisor_union_bound P id N).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro p hp
  rw [primeWeight_large (mem_filter.1 hp).2.2, id_eq]

private theorem fourth_markov (z : ℕ → ℝ) {a X : ℝ} (ha : 0 < a) (hX : 0 < X) :
    count (fun n => a < |z n|) ⌊X⌋₊ ≤ X * initialMean (fun n => z n ^ 4) X / a ^ 4 := by
  let P : ℕ → Prop := fun n => a < |z n|
  let U := (Ioc 0 ⌊X⌋₊).filter P
  have he : X * initialMean (fun n => z n ^ 4) X = ∑ n ∈ Ioc 0 ⌊X⌋₊, z n ^ 4 := by
    unfold initialMean
    field_simp
  rw [he]
  apply (le_div_iff₀ (pow_pos ha _)).2
  calc
    count P ⌊X⌋₊ * a ^ 4 = ∑ _n ∈ U, a ^ 4 := by rw [sum_const, nsmul_eq_mul]; rfl
    _ ≤ ∑ n ∈ U, z n ^ 4 := by
      apply sum_le_sum
      intro n hn
      have hh := pow_le_pow_left₀ ha.le (mem_filter.1 hn).2.le 4
      simpa only [show ∀ x : ℝ, |x| ^ 4 = x ^ 4 by
        intro x; rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]] using hh
    _ ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, z n ^ 4 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

/-- The probability of a large discarded increment can be made arbitrarily small. -/
theorem tail_eventually_small (g : ℕ → ℝ) (hg : IsAdditive g) (hs : TruncatedPrimeSummable g 0)
    (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ y₀ k₀ : ℕ, ∀ y ≥ y₀, ∀ k ≥ k₀, ∀ᶠ X : ℝ in atTop,
      count (fun n => η < |increment (fun m => g m - model g y k m) n|) ⌊X⌋₊ ≤ ε * X := by
  obtain ⟨C, hC, hmoment⟩ := stronglyAdditive_fourth_moment_mass_direct
  let a := η / 2
  have ha : 0 < a := by dsimp [a]; positivity
  let δ := min 1 (min (ε / 24) (ε * a ^ 4 / (16 * C)))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε / 24 := (min_le_right _ _).trans (min_le_left _ _)
  have hδC : δ ≤ ε * a ^ 4 / (16 * C) := (min_le_right _ _).trans (min_le_right _ _)
  have hδsq : δ ^ 2 ≤ δ := by nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hδ₁)]
  let w := fun p : ℕ => 1 / (p : ℝ) ^ 2 + primeWeight g p
  have hw (p : ℕ) : 0 ≤ w p := add_nonneg (by positivity) (primeWeight_nonneg g p)
  have hs' : Summable (fun p : Nat.Primes => primeWeight g p.val) := by
    simpa only [TruncatedPrimeSummable, zero_mul, sub_zero, primeWeight, Nat.Primes] using hs
  have hs₂ : Summable (fun p : Nat.Primes => 1 / (p.val : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.2 (by decide : 1 < 2)).comp_injective Subtype.val_injective
  obtain ⟨y₀, htail⟩ := finite_prime_tail w hw (hs₂.add hs') hδ
  obtain ⟨k₀, hsmall⟩ := small_prime_powers hδ
  refine ⟨y₀, k₀, ?_⟩
  intro y hy k hk
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  let Y := X + 1
  let N := ⌊Y⌋₊
  have hY : 2 ≤ Y := by dsimp [Y]; linarith
  have hY0 : 0 < Y := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hN : N = ⌊X⌋₊ + 1 := by
    simpa only [Nat.cast_one] using Nat.floor_add_natCast hX0 1
  have hNY : (N : ℝ) ≤ Y := Nat.floor_le hY0.le
  have hPN (p : ℕ) (hp : p ∈ (Nat.primesLE N).filter (fun p => y < p)) : p.Prime ∧ y < p :=
    ⟨Nat.prime_of_mem_primesLE (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩
  have htail' : (∑ p ∈ (Nat.primesLE N).filter (fun p => y < p), w p) ≤ δ := htail y hy _ hPN
  have hctSmall : count (badSmall y k) N ≤ Y * δ := by
    have h := count_divisor_union_bound (Nat.primesLE y) (fun p : ℕ => p ^ k) N
    simp only [Nat.cast_pow] at h
    change count (fun n => ∃ p ∈ Nat.primesLE y, p ^ k ∣ n) N ≤ _
    exact h.trans (mul_le_mul hNY (hsmall k hk y) (sum_nonneg (fun _ _ => by positivity)) hY0.le)
  have hctSquare : count (badSquare y) N ≤ Y * δ := by
    apply (count_badSquare y N).trans
    apply mul_le_mul hNY _ (sum_nonneg (fun _ _ => by positivity)) hY0.le
    exact (sum_le_sum (fun p _ => le_add_of_nonneg_right (primeWeight_nonneg g p))).trans htail'
  have hctLarge : count (badLarge g y) N ≤ Y * δ := by
    apply (count_badLarge g y N).trans
    apply mul_le_mul hNY _ (sum_nonneg (fun _ _ => primeWeight_nonneg g _)) hY0.le
    have hin : (Nat.primesLE N).filter (fun p => y < p ∧ 1 < |g p|) ⊆
        (Nat.primesLE N).filter (fun p => y < p) := by
      intro p hp
      exact mem_filter.2 ⟨(mem_filter.1 hp).1, (mem_filter.1 hp).2.1⟩
    have hlo := sum_le_sum_of_subset_of_nonneg (f := primeWeight g) hin
      (fun _ _ _ => primeWeight_nonneg g _)
    have hweight : (∑ p ∈ (Nat.primesLE N).filter (fun p => y < p), primeWeight g p) ≤
        ∑ p ∈ (Nat.primesLE N).filter (fun p => y < p), w p := by
      apply sum_le_sum
      intro p _
      exact le_add_of_nonneg_left (show 0 ≤ 1 / (p : ℝ) ^ 2 by positivity)
    exact hlo.trans (hweight.trans htail')
  let h := tailModel g y
  have hcoeff (p : ℕ) (hp : p ∈ Nat.primesLE N) : |h p| ≤ 1 := by
    dsimp only [h]
    rw [tailModel_prime g y (Nat.prime_of_mem_primesLE hp), tailCoeff]
    split_ifs with h
    · exact h.2
    · simp
  have hmass : primeMoment h Y 2 ≤ δ := by
    apply le_trans _ htail'
    unfold primeMoment
    change (∑ p ∈ Nat.primesLE N, |h p| ^ 2 / (p : ℝ)) ≤ _
    rw [sum_filter]
    apply sum_le_sum
    intro p hp
    dsimp only [h]
    rw [tailModel_prime g y (Nat.prime_of_mem_primesLE hp), tailCoeff]
    by_cases hcut : y < p
    · rw [ite_eq_left hcut]
      by_cases hp' : |g p| ≤ 1
      · rw [ite_eq_left ⟨hcut, hp'⟩, ← primeWeight_small hp']
        exact le_add_of_nonneg_left (by positivity)
      · rw [ite_eq_right (fun ht => hp' ht.2)]
        simp only [abs_zero, zero_pow (by decide : 2 ≠ 0), zero_div]
        exact hw p
    · rw [ite_eq_right hcut, ite_eq_right (fun ht => hcut ht.1)]
      simp
  have h₄ := (primeMoment_fourth_le h Y 1 hcoeff).trans
    (show (1 : ℝ) ^ 2 * primeMoment h Y 2 ≤ δ by simpa only [one_pow, one_mul] using hmass)
  have h₂ := pow_le_pow_left₀ (primeMoment_nonneg h Y 2) hmass 2
  have hbudget : C * (δ ^ 2 + δ) ≤ (ε / 8) * a ^ 4 := calc
    _ ≤ 2 * C * δ := by nlinarith only [mul_le_mul_of_nonneg_left hδsq hC.le]
    _ ≤ 2 * C * (ε * a ^ 4 / (16 * C)) := mul_le_mul_of_nonneg_left hδC (by positivity)
    _ = _ := by field_simp; ring
  let z := fun n => h n - primeCenter h Y
  have hm : initialMean (fun n => z n ^ 4) Y ≤ (ε / 8) * a ^ 4 :=
    (hmoment h (tailModel_stronglyAdditive g y) Y hY).trans
      ((mul_le_mul_of_nonneg_left (add_le_add h₂ h₄) hC.le).trans hbudget)
  have hctMarkov : count (fun n => a < |z n|) N ≤ Y * (ε / 8) := by
    apply (fourth_markov z ha hY0).trans
    apply (div_le_iff₀ (pow_pos ha _)).2
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hm hY0.le
  let B : ℕ → Prop := fun n => badSmall y k n ∨ badSquare y n ∨ badLarge g y n ∨ a < |z n|
  have hB : count B N ≤ Y * (ε / 4) := by
    have h₁ := count_le_add_of_imp (P := B) (N := N) (fun _ _ _ h => h)
    have h₂ := count_le_add_of_imp (N := N)
      (P := fun n => badSquare y n ∨ badLarge g y n ∨ a < |z n|) (fun _ _ _ h => h)
    have h₃ := count_le_add_of_imp (N := N) (P := fun n => badLarge g y n ∨ a < |z n|)
      (fun _ _ _ h => h)
    have hYδ := mul_le_mul_of_nonneg_left hδε hY0.le
    nlinarith only [h₁, h₂, h₃, hctSmall, hctSquare, hctLarge, hctMarkov, hYδ]
  have hR (n : ℕ) (hn : 0 < n) (hB : ¬ B n) : g n - model g y k n = h n :=
    model_remainder g hg hn (fun h => hB (Or.inl h)) (fun h => hB (Or.inr (Or.inl h)))
      (fun h => hB (Or.inr (Or.inr (Or.inl h))))
  have himp : count (fun n => η < |increment (fun m => g m - model g y k m) n|) ⌊X⌋₊ ≤
      count (fun n => B n ∨ B (n + 1)) ⌊X⌋₊ := by
    apply count_le_of_imp
    intro n hn _ hinc
    by_contra hb
    have hbn : ¬ B n := fun h => hb (Or.inl h)
    have hbs : ¬ B (n + 1) := fun h => hb (Or.inr h)
    have hzn : |z n| ≤ a := le_of_not_gt (fun h => hbn (Or.inr (Or.inr (Or.inr h))))
    have hzs : |z (n + 1)| ≤ a := le_of_not_gt (fun h => hbs (Or.inr (Or.inr (Or.inr h))))
    have htri := abs_sub (z (n + 1)) (z n)
    have he : z (n + 1) - z n = h (n + 1) - h n := by dsimp only [z]; ring
    rw [he] at htri
    simp only [increment, hR n hn hbn, hR (n + 1) (Nat.succ_pos _) hbs] at hinc
    dsimp only [a] at hzn hzs
    linarith only [hinc, htri, hzn, hzs]
  refine himp.trans ((count_shift_le B _).trans ?_)
  rw [← hN]
  have hYX : Y ≤ 2 * X := by dsimp [Y]; linarith
  have hm := mul_le_mul_of_nonneg_right hYX (show 0 ≤ ε / 4 by positivity)
  nlinarith only [hB, hm]

end

end Erdos1122.Rigidity
