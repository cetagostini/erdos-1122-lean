module

public import Erdos1122.RigidityCounting
public import Mathlib.Data.Nat.ModEq

/-! # The periodic local model and its two reflections -/

@[expose] public section

namespace Erdos1122.Rigidity

open Finset

set_option autoImplicit false
noncomputable section

attribute [local instance] Classical.propDecidable

def increment (g : ℕ → ℝ) (n : ℕ) : ℝ := g (n + 1) - g n

def localValue (g : ℕ → ℝ) (p k n : ℕ) : ℝ :=
  if p ^ k ∣ n then 0 else g (p ^ n.factorization p)

def model (g : ℕ → ℝ) (y k n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE y, localValue g p k n

def modulus (y k : ℕ) : ℕ := ∏ p ∈ Nat.primesLE y, p ^ k

theorem modulus_pos (y k : ℕ) : 0 < modulus y k := by
  apply prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primesLE hp).pos _

theorem pow_dvd_modulus {y k p : ℕ} (hp : p ∈ Nat.primesLE y) : p ^ k ∣ modulus y k :=
  dvd_prod_of_mem (fun p => p ^ k) hp

private theorem localValue_congr (g : ℕ → ℝ) {p k n m : ℕ} (hp : p.Prime)
    (h : ∀ j ≤ k, p ^ j ∣ n ↔ p ^ j ∣ m) : localValue g p k n = localValue g p k m := by
  by_cases hk : p ^ k ∣ n
  · simp only [localValue, ite_eq_left hk, ite_eq_left ((h k le_rfl).1 hk)]
  · have hm : ¬ p ^ k ∣ m := fun hm => hk ((h k le_rfl).2 hm)
    have hn0 : n ≠ 0 := fun hn => hk (hn ▸ dvd_zero _)
    have hm0 : m ≠ 0 := fun hz => hm (hz ▸ dvd_zero _)
    have hnk := (not_congr (hp.pow_dvd_iff_le_factorization (k := k) hn0)).1 hk
    have hmk := (not_congr (hp.pow_dvd_iff_le_factorization (k := k) hm0)).1 hm
    have he : n.factorization p = m.factorization p := by
      apply le_antisymm
      · exact (hp.pow_dvd_iff_le_factorization hm0).1
          ((h _ (le_of_lt (lt_of_not_ge hnk))).1 (Nat.ordProj_dvd n p))
      · exact (hp.pow_dvd_iff_le_factorization hn0).1
          ((h _ (le_of_lt (lt_of_not_ge hmk))).2 (Nat.ordProj_dvd m p))
    simp only [localValue, ite_eq_right hk, ite_eq_right hm, he]

theorem localValue_modEq (g : ℕ → ℝ) {p k n m : ℕ} (hp : p.Prime)
    (h : n ≡ m [MOD p ^ k]) : localValue g p k n = localValue g p k m :=
  localValue_congr g hp fun _ hj => h.dvd_iff (Nat.pow_dvd_pow p hj)

private theorem localValue_reflect (g : ℕ → ℝ) {p k n m : ℕ} (hp : p.Prime)
    (h : p ^ k ∣ n + m) : localValue g p k n = localValue g p k m := by
  apply localValue_congr g hp
  intro j hj
  have hd := (Nat.pow_dvd_pow p hj).trans h
  exact ⟨fun hn => (Nat.dvd_add_iff_right hn).2 hd,
    fun hm => (Nat.dvd_add_iff_left hm).2 hd⟩

private theorem localValue_of_exact (g : ℕ → ℝ) {p j k n : ℕ} (hp : p.Prime) (hjk : j < k)
    (h : p ^ j ∣ n) (hnext : ¬ p ^ (j + 1) ∣ n) : localValue g p k n = g (p ^ j) := by
  have hn : n ≠ 0 := fun hz => hnext (hz ▸ dvd_zero _)
  have he : n.factorization p = j := by
    have hl := (hp.pow_dvd_iff_le_factorization hn).1 h
    have hu := (not_congr (hp.pow_dvd_iff_le_factorization hn)).1 hnext
    omega
  have hk : ¬ p ^ k ∣ n := fun hk => hnext ((Nat.pow_dvd_pow p hjk).trans hk)
  simp only [localValue, ite_eq_right hk, he]

private theorem localValue_of_not_dvd (g : ℕ → ℝ) (h_one : g 1 = 0)
    {p k n : ℕ} (hn : ¬ p ∣ n) : localValue g p k n = 0 := by
  simp [localValue, Nat.factorization_eq_zero_of_not_dvd hn, h_one]

theorem model_congr (g : ℕ → ℝ) {y k n m : ℕ} (h : n ≡ m [MOD modulus y k]) :
    model g y k n = model g y k m := by
  apply sum_congr rfl
  intro p hp
  exact localValue_modEq g (Nat.prime_of_mem_primesLE hp) (h.of_dvd (pow_dvd_modulus hp))

private theorem model_reflect (g : ℕ → ℝ) {y k n m : ℕ} (h : modulus y k ∣ n + m) :
    model g y k n = model g y k m := by
  apply sum_congr rfl
  intro p hp
  exact localValue_reflect g (Nat.prime_of_mem_primesLE hp) ((pow_dvd_modulus hp).trans h)

theorem model_increment_periodic (g : ℕ → ℝ) (y k n : ℕ) :
    increment (model g y k) (n + modulus y k) = increment (model g y k) n := by
  have h : n + modulus y k ≡ n [MOD modulus y k] := by
    simp [Nat.ModEq]
  simp only [increment, model_congr g h, model_congr g (h.add_right 1)]

private theorem model_increment_reflect (g : ℕ → ℝ) {y k m n : ℕ}
    (h : n < m * modulus y k) :
    increment (model g y k) (m * modulus y k - 1 - n) = -increment (model g y k) n := by
  let r := m * modulus y k - 1 - n
  have hd : modulus y k ∣ m * modulus y k := dvd_mul_left _ _
  have h₁ : model g y k (r + 1) = model g y k n :=
    model_reflect g (by rwa [show r + 1 + n = m * modulus y k by dsimp [r]; omega])
  have h₂ : model g y k r = model g y k (n + 1) :=
    model_reflect g (by rwa [show r + (n + 1) = m * modulus y k by dsimp [r]; omega])
  change model g y k (r + 1) - model g y k r = -_
  rw [h₁, h₂, increment, neg_sub]

/-- The reflection of a complete period exchanges positive and negative increments. -/
theorem model_density_symmetric (g : ℕ → ℝ) (y k : ℕ) (t : ℝ) :
    periodicDensity (fun n => t < increment (model g y k) n) (modulus y k) =
      periodicDensity (fun n => increment (model g y k) n < -t) (modulus y k) := by
  let q := modulus y k
  have href (r : ℕ) (hr : r < q) :
      increment (model g y k) (q - 1 - r) = -increment (model g y k) r := by
    have hh : r < 1 * modulus y k := by simpa only [one_mul] using hr
    simpa only [one_mul] using (model_increment_reflect g hh)
  have he : residueCount (fun n => t < increment (model g y k) n) q =
      residueCount (fun n => increment (model g y k) n < -t) q := by
    unfold residueCount
    apply card_bij (fun r _ => q - 1 - r)
    · intro r hr
      obtain ⟨hr, ht⟩ := mem_filter.1 hr
      have hr' := mem_range.1 hr
      exact mem_filter.2 ⟨mem_range.2 (by omega), by rw [href _ hr']; linarith⟩
    · intro a ha b hb hab
      have ha' := mem_range.1 (mem_filter.1 ha).1
      have hb' := mem_range.1 (mem_filter.1 hb).1
      change q - 1 - a = q - 1 - b at hab
      omega
    · intro r hr
      obtain ⟨hr, ht⟩ := mem_filter.1 hr
      have hr' := mem_range.1 hr
      refine ⟨q - 1 - r, mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩, by omega⟩
      rw [href _ hr']
      linarith
  exact congrArg (fun z : ℕ => (z : ℝ) / q) he

/-- Hold one prime-power component fixed and reflect all the others. -/
private theorem exists_mixed_reflection {y k p₀ : ℕ} (hp₀ : p₀ ∈ Nat.primesLE y) :
    ∃ σ : ℕ → ℕ, (∀ r, σ r < modulus y k) ∧
      (∀ r < modulus y k, σ (σ r) = r) ∧
      (∀ r, σ r ≡ r [MOD p₀ ^ k]) ∧
      (∀ r p, p ∈ Nat.primesLE y → p ≠ p₀ → p ^ k ∣ r + σ r + 1) := by
  let A := p₀ ^ k
  let B := ∏ p ∈ (Nat.primesLE y).erase p₀, p ^ k
  let q := modulus y k
  have hB : 0 < B := by
    apply prod_pos
    intro p hp
    exact pow_pos (Nat.prime_of_mem_primesLE (mem_of_mem_erase hp)).pos _
  have hq : A * B = q := mul_prod_erase (Nat.primesLE y) (fun p => p ^ k) hp₀
  have hAB : A.Coprime B := by
    apply Nat.Coprime.prod_right
    intro p hp
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primesLE hp₀)
      (Nat.prime_of_mem_primesLE (mem_of_mem_erase hp))).2 (ne_of_mem_erase hp).symm).pow k k
  let u := Nat.chineseRemainder hAB 1 (B - 1)
  let w := Nat.chineseRemainder hAB 0 (B - 1)
  let σ : ℕ → ℕ := fun r => (u.val * r + w.val) % q
  have hσQ (r : ℕ) : σ r ≡ u.val * r + w.val [MOD q] := Nat.mod_modEq _ _
  have hσlt (r : ℕ) : σ r < q := Nat.mod_lt _ (modulus_pos y k)
  have hAq : A ∣ q := by rw [← hq]; exact dvd_mul_right _ _
  have hBq : B ∣ q := by rw [← hq]; exact dvd_mul_left _ _
  have hσA (r : ℕ) : σ r ≡ r [MOD A] := by
    exact ((hσQ r).of_dvd hAq).trans (by
      simpa only [one_mul, add_zero] using (u.property.1.mul_right r).add w.property.1)
  have hBdiv : B ∣ B - 1 + 1 := by rw [Nat.sub_add_cancel hB]
  have hU : B ∣ u.val + 1 := Nat.modEq_zero_iff_dvd.1
    ((u.property.2.add_right 1).trans (Nat.modEq_zero_iff_dvd.2 hBdiv))
  have hW : B ∣ w.val + 1 := Nat.modEq_zero_iff_dvd.1
    ((w.property.2.add_right 1).trans (Nat.modEq_zero_iff_dvd.2 hBdiv))
  have hσB (r : ℕ) : B ∣ r + σ r + 1 := by
    apply ((((hσQ r).of_dvd hBq).add_left r).add_right 1).dvd_iff (dvd_refl B) |>.2
    rw [show r + (u.val * r + w.val) + 1 = (u.val + 1) * r + (w.val + 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hU _) hW
  refine ⟨σ, hσlt, ?_, hσA, ?_⟩
  · intro r hr
    have h₂ : σ (σ r) ≡ r [MOD B] := by
      apply Nat.ModEq.add_right_cancel' (σ r + 1)
      apply Nat.ModEq.trans (b := 0)
      · apply Nat.modEq_zero_iff_dvd.2
        rw [← Nat.add_assoc, Nat.add_comm (σ (σ r)) (σ r)]
        exact hσB (σ r)
      · exact (Nat.modEq_zero_iff_dvd.2 (by simpa only [Nat.add_assoc] using hσB r)).symm
    have hh := (Nat.modEq_and_modEq_iff_modEq_mul hAB).1 ⟨(hσA (σ r)).trans (hσA r), h₂⟩
    exact (hq ▸ hh).eq_of_lt_of_lt (hσlt _) hr
  · intro r p hp hne
    exact (dvd_prod_of_mem (fun p => p ^ k) (mem_erase.2 ⟨hne, hp⟩)).trans (hσB r)

private theorem residueCount_succ_dvd (d q : ℕ) :
    residueCount (fun r => d ∣ r + 1) q = q / d := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  unfold residueCount
  apply card_bij (fun r _ => r + 1)
  · intro r hr
    simp only [mem_filter, mem_range, mem_Ioc] at hr ⊢
    exact ⟨⟨Nat.succ_pos _, hr.1⟩, hr.2⟩
  · intro a _ b _ hab
    exact Nat.succ.inj hab
  · intro n hn
    simp only [mem_filter, mem_Ioc] at hn
    obtain ⟨⟨hn₀, hnq⟩, hd⟩ := hn
    refine ⟨n - 1, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    exact ⟨by omega, by rwa [Nat.sub_add_cancel hn₀]⟩

private theorem residueCount_exact (p j q : ℕ) (hp : 0 < p) (hdiv : p ^ (j + 1) ∣ q) :
    (residueCount (fun r => p ^ j ∣ r + 1 ∧ ¬ p ^ (j + 1) ∣ r + 1) q : ℝ) =
      (q : ℝ) * ((p : ℝ) - 1) / (p : ℝ) ^ (j + 1) := by
  let F : (ℕ → Prop) → Finset ℕ := fun P => filter P (range q)
  have hsub : F (fun r => p ^ (j + 1) ∣ r + 1) ⊆ F (fun r => p ^ j ∣ r + 1) := by
    intro r hr
    simp only [F, mem_filter] at hr ⊢
    exact ⟨hr.1, (Nat.pow_dvd_pow p (Nat.le_succ j)).trans hr.2⟩
  have hE : F (fun r => p ^ j ∣ r + 1 ∧ ¬ p ^ (j + 1) ∣ r + 1) =
      F (fun r => p ^ j ∣ r + 1) \ F (fun r => p ^ (j + 1) ∣ r + 1) := by
    ext r
    simp only [F, mem_sdiff, mem_filter]
    tauto
  have he : residueCount (fun r => p ^ j ∣ r + 1 ∧ ¬ p ^ (j + 1) ∣ r + 1) q =
      residueCount (fun r => p ^ j ∣ r + 1) q - residueCount (fun r => p ^ (j + 1) ∣ r + 1) q := by
    change (F _).card = (F _).card - (F _).card
    rw [hE, card_sdiff_of_subset hsub]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hcard : residueCount (fun r => p ^ (j + 1) ∣ r + 1) q ≤
      residueCount (fun r => p ^ j ∣ r + 1) q := card_le_card hsub
  rw [he, Nat.cast_sub hcard, residueCount_succ_dvd, residueCount_succ_dvd,
    Nat.cast_div ((Nat.pow_dvd_pow p (Nat.le_succ j)).trans hdiv) (by positivity),
    Nat.cast_div hdiv (by positivity), Nat.cast_pow, Nat.cast_pow, pow_succ]
  field_simp

/-- Every nonzero prime-power value enforces a positive density of large model increments. -/
theorem model_density_lower (g : ℕ → ℝ) (h_one : g 1 = 0) {y k p₀ j : ℕ}
    (hp₀ : p₀ ∈ Nat.primesLE y) (hj : 0 < j) (hjk : j < k) :
    ((p₀ : ℝ) - 1) / (2 * (p₀ : ℝ) ^ (j + 1)) ≤
      periodicDensity (fun r => |g (p₀ ^ j)| ≤ |increment (model g y k) r|) (modulus y k) := by
  let q := modulus y k
  let d := increment (model g y k)
  let a := |g (p₀ ^ j)|
  let R : (ℕ → Prop) → Finset ℕ := fun P => filter P (range q)
  let E := R (fun r => p₀ ^ j ∣ r + 1 ∧ ¬ p₀ ^ (j + 1) ∣ r + 1)
  let L := R (fun r => a ≤ |d r|)
  have hE (r : ℕ) : r ∈ E ↔ r < q ∧ p₀ ^ j ∣ r + 1 ∧ ¬ p₀ ^ (j + 1) ∣ r + 1 := by
    simp only [E, R, mem_filter, mem_range]
  obtain ⟨σ, hσlt, hσsq, hσA, hσB⟩ := exists_mixed_reflection (k := k) hp₀
  have hp := Nat.prime_of_mem_primesLE hp₀
  have hsum (r : ℕ) (hr : r ∈ E) : d r + d (σ r) = 2 * g (p₀ ^ j) := by
    obtain ⟨_, hrj, hrnext⟩ := (hE r).1 hr
    have hrp : ¬ p₀ ∣ r := by
      intro hd
      have hs := (Nat.pow_dvd_pow p₀ (show 1 ≤ j from hj)).trans hrj
      rw [pow_one] at hs
      exact hp.not_dvd_one ((Nat.dvd_add_iff_right hd).2 hs)
    dsimp only [d, increment, model]
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib, sum_eq_single p₀]
    · rw [localValue_modEq g hp ((hσA r).add_right 1), localValue_modEq g hp (hσA r),
        localValue_of_exact g hp hjk hrj hrnext, localValue_of_not_dvd g h_one hrp]
      ring
    · intro p hpy hne
      have hh := hσB r p hpy hne
      have h₁ := localValue_reflect g (Nat.prime_of_mem_primesLE hpy)
        (show p ^ k ∣ r + (σ r + 1) by simpa only [Nat.add_assoc] using hh)
      have h₂ := localValue_reflect g (Nat.prime_of_mem_primesLE hpy)
        (show p ^ k ∣ r + 1 + σ r by rwa [Nat.add_right_comm])
      rw [← h₁, ← h₂]
      ring
    · exact fun h => (h hp₀).elim
  have hcover : E ⊆ L ∪ L.image σ := by
    intro r hr
    have hrq := ((hE r).1 hr).1
    by_cases h : a ≤ |d r|
    · exact mem_union.2 (Or.inl (mem_filter.2 ⟨mem_range.2 hrq, h⟩))
    · have hσ : a ≤ |d (σ r)| := by
        have hab := abs_add_le (d r) (d (σ r))
        rw [hsum r hr, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hab
        exact le_of_not_gt (fun h' => (not_le_of_gt (by linarith only [lt_of_not_ge h, h'] :
          |d r| + |d (σ r)| < 2 * a)) hab)
      exact mem_union.2 (Or.inr (mem_image.2
        ⟨σ r, mem_filter.2 ⟨mem_range.2 (hσlt r), hσ⟩, hσsq r hrq⟩))
  have hc : E.card ≤ L.card + L.card :=
    (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hcR : (E.card : ℝ) ≤ (L.card : ℝ) + L.card := by exact_mod_cast hc
  have he : (E.card : ℝ) = (q : ℝ) * ((p₀ : ℝ) - 1) / (p₀ : ℝ) ^ (j + 1) :=
    residueCount_exact p₀ j q hp.pos ((Nat.pow_dvd_pow p₀ hjk).trans (pow_dvd_modulus hp₀))
  have hq : (0 : ℝ) < q := by exact_mod_cast modulus_pos y k
  change ((p₀ : ℝ) - 1) / (2 * (p₀ : ℝ) ^ (j + 1)) ≤ (L.card : ℝ) / q
  apply (le_div_iff₀ hq).2
  rw [he] at hcR
  have heq : (((p₀ : ℝ) - 1) / (2 * (p₀ : ℝ) ^ (j + 1))) * q =
      ((q : ℝ) * ((p₀ : ℝ) - 1) / (p₀ : ℝ) ^ (j + 1)) / 2 := by ring
  rw [heq]
  linarith only [hcR]

end

end Erdos1122.Rigidity
