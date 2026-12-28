module

public import Erdos1122.FiniteCounting
public import Erdos1122.Statements

/-! # Finite counts and densities for the rigidity argument -/

@[expose] public section

namespace Erdos1122.Rigidity

open Finset Filter

set_option autoImplicit false
noncomputable section

attribute [local instance] Classical.propDecidable

/-- The cutoffs in the rigidity argument count positive integers. -/
def count (P : ℕ → Prop) (N : ℕ) : ℝ :=
  ((Finset.filter P (Ioc 0 N)).card : ℝ)

theorem count_le_of_imp {P R : ℕ → Prop} {N : ℕ}
    (h : ∀ n, 0 < n → n ≤ N → P n → R n) : count P N ≤ count R N := by
  apply Nat.cast_le.2 (card_le_card ?_)
  intro n hn
  obtain ⟨hn, hp⟩ := mem_filter.1 hn
  exact mem_filter.2 ⟨hn, h n (mem_Ioc.1 hn).1 (mem_Ioc.1 hn).2 hp⟩

theorem count_le_add_of_imp {P R S : ℕ → Prop} {N : ℕ}
    (h : ∀ n, 0 < n → n ≤ N → P n → R n ∨ S n) :
    count P N ≤ count R N + count S N := by
  unfold count
  rw [← Nat.cast_add]
  apply Nat.cast_le.2
  apply le_trans (card_le_card ?_) (card_union_le (filter R (Ioc 0 N)) (filter S (Ioc 0 N)))
  intro n hn
  obtain ⟨hn, hp⟩ := mem_filter.1 hn
  rcases h n (mem_Ioc.1 hn).1 (mem_Ioc.1 hn).2 hp with hr | hs
  · exact mem_union.2 (Or.inl (mem_filter.2 ⟨hn, hr⟩))
  · exact mem_union.2 (Or.inr (mem_filter.2 ⟨hn, hs⟩))

theorem count_le_of_bound {P : ℕ → Prop} {N B : ℕ} (h : ∀ n, P n → n ≤ B) :
    count P N ≤ B := by
  apply Nat.cast_le.2
  rw [← show (Ioc 0 B).card = B by simp]
  apply card_le_card
  intro n hn
  obtain ⟨hn, hp⟩ := mem_filter.1 hn
  exact mem_Ioc.2 ⟨(mem_Ioc.1 hn).1, h n hp⟩

theorem count_mono_cutoff (P : ℕ → Prop) {N M : ℕ} (h : N ≤ M) :
    count P N ≤ count P M := by
  apply Nat.cast_le.2 (card_le_card ?_)
  intro n hn
  obtain ⟨hn, hp⟩ := mem_filter.1 hn
  exact mem_filter.2 ⟨mem_Ioc.2 ⟨(mem_Ioc.1 hn).1, (mem_Ioc.1 hn).2.trans h⟩, hp⟩

theorem count_shift_le (P : ℕ → Prop) (N : ℕ) :
    count (fun n => P n ∨ P (n + 1)) N ≤ 2 * count P (N + 1) := by
  have h₁ := count_mono_cutoff P (Nat.le_succ N)
  have h₂ : count (fun n => P (n + 1)) N ≤ count P (N + 1) := by
    apply Nat.cast_le.2
    apply card_le_card_of_injOn (fun n => n + 1)
    · intro n hn
      obtain ⟨hn, hp⟩ := mem_filter.1 hn
      exact mem_filter.2 ⟨mem_Ioc.2 ⟨Nat.succ_pos _, Nat.succ_le_succ (mem_Ioc.1 hn).2⟩, hp⟩
    · intro a _ b _ hab
      exact Nat.succ.inj hab
  exact (count_le_add_of_imp (fun _ _ _ h => h)).trans (by linarith only [h₁, h₂])

/-- Mass of a predicate on the residues `0, …, q - 1`. -/
def residueCount (P : ℕ → Prop) (q : ℕ) : ℕ :=
  (Finset.filter P (range q)).card

def periodicDensity (P : ℕ → Prop) (q : ℕ) : ℝ := (residueCount P q : ℝ) / q

private theorem residueCount_mul (P : ℕ → Prop) (q m : ℕ)
    (hperiod : ∀ n, P (n + q) ↔ P n) :
    residueCount P (m * q) = m * residueCount P q := by
  have hshift (n j : ℕ) : P (n + j * q) ↔ P n := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul, ← Nat.add_assoc, hperiod, ih]
  have hsum (M : ℕ) : (∑ n ∈ range M, if P n then (1 : ℕ) else 0) = residueCount P M := by
    simpa only [residueCount, Nat.cast_id] using (sum_boole (R := ℕ) P (range M))
  induction m with
  | zero => simp [residueCount]
  | succ m ih =>
    have heq : residueCount P (m * q + q) = residueCount P (m * q) + residueCount P q := by
      simp only [← hsum]
      rw [sum_range_add]
      congr 1
      apply sum_congr rfl
      intro n _
      rw [Nat.add_comm (m * q) n, if_congr (hshift n m) rfl rfl]
    rw [Nat.succ_mul, heq, ih, Nat.succ_mul]

private theorem residueCount_le_count_add_one (P : ℕ → Prop) {M N : ℕ} (h : M ≤ N) :
    (residueCount P M : ℝ) ≤ count P N + 1 := by
  unfold residueCount count
  rw [← Nat.cast_one, ← Nat.cast_add]
  apply Nat.cast_le.2
  apply le_trans (card_le_card ?_) (card_insert_le 0 (filter P (Ioc 0 N)))
  intro n hn
  obtain ⟨hn, hp⟩ := mem_filter.1 hn
  by_cases hz : n = 0
  · exact mem_insert.2 (Or.inl hz)
  · exact mem_insert.2 (Or.inr (mem_filter.2
      ⟨mem_Ioc.2 ⟨Nat.pos_of_ne_zero hz, (mem_range.1 hn).le.trans h⟩, hp⟩))

private theorem count_le_residueCount (P : ℕ → Prop) {M N : ℕ} (h : N < M) :
    count P N ≤ (residueCount P M : ℝ) := by
  apply Nat.cast_le.2 (card_le_card ?_)
  intro n hn
  obtain ⟨hn, hp⟩ := mem_filter.1 hn
  exact mem_filter.2 ⟨mem_range.2 ((mem_Ioc.1 hn).2.trans_lt h), hp⟩

/-- Complete blocks give the density, uniformly beyond any prescribed error. -/
theorem periodicDensity_eventually (P : ℕ → Prop) {q : ℕ} (hq : 0 < q)
    (hperiod : ∀ n, P (n + q) ↔ P n) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      X * (periodicDensity P q - ε) ≤ count P ⌊X⌋₊ ∧
      count P ⌊X⌋₊ ≤ X * (periodicDensity P q + ε) := by
  let d := periodicDensity P q
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hd0 : 0 ≤ d := by dsimp [d, periodicDensity]; positivity
  have hd1 : d ≤ 1 := by
    apply (div_le_one hqR).2
    exact_mod_cast (show residueCount P q ≤ q by simpa [residueCount] using
      (card_filter_le (s := range q) (p := P)))
  have hmass (m : ℕ) : (residueCount P (m * q) : ℝ) = ((m * q : ℕ) : ℝ) * d := by
    rw [residueCount_mul P q m hperiod, Nat.cast_mul, Nat.cast_mul]
    dsimp [d, periodicDensity]
    field_simp
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_ge_atTop (((q : ℝ) + 1) / ε)] with X hX he
  let m := ⌊X⌋₊ / q
  have hl : m * q ≤ ⌊X⌋₊ := Nat.div_mul_le_self _ _
  have hu : ⌊X⌋₊ < (m + 1) * q := by
    have hm := Nat.mod_add_div ⌊X⌋₊ q
    have hr := Nat.mod_lt ⌊X⌋₊ hq
    rw [Nat.add_mul, one_mul, Nat.mul_comm m q]
    change ⌊X⌋₊ % q + q * m = ⌊X⌋₊ at hm
    omega
  have hlR : ((m * q : ℕ) : ℝ) ≤ X := (Nat.cast_le.2 hl).trans (Nat.floor_le hX)
  have huR : X ≤ (((m + 1) * q : ℕ) : ℝ) := by
    have h : ((⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ (((m + 1) * q : ℕ) : ℝ) :=
      Nat.cast_le.2 (Nat.succ_le_of_lt hu)
    exact (Nat.lt_floor_add_one X).le.trans (by simpa only [Nat.cast_add, Nat.cast_one] using h)
  have hcountL := residueCount_le_count_add_one P hl
  have hcountU := count_le_residueCount P hu
  rw [hmass] at hcountL hcountU
  have heX := (div_le_iff₀ hε).1 he
  have hqD : (q : ℝ) * d ≤ q := mul_le_of_le_one_right hqR.le hd1
  have hump : (((m + 1) * q : ℕ) : ℝ) = ((m * q : ℕ) : ℝ) + q := by push_cast; ring
  rw [hump] at huR hcountU
  have hlD := mul_le_mul_of_nonneg_right hlR hd0
  have huD := mul_le_mul_of_nonneg_right huR hd0
  change X * (d - ε) ≤ count P ⌊X⌋₊ ∧ count P ⌊X⌋₊ ≤ X * (d + ε)
  constructor <;> nlinarith only [hcountL, hcountU, heX, hqD, hlD, huD]

end

end Erdos1122.Rigidity
