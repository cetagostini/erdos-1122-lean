module

public import Erdos1122.MeanSquareHypothesis
public import Erdos1122.TuranKubilius

/-! # Extending a good backward window length to all larger lengths -/

@[expose] public section

namespace Erdos1122

open Finset Real Filter
open Statements (initialMean)

set_option autoImplicit false
noncomputable section

private theorem backwardWindowAverage_square_add_le (g : ℕ → ℝ) (h k n : ℕ)
    (hh : 0 < h) (hk : 0 < k) :
    ((h + k : ℕ) : ℝ) * (backwardWindowAverage (h + k) g n) ^ 2 ≤
      (h : ℝ) * (backwardWindowAverage h g n) ^ 2 +
        (k : ℝ) * (backwardWindowAverage k g (n - h)) ^ 2 := by
  let a := backwardWindowAverage h g n
  let b := backwardWindowAverage k g (n - h)
  let c := backwardWindowAverage (h + k) g n
  have hweight (u m : ℕ) (hu : 0 < u) :
      (u : ℝ) * backwardWindowAverage u g m = ∑ j ∈ range u, g (m - j) := by
    unfold backwardWindowAverage
    exact mul_div_cancel₀ _ (by exact_mod_cast hu.ne')
  have hsum : ((h : ℝ) + k) * c = (h : ℝ) * a + (k : ℝ) * b := by
    dsimp only [a, b, c]
    rw [← Nat.cast_add, hweight _ _ (by omega), hweight _ _ hh, hweight _ _ hk, sum_range_add]
    simp only [Nat.sub_sub]
  rw [Nat.cast_add]
  change ((h : ℝ) + k) * c ^ 2 ≤ (h : ℝ) * a ^ 2 + (k : ℝ) * b ^ 2
  nlinarith only [congrArg (fun t : ℝ => t * c) hsum,
    mul_nonneg (Nat.cast_nonneg h) (sq_nonneg (a - c)),
    mul_nonneg (Nat.cast_nonneg k) (sq_nonneg (b - c))]

private theorem shortIntervalMoment_split_le (h k : ℕ) (hh : 0 < h) (hhk : h ≤ k)
    (f : ℕ → ℝ) (X : ℝ) (hX : 0 < X) :
    ((h + k : ℕ) : ℝ) * shortIntervalMoment (h + k) f X 2 ≤
      (h : ℝ) * (∑ n ∈ Icc (h + h) ⌊X⌋₊, (1 / X) *
        (backwardWindowAverage h f n - primeCenter f X) ^ 2) +
      (k : ℝ) * shortIntervalMoment k f X 2 := by
  let w (H n : ℕ) := (1 / X) * (backwardWindowAverage H f n - primeCenter f X) ^ 2
  have hw (H n : ℕ) : 0 ≤ w H n := mul_nonneg (by positivity) (sq_nonneg _)
  have hk : 0 < k := hh.trans_le hhk
  have hhk_pos : 0 < h + k := by omega
  have hpoint (n : ℕ) : ((h + k : ℕ) : ℝ) * w (h + k) n ≤
      (h : ℝ) * w h n + (k : ℝ) * w k (n - h) := by
    have hs := backwardWindowAverage_square_add_le (fun m => f m - primeCenter f X) h k n hh hk
    simp only [backwardWindowAverage_sub_const h hh, backwardWindowAverage_sub_const k hk,
      backwardWindowAverage_sub_const (h + k) hhk_pos] at hs
    simpa only [w, mul_add, mul_left_comm (1 / X)] using
      mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1 / X)
  have hnewest : (∑ n ∈ Icc (h + k) ⌊X⌋₊, w h n) ≤ ∑ n ∈ Icc (h + h) ⌊X⌋₊, w h n :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (Nat.add_le_add_left hhk h) le_rfl)
      (fun n _ _ => hw h n)
  have holder : (∑ n ∈ Icc (h + k) ⌊X⌋₊, w k (n - h)) ≤ ∑ n ∈ Icc k ⌊X⌋₊, w k n := by
    apply sum_le_sum_of_injOn (fun n : ℕ => n - h)
    · intro n hn m hm he
      have hn' := (mem_Icc.1 hn).1
      have hm' := (mem_Icc.1 hm).1
      dsimp only at he
      omega
    · intro m hm
      obtain ⟨n, hn, rfl⟩ := mem_image.1 hm
      have hn' := mem_Icc.1 hn
      exact mem_Icc.2 ⟨by omega, (Nat.sub_le n h).trans hn'.2⟩
    · intro n _
      exact le_rfl
    · intro n _ _
      exact hw k n
  calc
    _ = ∑ n ∈ Icc (h + k) ⌊X⌋₊, ((h + k : ℕ) : ℝ) * w (h + k) n := by
      simp only [shortIntervalMoment, w, mul_sum]
    _ ≤ ∑ n ∈ Icc (h + k) ⌊X⌋₊, ((h : ℝ) * w h n + (k : ℝ) * w k (n - h)) :=
      sum_le_sum fun n _ => hpoint n
    _ = (h : ℝ) * (∑ n ∈ Icc (h + k) ⌊X⌋₊, w h n) +
        (k : ℝ) * (∑ n ∈ Icc (h + k) ⌊X⌋₊, w k (n - h)) := by
      simp only [sum_add_distrib, mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hnewest (Nat.cast_nonneg h))
      (mul_le_mul_of_nonneg_left holder (Nat.cast_nonneg k))

private theorem shortIntervalMoment_le_initialMean (H : ℕ) (hH : 0 < H)
    (f : ℕ → ℝ) (X : ℝ) (hX : 0 < X) :
    shortIntervalMoment H f X 2 ≤ initialMean (fun n => (f n - primeCenter f X) ^ 2) X := by
  have hc := backward_second_contraction (Icc H ⌊X⌋₊) H ⌊X⌋₊ hH
    (fun _ hn => mem_Icc.1 hn) (fun n => f n - primeCenter f X)
  simp only [backwardWindowAverage_sub_const H hH] at hc
  rw [shortIntervalMoment, ← mul_sum]
  simpa only [initialMean, div_eq_mul_inv, one_mul, mul_comm, mul_one] using
    mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 1 / X)

/-- A good length controls each full block, leaving one window shorter than twice that length
whose contribution is bounded by the initial second moment. -/
theorem shortIntervalMeanSquare_of_goodLength
    (good : ∀ L V η : ℝ, 0 ≤ L → 0 ≤ V → 0 < η →
      ∃ h : ℕ, 0 < h ∧ ∀ᶠ X : ℝ in atTop, ∀ f : ℕ → ℝ, IsStronglyAdditive f →
        (∀ p : ℕ, p.Prime → |f p| ≤ L) → primeMoment f X 2 ≤ V →
        (∑ n ∈ Icc (h + h) ⌊X⌋₊, (1 / X) *
          (backwardWindowAverage h f n - primeCenter f X) ^ 2) ≤ η) : ShortIntervalMeanSquare := by
  intro L V η hL hV hη
  have hη₂ := half_pos hη
  obtain ⟨h, hh, hgood⟩ := good L V (η / 2) hL hV hη₂
  obtain ⟨C, hC, hTK⟩ := TK.stronglyAdditive_second_moment_elementary
  obtain ⟨H₀, hH₀⟩ := exists_nat_gt ((2 * (h : ℝ) * C * V) / (η / 2))
  filter_upwards [eventually_ge_atTop (max h H₀)] with H hH
  have hhH : h ≤ H := (le_max_left _ _).trans hH
  have hHr : (0 : ℝ) < H := by exact_mod_cast hh.trans_le hhH
  have hrem : 2 * (h : ℝ) * C * V ≤ (H : ℝ) * (η / 2) := by
    have hcast : (H₀ : ℝ) ≤ H := by exact_mod_cast (le_max_right h H₀).trans hH
    exact (div_le_iff₀ hη₂).1 (hH₀.le.trans hcast)
  filter_upwards [hgood, eventually_ge_atTop (1 : ℝ)] with X hgoodX hX
  intro f hf hcoeff hmass
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hgoodpart := mul_le_mul_of_nonneg_left (hgoodX f hf hcoeff hmass) (Nat.cast_nonneg h)
  have hTKbound : initialMean (fun n => (f n - primeCenter f X) ^ 2) X ≤ C * V :=
    (hTK f hf X hX).trans (mul_le_mul_of_nonneg_left hmass hC.le)
  have hbound : ∀ K : ℕ, h ≤ K →
      (K : ℝ) * shortIntervalMoment K f X 2 ≤ (K : ℝ) * (η / 2) + 2 * (h : ℝ) * C * V := by
    intro K
    induction K using Nat.strongRecOn with
    | ind K ih =>
      intro hK
      by_cases hsplit : h + h ≤ K
      · let k := K - h
        have hk : h ≤ k := by dsimp only [k]; omega
        have hkK : k < K := by dsimp only [k]; omega
        have hK_eq : h + k = K := by dsimp only [k]; omega
        have hstep := shortIntervalMoment_split_le h k hh hk f X hXpos
        rw [hK_eq] at hstep
        have hsum : (h : ℝ) + k = K := by exact_mod_cast hK_eq
        linarith only [hstep, hgoodpart, ih k hkK hk, congrArg (fun t : ℝ => t * (η / 2)) hsum]
      · have hK2 : (K : ℝ) ≤ 2 * (h : ℝ) := by
          exact_mod_cast (show K ≤ 2 * h by omega)
        have hbase := shortIntervalMoment_le_initialMean K (hh.trans_le hK) f X hXpos
        calc
          _ ≤ (K : ℝ) * (C * V) :=
            mul_le_mul_of_nonneg_left (hbase.trans hTKbound) (Nat.cast_nonneg K)
          _ ≤ (2 * (h : ℝ)) * (C * V) := mul_le_mul_of_nonneg_right hK2 (mul_nonneg hC.le hV)
          _ ≤ _ := by linarith only [mul_nonneg (Nat.cast_nonneg K) hη₂.le]
  apply le_of_mul_le_mul_left ?_ hHr
  linarith only [hbound H hhH, hrem]

end

end Erdos1122
