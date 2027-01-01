module

public import Erdos1122.Descent.Setup

@[expose] public section

namespace Erdos1122.Descent

open Finset Filter Real Topology Statements

set_option autoImplicit false
noncomputable section

private def goodWeight (u : ℕ → ℝ) (p : ℕ) : ℝ :=
  if |u p| ≤ 1 then u p else 0

private def badWeight (u : ℕ → ℝ) (p : ℕ) : ℝ :=
  if |u p| ≤ 1 then 0 else 1

private def center (P : Finset ℕ) (w : ℕ → ℝ) : ℝ := ∑ p ∈ P, w p / (p : ℝ)

private theorem small_subset (y : ℕ) : small y ⊆ Nat.primesLE y :=
  filter_subset _ _

private theorem avg_mono_on (y : ℕ) {f g : ℕ → ℝ}
    (h : ∀ n ∈ Ioc 0 y, f n ≤ g n) : avg y f ≤ avg y g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

private theorem avg_nonneg (y : ℕ) {f : ℕ → ℝ} (h : ∀ n, 0 ≤ f n) : 0 ≤ avg y f :=
  div_nonneg (sum_nonneg fun n _ => h n) (Nat.cast_nonneg _)

private theorem avg_add (y : ℕ) (f g : ℕ → ℝ) :
    avg y (fun n => f n + g n) = avg y f + avg y g := by
  simp only [avg, sum_add_distrib, add_div]

private theorem avg_sub (y : ℕ) (f g : ℕ → ℝ) :
    avg y (fun n => f n - g n) = avg y f - avg y g := by
  simp only [avg, sum_sub_distrib, sub_div]

private theorem avg_const_mul (y : ℕ) (r : ℝ) (f : ℕ → ℝ) :
    avg y (fun n => r * f n) = r * avg y f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

private theorem avg_const (y : ℕ) (hy : 0 < y) (r : ℝ) : avg y (fun _ => r) = r := by
  simp only [avg, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  exact mul_div_cancel_left₀ r (by exact_mod_cast hy.ne')

private theorem variance_le_shift_sq (y : ℕ) (hy : 0 < y) (g : ℕ → ℝ) (b : ℝ) :
    variance y g ≤ avg y (fun n => (g n - b) ^ 2) := by
  have he : (fun n => (g n - b) ^ 2) = fun n => g n ^ 2 - 2 * b * g n + b ^ 2 := by
    funext n
    ring
  rw [variance, he, avg_add, avg_sub, avg_const_mul, avg_const y hy]
  nlinarith only [sq_nonneg (avg y g - b)]

private theorem mass_mono {P Q : Finset ℕ} (u : ℕ → ℝ) (h : P ⊆ Q) :
    mass P u ≤ mass Q u :=
  sum_le_sum_of_subset_of_nonneg h (fun p _ _ => by positivity)

private theorem goodWeight_abs (u : ℕ → ℝ) (p : ℕ) : |goodWeight u p| ≤ 1 := by
  unfold goodWeight
  split_ifs with h
  · exact h
  · norm_num

private theorem badWeight_abs (u : ℕ → ℝ) (p : ℕ) : |badWeight u p| ≤ 1 := by
  unfold badWeight
  split_ifs <;> norm_num

private theorem goodWeight_mass (P : Finset ℕ) (u : ℕ → ℝ) :
    (∑ p ∈ P, (goodWeight u p) ^ 2 / (p : ℝ)) ≤ mass P u := by
  apply sum_le_sum
  intro p _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold goodWeight
  by_cases h : |u p| ≤ 1
  · have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, one_pow] at hs
    rw [ite_eq_left h, min_eq_left hs]
  · rw [ite_eq_right h, zero_pow (by decide : 2 ≠ 0)]
    positivity

private theorem badWeight_mass (P : Finset ℕ) (u : ℕ → ℝ) :
    (∑ p ∈ P, badWeight u p / (p : ℝ)) ≤ mass P u := by
  apply sum_le_sum
  intro p _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold badWeight
  by_cases h : |u p| ≤ 1
  · rw [ite_eq_left h]
    positivity
  · have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (le_of_not_ge h) 2
    rw [sq_abs] at hs
    simp [h, min_eq_right (by simpa using hs : 1 ≤ (u p) ^ 2)]

private theorem divisorSum_good_bad (P : Finset ℕ) (u : ℕ → ℝ) (n : ℕ) :
    (∀ p ∈ P, p ∣ n → |u p| ≤ 1) → divisorSum P u n = divisorSum P (goodWeight u) n := by
  intro h
  apply sum_congr rfl
  intro p hp
  by_cases hd : p ∣ n
  · simp [hd, goodWeight, h p hp hd]
  · simp [hd]

private theorem badCount_nonneg (P : Finset ℕ) (u : ℕ → ℝ) (n : ℕ) :
    0 ≤ divisorSum P (badWeight u) n := by
  apply sum_nonneg
  intro p _
  unfold badWeight
  split_ifs <;> norm_num

private theorem one_le_badCount (P : Finset ℕ) (u : ℕ → ℝ) (n p : ℕ)
    (hp : p ∈ P) (hd : p ∣ n) (hu : ¬ |u p| ≤ 1) : 1 ≤ divisorSum P (badWeight u) n := by
  simpa only [divisorSum, ite_eq_left hd, badWeight, ite_eq_right hu] using
    (single_le_sum (f := fun q => if q ∣ n then badWeight u q else 0)
      (fun q _ => by unfold badWeight; split_ifs <;> norm_num) hp)

private theorem avg_badCount_le_mass (y : ℕ) (P : Finset ℕ) (u : ℕ → ℝ) :
    avg y (divisorSum P (badWeight u)) ≤ mass P u := by
  unfold avg
  rw [divisorSum_initial_sum, sum_div]
  refine (sum_le_sum fun p _ => ?_).trans (badWeight_mass P u)
  have h := mul_le_mul_of_nonneg_left (Nat.cast_div_le (α := ℝ) (m := y) (n := p))
    (show 0 ≤ badWeight u p by unfold badWeight; split_ifs <;> norm_num)
  by_cases hy : y = 0
  · subst y
    simp [badWeight]
    split_ifs <;> positivity
  · have hyr : (y : ℝ) ≠ 0 := by exact_mod_cast hy
    calc
      _ ≤ badWeight u p * ((y : ℝ) / p) / (y : ℝ) :=
        div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
      _ = _ := by
        rw [show badWeight u p * ((y : ℝ) / p) = (y : ℝ) * (badWeight u p / p) by ring,
          mul_div_cancel_left₀ _ hyr]

private theorem avg_centered_sq_le_mass (C : ℝ) (hC : 0 ≤ C)
    (hTK : ∀ f : ℕ → ℝ, IsStronglyAdditive f → ∀ X : ℝ, 1 ≤ X →
      initialMean (fun n => (f n - primeCenter f X) ^ 2) X ≤ C * primeMoment f X 2)
    (y : ℕ) (hy : 0 < y) (P : Finset ℕ) (hP : P ⊆ Nat.primesLE y) (u : ℕ → ℝ) :
    avg y (fun n => (centered P (goodWeight u) n) ^ 2) ≤ C * mass P u := by
  classical
  let w := goodWeight u
  let f := divisorSum P w
  have hprime (p : ℕ) (hp : p ∈ Nat.primesLE y) : f p = if p ∈ P then w p else 0 :=
    divisorSum_prime _ _ (fun _ hq => Nat.prime_of_mem_primesLE (hP hq)) _
      (Nat.prime_of_mem_primesLE hp)
  have hfilter : (Nat.primesLE y).filter (fun p => p ∈ P) = P := by
    ext p
    simp only [mem_filter]
    exact ⟨And.right, fun hp => ⟨hP hp, hp⟩⟩
  have hcenter : primeCenter f y = center P w := by
    unfold primeCenter center
    rw [Nat.floor_natCast, ← hfilter, sum_filter]
    exact sum_congr rfl fun p hp => by rw [hprime p hp]; split_ifs <;> simp
  have hmoment : primeMoment f y 2 = ∑ p ∈ P, (w p) ^ 2 / (p : ℝ) := by
    unfold primeMoment
    rw [Nat.floor_natCast, ← hfilter, sum_filter]
    exact sum_congr rfl fun p hp => by rw [hprime p hp]; split_ifs <;> simp [sq_abs]
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have ht := hTK f (divisorSum_stronglyAdditive _ _
    (fun _ hp => Nat.prime_of_mem_primesLE (hP hp))) y hy'
  rw [hcenter, hmoment] at ht
  exact (by simpa only [initialMean, Nat.floor_natCast, avg, f, centered, center] using ht :
    avg y (fun n => (centered P w n) ^ 2) ≤ C * (∑ p ∈ P, (w p) ^ 2 / (p : ℝ))).trans
    (mul_le_mul_of_nonneg_left (goodWeight_mass P u) hC)

private theorem shifted_sq_variation (g : ℕ → ℝ) (B : ℝ)
    (hg : ∀ n, |g n| ≤ B) (N : ℕ) :
    totalVariation (fun n => g n ^ 2) N ≤ (2 * B) * totalVariation g N := by
  unfold totalVariation
  rw [mul_sum]
  apply sum_le_sum
  intro n _
  rw [show g (n + 1) ^ 2 - g n ^ 2 = (g (n + 1) + g n) * (g (n + 1) - g n) by ring,
    abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le ..).trans (by linarith [hg (n + 1), hg n]))
    (abs_nonneg _)

private theorem young_cross (γ x e : ℝ) (hγ : 0 < γ) :
    -4 * x * e ≤ γ * x ^ 2 + (4 / γ) * e ^ 2 := by
  apply le_of_mul_le_mul_left _ hγ
  rw [mul_add, ← mul_assoc γ (4 / γ), mul_div_cancel₀ _ hγ.ne']
  nlinarith only [sq_nonneg (γ * x + 2 * e)]

private theorem clip_displacement (K x s : ℝ) :
    (clip K (x + s) - clip K x) ^ 2 ≤ (clip K (x + s) - clip K x) * s := by
  let v := clip K (x + s) - clip K x
  have habs : |v| ≤ |s| := by
    simpa only [v, add_sub_cancel_left] using clip_lipschitz K (x + s) x
  change v ^ 2 ≤ v * s
  rw [pow_two]
  by_cases hs : 0 ≤ s
  · have hv : 0 ≤ v := sub_nonneg.mpr (clip_monotone K (by linarith))
    rw [abs_of_nonneg hv, abs_of_nonneg hs] at habs
    exact mul_le_mul_of_nonneg_left habs hv
  · have hs' := le_of_not_ge hs
    have hv : v ≤ 0 := sub_nonpos.mpr (clip_monotone K (by linarith))
    rw [abs_of_nonpos hv, abs_of_nonpos hs'] at habs
    exact mul_le_mul_of_nonpos_left (by linarith) hv

private theorem upper_pointwise (γ U T S₁ S₂ B : ℝ) (hγ : 0 < γ) (hB : 0 ≤ B)
    (h : T ^ 2 ≤ T * (S₁ + S₂) ∨ 1 ≤ B) :
    U ^ 2 ≤ 4 * (U * S₁) + 8 * S₂ ^ 2 + γ * S₁ ^ 2 +
      (8 + 4 / γ) * ((U - T) ^ 2 + U ^ 2 * B) := by
  have hD : 0 ≤ 8 + 4 / γ := by positivity
  rcases h with h | h
  · have h₁ := young_cross γ S₁ (U - T) hγ
    have h₂ := mul_nonneg hD (mul_nonneg (sq_nonneg U) hB)
    nlinarith only [h, h₁, h₂, sq_nonneg (U - 2 * (U - T)), sq_nonneg (U - 2 * S₂),
      sq_nonneg (2 * (U - T) + S₂), sq_nonneg S₂]
  · have h₁ := young_cross γ S₁ U hγ
    have h₂ := mul_le_mul_of_nonneg_left h (mul_nonneg hD (sq_nonneg U))
    have h₃ := mul_nonneg hD (sq_nonneg (U - T))
    nlinarith only [h₁, h₂, h₃, sq_nonneg U, sq_nonneg S₂]

private theorem pointwise_at_cutoff (y n : ℕ) (hn : n ∈ Ioc 0 y) (u : ℕ → ℝ)
    (K a γ U : ℝ) (hγ : 0 < γ) :
    let P := Nat.primesLE y
    let L := P \ small y
    let b := clip K (center P (goodWeight u) - a)
    U ^ 2 ≤ 4 * (U * centered (small y) (goodWeight u) n) +
      8 * (centered L (goodWeight u) n) ^ 2 + γ * (centered (small y) (goodWeight u) n) ^ 2 +
      (8 + 4 / γ) * ((U - (clip K ((∑ p ∈ n.primeFactors, u p) - a) - b)) ^ 2 +
        (U ^ 2 * divisorSum (small y) (badWeight u) n + U ^ 2 * divisorSum L (badWeight u) n)) := by
  dsimp only
  rw [← mul_add]
  apply upper_pointwise _ _ _ _ _ _ hγ
    (add_nonneg (badCount_nonneg _ _ _) (badCount_nonneg _ _ _))
  have hd (w : ℕ → ℝ) : divisorSum (Nat.primesLE y) w n =
      divisorSum (small y) w n + divisorSum (Nat.primesLE y \ small y) w n :=
    (sum_sdiff (small_subset y) (f := fun p => if p ∣ n then w p else 0)).symm.trans (add_comm _ _)
  by_cases h : ∀ p ∈ Nat.primesLE y, p ∣ n → |u p| ≤ 1
  · left
    have hu : (∑ p ∈ n.primeFactors, u p) = divisorSum (Nat.primesLE y) (goodWeight u) n := by
      rw [← divisorSum_good_bad _ _ _ h]
      symm
      simpa only [Nat.floor_natCast] using
        divisorSum_eq_primeFactors u y n (mem_Ioc.1 hn).1 (by simpa using (mem_Ioc.1 hn).2)
    have hc : center (Nat.primesLE y) (goodWeight u) =
        center (small y) (goodWeight u) + center (Nat.primesLE y \ small y) (goodWeight u) :=
      (sum_sdiff (small_subset y) (f := fun p => goodWeight u p / (p : ℝ))).symm.trans
        (add_comm _ _)
    rw [hu]
    convert clip_displacement K (center (Nat.primesLE y) (goodWeight u) - a)
      (centered (small y) (goodWeight u) n + centered (Nat.primesLE y \ small y) (goodWeight u) n)
      using 1 <;>
      rw [show divisorSum (Nat.primesLE y) (goodWeight u) n - a =
        center (Nat.primesLE y) (goodWeight u) - a +
          (centered (small y) (goodWeight u) n + centered (Nat.primesLE y \ small y) (goodWeight u) n) by
            rw [hd, hc]; unfold centered center; ring]
  · right
    push Not at h
    obtain ⟨p, hp, hn, hb⟩ := h
    rw [← hd]
    exact one_le_badCount _ _ _ _ hp hn (not_le.mpr hb)

/-- The variance of a slowly varying clipped sum forces a positive capped mass
above the small-prime cutoff. -/
theorem upper (ht : SmallTest) (c K : ℝ) (hc : 0 < c) (hK : 1 < K) :
    ∀ᶠ M : ℝ in 𝓝[>] 0, ∃ d : ℝ, 0 < d ∧
      ∀ (Y : ℕ → ℕ) (G u : ℕ → ℕ → ℝ) (a : ℕ → ℝ),
        Tendsto Y atTop atTop → (∀ i n, |G i n| ≤ K) →
        Tendsto (fun i => totalVariation (G i) (Y i + 1) / (Y i : ℝ)) atTop (𝓝 0) →
        (∀ᶠ i in atTop, mass (Nat.primesLE (Y i)) (u i) ≤ M) →
        Tendsto (fun i => avg (Y i)
          (fun n => (G i n - clip K ((∑ p ∈ n.primeFactors, u i p) - a i)) ^ 2)) atTop (𝓝 0) →
        ∀ᶠ i in atTop, c * M ≤ variance (Y i) (G i) →
          d ≤ mass (Nat.primesLE (Y i) \ small (Y i)) (u i) := by
  obtain ⟨C, hC, hTK⟩ := TK.stronglyAdditive_second_moment_elementary
  let γ := c / (8 * C)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let D := 8 + 4 / γ
  have hD : 0 < D := by dsimp [D]; positivity
  let Q := 8 * C + D * (4 * K ^ 2)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hDK : Tendsto (fun M : ℝ => D * M) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (show Tendsto (fun M : ℝ => M) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul D
  filter_upwards [self_mem_nhdsWithin, hDK.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with M hM hDM
  have hM : 0 < M := hM
  let d := c * M / (8 * Q)
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d, hd, ?_⟩
  intro Y G u a hY hG hTV hmass herr
  let P (i : ℕ) := Nat.primesLE (Y i)
  let S (i : ℕ) := small (Y i)
  let L (i : ℕ) := P i \ S i
  let w (i : ℕ) := goodWeight (u i)
  let v (i : ℕ) := badWeight (u i)
  let b (i : ℕ) := clip K (center (P i) (w i) - a i)
  let U (i n : ℕ) := G i n - b i
  let Z (i : ℕ) := avg (Y i) (fun n => U i n ^ 2)
  let A (i : ℕ) := mass (L i) (u i)
  have hK0 : 0 < K := zero_lt_one.trans hK
  have hU (i n : ℕ) : |U i n| ≤ 2 * K := by
    calc
      _ ≤ |G i n| + |b i| := abs_sub _ _
      _ ≤ _ := by linarith [hG i n, abs_clip_le hK0.le (center (P i) (w i) - a i)]
  have hUsq (i n : ℕ) : U i n ^ 2 ≤ 4 * K ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hU i n) 2
    rw [sq_abs] at h
    nlinarith only [h]
  have hTVU (i : ℕ) : totalVariation (U i) (Y i + 1) = totalVariation (G i) (Y i + 1) := by
    apply sum_congr rfl
    intro n _
    simp [U, sub_sub_sub_cancel_right]
  have htU : Tendsto (fun i => totalVariation (U i) (Y i + 1) / (Y i : ℝ)) atTop (𝓝 0) := by
    simpa only [hTVU] using hTV
  have htUsq : Tendsto (fun i => totalVariation (fun n => U i n ^ 2) (Y i + 1) / (Y i : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun i => (2 * (2 * K)) * (totalVariation (U i) (Y i + 1) / (Y i : ℝ)))
    · exact Eventually.of_forall fun i => div_nonneg (totalVariation_nonneg _ _) (Nat.cast_nonneg _)
    · apply Eventually.of_forall
      intro i
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (shifted_sq_variation _ _ (hU i) _)
        (Nat.cast_nonneg _)
    · simpa only [mul_zero] using htU.const_mul (2 * (2 * K))
  have hsmallMass : ∀ᶠ i in atTop, mass (S i) (u i) ≤ M :=
    hmass.mono fun i hi => (mass_mono _ (small_subset (Y i))).trans hi
  have hsmallGood := ht Y U w (2 * K) 1 M hY (by positivity) one_pos hM
    (Eventually.of_forall hU) htU (Eventually.of_forall fun i p _ => goodWeight_abs (u i) p)
    (hsmallMass.mono fun i hi => (goodWeight_mass (S i) (u i)).trans hi)
  have hsmallBad := ht Y (fun i n => U i n ^ 2) v (4 * K ^ 2) 1 M hY (by positivity) one_pos hM
    (Eventually.of_forall fun i n => by rw [abs_of_nonneg (sq_nonneg _)]; exact hUsq i n)
    htUsq (Eventually.of_forall fun i p _ => badWeight_abs (u i) p)
    (hsmallMass.mono fun i hi => by
      convert (badWeight_mass (S i) (u i)).trans hi using 1
      apply sum_congr rfl
      intro p _
      unfold v badWeight
      split_ifs <;> norm_num)
  have herrSum := (hsmallGood.const_mul 4).add ((herr.add hsmallBad).const_mul D)
  simp only [mul_zero, add_zero] at herrSum
  have hnoise : ∀ᶠ i in atTop,
      4 * avg (Y i) (fun n => U i n * centered (S i) (w i) n) +
      D * (avg (Y i) (fun n => (G i n - clip K ((∑ p ∈ n.primeFactors, u i p) - a i)) ^ 2) +
        avg (Y i) (fun n => U i n ^ 2 * centered (S i) (v i) n)) < c * M / 8 :=
    herrSum.eventually (eventually_lt_nhds (by positivity))
  filter_upwards [hY.eventually (eventually_gt_atTop (0 : ℕ)), hsmallMass, hnoise] with i hy hm hn
  have hgoodS := (avg_centered_sq_le_mass C hC.le hTK (Y i) hy (S i) (small_subset _) (u i)).trans
    (mul_le_mul_of_nonneg_left hm hC.le)
  have hgoodL := avg_centered_sq_le_mass C hC.le hTK (Y i) hy (L i) sdiff_subset (u i)
  have hbadS : avg (Y i) (fun n => U i n ^ 2 * divisorSum (S i) (v i) n) ≤
      avg (Y i) (fun n => U i n ^ 2 * centered (S i) (v i) n) + M * Z i := by
    have he : (fun n => U i n ^ 2 * divisorSum (S i) (v i) n) =
        fun n => U i n ^ 2 * centered (S i) (v i) n + center (S i) (v i) * U i n ^ 2 := by
      funext n
      unfold centered center
      ring
    rw [he, avg_add, avg_const_mul]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
      ((badWeight_mass (S i) (u i)).trans hm) (avg_nonneg _ fun _ => sq_nonneg _))
  have hbadL : avg (Y i) (fun n => U i n ^ 2 * divisorSum (L i) (v i) n) ≤ 4 * K ^ 2 * A i := by
    calc
      _ ≤ avg (Y i) (fun n => (4 * K ^ 2) * divisorSum (L i) (v i) n) :=
        avg_mono_on _ fun n _ => mul_le_mul_of_nonneg_right (hUsq i n) (badCount_nonneg _ _ _)
      _ ≤ _ := by
        rw [avg_const_mul]
        exact mul_le_mul_of_nonneg_left (avg_badCount_le_mass (Y i) (L i) (u i)) (by positivity)
  have hmain := avg_mono_on (Y i) (fun n hn => pointwise_at_cutoff (Y i) n hn (u i) K (a i) γ (U i n) hγ)
  change Z i ≤ avg (Y i) (fun n => 4 * (U i n * centered (S i) (w i) n) +
    8 * (centered (L i) (w i) n) ^ 2 + γ * (centered (S i) (w i) n) ^ 2 +
    D * ((U i n - (clip K ((∑ p ∈ n.primeFactors, u i p) - a i) - b i)) ^ 2 +
      (U i n ^ 2 * divisorSum (S i) (v i) n + U i n ^ 2 * divisorSum (L i) (v i) n))) at hmain
  simp only [U, sub_sub_sub_cancel_right] at hmain
  change Z i ≤ _ at hmain
  simp only [avg_add, avg_const_mul] at hmain
  have hγC : γ * C = c / 8 := by dsimp [γ]; field_simp
  have hQd : Q * d = c * M / 8 := by dsimp [d]; field_simp
  have hZ : 0 ≤ Z i := avg_nonneg _ fun _ => sq_nonneg _
  have hlin : Z i ≤ (D * M) * Z i + (c * M / 8) + Q * A i + (c * M / 8) := by
    have h₁ := mul_le_mul_of_nonneg_left hgoodS hγ.le
    have h₂ := mul_le_mul_of_nonneg_left hgoodL (by norm_num : (0 : ℝ) ≤ 8)
    have h₃ := mul_le_mul_of_nonneg_left hbadS hD.le
    have h₄ := mul_le_mul_of_nonneg_left hbadL hD.le
    dsimp only [Q]
    have hg : γ * (C * M) = c * M / 8 := by rw [← mul_assoc, hγC]; ring
    rw [hg] at h₁
    linarith only [hmain, hn, h₁, h₂, h₃, h₄]
  intro hvar
  by_contra! hA
  have hbound := mul_le_mul_of_nonneg_right hDM.le hZ
  have hAd : Q * A i ≤ c * M / 8 := (mul_le_mul_of_nonneg_left hA.le hQ.le).trans_eq hQd
  have hvarZ : c * M ≤ Z i := hvar.trans (variance_le_shift_sq (Y i) hy (G i) (b i))
  linarith only [hlin, hbound, hAd, hvarZ, mul_pos hc hM]

end
end Erdos1122.Descent
