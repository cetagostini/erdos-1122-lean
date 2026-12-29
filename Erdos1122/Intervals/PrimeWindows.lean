/-
Apache-2.0 (see ../../LICENSES/Apache-2.0.txt). Adapted for Lean 4.37.1 from
CGandGameEngineLearner/goldbach-proofs@99902c2bc14b6f097f42b8fc63f0ecc4a78bc697,
lean/Conjectures/Erdos/P1122.lean by luo-xiaohui, lines 4–13, 18–98, 116–450.
Extracted sections, module boundaries and local API repairs for Erdős #1122.
-/
module

public import Erdos1122.Intervals.PrimeMeans

@[expose] public section

-- The short interval application follows Qiyuan Gu 2026, Almost everywhere
-- monotone additive functions and Erdős Problem 1122.

namespace P1122

open Finset Filter
open scoped Classical Topology

noncomputable section

def additiveOn (P : Finset ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors.filter (· ∈ P), a p

def primeMeanOn (P : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ p ∈ P, a p / (p : ℝ)

def primeVarianceOn (P : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ p ∈ P, (a p)^2 / (p : ℝ)

def truncatedAdditive (X : ℕ) (a : ℕ → ℝ) : ℕ → ℝ :=
  additiveOn (Nat.primesLE X) a

def primeMean (X : ℕ) (a : ℕ → ℝ) : ℝ :=
  primeMeanOn (Nat.primesLE X) a

def primeVariance (X : ℕ) (a : ℕ → ℝ) : ℝ :=
  primeVarianceOn (Nat.primesLE X) a

def shortAverage (H : ℕ) (z : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / (H : ℝ)) * ∑ h ∈ range H, z (n + (h + 1))

@[simp] theorem additiveOn_zero (P : Finset ℕ) (a : ℕ → ℝ) :
    additiveOn P a 0 = 0 := by simp [additiveOn]

@[simp] theorem additiveOn_one (P : Finset ℕ) (a : ℕ → ℝ) :
    additiveOn P a 1 = 0 := by simp [additiveOn]

theorem additiveOn_coprime (P : Finset ℕ) (a : ℕ → ℝ) {m n : ℕ}
    (hcop : m.Coprime n) :
    additiveOn P a (m*n) = additiveOn P a m + additiveOn P a n := by
  classical
  unfold additiveOn
  rw [hcop.primeFactors_mul, filter_union,
    sum_union (hcop.disjoint_primeFactors.mono (filter_subset _ _) (filter_subset _ _))]

theorem additiveOn_eq_sum_dvd {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    additiveOn P a n = ∑ p ∈ P.filter (· ∣ n), a p := by
  classical
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [mem_filter, Nat.mem_primeFactors]
  exact ⟨fun h => ⟨h.2,h.1.2.1⟩, fun h => ⟨⟨hP p h.1,h.2,hn.ne'⟩,h.1⟩⟩

theorem additiveOn_partition (P : Finset ℕ) (s : ℕ → Prop) [DecidablePred s]
    (a : ℕ → ℝ) (n : ℕ) :
    additiveOn (P.filter s) a n + additiveOn (P.filter fun p => ¬s p) a n =
      additiveOn P a n := by
  classical
  have hfilter (r : ℕ → Prop) [DecidablePred r] :
      n.primeFactors.filter (· ∈ P.filter r) =
        (n.primeFactors.filter (· ∈ P)).filter r := by
    ext q
    simp only [mem_filter]
    tauto
  unfold additiveOn
  rw [hfilter s,hfilter (fun p => ¬s p)]
  exact sum_filter_add_sum_filter_not (n.primeFactors.filter (· ∈ P)) s a

theorem shortAverage_add (H : ℕ) (z w : ℕ → ℝ) (n : ℕ) :
    shortAverage H (fun m => z m + w m) n =
      shortAverage H z n + shortAverage H w n := by
  simp only [shortAverage, sum_add_distrib, mul_add]

theorem primeVarianceOn_nonneg (P : Finset ℕ) (a : ℕ → ℝ) :
    0 ≤ primeVarianceOn P a :=
  sum_nonneg (fun _ _ => by positivity)

theorem primeVarianceOn_mono {P Q : Finset ℕ} (hPQ : P ⊆ Q) (a : ℕ → ℝ) :
    primeVarianceOn P a ≤ primeVarianceOn Q a :=
  sum_le_sum_of_subset_of_nonneg hPQ (fun _ _ _ => by positivity)

namespace PrimeSums

open OAI.JointDickman OAI.TwoPointCorrelations

theorem chebyshev :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ C * x / Real.log x :=
  chebyshevPrimeCountingInput

end PrimeSums

namespace SmallPrimes

open OAI.TwoPointCorrelations

private def divisorIndicator (p n : ℕ) : ℝ :=
  if p ∣ n then 1 else 0

private def centeredWindow (H p n : ℕ) : ℝ :=
  (∑ h ∈ range H, divisorIndicator p (n+(h+1)))/(H:ℝ) - 1/(p:ℝ)

private theorem sum_shift_discrepancy (L p h : ℕ) (hp : 0 < p) :
    |(∑ n ∈ range L, divisorIndicator p (n+h)) - (L:ℝ)/p| ≤ 1 := by
  let : NeZero p := ⟨hp.ne'⟩
  convert residueCount_discrepancy (h : ZMod p) 0 L using 2
  simp only [residueCount, Nat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro n _
  simp only [divisorIndicator, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  congr 1
  rw [add_comm, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]

private theorem sum_two_shifts_discrepancy (L p q h k : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q) :
    |(∑ n ∈ range L, divisorIndicator p (n+h) * divisorIndicator q (n+k)) -
      (L:ℝ)/(p*q)| ≤ 1 := by
  let a := p - Nat.mod h p
  let b := q - Nat.mod k q
  have ha : a+h ≡ 0 [MOD p] := by
    have hh := (Nat.ModEq.refl a).add (Nat.mod_modEq h p).symm
    have he : a + Nat.mod h p = p := Nat.sub_add_cancel (Nat.mod_lt h hp).le
    change a+h ≡ a+Nat.mod h p [MOD p] at hh
    rw [he] at hh
    exact hh.trans Nat.modulus_modEq_zero
  have hb : b+k ≡ 0 [MOD q] := by
    have hh := (Nat.ModEq.refl b).add (Nat.mod_modEq k q).symm
    have he : b + Nat.mod k q = q := Nat.sub_add_cancel (Nat.mod_lt k hq).le
    change b+k ≡ b+Nat.mod k q [MOD q] at hh
    rw [he] at hh
    exact hh.trans Nat.modulus_modEq_zero
  let r := (Nat.chineseRemainder hpq a b).val
  have hr := (Nat.chineseRemainder hpq a b).property
  let : NeZero (p*q) := ⟨(Nat.mul_pos hp hq).ne'⟩
  have hcount : (∑ n ∈ range L, divisorIndicator p (n+h) * divisorIndicator q (n+k)) =
      (residueCount (0 : ZMod (p*q)) L (r : ZMod (p*q)) : ℝ) := by
    simp only [residueCount,Nat.cast_sum,zero_add]
    apply sum_congr rfl
    intro n _
    have h₁ : p ∣ n+h ↔ n ≡ a [MOD p] :=
      ⟨fun hd => Nat.ModEq.add_right_cancel' h
        ((Nat.modEq_zero_iff_dvd.mpr hd).trans ha.symm),
        fun hd => Nat.modEq_zero_iff_dvd.mp ((hd.add_right h).trans ha)⟩
    have h₂ : q ∣ n+k ↔ n ≡ b [MOD q] :=
      ⟨fun hd => Nat.ModEq.add_right_cancel' k
        ((Nat.modEq_zero_iff_dvd.mpr hd).trans hb.symm),
        fun hd => Nat.modEq_zero_iff_dvd.mp ((hd.add_right k).trans hb)⟩
    have h₃ : ((n : ZMod (p*q)) = (r : ZMod (p*q))) ↔
        (p ∣ n+h ∧ q ∣ n+k) := by
      rw [ZMod.natCast_eq_natCast_iff, h₁, h₂]
      constructor
      · intro hn
        exact ⟨(hn.of_dvd (dvd_mul_right p q)).trans hr.1,
          (hn.of_dvd (dvd_mul_left q p)).trans hr.2⟩
      · intro hn
        exact Nat.chineseRemainder_modEq_unique hpq
          hn.1 hn.2
    simp only [divisorIndicator,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,h₃]
    split_ifs <;> simp_all
  rw [hcount]
  simpa only [Nat.cast_mul] using residueCount_discrepancy (0 : ZMod (p*q)) (r : ZMod (p*q)) L

private theorem centeredWindow_abs {H p n : ℕ} (hH : 0 < H) (hp : 0 < p) :
    |centeredWindow H p n| ≤ 1/(H:ℝ) := by
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have h := sum_shift_discrepancy H p (n+1) hp
  simp_rw [show ∀ j : ℕ, j+(n+1) = n+(j+1) by intro j; omega] at h
  unfold centeredWindow
  rw [show (1/(p:ℝ)) = ((H:ℝ)/p)/H by field_simp, ← sub_div, abs_div,
    abs_of_pos hHr]
  exact div_le_div_of_nonneg_right h hHr.le

private theorem centeredWindow_diag {H p : ℕ} (hH : 0 < H) (hp : 0 < p) (L : ℕ) :
    (∑ n ∈ range L, (centeredWindow H p n)^2) ≤ 2*(L:ℝ)/(H*p)+1 := by
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  let count n := ∑ h ∈ range H, divisorIndicator p (n+(h+1))
  have hcount (n : ℕ) : 0 ≤ count n := sum_nonneg (fun _ _ => by
    unfold divisorIndicator
    split_ifs <;> norm_num)
  have hm : (∑ n ∈ range L, count n) ≤ (H:ℝ)*((L:ℝ)/p+1) := by
    unfold count
    rw [sum_comm]
    calc
      _ ≤ ∑ _h ∈ range H, ((L:ℝ)/p+1) := sum_le_sum fun h _ =>
        by linarith [(abs_le.mp (sum_shift_discrepancy L p (h+1) hp)).2]
      _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]
  have he (n : ℕ) :
      |centeredWindow H p n| ≤ count n/H+1/(p:ℝ) := by
    exact (abs_sub _ _).trans_eq (by
      change |count n/H| + |1/(p:ℝ)| = _
      rw [abs_of_nonneg (div_nonneg (hcount n) hHr.le), abs_of_nonneg (by positivity)])
  calc
    _ ≤ ∑ n ∈ range L, (1/(H:ℝ))*(count n/H+1/(p:ℝ)) := by
      apply sum_le_sum
      intro n _
      rw [← sq_abs]
      simpa only [pow_two] using mul_le_mul (centeredWindow_abs hH hp) (he n)
        (abs_nonneg _) (by positivity)
    _ = (1/(H:ℝ))*((∑ n ∈ range L,count n)/H+(L:ℝ)/p) := by
      rw [← mul_sum, sum_add_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ (1/(H:ℝ))*(((H:ℝ)*((L:ℝ)/p+1))/H+(L:ℝ)/p) := by
      gcongr
    _ = 2*(L:ℝ)/(H*p)+1/H := by field_simp; ring
    _ ≤ _ := by
      have h₁ : (1:ℝ) ≤ H := by exact_mod_cast hH
      linarith [(div_le_one hHr).mpr h₁]

private theorem sum_centered_product (S : Finset ℕ) (f g : ℕ → ℝ) (u v : ℝ) :
    (∑ n ∈ S, (f n-u)*(g n-v)) =
      (∑ n ∈ S, f n*g n)-u*(∑ n ∈ S, g n)-
        ((∑ n ∈ S, f n)*v-(S.card:ℝ)*(u*v)) := by
  simp only [sub_mul,mul_sub,sum_sub_distrib,sum_mul,mul_sum,sum_const,nsmul_eq_mul]

private theorem centered_product_algebra {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (F G J M : ℝ) :
    J-(1/p)*G-(F*(1/q)-M*((1/p)*(1/q))) =
      (J-M/(p*q))-(F-M/p)/q-(G-M/q)/p := by
  field_simp [hp.ne',hq.ne']
  ring

private theorem abs_div_le_one_of_one_le {u v : ℝ} (hu : |u| ≤ 1) (hv : 1 ≤ v) :
    |u/v| ≤ 1 := by
  have hv' : 0 < v := zero_lt_one.trans_le hv
  rw [abs_div, abs_of_pos hv']
  exact (div_le_one hv').mpr (hu.trans hv)

private theorem abs_sub_sub_le_three {u v w : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    |u-v-w| ≤ 3 := by
  calc
    _ ≤ |u-v|+|w| := abs_sub (u-v) w
    _ ≤ (|u|+|v|)+|w| := add_le_add (abs_sub u v) le_rfl
    _ ≤ 3 := by linarith only [hu,hv,hw]

private theorem sum_centered_product_le (S : Finset ℕ) (f g : ℕ → ℝ)
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hf : |(∑ n ∈ S, f n) - (S.card:ℝ)/p| ≤ 1)
    (hg : |(∑ n ∈ S, g n) - (S.card:ℝ)/q| ≤ 1)
    (hfg : |(∑ n ∈ S, f n*g n) - (S.card:ℝ)/(p*q)| ≤ 1) :
    |∑ n ∈ S, (f n-1/p)*(g n-1/q)| ≤ 3 := by
  have hpR : 0 < p := zero_lt_one.trans_le hp
  have hqR : 0 < q := zero_lt_one.trans_le hq
  rw [sum_centered_product S f g (1/p) (1/q), centered_product_algebra hpR hqR]
  exact abs_sub_sub_le_three hfg (abs_div_le_one_of_one_le hf hq) (abs_div_le_one_of_one_le hg hp)

private theorem centered_shift_product {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p.Coprime q) (L h k : ℕ) :
    |∑ n ∈ range L, (divisorIndicator p (n+h)-1/(p:ℝ)) *
      (divisorIndicator q (n+k)-1/(q:ℝ))| ≤ 3 := by
  have hp₁ : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
  apply sum_centered_product_le (range L) (fun n => divisorIndicator p (n+h))
    (fun n => divisorIndicator q (n+k)) hp₁ hq₁ <;> simp only [card_range]
  · exact sum_shift_discrepancy L p h hp
  · exact sum_shift_discrepancy L q k hq
  · exact sum_two_shifts_discrepancy L p q h k hp hq hpq

set_option maxHeartbeats 400000 in
private theorem centeredWindow_offDiag {H p q : ℕ}
    (hH : 0 < H) (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q) (L : ℕ) :
    |∑ n ∈ range L, centeredWindow H p n * centeredWindow H q n| ≤ 3 := by
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  let v (p n h : ℕ) := divisorIndicator p (n+(h+1))-1/(p:ℝ)
  have hw (p n : ℕ) : centeredWindow H p n = (∑ h ∈ range H, v p n h)/H := by
    simp only [centeredWindow,v,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    field_simp
  have hid : (∑ n ∈ range L, centeredWindow H p n * centeredWindow H q n) =
      (∑ h ∈ range H, ∑ k ∈ range H, ∑ n ∈ range L, v p n h * v q n k)/(H:ℝ)^2 := by
    simp_rw [hw, div_mul_div_comm, sum_mul_sum, ← sum_div, ← pow_two]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  rw [hid, abs_div, abs_of_nonneg (sq_nonneg (H:ℝ))]
  apply (div_le_iff₀ (sq_pos_of_pos hHr)).mpr
  calc
    _ ≤ ∑ h ∈ range H, ∑ k ∈ range H,
      |∑ n ∈ range L, v p n h * v q n k| := by
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _h ∈ range H, ∑ _k ∈ range H, (3:ℝ) := by
      exact sum_le_sum fun h _ => sum_le_sum fun k _ =>
        centered_shift_product hp hq hpq L (h+1) (k+1)
    _ = _ := by simp; ring

theorem variance_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (a : ℕ → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (ha : ∀ p ∈ P, |a p| ≤ K)
    {H X : ℕ} (hH : 0 < H) :
    (∑ n ∈ Icc H X, (shortAverage H (additiveOn P a) n-primeMeanOn P a)^2) ≤
      2*(X+1:ℝ)/(H:ℝ)*primeVarianceOn P a + 3*K^2*(P.card:ℝ)^2 := by
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  let B (n : ℕ) := ∑ p ∈ P, a p * centeredWindow H p n
  have hB (n : ℕ) : shortAverage H (additiveOn P a) n-primeMeanOn P a = B n := by
    have hz (h : ℕ) : additiveOn P a (n+(h+1)) =
        ∑ p ∈ P, a p * divisorIndicator p (n+(h+1)) := by
      rw [additiveOn_eq_sum_dvd hP a (by omega),sum_filter]
      exact sum_congr rfl (fun p _ => by unfold divisorIndicator; split_ifs <;> simp)
    simp_rw [shortAverage,hz,primeMeanOn,B,centeredWindow,mul_sub,
      sum_sub_distrib,mul_sum]
    rw [sum_comm (s := range H)]
    apply congrArg₂ (· - ·)
    · apply sum_congr rfl
      intro p _
      rw [← mul_sum, ← mul_sum]
      ring
    · apply sum_congr rfl
      intro p _
      ring
  calc
    _ = ∑ n ∈ Icc H X, (B n)^2 := by simp_rw [hB]
    _ ≤ ∑ n ∈ range (X+1), (B n)^2 := by
      exact sum_le_sum_of_subset_of_nonneg
        (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2))
        (fun _ _ _ => sq_nonneg _)
    _ = ∑ p ∈ P, ∑ q ∈ P, a p*a q *
        ∑ n ∈ range (X+1), centeredWindow H p n * centeredWindow H q n := by
      unfold B
      simp_rw [pow_two, sum_mul_sum]
      rw [sum_comm (s := range (X+1))]
      apply sum_congr rfl
      intro p _
      rw [sum_comm (s := range (X+1))]
      apply sum_congr rfl
      intro q _
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ ∑ p ∈ P, ∑ q ∈ P,
        ((if p=q then 2*(X+1:ℝ)/(H:ℝ)*(a p)^2/p else 0)+3*K^2) := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      by_cases he : p=q
      · subst q
        rw [ite_eq_left rfl, ← pow_two]
        simp_rw [← pow_two]
        have hh := mul_le_mul_of_nonneg_left (centeredWindow_diag hH (hP p hp).pos (X+1))
          (sq_nonneg (a p))
        have ha₂ := pow_le_pow_left₀ (abs_nonneg (a p)) (ha p hp) 2
        rw [sq_abs] at ha₂
        push_cast at hh
        have hid : (a p)^2*(2*(X+1:ℝ)/(H*p)+1) =
            2*(X+1:ℝ)/H*(a p)^2/p+(a p)^2 := by ring
        rw [hid] at hh
        nlinarith only [hh,ha₂,sq_nonneg K]
      · rw [ite_eq_right he,zero_add]
        have hcop := (Nat.coprime_primes (hP p hp) (hP q hq)).mpr he
        have hh := centeredWindow_offDiag hH (hP p hp).pos (hP q hq).pos hcop (X+1)
        calc
          _ ≤ |a p*a q*∑ n ∈ range (X+1), centeredWindow H p n * centeredWindow H q n| :=
            le_abs_self _
          _ ≤ _ := by
            rw [abs_mul,abs_mul]
            simpa only [pow_two,mul_comm (K*K) (3:ℝ)] using
              mul_le_mul (mul_le_mul (ha p hp) (ha q hq) (abs_nonneg _) hK) hh
                (abs_nonneg _) (by positivity : 0 ≤ K*K)
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq, sum_ite_mem, inter_self, sum_const,
        nsmul_eq_mul, primeVarianceOn]
      rw [mul_sum]
      simp_rw [mul_div_assoc (2*(X+1:ℝ)/(H:ℝ))]
      ring

def band (X : ℕ) : Finset ℕ :=
  (Nat.primesLE X).filter fun p => (p:ℝ) ≤ (X:ℝ)^(1/4:ℝ)

theorem small_eventual {K V ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε)
    {H : ℕ} (hH : 0 < H) (hsize : 8*V ≤ ε*(H:ℝ)) :
    ∀ᶠ X : ℕ in atTop, ∀ a : ℕ → ℝ, (∀ p ∈ Nat.primesLE X, |a p| ≤ K) →
      primeVariance X a ≤ V →
      (1/(X:ℝ))*(∑ n ∈ Icc H X,
        (shortAverage H (additiveOn (band X) a) n-primeMeanOn (band X) a)^2) < ε := by
  have htail : Tendsto (fun X : ℕ => 3*K^2*(X:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp
        tendsto_natCast_atTop_atTop).const_mul (3*K^2)
  filter_upwards [htail.eventually (eventually_lt_nhds (show 0 < ε/2 by positivity)),
    eventually_gt_atTop (0:ℕ)] with X htailX hX
  intro a ha hv
  have hXr : (0:ℝ) < X := by exact_mod_cast hX
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hsub : band X ⊆ Nat.primesLE X := filter_subset _ _
  have hP (p : ℕ) (hp : p ∈ band X) : p.Prime := (Nat.mem_primesLE.mp (hsub hp)).2
  have hv' := (primeVarianceOn_mono hsub a).trans hv
  have hcard : ((band X).card:ℝ) ≤ (X:ℝ)^(1/4:ℝ) := by
    have hc : (band X).card ≤ ⌊(X:ℝ)^(1/4:ℝ)⌋₊ := by
      calc
        _ ≤ (Icc 1 ⌊(X:ℝ)^(1/4:ℝ)⌋₊).card := card_le_card fun p hp =>
          mem_Icc.mpr ⟨(hP p hp).pos, Nat.le_floor (mem_filter.mp hp).2⟩
        _ = _ := by simp [Nat.card_Icc]
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  have hcardSq : ((band X).card:ℝ)^2 ≤ (X:ℝ)^(1/2:ℝ) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2).trans_eq ?_
    rw [← Real.rpow_mul_natCast hXr.le]
    norm_num
  have hdiag : (2*(X+1:ℝ)/(H:ℝ)*primeVarianceOn (band X) a)/(X:ℝ) ≤ ε/2 := by
    calc
      _ ≤ (4*(X:ℝ)/(H:ℝ)*V)/(X:ℝ) := by
        apply div_le_div_of_nonneg_right _ hXr.le
        exact mul_le_mul (div_le_div_of_nonneg_right (by linarith only [hX1]) hHr.le)
          hv' (primeVarianceOn_nonneg _ _) (by positivity)
      _ = 4*V/(H:ℝ) := by field_simp
      _ ≤ _ := (div_le_iff₀ hHr).mpr (by linarith only [hsize])
  have hoff : (3*K^2*((band X).card:ℝ)^2)/(X:ℝ) < ε/2 := by
    calc
      _ ≤ (3*K^2*(X:ℝ)^(1/2:ℝ))/(X:ℝ) := by gcongr
      _ = 3*K^2*(X:ℝ)^(-(1/2:ℝ)) := by
        rw [div_eq_iff hXr.ne']
        have hpow : (X:ℝ)^(1/2:ℝ) = (X:ℝ)^(-(1/2:ℝ))*(X:ℝ) := by
          calc
            _ = (X:ℝ)^(-(1/2:ℝ)+1) := by congr 1; norm_num
            _ = (X:ℝ)^(-(1/2:ℝ))*(X:ℝ)^(1:ℝ) := Real.rpow_add hXr _ _
            _ = _ := by rw [Real.rpow_one]
        rw [hpow, ← mul_assoc]
      _ < _ := htailX
  simp only [one_div_mul_eq_div]
  calc
    _ ≤ (2*(X+1:ℝ)/(H:ℝ)*primeVarianceOn (band X) a +
        3*K^2*((band X).card:ℝ)^2)/(X:ℝ) :=
      div_le_div_of_nonneg_right (variance_bound (band X) hP a hK
        (fun p hp => ha p (hsub hp)) hH) hXr.le
    _ < ε := by rw [add_div]; linarith only [hdiag, hoff]

end SmallPrimes

end

end P1122
