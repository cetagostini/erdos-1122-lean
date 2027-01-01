module

public import Erdos1122.Descent.Setup

@[expose] public section

namespace Erdos1122.Descent

open Finset Filter Real Topology Statements

set_option autoImplicit false
noncomputable section

private theorem small_prime {Y p : ℕ} (hp : p ∈ small Y) : p.Prime :=
  Nat.prime_of_mem_primesLE (mem_filter.mp hp).1

private theorem small_card_sq {Y : ℕ} : ((small Y).card : ℝ)^2 ≤ (Y : ℝ)^(1/2:ℝ) := by
  have hcard : ((small Y).card : ℝ) ≤ (Y : ℝ)^(1/4:ℝ) := by
    have hc : (small Y).card ≤ ⌊(Y:ℝ)^(1/4:ℝ)⌋₊ := by
      calc
        _ ≤ (Icc 1 ⌊(Y:ℝ)^(1/4:ℝ)⌋₊).card := card_le_card fun p hp =>
          mem_Icc.mpr ⟨(small_prime hp).pos, Nat.le_floor (mem_filter.mp hp).2⟩
        _ = _ := by simp [Nat.card_Icc]
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2).trans_eq ?_
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg Y)]
  norm_num

private theorem centered_abs_le {P : Finset ℕ} {a : ℕ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (ha : ∀ p ∈ P, |a p| ≤ L) (n : ℕ) :
    |centered P a n| ≤ 2 * L * (P.card : ℝ) := by
  unfold centered
  calc
    _ ≤ |divisorSum P a n| + |∑ p ∈ P, a p / (p : ℝ)| := abs_sub _ _
    _ ≤ (∑ _p ∈ P, L) + ∑ _p ∈ P, L := by
      apply add_le_add
      · unfold divisorSum
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
        split_ifs <;> simp [ha p hp, hL]
      · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
        by_cases hp0 : p = 0
        · simp [hp0, hL]
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.pos_of_ne_zero hp0
        rw [abs_div, abs_of_nonneg (show (0:ℝ) ≤ p from Nat.cast_nonneg p)]
        exact (div_le_iff₀ (zero_lt_one.trans_le hp1)).2
          ((ha p hp).trans (by simpa using mul_le_mul_of_nonneg_left hp1 hL))
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

private theorem centered_second_moment : ∃ C : ℝ, 0 < C ∧
    ∀ (Y : ℕ) (P : Finset ℕ) (a : ℕ → ℝ), 0 < Y → P ⊆ Nat.primesLE Y →
      avg Y (fun n => (centered P a n)^2) ≤ C * ∑ p ∈ P, (a p)^2 / (p : ℝ) := by
  obtain ⟨C, hC, hTK⟩ := TK.stronglyAdditive_second_moment_elementary
  refine ⟨C, hC, ?_⟩
  intro Y P a hY hP
  let Q := Nat.primesLE Y
  let a' (p : ℕ) := if p ∈ P then a p else 0
  let f := divisorSum Q a'
  have hprime (p : ℕ) (hp : p ∈ Q) : f p = a' p :=
    (divisorSum_prime Q a' (fun _ hq => Nat.prime_of_mem_primesLE hq) p
      (Nat.prime_of_mem_primesLE hp)).trans (ite_eq_left hp)
  have hQP : Q.filter (· ∈ P) = P := by
    ext p
    simp only [mem_filter]
    exact ⟨And.right, fun hp => ⟨hP hp, hp⟩⟩
  have hf (n : ℕ) : f n = divisorSum P a n := by
    simp only [f, divisorSum, a']
    conv_rhs => rw [← hQP, sum_filter]
    exact sum_congr rfl fun p _ => by by_cases hp : p ∈ P <;> simp [hp]
  have hcenter : primeCenter f (Y : ℝ) = ∑ p ∈ P, a p / (p : ℝ) := by
    unfold primeCenter
    rw [Nat.floor_natCast]
    change (∑ p ∈ Q, f p / (p : ℝ)) = _
    rw [← hQP, sum_filter]
    exact sum_congr rfl fun p hp => by by_cases h : p ∈ P <;> simp [hprime p hp, a', h]
  have hmoment : primeMoment f (Y : ℝ) 2 = ∑ p ∈ P, (a p)^2 / (p : ℝ) := by
    unfold primeMoment
    rw [Nat.floor_natCast]
    change (∑ p ∈ Q, |f p|^2 / (p : ℝ)) = _
    rw [← hQP, sum_filter]
    exact sum_congr rfl fun p hp => by by_cases h : p ∈ P <;> simp [hprime p hp, a', h, sq_abs]
  have h := hTK f (divisorSum_stronglyAdditive Q a' (fun _ => Nat.prime_of_mem_primesLE))
    (Y : ℝ) (by exact_mod_cast hY)
  simpa only [initialMean, Nat.floor_natCast, hf, hcenter, hmoment, centered] using h

private def forwardTestWindow (H : ℕ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ range H, g (n + (j + 1))) / (H : ℝ)

private theorem small_window_sq {Y H : ℕ} {w : ℕ → ℝ} {L V : ℝ}
    (hY : 0 < Y) (hH : 0 < H) (hL : 0 ≤ L) (hw : ∀ p ∈ small Y, |w p| ≤ L)
    (hv : (∑ p ∈ small Y, (w p)^2 / (p : ℝ)) ≤ V) :
    (∑ n ∈ Icc H Y, (forwardTestWindow H (centered (small Y) w) n)^2) ≤
      4 * (Y : ℝ) / (H : ℝ) * V + 3 * L^2 * (Y : ℝ)^(1/2:ℝ) := by
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hY1 : (1:ℝ) ≤ Y := by exact_mod_cast hY
  have he (n : ℕ) : forwardTestWindow H (centered (small Y) w) n =
      P1122.shortAverage H (P1122.additiveOn (small Y) w) n - P1122.primeMeanOn (small Y) w := by
    have hdiv (j : ℕ) : divisorSum (small Y) w (n + (j + 1)) =
        P1122.additiveOn (small Y) w (n + (j + 1)) := by
      rw [P1122.additiveOn_eq_sum_dvd (fun _ => small_prime) w (by omega), sum_filter]
      rfl
    simp only [forwardTestWindow, centered, hdiv, sum_sub_distrib, sum_const,
      card_range, nsmul_eq_mul, P1122.shortAverage, P1122.primeMeanOn]
    field_simp
  simp_rw [he]
  calc
    _ ≤ 2 * (Y+1:ℝ) / (H:ℝ) * P1122.primeVarianceOn (small Y) w +
          3 * L^2 * ((small Y).card:ℝ)^2 :=
      P1122.SmallPrimes.variance_bound (small Y) (fun _ => small_prime) w hL hw hH
    _ ≤ _ := by
      apply add_le_add
      · exact mul_le_mul
          (div_le_div_of_nonneg_right (by linarith only [hY1]) hHr.le) hv
          (P1122.primeVarianceOn_nonneg _ _) (by positivity)
      · exact mul_le_mul_of_nonneg_left small_card_sq (by positivity)

private theorem test_young {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    |u * v| ≤ t * u^2 + v^2 / (4*t) := by
  rw [abs_mul]
  have he : (2*t * |u| - |v|)^2 = (4*t)*(t*u^2 - |u| * |v|) + v^2 := by
    rw [sub_sq, mul_pow, sq_abs, sq_abs]
    ring
  have h : |u| * |v| - t*u^2 ≤ v^2/(4*t) := by
    apply (le_div_iff₀ (show 0 < 4*t by positivity)).2
    linarith only [sq_nonneg (2*t * |u| - |v|), he]
  linarith only [h]

/-- Move each forward shift to the observable on the common interval. The
omitted endpoints have cardinality `2H`, and the shifted observable is
controlled by its total variation at the original cutoff. -/
private theorem test_pairing_bound {Y H : ℕ} {F R : ℕ → ℝ} {K B t : ℝ}
    (hH : 0 < H) (hY : 2*H + 1 ≤ Y) (hK : 0 ≤ K) (ht : 0 < t)
    (hF : ∀ n, |F n| ≤ K) (hR : ∀ n, |R n| ≤ B) :
    |∑ n ∈ Ioc 0 Y, F n * R n| ≤
      2 * (H:ℝ) * K * B + t * ((Y:ℝ) * K^2 + ∑ n ∈ Ioc 0 Y, (R n)^2) +
        (2 * K * ((H+1:ℕ):ℝ) * totalVariation F (Y+1) +
          ∑ n ∈ Icc H (Y-H-1), (forwardTestWindow H R n)^2) / (4*t) := by
  let S := Icc H (Y-H-1)
  let J := Ioc 0 Y
  let A := ∑ n ∈ J, F n * R n
  let D := 2 * (H:ℝ) * K * B + t * (∑ n ∈ J, (R n)^2) +
          (2 * K * ((H+1:ℕ):ℝ) * totalVariation F (Y+1)) / (4*t)
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have h4t : 0 < 4*t := by positivity
  have hSc : S.card = Y - 2*H := by
    simp only [S, Nat.card_Icc]; omega
  have hJc : J.card = Y := by simp [J]
  have hSrange : S ⊆ range (Y-H) := by
    intro n hn
    have hn' := (mem_Icc.mp hn).2
    exact mem_range.mpr (by omega)
  have hshift (j : ℕ) (hj : j ∈ range H) :
      |A - ∑ n ∈ S, F n * R (n + (j+1))| ≤ D := by
    have hj' := mem_range.mp hj
    let T := S.image (fun n => n + (j+1))
    have hinj : Set.InjOn (fun n : ℕ => n + (j+1)) S := fun _ _ _ _ h => Nat.add_right_cancel h
    have hTJ : T ⊆ J := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
      have hn' := mem_Icc.mp hn
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
    have hcomp : (J \ T).card = 2*H := by
      rw [card_sdiff_of_subset hTJ, show T.card = S.card from card_image_of_injOn hinj, hSc, hJc]
      omega
    have hboundary : |∑ n ∈ J \ T, F n * R n| ≤ 2 * (H:ℝ) * K * B := by
      calc
        _ ≤ ∑ _n ∈ J \ T, K * B := (abs_sum_le_sum_abs _ _).trans <|
          sum_le_sum fun n _ => by rw [abs_mul]; exact mul_le_mul (hF n) (hR n) (abs_nonneg _) hK
        _ = _ := by simp only [sum_const, hcomp, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
    have hsecond : (∑ n ∈ S, (R (n + (j+1)))^2) ≤ ∑ n ∈ J, (R n)^2 := by
      rw [← sum_image hinj (f := fun n => (R n)^2)]
      exact sum_le_sum_of_subset_of_nonneg hTJ (fun _ _ _ => sq_nonneg _)
    have hdiff : (∑ n ∈ S, (F (n + (j+1)) - F n)^2) ≤
        2 * K * ((H+1:ℕ):ℝ) * totalVariation F (Y+1) := by
      have hs := summed_displacement_le F (Y-H) (H+1) (j+1) (by omega)
      rw [show Y-H+(H+1) = Y+1 by omega] at hs
      calc
        _ ≤ ∑ n ∈ S, 2 * K * |F n - F (n + (j+1))| := by
          apply sum_le_sum
          intro n _
          rw [abs_sub_comm (F n), ← sq_abs (F (n + (j+1)) - F n), pow_two]
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          linarith only [abs_sub (F (n + (j+1))) (F n), hF n, hF (n + (j+1))]
        _ = 2 * K * ∑ n ∈ S, |F n - F (n + (j+1))| := by rw [mul_sum]
        _ ≤ 2 * K * (((H+1:ℕ):ℝ) * totalVariation F (Y+1)) := by
          refine mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hSrange
            (fun _ _ _ => abs_nonneg _)).trans hs) (by positivity)
        _ = _ := by ring
    have htransport : A - (∑ n ∈ S, F n * R (n+(j+1))) =
        (∑ n ∈ J \ T, F n * R n) +
          ∑ n ∈ S, R (n+(j+1)) * (F (n+(j+1)) - F n) := by
      have ha : A = (∑ n ∈ J \ T, F n * R n) + (∑ n ∈ S, F (n+(j+1)) * R (n+(j+1))) := by
        unfold A
        rw [← sum_image hinj (f := fun n => F n * R n)]
        exact (sum_sdiff hTJ).symm
      rw [ha, add_sub_assoc, ← sum_sub_distrib]
      congr 1
      exact sum_congr rfl fun n _ => by ring
    have hinterior : |∑ n ∈ S, R (n+(j+1)) * (F (n+(j+1)) - F n)| ≤
        t * (∑ n ∈ J, (R n)^2) + (2 * K * ((H+1:ℕ):ℝ) * totalVariation F (Y+1))/(4*t) := by
      calc
        _ ≤ ∑ n ∈ S, (t * (R (n+(j+1)))^2 + (F (n+(j+1)) - F n)^2 / (4*t)) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => test_young ht _ _)
        _ = t * (∑ n ∈ S, (R (n+(j+1)))^2) +
            (∑ n ∈ S, (F (n+(j+1)) - F n)^2) / (4*t) := by
          rw [sum_add_distrib, ← mul_sum, ← sum_div]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsecond ht.le)
          (div_le_div_of_nonneg_right hdiff h4t.le)
    rw [htransport]
    simpa only [D, add_assoc] using (abs_add_le ..).trans (add_le_add hboundary hinterior)
  let W := ∑ n ∈ S, F n * forwardTestWindow H R n
  have hWsum : W = (∑ j ∈ range H, ∑ n ∈ S, F n * R (n+(j+1))) / (H:ℝ) := by
    unfold W
    simp_rw [forwardTestWindow, ← mul_div_assoc, mul_sum, ← sum_div]
    rw [sum_comm]
  have hAW : A - W = (∑ j ∈ range H, (A - ∑ n ∈ S, F n * R (n+(j+1)))) / (H:ℝ) := by
    simp only [hWsum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [sub_div, mul_div_cancel_left₀ _ hHr.ne']
  have herr : |A-W| ≤ D := by
    rw [hAW, abs_div, abs_of_pos hHr]
    apply (div_le_iff₀ hHr).2
    calc
      _ ≤ ∑ _j ∈ range H, D := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hshift)
      _ = _ := by simp [mul_comm]
  have hW : |W| ≤ t * ((Y:ℝ)*K^2) + (∑ n ∈ S, (forwardTestWindow H R n)^2)/(4*t) := by
    unfold W
    calc
      _ ≤ ∑ n ∈ S, (t*K^2 + (forwardTestWindow H R n)^2/(4*t)) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
        apply (test_young ht _ _).trans
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ ht.le) le_rfl
        rw [← sq_abs (F n)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hF n) 2
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_div, sum_const, nsmul_eq_mul, hSc]
        rw [mul_left_comm t]
        gcongr
        exact Nat.cast_le.mpr (Nat.sub_le ..)
  change |A| ≤ _
  calc
    |A| = |(A-W)+W| := by rw [sub_add_cancel]
    _ ≤ |A-W| + |W| := abs_add_le ..
    _ ≤ _ := (add_le_add herr hW).trans_eq (by unfold D S J; ring)

/-- Appendix E.2: bounded small-prime weights decorrelate from an observable
with sublinear total variation. -/
theorem smallTest : SmallTest := by
  intro Y F w K L V hY hK hL hV hF hTV hw hv
  obtain ⟨C, hC, hmoment⟩ := centered_second_moment
  apply Metric.tendsto_nhds.2
  intro ε hε
  let t := ε / (4 * (K^2 + C*V + 1))
  have ht : 0 < t := by unfold t; positivity
  have htε : t * (K^2 + C*V) ≤ ε/4 := by
    have h : t * (K^2 + C*V + 1) = ε/4 := by unfold t; field_simp
    linarith only [h, ht]
  obtain ⟨H, hHsize⟩ := exists_nat_gt (V / (t * (ε/4)))
  have hH : 0 < H := by exact_mod_cast (show (0:ℝ) < H from (by positivity : 0 < V/(t*(ε/4))).trans hHsize)
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have h4t : 0 < 4*t := by positivity
  have hdiag : (4*V/(H:ℝ))/(4*t) < ε/4 := by
    have hsize := (div_lt_iff₀ (show 0 < t * (ε/4) by positivity)).1 hHsize
    apply (div_lt_iff₀ h4t).2
    apply (div_lt_iff₀ hHr).2
    nlinarith only [hsize]
  let tail (i : ℕ) := (Y i : ℝ)^(-(1/2:ℝ))
  have htail : Tendsto tail atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp
      (tendsto_natCast_atTop_atTop.comp hY)
  have herr : Tendsto (fun i => (3*L^2/(4*t) + 4*(H:ℝ)*K*L) * tail i +
      (2*K*((H+1:ℕ):ℝ)/(4*t)) * (totalVariation (F i) (Y i + 1)/(Y i:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((htail.const_mul (3*L^2/(4*t) + 4*(H:ℝ)*K*L)).add
        (hTV.const_mul (2*K*((H+1:ℕ):ℝ)/(4*t))))
  filter_upwards [hF, hw, hv, hY.eventually (eventually_ge_atTop (2*H+1)),
    herr.eventually (eventually_lt_nhds (show 0 < ε/2 by positivity))] with i hFi hwi hvi hy hi
  let y := Y i
  let R := centered (small y) (w i)
  have hy0 : 0 < y := by change 2*H+1 ≤ y at hy; omega
  have hyr : (0:ℝ) < y := by exact_mod_cast hy0
  have hrpow : (y:ℝ)^(1/2:ℝ)/(y:ℝ) = tail i := by
    calc
      _ = (y:ℝ)^(1/2:ℝ)/(y:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hyr]; congr 1; norm_num
  have hpoint : ∀ n, |R n| ≤ 2*L*(y:ℝ)^(1/2:ℝ) := by
    intro n
    refine (centered_abs_le hL.le hwi n).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hc : ((small y).card:ℝ) ≤ ((small y).card:ℝ)^2 := by
      exact_mod_cast (show (small y).card ≤ (small y).card ^ 2 by simp [pow_two, Nat.le_mul_self])
    exact hc.trans small_card_sq
  have hsecond : (∑ n ∈ Ioc 0 y, (R n)^2) ≤ (y:ℝ)*(C*V) := by
    rw [mul_comm (y:ℝ)]
    apply (div_le_iff₀ hyr).1
    exact (hmoment y (small y) (w i) hy0 (filter_subset _ _)).trans
      (mul_le_mul_of_nonneg_left hvi hC.le)
  have hwindow := small_window_sq hy0 hH hL.le hwi hvi
  have hsub : Icc H (y-H-1) ⊆ Icc H y := by
    intro n hn
    exact mem_Icc.mpr ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans (by omega)⟩
  have hwindow' := (sum_le_sum_of_subset_of_nonneg hsub
    (fun n _ _ => sq_nonneg (forwardTestWindow H R n))).trans hwindow
  rw [Real.dist_eq, sub_zero, show avg y (fun n => F i n * R n) =
    (∑ n ∈ Ioc 0 y, F i n * R n)/(y:ℝ) by rfl, abs_div, abs_of_pos hyr]
  calc
    _ ≤ (2*(H:ℝ)*K*(2*L*(y:ℝ)^(1/2:ℝ)) + t*((y:ℝ)*K^2 + (y:ℝ)*(C*V)) +
      (2*K*((H+1:ℕ):ℝ)*totalVariation (F i) (y+1) +
        (4*(y:ℝ)/(H:ℝ)*V + 3*L^2*(y:ℝ)^(1/2:ℝ)))/(4*t))/(y:ℝ) := by
      apply div_le_div_of_nonneg_right _ hyr.le
      refine (test_pairing_bound hH hy hK.le ht hFi hpoint).trans ?_
      gcongr
    _ = t*(K^2 + C*V) + (4*V/(H:ℝ))/(4*t) +
        ((3*L^2/(4*t) + 4*(H:ℝ)*K*L) * tail i +
          (2*K*((H+1:ℕ):ℝ)/(4*t)) * (totalVariation (F i) (Y i+1)/(Y i:ℝ))) := by
      rw [← hrpow]
      change _ = t*(K^2 + C*V) + (4*V/(H:ℝ))/(4*t) +
        ((3*L^2/(4*t) + 4*(H:ℝ)*K*L) * ((y:ℝ)^(1/2:ℝ)/(y:ℝ)) +
          (2*K*((H+1:ℕ):ℝ)/(4*t)) * (totalVariation (F i) (y+1)/(y:ℝ)))
      field_simp
      ring
    _ < ε := by linarith only [htε, hdiag, hi]

end
end Erdos1122.Descent
