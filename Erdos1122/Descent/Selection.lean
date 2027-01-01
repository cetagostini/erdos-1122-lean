module

public import Erdos1122.Descent.Setup

/-! # Choosing a prime that preserves the first two moments -/

@[expose] public section

namespace Erdos1122.Descent

open Finset Filter Real Topology Statements

set_option autoImplicit false
noncomputable section

private def selectionBand (y : ℕ) : Finset ℕ :=
  (small y).filter fun p => (y : ℝ) ^ (1 / 8 : ℝ) < p

private theorem selectionBand_bounds : ∀ᶠ y : ℕ in atTop,
    (1 / 4 : ℝ) ≤ ∑ p ∈ selectionBand y, 1 / (p : ℝ) ∧
    (∑ p ∈ selectionBand y, 1 / (p : ℝ)) ≤ 2 := by
  have hlog : Tendsto (fun y : ℕ => log y) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hlog.eventually_ge_atTop (32 * Spectral.mertensConstant)] with y hy hlarge
  let a := (y : ℝ) ^ (1 / 8 : ℝ)
  let b := (y : ℝ) ^ (1 / 4 : ℝ)
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hy0 : (0 : ℝ) < y := by positivity
  have ha : 1 ≤ a := one_le_rpow hy1 (by norm_num)
  have hab : a ≤ b := rpow_le_rpow_of_exponent_le hy1 (by norm_num)
  have hby : b ≤ y := by
    simpa [b] using rpow_le_rpow_of_exponent_le hy1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hband (p : ℕ) : p ∈ selectionBand y ↔ p.Prime ∧ a < p ∧ (p : ℝ) ≤ b := by
    simp only [selectionBand, P1122.SmallPrimes.band, mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨⟨_, hp⟩, hb⟩, ha⟩
      exact ⟨hp, ha, hb⟩
    · rintro ⟨hp, ha, hb⟩
      exact ⟨⟨⟨by exact_mod_cast hb.trans hby, hp⟩, hb⟩, ha⟩
  have hsplit : Spectral.primes a ∪ selectionBand y = Spectral.primes b := by
    ext p
    rw [mem_union, Spectral.mem_primes_iff (by linarith : 0 ≤ a),
      Spectral.mem_primes_iff (by linarith : 0 ≤ b), hband]
    constructor
    · rintro (⟨hp, hP⟩ | ⟨hP, _, hp⟩)
      · exact ⟨hp.trans hab, hP⟩
      · exact ⟨hp, hP⟩
    · rintro ⟨hp, hP⟩
      rcases le_or_gt (p : ℝ) a with h | h
      · exact Or.inl ⟨h, hP⟩
      · exact Or.inr ⟨hP, h, hp⟩
  have hd : Disjoint (Spectral.primes a) (selectionBand y) := by
    refine disjoint_left.2 fun p hp hq => ?_
    exact (not_lt_of_ge ((Spectral.mem_primes_iff (by linarith : 0 ≤ a)).1 hp).1)
      ((hband p).1 hq).2.1
  have hmoment : primeLogMoment b - primeLogMoment a =
      ∑ p ∈ selectionBand y, log p / (p : ℝ) := by
    unfold primeLogMoment
    change (∑ p ∈ Spectral.primes b, log p / (p : ℝ)) - _ = _
    rw [← hsplit, sum_union hd, add_sub_cancel_left]
  have halog : log a = (1 / 8 : ℝ) * log y := log_rpow hy0 _
  have hblog : log b = (1 / 4 : ℝ) * log y := log_rpow hy0 _
  have haM := abs_le.1 (Spectral.mertens_first a ha)
  have hbM := abs_le.1 (Spectral.mertens_first b (ha.trans hab))
  have hlogpos : 0 < log (y : ℝ) := by
    linarith [Spectral.mertensConstant_pos]
  let S := ∑ p ∈ selectionBand y, 1 / (p : ℝ)
  have hup : primeLogMoment b - primeLogMoment a ≤ log b * S := by
    rw [hmoment, mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hP, _, hp⟩ := (hband p).1 hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hP.pos
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (log_le_log hp0 hp) hp0.le
  have hlo : log a * S ≤ primeLogMoment b - primeLogMoment a := by
    rw [hmoment, mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hP, hp, _⟩ := (hband p).1 hp
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (log_le_log (by linarith) hp.le) (Nat.cast_nonneg p)
  change 1 / 4 ≤ S ∧ S ≤ 2
  rw [halog] at haM hlo
  rw [hblog] at hbM hup
  constructor
  · apply le_of_not_gt
    intro h
    have := mul_lt_mul_of_pos_left h (show 0 < (1 / 4 : ℝ) * log y by positivity)
    linarith only [this, hup, haM.2, hbM.1, hlarge]
  · apply le_of_not_gt
    intro h
    have := mul_lt_mul_of_pos_left h (show 0 < (1 / 8 : ℝ) * log y by positivity)
    linarith only [this, hlo, hbM.2, haM.1, hlarge, hlogpos]

private theorem abs_avg_le {y : ℕ} {g : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ n, |g n| ≤ K) : |avg y g| ≤ K := by
  by_cases hy : y = 0
  · simpa [avg, hy] using hK
  have hy0 : (0 : ℝ) < y := by exact_mod_cast Nat.pos_of_ne_zero hy
  rw [abs_div, abs_of_pos hy0]
  apply (div_le_iff₀ hy0).2
  calc
    _ ≤ ∑ n ∈ Ioc 0 y, |g n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Ioc 0 y, K := sum_le_sum fun n _ => hb n
    _ = _ := by simp [Nat.card_Ioc, mul_comm]

private theorem sum_sub_avg (y : ℕ) (g : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 y, (g n - avg y g)) = 0 := by
  by_cases hy : y = 0
  · simp [hy]
  have hy0 : (y : ℝ) ≠ 0 := by exact_mod_cast hy
  simp only [sum_sub_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, avg]
  rw [mul_comm (y : ℝ), div_mul_cancel₀ _ hy0, sub_self]

private theorem sum_on_multiples (y p : ℕ) (hp : 0 < p) (g : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 y, if p ∣ n then g n else 0) = ∑ n ∈ Ioc 0 (y / p), g (p * n) := by
  rw [← sum_filter]
  have hset : (Ioc 0 y).filter (fun n => p ∣ n) =
      (Ioc 0 (y / p)).image (fun n => p * n) := by
    ext n
    simp only [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨hn, hnY⟩, ⟨m, rfl⟩⟩
      exact ⟨m, ⟨Nat.pos_of_mul_pos_left hn,
        (Nat.le_div_iff_mul_le hp).2 (by simpa [Nat.mul_comm] using hnY)⟩, rfl⟩
    · rintro ⟨m, ⟨hm, hmY⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hp hm, ?_⟩, dvd_mul_right _ _⟩
      simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).1 hmY
  rw [hset, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h)]

private def deviation (y : ℕ) (g : ℕ → ℝ) (p : ℕ) : ℝ :=
  avg (y / p) (fun n => g (p * n)) - avg y g

private theorem centered_pairing (y : ℕ) (g w : ℕ → ℝ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 0 < p ∧ p ≤ y) :
    avg y (fun n => (g n - avg y g) * centered P w n) =
      ∑ p ∈ P, w p * (((y / p : ℕ) : ℝ) / y * deviation y g p) := by
  let G := fun n => g n - avg y g
  change avg y (fun n => G n * centered P w n) = _
  have hzero : ∑ n ∈ Ioc 0 y, G n = 0 := sum_sub_avg y g
  unfold avg centered
  simp only [mul_sub, sum_sub_distrib]
  rw [← sum_mul, hzero, zero_mul, sub_zero]
  unfold divisorSum
  simp only [mul_sum, mul_ite, mul_zero]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro p hp
  rw [sum_on_multiples _ _ (hP p hp).1]
  have hq : 0 < y / p := Nat.div_pos (hP p hp).2 (hP p hp).1
  have hq0 : ((y / p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [← sum_mul]
  simp only [G, sum_sub_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  unfold deviation avg
  field_simp

private theorem floor_weight_lower {y p : ℕ} (hp : 0 < p) (hpy : p ≤ y) :
    1 / (2 * (p : ℝ)) ≤ ((y / p : ℕ) : ℝ) / y := by
  have hq : 0 < y / p := Nat.div_pos hpy hp
  have hy : (0 : ℝ) < y := by exact_mod_cast hp.trans_le hpy
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hfloor : y ≤ 2 * p * (y / p) := by
    calc
      y = p * (y / p) + y % p := (Nat.div_add_mod y p).symm
      _ ≤ p * (y / p) + p := Nat.add_le_add_left (Nat.mod_lt y hp).le _
      _ ≤ p * (y / p) + p * (y / p) := Nat.add_le_add_left
        (by simpa using Nat.mul_le_mul_left p (show 1 ≤ y / p from hq)) _
      _ = _ := by ring
  apply (div_le_div_iff₀ (by positivity : 0 < 2 * (p : ℝ)) hy).2
  simpa [mul_assoc, mul_comm, mul_left_comm] using
    (show (y : ℝ) ≤ 2 * p * ((y / p : ℕ) : ℝ) by exact_mod_cast hfloor)

private def deviationSum (y : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ p ∈ selectionBand y, |deviation y g p| / (p : ℝ)

private theorem deviationSum_tendsto (ht : SmallTest) (Y : ℕ → ℕ) (F : ℕ → ℕ → ℝ)
    (K : ℝ) (hY : Tendsto Y atTop atTop) (hK : 0 < K) (hb : ∀ i n, |F i n| ≤ K)
    (hv : Tendsto (fun i => totalVariation (F i) (Y i + 1) / (Y i : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i => deviationSum (Y i) (F i)) atTop (𝓝 0) := by
  let G := fun i n => F i n - avg (Y i) (F i)
  let w : ℕ → ℕ → ℝ := fun i p => if p ∈ selectionBand (Y i) then
    (if 0 ≤ deviation (Y i) (F i) p then 1 else -1) else 0
  have hG : ∀ᶠ i in atTop, ∀ n, |G i n| ≤ 2 * K := by
    exact Eventually.of_forall fun i n => (abs_sub _ _).trans
      (by linarith [hb i n, abs_avg_le (y := Y i) hK.le (hb i)])
  have hvG : Tendsto (fun i => totalVariation (G i) (Y i + 1) / (Y i : ℝ)) atTop (𝓝 0) := by
    simpa only [G, totalVariation, sub_sub_sub_cancel_right] using hv
  have hw : ∀ i p, |w i p| ≤ 1 := by
    intro i p
    dsimp [w]
    split_ifs <;> norm_num
  have hwV : ∀ᶠ i in atTop, (∑ p ∈ small (Y i), (w i p)^2 / (p : ℝ)) ≤ 2 := by
    filter_upwards [hY.eventually selectionBand_bounds] with i hi
    refine le_trans ?_ hi.2
    rw [selectionBand, sum_filter]
    apply sum_le_sum
    intro p hp
    by_cases h : p ∈ selectionBand (Y i)
    · have hp' := (mem_filter.1 h).2
      rw [ite_eq_left hp']
      simp [w, h, apply_ite (fun x : ℝ => x ^ 2)]
    · have hp' : ¬ (Y i : ℝ) ^ (1 / 8 : ℝ) < p := fun hh => h (mem_filter.2 ⟨hp, hh⟩)
      rw [ite_eq_right hp']
      simp [w, h]
  have hpair := ht Y G w (2 * K) 1 2 hY (by positivity) (by norm_num) (by norm_num)
    hG hvG (Eventually.of_forall fun i p _ => hw i p) hwV
  have hest : ∀ i, deviationSum (Y i) (F i) ≤
      2 * avg (Y i) (fun n => G i n * centered (small (Y i)) (w i) n) := by
    intro i
    rw [centered_pairing (Y i) (F i) (w i) (small (Y i)) (fun p hp => by
      have hm := Nat.mem_primesLE.1 (mem_filter.1 hp).1
      exact ⟨hm.2.pos, hm.1⟩), mul_sum]
    unfold deviationSum
    rw [selectionBand, sum_filter]
    apply sum_le_sum
    intro p hp
    have hm := Nat.mem_primesLE.1 (mem_filter.1 hp).1
    by_cases h : p ∈ selectionBand (Y i)
    · have hp' := (mem_filter.1 h).2
      have hval : w i p * deviation (Y i) (F i) p = |deviation (Y i) (F i) p| := by
        by_cases hd : 0 ≤ deviation (Y i) (F i) p
        · simp [w, h, hd, abs_of_nonneg hd]
        · simp [w, h, hd, abs_of_neg (lt_of_not_ge hd)]
      rw [ite_eq_left hp', show w i p * (((Y i / p : ℕ) : ℝ) / Y i * deviation (Y i) (F i) p) =
        (((Y i / p : ℕ) : ℝ) / Y i) * (w i p * deviation (Y i) (F i) p) by ring, hval]
      have hf := mul_le_mul_of_nonneg_right (floor_weight_lower hm.2.pos hm.1)
        (abs_nonneg (deviation (Y i) (F i) p))
      calc
        _ = 2 * (1 / (2 * (p : ℝ)) * |deviation (Y i) (F i) p|) := by
          have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hm.2.ne_zero
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hf (by norm_num)
    · have hp' : ¬ (Y i : ℝ) ^ (1 / 8 : ℝ) < p := fun hh => h (mem_filter.2 ⟨hp, hh⟩)
      rw [ite_eq_right hp']
      simp [w, h]
  apply squeeze_zero' (Eventually.of_forall fun i => sum_nonneg fun _ _ => by positivity)
    (Eventually.of_forall hest)
  simpa only [mul_zero] using hpair.const_mul 2

private theorem variation_sq_le (g : ℕ → ℝ) (N : ℕ) {K : ℝ} (hb : ∀ n, |g n| ≤ K) :
    totalVariation (fun n => g n ^ 2) N ≤ (2 * K) * totalVariation g N := by
  unfold totalVariation
  rw [mul_sum]
  apply sum_le_sum
  intro n _
  rw [show g (n + 1) ^ 2 - g n ^ 2 = (g (n + 1) + g n) * (g (n + 1) - g n) by ring,
    abs_mul]
  exact mul_le_mul_of_nonneg_right
    ((abs_add_le (g (n + 1)) (g n)).trans (by linarith [hb (n + 1), hb n])) (abs_nonneg _)

/-- A single prime in the band preserves both moments in the limit. -/
theorem select_prime (ht : SmallTest) (Y : ℕ → ℕ) (F : ℕ → ℕ → ℝ) (K : ℝ)
    (hY : Tendsto Y atTop atTop) (hK : 0 < K) (hb : ∀ i n, |F i n| ≤ K)
    (hv : Tendsto (fun i => totalVariation (F i) (Y i + 1) / (Y i : ℝ)) atTop (𝓝 0)) :
    ∃ p : ℕ → ℕ, (∀ᶠ i in atTop, (p i).Prime ∧ (Y i : ℝ)^(1/8:ℝ) < p i ∧
      (p i : ℝ) ≤ (Y i : ℝ)^(1/4:ℝ)) ∧
      Tendsto (fun i => avg (Y i / p i) (fun n => F i (p i * n)) - avg (Y i) (F i)) atTop (𝓝 0) ∧
      Tendsto (fun i => avg (Y i / p i) (fun n => F i (p i * n)^2) -
        avg (Y i) (fun n => F i n ^ 2)) atTop (𝓝 0) := by
  let Q : ℕ → ℕ → ℝ := fun i n => F i n ^ 2
  have hbQ : ∀ i n, |Q i n| ≤ K ^ 2 := by
    intro i n
    simpa [Q, abs_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb i n) 2
  have hvQ : Tendsto (fun i => totalVariation (Q i) (Y i + 1) / (Y i : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun i => (2 * K) * (totalVariation (F i) (Y i + 1) / (Y i : ℝ)))
      (Eventually.of_forall fun i => div_nonneg (totalVariation_nonneg _ _) (Nat.cast_nonneg _))
    · exact Eventually.of_forall fun i => by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (variation_sq_le _ _ (hb i)) (Nat.cast_nonneg _)
    · simpa only [mul_zero] using hv.const_mul (2 * K)
  let err := fun i p => |deviation (Y i) (F i) p| + |deviation (Y i) (Q i) p|
  have herr : Tendsto (fun i => deviationSum (Y i) (F i) + deviationSum (Y i) (Q i)) atTop (𝓝 0) := by
    simpa only [add_zero] using (deviationSum_tendsto ht Y F K hY hK hb hv).add
      (deviationSum_tendsto ht Y Q (K ^ 2) hY (by positivity) hbQ hvQ)
  have hchoose (i : ℕ) : ∃ p : ℕ, (selectionBand (Y i)).Nonempty →
      p ∈ selectionBand (Y i) ∧ ∀ q ∈ selectionBand (Y i), err i p ≤ err i q := by
    by_cases hi : (selectionBand (Y i)).Nonempty
    · obtain ⟨p, hp, hm⟩ := exists_min_image (selectionBand (Y i)) (err i) hi
      exact ⟨p, fun _ => ⟨hp, hm⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose p hp using hchoose
  have hmin : ∀ᶠ i in atTop, p i ∈ selectionBand (Y i) ∧
      err i (p i) ≤ 4 * (deviationSum (Y i) (F i) + deviationSum (Y i) (Q i)) := by
    filter_upwards [hY.eventually selectionBand_bounds] with i hi
    have hne : (selectionBand (Y i)).Nonempty := by
      by_contra! h
      rw [h, sum_empty] at hi
      linarith [hi.1]
    refine ⟨(hp i hne).1, ?_⟩
    have hsum : err i (p i) * (1 / 4 : ℝ) ≤ deviationSum (Y i) (F i) + deviationSum (Y i) (Q i) := by
      calc
        _ ≤ err i (p i) * ∑ q ∈ selectionBand (Y i), 1 / (q : ℝ) :=
          mul_le_mul_of_nonneg_left hi.1 (by dsimp [err]; positivity)
        _ = ∑ q ∈ selectionBand (Y i), err i (p i) / (q : ℝ) := by simp_rw [mul_sum, mul_one_div]
        _ ≤ ∑ q ∈ selectionBand (Y i), err i q / (q : ℝ) :=
          sum_le_sum fun q hq => div_le_div_of_nonneg_right ((hp i hne).2 q hq) (Nat.cast_nonneg _)
        _ = _ := by simp only [err, add_div, sum_add_distrib, deviationSum]
    linarith
  refine ⟨p, ?_, ?_, ?_⟩
  · filter_upwards [hmin] with i hi
    have hu := mem_filter.1 (mem_filter.1 hi.1).1
    exact ⟨(Nat.mem_primesLE.1 hu.1).2, (mem_filter.1 hi.1).2, hu.2⟩
  · apply squeeze_zero_norm' _ (by simpa only [mul_zero] using herr.const_mul 4)
    filter_upwards [hmin] with i hi
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_right (abs_nonneg (deviation (Y i) (Q i) (p i)))).trans hi.2
  · apply squeeze_zero_norm' _ (by simpa only [mul_zero] using herr.const_mul 4)
    filter_upwards [hmin] with i hi
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_left (abs_nonneg (deviation (Y i) (F i) (p i)))).trans hi.2

end
end Erdos1122.Descent
