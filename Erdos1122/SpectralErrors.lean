module

public import Erdos1122.SpectralSecondMoment

/-! # The uniform error in the prime-centered second moment tends to zero -/

@[expose] public section

namespace Erdos1122.Spectral

open Finset Real Filter Topology

set_option autoImplicit false
noncomputable section

private def countingCoefficient : ℝ := log 4 + 1

private theorem countingCoefficient_nonneg : 0 ≤ countingCoefficient := by
  unfold countingCoefficient
  positivity

private theorem primeCount_eventually_le :
    ∀ᶠ x : ℝ in atTop, primeCount x ≤ countingCoefficient * x / log x := by
  simpa only [primeCount, Nat.primesLE_card_eq_primeCounting, countingCoefficient] using
    Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1)

private theorem count_div_le {x : ℝ} (hx : 0 < x)
    (h : primeCount x ≤ countingCoefficient * x / log x) : primeCount x / x ≤ countingCoefficient / log x := by
  apply (div_le_iff₀ hx).2
  simpa only [div_eq_mul_inv, mul_right_comm] using h

private theorem count_div_tendsto_zero : Tendsto (fun x : ℝ => primeCount x / x) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun x => countingCoefficient / log x)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  · filter_upwards [primeCount_eventually_le, eventually_ge_atTop (2 : ℝ)] with x h hx
    exact count_div_le (by linarith) h
  · exact tendsto_log_atTop.const_div_atTop _

private theorem count_times_harmonic_tendsto_zero :
    Tendsto (fun x : ℝ => primeCount x / x * primeHarmonic x) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun x => countingCoefficient * (primeHarmonic x / log x))
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by linarith)) (harmonic_nonneg x)
  · filter_upwards [primeCount_eventually_le, eventually_ge_atTop (2 : ℝ)] with x h hx
    exact (mul_le_mul_of_nonneg_right (count_div_le (by linarith) h) (harmonic_nonneg x)).trans_eq (by ring)
  · simpa only [mul_zero] using harmonic_div_log_tendsto_zero.const_mul countingCoefficient

private theorem diagonalTail_tendsto_zero : Tendsto diagonalTail atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => sum_nonneg fun _ _ => by positivity)
    (g := fun x : ℝ => (⌊√x⌋₊ : ℝ)⁻¹)
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
    have hx0 : 0 ≤ x := by linarith
    have hsx : √x ≤ x := (sqrt_le_left hx0).2 (by nlinarith)
    have hs1 : 1 ≤ ⌊√x⌋₊ := (Nat.one_le_floor_iff _).2 ((le_sqrt (by norm_num) hx0).2 (by linarith))
    have hs : ⌊√x⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor hsx
    calc
      _ ≤ ∑ p ∈ Ioc ⌊√x⌋₊ ⌊x⌋₊, ((p : ℝ) ^ 2)⁻¹ := by
        simp only [one_div]
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
        intro p hp
        obtain ⟨hp, ht⟩ := mem_filter.1 hp
        refine mem_Ioc.2 ⟨lt_of_not_ge ?_, (Nat.mem_primesLE.1 hp).1⟩
        intro h
        have hle := (Nat.le_floor_iff (sqrt_nonneg x)).1 h
        exact ht.not_ge ((pow_le_pow_left₀ (Nat.cast_nonneg p) hle 2).trans_eq (sq_sqrt hx0))
      _ ≤ (⌊√x⌋₊ : ℝ)⁻¹ - (⌊x⌋₊ : ℝ)⁻¹ := sum_Ioc_inv_sq_le_sub (by omega) hs
      _ ≤ _ := sub_le_self _ (by positivity)
  · exact tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp tendsto_sqrt_atTop))

private def shortRows (x : ℝ) : Finset (ℕ × ℕ) :=
  (primes (√x) ×ˢ primes x).filter fun z => (z.1 : ℝ) * z.2 ≤ x

private theorem smallPairs_card_le (x : ℝ) (hx : 0 < x) :
    (smallPairs x).card ≤ 2 * (shortRows x).card := by
  let swap := (Equiv.prodComm ℕ ℕ).toEmbedding
  calc
    _ ≤ ((shortRows x) ∪ (shortRows x).map swap).card := by
      apply card_le_card
      intro z hz
      obtain ⟨hz, _, hpq⟩ := mem_filter.1 hz
      obtain ⟨hp, hq⟩ := mem_product.1 hz
      have hor : (z.1 : ℝ) ≤ √x ∨ (z.2 : ℝ) ≤ √x := by
        by_contra! h
        have h' := mul_lt_mul_of_pos_right h.1 (sqrt_pos.2 hx)
        have h'' := mul_le_mul_of_nonneg_left h.2.le (Nat.cast_nonneg z.1)
        have he : √x * √x = x := by rw [← pow_two, sq_sqrt hx.le]
        exact hpq.not_gt (he ▸ h'.trans_le h'')
      rcases hor with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨mem_product.2
          ⟨(mem_primes_iff (sqrt_nonneg x)).2 ⟨h, Nat.prime_of_mem_primesLE hp⟩, hq⟩, hpq⟩)
      · refine mem_union_right _ (mem_map.2 ⟨(z.2, z.1), ?_, by cases z; rfl⟩)
        exact mem_filter.2 ⟨mem_product.2
          ⟨(mem_primes_iff (sqrt_nonneg x)).2 ⟨h, Nat.prime_of_mem_primesLE hq⟩, hp⟩, by simpa [mul_comm] using hpq⟩
    _ ≤ (shortRows x).card + ((shortRows x).map swap).card := card_union_le _ _
    _ = _ := by rw [card_map, two_mul]

private theorem shortRows_card (x : ℝ) (hx : 0 ≤ x) :
    (shortRows x).card = ∑ p ∈ primes (√x), (primes (x / p)).card := by
  rw [shortRows, card_filter, sum_product]
  apply sum_congr rfl
  intro p hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le
  have hp0 : 0 < (p : ℝ) := by linarith
  have hpx : x / (p : ℝ) ≤ x := (div_le_iff₀ hp0).2 (le_mul_of_one_le_right hx hp1)
  have he : (primes x).filter (fun q : ℕ => (p : ℝ) * q ≤ x) = primes (x / p) := by
    ext q
    rw [mem_filter, mem_primes_iff hx, mem_primes_iff (div_nonneg hx hp0.le), le_div_iff₀ hp0]
    constructor
    · rintro ⟨⟨_, hq⟩, hh⟩
      exact ⟨by simpa only [mul_comm] using hh, hq⟩
    · rintro ⟨hh, hq⟩
      exact ⟨⟨((le_div_iff₀ hp0).2 hh).trans hpx, hq⟩, by simpa only [mul_comm] using hh⟩
  simpa only [← card_filter] using congrArg Finset.card he

private theorem smallPairs_div_tendsto_zero :
    Tendsto (fun x : ℝ => ((smallPairs x).card : ℝ) / x) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 primeCount_eventually_le
  apply squeeze_zero' (g := fun x => 4 * countingCoefficient * (primeHarmonic x / log x))
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  · filter_upwards [eventually_ge_atTop (2 : ℝ), tendsto_sqrt_atTop.eventually (eventually_ge_atTop b)] with x hx hxb
    have hx0 : 0 < x := by linarith
    have hlx := log_pos (show 1 < x by linarith)
    have hsx : √x ≤ x := (sqrt_le_left hx0.le).2 (by nlinarith)
    have hrow : ((shortRows x).card : ℝ) ≤ (2 * countingCoefficient * x / log x) * primeHarmonic x := by
      rw [shortRows_card x hx0.le, Nat.cast_sum, primeHarmonic, mul_sum]
      calc
        _ ≤ ∑ p ∈ primes (√x), (2 * countingCoefficient * x / log x) * (1 / (p : ℝ)) := by
          apply sum_le_sum
          intro p hp
          have hp0 : 0 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
          have hps := (mem_primes_iff (sqrt_nonneg x)).1 hp |>.1
          have ht : √x ≤ x / (p : ℝ) := (le_div_iff₀ hp0).2 <|
            (mul_le_mul_of_nonneg_left hps (sqrt_nonneg x)).trans_eq (by rw [← pow_two, sq_sqrt hx0.le])
          have hlog : log x / 2 ≤ log (x / (p : ℝ)) := by
            have := log_le_log (sqrt_pos.2 hx0) ht
            rwa [log_sqrt hx0.le] at this
          calc
            _ ≤ countingCoefficient * (x / p) / log (x / p) := hb _ (hxb.trans ht)
            _ ≤ countingCoefficient * (x / p) / (log x / 2) :=
              div_le_div_of_nonneg_left (mul_nonneg countingCoefficient_nonneg (by positivity)) (by linarith) hlog
            _ = _ := by ring
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (primes_mono hsx) (fun _ _ _ => by
          have := countingCoefficient_nonneg
          positivity)
    have hc : ((smallPairs x).card : ℝ) ≤ 2 * ((shortRows x).card : ℝ) := by
      exact_mod_cast smallPairs_card_le x hx0
    refine (div_le_div_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left hrow (by norm_num))) hx0.le).trans_eq ?_
    field_simp
    ring
  · simpa only [mul_zero] using harmonic_div_log_tendsto_zero.const_mul (4 * countingCoefficient)

/-- The diagonal tail, floor count, pair count and center terms all vanish. -/
theorem errorRate_tendsto_zero : Tendsto errorRate atTop (𝓝 0) := by
  change Tendsto (fun x => diagonalTail x + primeCount x / x + ((smallPairs x).card : ℝ) / x +
    2 * (primeCount x / x) * primeHarmonic x) atTop (𝓝 0)
  have hcross := count_times_harmonic_tendsto_zero.const_mul 2
  simpa only [← mul_assoc, mul_zero, add_zero] using
    ((diagonalTail_tendsto_zero.add count_div_tendsto_zero).add smallPairs_div_tendsto_zero).add hcross

def floorRatio (x : ℝ) : ℝ := (⌊x⌋₊ : ℝ) / x

theorem floorRatio_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ floorRatio x :=
  div_nonneg (Nat.cast_nonneg _) hx

theorem floorRatio_le_one {x : ℝ} (hx : 0 < x) : floorRatio x ≤ 1 :=
  (div_le_one hx).2 (Nat.floor_le hx.le)

theorem floorRatio_tendsto_one : Tendsto floorRatio atTop (𝓝 1) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (g := fun x => 1 / x)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have he : 1 - floorRatio x = (x - (⌊x⌋₊ : ℝ)) / x := by rw [sub_div, div_self hx0.ne', floorRatio]
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (floorRatio_le_one hx0)), neg_sub, he]
    exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one x]) hx0.le
  · exact tendsto_id.const_div_atTop 1

/-- Uniform in the coefficient family: no convergence of its individual entries
is required for the error divided by the integer cutoff to vanish. -/
theorem momentError_over_floor_tendsto_zero (v : ℝ → ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hv : ∀ᶠ x in atTop, ∀ p ∈ primes x, |v x p| ≤ K) :
    Tendsto (fun x : ℝ => momentError x (v x) / (⌊x⌋₊ : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun x => momentError x (v x) / x) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (g := fun x => K ^ 2 * errorRate x)
    · filter_upwards [hv, eventually_ge_atTop (1 : ℝ)] with x h hX
      simpa only [Real.dist_eq, sub_zero] using normalized_momentError_bound x (by linarith) (v x) K hK h
    · simpa only [mul_zero] using errorRate_tendsto_zero.const_mul (K ^ 2)
  have he := ht.div floorRatio_tendsto_one (by norm_num)
  rw [zero_div] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : x ≠ 0 := by linarith
  change (momentError x (v x) / x) / ((⌊x⌋₊ : ℝ) / x) = momentError x (v x) / (⌊x⌋₊ : ℝ)
  rw [div_div_div_cancel_right₀ hx0]

end

end Erdos1122.Spectral
