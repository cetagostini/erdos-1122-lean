module

public import Erdos1122.SpectralOperator

/-! # A strict Hilbert–Schmidt gap from thirty logarithmic blocks -/

@[expose] public section

namespace Erdos1122.Spectral

open Finset Real Filter Topology

set_option autoImplicit false
noncomputable section

private def edge (x : ℝ) (i : ℕ) : ℝ := x ^ ((i : ℝ) / 30)

private theorem edge_mono {x : ℝ} (hx : 1 ≤ x) : Monotone (edge x) := by
  intro i j hij
  exact Real.rpow_le_rpow_of_exponent_le hx (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by norm_num))

private theorem edge_pos {x : ℝ} (hx : 0 < x) (i : ℕ) : 0 < edge x i := rpow_pos_of_pos hx _

private theorem edge_last (x : ℝ) : edge x 30 = x := by simp [edge]

private theorem first_edge_tendsto : Tendsto (fun x : ℝ => edge x 1) atTop atTop := by
  simpa only [edge, Nat.cast_one] using tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 30)

private def block (x : ℝ) (i : ℕ) : Finset ℕ :=
  (primes (edge x (i + 1))).filter fun p => edge x i < (p : ℝ)

private def blockIndices : Finset ℕ := Ico 1 30

private def blockPairs : Finset (ℕ × ℕ) :=
  (blockIndices ×ˢ blockIndices).filter fun z => 29 ≤ z.1 + z.2

private def bRat (i : ℕ) : ℚ := (2 * (i : ℚ) + 1) / (2 * (i : ℚ) * ((i : ℚ) + 1))

private def b (i : ℕ) : ℝ := (bRat i : ℝ)

private theorem b_eq (i : ℕ) : b i = (2 * (i : ℝ) + 1) / (2 * (i : ℝ) * ((i : ℝ) + 1)) := by
  simp [b, bRat]

private def matrixBound (e : ℝ) : ℝ :=
  ∑ z ∈ blockPairs, (b z.1 + e) * (b z.2 + e)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rationalBlockBound :
    (∑ z ∈ blockPairs, bRat z.1 * bRat z.2) < (17112 / 10000 : ℚ) := by
  rw [blockPairs, sum_filter, sum_product]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem matrixBound_zero_lt : matrixBound 0 < 17112 / 10000 := by
  unfold matrixBound
  simp only [add_zero]
  have h := (Rat.cast_lt (K := ℝ)).2 rationalBlockBound
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] at h
  exact h

private theorem continuous_matrixBound : Continuous matrixBound := by
  unfold matrixBound
  fun_prop

/-- The upper trapezoid bound for the logarithmic integral on `[1,t]`. -/
private theorem log_le_trapezoid {t : ℝ} (ht : 1 ≤ t) : log t ≤ (t - t⁻¹) / 2 := by
  let f := fun t : ℝ => (t - t⁻¹) / 2 - log t
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt f ((1 - s⁻¹) ^ 2 / 2) s := by
    have hs0 := hs.ne'
    convert (((hasDerivAt_id s).sub (hasDerivAt_inv hs0)).div_const (2 : ℝ)).sub (hasDerivAt_log hs0) using 1
    · funext y
      simp only [f, Pi.sub_apply, id_eq, div_eq_mul_inv]
    · field_simp
      ring
  have hmono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun s hs => (hd s (lt_of_lt_of_le zero_lt_one hs)).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun s hs => (hd s (lt_trans zero_lt_one hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro s hs
      rw [(hd s (lt_trans zero_lt_one hs)).deriv]
      positivity
  have h := hmono (show (1 : ℝ) ∈ Set.Ici (1 : ℝ) from (le_rfl : (1 : ℝ) ≤ 1))
    (show t ∈ Set.Ici (1 : ℝ) from ht) ht
  dsimp only [f] at h
  norm_num at h
  linarith

private theorem log_block_ratio_le_b {i : ℕ} (hi : 1 ≤ i) :
    log (((i : ℝ) + 1) / (i : ℝ)) ≤ b i := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hip : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  refine (log_le_trapezoid ((le_div_iff₀ hi0).2 (by linarith))).trans_eq ?_
  rw [b_eq, inv_div]
  field_simp
  ring

private def blockError (x : ℝ) : ℝ := 60 * mertensConstant / log x

private def weightFactor (x : ℝ) : ℝ := 1 + 2 / edge x 1

private def pWeight (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)

private def pqWeight (z : ℕ × ℕ) : ℝ := pWeight z.1 * pWeight z.2

private theorem pWeight_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ pWeight p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact div_nonneg zero_le_one (by linarith)

private theorem pWeight_le_twice {p : ℕ} (hp : p.Prime) : pWeight p ≤ 2 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold pWeight
  exact (div_le_div_iff₀ (by linarith) (by linarith)).2 (by linarith)

private theorem pWeight_le_factor {x : ℝ} {p : ℕ} (he : 0 < edge x 1) (hp : p.Prime)
    (hle : edge x 1 ≤ p) : pWeight p ≤ weightFactor x * (1 / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have h := (pWeight_le_twice hp).trans (div_le_div_of_nonneg_left (by norm_num) he hle)
  have heq : pWeight p = (1 + pWeight p) * (1 / (p : ℝ)) := by
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    unfold pWeight
    field_simp
    ring
  rw [heq, weightFactor]
  exact mul_le_mul_of_nonneg_right (add_le_add_right h 1) (by positivity)

private theorem primeHarmonic_block_le (x : ℝ) (hx : 1 < x) (he : 2 ≤ edge x 1)
    {i : ℕ} (hi : i ∈ blockIndices) :
    (∑ p ∈ block x i, 1 / (p : ℝ)) ≤ b i + blockError x := by
  have hi1 := (mem_Ico.1 hi).1
  have hyl := edge_mono hx.le (Nat.le_succ i)
  have hy2 := he.trans (edge_mono hx.le hi1)
  have hl := log_pos hx
  have hi0 : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
  have heq : log (log (edge x (i + 1)) / log (edge x i)) = log (((i : ℝ) + 1) / (i : ℝ)) := by
    unfold edge
    rw [log_rpow (by linarith : 0 < x), log_rpow (by linarith : 0 < x), Nat.cast_add, Nat.cast_one]
    congr 1
    field_simp
  have herr : 2 * mertensConstant / log (edge x i) ≤ blockError x := by
    unfold blockError edge
    rw [log_rpow (by linarith : 0 < x)]
    have heq' : 60 * mertensConstant / log x = (2 * mertensConstant) / ((1 / 30 : ℝ) * log x) := by ring
    rw [heq']
    have hi1' : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) mertensConstant_pos.le) (by positivity)
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hi1' (by norm_num)) hl.le)
  calc
    _ = primeHarmonic (edge x (i + 1)) - primeHarmonic (edge x i) := by
      unfold block primeHarmonic
      rw [sum_filter, sum_prime_interval (fun p => 1 / (p : ℝ)) (by linarith : 0 ≤ edge x i) hyl]
    _ ≤ _ := (harmonic_interval_upper _ _ hy2 hyl).trans (by
      rw [heq]
      exact add_le_add (log_block_ratio_le_b hi1) herr)

private theorem block_weight_le (x : ℝ) (hx : 1 < x) (he : 2 ≤ edge x 1)
    {i : ℕ} (hi : i ∈ blockIndices) :
    (∑ p ∈ block x i, pWeight p) ≤ weightFactor x * (b i + blockError x) := by
  have hF : 0 ≤ weightFactor x := by unfold weightFactor; positivity [show 0 < edge x 1 by linarith]
  calc
    _ ≤ ∑ p ∈ block x i, weightFactor x * (1 / (p : ℝ)) := by
      apply sum_le_sum
      intro p hp
      exact pWeight_le_factor (by linarith) (Nat.prime_of_mem_primesLE (mem_filter.1 hp).1)
        ((edge_mono hx.le (mem_Ico.1 hi).1).trans (mem_filter.1 hp).2.le)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (primeHarmonic_block_le x hx he hi) hF

private theorem block_disjoint {x : ℝ} (hx : 1 ≤ x) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (block x i) (block x j) := by
  apply disjoint_left.2
  intro p hi hj
  have hip := (mem_filter.1 hi).2
  have hjp := (mem_filter.1 hj).2
  have hpi := (mem_primes_iff (edge_pos (by linarith) _).le).1 (mem_filter.1 hi).1 |>.1
  have hpj := (mem_primes_iff (edge_pos (by linarith) _).le).1 (mem_filter.1 hj).1 |>.1
  rcases lt_or_gt_of_ne hij with h | h
  · exact hjp.not_ge (hpi.trans (edge_mono hx h))
  · exact hip.not_ge (hpj.trans (edge_mono hx h))

private theorem exists_block {x : ℝ} (hx : 1 < x) {p : ℕ} (hp : p ∈ primes x)
    (hbig : edge x 1 < p) : ∃ i ∈ blockIndices, p ∈ block x i := by
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
  have hpX := (mem_primes_iff hx0.le).1 hp |>.1
  let t := 30 * log p / log x
  let i := ⌈t⌉₊ - 1
  have ht1 : 1 < t := by
    have hb := log_lt_log (edge_pos hx0 1) hbig
    rw [edge, log_rpow hx0, Nat.cast_one] at hb
    exact (lt_div_iff₀ hl).2 (by linarith)
  have ht30 : t ≤ 30 := (div_le_iff₀ hl).2 (by linarith [log_le_log hp0 hpX])
  have hc1 : 1 < ⌈t⌉₊ := Nat.lt_ceil.2 (by simpa only [Nat.cast_one] using ht1)
  have hc30 : ⌈t⌉₊ ≤ 30 := Nat.ceil_le.2 (by exact_mod_cast ht30)
  have hi : i ∈ blockIndices := mem_Ico.2 ⟨by dsimp only [i]; omega, by dsimp only [i]; omega⟩
  have hil : (i : ℝ) < t := Nat.lt_ceil.1 (by dsimp only [i]; omega)
  have hir : t ≤ ((i + 1 : ℕ) : ℝ) := by
    rw [show i + 1 = ⌈t⌉₊ by dsimp only [i]; omega]
    exact Nat.le_ceil t
  refine ⟨i, hi, mem_filter.2 ⟨(mem_primes_iff (edge_pos hx0 _).le).2
    ⟨?_, Nat.prime_of_mem_primesLE hp⟩, ?_⟩⟩
  · apply (log_le_log_iff hp0 (edge_pos hx0 _)).1
    rw [edge, log_rpow hx0]
    have hh := (div_le_iff₀ hl).1 hir
    linarith only [hh]
  · apply (log_lt_log_iff (edge_pos hx0 _) hp0).1
    rw [edge, log_rpow hx0]
    have hh := (lt_div_iff₀ hl).1 hil
    linarith only [hh]

private theorem admissible_blocks {x : ℝ} (hx : 1 < x) {i j p q : ℕ}
    (hp : p ∈ block x i) (hq : q ∈ block x j) (hpq : x < (p : ℝ) * q) : 29 ≤ i + j := by
  have hx0 : 0 < x := by linarith
  by_contra! h
  have hpi := (mem_primes_iff (edge_pos hx0 _).le).1 (mem_filter.1 hp).1 |>.1
  have hqj := (mem_primes_iff (edge_pos hx0 _).le).1 (mem_filter.1 hq).1 |>.1
  have hij : ((i + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) ≤ 30 := by
    exact_mod_cast (show i + 1 + (j + 1) ≤ 30 by omega)
  have heq : edge x (i + 1) * edge x (j + 1) = x ^ ((((i + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) / 30) := by
    unfold edge
    rw [add_div, rpow_add hx0]
  exact hpq.not_ge <| calc
    _ ≤ edge x (i + 1) * edge x (j + 1) :=
      mul_le_mul hpi hqj (Nat.cast_nonneg _) (edge_pos hx0 _).le
    _ ≤ x ^ (1 : ℝ) := by
      rw [heq]
      exact rpow_le_rpow_of_exponent_le hx.le ((div_le_iff₀ (by norm_num : (0 : ℝ) < 30)).2 (by simpa using hij))
    _ = x := rpow_one x

private def corePairs (x : ℝ) : Finset (ℕ × ℕ) :=
  (largePairs x).filter fun z => edge x 1 < (z.1 : ℝ) ∧ edge x 1 < (z.2 : ℝ)

private theorem core_bound (x : ℝ) (hx : 1 < x) (he : 2 ≤ edge x 1) :
    (∑ z ∈ corePairs x, pqWeight z) ≤ weightFactor x ^ 2 * matrixBound (blockError x) := by
  let P := fun i : ℕ × ℕ => block x i.1 ×ˢ block x i.2
  have hsub : corePairs x ⊆ blockPairs.biUnion P := by
    intro z hz
    obtain ⟨hLarge, h1, h2⟩ := mem_filter.1 hz
    obtain ⟨hz, hzX⟩ := mem_filter.1 hLarge
    obtain ⟨hp, hq⟩ := mem_product.1 hz
    obtain ⟨i, hi, hpi⟩ := exists_block hx hp h1
    obtain ⟨j, hj, hqj⟩ := exists_block hx hq h2
    exact mem_biUnion.2 ⟨(i, j), mem_filter.2 ⟨mem_product.2 ⟨hi, hj⟩, admissible_blocks hx hpi hqj hzX⟩,
      mem_product.2 ⟨hpi, hqj⟩⟩
  have hdis : (↑blockPairs : Set (ℕ × ℕ)).PairwiseDisjoint P := by
    intro i _ j _ hij
    apply disjoint_left.2
    intro z hi hj
    obtain ⟨hi1, hi2⟩ := mem_product.1 hi
    obtain ⟨hj1, hj2⟩ := mem_product.1 hj
    by_cases h : i.1 = j.1
    · exact disjoint_left.1 (block_disjoint hx.le (fun he' => hij (Prod.ext h he'))) hi2 hj2
    · exact disjoint_left.1 (block_disjoint hx.le h) hi1 hj1
  calc
    _ ≤ ∑ z ∈ blockPairs.biUnion P, pqWeight z := sum_le_sum_of_subset_of_nonneg hsub fun z hz _ => by
      obtain ⟨i, _, hz⟩ := mem_biUnion.1 hz
      obtain ⟨hp, hq⟩ := mem_product.1 hz
      exact mul_nonneg (pWeight_nonneg (Nat.prime_of_mem_primesLE (mem_filter.1 hp).1))
        (pWeight_nonneg (Nat.prime_of_mem_primesLE (mem_filter.1 hq).1))
    _ ≤ _ := by
      rw [sum_biUnion hdis, matrixBound, mul_sum]
      apply sum_le_sum
      intro i hi
      obtain ⟨hi, _⟩ := mem_filter.1 hi
      obtain ⟨hi1, hi2⟩ := mem_product.1 hi
      have hfactor (j : ℕ) :
          0 ≤ ∑ p ∈ block x j, pWeight p :=
        sum_nonneg fun _ hp => pWeight_nonneg (Nat.prime_of_mem_primesLE (mem_filter.1 hp).1)
      have h₁ := block_weight_le x hx he hi1
      have h₂ := block_weight_le x hx he hi2
      calc
        _ = (∑ p ∈ block x i.1, pWeight p) * (∑ q ∈ block x i.2, pWeight q) := by
          change (∑ z ∈ block x i.1 ×ˢ block x i.2, pqWeight z) = _
          rw [sum_product, sum_mul]
          exact sum_congr rfl fun p _ => (mul_sum _ pWeight (pWeight p)).symm
        _ ≤ _ := (mul_le_mul h₁ h₂ (hfactor _) ((hfactor _).trans h₁)).trans_eq (by ring)

private def strip (x : ℝ) : Finset (ℕ × ℕ) :=
  (largePairs x).filter fun z => (z.1 : ℝ) ≤ edge x 1

private def stripMajorant (x : ℝ) : ℝ := weightFactor x * ((60 / 29) *
  (1 / 30 + mertensConstant / log x + 2 * mertensConstant * (primeHarmonic x / log x)))

private theorem strip_rows (x : ℝ) (hx : 1 < x) :
    (∑ z ∈ strip x, pqWeight z) = ∑ p ∈ primes (edge x 1), pWeight p *
      ∑ q ∈ primes x, if x / (p : ℝ) < q then pWeight q else 0 := by
  have hx0 : 0 < x := by linarith
  have he := edge_pos hx0 1
  have hex : edge x 1 ≤ x := (edge_mono hx.le (by norm_num : (1 : ℕ) ≤ 30)).trans_eq (edge_last x)
  have hs : strip x = (primes (edge x 1) ×ˢ primes x).filter (fun z => x < (z.1 : ℝ) * z.2) := by
    ext z
    simp only [strip, largePairs, mem_filter, mem_product, mem_primes_iff hx0.le, mem_primes_iff he.le]
    exact ⟨fun ⟨⟨⟨⟨_, hp⟩, hq⟩, hr⟩, hp'⟩ => ⟨⟨⟨hp', hp⟩, hq⟩, hr⟩,
      fun ⟨⟨⟨hp', hp⟩, hq⟩, hr⟩ => ⟨⟨⟨⟨hp'.trans hex, hp⟩, hq⟩, hr⟩, hp'⟩⟩
  rw [hs, sum_filter, sum_product]
  apply sum_congr rfl
  intro p hp
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  have hh : x / (p : ℝ) < q ↔ x < (p : ℝ) * q := by rw [div_lt_iff₀ hp0, mul_comm]
  simp only [hh, mul_ite, pqWeight, mul_zero]

private theorem strip_row_bound (x : ℝ) (hx : 1 < x) (he : 2 ≤ edge x 1)
    {p : ℕ} (hp : p ∈ primes (edge x 1)) :
    (∑ q ∈ primes x, if x / (p : ℝ) < q then pWeight q else 0) ≤
      weightFactor x * ((log p + 2 * mertensConstant) / ((29 / 30) * log x)) := by
  let y := x / (p : ℝ)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le
  have hp0 : 0 < (p : ℝ) := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := div_pos hx0 hp0
  have hl := log_pos hx
  have hF : 0 ≤ weightFactor x := by unfold weightFactor; positivity [show 0 < edge x 1 by linarith]
  have hyx : y ≤ x := (div_le_iff₀ hp0).2 (le_mul_of_one_le_right hx0.le hp1)
  have hple : (p : ℝ) ≤ edge x 1 := (mem_primes_iff (by linarith : 0 ≤ edge x 1)).1 hp |>.1
  have hlogp := log_le_log hp0 hple
  rw [edge, log_rpow hx0, Nat.cast_one] at hlogp
  have hlogy : log y = log x - log p := log_div hx0.ne' hp0.ne'
  have hly : (29 / 30 : ℝ) * log x ≤ log y := by rw [hlogy]; linarith
  have hey : edge x 1 ≤ y := by
    apply (log_le_log_iff (edge_pos hx0 1) hy0).1
    rw [edge, log_rpow hx0, Nat.cast_one]
    linarith
  have hratio : log (log x / log y) ≤ log p / log y := by
    have h' : 0 < log y := lt_of_lt_of_le (by positivity) hly
    have hh := log_le_sub_one_of_pos (div_pos hl h')
    refine hh.trans_eq ?_
    have heq : log x - log y = log p := by rw [hlogy]; ring
    rw [← heq, sub_div, div_self h'.ne']
  calc
    _ ≤ ∑ q ∈ primes x, if y < (q : ℝ) then weightFactor x * (1 / (q : ℝ)) else 0 := by
      apply sum_le_sum
      intro q hq
      split_ifs with h
      · exact pWeight_le_factor (edge_pos hx0 1) (Nat.prime_of_mem_primesLE hq) (hey.trans h.le)
      · exact le_rfl
    _ = weightFactor x * (primeHarmonic x - primeHarmonic y) := by
      unfold primeHarmonic
      rw [← sum_prime_interval (fun q => 1 / (q : ℝ)) hy0.le hyx, mul_sum]
      simp only [mul_ite, mul_zero]
    _ ≤ weightFactor x * ((log p + 2 * mertensConstant) / log y) := by
      apply mul_le_mul_of_nonneg_left _ hF
      exact (harmonic_interval_upper x y (he.trans hey) hyx).trans (by rw [add_div]; exact add_le_add hratio le_rfl)
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
      (add_nonneg (log_nonneg hp1) (mul_nonneg (by norm_num) mertensConstant_pos.le)) (by positivity) hly) hF

private theorem strip_bound (x : ℝ) (hx : 1 < x) (he : 2 ≤ edge x 1) :
    (∑ z ∈ strip x, pqWeight z) ≤ stripMajorant x := by
  have hF : 0 ≤ weightFactor x := by unfold weightFactor; positivity [show 0 < edge x 1 by linarith]
  have hl : 0 < log x := log_pos hx
  have hM := mertensConstant_pos
  have hS : (∑ p ∈ primes (edge x 1), (log p + 2 * mertensConstant) / (p : ℝ)) =
      primeLogMoment (edge x 1) + 2 * mertensConstant * primeHarmonic (edge x 1) := by
    simp only [primeLogMoment, primeHarmonic, add_div, sum_add_distrib, mul_sum, ← mul_div_assoc, mul_one]
  have heX : edge x 1 ≤ x := (edge_mono hx.le (by norm_num : (1 : ℕ) ≤ 30)).trans_eq (edge_last x)
  have hL : primeLogMoment (edge x 1) ≤ log x / 30 + mertensConstant := by
    have hh := (abs_le.1 (mertens_first (edge x 1) (by linarith))).2
    have hlog : log (edge x 1) = log x / 30 := by
      rw [edge, log_rpow (by linarith : 0 < x), Nat.cast_one]
      ring
    linarith only [hh, hlog]
  rw [strip_rows x hx]
  calc
    _ ≤ ∑ p ∈ primes (edge x 1), (2 / (p : ℝ)) *
        (weightFactor x * ((log p + 2 * mertensConstant) / ((29 / 30) * log x))) := by
      apply sum_le_sum
      intro p hp
      exact mul_le_mul (pWeight_le_twice (Nat.prime_of_mem_primesLE hp)) (strip_row_bound x hx he hp)
        (sum_nonneg fun q hq => by split_ifs; exacts [pWeight_nonneg (Nat.prime_of_mem_primesLE hq), le_rfl]) (by positivity)
    _ = (weightFactor x * (2 / ((29 / 30) * log x))) *
        (primeLogMoment (edge x 1) + 2 * mertensConstant * primeHarmonic (edge x 1)) := by
      rw [← hS, mul_sum]
      exact sum_congr rfl fun p _ => by ring
    _ ≤ (weightFactor x * (2 / ((29 / 30) * log x))) *
        (log x / 30 + mertensConstant + 2 * mertensConstant * primeHarmonic x) :=
      mul_le_mul_of_nonneg_left (add_le_add hL (mul_le_mul_of_nonneg_left (harmonic_mono heX) (by positivity)))
        (by positivity)
    _ = _ := by unfold stripMajorant; field_simp; ring

private theorem hs_decompose (x : ℝ) : hsSq x ≤
    2 * (∑ z ∈ strip x, pqWeight z) + ∑ z ∈ corePairs x, pqWeight z := by
  have hs : (∑ z ∈ largePairs x, if (z.2 : ℝ) ≤ edge x 1 then pqWeight z else 0) =
      ∑ z ∈ strip x, pqWeight z := by
    unfold strip
    rw [sum_filter]
    apply sum_equiv (Equiv.prodComm ℕ ℕ)
    · intro z
      simp [largePairs, primePairs, mul_comm, and_comm]
    · intro z _
      simp [pqWeight, mul_comm]
  change (∑ z ∈ largePairs x, pqWeight z) ≤ _
  calc
    _ ≤ (∑ z ∈ strip x, pqWeight z) +
          (∑ z ∈ largePairs x, if (z.2 : ℝ) ≤ edge x 1 then pqWeight z else 0) +
          (∑ z ∈ corePairs x, pqWeight z) := by
      rw [strip, corePairs, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_le_sum
      intro z hz
      obtain ⟨hp, hq⟩ := mem_product.1 (mem_filter.1 hz).1
      have hW : 0 ≤ pqWeight z :=
        mul_nonneg (pWeight_nonneg (Nat.prime_of_mem_primesLE hp)) (pWeight_nonneg (Nat.prime_of_mem_primesLE hq))
      simp only [← not_le]
      by_cases hp : (z.1 : ℝ) ≤ edge x 1 <;> by_cases hq : (z.2 : ℝ) ≤ edge x 1 <;>
        simp [hp, hq, hW]
    _ = _ := by rw [hs, two_mul]

set_option maxRecDepth 8192 in
/-- The Hilbert–Schmidt norm squared is eventually at most `1.9`. Small-prime
strips cost at most `2/29` each in the limit, including their weights. -/
theorem hsSq_eventually_le : ∀ᶠ x : ℝ in atTop, hsSq x ≤ 19 / 10 := by
  have hF : Tendsto weightFactor atTop (𝓝 1) := by
    unfold weightFactor
    simpa only [add_zero] using (first_edge_tendsto.const_div_atTop 2).const_add 1
  have he : Tendsto blockError atTop (𝓝 0) := tendsto_log_atTop.const_div_atTop _
  have hS : Tendsto stripMajorant atTop (𝓝 (2 / 29)) := by
    have h := hF.mul ((((tendsto_log_atTop.const_div_atTop mertensConstant).const_add (1 / 30 : ℝ)).add
      (harmonic_div_log_tendsto_zero.const_mul (2 * mertensConstant))).const_mul (60 / 29 : ℝ))
    unfold stripMajorant
    simpa only [add_zero, mul_zero, one_mul, show (60 / 29 * (1 / 30) : ℝ) = 2 / 29 by norm_num] using h
  have hC := (hF.pow 2).mul ((continuous_matrixBound.tendsto 0).comp he)
  have hMajor : Tendsto (fun x => 2 * stripMajorant x + weightFactor x ^ 2 * matrixBound (blockError x))
      atTop (𝓝 (4 / 29 + matrixBound 0)) := by
    simpa only [one_pow, one_mul, Function.comp_apply, show (2 * (2 / 29) : ℝ) = 4 / 29 by norm_num] using
      (hS.const_mul 2).add hC
  have hsum : 4 / 29 + matrixBound 0 < (4 / 29 : ℝ) + 17112 / 10000 :=
    add_lt_add_right matrixBound_zero_lt (4 / 29 : ℝ)
  have hlt := hsum.trans (show (4 / 29 : ℝ) + 17112 / 10000 < 19 / 10 by norm_num)
  filter_upwards [hMajor.eventually_lt_const hlt, eventually_ge_atTop (2 : ℝ),
    first_edge_tendsto.eventually (eventually_ge_atTop (2 : ℝ))] with x h hx he
  exact (hs_decompose x).trans <|
    (add_le_add (mul_le_mul_of_nonneg_left (strip_bound x (by linarith) he) (by norm_num))
      (core_bound x (by linarith) he)).trans h.le

end

end Erdos1122.Spectral
