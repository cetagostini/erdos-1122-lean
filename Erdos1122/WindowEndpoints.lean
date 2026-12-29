module

public import Erdos1122.Intervals.GoodWindow
public import Erdos1122.MeanSquareHypothesis

@[expose] public section

namespace Erdos1122

open Finset Filter

/-- The forward estimate controls backward windows whose right endpoints are at least `2h`.
Every sample of such a backward window lies between `1` and the cutoff. -/
theorem exists_good_interior_window :
    ∀ L V η : ℝ, 0 ≤ L → 0 ≤ V → 0 < η → ∃ h : ℕ, 0 < h ∧
      ∀ᶠ X : ℝ in atTop, ∀ f : ℕ → ℝ, IsStronglyAdditive f →
        (∀ p : ℕ, p.Prime → |f p| ≤ L) → primeMoment f X 2 ≤ V →
        (∑ n ∈ Icc (h + h) ⌊X⌋₊,
          (1 / X) * (backwardWindowAverage h f n - primeCenter f X) ^ 2) ≤ η := by
  classical
  intro L V η hL _ hη
  obtain ⟨h, _, hh, hforward⟩ := P1122.weak_mangerel_short_interval (V := V) hL hη 1
  refine ⟨h, hh, ?_⟩
  have hfloor : Tendsto (fun X : ℝ => ⌊X⌋₊) atTop atTop := tendsto_nat_floor_atTop
  filter_upwards [hfloor.eventually hforward, eventually_ge_atTop (1 : ℝ)] with X hforwardX hX
  intro f hf hcoeff hmass
  let N := ⌊X⌋₊
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hN : 1 ≤ N := (Nat.le_floor_iff hX0).2 (by simpa using hX)
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  have hnorm : (1 / X) ≤ 1 / (N : ℝ) :=
    one_div_le_one_div_of_le hNr (Nat.floor_le hX0)
  have hcenter : primeCenter f X = P1122.primeMean N f := rfl
  have hvariance : P1122.primeVariance N f ≤ V := by
    simpa only [primeMoment, P1122.primeVariance, P1122.primeVarianceOn, sq_abs] using hmass
  have hbound := hforwardX f (fun p hp => hcoeff p (Nat.prime_of_mem_primesLE hp)) hvariance
  have htrunc (m : ℕ) (hm : 0 < m) (hmN : m ≤ N) : P1122.truncatedAdditive N f m = f m := by
    have hfilter : m.primeFactors.filter (· ∈ Nat.primesLE N) = m.primeFactors :=
      filter_eq_self.mpr fun p hp => Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_mem_primeFactors hp).trans hmN, Nat.prime_of_mem_primeFactors hp⟩
    rw [P1122.truncatedAdditive, P1122.additiveOn, hfilter]
    exact (hf m hm).symm
  have havg (n : ℕ) (hn : n ∈ Icc (h + h) N) :
      backwardWindowAverage h f n =
        P1122.shortAverage h (P1122.truncatedAdditive N f) (n - h) := by
    obtain ⟨hn₀, hnN⟩ := mem_Icc.mp hn
    simp only [backwardWindowAverage, P1122.shortAverage, div_eq_mul_inv, one_mul]
    rw [mul_comm ((h : ℝ)⁻¹)]
    congr 1
    rw [← sum_range_reflect (fun j => f (n - j)) h]
    apply sum_congr rfl
    intro j hj
    have hjh := mem_range.mp hj
    rw [htrunc _ (by omega) (by omega), show n - (h - 1 - j) = n - h + (j + 1) by omega]
  change (∑ n ∈ Icc (h + h) N,
    (1 / X) * (backwardWindowAverage h f n - primeCenter f X) ^ 2) ≤ η
  rw [← mul_sum]
  calc
    _ ≤ (1 / (N : ℝ)) * (∑ n ∈ Icc (h + h) N,
        (backwardWindowAverage h f n - primeCenter f X) ^ 2) :=
      mul_le_mul_of_nonneg_right hnorm (sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ (1 / (N : ℝ)) * (∑ n ∈ Icc h N,
        (P1122.shortAverage h (P1122.truncatedAdditive N f) n - P1122.primeMean N f) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_injOn (fun n => n - h)
      · intro n hn m hm he
        have hn₀ := (mem_Icc.mp hn).1
        have hm₀ := (mem_Icc.mp hm).1
        change n - h = m - h at he
        omega
      · intro m hm
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
        obtain ⟨hn₀, hnN⟩ := mem_Icc.mp hn
        exact mem_Icc.mpr ⟨by omega, (Nat.sub_le n h).trans hnN⟩
      · intro n hn
        rw [havg n hn, hcenter]
      · intro n _ _
        exact sq_nonneg _
    _ ≤ η := hbound.le

end Erdos1122
