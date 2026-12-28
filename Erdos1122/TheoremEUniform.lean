module

public import Erdos1122.DyadicCover

/-! # The uniform short-interval estimate for Theorem E -/

@[expose] public section

namespace Erdos1122.TheoremE

open Finset Real Filter Topology Statements

set_option autoImplicit false
noncomputable section

/-- The window threshold depends only on the coefficient and prime-mass bounds and the
requested error, not on the family. The mass bound only needs to hold eventually. -/
theorem short_interval_second_moment_uniform (hM : Mangerel)
    (L V : ℝ) (hL : 0 ≤ L) (hV : 0 ≤ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η →
      ∀ᶠ H : ℕ in atTop, 10 ≤ H ∧
        ∀ z : ℝ → ℕ → ℝ, (∀ X, IsStronglyAdditive (z X)) →
          (∀ X p, p.Prime → |z X p| ≤ L) →
          (∀ᶠ X : ℝ in atTop, primeMoment (z X) X 2 ≤ V) →
          (∀ᶠ X : ℝ in atTop,
            initialMean (fun n => (z X n - primeCenter (z X) X) ^ 4) X ≤ C) ∧
          IsBoundedUnder (· ≤ ·) atTop (fun X : ℝ => shortIntervalMoment H (z X) X 2) ∧
          limsup (fun X : ℝ => shortIntervalMoment H (z X) X 2) atTop ≤ η := by
  obtain ⟨C, hC, hfourth⟩ := stronglyAdditive_fourth_moment L V hL hV
  obtain ⟨A, _, hfirst⟩ := dyadic_centered_first_bound hM L V
  refine ⟨C, hC, fun η hη => ?_⟩
  have htail : Tendsto (fun J => sqrt (dyadicRatio J * C)) atTop (𝓝 0) := by
    have hr : Tendsto dyadicRatio atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa using (hr.mul_const C).sqrt
  obtain ⟨J, hJ⟩ := (htail.eventually (eventually_lt_nhds (show 0 < η / 2 by positivity))).exists
  let γ := η / (2 * ((J : ℝ) + 1))
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hpoly : Tendsto (fun β : ℝ => β ^ 2 * (2 * C)) (𝓝[>] 0) (𝓝 0) := by
    convert! ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).mul_const (2 * C) using 1
    simp
  obtain ⟨β, hβ, hβsmall⟩ :=
    ((show ∀ᶠ β : ℝ in 𝓝[>] 0, 0 < β from self_mem_nhdsWithin).and
      (hpoly.eventually (eventually_lt_nhds (pow_pos hγ 3)))).exists
  have hwindow : Tendsto (fun H => A * mangerelWindowError H) atTop (𝓝 0) := by
    simpa using mangerelWindowError_tendsto.const_mul A
  filter_upwards [eventually_ge_atTop (10 : ℕ),
    hwindow.eventually (eventually_lt_nhds (show 0 < β / 2 by positivity))] with H hH hwindowH
  refine ⟨hH, ?_⟩
  intro z hz hcoeff hmass
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show H ≠ 0 by omega)
  let F : ℝ → ℝ := fun X => shortIntervalMoment (k + 1) (z X) X 2
  let band : ℕ → ℝ → ℝ := fun j X => dyadicSecondMoment (k + 1) (z X) (dyadicRatio j * X)
  have h4 : ∀ᶠ X : ℝ in atTop,
      initialMean (fun n => (z X n - primeCenter (z X) X) ^ 4) X ≤ C := by
    filter_upwards [hmass, eventually_ge_atTop (2 : ℝ)] with X hm hX
    exact hfourth (z X) (hz X) X hX (fun p hp => hcoeff X p (Nat.prime_of_mem_primesLE hp)) hm
  have hshort4 : ∀ᶠ X : ℝ in atTop, shortIntervalMoment (k + 1) (z X) X 4 ≤ C := by
    filter_upwards [h4, eventually_gt_atTop (0 : ℝ)] with X h4X hX
    exact shortInterval_fourth_bound k (z X) X C hX h4X
  refine ⟨h4, ⟨C + 1, ?_⟩, ?_⟩
  · change ∀ᶠ X : ℝ in atTop, F X ≤ C + 1
    filter_upwards [hshort4, eventually_gt_atTop (0 : ℝ)] with X hh hX
    exact shortInterval_second_bound k (z X) X C hX hh
  have hband_nonneg (j : ℕ) (X : ℝ) : 0 ≤ band j X :=
    sum_nonneg fun _ hn => mul_nonneg (div_nonneg (by norm_num) (dyadic_member_pos hn).le) (sq_nonneg _)
  have hband (j : ℕ) : ∀ᶠ X : ℝ in atTop, band j X ≤ γ := by
    let Y : ℝ → ℝ := fun X => dyadicRatio j * X
    have hscale : Tendsto Y atTop atTop := tendsto_id.const_mul_atTop (dyadicRatio_pos j)
    let b : ℝ → ℝ := fun X => A * mangerelCutoffError (Y X) +
      4 * L * (Nat.primeCounting ⌊Y X⌋₊ : ℝ) / Y X
    have hb : Tendsto b atTop (𝓝 0) := by
      convert! ((mangerelCutoffError_tendsto.comp hscale).const_mul A).add
        ((primeCounting_ratio_tendsto_zero.comp hscale).const_mul (4 * L)) using 1
      · ext X
        dsimp [b]
        ring
      · simp
    filter_upwards [hscale.eventually (eventually_ge_atTop (max 2 (100 * ((k + 1 : ℕ) : ℝ)))),
      hmass, eventually_ge_atTop (2 : ℝ),
      hb.eventually (eventually_lt_nhds (show 0 < β / 2 by positivity))] with X hY hm hX hbX
    have hY2 : 2 ≤ Y X := (le_max_left _ _).trans hY
    have hHY : ((k + 1 : ℕ) : ℝ) ≤ Y X / 100 := by
      linarith [le_max_right 2 (100 * ((k + 1 : ℕ) : ℝ))]
    have hc' (p : ℕ) (hp : p ∈ Nat.primesLE ⌊Y X⌋₊) : |z X p| ≤ L :=
      hcoeff X p (Nat.prime_of_mem_primesLE hp)
    have hm' : primeMoment (z X) (Y X) 2 ≤ V :=
      (primeMoment_mono (z X) 2 (mul_le_of_le_one_left (by linarith) (dyadicRatio_le_one j))).trans hm
    have h1X := hfirst (z X) (hz X) (Y X) hY2 hc' hm' (k + 1) hH hHY
    have h4X := dyadic_centered_fourth_bound (z X) (Y X) (k + 1) hY2 (by omega) hHY C
      (hfourth (z X) (hz X) (Y X) hY2 hc' hm')
    let t := dyadicIndices (Y X)
    let w : ℕ → ℝ := fun _ => 2 / Y X
    let g : ℕ → ℝ := fun n => backwardWindowAverage (k + 1) (z X) n - primeCenter (z X) (Y X)
    have hw : ∀ n ∈ t, 0 ≤ w n := fun _ _ => div_nonneg (by norm_num) (by linarith)
    change (∑ n ∈ t, w n * |g n|) ≤ _ at h1X
    change (∑ n ∈ t, w n * g n ^ 4) ≤ 2 * C at h4X
    change (∑ n ∈ t, w n * g n ^ 2) ≤ γ
    have h1small : (∑ n ∈ t, w n * |g n|) ≤ β := by
      change A * mangerelWindowError (k + 1) < β / 2 at hwindowH
      change A * mangerelCutoffError (Y X) +
        4 * L * (Nat.primeCounting ⌊Y X⌋₊ : ℝ) / Y X < β / 2 at hbX
      linarith only [h1X, hwindowH, hbX]
    have h1n : 0 ≤ ∑ n ∈ t, w n * |g n| :=
      sum_nonneg fun n hn => mul_nonneg (hw n hn) (abs_nonneg _)
    have h4n : 0 ≤ ∑ n ∈ t, w n * g n ^ 4 :=
      sum_nonneg fun n hn => mul_nonneg (hw n hn) (by positivity)
    apply (pow_le_pow_iff_left₀ (hband_nonneg j X) hγ.le (by decide : 3 ≠ 0)).1
    exact (weighted_moment_interpolation t w g hw).trans
      ((mul_le_mul (pow_le_pow_left₀ h1n h1small 2) h4X h4n (sq_nonneg β)).trans hβsmall.le)
  have hcover : limsup F atTop ≤
      (∑ j ∈ range J, limsup (band j) atTop) + sqrt (dyadicRatio J * C) := by
    apply finite_band_limsup_bound (range J) F band
      (fun X => ∑ j ∈ range J,
        2 * (primeCenter (z X) X - primeCenter (z X) (dyadicRatio j * X)) ^ 2)
      (sqrt (dyadicRatio J * C)) (fun X => shortIntervalMoment_nonneg k (z X) X)
      (fun j _ => ⟨γ, hband j⟩)
    · convert! tendsto_finsetSum (range J) (fun j _ =>
        ((primeCenter_fixed_ratio_tendsto_zero z L (dyadicRatio j)
          (dyadicRatio_pos j) (dyadicRatio_le_one j) hcoeff).pow 2).const_mul 2) using 1
      simp
    · filter_upwards [hshort4, eventually_gt_atTop (0 : ℝ)] with X hh hX
      exact shortInterval_dyadic_cover k J (z X) X C hX hh
  have hsum : (∑ j ∈ range J, limsup (band j) atTop) ≤ (J : ℝ) * γ := by
    simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum (s := range J)
      (fun j _ => limsup_le_of_le (isCoboundedUnder_le_of_le atTop (hband_nonneg j)) (hband j))
  have hγJ : (J : ℝ) * γ ≤ η / 2 := calc
    _ ≤ ((J : ℝ) + 1) * γ := mul_le_mul_of_nonneg_right (by linarith) hγ.le
    _ = _ := by dsimp [γ]; field_simp
  change limsup F atTop ≤ η
  linarith only [hcover, hsum, hγJ, hJ]

end

end Erdos1122.TheoremE
