module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.SingleAxisNonOsc

@[expose] public section

noncomputable section

namespace EllipseOrders

open Filter UltraTree ShapeEllipseU

/-! ### Part 1: Nonnegative Quartic Odd-Coefficient Bounds & Dual-Quartic `nearDisk` -/

/-- For any nonnegative quartic `A0 + A1 w + A2 w² + A3 w³ + A4 w⁴ ≥ 0` with `0 < A4`:
if `IsLittleO A0 A4` and `IsLittleO A2 A4`, then `IsLittleO A1 A4` and `IsLittleO A3 A4`. -/
lemma nonneg_quartic_odd_o {T : UltraTree} {A0 A1 A2 A3 A4 : T.carrier}
    (hA4 : 0 < A4)
    (hnn : ∀ w : T.carrier, 0 ≤ A0 + A1 * w + A2 * w ^ 2 + A3 * w ^ 3 + A4 * w ^ 4)
    (h0 : IsLittleO A0 A4) (h2 : IsLittleO A2 A4) :
    IsLittleO A1 A4 ∧ IsLittleO A3 A4 := by
  have hodd : ∀ r : T.carrier, 0 < r →
      |A1 * r + A3 * r ^ 3| ≤ A0 + A2 * r ^ 2 + A4 * r ^ 4 := fun r _ => by
    have hp := hnn r
    have hm := hnn (-r)
    rw [abs_le]; constructor <;> linarith
  have hA1_bd : ∀ r : T.carrier, 0 < r →
      6 * r * |A1| ≤ 9 * |A0| + 12 * |A2| * r ^ 2 + 24 * A4 * r ^ 4 := fun r hr => by
    have h1 := hodd r hr
    have h2' := hodd (2 * r) (by positivity)
    have htri : |8 * (A1 * r + A3 * r ^ 3) - (A1 * (2 * r) + A3 * (2 * r) ^ 3)| ≤
        8 * |A1 * r + A3 * r ^ 3| + |A1 * (2 * r) + A3 * (2 * r) ^ 3| := by
      have := abs_sub (8 * (A1 * r + A3 * r ^ 3)) (A1 * (2 * r) + A3 * (2 * r) ^ 3)
      rwa [abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 8)] at this
    have hlhs : |8 * (A1 * r + A3 * r ^ 3) - (A1 * (2 * r) + A3 * (2 * r) ^ 3)| = 6 * r * |A1| := by
      have : 8 * (A1 * r + A3 * r ^ 3) - (A1 * (2 * r) + A3 * (2 * r) ^ 3) = (6 * r) * A1 := by ring
      rw [this, abs_mul, abs_of_pos (by positivity : (0 : T.carrier) < 6 * r)]
    rw [hlhs] at htri
    have ha0 : A0 ≤ |A0| := le_abs_self A0
    have ha2 : A2 * r ^ 2 ≤ |A2| * r ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self A2) (sq_nonneg r)
    have hr2 : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
    have hr4 : (2 * r) ^ 4 = 16 * r ^ 4 := by ring
    rw [hr2, hr4] at h2'
    linarith
  have hA3_bd : ∀ r : T.carrier, 0 < r →
      6 * r ^ 3 * |A3| ≤ 3 * |A0| + 6 * |A2| * r ^ 2 + 18 * A4 * r ^ 4 := fun r hr => by
    have h1 := hodd r hr
    have h2' := hodd (2 * r) (by positivity)
    have htri : |(A1 * (2 * r) + A3 * (2 * r) ^ 3) - 2 * (A1 * r + A3 * r ^ 3)| ≤
        |A1 * (2 * r) + A3 * (2 * r) ^ 3| + 2 * |A1 * r + A3 * r ^ 3| := by
      have := abs_sub (A1 * (2 * r) + A3 * (2 * r) ^ 3) (2 * (A1 * r + A3 * r ^ 3))
      rwa [abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2)] at this
    have hlhs : |(A1 * (2 * r) + A3 * (2 * r) ^ 3) - 2 * (A1 * r + A3 * r ^ 3)| = 6 * r ^ 3 * |A3| := by
      have : (A1 * (2 * r) + A3 * (2 * r) ^ 3) - 2 * (A1 * r + A3 * r ^ 3) = (6 * r ^ 3) * A3 := by ring
      rw [this, abs_mul, abs_of_pos (by positivity : (0 : T.carrier) < 6 * r ^ 3)]
    rw [hlhs] at htri
    have ha0 : A0 ≤ |A0| := le_abs_self A0
    have ha2 : A2 * r ^ 2 ≤ |A2| * r ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self A2) (sq_nonneg r)
    have hr2 : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
    have hr4 : (2 * r) ^ 4 = 16 * r ^ 4 := by ring
    rw [hr2, hr4] at h2'
    linarith
  constructor
  · refine ⟨hA4.ne', ?_⟩
    rw [isInfinitesimal_iff_lt]; intro ε₀ hε₀
    set ε := min ε₀ 1
    have hε : 0 < ε := lt_min hε₀ one_pos
    have hε_le : ofReal T ε ≤ ofReal T ε₀ := (ofReal_le_iff T).mpr (min_le_left _ _)
    have hε_le1 : ε ≤ 1 := min_le_right _ _
    set r_r : ℝ := ε / 10
    have hr_r : 0 < r_r := by positivity
    set r : T.carrier := ofReal T r_r
    have hr : 0 < r := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hr_r
    have h0_lt := (isInfinitesimal_iff_lt.mp h0.2) (ε * r_r / 6) (by positivity)
    have h2_lt := (isInfinitesimal_iff_lt.mp h2.2) (ε / (12 * r_r)) (by positivity)
    rw [abs_div, abs_of_pos hA4, div_lt_iff₀ hA4] at h0_lt h2_lt
    have hb := hA1_bd r hr
    have h0_c : 9 * |A0| < (3 / 2 : T.carrier) * ofReal T ε * r * A4 := by
      have h1 : 9 * |A0| < 9 * (ofReal T (ε * r_r / 6) * A4) := mul_lt_mul_of_pos_left h0_lt (by norm_num)
      have h2 : 9 * (ofReal T (ε * r_r / 6) * A4) = (3 / 2 : T.carrier) * ofReal T ε * r * A4 := by
        dsimp only [r]; rw [map_div₀, map_mul, map_ofNat]; ring
      linarith only [h1, h2]
    have h2_c : 12 * |A2| * r ^ 2 < ofReal T ε * r * A4 := by
      have h1 : 12 * |A2| * r ^ 2 < 12 * (ofReal T (ε / (12 * r_r)) * A4) * r ^ 2 :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h2_lt (by norm_num)) (pow_pos hr 2)
      have h2 : 12 * (ofReal T (ε / (12 * r_r)) * A4) * r ^ 2 = ofReal T ε * r * A4 := by
        dsimp only [r]; rw [map_div₀, map_mul, map_ofNat]
        have hr_ne : ofReal T r_r ≠ 0 := hr.ne'
        field_simp [hr_ne]
      linarith only [h1, h2]
    have h4_c : 24 * A4 * r ^ 4 ≤ ofReal T ε * r * A4 := by
      have h1 : 24 * r_r ^ 3 ≤ ε := by
        dsimp only [r_r]
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith
        have : ε ^ 3 ≤ ε := by nlinarith [hε, hε2]
        nlinarith [hε, hε_le1]
      have h2 : 24 * r ^ 3 ≤ ofReal T ε := by
        have := (ofReal_le_iff T).mpr h1; rwa [map_mul, map_pow, map_ofNat] at this
      have h3 := mul_le_mul_of_nonneg_right h2 (mul_pos hr hA4).le
      linarith only [h3, show 24 * r ^ 3 * (r * A4) = 24 * A4 * r ^ 4 by ring]
    rw [abs_div, abs_of_pos hA4, div_lt_iff₀ hA4]
    have h6 : 6 * r * |A1| < 6 * r * (ofReal T ε * A4) := by
      have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
      have : 0 < ofReal T ε * r * A4 := mul_pos (mul_pos hεT hr) hA4
      linarith only [hb, h0_c, h2_c, h4_c, this]
    have hlt : |A1| < ofReal T ε * A4 := by nlinarith only [h6, hr]
    exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hε_le hA4.le)
  · refine ⟨hA4.ne', ?_⟩
    rw [isInfinitesimal_iff_lt]; intro ε₀ hε₀
    set ε := min ε₀ 1
    have hε : 0 < ε := lt_min hε₀ one_pos
    have hε_le : ofReal T ε ≤ ofReal T ε₀ := (ofReal_le_iff T).mpr (min_le_left _ _)
    set r_r : ℝ := ε / 10
    have hr_r : 0 < r_r := by positivity
    set r : T.carrier := ofReal T r_r
    have hr : 0 < r := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hr_r
    have h0_lt := (isInfinitesimal_iff_lt.mp h0.2) (ε * r_r ^ 3 / 3) (by positivity)
    have h2_lt := (isInfinitesimal_iff_lt.mp h2.2) (ε * r_r / 6) (by positivity)
    rw [abs_div, abs_of_pos hA4, div_lt_iff₀ hA4] at h0_lt h2_lt
    have hb := hA3_bd r hr
    have h0_c : 3 * |A0| < ofReal T ε * r ^ 3 * A4 := by
      have h1 : 3 * |A0| < 3 * (ofReal T (ε * r_r ^ 3 / 3) * A4) := mul_lt_mul_of_pos_left h0_lt (by norm_num)
      have h2 : 3 * (ofReal T (ε * r_r ^ 3 / 3) * A4) = ofReal T ε * r ^ 3 * A4 := by
        dsimp only [r]; rw [map_div₀, map_mul, map_pow, map_ofNat]; ring
      linarith only [h1, h2]
    have h2_c : 6 * |A2| * r ^ 2 < ofReal T ε * r ^ 3 * A4 := by
      have h1 : 6 * |A2| * r ^ 2 < 6 * (ofReal T (ε * r_r / 6) * A4) * r ^ 2 :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h2_lt (by norm_num)) (pow_pos hr 2)
      have h2 : 6 * (ofReal T (ε * r_r / 6) * A4) * r ^ 2 = ofReal T ε * r ^ 3 * A4 := by
        dsimp only [r]; rw [map_div₀, map_mul, map_ofNat]; ring
      linarith only [h1, h2]
    have h4_c : 18 * A4 * r ^ 4 ≤ 2 * ofReal T ε * r ^ 3 * A4 := by
      have h1 : 18 * r_r ≤ 2 * ε := by dsimp only [r_r]; linarith
      have h2 : 18 * r ≤ 2 * ofReal T ε := by
        have := (ofReal_le_iff T).mpr h1; rwa [map_mul, map_mul, map_ofNat, map_ofNat] at this
      have h3 := mul_le_mul_of_nonneg_right h2 (mul_pos (pow_pos hr 3) hA4).le
      linarith only [h3, show 18 * r * (r ^ 3 * A4) = 18 * A4 * r ^ 4 by ring,
        show 2 * ofReal T ε * (r ^ 3 * A4) = 2 * ofReal T ε * r ^ 3 * A4 by ring]
    rw [abs_div, abs_of_pos hA4, div_lt_iff₀ hA4]
    have h6 : 6 * r ^ 3 * |A3| < 6 * r ^ 3 * (ofReal T ε * A4) := by
      have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
      have : 0 < ofReal T ε * r ^ 3 * A4 := mul_pos (mul_pos hεT (pow_pos hr 3)) hA4
      linarith only [hb, h0_c, h2_c, h4_c, this]
    have hlt : |A3| < ofReal T ε * A4 := by nlinarith only [h6, pow_pos hr 3]
    exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hε_le hA4.le)

/-- Uniform odd-coefficient bound for a nonnegative quartic: if `|A0|, |A2|, |A4| ≤ M`, then
`|A1| ≤ 8 * M` and `|A3| ≤ 5 * M`. -/
lemma nonneg_quartic_odd_le {T : UltraTree} {A0 A1 A2 A3 A4 M : T.carrier}
    (hnn : ∀ w : T.carrier, 0 ≤ A0 + A1 * w + A2 * w ^ 2 + A3 * w ^ 3 + A4 * w ^ 4)
    (h0 : |A0| ≤ M) (h2 : |A2| ≤ M) (h4 : |A4| ≤ M) :
    |A1| ≤ 8 * M ∧ |A3| ≤ 5 * M := by
  have h1p := hnn 1; have h1m := hnn (-1); have h2p := hnn 2; have h2m := hnn (-2)
  have h1 : |A1 + A3| ≤ A0 + A2 + A4 := by rw [abs_le]; constructor <;> linarith
  have h2' : |2 * A1 + 8 * A3| ≤ A0 + 4 * A2 + 16 * A4 := by rw [abs_le]; constructor <;> linarith
  have ha0 : A0 ≤ M := le_trans (le_abs_self _) h0
  have ha2 : A2 ≤ M := le_trans (le_abs_self _) h2
  have ha4 : A4 ≤ M := le_trans (le_abs_self _) h4
  have h1_le : |A1 + A3| ≤ 3 * M := by linarith
  have h2_le : |2 * A1 + 8 * A3| ≤ 21 * M := by linarith
  constructor
  · have htri : |8 * (A1 + A3) - (2 * A1 + 8 * A3)| ≤ 8 * |A1 + A3| + |2 * A1 + 8 * A3| := by
      have := abs_sub (8 * (A1 + A3)) (2 * A1 + 8 * A3)
      rwa [abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 8)] at this
    have heq : 8 * (A1 + A3) - (2 * A1 + 8 * A3) = 6 * A1 := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 6)] at htri
    linarith
  · have htri : |(2 * A1 + 8 * A3) - 2 * (A1 + A3)| ≤ |2 * A1 + 8 * A3| + 2 * |A1 + A3| := by
      have := abs_sub (2 * A1 + 8 * A3) (2 * (A1 + A3))
      rwa [abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2)] at this
    have heq : (2 * A1 + 8 * A3) - 2 * (A1 + A3) = 6 * A3 := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 6)] at htri
    linarith

set_option maxHeartbeats 800000 in
/-- If `e ⊆ unitDisk2DU T` and `|e.dualCoeffk| ≤ M` (`0 ≤ k ≤ 4`, `M ≤ 1/100`), then `e.nearDisk (5 * M)`. -/
lemma nearDisk_of_dualCoeffs_le {T : UltraTree} {e : ShapeEllipseU T}
    (heB : e.toSet ⊆ unitDisk2DU T) {M : T.carrier} (hM0 : 0 ≤ M) (hM_sm : M ≤ 1 / 100)
    (h0 : |e.dualCoeff0| ≤ M) (h1 : |e.dualCoeff1| ≤ M) (h2 : |e.dualCoeff2| ≤ M)
    (h3 : |e.dualCoeff3| ≤ M) (h4 : |e.dualCoeff4| ≤ M) :
    e.nearDisk (5 * M) := by
  intro θ
  set u : T.carrier × T.carrier := (cosU T θ, sinU T θ)
  have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := cosU_sq_add_sinU_sq T θ
  have hsup_le1 : e.supportTheta θ ≤ 1 := (aMax_le_one_of_subset_unitDisk heB).2 u hu
  rw [abs_le]; refine ⟨?_, by linarith⟩
  by_cases hS : u = (0, -1)
  · have hcy_le : |e.cy| ≤ M / 2 := by
      have heq : e.dualCoeff4 - e.dualCoeff0 = 4 * e.cy := by dsimp only [ShapeEllipseU.dualCoeff0, ShapeEllipseU.dualCoeff4]; ring
      rw [abs_le]; constructor <;> linarith [(abs_le.mp h0).1, (abs_le.mp h0).2, (abs_le.mp h4).1, (abs_le.mp h4).2]
    have hs22_ge : (1 / 2 : T.carrier) ≤ e.s22 := by
      have heq : e.dualCoeff0 + e.dualCoeff4 = 2 * (1 + e.cy ^ 2 - e.s22) := by
        dsimp only [ShapeEllipseU.dualCoeff0, ShapeEllipseU.dualCoeff4]; ring
      have hcy2 : 0 ≤ e.cy ^ 2 := sq_nonneg e.cy
      linarith [(abs_le.mp h0).2, (abs_le.mp h4).2]
    have hsr_ge : (1 / 2 : T.carrier) ≤ sqrtU T e.s22 := by
      have hsq := sqrtU_sq T e.s22_pos.le; nlinarith only [hs22_ge, hsq, sqrtU_nonneg T e.s22]
    have hsup_S : e.supportTheta θ = -e.cy + sqrtU T e.s22 := by
      change e.supportFn u = _; rw [hS]; dsimp only [supportFn, halfWidth, quadForm]
      simp only [mul_zero, zero_mul, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0), neg_one_sq, mul_one]; ring
    have hfac : e.dualCoeff4 = (1 - (-e.cy + sqrtU T e.s22)) * (1 + e.cy + sqrtU T e.s22) := by
      dsimp only [ShapeEllipseU.dualCoeff4]; linear_combination sqrtU_sq T e.s22_pos.le
    have hsum_ge : (1 : T.carrier) ≤ 1 + e.cy + sqrtU T e.s22 := by linarith [(abs_le.mp hcy_le).1, hsr_ge, hM_sm]
    have hgap_nn : 0 ≤ 1 - (-e.cy + sqrtU T e.s22) := by rw [← hsup_S]; linarith
    have hle4 : 1 - e.supportTheta θ ≤ e.dualCoeff4 := by rw [hsup_S]; nlinarith only [hfac, hsum_ge, hgap_nn]
    linarith [(abs_le.mp h4).2]
  · obtain ⟨_, hu_st⟩ := uStereoU_eq_of_ne_south hu hS
    set w := u.1 / (1 + u.2)
    have hpart1 := (dualQuartic_part1_ultra T e heB w).1
    rw [dualQuartic_eq_poly_ultra] at hpart1
    have hu_eq : e.supportTheta θ = e.supportFn (uStereoU T w) := by change e.supportFn u = _; rw [← hu_st]
    rw [← hu_eq] at hpart1
    have hpoly_le : e.dualCoeff0 + e.dualCoeff1 * w + e.dualCoeff2 * w ^ 2 + e.dualCoeff3 * w ^ 3 + e.dualCoeff4 * w ^ 4 ≤
        5 * M * (1 + w ^ 2) ^ 2 := by
      have ha0 : e.dualCoeff0 ≤ M := le_trans (le_abs_self _) h0
      have ha1 : e.dualCoeff1 * w ≤ M * |w| := by
        have := le_abs_self (e.dualCoeff1 * w); rw [abs_mul] at this
        exact le_trans this (mul_le_mul_of_nonneg_right h1 (abs_nonneg w))
      have ha2 : e.dualCoeff2 * w ^ 2 ≤ M * w ^ 2 := mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) h2) (sq_nonneg w)
      have ha3 : e.dualCoeff3 * w ^ 3 ≤ M * |w| ^ 3 := by
        have := le_abs_self (e.dualCoeff3 * w ^ 3); rw [abs_mul, abs_pow] at this
        exact le_trans this (mul_le_mul_of_nonneg_right h3 (pow_nonneg (abs_nonneg w) 3))
      have ha4 : e.dualCoeff4 * w ^ 4 ≤ M * w ^ 4 := mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) h4) (by positivity)
      have hw1 : |w| ≤ 1 + w ^ 2 := by nlinarith [sq_abs w, sq_nonneg (|w| - 1)]
      have hw3 : |w| ^ 3 ≤ (1 + w ^ 2) ^ 2 := by
        have h1' : |w| ^ 2 = w ^ 2 := sq_abs w
        have h2' : |w| ^ 3 = |w| * w ^ 2 := by rw [pow_succ, h1', mul_comm]
        rw [h2']; nlinarith [hw1, sq_nonneg w]
      have hwsum : 1 + |w| + w ^ 2 + |w| ^ 3 + w ^ 4 ≤ 5 * (1 + w ^ 2) ^ 2 := by
        nlinarith [hw1, hw3, sq_nonneg w, sq_nonneg (1 + w ^ 2)]
      have hmul := mul_le_mul_of_nonneg_left hwsum hM0
      linarith only [ha0, ha1, ha2, ha3, ha4, hmul,
        show M * (5 * (1 + w ^ 2) ^ 2) = 5 * M * (1 + w ^ 2) ^ 2 by ring]
    have hden_pos : (0 : T.carrier) < (1 + w ^ 2) ^ 2 := by positivity
    have hdiv : (e.dualCoeff0 + e.dualCoeff1 * w + e.dualCoeff2 * w ^ 2 + e.dualCoeff3 * w ^ 3 + e.dualCoeff4 * w ^ 4) / (1 + w ^ 2) ^ 2 ≤ 5 * M := by
      rw [div_le_iff₀ hden_pos]; exact hpoly_le
    have hneg_nn : 0 ≤ e.supportFn (-(uStereoU T w).1, -(uStereoU T w).2) := by
      have hcy_le : |e.cy| ≤ 1 / 200 := by
        have heq : e.dualCoeff4 - e.dualCoeff0 = 4 * e.cy := by dsimp only [ShapeEllipseU.dualCoeff0, ShapeEllipseU.dualCoeff4]; ring
        rw [abs_le]; constructor <;> linarith [(abs_le.mp h0).1, (abs_le.mp h0).2, (abs_le.mp h4).1, (abs_le.mp h4).2, hM_sm]
      have hcx_le : |e.cx| ≤ 1 / 400 := by
        have heq : e.dualCoeff1 + e.dualCoeff3 = -8 * e.cx := by dsimp only [ShapeEllipseU.dualCoeff1, ShapeEllipseU.dualCoeff3]; ring
        rw [abs_le]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, (abs_le.mp h3).1, (abs_le.mp h3).2, hM_sm]
      have hs22_ge : (9 / 10 : T.carrier) ≤ e.s22 := by
        have heq : e.dualCoeff0 + e.dualCoeff4 = 2 * (1 + e.cy ^ 2 - e.s22) := by dsimp only [ShapeEllipseU.dualCoeff0, ShapeEllipseU.dualCoeff4]; ring
        linarith [(abs_le.mp h0).2, (abs_le.mp h4).2, sq_nonneg e.cy, hM_sm]
      have hs22_le : e.s22 ≤ 11 / 10 := by
        have heq : e.dualCoeff0 + e.dualCoeff4 = 2 * (1 + e.cy ^ 2 - e.s22) := by dsimp only [ShapeEllipseU.dualCoeff0, ShapeEllipseU.dualCoeff4]; ring
        have hcy2 : e.cy ^ 2 ≤ 1 / 40000 := by nlinarith only [(abs_le.mp hcy_le).1, (abs_le.mp hcy_le).2]
        linarith [(abs_le.mp h0).1, (abs_le.mp h4).1, hcy2, hM_sm]
      have hs11_ge : (9 / 10 : T.carrier) ≤ e.s11 := by
        have heq : e.dualCoeff2 = 2 * (1 - e.cy ^ 2 + e.s22) + 4 * (e.cx ^ 2 - e.s11) := rfl
        have hcy2 : e.cy ^ 2 ≤ 1 / 40000 := by nlinarith only [(abs_le.mp hcy_le).1, (abs_le.mp hcy_le).2]
        linarith [(abs_le.mp h2).2, hs22_ge, hcy2, sq_nonneg e.cx, hM_sm]
      have hs12_abs : |e.s12| ≤ 1 / 100 := by
        have heq : e.dualCoeff3 - e.dualCoeff1 = 8 * e.s12 - 8 * e.cx * e.cy := by dsimp only [ShapeEllipseU.dualCoeff1, ShapeEllipseU.dualCoeff3]; ring
        have hxy : |e.cx * e.cy| ≤ 1 / 80000 := by
          rw [abs_mul]; nlinarith only [hcx_le, hcy_le, abs_nonneg e.cx, abs_nonneg e.cy]
        rw [abs_le]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, (abs_le.mp h3).1, (abs_le.mp h3).2, (abs_le.mp hxy).1, (abs_le.mp hxy).2, hM_sm]
      rw [hu_st]; dsimp only [supportFn, halfWidth, quadForm]
      have hq_ge : (1 / 2 : T.carrier) ≤ e.s11 * (-u.1) ^ 2 + 2 * e.s12 * (-u.1) * (-u.2) + e.s22 * (-u.2) ^ 2 := by
        have h2uv : 2 * |u.1| * |u.2| ≤ 1 := by nlinarith [sq_abs u.1, sq_abs u.2, hu, sq_nonneg (|u.1| - |u.2|)]
        have hcross : -((1 / 100 : T.carrier)) ≤ 2 * e.s12 * (-u.1) * (-u.2) := by
          have habs : |2 * e.s12 * (-u.1) * (-u.2)| ≤ 1 / 100 := by
            have h1' : |2 * e.s12 * (-u.1) * (-u.2)| = |e.s12| * (2 * |u.1| * |u.2|) := by
              rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_neg, abs_of_pos (by norm_num : (0 : T.carrier) < 2)]; ring
            rw [h1']; nlinarith only [hs12_abs, h2uv, abs_nonneg e.s12, abs_nonneg u.1, abs_nonneg u.2]
          exact (abs_le.mp habs).1
        rw [neg_sq, neg_sq]; nlinarith only [hs11_ge, hs22_ge, hcross, hu, sq_nonneg u.1, sq_nonneg u.2]
      have hhw_ge : (1 / 2 : T.carrier) ≤ sqrtU T (e.s11 * (-u.1) ^ 2 + 2 * e.s12 * (-u.1) * (-u.2) + e.s22 * (-u.2) ^ 2) := by
        have hsq := sqrtU_sq T (show 0 ≤ e.s11 * (-u.1) ^ 2 + 2 * e.s12 * (-u.1) * (-u.2) + e.s22 * (-u.2) ^ 2 by linarith only [hq_ge])
        nlinarith only [hq_ge, hsq, sqrtU_nonneg T (e.s11 * (-u.1) ^ 2 + 2 * e.s12 * (-u.1) * (-u.2) + e.s22 * (-u.2) ^ 2)]
      have hlin_ge : -(1 / 100 : T.carrier) ≤ e.cx * -u.1 + e.cy * -u.2 := by
        have hu1 : |u.1| ≤ 1 := by nlinarith [sq_abs u.1, sq_nonneg u.2, hu]
        have hu2 : |u.2| ≤ 1 := by nlinarith [sq_abs u.2, sq_nonneg u.1, hu]
        have h1' : |e.cx * -u.1| ≤ 1 / 400 := by rw [abs_mul, abs_neg]; nlinarith only [hcx_le, hu1, abs_nonneg e.cx, abs_nonneg u.1]
        have h2' : |e.cy * -u.2| ≤ 1 / 200 := by rw [abs_mul, abs_neg]; nlinarith only [hcy_le, hu2, abs_nonneg e.cy, abs_nonneg u.2]
        linarith [(abs_le.mp h1').1, (abs_le.mp h2').1]
      linarith only [hhw_ge, hlin_ge]
    have hprod_le : (1 - e.supportTheta θ) * (1 + e.supportFn (-(uStereoU T w).1, -(uStereoU T w).2)) ≤ 5 * M := by
      rw [hpart1] at hdiv
      have heq : (1 + w ^ 2) ^ 2 * (1 - e.supportTheta θ) * (1 + e.supportFn (-(uStereoU T w).1, -(uStereoU T w).2)) / (1 + w ^ 2) ^ 2 =
          (1 - e.supportTheta θ) * (1 + e.supportFn (-(uStereoU T w).1, -(uStereoU T w).2)) := by
        field_simp [hden_pos.ne']
      rwa [heq] at hdiv
    nlinarith only [hprod_le, hneg_nn, hsup_le1]

/-- Affine-map membership equivalence on `ShapeEllipseU.toSet`. -/
lemma mem_affineMap_toSet_iff {T : UltraTree} (e : ShapeEllipseU T)
    (m11 m12 m21 m22 tx ty : T.carrier) (hdetM : m11 * m22 - m12 * m21 ≠ 0)
    (p : T.carrier × T.carrier) :
    (m11 * p.1 + m12 * p.2 + tx, m21 * p.1 + m22 * p.2 + ty) ∈
      (e.affineMap m11 m12 m21 m22 tx ty hdetM).toSet ↔ p ∈ e.toSet := by
  simp only [toSet, ellipseSetU, Set.mem_ofPred_eq]
  have hdet' : (e.affineMap m11 m12 m21 m22 tx ty hdetM).det = (m11 * m22 - m12 * m21) ^ 2 * e.det :=
    affineMap_det e m11 m12 m21 m22 tx ty hdetM
  rw [hdet']
  set D := m11 * m22 - m12 * m21
  have hD : D ≠ 0 := hdetM
  have he : e.det ≠ 0 := e.det_pos.ne'
  dsimp only [affineMap]
  have hid :
      (e.s11 * m21 ^ 2 + 2 * e.s12 * m21 * m22 + e.s22 * m22 ^ 2) / (D ^ 2 * e.det) *
          (m11 * p.1 + m12 * p.2 + tx - (m11 * e.cx + m12 * e.cy + tx)) ^ 2 +
        2 * (-(e.s11 * m11 * m21 + e.s12 * (m11 * m22 + m12 * m21) + e.s22 * m12 * m22) /
          (D ^ 2 * e.det)) *
          (m11 * p.1 + m12 * p.2 + tx - (m11 * e.cx + m12 * e.cy + tx)) *
          (m21 * p.1 + m22 * p.2 + ty - (m21 * e.cx + m22 * e.cy + ty)) +
        (e.s11 * m11 ^ 2 + 2 * e.s12 * m11 * m12 + e.s22 * m12 ^ 2) / (D ^ 2 * e.det) *
          (m21 * p.1 + m22 * p.2 + ty - (m21 * e.cx + m22 * e.cy + ty)) ^ 2 =
      e.s22 / e.det * (p.1 - e.cx) ^ 2 +
        2 * (-e.s12 / e.det) * (p.1 - e.cx) * (p.2 - e.cy) +
        e.s11 / e.det * (p.2 - e.cy) ^ 2 := by
    field_simp [hD, he]; dsimp only [D]; ring
  rw [hid]

/-! ### Part 2: Homothetic Control Under Area Pinching & Near-Disk `northNorm` Perturbation -/

/-- Exact affine inverse of `e₂.northNorm`. -/
lemma northNorm_inv_eq {T : UltraTree} (e₂ e : ShapeEllipseU T)
    (hdetN : (1 / sqrtU T (e₂.s22 / e₂.det)) * (1 / (1 / sqrtU T e₂.s22)) -
      (-(-e₂.s12 / sqrtU T (e₂.s22 * e₂.det)) / (sqrtU T (e₂.s22 / e₂.det) * (1 / sqrtU T e₂.s22))) * 0 ≠ 0) :
    (e₂.northNorm e).affineMap
      (1 / sqrtU T (e₂.s22 / e₂.det))
      (-(-e₂.s12 / sqrtU T (e₂.s22 * e₂.det)) / (sqrtU T (e₂.s22 / e₂.det) * (1 / sqrtU T e₂.s22)))
      0 (1 / (1 / sqrtU T e₂.s22)) e₂.cx e₂.cy hdetN = e := by
  have hp1 : sqrtU T (e₂.s22 / e₂.det) ≠ 0 := (sqrtU_pos T (div_pos e₂.s22_pos e₂.det_pos)).ne'
  have hp2 : sqrtU T (e₂.s22 * e₂.det) ≠ 0 := (sqrtU_pos T (mul_pos e₂.s22_pos e₂.det_pos)).ne'
  have hp3 : sqrtU T e₂.s22 ≠ 0 := (sqrtU_pos T e₂.s22_pos).ne'
  apply ShapeEllipseU.ext <;> (dsimp only [northNorm, affineMap]; field_simp [hp1, hp2, hp3]; ring)

/-- Area-pinched inclusion `e₁ ⊆ e₂` with `IsInfinitesimal (e₂.area / e₁.area - 1)` implies:
1. `(1 - η) * e₂.halfWidth u ≤ e₁.halfWidth u ≤ e₂.halfWidth u` for ALL `u`;
2. `(1 - η) * e₂.aMax ≤ e₁.aMax ≤ e₂.aMax` and `(1 - η) * e₂.aMin ≤ e₁.aMin ≤ e₂.aMin`;
3. `|e₂.cx - e₁.cx| ≤ η * e₂.aMax` and `|e₂.cy - e₁.cy| ≤ η * e₂.aMax`;
4. `e₂ ⊆ c₁ + (1 + 4 η)(e₁ - c₁)`. -/
lemma homothetic_of_area_pinch {T : UltraTree} {e₁ e₂ : ShapeEllipseU T}
    (hsub : e₁.toSet ⊆ e₂.toSet) (hpinch : IsInfinitesimal (e₂.area / e₁.area - 1)) :
    ∃ η : T.carrier, 0 ≤ η ∧ IsInfinitesimal η ∧
      (∀ u : T.carrier × T.carrier, (1 - η) * e₂.halfWidth u ≤ e₁.halfWidth u ∧ e₁.halfWidth u ≤ e₂.halfWidth u) ∧
      ((1 - η) * e₂.aMax ≤ e₁.aMax ∧ e₁.aMax ≤ e₂.aMax) ∧
      ((1 - η) * e₂.aMin ≤ e₁.aMin ∧ e₁.aMin ≤ e₂.aMin) ∧
      (|e₂.cx - e₁.cx| ≤ η * e₂.aMax ∧ |e₂.cy - e₁.cy| ≤ η * e₂.aMax) ∧
      (∀ p : T.carrier × T.carrier, p ∈ e₂.toSet →
        ∃ q : T.carrier × T.carrier, q ∈ e₁.toSet ∧
          p = (e₁.cx + (1 + 4 * η) * (q.1 - e₁.cx), e₁.cy + (1 + 4 * η) * (q.2 - e₁.cy))) := by
  set H := e₂.northNorm e₁
  have he2u : e₂.northNorm e₂ = unitDisk T := northNorm_self_eq_unitDisk e₂
  have hHB : H.toSet ⊆ unitDisk2DU T := by
    rw [← unitDisk_toSet, ← he2u]; dsimp only [H, northNorm]; rw [affineMap_subset_iff]; exact hsub
  have hH_pinch : IsInfinitesimal ((unitDisk T).area / H.area - 1) := by
    have h1 : (unitDisk T).area / H.area = e₂.area / e₁.area := by
      rw [← he2u]; dsimp only [H, northNorm]; rw [affineMap_area, affineMap_area]
      have hd : |sqrtU T (e₂.s22 / e₂.det) * (1 / sqrtU T e₂.s22) - -e₂.s12 / sqrtU T (e₂.s22 * e₂.det) * 0| ≠ 0 := by
        simp only [mul_zero, sub_zero]
        exact (abs_pos.mpr (mul_ne_zero (sqrtU_pos T (div_pos e₂.s22_pos e₂.det_pos)).ne' (one_div_ne_zero (sqrtU_pos T e₂.s22_pos).ne'))).ne'
      exact mul_div_mul_left _ _ hd
    rwa [h1]
  obtain ⟨hη0, hη_inf, hH_nd⟩ := nearDisk_of_area_pinch (e := H) hHB hH_pinch
  set η : T.carrier := 2 * (1 - sqrtU T H.det)
  have hη_sm : η ≤ (1 / 10 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hη_inf) (1 / 10) (by norm_num)
    rw [abs_of_nonneg hη0, map_div₀, map_one, map_ofNat] at h; exact h.le
  set m11 := sqrtU T (e₂.s22 / e₂.det); set m12 := -e₂.s12 / sqrtU T (e₂.s22 * e₂.det); set m22 := 1 / sqrtU T e₂.s22
  have hm11_pos : 0 < m11 := sqrtU_pos T (div_pos e₂.s22_pos e₂.det_pos)
  have hm22_pos : 0 < m22 := one_div_pos.mpr (sqrtU_pos T e₂.s22_pos)
  set n11 := 1 / m11; set n12 := -m12 / (m11 * m22); set n22 := 1 / m22
  have hdetN : n11 * n22 - n12 * 0 ≠ 0 := by
    simp only [mul_zero, sub_zero]; exact mul_ne_zero (one_div_pos.mpr hm11_pos).ne' (one_div_pos.mpr hm22_pos).ne'
  have hinv : ∀ e : ShapeEllipseU T, (e₂.northNorm e).affineMap n11 n12 0 n22 e₂.cx e₂.cy hdetN = e :=
    fun e => northNorm_inv_eq e₂ e hdetN
  -- `B(0, 1 - η) ⊆ H`!
  have h1mη_pos : (0 : T.carrier) < 1 - η := by linarith
  have hdet_r : (1 - η) * (1 - η) - 0 * 0 ≠ 0 := by
    have : (1 - η) * (1 - η) - 0 * 0 = (1 - η) ^ 2 := by ring
    rw [this]; exact pow_ne_zero 2 h1mη_pos.ne'
  set B_in := (unitDisk T).affineMap (1 - η) 0 0 (1 - η) 0 0 hdet_r
  have hBin_sub : B_in.toSet ⊆ H.toSet := by
    rw [subset_iff_supportTheta_le]; intro θ
    have h1 : B_in.supportTheta θ = 1 - η := by
      dsimp only [B_in, supportTheta, supportFn, halfWidth, quadForm, affineMap, unitDisk]
      simp only [zero_mul, mul_zero, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0)]
      have : 1 * (1 - η) ^ 2 * cosU T θ ^ 2 + 1 * (1 - η) ^ 2 * sinU T θ ^ 2 = (1 - η) ^ 2 := by
        linear_combination (1 - η) ^ 2 * cosU_sq_add_sinU_sq T θ
      rw [this, sqrtU_sq_eq_abs, abs_of_pos h1mη_pos]
    rw [h1]; linarith [(abs_le.mp (hH_nd θ)).1]
  have hhw_all : ∀ u : T.carrier × T.carrier, (1 - η) * e₂.halfWidth u ≤ e₁.halfWidth u ∧ e₁.halfWidth u ≤ e₂.halfWidth u := fun u => by
    constructor
    · set e₂_in := B_in.affineMap n11 n12 0 n22 e₂.cx e₂.cy hdetN
      have hsub_in : e₂_in.toSet ⊆ e₁.toSet := by
        rw [← hinv e₁]; exact (affineMap_subset_iff _ _ _ _ _ _ _ _ _).mpr hBin_sub
      have hhw_in : e₂_in.halfWidth u = (1 - η) * e₂.halfWidth u := by
        have h1 := congrArg (fun e => e.quadForm u) (hinv e₂)
        rw [he2u] at h1
        have hq : e₂_in.quadForm u = (1 - η) ^ 2 * e₂.quadForm u := by
          rw [← h1]; dsimp only [e₂_in, B_in, unitDisk, affineMap, quadForm]; ring
        dsimp only [halfWidth]; rw [hq, sqrtU_mul T (sq_nonneg _), sqrtU_sq_eq_abs, abs_of_pos h1mη_pos]
      have h1 := (subset_iff_supportFn_le T e₂_in e₁).mp hsub_in u
      have h2 := (subset_iff_supportFn_le T e₂_in e₁).mp hsub_in (-u.1, -u.2)
      have hn1 : e₁.halfWidth (-u.1, -u.2) = e₁.halfWidth u := by dsimp only [halfWidth, quadForm]; congr 1; ring
      have hn2 : e₂_in.halfWidth (-u.1, -u.2) = e₂_in.halfWidth u := by dsimp only [halfWidth, quadForm]; congr 1; ring
      dsimp only [supportFn] at h1 h2; rw [hn1, hn2] at h2; rw [← hhw_in]; linarith
    · have h1 := (subset_iff_supportFn_le T e₁ e₂).mp hsub u
      have h2 := (subset_iff_supportFn_le T e₁ e₂).mp hsub (-u.1, -u.2)
      have hn1 : e₁.halfWidth (-u.1, -u.2) = e₁.halfWidth u := by dsimp only [halfWidth, quadForm]; congr 1; ring
      have hn2 : e₂.halfWidth (-u.1, -u.2) = e₂.halfWidth u := by dsimp only [halfWidth, quadForm]; congr 1; ring
      dsimp only [supportFn] at h1 h2; rw [hn1, hn2] at h2; linarith
  have haMax_bd : (1 - η) * e₂.aMax ≤ e₁.aMax ∧ e₁.aMax ≤ e₂.aMax := by
    have hhw_le_aMax : ∀ (e : ShapeEllipseU T) (θ : T.carrier), e.halfWidth (cosU T θ, sinU T θ) ≤ e.aMax := fun e θ => by
      obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp e
      have hq : e.quadForm (cosU T θ, sinU T θ) ≤ e.aMax ^ 2 := by
        rw [hdec θ]; have : e.aMin ^ 2 ≤ e.aMax ^ 2 := by nlinarith only [aMin_le_aMax T e, aMin_pos T e]
        nlinarith only [cosU_sq_add_sinU_sq T (θ - ψ), this, sq_nonneg (sinU T (θ - ψ))]
      have hsr := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos (aMax_pos T e)] at hsr
    constructor
    · obtain ⟨ψ, hmax, _⟩ := exists_principal_angle e₂
      have h1 := (hhw_all (cosU T ψ, sinU T ψ)).1
      rw [hmax] at h1; exact le_trans h1 (hhw_le_aMax e₁ ψ)
    · obtain ⟨ψ, hmax, _⟩ := exists_principal_angle e₁
      have h1 := (hhw_all (cosU T ψ, sinU T ψ)).2
      rw [hmax] at h1; exact le_trans h1 (hhw_le_aMax e₂ ψ)
  have haMin_bd : (1 - η) * e₂.aMin ≤ e₁.aMin ∧ e₁.aMin ≤ e₂.aMin := by
    have haMin_le_hw : ∀ (e : ShapeEllipseU T) (θ : T.carrier), e.aMin ≤ e.halfWidth (cosU T θ, sinU T θ) := fun e θ => by
      obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp e
      have hq : e.aMin ^ 2 ≤ e.quadForm (cosU T θ, sinU T θ) := by
        rw [hdec θ]; have : e.aMin ^ 2 ≤ e.aMax ^ 2 := by nlinarith only [aMin_le_aMax T e, aMin_pos T e]
        nlinarith only [cosU_sq_add_sinU_sq T (θ - ψ), this, sq_nonneg (cosU T (θ - ψ))]
      have hsr := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos (aMin_pos T e)] at hsr
    constructor
    · obtain ⟨ψ, _, hmin⟩ := exists_principal_angle e₁
      have h1 := (hhw_all (-sinU T ψ, cosU T ψ)).1
      rw [hmin] at h1
      have h2 : e₂.aMin ≤ e₂.halfWidth (-sinU T ψ, cosU T ψ) := by
        obtain ⟨α, hc, hs⟩ := exists_cosU_sinU T (-sinU T ψ, cosU T ψ) (by rw [neg_sq, add_comm]; exact cosU_sq_add_sinU_sq T ψ)
        dsimp only at hc hs; rw [← hc, ← hs]; exact haMin_le_hw e₂ α
      nlinarith only [h1, h2, h1mη_pos]
    · obtain ⟨ψ, _, hmin⟩ := exists_principal_angle e₂
      have h1 := (hhw_all (-sinU T ψ, cosU T ψ)).2
      rw [hmin] at h1
      have h2 : e₁.aMin ≤ e₁.halfWidth (-sinU T ψ, cosU T ψ) := by
        obtain ⟨α, hc, hs⟩ := exists_cosU_sinU T (-sinU T ψ, cosU T ψ) (by rw [neg_sq, add_comm]; exact cosU_sq_add_sinU_sq T ψ)
        dsimp only at hc hs; rw [← hc, ← hs]; exact haMin_le_hw e₁ α
      linarith
  have hc_bd : |e₂.cx - e₁.cx| ≤ η * e₂.aMax ∧ |e₂.cy - e₁.cy| ≤ η * e₂.aMax := by
    have hhw_le_aMax : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 → e₂.halfWidth u ≤ e₂.aMax := fun u hu => by
      obtain ⟨α, hc, hs⟩ := exists_cosU_sinU T u hu
      obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp e₂
      have hq : e₂.quadForm u ≤ e₂.aMax ^ 2 := by
        have h1 := hdec α; rw [hc, hs] at h1; rw [h1]
        have : e₂.aMin ^ 2 ≤ e₂.aMax ^ 2 := by nlinarith only [aMin_le_aMax T e₂, aMin_pos T e₂]
        nlinarith only [cosU_sq_add_sinU_sq T (α - ψ), this, sq_nonneg (sinU T (α - ψ))]
      have hsr := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos (aMax_pos T e₂)] at hsr
    constructor
    · have hp := (subset_iff_supportFn_le T e₁ e₂).mp hsub (1, 0)
      have hm := (subset_iff_supportFn_le T e₁ e₂).mp hsub (-1, 0)
      have hnp : e₁.halfWidth (-1, 0) = e₁.halfWidth (1, 0) := by dsimp only [halfWidth, quadForm]; congr 1; ring
      have hnp2 : e₂.halfWidth (-1, 0) = e₂.halfWidth (1, 0) := by dsimp only [halfWidth, quadForm]; congr 1; ring
      dsimp only [supportFn] at hp hm; rw [hnp, hnp2] at hm
      have hlb := (hhw_all (1, 0)).1
      have hub := hhw_le_aMax (1, 0) (by norm_num)
      rw [abs_le]; constructor <;> nlinarith only [hp, hm, hlb, hub, hη0]
    · have hp := (subset_iff_supportFn_le T e₁ e₂).mp hsub (0, 1)
      have hm := (subset_iff_supportFn_le T e₁ e₂).mp hsub (0, -1)
      have hnp : e₁.halfWidth (0, -1) = e₁.halfWidth (0, 1) := by dsimp only [halfWidth, quadForm]; congr 1; ring
      have hnp2 : e₂.halfWidth (0, -1) = e₂.halfWidth (0, 1) := by dsimp only [halfWidth, quadForm]; congr 1; ring
      dsimp only [supportFn] at hp hm; rw [hnp, hnp2] at hm
      have hlb := (hhw_all (0, 1)).1
      have hub := hhw_le_aMax (0, 1) (by norm_num)
      rw [abs_le]; constructor <;> nlinarith only [hp, hm, hlb, hub, hη0]
  -- Dilate `e₁` around `e₁.c` by `(1 + 4 * η)` covers `e₂`:
  -- In `e₂.northNorm` frame, `|H.cx|, |H.cy| ≤ η` and `B(0, 1 - η) ⊆ H`, so for any `p' ∈ B²`,
  -- `q' := H.c + (p' - H.c) / (1 + 4 η)` satisfies `‖q'‖ ≤ ‖H.c‖ + (‖p'‖ + ‖H.c‖)/(1 + 4 η)`?
  -- Wait: `q' = (4 η / (1 + 4 η)) H.c + (1 / (1 + 4 η)) p'`, so `‖q'‖ ≤ (4 η * η + 1) / (1 + 4 η) ≤ 1 - η` (since `4 η² + 1 ≤ (1 - η)(1 + 4 η) = 1 + 3 η - 4 η²` holds for `8 η² ≤ 3 η`, i.e., `η ≤ 3/8`!!)!
  have hcover : ∀ p : T.carrier × T.carrier, p ∈ e₂.toSet →
      ∃ q : T.carrier × T.carrier, q ∈ e₁.toSet ∧
        p = (e₁.cx + (1 + 4 * η) * (q.1 - e₁.cx), e₁.cy + (1 + 4 * η) * (q.2 - e₁.cy)) := by
    have hHc_sq : H.cx ^ 2 + H.cy ^ 2 ≤ η ^ 2 := by
      -- For any unit `u`, `u.1 H.cx + u.2 H.cy ≤ 1 - H.halfWidth u ≤ η` (since `B(0, 1-η) ⊆ H ⊆ B²`)!
      have hdot_le : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 → H.cx * u.1 + H.cy * u.2 ≤ η := fun u hu => by
        obtain ⟨α, hc, hs⟩ := exists_cosU_sinU T u hu
        have hp := (abs_le.mp (hH_nd α)).2
        have hm := (abs_le.mp (hH_nd (α + piU T))).1
        have hcos_pi : cosU T (piU T) = -1 := by simpa [cosU, piU, Real.cos_pi, map_neg, map_one] using lift1_ofReal Real.cos T Real.pi
        have hsin_pi : sinU T (piU T) = 0 := by simpa [sinU, piU, Real.sin_pi, map_zero] using lift1_ofReal Real.sin T Real.pi
        have hcp : cosU T (α + piU T) = -u.1 := by rw [cosU_add, hcos_pi, hsin_pi, hc]; ring
        have hsp : sinU T (α + piU T) = -u.2 := by rw [sinU_add, hcos_pi, hsin_pi, hs]; ring
        have hsup1 : H.supportTheta α = H.cx * u.1 + H.cy * u.2 + H.halfWidth u := by dsimp only [supportTheta, supportFn]; rw [hc, hs]
        have hsup2 : H.supportTheta (α + piU T) = -(H.cx * u.1 + H.cy * u.2) + H.halfWidth u := by
          dsimp only [supportTheta, supportFn]; rw [hcp, hsp]
          have : H.halfWidth (-u.1, -u.2) = H.halfWidth u := by dsimp only [halfWidth, quadForm]; congr 1; ring
          rw [this]; ring
        linarith
      by_cases hc0 : H.cx ^ 2 + H.cy ^ 2 = 0
      · rw [hc0]; exact sq_nonneg η
      · set rc := sqrtU T (H.cx ^ 2 + H.cy ^ 2)
        have hrc_pos : 0 < rc := sqrtU_pos T (lt_of_le_of_ne (by positivity) (Ne.symm hc0))
        have hrc_sq : rc ^ 2 = H.cx ^ 2 + H.cy ^ 2 := sqrtU_sq T (by positivity)
        have hu1 : (H.cx / rc) ^ 2 + (H.cy / rc) ^ 2 = 1 := by
          have hxy : H.cx ^ 2 + H.cy ^ 2 = rc ^ 2 := hrc_sq.symm
          field_simp [hrc_pos.ne']; exact hxy
        have hd := hdot_le (H.cx / rc, H.cy / rc) hu1
        have hdot_eq : H.cx * (H.cx / rc) + H.cy * (H.cy / rc) = rc := by
          have hxy : H.cx ^ 2 + H.cy ^ 2 = rc ^ 2 := hrc_sq.symm
          field_simp [hrc_pos.ne']; linarith
        rw [hdot_eq] at hd; rw [← hrc_sq]; exact pow_le_pow_left₀ hrc_pos.le hd 2
    intro p hp
    -- Map `p` to `p' := M (p - e₂.c) ∈ B²`!
    set p' : T.carrier × T.carrier := (m11 * (p.1 - e₂.cx) + m12 * (p.2 - e₂.cy), m22 * (p.2 - e₂.cy))
    have hp'_B : p'.1 ^ 2 + p'.2 ^ 2 ≤ 1 := by
      have hm_mem : p' ∈ (e₂.northNorm e₂).toSet := by
        dsimp only [northNorm]
        have hiff := mem_affineMap_toSet_iff e₂ m11 m12 0 m22 (-(m11 * e₂.cx + m12 * e₂.cy)) (-(m22 * e₂.cy))
          (by simp only [mul_zero, sub_zero]; exact mul_ne_zero hm11_pos.ne' hm22_pos.ne') p
        have hpeq : (m11 * p.1 + m12 * p.2 + -(m11 * e₂.cx + m12 * e₂.cy), 0 * p.1 + m22 * p.2 + -(m22 * e₂.cy)) = p' := by
          dsimp only [p']; ext <;> ring
        rw [← hpeq]; exact hiff.mpr hp
      rw [he2u, unitDisk_toSet] at hm_mem; exact hm_mem
    have h1p4_pos : (0 : T.carrier) < 1 + 4 * η := by linarith
    set q' : T.carrier × T.carrier := (H.cx + (p'.1 - H.cx) / (1 + 4 * η), H.cy + (p'.2 - H.cy) / (1 + 4 * η))
    have hq'_in : q' ∈ B_in.toSet := by
      have hnorm : q'.1 ^ 2 + q'.2 ^ 2 ≤ (1 - η) ^ 2 := by
        -- `q' = (1/(1+4η)) p' + (4η/(1+4η)) H.c`, by convexity of `‖·‖²` (or direct CS):
        -- `(1+4η)² ‖q'‖² = ‖p' + 4η H.c‖² ≤ (‖p'‖ + 4η ‖H.c‖)² ≤ (1 + 4η²)²` — even simpler, `(a+b)² ≤ (1 + 4η) a² + (1 + 1/(4η)) b²`?
        -- Direct Cauchy-Schwarz: `2 * (4 η) * (p'.1 H.cx + p'.2 H.cy) ≤ 4 η * (p'² + 4 η * H.c²)`? No: `2 (p' · (4η c)) ≤ (4η) (p'² + c²)`?
        -- `2 (p' · (4 η c)) ≤ 4 η * (η * p'² + c² / η)` = `4 η² p'² + 4 c²`! Wait: `‖p' + 4 η c‖² = ‖p'‖² + 8 η (p' · c) + 16 η² ‖c‖²`!
        -- And `8 η (p' · c) ≤ 4 η (η ‖p'‖² + ‖c‖² / η)`? Wait `η` might be `0`!
        -- Avoid dividing by `η`! `2 (p' · c) ≤ ‖p'‖² * η + ...`? No, just `8 η (p' · c) ≤ 4 η (‖p'‖² + ‖c‖²) = 4 η (1 + η²)`!!
        -- CHECK THAT!! `1 + 4 η (1 + η²) + 16 η² * η² = 1 + 4 η + 4 η³ + 16 η⁴` vs `(1 + 4 η)² (1 - η)² = (1 + 3 η - 4 η²)² = 1 + 6 η + η² - 24 η³ + 16 η⁴`!
        -- Difference: `2 η + η² - 28 η³ ≥ 0` for `η ≤ 1/10`!! **ZERO DIVISION BY `η`, PURE POLYNOMIAL!!**
        have hq_exp : (1 + 4 * η) ^ 2 * (q'.1 ^ 2 + q'.2 ^ 2) =
            (p'.1 ^ 2 + p'.2 ^ 2) + 8 * η * (p'.1 * H.cx + p'.2 * H.cy) + 16 * η ^ 2 * (H.cx ^ 2 + H.cy ^ 2) := by
          dsimp only [q']; field_simp [h1p4_pos.ne']; ring
        have hcs : 2 * (p'.1 * H.cx + p'.2 * H.cy) ≤ (p'.1 ^ 2 + p'.2 ^ 2) + (H.cx ^ 2 + H.cy ^ 2) := by
          nlinarith [sq_nonneg (p'.1 - H.cx), sq_nonneg (p'.2 - H.cy)]
        have h1 : (1 + 4 * η) ^ 2 * (q'.1 ^ 2 + q'.2 ^ 2) ≤ 1 + 4 * η * (1 + η ^ 2) + 16 * η ^ 2 * η ^ 2 := by
          nlinarith only [hq_exp, hcs, hp'_B, hHc_sq, hη0, sq_nonneg η]
        have h2 : 1 + 4 * η * (1 + η ^ 2) + 16 * η ^ 2 * η ^ 2 ≤ (1 + 4 * η) ^ 2 * (1 - η) ^ 2 := by
          have hdiff : (1 + 4 * η) ^ 2 * (1 - η) ^ 2 - (1 + 4 * η * (1 + η ^ 2) + 16 * η ^ 2 * η ^ 2) =
              η * (2 + η - 28 * η ^ 2) := by ring
          have hpos : 0 ≤ 2 + η - 28 * η ^ 2 := by nlinarith only [hη0, hη_sm]
          nlinarith only [hdiff, hpos, hη0]
        nlinarith only [h1, h2, pow_pos h1p4_pos 2]
      simp only [B_in, toSet, ellipseSetU, affineMap, unitDisk, ShapeEllipseU.det, Set.mem_ofPred_eq]
      simp only [zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_pow (by norm_num : 2 ≠ 0), one_mul, sub_self, neg_zero, zero_div]
      have hdiv_eq : (1 - η) ^ 2 / ((1 - η) ^ 2 * (1 - η) ^ 2) * q'.1 ^ 2 +
          (1 - η) ^ 2 / ((1 - η) ^ 2 * (1 - η) ^ 2) * q'.2 ^ 2 = (q'.1 ^ 2 + q'.2 ^ 2) / (1 - η) ^ 2 := by
        field_simp [h1mη_pos.ne']
      rw [hdiv_eq, div_le_one (pow_pos h1mη_pos 2)]; exact hnorm
    have hq'_H : q' ∈ H.toSet := hBin_sub hq'_in
    -- Pull `q'` back through `N` to `q ∈ e₁.toSet`!
    set q : T.carrier × T.carrier := (n11 * q'.1 + n12 * q'.2 + e₂.cx, n22 * q'.2 + e₂.cy)
    have hq_e1 : q ∈ e₁.toSet := by
      rw [← hinv e₁]
      have hiff := mem_affineMap_toSet_iff H n11 n12 0 n22 e₂.cx e₂.cy hdetN q'
      have hqeq : (n11 * q'.1 + n12 * q'.2 + e₂.cx, 0 * q'.1 + n22 * q'.2 + e₂.cy) = q := by
        dsimp only [q]; ext <;> ring
      rw [← hqeq]; exact hiff.mpr hq'_H
    refine ⟨q, hq_e1, ?_⟩
    have hc1 : H.cx = m11 * (e₁.cx - e₂.cx) + m12 * (e₁.cy - e₂.cy) ∧ H.cy = m22 * (e₁.cy - e₂.cy) := by
      constructor <;> (dsimp only [H, northNorm, affineMap, m11, m12, m22]; ring)
    dsimp only [q, q', p', n11, n12, n22]; rw [hc1.1, hc1.2]
    ext <;> (field_simp [hm11_pos.ne', hm22_pos.ne', h1p4_pos.ne']; ring)
  exact ⟨η, hη0, hη_inf, hhw_all, haMax_bd, haMin_bd, hc_bd, hcover⟩

/-- Directional support-gap bound under area pinching: if `e₁ ⊆ e₂` and `e₂.area / e₁.area = 1 + o(1)`,
then `∃ η ≥ 0, IsInfinitesimal η ∧ ∀ u, e₂.supportFn u - e₁.supportFn u ≤ η * e₂.halfWidth u`! -/
lemma supportFn_gap_of_area_pinch {T : UltraTree} {e₁ e₂ : ShapeEllipseU T}
    (hsub : e₁.toSet ⊆ e₂.toSet) (hpinch : IsInfinitesimal (e₂.area / e₁.area - 1)) :
    ∃ η : T.carrier, 0 ≤ η ∧ IsInfinitesimal η ∧
      ∀ u : T.carrier × T.carrier, e₂.supportFn u - e₁.supportFn u ≤ η * e₂.halfWidth u := by
  set H := e₂.northNorm e₁
  have he2u : e₂.northNorm e₂ = unitDisk T := northNorm_self_eq_unitDisk e₂
  have hHB : H.toSet ⊆ unitDisk2DU T := by
    rw [← unitDisk_toSet, ← he2u]; dsimp only [H, northNorm]; rw [affineMap_subset_iff]; exact hsub
  have hH_pinch : IsInfinitesimal ((unitDisk T).area / H.area - 1) := by
    have h1 : (unitDisk T).area / H.area = e₂.area / e₁.area := by
      rw [← he2u]; dsimp only [H, northNorm]; rw [affineMap_area, affineMap_area]
      have hd : |sqrtU T (e₂.s22 / e₂.det) * (1 / sqrtU T e₂.s22) - -e₂.s12 / sqrtU T (e₂.s22 * e₂.det) * 0| ≠ 0 := by
        simp only [mul_zero, sub_zero]
        exact (abs_pos.mpr (mul_ne_zero (sqrtU_pos T (div_pos e₂.s22_pos e₂.det_pos)).ne' (one_div_ne_zero (sqrtU_pos T e₂.s22_pos).ne'))).ne'
      exact mul_div_mul_left _ _ hd
    rwa [h1]
  obtain ⟨hη0, hη_inf, hH_nd⟩ := nearDisk_of_area_pinch (e := H) hHB hH_pinch
  set η : T.carrier := 2 * (1 - sqrtU T H.det)
  have hη_sm : η ≤ (1 / 2 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hη_inf) (1 / 2) (by norm_num)
    rw [abs_of_nonneg hη0, map_div₀, map_one, map_ofNat] at h; exact h.le
  have h1mη_pos : (0 : T.carrier) < 1 - η := by linarith
  have hdet_r : (1 - η) * (1 - η) - 0 * 0 ≠ 0 := by
    have : (1 - η) * (1 - η) - 0 * 0 = (1 - η) ^ 2 := by ring
    rw [this]; exact pow_ne_zero 2 h1mη_pos.ne'
  set B_in := (unitDisk T).affineMap (1 - η) 0 0 (1 - η) 0 0 hdet_r
  have hBin_sub : B_in.toSet ⊆ H.toSet := by
    rw [subset_iff_supportTheta_le]; intro θ
    have h1 : B_in.supportTheta θ = 1 - η := by
      dsimp only [B_in, supportTheta, supportFn, halfWidth, quadForm, affineMap, unitDisk]
      simp only [zero_mul, mul_zero, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0)]
      have : 1 * (1 - η) ^ 2 * cosU T θ ^ 2 + 1 * (1 - η) ^ 2 * sinU T θ ^ 2 = (1 - η) ^ 2 := by
        linear_combination (1 - η) ^ 2 * cosU_sq_add_sinU_sq T θ
      rw [this, sqrtU_sq_eq_abs, abs_of_pos h1mη_pos]
    rw [h1]; linarith [(abs_le.mp (hH_nd θ)).1]
  set m11 := sqrtU T (e₂.s22 / e₂.det); set m12 := -e₂.s12 / sqrtU T (e₂.s22 * e₂.det); set m22 := 1 / sqrtU T e₂.s22
  have hm11_pos : 0 < m11 := sqrtU_pos T (div_pos e₂.s22_pos e₂.det_pos)
  have hm22_pos : 0 < m22 := one_div_pos.mpr (sqrtU_pos T e₂.s22_pos)
  set n11 := 1 / m11; set n12 := -m12 / (m11 * m22); set n22 := 1 / m22
  have hdetN : n11 * n22 - n12 * 0 ≠ 0 := by
    simp only [mul_zero, sub_zero]; exact mul_ne_zero (one_div_pos.mpr hm11_pos).ne' (one_div_pos.mpr hm22_pos).ne'
  have hinv : ∀ e : ShapeEllipseU T, (e₂.northNorm e).affineMap n11 n12 0 n22 e₂.cx e₂.cy hdetN = e :=
    fun e => northNorm_inv_eq e₂ e hdetN
  set e₂_in := B_in.affineMap n11 n12 0 n22 e₂.cx e₂.cy hdetN
  have hsub_in : e₂_in.toSet ⊆ e₁.toSet := by
    rw [← hinv e₁]; exact (affineMap_subset_iff _ _ _ _ _ _ _ _ _).mpr hBin_sub
  refine ⟨η, hη0, hη_inf, fun u => ?_⟩
  have h1 := (subset_iff_supportFn_le T e₂_in e₁).mp hsub_in u
  have hc_in : e₂_in.cx = e₂.cx ∧ e₂_in.cy = e₂.cy := by
    constructor <;> (dsimp only [e₂_in, B_in, unitDisk, affineMap]; ring)
  have hhw_in : e₂_in.halfWidth u = (1 - η) * e₂.halfWidth u := by
    have hq0 := congrArg (fun e => e.quadForm u) (hinv e₂)
    rw [he2u] at hq0
    have hq : e₂_in.quadForm u = (1 - η) ^ 2 * e₂.quadForm u := by
      rw [← hq0]; dsimp only [e₂_in, B_in, unitDisk, affineMap, quadForm]; ring
    dsimp only [halfWidth]; rw [hq, sqrtU_mul T (sq_nonneg _), sqrtU_sq_eq_abs, abs_of_pos h1mη_pos]
  have hsf_in : e₂_in.supportFn u = e₂.supportFn u - η * e₂.halfWidth u := by
    dsimp only [supportFn]; rw [hc_in.1, hc_in.2, hhw_in]; ring
  linarith only [h1, hsf_in]

/-! ### Part 3: Horocycle Geometry from `IsInnerCurvOsc` -/

/-- From `IsInnerCurvOsc e (unitDisk T)` (with `e ⊆ unitDisk2DU T`, `IsInfinitesimal e.area`):
rules out chord shadows (`IsInfinitesimal e.aMax`), and extracts `a²/b = 1 + o(1)`,
`w(θ_p)/b = 1 + o(1)`, and `‖c - u(θ_p)‖ ∈ m_K`. -/
lemma horocycle_of_innerCurvOsc {T : UltraTree} {e : ShapeEllipseU T}
    (heB : e.toSet ⊆ unitDisk2DU T) (harea_inf : IsInfinitesimal e.area)
    (hosc : IsInnerCurvOsc e (unitDisk T)) :
    ∃ θ_p : T.carrier, (∀ θ : T.carrier, e.supportTheta θ ≤ e.supportTheta θ_p) ∧
      IsInfinitesimal (1 - e.supportTheta θ_p) ∧
      IsInfinitesimal (e.curvRadius θ_p - 1) ∧
      IsInfinitesimal e.aMax ∧
      IsInfinitesimal (e.aMax ^ 2 / e.aMin - 1) ∧
      IsInfinitesimal (e.halfWidth (cosU T θ_p, sinU T θ_p) / e.aMin - 1) ∧
      IsInfinitesimal ((e.cx - cosU T θ_p) ^ 2 + (e.cy - sinU T θ_p) ^ 2) := by
  have hu_norm : (unitDisk T).northNorm e = e := by
    apply ShapeEllipseU.ext <;> simp [northNorm, unitDisk, affineMap, ShapeEllipseU.det, sqrtU_one]
  dsimp only [IsInnerCurvOsc] at hosc; rw [hu_norm] at hosc
  obtain ⟨θ_p, hmax_p, hgap_p, hR_p⟩ := hosc
  -- Step 1: Rule out non-infinitesimal `e.aMax` (chord has `curvRadius θ_p ∈ m_K`, contradicting `R(θ_p) = 1 + o(1)`)!
  have haMax_inf : IsInfinitesimal e.aMax := by
    by_contra hnot
    rw [isInfinitesimal_iff_lt] at hnot; push Not at hnot
    obtain ⟨L₀, hL₀, hge_a⟩ := hnot
    rw [abs_of_pos (aMax_pos T e)] at hge_a
    have hL₀_le1 : L₀ ≤ 1 := by
      have ha1 : e.aMax ≤ 1 := (aMax_le_one_of_subset_unitDisk heB).1
      exact (ofReal_le_iff T).mp (by rw [map_one]; exact le_trans hge_a ha1)
    have hL₀T_pos : (0 : T.carrier) < ofReal T L₀ := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hL₀
    have haMin_inf : IsInfinitesimal e.aMin := by
      have hpi3 : (3 : T.carrier) < piU T := by
        have : ofReal T 3 < ofReal T Real.pi := ofReal_strictMono T Real.pi_gt_three; simpa [piU, map_ofNat] using this
      have hprod := aMin_mul_aMax T e
      rw [isInfinitesimal_iff_lt]; intro ε hε
      have h1 := (isInfinitesimal_iff_lt.mp harea_inf) (3 * L₀ * ε) (by positivity)
      rw [abs_of_pos e.area_pos, map_mul, map_mul, map_ofNat] at h1
      have hAe : e.area = piU T * (e.aMin * e.aMax) := by dsimp only [ShapeEllipseU.area]; rw [hprod]
      rw [abs_of_pos (aMin_pos T e)]
      have h3 : 3 * ofReal T L₀ * e.aMin < piU T * (e.aMin * e.aMax) := by
        have h1' : ofReal T L₀ * e.aMin ≤ e.aMin * e.aMax := by nlinarith only [hge_a, aMin_pos T e]
        have hpos' : 0 < ofReal T L₀ * e.aMin := mul_pos hL₀T_pos (aMin_pos T e)
        nlinarith only [h1', hpi3, hpos']
      nlinarith only [h1, hAe, h3, hL₀T_pos]
    -- Show `e.halfWidth (cos θ_p, sin θ_p) ≥ L₀² / 4`!
    obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp e
    have hc_le : e.cx ^ 2 + e.cy ^ 2 ≤ 1 - e.aMax ^ 2 := by
      -- Since `e.c ± e.aMax u(ψ) ∈ e ⊆ B²`:
      have hs11 : e.s11 = e.aMax ^ 2 * cosU T ψ ^ 2 + e.aMin ^ 2 * sinU T ψ ^ 2 := by
        have h := hdec 0; simp [quadForm, cosU_zero, sinU_zero, cosU_neg, sinU_neg] at h; exact h
      have hs22 : e.s22 = e.aMax ^ 2 * sinU T ψ ^ 2 + e.aMin ^ 2 * cosU T ψ ^ 2 := by
        have h := hdec (piU T / 2)
        have h1 : cosU T (piU T / 2 - ψ) = sinU T ψ := by rw [cosU_sub, cosU_pi_div_two, sinU_pi_div_two]; ring
        have h2 : sinU T (piU T / 2 - ψ) = cosU T ψ := by rw [sinU_sub, cosU_pi_div_two, sinU_pi_div_two]; ring
        simp only [quadForm, cosU_pi_div_two, sinU_pi_div_two, zero_pow (by norm_num : 2 ≠ 0), one_pow, mul_zero, mul_one, zero_add, add_zero] at h
        rw [h1, h2] at h; exact h
      have hs12 : e.s12 = (e.aMax ^ 2 - e.aMin ^ 2) * cosU T ψ * sinU T ψ := by
        have h := hdec (piU T / 4)
        have hc4 : cosU T (piU T / 4) = ofReal T (Real.sqrt 2 / 2) := by
          have : piU T / 4 = ofReal T (Real.pi / 4) := by dsimp only [piU]; rw [map_div₀, map_ofNat]
          rw [this]; simpa [cosU, Real.cos_pi_div_four] using lift1_ofReal Real.cos T (Real.pi / 4)
        have hs4 : sinU T (piU T / 4) = ofReal T (Real.sqrt 2 / 2) := by
          have : piU T / 4 = ofReal T (Real.pi / 4) := by dsimp only [piU]; rw [map_div₀, map_ofNat]
          rw [this]; simpa [sinU, Real.sin_pi_div_four] using lift1_ofReal Real.sin T (Real.pi / 4)
        have hsq2 : (ofReal T (Real.sqrt 2 / 2)) ^ 2 = (1 / 2 : T.carrier) := by
          rw [← map_pow, show (Real.sqrt 2 / 2) ^ 2 = 1 / 2 by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num, map_div₀, map_one, map_ofNat]
        dsimp only [quadForm] at h; rw [cosU_sub, sinU_sub, hc4, hs4] at h
        have h1 : e.s11 * (ofReal T (Real.sqrt 2 / 2)) ^ 2 + 2 * e.s12 * ofReal T (Real.sqrt 2 / 2) * ofReal T (Real.sqrt 2 / 2) +
            e.s22 * (ofReal T (Real.sqrt 2 / 2)) ^ 2 = (e.s11 + e.s22) / 2 + e.s12 := by
          linear_combination (e.s11 + 2 * e.s12 + e.s22) * hsq2
        have h2 : e.aMax ^ 2 * (ofReal T (Real.sqrt 2 / 2) * cosU T ψ + ofReal T (Real.sqrt 2 / 2) * sinU T ψ) ^ 2 +
            e.aMin ^ 2 * (ofReal T (Real.sqrt 2 / 2) * cosU T ψ - ofReal T (Real.sqrt 2 / 2) * sinU T ψ) ^ 2 =
            (e.aMax ^ 2 + e.aMin ^ 2) / 2 * (cosU T ψ ^ 2 + sinU T ψ ^ 2) +
            (e.aMax ^ 2 - e.aMin ^ 2) * cosU T ψ * sinU T ψ := by
          linear_combination (e.aMax ^ 2 * (cosU T ψ + sinU T ψ) ^ 2 + e.aMin ^ 2 * (cosU T ψ - sinU T ψ) ^ 2) * hsq2
        have htr : e.s11 + e.s22 = (e.aMax ^ 2 + e.aMin ^ 2) * (cosU T ψ ^ 2 + sinU T ψ ^ 2) := by rw [hs11, hs22]; ring
        linarith
      have hdet_eq : e.det = e.aMax ^ 2 * e.aMin ^ 2 := by
        have hprod := aMin_mul_aMax T e
        have hsq := sqrtU_sq T e.det_pos.le; rw [← hprod] at hsq; linarith [show (e.aMin * e.aMax) ^ 2 = e.aMax ^ 2 * e.aMin ^ 2 by ring]
      have hmem : ∀ s : T.carrier, s ^ 2 = 1 → (e.cx + s * e.aMax * cosU T ψ, e.cy + s * e.aMax * sinU T ψ) ∈ e.toSet := fun s hs => by
        simp only [toSet, ellipseSetU, Set.mem_ofPred_eq]
        have hq_id : e.s22 / e.det * (e.cx + s * e.aMax * cosU T ψ - e.cx) ^ 2 +
            2 * (-e.s12 / e.det) * (e.cx + s * e.aMax * cosU T ψ - e.cx) * (e.cy + s * e.aMax * sinU T ψ - e.cy) +
            e.s11 / e.det * (e.cy + s * e.aMax * sinU T ψ - e.cy) ^ 2 = 1 := by
          rw [hs11, hs12, hs22, hdet_eq]
          field_simp [(aMax_pos T e).ne', (aMin_pos T e).ne']
          have hcs := cosU_sq_add_sinU_sq T ψ
          have hcs2 : (cosU T ψ ^ 2 + sinU T ψ ^ 2) ^ 2 = 1 := by rw [hcs, one_pow]
          linear_combination e.aMax ^ 2 * e.aMin ^ 2 * (cosU T ψ ^ 2 + sinU T ψ ^ 2) ^ 2 * hs + e.aMax ^ 2 * e.aMin ^ 2 * hcs2
        linarith
      have hp1 : (e.cx + e.aMax * cosU T ψ) ^ 2 + (e.cy + e.aMax * sinU T ψ) ^ 2 ≤ 1 := by
        have := heB (hmem 1 (by norm_num)); simpa [unitDisk2DU] using this
      have hm1 : (e.cx - e.aMax * cosU T ψ) ^ 2 + (e.cy - e.aMax * sinU T ψ) ^ 2 ≤ 1 := by
        have := heB (hmem (-1) (by norm_num)); simpa [unitDisk2DU, sub_eq_add_neg] using this
      have hpar : (e.cx + e.aMax * cosU T ψ) ^ 2 + (e.cy + e.aMax * sinU T ψ) ^ 2 +
          ((e.cx - e.aMax * cosU T ψ) ^ 2 + (e.cy - e.aMax * sinU T ψ) ^ 2) =
          2 * (e.cx ^ 2 + e.cy ^ 2) + 2 * e.aMax ^ 2 * (cosU T ψ ^ 2 + sinU T ψ ^ 2) := by ring
      rw [cosU_sq_add_sinU_sq, mul_one] at hpar; linarith
    have hc_dot : e.cx * cosU T θ_p + e.cy * sinU T θ_p ≤ 1 - e.aMax ^ 2 / 2 := by
      have hCS : (e.cx * cosU T θ_p + e.cy * sinU T θ_p) ^ 2 ≤ (e.cx ^ 2 + e.cy ^ 2) * (cosU T θ_p ^ 2 + sinU T θ_p ^ 2) := by
        nlinarith [sq_nonneg (e.cx * sinU T θ_p - e.cy * cosU T θ_p)]
      rw [cosU_sq_add_sinU_sq, mul_one] at hCS
      have ha1 : e.aMax ≤ 1 := (aMax_le_one_of_subset_unitDisk heB).1
      have hsq : (e.cx * cosU T θ_p + e.cy * sinU T θ_p) ^ 2 ≤ (1 - e.aMax ^ 2 / 2) ^ 2 := by
        nlinarith only [hCS, hc_le, sq_nonneg (e.aMax ^ 2)]
      have hpos : 0 ≤ 1 - e.aMax ^ 2 / 2 := by nlinarith only [ha1, aMax_pos T e]
      nlinarith only [hsq, hpos]
    have hw_ge : ofReal T (L₀ ^ 2 / 4) ≤ e.halfWidth (cosU T θ_p, sinU T θ_p) := by
      have hgap_sm : 1 - e.supportTheta θ_p < ofReal T (L₀ ^ 2 / 4) := by
        have h := (isInfinitesimal_iff_lt.mp hgap_p) (L₀ ^ 2 / 4) (by positivity)
        have hnn : 0 ≤ 1 - e.supportTheta θ_p := by
          have hle1 : e.supportTheta θ_p ≤ 1 := (aMax_le_one_of_subset_unitDisk heB).2 (cosU T θ_p, sinU T θ_p) (cosU_sq_add_sinU_sq T θ_p)
          linarith
        rwa [abs_of_nonneg hnn] at h
      have hsq_L : ofReal T L₀ ^ 2 ≤ e.aMax ^ 2 := pow_le_pow_left₀ hL₀T_pos.le hge_a 2
      rw [map_div₀, map_pow, map_ofNat] at hgap_sm ⊢
      dsimp only [supportTheta, supportFn] at hgap_sm; linarith
    have hR_sm : e.curvRadius θ_p < 1 / 2 := by
      have hw_pos : (0 : T.carrier) < ofReal T (L₀ ^ 2 / 4) := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
      have hdet_eq : e.det = e.aMax ^ 2 * e.aMin ^ 2 := by
        have hprod := aMin_mul_aMax T e; have hsq := sqrtU_sq T e.det_pos.le; rw [← hprod] at hsq
        linarith [show (e.aMin * e.aMax) ^ 2 = e.aMax ^ 2 * e.aMin ^ 2 by ring]
      have h1 : e.curvRadius θ_p ≤ e.det / (ofReal T (L₀ ^ 2 / 4)) ^ 3 :=
        div_le_div_of_nonneg_left e.det_pos.le (pow_pos hw_pos 3) (pow_le_pow_left₀ hw_pos.le hw_ge 3)
      have hmin_lt := (isInfinitesimal_iff_lt.mp haMin_inf) (min 1 ((L₀ ^ 2 / 4) ^ 3 / 4)) (lt_min one_pos (by positivity))
      rw [abs_of_pos (aMin_pos T e)] at hmin_lt
      have ha1 : e.aMax ≤ 1 := (aMax_le_one_of_subset_unitDisk heB).1
      have hdet_lt : e.det < (1 / 2 : T.carrier) * (ofReal T (L₀ ^ 2 / 4)) ^ 3 := by
        have hle1 : e.aMin < ofReal T ((L₀ ^ 2 / 4) ^ 3 / 4) := lt_of_lt_of_le hmin_lt ((ofReal_le_iff T).mpr (min_le_right _ _))
        have hle2 : e.aMin < 1 := lt_of_lt_of_le hmin_lt (by have := (ofReal_le_iff T).mpr (min_le_left (1 : ℝ) ((L₀ ^ 2 / 4) ^ 3 / 4)); rwa [map_one] at this)
        rw [map_div₀, map_pow, map_ofNat] at hle1
        have hdet_le : e.det ≤ e.aMin := by
          rw [hdet_eq]; have ha2 : e.aMax ^ 2 ≤ 1 := by nlinarith only [ha1, aMax_pos T e]
          have hb2 : e.aMin ^ 2 ≤ e.aMin := by nlinarith only [hle2, aMin_pos T e]
          nlinarith only [ha2, hb2, aMin_pos T e]
        linarith only [hdet_le, hle1, pow_pos hw_pos 3]
      have hdiv_lt : e.det / (ofReal T (L₀ ^ 2 / 4)) ^ 3 < 1 / 2 := by
        rw [div_lt_iff₀ (pow_pos hw_pos 3)]; exact hdet_lt
      linarith only [h1, hdiv_lt]
    have hR_ge : (1 / 2 : T.carrier) ≤ e.curvRadius θ_p := by
      have h := (isInfinitesimal_iff_lt.mp hR_p) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
    linarith
  -- Step 2: Apply `lem_3_2_curv_pinch` at `θ_p` (using `exists_global_max_supportTheta` / stationarity at `θ_p`)!
  -- Wait: `θ_p` is ALREADY a global maximizer, so `e.supportDeriv1 θ_p = 0` and `e.curvRadius θ_p ≤ 1`!
  -- Even simpler: pick `θ_q` from `exists_global_max_supportTheta e heB`? Wait `θ_p` might not equal `θ_q`,
  -- prove `e.supportDeriv1 θ_p = 0` and `e.curvRadius θ_p ≤ 1` directly (same 10 lines as `exists_global_max_supportTheta`)!
  have hpi : 0 < piU T := by have : ofReal T 0 < ofReal T Real.pi := (ofReal_lt_iff T).2 Real.pi_pos; simpa [piU, map_zero] using this
  have hR_le1 : e.curvRadius θ_p ≤ 1 := by
    have hmin_p : ∀ θ : T.carrier, θ_p - 1 ≤ θ → θ ≤ θ_p + 1 →
        (unitDisk T).supportTheta θ_p - e.supportTheta θ_p ≤ (unitDisk T).supportTheta θ - e.supportTheta θ := fun θ _ _ => by
      rw [unitDisk_supportTheta, unitDisk_supportTheta]; linarith [hmax_p θ]
    have hd2 := supportDeriv2_le_of_isMinOn T e (unitDisk T) (by linarith : θ_p - 1 < θ_p) (by linarith : θ_p < θ_p + 1) hmin_p
    rw [unitDisk_supportDeriv2] at hd2; unfold supportDeriv2 at hd2
    have hsup1 : e.supportTheta θ_p ≤ 1 := (aMax_le_one_of_subset_unitDisk heB).2 (cosU T θ_p, sinU T θ_p) (cosU_sq_add_sinU_sq T θ_p)
    linarith
  have hstat_p : e.supportDeriv1 θ_p = 0 := by
    have hM : ∀ φ : T.carrier, θ_p - 1 ≤ φ → φ ≤ θ_p + 1 →
        -(e.det / e.aMin ^ 3 + 2) ≤ (unitDisk T).supportDeriv2 φ - e.supportDeriv2 φ ∧
        (unitDisk T).supportDeriv2 φ - e.supportDeriv2 φ ≤ e.det / e.aMin ^ 3 + 2 := fun φ _ _ => by
      rw [unitDisk_supportDeriv2, zero_sub]; unfold supportDeriv2
      have hsup_le : e.supportTheta φ ≤ 1 := (aMax_le_one_of_subset_unitDisk heB).2 (cosU T φ, sinU T φ) (cosU_sq_add_sinU_sq T φ)
      have hsup_ge : -1 ≤ e.supportTheta φ := by
        have hneg := (aMax_le_one_of_subset_unitDisk heB).2 (-cosU T φ, -sinU T φ) (by linarith [cosU_sq_add_sinU_sq T φ, neg_sq (cosU T φ), neg_sq (sinU T φ)])
        have hw_eq : e.halfWidth (-cosU T φ, -sinU T φ) = e.halfWidth (cosU T φ, sinU T φ) := by dsimp only [halfWidth, quadForm]; congr 1; ring
        dsimp only [supportTheta, supportFn] at hneg ⊢; rw [hw_eq] at hneg
        have hlin : e.cx * -cosU T φ + e.cy * -sinU T φ = -(e.cx * cosU T φ + e.cy * sinU T φ) := by ring
        have hw_nn : 0 ≤ e.halfWidth (cosU T φ, sinU T φ) := sqrtU_nonneg T _
        linarith
      have hR_le : e.curvRadius φ ≤ e.det / e.aMin ^ 3 := by
        dsimp only [curvRadius]
        have hw_ge : e.aMin ≤ e.halfWidth (cosU T φ, sinU T φ) := by
          obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp e
          have hq : e.aMin ^ 2 ≤ e.quadForm (cosU T φ, sinU T φ) := by
            rw [hdec φ]; have : e.aMin ^ 2 ≤ e.aMax ^ 2 := by nlinarith only [aMin_le_aMax T e, aMin_pos T e]
            nlinarith only [cosU_sq_add_sinU_sq T (φ - ψ), this, sq_nonneg (cosU T (φ - ψ))]
          have := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos (aMin_pos T e)] at this
        exact div_le_div_of_nonneg_left e.det_pos.le (pow_pos (aMin_pos T e) 3) (pow_le_pow_left₀ (aMin_pos T e).le hw_ge 3)
      have hR_nn : 0 ≤ e.curvRadius φ := div_nonneg e.det_pos.le (pow_nonneg (sqrtU_nonneg T _) 3)
      exact ⟨by linarith, by linarith⟩
    set M := e.det / e.aMin ^ 3 + 2
    have hM_pos : 0 < M := by have := div_pos e.det_pos (pow_pos (aMin_pos T e) 3); dsimp only [M]; linarith
    have hud1 : (unitDisk T).supportDeriv1 θ_p = 0 := by dsimp only [unitDisk, supportDeriv1, quadThetaDeriv1]; ring
    by_contra hne
    set d := -e.supportDeriv1 θ_p; have hd_ne : d ≠ 0 := neg_ne_zero.mpr hne
    set s : T.carrier := if 0 < d then -1 else 1
    set δ : T.carrier := min 1 (|d| / (2 * M))
    have hδ_pos : 0 < δ := lt_min one_pos (div_pos (abs_pos.mpr hd_ne) (by linarith))
    have hδ_le1 : δ ≤ 1 := min_le_left _ _; have hδ_leM : δ ≤ |d| / (2 * M) := min_le_right _ _
    have hs_abs : |s * δ| ≤ 1 := by dsimp only [s]; split_ifs <;> rw [abs_mul, abs_of_pos hδ_pos] <;> simp [hδ_le1]
    have ht := (taylor2_boundsU T e (unitDisk T) hM (θ₁ := θ_p) (θ₂ := θ_p + s * δ)
      (by linarith) (by linarith) (by linarith [(abs_le.mp hs_abs).1]) (by linarith [(abs_le.mp hs_abs).2])).2
    dsimp only at ht; rw [unitDisk_supportTheta, unitDisk_supportTheta, hud1, zero_sub, show θ_p + s * δ - θ_p = s * δ by ring] at ht
    have hds : d * (s * δ) = -(|d| * δ) := by
      dsimp only [s]; split_ifs with h0
      · rw [abs_of_pos h0]; ring
      · rw [abs_of_neg (lt_of_le_of_ne (le_of_not_gt h0) hd_ne)]; ring
    have hs2 : (s * δ) ^ 2 = δ ^ 2 := by dsimp only [s]; split_ifs <;> ring
    have hMδ : M * δ ≤ |d| / 2 := by have := (le_div_iff₀ (by linarith : (0 : T.carrier) < 2 * M)).mp hδ_leM; linarith
    have hneg : d * (s * δ) + M / 2 * (s * δ) ^ 2 < 0 := by
      rw [hds, hs2]; have h1 : M / 2 * δ ^ 2 ≤ (|d| / 4) * δ := by have := mul_le_mul_of_nonneg_right hMδ hδ_pos.le; linarith
      have h2 : 0 < |d| * δ := mul_pos (abs_pos.mpr hd_ne) hδ_pos; linarith
    have hge := hmax_p (θ_p + s * δ); dsimp only [d] at hneg; linarith
  obtain ⟨ha2b, hwb⟩ := (lem_3_2_curv_pinch e heB haMax_inf θ_p hmax_p hgap_p hstat_p hR_le1).mp hR_p
  -- Step 3: `‖c - u(θ_p)‖² ∈ m_K`!
  have hc_near : IsInfinitesimal ((e.cx - cosU T θ_p) ^ 2 + (e.cy - sinU T θ_p) ^ 2) := by
    have hc_le1 : e.cx ^ 2 + e.cy ^ 2 ≤ 1 := by
      have hc_mem : (e.cx, e.cy) ∈ e.toSet := by
        simp only [toSet, ellipseSetU, Set.mem_ofPred_eq, sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]; norm_num
      exact heB hc_mem
    have hw_le_a : e.halfWidth (cosU T θ_p, sinU T θ_p) ≤ e.aMax := by
      obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp e
      have hq : e.quadForm (cosU T θ_p, sinU T θ_p) ≤ e.aMax ^ 2 := by
        rw [hdec θ_p]; have : e.aMin ^ 2 ≤ e.aMax ^ 2 := by nlinarith only [aMin_le_aMax T e, aMin_pos T e]
        nlinarith only [cosU_sq_add_sinU_sq T (θ_p - ψ), this, sq_nonneg (sinU T (θ_p - ψ))]
      have hsr := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos (aMax_pos T e)] at hsr
    have hdist_le : (e.cx - cosU T θ_p) ^ 2 + (e.cy - sinU T θ_p) ^ 2 ≤ 2 * ((1 - e.supportTheta θ_p) + e.aMax) := by
      have hid : (e.cx - cosU T θ_p) ^ 2 + (e.cy - sinU T θ_p) ^ 2 =
          (e.cx ^ 2 + e.cy ^ 2) + (cosU T θ_p ^ 2 + sinU T θ_p ^ 2) - 2 * (e.cx * cosU T θ_p + e.cy * sinU T θ_p) := by ring
      rw [hid, cosU_sq_add_sinU_sq]
      have hsup : e.supportTheta θ_p = e.cx * cosU T θ_p + e.cy * sinU T θ_p + e.halfWidth (cosU T θ_p, sinU T θ_p) := rfl
      linarith
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have h1 := (isInfinitesimal_iff_lt.mp (hgap_p.add haMax_inf)) (ε / 2) (by positivity)
    have hgap_nn : 0 ≤ 1 - e.supportTheta θ_p := by
      have hle1 : e.supportTheta θ_p ≤ 1 := (aMax_le_one_of_subset_unitDisk heB).2 (cosU T θ_p, sinU T θ_p) (cosU_sq_add_sinU_sq T θ_p)
      linarith
    rw [abs_of_nonneg (by linarith [aMax_pos T e]), map_div₀, map_ofNat] at h1
    rw [abs_of_nonneg (by positivity)]; linarith
  exact ⟨θ_p, hmax_p, hgap_p, hR_p, haMax_inf, ha2b, hwb, hc_near⟩

set_option maxHeartbeats 800000 in
/-- If a horocycle `e ⊆ unitDisk2DU T` (`a ∈ m_K`, `a²/b = 1 + o(1)`, `w(θ_p)/b = 1 + o(1)` at a
global maximizer `θ_p`) has north-pole gap `1 - e.supportFn (0, 1) = o(b)`, then automatically
`e.halfWidth (0, 1) / e.aMin = 1 + o(1)` and `e.curvRadius (piU T / 2) = 1 + o(1)`! -/
lemma horocycle_width_at_north {T : UltraTree} {e : ShapeEllipseU T}
    (heB : e.toSet ⊆ unitDisk2DU T)
    (ha_inf : IsInfinitesimal e.aMax)
    (ha2b : IsInfinitesimal (e.aMax ^ 2 / e.aMin - 1))
    (θ_p : T.carrier) (hmax_p : ∀ θ : T.carrier, e.supportTheta θ ≤ e.supportTheta θ_p)
    (hw_p : IsInfinitesimal (e.halfWidth (cosU T θ_p, sinU T θ_p) / e.aMin - 1))
    (hgapN : IsLittleO (1 - e.supportFn (0, 1)) e.aMin) :
    IsInfinitesimal (e.halfWidth (0, 1) / e.aMin - 1) ∧
    IsInfinitesimal (e.curvRadius (piU T / 2) - 1) := by
  -- Rotate by `-θ_p` so `θ_p` becomes `0` and `(0, 1)` becomes `α := piU T / 2 - θ_p`!
  set E₁ := e.rotate (-θ_p)
  set α := piU T / 2 - θ_p
  have hE1_sub : E₁.toSet ⊆ unitDisk2DU T := by
    have hru : ((unitDisk T).rotate (-θ_p)).toSet = unitDisk2DU T := by
      simpa [rotNP, neg_neg] using rotNP_unitDisk (T := T) θ_p
    rw [← hru]; exact (rotate_subset_iff _ _ _).mpr (by rwa [unitDisk_toSet])
  have hE1_sup : ∀ θ : T.carrier, E₁.supportTheta θ = e.supportTheta (θ + θ_p) := fun θ => by
    dsimp only [E₁]; rw [rotate_supportTheta]; congr 1; ring
  have hE1_q : ∀ θ : T.carrier, E₁.quadForm (cosU T θ, sinU T θ) = e.quadForm (cosU T (θ + θ_p), sinU T (θ + θ_p)) := fun θ => by
    dsimp only [E₁, rotate, affineMap, quadForm]
    rw [cosU_add, sinU_add, cosU_neg, sinU_neg]; ring
  have hE1_w : ∀ θ : T.carrier, E₁.halfWidth (cosU T θ, sinU T θ) = e.halfWidth (cosU T (θ + θ_p), sinU T (θ + θ_p)) := fun θ => by
    dsimp only [halfWidth]; rw [hE1_q θ]
  have hE1_a : E₁.aMax = e.aMax ∧ E₁.aMin = e.aMin := by
    have hru : (unitDisk T).rotate (-θ_p) = unitDisk T := by
      apply ShapeEllipseU.ext <;> simp [rotate, affineMap, unitDisk]
      · exact cosU_sq_add_sinU_sq T (-θ_p)
      · ring
      · linarith [cosU_sq_add_sinU_sq T (-θ_p)]
    have h1 := aMax_aMin_eq_of_affineMap_unitDisk e (unitDisk T) _ _ _ _ _ _ _ hru
    have hu : (unitDisk T).northNorm e = e := by
      apply ShapeEllipseU.ext <;> simp [northNorm, unitDisk, affineMap, ShapeEllipseU.det, sqrtU_one]
    rw [hu] at h1; exact ⟨h1.2.2.1, h1.2.2.2⟩
  set a := E₁.aMax; set b := E₁.aMin
  have ha_pos : 0 < a := aMax_pos T E₁; have hb_pos : 0 < b := aMin_pos T E₁
  have hba : b ≤ a := aMin_le_aMax T E₁
  have ha1_inf : IsInfinitesimal a := by rw [hE1_a.1]; exact ha_inf
  have ha2b_1 : IsInfinitesimal (a ^ 2 / b - 1) := by rw [hE1_a.1, hE1_a.2]; exact ha2b
  have hb_inf : IsInfinitesimal b := by
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have h := (isInfinitesimal_iff_lt.mp ha1_inf) ε hε
    rw [abs_of_pos ha_pos] at h; rw [abs_of_pos hb_pos]; linarith
  have hsupα_eq : E₁.supportTheta α = e.supportFn (0, 1) := by
    rw [hE1_sup]; dsimp only [α]; rw [sub_add_cancel]; dsimp only [supportTheta]; rw [cosU_pi_div_two, sinU_pi_div_two]
  have hgapα_o_b : IsLittleO (1 - E₁.supportTheta α) b := by
    rw [hsupα_eq, hE1_a.2]; exact hgapN
  have hsup0_le1 : E₁.supportTheta 0 ≤ 1 := (aMax_le_one_of_subset_unitDisk hE1_sub).2 (cosU T 0, sinU T 0) (cosU_sq_add_sinU_sq T 0)
  have hsupα_le1 : E₁.supportTheta α ≤ 1 := (aMax_le_one_of_subset_unitDisk hE1_sub).2 (cosU T α, sinU T α) (cosU_sq_add_sinU_sq T α)
  have hgap0_le_α : 1 - E₁.supportTheta 0 ≤ 1 - E₁.supportTheta α := by
    have h1 := hmax_p (α + θ_p); rw [hE1_sup, hE1_sup, zero_add]; linarith
  have hgap0_nn : 0 ≤ 1 - E₁.supportTheta 0 := by linarith
  have hgapα_nn : 0 ≤ 1 - E₁.supportTheta α := by linarith
  have hgap0_o_b : IsLittleO (1 - E₁.supportTheta 0) b := by
    refine ⟨hb_pos.ne', ?_⟩
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have h := (isInfinitesimal_iff_lt.mp hgapα_o_b.2) ε hε
    rw [abs_div, abs_of_nonneg hgapα_nn, abs_of_pos hb_pos, div_lt_iff₀ hb_pos] at h
    rw [abs_div, abs_of_nonneg hgap0_nn, abs_of_pos hb_pos, div_lt_iff₀ hb_pos]; linarith
  set w0 := E₁.halfWidth (1, 0)
  have hw0_eq : w0 = sqrtU T E₁.s11 := by simp [w0, halfWidth, quadForm]
  have hw0_pos : 0 < w0 := by rw [hw0_eq]; exact sqrtU_pos T E₁.hs11
  have hw0_inf : IsInfinitesimal (w0 / b - 1) := by
    have h1 : w0 = e.halfWidth (cosU T θ_p, sinU T θ_p) := by
      have := hE1_w 0; rw [cosU_zero, sinU_zero, zero_add] at this; exact this
    rw [h1, hE1_a.2]; exact hw_p
  obtain ⟨ψ, hdec1⟩ := exists_principal_angle_decomp E₁
  have hw0_ge_b : b ≤ w0 := by
    have hq : b ^ 2 ≤ E₁.quadForm (1, 0) := by
      have h0 := hdec1 0; rw [cosU_zero, sinU_zero] at h0; rw [h0]
      have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith only [hb_pos, hba]
      nlinarith only [cosU_sq_add_sinU_sq T (0 - ψ), hb2, sq_nonneg (cosU T (0 - ψ))]
    have := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos hb_pos] at this
  have hw0_o_b : w0 ≤ 2 * b := by
    have h := (isInfinitesimal_iff_lt.mp hw0_inf) 1 one_pos; rw [map_one] at h
    have := (div_le_iff₀ hb_pos).mp (show w0 / b ≤ 2 by linarith [(abs_le.mp h.le).2]); linarith
  have hcy_o_a : IsLittleO E₁.cy a := by
    have hq0_mem : (E₁.cx + E₁.s11 / w0, E₁.cy + E₁.s12 / w0) ∈ E₁.toSet := by
      simp only [toSet, ellipseSetU, Set.mem_ofPred_eq]
      have hw0_sq : w0 ^ 2 = E₁.s11 := by rw [hw0_eq]; exact sqrtU_sq T E₁.hs11.le
      have hdet1 : E₁.s11 * E₁.s22 - E₁.s12 ^ 2 = E₁.det := rfl
      have hid : E₁.s22 / E₁.det * (E₁.cx + E₁.s11 / w0 - E₁.cx) ^ 2 +
          2 * (-E₁.s12 / E₁.det) * (E₁.cx + E₁.s11 / w0 - E₁.cx) * (E₁.cy + E₁.s12 / w0 - E₁.cy) +
          E₁.s11 / E₁.det * (E₁.cy + E₁.s12 / w0 - E₁.cy) ^ 2 = 1 := by
        field_simp [E₁.det_pos.ne', hw0_pos.ne']; rw [hw0_sq]; linear_combination E₁.s11 * hdet1
      linarith
    have hq0_B : (E₁.cx + E₁.s11 / w0) ^ 2 + (E₁.cy + E₁.s12 / w0) ^ 2 ≤ 1 := by
      have := hE1_sub hq0_mem; simpa [unitDisk2DU] using this
    have hq0_x : E₁.cx + E₁.s11 / w0 = E₁.supportTheta 0 := by
      have hw0_sq : w0 ^ 2 = E₁.s11 := by rw [hw0_eq]; exact sqrtU_sq T E₁.hs11.le
      have : E₁.s11 / w0 = w0 := by rw [div_eq_iff hw0_pos.ne', ← sq, hw0_sq]
      rw [this]; dsimp only [supportTheta, supportFn, w0]; rw [cosU_zero, sinU_zero]; ring
    have hs12_div : (E₁.s12 / w0) ^ 2 ≤ a ^ 2 * (1 - (b / w0) ^ 2) := by
      have hw0_sq : w0 ^ 2 = E₁.s11 := by rw [hw0_eq]; exact sqrtU_sq T E₁.hs11.le
      have hs22_le : E₁.s22 ≤ a ^ 2 := by
        have h := hdec1 (piU T / 2)
        have hq : E₁.quadForm (cosU T (piU T / 2), sinU T (piU T / 2)) = E₁.s22 := by simp [quadForm, cosU_pi_div_two, sinU_pi_div_two]
        rw [hq] at h; rw [h]; have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith only [hb_pos, hba]
        nlinarith only [cosU_sq_add_sinU_sq T (piU T / 2 - ψ), hb2, sq_nonneg (sinU T (piU T / 2 - ψ))]
      have hdet_eq : E₁.det = a ^ 2 * b ^ 2 := by
        have hprod := aMin_mul_aMax T E₁; have hsq := sqrtU_sq T E₁.det_pos.le; rw [← hprod] at hsq
        nlinarith only [hsq, show (b * a) ^ 2 = a ^ 2 * b ^ 2 by ring]
      have hdet_def : E₁.s11 * E₁.s22 - E₁.s12 ^ 2 = E₁.det := rfl
      rw [div_pow, hw0_sq, div_le_iff₀ E₁.hs11]
      have h1 : E₁.s12 ^ 2 = E₁.s11 * E₁.s22 - a ^ 2 * b ^ 2 := by linarith
      rw [h1, div_pow, hw0_sq]; field_simp [E₁.hs11.ne']; nlinarith only [hs22_le, E₁.hs11]
    refine ⟨ha_pos.ne', ?_⟩
    rw [isInfinitesimal_iff_lt]; intro ε hε
    rw [abs_div, abs_of_pos ha_pos, div_lt_iff₀ ha_pos]
    have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
    have hgap_lt := (isInfinitesimal_iff_lt.mp hgap0_o_b.2) (ε ^ 2 / 32) (by positivity)
    rw [abs_div, abs_of_nonneg hgap0_nn, abs_of_pos hb_pos, div_lt_iff₀ hb_pos, map_div₀, map_pow, map_ofNat] at hgap_lt
    have ha2b_le2 : b ≤ 2 * a ^ 2 := by
      have h := (isInfinitesimal_iff_lt.mp ha2b_1) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h
      have := (le_div_iff₀ hb_pos).mp (show 1 / 2 ≤ a ^ 2 / b by linarith [(abs_le.mp h.le).1]); linarith
    have hqy_sq : (E₁.cy + E₁.s12 / w0) ^ 2 ≤ (ofReal T ε / 2 * a) ^ 2 := by
      have h1 : (E₁.cy + E₁.s12 / w0) ^ 2 ≤ 2 * (1 - E₁.supportTheta 0) := by rw [hq0_x] at hq0_B; nlinarith only [hq0_B, hsup0_le1]
      have h2 : (ofReal T ε / 2 * a) ^ 2 = (ofReal T ε ^ 2 / 4) * a ^ 2 := by ring
      rw [h2]; nlinarith only [h1, hgap_lt, ha2b_le2, ha_pos, hεT]
    have hqy_abs : |E₁.cy + E₁.s12 / w0| ≤ ofReal T ε / 2 * a := by
      have hpos_r : 0 ≤ ofReal T ε / 2 * a := by positivity
      nlinarith only [hqy_sq, sq_abs (E₁.cy + E₁.s12 / w0), abs_nonneg (E₁.cy + E₁.s12 / w0), hpos_r]
    have hw_lt := (isInfinitesimal_iff_lt.mp hw0_inf) (ε ^ 2 / 32) (by positivity)
    rw [abs_of_nonneg (by rw [sub_nonneg, one_le_div hb_pos]; exact hw0_ge_b), map_div₀, map_pow, map_ofNat] at hw_lt
    have h1m_bw : 1 - (b / w0) ^ 2 < ofReal T ε ^ 2 / 8 := by
      have h1 : w0 - b < (ofReal T ε ^ 2 / 32) * b := by rwa [div_sub_one hb_pos.ne', div_lt_iff₀ hb_pos] at hw_lt
      have h2 : 1 - (b / w0) ^ 2 = (w0 - b) * (w0 + b) / w0 ^ 2 := by field_simp [hw0_pos.ne']; ring
      rw [h2, div_lt_iff₀ (pow_pos hw0_pos 2)]
      have hwb_sq : b ^ 2 ≤ w0 ^ 2 := by nlinarith only [hw0_ge_b, hb_pos]
      have hprod_lt : (w0 - b) * (w0 + b) < (ofReal T ε ^ 2 / 32) * b * (3 * b) := by
        have hsum_le : w0 + b ≤ 3 * b := by linarith only [hw0_o_b]
        have hpos_s : 0 < w0 + b := by linarith only [hw0_ge_b, hb_pos]
        have hm1 : (w0 - b) * (w0 + b) < ((ofReal T ε ^ 2 / 32) * b) * (w0 + b) := mul_lt_mul_of_pos_right h1 hpos_s
        have hm2 : ((ofReal T ε ^ 2 / 32) * b) * (w0 + b) ≤ ((ofReal T ε ^ 2 / 32) * b) * (3 * b) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
        linarith only [hm1, hm2]
      have hε2_pos : (0 : T.carrier) < ofReal T ε ^ 2 := pow_pos hεT 2
      nlinarith only [hprod_lt, hwb_sq, hε2_pos]
    have hs12_sq : (E₁.s12 / w0) ^ 2 < (ofReal T ε / 2 * a) ^ 2 := by
      have h1 : a ^ 2 * (1 - (b / w0) ^ 2) < a ^ 2 * (ofReal T ε ^ 2 / 8) := mul_lt_mul_of_pos_left h1m_bw (pow_pos ha_pos 2)
      have h2 : (ofReal T ε / 2 * a) ^ 2 = (ofReal T ε ^ 2 / 4) * a ^ 2 := by ring
      rw [h2]; nlinarith only [hs12_div, h1, ha_pos, hεT]
    have hs12_abs : |E₁.s12 / w0| < ofReal T ε / 2 * a := by
      have hpos_r : 0 ≤ ofReal T ε / 2 * a := by positivity
      nlinarith only [hs12_sq, sq_abs (E₁.s12 / w0), abs_nonneg (E₁.s12 / w0), hpos_r]
    have htri : |E₁.cy| ≤ |E₁.cy + E₁.s12 / w0| + |E₁.s12 / w0| := by
      simpa only [add_sub_cancel_right] using abs_sub (E₁.cy + E₁.s12 / w0) (E₁.s12 / w0)
    linarith only [htri, hqy_abs, hs12_abs]
  have hcosψ_o_a : IsLittleO (cosU T ψ) a := by
    refine ⟨ha_pos.ne', ?_⟩
    rw [isInfinitesimal_iff_lt]; intro ε hε
    rw [abs_div, abs_of_pos ha_pos, div_lt_iff₀ ha_pos]
    have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
    have h0 := hdec1 0; rw [cosU_zero, sinU_zero, zero_sub, cosU_neg, sinU_neg] at h0
    have hw0_sq : w0 ^ 2 = a ^ 2 * cosU T ψ ^ 2 + b ^ 2 * sinU T ψ ^ 2 := by
      rw [hw0_eq, sqrtU_sq T E₁.hs11.le]; simpa [quadForm] using h0
    have hdiff_sq : (a ^ 2 - b ^ 2) * cosU T ψ ^ 2 = w0 ^ 2 - b ^ 2 := by
      have hcs := cosU_sq_add_sinU_sq T ψ; linear_combination -hw0_sq - b ^ 2 * hcs
    have hb_le_ha : b ≤ (1 / 2 : T.carrier) * a := by
      have ha2b := (isInfinitesimal_iff_lt.mp ha2b_1) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at ha2b
      have ha_sm := (isInfinitesimal_iff_lt.mp ha1_inf) (1 / 4) (by norm_num); rw [abs_of_pos ha_pos, map_div₀, map_one, map_ofNat] at ha_sm
      have h1 : b ≤ 2 * a ^ 2 := by have := (le_div_iff₀ hb_pos).mp (show 1 / 2 ≤ a ^ 2 / b by linarith [(abs_le.mp ha2b.le).1]); linarith
      nlinarith only [h1, ha_sm, ha_pos]
    have ha2_sub : (1 / 2 : T.carrier) * a ^ 2 ≤ a ^ 2 - b ^ 2 := by nlinarith only [hb_le_ha, hb_pos, ha_pos]
    have hw_lt := (isInfinitesimal_iff_lt.mp hw0_inf) (min 1 (ε ^ 2 / 32)) (lt_min one_pos (by positivity))
    rw [abs_of_nonneg (by rw [sub_nonneg, one_le_div hb_pos]; exact hw0_ge_b)] at hw_lt
    have hw_le1 : w0 / b - 1 < ofReal T (ε ^ 2 / 32) := lt_of_lt_of_le hw_lt ((ofReal_le_iff T).mpr (min_le_right _ _))
    rw [map_div₀, map_pow, map_ofNat] at hw_le1
    have hw_sub : w0 - b < (ofReal T ε ^ 2 / 32) * b := by rwa [div_sub_one hb_pos.ne', div_lt_iff₀ hb_pos] at hw_le1
    have hwb2 : w0 ^ 2 - b ^ 2 < (ofReal T ε ^ 2 / 8) * b ^ 2 := by nlinarith only [hw_sub, hw0_ge_b, hw0_o_b, hb_pos, hεT]
    have ha2b_le2 : b ≤ 2 * a ^ 2 := by
      have ha2b := (isInfinitesimal_iff_lt.mp ha2b_1) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at ha2b
      have := (le_div_iff₀ hb_pos).mp (show 1 / 2 ≤ a ^ 2 / b by linarith [(abs_le.mp ha2b.le).1]); linarith
    have hsq_c : cosU T ψ ^ 2 < (ofReal T ε * a) ^ 2 := by
      have h1 : (1 / 2 : T.carrier) * a ^ 2 * cosU T ψ ^ 2 ≤ w0 ^ 2 - b ^ 2 := by
        rw [← hdiff_sq]; exact mul_le_mul_of_nonneg_right ha2_sub (sq_nonneg _)
      have h2 : b ^ 2 ≤ 4 * a ^ 4 := by nlinarith only [ha2b_le2, hb_pos]
      have h3 : (1 / 2 : T.carrier) * a ^ 2 * cosU T ψ ^ 2 < (ofReal T ε ^ 2 / 2) * a ^ 4 := by nlinarith only [h1, hwb2, h2, hεT]
      have h4 : (ofReal T ε * a) ^ 2 = ofReal T ε ^ 2 * a ^ 2 := by ring
      rw [h4]; nlinarith only [h3, ha_pos]
    have hpos_r : 0 ≤ ofReal T ε * a := by positivity
    nlinarith only [hsq_c, sq_abs (cosU T ψ), abs_nonneg (cosU T ψ), hpos_r]
  set w1 := E₁.halfWidth (cosU T α, sinU T α)
  have hw1_eq_e : w1 = e.halfWidth (0, 1) := by
    have := hE1_w α; dsimp only [α] at this; rw [sub_add_cancel, cosU_pi_div_two, sinU_pi_div_two] at this; exact this
  have hw1_ge_b : b ≤ w1 := by
    have hq : b ^ 2 ≤ E₁.quadForm (cosU T α, sinU T α) := by
      rw [hdec1 α]; have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith only [hb_pos, hba]
      nlinarith only [cosU_sq_add_sinU_sq T (α - ψ), hb2, sq_nonneg (cosU T (α - ψ))]
    have := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos hb_pos] at this
  have hw1_inf : IsInfinitesimal (w1 / b - 1) := by
    rw [isInfinitesimal_iff_lt]; intro ε₀ hε₀
    rw [abs_of_nonneg (by rw [sub_nonneg, one_le_div hb_pos]; exact hw1_ge_b)]
    by_contra hge; push Not at hge
    set ε := min ε₀ 1
    have hε : 0 < ε := lt_min hε₀ one_pos
    have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
    have hε_le1 : ofReal T ε ≤ 1 := by have := (ofReal_le_iff T).mpr (min_le_right ε₀ 1); rwa [map_one] at this
    have hw1_ge : (1 + ofReal T ε) * b ≤ w1 := by
      have h1 : ofReal T ε ≤ w1 / b - 1 := le_trans ((ofReal_le_iff T).mpr (min_le_left _ _)) hge
      have := (le_div_iff₀ hb_pos).mp (show 1 + ofReal T ε ≤ w1 / b by linarith); linarith
    set s := |sinU T α|
    have hs_nn : 0 ≤ s := abs_nonneg _
    have hlb_sq : (2 + ofReal T ε) * b * (w1 - b) ≤ w1 ^ 2 - b ^ 2 := by
      have h1 : (2 + ofReal T ε) * b ≤ w1 + b := by linarith only [hw1_ge]
      have h2 : 0 ≤ w1 - b := by linarith only [hw1_ge_b]
      nlinarith only [h1, h2]
    have hub_sq : w1 ^ 2 - b ^ 2 ≤ a ^ 2 * (s + |cosU T ψ|) ^ 2 := by
      have hq : w1 ^ 2 = a ^ 2 * cosU T (α - ψ) ^ 2 + b ^ 2 * sinU T (α - ψ) ^ 2 := by
        dsimp only [w1, halfWidth]; rw [sqrtU_sq T (quadForm_nonneg T E₁ _), hdec1 α]
      have hcs1 : cosU T (α - ψ) ^ 2 + sinU T (α - ψ) ^ 2 = 1 := cosU_sq_add_sinU_sq T (α - ψ)
      have hsub_eq : w1 ^ 2 - b ^ 2 = (a ^ 2 - b ^ 2) * cosU T (α - ψ) ^ 2 := by linear_combination hq + b ^ 2 * hcs1
      have hcos_abs : |cosU T (α - ψ)| ≤ s + |cosU T ψ| := by
        rw [cosU_sub]
        have hc1 : |cosU T α| ≤ 1 := by nlinarith [cosU_sq_add_sinU_sq T α, sq_abs (cosU T α)]
        have hs1 : |sinU T ψ| ≤ 1 := by nlinarith [cosU_sq_add_sinU_sq T ψ, sq_abs (sinU T ψ)]
        have h1 : |cosU T α * cosU T ψ| ≤ |cosU T ψ| := by rw [abs_mul]; nlinarith [abs_nonneg (cosU T ψ)]
        have h2 : |sinU T α * sinU T ψ| ≤ s := by rw [abs_mul]; nlinarith [hs_nn]
        linarith [abs_add_le (cosU T α * cosU T ψ) (sinU T α * sinU T ψ)]
      have hsq_le : cosU T (α - ψ) ^ 2 ≤ (s + |cosU T ψ|) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hcos_abs 2; rwa [sq_abs] at this
      have ha2_ge : b ^ 2 ≤ a ^ 2 := by nlinarith only [hba, hb_pos]
      nlinarith only [hsub_eq, hsq_le, ha2_ge, sq_nonneg b, sq_nonneg (cosU T (α - ψ))]
    have hcx_ge : 1 - ofReal T ε / 100 ≤ E₁.cx := by
      have hsup0 : E₁.supportTheta 0 = E₁.cx + w0 := by dsimp only [supportTheta, supportFn, w0]; rw [cosU_zero, sinU_zero]; ring
      have h1 := (isInfinitesimal_iff_lt.mp hgap0_o_b.2) 1 one_pos
      rw [abs_div, abs_of_nonneg hgap0_nn, abs_of_pos hb_pos, map_one, div_lt_one hb_pos] at h1
      have h2 := (isInfinitesimal_iff_lt.mp hb_inf) (ε / 300) (by positivity)
      rw [abs_of_pos hb_pos, map_div₀, map_ofNat] at h2
      linarith only [hsup0, h1, h2, hw0_o_b]
    have h1m_cos : (1 / 2 : T.carrier) * s ^ 2 ≤ 1 - cosU T α := by
      have hcs := cosU_sq_add_sinU_sq T α
      have hc_le : cosU T α ≤ 1 := by nlinarith [hcs, sq_nonneg (sinU T α)]
      have h1 : (1 - cosU T α) * (1 + cosU T α) = s ^ 2 := by rw [show s ^ 2 = sinU T α ^ 2 from sq_abs _]; linear_combination -hcs
      nlinarith only [h1, hc_le, sq_nonneg (cosU T α)]
    have ha2b_ub : a ^ 2 ≤ (1 + ofReal T ε / 100) * b := by
      have h := (isInfinitesimal_iff_lt.mp ha2b_1) (ε / 100) (by positivity); rw [map_div₀, map_ofNat] at h
      have := (div_le_iff₀ hb_pos).mp (show a ^ 2 / b ≤ 1 + ofReal T ε / 100 by linarith [(abs_le.mp h.le).2]); linarith
    have hgapα_sm : 1 - E₁.supportTheta α < (ofReal T ε ^ 2 / 400) * b := by
      have h := (isInfinitesimal_iff_lt.mp hgapα_o_b.2) (ε ^ 2 / 400) (by positivity)
      rwa [abs_div, abs_of_nonneg hgapα_nn, abs_of_pos hb_pos, div_lt_iff₀ hb_pos, map_div₀, map_pow, map_ofNat] at h
    have hw0_sm : w0 - b < (ofReal T ε ^ 2 / 400) * b := by
      have h := (isInfinitesimal_iff_lt.mp hw0_inf) (ε ^ 2 / 400) (by positivity)
      rw [abs_of_nonneg (by rw [sub_nonneg, one_le_div hb_pos]; exact hw0_ge_b), div_sub_one hb_pos.ne', div_lt_iff₀ hb_pos, map_div₀, map_pow, map_ofNat] at h
      exact h
    have hcy_sm : |E₁.cy| < (ofReal T ε ^ 2 / 128) * a := by
      have h := (isInfinitesimal_iff_lt.mp hcy_o_a.2) (ε ^ 2 / 128) (by positivity)
      rwa [abs_div, abs_of_pos ha_pos, div_lt_iff₀ ha_pos, map_div₀, map_pow, map_ofNat] at h
    have hcosψ_sm : |cosU T ψ| < (ofReal T ε ^ 2 / 128) * a := by
      have h := (isInfinitesimal_iff_lt.mp hcosψ_o_a.2) (ε ^ 2 / 128) (by positivity)
      rwa [abs_div, abs_of_pos ha_pos, div_lt_iff₀ ha_pos, map_div₀, map_pow, map_ofNat] at h
    have hw1_lb : (1 / 2 - ofReal T ε / 200) * s ^ 2 - |E₁.cy| * s - (ofReal T ε ^ 2 / 200) * b ≤ w1 - b := by
      have hsup0 : E₁.supportTheta 0 = E₁.cx + w0 := by dsimp only [supportTheta, supportFn, w0]; rw [cosU_zero, sinU_zero]; ring
      have hsupα : E₁.supportTheta α = E₁.cx * cosU T α + E₁.cy * sinU T α + w1 := rfl
      have hcy_s : E₁.cy * sinU T α ≤ |E₁.cy| * s := by have := le_abs_self (E₁.cy * sinU T α); rwa [abs_mul] at this
      have hcx_pos : 0 < E₁.cx := by linarith only [hcx_ge, hε_le1]
      have h1 : E₁.cx * ((1 / 2 : T.carrier) * s ^ 2) ≤ E₁.cx * (1 - cosU T α) := mul_le_mul_of_nonneg_left h1m_cos hcx_pos.le
      nlinarith only [hsup0, hsup0_le1, hsupα, hcy_s, h1, hcx_ge, hw0_ge_b, hgapα_sm, hw0_sm, sq_nonneg s, hb_pos, hεT]
    have hcomb : (2 + ofReal T ε) * b * ((1 / 2 - ofReal T ε / 200) * s ^ 2 - |E₁.cy| * s - (ofReal T ε ^ 2 / 200) * b) ≤
        a ^ 2 * (s + |cosU T ψ|) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left hw1_lb (by positivity)) (le_trans hlb_sq hub_sq)
    have hε2_le : ofReal T ε ^ 2 ≤ ofReal T ε := by nlinarith only [hεT, hε_le1]
    have ham1 : |E₁.cy| * s ≤ (ofReal T ε / 32) * s ^ 2 + (ofReal T ε ^ 2 / 128) * a ^ 2 := by
      have h1 : |E₁.cy| * s ≤ (ofReal T ε ^ 2 / 128) * a * s := mul_le_mul_of_nonneg_right hcy_sm.le hs_nn
      have hsq : 0 ≤ (ofReal T ε / 128) * (2 * s - ofReal T ε * a) ^ 2 := by positivity
      have hε3 : ofReal T ε ^ 3 ≤ ofReal T ε ^ 2 := by nlinarith only [hεT, hε_le1, sq_nonneg (ofReal T ε)]
      have has : 0 ≤ ofReal T ε ^ 2 * a * s := by positivity
      have h2 : (ofReal T ε ^ 2 / 128) * a * s ≤ (ofReal T ε / 32) * s ^ 2 + (ofReal T ε ^ 2 / 128) * a ^ 2 := by
        nlinarith only [hsq, hε3, sq_nonneg a, has]
      linarith only [h1, h2]
    have ham2 : 2 * s * |cosU T ψ| ≤ (ofReal T ε / 16) * s ^ 2 + (ofReal T ε ^ 2 / 64) * a ^ 2 := by
      have h1 : 2 * s * |cosU T ψ| ≤ (ofReal T ε ^ 2 / 64) * a * s := by
        have := mul_le_mul_of_nonneg_left hcosψ_sm.le (by positivity : (0 : T.carrier) ≤ 2 * s); linarith only [this]
      have hsq : 0 ≤ (ofReal T ε / 64) * (2 * s - ofReal T ε * a) ^ 2 := by positivity
      have hε3 : ofReal T ε ^ 3 ≤ ofReal T ε ^ 2 := by nlinarith only [hεT, hε_le1, sq_nonneg (ofReal T ε)]
      have has : 0 ≤ ofReal T ε ^ 2 * a * s := by positivity
      have h2 : (ofReal T ε ^ 2 / 64) * a * s ≤ (ofReal T ε / 16) * s ^ 2 + (ofReal T ε ^ 2 / 64) * a ^ 2 := by
        nlinarith only [hsq, hε3, sq_nonneg a, has]
      linarith only [h1, h2]
    have hcosψ_sq : |cosU T ψ| ^ 2 ≤ (ofReal T ε ^ 2 / 128) * a ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hcosψ_sm.le 2; rw [mul_pow] at h1
      have hε2_1 : ofReal T ε ^ 2 ≤ 1 := by nlinarith only [hεT, hε_le1]
      have hε4 : ofReal T ε ^ 4 ≤ ofReal T ε ^ 2 := by nlinarith only [hε2_1, sq_nonneg (ofReal T ε)]
      have h1' : (ofReal T ε ^ 2 / 128) ^ 2 * a ^ 2 ≤ (ofReal T ε ^ 2 / 128) * a ^ 2 := by
        have : (ofReal T ε ^ 2 / 128) ^ 2 = ofReal T ε ^ 4 / 16384 := by ring
        rw [this]; nlinarith only [hε4, sq_nonneg a, sq_nonneg (ofReal T ε)]
      linarith only [h1, h1']
    have hε2a_ub : ofReal T ε ^ 2 * a ^ 2 ≤ (101 / 100 : T.carrier) * ofReal T ε ^ 2 * b := by
      have h1 : a ^ 2 ≤ (101 / 100 : T.carrier) * b := by nlinarith only [ha2b_ub, hε_le1, hb_pos]
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg (ofReal T ε))
      linarith only [this, show ofReal T ε ^ 2 * ((101 / 100 : T.carrier) * b) = (101 / 100 : T.carrier) * ofReal T ε ^ 2 * b by ring]
    have hs_sq_tiny : s ^ 2 ≤ (ofReal T ε / 3) * b := by
      have hrhs : a ^ 2 * (s + |cosU T ψ|) ^ 2 ≤ (1 + ofReal T ε / 100) * b * ((1 + ofReal T ε / 16) * s ^ 2 + (ofReal T ε ^ 2 / 32) * a ^ 2) := by
        have h1 : (s + |cosU T ψ|) ^ 2 ≤ (1 + ofReal T ε / 16) * s ^ 2 + (ofReal T ε ^ 2 / 32) * a ^ 2 := by
          nlinarith only [ham2, hcosψ_sq, sq_nonneg s, sq_nonneg a, hεT]
        exact mul_le_mul ha2b_ub h1 (sq_nonneg _) (by positivity)
      have hlhs : (2 + ofReal T ε) * b * ((1 / 2 - ofReal T ε / 200 - ofReal T ε / 32) * s ^ 2 - (ofReal T ε ^ 2 / 128) * a ^ 2 - (ofReal T ε ^ 2 / 200) * b) ≤
          (2 + ofReal T ε) * b * ((1 / 2 - ofReal T ε / 200) * s ^ 2 - |E₁.cy| * s - (ofReal T ε ^ 2 / 200) * b) :=
        mul_le_mul_of_nonneg_left (by linarith only [ham1]) (by positivity)
      have h3 := le_trans hlhs (le_trans hcomb hrhs)
      have hcancel : (2 + ofReal T ε) * ((1 / 2 - ofReal T ε / 200 - ofReal T ε / 32) * s ^ 2 - (ofReal T ε ^ 2 / 128) * a ^ 2 - (ofReal T ε ^ 2 / 200) * b) ≤
          (1 + ofReal T ε / 100) * ((1 + ofReal T ε / 16) * s ^ 2 + (ofReal T ε ^ 2 / 32) * a ^ 2) := by nlinarith only [h3, hb_pos]
      have hεs2 : (1 / 4 : T.carrier) * ofReal T ε * s ^ 2 ≤
          ((2 + ofReal T ε) * (1 / 2 - ofReal T ε / 200 - ofReal T ε / 32) - (1 + ofReal T ε / 100) * (1 + ofReal T ε / 16)) * s ^ 2 := by
        have hcoef : (1 / 4 : T.carrier) * ofReal T ε ≤
            (2 + ofReal T ε) * (1 / 2 - ofReal T ε / 200 - ofReal T ε / 32) - (1 + ofReal T ε / 100) * (1 + ofReal T ε / 16) := by
          nlinarith only [hεT, hε_le1]
        exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg s)
      have h4 : (ofReal T ε / 4) * s ^ 2 ≤ (ofReal T ε ^ 2 / 12) * b := by
        have h3a : (2 + ofReal T ε) * (ofReal T ε ^ 2 / 128 * a ^ 2) ≤ (3 / 128 : T.carrier) * (ofReal T ε ^ 2 * a ^ 2) := by
          have hnn : 0 ≤ ofReal T ε ^ 2 * a ^ 2 := by positivity
          nlinarith only [hε_le1, hnn]
        have h3b : (1 + ofReal T ε / 100) * (ofReal T ε ^ 2 / 32 * a ^ 2) ≤ (101 / 3200 : T.carrier) * (ofReal T ε ^ 2 * a ^ 2) := by
          have hnn : 0 ≤ ofReal T ε ^ 2 * a ^ 2 := by positivity
          nlinarith only [hε_le1, hnn]
        have h3c : (2 + ofReal T ε) * (ofReal T ε ^ 2 / 200 * b) ≤ (3 / 200 : T.carrier) * (ofReal T ε ^ 2 * b) := by
          have hnn : 0 ≤ ofReal T ε ^ 2 * b := by positivity
          nlinarith only [hε_le1, hnn]
        nlinarith only [hcancel, hεs2, h3a, h3b, h3c, hε2a_ub, sq_nonneg (ofReal T ε), hb_pos]
      nlinarith only [h4, hεT]
    have hcontra_ub : w1 ^ 2 - b ^ 2 ≤ ofReal T ε * b ^ 2 := by
      have h1 : (s + |cosU T ψ|) ^ 2 ≤ 2 * s ^ 2 + 2 * |cosU T ψ| ^ 2 := by nlinarith [sq_nonneg (s - |cosU T ψ|)]
      have h2 : (s + |cosU T ψ|) ^ 2 ≤ (7 / 10 : T.carrier) * ofReal T ε * b := by
        have hε2b : ofReal T ε ^ 2 * b ≤ ofReal T ε * b := by nlinarith only [hε2_le, hb_pos]
        nlinarith only [h1, hs_sq_tiny, hcosψ_sq, hε2a_ub, hε2b]
      have h3 := mul_le_mul ha2b_ub h2 (sq_nonneg _) (by positivity)
      have h4 : (1 + ofReal T ε / 100) * b * ((7 / 10 : T.carrier) * ofReal T ε * b) ≤ ofReal T ε * b ^ 2 := by
        have hεb2 : 0 ≤ ofReal T ε * b ^ 2 := by positivity
        nlinarith only [hε_le1, hεb2]
      linarith only [hub_sq, h3, h4]
    have hcontra_lb : 2 * ofReal T ε * b ^ 2 ≤ w1 ^ 2 - b ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hw1_ge 2
      have hε2b2 : 0 ≤ ofReal T ε ^ 2 * b ^ 2 := by positivity
      nlinarith only [hsq, hε2b2]
    have hpos_eb2 : 0 < ofReal T ε * b ^ 2 := by positivity
    linarith only [hcontra_ub, hcontra_lb, hpos_eb2]
  have hw_e_inf : IsInfinitesimal (e.halfWidth (0, 1) / e.aMin - 1) := by
    rw [← hw1_eq_e, ← hE1_a.2]; exact hw1_inf
  refine ⟨hw_e_inf, ?_⟩
  -- Deduce `e.curvRadius (piU T / 2) = (a²/b) * (b / w(0,1))³ = 1 + o(1)`!
  have hwe_pos : 0 < e.halfWidth (0, 1) := sqrtU_pos T (quadForm_pos T e (by norm_num))
  have hbe_pos : 0 < e.aMin := aMin_pos T e
  have hR_eq : e.curvRadius (piU T / 2) = (e.aMax ^ 2 / e.aMin) * (e.aMin / e.halfWidth (0, 1)) ^ 3 := by
    rw [curvRadius_eq_principal, cosU_pi_div_two, sinU_pi_div_two]
    field_simp [hbe_pos.ne', hwe_pos.ne']
  have hbw_inf : IsInfinitesimal (e.aMin / e.halfWidth (0, 1) - 1) := by
    have hge : (1 / 2 : T.carrier) ≤ e.halfWidth (0, 1) / e.aMin := by
      have h := (isInfinitesimal_iff_lt.mp hw_e_inf) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
    have heq : e.aMin / e.halfWidth (0, 1) - 1 = -(e.halfWidth (0, 1) / e.aMin - 1) * (e.halfWidth (0, 1) / e.aMin)⁻¹ := by
      field_simp [hbe_pos.ne', hwe_pos.ne']; ring
    rw [heq]; exact hw_e_inf.neg.mul_finite ⟨2, by
      rw [abs_of_pos (inv_pos.mpr (div_pos hwe_pos hbe_pos)), map_ofNat, inv_le_comm₀ (div_pos hwe_pos hbe_pos) two_pos]
      simpa only [one_div] using hge⟩
  have hf1 : IsFinite (1 : T.carrier) := by simpa only [map_one] using isFinite_ofReal T 1
  have hbw_fin : IsFinite (e.aMin / e.halfWidth (0, 1)) := by have := hbw_inf.isFinite.add hf1; rwa [sub_add_cancel] at this
  have hbw3_inf : IsInfinitesimal ((e.aMin / e.halfWidth (0, 1)) ^ 3 - 1) := by
    set X := e.aMin / e.halfWidth (0, 1)
    have hid : X ^ 3 - 1 = (X - 1) * (X * X + X + 1) := by ring
    rw [hid]; exact hbw_inf.mul_finite (((hbw_fin.mul hbw_fin).add hbw_fin).add hf1)
  have ha2b_fin : IsFinite (e.aMax ^ 2 / e.aMin) := by have := ha2b.isFinite.add hf1; rwa [sub_add_cancel] at this
  rw [hR_eq]
  have hid : (e.aMax ^ 2 / e.aMin) * (e.aMin / e.halfWidth (0, 1)) ^ 3 - 1 =
      ((e.aMin / e.halfWidth (0, 1)) ^ 3 - 1) * (e.aMax ^ 2 / e.aMin) + (e.aMax ^ 2 / e.aMin - 1) := by ring
  rw [hid]; exact (hbw3_inf.mul_finite ha2b_fin).add ha2b

/-! ### Part 4: Step 2b — Step-Back-by-1 North-Pole Gap Control -/

/-- Exact north-pole support-gap transformation under `F.northNorm`:
`1 - (F.northNorm e).supportFn (0, 1) = (F.supportFn (0, 1) - e.supportFn (0, 1)) / √F.s22`. -/
lemma northNorm_north_gap {T : UltraTree} (F e : ShapeEllipseU T) :
    1 - (F.northNorm e).supportFn (0, 1) =
      (F.supportFn (0, 1) - e.supportFn (0, 1)) / sqrtU T F.s22 := by
  have hs : 0 < sqrtU T F.s22 := sqrtU_pos T F.s22_pos
  have h1 : (F.northNorm e).supportFn (0, 1) = (e.supportFn (0, 1) - F.cy) / sqrtU T F.s22 := by
    dsimp only [northNorm, affineMap, supportFn, halfWidth, quadForm]
    simp only [mul_zero, zero_mul, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0), one_pow, mul_one]
    have hq : e.s22 * (1 / sqrtU T F.s22) ^ 2 = (1 / sqrtU T F.s22) ^ 2 * e.s22 := by ring
    rw [hq, sqrtU_mul T (sq_nonneg _), sqrtU_sq_eq_abs, abs_of_pos (one_div_pos.mpr hs)]
    field_simp [hs.ne']; ring
  have hF : F.supportFn (0, 1) = F.cy + sqrtU T F.s22 := by
    dsimp only [supportFn, halfWidth, quadForm]
    simp only [mul_zero, zero_mul, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0), one_pow, mul_one]
  rw [h1, hF]; field_simp [hs.ne']; ring

/-- Exact north-pole curvature-radius transformation under `F.northNorm`:
`(F.northNorm e).curvRadius (piU T / 2) = e.curvRadius (piU T / 2) / F.curvRadius (piU T / 2)`. -/
lemma northNorm_north_curvRadius {T : UltraTree} (F e : ShapeEllipseU T) :
    (F.northNorm e).curvRadius (piU T / 2) = e.curvRadius (piU T / 2) / F.curvRadius (piU T / 2) := by
  have hsF : 0 < sqrtU T F.s22 := sqrtU_pos T F.s22_pos
  have hse : 0 < sqrtU T e.s22 := sqrtU_pos T e.s22_pos
  have hdet_n : (F.northNorm e).det = e.det / F.det := by
    dsimp only [northNorm]; rw [affineMap_det]
    simp only [mul_zero, sub_zero, mul_pow, div_pow, one_pow]
    rw [sqrtU_sq T (div_nonneg F.s22_pos.le F.det_pos.le), sqrtU_sq T F.s22_pos.le]
    field_simp [F.s22_pos.ne', F.det_pos.ne']
  have hs22_n : (F.northNorm e).s22 = e.s22 / F.s22 := by
    dsimp only [northNorm, affineMap]
    simp only [zero_mul, mul_zero, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0)]
    rw [div_pow, one_pow, sqrtU_sq T F.s22_pos.le]; ring
  have hw_n : (F.northNorm e).halfWidth (cosU T (piU T / 2), sinU T (piU T / 2)) = sqrtU T e.s22 / sqrtU T F.s22 := by
    rw [cosU_pi_div_two, sinU_pi_div_two]
    dsimp only [halfWidth, quadForm]
    simp only [zero_mul, mul_zero, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0), one_pow, mul_one]
    rw [hs22_n, sqrtU_div T e.s22_pos.le]
  have hw_e : e.halfWidth (cosU T (piU T / 2), sinU T (piU T / 2)) = sqrtU T e.s22 := by
    rw [cosU_pi_div_two, sinU_pi_div_two]; simp [halfWidth, quadForm]
  have hw_F : F.halfWidth (cosU T (piU T / 2), sinU T (piU T / 2)) = sqrtU T F.s22 := by
    rw [cosU_pi_div_two, sinU_pi_div_two]; simp [halfWidth, quadForm]
  dsimp only [curvRadius]; rw [hdet_n, hw_n, hw_e, hw_F]
  field_simp [F.det_pos.ne', hsF.ne', hse.ne']


end EllipseOrders
