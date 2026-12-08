module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Defs.Core
public import EllipseOrders.Defs.Projective
public import EllipseOrders.Proofs.EllipseHelpers
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic

@[expose] public section

/-!
# Proofs of Lemmas 2.1 and 2.2 (`C06`, `C07`, `C08`)

Self-contained proofs over `ℝ` (and over any field `K` of characteristic `≠ 2` for Lemma 2.2) of:
- `ShapeEllipse` support-function, inclusion, and near-disk geometric lemmas;
- `lem_2_1_dual_quartic_core_proved` (`C06`): exact nonnegative dual quartic factorization,
  Case-I multiplicative equivalence, universal quartic coefficient bounds, `SO^+(2,1)` boost and
  parabolic-shear covariance, and exact boosted ellipse construction with area formula;
- `lem_2_1_support_diff_bounds_proved` (`C07`): exact two-way projective support-difference bounds
  under `g_ρ`;
- `lem_2_2_curvature_inversion_proved` (`C08`): pole boost `M_{p_0} ∈ SO^+(2,1)` and null-basis
  `3 × 3` projective curvature-inversion matrix identities.
-/

namespace EllipseOrders

lemma exists_cos_sin_of_sq_add_sq_eq_one {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = u.1 ∧ Real.sin θ = u.2 := by
  have hu1_lo : -1 ≤ u.1 := by nlinarith [sq_nonneg u.2]
  have hu1_hi : u.1 ≤ 1 := by nlinarith [sq_nonneg u.2]
  have hsq : 1 - u.1 ^ 2 = u.2 ^ 2 := by linarith
  by_cases h2 : 0 ≤ u.2
  · refine ⟨Real.arccos u.1, Real.cos_arccos hu1_lo hu1_hi, ?_⟩
    rw [Real.sin_arccos, hsq, Real.sqrt_sq h2]
  · push Not at h2
    refine ⟨-Real.arccos u.1, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hu1_lo hu1_hi]
    · rw [Real.sin_neg, Real.sin_arccos, hsq, Real.sqrt_sq_eq_abs, abs_of_neg h2, neg_neg]

namespace ShapeEllipse

lemma quad_nonneg (e : ShapeEllipse) (u : ℝ × ℝ) :
    0 ≤ e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2 :=
  e.quadForm_nonneg u

lemma quad_pos (e : ShapeEllipse) {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 ≠ 0) :
    0 < e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2 :=
  e.quadForm_pos hu

lemma halfWidth_sq (e : ShapeEllipse) (u : ℝ × ℝ) :
    (e.halfWidth u) ^ 2 = e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2 :=
  Real.sq_sqrt (e.quad_nonneg u)

lemma supportFn_neg (e : ShapeEllipse) (u : ℝ × ℝ) :
    e.supportFn (-u.1, -u.2) = -(e.cx * u.1 + e.cy * u.2) + e.halfWidth u := by
  unfold ShapeEllipse.supportFn
  rw [e.halfWidth_neg]
  ring

lemma mem_toSet_iff (e : ShapeEllipse) (p : ℝ × ℝ) :
    p ∈ e.toSet ↔
      e.s22 * (p.1 - e.cx) ^ 2 - 2 * e.s12 * (p.1 - e.cx) * (p.2 - e.cy) +
        e.s11 * (p.2 - e.cy) ^ 2 ≤ e.det := by
  unfold ShapeEllipse.toSet ellipseSet
  simp only [Set.mem_ofPred_eq]
  have hd : 0 < e.det := e.det_pos
  have hrew :
      e.s22 / e.det * (p.1 - e.cx) ^ 2 + 2 * (-e.s12 / e.det) * (p.1 - e.cx) * (p.2 - e.cy) +
        e.s11 / e.det * (p.2 - e.cy) ^ 2 =
      (e.s22 * (p.1 - e.cx) ^ 2 - 2 * e.s12 * (p.1 - e.cx) * (p.2 - e.cy) +
        e.s11 * (p.2 - e.cy) ^ 2) / e.det := by
    ring
  rw [hrew, div_le_one hd]

lemma center_mem_toSet (e : ShapeEllipse) : (e.cx, e.cy) ∈ e.toSet := by
  rw [e.mem_toSet_iff]
  simp [le_of_lt e.det_pos]

lemma supportFn_mono {e₁ e₂ : ShapeEllipse} (h12 : e₁.toSet ⊆ e₂.toSet)
    (u : ℝ × ℝ) : e₁.supportFn u ≤ e₂.supportFn u := by
  by_cases hu : u.1 ^ 2 + u.2 ^ 2 = 0
  · have hu1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    have hu2 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    simp [ShapeEllipse.supportFn, ShapeEllipse.halfWidth, hu1, hu2]
  · obtain ⟨p, hp1, hpeq⟩ := e₁.exists_support_point hu
    rw [← hpeq]
    exact e₂.dot_le_supportFn (h12 hp1) u

lemma supportFn_le_one_of_subset_unitDisk {e : ShapeEllipse}
    (heB : e.toSet ⊆ unitDisk2D) {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    e.supportFn u ≤ 1 := by
  have hune : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := by rw [hu]; norm_num
  obtain ⟨p, hp, hpeq⟩ := e.exists_support_point hune
  have hpB : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := heB hp
  rw [← hpeq]
  nlinarith [sq_nonneg (u.1 - p.1), sq_nonneg (u.2 - p.2)]

lemma neg_one_lt_supportFn_of_subset_unitDisk {e : ShapeEllipse}
    (heB : e.toSet ⊆ unitDisk2D) {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    -1 < e.supportFn u := by
  have hneg : (-u.1, -u.2).1 ^ 2 + (-u.1, -u.2).2 ^ 2 = 1 := by simp only; linarith
  have hle : e.supportFn (-u.1, -u.2) ≤ 1 := e.supportFn_le_one_of_subset_unitDisk heB hneg
  have hune : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := by rw [hu]; norm_num
  have hw : 0 < e.halfWidth u := e.halfWidth_pos hune
  have hsum : e.supportFn u + e.supportFn (-u.1, -u.2) = 2 * e.halfWidth u := by
    rw [e.supportFn_neg]
    unfold ShapeEllipse.supportFn
    ring
  linarith

lemma supportFn_ge_one_sub_of_nearDisk {e : ShapeEllipse} {η : ℝ}
    (hnear : e.nearDisk η) {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    1 - η ≤ e.supportFn u := by
  obtain ⟨θ, hcos, hsin⟩ := exists_cos_sin_of_sq_add_sq_eq_one hu
  have h := hnear θ
  rw [hcos, hsin] at h
  have := (abs_le.mp h).1
  linarith

lemma halfWidth_bounds_of_nearDisk {e : ShapeEllipse} {η : ℝ}
    (heB : e.toSet ⊆ unitDisk2D) (hnear : e.nearDisk η)
    {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    1 - η ≤ e.halfWidth u ∧ e.halfWidth u ≤ 1 := by
  have hneg : (-u.1, -u.2).1 ^ 2 + (-u.1, -u.2).2 ^ 2 = 1 := by simp only; linarith
  have h1 := e.supportFn_le_one_of_subset_unitDisk heB hu
  have h2 := e.supportFn_le_one_of_subset_unitDisk heB hneg
  have h3 := e.supportFn_ge_one_sub_of_nearDisk hnear hu
  have h4 := e.supportFn_ge_one_sub_of_nearDisk hnear hneg
  have hsum : e.supportFn u + e.supportFn (-u.1, -u.2) = 2 * e.halfWidth u := by
    rw [e.supportFn_neg]; unfold ShapeEllipse.supportFn; ring
  constructor <;> linarith

end ShapeEllipse
end EllipseOrders

namespace EllipseOrders.Proofs.DualQuartic

open EllipseOrders Matrix

lemma uStereo_unit (w : ℝ) : (uStereo w).1 ^ 2 + (uStereo w).2 ^ 2 = 1 := by
  unfold uStereo
  have hpos : 1 + w ^ 2 ≠ 0 := by positivity
  field_simp [hpos]
  ring

/-! ### Part 3 of Lemma 2.1: Universal Nonnegative Quartic Coefficient Bounds -/

private lemma quartic_nonneg_A0 {A0 A1 A2 A3 A4 : ℝ}
    (hP : ∀ w : ℝ, 0 ≤ A0 + A1 * w + A2 * w ^ 2 + A3 * w ^ 3 + A4 * w ^ 4) : 0 ≤ A0 := by
  have := hP 0
  simpa using this

private lemma quartic_nonneg_A4 {A0 A1 A2 A3 A4 : ℝ}
    (hP : ∀ w : ℝ, 0 ≤ A0 + A1 * w + A2 * w ^ 2 + A3 * w ^ 3 + A4 * w ^ 4) : 0 ≤ A4 := by
  by_contra hlt
  push Not at hlt
  set w := max 1 ((|A0| + |A1| + |A2| + |A3| + 1) / (-A4))
  have hw1 : 1 ≤ w := le_max_left _ _
  have hw_pos : 0 < w := by linarith
  have hw2 : (|A0| + |A1| + |A2| + |A3| + 1) / (-A4) ≤ w := le_max_right _ _
  have hnegA4 : 0 < -A4 := by linarith
  have hmul : |A0| + |A1| + |A2| + |A3| + 1 ≤ (-A4) * w := by
    have := (div_le_iff₀ hnegA4).mp hw2
    linarith
  have hw2_ge : 1 ≤ w ^ 2 := by nlinarith
  have hw3 : 1 ≤ w ^ 3 := by nlinarith
  have hw_le3 : w ≤ w ^ 3 := by nlinarith
  have hw2_le3 : w ^ 2 ≤ w ^ 3 := by nlinarith
  have h0 : A0 ≤ |A0| * w ^ 3 := by
    have := le_abs_self A0
    nlinarith [abs_nonneg A0]
  have h1 : A1 * w ≤ |A1| * w ^ 3 := by
    have : A1 * w ≤ |A1| * w := by nlinarith [le_abs_self A1]
    nlinarith [abs_nonneg A1]
  have h2 : A2 * w ^ 2 ≤ |A2| * w ^ 3 := by
    have : A2 * w ^ 2 ≤ |A2| * w ^ 2 := by nlinarith [le_abs_self A2, sq_nonneg w]
    nlinarith [abs_nonneg A2]
  have h3 : A3 * w ^ 3 ≤ |A3| * w ^ 3 := by
    nlinarith [le_abs_self A3]
  have hPw := hP w
  have : A0 + A1 * w + A2 * w ^ 2 + A3 * w ^ 3 + A4 * w ^ 4 ≤
      (|A0| + |A1| + |A2| + |A3| + A4 * w) * w ^ 3 := by nlinarith
  have : (|A0| + |A1| + |A2| + |A3| + A4 * w) * w ^ 3 ≤ (-1) * w ^ 3 := by nlinarith
  nlinarith

private lemma quartic_A1_zero_of_A0_zero {A1 A2 A3 A4 : ℝ}
    (hP : ∀ w : ℝ, 0 ≤ 0 + A1 * w + A2 * w ^ 2 + A3 * w ^ 3 + A4 * w ^ 4) : A1 = 0 := by
  by_contra hne
  set M := |A2| + |A3| + |A4| + 1
  have hM : 1 ≤ M := by linarith [abs_nonneg A2, abs_nonneg A3, abs_nonneg A4]
  set r := min 1 (|A1| / (2 * M))
  have hr_pos : 0 < r := lt_min zero_lt_one (div_pos (abs_pos.mpr hne) (by linarith))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrM : r * M ≤ |A1| / 2 := by
    have h1 : r ≤ |A1| / (2 * M) := min_le_right _ _
    have h2 : r * (2 * M) ≤ |A1| := (le_div_iff₀ (by linarith)).mp h1
    linarith
  set w := if 0 < A1 then -r else r
  have hAw : A1 * w = -(|A1| * r) := by
    by_cases hpos : 0 < A1
    · have hw : w = -r := by simp [w, hpos]
      rw [hw, abs_of_pos hpos]; ring
    · push Not at hpos
      have hneg : A1 < 0 := lt_of_le_of_ne hpos hne
      have hw : w = r := by simp [w, not_lt_of_gt hneg]
      rw [hw, abs_of_neg hneg]; ring
  have hw_abs : |w| = r := by
    by_cases hpos : 0 < A1
    · have hw : w = -r := by simp [w, hpos]
      rw [hw, abs_neg, abs_of_pos hr_pos]
    · have hw : w = r := by simp [w, hpos]
      rw [hw, abs_of_pos hr_pos]
  have hw2 : w ^ 2 = r ^ 2 := by
    rw [← sq_abs, hw_abs]
  have hr2_le1 : r ^ 2 ≤ 1 := by nlinarith
  have h3_le : |A3 * w ^ 3| ≤ |A3| * r ^ 2 := by
    rw [abs_mul, abs_pow, hw_abs]
    have : r ^ 3 ≤ r ^ 2 := by nlinarith
    nlinarith [abs_nonneg A3]
  have h4_le : |A4 * w ^ 4| ≤ |A4| * r ^ 2 := by
    rw [abs_mul, abs_pow, hw_abs]
    have : r ^ 4 ≤ r ^ 2 := by nlinarith [sq_nonneg r]
    nlinarith [abs_nonneg A4]
  have h2_le : A2 * w ^ 2 ≤ |A2| * r ^ 2 := by
    rw [hw2]; nlinarith [le_abs_self A2, sq_nonneg r]
  have hPw := hP w
  have h3 := le_abs_self (A3 * w ^ 3)
  have h4 := le_abs_self (A4 * w ^ 4)
  have hsum : A2 * w ^ 2 + A3 * w ^ 3 + A4 * w ^ 4 ≤ M * r ^ 2 := by
    dsimp only [M]; nlinarith [sq_nonneg r]
  nlinarith

private lemma quartic_A3_zero_of_A4_zero {A0 A1 A2 A3 : ℝ}
    (hP : ∀ w : ℝ, 0 ≤ A0 + A1 * w + A2 * w ^ 2 + A3 * w ^ 3 + 0 * w ^ 4) : A3 = 0 := by
  have hrev : ∀ w : ℝ, 0 ≤ 0 + A3 * w + A2 * w ^ 2 + A1 * w ^ 3 + A0 * w ^ 4 := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    · have h1 := hP (1 / w)
      have hw4 : 0 < w ^ 4 := by positivity
      have heq :
          0 + A3 * w + A2 * w ^ 2 + A1 * w ^ 3 + A0 * w ^ 4 =
            w ^ 4 * (A0 + A1 * (1 / w) + A2 * (1 / w) ^ 2 + A3 * (1 / w) ^ 3 + 0 * (1 / w) ^ 4) := by
        field_simp [hw]; ring
      rw [heq]
      exact mul_nonneg (le_of_lt hw4) h1
  exact quartic_A1_zero_of_A0_zero hrev

private lemma quartic_nonneg_bounds {A0 A1 A2 A3 A4 : ℝ}
    (hP : ∀ w : ℝ, 0 ≤ A0 + A1 * w + A2 * w ^ 2 + A3 * w ^ 3 + A4 * w ^ 4) :
    let Γ := max 0 A2 + 2 * Real.sqrt (A0 * A4)
    0 ≤ A0 ∧ 0 ≤ A4 ∧
    -2 * Real.sqrt (A0 * A4) ≤ A2 ∧
    |A1| ≤ 7 * Real.sqrt (A0 * Γ) ∧
    |A3| ≤ 8 * Real.sqrt (A4 * Γ) := by
  intro Γ
  have hA0 : 0 ≤ A0 := quartic_nonneg_A0 hP
  have hA4 : 0 ≤ A4 := quartic_nonneg_A4 hP
  have heven : ∀ w : ℝ, 0 ≤ A0 + A2 * w ^ 2 + A4 * w ^ 4 := by
    intro w
    have h1 := hP w
    have h2 := hP (-w)
    linarith
  have hA2 : -2 * Real.sqrt (A0 * A4) ≤ A2 := by
    by_cases h0 : A0 = 0
    · rw [h0, zero_mul, Real.sqrt_zero, mul_zero]
      by_contra hlt
      push Not at hlt
      have hnegA2 : 0 < -A2 := by linarith
      by_cases h4 : A4 = 0
      · have hval := heven 1
        rw [h0, h4] at hval
        linarith
      · have h4p : 0 < A4 := lt_of_le_of_ne hA4 (Ne.symm h4)
        have hpos_div : 0 < (-A2) / (2 * A4) := div_pos hnegA2 (by linarith)
        set w := Real.sqrt ((-A2) / (2 * A4))
        have hsq : w ^ 2 = (-A2) / (2 * A4) := Real.sq_sqrt (le_of_lt hpos_div)
        have hval := heven w
        rw [h0, zero_add] at hval
        have hfac : A2 * w ^ 2 + A4 * w ^ 4 = w ^ 2 * (A2 + A4 * w ^ 2) := by ring
        rw [hfac, hsq] at hval
        have hsimp : A2 + A4 * (-A2 / (2 * A4)) = A2 / 2 := by
          field_simp [ne_of_gt h4p]; ring
        rw [hsimp] at hval
        nlinarith
    · by_cases h4 : A4 = 0
      · rw [h4, mul_zero, Real.sqrt_zero, mul_zero]
        by_contra hlt
        push Not at hlt
        have hnegA2 : 0 < -A2 := by linarith
        have hpos_div : 0 ≤ (A0 + 1) / (-A2) := by positivity
        have hval := heven (Real.sqrt ((A0 + 1) / (-A2)))
        rw [h4, zero_mul, add_zero, Real.sq_sqrt hpos_div] at hval
        have : A0 + A2 * ((A0 + 1) / (-A2)) = -1 := by
          field_simp [ne_of_lt hlt]; ring
        linarith
      · have h0p : 0 < A0 := lt_of_le_of_ne hA0 (Ne.symm h0)
        have h4p : 0 < A4 := lt_of_le_of_ne hA4 (Ne.symm h4)
        set r := Real.sqrt (A0 / A4)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos h0p h4p)
        have hr2 : r ^ 2 = A0 / A4 := Real.sq_sqrt (le_of_lt (div_pos h0p h4p))
        have hval := heven (Real.sqrt r)
        have hsq : (Real.sqrt r) ^ 2 = r := Real.sq_sqrt (le_of_lt hr_pos)
        have h4pow : (Real.sqrt r) ^ 4 = A0 / A4 := by
          calc (Real.sqrt r) ^ 4 = ((Real.sqrt r) ^ 2) ^ 2 := by ring
            _ = r ^ 2 := by rw [hsq]
            _ = A0 / A4 := hr2
        rw [hsq, h4pow] at hval
        have hsimp : A4 * (A0 / A4) = A0 := mul_div_cancel₀ A0 (ne_of_gt h4p)
        rw [hsimp] at hval
        have hprod : r * A4 = Real.sqrt (A0 * A4) := by
          have h4eq : A4 = Real.sqrt (A4 ^ 2) := (Real.sqrt_sq (le_of_lt h4p)).symm
          conv_lhs => rw [h4eq]
          rw [← Real.sqrt_mul (le_of_lt (div_pos h0p h4p))]
          congr 1
          field_simp [ne_of_gt h4p]
        have hmul := mul_nonneg (le_of_lt h4p) (show 0 ≤ 2 * A0 + A2 * r by linarith)
        have hmul2 : A4 * (2 * A0 + A2 * r) =
            (2 * Real.sqrt (A0 * A4) + A2) * Real.sqrt (A0 * A4) := by
          have hs2 : Real.sqrt (A0 * A4) ^ 2 = A0 * A4 := Real.sq_sqrt (by positivity)
          nlinarith [hprod, hs2]
        have hspos : 0 < Real.sqrt (A0 * A4) := Real.sqrt_pos.mpr (mul_pos h0p h4p)
        nlinarith
  have hodd : ∀ R : ℝ, |A1 * R + A3 * R ^ 3| ≤ A0 + max 0 A2 * R ^ 2 + A4 * R ^ 4 := by
    intro R
    have h1 := hP R
    have h2 := hP (-R)
    have hmax : A2 * R ^ 2 ≤ max 0 A2 * R ^ 2 := by
      nlinarith [le_max_right (0 : ℝ) A2, sq_nonneg R]
    rw [abs_le]
    constructor <;> linarith
  have hΓ_nonneg : 0 ≤ Γ := by
    dsimp only [Γ]
    linarith [le_max_left (0 : ℝ) A2, Real.sqrt_nonneg (A0 * A4)]
  have hΓ_ge_max : max 0 A2 ≤ Γ := by
    dsimp only [Γ]; linarith [Real.sqrt_nonneg (A0 * A4)]
  have hΓ_ge_sq : 4 * A0 * A4 ≤ Γ ^ 2 := by
    have h1 : 2 * Real.sqrt (A0 * A4) ≤ Γ := by
      dsimp only [Γ]; linarith [le_max_left (0 : ℝ) A2]
    have h2 : (2 * Real.sqrt (A0 * A4)) ^ 2 = 4 * A0 * A4 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hA0 hA4)]; ring
    nlinarith [Real.sqrt_nonneg (A0 * A4)]
  have hΓ0_A1_A3 : Γ = 0 → A1 = 0 ∧ A3 = 0 := by
    intro hΓ0
    have hmax0 : max 0 A2 = 0 := by
      have : 0 ≤ max 0 A2 := le_max_left _ _
      have : 0 ≤ Real.sqrt (A0 * A4) := Real.sqrt_nonneg _
      dsimp only [Γ] at hΓ0; linarith
    have hsqrt0 : Real.sqrt (A0 * A4) = 0 := by
      dsimp only [Γ] at hΓ0; linarith
    have hA2_le : A2 ≤ 0 := by linarith [le_max_right (0 : ℝ) A2]
    have hA2_eq : A2 = 0 := by linarith [hA2]
    have hprod0 : A0 * A4 = 0 := by
      have := congrArg (· ^ 2) hsqrt0
      simpa [Real.sq_sqrt (mul_nonneg hA0 hA4)] using this
    rcases mul_eq_zero.mp hprod0 with h0 | h4
    · have hA1 : A1 = 0 := quartic_A1_zero_of_A0_zero (by simpa [h0] using hP)
      have hA3 : A3 = 0 := by
        have hP' : ∀ w : ℝ, 0 ≤ 0 + A3 * w + A4 * w ^ 2 + 0 * w ^ 3 + 0 * w ^ 4 := by
          intro w
          by_cases hw : w = 0
          · simp [hw]
          · have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero hw
            have := hP w
            rw [h0, hA1, hA2_eq] at this
            nlinarith
        exact quartic_A1_zero_of_A0_zero hP'
      exact ⟨hA1, hA3⟩
    · have hA3 : A3 = 0 := quartic_A3_zero_of_A4_zero (by simpa [h4] using hP)
      have hA1 : A1 = 0 := by
        by_contra hne
        have := hP (-(A0 + 1) / A1)
        rw [hA2_eq, hA3, h4] at this
        have : A0 + A1 * (-(A0 + 1) / A1) = -1 := by field_simp [hne]; ring
        linarith
      exact ⟨hA1, hA3⟩
  have hA1_bound : |A1| ≤ 7 * Real.sqrt (A0 * Γ) := by
    by_cases h0 : A0 = 0
    · have hA1 : A1 = 0 := quartic_A1_zero_of_A0_zero (by simpa [h0] using hP)
      simp [h0, hA1]
    · by_cases hΓ0 : Γ = 0
      · simp [(hΓ0_A1_A3 hΓ0).1, hΓ0]
      · have h0p : 0 < A0 := lt_of_le_of_ne hA0 (Ne.symm h0)
        have hΓp : 0 < Γ := lt_of_le_of_ne hΓ_nonneg (Ne.symm hΓ0)
        set R := Real.sqrt (A0 / Γ)
        have hRp : 0 < R := Real.sqrt_pos.mpr (div_pos h0p hΓp)
        have hR2 : R ^ 2 = A0 / Γ := Real.sq_sqrt (le_of_lt (div_pos h0p hΓp))
        have hR4 : R ^ 4 = A0 ^ 2 / Γ ^ 2 := by
          calc R ^ 4 = (R ^ 2) ^ 2 := by ring
            _ = (A0 / Γ) ^ 2 := by rw [hR2]
            _ = A0 ^ 2 / Γ ^ 2 := div_pow A0 Γ 2
        have hterm1 : max 0 A2 * R ^ 2 ≤ A0 := by
          rw [hR2]
          have : max 0 A2 * (A0 / Γ) ≤ Γ * (A0 / Γ) := by gcongr
          rwa [mul_div_cancel₀ _ (ne_of_gt hΓp)] at this
        have hterm2 : A4 * R ^ 4 ≤ A0 / 4 := by
          rw [hR4]
          have hrew : A4 * (A0 ^ 2 / Γ ^ 2) = (4 * A0 * A4) * A0 / (4 * Γ ^ 2) := by
            field_simp [ne_of_gt hΓp]
          rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
          nlinarith
        have hb1 := hodd R
        have hb2 := hodd (R / 2)
        have h1 : |A1 * R + A3 * R ^ 3| ≤ 9 / 4 * A0 := by linarith
        have h2 : |A1 * (R / 2) + A3 * (R / 2) ^ 3| ≤ 81 / 64 * A0 := by
          have : max 0 A2 * (R / 2) ^ 2 = (max 0 A2 * R ^ 2) / 4 := by ring
          have : A4 * (R / 2) ^ 4 = (A4 * R ^ 4) / 16 := by ring
          linarith
        have h3 : |4 * A1 * R + A3 * R ^ 3| ≤ 81 / 8 * A0 := by
          have heq : 4 * A1 * R + A3 * R ^ 3 = 8 * (A1 * (R / 2) + A3 * (R / 2) ^ 3) := by ring
          rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
          linarith
        have htri : |3 * A1 * R| ≤ 99 / 8 * A0 := by
          have heq : 3 * A1 * R = (4 * A1 * R + A3 * R ^ 3) - (A1 * R + A3 * R ^ 3) := by ring
          rw [heq]
          calc |(4 * A1 * R + A3 * R ^ 3) - (A1 * R + A3 * R ^ 3)|
              ≤ |4 * A1 * R + A3 * R ^ 3| + |A1 * R + A3 * R ^ 3| := abs_sub _ _
            _ ≤ 81 / 8 * A0 + 9 / 4 * A0 := by linarith
            _ = 99 / 8 * A0 := by ring
        have hA1R : |A1| * R ≤ 7 * A0 := by
          rw [show 3 * A1 * R = 3 * (A1 * R) by ring, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hRp] at htri
          linarith
        have hprod : R * Real.sqrt (A0 * Γ) = A0 := by
          rw [← Real.sqrt_mul (le_of_lt (div_pos h0p hΓp))]
          rw [show A0 / Γ * (A0 * Γ) = A0 ^ 2 by field_simp [ne_of_gt hΓp]]
          exact Real.sqrt_sq (le_of_lt h0p)
        nlinarith
  have hA3_bound : |A3| ≤ 8 * Real.sqrt (A4 * Γ) := by
    by_cases h4 : A4 = 0
    · have hA3 : A3 = 0 := quartic_A3_zero_of_A4_zero (by simpa [h4] using hP)
      simp [h4, hA3]
    · by_cases hΓ0 : Γ = 0
      · simp [(hΓ0_A1_A3 hΓ0).2, hΓ0]
      · have h4p : 0 < A4 := lt_of_le_of_ne hA4 (Ne.symm h4)
        have hΓp : 0 < Γ := lt_of_le_of_ne hΓ_nonneg (Ne.symm hΓ0)
        set R := Real.sqrt (Γ / A4)
        have hRp : 0 < R := Real.sqrt_pos.mpr (div_pos hΓp h4p)
        have hR2 : R ^ 2 = Γ / A4 := Real.sq_sqrt (le_of_lt (div_pos hΓp h4p))
        have hR4 : R ^ 4 = Γ ^ 2 / A4 ^ 2 := by
          calc R ^ 4 = (R ^ 2) ^ 2 := by ring
            _ = (Γ / A4) ^ 2 := by rw [hR2]
            _ = Γ ^ 2 / A4 ^ 2 := div_pow Γ A4 2
        have hA0_le : A0 ≤ (1 / 4 : ℝ) * (Γ ^ 2 / A4) := by
          have h1 : A0 ≤ Γ ^ 2 / (4 * A4) := (le_div_iff₀ (by positivity)).mpr (by linarith)
          have h2 : Γ ^ 2 / (4 * A4) = (1 / 4 : ℝ) * (Γ ^ 2 / A4) := by ring
          linarith
        have hterm1 : max 0 A2 * R ^ 2 ≤ Γ ^ 2 / A4 := by
          rw [hR2, show Γ ^ 2 / A4 = Γ * (Γ / A4) by ring]
          gcongr
        have hterm2 : A4 * R ^ 4 = Γ ^ 2 / A4 := by
          rw [hR4]; field_simp [ne_of_gt h4p]
        have hb1 := hodd R
        have hb2 := hodd (2 * R)
        have h1 : |A1 * R + A3 * R ^ 3| ≤ 9 / 4 * (Γ ^ 2 / A4) := by linarith
        have h2 : |2 * A1 * R + 8 * A3 * R ^ 3| ≤ 81 / 4 * (Γ ^ 2 / A4) := by
          have heq1 : A1 * (2 * R) + A3 * (2 * R) ^ 3 = 2 * A1 * R + 8 * A3 * R ^ 3 := by ring
          have heq2 : max 0 A2 * (2 * R) ^ 2 = 4 * (max 0 A2 * R ^ 2) := by ring
          have heq3 : A4 * (2 * R) ^ 4 = 16 * (A4 * R ^ 4) := by ring
          rw [heq1, heq2, heq3] at hb2
          linarith
        have htri : |6 * A3 * R ^ 3| ≤ 99 / 4 * (Γ ^ 2 / A4) := by
          have heq : 6 * A3 * R ^ 3 =
              (2 * A1 * R + 8 * A3 * R ^ 3) - 2 * (A1 * R + A3 * R ^ 3) := by ring
          rw [heq]
          calc |(2 * A1 * R + 8 * A3 * R ^ 3) - 2 * (A1 * R + A3 * R ^ 3)|
              ≤ |2 * A1 * R + 8 * A3 * R ^ 3| + |2 * (A1 * R + A3 * R ^ 3)| := abs_sub _ _
            _ = |2 * A1 * R + 8 * A3 * R ^ 3| + 2 * |A1 * R + A3 * R ^ 3| := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ 81 / 4 * (Γ ^ 2 / A4) + 2 * (9 / 4 * (Γ ^ 2 / A4)) := by linarith
            _ = 99 / 4 * (Γ ^ 2 / A4) := by ring
        have hA3R : |A3| * R ^ 3 ≤ 8 * (Γ ^ 2 / A4) := by
          rw [show 6 * A3 * R ^ 3 = 6 * (A3 * R ^ 3) by ring, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos (pow_pos hRp 3)] at htri
          have hpos : 0 ≤ Γ ^ 2 / A4 := by positivity
          linarith
        have hR3_prod : R ^ 3 * Real.sqrt (A4 * Γ) = Γ ^ 2 / A4 := by
          have h1 : R * Real.sqrt (A4 * Γ) = Γ := by
            rw [← Real.sqrt_mul (le_of_lt (div_pos hΓp h4p))]
            rw [show Γ / A4 * (A4 * Γ) = Γ ^ 2 by field_simp [ne_of_gt h4p]]
            exact Real.sqrt_sq (le_of_lt hΓp)
          calc R ^ 3 * Real.sqrt (A4 * Γ) = R ^ 2 * (R * Real.sqrt (A4 * Γ)) := by ring
            _ = (Γ / A4) * Γ := by rw [hR2, h1]
            _ = Γ ^ 2 / A4 := by ring
        have hR3_pos : 0 < R ^ 3 := pow_pos hRp 3
        nlinarith
  exact ⟨hA0, hA4, hA2, hA1_bound, hA3_bound⟩

/-! ### Part 4–6 of Lemma 2.1: `SO^+(2,1)` Boost/Shear Covariance & Boosted Ellipse `g_ρ(E)` -/

lemma boostMat_lorentz (ρ : ℝ) (hρ : 0 < ρ) :
    (boostMat ρ)ᵀ * (lorentzJ : Matrix (Fin 3) (Fin 3) ℝ) * boostMat ρ = lorentzJ := by
  have hne : ρ ≠ 0 := ne_of_gt hρ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boostMat, lorentzJ, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hne] <;> ring

lemma boostMat_tangentLineVec (ρ : ℝ) (hρ : 0 < ρ) (w : ℝ) :
    (boostMat ρ)ᵀ.mulVec (tangentLineVec w) = ρ⁻¹ • tangentLineVec (ρ * w) := by
  have hne : ρ ≠ 0 := ne_of_gt hρ
  ext i
  fin_cases i <;>
    simp [boostMat, tangentLineVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    field_simp [hne] <;> ring

lemma shearMat_lorentz (c : ℝ) :
    (shearMat c)ᵀ * (lorentzJ : Matrix (Fin 3) (Fin 3) ℝ) * shearMat c = lorentzJ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shearMat, lorentzJ, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma shearMat_tangentLineVec (c w : ℝ) :
    (shearMat c)ᵀ.mulVec (tangentLineVec w) = tangentLineVec (w + c) := by
  ext i
  fin_cases i <;>
    simp [shearMat, tangentLineVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

lemma dualQuartic_eq_quad_mStar (e : ShapeEllipse) (w : ℝ) :
    dualQuartic e w = -(dotProduct (tangentLineVec w) ((mStarMat e).mulVec (tangentLineVec w))) := by
  unfold dualQuartic uStereo tangentLineVec mStarMat
  have hpos : 1 + w ^ 2 ≠ 0 := by positivity
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.of_apply]
  field_simp [hpos]
  ring

lemma dualQuartic_eq_poly (e : ShapeEllipse) (w : ℝ) :
    dualQuartic e w =
      dualCoeff0 e + dualCoeff1 e * w + dualCoeff2 e * w ^ 2 +
        dualCoeff3 e * w ^ 3 + dualCoeff4 e * w ^ 4 := by
  unfold dualQuartic uStereo dualCoeff0 dualCoeff1 dualCoeff2 dualCoeff3 dualCoeff4
  have hpos : 1 + w ^ 2 ≠ 0 := by positivity
  field_simp [hpos]
  ring

lemma dualCoeff0_nonneg (e : ShapeEllipse) (heB : e.toSet ⊆ unitDisk2D) : 0 ≤ dualCoeff0 e := by
  have h1 : e.supportFn (0, 1) ≤ 1 := e.supportFn_le_one_of_subset_unitDisk heB (by norm_num)
  have hsum : e.supportFn (0, 1) = e.cy + Real.sqrt e.s22 := by
    simp [ShapeEllipse.supportFn, ShapeEllipse.halfWidth]
  have hs22 : 0 ≤ e.s22 := le_of_lt e.s22_pos
  have hsq : Real.sqrt e.s22 ^ 2 = e.s22 := Real.sq_sqrt hs22
  unfold dualCoeff0
  nlinarith [Real.sqrt_nonneg e.s22]

lemma dualCoeff4_nonneg (e : ShapeEllipse) (heB : e.toSet ⊆ unitDisk2D) : 0 ≤ dualCoeff4 e := by
  have h1 : e.supportFn (0, -1) ≤ 1 := e.supportFn_le_one_of_subset_unitDisk heB (by norm_num)
  have hsum : e.supportFn (0, -1) = -e.cy + Real.sqrt e.s22 := by
    simp [ShapeEllipse.supportFn, ShapeEllipse.halfWidth]
  have hs22 : 0 ≤ e.s22 := le_of_lt e.s22_pos
  have hsq : Real.sqrt e.s22 ^ 2 = e.s22 := Real.sq_sqrt hs22
  unfold dualCoeff4
  nlinarith [Real.sqrt_nonneg e.s22]

lemma boostGamma_eq_ab (e : ShapeEllipse) {ρ : ℝ} (hρ : ρ ≠ 0) :
    let a := (ρ⁻¹ + ρ) / 2
    let b := (ρ⁻¹ - ρ) / 2
    boostGamma ρ e = (a - b * e.cy) ^ 2 - b ^ 2 * e.s22 := by
  dsimp only [boostGamma, dualCoeff0, dualCoeff4]
  field_simp [hρ]
  ring

lemma boostGamma_pos (e : ShapeEllipse) (ρ : ℝ) (heB : e.toSet ⊆ unitDisk2D) (hρ : 0 < ρ) :
    0 < boostGamma ρ e := by
  have h0 : 0 ≤ dualCoeff0 e := dualCoeff0_nonneg e heB
  have h4 : 0 ≤ dualCoeff4 e := dualCoeff4_nonneg e heB
  have hc : e.cx ^ 2 + e.cy ^ 2 ≤ 1 := heB e.center_mem_toSet
  have hcy : 0 ≤ 1 - e.cy ^ 2 := by nlinarith [sq_nonneg e.cx]
  have hs22 : 0 < e.s22 := e.s22_pos
  unfold boostGamma
  have h1 : 0 ≤ (1 / 4 : ℝ) * ρ⁻¹ ^ 2 * dualCoeff0 e := by positivity
  have h2 : 0 ≤ (1 / 4 : ℝ) * ρ ^ 2 * dualCoeff4 e := by positivity
  linarith

lemma boostPoint_unitDisk {ρ : ℝ} (hρ : 0 < ρ) {p : ℝ × ℝ} (hp : p ∈ unitDisk2D) :
    boostPoint ρ p ∈ unitDisk2D := by
  have hne : ρ ≠ 0 := ne_of_gt hρ
  set a := (ρ⁻¹ + ρ) / 2
  set b := (ρ⁻¹ - ρ) / 2
  have hab : a ^ 2 = 1 + b ^ 2 := by
    have : a ^ 2 - b ^ 2 = 1 := by dsimp only [a, b]; field_simp [hne]; ring
    linarith
  have hpB : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp
  have hp2_le : p.2 ≤ 1 := by nlinarith [sq_nonneg p.1]
  have hp2_ge : -1 ≤ p.2 := by nlinarith [sq_nonneg p.1]
  have hden : 0 < a - b * p.2 := by
    have h1 : a - b = ρ := by dsimp only [a, b]; ring
    have h2 : a + b = ρ⁻¹ := by dsimp only [a, b]; ring
    have hρinv : 0 < ρ⁻¹ := inv_pos.mpr hρ
    nlinarith
  unfold unitDisk2D boostPoint
  simp only [Set.mem_ofPred_eq]
  change (p.1 / (a - b * p.2)) ^ 2 + ((a * p.2 - b) / (a - b * p.2)) ^ 2 ≤ 1
  have hden_ne : a - b * p.2 ≠ 0 := ne_of_gt hden
  have hid :
      (p.1 / (a - b * p.2)) ^ 2 + ((a * p.2 - b) / (a - b * p.2)) ^ 2 - 1 =
        (p.1 ^ 2 + p.2 ^ 2 - 1) / (a - b * p.2) ^ 2 := by
    field_simp [hden_ne]
    nlinarith [hab]
  have hdiv : (p.1 ^ 2 + p.2 ^ 2 - 1) / (a - b * p.2) ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  linarith

lemma boostPoint_inv_cancel {ρ : ℝ} (hρ : 0 < ρ) {p : ℝ × ℝ} (hp : p ∈ unitDisk2D) :
    boostPoint ρ⁻¹ (boostPoint ρ p) = p := by
  have hne : ρ ≠ 0 := ne_of_gt hρ
  set a := (ρ⁻¹ + ρ) / 2
  set b := (ρ⁻¹ - ρ) / 2
  have hpB : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp
  have hp2_le : p.2 ≤ 1 := by nlinarith [sq_nonneg p.1]
  have hp2_ge : -1 ≤ p.2 := by nlinarith [sq_nonneg p.1]
  have hden : 0 < a - b * p.2 := by
    have hρinv : 0 < ρ⁻¹ := inv_pos.mpr hρ
    have hid : 2 * (a - b * p.2) = (1 + p.2) * ρ + (1 - p.2) * ρ⁻¹ := by
      dsimp only [a, b]; ring
    by_cases hpm : p.2 = -1
    · rw [hpm] at hid ⊢; linarith
    · have h1 : 0 < (1 + p.2) * ρ := mul_pos (lt_of_le_of_ne (by linarith) (Ne.symm (by intro h; exact hpm (by linarith)))) hρ
      have h2 : 0 ≤ (1 - p.2) * ρ⁻¹ := mul_nonneg (by linarith) (le_of_lt hρinv)
      linarith
  have hden_ne : a - b * p.2 ≠ 0 := ne_of_gt hden
  have hab : a ^ 2 - b ^ 2 = 1 := by dsimp only [a, b]; field_simp [hne]; ring
  unfold boostPoint
  have ha' : (ρ⁻¹⁻¹ + ρ⁻¹) / 2 = a := by rw [inv_inv]; dsimp only [a]; ring
  have hb' : (ρ⁻¹⁻¹ - ρ⁻¹) / 2 = -b := by rw [inv_inv]; dsimp only [b]; ring
  change ((p.1 / (a - b * p.2)) / (((ρ⁻¹⁻¹ + ρ⁻¹) / 2) - ((ρ⁻¹⁻¹ - ρ⁻¹) / 2) * ((a * p.2 - b) / (a - b * p.2))),
      (((ρ⁻¹⁻¹ + ρ⁻¹) / 2) * ((a * p.2 - b) / (a - b * p.2)) - ((ρ⁻¹⁻¹ - ρ⁻¹) / 2)) /
        (((ρ⁻¹⁻¹ + ρ⁻¹) / 2) - ((ρ⁻¹⁻¹ - ρ⁻¹) / 2) * ((a * p.2 - b) / (a - b * p.2)))) = p
  rw [ha', hb']
  have hden2 : a - -b * ((a * p.2 - b) / (a - b * p.2)) = 1 / (a - b * p.2) := by
    rw [eq_div_iff hden_ne]
    calc (a - -b * ((a * p.2 - b) / (a - b * p.2))) * (a - b * p.2)
        = (a + b * ((a * p.2 - b) / (a - b * p.2))) * (a - b * p.2) := by ring
      _ = a * (a - b * p.2) + b * (a * p.2 - b) := by
            rw [add_mul, mul_assoc, div_mul_cancel₀ _ hden_ne]
      _ = a ^ 2 - b ^ 2 := by ring
      _ = 1 := hab
  have hnum2 : a * ((a * p.2 - b) / (a - b * p.2)) - -b = p.2 / (a - b * p.2) := by
    rw [eq_div_iff hden_ne]
    calc (a * ((a * p.2 - b) / (a - b * p.2)) - -b) * (a - b * p.2)
        = a * (a * p.2 - b) + b * (a - b * p.2) := by
            rw [sub_neg_eq_add, add_mul, mul_assoc, div_mul_cancel₀ _ hden_ne]
      _ = p.2 * (a ^ 2 - b ^ 2) := by ring
      _ = p.2 := by rw [hab, mul_one]
  rw [hden2, hnum2]
  ext
  · simp only [div_div_div_cancel_right₀ hden_ne, div_one]
  · simp only [div_div_div_cancel_right₀ hden_ne, div_one]

private lemma poly_boost_s22 (a b s22 cy : ℝ) :
    (a ^ 2 * (s22 - cy ^ 2) + 2 * a * b * cy - b ^ 2) * ((a - b * cy) ^ 2 - b ^ 2 * s22) +
      (-a * b * (s22 - cy ^ 2) - (a ^ 2 + b ^ 2) * cy + a * b) ^ 2 =
    (a ^ 2 - b ^ 2) ^ 2 * s22 := by
  ring

private lemma poly_boost_det (a b s11 s12 s22 cx cy : ℝ) :
    (s11 - cx ^ 2) * (a ^ 2 * (s22 - cy ^ 2) + 2 * a * b * cy - b ^ 2) *
        ((a - b * cy) ^ 2 - b ^ 2 * s22) +
      (s11 - cx ^ 2) * (-a * b * (s22 - cy ^ 2) - (a ^ 2 + b ^ 2) * cy + a * b) ^ 2 +
      (-b * (s12 - cx * cy) - a * cx) ^ 2 *
        (a ^ 2 * (s22 - cy ^ 2) + 2 * a * b * cy - b ^ 2) -
      (a * (s12 - cx * cy) + b * cx) ^ 2 * ((a - b * cy) ^ 2 - b ^ 2 * s22) -
      2 * (a * (s12 - cx * cy) + b * cx) * (-b * (s12 - cx * cy) - a * cx) *
        (-a * b * (s22 - cy ^ 2) - (a ^ 2 + b ^ 2) * cy + a * b) =
    (a ^ 2 - b ^ 2) ^ 2 * (s11 * s22 - s12 ^ 2) := by
  ring

/-- Explicit closed-form construction of the boosted ellipse `g_ρ(E)` as a `ShapeEllipse`. -/
noncomputable def boostShapeEllipse (e : ShapeEllipse) (ρ : ℝ)
    (heB : e.toSet ⊆ unitDisk2D) (hρ : 0 < ρ) : ShapeEllipse :=
  let a := (ρ⁻¹ + ρ) / 2
  let b := (ρ⁻¹ - ρ) / 2
  let γ := boostGamma ρ e
  let N00 := e.s11 - e.cx ^ 2
  let N01 := a * (e.s12 - e.cx * e.cy) + b * e.cx
  let N02 := -b * (e.s12 - e.cx * e.cy) - a * e.cx
  let N11 := a ^ 2 * (e.s22 - e.cy ^ 2) + 2 * a * b * e.cy - b ^ 2
  let N12 := -a * b * (e.s22 - e.cy ^ 2) - (a ^ 2 + b ^ 2) * e.cy + a * b
  let cx' := -(N02 / γ)
  let cy' := -(N12 / γ)
  let s11' := N00 / γ + cx' ^ 2
  let s12' := N01 / γ + cx' * cy'
  let s22' := N11 / γ + cy' ^ 2
  have hγ : 0 < γ := boostGamma_pos e ρ heB hρ
  have hγne : γ ≠ 0 := ne_of_gt hγ
  have hρne : ρ ≠ 0 := ne_of_gt hρ
  have hab : a ^ 2 - b ^ 2 = 1 := by dsimp only [a, b]; field_simp [hρne]; ring
  have hγ_eq : γ = (a - b * e.cy) ^ 2 - b ^ 2 * e.s22 := boostGamma_eq_ab e hρne
  have hs22_eq : s22' = e.s22 / γ ^ 2 := by
    dsimp only [s22', cy', N11, N12]
    field_simp [hγne]
    rw [hγ_eq]
    have hpoly := poly_boost_s22 a b e.s22 e.cy
    rw [hab, one_pow, one_mul] at hpoly
    linarith
  have hdet_eq : s11' * s22' - s12' ^ 2 = e.det / γ ^ 3 := by
    dsimp only [s11', s12', s22', cx', cy']
    have hstep1 :
        (N00 / γ + (-(N02 / γ)) ^ 2) * (N11 / γ + (-(N12 / γ)) ^ 2) -
          (N01 / γ + -(N02 / γ) * -(N12 / γ)) ^ 2 =
        (N00 * N11 * γ + N00 * N12 ^ 2 + N02 ^ 2 * N11 - N01 ^ 2 * γ - 2 * N01 * N02 * N12) / γ ^ 3 := by
      field_simp [hγne]
      ring
    rw [hstep1]
    congr 1
    dsimp only [N00, N01, N02, N11, N12, ShapeEllipse.det]
    rw [hγ_eq]
    have hpoly := poly_boost_det a b e.s11 e.s12 e.s22 e.cx e.cy
    rwa [hab, one_pow, one_mul] at hpoly
  have hs22_pos' : 0 < s22' := by rw [hs22_eq]; exact div_pos e.s22_pos (sq_pos_of_pos hγ)
  have hdet_pos' : 0 < s11' * s22' - s12' ^ 2 := by
    rw [hdet_eq]; exact div_pos e.det_pos (pow_pos hγ 3)
  have hs11_pos' : 0 < s11' := by nlinarith [sq_nonneg s12']
  { cx := cx'
    cy := cy'
    s11 := s11'
    s12 := s12'
    s22 := s22'
    hs11 := hs11_pos'
    hdet := hdet_pos' }

lemma boostShapeEllipse_det (e : ShapeEllipse) (ρ : ℝ)
    (heB : e.toSet ⊆ unitDisk2D) (hρ : 0 < ρ) :
    (boostShapeEllipse e ρ heB hρ).det = e.det / (boostGamma ρ e) ^ 3 := by
  have hγne : boostGamma ρ e ≠ 0 := ne_of_gt (boostGamma_pos e ρ heB hρ)
  have hρne : ρ ≠ 0 := ne_of_gt hρ
  set a := (ρ⁻¹ + ρ) / 2
  set b := (ρ⁻¹ - ρ) / 2
  set γ := boostGamma ρ e
  set N00 := e.s11 - e.cx ^ 2
  set N01 := a * (e.s12 - e.cx * e.cy) + b * e.cx
  set N02 := -b * (e.s12 - e.cx * e.cy) - a * e.cx
  set N11 := a ^ 2 * (e.s22 - e.cy ^ 2) + 2 * a * b * e.cy - b ^ 2
  set N12 := -a * b * (e.s22 - e.cy ^ 2) - (a ^ 2 + b ^ 2) * e.cy + a * b
  have hab : a ^ 2 - b ^ 2 = 1 := by dsimp only [a, b]; field_simp [hρne]; ring
  have hγ_eq : γ = (a - b * e.cy) ^ 2 - b ^ 2 * e.s22 := boostGamma_eq_ab e hρne
  dsimp only [boostShapeEllipse, ShapeEllipse.det]
  change (N00 / γ + (-(N02 / γ)) ^ 2) * (N11 / γ + (-(N12 / γ)) ^ 2) -
      (N01 / γ + -(N02 / γ) * -(N12 / γ)) ^ 2 = (e.s11 * e.s22 - e.s12 ^ 2) / γ ^ 3
  have hstep1 :
      (N00 / γ + (-(N02 / γ)) ^ 2) * (N11 / γ + (-(N12 / γ)) ^ 2) -
        (N01 / γ + -(N02 / γ) * -(N12 / γ)) ^ 2 =
      (N00 * N11 * γ + N00 * N12 ^ 2 + N02 ^ 2 * N11 - N01 ^ 2 * γ - 2 * N01 * N02 * N12) / γ ^ 3 := by
    field_simp [hγne]
    ring
  rw [hstep1]
  congr 1
  dsimp only [N00, N01, N02, N11, N12]
  rw [hγ_eq]
  have hpoly := poly_boost_det a b e.s11 e.s12 e.s22 e.cx e.cy
  rwa [hab, one_pow, one_mul] at hpoly

lemma boostShapeEllipse_area (e : ShapeEllipse) (ρ : ℝ)
    (heB : e.toSet ⊆ unitDisk2D) (hρ : 0 < ρ) :
    (boostShapeEllipse e ρ heB hρ).area = e.area / (boostGamma ρ e) ^ ((3 : ℝ) / 2) := by
  unfold ShapeEllipse.area
  rw [boostShapeEllipse_det e ρ heB hρ]
  have hγ : 0 < boostGamma ρ e := boostGamma_pos e ρ heB hρ
  have hd : 0 ≤ e.det := le_of_lt e.det_pos
  rw [Real.sqrt_div hd, mul_div_assoc]
  congr 2
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (boostGamma ρ e) 3, ← Real.rpow_mul (le_of_lt hγ)]
  norm_num

lemma boostShapeEllipse_mStar (e : ShapeEllipse) (ρ : ℝ)
    (heB : e.toSet ⊆ unitDisk2D) (hρ : 0 < ρ) :
    mStarMat (boostShapeEllipse e ρ heB hρ) =
      (boostGamma ρ e)⁻¹ • (boostMat ρ * mStarMat e * (boostMat ρ)ᵀ) := by
  have hγne : boostGamma ρ e ≠ 0 := ne_of_gt (boostGamma_pos e ρ heB hρ)
  have hρne : ρ ≠ 0 := ne_of_gt hρ
  have hγ_eq : boostGamma ρ e = ((ρ⁻¹ + ρ) / 2 - (ρ⁻¹ - ρ) / 2 * e.cy) ^ 2 -
      ((ρ⁻¹ - ρ) / 2) ^ 2 * e.s22 := boostGamma_eq_ab e hρne
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [mStarMat, boostShapeEllipse, boostMat, Matrix.mul_apply,
       Fin.sum_univ_three];
     try field_simp [hγne];
     try (rw [hγ_eq]);
     try field_simp [hρne];
     try ring)

lemma boostShapeEllipse_dualQuartic (e : ShapeEllipse) (ρ : ℝ)
    (heB : e.toSet ⊆ unitDisk2D) (hρ : 0 < ρ) (w : ℝ) :
    dualQuartic (boostShapeEllipse e ρ heB hρ) w =
      ρ⁻¹ ^ 2 * dualQuartic e (ρ * w) / boostGamma ρ e := by
  rw [dualQuartic_eq_quad_mStar, boostShapeEllipse_mStar]
  set G := boostMat ρ
  set v := tangentLineVec w
  have hGv : Gᵀ.mulVec v = ρ⁻¹ • tangentLineVec (ρ * w) := boostMat_tangentLineVec ρ hρ w
  have h1 : dotProduct v (((boostGamma ρ e)⁻¹ • (G * mStarMat e * Gᵀ)).mulVec v) =
      (boostGamma ρ e)⁻¹ * dotProduct (Gᵀ.mulVec v) ((mStarMat e).mulVec (Gᵀ.mulVec v)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [h1, hGv, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  rw [dualQuartic_eq_quad_mStar]
  ring

/-- Primal conic quadratic form `Xᵀ M(e) X * det(e)` for homogeneous vector `X = (x, y, z)`. -/
private def primalQuad (e : ShapeEllipse) (x y z : ℝ) : ℝ :=
  e.s22 * (x - e.cx * z) ^ 2 - 2 * e.s12 * (x - e.cx * z) * (y - e.cy * z) +
    e.s11 * (y - e.cy * z) ^ 2 - e.det * z ^ 2

private lemma primalQuad_le_zero_iff (e : ShapeEllipse) (p : ℝ × ℝ) :
    primalQuad e p.1 p.2 1 ≤ 0 ↔ p ∈ e.toSet := by
  rw [e.mem_toSet_iff]
  unfold primalQuad
  simp only [mul_one, one_pow]
  constructor <;> intro h <;> linarith

/-- Primal conic matrix `M(e) * det(e)` satisfying `primalMat e * mStarMat e = e.det • 1`. -/
private def primalMat (e : ShapeEllipse) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => e.s22
    | 0, 1 => -e.s12
    | 0, 2 => -(e.s22 * e.cx) + e.s12 * e.cy
    | 1, 0 => -e.s12
    | 1, 1 => e.s11
    | 1, 2 => e.s12 * e.cx - e.s11 * e.cy
    | 2, 0 => -(e.s22 * e.cx) + e.s12 * e.cy
    | 2, 1 => e.s12 * e.cx - e.s11 * e.cy
    | 2, 2 => e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2 - e.det

private lemma primalMat_mul_mStar (e : ShapeEllipse) :
    primalMat e * mStarMat e = e.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [primalMat, mStarMat, ShapeEllipse.det, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma mStar_mul_primalMat (e : ShapeEllipse) :
    mStarMat e * primalMat e = e.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [primalMat, mStarMat, ShapeEllipse.det, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma boostMat_mul_inv (ρ : ℝ) (hρ : 0 < ρ) :
    boostMat ρ * boostMat ρ⁻¹ = 1 := by
  have hne : ρ ≠ 0 := ne_of_gt hρ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boostMat, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hne] <;> ring

private lemma boostMat_inv_mul (ρ : ℝ) (hρ : 0 < ρ) :
    boostMat ρ⁻¹ * boostMat ρ = 1 := by
  have hne : ρ ≠ 0 := ne_of_gt hρ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boostMat, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [hne] <;> ring

private lemma boostShapeEllipse_primalMat (e : ShapeEllipse) (ρ : ℝ)
    (heB : e.toSet ⊆ unitDisk2D) (hρ : 0 < ρ) :
    primalMat (boostShapeEllipse e ρ heB hρ) =
      ((boostGamma ρ e)⁻¹ ^ 2) • ((boostMat ρ⁻¹)ᵀ * primalMat e * boostMat ρ⁻¹) := by
  set e' := boostShapeEllipse e ρ heB hρ
  set γ := boostGamma ρ e
  set G := boostMat ρ
  set Gi := boostMat ρ⁻¹
  set P := (γ⁻¹ ^ 2) • (Giᵀ * primalMat e * Gi)
  have hγne : γ ≠ 0 := ne_of_gt (boostGamma_pos e ρ heB hρ)
  have hdet' : e'.det = e.det / γ ^ 3 := boostShapeEllipse_det e ρ heB hρ
  have hdet'_ne : e'.det ≠ 0 := ne_of_gt e'.det_pos
  have hms' : mStarMat e' = γ⁻¹ • (G * mStarMat e * Gᵀ) := boostShapeEllipse_mStar e ρ heB hρ
  have hGiG : Gi * G = 1 := boostMat_inv_mul ρ hρ
  have hGGi : G * Gi = 1 := boostMat_mul_inv ρ hρ
  have hGiGT : Giᵀ * Gᵀ = 1 := by rw [← Matrix.transpose_mul, hGGi, Matrix.transpose_one]
  have hPM : P * mStarMat e' = e'.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [hms']
    dsimp only [P]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hmul : (Giᵀ * primalMat e * Gi) * (G * mStarMat e * Gᵀ) = e.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      calc (Giᵀ * primalMat e * Gi) * (G * mStarMat e * Gᵀ)
          = Giᵀ * (primalMat e * (Gi * G) * mStarMat e) * Gᵀ := by simp only [Matrix.mul_assoc]
        _ = Giᵀ * (primalMat e * mStarMat e) * Gᵀ := by rw [hGiG, Matrix.mul_one]
        _ = Giᵀ * (e.det • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * Gᵀ := by rw [primalMat_mul_mStar]
        _ = e.det • (Giᵀ * Gᵀ) := by simp
        _ = e.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rw [hGiGT]
    rw [hmul, smul_smul, hdet']
    congr 1
    field_simp [hγne]
  have heq_smul : e'.det • primalMat e' = e'.det • P := by
    calc e'.det • primalMat e'
        = primalMat e' * (e'.det • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by simp
      _ = primalMat e' * (mStarMat e' * primalMat e') := by rw [mStar_mul_primalMat]
      _ = (primalMat e' * mStarMat e') * primalMat e' := by rw [Matrix.mul_assoc]
      _ = (P * mStarMat e') * primalMat e' := by rw [primalMat_mul_mStar, hPM]
      _ = P * (mStarMat e' * primalMat e') := by rw [Matrix.mul_assoc]
      _ = P * (e'.det • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by rw [mStar_mul_primalMat]
      _ = e'.det • P := by simp
  have hcancel := congrArg (e'.det⁻¹ • ·) heq_smul
  simpa [smul_smul, inv_mul_cancel₀ hdet'_ne] using hcancel

private lemma primalQuad_eq_dotProduct (e : ShapeEllipse) (x y z : ℝ) :
    primalQuad e x y z = dotProduct ![x, y, z] ((primalMat e).mulVec ![x, y, z]) := by
  simp [primalQuad, primalMat, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

private lemma boostShapeEllipse_primalQuad (e : ShapeEllipse) (ρ : ℝ)
    (heB : e.toSet ⊆ unitDisk2D) (hρ : 0 < ρ) (x' y' : ℝ) :
    let a := (ρ⁻¹ + ρ) / 2
    let b := (ρ⁻¹ - ρ) / 2
    primalQuad (boostShapeEllipse e ρ heB hρ) x' y' 1 =
      primalQuad e x' (a * y' + b) (b * y' + a) / (boostGamma ρ e) ^ 2 := by
  intro a b
  rw [primalQuad_eq_dotProduct, boostShapeEllipse_primalMat e ρ heB hρ]
  set v : Fin 3 → ℝ := ![x', y', 1]
  set Gi := boostMat ρ⁻¹
  have hGiv : Gi.mulVec v = ![x', a * y' + b, b * y' + a] := by
    ext i
    fin_cases i <;>
      (simp [Gi, boostMat, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, inv_inv, a, b];
       try ring)
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    hGiv, ← primalQuad_eq_dotProduct]
  ring

lemma boostShapeEllipse_toSet (e : ShapeEllipse) (ρ : ℝ)
    (heB : e.toSet ⊆ unitDisk2D) (hρ : 0 < ρ) :
    (boostShapeEllipse e ρ heB hρ).toSet = boostPoint ρ '' e.toSet := by
  have hne : ρ ≠ 0 := ne_of_gt hρ
  have hγ : 0 < boostGamma ρ e := boostGamma_pos e ρ heB hρ
  set a := (ρ⁻¹ + ρ) / 2
  set b := (ρ⁻¹ - ρ) / 2
  have hab : a ^ 2 = 1 + b ^ 2 := by
    have : a ^ 2 - b ^ 2 = 1 := by dsimp only [a, b]; field_simp [hne]; ring
    linarith
  ext p'
  constructor
  · intro hp'
    have hq' : primalQuad (boostShapeEllipse e ρ heB hρ) p'.1 p'.2 1 ≤ 0 :=
      (primalQuad_le_zero_iff _ _).mpr hp'
    rw [boostShapeEllipse_primalQuad e ρ heB hρ p'.1 p'.2] at hq'
    have hqY : primalQuad e p'.1 (a * p'.2 + b) (b * p'.2 + a) ≤ 0 := by
      have hpos : 0 < (boostGamma ρ e) ^ 2 := sq_pos_of_pos hγ
      have hmul := mul_nonpos_of_nonpos_of_nonneg hq' (le_of_lt hpos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul
    set lam := b * p'.2 + a
    have hlam_ne : lam ≠ 0 := by
      intro hlam0
      have hq0 : e.s22 * p'.1 ^ 2 - 2 * e.s12 * p'.1 * (a * p'.2 + b) +
          e.s11 * (a * p'.2 + b) ^ 2 ≤ 0 := by
        unfold primalQuad at hqY
        change e.s22 * (p'.1 - e.cx * lam) ^ 2 -
            2 * e.s12 * (p'.1 - e.cx * lam) * (a * p'.2 + b - e.cy * lam) +
            e.s11 * (a * p'.2 + b - e.cy * lam) ^ 2 - e.det * lam ^ 2 ≤ 0 at hqY
        rw [hlam0] at hqY
        simpa using hqY
      have hpos_quad : e.s11 * (e.s22 * p'.1 ^ 2 - 2 * e.s12 * p'.1 * (a * p'.2 + b) +
          e.s11 * (a * p'.2 + b) ^ 2) =
          (e.s11 * (a * p'.2 + b) - e.s12 * p'.1) ^ 2 + e.det * p'.1 ^ 2 := by
        unfold ShapeEllipse.det; ring
      have h1 : p'.1 = 0 := by
        by_contra hp1
        have : 0 < p'.1 ^ 2 := sq_pos_of_ne_zero hp1
        nlinarith [e.hs11, e.det_pos, sq_nonneg (e.s11 * (a * p'.2 + b) - e.s12 * p'.1)]
      have h2 : a * p'.2 + b = 0 := by
        rw [h1] at hq0 hpos_quad
        have : (e.s11 * (a * p'.2 + b)) ^ 2 ≤ 0 := by nlinarith [e.hs11]
        have : e.s11 * (a * p'.2 + b) = 0 := by nlinarith [sq_nonneg (e.s11 * (a * p'.2 + b))]
        exact (mul_eq_zero.mp this).resolve_left (ne_of_gt e.hs11)
      have hcontra : a * lam - b * (a * p'.2 + b) = 1 := by
        dsimp only [lam]; linear_combination hab
      rw [hlam0, h2] at hcontra
      norm_num at hcontra
    set p : ℝ × ℝ := (p'.1 / lam, (a * p'.2 + b) / lam)
    have hp : p ∈ e.toSet := by
      rw [← primalQuad_le_zero_iff]
      have hscale : primalQuad e p.1 p.2 1 =
          primalQuad e p'.1 (a * p'.2 + b) lam / lam ^ 2 := by
        unfold primalQuad
        dsimp only [p]
        field_simp [hlam_ne]
      rw [hscale]
      exact div_nonpos_of_nonpos_of_nonneg hqY (sq_nonneg lam)
    refine ⟨p, hp, ?_⟩
    unfold boostPoint
    change (p.1 / (a - b * p.2), (a * p.2 - b) / (a - b * p.2)) = p'
    have hab1 : a ^ 2 - b ^ 2 = 1 := by linarith [hab]
    have hden_eq : a - b * p.2 = 1 / lam := by
      rw [eq_div_iff hlam_ne]
      dsimp only [p]
      calc (a - b * ((a * p'.2 + b) / lam)) * lam
          = a * lam - b * (a * p'.2 + b) := by rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hlam_ne]
        _ = a ^ 2 - b ^ 2 := by dsimp only [lam]; ring
        _ = 1 := hab1
    have hnum_eq : a * p.2 - b = p'.2 / lam := by
      rw [eq_div_iff hlam_ne]
      dsimp only [p]
      calc (a * ((a * p'.2 + b) / lam) - b) * lam
          = a * (a * p'.2 + b) - b * lam := by rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hlam_ne]
        _ = p'.2 * (a ^ 2 - b ^ 2) := by dsimp only [lam]; ring
        _ = p'.2 := by rw [hab1, mul_one]
    rw [hden_eq, hnum_eq]
    ext
    · dsimp only [p]; simp only [div_div_div_cancel_right₀ hlam_ne, div_one]
    · simp only [div_div_div_cancel_right₀ hlam_ne, div_one]
  · rintro ⟨p, hp, rfl⟩
    rw [← primalQuad_le_zero_iff, boostShapeEllipse_primalQuad e ρ heB hρ]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have hpB : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := heB hp
    have hp2_le : p.2 ≤ 1 := by nlinarith [sq_nonneg p.1]
    have hp2_ge : -1 ≤ p.2 := by nlinarith [sq_nonneg p.1]
    have hden : 0 < a - b * p.2 := by
      have hρinv : 0 < ρ⁻¹ := inv_pos.mpr hρ
      have hid : 2 * (a - b * p.2) = (1 + p.2) * ρ + (1 - p.2) * ρ⁻¹ := by
        dsimp only [a, b]; ring
      by_cases hpm : p.2 = -1
      · rw [hpm] at hid ⊢; linarith
      · have h1 : 0 < (1 + p.2) * ρ := mul_pos (lt_of_le_of_ne (by linarith) (Ne.symm (by intro h; exact hpm (by linarith)))) hρ
        have h2 : 0 ≤ (1 - p.2) * ρ⁻¹ := mul_nonneg (by linarith) (le_of_lt hρinv)
        linarith
    have hden_ne : a - b * p.2 ≠ 0 := ne_of_gt hden
    have hab1 : a ^ 2 - b ^ 2 = 1 := by linarith [hab]
    have hq_p : primalQuad e p.1 p.2 1 ≤ 0 := (primalQuad_le_zero_iff _ _).mpr hp
    have hscale :
        primalQuad e (boostPoint ρ p).1 (a * (boostPoint ρ p).2 + b) (b * (boostPoint ρ p).2 + a) =
          primalQuad e p.1 p.2 1 / (a - b * p.2) ^ 2 := by
      unfold primalQuad boostPoint
      change
        e.s22 * (p.1 / (a - b * p.2) - e.cx * (b * ((a * p.2 - b) / (a - b * p.2)) + a)) ^ 2 -
          2 * e.s12 * (p.1 / (a - b * p.2) - e.cx * (b * ((a * p.2 - b) / (a - b * p.2)) + a)) *
            (a * ((a * p.2 - b) / (a - b * p.2)) + b -
              e.cy * (b * ((a * p.2 - b) / (a - b * p.2)) + a)) +
          e.s11 * (a * ((a * p.2 - b) / (a - b * p.2)) + b -
            e.cy * (b * ((a * p.2 - b) / (a - b * p.2)) + a)) ^ 2 -
          e.det * (b * ((a * p.2 - b) / (a - b * p.2)) + a) ^ 2 =
        (e.s22 * (p.1 - e.cx * 1) ^ 2 - 2 * e.s12 * (p.1 - e.cx * 1) * (p.2 - e.cy * 1) +
          e.s11 * (p.2 - e.cy * 1) ^ 2 - e.det * 1 ^ 2) / (a - b * p.2) ^ 2
      have h1 : a * ((a * p.2 - b) / (a - b * p.2)) + b = p.2 / (a - b * p.2) := by
        rw [eq_div_iff hden_ne]
        calc (a * ((a * p.2 - b) / (a - b * p.2)) + b) * (a - b * p.2)
            = a * (a * p.2 - b) + b * (a - b * p.2) := by
                rw [add_mul, mul_assoc, div_mul_cancel₀ _ hden_ne]
          _ = p.2 * (a ^ 2 - b ^ 2) := by ring
          _ = p.2 := by rw [hab1, mul_one]
      have h2 : b * ((a * p.2 - b) / (a - b * p.2)) + a = 1 / (a - b * p.2) := by
        rw [eq_div_iff hden_ne]
        calc (b * ((a * p.2 - b) / (a - b * p.2)) + a) * (a - b * p.2)
            = b * (a * p.2 - b) + a * (a - b * p.2) := by
                rw [add_mul, mul_assoc, div_mul_cancel₀ _ hden_ne]
          _ = a ^ 2 - b ^ 2 := by ring
          _ = 1 := hab1
      rw [h1, h2]
      field_simp [hden_ne]
    rw [hscale]
    exact div_nonpos_of_nonpos_of_nonneg hq_p (sq_nonneg _)

/-! ### Main Proved Theorems for `C06`, `C07`, `C08` -/

/-- Proved `C06` (`EllipseOrders.Paper.lem_2_1_dual_quartic_core`). -/
theorem lem_2_1_dual_quartic_core_proved :
    (∀ (e : ShapeEllipse), e.toSet ⊆ unitDisk2D → ∀ w : ℝ,
      dualQuartic e w =
        (1 + w ^ 2) ^ 2 * (1 - e.supportFn (uStereo w)) *
          (1 + e.supportFn (-(uStereo w).1, -(uStereo w).2)) ∧
      0 ≤ dualQuartic e w ∧
      (dualQuartic e w = 0 ↔ 1 - e.supportFn (uStereo w) = 0) ∧
      dualQuartic e w / (2 * (1 + w ^ 2) ^ 2) ≤ 1 - e.supportFn (uStereo w) ∧
      dualQuartic e w =
        dualCoeff0 e + dualCoeff1 e * w + dualCoeff2 e * w ^ 2 +
          dualCoeff3 e * w ^ 3 + dualCoeff4 e * w ^ 4) ∧
    (∀ (e₁ e₂ : ShapeEllipse) (η : ℝ),
      0 ≤ η → η ≤ (1 / 20 : ℝ) →
      e₁.toSet ⊆ unitDisk2D → e₂.toSet ⊆ unitDisk2D →
      e₁.nearDisk η → e₂.nearDisk η →
      (∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 →
        2 - η ≤ 1 + e₁.supportFn (-u.1, -u.2) ∧ 1 + e₁.supportFn (-u.1, -u.2) ≤ 2) ∧
      (e₁.toSet ⊆ e₂.toSet → ∀ w : ℝ, (1 - 3 * η) * dualQuartic e₂ w ≤ dualQuartic e₁ w)) ∧
    (∀ (A0 A1 A2 A3 A4 : ℝ),
      (∀ w : ℝ, 0 ≤ A0 + A1 * w + A2 * w ^ 2 + A3 * w ^ 3 + A4 * w ^ 4) →
      let Γ := max 0 A2 + 2 * Real.sqrt (A0 * A4)
      0 ≤ A0 ∧ 0 ≤ A4 ∧
      -2 * Real.sqrt (A0 * A4) ≤ A2 ∧
      |A1| ≤ 7 * Real.sqrt (A0 * Γ) ∧
      |A3| ≤ 8 * Real.sqrt (A4 * Γ)) ∧
    (∀ ρ : ℝ, 0 < ρ →
      (boostMat ρ)ᵀ * (lorentzJ : Matrix (Fin 3) (Fin 3) ℝ) * boostMat ρ = lorentzJ ∧
      ∀ w : ℝ, (boostMat ρ)ᵀ.mulVec (tangentLineVec w) = ρ⁻¹ • tangentLineVec (ρ * w)) ∧
    (∀ c : ℝ,
      (shearMat c)ᵀ * (lorentzJ : Matrix (Fin 3) (Fin 3) ℝ) * shearMat c = lorentzJ ∧
      ∀ w : ℝ, (shearMat c)ᵀ.mulVec (tangentLineVec w) = tangentLineVec (w + c)) ∧
    (∀ (e : ShapeEllipse) (ρ : ℝ), e.toSet ⊆ unitDisk2D → 0 < ρ →
      0 < boostGamma ρ e ∧
      ∃ e' : ShapeEllipse,
        e'.toSet = boostPoint ρ '' e.toSet ∧
        e'.toSet ⊆ unitDisk2D ∧
        (∀ w : ℝ, dualQuartic e' w = ρ⁻¹ ^ 2 * dualQuartic e (ρ * w) / boostGamma ρ e) ∧
        e'.area = e.area / (boostGamma ρ e) ^ ((3 : ℝ) / 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1
    intro e heB w
    set u := uStereo w
    have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := uStereo_unit w
    have hneg : (-u.1, -u.2).1 ^ 2 + (-u.1, -u.2).2 ^ 2 = 1 := by simp only; linarith
    have hfac : dualQuartic e w =
        (1 + w ^ 2) ^ 2 * (1 - e.supportFn u) * (1 + e.supportFn (-u.1, -u.2)) := by
      unfold dualQuartic
      dsimp only [u]
      rw [e.supportFn_neg]
      unfold ShapeEllipse.supportFn
      have hsq := e.halfWidth_sq (uStereo w)
      nlinarith
    have h1 : 0 ≤ 1 - e.supportFn u := by
      linarith [e.supportFn_le_one_of_subset_unitDisk heB hu]
    have hD_pos : 0 < 1 + e.supportFn (-u.1, -u.2) := by
      linarith [e.neg_one_lt_supportFn_of_subset_unitDisk heB hneg]
    have hD_le : 1 + e.supportFn (-u.1, -u.2) ≤ 2 := by
      linarith [e.supportFn_le_one_of_subset_unitDisk heB hneg]
    have hw2_pos : 0 < (1 + w ^ 2) ^ 2 := by positivity
    refine ⟨hfac, ?_, ?_, ?_, dualQuartic_eq_poly e w⟩
    · rw [hfac]
      exact mul_nonneg (mul_nonneg (le_of_lt hw2_pos) h1) (le_of_lt hD_pos)
    · rw [hfac]
      constructor
      · intro h0
        have h12 : (1 + w ^ 2) ^ 2 * (1 - e.supportFn u) = 0 :=
          (mul_eq_zero.mp h0).resolve_right (ne_of_gt hD_pos)
        exact (mul_eq_zero.mp h12).resolve_left (ne_of_gt hw2_pos)
      · intro h0
        rw [h0, mul_zero, zero_mul]
    · rw [hfac, div_le_iff₀ (by positivity)]
      have hnn : 0 ≤ (1 + w ^ 2) ^ 2 * (1 - e.supportFn u) := mul_nonneg (le_of_lt hw2_pos) h1
      nlinarith
  · -- Part 2
    intro e₁ e₂ η hη0 _hη h1B h2B hn1 _hn2
    have hD1 : ∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 →
        2 - η ≤ 1 + e₁.supportFn (-u.1, -u.2) ∧ 1 + e₁.supportFn (-u.1, -u.2) ≤ 2 := by
      intro u hu
      have hneg : (-u.1, -u.2).1 ^ 2 + (-u.1, -u.2).2 ^ 2 = 1 := by simp only; linarith
      constructor
      · linarith [e₁.supportFn_ge_one_sub_of_nearDisk hn1 hneg]
      · linarith [e₁.supportFn_le_one_of_subset_unitDisk h1B hneg]
    refine ⟨hD1, ?_⟩
    intro h12 w
    set u := uStereo w
    have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := uStereo_unit w
    have hneg : (-u.1, -u.2).1 ^ 2 + (-u.1, -u.2).2 ^ 2 = 1 := by simp only; linarith
    have hfac1 : dualQuartic e₁ w =
        (1 + w ^ 2) ^ 2 * (1 - e₁.supportFn u) * (1 + e₁.supportFn (-u.1, -u.2)) := by
      unfold dualQuartic; dsimp only [u]; rw [e₁.supportFn_neg]; unfold ShapeEllipse.supportFn
      nlinarith [e₁.halfWidth_sq (uStereo w)]
    have hfac2 : dualQuartic e₂ w =
        (1 + w ^ 2) ^ 2 * (1 - e₂.supportFn u) * (1 + e₂.supportFn (-u.1, -u.2)) := by
      unfold dualQuartic; dsimp only [u]; rw [e₂.supportFn_neg]; unfold ShapeEllipse.supportFn
      nlinarith [e₂.halfWidth_sq (uStereo w)]
    rw [hfac1, hfac2]
    have h12u : e₁.supportFn u ≤ e₂.supportFn u := ShapeEllipse.supportFn_mono h12 u
    have h2u : 0 ≤ 1 - e₂.supportFn u := by
      linarith [e₂.supportFn_le_one_of_subset_unitDisk h2B hu]
    have hD1_ge : 2 - η ≤ 1 + e₁.supportFn (-u.1, -u.2) := (hD1 u hu).1
    have hD2_le : 1 + e₂.supportFn (-u.1, -u.2) ≤ 2 := by
      linarith [e₂.supportFn_le_one_of_subset_unitDisk h2B hneg]
    have hD2_pos : 0 ≤ 1 + e₂.supportFn (-u.1, -u.2) := by
      linarith [e₂.neg_one_lt_supportFn_of_subset_unitDisk h2B hneg]
    have hw2 : 0 ≤ (1 + w ^ 2) ^ 2 := sq_nonneg _
    have hcoeff : (1 - 3 * η) * (1 + e₂.supportFn (-u.1, -u.2)) ≤ 1 + e₁.supportFn (-u.1, -u.2) := by
      nlinarith
    have hstep1 : (1 - 3 * η) * ((1 + w ^ 2) ^ 2 * (1 - e₂.supportFn u) *
        (1 + e₂.supportFn (-u.1, -u.2))) ≤
        (1 + w ^ 2) ^ 2 * (1 - e₂.supportFn u) * (1 + e₁.supportFn (-u.1, -u.2)) := by
      have hnn : 0 ≤ (1 + w ^ 2) ^ 2 * (1 - e₂.supportFn u) := mul_nonneg hw2 h2u
      nlinarith
    have hstep2 : (1 + w ^ 2) ^ 2 * (1 - e₂.supportFn u) * (1 + e₁.supportFn (-u.1, -u.2)) ≤
        (1 + w ^ 2) ^ 2 * (1 - e₁.supportFn u) * (1 + e₁.supportFn (-u.1, -u.2)) := by
      have hnn : 0 ≤ (1 + w ^ 2) ^ 2 * (1 + e₁.supportFn (-u.1, -u.2)) :=
        mul_nonneg hw2 (by linarith)
      nlinarith
    linarith
  · -- Part 3
    intro A0 A1 A2 A3 A4 hP
    exact quartic_nonneg_bounds hP
  · -- Part 4
    intro ρ hρ
    exact ⟨boostMat_lorentz ρ hρ, boostMat_tangentLineVec ρ hρ⟩
  · -- Part 5
    intro c
    exact ⟨shearMat_lorentz c, shearMat_tangentLineVec c⟩
  · -- Part 6
    intro e ρ heB hρ
    refine ⟨boostGamma_pos e ρ heB hρ, boostShapeEllipse e ρ heB hρ,
      boostShapeEllipse_toSet e ρ heB hρ, ?_,
      boostShapeEllipse_dualQuartic e ρ heB hρ,
      boostShapeEllipse_area e ρ heB hρ⟩
    rw [boostShapeEllipse_toSet e ρ heB hρ]
    rintro _ ⟨p, hp, rfl⟩
    exact boostPoint_unitDisk hρ (heB hp)

/-- General one-way projective support-difference lower bound for any `ρ > 0`. -/
private lemma support_diff_lower_general
    (e₁ e₂ e₁' e₂' : ShapeEllipse) (ρ : ℝ) (hρ0 : 0 < ρ)
    (h12 : e₁.toSet ⊆ e₂.toSet) (h2B : e₂.toSet ⊆ unitDisk2D)
    (he₁' : e₁'.toSet = boostPoint ρ '' e₁.toSet)
    (he₂' : e₂'.toSet = boostPoint ρ '' e₂.toSet) :
    let α := (ρ⁻¹ + ρ) / 2
    let β := (ρ⁻¹ - ρ) / 2
    ∀ (u p₁ : ℝ × ℝ),
      u.1 ^ 2 + u.2 ^ 2 = 1 →
      p₁ ∈ e₁.toSet → u.1 * p₁.1 + u.2 * p₁.2 = e₁.supportFn u →
      let h₂ := e₂.supportFn u
      let n2 := (u.1, α * u.2 - β * h₂)
      let norm2 := Real.sqrt (n2.1 ^ 2 + n2.2 ^ 2)
      0 < norm2 ∧ 0 < α - β * p₁.2 ∧
      norm2 * (α - β * p₁.2) *
        (e₂'.supportFn (n2.1 / norm2, n2.2 / norm2) - e₁'.supportFn (n2.1 / norm2, n2.2 / norm2)) ≤
        e₂.supportFn u - e₁.supportFn u := by
  intro α β u p₁ hu hp₁ hp₁_eq h₂ n2 norm2
  have hρne : ρ ≠ 0 := ne_of_gt hρ0
  have hab : α ^ 2 = 1 + β ^ 2 := by
    have : α ^ 2 - β ^ 2 = 1 := by dsimp only [α, β]; field_simp [hρne]; ring
    linarith
  have hα_sub_β : α - β = ρ := by dsimp only [α, β]; ring
  have hα_add_β : α + β = ρ⁻¹ := by dsimp only [α, β]; ring
  have hρinv : 0 < ρ⁻¹ := inv_pos.mpr hρ0
  have hden_pos : ∀ p : ℝ × ℝ, p ∈ unitDisk2D → 0 < α - β * p.2 := by
    intro p hp
    have hpB : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp
    have hp2_le : p.2 ≤ 1 := by nlinarith [sq_nonneg p.1]
    have hp2_ge : -1 ≤ p.2 := by nlinarith [sq_nonneg p.1]
    nlinarith
  have hp1_den : 0 < α - β * p₁.2 := hden_pos p₁ (h2B (h12 hp₁))
  have hh2_le : h₂ ≤ 1 := e₂.supportFn_le_one_of_subset_unitDisk h2B hu
  have hh2_gt : -1 < h₂ := e₂.neg_one_lt_supportFn_of_subset_unitDisk h2B hu
  have hn2_pos : 0 < n2.1 ^ 2 + n2.2 ^ 2 := by
    by_cases hu1 : u.1 = 0
    · have hu2 : u.2 = 1 ∨ u.2 = -1 := by
        have : u.2 ^ 2 = 1 := by rw [hu1] at hu; linarith
        exact sq_eq_one_iff.mp this
      rcases hu2 with hu2 | hu2
      · have hpos : 0 < α * u.2 - β * h₂ := by rw [hu2]; nlinarith
        dsimp only [n2]; positivity
      · have hneg : α * u.2 - β * h₂ < 0 := by rw [hu2]; nlinarith
        dsimp only [n2]
        have : 0 < (α * u.2 - β * h₂) ^ 2 := sq_pos_of_neg hneg
        nlinarith [sq_nonneg u.1]
    · dsimp only [n2]
      have : 0 < u.1 ^ 2 := sq_pos_of_ne_zero hu1
      nlinarith [sq_nonneg (α * u.2 - β * h₂)]
  have hnorm2 : 0 < norm2 := Real.sqrt_pos.mpr hn2_pos
  have hkey : ∀ x ∈ unitDisk2D,
      n2.1 * (boostPoint ρ x).1 + n2.2 * (boostPoint ρ x).2 - (α * h₂ - β * u.2) =
        (u.1 * x.1 + u.2 * x.2 - h₂) / (α - β * x.2) := by
    intro x hx
    have hxd : α - β * x.2 ≠ 0 := ne_of_gt (hden_pos x hx)
    have hab1 : α ^ 2 - β ^ 2 = 1 := by linarith [hab]
    dsimp only [n2, boostPoint]
    change u.1 * (x.1 / (α - β * x.2)) + (α * u.2 - β * h₂) * ((α * x.2 - β) / (α - β * x.2)) -
        (α * h₂ - β * u.2) = (u.1 * x.1 + u.2 * x.2 - h₂) / (α - β * x.2)
    rw [eq_div_iff hxd]
    calc (u.1 * (x.1 / (α - β * x.2)) + (α * u.2 - β * h₂) * ((α * x.2 - β) / (α - β * x.2)) -
            (α * h₂ - β * u.2)) * (α - β * x.2)
        = u.1 * x.1 + (α * u.2 - β * h₂) * (α * x.2 - β) - (α * h₂ - β * u.2) * (α - β * x.2) := by
            rw [sub_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hxd, mul_assoc, div_mul_cancel₀ _ hxd]
      _ = u.1 * x.1 + (α ^ 2 - β ^ 2) * (u.2 * x.2 - h₂) := by ring
      _ = u.1 * x.1 + u.2 * x.2 - h₂ := by rw [hab1]; ring
  set u2' : ℝ × ℝ := (n2.1 / norm2, n2.2 / norm2)
  have hu2'_unit : u2'.1 ^ 2 + u2'.2 ^ 2 = 1 := by
    dsimp only [u2']
    have hsq : norm2 ^ 2 = n2.1 ^ 2 + n2.2 ^ 2 := Real.sq_sqrt (le_of_lt hn2_pos)
    have hne : norm2 ≠ 0 := ne_of_gt hnorm2
    field_simp [hne]
    linarith
  have he2'_le : e₂'.supportFn u2' ≤ (α * h₂ - β * u.2) / norm2 := by
    have hune : u2'.1 ^ 2 + u2'.2 ^ 2 ≠ 0 := by rw [hu2'_unit]; norm_num
    obtain ⟨q', hq', hq'_eq⟩ := e₂'.exists_support_point hune
    rw [he₂'] at hq'
    obtain ⟨q, hq, rfl⟩ := hq'
    rw [← hq'_eq]
    have hq_dot : u.1 * q.1 + u.2 * q.2 ≤ h₂ := e₂.dot_le_supportFn hq u
    have hq_key := hkey q (h2B hq)
    have hq_den : 0 < α - β * q.2 := hden_pos q (h2B hq)
    have hle : n2.1 * (boostPoint ρ q).1 + n2.2 * (boostPoint ρ q).2 ≤ α * h₂ - β * u.2 := by
      have : (u.1 * q.1 + u.2 * q.2 - h₂) / (α - β * q.2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hq_den)
      linarith
    dsimp only [u2']
    rw [show n2.1 / norm2 * (boostPoint ρ q).1 + n2.2 / norm2 * (boostPoint ρ q).2 =
      (n2.1 * (boostPoint ρ q).1 + n2.2 * (boostPoint ρ q).2) / norm2 by ring]
    exact div_le_div_of_nonneg_right hle (le_of_lt hnorm2)
  have he1'_ge :
      (α * h₂ - β * u.2) / norm2 - (h₂ - e₁.supportFn u) / (norm2 * (α - β * p₁.2)) ≤
        e₁'.supportFn u2' := by
    have hp1' : boostPoint ρ p₁ ∈ e₁'.toSet := by
      rw [he₁']; exact ⟨p₁, hp₁, rfl⟩
    have hdot := e₁'.dot_le_supportFn hp1' u2'
    have hp1_key := hkey p₁ (h2B (h12 hp₁))
    rw [hp₁_eq] at hp1_key
    have hne1 : norm2 ≠ 0 := ne_of_gt hnorm2
    have hne2 : α - β * p₁.2 ≠ 0 := ne_of_gt hp1_den
    have heq :
        u2'.1 * (boostPoint ρ p₁).1 + u2'.2 * (boostPoint ρ p₁).2 =
          (α * h₂ - β * u.2) / norm2 - (h₂ - e₁.supportFn u) / (norm2 * (α - β * p₁.2)) := by
      dsimp only [u2']
      have : n2.1 * (boostPoint ρ p₁).1 + n2.2 * (boostPoint ρ p₁).2 =
          (α * h₂ - β * u.2) + (e₁.supportFn u - h₂) / (α - β * p₁.2) := by linarith
      calc n2.1 / norm2 * (boostPoint ρ p₁).1 + n2.2 / norm2 * (boostPoint ρ p₁).2
          = (n2.1 * (boostPoint ρ p₁).1 + n2.2 * (boostPoint ρ p₁).2) / norm2 := by ring
        _ = ((α * h₂ - β * u.2) + (e₁.supportFn u - h₂) / (α - β * p₁.2)) / norm2 := by rw [this]
        _ = (α * h₂ - β * u.2) / norm2 - (h₂ - e₁.supportFn u) / (norm2 * (α - β * p₁.2)) := by
            field_simp [hne1, hne2]; ring
    linarith
  refine ⟨hnorm2, hp1_den, ?_⟩
  have hdiff : e₂'.supportFn u2' - e₁'.supportFn u2' ≤
      (h₂ - e₁.supportFn u) / (norm2 * (α - β * p₁.2)) := by linarith
  have hprod_pos : 0 < norm2 * (α - β * p₁.2) := mul_pos hnorm2 hp1_den
  have hmul := (le_div_iff₀ hprod_pos).mp hdiff
  dsimp only [h₂, u2'] at hmul
  linarith

/-- Proved `C07` (`EllipseOrders.Paper.lem_2_1_support_diff_bounds`). -/
theorem lem_2_1_support_diff_bounds_proved
    (e₁ e₂ e₁' e₂' : ShapeEllipse) (ρ : ℝ)
    (hρ0 : 0 < ρ) (_hρ1 : ρ < 1)
    (h12 : e₁.toSet ⊆ e₂.toSet) (h2B : e₂.toSet ⊆ unitDisk2D)
    (he₁' : e₁'.toSet = boostPoint ρ '' e₁.toSet)
    (he₂' : e₂'.toSet = boostPoint ρ '' e₂.toSet) :
    let α := (ρ⁻¹ + ρ) / 2
    let β := (ρ⁻¹ - ρ) / 2
    (∀ (u p₁ : ℝ × ℝ),
      u.1 ^ 2 + u.2 ^ 2 = 1 →
      p₁ ∈ e₁.toSet → u.1 * p₁.1 + u.2 * p₁.2 = e₁.supportFn u →
      let h₂ := e₂.supportFn u
      let n2 := (u.1, α * u.2 - β * h₂)
      let norm2 := Real.sqrt (n2.1 ^ 2 + n2.2 ^ 2)
      0 < norm2 ∧ 0 < α - β * p₁.2 ∧
      norm2 * (α - β * p₁.2) *
        (e₂'.supportFn (n2.1 / norm2, n2.2 / norm2) - e₁'.supportFn (n2.1 / norm2, n2.2 / norm2)) ≤
        e₂.supportFn u - e₁.supportFn u) ∧
    (∀ (u' p₁' : ℝ × ℝ),
      u'.1 ^ 2 + u'.2 ^ 2 = 1 →
      p₁' ∈ e₁'.toSet → u'.1 * p₁'.1 + u'.2 * p₁'.2 = e₁'.supportFn u' →
      let h₂' := e₂'.supportFn u'
      let n2 := (u'.1, α * u'.2 + β * h₂')
      let norm2 := Real.sqrt (n2.1 ^ 2 + n2.2 ^ 2)
      0 < norm2 ∧ 0 < α + β * p₁'.2 ∧
      e₂.supportFn (n2.1 / norm2, n2.2 / norm2) - e₁.supportFn (n2.1 / norm2, n2.2 / norm2) ≤
        (e₂'.supportFn u' - e₁'.supportFn u') / (norm2 * (α + β * p₁'.2))) := by
  refine ⟨support_diff_lower_general e₁ e₂ e₁' e₂' ρ hρ0 h12 h2B he₁' he₂', ?_⟩
  have h12' : e₁'.toSet ⊆ e₂'.toSet := by
    rw [he₁', he₂']; exact Set.image_mono h12
  have h2B' : e₂'.toSet ⊆ unitDisk2D := by
    rw [he₂']; rintro _ ⟨p, hp, rfl⟩; exact boostPoint_unitDisk hρ0 (h2B hp)
  have he₁_inv : e₁.toSet = boostPoint ρ⁻¹ '' e₁'.toSet := by
    rw [he₁']
    ext p
    constructor
    · intro hp
      exact ⟨boostPoint ρ p, ⟨p, hp, rfl⟩, boostPoint_inv_cancel hρ0 (h2B (h12 hp))⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      rwa [boostPoint_inv_cancel hρ0 (h2B (h12 hq))]
  have he₂_inv : e₂.toSet = boostPoint ρ⁻¹ '' e₂'.toSet := by
    rw [he₂']
    ext p
    constructor
    · intro hp
      exact ⟨boostPoint ρ p, ⟨p, hp, rfl⟩, boostPoint_inv_cancel hρ0 (h2B hp)⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      rwa [boostPoint_inv_cancel hρ0 (h2B hq)]
  have hrev := support_diff_lower_general e₁' e₂' e₁ e₂ ρ⁻¹ (inv_pos.mpr hρ0) h12' h2B'
    he₁_inv he₂_inv
  intro u' p₁' hu' hp₁' hp₁'_eq
  have hres := hrev u' p₁' hu' hp₁' hp₁'_eq
  have hα : (ρ⁻¹⁻¹ + ρ⁻¹) / 2 = (ρ⁻¹ + ρ) / 2 := by rw [inv_inv]; ring
  have hβ : (ρ⁻¹⁻¹ - ρ⁻¹) / 2 = -((ρ⁻¹ - ρ) / 2) := by rw [inv_inv]; ring
  dsimp only at hres ⊢
  rw [hα, hβ] at hres
  have h1 : (ρ⁻¹ + ρ) / 2 * u'.2 - -((ρ⁻¹ - ρ) / 2) * e₂'.supportFn u' =
      (ρ⁻¹ + ρ) / 2 * u'.2 + (ρ⁻¹ - ρ) / 2 * e₂'.supportFn u' := by ring
  have h2 : (ρ⁻¹ + ρ) / 2 - -((ρ⁻¹ - ρ) / 2) * p₁'.2 =
      (ρ⁻¹ + ρ) / 2 + (ρ⁻¹ - ρ) / 2 * p₁'.2 := by ring
  rw [h1, h2] at hres
  obtain ⟨hnorm, hden, hle⟩ := hres
  refine ⟨hnorm, hden, ?_⟩
  rw [le_div_iff₀ (mul_pos hnorm hden)]
  linarith

/-- Explicit intermediate product `J_null * Q_null⁻¹ * J_null` for Lemma 2.2. -/
private def nullJQJ {K : Type*} [Field K] (Rq b c : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 2 => -2
    | 1, 1 => Rq
    | 1, 2 => -(b * Rq)
    | 2, 0 => -2
    | 2, 1 => -(b * Rq)
    | 2, 2 => b ^ 2 * Rq - c
    | _, _ => 0

private lemma nullJ_mul_nullQInv_mul_nullJ {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (Rq b c : K) :
    (nullJ : Matrix (Fin 3) (Fin 3) K) * nullQInv Rq b c * nullJ = nullJQJ Rq b c := by
  have h4 : (4 : K) ≠ 0 := by
    intro h
    have h22 : (2 : K) * 2 = 4 := by norm_num
    rw [← h22] at h
    exact h2 (mul_self_eq_zero.mp h)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nullJ, nullQInv, nullJQJ, Matrix.mul_apply, Fin.sum_univ_three] <;>
    (field_simp [h2, h4]; try ring)

/-- Proved `C08` (`EllipseOrders.Paper.lem_2_2_curvature_inversion`). -/
theorem lem_2_2_curvature_inversion_proved :
    (∀ r : ℝ, 0 ≤ r → r < 1 →
      (poleBoostMat r)ᵀ * (lorentzJ : Matrix (Fin 3) (Fin 3) ℝ) * poleBoostMat r = lorentzJ) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ (Rq b c lam mu : K),
      Rq ≠ 0 → lam ≠ 0 →
      nullQ Rq b c * nullQInv Rq b c = 1 ∧
      (nullUpper lam mu)ᵀ * (nullJ : Matrix (Fin 3) (Fin 3) K) * nullUpper lam mu = nullJ ∧
      let P := (nullUpper lam mu)ᵀ * ((nullJ : Matrix (Fin 3) (Fin 3) K) * nullQInv Rq b c * nullJ) *
        nullUpper lam mu
      P 0 0 = 0 ∧ P 0 1 = 0 ∧ P 1 0 = 0 ∧ P 0 2 = -2 ∧ P 2 0 = -2 ∧ P 1 1 = Rq) := by
  constructor
  · intro r hr0 hr1
    have hpos : 0 < 1 - r ^ 2 := by nlinarith
    have hs_pos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr hpos
    have hs_ne : Real.sqrt (1 - r ^ 2) ≠ 0 := ne_of_gt hs_pos
    have hs_sq : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [poleBoostMat, lorentzJ, Matrix.mul_apply, Fin.sum_univ_three] <;>
      (try field_simp [hs_ne]; try nlinarith [hs_sq])
  · intro K _ h2 Rq b c lam mu hRq hlam
    have h4 : (4 : K) ≠ 0 := by
      intro h
      have h22 : (2 : K) * 2 = 4 := by norm_num
      rw [← h22] at h
      exact h2 (mul_self_eq_zero.mp h)
    have hJQJ := nullJ_mul_nullQInv_mul_nullJ h2 Rq b c
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [nullQ, nullQInv, Matrix.mul_apply, Fin.sum_univ_three] <;>
        field_simp [h2, h4, hRq] <;> ring
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [nullUpper, nullJ, Matrix.mul_apply, Fin.sum_univ_three] <;>
        field_simp [h2, h4, hlam] <;> ring
    · rw [hJQJ]
      simp [nullUpper, nullJQJ, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [hJQJ]
      simp [nullUpper, nullJQJ, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [hJQJ]
      simp [nullUpper, nullJQJ, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [hJQJ]
      simp [nullUpper, nullJQJ, Matrix.mul_apply, Fin.sum_univ_three]
      field_simp [hlam]
    · rw [hJQJ]
      simp [nullUpper, nullJQJ, Matrix.mul_apply, Fin.sum_univ_three]
      field_simp [hlam]
    · rw [hJQJ]
      simp [nullUpper, nullJQJ, Matrix.mul_apply, Fin.sum_univ_three]

end EllipseOrders.Proofs.DualQuartic
