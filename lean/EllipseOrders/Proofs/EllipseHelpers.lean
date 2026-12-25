module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Defs.Core
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Elementary Geometry of `ShapeEllipse`

Reusable pure-`ℝ` helpers for `ShapeEllipse`:
- Positivity of `det`, `s22`, quadratic forms, `halfWidth`, `aMin`, `aMax`, `area`.
- Exact algebraic Cauchy--Schwarz identity characterizing `p ∈ e.toSet` and
  `e₁.toSet ⊆ e₂.toSet ↔ ∀ u, e₁.supportFn u ≤ e₂.supportFn u`.
- Exact semi-axis bounds `aMin ≤ halfWidth u ≤ aMax`, explicit eigenvectors,
  and inclusion monotonicity of `halfWidth`, `aMin`, `aMax`, `area`.
- Exact conversion between `IsPlanarEllipse` and `ShapeEllipse`.
- Affine image `affineMap`, north-pole-preserving upper-triangular normalization `e ↦ B²`,
  rotation `rotateEllipse`, and polar dual `bipolar` / `polarDual` for ellipses containing `0`.
-/

namespace EllipseOrders

/-- The unit disk `B²_ℝ` as a `ShapeEllipse`. -/
def unitDiskEllipse : ShapeEllipse where
  cx := 0
  cy := 0
  s11 := 1
  s12 := 0
  s22 := 1
  hs11 := by norm_num
  hdet := by norm_num

lemma unitDiskEllipse_toSet : unitDiskEllipse.toSet = unitDisk2D := by
  ext p
  simp [unitDiskEllipse, ShapeEllipse.toSet, ShapeEllipse.det, ellipseSet, unitDisk2D]

lemma unitDiskEllipse_supportFn (u : ℝ × ℝ) (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    unitDiskEllipse.supportFn u = 1 := by
  simp [unitDiskEllipse, ShapeEllipse.supportFn, ShapeEllipse.halfWidth, hu]

lemma unitDiskEllipse_nearDisk (η : ℝ) (hη : 0 ≤ η) : unitDiskEllipse.nearDisk η := by
  intro θ
  have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  rw [unitDiskEllipse_supportFn (Real.cos θ, Real.sin θ) h1]
  simpa using hη

lemma ShapeEllipse.det_pos (e : ShapeEllipse) : 0 < e.det := e.hdet

lemma ShapeEllipse.s22_pos (e : ShapeEllipse) : 0 < e.s22 := by
  have h1 : 0 < e.s11 * e.s22 - e.s12 ^ 2 := e.hdet
  have h2 : 0 ≤ e.s12 ^ 2 := sq_nonneg _
  have h3 : 0 < e.s11 * e.s22 := by linarith
  nlinarith [e.hs11]

lemma ShapeEllipse.quadForm_nonneg (e : ShapeEllipse) (u : ℝ × ℝ) :
    0 ≤ e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2 := by
  have hs11 : 0 < e.s11 := e.hs11
  have hdet : 0 < e.det := e.hdet
  have hid : e.s11 * (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2) =
      (e.s11 * u.1 + e.s12 * u.2) ^ 2 + e.det * u.2 ^ 2 := by
    dsimp [ShapeEllipse.det]; ring
  nlinarith [sq_nonneg (e.s11 * u.1 + e.s12 * u.2), sq_nonneg u.2]

lemma ShapeEllipse.quadForm_pos (e : ShapeEllipse) {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 ≠ 0) :
    0 < e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2 := by
  have hs11 : 0 < e.s11 := e.hs11
  have hdet : 0 < e.det := e.hdet
  have hid : e.s11 * (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2) =
      (e.s11 * u.1 + e.s12 * u.2) ^ 2 + e.det * u.2 ^ 2 := by
    dsimp [ShapeEllipse.det]; ring
  by_cases hu2 : u.2 = 0
  · have hu1 : u.1 ≠ 0 := by
      intro h; apply hu; simp [h, hu2]
    have hsq1 : 0 < u.1 ^ 2 := sq_pos_of_ne_zero hu1
    have hmul : 0 < e.s11 * u.1 ^ 2 := mul_pos hs11 hsq1
    rw [hu2]; linarith
  · have hsq2 : 0 < u.2 ^ 2 := sq_pos_of_ne_zero hu2
    have hmul : 0 < e.det * u.2 ^ 2 := mul_pos hdet hsq2
    nlinarith [sq_nonneg (e.s11 * u.1 + e.s12 * u.2)]

lemma ShapeEllipse.halfWidth_pos (e : ShapeEllipse) {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 ≠ 0) :
    0 < e.halfWidth u :=
  Real.sqrt_pos.mpr (e.quadForm_pos hu)

lemma ShapeEllipse.halfWidth_neg (e : ShapeEllipse) (u : ℝ × ℝ) :
    e.halfWidth (-u.1, -u.2) = e.halfWidth u := by
  dsimp [ShapeEllipse.halfWidth]; congr 1; ring

lemma ShapeEllipse.halfWidth_smul (e : ShapeEllipse) {t : ℝ} (ht : 0 ≤ t) (u : ℝ × ℝ) :
    e.halfWidth (t * u.1, t * u.2) = t * e.halfWidth u := by
  dsimp [ShapeEllipse.halfWidth]
  have hid : e.s11 * (t * u.1) ^ 2 + 2 * e.s12 * (t * u.1) * (t * u.2) + e.s22 * (t * u.2) ^ 2 =
      t ^ 2 * (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2) := by ring
  rw [hid, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

lemma ShapeEllipse.supportFn_smul (e : ShapeEllipse) {t : ℝ} (ht : 0 ≤ t) (u : ℝ × ℝ) :
    e.supportFn (t * u.1, t * u.2) = t * e.supportFn u := by
  dsimp [ShapeEllipse.supportFn]
  rw [e.halfWidth_smul ht]
  ring

lemma ShapeEllipse.halfWidth_eq_avg (e : ShapeEllipse) (u : ℝ × ℝ) :
    e.halfWidth u = (e.supportFn u + e.supportFn (-u.1, -u.2)) / 2 := by
  dsimp [ShapeEllipse.supportFn]
  rw [e.halfWidth_neg]
  ring

lemma ShapeEllipse.area_pos (e : ShapeEllipse) : 0 < e.area :=
  mul_pos Real.pi_pos (Real.sqrt_pos.mpr e.hdet)

lemma ShapeEllipse.isPlanarEllipse (e : ShapeEllipse) : IsPlanarEllipse e.toSet := by
  refine ⟨e.cx, e.cy, e.s22 / e.det, -e.s12 / e.det, e.s11 / e.det,
    div_pos e.s22_pos e.hdet, ?_, rfl⟩
  have hdet_ne : e.det ≠ 0 := ne_of_gt e.hdet
  have hid : e.s22 / e.det * (e.s11 / e.det) - (-e.s12 / e.det) ^ 2 = 1 / e.det := by
    dsimp [ShapeEllipse.det] at hdet_ne ⊢
    field_simp
  rw [hid]
  exact one_div_pos.mpr e.hdet

/-- Convert any `IsPlanarEllipse E` to a `ShapeEllipse` with identical underlying set. -/
lemma isPlanarEllipse_iff_exists_shape (E : Set (ℝ × ℝ)) :
    IsPlanarEllipse E ↔ ∃ e : ShapeEllipse, e.toSet = E := by
  constructor
  · rintro ⟨cx, cy, a11, a12, a22, ha11, hdetA, rfl⟩
    have ha22 : 0 < a22 := by
      have : 0 ≤ a12 ^ 2 := sq_nonneg _
      nlinarith
    let D := a11 * a22 - a12 ^ 2
    have hD : 0 < D := hdetA
    let e : ShapeEllipse := {
      cx := cx
      cy := cy
      s11 := a22 / D
      s12 := -a12 / D
      s22 := a11 / D
      hs11 := div_pos ha22 hD
      hdet := by
        have hDne : D ≠ 0 := ne_of_gt hD
        have hid : a22 / D * (a11 / D) - (-a12 / D) ^ 2 = 1 / D := by
          dsimp [D] at hDne ⊢; field_simp
        rw [hid]; exact one_div_pos.mpr hD
    }
    refine ⟨e, ?_⟩
    have hdet_e : e.det = 1 / D := by
      have hDne : D ≠ 0 := ne_of_gt hD
      dsimp [e, ShapeEllipse.det, D] at hDne ⊢
      field_simp
    have hDne : D ≠ 0 := ne_of_gt hD
    dsimp [ShapeEllipse.toSet]
    rw [hdet_e]
    have h1 : e.s22 / (1 / D) = a11 := by dsimp [e]; field_simp
    have h2 : -e.s12 / (1 / D) = a12 := by dsimp [e]; field_simp
    have h3 : e.s11 / (1 / D) = a22 := by dsimp [e]; field_simp
    rw [h1, h2, h3]
  · rintro ⟨e, rfl⟩
    exact e.isPlanarEllipse

/-- Exact algebraic Cauchy--Schwarz: every point `p ∈ e.toSet` obeys `⟨p, u⟩ ≤ h_e(u)`. -/
lemma ShapeEllipse.dot_le_supportFn (e : ShapeEllipse) {p : ℝ × ℝ} (hp : p ∈ e.toSet)
    (u : ℝ × ℝ) : u.1 * p.1 + u.2 * p.2 ≤ e.supportFn u := by
  let v1 := p.1 - e.cx
  let v2 := p.2 - e.cy
  have hv : e.s22 * v1 ^ 2 - 2 * e.s12 * v1 * v2 + e.s11 * v2 ^ 2 ≤ e.det := by
    have hmem : (e.s22 / e.det) * v1 ^ 2 + 2 * (-e.s12 / e.det) * v1 * v2 +
        (e.s11 / e.det) * v2 ^ 2 ≤ 1 := hp
    have hdet : 0 < e.det := e.hdet
    have hmul := mul_le_mul_of_nonneg_right hmem (le_of_lt hdet)
    have hdet_ne : e.det ≠ 0 := ne_of_gt hdet
    have hlhs : ((e.s22 / e.det) * v1 ^ 2 + 2 * (-e.s12 / e.det) * v1 * v2 +
        (e.s11 / e.det) * v2 ^ 2) * e.det =
        e.s22 * v1 ^ 2 - 2 * e.s12 * v1 * v2 + e.s11 * v2 ^ 2 := by
      field_simp; ring
    linarith
  have hcs : e.det * (u.1 * v1 + u.2 * v2) ^ 2 ≤
      (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2) *
      (e.s22 * v1 ^ 2 - 2 * e.s12 * v1 * v2 + e.s11 * v2 ^ 2) := by
    have hid :
        (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2) *
        (e.s22 * v1 ^ 2 - 2 * e.s12 * v1 * v2 + e.s11 * v2 ^ 2) -
        e.det * (u.1 * v1 + u.2 * v2) ^ 2 =
        ((e.s12 * u.1 + e.s22 * u.2) * v1 - (e.s11 * u.1 + e.s12 * u.2) * v2) ^ 2 := by
      dsimp [ShapeEllipse.det]; ring
    nlinarith [sq_nonneg ((e.s12 * u.1 + e.s22 * u.2) * v1 - (e.s11 * u.1 + e.s12 * u.2) * v2)]
  have hq : 0 ≤ e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2 :=
    e.quadForm_nonneg u
  have hsq : (u.1 * v1 + u.2 * v2) ^ 2 ≤
      e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2 := by
    have h1 : e.det * (u.1 * v1 + u.2 * v2) ^ 2 ≤
        (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2) * e.det :=
      le_trans hcs (mul_le_mul_of_nonneg_left hv hq)
    have h2 : e.det * (u.1 * v1 + u.2 * v2) ^ 2 ≤
        e.det * (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left h2 e.hdet
  have hle : u.1 * v1 + u.2 * v2 ≤ e.halfWidth u := by
    dsimp [ShapeEllipse.halfWidth]
    exact Real.le_sqrt_of_sq_le hsq
  have hdot : u.1 * p.1 + u.2 * p.2 = e.cx * u.1 + e.cy * u.2 + (u.1 * v1 + u.2 * v2) := by
    dsimp [v1, v2]; ring
  dsimp [ShapeEllipse.supportFn]
  linarith

/-- Explicit supporting boundary point of `e` in any nonzero direction `u`. -/
lemma ShapeEllipse.exists_support_point (e : ShapeEllipse) {u : ℝ × ℝ}
    (hu : u.1 ^ 2 + u.2 ^ 2 ≠ 0) :
    ∃ p ∈ e.toSet, u.1 * p.1 + u.2 * p.2 = e.supportFn u := by
  let w := e.halfWidth u
  have hw : 0 < w := e.halfWidth_pos hu
  have hwne : w ≠ 0 := ne_of_gt hw
  have hwsq : w ^ 2 = e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2 :=
    Real.sq_sqrt (e.quadForm_nonneg u)
  let p : ℝ × ℝ := (e.cx + (e.s11 * u.1 + e.s12 * u.2) / w,
                    e.cy + (e.s12 * u.1 + e.s22 * u.2) / w)
  refine ⟨p, ?_, ?_⟩
  · change (e.s22 / e.det) * (p.1 - e.cx) ^ 2 +
      2 * (-e.s12 / e.det) * (p.1 - e.cx) * (p.2 - e.cy) +
      (e.s11 / e.det) * (p.2 - e.cy) ^ 2 ≤ 1
    have hdet_ne : e.det ≠ 0 := ne_of_gt e.hdet
    have hid : (e.s22 / e.det) * ((e.s11 * u.1 + e.s12 * u.2) / w) ^ 2 +
        2 * (-e.s12 / e.det) * ((e.s11 * u.1 + e.s12 * u.2) / w) *
          ((e.s12 * u.1 + e.s22 * u.2) / w) +
        (e.s11 / e.det) * ((e.s12 * u.1 + e.s22 * u.2) / w) ^ 2 =
        (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2) / w ^ 2 := by
      field_simp
      dsimp [ShapeEllipse.det]
      ring
    have heq : (e.s22 / e.det) * (p.1 - e.cx) ^ 2 +
        2 * (-e.s12 / e.det) * (p.1 - e.cx) * (p.2 - e.cy) +
        (e.s11 / e.det) * (p.2 - e.cy) ^ 2 = 1 := by
      dsimp [p]
      simp only [add_sub_cancel_left]
      rw [hid, ← hwsq, div_self (pow_ne_zero 2 hwne)]
    exact le_of_eq heq
  · dsimp [p, ShapeEllipse.supportFn]
    have h1 : u.1 * (e.cx + (e.s11 * u.1 + e.s12 * u.2) / w) +
        u.2 * (e.cy + (e.s12 * u.1 + e.s22 * u.2) / w) =
        e.cx * u.1 + e.cy * u.2 +
          (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2) / w := by
      field_simp; ring
    rw [h1, ← hwsq]
    have : w ^ 2 / w = w := by field_simp
    rw [this]

/-- Support-function characterization of ellipse containment `E₁ ⊆ E₂`. -/
lemma ShapeEllipse.subset_iff_supportFn_le (e₁ e₂ : ShapeEllipse) :
    e₁.toSet ⊆ e₂.toSet ↔ ∀ u : ℝ × ℝ, e₁.supportFn u ≤ e₂.supportFn u := by
  constructor
  · intro hsub u
    by_cases hu : u.1 ^ 2 + u.2 ^ 2 = 0
    · have hu1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      have hu2 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      simp [ShapeEllipse.supportFn, ShapeEllipse.halfWidth, hu1, hu2]
    · obtain ⟨p, hp1, hpeq⟩ := e₁.exists_support_point hu
      rw [← hpeq]
      exact e₂.dot_le_supportFn (hsub hp1) u
  · intro hle p hp1
    by_contra hp2
    let v1 := p.1 - e₂.cx
    let v2 := p.2 - e₂.cy
    have hgt : 1 < (e₂.s22 / e₂.det) * v1 ^ 2 + 2 * (-e₂.s12 / e₂.det) * v1 * v2 +
        (e₂.s11 / e₂.det) * v2 ^ 2 := lt_of_not_ge hp2
    let q := e₂.s22 * v1 ^ 2 - 2 * e₂.s12 * v1 * v2 + e₂.s11 * v2 ^ 2
    have hmul : 1 * e₂.det < ((e₂.s22 / e₂.det) * v1 ^ 2 + 2 * (-e₂.s12 / e₂.det) * v1 * v2 +
        (e₂.s11 / e₂.det) * v2 ^ 2) * e₂.det := mul_lt_mul_of_pos_right hgt e₂.det_pos
    have hdet_ne : e₂.det ≠ 0 := ne_of_gt e₂.det_pos
    have hlhs : ((e₂.s22 / e₂.det) * v1 ^ 2 + 2 * (-e₂.s12 / e₂.det) * v1 * v2 +
        (e₂.s11 / e₂.det) * v2 ^ 2) * e₂.det = q := by
      dsimp [q]; field_simp; ring
    have hq_gt : e₂.det < q := by linarith
    have hq_pos : 0 < q := lt_trans e₂.hdet hq_gt
    -- Separating normal `u = (s22 v1 - s12 v2, -s12 v1 + s11 v2)`:
    let u : ℝ × ℝ := (e₂.s22 * v1 - e₂.s12 * v2, -e₂.s12 * v1 + e₂.s11 * v2)
    have hu_dot : u.1 * v1 + u.2 * v2 = q := by dsimp [u, q]; ring
    have hu_quad : e₂.s11 * u.1 ^ 2 + 2 * e₂.s12 * u.1 * u.2 + e₂.s22 * u.2 ^ 2 =
        e₂.det * q := by
      dsimp [u, q, ShapeEllipse.det]; ring
    have hw_lt : e₂.halfWidth u < q := by
      dsimp [ShapeEllipse.halfWidth]
      rw [hu_quad]
      have hlt_sq : e₂.det * q < q ^ 2 := by nlinarith
      exact (Real.sqrt_lt' hq_pos).mpr hlt_sq
    have hsup2_lt : e₂.supportFn u < u.1 * p.1 + u.2 * p.2 := by
      have hdot : u.1 * p.1 + u.2 * p.2 = e₂.cx * u.1 + e₂.cy * u.2 + q := by
        rw [← hu_dot]; dsimp [v1, v2]; ring
      dsimp [ShapeEllipse.supportFn]
      linarith
    have hdot1 := e₁.dot_le_supportFn hp1 u
    have h12 := hle u
    linarith

lemma ShapeEllipse.subset_iff_supportFn_angle (e₁ e₂ : ShapeEllipse) :
    e₁.toSet ⊆ e₂.toSet ↔
      ∀ θ : ℝ, e₁.supportFn (Real.cos θ, Real.sin θ) ≤ e₂.supportFn (Real.cos θ, Real.sin θ) := by
  rw [ShapeEllipse.subset_iff_supportFn_le]
  constructor
  · intro h θ; exact h _
  · intro h u
    by_cases hu : u.1 ^ 2 + u.2 ^ 2 = 0
    · have hu1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      have hu2 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      simp [ShapeEllipse.supportFn, ShapeEllipse.halfWidth, hu1, hu2]
    · let r := Real.sqrt (u.1 ^ 2 + u.2 ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hu))
      let z : ℂ := ⟨u.1 / r, u.2 / r⟩
      have hnorm : (u.1 / r) ^ 2 + (u.2 / r) ^ 2 = 1 := by
        have hrsq : r ^ 2 = u.1 ^ 2 + u.2 ^ 2 := Real.sq_sqrt (by positivity)
        have hrne : r ≠ 0 := ne_of_gt hr
        field_simp
        linarith
      -- Use `Complex.arg` or `Real.arccos` to get `θ` with `(cos θ, sin θ) = (u.1 / r, u.2 / r)`:
      let θ : ℝ := if 0 ≤ u.2 / r then Real.arccos (u.1 / r) else -Real.arccos (u.1 / r)
      have hx_le : -1 ≤ u.1 / r ∧ u.1 / r ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg (u.2 / r)]
      have hcos : Real.cos θ = u.1 / r := by
        dsimp [θ]
        split_ifs
        · exact Real.cos_arccos hx_le.1 hx_le.2
        · rw [Real.cos_neg]; exact Real.cos_arccos hx_le.1 hx_le.2
      have hsin : Real.sin θ = u.2 / r := by
        dsimp [θ]
        split_ifs with hy
        · rw [Real.sin_arccos]
          have : 1 - (u.1 / r) ^ 2 = (u.2 / r) ^ 2 := by linarith
          rw [this, Real.sqrt_sq hy]
        · rw [Real.sin_neg, Real.sin_arccos]
          have hy' : 0 ≤ -(u.2 / r) := by linarith
          have : 1 - (u.1 / r) ^ 2 = (-(u.2 / r)) ^ 2 := by linarith
          rw [this, Real.sqrt_sq hy']
          ring
      have hu_eq : u = (r * Real.cos θ, r * Real.sin θ) := by
        rw [hcos, hsin]
        have hrne : r ≠ 0 := ne_of_gt hr
        ext <;> dsimp <;> field_simp
      rw [hu_eq, e₁.supportFn_smul (le_of_lt hr) (Real.cos θ, Real.sin θ),
        e₂.supportFn_smul (le_of_lt hr) (Real.cos θ, Real.sin θ)]
      exact mul_le_mul_of_nonneg_left (h θ) (le_of_lt hr)

lemma ShapeEllipse.subset_halfWidth_le {e₁ e₂ : ShapeEllipse} (h : e₁.toSet ⊆ e₂.toSet)
    (u : ℝ × ℝ) : e₁.halfWidth u ≤ e₂.halfWidth u := by
  have hs := (ShapeEllipse.subset_iff_supportFn_le e₁ e₂).mp h
  rw [e₁.halfWidth_eq_avg, e₂.halfWidth_eq_avg]
  linarith [hs u, hs (-u.1, -u.2)]

lemma ShapeEllipse.subset_unitDisk_iff (e : ShapeEllipse) :
    e.toSet ⊆ unitDisk2D ↔ ∀ θ : ℝ, e.supportFn (Real.cos θ, Real.sin θ) ≤ 1 := by
  rw [← unitDiskEllipse_toSet, ShapeEllipse.subset_iff_supportFn_angle]
  constructor <;> intro h θ
  · have := h θ
    rwa [unitDiskEllipse_supportFn _ (Real.cos_sq_add_sin_sq θ)] at this
  · rw [unitDiskEllipse_supportFn _ (Real.cos_sq_add_sin_sq θ)]
    exact h θ

/-! ### Eigenvalues `aMin`, `aMax`, Rayleigh Bounds, and Area Monotonicity -/

lemma ShapeEllipse.disc_lt_trace (e : ShapeEllipse) :
    Real.sqrt ((e.s11 - e.s22) ^ 2 + 4 * e.s12 ^ 2) < e.trace := by
  have htr : 0 < e.trace := add_pos e.hs11 e.s22_pos
  apply (Real.sqrt_lt' htr).mpr
  have hid : e.trace ^ 2 - ((e.s11 - e.s22) ^ 2 + 4 * e.s12 ^ 2) = 4 * e.det := by
    dsimp [ShapeEllipse.trace, ShapeEllipse.det]; ring
  linarith [e.det_pos]

lemma ShapeEllipse.aMin_pos (e : ShapeEllipse) : 0 < e.aMin := by
  dsimp [ShapeEllipse.aMin]
  exact Real.sqrt_pos.mpr (by linarith [e.disc_lt_trace])

lemma ShapeEllipse.aMax_pos (e : ShapeEllipse) : 0 < e.aMax := by
  dsimp [ShapeEllipse.aMax]
  have htr : 0 < e.trace := add_pos e.hs11 e.s22_pos
  have hd : 0 ≤ Real.sqrt ((e.s11 - e.s22) ^ 2 + 4 * e.s12 ^ 2) := Real.sqrt_nonneg _
  exact Real.sqrt_pos.mpr (by linarith)

lemma ShapeEllipse.aMin_le_aMax (e : ShapeEllipse) : e.aMin ≤ e.aMax := by
  dsimp [ShapeEllipse.aMin, ShapeEllipse.aMax]
  apply Real.sqrt_le_sqrt
  linarith [Real.sqrt_nonneg ((e.s11 - e.s22) ^ 2 + 4 * e.s12 ^ 2)]

lemma ShapeEllipse.aMin_sq (e : ShapeEllipse) :
    e.aMin ^ 2 = (e.trace - Real.sqrt ((e.s11 - e.s22) ^ 2 + 4 * e.s12 ^ 2)) / 2 :=
  Real.sq_sqrt (by linarith [e.disc_lt_trace])

lemma ShapeEllipse.aMax_sq (e : ShapeEllipse) :
    e.aMax ^ 2 = (e.trace + Real.sqrt ((e.s11 - e.s22) ^ 2 + 4 * e.s12 ^ 2)) / 2 := by
  have htr : 0 < e.trace := add_pos e.hs11 e.s22_pos
  have hd : 0 ≤ Real.sqrt ((e.s11 - e.s22) ^ 2 + 4 * e.s12 ^ 2) := Real.sqrt_nonneg _
  exact Real.sq_sqrt (by linarith)

lemma ShapeEllipse.aMin_mul_aMax (e : ShapeEllipse) : e.aMin * e.aMax = Real.sqrt e.det := by
  have h1 : 0 ≤ (e.trace - Real.sqrt ((e.s11 - e.s22) ^ 2 + 4 * e.s12 ^ 2)) / 2 := by
    linarith [e.disc_lt_trace]
  dsimp [ShapeEllipse.aMin, ShapeEllipse.aMax]
  rw [← Real.sqrt_mul h1]
  congr 1
  have hdsq : Real.sqrt ((e.s11 - e.s22) ^ 2 + 4 * e.s12 ^ 2) ^ 2 =
      (e.s11 - e.s22) ^ 2 + 4 * e.s12 ^ 2 := Real.sq_sqrt (by positivity)
  have hprod :
      ((e.trace - Real.sqrt ((e.s11 - e.s22) ^ 2 + 4 * e.s12 ^ 2)) / 2) *
      ((e.trace + Real.sqrt ((e.s11 - e.s22) ^ 2 + 4 * e.s12 ^ 2)) / 2) =
      (e.trace ^ 2 - Real.sqrt ((e.s11 - e.s22) ^ 2 + 4 * e.s12 ^ 2) ^ 2) / 4 := by ring
  rw [hprod, hdsq]
  dsimp [ShapeEllipse.trace, ShapeEllipse.det]
  ring

lemma ShapeEllipse.aMin_le_halfWidth_le_aMax (e : ShapeEllipse) {u : ℝ × ℝ}
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    e.aMin ≤ e.halfWidth u ∧ e.halfWidth u ≤ e.aMax := by
  let d := Real.sqrt ((e.s11 - e.s22) ^ 2 + 4 * e.s12 ^ 2)
  have hdsq : d ^ 2 = (e.s11 - e.s22) ^ 2 + 4 * e.s12 ^ 2 := Real.sq_sqrt (by positivity)
  let q := e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2
  have hdiff : 2 * q - e.trace = (e.s11 - e.s22) * (u.1 ^ 2 - u.2 ^ 2) + 2 * e.s12 * (2 * u.1 * u.2) := by
    dsimp [q, ShapeEllipse.trace]
    have h1 : (e.s11 + e.s22) * (u.1 ^ 2 + u.2 ^ 2) = e.s11 + e.s22 := by rw [hu, mul_one]
    linarith
  have hcs : (2 * q - e.trace) ^ 2 ≤ d ^ 2 := by
    rw [hdiff, hdsq]
    have hunit : (u.1 ^ 2 - u.2 ^ 2) ^ 2 + (2 * u.1 * u.2) ^ 2 = (u.1 ^ 2 + u.2 ^ 2) ^ 2 := by ring
    rw [hu] at hunit
    have hid : ((e.s11 - e.s22) ^ 2 + 4 * e.s12 ^ 2) *
        ((u.1 ^ 2 - u.2 ^ 2) ^ 2 + (2 * u.1 * u.2) ^ 2) -
        ((e.s11 - e.s22) * (u.1 ^ 2 - u.2 ^ 2) + 2 * e.s12 * (2 * u.1 * u.2)) ^ 2 =
        ((e.s11 - e.s22) * (2 * u.1 * u.2) - 2 * e.s12 * (u.1 ^ 2 - u.2 ^ 2)) ^ 2 := by ring
    nlinarith [sq_nonneg ((e.s11 - e.s22) * (2 * u.1 * u.2) - 2 * e.s12 * (u.1 ^ 2 - u.2 ^ 2))]
  have hd_nonneg : 0 ≤ d := Real.sqrt_nonneg _
  have habs : -d ≤ 2 * q - e.trace ∧ 2 * q - e.trace ≤ d := by
    constructor <;> nlinarith
  constructor
  · dsimp [ShapeEllipse.aMin, ShapeEllipse.halfWidth]
    exact Real.sqrt_le_sqrt (by linarith)
  · dsimp [ShapeEllipse.aMax, ShapeEllipse.halfWidth]
    exact Real.sqrt_le_sqrt (by linarith)

/-- Explicit unit vector attaining `e.halfWidth u = e.aMax` (and its perpendicular attaining `aMin`). -/
lemma ShapeEllipse.exists_principal_axes (e : ShapeEllipse) :
    ∃ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 ∧
      e.halfWidth u = e.aMax ∧ e.halfWidth (-u.2, u.1) = e.aMin := by
  let x := e.s11 - e.s22
  let y := 2 * e.s12
  let d := Real.sqrt (x ^ 2 + y ^ 2)
  by_cases hd0 : d = 0
  · have hxy : x ^ 2 + y ^ 2 = 0 := by
      have := Real.sq_sqrt (show 0 ≤ x ^ 2 + y ^ 2 by positivity)
      nlinarith
    have hx : e.s11 = e.s22 := by dsimp [x] at hxy; nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : e.s12 = 0 := by dsimp [y] at hxy; nlinarith [sq_nonneg x, sq_nonneg y]
    refine ⟨(1, 0), by norm_num, ?_, ?_⟩
    · dsimp [ShapeEllipse.halfWidth, ShapeEllipse.aMax, ShapeEllipse.trace]
      rw [hx, hy]; simp
    · dsimp [ShapeEllipse.halfWidth, ShapeEllipse.aMin, ShapeEllipse.trace]
      rw [hx, hy]; simp
  · have hd_pos : 0 < d := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hd0)
    have hdsq : d ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hxd : -d ≤ x ∧ x ≤ d := by constructor <;> nlinarith [sq_nonneg y]
    let c := Real.sqrt ((d + x) / (2 * d))
    let s := (if 0 ≤ y then (1 : ℝ) else -1) * Real.sqrt ((d - x) / (2 * d))
    have hc2 : c ^ 2 = (d + x) / (2 * d) := Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
    have hs2 : s ^ 2 = (d - x) / (2 * d) := by
      dsimp [s]
      rw [mul_pow]
      have hsign : (if 0 ≤ y then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
      rw [hsign, one_mul, Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]
    have hunit : c ^ 2 + s ^ 2 = 1 := by
      rw [hc2, hs2]; field_simp; ring
    have h2cs : 2 * c * s = y / d := by
      dsimp [c, s]
      have hmul : Real.sqrt ((d + x) / (2 * d)) * Real.sqrt ((d - x) / (2 * d)) = |y| / (2 * d) := by
        rw [← Real.sqrt_mul (div_nonneg (by linarith) (by linarith))]
        have hid : ((d + x) / (2 * d)) * ((d - x) / (2 * d)) = (y / (2 * d)) ^ 2 := by
          field_simp; nlinarith
        rw [hid, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by linarith : 0 < 2 * d)]
      have hcalc : 2 * Real.sqrt ((d + x) / (2 * d)) *
          ((if 0 ≤ y then (1 : ℝ) else -1) * Real.sqrt ((d - x) / (2 * d))) =
          (if 0 ≤ y then (1 : ℝ) else -1) * (2 * (|y| / (2 * d))) := by
        rw [← hmul]; ring
      rw [hcalc]
      split_ifs with hy
      · rw [abs_of_nonneg hy]; field_simp
      · rw [abs_of_neg (lt_of_not_ge hy)]; field_simp
    refine ⟨(c, s), hunit, ?_, ?_⟩
    · dsimp [ShapeEllipse.halfWidth, ShapeEllipse.aMax, ShapeEllipse.trace]
      congr 1
      have hdiff : c ^ 2 - s ^ 2 = x / d := by rw [hc2, hs2]; field_simp; ring
      have h1 : e.s11 * c ^ 2 + 2 * e.s12 * c * s + e.s22 * s ^ 2 =
          (e.s11 + e.s22) / 2 * (c ^ 2 + s ^ 2) + x / 2 * (c ^ 2 - s ^ 2) + y / 2 * (2 * c * s) := by
        dsimp [x, y]; ring
      rw [h1, hunit, hdiff, h2cs]
      have h2 : (e.s11 + e.s22) / 2 * 1 + x / 2 * (x / d) + y / 2 * (y / d) =
          (e.s11 + e.s22 + (x ^ 2 + y ^ 2) / d) / 2 := by field_simp; ring
      rw [h2, ← hdsq]
      have : d ^ 2 / d = d := by field_simp
      rw [this]
      dsimp [d, x, y]
      have : (2 * e.s12) ^ 2 = 4 * e.s12 ^ 2 := by ring
      rw [this]
    · dsimp [ShapeEllipse.halfWidth, ShapeEllipse.aMin, ShapeEllipse.trace]
      congr 1
      have hdiff : c ^ 2 - s ^ 2 = x / d := by rw [hc2, hs2]; field_simp; ring
      have h1 : e.s11 * (-s) ^ 2 + 2 * e.s12 * (-s) * c + e.s22 * c ^ 2 =
          (e.s11 + e.s22) / 2 * (c ^ 2 + s ^ 2) - x / 2 * (c ^ 2 - s ^ 2) - y / 2 * (2 * c * s) := by
        dsimp [x, y]; ring
      rw [h1, hunit, hdiff, h2cs]
      have h2 : (e.s11 + e.s22) / 2 * 1 - x / 2 * (x / d) - y / 2 * (y / d) =
          (e.s11 + e.s22 - (x ^ 2 + y ^ 2) / d) / 2 := by field_simp; ring
      rw [h2, ← hdsq]
      have : d ^ 2 / d = d := by field_simp
      rw [this]
      dsimp [d, x, y]
      have : (2 * e.s12) ^ 2 = 4 * e.s12 ^ 2 := by ring
      rw [this]

lemma ShapeEllipse.subset_aMin_le {e₁ e₂ : ShapeEllipse} (h : e₁.toSet ⊆ e₂.toSet) :
    e₁.aMin ≤ e₂.aMin := by
  obtain ⟨u, hu, _, hmin₂⟩ := e₂.exists_principal_axes
  have huperp : (-u.2) ^ 2 + u.1 ^ 2 = 1 := by nlinarith
  calc e₁.aMin ≤ e₁.halfWidth (-u.2, u.1) := (e₁.aMin_le_halfWidth_le_aMax huperp).1
    _ ≤ e₂.halfWidth (-u.2, u.1) := ShapeEllipse.subset_halfWidth_le h _
    _ = e₂.aMin := hmin₂

lemma ShapeEllipse.subset_aMax_le {e₁ e₂ : ShapeEllipse} (h : e₁.toSet ⊆ e₂.toSet) :
    e₁.aMax ≤ e₂.aMax := by
  obtain ⟨u, hu, hmax₁, _⟩ := e₁.exists_principal_axes
  calc e₁.aMax = e₁.halfWidth u := hmax₁.symm
    _ ≤ e₂.halfWidth u := ShapeEllipse.subset_halfWidth_le h _
    _ ≤ e₂.aMax := (e₂.aMin_le_halfWidth_le_aMax hu).2

lemma ShapeEllipse.subset_area_le {e₁ e₂ : ShapeEllipse} (h : e₁.toSet ⊆ e₂.toSet) :
    e₁.area ≤ e₂.area := by
  dsimp [ShapeEllipse.area]
  rw [← e₁.aMin_mul_aMax, ← e₂.aMin_mul_aMax]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (ShapeEllipse.subset_aMin_le h) (ShapeEllipse.subset_aMax_le h)
      (le_of_lt e₁.aMax_pos) (le_of_lt e₂.aMin_pos))
    (le_of_lt Real.pi_pos)

/-! ### Invertible Affine Maps & North-Pole-Preserving Normalization `e ↦ B²` -/

/-- Image of a `ShapeEllipse` under an invertible affine map `p ↦ (m11 p.1 + m12 p.2 + tx, m21 p.1 + m22 p.2 + ty)`. -/
def ShapeEllipse.affineMap (e : ShapeEllipse) (m11 m12 m21 m22 tx ty : ℝ)
    (hdetM : m11 * m22 - m12 * m21 ≠ 0) : ShapeEllipse where
  cx := m11 * e.cx + m12 * e.cy + tx
  cy := m21 * e.cx + m22 * e.cy + ty
  s11 := e.s11 * m11 ^ 2 + 2 * e.s12 * m11 * m12 + e.s22 * m12 ^ 2
  s12 := e.s11 * m11 * m21 + e.s12 * (m11 * m22 + m12 * m21) + e.s22 * m12 * m22
  s22 := e.s11 * m21 ^ 2 + 2 * e.s12 * m21 * m22 + e.s22 * m22 ^ 2
  hs11 := by
    apply e.quadForm_pos (u := (m11, m12))
    intro h0
    have h1 : m11 = 0 := by nlinarith [sq_nonneg m11, sq_nonneg m12]
    have h2 : m12 = 0 := by nlinarith [sq_nonneg m11, sq_nonneg m12]
    apply hdetM; simp [h1, h2]
  hdet := by
    have hid :
        (e.s11 * m11 ^ 2 + 2 * e.s12 * m11 * m12 + e.s22 * m12 ^ 2) *
        (e.s11 * m21 ^ 2 + 2 * e.s12 * m21 * m22 + e.s22 * m22 ^ 2) -
        (e.s11 * m11 * m21 + e.s12 * (m11 * m22 + m12 * m21) + e.s22 * m12 * m22) ^ 2 =
        (m11 * m22 - m12 * m21) ^ 2 * e.det := by
      dsimp [ShapeEllipse.det]; ring
    rw [hid]
    exact mul_pos (sq_pos_of_ne_zero hdetM) e.hdet

lemma ShapeEllipse.affineMap_det (e : ShapeEllipse) (m11 m12 m21 m22 tx ty : ℝ)
    (hdetM : m11 * m22 - m12 * m21 ≠ 0) :
    (e.affineMap m11 m12 m21 m22 tx ty hdetM).det = (m11 * m22 - m12 * m21) ^ 2 * e.det := by
  dsimp [ShapeEllipse.affineMap, ShapeEllipse.det]; ring

lemma ShapeEllipse.affineMap_area (e : ShapeEllipse) (m11 m12 m21 m22 tx ty : ℝ)
    (hdetM : m11 * m22 - m12 * m21 ≠ 0) :
    (e.affineMap m11 m12 m21 m22 tx ty hdetM).area = |m11 * m22 - m12 * m21| * e.area := by
  dsimp [ShapeEllipse.area]
  rw [e.affineMap_det, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  ring

lemma ShapeEllipse.affineMap_supportFn (e : ShapeEllipse) (m11 m12 m21 m22 tx ty : ℝ)
    (hdetM : m11 * m22 - m12 * m21 ≠ 0) (u : ℝ × ℝ) :
    (e.affineMap m11 m12 m21 m22 tx ty hdetM).supportFn u =
      tx * u.1 + ty * u.2 + e.supportFn (m11 * u.1 + m21 * u.2, m12 * u.1 + m22 * u.2) := by
  dsimp [ShapeEllipse.affineMap, ShapeEllipse.supportFn, ShapeEllipse.halfWidth]
  have hid :
      (e.s11 * m11 ^ 2 + 2 * e.s12 * m11 * m12 + e.s22 * m12 ^ 2) * u.1 ^ 2 +
      2 * (e.s11 * m11 * m21 + e.s12 * (m11 * m22 + m12 * m21) + e.s22 * m12 * m22) * u.1 * u.2 +
      (e.s11 * m21 ^ 2 + 2 * e.s12 * m21 * m22 + e.s22 * m22 ^ 2) * u.2 ^ 2 =
      e.s11 * (m11 * u.1 + m21 * u.2) ^ 2 +
      2 * e.s12 * (m11 * u.1 + m21 * u.2) * (m12 * u.1 + m22 * u.2) +
      e.s22 * (m12 * u.1 + m22 * u.2) ^ 2 := by ring
  rw [hid]
  ring

lemma ShapeEllipse.affineMap_subset_iff (e₁ e₂ : ShapeEllipse) (m11 m12 m21 m22 tx ty : ℝ)
    (hdetM : m11 * m22 - m12 * m21 ≠ 0) :
    (e₁.affineMap m11 m12 m21 m22 tx ty hdetM).toSet ⊆
      (e₂.affineMap m11 m12 m21 m22 tx ty hdetM).toSet ↔ e₁.toSet ⊆ e₂.toSet := by
  rw [ShapeEllipse.subset_iff_supportFn_le, ShapeEllipse.subset_iff_supportFn_le]
  constructor
  · intro h u
    let D := m11 * m22 - m12 * m21
    let v : ℝ × ℝ := ((m22 * u.1 - m21 * u.2) / D, (-m12 * u.1 + m11 * u.2) / D)
    have hv : (m11 * v.1 + m21 * v.2, m12 * v.1 + m22 * v.2) = u := by
      have hDne : D ≠ 0 := hdetM
      dsimp [v]
      ext <;> dsimp <;> field_simp <;> dsimp [D] <;> ring
    have h1 := h v
    rw [e₁.affineMap_supportFn, e₂.affineMap_supportFn, hv] at h1
    linarith
  · intro h u
    rw [e₁.affineMap_supportFn, e₂.affineMap_supportFn]
    linarith [h (m11 * u.1 + m21 * u.2, m12 * u.1 + m22 * u.2)]

/-- Upper-triangular north-pole-preserving affine normalization `T_np` sending `e0 ↦ B²_ℝ`
with `Mᵀ (0, 1) = (0, 1 / √(e0.s22))`. -/
noncomputable def ShapeEllipse.northNorm (e0 e : ShapeEllipse) : ShapeEllipse :=
  let m11 := Real.sqrt (e0.s22 / e0.det)
  let m12 := -e0.s12 / Real.sqrt (e0.s22 * e0.det)
  let m22 := 1 / Real.sqrt e0.s22
  let tx := -(m11 * e0.cx + m12 * e0.cy)
  let ty := -(m22 * e0.cy)
  e.affineMap m11 m12 0 m22 tx ty (by
    have h1 : 0 < m11 := Real.sqrt_pos.mpr (div_pos e0.s22_pos e0.hdet)
    have h2 : 0 < m22 := one_div_pos.mpr (Real.sqrt_pos.mpr e0.s22_pos)
    nlinarith)

lemma ShapeEllipse.northNorm_self (e0 : ShapeEllipse) :
    (e0.northNorm e0).toSet = unitDisk2D := by
  rw [← unitDiskEllipse_toSet]
  have heq : e0.northNorm e0 = unitDiskEllipse := by
    cases e0 with
    | mk cx cy s11 s12 s22 hs11 hdet' =>
      have hs22 : 0 < s22 := by nlinarith [sq_nonneg s12]
      have hs22_ne : s22 ≠ 0 := ne_of_gt hs22
      have hdet_ne : s11 * s22 - s12 ^ 2 ≠ 0 := ne_of_gt hdet'
      have hsq1 : Real.sqrt (s22 / (s11 * s22 - s12 ^ 2)) ^ 2 = s22 / (s11 * s22 - s12 ^ 2) :=
        Real.sq_sqrt (le_of_lt (div_pos hs22 hdet'))
      have hsq2 : Real.sqrt (s22 * (s11 * s22 - s12 ^ 2)) ^ 2 = s22 * (s11 * s22 - s12 ^ 2) :=
        Real.sq_sqrt (le_of_lt (mul_pos hs22 hdet'))
      have hsq3 : Real.sqrt s22 ^ 2 = s22 := Real.sq_sqrt (le_of_lt hs22)
      have hmul12 : Real.sqrt (s22 / (s11 * s22 - s12 ^ 2)) *
          Real.sqrt (s22 * (s11 * s22 - s12 ^ 2)) = s22 := by
        rw [← Real.sqrt_mul (le_of_lt (div_pos hs22 hdet'))]
        have : s22 / (s11 * s22 - s12 ^ 2) * (s22 * (s11 * s22 - s12 ^ 2)) = s22 ^ 2 := by
          calc s22 / (s11 * s22 - s12 ^ 2) * (s22 * (s11 * s22 - s12 ^ 2))
              = s22 * s22 * ((s11 * s22 - s12 ^ 2) / (s11 * s22 - s12 ^ 2)) := by ring
            _ = s22 ^ 2 := by rw [div_self hdet_ne]; ring
        rw [this, Real.sqrt_sq (le_of_lt hs22)]
      have hne1 : Real.sqrt (s22 * (s11 * s22 - s12 ^ 2)) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (mul_pos hs22 hdet'))
      have hne2 : Real.sqrt s22 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs22)
      dsimp [ShapeEllipse.northNorm, ShapeEllipse.affineMap, unitDiskEllipse]
      congr 1
      · ring
      · ring
      · have h1 : s11 * Real.sqrt (s22 / (s11 * s22 - s12 ^ 2)) ^ 2 +
            2 * s12 * Real.sqrt (s22 / (s11 * s22 - s12 ^ 2)) *
              (-s12 / Real.sqrt (s22 * (s11 * s22 - s12 ^ 2))) +
            s22 * (-s12 / Real.sqrt (s22 * (s11 * s22 - s12 ^ 2))) ^ 2 = 1 := by
          have hq1 : Real.sqrt (s22 / (s11 * s22 - s12 ^ 2)) /
              Real.sqrt (s22 * (s11 * s22 - s12 ^ 2)) = 1 / (s11 * s22 - s12 ^ 2) := by
            rw [div_eq_div_iff hne1 hdet_ne]
            have : Real.sqrt (s22 / (s11 * s22 - s12 ^ 2)) * (s11 * s22 - s12 ^ 2) =
                Real.sqrt (s22 * (s11 * s22 - s12 ^ 2)) := by
              calc Real.sqrt (s22 / (s11 * s22 - s12 ^ 2)) * (s11 * s22 - s12 ^ 2)
                  = Real.sqrt (s22 / (s11 * s22 - s12 ^ 2)) *
                      Real.sqrt ((s11 * s22 - s12 ^ 2) ^ 2) := by
                      rw [Real.sqrt_sq (le_of_lt hdet')]
                _ = Real.sqrt ((s22 / (s11 * s22 - s12 ^ 2)) * (s11 * s22 - s12 ^ 2) ^ 2) := by
                      rw [← Real.sqrt_mul (le_of_lt (div_pos hs22 hdet'))]
                _ = Real.sqrt (s22 * (s11 * s22 - s12 ^ 2)) := by
                      congr 1; field_simp
            linarith
          have hmid : 2 * s12 * Real.sqrt (s22 / (s11 * s22 - s12 ^ 2)) *
              (-s12 / Real.sqrt (s22 * (s11 * s22 - s12 ^ 2))) =
              -2 * s12 ^ 2 / (s11 * s22 - s12 ^ 2) := by
            calc 2 * s12 * Real.sqrt (s22 / (s11 * s22 - s12 ^ 2)) *
                  (-s12 / Real.sqrt (s22 * (s11 * s22 - s12 ^ 2)))
                = -2 * s12 ^ 2 * (Real.sqrt (s22 / (s11 * s22 - s12 ^ 2)) /
                    Real.sqrt (s22 * (s11 * s22 - s12 ^ 2))) := by ring
              _ = -2 * s12 ^ 2 * (1 / (s11 * s22 - s12 ^ 2)) := by rw [hq1]
              _ = -2 * s12 ^ 2 / (s11 * s22 - s12 ^ 2) := by ring
          have hlast : s22 * (-s12 / Real.sqrt (s22 * (s11 * s22 - s12 ^ 2))) ^ 2 =
              s12 ^ 2 / (s11 * s22 - s12 ^ 2) := by
            rw [div_pow, neg_sq, hsq2]
            field_simp
          rw [hsq1, hmid, hlast]
          field_simp
          ring
        simpa [ShapeEllipse.det] using h1
      · have h2 : s11 * Real.sqrt (s22 / (s11 * s22 - s12 ^ 2)) * 0 +
            s12 * (Real.sqrt (s22 / (s11 * s22 - s12 ^ 2)) * (1 / Real.sqrt s22) +
              -s12 / Real.sqrt (s22 * (s11 * s22 - s12 ^ 2)) * 0) +
            s22 * (-s12 / Real.sqrt (s22 * (s11 * s22 - s12 ^ 2))) * (1 / Real.sqrt s22) = 0 := by
          have hrt : Real.sqrt (s22 / (s11 * s22 - s12 ^ 2)) * (1 / Real.sqrt s22) =
              s22 / Real.sqrt (s22 * (s11 * s22 - s12 ^ 2)) * (1 / Real.sqrt s22) := by
            have : Real.sqrt (s22 / (s11 * s22 - s12 ^ 2)) =
                s22 / Real.sqrt (s22 * (s11 * s22 - s12 ^ 2)) := by
              rw [eq_div_iff hne1]; exact hmul12
            rw [this]
          rw [mul_zero, zero_add, mul_zero, add_zero, hrt]
          ring
        simpa [ShapeEllipse.det] using h2
      · have h3 : s11 * (0 : ℝ) ^ 2 + 2 * s12 * 0 * (1 / Real.sqrt s22) +
            s22 * (1 / Real.sqrt s22) ^ 2 = 1 := by
          rw [div_pow, one_pow, hsq3]; field_simp; ring
        simpa using h3
  rw [heq]

lemma ShapeEllipse.northNorm_subset_iff (e0 e₁ e₂ : ShapeEllipse) :
    (e0.northNorm e₁).toSet ⊆ (e0.northNorm e₂).toSet ↔ e₁.toSet ⊆ e₂.toSet := by
  dsimp [ShapeEllipse.northNorm]
  exact ShapeEllipse.affineMap_subset_iff e₁ e₂ _ _ _ _ _ _ _

lemma ShapeEllipse.northNorm_supportFn_north (e0 e : ShapeEllipse) :
    (e0.northNorm e).supportFn (0, 1) - 1 =
      (e.supportFn (0, 1) - e0.supportFn (0, 1)) / Real.sqrt e0.s22 := by
  dsimp [ShapeEllipse.northNorm]
  rw [ShapeEllipse.affineMap_supportFn]
  have harg : (Real.sqrt (e0.s22 / e0.det) * 0 + 0 * 1,
      -e0.s12 / Real.sqrt (e0.s22 * e0.det) * 0 + 1 / Real.sqrt e0.s22 * 1) =
      ((1 / Real.sqrt e0.s22) * 0, (1 / Real.sqrt e0.s22) * 1) := by ext <;> simp
  rw [harg, e.supportFn_smul (le_of_lt (one_div_pos.mpr (Real.sqrt_pos.mpr e0.s22_pos))) (0, 1)]
  have hsup0 : e0.supportFn (0, 1) = e0.cy + Real.sqrt e0.s22 := by
    simp [ShapeEllipse.supportFn, ShapeEllipse.halfWidth]
  have hne : Real.sqrt e0.s22 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr e0.s22_pos)
  rw [hsup0]
  field_simp
  ring

/-- Rotation of a `ShapeEllipse` by angle `θ` (sending direction `(cos θ, sin θ)` to `(1, 0)`
or `(cos θ, sin θ)` rotated by `θ`). Here `rotate θ` rotates points by `+θ`:
`(x, y) ↦ (x cos θ - y sin θ, x sin θ + y cos θ)`. -/
noncomputable def ShapeEllipse.rotate (e : ShapeEllipse) (θ : ℝ) : ShapeEllipse :=
  e.affineMap (Real.cos θ) (-Real.sin θ) (Real.sin θ) (Real.cos θ) 0 0 (by
    have h1 := Real.cos_sq_add_sin_sq θ
    nlinarith)

lemma ShapeEllipse.rotate_subset_iff (e₁ e₂ : ShapeEllipse) (θ : ℝ) :
    (e₁.rotate θ).toSet ⊆ (e₂.rotate θ).toSet ↔ e₁.toSet ⊆ e₂.toSet :=
  ShapeEllipse.affineMap_subset_iff e₁ e₂ _ _ _ _ _ _ _

lemma ShapeEllipse.rotate_supportFn (e : ShapeEllipse) (θ α : ℝ) :
    (e.rotate θ).supportFn (Real.cos α, Real.sin α) =
      e.supportFn (Real.cos (α - θ), Real.sin (α - θ)) := by
  dsimp [ShapeEllipse.rotate]
  rw [e.affineMap_supportFn]
  simp only [zero_mul, add_zero, zero_add]
  congr 1
  ext
  · rw [Real.cos_sub]; ring
  · rw [Real.sin_sub]; ring

lemma ShapeEllipse.rotate_unitDisk (e : ShapeEllipse) (θ : ℝ)
    (hB : e.toSet ⊆ unitDisk2D) : (e.rotate θ).toSet ⊆ unitDisk2D := by
  rw [ShapeEllipse.subset_unitDisk_iff] at hB ⊢
  intro α
  rw [e.rotate_supportFn]
  exact hB (α - θ)

lemma ShapeEllipse.rotate_nearDisk (e : ShapeEllipse) (θ η : ℝ)
    (hnear : e.nearDisk η) : (e.rotate θ).nearDisk η := by
  intro α
  rw [e.rotate_supportFn]
  exact hnear (α - θ)

end EllipseOrders
