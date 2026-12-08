module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Defs.Core
public import EllipseOrders.Defs.Projective
public import EllipseOrders.Proofs.DualQuartic
public import EllipseOrders.Proofs.Linearization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Proof of Lemma 6.1 (`C19`): North-Pole Polarity Transfer and Exact Boost Area Formula

Self-contained proof over `ℝ` of `lem_6_1_boost_area_proved` (`C19`):
1. Explicit construction of the polar dual `E°` as a `ShapeEllipse` whenever `0 ∈ int(E)`
   (`1 - cᵀ Σ⁻¹ c > 0`), and sharp north-pole transfer
   `δ ≤ h_{E°}(0, 1) - 1 ≤ (1 + 20 η) δ` via Lemma 2.4 (`C10`).
2. Exact boost area formula `Area(g_ρ(E)) = Area(E) / γ_ρ(E)^{3/2}` via Lemma 2.1 (`C06`) with
   multiplicative error in `[0.95, 1.05]` relative to `π / (1 + (1/2) ρ⁻² δ)^{3/2}` for all
   `0 < ρ ≤ √(2 η)`.
-/

namespace EllipseOrders.Proofs.BoostArea

open EllipseOrders EllipseOrders.Proofs.DualQuartic EllipseOrders.Proofs.Linearization

/-! ### Unit Disk as a `ShapeEllipse` -/

/-- The closed unit disk `B²_ℝ` packaged as a `ShapeEllipse`. -/
def unitDiskShape : ShapeEllipse where
  cx := 0
  cy := 0
  s11 := 1
  s12 := 0
  s22 := 1
  hs11 := zero_lt_one
  hdet := by norm_num

lemma unitDiskShape_toSet : unitDiskShape.toSet = unitDisk2D := by
  ext p
  unfold ShapeEllipse.toSet ellipseSet unitDiskShape ShapeEllipse.det unitDisk2D
  simp

lemma unitDiskShape_supportFn_cos_sin (θ : ℝ) :
    unitDiskShape.supportFn (Real.cos θ, Real.sin θ) = 1 := by
  unfold ShapeEllipse.supportFn ShapeEllipse.halfWidth unitDiskShape
  simp only [zero_mul, add_zero, one_mul, mul_zero, zero_add]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

lemma unitDiskShape_nearDisk {η : ℝ} (hη0 : 0 ≤ η) : unitDiskShape.nearDisk η := by
  intro θ
  rw [unitDiskShape_supportFn_cos_sin]
  simpa using hη0

/-! ### Polar Dual `E°` as an Explicit `ShapeEllipse` -/

/-- Interior-origin discriminant `κ(e) = 1 - cᵀ Σ⁻¹ c`. -/
noncomputable def originKappa (e : ShapeEllipse) : ℝ :=
  1 - (e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2) / e.det

lemma originKappa_le_one (e : ShapeEllipse) : originKappa e ≤ 1 := by
  unfold originKappa
  have h1 : 0 ≤ e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2 := by
    have hid : e.s11 * (e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2) =
        (e.s11 * e.cy - e.s12 * e.cx) ^ 2 + e.det * e.cx ^ 2 := by
      unfold ShapeEllipse.det; ring
    nlinarith [e.hs11, e.det_pos, sq_nonneg (e.s11 * e.cy - e.s12 * e.cx), sq_nonneg e.cx]
  have hdiv : 0 ≤ (e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2) / e.det :=
    div_nonneg h1 (le_of_lt e.det_pos)
  linarith

private lemma poly_polar_quad (s11 s12 s22 cx cy p1 p2 : ℝ) :
    let D := s11 * s22 - s12 ^ 2
    let K := D - (s22 * cx ^ 2 - 2 * s12 * cx * cy + s11 * cy ^ 2)
    (s11 - cx ^ 2) * (K * p1 + (s22 * cx - s12 * cy)) ^ 2 +
      2 * (s12 - cx * cy) * (K * p1 + (s22 * cx - s12 * cy)) *
        (K * p2 + (-s12 * cx + s11 * cy)) +
      (s22 - cy ^ 2) * (K * p2 + (-s12 * cx + s11 * cy)) ^ 2 - D * K =
    K ^ 2 * ((s11 * p1 ^ 2 + 2 * s12 * p1 * p2 + s22 * p2 ^ 2) -
      (1 - (cx * p1 + cy * p2)) ^ 2) := by
  dsimp only
  ring

lemma polarDual_hs11 (e : ShapeEllipse) (hκ : 0 < originKappa e) :
    0 < (e.s22 - e.cy ^ 2) / (originKappa e ^ 2 * e.det) := by
  have hd : 0 < e.det := e.det_pos
  have hdet_κ : e.det * originKappa e =
      e.det - (e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2) := by
    unfold originKappa; field_simp [ne_of_gt hd]
  have hs22_sub : 0 < e.s22 - e.cy ^ 2 := by
    have hid : e.det * (e.s22 - e.cy ^ 2) =
        e.s22 * (e.det * originKappa e) + (e.s22 * e.cx - e.s12 * e.cy) ^ 2 := by
      rw [hdet_κ]; unfold ShapeEllipse.det; ring
    nlinarith [e.s22_pos, mul_pos hd hκ, sq_nonneg (e.s22 * e.cx - e.s12 * e.cy)]
  exact div_pos hs22_sub (by positivity)

lemma polarDual_det_eq (e : ShapeEllipse) (hκ : 0 < originKappa e) :
    ((e.s22 - e.cy ^ 2) / (originKappa e ^ 2 * e.det)) *
        ((e.s11 - e.cx ^ 2) / (originKappa e ^ 2 * e.det)) -
      (-(e.s12 - e.cx * e.cy) / (originKappa e ^ 2 * e.det)) ^ 2 =
    1 / (originKappa e ^ 3 * e.det) := by
  have hd : 0 < e.det := e.det_pos
  have hd_ne : e.det ≠ 0 := ne_of_gt hd
  have hκ_ne : originKappa e ≠ 0 := ne_of_gt hκ
  have hdet_κ : e.det * originKappa e =
      e.det - (e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2) := by
    unfold originKappa; field_simp [hd_ne]
  field_simp [hκ_ne, hd_ne]
  have hpoly : (e.s22 - e.cy ^ 2) * (e.s11 - e.cx ^ 2) - (e.s12 - e.cx * e.cy) ^ 2 =
      e.det * originKappa e := by
    rw [hdet_κ]; unfold ShapeEllipse.det; ring
  nlinarith [hpoly]

/-- Explicit polar dual `ShapeEllipse` for `e` with `0 ∈ int(e)` (`originKappa e > 0`). -/
noncomputable def polarDualShape (e : ShapeEllipse) (hκ : 0 < originKappa e) : ShapeEllipse where
  cx := -(e.s22 * e.cx - e.s12 * e.cy) / (originKappa e * e.det)
  cy := -(-e.s12 * e.cx + e.s11 * e.cy) / (originKappa e * e.det)
  s11 := (e.s22 - e.cy ^ 2) / (originKappa e ^ 2 * e.det)
  s12 := -(e.s12 - e.cx * e.cy) / (originKappa e ^ 2 * e.det)
  s22 := (e.s11 - e.cx ^ 2) / (originKappa e ^ 2 * e.det)
  hs11 := polarDual_hs11 e hκ
  hdet := by
    rw [polarDual_det_eq e hκ]
    have hd := e.det_pos
    positivity

lemma polarDualShape_det (e : ShapeEllipse) (hκ : 0 < originKappa e) :
    (polarDualShape e hκ).det = 1 / (originKappa e ^ 3 * e.det) :=
  polarDual_det_eq e hκ

lemma mem_polarDualSet_iff_supportFn_le_one (e : ShapeEllipse) (p : ℝ × ℝ) :
    p ∈ e.polarDualSet ↔ e.supportFn p ≤ 1 := by
  unfold ShapeEllipse.polarDualSet
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hp
    by_cases hp0 : p.1 ^ 2 + p.2 ^ 2 = 0
    · have hp1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have hp2 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      simp [ShapeEllipse.supportFn, ShapeEllipse.halfWidth, hp1, hp2]
    · obtain ⟨z, hz, hzeq⟩ := e.exists_support_point hp0
      rw [← hzeq]
      exact hp z hz
  · intro hsup z hz
    exact (e.dot_le_supportFn hz p).trans hsup

lemma polarDualShape_toSet (e : ShapeEllipse) (hκ : 0 < originKappa e) :
    (polarDualShape e hκ).toSet = e.polarDualSet := by
  set κ := originKappa e
  have hd : 0 < e.det := e.det_pos
  have hd_ne : e.det ≠ 0 := ne_of_gt hd
  have hκ_ne : κ ≠ 0 := ne_of_gt hκ
  have hdet_κ : e.det * κ =
      e.det - (e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2) := by
    dsimp only [κ, originKappa]
    field_simp [hd_ne]
  ext p
  rw [(polarDualShape e hκ).mem_toSet_iff, mem_polarDualSet_iff_supportFn_le_one]
  set eD := polarDualShape e hκ
  have hquad_id :
      eD.s22 * (p.1 - eD.cx) ^ 2 - 2 * eD.s12 * (p.1 - eD.cx) * (p.2 - eD.cy) +
        eD.s11 * (p.2 - eD.cy) ^ 2 - eD.det =
      ((e.s11 * p.1 ^ 2 + 2 * e.s12 * p.1 * p.2 + e.s22 * p.2 ^ 2) -
        (1 - (e.cx * p.1 + e.cy * p.2)) ^ 2) / (κ ^ 2 * e.det) := by
    rw [show eD.det = 1 / (κ ^ 3 * e.det) from polarDualShape_det e hκ]
    dsimp only [eD, polarDualShape]
    change (e.s11 - e.cx ^ 2) / (κ ^ 2 * e.det) * (p.1 - -(e.s22 * e.cx - e.s12 * e.cy) / (κ * e.det)) ^ 2 -
        2 * (-(e.s12 - e.cx * e.cy) / (κ ^ 2 * e.det)) *
          (p.1 - -(e.s22 * e.cx - e.s12 * e.cy) / (κ * e.det)) *
          (p.2 - -(-e.s12 * e.cx + e.s11 * e.cy) / (κ * e.det)) +
        (e.s22 - e.cy ^ 2) / (κ ^ 2 * e.det) * (p.2 - -(-e.s12 * e.cx + e.s11 * e.cy) / (κ * e.det)) ^ 2 -
        1 / (κ ^ 3 * e.det) =
      ((e.s11 * p.1 ^ 2 + 2 * e.s12 * p.1 * p.2 + e.s22 * p.2 ^ 2) -
        (1 - (e.cx * p.1 + e.cy * p.2)) ^ 2) / (κ ^ 2 * e.det)
    set K := e.det * κ
    have hK_ne : K ≠ 0 := mul_ne_zero hd_ne hκ_ne
    have hK_eq : K = e.s11 * e.s22 - e.s12 ^ 2 -
        (e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2) := by
      rw [hdet_κ]; rfl
    have hpoly := poly_polar_quad e.s11 e.s12 e.s22 e.cx e.cy p.1 p.2
    dsimp only at hpoly
    rw [← hK_eq] at hpoly
    have hD_eq : e.s11 * e.s22 - e.s12 ^ 2 = e.det := rfl
    rw [hD_eq] at hpoly
    have h1 : κ * e.det = K := by dsimp only [K]; ring
    have h2 : κ ^ 2 * e.det = K ^ 2 / e.det := by dsimp only [K]; field_simp [hd_ne]
    have h3 : κ ^ 3 * e.det = K ^ 3 / e.det ^ 2 := by dsimp only [K]; field_simp [hd_ne]
    rw [h1, h2, h3]
    generalize hK_gen : K = K' at hK_ne hpoly ⊢
    field_simp [hd_ne, hK_ne]
    linear_combination hpoly
  have hiff1 :
      eD.s22 * (p.1 - eD.cx) ^ 2 - 2 * eD.s12 * (p.1 - eD.cx) * (p.2 - eD.cy) +
        eD.s11 * (p.2 - eD.cy) ^ 2 ≤ eD.det ↔
      e.s11 * p.1 ^ 2 + 2 * e.s12 * p.1 * p.2 + e.s22 * p.2 ^ 2 ≤
        (1 - (e.cx * p.1 + e.cy * p.2)) ^ 2 := by
    have hpos : 0 < κ ^ 2 * e.det := by positivity
    constructor
    · intro h
      have hdiv : ((e.s11 * p.1 ^ 2 + 2 * e.s12 * p.1 * p.2 + e.s22 * p.2 ^ 2) -
          (1 - (e.cx * p.1 + e.cy * p.2)) ^ 2) / (κ ^ 2 * e.det) ≤ 0 := by linarith [hquad_id]
      have hnum := mul_nonpos_of_nonpos_of_nonneg hdiv (le_of_lt hpos)
      rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hnum
      linarith
    · intro h
      have hdiv : ((e.s11 * p.1 ^ 2 + 2 * e.s12 * p.1 * p.2 + e.s22 * p.2 ^ 2) -
          (1 - (e.cx * p.1 + e.cy * p.2)) ^ 2) / (κ ^ 2 * e.det) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hpos)
      linarith [hquad_id]
  rw [hiff1]
  constructor
  · intro hq
    have hcs :
        (e.s11 * p.1 ^ 2 + 2 * e.s12 * p.1 * p.2 + e.s22 * p.2 ^ 2) *
          (e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2) -
          e.det * (p.1 * e.cx + p.2 * e.cy) ^ 2 =
        (e.s11 * p.1 * e.cy - e.s22 * p.2 * e.cx + e.s12 * (p.2 * e.cy - p.1 * e.cx)) ^ 2 := by
      unfold ShapeEllipse.det; ring
    have h1mκ : e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2 =
        e.det * (1 - κ) := by linarith [hdet_κ]
    have hcp_sq : (e.cx * p.1 + e.cy * p.2) ^ 2 ≤
        (1 - κ) * (e.s11 * p.1 ^ 2 + 2 * e.s12 * p.1 * p.2 + e.s22 * p.2 ^ 2) := by
      have : e.det * (p.1 * e.cx + p.2 * e.cy) ^ 2 ≤
          e.det * ((1 - κ) * (e.s11 * p.1 ^ 2 + 2 * e.s12 * p.1 * p.2 + e.s22 * p.2 ^ 2)) := by
        nlinarith [hcs, h1mκ, sq_nonneg (e.s11 * p.1 * e.cy - e.s22 * p.2 * e.cx +
          e.s12 * (p.2 * e.cy - p.1 * e.cx))]
      nlinarith
    have hκ_le : κ ≤ 1 := originKappa_le_one e
    have hcp_le : e.cx * p.1 + e.cy * p.2 ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hsq_lt : (1 - (e.cx * p.1 + e.cy * p.2)) ^ 2 < (e.cx * p.1 + e.cy * p.2) ^ 2 := by
        nlinarith
      nlinarith [e.quad_nonneg p]
    unfold ShapeEllipse.supportFn
    have hw : e.halfWidth p ≤ 1 - (e.cx * p.1 + e.cy * p.2) := by
      have hsq : (e.halfWidth p) ^ 2 ≤ (1 - (e.cx * p.1 + e.cy * p.2)) ^ 2 := by
        rw [e.halfWidth_sq]; exact hq
      nlinarith [Real.sqrt_nonneg (e.s11 * p.1 ^ 2 + 2 * e.s12 * p.1 * p.2 + e.s22 * p.2 ^ 2)]
    linarith
  · intro hsup
    unfold ShapeEllipse.supportFn at hsup
    have hw_nonneg : 0 ≤ e.halfWidth p := Real.sqrt_nonneg _
    have hle : e.halfWidth p ≤ 1 - (e.cx * p.1 + e.cy * p.2) := by linarith
    have hsq : (e.halfWidth p) ^ 2 ≤ (1 - (e.cx * p.1 + e.cy * p.2)) ^ 2 :=
      pow_le_pow_left₀ hw_nonneg hle 2
    rwa [e.halfWidth_sq] at hsq

/-! ### Main Proved Theorem for `C19` (`lem_6_1_boost_area`) -/

private lemma lem_6_1_part1
    (e : ShapeEllipse) (η : ℝ)
    (hη0 : 0 ≤ η) (hη : η ≤ (1 / 1000 : ℝ))
    (heB : e.toSet ⊆ unitDisk2D) (hnear : e.nearDisk η) :
    let δ := 1 - e.supportFn (0, 1)
    0 ≤ δ ∧
    (∃ eDual : ShapeEllipse,
      eDual.toSet = e.polarDualSet ∧
      δ ≤ eDual.supportFn (0, 1) - 1 ∧
      eDual.supportFn (0, 1) - 1 ≤ (1 + 20 * η) * δ) := by
  intro δ
  have hsup_01_le : e.supportFn (0, 1) ≤ 1 :=
    e.supportFn_le_one_of_subset_unitDisk heB (by norm_num)
  have hsup_01_ge : 1 - η ≤ e.supportFn (0, 1) :=
    e.supportFn_ge_one_sub_of_nearDisk hnear (by norm_num)
  have hsup_0m1_le : e.supportFn (0, -1) ≤ 1 :=
    e.supportFn_le_one_of_subset_unitDisk heB (by norm_num)
  have hsup_0m1_ge : 1 - η ≤ e.supportFn (0, -1) :=
    e.supportFn_ge_one_sub_of_nearDisk hnear (by norm_num)
  have hsup_10_le : e.supportFn (1, 0) ≤ 1 :=
    e.supportFn_le_one_of_subset_unitDisk heB (by norm_num)
  have hsup_10_ge : 1 - η ≤ e.supportFn (1, 0) :=
    e.supportFn_ge_one_sub_of_nearDisk hnear (by norm_num)
  have hsup_m10_le : e.supportFn (-1, 0) ≤ 1 :=
    e.supportFn_le_one_of_subset_unitDisk heB (by norm_num)
  have hsup_m10_ge : 1 - η ≤ e.supportFn (-1, 0) :=
    e.supportFn_ge_one_sub_of_nearDisk hnear (by norm_num)
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; linarith
  have hδη : δ ≤ η := by dsimp only [δ]; linarith
  have hcx_abs : |e.cx| ≤ η / 2 := by
    have hdiff : e.supportFn (1, 0) - e.supportFn (-1, 0) = 2 * e.cx := by
      simp [ShapeEllipse.supportFn, ShapeEllipse.halfWidth]; ring
    rw [abs_le]
    constructor <;> linarith
  have hcy_abs : |e.cy| ≤ η / 2 := by
    have hdiff : e.supportFn (0, 1) - e.supportFn (0, -1) = 2 * e.cy := by
      simp [ShapeEllipse.supportFn, ShapeEllipse.halfWidth]; ring
    rw [abs_le]
    constructor <;> linarith
  have hw10 := e.halfWidth_bounds_of_nearDisk heB hnear (u := (1, 0)) (by norm_num)
  have hw01 := e.halfWidth_bounds_of_nearDisk heB hnear (u := (0, 1)) (by norm_num)
  have hs11_sq : (e.halfWidth (1, 0)) ^ 2 = e.s11 := by rw [e.halfWidth_sq]; ring
  have hs22_sq : (e.halfWidth (0, 1)) ^ 2 = e.s22 := by rw [e.halfWidth_sq]; ring
  have hs11_hi : e.s11 ≤ 1 := by rw [← hs11_sq]; nlinarith only [hw10.1, hw10.2, hη0, hη]
  have hs22_hi : e.s22 ≤ 1 := by rw [← hs22_sq]; nlinarith only [hw01.1, hw01.2, hη0, hη]
  have hdet_b := e.det_bounds_of_nearDisk (by linarith) heB hnear
  have hs12_sq : e.s12 ^ 2 ≤ 1 - (1 - η) ^ 4 := by
    have : e.det = e.s11 * e.s22 - e.s12 ^ 2 := rfl
    nlinarith only [this, hdet_b.1, hs11_hi, hs22_hi, e.hs11, e.s22_pos]
  have hκ_pos : 0 < originKappa e := by
    unfold originKappa
    have hcx2 : e.cx ^ 2 ≤ (η / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcx_abs 2
    have hcy2 : e.cy ^ 2 ≤ (η / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcy_abs 2
    have hs12_abs : |e.s12| ≤ 1 := by
      have : e.s12 ^ 2 ≤ 1 := by nlinarith only [hs12_sq, hη0, hη, sq_nonneg η]
      nlinarith only [this, sq_abs e.s12]
    have hnum_le : e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2 ≤
        4 * (η / 2) ^ 2 := by
      have hcross : |e.s12 * e.cx * e.cy| ≤ 1 * (η / 2) * (η / 2) := by
        rw [abs_mul, abs_mul]
        have h1 : |e.s12| * |e.cx| ≤ 1 * (η / 2) :=
          mul_le_mul hs12_abs hcx_abs (abs_nonneg _) zero_le_one
        exact mul_le_mul h1 hcy_abs (abs_nonneg _) (by positivity)
      have hcross2 : -(2 * e.s12 * e.cx * e.cy) ≤ 2 * (η / 2) ^ 2 := by
        have := neg_le_abs (e.s12 * e.cx * e.cy)
        linarith only [this, hcross]
      nlinarith only [hcross2, hcx2, hcy2, hs11_hi, hs22_hi, sq_nonneg e.cx, sq_nonneg e.cy]
    have hdiv_lt : (e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2) / e.det < 1 := by
      rw [div_lt_one e.det_pos]
      have : (1 - η) ^ 4 > 4 * (η / 2) ^ 2 := by
        have h4 : (1 - η) ^ 4 = 1 - 4 * η + 6 * η ^ 2 - 4 * η ^ 3 + η ^ 4 := by ring
        nlinarith only [h4, hη0, hη, sq_nonneg η]
      linarith only [hnum_le, this, hdet_b.1]
    linarith only [hdiv_lt]
  refine ⟨hδ0, polarDualShape e hκ_pos, polarDualShape_toSet e hκ_pos, ?_, ?_⟩
  · -- Lower bound: `δ ≤ eDual.supportFn (0, 1) - 1`
    have h1mδ : 0 < 1 - δ := by linarith only [hη, hδη]
    set p0 : ℝ × ℝ := (0, 1 / (1 - δ))
    have hp0_mem : p0 ∈ (polarDualShape e hκ_pos).toSet := by
      rw [polarDualShape_toSet, mem_polarDualSet_iff_supportFn_le_one]
      have hscale : e.supportFn (0, 1 / (1 - δ)) = (1 / (1 - δ)) * e.supportFn (0, 1) := by
        unfold ShapeEllipse.supportFn ShapeEllipse.halfWidth
        have hpos : 0 ≤ 1 / (1 - δ) := by positivity
        have hsq : e.s11 * 0 ^ 2 + 2 * e.s12 * 0 * (1 / (1 - δ)) + e.s22 * (1 / (1 - δ)) ^ 2 =
            (1 / (1 - δ)) ^ 2 * (e.s11 * 0 ^ 2 + 2 * e.s12 * 0 * 1 + e.s22 * 1 ^ 2) := by ring
        rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos]
        ring
      rw [show p0 = (0, 1 / (1 - δ)) from rfl, hscale]
      have hsup_eq : e.supportFn (0, 1) = 1 - δ := by dsimp only [δ]; ring
      rw [hsup_eq, one_div, inv_mul_cancel₀ (ne_of_gt h1mδ)]
    have hdot := (polarDualShape e hκ_pos).dot_le_supportFn hp0_mem (0, 1)
    have hdot_eq : (0 : ℝ) * p0.1 + 1 * p0.2 = 1 / (1 - δ) := by simp [p0]
    rw [hdot_eq] at hdot
    have hge : 1 + δ ≤ 1 / (1 - δ) := by
      rw [le_div_iff₀ h1mδ]
      have : (1 + δ) * (1 - δ) = 1 - δ ^ 2 := by ring
      linarith only [this, sq_nonneg δ]
    linarith only [hdot, hge]
  · -- Upper bound: `eDual.supportFn (0, 1) - 1 ≤ (1 + 20 * η) * δ`
    have h12 : e.toSet ⊆ unitDiskShape.toSet := by rw [unitDiskShape_toSet]; exact heB
    have h2B : unitDiskShape.toSet ⊆ unitDisk2D := by rw [unitDiskShape_toSet]
    have hdv := lem_2_4_deriv_val_proved.2 e unitDiskShape η hη0 (by linarith only [hη]) h12 h2B hnear
      (unitDiskShape_nearDisk hη0) (Real.pi / 2)
    have hf_eq : (fun θ => unitDiskShape.supportFn (Real.cos θ, Real.sin θ) -
          e.supportFn (Real.cos θ, Real.sin θ)) =
        fun θ => 1 - e.supportFn (Real.cos θ, Real.sin θ) := by
      funext θ; rw [unitDiskShape_supportFn_cos_sin]
    rw [hf_eq] at hdv
    have hval_pi2 : 1 - e.supportFn (Real.cos (Real.pi / 2), Real.sin (Real.pi / 2)) = δ := by
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hderiv_pi2 :
        deriv (fun θ => 1 - e.supportFn (Real.cos θ, Real.sin θ)) (Real.pi / 2) =
          e.cx + e.s12 / Real.sqrt e.s22 := by
      have hd := (hasDerivAt_const (Real.pi / 2) (1 : ℝ)).fun_sub
        (e.hasDerivAt_supportTheta (Real.pi / 2))
      rw [hd.deriv]
      have hq : e.quadTheta (Real.pi / 2) = e.s22 := by
        unfold ShapeEllipse.quadTheta
        rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
        ring
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two, hq]
      have hs22_ne : Real.sqrt e.s22 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr e.s22_pos)
      field_simp [hs22_ne]
      ring
    set xN := e.cx + e.s12 / Real.sqrt e.s22
    have hxN_le : |xN| ≤ Real.sqrt (20 * η * δ) := by
      have h2 := hdv.2
      dsimp only at h2
      rw [hval_pi2, hderiv_pi2] at h2
      exact h2
    have hxN_sq : xN ^ 2 ≤ 20 * η * δ := by
      have h1 : |xN| ^ 2 ≤ Real.sqrt (20 * η * δ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hxN_le 2
      rw [sq_abs, Real.sq_sqrt (by positivity)] at h1
      exact h1
    set Δ := 12 * η * δ
    set r0 := 1 - (1 + 12 * η) * δ
    have hr0_pos : 0 < r0 := by dsimp only [r0]; nlinarith only [hη0, hη, hδ0, hδη]
    have hsqrt_s22_pos : 0 < Real.sqrt e.s22 := Real.sqrt_pos.mpr e.s22_pos
    have hsqrt_s22_ne : Real.sqrt e.s22 ≠ 0 := ne_of_gt hsqrt_s22_pos
    have hsqrt_s22_sq : Real.sqrt e.s22 ^ 2 = e.s22 := Real.sq_sqrt (le_of_lt e.s22_pos)
    have hsqrt_s22_eq : Real.sqrt e.s22 = e.halfWidth (0, 1) := by
      unfold ShapeEllipse.halfWidth; congr 1; ring
    have hsqrt_s22_hi : Real.sqrt e.s22 ≤ 1 := by rw [hsqrt_s22_eq]; exact hw01.2
    have hyN_eq : e.cy + Real.sqrt e.s22 = 1 - δ := by
      dsimp only [δ]
      have : e.supportFn (0, 1) = e.cy + Real.sqrt e.s22 := by
        simp [ShapeEllipse.supportFn, ShapeEllipse.halfWidth]
      linarith only [this]
    have hr0_mem : (0, r0) ∈ e.toSet := by
      rw [e.mem_toSet_iff]
      have hr0_sub : r0 - e.cy = Real.sqrt e.s22 - Δ := by
        dsimp only [r0, Δ]; linarith only [hyN_eq]
      have hcx_eq : e.cx = xN - e.s12 / Real.sqrt e.s22 := by dsimp only [xN]; ring
      have hpoly :
          e.s22 * (0 - e.cx) ^ 2 - 2 * e.s12 * (0 - e.cx) * (r0 - e.cy) +
            e.s11 * (r0 - e.cy) ^ 2 - e.det =
          e.s22 * xN ^ 2 - 2 * (e.det / Real.sqrt e.s22 + e.s12 * xN) * Δ + e.s11 * Δ ^ 2 := by
        rw [hr0_sub, hcx_eq]
        unfold ShapeEllipse.det
        generalize hs_gen : Real.sqrt e.s22 = s at hsqrt_s22_ne hsqrt_s22_sq ⊢
        rw [← hsqrt_s22_sq]
        field_simp [hsqrt_s22_ne]
        ring
      have hs12_xN_abs : |e.s12 * xN| ≤ 1 / 100 := by
        have hs12_le : e.s12 ^ 2 ≤ 4 * η := by
          have : 1 - (1 - η) ^ 4 = η * (4 - 6 * η + 4 * η ^ 2 - η ^ 3) := by ring
          nlinarith only [hs12_sq, this, hη0, hη, sq_nonneg η]
        have hxN_le2 : xN ^ 2 ≤ 20 * η ^ 2 := by nlinarith only [hxN_sq, hη0, hδη]
        have hprod : (e.s12 * xN) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
          have h1 : (e.s12 * xN) ^ 2 = e.s12 ^ 2 * xN ^ 2 := by ring
          have h2 : e.s12 ^ 2 * xN ^ 2 ≤ (4 * η) * (20 * η ^ 2) :=
            mul_le_mul hs12_le hxN_le2 (sq_nonneg xN) (by linarith only [hη0])
          nlinarith only [h1, h2, hη0, hη, sq_nonneg η]
        nlinarith only [hprod, sq_abs (e.s12 * xN)]
      have hdet_div_ge : (99 / 100 : ℝ) ≤ e.det / Real.sqrt e.s22 := by
        rw [le_div_iff₀ hsqrt_s22_pos]
        have h1 : (99 / 100 : ℝ) ≤ (1 - η) ^ 4 := by
          have : (1 - η) ^ 4 = 1 - 4 * η + 6 * η ^ 2 - 4 * η ^ 3 + η ^ 4 := by ring
          nlinarith only [this, hη0, hη, sq_nonneg η]
        nlinarith only [h1, hdet_b.1, hsqrt_s22_hi]
      have hlin_coeff : (98 / 100 : ℝ) ≤ e.det / Real.sqrt e.s22 + e.s12 * xN := by
        have := (abs_le.mp hs12_xN_abs).1
        linarith only [this, hdet_div_ge]
      have hΔ_nonneg : 0 ≤ Δ := by dsimp only [Δ]; positivity
      have hΔ_le : Δ ≤ 1 / 100 := by dsimp only [Δ]; nlinarith only [hη0, hη, hδ0, hδη]
      have hF_le : e.s22 * xN ^ 2 - 2 * (e.det / Real.sqrt e.s22 + e.s12 * xN) * Δ +
          e.s11 * Δ ^ 2 ≤ 0 := by
        have h1 : e.s22 * xN ^ 2 ≤ 20 * η * δ := by nlinarith only [hs22_hi, hxN_sq, sq_nonneg xN]
        have h2 : e.s11 * Δ ^ 2 ≤ (1 / 100 : ℝ) * Δ := by
          nlinarith only [hs11_hi, hΔ_nonneg, hΔ_le, sq_nonneg Δ]
        have h3 : (98 / 100 : ℝ) * Δ ≤ (e.det / Real.sqrt e.s22 + e.s12 * xN) * Δ := by
          nlinarith only [hlin_coeff, hΔ_nonneg]
        dsimp only [Δ] at h2 h3 ⊢
        nlinarith only [h1, h2, h3, hη0, hδ0]
      linarith only [hpoly, hF_le]
    obtain ⟨p, hp_mem, hp_eq⟩ := (polarDualShape e hκ_pos).exists_support_point (u := (0, 1))
      (by norm_num)
    rw [polarDualShape_toSet] at hp_mem
    have hp_le := hp_mem (0, r0) hr0_mem
    have hsup_le : (polarDualShape e hκ_pos).supportFn (0, 1) ≤ 1 / r0 := by
      rw [← hp_eq, le_div_iff₀ hr0_pos]
      linarith only [hp_le]
    have hinv_le : 1 / r0 - 1 ≤ (1 + 20 * η) * δ := by
      have hsub : 1 / r0 - 1 = (1 + 12 * η) * δ / r0 := by
        have hr0_ne : r0 ≠ 0 := ne_of_gt hr0_pos
        field_simp [hr0_ne]
        dsimp only [r0]; ring
      rw [hsub, div_le_iff₀ hr0_pos]
      have hcoef : 1 + 12 * η ≤ (1 + 20 * η) * r0 := by
        dsimp only [r0]
        have h1 : (1 + 12 * η) * δ ≤ (1 + 12 * η) * η := by nlinarith only [hη0, hδη]
        have h2 : 1 - (1 + 12 * η) * η ≤ 1 - (1 + 12 * η) * δ := by linarith only [h1]
        have h3 : 1 + 12 * η ≤ (1 + 20 * η) * (1 - (1 + 12 * η) * η) := by
          have : (1 + 20 * η) * (1 - (1 + 12 * η) * η) - (1 + 12 * η) =
              η * (7 - 32 * η - 240 * η ^ 2) := by ring
          nlinarith only [this, hη0, hη, sq_nonneg η]
        nlinarith only [h2, h3, hη0]
      nlinarith only [hcoef, hδ0]
    linarith only [hsup_le, hinv_le]

private lemma lem_6_1_part2
    (e : ShapeEllipse) (η : ℝ)
    (hη0 : 0 ≤ η) (hη : η ≤ (1 / 1000 : ℝ))
    (heB : e.toSet ⊆ unitDisk2D) (hnear : e.nearDisk η) :
    let δ := 1 - e.supportFn (0, 1)
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ Real.sqrt (2 * η) →
      ∃ e' : ShapeEllipse,
        e'.toSet = boostPoint ρ '' e.toSet ∧
        e'.toSet ⊆ unitDisk2D ∧
        e'.area = e.area / (boostGamma ρ e) ^ ((3 : ℝ) / 2) ∧
        (95 / 100 : ℝ) * (Real.pi / (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ) ^ ((3 : ℝ) / 2)) ≤ e'.area ∧
        e'.area ≤
          (105 / 100 : ℝ) * (Real.pi / (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ) ^ ((3 : ℝ) / 2)) := by
  intro δ ρ hρ0 hρ_le
  have hsup_01_le : e.supportFn (0, 1) ≤ 1 :=
    e.supportFn_le_one_of_subset_unitDisk heB (by norm_num)
  have hsup_01_ge : 1 - η ≤ e.supportFn (0, 1) :=
    e.supportFn_ge_one_sub_of_nearDisk hnear (by norm_num)
  have hsup_0m1_le : e.supportFn (0, -1) ≤ 1 :=
    e.supportFn_le_one_of_subset_unitDisk heB (by norm_num)
  have hsup_0m1_ge : 1 - η ≤ e.supportFn (0, -1) :=
    e.supportFn_ge_one_sub_of_nearDisk hnear (by norm_num)
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; linarith
  have hcy_abs : |e.cy| ≤ η / 2 := by
    have hdiff : e.supportFn (0, 1) - e.supportFn (0, -1) = 2 * e.cy := by
      simp [ShapeEllipse.supportFn, ShapeEllipse.halfWidth]; ring
    rw [abs_le]
    constructor <;> linarith
  have hw01 := e.halfWidth_bounds_of_nearDisk heB hnear (u := (0, 1)) (by norm_num)
  have hs22_sq : (e.halfWidth (0, 1)) ^ 2 = e.s22 := by rw [e.halfWidth_sq]; ring
  have hs22_lo : (1 - η) ^ 2 ≤ e.s22 := by rw [← hs22_sq]; nlinarith only [hw01.1, hη0, hη]
  have hs22_hi : e.s22 ≤ 1 := by rw [← hs22_sq]; nlinarith only [hw01.1, hw01.2, hη0, hη]
  have hdet_b := e.det_bounds_of_nearDisk (by linarith) heB hnear
  have hcore := lem_2_1_dual_quartic_core_proved.2.2.2.2.2 e ρ heB hρ0
  obtain ⟨hγ_pos, e', he'_set, he'_B, _, he'_area⟩ := hcore
  set B := 1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ
  have hB_ge1 : 1 ≤ B := by
    have h0 : 0 ≤ (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ := by positivity
    dsimp only [B]; linarith only [h0]
  have hB_pos : 0 < B := by linarith
  have hρ2_le : ρ ^ 2 ≤ 2 * η := by
    have hsq : ρ ^ 2 ≤ Real.sqrt (2 * η) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hρ0) hρ_le 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hA0_eq : dualCoeff0 e = δ * (1 + e.supportFn (0, -1)) := by
    have hfac := (lem_2_1_dual_quartic_core_proved.1 e heB 0).1
    have hpoly := (lem_2_1_dual_quartic_core_proved.1 e heB 0).2.2.2.2
    have hu0 : uStereo 0 = (0, 1) := by unfold uStereo; norm_num
    rw [hu0] at hfac
    simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero, one_pow, one_mul,
      mul_zero, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 4 ≠ 0)] at hfac hpoly
    dsimp only [δ]
    have hneg : (-(0 : ℝ), -(1 : ℝ)) = (0, -1) := by ext <;> norm_num
    rw [hneg] at hfac
    linarith
  have hA0_lo : (2 - η) * δ ≤ dualCoeff0 e := by
    rw [hA0_eq]; nlinarith only [hsup_0m1_ge, hδ0]
  have hA0_hi : dualCoeff0 e ≤ 2 * δ := by
    rw [hA0_eq]; nlinarith only [hsup_0m1_le, hδ0]
  have hA4_lo : 0 ≤ dualCoeff4 e := dualCoeff4_nonneg e heB
  have hA4_hi : dualCoeff4 e ≤ 2 * η := by
    have hsup : e.supportFn (0, -1) = -e.cy + Real.sqrt e.s22 := by
      simp [ShapeEllipse.supportFn, ShapeEllipse.halfWidth]
    have hsqrt_sq : Real.sqrt e.s22 ^ 2 = e.s22 := Real.sq_sqrt (le_of_lt e.s22_pos)
    have hfac : dualCoeff4 e = (1 - e.supportFn (0, -1)) * (1 + e.supportFn (0, 1)) := by
      unfold dualCoeff4
      have hsup2 : e.supportFn (0, 1) = e.cy + Real.sqrt e.s22 := by
        simp [ShapeEllipse.supportFn, ShapeEllipse.halfWidth]
      rw [hsup, hsup2]
      nlinarith only [hsqrt_sq]
    rw [hfac]
    nlinarith only [hsup_0m1_ge, hsup_0m1_le, hsup_01_le, hsup_01_ge, hη0]
  have hmid_lo : 1 - 2 * η ≤ (1 / 2 : ℝ) * (1 - e.cy ^ 2 + e.s22) := by
    have hcy2 : e.cy ^ 2 ≤ (η / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcy_abs 2
    nlinarith only [hcy2, hs22_lo, hη0, hη, sq_nonneg η]
  have hmid_hi : (1 / 2 : ℝ) * (1 - e.cy ^ 2 + e.s22) ≤ 1 := by
    nlinarith only [hs22_hi, sq_nonneg e.cy]
  have hterm4_hi : (1 / 4 : ℝ) * ρ ^ 2 * dualCoeff4 e ≤ η ^ 2 := by
    have : (1 / 4 : ℝ) * ρ ^ 2 * dualCoeff4 e ≤ (1 / 4 : ℝ) * (2 * η) * (2 * η) := by
      nlinarith only [hρ2_le, hA4_lo, hA4_hi, hη0, sq_nonneg ρ]
    linarith only [this]
  have hγ_lo : (1 - 2 * η) * B ≤ boostGamma ρ e := by
    unfold boostGamma
    have h1 : (1 - 2 * η) * ((1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ) ≤
        (1 / 4 : ℝ) * ρ⁻¹ ^ 2 * dualCoeff0 e := by
      have hpos : 0 ≤ (1 / 4 : ℝ) * ρ⁻¹ ^ 2 := by positivity
      have h2 : (1 - 2 * η) * (2 * δ) ≤ dualCoeff0 e := by nlinarith only [hA0_lo, hη0, hδ0]
      nlinarith only [hpos, h2]
    have h3 : 0 ≤ (1 / 4 : ℝ) * ρ ^ 2 * dualCoeff4 e := by positivity
    dsimp only [B]
    linarith only [h1, hmid_lo, h3]
  have hγ_hi : boostGamma ρ e ≤ (1 + η) * B := by
    unfold boostGamma
    have h1 : (1 / 4 : ℝ) * ρ⁻¹ ^ 2 * dualCoeff0 e ≤ (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ := by
      have hpos : 0 ≤ (1 / 4 : ℝ) * ρ⁻¹ ^ 2 := by positivity
      nlinarith only [hpos, hA0_hi]
    have hη2 : η ^ 2 ≤ η := by nlinarith only [hη0, hη]
    dsimp only [B]
    have h0 : 0 ≤ (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ := by positivity
    nlinarith only [h1, hmid_hi, hterm4_hi, hη2, hη0, h0]
  have harea_lo : Real.pi * (1 - η) ^ 2 ≤ e.area := by
    unfold ShapeEllipse.area
    have hsq : (1 - η) ^ 2 ≤ Real.sqrt e.det := by
      have h1 : Real.sqrt ((1 - η) ^ 4) ≤ Real.sqrt e.det := Real.sqrt_le_sqrt hdet_b.1
      have h2 : Real.sqrt ((1 - η) ^ 4) = (1 - η) ^ 2 := by
        rw [show (1 - η) ^ 4 = ((1 - η) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
      linarith only [h1, h2]
    nlinarith only [hsq, Real.pi_pos]
  have harea_hi : e.area ≤ Real.pi := by
    unfold ShapeEllipse.area
    have hsq : Real.sqrt e.det ≤ 1 := by
      calc Real.sqrt e.det ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hdet_b.2
        _ = 1 := Real.sqrt_one
    nlinarith only [hsq, Real.pi_pos]
  have hB_rpow_pos : 0 < B ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hB_pos _
  have hγ_rpow_pos : 0 < (boostGamma ρ e) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hγ_pos _
  have h1m2η_pos : 0 < 1 - 2 * η := by linarith only [hη]
  have h1pη_ge1 : 1 ≤ 1 + η := by linarith only [hη0]
  have hγ_rpow_lo : (1 - 2 * η) ^ 2 * B ^ ((3 : ℝ) / 2) ≤ (boostGamma ρ e) ^ ((3 : ℝ) / 2) := by
    have h1 : ((1 - 2 * η) * B) ^ ((3 : ℝ) / 2) ≤ (boostGamma ρ e) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) hγ_lo (by norm_num)
    rw [Real.mul_rpow (le_of_lt h1m2η_pos) (le_of_lt hB_pos)] at h1
    have h2 : (1 - 2 * η) ^ ((2 : ℝ)) ≤ (1 - 2 * η) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge h1m2η_pos (by linarith only [hη0]) (by norm_num)
    rw [show (1 - 2 * η) ^ ((2 : ℝ)) = (1 - 2 * η) ^ 2 by norm_cast] at h2
    nlinarith only [h1, h2, hB_rpow_pos]
  have hγ_rpow_hi : (boostGamma ρ e) ^ ((3 : ℝ) / 2) ≤ (1 + η) ^ 2 * B ^ ((3 : ℝ) / 2) := by
    have h1 : (boostGamma ρ e) ^ ((3 : ℝ) / 2) ≤ ((1 + η) * B) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (le_of_lt hγ_pos) hγ_hi (by norm_num)
    rw [Real.mul_rpow (by linarith only [hη0]) (le_of_lt hB_pos)] at h1
    have h2 : (1 + η) ^ ((3 : ℝ) / 2) ≤ (1 + η) ^ ((2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h1pη_ge1 (by norm_num)
    rw [show (1 + η) ^ ((2 : ℝ)) = (1 + η) ^ 2 by norm_cast] at h2
    nlinarith only [h1, h2, hB_rpow_pos]
  refine ⟨e', he'_set, he'_B, he'_area, ?_, ?_⟩
  · rw [he'_area]
    have hnum : (95 / 100 : ℝ) * (1 + η) ^ 2 ≤ (1 - η) ^ 2 := by
      nlinarith only [hη0, hη, sq_nonneg η]
    have hstep1 : Real.pi * (1 - η) ^ 2 / ((1 + η) ^ 2 * B ^ ((3 : ℝ) / 2)) ≤
        e.area / (boostGamma ρ e) ^ ((3 : ℝ) / 2) := by
      rw [div_le_div_iff₀ (by positivity) hγ_rpow_pos]
      have h1 : Real.pi * (1 - η) ^ 2 * (boostGamma ρ e) ^ ((3 : ℝ) / 2) ≤
          Real.pi * (1 - η) ^ 2 * ((1 + η) ^ 2 * B ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hγ_rpow_hi (mul_nonneg (le_of_lt Real.pi_pos) (sq_nonneg _))
      have h2 : Real.pi * (1 - η) ^ 2 * ((1 + η) ^ 2 * B ^ ((3 : ℝ) / 2)) ≤
          e.area * ((1 + η) ^ 2 * B ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right harea_lo (mul_nonneg (sq_nonneg _) (le_of_lt hB_rpow_pos))
      linarith only [h1, h2]
    have hstep2 : (95 / 100 : ℝ) * (Real.pi / B ^ ((3 : ℝ) / 2)) ≤
        Real.pi * (1 - η) ^ 2 / ((1 + η) ^ 2 * B ^ ((3 : ℝ) / 2)) := by
      rw [show (95 / 100 : ℝ) * (Real.pi / B ^ ((3 : ℝ) / 2)) =
        ((95 / 100 : ℝ) * Real.pi) / B ^ ((3 : ℝ) / 2) by ring]
      rw [div_le_div_iff₀ hB_rpow_pos (by positivity)]
      have hmul : (95 / 100 : ℝ) * (1 + η) ^ 2 * (Real.pi * B ^ ((3 : ℝ) / 2)) ≤
          (1 - η) ^ 2 * (Real.pi * B ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hnum (mul_nonneg (le_of_lt Real.pi_pos) (le_of_lt hB_rpow_pos))
      linarith only [hmul]
    linarith only [hstep1, hstep2]
  · rw [he'_area]
    have hnum : (1 : ℝ) ≤ (105 / 100 : ℝ) * (1 - 2 * η) ^ 2 := by
      nlinarith only [hη0, hη, sq_nonneg η]
    have hstep1 : e.area / (boostGamma ρ e) ^ ((3 : ℝ) / 2) ≤
        Real.pi / ((1 - 2 * η) ^ 2 * B ^ ((3 : ℝ) / 2)) := by
      rw [div_le_div_iff₀ hγ_rpow_pos (by positivity)]
      have h1 : e.area * ((1 - 2 * η) ^ 2 * B ^ ((3 : ℝ) / 2)) ≤
          Real.pi * ((1 - 2 * η) ^ 2 * B ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right harea_hi (mul_nonneg (sq_nonneg _) (le_of_lt hB_rpow_pos))
      have h2 : Real.pi * ((1 - 2 * η) ^ 2 * B ^ ((3 : ℝ) / 2)) ≤
          Real.pi * (boostGamma ρ e) ^ ((3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hγ_rpow_lo (le_of_lt Real.pi_pos)
      linarith only [h1, h2]
    have hstep2 : Real.pi / ((1 - 2 * η) ^ 2 * B ^ ((3 : ℝ) / 2)) ≤
        (105 / 100 : ℝ) * (Real.pi / B ^ ((3 : ℝ) / 2)) := by
      rw [show (105 / 100 : ℝ) * (Real.pi / B ^ ((3 : ℝ) / 2)) =
        ((105 / 100 : ℝ) * Real.pi) / B ^ ((3 : ℝ) / 2) by ring]
      rw [div_le_div_iff₀ (by positivity) hB_rpow_pos]
      have hmul : (1 : ℝ) * (Real.pi * B ^ ((3 : ℝ) / 2)) ≤
          (105 / 100 : ℝ) * (1 - 2 * η) ^ 2 * (Real.pi * B ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hnum (mul_nonneg (le_of_lt Real.pi_pos) (le_of_lt hB_rpow_pos))
      linarith only [hmul]
    linarith only [hstep1, hstep2]

/-- Proved `C19` (`EllipseOrders.Paper.lem_6_1_boost_area`). -/
theorem lem_6_1_boost_area_proved
    (e : ShapeEllipse) (η : ℝ)
    (hη0 : 0 ≤ η) (hη : η ≤ (1 / 1000 : ℝ))
    (heB : e.toSet ⊆ unitDisk2D) (hnear : e.nearDisk η) :
    let δ := 1 - e.supportFn (0, 1)
    0 ≤ δ ∧
    (∃ eDual : ShapeEllipse,
      eDual.toSet = e.polarDualSet ∧
      δ ≤ eDual.supportFn (0, 1) - 1 ∧
      eDual.supportFn (0, 1) - 1 ≤ (1 + 20 * η) * δ) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ ≤ Real.sqrt (2 * η) →
      ∃ e' : ShapeEllipse,
        e'.toSet = boostPoint ρ '' e.toSet ∧
        e'.toSet ⊆ unitDisk2D ∧
        e'.area = e.area / (boostGamma ρ e) ^ ((3 : ℝ) / 2) ∧
        (95 / 100 : ℝ) * (Real.pi / (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ) ^ ((3 : ℝ) / 2)) ≤ e'.area ∧
        e'.area ≤
          (105 / 100 : ℝ) * (Real.pi / (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ) ^ ((3 : ℝ) / 2))) :=
  let h1 := lem_6_1_part1 e η hη0 hη heB hnear
  ⟨h1.1, h1.2, lem_6_1_part2 e η hη0 hη heB hnear⟩

end EllipseOrders.Proofs.BoostArea
