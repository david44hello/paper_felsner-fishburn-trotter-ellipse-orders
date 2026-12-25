module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.UltraField
public import EllipseOrders.Proofs.EllipseHelpers
public import EllipseOrders.Proofs.MultiAxisLemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section

/-!
# Planar Ellipses over Iterated Real Ultraproducts (`ShapeEllipseU T`)

Core geometric layer shared by Phase 2 Track A (Sections 3--4) and Track B (Section 5):
- `ShapeEllipseU T`: non-degenerate closed filled ellipses over any `T : UltraTree`
  (exact bijection with `ShapeEllipse` at `T = .real`, coordinatewise `mkEllipseU`/`repEllipseU`
  at `T = .ultra F U`, with `toSet_subset_mkEllipseU_iff` and zero-Tarski--Seidenberg
  `Filter.Eventually` finite-grid pullback).
- Transferred ellipse geometry over every `T : UltraTree`: `toSet`, `supportFn`, `halfWidth`,
  `area`, `aMin`, `aMax`, `muMax` (exact algebraic formula), `affineMap`, `northNorm` (`T_np`),
  `rotate`, `dualQuartic`, `dualCoeff0..4`, `nearDisk`.
- Transferred calculus & optimization helpers over every `T : UltraTree`:
  - explicit algebraic support derivatives `supportDeriv1`..`supportDeriv4` and `curvRadius`,
  - `exists_min_supportDiffU` (global minimizer on `[a, b]` + Fermat stationarity on `(a, b)`),
  - `taylor2_boundsU` (exact 2nd-order Taylor sandwich on `[a, b]`),
  - `deriv_and_sqrt_lipschitzU` (`|f'| ≤ √(2 M f)` and `|√f(θ₂) - √f(θ₁)| ≤ √(M/2)|θ₂ - θ₁|`).
- Transferred Section 5 lemma `lem_5_10_angle_bound_ultra`.
-/

namespace EllipseOrders

open Filter UltraTree

@[simp] lemma mkU_ofNat {F : ℕ → UltraTree} {U : Ultrafilter ℕ} (k : ℕ) [k.AtLeastTwo] :
    (OfNat.ofNat k : (UltraTree.ultra F U).carrier) =
      mkU (U := U) (fun _ => OfNat.ofNat k) := by
  have h1 : (OfNat.ofNat k : (UltraTree.ultra F U).carrier) = (k : (UltraTree.ultra F U).carrier) :=
    rfl
  rw [h1, mkU_natCast]
  rfl

/-! ### Part 1: `ShapeEllipseU T`, Operations, and Real Equivalence -/

/-- Closed unit disk `B²_T = {(x, y) ∈ T² : x² + y² ≤ 1}`. -/
def unitDisk2DU (T : UltraTree) : Set (T.carrier × T.carrier) :=
  {p : T.carrier × T.carrier | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

/-- Closed filled ellipse with center `(cx, cy)` and inverse-shape matrix `[[a11, a12], [a12, a22]]`. -/
def ellipseSetU (T : UltraTree) (cx cy a11 a12 a22 : T.carrier) : Set (T.carrier × T.carrier) :=
  {p : T.carrier × T.carrier |
    a11 * (p.1 - cx) ^ 2 + 2 * a12 * (p.1 - cx) * (p.2 - cy) + a22 * (p.2 - cy) ^ 2 ≤ 1}

/-- Non-degenerate filled planar ellipse over `T : UltraTree` parametrized by center `(cx, cy)`
and symmetric positive-definite shape matrix `Σ = [[s11, s12], [s12, s22]]`. -/
structure ShapeEllipseU (T : UltraTree) where
  cx : T.carrier
  cy : T.carrier
  s11 : T.carrier
  s12 : T.carrier
  s22 : T.carrier
  hs11 : 0 < s11
  hdet : 0 < s11 * s22 - s12 ^ 2

namespace ShapeEllipseU

variable {T : UltraTree}

@[ext] lemma ext {e₁ e₂ : ShapeEllipseU T}
    (hcx : e₁.cx = e₂.cx) (hcy : e₁.cy = e₂.cy)
    (hs11 : e₁.s11 = e₂.s11) (hs12 : e₁.s12 = e₂.s12) (hs22 : e₁.s22 = e₂.s22) :
    e₁ = e₂ := by
  cases e₁; cases e₂; simp only [mk.injEq]; exact ⟨hcx, hcy, hs11, hs12, hs22⟩

/-- Determinant `det Σ = s11 s22 - s12² > 0`. -/
def det (e : ShapeEllipseU T) : T.carrier :=
  e.s11 * e.s22 - e.s12 ^ 2

/-- Trace `tr Σ = s11 + s22`. -/
def trace (e : ShapeEllipseU T) : T.carrier :=
  e.s11 + e.s22

lemma det_pos (e : ShapeEllipseU T) : 0 < e.det := e.hdet

lemma s22_pos (e : ShapeEllipseU T) : 0 < e.s22 := by
  have h1 : 0 ≤ e.s12 ^ 2 := sq_nonneg e.s12
  have h2 : 0 < e.s11 * e.s22 := by
    have := e.hdet; linarith
  by_contra hle
  have hle' : e.s22 ≤ 0 := le_of_not_gt hle
  have hmul : e.s11 * e.s22 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt e.hs11) hle'
  linarith

/-- Underlying filled subset `E = {z ∈ T² : (z - c)ᵀ Σ⁻¹ (z - c) ≤ 1}`. -/
def toSet (e : ShapeEllipseU T) : Set (T.carrier × T.carrier) :=
  ellipseSetU T e.cx e.cy (e.s22 / e.det) (-e.s12 / e.det) (e.s11 / e.det)

/-- Algebraic area `Area_T(E) = π √(det Σ)`. -/
def area (e : ShapeEllipseU T) : T.carrier :=
  piU T * sqrtU T e.det

/-- Quadratic form `uᵀ Σ u`. -/
def quadForm (e : ShapeEllipseU T) (u : T.carrier × T.carrier) : T.carrier :=
  e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2

/-- Half-width `w_E(u) = √(uᵀ Σ u)`. -/
def halfWidth (e : ShapeEllipseU T) (u : T.carrier × T.carrier) : T.carrier :=
  sqrtU T (e.quadForm u)

/-- Support function `h_E(u) = ⟨c, u⟩ + w_E(u)`. -/
def supportFn (e : ShapeEllipseU T) (u : T.carrier × T.carrier) : T.carrier :=
  e.cx * u.1 + e.cy * u.2 + e.halfWidth u

/-- Angular support function `h_E(cos θ, sin θ)`. -/
def supportTheta (e : ShapeEllipseU T) (θ : T.carrier) : T.carrier :=
  e.supportFn (cosU T θ, sinU T θ)

/-- Near-disk condition `d_H(E, B²_T) ≤ η`. -/
def nearDisk (e : ShapeEllipseU T) (η : T.carrier) : Prop :=
  ∀ θ : T.carrier, |e.supportTheta θ - 1| ≤ η

/-- Smaller semi-axis `a_min(E) = √(λ_min(Σ))`. -/
def aMin (e : ShapeEllipseU T) : T.carrier :=
  sqrtU T ((e.trace - sqrtU T ((e.s11 - e.s22) ^ 2 + 4 * e.s12 ^ 2)) / 2)

/-- Larger semi-axis `a_max(E) = √(λ_max(Σ))`. -/
def aMax (e : ShapeEllipseU T) : T.carrier :=
  sqrtU T ((e.trace + sqrtU T ((e.s11 - e.s22) ^ 2 + 4 * e.s12 ^ 2)) / 2)

/-- Polar dual `E° = {p ∈ T² : ∀ z ∈ E, ⟨p, z⟩ ≤ 1}`. -/
def polarDualSet (e : ShapeEllipseU T) : Set (T.carrier × T.carrier) :=
  {p : T.carrier × T.carrier | ∀ z ∈ e.toSet, p.1 * z.1 + p.2 * z.2 ≤ 1}

/-- Closed unit disk as a `ShapeEllipseU T`. -/
def unitDisk (T : UltraTree) : ShapeEllipseU T where
  cx := 0
  cy := 0
  s11 := 1
  s12 := 0
  s22 := 1
  hs11 := zero_lt_one
  hdet := by norm_num

lemma unitDisk_toSet (T : UltraTree) : (unitDisk T).toSet = unitDisk2DU T := by
  ext ⟨x, y⟩
  simp [toSet, unitDisk, ellipseSetU, unitDisk2DU, det]

/-- Exact algebraic maximal-width ratio `μ_max(e₁ ⊂ e₂) = √(λ_max(Σ₂⁻¹ Σ₁))`. -/
def muMax (e₁ e₂ : ShapeEllipseU T) : T.carrier :=
  let t12 := e₁.s11 * e₂.s22 + e₁.s22 * e₂.s11 - 2 * e₁.s12 * e₂.s12
  sqrtU T ((t12 + sqrtU T (t12 ^ 2 - 4 * e₁.det * e₂.det)) / (2 * e₂.det))

/-- Stereographic unit normal `u(w) = (2w/(1+w²), (1-w²)/(1+w²))`. -/
def uStereoU (T : UltraTree) (w : T.carrier) : T.carrier × T.carrier :=
  (2 * w / (1 + w ^ 2), (1 - w ^ 2) / (1 + w ^ 2))

/-- Exact dual quartic `Q_E(w) = (1 + w²)² ((1 - ⟨c, u(w)⟩)² - u(w)ᵀ Σ u(w))`. -/
def dualQuartic (e : ShapeEllipseU T) (w : T.carrier) : T.carrier :=
  let u := uStereoU T w
  (1 + w ^ 2) ^ 2 * ((1 - (e.cx * u.1 + e.cy * u.2)) ^ 2 - e.quadForm u)

def dualCoeff0 (e : ShapeEllipseU T) : T.carrier := (1 - e.cy) ^ 2 - e.s22
def dualCoeff1 (e : ShapeEllipseU T) : T.carrier := -4 * e.cx * (1 - e.cy) - 4 * e.s12
def dualCoeff2 (e : ShapeEllipseU T) : T.carrier := 2 * (1 - e.cy ^ 2 + e.s22) + 4 * (e.cx ^ 2 - e.s11)
def dualCoeff3 (e : ShapeEllipseU T) : T.carrier := -4 * e.cx * (1 + e.cy) + 4 * e.s12
def dualCoeff4 (e : ShapeEllipseU T) : T.carrier := (1 + e.cy) ^ 2 - e.s22

/-- Explicit algebraic derivatives of `Q(θ) = u(θ)ᵀ Σ u(θ)` and `h_E(θ)`. -/
def quadTheta (e : ShapeEllipseU T) (θ : T.carrier) : T.carrier :=
  e.quadForm (cosU T θ, sinU T θ)

def quadThetaDeriv1 (e : ShapeEllipseU T) (θ : T.carrier) : T.carrier :=
  2 * (e.s22 - e.s11) * cosU T θ * sinU T θ +
    2 * e.s12 * (cosU T θ ^ 2 - sinU T θ ^ 2)

def quadThetaDeriv2 (e : ShapeEllipseU T) (θ : T.carrier) : T.carrier :=
  2 * (e.s22 - e.s11) * (cosU T θ ^ 2 - sinU T θ ^ 2) -
    8 * e.s12 * cosU T θ * sinU T θ

/-- Boundary curvature radius `R_E(θ) = det(Σ) / w_E(θ)³`. -/
def curvRadius (e : ShapeEllipseU T) (θ : T.carrier) : T.carrier :=
  e.det / (e.halfWidth (cosU T θ, sinU T θ)) ^ 3

/-- Exact 1st derivative `h_E'(θ)`. -/
def supportDeriv1 (e : ShapeEllipseU T) (θ : T.carrier) : T.carrier :=
  -e.cx * sinU T θ + e.cy * cosU T θ +
    e.quadThetaDeriv1 θ / (2 * e.halfWidth (cosU T θ, sinU T θ))

/-- Exact 2nd derivative `h_E''(θ) = R_E(θ) - h_E(θ)`. -/
def supportDeriv2 (e : ShapeEllipseU T) (θ : T.carrier) : T.carrier :=
  e.curvRadius θ - e.supportTheta θ

/-- Exact 3rd derivative `h_E'''(θ) = -3 det(Σ) Q'(θ) / (2 w(θ)⁵) - h_E'(θ)`. -/
def supportDeriv3 (e : ShapeEllipseU T) (θ : T.carrier) : T.carrier :=
  -3 * e.det * e.quadThetaDeriv1 θ / (2 * (e.halfWidth (cosU T θ, sinU T θ)) ^ 5) -
    e.supportDeriv1 θ

/-- Exact 4th derivative `h_E''''(θ)`. -/
def supportDeriv4 (e : ShapeEllipseU T) (θ : T.carrier) : T.carrier :=
  -3 * e.det * (2 * e.quadThetaDeriv2 θ * e.quadTheta θ - 5 * (e.quadThetaDeriv1 θ) ^ 2) /
      (4 * (e.halfWidth (cosU T θ, sinU T θ)) ^ 7) -
    e.supportDeriv2 θ

/-- Conversion `ShapeEllipse → ShapeEllipseU .real`. -/
def ofRealEllipse (e : ShapeEllipse) : ShapeEllipseU .real where
  cx := e.cx
  cy := e.cy
  s11 := e.s11
  s12 := e.s12
  s22 := e.s22
  hs11 := e.hs11
  hdet := e.hdet

/-- Conversion `ShapeEllipseU .real → ShapeEllipse`. -/
def toRealEllipse (e : ShapeEllipseU .real) : ShapeEllipse where
  cx := e.cx
  cy := e.cy
  s11 := e.s11
  s12 := e.s12
  s22 := e.s22
  hs11 := e.hs11
  hdet := e.hdet

@[simp] lemma toRealEllipse_ofRealEllipse (e : ShapeEllipse) :
    (ofRealEllipse e).toRealEllipse = e := rfl

@[simp] lemma ofRealEllipse_toRealEllipse (e : ShapeEllipseU .real) :
    ofRealEllipse e.toRealEllipse = e := rfl

@[simp] lemma toSet_toRealEllipse (e : ShapeEllipseU .real) :
    e.toRealEllipse.toSet = e.toSet := rfl

@[simp] lemma area_toRealEllipse (e : ShapeEllipseU .real) :
    e.toRealEllipse.area = e.area := rfl

@[simp] lemma halfWidth_toRealEllipse (e : ShapeEllipseU .real) (u : ℝ × ℝ) :
    e.toRealEllipse.halfWidth u = e.halfWidth u := rfl

@[simp] lemma supportFn_toRealEllipse (e : ShapeEllipseU .real) (u : ℝ × ℝ) :
    e.toRealEllipse.supportFn u = e.supportFn u := rfl

@[simp] lemma nearDisk_toRealEllipse (e : ShapeEllipseU .real) (η : ℝ) :
    e.toRealEllipse.nearDisk η ↔ e.nearDisk η := Iff.rfl

@[simp] lemma aMin_toRealEllipse (e : ShapeEllipseU .real) :
    e.toRealEllipse.aMin = e.aMin := rfl

@[simp] lemma aMax_toRealEllipse (e : ShapeEllipseU .real) :
    e.toRealEllipse.aMax = e.aMax := rfl

@[simp] lemma det_toRealEllipse (e : ShapeEllipseU .real) :
    e.toRealEllipse.det = e.det := rfl

/-! ### Part 2: Coordinatewise Ultraproduct Representation (`mkEllipseU`, `repEllipseU`) -/

section UltraRep

variable {F : ℕ → UltraTree} {U : Ultrafilter ℕ}

/-- Build an ellipse in `(UltraTree.ultra F U)` from a sequence of ellipses in `F n`. -/
def mkEllipseU (seq : ∀ n, ShapeEllipseU (F n)) : ShapeEllipseU (.ultra F U) where
  cx := mkU (U := U) (fun n => (seq n).cx)
  cy := mkU (U := U) (fun n => (seq n).cy)
  s11 := mkU (U := U) (fun n => (seq n).s11)
  s12 := mkU (U := U) (fun n => (seq n).s12)
  s22 := mkU (U := U) (fun n => (seq n).s22)
  hs11 := by
    rw [mkU_zero, mkU_lt_iff]
    exact Filter.Eventually.of_forall fun n => (seq n).hs11
  hdet := by
    rw [mkU_zero, mkU_mul, mkU_pow, mkU_sub, mkU_lt_iff]
    exact Filter.Eventually.of_forall fun n => (seq n).hdet

/-- Canonical coordinatewise representative sequence for any `e : ShapeEllipseU (.ultra F U)`. -/
def repEllipseU (e : ShapeEllipseU (.ultra F U)) : ∀ n, ShapeEllipseU (F n) := by
  classical
  exact fun n =>
    if h : 0 < repU e.s11 n ∧ 0 < repU e.s11 n * repU e.s22 n - (repU e.s12 n) ^ 2 then
      { cx := repU e.cx n
        cy := repU e.cy n
        s11 := repU e.s11 n
        s12 := repU e.s12 n
        s22 := repU e.s22 n
        hs11 := h.1
        hdet := h.2 }
    else
      unitDisk (F n)

lemma repEllipseU_valid (e : ShapeEllipseU (.ultra F U)) :
    ∀ᶠ n in (U : Filter ℕ),
      0 < repU e.s11 n ∧ 0 < repU e.s11 n * repU e.s22 n - (repU e.s12 n) ^ 2 := by
  have h1 : ∀ᶠ n in (U : Filter ℕ), 0 < repU e.s11 n := by
    have hs := e.hs11
    rw [← mkU_repU e.s11, mkU_zero, mkU_lt_iff] at hs
    exact hs
  have h2 : ∀ᶠ n in (U : Filter ℕ),
      0 < repU e.s11 n * repU e.s22 n - (repU e.s12 n) ^ 2 := by
    have hd := e.hdet
    rw [← mkU_repU e.s11, ← mkU_repU e.s22, ← mkU_repU e.s12,
        mkU_zero, mkU_mul, mkU_pow, mkU_sub, mkU_lt_iff] at hd
    exact hd
  exact h1.and h2

@[simp] lemma mkEllipseU_repEllipseU (e : ShapeEllipseU (.ultra F U)) :
    mkEllipseU (U := U) (repEllipseU e) = e := by
  have hv := repEllipseU_valid e
  apply ShapeEllipseU.ext
  · change mkU (fun n => (repEllipseU e n).cx) = e.cx
    rw [← mkU_repU e.cx, mkU_eq_iff]; exact hv.mono fun n hn => by simp [repEllipseU, hn]
  · change mkU (fun n => (repEllipseU e n).cy) = e.cy
    rw [← mkU_repU e.cy, mkU_eq_iff]; exact hv.mono fun n hn => by simp [repEllipseU, hn]
  · change mkU (fun n => (repEllipseU e n).s11) = e.s11
    rw [← mkU_repU e.s11, mkU_eq_iff]; exact hv.mono fun n hn => by simp [repEllipseU, hn]
  · change mkU (fun n => (repEllipseU e n).s12) = e.s12
    rw [← mkU_repU e.s12, mkU_eq_iff]; exact hv.mono fun n hn => by simp [repEllipseU, hn]
  · change mkU (fun n => (repEllipseU e n).s22) = e.s22
    rw [← mkU_repU e.s22, mkU_eq_iff]; exact hv.mono fun n hn => by simp [repEllipseU, hn]

lemma exists_mkEllipseU (e : ShapeEllipseU (.ultra F U)) :
    ∃ seq : ∀ n, ShapeEllipseU (F n), mkEllipseU (U := U) seq = e :=
  ⟨repEllipseU e, mkEllipseU_repEllipseU e⟩

@[simp] lemma det_mkEllipseU (seq : ∀ n, ShapeEllipseU (F n)) :
    (mkEllipseU (U := U) seq).det = mkU (U := U) (fun n => (seq n).det) := by
  simp [det, mkEllipseU]

@[simp] lemma trace_mkEllipseU (seq : ∀ n, ShapeEllipseU (F n)) :
    (mkEllipseU (U := U) seq).trace = mkU (U := U) (fun n => (seq n).trace) := by
  simp [trace, mkEllipseU]

@[simp] lemma area_mkEllipseU (seq : ∀ n, ShapeEllipseU (F n)) :
    (mkEllipseU (U := U) seq).area = mkU (U := U) (fun n => (seq n).area) := by
  simp [area, piU, ofReal_ultra, det_mkEllipseU]

@[simp] lemma quadForm_mkEllipseU (seq : ∀ n, ShapeEllipseU (F n))
    (u1 u2 : ∀ n, (F n).carrier) :
    (mkEllipseU (U := U) seq).quadForm (mkU u1, mkU u2) =
      mkU (U := U) (fun n => (seq n).quadForm (u1 n, u2 n)) := by
  simp only [quadForm, mkEllipseU, mkU_ofNat, mkU_pow, mkU_mul, mkU_add]

@[simp] lemma halfWidth_mkEllipseU (seq : ∀ n, ShapeEllipseU (F n))
    (u1 u2 : ∀ n, (F n).carrier) :
    (mkEllipseU (U := U) seq).halfWidth (mkU u1, mkU u2) =
      mkU (U := U) (fun n => (seq n).halfWidth (u1 n, u2 n)) := by
  simp [halfWidth, quadForm_mkEllipseU]

@[simp] lemma supportFn_mkEllipseU (seq : ∀ n, ShapeEllipseU (F n))
    (u1 u2 : ∀ n, (F n).carrier) :
    (mkEllipseU (U := U) seq).supportFn (mkU u1, mkU u2) =
      mkU (U := U) (fun n => (seq n).supportFn (u1 n, u2 n)) := by
  rw [supportFn, halfWidth_mkEllipseU]
  simp only [mkEllipseU, mkU_mul, mkU_add]
  rfl

@[simp] lemma supportTheta_mkEllipseU (seq : ∀ n, ShapeEllipseU (F n))
    (θ : ∀ n, (F n).carrier) :
    (mkEllipseU (U := U) seq).supportTheta (mkU θ) =
      mkU (U := U) (fun n => (seq n).supportTheta (θ n)) := by
  simp [supportTheta, cosU_ultra, sinU_ultra, supportFn_mkEllipseU]

@[simp] lemma aMin_mkEllipseU (seq : ∀ n, ShapeEllipseU (F n)) :
    (mkEllipseU (U := U) seq).aMin = mkU (U := U) (fun n => (seq n).aMin) := by
  rw [aMin, trace_mkEllipseU]
  simp only [mkEllipseU, mkU_ofNat, mkU_sub, mkU_pow, mkU_mul, mkU_add, sqrtU_ultra, mkU_div]
  rfl

@[simp] lemma aMax_mkEllipseU (seq : ∀ n, ShapeEllipseU (F n)) :
    (mkEllipseU (U := U) seq).aMax = mkU (U := U) (fun n => (seq n).aMax) := by
  rw [aMax, trace_mkEllipseU]
  simp only [mkEllipseU, mkU_ofNat, mkU_sub, mkU_pow, mkU_mul, mkU_add, sqrtU_ultra, mkU_div]
  rfl

@[simp] lemma muMax_mkEllipseU (seq₁ seq₂ : ∀ n, ShapeEllipseU (F n)) :
    (mkEllipseU (U := U) seq₁).muMax (mkEllipseU (U := U) seq₂) =
      mkU (U := U) (fun n => (seq₁ n).muMax (seq₂ n)) := by
  rw [muMax, det_mkEllipseU, det_mkEllipseU]
  simp only [mkEllipseU, mkU_ofNat, mkU_mul, mkU_add, mkU_sub, mkU_pow, sqrtU_ultra, mkU_div]
  rfl

@[simp] lemma mem_toSet_mkEllipseU_iff (seq : ∀ n, ShapeEllipseU (F n))
    (p1 p2 : ∀ n, (F n).carrier) :
    (mkU (U := U) p1, mkU (U := U) p2) ∈ (mkEllipseU (U := U) seq).toSet ↔
      ∀ᶠ n in (U : Filter ℕ), (p1 n, p2 n) ∈ (seq n).toSet := by
  show (mkEllipseU (U := U) seq).s22 / (mkEllipseU (U := U) seq).det *
        (mkU p1 - (mkEllipseU (U := U) seq).cx) ^ 2 +
      2 * (-(mkEllipseU (U := U) seq).s12 / (mkEllipseU (U := U) seq).det) *
        (mkU p1 - (mkEllipseU (U := U) seq).cx) * (mkU p2 - (mkEllipseU (U := U) seq).cy) +
      (mkEllipseU (U := U) seq).s11 / (mkEllipseU (U := U) seq).det *
        (mkU p2 - (mkEllipseU (U := U) seq).cy) ^ 2 ≤ 1 ↔ _
  rw [det_mkEllipseU]
  simp only [mkEllipseU, mkU_ofNat, mkU_sub, mkU_pow, mkU_neg, mkU_div, mkU_mul,
    mkU_add, mkU_one, mkU_le_iff]
  rfl

@[simp] lemma mem_unitDisk2DU_mkU_iff (p1 p2 : ∀ n, (F n).carrier) :
    (mkU (U := U) p1, mkU (U := U) p2) ∈ unitDisk2DU (.ultra F U) ↔
      ∀ᶠ n in (U : Filter ℕ), (p1 n, p2 n) ∈ unitDisk2DU (F n) := by
  show (mkU p1) ^ 2 + (mkU p2) ^ 2 ≤ 1 ↔ _
  simp only [mkU_pow, mkU_add, mkU_one, mkU_le_iff]
  rfl

/-- Exact Łoś transfer for ellipse inclusion: `E₁ ⊆ E₂` over `∏ F_n / U` iff `∀ᶠ n, E₁(n) ⊆ E₂(n)`. -/
lemma toSet_subset_mkEllipseU_iff (seq₁ seq₂ : ∀ n, ShapeEllipseU (F n)) :
    (mkEllipseU (U := U) seq₁).toSet ⊆ (mkEllipseU (U := U) seq₂).toSet ↔
      ∀ᶠ n in (U : Filter ℕ), (seq₁ n).toSet ⊆ (seq₂ n).toSet := by
  constructor
  · intro hsub
    by_contra hnot
    have hnot' : ∀ᶠ n in (U : Filter ℕ), ¬ ((seq₁ n).toSet ⊆ (seq₂ n).toSet) :=
      Ultrafilter.eventually_not.2 hnot
    classical
    let wit : ∀ n, (F n).carrier × (F n).carrier := fun n =>
      if hn : ∃ p, p ∈ (seq₁ n).toSet ∧ p ∉ (seq₂ n).toSet then
        Classical.choose hn
      else (0, 0)
    have hw1 : (mkU (U := U) (fun n => (wit n).1), mkU (U := U) (fun n => (wit n).2)) ∈
        (mkEllipseU (U := U) seq₁).toSet := by
      rw [mem_toSet_mkEllipseU_iff]
      refine hnot'.mono fun n hn => ?_
      have hex : ∃ p, p ∈ (seq₁ n).toSet ∧ p ∉ (seq₂ n).toSet := Set.not_subset.1 hn
      simp only [wit, hex, ↓reduceDIte]
      exact (Classical.choose_spec hex).1
    have hw2 := hsub hw1
    rw [mem_toSet_mkEllipseU_iff] at hw2
    have hfalse : ∀ᶠ _n in (U : Filter ℕ), False :=
      (hnot'.and hw2).mono fun n ⟨hn, hmem2⟩ => by
        have hex : ∃ p, p ∈ (seq₁ n).toSet ∧ p ∉ (seq₂ n).toSet := Set.not_subset.1 hn
        simp only [wit, hex, ↓reduceDIte] at hmem2
        exact (Classical.choose_spec hex).2 hmem2
    exact U.neBot.ne (Filter.eventually_false_iff_eq_bot.1 hfalse)
  · intro hev ⟨x, y⟩ hxy
    obtain ⟨f1, rfl⟩ := exists_mkU x
    obtain ⟨f2, rfl⟩ := exists_mkU y
    rw [mem_toSet_mkEllipseU_iff] at hxy ⊢
    exact (hev.and hxy).mono fun n ⟨hsub, hm⟩ => hsub hm

lemma toSet_subset_unitDisk_mkEllipseU_iff (seq : ∀ n, ShapeEllipseU (F n)) :
    (mkEllipseU (U := U) seq).toSet ⊆ unitDisk2DU (.ultra F U) ↔
      ∀ᶠ n in (U : Filter ℕ), (seq n).toSet ⊆ unitDisk2DU (F n) := by
  have hunit : unitDisk (.ultra F U) = mkEllipseU (U := U) (fun n => unitDisk (F n)) := by
    simp [unitDisk, mkEllipseU]
  rw [← unitDisk_toSet, hunit, toSet_subset_mkEllipseU_iff]
  exact ⟨fun h => h.mono fun n hn => by rwa [← unitDisk_toSet],
         fun h => h.mono fun n hn => by rwa [unitDisk_toSet]⟩

lemma nearDisk_mkEllipseU_iff (seq : ∀ n, ShapeEllipseU (F n)) (η : ∀ n, (F n).carrier) :
    (mkEllipseU (U := U) seq).nearDisk (mkU η) ↔
      ∀ᶠ n in (U : Filter ℕ), (seq n).nearDisk (η n) := by
  constructor
  · intro h
    by_contra hnot
    have hnot' : ∀ᶠ n in (U : Filter ℕ), ¬ (seq n).nearDisk (η n) :=
      Ultrafilter.eventually_not.2 hnot
    classical
    let θn : ∀ n, (F n).carrier := fun n =>
      if hn : ∃ θ, η n < |(seq n).supportTheta θ - 1| then Classical.choose hn else 0
    have hθ := h (mkU θn)
    rw [supportTheta_mkEllipseU, mkU_one, mkU_sub, mkU_abs, mkU_le_iff] at hθ
    have hfalse : ∀ᶠ _n in (U : Filter ℕ), False :=
      (hnot'.and hθ).mono fun n ⟨hn, hle⟩ => by
        have hex : ∃ θ, η n < |(seq n).supportTheta θ - 1| := by
          unfold nearDisk at hn; push Not at hn; exact hn
        simp only [θn, hex, ↓reduceDIte] at hle
        exact not_le_of_gt (Classical.choose_spec hex) hle
    exact U.neBot.ne (Filter.eventually_false_iff_eq_bot.1 hfalse)
  · intro hev θ
    obtain ⟨θn, rfl⟩ := exists_mkU θ
    rw [supportTheta_mkEllipseU, mkU_one, mkU_sub, mkU_abs, mkU_le_iff]
    exact hev.mono fun n hn => hn (θn n)

@[simp] lemma supportDeriv1_mkEllipseU (seq : ∀ n, ShapeEllipseU (F n))
    (θ : ∀ n, (F n).carrier) :
    (mkEllipseU (U := U) seq).supportDeriv1 (mkU θ) =
      mkU (U := U) (fun n => (seq n).supportDeriv1 (θ n)) := by
  rw [supportDeriv1, quadThetaDeriv1, cosU_ultra, sinU_ultra, halfWidth_mkEllipseU]
  simp only [mkEllipseU, mkU_ofNat, mkU_neg, mkU_mul, mkU_sub, mkU_pow, mkU_add, mkU_div]
  rfl

@[simp] lemma curvRadius_mkEllipseU (seq : ∀ n, ShapeEllipseU (F n))
    (θ : ∀ n, (F n).carrier) :
    (mkEllipseU (U := U) seq).curvRadius (mkU θ) =
      mkU (U := U) (fun n => (seq n).curvRadius (θ n)) := by
  simp only [curvRadius, det_mkEllipseU, cosU_ultra, sinU_ultra, halfWidth_mkEllipseU,
    mkU_pow, mkU_div]

@[simp] lemma supportDeriv2_mkEllipseU (seq : ∀ n, ShapeEllipseU (F n))
    (θ : ∀ n, (F n).carrier) :
    (mkEllipseU (U := U) seq).supportDeriv2 (mkU θ) =
      mkU (U := U) (fun n => (seq n).supportDeriv2 (θ n)) := by
  simp only [supportDeriv2, curvRadius_mkEllipseU, supportTheta_mkEllipseU, mkU_sub]

end UltraRep

/-! ### Part 3: Transferred Ellipse Geometry over Every `T : UltraTree` -/

lemma quadForm_nonneg : (T : UltraTree) → ∀ (e : ShapeEllipseU T) (u : T.carrier × T.carrier),
    0 ≤ e.quadForm u
  | .real, e, u => e.toRealEllipse.quadForm_nonneg u
  | .ultra F U, e, ⟨u1, u2⟩ => by
      obtain ⟨seq, rfl⟩ := exists_mkEllipseU e
      obtain ⟨f1, rfl⟩ := exists_mkU u1
      obtain ⟨f2, rfl⟩ := exists_mkU u2
      rw [quadForm_mkEllipseU, mkU_zero, mkU_le_iff]
      exact Filter.Eventually.of_forall fun n => quadForm_nonneg (F n) (seq n) (f1 n, f2 n)

lemma quadForm_pos : (T : UltraTree) → ∀ (e : ShapeEllipseU T) {u : T.carrier × T.carrier},
    u.1 ^ 2 + u.2 ^ 2 ≠ 0 → 0 < e.quadForm u
  | .real, e, _, hu => e.toRealEllipse.quadForm_pos hu
  | .ultra F U, e, ⟨u1, u2⟩, hu => by
      obtain ⟨seq, rfl⟩ := exists_mkEllipseU e
      obtain ⟨f1, rfl⟩ := exists_mkU u1
      obtain ⟨f2, rfl⟩ := exists_mkU u2
      have hne : ∀ᶠ n in (U : Filter ℕ), (f1 n) ^ 2 + (f2 n) ^ 2 ≠ 0 :=
        Ultrafilter.eventually_not.2 fun h0 =>
          hu (by rw [mkU_pow, mkU_pow, mkU_add, mkU_zero, mkU_eq_iff]; exact h0)
      rw [quadForm_mkEllipseU, mkU_zero, mkU_lt_iff]
      exact hne.mono fun n hn => quadForm_pos (F n) (seq n) hn

lemma halfWidth_pos (e : ShapeEllipseU T) {u : T.carrier × T.carrier}
    (hu : u.1 ^ 2 + u.2 ^ 2 ≠ 0) : 0 < e.halfWidth u :=
  sqrtU_pos T (quadForm_pos T e hu)

lemma halfWidth_sq (e : ShapeEllipseU T) (u : T.carrier × T.carrier) :
    (e.halfWidth u) ^ 2 = e.quadForm u :=
  sqrtU_sq T (quadForm_nonneg T e u)

lemma area_pos (e : ShapeEllipseU T) : 0 < e.area :=
  mul_pos (piU_pos T) (sqrtU_pos T e.hdet)

lemma dot_le_supportFn : (T : UltraTree) → ∀ (e : ShapeEllipseU T) {p : T.carrier × T.carrier},
    p ∈ e.toSet → ∀ u : T.carrier × T.carrier, p.1 * u.1 + p.2 * u.2 ≤ e.supportFn u
  | .real, e, p, hp, u => by
      have h : (u.1 : ℝ) * p.1 + u.2 * p.2 ≤ e.toRealEllipse.supportFn u :=
        e.toRealEllipse.dot_le_supportFn hp u
      change (p.1 : ℝ) * u.1 + p.2 * u.2 ≤ e.toRealEllipse.supportFn u
      rw [mul_comm (p.1 : ℝ) u.1, mul_comm (p.2 : ℝ) u.2]
      exact h
  | .ultra F U, e, ⟨p1, p2⟩, hp, ⟨u1, u2⟩ => by
      obtain ⟨seq, rfl⟩ := exists_mkEllipseU e
      obtain ⟨g1, rfl⟩ := exists_mkU p1
      obtain ⟨g2, rfl⟩ := exists_mkU p2
      obtain ⟨f1, rfl⟩ := exists_mkU u1
      obtain ⟨f2, rfl⟩ := exists_mkU u2
      rw [mem_toSet_mkEllipseU_iff] at hp
      rw [supportFn_mkEllipseU, mkU_mul, mkU_mul, mkU_add, mkU_le_iff]
      exact hp.mono fun n hn => dot_le_supportFn (F n) (seq n) hn (f1 n, f2 n)

lemma exists_support_point : (T : UltraTree) → ∀ (e : ShapeEllipseU T)
    {u : T.carrier × T.carrier}, u.1 ^ 2 + u.2 ^ 2 ≠ 0 →
    ∃ p ∈ e.toSet, p.1 * u.1 + p.2 * u.2 = e.supportFn u
  | .real, e, u, hu => by
      let u' : ℝ × ℝ := u
      obtain ⟨p, hp, heq⟩ := e.toRealEllipse.exists_support_point (u := u') hu
      refine ⟨p, hp, ?_⟩
      change p.1 * u'.1 + p.2 * u'.2 = e.toRealEllipse.supportFn u'
      rw [mul_comm p.1 u'.1, mul_comm p.2 u'.2]
      exact heq
  | .ultra F U, e, ⟨u1, u2⟩, hu => by
      obtain ⟨seq, rfl⟩ := exists_mkEllipseU e
      obtain ⟨f1, rfl⟩ := exists_mkU u1
      obtain ⟨f2, rfl⟩ := exists_mkU u2
      have hne : ∀ᶠ n in (U : Filter ℕ), (f1 n) ^ 2 + (f2 n) ^ 2 ≠ 0 :=
        Ultrafilter.eventually_not.2 fun h0 =>
          hu (by rw [mkU_pow, mkU_pow, mkU_add, mkU_zero, mkU_eq_iff]; exact h0)
      classical
      let pn : ∀ n, (F n).carrier × (F n).carrier := fun n =>
        if hn : (f1 n) ^ 2 + (f2 n) ^ 2 ≠ 0 then
          Classical.choose (exists_support_point (F n) (seq n) (u := (f1 n, f2 n)) hn)
        else (0, 0)
      refine ⟨(mkU (fun n => (pn n).1), mkU (fun n => (pn n).2)), ?_, ?_⟩
      · rw [mem_toSet_mkEllipseU_iff]
        exact hne.mono fun n hn => by
          have hpn : pn n = Classical.choose (exists_support_point (F n) (seq n) (u := (f1 n, f2 n)) hn) := by
            dsimp only [pn]; split_ifs; rfl
          rw [hpn, Prod.mk.eta]
          exact (Classical.choose_spec (exists_support_point (F n) (seq n) (u := (f1 n, f2 n)) hn)).1
      · rw [supportFn_mkEllipseU, mkU_mul, mkU_mul, mkU_add, mkU_eq_iff]
        exact hne.mono fun n hn => by
          have hpn : pn n = Classical.choose (exists_support_point (F n) (seq n) (u := (f1 n, f2 n)) hn) := by
            dsimp only [pn]; split_ifs; rfl
          rw [hpn]
          exact (Classical.choose_spec (exists_support_point (F n) (seq n) (u := (f1 n, f2 n)) hn)).2

lemma subset_iff_supportFn_le : (T : UltraTree) → ∀ (e₁ e₂ : ShapeEllipseU T),
    e₁.toSet ⊆ e₂.toSet ↔ ∀ u : T.carrier × T.carrier, e₁.supportFn u ≤ e₂.supportFn u
  | .real, e₁, e₂ => e₁.toRealEllipse.subset_iff_supportFn_le e₂.toRealEllipse
  | .ultra F U, e₁, e₂ => by
      obtain ⟨s₁, rfl⟩ := exists_mkEllipseU e₁
      obtain ⟨s₂, rfl⟩ := exists_mkEllipseU e₂
      rw [toSet_subset_mkEllipseU_iff]
      constructor
      · intro h ⟨u1, u2⟩
        obtain ⟨f1, rfl⟩ := exists_mkU u1
        obtain ⟨f2, rfl⟩ := exists_mkU u2
        rw [supportFn_mkEllipseU, supportFn_mkEllipseU, mkU_le_iff]
        exact h.mono fun n hn => (subset_iff_supportFn_le (F n) (s₁ n) (s₂ n)).1 hn (f1 n, f2 n)
      · intro h
        by_contra hnot
        have hnot' : ∀ᶠ n in (U : Filter ℕ), ¬ ((s₁ n).toSet ⊆ (s₂ n).toSet) :=
          Ultrafilter.eventually_not.2 hnot
        classical
        let un : ∀ n, (F n).carrier × (F n).carrier := fun n =>
          if hn : ∃ u, (s₂ n).supportFn u < (s₁ n).supportFn u then Classical.choose hn else (0, 0)
        have hu := h (mkU (fun n => (un n).1), mkU (fun n => (un n).2))
        rw [supportFn_mkEllipseU, supportFn_mkEllipseU, mkU_le_iff] at hu
        have hfalse : ∀ᶠ _n in (U : Filter ℕ), False :=
          (hnot'.and hu).mono fun n ⟨hn, hle⟩ => by
            have hex : ∃ u, (s₂ n).supportFn u < (s₁ n).supportFn u := by
              rw [subset_iff_supportFn_le (F n)] at hn; push Not at hn; exact hn
            simp only [un, hex, ↓reduceDIte] at hle
            exact not_le_of_gt (Classical.choose_spec hex) hle
        exact U.neBot.ne (Filter.eventually_false_iff_eq_bot.1 hfalse)

lemma subset_iff_supportTheta_le : (T : UltraTree) → ∀ (e₁ e₂ : ShapeEllipseU T),
    e₁.toSet ⊆ e₂.toSet ↔ ∀ θ : T.carrier, e₁.supportTheta θ ≤ e₂.supportTheta θ
  | .real, e₁, e₂ => e₁.toRealEllipse.subset_iff_supportFn_angle e₂.toRealEllipse
  | .ultra F U, e₁, e₂ => by
      obtain ⟨s₁, rfl⟩ := exists_mkEllipseU e₁
      obtain ⟨s₂, rfl⟩ := exists_mkEllipseU e₂
      rw [toSet_subset_mkEllipseU_iff]
      constructor
      · intro h θ
        obtain ⟨θn, rfl⟩ := exists_mkU θ
        rw [supportTheta_mkEllipseU, supportTheta_mkEllipseU, mkU_le_iff]
        exact h.mono fun n hn => (subset_iff_supportTheta_le (F n) (s₁ n) (s₂ n)).1 hn (θn n)
      · intro h
        by_contra hnot
        have hnot' : ∀ᶠ n in (U : Filter ℕ), ¬ ((s₁ n).toSet ⊆ (s₂ n).toSet) :=
          Ultrafilter.eventually_not.2 hnot
        classical
        let θn : ∀ n, (F n).carrier := fun n =>
          if hn : ∃ θ, (s₂ n).supportTheta θ < (s₁ n).supportTheta θ then
            Classical.choose hn
          else 0
        have hθ := h (mkU θn)
        rw [supportTheta_mkEllipseU, supportTheta_mkEllipseU, mkU_le_iff] at hθ
        have hfalse : ∀ᶠ _n in (U : Filter ℕ), False :=
          (hnot'.and hθ).mono fun n ⟨hn, hle⟩ => by
            have hex : ∃ θ, (s₂ n).supportTheta θ < (s₁ n).supportTheta θ := by
              rw [subset_iff_supportTheta_le (F n)] at hn; push Not at hn; exact hn
            simp only [θn, hex, ↓reduceDIte] at hle
            exact not_le_of_gt (Classical.choose_spec hex) hle
        exact U.neBot.ne (Filter.eventually_false_iff_eq_bot.1 hfalse)

lemma subset_halfWidth_le {e₁ e₂ : ShapeEllipseU T} (h : e₁.toSet ⊆ e₂.toSet)
    (u : T.carrier × T.carrier) : e₁.halfWidth u ≤ e₂.halfWidth u := by
  have h1 := (subset_iff_supportFn_le T e₁ e₂).1 h u
  have h2 := (subset_iff_supportFn_le T e₁ e₂).1 h (-u.1, -u.2)
  have hneg : ∀ e : ShapeEllipseU T, e.halfWidth (-u.1, -u.2) = e.halfWidth u := fun e => by
    simp only [halfWidth, quadForm]; congr 1; ring
  simp only [supportFn, hneg] at h1 h2
  linarith

lemma aMin_pos : (T : UltraTree) → ∀ e : ShapeEllipseU T, 0 < e.aMin
  | .real, e => e.toRealEllipse.aMin_pos
  | .ultra F U, e => by
      obtain ⟨s, rfl⟩ := exists_mkEllipseU e
      rw [aMin_mkEllipseU, mkU_zero, mkU_lt_iff]
      exact Filter.Eventually.of_forall fun n => aMin_pos (F n) (s n)

lemma aMax_pos : (T : UltraTree) → ∀ e : ShapeEllipseU T, 0 < e.aMax
  | .real, e => e.toRealEllipse.aMax_pos
  | .ultra F U, e => by
      obtain ⟨s, rfl⟩ := exists_mkEllipseU e
      rw [aMax_mkEllipseU, mkU_zero, mkU_lt_iff]
      exact Filter.Eventually.of_forall fun n => aMax_pos (F n) (s n)

lemma aMin_le_aMax : (T : UltraTree) → ∀ e : ShapeEllipseU T, e.aMin ≤ e.aMax
  | .real, e => e.toRealEllipse.aMin_le_aMax
  | .ultra F U, e => by
      obtain ⟨s, rfl⟩ := exists_mkEllipseU e
      rw [aMin_mkEllipseU, aMax_mkEllipseU, mkU_le_iff]
      exact Filter.Eventually.of_forall fun n => aMin_le_aMax (F n) (s n)

lemma aMin_mul_aMax : (T : UltraTree) → ∀ e : ShapeEllipseU T, e.aMin * e.aMax = sqrtU T e.det
  | .real, e => e.toRealEllipse.aMin_mul_aMax
  | .ultra F U, e => by
      obtain ⟨s, rfl⟩ := exists_mkEllipseU e
      rw [aMin_mkEllipseU, aMax_mkEllipseU, det_mkEllipseU, mkU_mul, sqrtU_ultra, mkU_eq_iff]
      exact Filter.Eventually.of_forall fun n => aMin_mul_aMax (F n) (s n)

lemma subset_area_le {e₁ e₂ : ShapeEllipseU T} (h : e₁.toSet ⊆ e₂.toSet) :
    e₁.area ≤ e₂.area := by
  induction T with
  | real => exact ShapeEllipse.subset_area_le (e₁ := e₁.toRealEllipse) (e₂ := e₂.toRealEllipse) h
  | ultra F U ih =>
    obtain ⟨s₁, rfl⟩ := exists_mkEllipseU e₁
    obtain ⟨s₂, rfl⟩ := exists_mkEllipseU e₂
    rw [toSet_subset_mkEllipseU_iff] at h
    rw [area_mkEllipseU, area_mkEllipseU, mkU_le_iff]
    exact h.mono fun n hn => ih n hn

lemma exists_principal_axes : (T : UltraTree) → ∀ e : ShapeEllipseU T,
    ∃ v : T.carrier × T.carrier,
      v.1 ^ 2 + v.2 ^ 2 = 1 ∧
      e.halfWidth v = e.aMax ∧
      e.halfWidth (-v.2, v.1) = e.aMin
  | .real, e => e.toRealEllipse.exists_principal_axes
  | .ultra F U, e => by
      obtain ⟨s, rfl⟩ := exists_mkEllipseU e
      let vn : ∀ n, (F n).carrier × (F n).carrier := fun n =>
        Classical.choose (exists_principal_axes (F n) (s n))
      refine ⟨(mkU (fun n => (vn n).1), mkU (fun n => (vn n).2)), ?_, ?_, ?_⟩
      · rw [mkU_pow, mkU_pow, mkU_add, mkU_one, mkU_eq_iff]
        exact Filter.Eventually.of_forall fun n =>
          (Classical.choose_spec (exists_principal_axes (F n) (s n))).1
      · rw [halfWidth_mkEllipseU, aMax_mkEllipseU, mkU_eq_iff]
        exact Filter.Eventually.of_forall fun n =>
          (Classical.choose_spec (exists_principal_axes (F n) (s n))).2.1
      · rw [mkU_neg, halfWidth_mkEllipseU, aMin_mkEllipseU, mkU_eq_iff]
        exact Filter.Eventually.of_forall fun n =>
          (Classical.choose_spec (exists_principal_axes (F n) (s n))).2.2

lemma exists_principal_angle (e : ShapeEllipseU T) :
    ∃ θ : T.carrier,
      e.halfWidth (cosU T θ, sinU T θ) = e.aMax ∧
      e.halfWidth (-sinU T θ, cosU T θ) = e.aMin := by
  obtain ⟨v, hv1, hmax, hmin⟩ := exists_principal_axes T e
  obtain ⟨θ, hcos, hsin⟩ := exists_cosU_sinU T v hv1
  refine ⟨θ, ?_, ?_⟩
  · rwa [hcos, hsin]
  · rwa [hcos, hsin]

/-- Affine image of a `ShapeEllipseU T` under `z ↦ M z + t` with `det M ≠ 0`. -/
def affineMap (e : ShapeEllipseU T) (m11 m12 m21 m22 tx ty : T.carrier)
    (hdetM : m11 * m22 - m12 * m21 ≠ 0) : ShapeEllipseU T where
  cx := m11 * e.cx + m12 * e.cy + tx
  cy := m21 * e.cx + m22 * e.cy + ty
  s11 := e.s11 * m11 ^ 2 + 2 * e.s12 * m11 * m12 + e.s22 * m12 ^ 2
  s12 := e.s11 * m11 * m21 + e.s12 * (m11 * m22 + m12 * m21) + e.s22 * m12 * m22
  s22 := e.s11 * m21 ^ 2 + 2 * e.s12 * m21 * m22 + e.s22 * m22 ^ 2
  hs11 := by
    have hne : m11 ^ 2 + m12 ^ 2 ≠ 0 := by
      intro h0
      have h1 : m11 = 0 := by
        have : m11 ^ 2 ≤ 0 := by linarith [sq_nonneg m12]
        exact sq_eq_zero_iff.1 (le_antisymm this (sq_nonneg m11))
      have h2 : m12 = 0 := by
        have : m12 ^ 2 ≤ 0 := by linarith [sq_nonneg m11]
        exact sq_eq_zero_iff.1 (le_antisymm this (sq_nonneg m12))
      apply hdetM; rw [h1, h2]; ring
    exact quadForm_pos T e (u := (m11, m12)) hne
  hdet := by
    have hid : (e.s11 * m11 ^ 2 + 2 * e.s12 * m11 * m12 + e.s22 * m12 ^ 2) *
        (e.s11 * m21 ^ 2 + 2 * e.s12 * m21 * m22 + e.s22 * m22 ^ 2) -
        (e.s11 * m11 * m21 + e.s12 * (m11 * m22 + m12 * m21) + e.s22 * m12 * m22) ^ 2 =
        (m11 * m22 - m12 * m21) ^ 2 * e.det := by
      simp only [det]; ring
    rw [hid]
    exact mul_pos (sq_pos_of_ne_zero hdetM) e.hdet

lemma affineMap_det (e : ShapeEllipseU T) (m11 m12 m21 m22 tx ty : T.carrier)
    (hdetM : m11 * m22 - m12 * m21 ≠ 0) :
    (e.affineMap m11 m12 m21 m22 tx ty hdetM).det = (m11 * m22 - m12 * m21) ^ 2 * e.det := by
  simp only [affineMap, det]; ring

lemma affineMap_area (e : ShapeEllipseU T) (m11 m12 m21 m22 tx ty : T.carrier)
    (hdetM : m11 * m22 - m12 * m21 ≠ 0) :
    (e.affineMap m11 m12 m21 m22 tx ty hdetM).area = |m11 * m22 - m12 * m21| * e.area := by
  simp only [area, affineMap_det]
  rw [sqrtU_mul T (sq_nonneg _), sqrtU_sq_eq_abs]
  ring

lemma affineMap_supportFn (e : ShapeEllipseU T) (m11 m12 m21 m22 tx ty : T.carrier)
    (hdetM : m11 * m22 - m12 * m21 ≠ 0) (u : T.carrier × T.carrier) :
    (e.affineMap m11 m12 m21 m22 tx ty hdetM).supportFn u =
      tx * u.1 + ty * u.2 + e.supportFn (m11 * u.1 + m21 * u.2, m12 * u.1 + m22 * u.2) := by
  simp only [affineMap, supportFn, halfWidth, quadForm]
  have hq : (e.s11 * m11 ^ 2 + 2 * e.s12 * m11 * m12 + e.s22 * m12 ^ 2) * u.1 ^ 2 +
      2 * (e.s11 * m11 * m21 + e.s12 * (m11 * m22 + m12 * m21) + e.s22 * m12 * m22) * u.1 * u.2 +
      (e.s11 * m21 ^ 2 + 2 * e.s12 * m21 * m22 + e.s22 * m22 ^ 2) * u.2 ^ 2 =
      e.s11 * (m11 * u.1 + m21 * u.2) ^ 2 +
      2 * e.s12 * (m11 * u.1 + m21 * u.2) * (m12 * u.1 + m22 * u.2) +
      e.s22 * (m12 * u.1 + m22 * u.2) ^ 2 := by ring
  rw [hq]; ring

lemma affineMap_subset_iff (e₁ e₂ : ShapeEllipseU T) (m11 m12 m21 m22 tx ty : T.carrier)
    (hdetM : m11 * m22 - m12 * m21 ≠ 0) :
    (e₁.affineMap m11 m12 m21 m22 tx ty hdetM).toSet ⊆
      (e₂.affineMap m11 m12 m21 m22 tx ty hdetM).toSet ↔ e₁.toSet ⊆ e₂.toSet := by
  rw [subset_iff_supportFn_le T, subset_iff_supportFn_le T]
  constructor
  · intro h u
    set D := m11 * m22 - m12 * m21
    let v : T.carrier × T.carrier := ((m22 * u.1 - m21 * u.2) / D, (-m12 * u.1 + m11 * u.2) / D)
    have hv : (m11 * v.1 + m21 * v.2, m12 * v.1 + m22 * v.2) = u := by
      have hDne : D ≠ 0 := hdetM
      dsimp [v]; ext <;> dsimp <;> field_simp <;> dsimp [D] <;> ring
    have h1 := h v
    rw [e₁.affineMap_supportFn, e₂.affineMap_supportFn, hv] at h1
    linarith
  · intro h u
    rw [e₁.affineMap_supportFn, e₂.affineMap_supportFn]
    linarith [h (m11 * u.1 + m21 * u.2, m12 * u.1 + m22 * u.2)]

/-- Upper-triangular north-pole-preserving affine normalization `T_np : e₀ ↦ B²_T`. -/
def northNorm (e₀ e : ShapeEllipseU T) : ShapeEllipseU T :=
  let m11 := sqrtU T (e₀.s22 / e₀.det)
  let m12 := -e₀.s12 / sqrtU T (e₀.s22 * e₀.det)
  let m22 := 1 / sqrtU T e₀.s22
  let tx := -(m11 * e₀.cx + m12 * e₀.cy)
  let ty := -(m22 * e₀.cy)
  e.affineMap m11 m12 0 m22 tx ty (by
    have h1 : 0 < m11 := sqrtU_pos T (div_pos e₀.s22_pos e₀.hdet)
    have h2 : 0 < m22 := one_div_pos.2 (sqrtU_pos T e₀.s22_pos)
    have hmul : 0 < m11 * m22 := mul_pos h1 h2
    linarith)

lemma northNorm_self (e₀ : ShapeEllipseU T) :
    (e₀.northNorm e₀).toSet = unitDisk2DU T := by
  induction T with
  | real =>
    exact e₀.toRealEllipse.northNorm_self
  | ultra F U ih =>
    obtain ⟨s, rfl⟩ := exists_mkEllipseU e₀
    have hmk : (mkEllipseU (U := U) s).northNorm (mkEllipseU (U := U) s) =
        mkEllipseU (U := U) (fun n => (s n).northNorm (s n)) := by
      apply ShapeEllipseU.ext <;>
        (dsimp only [northNorm, affineMap]; try rw [det_mkEllipseU]
         simp only [mkEllipseU, mkU_ofNat, mkU_zero, mkU_one,
           mkU_div, mkU_mul, mkU_neg, mkU_add, mkU_pow, sqrtU_ultra])
    rw [hmk]
    ext ⟨x, y⟩
    obtain ⟨f1, rfl⟩ := exists_mkU x
    obtain ⟨f2, rfl⟩ := exists_mkU y
    rw [mem_toSet_mkEllipseU_iff, mem_unitDisk2DU_mkU_iff]
    exact ⟨fun h => h.mono fun n hn => by rwa [← ih n (s n)],
           fun h => h.mono fun n hn => by rwa [ih n (s n)]⟩

lemma northNorm_subset_iff (e₀ e₁ e₂ : ShapeEllipseU T) :
    (e₀.northNorm e₁).toSet ⊆ (e₀.northNorm e₂).toSet ↔ e₁.toSet ⊆ e₂.toSet := by
  dsimp [northNorm]
  exact affineMap_subset_iff e₁ e₂ _ _ _ _ _ _ _

/-- Rotation of a `ShapeEllipseU T` by angle `θ`. -/
def rotate (e : ShapeEllipseU T) (θ : T.carrier) : ShapeEllipseU T :=
  e.affineMap (cosU T θ) (-sinU T θ) (sinU T θ) (cosU T θ) 0 0 (by
    have h1 := cosU_sq_add_sinU_sq T θ
    have h2 : cosU T θ * cosU T θ - -sinU T θ * sinU T θ = 1 := by
      have : cosU T θ ^ 2 + sinU T θ ^ 2 = 1 := h1
      linarith
    rw [h2]; exact one_ne_zero)

lemma rotate_subset_iff (e₁ e₂ : ShapeEllipseU T) (θ : T.carrier) :
    (e₁.rotate θ).toSet ⊆ (e₂.rotate θ).toSet ↔ e₁.toSet ⊆ e₂.toSet :=
  affineMap_subset_iff e₁ e₂ _ _ _ _ _ _ _

lemma rotate_supportTheta (e : ShapeEllipseU T) (θ α : T.carrier) :
    (e.rotate θ).supportTheta α = e.supportTheta (α - θ) := by
  dsimp [rotate, supportTheta]
  rw [e.affineMap_supportFn]
  simp only [zero_mul, add_zero, zero_add]
  congr 1
  ext
  · rw [cosU_sub]; ring
  · rw [sinU_sub]; ring

/-! ### Part 4: Algebraic `muMax` Equivalence & Transferred `C18` -/

private lemma muMax_real_eq_spec (e₁ e₂ : ShapeEllipse) :
    (∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 ≠ 0 →
      e₁.halfWidth u / e₂.halfWidth u ≤ (ofRealEllipse e₁).muMax (ofRealEllipse e₂)) ∧
    (∃ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 ∧
      e₁.halfWidth u / e₂.halfWidth u = (ofRealEllipse e₁).muMax (ofRealEllipse e₂)) := by
  set m11 := Real.sqrt (e₂.s22 / e₂.det)
  set m12 := -e₂.s12 / Real.sqrt (e₂.s22 * e₂.det)
  set m22 := 1 / Real.sqrt e₂.s22
  set f₁ := e₂.northNorm e₁
  set f₂ := e₂.northNorm e₂
  have hf₂_set : f₂.toSet = unitDisk2D := e₂.northNorm_self
  have hf₂_hw : ∀ v : ℝ × ℝ, f₂.halfWidth v = Real.sqrt (v.1 ^ 2 + v.2 ^ 2) := fun v => by
    have hsup : ∀ u : ℝ × ℝ, f₂.supportFn u = unitDiskEllipse.supportFn u := fun u => by
      have h1 := (ShapeEllipse.subset_iff_supportFn_le f₂ unitDiskEllipse).1
        (by rw [hf₂_set, unitDiskEllipse_toSet]) u
      have h2 := (ShapeEllipse.subset_iff_supportFn_le unitDiskEllipse f₂).1
        (by rw [hf₂_set, unitDiskEllipse_toSet]) u
      linarith
    have havg := f₂.halfWidth_eq_avg v
    rw [hsup v, hsup (-v.1, -v.2), ← unitDiskEllipse.halfWidth_eq_avg v] at havg
    simpa [unitDiskEllipse, ShapeEllipse.halfWidth] using havg
  have haMax_eq : f₁.aMax = (ofRealEllipse e₁).muMax (ofRealEllipse e₂) := by
    have hs22 : 0 < e₂.s22 := e₂.s22_pos
    have hdet2 : 0 < e₂.det := e₂.hdet
    have hdet_ne : e₂.det ≠ 0 := ne_of_gt hdet2
    have hs22_ne : e₂.s22 ≠ 0 := ne_of_gt hs22
    have hsq1 : Real.sqrt (e₂.s22 / e₂.det) ^ 2 = e₂.s22 / e₂.det :=
      Real.sq_sqrt (le_of_lt (div_pos hs22 hdet2))
    have hsq2 : Real.sqrt (e₂.s22 * e₂.det) ^ 2 = e₂.s22 * e₂.det :=
      Real.sq_sqrt (le_of_lt (mul_pos hs22 hdet2))
    have hsq3 : Real.sqrt e₂.s22 ^ 2 = e₂.s22 := Real.sq_sqrt (le_of_lt hs22)
    have hne2 : Real.sqrt (e₂.s22 * e₂.det) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (mul_pos hs22 hdet2))
    have hq : Real.sqrt (e₂.s22 / e₂.det) / Real.sqrt (e₂.s22 * e₂.det) = 1 / e₂.det := by
      rw [div_eq_div_iff hne2 hdet_ne]
      calc Real.sqrt (e₂.s22 / e₂.det) * e₂.det
          = Real.sqrt (e₂.s22 / e₂.det) * Real.sqrt (e₂.det ^ 2) := by
              rw [Real.sqrt_sq (le_of_lt hdet2)]
        _ = Real.sqrt ((e₂.s22 / e₂.det) * e₂.det ^ 2) := by
              rw [← Real.sqrt_mul (le_of_lt (div_pos hs22 hdet2))]
        _ = Real.sqrt (e₂.s22 * e₂.det) := by congr 1; field_simp
        _ = 1 * Real.sqrt (e₂.s22 * e₂.det) := by ring
    have htr : f₁.trace =
        (e₁.s11 * e₂.s22 + e₁.s22 * e₂.s11 - 2 * e₁.s12 * e₂.s12) / e₂.det := by
      dsimp only [f₁, ShapeEllipse.northNorm, ShapeEllipse.affineMap, ShapeEllipse.trace]
      have hmid : 2 * e₁.s12 * Real.sqrt (e₂.s22 / e₂.det) *
            (-e₂.s12 / Real.sqrt (e₂.s22 * e₂.det)) =
            -2 * e₁.s12 * e₂.s12 / e₂.det := by
        calc 2 * e₁.s12 * Real.sqrt (e₂.s22 / e₂.det) * (-e₂.s12 / Real.sqrt (e₂.s22 * e₂.det))
            = -2 * e₁.s12 * e₂.s12 * (Real.sqrt (e₂.s22 / e₂.det) / Real.sqrt (e₂.s22 * e₂.det)) := by ring
          _ = -2 * e₁.s12 * e₂.s12 * (1 / e₂.det) := by rw [hq]
          _ = -2 * e₁.s12 * e₂.s12 / e₂.det := by ring
      have h1 : e₁.s22 * (-e₂.s12 / Real.sqrt (e₂.s22 * e₂.det)) ^ 2 =
          e₁.s22 * e₂.s12 ^ 2 / (e₂.s22 * e₂.det) := by
        rw [div_pow, neg_sq, hsq2]; ring
      have h2 : e₁.s22 * (1 / Real.sqrt e₂.s22) ^ 2 = e₁.s22 / e₂.s22 := by
        rw [div_pow, one_pow, hsq3]; ring
      rw [hsq1, hmid, h1, h2]
      have hzero : e₁.s11 * (0 : ℝ) ^ 2 + 2 * e₁.s12 * 0 * (1 / Real.sqrt e₂.s22) = 0 := by ring
      rw [hzero, zero_add]
      have hd : e₂.det = e₂.s11 * e₂.s22 - e₂.s12 ^ 2 := rfl
      field_simp [hdet_ne, hs22_ne]
      rw [hd]; ring
    have hdetf : f₁.det = e₁.det / e₂.det := by
      dsimp only [f₁, ShapeEllipse.northNorm]
      rw [ShapeEllipse.affineMap_det]
      have hm : (Real.sqrt (e₂.s22 / e₂.det) * (1 / Real.sqrt e₂.s22) -
          -e₂.s12 / Real.sqrt (e₂.s22 * e₂.det) * 0) ^ 2 = 1 / e₂.det := by
        rw [mul_zero, sub_zero, mul_pow, hsq1, div_pow, one_pow, hsq3]
        field_simp [hs22_ne]
      rw [hm]; ring
    have hdisc : (f₁.s11 - f₁.s22) ^ 2 + 4 * f₁.s12 ^ 2 = f₁.trace ^ 2 - 4 * f₁.det := by
      simp only [ShapeEllipse.trace, ShapeEllipse.det]; ring
    set t12 : ℝ := e₁.s11 * e₂.s22 + e₁.s22 * e₂.s11 - 2 * e₁.s12 * e₂.s12
    have hsqrt_disc : Real.sqrt ((f₁.s11 - f₁.s22) ^ 2 + 4 * f₁.s12 ^ 2) =
        Real.sqrt (t12 ^ 2 - 4 * e₁.det * e₂.det) / e₂.det := by
      have hnn : 0 ≤ t12 ^ 2 - 4 * e₁.det * e₂.det := by
        have h0 : 0 ≤ (f₁.s11 - f₁.s22) ^ 2 + 4 * f₁.s12 ^ 2 := by positivity
        rw [hdisc, htr, hdetf] at h0
        have heq : (t12 / e₂.det) ^ 2 - 4 * (e₁.det / e₂.det) =
            (t12 ^ 2 - 4 * e₁.det * e₂.det) / e₂.det ^ 2 := by field_simp [hdet_ne]
        rw [heq] at h0
        exact (div_nonneg_iff.1 h0).resolve_right (fun h => not_lt_of_ge h.2 (sq_pos_of_pos hdet2)) |>.1
      rw [hdisc, htr, hdetf]
      have heq : (t12 / e₂.det) ^ 2 - 4 * (e₁.det / e₂.det) =
          (t12 ^ 2 - 4 * e₁.det * e₂.det) / e₂.det ^ 2 := by
        field_simp [hdet_ne]
      rw [heq, Real.sqrt_div hnn, Real.sqrt_sq (le_of_lt hdet2)]
    have hstep : Real.sqrt ((f₁.trace + Real.sqrt ((f₁.s11 - f₁.s22) ^ 2 + 4 * f₁.s12 ^ 2)) / 2) =
        Real.sqrt ((t12 + Real.sqrt (t12 ^ 2 - 4 * e₁.det * e₂.det)) / (2 * e₂.det)) := by
      rw [htr, hsqrt_disc]
      congr 1
      field_simp [hdet_ne]
    exact hstep
  have hratio : ∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 ≠ 0 →
      f₁.halfWidth v / Real.sqrt (v.1 ^ 2 + v.2 ^ 2) =
        e₁.halfWidth (m11 * v.1, m12 * v.1 + m22 * v.2) /
          e₂.halfWidth (m11 * v.1, m12 * v.1 + m22 * v.2) := fun v hv => by
    have hhw : ∀ e : ShapeEllipse,
        (e₂.northNorm e).halfWidth v = e.halfWidth (m11 * v.1, m12 * v.1 + m22 * v.2) := fun e => by
      have ha1 := (e₂.northNorm e).halfWidth_eq_avg v
      have ha2 := e.halfWidth_eq_avg (m11 * v.1, m12 * v.1 + m22 * v.2)
      have hs1 : (e₂.northNorm e).supportFn v =
          (-(m11 * e₂.cx + m12 * e₂.cy)) * v.1 + (-(m22 * e₂.cy)) * v.2 +
            e.supportFn (m11 * v.1, m12 * v.1 + m22 * v.2) := by
        dsimp only [ShapeEllipse.northNorm]
        rw [e.affineMap_supportFn]
        congr 1; congr 1; ext <;> ring
      have hs2 : (e₂.northNorm e).supportFn (-v.1, -v.2) =
          (-(m11 * e₂.cx + m12 * e₂.cy)) * (-v.1) + (-(m22 * e₂.cy)) * (-v.2) +
            e.supportFn (-(m11 * v.1), -(m12 * v.1 + m22 * v.2)) := by
        dsimp only [ShapeEllipse.northNorm]
        rw [e.affineMap_supportFn]
        congr 1; congr 1; ext <;> ring
      rw [hs1, hs2] at ha1
      dsimp only at ha2
      linarith
    rw [← hf₂_hw v]
    exact congrArg₂ (· / ·) (hhw e₁) (hhw e₂)
  rw [← haMax_eq]
  constructor
  · intro u hu
    let v : ℝ × ℝ := (u.1 / m11, (u.2 - m12 * (u.1 / m11)) / m22)
    have hm11 : m11 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (div_pos e₂.s22_pos e₂.hdet))
    have hm22 : m22 ≠ 0 := ne_of_gt (one_div_pos.2 (Real.sqrt_pos.2 e₂.s22_pos))
    have huv : (m11 * v.1, m12 * v.1 + m22 * v.2) = u := by
      dsimp [v]; ext
      · field_simp
      · field_simp; ring
    have hv : v.1 ^ 2 + v.2 ^ 2 ≠ 0 := by
      intro h0
      have hv1 : v.1 = 0 := sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg v.2]) (sq_nonneg v.1))
      have hv2 : v.2 = 0 := sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg v.1]) (sq_nonneg v.2))
      rw [hv1, hv2] at huv
      simp only [mul_zero, add_zero] at huv
      rw [← huv] at hu; simp at hu
    rw [← huv, ← hratio v hv]
    set r := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
    have hr : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) hv.symm)
    let v0 : ℝ × ℝ := (v.1 / r, v.2 / r)
    have hv0 : v0.1 ^ 2 + v0.2 ^ 2 = 1 := by
      have halg : v0.1 ^ 2 + v0.2 ^ 2 = (v.1 ^ 2 + v.2 ^ 2) / r ^ 2 := by dsimp [v0]; ring
      rw [halg, Real.sq_sqrt (by positivity), div_self hv]
    have hsmul : f₁.halfWidth v = r * f₁.halfWidth v0 := by
      have hv_eq : v = (r * v0.1, r * v0.2) := by
        dsimp [v0]; ext <;> field_simp
      conv_lhs => rw [hv_eq]
      exact f₁.halfWidth_smul (le_of_lt hr) v0
    rw [hsmul, mul_div_cancel_left₀ _ (ne_of_gt hr)]
    exact (f₁.aMin_le_halfWidth_le_aMax hv0).2
  · obtain ⟨v, hv1, hmax, _⟩ := f₁.exists_principal_axes
    let w : ℝ × ℝ := (m11 * v.1, m12 * v.1 + m22 * v.2)
    have hw : w.1 ^ 2 + w.2 ^ 2 ≠ 0 := by
      intro h0
      have hw1 : m11 * v.1 = 0 :=
        sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg w.2]) (sq_nonneg w.1))
      have hw2 : m12 * v.1 + m22 * v.2 = 0 :=
        sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg w.1]) (sq_nonneg w.2))
      have hm11 : m11 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (div_pos e₂.s22_pos e₂.hdet))
      have hm22 : m22 ≠ 0 := ne_of_gt (one_div_pos.2 (Real.sqrt_pos.2 e₂.s22_pos))
      have hv1' : v.1 = 0 := (mul_eq_zero.1 hw1).resolve_left hm11
      rw [hv1', mul_zero, zero_add] at hw2
      have hv2' : v.2 = 0 := (mul_eq_zero.1 hw2).resolve_left hm22
      rw [hv1', hv2'] at hv1; norm_num at hv1
    set rw_ := Real.sqrt (w.1 ^ 2 + w.2 ^ 2)
    have hrw : 0 < rw_ := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) hw.symm)
    refine ⟨(w.1 / rw_, w.2 / rw_), ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity), div_self hw]
    · have hsc : ∀ e : ShapeEllipse, e.halfWidth (w.1 / rw_, w.2 / rw_) = e.halfWidth w / rw_ := fun e => by
        have : (w.1 / rw_, w.2 / rw_) = (rw_⁻¹ * w.1, rw_⁻¹ * w.2) := by ext <;> ring
        rw [this, e.halfWidth_smul (inv_nonneg.2 (le_of_lt hrw)) w]; ring
      rw [hsc e₁, hsc e₂, div_div_div_cancel_right₀ (ne_of_gt hrw),
          ← hratio v (by rw [hv1]; exact one_ne_zero), hv1, Real.sqrt_one, div_one]
      exact hmax

lemma muMax_eq_core (e₁ e₂ : ShapeEllipse) :
    ((ofRealEllipse e₁).muMax (ofRealEllipse e₂) : ℝ) = EllipseOrders.muMax e₁ e₂ := by
  obtain ⟨hub, ⟨u, hu1, heq⟩⟩ := muMax_real_eq_spec e₁ e₂
  have hub' : ∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 ≠ 0 →
      e₁.halfWidth v / e₂.halfWidth v ≤ ((ofRealEllipse e₁).muMax (ofRealEllipse e₂) : ℝ) := hub
  have heq' : e₁.halfWidth u / e₂.halfWidth u = ((ofRealEllipse e₁).muMax (ofRealEllipse e₂) : ℝ) := heq
  let S : Set ℝ := {r : ℝ | ∃ θ : ℝ,
    r = e₁.halfWidth (Real.cos θ, Real.sin θ) / e₂.halfWidth (Real.cos θ, Real.sin θ)}
  change ((ofRealEllipse e₁).muMax (ofRealEllipse e₂) : ℝ) = sSup S
  apply le_antisymm
  · obtain ⟨θ, hcos, hsin⟩ := exists_cosU_sinU .real u hu1
    have hcos' : Real.cos θ = u.1 := hcos
    have hsin' : Real.sin θ = u.2 := hsin
    have hu_eq : u = (Real.cos θ, Real.sin θ) := Prod.ext hcos'.symm hsin'.symm
    rw [← heq', hu_eq]
    have hbdd : BddAbove S := by
      refine ⟨((ofRealEllipse e₁).muMax (ofRealEllipse e₂) : ℝ), ?_⟩
      rintro _ ⟨α, rfl⟩
      exact hub' (Real.cos α, Real.sin α) (by rw [Real.cos_sq_add_sin_sq]; exact one_ne_zero)
    exact le_csSup hbdd ⟨θ, rfl⟩
  · have hne : S.Nonempty := ⟨e₁.halfWidth (1, 0) / e₂.halfWidth (1, 0), 0, by simp⟩
    refine csSup_le hne ?_
    rintro _ ⟨α, rfl⟩
    exact hub' (Real.cos α, Real.sin α) (by rw [Real.cos_sq_add_sin_sq]; exact one_ne_zero)

lemma halfWidth_div_le_muMax : (T : UltraTree) → ∀ (e₁ e₂ : ShapeEllipseU T)
    {u : T.carrier × T.carrier}, u.1 ^ 2 + u.2 ^ 2 ≠ 0 →
    e₁.halfWidth u / e₂.halfWidth u ≤ e₁.muMax e₂
  | .real, e₁, e₂, _, hu => (muMax_real_eq_spec e₁.toRealEllipse e₂.toRealEllipse).1 _ hu
  | .ultra F U, e₁, e₂, ⟨u1, u2⟩, hu => by
      obtain ⟨s₁, rfl⟩ := exists_mkEllipseU e₁
      obtain ⟨s₂, rfl⟩ := exists_mkEllipseU e₂
      obtain ⟨f1, rfl⟩ := exists_mkU u1
      obtain ⟨f2, rfl⟩ := exists_mkU u2
      have hne : ∀ᶠ n in (U : Filter ℕ), (f1 n) ^ 2 + (f2 n) ^ 2 ≠ 0 :=
        Ultrafilter.eventually_not.2 fun h0 =>
          hu (by rw [mkU_pow, mkU_pow, mkU_add, mkU_zero, mkU_eq_iff]; exact h0)
      rw [halfWidth_mkEllipseU, halfWidth_mkEllipseU, mkU_div, muMax_mkEllipseU, mkU_le_iff]
      exact hne.mono fun n hn => halfWidth_div_le_muMax (F n) (s₁ n) (s₂ n) hn

lemma exists_unit_halfWidth_div_eq_muMax : (T : UltraTree) → ∀ (e₁ e₂ : ShapeEllipseU T),
    ∃ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 ∧
      e₁.halfWidth u / e₂.halfWidth u = e₁.muMax e₂
  | .real, e₁, e₂ => (muMax_real_eq_spec e₁.toRealEllipse e₂.toRealEllipse).2
  | .ultra F U, e₁, e₂ => by
      obtain ⟨s₁, rfl⟩ := exists_mkEllipseU e₁
      obtain ⟨s₂, rfl⟩ := exists_mkEllipseU e₂
      let un : ∀ n, (F n).carrier × (F n).carrier := fun n =>
        Classical.choose (exists_unit_halfWidth_div_eq_muMax (F n) (s₁ n) (s₂ n))
      refine ⟨(mkU (fun n => (un n).1), mkU (fun n => (un n).2)), ?_, ?_⟩
      · rw [mkU_pow, mkU_pow, mkU_add, mkU_one, mkU_eq_iff]
        exact Filter.Eventually.of_forall fun n =>
          (Classical.choose_spec (exists_unit_halfWidth_div_eq_muMax (F n) (s₁ n) (s₂ n))).1
      · rw [halfWidth_mkEllipseU, halfWidth_mkEllipseU, mkU_div, muMax_mkEllipseU, mkU_eq_iff]
        exact Filter.Eventually.of_forall fun n =>
          (Classical.choose_spec (exists_unit_halfWidth_div_eq_muMax (F n) (s₁ n) (s₂ n))).2

lemma muMax_box_mono {e₀ e₁ e₂ e₃ : ShapeEllipseU T}
    (h01 : e₀.toSet ⊆ e₁.toSet) (_h12 : e₁.toSet ⊆ e₂.toSet) (h23 : e₂.toSet ⊆ e₃.toSet) :
    e₀.muMax e₃ ≤ e₁.muMax e₂ := by
  obtain ⟨u, hu1, heq⟩ := exists_unit_halfWidth_div_eq_muMax T e₀ e₃
  have hne : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := by rw [hu1]; exact one_ne_zero
  rw [← heq]
  have hw01 := subset_halfWidth_le h01 u
  have hw23 := subset_halfWidth_le h23 u
  have hpos2 := halfWidth_pos e₂ hne
  have hpos3 := halfWidth_pos e₃ hne
  have hstep : e₀.halfWidth u / e₃.halfWidth u ≤ e₁.halfWidth u / e₂.halfWidth u := by
    calc e₀.halfWidth u / e₃.halfWidth u
        ≤ e₁.halfWidth u / e₃.halfWidth u := div_le_div_of_nonneg_right hw01 (le_of_lt hpos3)
      _ ≤ e₁.halfWidth u / e₂.halfWidth u :=
          div_le_div_of_nonneg_left (le_of_lt (halfWidth_pos e₁ hne)) hpos2 hw23
  exact hstep.trans (halfWidth_div_le_muMax T e₁ e₂ hne)

lemma muMax_submult {e₁ e₂ e₃ : ShapeEllipseU T} :
    e₁.muMax e₃ ≤ e₁.muMax e₂ * e₂.muMax e₃ := by
  obtain ⟨u, hu1, heq⟩ := exists_unit_halfWidth_div_eq_muMax T e₁ e₃
  have hne : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := by rw [hu1]; exact one_ne_zero
  rw [← heq]
  have hpos2 : e₂.halfWidth u ≠ 0 := ne_of_gt (halfWidth_pos e₂ hne)
  have hsplit : e₁.halfWidth u / e₃.halfWidth u =
      (e₁.halfWidth u / e₂.halfWidth u) * (e₂.halfWidth u / e₃.halfWidth u) := by
    field_simp
  rw [hsplit]
  exact mul_le_mul (halfWidth_div_le_muMax T e₁ e₂ hne) (halfWidth_div_le_muMax T e₂ e₃ hne)
    (le_of_lt (div_pos (halfWidth_pos e₂ hne) (halfWidth_pos e₃ hne)))
    (le_trans (le_of_lt (div_pos (halfWidth_pos e₁ hne) (halfWidth_pos e₂ hne)))
      (halfWidth_div_le_muMax T e₁ e₂ hne))

lemma muMax_le_one_of_subset {e₁ e₂ : ShapeEllipseU T} (h : e₁.toSet ⊆ e₂.toSet) :
    e₁.muMax e₂ ≤ 1 := by
  obtain ⟨u, hu1, heq⟩ := exists_unit_halfWidth_div_eq_muMax T e₁ e₂
  have hne : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := by rw [hu1]; exact one_ne_zero
  rw [← heq, div_le_one (halfWidth_pos e₂ hne)]
  exact subset_halfWidth_le h u

/-- Transferred Lemma 5.10 (Angle-Containment Bound) over any `T : UltraTree`. -/
lemma lem_5_10_angle_bound_ultra {e₁ e₂ : ShapeEllipseU T} {θ₁ θ₂ : T.carrier}
    (h12 : e₁.toSet ⊆ e₂.toSet)
    (hmax₁ : e₁.halfWidth (cosU T θ₁, sinU T θ₁) = e₁.aMax)
    (hmin₂ : e₂.halfWidth (-sinU T θ₂, cosU T θ₂) = e₂.aMin) :
    e₁.aMin ≤ e₂.aMin ∧ e₁.aMax ≤ e₂.aMax ∧
      e₁.aMax * |sinU T (θ₂ - θ₁)| ≤ e₂.aMin := by
  induction T with
  | real =>
    exact EllipseOrders.Proofs.lem_5_10_angle_bound_proved
      e₁.toRealEllipse e₂.toRealEllipse θ₁ θ₂ h12 hmax₁ hmin₂
  | ultra F U ih =>
    obtain ⟨s₁, rfl⟩ := exists_mkEllipseU e₁
    obtain ⟨s₂, rfl⟩ := exists_mkEllipseU e₂
    obtain ⟨f₁, rfl⟩ := exists_mkU θ₁
    obtain ⟨f₂, rfl⟩ := exists_mkU θ₂
    rw [toSet_subset_mkEllipseU_iff] at h12
    rw [cosU_ultra, sinU_ultra, halfWidth_mkEllipseU, aMax_mkEllipseU, mkU_eq_iff] at hmax₁
    rw [cosU_ultra, sinU_ultra, mkU_neg, halfWidth_mkEllipseU, aMin_mkEllipseU, mkU_eq_iff] at hmin₂
    have hall := (h12.and (hmax₁.and hmin₂)).mono fun n ⟨ha, hb, hc⟩ => ih n ha hb hc
    refine ⟨?_, ?_, ?_⟩
    · rw [aMin_mkEllipseU, aMin_mkEllipseU, mkU_le_iff]; exact hall.mono fun _ h => h.1
    · rw [aMax_mkEllipseU, aMax_mkEllipseU, mkU_le_iff]; exact hall.mono fun _ h => h.2.1
    · rw [aMax_mkEllipseU, aMin_mkEllipseU, mkU_sub, sinU_ultra, mkU_abs, mkU_mul, mkU_le_iff]
      exact hall.mono fun _ h => h.2.2

/-! ### Part 5: Transferred Calculus & Optimization Helpers -/

section RealSupportCalculus

private def realQ (e : ShapeEllipse) (θ : ℝ) : ℝ :=
  e.s11 * Real.cos θ ^ 2 + 2 * e.s12 * Real.cos θ * Real.sin θ + e.s22 * Real.sin θ ^ 2

private def realQ1 (e : ShapeEllipse) (θ : ℝ) : ℝ :=
  2 * (e.s22 - e.s11) * Real.cos θ * Real.sin θ +
    2 * e.s12 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)

private def realQ2 (e : ShapeEllipse) (θ : ℝ) : ℝ :=
  2 * (e.s22 - e.s11) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) -
    8 * e.s12 * Real.cos θ * Real.sin θ

private def realH (e : ShapeEllipse) (θ : ℝ) : ℝ :=
  e.cx * Real.cos θ + e.cy * Real.sin θ + Real.sqrt (realQ e θ)

private def realH1 (e : ShapeEllipse) (θ : ℝ) : ℝ :=
  -e.cx * Real.sin θ + e.cy * Real.cos θ + realQ1 e θ / (2 * Real.sqrt (realQ e θ))

private def realH2 (e : ShapeEllipse) (θ : ℝ) : ℝ :=
  e.det / (Real.sqrt (realQ e θ)) ^ 3 - realH e θ

private lemma hasDerivAt_realQ (e : ShapeEllipse) (θ : ℝ) :
    HasDerivAt (realQ e) (realQ1 e θ) θ := by
  have h1 : HasDerivAt (fun t => e.s11 * Real.cos t ^ 2)
      (e.s11 * (2 * Real.cos θ ^ 1 * -Real.sin θ)) θ :=
    (((Real.hasDerivAt_cos θ).pow 2).const_mul e.s11)
  have h2 : HasDerivAt (fun t => 2 * e.s12 * Real.cos t * Real.sin t)
      ((2 * e.s12 * -Real.sin θ) * Real.sin θ + (2 * e.s12 * Real.cos θ) * Real.cos θ) θ :=
    (((Real.hasDerivAt_cos θ).const_mul (2 * e.s12)).mul (Real.hasDerivAt_sin θ))
  have h3 : HasDerivAt (fun t => e.s22 * Real.sin t ^ 2)
      (e.s22 * (2 * Real.sin θ ^ 1 * Real.cos θ)) θ :=
    (((Real.hasDerivAt_sin θ).pow 2).const_mul e.s22)
  have hsum := (h1.add h2).add h3
  have heq : realQ1 e θ =
      e.s11 * (2 * Real.cos θ ^ 1 * -Real.sin θ) +
        (2 * e.s12 * -Real.sin θ * Real.sin θ + 2 * e.s12 * Real.cos θ * Real.cos θ) +
        e.s22 * (2 * Real.sin θ ^ 1 * Real.cos θ) := by
    simp only [realQ1]; ring
  rw [heq]; exact hsum

private lemma hasDerivAt_realQ1 (e : ShapeEllipse) (θ : ℝ) :
    HasDerivAt (realQ1 e) (realQ2 e θ) θ := by
  have h1 : HasDerivAt (fun t => 2 * (e.s22 - e.s11) * Real.cos t * Real.sin t)
      ((2 * (e.s22 - e.s11) * -Real.sin θ) * Real.sin θ +
        (2 * (e.s22 - e.s11) * Real.cos θ) * Real.cos θ) θ :=
    (((Real.hasDerivAt_cos θ).const_mul (2 * (e.s22 - e.s11))).mul (Real.hasDerivAt_sin θ))
  have h2 : HasDerivAt (fun t => 2 * e.s12 * (Real.cos t ^ 2 - Real.sin t ^ 2))
      (2 * e.s12 * (2 * Real.cos θ ^ 1 * -Real.sin θ - 2 * Real.sin θ ^ 1 * Real.cos θ)) θ :=
    ((((Real.hasDerivAt_cos θ).pow 2).sub ((Real.hasDerivAt_sin θ).pow 2)).const_mul (2 * e.s12))
  have hsum := h1.add h2
  have heq : realQ2 e θ =
      (2 * (e.s22 - e.s11) * -Real.sin θ * Real.sin θ +
        2 * (e.s22 - e.s11) * Real.cos θ * Real.cos θ) +
        2 * e.s12 * (2 * Real.cos θ ^ 1 * -Real.sin θ - 2 * Real.sin θ ^ 1 * Real.cos θ) := by
    simp only [realQ2]; ring
  rw [heq]; exact hsum

private lemma realQ_identity (e : ShapeEllipse) (θ : ℝ) :
    2 * realQ2 e θ * realQ e θ - (realQ1 e θ) ^ 2 + 4 * (realQ e θ) ^ 2 = 4 * e.det := by
  simp only [realQ, realQ1, realQ2, ShapeEllipse.det]
  have h1 : (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 = 1 := by
    rw [Real.cos_sq_add_sin_sq]; ring
  rw [← mul_one (4 * (e.s11 * e.s22 - e.s12 ^ 2)), ← h1]
  ring

private lemma hasDerivAt_realH (e : ShapeEllipse) (θ : ℝ) :
    HasDerivAt (realH e) (realH1 e θ) θ := by
  have hqpos : 0 < realQ e θ :=
    e.quadForm_pos (u := (Real.cos θ, Real.sin θ)) (by
      rw [Real.cos_sq_add_sin_sq]; exact one_ne_zero)
  have hlin : HasDerivAt (fun t => e.cx * Real.cos t + e.cy * Real.sin t)
      (e.cx * -Real.sin θ + e.cy * Real.cos θ) θ :=
    ((Real.hasDerivAt_cos θ).const_mul e.cx).add ((Real.hasDerivAt_sin θ).const_mul e.cy)
  have hhw : HasDerivAt (fun t => Real.sqrt (realQ e t))
      (realQ1 e θ / (2 * Real.sqrt (realQ e θ))) θ :=
    (hasDerivAt_realQ e θ).sqrt (ne_of_gt hqpos)
  have hsum := hlin.add hhw
  have heq : realH1 e θ =
      e.cx * -Real.sin θ + e.cy * Real.cos θ + realQ1 e θ / (2 * Real.sqrt (realQ e θ)) := by
    simp only [realH1]; ring
  rw [heq]; exact hsum

private lemma hasDerivAt_realH1 (e : ShapeEllipse) (θ : ℝ) :
    HasDerivAt (realH1 e) (realH2 e θ) θ := by
  have hqpos : 0 < realQ e θ :=
    e.quadForm_pos (u := (Real.cos θ, Real.sin θ)) (by
      rw [Real.cos_sq_add_sin_sq]; exact one_ne_zero)
  have hwpos : 0 < Real.sqrt (realQ e θ) := Real.sqrt_pos.2 hqpos
  have hwne : Real.sqrt (realQ e θ) ≠ 0 := ne_of_gt hwpos
  have hlin : HasDerivAt (fun t => -e.cx * Real.sin t + e.cy * Real.cos t)
      (-e.cx * Real.cos θ + e.cy * -Real.sin θ) θ :=
    ((Real.hasDerivAt_sin θ).const_mul (-e.cx)).add ((Real.hasDerivAt_cos θ).const_mul e.cy)
  have hden : HasDerivAt (fun t => 2 * Real.sqrt (realQ e t))
      (2 * (realQ1 e θ / (2 * Real.sqrt (realQ e θ)))) θ :=
    ((hasDerivAt_realQ e θ).sqrt (ne_of_gt hqpos)).const_mul 2
  have hq := (hasDerivAt_realQ1 e θ).div hden (mul_ne_zero two_ne_zero hwne)
  have hsum := hlin.add hq
  have hsq : Real.sqrt (realQ e θ) ^ 2 = realQ e θ := Real.sq_sqrt (le_of_lt hqpos)
  have hid := realQ_identity e θ
  have heq : realH2 e θ =
      (-e.cx * Real.cos θ + e.cy * -Real.sin θ) +
        (realQ2 e θ * (2 * Real.sqrt (realQ e θ)) -
          realQ1 e θ * (2 * (realQ1 e θ / (2 * Real.sqrt (realQ e θ))))) /
          (2 * Real.sqrt (realQ e θ)) ^ 2 := by
    simp only [realH2, realH]
    have hid' : 4 * e.det =
        2 * realQ2 e θ * Real.sqrt (realQ e θ) ^ 2 - realQ1 e θ ^ 2 +
          4 * Real.sqrt (realQ e θ) ^ 4 := by
      have hsq4 : Real.sqrt (realQ e θ) ^ 4 = realQ e θ ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
      rw [hsq, hsq4]; linarith [hid]
    field_simp [hwne]
    linear_combination hid'
  rw [heq]; exact hsum

private lemma taylor2_real {f f' f'' : ℝ → ℝ} {a b m M : ℝ}
    (hf1 : ∀ t, HasDerivAt f (f' t) t)
    (hf2 : ∀ t, HasDerivAt f' (f'' t) t)
    (hbd : ∀ t ∈ Set.Icc a b, m ≤ f'' t ∧ f'' t ≤ M)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    f x + f' x * (y - x) + (m / 2) * (y - x) ^ 2 ≤ f y ∧
    f y ≤ f x + f' x * (y - x) + (M / 2) * (y - x) ^ 2 := by
  have lower_bound : ∀ (c : ℝ) (g g' g'' : ℝ → ℝ),
      (∀ t, HasDerivAt g (g' t) t) → (∀ t, HasDerivAt g' (g'' t) t) →
      (∀ t ∈ Set.Icc a b, c ≤ g'' t) →
      g x + g' x * (y - x) + (c / 2) * (y - x) ^ 2 ≤ g y := by
    intro c g g' g'' hg1 hg2 hlo
    let h : ℝ → ℝ := fun t => g t - g x - g' x * (t - x) - (c / 2) * (t - x) ^ 2
    let h' : ℝ → ℝ := fun t => g' t - g' x - c * (t - x)
    have hh1 : ∀ t, HasDerivAt h (h' t) t := fun t => by
      have ha := (hg1 t).sub_const (g x)
      have hb : HasDerivAt (fun s => g' x * (s - x)) (g' x * 1) t :=
        ((hasDerivAt_id t).sub_const x).const_mul (g' x)
      have hc : HasDerivAt (fun s => (c / 2) * (s - x) ^ 2) ((c / 2) * (2 * (t - x) ^ 1 * 1)) t :=
        (((hasDerivAt_id t).sub_const x).pow 2).const_mul (c / 2)
      convert (ha.sub hb).sub hc using 1; dsimp [h']; ring
    have hh2 : ∀ t, HasDerivAt h' (g'' t - c) t := fun t => by
      have ha := (hg2 t).sub_const (g' x)
      have hb : HasDerivAt (fun s => c * (s - x)) (c * 1) t :=
        ((hasDerivAt_id t).sub_const x).const_mul c
      convert ha.sub hb using 1; ring
    have hh'0 : h' x = 0 := by simp [h']
    have hh0 : h x = 0 := by simp [h]
    have hh'_nonneg_right : ∀ t ∈ Set.Icc x b, 0 ≤ h' t := fun t ht => by
      have hmono : MonotoneOn h' (Set.Icc a b) :=
        monotoneOn_of_deriv_nonneg (convex_Icc a b)
          (fun s _ => (hh2 s).continuousAt.continuousWithinAt)
          (fun s _ => (hh2 s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hh2 s).deriv]
            linarith [hlo s (interior_subset hs)])
      rw [← hh'0]
      exact hmono hx ⟨le_trans hx.1 ht.1, ht.2⟩ ht.1
    have hh'_nonpos_left : ∀ t ∈ Set.Icc a x, h' t ≤ 0 := fun t ht => by
      have hmono : MonotoneOn h' (Set.Icc a b) :=
        monotoneOn_of_deriv_nonneg (convex_Icc a b)
          (fun s _ => (hh2 s).continuousAt.continuousWithinAt)
          (fun s _ => (hh2 s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hh2 s).deriv]
            linarith [hlo s (interior_subset hs)])
      rw [← hh'0]
      exact hmono ⟨ht.1, le_trans ht.2 hx.2⟩ hx ht.2
    have hhy : 0 ≤ h y := by
      rcases le_total x y with hxy | hyx
      · have hmono : MonotoneOn h (Set.Icc x b) :=
          monotoneOn_of_deriv_nonneg (convex_Icc x b)
            (fun s _ => (hh1 s).continuousAt.continuousWithinAt)
            (fun s _ => (hh1 s).differentiableAt.differentiableWithinAt)
            (fun s hs => by rw [(hh1 s).deriv]; exact hh'_nonneg_right s (interior_subset hs))
        rw [← hh0]
        exact hmono ⟨le_rfl, hx.2⟩ ⟨hxy, hy.2⟩ hxy
      · have hanti : AntitoneOn h (Set.Icc a x) :=
          antitoneOn_of_deriv_nonpos (convex_Icc a x)
            (fun s _ => (hh1 s).continuousAt.continuousWithinAt)
            (fun s _ => (hh1 s).differentiableAt.differentiableWithinAt)
            (fun s hs => by rw [(hh1 s).deriv]; exact hh'_nonpos_left s (interior_subset hs))
        rw [← hh0]
        exact hanti ⟨hy.1, hyx⟩ ⟨hx.1, le_rfl⟩ hyx
    dsimp [h] at hhy; linarith
  refine ⟨lower_bound m f f' f'' hf1 hf2 (fun t ht => (hbd t ht).1), ?_⟩
  have hup := lower_bound (-M) (fun t => -f t) (fun t => -f' t) (fun t => -f'' t)
    (fun t => (hf1 t).neg) (fun t => (hf2 t).neg) (fun t ht => by linarith [(hbd t ht).2])
  linarith

private lemma exists_min_supportDiff_real (e₁ e₂ : ShapeEllipse) {a b : ℝ} (hab : a ≤ b) :
    ∃ θ₀ : ℝ, a ≤ θ₀ ∧ θ₀ ≤ b ∧
      (∀ θ : ℝ, a ≤ θ → θ ≤ b → realH e₂ θ₀ - realH e₁ θ₀ ≤ realH e₂ θ - realH e₁ θ) ∧
      (a < θ₀ → θ₀ < b → realH1 e₂ θ₀ - realH1 e₁ θ₀ = 0) := by
  let f : ℝ → ℝ := fun θ => realH e₂ θ - realH e₁ θ
  have hfderiv : ∀ θ, HasDerivAt f (realH1 e₂ θ - realH1 e₁ θ) θ := fun θ =>
    (hasDerivAt_realH e₂ θ).sub (hasDerivAt_realH e₁ θ)
  have hcont : ContinuousOn f (Set.Icc a b) :=
    (continuous_iff_continuousAt.2 fun θ => (hfderiv θ).continuousAt).continuousOn
  obtain ⟨θ₀, hmem, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hab) hcont
  refine ⟨θ₀, hmem.1, hmem.2, fun θ h1 h2 => hmin ⟨h1, h2⟩, fun ha hb => ?_⟩
  have hloc : IsLocalMin f θ₀ := hmin.isLocalMin (Icc_mem_nhds ha hb)
  rw [← (hfderiv θ₀).deriv]
  exact hloc.deriv_eq_zero

private lemma deriv_and_sqrt_lipschitz_real (e₁ e₂ : ShapeEllipse) {M : ℝ}
    (hM : 0 < M) (h12 : e₁.toSet ⊆ e₂.toSet)
    (hbd : ∀ θ : ℝ, |realH2 e₂ θ - realH2 e₁ θ| ≤ M) :
    (∀ θ : ℝ, |realH1 e₂ θ - realH1 e₁ θ| ≤ Real.sqrt (2 * M * (realH e₂ θ - realH e₁ θ))) ∧
    (∀ θ₁ θ₂ : ℝ,
      |Real.sqrt (realH e₂ θ₂ - realH e₁ θ₂) - Real.sqrt (realH e₂ θ₁ - realH e₁ θ₁)| ≤
        Real.sqrt (M / 2) * |θ₂ - θ₁|) := by
  let f : ℝ → ℝ := fun θ => realH e₂ θ - realH e₁ θ
  let f' : ℝ → ℝ := fun θ => realH1 e₂ θ - realH1 e₁ θ
  let f'' : ℝ → ℝ := fun θ => realH2 e₂ θ - realH2 e₁ θ
  have hf_nn : ∀ θ, 0 ≤ f θ := fun θ =>
    sub_nonneg.2 ((e₁.subset_iff_supportFn_angle e₂).1 h12 θ)
  have hf1 : ∀ θ, HasDerivAt f (f' θ) θ := fun θ =>
    (hasDerivAt_realH e₂ θ).sub (hasDerivAt_realH e₁ θ)
  have hf2 : ∀ θ, HasDerivAt f' (f'' θ) θ := fun θ =>
    (hasDerivAt_realH1 e₂ θ).sub (hasDerivAt_realH1 e₁ θ)
  have hdv : ∀ θ : ℝ, |f' θ| ≤ Real.sqrt (2 * M * f θ) := fun θ => by
    let s : ℝ := -f' θ / M
    have hup := (taylor2_real hf1 hf2 (a := min θ (θ + s)) (b := max θ (θ + s))
      (m := -M) (M := M) (fun t _ => abs_le.1 (hbd t))
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩).2
    have h0 : 0 ≤ f (θ + s) := hf_nn (θ + s)
    have hsq : f' θ ^ 2 ≤ 2 * M * f θ := by
      have hsimp : f θ + f' θ * (θ + s - θ) + (M / 2) * (θ + s - θ) ^ 2 =
          f θ - f' θ ^ 2 / (2 * M) := by
        dsimp [s]; field_simp [ne_of_gt hM]; ring
      have hdiv : f' θ ^ 2 / (2 * M) ≤ f θ := by linarith
      rw [div_le_iff₀ (by positivity)] at hdiv
      linarith
    calc |f' θ| = Real.sqrt (f' θ ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (2 * M * f θ) := Real.sqrt_le_sqrt hsq
  refine ⟨hdv, fun θ₁ θ₂ => ?_⟩
  have hlip_eps : ∀ ε : ℝ, 0 < ε →
      |Real.sqrt (f θ₂ + ε) - Real.sqrt (f θ₁ + ε)| ≤ Real.sqrt (M / 2) * |θ₂ - θ₁| := by
    intro ε hε
    let g : ℝ → ℝ := fun θ => Real.sqrt (f θ + ε)
    have hg_deriv : ∀ θ, HasDerivAt g (f' θ / (2 * Real.sqrt (f θ + ε))) θ := fun θ => by
      have hpos : 0 < f θ + ε := by linarith [hf_nn θ]
      exact ((hf1 θ).add_const ε).sqrt (ne_of_gt hpos)
    have hgb : ∀ θ, ‖deriv g θ‖ ≤ Real.sqrt (M / 2) := fun θ => by
      have hpos : 0 < f θ + ε := by linarith [hf_nn θ]
      have hden : 0 < 2 * Real.sqrt (f θ + ε) := mul_pos two_pos (Real.sqrt_pos.2 hpos)
      rw [(hg_deriv θ).deriv, Real.norm_eq_abs, abs_div, abs_of_pos hden, div_le_iff₀ hden]
      calc |f' θ| ≤ Real.sqrt (2 * M * f θ) := hdv θ
        _ ≤ Real.sqrt (2 * M * (f θ + ε)) := Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.sqrt (M / 2) * (2 * Real.sqrt (f θ + ε)) := by
            have h2s : (2 : ℝ) * Real.sqrt (f θ + ε) = Real.sqrt (4 * (f θ + ε)) := by
              rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
              have : Real.sqrt 4 = 2 := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
              rw [this]
            rw [h2s, ← Real.sqrt_mul (by positivity)]
            congr 1; ring
    have hdist := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (fun θ _ => (hg_deriv θ).differentiableAt) (fun θ _ => hgb θ) convex_univ
      (Set.mem_univ θ₁) (Set.mem_univ θ₂)
    simpa [Real.norm_eq_abs, g] using hdist
  by_contra hlt
  have hgap : 0 < |Real.sqrt (f θ₂) - Real.sqrt (f θ₁)| - Real.sqrt (M / 2) * |θ₂ - θ₁| := by
    linarith
  set δ := (|Real.sqrt (f θ₂) - Real.sqrt (f θ₁)| - Real.sqrt (M / 2) * |θ₂ - θ₁|) / 3
  have hδ : 0 < δ := by positivity
  have hsqrt_le : ∀ x ≥ 0, Real.sqrt (x + δ ^ 2) ≤ Real.sqrt x + δ := fun x hx => by
    have hnn : 0 ≤ Real.sqrt x + δ := by linarith [Real.sqrt_nonneg x]
    rw [← Real.sqrt_sq hnn]
    apply Real.sqrt_le_sqrt
    nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]
  have h1 : Real.sqrt (f θ₂) ≤ Real.sqrt (f θ₂ + δ ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
  have h2 : Real.sqrt (f θ₂ + δ ^ 2) ≤ Real.sqrt (f θ₂) + δ := hsqrt_le (f θ₂) (hf_nn θ₂)
  have h3 : Real.sqrt (f θ₁) ≤ Real.sqrt (f θ₁ + δ ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
  have h4 : Real.sqrt (f θ₁ + δ ^ 2) ≤ Real.sqrt (f θ₁) + δ := hsqrt_le (f θ₁) (hf_nn θ₁)
  have heps := hlip_eps (δ ^ 2) (sq_pos_of_pos hδ)
  have htri : |Real.sqrt (f θ₂) - Real.sqrt (f θ₁)| ≤
      |Real.sqrt (f θ₂ + δ ^ 2) - Real.sqrt (f θ₁ + δ ^ 2)| + δ := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self (Real.sqrt (f θ₂ + δ ^ 2) - Real.sqrt (f θ₁ + δ ^ 2)),
      neg_le_abs (Real.sqrt (f θ₂ + δ ^ 2) - Real.sqrt (f θ₁ + δ ^ 2))]
  have hδdef : δ = (|Real.sqrt (f θ₂) - Real.sqrt (f θ₁)| - Real.sqrt (M / 2) * |θ₂ - θ₁|) / 3 := rfl
  linarith [heps, htri, hδdef]

end RealSupportCalculus

/-- Global minimizer of `h_{e₂}(θ) - h_{e₁}(θ)` on any closed interval `[a, b]` over any
`T : UltraTree`, with Fermat stationarity `f'(θ₀) = 0` when `a < θ₀ < b`. -/
theorem exists_min_supportDiffU : (T : UltraTree) → ∀ (e₁ e₂ : ShapeEllipseU T)
    {a b : T.carrier}, a ≤ b →
    ∃ θ₀ : T.carrier, a ≤ θ₀ ∧ θ₀ ≤ b ∧
      (∀ θ : T.carrier, a ≤ θ → θ ≤ b →
        e₂.supportTheta θ₀ - e₁.supportTheta θ₀ ≤ e₂.supportTheta θ - e₁.supportTheta θ) ∧
      (a < θ₀ → θ₀ < b → e₂.supportDeriv1 θ₀ - e₁.supportDeriv1 θ₀ = 0)
  | .real, e₁, e₂, _, _, hab =>
      exists_min_supportDiff_real e₁.toRealEllipse e₂.toRealEllipse hab
  | .ultra F U, e₁, e₂, a, b, hab => by
      obtain ⟨s₁, rfl⟩ := exists_mkEllipseU e₁
      obtain ⟨s₂, rfl⟩ := exists_mkEllipseU e₂
      obtain ⟨fa, rfl⟩ := exists_mkU a
      obtain ⟨fb, rfl⟩ := exists_mkU b
      rw [mkU_le_iff] at hab
      classical
      let θn : ∀ n, (F n).carrier := fun n =>
        if hn : fa n ≤ fb n then
          Classical.choose (exists_min_supportDiffU (F n) (s₁ n) (s₂ n) hn)
        else 0
      refine ⟨mkU θn, ?_, ?_, ?_, ?_⟩
      · rw [mkU_le_iff]
        exact hab.mono fun n hn => by
          simp only [θn, hn, ↓reduceDIte]
          exact (Classical.choose_spec (exists_min_supportDiffU (F n) (s₁ n) (s₂ n) hn)).1
      · rw [mkU_le_iff]
        exact hab.mono fun n hn => by
          simp only [θn, hn, ↓reduceDIte]
          exact (Classical.choose_spec (exists_min_supportDiffU (F n) (s₁ n) (s₂ n) hn)).2.1
      · intro θ h1 h2
        obtain ⟨fθ, rfl⟩ := exists_mkU θ
        rw [mkU_le_iff] at h1 h2
        simp only [supportTheta_mkEllipseU, mkU_sub, mkU_le_iff]
        exact (hab.and (h1.and h2)).mono fun n ⟨hn, ha, hb⟩ => by
          simp only [θn, hn, ↓reduceDIte] at ha hb ⊢
          exact (Classical.choose_spec (exists_min_supportDiffU (F n) (s₁ n) (s₂ n) hn)).2.2.1
            (fθ n) ha hb
      · intro ha hb
        rw [mkU_lt_iff] at ha hb
        simp only [supportDeriv1_mkEllipseU, mkU_sub, mkU_zero, mkU_eq_iff]
        exact (hab.and (ha.and hb)).mono fun n ⟨hn, ha', hb'⟩ => by
          simp only [θn, hn, ↓reduceDIte] at ha' hb' ⊢
          exact (Classical.choose_spec (exists_min_supportDiffU (F n) (s₁ n) (s₂ n) hn)).2.2.2
            ha' hb'

/-- Exact 2nd-order Taylor sandwich for `f(θ) = h_{e₂}(θ) - h_{e₁}(θ)` on `[a, b]` over any
`T : UltraTree` given `m ≤ f''(θ) ≤ M` on `[a, b]`. -/
theorem taylor2_boundsU : (T : UltraTree) → ∀ (e₁ e₂ : ShapeEllipseU T)
    {a b m M : T.carrier},
    (∀ θ : T.carrier, a ≤ θ → θ ≤ b →
      m ≤ e₂.supportDeriv2 θ - e₁.supportDeriv2 θ ∧
      e₂.supportDeriv2 θ - e₁.supportDeriv2 θ ≤ M) →
    ∀ {θ₁ θ₂ : T.carrier}, a ≤ θ₁ → θ₁ ≤ b → a ≤ θ₂ → θ₂ ≤ b →
      let f := fun θ => e₂.supportTheta θ - e₁.supportTheta θ
      let f' := fun θ => e₂.supportDeriv1 θ - e₁.supportDeriv1 θ
      f θ₁ + f' θ₁ * (θ₂ - θ₁) + (m / 2) * (θ₂ - θ₁) ^ 2 ≤ f θ₂ ∧
      f θ₂ ≤ f θ₁ + f' θ₁ * (θ₂ - θ₁) + (M / 2) * (θ₂ - θ₁) ^ 2
  | .real, e₁, e₂, _, _, _, _, hbd, _, _, h1a, h1b, h2a, h2b =>
      taylor2_real
        (fun t => (hasDerivAt_realH e₂.toRealEllipse t).sub (hasDerivAt_realH e₁.toRealEllipse t))
        (fun t => (hasDerivAt_realH1 e₂.toRealEllipse t).sub (hasDerivAt_realH1 e₁.toRealEllipse t))
        (fun t ⟨h1, h2⟩ => hbd t h1 h2)
        ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
  | .ultra F U, e₁, e₂, a, b, m, M, hbd, θ₁, θ₂, h1a, h1b, h2a, h2b => by
      obtain ⟨s₁, rfl⟩ := exists_mkEllipseU e₁
      obtain ⟨s₂, rfl⟩ := exists_mkEllipseU e₂
      obtain ⟨fa, rfl⟩ := exists_mkU a
      obtain ⟨fb, rfl⟩ := exists_mkU b
      obtain ⟨fm, rfl⟩ := exists_mkU m
      obtain ⟨fM, rfl⟩ := exists_mkU M
      obtain ⟨f1, rfl⟩ := exists_mkU θ₁
      obtain ⟨f2, rfl⟩ := exists_mkU θ₂
      rw [mkU_le_iff] at h1a h1b h2a h2b
      have hbd_ev : ∀ᶠ n in (U : Filter ℕ),
          ∀ θ : (F n).carrier, fa n ≤ θ → θ ≤ fb n →
            fm n ≤ (s₂ n).supportDeriv2 θ - (s₁ n).supportDeriv2 θ ∧
            (s₂ n).supportDeriv2 θ - (s₁ n).supportDeriv2 θ ≤ fM n := by
        by_contra hnot
        have hnot' := Ultrafilter.eventually_not.2 hnot
        classical
        let θn : ∀ n, (F n).carrier := fun n =>
          if hn : ∃ θ, fa n ≤ θ ∧ θ ≤ fb n ∧
              ¬ (fm n ≤ (s₂ n).supportDeriv2 θ - (s₁ n).supportDeriv2 θ ∧
                 (s₂ n).supportDeriv2 θ - (s₁ n).supportDeriv2 θ ≤ fM n)
          then Classical.choose hn else fa n
        have haθ : mkU (U := U) fa ≤ mkU (U := U) θn := mkU_le_iff.2 (Filter.Eventually.of_forall fun n => by
          by_cases hn : ∃ θ, fa n ≤ θ ∧ θ ≤ fb n ∧
              ¬ (fm n ≤ (s₂ n).supportDeriv2 θ - (s₁ n).supportDeriv2 θ ∧
                 (s₂ n).supportDeriv2 θ - (s₁ n).supportDeriv2 θ ≤ fM n)
          · simp only [θn, hn, ↓reduceDIte]; exact (Classical.choose_spec hn).1
          · simp only [θn, hn, ↓reduceDIte]; exact le_rfl)
        have hθb : mkU (U := U) θn ≤ mkU (U := U) fb := mkU_le_iff.2 ((h1a.and h1b).mono fun n ⟨h1, h2⟩ => by
          by_cases hn : ∃ θ, fa n ≤ θ ∧ θ ≤ fb n ∧
              ¬ (fm n ≤ (s₂ n).supportDeriv2 θ - (s₁ n).supportDeriv2 θ ∧
                 (s₂ n).supportDeriv2 θ - (s₁ n).supportDeriv2 θ ≤ fM n)
          · simp only [θn, hn, ↓reduceDIte]; exact (Classical.choose_spec hn).2.1
          · simp only [θn, hn, ↓reduceDIte]; exact le_trans h1 h2)
        obtain ⟨hlo, hhi⟩ := hbd (mkU θn) haθ hθb
        simp only [supportDeriv2_mkEllipseU, mkU_sub, mkU_le_iff] at hlo hhi
        have hfalse : ∀ᶠ _n in (U : Filter ℕ), False :=
          (hnot'.and (hlo.and hhi)).mono fun n ⟨hn, hl, hh⟩ => by
            have hex : ∃ θ, fa n ≤ θ ∧ θ ≤ fb n ∧
                ¬ (fm n ≤ (s₂ n).supportDeriv2 θ - (s₁ n).supportDeriv2 θ ∧
                   (s₂ n).supportDeriv2 θ - (s₁ n).supportDeriv2 θ ≤ fM n) := by
              by_contra hall'
              apply hn
              intro θ h1 h2
              by_contra hbad
              exact hall' ⟨θ, h1, h2, hbad⟩
            simp only [θn, hex, ↓reduceDIte] at hl hh
            exact (Classical.choose_spec hex).2.2 ⟨hl, hh⟩
        exact U.neBot.ne (Filter.eventually_false_iff_eq_bot.1 hfalse)
      have hall := (hbd_ev.and ((h1a.and h1b).and (h2a.and h2b))).mono fun n ⟨hb, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ =>
        taylor2_boundsU (F n) (s₁ n) (s₂ n) hb a1 b1 a2 b2
      dsimp only
      simp only [supportTheta_mkEllipseU, supportDeriv1_mkEllipseU, mkU_ofNat,
        mkU_sub, mkU_div, mkU_pow, mkU_mul, mkU_add, mkU_le_iff]
      exact ⟨hall.mono fun _ h => h.1, hall.mono fun _ h => h.2⟩

/-- Derivative--value inequality for nonnegative `f = h_{e₂} - h_{e₁}` with `|f''| ≤ M` over any
`T : UltraTree`, plus `√f` Lipschitz bound `|√f(θ₂) - √f(θ₁)| ≤ √(M/2) |θ₂ - θ₁|`. -/
theorem deriv_and_sqrt_lipschitzU : (T : UltraTree) → ∀ (e₁ e₂ : ShapeEllipseU T) {M : T.carrier},
    0 < M → e₁.toSet ⊆ e₂.toSet →
    (∀ θ : T.carrier, |e₂.supportDeriv2 θ - e₁.supportDeriv2 θ| ≤ M) →
    (∀ θ : T.carrier,
      |e₂.supportDeriv1 θ - e₁.supportDeriv1 θ| ≤
        sqrtU T (2 * M * (e₂.supportTheta θ - e₁.supportTheta θ))) ∧
    (∀ θ₁ θ₂ : T.carrier,
      |sqrtU T (e₂.supportTheta θ₂ - e₁.supportTheta θ₂) -
        sqrtU T (e₂.supportTheta θ₁ - e₁.supportTheta θ₁)| ≤
      sqrtU T (M / 2) * |θ₂ - θ₁|)
  | .real, e₁, e₂, _, hM, h12, hbd =>
      deriv_and_sqrt_lipschitz_real e₁.toRealEllipse e₂.toRealEllipse hM h12 hbd
  | .ultra F U, e₁, e₂, M, hM, h12, hbd => by
      obtain ⟨s₁, rfl⟩ := exists_mkEllipseU e₁
      obtain ⟨s₂, rfl⟩ := exists_mkEllipseU e₂
      obtain ⟨fM, rfl⟩ := exists_mkU M
      rw [mkU_zero, mkU_lt_iff] at hM
      rw [toSet_subset_mkEllipseU_iff] at h12
      have hbd_ev : ∀ᶠ n in (U : Filter ℕ),
          ∀ θ : (F n).carrier, |(s₂ n).supportDeriv2 θ - (s₁ n).supportDeriv2 θ| ≤ fM n := by
        by_contra hnot
        have hnot' := Ultrafilter.eventually_not.2 hnot
        classical
        let θn : ∀ n, (F n).carrier := fun n =>
          if hn : ∃ θ, fM n < |(s₂ n).supportDeriv2 θ - (s₁ n).supportDeriv2 θ|
          then Classical.choose hn else 0
        have hθ := hbd (mkU θn)
        simp only [supportDeriv2_mkEllipseU, mkU_sub, mkU_abs, mkU_le_iff] at hθ
        have hfalse : ∀ᶠ _n in (U : Filter ℕ), False :=
          (hnot'.and hθ).mono fun n ⟨hn, hle⟩ => by
            have hex : ∃ θ, fM n < |(s₂ n).supportDeriv2 θ - (s₁ n).supportDeriv2 θ| := by
              push Not at hn; exact hn
            simp only [θn, hex, ↓reduceDIte] at hle
            exact not_le_of_gt (Classical.choose_spec hex) hle
        exact U.neBot.ne (Filter.eventually_false_iff_eq_bot.1 hfalse)
      have hall := (hM.and (h12.and hbd_ev)).mono fun n ⟨hm, hs, hb⟩ =>
        deriv_and_sqrt_lipschitzU (F n) (s₁ n) (s₂ n) hm hs hb
      refine ⟨fun θ => ?_, fun θ₁ θ₂ => ?_⟩
      · obtain ⟨fθ, rfl⟩ := exists_mkU θ
        simp only [supportDeriv1_mkEllipseU, supportTheta_mkEllipseU, mkU_ofNat,
          mkU_sub, mkU_abs, mkU_mul, sqrtU_ultra, mkU_le_iff]
        exact hall.mono fun n hn => hn.1 (fθ n)
      · obtain ⟨f1, rfl⟩ := exists_mkU θ₁
        obtain ⟨f2, rfl⟩ := exists_mkU θ₂
        simp only [supportTheta_mkEllipseU, mkU_ofNat, mkU_sub, sqrtU_ultra, mkU_abs,
          mkU_div, mkU_mul, mkU_le_iff]
        exact hall.mono fun n hn => hn.2 (f1 n) (f2 n)

/-! ### Part 6: Zero-Tarski--Seidenberg Finite-Grid Pullback (`ultraReal` → `ℝ`) -/

/-- Pullback of a finite ellipse grid over `K = ℝ^ℕ / 𝒰` (`ultraReal`) to `ℝ` via
`Filter.Eventually`: if `E : ι → ShapeEllipseU ultraReal` (for finite `ι`) satisfies
order-embedding and any `Filter.Eventually`-hereditary property `P`, then an actual real
grid `Eℝ : ι → ShapeEllipse` satisfies both simultaneously. -/
theorem exists_real_grid_of_ultraReal {ι : Type*} [Fintype ι] [LE ι]
    (E : ι → ShapeEllipseU ultraReal)
    (hord : ∀ x y : ι, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet)
    {P : (ι → ShapeEllipse) → Prop}
    (hP : ∀ᶠ n in (defaultUltra : Filter ℕ),
      P (fun x => (repEllipseU (E x) n).toRealEllipse)) :
    ∃ Eℝ : ι → ShapeEllipse,
      (∀ x y : ι, x ≤ y ↔ (Eℝ x).toSet ⊆ (Eℝ y).toSet) ∧ P Eℝ := by
  have hord_pair : ∀ p : ι × ι,
      ∀ᶠ n in (defaultUltra : Filter ℕ),
        p.1 ≤ p.2 ↔ (repEllipseU (E p.1) n).toSet ⊆ (repEllipseU (E p.2) n).toSet := fun ⟨x, y⟩ => by
    have hiff : (E x).toSet ⊆ (E y).toSet ↔
        ∀ᶠ n in (defaultUltra : Filter ℕ),
          (repEllipseU (E x) n).toSet ⊆ (repEllipseU (E y) n).toSet := by
      have hx := mkEllipseU_repEllipseU (E x)
      have hy := mkEllipseU_repEllipseU (E y)
      conv_lhs => rw [← hx, ← hy]
      exact toSet_subset_mkEllipseU_iff (repEllipseU (E x)) (repEllipseU (E y))
    by_cases hxy : x ≤ y
    · exact (hiff.1 ((hord x y).1 hxy)).mono fun _ h => ⟨fun _ => h, fun _ => hxy⟩
    · have hnsub : ¬ ((E x).toSet ⊆ (E y).toSet) := fun hs => hxy ((hord x y).2 hs)
      have hnev : ∀ᶠ n in (defaultUltra : Filter ℕ),
          ¬ ((repEllipseU (E x) n).toSet ⊆ (repEllipseU (E y) n).toSet) :=
        Ultrafilter.eventually_not.2 fun hev => hnsub (hiff.2 hev)
      exact hnev.mono fun _ hn => ⟨fun h => absurd h hxy, fun hs => absurd hs hn⟩
  have hall := (eventually_forall_fintype hord_pair).and hP
  obtain ⟨n, hord_n, hPn⟩ := hall.exists
  refine ⟨fun x => (repEllipseU (E x) n).toRealEllipse, ?_, hPn⟩
  intro x y
  exact hord_n (x, y)

end ShapeEllipseU

end EllipseOrders
