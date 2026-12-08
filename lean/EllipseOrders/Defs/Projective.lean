module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Defs.Core
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# Projective Klein-Disk Dual Quartic, `SO^+(2,1)` Boosts, and Null-Basis Curvature Inversion

Trust-surface definitions matching Section 2 (`Lemmas 2.1--2.2`), Section 5, and Section 6
(`Lemma 6.1`) of the paper:
- `uStereo`, `tangentLineVec`, `dualQuartic`, `dualCoeff0`..`dualCoeff4`: stereographic unit normal
  `u(w)` from the south pole and exact nonnegative dual quartic `Q_E(w) = ∑_{k=0}^4 A_k(E) w^k`.
- `lorentzJ`, `boostMat`, `shearMat`, `mStarMat`, `boostGamma`, `boostPoint`: `SO^+(2,1)` north-pole
  hyperbolic boost `g_ρ`, parabolic shear `τ_c`, dual matrix `M*(E)`, and exact denominator `γ_ρ(E)`.
- `nullJ`, `nullQ`, `nullQInv`, `nullUpper`: exact `3 × 3` null-basis projective curvature-inversion
  matrices of Lemma 2.2.
- `linSupportDiff`: first-order linearized support difference `q_{E₁, E₂}(u)` of Lemma 2.3.
- `ratioBand`: 3-way multiplicative ratio band `band_{K_0}(r) ∈ {-1, 0, +1}` of Lemma 2.5.
-/

namespace EllipseOrders

/-! ### Stereographic Parametrization & Exact Nonnegative Dual Quartic (Lemma 2.1) -/

/-- Stereographic unit normal `u(w) = (2w/(1+w²), (1-w²)/(1+w²))` (`u(0) = (0, +1)`). -/
noncomputable def uStereo (w : ℝ) : ℝ × ℝ :=
  (2 * w / (1 + w ^ 2), (1 - w ^ 2) / (1 + w ^ 2))

/-- Homogeneous tangent-line vector `ℓ(w) = (2w, 1 - w², -(1 + w²))ᵀ`. -/
def tangentLineVec (w : ℝ) : Fin 3 → ℝ
  | 0 => 2 * w
  | 1 => 1 - w ^ 2
  | 2 => -(1 + w ^ 2)

/-- Exact dual quartic `Q_E(w) = (1 + w²)² ((1 - ⟨c, u(w)⟩)² - u(w)ᵀ Σ u(w))` (Lemma 2.1). -/
noncomputable def dualQuartic (e : ShapeEllipse) (w : ℝ) : ℝ :=
  let u := uStereo w
  (1 + w ^ 2) ^ 2 *
    ((1 - (e.cx * u.1 + e.cy * u.2)) ^ 2 -
      (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2))

/-- Exact degree-0 coefficient `A_0(E) = (1 - c_y)² - Σ_{yy}` of `Q_E(w)`. -/
def dualCoeff0 (e : ShapeEllipse) : ℝ :=
  (1 - e.cy) ^ 2 - e.s22

/-- Exact degree-1 coefficient `A_1(E) = -4 c_x (1 - c_y) - 4 Σ_{xy}` of `Q_E(w)`. -/
def dualCoeff1 (e : ShapeEllipse) : ℝ :=
  -4 * e.cx * (1 - e.cy) - 4 * e.s12

/-- Exact degree-2 coefficient `A_2(E) = 2 (1 - c_y² + Σ_{yy}) + 4 (c_x² - Σ_{xx})` of `Q_E(w)`. -/
def dualCoeff2 (e : ShapeEllipse) : ℝ :=
  2 * (1 - e.cy ^ 2 + e.s22) + 4 * (e.cx ^ 2 - e.s11)

/-- Exact degree-3 coefficient `A_3(E) = -4 c_x (1 + c_y) + 4 Σ_{xy}` of `Q_E(w)`. -/
def dualCoeff3 (e : ShapeEllipse) : ℝ :=
  -4 * e.cx * (1 + e.cy) + 4 * e.s12

/-- Exact degree-4 coefficient `A_4(E) = (1 + c_y)² - Σ_{yy}` of `Q_E(w)`. -/
def dualCoeff4 (e : ShapeEllipse) : ℝ :=
  (1 + e.cy) ^ 2 - e.s22

/-! ### `SO^+(2,1)` North-Pole Boost `g_ρ` and Parabolic Shear `τ_c` (Lemma 2.1(4)--(5)) -/

/-- Minkowski metric `J = diag(1, 1, -1)` on `ℝ³`. -/
def lorentzJ {K : Type*} [Ring K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j =>
    if i = j then (if i = 2 then -1 else 1) else 0

/-- North-pole hyperbolic boost matrix `G_ρ ∈ SO^+(2,1)` (`ρ > 0`, `w̃ = w / ρ`). -/
noncomputable def boostMat (ρ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a := (ρ⁻¹ + ρ) / 2
  let b := (ρ⁻¹ - ρ) / 2
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1
    | 1, 1 => a
    | 1, 2 => -b
    | 2, 1 => -b
    | 2, 2 => a
    | _, _ => 0

/-- Parabolic shear matrix `G_{τ_c} ∈ SO^+(2,1)` fixing `(0, -1)` via `w = w̃ + c`. -/
noncomputable def shearMat (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1
    | 0, 1 => -c
    | 0, 2 => -c
    | 1, 0 => c
    | 1, 1 => 1 - c ^ 2 / 2
    | 1, 2 => -(c ^ 2 / 2)
    | 2, 0 => -c
    | 2, 1 => c ^ 2 / 2
    | 2, 2 => 1 + c ^ 2 / 2

/-- Dual symmetric `3 × 3` matrix `M*(E) = [[Σ - c cᵀ, -c], [-cᵀ, -1]]` of Lemma 2.1. -/
def mStarMat (e : ShapeEllipse) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => e.s11 - e.cx ^ 2
    | 0, 1 => e.s12 - e.cx * e.cy
    | 0, 2 => -e.cx
    | 1, 0 => e.s12 - e.cx * e.cy
    | 1, 1 => e.s22 - e.cy ^ 2
    | 1, 2 => -e.cy
    | 2, 0 => -e.cx
    | 2, 1 => -e.cy
    | 2, 2 => -1

/-- Exact positive boost normalization denominator
`γ_ρ(E) = (1/4) ρ⁻² A_0(E) + (1/2) (1 - c_y² + Σ_{yy}) + (1/4) ρ² A_4(E)`. -/
noncomputable def boostGamma (ρ : ℝ) (e : ShapeEllipse) : ℝ :=
  (1 / 4 : ℝ) * ρ⁻¹ ^ 2 * dualCoeff0 e +
    (1 / 2 : ℝ) * (1 - e.cy ^ 2 + e.s22) +
    (1 / 4 : ℝ) * ρ ^ 2 * dualCoeff4 e

/-- Projective Klein-disk action `g_ρ : B² → B²` of the north-pole hyperbolic boost (`ρ > 0`). -/
noncomputable def boostPoint (ρ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let a := (ρ⁻¹ + ρ) / 2
  let b := (ρ⁻¹ - ρ) / 2
  (p.1 / (a - b * p.2), (a * p.2 - b) / (a - b * p.2))

/-! ### Null-Basis `3 × 3` Projective Curvature-Inversion Matrices (Lemma 2.2) -/

/-- Minkowski form `J_null` in the null basis `(e_+, e_y, e_-)`. -/
def nullJ {K : Type*} [Ring K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 2 => -2
    | 1, 1 => 1
    | 2, 0 => -2
    | _, _ => 0

/-- Conic matrix `Q_null` in the null basis with boundary curvature radius `R_q` (Lemma 2.2). -/
def nullQ {K : Type*} [Field K] (Rq b c : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 2 => -2
    | 1, 1 => Rq⁻¹
    | 1, 2 => b
    | 2, 0 => -2
    | 2, 1 => b
    | 2, 2 => c
    | _, _ => 0

/-- Explicit inverse `Q_null⁻¹` for `Rq ≠ 0` (Lemma 2.2). -/
def nullQInv {K : Type*} [Field K] (Rq b c : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => (b ^ 2 * Rq - c) / 4
    | 0, 1 => b * Rq / 2
    | 0, 2 => -(1 / 2 : K)
    | 1, 0 => b * Rq / 2
    | 1, 1 => Rq
    | 2, 0 => -(1 / 2 : K)
    | _, _ => 0

/-- Upper-triangular stabilizer element `M_null⁻¹ ∈ SO^+(2,1)(K)` fixing `span(e_+)` (Lemma 2.2). -/
def nullUpper {K : Type*} [Field K] (lam mu : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => lam
    | 0, 1 => lam * mu / 2
    | 0, 2 => lam * mu ^ 2 / 4
    | 1, 1 => 1
    | 1, 2 => mu
    | 2, 2 => lam⁻¹
    | _, _ => 0

/-- Lorentz boost `M_{p_0} ∈ SO^+(2,1)` for polar pole `p_0 = (r, 0)` with `0 ≤ r < 1` (Lemma 2.2). -/
noncomputable def poleBoostMat (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let s := Real.sqrt (1 - r ^ 2)
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1 / s
    | 0, 2 => -r / s
    | 1, 1 => 1
    | 2, 0 => -r / s
    | 2, 2 => 1 / s
    | _, _ => 0

/-! ### Linearized Support Difference (Lemma 2.3) & Multiplicative Ratio Band (Lemma 2.5) -/

/-- Linearized support difference `q_{E₁, E₂}(u) = ⟨c₂ - c₁, u⟩ + (1/2) uᵀ (Σ₂ - Σ₁) u`. -/
noncomputable def linSupportDiff (e₁ e₂ : ShapeEllipse) (u : ℝ × ℝ) : ℝ :=
  (e₂.cx - e₁.cx) * u.1 + (e₂.cy - e₁.cy) * u.2 +
    (1 / 2 : ℝ) *
      ((e₂.s11 - e₁.s11) * u.1 ^ 2 +
       2 * (e₂.s12 - e₁.s12) * u.1 * u.2 +
       (e₂.s22 - e₁.s22) * u.2 ^ 2)

/-- Multiplicative ratio band `band_{K_0}(r) ∈ {-1, 0, +1}` of Lemma 2.5. -/
noncomputable def ratioBand (K₀ r : ℝ) : Int :=
  if r < K₀⁻¹ then -1 else if r ≤ K₀ then 0 else 1

end EllipseOrders
