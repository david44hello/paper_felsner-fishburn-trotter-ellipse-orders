module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Core Definitions: Planar Ellipses, Containment Orders, and Trigonometric Polynomials

Trust-surface definitions matching Sections 1, 2, 5, 6, 7, and 8 of
*The Felsner--Fishburn--Trotter (1999) Conjecture Is True:
Not All 4-Dimensional Posets Are Planar Ellipse Orders*:
- `ellipseSet`, `IsPlanarEllipse`, `IsCollinearAxisEllipse`, `unitDisk2D`:
  non-degenerate closed filled planar ellipses `ℰ(ℝ²)`, collinear-axis ellipses, and `B²_ℝ`.
- `ShapeEllipse`: center `c = (cx, cy)` and symmetric positive-definite shape matrix
  `Σ = [[s11, s12], [s12, s22]]`, with `toSet`, `area`, `halfWidth`, `supportFn`, `nearDisk`,
  `semiAxisMin`, `semiAxisMax`, `muMax`, and `polarDualSet`.
- `trig2Eval`, `trig2Le`, `trigKEval`, `trigKLe`: degree-`≤ 2` and degree-`≤ k` trigonometric
  polynomials ordered pointwise on `S¹`.
- `HasEllipseGridEmbedding`, `HasNearDiskGridEmbedding`, `HasExpAreaGridEmbedding`,
  `HasTrig2GridEmbedding`: 4D and `d`-D finite grid containment order embeddings.
-/

namespace EllipseOrders

/-! ### Planar Filled Ellipses (`ℰ(ℝ²)`) -/

/-- Closed unit disk `B²_ℝ = {(x, y) ∈ ℝ² : x² + y² ≤ 1}`. -/
def unitDisk2D : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

/-- Closed filled ellipse with center `(cx, cy)` and symmetric inverse-shape matrix
`A = [[a11, a12], [a12, a22]]`:
`{(x, y) ∈ ℝ² : a11 (x - cx)² + 2 a12 (x - cx)(y - cy) + a22 (y - cy)² ≤ 1}`. -/
def ellipseSet (cx cy a11 a12 a22 : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ |
    a11 * (p.1 - cx) ^ 2 + 2 * a12 * (p.1 - cx) * (p.2 - cy) + a22 * (p.2 - cy) ^ 2 ≤ 1}

/-- `E ⊆ ℝ²` is a non-degenerate closed filled planar ellipse (`E ∈ ℰ(ℝ²)`):
`A = [[a11, a12], [a12, a22]]` is symmetric positive definite (`a11 > 0`, `det A > 0`). -/
def IsPlanarEllipse (E : Set (ℝ × ℝ)) : Prop :=
  ∃ cx cy a11 a12 a22 : ℝ,
    0 < a11 ∧ 0 < a11 * a22 - a12 ^ 2 ∧ E = ellipseSet cx cy a11 a12 a22

/-- `E ⊆ ℝ²` is a non-degenerate filled planar ellipse whose major axis lies on the `x`-axis
(`0 < b ≤ a`, centered at `(cx, 0)`, Proposition 1.2). -/
def IsCollinearAxisEllipse (E : Set (ℝ × ℝ)) : Prop :=
  ∃ cx a b : ℝ, 0 < b ∧ b ≤ a ∧ E = ellipseSet cx 0 (1 / a ^ 2) 0 (1 / b ^ 2)

/-! ### Shape-Matrix Parametrization of Planar Ellipses -/

/-- A non-degenerate closed filled planar ellipse parametrized by its center `c = (cx, cy)` and
symmetric positive-definite shape matrix `Σ = [[s11, s12], [s12, s22]]` (`s11 > 0`, `det Σ > 0`). -/
structure ShapeEllipse where
  cx : ℝ
  cy : ℝ
  s11 : ℝ
  s12 : ℝ
  s22 : ℝ
  hs11 : 0 < s11
  hdet : 0 < s11 * s22 - s12 ^ 2

namespace ShapeEllipse

/-- Determinant `det Σ = s11 s22 - s12² > 0`. -/
def det (e : ShapeEllipse) : ℝ :=
  e.s11 * e.s22 - e.s12 ^ 2

/-- Trace `tr Σ = s11 + s22`. -/
def trace (e : ShapeEllipse) : ℝ :=
  e.s11 + e.s22

/-- Underlying filled subset `E = {z ∈ ℝ² : (z - c)ᵀ Σ⁻¹ (z - c) ≤ 1}` of `ℝ²`. -/
noncomputable def toSet (e : ShapeEllipse) : Set (ℝ × ℝ) :=
  ellipseSet e.cx e.cy (e.s22 / e.det) (-e.s12 / e.det) (e.s11 / e.det)

/-- Algebraic area `Area(E) = π √(det Σ)`. -/
noncomputable def area (e : ShapeEllipse) : ℝ :=
  Real.pi * Real.sqrt e.det

/-- Half-width `w_E(u) = √(uᵀ Σ u)` in direction `u ∈ ℝ²`. -/
noncomputable def halfWidth (e : ShapeEllipse) (u : ℝ × ℝ) : ℝ :=
  Real.sqrt (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2)

/-- Support function `h_E(u) = ⟨c, u⟩ + √(uᵀ Σ u)` in direction `u ∈ ℝ²`. -/
noncomputable def supportFn (e : ShapeEllipse) (u : ℝ × ℝ) : ℝ :=
  e.cx * u.1 + e.cy * u.2 + e.halfWidth u

/-- Near-disk condition `d_H(E, B²_ℝ) = ‖h_E - 1‖_∞ ≤ η` on `S¹`. -/
def nearDisk (e : ShapeEllipse) (η : ℝ) : Prop :=
  ∀ θ : ℝ, |e.supportFn (Real.cos θ, Real.sin θ) - 1| ≤ η

/-- Smaller semi-axis `a_min(E) = √(λ_min(Σ))`. -/
noncomputable def aMin (e : ShapeEllipse) : ℝ :=
  Real.sqrt ((e.trace - Real.sqrt ((e.s11 - e.s22) ^ 2 + 4 * e.s12 ^ 2)) / 2)

/-- Larger semi-axis `a_max(E) = √(λ_max(Σ))`. -/
noncomputable def aMax (e : ShapeEllipse) : ℝ :=
  Real.sqrt ((e.trace + Real.sqrt ((e.s11 - e.s22) ^ 2 + 4 * e.s12 ^ 2)) / 2)

/-- Polar dual `E° = {p ∈ ℝ² : ∀ z ∈ E, ⟨p, z⟩ ≤ 1}` about the origin. -/
def polarDualSet (e : ShapeEllipse) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∀ z ∈ e.toSet, p.1 * z.1 + p.2 * z.2 ≤ 1}

end ShapeEllipse

/-- Affine-invariant maximal-width ratio `μ_max(E₁ ⊂ E₂) = sup_{u ∈ S¹} w_{E₁}(u) / w_{E₂}(u)`. -/
noncomputable def muMax (e₁ e₂ : ShapeEllipse) : ℝ :=
  sSup {r : ℝ | ∃ θ : ℝ,
    r = e₁.halfWidth (Real.cos θ, Real.sin θ) / e₂.halfWidth (Real.cos θ, Real.sin θ)}

/-! ### Trigonometric Polynomials Ordered Pointwise on `S¹` -/

/-- Evaluation of a degree-`≤ 2` trigonometric polynomial
`a₀ + a₁ cos θ + b₁ sin θ + a₂ cos(2θ) + b₂ sin(2θ)`. -/
noncomputable def trig2Eval (c : ℝ × ℝ × ℝ × ℝ × ℝ) (θ : ℝ) : ℝ :=
  c.1 + c.2.1 * Real.cos θ + c.2.2.1 * Real.sin θ +
    c.2.2.2.1 * Real.cos (2 * θ) + c.2.2.2.2 * Real.sin (2 * θ)

/-- Pointwise order on `Trig_{≤ 2}(S¹)`. -/
def trig2Le (c₁ c₂ : ℝ × ℝ × ℝ × ℝ × ℝ) : Prop :=
  ∀ θ : ℝ, trig2Eval c₁ θ ≤ trig2Eval c₂ θ

/-- Evaluation of a degree-`≤ k` trigonometric polynomial
`a₀ + ∑_{j=1}^k (a_j cos(jθ) + b_j sin(jθ))`. -/
noncomputable def trigKEval (k : ℕ) (a0 : ℝ) (a b : Fin k → ℝ) (θ : ℝ) : ℝ :=
  a0 + Finset.univ.sum (fun j : Fin k =>
    a j * Real.cos (((j.1 + 1 : ℕ) : ℝ) * θ) + b j * Real.sin (((j.1 + 1 : ℕ) : ℝ) * θ))

/-- Pointwise order on `Trig_{≤ k}(S¹)`. -/
def trigKLe (k : ℕ) (p₁ p₂ : ℝ × (Fin k → ℝ) × (Fin k → ℝ)) : Prop :=
  ∀ θ : ℝ, trigKEval k p₁.1 p₁.2.1 p₁.2.2 θ ≤ trigKEval k p₂.1 p₂.2.1 p₂.2.2 θ

/-! ### Finite Grid Embeddings & Sharpness Constructions -/

/-- Existence of an inclusion order-embedding `[M]^d ↪ (ℰ(ℝ²), ⊆)`. -/
def HasEllipseGridEmbedding (d M : ℕ) : Prop :=
  ∃ E : (Fin d → Fin M) → Set (ℝ × ℝ),
    (∀ x, IsPlanarEllipse (E x)) ∧ (∀ x y, x ≤ y ↔ E x ⊆ E y)

/-- Existence of a Case-I near-disk ellipse embedding `[M]^4 ↪ (ℰ(B²_ℝ), ⊆)` with `d_H ≤ η`. -/
def HasNearDiskGridEmbedding (M : ℕ) (η : ℝ) : Prop :=
  ∃ E : (Fin 4 → Fin M) → ShapeEllipse,
    (∀ x, (E x).toSet ⊆ unitDisk2D ∧ (E x).nearDisk η) ∧
    (∀ x y, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet)

/-- Existence of a Case-II uniform `≥ 2×` exponential-area ellipse embedding `[M]^4 ↪ (ℰ(ℝ²), ⊆)`
along the fourth coordinate axis. -/
def HasExpAreaGridEmbedding (M : ℕ) : Prop :=
  ∃ E : (Fin 4 → Fin M) → ShapeEllipse,
    (∀ x y, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet) ∧
    (∀ (y : Fin 3 → Fin M) (t : Fin M) (ht : t.1 + 1 < M),
      2 * (E (Fin.snoc y t)).area ≤ (E (Fin.snoc y ⟨t.1 + 1, ht⟩)).area)

/-- Existence of an arbitrary (possibly nonlinear/discontinuous) order-embedding
`[M]^4 ↪ (Trig_{≤ 2}(S¹), ≤_pt)`. -/
def HasTrig2GridEmbedding (M : ℕ) : Prop :=
  ∃ f : (Fin 4 → Fin M) → (ℝ × ℝ × ℝ × ℝ × ℝ),
    ∀ x y, x ≤ y ↔ trig2Le (f x) (f y)

/-- Closed-form quadratic form `Q(a)` for the `[3]^4` embedding of Proposition 7.1 (`0 < ε ≤ 1/100`). -/
def grid34Quad (ε : ℝ) (a : Fin 4 → Fin 3) (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 2 + p.2 ^ 2 - 1 -
    ε * (((a 0).1 : ℝ) * (2 * p.1 + 1) ^ 2 +
         ((a 1).1 : ℝ) * (2 * p.2 + 1) ^ 2 +
         ((a 2).1 : ℝ) * (-2 * p.1 + 1) ^ 2 +
         ((a 3).1 : ℝ) * (-2 * p.2 + 1) ^ 2)

/-- Closed-form planar ellipse `E(a) = {(x, y) ∈ ℝ² : Q(a)(x, y) ≤ 0}` of Proposition 7.1. -/
def grid34Set (ε : ℝ) (a : Fin 4 → Fin 3) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | grid34Quad ε a p ≤ 0}

end EllipseOrders
