module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import EllipseOrders.Paper.Statements

@[expose] public section

/-!
# Standalone Palomar Solution: Resolution of the Felsner--Fishburn--Trotter (1999) Conjecture over `ℝ`

Proves all 9 flagship 100%-unconditional main theorems matching `RegistryChallenge.lean`
verbatim in `namespace EllipseOrdersRegistry`, directly from `EllipseOrders.Paper.Statements`:
- `thm_1_1_main` (Theorem 1.1(1)--(3))
- `prop_1_2_collinear_3d` (Proposition 1.2)
- `cor_5_12_case_ii_refutation` (Corollary 5.12)
- `thm_6_3_near_disk_reduction` (Theorem 6.3)
- `thm_1_1_trig2_to_neardisk` (Theorem 1.1(2))
- `prop_7_1_grid_3_4` (Proposition 7.1)
- `thm_7_2_grid_4_4` (Theorem 7.2, Part 1)
- `thm_7_2_grid_5_4` (Theorem 7.2, Part 2)
- `sec_8_trig_k_lower_bound` (Section 8)
-/

namespace EllipseOrdersRegistry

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

end ShapeEllipse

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

/-! ### Flagship Unconditional Main Theorems over `ℝ` -/

/-- Theorem 1.1(1)--(3) (Main Theorem — Unconditional Resolution of the Felsner--Fishburn--Trotter
(1999) Conjecture over `ℝ`):
(1) there exists `M₀ ≥ 6` such that `[M₀]^4` admits no planar ellipse inclusion embedding
(fixing `d_max(ℰ(ℝ²)) = 3` together with Proposition 1.2);
(2) every `[m]^4` with `m ≤ 5` embeds into planar ellipses (`M₀ ≥ 6`);
(3) there exists `N₀ > 0` such that `[N₀]^4` admits no arbitrary (even nonlinear or discontinuous)
order-embedding into `(Trig_{≤ 2}(S¹), ≤_pt)`. -/
theorem thm_1_1_main :
    (∃ M₀ : ℕ, 6 ≤ M₀ ∧ ¬ HasEllipseGridEmbedding 4 M₀) ∧
    (∀ m : ℕ, m ≤ 5 → HasEllipseGridEmbedding 4 m) ∧
    (∃ N₀ : ℕ, 0 < N₀ ∧ ¬ HasTrig2GridEmbedding N₀) :=
  EllipseOrders.Paper.thm_1_1_main

/-- Proposition 1.2 (Collinear-Axis Ellipse Universality for `d = 3`):
every finite poset of order dimension at most 3 (given by three injective linear-extension ranks
`r₁, r₂, r₃ : α → ℕ`) admits an inclusion representation by filled planar ellipses whose major
axes all lie on the `x`-axis; in particular every 3D grid `[n]^3` embeds into collinear-axis
planar ellipses. -/
theorem prop_1_2_collinear_3d :
    (∀ (α : Type) [Fintype α] [PartialOrder α] (r₁ r₂ r₃ : α → ℕ),
      Function.Injective r₁ → Function.Injective r₂ → Function.Injective r₃ →
      (∀ x y : α, x ≤ y ↔ r₁ x ≤ r₁ y ∧ r₂ x ≤ r₂ y ∧ r₃ x ≤ r₃ y) →
      ∃ E : α → Set (ℝ × ℝ),
        (∀ x, IsCollinearAxisEllipse (E x)) ∧
        (∀ x, IsPlanarEllipse (E x)) ∧
        (∀ x y, x ≤ y ↔ E x ⊆ E y)) ∧
    (∀ n : ℕ, ∃ E : (Fin 3 → Fin n) → Set (ℝ × ℝ),
      (∀ x, IsCollinearAxisEllipse (E x)) ∧
      (∀ x, IsPlanarEllipse (E x)) ∧
      (∀ x y, x ≤ y ↔ E x ⊆ E y)) :=
  EllipseOrders.Paper.prop_1_2_collinear_3d

/-- Corollary 5.12 (Complete Refutation of Case II — Uniform Exponential Area Growth):
unconditionally over `ℝ`, there exists a finite integer `M_exp ≥ 2` such that no planar ellipse
order `E : [M_exp]^4 → ℰ(ℝ²)` satisfies uniform `≥ 2×` area growth along the fourth coordinate
axis. -/
theorem cor_5_12_case_ii_refutation :
    ∃ M_exp : ℕ, 2 ≤ M_exp ∧ ¬ HasExpAreaGridEmbedding M_exp := by
  obtain ⟨M_exp, hM, hNo⟩ := EllipseOrders.Paper.cor_5_12_case_ii_refutation
  refine ⟨M_exp, hM, fun ⟨E, hord, harea⟩ => hNo ⟨fun x =>
    ⟨(E x).cx, (E x).cy, (E x).s11, (E x).s12, (E x).s22, (E x).hs11, (E x).hdet⟩, hord, harea⟩⟩

/-- Lemma 6.2 & Theorem 6.3 (Real-Field Refutation of the Near-Disk Regime from Case-II Refutation):
unconditionally over `ℝ`, if uniform `≥ 2×` exponential-area grids fail at `M_exp ≥ 2`, then
there exists `N_A > 0` such that no near-disk embedding `[N_A]^4 → ℰ(B²_ℝ)` with `d_H ≤ 10⁻⁴`
exists. -/
theorem thm_6_3_near_disk_reduction (M_exp : ℕ) (hM : 2 ≤ M_exp)
    (hNoExp : ¬ HasExpAreaGridEmbedding M_exp) :
    ∃ N_A : ℕ, 0 < N_A ∧ ¬ HasNearDiskGridEmbedding N_A (1 / 10000 : ℝ) := by
  have hNoLib : ¬ EllipseOrders.HasExpAreaGridEmbedding M_exp :=
    fun ⟨E, hord, harea⟩ => hNoExp ⟨fun x =>
      ⟨(E x).cx, (E x).cy, (E x).s11, (E x).s12, (E x).s22, (E x).hs11, (E x).hdet⟩, hord, harea⟩
  obtain ⟨N_A, hN, hNoND⟩ := EllipseOrders.Paper.thm_6_3_near_disk_reduction M_exp hM hNoLib
  refine ⟨N_A, hN, fun ⟨E, hnd, hord⟩ => hNoND ⟨fun x =>
    ⟨(E x).cx, (E x).cy, (E x).s11, (E x).s12, (E x).s22, (E x).hs11, (E x).hdet⟩, hnd, hord⟩⟩

/-- Theorem 1.1(2) Perturbation Reduction (`Trig_{≤ 2}(S¹)` to Near-Disk Planar Ellipses):
unconditionally, for every `N₀ ≥ 1` and `η > 0`, any (even nonlinear or discontinuous)
order-embedding `[N₀]^4 ↪ (Trig_{≤ 2}(S¹), ≤_pt)` yields a near-disk planar ellipse embedding
`[N₀]^4 ↪ ℰ(B²_ℝ)` with `d_H ≤ η`. -/
theorem thm_1_1_trig2_to_neardisk (N₀ : ℕ) (η : ℝ) (hN : 0 < N₀) (hη : 0 < η)
    (hTrig : HasTrig2GridEmbedding N₀) :
    HasNearDiskGridEmbedding N₀ η := by
  obtain ⟨E, hnd, hord⟩ := EllipseOrders.Paper.thm_1_1_trig2_to_neardisk N₀ η hN hη hTrig
  exact ⟨fun x =>
    ⟨(E x).cx, (E x).cy, (E x).s11, (E x).s12, (E x).s22, (E x).hs11, (E x).hdet⟩, hnd, hord⟩

/-- Proposition 7.1 (Closed-Form Planar Ellipse Embedding of `[3]^4`):
for every `0 < ε ≤ 1/100`, the explicit rank-one quadratic family `grid34Set ε` embeds
`{0, 1, 2}^4` into `(ℰ(ℝ²), ⊆)`; in particular both `[3]^4` and `[2]^4` embed. -/
theorem prop_7_1_grid_3_4 :
    (∀ ε : ℝ, 0 < ε → ε ≤ (1 / 100 : ℝ) →
      (∀ a : Fin 4 → Fin 3, IsPlanarEllipse (grid34Set ε a)) ∧
      (∀ a b : Fin 4 → Fin 3, a ≤ b ↔ grid34Set ε a ⊆ grid34Set ε b)) ∧
    HasEllipseGridEmbedding 4 3 ∧
    HasEllipseGridEmbedding 4 2 :=
  EllipseOrders.Paper.prop_7_1_grid_3_4

/-- Theorem 7.2, Part 1 (`[4]^4` Exact Rational S-Lemma Certificate):
the 4-dimensional grid `[4]^4` embeds into `(ℰ(ℝ²), ⊆)`. -/
theorem thm_7_2_grid_4_4 : HasEllipseGridEmbedding 4 4 :=
  EllipseOrders.Paper.thm_7_2_grid_4_4

/-- Theorem 7.2, Part 2 (`[5]^4` Exact Rational S-Lemma Certificate & `M_0 ≥ 6`):
the 4-dimensional grid `[5]^4` embeds into `(ℰ(ℝ²), ⊆)`, and hence `[m]^4` embeds for every
`m ≤ 5`. -/
theorem thm_7_2_grid_5_4 :
    HasEllipseGridEmbedding 4 5 ∧
    ∀ m : ℕ, m ≤ 5 → HasEllipseGridEmbedding 4 m :=
  EllipseOrders.Paper.thm_7_2_grid_5_4

/-- Section 8 (Linear `(k + 1)`-Dimensional Universality in `Trig_{≤ k}(S¹)`):
for every `k ≥ 1`, every finite poset of order dimension `≤ k + 1` admits a pointwise
order-embedding into `(Trig_{≤ k}(S¹), ≤_pt)`; in particular for `k = 2`, every finite
3-dimensional poset embeds into `(Trig_{≤ 2}(S¹), ≤_pt)`. -/
theorem sec_8_trig_k_lower_bound :
    (∀ (k : ℕ), 1 ≤ k →
      ∀ (α : Type) [Fintype α] [PartialOrder α] (r : Fin (k + 1) → α → ℕ),
      (∀ x y : α, x ≤ y ↔ ∀ i, r i x ≤ r i y) →
      ∃ f : α → ℝ × (Fin k → ℝ) × (Fin k → ℝ),
        ∀ x y : α, x ≤ y ↔ trigKLe k (f x) (f y)) ∧
    (∀ (α : Type) [Fintype α] [PartialOrder α] (r₁ r₂ r₃ : α → ℕ),
      (∀ x y : α, x ≤ y ↔ r₁ x ≤ r₁ y ∧ r₂ x ≤ r₂ y ∧ r₃ x ≤ r₃ y) →
      ∃ f : α → (ℝ × ℝ × ℝ × ℝ × ℝ), ∀ x y : α, x ≤ y ↔ trig2Le (f x) (f y)) :=
  EllipseOrders.Paper.sec_8_trig_k_lower_bound

end EllipseOrdersRegistry
