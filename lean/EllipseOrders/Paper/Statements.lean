module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Defs.Core
public import EllipseOrders.Defs.Projective
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Analysis.Convex.Basic
import EllipseOrders.Proofs.Collinear3D
import EllipseOrders.Proofs.Grid34
import EllipseOrders.Proofs.Cert44
import EllipseOrders.Proofs.Cert54
import EllipseOrders.Proofs.DualQuartic
import EllipseOrders.Proofs.Linearization
import EllipseOrders.Proofs.BoostArea
import EllipseOrders.Proofs.ProductRamsey
import EllipseOrders.Proofs.RootDichotomy
import EllipseOrders.Proofs.MultiAxisLemmas
import EllipseOrders.Proofs.NearDiskReduction
import EllipseOrders.Proofs.TrackBAdapter
import EllipseOrders.Proofs.TwoSliceWall
import EllipseOrders.Proofs.SingleAxisReduction

@[expose] public section

/-!
# Frozen Statements of All Mapped Claims in the Paper

Canonical statement file for *The Felsner--Fishburn--Trotter (1999) Conjecture Is True:
Not All 4-Dimensional Posets Are Planar Ellipse Orders*.
Contains all 23 mapped declarations (`C01`--`C23`), **ALL 100% UNCONDITIONAL over `ℝ`** from
Lean's three standard foundations (`propext`, `Classical.choice`, `Quot.sound`) alone, with
zero external hypotheses, zero custom foundations, and zero compiler-evaluation bypass:
- `C01`--`C05`: `d = 3` collinear-axis universality (Prop. 1.2), closed-form `[3]^4` (Prop. 7.1),
  kernel-checked rational S-lemma certificates for `[4]^4` & `[5]^4` (Thm. 7.2, `M_0 ≥ 6`),
  and linear `(k + 1)`-dimensional universality in `Trig_{≤ k}(S¹)` (Sec. 8).
- `C06`--`C10`: exact dual quartics & `SO^+(2,1)` boost/shear covariance (Lem. 2.1(1)--(5)),
  null-basis `3 × 3` projective curvature inversion (Lem. 2.2), scale-free support
  linearization (Lem. 2.3(1)), and derivative-value inequality (Lem. 2.4).
- `C11`--`C14`: self-contained finite `d`-D Product Ramsey (Graham--Rothschild 1971),
  Multiplicative Ratio Ramsey (Lem. 2.5), Lexicographic Ramsey & 1D Heavy/Light Dichotomy
  (Lem. 2.6), and Area-Pinching / Root Area-Growth Dichotomy (Lem. 2.7 & Thm. 2.8).
- `C15`--`C18`: multi-axis geometric lemmas (`μ_max` submultiplicative forcing Lem. 5.3,
  `Λ`-iteration boost Lem. 5.8, diagonal axis equivalence Lem. 5.9, angle containment Lem. 5.10).
- `C19`--`C21`: real-field polarity transfer & boost area (Lem. 6.1), Section 6 Case-II ⇒
  Case-I real-field reduction (Lem. 6.2 & Thm. 6.3), and `Trig_{≤ 2}(S¹)` ⇒ near-disk
  perturbation reduction (Thm. 1.1(2)).
- `C22`--`C23`: unconditional Case-II refutation (Cor. 5.12, via iterated real ultrapowers
  `K = ℝ^ℕ/𝒰` and `K* = K^ℕ/𝒰`, Sections 3--5) and the full Main Theorem 1.1(1)--(3) over `ℝ`
  (resolution of the Felsner--Fishburn--Trotter 1999 conjecture, `d_max(ℰ(ℝ²)) = 3`,
  `6 ≤ M_0 < ∞`, and nonlinear `Trig_{≤ 2}(S¹)` obstruction).
-/

namespace EllipseOrders.Paper

open EllipseOrders Matrix

/-! ### Section 1 & 7--8: Universality (`d = 3`) & Sharpness (`M_0 ≥ 6`, `Trig_{≤ k}`) -/

/-- Proposition 1.2 (Collinear-Axis Ellipse Universality for `d = 3`):
every finite poset of order dimension at most 3 admits an inclusion representation by filled
planar ellipses whose major axes all lie on the `x`-axis; in particular every 3D grid `[n]^3`
embeds into collinear-axis planar ellipses. -/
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
  EllipseOrders.Proofs.prop_1_2_collinear_3d_proved

/-- Proposition 7.1 (Closed-Form Planar Ellipse Embedding of `[3]^4`):
for every `0 < ε ≤ 1/100`, the explicit rank-one quadratic family `grid34Set ε` embeds
`{0, 1, 2}^4` into `(ℰ(ℝ²), ⊆)`; in particular both `[3]^4` and `[2]^4` embed. -/
theorem prop_7_1_grid_3_4 :
    (∀ ε : ℝ, 0 < ε → ε ≤ (1 / 100 : ℝ) →
      (∀ a : Fin 4 → Fin 3, IsPlanarEllipse (grid34Set ε a)) ∧
      (∀ a b : Fin 4 → Fin 3, a ≤ b ↔ grid34Set ε a ⊆ grid34Set ε b)) ∧
    HasEllipseGridEmbedding 4 3 ∧
    HasEllipseGridEmbedding 4 2 :=
  EllipseOrders.Proofs.prop_7_1_grid_3_4_proved

/-- Theorem 7.2, Part 1 (`[4]^4` Exact Rational S-Lemma Certificate):
the 4-dimensional grid `[4]^4` (256 ellipses, 768 covering edges, 12 critical witnesses)
embeds into `(ℰ(ℝ²), ⊆)`. -/
theorem thm_7_2_grid_4_4 : HasEllipseGridEmbedding 4 4 :=
  EllipseOrders.Proofs.thm_7_2_grid_4_4_proved

/-- Theorem 7.2, Part 2 (`[5]^4` Exact Rational S-Lemma Certificate & `M_0 ≥ 6`):
the 4-dimensional grid `[5]^4` (625 ellipses, 2,000 covering edges, 16 critical witnesses)
embeds into `(ℰ(ℝ²), ⊆)`, and hence `[m]^4` embeds for every `m ≤ 5`. -/
theorem thm_7_2_grid_5_4 :
    HasEllipseGridEmbedding 4 5 ∧
    ∀ m : ℕ, m ≤ 5 → HasEllipseGridEmbedding 4 m :=
  EllipseOrders.Proofs.thm_7_2_grid_5_4_proved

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
  EllipseOrders.Proofs.sec_8_trig_k_lower_bound_proved

/-! ### Section 2.1: Dual Quartic, `SO^+(2,1)` Boosts, Curvature Inversion, Linearization -/

/-- Lemma 2.1(1)--(4) (Exact Nonnegative Dual Quartic, Case-I Equivalence, Universal Coefficient
Bounds, and `SO^+(2,1)` Boost & Parabolic-Shear Covariance). -/
theorem lem_2_1_dual_quartic_core :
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
        e'.area = e.area / (boostGamma ρ e) ^ ((3 : ℝ) / 2)) :=
  EllipseOrders.Proofs.DualQuartic.lem_2_1_dual_quartic_core_proved

/-- Lemma 2.1(5) (Exact Two-Way Projective Support-Difference Bounds under `g_ρ`):
for `E₁ ⊆ E₂ ⊆ B²_ℝ` and `0 < ρ < 1` with `Ẽ_i = g_ρ(E_i)`, gives exact lower and upper
transfer inequalities between `f_e = h_{E₂} - h_{E₁}` and `f̃_e = h_{Ẽ₂} - h_{Ẽ₁}`. -/
theorem lem_2_1_support_diff_bounds
    (e₁ e₂ e₁' e₂' : ShapeEllipse) (ρ : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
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
        (e₂'.supportFn u' - e₁'.supportFn u') / (norm2 * (α + β * p₁'.2))) :=
  EllipseOrders.Proofs.DualQuartic.lem_2_1_support_diff_bounds_proved
    e₁ e₂ e₁' e₂' ρ hρ0 hρ1 h12 h2B he₁' he₂'

/-- Lemma 2.2 (Exact Null-Basis `3 × 3` Projective Curvature-Inversion Identity):
for every `0 ≤ r < 1`, `M_{p_0} ∈ SO^+(2,1)` preserves `J`, and over any field `K` (of char ≠ 2)
with `Rq ≠ 0` and `lam ≠ 0`, `nullQ` inverts cleanly and upper-triangular null-basis congruence
preserves `(0,0) = (0,1) = (1,0) = 0`, `(0,2) = (2,0) = -2`, and `(1,1) = Rq` (`R(F; q*) = 1/Rq`). -/
theorem lem_2_2_curvature_inversion :
    (∀ r : ℝ, 0 ≤ r → r < 1 →
      (poleBoostMat r)ᵀ * (lorentzJ : Matrix (Fin 3) (Fin 3) ℝ) * poleBoostMat r = lorentzJ) ∧
    (∀ (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (Rq b c lam mu : K),
      Rq ≠ 0 → lam ≠ 0 →
      nullQ Rq b c * nullQInv Rq b c = 1 ∧
      (nullUpper lam mu)ᵀ * (nullJ : Matrix (Fin 3) (Fin 3) K) * nullUpper lam mu = nullJ ∧
      let P := (nullUpper lam mu)ᵀ * ((nullJ : Matrix (Fin 3) (Fin 3) K) * nullQInv Rq b c * nullJ) *
        nullUpper lam mu
      P 0 0 = 0 ∧ P 0 1 = 0 ∧ P 1 0 = 0 ∧ P 0 2 = -2 ∧ P 2 0 = -2 ∧ P 1 1 = Rq) :=
  EllipseOrders.Proofs.DualQuartic.lem_2_2_curvature_inversion_proved

/-- Lemma 2.3(1) (Scale-Free Support Linearization):
for `E₁ ⊆ E₂ ⊆ B²_ℝ` within `η ≤ 1/20` of `B²_ℝ`, `|f_e(u) - q_e(u)| ≤ (16/7) η ‖f_e‖_∞`. -/
theorem lem_2_3_support_linearization
    (e₁ e₂ : ShapeEllipse) (η M : ℝ)
    (hη0 : 0 ≤ η) (hη : η ≤ (1 / 20 : ℝ))
    (h12 : e₁.toSet ⊆ e₂.toSet) (h2B : e₂.toSet ⊆ unitDisk2D)
    (hn1 : e₁.nearDisk η) (hn2 : e₂.nearDisk η)
    (hM : ∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 → e₂.supportFn u - e₁.supportFn u ≤ M) :
    ∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 →
      |(e₂.supportFn u - e₁.supportFn u) - linSupportDiff e₁ e₂ u| ≤ (16 / 7 : ℝ) * η * M :=
  EllipseOrders.Proofs.Linearization.lem_2_3_support_linearization_proved
    e₁ e₂ η M hη0 hη h12 h2B hn1 hn2 hM

/-- Lemma 2.4 (Derivative--Value Inequality):
(1) any nonnegative `C²` function `f : ℝ → ℝ` with `|f''| ≤ M` (`M > 0`) satisfies
`|f'(t)| ≤ √(2 M f(t))`;
(2) for `E₁ ⊆ E₂ ⊆ B²_ℝ` within `η ≤ 1/20` of `B²_ℝ`, `f(θ) = h_{E₂}(cos θ, sin θ) - h_{E₁}(cos θ, sin θ)`
satisfies `|f''(θ)| ≤ 10 η` and `|f'(θ)| ≤ √(20 η f(θ))` for all `θ ∈ ℝ`. -/
theorem lem_2_4_deriv_val :
    (∀ (f : ℝ → ℝ) (M : ℝ), 0 < M → ContDiff ℝ 2 f → (∀ t, 0 ≤ f t) →
      (∀ t, |deriv (deriv f) t| ≤ M) →
      ∀ t, |deriv f t| ≤ Real.sqrt (2 * M * f t)) ∧
    (∀ (e₁ e₂ : ShapeEllipse) (η : ℝ),
      0 ≤ η → η ≤ (1 / 20 : ℝ) →
      e₁.toSet ⊆ e₂.toSet → e₂.toSet ⊆ unitDisk2D →
      e₁.nearDisk η → e₂.nearDisk η →
      let f : ℝ → ℝ := fun θ =>
        e₂.supportFn (Real.cos θ, Real.sin θ) - e₁.supportFn (Real.cos θ, Real.sin θ)
      ∀ θ : ℝ, |deriv (deriv f) θ| ≤ 10 * η ∧ |deriv f θ| ≤ Real.sqrt (20 * η * f θ)) :=
  EllipseOrders.Proofs.Linearization.lem_2_4_deriv_val_proved

/-! ### Section 2.2: Finite Product Ramsey, Ratio Ramsey, Lexicographic Ramsey, & Root Dichotomy -/

/-- Finite `d`-Dimensional `2^d`-Box Product Ramsey Theorem (Graham--Rothschild 1971):
proved unconditionally in Lean for all `d, m, c ≥ 1`. -/
theorem product_ramsey_box (d m c : ℕ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ col : (Fin d → Fin N × Fin N) → Fin c,
      ∃ (ι : Fin d → Fin m → Fin N) (cStar : Fin c),
        (∀ i, StrictMono (ι i)) ∧
        ∀ (a b : Fin d → Fin m), (∀ i, a i < b i) →
          col (fun i => (ι i (a i), ι i (b i))) = cStar :=
  EllipseOrders.Proofs.product_ramsey_box_proved d m c hc

/-- Lemma 2.5 (Universal `2^3`-Box Multiplicative Ratio Ramsey):
for every `K₀ > 1` and `M ∈ ℕ`, every positive function `ρ : [N]^3 → ℝ_{>0}` restricts to a
product subgrid `[M]^3` with constant band sign `(c₁*, c₂*, c₃*) ∈ {-1, 0, +1}^3` along every
coordinate edge; when `(c₁*, c₂*, c₃*) = (0, 0, 0)`, all ratios stay in `[K₀⁻³, K₀³]`. -/
theorem lem_2_5_ratio_ramsey (K₀ : ℝ) (hK₀ : 1 < K₀) (M : ℕ) :
    ∃ N : ℕ, ∀ ρ : (Fin 3 → Fin N) → ℝ, (∀ x, 0 < ρ x) →
      ∃ (ι : Fin 3 → Fin M → Fin N) (cStar : Fin 3 → Int),
        (∀ i, StrictMono (ι i)) ∧
        (∀ j, cStar j = -1 ∨ cStar j = 0 ∨ cStar j = 1) ∧
        (∀ (j : Fin 3) (x y : Fin 3 → Fin M),
          (∀ i, i ≠ j → x i = y i) → x j < y j →
          ratioBand K₀ (ρ (fun i => ι i (y i)) / ρ (fun i => ι i (x i))) = cStar j) ∧
        ((∀ j, cStar j = 0) → ∀ x y : Fin 3 → Fin M,
          K₀ ^ (-3 : ℤ) ≤ ρ (fun i => ι i (y i)) / ρ (fun i => ι i (x i)) ∧
          ρ (fun i => ι i (y i)) / ρ (fun i => ι i (x i)) ≤ K₀ ^ (3 : ℤ)) :=
  EllipseOrders.Proofs.lem_2_5_ratio_ramsey_proved K₀ hK₀ M

/-- Lemma 2.6 (Lexicographic Ramsey and 1D Heavy/Light Block Dichotomy):
for every `d ≥ 1`, `M ≥ 2`, `C' ≥ 2`, every function `f : [N]^d → ℝ` restricts to a product
subgrid `[M]^d` with an ordered active-coordinate list `active` and signs `σ_k ∈ {-1, +1}`
(all `+1` when `f` is coordinatewise non-decreasing) such that `f` depends only on `active`,
is strictly increasing in the signed lexicographic order along `active`, and whenever `active`
is nonempty with top axis `k₁`, the unit `k₁`-steps are either `[Δ, 6Δ]`-comparable or uniformly
factor-`C'` shrinking or factor-`C'` growing. -/
theorem lem_2_6_lex_ramsey (d M : ℕ) (C' : ℝ) (hd : 1 ≤ d) (hM : 2 ≤ M) (hC' : 2 ≤ C') :
    ∃ N : ℕ, ∀ f : (Fin d → Fin N) → ℝ,
      ∃ (ι : Fin d → Fin M → Fin N) (active : List (Fin d)) (σ : Fin d → ℝ),
        (∀ i, StrictMono (ι i)) ∧
        active.Nodup ∧
        (∀ k, σ k = 1 ∨ σ k = -1) ∧
        (Monotone f → ∀ k ∈ active, σ k = 1) ∧
        (let g : (Fin d → Fin M) → ℝ := fun x => f (fun i => ι i (x i))
         (∀ x y : Fin d → Fin M, (∀ k ∈ active, x k = y k) → g x = g y) ∧
         (∀ x y : Fin d → Fin M, ∀ p : Fin d, p ∈ active →
           (∀ q ∈ active.takeWhile (· ≠ p), x q = y q) →
           ((σ p = 1 ∧ x p < y p) ∨ (σ p = -1 ∧ y p < x p)) →
           g x < g y) ∧
         (∀ k₁ rest, active = k₁ :: rest →
           let step (x : Fin d → Fin M) (t : Fin M) (ht : t.1 + 1 < M) : ℝ :=
             σ k₁ * (g (Function.update x k₁ ⟨t.1 + 1, ht⟩) - g (Function.update x k₁ t))
           (∀ x t ht, 0 < step x t ht) ∧
           ((∃ Δ : ℝ, 0 < Δ ∧ ∀ x t ht, Δ ≤ step x t ht ∧ step x t ht ≤ 6 * Δ) ∨
            (∀ x x' t (ht1 : t.1 + 1 < M) (ht2 : t.1 + 2 < M),
              C' * step x' ⟨t.1 + 1, ht1⟩ ht2 ≤ step x t ht1) ∨
            (∀ x x' t (ht1 : t.1 + 1 < M) (ht2 : t.1 + 2 < M),
              C' * step x t ht1 ≤ step x' ⟨t.1 + 1, ht1⟩ ht2)))) :=
  EllipseOrders.Proofs.lem_2_6_lex_ramsey_proved d M C' hd hM hC'

/-- Lemma 2.7 & Theorem 2.8 (Area-Pinching vs. Uniform Exponential Area Growth & Root Dichotomy):
(1) for every `M ≥ 2` and `ε > 0`, every ellipse order `E : [N]^4 → ℰ(ℝ²)` restricts to `[M]^4`
that is either `(1 + ε)`-area-pinched or yields `HasExpAreaGridEmbedding M` after relabeling;
(2) if `[N]^4 ↪ (ℰ(ℝ²), ⊆)` for every `N`, then either Case I (arbitrarily large near-disk grids
with `d_H ≤ ε`) or Case II (arbitrarily large uniform `≥ 2×` exponential-area grids) holds. -/
theorem lem_2_7_and_thm_2_8_root_dichotomy :
    (∀ (M : ℕ) (ε : ℝ), 2 ≤ M → 0 < ε →
      ∃ N : ℕ, ∀ E : (Fin 4 → Fin N) → ShapeEllipse,
        (∀ x y, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet) →
        (∃ (ι : Fin 4 → Fin M → Fin N), (∀ i, StrictMono (ι i)) ∧
          ∀ x y : Fin 4 → Fin M,
            (E (fun i => ι i (y i))).area ≤ (1 + ε) * (E (fun i => ι i (x i))).area) ∨
        HasExpAreaGridEmbedding M) ∧
    ((∀ N : ℕ, HasEllipseGridEmbedding 4 N) →
      (∀ (N : ℕ) (ε : ℝ), 0 < ε → HasNearDiskGridEmbedding N ε) ∨
      (∀ M : ℕ, HasExpAreaGridEmbedding M)) :=
  EllipseOrders.Proofs.lem_2_7_and_thm_2_8_root_dichotomy_proved

/-! ### Section 5: Multi-Axis Geometric Structural Lemmas -/

/-- Lemma 5.3 (Maximal-Width Ratio Properties & Submultiplicative Forcing into Near-1 Width):
(1) `μ_max` satisfies box monotonicity and submultiplicativity;
(2) for every `n ≥ 1` and `N ∈ ℕ`, every 4D ellipse order in `B²_ℝ` containing the fixed segment
`[0, 1/6] × {0}` at every vertex restricts to `[N]^4` on which every `2^4`-box has
`μ_max(E(x_lo) ⊂ E(x_hi)) > 1 - 1/n`. -/
theorem lem_5_3_submult_forcing :
    (∀ e₀ e₁ e₂ e₃ : ShapeEllipse,
      e₀.toSet ⊆ e₁.toSet → e₁.toSet ⊆ e₂.toSet → e₂.toSet ⊆ e₃.toSet →
      muMax e₀ e₃ ≤ muMax e₁ e₂) ∧
    (∀ e₁ e₂ e₃ : ShapeEllipse,
      e₁.toSet ⊆ e₂.toSet → e₂.toSet ⊆ e₃.toSet →
      muMax e₁ e₃ ≤ muMax e₁ e₂ * muMax e₂ e₃) ∧
    (∀ n N : ℕ, 1 ≤ n →
      ∃ M : ℕ, ∀ E : (Fin 4 → Fin M) → ShapeEllipse,
        (∀ x y, x ≤ y → (E x).toSet ⊆ (E y).toSet) →
        (∀ x, (E x).toSet ⊆ unitDisk2D) →
        (∀ x, ∀ t : ℝ, 0 ≤ t → t ≤ (1 / 6 : ℝ) → (t, 0) ∈ (E x).toSet) →
        ∃ ι : Fin 4 → Fin N → Fin M,
          (∀ i, StrictMono (ι i)) ∧
          ∀ a b : Fin 4 → Fin N, (∀ i, a i < b i) →
            1 - (1 : ℝ) / (n : ℝ) <
              muMax (E (fun i => ι i (a i))) (E (fun i => ι i (b i)))) :=
  EllipseOrders.Proofs.lem_5_3_submult_forcing_proved

/-- Lemma 5.8 (`Λ`-Iteration Boost):
for centrally symmetric convex sets `E₀, E₁, E₂ ⊆ ℝ²` with centers `c₀, c₁` and `Λ₁, Λ₂ > 1`,
if `c₀ + Λ₁(E₀ - c₀) ⊆ E₁` and `c₁ + Λ₂(E₁ - c₁) ⊆ E₂`, then `c₀ + Λ₁(Λ₂ - 1)(E₀ - c₀) ⊆ E₂`. -/
theorem lem_5_8_lambda_boost
    (E₀ E₁ E₂ : Set (ℝ × ℝ)) (c₀ c₁ : ℝ × ℝ) (Λ₁ Λ₂ : ℝ)
    (hΛ₁ : 1 < Λ₁) (hΛ₂ : 1 < Λ₂)
    (hconv₁ : Convex ℝ E₁)
    (hsym₀ : ∀ v : ℝ × ℝ, (c₀.1 + v.1, c₀.2 + v.2) ∈ E₀ → (c₀.1 - v.1, c₀.2 - v.2) ∈ E₀)
    (hsym₁ : ∀ v : ℝ × ℝ, (c₁.1 + v.1, c₁.2 + v.2) ∈ E₁ → (c₁.1 - v.1, c₁.2 - v.2) ∈ E₁)
    (h01 : ∀ p ∈ E₀, (c₀.1 + Λ₁ * (p.1 - c₀.1), c₀.2 + Λ₁ * (p.2 - c₀.2)) ∈ E₁)
    (h12 : ∀ p ∈ E₁, (c₁.1 + Λ₂ * (p.1 - c₁.1), c₁.2 + Λ₂ * (p.2 - c₁.2)) ∈ E₂) :
    ∀ p ∈ E₀,
      (c₀.1 + Λ₁ * (Λ₂ - 1) * (p.1 - c₀.1), c₀.2 + Λ₁ * (Λ₂ - 1) * (p.2 - c₀.2)) ∈ E₂ :=
  EllipseOrders.Proofs.lem_5_8_lambda_boost_proved
    E₀ E₁ E₂ c₀ c₁ Λ₁ Λ₂ hΛ₁ hΛ₂ hconv₁ hsym₀ hsym₁ h01 h12

/-- Lemma 5.9 (Diagonal Support-Axis Equivalence):
on `[M]^4` (`M ≥ 5`), if `H⁺, H⁻ : [M]^4 → ℝ` are strictly increasing in top lexicographic axes
`j₊, j₋` respectively and satisfy uniform diagonal expansion
`H±(x + 1) ≥ ((Λ - 1) / 2) * max (H⁺(x)) (H⁻(x)) > 0` with `Λ ≥ 3`, then `j₊ = j₋`. -/
theorem lem_5_9_diag_axis
    (M : ℕ) (hM : 5 ≤ M) (Hpos Hneg : (Fin 4 → Fin M) → ℝ)
    (jPos jNeg : Fin 4) (Λ : ℝ) (hΛ : 3 ≤ Λ)
    (hLexPos : ∀ x y : Fin 4 → Fin M, x jPos < y jPos → Hpos x < Hpos y)
    (hLexNeg : ∀ x y : Fin 4 → Fin M, x jNeg < y jNeg → Hneg x < Hneg y)
    (hStep : ∀ (x : Fin 4 → Fin M) (hx : ∀ i, (x i).1 + 1 < M),
      let x' : Fin 4 → Fin M := fun i => ⟨(x i).1 + 1, hx i⟩
      0 < max (Hpos x) (Hneg x) ∧
      ((Λ - 1) / 2) * max (Hpos x) (Hneg x) ≤ Hpos x' ∧
      ((Λ - 1) / 2) * max (Hpos x) (Hneg x) ≤ Hneg x') :
    jPos = jNeg :=
  EllipseOrders.Proofs.lem_5_9_diag_axis_proved
    M hM Hpos Hneg jPos jNeg Λ hΛ hLexPos hLexNeg hStep

/-- Lemma 5.10 (Angle-Containment Bound):
for any `E₁ ⊆ E₂` with major-axis directions `(cos θ_i, sin θ_i)` realizing `w_{E_i}(cos θ_i, sin θ_i) = a_max(E_i)`,
we have `a_min(E₁) ≤ a_min(E₂)`, `a_max(E₁) ≤ a_max(E₂)`, and `a_max(E₁) |sin(θ₂ - θ₁)| ≤ a_min(E₂)`. -/
theorem lem_5_10_angle_bound
    (e₁ e₂ : ShapeEllipse) (θ₁ θ₂ : ℝ)
    (h12 : e₁.toSet ⊆ e₂.toSet)
    (hmax₁ : e₁.halfWidth (Real.cos θ₁, Real.sin θ₁) = e₁.aMax)
    (hmin₂ : e₂.halfWidth (-Real.sin θ₂, Real.cos θ₂) = e₂.aMin) :
    e₁.aMin ≤ e₂.aMin ∧
    e₁.aMax ≤ e₂.aMax ∧
    e₁.aMax * |Real.sin (θ₂ - θ₁)| ≤ e₂.aMin :=
  EllipseOrders.Proofs.lem_5_10_angle_bound_proved e₁ e₂ θ₁ θ₂ h12 hmax₁ hmin₂

/-! ### Section 6 & Main Theorem: Real-Field Near-Disk Reduction, Case II, & Main Theorem 1.1 -/

/-- Lemma 6.1 (North-Pole Polarity Transfer and Exact Boost Area Formula over `ℝ`):
for `E ⊆ B²_ℝ` with `d_H(E, B²_ℝ) ≤ η ≤ 10⁻³` and `δ = 1 - h_E(0, 1) ≥ 0`:
(1) the polar dual `E°` is a `ShapeEllipse` with `h_{E°}(0, 1) - 1 ∈ [δ, (1 + 20 η) δ]`;
(2) for every `0 < ρ ≤ √(2 η)`, the boosted ellipse `g_ρ(E)` satisfies
`Area(g_ρ(E)) = Area(E) / γ_ρ(E)^{3/2}` with multiplicative factor in `[0.95, 1.05]` relative to
`π / (1 + (1/2) ρ⁻² δ)^{3/2}`. -/
theorem lem_6_1_boost_area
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
  EllipseOrders.Proofs.BoostArea.lem_6_1_boost_area_proved e η hη0 hη heB hnear

/-- Lemma 6.2 & Theorem 6.3 (Real-Field Refutation of the Near-Disk Regime from Case-II Refutation):
unconditionally over `ℝ`, if uniform `≥ 2×` exponential-area grids fail at `M_exp ≥ 2`, then
there exists `N_A > 0` such that no near-disk embedding `[N_A]^4 → ℰ(B²_ℝ)` with `d_H ≤ 10⁻⁴`
exists. -/
theorem thm_6_3_near_disk_reduction (M_exp : ℕ) (hM : 2 ≤ M_exp)
    (hNoExp : ¬ HasExpAreaGridEmbedding M_exp) :
    ∃ N_A : ℕ, 0 < N_A ∧ ¬ HasNearDiskGridEmbedding N_A (1 / 10000 : ℝ) :=
  EllipseOrders.Proofs.thm_6_3_near_disk_reduction_of
    EllipseOrders.Proofs.BoostArea.lem_6_1_boost_area_proved M_exp hM hNoExp

/-- Theorem 1.1(2) Perturbation Reduction (`Trig_{≤ 2}(S¹)` to Near-Disk Planar Ellipses):
unconditionally, for every `N₀ ≥ 1` and `η > 0`, any (even nonlinear or discontinuous)
order-embedding `[N₀]^4 ↪ (Trig_{≤ 2}(S¹), ≤_pt)` yields a near-disk planar ellipse embedding
`[N₀]^4 ↪ ℰ(B²_ℝ)` with `d_H ≤ η`. -/
theorem thm_1_1_trig2_to_neardisk (N₀ : ℕ) (η : ℝ) (hN : 0 < N₀) (hη : 0 < η)
    (hTrig : HasTrig2GridEmbedding N₀) :
    HasNearDiskGridEmbedding N₀ η :=
  EllipseOrders.Proofs.thm_1_1_trig2_to_neardisk_proved N₀ η hN hη hTrig

/-- Corollary 5.12 (Complete Refutation of Case II — Uniform Exponential Area Growth):
combining Sections 3--5 via iterated real ultrapowers `K = ℝ^ℕ/𝒰` and `K* = K^ℕ/𝒰`, there
exists a finite integer `M_exp ≥ 2` such that no planar ellipse order `E : [M_exp]^4 → ℰ(ℝ²)`
satisfies uniform `≥ 2×` area growth along the fourth coordinate axis. -/
theorem cor_5_12_case_ii_refutation :
    ∃ M_exp : ℕ, 2 ≤ M_exp ∧ ¬ HasExpAreaGridEmbedding M_exp :=
  EllipseOrders.Proofs.cor_5_12_case_ii_refutation_of_trackA
    EllipseOrders.thm_4_2_wall1
    EllipseOrders.thm_single_axis_refutation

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
  EllipseOrders.Proofs.thm_1_1_main_of
    thm_7_2_grid_5_4.2
    lem_2_7_and_thm_2_8_root_dichotomy.2
    thm_6_3_near_disk_reduction
    cor_5_12_case_ii_refutation

end EllipseOrders.Paper
