module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.UltraEllipse
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section

/-!
# Section 5.3: Complete Refutation of Case 2 (Uniform Diagonal Dilation `Λ ≥ 6`)

Proves the complete Case-2 closure of Section 5.3 over arbitrary `T : UltraTree`:
- `DilatesBy e₁ e₂ Λ` (central dilation `c(e₁) + Λ (e₁ - c(e₁)) ⊆ e₂`) and its exact equivalence
  with the support-function inequality `⟨c₁, u⟩ + Λ w₁(u) ≤ h_{e₂}(u)`.
- **Lemma 5.8 (`lem_5_8_lambda_boost_ultra`)**: `Λ`-iteration boost over any `T : UltraTree`,
  plus `dilatesBy_iter_five` (iterating `Λ ≥ 6` `k` times yields `Λ ≥ 5 ^ k`).
- **Lemma 5.9 (`lem_5_9_diag_axis_ultra`)**: Diagonal Support-Axis Equivalence over any `T : UltraTree`.
- **Theorem 5.11 (`thm_5_11_case2_finite`, `thm_5_11_case2_refutation`)**: Explicit finite
  integers `M_C2, Λ_C2` such that over EVERY `T : UltraTree`, no 4D ellipse order on `[M_C2]^4`
  satisfies diagonal `Λ_C2`-dilation; consequently, Case 2 (`∃ M₁ ≥ 1, ∀ x,
  DilatesBy (E x) (E (x + M₁ • 1)) 6` on `ℕ^4`) yields a direct contradiction!
-/

namespace EllipseOrders.Proofs

open Filter UltraTree ShapeEllipseU

/-! ### Part 1: Central Dilation `DilatesBy` and `Λ`-Iteration Boost (`lem:lambda_boost`) -/

/-- Central dilation `c(e₁) + Λ (e₁ - c(e₁)) ⊆ e₂` characterized via support functions. -/
def DilatesBy {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (Λ : T.carrier) : Prop :=
  ∀ u : T.carrier × T.carrier,
    e₁.cx * u.1 + e₁.cy * u.2 + Λ * e₁.halfWidth u ≤ e₂.supportFn u

/-- Scaled ellipse `c(e) + Λ (e - c(e))` as a `ShapeEllipseU T` for `Λ > 0`. -/
def dilateEllipse {T : UltraTree} (e : ShapeEllipseU T) {Λ : T.carrier} (hΛ : 0 < Λ) :
    ShapeEllipseU T :=
  e.affineMap Λ 0 0 Λ ((1 - Λ) * e.cx) ((1 - Λ) * e.cy) (by
    have : Λ * Λ - 0 * 0 = Λ ^ 2 := by ring
    rw [this]; exact pow_ne_zero 2 (ne_of_gt hΛ))

lemma dilateEllipse_supportFn {T : UltraTree} (e : ShapeEllipseU T) {Λ : T.carrier} (hΛ : 0 < Λ)
    (u : T.carrier × T.carrier) :
    (dilateEllipse e hΛ).supportFn u = e.cx * u.1 + e.cy * u.2 + Λ * e.halfWidth u := by
  dsimp only [dilateEllipse]
  rw [e.affineMap_supportFn]
  have hu : (Λ * u.1 + 0 * u.2, 0 * u.1 + Λ * u.2) = (Λ * u.1, Λ * u.2) := by ext <;> ring
  rw [hu]
  have hhw : e.halfWidth (Λ * u.1, Λ * u.2) = Λ * e.halfWidth u := by
    simp only [halfWidth, quadForm]
    have hq : e.s11 * (Λ * u.1) ^ 2 + 2 * e.s12 * (Λ * u.1) * (Λ * u.2) + e.s22 * (Λ * u.2) ^ 2 =
        Λ ^ 2 * (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2) := by ring
    rw [hq, sqrtU_mul T (sq_nonneg Λ), sqrtU_sq_eq_abs, abs_of_pos hΛ]
  simp only [supportFn, hhw]
  ring

lemma dilatesBy_iff_subset_dilate {T : UltraTree} {e₁ e₂ : ShapeEllipseU T} {Λ : T.carrier}
    (hΛ : 0 < Λ) :
    DilatesBy e₁ e₂ Λ ↔ (dilateEllipse e₁ hΛ).toSet ⊆ e₂.toSet := by
  rw [subset_iff_supportFn_le T]
  constructor
  · intro h u; rw [dilateEllipse_supportFn]; exact h u
  · intro h u; have := h u; rwa [dilateEllipse_supportFn] at this

lemma dilatesBy_mono {T : UltraTree} {e₁ e₂ e₃ : ShapeEllipseU T} {Λ₁ Λ₂ : T.carrier}
    (h12 : DilatesBy e₁ e₂ Λ₁) (h23 : e₂.toSet ⊆ e₃.toSet) (hΛ : Λ₂ ≤ Λ₁) :
    DilatesBy e₁ e₃ Λ₂ := fun u => by
  have h1 := h12 u
  have h2 := (subset_iff_supportFn_le T e₂ e₃).1 h23 u
  have hw : 0 ≤ e₁.halfWidth u := sqrtU_nonneg T _
  have hmul : Λ₂ * e₁.halfWidth u ≤ Λ₁ * e₁.halfWidth u := mul_le_mul_of_nonneg_right hΛ hw
  linarith

lemma dilatesBy_affineMap {T : UltraTree} {e₁ e₂ : ShapeEllipseU T} {Λ : T.carrier}
    (h : DilatesBy e₁ e₂ Λ) (m11 m12 m21 m22 tx ty : T.carrier)
    (hdetM : m11 * m22 - m12 * m21 ≠ 0) :
    DilatesBy (e₁.affineMap m11 m12 m21 m22 tx ty hdetM)
      (e₂.affineMap m11 m12 m21 m22 tx ty hdetM) Λ := fun u => by
  let v : T.carrier × T.carrier := (m11 * u.1 + m21 * u.2, m12 * u.1 + m22 * u.2)
  have h1 := h v
  rw [e₂.affineMap_supportFn]
  have hhw : (e₁.affineMap m11 m12 m21 m22 tx ty hdetM).halfWidth u = e₁.halfWidth v := by
    simp only [affineMap, halfWidth, quadForm, v]; congr 1; ring
  rw [hhw]
  simp only [affineMap, v] at h1 ⊢
  linarith

/-- **Lemma 5.8 (`Λ`-Iteration Boost over any `T : UltraTree`)**:
If `DilatesBy e₀ e₁ Λ₁` and `DilatesBy e₁ e₂ Λ₂` with `1 < Λ₁, Λ₂`, then
`DilatesBy e₀ e₂ (Λ₁ * (Λ₂ - 1))`. -/
theorem lem_5_8_lambda_boost_ultra {T : UltraTree} {e₀ e₁ e₂ : ShapeEllipseU T}
    {Λ₁ Λ₂ : T.carrier} (hΛ₁ : 1 < Λ₁) (hΛ₂ : 1 < Λ₂)
    (h01 : DilatesBy e₀ e₁ Λ₁) (h12 : DilatesBy e₁ e₂ Λ₂) :
    DilatesBy e₀ e₂ (Λ₁ * (Λ₂ - 1)) := fun u => by
  have hpos := h01 u
  have hneg := h01 (-u.1, -u.2)
  have hwn : ∀ e : ShapeEllipseU T, e.halfWidth (-u.1, -u.2) = e.halfWidth u := fun e => by
    simp only [halfWidth, quadForm]; congr 1; ring
  simp only [supportFn, hwn] at hpos hneg
  have h2 := h12 u
  have hw0 : 0 ≤ e₀.halfWidth u := sqrtU_nonneg T _
  have hw_le : Λ₁ * e₀.halfWidth u ≤ e₁.halfWidth u := by linarith
  have hc_le : e₀.cx * u.1 + e₀.cy * u.2 - (e₁.cx * u.1 + e₁.cy * u.2) ≤ e₁.halfWidth u := by
    nlinarith
  have hmul : (Λ₂ - 1) * (Λ₁ * e₀.halfWidth u) ≤ (Λ₂ - 1) * e₁.halfWidth u :=
    mul_le_mul_of_nonneg_left hw_le (by linarith)
  linarith

/-- Iterating uniform `Λ ≥ 6` diagonal dilation `k` times boosts dilation to `≥ 5 ^ k`. -/
lemma dilatesBy_iter_five {T : UltraTree} {E : (Fin 4 → ℕ) → ShapeEllipseU T} {M₁ : ℕ}
    (hstep : ∀ x : Fin 4 → ℕ, DilatesBy (E x) (E (fun i => x i + M₁)) 6) :
    ∀ k : ℕ, 1 ≤ k → ∀ x : Fin 4 → ℕ,
      DilatesBy (E x) (E (fun i => x i + k * M₁)) ((5 : T.carrier) ^ k) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro x
    by_cases hk0 : k = 0
    · subst hk0
      have h1 := hstep x
      have heq : (fun i => x i + 1 * M₁) = fun i => x i + M₁ := by funext i; simp
      rw [heq, pow_one]
      exact dilatesBy_mono h1 Set.Subset.rfl (by norm_num)
    · have hk1 : 1 ≤ k := by omega
      have h1 := ih hk1 x
      have h2 := hstep (fun i => x i + k * M₁)
      have heq : (fun i => (x i + k * M₁) + M₁) = fun i => x i + (k + 1) * M₁ := by
        funext i; ring
      rw [heq] at h2
      have h5pos : (1 : T.carrier) < 5 ^ k := by
        have hnat : 1 < 5 ^ k := one_lt_pow₀ (by decide) hk0
        exact_mod_cast hnat
      have hboost := lem_5_8_lambda_boost_ultra h5pos (by norm_num : (1 : T.carrier) < 6) h1 h2
      have hpow : (5 : T.carrier) ^ k * (6 - 1) = 5 ^ (k + 1) := by rw [pow_succ]; ring
      rwa [hpow] at hboost

/-! ### Part 2: Diagonal Support-Axis Equivalence (`lem:diag_axis`) over `UltraTree` -/

/-- **Lemma 5.9 (Diagonal Support-Axis Equivalence over any `T : UltraTree`)**. -/
theorem lem_5_9_diag_axis_ultra {T : UltraTree}
    (M : ℕ) (hM : 5 ≤ M) (Hpos Hneg : (Fin 4 → Fin M) → T.carrier)
    (jPos jNeg : Fin 4) (Λ : T.carrier) (hΛ : 3 ≤ Λ)
    (hLexPos : ∀ x y : Fin 4 → Fin M, x jPos < y jPos → Hpos x < Hpos y)
    (hLexNeg : ∀ x y : Fin 4 → Fin M, x jNeg < y jNeg → Hneg x < Hneg y)
    (hStep : ∀ (x : Fin 4 → Fin M) (hx : ∀ i, (x i).1 + 1 < M),
      let x' : Fin 4 → Fin M := fun i => ⟨(x i).1 + 1, hx i⟩
      0 < max (Hpos x) (Hneg x) ∧
      ((Λ - 1) / 2) * max (Hpos x) (Hneg x) ≤ Hpos x' ∧
      ((Λ - 1) / 2) * max (Hpos x) (Hneg x) ≤ Hneg x') :
    jPos = jNeg := by
  by_contra hne
  let i0 : Fin M := ⟨0, by omega⟩
  let i2 : Fin M := ⟨2, by omega⟩
  let x : Fin 4 → Fin M := fun i => if i = jNeg then i2 else i0
  let y : Fin 4 → Fin M := fun i => if i = jPos then i2 else i0
  have hx_lt : ∀ i, (x i).1 + 1 < M := fun i => by
    by_cases hi : i = jNeg
    · simp only [x, hi, ↓reduceIte, i2]; omega
    · simp only [x, hi, ↓reduceIte, i0]; omega
  have hy_lt : ∀ i, (y i).1 + 1 < M := fun i => by
    by_cases hi : i = jPos
    · simp only [y, hi, ↓reduceIte, i2]; omega
    · simp only [y, hi, ↓reduceIte, i0]; omega
  let x' : Fin 4 → Fin M := fun i => ⟨(x i).1 + 1, hx_lt i⟩
  let z : Fin 4 → Fin M := fun i => ⟨(y i).1 + 1, hy_lt i⟩
  have hcoeff : (1 : T.carrier) ≤ (Λ - 1) / 2 := by linarith
  have hsx := hStep x hx_lt
  have hsy := hStep y hy_lt
  have h1 : Hneg x ≤ Hpos x' := by
    have hle1 : Hneg x ≤ max (Hpos x) (Hneg x) := le_max_right _ _
    have hle2 : max (Hpos x) (Hneg x) ≤ ((Λ - 1) / 2) * max (Hpos x) (Hneg x) := by
      nlinarith [hsx.1]
    exact le_trans (le_trans hle1 hle2) hsx.2.1
  have h2 : Hpos x' < Hpos y := by
    apply hLexPos
    apply Fin.lt_def.2
    simp only [x', x, y, hne, ↓reduceIte, i0, i2]
    omega
  have h3 : Hpos y ≤ Hneg z := by
    have hle1 : Hpos y ≤ max (Hpos y) (Hneg y) := le_max_left _ _
    have hle2 : max (Hpos y) (Hneg y) ≤ ((Λ - 1) / 2) * max (Hpos y) (Hneg y) := by
      nlinarith [hsy.1]
    exact le_trans (le_trans hle1 hle2) hsy.2.2
  have h4 : Hneg z < Hneg x := by
    apply hLexNeg
    apply Fin.lt_def.2
    have hne' : jNeg ≠ jPos := Ne.symm hne
    simp only [z, y, x, hne', ↓reduceIte, i0, i2]
    omega
  linarith

/-! ### Part 3: Principal Angle in `[0, π)`, Rotation Covariance, and Bounding-Box Containment -/

/-- Every ellipse over `T : UltraTree` has a principal major-axis angle `θ ∈ [0, π)`. -/
lemma exists_principal_angle_Ico : (T : UltraTree) → ∀ e : ShapeEllipseU T,
    ∃ θ : T.carrier, 0 ≤ θ ∧ θ < piU T ∧
      e.halfWidth (cosU T θ, sinU T θ) = e.aMax ∧
      e.halfWidth (-sinU T θ, cosU T θ) = e.aMin
  | .real, e => by
      obtain ⟨θ₀, hmax, hmin⟩ := exists_principal_angle e
      let θ₀' : ℝ := θ₀
      have hpi : 0 < Real.pi := Real.pi_pos
      let k : ℤ := ⌊θ₀' / Real.pi⌋
      let θ : ℝ := θ₀' - (k : ℝ) * Real.pi
      have h0 : 0 ≤ θ := by
        have hk : (k : ℝ) ≤ θ₀' / Real.pi := Int.floor_le _
        have h1 : (k : ℝ) * Real.pi ≤ θ₀' := (le_div_iff₀ hpi).1 hk
        dsimp [θ]; linarith
      have hlt : θ < Real.pi := by
        have hk : θ₀' / Real.pi < (k : ℝ) + 1 := Int.lt_floor_add_one _
        have h1 : θ₀' < ((k : ℝ) + 1) * Real.pi := (div_lt_iff₀ hpi).1 hk
        dsimp [θ]; linarith
      have htrig : (Real.cos θ = Real.cos θ₀' ∧ Real.sin θ = Real.sin θ₀') ∨
          (Real.cos θ = -Real.cos θ₀' ∧ Real.sin θ = -Real.sin θ₀') := by
        have hcos : Real.cos θ = Real.cos θ₀' * Real.cos ((k : ℝ) * Real.pi) +
            Real.sin θ₀' * Real.sin ((k : ℝ) * Real.pi) := Real.cos_sub _ _
        have hsin : Real.sin θ = Real.sin θ₀' * Real.cos ((k : ℝ) * Real.pi) -
            Real.cos θ₀' * Real.sin ((k : ℝ) * Real.pi) := Real.sin_sub _ _
        rw [Real.sin_int_mul_pi] at hcos hsin
        rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
        · left
          have hcm : Real.cos ((k : ℝ) * Real.pi) = 1 := by
            have hk_eq : (k : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) := by
              have hcast : (k : ℝ) = (m : ℝ) + (m : ℝ) := by exact_mod_cast hm
              rw [hcast]; ring
            rw [hk_eq, Real.cos_int_mul_two_pi]
          rw [hcm] at hcos hsin; constructor <;> linarith
        · right
          have hcm : Real.cos ((k : ℝ) * Real.pi) = -1 := by
            have hk_eq : (k : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) + Real.pi := by
              have hcast : (k : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
              rw [hcast]; ring
            rw [hk_eq, Real.cos_add_pi, Real.cos_int_mul_two_pi]
          rw [hcm] at hcos hsin; constructor <;> linarith
      refine ⟨θ, h0, hlt, ?_, ?_⟩
      · rcases htrig with ⟨hc, hs⟩ | ⟨hc, hs⟩
        · change e.toRealEllipse.halfWidth (Real.cos θ, Real.sin θ) = e.toRealEllipse.aMax
          rw [hc, hs]; exact hmax
        · change e.toRealEllipse.halfWidth (Real.cos θ, Real.sin θ) = e.toRealEllipse.aMax
          rw [hc, hs, e.toRealEllipse.halfWidth_neg (Real.cos θ₀', Real.sin θ₀')]; exact hmax
      · rcases htrig with ⟨hc, hs⟩ | ⟨hc, hs⟩
        · change e.toRealEllipse.halfWidth (-Real.sin θ, Real.cos θ) = e.toRealEllipse.aMin
          rw [hc, hs]; exact hmin
        · change e.toRealEllipse.halfWidth (-Real.sin θ, Real.cos θ) = e.toRealEllipse.aMin
          have hneg : (-(-Real.sin θ₀'), -Real.cos θ₀') = (-(-Real.sin θ₀'), -(Real.cos θ₀')) := rfl
          rw [hc, hs, hneg, e.toRealEllipse.halfWidth_neg (-Real.sin θ₀', Real.cos θ₀')]; exact hmin
  | .ultra F U, e => by
      obtain ⟨s, rfl⟩ := exists_mkEllipseU e
      let θn : ∀ n, (F n).carrier := fun n =>
        Classical.choose (exists_principal_angle_Ico (F n) (s n))
      refine ⟨mkU θn, ?_, ?_, ?_, ?_⟩
      · rw [mkU_zero, mkU_le_iff]
        exact Filter.Eventually.of_forall fun n =>
          (Classical.choose_spec (exists_principal_angle_Ico (F n) (s n))).1
      · rw [piU, ofReal_ultra, mkU_lt_iff]
        exact Filter.Eventually.of_forall fun n =>
          (Classical.choose_spec (exists_principal_angle_Ico (F n) (s n))).2.1
      · rw [cosU_ultra, sinU_ultra, halfWidth_mkEllipseU, aMax_mkEllipseU, mkU_eq_iff]
        exact Filter.Eventually.of_forall fun n =>
          (Classical.choose_spec (exists_principal_angle_Ico (F n) (s n))).2.2.1
      · rw [cosU_ultra, sinU_ultra, mkU_neg, halfWidth_mkEllipseU, aMin_mkEllipseU, mkU_eq_iff]
        exact Filter.Eventually.of_forall fun n =>
          (Classical.choose_spec (exists_principal_angle_Ico (F n) (s n))).2.2.2

/-- Transferred elementary bound `|x| ≤ 2 * |sin x|` for `|x| ≤ π / 4` over any `T : UltraTree`. -/
lemma abs_le_two_abs_sinU : (T : UltraTree) → ∀ x : T.carrier,
    |x| ≤ piU T / 4 → |x| ≤ 2 * |sinU T x|
  | .real, x, hx => by
      let x' : ℝ := x
      have hx' : |x'| ≤ Real.pi / 4 := hx
      have hsub := Real.abs_sub_sin_le x'
      have hpi4 : Real.pi / 4 ≤ 1 := by linarith [Real.pi_lt_four]
      have hcub : |x'| ^ 3 / 6 ≤ |x'| / 2 := by
        have h1 : |x'| ≤ 1 := le_trans hx' hpi4
        have h2 : |x'| ^ 2 ≤ 1 := by nlinarith [abs_nonneg x']
        have h3 : |x'| ^ 3 ≤ |x'| := by nlinarith [abs_nonneg x']
        linarith [abs_nonneg x']
      have htri : |x'| - |Real.sin x'| ≤ |x' - Real.sin x'| := abs_sub_abs_le_abs_sub _ _
      change |x'| ≤ 2 * |Real.sin x'|
      linarith
  | .ultra F U, x, hx => by
      obtain ⟨f, rfl⟩ := exists_mkU x
      simp only [piU, ofReal_ultra, mkU_ofNat, mkU_div, mkU_abs, sinU_ultra, mkU_mul, mkU_le_iff] at hx ⊢
      exact hx.mono fun n hn => abs_le_two_abs_sinU (F n) (f n) hn

/-- Rotation preserves principal axes (shifting principal angle by `+φ`). -/
lemma rotate_principal_axes {T : UltraTree} (e : ShapeEllipseU T) (θ φ : T.carrier)
    (hmax : e.halfWidth (cosU T θ, sinU T θ) = e.aMax)
    (hmin : e.halfWidth (-sinU T θ, cosU T θ) = e.aMin) :
    (e.rotate φ).halfWidth (cosU T (θ + φ), sinU T (θ + φ)) = (e.rotate φ).aMax ∧
    (e.rotate φ).halfWidth (-sinU T (θ + φ), cosU T (θ + φ)) = (e.rotate φ).aMin := by
  have hcs := cosU_sq_add_sinU_sq T φ
  have htr : (e.rotate φ).trace = e.trace := by
    simp only [rotate, affineMap, trace]
    have h : (e.s11 * cosU T φ ^ 2 + 2 * e.s12 * cosU T φ * -sinU T φ + e.s22 * (-sinU T φ) ^ 2) +
        (e.s11 * sinU T φ ^ 2 + 2 * e.s12 * sinU T φ * cosU T φ + e.s22 * cosU T φ ^ 2) =
        (e.s11 + e.s22) * (cosU T φ ^ 2 + sinU T φ ^ 2) := by ring
    rw [h, hcs, mul_one]
  have hdet : (e.rotate φ).det = e.det := by
    simp only [rotate, affineMap_det]
    have h1 : cosU T φ * cosU T φ - -sinU T φ * sinU T φ = 1 := by
      have : cosU T φ ^ 2 + sinU T φ ^ 2 = 1 := hcs; linarith
    rw [h1]; ring
  have hdisc : ∀ f : ShapeEllipseU T, (f.s11 - f.s22) ^ 2 + 4 * f.s12 ^ 2 = f.trace ^ 2 - 4 * f.det :=
    fun f => by simp only [trace, det]; ring
  have haMax : (e.rotate φ).aMax = e.aMax := by simp only [aMax, hdisc, htr, hdet]
  have haMin : (e.rotate φ).aMin = e.aMin := by simp only [aMin, hdisc, htr, hdet]
  have hhw_rot : ∀ α : T.carrier,
      (e.rotate φ).halfWidth (cosU T α, sinU T α) = e.halfWidth (cosU T (α - φ), sinU T (α - φ)) := by
    intro α
    dsimp only [rotate, affineMap, halfWidth, quadForm]
    congr 1
    have hc : cosU T (α - φ) = cosU T φ * cosU T α + sinU T φ * sinU T α := by rw [cosU_sub]; ring
    have hs : sinU T (α - φ) = -sinU T φ * cosU T α + cosU T φ * sinU T α := by rw [sinU_sub]; ring
    rw [hc, hs]; ring
  have hpi2 : ∀ α : T.carrier,
      (-sinU T α, cosU T α) = (cosU T (α + piU T / 2), sinU T (α + piU T / 2)) := fun α => by
    have hc2 : cosU T (piU T / 2) = 0 := by
      have h := lift1_ofReal Real.cos T (Real.pi / 2)
      rw [Real.cos_pi_div_two, map_zero] at h
      simpa [cosU, piU, map_div₀, map_ofNat] using h
    have hs2 : sinU T (piU T / 2) = 1 := by
      have h := lift1_ofReal Real.sin T (Real.pi / 2)
      rw [Real.sin_pi_div_two, map_one] at h
      simpa [sinU, piU, map_div₀, map_ofNat] using h
    ext <;> dsimp
    · rw [cosU_add, hc2, hs2]; ring
    · rw [sinU_add, hc2, hs2]; ring
  constructor
  · rw [hhw_rot, haMax, add_sub_cancel_right]; exact hmax
  · rw [hpi2, hhw_rot, haMin]
    have hsub : θ + φ + piU T / 2 - φ = θ + piU T / 2 := by ring
    rw [hsub, ← hpi2]; exact hmin

private lemma halfWidth_principal_decomp_real (e : ShapeEllipse) (θ : ℝ)
    (hmax : e.halfWidth (Real.cos θ, Real.sin θ) = e.aMax)
    (hmin : e.halfWidth (-Real.sin θ, Real.cos θ) = e.aMin)
    (u : ℝ × ℝ) :
    e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2 =
      (u.1 * Real.cos θ + u.2 * Real.sin θ) ^ 2 * e.aMax ^ 2 +
      (-u.1 * Real.sin θ + u.2 * Real.cos θ) ^ 2 * e.aMin ^ 2 := by
  let c : ℝ := Real.cos θ
  let s : ℝ := Real.sin θ
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hqv : e.s11 * c ^ 2 + 2 * e.s12 * c * s + e.s22 * s ^ 2 = e.aMax ^ 2 := by
    have h1 : (e.halfWidth (c, s)) ^ 2 = e.aMax ^ 2 := congrArg (· ^ 2) hmax
    dsimp only [ShapeEllipse.halfWidth] at h1
    rw [Real.sq_sqrt (e.quadForm_nonneg (c, s))] at h1
    exact h1
  have hqvp : e.s11 * (-s) ^ 2 + 2 * e.s12 * (-s) * c + e.s22 * c ^ 2 = e.aMin ^ 2 := by
    have h1 : (e.halfWidth (-s, c)) ^ 2 = e.aMin ^ 2 := congrArg (· ^ 2) hmin
    dsimp only [ShapeEllipse.halfWidth] at h1
    rw [Real.sq_sqrt (e.quadForm_nonneg (-s, c))] at h1
    exact h1
  set cross : ℝ := e.s11 * c * (-s) + e.s12 * (c ^ 2 - s ^ 2) + e.s22 * s * c
  have hdet_rot : (e.s11 * c ^ 2 + 2 * e.s12 * c * s + e.s22 * s ^ 2) *
      (e.s11 * (-s) ^ 2 + 2 * e.s12 * (-s) * c + e.s22 * c ^ 2) - cross ^ 2 = e.det := by
    have hcs2 : (c ^ 2 + s ^ 2) ^ 2 = 1 := by rw [hcs]; ring
    dsimp only [cross, ShapeEllipse.det]
    rw [← mul_one (e.s11 * e.s22 - e.s12 ^ 2), ← hcs2]; ring
  have hprod : e.aMax ^ 2 * e.aMin ^ 2 = e.det := by
    calc e.aMax ^ 2 * e.aMin ^ 2 = (e.aMin * e.aMax) ^ 2 := by ring
      _ = Real.sqrt e.det ^ 2 := by rw [e.aMin_mul_aMax]
      _ = e.det := Real.sq_sqrt (le_of_lt e.hdet)
  have hcross0 : cross = 0 := by
    rw [hqv, hqvp, hprod] at hdet_rot
    exact sq_eq_zero_iff.1 (by linarith)
  let α : ℝ := u.1 * c + u.2 * s
  let β : ℝ := -u.1 * s + u.2 * c
  have hu1 : u.1 = α * c - β * s := by
    have h : (c ^ 2 + s ^ 2) * u.1 = α * c - β * s := by dsimp [α, β]; ring
    rw [hcs, one_mul] at h; exact h
  have hu2 : u.2 = α * s + β * c := by
    have h : (c ^ 2 + s ^ 2) * u.2 = α * s + β * c := by dsimp [α, β]; ring
    rw [hcs, one_mul] at h; exact h
  conv_lhs => rw [hu1, hu2]
  have hexp : e.s11 * (α * c - β * s) ^ 2 + 2 * e.s12 * (α * c - β * s) * (α * s + β * c) +
      e.s22 * (α * s + β * c) ^ 2 =
      α ^ 2 * (e.s11 * c ^ 2 + 2 * e.s12 * c * s + e.s22 * s ^ 2) + 2 * α * β * cross +
      β ^ 2 * (e.s11 * (-s) ^ 2 + 2 * e.s12 * (-s) * c + e.s22 * c ^ 2) := by
    dsimp only [cross]; ring
  rw [hexp, hqv, hqvp, hcross0]; dsimp only [α, β, c, s]; ring

/-- Principal-axis decomposition of `quadForm` over any `T : UltraTree`. -/
lemma halfWidth_principal_decomp : (T : UltraTree) → ∀ (e : ShapeEllipseU T) (θ : T.carrier),
    e.halfWidth (cosU T θ, sinU T θ) = e.aMax →
    e.halfWidth (-sinU T θ, cosU T θ) = e.aMin →
    ∀ u : T.carrier × T.carrier,
      e.quadForm u =
        (u.1 * cosU T θ + u.2 * sinU T θ) ^ 2 * e.aMax ^ 2 +
        (-u.1 * sinU T θ + u.2 * cosU T θ) ^ 2 * e.aMin ^ 2
  | .real, e, θ, hmax, hmin, u =>
      halfWidth_principal_decomp_real e.toRealEllipse θ hmax hmin u
  | .ultra F U, e, θ, hmax, hmin, ⟨u1, u2⟩ => by
      obtain ⟨s, rfl⟩ := exists_mkEllipseU e
      obtain ⟨fθ, rfl⟩ := exists_mkU θ
      obtain ⟨f1, rfl⟩ := exists_mkU u1
      obtain ⟨f2, rfl⟩ := exists_mkU u2
      rw [cosU_ultra, sinU_ultra, halfWidth_mkEllipseU, aMax_mkEllipseU, mkU_eq_iff] at hmax
      rw [cosU_ultra, sinU_ultra, mkU_neg, halfWidth_mkEllipseU, aMin_mkEllipseU, mkU_eq_iff] at hmin
      simp only [quadForm_mkEllipseU, cosU_ultra, sinU_ultra, aMax_mkEllipseU, aMin_mkEllipseU,
        mkU_mul, mkU_add, mkU_neg, mkU_pow, mkU_eq_iff]
      exact (hmax.and hmin).mono fun n ⟨hm1, hm2⟩ =>
        halfWidth_principal_decomp (F n) (s n) (fθ n) hm1 hm2 (f1 n, f2 n)

private lemma axis_halfWidth_bounds {T : UltraTree} (e0 : ShapeEllipseU T) (θ0 : T.carrier)
    (hmax0 : e0.halfWidth (cosU T θ0, sinU T θ0) = e0.aMax)
    (hmin0 : e0.halfWidth (-sinU T θ0, cosU T θ0) = e0.aMin) :
    e0.halfWidth (1, 0) ≤ e0.aMax ∧
    e0.halfWidth (0, 1) ≤ e0.aMax ∧
    e0.halfWidth (0, 1) ≤ e0.aMax * |sinU T θ0| + e0.aMin := by
  have hcs := cosU_sq_add_sinU_sq T θ0
  have hmin_sq : e0.aMin ^ 2 ≤ e0.aMax ^ 2 := by nlinarith [aMin_pos T e0, aMin_le_aMax T e0]
  have h1 : e0.halfWidth (1, 0) ≤ e0.aMax := by
    have hq := halfWidth_principal_decomp T e0 θ0 hmax0 hmin0 (1, 0)
    have hle : e0.quadForm (1, 0) ≤ e0.aMax ^ 2 := by
      rw [hq]; nlinarith [sq_nonneg (cosU T θ0), sq_nonneg (sinU T θ0), hcs, hmin_sq]
    have hrt := sqrtU_le_sqrtU T hle
    rwa [sqrtU_sq_eq_abs, abs_of_pos (aMax_pos T e0)] at hrt
  have h2 : e0.halfWidth (0, 1) ≤ e0.aMax := by
    have hq := halfWidth_principal_decomp T e0 θ0 hmax0 hmin0 (0, 1)
    have hle : e0.quadForm (0, 1) ≤ e0.aMax ^ 2 := by
      rw [hq]; nlinarith [sq_nonneg (cosU T θ0), sq_nonneg (sinU T θ0), hcs, hmin_sq]
    have hrt := sqrtU_le_sqrtU T hle
    rwa [sqrtU_sq_eq_abs, abs_of_pos (aMax_pos T e0)] at hrt
  have h3 : e0.halfWidth (0, 1) ≤ e0.aMax * |sinU T θ0| + e0.aMin := by
    have hq := halfWidth_principal_decomp T e0 θ0 hmax0 hmin0 (0, 1)
    have hle : e0.quadForm (0, 1) ≤ (e0.aMax * |sinU T θ0| + e0.aMin) ^ 2 := by
      rw [hq]
      have hs : (0 * cosU T θ0 + 1 * sinU T θ0) ^ 2 = |sinU T θ0| ^ 2 := by rw [sq_abs]; ring
      have hc : (-0 * sinU T θ0 + 1 * cosU T θ0) ^ 2 ≤ 1 := by
        have : cosU T θ0 ^ 2 ≤ 1 := by nlinarith [hcs, sq_nonneg (sinU T θ0)]
        linarith [show (-0 * sinU T θ0 + 1 * cosU T θ0) ^ 2 = cosU T θ0 ^ 2 by ring]
      have hnn : 0 ≤ e0.aMax * |sinU T θ0| * e0.aMin :=
        mul_nonneg (mul_nonneg (le_of_lt (aMax_pos T e0)) (abs_nonneg _)) (le_of_lt (aMin_pos T e0))
      nlinarith [sq_nonneg e0.aMin]
    have hrt := sqrtU_le_sqrtU T hle
    have hnn : 0 ≤ e0.aMax * |sinU T θ0| + e0.aMin :=
      add_nonneg (mul_nonneg (le_of_lt (aMax_pos T e0)) (abs_nonneg _)) (le_of_lt (aMin_pos T e0))
    rwa [sqrtU_sq_eq_abs, abs_of_nonneg hnn] at hrt
  exact ⟨h1, h2, h3⟩

/-- Bounding-box containment lemma: if `Ep ⊆ Box_{e₁, e₂}(e0)`, `e0 ⊆ W`, `DilatesBy W w2 Λ`,
and `aMax(e0) * max(|sin θ0|, |sin θW|) ≤ C * aMin(W)` with `Λ ≥ 2 C + 4`, then `Ep ⊆ w2`! -/
private lemma subset_of_box_and_dilates {T : UltraTree}
    {Ep e0 W w2 : ShapeEllipseU T} {θ0 θW C Λ : T.carrier}
    (h0W : e0.toSet ⊆ W.toSet)
    (hDil : DilatesBy W w2 Λ)
    (hEp_e1 : Ep.supportFn (1, 0) ≤ e0.supportFn (1, 0))
    (hEp_me1 : Ep.supportFn (-1, 0) ≤ e0.supportFn (-1, 0))
    (hEp_e2 : Ep.supportFn (0, 1) ≤ e0.supportFn (0, 1))
    (hEp_me2 : Ep.supportFn (0, -1) ≤ e0.supportFn (0, -1))
    (hmax0 : e0.halfWidth (cosU T θ0, sinU T θ0) = e0.aMax)
    (hmin0 : e0.halfWidth (-sinU T θ0, cosU T θ0) = e0.aMin)
    (hmaxW : W.halfWidth (cosU T θW, sinU T θW) = W.aMax)
    (hminW : W.halfWidth (-sinU T θW, cosU T θW) = W.aMin)
    (hC_nn : 0 ≤ C)
    (hbound_sin : e0.aMax * |sinU T θ0| ≤ C * W.aMin ∧ e0.aMax * |sinU T θW| ≤ C * W.aMin)
    (hΛ : 2 * C + 4 ≤ Λ) :
    Ep.toSet ⊆ w2.toSet := by
  have ha0W := lem_5_10_angle_bound_ultra h0W hmax0 hminW
  obtain ⟨hw0_e1, hw0_e2_max, hw0_e2⟩ := axis_halfWidth_bounds e0 θ0 hmax0 hmin0
  have hcsW := cosU_sq_add_sinU_sq T θW
  have hcosW : |cosU T θW| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [hcsW, sq_nonneg (sinU T θW)]
  have hsinW : |sinU T θW| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [hcsW, sq_nonneg (cosU T θW)]
  rw [subset_iff_supportFn_le T]
  intro u
  by_cases hu0 : u.1 ^ 2 + u.2 ^ 2 = 0
  · have hu1 : u.1 = 0 := sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg u.2]) (sq_nonneg u.1))
    have hu2 : u.2 = 0 := sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg u.1]) (sq_nonneg u.2))
    have hu_eq : u = (0, 0) := Prod.ext hu1 hu2
    rw [hu_eq]
    simp [supportFn, halfWidth, quadForm, sqrtU_zero]
  obtain ⟨p, hp, hpeq⟩ := exists_support_point T Ep hu0
  rw [← hpeq]
  have hp1_ub := (dot_le_supportFn T Ep hp (1, 0)).trans hEp_e1
  have hp1_lb := (dot_le_supportFn T Ep hp (-1, 0)).trans hEp_me1
  have hp2_ub := (dot_le_supportFn T Ep hp (0, 1)).trans hEp_e2
  have hp2_lb := (dot_le_supportFn T Ep hp (0, -1)).trans hEp_me2
  have hneg1 : e0.halfWidth (-1, 0) = e0.halfWidth (1, 0) := by simp only [halfWidth, quadForm]; congr 1; ring
  have hneg2 : e0.halfWidth (0, -1) = e0.halfWidth (0, 1) := by simp only [halfWidth, quadForm]; congr 1; ring
  simp only [supportFn, mul_one, mul_zero, add_zero, zero_add, mul_neg, hneg1, hneg2] at hp1_ub hp1_lb hp2_ub hp2_lb
  have hd1 : |p.1 - e0.cx| ≤ e0.halfWidth (1, 0) := by rw [abs_le]; constructor <;> linarith
  have hd2 : |p.2 - e0.cy| ≤ e0.halfWidth (0, 1) := by rw [abs_le]; constructor <;> linarith
  have hc0_mem : (e0.cx, e0.cy) ∈ e0.toSet := by
    simp [ShapeEllipseU.toSet, ellipseSetU]
  have hc0_W : e0.cx * u.1 + e0.cy * u.2 ≤ W.cx * u.1 + W.cy * u.2 + W.halfWidth u :=
    dot_le_supportFn T W (h0W hc0_mem) u
  let α : T.carrier := u.1 * cosU T θW + u.2 * sinU T θW
  let β : T.carrier := -u.1 * sinU T θW + u.2 * cosU T θW
  have hqW := halfWidth_principal_decomp T W θW hmaxW hminW u
  have hαW : |α| * W.aMax ≤ W.halfWidth u := by
    have hsq : (|α| * W.aMax) ^ 2 ≤ W.quadForm u := by
      rw [hqW, mul_pow, sq_abs]
      linarith [mul_nonneg (sq_nonneg β) (sq_nonneg W.aMin)]
    have hrt := sqrtU_le_sqrtU T hsq
    rwa [sqrtU_sq_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg α) (le_of_lt (aMax_pos T W)))] at hrt
  have hβW : |β| * W.aMin ≤ W.halfWidth u := by
    have hsq : (|β| * W.aMin) ^ 2 ≤ W.quadForm u := by
      rw [hqW, mul_pow, sq_abs]
      linarith [mul_nonneg (sq_nonneg α) (sq_nonneg W.aMax)]
    have hrt := sqrtU_le_sqrtU T hsq
    rwa [sqrtU_sq_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg β) (le_of_lt (aMin_pos T W)))] at hrt
  have hdu : (p.1 - e0.cx) * u.1 + (p.2 - e0.cy) * u.2 =
      α * ((p.1 - e0.cx) * cosU T θW + (p.2 - e0.cy) * sinU T θW) +
      β * (-(p.1 - e0.cx) * sinU T θW + (p.2 - e0.cy) * cosU T θW) := by
    have h : (cosU T θW ^ 2 + sinU T θW ^ 2) * ((p.1 - e0.cx) * u.1 + (p.2 - e0.cy) * u.2) =
        α * ((p.1 - e0.cx) * cosU T θW + (p.2 - e0.cy) * sinU T θW) +
        β * (-(p.1 - e0.cx) * sinU T θW + (p.2 - e0.cy) * cosU T θW) := by
      dsimp only [α, β]; ring
    rw [hcsW, one_mul] at h; exact h
  have hdvW : |(p.1 - e0.cx) * cosU T θW + (p.2 - e0.cy) * sinU T θW| ≤ 2 * W.aMax := by
    calc |(p.1 - e0.cx) * cosU T θW + (p.2 - e0.cy) * sinU T θW|
        ≤ |p.1 - e0.cx| * |cosU T θW| + |p.2 - e0.cy| * |sinU T θW| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |p.1 - e0.cx| * 1 + |p.2 - e0.cy| * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hcosW (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hsinW (abs_nonneg _))
      _ ≤ e0.aMax + e0.aMax := by linarith [hd1.trans hw0_e1, hd2.trans hw0_e2_max]
      _ ≤ 2 * W.aMax := by linarith [ha0W.2.1]
  have hdvWp : |-(p.1 - e0.cx) * sinU T θW + (p.2 - e0.cy) * cosU T θW| ≤ (2 * C + 1) * W.aMin := by
    have hnn_e2 : 0 ≤ e0.aMax * |sinU T θ0| + e0.aMin :=
      add_nonneg (mul_nonneg (le_of_lt (aMax_pos T e0)) (abs_nonneg _)) (le_of_lt (aMin_pos T e0))
    calc |-(p.1 - e0.cx) * sinU T θW + (p.2 - e0.cy) * cosU T θW|
        ≤ |p.1 - e0.cx| * |sinU T θW| + |p.2 - e0.cy| * |cosU T θW| := by
          have : |-(p.1 - e0.cx) * sinU T θW| = |p.1 - e0.cx| * |sinU T θW| := by rw [abs_mul, abs_neg]
          rw [← this, ← abs_mul]; exact abs_add_le _ _
      _ ≤ e0.aMax * |sinU T θW| + (e0.aMax * |sinU T θ0| + e0.aMin) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_right (hd1.trans hw0_e1) (abs_nonneg _))
            (mul_le_mul (hd2.trans hw0_e2) hcosW (abs_nonneg _) hnn_e2)
      _ ≤ C * W.aMin + (C * W.aMin + W.aMin) := by linarith [hbound_sin.1, hbound_sin.2, ha0W.1]
      _ = (2 * C + 1) * W.aMin := by ring
  have hterm1 : α * ((p.1 - e0.cx) * cosU T θW + (p.2 - e0.cy) * sinU T θW) ≤ 2 * W.halfWidth u := by
    calc α * ((p.1 - e0.cx) * cosU T θW + (p.2 - e0.cy) * sinU T θW)
        ≤ |α * ((p.1 - e0.cx) * cosU T θW + (p.2 - e0.cy) * sinU T θW)| := le_abs_self _
      _ = |α| * |(p.1 - e0.cx) * cosU T θW + (p.2 - e0.cy) * sinU T θW| := abs_mul _ _
      _ ≤ |α| * (2 * W.aMax) := mul_le_mul_of_nonneg_left hdvW (abs_nonneg _)
      _ = 2 * (|α| * W.aMax) := by ring
      _ ≤ 2 * W.halfWidth u := by linarith
  have hterm2 : β * (-(p.1 - e0.cx) * sinU T θW + (p.2 - e0.cy) * cosU T θW) ≤ (2 * C + 1) * W.halfWidth u := by
    calc β * (-(p.1 - e0.cx) * sinU T θW + (p.2 - e0.cy) * cosU T θW)
        ≤ |β * (-(p.1 - e0.cx) * sinU T θW + (p.2 - e0.cy) * cosU T θW)| := le_abs_self _
      _ = |β| * |-(p.1 - e0.cx) * sinU T θW + (p.2 - e0.cy) * cosU T θW| := abs_mul _ _
      _ ≤ |β| * ((2 * C + 1) * W.aMin) := mul_le_mul_of_nonneg_left hdvWp (abs_nonneg _)
      _ = (2 * C + 1) * (|β| * W.aMin) := by ring
      _ ≤ (2 * C + 1) * W.halfWidth u := mul_le_mul_of_nonneg_left hβW (by linarith)
  have hp_split : p.1 * u.1 + p.2 * u.2 =
      (e0.cx * u.1 + e0.cy * u.2) + ((p.1 - e0.cx) * u.1 + (p.2 - e0.cy) * u.2) := by ring
  have hΛmul : (2 * C + 4) * W.halfWidth u ≤ Λ * W.halfWidth u :=
    mul_le_mul_of_nonneg_right hΛ (sqrtU_nonneg T _)
  linarith [hDil u, hp_split, hdu, hc0_W, hterm1, hterm2, hΛmul]

/-! ### Part 4: Modular 4-Fold Lex-Ramsey Core on `[M3]^4` -/

private lemma dil_subgrid {T : UltraTree} {M' N' : ℕ} {Λ : T.carrier}
    {E' : (Fin 4 → Fin N') → ShapeEllipseU T}
    (hord' : ∀ x y, x ≤ y ↔ (E' x).toSet ⊆ (E' y).toSet)
    (hstep' : ∀ (x : Fin 4 → Fin N') (hx : ∀ i, (x i).1 + 1 < N'),
      DilatesBy (E' x) (E' (fun i => ⟨(x i).1 + 1, hx i⟩)) Λ)
    (ι : Fin 4 → Fin M' → Fin N') (hmono : ∀ i, StrictMono (ι i)) :
    ∀ (x : Fin 4 → Fin M') (hx : ∀ i, (x i).1 + 1 < M'),
      DilatesBy (E' (fun i => ι i (x i)))
        (E' (fun i => ι i ⟨(x i).1 + 1, hx i⟩)) Λ := by
  intro x hx
  have hx' : ∀ i, (ι i (x i)).1 + 1 < N' := fun i =>
    lt_of_le_of_lt (Nat.succ_le_of_lt (hmono i (Fin.lt_def.2 (Nat.lt_succ_self _))))
      (ι i ⟨(x i).1 + 1, hx i⟩).2
  have h1 := hstep' (fun i => ι i (x i)) hx'
  have hle : (fun i => (⟨(ι i (x i)).1 + 1, hx' i⟩ : Fin N')) ≤
      fun i => ι i ⟨(x i).1 + 1, hx i⟩ := fun i =>
    Fin.le_def.2 (Nat.succ_le_of_lt (hmono i (Fin.lt_def.2 (Nat.lt_succ_self _))))
  exact dilatesBy_mono h1 ((hord' _ _).1 hle) le_rfl

/-- Four-fold Lexicographic Ramsey + Lemma 5.9 + Bounding-Box Contradiction on `[M3]^4`. -/
private lemma close_M3_core :
    ∃ M3 : ℕ, 2 ≤ M3 ∧
      ∀ (T : UltraTree) (E3 : (Fin 4 → Fin M3) → ShapeEllipseU T),
        (∀ x y, x ≤ y ↔ (E3 x).toSet ⊆ (E3 y).toSet) →
        (∀ (x : Fin 4 → Fin M3) (hx : ∀ i, (x i).1 + 1 < M3),
          DilatesBy (E3 x) (E3 (fun i => ⟨(x i).1 + 1, hx i⟩)) ((96 * M3 + 25 : ℕ) : T.carrier)) →
        ∀ (θ3 : (Fin 4 → Fin M3) → T.carrier),
        (∀ x, (E3 x).halfWidth (cosU T (θ3 x), sinU T (θ3 x)) = (E3 x).aMax ∧
          (E3 x).halfWidth (-sinU T (θ3 x), cosU T (θ3 x)) = (E3 x).aMin) →
        ∀ (kAvoid : Fin 4) (useShift : Bool),
        (∀ (w0 W : Fin 4 → Fin M3),
          (if useShift then (∀ i, i ≠ kAvoid → W i = w0 i) ∧ w0 kAvoid < W kAvoid else W = w0) →
          (E3 w0).aMax * |sinU T (θ3 w0)| ≤ ((24 * M3 + 10 : ℕ) : T.carrier) * (E3 W).aMin ∧
          (E3 w0).aMax * |sinU T (θ3 W)| ≤ ((24 * M3 + 10 : ℕ) : T.carrier) * (E3 W).aMin) →
        False := by
  obtain ⟨N1, hN1⟩ := lem_2_6_lex_ramsey_ultra 4 6 2 (by decide) (by decide) le_rfl
  have hN1_ge : 2 ≤ N1 := by
    by_contra hlt
    obtain ⟨ι, _, _, hmono, _⟩ := hN1 .real (fun _ => (0 : ℝ))
    have hcard := Fintype.card_le_of_injective _ (hmono 0).injective
    simp only [Fintype.card_fin] at hcard; omega
  obtain ⟨N2, hN2⟩ := lem_2_6_lex_ramsey_ultra 4 N1 2 (by decide) hN1_ge le_rfl
  have hN2_ge : 2 ≤ N2 := by
    by_contra hlt
    obtain ⟨ι, _, _, hmono, _⟩ := hN2 .real (fun _ => (0 : ℝ))
    have hcard := Fintype.card_le_of_injective _ (hmono 0).injective
    simp only [Fintype.card_fin] at hcard; omega
  obtain ⟨N3, hN3⟩ := lem_2_6_lex_ramsey_ultra 4 N2 2 (by decide) hN2_ge le_rfl
  have hN3_ge : 2 ≤ N3 := by
    by_contra hlt
    obtain ⟨ι, _, _, hmono, _⟩ := hN3 .real (fun _ => (0 : ℝ))
    have hcard := Fintype.card_le_of_injective _ (hmono 0).injective
    simp only [Fintype.card_fin] at hcard; omega
  obtain ⟨N4, hN4⟩ := lem_2_6_lex_ramsey_ultra 4 N3 2 (by decide) hN3_ge le_rfl
  let M3 : ℕ := N4 + 2
  refine ⟨M3, by dsimp [M3]; omega, ?_⟩
  intro T E3 hord3 hstep3 θ3 hθ3_ax kAvoid useShift hGeom
  let Λ : T.carrier := ((96 * M3 + 25 : ℕ) : T.carrier)
  have hΛ_ge3 : (3 : T.carrier) ≤ Λ := by
    have hnat : (3 : ℕ) ≤ 96 * M3 + 25 := by omega
    have hcast : ((3 : ℕ) : T.carrier) ≤ ((96 * M3 + 25 : ℕ) : T.carrier) := Nat.cast_le.2 hnat
    simpa [Λ] using hcast
  let m0 : Fin 4 → Fin M3 := fun _ => ⟨0, by dsimp [M3]; omega⟩
  let liftInt : (Fin 4 → Fin N4) → (Fin 4 → Fin M3) := fun x i => ⟨(x i).1 + 1, by dsimp [M3]; omega⟩
  let E_int : (Fin 4 → Fin N4) → ShapeEllipseU T := fun x => E3 (liftInt x)
  let Hp1 : (Fin 4 → Fin N4) → T.carrier := fun x => (E_int x).supportFn (1, 0) - (E3 m0).supportFn (1, 0)
  obtain ⟨ιA, actA, σA, hmonoA, _, _, hσposA, hdepA, hlexA, _⟩ := hN4 T Hp1
  let Hm1 : (Fin 4 → Fin N3) → T.carrier := fun x =>
    (E_int (fun i => ιA i (x i))).supportFn (-1, 0) - (E3 m0).supportFn (-1, 0)
  obtain ⟨ιB, actB, σB, hmonoB, _, _, hσposB, hdepB, hlexB, _⟩ := hN3 T Hm1
  let Hp2 : (Fin 4 → Fin N2) → T.carrier := fun x =>
    (E_int (fun i => ιA i (ιB i (x i)))).supportFn (0, 1) - (E3 m0).supportFn (0, 1)
  obtain ⟨ιC, actC, σC, hmonoC, _, _, hσposC, hdepC, hlexC, _⟩ := hN2 T Hp2
  let Hm2 : (Fin 4 → Fin N1) → T.carrier := fun x =>
    (E_int (fun i => ιA i (ιB i (ιC i (x i))))).supportFn (0, -1) - (E3 m0).supportFn (0, -1)
  obtain ⟨ιD, actD, σD, hmonoD, _, _, hσposD, hdepD, hlexD, _⟩ := hN1 T Hm2
  let emb : Fin 4 → Fin 6 → Fin M3 := fun i t =>
    ⟨(ιA i (ιB i (ιC i (ιD i t)))).1 + 1, by have := (ιA i (ιB i (ιC i (ιD i t)))).2; dsimp [M3]; omega⟩
  have hemb_mono : ∀ i, StrictMono (emb i) := fun i a b hab => by
    apply Fin.lt_def.2
    have h := Fin.lt_def.1 (hmonoA i (hmonoB i (hmonoC i (hmonoD i hab))))
    dsimp [emb]; omega
  let E4 : (Fin 4 → Fin 6) → ShapeEllipseU T := fun x => E3 (fun i => emb i (x i))
  have hord4 : ∀ x y, x ≤ y ↔ (E4 x).toSet ⊆ (E4 y).toSet := fun x y => by
    rw [← hord3]
    exact ⟨fun h i => (hemb_mono i).monotone (h i), fun h i => (hemb_mono i).le_iff_le.1 (h i)⟩
  have hstep4 := dil_subgrid hord3 hstep3 emb hemb_mono
  have hdiag_step_dir : ∀ (u : T.carrier × T.carrier), u.1 ^ 2 + u.2 ^ 2 = 1 →
      ∀ (x : Fin 4 → Fin 6) (hx : ∀ i, (x i).1 + 1 < 6),
        let Hpos := fun z : Fin 4 → Fin 6 => (E4 z).supportFn u - (E3 m0).supportFn u
        let Hneg := fun z : Fin 4 → Fin 6 => (E4 z).supportFn (-u.1, -u.2) - (E3 m0).supportFn (-u.1, -u.2)
        let x' : Fin 4 → Fin 6 := fun i => ⟨(x i).1 + 1, hx i⟩
        0 < max (Hpos x) (Hneg x) ∧
        ((Λ - 1) / 2) * max (Hpos x) (Hneg x) ≤ Hpos x' ∧
        ((Λ - 1) / 2) * max (Hpos x) (Hneg x) ≤ Hneg x' := by
    intro u hu1 x hx
    dsimp only
    have hu_ne : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := by rw [hu1]; exact one_ne_zero
    have hneg_w : ∀ e : ShapeEllipseU T, e.halfWidth (-u.1, -u.2) = e.halfWidth u := fun e => by
      simp only [halfWidth, quadForm]; congr 1; ring
    have hm0_dil : DilatesBy (E3 m0) (E4 x) Λ := by
      have hm0_lt : ∀ i, (m0 i).1 + 1 < M3 := fun i => by dsimp [m0, M3]; omega
      have h1 := hstep3 m0 hm0_lt
      have hle : (fun i => (⟨(m0 i).1 + 1, hm0_lt i⟩ : Fin M3)) ≤ fun i => emb i (x i) := fun i =>
        Fin.le_def.2 (show 0 + 1 ≤ (ιA i (ιB i (ιC i (ιD i (x i))))).1 + 1 by omega)
      exact dilatesBy_mono h1 ((hord3 _ _).1 hle) le_rfl
    have hm0_le : m0 ≤ fun i => emb i (x i) := fun i => Fin.le_def.2 (by dsimp [m0]; omega)
    have hpos_nn : 0 ≤ (E4 x).supportFn u - (E3 m0).supportFn u :=
      sub_nonneg.2 ((subset_iff_supportFn_le T _ _).1 ((hord3 _ _).1 hm0_le) u)
    have hneg_nn : 0 ≤ (E4 x).supportFn (-u.1, -u.2) - (E3 m0).supportFn (-u.1, -u.2) :=
      sub_nonneg.2 ((subset_iff_supportFn_le T _ _).1 ((hord3 _ _).1 hm0_le) (-u.1, -u.2))
    have hsum_pos : 0 < ((E4 x).supportFn u - (E3 m0).supportFn u) +
        ((E4 x).supportFn (-u.1, -u.2) - (E3 m0).supportFn (-u.1, -u.2)) := by
      have h1 := hm0_dil u
      have h2 := hm0_dil (-u.1, -u.2)
      simp only [hneg_w, supportFn] at h1 h2 ⊢
      have hw0 : 0 < (E3 m0).halfWidth u := halfWidth_pos (E3 m0) hu_ne
      nlinarith [hΛ_ge3]
    have hmax_pos : 0 < max ((E4 x).supportFn u - (E3 m0).supportFn u)
        ((E4 x).supportFn (-u.1, -u.2) - (E3 m0).supportFn (-u.1, -u.2)) := by
      rcases le_total ((E4 x).supportFn u - (E3 m0).supportFn u)
          ((E4 x).supportFn (-u.1, -u.2) - (E3 m0).supportFn (-u.1, -u.2)) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have hmax_le_2w : max ((E4 x).supportFn u - (E3 m0).supportFn u)
        ((E4 x).supportFn (-u.1, -u.2) - (E3 m0).supportFn (-u.1, -u.2)) ≤
        2 * (E4 x).halfWidth u := by
      have hsum_eq : ((E4 x).supportFn u - (E3 m0).supportFn u) +
          ((E4 x).supportFn (-u.1, -u.2) - (E3 m0).supportFn (-u.1, -u.2)) =
          2 * (E4 x).halfWidth u - 2 * (E3 m0).halfWidth u := by
        simp only [supportFn, hneg_w]; ring
      have hw0 : 0 ≤ (E3 m0).halfWidth u := sqrtU_nonneg T _
      exact max_le (by linarith) (by linarith)
    have hdil_x := hstep4 x hx
    have hpos_step : ((E4 x).supportFn u - (E3 m0).supportFn u) + (Λ - 1) * (E4 x).halfWidth u ≤
        (E4 (fun i => ⟨(x i).1 + 1, hx i⟩)).supportFn u - (E3 m0).supportFn u := by
      have h := hdil_x u; simp only [supportFn] at h ⊢; linarith
    have hneg_step : ((E4 x).supportFn (-u.1, -u.2) - (E3 m0).supportFn (-u.1, -u.2)) +
        (Λ - 1) * (E4 x).halfWidth u ≤
        (E4 (fun i => ⟨(x i).1 + 1, hx i⟩)).supportFn (-u.1, -u.2) - (E3 m0).supportFn (-u.1, -u.2) := by
      have h := hdil_x (-u.1, -u.2); simp only [supportFn, hneg_w] at h ⊢; linarith
    have hhalf_le : ((Λ - 1) / 2) *
        max ((E4 x).supportFn u - (E3 m0).supportFn u)
          ((E4 x).supportFn (-u.1, -u.2) - (E3 m0).supportFn (-u.1, -u.2)) ≤
        (Λ - 1) * (E4 x).halfWidth u := by
      have h1 := mul_le_mul_of_nonneg_left hmax_le_2w (by linarith [hΛ_ge3] : 0 ≤ (Λ - 1) / 2)
      linarith
    exact ⟨hmax_pos, by linarith, by linarith⟩
  have hmon_Hp1 : Monotone Hp1 := fun x y hxy =>
    sub_le_sub_right ((subset_iff_supportFn_le T _ _).1 ((hord3 _ _).1 (fun i => Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 (hxy i)) 1))) _) _
  have hmon_Hm1 : Monotone Hm1 := fun x y hxy =>
    sub_le_sub_right ((subset_iff_supportFn_le T _ _).1 ((hord3 _ _).1 (fun i => Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 ((hmonoA i).monotone (hxy i))) 1))) _) _
  have hmon_Hp2 : Monotone Hp2 := fun x y hxy =>
    sub_le_sub_right ((subset_iff_supportFn_le T _ _).1 ((hord3 _ _).1 (fun i => Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 ((hmonoA i).monotone ((hmonoB i).monotone (hxy i)))) 1))) _) _
  have hmon_Hm2 : Monotone Hm2 := fun x y hxy =>
    sub_le_sub_right ((subset_iff_supportFn_le T _ _).1 ((hord3 _ _).1 (fun i => Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 ((hmonoA i).monotone ((hmonoB i).monotone ((hmonoC i).monotone (hxy i))))) 1))) _) _
  obtain ⟨j1p, hj1p⟩ : ∃ j : Fin 4, ∀ x y : Fin 4 → Fin 6, x j < y j →
      (E4 x).supportFn (1, 0) - (E3 m0).supportFn (1, 0) <
      (E4 y).supportFn (1, 0) - (E3 m0).supportFn (1, 0) := by
    cases hact : actA with
    | nil =>
      exfalso
      let x0 : Fin 4 → Fin 6 := fun _ => ⟨0, by decide⟩
      let x1 : Fin 4 → Fin 6 := fun _ => ⟨1, by decide⟩
      have heq : (E4 x0).supportFn (1, 0) - (E3 m0).supportFn (1, 0) =
          (E4 x1).supportFn (1, 0) - (E3 m0).supportFn (1, 0) :=
        hdepA (fun i => ιB i (ιC i (ιD i (x0 i)))) (fun i => ιB i (ιC i (ιD i (x1 i))))
          (fun _ hk => by simp [hact] at hk)
      have hdil := hstep4 x0 (fun _ => by decide) (1, 0)
      have hwpos : 0 < (E4 x0).halfWidth (1, 0) := halfWidth_pos (E4 x0) (by norm_num)
      simp only [supportFn] at hdil heq; nlinarith [hΛ_ge3]
    | cons j rest =>
      refine ⟨j, fun x y hxy => ?_⟩
      exact hlexA (fun i => ιB i (ιC i (ιD i (x i)))) (fun i => ιB i (ιC i (ιD i (y i))))
        j (by rw [hact]; simp) (fun q hq => by rw [hact] at hq; simp at hq)
        (Or.inl ⟨hσposA hmon_Hp1 j (by rw [hact]; simp), hmonoB j (hmonoC j (hmonoD j hxy))⟩)
  obtain ⟨j1m, hj1m⟩ : ∃ j : Fin 4, ∀ x y : Fin 4 → Fin 6, x j < y j →
      (E4 x).supportFn (-1, 0) - (E3 m0).supportFn (-1, 0) <
      (E4 y).supportFn (-1, 0) - (E3 m0).supportFn (-1, 0) := by
    cases hact : actB with
    | nil =>
      exfalso
      let x0 : Fin 4 → Fin 6 := fun _ => ⟨0, by decide⟩
      let x1 : Fin 4 → Fin 6 := fun _ => ⟨1, by decide⟩
      have heq : (E4 x0).supportFn (-1, 0) - (E3 m0).supportFn (-1, 0) =
          (E4 x1).supportFn (-1, 0) - (E3 m0).supportFn (-1, 0) :=
        hdepB (fun i => ιC i (ιD i (x0 i))) (fun i => ιC i (ιD i (x1 i)))
          (fun _ hk => by simp [hact] at hk)
      have hdil := hstep4 x0 (fun _ => by decide) (-1, 0)
      have hwpos : 0 < (E4 x0).halfWidth (-1, 0) := halfWidth_pos (E4 x0) (by norm_num)
      simp only [supportFn] at hdil heq; nlinarith [hΛ_ge3]
    | cons j rest =>
      refine ⟨j, fun x y hxy => ?_⟩
      exact hlexB (fun i => ιC i (ιD i (x i))) (fun i => ιC i (ιD i (y i)))
        j (by rw [hact]; simp) (fun q hq => by rw [hact] at hq; simp at hq)
        (Or.inl ⟨hσposB hmon_Hm1 j (by rw [hact]; simp), hmonoC j (hmonoD j hxy)⟩)
  obtain ⟨j2p, hj2p⟩ : ∃ j : Fin 4, ∀ x y : Fin 4 → Fin 6, x j < y j →
      (E4 x).supportFn (0, 1) - (E3 m0).supportFn (0, 1) <
      (E4 y).supportFn (0, 1) - (E3 m0).supportFn (0, 1) := by
    cases hact : actC with
    | nil =>
      exfalso
      let x0 : Fin 4 → Fin 6 := fun _ => ⟨0, by decide⟩
      let x1 : Fin 4 → Fin 6 := fun _ => ⟨1, by decide⟩
      have heq : (E4 x0).supportFn (0, 1) - (E3 m0).supportFn (0, 1) =
          (E4 x1).supportFn (0, 1) - (E3 m0).supportFn (0, 1) :=
        hdepC (fun i => ιD i (x0 i)) (fun i => ιD i (x1 i))
          (fun _ hk => by simp [hact] at hk)
      have hdil := hstep4 x0 (fun _ => by decide) (0, 1)
      have hwpos : 0 < (E4 x0).halfWidth (0, 1) := halfWidth_pos (E4 x0) (by norm_num)
      simp only [supportFn] at hdil heq; nlinarith [hΛ_ge3]
    | cons j rest =>
      refine ⟨j, fun x y hxy => ?_⟩
      exact hlexC (fun i => ιD i (x i)) (fun i => ιD i (y i))
        j (by rw [hact]; simp) (fun q hq => by rw [hact] at hq; simp at hq)
        (Or.inl ⟨hσposC hmon_Hp2 j (by rw [hact]; simp), hmonoD j hxy⟩)
  obtain ⟨j2m, hj2m⟩ : ∃ j : Fin 4, ∀ x y : Fin 4 → Fin 6, x j < y j →
      (E4 x).supportFn (0, -1) - (E3 m0).supportFn (0, -1) <
      (E4 y).supportFn (0, -1) - (E3 m0).supportFn (0, -1) := by
    cases hact : actD with
    | nil =>
      exfalso
      let x0 : Fin 4 → Fin 6 := fun _ => ⟨0, by decide⟩
      let x1 : Fin 4 → Fin 6 := fun _ => ⟨1, by decide⟩
      have heq : (E4 x0).supportFn (0, -1) - (E3 m0).supportFn (0, -1) =
          (E4 x1).supportFn (0, -1) - (E3 m0).supportFn (0, -1) :=
        hdepD x0 x1 (fun _ hk => by simp [hact] at hk)
      have hdil := hstep4 x0 (fun _ => by decide) (0, -1)
      have hwpos : 0 < (E4 x0).halfWidth (0, -1) := halfWidth_pos (E4 x0) (by norm_num)
      simp only [supportFn] at hdil heq; nlinarith [hΛ_ge3]
    | cons j rest =>
      refine ⟨j, fun x y hxy => ?_⟩
      exact hlexD x y j (by rw [hact]; simp) (fun q hq => by rw [hact] at hq; simp at hq)
        (Or.inl ⟨hσposD hmon_Hm2 j (by rw [hact]; simp), hxy⟩)
  have hj1_eq : j1p = j1m :=
    lem_5_9_diag_axis_ultra 6 (by decide)
      (fun z => (E4 z).supportFn (1, 0) - (E3 m0).supportFn (1, 0))
      (fun z => (E4 z).supportFn (-1, 0) - (E3 m0).supportFn (-1, 0))
      j1p j1m Λ hΛ_ge3 hj1p hj1m
      (fun x hx => by simpa only [neg_zero] using hdiag_step_dir (1, 0) (by norm_num) x hx)
  have hj2_eq : j2p = j2m :=
    lem_5_9_diag_axis_ultra 6 (by decide)
      (fun z => (E4 z).supportFn (0, 1) - (E3 m0).supportFn (0, 1))
      (fun z => (E4 z).supportFn (0, -1) - (E3 m0).supportFn (0, -1))
      j2p j2m Λ hΛ_ge3 hj2p hj2m
      (fun x hx => by simpa only [neg_zero] using hdiag_step_dir (0, 1) (by norm_num) x hx)
  obtain ⟨a, ha1, ha2, haK⟩ : ∃ a : Fin 4, a ≠ j1p ∧ a ≠ j2p ∧ a ≠ kAvoid := by
    let S : Finset (Fin 4) := {j1p, j2p, kAvoid}
    have hcard : S.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    have hlt : S.card < (Finset.univ : Finset (Fin 4)).card := by simp; omega
    obtain ⟨a, _, haS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at haS
    exact ⟨a, haS.1, haS.2.1, haS.2.2⟩
  let w0 : Fin 4 → Fin 6 := fun _ => ⟨2, by decide⟩
  let p : Fin 4 → Fin 6 := fun i =>
    if i = a then ⟨4, by decide⟩
    else if i = j1p ∨ i = j2p then ⟨1, by decide⟩
    else ⟨2, by decide⟩
  let W : Fin 4 → Fin 6 := fun i =>
    if useShift = true ∧ i = kAvoid then ⟨3, by decide⟩ else ⟨2, by decide⟩
  have hW_lt : ∀ i, (W i).1 + 1 < 6 := fun i => by dsimp [W]; split_ifs <;> omega
  let w2 : Fin 4 → Fin 6 := fun i => ⟨(W i).1 + 1, hW_lt i⟩
  have hp_not_le : ¬ (p ≤ w2) := fun hle => by
    have ha_le := hle a
    have ha_ne_k : ¬ (useShift = true ∧ a = kAvoid) := fun h => haK h.2
    simp only [p, w2, W, ↓reduceIte, ha_ne_k, Fin.le_def] at ha_le
    omega
  have hw0_le_W : w0 ≤ W := fun i => by
    dsimp [w0, W]; split_ifs <;> exact Fin.le_def.2 (by omega)
  have hGeom_W := hGeom (fun i => emb i (w0 i)) (fun i => emb i (W i)) (by
    cases hsh : useShift
    · simp only [Bool.false_eq_true, ↓reduceIte]
      funext i; simp only [W, w0, hsh, Bool.false_eq_true, false_and, ↓reduceIte]
    · simp only [↓reduceIte]
      refine ⟨fun i hi => by simp only [W, w0, hsh, hi, and_false, ↓reduceIte], ?_⟩
      apply hemb_mono kAvoid
      simp only [W, w0, hsh, and_self, ↓reduceIte]
      decide)
  have hEp_e1 : (E4 p).supportFn (1, 0) ≤ (E4 w0).supportFn (1, 0) := by
    have h := hj1p p w0 (by
      apply Fin.lt_def.2
      have hj1a : j1p ≠ a := Ne.symm ha1
      simp only [p, w0, hj1a, ↓reduceIte, true_or]; omega)
    linarith
  have hEp_me1 : (E4 p).supportFn (-1, 0) ≤ (E4 w0).supportFn (-1, 0) := by
    have h := hj1m p w0 (by
      rw [← hj1_eq]
      apply Fin.lt_def.2
      have hj1a : j1p ≠ a := Ne.symm ha1
      simp only [p, w0, hj1a, ↓reduceIte, true_or]; omega)
    linarith
  have hEp_e2 : (E4 p).supportFn (0, 1) ≤ (E4 w0).supportFn (0, 1) := by
    have h := hj2p p w0 (by
      apply Fin.lt_def.2
      have hj2a : j2p ≠ a := Ne.symm ha2
      simp only [p, w0, hj2a, ↓reduceIte, or_true]; omega)
    linarith
  have hEp_me2 : (E4 p).supportFn (0, -1) ≤ (E4 w0).supportFn (0, -1) := by
    have h := hj2m p w0 (by
      rw [← hj2_eq]
      apply Fin.lt_def.2
      have hj2a : j2p ≠ a := Ne.symm ha2
      simp only [p, w0, hj2a, ↓reduceIte, or_true]; omega)
    linarith
  have hsub : (E4 p).toSet ⊆ (E4 w2).toSet :=
    subset_of_box_and_dilates ((hord4 w0 W).1 hw0_le_W) (hstep4 W hW_lt)
      hEp_e1 hEp_me1 hEp_e2 hEp_me2
      (hθ3_ax _).1 (hθ3_ax _).2 (hθ3_ax _).1 (hθ3_ax _).2
      (Nat.cast_nonneg _) hGeom_W (by
        have hnat : 2 * (24 * M3 + 10) + 4 ≤ 96 * M3 + 25 := by omega
        have hcast : ((2 * (24 * M3 + 10) + 4 : ℕ) : T.carrier) ≤ ((96 * M3 + 25 : ℕ) : T.carrier) :=
          Nat.cast_le.2 hnat
        have hcast' : 2 * ((24 * M3 + 10 : ℕ) : T.carrier) + 4 ≤ ((96 * M3 + 25 : ℕ) : T.carrier) := by
          simpa [Nat.cast_add, Nat.cast_mul] using hcast
        exact hcast')
  exact hp_not_le ((hord4 p w2).2 hsub)

/-! ### Part 5: Pivot Extraction for Non-Constant Needle Angle (`C' = 4`) -/

private lemma exists_needle_pivot {T : UltraTree} {M3 : ℕ} (hM3 : 2 ≤ M3)
    (kθ : Fin 4) (θ2s : (Fin 4 → Fin (2 * M3 + 1)) → T.carrier)
    (hθ2s_bd : ∀ x, |θ2s x| ≤ piU T / 16)
    (hlex_kθ : ∀ x y : Fin 4 → Fin (2 * M3 + 1), x kθ < y kθ → θ2s x < θ2s y)
    (hstep_pos : ∀ (x : Fin 4 → Fin (2 * M3 + 1)) (t : Fin (2 * M3 + 1)) (ht : t.1 + 1 < 2 * M3 + 1),
      0 < θ2s (Function.update x kθ ⟨t.1 + 1, ht⟩) - θ2s (Function.update x kθ t))
    (h3cases :
      (∃ Δ : T.carrier, 0 < Δ ∧ ∀ x t ht,
        Δ ≤ θ2s (Function.update x kθ ⟨t.1 + 1, ht⟩) - θ2s (Function.update x kθ t) ∧
        θ2s (Function.update x kθ ⟨t.1 + 1, ht⟩) - θ2s (Function.update x kθ t) ≤ 6 * Δ) ∨
      (∀ x x' t (ht1 : t.1 + 1 < 2 * M3 + 1) (ht2 : t.1 + 2 < 2 * M3 + 1),
        4 * (θ2s (Function.update x' kθ ⟨t.1 + 2, ht2⟩) - θ2s (Function.update x' kθ ⟨t.1 + 1, ht1⟩)) ≤
        θ2s (Function.update x kθ ⟨t.1 + 1, ht1⟩) - θ2s (Function.update x kθ t)) ∨
      (∀ x x' t (ht1 : t.1 + 1 < 2 * M3 + 1) (ht2 : t.1 + 2 < 2 * M3 + 1),
        4 * (θ2s (Function.update x kθ ⟨t.1 + 1, ht1⟩) - θ2s (Function.update x kθ t)) ≤
        θ2s (Function.update x' kθ ⟨t.1 + 2, ht2⟩) - θ2s (Function.update x' kθ ⟨t.1 + 1, ht1⟩))) :
    let oddEmb : Fin 4 → Fin M3 → Fin (2 * M3 + 1) := fun i t =>
      if i = kθ then ⟨2 * t.1 + 1, by have := t.2; omega⟩ else ⟨t.1, by have := t.2; omega⟩
    ∃ θstar : T.carrier, |θstar| ≤ piU T / 16 ∧
      ∀ (w0 W : Fin 4 → Fin M3),
        (∀ i, i ≠ kθ → W i = w0 i) → w0 kθ < W kθ →
        |θ2s (fun i => oddEmb i (w0 i)) - θstar| ≤
          ((12 * M3 : ℕ) : T.carrier) *
            (θ2s (fun i => oddEmb i (W i)) - θ2s (fun i => oddEmb i (w0 i))) ∧
        |θ2s (fun i => oddEmb i (W i)) - θstar| ≤
          ((12 * M3 : ℕ) : T.carrier) *
            (θ2s (fun i => oddEmb i (W i)) - θ2s (fun i => oddEmb i (w0 i))) := by
  dsimp only
  let oddEmb : Fin 4 → Fin M3 → Fin (2 * M3 + 1) := fun i t =>
    if i = kθ then ⟨2 * t.1 + 1, by have := t.2; omega⟩ else ⟨t.1, by have := t.2; omega⟩
  have hodd_mono : ∀ i, StrictMono (oddEmb i) := fun i a b hab => by
    by_cases hi : i = kθ
    · simp only [oddEmb, hi, ↓reduceIte]
      exact Fin.lt_def.2 (show 2 * a.1 + 1 < 2 * b.1 + 1 by have := Fin.lt_def.1 hab; omega)
    · simp only [oddEmb, hi, ↓reduceIte]; exact hab
  let botPt : Fin 4 → Fin (2 * M3 + 1) := fun _ => ⟨0, by omega⟩
  let topPt : Fin 4 → Fin (2 * M3 + 1) := fun _ => ⟨2 * M3, by omega⟩
  have htelescope : ∀ (z : Fin 4 → Fin (2 * M3 + 1)) (a b : ℕ) (hb : b < 2 * M3 + 1) (hab : a ≤ b),
      θ2s (Function.update z kθ ⟨b, hb⟩) - θ2s (Function.update z kθ ⟨a, by omega⟩) =
        ∑ s ∈ Finset.Ico a b,
          (if hs : s + 1 < 2 * M3 + 1 then
            θ2s (Function.update z kθ ⟨s + 1, hs⟩) - θ2s (Function.update z kθ ⟨s, by omega⟩)
          else 0) := by
    intro z a b hb hab
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; simp
    | succ b ih =>
      by_cases hab' : a = b + 1
      · subst hab'; simp
      · have ha_le : a ≤ b := by omega
        rw [Finset.sum_Ico_succ_top ha_le, ← ih (by omega) ha_le]
        simp only [hb, ↓reduceDIte]; ring
  rcases h3cases with ⟨Δ, hΔpos, hcomp⟩ | hshrink | hgrow
  · refine ⟨θ2s botPt, hθ2s_bd botPt, fun w0 W hsame hlt => ?_⟩
    let uw0 : Fin 4 → Fin (2 * M3 + 1) := fun i => oddEmb i (w0 i)
    let uW : Fin 4 → Fin (2 * M3 + 1) := fun i => oddEmb i (W i)
    have hbot_lt_w0 : θ2s botPt < θ2s uw0 := hlex_kθ botPt uw0 (by apply Fin.lt_def.2; simp [botPt, uw0, oddEmb])
    have hw0_lt_W : θ2s uw0 < θ2s uW := hlex_kθ uw0 uW (hodd_mono kθ hlt)
    have hW_lt_top : θ2s uW < θ2s (Function.update botPt kθ ⟨2 * M3, by omega⟩) :=
      hlex_kθ uW _ (by apply Fin.lt_def.2; simp [uW, oddEmb]; have := (W kθ).2; omega)
    have hdiff_ge : 2 * Δ ≤ θ2s uW - θ2s uw0 := by
      have hW_upd : uW = Function.update uw0 kθ (oddEmb kθ (W kθ)) := by
        funext i; by_cases hi : i = kθ
        · subst hi; simp [uW]
        · simp [uW, uw0, hi, hsame i hi]
      have hw0_upd : uw0 = Function.update uw0 kθ (oddEmb kθ (w0 kθ)) :=
        (Function.update_eq_self kθ uw0).symm
      have h1 : (oddEmb kθ (w0 kθ)).1 + 2 ≤ (oddEmb kθ (W kθ)).1 := by
        simp only [oddEmb, ↓reduceIte]; have := Fin.lt_def.1 hlt; omega
      have hmid1 : (oddEmb kθ (w0 kθ)).1 + 1 < 2 * M3 + 1 := by have := (oddEmb kθ (W kθ)).2; omega
      have hmid2 : (oddEmb kθ (w0 kθ)).1 + 2 < 2 * M3 + 1 := by have := (oddEmb kθ (W kθ)).2; omega
      have hs1 := (hcomp uw0 (oddEmb kθ (w0 kθ)) hmid1).1
      have hs2 := (hcomp uw0 ⟨(oddEmb kθ (w0 kθ)).1 + 1, hmid1⟩ hmid2).1
      have hge2 : θ2s (Function.update uw0 kθ ⟨(oddEmb kθ (w0 kθ)).1 + 2, hmid2⟩) ≤
          θ2s (Function.update uw0 kθ (oddEmb kθ (W kθ))) := by
        by_cases heq : (oddEmb kθ (w0 kθ)).1 + 2 = (oddEmb kθ (W kθ)).1
        · rw [show (⟨(oddEmb kθ (w0 kθ)).1 + 2, hmid2⟩ : Fin (2 * M3 + 1)) = oddEmb kθ (W kθ) from Fin.ext heq]
        · exact le_of_lt (hlex_kθ _ _ (by apply Fin.lt_def.2; simp; omega))
      have hself : θ2s (Function.update uw0 kθ (oddEmb kθ (w0 kθ))) = θ2s uw0 := by
        rw [← hw0_upd]
      rw [hW_upd]
      linarith
    have htop_le : θ2s (Function.update botPt kθ ⟨2 * M3, by omega⟩) - θ2s botPt ≤
        ((2 * M3 : ℕ) : T.carrier) * (6 * Δ) := by
      have hbot_upd : botPt = Function.update botPt kθ ⟨0, by omega⟩ := by
        funext i; by_cases hi : i = kθ <;> simp [botPt, hi]
      have htel := htelescope botPt 0 (2 * M3) (by omega) (Nat.zero_le _)
      rw [← hbot_upd] at htel
      rw [htel]
      have hsum_le : ∑ s ∈ Finset.Ico 0 (2 * M3),
          (if hs : s + 1 < 2 * M3 + 1 then
            θ2s (Function.update botPt kθ ⟨s + 1, hs⟩) - θ2s (Function.update botPt kθ ⟨s, by omega⟩)
          else 0) ≤ ∑ _s ∈ Finset.Ico 0 (2 * M3), (6 * Δ) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hs_lt : s + 1 < 2 * M3 + 1 := by rw [Finset.mem_Ico] at hs; omega
        simp only [hs_lt, ↓reduceDIte]; exact (hcomp botPt ⟨s, by omega⟩ hs_lt).2
      simpa [Nat.cast_mul] using hsum_le
    have hcast : ((12 * M3 : ℕ) : T.carrier) * (2 * Δ) = ((2 * M3 : ℕ) : T.carrier) * (6 * Δ) * 2 := by
      push_cast; ring
    have hfin_W : θ2s uW - θ2s botPt ≤ ((12 * M3 : ℕ) : T.carrier) * (θ2s uW - θ2s uw0) := by
      have hmul := mul_le_mul_of_nonneg_left hdiff_ge (Nat.cast_nonneg (12 * M3) : (0 : T.carrier) ≤ _)
      have hpos_top : 0 ≤ ((2 * M3 : ℕ) : T.carrier) * (6 * Δ) := by positivity
      linarith
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    exact ⟨by linarith, hfin_W⟩
  · refine ⟨θ2s topPt, hθ2s_bd topPt, fun w0 W hsame hlt => ?_⟩
    let uw0 : Fin 4 → Fin (2 * M3 + 1) := fun i => oddEmb i (w0 i)
    let uW : Fin 4 → Fin (2 * M3 + 1) := fun i => oddEmb i (W i)
    have hw0_lt_W : θ2s uw0 < θ2s uW := hlex_kθ uw0 uW (hodd_mono kθ hlt)
    have hW_lt_top : θ2s uW < θ2s topPt := hlex_kθ uW topPt (by
      apply Fin.lt_def.2; simp [uW, topPt, oddEmb]; have := (W kθ).2; omega)
    let t0 : ℕ := 2 * (w0 kθ).1 + 1
    have ht0_eq : oddEmb kθ (w0 kθ) = ⟨t0, by dsimp [t0]; have := (w0 kθ).2; omega⟩ := by
      simp [oddEmb, t0]
    have ht0_1 : t0 + 1 < 2 * M3 + 1 := by
      have := (W kθ).2; have := Fin.lt_def.1 hlt; dsimp [t0]; omega
    set S0 := θ2s (Function.update uw0 kθ ⟨t0 + 1, ht0_1⟩) - θ2s (Function.update uw0 kθ ⟨t0, by omega⟩)
    have hS0_pos : 0 < S0 := hstep_pos uw0 ⟨t0, by omega⟩ ht0_1
    have hdiff_ge_S0 : S0 ≤ θ2s uW - θ2s uw0 := by
      have hW_upd : uW = Function.update uw0 kθ (oddEmb kθ (W kθ)) := by
        funext i; by_cases hi : i = kθ
        · subst hi; simp [uW]
        · simp [uW, uw0, hi, hsame i hi]
      have hw0_upd : uw0 = Function.update uw0 kθ ⟨t0, by omega⟩ := by
        funext i; by_cases hi : i = kθ
        · subst hi; simp only [Function.update_self, uw0, ht0_eq]
        · simp [hi]
      have h1 : θ2s (Function.update uw0 kθ ⟨t0 + 1, ht0_1⟩) < θ2s uW := by
        rw [hW_upd]; exact hlex_kθ _ _ (by apply Fin.lt_def.2; simp [t0, oddEmb]; have := Fin.lt_def.1 hlt; omega)
      dsimp [S0]; rw [← hw0_upd]; linarith
    have hmid1_lt : θ2s (Function.update topPt kθ ⟨t0 + 1, ht0_1⟩) < θ2s uW :=
      hlex_kθ _ _ (by apply Fin.lt_def.2; simp [t0, uW, oddEmb]; have := Fin.lt_def.1 hlt; omega)
    have hdec1 : ∀ r : ℕ, (hr : t0 + 2 + r < 2 * M3 + 1) →
        θ2s (Function.update topPt kθ ⟨t0 + 2 + r, hr⟩) -
          θ2s (Function.update topPt kθ ⟨t0 + 1 + r, by omega⟩) ≤
        (1 / 4 : T.carrier) ^ (r + 1) * S0 := by
      intro r hr
      induction r with
      | zero =>
        have h4 := hshrink uw0 topPt ⟨t0, by omega⟩ ht0_1 hr
        have h4' : (4 : T.carrier) *
            (θ2s (Function.update topPt kθ ⟨t0 + 2, hr⟩) -
              θ2s (Function.update topPt kθ ⟨t0 + 1, ht0_1⟩)) ≤ S0 := h4
        linarith
      | succ r ihr =>
        have hr' : t0 + 2 + r < 2 * M3 + 1 := by omega
        have hprev_r := ihr hr'
        have h4 := hshrink topPt topPt ⟨t0 + 1 + r, by omega⟩ (by omega : (t0 + 1 + r) + 1 < 2 * M3 + 1)
          (by omega : (t0 + 1 + r) + 2 < 2 * M3 + 1)
        have he1 : (⟨(t0 + 1 + r) + 2, by omega⟩ : Fin (2 * M3 + 1)) = ⟨t0 + 2 + (r + 1), hr⟩ :=
          Fin.ext (show (t0 + 1 + r) + 2 = t0 + 2 + (r + 1) by omega)
        have he2 : (⟨(t0 + 1 + r) + 1, by omega⟩ : Fin (2 * M3 + 1)) = ⟨t0 + 1 + (r + 1), by omega⟩ :=
          Fin.ext (show (t0 + 1 + r) + 1 = t0 + 1 + (r + 1) by omega)
        have he3 : (⟨(t0 + 1 + r) + 1, by omega⟩ : Fin (2 * M3 + 1)) = ⟨t0 + 2 + r, hr'⟩ :=
          Fin.ext (show (t0 + 1 + r) + 1 = t0 + 2 + r by omega)
        have h4' : (4 : T.carrier) *
            (θ2s (Function.update topPt kθ ⟨t0 + 2 + (r + 1), hr⟩) -
              θ2s (Function.update topPt kθ ⟨t0 + 1 + (r + 1), by omega⟩)) ≤
            θ2s (Function.update topPt kθ ⟨t0 + 2 + r, hr'⟩) -
              θ2s (Function.update topPt kθ ⟨t0 + 1 + r, by omega⟩) := by
          rw [← he1, ← he2, ← he3]; exact h4
        have hpow : (1 / 4 : T.carrier) ^ (r + 1 + 1) = (1 / 4 : T.carrier) * (1 / 4 : T.carrier) ^ (r + 1) := by
          rw [pow_succ]; ring
        rw [hpow]; linarith
    have hgeom_sum : ∀ m : ℕ, (hm : t0 + 1 + m < 2 * M3 + 1) →
        θ2s (Function.update topPt kθ ⟨t0 + 1 + m, hm⟩) -
          θ2s (Function.update topPt kθ ⟨t0 + 1, ht0_1⟩) ≤
        (1 / 3 : T.carrier) * (1 - (1 / 4 : T.carrier) ^ m) * S0 := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ihm =>
        have hprev := ihm (by omega)
        have hlast := hdec1 m (by omega : t0 + 2 + m < 2 * M3 + 1)
        have he : (⟨t0 + 2 + m, by omega⟩ : Fin (2 * M3 + 1)) = ⟨t0 + 1 + (m + 1), hm⟩ :=
          Fin.ext (show t0 + 2 + m = t0 + 1 + (m + 1) by omega)
        rw [he] at hlast
        have halg : (1 / 3 : T.carrier) * (1 - (1 / 4 : T.carrier) ^ m) * S0 +
            (1 / 4 : T.carrier) ^ (m + 1) * S0 =
            (1 / 3 : T.carrier) * (1 - (1 / 4 : T.carrier) ^ (m + 1)) * S0 := by rw [pow_succ]; ring
        linarith
    have htop_upd : topPt = Function.update topPt kθ ⟨2 * M3, by omega⟩ := by
      funext i; by_cases hi : i = kθ <;> simp [topPt, hi]
    have htop_bound := hgeom_sum (2 * M3 - (t0 + 1)) (by omega)
    have hupd_eq : Function.update topPt kθ ⟨t0 + 1 + (2 * M3 - (t0 + 1)), by omega⟩ = topPt := by
      conv_rhs => rw [htop_upd]
      congr 1; exact Fin.ext (show t0 + 1 + (2 * M3 - (t0 + 1)) = 2 * M3 by dsimp [t0]; have := (w0 kθ).2; omega)
    rw [hupd_eq] at htop_bound
    have hpow_nn : (0 : T.carrier) ≤ (1 / 4 : T.carrier) ^ (2 * M3 - (t0 + 1)) := by positivity
    have htop_W_le : θ2s topPt - θ2s uW ≤ S0 := by nlinarith
    have h12 : (2 : T.carrier) ≤ ((12 * M3 : ℕ) : T.carrier) := by
      have : 2 ≤ 12 * M3 := by omega
      exact_mod_cast this
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    constructor <;> nlinarith
  · refine ⟨θ2s botPt, hθ2s_bd botPt, fun w0 W hsame hlt => ?_⟩
    let uw0 : Fin 4 → Fin (2 * M3 + 1) := fun i => oddEmb i (w0 i)
    let uW : Fin 4 → Fin (2 * M3 + 1) := fun i => oddEmb i (W i)
    have hbot_lt_w0 : θ2s botPt < θ2s uw0 := hlex_kθ botPt uw0 (by apply Fin.lt_def.2; simp [botPt, uw0, oddEmb])
    have hw0_lt_W : θ2s uw0 < θ2s uW := hlex_kθ uw0 uW (hodd_mono kθ hlt)
    let tW : ℕ := 2 * (W kθ).1 + 1
    have htW_eq : oddEmb kθ (W kθ) = ⟨tW, by dsimp [tW]; have := (W kθ).2; omega⟩ := by
      simp [oddEmb, tW]
    have htW_ge : 2 ≤ tW := by dsimp [tW]; have := Fin.lt_def.1 hlt; omega
    have htW_lt : tW < 2 * M3 + 1 := by dsimp [tW]; have := (W kθ).2; omega
    set SW := θ2s (Function.update uW kθ ⟨tW, htW_lt⟩) - θ2s (Function.update uW kθ ⟨tW - 1, by omega⟩)
    have hSW_pos : 0 < SW := by
      dsimp [SW]
      have h1 := hstep_pos uW ⟨tW - 1, by omega⟩ (by dsimp [tW]; omega)
      have heq : (⟨tW - 1 + 1, by dsimp [tW]; omega⟩ : Fin (2 * M3 + 1)) = ⟨tW, htW_lt⟩ :=
        Fin.ext (show tW - 1 + 1 = tW by omega)
      rwa [heq] at h1
    have hdiff_ge_SW : SW ≤ θ2s uW - θ2s uw0 := by
      have huW_upd : uW = Function.update uW kθ ⟨tW, htW_lt⟩ := by
        funext i; by_cases hi : i = kθ
        · subst hi; simp only [Function.update_self, uW, htW_eq]
        · simp [hi]
      have hmid_gt : θ2s uw0 < θ2s (Function.update uW kθ ⟨tW - 1, by omega⟩) :=
        hlex_kθ uw0 _ (by apply Fin.lt_def.2; simp [uw0, tW, oddEmb]; have := Fin.lt_def.1 hlt; omega)
      dsimp [SW]; rw [← huW_upd]; linarith
    have hdec_grow : ∀ r : ℕ, (hr : r + 1 ≤ tW - 1) →
        θ2s (Function.update botPt kθ ⟨tW - 1 - r, by omega⟩) -
          θ2s (Function.update botPt kθ ⟨tW - 1 - (r + 1), by omega⟩) ≤
        (1 / 4 : T.carrier) ^ (r + 1) * SW := by
      intro r hr
      induction r with
      | zero =>
        have h4 := hgrow botPt uW ⟨tW - 2, by omega⟩ (by omega : tW - 2 + 1 < 2 * M3 + 1)
          (by omega : tW - 2 + 2 < 2 * M3 + 1)
        have he1 : (⟨tW - 2 + 1, by omega⟩ : Fin (2 * M3 + 1)) = ⟨tW - 1, by omega⟩ :=
          Fin.ext (show tW - 2 + 1 = tW - 1 by omega)
        have he2 : (⟨tW - 2 + 2, by omega⟩ : Fin (2 * M3 + 1)) = ⟨tW, htW_lt⟩ :=
          Fin.ext (show tW - 2 + 2 = tW by omega)
        have h4' : (4 : T.carrier) *
            (θ2s (Function.update botPt kθ ⟨tW - 1, by omega⟩) -
              θ2s (Function.update botPt kθ ⟨tW - 2, by omega⟩)) ≤ SW := by
          dsimp [SW]; rw [← he1, ← he2]; exact h4
        have hsub0 : (⟨tW - 1 - 0, by omega⟩ : Fin (2 * M3 + 1)) = ⟨tW - 1, by omega⟩ :=
          Fin.ext (show tW - 1 - 0 = tW - 1 by omega)
        have hsub1 : (⟨tW - 1 - 1, by omega⟩ : Fin (2 * M3 + 1)) = ⟨tW - 2, by omega⟩ :=
          Fin.ext (show tW - 1 - 1 = tW - 2 by omega)
        rw [hsub0, hsub1]; linarith
      | succ r ihr =>
        have hprev := ihr (by omega)
        have h4 := hgrow botPt botPt ⟨tW - 1 - (r + 2), by omega⟩
          (by omega : tW - 1 - (r + 2) + 1 < 2 * M3 + 1)
          (by omega : tW - 1 - (r + 2) + 2 < 2 * M3 + 1)
        have he1 : (⟨tW - 1 - (r + 2) + 1, by omega⟩ : Fin (2 * M3 + 1)) =
            ⟨tW - 1 - (r + 1), by omega⟩ :=
          Fin.ext (show tW - 1 - (r + 2) + 1 = tW - 1 - (r + 1) by omega)
        have he2 : (⟨tW - 1 - (r + 2) + 2, by omega⟩ : Fin (2 * M3 + 1)) =
            ⟨tW - 1 - r, by omega⟩ :=
          Fin.ext (show tW - 1 - (r + 2) + 2 = tW - 1 - r by omega)
        have h4' : (4 : T.carrier) *
            (θ2s (Function.update botPt kθ ⟨tW - 1 - (r + 1), by omega⟩) -
              θ2s (Function.update botPt kθ ⟨tW - 1 - (r + 2), by omega⟩)) ≤
            θ2s (Function.update botPt kθ ⟨tW - 1 - r, by omega⟩) -
              θ2s (Function.update botPt kθ ⟨tW - 1 - (r + 1), by omega⟩) := by
          rw [← he1, ← he2]; exact h4
        have hpow : (1 / 4 : T.carrier) ^ (r + 1 + 1) = (1 / 4 : T.carrier) * (1 / 4 : T.carrier) ^ (r + 1) := by
          rw [pow_succ]; ring
        rw [hpow]; linarith
    have hgeom_grow : ∀ m : ℕ, (hm : m ≤ tW - 1) →
        θ2s (Function.update botPt kθ ⟨tW - 1, by omega⟩) -
          θ2s (Function.update botPt kθ ⟨tW - 1 - m, by omega⟩) ≤
        (1 / 3 : T.carrier) * (1 - (1 / 4 : T.carrier) ^ m) * SW := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ihm =>
        have hprev := ihm (by omega)
        have hlast := hdec_grow m hm
        have halg : (1 / 3 : T.carrier) * (1 - (1 / 4 : T.carrier) ^ m) * SW +
            (1 / 4 : T.carrier) ^ (m + 1) * SW =
            (1 / 3 : T.carrier) * (1 - (1 / 4 : T.carrier) ^ (m + 1)) * SW := by rw [pow_succ]; ring
        linarith
    have hw0_lt_mid : θ2s uw0 < θ2s (Function.update botPt kθ ⟨tW - 1, by omega⟩) :=
      hlex_kθ uw0 _ (by apply Fin.lt_def.2; simp [uw0, tW, oddEmb]; have := Fin.lt_def.1 hlt; omega)
    have hbot_upd : Function.update botPt kθ ⟨tW - 1 - (tW - 1), by omega⟩ = botPt := by
      funext i; by_cases hi : i = kθ
      · subst hi; simp [botPt]
      · simp [hi]
    have hg := hgeom_grow (tW - 1) le_rfl
    rw [hbot_upd] at hg
    have hpow_nn : (0 : T.carrier) ≤ (1 / 4 : T.carrier) ^ (tW - 1) := by positivity
    have hbound_w0 : θ2s uw0 - θ2s botPt ≤ SW := by nlinarith
    have h12 : (2 : T.carrier) ≤ ((12 * M3 : ℕ) : T.carrier) := by
      have : 2 ≤ 12 * M3 := by omega
      exact_mod_cast this
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    constructor <;> nlinarith

/-! ### Part 6: Theorem 5.11 — Complete Refutation of Case 2 (`thm:case2`) -/

/-- **Theorem 5.11 (Finite Refutation of Strong Diagonal Dilation over EVERY `T : UltraTree`)**. -/
theorem thm_5_11_case2_finite :
    ∃ (M_C2 Λ_C2 : ℕ), 2 ≤ M_C2 ∧ 1 ≤ Λ_C2 ∧
      ∀ (T : UltraTree) (E : (Fin 4 → Fin M_C2) → ShapeEllipseU T),
        (∀ x y, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet) →
        (∀ (x : Fin 4 → Fin M_C2) (hx : ∀ i, (x i).1 + 1 < M_C2),
          DilatesBy (E x) (E (fun i => ⟨(x i).1 + 1, hx i⟩)) (Λ_C2 : T.carrier)) →
        False := by
  obtain ⟨M3, hM3, close_M3⟩ := close_M3_core
  obtain ⟨M2, hM2⟩ := lem_2_6_lex_ramsey_ultra 4 (2 * M3 + 1) 4 (by decide) (by omega) (by norm_num)
  obtain ⟨M_C2, hMC2⟩ := product_ramsey_kbox 4 1 16 M2 (by decide)
  have hM3_le : 2 * M3 + 1 ≤ M2 := by
    obtain ⟨ι', _, _, hmono', _⟩ := hM2 .real (fun _ => (0 : ℝ))
    have hcard := Fintype.card_le_of_injective _ (hmono' 0).injective
    simp only [Fintype.card_fin] at hcard; exact hcard
  have hM2_le : M2 ≤ M_C2 := by
    obtain ⟨ι, _, hmono, _⟩ := hMC2 (fun _ => 0)
    have hcard := Fintype.card_le_of_injective _ (hmono 0).injective
    simp only [Fintype.card_fin] at hcard; exact hcard
  let Λ_C2 : ℕ := 96 * M3 + 25
  refine ⟨M_C2, Λ_C2, by omega, by dsimp [Λ_C2]; omega, ?_⟩
  intro T E hord hstep
  classical
  let θ_raw : (Fin 4 → Fin M_C2) → T.carrier := fun x =>
    Classical.choose (exists_principal_angle_Ico T (E x))
  have hθ_raw : ∀ x, 0 ≤ θ_raw x ∧ θ_raw x < piU T ∧
      (E x).halfWidth (cosU T (θ_raw x), sinU T (θ_raw x)) = (E x).aMax ∧
      (E x).halfWidth (-sinU T (θ_raw x), cosU T (θ_raw x)) = (E x).aMin :=
    fun x => Classical.choose_spec (exists_principal_angle_Ico T (E x))
  let arcIdx : T.carrier → Fin 8 := fun θ =>
    if θ < piU T / 8 then 0
    else if θ < 2 * piU T / 8 then 1
    else if θ < 3 * piU T / 8 then 2
    else if θ < 4 * piU T / 8 then 3
    else if θ < 5 * piU T / 8 then 4
    else if θ < 6 * piU T / 8 then 5
    else if θ < 7 * piU T / 8 then 6
    else 7
  have harc_bounds : ∀ θ : T.carrier, 0 ≤ θ → θ < piU T →
      ((arcIdx θ).1 : T.carrier) * (piU T / 8) ≤ θ ∧
      θ ≤ (((arcIdx θ).1 : T.carrier) + 1) * (piU T / 8) := by
    intro θ h0 hlt
    have hpi : 0 < piU T := piU_pos T
    dsimp only [arcIdx]
    split_ifs <;> (try norm_num) <;> constructor <;> linarith
  let col16 : (Fin 4 → Fin 1 → Fin M_C2) → Fin 16 := fun box =>
    let x : Fin 4 → Fin M_C2 := fun i => box i 0
    let isNeedle : ℕ := if (E x).aMax ≤ 10 * (E x).aMin then 0 else 1
    let a : Fin 8 := arcIdx (θ_raw x)
    ⟨8 * isNeedle + a.1, by have := a.2; dsimp [isNeedle]; split_ifs <;> omega⟩
  obtain ⟨ι1, cStar, hmono1, hcol1⟩ := hMC2 col16
  let E1 : (Fin 4 → Fin M2) → ShapeEllipseU T := fun x => E (fun i => ι1 i (x i))
  have hord1 : ∀ x y, x ≤ y ↔ (E1 x).toSet ⊆ (E1 y).toSet := fun x y => by
    rw [← hord]; exact ⟨fun h i => (hmono1 i).monotone (h i), fun h i => (hmono1 i).le_iff_le.1 (h i)⟩
  have hstep1 := dil_subgrid hord hstep ι1 hmono1
  have hcol1_pt : ∀ x : Fin 4 → Fin M2, col16 (fun i _ => ι1 i (x i)) = cStar := fun x =>
    hcol1 (fun i _ => x i) (fun _ a b hab => absurd (Fin.eq_zero a ▸ Fin.eq_zero b ▸ hab) (lt_irrefl _))
  by_cases hround : cStar.1 < 8
  · -- Round case: `aMax ≤ 10 * aMin` on all of `[M3]^4`
    let embR : Fin 4 → Fin M3 → Fin M2 := fun _ t => ⟨t.1, by have := t.2; omega⟩
    let E3 : (Fin 4 → Fin M3) → ShapeEllipseU T := fun x => E1 (fun i => embR i (x i))
    have hord3 : ∀ x y, x ≤ y ↔ (E3 x).toSet ⊆ (E3 y).toSet := fun x y => by
      rw [← hord1]
      exact ⟨fun h i => Fin.le_def.2 (Fin.le_def.1 (h i)), fun h i => Fin.le_def.2 (Fin.le_def.1 (h i))⟩
    have hstep3 := dil_subgrid hord1 hstep1 embR (fun _ _ _ h => h)
    let θ3 : (Fin 4 → Fin M3) → T.carrier := fun x => θ_raw (fun i => ι1 i (embR i (x i)))
    refine close_M3 T E3 hord3 hstep3 θ3
      (fun x => ⟨(hθ_raw _).2.2.1, (hθ_raw _).2.2.2⟩) 0 false (fun w0 W hW => ?_)
    simp only [Bool.false_eq_true, ↓reduceIte] at hW
    rw [hW]
    have hle10 : (E3 w0).aMax ≤ 10 * (E3 w0).aMin := by
      by_contra hgt
      have hv := congrArg Fin.val (hcol1_pt (fun i => embR i (w0 i)))
      simp only [col16, E3, E1, hgt, ↓reduceIte] at hv
      omega
    have hsin_le : |sinU T (θ3 w0)| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [cosU_sq_add_sinU_sq T (θ3 w0), sq_nonneg (cosU T (θ3 w0))]
    have h1 : (E3 w0).aMax * |sinU T (θ3 w0)| ≤ ((24 * M3 + 10 : ℕ) : T.carrier) * (E3 w0).aMin := by
      have hle_mul := mul_le_mul_of_nonneg_left hsin_le (le_of_lt (aMax_pos T (E3 w0)))
      have h10le : (10 : T.carrier) ≤ ((24 * M3 + 10 : ℕ) : T.carrier) := by
        exact_mod_cast (show 10 ≤ 24 * M3 + 10 by omega)
      calc (E3 w0).aMax * |sinU T (θ3 w0)| ≤ (E3 w0).aMax := by linarith
        _ ≤ 10 * (E3 w0).aMin := hle10
        _ ≤ ((24 * M3 + 10 : ℕ) : T.carrier) * (E3 w0).aMin :=
            mul_le_mul_of_nonneg_right h10le (le_of_lt (aMin_pos T _))
    exact ⟨h1, h1⟩
  · -- Needle case: rotate arc midpoint to `0` so `|θ1r| ≤ π / 16`, then Lex-Ramsey (`C' = 4`)
    let cArc : ℕ := cStar.1 - 8
    let θ_mid : T.carrier := ((cArc : T.carrier) + 1 / 2) * (piU T / 8)
    let E1r : (Fin 4 → Fin M2) → ShapeEllipseU T := fun x => (E1 x).rotate (-θ_mid)
    let θ1r : (Fin 4 → Fin M2) → T.carrier := fun x => θ_raw (fun i => ι1 i (x i)) - θ_mid
    have hθ1r_bd : ∀ x, |θ1r x| ≤ piU T / 16 := fun x => by
      have hcol := congrArg Fin.val (hcol1_pt x)
      have hgt10 : ¬ ((E1 x).aMax ≤ 10 * (E1 x).aMin) := fun hle => by
        simp only [col16, E1, hle, ↓reduceIte] at hcol
        have := (arcIdx (θ_raw (fun i => ι1 i (x i)))).2; omega
      simp only [col16, E1, hgt10, ↓reduceIte] at hcol
      have harc_eq : (arcIdx (θ_raw (fun i => ι1 i (x i)))).1 = cArc := by omega
      have hbd := harc_bounds (θ_raw (fun i => ι1 i (x i))) (hθ_raw _).1 (hθ_raw _).2.1
      rw [harc_eq] at hbd
      dsimp only [θ1r, θ_mid]
      rw [abs_le]; constructor <;> linarith
    have hθ1r_ax : ∀ x, (E1r x).halfWidth (cosU T (θ1r x), sinU T (θ1r x)) = (E1r x).aMax ∧
        (E1r x).halfWidth (-sinU T (θ1r x), cosU T (θ1r x)) = (E1r x).aMin := fun x => by
      simpa [E1r, θ1r, sub_eq_add_neg] using
        rotate_principal_axes (E1 x) (θ_raw (fun i => ι1 i (x i))) (-θ_mid)
          (hθ_raw _).2.2.1 (hθ_raw _).2.2.2
    have hord1r : ∀ x y, x ≤ y ↔ (E1r x).toSet ⊆ (E1r y).toSet := fun x y => by
      rw [rotate_subset_iff]; exact hord1 x y
    have hstep1r : ∀ (x : Fin 4 → Fin M2) (hx : ∀ i, (x i).1 + 1 < M2),
        DilatesBy (E1r x) (E1r (fun i => ⟨(x i).1 + 1, hx i⟩)) (Λ_C2 : T.carrier) := fun x hx =>
      dilatesBy_affineMap (hstep1 x hx) _ _ _ _ _ _ _
    obtain ⟨ι2, actθ, σθ, hmono2, _, hσθ, _, hdepθ, hlexθ, hstepθ⟩ := hM2 T θ1r
    let E2 : (Fin 4 → Fin (2 * M3 + 1)) → ShapeEllipseU T := fun x => E1r (fun i => ι2 i (x i))
    let θ2 : (Fin 4 → Fin (2 * M3 + 1)) → T.carrier := fun x => θ1r (fun i => ι2 i (x i))
    have hord2 : ∀ x y, x ≤ y ↔ (E2 x).toSet ⊆ (E2 y).toSet := fun x y => by
      rw [← hord1r]
      exact ⟨fun h i => (hmono2 i).monotone (h i), fun h i => (hmono2 i).le_iff_le.1 (h i)⟩
    have hstep2 := dil_subgrid hord1r hstep1r ι2 hmono2
    cases hactθ : actθ with
    | nil =>
      let x00 : Fin 4 → Fin (2 * M3 + 1) := fun _ => ⟨0, by omega⟩
      let θ0 := θ2 x00
      let embC : Fin 4 → Fin M3 → Fin (2 * M3 + 1) := fun _ t => ⟨t.1, by have := t.2; omega⟩
      let E3 : (Fin 4 → Fin M3) → ShapeEllipseU T := fun x => (E2 (fun i => embC i (x i))).rotate (-θ0)
      have hord3 : ∀ x y, x ≤ y ↔ (E3 x).toSet ⊆ (E3 y).toSet := fun x y => by
        rw [rotate_subset_iff, ← hord2]
        exact ⟨fun h i => Fin.le_def.2 (Fin.le_def.1 (h i)), fun h i => Fin.le_def.2 (Fin.le_def.1 (h i))⟩
      have hstep3 : ∀ (x : Fin 4 → Fin M3) (hx : ∀ i, (x i).1 + 1 < M3),
          DilatesBy (E3 x) (E3 (fun i => ⟨(x i).1 + 1, hx i⟩)) (Λ_C2 : T.carrier) := fun x hx =>
        dilatesBy_affineMap (dil_subgrid hord2 hstep2 embC (fun _ _ _ h => h) x hx) _ _ _ _ _ _ _
      refine close_M3 T E3 hord3 hstep3 (fun _ => 0) (fun x => ?_) 0 false (fun w0 W _ => ?_)
      · have heqθ : θ2 (fun i => embC i (x i)) = θ0 :=
          hdepθ _ x00 (fun _ hk => by simp [hactθ] at hk)
        have hax := hθ1r_ax (fun i => ι2 i (embC i (x i)))
        have hrot := rotate_principal_axes (E2 (fun i => embC i (x i))) (θ2 (fun i => embC i (x i))) (-θ0)
          hax.1 hax.2
        have hzero : θ2 (fun i => embC i (x i)) + -θ0 = 0 := by rw [heqθ]; ring
        simpa [E3, hzero] using hrot
      · have hs0 : sinU T 0 = 0 := by
          simpa [sinU, Real.sin_zero, map_zero] using lift1_ofReal Real.sin T 0
        rw [hs0, abs_zero, mul_zero]
        have hnn : 0 ≤ ((24 * M3 + 10 : ℕ) : T.carrier) * (E3 W).aMin :=
          mul_nonneg (Nat.cast_nonneg _) (le_of_lt (aMin_pos T _))
        exact ⟨hnn, hnn⟩
    | cons kθ restθ =>
      let sgn : T.carrier := σθ kθ
      have hsgn : sgn = 1 ∨ sgn = -1 := hσθ kθ
      let E2s : (Fin 4 → Fin (2 * M3 + 1)) → ShapeEllipseU T := fun x =>
        (E2 x).affineMap 1 0 0 sgn 0 0 (by rcases hsgn with h | h <;> rw [h] <;> norm_num)
      let θ2s : (Fin 4 → Fin (2 * M3 + 1)) → T.carrier := fun x => sgn * θ2 x
      have hθ2s_bd : ∀ x, |θ2s x| ≤ piU T / 16 := fun x => by
        dsimp [θ2s]; rw [abs_mul]
        have hs1 : |sgn| = 1 := by rcases hsgn with h | h <;> rw [h] <;> simp
        rw [hs1, one_mul]; exact hθ1r_bd _
      have hθ2s_ax : ∀ x, (E2s x).halfWidth (cosU T (θ2s x), sinU T (θ2s x)) = (E2s x).aMax ∧
          (E2s x).halfWidth (-sinU T (θ2s x), cosU T (θ2s x)) = (E2s x).aMin := fun x => by
        have hax := hθ1r_ax (fun i => ι2 i (x i))
        have htr : (E2s x).trace = (E2 x).trace ∧ (E2s x).det = (E2 x).det := by
          have hs2 : sgn ^ 2 = 1 := by rcases hsgn with h | h <;> rw [h] <;> ring
          constructor
          · simp only [E2s, affineMap, trace, hs2]; ring
          · simp only [E2s, affineMap_det]
            have : (1 * sgn - 0 * 0) ^ 2 = 1 := by rw [mul_zero, sub_zero, one_mul, hs2]
            rw [this, one_mul]
        have hdisc : ∀ f : ShapeEllipseU T, (f.s11 - f.s22) ^ 2 + 4 * f.s12 ^ 2 = f.trace ^ 2 - 4 * f.det :=
          fun f => by simp only [trace, det]; ring
        have haMax_eq : (E2s x).aMax = (E2 x).aMax := by simp only [aMax, hdisc, htr.1, htr.2]
        have haMin_eq : (E2s x).aMin = (E2 x).aMin := by simp only [aMin, hdisc, htr.1, htr.2]
        rw [haMax_eq, haMin_eq]
        rcases hsgn with h1 | hm1
        · have heq : E2s x = E2 x := by apply ShapeEllipseU.ext <;> simp [E2s, affineMap, h1]
          have hθeq : θ2s x = θ2 x := by simp [θ2s, h1]
          rw [heq, hθeq]; exact hax
        · have hθeq : θ2s x = -θ2 x := by simp [θ2s, hm1]
          rw [hθeq, cosU_neg, sinU_neg]
          constructor
          · rw [← hax.1]; simp only [E2s, affineMap, halfWidth, quadForm, hm1]; congr 1; ring
          · rw [← hax.2]; simp only [E2s, affineMap, halfWidth, quadForm, hm1]; congr 1; ring
      have hord2s : ∀ x y, x ≤ y ↔ (E2s x).toSet ⊆ (E2s y).toSet := fun x y => by
        rw [affineMap_subset_iff]; exact hord2 x y
      have hstep2s : ∀ (x : Fin 4 → Fin (2 * M3 + 1)) (hx : ∀ i, (x i).1 + 1 < 2 * M3 + 1),
          DilatesBy (E2s x) (E2s (fun i => ⟨(x i).1 + 1, hx i⟩)) (Λ_C2 : T.carrier) := fun x hx =>
        dilatesBy_affineMap (hstep2 x hx) _ _ _ _ _ _ _
      have hlex_kθ : ∀ x y : Fin 4 → Fin (2 * M3 + 1), x kθ < y kθ → θ2s x < θ2s y := by
        intro x y hxy
        rcases hsgn with h1 | hm1
        · simpa [θ2s, h1] using hlexθ x y kθ (by rw [hactθ]; simp)
            (fun q hq => by rw [hactθ] at hq; simp at hq) (Or.inl ⟨h1, hxy⟩)
        · have h := hlexθ y x kθ (by rw [hactθ]; simp)
            (fun q hq => by rw [hactθ] at hq; simp at hq) (Or.inr ⟨hm1, hxy⟩)
          simp only [θ2s, hm1, neg_mul, one_mul]; linarith
      obtain ⟨hstep_pos, h3cases⟩ := hstepθ kθ restθ hactθ
      have hstep_eq : ∀ (x : Fin 4 → Fin (2 * M3 + 1)) (t : Fin (2 * M3 + 1)) (ht : t.1 + 1 < 2 * M3 + 1),
          σθ kθ * (θ1r (fun i => ι2 i (Function.update x kθ ⟨t.1 + 1, ht⟩ i)) -
            θ1r (fun i => ι2 i (Function.update x kθ t i))) =
          θ2s (Function.update x kθ ⟨t.1 + 1, ht⟩) - θ2s (Function.update x kθ t) := fun x t ht => by
        dsimp only [θ2s, θ2, sgn]; ring
      have h3cases' :
          (∃ Δ : T.carrier, 0 < Δ ∧ ∀ x t ht,
            Δ ≤ θ2s (Function.update x kθ ⟨t.1 + 1, ht⟩) - θ2s (Function.update x kθ t) ∧
            θ2s (Function.update x kθ ⟨t.1 + 1, ht⟩) - θ2s (Function.update x kθ t) ≤ 6 * Δ) ∨
          (∀ x x' t (ht1 : t.1 + 1 < 2 * M3 + 1) (ht2 : t.1 + 2 < 2 * M3 + 1),
            4 * (θ2s (Function.update x' kθ ⟨t.1 + 2, ht2⟩) - θ2s (Function.update x' kθ ⟨t.1 + 1, ht1⟩)) ≤
            θ2s (Function.update x kθ ⟨t.1 + 1, ht1⟩) - θ2s (Function.update x kθ t)) ∨
          (∀ x x' t (ht1 : t.1 + 1 < 2 * M3 + 1) (ht2 : t.1 + 2 < 2 * M3 + 1),
            4 * (θ2s (Function.update x kθ ⟨t.1 + 1, ht1⟩) - θ2s (Function.update x kθ t)) ≤
            θ2s (Function.update x' kθ ⟨t.1 + 2, ht2⟩) - θ2s (Function.update x' kθ ⟨t.1 + 1, ht1⟩)) := by
        rcases h3cases with ⟨Δ, hΔ, h⟩ | h | h
        · left; exact ⟨Δ, hΔ, fun x t ht => by have hx := h x t ht; dsimp only at hx; rwa [hstep_eq] at hx⟩
        · right; left; intro x x' t ht1 ht2
          have hx := h x x' t ht1 ht2; dsimp only at hx
          rw [hstep_eq x' ⟨t.1 + 1, ht1⟩ ht2, hstep_eq x t ht1, map_ofNat] at hx; exact hx
        · right; right; intro x x' t ht1 ht2
          have hx := h x x' t ht1 ht2; dsimp only at hx
          rw [hstep_eq x t ht1, hstep_eq x' ⟨t.1 + 1, ht1⟩ ht2, map_ofNat] at hx; exact hx
      obtain ⟨θstar, _hθstar_bd, hθstar_ratio⟩ :=
        exists_needle_pivot hM3 kθ θ2s hθ2s_bd hlex_kθ (fun x t ht => by
          have hx := hstep_pos x t ht; dsimp only at hx; rwa [hstep_eq] at hx) h3cases'
      let oddEmb : Fin 4 → Fin M3 → Fin (2 * M3 + 1) := fun i t =>
        if i = kθ then ⟨2 * t.1 + 1, by have := t.2; omega⟩ else ⟨t.1, by have := t.2; omega⟩
      have hodd_mono : ∀ i, StrictMono (oddEmb i) := fun i a b hab => by
        by_cases hi : i = kθ
        · simp only [oddEmb, hi, ↓reduceIte]
          exact Fin.lt_def.2 (show 2 * a.1 + 1 < 2 * b.1 + 1 by have := Fin.lt_def.1 hab; omega)
        · simp only [oddEmb, hi, ↓reduceIte]; exact hab
      let E3 : (Fin 4 → Fin M3) → ShapeEllipseU T := fun x =>
        (E2s (fun i => oddEmb i (x i))).rotate (-θstar)
      let θ3 : (Fin 4 → Fin M3) → T.carrier := fun x =>
        θ2s (fun i => oddEmb i (x i)) - θstar
      have hord3 : ∀ x y, x ≤ y ↔ (E3 x).toSet ⊆ (E3 y).toSet := fun x y => by
        rw [rotate_subset_iff, ← hord2s]
        exact ⟨fun h i => (hodd_mono i).monotone (h i), fun h i => (hodd_mono i).le_iff_le.1 (h i)⟩
      have hstep3 : ∀ (x : Fin 4 → Fin M3) (hx : ∀ i, (x i).1 + 1 < M3),
          DilatesBy (E3 x) (E3 (fun i => ⟨(x i).1 + 1, hx i⟩)) (Λ_C2 : T.carrier) := fun x hx =>
        dilatesBy_affineMap (dil_subgrid hord2s hstep2s oddEmb hodd_mono x hx) _ _ _ _ _ _ _
      have hθ3_ax : ∀ x, (E3 x).halfWidth (cosU T (θ3 x), sinU T (θ3 x)) = (E3 x).aMax ∧
          (E3 x).halfWidth (-sinU T (θ3 x), cosU T (θ3 x)) = (E3 x).aMin := fun x => by
        simpa [E3, θ3, sub_eq_add_neg] using
          rotate_principal_axes (E2s (fun i => oddEmb i (x i)))
            (θ2s (fun i => oddEmb i (x i))) (-θstar) (hθ2s_ax _).1 (hθ2s_ax _).2
      refine close_M3 T E3 hord3 hstep3 θ3 hθ3_ax kθ true (fun w0 W hW => ?_)
      simp only [↓reduceIte] at hW
      obtain ⟨hsame, hlt⟩ := hW
      have hrat := hθstar_ratio w0 W hsame hlt
      have hw0_le_W : w0 ≤ W := fun i => by
        by_cases hi : i = kθ
        · subst hi; exact le_of_lt hlt
        · rw [hsame i hi]
      have hang := (lem_5_10_angle_bound_ultra ((hord3 w0 W).1 hw0_le_W) (hθ3_ax w0).1 (hθ3_ax W).2).2.2
      have hdiff_eq : θ3 W - θ3 w0 = θ2s (fun i => oddEmb i (W i)) - θ2s (fun i => oddEmb i (w0 i)) := by
        dsimp [θ3]; ring
      have hdiff_bd : |θ3 W - θ3 w0| ≤ piU T / 4 := by
        rw [hdiff_eq]
        calc |θ2s (fun i => oddEmb i (W i)) - θ2s (fun i => oddEmb i (w0 i))|
            ≤ |θ2s (fun i => oddEmb i (W i))| + |θ2s (fun i => oddEmb i (w0 i))| := abs_sub _ _
          _ ≤ piU T / 16 + piU T / 16 := add_le_add (hθ2s_bd _) (hθ2s_bd _)
          _ ≤ piU T / 4 := by linarith [piU_pos T]
      have hdiff_pos : 0 ≤ θ3 W - θ3 w0 := by
        rw [hdiff_eq]; exact le_of_lt (sub_pos.2 (hlex_kθ _ _ (hodd_mono kθ hlt)))
      have hdiff_le : θ3 W - θ3 w0 ≤ 2 * |sinU T (θ3 W - θ3 w0)| := by
        have := abs_le_two_abs_sinU T (θ3 W - θ3 w0) hdiff_bd
        rwa [abs_of_nonneg hdiff_pos] at this
      have hscale : ((12 * M3 : ℕ) : T.carrier) * (θ3 W - θ3 w0) ≤
          ((24 * M3 + 10 : ℕ) : T.carrier) * |sinU T (θ3 W - θ3 w0)| := by
        have h1 := mul_le_mul_of_nonneg_left hdiff_le (Nat.cast_nonneg (12 * M3) : (0 : T.carrier) ≤ _)
        have h2 : ((12 * M3 : ℕ) : T.carrier) * 2 ≤ ((24 * M3 + 10 : ℕ) : T.carrier) := by
          have : 12 * M3 * 2 ≤ 24 * M3 + 10 := by omega
          exact_mod_cast this
        have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (sinU T (θ3 W - θ3 w0)))
        linarith
      constructor
      · calc (E3 w0).aMax * |sinU T (θ3 w0)|
            ≤ (E3 w0).aMax * |θ3 w0| := mul_le_mul_of_nonneg_left (abs_sinU_le T _) (le_of_lt (aMax_pos T _))
          _ ≤ (E3 w0).aMax * (((12 * M3 : ℕ) : T.carrier) * (θ3 W - θ3 w0)) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt (aMax_pos T _))
              rw [hdiff_eq]; exact hrat.1
          _ ≤ (E3 w0).aMax * (((24 * M3 + 10 : ℕ) : T.carrier) * |sinU T (θ3 W - θ3 w0)|) :=
              mul_le_mul_of_nonneg_left hscale (le_of_lt (aMax_pos T _))
          _ = ((24 * M3 + 10 : ℕ) : T.carrier) * ((E3 w0).aMax * |sinU T (θ3 W - θ3 w0)|) := by ring
          _ ≤ ((24 * M3 + 10 : ℕ) : T.carrier) * (E3 W).aMin :=
              mul_le_mul_of_nonneg_left hang (Nat.cast_nonneg _)
      · calc (E3 w0).aMax * |sinU T (θ3 W)|
            ≤ (E3 w0).aMax * |θ3 W| := mul_le_mul_of_nonneg_left (abs_sinU_le T _) (le_of_lt (aMax_pos T _))
          _ ≤ (E3 w0).aMax * (((12 * M3 : ℕ) : T.carrier) * (θ3 W - θ3 w0)) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt (aMax_pos T _))
              rw [hdiff_eq]; exact hrat.2
          _ ≤ (E3 w0).aMax * (((24 * M3 + 10 : ℕ) : T.carrier) * |sinU T (θ3 W - θ3 w0)|) :=
              mul_le_mul_of_nonneg_left hscale (le_of_lt (aMax_pos T _))
          _ = ((24 * M3 + 10 : ℕ) : T.carrier) * ((E3 w0).aMax * |sinU T (θ3 W - θ3 w0)|) := by ring
          _ ≤ ((24 * M3 + 10 : ℕ) : T.carrier) * (E3 W).aMin :=
              mul_le_mul_of_nonneg_left hang (Nat.cast_nonneg _)

/-- **Theorem 5.11 (Complete Case-2 Closure)**: Over ANY `T : UltraTree`, no 4D ellipse order
`E : (Fin 4 → ℕ) → ShapeEllipseU T` satisfies uniform diagonal dilation `Λ ≥ 6` at any fixed
stride `M₁ ≥ 1`. -/
theorem thm_5_11_case2_refutation {T : UltraTree} (E : (Fin 4 → ℕ) → ShapeEllipseU T)
    (hord : ∀ x y : Fin 4 → ℕ, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet)
    (M₁ : ℕ) (hM₁ : 1 ≤ M₁)
    (hCase2 : ∀ x : Fin 4 → ℕ, DilatesBy (E x) (E (fun i => x i + M₁)) 6) :
    False := by
  obtain ⟨M_C2, Λ_C2, _, _, hcontra⟩ := thm_5_11_case2_finite
  obtain ⟨k, hk1, hk_pow⟩ : ∃ k : ℕ, 1 ≤ k ∧ Λ_C2 ≤ 5 ^ k := by
    refine ⟨Λ_C2 + 1, Nat.succ_pos _, ?_⟩
    have h : ∀ m : ℕ, m ≤ 5 ^ m := fun m => by
      induction m with
      | zero => decide
      | succ m ih =>
        have h1 : 1 ≤ 5 ^ m := Nat.one_le_pow m 5 (by decide)
        rw [pow_succ]; omega
    exact le_trans (Nat.le_succ _) (h (Λ_C2 + 1))
  have h5k := dilatesBy_iter_five hCase2 k hk1
  let stride : ℕ := k * M₁
  have hstride : 1 ≤ stride := Nat.mul_pos hk1 hM₁
  let E' : (Fin 4 → Fin M_C2) → ShapeEllipseU T := fun x => E (fun i => stride * (x i).1)
  refine hcontra T E' ?_ ?_
  · intro x y
    rw [← hord]
    constructor
    · intro h i; exact Nat.mul_le_mul_left stride (Fin.le_def.1 (h i))
    · intro h i; exact Fin.le_def.2 (Nat.le_of_mul_le_mul_left (h i) hstride)
  · intro x hx
    have h1 := h5k (fun i => stride * (x i).1)
    have heq : (fun i => stride * (x i).1 + k * M₁) = fun i => stride * ((x i).1 + 1) := by
      funext i; dsimp [stride]; ring
    rw [heq] at h1
    have hcast : (Λ_C2 : T.carrier) ≤ (5 : T.carrier) ^ k := by exact_mod_cast hk_pow
    exact dilatesBy_mono h1 Set.Subset.rfl hcast

end EllipseOrders.Proofs
