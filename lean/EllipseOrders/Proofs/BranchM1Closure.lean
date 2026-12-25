module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.FullDiameterClosure
public import EllipseOrders.Proofs.SingleAxisWedges
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

noncomputable section

/-!
# Section 5.2: Closure of the Full-Diameter Regime for All `r ∈ {2, 3, 4}` (`thm:branchM1`)

Proves `thm_5_5_branchM1` unconditionally over every `T : UltraTree`:
no hierarchical 4D ellipse order `E : (Fin 4 → ℕ) → ShapeEllipseU T` with `r ∈ {2, 3, 4}`
exponential-area axes satisfies the Near-1 Maximal-Width Property of `lem_5_3_submult_ultra`.

Strategy:
1. Pass to the ultrapower `T* = .ultra (fun _ => T) defaultUltra` on a finite grid `[N]^4`
   where `1 - muMax(E*(a), E*(b))` is infinitesimal on every `2^4`-box.
2. Normalize `E*(top) = B²`, align `E*(0)`'s major axis horizontally, translate `E*(0)`'s
   infinitesimal center to `0`, and shrink by `(1 + |cx₀| + |cy₀|)⁻¹ ∈ 1 - m_{T*}` so every
   ellipse lies inside `B²` and contains `(±a₀, 0)` with `1 - a₀ ∈ m_{T*}`.
3. By `lem_5_2_clearance`, every single-lower-axis-vs-`x_3` non-inclusion witnesses at
   `st(z) = (±1, 0)`. An 8-color `2^4`-box Product Ramsey extraction gives a constant witness
   sign `χStar : Fin 3 → Bool`.
4. Dispatch the 3 cases:
   - `r ∈ {3, 4}` or (`r = 2` and `χStar 0 ≠ χStar 1`): restrict to 3D and apply `thm_5_4_w2a`
     directly in the global frame (reflecting `X ↦ -X` if needed).
   - `r = 2` and `χStar 0 = χStar 1`: reflect `X ↦ -X` if needed, apply lower-triangular
     `eastNorm` sending `E(2, 2, 1) ↦ unitDisk T*`, verify Case I (`nearDisk η`) and all 5
     angular witnesses in `[-1/4, 1/4]`, and invoke `thm_3_6_nonosc_full_diam`.
-/

namespace EllipseOrders.Proofs

open Filter UltraTree ShapeEllipseU

namespace BranchM1Closure

/-! ### Part 1: General `ShapeEllipseU` Affine, Principal-Axis, & `eastNorm` Helpers -/

/-- Equivalence of `p ∈ e.toSet` with the denominator-cleared quadratic inequality `≤ e.det`. -/
lemma mem_toSet_iff_le_det {T : UltraTree} (e : ShapeEllipseU T) (p : T.carrier × T.carrier) :
    p ∈ e.toSet ↔
    e.s22 * (p.1 - e.cx) ^ 2 - 2 * e.s12 * (p.1 - e.cx) * (p.2 - e.cy) +
      e.s11 * (p.2 - e.cy) ^ 2 ≤ e.det := by
  simp only [toSet, ellipseSetU, Set.mem_ofPred_eq]
  have hd : 0 < e.det := e.det_pos
  have hrew : e.s22 / e.det * (p.1 - e.cx) ^ 2 +
      2 * (-e.s12 / e.det) * (p.1 - e.cx) * (p.2 - e.cy) +
      e.s11 / e.det * (p.2 - e.cy) ^ 2 =
      (e.s22 * (p.1 - e.cx) ^ 2 - 2 * e.s12 * (p.1 - e.cx) * (p.2 - e.cy) +
        e.s11 * (p.2 - e.cy) ^ 2) / e.det := by
    field_simp [hd.ne']; ring
  rw [hrew, div_le_one hd]

/-- Exact membership transfer under `affineMap`. -/
lemma affineMap_mem_toSet_iff {T : UltraTree} (e : ShapeEllipseU T)
    (m11 m12 m21 m22 tx ty : T.carrier) (hdetM : m11 * m22 - m12 * m21 ≠ 0)
    (p : T.carrier × T.carrier) :
    (m11 * p.1 + m12 * p.2 + tx, m21 * p.1 + m22 * p.2 + ty) ∈
      (e.affineMap m11 m12 m21 m22 tx ty hdetM).toSet ↔ p ∈ e.toSet := by
  rw [mem_toSet_iff_le_det, mem_toSet_iff_le_det, affineMap_det]
  simp only [affineMap]
  set D := m11 * m22 - m12 * m21
  have hD2 : 0 < D ^ 2 := sq_pos_of_ne_zero hdetM
  have hqf :
      (e.s11 * m21 ^ 2 + 2 * e.s12 * m21 * m22 + e.s22 * m22 ^ 2) *
        (m11 * p.1 + m12 * p.2 + tx - (m11 * e.cx + m12 * e.cy + tx)) ^ 2 -
      2 * (e.s11 * m11 * m21 + e.s12 * (m11 * m22 + m12 * m21) + e.s22 * m12 * m22) *
        (m11 * p.1 + m12 * p.2 + tx - (m11 * e.cx + m12 * e.cy + tx)) *
        (m21 * p.1 + m22 * p.2 + ty - (m21 * e.cx + m22 * e.cy + ty)) +
      (e.s11 * m11 ^ 2 + 2 * e.s12 * m11 * m12 + e.s22 * m12 ^ 2) *
        (m21 * p.1 + m22 * p.2 + ty - (m21 * e.cx + m22 * e.cy + ty)) ^ 2 =
      D ^ 2 * (e.s22 * (p.1 - e.cx) ^ 2 - 2 * e.s12 * (p.1 - e.cx) * (p.2 - e.cy) +
        e.s11 * (p.2 - e.cy) ^ 2) := by
    dsimp only [D]; ring
  rw [hqf]
  exact mul_le_mul_iff_right₀ hD2

/-- Positive homogeneity of `halfWidth`. -/
lemma halfWidth_smul {T : UltraTree} (e : ShapeEllipseU T) {c : T.carrier} (hc : 0 ≤ c)
    (u : T.carrier × T.carrier) :
    e.halfWidth (c * u.1, c * u.2) = c * e.halfWidth u := by
  simp only [halfWidth, quadForm]
  have hq : e.s11 * (c * u.1) ^ 2 + 2 * e.s12 * (c * u.1) * (c * u.2) + e.s22 * (c * u.2) ^ 2 =
      c ^ 2 * (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2) := by ring
  rw [hq, sqrtU_mul T (sq_nonneg c), sqrtU_sq_eq_abs, abs_of_nonneg hc]

/-- `halfWidth` under `affineMap` equals `halfWidth` at the transposed vector. -/
lemma affineMap_halfWidth {T : UltraTree} (e : ShapeEllipseU T)
    (m11 m12 m21 m22 tx ty : T.carrier) (hdetM : m11 * m22 - m12 * m21 ≠ 0)
    (u : T.carrier × T.carrier) :
    (e.affineMap m11 m12 m21 m22 tx ty hdetM).halfWidth u =
      e.halfWidth (m11 * u.1 + m21 * u.2, m12 * u.1 + m22 * u.2) := by
  simp only [affineMap, halfWidth, quadForm]
  congr 1; ring

/-- `muMax` is invariant under invertible affine maps. -/
lemma affineMap_muMax {T : UltraTree} (e₁ e₂ : ShapeEllipseU T)
    (m11 m12 m21 m22 tx ty : T.carrier) (hdetM : m11 * m22 - m12 * m21 ≠ 0) :
    (e₁.affineMap m11 m12 m21 m22 tx ty hdetM).muMax
      (e₂.affineMap m11 m12 m21 m22 tx ty hdetM) = e₁.muMax e₂ := by
  set f₁ := e₁.affineMap m11 m12 m21 m22 tx ty hdetM
  set f₂ := e₂.affineMap m11 m12 m21 m22 tx ty hdetM
  have hle_fwd : f₁.muMax f₂ ≤ e₁.muMax e₂ := by
    obtain ⟨u, hu1, hmu⟩ := exists_unit_halfWidth_div_eq_muMax T f₁ f₂
    rw [← hmu, affineMap_halfWidth, affineMap_halfWidth]
    set v : T.carrier × T.carrier := (m11 * u.1 + m21 * u.2, m12 * u.1 + m22 * u.2)
    have hv_ne : v.1 ^ 2 + v.2 ^ 2 ≠ 0 := by
      intro h0
      have hv1 : v.1 = 0 := sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg v.2]) (sq_nonneg _))
      have hv2 : v.2 = 0 := sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg v.1]) (sq_nonneg _))
      have h1 : (m11 * m22 - m12 * m21) * u.1 = m22 * v.1 - m21 * v.2 := by dsimp [v]; ring
      have h2 : (m11 * m22 - m12 * m21) * u.2 = -m12 * v.1 + m11 * v.2 := by dsimp [v]; ring
      rw [hv1, hv2] at h1 h2
      have hu10 : u.1 = 0 := (mul_eq_zero.1 (by linarith)).resolve_left hdetM
      have hu20 : u.2 = 0 := (mul_eq_zero.1 (by linarith)).resolve_left hdetM
      rw [hu10, hu20] at hu1; norm_num at hu1
    have hv_pos : 0 < v.1 ^ 2 + v.2 ^ 2 := lt_of_le_of_ne (by positivity) hv_ne.symm
    set r := sqrtU T (v.1 ^ 2 + v.2 ^ 2)
    have hr_pos : 0 < r := sqrtU_pos T hv_pos
    have hsq : r ^ 2 = v.1 ^ 2 + v.2 ^ 2 := sqrtU_sq T hv_pos.le
    let w : T.carrier × T.carrier := (v.1 / r, v.2 / r)
    have hw1 : w.1 ^ 2 + w.2 ^ 2 = 1 := by
      dsimp [w]; field_simp [hr_pos.ne']; linarith
    have hv_eq : v = (r * w.1, r * w.2) := by
      dsimp [w]; ext <;> field_simp [hr_pos.ne']
    rw [hv_eq, halfWidth_smul e₁ hr_pos.le w, halfWidth_smul e₂ hr_pos.le w,
      mul_div_mul_left _ _ hr_pos.ne']
    exact halfWidth_div_le_muMax T e₁ e₂ (u := w) (by rw [hw1]; exact one_ne_zero)
  have hle_bwd : e₁.muMax e₂ ≤ f₁.muMax f₂ := by
    obtain ⟨v, hv1, hmu⟩ := exists_unit_halfWidth_div_eq_muMax T e₁ e₂
    rw [← hmu]
    set D := m11 * m22 - m12 * m21
    let u : T.carrier × T.carrier :=
      ((m22 * v.1 - m21 * v.2) / D, (-m12 * v.1 + m11 * v.2) / D)
    have huv : (m11 * u.1 + m21 * u.2, m12 * u.1 + m22 * u.2) = v := by
      dsimp [u]; ext <;> field_simp [hdetM] <;> dsimp [D] <;> ring
    have hu_ne : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := by
      intro h0
      have hu1 : u.1 = 0 := sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg u.2]) (sq_nonneg _))
      have hu2 : u.2 = 0 := sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg u.1]) (sq_nonneg _))
      have hv0 : v = (0, 0) := by rw [← huv, hu1, hu2]; ext <;> ring
      rw [hv0] at hv1; norm_num at hv1
    have hu_pos : 0 < u.1 ^ 2 + u.2 ^ 2 := lt_of_le_of_ne (by positivity) hu_ne.symm
    set r := sqrtU T (u.1 ^ 2 + u.2 ^ 2)
    have hr_pos : 0 < r := sqrtU_pos T hu_pos
    have hsq : r ^ 2 = u.1 ^ 2 + u.2 ^ 2 := sqrtU_sq T hu_pos.le
    let w : T.carrier × T.carrier := (u.1 / r, u.2 / r)
    have hw1 : w.1 ^ 2 + w.2 ^ 2 = 1 := by
      dsimp [w]; field_simp [hr_pos.ne']; linarith
    have hu_eq : u = (r * w.1, r * w.2) := by
      dsimp [w]; ext <;> field_simp [hr_pos.ne']
    have hf1 : f₁.halfWidth u = e₁.halfWidth v := by rw [affineMap_halfWidth, huv]
    have hf2 : f₂.halfWidth u = e₂.halfWidth v := by rw [affineMap_halfWidth, huv]
    rw [← hf1, ← hf2, hu_eq, halfWidth_smul f₁ hr_pos.le w, halfWidth_smul f₂ hr_pos.le w,
      mul_div_mul_left _ _ hr_pos.ne']
    exact halfWidth_div_le_muMax T f₁ f₂ (u := w) (by rw [hw1]; exact one_ne_zero)
  exact le_antisymm hle_fwd hle_bwd

/-- Transferred principal-axis bounds `aMin ≤ halfWidth u ≤ aMax` on unit vectors. -/
lemma aMin_le_halfWidth_le_aMax_ultra : (T : UltraTree) → ∀ (e : ShapeEllipseU T)
    {u : T.carrier × T.carrier}, u.1 ^ 2 + u.2 ^ 2 = 1 →
    e.aMin ≤ e.halfWidth u ∧ e.halfWidth u ≤ e.aMax
  | .real, e, u, hu => e.toRealEllipse.aMin_le_halfWidth_le_aMax hu
  | .ultra F U, e, u, hu => by
      obtain ⟨s, rfl⟩ := exists_mkEllipseU e
      obtain ⟨fu1, h1⟩ := exists_mkU u.1
      obtain ⟨fu2, h2⟩ := exists_mkU u.2
      have hu' : u = (mkU (U := U) fu1, mkU (U := U) fu2) := Prod.ext h1.symm h2.symm
      rw [hu'] at hu ⊢
      have hev : ∀ᶠ n in (U : Filter ℕ), (fu1 n) ^ 2 + (fu2 n) ^ 2 = 1 := by
        simpa [mkU_pow, mkU_add, mkU_one, mkU_eq_iff] using hu
      constructor
      · rw [aMin_mkEllipseU, halfWidth_mkEllipseU, mkU_le_iff]
        exact hev.mono fun n hn => (aMin_le_halfWidth_le_aMax_ultra (F n) (s n) hn).1
      · rw [aMax_mkEllipseU, halfWidth_mkEllipseU, mkU_le_iff]
        exact hev.mono fun n hn => (aMin_le_halfWidth_le_aMax_ultra (F n) (s n) hn).2

/-- Lower-triangular east-pole-preserving affine normalization `T_ep : e₀ ↦ unitDisk T`.
Its first coordinate is `(x - e₀.cx) / √e₀.s11` (independent of `y`). -/
def _root_.EllipseOrders.ShapeEllipseU.eastNorm {T : UltraTree} (e₀ e : ShapeEllipseU T) :
    ShapeEllipseU T :=
  let m11 := 1 / sqrtU T e₀.s11
  let m21 := -e₀.s12 / sqrtU T (e₀.s11 * e₀.det)
  let m22 := sqrtU T (e₀.s11 / e₀.det)
  let tx := -(m11 * e₀.cx)
  let ty := -(m21 * e₀.cx + m22 * e₀.cy)
  e.affineMap m11 0 m21 m22 tx ty (by
    have h1 : 0 < m11 := one_div_pos.2 (sqrtU_pos T e₀.hs11)
    have h2 : 0 < m22 := sqrtU_pos T (div_pos e₀.hs11 e₀.hdet)
    have hmul : 0 < m11 * m22 := mul_pos h1 h2
    linarith)

lemma eastNorm_self {T : UltraTree} (e₀ : ShapeEllipseU T) :
    e₀.eastNorm e₀ = unitDisk T := by
  have hs11 : 0 < e₀.s11 := e₀.hs11
  have hdet : 0 < e₀.det := e₀.det_pos
  have hsq11 : sqrtU T e₀.s11 ^ 2 = e₀.s11 := sqrtU_sq T hs11.le
  have hsqdet : sqrtU T e₀.det ^ 2 = e₀.det := sqrtU_sq T hdet.le
  have hsq11_pos : 0 < sqrtU T e₀.s11 := sqrtU_pos T hs11
  have hsqdet_pos : 0 < sqrtU T e₀.det := sqrtU_pos T hdet
  have hmul_sq : sqrtU T (e₀.s11 * e₀.det) = sqrtU T e₀.s11 * sqrtU T e₀.det :=
    sqrtU_mul T hs11.le
  have hdiv_sq : sqrtU T (e₀.s11 / e₀.det) = sqrtU T e₀.s11 / sqrtU T e₀.det := by
    have h1 : sqrtU T (e₀.s11 / e₀.det) * sqrtU T e₀.det = sqrtU T e₀.s11 := by
      rw [← sqrtU_mul T (div_nonneg hs11.le hdet.le), div_mul_cancel₀ _ hdet.ne']
    exact eq_div_of_mul_eq hsqdet_pos.ne' h1
  apply ShapeEllipseU.ext
  · simp only [ShapeEllipseU.eastNorm, affineMap, unitDisk]; ring
  · simp only [ShapeEllipseU.eastNorm, affineMap, unitDisk]; ring
  · simp only [ShapeEllipseU.eastNorm, affineMap, unitDisk]
    field_simp [hsq11_pos.ne']; rw [hsq11]; ring
  · simp only [ShapeEllipseU.eastNorm, affineMap, unitDisk]
    rw [hmul_sq, hdiv_sq]
    field_simp [hsq11_pos.ne', hsqdet_pos.ne']
    linear_combination e₀.s12 * hsq11
  · simp only [ShapeEllipseU.eastNorm, affineMap, unitDisk]
    rw [hmul_sq, hdiv_sq]
    have hdet_def : e₀.det = e₀.s11 * e₀.s22 - e₀.s12 ^ 2 := rfl
    field_simp [hsq11_pos.ne', hsqdet_pos.ne']
    rw [show sqrtU T e₀.s11 ^ 4 = (sqrtU T e₀.s11 ^ 2) ^ 2 by ring, hsq11, hsqdet, hdet_def]; ring

lemma eastNorm_subset_iff {T : UltraTree} (e₀ e₁ e₂ : ShapeEllipseU T) :
    (e₀.eastNorm e₁).toSet ⊆ (e₀.eastNorm e₂).toSet ↔ e₁.toSet ⊆ e₂.toSet := by
  dsimp [ShapeEllipseU.eastNorm]
  exact affineMap_subset_iff e₁ e₂ _ _ _ _ _ _ _

lemma eastNorm_area {T : UltraTree} (e₀ e : ShapeEllipseU T) :
    (e₀.eastNorm e).area = piU T * e.area / e₀.area := by
  dsimp only [ShapeEllipseU.eastNorm]
  rw [affineMap_area]
  have hs11 : 0 < e₀.s11 := e₀.hs11
  have hdet : 0 < e₀.det := e₀.det_pos
  have hsq11_pos : 0 < sqrtU T e₀.s11 := sqrtU_pos T hs11
  have hsqdet_pos : 0 < sqrtU T e₀.det := sqrtU_pos T hdet
  have hdiv_sq : sqrtU T (e₀.s11 / e₀.det) = sqrtU T e₀.s11 / sqrtU T e₀.det := by
    have h1 : sqrtU T (e₀.s11 / e₀.det) * sqrtU T e₀.det = sqrtU T e₀.s11 := by
      rw [← sqrtU_mul T (div_nonneg hs11.le hdet.le), div_mul_cancel₀ _ hdet.ne']
    exact eq_div_of_mul_eq hsqdet_pos.ne' h1
  have hdetM : (1 / sqrtU T e₀.s11) * sqrtU T (e₀.s11 / e₀.det) -
      0 * (-e₀.s12 / sqrtU T (e₀.s11 * e₀.det)) = 1 / sqrtU T e₀.det := by
    rw [hdiv_sq]; field_simp [hsq11_pos.ne', hsqdet_pos.ne']; ring
  rw [hdetM, abs_of_pos (one_div_pos.2 hsqdet_pos)]
  simp only [area]
  have hpi := (piU_pos T).ne'
  field_simp [hpi, hsqdet_pos.ne']

lemma eastNorm_muMax {T : UltraTree} (e₀ e₁ e₂ : ShapeEllipseU T) :
    (e₀.eastNorm e₁).muMax (e₀.eastNorm e₂) = e₁.muMax e₂ := by
  dsimp [ShapeEllipseU.eastNorm]
  exact affineMap_muMax e₁ e₂ _ _ _ _ _ _ _

/-! ### Part 2: Area-Pinched `nearDisk` Helpers -/

/-- If `e ⊆ B²_T` and `e.area / π ≥ 1 - ε` (`0 ≤ ε`), then `e.nearDisk (2 * ε)`. -/
lemma nearDisk_of_subset_unitDisk_area {T : UltraTree} {e : ShapeEllipseU T} {ε : T.carrier}
    (hsub : e.toSet ⊆ unitDisk2DU T) (_hε0 : 0 ≤ ε) (harea : 1 - ε ≤ e.area / piU T) :
    e.nearDisk (2 * ε) := by
  have hpi := piU_pos T
  have hdet_ge : 1 - ε ≤ sqrtU T e.det := by
    have h1 : e.area / piU T = sqrtU T e.det := by
      simp only [area]; field_simp [hpi.ne']
    linarith only [harea, h1]
  have hsub' : e.toSet ⊆ (unitDisk T).toSet := by rwa [unitDisk_toSet]
  have hsup_le : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 → e.supportFn u ≤ 1 := by
    intro u hu
    have h := (subset_iff_supportFn_le T e (unitDisk T)).1 hsub' u
    simpa [unitDisk, supportFn, halfWidth, quadForm, hu, sqrtU_one] using h
  have hw_le : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 → e.halfWidth u ≤ 1 := by
    intro u hu
    have h1 := hsup_le u hu
    have h2 := hsup_le (-u.1, -u.2) (by dsimp only; linarith only [hu])
    have havg : e.halfWidth u = (e.supportFn u + e.supportFn (-u.1, -u.2)) / 2 := by
      simp only [supportFn, halfWidth, quadForm]
      have hq : e.s11 * (-u.1) ^ 2 + 2 * e.s12 * (-u.1) * (-u.2) + e.s22 * (-u.2) ^ 2 =
          e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2 := by ring
      rw [hq]; ring
    linarith only [h1, h2, havg]
  have haMax_le : e.aMax ≤ 1 := by
    obtain ⟨v, hv1, hvmax, _⟩ := exists_principal_axes T e
    rw [← hvmax]; exact hw_le v hv1
  have haMin_ge : 1 - ε ≤ e.aMin := by
    have hprod := aMin_mul_aMax T e
    have haMin_pos := aMin_pos T e
    nlinarith only [hdet_ge, hprod, haMax_le, haMin_pos]
  intro θ
  let u : T.carrier × T.carrier := (cosU T θ, sinU T θ)
  have hu1 : u.1 ^ 2 + u.2 ^ 2 = 1 := cosU_sq_add_sinU_sq T θ
  have h1 := hsup_le u hu1
  have h2 := hsup_le (-u.1, -u.2) (by dsimp only; linarith only [hu1])
  have hw_ge : 1 - ε ≤ e.halfWidth u :=
    le_trans haMin_ge (aMin_le_halfWidth_le_aMax_ultra T e hu1).1
  have havg : e.supportFn u + e.supportFn (-u.1, -u.2) = 2 * e.halfWidth u := by
    simp only [supportFn, halfWidth, quadForm]
    have hq : e.s11 * (-u.1) ^ 2 + 2 * e.s12 * (-u.1) * (-u.2) + e.s22 * (-u.2) ^ 2 =
        e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2 := by ring
    rw [hq]; ring
  change |e.supportFn u - 1| ≤ 2 * ε
  rw [abs_le]
  constructor <;> linarith only [h1, h2, hw_ge, havg]

/-- If `B²_T ⊆ e` and `e.area / π ≤ 1 + ε` (`0 ≤ ε`), then `e.nearDisk (2 * ε)`. -/
lemma nearDisk_of_unitDisk_subset_area {T : UltraTree} {e : ShapeEllipseU T} {ε : T.carrier}
    (hsub : unitDisk2DU T ⊆ e.toSet) (_hε0 : 0 ≤ ε) (harea : e.area / piU T ≤ 1 + ε) :
    e.nearDisk (2 * ε) := by
  have hpi := piU_pos T
  have hdet_le : sqrtU T e.det ≤ 1 + ε := by
    have h1 : e.area / piU T = sqrtU T e.det := by
      simp only [area]; field_simp [hpi.ne']
    linarith only [harea, h1]
  have hsub' : (unitDisk T).toSet ⊆ e.toSet := by rwa [unitDisk_toSet]
  have hsup_ge : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 → 1 ≤ e.supportFn u := by
    intro u hu
    have h := (subset_iff_supportFn_le T (unitDisk T) e).1 hsub' u
    simpa [unitDisk, supportFn, halfWidth, quadForm, hu, sqrtU_one] using h
  have hw_ge : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 → 1 ≤ e.halfWidth u := by
    intro u hu
    have h1 := hsup_ge u hu
    have h2 := hsup_ge (-u.1, -u.2) (by dsimp only; linarith only [hu])
    have havg : e.halfWidth u = (e.supportFn u + e.supportFn (-u.1, -u.2)) / 2 := by
      simp only [supportFn, halfWidth, quadForm]
      have hq : e.s11 * (-u.1) ^ 2 + 2 * e.s12 * (-u.1) * (-u.2) + e.s22 * (-u.2) ^ 2 =
          e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2 := by ring
      rw [hq]; ring
    linarith only [h1, h2, havg]
  have haMin_ge : 1 ≤ e.aMin := by
    obtain ⟨v, hv1, _, hvmin⟩ := exists_principal_axes T e
    rw [← hvmin]; exact hw_ge (-v.2, v.1) (by dsimp only; linarith only [hv1])
  have haMax_le : e.aMax ≤ 1 + ε := by
    have hprod := aMin_mul_aMax T e
    have haMax_pos := aMax_pos T e
    nlinarith only [hdet_le, hprod, haMin_ge, haMax_pos]
  intro θ
  let u : T.carrier × T.carrier := (cosU T θ, sinU T θ)
  have hu1 : u.1 ^ 2 + u.2 ^ 2 = 1 := cosU_sq_add_sinU_sq T θ
  have h1 := hsup_ge u hu1
  have h2 := hsup_ge (-u.1, -u.2) (by dsimp only; linarith only [hu1])
  have hw_le : e.halfWidth u ≤ 1 + ε :=
    le_trans (aMin_le_halfWidth_le_aMax_ultra T e hu1).2 haMax_le
  have havg : e.supportFn u + e.supportFn (-u.1, -u.2) = 2 * e.halfWidth u := by
    simp only [supportFn, halfWidth, quadForm]
    have hq : e.s11 * (-u.1) ^ 2 + 2 * e.s12 * (-u.1) * (-u.2) + e.s22 * (-u.2) ^ 2 =
        e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2 := by ring
    rw [hq]; ring
  change |e.supportFn u - 1| ≤ 2 * ε
  rw [abs_le]
  constructor <;> linarith only [h1, h2, hw_le, havg]

/-- Sandwiching between two `nearDisk η` ellipses yields `nearDisk η`. -/
lemma nearDisk_of_sandwich {T : UltraTree} {eLo e eHi : ShapeEllipseU T} {η : T.carrier}
    (hlo : eLo.toSet ⊆ e.toSet) (hhi : e.toSet ⊆ eHi.toSet)
    (hnLo : eLo.nearDisk η) (hnHi : eHi.nearDisk η) : e.nearDisk η := by
  intro θ
  have h1 := (subset_iff_supportTheta_le T eLo e).1 hlo θ
  have h2 := (subset_iff_supportTheta_le T e eHi).1 hhi θ
  have hbLo := abs_le.1 (hnLo θ)
  have hbHi := abs_le.1 (hnHi θ)
  rw [abs_le]
  constructor <;> linarith only [h1, h2, hbLo.1, hbHi.2]

/-! ### Part 3: Spatial-to-Angular Witness Conversion in `[-1/4, 1/4]` -/

/-- Every unit vector `(u₁, u₂)` over `T : UltraTree` equals `(cosU T θ, sinU T θ)` for some
`θ` with `|θ| ≤ piU T`. -/
lemma exists_angle_of_unit : (T : UltraTree) → ∀ u : T.carrier × T.carrier,
    u.1 ^ 2 + u.2 ^ 2 = 1 →
    ∃ θ : T.carrier, |θ| ≤ piU T ∧ cosU T θ = u.1 ∧ sinU T θ = u.2
  | .real, u, hu => by
      let x : ℝ := u.1
      let y : ℝ := u.2
      have hxy : x ^ 2 + y ^ 2 = 1 := hu
      have hx_le : |x| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith only [hxy, sq_nonneg y, sq_nonneg (x - 1), sq_nonneg (x + 1)]
      have hlo : -1 ≤ x := (abs_le.1 hx_le).1
      have hhi : x ≤ 1 := (abs_le.1 hx_le).2
      have hsin_sq : Real.sin (Real.arccos x) ^ 2 = y ^ 2 := by
        have h1 := Real.sin_sq_add_cos_sq (Real.arccos x)
        rw [Real.cos_arccos hlo hhi] at h1
        linarith only [h1, hxy]
      have hsin_nn : 0 ≤ Real.sin (Real.arccos x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg x) (Real.arccos_le_pi x)
      by_cases h2 : 0 ≤ y
      · refine ⟨Real.arccos x, ?_, Real.cos_arccos hlo hhi, ?_⟩
        · change |Real.arccos x| ≤ Real.pi
          rw [abs_of_nonneg (Real.arccos_nonneg x)]; exact Real.arccos_le_pi x
        · change Real.sin (Real.arccos x) = y
          nlinarith only [hsin_sq, hsin_nn, h2]
      · refine ⟨-Real.arccos x, ?_, ?_, ?_⟩
        · change |-Real.arccos x| ≤ Real.pi
          rw [abs_neg, abs_of_nonneg (Real.arccos_nonneg x)]; exact Real.arccos_le_pi x
        · change Real.cos (-Real.arccos x) = x
          rw [Real.cos_neg]; exact Real.cos_arccos hlo hhi
        · change Real.sin (-Real.arccos x) = y
          rw [Real.sin_neg]; nlinarith only [hsin_sq, hsin_nn, h2]
  | .ultra F U, u, hu => by
      obtain ⟨f1, h1⟩ := exists_mkU u.1
      obtain ⟨f2, h2⟩ := exists_mkU u.2
      have hu' : u = (mkU (U := U) f1, mkU (U := U) f2) := Prod.ext h1.symm h2.symm
      rw [hu'] at hu ⊢
      have hev : ∀ᶠ n in (U : Filter ℕ), (f1 n) ^ 2 + (f2 n) ^ 2 = 1 := by
        simpa [mkU_pow, mkU_add, mkU_one, mkU_eq_iff] using hu
      let θn : ∀ n, (F n).carrier := fun n =>
        if hn : (f1 n) ^ 2 + (f2 n) ^ 2 = 1 then
          Classical.choose (exists_angle_of_unit (F n) (f1 n, f2 n) hn)
        else 0
      refine ⟨mkU (U := U) θn, ?_, ?_, ?_⟩
      · rw [mkU_abs, show piU (.ultra F U) = mkU (U := U) (fun n => piU (F n)) by simp [piU, ofReal_ultra], mkU_le_iff]
        exact hev.mono fun n hn => by
          dsimp only [θn]; simp only [hn, ↓reduceDIte]
          exact (Classical.choose_spec (exists_angle_of_unit (F n) (f1 n, f2 n) hn)).1
      · rw [cosU_ultra, mkU_eq_iff]
        exact hev.mono fun n hn => by
          dsimp only [θn]; simp only [hn, ↓reduceDIte]
          exact (Classical.choose_spec (exists_angle_of_unit (F n) (f1 n, f2 n) hn)).2.1
      · rw [sinU_ultra, mkU_eq_iff]
        exact hev.mono fun n hn => by
          dsimp only [θn]; simp only [hn, ↓reduceDIte]
          exact (Classical.choose_spec (exists_angle_of_unit (F n) (f1 n, f2 n) hn)).2.2

/-- On `[-π, π]`, `cosU T θ ≥ ofReal T (99/100)` forces `|θ| ≤ ofReal T (1/4)`. -/
lemma cosU_ge_imp_abs_le_quarter_ofReal : (T : UltraTree) → ∀ θ : T.carrier,
    |θ| ≤ piU T → ofReal T (99 / 100 : ℝ) ≤ cosU T θ → |θ| ≤ ofReal T (1 / 4 : ℝ)
  | .real, θ, hpi, hcos => by
      by_contra hgt
      push Not at hgt
      have hcos_abs : Real.cos |θ| = Real.cos θ := Real.cos_abs θ
      have h14_lt : (1 / 4 : ℝ) < |θ| := hgt
      have hmono : Real.cos |θ| < Real.cos (1 / 4 : ℝ) :=
        Real.strictAntiOn_cos (Set.mem_Icc.2 ⟨by norm_num, by linarith [Real.pi_gt_three]⟩)
          (Set.mem_Icc.2 ⟨abs_nonneg θ, hpi⟩) h14_lt
      have hcos_q : Real.cos (1 / 4 : ℝ) < 99 / 100 := by
        have hsin_ge : (1 / 5 : ℝ) ≤ Real.sin (1 / 4 : ℝ) := by
          have h1 : (1 / 4 : ℝ) - (1 / 4 : ℝ) ^ 3 / 6 < Real.sin (1 / 4 : ℝ) :=
            Real.sin_gt_sub_cube (by norm_num)
          linarith only [h1]
        have hsq := Real.sin_sq_add_cos_sq (1 / 4 : ℝ)
        have hcos_nn : 0 ≤ Real.cos (1 / 4 : ℝ) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
        nlinarith only [hsin_ge, hsq, hcos_nn]
      change (99 / 100 : ℝ) ≤ Real.cos θ at hcos
      linarith only [hcos, hcos_abs, hmono, hcos_q]
  | .ultra F U, θ, hpi, hcos => by
      obtain ⟨fθ, rfl⟩ := exists_mkU θ
      have h1 : ∀ᶠ n in (U : Filter ℕ), |fθ n| ≤ piU (F n) := by
        rw [mkU_abs, show piU (.ultra F U) = mkU (U := U) (fun n => piU (F n)) by simp [piU, ofReal_ultra], mkU_le_iff] at hpi
        exact hpi
      have h2 : ∀ᶠ n in (U : Filter ℕ), ofReal (F n) (99 / 100 : ℝ) ≤ cosU (F n) (fθ n) := by
        rw [ofReal_ultra, cosU_ultra, mkU_le_iff] at hcos
        exact hcos
      rw [ofReal_ultra, mkU_abs, mkU_le_iff]
      exact (h1.and h2).mono fun n ⟨hn1, hn2⟩ => cosU_ge_imp_abs_le_quarter_ofReal (F n) (fθ n) hn1 hn2

/-- On `[-π, π]`, `cosU T θ ≥ 99/100` forces `|θ| ≤ 1/4`. -/
lemma cosU_ge_imp_abs_le_quarter (T : UltraTree) (θ : T.carrier)
    (hpi : |θ| ≤ piU T) (hcos : (99 / 100 : T.carrier) ≤ cosU T θ) :
    |θ| ≤ (1 / 4 : T.carrier) := by
  have h99 : ofReal T (99 / 100 : ℝ) = (99 / 100 : T.carrier) := by
    rw [show (99 / 100 : ℝ) = ((99 / 100 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
  have h14 : ofReal T (1 / 4 : ℝ) = (1 / 4 : T.carrier) := by
    rw [show (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
  rw [← h14]
  exact cosU_ge_imp_abs_le_quarter_ofReal T θ hpi (by rwa [h99])

/-- Explicit separation of `z ∉ e.toSet` by an angle `θ ∈ [-π, π]`. -/
lemma exists_sep_theta_of_not_mem {T : UltraTree} (e : ShapeEllipseU T)
    {z : T.carrier × T.carrier} (hz : z ∉ e.toSet) :
    ∃ θ : T.carrier, |θ| ≤ piU T ∧
      e.supportTheta θ < z.1 * cosU T θ + z.2 * sinU T θ := by
  rw [mem_toSet_iff_le_det, not_le] at hz
  set dx := z.1 - e.cx
  set dy := z.2 - e.cy
  set Q := e.s22 * dx ^ 2 - 2 * e.s12 * dx * dy + e.s11 * dy ^ 2
  have hQ_gt : e.det < Q := hz
  have hQ_pos : 0 < Q := lt_trans e.det_pos hQ_gt
  set n : T.carrier × T.carrier := (e.s22 * dx - e.s12 * dy, -e.s12 * dx + e.s11 * dy)
  have hdot : n.1 * dx + n.2 * dy = Q := by dsimp [n, Q]; ring
  have hqf : e.quadForm n = e.det * Q := by
    simp only [quadForm, det, n, Q]; ring
  have hn_ne : n.1 ^ 2 + n.2 ^ 2 ≠ 0 := by
    intro h0
    have hn1 : n.1 = 0 := sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg n.2]) (sq_nonneg _))
    have hn2 : n.2 = 0 := sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg n.1]) (sq_nonneg _))
    rw [hn1, hn2] at hdot
    linarith only [hdot, hQ_pos]
  have hn_pos : 0 < n.1 ^ 2 + n.2 ^ 2 := lt_of_le_of_ne (by positivity) hn_ne.symm
  set r := sqrtU T (n.1 ^ 2 + n.2 ^ 2)
  have hr_pos : 0 < r := sqrtU_pos T hn_pos
  have hsq : r ^ 2 = n.1 ^ 2 + n.2 ^ 2 := sqrtU_sq T hn_pos.le
  let u : T.carrier × T.carrier := (n.1 / r, n.2 / r)
  have hu1 : u.1 ^ 2 + u.2 ^ 2 = 1 := by
    dsimp [u]; field_simp [hr_pos.ne']; linarith
  obtain ⟨θ, hθpi, hcos, hsin⟩ := exists_angle_of_unit T u hu1
  refine ⟨θ, hθpi, ?_⟩
  have hhw_lt : e.halfWidth n < Q := by
    simp only [halfWidth, hqf]
    have h1 : sqrtU T (e.det * Q) ^ 2 = e.det * Q :=
      sqrtU_sq T (mul_nonneg e.det_pos.le hQ_pos.le)
    have h2 : e.det * Q < Q ^ 2 := by nlinarith only [hQ_gt, hQ_pos]
    have h3 : 0 ≤ sqrtU T (e.det * Q) := sqrtU_nonneg T _
    nlinarith only [h1, h2, h3, hQ_pos]
  have hsup_lt : e.supportFn n < z.1 * n.1 + z.2 * n.2 := by
    simp only [supportFn]
    have h4 : z.1 * n.1 + z.2 * n.2 - (e.cx * n.1 + e.cy * n.2) = Q := by
      have : z.1 * n.1 + z.2 * n.2 - (e.cx * n.1 + e.cy * n.2) = n.1 * dx + n.2 * dy := by
        dsimp [dx, dy]; ring
      rw [this, hdot]
    linarith only [hhw_lt, h4]
  have hn_eq : n = (r * u.1, r * u.2) := by
    dsimp [u]; ext <;> field_simp [hr_pos.ne']
  have hsup_scale : e.supportFn n = r * e.supportFn u := by
    simp only [supportFn]
    rw [hn_eq, halfWidth_smul e hr_pos.le u]
    dsimp only; ring
  have hdot_scale : z.1 * n.1 + z.2 * n.2 = r * (z.1 * u.1 + z.2 * u.2) := by
    rw [hn_eq]; dsimp only; ring
  rw [hsup_scale, hdot_scale] at hsup_lt
  have hlt_u : e.supportFn u < z.1 * u.1 + z.2 * u.2 :=
    (mul_lt_mul_iff_right₀ hr_pos).1 hsup_lt
  simpa [supportTheta, hcos, hsin] using hlt_u

/-- Spatial witness `z ∈ Eu \ Ev` with `st(z) = (1, 0)` and `(1 - η) B² ⊆ Ev` (`η ∈ m_T`)
yields an angular witness `θ ∈ [-1/4, 1/4]` with `Ev.supportTheta θ < Eu.supportTheta θ`. -/
lemma exists_sep_theta_quarter {T : UltraTree} {Eu Ev : ShapeEllipseU T}
    {z : T.carrier × T.carrier} {η : T.carrier}
    (hzu : z ∈ Eu.toSet) (hzv : z ∉ Ev.toSet)
    (hEv_lo : ∀ θ : T.carrier, 1 - η ≤ Ev.supportTheta θ)
    (hη_inf : IsInfinitesimal η)
    (hz1 : IsInfinitesimal (z.1 - 1)) (hz2 : IsInfinitesimal z.2) :
    ∃ θ : T.carrier, |θ| ≤ (1 / 4 : T.carrier) ∧
      Ev.supportTheta θ < Eu.supportTheta θ := by
  obtain ⟨θ, hθpi, hlt⟩ := exists_sep_theta_of_not_mem Ev hzv
  have hle_u : z.1 * cosU T θ + z.2 * sinU T θ ≤ Eu.supportTheta θ := by
    simpa [supportTheta] using dot_le_supportFn T Eu hzu (cosU T θ, sinU T θ)
  have h99 : (99 / 100 : T.carrier) ≤ cosU T θ := by
    have hη_b := abs_le.1 (hη_inf (1 / 1000) (by norm_num))
    have hz1_b := abs_le.1 (hz1 (1 / 1000) (by norm_num))
    have hz2_b := abs_le.1 (hz2 (1 / 1000) (by norm_num))
    have h1000 : ofReal T (1 / 1000 : ℝ) = (1 / 1000 : T.carrier) := by
      rw [show (1 / 1000 : ℝ) = ((1 / 1000 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h1000] at hη_b hz1_b hz2_b
    have hcs : cosU T θ ^ 2 + sinU T θ ^ 2 = 1 := cosU_sq_add_sinU_sq T θ
    have hcos_abs : |cosU T θ| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith only [hcs, sq_nonneg (sinU T θ),
        sq_nonneg (cosU T θ - 1), sq_nonneg (cosU T θ + 1)]
    have hsin_abs : |sinU T θ| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith only [hcs, sq_nonneg (cosU T θ),
        sq_nonneg (sinU T θ - 1), sq_nonneg (sinU T θ + 1)]
    have h1 : 1 - η < z.1 * cosU T θ + z.2 * sinU T θ := lt_of_le_of_lt (hEv_lo θ) hlt
    have h2 : (z.1 - 1) * cosU T θ ≤ 1 / 1000 := by
      have := mul_le_mul (abs_le.2 hz1_b) hcos_abs (abs_nonneg _) (by norm_num)
      linarith only [le_abs_self ((z.1 - 1) * cosU T θ), abs_mul (z.1 - 1) (cosU T θ), this]
    have h3 : z.2 * sinU T θ ≤ 1 / 1000 := by
      have := mul_le_mul (abs_le.2 hz2_b) hsin_abs (abs_nonneg _) (by norm_num)
      linarith only [le_abs_self (z.2 * sinU T θ), abs_mul z.2 (sinU T θ), this]
    linarith only [h1, h2, h3, hη_b.2]
  exact ⟨θ, cosU_ge_imp_abs_le_quarter T θ hθpi h99, lt_of_lt_of_le hlt hle_u⟩

/-! ### Part 4: Reflection & Global Normalization Helpers -/

/-- Horizontal reflection `(x, y) ↦ (-x, y)`. -/
def reflectX {T : UltraTree} (e : ShapeEllipseU T) : ShapeEllipseU T :=
  e.affineMap (-1) 0 0 1 0 0 (by norm_num)

lemma reflectX_subset_iff {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) :
    (reflectX e₁).toSet ⊆ (reflectX e₂).toSet ↔ e₁.toSet ⊆ e₂.toSet :=
  affineMap_subset_iff e₁ e₂ (-1) 0 0 1 0 0 (by norm_num)

lemma reflectX_area {T : UltraTree} (e : ShapeEllipseU T) :
    (reflectX e).area = e.area := by
  dsimp only [reflectX]
  rw [affineMap_area]
  norm_num

lemma reflectX_mem_iff {T : UltraTree} (e : ShapeEllipseU T) (p : T.carrier × T.carrier) :
    (-p.1, p.2) ∈ (reflectX e).toSet ↔ p ∈ e.toSet := by
  have h := affineMap_mem_toSet_iff e (-1) 0 0 1 0 0 (by norm_num) p
  simpa [reflectX] using h

lemma reflectX_supportFn_e1 {T : UltraTree} (e : ShapeEllipseU T) :
    (reflectX e).supportFn (1, 0) = e.supportFn (-1, 0) ∧
    (reflectX e).supportFn (-1, 0) = e.supportFn (1, 0) := by
  constructor <;> (dsimp only [reflectX]; rw [affineMap_supportFn]; simp)

/-- Encoding `Fin 3 → Bool` into `Fin 8` (bijection). -/
def encodeBool3 (b : Fin 3 → Bool) : Fin 8 :=
  ⟨(if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 4 else 0), by
    cases b 0 <;> cases b 1 <;> cases b 2 <;> decide⟩

def decodeBool3 (c : Fin 8) : Fin 3 → Bool := fun j =>
  match j with
  | ⟨0, _⟩ => c.1 % 2 == 1
  | ⟨1, _⟩ => (c.1 / 2) % 2 == 1
  | ⟨2, _⟩ => (c.1 / 4) % 2 == 1

lemma decode_encodeBool3 (b : Fin 3 → Bool) : decodeBool3 (encodeBool3 b) = b := by
  funext j
  fin_cases j <;> (
    simp only [decodeBool3, encodeBool3]
    cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2 <;> simp [hb0, hb1, hb2])

/-- Center and off-diagonal of a full-diameter ellipse inside `B²_T` are infinitesimal. -/
lemma fullDiam_center_inf {T : UltraTree} {e : ShapeEllipseU T}
    (hsub : e.toSet ⊆ unitDisk2DU T)
    (hs11 : IsInfinitesimal (1 - sqrtU T e.s11)) :
    IsInfinitesimal e.cx ∧ IsInfinitesimal e.cy := by
  have hsub' : e.toSet ⊆ (unitDisk T).toSet := by rwa [unitDisk_toSet]
  have hsup1 : e.cx + sqrtU T e.s11 ≤ 1 := by
    have h := (subset_iff_supportFn_le T e (unitDisk T)).1 hsub' (1, 0)
    simpa [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one] using h
  have hsup2 : -e.cx + sqrtU T e.s11 ≤ 1 := by
    have h := (subset_iff_supportFn_le T e (unitDisk T)).1 hsub' (-1, 0)
    simpa [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one] using h
  have hcx : IsInfinitesimal e.cx := by
    refine hs11.of_abs_le ?_
    rw [abs_le]
    have h1 : 0 ≤ 1 - sqrtU T e.s11 := by linarith only [hsup1, hsup2]
    rw [abs_of_nonneg h1]
    constructor <;> linarith only [hsup1, hsup2]
  -- Also `(e.cx + sqrtU T e.s11, e.cy + e.s12 / sqrtU T e.s11) ∈ e.toSet ⊆ B²_T`
  -- and `(e.cx - sqrtU T e.s11, e.cy - e.s12 / sqrtU T e.s11) ∈ e.toSet ⊆ B²_T`,
  -- whose midpoint squared plus half-diff squared gives `e.cx^2 + e.s11 + e.cy^2 ≤ 1`.
  have hsq11 := sqrtU_sq T e.hs11.le
  have hsq11_pos := sqrtU_pos T e.hs11
  let pPos : T.carrier × T.carrier := (e.cx + sqrtU T e.s11, e.cy + e.s12 / sqrtU T e.s11)
  let pNeg : T.carrier × T.carrier := (e.cx - sqrtU T e.s11, e.cy - e.s12 / sqrtU T e.s11)
  have hpPos : pPos ∈ e.toSet := by
    rw [mem_toSet_iff_le_det]
    simp only [pPos, det, add_sub_cancel_left]
    have h1 : e.s22 * sqrtU T e.s11 ^ 2 - 2 * e.s12 * sqrtU T e.s11 * (e.s12 / sqrtU T e.s11) +
        e.s11 * (e.s12 / sqrtU T e.s11) ^ 2 = e.s11 * e.s22 - e.s12 ^ 2 := by
      field_simp [hsq11_pos.ne']; rw [hsq11]; ring
    linarith only [h1]
  have hpNeg : pNeg ∈ e.toSet := by
    rw [mem_toSet_iff_le_det]
    simp only [pNeg, det, sub_sub_cancel_left, neg_sq, mul_neg, neg_mul, neg_neg]
    have h1 : e.s22 * sqrtU T e.s11 ^ 2 - 2 * e.s12 * sqrtU T e.s11 * (e.s12 / sqrtU T e.s11) +
        e.s11 * (e.s12 / sqrtU T e.s11) ^ 2 = e.s11 * e.s22 - e.s12 ^ 2 := by
      field_simp [hsq11_pos.ne']; rw [hsq11]; ring
    linarith only [h1]
  have hBPos : pPos.1 ^ 2 + pPos.2 ^ 2 ≤ 1 := hsub hpPos
  have hBNeg : pNeg.1 ^ 2 + pNeg.2 ^ 2 ≤ 1 := hsub hpNeg
  have hcy_sq : e.cy ^ 2 ≤ 1 - e.s11 := by
    have hsum : (pPos.1 ^ 2 + pPos.2 ^ 2) + (pNeg.1 ^ 2 + pNeg.2 ^ 2) =
        2 * (e.cx ^ 2 + sqrtU T e.s11 ^ 2 + e.cy ^ 2 + (e.s12 / sqrtU T e.s11) ^ 2) := by
      dsimp [pPos, pNeg]; ring
    rw [hsq11] at hsum
    nlinarith only [hBPos, hBNeg, hsum, sq_nonneg e.cx, sq_nonneg (e.s12 / sqrtU T e.s11)]
  have hcy : IsInfinitesimal e.cy := by
    intro ε hε
    have hε2 : 0 < ε ^ 2 / 2 := by positivity
    have h1 := abs_le.1 (hs11 (ε ^ 2 / 2) hε2)
    have h2 : 1 - e.s11 ≤ 2 * (1 - sqrtU T e.s11) := by
      nlinarith only [hsq11, sq_nonneg (1 - sqrtU T e.s11)]
    have h3 : e.cy ^ 2 ≤ ofReal T ε ^ 2 := by
      have hmap : ofReal T (ε ^ 2 / 2) = ofReal T ε ^ 2 / 2 := by
        rw [map_div₀, map_pow, map_ofNat]
      rw [hmap] at h1
      linarith only [hcy_sq, h2, h1.2]
    have hε_nn : 0 ≤ ofReal T ε := by
      rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).2 hε.le
    rw [abs_le]
    constructor <;> nlinarith only [h3, hε_nn]
  exact ⟨hcx, hcy⟩

/-- Global frame normalization of a finite `[N]^4` grid with near-1 `muMax`:
puts all ellipses inside `B²_T` and `(±a₀, 0)` inside every ellipse (`1 - a₀ ∈ m_T`),
preserving order and area ratios. -/
lemma global_fullDiam_frame {T : UltraTree} {N : ℕ} (hN : 2 ≤ N)
    (E : (Fin 4 → Fin N) → ShapeEllipseU T)
    (hord : ∀ x y, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet)
    (hmu_top : IsInfinitesimal (1 - (E (fun _ => ⟨0, by omega⟩)).muMax
      (E (fun _ => ⟨N - 1, by omega⟩)))) :
    ∃ (E' : (Fin 4 → Fin N) → ShapeEllipseU T) (a₀ cArea : T.carrier),
      0 < a₀ ∧ IsInfinitesimal (1 - a₀) ∧ 0 < cArea ∧
      (∀ x, (E' x).area = cArea * (E x).area) ∧
      (∀ x y, x ≤ y ↔ (E' x).toSet ⊆ (E' y).toSet) ∧
      (∀ x, (-a₀, 0) ∈ (E' x).toSet ∧ (a₀, 0) ∈ (E' x).toSet ∧
        (E' x).toSet ⊆ unitDisk2DU T) := by
  let botN : Fin 4 → Fin N := fun _ => ⟨0, by omega⟩
  let topN : Fin 4 → Fin N := fun _ => ⟨N - 1, by omega⟩
  -- Step A: `E₁ x := (E topN).northNorm (E x)` so `E₁ topN = B²_T`
  let E₁ : (Fin 4 → Fin N) → ShapeEllipseU T := fun x => (E topN).northNorm (E x)
  have hE1_top : (E₁ topN).toSet = unitDisk2DU T := northNorm_self (E topN)
  have hE1_sub : ∀ x, (E₁ x).toSet ⊆ unitDisk2DU T := fun x => by
    rw [← hE1_top]; dsimp only [E₁]; rw [northNorm_subset_iff, ← hord]
    intro i; exact Fin.le_def.2 (by change (x i).1 ≤ N - 1; have := (x i).2; omega)
  have hE1_mu : IsInfinitesimal (1 - (E₁ botN).muMax (E₁ topN)) := by
    have hmu_eq : (E₁ botN).muMax (E₁ topN) = (E botN).muMax (E topN) := by
      dsimp only [E₁, northNorm]
      exact affineMap_muMax (E botN) (E topN) _ _ _ _ _ _ _
    rwa [hmu_eq]
  -- Step B: rotate by `-θ₀` where `θ₀` is the major-axis angle of `E₁ botN`
  obtain ⟨θ₀, hθ0_max, hθ0_min⟩ := exists_principal_angle (E₁ botN)
  let E₂ : (Fin 4 → Fin N) → ShapeEllipseU T := fun x => (E₁ x).rotate (-θ₀)
  have hE2_top : (E₂ topN).toSet = unitDisk2DU T := by
    ext p
    have h1 := affineMap_mem_toSet_iff (E₁ topN) (cosU T (-θ₀)) (-sinU T (-θ₀))
      (sinU T (-θ₀)) (cosU T (-θ₀)) 0 0 (by
        have hc := cosU_sq_add_sinU_sq T (-θ₀)
        have : cosU T (-θ₀) * cosU T (-θ₀) - -sinU T (-θ₀) * sinU T (-θ₀) = 1 := by linarith
        rw [this]; exact one_ne_zero)
      (cosU T θ₀ * p.1 - sinU T θ₀ * p.2, sinU T θ₀ * p.1 + cosU T θ₀ * p.2)
    have hcs := cosU_sq_add_sinU_sq T θ₀
    have hpt : (cosU T (-θ₀) * (cosU T θ₀ * p.1 - sinU T θ₀ * p.2) +
        -sinU T (-θ₀) * (sinU T θ₀ * p.1 + cosU T θ₀ * p.2) + 0,
        sinU T (-θ₀) * (cosU T θ₀ * p.1 - sinU T θ₀ * p.2) +
        cosU T (-θ₀) * (sinU T θ₀ * p.1 + cosU T θ₀ * p.2) + 0) = p := by
      rw [cosU_neg, sinU_neg]
      ext
      · dsimp only
        have h1 : cosU T θ₀ * (cosU T θ₀ * p.1 - sinU T θ₀ * p.2) +
            -(-sinU T θ₀) * (sinU T θ₀ * p.1 + cosU T θ₀ * p.2) + 0 =
            (cosU T θ₀ ^ 2 + sinU T θ₀ ^ 2) * p.1 := by ring
        rw [h1, hcs, one_mul]
      · dsimp only
        have h2 : -sinU T θ₀ * (cosU T θ₀ * p.1 - sinU T θ₀ * p.2) +
            cosU T θ₀ * (sinU T θ₀ * p.1 + cosU T θ₀ * p.2) + 0 =
            (cosU T θ₀ ^ 2 + sinU T θ₀ ^ 2) * p.2 := by ring
        rw [h2, hcs, one_mul]
    rw [hpt] at h1
    change p ∈ ((E₁ topN).rotate (-θ₀)).toSet ↔ p ∈ unitDisk2DU T
    dsimp only [rotate]
    rw [h1, hE1_top]
    simp only [unitDisk2DU, Set.mem_ofPred_eq]
    have hsq : (cosU T θ₀ * p.1 - sinU T θ₀ * p.2) ^ 2 +
        (sinU T θ₀ * p.1 + cosU T θ₀ * p.2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      have hid : (cosU T θ₀ * p.1 - sinU T θ₀ * p.2) ^ 2 +
          (sinU T θ₀ * p.1 + cosU T θ₀ * p.2) ^ 2 =
          (cosU T θ₀ ^ 2 + sinU T θ₀ ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by ring
      rw [hid, hcs, one_mul]
    rw [hsq]
  have hE2_sub : ∀ x, (E₂ x).toSet ⊆ unitDisk2DU T := fun x => by
    rw [← hE2_top]; dsimp only [E₂, E₁]; rw [rotate_subset_iff, northNorm_subset_iff, ← hord]
    intro i; exact Fin.le_def.2 (by change (x i).1 ≤ N - 1; have := (x i).2; omega)
  have hE2_bot_aMax : (E₂ botN).halfWidth (1, 0) = (E₁ botN).aMax := by
    dsimp only [E₂, rotate]
    rw [affineMap_halfWidth, cosU_neg, sinU_neg]
    simpa [mul_zero, add_zero, zero_add] using hθ0_max
  have hE2_bot_aMin : (E₂ botN).halfWidth (0, 1) = (E₁ botN).aMin := by
    dsimp only [E₂, rotate]
    rw [affineMap_halfWidth, cosU_neg, sinU_neg]
    simpa [mul_zero, add_zero, zero_add] using hθ0_min
  have hE2_bot_s11_eq : sqrtU T (E₂ botN).s11 = (E₁ botN).aMax := by
    simpa [halfWidth, quadForm] using hE2_bot_aMax
  have hE2_bot_s12_zero : (E₂ botN).s12 = 0 := by
    have h1 : (E₂ botN).s11 = (E₁ botN).aMax ^ 2 := by
      rw [← hE2_bot_s11_eq, sqrtU_sq T (E₂ botN).hs11.le]
    have h2 : (E₂ botN).s22 = (E₁ botN).aMin ^ 2 := by
      have h' : sqrtU T (E₂ botN).s22 = (E₁ botN).aMin := by
        simpa [halfWidth, quadForm] using hE2_bot_aMin
      rw [← h', sqrtU_sq T (E₂ botN).s22_pos.le]
    have hdet2 : (E₂ botN).det = (E₁ botN).det := by
      dsimp only [E₂, rotate]; rw [affineMap_det]
      have hc := cosU_sq_add_sinU_sq T (-θ₀)
      have hid : cosU T (-θ₀) * cosU T (-θ₀) - -sinU T (-θ₀) * sinU T (-θ₀) =
          cosU T (-θ₀) ^ 2 + sinU T (-θ₀) ^ 2 := by ring
      rw [hid, hc, one_pow, one_mul]
    have hprod := aMin_mul_aMax T (E₁ botN)
    have hsq_det : sqrtU T (E₁ botN).det ^ 2 = (E₁ botN).det := sqrtU_sq T (E₁ botN).det_pos.le
    have hs12_sq : (E₂ botN).s12 ^ 2 = 0 := by
      have hdet_def : (E₂ botN).det = (E₂ botN).s11 * (E₂ botN).s22 - (E₂ botN).s12 ^ 2 := rfl
      have hmul : (E₂ botN).s11 * (E₂ botN).s22 = (E₁ botN).det := by
        rw [h1, h2, ← mul_pow, mul_comm, hprod, hsq_det]
      linarith only [hdet_def, hdet2, hmul]
    exact sq_eq_zero_iff.1 hs12_sq
  have hE2_s11_inf : IsInfinitesimal (1 - sqrtU T (E₂ botN).s11) := by
    have haMax_ge : (E₁ botN).muMax (E₁ topN) ≤ (E₁ botN).aMax := by
      obtain ⟨u, hu1, hmu⟩ := exists_unit_halfWidth_div_eq_muMax T (E₁ botN) (E₁ topN)
      rw [← hmu]
      have htop_hw : (E₁ topN).halfWidth u = 1 := by
        have h1 := (subset_iff_supportFn_le T (E₁ topN) (unitDisk T)).1
          (by rw [hE1_top, unitDisk_toSet]) u
        have h2 := (subset_iff_supportFn_le T (unitDisk T) (E₁ topN)).1
          (by rw [hE1_top, unitDisk_toSet]) u
        have h3 := (subset_iff_supportFn_le T (E₁ topN) (unitDisk T)).1
          (by rw [hE1_top, unitDisk_toSet]) (-u.1, -u.2)
        have h4 := (subset_iff_supportFn_le T (unitDisk T) (E₁ topN)).1
          (by rw [hE1_top, unitDisk_toSet]) (-u.1, -u.2)
        have hu1' : (-u.1) ^ 2 + (-u.2) ^ 2 = 1 := by linarith only [hu1]
        have heq1 : (E₁ topN).supportFn u = 1 :=
          le_antisymm (by simpa [unitDisk, supportFn, halfWidth, quadForm, hu1, sqrtU_one] using h1)
            (by simpa [unitDisk, supportFn, halfWidth, quadForm, hu1, sqrtU_one] using h2)
        have heq2 : (E₁ topN).supportFn (-u.1, -u.2) = 1 :=
          le_antisymm (by simpa [unitDisk, supportFn, halfWidth, quadForm, hu1, sqrtU_one] using h3)
            (by simpa [unitDisk, supportFn, halfWidth, quadForm, hu1, sqrtU_one] using h4)
        have havg : (E₁ topN).halfWidth u = ((E₁ topN).supportFn u + (E₁ topN).supportFn (-u.1, -u.2)) / 2 := by
          simp only [supportFn, halfWidth, quadForm]
          have hq : (E₁ topN).s11 * (-u.1) ^ 2 + 2 * (E₁ topN).s12 * (-u.1) * (-u.2) +
              (E₁ topN).s22 * (-u.2) ^ 2 = (E₁ topN).s11 * u.1 ^ 2 +
              2 * (E₁ topN).s12 * u.1 * u.2 + (E₁ topN).s22 * u.2 ^ 2 := by ring
          rw [hq]; ring
        linarith only [havg, heq1, heq2]
      rw [htop_hw, div_one]
      exact (aMin_le_halfWidth_le_aMax_ultra T (E₁ botN) hu1).2
    have haMax_le : sqrtU T (E₂ botN).s11 ≤ 1 := by
      have h1 := (subset_iff_supportFn_le T (E₂ botN) (unitDisk T)).1
        (by rw [unitDisk_toSet]; exact hE2_sub botN) (1, 0)
      have h2 := (subset_iff_supportFn_le T (E₂ botN) (unitDisk T)).1
        (by rw [unitDisk_toSet]; exact hE2_sub botN) (-1, 0)
      have hs1 : (E₂ botN).cx + sqrtU T (E₂ botN).s11 ≤ 1 := by
        simpa [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one] using h1
      have hs2 : -(E₂ botN).cx + sqrtU T (E₂ botN).s11 ≤ 1 := by
        simpa [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one] using h2
      linarith only [hs1, hs2]
    refine hE1_mu.of_abs_le ?_
    rw [hE2_bot_s11_eq] at haMax_le ⊢
    have hmu_le1 : (E₁ botN).muMax (E₁ topN) ≤ 1 :=
      muMax_le_one_of_subset ((hord botN topN).1 (fun i => Fin.le_def.2 (by dsimp [botN, topN]; omega))
        |> (northNorm_subset_iff (E topN) _ _).2)
    rw [abs_of_nonneg (by linarith only [haMax_le]), abs_of_nonneg (by linarith only [hmu_le1])]
    linarith only [haMax_ge]
  obtain ⟨hcx_inf, hcy_inf⟩ := fullDiam_center_inf (hE2_sub botN) hE2_s11_inf
  -- Step C: translate by `-c(E₂ botN)` and shrink by `lam := (1 + |cx| + |cy|)⁻¹`
  set cx₀ := (E₂ botN).cx
  set cy₀ := (E₂ botN).cy
  set lam : T.carrier := (1 + |cx₀| + |cy₀|)⁻¹
  have hden_ge : (1 : T.carrier) ≤ 1 + |cx₀| + |cy₀| := by
    linarith only [abs_nonneg cx₀, abs_nonneg cy₀]
  have hlam_pos : 0 < lam := inv_pos.2 (by linarith only [hden_ge])
  have hlam_inf : IsInfinitesimal (1 - lam) := by
    have hsum : IsInfinitesimal (|cx₀| + |cy₀|) := by
      have h1 : IsInfinitesimal |cx₀| := hcx_inf.of_abs_le (by rw [abs_abs])
      have h2 : IsInfinitesimal |cy₀| := hcy_inf.of_abs_le (by rw [abs_abs])
      exact h1.add h2
    refine hsum.of_abs_le ?_
    have h1 : 1 - lam = (|cx₀| + |cy₀|) / (1 + |cx₀| + |cy₀|) := by
      dsimp only [lam]; field_simp [(show (1 : T.carrier) + |cx₀| + |cy₀| ≠ 0 by linarith only [hden_ge])]
      ring
    have hnn_sum : 0 ≤ |cx₀| + |cy₀| := add_nonneg (abs_nonneg cx₀) (abs_nonneg cy₀)
    rw [h1, abs_of_nonneg (div_nonneg hnn_sum (by linarith only [hden_ge])),
      abs_of_nonneg hnn_sum]
    exact div_le_self hnn_sum hden_ge
  let E₃ : (Fin 4 → Fin N) → ShapeEllipseU T := fun x =>
    (E₂ x).affineMap lam 0 0 lam (-(lam * cx₀)) (-(lam * cy₀)) (by
      have : lam * lam - 0 * 0 = lam ^ 2 := by ring
      rw [this]; exact (sq_pos_of_pos hlam_pos).ne')
  set a₀ := lam * sqrtU T (E₂ botN).s11
  have ha0_pos : 0 < a₀ := mul_pos hlam_pos (sqrtU_pos T (E₂ botN).hs11)
  have ha0_inf : IsInfinitesimal (1 - a₀) := by
    have hid : 1 - a₀ = (1 - lam) + lam * (1 - sqrtU T (E₂ botN).s11) := by dsimp [a₀]; ring
    rw [hid]
    have hlam_fin : IsFinite lam := by
      have : IsInfinitesimal (lam - 1) := by simpa using hlam_inf.neg
      have h := this.isFinite.add (isFinite_ofReal T 1)
      simpa [map_one] using h
    exact hlam_inf.add (hE2_s11_inf.mul_finite hlam_fin |> fun h => by rwa [mul_comm])
  -- Compute constant area scale factor `cArea`
  set m11_n := sqrtU T ((E topN).s22 / (E topN).det)
  set m22_n := 1 / sqrtU T (E topN).s22
  set cArea := lam ^ 2 * (m11_n * m22_n)
  have hcArea_pos : 0 < cArea := by
    have h1 : 0 < m11_n := sqrtU_pos T (div_pos (E topN).s22_pos (E topN).hdet)
    have h2 : 0 < m22_n := one_div_pos.2 (sqrtU_pos T (E topN).s22_pos)
    positivity
  refine ⟨E₃, a₀, cArea, ha0_pos, ha0_inf, hcArea_pos, ?_, ?_, ?_⟩
  · intro x
    dsimp only [E₃, E₂, E₁, rotate, northNorm]
    rw [affineMap_area, affineMap_area, affineMap_area]
    have h1 : |lam * lam - 0 * 0| = lam ^ 2 := by
      rw [show lam * lam - 0 * 0 = lam ^ 2 by ring, abs_of_pos (sq_pos_of_pos hlam_pos)]
    have h2 : |cosU T (-θ₀) * cosU T (-θ₀) - -sinU T (-θ₀) * sinU T (-θ₀)| = 1 := by
      have hc := cosU_sq_add_sinU_sq T (-θ₀)
      rw [show cosU T (-θ₀) * cosU T (-θ₀) - -sinU T (-θ₀) * sinU T (-θ₀) = 1 by linarith, abs_one]
    have h3 : |m11_n * m22_n - -((E topN).s12) / sqrtU T ((E topN).s22 * (E topN).det) * 0| =
        m11_n * m22_n := by
      have hm1 : 0 < m11_n := sqrtU_pos T (div_pos (E topN).s22_pos (E topN).hdet)
      have hm2 : 0 < m22_n := one_div_pos.2 (sqrtU_pos T (E topN).s22_pos)
      rw [mul_zero, sub_zero, abs_of_pos (mul_pos hm1 hm2)]
    rw [h1, h2, h3]; dsimp only [cArea]; ring
  · intro x y
    dsimp only [E₃, E₂, E₁]
    rw [affineMap_subset_iff, rotate_subset_iff, northNorm_subset_iff, ← hord]
  · intro x
    have hbot_le_x : (E₃ botN).toSet ⊆ (E₃ x).toSet := by
      dsimp only [E₃, E₂, E₁]
      rw [affineMap_subset_iff, rotate_subset_iff, northNorm_subset_iff, ← hord]
      intro i; exact Fin.le_def.2 (Nat.zero_le _)
    have hpm : ∀ sgn : T.carrier, sgn ^ 2 = 1 → (sgn * a₀, 0) ∈ (E₃ botN).toSet := by
      intro sgn hsgn
      have hmem2 : (cx₀ + sgn * sqrtU T (E₂ botN).s11, cy₀) ∈ (E₂ botN).toSet := by
        rw [mem_toSet_iff_le_det]
        simp only [det, cx₀, cy₀]
        rw [hE2_bot_s12_zero]
        have hsq := sqrtU_sq T (E₂ botN).hs11.le
        have h1 : (E₂ botN).s22 * (sgn * sqrtU T (E₂ botN).s11) ^ 2 =
            (E₂ botN).s11 * (E₂ botN).s22 := by
          have : (sgn * sqrtU T (E₂ botN).s11) ^ 2 = sgn ^ 2 * sqrtU T (E₂ botN).s11 ^ 2 := by ring
          rw [this, hsgn, hsq]; ring
        have hsub0 : (E₂ botN).cx + sgn * sqrtU T (E₂ botN).s11 - (E₂ botN).cx =
            sgn * sqrtU T (E₂ botN).s11 := by ring
        rw [hsub0, sub_self]; nlinarith only [h1]
      have htr := (affineMap_mem_toSet_iff (E₂ botN) lam 0 0 lam (-(lam * cx₀)) (-(lam * cy₀))
        (by rw [show lam * lam - 0 * 0 = lam ^ 2 by ring]; exact (sq_pos_of_pos hlam_pos).ne')
        (cx₀ + sgn * sqrtU T (E₂ botN).s11, cy₀)).2 hmem2
      have hpt : (lam * (cx₀ + sgn * sqrtU T (E₂ botN).s11) + 0 * cy₀ + -(lam * cx₀),
          0 * (cx₀ + sgn * sqrtU T (E₂ botN).s11) + lam * cy₀ + -(lam * cy₀)) = (sgn * a₀, 0) := by
        ext <;> dsimp [a₀] <;> ring
      rwa [hpt] at htr
    refine ⟨hbot_le_x (by simpa using hpm (-1) (by norm_num)),
            hbot_le_x (by simpa using hpm 1 (by norm_num)), ?_⟩
    intro p hp
    have hp_top : p ∈ (E₃ topN).toSet := by
      have hle : (E₃ x).toSet ⊆ (E₃ topN).toSet := by
        dsimp only [E₃, E₂, E₁]
        rw [affineMap_subset_iff, rotate_subset_iff, northNorm_subset_iff, ← hord]
        intro i; exact Fin.le_def.2 (by change (x i).1 ≤ N - 1; have := (x i).2; omega)
      exact hle hp
    let q : T.carrier × T.carrier := (p.1 / lam + cx₀, p.2 / lam + cy₀)
    have hq_pt : (lam * q.1 + 0 * q.2 + -(lam * cx₀), 0 * q.1 + lam * q.2 + -(lam * cy₀)) = p := by
      dsimp [q]; ext <;> field_simp [hlam_pos.ne'] <;> ring
    have hq_mem : q ∈ (E₂ topN).toSet := by
      rw [← hq_pt] at hp_top
      exact (affineMap_mem_toSet_iff (E₂ topN) lam 0 0 lam (-(lam * cx₀)) (-(lam * cy₀)) _ q).1 hp_top
    rw [hE2_top] at hq_mem
    simp only [unitDisk2DU, Set.mem_ofPred_eq] at hq_mem ⊢
    -- `q.1^2 + q.2^2 ≤ 1`, and `p = lam * (q - c₀)`, so `‖p‖ ≤ lam * (1 + |cx₀| + |cy₀|) = 1`.
    have hq1_le : |q.1| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith only [hq_mem, sq_nonneg q.2,
        sq_nonneg (q.1 - 1), sq_nonneg (q.1 + 1)]
    have hq2_le : |q.2| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith only [hq_mem, sq_nonneg q.1,
        sq_nonneg (q.2 - 1), sq_nonneg (q.2 + 1)]
    have hp1 : p.1 = lam * (q.1 - cx₀) := by dsimp [q]; field_simp [hlam_pos.ne']; ring
    have hp2 : p.2 = lam * (q.2 - cy₀) := by dsimp [q]; field_simp [hlam_pos.ne']; ring
    have hnorm : (q.1 - cx₀) ^ 2 + (q.2 - cy₀) ^ 2 ≤ (1 + |cx₀| + |cy₀|) ^ 2 := by
      have h1 : -2 * q.1 * cx₀ ≤ 2 * |cx₀| := by
        have hm : |q.1 * cx₀| ≤ |cx₀| := by
          rw [abs_mul]; nlinarith only [hq1_le, abs_nonneg cx₀]
        nlinarith only [neg_le_abs (q.1 * cx₀), hm]
      have h2 : -2 * q.2 * cy₀ ≤ 2 * |cy₀| := by
        have hm : |q.2 * cy₀| ≤ |cy₀| := by
          rw [abs_mul]; nlinarith only [hq2_le, abs_nonneg cy₀]
        nlinarith only [neg_le_abs (q.2 * cy₀), hm]
      nlinarith only [hq_mem, h1, h2, sq_abs cx₀, sq_abs cy₀, abs_nonneg cx₀, abs_nonneg cy₀]
    rw [hp1, hp2]
    have hmul := mul_le_mul_of_nonneg_left hnorm (sq_nonneg lam)
    have hprod : lam ^ 2 * (1 + |cx₀| + |cy₀|) ^ 2 = 1 := by
      dsimp [lam]; field_simp [(show (1 : T.carrier) + |cx₀| + |cy₀| ≠ 0 by linarith only [hden_ge])]
    nlinarith only [hmul, hprod]

/-! ### Part 5: Dispatching `thm_5_4_w2a` and `thm_3_6_nonosc_full_diam` -/

/-- Helper: given a 4D full-diameter monochromatic grid `S` on `[M₀ + 1]^4` and two coordinates
`a < b` in `{0, 1, 2}` with equal witness sign `χStar a = χStar b` and `4 - r ≤ b`,
`thm_5_4_w2a` yields `False`. -/
lemma close_via_w2a {T : UltraTree} {r M₀ M_w2a : ℕ}
    (hM_le : M_w2a + 1 ≤ M₀)
    (hW2a : ∀ (T' : UltraTree) (E : (Fin 3 → Fin M_w2a) → ShapeEllipseU T'),
      (∀ x y : Fin 3 → Fin M_w2a, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet) →
      (∀ x, IsInfinitesimal (E x).area) →
      (∀ x y, x 2 < y 2 → IsLittleO (E x).area (E y).area) →
      (∀ x y, x 2 = y 2 → x 1 < y 1 → IsLittleO (E x).area (E y).area) →
      (∃ a₀ η : T'.carrier, 0 < a₀ ∧ IsInfinitesimal (1 - a₀) ∧ 0 ≤ η ∧ IsInfinitesimal η ∧
        ∀ x, (-a₀, 0) ∈ (E x).toSet ∧ (a₀, 0) ∈ (E x).toSet ∧
          (E x).supportFn (1, 0) ≤ 1 + η ∧ (E x).supportFn (-1, 0) ≤ 1 + η) →
      (∀ u v : Fin 3 → Fin M_w2a, u 2 < v 2 →
        ((v 0 < u 0 ∧ u 1 ≤ v 1) ∨ (v 1 < u 1 ∧ u 0 ≤ v 0)) →
        ∃ z : T'.carrier × T'.carrier, z ∈ (E u).toSet ∧ z ∉ (E v).toSet ∧
          st T' z.1 = 1 ∧ st T' z.2 = 0) →
      False)
    (S : (Fin 4 → Fin (M₀ + 1)) → ShapeEllipseU T)
    (a₀ : T.carrier) (ha0_pos : 0 < a₀) (ha0_inf : IsInfinitesimal (1 - a₀))
    (hord : ∀ x y, x ≤ y ↔ (S x).toSet ⊆ (S y).toSet)
    (harea_inf : ∀ x, IsInfinitesimal (S x).area)
    (hexp : ∀ (j : Fin 4), 4 - r ≤ j.1 → ∀ x y,
      (∀ k : Fin 4, j.1 < k.1 → x k = y k) → x j < y j → IsLittleO (S x).area (S y).area)
    (hgeom : ∀ x, (-a₀, 0) ∈ (S x).toSet ∧ (a₀, 0) ∈ (S x).toSet ∧ (S x).toSet ⊆ unitDisk2DU T)
    (χStar : Fin 3 → Bool)
    (hWit : ∀ (j : Fin 3) (u v : Fin 4 → Fin (M₀ + 1)),
      (∀ i, 1 ≤ (u i).1 ∧ (u i).1 < M₀) → (∀ i, 1 ≤ (v i).1 ∧ (v i).1 < M₀) →
      v j.castSucc < u j.castSucc →
      (∀ k : Fin 4, k ≠ j.castSucc → u k ≤ v k) →
      ∃ z : T.carrier × T.carrier, z ∈ (S u).toSet ∧ z ∉ (S v).toSet ∧
        st T z.1 = (if χStar j then 1 else -1) ∧ st T z.2 = 0)
    (a b : Fin 3) (hab : a < b) (hb_exp : 4 - r ≤ b.1) (hχ : χStar a = χStar b) :
    False := by
  let flip : Bool := !χStar a
  let S' : (Fin 4 → Fin (M₀ + 1)) → ShapeEllipseU T := fun x =>
    if flip then reflectX (S x) else S x
  have hS'_ord : ∀ x y, x ≤ y ↔ (S' x).toSet ⊆ (S' y).toSet := fun x y => by
    dsimp only [S']; cases flip <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact hord x y
    · rw [reflectX_subset_iff]; exact hord x y
  have hS'_area : ∀ x, (S' x).area = (S x).area := fun x => by
    dsimp only [S']; cases flip <;> simp only [↓reduceIte, Bool.false_eq_true, reflectX_area]
  -- Embed `Fin 3 → Fin M_w2a` into `{1, ..., M₀ - 1}^4` via `(a, b, 3)` (fixing unused coord at `1`)
  let emb : (Fin 3 → Fin M_w2a) → (Fin 4 → Fin (M₀ + 1)) := fun w k =>
    if k = a.castSucc then ⟨(w 0).1 + 1, by have := (w 0).2; omega⟩
    else if k = b.castSucc then ⟨(w 1).1 + 1, by have := (w 1).2; omega⟩
    else if k = 3 then ⟨(w 2).1 + 1, by have := (w 2).2; omega⟩
    else ⟨1, by omega⟩
  have hemb_in : ∀ w i, 1 ≤ (emb w i).1 ∧ (emb w i).1 < M₀ := fun w i => by
    have h0 := (w 0).2; have h1 := (w 1).2; have h2 := (w 2).2
    have hMl : M_w2a + 1 ≤ M₀ := hM_le
    dsimp only [emb]
    split_ifs <;> dsimp only <;> omega
  have ha_ne_b : a.castSucc ≠ b.castSucc := fun h => by
    have : a = b := Fin.castSucc_injective 3 h
    exact (ne_of_lt hab) this
  have ha_ne_3 : a.castSucc ≠ (3 : Fin 4) := fun h => by
    have h1 := a.2; have h2 : (a.castSucc : Fin 4).1 = 3 := congrArg Fin.val h
    simp only [Fin.val_castSucc] at h2; omega
  have hb_ne_3 : b.castSucc ≠ (3 : Fin 4) := fun h => by
    have h1 := b.2; have h2 : (b.castSucc : Fin 4).1 = 3 := congrArg Fin.val h
    simp only [Fin.val_castSucc] at h2; omega
  have hemb_a : ∀ w, (emb w a.castSucc).1 = (w 0).1 + 1 := fun w => by simp [emb]
  have hemb_b : ∀ w, (emb w b.castSucc).1 = (w 1).1 + 1 := fun w => by simp [emb, ha_ne_b.symm]
  have hemb_3 : ∀ w, (emb w 3).1 = (w 2).1 + 1 := fun w => by simp [emb, ha_ne_3.symm, hb_ne_3.symm]
  let E3 : (Fin 3 → Fin M_w2a) → ShapeEllipseU T := fun w => S' (emb w)
  refine hW2a T E3 ?_ ?_ ?_ ?_ ?_ ?_
  · intro x y
    rw [← hS'_ord]
    constructor
    · intro hxy k
      dsimp only [emb]
      split_ifs
      · exact Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 (hxy 0)) 1)
      · exact Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 (hxy 1)) 1)
      · exact Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 (hxy 2)) 1)
      · exact le_rfl
    · intro hxy i
      fin_cases i
      · have h := Fin.le_def.1 (hxy a.castSucc); rw [hemb_a, hemb_a] at h
        exact Fin.le_def.2 (by change (x 0).1 ≤ (y 0).1; omega)
      · have h := Fin.le_def.1 (hxy b.castSucc); rw [hemb_b, hemb_b] at h
        exact Fin.le_def.2 (by change (x 1).1 ≤ (y 1).1; omega)
      · have h := Fin.le_def.1 (hxy 3); rw [hemb_3, hemb_3] at h
        exact Fin.le_def.2 (by change (x 2).1 ≤ (y 2).1; omega)
  · intro x; dsimp only [E3]; rw [hS'_area]; exact harea_inf (emb x)
  · intro x y hlt
    dsimp only [E3]; rw [hS'_area, hS'_area]
    refine hexp 3 (by omega) (emb x) (emb y) (fun k hk => by omega) ?_
    exact Fin.lt_def.2 (by rw [hemb_3, hemb_3]; exact Nat.add_lt_add_right (Fin.lt_def.1 hlt) 1)
  · intro x y heq hlt
    dsimp only [E3]; rw [hS'_area, hS'_area]
    refine hexp b.castSucc hb_exp (emb x) (emb y) (fun k hk => ?_) ?_
    · dsimp only [emb]
      have hka : k ≠ a.castSucc := fun h => by
        have h1 : k.1 = a.1 := by simpa using congrArg Fin.val h
        have h2 : a.1 < b.1 := hab
        have h3 : b.1 < k.1 := hk
        omega
      have hkb : k ≠ b.castSucc := fun h => by
        have h1 : k.1 = b.1 := by simpa using congrArg Fin.val h
        have h3 : b.1 < k.1 := hk
        omega
      simp only [hka, hkb, ↓reduceIte]
      by_cases hk3 : k = 3
      · simp only [hk3, ↓reduceIte]; exact Fin.ext (by dsimp; rw [heq])
      · simp only [hk3, ↓reduceIte]
    · exact Fin.lt_def.2 (by rw [hemb_b, hemb_b]; exact Nat.add_lt_add_right (Fin.lt_def.1 hlt) 1)
  · refine ⟨a₀, 0, ha0_pos, ha0_inf, le_rfl, isInfinitesimal_zero T, fun x => ?_⟩
    have hg := hgeom (emb x)
    have hsup1 : (S (emb x)).supportFn (1, 0) ≤ 1 := by
      have h := (subset_iff_supportFn_le T (S (emb x)) (unitDisk T)).1
        (by rw [unitDisk_toSet]; exact hg.2.2) (1, 0)
      simpa [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one] using h
    have hsup2 : (S (emb x)).supportFn (-1, 0) ≤ 1 := by
      have h := (subset_iff_supportFn_le T (S (emb x)) (unitDisk T)).1
        (by rw [unitDisk_toSet]; exact hg.2.2) (-1, 0)
      simpa [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one] using h
    dsimp only [E3, S']; rw [add_zero]
    cases flip <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact ⟨hg.1, hg.2.1, hsup1, hsup2⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · have h := (reflectX_mem_iff (S (emb x)) (a₀, 0)).2 hg.2.1; simpa using h
      · have h := (reflectX_mem_iff (S (emb x)) (-a₀, 0)).2 hg.1; simpa using h
      · rw [(reflectX_supportFn_e1 _).1]; exact hsup2
      · rw [(reflectX_supportFn_e1 _).2]; exact hsup1
  · intro u v hu2v hpair
    have hget : ∀ (j : Fin 3), χStar j = χStar a →
        emb v j.castSucc < emb u j.castSucc →
        (∀ k : Fin 4, k ≠ j.castSucc → emb u k ≤ emb v k) →
        ∃ z : T.carrier × T.carrier, z ∈ (E3 u).toSet ∧ z ∉ (E3 v).toSet ∧
          st T z.1 = 1 ∧ st T z.2 = 0 := by
      intro j hjχ hlt hle
      obtain ⟨z, hzu, hzv, hst1, hst2⟩ := hWit j (emb u) (emb v) (hemb_in u) (hemb_in v) hlt hle
      rw [hjχ] at hst1
      dsimp only [E3, S', flip]
      rcases Bool.eq_false_or_eq_true (χStar a) with hχa | hχa
      · simp only [hχa, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst1 ⊢
        exact ⟨z, hzu, hzv, hst1, hst2⟩
      · simp only [hχa, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hst1 ⊢
        have hz1_fin : IsFinite z.1 := by
          have hmem := (hgeom (emb u)).2.2 hzu
          simp only [unitDisk2DU, Set.mem_ofPred_eq] at hmem
          refine ⟨1, ?_⟩
          rw [map_one, abs_le]
          constructor <;> nlinarith only [hmem, sq_nonneg z.2, sq_nonneg (z.1 - 1), sq_nonneg (z.1 + 1)]
        refine ⟨(-z.1, z.2), (reflectX_mem_iff _ z).2 hzu,
          fun h => hzv ((reflectX_mem_iff _ z).1 h), ?_, hst2⟩
        rw [st_neg hz1_fin, hst1]; norm_num
    rcases hpair with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · refine hget a rfl ?_ ?_
      · exact Fin.lt_def.2 (by rw [hemb_a, hemb_a]; exact Nat.add_lt_add_right (Fin.lt_def.1 h0) 1)
      · intro k hk
        dsimp only [emb]; simp only [hk, ↓reduceIte]
        split_ifs
        · exact Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 h1) 1)
        · exact Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 hu2v.le) 1)
        · exact le_rfl
    · refine hget b hχ.symm ?_ ?_
      · exact Fin.lt_def.2 (by rw [hemb_b, hemb_b]; exact Nat.add_lt_add_right (Fin.lt_def.1 h1) 1)
      · intro k hk
        dsimp only [emb]
        by_cases hka : k = a.castSucc
        · simp only [hka, ↓reduceIte]
          exact Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 h0) 1)
        · simp only [hka, hk, ↓reduceIte]
          by_cases hk3 : k = 3
          · simp only [hk3, ↓reduceIte]
            exact Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 hu2v.le) 1)
          · simp only [hk3, ↓reduceIte]; exact le_rfl

/-- Helper: close the remaining subcase `r = 2 ∧ χStar 0 = χStar 1` via `eastNorm` and
`thm_3_6_nonosc_full_diam`. -/
lemma close_via_nonosc {T : UltraTree} {M₀ : ℕ} (hM₀ : 6 ≤ M₀)
    (S : (Fin 4 → Fin (M₀ + 1)) → ShapeEllipseU T)
    (a₀ : T.carrier) (_ha0_pos : 0 < a₀) (ha0_inf : IsInfinitesimal (1 - a₀))
    (hord : ∀ x y, x ≤ y ↔ (S x).toSet ⊆ (S y).toSet)
    (hexp3 : ∀ x y, x 3 < y 3 → IsLittleO (S x).area (S y).area)
    (hpinch : ∀ x y, x 2 = y 2 → x 3 = y 3 → IsInfinitesimal ((S y).area / (S x).area - 1))
    (hgeom : ∀ x, (-a₀, 0) ∈ (S x).toSet ∧ (a₀, 0) ∈ (S x).toSet ∧ (S x).toSet ⊆ unitDisk2DU T)
    (χStar : Fin 3 → Bool)
    (hWit : ∀ (j : Fin 3) (u v : Fin 4 → Fin (M₀ + 1)),
      (∀ i, 1 ≤ (u i).1 ∧ (u i).1 < M₀) → (∀ i, 1 ≤ (v i).1 ∧ (v i).1 < M₀) →
      v j.castSucc < u j.castSucc →
      (∀ k : Fin 4, k ≠ j.castSucc → u k ≤ v k) →
      ∃ z : T.carrier × T.carrier, z ∈ (S u).toSet ∧ z ∉ (S v).toSet ∧
        st T z.1 = (if χStar j then 1 else -1) ∧ st T z.2 = 0)
    (hχ01 : χStar 0 = χStar 1) :
    False := by
  let flip : Bool := !χStar 0
  let S' : (Fin 4 → Fin (M₀ + 1)) → ShapeEllipseU T := fun x =>
    if flip then reflectX (S x) else S x
  have hS'_ord : ∀ x y, x ≤ y ↔ (S' x).toSet ⊆ (S' y).toSet := fun x y => by
    dsimp only [S']; cases flip <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact hord x y
    · rw [reflectX_subset_iff]; exact hord x y
  have hS'_area : ∀ x, (S' x).area = (S x).area := fun x => by
    dsimp only [S']; cases flip <;> simp only [↓reduceIte, Bool.false_eq_true, reflectX_area]
  have hS'_geom : ∀ x, (-a₀, 0) ∈ (S' x).toSet ∧ (a₀, 0) ∈ (S' x).toSet ∧
      (S' x).toSet ⊆ unitDisk2DU T := fun x => by
    have hg := hgeom x
    dsimp only [S']
    cases flip <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact hg
    · refine ⟨?_, ?_, ?_⟩
      · have h := (reflectX_mem_iff (S x) (a₀, 0)).2 hg.2.1; simpa using h
      · have h := (reflectX_mem_iff (S x) (-a₀, 0)).2 hg.1; simpa using h
      · intro p hp
        have hq := (reflectX_mem_iff (S x) (-p.1, p.2)).1 (by simpa using hp)
        have hb := hg.2.2 hq
        simp only [unitDisk2DU, Set.mem_ofPred_eq] at hb ⊢
        linarith only [hb]
  have hS'_wit : ∀ (j : Fin 2) (u v : Fin 4 → Fin (M₀ + 1)),
      (∀ i, 1 ≤ (u i).1 ∧ (u i).1 < M₀) → (∀ i, 1 ≤ (v i).1 ∧ (v i).1 < M₀) →
      v j.castSucc.castSucc < u j.castSucc.castSucc →
      (∀ k : Fin 4, k ≠ j.castSucc.castSucc → u k ≤ v k) →
      ∃ z : T.carrier × T.carrier, z ∈ (S' u).toSet ∧ z ∉ (S' v).toSet ∧
        st T z.1 = 1 ∧ st T z.2 = 0 := by
    intro j u v hu hv hlt hle
    obtain ⟨z, hzu, hzv, hst1, hst2⟩ := hWit j.castSucc u v hu hv hlt hle
    have hjχ : χStar j.castSucc = χStar 0 := by
      fin_cases j
      · rfl
      · exact hχ01.symm
    rw [hjχ] at hst1
    dsimp only [S', flip]
    rcases Bool.eq_false_or_eq_true (χStar 0) with hχ0 | hχ0
    · simp only [hχ0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst1 ⊢
      exact ⟨z, hzu, hzv, hst1, hst2⟩
    · simp only [hχ0, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hst1 ⊢
      have hz1_fin : IsFinite z.1 := by
        have hmem := (hgeom u).2.2 hzu
        simp only [unitDisk2DU, Set.mem_ofPred_eq] at hmem
        refine ⟨1, ?_⟩
        rw [map_one, abs_le]
        constructor <;> nlinarith only [hmem, sq_nonneg z.2, sq_nonneg (z.1 - 1), sq_nonneg (z.1 + 1)]
      refine ⟨(-z.1, z.2), (reflectX_mem_iff _ z).2 hzu,
        fun h => hzv ((reflectX_mem_iff _ z).1 h), ?_, hst2⟩
      rw [st_neg hz1_fin, hst1]; norm_num
  -- Embed `(i, j, t) ∈ Fin 4 × Fin 4 × Fin 3` into `{1, ..., 4}^4 ⊆ {1, ..., M₀ - 1}^4`
  let idx : Fin 4 → Fin 4 → Fin 3 → (Fin 4 → Fin (M₀ + 1)) := fun i j t k =>
    match k with
    | ⟨0, _⟩ => ⟨i.1 + 1, by have := i.2; omega⟩
    | ⟨1, _⟩ => ⟨j.1 + 1, by have := j.2; omega⟩
    | ⟨2, _⟩ => ⟨t.1 + 1, by have := t.2; omega⟩
    | ⟨3, _⟩ => ⟨t.1 + 1, by have := t.2; omega⟩
  have hidx_in : ∀ i j t k, 1 ≤ (idx i j t k).1 ∧ (idx i j t k).1 < M₀ := fun i j t k => by
    have := i.2; have := j.2; have := t.2
    fin_cases k <;> dsimp only [idx] <;> omega
  let W : ShapeEllipseU T := S' (idx 2 2 1)
  let F : Fin 4 → Fin 4 → Fin 3 → ShapeEllipseU T := fun i j t =>
    W.eastNorm (S' (idx i j t))
  have hF_mono : ∀ i₁ j₁ t₁ i₂ j₂ t₂, i₁ ≤ i₂ → j₁ ≤ j₂ → t₁ ≤ t₂ →
      (F i₁ j₁ t₁).toSet ⊆ (F i₂ j₂ t₂).toSet := fun i₁ j₁ t₁ i₂ j₂ t₂ hi hj ht => by
    dsimp only [F]
    rw [eastNorm_subset_iff, ← hS'_ord]
    intro k; fin_cases k <;> simp only [idx]
    · exact Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 hi) 1)
    · exact Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 hj) 1)
    · exact Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 ht) 1)
    · exact Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 ht) 1)
  have hF_norm : F 2 2 1 = unitDisk T := eastNorm_self W
  -- Verify `W.s11 ∈ 1 + m_T` and `W.cx ∈ m_T`
  have hW_geom := hS'_geom (idx 2 2 1)
  have hW_s11_inf : IsInfinitesimal (1 - sqrtU T W.s11) := by
    have h1 := dot_le_supportFn T W hW_geom.2.1 (1, 0)
    have h2 := dot_le_supportFn T W hW_geom.1 (-1, 0)
    have h3 := (subset_iff_supportFn_le T W (unitDisk T)).1
      (by rw [unitDisk_toSet]; exact hW_geom.2.2) (1, 0)
    have h4 := (subset_iff_supportFn_le T W (unitDisk T)).1
      (by rw [unitDisk_toSet]; exact hW_geom.2.2) (-1, 0)
    have hs1 : W.supportFn (1, 0) = W.cx + sqrtU T W.s11 := by
      simp [supportFn, halfWidth, quadForm]
    have hs2 : W.supportFn (-1, 0) = -W.cx + sqrtU T W.s11 := by
      simp [supportFn, halfWidth, quadForm]
    rw [hs1] at h1 h3; rw [hs2] at h2 h4
    have hu1 : (unitDisk T).supportFn (1, 0) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
    have hu2 : (unitDisk T).supportFn (-1, 0) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
    rw [hu1] at h3; rw [hu2] at h4
    have hle1 : sqrtU T W.s11 ≤ 1 := by linarith only [h3, h4]
    have hge_a0 : a₀ ≤ sqrtU T W.s11 := by
      simp only [mul_one, mul_zero, add_zero, mul_neg] at h1 h2
      linarith only [h1, h2]
    refine ha0_inf.of_abs_le ?_
    rw [abs_of_nonneg (by linarith only [hle1]), abs_of_nonneg (by linarith only [hge_a0, hle1])]
    linarith only [hge_a0]
  have hW_cx_inf : IsInfinitesimal W.cx := (fullDiam_center_inf hW_geom.2.2 hW_s11_inf).1
  -- Case I (`nearDisk η`) on slice `t = 1`
  have hCaseI : ∃ η : T.carrier, 0 ≤ η ∧ IsInfinitesimal η ∧ ∀ i j, (F i j 1).nearDisk η := by
    set εLo := 1 - (F 0 0 1).area / piU T
    set εHi := (F 3 3 1).area / piU T - 1
    have hsubLo : (F 0 0 1).toSet ⊆ unitDisk2DU T := by
      rw [← unitDisk_toSet, ← hF_norm]; exact hF_mono 0 0 1 2 2 1 (by decide) (by decide) le_rfl
    have hsubHi : unitDisk2DU T ⊆ (F 3 3 1).toSet := by
      rw [← unitDisk_toSet, ← hF_norm]; exact hF_mono 2 2 1 3 3 1 (by decide) (by decide) le_rfl
    have harea_eq : ∀ i j, (F i j 1).area / piU T = (S (idx i j 1)).area / (S (idx 2 2 1)).area := by
      intro i j; dsimp only [F, W]; rw [eastNorm_area, hS'_area, hS'_area]
      have hpi := (piU_pos T).ne'
      field_simp [hpi]
    have hεLo_nn : 0 ≤ εLo := by
      dsimp only [εLo]; rw [harea_eq]
      have hle := subset_area_le ((hord (idx 0 0 1) (idx 2 2 1)).1 (fun k =>
        Fin.le_def.2 (by fin_cases k <;> dsimp [idx] <;> decide)))
      have hp := (S (idx 2 2 1)).area_pos
      rw [sub_nonneg, div_le_one hp]; exact hle
    have hεHi_nn : 0 ≤ εHi := by
      dsimp only [εHi]; rw [harea_eq]
      have hle := subset_area_le ((hord (idx 2 2 1) (idx 3 3 1)).1 (fun k =>
        Fin.le_def.2 (by fin_cases k <;> dsimp [idx] <;> decide)))
      have hp := (S (idx 2 2 1)).area_pos
      rw [sub_nonneg, one_le_div hp]; exact hle
    have hεLo_inf : IsInfinitesimal εLo := by
      have h := hpinch (idx 2 2 1) (idx 0 0 1) rfl rfl
      have heq : εLo = -((S (idx 0 0 1)).area / (S (idx 2 2 1)).area - 1) := by
        dsimp only [εLo]; rw [harea_eq]; ring
      rw [heq]; exact h.neg
    have hεHi_inf : IsInfinitesimal εHi := by
      have h := hpinch (idx 2 2 1) (idx 3 3 1) rfl rfl
      dsimp only [εHi]; rwa [harea_eq]
    set η := 2 * max εLo εHi
    have hη_nn : 0 ≤ η := mul_nonneg two_pos.le (le_trans hεLo_nn (le_max_left _ _))
    have hη_inf : IsInfinitesimal η := by
      have hmax : IsInfinitesimal (max εLo εHi) := by
        rcases le_total εLo εHi with h | h
        · rwa [max_eq_right h]
        · rwa [max_eq_left h]
      have h2fin : IsFinite (2 : T.carrier) := by simpa [map_ofNat] using isFinite_ofReal T 2
      have hmul := hmax.mul_finite h2fin
      dsimp only [η]; rwa [mul_comm] at hmul
    have hnLo : (F 0 0 1).nearDisk η := by
      have h := nearDisk_of_subset_unitDisk_area hsubLo hεLo_nn (by dsimp [εLo]; linarith)
      intro θ; exact le_trans (h θ) (by dsimp [η]; linarith [le_max_left εLo εHi])
    have hnHi : (F 3 3 1).nearDisk η := by
      have h := nearDisk_of_unitDisk_subset_area hsubHi hεHi_nn (by dsimp [εHi]; linarith)
      intro θ; exact le_trans (h θ) (by dsimp [η]; linarith [le_max_right εLo εHi])
    refine ⟨η, hη_nn, hη_inf, fun i j => nearDisk_of_sandwich
      (hF_mono 0 0 1 i j 1 (Fin.zero_le _) (Fin.zero_le _) le_rfl)
      (hF_mono i j 1 3 3 1 (Fin.le_last _) (Fin.le_last _) le_rfl) hnLo hnHi⟩
  obtain ⟨η, hη_nn, hη_inf, hnd⟩ := hCaseI
  -- Inner area infinitesimal
  have hInnerArea : IsInfinitesimal (F 2 2 0).area := by
    have hlo := hexp3 (idx 2 2 0) (idx 2 2 1) (by simp [idx, Fin.lt_def])
    dsimp only [F, W]; rw [eastNorm_area, hS'_area, hS'_area]
    intro ε hε
    have hpi_pos := piU_pos T
    have hC : 0 < (4 : ℝ) / ε := by positivity
    have hdom := (isLittleO_pos_iff (S (idx 2 2 0)).area_pos.le (S (idx 2 2 1)).area_pos).1 hlo (4 / ε) hC
    have hpi_le : piU T ≤ ofReal T 4 := by
      have h4 : (Real.pi : ℝ) ≤ 4 := le_of_lt Real.pi_lt_four
      simpa [piU] using (ofReal_le_iff T).2 h4
    have hpos : 0 < piU T * (S (idx 2 2 0)).area / (S (idx 2 2 1)).area :=
      div_pos (mul_pos hpi_pos (S (idx 2 2 0)).area_pos) (S (idx 2 2 1)).area_pos
    rw [abs_of_pos hpos, div_le_iff₀ (S (idx 2 2 1)).area_pos]
    have h4eq : ofReal T (4 / ε) = ofReal T 4 / ofReal T ε := by rw [map_div₀]
    rw [h4eq] at hdom
    have hε_pos : 0 < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
    have hstep : ofReal T 4 * (S (idx 2 2 0)).area ≤ ofReal T ε * (S (idx 2 2 1)).area := by
      have h1 := mul_le_mul_of_nonneg_left hdom hε_pos.le
      rw [← mul_assoc, mul_div_cancel₀ _ hε_pos.ne'] at h1
      exact h1
    exact (mul_le_mul_of_nonneg_right hpi_le (S (idx 2 2 0)).area_pos.le).trans hstep
  -- Outer area infinite
  have hOuterArea : IsInfinite (F 0 2 2).area := by
    have hlo := hexp3 (idx 2 2 1) (idx 0 2 2) (by simp [idx, Fin.lt_def])
    dsimp only [F, W]; rw [eastNorm_area, hS'_area, hS'_area]
    intro C
    let C' := max (|C| + 1) 1
    have hC'_pos : 0 < C' := by positivity
    have hdom := (isLittleO_pos_iff (S (idx 2 2 1)).area_pos.le (S (idx 0 2 2)).area_pos).1 hlo C' hC'_pos
    have hpi_ge : (1 : T.carrier) ≤ piU T := by
      have h1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      simpa [piU, map_one] using (ofReal_le_iff T).2 h1
    have hpos : 0 < piU T * (S (idx 0 2 2)).area / (S (idx 2 2 1)).area :=
      div_pos (mul_pos (piU_pos T) (S (idx 0 2 2)).area_pos) (S (idx 2 2 1)).area_pos
    rw [abs_of_pos hpos, lt_div_iff₀ (S (idx 2 2 1)).area_pos]
    have hC_lt : ofReal T C < ofReal T C' := ofReal_strictMono T (by
      dsimp [C']; linarith [le_abs_self C, le_max_left (|C| + 1) 1])
    have h1 : ofReal T C * (S (idx 2 2 1)).area < ofReal T C' * (S (idx 2 2 1)).area :=
      mul_lt_mul_of_pos_right hC_lt (S (idx 2 2 1)).area_pos
    have h2 : (S (idx 0 2 2)).area ≤ piU T * (S (idx 0 2 2)).area := by
      nlinarith only [hpi_ge, (S (idx 0 2 2)).area_pos]
    linarith only [h1, hdom, h2]
  -- Inner full diameter: `(±a₀, 0) ∈ S' (idx 2 2 0)` map under `W.eastNorm` to `x' = (±a₀ - W.cx)/√W.s11`
  have hInnerDiam : ∃ δ : T.carrier, 0 ≤ δ ∧ IsInfinitesimal δ ∧
      1 - δ ≤ (F 2 2 0).supportFn (1, 0) ∧ 1 - δ ≤ (F 2 2 0).supportFn (-1, 0) := by
    set sW := sqrtU T W.s11
    have hsW_pos : 0 < sW := sqrtU_pos T W.hs11
    have hsW_ge : (1 / 2 : T.carrier) ≤ sW := by
      have h := abs_le.1 (hW_s11_inf (1 / 2) (by norm_num))
      have h2 : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
        rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
      rw [h2] at h; linarith only [h.2]
    set xR := (a₀ - W.cx) / sW
    set xL := (a₀ + W.cx) / sW
    have hdetW : (1 / sW) * sqrtU T (W.s11 / W.det) - 0 * (-W.s12 / sqrtU T (W.s11 * W.det)) ≠ 0 := by
      have h1 : 0 < 1 / sW := one_div_pos.2 hsW_pos
      have h2 : 0 < sqrtU T (W.s11 / W.det) := sqrtU_pos T (div_pos W.hs11 W.hdet)
      linarith [mul_pos h1 h2]
    have hR_le : xR ≤ (F 2 2 0).supportFn (1, 0) := by
      have hmem := (hS'_geom (idx 2 2 0)).2.1
      have htr := (affineMap_mem_toSet_iff (S' (idx 2 2 0)) (1 / sW) 0
        (-W.s12 / sqrtU T (W.s11 * W.det)) (sqrtU T (W.s11 / W.det))
        (-(1 / sW * W.cx)) (-(-W.s12 / sqrtU T (W.s11 * W.det) * W.cx +
          sqrtU T (W.s11 / W.det) * W.cy)) hdetW (a₀, 0)).2 hmem
      have hdot := dot_le_supportFn T (F 2 2 0) htr (1, 0)
      have hdot' : 1 / sW * a₀ + -(1 / sW * W.cx) ≤ (F 2 2 0).supportFn (1, 0) := by
        simpa [mul_one, mul_zero, add_zero] using hdot
      have hx : xR = 1 / sW * a₀ + -(1 / sW * W.cx) := by dsimp [xR]; ring
      linarith only [hdot', hx]
    have hL_le : xL ≤ (F 2 2 0).supportFn (-1, 0) := by
      have hmem := (hS'_geom (idx 2 2 0)).1
      have htr := (affineMap_mem_toSet_iff (S' (idx 2 2 0)) (1 / sW) 0
        (-W.s12 / sqrtU T (W.s11 * W.det)) (sqrtU T (W.s11 / W.det))
        (-(1 / sW * W.cx)) (-(-W.s12 / sqrtU T (W.s11 * W.det) * W.cx +
          sqrtU T (W.s11 / W.det) * W.cy)) hdetW (-a₀, 0)).2 hmem
      have hdot := dot_le_supportFn T (F 2 2 0) htr (-1, 0)
      have hdot' : -(1 / sW * -a₀ + -(1 / sW * W.cx)) ≤ (F 2 2 0).supportFn (-1, 0) := by
        simpa [mul_one, mul_zero, add_zero, mul_neg] using hdot
      have hx : xL = -(1 / sW * -a₀ + -(1 / sW * W.cx)) := by dsimp [xL]; ring
      linarith only [hdot', hx]
    have hinv_fin : IsFinite sW⁻¹ := by
      refine ⟨2, ?_⟩
      rw [abs_of_pos (inv_pos.2 hsW_pos), map_ofNat]
      rw [inv_le_comm₀ hsW_pos (by norm_num)]
      linarith only [hsW_ge]
    have h1_xR : IsInfinitesimal (1 - xR) := by
      have hid : 1 - xR = ((1 - a₀) + W.cx - (1 - sW)) * sW⁻¹ := by
        dsimp [xR]; field_simp [hsW_pos.ne']; ring
      rw [hid]
      exact ((ha0_inf.add hW_cx_inf).sub hW_s11_inf).mul_finite hinv_fin
    have h1_xL : IsInfinitesimal (1 - xL) := by
      have hid : 1 - xL = ((1 - a₀) - W.cx - (1 - sW)) * sW⁻¹ := by
        dsimp [xL]; field_simp [hsW_pos.ne']; ring
      rw [hid]
      exact ((ha0_inf.sub hW_cx_inf).sub hW_s11_inf).mul_finite hinv_fin
    set δ := max (max (1 - xR) (1 - xL)) 0
    have hδ_inf : IsInfinitesimal δ := by
      dsimp only [δ]
      rcases le_total (1 - xR) (1 - xL) with h1 | h1
      · rw [show max (1 - xR) (1 - xL) = 1 - xL from max_eq_right h1]
        rcases le_total (1 - xL) 0 with h2 | h2
        · simpa [max_eq_right h2] using isInfinitesimal_zero T
        · simpa [max_eq_left h2] using h1_xL
      · rw [show max (1 - xR) (1 - xL) = 1 - xR from max_eq_left h1]
        rcases le_total (1 - xR) 0 with h2 | h2
        · simpa [max_eq_right h2] using isInfinitesimal_zero T
        · simpa [max_eq_left h2] using h1_xR
    refine ⟨δ, le_max_right _ _, hδ_inf, ?_, ?_⟩
    · have : 1 - xR ≤ δ := le_trans (le_max_left _ _) (le_max_left _ _)
      linarith only [hR_le, this]
    · have : 1 - xL ≤ δ := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith only [hL_le, this]
  -- Outer `muMax ≥ 1/2` (from `a₀ ≤ halfWidth(1,0) ≤ 1` in the `S'` frame!)
  have hOuterMu : (1 / 2 : T.carrier) ≤ (F 0 2 1).muMax (F 0 2 2) := by
    dsimp only [F]
    rw [eastNorm_muMax]
    have h1 := dot_le_supportFn T (S' (idx 0 2 1)) (hS'_geom (idx 0 2 1)).2.1 (1, 0)
    have h2 := dot_le_supportFn T (S' (idx 0 2 1)) (hS'_geom (idx 0 2 1)).1 (-1, 0)
    have h3 := (subset_iff_supportFn_le T (S' (idx 0 2 2)) (unitDisk T)).1
      (by rw [unitDisk_toSet]; exact (hS'_geom (idx 0 2 2)).2.2) (1, 0)
    have h4 := (subset_iff_supportFn_le T (S' (idx 0 2 2)) (unitDisk T)).1
      (by rw [unitDisk_toSet]; exact (hS'_geom (idx 0 2 2)).2.2) (-1, 0)
    have ha0_half : (1 / 2 : T.carrier) ≤ a₀ := by
      have h := abs_le.1 (ha0_inf (1 / 2) (by norm_num))
      have h2' : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
        rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
      rw [h2'] at h; linarith only [h.2]
    have hw1 : a₀ ≤ (S' (idx 0 2 1)).halfWidth (1, 0) := by
      have h1' : a₀ ≤ (S' (idx 0 2 1)).cx + sqrtU T (S' (idx 0 2 1)).s11 := by
        simpa [supportFn, halfWidth, quadForm] using h1
      have h2' : a₀ ≤ -(S' (idx 0 2 1)).cx + sqrtU T (S' (idx 0 2 1)).s11 := by
        simpa [supportFn, halfWidth, quadForm] using h2
      have hhw : (S' (idx 0 2 1)).halfWidth (1, 0) = sqrtU T (S' (idx 0 2 1)).s11 := by
        simp [halfWidth, quadForm]
      rw [hhw]; linarith only [h1', h2']
    have hw2 : (S' (idx 0 2 2)).halfWidth (1, 0) ≤ 1 := by
      have h3' : (S' (idx 0 2 2)).cx + sqrtU T (S' (idx 0 2 2)).s11 ≤ 1 := by
        simpa [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one] using h3
      have h4' : -(S' (idx 0 2 2)).cx + sqrtU T (S' (idx 0 2 2)).s11 ≤ 1 := by
        simpa [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one] using h4
      have hhw : (S' (idx 0 2 2)).halfWidth (1, 0) = sqrtU T (S' (idx 0 2 2)).s11 := by
        simp [halfWidth, quadForm]
      rw [hhw]; linarith only [h3', h4']
    have hdiv : (1 / 2 : T.carrier) ≤
        (S' (idx 0 2 1)).halfWidth (1, 0) / (S' (idx 0 2 2)).halfWidth (1, 0) := by
      have hpos2 : 0 < (S' (idx 0 2 2)).halfWidth (1, 0) :=
        halfWidth_pos (S' (idx 0 2 2)) (u := (1, 0)) (by norm_num)
      rw [le_div_iff₀ hpos2]
      nlinarith only [ha0_half, hw1, hw2, hpos2]
    exact le_trans hdiv (halfWidth_div_le_muMax T _ _ (u := (1, 0)) (by norm_num))
  -- Common angular witness builder for all 5 pairs (every `u` has `t_u ≤ 1`, every `v` has `t_v ≥ 1`!)
  have hmk_wit : ∀ (j : Fin 2) (iu ju : Fin 4) (tu : Fin 3) (iv jv : Fin 4) (tv : Fin 3),
      tu ≤ 1 → 1 ≤ tv →
      idx iv jv tv j.castSucc.castSucc < idx iu ju tu j.castSucc.castSucc →
      (∀ k : Fin 4, k ≠ j.castSucc.castSucc → idx iu ju tu k ≤ idx iv jv tv k) →
      ∃ θ : T.carrier, |θ| ≤ (1 / 4 : T.carrier) ∧
        (F iv jv tv).supportTheta θ < (F iu ju tu).supportTheta θ := by
    intro j iu ju tu iv jv tv htu htv hlt hle
    obtain ⟨z, hzu, hzv, hst1, _⟩ := hS'_wit j (idx iu ju tu) (idx iv jv tv)
      (hidx_in iu ju tu) (hidx_in iv jv tv) hlt hle
    set sW := sqrtU T W.s11
    have hsW_pos : 0 < sW := sqrtU_pos T W.hs11
    set m11 := 1 / sW
    set m21 := -W.s12 / sqrtU T (W.s11 * W.det)
    set m22 := sqrtU T (W.s11 / W.det)
    set tx := -(m11 * W.cx)
    set ty := -(m21 * W.cx + m22 * W.cy)
    let z' : T.carrier × T.carrier := (m11 * z.1 + 0 * z.2 + tx, m21 * z.1 + m22 * z.2 + ty)
    have hdetW : m11 * m22 - 0 * m21 ≠ 0 := by
      have h1 : 0 < m11 := one_div_pos.2 hsW_pos
      have h2 : 0 < m22 := sqrtU_pos T (div_pos W.hs11 W.hdet)
      linarith [mul_pos h1 h2]
    have hz'u : z' ∈ (F iu ju tu).toSet :=
      (affineMap_mem_toSet_iff (S' (idx iu ju tu)) m11 0 m21 m22 tx ty hdetW z).2 hzu
    have hz'v : z' ∉ (F iv jv tv).toSet := fun h =>
      hzv ((affineMap_mem_toSet_iff (S' (idx iv jv tv)) m11 0 m21 m22 tx ty hdetW z).1 h)
    -- `z'.1 = (z.1 - W.cx) / sW` has `z'.1 - 1` infinitesimal
    have hz1_inf : IsInfinitesimal (z.1 - 1) := by
      have hz1_fin : IsFinite z.1 := by
        have hmem := (hS'_geom (idx iu ju tu)).2.2 hzu
        simp only [unitDisk2DU, Set.mem_ofPred_eq] at hmem
        refine ⟨1, ?_⟩
        rw [map_one, abs_le]
        constructor <;> nlinarith only [hmem, sq_nonneg z.2, sq_nonneg (z.1 - 1), sq_nonneg (z.1 + 1)]
      have h := hz1_fin.isInfinitesimal_sub_st
      rwa [hst1, map_one] at h
    have hsW_ge : (1 / 2 : T.carrier) ≤ sW := by
      have h := abs_le.1 (hW_s11_inf (1 / 2) (by norm_num))
      have h2 : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
        rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
      rw [h2] at h; linarith only [h.2]
    have hinv_fin : IsFinite sW⁻¹ := by
      refine ⟨2, ?_⟩
      rw [abs_of_pos (inv_pos.2 hsW_pos), map_ofNat, inv_le_comm₀ hsW_pos (by norm_num)]
      linarith only [hsW_ge]
    have hz'1_inf : IsInfinitesimal (z'.1 - 1) := by
      have hid : z'.1 - 1 = ((z.1 - 1) - W.cx + (1 - sW)) * sW⁻¹ := by
        dsimp only [z', m11, tx]; field_simp [hsW_pos.ne']; ring
      rw [hid]
      exact ((hz1_inf.sub hW_cx_inf).add hW_s11_inf).mul_finite hinv_fin
    -- Since `tu ≤ 1`, `F iu ju tu ⊆ F 3 3 1` which is `nearDisk η`, so `z'.1^2 + z'.2^2 ≤ (1 + η)^2`,
    -- forcing `z'.2` infinitesimal!
    have hz'2_inf : IsInfinitesimal z'.2 := by
      have hz'_in331 : z' ∈ (F 3 3 1).toSet :=
        hF_mono iu ju tu 3 3 1 (Fin.le_last _) (Fin.le_last _) htu hz'u
      have hnorm_le : z'.1 ^ 2 + z'.2 ^ 2 ≤ (1 + η) ^ 2 := by
        by_cases hz0 : z'.1 ^ 2 + z'.2 ^ 2 = 0
        · rw [hz0]; positivity
        · have hz_pos : 0 < z'.1 ^ 2 + z'.2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hz0)
          set r := sqrtU T (z'.1 ^ 2 + z'.2 ^ 2)
          have hr_pos : 0 < r := sqrtU_pos T hz_pos
          have hr_sq : r ^ 2 = z'.1 ^ 2 + z'.2 ^ 2 := sqrtU_sq T hz_pos.le
          let u : T.carrier × T.carrier := (z'.1 / r, z'.2 / r)
          have hu1 : u.1 ^ 2 + u.2 ^ 2 = 1 := by dsimp [u]; field_simp [hr_pos.ne']; linarith
          obtain ⟨θ, _, hcos, hsin⟩ := exists_angle_of_unit T u hu1
          have hdot := dot_le_supportFn T (F 3 3 1) hz'_in331 u
          have hdot_eq : z'.1 * u.1 + z'.2 * u.2 = r := by
            dsimp [u]; field_simp [hr_pos.ne']; linarith only [hr_sq]
          have hsup_eq : (F 3 3 1).supportFn u = (F 3 3 1).supportTheta θ := by
            simp [supportTheta, hcos, hsin]
          have hnd_hi := (abs_le.1 (hnd 3 3 θ)).2
          rw [hdot_eq, hsup_eq] at hdot
          have hr_le : r ≤ 1 + η := by linarith only [hdot, hnd_hi]
          nlinarith only [hr_sq, hr_le, hr_pos, hη_nn]
      intro ε hε
      have hδ_pos : 0 < min (ε ^ 2 / 8) (1 / 10) := by positivity
      have h1 := abs_le.1 (hη_inf _ hδ_pos)
      have h2 := abs_le.1 (hz'1_inf _ hδ_pos)
      have hd_le1 : ofReal T (min (ε ^ 2 / 8) (1 / 10)) ≤ ofReal T (1 / 10) :=
        (ofReal_le_iff T).2 (min_le_right _ _)
      have hd_le2 : ofReal T (min (ε ^ 2 / 8) (1 / 10)) ≤ ofReal T ε ^ 2 / 8 := by
        have h' := (ofReal_le_iff T).2 (min_le_left (ε ^ 2 / 8) (1 / 10))
        rwa [map_div₀, map_pow, map_ofNat] at h'
      have h10 : ofReal T (1 / 10 : ℝ) = (1 / 10 : T.carrier) := by
        rw [show (1 / 10 : ℝ) = ((1 / 10 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
      rw [h10] at hd_le1
      have hsq_le : z'.2 ^ 2 ≤ ofReal T ε ^ 2 := by
        nlinarith only [hnorm_le, h1.1, h1.2, h2.1, h2.2, hd_le1, hd_le2, hη_nn]
      have hε_nn : 0 ≤ ofReal T ε := by
        rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).2 hε.le
      rw [abs_le]; constructor <;> nlinarith only [hsq_le, hε_nn]
    -- Since `1 ≤ tv`, `F 0 0 1 ⊆ F iv jv tv` gives `1 - η ≤ (F iv jv tv).supportTheta θ`
    have hEv_lo : ∀ θ : T.carrier, 1 - η ≤ (F iv jv tv).supportTheta θ := fun θ => by
      have hsub := (subset_iff_supportTheta_le T (F 0 0 1) (F iv jv tv)).1
        (hF_mono 0 0 1 iv jv tv (Fin.zero_le _) (Fin.zero_le _) htv) θ
      have hnd_lo := (abs_le.1 (hnd 0 0 θ)).1
      linarith only [hsub, hnd_lo]
    exact exists_sep_theta_quarter hz'u hz'v hEv_lo hη_inf hz'1_inf hz'2_inf
  -- Invoke `thm_3_6_nonosc_full_diam` on `F` with all 5 witnesses!
  exact thm_3_6_nonosc_full_diam T F hF_mono hF_norm ⟨η, hη_nn, hη_inf, hnd⟩
    hInnerArea hInnerDiam hOuterArea hOuterMu
    (hmk_wit 1 0 2 0 2 1 1 (by decide) (by decide) (Fin.lt_def.2 (by dsimp [idx]; decide))
      (fun k hk => Fin.le_def.2 (by fin_cases k <;> first | exact absurd rfl hk | (dsimp [idx]; decide))))
    (hmk_wit 0 2 1 0 1 2 1 (by decide) (by decide) (Fin.lt_def.2 (by dsimp [idx]; decide))
      (fun k hk => Fin.le_def.2 (by fin_cases k <;> first | exact absurd rfl hk | (dsimp [idx]; decide))))
    (hmk_wit 1 0 3 1 2 2 2 (by decide) (by decide) (Fin.lt_def.2 (by dsimp [idx]; decide))
      (fun k hk => Fin.le_def.2 (by fin_cases k <;> first | exact absurd rfl hk | (dsimp [idx]; decide))))
    (hmk_wit 0 1 2 1 0 3 2 (by decide) (by decide) (Fin.lt_def.2 (by dsimp [idx]; decide))
      (fun k hk => Fin.le_def.2 (by fin_cases k <;> first | exact absurd rfl hk | (dsimp [idx]; decide))))
    (hmk_wit 0 2 2 0 0 2 2 (by decide) (by decide) (Fin.lt_def.2 (by dsimp [idx]; decide))
      (fun k hk => Fin.le_def.2 (by fin_cases k <;> first | exact absurd rfl hk | (dsimp [idx]; decide))))

end BranchM1Closure

/-! ### Part 6: Main Theorem `thm_5_5_branchM1` -/

/-- **Theorem 5.5 (`thm:branchM1`, Closure of the Full-Diameter Regime for All `r ∈ {2, 3, 4}`):**
Over any `T : UltraTree`, no hierarchical 4D ellipse order `E : (Fin 4 → ℕ) → ShapeEllipseU T`
with `r ∈ {2, 3, 4}` exponential-area axes satisfies the Near-1 Maximal-Width Property of
`lem_5_3_submult_ultra`. -/
theorem thm_5_5_branchM1 {T : UltraTree} {r : ℕ}
    (E : (Fin 4 → ℕ) → ShapeEllipseU T)
    (hH : IsHierarchicalOrder T r E)
    (hr2 : 2 ≤ r)
    (hNear1 : ∀ n N : ℕ, 1 ≤ n →
      ∃ ι : Fin 4 → Fin N → ℕ,
        (∀ i, StrictMono (ι i)) ∧
        ∀ a b : Fin 4 → Fin N, (∀ i, a i < b i) →
          1 - (1 : T.carrier) / (n : T.carrier) <
            (E (fun i => ι i (a i))).muMax (E (fun i => ι i (b i)))) :
    False := by
  classical
  obtain ⟨M_w2a, hMw2a_ge2, hW2a⟩ := FullDiamFamily.thm_5_4_w2a
  let M₀ : ℕ := max (M_w2a + 1) 6
  have hM0_w2a : M_w2a + 1 ≤ M₀ := le_max_left _ _
  have hM0_6 : 6 ≤ M₀ := le_max_right _ _
  obtain ⟨N_R, hNR⟩ := product_ramsey_box_proved 4 (M₀ + 1) 8 (by decide)
  -- Ensure `N_R ≥ 1` so `N := N_R + 1 ≥ 2`
  let N_box : ℕ := max N_R 1
  let N : ℕ := N_box + 1
  have hN2 : 2 ≤ N := by dsimp [N, N_box]; omega
  -- Step 1: Pass to ultrapower `T* = .ultra (fun _ => T) defaultUltra` on `[N]^4`
  let Tstar : UltraTree := .ultra (fun _ : ℕ => T) defaultUltra
  let ιn : ℕ → Fin 4 → Fin N → ℕ := fun n =>
    Classical.choose (hNear1 (n + 1) N (Nat.succ_pos n))
  have hιn_mono : ∀ n i, StrictMono (ιn n i) := fun n =>
    (Classical.choose_spec (hNear1 (n + 1) N (Nat.succ_pos n))).1
  have hιn_mu : ∀ n (a b : Fin 4 → Fin N), (∀ i, a i < b i) →
      1 - (1 : T.carrier) / ((n + 1 : ℕ) : T.carrier) <
        (E (fun i => ιn n i (a i))).muMax (E (fun i => ιn n i (b i))) := fun n =>
    (Classical.choose_spec (hNear1 (n + 1) N (Nat.succ_pos n))).2
  let Estar : (Fin 4 → Fin N) → ShapeEllipseU Tstar := fun x =>
    mkEllipseU (F := fun _ => T) (U := defaultUltra) (fun n => E (fun i => ιn n i (x i)))
  have hEstar_ord : ∀ x y, x ≤ y ↔ (Estar x).toSet ⊆ (Estar y).toSet := fun x y => by
    dsimp only [Estar]
    rw [toSet_subset_mkEllipseU_iff]
    constructor
    · intro hxy
      exact Filter.Eventually.of_forall fun n =>
        (hH.ord _ _).1 (fun i => (hιn_mono n i).monotone (hxy i))
    · intro hsub
      obtain ⟨n, hn⟩ := hsub.exists
      intro i
      exact (hιn_mono n i).le_iff_le.1 ((hH.ord _ _).2 hn i)
  have hEstar_exp : ∀ (j : Fin 4), 4 - r ≤ j.1 → ∀ x y,
      (∀ k : Fin 4, j.1 < k.1 → x k = y k) → x j < y j →
      IsLittleO (Estar x).area (Estar y).area := fun j hj x y hagree hlt => by
    rw [isLittleO_pos_iff (Estar x).area_pos.le (Estar y).area_pos]
    intro C hC
    dsimp only [Estar, Tstar]
    rw [ofReal_ultra, area_mkEllipseU, area_mkEllipseU, mkU_mul, mkU_le_iff]
    exact Filter.Eventually.of_forall fun n =>
      (isLittleO_pos_iff (E _).area_pos.le (E _).area_pos).1
        (hH.expDom j hj _ _ (fun k hk => by rw [hagree k hk]) (hιn_mono n j hlt)) C hC
  have hEstar_pinch : ∀ x y, (∀ k : Fin 4, 4 - r ≤ k.1 → x k = y k) →
      IsInfinitesimal ((Estar y).area / (Estar x).area - 1) := fun x y hagree ε hε => by
    dsimp only [Estar, Tstar]
    rw [area_mkEllipseU, area_mkEllipseU, mkU_div, mkU_one, mkU_sub, mkU_abs, ofReal_ultra, mkU_le_iff]
    exact Filter.Eventually.of_forall fun n =>
      hH.pinched _ _ (fun k hk => by rw [hagree k hk]) ε hε
  have hEstar_mu : IsInfinitesimal (1 - (Estar (fun _ => ⟨0, by omega⟩)).muMax
      (Estar (fun _ => ⟨N - 1, by omega⟩))) := by
    intro ε hε
    obtain ⟨Mε, hMε⟩ := exists_nat_gt ε⁻¹
    dsimp only [Estar, Tstar]
    rw [muMax_mkEllipseU, mkU_one, mkU_sub, mkU_abs, ofReal_ultra, mkU_le_iff]
    refine (eventually_defaultUltra_of_forall_ge Mε fun n hn => ?_)
    have hlt := hιn_mu n (fun _ => ⟨0, by omega⟩) (fun _ => ⟨N - 1, by omega⟩)
      (fun _ => Fin.lt_def.2 (by change 0 < N - 1; omega))
    have hle1 : (E (fun i => ιn n i ⟨0, by omega⟩)).muMax (E (fun i => ιn n i ⟨N - 1, by omega⟩)) ≤ 1 :=
      muMax_le_one_of_subset ((hH.ord _ _).1 (fun i =>
        (hιn_mono n i).monotone (Fin.le_def.2 (by change 0 ≤ N - 1; omega))))
    rw [abs_of_nonneg (by linarith only [hle1])]
    have hinv_le : (1 : T.carrier) / ((n + 1 : ℕ) : T.carrier) ≤ ofReal T ε := by
      have hreal : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ ε := by
        have h1 : ε⁻¹ < ((n + 1 : ℕ) : ℝ) := by
          have : (Mε : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
          push_cast; linarith
        rw [one_div, inv_le_comm₀ (by positivity) hε]
        exact le_of_lt h1
      have hcast := (ofReal_le_iff T).2 hreal
      simpa [map_div₀, map_one, map_natCast] using hcast
    linarith only [hlt, hinv_le]
  -- Step 2: Normalize into the global full-diameter frame inside `B²_{T*}`
  obtain ⟨E3, a₀, cArea, ha0_pos, ha0_inf, hcArea_pos, hE3_area, hE3_ord, hE3_geom⟩ :=
    BranchM1Closure.global_fullDiam_frame hN2 Estar hEstar_ord hEstar_mu
  have hE3_exp : ∀ (j : Fin 4), 4 - r ≤ j.1 → ∀ x y,
      (∀ k : Fin 4, j.1 < k.1 → x k = y k) → x j < y j →
      IsLittleO (E3 x).area (E3 y).area := fun j hj x y hagree hlt => by
    rw [isLittleO_pos_iff (E3 x).area_pos.le (E3 y).area_pos]
    intro C hC
    rw [hE3_area x, hE3_area y]
    have h := (isLittleO_pos_iff (Estar x).area_pos.le (Estar y).area_pos).1
      (hEstar_exp j hj x y hagree hlt) C hC
    have h1 := mul_le_mul_of_nonneg_left h hcArea_pos.le
    rwa [mul_left_comm] at h1
  have hE3_pinch : ∀ x y, (∀ k : Fin 4, 4 - r ≤ k.1 → x k = y k) →
      IsInfinitesimal ((E3 y).area / (E3 x).area - 1) := fun x y hagree => by
    rw [hE3_area x, hE3_area y, mul_div_mul_left _ _ hcArea_pos.ne']
    exact hEstar_pinch x y hagree
  -- Every vertex with `x 3 < N - 1` has infinitesimal area (since `E3 x ≪ E3 topN ⊆ B²`)
  have hE3_inf_area : ∀ x : Fin 4 → Fin N, (x 3).1 < N - 1 → IsInfinitesimal (E3 x).area := by
    intro x hx3
    let topN : Fin 4 → Fin N := fun _ => ⟨N - 1, by omega⟩
    have hlo : IsLittleO (E3 x).area (E3 topN).area :=
      hE3_exp 3 (by omega) x topN (fun k hk => by omega) (Fin.lt_def.2 hx3)
    have htop_le : (E3 topN).area ≤ piU Tstar := by
      have h : (E3 topN).area ≤ (unitDisk Tstar).area :=
        subset_area_le (by rw [unitDisk_toSet]; exact (hE3_geom topN).2.2)
      have hu : (unitDisk Tstar).area = piU Tstar := by simp [unitDisk, area, det, sqrtU_one]
      exact h.trans_eq hu
    intro ε hε
    have hpi_le : piU Tstar ≤ ofReal Tstar 4 := by
      simpa [piU] using (ofReal_le_iff Tstar).2 Real.pi_lt_four.le
    have hdom := (isLittleO_pos_iff (E3 x).area_pos.le (E3 topN).area_pos).1 hlo (4 / ε) (by positivity)
    rw [abs_of_pos (E3 x).area_pos]
    have hε_pos : 0 < ofReal Tstar ε := by rw [← map_zero (ofReal Tstar)]; exact ofReal_strictMono Tstar hε
    have h4eq : ofReal Tstar (4 / ε) = ofReal Tstar 4 / ofReal Tstar ε := by rw [map_div₀]
    rw [h4eq] at hdom
    have hstep : ofReal Tstar 4 * (E3 x).area ≤ ofReal Tstar ε * (E3 topN).area := by
      have h1 := mul_le_mul_of_nonneg_left hdom hε_pos.le
      rw [← mul_assoc, mul_div_cancel₀ _ hε_pos.ne'] at h1; exact h1
    have h4pos : (0 : Tstar.carrier) < ofReal Tstar 4 := by
      rw [← map_zero (ofReal Tstar)]; exact ofReal_strictMono Tstar (by norm_num)
    have h5 : ofReal Tstar ε * (E3 topN).area ≤ ofReal Tstar ε * ofReal Tstar 4 :=
      mul_le_mul_of_nonneg_left (htop_le.trans hpi_le) hε_pos.le
    have h6 : ofReal Tstar 4 * (E3 x).area ≤ ofReal Tstar 4 * ofReal Tstar ε :=
      (hstep.trans h5).trans_eq (mul_comm _ _)
    exact le_of_mul_le_mul_left h6 h4pos
  -- Step 3: 8-color `2^4`-box Product Ramsey on `[N_R]^4 ⊆ [N - 1]^4`
  let liftR : Fin N_R → Fin N := fun t => ⟨t.1, by dsimp [N, N_box]; omega⟩
  let col : (Fin 4 → Fin N_R × Fin N_R) → Fin 8 := fun box =>
    BranchM1Closure.encodeBool3 fun j =>
      let a : Fin 4 → Fin N := fun i => liftR (box i).1
      let b : Fin 4 → Fin N := fun i => liftR (box i).2
      let uj := Function.update a j.castSucc (b j.castSucc)
      let vj := Function.update b j.castSucc (a j.castSucc)
      decide (∃ z : Tstar.carrier × Tstar.carrier,
        z ∈ (E3 uj).toSet ∧ z ∉ (E3 vj).toSet ∧ st Tstar z.1 = 1 ∧ st Tstar z.2 = 0)
  obtain ⟨ιR, cStar, hιR_mono, hιR_col⟩ := hNR col
  let χStar : Fin 3 → Bool := BranchM1Closure.decodeBool3 cStar
  let embS : (Fin 4 → Fin (M₀ + 1)) → (Fin 4 → Fin N) := fun x i => liftR (ιR i (x i))
  let S : (Fin 4 → Fin (M₀ + 1)) → ShapeEllipseU Tstar := fun x => E3 (embS x)
  have hS_ord : ∀ x y, x ≤ y ↔ (S x).toSet ⊆ (S y).toSet := fun x y => by
    dsimp only [S]
    rw [← hE3_ord]
    constructor
    · intro h i; exact Fin.le_def.2 (Fin.le_def.1 ((hιR_mono i).monotone (h i)))
    · intro h i; exact (hιR_mono i).le_iff_le.1 (Fin.le_def.2 (Fin.le_def.1 (h i)))
  have hS_area_inf : ∀ x, IsInfinitesimal (S x).area := fun x =>
    hE3_inf_area (embS x) (by dsimp [embS, liftR, N, N_box]; have := (ιR 3 (x 3)).2; omega)
  have hS_exp : ∀ (j : Fin 4), 4 - r ≤ j.1 → ∀ x y,
      (∀ k : Fin 4, j.1 < k.1 → x k = y k) → x j < y j →
      IsLittleO (S x).area (S y).area := fun j hj x y hagree hlt =>
    hE3_exp j hj (embS x) (embS y) (fun k hk => by dsimp [embS]; rw [hagree k hk])
      (Fin.lt_def.2 (Fin.lt_def.1 (hιR_mono j hlt)))
  have hS_pinch : ∀ x y, (∀ k : Fin 4, 4 - r ≤ k.1 → x k = y k) →
      IsInfinitesimal ((S y).area / (S x).area - 1) := fun x y hagree =>
    hE3_pinch (embS x) (embS y) (fun k hk => by dsimp [embS]; rw [hagree k hk])
  have hS_geom : ∀ x, (-a₀, 0) ∈ (S x).toSet ∧ (a₀, 0) ∈ (S x).toSet ∧ (S x).toSet ⊆ unitDisk2DU Tstar :=
    fun x => hE3_geom (embS x)
  -- Every single-lower-axis-vs-`x_3` non-inclusion in `{1, ..., M₀ - 1}^4` witnesses at `χStar j`!
  have hS_wit : ∀ (j : Fin 3) (u v : Fin 4 → Fin (M₀ + 1)),
      (∀ i, 1 ≤ (u i).1 ∧ (u i).1 < M₀) → (∀ i, 1 ≤ (v i).1 ∧ (v i).1 < M₀) →
      v j.castSucc < u j.castSucc →
      (∀ k : Fin 4, k ≠ j.castSucc → u k ≤ v k) →
      ∃ z : Tstar.carrier × Tstar.carrier, z ∈ (S u).toSet ∧ z ∉ (S v).toSet ∧
        st Tstar z.1 = (if χStar j then 1 else -1) ∧ st Tstar z.2 = 0 := by
    intro j u v hu hv hlt hle
    let a : Fin 4 → Fin (M₀ + 1) := fun k => if k = j.castSucc then v j.castSucc else ⟨0, by omega⟩
    let b : Fin 4 → Fin (M₀ + 1) := fun k => if k = j.castSucc then u j.castSucc else ⟨M₀, by omega⟩
    have hab : ∀ k, a k < b k := fun k => by
      dsimp only [a, b]; split_ifs
      · exact hlt
      · exact Fin.lt_def.2 (by change 0 < M₀; omega)
    let uj := Function.update a j.castSucc (b j.castSucc)
    let vj := Function.update b j.castSucc (a j.castSucc)
    have huj_le_u : uj ≤ u := fun k => by
      dsimp only [uj]
      by_cases hk : k = j.castSucc
      · subst hk; simp [b]
      · simp [hk, a]
    have hv_le_vj : v ≤ vj := fun k => by
      dsimp only [vj]
      by_cases hk : k = j.castSucc
      · subst hk; simp [a]
      · simp only [Function.update_of_ne hk, b, hk, ↓reduceIte]
        exact Fin.le_def.2 (by change (v k).1 ≤ M₀; have := (hv k).2; omega)
    have hcol_eq := hιR_col a b hab
    have hχj_eq : χStar j =
        decide (∃ z : Tstar.carrier × Tstar.carrier,
          z ∈ (S uj).toSet ∧ z ∉ (S vj).toSet ∧ st Tstar z.1 = 1 ∧ st Tstar z.2 = 0) := by
      have hdec := congrFun (congrArg BranchM1Closure.decodeBool3 hcol_eq) j
      rw [BranchM1Closure.decode_encodeBool3] at hdec
      have huj_eq : Function.update (fun i => liftR (ιR i (a i))) j.castSucc (liftR (ιR j.castSucc (b j.castSucc))) =
          embS uj := by
        funext k; by_cases hk : k = j.castSucc
        · subst hk; simp [embS, uj]
        · simp [embS, uj, hk]
      have hvj_eq : Function.update (fun i => liftR (ιR i (b i))) j.castSucc (liftR (ιR j.castSucc (a j.castSucc))) =
          embS vj := by
        funext k; by_cases hk : k = j.castSucc
        · subst hk; simp [embS, vj]
        · simp [embS, vj, hk]
      dsimp only [col] at hdec
      rw [huj_eq, hvj_eq] at hdec
      exact hdec.symm
    have hlift_wit : ∀ z, z ∈ (S uj).toSet → z ∉ (S vj).toSet →
        z ∈ (S u).toSet ∧ z ∉ (S v).toSet := fun z hzu hzv =>
      ⟨((hS_ord uj u).1 huj_le_u) hzu, fun h => hzv (((hS_ord v vj).1 hv_le_vj) h)⟩
    rcases Bool.eq_false_or_eq_true (χStar j) with hχv | hχv
    · -- `χStar j = true`: directly extract witness at `(+1, 0)`!
      rw [hχv] at hχj_eq
      have hex : ∃ z : Tstar.carrier × Tstar.carrier,
          z ∈ (S uj).toSet ∧ z ∉ (S vj).toSet ∧ st Tstar z.1 = 1 ∧ st Tstar z.2 = 0 := by
        simpa using hχj_eq.symm
      obtain ⟨z, hzu, hzv, hst1, hst2⟩ := hex
      exact ⟨z, (hlift_wit z hzu hzv).1, (hlift_wit z hzu hzv).2, by simp [hχv, hst1], hst2⟩
    · -- `χStar j = false`: no witness at `+1`, so any witness in `S uj \ S vj` must have `st = (-1, 0)`!
      rw [hχv] at hχj_eq
      have hno : ¬ ∃ z : Tstar.carrier × Tstar.carrier,
          z ∈ (S uj).toSet ∧ z ∉ (S vj).toSet ∧ st Tstar z.1 = 1 ∧ st Tstar z.2 = 0 := by
        simpa using hχj_eq.symm
      have hnot_sub : ¬ (S uj).toSet ⊆ (S vj).toSet := by
        rw [← hS_ord]; intro h
        have h1 := h j.castSucc
        simp only [uj, vj, Function.update_self, a, b, ↓reduceIte] at h1
        exact not_le_of_gt hlt h1
      rw [Set.not_subset] at hnot_sub
      obtain ⟨z, hzu, hzv⟩ := hnot_sub
      have hdom : IsLittleO (S uj).area (S vj).area := by
        refine hS_exp 3 (by omega) uj vj (fun k hk => by omega) ?_
        have h3ne : (3 : Fin 4) ≠ j.castSucc := fun h => by
          have h1 := j.2
          have h2 : (3 : ℕ) = j.1 := by simpa using congrArg Fin.val h
          omega
        simp only [uj, vj, Function.update_of_ne h3ne, a, b, h3ne, ↓reduceIte]
        exact Fin.lt_def.2 (by change 0 < M₀; omega)
      have hclr := lem_5_2_clearance ha0_pos ha0_inf (hS_geom uj).2.2 (hS_geom vj).2.2
        (hS_geom uj).1 (hS_geom uj).2.1 (hS_geom vj).1 (hS_geom vj).2.1
        (hS_area_inf vj) hdom z hzu hzv
      rcases hclr.1 with hpos | hneg
      · exact (hno ⟨z, hzu, hzv, hpos, hclr.2⟩).elim
      · exact ⟨z, (hlift_wit z hzu hzv).1, (hlift_wit z hzu hzv).2, by simp [hχv, hneg], hclr.2⟩
  -- Step 4: Dispatch the 3 cases (`r ≥ 3`, `r = 2 ∧ χ₀ ≠ χ₁`, `r = 2 ∧ χ₀ = χ₁`)!
  by_cases hr3 : 3 ≤ r
  · -- Pigeonhole on `χStar 0, χStar 1, χStar 2` picks `a < b` in `Fin 3` with `χStar a = χStar b` and `b ≥ 1 ≥ 4 - r`!
    by_cases h01 : χStar 0 = χStar 1
    · exact BranchM1Closure.close_via_w2a hM0_w2a hW2a S a₀ ha0_pos ha0_inf hS_ord hS_area_inf
        hS_exp hS_geom χStar hS_wit 0 1 (by decide) (by omega) h01
    · by_cases h02 : χStar 0 = χStar 2
      · exact BranchM1Closure.close_via_w2a hM0_w2a hW2a S a₀ ha0_pos ha0_inf hS_ord hS_area_inf
          hS_exp hS_geom χStar hS_wit 0 2 (by decide) (by omega) h02
      · have h12 : χStar 1 = χStar 2 := by
          rcases Bool.eq_false_or_eq_true (χStar 0) with h0 | h0 <;>
          rcases Bool.eq_false_or_eq_true (χStar 1) with h1 | h1 <;>
          rcases Bool.eq_false_or_eq_true (χStar 2) with h2 | h2 <;>
          first | exact (h01 (h0.trans h1.symm)).elim
                | exact (h02 (h0.trans h2.symm)).elim
                | exact h1.trans h2.symm
        exact BranchM1Closure.close_via_w2a hM0_w2a hW2a S a₀ ha0_pos ha0_inf hS_ord hS_area_inf
          hS_exp hS_geom χStar hS_wit 1 2 (by decide) (by omega) h12
  · have hr_eq2 : r = 2 := by omega
    by_cases h01 : χStar 0 = χStar 1
    · exact BranchM1Closure.close_via_nonosc hM0_6 S a₀ ha0_pos ha0_inf hS_ord
        (fun x y hlt => hS_exp 3 (by omega) x y (fun k hk => by omega) hlt)
        (fun x y h2 h3 => hS_pinch x y (fun k hk => by
          have hk2 : k = 2 ∨ k = 3 := by omega
          rcases hk2 with rfl | rfl <;> assumption))
        hS_geom χStar hS_wit h01
    · by_cases h02 : χStar 0 = χStar 2
      · exact BranchM1Closure.close_via_w2a hM0_w2a hW2a S a₀ ha0_pos ha0_inf hS_ord hS_area_inf
          hS_exp hS_geom χStar hS_wit 0 2 (by decide) (by omega) h02
      · have h12 : χStar 1 = χStar 2 := by
          rcases Bool.eq_false_or_eq_true (χStar 0) with h0 | h0 <;>
          rcases Bool.eq_false_or_eq_true (χStar 1) with h1 | h1 <;>
          rcases Bool.eq_false_or_eq_true (χStar 2) with h2 | h2 <;>
          first | exact (h01 (h0.trans h1.symm)).elim
                | exact (h02 (h0.trans h2.symm)).elim
                | exact h1.trans h2.symm
        exact BranchM1Closure.close_via_w2a hM0_w2a hW2a S a₀ ha0_pos ha0_inf hS_ord hS_area_inf
          hS_exp hS_geom χStar hS_wit 1 2 (by decide) (by omega) h12

end EllipseOrders.Proofs
