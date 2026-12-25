module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.BranchM1Closure

@[expose] public section

noncomputable section

/-!
# Section 5.3: Closure of Case 1 (`lem:proj_contract`, `thm:case1`) & Complete Case-II Refutation (`cor:frontB`)

Proves:
- `polarDualU`: polar dual `E°` over every `T : UltraTree` (lifted from `BoostArea.lean`),
- `lem_5_6_proj_contract`: exact single-pair polar contraction characterization (`lem:proj_contract(2)`),
- `thm_5_7_case1_of`: complete refutation of Case 1 (Branch 1A via finite-intersection `UltraTree`
  transfer + `thm_5_1_hier_area_general` + `lem_5_3_submult_ultra` + `thm_5_5_branchM1`;
  Branch 1B via all-osculating ultrapower + `lem_5_6_proj_contract` + `boostShapeEllipseU`
  into `IsMinimalTwoSliceHyp`),
- `cor_5_12_case_ii_refutation_of`: complete Case-II assembly (`cor:frontB` -> `C22`) parameterized
  only by Track A's `r = 1` single-axis refutation and Wall 1 (`IsMinimalTwoSliceHyp`) refutation.
-/

namespace EllipseOrders.Proofs

open Filter UltraTree ShapeEllipseU

/-- Exact specification of Definition 4.1 (Minimal Two-Slice Configuration) matching
`QuadSandwich.IsMinimalTwoSliceConfig` field-for-field. -/
structure IsMinimalTwoSliceHyp (T : UltraTree) (M : ℕ)
    (E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T) : Prop where
  hM : 2 ≤ M
  order_emb : ∀ (x y : Fin 3 → Fin M) (a b : Bool),
    (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E x a).toSet ⊆ (E y b).toSet
  top_B_unit : E (fun _ => ⟨M - 1, by omega⟩) true = ShapeEllipseU.unitDisk T
  topA_C4_pos : 0 < (E (fun _ => ⟨M - 1, by omega⟩) false).dualCoeff4
  has_sliceB_scale :
    ∃ sB : T.carrier, 0 ≤ sB ∧ IsInfinitesimal sB ∧
      (∀ z : Fin 3 → Fin M, (E z true).nearDisk sB) ∧
      IsLittleO sB (E (fun _ => ⟨M - 1, by omega⟩) false).dualCoeff4
  has_topA_nearDisk :
    ∃ ηA : T.carrier, 0 ≤ ηA ∧ IsInfinitesimal ηA ∧
      (E (fun _ => ⟨M - 1, by omega⟩) false).nearDisk ηA
  centroid_inf :
    let E_A := E (fun _ => ⟨M - 1, by omega⟩) false
    IsInfinitesimal (-E_A.dualCoeff3 / (4 * E_A.dualCoeff4))
  shifted_coeffs_inf :
    let E_A := E (fun _ => ⟨M - 1, by omega⟩) false
    let C4 := E_A.dualCoeff4
    let cA := -E_A.dualCoeff3 / (4 * C4)
    let α2 := (E_A.dualCoeff2 + 3 * E_A.dualCoeff3 * cA + 6 * C4 * cA ^ 2) / C4
    let α1 := (E_A.dualCoeff1 + 2 * E_A.dualCoeff2 * cA +
      3 * E_A.dualCoeff3 * cA ^ 2 + 4 * C4 * cA ^ 3) / C4
    let α0 := (E_A.dualCoeff0 + E_A.dualCoeff1 * cA + E_A.dualCoeff2 * cA ^ 2 +
      E_A.dualCoeff3 * cA ^ 3 + C4 * cA ^ 4) / C4
    IsInfinitesimal α2 ∧ IsInfinitesimal α1 ∧ IsInfinitesimal α0

namespace PolarContract

/-! ### Part 1: Polar Dual `polarDualU`, Translation, and `HasPolarRatioGt` -/

/-- Exact origin-interior parameter `κ(e) = 1 - cᵀ Σ⁻¹ c` (`> 0` iff `(0, 0) ∈ int(e)`). -/
def originKappaU {T : UltraTree} (e : ShapeEllipseU T) : T.carrier :=
  1 - (e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2) / e.det

lemma originKappaU_le_one {T : UltraTree} (e : ShapeEllipseU T) : originKappaU e ≤ 1 := by
  unfold originKappaU
  have h1 : 0 ≤ e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2 := by
    have hid : e.s11 * (e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2) =
        (e.s11 * e.cy - e.s12 * e.cx) ^ 2 + e.det * e.cx ^ 2 := by
      unfold ShapeEllipseU.det; ring
    nlinarith only [hid, e.hs11, e.det_pos, sq_nonneg (e.s11 * e.cy - e.s12 * e.cx), sq_nonneg e.cx]
  have hdiv : 0 ≤ (e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2) / e.det :=
    div_nonneg h1 e.det_pos.le
  linarith only [hdiv]

lemma originKappaU_unitDisk (T : UltraTree) : originKappaU (unitDisk T) = 1 := by
  simp [originKappaU, unitDisk, det]

lemma polarDualU_hs11 {T : UltraTree} (e : ShapeEllipseU T) (hκ : 0 < originKappaU e) :
    0 < (e.s22 - e.cy ^ 2) / (originKappaU e ^ 2 * e.det) := by
  have hd : 0 < e.det := e.det_pos
  have hdet_κ : e.det * originKappaU e =
      e.det - (e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2) := by
    unfold originKappaU; field_simp [hd.ne']
  have hs22_sub : 0 < e.s22 - e.cy ^ 2 := by
    have hid : e.det * (e.s22 - e.cy ^ 2) =
        e.s22 * (e.det * originKappaU e) + (e.s22 * e.cx - e.s12 * e.cy) ^ 2 := by
      rw [hdet_κ]; unfold ShapeEllipseU.det; ring
    nlinarith only [hid, e.s22_pos, mul_pos hd hκ, sq_nonneg (e.s22 * e.cx - e.s12 * e.cy), hd]
  exact div_pos hs22_sub (by positivity)

lemma polarDualU_det_eq {T : UltraTree} (e : ShapeEllipseU T) (hκ : 0 < originKappaU e) :
    ((e.s22 - e.cy ^ 2) / (originKappaU e ^ 2 * e.det)) *
        ((e.s11 - e.cx ^ 2) / (originKappaU e ^ 2 * e.det)) -
      (-(e.s12 - e.cx * e.cy) / (originKappaU e ^ 2 * e.det)) ^ 2 =
    1 / (originKappaU e ^ 3 * e.det) := by
  have hd : 0 < e.det := e.det_pos
  have hdet_κ : e.det * originKappaU e =
      e.det - (e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2) := by
    unfold originKappaU; field_simp [hd.ne']
  field_simp [hκ.ne', hd.ne']
  have hpoly : (e.s22 - e.cy ^ 2) * (e.s11 - e.cx ^ 2) - (e.s12 - e.cx * e.cy) ^ 2 =
      e.det * originKappaU e := by
    rw [hdet_κ]; unfold ShapeEllipseU.det; ring
  nlinarith only [hpoly]

/-- Explicit polar dual `ShapeEllipseU T` for any `e` with `0 ∈ int(e)` (`0 < originKappaU e`). -/
def polarDualU {T : UltraTree} (e : ShapeEllipseU T) (hκ : 0 < originKappaU e) : ShapeEllipseU T where
  cx := -(e.s22 * e.cx - e.s12 * e.cy) / (originKappaU e * e.det)
  cy := -(-e.s12 * e.cx + e.s11 * e.cy) / (originKappaU e * e.det)
  s11 := (e.s22 - e.cy ^ 2) / (originKappaU e ^ 2 * e.det)
  s12 := -(e.s12 - e.cx * e.cy) / (originKappaU e ^ 2 * e.det)
  s22 := (e.s11 - e.cx ^ 2) / (originKappaU e ^ 2 * e.det)
  hs11 := polarDualU_hs11 e hκ
  hdet := by
    rw [polarDualU_det_eq e hκ]
    have hd := e.det_pos
    positivity

lemma polarDualU_det {T : UltraTree} (e : ShapeEllipseU T) (hκ : 0 < originKappaU e) :
    (polarDualU e hκ).det = 1 / (originKappaU e ^ 3 * e.det) :=
  polarDualU_det_eq e hκ

lemma polarDualU_area_sq {T : UltraTree} (e : ShapeEllipseU T) (hκ : 0 < originKappaU e) :
    (polarDualU e hκ).area ^ 2 * (originKappaU e ^ 3 * e.area ^ 2) = piU T ^ 4 := by
  simp only [area, mul_pow, polarDualU_det]
  have hd : 0 < e.det := e.det_pos
  rw [sqrtU_sq T (by positivity), sqrtU_sq T hd.le]
  field_simp [hκ.ne', hd.ne']

lemma polarDualU_unitDisk (T : UltraTree) (hκ : 0 < originKappaU (unitDisk T)) :
    polarDualU (unitDisk T) hκ = unitDisk T := by
  have hk : originKappaU (unitDisk T) = 1 := originKappaU_unitDisk T
  apply ShapeEllipseU.ext <;> (simp only [polarDualU, hk]; simp [unitDisk, det])

/-- Exact membership characterization `p ∈ (polarDualU e hκ).toSet ↔ e.supportFn p ≤ 1`. -/
lemma polarDualU_mem_toSet_iff {T : UltraTree} (e : ShapeEllipseU T) (hκ : 0 < originKappaU e)
    (p : T.carrier × T.carrier) :
    p ∈ (polarDualU e hκ).toSet ↔ e.supportFn p ≤ 1 := by
  have hd : 0 < e.det := e.det_pos
  have hK : 0 < e.det * originKappaU e := mul_pos hd hκ
  have hdet_κ : e.det * originKappaU e =
      e.det - (e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2) := by
    unfold originKappaU; field_simp [hd.ne']
  set K := e.det * originKappaU e
  have hpoly :
      (e.s11 - e.cx ^ 2) * (K * p.1 + (e.s22 * e.cx - e.s12 * e.cy)) ^ 2 +
        2 * (e.s12 - e.cx * e.cy) * (K * p.1 + (e.s22 * e.cx - e.s12 * e.cy)) *
          (K * p.2 + (-e.s12 * e.cx + e.s11 * e.cy)) +
        (e.s22 - e.cy ^ 2) * (K * p.2 + (-e.s12 * e.cx + e.s11 * e.cy)) ^ 2 - e.det * K =
      K ^ 2 * (e.quadForm p - (1 - (e.cx * p.1 + e.cy * p.2)) ^ 2) := by
    rw [hdet_κ]; unfold ShapeEllipseU.det quadForm; ring
  have hmem_iff : p ∈ (polarDualU e hκ).toSet ↔
      e.quadForm p ≤ (1 - (e.cx * p.1 + e.cy * p.2)) ^ 2 := by
    rw [BranchM1Closure.mem_toSet_iff_le_det, polarDualU_det]
    simp only [polarDualU]
    have hK_ne : K ≠ 0 := hK.ne'
    have hden_pos : 0 < originKappaU e ^ 4 * e.det ^ 3 := by positivity
    have hmul :
        (e.s11 - e.cx ^ 2) / (originKappaU e ^ 2 * e.det) *
            (p.1 - -(e.s22 * e.cx - e.s12 * e.cy) / (originKappaU e * e.det)) ^ 2 -
          2 * (-(e.s12 - e.cx * e.cy) / (originKappaU e ^ 2 * e.det)) *
            (p.1 - -(e.s22 * e.cx - e.s12 * e.cy) / (originKappaU e * e.det)) *
            (p.2 - -(-e.s12 * e.cx + e.s11 * e.cy) / (originKappaU e * e.det)) +
          (e.s22 - e.cy ^ 2) / (originKappaU e ^ 2 * e.det) *
            (p.2 - -(-e.s12 * e.cx + e.s11 * e.cy) / (originKappaU e * e.det)) ^ 2 -
          1 / (originKappaU e ^ 3 * e.det) =
        ((e.s11 - e.cx ^ 2) * (K * p.1 + (e.s22 * e.cx - e.s12 * e.cy)) ^ 2 +
          2 * (e.s12 - e.cx * e.cy) * (K * p.1 + (e.s22 * e.cx - e.s12 * e.cy)) *
            (K * p.2 + (-e.s12 * e.cx + e.s11 * e.cy)) +
          (e.s22 - e.cy ^ 2) * (K * p.2 + (-e.s12 * e.cx + e.s11 * e.cy)) ^ 2 - e.det * K) /
        (originKappaU e ^ 4 * e.det ^ 3) := by
      dsimp only [K]; field_simp [hκ.ne', hd.ne']; ring
    constructor
    · intro hle
      have hnp : (e.s11 - e.cx ^ 2) / (originKappaU e ^ 2 * e.det) * _ - _ + _ -
          1 / (originKappaU e ^ 3 * e.det) ≤ 0 := sub_nonpos.2 hle
      rw [hmul, hpoly, div_nonpos_iff] at hnp
      have hnum : K ^ 2 * (e.quadForm p - (1 - (e.cx * p.1 + e.cy * p.2)) ^ 2) ≤ 0 := by
        rcases hnp with ⟨_, h2⟩ | ⟨h1, _⟩
        · linarith only [h2, hden_pos]
        · exact h1
      have hsub : e.quadForm p - (1 - (e.cx * p.1 + e.cy * p.2)) ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right hnum (sq_pos_of_pos hK)
      linarith only [hsub]
    · intro hle
      rw [← sub_nonpos, hmul, hpoly]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg K) (sub_nonpos.2 hle)) hden_pos.le
  rw [hmem_iff]
  have h0_mem : (0, 0) ∈ e.toSet := by
    rw [BranchM1Closure.mem_toSet_iff_le_det]
    simp only [zero_sub, neg_sq, mul_neg, neg_mul, neg_neg]
    linarith only [hK, hdet_κ]
  have hqf_nn : 0 ≤ e.quadForm p := by
    by_cases hp : p.1 ^ 2 + p.2 ^ 2 = 0
    · have hp1 : p.1 = 0 := sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg p.2]) (sq_nonneg _))
      have hp2 : p.2 = 0 := sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg p.1]) (sq_nonneg _))
      simp [quadForm, hp1, hp2]
    · exact (quadForm_pos T e hp).le
  have hhw_sq : e.halfWidth p ^ 2 = e.quadForm p := sqrtU_sq T hqf_nn
  have hhw_nn : 0 ≤ e.halfWidth p := sqrtU_nonneg T _
  constructor
  · intro hq
    -- Must also check `cx * p.1 + cy * p.2 < 1` (since `0 ∈ int(e)` means `halfWidth p > |cx p.1 + cy p.2|`?
    -- Specifically, `cᵀ Σ⁻¹ c < 1` gives `(c·p)² ≤ (cᵀ Σ⁻¹ c)(pᵀ Σ p) < pᵀ Σ p = quadForm p` when `p ≠ 0`!)
    have hcs : (e.cx * p.1 + e.cy * p.2) ^ 2 ≤ (1 - originKappaU e) * e.quadForm p := by
      have hid : e.det * (1 - originKappaU e) * e.quadForm p - e.det * (e.cx * p.1 + e.cy * p.2) ^ 2 =
          (e.s11 * (e.cy * p.1 - e.cx * p.2) - e.s12 * (e.cx * p.1 - e.cy * p.2) +
            (e.s22 * e.cx * p.1 - e.s11 * e.cx * p.1)) ^ 2 * 0 +
          e.det * ((e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2) *
            e.quadForm p / e.det - (e.cx * p.1 + e.cy * p.2) ^ 2) := by
        unfold originKappaU; field_simp [hd.ne']; ring
      have hcs2 : (e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2) * e.quadForm p -
          e.det * (e.cx * p.1 + e.cy * p.2) ^ 2 =
          ((e.s22 * e.cx - e.s12 * e.cy) * p.2 - (-e.s12 * e.cx + e.s11 * e.cy) * p.1) ^ 2 := by
        unfold ShapeEllipseU.det quadForm; ring
      have hnn : 0 ≤ (e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2) * e.quadForm p -
          e.det * (e.cx * p.1 + e.cy * p.2) ^ 2 := by
        rw [hcs2]; exact sq_nonneg _
      have h1 : e.det * (1 - originKappaU e) =
          e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2 := by
        unfold originKappaU; field_simp [hd.ne']; ring
      have hmul := congrArg (· * e.quadForm p) h1
      nlinarith only [hnn, hmul, hd]
    have hdot_lt : e.cx * p.1 + e.cy * p.2 < 1 := by
      by_contra hge; push Not at hge
      have h1 : 0 ≤ 1 - originKappaU e := by linarith only [originKappaU_le_one e]
      have h2 : (e.cx * p.1 + e.cy * p.2) ^ 2 ≤ (1 - originKappaU e) * (1 - (e.cx * p.1 + e.cy * p.2)) ^ 2 :=
        hcs.trans (mul_le_mul_of_nonneg_left hq h1)
      -- Since `x := c·p ≥ 1`, `x² ≥ 1` while `(1 - κ)(1 - x)² < (x - 1)² < x²` (as `x ≥ 1` -> `2x - 1 ≥ 1 > 0`)!
      have h3 : (1 - (e.cx * p.1 + e.cy * p.2)) ^ 2 < (e.cx * p.1 + e.cy * p.2) ^ 2 := by
        nlinarith only [hge]
      nlinarith only [h2, h3, hκ, sq_nonneg (1 - (e.cx * p.1 + e.cy * p.2))]
    simp only [supportFn]
    nlinarith only [hq, hhw_sq, hhw_nn, hdot_lt]
  · intro hle
    simp only [supportFn] at hle
    have h1 : e.halfWidth p ≤ 1 - (e.cx * p.1 + e.cy * p.2) := by linarith only [hle]
    nlinarith only [h1, hhw_sq, hhw_nn]

/-- Polar duality reverses inclusion. -/
lemma polarDualU_subset_iff {T : UltraTree} {e₁ e₂ : ShapeEllipseU T}
    (hκ₁ : 0 < originKappaU e₁) (hκ₂ : 0 < originKappaU e₂) :
    (polarDualU e₂ hκ₂).toSet ⊆ (polarDualU e₁ hκ₁).toSet ↔ e₁.toSet ⊆ e₂.toSet := by
  constructor
  · intro hsub
    rw [subset_iff_supportFn_le T]
    intro u
    by_cases hu : e₂.supportFn u ≤ 0
    · -- Impossible for `0 ∈ int(e₂)` unless `u = 0`!
      have h0 : (0, 0) ∈ e₂.toSet := by
        have hd := e₂.det_pos
        have hdet_κ : e₂.det * originKappaU e₂ =
            e₂.det - (e₂.s22 * e₂.cx ^ 2 - 2 * e₂.s12 * e₂.cx * e₂.cy + e₂.s11 * e₂.cy ^ 2) := by
          unfold originKappaU; field_simp [hd.ne']
        rw [BranchM1Closure.mem_toSet_iff_le_det]
        simp only [zero_sub, neg_sq, mul_neg, neg_mul, neg_neg]
        nlinarith only [mul_pos hd hκ₂, hdet_κ]
      have hge0 : 0 ≤ e₂.supportFn u := by simpa using dot_le_supportFn T e₂ h0 u
      have heq0 : e₂.supportFn u = 0 := le_antisymm hu hge0
      have hu0 : u.1 ^ 2 + u.2 ^ 2 = 0 := by
        by_contra hne
        have hqf_pos := quadForm_pos T e₂ hne
        have hcs : (e₂.cx * u.1 + e₂.cy * u.2) ^ 2 ≤ (1 - originKappaU e₂) * e₂.quadForm u := by
          have hd := e₂.det_pos
          have hcs2 : (e₂.s22 * e₂.cx ^ 2 - 2 * e₂.s12 * e₂.cx * e₂.cy + e₂.s11 * e₂.cy ^ 2) * e₂.quadForm u -
              e₂.det * (e₂.cx * u.1 + e₂.cy * u.2) ^ 2 =
              ((e₂.s22 * e₂.cx - e₂.s12 * e₂.cy) * u.2 - (-e₂.s12 * e₂.cx + e₂.s11 * e₂.cy) * u.1) ^ 2 := by
            unfold ShapeEllipseU.det quadForm; ring
          have h1 : e₂.det * (1 - originKappaU e₂) =
              e₂.s22 * e₂.cx ^ 2 - 2 * e₂.s12 * e₂.cx * e₂.cy + e₂.s11 * e₂.cy ^ 2 := by
            unfold originKappaU; field_simp [hd.ne']; ring
          have hmul := congrArg (· * e₂.quadForm u) h1
          nlinarith only [hcs2, hmul, hd, sq_nonneg ((e₂.s22 * e₂.cx - e₂.s12 * e₂.cy) * u.2 - (-e₂.s12 * e₂.cx + e₂.s11 * e₂.cy) * u.1)]
        have hhw_sq : e₂.halfWidth u ^ 2 = e₂.quadForm u := sqrtU_sq T hqf_pos.le
        have hhw_pos : 0 < e₂.halfWidth u := sqrtU_pos T hqf_pos
        simp only [supportFn] at heq0
        have hneg : e₂.cx * u.1 + e₂.cy * u.2 = -e₂.halfWidth u := by linarith only [heq0]
        have : (e₂.cx * u.1 + e₂.cy * u.2) ^ 2 = e₂.quadForm u := by rw [hneg, neg_sq, hhw_sq]
        nlinarith only [hcs, this, hκ₂, hqf_pos]
      have hu1 : u.1 = 0 := sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg u.2]) (sq_nonneg _))
      have hu2 : u.2 = 0 := sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg u.1]) (sq_nonneg _))
      simp [supportFn, halfWidth, quadForm, hu1, hu2, sqrtU_zero]
    · push Not at hu
      set s := e₂.supportFn u
      let p : T.carrier × T.carrier := (u.1 / s, u.2 / s)
      have hp2 : e₂.supportFn p = 1 := by
        have hscale : e₂.supportFn p = s⁻¹ * e₂.supportFn u := by
          simp only [supportFn, p]
          have hhw := BranchM1Closure.halfWidth_smul e₂ (inv_nonneg.2 hu.le) u
          have hp_eq : (u.1 / s, u.2 / s) = (s⁻¹ * u.1, s⁻¹ * u.2) := by
            ext <;> simp [div_eq_inv_mul]
          rw [hp_eq, hhw]; ring
        rw [hscale]; exact inv_mul_cancel₀ hu.ne'
      have hp1 : e₁.supportFn p ≤ 1 :=
        (polarDualU_mem_toSet_iff e₁ hκ₁ p).1 (hsub ((polarDualU_mem_toSet_iff e₂ hκ₂ p).2 hp2.le))
      have hscale1 : e₁.supportFn p = s⁻¹ * e₁.supportFn u := by
        simp only [supportFn, p]
        have hhw := BranchM1Closure.halfWidth_smul e₁ (inv_nonneg.2 hu.le) u
        have hp_eq : (u.1 / s, u.2 / s) = (s⁻¹ * u.1, s⁻¹ * u.2) := by
          ext <;> simp [div_eq_inv_mul]
        rw [hp_eq, hhw]; ring
      rw [hscale1] at hp1
      have := mul_le_mul_of_nonneg_left hp1 hu.le
      rw [← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul, mul_one] at this
      exact this
  · intro hsub p hp
    rw [polarDualU_mem_toSet_iff] at hp ⊢
    exact le_trans ((subset_iff_supportFn_le T e₁ e₂).1 hsub p) hp

/-- Translation `e ↦ e + (tx, ty)`. -/
def translateU {T : UltraTree} (e : ShapeEllipseU T) (tx ty : T.carrier) : ShapeEllipseU T :=
  e.affineMap 1 0 0 1 tx ty (by norm_num)

lemma translateU_area {T : UltraTree} (e : ShapeEllipseU T) (tx ty : T.carrier) :
    (translateU e tx ty).area = e.area := by
  dsimp only [translateU]; rw [affineMap_area]; norm_num

lemma translateU_subset_iff {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (tx ty : T.carrier) :
    (translateU e₁ tx ty).toSet ⊆ (translateU e₂ tx ty).toSet ↔ e₁.toSet ⊆ e₂.toSet :=
  affineMap_subset_iff e₁ e₂ 1 0 0 1 tx ty (by norm_num)

lemma originKappaU_mono {T : UltraTree} {e₁ e₂ : ShapeEllipseU T}
    (hsub : e₁.toSet ⊆ e₂.toSet) (hκ₁ : 0 < originKappaU e₁) :
    0 < originKappaU e₂ := by
  -- Since `0 < originKappaU e₁`, a small disk around `0` lies in `e₁ ⊆ e₂`, so `e₂` cannot have `κ ≤ 0`.
  -- Pure algebra: `originKappaU e₂ ≤ 0` would mean `0` is outside or on `∂e₂`, so there is a unit `u`
  -- with `e₂.supportFn u ≤ 0`, contradicting `e₁.supportFn u > 0`!
  by_contra hle; push Not at hle
  have hd₂ := e₂.det_pos
  have hdet_κ₂ : e₂.det * originKappaU e₂ =
      e₂.det - (e₂.s22 * e₂.cx ^ 2 - 2 * e₂.s12 * e₂.cx * e₂.cy + e₂.s11 * e₂.cy ^ 2) := by
    unfold originKappaU; field_simp [hd₂.ne']
  set Q₂ := e₂.s22 * e₂.cx ^ 2 - 2 * e₂.s12 * e₂.cx * e₂.cy + e₂.s11 * e₂.cy ^ 2
  have hQ₂_ge : e₂.det ≤ Q₂ := by nlinarith only [mul_nonpos_of_nonneg_of_nonpos hd₂.le hle, hdet_κ₂]
  have hQ₂_pos : 0 < Q₂ := lt_of_lt_of_le hd₂ hQ₂_ge
  let u : T.carrier × T.carrier := (-(e₂.s22 * e₂.cx - e₂.s12 * e₂.cy), -(-e₂.s12 * e₂.cx + e₂.s11 * e₂.cy))
  have hdot₂ : e₂.cx * u.1 + e₂.cy * u.2 = -Q₂ := by dsimp [u, Q₂]; ring
  have hqf₂ : e₂.quadForm u = e₂.det * Q₂ := by simp only [quadForm, det, u, Q₂]; ring
  have hhw₂ : e₂.halfWidth u ≤ Q₂ := by
    simp only [halfWidth, hqf₂]
    have hsq := sqrtU_sq T (mul_nonneg hd₂.le hQ₂_pos.le)
    have hnn := sqrtU_nonneg T (e₂.det * Q₂)
    nlinarith only [hsq, hnn, hQ₂_ge, hQ₂_pos]
  have hsup₂ : e₂.supportFn u ≤ 0 := by simp only [supportFn]; linarith only [hdot₂, hhw₂]
  have hsup₁ : e₁.supportFn u ≤ 0 := le_trans ((subset_iff_supportFn_le T e₁ e₂).1 hsub u) hsup₂
  have hu_ne : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := by
    intro h0
    have hu1 : u.1 = 0 := sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg u.2]) (sq_nonneg _))
    have hu2 : u.2 = 0 := sq_eq_zero_iff.1 (le_antisymm (by linarith [sq_nonneg u.1]) (sq_nonneg _))
    rw [hu1, hu2] at hdot₂; linarith only [hdot₂, hQ₂_pos]
  have hqf₁ := quadForm_pos T e₁ hu_ne
  have hcs₁ : (e₁.cx * u.1 + e₁.cy * u.2) ^ 2 ≤ (1 - originKappaU e₁) * e₁.quadForm u := by
    have hd₁ := e₁.det_pos
    have hcs2 : (e₁.s22 * e₁.cx ^ 2 - 2 * e₁.s12 * e₁.cx * e₁.cy + e₁.s11 * e₁.cy ^ 2) * e₁.quadForm u -
        e₁.det * (e₁.cx * u.1 + e₁.cy * u.2) ^ 2 =
        ((e₁.s22 * e₁.cx - e₁.s12 * e₁.cy) * u.2 - (-e₁.s12 * e₁.cx + e₁.s11 * e₁.cy) * u.1) ^ 2 := by
      unfold ShapeEllipseU.det quadForm; ring
    have h1 : e₁.det * (1 - originKappaU e₁) =
        e₁.s22 * e₁.cx ^ 2 - 2 * e₁.s12 * e₁.cx * e₁.cy + e₁.s11 * e₁.cy ^ 2 := by
      unfold originKappaU; field_simp [hd₁.ne']; ring
    have hmul := congrArg (· * e₁.quadForm u) h1
    nlinarith only [hcs2, hmul, hd₁, sq_nonneg ((e₁.s22 * e₁.cx - e₁.s12 * e₁.cy) * u.2 - (-e₁.s12 * e₁.cx + e₁.s11 * e₁.cy) * u.1)]
  have hhw₁_sq : e₁.halfWidth u ^ 2 = e₁.quadForm u := sqrtU_sq T hqf₁.le
  have hhw₁_pos : 0 < e₁.halfWidth u := sqrtU_pos T hqf₁
  simp only [supportFn] at hsup₁
  nlinarith only [hsup₁, hcs₁, hhw₁_sq, hhw₁_pos, hκ₁, hqf₁]

/-- Polar contraction ratio strictly exceeds `γ`: avoids `sSup` completely while staying
affine-invariant, pair-monotone, and directly transferable across ultrapowers. -/
def HasPolarRatioGt {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (γ : T.carrier) : Prop :=
  ∃ (p₀ : T.carrier × T.carrier)
    (hκ₁ : 0 < originKappaU (translateU e₁ (-p₀.1) (-p₀.2)))
    (hκ₂ : 0 < originKappaU (translateU e₂ (-p₀.1) (-p₀.2))),
    γ * (polarDualU (translateU e₁ (-p₀.1) (-p₀.2)) hκ₁).area <
      (polarDualU (translateU e₂ (-p₀.1) (-p₀.2)) hκ₂).area

/-- `originKappaU` is invariant under linear maps (around the translated center). -/
lemma originKappaU_affineMap_translate {T : UltraTree} (e : ShapeEllipseU T)
    (m11 m12 m21 m22 tx ty : T.carrier) (hdetM : m11 * m22 - m12 * m21 ≠ 0)
    (p₀ : T.carrier × T.carrier) :
    let e' := e.affineMap m11 m12 m21 m22 tx ty hdetM
    let p₀' := (m11 * p₀.1 + m12 * p₀.2 + tx, m21 * p₀.1 + m22 * p₀.2 + ty)
    originKappaU (translateU e' (-p₀'.1) (-p₀'.2)) =
      originKappaU (translateU e (-p₀.1) (-p₀.2)) := by
  dsimp only [originKappaU, translateU, affineMap, det]
  have hdet_eq :
      (e.s11 * m11 ^ 2 + 2 * e.s12 * m11 * m12 + e.s22 * m12 ^ 2) *
        (e.s11 * m21 ^ 2 + 2 * e.s12 * m21 * m22 + e.s22 * m22 ^ 2) -
      (e.s11 * m11 * m21 + e.s12 * (m11 * m22 + m12 * m21) + e.s22 * m12 * m22) ^ 2 =
      (m11 * m22 - m12 * m21) ^ 2 * (e.s11 * e.s22 - e.s12 ^ 2) := by ring
  have hnum :
      (e.s11 * m21 ^ 2 + 2 * e.s12 * m21 * m22 + e.s22 * m22 ^ 2) *
        (m11 * e.cx + m12 * e.cy + tx + -(m11 * p₀.1 + m12 * p₀.2 + tx)) ^ 2 -
      2 * (e.s11 * m11 * m21 + e.s12 * (m11 * m22 + m12 * m21) + e.s22 * m12 * m22) *
        (m11 * e.cx + m12 * e.cy + tx + -(m11 * p₀.1 + m12 * p₀.2 + tx)) *
        (m21 * e.cx + m22 * e.cy + ty + -(m21 * p₀.1 + m22 * p₀.2 + ty)) +
      (e.s11 * m11 ^ 2 + 2 * e.s12 * m11 * m12 + e.s22 * m12 ^ 2) *
        (m21 * e.cx + m22 * e.cy + ty + -(m21 * p₀.1 + m22 * p₀.2 + ty)) ^ 2 =
      (m11 * m22 - m12 * m21) ^ 2 *
        (e.s22 * (e.cx + -p₀.1) ^ 2 - 2 * e.s12 * (e.cx + -p₀.1) * (e.cy + -p₀.2) +
          e.s11 * (e.cy + -p₀.2) ^ 2) := by ring
  have hd : e.s11 * e.s22 - e.s12 ^ 2 ≠ 0 := e.det_pos.ne'
  simp only [one_pow, zero_pow (by norm_num : 2 ≠ 0), one_mul, zero_mul, mul_zero, add_zero, zero_add, mul_one]
  rw [hdet_eq, hnum]
  field_simp [hdetM, hd]

/-- Affine invariance of `HasPolarRatioGt`. -/
lemma hasPolarRatioGt_affineMap {T : UltraTree} {e₁ e₂ : ShapeEllipseU T} {γ : T.carrier}
    (m11 m12 m21 m22 tx ty : T.carrier) (hdetM : m11 * m22 - m12 * m21 ≠ 0)
    (hγ : 0 ≤ γ) (h : HasPolarRatioGt e₁ e₂ γ) :
    HasPolarRatioGt (e₁.affineMap m11 m12 m21 m22 tx ty hdetM)
      (e₂.affineMap m11 m12 m21 m22 tx ty hdetM) γ := by
  obtain ⟨p₀, hκ₁, hκ₂, harea⟩ := h
  let p₀' : T.carrier × T.carrier := (m11 * p₀.1 + m12 * p₀.2 + tx, m21 * p₀.1 + m22 * p₀.2 + ty)
  have heq₁ := originKappaU_affineMap_translate e₁ m11 m12 m21 m22 tx ty hdetM p₀
  have heq₂ := originKappaU_affineMap_translate e₂ m11 m12 m21 m22 tx ty hdetM p₀
  have hκ₁' : 0 < originKappaU (translateU (e₁.affineMap m11 m12 m21 m22 tx ty hdetM) (-p₀'.1) (-p₀'.2)) := by
    rwa [heq₁]
  have hκ₂' : 0 < originKappaU (translateU (e₂.affineMap m11 m12 m21 m22 tx ty hdetM) (-p₀'.1) (-p₀'.2)) := by
    rwa [heq₂]
  refine ⟨p₀', hκ₁', hκ₂', ?_⟩
  -- Compare squared areas via `polarDualU_area_sq`!
  have hA1 := polarDualU_area_sq (translateU e₁ (-p₀.1) (-p₀.2)) hκ₁
  have hA2 := polarDualU_area_sq (translateU e₂ (-p₀.1) (-p₀.2)) hκ₂
  have hA1' := polarDualU_area_sq (translateU (e₁.affineMap m11 m12 m21 m22 tx ty hdetM) (-p₀'.1) (-p₀'.2)) hκ₁'
  have hA2' := polarDualU_area_sq (translateU (e₂.affineMap m11 m12 m21 m22 tx ty hdetM) (-p₀'.1) (-p₀'.2)) hκ₂'
  rw [translateU_area] at hA1 hA2 hA1' hA2'
  rw [affineMap_area] at hA1' hA2'
  rw [heq₁] at hA1'; rw [heq₂] at hA2'
  set D := |m11 * m22 - m12 * m21|
  have hD_pos : 0 < D := abs_pos.2 hdetM
  have hrel1 : (polarDualU _ hκ₁').area * D = (polarDualU _ hκ₁).area := by
    have hsq : ((polarDualU _ hκ₁').area * D) ^ 2 = (polarDualU _ hκ₁).area ^ 2 := by
      have hpos : 0 < originKappaU (translateU e₁ (-p₀.1) (-p₀.2)) ^ 3 * e₁.area ^ 2 :=
        mul_pos (pow_pos hκ₁ 3) (sq_pos_of_pos e₁.area_pos)
      apply mul_right_cancel₀ hpos.ne'
      calc ((polarDualU _ hκ₁').area * D) ^ 2 * (originKappaU (translateU e₁ (-p₀.1) (-p₀.2)) ^ 3 * e₁.area ^ 2)
          = (polarDualU _ hκ₁').area ^ 2 * (originKappaU (translateU e₁ (-p₀.1) (-p₀.2)) ^ 3 * (D * e₁.area) ^ 2) := by ring
        _ = piU T ^ 4 := hA1'
        _ = (polarDualU _ hκ₁).area ^ 2 * (originKappaU (translateU e₁ (-p₀.1) (-p₀.2)) ^ 3 * e₁.area ^ 2) := hA1.symm
    have hnn1 : 0 ≤ (polarDualU _ hκ₁').area * D := mul_nonneg (area_pos _).le hD_pos.le
    have hnn2 : 0 ≤ (polarDualU _ hκ₁).area := (area_pos _).le
    nlinarith only [hsq, hnn1, hnn2]
  have hrel2 : (polarDualU _ hκ₂').area * D = (polarDualU _ hκ₂).area := by
    have hsq : ((polarDualU _ hκ₂').area * D) ^ 2 = (polarDualU _ hκ₂).area ^ 2 := by
      have hpos : 0 < originKappaU (translateU e₂ (-p₀.1) (-p₀.2)) ^ 3 * e₂.area ^ 2 :=
        mul_pos (pow_pos hκ₂ 3) (sq_pos_of_pos e₂.area_pos)
      apply mul_right_cancel₀ hpos.ne'
      calc ((polarDualU _ hκ₂').area * D) ^ 2 * (originKappaU (translateU e₂ (-p₀.1) (-p₀.2)) ^ 3 * e₂.area ^ 2)
          = (polarDualU _ hκ₂').area ^ 2 * (originKappaU (translateU e₂ (-p₀.1) (-p₀.2)) ^ 3 * (D * e₂.area) ^ 2) := by ring
        _ = piU T ^ 4 := hA2'
        _ = (polarDualU _ hκ₂).area ^ 2 * (originKappaU (translateU e₂ (-p₀.1) (-p₀.2)) ^ 3 * e₂.area ^ 2) := hA2.symm
    have hnn1 : 0 ≤ (polarDualU _ hκ₂').area * D := mul_nonneg (area_pos _).le hD_pos.le
    have hnn2 : 0 ≤ (polarDualU _ hκ₂).area := (area_pos _).le
    nlinarith only [hsq, hnn1, hnn2]
  nlinarith only [harea, hrel1, hrel2, hD_pos, hγ]

/-- Monotonicity of `HasPolarRatioGt` under shrinking the pair `e₁ ⊆ e₁' ⊆ e₂' ⊆ e₂`. -/
lemma hasPolarRatioGt_mono {T : UltraTree} {e₁ e₁' e₂' e₂ : ShapeEllipseU T} {γ : T.carrier}
    (hγ : 0 ≤ γ) (h1 : e₁.toSet ⊆ e₁'.toSet) (h12 : e₁'.toSet ⊆ e₂'.toSet)
    (h2 : e₂'.toSet ⊆ e₂.toSet)
    (h : HasPolarRatioGt e₁ e₂ γ) : HasPolarRatioGt e₁' e₂' γ := by
  obtain ⟨p₀, hκ₁, hκ₂, harea⟩ := h
  have h1t : (translateU e₁ (-p₀.1) (-p₀.2)).toSet ⊆ (translateU e₁' (-p₀.1) (-p₀.2)).toSet :=
    (translateU_subset_iff _ _ _ _).2 h1
  have h12t : (translateU e₁' (-p₀.1) (-p₀.2)).toSet ⊆ (translateU e₂' (-p₀.1) (-p₀.2)).toSet :=
    (translateU_subset_iff _ _ _ _).2 h12
  have h2t : (translateU e₂' (-p₀.1) (-p₀.2)).toSet ⊆ (translateU e₂ (-p₀.1) (-p₀.2)).toSet :=
    (translateU_subset_iff _ _ _ _).2 h2
  have hκ₁' : 0 < originKappaU (translateU e₁' (-p₀.1) (-p₀.2)) := originKappaU_mono h1t hκ₁
  have hκ₂' : 0 < originKappaU (translateU e₂' (-p₀.1) (-p₀.2)) := originKappaU_mono h12t hκ₁'
  refine ⟨p₀, hκ₁', hκ₂', ?_⟩
  have hA1 := subset_area_le ((polarDualU_subset_iff hκ₁ hκ₁').2 h1t)
  have hA2 := subset_area_le ((polarDualU_subset_iff hκ₂' hκ₂).2 h2t)
  nlinarith only [harea, hA1, hA2, hγ]

/-! ### Part 2: Exact Single-Pair Polar Contraction Characterization (`lem:proj_contract(2)`) -/

/-- Dilation around a basepoint `p₀` by factor `s > 0`: `z ↦ p₀ + s (z - p₀)`. -/
def dilateAroundU {T : UltraTree} (e : ShapeEllipseU T) (p₀ : T.carrier × T.carrier)
    {s : T.carrier} (hs : 0 < s) : ShapeEllipseU T :=
  e.affineMap s 0 0 s ((1 - s) * p₀.1) ((1 - s) * p₀.2) (by
    have : s * s - 0 * 0 = s ^ 2 := by ring
    rw [this]; exact (sq_pos_of_pos hs).ne')

lemma dilateAroundU_area {T : UltraTree} (e : ShapeEllipseU T) (p₀ : T.carrier × T.carrier)
    {s : T.carrier} (hs : 0 < s) :
    (dilateAroundU e p₀ hs).area = s ^ 2 * e.area := by
  dsimp only [dilateAroundU]; rw [affineMap_area]
  rw [show s * s - 0 * 0 = s ^ 2 by ring, abs_of_pos (sq_pos_of_pos hs)]

lemma dilateAroundU_originKappaU {T : UltraTree} (e : ShapeEllipseU T) (p₀ : T.carrier × T.carrier)
    {s : T.carrier} (hs : 0 < s) :
    originKappaU (translateU (dilateAroundU e p₀ hs) (-p₀.1) (-p₀.2)) =
      originKappaU (translateU e (-p₀.1) (-p₀.2)) := by
  have h := originKappaU_affineMap_translate e s 0 0 s ((1 - s) * p₀.1) ((1 - s) * p₀.2)
    (by rw [show s * s - 0 * 0 = s ^ 2 by ring]; exact (sq_pos_of_pos hs).ne') p₀
  have hp1 : s * p₀.1 + 0 * p₀.2 + (1 - s) * p₀.1 = p₀.1 := by ring
  have hp2 : 0 * p₀.1 + s * p₀.2 + (1 - s) * p₀.2 = p₀.2 := by ring
  dsimp only at h
  rw [hp1, hp2] at h
  exact h

/-- Real-field base case of `exists_maximal_dilate_to_unitDisk`: pure `ℝ` algebra & compactness. -/
private lemma exists_maximal_dilate_to_unitDisk_real (e : ShapeEllipseU .real)
    (p₀ : ℝ × ℝ) (heB : e.toSet ⊆ unitDisk2DU .real)
    (hκ : 0 < originKappaU (translateU e (-p₀.1) (-p₀.2))) :
    ∃ (s : ℝ) (hs : 1 ≤ s) (q' : ℝ × ℝ),
      q'.1 ^ 2 + q'.2 ^ 2 = 1 ∧
      (dilateAroundU e p₀ (lt_of_lt_of_le zero_lt_one hs)).toSet ⊆ unitDisk2DU .real ∧
      q' ∈ (dilateAroundU e p₀ (lt_of_lt_of_le zero_lt_one hs)).toSet := by
  let er : ShapeEllipse := e.toRealEllipse
  let e' : ShapeEllipseU .real := translateU e (-p₀.1) (-p₀.2)
  let e'r : ShapeEllipse := e'.toRealEllipse
  have he'_sub : ∀ u : ℝ × ℝ, e'r.supportFn u = er.supportFn u - (p₀.1 * u.1 + p₀.2 * u.2) := fun u => by
    have h1 := affineMap_supportFn e 1 0 0 1 (-p₀.1) (-p₀.2) (by norm_num) u
    change e'.supportFn u = _
    dsimp only [e', translateU]; rw [h1]
    change (-p₀.1) * u.1 + (-p₀.2) * u.2 + er.supportFn (1 * u.1 + 0 * u.2, 0 * u.1 + 1 * u.2) = _
    have hu : (1 * u.1 + 0 * u.2, 0 * u.1 + 1 * u.2) = u := by ext <;> ring
    rw [hu]; ring
  have hqf_real_pos : ∀ (f : ShapeEllipse) (u : ℝ × ℝ), u.1 ^ 2 + u.2 ^ 2 = 1 →
      0 < f.s11 * u.1 ^ 2 + 2 * f.s12 * u.1 * u.2 + f.s22 * u.2 ^ 2 := fun f u hu1 => by
    have hid : f.s11 * (f.s11 * u.1 ^ 2 + 2 * f.s12 * u.1 * u.2 + f.s22 * u.2 ^ 2) =
        (f.s11 * u.1 + f.s12 * u.2) ^ 2 + f.det * u.2 ^ 2 := by
      unfold ShapeEllipse.det; ring
    have hnn : 0 ≤ (f.s11 * u.1 + f.s12 * u.2) ^ 2 + f.det * u.2 ^ 2 := by
      nlinarith only [sq_nonneg (f.s11 * u.1 + f.s12 * u.2), sq_nonneg u.2, f.det_pos]
    have hpos : 0 < (f.s11 * u.1 + f.s12 * u.2) ^ 2 + f.det * u.2 ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : (f.s11 * u.1 + f.s12 * u.2) ^ 2 + f.det * u.2 ^ 2 = 0 := le_antisymm hle hnn
      have hu2 : u.2 = 0 := sq_eq_zero_iff.1 (by nlinarith only [h0, sq_nonneg (f.s11 * u.1 + f.s12 * u.2), f.det_pos, sq_nonneg u.2])
      have hlin : f.s11 * u.1 = 0 := by
        have h1 : (f.s11 * u.1 + f.s12 * 0) ^ 2 = 0 := by rw [hu2] at h0; linarith only [h0, show f.det * (0 : ℝ) ^ 2 = 0 by ring]
        simpa using sq_eq_zero_iff.1 h1
      have hu10 : u.1 = 0 := (mul_eq_zero.1 hlin).resolve_left f.hs11.ne'
      rw [hu10, hu2] at hu1; norm_num at hu1
    nlinarith only [hid, hpos, f.hs11]
  have he'_pos : ∀ θ : ℝ, 0 < e'r.supportFn (Real.cos θ, Real.sin θ) := fun θ => by
    let u : ℝ × ℝ := (Real.cos θ, Real.sin θ)
    have hu1 : u.1 ^ 2 + u.2 ^ 2 = 1 := by dsimp [u]; linarith [Real.sin_sq_add_cos_sq θ]
    set Q := e'r.s11 * u.1 ^ 2 + 2 * e'r.s12 * u.1 * u.2 + e'r.s22 * u.2 ^ 2
    have hqf : 0 < Q := hqf_real_pos e'r u hu1
    have hd : 0 < e'r.det := e'.det_pos
    have hκ' : (0 : ℝ) < 1 - (e'r.s22 * e'r.cx ^ 2 - 2 * e'r.s12 * e'r.cx * e'r.cy + e'r.s11 * e'r.cy ^ 2) / e'r.det := hκ
    have hcs : (e'r.cx * u.1 + e'r.cy * u.2) ^ 2 ≤
        ((e'r.s22 * e'r.cx ^ 2 - 2 * e'r.s12 * e'r.cx * e'r.cy + e'r.s11 * e'r.cy ^ 2) / e'r.det) * Q := by
      have hcs2 : (e'r.s22 * e'r.cx ^ 2 - 2 * e'r.s12 * e'r.cx * e'r.cy + e'r.s11 * e'r.cy ^ 2) * Q -
          e'r.det * (e'r.cx * u.1 + e'r.cy * u.2) ^ 2 =
          ((e'r.s22 * e'r.cx - e'r.s12 * e'r.cy) * u.2 - (-e'r.s12 * e'r.cx + e'r.s11 * e'r.cy) * u.1) ^ 2 := by
        dsimp only [Q]; unfold ShapeEllipse.det; ring
      have hnn : 0 ≤ (e'r.s22 * e'r.cx ^ 2 - 2 * e'r.s12 * e'r.cx * e'r.cy + e'r.s11 * e'r.cy ^ 2) * Q -
          e'r.det * (e'r.cx * u.1 + e'r.cy * u.2) ^ 2 := by rw [hcs2]; exact sq_nonneg _
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      linarith only [hnn]
    have hhw_sq : e'r.halfWidth u ^ 2 = Q := Real.sq_sqrt hqf.le
    have hhw_pos : 0 < e'r.halfWidth u := Real.sqrt_pos.2 hqf
    change 0 < e'r.cx * u.1 + e'r.cy * u.2 + e'r.halfWidth u
    nlinarith only [hcs, hhw_sq, hhw_pos, hκ', hqf]
  let f : ℝ → ℝ := fun θ => (1 - (p₀.1 * Real.cos θ + p₀.2 * Real.sin θ)) / e'r.supportFn (Real.cos θ, Real.sin θ)
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun θ : ℝ => 1 - (p₀.1 * Real.cos θ + p₀.2 * Real.sin θ)) := by fun_prop
    have h2 : Continuous (fun θ : ℝ => e'r.supportFn (Real.cos θ, Real.sin θ)) := by
      unfold ShapeEllipse.supportFn ShapeEllipse.halfWidth
      fun_prop
    exact h1.div h2 (fun θ => (he'_pos θ).ne')
  have hne_Icc : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, by positivity⟩
  obtain ⟨θ₀, _, hθ₀_min⟩ := isCompact_Icc.exists_isMinOn hne_Icc hf_cont.continuousOn
  have hf_min : ∀ θ : ℝ, f θ₀ ≤ f θ := fun θ => by
    let k : ℤ := ⌊θ / (2 * Real.pi)⌋
    let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have h1 := Int.floor_le (θ / (2 * Real.pi))
      have h2 := Int.lt_floor_add_one (θ / (2 * Real.pi))
      have h3 : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ h2pi).1 h1
      have h4 : θ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).1 h2
      exact ⟨by dsimp [θ']; linarith, by dsimp [θ']; linarith⟩
    have hper : f θ' = f θ := by
      have hcos : Real.cos θ' = Real.cos θ := by
        dsimp [θ']; rw [sub_eq_add_neg, ← neg_mul, ← Int.cast_neg]; exact Real.cos_add_int_mul_two_pi θ (-k)
      have hsin : Real.sin θ' = Real.sin θ := by
        dsimp [θ']; rw [sub_eq_add_neg, ← neg_mul, ← Int.cast_neg]; exact Real.sin_add_int_mul_two_pi θ (-k)
      dsimp only [f]; rw [hcos, hsin]
    rw [← hper]
    exact hθ₀_min hθ'_mem
  set s : ℝ := f θ₀
  have hs_ge1 : 1 ≤ s := by
    have hsup : er.supportFn (Real.cos θ₀, Real.sin θ₀) ≤ 1 := by
      have h := (subset_iff_supportTheta_le .real e (unitDisk .real)).1
        (by rw [unitDisk_toSet]; exact heB) θ₀
      have hu : (unitDisk .real).supportTheta θ₀ = 1 := unitDisk_supportTheta .real θ₀
      rw [hu] at h; exact h
    have hnum : e'r.supportFn (Real.cos θ₀, Real.sin θ₀) ≤ 1 - (p₀.1 * Real.cos θ₀ + p₀.2 * Real.sin θ₀) := by
      rw [he'_sub (Real.cos θ₀, Real.sin θ₀)]; linarith only [hsup]
    exact (one_le_div (he'_pos θ₀)).2 hnum
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
  let es : ShapeEllipseU .real := dilateAroundU e p₀ hs_pos
  let esr : ShapeEllipse := es.toRealEllipse
  have hes_sup : ∀ θ : ℝ, esr.supportFn (Real.cos θ, Real.sin θ) =
      (p₀.1 * Real.cos θ + p₀.2 * Real.sin θ) + s * e'r.supportFn (Real.cos θ, Real.sin θ) := fun θ => by
    let sU : UltraTree.real.carrier := s
    let p0U : UltraTree.real.carrier × UltraTree.real.carrier := p₀
    have hdetS : sU * sU - 0 * 0 ≠ 0 := by
      have hsq : sU * sU - 0 * 0 = sU ^ 2 := by ring
      rw [hsq]; exact (sq_pos_of_pos hs_pos).ne'
    have h1 := affineMap_supportFn e sU 0 0 sU ((1 - sU) * p0U.1) ((1 - sU) * p0U.2) hdetS
      (Real.cos θ, Real.sin θ)
    change es.supportFn (Real.cos θ, Real.sin θ) = _
    dsimp only [es, dilateAroundU]; rw [h1]
    have h2 : (s * Real.cos θ + 0 * Real.sin θ, 0 * Real.cos θ + s * Real.sin θ) =
        (s * Real.cos θ, s * Real.sin θ) := by ext <;> ring
    change (1 - s) * p₀.1 * Real.cos θ + (1 - s) * p₀.2 * Real.sin θ +
      er.supportFn (s * Real.cos θ + 0 * Real.sin θ, 0 * Real.cos θ + s * Real.sin θ) = _
    rw [h2]
    have hscale : er.supportFn (s * Real.cos θ, s * Real.sin θ) = s * er.supportFn (Real.cos θ, Real.sin θ) := by
      simp only [ShapeEllipse.supportFn, ShapeEllipse.halfWidth]
      have hq : er.s11 * (s * Real.cos θ) ^ 2 + 2 * er.s12 * (s * Real.cos θ) * (s * Real.sin θ) +
          er.s22 * (s * Real.sin θ) ^ 2 =
          s ^ 2 * (er.s11 * Real.cos θ ^ 2 + 2 * er.s12 * Real.cos θ * Real.sin θ + er.s22 * Real.sin θ ^ 2) := by ring
      rw [hq, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs_pos.le]; ring
    rw [hscale, he'_sub (Real.cos θ, Real.sin θ)]; ring
  have hes_sub : es.toSet ⊆ unitDisk2DU .real := by
    rw [← unitDisk_toSet, subset_iff_supportTheta_le .real]
    intro θ
    let θR : ℝ := θ
    have hu : (unitDisk .real).supportTheta θ = 1 := unitDisk_supportTheta .real θ
    rw [hu]
    change esr.supportFn (Real.cos θR, Real.sin θR) ≤ 1
    rw [hes_sup θR]
    have hle := (le_div_iff₀ (he'_pos θR)).1 (hf_min θR)
    linarith only [hle]
  let u₀ : ℝ × ℝ := (Real.cos θ₀, Real.sin θ₀)
  have hu₀ : u₀.1 ^ 2 + u₀.2 ^ 2 = 1 := by dsimp [u₀]; linarith [Real.sin_sq_add_cos_sq θ₀]
  have hsup_eq1 : esr.supportFn u₀ = 1 := by
    dsimp only [u₀]; rw [hes_sup θ₀]; dsimp only [s, f]
    rw [div_mul_cancel₀ _ (he'_pos θ₀).ne']; ring
  set Q₀ : ℝ := esr.s11 * u₀.1 ^ 2 + 2 * esr.s12 * u₀.1 * u₀.2 + esr.s22 * u₀.2 ^ 2
  have hqf_pos : 0 < Q₀ := hqf_real_pos esr u₀ hu₀
  set hw₀ : ℝ := esr.halfWidth u₀
  have hhw₀_pos : 0 < hw₀ := Real.sqrt_pos.2 hqf_pos
  have hhw₀_sq : hw₀ ^ 2 = Q₀ := Real.sq_sqrt hqf_pos.le
  let q' : ℝ × ℝ := (esr.cx + (esr.s11 * u₀.1 + esr.s12 * u₀.2) / hw₀,
                      esr.cy + (esr.s12 * u₀.1 + esr.s22 * u₀.2) / hw₀)
  have hq'_mem : q' ∈ es.toSet := by
    have hle : esr.s22 * (q'.1 - esr.cx) ^ 2 - 2 * esr.s12 * (q'.1 - esr.cx) * (q'.2 - esr.cy) +
        esr.s11 * (q'.2 - esr.cy) ^ 2 ≤ esr.det := by
      dsimp only [q']; simp only [add_sub_cancel_left]
      have h1 : esr.s22 * ((esr.s11 * u₀.1 + esr.s12 * u₀.2) / hw₀) ^ 2 -
          2 * esr.s12 * ((esr.s11 * u₀.1 + esr.s12 * u₀.2) / hw₀) * ((esr.s12 * u₀.1 + esr.s22 * u₀.2) / hw₀) +
          esr.s11 * ((esr.s12 * u₀.1 + esr.s22 * u₀.2) / hw₀) ^ 2 =
          esr.det * Q₀ / hw₀ ^ 2 := by
        dsimp only [Q₀]; unfold ShapeEllipse.det; field_simp [hhw₀_pos.ne']; ring
      rw [h1, hhw₀_sq, mul_div_cancel_right₀ _ hqf_pos.ne']
    exact (BranchM1Closure.mem_toSet_iff_le_det es q').2 hle
  have hq'_dot : q'.1 * u₀.1 + q'.2 * u₀.2 = 1 := by
    have h1 : q'.1 * u₀.1 + q'.2 * u₀.2 = esr.cx * u₀.1 + esr.cy * u₀.2 + Q₀ / hw₀ := by
      dsimp only [q', Q₀]; field_simp [hhw₀_pos.ne']; ring
    rw [h1, ← hhw₀_sq, sq, mul_div_cancel_right₀ _ hhw₀_pos.ne']
    exact hsup_eq1
  have hq'_disk : q'.1 ^ 2 + q'.2 ^ 2 ≤ 1 := hes_sub hq'_mem
  have hq'_unit : q'.1 ^ 2 + q'.2 ^ 2 = 1 := by
    have hcs : (q'.1 * u₀.1 + q'.2 * u₀.2) ^ 2 ≤ (q'.1 ^ 2 + q'.2 ^ 2) * (u₀.1 ^ 2 + u₀.2 ^ 2) := by
      nlinarith only [sq_nonneg (q'.1 * u₀.2 - q'.2 * u₀.1)]
    rw [hq'_dot, hu₀, one_pow, mul_one] at hcs
    linarith only [hcs, hq'_disk]
  exact ⟨s, hs_ge1, q', hq'_unit, hes_sub, hq'_mem⟩

/-- Existence of the maximal expansion factor `s ≥ 1` (`t = s⁻¹ ∈ (0, 1]`) such that
`p₀ + s (e - p₀) ⊆ B²_T` and touches `∂B²_T` at an exact unit vector `q'`. -/
lemma exists_maximal_dilate_to_unitDisk : (T : UltraTree) → ∀ (e : ShapeEllipseU T)
    (p₀ : T.carrier × T.carrier),
    e.toSet ⊆ unitDisk2DU T →
    0 < originKappaU (translateU e (-p₀.1) (-p₀.2)) →
    ∃ (s : T.carrier) (hs : 1 ≤ s) (q' : T.carrier × T.carrier),
      q'.1 ^ 2 + q'.2 ^ 2 = 1 ∧
      (dilateAroundU e p₀ (lt_of_lt_of_le zero_lt_one hs)).toSet ⊆ unitDisk2DU T ∧
      q' ∈ (dilateAroundU e p₀ (lt_of_lt_of_le zero_lt_one hs)).toSet
  | .real, e, p₀, heB, hκ => exists_maximal_dilate_to_unitDisk_real e p₀ heB hκ
  | .ultra F U, e, p₀, heB, hκ => by
      classical
      obtain ⟨se, rfl⟩ := exists_mkEllipseU e
      obtain ⟨fp1, hp1⟩ := exists_mkU p₀.1
      obtain ⟨fp2, hp2⟩ := exists_mkU p₀.2
      have hp₀_eq : p₀ = (mkU (U := U) fp1, mkU (U := U) fp2) := Prod.ext hp1.symm hp2.symm
      rw [hp₀_eq] at hκ ⊢
      have hevB : ∀ᶠ n in (U : Filter ℕ), (se n).toSet ⊆ unitDisk2DU (F n) :=
        (toSet_subset_unitDisk_mkEllipseU_iff se).1 heB
      have hevκ : ∀ᶠ n in (U : Filter ℕ),
          0 < originKappaU (translateU (se n) (-(fp1 n)) (-(fp2 n))) := by
        have htr : translateU (mkEllipseU (U := U) se) (-(mkU (U := U) fp1)) (-(mkU (U := U) fp2)) =
            mkEllipseU (U := U) (fun n => translateU (se n) (-(fp1 n)) (-(fp2 n))) := by
          apply ShapeEllipseU.ext <;>
            simp [translateU, affineMap, mkEllipseU, mkU_zero, mkU_one, mkU_neg, mkU_add, mkU_mul, mkU_pow]
        rw [htr] at hκ
        have hok : originKappaU (mkEllipseU (U := U) (fun n => translateU (se n) (-(fp1 n)) (-(fp2 n)))) =
            mkU (U := U) (fun n => originKappaU (translateU (se n) (-(fp1 n)) (-(fp2 n)))) := by
          unfold originKappaU
          rw [det_mkEllipseU]
          simp only [mkEllipseU]
          rw [show (1 : (UltraTree.ultra F U).carrier) = mkU (U := U) (fun _ => 1) from (mkU_one (U := U)).symm,
              show (2 : (UltraTree.ultra F U).carrier) = mkU (U := U) (fun _ => 2) from mkU_ofNat 2]
          simp only [mkU_pow, mkU_mul, mkU_sub, mkU_add, mkU_div]
        rw [hok, show (0 : (UltraTree.ultra F U).carrier) = mkU (U := U) (fun _ => 0) from (mkU_zero (U := U)).symm, mkU_lt_iff] at hκ
        exact hκ
      let sn : ∀ n, (F n).carrier := fun n =>
        if hn : (se n).toSet ⊆ unitDisk2DU (F n) ∧
            0 < originKappaU (translateU (se n) (-(fp1 n)) (-(fp2 n))) then
          Classical.choose (exists_maximal_dilate_to_unitDisk (F n) (se n) (fp1 n, fp2 n) hn.1 hn.2)
        else 1
      have hsn_ge1 : ∀ n, 1 ≤ sn n := fun n => by
        dsimp only [sn]; split_ifs with hn
        · exact Classical.choose (Classical.choose_spec (exists_maximal_dilate_to_unitDisk (F n) (se n) (fp1 n, fp2 n) hn.1 hn.2))
        · exact le_rfl
      let qn : ∀ n, (F n).carrier × (F n).carrier := fun n =>
        if hn : (se n).toSet ⊆ unitDisk2DU (F n) ∧
            0 < originKappaU (translateU (se n) (-(fp1 n)) (-(fp2 n))) then
          Classical.choose (Classical.choose_spec (Classical.choose_spec
            (exists_maximal_dilate_to_unitDisk (F n) (se n) (fp1 n, fp2 n) hn.1 hn.2)))
        else (1, 0)
      have hs_ge1 : 1 ≤ mkU (U := U) sn := by
        rw [show (1 : (UltraTree.ultra F U).carrier) = mkU (U := U) (fun _ => 1) from (mkU_one (U := U)).symm, mkU_le_iff]
        exact Filter.Eventually.of_forall hsn_ge1
      have hdil_mk : dilateAroundU (mkEllipseU (U := U) se) (mkU (U := U) fp1, mkU (U := U) fp2)
          (lt_of_lt_of_le zero_lt_one hs_ge1) =
          mkEllipseU (U := U) (fun n => dilateAroundU (se n) (fp1 n, fp2 n)
            (lt_of_lt_of_le zero_lt_one (hsn_ge1 n))) := by
        apply ShapeEllipseU.ext <;>
          simp [dilateAroundU, affineMap, mkEllipseU, mkU_zero, mkU_one, mkU_sub, mkU_add, mkU_mul, mkU_pow]
      have hsn_eq : ∀ n (hn : (se n).toSet ⊆ unitDisk2DU (F n) ∧
          0 < originKappaU (translateU (se n) (-(fp1 n)) (-(fp2 n)))),
          sn n = Classical.choose (exists_maximal_dilate_to_unitDisk (F n) (se n) (fp1 n, fp2 n) hn.1 hn.2) :=
        fun n hn => by dsimp only [sn]; rw [dite_eq_left_of_eq_true (eq_true hn)]
      have hqn_eq : ∀ n (hn : (se n).toSet ⊆ unitDisk2DU (F n) ∧
          0 < originKappaU (translateU (se n) (-(fp1 n)) (-(fp2 n)))),
          qn n = Classical.choose (Classical.choose_spec (Classical.choose_spec
            (exists_maximal_dilate_to_unitDisk (F n) (se n) (fp1 n, fp2 n) hn.1 hn.2))) :=
        fun n hn => by dsimp only [qn]; rw [dite_eq_left_of_eq_true (eq_true hn)]
      refine ⟨mkU (U := U) sn, hs_ge1, (mkU (U := U) (fun n => (qn n).1), mkU (U := U) (fun n => (qn n).2)), ?_, ?_, ?_⟩
      · rw [mkU_pow, mkU_pow, mkU_add, show (1 : (UltraTree.ultra F U).carrier) = mkU (U := U) (fun _ => 1) from (mkU_one (U := U)).symm, mkU_eq_iff]
        exact (hevB.and hevκ).mono fun n hn => by
          rw [hqn_eq n hn]
          exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
            (exists_maximal_dilate_to_unitDisk (F n) (se n) (fp1 n, fp2 n) hn.1 hn.2)))).1
      · rw [hdil_mk, toSet_subset_unitDisk_mkEllipseU_iff]
        exact (hevB.and hevκ).mono fun n hn => by
          have hspec := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
            (exists_maximal_dilate_to_unitDisk (F n) (se n) (fp1 n, fp2 n) hn.1 hn.2)))).2.1
          simpa [hsn_eq n hn] using hspec
      · rw [hdil_mk, mem_toSet_mkEllipseU_iff]
        exact (hevB.and hevκ).mono fun n hn => by
          have hspec := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
            (exists_maximal_dilate_to_unitDisk (F n) (se n) (fp1 n, fp2 n) hn.1 hn.2)))).2.2
          simpa [hsn_eq n hn, hqn_eq n hn] using hspec

/-- Exact sum-of-two-squares bound at the north pole:
if `E ⊆ B²_T` touches `(0, 1) ∈ E`, then `w_y = √E.s22`, `R₀ = E.det / w_y³ ≤ 1`,
`E.cx² ≤ w_y (1 - R₀) (1 - w_y)`, and for every `p₀ ∈ int(E)` (`p₀.1² + p₀.2² < 1`),
`w_y * originKappaU (translateU E (-p₀.1) (-p₀.2)) ≤ 1 - (p₀.1² + p₀.2²)`. -/
lemma north_tangent_kappa_bound {T : UltraTree} (E : ShapeEllipseU T)
    (hEB : E.toSet ⊆ unitDisk2DU T) (hN : (0, 1) ∈ E.toSet)
    (p₀ : T.carrier × T.carrier) (_hκ : 0 < originKappaU (translateU E (-p₀.1) (-p₀.2))) :
    let w := sqrtU T E.s22
    let R₀ := E.det / w ^ 3
    E.cy = 1 - w ∧ E.s12 = -w * E.cx ∧
    0 < R₀ ∧ R₀ ≤ 1 ∧
    E.cx ^ 2 ≤ w * (1 - R₀) * (1 - w) ∧
    w * originKappaU (translateU E (-p₀.1) (-p₀.2)) ≤ 1 - (p₀.1 ^ 2 + p₀.2 ^ 2) := by
  dsimp only
  set w := sqrtU T E.s22
  have hw_pos : 0 < w := sqrtU_pos T E.s22_pos
  have hw_sq : w ^ 2 = E.s22 := sqrtU_sq T E.s22_pos.le
  -- From `(0, 1) ∈ E ⊆ B²`, `E.supportFn (0, 1) = 1`, hence `E.cy + w = 1`!
  have hsupN_ge : 1 ≤ E.supportFn (0, 1) := by simpa using dot_le_supportFn T E hN (0, 1)
  have hsupN_le : E.supportFn (0, 1) ≤ 1 := by
    have h := (subset_iff_supportFn_le T E (unitDisk T)).1 (by rw [unitDisk_toSet]; exact hEB) (0, 1)
    simpa [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one] using h
  have hsupN_eq : E.cy + w = 1 := by
    have : E.supportFn (0, 1) = E.cy + w := by simp [supportFn, halfWidth, quadForm, w]
    linarith only [hsupN_ge, hsupN_le, this]
  have hcy_eq : E.cy = 1 - w := by linarith only [hsupN_eq]
  -- Plug `(0, 1) ∈ E` into the ellipse inequality: `s22 cx² + 2 s12 cx w + s11 w² ≤ det`,
  -- i.e. `(w cx + s12)² ≤ 0`, forcing `E.s12 = -w * E.cx`!
  have hs12_eq : E.s12 = -w * E.cx := by
    rw [BranchM1Closure.mem_toSet_iff_le_det] at hN
    have h1 : 1 - E.cy = w := by linarith only [hcy_eq]
    rw [h1] at hN
    have hid : E.s22 * (0 - E.cx) ^ 2 - 2 * E.s12 * (0 - E.cx) * w + E.s11 * w ^ 2 - E.det =
        (w * E.cx + E.s12) ^ 2 := by
      unfold ShapeEllipseU.det; rw [← hw_sq]; ring
    have hsq0 : (w * E.cx + E.s12) ^ 2 ≤ 0 := by linarith only [hN, hid]
    have h0 := sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))
    linarith only [h0]
  -- Also `w ≤ 1` since `E.supportFn (0, -1) ≤ 1` gives `-E.cy + w ≤ 1`, i.e., `2 w - 1 ≤ 1`.
  have hw_le1 : w ≤ 1 := by
    have h := (subset_iff_supportFn_le T E (unitDisk T)).1 (by rw [unitDisk_toSet]; exact hEB) (0, -1)
    have h1 : -E.cy + w ≤ 1 := by simpa [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one, w] using h
    linarith only [h1, hcy_eq]
  -- Dual quartic `E.dualQuartic t = t² (A₂ + A₃ t + A₄ t²) ≥ 0` gives `A₂ ≥ 0` (`R₀ ≤ 1`) and `A₃² ≤ 4 A₂ A₄`!
  set R₀ := E.det / w ^ 3
  have hR₀_pos : 0 < R₀ := div_pos E.det_pos (pow_pos hw_pos 3)
  have hs11_eq : E.s11 = R₀ * w + E.cx ^ 2 := by
    have hdet_eq : E.det = R₀ * w ^ 3 := by dsimp [R₀]; field_simp [hw_pos.ne']
    have hdef : E.det = E.s11 * E.s22 - E.s12 ^ 2 := rfl
    rw [← hw_sq, hs12_eq] at hdef
    have h1 : E.s11 * w ^ 2 = (R₀ * w + E.cx ^ 2) * w ^ 2 := by nlinarith only [hdet_eq, hdef]
    exact mul_right_cancel₀ (sq_pos_of_pos hw_pos).ne' h1
  have hA0 : E.dualCoeff0 = 0 := by unfold ShapeEllipseU.dualCoeff0; rw [hcy_eq, ← hw_sq]; ring
  have hA1 : E.dualCoeff1 = 0 := by unfold ShapeEllipseU.dualCoeff1; rw [hcy_eq, hs12_eq]; ring
  have hA2 : E.dualCoeff2 = 4 * w * (1 - R₀) := by
    unfold ShapeEllipseU.dualCoeff2; rw [hcy_eq, hs11_eq, ← hw_sq]; ring
  have hA3 : E.dualCoeff3 = -8 * E.cx := by
    unfold ShapeEllipseU.dualCoeff3; rw [hcy_eq, hs12_eq]; ring
  have hA4 : E.dualCoeff4 = 4 * (1 - w) := by
    unfold ShapeEllipseU.dualCoeff4; rw [hcy_eq, ← hw_sq]; ring
  have hquad_nn : ∀ t : T.carrier, 0 ≤ 4 * w * (1 - R₀) - 8 * E.cx * t + 4 * (1 - w) * t ^ 2 := by
    intro t
    by_cases ht : t = 0
    · -- Take `t → 0` via `t = 1`? Better: if `4 * w * (1 - R₀) < 0`, pick tiny `t₀ > 0` so `A₂ + A₃ t₀ + A₄ t₀² < 0`!
      subst ht; simp only [mul_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      by_contra hlt; push Not at hlt
      set M := 8 * |E.cx| + 4 * (1 - w) + 1
      have hM_pos : 0 < M := by dsimp [M]; linarith only [abs_nonneg E.cx, hw_le1]
      set t₀ := min (1 : T.carrier) (-(4 * w * (1 - R₀)) / (2 * M))
      have ht₀_pos : 0 < t₀ := lt_min zero_lt_one (div_pos (by linarith only [hlt]) (by positivity))
      have hdq := (dualQuartic_part1_ultra T E hEB t₀).2.1
      rw [dualQuartic_eq_poly_ultra, hA0, hA1, hA2, hA3, hA4] at hdq
      have hfac : 0 + 0 * t₀ + 4 * w * (1 - R₀) * t₀ ^ 2 + (-8 * E.cx) * t₀ ^ 3 + 4 * (1 - w) * t₀ ^ 4 =
          t₀ ^ 2 * (4 * w * (1 - R₀) - 8 * E.cx * t₀ + 4 * (1 - w) * t₀ ^ 2) := by ring
      rw [hfac] at hdq
      have hpos_q : 0 ≤ 4 * w * (1 - R₀) - 8 * E.cx * t₀ + 4 * (1 - w) * t₀ ^ 2 :=
        nonneg_of_mul_nonneg_right hdq (sq_pos_of_pos ht₀_pos)
      have ht₀_le1 : t₀ ≤ 1 := min_le_left _ _
      have ht₀_le2 : t₀ ≤ -(4 * w * (1 - R₀)) / (2 * M) := min_le_right _ _
      have h1 : -8 * E.cx * t₀ ≤ 8 * |E.cx| * t₀ := by
        nlinarith only [neg_le_abs E.cx, ht₀_pos]
      have h2 : 4 * (1 - w) * t₀ ^ 2 ≤ 4 * (1 - w) * t₀ := by
        have ht2 : t₀ ^ 2 ≤ t₀ := by nlinarith only [ht₀_pos, ht₀_le1]
        nlinarith only [hw_le1, ht2]
      have h3 : M * t₀ ≤ -(4 * w * (1 - R₀)) / 2 := by
        have := mul_le_mul_of_nonneg_left ht₀_le2 hM_pos.le
        have heq : M * (-(4 * w * (1 - R₀)) / (2 * M)) = -(4 * w * (1 - R₀)) / 2 := by
          field_simp [hM_pos.ne']
        linarith only [this, heq]
      dsimp only [M] at h3
      linarith only [hpos_q, h1, h2, h3, ht₀_pos, hlt]
    · have hdq := (dualQuartic_part1_ultra T E hEB t).2.1
      rw [dualQuartic_eq_poly_ultra, hA0, hA1, hA2, hA3, hA4] at hdq
      have hfac : 0 + 0 * t + 4 * w * (1 - R₀) * t ^ 2 + (-8 * E.cx) * t ^ 3 + 4 * (1 - w) * t ^ 4 =
          t ^ 2 * (4 * w * (1 - R₀) - 8 * E.cx * t + 4 * (1 - w) * t ^ 2) := by ring
      rw [hfac] at hdq
      exact nonneg_of_mul_nonneg_right hdq (sq_pos_of_ne_zero ht)
  have hR₀_le1 : R₀ ≤ 1 := by
    have h0 := hquad_nn 0
    simp only [mul_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at h0
    nlinarith only [h0, hw_pos]
  have hcx_sq : E.cx ^ 2 ≤ w * (1 - R₀) * (1 - w) := by
    by_cases hw1 : w = 1
    · have h0 := hquad_nn (E.cx)
      rw [hw1] at h0 ⊢
      have h1 : 4 * 1 * (1 - R₀) - 8 * E.cx * E.cx + 4 * (1 - 1) * E.cx ^ 2 =
          4 * (1 - R₀) - 8 * E.cx ^ 2 := by ring
      -- For arbitrary `t`, `4 * (1 - R₀) - 8 * E.cx * t ≥ 0` forces `E.cx = 0`!
      have hcx0 : E.cx = 0 := by
        by_contra hne
        have ht := hquad_nn ((4 * (1 - R₀) + 1) / (8 * E.cx))
        rw [hw1] at ht
        have hcalc : 4 * 1 * (1 - R₀) - 8 * E.cx * ((4 * (1 - R₀) + 1) / (8 * E.cx)) +
            4 * (1 - 1) * ((4 * (1 - R₀) + 1) / (8 * E.cx)) ^ 2 = -1 := by
          field_simp [hne]; ring
        linarith only [ht, hcalc]
      rw [hcx0]; simp
    · have hw_lt1 : 0 < 1 - w := lt_of_le_of_ne (sub_nonneg.2 hw_le1) (fun h => hw1 (by linarith))
      have ht := hquad_nn (E.cx / (1 - w))
      have hcalc : 4 * w * (1 - R₀) - 8 * E.cx * (E.cx / (1 - w)) +
          4 * (1 - w) * (E.cx / (1 - w)) ^ 2 =
          4 * (w * (1 - R₀) * (1 - w) - E.cx ^ 2) / (1 - w) := by
        field_simp [hw_lt1.ne']; ring
      rw [hcalc] at ht
      have hnum : 0 ≤ 4 * (w * (1 - R₀) * (1 - w) - E.cx ^ 2) :=
        (div_nonneg_iff.1 ht).resolve_right (fun h => by linarith only [h.2, hw_lt1]) |>.1
      linarith only [hnum]
  refine ⟨hcy_eq, hs12_eq, hR₀_pos, hR₀_le1, hcx_sq, ?_⟩
  -- Exact sum-of-two-squares identity for `1 - ‖p₀‖² - w * κ(E - p₀) ≥ 0`!
  set s := 1 - p₀.2
  set x₀ := p₀.1
  have hdet_eq : E.det = R₀ * w ^ 3 := by dsimp [R₀]; field_simp [hw_pos.ne']
  have hκ_eq : w * originKappaU (translateU E (-p₀.1) (-p₀.2)) =
      2 * s - s ^ 2 / w - (w * x₀ - E.cx * s) ^ 2 / (R₀ * w ^ 2) := by
    simp only [originKappaU, translateU, affineMap, det]
    have hdet_tr :
        (E.s11 * 1 ^ 2 + 2 * E.s12 * 1 * 0 + E.s22 * 0 ^ 2) *
          (E.s11 * 0 ^ 2 + 2 * E.s12 * 0 * 1 + E.s22 * 1 ^ 2) -
        (E.s11 * 1 * 0 + E.s12 * (1 * 1 + 0 * 0) + E.s22 * 0 * 1) ^ 2 = R₀ * w ^ 3 := by
      have : E.s11 * E.s22 - E.s12 ^ 2 = E.det := rfl
      linear_combination this + hdet_eq
    have hnum_tr :
        (E.s11 * 0 ^ 2 + 2 * E.s12 * 0 * 1 + E.s22 * 1 ^ 2) * (1 * E.cx + 0 * E.cy + -p₀.1) ^ 2 -
        2 * (E.s11 * 1 * 0 + E.s12 * (1 * 1 + 0 * 0) + E.s22 * 0 * 1) *
          (1 * E.cx + 0 * E.cy + -p₀.1) * (0 * E.cx + 1 * E.cy + -p₀.2) +
        (E.s11 * 1 ^ 2 + 2 * E.s12 * 1 * 0 + E.s22 * 0 ^ 2) * (0 * E.cx + 1 * E.cy + -p₀.2) ^ 2 =
        (w * x₀ - E.cx * s) ^ 2 + R₀ * w * (w - s) ^ 2 := by
      have hp2 : p₀.2 = 1 - s := by dsimp [s]; ring
      rw [← hw_sq, hcy_eq, hs12_eq, hs11_eq, hp2]
      dsimp only [x₀]; ring
    rw [hdet_tr, hnum_tr]
    field_simp [hR₀_pos.ne', hw_pos.ne']; ring
  have h1mp : 1 - (p₀.1 ^ 2 + p₀.2 ^ 2) = 2 * s - s ^ 2 - x₀ ^ 2 := by
    dsimp [s, x₀]; ring
  rw [hκ_eq, h1mp]
  -- Goal: `2 * s - s²/w - (w x₀ - cx s)² / (R₀ w²) ≤ 2 * s - s² - x₀²`
  -- Multiply by `R₀ * w² > 0`!
  have hden_pos : 0 < R₀ * w ^ 2 := mul_pos hR₀_pos (sq_pos_of_pos hw_pos)
  suffices hdiff : 0 ≤ (1 - R₀) * w ^ 2 * x₀ ^ 2 - 2 * w * E.cx * x₀ * s +
      (E.cx ^ 2 + R₀ * w * (1 - w)) * s ^ 2 by
    have hid : ((2 * s - s ^ 2 - x₀ ^ 2) - (2 * s - s ^ 2 / w - (w * x₀ - E.cx * s) ^ 2 / (R₀ * w ^ 2))) *
        (R₀ * w ^ 2) =
        (1 - R₀) * w ^ 2 * x₀ ^ 2 - 2 * w * E.cx * x₀ * s +
          (E.cx ^ 2 + R₀ * w * (1 - w)) * s ^ 2 := by
      field_simp [hR₀_pos.ne', hw_pos.ne']; ring
    have hnn := nonneg_of_mul_nonneg_left (by rw [hid]; exact hdiff) hden_pos
    linarith only [hnn]
  by_cases hR1 : R₀ = 1
  · have hcx0 : E.cx = 0 := by
      rw [hR1, sub_self, mul_zero, zero_mul] at hcx_sq
      exact sq_eq_zero_iff.1 (le_antisymm hcx_sq (sq_nonneg _))
    rw [hR1, hcx0]; simp only [sub_self, zero_mul, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_add, one_mul]
    exact mul_nonneg (mul_nonneg hw_pos.le (sub_nonneg.2 hw_le1)) (sq_nonneg s)
  · have h1mR : 0 < 1 - R₀ := lt_of_le_of_ne (sub_nonneg.2 hR₀_le1) (fun h => hR1 (by linarith))
    have hmul_id : (1 - R₀) * ((1 - R₀) * w ^ 2 * x₀ ^ 2 - 2 * w * E.cx * x₀ * s +
        (E.cx ^ 2 + R₀ * w * (1 - w)) * s ^ 2) =
        ((1 - R₀) * w * x₀ - E.cx * s) ^ 2 + R₀ * (w * (1 - R₀) * (1 - w) - E.cx ^ 2) * s ^ 2 := by
      ring
    have hnn : 0 ≤ (1 - R₀) * ((1 - R₀) * w ^ 2 * x₀ ^ 2 - 2 * w * E.cx * x₀ * s +
        (E.cx ^ 2 + R₀ * w * (1 - w)) * s ^ 2) := by
      rw [hmul_id]
      exact add_nonneg (sq_nonneg _)
        (mul_nonneg (mul_nonneg hR₀_pos.le (sub_nonneg.2 hcx_sq)) (sq_nonneg s))
    exact nonneg_of_mul_nonneg_right hnn h1mR

/-- **Lemma 5.6 (`lem:proj_contract(2)`, Single-Pair Exact Polar Contraction Characterization):**
If `E' ⊆ B²_T` has infinitesimal area and `HasPolarRatioGt E' (unitDisk T) (1 - ε)` with
`IsInfinitesimal ε`, then there exists a rotation angle `θ` such that `E_rot := E'.rotate θ`
has north-pole contact scale `a := √E_rot.s22 > 0` satisfying all five exact estimates:
1. `IsInfinitesimal a` and `IsInfinitesimal (a³ / (E'.area / π)² - 1)`;
2. `IsInfinitesimal (E_rot.s11 / a - 1)`;
3. `IsLittleO E_rot.s12 (a * √a)`;
4. `IsLittleO E_rot.cx (√a)`;
5. `0 ≤ 1 - (E_rot.cy + a)` and `IsLittleO (1 - (E_rot.cy + a)) a`. -/
theorem lem_5_6_proj_contract {T : UltraTree} (E' : ShapeEllipseU T)
    (hEB : E'.toSet ⊆ unitDisk2DU T)
    (hA_inf : IsInfinitesimal E'.area)
    {ε : T.carrier} (hε_inf : IsInfinitesimal ε)
    (hpol : HasPolarRatioGt E' (unitDisk T) (1 - ε)) :
    ∃ θ : T.carrier,
      let E_rot := E'.rotate θ
      let a := sqrtU T E_rot.s22
      0 < a ∧ IsInfinitesimal a ∧
      IsInfinitesimal (a ^ 3 / (E'.area / piU T) ^ 2 - 1) ∧
      IsInfinitesimal (E_rot.s11 / a - 1) ∧
      IsLittleO E_rot.s12 (a * sqrtU T a) ∧
      IsLittleO E_rot.cx (sqrtU T a) ∧
      0 ≤ 1 - (E_rot.cy + a) ∧
      IsLittleO (1 - (E_rot.cy + a)) a := by
  obtain ⟨p₀, hκE, hκB, hratio⟩ := hpol
  obtain ⟨s, hs_ge1, q', hq'_unit, hEs_sub, hq'_mem⟩ :=
    exists_maximal_dilate_to_unitDisk T E' p₀ hEB hκE
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
  set t := s⁻¹
  have ht_pos : 0 < t := inv_pos.2 hs_pos
  have ht_le1 : t ≤ 1 := inv_le_one_of_one_le₀ hs_ge1
  -- Find rotation angle `θ` sending `q' ↦ (0, 1)` (i.e. `(-q'.2, q'.1) = (cos θ, sin θ)`?
  -- Check: `rotate θ` sends `(x, y) ↦ (c x - s y, s x + c y)`. We want `c q'.1 - s q'.2 = 0` and
  -- `s q'.1 + c q'.2 = 1`, which holds for `(c, s) = (q'.2, q'.1)`!)
  obtain ⟨θ, _, hcosθ, hsinθ⟩ := BranchM1Closure.exists_angle_of_unit T (q'.2, q'.1)
    (by dsimp only; linarith only [hq'_unit])
  refine ⟨θ, ?_⟩
  dsimp only
  let E_rot := E'.rotate θ
  let p_rot : T.carrier × T.carrier :=
    (cosU T θ * p₀.1 - sinU T θ * p₀.2, sinU T θ * p₀.1 + cosU T θ * p₀.2)
  let Et_rot := (dilateAroundU E' p₀ hs_pos).rotate θ
  -- Rotate preserves `unitDisk2DU T`, membership of `q' ↦ (0, 1)`, area, and `originKappaU`!
  have hEt_sub : Et_rot.toSet ⊆ unitDisk2DU T := by
    intro z hz
    have hcs := cosU_sq_add_sinU_sq T θ
    let z0 : T.carrier × T.carrier :=
      (cosU T θ * z.1 + sinU T θ * z.2, -sinU T θ * z.1 + cosU T θ * z.2)
    have hz_eq : (cosU T θ * z0.1 + -sinU T θ * z0.2 + 0,
        sinU T θ * z0.1 + cosU T θ * z0.2 + 0) = z := by
      dsimp only [z0]
      ext
      · dsimp only
        have h1 : cosU T θ * (cosU T θ * z.1 + sinU T θ * z.2) +
            -sinU T θ * (-sinU T θ * z.1 + cosU T θ * z.2) + 0 =
            (cosU T θ ^ 2 + sinU T θ ^ 2) * z.1 := by ring
        rw [h1, hcs, one_mul]
      · dsimp only
        have h2 : sinU T θ * (cosU T θ * z.1 + sinU T θ * z.2) +
            cosU T θ * (-sinU T θ * z.1 + cosU T θ * z.2) + 0 =
            (cosU T θ ^ 2 + sinU T θ ^ 2) * z.2 := by ring
        rw [h2, hcs, one_mul]
    have hz0_mem : z0 ∈ (dilateAroundU E' p₀ hs_pos).toSet := by
      rw [← hz_eq] at hz
      exact (BranchM1Closure.affineMap_mem_toSet_iff _ _ _ _ _ _ _ _ z0).1 hz
    have hdisk := hEs_sub hz0_mem
    simp only [unitDisk2DU, Set.mem_ofPred_eq] at hdisk ⊢
    have hsq : z0.1 ^ 2 + z0.2 ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by dsimp [z0]; nlinarith only [hcs]
    linarith only [hdisk, hsq]
  have hdetθ : cosU T θ * cosU T θ - -sinU T θ * sinU T θ ≠ 0 := by
    have hc := cosU_sq_add_sinU_sq T θ
    have hid : cosU T θ * cosU T θ - -sinU T θ * sinU T θ = cosU T θ ^ 2 + sinU T θ ^ 2 := by ring
    rw [hid, hc]; exact one_ne_zero
  have hEt_north : (0, 1) ∈ Et_rot.toSet := by
    have h1 := (BranchM1Closure.affineMap_mem_toSet_iff (dilateAroundU E' p₀ hs_pos)
      (cosU T θ) (-sinU T θ) (sinU T θ) (cosU T θ) 0 0 hdetθ q').2 hq'_mem
    have hpt : (cosU T θ * q'.1 + -sinU T θ * q'.2 + 0,
        sinU T θ * q'.1 + cosU T θ * q'.2 + 0) = (0, 1) := by
      rw [hcosθ, hsinθ]; ext <;> dsimp only <;> linarith only [hq'_unit]
    rwa [hpt] at h1
  have hκ_eq_rot : originKappaU (translateU Et_rot (-p_rot.1) (-p_rot.2)) =
      originKappaU (translateU E' (-p₀.1) (-p₀.2)) := by
    have h1 := originKappaU_affineMap_translate (dilateAroundU E' p₀ hs_pos)
      (cosU T θ) (-sinU T θ) (sinU T θ) (cosU T θ) 0 0 (by
        have hc := cosU_sq_add_sinU_sq T θ
        have : cosU T θ * cosU T θ - -sinU T θ * sinU T θ = 1 := by linarith
        rw [this]; exact one_ne_zero) p₀
    have hp_eq1 : cosU T θ * p₀.1 + -sinU T θ * p₀.2 + 0 = p_rot.1 := by dsimp [p_rot]; ring
    have hp_eq2 : sinU T θ * p₀.1 + cosU T θ * p₀.2 + 0 = p_rot.2 := by dsimp [p_rot]; ring
    dsimp only at h1; rw [hp_eq1, hp_eq2] at h1
    exact h1.trans (dilateAroundU_originKappaU E' p₀ hs_pos)
  have hκ_rot_pos : 0 < originKappaU (translateU Et_rot (-p_rot.1) (-p_rot.2)) := by
    rwa [hκ_eq_rot]
  -- Apply `north_tangent_kappa_bound` to `Et_rot`!
  obtain ⟨hEt_cy, hEt_s12, hR₀_pos, hR₀_le1, hEt_cx_sq, hκ_bnd⟩ :=
    north_tangent_kappa_bound Et_rot hEt_sub hEt_north p_rot hκ_rot_pos
  set w := sqrtU T Et_rot.s22
  have hw_pos : 0 < w := sqrtU_pos T Et_rot.s22_pos
  have hw_sq : w ^ 2 = Et_rot.s22 := sqrtU_sq T Et_rot.s22_pos.le
  set R₀ := Et_rot.det / w ^ 3
  -- Relate `E_rot` and `Et_rot`: `Et_rot = dilateAroundU E_rot p_rot hs_pos`!
  have hEt_rel : Et_rot = dilateAroundU E_rot p_rot hs_pos := by
    apply ShapeEllipseU.ext <;>
      (simp only [Et_rot, E_rot, dilateAroundU, rotate, affineMap, p_rot]; ring)
  have ha_eq : sqrtU T E_rot.s22 = t * w := by
    have hs22 : Et_rot.s22 = s ^ 2 * E_rot.s22 := by
      rw [hEt_rel]; simp only [dilateAroundU, affineMap]; ring
    have hw_eq : w = s * sqrtU T E_rot.s22 := by
      dsimp only [w]; rw [hs22, sqrtU_mul T (sq_nonneg s), sqrtU_sq_eq_abs, abs_of_pos hs_pos]
    rw [hw_eq]; dsimp [t]; field_simp [hs_pos.ne']
  have hE_area_eq : E_rot.area = E'.area := by
    dsimp only [E_rot, rotate]; rw [affineMap_area]
    have hc := cosU_sq_add_sinU_sq T θ
    rw [show cosU T θ * cosU T θ - -sinU T θ * sinU T θ = 1 by linarith, abs_one, one_mul]
  have hEt_area_eq : Et_rot.area = s ^ 2 * E'.area := by
    rw [hEt_rel, dilateAroundU_area, hE_area_eq]
  -- Now compare the polar areas from `hratio`!
  -- `((polarDualU (B² - p₀)).area / (polarDualU (E' - p₀)).area)² = (κ(E' - p₀) / (1 - ‖p₀‖²))³ * (E'.area / π)²`
  -- `= t⁴ * (w * κ(Et_rot - p_rot) / (1 - ‖p_rot‖²))³ * R₀ ≤ t⁴ * R₀`!
  have hp_norm_eq : p_rot.1 ^ 2 + p_rot.2 ^ 2 = p₀.1 ^ 2 + p₀.2 ^ 2 := by
    have hcs := cosU_sq_add_sinU_sq T θ
    dsimp only [p_rot]; nlinarith only [hcs]
  have hκB_eq : originKappaU (translateU (unitDisk T) (-p₀.1) (-p₀.2)) = 1 - (p₀.1 ^ 2 + p₀.2 ^ 2) := by
    simp [originKappaU, translateU, affineMap, unitDisk, det]
  have h1mp_pos : 0 < 1 - (p_rot.1 ^ 2 + p_rot.2 ^ 2) := by
    rw [hp_norm_eq, ← hκB_eq]; exact hκB
  have hA_pol_E := polarDualU_area_sq (translateU E' (-p₀.1) (-p₀.2)) hκE
  have hA_pol_B := polarDualU_area_sq (translateU (unitDisk T) (-p₀.1) (-p₀.2)) hκB
  rw [translateU_area] at hA_pol_E hA_pol_B
  have hB_area : (unitDisk T).area = piU T := by simp [unitDisk, area, det, sqrtU_one]
  rw [hB_area, hκB_eq, ← hp_norm_eq] at hA_pol_B
  have hE_area_sq : (E'.area / piU T) ^ 2 = t ^ 4 * R₀ * w ^ 3 := by
    have h1 : Et_rot.area = piU T * sqrtU T Et_rot.det := rfl
    have h2 : (Et_rot.area / piU T) ^ 2 = Et_rot.det := by
      rw [h1, mul_div_cancel_left₀ _ (piU_pos T).ne', sqrtU_sq T Et_rot.det_pos.le]
    have h3 : Et_rot.det = R₀ * w ^ 3 := by dsimp [R₀]; field_simp [hw_pos.ne']
    rw [hEt_area_eq] at h2
    dsimp only [t]; field_simp [hs_pos.ne', (piU_pos T).ne'] at h2 ⊢
    nlinarith only [h2, h3]
  -- Core inequality: `(1 - ε)² < t⁴ * R₀`!
  have h1me_pos : 0 < 1 - ε := by
    have h := abs_le.1 (hε_inf (1 / 2) (by norm_num))
    have h2 : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
      rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h2] at h; linarith only [h.2]
  have ht4R_gt : (1 - ε) ^ 2 < t ^ 4 * R₀ := by
    have hsq_lt : (1 - ε) ^ 2 * (polarDualU (translateU E' (-p₀.1) (-p₀.2)) hκE).area ^ 2 <
        (polarDualU (translateU (unitDisk T) (-p₀.1) (-p₀.2)) hκB).area ^ 2 := by
      have hnn := mul_nonneg h1me_pos.le (area_pos (polarDualU (translateU E' (-p₀.1) (-p₀.2)) hκE)).le
      nlinarith only [hratio, hnn, area_pos (polarDualU (translateU (unitDisk T) (-p₀.1) (-p₀.2)) hκB)]
    -- Multiply by `(1 - ‖p_rot‖²)³ * piU T ^ 2` and substitute `hA_pol_B`, `hA_pol_E`!
    have hratio_sq : (polarDualU (translateU (unitDisk T) (-p₀.1) (-p₀.2)) hκB).area ^ 2 /
        (polarDualU (translateU E' (-p₀.1) (-p₀.2)) hκE).area ^ 2 =
        (originKappaU (translateU Et_rot (-p_rot.1) (-p_rot.2)) / (1 - (p_rot.1 ^ 2 + p_rot.2 ^ 2))) ^ 3 *
          (E'.area / piU T) ^ 2 := by
      rw [hκ_eq_rot]
      have hposE := (area_pos (polarDualU (translateU E' (-p₀.1) (-p₀.2)) hκE)).ne'
      have hpi := (piU_pos T).ne'
      have h1 : (polarDualU (translateU (unitDisk T) (-p₀.1) (-p₀.2)) hκB).area ^ 2 *
          ((1 - (p_rot.1 ^ 2 + p_rot.2 ^ 2)) ^ 3 * piU T ^ 2) =
          (polarDualU (translateU E' (-p₀.1) (-p₀.2)) hκE).area ^ 2 *
            (originKappaU (translateU E' (-p₀.1) (-p₀.2)) ^ 3 * E'.area ^ 2) :=
        hA_pol_B.trans hA_pol_E.symm
      field_simp [hposE, h1mp_pos.ne', hpi]
      linear_combination h1
    have hlt1 : (1 - ε) ^ 2 <
        (originKappaU (translateU Et_rot (-p_rot.1) (-p_rot.2)) / (1 - (p_rot.1 ^ 2 + p_rot.2 ^ 2))) ^ 3 *
          (E'.area / piU T) ^ 2 := by
      rw [← hratio_sq, lt_div_iff₀ (sq_pos_of_pos (area_pos _))]
      exact hsq_lt
    rw [hE_area_sq] at hlt1
    have hrew : (originKappaU (translateU Et_rot (-p_rot.1) (-p_rot.2)) / (1 - (p_rot.1 ^ 2 + p_rot.2 ^ 2))) ^ 3 *
        (t ^ 4 * R₀ * w ^ 3) =
        (w * originKappaU (translateU Et_rot (-p_rot.1) (-p_rot.2)) / (1 - (p_rot.1 ^ 2 + p_rot.2 ^ 2))) ^ 3 *
          (t ^ 4 * R₀) := by ring
    rw [hrew] at hlt1
    have hq_le1 : w * originKappaU (translateU Et_rot (-p_rot.1) (-p_rot.2)) / (1 - (p_rot.1 ^ 2 + p_rot.2 ^ 2)) ≤ 1 :=
      (div_le_one h1mp_pos).2 hκ_bnd
    have hq_nn : 0 ≤ w * originKappaU (translateU Et_rot (-p_rot.1) (-p_rot.2)) / (1 - (p_rot.1 ^ 2 + p_rot.2 ^ 2)) :=
      div_nonneg (mul_nonneg hw_pos.le hκ_rot_pos.le) h1mp_pos.le
    have hq3_le1 : (w * originKappaU (translateU Et_rot (-p_rot.1) (-p_rot.2)) / (1 - (p_rot.1 ^ 2 + p_rot.2 ^ 2))) ^ 3 ≤ 1 := by
      calc _ ≤ 1 ^ 3 := pow_le_pow_left₀ hq_nn hq_le1 3
        _ = 1 := one_pow 3
    have hstep := mul_le_mul_of_nonneg_right hq3_le1 (mul_nonneg (pow_nonneg ht_pos.le 4) hR₀_pos.le)
    linarith only [hlt1, hstep]
  -- Deduce `1 - t ∈ m_T` and `1 - R₀ ∈ m_T`!
  have h1m_eps2 : IsInfinitesimal (1 - (1 - ε) ^ 2) := by
    have hid : 1 - (1 - ε) ^ 2 = ε * (2 - ε) := by ring
    rw [hid]
    have h2fin : IsFinite (2 : T.carrier) := by simpa [map_ofNat] using isFinite_ofReal T 2
    have hfin : IsFinite (2 - ε) := h2fin.sub hε_inf.isFinite
    exact hε_inf.mul_finite hfin
  have h1mt_inf : IsInfinitesimal (1 - t) := by
    have ht_le_t4 : t ^ 4 ≤ t := by
      have h1 : t ^ 2 ≤ t := by nlinarith only [ht_pos, ht_le1]
      have h2 : t ^ 3 ≤ t := by nlinarith only [ht_pos, ht_le1, h1]
      nlinarith only [ht_pos, ht_le1, h2]
    have ht_gt : (1 - ε) ^ 2 < t := by
      have : t ^ 4 * R₀ ≤ t ^ 4 := by nlinarith only [hR₀_le1, pow_pos ht_pos 4]
      linarith only [ht4R_gt, this, ht_le_t4]
    refine h1m_eps2.of_abs_le ?_
    rw [abs_of_nonneg (sub_nonneg.2 ht_le1), abs_of_nonneg (by linarith only [ht_gt, ht_le1])]
    linarith only [ht_gt]
  have h1mR_inf : IsInfinitesimal (1 - R₀) := by
    have hR_gt : (1 - ε) ^ 2 < R₀ := by
      have ht4_le1 : t ^ 4 ≤ 1 := by
        calc t ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ ht_pos.le ht_le1 4
          _ = 1 := one_pow 4
      have : t ^ 4 * R₀ ≤ R₀ := by nlinarith only [ht4_le1, hR₀_pos]
      linarith only [ht4R_gt, this]
    refine h1m_eps2.of_abs_le ?_
    rw [abs_of_nonneg (sub_nonneg.2 hR₀_le1), abs_of_nonneg (by linarith only [hR_gt, hR₀_le1])]
    linarith only [hR_gt]
  -- Deduce all 5 conclusions for `a := sqrtU T E_rot.s22 = t * w`!
  set a := sqrtU T E_rot.s22
  have ha_pos : 0 < a := sqrtU_pos T E_rot.s22_pos
  have ha_cubed_eq : a ^ 3 / (E'.area / piU T) ^ 2 = (t * R₀)⁻¹ := by
    rw [ha_eq, hE_area_sq]; field_simp [ht_pos.ne', hR₀_pos.ne', hw_pos.ne']
  have htR_inf : IsInfinitesimal (t * R₀ - 1) := by
    have hid : t * R₀ - 1 = -(1 - t) - t * (1 - R₀) := by ring
    rw [hid]
    have ht_fin : IsFinite t := ⟨1, by rw [map_one, abs_of_pos ht_pos]; exact ht_le1⟩
    exact h1mt_inf.neg.sub (h1mR_inf.mul_finite ht_fin |> fun h => by rwa [mul_comm])
  have ha_cubed_inf : IsInfinitesimal (a ^ 3 / (E'.area / piU T) ^ 2 - 1) := by
    rw [ha_cubed_eq]
    have htR_ge : (1 / 2 : T.carrier) ≤ t * R₀ := by
      have h := abs_le.1 (htR_inf (1 / 2) (by norm_num))
      have h2 : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
        rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
      rw [h2] at h; linarith only [h.1]
    have hinv_fin : IsFinite (t * R₀)⁻¹ := ⟨2, by
      rw [abs_of_pos (inv_pos.2 (mul_pos ht_pos hR₀_pos)), map_ofNat,
        inv_le_comm₀ (mul_pos ht_pos hR₀_pos) (by norm_num)]
      linarith only [htR_ge]⟩
    have hid : (t * R₀)⁻¹ - 1 = -(t * R₀ - 1) * (t * R₀)⁻¹ := by
      field_simp [(mul_pos ht_pos hR₀_pos).ne']; ring
    rw [hid]
    exact htR_inf.neg.mul_finite hinv_fin
  have ha_inf : IsInfinitesimal a := by
    -- `a³ = (t * R₀)⁻¹ * (E'.area / π)² ≤ 2 * (E'.area / π)²` is infinitesimal!
    have ha3_inf : IsInfinitesimal (a ^ 3) := by
      have hpi_ge : (1 : T.carrier) ≤ piU T := by
        simpa [piU, map_one] using (ofReal_le_iff T).2 (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ Real.pi)
      have hdiv_inf : IsInfinitesimal (E'.area / piU T) := by
        refine hA_inf.of_abs_le ?_
        rw [abs_of_pos (div_pos E'.area_pos (piU_pos T)), abs_of_pos E'.area_pos]
        exact div_le_self E'.area_pos.le hpi_ge
      have hsq_inf : IsInfinitesimal ((E'.area / piU T) ^ 2) := by
        rw [sq]; exact hdiv_inf.mul_finite hdiv_inf.isFinite
      have hfac_fin : IsFinite (a ^ 3 / (E'.area / piU T) ^ 2) := by
        have h := ha_cubed_inf.isFinite.add (isFinite_ofReal T 1)
        simpa [map_one] using h
      have heq : a ^ 3 = (E'.area / piU T) ^ 2 * (a ^ 3 / (E'.area / piU T) ^ 2) := by
        field_simp [(div_pos E'.area_pos (piU_pos T)).ne', E'.area_pos.ne', (piU_pos T).ne']
      rw [heq]; exact hsq_inf.mul_finite hfac_fin
    intro δ hδ
    have h1 := abs_le.1 (ha3_inf (δ ^ 3) (pow_pos hδ 3))
    rw [map_pow] at h1
    rw [abs_of_pos ha_pos]
    by_contra hgt; push Not at hgt
    have hδ_pos : 0 < ofReal T δ := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hδ
    have hlt3 : ofReal T δ ^ 3 < a ^ 3 := pow_lt_pow_left₀ hgt hδ_pos.le (by decide)
    linarith only [h1.2, hlt3]
  -- Now relate `E_rot` entries to `Et_rot`: `E_rot.sij = t² Et_rot.sij`, `E_rot.c = (1-t) p_rot + t Et_rot.c`!
  have hs11_Et : Et_rot.s11 = R₀ * w + Et_rot.cx ^ 2 := by
    have hdet_eq : Et_rot.det = R₀ * w ^ 3 := by dsimp [R₀]; field_simp [hw_pos.ne']
    have hdef : Et_rot.det = Et_rot.s11 * Et_rot.s22 - Et_rot.s12 ^ 2 := rfl
    rw [← hw_sq, hEt_s12] at hdef
    have h1 : Et_rot.s11 * w ^ 2 = (R₀ * w + Et_rot.cx ^ 2) * w ^ 2 := by nlinarith only [hdet_eq, hdef]
    exact mul_right_cancel₀ (sq_pos_of_pos hw_pos).ne' h1
  have hs11_rel : E_rot.s11 = t ^ 2 * Et_rot.s11 := by
    have h1 : Et_rot.s11 = s ^ 2 * E_rot.s11 := by rw [hEt_rel]; simp only [dilateAroundU, affineMap]; ring
    rw [h1]; dsimp [t]; field_simp [hs_pos.ne']
  have hs12_rel : E_rot.s12 = t ^ 2 * Et_rot.s12 := by
    have h1 : Et_rot.s12 = s ^ 2 * E_rot.s12 := by rw [hEt_rel]; simp only [dilateAroundU, affineMap]; ring
    rw [h1]; dsimp [t]; field_simp [hs_pos.ne']
  have hcx_rel : E_rot.cx = (1 - t) * p_rot.1 + t * Et_rot.cx := by
    have h1 : Et_rot.cx = s * E_rot.cx + (1 - s) * p_rot.1 := by
      rw [hEt_rel]; simp only [dilateAroundU, affineMap]; ring
    dsimp [t]; field_simp [hs_pos.ne']; linarith only [h1]
  have hcy_rel : E_rot.cy = (1 - t) * p_rot.2 + t * Et_rot.cy := by
    have h1 : Et_rot.cy = s * E_rot.cy + (1 - s) * p_rot.2 := by
      rw [hEt_rel]; simp only [dilateAroundU, affineMap]; ring
    dsimp [t]; field_simp [hs_pos.ne']; linarith only [h1]
  have hw_le1 : w ≤ 1 := by
    have h := (subset_iff_supportFn_le T Et_rot (unitDisk T)).1 (by rw [unitDisk_toSet]; exact hEt_sub) (0, -1)
    have h1 : -Et_rot.cy + w ≤ 1 := by simpa [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one, w] using h
    linarith only [h1, hEt_cy]
  have hEt_cx_lo : IsInfinitesimal (Et_rot.cx ^ 2 / w) := by
    refine h1mR_inf.of_abs_le ?_
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hw_pos.le), abs_of_nonneg (sub_nonneg.2 hR₀_le1)]
    rw [div_le_iff₀ hw_pos]
    have h1 : w * (1 - R₀) * (1 - w) ≤ (1 - R₀) * w := by
      have h1m : 1 - w ≤ 1 := by linarith only [hw_pos]
      have hR : 0 ≤ (1 - R₀) * w := mul_nonneg (sub_nonneg.2 hR₀_le1) hw_pos.le
      nlinarith only [h1m, hR]
    linarith only [hEt_cx_sq, h1]
  have hs11_rat_inf : IsInfinitesimal (E_rot.s11 / a - 1) := by
    rw [hs11_rel, hs11_Et, ha_eq]
    have hid : t ^ 2 * (R₀ * w + Et_rot.cx ^ 2) / (t * w) - 1 =
        (t * R₀ - 1) + t * (Et_rot.cx ^ 2 / w) := by
      field_simp [ht_pos.ne', hw_pos.ne']; ring
    rw [hid]
    have ht_fin : IsFinite t := ⟨1, by rw [map_one, abs_of_pos ht_pos]; exact ht_le1⟩
    exact htR_inf.add (hEt_cx_lo.mul_finite ht_fin |> fun h => by rwa [mul_comm])
  -- Helper: `IsInfinitesimal (x^2) → IsInfinitesimal x`
  have inf_of_sq : ∀ x : T.carrier, IsInfinitesimal (x ^ 2) → IsInfinitesimal x := fun x hx δ hδ => by
    have h1 := abs_le.1 (hx (δ ^ 2) (sq_pos_of_pos hδ))
    rw [map_pow] at h1
    have hδ_nn : 0 ≤ ofReal T δ := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).2 hδ.le
    rw [abs_le]; constructor <;> nlinarith only [h1.2, hδ_nn]
  have ht_ge_half : (1 / 2 : T.carrier) ≤ t := by
    have h := abs_le.1 (h1mt_inf (1 / 2) (by norm_num))
    have h2 : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
      rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h2] at h; linarith only [h.2]
  have ht_inv_fin : IsFinite t⁻¹ := ⟨2, by
    rw [abs_of_pos (inv_pos.2 ht_pos), map_ofNat, inv_le_comm₀ ht_pos (by norm_num)]
    linarith only [ht_ge_half]⟩
  have ht_fin : IsFinite t := ⟨1, by rw [map_one, abs_of_pos ht_pos]; exact ht_le1⟩
  have hsqrt_a_pos : 0 < sqrtU T a := sqrtU_pos T ha_pos
  have hsqrt_a_sq : sqrtU T a ^ 2 = a := sqrtU_sq T ha_pos.le
  have hEt_cx_div_inf : IsInfinitesimal (Et_rot.cx / sqrtU T a) := by
    apply inf_of_sq
    have hid : (Et_rot.cx / sqrtU T a) ^ 2 = (Et_rot.cx ^ 2 / w) * t⁻¹ := by
      rw [div_pow, hsqrt_a_sq, ha_eq]; field_simp [ht_pos.ne', hw_pos.ne']
    rw [hid]; exact hEt_cx_lo.mul_finite ht_inv_fin
  -- (3) `|E_rot.s12| ≪ a * √a`
  have hs12_o : IsLittleO E_rot.s12 (a * sqrtU T a) := by
    refine ⟨(mul_pos ha_pos hsqrt_a_pos).ne', ?_⟩
    have hid : E_rot.s12 / (a * sqrtU T a) = -(t * (Et_rot.cx / sqrtU T a)) := by
      rw [hs12_rel, hEt_s12, ha_eq]; field_simp [ht_pos.ne', hw_pos.ne', hsqrt_a_pos.ne']
    rw [hid]
    have hmul := hEt_cx_div_inf.mul_finite ht_fin
    rw [mul_comm] at hmul
    exact hmul.neg
  -- `p_rot ∈ Et_rot.toSet` gives `|p_rot.1| ≤ 3 * √a` and `0 ≤ 1 - p_rot.2 ≤ 4 * a`!
  have hp_mem_Et : p_rot ∈ Et_rot.toSet := by
    have hd := Et_rot.det_pos
    have htr := hκ_rot_pos
    simp only [originKappaU, translateU, affineMap, det] at htr
    rw [BranchM1Closure.mem_toSet_iff_le_det]
    simp only [det]
    have hdet_eq :
        (Et_rot.s11 * 1 ^ 2 + 2 * Et_rot.s12 * 1 * 0 + Et_rot.s22 * 0 ^ 2) *
          (Et_rot.s11 * 0 ^ 2 + 2 * Et_rot.s12 * 0 * 1 + Et_rot.s22 * 1 ^ 2) -
        (Et_rot.s11 * 1 * 0 + Et_rot.s12 * (1 * 1 + 0 * 0) + Et_rot.s22 * 0 * 1) ^ 2 = Et_rot.det := by
      simp [det]
    have hnum_eq :
        (Et_rot.s11 * 0 ^ 2 + 2 * Et_rot.s12 * 0 * 1 + Et_rot.s22 * 1 ^ 2) *
            (1 * Et_rot.cx + 0 * Et_rot.cy + -p_rot.1) ^ 2 -
          2 * (Et_rot.s11 * 1 * 0 + Et_rot.s12 * (1 * 1 + 0 * 0) + Et_rot.s22 * 0 * 1) *
            (1 * Et_rot.cx + 0 * Et_rot.cy + -p_rot.1) *
            (0 * Et_rot.cx + 1 * Et_rot.cy + -p_rot.2) +
          (Et_rot.s11 * 1 ^ 2 + 2 * Et_rot.s12 * 1 * 0 + Et_rot.s22 * 0 ^ 2) *
            (0 * Et_rot.cx + 1 * Et_rot.cy + -p_rot.2) ^ 2 =
        Et_rot.s22 * (p_rot.1 - Et_rot.cx) ^ 2 -
          2 * Et_rot.s12 * (p_rot.1 - Et_rot.cx) * (p_rot.2 - Et_rot.cy) +
          Et_rot.s11 * (p_rot.2 - Et_rot.cy) ^ 2 := by ring
    rw [hdet_eq, hnum_eq] at htr
    have h1 : (Et_rot.s22 * (p_rot.1 - Et_rot.cx) ^ 2 -
        2 * Et_rot.s12 * (p_rot.1 - Et_rot.cx) * (p_rot.2 - Et_rot.cy) +
        Et_rot.s11 * (p_rot.2 - Et_rot.cy) ^ 2) / Et_rot.det < 1 := by linarith only [htr]
    exact ((div_lt_one hd).1 h1).le
  have hp1_le : |p_rot.1| ≤ 4 * sqrtU T a := by
    have h1 := dot_le_supportFn T Et_rot hp_mem_Et (1, 0)
    have h2 := dot_le_supportFn T Et_rot hp_mem_Et (-1, 0)
    have hs1 : Et_rot.supportFn (1, 0) = Et_rot.cx + sqrtU T Et_rot.s11 := by
      simp [supportFn, halfWidth, quadForm]
    have hs2 : Et_rot.supportFn (-1, 0) = -Et_rot.cx + sqrtU T Et_rot.s11 := by
      simp [supportFn, halfWidth, quadForm]
    rw [hs1] at h1; rw [hs2] at h2
    simp only [mul_one, mul_zero, add_zero, mul_neg] at h1 h2
    have hcx_le : |Et_rot.cx| ≤ sqrtU T a := by
      have h := hEt_cx_div_inf 1 one_pos
      rw [map_one, abs_div, abs_of_pos hsqrt_a_pos, div_le_one hsqrt_a_pos] at h
      exact h
    have hs11_le : Et_rot.s11 ≤ 4 * a := by
      rw [hs11_Et]
      have hw_le_2a : w ≤ 2 * a := by rw [ha_eq]; nlinarith only [ht_ge_half, hw_pos]
      have hcx2_le : Et_rot.cx ^ 2 ≤ a := by
        have h : Et_rot.cx ^ 2 ≤ sqrtU T a ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcx_le 2
        rwa [hsqrt_a_sq] at h
      nlinarith only [hR₀_le1, hw_pos, hw_le_2a, hcx2_le]
    have hsq11_le : sqrtU T Et_rot.s11 ≤ 2 * sqrtU T a := by
      have hsq1 : sqrtU T Et_rot.s11 ^ 2 = Et_rot.s11 := sqrtU_sq T Et_rot.hs11.le
      have hsq2 : (2 * sqrtU T a) ^ 2 = 4 * a := by rw [mul_pow, hsqrt_a_sq]; ring
      nlinarith only [hsq1, hsq2, hs11_le, sqrtU_nonneg T Et_rot.s11, hsqrt_a_pos]
    rw [abs_le]; constructor <;> linarith only [h1, h2, hsq11_le, (abs_le.1 hcx_le).1, (abs_le.1 hcx_le).2]
  -- (4) `|E_rot.cx| ≪ √a`
  have hcx_o : IsLittleO E_rot.cx (sqrtU T a) := by
    refine ⟨hsqrt_a_pos.ne', ?_⟩
    have hid : E_rot.cx / sqrtU T a = (1 - t) * (p_rot.1 / sqrtU T a) + t * (Et_rot.cx / sqrtU T a) := by
      rw [hcx_rel]; ring
    rw [hid]
    have hp1_fin : IsFinite (p_rot.1 / sqrtU T a) := ⟨4, by
      rw [map_ofNat, abs_div, abs_of_pos hsqrt_a_pos, div_le_iff₀ hsqrt_a_pos]; exact hp1_le⟩
    exact (h1mt_inf.mul_finite hp1_fin).add (hEt_cx_div_inf.mul_finite ht_fin |> fun h => by rwa [mul_comm])
  -- (5) `0 ≤ 1 - (E_rot.cy + a)` and `1 - (E_rot.cy + a) ≪ a`
  have hΔ_eq : 1 - (E_rot.cy + a) = (1 - t) * (1 - p_rot.2) := by
    rw [hcy_rel, hEt_cy, ha_eq]; ring
  have hp2_lo_hi : 0 ≤ 1 - p_rot.2 ∧ 1 - p_rot.2 ≤ 4 * a := by
    have h1 := dot_le_supportFn T Et_rot hp_mem_Et (0, 1)
    have h2 := dot_le_supportFn T Et_rot hp_mem_Et (0, -1)
    have hs1 : Et_rot.supportFn (0, 1) = Et_rot.cy + w := by simp [supportFn, halfWidth, quadForm, w]
    have hs2 : Et_rot.supportFn (0, -1) = -Et_rot.cy + w := by simp [supportFn, halfWidth, quadForm, w]
    rw [hs1, hEt_cy] at h1; rw [hs2, hEt_cy] at h2
    simp only [mul_zero, mul_one, zero_add, mul_neg] at h1 h2
    have hw_le_2a : w ≤ 2 * a := by rw [ha_eq]; nlinarith only [ht_ge_half, hw_pos]
    exact ⟨by linarith only [h1], by linarith only [h2, hw_le_2a]⟩
  have hΔ_nn : 0 ≤ 1 - (E_rot.cy + a) := by
    rw [hΔ_eq]; exact mul_nonneg (sub_nonneg.2 ht_le1) hp2_lo_hi.1
  have hΔ_o : IsLittleO (1 - (E_rot.cy + a)) a := by
    refine ⟨ha_pos.ne', ?_⟩
    have hid : (1 - (E_rot.cy + a)) / a = (1 - t) * ((1 - p_rot.2) / a) := by
      rw [hΔ_eq]; ring
    rw [hid]
    have hfin : IsFinite ((1 - p_rot.2) / a) := ⟨4, by
      rw [map_ofNat, abs_of_nonneg (div_nonneg hp2_lo_hi.1 ha_pos.le), div_le_iff₀ ha_pos]
      exact hp2_lo_hi.2⟩
    exact h1mt_inf.mul_finite hfin
  exact ⟨ha_pos, ha_inf, ha_cubed_inf, hs11_rat_inf, hs12_o, hcx_o, hΔ_nn, hΔ_o⟩

end PolarContract

end EllipseOrders.Proofs


