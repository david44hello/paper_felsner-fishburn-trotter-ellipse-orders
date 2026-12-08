module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.TwoSliceStage1
public import EllipseOrders.Proofs.ProductRamsey

@[expose] public section

noncomputable section

/-!
# Stage 1 Completion: Nine-Pair Refutation & Balanced-Box Extraction Theorem

Completes Stage 1 of Theorem 4.2 (`thm:wall1`):
1. `isLittleO_dualScale_northNorm` & `stage1_boosted_box_lock`: for any infinitesimal-scale
   type-1 box `B`, `g_{ρ_tr(B_int)} ∘ T_np(B_int)` keeps Slice B in `nearDisk (200 * M2Box)`
   with ceiling scale `≫ 200 * M2Box` (via `lem_4_6_boost_floor`), so `ceiling_lock_single_zero`
   locks a contiguous core `B*` to a single standard point `p₁(B) ∈ S¹_ℝ`;
2. `stage1_case_c_finite_w0`: rules out `p₁(B₀) = u(w₀)` (`w₀ ≠ 0`) via exact `qHom` rotation
   bound + `aux_typeA_refutation` + Finite Pigeonhole + `thm_4_4_hquad`;
3. `stage1_case_d_south`: rules out `p₁(B₀) = (0, -1)` with `p₁(B') ≠ (0, +1)` via `R_π` +
   `aux_typeA_refutation` + Finite Pigeonhole + `boost_bpull_stereo_eq` / `boost_fpush_stereo_eq`
   + `thm_4_4_hquad`;
4. `stage1_balanced_box_extraction`: ultraproduct compactness (`UltraTree.ultra F defaultUltra`) +
   3-color/2-color `product_ramsey_kbox` proving the Balanced-Box Extraction Theorem (`(eq:good_box)`).
-/

namespace EllipseOrders

open Filter UltraTree ShapeEllipseU
open EllipseOrders.Proofs (product_ramsey_kbox)

/-- Support function of `unitDisk T` on any unit vector `v` equals `1`. -/
lemma unitDisk_supportFn_of_unit {T : UltraTree} {v : T.carrier × T.carrier}
    (hv : v.1 ^ 2 + v.2 ^ 2 = 1) : (unitDisk T).supportFn v = 1 := by
  have hq : (unitDisk T).quadForm v = 1 := by simp [unitDisk, quadForm]; linarith only [hv]
  simp only [supportFn, halfWidth, hq, sqrtU_one]; simp [unitDisk]

private lemma isLittleO_lt_mul_of_pos {T : UltraTree} {x y : T.carrier}
    (h : IsLittleO x y) (hx : 0 ≤ x) (hy : 0 < y) {c : ℝ} (hc : 0 < c) :
    x < ofReal T c * y := by
  have h2 := (isLittleO_pos_iff hx hy).mp h (2 / c) (div_pos two_pos hc)
  have hcp : 0 < ofReal T c := by simpa [map_zero] using (ofReal_lt_iff T).2 hc
  have hmul : ofReal T c * (ofReal T (2 / c) * x) ≤ ofReal T c * y :=
    mul_le_mul_of_nonneg_left h2 hcp.le
  have hsimp : ofReal T c * (ofReal T (2 / c) * x) = 2 * x := by
    rw [← mul_assoc, ← map_mul, mul_div_cancel₀ 2 hc.ne', map_ofNat]
  rw [hsimp] at hmul
  have hpos : 0 < ofReal T c * y := mul_pos hcp hy
  linarith

/-! ### Part 1: Standard-Size Constants & `dualScale` Transport Under `northNorm` -/

/-- Canonical Stage-1 small box interior size `M_s := M_antip(mCoreHQ)`. -/
def stage1_Ms : ℕ := Classical.choose (ceiling_lock_single_zero mCoreHQ (by have := mCoreHQ_ge_25; omega))

lemma stage1_Ms_ge : mCoreHQ + 2 ≤ stage1_Ms :=
  (Classical.choose_spec (ceiling_lock_single_zero mCoreHQ (by have := mCoreHQ_ge_25; omega))).1

/-- Auxiliary Type-A(`k`) threshold for box size `m_box`. -/
def stage1_mA (m_box : ℕ) (hm : mCoreHQ ≤ m_box) : ℕ :=
  Classical.choose (aux_typeA_refutation m_box hm)

/-- `thm_4_4_hquad` threshold for box size `m_box`. -/
def stage1_MHQ (m_box : ℕ) (hm : mCoreHQ ≤ m_box) : ℕ :=
  Classical.choose (thm_4_4_hquad m_box hm)

/-- `M_rot`: 3-color `(M_s + 2)`-box Product Ramsey threshold for `max(m_A(M_s), M_HQ(M_s))`. -/
def stage1_Mrot : ℕ :=
  let hm : mCoreHQ ≤ stage1_Ms := by have := stage1_Ms_ge; omega
  max (max (stage1_mA stage1_Ms hm) (stage1_MHQ stage1_Ms hm))
    (Classical.choose (product_ramsey_kbox 3 (stage1_Ms + 2) 3 (max (stage1_mA stage1_Ms hm) (stage1_MHQ stage1_Ms hm)) (by norm_num)))

/-- Canonical Stage-1 huge box interior size `M_huge := M_antip(M_rot)`. -/
def stage1_Mhuge : ℕ :=
  Classical.choose (ceiling_lock_single_zero (max 3 stage1_Mrot) (le_max_left _ _))

lemma stage1_Mhuge_ge : max 3 stage1_Mrot + 2 ≤ stage1_Mhuge :=
  (Classical.choose_spec (ceiling_lock_single_zero (max 3 stage1_Mrot) (le_max_left _ _))).1

lemma stage1_Mhuge_ge_mCore : mCoreHQ ≤ stage1_Mhuge := by
  have h1 := stage1_Mhuge_ge
  have h2 : stage1_Ms + 2 ≤ stage1_Mrot := by
    have hm : mCoreHQ ≤ stage1_Ms := by have := stage1_Ms_ge; omega
    have hhq := (Classical.choose_spec (thm_4_4_hquad stage1_Ms hm)).1
    unfold stage1_Mrot
    exact le_trans hhq (le_trans (le_max_right _ _) (le_max_left _ _))
  have h3 := stage1_Ms_ge
  omega

/-- Any `G ⊆ unitDisk2DU T` with `dualScale G ≤ 1 / 100` satisfies `G.nearDisk (5 * dualScale G)`. -/
lemma nearDisk_of_dualScale_small {T : UltraTree} (G : ShapeEllipseU T)
    (hGB : G.toSet ⊆ unitDisk2DU T) (hsm : dualScale G ≤ (1 / 100 : T.carrier)) :
    G.nearDisk (5 * dualScale G) := by
  set M := dualScale G
  have hM0 : 0 ≤ M := dualScale_nonneg G
  have hA0 : |G.dualCoeff0| ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hA1 : |G.dualCoeff1| ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hA2 : |G.dualCoeff2| ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hA3 : |G.dualCoeff3| ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hA4 : |G.dualCoeff4| ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hsup_le1 : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 → G.supportFn u ≤ 1 := fun u hu => by
    have h := (subset_iff_supportFn_le T G (unitDisk T)).mp (by rwa [unitDisk_toSet]) u
    have hu1 : (unitDisk T).supportFn u = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, hu, sqrtU_one]
    linarith
  -- South-pole gap `1 - G.supportFn (0, -1) ≤ M`!
  have hsp_gap : 1 - G.supportFn (0, -1) ≤ M := by
    have hfac0 : G.dualCoeff0 = (1 - G.supportFn (0, 1)) * (1 + G.supportFn (0, -1)) := by
      have hw1 : G.halfWidth (0, 1) = sqrtU T G.s22 := by simp [halfWidth, quadForm]
      have hw2 : G.halfWidth (0, -1) = sqrtU T G.s22 := by simp [halfWidth, quadForm]
      have hsq := sqrtU_sq T G.s22_pos.le
      dsimp only [ShapeEllipseU.dualCoeff0, supportFn]; rw [hw1, hw2]; nlinarith only [hsq]
    have hfac4 : G.dualCoeff4 = (1 - G.supportFn (0, -1)) * (1 + G.supportFn (0, 1)) := by
      have hw1 : G.halfWidth (0, 1) = sqrtU T G.s22 := by simp [halfWidth, quadForm]
      have hw2 : G.halfWidth (0, -1) = sqrtU T G.s22 := by simp [halfWidth, quadForm]
      have hsq := sqrtU_sq T G.s22_pos.le
      dsimp only [ShapeEllipseU.dualCoeff4, supportFn]; rw [hw1, hw2]; nlinarith only [hsq]
    have hsum : G.supportFn (0, 1) + G.supportFn (0, -1) = 2 * sqrtU T G.s22 := by
      have hw1 : G.halfWidth (0, 1) = sqrtU T G.s22 := by simp [halfWidth, quadForm]
      have hw2 : G.halfWidth (0, -1) = sqrtU T G.s22 := by simp [halfWidth, quadForm]
      simp only [supportFn, hw1, hw2]; ring
    have hw_pos : 0 < sqrtU T G.s22 := sqrtU_pos T G.s22_pos
    have h1 := hsup_le1 (0, 1) (by norm_num); have h2 := hsup_le1 (0, -1) (by norm_num)
    have hA0_le : G.dualCoeff0 ≤ M := le_trans (le_abs_self _) hA0
    have hA4_le : G.dualCoeff4 ≤ M := le_trans (le_abs_self _) hA4
    rcases le_total 0 (G.supportFn (0, 1)) with hpos | hneg
    · nlinarith only [hfac4, hA4_le, h2, hpos]
    · have hsp_pos : 0 < G.supportFn (0, -1) := by linarith only [hsum, hw_pos, hneg]
      have hnp_gap : 1 - G.supportFn (0, 1) ≤ M := by nlinarith only [hfac0, hA0_le, h1, hsp_pos]
      linarith only [hnp_gap, hsm, hneg]
  -- Also prove `1 + G.supportFn (-u) ≥ 1` for EVERY unit `u`, via `G` containing a ball of radius `> 1/2`!
  have hneg_ge1 : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 → (1 : T.carrier) ≤ 1 + G.supportFn (-u.1, -u.2) := by
    have h1 := hsup_le1 (0, 1) (by norm_num); have h2 := hsup_le1 (0, -1) (by norm_num)
    have hA0_le : G.dualCoeff0 ≤ M := le_trans (le_abs_self _) hA0
    have hA4_le : G.dualCoeff4 ≤ M := le_trans (le_abs_self _) hA4
    have hfac0 : G.dualCoeff0 = (1 - G.supportFn (0, 1)) * (1 + G.supportFn (0, -1)) := by
      have hsq := sqrtU_sq T G.s22_pos.le; simp [ShapeEllipseU.dualCoeff0, supportFn, halfWidth, quadForm]; nlinarith only [hsq]
    have hnp_gap : 1 - G.supportFn (0, 1) ≤ M := by nlinarith only [hfac0, hA0_le, hsp_gap, hsm, h1]
    have hcy_b : |G.cy| ≤ M := by
      have hsub : G.supportFn (0, 1) - G.supportFn (0, -1) = 2 * G.cy := by
        simp [supportFn, halfWidth, quadForm]; ring
      rw [abs_le]; constructor <;> linarith only [hsub, h1, h2, hnp_gap, hsp_gap]
    have hs22_ge : (98 / 100 : T.carrier) ≤ G.s22 := by
      have hsum : G.supportFn (0, 1) + G.supportFn (0, -1) = 2 * sqrtU T G.s22 := by
        simp [supportFn, halfWidth, quadForm]; ring
      have hsq := sqrtU_sq T G.s22_pos.le
      nlinarith only [hsum, hsq, hnp_gap, hsp_gap, hsm, sqrtU_pos T G.s22_pos]
    have hs11_pos : 0 < G.s11 := by
      have hd := G.det_pos; dsimp only [ShapeEllipseU.det] at hd; nlinarith only [hd, sq_nonneg G.s12, G.s22_pos]
    have hEW : (9 / 10 : T.carrier) ≤ G.supportFn (1, 0) ∧ (9 / 10 : T.carrier) ≤ G.supportFn (-1, 0) := by
      have hqp := (dualQuartic_part1_ultra T G hGB 1).1
      have hqm := (dualQuartic_part1_ultra T G hGB (-1)).1
      rw [dualQuartic_eq_poly_ultra] at hqp hqm
      have hu_p : uStereoU T (1 : T.carrier) = (1, 0) := by unfold uStereoU; ext <;> norm_num
      have hu_m : uStereoU T (-1 : T.carrier) = (-1, 0) := by unfold uStereoU; ext <;> norm_num
      rw [hu_p] at hqp; rw [hu_m] at hqm
      have hneg_p : (-(1 : T.carrier), -(0 : T.carrier)) = (-1, 0) := by ext <;> norm_num
      have hneg_m : (-(-1 : T.carrier), -(0 : T.carrier)) = (1, 0) := by ext <;> norm_num
      rw [hneg_p] at hqp; rw [hneg_m] at hqm
      have hA1_le : |G.dualCoeff1| ≤ M := hA1; have hA2_le : |G.dualCoeff2| ≤ M := hA2; have hA3_le : |G.dualCoeff3| ≤ M := hA3
      have ha1 := abs_le.mp hA1_le; have ha2 := abs_le.mp hA2_le; have ha3 := abs_le.mp hA3_le
      have hp_le : (1 - G.supportFn (1, 0)) * (1 + G.supportFn (-1, 0)) ≤ 2 * M := by
        have h16 : (1 + (1 : T.carrier) ^ 2) ^ 2 = 4 := by norm_num
        rw [h16] at hqp; nlinarith only [hqp, hA0_le, ha1.2, ha2.2, ha3.2, hA4_le, hM0]
      have hm_le : (1 - G.supportFn (-1, 0)) * (1 + G.supportFn (1, 0)) ≤ 2 * M := by
        have h16 : (1 + (-1 : T.carrier) ^ 2) ^ 2 = 4 := by norm_num
        rw [h16] at hqm; nlinarith only [hqm, hA0_le, ha1.1, ha2.2, ha3.1, hA4_le, hM0]
      have hsum : G.supportFn (1, 0) + G.supportFn (-1, 0) = 2 * sqrtU T G.s11 := by
        simp [supportFn, halfWidth, quadForm]; ring
      have hw_pos : 0 < sqrtU T G.s11 := sqrtU_pos T hs11_pos
      rcases le_total 0 (G.supportFn (1, 0)) with hpos | hneg
      · have hW : (9 / 10 : T.carrier) ≤ G.supportFn (-1, 0) := by nlinarith only [hm_le, hsm, hpos]
        exact ⟨by nlinarith only [hp_le, hsm, hW], hW⟩
      · have hW_pos : 0 < G.supportFn (-1, 0) := by linarith only [hsum, hw_pos, hneg]
        have hE : (9 / 10 : T.carrier) ≤ G.supportFn (1, 0) := by nlinarith only [hp_le, hsm, hW_pos]
        exact ⟨hE, by nlinarith only [hm_le, hsm, hE]⟩
    have hcx_b : |G.cx| ≤ 1 / 10 := by
      have hsub : G.supportFn (1, 0) - G.supportFn (-1, 0) = 2 * G.cx := by simp [supportFn, halfWidth, quadForm]; ring
      have hE1 := hsup_le1 (1, 0) (by norm_num); have hW1 := hsup_le1 (-1, 0) (by norm_num)
      rw [abs_le]; constructor <;> linarith only [hsub, hE1, hW1, hEW.1, hEW.2]
    have hs11_ge : (81 / 100 : T.carrier) ≤ G.s11 := by
      have hsum : G.supportFn (1, 0) + G.supportFn (-1, 0) = 2 * sqrtU T G.s11 := by simp [supportFn, halfWidth, quadForm]; ring
      have hsq := sqrtU_sq T hs11_pos.le
      nlinarith only [hsum, hsq, hEW.1, hEW.2, sqrtU_pos T hs11_pos]
    have hs12_b : |G.s12| ≤ 11 / 100 := by
      set s2 := sqrtU T (1 / 2 : T.carrier)
      have hs2_sq : s2 ^ 2 = (1 / 2 : T.carrier) := sqrtU_sq T (by norm_num)
      have hqp_hi : G.quadForm (s2, s2) ≤ 1 := by
        have hp1 := hsup_le1 (s2, s2) (by nlinarith only [hs2_sq])
        have hp2 := hsup_le1 (-s2, -s2) (by nlinarith only [hs2_sq])
        have hsum : G.supportFn (s2, s2) + G.supportFn (-s2, -s2) = 2 * G.halfWidth (s2, s2) := by
          have hqn : G.quadForm (-s2, -s2) = G.quadForm (s2, s2) := by simp [quadForm]
          simp only [supportFn, halfWidth, hqn]; ring
        have hsq := G.halfWidth_sq (s2, s2)
        nlinarith only [hp1, hp2, hsum, hsq, show 0 ≤ G.halfWidth (s2, s2) from sqrtU_nonneg _ _]
      have hqm_hi : G.quadForm (s2, -s2) ≤ 1 := by
        have hm1 := hsup_le1 (s2, -s2) (by nlinarith only [hs2_sq])
        have hm2 := hsup_le1 (-s2, s2) (by nlinarith only [hs2_sq])
        have hsum : G.supportFn (s2, -s2) + G.supportFn (-s2, s2) = 2 * G.halfWidth (s2, -s2) := by
          have hqn : G.quadForm (-s2, s2) = G.quadForm (s2, -s2) := by simp [quadForm]
          simp only [supportFn, halfWidth, hqn]; ring
        have hsq := G.halfWidth_sq (s2, -s2)
        nlinarith only [hm1, hm2, hsum, hsq, show 0 ≤ G.halfWidth (s2, -s2) from sqrtU_nonneg _ _]
      have hqp : G.quadForm (s2, s2) = (G.s11 + G.s22) / 2 + G.s12 := by
        simp only [quadForm]; rw [show 2 * G.s12 * s2 * s2 = 2 * G.s12 * s2 ^ 2 by ring, hs2_sq]; ring
      have hqm : G.quadForm (s2, -s2) = (G.s11 + G.s22) / 2 - G.s12 := by
        simp only [quadForm]; rw [show 2 * G.s12 * s2 * -s2 = -(2 * G.s12 * s2 ^ 2) by ring, show (-s2) ^ 2 = s2 ^ 2 by ring, hs2_sq]; ring
      rw [abs_le]; constructor <;> linarith only [hqp, hqm, hqp_hi, hqm_hi, hs11_ge, hs22_ge]
    intro u hu
    have hq_ge : (7 / 10 : T.carrier) ≤ G.quadForm (-u.1, -u.2) := by
      have h12 : |2 * G.s12 * u.1 * u.2| ≤ 11 / 100 := by
        have h2uv : |2 * u.1 * u.2| ≤ 1 := by
          have hsq1 : (u.1 - u.2) ^ 2 ≥ 0 := sq_nonneg _; have hsq2 : (u.1 + u.2) ^ 2 ≥ 0 := sq_nonneg _
          rw [abs_le]; constructor <;> nlinarith only [hu, hsq1, hsq2]
        have hmul : |2 * G.s12 * u.1 * u.2| = |G.s12| * |2 * u.1 * u.2| := by
          rw [show 2 * G.s12 * u.1 * u.2 = G.s12 * (2 * u.1 * u.2) by ring, abs_mul]
        rw [hmul]; nlinarith only [hs12_b, h2uv, abs_nonneg G.s12, abs_nonneg (2 * u.1 * u.2)]
      have h12' := (abs_le.mp h12).1
      have hqn : G.quadForm (-u.1, -u.2) = G.s11 * u.1 ^ 2 + 2 * G.s12 * u.1 * u.2 + G.s22 * u.2 ^ 2 := by
        simp only [quadForm]; ring
      rw [hqn]; nlinarith only [hs11_ge, hs22_ge, hu, sq_nonneg u.1, sq_nonneg u.2, h12']
    have hhw_ge : (4 / 5 : T.carrier) ≤ G.halfWidth (-u.1, -u.2) := by
      have hsq := G.halfWidth_sq (-u.1, -u.2)
      nlinarith only [hsq, hq_ge, show 0 ≤ G.halfWidth (-u.1, -u.2) from sqrtU_nonneg _ _]
    have hlin : |G.cx * u.1 + G.cy * u.2| ≤ 11 / 100 := by
      have hu1 : |u.1| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hu, sq_nonneg u.2]
      have hu2 : |u.2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hu, sq_nonneg u.1]
      have htri := abs_add_le (G.cx * u.1) (G.cy * u.2); rw [abs_mul, abs_mul] at htri
      nlinarith only [htri, hcx_b, hcy_b, hsm, hu1, hu2, abs_nonneg G.cx, abs_nonneg G.cy, abs_nonneg u.1, abs_nonneg u.2]
    have hlin' := (abs_le.mp hlin).2
    have hsup : G.supportFn (-u.1, -u.2) = -(G.cx * u.1 + G.cy * u.2) + G.halfWidth (-u.1, -u.2) := by
      simp only [supportFn]; ring
    linarith only [hsup, hhw_ge, hlin']
  intro θ
  set u := (cosU T θ, sinU T θ)
  have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := cosU_sq_add_sinU_sq T θ
  have hle1 : G.supportTheta θ ≤ 1 := hsup_le1 u hu
  rw [abs_le]
  refine ⟨?_, by linarith only [hle1, hM0]⟩
  by_cases hs : u = (0, -1)
  · change -(5 * M) ≤ G.supportFn u - 1; rw [hs]; linarith only [hsp_gap, hM0]
  · have h1p : 1 + u.2 ≠ 0 := fun h0 => hs (Prod.ext (by nlinarith only [hu, h0]) (by linarith))
    set w := u.1 / (1 + u.2)
    have hu_stereo : uStereoU T w = u := by
      have hw : u.1 = w * (1 + u.2) := ((eq_div_iff h1p).mp rfl).symm
      have h1w : 1 + w ^ 2 ≠ 0 := by positivity
      have h2 : (1 + u.2) * (1 + w ^ 2) = 2 := by dsimp only [w]; field_simp [h1p]; nlinarith only [hu]
      unfold uStereoU; ext
      · rw [div_eq_iff h1w]; calc 2 * w = w * ((1 + u.2) * (1 + w ^ 2)) := by rw [h2]; ring
          _ = u.1 * (1 + w ^ 2) := by rw [hw]; ring
      · rw [div_eq_iff h1w]; nlinarith only [h2]
    have hfac := (dualQuartic_part1_ultra T G hGB w).1
    rw [hu_stereo, dualQuartic_eq_poly_ultra] at hfac
    have hup : 1 - G.supportFn u ≤ (G.dualCoeff0 + G.dualCoeff1 * w + G.dualCoeff2 * w ^ 2 +
        G.dualCoeff3 * w ^ 3 + G.dualCoeff4 * w ^ 4) / (1 + w ^ 2) ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0 : T.carrier) < (1 + w ^ 2) ^ 2)]
      have hnn : 0 ≤ (1 + w ^ 2) ^ 2 * (1 - G.supportFn u) := mul_nonneg (sq_nonneg _) (by linarith only [hsup_le1 u hu])
      have hge := hneg_ge1 u hu
      nlinarith only [hfac, hnn, hge]
    have hpoly_le : G.dualCoeff0 + G.dualCoeff1 * w + G.dualCoeff2 * w ^ 2 + G.dualCoeff3 * w ^ 3 + G.dualCoeff4 * w ^ 4 ≤
        5 * M * (1 + w ^ 2) ^ 2 := by
      have h0 : G.dualCoeff0 ≤ M := le_trans (le_abs_self _) hA0
      have h2 : G.dualCoeff2 ≤ M := le_trans (le_abs_self _) hA2
      have h4 : G.dualCoeff4 ≤ M := le_trans (le_abs_self _) hA4
      have h1 : G.dualCoeff1 * w ≤ M * |w| := by
        calc G.dualCoeff1 * w ≤ |G.dualCoeff1 * w| := le_abs_self _
          _ = |G.dualCoeff1| * |w| := abs_mul _ _
          _ ≤ M * |w| := mul_le_mul_of_nonneg_right hA1 (abs_nonneg w)
      have h3 : G.dualCoeff3 * w ^ 3 ≤ M * |w| ^ 3 := by
        calc G.dualCoeff3 * w ^ 3 ≤ |G.dualCoeff3 * w ^ 3| := le_abs_self _
          _ = |G.dualCoeff3| * |w| ^ 3 := by rw [abs_mul, abs_pow]
          _ ≤ M * |w| ^ 3 := mul_le_mul_of_nonneg_right hA3 (pow_nonneg (abs_nonneg w) 3)
      have hw1 : |w| ≤ 1 + w ^ 2 := by rw [← sq_abs w]; nlinarith only [sq_nonneg (|w| - 1)]
      have hw3 : |w| ^ 3 ≤ (1 + w ^ 2) ^ 2 := by
        have h1' : |w| ^ 3 = |w| * w ^ 2 := by rw [pow_succ', sq_abs]
        rw [h1']; nlinarith only [hw1, sq_nonneg w]
      have h12 : (1 : T.carrier) + w ^ 2 ≤ (1 + w ^ 2) ^ 2 := by nlinarith only [sq_nonneg w]
      have hw2 : w ^ 2 ≤ (1 + w ^ 2) ^ 2 := by nlinarith only [sq_nonneg w]
      have hw4 : w ^ 4 ≤ (1 + w ^ 2) ^ 2 := by nlinarith only [sq_nonneg w]
      have ht1 : M * |w| ≤ M * (1 + w ^ 2) ^ 2 := mul_le_mul_of_nonneg_left (le_trans hw1 h12) hM0
      have ht2 : G.dualCoeff2 * w ^ 2 ≤ M * (1 + w ^ 2) ^ 2 := by
        have : G.dualCoeff2 * w ^ 2 ≤ M * w ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg w)
        exact le_trans this (mul_le_mul_of_nonneg_left hw2 hM0)
      have ht3 : M * |w| ^ 3 ≤ M * (1 + w ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hw3 hM0
      have ht4 : G.dualCoeff4 * w ^ 4 ≤ M * (1 + w ^ 2) ^ 2 := by
        have : G.dualCoeff4 * w ^ 4 ≤ M * w ^ 4 := mul_le_mul_of_nonneg_right h4 (by positivity)
        exact le_trans this (mul_le_mul_of_nonneg_left hw4 hM0)
      have ht0 : G.dualCoeff0 ≤ M * (1 + w ^ 2) ^ 2 := le_trans h0 (by nlinarith only [h12, hM0, sq_nonneg w])
      linarith only [ht0, h1, ht1, ht2, h3, ht3, ht4]
    have hden_pos : (0 : T.carrier) < (1 + w ^ 2) ^ 2 := by positivity
    have hdiv : (G.dualCoeff0 + G.dualCoeff1 * w + G.dualCoeff2 * w ^ 2 + G.dualCoeff3 * w ^ 3 + G.dualCoeff4 * w ^ 4) / (1 + w ^ 2) ^ 2 ≤ 5 * M := by
      rw [div_le_iff₀ hden_pos]; exact hpoly_le
    change -(5 * M) ≤ G.supportFn u - 1
    linarith only [hup, hdiv]

/-- Any `G ⊆ unitDisk2DU T` with `1 - G.supportFn u ≤ M` for all unit `u` obeys `dualScale G ≤ 160 * M`. -/
lemma dualScale_le_of_supportGap {T : UltraTree} (G : ShapeEllipseU T)
    (hGB : G.toSet ⊆ unitDisk2DU T) {M : T.carrier} (hM : 0 ≤ M)
    (hgap : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 → 1 - G.supportFn u ≤ M) :
    dualScale G ≤ 160 * M := by
  have hmain := dualScale_le_20_main G hGB
  have hsup_le1 : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 → G.supportFn u ≤ 1 := fun u hu => by
    have h := (subset_iff_supportFn_le T G (unitDisk T)).mp (by rwa [unitDisk_toSet]) u
    have hu1 : (unitDisk T).supportFn u = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, hu, sqrtU_one]
    linarith
  have hA0 : G.dualCoeff0 ≤ 8 * M := by
    have hfac : G.dualCoeff0 = (1 - G.supportFn (0, 1)) * (1 + G.supportFn (0, -1)) := by
      have hw1 : G.halfWidth (0, 1) = sqrtU T G.s22 := by simp [halfWidth, quadForm]
      have hw2 : G.halfWidth (0, -1) = sqrtU T G.s22 := by simp [halfWidth, quadForm]
      have hsq := sqrtU_sq T G.s22_pos.le
      dsimp only [ShapeEllipseU.dualCoeff0, supportFn]; rw [hw1, hw2]; nlinarith only [hsq]
    have h1 := hgap (0, 1) (by norm_num); have h2 := hsup_le1 (0, -1) (by norm_num); have h3 := hsup_le1 (0, 1) (by norm_num)
    rw [hfac]; nlinarith only [h1, h2, h3, hM]
  have hA4 : G.dualCoeff4 ≤ 8 * M := by
    have hfac : G.dualCoeff4 = (1 - G.supportFn (0, -1)) * (1 + G.supportFn (0, 1)) := by
      have hw1 : G.halfWidth (0, 1) = sqrtU T G.s22 := by simp [halfWidth, quadForm]
      have hw2 : G.halfWidth (0, -1) = sqrtU T G.s22 := by simp [halfWidth, quadForm]
      have hsq := sqrtU_sq T G.s22_pos.le
      dsimp only [ShapeEllipseU.dualCoeff4, supportFn]; rw [hw1, hw2]; nlinarith only [hsq]
    have h1 := hgap (0, -1) (by norm_num); have h2 := hsup_le1 (0, 1) (by norm_num); have h3 := hsup_le1 (0, -1) (by norm_num)
    rw [hfac]; nlinarith only [h1, h2, h3, hM]
  have hA2 : max 0 G.dualCoeff2 ≤ 8 * M := by
    apply max_le (by linarith only [hM])
    have hqp := (dualQuartic_part1_ultra T G hGB 1).2.2.2
    have hqm := (dualQuartic_part1_ultra T G hGB (-1)).2.2.2
    rw [dualQuartic_eq_poly_ultra] at hqp hqm
    have hu_p : uStereoU T (1 : T.carrier) = (1, 0) := by unfold uStereoU; ext <;> norm_num
    have hu_m : uStereoU T (-1 : T.carrier) = (-1, 0) := by unfold uStereoU; ext <;> norm_num
    rw [hu_p] at hqp; rw [hu_m] at hqm
    have hgp := hgap (1, 0) (by norm_num); have hgm := hgap (-1, 0) (by norm_num)
    have hq_nn : ∀ w, 0 ≤ G.dualCoeff0 + G.dualCoeff1 * w + G.dualCoeff2 * w ^ 2 + G.dualCoeff3 * w ^ 3 + G.dualCoeff4 * w ^ 4 := fun w => by
      rw [← dualQuartic_eq_poly_ultra]; exact (dualQuartic_part1_ultra T G hGB w).2.1
    have hqb := nonneg_quartic_coeff_bounds_ultra T _ _ _ _ _ hq_nn
    have hsum : G.dualCoeff0 + G.dualCoeff2 + G.dualCoeff4 ≤ 8 * M := by
      have h1 : G.dualCoeff0 + G.dualCoeff1 * 1 + G.dualCoeff2 * 1 ^ 2 + G.dualCoeff3 * 1 ^ 3 + G.dualCoeff4 * 1 ^ 4 ≤ 8 * M := by
        have : (2 * (1 + (1 : T.carrier) ^ 2) ^ 2 : T.carrier) = 8 := by norm_num
        rw [this] at hqp; linarith only [hqp, hgp]
      have h2 : G.dualCoeff0 + G.dualCoeff1 * (-1) + G.dualCoeff2 * (-1) ^ 2 + G.dualCoeff3 * (-1) ^ 3 + G.dualCoeff4 * (-1) ^ 4 ≤ 8 * M := by
        have : (2 * (1 + (-1 : T.carrier) ^ 2) ^ 2 : T.carrier) = 8 := by norm_num
        rw [this] at hqm; linarith only [hqm, hgm]
      linarith only [h1, h2]
    linarith only [hsum, hqb.1, hqb.2.1]
  have hmax : max (max G.dualCoeff0 (max 0 G.dualCoeff2)) G.dualCoeff4 ≤ 8 * M := max_le (max_le hA0 hA2) hA4
  linarith only [hmain, hmax]

/-- Exact ceiling scale preservation under `e₂.northNorm`:
if `sB` is infinitesimal, `e₂.nearDisk sB`, `F ⊆ e₂ ⊆ B²_T`, and `sB ≪ dualScale F`,
then `sB ≪ dualScale (e₂.northNorm F)`! -/
lemma isLittleO_dualScale_northNorm {T : UltraTree} (e₂ F : ShapeEllipseU T)
    (sB : T.carrier) (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (hFe2 : F.toSet ⊆ e₂.toSet) (h2B : e₂.toSet ⊆ unitDisk2DU T) (hn2 : e₂.nearDisk sB)
    (hΛ : IsLittleO sB (dualScale F)) :
    IsLittleO sB (dualScale (e₂.northNorm F)) := by
  set G := e₂.northNorm F
  have hGB : G.toSet ⊆ unitDisk2DU T := by rw [← e₂.northNorm_self]; exact (northNorm_subset_iff e₂ F e₂).mpr hFe2
  by_cases hbig : (1 / 100 : T.carrier) ≤ dualScale G
  · have hpos : 0 < dualScale G := by linarith
    rw [isLittleO_pos_iff hsB0 hpos]
    intro C hC
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / (100 * C)) (by positivity)
    rw [abs_of_nonneg hsB0] at h
    have hC_pos : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
    have hm := mul_lt_mul_of_pos_left h hC_pos
    have hmap : ofReal T C * ofReal T (1 / (100 * C)) = (1 / 100 : T.carrier) := by
      rw [← map_mul]; have hR : C * (1 / (100 * C)) = 1 / 100 := by field_simp [hC.ne']
      rw [hR, map_div₀, map_one, map_ofNat]
    rw [hmap] at hm; linarith only [hm, hbig]
  · push Not at hbig
    have hG_nd : G.nearDisk (5 * dualScale G) := nearDisk_of_dualScale_small G hGB hbig.le
    have hsB_small : sB ≤ (1 / 100000 : T.carrier) := by
      have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num)
      rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h; exact h.le
    -- Use the exact `m11, m12, m22` bounds to pull back `e₂.supportFn u - F.supportFn u ≤ 10 * dualScale G`
    set m11 := sqrtU T (e₂.s22 / e₂.det); set m12 := -e₂.s12 / sqrtU T (e₂.s22 * e₂.det); set m22 := 1 / sqrtU T e₂.s22
    have hgap_F : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
        1 - F.supportFn u ≤ sB + 10 * dualScale G := by
      intro u hu
      have hm_b : (99 / 100 : T.carrier) ≤ m11 ∧ m11 ≤ (101 / 100 : T.carrier) ∧
          |m12| ≤ (1 / 100 : T.carrier) ∧ (1 : T.carrier) ≤ m22 ∧ m22 ≤ (101 / 100 : T.carrier) := by
        -- Same parameter check from `hn2` (`sB ≤ 1/100000`)
        have hsup2 : ∀ v : T.carrier × T.carrier, v.1 ^ 2 + v.2 ^ 2 = 1 →
            1 - sB ≤ e₂.halfWidth v ∧ e₂.halfWidth v ≤ 1 := fun v hv => by
          have hneg : (-v.1) ^ 2 + (-v.2) ^ 2 = 1 := by linarith
          obtain ⟨α1, hc1, hs1⟩ := exists_cosU_sinU T v hv
          obtain ⟨α2, hc2, hs2⟩ := exists_cosU_sinU T (-v.1, -v.2) hneg
          have hl1 := (abs_le.mp (hn2 α1)).1; have hl2 := (abs_le.mp (hn2 α2)).1
          have he1 : e₂.supportFn v = e₂.supportTheta α1 := by rw [supportTheta, hc1, hs1]
          have he2 : e₂.supportFn (-v.1, -v.2) = e₂.supportTheta α2 := by rw [supportTheta, hc2, hs2]
          have hh1 := (subset_iff_supportFn_le T e₂ (unitDisk T)).mp (by rwa [unitDisk_toSet]) v
          have hh2 := (subset_iff_supportFn_le T e₂ (unitDisk T)).mp (by rwa [unitDisk_toSet]) (-v.1, -v.2)
          have hu1 : (unitDisk T).supportFn v = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, hv, sqrtU_one]
          have hu2 : (unitDisk T).supportFn (-v.1, -v.2) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, hv, sqrtU_one]
          have hsum : e₂.supportFn v + e₂.supportFn (-v.1, -v.2) = 2 * e₂.halfWidth v := by
            have hqn : e₂.quadForm (-v.1, -v.2) = e₂.quadForm v := by simp [quadForm]
            simp only [supportFn, halfWidth, hqn]; ring
          constructor <;> linarith
        have h10 := hsup2 (1, 0) (by norm_num); have h01 := hsup2 (0, 1) (by norm_num)
        have hs11 : (1 - sB) ^ 2 ≤ e₂.s11 ∧ e₂.s11 ≤ 1 := by
          have hsq : e₂.s11 = (e₂.halfWidth (1, 0)) ^ 2 := by rw [e₂.halfWidth_sq]; simp [quadForm]
          constructor <;> nlinarith only [hsq, h10.1, h10.2, hsB0, hsB_small]
        have hs22 : (1 - sB) ^ 2 ≤ e₂.s22 ∧ e₂.s22 ≤ 1 := by
          have hsq : e₂.s22 = (e₂.halfWidth (0, 1)) ^ 2 := by rw [e₂.halfWidth_sq]; simp [quadForm]
          constructor <;> nlinarith only [hsq, h01.1, h01.2, hsB0, hsB_small]
        set s2 := sqrtU T (1 / 2 : T.carrier)
        have hs2_sq : s2 ^ 2 = (1 / 2 : T.carrier) := sqrtU_sq T (by norm_num)
        have hp := hsup2 (s2, s2) (by nlinarith only [hs2_sq]); have hm := hsup2 (s2, -s2) (by nlinarith only [hs2_sq])
        have hs12 : |e₂.s12| ≤ 2 * sB := by
          have hqp : e₂.quadForm (s2, s2) = (e₂.s11 + e₂.s22) / 2 + e₂.s12 := by
            simp only [quadForm]; rw [show 2 * e₂.s12 * s2 * s2 = 2 * e₂.s12 * s2 ^ 2 by ring, hs2_sq]; ring
          have hqm : e₂.quadForm (s2, -s2) = (e₂.s11 + e₂.s22) / 2 - e₂.s12 := by
            simp only [quadForm]; rw [show 2 * e₂.s12 * s2 * -s2 = -(2 * e₂.s12 * s2 ^ 2) by ring, show (-s2) ^ 2 = s2 ^ 2 by ring, hs2_sq]; ring
          have hqp_hi : e₂.quadForm (s2, s2) ≤ 1 := by rw [← e₂.halfWidth_sq]; nlinarith only [hp.1, hp.2, hsB0, hsB_small]
          have hqm_hi : e₂.quadForm (s2, -s2) ≤ 1 := by rw [← e₂.halfWidth_sq]; nlinarith only [hm.1, hm.2, hsB0, hsB_small]
          rw [abs_le]; constructor <;> nlinarith only [hqp, hqm, hqp_hi, hqm_hi, hs11.1, hs22.1, hsB0, hsB_small]
        have hdet : 1 - 5 * sB ≤ e₂.det ∧ e₂.det ≤ 1 := by
          have h1 := abs_le.mp hs12; have hsq : e₂.s12 ^ 2 ≤ 4 * sB ^ 2 := by nlinarith only [h1.1, h1.2]
          have hdeq : e₂.det = e₂.s11 * e₂.s22 - e₂.s12 ^ 2 := rfl
          constructor <;> nlinarith only [hdeq, hs11.1, hs11.2, hs22.1, hs22.2, hsq, sq_nonneg e₂.s12, hsB0, hsB_small]
        have hw2_pos : 0 < sqrtU T e₂.s22 := sqrtU_pos T e₂.s22_pos
        have hw2_b : 1 - sB ≤ sqrtU T e₂.s22 ∧ sqrtU T e₂.s22 ≤ 1 := by
          have hsq := sqrtU_sq T e₂.s22_pos.le; constructor <;> nlinarith only [hsq, hs22.1, hs22.2, hw2_pos, hsB0, hsB_small]
        have hm22_lo : 1 ≤ m22 := by dsimp only [m22]; rw [one_le_div hw2_pos]; exact hw2_b.2
        have hm22_hi : m22 ≤ 101 / 100 := by dsimp only [m22]; rw [div_le_iff₀ hw2_pos]; nlinarith only [hw2_b.1, hsB0, hsB_small]
        have hm11_pos : 0 < m11 := sqrtU_pos T (div_pos e₂.s22_pos e₂.det_pos)
        have hm11_sq : m11 ^ 2 = e₂.s22 / e₂.det := sqrtU_sq T (div_nonneg e₂.s22_pos.le e₂.det_pos.le)
        have hm11_lo : 99 / 100 ≤ m11 := by
          have hlo : (99 / 100 : T.carrier) ^ 2 ≤ e₂.s22 / e₂.det := by rw [le_div_iff₀ e₂.det_pos]; nlinarith only [hs22.1, hdet.2, hsB0, hsB_small]
          nlinarith only [hm11_sq, hlo, hm11_pos]
        have hm11_hi : m11 ≤ 101 / 100 := by
          have hhi : e₂.s22 / e₂.det ≤ (101 / 100 : T.carrier) ^ 2 := by rw [div_le_iff₀ e₂.det_pos]; nlinarith only [hs22.2, hdet.1, hsB0, hsB_small]
          nlinarith only [hm11_sq, hhi, hm11_pos]
        have hm12_b : |m12| ≤ 1 / 100 := by
          have hden_pos : 0 < sqrtU T (e₂.s22 * e₂.det) := sqrtU_pos T (mul_pos e₂.s22_pos e₂.det_pos)
          have hden_lo : (9 / 10 : T.carrier) ≤ sqrtU T (e₂.s22 * e₂.det) := by
            have hsq := sqrtU_sq T (mul_nonneg e₂.s22_pos.le e₂.det_pos.le); nlinarith only [hsq, hs22.1, hdet.1, hden_pos, hsB0, hsB_small]
          dsimp only [m12]; rw [abs_div, abs_neg, abs_of_pos hden_pos, div_le_iff₀ hden_pos]; nlinarith only [hs12, hden_lo, hsB0, hsB_small]
        exact ⟨hm11_lo, hm11_hi, hm12_b, hm22_lo, hm22_hi⟩
      have hm11_pos : 0 < m11 := by linarith only [hm_b.1]
      have hm22_pos : 0 < m22 := by linarith only [hm_b.2.2.2.1]
      set v1 := u.1 / m11; set v2 := (u.2 - m12 * v1) / m22
      have hAT : (m11 * v1 + 0 * v2, m12 * v1 + m22 * v2) = u := by
        ext <;> dsimp only [v1, v2] <;> field_simp [hm11_pos.ne', hm22_pos.ne'] <;> ring
      have hv_pos : 0 < v1 ^ 2 + v2 ^ 2 := by
        by_contra h0; push Not at h0
        have hv1 : v1 = 0 := by nlinarith only [h0, sq_nonneg v1, sq_nonneg v2]
        have hv2 : v2 = 0 := by nlinarith only [h0, sq_nonneg v1, sq_nonneg v2]
        have hu1 : u.1 = 0 := by have := congrArg Prod.fst hAT; rw [hv1, hv2] at this; linarith
        have hu2 : u.2 = 0 := by have := congrArg Prod.snd hAT; rw [hv1, hv2] at this; linarith
        nlinarith only [hu, hu1, hu2]
      set r := sqrtU T (v1 ^ 2 + v2 ^ 2)
      have hr_pos : 0 < r := sqrtU_pos T hv_pos
      have hr_sq : r ^ 2 = v1 ^ 2 + v2 ^ 2 := sqrtU_sq T hv_pos.le
      have hr_le2 : r ≤ 2 := by
        have hu1 : |u.1| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hu, sq_nonneg u.2]
        have hu2 : |u.2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hu, sq_nonneg u.1]
        have hv1_le : |v1| ≤ 11 / 10 := by
          dsimp only [v1]; rw [abs_div, abs_of_pos hm11_pos, div_le_iff₀ hm11_pos]; nlinarith only [hu1, hm_b.1]
        have hv2_le : |v2| ≤ 11 / 10 := by
          dsimp only [v2]; rw [abs_div, abs_of_pos hm22_pos, div_le_iff₀ hm22_pos]
          have hm12v : |m12 * v1| ≤ 1 / 10 := by rw [abs_mul]; nlinarith only [hm_b.2.2.1, hv1_le, abs_nonneg v1]
          have htri := abs_sub u.2 (m12 * v1); nlinarith only [htri, hu2, hm12v, hm_b.2.2.2.1]
        have h1 := abs_le.mp hv1_le; have h2 := abs_le.mp hv2_le
        nlinarith only [hr_sq, h1.1, h1.2, h2.1, h2.2, hr_pos]
      set vu : T.carrier × T.carrier := (v1 / r, v2 / r)
      have hvu : vu.1 ^ 2 + vu.2 ^ 2 = 1 := by dsimp only [vu]; field_simp [hr_pos.ne']; linarith
      have hdiff_v : e₂.supportFn u - F.supportFn u = r * (1 - G.supportFn vu) := by
        have hhom : ∀ e : ShapeEllipseU T, e.supportFn (v1, v2) = r * e.supportFn vu := fun e => by
          have hq : e.quadForm (v1, v2) = r ^ 2 * e.quadForm vu := by simp only [quadForm, vu]; field_simp [hr_pos.ne']
          have hw : e.halfWidth (v1, v2) = r * e.halfWidth vu := by
            simp only [halfWidth, hq, sqrtU_mul T (sq_nonneg r), sqrtU_sq_eq_abs, abs_of_pos hr_pos]
          simp only [supportFn, hw, vu]; field_simp [hr_pos.ne']
        have h1 : (e₂.northNorm e₂).supportFn (v1, v2) - G.supportFn (v1, v2) = e₂.supportFn u - F.supportFn u := by
          dsimp only [G, northNorm]; rw [e₂.affineMap_supportFn, F.affineMap_supportFn]; dsimp only
          change (_ + e₂.supportFn (m11 * v1 + 0 * v2, m12 * v1 + m22 * v2)) -
            (_ + F.supportFn (m11 * v1 + 0 * v2, m12 * v1 + m22 * v2)) = _
          rw [hAT]; ring
        have he2_1 : (e₂.northNorm e₂).supportFn vu = 1 := by
          have ha := (subset_iff_supportFn_le T (e₂.northNorm e₂) (unitDisk T)).mp (by rw [e₂.northNorm_self, unitDisk_toSet]) vu
          have hb := (subset_iff_supportFn_le T (unitDisk T) (e₂.northNorm e₂)).mp (by rw [e₂.northNorm_self, unitDisk_toSet]) vu
          have hu1 := unitDisk_supportFn_of_unit hvu
          linarith
        rw [← h1, hhom (e₂.northNorm e₂), hhom G, he2_1]; ring
      obtain ⟨θu, hcu, hsu⟩ := exists_cosU_sinU T u hu
      obtain ⟨θv, hcv, hsv⟩ := exists_cosU_sinU T vu hvu
      have he2_lo : 1 - sB ≤ e₂.supportFn u := by
        have h := (abs_le.mp (hn2 θu)).1; have : e₂.supportTheta θu = e₂.supportFn u := by unfold supportTheta; rw [hcu, hsu]
        linarith
      have hG_lo : 1 - 5 * dualScale G ≤ G.supportFn vu := by
        have h := (abs_le.mp (hG_nd θv)).1; have : G.supportTheta θv = G.supportFn vu := by unfold supportTheta; rw [hcv, hsv]
        linarith
      have hG_nn : 0 ≤ 1 - G.supportFn vu := by
        have h := (subset_iff_supportFn_le T G (unitDisk T)).mp (by rwa [unitDisk_toSet]) vu
        have hu1 := unitDisk_supportFn_of_unit hvu
        linarith
      nlinarith only [hdiff_v, he2_lo, hG_lo, hG_nn, hr_pos, hr_le2]
    have hF_le : dualScale F ≤ 160 * (sB + 10 * dualScale G) :=
      dualScale_le_of_supportGap F (hFe2.trans h2B) (by linarith [hsB0, dualScale_nonneg G]) hgap_F
    have hF_pos : 0 < dualScale F := lt_of_le_of_ne (dualScale_nonneg F) (Ne.symm hΛ.1)
    have hsB_lt : 160 * sB < dualScale F / 2 := by
      have h := isLittleO_lt_mul_of_pos hΛ hsB0 hF_pos (by norm_num : (0 : ℝ) < 1 / 320)
      rw [map_div₀, map_one, map_ofNat] at h; linarith only [h]
    have hG_ge : dualScale F / 3200 < dualScale G := by linarith only [hF_le, hsB_lt]
    have hG_pos : 0 < dualScale G := by linarith only [hG_ge, hF_pos]
    rw [isLittleO_pos_iff hsB0 hG_pos]
    intro C hC
    have h1 := (isLittleO_pos_iff hsB0 hF_pos).mp hΛ (3200 * C) (by positivity)
    rw [map_mul, map_ofNat] at h1
    linarith only [h1, hG_ge]

/-! ### Part 2: Exact Structural Identities (`northNorm`, `boost`, `R_π`) & Boosted Box Lock -/

/-- Ceiling-scale monotonicity under shrinking `F_sub ⊆ F ⊆ B²_T`:
if `sB` is infinitesimal and `sB ≪ dualScale F`, then `sB ≪ dualScale F_sub`! -/
lemma isLittleO_dualScale_of_subset {T : UltraTree} (F_sub F : ShapeEllipseU T)
    (sB : T.carrier) (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (hsub : F_sub.toSet ⊆ F.toSet) (hFB : F.toSet ⊆ unitDisk2DU T)
    (hΛ : IsLittleO sB (dualScale F)) :
    IsLittleO sB (dualScale F_sub) := by
  have hsubB : F_sub.toSet ⊆ unitDisk2DU T := hsub.trans hFB
  by_cases hbig : (1 / 100 : T.carrier) ≤ dualScale F_sub
  · have hpos : 0 < dualScale F_sub := by linarith
    rw [isLittleO_pos_iff hsB0 hpos]
    intro C hC
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / (100 * C)) (by positivity)
    rw [abs_of_nonneg hsB0] at h
    have hC_pos : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
    have hm := mul_lt_mul_of_pos_left h hC_pos
    have hmap : ofReal T C * ofReal T (1 / (100 * C)) = (1 / 100 : T.carrier) := by
      rw [← map_mul]; have hR : C * (1 / (100 * C)) = 1 / 100 := by field_simp [hC.ne']
      rw [hR, map_div₀, map_one, map_ofNat]
    rw [hmap] at hm; linarith only [hm, hbig]
  · push Not at hbig
    have hnd := nearDisk_of_dualScale_small F_sub hsubB hbig.le
    have hgap : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
        1 - F.supportFn u ≤ 5 * dualScale F_sub := fun u hu => by
      obtain ⟨θ, hc, hs⟩ := exists_cosU_sinU T u hu
      have h1 := (abs_le.mp (hnd θ)).1
      have h2 : F_sub.supportTheta θ = F_sub.supportFn u := by unfold supportTheta; rw [hc, hs]
      have h3 := (subset_iff_supportFn_le T F_sub F).mp hsub u
      linarith
    have hFle : dualScale F ≤ 800 * dualScale F_sub := by
      have h := dualScale_le_of_supportGap F hFB (by linarith [dualScale_nonneg F_sub]) hgap
      linarith only [h]
    have hF_pos : 0 < dualScale F := lt_of_le_of_ne (dualScale_nonneg F) (Ne.symm hΛ.1)
    have hFs_pos : 0 < dualScale F_sub := by linarith only [hFle, hF_pos]
    rw [isLittleO_pos_iff hsB0 hFs_pos]
    intro C hC
    have h1 := (isLittleO_pos_iff hsB0 hF_pos).mp hΛ (800 * C) (by positivity)
    rw [map_mul, map_ofNat] at h1
    linarith only [h1, hFle]

/-- Exact composition identity for upper-triangular north-pole normalization:
`(e₂.northNorm e₁).northNorm (e₂.northNorm e₀) = e₁.northNorm e₀`. -/
lemma northNorm_comp_eq {T : UltraTree} (e₂ e₁ e₀ : ShapeEllipseU T) :
    (e₂.northNorm e₁).northNorm (e₂.northNorm e₀) = e₁.northNorm e₀ := by
  -- Express any upper-triangular `affineMap` composition as a single upper-triangular `affineMap`,
  -- then match coefficients via the uniqueness of Cholesky normalization sending `e₁ ↦ unitDisk T`!
  set a := sqrtU T (e₂.s22 / e₂.det)
  set b := -e₂.s12 / sqrtU T (e₂.s22 * e₂.det)
  set d := 1 / sqrtU T e₂.s22
  set tx := -(a * e₂.cx + b * e₂.cy)
  set ty := -(d * e₂.cy)
  set f₁ := e₂.northNorm e₁
  set a' := sqrtU T (f₁.s22 / f₁.det)
  set b' := -f₁.s12 / sqrtU T (f₁.s22 * f₁.det)
  set d' := 1 / sqrtU T f₁.s22
  set tx' := -(a' * f₁.cx + b' * f₁.cy)
  set ty' := -(d' * f₁.cy)
  -- Composed upper-triangular coefficients `(A, B, D, Tx, Ty)`
  set A := a' * a
  set B := a' * b + b' * d
  set D := d' * d
  set Tx := a' * tx + b' * ty + tx'
  set Ty := d' * ty + ty'
  have ha_pos : 0 < a := sqrtU_pos T (div_pos e₂.s22_pos e₂.hdet)
  have hd_pos : 0 < d := one_div_pos.2 (sqrtU_pos T e₂.s22_pos)
  have ha'_pos : 0 < a' := sqrtU_pos T (div_pos f₁.s22_pos f₁.hdet)
  have hd'_pos : 0 < d' := one_div_pos.2 (sqrtU_pos T f₁.s22_pos)
  have hA_pos : 0 < A := mul_pos ha'_pos ha_pos
  have hD_pos : 0 < D := mul_pos hd'_pos hd_pos
  -- Algebraic identities for `f₁`:
  have hf1_s22 : f₁.s22 = e₁.s22 * d ^ 2 := by
    dsimp only [f₁, northNorm, affineMap, d]; ring
  have hf1_det : f₁.det = (a * d) ^ 2 * e₁.det := by
    dsimp only [f₁, northNorm, affineMap, det, a, b, d]; ring
  have hf1_s12 : f₁.s12 = (e₁.s12 * a + e₁.s22 * b) * d := by
    dsimp only [f₁, northNorm, affineMap, a, b, d]; ring
  have hf1_cx : f₁.cx = a * e₁.cx + b * e₁.cy + tx := by
    dsimp only [f₁, northNorm, affineMap, a, b, tx]
  have hf1_cy : f₁.cy = d * e₁.cy + ty := by
    dsimp only [f₁, northNorm, affineMap, d, ty]; ring
  -- Compute `D = 1 / sqrtU T e₁.s22`
  have hD_eq : D = 1 / sqrtU T e₁.s22 := by
    have hsq : D ^ 2 = (1 / sqrtU T e₁.s22) ^ 2 := by
      dsimp only [D, d']
      rw [mul_pow, div_pow, one_pow, sqrtU_sq T f₁.s22_pos.le, hf1_s22]
      have hrhs : (1 / sqrtU T e₁.s22) ^ 2 = 1 / e₁.s22 := by rw [div_pow, one_pow, sqrtU_sq T e₁.s22_pos.le]
      rw [hrhs]; field_simp [e₁.s22_pos.ne', hd_pos.ne']
    have hpos2 : 0 < 1 / sqrtU T e₁.s22 := one_div_pos.2 (sqrtU_pos T e₁.s22_pos)
    nlinarith only [hsq, hD_pos, hpos2]
  -- Compute `A = sqrtU T (e₁.s22 / e₁.det)`
  have hA_eq : A = sqrtU T (e₁.s22 / e₁.det) := by
    have hsq : A ^ 2 = (sqrtU T (e₁.s22 / e₁.det)) ^ 2 := by
      dsimp only [A, a']
      rw [mul_pow, sqrtU_sq T (div_nonneg f₁.s22_pos.le f₁.det_pos.le), hf1_s22, hf1_det,
        sqrtU_sq T (div_nonneg e₁.s22_pos.le e₁.det_pos.le)]
      field_simp [ha_pos.ne', hd_pos.ne', e₁.det_pos.ne']
    have hpos2 : 0 < sqrtU T (e₁.s22 / e₁.det) := sqrtU_pos T (div_pos e₁.s22_pos e₁.det_pos)
    nlinarith only [hsq, hA_pos, hpos2]
  -- Compute `B = -e₁.s12 / sqrtU T (e₁.s22 * e₁.det)`
  have hB_eq : B = -e₁.s12 / sqrtU T (e₁.s22 * e₁.det) := by
    have ha'_sq : a' ^ 2 = f₁.s22 / f₁.det := sqrtU_sq T (div_nonneg f₁.s22_pos.le f₁.det_pos.le)
    have hden_pos : 0 < sqrtU T (f₁.s22 * f₁.det) := sqrtU_pos T (mul_pos f₁.s22_pos f₁.det_pos)
    have hmul : a' * sqrtU T (f₁.s22 * f₁.det) = f₁.s22 := by
      have hsq : (a' * sqrtU T (f₁.s22 * f₁.det)) ^ 2 = f₁.s22 ^ 2 := by
        rw [mul_pow, ha'_sq, sqrtU_sq T (mul_nonneg f₁.s22_pos.le f₁.det_pos.le)]
        field_simp [f₁.det_pos.ne']
      have hprod : 0 < a' * sqrtU T (f₁.s22 * f₁.det) := mul_pos ha'_pos hden_pos
      nlinarith only [hsq, hprod, f₁.s22_pos]
    have hB1 : B * f₁.s22 = a' * (b * f₁.s22 - f₁.s12 * d) := by
      dsimp only [B]
      have h1 : b' * f₁.s22 = -f₁.s12 * a' := by
        dsimp only [b']; rw [div_mul_eq_mul_div, div_eq_iff hden_pos.ne']; linear_combination -f₁.s12 * hmul.symm
      have : (a' * b + b' * d) * f₁.s22 = a' * b * f₁.s22 + (b' * f₁.s22) * d := by ring
      rw [this, h1]; ring
    have hB2 : b * f₁.s22 - f₁.s12 * d = -e₁.s12 * a * d ^ 2 := by
      rw [hf1_s22, hf1_s12]; ring
    have hB3 : B * (e₁.s22 * d ^ 2) = -e₁.s12 * A * d ^ 2 := by
      rw [← hf1_s22, hB1, hB2]; dsimp only [A]; ring
    have hB4 : B * e₁.s22 = -e₁.s12 * A := by
      have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd_pos.ne'
      exact mul_right_cancel₀ hd2 (by linarith only [hB3])
    have hden1_pos : 0 < sqrtU T (e₁.s22 * e₁.det) := sqrtU_pos T (mul_pos e₁.s22_pos e₁.det_pos)
    have hmul1 : A * sqrtU T (e₁.s22 * e₁.det) = e₁.s22 := by
      have hsq : (A * sqrtU T (e₁.s22 * e₁.det)) ^ 2 = e₁.s22 ^ 2 := by
        rw [mul_pow, hA_eq, sqrtU_sq T (div_nonneg e₁.s22_pos.le e₁.det_pos.le),
          sqrtU_sq T (mul_nonneg e₁.s22_pos.le e₁.det_pos.le)]
        field_simp [e₁.det_pos.ne']
      have hprod : 0 < A * sqrtU T (e₁.s22 * e₁.det) := mul_pos hA_pos hden1_pos
      nlinarith only [hsq, hprod, e₁.s22_pos]
    rw [eq_div_iff hden1_pos.ne']
    have h1 : B * sqrtU T (e₁.s22 * e₁.det) * e₁.s22 = -e₁.s12 * e₁.s22 := by
      calc B * sqrtU T (e₁.s22 * e₁.det) * e₁.s22
          = (B * e₁.s22) * sqrtU T (e₁.s22 * e₁.det) := by ring
        _ = (-e₁.s12 * A) * sqrtU T (e₁.s22 * e₁.det) := by rw [hB4]
        _ = -e₁.s12 * (A * sqrtU T (e₁.s22 * e₁.det)) := by ring
        _ = -e₁.s12 * e₁.s22 := by rw [hmul1]
    exact mul_right_cancel₀ e₁.s22_pos.ne' h1
  have hTx_eq : Tx = -(A * e₁.cx + B * e₁.cy) := by
    dsimp only [Tx, tx', A, B]; rw [hf1_cx, hf1_cy]; ring
  have hTy_eq : Ty = -(D * e₁.cy) := by
    dsimp only [Ty, ty', D]; rw [hf1_cy]; ring
  apply ShapeEllipseU.ext
  · dsimp only [northNorm, affineMap]
    change a' * (a * e₀.cx + b * e₀.cy + tx) + b' * (0 * e₀.cx + d * e₀.cy + ty) + tx' =
      sqrtU T (e₁.s22 / e₁.det) * e₀.cx + (-e₁.s12 / sqrtU T (e₁.s22 * e₁.det)) * e₀.cy +
        -(sqrtU T (e₁.s22 / e₁.det) * e₁.cx + (-e₁.s12 / sqrtU T (e₁.s22 * e₁.det)) * e₁.cy)
    rw [← hA_eq, ← hB_eq, ← hTx_eq]; dsimp only [A, B, Tx]; ring
  · dsimp only [northNorm, affineMap]
    change 0 * (a * e₀.cx + b * e₀.cy + tx) + d' * (0 * e₀.cx + d * e₀.cy + ty) + ty' =
      0 * e₀.cx + (1 / sqrtU T e₁.s22) * e₀.cy + -(1 / sqrtU T e₁.s22 * e₁.cy)
    rw [← hD_eq, ← hTy_eq]; dsimp only [D, Ty]; ring
  · change (e₀.s11 * a ^ 2 + 2 * e₀.s12 * a * b + e₀.s22 * b ^ 2) * a' ^ 2 +
      2 * (e₀.s11 * a * 0 + e₀.s12 * (a * d + b * 0) + e₀.s22 * b * d) * a' * b' +
      (e₀.s11 * 0 ^ 2 + 2 * e₀.s12 * 0 * d + e₀.s22 * d ^ 2) * b' ^ 2 =
      e₀.s11 * (sqrtU T (e₁.s22 / e₁.det)) ^ 2 +
      2 * e₀.s12 * sqrtU T (e₁.s22 / e₁.det) * (-e₁.s12 / sqrtU T (e₁.s22 * e₁.det)) +
      e₀.s22 * (-e₁.s12 / sqrtU T (e₁.s22 * e₁.det)) ^ 2
    rw [← hA_eq, ← hB_eq]; dsimp only [A, B]; ring
  · change (e₀.s11 * a ^ 2 + 2 * e₀.s12 * a * b + e₀.s22 * b ^ 2) * a' * 0 +
      (e₀.s11 * a * 0 + e₀.s12 * (a * d + b * 0) + e₀.s22 * b * d) * (a' * d' + b' * 0) +
      (e₀.s11 * 0 ^ 2 + 2 * e₀.s12 * 0 * d + e₀.s22 * d ^ 2) * b' * d' =
      e₀.s11 * sqrtU T (e₁.s22 / e₁.det) * 0 +
      e₀.s12 * (sqrtU T (e₁.s22 / e₁.det) * (1 / sqrtU T e₁.s22) + (-e₁.s12 / sqrtU T (e₁.s22 * e₁.det)) * 0) +
      e₀.s22 * (-e₁.s12 / sqrtU T (e₁.s22 * e₁.det)) * (1 / sqrtU T e₁.s22)
    rw [← hA_eq, ← hB_eq, ← hD_eq]; dsimp only [A, B, D]; ring
  · change (e₀.s11 * a ^ 2 + 2 * e₀.s12 * a * b + e₀.s22 * b ^ 2) * 0 ^ 2 +
      2 * (e₀.s11 * a * 0 + e₀.s12 * (a * d + b * 0) + e₀.s22 * b * d) * 0 * d' +
      (e₀.s11 * 0 ^ 2 + 2 * e₀.s12 * 0 * d + e₀.s22 * d ^ 2) * d' ^ 2 =
      e₀.s11 * 0 ^ 2 + 2 * e₀.s12 * 0 * (1 / sqrtU T e₁.s22) + e₀.s22 * (1 / sqrtU T e₁.s22) ^ 2
    rw [← hD_eq]; dsimp only [D]; ring

/-- `R_π` (`rotate (piU T)`) commutes identically with `northNorm` and reverses dual coefficients. -/
lemma rotate_pi_northNorm_and_coeffs {T : UltraTree} (e₂ e₁ : ShapeEllipseU T) :
    (e₂.rotate (piU T)).northNorm (e₁.rotate (piU T)) = (e₂.northNorm e₁).rotate (piU T) ∧
    (e₁.rotate (piU T)).dualCoeff0 = e₁.dualCoeff4 ∧
    (e₁.rotate (piU T)).dualCoeff2 = e₁.dualCoeff2 ∧
    (e₁.rotate (piU T)).dualCoeff4 = e₁.dualCoeff0 := by
  have hcos : cosU T (piU T) = -1 := by
    simpa [cosU, piU, Real.cos_pi, map_neg, map_one] using lift1_ofReal Real.cos T Real.pi
  have hsin : sinU T (piU T) = 0 := by
    simpa [sinU, piU, Real.sin_pi, map_zero] using lift1_ofReal Real.sin T Real.pi
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ShapeEllipseU.ext <;>
      (dsimp only [northNorm, rotate, affineMap, det]; rw [hcos, hsin]; simp only [neg_zero,
        zero_mul, mul_zero, add_zero, zero_add, neg_mul, one_mul, mul_one, mul_neg, neg_neg,
        neg_one_sq]; try ring)
  · dsimp only [ShapeEllipseU.dualCoeff0, ShapeEllipseU.dualCoeff4, rotate, affineMap]
    rw [hcos, hsin]; ring
  · dsimp only [ShapeEllipseU.dualCoeff2, rotate, affineMap]
    rw [hcos, hsin]; ring
  · dsimp only [ShapeEllipseU.dualCoeff0, ShapeEllipseU.dualCoeff4, rotate, affineMap]
    rw [hcos, hsin]; ring

/-- Exact commutation of hyperbolic boost `g_ρ` and upper-triangular north-pole normalization `T_np`:
for every `e₁ ⊆ e₂ ⊆ unitDisk2DU T` and `ρ > 0`,
`(g_ρ e₂).northNorm (g_ρ e₁) = g_λ (e₂.northNorm e₁)` where
`λ = √((a - b (e₂.cy + √e₂.s22)) / (a - b (e₂.cy - √e₂.s22))) > 0` (`a = (ρ⁻¹+ρ)/2, b = (ρ⁻¹-ρ)/2`)! -/
lemma boost_northNorm_comm_lambda_pos {T : UltraTree} (e₂ : ShapeEllipseU T)
    (h2B : e₂.toSet ⊆ unitDisk2DU T) {ρ : T.carrier} (hρ : 0 < ρ) :
    let a := (ρ⁻¹ + ρ) / 2
    let b := (ρ⁻¹ - ρ) / 2
    0 < a - b * (e₂.cy + sqrtU T e₂.s22) ∧ 0 < a - b * (e₂.cy - sqrtU T e₂.s22) := by
  have h1 := (subset_iff_supportFn_le T e₂ (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, 1)
  have h2 := (subset_iff_supportFn_le T e₂ (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, -1)
  have hu1 : (unitDisk T).supportFn (0, 1) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
  have hu2 : (unitDisk T).supportFn (0, -1) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
  have hw1 : e₂.halfWidth (0, 1) = sqrtU T e₂.s22 := by simp [halfWidth, quadForm]
  have hw2 : e₂.halfWidth (0, -1) = sqrtU T e₂.s22 := by simp [halfWidth, quadForm]
  rw [hu1] at h1; rw [hu2] at h2
  simp only [supportFn, hw1, hw2, mul_zero, mul_one, mul_neg_one, zero_add] at h1 h2
  have hρinv : 0 < ρ⁻¹ := inv_pos.mpr hρ
  have hws : 0 < sqrtU T e₂.s22 := sqrtU_pos T e₂.s22_pos
  have hy_pos : ∀ y : T.carrier, -1 ≤ y → y ≤ 1 → 0 < (ρ⁻¹ + ρ) / 2 - (ρ⁻¹ - ρ) / 2 * y := fun y hlo hhi => by
    have heq : (ρ⁻¹ + ρ) / 2 - (ρ⁻¹ - ρ) / 2 * y = ((1 - y) / 2) * ρ⁻¹ + ((1 + y) / 2) * ρ := by ring
    rw [heq]; by_cases hy : y ≤ 0 <;> nlinarith only [hy, hlo, hhi, hρ, hρinv]
  exact ⟨hy_pos (e₂.cy + sqrtU T e₂.s22) (by linarith) (by linarith),
         hy_pos (e₂.cy - sqrtU T e₂.s22) (by linarith) (by linarith)⟩

private lemma shapeEllipse_eq_of_toSet_eq {e₁ e₂ : ShapeEllipse} (h : e₁.toSet = e₂.toSet) : e₁ = e₂ := by
  have hsf : ∀ v : ℝ × ℝ, e₁.supportFn v = e₂.supportFn v := fun v =>
    le_antisymm ((ShapeEllipse.subset_iff_supportFn_le e₁ e₂).mp (le_of_eq h) v)
      ((ShapeEllipse.subset_iff_supportFn_le e₂ e₁).mp (le_of_eq h.symm) v)
  have hcx : e₁.cx = e₂.cx := by
    have h1 := hsf (1, 0); have h2 := hsf (-1, 0)
    simp only [ShapeEllipse.supportFn, ShapeEllipse.halfWidth] at h1 h2; norm_num at h1 h2; linarith
  have hcy : e₁.cy = e₂.cy := by
    have h1 := hsf (0, 1); have h2 := hsf (0, -1)
    simp only [ShapeEllipse.supportFn, ShapeEllipse.halfWidth] at h1 h2; norm_num at h1 h2; linarith
  have hq : ∀ v : ℝ × ℝ,
      e₁.s11 * v.1 ^ 2 + 2 * e₁.s12 * v.1 * v.2 + e₁.s22 * v.2 ^ 2 =
      e₂.s11 * v.1 ^ 2 + 2 * e₂.s12 * v.1 * v.2 + e₂.s22 * v.2 ^ 2 := fun v => by
    have h1 := hsf v; simp only [ShapeEllipse.supportFn, hcx, hcy] at h1
    have hw : e₁.halfWidth v = e₂.halfWidth v := by linarith
    have := congrArg (· ^ 2) hw; rwa [e₁.halfWidth_sq v, e₂.halfWidth_sq v] at this
  have hs11 : e₁.s11 = e₂.s11 := by have := hq (1, 0); linarith
  have hs22 : e₁.s22 = e₂.s22 := by have := hq (0, 1); linarith
  have hs12 : e₁.s12 = e₂.s12 := by have := hq (1, 1); linarith
  cases e₁; cases e₂; congr

private lemma shapeEllipse_affineMap_toSet (e : ShapeEllipse) (m11 m12 m21 m22 tx ty : ℝ)
    (hdetM : m11 * m22 - m12 * m21 ≠ 0) :
    (e.affineMap m11 m12 m21 m22 tx ty hdetM).toSet =
      (fun p : ℝ × ℝ => (m11 * p.1 + m12 * p.2 + tx, m21 * p.1 + m22 * p.2 + ty)) '' e.toSet := by
  set D := m11 * m22 - m12 * m21
  ext q
  simp only [Set.mem_image, ShapeEllipse.toSet, ellipseSet, Set.mem_setOf_eq, ShapeEllipse.affineMap_det]
  constructor
  · intro hq
    let p : ℝ × ℝ := ((m22 * (q.1 - tx) - m12 * (q.2 - ty)) / D, (-m21 * (q.1 - tx) + m11 * (q.2 - ty)) / D)
    refine ⟨p, ?_, by ext <;> dsimp only [p] <;> field_simp [hdetM] <;> dsimp only [D] <;> ring⟩
    have hdx : p.1 - e.cx = (m22 * (q.1 - (m11 * e.cx + m12 * e.cy + tx)) - m12 * (q.2 - (m21 * e.cx + m22 * e.cy + ty))) / D := by
      dsimp only [p]; field_simp [hdetM]; dsimp only [D]; ring
    have hdy : p.2 - e.cy = (-m21 * (q.1 - (m11 * e.cx + m12 * e.cy + tx)) + m11 * (q.2 - (m21 * e.cx + m22 * e.cy + ty))) / D := by
      dsimp only [p]; field_simp [hdetM]; dsimp only [D]; ring
    have heq : e.s22 / e.det * (p.1 - e.cx) ^ 2 + 2 * (-e.s12 / e.det) * (p.1 - e.cx) * (p.2 - e.cy) + e.s11 / e.det * (p.2 - e.cy) ^ 2 =
        (e.affineMap m11 m12 m21 m22 tx ty hdetM).s22 / (D ^ 2 * e.det) * (q.1 - (e.affineMap m11 m12 m21 m22 tx ty hdetM).cx) ^ 2 +
        2 * (-(e.affineMap m11 m12 m21 m22 tx ty hdetM).s12 / (D ^ 2 * e.det)) * (q.1 - (e.affineMap m11 m12 m21 m22 tx ty hdetM).cx) *
          (q.2 - (e.affineMap m11 m12 m21 m22 tx ty hdetM).cy) +
        (e.affineMap m11 m12 m21 m22 tx ty hdetM).s11 / (D ^ 2 * e.det) * (q.2 - (e.affineMap m11 m12 m21 m22 tx ty hdetM).cy) ^ 2 := by
      rw [hdx, hdy]; dsimp only [ShapeEllipse.affineMap]; field_simp [hdetM, e.hdet.ne']; ring
    linarith
  · rintro ⟨p, hp, rfl⟩
    have heq : (e.affineMap m11 m12 m21 m22 tx ty hdetM).s22 / (D ^ 2 * e.det) *
          (m11 * p.1 + m12 * p.2 + tx - (e.affineMap m11 m12 m21 m22 tx ty hdetM).cx) ^ 2 +
        2 * (-(e.affineMap m11 m12 m21 m22 tx ty hdetM).s12 / (D ^ 2 * e.det)) *
          (m11 * p.1 + m12 * p.2 + tx - (e.affineMap m11 m12 m21 m22 tx ty hdetM).cx) *
          (m21 * p.1 + m22 * p.2 + ty - (e.affineMap m11 m12 m21 m22 tx ty hdetM).cy) +
        (e.affineMap m11 m12 m21 m22 tx ty hdetM).s11 / (D ^ 2 * e.det) *
          (m21 * p.1 + m22 * p.2 + ty - (e.affineMap m11 m12 m21 m22 tx ty hdetM).cy) ^ 2 =
        e.s22 / e.det * (p.1 - e.cx) ^ 2 + 2 * (-e.s12 / e.det) * (p.1 - e.cx) * (p.2 - e.cy) + e.s11 / e.det * (p.2 - e.cy) ^ 2 := by
      dsimp only [ShapeEllipse.affineMap]; field_simp [hdetM, e.hdet.ne']; dsimp only [D]; ring
    linarith

set_option maxHeartbeats 1600000 in
lemma boost_northNorm_comm : (T : UltraTree) → ∀ (e₁ e₂ : ShapeEllipseU T) (ρ : T.carrier)
    (h12 : e₁.toSet ⊆ e₂.toSet) (h2B : e₂.toSet ⊆ unitDisk2DU T) (hρ : 0 < ρ),
    let a := (ρ⁻¹ + ρ) / 2
    let b := (ρ⁻¹ - ρ) / 2
    let Dp := a - b * (e₂.cy + sqrtU T e₂.s22)
    let Dm := a - b * (e₂.cy - sqrtU T e₂.s22)
    let lam := sqrtU T (Dp / Dm)
    (boostShapeEllipseU e₂ ρ h2B hρ).northNorm (boostShapeEllipseU e₁ ρ (h12.trans h2B) hρ) =
      boostShapeEllipseU (e₂.northNorm e₁) lam
        (by rw [← e₂.northNorm_self]; exact (northNorm_subset_iff e₂ e₁ e₂).mpr h12)
        (sqrtU_pos T (div_pos (boost_northNorm_comm_lambda_pos e₂ h2B hρ).1
          (boost_northNorm_comm_lambda_pos e₂ h2B hρ).2))
  | .real, e₁, e₂, ρ, h12, h2B, hρ => by
      let ρR : ℝ := ρ
      have hρR : 0 < ρR := hρ
      let e₁R : ShapeEllipse := e₁.toRealEllipse
      let e₂R : ShapeEllipse := e₂.toRealEllipse
      have h12R : e₁R.toSet ⊆ e₂R.toSet := h12
      have h2BR : e₂R.toSet ⊆ unitDisk2D := h2B
      set a := (ρR⁻¹ + ρR) / 2
      set b := (ρR⁻¹ - ρR) / 2
      set s2 := Real.sqrt e₂R.s22
      have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr e₂R.s22_pos
      have hs2_sq : s2 ^ 2 = e₂R.s22 := Real.sq_sqrt e₂R.s22_pos.le
      set yp := e₂R.cy + s2
      set ym := e₂R.cy - s2
      set Dp := a - b * yp
      set Dm := a - b * ym
      have hDp_pos : 0 < Dp := (boost_northNorm_comm_lambda_pos e₂ h2B hρ).1
      have hDm_pos : 0 < Dm := (boost_northNorm_comm_lambda_pos e₂ h2B hρ).2
      set lam := Real.sqrt (Dp / Dm)
      have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos hDp_pos hDm_pos)
      have hlam_sq : lam ^ 2 = Dp / Dm := Real.sq_sqrt (div_nonneg hDp_pos.le hDm_pos.le)
      set aL := (lam⁻¹ + lam) / 2
      set bL := (lam⁻¹ - lam) / 2
      set e₂' := EllipseOrders.Proofs.DualQuartic.boostShapeEllipse e₂R ρR h2BR hρR
      set e₁' := EllipseOrders.Proofs.DualQuartic.boostShapeEllipse e₁R ρR (h12R.trans h2BR) hρR
      have he₂'_set : e₂'.toSet = boostPoint ρR '' e₂R.toSet :=
        EllipseOrders.Proofs.DualQuartic.boostShapeEllipse_toSet e₂R ρR h2BR hρR
      have he₁'_set : e₁'.toSet = boostPoint ρR '' e₁R.toSet :=
        EllipseOrders.Proofs.DualQuartic.boostShapeEllipse_toSet e₁R ρR (h12R.trans h2BR) hρR
      have hab : a ^ 2 - b ^ 2 = 1 := by dsimp only [a, b]; field_simp [hρR.ne']; ring
      have habL : aL ^ 2 - bL ^ 2 = 1 := by dsimp only [aL, bL]; field_simp [hlam_pos.ne']; ring
      -- Exact northNorm linear map `T₂` and inverse `T₂⁻¹`
      set m11 := Real.sqrt (e₂R.s22 / e₂R.det)
      set m12 := -e₂R.s12 / Real.sqrt (e₂R.s22 * e₂R.det)
      set m22 := 1 / s2
      set tx := -(m11 * e₂R.cx + m12 * e₂R.cy)
      set ty := -(m22 * e₂R.cy)
      set T₂ : ℝ × ℝ → ℝ × ℝ := fun p => (m11 * p.1 + m12 * p.2 + tx, m22 * p.2 + ty)
      set T₂inv : ℝ × ℝ → ℝ × ℝ := fun p =>
        (e₂R.cx + Real.sqrt (e₂R.det / e₂R.s22) * p.1 + (e₂R.s12 / s2) * p.2, e₂R.cy + s2 * p.2)
      have hm11_pos : 0 < m11 := Real.sqrt_pos.mpr (div_pos e₂R.s22_pos e₂R.hdet)
      have hdet_s2_pos : 0 < Real.sqrt (e₂R.det / e₂R.s22) := Real.sqrt_pos.mpr (div_pos e₂R.hdet e₂R.s22_pos)
      have hdet_pos : 0 < e₂R.det := e₂R.hdet
      have hm11_inv : m11 * Real.sqrt (e₂R.det / e₂R.s22) = 1 := by
        dsimp only [m11]
        rw [← Real.sqrt_mul (div_nonneg e₂R.s22_pos.le hdet_pos.le)]
        have : e₂R.s22 / e₂R.det * (e₂R.det / e₂R.s22) = 1 := by
          field_simp [e₂R.s22_pos.ne', hdet_pos.ne']
        rw [this, Real.sqrt_one]
      have hm12_s2 : m11 * (e₂R.s12 / s2) + m12 * s2 = 0 := by
        have hmul : m11 * Real.sqrt (e₂R.s22 * e₂R.det) = e₂R.s22 := by
          dsimp only [m11]
          rw [← Real.sqrt_mul (div_nonneg e₂R.s22_pos.le hdet_pos.le)]
          have : e₂R.s22 / e₂R.det * (e₂R.s22 * e₂R.det) = e₂R.s22 ^ 2 := by
            field_simp [hdet_pos.ne']
          rw [this, Real.sqrt_sq e₂R.s22_pos.le]
        have hden : Real.sqrt (e₂R.s22 * e₂R.det) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos e₂R.s22_pos e₂R.hdet)).ne'
        dsimp only [m12]; field_simp [hs2_pos.ne', hden]
        calc e₂R.s12 * (m11 * Real.sqrt (e₂R.s22 * e₂R.det) + -s2 ^ 2)
            = e₂R.s12 * (e₂R.s22 - e₂R.s22) := by rw [hmul, hs2_sq]; ring
          _ = s2 * Real.sqrt (e₂R.s22 * e₂R.det) * 0 := by ring
      have hT₂_inv : ∀ p : ℝ × ℝ, T₂ (T₂inv p) = p := fun p => by
        ext <;> dsimp only [T₂, T₂inv, tx, ty, m22]
        · calc m11 * (e₂R.cx + Real.sqrt (e₂R.det / e₂R.s22) * p.1 + e₂R.s12 / s2 * p.2) +
              m12 * (e₂R.cy + s2 * p.2) + -(m11 * e₂R.cx + m12 * e₂R.cy)
              = (m11 * Real.sqrt (e₂R.det / e₂R.s22)) * p.1 + (m11 * (e₂R.s12 / s2) + m12 * s2) * p.2 := by ring
            _ = p.1 := by rw [hm11_inv, hm12_s2]; ring
        · field_simp [hs2_pos.ne']; ring
      have hT₂_inv' : ∀ p : ℝ × ℝ, T₂inv (T₂ p) = p := fun p => by
        have h1 : T₂ (T₂inv (T₂ p)) = T₂ p := hT₂_inv (T₂ p)
        have h2 : (T₂inv (T₂ p)).2 = p.2 := by
          have := congrArg Prod.snd h1; dsimp only [T₂, ty, m22] at this
          have hm22_ne : (1 / s2 : ℝ) ≠ 0 := by positivity
          exact mul_left_cancel₀ hm22_ne (by linarith)
        have h3 : (T₂inv (T₂ p)).1 = p.1 := by
          have := congrArg Prod.fst h1; dsimp only [T₂, tx] at this; rw [h2] at this
          exact mul_left_cancel₀ hm11_pos.ne' (by linarith)
        exact Prod.ext h3 h2
      have hT₂_e₂ : ∀ q : ℝ × ℝ, q ∈ unitDisk2D ↔ T₂inv q ∈ e₂R.toSet := fun q => by
        have hset : (e₂R.northNorm e₂R).toSet = T₂ '' e₂R.toSet := by
          dsimp only [ShapeEllipse.northNorm]; rw [shapeEllipse_affineMap_toSet]; congr 1
          ext p; dsimp only [T₂, m11, m12, m22, tx, ty, s2]; ring
        rw [← e₂R.northNorm_self, hset]
        constructor
        · rintro ⟨p, hp, rfl⟩; rwa [hT₂_inv']
        · intro h; exact ⟨T₂inv q, h, hT₂_inv q⟩
      -- Exact northNorm linear map `T₂'` of `e₂'`
      set m11' := Real.sqrt (e₂'.s22 / e₂'.det)
      set m12' := -e₂'.s12 / Real.sqrt (e₂'.s22 * e₂'.det)
      set m22' := 1 / Real.sqrt e₂'.s22
      set tx' := -(m11' * e₂'.cx + m12' * e₂'.cy)
      set ty' := -(m22' * e₂'.cy)
      set T₂' : ℝ × ℝ → ℝ × ℝ := fun p => (m11' * p.1 + m12' * p.2 + tx', m22' * p.2 + ty')
      have hT₂'_set : ∀ e : ShapeEllipse, (e₂'.northNorm e).toSet = T₂' '' e.toSet := fun e => by
        dsimp only [ShapeEllipse.northNorm]; rw [shapeEllipse_affineMap_toSet]; congr 1
        ext p; dsimp only [T₂', m11', m12', m22', tx', ty']; ring
      have hT₂'_e₂' : ∀ q : ℝ × ℝ, q ∈ unitDisk2D → T₂' (boostPoint ρR (T₂inv q)) ∈ unitDisk2D := fun q hq => by
        rw [← e₂'.northNorm_self, hT₂'_set]
        exact ⟨boostPoint ρR (T₂inv q), by rw [he₂'_set]; exact ⟨T₂inv q, (hT₂_e₂ q).mp hq, rfl⟩, rfl⟩
      -- Compute `e₂'.cy` and `√e₂'.s22` from `max`/`min` of `y'` on `e₂'`!
      have he₂'_y : e₂'.cy + Real.sqrt e₂'.s22 = (a * yp - b) / Dp ∧
          e₂'.cy - Real.sqrt e₂'.s22 = (a * ym - b) / Dm := by
        have hmon : ∀ y1 y2 : ℝ, -1 ≤ y1 → y1 ≤ y2 → y2 ≤ 1 →
            (a * y1 - b) / (a - b * y1) ≤ (a * y2 - b) / (a - b * y2) := fun y1 y2 hlo hle hhi => by
          have hd1 : 0 < a - b * y1 := by
            have : a - b * y1 = ((1 - y1) / 2) * ρR⁻¹ + ((1 + y1) / 2) * ρR := by dsimp only [a, b]; ring
            rw [this]; have hinv := inv_pos.mpr hρR; by_cases hy : y1 ≤ 0 <;> nlinarith only [hy, hlo, hle, hhi, hρR, hinv]
          have hd2 : 0 < a - b * y2 := by
            have : a - b * y2 = ((1 - y2) / 2) * ρR⁻¹ + ((1 + y2) / 2) * ρR := by dsimp only [a, b]; ring
            rw [this]; have hinv := inv_pos.mpr hρR; by_cases hy : y2 ≤ 0 <;> nlinarith only [hy, hlo, hle, hhi, hρR, hinv]
          rw [div_le_div_iff₀ hd1 hd2]
          nlinarith only [hab, hle]
        have hsup_p : e₂'.supportFn (0, 1) = (a * yp - b) / Dp := by
          apply le_antisymm
          · obtain ⟨q, hq, hdotq⟩ := e₂'.exists_support_point (u := (0, 1)) (by norm_num)
            rw [he₂'_set] at hq; rcases hq with ⟨p, hp, rfl⟩
            have hpq := (hT₂_e₂ (T₂ p)).mpr (by rwa [hT₂_inv'])
            have hpy_le : p.2 ≤ yp := by
              have hq2 : (T₂ p).2 ≤ 1 := by have : (T₂ p).1 ^ 2 + (T₂ p).2 ^ 2 ≤ 1 := hpq; nlinarith [sq_nonneg (T₂ p).1]
              have heq : p.2 = e₂R.cy + s2 * (T₂ p).2 := by dsimp only [T₂, ty, m22]; field_simp [hs2_pos.ne']; ring
              rw [heq]; dsimp only [yp]; nlinarith
            have hpy_lo : -1 ≤ p.2 := by have : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := h2BR hp; nlinarith [sq_nonneg p.1]
            have hyp_hi : yp ≤ 1 := by
              have hp1 := h2BR ((hT₂_e₂ (0, 1)).mp (by simp [unitDisk2D]))
              have h1 : (T₂inv (0, 1)).2 = yp := by dsimp only [T₂inv, yp]; ring
              have hsq : (T₂inv (0, 1)).1 ^ 2 + (T₂inv (0, 1)).2 ^ 2 ≤ 1 := hp1
              rw [h1] at hsq; nlinarith only [hsq, sq_nonneg (T₂inv (0, 1)).1]
            have hle := hmon p.2 yp hpy_lo hpy_le hyp_hi
            simp only [zero_mul, one_mul, zero_add] at hdotq
            rw [← hdotq]; simpa [boostPoint, a, b, Dp] using hle
          · have hmem : boostPoint ρR (T₂inv (0, 1)) ∈ e₂'.toSet := by
              rw [he₂'_set]; exact ⟨T₂inv (0, 1), (hT₂_e₂ (0, 1)).mp (by simp [unitDisk2D]), rfl⟩
            have hle := e₂'.dot_le_supportFn hmem (0, 1)
            have h2 : (boostPoint ρR (T₂inv (0, 1))).2 = (a * yp - b) / Dp := by
              dsimp only [boostPoint, T₂inv, yp, Dp, a, b]; ring
            simpa [h2] using hle
        have hsup_m : e₂'.supportFn (0, -1) = -((a * ym - b) / Dm) := by
          apply le_antisymm
          · obtain ⟨q, hq, hdotq⟩ := e₂'.exists_support_point (u := (0, -1)) (by norm_num)
            rw [he₂'_set] at hq; rcases hq with ⟨p, hp, rfl⟩
            have hpq := (hT₂_e₂ (T₂ p)).mpr (by rwa [hT₂_inv'])
            have hpy_ge : ym ≤ p.2 := by
              have hq2 : -1 ≤ (T₂ p).2 := by have : (T₂ p).1 ^ 2 + (T₂ p).2 ^ 2 ≤ 1 := hpq; nlinarith [sq_nonneg (T₂ p).1]
              have heq : p.2 = e₂R.cy + s2 * (T₂ p).2 := by dsimp only [T₂, ty, m22]; field_simp [hs2_pos.ne']; ring
              rw [heq]; dsimp only [ym]; nlinarith
            have hpy_hi : p.2 ≤ 1 := by have : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := h2BR hp; nlinarith [sq_nonneg p.1]
            have hym_lo : -1 ≤ ym := by
              have hp1 := h2BR ((hT₂_e₂ (0, -1)).mp (by simp [unitDisk2D]))
              have h1 : (T₂inv (0, -1)).2 = ym := by dsimp only [T₂inv, ym]; ring
              have hsq : (T₂inv (0, -1)).1 ^ 2 + (T₂inv (0, -1)).2 ^ 2 ≤ 1 := hp1
              rw [h1] at hsq; nlinarith only [hsq, sq_nonneg (T₂inv (0, -1)).1]
            have hle := hmon ym p.2 hym_lo hpy_ge hpy_hi
            simp only [zero_mul, neg_one_mul, zero_add] at hdotq
            rw [← hdotq]; dsimp only [boostPoint, a, b, Dm] at hle ⊢; linarith
          · have hmem : boostPoint ρR (T₂inv (0, -1)) ∈ e₂'.toSet := by
              rw [he₂'_set]; exact ⟨T₂inv (0, -1), (hT₂_e₂ (0, -1)).mp (by simp [unitDisk2D]), rfl⟩
            have hle := e₂'.dot_le_supportFn hmem (0, -1)
            have h2 : (boostPoint ρR (T₂inv (0, -1))).2 = (a * ym - b) / Dm := by
              dsimp only [boostPoint, T₂inv, ym, Dm, a, b]; ring
            simpa [h2] using hle
        have hw1 : e₂'.supportFn (0, 1) = e₂'.cy + Real.sqrt e₂'.s22 := by
          simp [ShapeEllipse.supportFn, ShapeEllipse.halfWidth]
        have hw2 : e₂'.supportFn (0, -1) = -e₂'.cy + Real.sqrt e₂'.s22 := by
          simp [ShapeEllipse.supportFn, ShapeEllipse.halfWidth]
        exact ⟨by linarith, by linarith⟩
      -- Exact point identity `T₂' (boostPoint ρR (T₂inv q)) = boostPoint lam q` for all `q ∈ B²`!
      have hpt_y : ∀ q : ℝ × ℝ, q ∈ unitDisk2D → (T₂' (boostPoint ρR (T₂inv q))).2 = (boostPoint lam q).2 := fun q hq => by
        have hq2 : -1 ≤ q.2 ∧ q.2 ≤ 1 := by
          have : q.1 ^ 2 + q.2 ^ 2 ≤ 1 := hq; constructor <;> nlinarith [sq_nonneg q.1]
        set Y := e₂R.cy + s2 * q.2
        have hY_den : a - b * Y = Real.sqrt (Dp * Dm) * (aL - bL * q.2) := by
          have h1 : a - b * Y = ((1 + q.2) / 2) * Dp + ((1 - q.2) / 2) * Dm := by dsimp only [Y, Dp, Dm, yp, ym]; ring
          have h2 : aL - bL * q.2 = ((1 + q.2) / 2) * lam + ((1 - q.2) / 2) * lam⁻¹ := by dsimp only [aL, bL]; ring
          have hmul1 : Real.sqrt (Dp * Dm) * lam = Dp := by
            rw [← Real.sqrt_mul (mul_nonneg hDp_pos.le hDm_pos.le)]
            have : Dp * Dm * (Dp / Dm) = Dp ^ 2 := by field_simp [hDm_pos.ne']
            rw [this, Real.sqrt_sq hDp_pos.le]
          have hmul2 : Real.sqrt (Dp * Dm) * lam⁻¹ = Dm := by
            have : lam⁻¹ = Real.sqrt (Dm / Dp) := by
              rw [← Real.sqrt_inv, inv_div]
            rw [this, ← Real.sqrt_mul (mul_nonneg hDp_pos.le hDm_pos.le)]
            have : Dp * Dm * (Dm / Dp) = Dm ^ 2 := by field_simp [hDp_pos.ne']
            rw [this, Real.sqrt_sq hDm_pos.le]
          rw [h1, h2]; linear_combination ((1 + q.2) / 2) * hmul1.symm + ((1 - q.2) / 2) * hmul2.symm
        have hdenL_pos : 0 < aL - bL * q.2 := by
          have : aL - bL * q.2 = ((1 + q.2) / 2) * lam + ((1 - q.2) / 2) * lam⁻¹ := by dsimp only [aL, bL]; ring
          rw [this]; have hinv := inv_pos.mpr hlam_pos; by_cases hy : q.2 ≤ 0 <;> nlinarith only [hy, hq2.1, hq2.2, hlam_pos, hinv]
        have hden_pos : 0 < a - b * Y := by rw [hY_den]; positivity
        have hcy' : e₂'.cy = ((a * yp - b) / Dp + (a * ym - b) / Dm) / 2 := by linarith [he₂'_y.1, he₂'_y.2]
        have hr' : Real.sqrt e₂'.s22 = ((a * yp - b) / Dp - (a * ym - b) / Dm) / 2 := by linarith [he₂'_y.1, he₂'_y.2]
        have hr'_eq : Real.sqrt e₂'.s22 = s2 / (Dp * Dm) := by
          rw [hr']; field_simp [hDp_pos.ne', hDm_pos.ne']
          have hdiff : (a * yp - b) * Dm - Dp * (a * ym - b) = (a ^ 2 - b ^ 2) * (yp - ym) := by dsimp only [Dp, Dm]; ring
          rw [hdiff, hab]; dsimp only [yp, ym]; ring
        have hnum : (a * Y - b) / (a - b * Y) - e₂'.cy =
            s2 * (((1 + q.2) / 2) * Dp - ((1 - q.2) / 2) * Dm) / (Dp * Dm * (a - b * Y)) := by
          have hid : 2 * (a * Y - b) * Dp * Dm - ((a * yp - b) * Dm + (a * ym - b) * Dp) * (a - b * Y) =
              (a ^ 2 - b ^ 2) * ((Y - ym) * Dp - (yp - Y) * Dm) := by dsimp only [Dp, Dm]; ring
          have hid2 : (Y - ym) * Dp - (yp - Y) * Dm = 2 * s2 * (((1 + q.2) / 2) * Dp - ((1 - q.2) / 2) * Dm) := by
            dsimp only [Y, yp, ym]; ring
          rw [hab, one_mul, hid2] at hid
          rw [hcy']
          have hden3 : 2 * Dp * Dm * (a - b * Y) ≠ 0 := by positivity
          apply mul_right_cancel₀ hden3
          have hL : ((a * Y - b) / (a - b * Y) - ((a * yp - b) / Dp + (a * ym - b) / Dm) / 2) *
              (2 * Dp * Dm * (a - b * Y)) =
              2 * (a * Y - b) * Dp * Dm - ((a * yp - b) * Dm + (a * ym - b) * Dp) * (a - b * Y) := by
            have hL1 : (a * Y - b) / (a - b * Y) * (2 * Dp * Dm * (a - b * Y)) = 2 * (a * Y - b) * Dp * Dm := by
              calc (a * Y - b) / (a - b * Y) * (2 * Dp * Dm * (a - b * Y))
                  = (a * Y - b) * (2 * Dp * Dm) * ((a - b * Y) / (a - b * Y)) := by ring
                _ = 2 * (a * Y - b) * Dp * Dm := by rw [div_self hden_pos.ne']; ring
            have hL2 : ((a * yp - b) / Dp + (a * ym - b) / Dm) / 2 * (2 * Dp * Dm * (a - b * Y)) =
                ((a * yp - b) * Dm + (a * ym - b) * Dp) * (a - b * Y) := by
              field_simp [hDp_pos.ne', hDm_pos.ne']
            rw [sub_mul, hL1, hL2]
          have hR : s2 * (((1 + q.2) / 2) * Dp - ((1 - q.2) / 2) * Dm) / (Dp * Dm * (a - b * Y)) *
              (2 * Dp * Dm * (a - b * Y)) =
              2 * s2 * (((1 + q.2) / 2) * Dp - ((1 - q.2) / 2) * Dm) := by
            field_simp [hDp_pos.ne', hDm_pos.ne', hden_pos.ne']
          rw [hL, hR, hid]
        have hnum2 : ((1 + q.2) / 2) * Dp - ((1 - q.2) / 2) * Dm = Real.sqrt (Dp * Dm) * (aL * q.2 - bL) := by
          have h1 : aL * q.2 - bL = ((1 + q.2) / 2) * lam - ((1 - q.2) / 2) * lam⁻¹ := by dsimp only [aL, bL]; ring
          have hmul1 : Real.sqrt (Dp * Dm) * lam = Dp := by
            rw [← Real.sqrt_mul (mul_nonneg hDp_pos.le hDm_pos.le)]
            have : Dp * Dm * (Dp / Dm) = Dp ^ 2 := by field_simp [hDm_pos.ne']
            rw [this, Real.sqrt_sq hDp_pos.le]
          have hmul2 : Real.sqrt (Dp * Dm) * lam⁻¹ = Dm := by
            have : lam⁻¹ = Real.sqrt (Dm / Dp) := by rw [← Real.sqrt_inv, inv_div]
            rw [this, ← Real.sqrt_mul (mul_nonneg hDp_pos.le hDm_pos.le)]
            have : Dp * Dm * (Dm / Dp) = Dm ^ 2 := by field_simp [hDp_pos.ne']
            rw [this, Real.sqrt_sq hDm_pos.le]
          rw [h1]; linear_combination ((1 + q.2) / 2) * hmul1.symm - ((1 - q.2) / 2) * hmul2.symm
        change m22' * ((a * Y - b) / (a - b * Y)) + ty' = (aL * q.2 - bL) / (aL - bL * q.2)
        have hrewrite : m22' * ((a * Y - b) / (a - b * Y)) + ty' = ((a * Y - b) / (a - b * Y) - e₂'.cy) / Real.sqrt e₂'.s22 := by
          dsimp only [m22', ty']; ring
        rw [hrewrite, hnum, hnum2, hr'_eq, hY_den]
        have hsq_pos : 0 < Real.sqrt (Dp * Dm) := Real.sqrt_pos.mpr (mul_pos hDp_pos hDm_pos)
        field_simp [hs2_pos.ne', hDp_pos.ne', hDm_pos.ne', hsq_pos.ne', hdenL_pos.ne']
      have hpt_x : ∀ q : ℝ × ℝ, q ∈ unitDisk2D → (T₂' (boostPoint ρR (T₂inv q))).1 = (boostPoint lam q).1 := by
        -- Write `(T₂' (boostPoint ρR (T₂inv q))).1 = (P * q.1 + Q * q.2 + R) / (aL - bL * q.2)`!
        set S := Real.sqrt (Dp * Dm)
        have hS_pos : 0 < S := Real.sqrt_pos.mpr (mul_pos hDp_pos hDm_pos)
        set P := m11' * Real.sqrt (e₂R.det / e₂R.s22) / S
        set Q := (m11' * (e₂R.s12 / s2) + m12' * (a * s2) + tx' * (-b * s2)) / S
        set R := (m11' * e₂R.cx + m12' * (a * e₂R.cy - b) + tx' * (a - b * e₂R.cy)) / S
        have hlin : ∀ q : ℝ × ℝ, q ∈ unitDisk2D →
            (T₂' (boostPoint ρR (T₂inv q))).1 = (P * q.1 + Q * q.2 + R) / (aL - bL * q.2) := fun q hq => by
          have hq2 : -1 ≤ q.2 ∧ q.2 ≤ 1 := by
            have : q.1 ^ 2 + q.2 ^ 2 ≤ 1 := hq; constructor <;> nlinarith [sq_nonneg q.1]
          set Y := e₂R.cy + s2 * q.2
          have hY_den : a - b * Y = S * (aL - bL * q.2) := by
            have h1 : a - b * Y = ((1 + q.2) / 2) * Dp + ((1 - q.2) / 2) * Dm := by dsimp only [Y, Dp, Dm, yp, ym]; ring
            have h2 : aL - bL * q.2 = ((1 + q.2) / 2) * lam + ((1 - q.2) / 2) * lam⁻¹ := by dsimp only [aL, bL]; ring
            have hmul1 : S * lam = Dp := by
              dsimp only [S]; rw [← Real.sqrt_mul (mul_nonneg hDp_pos.le hDm_pos.le)]
              have : Dp * Dm * (Dp / Dm) = Dp ^ 2 := by field_simp [hDm_pos.ne']
              rw [this, Real.sqrt_sq hDp_pos.le]
            have hmul2 : S * lam⁻¹ = Dm := by
              have : lam⁻¹ = Real.sqrt (Dm / Dp) := by rw [← Real.sqrt_inv, inv_div]
              dsimp only [S]; rw [this, ← Real.sqrt_mul (mul_nonneg hDp_pos.le hDm_pos.le)]
              have : Dp * Dm * (Dm / Dp) = Dm ^ 2 := by field_simp [hDp_pos.ne']
              rw [this, Real.sqrt_sq hDm_pos.le]
            rw [h1, h2]; linear_combination ((1 + q.2) / 2) * hmul1.symm + ((1 - q.2) / 2) * hmul2.symm
          have hdenL_pos : 0 < aL - bL * q.2 := by
            have : aL - bL * q.2 = ((1 + q.2) / 2) * lam + ((1 - q.2) / 2) * lam⁻¹ := by dsimp only [aL, bL]; ring
            rw [this]; have hinv := inv_pos.mpr hlam_pos; by_cases hy : q.2 ≤ 0 <;> nlinarith only [hy, hq2.1, hq2.2, hlam_pos, hinv]
          have hden_pos : 0 < a - b * Y := by rw [hY_den]; positivity
          change m11' * ((e₂R.cx + Real.sqrt (e₂R.det / e₂R.s22) * q.1 + e₂R.s12 / s2 * q.2) / (a - b * Y)) +
            m12' * ((a * Y - b) / (a - b * Y)) + tx' = (P * q.1 + Q * q.2 + R) / (aL - bL * q.2)
          have hnum_eq : m11' * (e₂R.cx + Real.sqrt (e₂R.det / e₂R.s22) * q.1 + e₂R.s12 / s2 * q.2) +
              m12' * (a * Y - b) + tx' * (a - b * Y) = S * (P * q.1 + Q * q.2 + R) := by
            dsimp only [P, Q, R, Y]; field_simp [hS_pos.ne']; ring
          calc m11' * ((e₂R.cx + Real.sqrt (e₂R.det / e₂R.s22) * q.1 + e₂R.s12 / s2 * q.2) / (a - b * Y)) +
                m12' * ((a * Y - b) / (a - b * Y)) + tx'
              = (m11' * (e₂R.cx + Real.sqrt (e₂R.det / e₂R.s22) * q.1 + e₂R.s12 / s2 * q.2) +
                  m12' * (a * Y - b) + tx' * (a - b * Y)) / (a - b * Y) := by field_simp [hden_pos.ne']
            _ = (S * (P * q.1 + Q * q.2 + R)) / (S * (aL - bL * q.2)) := by rw [hnum_eq, hY_den]
            _ = (P * q.1 + Q * q.2 + R) / (aL - bL * q.2) := mul_div_mul_left _ _ hS_pos.ne'
        -- Plug `(0, 1)` and `(0, -1)` to get `Q = 0, R = 0`!
        have hQ_R_1 : Q + R = 0 := by
          have hmem := hT₂'_e₂' (0, 1) (by simp [unitDisk2D])
          have hy := hpt_y (0, 1) (by simp [unitDisk2D])
          have hy1 : (boostPoint lam (0, 1)).2 = 1 := by
            dsimp only [boostPoint]
            have hd : (lam⁻¹ + lam) / 2 - (lam⁻¹ - lam) / 2 * 1 ≠ 0 := by linarith only [hlam_pos]
            field_simp [hd]
          rw [hy1] at hy
          have hx0 : (T₂' (boostPoint ρR (T₂inv (0, 1)))).1 = 0 := by
            have : (T₂' (boostPoint ρR (T₂inv (0, 1)))).1 ^ 2 + (T₂' (boostPoint ρR (T₂inv (0, 1)))).2 ^ 2 ≤ 1 := hmem
            rw [hy] at this; nlinarith [sq_nonneg (T₂' (boostPoint ρR (T₂inv (0, 1)))).1]
          rw [hlin (0, 1) (by simp [unitDisk2D])] at hx0
          have hd : aL - bL * 1 ≠ 0 := by dsimp only [aL, bL]; linarith
          have := (div_eq_zero_iff.mp hx0).resolve_right hd; linarith
        have hQ_R_m1 : -Q + R = 0 := by
          have hmem := hT₂'_e₂' (0, -1) (by simp [unitDisk2D])
          have hy := hpt_y (0, -1) (by simp [unitDisk2D])
          have hym1 : (boostPoint lam (0, -1)).2 = -1 := by
            dsimp only [boostPoint]
            have hd : aL - bL * (-1) ≠ 0 := by dsimp only [aL, bL]; have := inv_pos.mpr hlam_pos; linarith
            field_simp [hd]; ring
          rw [hym1] at hy
          have hx0 : (T₂' (boostPoint ρR (T₂inv (0, -1)))).1 = 0 := by
            have : (T₂' (boostPoint ρR (T₂inv (0, -1)))).1 ^ 2 + (T₂' (boostPoint ρR (T₂inv (0, -1)))).2 ^ 2 ≤ 1 := hmem
            rw [hy] at this; nlinarith [sq_nonneg (T₂' (boostPoint ρR (T₂inv (0, -1)))).1]
          rw [hlin (0, -1) (by simp [unitDisk2D])] at hx0
          have hd : aL - bL * (-1) ≠ 0 := by dsimp only [aL, bL]; have := inv_pos.mpr hlam_pos; linarith
          have := (div_eq_zero_iff.mp hx0).resolve_right hd; linarith
        have hQ0 : Q = 0 := by linarith
        have hR0 : R = 0 := by linarith
        -- Compute `P = 1` from `(1, 0) ∈ B²` AND surjectivity of `T₂' ∘ boostPoint ρR ∘ T₂inv` onto `B²`!
        have hP_pos : 0 < P := by
          have hm11'_pos : 0 < m11' := Real.sqrt_pos.mpr (div_pos e₂'.s22_pos e₂'.hdet)
          exact div_pos (mul_pos hm11'_pos hdet_s2_pos) hS_pos
        have haL_pos : 0 < aL := by dsimp only [aL]; have := inv_pos.mpr hlam_pos; linarith
        have hP_le1 : P ≤ 1 := by
          have hmem := hT₂'_e₂' (1, 0) (by simp [unitDisk2D])
          have hy := hpt_y (1, 0) (by simp [unitDisk2D])
          have hx := hlin (1, 0) (by simp [unitDisk2D])
          have : (T₂' (boostPoint ρR (T₂inv (1, 0)))).1 ^ 2 + (T₂' (boostPoint ρR (T₂inv (1, 0)))).2 ^ 2 ≤ 1 := hmem
          rw [hx, hy, hQ0, hR0] at this
          dsimp only [boostPoint] at this
          have h1 : (P * 1 + 0 * 0 + 0) / (aL - bL * 0) = P / aL := by ring
          have h2 : (aL * 0 - bL) / (aL - bL * 0) = -bL / aL := by ring
          rw [h1, h2] at this
          have hsq : P ^ 2 + bL ^ 2 ≤ aL ^ 2 := by
            have := mul_le_mul_of_nonneg_right this (sq_nonneg aL)
            have hsimp : ((P / aL) ^ 2 + (-bL / aL) ^ 2) * aL ^ 2 = P ^ 2 + bL ^ 2 := by field_simp [haL_pos.ne']
            linarith only [this, hsimp]
          nlinarith only [hsq, habL, hP_pos]
        have hP_ge1 : 1 ≤ P := by
          -- `(1 / aL, -bL / aL) ∈ B²`, so it lies in `(e₂'.northNorm e₂').toSet = T₂' '' (boostPoint ρR '' (T₂inv '' B²))`!
          have hmemB : (1 / aL, -bL / aL) ∈ unitDisk2D := by
            show (1 / aL) ^ 2 + (-bL / aL) ^ 2 ≤ 1
            have : (1 / aL) ^ 2 + (-bL / aL) ^ 2 = (1 + bL ^ 2) / aL ^ 2 := by field_simp [haL_pos.ne']
            rw [this, div_le_one (sq_pos_of_pos haL_pos)]; linarith only [habL]
          rw [← e₂'.northNorm_self, hT₂'_set, he₂'_set] at hmemB
          rcases hmemB with ⟨_, ⟨p, hp, rfl⟩, hpeq⟩
          set q := T₂ p
          have hqB : q ∈ unitDisk2D := (hT₂_e₂ q).mpr (by rwa [hT₂_inv'])
          have hpeq' : T₂' (boostPoint ρR (T₂inv q)) = (1 / aL, -bL / aL) := by rwa [hT₂_inv']
          have hy := hpt_y q hqB; rw [hpeq'] at hy
          have hq2_zero : q.2 = 0 := by
            dsimp only [boostPoint] at hy
            have hd : aL - bL * q.2 ≠ 0 := by
              have hq2 : -1 ≤ q.2 ∧ q.2 ≤ 1 := by
                have hqsq : q.1 ^ 2 + q.2 ^ 2 ≤ 1 := hqB
                constructor <;> nlinarith only [hqsq, sq_nonneg q.1]
              have hdeq : aL - bL * q.2 = ((1 + q.2) / 2) * lam + ((1 - q.2) / 2) * lam⁻¹ := by dsimp only [aL, bL]; ring
              have hinv := inv_pos.mpr hlam_pos
              have hpos : 0 < aL - bL * q.2 := by rw [hdeq]; by_cases hqs : q.2 ≤ 0 <;> nlinarith only [hqs, hq2.1, hq2.2, hlam_pos, hinv]
              exact hpos.ne'
            have h1 : -bL * (aL - bL * q.2) = (aL * q.2 - bL) * aL := (div_eq_div_iff haL_pos.ne' hd).mp hy
            nlinarith only [h1, habL]
          have hx := hlin q hqB; rw [hpeq', hQ0, hR0, hq2_zero] at hx
          have hx' : 1 / aL = P * q.1 / aL := by simpa using hx
          have hPq1 : P * q.1 = 1 := by
            have := congrArg (· * aL) hx'
            field_simp [haL_pos.ne'] at this; linarith only [this]
          have hq1_le : q.1 ≤ 1 := by
            have hqsq : q.1 ^ 2 + q.2 ^ 2 ≤ 1 := hqB
            rw [hq2_zero] at hqsq; nlinarith only [hqsq]
          nlinarith only [hPq1, hq1_le, hP_pos]
        have hP1 : P = 1 := le_antisymm hP_le1 hP_ge1
        intro q hq; rw [hlin q hq, hP1, hQ0, hR0]; dsimp only [boostPoint]; ring
      -- Conclude equality of sets and hence `ShapeEllipse`s!
      have hset_eq : (e₂'.northNorm e₁').toSet =
          (EllipseOrders.Proofs.DualQuartic.boostShapeEllipse (e₂R.northNorm e₁R) lam
            (by rw [← e₂R.northNorm_self]; exact (ShapeEllipse.northNorm_subset_iff e₂R e₁R e₂R).mpr h12R) hlam_pos).toSet := by
        rw [hT₂'_set, he₁'_set, EllipseOrders.Proofs.DualQuartic.boostShapeEllipse_toSet]
        have hT₂_e₁ : (e₂R.northNorm e₁R).toSet = T₂ '' e₁R.toSet := by
          dsimp only [ShapeEllipse.northNorm]; rw [shapeEllipse_affineMap_toSet]; congr 1
          ext p; dsimp only [T₂, m11, m12, m22, tx, ty, s2]; ring
        rw [hT₂_e₁]
        ext z; constructor
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          have hqB : T₂ p ∈ unitDisk2D := (hT₂_e₂ (T₂ p)).mpr (by rw [hT₂_inv']; exact h12R hp)
          refine ⟨T₂ p, ⟨p, hp, rfl⟩, ?_⟩
          have h1 := hpt_x (T₂ p) hqB; have h2 := hpt_y (T₂ p) hqB
          rw [hT₂_inv'] at h1 h2; exact Prod.ext h1.symm h2.symm
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          have hqB : T₂ p ∈ unitDisk2D := (hT₂_e₂ (T₂ p)).mpr (by rw [hT₂_inv']; exact h12R hp)
          refine ⟨boostPoint ρR p, ⟨p, hp, rfl⟩, ?_⟩
          have h1 := hpt_x (T₂ p) hqB; have h2 := hpt_y (T₂ p) hqB
          rw [hT₂_inv'] at h1 h2; exact Prod.ext h1 h2
      have hreal := shapeEllipse_eq_of_toSet_eq hset_eq
      apply ShapeEllipseU.ext
      · exact congrArg ShapeEllipse.cx hreal
      · exact congrArg ShapeEllipse.cy hreal
      · exact congrArg ShapeEllipse.s11 hreal
      · exact congrArg ShapeEllipse.s12 hreal
      · exact congrArg ShapeEllipse.s22 hreal
  | .ultra F U, e₁, e₂, ρ, h12, h2B, hρ => by
      obtain ⟨s₁, rfl⟩ := exists_mkEllipseU e₁
      obtain ⟨s₂, rfl⟩ := exists_mkEllipseU e₂
      obtain ⟨fρ, rfl⟩ := exists_mkU ρ
      have h12_ev : ∀ᶠ n in (U : Filter ℕ), (s₁ n).toSet ⊆ (s₂ n).toSet := by
        simpa only [toSet_subset_mkEllipseU_iff] using h12
      obtain ⟨s₂', hs₂', hev₂'⟩ := boostShapeEllipseU_eq_mkEllipseU s₂ fρ h2B hρ
      obtain ⟨s₁', hs₁', hev₁'⟩ := boostShapeEllipseU_eq_mkEllipseU s₁ fρ (h12.trans h2B) hρ
      have hlam_mk : sqrtU (.ultra F U)
          ((((mkU fρ)⁻¹ + mkU fρ) / 2 - ((mkU fρ)⁻¹ - mkU fρ) / 2 * ((mkEllipseU s₂).cy + sqrtU (.ultra F U) (mkEllipseU s₂).s22)) /
           (((mkU fρ)⁻¹ + mkU fρ) / 2 - ((mkU fρ)⁻¹ - mkU fρ) / 2 * ((mkEllipseU s₂).cy - sqrtU (.ultra F U) (mkEllipseU s₂).s22))) =
          mkU (fun n => sqrtU (F n)
            ((((fρ n)⁻¹ + fρ n) / 2 - ((fρ n)⁻¹ - fρ n) / 2 * ((s₂ n).cy + sqrtU (F n) (s₂ n).s22)) /
             (((fρ n)⁻¹ + fρ n) / 2 - ((fρ n)⁻¹ - fρ n) / 2 * ((s₂ n).cy - sqrtU (F n) (s₂ n).s22)))) := by
        simp only [mkEllipseU, mkU_inv, mkU_add, mkU_sub, mkU_div, mkU_mul, mkU_ofNat, sqrtU_ultra]
      have hnn_mk : (mkEllipseU (U := U) s₂).northNorm (mkEllipseU (U := U) s₁) =
          mkEllipseU (fun n => (s₂ n).northNorm (s₁ n)) := by
        apply ShapeEllipseU.ext <;>
          (dsimp only [northNorm, affineMap]; try rw [det_mkEllipseU]
           simp only [mkEllipseU, mkU_ofNat, mkU_zero, mkU_one, mkU_div, mkU_mul, mkU_neg, mkU_add, mkU_pow, sqrtU_ultra])
      have hnn'_mk : (mkEllipseU (U := U) s₂').northNorm (mkEllipseU (U := U) s₁') =
          mkEllipseU (fun n => (s₂' n).northNorm (s₁' n)) := by
        apply ShapeEllipseU.ext <;>
          (dsimp only [northNorm, affineMap]; try rw [det_mkEllipseU]
           simp only [mkEllipseU, mkU_ofNat, mkU_zero, mkU_one, mkU_div, mkU_mul, mkU_neg, mkU_add, mkU_pow, sqrtU_ultra])
      set flam := fun n => sqrtU (F n)
        ((((fρ n)⁻¹ + fρ n) / 2 - ((fρ n)⁻¹ - fρ n) / 2 * ((s₂ n).cy + sqrtU (F n) (s₂ n).s22)) /
         (((fρ n)⁻¹ + fρ n) / 2 - ((fρ n)⁻¹ - fρ n) / 2 * ((s₂ n).cy - sqrtU (F n) (s₂ n).s22)))
      have hsub_nn : (mkEllipseU (U := U) (fun n => (s₂ n).northNorm (s₁ n))).toSet ⊆ unitDisk2DU (.ultra F U) := by
        rw [← hnn_mk, ← (mkEllipseU s₂).northNorm_self]; exact (northNorm_subset_iff _ _ _).mpr h12
      have hpos_lam : 0 < mkU (U := U) flam := by
        rw [← hlam_mk]; exact sqrtU_pos _ (div_pos (boost_northNorm_comm_lambda_pos _ h2B hρ).1
          (boost_northNorm_comm_lambda_pos _ h2B hρ).2)
      obtain ⟨s_rhs, hs_rhs, hev_rhs⟩ := boostShapeEllipseU_eq_mkEllipseU
        (fun n => (s₂ n).northNorm (s₁ n)) flam hsub_nn hpos_lam
      have hrhs_eq : boostShapeEllipseU ((mkEllipseU s₂).northNorm (mkEllipseU s₁))
          (sqrtU (.ultra F U)
            ((((mkU fρ)⁻¹ + mkU fρ) / 2 - ((mkU fρ)⁻¹ - mkU fρ) / 2 * ((mkEllipseU s₂).cy + sqrtU (.ultra F U) (mkEllipseU s₂).s22)) /
             (((mkU fρ)⁻¹ + mkU fρ) / 2 - ((mkU fρ)⁻¹ - mkU fρ) / 2 * ((mkEllipseU s₂).cy - sqrtU (.ultra F U) (mkEllipseU s₂).s22))))
          (by rw [← (mkEllipseU s₂).northNorm_self]; exact (northNorm_subset_iff _ _ _).mpr h12)
          (sqrtU_pos _ (div_pos (boost_northNorm_comm_lambda_pos _ h2B hρ).1
            (boost_northNorm_comm_lambda_pos _ h2B hρ).2)) =
          mkEllipseU s_rhs := by
        simp only [hnn_mk, hlam_mk, hs_rhs]
      dsimp only; rw [hs₂', hs₁', hnn'_mk, hrhs_eq]
      have hev_all : ∀ᶠ n in (U : Filter ℕ), (s₂' n).northNorm (s₁' n) = s_rhs n :=
        (h12_ev.and (hev₂'.and (hev₁'.and hev_rhs))).mono fun n ⟨h12n, ⟨h2Bn, hρn, hs2n⟩, ⟨_, _, hs1n⟩, ⟨_, _, hsrhsn⟩⟩ => by
          rw [hs2n, hs1n, hsrhsn]; exact boost_northNorm_comm (F n) (s₁ n) (s₂ n) (fρ n) h12n h2Bn hρn
      apply ShapeEllipseU.ext <;>
        (simp only [mkEllipseU, mkU_eq_iff]; exact hev_all.mono fun n hn => by rw [hn])

/-- Helper: `e₂.nearDisk sB` and `e₁ ⊆ e₂ ⊆ B²_T` with `e₁.nearDisk sB` (`sB ≤ 1/100000`) imply
`(e₂.northNorm e₁).nearDisk (6 * sB)` and `(e₂.northNorm e₁).dualCoeff4 ≤ 12 * sB`. -/
lemma northNorm_nearDisk_of_nearDisk {T : UltraTree} (e₁ e₂ : ShapeEllipseU T)
    (sB : T.carrier) (hsB0 : 0 ≤ sB) (hsB_small : sB ≤ (1 / 100000 : T.carrier))
    (h12 : e₁.toSet ⊆ e₂.toSet) (h2B : e₂.toSet ⊆ unitDisk2DU T)
    (hn1 : e₁.nearDisk sB) (hn2 : e₂.nearDisk sB) :
    (e₂.northNorm e₁).nearDisk (4 * sB) ∧ (e₂.northNorm e₁).dualCoeff4 ≤ 8 * sB := by
  have h1B : e₁.toSet ⊆ unitDisk2DU T := h12.trans h2B
  set G := e₂.northNorm e₁
  have hGB : G.toSet ⊆ unitDisk2DU T := by rw [← e₂.northNorm_self]; exact (northNorm_subset_iff e₂ e₁ e₂).mpr h12
  -- Compute `m11, m12, m22` bounds from `hn2` (`sB ≤ 1/100000`)
  have hsup2 : ∀ v : T.carrier × T.carrier, v.1 ^ 2 + v.2 ^ 2 = 1 →
      1 - sB ≤ e₂.halfWidth v ∧ e₂.halfWidth v ≤ 1 := fun v hv => by
    have hneg : (-v.1) ^ 2 + (-v.2) ^ 2 = 1 := by linarith
    obtain ⟨α1, hc1, hs1⟩ := exists_cosU_sinU T v hv
    obtain ⟨α2, hc2, hs2⟩ := exists_cosU_sinU T (-v.1, -v.2) hneg
    have hl1 := (abs_le.mp (hn2 α1)).1; have hl2 := (abs_le.mp (hn2 α2)).1
    have he1 : e₂.supportFn v = e₂.supportTheta α1 := by rw [supportTheta, hc1, hs1]
    have he2 : e₂.supportFn (-v.1, -v.2) = e₂.supportTheta α2 := by rw [supportTheta, hc2, hs2]
    have hh1 := (subset_iff_supportFn_le T e₂ (unitDisk T)).mp (by rwa [unitDisk_toSet]) v
    have hh2 := (subset_iff_supportFn_le T e₂ (unitDisk T)).mp (by rwa [unitDisk_toSet]) (-v.1, -v.2)
    have hu1 : (unitDisk T).supportFn v = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, hv, sqrtU_one]
    have hu2 : (unitDisk T).supportFn (-v.1, -v.2) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, hv, sqrtU_one]
    have hsum : e₂.supportFn v + e₂.supportFn (-v.1, -v.2) = 2 * e₂.halfWidth v := by
      have hqn : e₂.quadForm (-v.1, -v.2) = e₂.quadForm v := by simp [quadForm]
      simp only [supportFn, halfWidth, hqn]; ring
    constructor <;> linarith
  have h10 := hsup2 (1, 0) (by norm_num); have h01 := hsup2 (0, 1) (by norm_num)
  have hs11 : (1 - sB) ^ 2 ≤ e₂.s11 ∧ e₂.s11 ≤ 1 := by
    have hsq : e₂.s11 = (e₂.halfWidth (1, 0)) ^ 2 := by rw [e₂.halfWidth_sq]; simp [quadForm]
    constructor <;> nlinarith only [hsq, h10.1, h10.2, hsB0, hsB_small]
  have hs22 : (1 - sB) ^ 2 ≤ e₂.s22 ∧ e₂.s22 ≤ 1 := by
    have hsq : e₂.s22 = (e₂.halfWidth (0, 1)) ^ 2 := by rw [e₂.halfWidth_sq]; simp [quadForm]
    constructor <;> nlinarith only [hsq, h01.1, h01.2, hsB0, hsB_small]
  set s2 := sqrtU T (1 / 2 : T.carrier)
  have hs2_sq : s2 ^ 2 = (1 / 2 : T.carrier) := sqrtU_sq T (by norm_num)
  have hp := hsup2 (s2, s2) (by nlinarith only [hs2_sq]); have hm := hsup2 (s2, -s2) (by nlinarith only [hs2_sq])
  have hs12 : |e₂.s12| ≤ 2 * sB := by
    have hqp : e₂.quadForm (s2, s2) = (e₂.s11 + e₂.s22) / 2 + e₂.s12 := by
      simp only [quadForm]; rw [show 2 * e₂.s12 * s2 * s2 = 2 * e₂.s12 * s2 ^ 2 by ring, hs2_sq]; ring
    have hqm : e₂.quadForm (s2, -s2) = (e₂.s11 + e₂.s22) / 2 - e₂.s12 := by
      simp only [quadForm]; rw [show 2 * e₂.s12 * s2 * -s2 = -(2 * e₂.s12 * s2 ^ 2) by ring, show (-s2) ^ 2 = s2 ^ 2 by ring, hs2_sq]; ring
    have hqp_hi : e₂.quadForm (s2, s2) ≤ 1 := by rw [← e₂.halfWidth_sq]; nlinarith only [hp.1, hp.2, hsB0, hsB_small]
    have hqm_hi : e₂.quadForm (s2, -s2) ≤ 1 := by rw [← e₂.halfWidth_sq]; nlinarith only [hm.1, hm.2, hsB0, hsB_small]
    rw [abs_le]; constructor <;> nlinarith only [hqp, hqm, hqp_hi, hqm_hi, hs11.1, hs22.1, hsB0, hsB_small]
  have hdet : 1 - 5 * sB ≤ e₂.det ∧ e₂.det ≤ 1 := by
    have h1 := abs_le.mp hs12; have hsq : e₂.s12 ^ 2 ≤ 4 * sB ^ 2 := by nlinarith only [h1.1, h1.2]
    have hdeq : e₂.det = e₂.s11 * e₂.s22 - e₂.s12 ^ 2 := rfl
    constructor <;> nlinarith only [hdeq, hs11.1, hs11.2, hs22.1, hs22.2, hsq, sq_nonneg e₂.s12, hsB0, hsB_small]
  set m11 := sqrtU T (e₂.s22 / e₂.det); set m12 := -e₂.s12 / sqrtU T (e₂.s22 * e₂.det); set m22 := 1 / sqrtU T e₂.s22
  have hw2_pos : 0 < sqrtU T e₂.s22 := sqrtU_pos T e₂.s22_pos
  have hw2_b : 1 - sB ≤ sqrtU T e₂.s22 ∧ sqrtU T e₂.s22 ≤ 1 := by
    have hsq := sqrtU_sq T e₂.s22_pos.le; constructor <;> nlinarith only [hsq, hs22.1, hs22.2, hw2_pos, hsB0, hsB_small]
  have hm22_hi : m22 ≤ 101 / 100 := by dsimp only [m22]; rw [div_le_iff₀ hw2_pos]; nlinarith only [hw2_b.1, hsB0, hsB_small]
  have hm22_pos : 0 < m22 := one_div_pos.2 hw2_pos
  have hm11_pos : 0 < m11 := sqrtU_pos T (div_pos e₂.s22_pos e₂.det_pos)
  have hm11_hi : m11 ≤ 101 / 100 := by
    have hsq : m11 ^ 2 = e₂.s22 / e₂.det := sqrtU_sq T (div_nonneg e₂.s22_pos.le e₂.det_pos.le)
    have hhi : e₂.s22 / e₂.det ≤ (101 / 100 : T.carrier) ^ 2 := by rw [div_le_iff₀ e₂.det_pos]; nlinarith only [hs22.2, hdet.1, hsB0, hsB_small]
    nlinarith only [hsq, hhi, hm11_pos]
  have hm12_b : |m12| ≤ 1 / 100 := by
    have hden_pos : 0 < sqrtU T (e₂.s22 * e₂.det) := sqrtU_pos T (mul_pos e₂.s22_pos e₂.det_pos)
    have hden_lo : (9 / 10 : T.carrier) ≤ sqrtU T (e₂.s22 * e₂.det) := by
      have hsq := sqrtU_sq T (mul_nonneg e₂.s22_pos.le e₂.det_pos.le); nlinarith only [hsq, hs22.1, hdet.1, hden_pos, hsB0, hsB_small]
    dsimp only [m12]; rw [abs_div, abs_neg, abs_of_pos hden_pos, div_le_iff₀ hden_pos]; nlinarith only [hs12, hden_lo, hsB0, hsB_small]
  have hnd : G.nearDisk (4 * sB) := by
    intro θ
    set v := (cosU T θ, sinU T θ)
    have hv : v.1 ^ 2 + v.2 ^ 2 = 1 := cosU_sq_add_sinU_sq T θ
    have hG_le1 : G.supportFn v ≤ 1 := by
      have h := (subset_iff_supportFn_le T G (unitDisk T)).mp (by rwa [unitDisk_toSet]) v
      have hu1 : (unitDisk T).supportFn v = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, hv, sqrtU_one]
      linarith
    have hdiff : 1 - G.supportFn v = e₂.supportFn (m11 * v.1, m12 * v.1 + m22 * v.2) -
        e₁.supportFn (m11 * v.1, m12 * v.1 + m22 * v.2) := by
      have h1 : (e₂.northNorm e₂).supportFn v = 1 := by
        have ha := (subset_iff_supportFn_le T (e₂.northNorm e₂) (unitDisk T)).mp (by rw [e₂.northNorm_self, unitDisk_toSet]) v
        have hb := (subset_iff_supportFn_le T (unitDisk T) (e₂.northNorm e₂)).mp (by rw [e₂.northNorm_self, unitDisk_toSet]) v
        have hu1 : (unitDisk T).supportFn v = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, hv, sqrtU_one]
        linarith
      rw [← h1]; dsimp only [G, northNorm]; rw [e₂.affineMap_supportFn, e₁.affineMap_supportFn]
      simp only [zero_mul, add_zero]; ring
    set w := (m11 * v.1, m12 * v.1 + m22 * v.2)
    have hw_norm : w.1 ^ 2 + w.2 ^ 2 ≤ 4 := by
      have hv1 : |v.1| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hv, sq_nonneg v.2]
      have hv2 : |v.2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hv, sq_nonneg v.1]
      have h1 := abs_le.mp hv1; have h2 := abs_le.mp hv2; have h3 := abs_le.mp hm12_b
      have hw1 : |w.1| ≤ 11 / 10 := by dsimp only [w]; rw [abs_mul, abs_of_pos hm11_pos]; nlinarith only [hv1, hm11_hi, hm11_pos, abs_nonneg v.1]
      have hw2 : |w.2| ≤ 11 / 10 := by
        dsimp only [w]; have := abs_add_le (m12 * v.1) (m22 * v.2)
        rw [abs_mul, abs_mul, abs_of_pos hm22_pos] at this
        nlinarith only [this, hm12_b, hv1, hv2, hm22_hi, hm22_pos, abs_nonneg m12, abs_nonneg v.1, abs_nonneg v.2]
      have ha := abs_le.mp hw1; have hb := abs_le.mp hw2; nlinarith only [ha.1, ha.2, hb.1, hb.2]
    have hw_pos : 0 < w.1 ^ 2 + w.2 ^ 2 := by
      by_contra h0; push Not at h0
      have hw1 : w.1 = 0 := by nlinarith only [h0, sq_nonneg w.1, sq_nonneg w.2]
      have hw2 : w.2 = 0 := by nlinarith only [h0, sq_nonneg w.1, sq_nonneg w.2]
      have hv1 : v.1 = 0 := (mul_eq_zero.mp hw1).resolve_left hm11_pos.ne'
      dsimp only [w] at hw2; rw [hv1, mul_zero, zero_add] at hw2
      have hv2 : v.2 = 0 := (mul_eq_zero.mp hw2).resolve_left hm22_pos.ne'
      nlinarith only [hv, hv1, hv2]
    set r := sqrtU T (w.1 ^ 2 + w.2 ^ 2)
    have hr_pos : 0 < r := sqrtU_pos T hw_pos
    have hr_le2 : r ≤ 2 := by have hsq := sqrtU_sq T hw_pos.le; nlinarith only [hsq, hw_norm, hr_pos]
    set wu : T.carrier × T.carrier := (w.1 / r, w.2 / r)
    have hwu : wu.1 ^ 2 + wu.2 ^ 2 = 1 := by
      have hsq := sqrtU_sq T hw_pos.le; dsimp only [wu]; field_simp [hr_pos.ne']; linarith
    have hhom : ∀ e : ShapeEllipseU T, e.supportFn w = r * e.supportFn wu := fun e => by
      have hq : e.quadForm w = r ^ 2 * e.quadForm wu := by simp only [quadForm, wu]; field_simp [hr_pos.ne']
      have hw' : e.halfWidth w = r * e.halfWidth wu := by
        simp only [halfWidth, hq, sqrtU_mul T (sq_nonneg r), sqrtU_sq_eq_abs, abs_of_pos hr_pos]
      simp only [supportFn, hw', wu]; field_simp [hr_pos.ne']
    obtain ⟨α, hcα, hsα⟩ := exists_cosU_sinU T wu hwu
    have he1_lo : 1 - sB ≤ e₁.supportFn wu := by
      have := (abs_le.mp (hn1 α)).1; have : e₁.supportTheta α = e₁.supportFn wu := by unfold supportTheta; rw [hcα, hsα]
      linarith
    have he2_hi : e₂.supportFn wu ≤ 1 := by
      have h := (subset_iff_supportFn_le T e₂ (unitDisk T)).mp (by rwa [unitDisk_toSet]) wu
      have hu1 : (unitDisk T).supportFn wu = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, hwu, sqrtU_one]
      linarith
    have hdiff_le : 1 - G.supportFn v ≤ 2 * sB := by
      rw [hdiff, hhom e₂, hhom e₁]; nlinarith only [he1_lo, he2_hi, hr_pos, hr_le2, hsB0]
    change |G.supportFn v - 1| ≤ 4 * sB; rw [abs_le]; constructor <;> linarith only [hG_le1, hdiff_le, hsB0]
  refine ⟨hnd, ?_⟩
  have hfac : G.dualCoeff4 = (1 - G.supportFn (0, -1)) * (1 + G.supportFn (0, 1)) := by
    have hw1 : G.halfWidth (0, 1) = sqrtU T G.s22 := by simp [halfWidth, quadForm]
    have hw2 : G.halfWidth (0, -1) = sqrtU T G.s22 := by simp [halfWidth, quadForm]
    have hsq := sqrtU_sq T G.s22_pos.le
    dsimp only [ShapeEllipseU.dualCoeff4, supportFn]; rw [hw1, hw2]; nlinarith only [hsq]
  obtain ⟨α1, hc1, hs1⟩ := exists_cosU_sinU T (0, -1) (by norm_num)
  have hlo : 1 - 4 * sB ≤ G.supportFn (0, -1) := by
    have := (abs_le.mp (hnd α1)).1; have : G.supportTheta α1 = G.supportFn (0, -1) := by unfold supportTheta; rw [hc1, hs1]
    linarith
  have hhi1 : G.supportFn (0, 1) ≤ 1 := by
    have h := (subset_iff_supportFn_le T G (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, 1)
    have hu1 : (unitDisk T).supportFn (0, 1) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
    linarith
  have hhi2 : G.supportFn (0, -1) ≤ 1 := by
    have h := (subset_iff_supportFn_le T G (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, -1)
    have hu1 : (unitDisk T).supportFn (0, -1) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
    linarith
  rw [hfac]; nlinarith only [hlo, hhi1, hhi2, hsB0]

/-- **Stage-1 Boosted Box Lock**:
For any `m_core ≥ 3`, `m_box := Classical.choose (ceiling_lock_single_zero m_core hm_core)`,
and any type-1 infinitesimal-scale strictly quadratic-dominated box `B_int : [m_box]³ ⊆ [M]³`,
the boosted grid `E_tilde x a := boostShapeEllipseU (e_top.northNorm (E (B_int x) a)) ρ` (`ρ = √(M₂/a₄)`)
keeps Slice B in `nearDisk (200 * M₂)` with ceiling `dualScale ≫ 200 * M₂`, so `ceiling_lock_single_zero`
locks a contiguous `m_core`-cube `B* ⊆ B_int` to a SINGLE standard point `p₁ ∈ S¹_ℝ`! -/
lemma stage1_boosted_box_lock {T : UltraTree} {M m_core : ℕ} (hm_core : 3 ≤ m_core)
    (E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T)
    (sB : T.carrier) (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (hord : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E x a).toSet ⊆ (E y b).toSet)
    (hdisk : ∀ z, (E z true).toSet ⊆ unitDisk2DU T)
    (hnd : ∀ z, (E z true).nearDisk sB)
    (hM_pos : 0 < M)
    (hceil : IsLittleO sB (dualScale (E (fun _ => ⟨M - 1, by omega⟩) false)))
    (B_int : Fin 3 → Fin (Classical.choose (ceiling_lock_single_zero m_core hm_core)) → Fin M)
    (hB_mono : ∀ j, StrictMono (B_int j))
    (hM2_pos : 0 < M2Box (by have := (Classical.choose_spec (ceiling_lock_single_zero m_core hm_core)).1; omega) E B_int)
    (hdom : IsLittleO
      (A0Box (by have := (Classical.choose_spec (ceiling_lock_single_zero m_core hm_core)).1; omega) E B_int +
        sqrtU T (a4Box (by have := (Classical.choose_spec (ceiling_lock_single_zero m_core hm_core)).1; omega) E B_int *
          A0Box (by have := (Classical.choose_spec (ceiling_lock_single_zero m_core hm_core)).1; omega) E B_int))
      (M2Box (by have := (Classical.choose_spec (ceiling_lock_single_zero m_core hm_core)).1; omega) E B_int))
    (htype1 : M2Box (by have := (Classical.choose_spec (ceiling_lock_single_zero m_core hm_core)).1; omega) E B_int <
      a4Box (by have := (Classical.choose_spec (ceiling_lock_single_zero m_core hm_core)).1; omega) E B_int)
    (hρ_inf : IsInfinitesimal (sqrtU T
      (M2Box (by have := (Classical.choose_spec (ceiling_lock_single_zero m_core hm_core)).1; omega) E B_int /
       a4Box (by have := (Classical.choose_spec (ceiling_lock_single_zero m_core hm_core)).1; omega) E B_int))) :
    let m_box := Classical.choose (ceiling_lock_single_zero m_core hm_core)
    let hm : 1 ≤ m_box := by have := (Classical.choose_spec (ceiling_lock_single_zero m_core hm_core)).1; omega
    let e_top := E (fun j => B_int j ⟨m_box - 1, by omega⟩) true
    let ρ := sqrtU T (M2Box hm E B_int / a4Box hm E B_int)
    have hρ_pos : 0 < ρ := sqrtU_pos T (div_pos hM2_pos (lt_trans hM2_pos htype1))
    let E_b : (Fin 3 → Fin m_box) → Bool → ShapeEllipseU T := fun x a =>
      boostShapeEllipseU (e_top.northNorm (E (fun j => B_int j (x j)) a)) ρ
        (by rw [← e_top.northNorm_self]; exact (northNorm_subset_iff e_top _ _).mpr ((hord _ _ a true).mp ⟨fun j => (hB_mono j).monotone (by change (x j).1 ≤ m_box - 1; omega), Or.inr rfl⟩))
        hρ_pos
    (∀ z, (E_b z true).nearDisk (200 * M2Box hm E B_int)) ∧
    IsInfinitesimal (200 * M2Box hm E B_int) ∧
    ∃ (p_1 : ℝ × ℝ) (off : Fin 3 → ℕ),
      p_1.1 ^ 2 + p_1.2 ^ 2 = 1 ∧
      (∀ j : Fin 3, off j + m_core ≤ m_box) ∧
      ∀ (y z : Fin 3 → Fin m_box),
        (∀ j : Fin 3, (y j).1 < off j + m_core) →
        (∀ j : Fin 3, off j ≤ (z j).1) →
        ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
          (E_b z true).supportFn u < (E_b y false).supportFn u →
          IsInfinitesimal (u.1 - ofReal T p_1.1) ∧ IsInfinitesimal (u.2 - ofReal T p_1.2) := by
  let m_box := Classical.choose (ceiling_lock_single_zero m_core hm_core)
  have hm_spec := Classical.choose_spec (ceiling_lock_single_zero m_core hm_core)
  have hm : 1 ≤ m_box := by have := hm_spec.1; omega
  set A0 := A0Box hm E B_int; set M2 := M2Box hm E B_int; set a4 := a4Box hm E B_int
  have ha4_pos : 0 < a4 := lt_trans hM2_pos htype1
  set e_top := E (fun j => B_int j ⟨m_box - 1, by omega⟩) true
  set ρ := sqrtU T (M2 / a4)
  have hρ_pos : 0 < ρ := sqrtU_pos T (div_pos hM2_pos ha4_pos)
  have hρ_sq : ρ ^ 2 = M2 / a4 := sqrtU_sq T (div_nonneg hM2_pos.le ha4_pos.le)
  have hmono : ∀ x y, x ≤ y → (E x true).toSet ⊆ (E y true).toSet := fun x y h => (hord x y true true).mp ⟨h, Or.inr rfl⟩
  have hA0_nn : 0 ≤ A0 := A0Box_nonneg hm hmono B_int hB_mono
  have hsB_small : sB ≤ (1 / 100000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num); rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h; exact h.le
  -- Bound `a4 ≤ 8 * sB` (so `a4` and `M2` are infinitesimal!)
  have ha4_le_8sB : a4 ≤ 8 * sB := by
    dsimp only [a4, a4Box]; rw [Finset.sup'_le_iff]; intro z _
    exact (northNorm_nearDisk_of_nearDisk (E (fun j => B_int j (z j)) true) e_top sB hsB0 hsB_small
      (hmono _ _ fun j => (hB_mono j).monotone (by change (z j).1 ≤ m_box - 1; omega))
      (hdisk _) (hnd _) (hnd _)).2
  have hM2_inf : IsInfinitesimal M2 := by
    rw [isInfinitesimal_iff_lt]; intro ε hε; rw [abs_of_pos hM2_pos]
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (ε / 8) (by positivity)
    rw [abs_of_nonneg hsB0, map_div₀, map_ofNat] at h; linarith only [h, ha4_le_8sB, htype1]
  have h200M2_inf : IsInfinitesimal (200 * M2) := by
    have : (200 : T.carrier) * M2 = ofReal T 200 * M2 := by rw [map_ofNat]
    rw [this, mul_comm]; exact IsInfinitesimal.mul_finite hM2_inf (isFinite_ofReal T 200)
  let E_b : (Fin 3 → Fin m_box) → Bool → ShapeEllipseU T := fun x a =>
    boostShapeEllipseU (e_top.northNorm (E (fun j => B_int j (x j)) a)) ρ
      (by
        rw [← e_top.northNorm_self]
        exact (northNorm_subset_iff e_top _ _).mpr
          ((hord _ _ a true).mp ⟨fun j => (hB_mono j).monotone (by change (x j).1 ≤ m_box - 1; omega), Or.inr rfl⟩))
      hρ_pos
  -- Step 1: Every Slice-B ellipse `E_b z true` satisfies `nearDisk (200 * M2)`!
  have hEb_nd : ∀ z, (E_b z true).nearDisk (200 * M2) := fun z => by
    set G := boxNorthNorm hm E B_int z
    have hGB : G.toSet ⊆ unitDisk2DU T := by
      rw [← e_top.northNorm_self]; exact (northNorm_subset_iff e_top _ _).mpr
        (hmono _ _ fun j => (hB_mono j).monotone (by change (z j).1 ≤ m_box - 1; omega))
    have hG_nd : G.nearDisk (4 * sB) :=
      (northNorm_nearDisk_of_nearDisk (E (fun j => B_int j (z j)) true) e_top sB hsB0 hsB_small
        (hmono _ _ fun j => (hB_mono j).monotone (by change (z j).1 ≤ m_box - 1; omega))
        (hdisk _) (hnd _) (hnd _)).1
    have hG_A0 : G.dualCoeff0 ≤ A0 := le_A0Box hm E B_int z
    have hG_A2 : max 0 G.dualCoeff2 ≤ M2 := le_M2Box hm E B_int z
    have hG_A4 : G.dualCoeff4 ≤ a4 := le_a4Box hm E B_int z
    have hq_nn : ∀ w, 0 ≤ G.dualCoeff0 + G.dualCoeff1 * w + G.dualCoeff2 * w ^ 2 + G.dualCoeff3 * w ^ 3 + G.dualCoeff4 * w ^ 4 := fun w => by
      rw [← dualQuartic_eq_poly_ultra]; exact (dualQuartic_part1_ultra T G hGB w).2.1
    have hqb := nonneg_quartic_coeff_bounds_ultra T _ _ _ _ _ hq_nn
    -- Lower bound `1 / 2 ≤ boostGammaU ρ G` from `G.nearDisk (4 * sB)`!
    have hγ_ge : (1 / 2 : T.carrier) ≤ boostGammaU ρ G := by
      have h1 : 1 - 4 * sB ≤ G.supportFn (0, 1) ∧ G.supportFn (0, 1) ≤ 1 := by
        obtain ⟨α, hc, hs⟩ := exists_cosU_sinU T (0, 1) (by norm_num)
        have h := (abs_le.mp (hG_nd α)).1; have heq : G.supportTheta α = G.supportFn (0, 1) := by unfold supportTheta; rw [hc, hs]
        have hu := (subset_iff_supportFn_le T G (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, 1)
        have hu1 : (unitDisk T).supportFn (0, 1) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
        exact ⟨by linarith, by linarith⟩
      have h2 : 1 - 4 * sB ≤ G.supportFn (0, -1) ∧ G.supportFn (0, -1) ≤ 1 := by
        obtain ⟨α, hc, hs⟩ := exists_cosU_sinU T (0, -1) (by norm_num)
        have h := (abs_le.mp (hG_nd α)).1; have heq : G.supportTheta α = G.supportFn (0, -1) := by unfold supportTheta; rw [hc, hs]
        have hu := (subset_iff_supportFn_le T G (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, -1)
        have hu1 : (unitDisk T).supportFn (0, -1) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
        exact ⟨by linarith, by linarith⟩
      have hw1 : G.supportFn (0, 1) = G.cy + sqrtU T G.s22 := by simp [supportFn, halfWidth, quadForm]
      have hw2 : G.supportFn (0, -1) = -G.cy + sqrtU T G.s22 := by simp [supportFn, halfWidth, quadForm]
      have hcy : -4 * sB ≤ G.cy ∧ G.cy ≤ 4 * sB := ⟨by linarith, by linarith⟩
      have hsq : G.s22 = (sqrtU T G.s22) ^ 2 := (sqrtU_sq T G.s22_pos.le).symm
      have hw_lo : 1 - 4 * sB ≤ sqrtU T G.s22 := by linarith
      have hq_nnG : ∀ w, 0 ≤ G.dualCoeff0 + G.dualCoeff1 * w + G.dualCoeff2 * w ^ 2 + G.dualCoeff3 * w ^ 3 + G.dualCoeff4 * w ^ 4 := fun w => by
        rw [← dualQuartic_eq_poly_ultra]; exact (dualQuartic_part1_ultra T G hGB w).2.1
      have hqbG := nonneg_quartic_coeff_bounds_ultra T _ _ _ _ _ hq_nnG
      unfold boostGammaU
      have ht1 : 0 ≤ (1 / 4 : T.carrier) * ρ⁻¹ ^ 2 * G.dualCoeff0 := mul_nonneg (by positivity) hqbG.1
      have ht3 : 0 ≤ (1 / 4 : T.carrier) * ρ ^ 2 * G.dualCoeff4 := mul_nonneg (by positivity) hqbG.2.1
      nlinarith only [ht1, ht3, hcy.1, hcy.2, hsq, hw_lo, hsB0, hsB_small]
    have hγ_pos : 0 < boostGammaU ρ G := by linarith
    have hc := boostShapeEllipseU_dualCoeffs T G ρ hGB hρ_pos
    have hA0_dom : ρ⁻¹ ^ 2 * G.dualCoeff0 ≤ M2 := by
      have h1 : sqrtU T (a4 * A0) < M2 := by
        have h := isLittleO_lt_mul_of_pos hdom (add_nonneg hA0_nn (sqrtU_nonneg T _)) hM2_pos (by norm_num : (0 : ℝ) < 1)
        rw [map_one, one_mul] at h; linarith only [h, hA0_nn]
      have hsq : a4 * A0 ≤ M2 ^ 2 := by
        have := sqrtU_sq T (mul_nonneg ha4_pos.le hA0_nn)
        nlinarith only [this, h1, sqrtU_nonneg T (a4 * A0), hM2_pos]
      have hinv : ρ⁻¹ ^ 2 = a4 / M2 := by rw [inv_pow, hρ_sq, inv_div]
      rw [hinv, div_mul_eq_mul_div, div_le_iff₀ hM2_pos]
      nlinarith only [hsq, hG_A0, ha4_pos]
    have hA4_dom : ρ ^ 2 * G.dualCoeff4 ≤ M2 := by
      rw [hρ_sq, div_mul_eq_mul_div, div_le_iff₀ ha4_pos]; nlinarith only [hG_A4, hM2_pos]
    set G' := E_b z true
    have hG'B : G'.toSet ⊆ unitDisk2DU T := boostShapeEllipseU_subset_unitDisk T G ρ hGB hρ_pos
    have hG'0 : G'.dualCoeff0 ≤ 2 * M2 := by
      change (boostShapeEllipseU G ρ hGB hρ_pos).dualCoeff0 ≤ _
      rw [hc.1, div_le_iff₀ hγ_pos]; nlinarith only [hA0_dom, hγ_ge, hM2_pos]
    have hG'2 : max 0 G'.dualCoeff2 ≤ 2 * M2 := by
      apply max_le (by linarith only [hM2_pos])
      change (boostShapeEllipseU G ρ hGB hρ_pos).dualCoeff2 ≤ _
      rw [hc.2.2.1, div_le_iff₀ hγ_pos]
      have h2 := le_trans (le_max_right 0 G.dualCoeff2) hG_A2
      nlinarith only [h2, hγ_ge, hM2_pos]
    have hG'4 : G'.dualCoeff4 ≤ 2 * M2 := by
      change (boostShapeEllipseU G ρ hGB hρ_pos).dualCoeff4 ≤ _
      rw [hc.2.2.2.2, div_le_iff₀ hγ_pos]; nlinarith only [hA4_dom, hγ_ge, hM2_pos]
    have hds_le : dualScale G' ≤ 40 * M2 := by
      have hm20 := dualScale_le_20_main G' hG'B
      have hmax : max (max G'.dualCoeff0 (max 0 G'.dualCoeff2)) G'.dualCoeff4 ≤ 2 * M2 := max_le (max_le hG'0 hG'2) hG'4
      linarith only [hm20, hmax]
    have hds_sm : dualScale G' ≤ (1 / 100 : T.carrier) := by
      have h := (isInfinitesimal_iff_lt.mp hM2_inf) (1 / 4000) (by norm_num)
      rw [abs_of_pos hM2_pos, map_div₀, map_one, map_ofNat] at h; linarith only [h, hds_le]
    have hnd' := nearDisk_of_dualScale_small G' hG'B hds_sm
    intro θ; exact le_trans (hnd' θ) (by linarith only [hds_le])
  -- Step 2: Ceiling scale floor `200 * M2 ≪ dualScale (E_b top false)` via `lem_4_6_boost_floor`!
  set top_b : Fin 3 → Fin m_box := fun _ => ⟨m_box - 1, by omega⟩
  have hceil_b : IsLittleO (200 * M2) (dualScale (E_b top_b false)) := by
    set F_sub := E (fun j => B_int j (top_b j)) false
    set F_top := E (fun _ => ⟨M - 1, by omega⟩) false
    have hF_sub_top : F_sub.toSet ⊆ F_top.toSet :=
      (hord _ _ false false).mp ⟨fun j => by change (B_int j _).1 ≤ M - 1; omega, Or.inl rfl⟩
    have hF_top_B : F_top.toSet ⊆ unitDisk2DU T :=
      ((hord _ _ false true).mp ⟨le_rfl, Or.inl rfl⟩).trans (hdisk _)
    have hΛ1 := isLittleO_dualScale_of_subset F_sub F_top sB hsB0 hsB_inf hF_sub_top hF_top_B hceil
    have hFe2 : F_sub.toSet ⊆ e_top.toSet := (hord _ _ false true).mp ⟨le_rfl, Or.inl rfl⟩
    have hΛ2 := isLittleO_dualScale_northNorm e_top F_sub sB hsB0 hsB_inf hFe2 (hdisk _) (hnd _) hΛ1
    have hΛ2_2sB : IsLittleO (2 * sB) (dualScale (e_top.northNorm F_sub)) := by
      have hpos := lt_of_le_of_ne (dualScale_nonneg _) (Ne.symm hΛ2.1)
      rw [isLittleO_pos_iff (by linarith) hpos]; intro C hC
      have h := (isLittleO_pos_iff hsB0 hpos).mp hΛ2 (2 * C) (by positivity)
      rw [map_mul, map_ofNat] at h; linarith only [h]
    have h2sB_inf : IsInfinitesimal (2 * sB) := by
      have : (2 : T.carrier) * sB = ofReal T 2 * sB := by rw [map_ofNat]
      rw [this, mul_comm]; exact IsInfinitesimal.mul_finite hsB_inf (isFinite_ofReal T 2)
    have hfloor := lem_4_6_boost_floor (e_top.northNorm F_sub)
      (by rw [← e_top.northNorm_self]; exact (northNorm_subset_iff e_top _ _).mpr hFe2)
      (2 * sB) a4 ρ M2 (by linarith) h2sB_inf hΛ2_2sB ha4_pos (by linarith only [ha4_le_8sB, hsB0])
      hρ_pos hρ_inf (by rw [hρ_sq]; field_simp [ha4_pos.ne'])
    have hpos := lt_of_le_of_ne (dualScale_nonneg _) (Ne.symm hfloor.1)
    rw [isLittleO_pos_iff (by linarith) hpos]; intro C hC
    have h := (isLittleO_pos_iff hM2_pos.le hpos).mp hfloor (200 * C) (by positivity)
    rw [map_mul, map_ofNat] at h; linarith only [h]
  -- Step 3: Invoke `ceiling_lock_single_zero m_core hm_core` on `E_b`!
  have hEb_ord : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E_b x a).toSet ⊆ (E_b y b).toSet := fun x y a b => by
    dsimp only [E_b]
    rw [← boostShapeEllipseU_subset_iff, northNorm_subset_iff, ← hord]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun j => (hB_mono j).monotone (h1 j), h2⟩,
           fun ⟨h1, h2⟩ => ⟨fun j => (hB_mono j).le_iff_le.mp (h1 j), h2⟩⟩
  have hEb_disk : ∀ z, (E_b z true).toSet ⊆ unitDisk2DU T := fun z => boostShapeEllipseU_subset_unitDisk T _ _ _ hρ_pos
  exact ⟨hEb_nd, h200M2_inf, hm_spec.2 T E_b (200 * M2) (by linarith) h200M2_inf hEb_ord hEb_disk hEb_nd hceil_b⟩

/-! ### Part 3: Boosted Sub-Box Dual-Coefficient Equivalence & Case (c) (`p₁(B₀) = u(w₀)`, `w₀ ≠ 0`) -/

private lemma finite_pigeonhole_nat {α : Type*} [Fintype α] (f : ℕ → α) :
    ∃ a : α, ∀ N : ℕ, ∃ n ≥ N, f n = a := by
  classical
  by_contra h; push Not at h
  choose N hN using h
  let M := Finset.univ.sup N
  exact hN (f M) M (Finset.le_sup (f := N) (Finset.mem_univ (f M))) rfl

set_option maxHeartbeats 800000 in
/-- Exact dual-coefficient equivalence between any sub-box `B_sub ⊆ B0_int` in the boosted frame `E_b`
and in the original frame `E`: using `boost_northNorm_comm` + `northNorm_comp_eq`, there is a single
boost scale `λ ∈ [ρ₀, 2 ρ₀]` such that
`A0_b ∈ [1/2, 2] * λ⁻² A0_orig`, `M2_b ∈ [1/2, 2] * M2_orig`, `a4_b ∈ [1/2, 2] * λ² a4_orig`! -/
lemma boosted_subbox_dualCoeff_equiv {T : UltraTree} {M m_big m_sub : ℕ}
    (hm_big : 1 ≤ m_big) (hm_sub : 1 ≤ m_sub)
    (E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T)
    (sB : T.carrier) (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (hord : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E x a).toSet ⊆ (E y b).toSet)
    (hdisk : ∀ z, (E z true).toSet ⊆ unitDisk2DU T)
    (hnd : ∀ z, (E z true).nearDisk sB)
    (B0_int : Fin 3 → Fin m_big → Fin M) (hB0 : ∀ j, StrictMono (B0_int j))
    (hM2_0 : 0 < M2Box hm_big E B0_int)
    (hdom_0 : IsLittleO (A0Box hm_big E B0_int + sqrtU T (a4Box hm_big E B0_int * A0Box hm_big E B0_int))
      (M2Box hm_big E B0_int))
    (htype1_0 : M2Box hm_big E B0_int < a4Box hm_big E B0_int)
    (hρ0_inf : IsInfinitesimal (sqrtU T (M2Box hm_big E B0_int / a4Box hm_big E B0_int)))
    (B_sub : Fin 3 → Fin m_sub → Fin m_big) (hB_sub : ∀ j, StrictMono (B_sub j)) :
    let e_top0 := E (fun j => B0_int j ⟨m_big - 1, by omega⟩) true
    let ρ₀ := sqrtU T (M2Box hm_big E B0_int / a4Box hm_big E B0_int)
    have hρ0_pos : 0 < ρ₀ := sqrtU_pos T (div_pos hM2_0 (lt_trans hM2_0 htype1_0))
    let E_b : (Fin 3 → Fin m_big) → Bool → ShapeEllipseU T := fun x a =>
      boostShapeEllipseU (e_top0.northNorm (E (fun j => B0_int j (x j)) a)) ρ₀
        (by rw [← e_top0.northNorm_self]; exact (northNorm_subset_iff e_top0 _ _).mpr ((hord _ _ a true).mp ⟨fun j => (hB0 j).monotone (by change (x j).1 ≤ m_big - 1; omega), Or.inr rfl⟩))
        hρ0_pos
    let B_orig : Fin 3 → Fin m_sub → Fin M := fun j i => B0_int j (B_sub j i)
    ∃ lam : T.carrier, ρ₀ ≤ lam ∧ lam ≤ 2 * ρ₀ ∧
      (1 / 2 : T.carrier) * lam⁻¹ ^ 2 * A0Box hm_sub E B_orig ≤ A0Box hm_sub E_b B_sub ∧
      A0Box hm_sub E_b B_sub ≤ 2 * lam⁻¹ ^ 2 * A0Box hm_sub E B_orig ∧
      (1 / 2 : T.carrier) * M2Box hm_sub E B_orig ≤ M2Box hm_sub E_b B_sub ∧
      M2Box hm_sub E_b B_sub ≤ 2 * M2Box hm_sub E B_orig ∧
      (1 / 2 : T.carrier) * lam ^ 2 * a4Box hm_sub E B_orig ≤ a4Box hm_sub E_b B_sub ∧
      a4Box hm_sub E_b B_sub ≤ 2 * lam ^ 2 * a4Box hm_sub E B_orig := by
  set A0_0 := A0Box hm_big E B0_int; set M2_0 := M2Box hm_big E B0_int; set a4_0 := a4Box hm_big E B0_int
  have ha4_0 : 0 < a4_0 := lt_trans hM2_0 htype1_0
  set ρ₀ := sqrtU T (M2_0 / a4_0)
  have hρ0_pos : 0 < ρ₀ := sqrtU_pos T (div_pos hM2_0 ha4_0)
  have hρ0_sq : ρ₀ ^ 2 = M2_0 / a4_0 := sqrtU_sq T (div_nonneg hM2_0.le ha4_0.le)
  have hmono : ∀ x y, x ≤ y → (E x true).toSet ⊆ (E y true).toSet := fun x y h => (hord x y true true).mp ⟨h, Or.inr rfl⟩
  have hA0_0_nn : 0 ≤ A0_0 := A0Box_nonneg hm_big hmono B0_int hB0
  have hsB_small : sB ≤ (1 / 100000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num); rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h; exact h.le
  set e_top0 := E (fun j => B0_int j ⟨m_big - 1, by omega⟩) true
  set B_orig : Fin 3 → Fin m_sub → Fin M := fun j i => B0_int j (B_sub j i)
  have hB_orig : ∀ j, StrictMono (B_orig j) := fun j => (hB0 j).comp (hB_sub j)
  set top_s : Fin 3 → Fin m_sub := fun _ => ⟨m_sub - 1, by omega⟩
  set H_top := boxNorthNorm hm_big E B0_int (fun j => B_sub j (top_s j))
  have hHtop_B : H_top.toSet ⊆ unitDisk2DU T := by
    rw [← e_top0.northNorm_self]; exact (northNorm_subset_iff e_top0 _ _).mpr
      (hmono _ _ fun j => (hB0 j).monotone (by change (B_sub j _).1 ≤ m_big - 1; omega))
  have hHtop_nd : H_top.nearDisk (4 * sB) :=
    (northNorm_nearDisk_of_nearDisk _ e_top0 sB hsB0 hsB_small
      (hmono _ _ fun j => (hB0 j).monotone (by change (B_sub j _).1 ≤ m_big - 1; omega))
      (hdisk _) (hnd _) (hnd _)).1
  set a0 := (ρ₀⁻¹ + ρ₀) / 2; set b0 := (ρ₀⁻¹ - ρ₀) / 2
  set Dp := a0 - b0 * (H_top.cy + sqrtU T H_top.s22)
  set Dm := a0 - b0 * (H_top.cy - sqrtU T H_top.s22)
  have hDp_pos : 0 < Dp := (boost_northNorm_comm_lambda_pos H_top hHtop_B hρ0_pos).1
  have hDm_pos : 0 < Dm := (boost_northNorm_comm_lambda_pos H_top hHtop_B hρ0_pos).2
  set lam := sqrtU T (Dp / Dm)
  have hlam_pos : 0 < lam := sqrtU_pos T (div_pos hDp_pos hDm_pos)
  have hlam_sq : lam ^ 2 = Dp / Dm := sqrtU_sq T (div_nonneg hDp_pos.le hDm_pos.le)
  -- Show `ρ₀ ≤ lam ≤ 2 * ρ₀`!
  have hρ0_le_half : ρ₀ ≤ (1 / 4 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hρ0_inf) (1 / 4) (by norm_num)
    rw [abs_of_pos hρ0_pos, map_div₀, map_one, map_ofNat] at h; exact h.le
  have hρinv_ge : 4 ≤ ρ₀⁻¹ := by
    have h := (inv_le_inv₀ (by norm_num : (0 : T.carrier) < 1 / 4) hρ0_pos).mpr hρ0_le_half
    norm_num at h; linarith
  have ha4_0_le : a4_0 ≤ 8 * sB := by
    dsimp only [a4_0, a4Box]; rw [Finset.sup'_le_iff]; intro z _
    exact (northNorm_nearDisk_of_nearDisk _ e_top0 sB hsB0 hsB_small
      (hmono _ _ fun j => (hB0 j).monotone (by change (z j).1 ≤ m_big - 1; omega)) (hdisk _) (hnd _) (hnd _)).2
  have hM2_0_le : M2_0 ≤ 8 * sB := le_trans htype1_0.le ha4_0_le
  have hA0_0_boost : ρ₀⁻¹ ^ 2 * A0_0 ≤ (1 / 100 : T.carrier) := by
    have h1 : sqrtU T (a4_0 * A0_0) < M2_0 := by
      have h := isLittleO_lt_mul_of_pos hdom_0 (add_nonneg hA0_0_nn (sqrtU_nonneg _ _)) hM2_0 zero_lt_one
      rw [map_one, one_mul] at h; linarith only [h, hA0_0_nn]
    have hsq : a4_0 * A0_0 ≤ M2_0 ^ 2 := by
      have := sqrtU_sq T (mul_nonneg ha4_0.le hA0_0_nn)
      nlinarith only [this, h1, sqrtU_nonneg T (a4_0 * A0_0), hM2_0]
    have hinv : ρ₀⁻¹ ^ 2 = a4_0 / M2_0 := by rw [inv_pow, hρ0_sq, inv_div]
    rw [hinv, div_mul_eq_mul_div, div_le_iff₀ hM2_0]
    have hM2_sm : M2_0 ≤ 1 / 100 := by linarith only [hM2_0_le, hsB0, hsB_small]
    nlinarith only [hsq, hM2_sm, hM2_0]
  have hHtop_sup : 1 - H_top.supportFn (0, 1) ≤ A0_0 ∧ 0 ≤ 1 - H_top.supportFn (0, 1) ∧
      1 - H_top.supportFn (0, -1) ≤ 4 * sB ∧ 0 ≤ 1 - H_top.supportFn (0, -1) := by
    obtain ⟨α1, hc1, hs1⟩ := exists_cosU_sinU T (0, 1) (by norm_num)
    obtain ⟨α2, hc2, hs2⟩ := exists_cosU_sinU T (0, -1) (by norm_num)
    have hlo1 : 1 - 4 * sB ≤ H_top.supportFn (0, 1) := by
      have := (abs_le.mp (hHtop_nd α1)).1; have : H_top.supportTheta α1 = H_top.supportFn (0, 1) := by unfold supportTheta; rw [hc1, hs1]
      linarith
    have hlo2 : 1 - 4 * sB ≤ H_top.supportFn (0, -1) := by
      have := (abs_le.mp (hHtop_nd α2)).1; have : H_top.supportTheta α2 = H_top.supportFn (0, -1) := by unfold supportTheta; rw [hc2, hs2]
      linarith
    have hhi1 : H_top.supportFn (0, 1) ≤ 1 := by
      have h := (subset_iff_supportFn_le T H_top (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, 1)
      have hu1 : (unitDisk T).supportFn (0, 1) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
      linarith
    have hhi2 : H_top.supportFn (0, -1) ≤ 1 := by
      have h := (subset_iff_supportFn_le T H_top (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, -1)
      have hu1 : (unitDisk T).supportFn (0, -1) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
      linarith
    have hfac : H_top.dualCoeff0 = (1 - H_top.supportFn (0, 1)) * (1 + H_top.supportFn (0, -1)) := by
      have hw1 : H_top.halfWidth (0, 1) = sqrtU T H_top.s22 := by simp [halfWidth, quadForm]
      have hw2 : H_top.halfWidth (0, -1) = sqrtU T H_top.s22 := by simp [halfWidth, quadForm]
      have hsq := sqrtU_sq T H_top.s22_pos.le
      dsimp only [ShapeEllipseU.dualCoeff0, supportFn]; rw [hw1, hw2]; nlinarith only [hsq]
    have hA0_le : H_top.dualCoeff0 ≤ A0_0 := le_A0Box hm_big E B0_int _
    exact ⟨by nlinarith only [hfac, hA0_le, hlo2, hhi1, hsB0, hsB_small], by linarith, by linarith, by linarith⟩
  have hDp_b : ρ₀ ≤ Dp ∧ Dp ≤ 2 * ρ₀ := by
    have h1 : H_top.supportFn (0, 1) = H_top.cy + sqrtU T H_top.s22 := by simp [supportFn, halfWidth, quadForm]
    have hDp_eq : Dp = ρ₀ + ((ρ₀⁻¹ - ρ₀) / 2) * (1 - H_top.supportFn (0, 1)) := by
      dsimp only [Dp, a0, b0]; rw [h1]; ring
    have hb0_nn : 0 ≤ (ρ₀⁻¹ - ρ₀) / 2 := by linarith only [hρ0_le_half, hρinv_ge]
    have hmul_le : ((ρ₀⁻¹ - ρ₀) / 2) * (1 - H_top.supportFn (0, 1)) ≤ ρ₀ := by
      have hstep : ρ₀⁻¹ * (1 - H_top.supportFn (0, 1)) ≤ ρ₀ := by
        have h1' : ρ₀⁻¹ ^ 2 * (1 - H_top.supportFn (0, 1)) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hHtop_sup.1 (sq_nonneg ρ₀⁻¹); linarith only [this, hA0_0_boost]
        have h2' := mul_le_mul_of_nonneg_left h1' hρ0_pos.le
        have hsimp : ρ₀ * (ρ₀⁻¹ ^ 2 * (1 - H_top.supportFn (0, 1))) = ρ₀⁻¹ * (1 - H_top.supportFn (0, 1)) := by
          field_simp [hρ0_pos.ne']
        linarith only [h2', hsimp]
      nlinarith only [hstep, hHtop_sup.2.1, hρ0_pos, hρinv_ge]
    rw [hDp_eq]; exact ⟨by nlinarith only [hb0_nn, hHtop_sup.2.1], by linarith only [hmul_le]⟩
  have hDm_b : (1 / 2 : T.carrier) * ρ₀⁻¹ ≤ Dm ∧ Dm ≤ ρ₀⁻¹ := by
    have h2 : H_top.supportFn (0, -1) = -H_top.cy + sqrtU T H_top.s22 := by simp [supportFn, halfWidth, quadForm]
    have hDm_eq : Dm = ρ₀⁻¹ - ((ρ₀⁻¹ - ρ₀) / 2) * (1 - H_top.supportFn (0, -1)) := by
      dsimp only [Dm, a0, b0]; rw [h2]; ring
    have hb0_nn : 0 ≤ (ρ₀⁻¹ - ρ₀) / 2 := by linarith only [hρ0_le_half, hρinv_ge]
    have hsub_le : ((ρ₀⁻¹ - ρ₀) / 2) * (1 - H_top.supportFn (0, -1)) ≤ (1 / 2 : T.carrier) * ρ₀⁻¹ := by
      have h1 : 1 - H_top.supportFn (0, -1) ≤ 1 := by linarith only [hHtop_sup.2.2.1, hsB0, hsB_small]
      nlinarith only [h1, hb0_nn, hHtop_sup.2.2.2, hρ0_pos, hρinv_ge]
    rw [hDm_eq]; exact ⟨by linarith only [hsub_le], by nlinarith only [hb0_nn, hHtop_sup.2.2.2]⟩
  have hlam_b : ρ₀ ≤ lam ∧ lam ≤ 2 * ρ₀ := by
    have hlo : ρ₀ ^ 2 ≤ Dp / Dm := by
      rw [le_div_iff₀ hDm_pos]
      have : ρ₀ ^ 2 * ρ₀⁻¹ = ρ₀ := by field_simp [hρ0_pos.ne']
      nlinarith only [hDp_b.1, hDm_b.2, this, hρ0_pos]
    have hhi : Dp / Dm ≤ (2 * ρ₀) ^ 2 := by
      rw [div_le_iff₀ hDm_pos]
      have : (2 * ρ₀) ^ 2 * ((1 / 2 : T.carrier) * ρ₀⁻¹) = 2 * ρ₀ := by field_simp [hρ0_pos.ne']
      nlinarith only [hDp_b.2, hDm_b.1, this, hρ0_pos]
    exact ⟨by nlinarith only [hlam_sq, hlo, hlam_pos, hρ0_pos], by nlinarith only [hlam_sq, hhi, hlam_pos, hρ0_pos]⟩
  -- For EVERY `z : Fin 3 → Fin m_sub`, `boxNorthNorm E_b B_sub z = boostShapeEllipseU (boxNorthNorm E B_orig z) lam`
  -- AND `1 / 2 ≤ boostGammaU lam (boxNorthNorm E B_orig z) ≤ 2`!
  let E_b : (Fin 3 → Fin m_big) → Bool → ShapeEllipseU T := fun x a =>
    boostShapeEllipseU (e_top0.northNorm (E (fun j => B0_int j (x j)) a)) ρ₀
      (by
        rw [← e_top0.northNorm_self]
        exact (northNorm_subset_iff e_top0 _ _).mpr
          ((hord _ _ a true).mp ⟨fun j => (hB0 j).monotone (by change (x j).1 ≤ m_big - 1; omega), Or.inr rfl⟩))
      hρ0_pos
  have hz_rel : ∀ z : Fin 3 → Fin m_sub,
      let G := boxNorthNorm hm_sub E B_orig z
      let Gb := boxNorthNorm hm_sub E_b B_sub z
      (1 / 2 : T.carrier) * lam⁻¹ ^ 2 * G.dualCoeff0 ≤ Gb.dualCoeff0 ∧ Gb.dualCoeff0 ≤ 2 * lam⁻¹ ^ 2 * G.dualCoeff0 ∧
      (1 / 2 : T.carrier) * max 0 G.dualCoeff2 ≤ max 0 Gb.dualCoeff2 ∧ max 0 Gb.dualCoeff2 ≤ 2 * max 0 G.dualCoeff2 ∧
      (1 / 2 : T.carrier) * lam ^ 2 * G.dualCoeff4 ≤ Gb.dualCoeff4 ∧ Gb.dualCoeff4 ≤ 2 * lam ^ 2 * G.dualCoeff4 := by
    intro z
    set G := boxNorthNorm hm_sub E B_orig z
    set H_z := boxNorthNorm hm_big E B0_int (fun j => B_sub j (z j))
    have hHz_Htop : H_z.toSet ⊆ H_top.toSet := (northNorm_subset_iff e_top0 _ _).mpr
      (hmono _ _ fun j => (hB_orig j).monotone (by change (z j).1 ≤ m_sub - 1; omega))
    have hG_eq : H_top.northNorm H_z = G := northNorm_comp_eq e_top0 _ _
    have hGB : G.toSet ⊆ unitDisk2DU T := by
      rw [← hG_eq, ← H_top.northNorm_self]; exact (northNorm_subset_iff H_top _ _).mpr hHz_Htop
    have hcomm := boost_northNorm_comm T H_z H_top ρ₀ hHz_Htop hHtop_B hρ0_pos
    have hGb_eq : boxNorthNorm hm_sub E_b B_sub z = boostShapeEllipseU G lam hGB hlam_pos := by
      dsimp only [boxNorthNorm, E_b]
      have h1 : boostShapeEllipseU (H_top.northNorm H_z) lam
          (by rw [← H_top.northNorm_self]; exact (northNorm_subset_iff H_top _ _).mpr hHz_Htop) hlam_pos =
          boostShapeEllipseU G lam hGB hlam_pos := by congr 1
      rw [← h1]; exact hcomm
    have hc := boostShapeEllipseU_dualCoeffs T G lam hGB hlam_pos
    -- Bound `1 / 2 ≤ boostGammaU lam G ≤ 2`!
    have hG_nd : G.nearDisk (4 * sB) ∧ G.dualCoeff4 ≤ 8 * sB :=
      northNorm_nearDisk_of_nearDisk _ _ sB hsB0 hsB_small
        (hmono _ _ fun j => (hB_orig j).monotone (by change (z j).1 ≤ m_sub - 1; omega))
        (hdisk _) (hnd _) (hnd _)
    have hG_A0_le : G.dualCoeff0 ≤ 4 * A0_0 := by
      -- Since `G = H_top.northNorm H_z`, `1 - G.supportFn (0, 1) = m22(H_top) * (H_top.supportFn (0, 1) - H_z.supportFn (0, 1)) ≤ 2 * (1 - H_z.supportFn (0, 1)) ≤ 2 * H_z.dualCoeff0 ≤ 2 * A0_0`!
      have hG_sf : 1 - G.supportFn (0, 1) = (1 / sqrtU T H_top.s22) * (H_top.supportFn (0, 1) - H_z.supportFn (0, 1)) := by
        rw [← hG_eq]
        have h1 : (H_top.northNorm H_top).supportFn (0, 1) = 1 := by
          have ha := (subset_iff_supportFn_le T (H_top.northNorm H_top) (unitDisk T)).mp (by rw [H_top.northNorm_self, unitDisk_toSet]) (0, 1)
          have hb := (subset_iff_supportFn_le T (unitDisk T) (H_top.northNorm H_top)).mp (by rw [H_top.northNorm_self, unitDisk_toSet]) (0, 1)
          have hu1 : (unitDisk T).supportFn (0, 1) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
          linarith
        have h1_sub : 1 - (H_top.northNorm H_z).supportFn (0, 1) =
            (H_top.northNorm H_top).supportFn (0, 1) - (H_top.northNorm H_z).supportFn (0, 1) := by rw [h1]
        rw [h1_sub]; dsimp only [northNorm]; rw [H_top.affineMap_supportFn, H_z.affineMap_supportFn]
        simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
        have hhom : ∀ e : ShapeEllipseU T, e.supportFn (0, 1 / sqrtU T H_top.s22) = (1 / sqrtU T H_top.s22) * e.supportFn (0, 1) := fun e => by
          have hpos : 0 < 1 / sqrtU T H_top.s22 := one_div_pos.2 (sqrtU_pos T H_top.s22_pos)
          have hq : e.quadForm (0, 1 / sqrtU T H_top.s22) = (1 / sqrtU T H_top.s22) ^ 2 * e.quadForm (0, 1) := by simp [quadForm]; ring
          have hw : e.halfWidth (0, 1 / sqrtU T H_top.s22) = (1 / sqrtU T H_top.s22) * e.halfWidth (0, 1) := by
            simp only [halfWidth, hq, sqrtU_mul T (sq_nonneg _), sqrtU_sq_eq_abs, abs_of_pos hpos]
          simp only [supportFn, hw]; ring
        rw [hhom H_top, hhom H_z]; ring
      have hw_ge : (1 / 2 : T.carrier) ≤ sqrtU T H_top.s22 := by
        have h1 : H_top.supportFn (0, 1) + H_top.supportFn (0, -1) = 2 * sqrtU T H_top.s22 := by
          have hw1 : H_top.halfWidth (0, 1) = sqrtU T H_top.s22 := by simp [halfWidth, quadForm]
          have hw2 : H_top.halfWidth (0, -1) = sqrtU T H_top.s22 := by simp [halfWidth, quadForm]
          simp only [supportFn, hw1, hw2]; ring
        have hA0_le : A0_0 ≤ (1 / 100 : T.carrier) := by nlinarith only [hA0_0_boost, hρinv_ge, hA0_0_nn]
        linarith only [h1, hHtop_sup.2.2.1, hHtop_sup.1, hA0_le, hsB0, hsB_small]
      have hHz_B : H_z.toSet ⊆ unitDisk2DU T := hHz_Htop.trans hHtop_B
      have hHz_nd : H_z.nearDisk (4 * sB) :=
        (northNorm_nearDisk_of_nearDisk _ e_top0 sB hsB0 hsB_small
          (hmono _ _ fun j => (hB0 j).monotone (by change (B_sub j _).1 ≤ m_big - 1; omega)) (hdisk _) (hnd _) (hnd _)).1
      have hHz_gap : 1 - H_z.supportFn (0, 1) ≤ A0_0 := by
        obtain ⟨α2, hc2, hs2⟩ := exists_cosU_sinU T (0, -1) (by norm_num)
        have hlo2 : 1 - 4 * sB ≤ H_z.supportFn (0, -1) := by
          have := (abs_le.mp (hHz_nd α2)).1; have : H_z.supportTheta α2 = H_z.supportFn (0, -1) := by unfold supportTheta; rw [hc2, hs2]
          linarith
        have hhi1 : H_z.supportFn (0, 1) ≤ 1 := by
          have h := (subset_iff_supportFn_le T H_z (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, 1)
          have hu1 : (unitDisk T).supportFn (0, 1) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
          linarith
        have hfac : H_z.dualCoeff0 = (1 - H_z.supportFn (0, 1)) * (1 + H_z.supportFn (0, -1)) := by
          have hw1 : H_z.halfWidth (0, 1) = sqrtU T H_z.s22 := by simp [halfWidth, quadForm]
          have hw2 : H_z.halfWidth (0, -1) = sqrtU T H_z.s22 := by simp [halfWidth, quadForm]
          have hsq := sqrtU_sq T H_z.s22_pos.le
          dsimp only [ShapeEllipseU.dualCoeff0, supportFn]; rw [hw1, hw2]; nlinarith only [hsq]
        have hle := le_A0Box hm_big E B0_int (fun j => B_sub j (z j))
        nlinarith only [hfac, hle, hlo2, hhi1, hsB0, hsB_small]
      have hHtop_le1 : H_top.supportFn (0, 1) ≤ 1 := by linarith only [hHtop_sup.2.1]
      have hG_gap : 1 - G.supportFn (0, 1) ≤ 2 * A0_0 := by
        have hdiff_nn : 0 ≤ H_top.supportFn (0, 1) - H_z.supportFn (0, 1) := by
          linarith [(subset_iff_supportFn_le T H_z H_top).mp hHz_Htop (0, 1)]
        have hinv_le : 1 / sqrtU T H_top.s22 ≤ 2 := by
          rw [div_le_iff₀ (sqrtU_pos T H_top.s22_pos)]; linarith only [hw_ge]
        rw [hG_sf]; nlinarith only [hinv_le, hdiff_nn, hHtop_le1, hHz_gap]
      have hG_fac : G.dualCoeff0 = (1 - G.supportFn (0, 1)) * (1 + G.supportFn (0, -1)) := by
        have hw1 : G.halfWidth (0, 1) = sqrtU T G.s22 := by simp [halfWidth, quadForm]
        have hw2 : G.halfWidth (0, -1) = sqrtU T G.s22 := by simp [halfWidth, quadForm]
        have hsq := sqrtU_sq T G.s22_pos.le
        dsimp only [ShapeEllipseU.dualCoeff0, supportFn]; rw [hw1, hw2]; nlinarith only [hsq]
      have hG_hi1 : G.supportFn (0, 1) ≤ 1 := by
        have h := (subset_iff_supportFn_le T G (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, 1)
        have hu1 : (unitDisk T).supportFn (0, 1) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
        linarith
      have hG_hi2 : G.supportFn (0, -1) ≤ 1 := by
        have h := (subset_iff_supportFn_le T G (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, -1)
        have hu1 : (unitDisk T).supportFn (0, -1) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
        linarith
      rw [hG_fac]; nlinarith only [hG_gap, hG_hi1, hG_hi2, hA0_0_nn]
    have hq_nn : ∀ w, 0 ≤ G.dualCoeff0 + G.dualCoeff1 * w + G.dualCoeff2 * w ^ 2 + G.dualCoeff3 * w ^ 3 + G.dualCoeff4 * w ^ 4 := fun w => by
      rw [← dualQuartic_eq_poly_ultra]; exact (dualQuartic_part1_ultra T G hGB w).2.1
    have hqb := nonneg_quartic_coeff_bounds_ultra T _ _ _ _ _ hq_nn
    have hγ_b : (1 / 2 : T.carrier) ≤ boostGammaU lam G ∧ boostGammaU lam G ≤ 2 := by
      have h1 : 1 - 4 * sB ≤ G.supportFn (0, 1) ∧ G.supportFn (0, 1) ≤ 1 := by
        obtain ⟨α, hc', hs'⟩ := exists_cosU_sinU T (0, 1) (by norm_num)
        have h := (abs_le.mp (hG_nd.1 α)).1; have heq : G.supportTheta α = G.supportFn (0, 1) := by unfold supportTheta; rw [hc', hs']
        have hu := (subset_iff_supportFn_le T G (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, 1)
        have hu1 : (unitDisk T).supportFn (0, 1) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
        exact ⟨by linarith, by linarith⟩
      have h2 : 1 - 4 * sB ≤ G.supportFn (0, -1) ∧ G.supportFn (0, -1) ≤ 1 := by
        obtain ⟨α, hc', hs'⟩ := exists_cosU_sinU T (0, -1) (by norm_num)
        have h := (abs_le.mp (hG_nd.1 α)).1; have heq : G.supportTheta α = G.supportFn (0, -1) := by unfold supportTheta; rw [hc', hs']
        have hu := (subset_iff_supportFn_le T G (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, -1)
        have hu1 : (unitDisk T).supportFn (0, -1) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
        exact ⟨by linarith, by linarith⟩
      have hw1 : G.supportFn (0, 1) = G.cy + sqrtU T G.s22 := by simp [supportFn, halfWidth, quadForm]
      have hw2 : G.supportFn (0, -1) = -G.cy + sqrtU T G.s22 := by simp [supportFn, halfWidth, quadForm]
      have hcy : -4 * sB ≤ G.cy ∧ G.cy ≤ 4 * sB := ⟨by linarith, by linarith⟩
      have hw_b : 1 - 4 * sB ≤ sqrtU T G.s22 ∧ sqrtU T G.s22 ≤ 1 := ⟨by linarith, by linarith⟩
      have hsq : G.s22 = (sqrtU T G.s22) ^ 2 := (sqrtU_sq T G.s22_pos.le).symm
      have hs22_le1 : G.s22 ≤ 1 := by nlinarith only [hsq, hw_b.1, hw_b.2, hsB0, hsB_small]
      have hlam_inv_le : lam⁻¹ ^ 2 ≤ ρ₀⁻¹ ^ 2 := by
        have hinv := (inv_le_inv₀ hlam_pos hρ0_pos).mpr hlam_b.1
        exact pow_le_pow_left₀ (inv_pos.mpr hlam_pos).le hinv 2
      have ht1_hi : (1 / 4 : T.carrier) * lam⁻¹ ^ 2 * G.dualCoeff0 ≤ 1 / 10 := by
        have h1' := mul_le_mul hlam_inv_le hG_A0_le hqb.1 (sq_nonneg ρ₀⁻¹)
        linarith only [h1', hA0_0_boost]
      have ht3_hi : (1 / 4 : T.carrier) * lam ^ 2 * G.dualCoeff4 ≤ 1 / 10 := by
        have hlam_le1 : lam ≤ 1 := by linarith only [hlam_b.2, hρ0_le_half]
        have hlam2 : lam ^ 2 ≤ 1 := by nlinarith only [hlam_pos, hlam_le1]
        have h1' := mul_le_mul hlam2 hG_nd.2 hqb.2.1 (by norm_num)
        linarith only [h1', hsB0, hsB_small]
      have ht1_nn : 0 ≤ (1 / 4 : T.carrier) * lam⁻¹ ^ 2 * G.dualCoeff0 := mul_nonneg (by positivity) hqb.1
      have ht3_nn : 0 ≤ (1 / 4 : T.carrier) * lam ^ 2 * G.dualCoeff4 := mul_nonneg (by positivity) hqb.2.1
      unfold boostGammaU
      exact ⟨by nlinarith only [ht1_nn, ht3_nn, hcy.1, hcy.2, hsq, hw_b.1, hsB0, hsB_small],
             by nlinarith only [ht1_hi, ht3_hi, hs22_le1, sq_nonneg G.cy]⟩
    have hγ_pos : 0 < boostGammaU lam G := by linarith only [hγ_b.1]
    dsimp only; rw [hGb_eq, hc.1, hc.2.2.1, hc.2.2.2.2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hnn : 0 ≤ lam⁻¹ ^ 2 * G.dualCoeff0 := mul_nonneg (sq_nonneg _) hqb.1
      rw [le_div_iff₀ hγ_pos]; nlinarith only [hγ_b.2, hnn]
    · have hnn : 0 ≤ lam⁻¹ ^ 2 * G.dualCoeff0 := mul_nonneg (sq_nonneg _) hqb.1
      rw [div_le_iff₀ hγ_pos]; nlinarith only [hγ_b.1, hnn]
    · have hmax_eq : max 0 (G.dualCoeff2 / boostGammaU lam G) = max 0 G.dualCoeff2 / boostGammaU lam G := by
        rcases le_total 0 G.dualCoeff2 with h | h
        · rw [max_eq_right h, max_eq_right (div_nonneg h hγ_pos.le)]
        · rw [max_eq_left h, max_eq_left (div_nonpos_of_nonpos_of_nonneg h hγ_pos.le), zero_div]
      rw [hmax_eq, le_div_iff₀ hγ_pos]; nlinarith only [hγ_b.2, le_max_left (0 : T.carrier) G.dualCoeff2]
    · have hmax_eq : max 0 (G.dualCoeff2 / boostGammaU lam G) = max 0 G.dualCoeff2 / boostGammaU lam G := by
        rcases le_total 0 G.dualCoeff2 with h | h
        · rw [max_eq_right h, max_eq_right (div_nonneg h hγ_pos.le)]
        · rw [max_eq_left h, max_eq_left (div_nonpos_of_nonpos_of_nonneg h hγ_pos.le), zero_div]
      rw [hmax_eq, div_le_iff₀ hγ_pos]; nlinarith only [hγ_b.1, le_max_left (0 : T.carrier) G.dualCoeff2]
    · have hnn : 0 ≤ lam ^ 2 * G.dualCoeff4 := mul_nonneg (sq_nonneg _) hqb.2.1
      rw [le_div_iff₀ hγ_pos]; nlinarith only [hγ_b.2, hnn]
    · have hnn : 0 ≤ lam ^ 2 * G.dualCoeff4 := mul_nonneg (sq_nonneg _) hqb.2.1
      rw [div_le_iff₀ hγ_pos]; nlinarith only [hγ_b.1, hnn]
  refine ⟨lam, hlam_b.1, hlam_b.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨z, _, hzeq⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨fun _ => ⟨0, by omega⟩⟩)
      (fun z : Fin 3 → Fin m_sub => (boxNorthNorm hm_sub E B_orig z).dualCoeff0)
    change (1 / 2 : T.carrier) * lam⁻¹ ^ 2 * Finset.univ.sup' _ _ ≤ _
    rw [hzeq]; exact le_trans (hz_rel z).1 (le_A0Box hm_sub E_b B_sub z)
  · refine Finset.sup'_le _ _ fun z _ => le_trans (hz_rel z).2.1 ?_
    exact mul_le_mul_of_nonneg_left (le_A0Box hm_sub E B_orig z) (by positivity)
  · obtain ⟨z, _, hzeq⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨fun _ => ⟨0, by omega⟩⟩)
      (fun z : Fin 3 → Fin m_sub => max 0 (boxNorthNorm hm_sub E B_orig z).dualCoeff2)
    change (1 / 2 : T.carrier) * Finset.univ.sup' _ _ ≤ _
    rw [hzeq]; exact le_trans (hz_rel z).2.2.1 (le_M2Box hm_sub E_b B_sub z)
  · refine Finset.sup'_le _ _ fun z _ => le_trans (hz_rel z).2.2.2.1 ?_
    exact mul_le_mul_of_nonneg_left (le_M2Box hm_sub E B_orig z) (by norm_num)
  · obtain ⟨z, _, hzeq⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨fun _ => ⟨0, by omega⟩⟩)
      (fun z : Fin 3 → Fin m_sub => (boxNorthNorm hm_sub E B_orig z).dualCoeff4)
    change (1 / 2 : T.carrier) * lam ^ 2 * Finset.univ.sup' _ _ ≤ _
    rw [hzeq]; exact le_trans (hz_rel z).2.2.2.2.1 (le_a4Box hm_sub E_b B_sub z)
  · refine Finset.sup'_le _ _ fun z _ => le_trans (hz_rel z).2.2.2.2.2 ?_
    exact mul_le_mul_of_nonneg_left (le_a4Box hm_sub E B_orig z) (by positivity)

set_option maxHeartbeats 2400000 in
/-- **Stage 1 Case (c) Refutation (`p₁(B₀) = u(w̃₀)`, finite `w̃₀ ≠ 0`, 2 pairs)**:
If one huge box `B₀` of interior side `M_huge` in its `g_{ρ₀} ∘ T_np` frame has a contiguous `M_rot`-core
`B₀*` locked to a single standard point `p₁ = (p1x, p1y) ∈ S¹_ℝ` with `p1x ≠ 0` (`p₁ ≠ (0, ±1)`),
and every size-`M_s` sub-box inside `B₀*` is strictly quadratic-dominated in the original frame `E`,
then `False`! -/
theorem stage1_case_c_finite_w0 {T : UltraTree} {M : ℕ}
    (E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T)
    (sB : T.carrier) (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (hord : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E x a).toSet ⊆ (E y b).toSet)
    (hdisk : ∀ z, (E z true).toSet ⊆ unitDisk2DU T)
    (hnd : ∀ z, (E z true).nearDisk sB)
    (B0_int : Fin 3 → Fin stage1_Mhuge → Fin M) (hB0 : ∀ j, StrictMono (B0_int j))
    (hM2_0 : 0 < M2Box (by have := stage1_Mhuge_ge_mCore; have := mCoreHQ_ge_25; omega) E B0_int)
    (hdom_0 : IsLittleO
      (A0Box (by have := stage1_Mhuge_ge_mCore; have := mCoreHQ_ge_25; omega) E B0_int +
        sqrtU T (a4Box (by have := stage1_Mhuge_ge_mCore; have := mCoreHQ_ge_25; omega) E B0_int *
          A0Box (by have := stage1_Mhuge_ge_mCore; have := mCoreHQ_ge_25; omega) E B0_int))
      (M2Box (by have := stage1_Mhuge_ge_mCore; have := mCoreHQ_ge_25; omega) E B0_int))
    (htype1_0 : M2Box (by have := stage1_Mhuge_ge_mCore; have := mCoreHQ_ge_25; omega) E B0_int <
      a4Box (by have := stage1_Mhuge_ge_mCore; have := mCoreHQ_ge_25; omega) E B0_int)
    (hρ0_inf : IsInfinitesimal (sqrtU T
      (M2Box (by have := stage1_Mhuge_ge_mCore; have := mCoreHQ_ge_25; omega) E B0_int /
       a4Box (by have := stage1_Mhuge_ge_mCore; have := mCoreHQ_ge_25; omega) E B0_int)))
    (p_1 : ℝ × ℝ) (hp1 : p_1.1 ^ 2 + p_1.2 ^ 2 = 1) (hp1_x : p_1.1 ≠ 0)
    (off : Fin 3 → ℕ) (hoff : ∀ j, off j + stage1_Mrot ≤ stage1_Mhuge)
    -- Every size-`M_s` sub-box inside `B₀_int` is strictly quadratic-dominated in `E`
    (hsub_dom : ∀ (B' : Fin 3 → Fin stage1_Ms → Fin stage1_Mhuge), (∀ j, StrictMono (B' j)) →
      let hm_s : 1 ≤ stage1_Ms := by have := stage1_Ms_ge; have := mCoreHQ_ge_25; omega
      let B_orig : Fin 3 → Fin stage1_Ms → Fin M := fun j i => B0_int j (B' j i)
      0 < M2Box hm_s E B_orig ∧
      IsLittleO (A0Box hm_s E B_orig + sqrtU T (a4Box hm_s E B_orig * A0Box hm_s E B_orig)) (M2Box hm_s E B_orig))
    -- Locked witnesses on the core `B₀*` in the boosted frame `E_b`
    (hEb_nd :
      let hm_h : 1 ≤ stage1_Mhuge := by have := stage1_Mhuge_ge_mCore; have := mCoreHQ_ge_25; omega
      let e_top0 := E (fun j => B0_int j ⟨stage1_Mhuge - 1, by omega⟩) true
      let ρ₀ := sqrtU T (M2Box hm_h E B0_int / a4Box hm_h E B0_int)
      let E_b : (Fin 3 → Fin stage1_Mhuge) → Bool → ShapeEllipseU T := fun x a =>
        boostShapeEllipseU (e_top0.northNorm (E (fun j => B0_int j (x j)) a)) ρ₀
          (by rw [← e_top0.northNorm_self]; exact (northNorm_subset_iff e_top0 _ _).mpr ((hord _ _ a true).mp ⟨fun j => (hB0 j).monotone (by change (x j).1 ≤ stage1_Mhuge - 1; omega), Or.inr rfl⟩))
          (sqrtU_pos T (div_pos hM2_0 (lt_trans hM2_0 htype1_0)))
      (∀ z, (E_b z true).nearDisk (200 * M2Box hm_h E B0_int)) ∧
      IsInfinitesimal (200 * M2Box hm_h E B0_int) ∧
      ∀ (y z : Fin 3 → Fin stage1_Mhuge),
        (∀ j, (y j).1 < off j + stage1_Mrot) →
        (∀ j, off j ≤ (z j).1) →
        ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
          (E_b z true).supportFn u < (E_b y false).supportFn u →
          IsInfinitesimal (u.1 - ofReal T p_1.1) ∧ IsInfinitesimal (u.2 - ofReal T p_1.2)) :
    False := by
  classical
  have hm_h : 1 ≤ stage1_Mhuge := by have := stage1_Mhuge_ge_mCore; have := mCoreHQ_ge_25; omega
  have hm_s_core : mCoreHQ ≤ stage1_Ms := by have := stage1_Ms_ge; omega
  have hm_s : 1 ≤ stage1_Ms := by have := stage1_Ms_ge; have := mCoreHQ_ge_25; omega
  set e_top0 := E (fun j => B0_int j ⟨stage1_Mhuge - 1, by omega⟩) true
  set ρ₀ := sqrtU T (M2Box hm_h E B0_int / a4Box hm_h E B0_int)
  have hρ0_pos : 0 < ρ₀ := sqrtU_pos T (div_pos hM2_0 (lt_trans hM2_0 htype1_0))
  let E_b : (Fin 3 → Fin stage1_Mhuge) → Bool → ShapeEllipseU T := fun x a =>
    boostShapeEllipseU (e_top0.northNorm (E (fun j => B0_int j (x j)) a)) ρ₀
      (by
        rw [← e_top0.northNorm_self]
        exact (northNorm_subset_iff e_top0 _ _).mpr
          ((hord _ _ a true).mp ⟨fun j => (hB0 j).monotone (by change (x j).1 ≤ stage1_Mhuge - 1; omega), Or.inr rfl⟩))
      hρ0_pos
  obtain ⟨hEb_near, h200M2_inf, hEb_lock⟩ := hEb_nd
  set s_b := 200 * M2Box hm_h E B0_int
  have hs_b0 : 0 ≤ s_b := by linarith only [hM2_0]
  have hs_b_small : s_b ≤ (1 / 100000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp h200M2_inf) (1 / 100000) (by norm_num)
    rw [abs_of_nonneg hs_b0, map_div₀, map_one, map_ofNat] at h; exact h.le
  -- Choose standard rotation angle `θ₀ : ℝ` with `(cos θ₀, sin θ₀) = (p_1.2, p_1.1)` so `R(0, 1) = p_1`!
  obtain ⟨θ₀, hcos0, hsin0⟩ := exists_cos_sin_of_sq_add_sq_eq_one (u := (p_1.2, p_1.1)) (by dsimp only; linarith)
  set c0T := cosU T (ofReal T θ₀)
  set s0T := sinU T (ofReal T θ₀)
  have hc0_eq : c0T = ofReal T p_1.2 := by dsimp only [c0T, cosU]; rw [lift1_ofReal Real.cos T θ₀, hcos0]
  have hs0_eq : s0T = ofReal T p_1.1 := by dsimp only [s0T, sinU]; rw [lift1_ofReal Real.sin T θ₀, hsin0]
  have hcs0 : c0T ^ 2 + s0T ^ 2 = 1 := cosU_sq_add_sinU_sq T (ofReal T θ₀)
  -- Restrict `E_b` to core `B₀* ≅ [M_rot]³` and rotate by `θ₀`!
  let core : Fin 3 → Fin stage1_Mrot → Fin stage1_Mhuge := fun j i => ⟨off j + i.1, by have := hoff j; omega⟩
  have hcore_mono : ∀ j, StrictMono (core j) := fun j a b h => by simp only [core, Fin.lt_def] at h ⊢; omega
  let E_rot : (Fin 3 → Fin stage1_Mrot) → Bool → ShapeEllipseU T :=
    fun x a => (E_b (fun j => core j (x j)) a).rotate (ofReal T θ₀)
  have hErot_ord : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E_rot x a).toSet ⊆ (E_rot y b).toSet := fun x y a b => by
    dsimp only [E_rot, E_b]
    rw [rotate_subset_iff, ← boostShapeEllipseU_subset_iff, northNorm_subset_iff, ← hord]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun j => (hB0 j).monotone ((hcore_mono j).monotone (h1 j)), h2⟩,
           fun ⟨h1, h2⟩ => ⟨fun j => (hcore_mono j).le_iff_le.mp ((hB0 j).le_iff_le.mp (h1 j)), h2⟩⟩
  have hErot_disk : ∀ z, (E_rot z true).toSet ⊆ unitDisk2DU T := fun z => by
    have hru : ((unitDisk T).rotate (ofReal T θ₀)).toSet = unitDisk2DU T := by
      have := rotNP_unitDisk (T := T) (-ofReal T θ₀)
      simpa [rotNP, neg_neg] using this
    rw [← hru]; exact (rotate_subset_iff _ _ _).mpr (by rw [unitDisk_toSet]; exact boostShapeEllipseU_subset_unitDisk T _ _ _ hρ0_pos)
  have hErot_nd : ∀ z, (E_rot z true).nearDisk s_b := fun z α => by
    dsimp only [E_rot]; rw [rotate_supportTheta]; exact hEb_near _ _
  -- Every witness `u` of `E_rot(y, A) ⊈ E_rot(z, B)` concentrates infinitesimally at `(0, +1)`!
  have hErot_wit : ∀ y z u, u.1 ^ 2 + u.2 ^ 2 = 1 → (E_rot z true).supportFn u < (E_rot y false).supportFn u →
      u ≠ (0, -1) ∧ IsInfinitesimal (u.1 / (1 + u.2)) := fun y z u hu hsep => by
    set v : T.carrier × T.carrier := (c0T * u.1 + s0T * u.2, -s0T * u.1 + c0T * u.2)
    have hv_unit : v.1 ^ 2 + v.2 ^ 2 = 1 := by dsimp only [v]; nlinarith only [hu, hcs0]
    have hsf_rot : ∀ e : ShapeEllipseU T, (e.rotate (ofReal T θ₀)).supportFn u = e.supportFn v := fun e => by
      dsimp only [rotate, v, c0T, s0T]; rw [e.affineMap_supportFn]; simp only [zero_mul, add_zero, zero_add]
    rw [hsf_rot, hsf_rot] at hsep
    have hlock := hEb_lock (fun j => core j (y j)) (fun j => core j (z j))
      (fun j => by dsimp only [core]; exact Nat.add_lt_add_left (y j).2 (off j))
      (fun j => by dsimp only [core]; exact Nat.le_add_right _ _)
      v hv_unit hsep
    have hu1_eq : u.1 = c0T * (v.1 - s0T) - s0T * (v.2 - c0T) := by
      dsimp only [v]; linear_combination u.1 * hcs0.symm
    have hu2_eq : u.2 - 1 = s0T * (v.1 - s0T) + c0T * (v.2 - c0T) := by
      dsimp only [v]; linear_combination (u.2 - 1) * hcs0.symm
    rw [← hs0_eq, ← hc0_eq] at hlock
    have hc0_fin : IsFinite c0T := by rw [hc0_eq]; exact isFinite_ofReal T p_1.2
    have hs0_fin : IsFinite s0T := by rw [hs0_eq]; exact isFinite_ofReal T p_1.1
    have hu1_inf : IsInfinitesimal u.1 := by
      rw [hu1_eq]; exact (hc0_fin.mul_infinitesimal hlock.1).sub (hs0_fin.mul_infinitesimal hlock.2)
    have hu2_inf : IsInfinitesimal (u.2 - 1) := by
      rw [hu2_eq]; exact (hs0_fin.mul_infinitesimal hlock.1).add (hc0_fin.mul_infinitesimal hlock.2)
    have hu2_gt0 : (1 / 2 : T.carrier) < u.2 := by
      have h := (isInfinitesimal_iff_lt.mp hu2_inf) (1 / 2) (by norm_num)
      rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_lt.mp h).1]
    have hne : u ≠ (0, -1) := fun h => by rw [h] at hu2_gt0; norm_num at hu2_gt0
    have h1pu : (1 : T.carrier) < 1 + u.2 := by linarith only [hu2_gt0]
    have hinv_fin : IsFinite (1 + u.2)⁻¹ := ⟨1, by
      rw [abs_of_pos (inv_pos.mpr (by linarith)), map_one, inv_le_one₀ (by linarith)]; exact h1pu.le⟩
    exact ⟨hne, by rw [div_eq_mul_inv]; exact hu1_inf.mul_finite hinv_fin⟩
  -- Key Step: Uniform standard bound `a4Box_rot ≤ K0 * max(A0Box_rot, M2Box_rot)` for every size-`M_s` sub-box `B' ⊆ B₀*`!
  set δp : ℝ := min (1 - p_1.2) (1 + p_1.2)
  have hδp_pos : 0 < δp := by
    have h1 : 0 < 1 - p_1.2 := by nlinarith [hp1, sq_pos_of_ne_zero hp1_x]
    have h2 : 0 < 1 + p_1.2 := by nlinarith [hp1, sq_pos_of_ne_zero hp1_x]
    exact lt_min h1 h2
  set t0 : ℝ := min (1 / 10) (δp ^ 2 / 400)
  have ht0_pos : 0 < t0 := lt_min (by norm_num) (by positivity)
  set K0 : ℕ := Nat.ceil (1 / t0 ^ 4) + 1
  have hK0_pos : 1 ≤ K0 := by omega
  have hK0_inv : (1 : ℝ) / (K0 : ℝ) ≤ t0 ^ 4 := by
    have h1 : 1 / t0 ^ 4 ≤ (K0 : ℝ) := by
      have := Nat.le_ceil (1 / t0 ^ 4); dsimp only [K0]; push_cast; linarith
    have hK_pos : (0 : ℝ) < K0 := by exact_mod_cast hK0_pos
    rw [div_le_iff₀ hK_pos]
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg ht0_pos.le 4)
    have h3 : 1 / t0 ^ 4 * t0 ^ 4 = 1 := by field_simp [ht0_pos.ne']
    linarith
  have ha4_rot_le : ∀ (B' : Fin 3 → Fin stage1_Ms → Fin stage1_Mrot), (∀ j, StrictMono (B' j)) →
      a4Box hm_s E_rot B' ≤ ofReal T K0 * max (A0Box hm_s E_rot B') (M2Box hm_s E_rot B') := by
    intro B' hB'
    set A0r := A0Box hm_s E_rot B'; set M2r := M2Box hm_s E_rot B'; set a4r := a4Box hm_s E_rot B'
    by_contra hgt; push Not at hgt
    have hmono_rot : ∀ x y, x ≤ y → (E_rot x true).toSet ⊆ (E_rot y true).toSet := fun x y h => (hErot_ord x y true true).mp ⟨h, Or.inr rfl⟩
    have hA0r_nn : 0 ≤ A0r := A0Box_nonneg hm_s hmono_rot B' hB'
    have hM2r_nn : 0 ≤ M2r := M2Box_nonneg hm_s E_rot B'
    have hK0_posT : (0 : T.carrier) < ofReal T K0 := by
      rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by exact_mod_cast hK0_pos)
    have ha4r_pos : 0 < a4r := lt_of_le_of_lt (mul_nonneg hK0_posT.le (le_trans hA0r_nn (le_max_left _ _))) hgt
    have ht0T_pos : 0 < ofReal T t0 := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T ht0_pos
    have hmax_le : max A0r M2r ≤ ofReal T t0 ^ 4 * a4r := by
      have h1 : max A0r M2r ≤ (ofReal T K0)⁻¹ * a4r := by
        rw [← div_eq_inv_mul, le_div_iff₀ hK0_posT]; linarith only [hgt]
      have h2 : (ofReal T K0)⁻¹ ≤ ofReal T t0 ^ 4 := by
        have h := (ofReal_le_iff T).mpr hK0_inv
        rwa [map_div₀, map_one, one_div, map_pow] at h
      exact le_trans h1 (mul_le_mul_of_nonneg_right h2 ha4r_pos.le)
    -- Pick vertex `z4` attaining `a4r = (boxNorthNorm E_rot B' z4).dualCoeff4`
    obtain ⟨z4, _, hz4_eq⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨fun _ => ⟨0, by omega⟩⟩)
      (fun z : Fin 3 → Fin stage1_Ms => (boxNorthNorm hm_s E_rot B' z).dualCoeff4)
    set G := boxNorthNorm hm_s E_rot B' z4
    have hG4 : G.dualCoeff4 = a4r := hz4_eq.symm
    have hGB : G.toSet ⊆ unitDisk2DU T := by
      dsimp only [G, boxNorthNorm]
      rw [← (E_rot _ true).northNorm_self]
      exact (northNorm_subset_iff _ _ _).mpr (hmono_rot _ _ fun j => (hB' j).monotone (by change (z4 j).1 ≤ stage1_Ms - 1; omega))
    have hq_nn : ∀ w, 0 ≤ G.dualCoeff0 + G.dualCoeff1 * w + G.dualCoeff2 * w ^ 2 + G.dualCoeff3 * w ^ 3 + G.dualCoeff4 * w ^ 4 := fun w => by
      rw [← dualQuartic_eq_poly_ultra]; exact (dualQuartic_part1_ultra T G hGB w).2.1
    have hqb := nonneg_quartic_coeff_bounds_ultra T _ _ _ _ _ hq_nn
    set t := ofReal T t0
    have ht_le10 : t ≤ 1 / 10 := by
      have h := (ofReal_le_iff T).mpr (min_le_left (1 / 10 : ℝ) (δp ^ 2 / 400))
      rwa [map_div₀, map_one, map_ofNat] at h
    have ht_leδ : t ≤ ofReal T δp ^ 2 / 400 := by
      have h := (ofReal_le_iff T).mpr (min_le_right (1 / 10 : ℝ) (δp ^ 2 / 400))
      rwa [map_div₀, map_pow, map_ofNat] at h
    have hG0_le : G.dualCoeff0 ≤ t ^ 4 * a4r := le_trans (le_A0Box hm_s E_rot B' z4) (le_trans (le_max_left _ _) hmax_le)
    have hG2_hi : max 0 G.dualCoeff2 ≤ t ^ 4 * a4r := le_trans (le_M2Box hm_s E_rot B' z4) (le_trans (le_max_right _ _) hmax_le)
    have hsq04 : sqrtU T (G.dualCoeff0 * G.dualCoeff4) ≤ t ^ 2 * a4r := by
      have h1 : G.dualCoeff0 * G.dualCoeff4 ≤ (t ^ 2 * a4r) ^ 2 := by
        rw [hG4]; have hmul := mul_le_mul_of_nonneg_right hG0_le ha4r_pos.le
        linarith only [hmul, show (t ^ 2 * a4r) ^ 2 = t ^ 4 * a4r * a4r by ring]
      have hsq := sqrtU_sq T (mul_nonneg hqb.1 hqb.2.1)
      have hnn : 0 ≤ t ^ 2 * a4r := by positivity
      nlinarith only [h1, hsq, sqrtU_nonneg T (G.dualCoeff0 * G.dualCoeff4), hnn]
    have hΓ_le : max 0 G.dualCoeff2 + 2 * sqrtU T (G.dualCoeff0 * G.dualCoeff4) ≤ 3 * t ^ 2 * a4r := by
      have ht4_le2 : t ^ 4 ≤ t ^ 2 := by
        have ht1 : t ≤ 1 := by linarith only [ht_le10]
        have hsq : t ^ 2 ≤ 1 := by nlinarith only [ht0T_pos, ht1]
        have : t ^ 4 = t ^ 2 * t ^ 2 := by ring
        nlinarith only [this, hsq, sq_nonneg t]
      nlinarith only [hG2_hi, hsq04, ht4_le2, ha4r_pos]
    have hG2_abs : |G.dualCoeff2| ≤ 2 * t ^ 2 * a4r := by
      rw [abs_le]; constructor
      · linarith only [hqb.2.2.1, hsq04]
      · have h1 := le_trans (le_max_right 0 G.dualCoeff2) hG2_hi
        have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht0T_pos, ht_le10]
        have ht4_le2 : t ^ 4 ≤ t ^ 2 := by nlinarith only [ht2, sq_nonneg t, show t ^ 4 = t ^ 2 * t ^ 2 by ring]
        nlinarith only [h1, ht4_le2, ha4r_pos]
    have hG1_abs : |G.dualCoeff1| ≤ 14 * t * a4r := by
      have h1 : G.dualCoeff0 * (max 0 G.dualCoeff2 + 2 * sqrtU T (G.dualCoeff0 * G.dualCoeff4)) ≤ (2 * t * a4r) ^ 2 := by
        have hm := mul_le_mul hG0_le hΓ_le (add_nonneg (le_max_left _ _) (mul_nonneg (by norm_num) (sqrtU_nonneg T (G.dualCoeff0 * G.dualCoeff4)))) (by positivity)
        have ht6 : t ^ 6 ≤ t ^ 2 := by
          have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht0T_pos, ht_le10]
          have : t ^ 6 = t ^ 2 * t ^ 2 * t ^ 2 := by ring
          nlinarith only [this, ht2, sq_nonneg t]
        have hstep : (t ^ 4 * a4r) * (3 * t ^ 2 * a4r) = 3 * t ^ 6 * a4r ^ 2 := by ring
        have h4 : (2 * t * a4r) ^ 2 = 4 * t ^ 2 * a4r ^ 2 := by ring
        nlinarith only [hm, hstep, h4, ht6, sq_nonneg a4r, sq_nonneg t]
      have hsq := sqrtU_sq T (mul_nonneg hqb.1 (add_nonneg (le_max_left (0 : T.carrier) G.dualCoeff2) (mul_nonneg (by norm_num : (0 : T.carrier) ≤ 2) (sqrtU_nonneg T (G.dualCoeff0 * G.dualCoeff4)))))
      have hs : sqrtU T (G.dualCoeff0 * (max 0 G.dualCoeff2 + 2 * sqrtU T (G.dualCoeff0 * G.dualCoeff4))) ≤ 2 * t * a4r := by
        have hnn : 0 ≤ 2 * t * a4r := by positivity
        nlinarith only [h1, hsq, sqrtU_nonneg T (G.dualCoeff0 * (max 0 G.dualCoeff2 + 2 * sqrtU T (G.dualCoeff0 * G.dualCoeff4))), hnn]
      linarith only [hqb.2.2.2.1, hs]
    have hG3_abs : |G.dualCoeff3| ≤ 16 * t * a4r := by
      have h1 : G.dualCoeff4 * (max 0 G.dualCoeff2 + 2 * sqrtU T (G.dualCoeff0 * G.dualCoeff4)) ≤ (2 * t * a4r) ^ 2 := by
        calc G.dualCoeff4 * (max 0 G.dualCoeff2 + 2 * sqrtU T (G.dualCoeff0 * G.dualCoeff4))
            = a4r * (max 0 G.dualCoeff2 + 2 * sqrtU T (G.dualCoeff0 * G.dualCoeff4)) := by rw [hG4]
          _ ≤ a4r * (3 * t ^ 2 * a4r) := mul_le_mul_of_nonneg_left hΓ_le ha4r_pos.le
          _ ≤ (2 * t * a4r) ^ 2 := by nlinarith only [sq_nonneg (t * a4r)]
      have hsq := sqrtU_sq T (mul_nonneg hqb.2.1 (add_nonneg (le_max_left (0 : T.carrier) G.dualCoeff2) (mul_nonneg (by norm_num : (0 : T.carrier) ≤ 2) (sqrtU_nonneg T (G.dualCoeff0 * G.dualCoeff4)))))
      have hs : sqrtU T (G.dualCoeff4 * (max 0 G.dualCoeff2 + 2 * sqrtU T (G.dualCoeff0 * G.dualCoeff4))) ≤ 2 * t * a4r := by
        have hnn : 0 ≤ 2 * t * a4r := by positivity
        nlinarith only [h1, hsq, sqrtU_nonneg T (G.dualCoeff4 * (max 0 G.dualCoeff2 + 2 * sqrtU T (G.dualCoeff0 * G.dualCoeff4))), hnn]
      linarith only [hqb.2.2.2.2, hs]
    -- Lower bound `1 - G.supportFn vu ≥ (1 / 8) * ((1 - vu.2)^2 - 70 * t) * a4r` for ANY unit `vu`!
    have hG_lo_any : ∀ vu : T.carrier × T.carrier, vu.1 ^ 2 + vu.2 ^ 2 = 1 →
        ((1 - vu.2) ^ 2 - 70 * t) * a4r ≤ 8 * (1 - G.supportFn vu) := fun vu hvu => by
      have hvu1 : |vu.1| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hvu, sq_nonneg vu.2]
      have hvu2 : -1 ≤ vu.2 ∧ vu.2 ≤ 1 := by constructor <;> nlinarith only [hvu, sq_nonneg vu.1]
      -- Bound `qHom_U(vu) ≤ 8 * (1 - G.supportFn vu)`!
      have hqhom_le : G.dualCoeff0 * (1 + vu.2) ^ 2 + G.dualCoeff1 * vu.1 * (1 + vu.2) +
          G.dualCoeff2 * vu.1 ^ 2 + G.dualCoeff3 * vu.1 * (1 - vu.2) + G.dualCoeff4 * (1 - vu.2) ^ 2 ≤
          8 * (1 - G.supportFn vu) := by
        by_cases hsp : vu = (0, -1)
        · rw [hsp]; simp only [add_neg_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero, zero_add, sub_neg_eq_add]
          have hfac : G.dualCoeff4 = (1 - G.supportFn (0, -1)) * (1 + G.supportFn (0, 1)) := by
            have hw1 : G.halfWidth (0, 1) = sqrtU T G.s22 := by simp [halfWidth, quadForm]
            have hw2 : G.halfWidth (0, -1) = sqrtU T G.s22 := by simp [halfWidth, quadForm]
            have hsq := sqrtU_sq T G.s22_pos.le
            dsimp only [ShapeEllipseU.dualCoeff4, supportFn]; rw [hw1, hw2]; nlinarith only [hsq]
          have hhi1 : G.supportFn (0, 1) ≤ 1 := by
            have h := (subset_iff_supportFn_le T G (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, 1)
            have hu1 : (unitDisk T).supportFn (0, 1) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
            linarith
          have hhi2 : G.supportFn (0, -1) ≤ 1 := by
            have h := (subset_iff_supportFn_le T G (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, -1)
            have hu1 : (unitDisk T).supportFn (0, -1) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
            linarith
          have h4 : (1 + 1 : T.carrier) ^ 2 = 4 := by norm_num
          rw [h4, hfac]; nlinarith only [hhi1, hhi2]
        · obtain ⟨hvu2_ne, hst⟩ := uStereoU_eq_of_ne_south hvu hsp
          set w := vu.1 / (1 + vu.2)
          have h1w : 0 < 1 + w ^ 2 := by positivity
          have h1p : 1 + vu.2 ≠ 0 := fun h => hvu2_ne (by linarith)
          have h2eq : (1 + vu.2) * (1 + w ^ 2) = 2 := by
            dsimp only [w]; field_simp [h1p]; nlinarith only [hvu]
          have hq_id : G.dualCoeff0 * (1 + vu.2) ^ 2 + G.dualCoeff1 * vu.1 * (1 + vu.2) +
              G.dualCoeff2 * vu.1 ^ 2 + G.dualCoeff3 * vu.1 * (1 - vu.2) + G.dualCoeff4 * (1 - vu.2) ^ 2 =
              4 / (1 + w ^ 2) ^ 2 * G.dualQuartic w := by
            rw [dualQuartic_eq_poly_ultra]
            have h1 : 1 + vu.2 = 2 / (1 + w ^ 2) := (eq_div_iff h1w.ne').mpr h2eq
            have h2 : vu.1 = 2 * w / (1 + w ^ 2) := by
              have := congrArg Prod.fst hst; dsimp only [uStereoU] at this; exact this.symm
            have h3 : 1 - vu.2 = 2 * w ^ 2 / (1 + w ^ 2) := by
              have := congrArg Prod.snd hst; dsimp only [uStereoU] at this; rw [← this]; field_simp [h1w.ne']; ring
            rw [h1, h2, h3]; field_simp [h1w.ne']; ring
          have hup := (dualQuartic_part1_ultra T G hGB w).2.2.2
          rw [hst] at hup
          rw [hq_id]
          have hden : 0 < (1 + w ^ 2) ^ 2 := by positivity
          have hmul := mul_le_mul_of_nonneg_left hup (by norm_num : (0 : T.carrier) ≤ 8)
          have hsimp : 8 * (G.dualQuartic w / (2 * (1 + w ^ 2) ^ 2)) = 4 / (1 + w ^ 2) ^ 2 * G.dualQuartic w := by
            field_simp [hden.ne']; ring
          linarith only [hmul, hsimp]
      -- Lower bound the LHS of `hqhom_le` using `|A0|, |A1|, |A2|, |A3|`!
      have ht0_b : 0 ≤ G.dualCoeff0 * (1 + vu.2) ^ 2 := mul_nonneg hqb.1 (sq_nonneg _)
      have ht1_b : |G.dualCoeff1 * vu.1 * (1 + vu.2)| ≤ 28 * t * a4r := by
        rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1 + vu.2 by linarith only [hvu2.1]), mul_assoc]
        have h1 : |vu.1| * (1 + vu.2) ≤ 2 := by nlinarith only [hvu1, hvu2.1, hvu2.2, abs_nonneg vu.1]
        have h2 := mul_le_mul hG1_abs h1 (mul_nonneg (abs_nonneg vu.1) (by linarith only [hvu2.1])) (by positivity)
        linarith only [h2]
      have ht2_b : |G.dualCoeff2 * vu.1 ^ 2| ≤ 2 * t * a4r := by
        rw [abs_mul, abs_pow, sq_abs]
        have hv12 : vu.1 ^ 2 ≤ 1 := by nlinarith only [hvu, sq_nonneg vu.2]
        have ht2_le : t ^ 2 ≤ t := by nlinarith only [ht0T_pos, ht_le10]
        have h1 := mul_le_mul hG2_abs hv12 (sq_nonneg vu.1) (by positivity)
        nlinarith only [h1, ht2_le, ha4r_pos]
      have ht3_b : |G.dualCoeff3 * vu.1 * (1 - vu.2)| ≤ 32 * t * a4r := by
        rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1 - vu.2 by linarith only [hvu2.2]), mul_assoc]
        have h1 : |vu.1| * (1 - vu.2) ≤ 2 := by nlinarith only [hvu1, hvu2.1, hvu2.2, abs_nonneg vu.1]
        have h2 := mul_le_mul hG3_abs h1 (mul_nonneg (abs_nonneg vu.1) (by linarith only [hvu2.2])) (by positivity)
        linarith only [h2]
      have h1 := (abs_le.mp ht1_b).1; have h2 := (abs_le.mp ht2_b).1; have h3 := (abs_le.mp ht3_b).1
      rw [hG4] at hqhom_le
      nlinarith only [hqhom_le, ht0_b, h1, h2, h3, ht0T_pos, ha4r_pos]
    -- Compare `G` (`E_rot`) with `Gb := boxNorthNorm E_b (core ∘ B') z4` at `(0, +1)` and `(0, -1)`!
    -- Pull `u_N = (0, 1)` and `u_S = (0, -1)` in `E_b` to `E_rot`:
    -- `(E_rot top).supportFn u' - (E_rot z4).supportFn u' = r * (1 - G.supportFn vu)` with `r ≥ 1/2` and `|vu.2 - u'.2| ≤ 1/100 * δp`!
    set B_b : Fin 3 → Fin stage1_Ms → Fin stage1_Mhuge := fun j i => core j (B' j i)
    have hB_b : ∀ j, StrictMono (B_b j) := fun j => (hcore_mono j).comp (hB' j)
    set et_r := E_rot (fun j => B' j ⟨stage1_Ms - 1, by omega⟩) true
    set ez_r := E_rot (fun j => B' j (z4 j)) true
    set et_b := E_b (fun j => B_b j ⟨stage1_Ms - 1, by omega⟩) true
    set ez_b := E_b (fun j => B_b j (z4 j)) true
    -- Helper: for any unit `u'` in `E_rot`, `et_r.supportFn u' - ez_r.supportFn u' = r * (1 - G.supportFn vu)`
    -- with `1/2 ≤ r ≤ 2` and `|vu.2 - u'.2| ≤ 10 * s_b`!
    have hpull_G : ∀ u' : T.carrier × T.carrier, u'.1 ^ 2 + u'.2 ^ 2 = 1 →
        ∃ (vu : T.carrier × T.carrier) (r : T.carrier),
          vu.1 ^ 2 + vu.2 ^ 2 = 1 ∧ (1 / 2 : T.carrier) ≤ r ∧ r ≤ 2 ∧
          |vu.2 - u'.2| ≤ 100 * s_b ∧
          et_r.supportFn u' - ez_r.supportFn u' = r * (1 - G.supportFn vu) := fun u' hu' => by
      have hsup2 : ∀ v : T.carrier × T.carrier, v.1 ^ 2 + v.2 ^ 2 = 1 →
          1 - s_b ≤ et_r.halfWidth v ∧ et_r.halfWidth v ≤ 1 := fun v hv => by
        have hneg : (-v.1) ^ 2 + (-v.2) ^ 2 = 1 := by linarith
        obtain ⟨α1, hc1, hs1⟩ := exists_cosU_sinU T v hv
        obtain ⟨α2, hc2, hs2⟩ := exists_cosU_sinU T (-v.1, -v.2) hneg
        have hl1 : -s_b ≤ et_r.supportTheta α1 - 1 := (abs_le.mp (hErot_nd (fun j => B' j ⟨stage1_Ms - 1, by omega⟩) α1)).1
        have hl2 : -s_b ≤ et_r.supportTheta α2 - 1 := (abs_le.mp (hErot_nd (fun j => B' j ⟨stage1_Ms - 1, by omega⟩) α2)).1
        have he1 : et_r.supportFn v = et_r.supportTheta α1 := by rw [supportTheta, hc1, hs1]
        have he2 : et_r.supportFn (-v.1, -v.2) = et_r.supportTheta α2 := by rw [supportTheta, hc2, hs2]
        have hh1 := (subset_iff_supportFn_le T et_r (unitDisk T)).mp (by rw [unitDisk_toSet]; exact hErot_disk _) v
        have hh2 := (subset_iff_supportFn_le T et_r (unitDisk T)).mp (by rw [unitDisk_toSet]; exact hErot_disk _) (-v.1, -v.2)
        have hu1 := unitDisk_supportFn_of_unit hv
        have hu2 := unitDisk_supportFn_of_unit (v := (-v.1, -v.2)) hneg
        have hsum : et_r.supportFn v + et_r.supportFn (-v.1, -v.2) = 2 * et_r.halfWidth v := by
          have hqn : et_r.quadForm (-v.1, -v.2) = et_r.quadForm v := by simp [quadForm]
          simp only [supportFn, halfWidth, hqn]; ring
        constructor <;> linarith only [hl1, hl2, he1, he2, hh1, hh2, hu1, hu2, hsum]
      have h10 := hsup2 (1, 0) (by norm_num); have h01 := hsup2 (0, 1) (by norm_num)
      have hs11 : (1 - s_b) ^ 2 ≤ et_r.s11 ∧ et_r.s11 ≤ 1 := by
        have hsq : et_r.s11 = (et_r.halfWidth (1, 0)) ^ 2 := by rw [et_r.halfWidth_sq]; simp [quadForm]
        constructor <;> nlinarith only [hsq, h10.1, h10.2, hs_b0, hs_b_small]
      have hs22 : (1 - s_b) ^ 2 ≤ et_r.s22 ∧ et_r.s22 ≤ 1 := by
        have hsq : et_r.s22 = (et_r.halfWidth (0, 1)) ^ 2 := by rw [et_r.halfWidth_sq]; simp [quadForm]
        constructor <;> nlinarith only [hsq, h01.1, h01.2, hs_b0, hs_b_small]
      set s2 := sqrtU T (1 / 2 : T.carrier)
      have hs2_sq : s2 ^ 2 = (1 / 2 : T.carrier) := sqrtU_sq T (by norm_num)
      have hp := hsup2 (s2, s2) (by nlinarith only [hs2_sq]); have hm := hsup2 (s2, -s2) (by nlinarith only [hs2_sq])
      have hs12 : |et_r.s12| ≤ 2 * s_b := by
        have hqp : et_r.quadForm (s2, s2) = (et_r.s11 + et_r.s22) / 2 + et_r.s12 := by
          simp only [quadForm]; rw [show 2 * et_r.s12 * s2 * s2 = 2 * et_r.s12 * s2 ^ 2 by ring, hs2_sq]; ring
        have hqm : et_r.quadForm (s2, -s2) = (et_r.s11 + et_r.s22) / 2 - et_r.s12 := by
          simp only [quadForm]; rw [show 2 * et_r.s12 * s2 * -s2 = -(2 * et_r.s12 * s2 ^ 2) by ring, show (-s2) ^ 2 = s2 ^ 2 by ring, hs2_sq]; ring
        have hqp_hi : et_r.quadForm (s2, s2) ≤ 1 := by rw [← et_r.halfWidth_sq]; nlinarith only [hp.1, hp.2, hs_b0, hs_b_small]
        have hqm_hi : et_r.quadForm (s2, -s2) ≤ 1 := by rw [← et_r.halfWidth_sq]; nlinarith only [hm.1, hm.2, hs_b0, hs_b_small]
        rw [abs_le]; constructor <;> nlinarith only [hqp, hqm, hqp_hi, hqm_hi, hs11.1, hs22.1, hs_b0, hs_b_small]
      have hdet : 1 - 5 * s_b ≤ et_r.det ∧ et_r.det ≤ 1 := by
        have h1 := abs_le.mp hs12; have hsq : et_r.s12 ^ 2 ≤ 4 * s_b ^ 2 := by nlinarith only [h1.1, h1.2]
        have hdeq : et_r.det = et_r.s11 * et_r.s22 - et_r.s12 ^ 2 := rfl
        constructor <;> nlinarith only [hdeq, hs11.1, hs11.2, hs22.1, hs22.2, hsq, sq_nonneg et_r.s12, hs_b0, hs_b_small]
      set m11 := sqrtU T (et_r.s22 / et_r.det); set m12 := -et_r.s12 / sqrtU T (et_r.s22 * et_r.det); set m22 := 1 / sqrtU T et_r.s22
      have hw2_pos : 0 < sqrtU T et_r.s22 := sqrtU_pos T et_r.s22_pos
      have hw2_b : 1 - s_b ≤ sqrtU T et_r.s22 ∧ sqrtU T et_r.s22 ≤ 1 := by
        have hsq := sqrtU_sq T et_r.s22_pos.le; constructor <;> nlinarith only [hsq, hs22.1, hs22.2, hw2_pos, hs_b0, hs_b_small]
      have hm22_b : 1 ≤ m22 ∧ m22 ≤ 1 + 2 * s_b := by
        dsimp only [m22]; constructor
        · rw [one_le_div hw2_pos]; exact hw2_b.2
        · rw [div_le_iff₀ hw2_pos]; nlinarith only [hw2_b.1, hs_b0, hs_b_small]
      have hm11_pos : 0 < m11 := sqrtU_pos T (div_pos et_r.s22_pos et_r.det_pos)
      have hm11_b : 1 - 2 * s_b ≤ m11 ∧ m11 ≤ 1 + 5 * s_b := by
        have hsq : m11 ^ 2 = et_r.s22 / et_r.det := sqrtU_sq T (div_nonneg et_r.s22_pos.le et_r.det_pos.le)
        constructor
        · have hlo : (1 - 2 * s_b) ^ 2 ≤ et_r.s22 / et_r.det := by rw [le_div_iff₀ et_r.det_pos]; nlinarith only [hs22.1, hdet.2, hs_b0, hs_b_small]
          nlinarith only [hsq, hlo, hm11_pos, hs_b0, hs_b_small]
        · have hhi : et_r.s22 / et_r.det ≤ (1 + 5 * s_b) ^ 2 := by
            rw [div_le_iff₀ et_r.det_pos]
            have h1 : 1 + 10 * s_b ≤ (1 + 5 * s_b) ^ 2 := by nlinarith only [sq_nonneg s_b]
            have h2 : 1 ≤ (1 + 10 * s_b) * (1 - 5 * s_b) := by nlinarith only [hs_b0, hs_b_small]
            have h3 : (1 + 10 * s_b) * (1 - 5 * s_b) ≤ (1 + 5 * s_b) ^ 2 * et_r.det :=
              mul_le_mul h1 hdet.1 (by linarith only [hs_b0, hs_b_small]) (sq_nonneg _)
            linarith only [hs22.2, h2, h3]
          nlinarith only [hsq, hhi, hm11_pos, hs_b0, hs_b_small]
      have hm12_b : |m12| ≤ 3 * s_b := by
        have hden_pos : 0 < sqrtU T (et_r.s22 * et_r.det) := sqrtU_pos T (mul_pos et_r.s22_pos et_r.det_pos)
        have hden_lo : (9 / 10 : T.carrier) ≤ sqrtU T (et_r.s22 * et_r.det) := by
          have hsq := sqrtU_sq T (mul_nonneg et_r.s22_pos.le et_r.det_pos.le); nlinarith only [hsq, hs22.1, hdet.1, hden_pos, hs_b0, hs_b_small]
        dsimp only [m12]; rw [abs_div, abs_neg, abs_of_pos hden_pos, div_le_iff₀ hden_pos]; nlinarith only [hs12, hden_lo, hs_b0, hs_b_small]
      have hm22_pos : 0 < m22 := by linarith only [hm22_b.1]
      set v1 := u'.1 / m11; set v2 := (u'.2 - m12 * v1) / m22
      have hAT : (m11 * v1 + 0 * v2, m12 * v1 + m22 * v2) = u' := by
        ext <;> dsimp only [v1, v2] <;> field_simp [hm11_pos.ne', hm22_pos.ne'] <;> ring
      have hu1_b : |u'.1| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hu', sq_nonneg u'.2]
      have hu2_b : |u'.2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hu', sq_nonneg u'.1]
      have hv1_diff : |v1 - u'.1| ≤ 10 * s_b := by
        have heq : v1 - u'.1 = u'.1 * (1 - m11) / m11 := by dsimp only [v1]; field_simp [hm11_pos.ne']
        rw [heq, abs_div, abs_mul, abs_of_pos hm11_pos, div_le_iff₀ hm11_pos]
        have h1m : |1 - m11| ≤ 5 * s_b := abs_le.mpr ⟨by linarith only [hm11_b.2], by linarith only [hm11_b.1, hs_b0]⟩
        have hm1 : |u'.1| * |1 - m11| ≤ 5 * s_b := by nlinarith only [hu1_b, h1m, abs_nonneg u'.1, abs_nonneg (1 - m11), hs_b0]
        nlinarith only [hm1, hm11_b.1, hs_b0, hs_b_small]
      have hv2_diff : |v2 - u'.2| ≤ 10 * s_b := by
        have heq : v2 - u'.2 = (u'.2 * (1 - m22) - m12 * v1) / m22 := by dsimp only [v2]; field_simp [hm22_pos.ne']; ring
        rw [heq, abs_div, abs_of_pos hm22_pos, div_le_iff₀ hm22_pos]
        have h1m : |1 - m22| ≤ 2 * s_b := abs_le.mpr ⟨by linarith only [hm22_b.2], by linarith only [hm22_b.1, hs_b0]⟩
        have hv1_le2 : |v1| ≤ 2 := by
          have := abs_sub_abs_le_abs_sub v1 u'.1; linarith only [this, hu1_b, hv1_diff, hs_b0, hs_b_small]
        have ht1 : |u'.2 * (1 - m22)| ≤ 2 * s_b := by rw [abs_mul]; nlinarith only [hu2_b, h1m, abs_nonneg u'.2, hs_b0]
        have ht2 : |m12 * v1| ≤ 6 * s_b := by rw [abs_mul]; nlinarith only [hm12_b, hv1_le2, abs_nonneg v1, hs_b0]
        have htri := abs_sub (u'.2 * (1 - m22)) (m12 * v1)
        nlinarith only [htri, ht1, ht2, hm22_b.1, hs_b0]
      have hr2_diff : |(v1 ^ 2 + v2 ^ 2) - 1| ≤ 50 * s_b := by
        have hid : (v1 ^ 2 + v2 ^ 2) - 1 = (v1 - u'.1) * (v1 + u'.1) + (v2 - u'.2) * (v2 + u'.2) := by
          linear_combination hu'
        have hv1_sum : |v1 + u'.1| ≤ 3 := by
          have := abs_add_le (v1 - u'.1) (2 * u'.1)
          have heq : (v1 - u'.1) + 2 * u'.1 = v1 + u'.1 := by ring
          rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2)] at this
          linarith only [this, hv1_diff, hu1_b, hs_b0, hs_b_small]
        have hv2_sum : |v2 + u'.2| ≤ 3 := by
          have := abs_add_le (v2 - u'.2) (2 * u'.2)
          have heq : (v2 - u'.2) + 2 * u'.2 = v2 + u'.2 := by ring
          rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2)] at this
          linarith only [this, hv2_diff, hu2_b, hs_b0, hs_b_small]
        have ht1 : |(v1 - u'.1) * (v1 + u'.1)| ≤ 30 * s_b := by rw [abs_mul]; nlinarith only [hv1_diff, hv1_sum, abs_nonneg (v1 + u'.1), hs_b0]
        have ht2 : |(v2 - u'.2) * (v2 + u'.2)| ≤ 30 * s_b := by rw [abs_mul]; nlinarith only [hv2_diff, hv2_sum, abs_nonneg (v2 + u'.2), hs_b0]
        have := abs_add_le ((v1 - u'.1) * (v1 + u'.1)) ((v2 - u'.2) * (v2 + u'.2))
        -- Tighter: `|v1 + u'.1| ≤ 2.1`, so `≤ 25 + 25 = 50`!
        have hv1_sum2 : |v1 + u'.1| ≤ 25 / 10 := by
          have := abs_add_le (v1 - u'.1) (2 * u'.1)
          have heq : (v1 - u'.1) + 2 * u'.1 = v1 + u'.1 := by ring
          rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2)] at this
          linarith only [this, hv1_diff, hu1_b, hs_b0, hs_b_small]
        have hv2_sum2 : |v2 + u'.2| ≤ 25 / 10 := by
          have := abs_add_le (v2 - u'.2) (2 * u'.2)
          have heq : (v2 - u'.2) + 2 * u'.2 = v2 + u'.2 := by ring
          rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2)] at this
          linarith only [this, hv2_diff, hu2_b, hs_b0, hs_b_small]
        have ht1' : |(v1 - u'.1) * (v1 + u'.1)| ≤ 25 * s_b := by rw [abs_mul]; nlinarith only [hv1_diff, hv1_sum2, abs_nonneg (v1 + u'.1), hs_b0]
        have ht2' : |(v2 - u'.2) * (v2 + u'.2)| ≤ 25 * s_b := by rw [abs_mul]; nlinarith only [hv2_diff, hv2_sum2, abs_nonneg (v2 + u'.2), hs_b0]
        rw [hid]; linarith only [this, ht1', ht2']
      have hv_pos : 0 < v1 ^ 2 + v2 ^ 2 := by linarith only [(abs_le.mp hr2_diff).1, hs_b0, hs_b_small]
      set r := sqrtU T (v1 ^ 2 + v2 ^ 2)
      have hr_pos : 0 < r := sqrtU_pos T hv_pos
      have hr_sq : r ^ 2 = v1 ^ 2 + v2 ^ 2 := sqrtU_sq T hv_pos.le
      have hr_diff : |r - 1| ≤ 50 * s_b := by
        have h1 : |r ^ 2 - 1| = |r - 1| * (r + 1) := by
          have : r ^ 2 - 1 = (r - 1) * (r + 1) := by ring
          rw [this, abs_mul, abs_of_pos (show 0 < r + 1 by linarith only [hr_pos])]
        rw [← hr_sq, h1] at hr2_diff; nlinarith only [hr2_diff, hr_pos, abs_nonneg (r - 1)]
      have hr_b : (1 / 2 : T.carrier) ≤ r ∧ r ≤ 2 := by
        have := abs_le.mp hr_diff; exact ⟨by linarith only [this.1, hs_b0, hs_b_small], by linarith only [this.2, hs_b0, hs_b_small]⟩
      set vu : T.carrier × T.carrier := (v1 / r, v2 / r)
      have hvu : vu.1 ^ 2 + vu.2 ^ 2 = 1 := by dsimp only [vu]; field_simp [hr_pos.ne']; linarith
      have hvu2_diff : |vu.2 - u'.2| ≤ 100 * s_b := by
        have heq : vu.2 - u'.2 = (v2 - u'.2) + v2 * (1 - r) / r := by dsimp only [vu]; field_simp [hr_pos.ne']; ring
        have hv2_le : |v2| ≤ 11 / 10 := by
          have := abs_sub_abs_le_abs_sub v2 u'.2; linarith only [this, hu2_b, hv2_diff, hs_b0, hs_b_small]
        have ht2 : |v2 * (1 - r) / r| ≤ 90 * s_b := by
          rw [abs_div, abs_mul, abs_of_pos hr_pos, div_le_iff₀ hr_pos, abs_sub_comm]
          have h1 : |v2| * |r - 1| ≤ 55 * s_b := by nlinarith only [hv2_le, hr_diff, abs_nonneg v2, hs_b0]
          nlinarith only [h1, hr_b.1, (abs_le.mp hr_diff).1, hs_b0, hs_b_small]
        rw [heq]; linarith only [abs_add_le (v2 - u'.2) (v2 * (1 - r) / r), hv2_diff, ht2]
      refine ⟨vu, r, hvu, hr_b.1, hr_b.2, hvu2_diff, ?_⟩
      have hhom : ∀ e : ShapeEllipseU T, e.supportFn (v1, v2) = r * e.supportFn vu := fun e => by
        have hq : e.quadForm (v1, v2) = r ^ 2 * e.quadForm vu := by simp only [quadForm, vu]; field_simp [hr_pos.ne']
        have hw : e.halfWidth (v1, v2) = r * e.halfWidth vu := by
          simp only [halfWidth, hq, sqrtU_mul T (sq_nonneg r), sqrtU_sq_eq_abs, abs_of_pos hr_pos]
        simp only [supportFn, hw, vu]; field_simp [hr_pos.ne']
      have h1 : (et_r.northNorm et_r).supportFn (v1, v2) - G.supportFn (v1, v2) = et_r.supportFn u' - ez_r.supportFn u' := by
        dsimp only [G, boxNorthNorm, northNorm]; rw [et_r.affineMap_supportFn, ez_r.affineMap_supportFn]; dsimp only
        change (_ + et_r.supportFn (m11 * v1 + 0 * v2, m12 * v1 + m22 * v2)) -
          (_ + ez_r.supportFn (m11 * v1 + 0 * v2, m12 * v1 + m22 * v2)) = _
        rw [hAT]; ring
      have het1 : (et_r.northNorm et_r).supportFn vu = 1 := by
        have ha := (subset_iff_supportFn_le T (et_r.northNorm et_r) (unitDisk T)).mp (by rw [et_r.northNorm_self, unitDisk_toSet]) vu
        have hb := (subset_iff_supportFn_le T (unitDisk T) (et_r.northNorm et_r)).mp (by rw [et_r.northNorm_self, unitDisk_toSet]) vu
        have hu1 := unitDisk_supportFn_of_unit hvu
        linarith
      rw [← h1, hhom (et_r.northNorm et_r), hhom G, het1]; ring
    -- Evaluate at `u'_N = (-s0T, c0T)` (corresponds to `(0, 1)` in `E_b`) and `u'_S = (s0T, -c0T)` (corresponds to `(0, -1)` in `E_b`)!
    have hsf_r_b : ∀ (e : ShapeEllipseU T) (u' : T.carrier × T.carrier),
        (e.rotate (ofReal T θ₀)).supportFn u' = e.supportFn (c0T * u'.1 + s0T * u'.2, -s0T * u'.1 + c0T * u'.2) := fun e u' => by
      dsimp only [rotate, c0T, s0T]; rw [e.affineMap_supportFn]; simp only [zero_mul, add_zero, zero_add]
    have hR_N : (c0T * (-s0T) + s0T * c0T, -s0T * (-s0T) + c0T * c0T) = (0, 1) := by ext <;> [ring; nlinarith only [hcs0]]
    have hR_S : (c0T * s0T + s0T * (-c0T), -s0T * s0T + c0T * (-c0T)) = (0, -1) := by ext <;> [ring; nlinarith only [hcs0]]
    obtain ⟨vuN, rN, hvuN, hrN_lo, _, hvuN_d, hdiffN⟩ := hpull_G (-s0T, c0T) (by nlinarith only [hcs0])
    obtain ⟨vuS, rS, hvuS, hrS_lo, _, hvuS_d, hdiffS⟩ := hpull_G (s0T, -c0T) (by nlinarith only [hcs0])
    have hδpT_pos : 0 < ofReal T δp := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hδp_pos
    have h100sb : 100 * s_b ≤ ofReal T δp / 10 := by
      have h := (isInfinitesimal_iff_lt.mp h200M2_inf) (δp / 1000) (by positivity)
      rw [abs_of_nonneg hs_b0, map_div₀, map_ofNat] at h; linarith only [h]
    have hvuN_gap : ofReal T δp ^ 2 / 4 * a4r ≤ 8 * (1 - G.supportFn vuN) := by
      have h1 : ofReal T δp ≤ 1 - c0T := by
        rw [hc0_eq]; have h := (ofReal_le_iff T).mpr (min_le_left (1 - p_1.2) (1 + p_1.2)); rwa [map_sub, map_one] at h
      have h2 : (9 / 10 : T.carrier) * ofReal T δp ≤ 1 - vuN.2 := by
        have := (abs_le.mp hvuN_d).2; linarith only [this, h1, h100sb]
      have hsq : (81 / 100 : T.carrier) * ofReal T δp ^ 2 ≤ (1 - vuN.2) ^ 2 := by
        have := pow_le_pow_left₀ (by linarith only [hδpT_pos]) h2 2; nlinarith only [this]
      have h70 : 70 * t ≤ (1 / 4 : T.carrier) * ofReal T δp ^ 2 := by linarith only [ht_leδ, sq_nonneg (ofReal T δp)]
      have hlo := hG_lo_any vuN hvuN
      nlinarith only [hlo, hsq, h70, ha4r_pos, sq_nonneg (ofReal T δp)]
    have hvuS_gap : ofReal T δp ^ 2 / 4 * a4r ≤ 8 * (1 - G.supportFn vuS) := by
      have h1 : ofReal T δp ≤ 1 + c0T := by
        rw [hc0_eq]; have h := (ofReal_le_iff T).mpr (min_le_right (1 - p_1.2) (1 + p_1.2)); rwa [map_add, map_one] at h
      have h2 : (9 / 10 : T.carrier) * ofReal T δp ≤ 1 - vuS.2 := by
        have := (abs_le.mp hvuS_d).2; linarith only [this, h1, h100sb]
      have hsq : (81 / 100 : T.carrier) * ofReal T δp ^ 2 ≤ (1 - vuS.2) ^ 2 := by
        have := pow_le_pow_left₀ (by linarith only [hδpT_pos]) h2 2; nlinarith only [this]
      have h70 : 70 * t ≤ (1 / 4 : T.carrier) * ofReal T δp ^ 2 := by linarith only [ht_leδ, sq_nonneg (ofReal T δp)]
      have hlo := hG_lo_any vuS hvuS
      nlinarith only [hlo, hsq, h70, ha4r_pos, sq_nonneg (ofReal T δp)]
    have hfb_N : ofReal T δp ^ 2 / 64 * a4r ≤ et_b.supportFn (0, 1) - ez_b.supportFn (0, 1) := by
      have h1 : et_r.supportFn (-s0T, c0T) - ez_r.supportFn (-s0T, c0T) = et_b.supportFn (0, 1) - ez_b.supportFn (0, 1) := by
        dsimp only [et_r, ez_r, E_rot]; rw [hsf_r_b, hsf_r_b, hR_N]
      have hgap_nn : 0 ≤ 1 - G.supportFn vuN := by
        have hpos : (0 : T.carrier) ≤ ofReal T δp ^ 2 / 4 * a4r := by positivity
        linarith only [hvuN_gap, hpos]
      rw [← h1, hdiffN]; nlinarith only [hvuN_gap, hrN_lo, hgap_nn]
    have hfb_S : ofReal T δp ^ 2 / 64 * a4r ≤ et_b.supportFn (0, -1) - ez_b.supportFn (0, -1) := by
      have h1 : et_r.supportFn (s0T, -c0T) - ez_r.supportFn (s0T, -c0T) = et_b.supportFn (0, -1) - ez_b.supportFn (0, -1) := by
        dsimp only [et_r, ez_r, E_rot]; rw [hsf_r_b, hsf_r_b, hR_S]
      have hgap_nn : 0 ≤ 1 - G.supportFn vuS := by
        have hpos : (0 : T.carrier) ≤ ofReal T δp ^ 2 / 4 * a4r := by positivity
        linarith only [hvuS_gap, hpos]
      rw [← h1, hdiffS]; nlinarith only [hvuS_gap, hrS_lo, hgap_nn]
    -- Convert `hfb_N, hfb_S` to `A0Box_b, a4Box_b ≥ (1/64) δp² a4r` via `northNorm_dualCoeffs_bridge`!
    have hEb_sub : ez_b.toSet ⊆ et_b.toSet := by
      dsimp only [ez_b, et_b, E_b]
      rw [← boostShapeEllipseU_subset_iff, northNorm_subset_iff]
      exact (hord _ _ true true).mp ⟨fun j => (hB0 j).monotone ((hB_b j).monotone (by change (z4 j).1 ≤ stage1_Ms - 1; omega)), Or.inr rfl⟩
    obtain ⟨_, _, hA0b_lo, _, hA4b_lo, _, _, _⟩ := northNorm_dualCoeffs_bridge ez_b et_b s_b hs_b0 hs_b_small
      hEb_sub (boostShapeEllipseU_subset_unitDisk T _ _ _ hρ0_pos) (hEb_near _) (hEb_near _)
    have hA0b_ge : ofReal T δp ^ 2 / 64 * a4r ≤ A0Box hm_s E_b B_b := by
      have h1 := le_A0Box hm_s E_b B_b z4
      have h2 : a0Edge ez_b et_b = et_b.supportFn (0, 1) - ez_b.supportFn (0, 1) := a0Edge_eq_supportFn ez_b et_b
      rw [h2] at hA0b_lo
      change (2 - 40 * s_b) * (et_b.supportFn (0, 1) - ez_b.supportFn (0, 1)) ≤ (boxNorthNorm hm_s E_b B_b z4).dualCoeff0 at hA0b_lo
      have hnn : 0 ≤ et_b.supportFn (0, 1) - ez_b.supportFn (0, 1) := le_trans (by positivity) hfb_N
      nlinarith only [h1, hA0b_lo, hfb_N, hnn, hs_b0, hs_b_small]
    have ha4b_ge : ofReal T δp ^ 2 / 64 * a4r ≤ a4Box hm_s E_b B_b := by
      have h1 := le_a4Box hm_s E_b B_b z4
      have h2 : a4Edge ez_b et_b = et_b.supportFn (0, -1) - ez_b.supportFn (0, -1) := a4Edge_eq_supportFn ez_b et_b
      rw [h2] at hA4b_lo
      change (2 - 40 * s_b) * (et_b.supportFn (0, -1) - ez_b.supportFn (0, -1)) ≤ (boxNorthNorm hm_s E_b B_b z4).dualCoeff4 at hA4b_lo
      have hnn : 0 ≤ et_b.supportFn (0, -1) - ez_b.supportFn (0, -1) := le_trans (by positivity) hfb_S
      nlinarith only [h1, hA4b_lo, hfb_S, hnn, hs_b0, hs_b_small]
    -- Upper bound `M2Box_b ≤ 64000 * a4r`!
    have hM2b_le : M2Box hm_s E_b B_b ≤ 64000 * a4r := by
      refine Finset.sup'_le _ _ fun z _ => ?_
      apply max_le (by linarith only [ha4r_pos])
      set Gz_r := boxNorthNorm hm_s E_rot B' z
      set Gz_b := boxNorthNorm hm_s E_b B_b z
      have hGzr_B : Gz_r.toSet ⊆ unitDisk2DU T := by
        dsimp only [Gz_r, boxNorthNorm]; rw [← (E_rot _ true).northNorm_self]
        exact (northNorm_subset_iff _ _ _).mpr (hmono_rot _ _ fun j => (hB' j).monotone (by change (z j).1 ≤ stage1_Ms - 1; omega))
      have hGzb_B : Gz_b.toSet ⊆ unitDisk2DU T := by
        dsimp only [Gz_b, boxNorthNorm]; rw [← (E_b _ true).northNorm_self]
        exact (northNorm_subset_iff _ _ _).mpr (by
          dsimp only [E_b]; rw [← boostShapeEllipseU_subset_iff, northNorm_subset_iff]
          exact (hord _ _ true true).mp ⟨fun j => (hB0 j).monotone ((hB_b j).monotone (by change (z j).1 ≤ stage1_Ms - 1; omega)), Or.inr rfl⟩)
      have hds_r : dualScale Gz_r ≤ 20 * a4r := by
        have hm20 := dualScale_le_20_main Gz_r hGzr_B
        have h0 : Gz_r.dualCoeff0 ≤ a4r := le_trans (le_A0Box hm_s E_rot B' z) (le_trans (le_max_left _ _) (le_trans hmax_le (by
          have ht1 : t ≤ 1 := by linarith only [ht_le10]
          have : t ^ 4 ≤ 1 := pow_le_one₀ ht0T_pos.le ht1; nlinarith only [this, ha4r_pos])))
        have h2 : max 0 Gz_r.dualCoeff2 ≤ a4r := le_trans (le_M2Box hm_s E_rot B' z) (le_trans (le_max_right _ _) (le_trans hmax_le (by
          have ht1 : t ≤ 1 := by linarith only [ht_le10]
          have : t ^ 4 ≤ 1 := pow_le_one₀ ht0T_pos.le ht1; nlinarith only [this, ha4r_pos])))
        have h4 : Gz_r.dualCoeff4 ≤ a4r := le_a4Box hm_s E_rot B' z
        have hmax : max (max Gz_r.dualCoeff0 (max 0 Gz_r.dualCoeff2)) Gz_r.dualCoeff4 ≤ a4r := max_le (max_le h0 h2) h4
        linarith only [hm20, hmax]
      -- `a4r ≤ 8 * s_b` so `20 * a4r ≤ 1 / 100`!
      have ha4r_le_8sb : a4r ≤ 8 * s_b := by
        dsimp only [a4r, a4Box]; rw [Finset.sup'_le_iff]; intro w _
        exact (northNorm_nearDisk_of_nearDisk _ _ s_b hs_b0 hs_b_small
          (hmono_rot _ _ fun j => (hB' j).monotone (by change (w j).1 ≤ stage1_Ms - 1; omega))
          (hErot_disk _) (hErot_nd _) (hErot_nd _)).2
      have hnd_r := nearDisk_of_dualScale_small Gz_r hGzr_B (by linarith only [hds_r, ha4r_le_8sb, hs_b0, hs_b_small])
      have hgap_b : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 → 1 - Gz_b.supportFn u ≤ 400 * a4r := fun u hu => by
        -- `1 - Gz_b.supportFn u ≤ 2 * (et_b.supportFn w - ez_b.supportFn w)` (by `northNorm`)
        -- `= 2 * (et_r.supportFn w' - ez_r.supportFn w') ≤ 4 * (1 - Gz_r.supportFn vu) ≤ 400 * a4r`!
        have hsup_diff_le : ∀ v : T.carrier × T.carrier, v.1 ^ 2 + v.2 ^ 2 = 1 →
            et_r.supportFn v - (E_rot (fun j => B' j (z j)) true).supportFn v ≤ 200 * a4r := fun v hv => by
          -- Directly from `et_r.nearDisk s_b`, `(et_r.northNorm ez).nearDisk (100 * a4r)` gives `et_r - ez ≤ 2 * (100 * a4r)`!
          have h1 := (northNorm_dualCoeffs_bridge (E_rot (fun j => B' j (z j)) true) et_r s_b hs_b0 hs_b_small
            (hmono_rot _ _ fun j => (hB' j).monotone (by change (z j).1 ≤ stage1_Ms - 1; omega))
            (hErot_disk _) (hErot_nd _) (hErot_nd _)).2.2.2.2.2.2.2
          have hΔ_le : supportMaxDiff (E_rot (fun j => B' j (z j)) true) et_r ≤ 200 * a4r := by
            have hA0z : a0Edge (E_rot (fun j => B' j (z j)) true) et_r ≤ a4r := by
              have hlo := (northNorm_dualCoeffs_bridge (E_rot (fun j => B' j (z j)) true) et_r s_b hs_b0 hs_b_small
                (hmono_rot _ _ fun j => (hB' j).monotone (by change (z j).1 ≤ stage1_Ms - 1; omega))
                (hErot_disk _) (hErot_nd _) (hErot_nd _)).2.2.1
              have hnn : 0 ≤ a0Edge (E_rot (fun j => B' j (z j)) true) et_r := by
                rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T (E_rot (fun j => B' j (z j)) true) et_r).mp (hmono_rot _ _ fun j => (hB' j).monotone (by change (z j).1 ≤ stage1_Ms - 1; omega)) (0, 1)]
              have h0 : Gz_r.dualCoeff0 ≤ a4r := le_trans (le_A0Box hm_s E_rot B' z) (le_trans (le_max_left _ _) (le_trans hmax_le (by
                have : t ^ 4 ≤ 1 := pow_le_one₀ ht0T_pos.le (by linarith only [ht_le10]); nlinarith only [this, ha4r_pos])))
              change (2 - 40 * s_b) * a0Edge _ _ ≤ Gz_r.dualCoeff0 at hlo
              nlinarith only [hlo, h0, hnn, hs_b0, hs_b_small]
            have hA4z : a4Edge (E_rot (fun j => B' j (z j)) true) et_r ≤ a4r := by
              have hlo := (northNorm_dualCoeffs_bridge (E_rot (fun j => B' j (z j)) true) et_r s_b hs_b0 hs_b_small
                (hmono_rot _ _ fun j => (hB' j).monotone (by change (z j).1 ≤ stage1_Ms - 1; omega))
                (hErot_disk _) (hErot_nd _) (hErot_nd _)).2.2.2.2.1
              have hnn : 0 ≤ a4Edge (E_rot (fun j => B' j (z j)) true) et_r := by
                rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T (E_rot (fun j => B' j (z j)) true) et_r).mp (hmono_rot _ _ fun j => (hB' j).monotone (by change (z j).1 ≤ stage1_Ms - 1; omega)) (0, -1)]
              have h4 : Gz_r.dualCoeff4 ≤ a4r := le_a4Box hm_s E_rot B' z
              change (2 - 40 * s_b) * a4Edge _ _ ≤ Gz_r.dualCoeff4 at hlo
              nlinarith only [hlo, h4, hnn, hs_b0, hs_b_small]
            have hA2z : max 0 (a2Edge (E_rot (fun j => B' j (z j)) true) et_r) ≤ 2 * a4r := by
              apply max_le (by linarith only [ha4r_pos])
              have hbd := (northNorm_dualCoeffs_bridge (E_rot (fun j => B' j (z j)) true) et_r s_b hs_b0 hs_b_small
                (hmono_rot _ _ fun j => (hB' j).monotone (by change (z j).1 ≤ stage1_Ms - 1; omega))
                (hErot_disk _) (hErot_nd _) (hErot_nd _)).2.2.2.2.2.2.1
              by_cases hpos : 0 ≤ a2Edge (E_rot (fun j => B' j (z j)) true) et_r
              · have h1' := (abs_le.mp hbd).1
                rw [abs_of_nonneg hpos, max_eq_right hpos] at h1'
                have h2 : Gz_r.dualCoeff2 ≤ a4r := le_trans (le_max_right 0 _) (le_trans (le_M2Box hm_s E_rot B' z) (le_trans (le_max_right _ _) (le_trans hmax_le (by
                  have : t ^ 4 ≤ 1 := pow_le_one₀ ht0T_pos.le (by linarith only [ht_le10]); nlinarith only [this, ha4r_pos]))))
                let ez := E_rot (fun j => B' j (z j)) true
                have hsq1 : sqrtU T (a0Edge ez et_r * (a2Edge ez et_r + sqrtU T (a0Edge ez et_r * a4Edge ez et_r))) ≤ a4r + a2Edge ez et_r := by
                  have hnn0 : 0 ≤ a0Edge ez et_r := by
                    rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T ez et_r).mp (hmono_rot _ _ fun j => (hB' j).monotone (by change (z j).1 ≤ stage1_Ms - 1; omega)) (0, 1)]
                  have hnn4 : 0 ≤ a4Edge ez et_r := by
                    rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T ez et_r).mp (hmono_rot _ _ fun j => (hB' j).monotone (by change (z j).1 ≤ stage1_Ms - 1; omega)) (0, -1)]
                  have hA0z' : a0Edge ez et_r ≤ a4r := hA0z
                  have hpos' : 0 ≤ a2Edge ez et_r := hpos
                  have hs04 : sqrtU T (a0Edge ez et_r * a4Edge ez et_r) ≤ a4r := by
                    have hsq := sqrtU_sq T (mul_nonneg hnn0 hnn4); nlinarith only [hsq, hA0z', hA4z, hnn0, hnn4, ha4r_pos, sqrtU_nonneg T (a0Edge ez et_r * a4Edge ez et_r)]
                  have hsq := sqrtU_sq T (mul_nonneg hnn0 (add_nonneg hpos' (sqrtU_nonneg T (a0Edge ez et_r * a4Edge ez et_r))))
                  nlinarith only [hsq, hA0z', hs04, hnn0, hpos', ha4r_pos, sqrtU_nonneg T (a0Edge ez et_r * (a2Edge ez et_r + sqrtU T (a0Edge ez et_r * a4Edge ez et_r)))]
                change _ ≤ Gz_r.dualCoeff2 - _ at h1'
                nlinarith only [h1', h2, hA0z, hsq1, hs_b0, hs_b_small, hpos, ha4r_pos]
              · push Not at hpos; linarith only [hpos, ha4r_pos]
            have hsc := lem_4_3_scale_bound (E_rot (fun j => B' j (z j)) true) et_r s_b hs_b0 hs_b_small
              (hmono_rot _ _ fun j => (hB' j).monotone (by change (z j).1 ≤ stage1_Ms - 1; omega))
              (hErot_disk _) (hErot_nd _) (hErot_nd _)
            linarith only [hsc, hA0z, hA2z, hA4z, ha4r_pos]
          obtain ⟨α, hcα, hsα⟩ := exists_cosU_sinU T v hv
          have hle := le_supportMaxDiff (E_rot (fun j => B' j (z j)) true) et_r α
          have heq : et_r.supportTheta α - (E_rot (fun j => B' j (z j)) true).supportTheta α =
              et_r.supportFn v - (E_rot (fun j => B' j (z j)) true).supportFn v := by
            unfold supportTheta; rw [hcα, hsα]
          linarith only [hle, heq, hΔ_le]
        -- Now bound `1 - Gz_b.supportFn u ≤ 2 * sup_{v} (et_b v - ez_b v) = 2 * sup_{v'} (et_r v' - ez_r v') ≤ 400 * a4r`!
        have hgap_b_et : ∀ w : T.carrier × T.carrier, w.1 ^ 2 + w.2 ^ 2 = 1 →
            et_b.supportFn w - (E_b (fun j => B_b j (z j)) true).supportFn w ≤ 200 * a4r := fun w hw => by
          set v : T.carrier × T.carrier := (c0T * w.1 - s0T * w.2, s0T * w.1 + c0T * w.2)
          have hv : v.1 ^ 2 + v.2 ^ 2 = 1 := by dsimp only [v]; nlinarith only [hw, hcs0]
          have hRv : (c0T * v.1 + s0T * v.2, -s0T * v.1 + c0T * v.2) = w := by
            ext <;> dsimp only [v] <;> [linear_combination w.1 * hcs0; linear_combination w.2 * hcs0]
          have h1 : et_r.supportFn v = et_b.supportFn w := by dsimp only [et_r, E_rot]; rw [hsf_r_b, hRv]
          have h2 : (E_rot (fun j => B' j (z j)) true).supportFn v = (E_b (fun j => B_b j (z j)) true).supportFn w := by
            dsimp only [E_rot]; rw [hsf_r_b, hRv]
          rw [← h1, ← h2]; exact hsup_diff_le v hv
        -- Use `et_b.northNorm` norm bound `≤ 2` (same 10 lines as in `northNorm_nearDisk_of_nearDisk`!)
        have h1 : (et_b.northNorm et_b).supportFn u = 1 := by
          have ha := (subset_iff_supportFn_le T (et_b.northNorm et_b) (unitDisk T)).mp (by rw [et_b.northNorm_self, unitDisk_toSet]) u
          have hb := (subset_iff_supportFn_le T (unitDisk T) (et_b.northNorm et_b)).mp (by rw [et_b.northNorm_self, unitDisk_toSet]) u
          have hu1 := unitDisk_supportFn_of_unit hu
          linarith
        set m11 := sqrtU T (et_b.s22 / et_b.det); set m12 := -et_b.s12 / sqrtU T (et_b.s22 * et_b.det); set m22 := 1 / sqrtU T et_b.s22
        have hdiff_u : 1 - Gz_b.supportFn u = et_b.supportFn (m11 * u.1, m12 * u.1 + m22 * u.2) -
            (E_b (fun j => B_b j (z j)) true).supportFn (m11 * u.1, m12 * u.1 + m22 * u.2) := by
          rw [← h1]; dsimp only [Gz_b, boxNorthNorm, northNorm]; rw [et_b.affineMap_supportFn, (E_b _ true).affineMap_supportFn]
          simp only [zero_mul, add_zero]; ring
        have hsup2 : ∀ v : T.carrier × T.carrier, v.1 ^ 2 + v.2 ^ 2 = 1 →
            1 - s_b ≤ et_b.halfWidth v ∧ et_b.halfWidth v ≤ 1 := fun v hv => by
          have hneg : (-v.1) ^ 2 + (-v.2) ^ 2 = 1 := by linarith
          obtain ⟨α1, hc1, hs1⟩ := exists_cosU_sinU T v hv
          obtain ⟨α2, hc2, hs2⟩ := exists_cosU_sinU T (-v.1, -v.2) hneg
          have hl1 : -s_b ≤ et_b.supportTheta α1 - 1 := (abs_le.mp (hEb_near (fun j => B_b j ⟨stage1_Ms - 1, by omega⟩) α1)).1
          have hl2 : -s_b ≤ et_b.supportTheta α2 - 1 := (abs_le.mp (hEb_near (fun j => B_b j ⟨stage1_Ms - 1, by omega⟩) α2)).1
          have he1 : et_b.supportFn v = et_b.supportTheta α1 := by rw [supportTheta, hc1, hs1]
          have he2 : et_b.supportFn (-v.1, -v.2) = et_b.supportTheta α2 := by rw [supportTheta, hc2, hs2]
          have hh1 := (subset_iff_supportFn_le T et_b (unitDisk T)).mp (by rw [unitDisk_toSet]; exact boostShapeEllipseU_subset_unitDisk T _ _ _ hρ0_pos) v
          have hh2 := (subset_iff_supportFn_le T et_b (unitDisk T)).mp (by rw [unitDisk_toSet]; exact boostShapeEllipseU_subset_unitDisk T _ _ _ hρ0_pos) (-v.1, -v.2)
          have hu1 := unitDisk_supportFn_of_unit hv
          have hu2 := unitDisk_supportFn_of_unit (v := (-v.1, -v.2)) hneg
          have hsum : et_b.supportFn v + et_b.supportFn (-v.1, -v.2) = 2 * et_b.halfWidth v := by
            have hqn : et_b.quadForm (-v.1, -v.2) = et_b.quadForm v := by simp [quadForm]
            simp only [supportFn, halfWidth, hqn]; ring
          constructor <;> linarith only [hl1, hl2, he1, he2, hh1, hh2, hu1, hu2, hsum]
        have h10 := hsup2 (1, 0) (by norm_num); have h01 := hsup2 (0, 1) (by norm_num)
        have hs11 : (1 - s_b) ^ 2 ≤ et_b.s11 ∧ et_b.s11 ≤ 1 := by
          have hsq : et_b.s11 = (et_b.halfWidth (1, 0)) ^ 2 := by rw [et_b.halfWidth_sq]; simp [quadForm]
          constructor <;> nlinarith only [hsq, h10.1, h10.2, hs_b0, hs_b_small]
        have hs22 : (1 - s_b) ^ 2 ≤ et_b.s22 ∧ et_b.s22 ≤ 1 := by
          have hsq : et_b.s22 = (et_b.halfWidth (0, 1)) ^ 2 := by rw [et_b.halfWidth_sq]; simp [quadForm]
          constructor <;> nlinarith only [hsq, h01.1, h01.2, hs_b0, hs_b_small]
        set s2 := sqrtU T (1 / 2 : T.carrier)
        have hs2_sq : s2 ^ 2 = (1 / 2 : T.carrier) := sqrtU_sq T (by norm_num)
        have hp := hsup2 (s2, s2) (by nlinarith only [hs2_sq]); have hm := hsup2 (s2, -s2) (by nlinarith only [hs2_sq])
        have hs12 : |et_b.s12| ≤ 2 * s_b := by
          have hqp : et_b.quadForm (s2, s2) = (et_b.s11 + et_b.s22) / 2 + et_b.s12 := by
            simp only [quadForm]; rw [show 2 * et_b.s12 * s2 * s2 = 2 * et_b.s12 * s2 ^ 2 by ring, hs2_sq]; ring
          have hqm : et_b.quadForm (s2, -s2) = (et_b.s11 + et_b.s22) / 2 - et_b.s12 := by
            simp only [quadForm]; rw [show 2 * et_b.s12 * s2 * -s2 = -(2 * et_b.s12 * s2 ^ 2) by ring, show (-s2) ^ 2 = s2 ^ 2 by ring, hs2_sq]; ring
          have hqp_hi : et_b.quadForm (s2, s2) ≤ 1 := by rw [← et_b.halfWidth_sq]; nlinarith only [hp.1, hp.2, hs_b0, hs_b_small]
          have hqm_hi : et_b.quadForm (s2, -s2) ≤ 1 := by rw [← et_b.halfWidth_sq]; nlinarith only [hm.1, hm.2, hs_b0, hs_b_small]
          rw [abs_le]; constructor <;> nlinarith only [hqp, hqm, hqp_hi, hqm_hi, hs11.1, hs22.1, hs_b0, hs_b_small]
        have hdet : 1 - 5 * s_b ≤ et_b.det ∧ et_b.det ≤ 1 := by
          have h1' := abs_le.mp hs12; have hsq : et_b.s12 ^ 2 ≤ 4 * s_b ^ 2 := by nlinarith only [h1'.1, h1'.2]
          have hdeq : et_b.det = et_b.s11 * et_b.s22 - et_b.s12 ^ 2 := rfl
          constructor <;> nlinarith only [hdeq, hs11.1, hs11.2, hs22.1, hs22.2, hsq, sq_nonneg et_b.s12, hs_b0, hs_b_small]
        have hw2_pos : 0 < sqrtU T et_b.s22 := sqrtU_pos T et_b.s22_pos
        have hw2_b : 1 - s_b ≤ sqrtU T et_b.s22 ∧ sqrtU T et_b.s22 ≤ 1 := by
          have hsq := sqrtU_sq T et_b.s22_pos.le; constructor <;> nlinarith only [hsq, hs22.1, hs22.2, hw2_pos, hs_b0, hs_b_small]
        have hm22_pos : 0 < m22 := one_div_pos.2 hw2_pos
        have hm22_hi : m22 ≤ 101 / 100 := by dsimp only [m22]; rw [div_le_iff₀ hw2_pos]; nlinarith only [hw2_b.1, hs_b0, hs_b_small]
        have hm11_pos : 0 < m11 := sqrtU_pos T (div_pos et_b.s22_pos et_b.det_pos)
        have hm11_hi : m11 ≤ 101 / 100 := by
          have hsq : m11 ^ 2 = et_b.s22 / et_b.det := sqrtU_sq T (div_nonneg et_b.s22_pos.le et_b.det_pos.le)
          have hhi : et_b.s22 / et_b.det ≤ (101 / 100 : T.carrier) ^ 2 := by rw [div_le_iff₀ et_b.det_pos]; nlinarith only [hs22.2, hdet.1, hs_b0, hs_b_small]
          nlinarith only [hsq, hhi, hm11_pos]
        have hm12_b : |m12| ≤ 1 / 100 := by
          have hden_pos : 0 < sqrtU T (et_b.s22 * et_b.det) := sqrtU_pos T (mul_pos et_b.s22_pos et_b.det_pos)
          have hden_lo : (9 / 10 : T.carrier) ≤ sqrtU T (et_b.s22 * et_b.det) := by
            have hsq := sqrtU_sq T (mul_nonneg et_b.s22_pos.le et_b.det_pos.le); nlinarith only [hsq, hs22.1, hdet.1, hden_pos, hs_b0, hs_b_small]
          dsimp only [m12]; rw [abs_div, abs_neg, abs_of_pos hden_pos, div_le_iff₀ hden_pos]; nlinarith only [hs12, hden_lo, hs_b0, hs_b_small]
        set w := (m11 * u.1, m12 * u.1 + m22 * u.2)
        have hw_pos : 0 < w.1 ^ 2 + w.2 ^ 2 := by
          by_contra h0; push Not at h0
          have hw1 : w.1 = 0 := by nlinarith only [h0, sq_nonneg w.1, sq_nonneg w.2]
          have hw2 : w.2 = 0 := by nlinarith only [h0, sq_nonneg w.1, sq_nonneg w.2]
          dsimp only [w] at hw1 hw2
          have hu1 : u.1 = 0 := (mul_eq_zero.mp hw1).resolve_left hm11_pos.ne'
          rw [hu1, mul_zero, zero_add] at hw2
          have hu2 : u.2 = 0 := (mul_eq_zero.mp hw2).resolve_left hm22_pos.ne'
          nlinarith only [hu, hu1, hu2]
        have hw_le4 : w.1 ^ 2 + w.2 ^ 2 ≤ 4 := by
          have hu1 : |u.1| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hu, sq_nonneg u.2]
          have hu2 : |u.2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hu, sq_nonneg u.1]
          have hw1 : |w.1| ≤ 11 / 10 := by dsimp only [w]; rw [abs_mul, abs_of_pos hm11_pos]; nlinarith only [hu1, hm11_hi, abs_nonneg u.1, hm11_pos]
          have hw2 : |w.2| ≤ 11 / 10 := by
            dsimp only [w]; have := abs_add_le (m12 * u.1) (m22 * u.2)
            rw [abs_mul, abs_mul, abs_of_pos hm22_pos] at this; nlinarith only [this, hm12_b, hu1, hu2, hm22_hi, abs_nonneg u.1, abs_nonneg u.2, hm22_pos]
          have ha := abs_le.mp hw1; have hb := abs_le.mp hw2; nlinarith only [ha.1, ha.2, hb.1, hb.2]
        set r := sqrtU T (w.1 ^ 2 + w.2 ^ 2)
        have hr_pos : 0 < r := sqrtU_pos T hw_pos
        have hr_le2 : r ≤ 2 := by have hsq := sqrtU_sq T hw_pos.le; nlinarith only [hsq, hw_le4, hr_pos]
        set wu : T.carrier × T.carrier := (w.1 / r, w.2 / r)
        have hwu : wu.1 ^ 2 + wu.2 ^ 2 = 1 := by
          have hsq := sqrtU_sq T hw_pos.le; dsimp only [wu]; field_simp [hr_pos.ne']; linarith
        have hhom : ∀ e : ShapeEllipseU T, e.supportFn w = r * e.supportFn wu := fun e => by
          have hq : e.quadForm w = r ^ 2 * e.quadForm wu := by simp only [quadForm, wu]; field_simp [hr_pos.ne']
          have hw' : e.halfWidth w = r * e.halfWidth wu := by
            simp only [halfWidth, hq, sqrtU_mul T (sq_nonneg r), sqrtU_sq_eq_abs, abs_of_pos hr_pos]
          simp only [supportFn, hw', wu]; field_simp [hr_pos.ne']
        have hle := hgap_b_et wu hwu
        rw [hdiff_u]
        change et_b.supportFn w - (E_b (fun j => B_b j (z j)) true).supportFn w ≤ 400 * a4r
        rw [hhom et_b, hhom (E_b (fun j => B_b j (z j)) true)]
        have hnn : 0 ≤ et_b.supportFn wu - (E_b (fun j => B_b j (z j)) true).supportFn wu := by
          have hsub : (E_b (fun j => B_b j (z j)) true).toSet ⊆ et_b.toSet := by
            dsimp only [et_b, E_b]; rw [← boostShapeEllipseU_subset_iff, northNorm_subset_iff]
            exact (hord _ _ true true).mp ⟨fun j => (hB0 j).monotone ((hB_b j).monotone (by change (z j).1 ≤ stage1_Ms - 1; omega)), Or.inr rfl⟩
          linarith [(subset_iff_supportFn_le T _ _).mp hsub wu]
        nlinarith only [hle, hnn, hr_pos, hr_le2]
      have hds_b := dualScale_le_of_supportGap Gz_b hGzb_B (by linarith only [ha4r_pos]) hgap_b
      have h2 : Gz_b.dualCoeff2 ≤ dualScale Gz_b :=
        le_trans (le_abs_self Gz_b.dualCoeff2) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      linarith only [h2, hds_b]
    -- Contradict `IsLittleO (√(a4_orig * A0_orig)) M2_orig` via `boosted_subbox_dualCoeff_equiv`!
    obtain ⟨lam, hlam_lo, _, _, hA0b_hi, _, hM2b_hi, _, ha4b_hi⟩ :=
      boosted_subbox_dualCoeff_equiv hm_h hm_s E sB hsB0 hsB_inf hord hdisk hnd B0_int hB0 hM2_0 hdom_0 htype1_0 hρ0_inf B_b hB_b
    obtain ⟨hM2_orig_pos, hdom_orig⟩ := hsub_dom B_b hB_b
    set B_orig : Fin 3 → Fin stage1_Ms → Fin M := fun j i => B0_int j (B_b j i)
    have hB_orig : ∀ j, StrictMono (B_orig j) := fun j => (hB0 j).comp (hB_b j)
    have hmono : ∀ x y, x ≤ y → (E x true).toSet ⊆ (E y true).toSet := fun x y h => (hord x y true true).mp ⟨h, Or.inr rfl⟩
    have hA0o_nn : 0 ≤ A0Box hm_s E B_orig := A0Box_nonneg hm_s hmono B_orig hB_orig
    have ha4o_nn : 0 ≤ a4Box hm_s E B_orig := a4Box_nonneg hm_s hmono B_orig hB_orig
    have hlam_pos : 0 < lam := lt_of_lt_of_le hρ0_pos hlam_lo
    have hprod_ge : (ofReal T δp ^ 2 / 64 * a4r) ^ 2 ≤ 4 * (a4Box hm_s E B_orig * A0Box hm_s E B_orig) := by
      have h1 := mul_le_mul (le_trans hA0b_ge hA0b_hi) (le_trans ha4b_ge ha4b_hi) (by positivity) (by positivity)
      have hsimp : (2 * lam⁻¹ ^ 2 * A0Box hm_s E B_orig) * (2 * lam ^ 2 * a4Box hm_s E B_orig) =
          4 * (a4Box hm_s E B_orig * A0Box hm_s E B_orig) := by field_simp [hlam_pos.ne']; ring
      linarith only [h1, hsimp]
    have hsq_ge : ofReal T δp ^ 2 / 128 * a4r ≤ sqrtU T (a4Box hm_s E B_orig * A0Box hm_s E B_orig) := by
      have hsq := sqrtU_sq T (mul_nonneg ha4o_nn hA0o_nn)
      have hl : (ofReal T δp ^ 2 / 128 * a4r) ^ 2 = (ofReal T δp ^ 2 / 64 * a4r) ^ 2 / 4 := by ring
      nlinarith only [hprod_ge, hsq, hl, sqrtU_nonneg T (a4Box hm_s E B_orig * A0Box hm_s E B_orig), ha4r_pos, sq_nonneg (ofReal T δp)]
    have hM2o_le : M2Box hm_s E B_orig ≤ 128000 * a4r := by
      obtain ⟨_, _, _, _, _, hM2b_lo, _, _, _⟩ :=
        boosted_subbox_dualCoeff_equiv hm_h hm_s E sB hsB0 hsB_inf hord hdisk hnd B0_int hB0 hM2_0 hdom_0 htype1_0 hρ0_inf B_b hB_b
      linarith only [hM2b_lo, hM2b_le]
    have hlt := isLittleO_lt_mul_of_pos hdom_orig (add_nonneg hA0o_nn (sqrtU_nonneg _ _)) hM2_orig_pos
      (by positivity : (0 : ℝ) < δp ^ 2 / (128 * 128000))
    have hmap : ofReal T (δp ^ 2 / (128 * 128000)) = ofReal T δp ^ 2 / (128 * 128000) := by
      rw [map_div₀, map_pow, map_mul, map_ofNat, map_ofNat]
    rw [hmap] at hlt
    have h2 : ofReal T δp ^ 2 / (128 * 128000) * M2Box hm_s E B_orig ≤ ofReal T δp ^ 2 / 128 * a4r := by
      have h1 := mul_le_mul_of_nonneg_left hM2o_le (by positivity : (0 : T.carrier) ≤ ofReal T δp ^ 2 / (128 * 128000))
      have hsimp : ofReal T δp ^ 2 / (128 * 128000) * (128000 * a4r) = ofReal T δp ^ 2 / 128 * a4r := by ring
      linarith only [h1, hsimp]
    linarith only [hlt, h2, hsq_ge, hA0o_nn]
  -- Now 2-color size-`(M_s + 2)` boxes in `B₀* ≅ [M_rot]³` for each `k ≥ 100`, apply `aux_typeA_refutation` + Finite Pigeonhole + `thm_4_4_hquad`!
  set mA := stage1_mA stage1_Ms hm_s_core
  set mHQ := stage1_MHQ stage1_Ms hm_s_core
  set L_ram := max mA mHQ
  have hram_spec := Classical.choose_spec (product_ramsey_kbox 3 (stage1_Ms + 2) 3 L_ram (by norm_num))
  have hMrot_ge_ram : Classical.choose (product_ramsey_kbox 3 (stage1_Ms + 2) 3 L_ram (by norm_num)) ≤ stage1_Mrot :=
    le_max_right _ _
  have hB_k : ∀ k : ℕ, ∃ (G : Fin 3 → Fin mHQ → Fin stage1_Mrot), (∀ j, StrictMono (G j)) ∧
      ∀ (B : Fin 3 → Fin (stage1_Ms + 2) → Fin mHQ), (∀ j, StrictMono (B j)) →
        let B_int : Fin 3 → Fin stage1_Ms → Fin stage1_Mrot := fun j i => G j (B j ⟨i.1 + 1, by omega⟩)
        ofReal T (k + 100) * A0Box hm_s E_rot B_int < M2Box hm_s E_rot B_int := by
    intro k
    let col : (Fin 3 → Fin (stage1_Ms + 2) → Fin (Classical.choose (product_ramsey_kbox 3 (stage1_Ms + 2) 3 L_ram (by norm_num)))) → Fin 3 :=
      fun B =>
        let B_int : Fin 3 → Fin stage1_Ms → Fin stage1_Mrot :=
          fun j i => ⟨(B j ⟨i.1 + 1, by omega⟩).1, lt_of_lt_of_le (B j _).2 hMrot_ge_ram⟩
        if M2Box hm_s E_rot B_int ≤ ofReal T (k + 100) * A0Box hm_s E_rot B_int then 0 else 1
    obtain ⟨ι, cStar, hι, hmono_c⟩ := hram_spec col
    by_cases hc0 : cStar = 0
    · exfalso
      -- Monochromatic Type-A(`(k + 100) * K0`) on side `mA` contradicts `aux_typeA_refutation`!
      let S : Fin 3 → Fin mA → Fin stage1_Mrot := fun j i =>
        ⟨(ι j ⟨i.1, lt_of_lt_of_le i.2 (le_max_left _ _)⟩).1, lt_of_lt_of_le (ι j _).2 hMrot_ge_ram⟩
      have hS : ∀ j, StrictMono (S j) := fun j a b h => hι j h
      let E_A : (Fin 3 → Fin mA) → Bool → ShapeEllipseU T := fun x a => E_rot (fun j => S j (x j)) a
      refine (Classical.choose_spec (aux_typeA_refutation stage1_Ms hm_s_core)).2 T E_A ((k + 100) * K0)
        (by nlinarith [hK0_pos])
        (fun x y a b => by
          rw [← hErot_ord]
          exact and_congr_left' ⟨fun h j => (hS j).monotone (h j), fun h j => (hS j).le_iff_le.mp (h j)⟩)
        (fun z => hErot_disk _)
        ⟨s_b, hs_b0, h200M2_inf, fun z => hErot_nd _⟩
        (fun y z u hu hsep => hErot_wit _ _ u hu hsep)
        (fun B hB => ?_)
      let B_ram : Fin 3 → Fin (stage1_Ms + 2) → Fin L_ram := fun j i => ⟨(B j i).1, lt_of_lt_of_le (B j i).2 (le_max_left _ _)⟩
      have hcol := hmono_c B_ram (fun j a b h => hB j h)
      rw [hc0] at hcol
      dsimp only [col] at hcol
      split_ifs at hcol with hM2_le
      · set B_int : Fin 3 → Fin stage1_Ms → Fin stage1_Mrot := fun j i => S j (B j ⟨i.1 + 1, by omega⟩)
        have hB_int : ∀ j, StrictMono (B_int j) := fun j a b h => hS j (hB j (by simp only [Fin.lt_def] at h ⊢; omega))
        have ha4_le := ha4_rot_le B_int hB_int
        have hA0_nn : 0 ≤ A0Box hm_s E_rot B_int := A0Box_nonneg hm_s (fun x y h => (hErot_ord x y true true).mp ⟨h, Or.inr rfl⟩) B_int hB_int
        have hmax_le : max (A0Box hm_s E_rot B_int) (M2Box hm_s E_rot B_int) ≤ ofReal T (k + 100) * A0Box hm_s E_rot B_int := by
          apply max_le _ hM2_le
          have h1 : (1 : T.carrier) ≤ ofReal T (k + 100) := by
            rw [← map_one (ofReal T)]; exact (ofReal_le_iff T).mpr (by norm_cast; omega)
          nlinarith only [h1, hA0_nn]
        have hK0_nn : (0 : T.carrier) ≤ ofReal T K0 := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hmax_le hK0_nn
        have hmap1 : ofReal T ((k + 100) * K0 : ℕ) = ofReal T K0 * ofReal T (k + 100) := by
          push_cast; rw [map_mul, mul_comm]
        have hK0_ge1 : (1 : T.carrier) ≤ ofReal T K0 := by
          rw [← map_one (ofReal T)]; exact (ofReal_le_iff T).mpr (by exact_mod_cast hK0_pos)
        change M2Box hm_s E_rot B_int ≤ ofReal T ((k + 100) * K0 : ℕ) * A0Box hm_s E_rot B_int ∧
               a4Box hm_s E_rot B_int ≤ ofReal T ((k + 100) * K0 : ℕ) * A0Box hm_s E_rot B_int
        rw [hmap1]
        have hnn_k : 0 ≤ ofReal T (k + 100) * A0Box hm_s E_rot B_int :=
          mul_nonneg (by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)) hA0_nn
        exact ⟨by nlinarith only [hM2_le, hK0_ge1, hnn_k], by linarith only [ha4_le, hmul, show ofReal T K0 * (ofReal T (k + 100) * A0Box hm_s E_rot B_int) = ofReal T K0 * ofReal T (k + 100) * A0Box hm_s E_rot B_int by ring]⟩
      · exact absurd hcol (by decide)
    · -- Monochromatic Color 1 on side `mHQ`!
      let G : Fin 3 → Fin mHQ → Fin stage1_Mrot := fun j i =>
        ⟨(ι j ⟨i.1, lt_of_lt_of_le i.2 (le_max_right _ _)⟩).1, lt_of_lt_of_le (ι j _).2 hMrot_ge_ram⟩
      refine ⟨G, fun j a b h => hι j h, fun B hB => ?_⟩
      let B_ram : Fin 3 → Fin (stage1_Ms + 2) → Fin L_ram := fun j i => ⟨(B j i).1, lt_of_lt_of_le (B j i).2 (le_max_right _ _)⟩
      have hcol := hmono_c B_ram (fun j a b h => hB j h)
      dsimp only [col] at hcol
      split_ifs at hcol with hle
      · exact absurd hcol.symm hc0
      · push Not at hle; exact hle
  -- Finite Pigeonhole over `{ G : Fin 3 → Fin mHQ → Fin stage1_Mrot // ∀ j, StrictMono (G j) }`!
  choose G_seq hG_mono hG_prop using hB_k
  obtain ⟨⟨G_star, hGs_mono⟩, hGs_inf⟩ := finite_pigeonhole_nat (fun k => (⟨G_seq k, hG_mono k⟩ : { G : Fin 3 → Fin mHQ → Fin stage1_Mrot // ∀ j, StrictMono (G j) }))
  -- `E_rot ∘ G_star` satisfies `IsHQuad T stage1_Ms mHQ` → contradicts `thm_4_4_hquad`!
  let E_hq : (Fin 3 → Fin mHQ) → Bool → ShapeEllipseU T := fun x a => E_rot (fun j => G_star j (x j)) a
  refine (Classical.choose_spec (thm_4_4_hquad stage1_Ms hm_s_core)).2 T E_hq ?_
  refine ⟨hm_s_core,
    fun x y a b => by rw [← hErot_ord]; exact and_congr_left' ⟨fun h j => (hGs_mono j).monotone (h j), fun h j => (hGs_mono j).le_iff_le.mp (h j)⟩,
    fun z => hErot_disk _,
    ⟨s_b, hs_b0, h200M2_inf, fun z => hErot_nd _⟩,
    fun B hB => ?_⟩
  set B_int : Fin 3 → Fin stage1_Ms → Fin stage1_Mrot := fun j i => G_star j (B j ⟨i.1 + 1, by omega⟩)
  have hB_int : ∀ j, StrictMono (B_int j) := fun j a b h => hGs_mono j (hB j (by simp only [Fin.lt_def] at h ⊢; omega))
  have hmono_rot : ∀ x y, x ≤ y → (E_rot x true).toSet ⊆ (E_rot y true).toSet := fun x y h => (hErot_ord x y true true).mp ⟨h, Or.inr rfl⟩
  have hA0_nn : 0 ≤ A0Box hm_s E_rot B_int := A0Box_nonneg hm_s hmono_rot B_int hB_int
  have ha4_nn : 0 ≤ a4Box hm_s E_rot B_int := a4Box_nonneg hm_s hmono_rot B_int hB_int
  have hlt_all : ∀ k : ℕ, ∃ k' ≥ k, ofReal T (k' + 100) * A0Box hm_s E_rot B_int < M2Box hm_s E_rot B_int := fun k => by
    obtain ⟨k', hk', heq⟩ := hGs_inf k
    have heq' : G_seq k' = G_star := congrArg Subtype.val heq
    have h1 := hG_prop k' B hB; rw [heq'] at h1; exact ⟨k', hk', h1⟩
  have hM2_pos : 0 < M2Box hm_s E_rot B_int := by
    obtain ⟨k', _, h1⟩ := hlt_all 0
    have hpos : (0 : T.carrier) < ofReal T (k' + 100) := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
    exact lt_of_le_of_lt (mul_nonneg hpos.le hA0_nn) h1
  have ha4_le_KM2 : a4Box hm_s E_rot B_int ≤ ofReal T K0 * M2Box hm_s E_rot B_int := by
    have h1 := ha4_rot_le B_int hB_int
    obtain ⟨k', _, hlt⟩ := hlt_all 0
    have hA0_le_M2 : A0Box hm_s E_rot B_int ≤ M2Box hm_s E_rot B_int := by
      have hge1 : (1 : T.carrier) ≤ ofReal T (k' + 100) := by rw [← map_one (ofReal T)]; exact (ofReal_le_iff T).mpr (by norm_cast; omega)
      nlinarith only [hge1, hlt, hA0_nn]
    rwa [max_eq_right hA0_le_M2] at h1
  have hdom : IsLittleO (A0Box hm_s E_rot B_int + sqrtU T (a4Box hm_s E_rot B_int * A0Box hm_s E_rot B_int)) (M2Box hm_s E_rot B_int) := by
    rw [isLittleO_pos_iff (add_nonneg hA0_nn (sqrtU_nonneg _ _)) hM2_pos]
    intro C hC
    set N0 : ℕ := Nat.ceil (4 * C ^ 2 * (K0 : ℝ) + 2 * C) + 1
    obtain ⟨k', hk', hlt⟩ := hlt_all N0
    have hN0_ge1 : 2 * C ≤ ((k' + 100 : ℕ) : ℝ) := by
      have h1 := Nat.le_ceil (4 * C ^ 2 * (K0 : ℝ) + 2 * C)
      have h2 : (N0 : ℝ) ≤ (k' + 100 : ℕ) := by exact_mod_cast (show N0 ≤ k' + 100 by omega)
      have hK_nn : (0 : ℝ) ≤ 4 * C ^ 2 * (K0 : ℝ) := by positivity
      dsimp only [N0] at h2; push_cast at h2 ⊢; linarith
    have hN0_ge2 : 4 * C ^ 2 * (K0 : ℝ) ≤ ((k' + 100 : ℕ) : ℝ) := by
      have h1 := Nat.le_ceil (4 * C ^ 2 * (K0 : ℝ) + 2 * C)
      have h2 : (N0 : ℝ) ≤ (k' + 100 : ℕ) := by exact_mod_cast (show N0 ≤ k' + 100 by omega)
      dsimp only [N0] at h2; push_cast at h2 ⊢; linarith
    have hA0_c : ofReal T C * A0Box hm_s E_rot B_int ≤ M2Box hm_s E_rot B_int / 2 := by
      have h1 : 2 * ofReal T C ≤ ofReal T (k' + 100 : ℕ) := by
        have := (ofReal_le_iff T).mpr hN0_ge1; simpa [map_mul, map_ofNat] using this
      have h2 := mul_le_mul_of_nonneg_right h1 hA0_nn
      have hmap : ofReal T (k' + 100 : ℕ) = ofReal T (k' + 100) := by push_cast; rfl
      rw [hmap] at h2; linarith only [h2, hlt]
    have hsq_c : ofReal T C * sqrtU T (a4Box hm_s E_rot B_int * A0Box hm_s E_rot B_int) ≤ M2Box hm_s E_rot B_int / 2 := by
      have h1 : 4 * ofReal T C ^ 2 * ofReal T K0 ≤ ofReal T (k' + 100 : ℕ) := by
        have := (ofReal_le_iff T).mpr hN0_ge2; simpa [map_mul, map_pow, map_ofNat] using this
      have hmap : ofReal T (k' + 100 : ℕ) = ofReal T (k' + 100) := by push_cast; rfl
      rw [hmap] at h1
      have hprod : 4 * ofReal T C ^ 2 * (a4Box hm_s E_rot B_int * A0Box hm_s E_rot B_int) ≤ M2Box hm_s E_rot B_int ^ 2 := by
        have h2 := mul_le_mul_of_nonneg_right h1 hA0_nn
        have h3 : 4 * ofReal T C ^ 2 * ofReal T K0 * A0Box hm_s E_rot B_int ≤ M2Box hm_s E_rot B_int := le_trans h2 hlt.le
        have h4 := mul_le_mul_of_nonneg_right h3 hM2_pos.le
        have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha4_le_KM2 hA0_nn) (by positivity : (0 : T.carrier) ≤ 4 * ofReal T C ^ 2)
        linarith only [h4, h5, show 4 * ofReal T C ^ 2 * (ofReal T K0 * M2Box hm_s E_rot B_int * A0Box hm_s E_rot B_int) =
          (4 * ofReal T C ^ 2 * ofReal T K0 * A0Box hm_s E_rot B_int) * M2Box hm_s E_rot B_int by ring,
          show M2Box hm_s E_rot B_int * M2Box hm_s E_rot B_int = M2Box hm_s E_rot B_int ^ 2 by ring]
      have hsq := sqrtU_sq T (mul_nonneg ha4_nn hA0_nn)
      have hC_pos : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
      have hL_nn : 0 ≤ ofReal T C * sqrtU T (a4Box hm_s E_rot B_int * A0Box hm_s E_rot B_int) := mul_nonneg hC_pos.le (sqrtU_nonneg _ _)
      have hsq2 : (ofReal T C * sqrtU T (a4Box hm_s E_rot B_int * A0Box hm_s E_rot B_int)) ^ 2 ≤ (M2Box hm_s E_rot B_int / 2) ^ 2 := by
        rw [mul_pow, hsq]; linarith only [hprod, show (M2Box hm_s E_rot B_int / 2) ^ 2 = M2Box hm_s E_rot B_int ^ 2 / 4 by ring]
      nlinarith only [hsq2, hL_nn, hM2_pos]
    linarith only [hA0_c, hsq_c, show ofReal T C * (A0Box hm_s E_rot B_int + sqrtU T (a4Box hm_s E_rot B_int * A0Box hm_s E_rot B_int)) =
      ofReal T C * A0Box hm_s E_rot B_int + ofReal T C * sqrtU T (a4Box hm_s E_rot B_int * A0Box hm_s E_rot B_int) by ring]
  refine ⟨hM2_pos, hdom, fun _ => 0, fun _ => by simp; exact hm_s_core, fun y z _ _ u hu hsep => ?_⟩
  obtain ⟨hne, hw_inf⟩ := hErot_wit _ _ u hu hsep
  refine ⟨hne, hw_inf, ?_⟩
  set w := u.1 / (1 + u.2)
  change IsLittleO (a4Box hm_s E_rot B_int * w ^ 2) (M2Box hm_s E_rot B_int)
  rw [isLittleO_pos_iff (mul_nonneg ha4_nn (sq_nonneg w)) hM2_pos]
  intro C hC
  have hw2_lt : w ^ 2 < (ofReal T (C * K0))⁻¹ := by
    have h := (isInfinitesimal_iff_lt.mp hw_inf) (1 / Real.sqrt (C * K0 + 1)) (by positivity)
    have hsq := pow_le_pow_left₀ (abs_nonneg w) h.le 2
    rw [sq_abs] at hsq
    have hR : (1 / Real.sqrt (C * K0 + 1)) ^ 2 < (C * K0)⁻¹ := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity), one_div]
      exact inv_strictAnti₀ (by positivity) (by linarith)
    have hT := ofReal_strictMono T hR
    rw [map_pow, map_inv₀] at hT
    exact lt_of_le_of_lt hsq hT
  have hCK_pos : (0 : T.carrier) < ofReal T (C * K0) := by
    rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
  have h1 : ofReal T (C * K0) * w ^ 2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hw2_lt.le hCK_pos.le
    rwa [mul_inv_cancel₀ hCK_pos.ne'] at this
  have h2 := mul_le_mul_of_nonneg_right h1 hM2_pos.le
  rw [one_mul, map_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha4_le_KM2 (sq_nonneg w))
    (show (0 : T.carrier) ≤ ofReal T C by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hC.le)
  linarith only [h2, h3, show ofReal T C * (ofReal T K0 * M2Box hm_s E_rot B_int * w ^ 2) =
    ofReal T C * ofReal T K0 * w ^ 2 * M2Box hm_s E_rot B_int by ring]

end EllipseOrders
