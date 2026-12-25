module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.SingleAxisReduction2A

@[expose] public section

noncomputable section

namespace EllipseOrders

open Filter UltraTree ShapeEllipseU

/-! ### Part 5: Near-Disk `northNorm` Perturbation & Step 2c (`μ`-Boost into `IsMinimalTwoSliceConfig`) -/

set_option maxHeartbeats 800000 in
/-- If `B` is `s`-nearDisk (`0 ≤ s ≤ 1/100`), then `B.northNorm` perturbs every `e ⊆ B²`
by `≤ 1000 * s` in all five dual quartic coefficients, and maps any `s`-nearDisk `e` to a
`(40 * s)`-nearDisk ellipse! -/
lemma northNorm_nearDisk_perturb {T : UltraTree} {B : ShapeEllipseU T}
    {s : T.carrier} (hs0 : 0 ≤ s) (hs_sm : s ≤ 1 / 100) (hB_nd : B.nearDisk s) :
    (∀ e : ShapeEllipseU T, e.toSet ⊆ unitDisk2DU T →
      |(B.northNorm e).dualCoeff0 - e.dualCoeff0| ≤ 1000 * s ∧
      |(B.northNorm e).dualCoeff1 - e.dualCoeff1| ≤ 1000 * s ∧
      |(B.northNorm e).dualCoeff2 - e.dualCoeff2| ≤ 1000 * s ∧
      |(B.northNorm e).dualCoeff3 - e.dualCoeff3| ≤ 1000 * s ∧
      |(B.northNorm e).dualCoeff4 - e.dualCoeff4| ≤ 1000 * s) ∧
    (∀ e : ShapeEllipseU T, e.nearDisk s → (B.northNorm e).nearDisk (60 * s)) := by
  have hcos_pi : cosU T (piU T) = -1 := by simpa [cosU, piU, Real.cos_pi, map_neg, map_one] using lift1_ofReal Real.cos T Real.pi
  have hsin_pi : sinU T (piU T) = 0 := by simpa [sinU, piU, Real.sin_pi, map_zero] using lift1_ofReal Real.sin T Real.pi
  have hcx : |B.cx| ≤ s ∧ |B.s11 - 1| ≤ 3 * s := by
    have h0 := abs_le.mp (hB_nd 0); have hpi := abs_le.mp (hB_nd (piU T))
    have hsf0 : B.supportTheta 0 = B.cx + sqrtU T B.s11 := by simp [supportTheta, supportFn, halfWidth, quadForm, cosU_zero, sinU_zero]
    have hsfpi : B.supportTheta (piU T) = -B.cx + sqrtU T B.s11 := by simp [supportTheta, supportFn, halfWidth, quadForm, hcos_pi, hsin_pi]
    rw [hsf0] at h0; rw [hsfpi] at hpi
    have hsr : |sqrtU T B.s11 - 1| ≤ s := abs_le.mpr ⟨by linarith, by linarith⟩
    have hid : B.s11 - 1 = (sqrtU T B.s11 - 1) * (sqrtU T B.s11 + 1) := by linear_combination -sqrtU_sq T B.hs11.le
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    rw [hid, abs_mul]
    have hsp : |sqrtU T B.s11 + 1| ≤ 3 := by rw [abs_le]; constructor <;> linarith [(abs_le.mp hsr).1, (abs_le.mp hsr).2, hs_sm]
    exact le_trans (mul_le_mul hsr hsp (abs_nonneg _) hs0) (by linarith)
  have hcy : |B.cy| ≤ s ∧ |B.s22 - 1| ≤ 3 * s := by
    have h0 := abs_le.mp (hB_nd (piU T / 2)); have hpi := abs_le.mp (hB_nd (-(piU T / 2)))
    have hsf0 : B.supportTheta (piU T / 2) = B.cy + sqrtU T B.s22 := by simp [supportTheta, supportFn, halfWidth, quadForm, cosU_pi_div_two, sinU_pi_div_two]
    have hsfpi : B.supportTheta (-(piU T / 2)) = -B.cy + sqrtU T B.s22 := by simp [supportTheta, supportFn, halfWidth, quadForm, cosU_neg, cosU_pi_div_two, sinU_neg, sinU_pi_div_two]
    rw [hsf0] at h0; rw [hsfpi] at hpi
    have hsr : |sqrtU T B.s22 - 1| ≤ s := abs_le.mpr ⟨by linarith, by linarith⟩
    have hid : B.s22 - 1 = (sqrtU T B.s22 - 1) * (sqrtU T B.s22 + 1) := by linear_combination -sqrtU_sq T B.s22_pos.le
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    rw [hid, abs_mul]
    have hsp : |sqrtU T B.s22 + 1| ≤ 3 := by rw [abs_le]; constructor <;> linarith [(abs_le.mp hsr).1, (abs_le.mp hsr).2, hs_sm]
    exact le_trans (mul_le_mul hsr hsp (abs_nonneg _) hs0) (by linarith)
  have hs12 : |B.s12| ≤ 6 * s := by
    have h1 := abs_le.mp (hB_nd (piU T / 4)); have h2 := abs_le.mp (hB_nd (piU T / 4 + piU T))
    have hc4 : cosU T (piU T / 4) = ofReal T (Real.sqrt 2 / 2) := by
      have : piU T / 4 = ofReal T (Real.pi / 4) := by dsimp only [piU]; rw [map_div₀, map_ofNat]
      rw [this]; simpa [cosU, Real.cos_pi_div_four] using lift1_ofReal Real.cos T (Real.pi / 4)
    have hs4 : sinU T (piU T / 4) = ofReal T (Real.sqrt 2 / 2) := by
      have : piU T / 4 = ofReal T (Real.pi / 4) := by dsimp only [piU]; rw [map_div₀, map_ofNat]
      rw [this]; simpa [sinU, Real.sin_pi_div_four] using lift1_ofReal Real.sin T (Real.pi / 4)
    have hsq2 : (ofReal T (Real.sqrt 2 / 2)) ^ 2 = (1 / 2 : T.carrier) := by
      rw [← map_pow, show (Real.sqrt 2 / 2) ^ 2 = 1 / 2 by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num, map_div₀, map_one, map_ofNat]
    have hq4 : B.quadForm (cosU T (piU T / 4), sinU T (piU T / 4)) = (B.s11 + 2 * B.s12 + B.s22) / 2 := by
      dsimp only [quadForm]; rw [hc4, hs4]; linear_combination (B.s11 + 2 * B.s12 + B.s22) * hsq2
    have hsum : B.supportTheta (piU T / 4) + B.supportTheta (piU T / 4 + piU T) =
        2 * sqrtU T ((B.s11 + 2 * B.s12 + B.s22) / 2) := by
      have hc : cosU T (piU T / 4 + piU T) = -cosU T (piU T / 4) := by rw [cosU_add, hcos_pi, hsin_pi]; ring
      have hs : sinU T (piU T / 4 + piU T) = -sinU T (piU T / 4) := by rw [sinU_add, hcos_pi, hsin_pi]; ring
      have hqn : B.quadForm (-cosU T (piU T / 4), -sinU T (piU T / 4)) = B.quadForm (cosU T (piU T / 4), sinU T (piU T / 4)) := by dsimp only [quadForm]; ring
      dsimp only [supportTheta, supportFn, halfWidth]; rw [hc, hs, hqn, hq4]; ring
    have hsr : |sqrtU T ((B.s11 + 2 * B.s12 + B.s22) / 2) - 1| ≤ s := by rw [abs_le]; constructor <;> linarith
    have hq_nn : 0 ≤ (B.s11 + 2 * B.s12 + B.s22) / 2 := by rw [← hq4]; exact quadForm_nonneg T B _
    have hid : (B.s11 + 2 * B.s12 + B.s22) / 2 - 1 =
        (sqrtU T ((B.s11 + 2 * B.s12 + B.s22) / 2) - 1) * (sqrtU T ((B.s11 + 2 * B.s12 + B.s22) / 2) + 1) := by
      linear_combination -sqrtU_sq T hq_nn
    have hq_bd : |(B.s11 + 2 * B.s12 + B.s22) / 2 - 1| ≤ 3 * s := by
      rw [hid, abs_mul]
      have hsp : |sqrtU T ((B.s11 + 2 * B.s12 + B.s22) / 2) + 1| ≤ 3 := by
        rw [abs_le]; constructor <;> linarith [(abs_le.mp hsr).1, (abs_le.mp hsr).2, hs_sm]
      exact le_trans (mul_le_mul hsr hsp (abs_nonneg _) hs0) (by linarith)
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hq_bd).1, (abs_le.mp hq_bd).2,
      (abs_le.mp hcx.2).1, (abs_le.mp hcx.2).2, (abs_le.mp hcy.2).1, (abs_le.mp hcy.2).2]
  have hdet_bd : |B.det - 1| ≤ 8 * s := by
    have heq : B.det - 1 = (B.s11 - 1) * B.s22 + (B.s22 - 1) - B.s12 ^ 2 := by dsimp only [ShapeEllipseU.det]; ring
    have h1 := abs_le.mp hcx.2; have h2 := abs_le.mp hcy.2; have h3 := abs_le.mp hs12
    rw [heq, abs_le]; constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hs0, hs_sm]
  set m11 := sqrtU T (B.s22 / B.det)
  set m12 := -B.s12 / sqrtU T (B.s22 * B.det)
  set m22 := 1 / sqrtU T B.s22
  have hm22_bd : |m22 - 1| ≤ 2 * s := by
    have hsr : |sqrtU T B.s22 - 1| ≤ s := by
      have hp := abs_le.mp (hB_nd (piU T / 2)); have hm := abs_le.mp (hB_nd (-(piU T / 2)))
      have hsfp : B.supportTheta (piU T / 2) = B.cy + sqrtU T B.s22 := by
        simp [supportTheta, supportFn, halfWidth, quadForm, cosU_pi_div_two, sinU_pi_div_two]
      have hsfm : B.supportTheta (-(piU T / 2)) = -B.cy + sqrtU T B.s22 := by
        simp [supportTheta, supportFn, halfWidth, quadForm, cosU_neg, sinU_neg, cosU_pi_div_two, sinU_pi_div_two]
      rw [hsfp] at hp; rw [hsfm] at hm
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hge : (1 / 2 : T.carrier) ≤ sqrtU T B.s22 := by linarith [(abs_le.mp hsr).1, hs_sm]
    have heq : m22 - 1 = -(sqrtU T B.s22 - 1) / sqrtU T B.s22 := by dsimp only [m22]; field_simp [(sqrtU_pos T B.s22_pos).ne']; ring
    rw [heq, abs_div, abs_neg, abs_of_pos (sqrtU_pos T B.s22_pos), div_le_iff₀ (sqrtU_pos T B.s22_pos)]
    nlinarith only [hsr, hge, hs0]
  have hm11_bd : |m11 - 1| ≤ 15 * s := by
    have h1 := abs_le.mp hcy.2; have h2 := abs_le.mp hdet_bd
    have hdet_ge : (1 / 2 : T.carrier) ≤ B.det := by linarith [hs_sm]
    have hrat_bd : |B.s22 / B.det - 1| ≤ 22 * s := by
      have heq : B.s22 / B.det - 1 = ((B.s22 - 1) - (B.det - 1)) / B.det := by field_simp [B.det_pos.ne']; ring
      rw [heq, abs_div, abs_of_pos B.det_pos, div_le_iff₀ B.det_pos]
      have hnum : |(B.s22 - 1) - (B.det - 1)| ≤ 11 * s := by rw [abs_le]; constructor <;> linarith
      nlinarith only [hnum, hdet_ge, hs0]
    have hsq := sqrtU_sq T (div_pos B.s22_pos B.det_pos).le
    have hpos := sqrtU_pos T (div_pos B.s22_pos B.det_pos)
    have hge : (1 / 2 : T.carrier) ≤ m11 := by
      have := (abs_le.mp hrat_bd).1; nlinarith only [this, hsq, hpos, hs_sm]
    have hid : B.s22 / B.det - 1 = (m11 - 1) * (m11 + 1) := by dsimp only [m11]; linear_combination -hsq
    rw [abs_le]; constructor <;> nlinarith only [hid, (abs_le.mp hrat_bd).1, (abs_le.mp hrat_bd).2, hge, hs0]
  have hm12_bd : |m12| ≤ 12 * s := by
    have h1 := abs_le.mp hcy.2; have h2 := abs_le.mp hdet_bd
    have hp_ge : (1 / 2 : T.carrier) ≤ B.s22 * B.det := by nlinarith only [h1.1, h2.1, hs_sm]
    have hsr_ge : (1 / 2 : T.carrier) ≤ sqrtU T (B.s22 * B.det) := by
      have hsq := sqrtU_sq T (mul_pos B.s22_pos B.det_pos).le
      nlinarith only [hp_ge, hsq, sqrtU_pos T (mul_pos B.s22_pos B.det_pos)]
    dsimp only [m12]; rw [abs_div, abs_neg, abs_of_pos (sqrtU_pos T (mul_pos B.s22_pos B.det_pos)),
      div_le_iff₀ (sqrtU_pos T (mul_pos B.s22_pos B.det_pos))]
    nlinarith only [hs12, hsr_ge, hs0]
  have htx_bd : |-(m11 * B.cx + m12 * B.cy)| ≤ 2 * s := by
    rw [abs_neg]; have h1 := abs_le.mp hm11_bd; have h2 := abs_le.mp hm12_bd
    have h3 := abs_le.mp hcx.1; have h4 := abs_le.mp hcy.1
    rw [abs_le]; constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, hs0, hs_sm]
  have hty_bd : |-(m22 * B.cy)| ≤ 2 * s := by
    rw [abs_neg]; have h1 := abs_le.mp hm22_bd; have h2 := abs_le.mp hcy.1
    rw [abs_le]; constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, hs0, hs_sm]
  constructor
  · intro e heB
    have he_cx : |e.cx| ≤ 1 := by
      have h1 := (aMax_le_one_of_subset_unitDisk heB).2 (1, 0) (by norm_num)
      have h2 := (aMax_le_one_of_subset_unitDisk heB).2 (-1, 0) (by norm_num)
      have hn : e.halfWidth (-1, 0) = e.halfWidth (1, 0) := by dsimp only [halfWidth, quadForm]; congr 1; ring
      dsimp only [supportFn] at h1 h2; rw [hn] at h2; dsimp only [halfWidth] at h1 h2
      rw [abs_le]; constructor <;> linarith [sqrtU_nonneg T (e.quadForm (1, 0))]
    have he_cy : |e.cy| ≤ 1 := by
      have h1 := (aMax_le_one_of_subset_unitDisk heB).2 (0, 1) (by norm_num)
      have h2 := (aMax_le_one_of_subset_unitDisk heB).2 (0, -1) (by norm_num)
      have hn : e.halfWidth (0, -1) = e.halfWidth (0, 1) := by dsimp only [halfWidth, quadForm]; congr 1; ring
      dsimp only [supportFn] at h1 h2; rw [hn] at h2; dsimp only [halfWidth] at h1 h2
      rw [abs_le]; constructor <;> linarith [sqrtU_nonneg T (e.quadForm (0, 1))]
    have he_s11 : 0 ≤ e.s11 ∧ e.s11 ≤ 1 := by
      refine ⟨e.hs11.le, ?_⟩
      have ha1 := (aMax_le_one_of_subset_unitDisk heB).1
      obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp e
      have h := hdec 0; rw [cosU_zero, sinU_zero] at h
      have hq : e.quadForm (1, 0) = e.s11 := by simp [quadForm]
      rw [hq] at h; rw [h]; have : e.aMin ^ 2 ≤ e.aMax ^ 2 := by nlinarith only [aMin_le_aMax T e, aMin_pos T e]
      have ha2 : e.aMax ^ 2 ≤ 1 := by nlinarith only [ha1, aMax_pos T e]
      nlinarith only [cosU_sq_add_sinU_sq T (0 - ψ), this, ha2, sq_nonneg (cosU T (0 - ψ)), sq_nonneg (sinU T (0 - ψ))]
    have he_s22 : 0 ≤ e.s22 ∧ e.s22 ≤ 1 := by
      refine ⟨e.s22_pos.le, ?_⟩
      have ha1 := (aMax_le_one_of_subset_unitDisk heB).1
      obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp e
      have h := hdec (piU T / 2); rw [cosU_pi_div_two, sinU_pi_div_two] at h
      have hq : e.quadForm (0, 1) = e.s22 := by simp [quadForm]
      rw [hq] at h; rw [h]; have : e.aMin ^ 2 ≤ e.aMax ^ 2 := by nlinarith only [aMin_le_aMax T e, aMin_pos T e]
      have ha2 : e.aMax ^ 2 ≤ 1 := by nlinarith only [ha1, aMax_pos T e]
      nlinarith only [cosU_sq_add_sinU_sq T (piU T / 2 - ψ), this, ha2, sq_nonneg (cosU T (piU T / 2 - ψ)), sq_nonneg (sinU T (piU T / 2 - ψ))]
    have he_s12 : |e.s12| ≤ 1 := by
      have hd : e.s12 ^ 2 < e.s11 * e.s22 := by have : e.s11 * e.s22 - e.s12 ^ 2 = e.det := rfl; linarith [e.det_pos]
      have h1 : e.s12 ^ 2 ≤ 1 := by nlinarith only [hd, he_s11.1, he_s11.2, he_s22.1, he_s22.2]
      nlinarith only [h1, sq_abs e.s12, abs_nonneg e.s12]
    set f := B.northNorm e
    have hf_cx : f.cx = m11 * e.cx + m12 * e.cy + (-(m11 * B.cx + m12 * B.cy)) := rfl
    have hf_cy : f.cy = m22 * e.cy + (-(m22 * B.cy)) := by dsimp only [f, northNorm, affineMap, m22]; ring
    have hf_s11 : f.s11 = e.s11 * m11 ^ 2 + 2 * e.s12 * m11 * m12 + e.s22 * m12 ^ 2 := rfl
    have hf_s12 : f.s12 = e.s12 * m11 * m22 + e.s22 * m12 * m22 := by dsimp only [f, northNorm, affineMap, m11, m12, m22]; ring
    have hf_s22 : f.s22 = e.s22 * m22 ^ 2 := by dsimp only [f, northNorm, affineMap, m22]; ring
    have hm11 := abs_le.mp hm11_bd; have hm12 := abs_le.mp hm12_bd; have hm22 := abs_le.mp hm22_bd
    have htx := abs_le.mp htx_bd; have hty := abs_le.mp hty_bd
    have hcx' := abs_le.mp he_cx; have hcy' := abs_le.mp he_cy; have hs12' := abs_le.mp he_s12
    have hd_cx : |f.cx - e.cx| ≤ 30 * s := by
      have heq : f.cx - e.cx = (m11 - 1) * e.cx + m12 * e.cy + (-(m11 * B.cx + m12 * B.cy)) := by rw [hf_cx]; ring
      rw [heq, abs_le]; constructor <;> nlinarith only [hm11.1, hm11.2, hm12.1, hm12.2, htx.1, htx.2, hcx'.1, hcx'.2, hcy'.1, hcy'.2, hs0, hs_sm]
    have hd_cy : |f.cy - e.cy| ≤ 5 * s := by
      have heq : f.cy - e.cy = (m22 - 1) * e.cy + (-(m22 * B.cy)) := by rw [hf_cy]; ring
      rw [heq, abs_le]; constructor <;> nlinarith only [hm22.1, hm22.2, hty.1, hty.2, hcy'.1, hcy'.2, hs0, hs_sm]
    have hd_s11 : |f.s11 - e.s11| ≤ 65 * s := by
      have heq : f.s11 - e.s11 = e.s11 * ((m11 - 1) * (m11 + 1)) + 2 * e.s12 * m11 * m12 + e.s22 * m12 ^ 2 := by rw [hf_s11]; ring
      have hm11_sq : |m11 ^ 2 - 1| ≤ 33 * s := by
        have : m11 ^ 2 - 1 = (m11 - 1) * (m11 + 1) := by ring
        rw [this, abs_le]; constructor <;> nlinarith only [hm11.1, hm11.2, hs0, hs_sm]
      have h12 : |2 * e.s12 * m11 * m12| ≤ 30 * s := by
        have hm11_le : |m11| ≤ 5 / 4 := by rw [abs_le]; constructor <;> linarith [hm11.1, hm11.2, hs_sm]
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2)]
        have h1 : |e.s12| * |m11| ≤ 5 / 4 := by nlinarith only [he_s12, hm11_le, abs_nonneg e.s12, abs_nonneg m11]
        nlinarith only [h1, hm12_bd, abs_nonneg m12, hs0]
      have h13 : |e.s22 * m12 ^ 2| ≤ 2 * s := by
        rw [abs_mul, abs_of_nonneg he_s22.1, abs_pow]
        have : |m12| ^ 2 ≤ 2 * s := by nlinarith only [hm12_bd, abs_nonneg m12, hs0, hs_sm]
        nlinarith only [this, he_s22.1, he_s22.2, sq_nonneg |m12|]
      have h11 : |e.s11 * (m11 ^ 2 - 1)| ≤ 33 * s := by
        rw [abs_mul, abs_of_nonneg he_s11.1]; nlinarith only [he_s11.1, he_s11.2, hm11_sq, abs_nonneg (m11 ^ 2 - 1)]
      have heq2 : f.s11 - e.s11 = e.s11 * (m11 ^ 2 - 1) + 2 * e.s12 * m11 * m12 + e.s22 * m12 ^ 2 := by rw [hf_s11]; ring
      rw [heq2]
      have htri := abs_add_le (e.s11 * (m11 ^ 2 - 1) + 2 * e.s12 * m11 * m12) (e.s22 * m12 ^ 2)
      have htri2 := abs_add_le (e.s11 * (m11 ^ 2 - 1)) (2 * e.s12 * m11 * m12)
      linarith only [htri, htri2, h11, h12, h13]
    have hd_s12 : |f.s12 - e.s12| ≤ 35 * s := by
      have hm1122 : |m11 * m22 - 1| ≤ 18 * s := by
        have : m11 * m22 - 1 = (m11 - 1) * m22 + (m22 - 1) := by ring
        rw [this, abs_le]; constructor <;> nlinarith only [hm11.1, hm11.2, hm22.1, hm22.2, hs0, hs_sm]
      have h1 : |e.s12 * (m11 * m22 - 1)| ≤ 18 * s := by
        rw [abs_mul]; nlinarith only [he_s12, hm1122, abs_nonneg e.s12, abs_nonneg (m11 * m22 - 1)]
      have h2 : |e.s22 * m12 * m22| ≤ 15 * s := by
        have hm22_le : |m22| ≤ 5 / 4 := by rw [abs_le]; constructor <;> linarith [hm22.1, hm22.2, hs_sm]
        rw [abs_mul, abs_mul, abs_of_nonneg he_s22.1]
        have h' : e.s22 * |m12| ≤ 12 * s := by nlinarith only [he_s22.1, he_s22.2, hm12_bd, abs_nonneg m12]
        nlinarith only [h', hm22_le, abs_nonneg m22, hs0]
      have heq : f.s12 - e.s12 = e.s12 * (m11 * m22 - 1) + e.s22 * m12 * m22 := by rw [hf_s12]; ring
      rw [heq]; linarith only [abs_add_le (e.s12 * (m11 * m22 - 1)) (e.s22 * m12 * m22), h1, h2, hs0]
    have hd_s22 : |f.s22 - e.s22| ≤ 5 * s := by
      have hm22_sq : |m22 ^ 2 - 1| ≤ 5 * s := by
        have : m22 ^ 2 - 1 = (m22 - 1) * (m22 + 1) := by ring
        rw [this, abs_le]; constructor <;> nlinarith only [hm22.1, hm22.2, hs0, hs_sm]
      have heq : f.s22 - e.s22 = e.s22 * (m22 ^ 2 - 1) := by rw [hf_s22]; ring
      rw [heq, abs_mul, abs_of_nonneg he_s22.1]; nlinarith only [he_s22.1, he_s22.2, hm22_sq, abs_nonneg (m22 ^ 2 - 1)]
    have dcx := abs_le.mp hd_cx; have dcy := abs_le.mp hd_cy
    have ds11 := abs_le.mp hd_s11; have ds12 := abs_le.mp hd_s12; have ds22 := abs_le.mp hd_s22
    have hfcx_bd : |f.cx| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hcx'.1, hcx'.2, dcx.1, dcx.2, hs_sm]
    have hfcy_bd : |f.cy| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hcy'.1, hcy'.2, dcy.1, dcy.2, hs_sm]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [ShapeEllipseU.dualCoeff0]
      have heq : ((1 - f.cy) ^ 2 - f.s22) - ((1 - e.cy) ^ 2 - e.s22) =
          -(f.cy - e.cy) * (2 - f.cy - e.cy) - (f.s22 - e.s22) := by ring
      rw [heq, abs_le]; constructor <;> nlinarith only [dcy.1, dcy.2, ds22.1, ds22.2, hcy'.1, hcy'.2, (abs_le.mp hfcy_bd).1, (abs_le.mp hfcy_bd).2, hs0]
    · dsimp only [ShapeEllipseU.dualCoeff1]
      have heq : (-4 * f.cx * (1 - f.cy) - 4 * f.s12) - (-4 * e.cx * (1 - e.cy) - 4 * e.s12) =
          -4 * (f.cx - e.cx) * (1 - f.cy) + 4 * e.cx * (f.cy - e.cy) - 4 * (f.s12 - e.s12) := by ring
      rw [heq, abs_le]; constructor <;> nlinarith only [dcx.1, dcx.2, dcy.1, dcy.2, ds12.1, ds12.2,
        hcx'.1, hcx'.2, (abs_le.mp hfcy_bd).1, (abs_le.mp hfcy_bd).2, hs0]
    · dsimp only [ShapeEllipseU.dualCoeff2]
      have heq : (2 * (1 - f.cy ^ 2 + f.s22) + 4 * (f.cx ^ 2 - f.s11)) - (2 * (1 - e.cy ^ 2 + e.s22) + 4 * (e.cx ^ 2 - e.s11)) =
          -2 * (f.cy - e.cy) * (f.cy + e.cy) + 2 * (f.s22 - e.s22) + 4 * (f.cx - e.cx) * (f.cx + e.cx) - 4 * (f.s11 - e.s11) := by ring
      rw [heq, abs_le]; constructor <;> nlinarith only [dcx.1, dcx.2, dcy.1, dcy.2, ds11.1, ds11.2, ds22.1, ds22.2,
        hcx'.1, hcx'.2, hcy'.1, hcy'.2, (abs_le.mp hfcx_bd).1, (abs_le.mp hfcx_bd).2, (abs_le.mp hfcy_bd).1, (abs_le.mp hfcy_bd).2, hs0]
    · dsimp only [ShapeEllipseU.dualCoeff3]
      have heq : (-4 * f.cx * (1 + f.cy) + 4 * f.s12) - (-4 * e.cx * (1 + e.cy) + 4 * e.s12) =
          -4 * (f.cx - e.cx) * (1 + f.cy) - 4 * e.cx * (f.cy - e.cy) + 4 * (f.s12 - e.s12) := by ring
      rw [heq, abs_le]; constructor <;> nlinarith only [dcx.1, dcx.2, dcy.1, dcy.2, ds12.1, ds12.2,
        hcx'.1, hcx'.2, (abs_le.mp hfcy_bd).1, (abs_le.mp hfcy_bd).2, hs0]
    · dsimp only [ShapeEllipseU.dualCoeff4]
      have heq : ((1 + f.cy) ^ 2 - f.s22) - ((1 + e.cy) ^ 2 - e.s22) =
          (f.cy - e.cy) * (2 + f.cy + e.cy) - (f.s22 - e.s22) := by ring
      rw [heq, abs_le]; constructor <;> nlinarith only [dcy.1, dcy.2, ds22.1, ds22.2, hcy'.1, hcy'.2, (abs_le.mp hfcy_bd).1, (abs_le.mp hfcy_bd).2, hs0]
  · intro e he_nd θ
    -- `|(B.northNorm e).supportTheta θ - 1| ≤ 40 * s`: direct pullback `e.supportFn (Mᵀ u) + t · u`!
    set u : T.carrier × T.carrier := (cosU T θ, sinU T θ)
    have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := cosU_sq_add_sinU_sq T θ
    set v : T.carrier × T.carrier := (m11 * u.1, m12 * u.1 + m22 * u.2)
    have hsf_eq : (B.northNorm e).supportTheta θ = e.supportFn v + (-(m11 * B.cx + m12 * B.cy)) * u.1 + (-(m22 * B.cy)) * u.2 := by
      dsimp only [supportTheta, northNorm, m11, m12, m22]
      rw [e.affineMap_supportFn]; simp only [zero_mul, add_zero]; dsimp only [v, u]; ring
    have hu1 : |u.1| ≤ 1 := by nlinarith only [hu, sq_abs u.1, sq_nonneg u.2]
    have hu2 : |u.2| ≤ 1 := by nlinarith only [hu, sq_abs u.2, sq_nonneg u.1]
    have hm11 := abs_le.mp hm11_bd; have hm12 := abs_le.mp hm12_bd; have hm22 := abs_le.mp hm22_bd
    have hv_diff1 : |v.1 - u.1| ≤ 15 * s := by
      have : v.1 - u.1 = (m11 - 1) * u.1 := by dsimp only [v]; ring
      rw [this, abs_mul]; nlinarith only [hm11_bd, hu1, abs_nonneg u.1, hs0]
    have hv_diff2 : |v.2 - u.2| ≤ 14 * s := by
      have : v.2 - u.2 = m12 * u.1 + (m22 - 1) * u.2 := by dsimp only [v]; ring
      rw [this]; have h1 : |m12 * u.1| ≤ 12 * s := by rw [abs_mul]; nlinarith only [hm12_bd, hu1, abs_nonneg u.1, hs0]
      have h2 : |(m22 - 1) * u.2| ≤ 2 * s := by rw [abs_mul]; nlinarith only [hm22_bd, hu2, abs_nonneg u.2, hs0]
      linarith only [abs_add_le (m12 * u.1) ((m22 - 1) * u.2), h1, h2]
    have hv_norm : |v.1 ^ 2 + v.2 ^ 2 - 1| ≤ 65 * s := by
      have hid : v.1 ^ 2 + v.2 ^ 2 - 1 = (v.1 - u.1) * (v.1 + u.1) + (v.2 - u.2) * (v.2 + u.2) := by linear_combination hu
      have d1 := abs_le.mp hv_diff1; have d2 := abs_le.mp hv_diff2; have u1' := abs_le.mp hu1; have u2' := abs_le.mp hu2
      rw [hid, abs_le]; constructor <;> nlinarith only [d1.1, d1.2, d2.1, d2.2, u1'.1, u1'.2, u2'.1, u2'.2, hs0, hs_sm]
    have hv_pos : 0 < v.1 ^ 2 + v.2 ^ 2 := by linarith [(abs_le.mp hv_norm).1, hs_sm]
    set r := sqrtU T (v.1 ^ 2 + v.2 ^ 2)
    have hr_pos : 0 < r := sqrtU_pos T hv_pos
    have hr_bd : |r - 1| ≤ 45 * s := by
      have hsq := sqrtU_sq T hv_pos.le
      have hge : (1 / 2 : T.carrier) ≤ r := by nlinarith only [(abs_le.mp hv_norm).1, hsq, hr_pos, hs_sm]
      have hid : v.1 ^ 2 + v.2 ^ 2 - 1 = (r - 1) * (r + 1) := by linear_combination -hsq
      rw [abs_le]; constructor <;> nlinarith only [hid, (abs_le.mp hv_norm).1, (abs_le.mp hv_norm).2, hge, hs0]
    have hv_unit : (v.1 / r) ^ 2 + (v.2 / r) ^ 2 = 1 := by
      have hxy : v.1 ^ 2 + v.2 ^ 2 = r ^ 2 := (sqrtU_sq T hv_pos.le).symm; field_simp [hr_pos.ne']; exact hxy
    obtain ⟨ψ, hcψ, hsψ⟩ := exists_cosU_sinU T (v.1 / r, v.2 / r) hv_unit
    have hhom : e.supportFn v = r * e.supportTheta ψ := by
      dsimp only [supportTheta, supportFn, halfWidth, quadForm]; rw [hcψ, hsψ]
      have hq : e.s11 * v.1 ^ 2 + 2 * e.s12 * v.1 * v.2 + e.s22 * v.2 ^ 2 =
          r ^ 2 * (e.s11 * (v.1 / r) ^ 2 + 2 * e.s12 * (v.1 / r) * (v.2 / r) + e.s22 * (v.2 / r) ^ 2) := by field_simp [hr_pos.ne']
      rw [hq, sqrtU_mul T (sq_nonneg r), sqrtU_sq_eq_abs, abs_of_pos hr_pos]; field_simp [hr_pos.ne']
    rw [hsf_eq, hhom]
    have heψ := abs_le.mp (he_nd ψ); have hr' := abs_le.mp hr_bd
    have htx := abs_le.mp htx_bd; have hty := abs_le.mp hty_bd; have u1' := abs_le.mp hu1; have u2' := abs_le.mp hu2
    rw [abs_le]; constructor <;> nlinarith only [heψ.1, heψ.2, hr'.1, hr'.2, htx.1, htx.2, hty.1, hty.2, u1'.1, u1'.2, u2'.1, u2'.2, hs0, hs_sm]

set_option maxHeartbeats 800000 in
/-- **Step 2c (Curvature-Aware `μ`-Boost):** Given a two-slice horocycle grid `E : [M]³ × Bool`
inside `unitDisk2DU T` with `b0 ≪ bA ≪ bB ∈ m_K`, north-pole gaps `Δ₀(z, a) ≪ b0`, and
`a²/b = 1 + o(1)`, `w(0,1)/b = 1 + o(1)`, `R(0,1) = 1 + o(1)`, applies `g_ρ` (`ρ² = √μ * bA`)
and re-normalizes at `topM` on Slice B to produce `IsMinimalTwoSliceConfig T M E_cfg`! -/
lemma step2c_boost_to_wall1 {T : UltraTree} {M : ℕ} (hM : 2 ≤ M)
    (E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T)
    (hord : ∀ (x y : Fin 3 → Fin M) (a b : Bool),
      (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E x a).toSet ⊆ (E y b).toSet)
    (hsubB : ∀ z a, (E z a).toSet ⊆ unitDisk2DU T)
    (b0 bA bB : T.carrier) (hb0_pos : 0 < b0) (hbA_pos : 0 < bA) (hbB_pos : 0 < bB)
    (hbB_inf : IsInfinitesimal bB) (hb0_A : IsLittleO b0 bA) (hbA_B : IsLittleO bA bB)
    (hΔ0 : ∀ z a, IsLittleO (1 - (E z a).supportFn (0, 1)) b0)
    (ha2b : ∀ z a, IsInfinitesimal ((E z a).aMax ^ 2 / (E z a).aMin - 1))
    (hw_b : ∀ z a, IsInfinitesimal ((E z a).halfWidth (0, 1) / (E z a).aMin - 1))
    (hR_N : ∀ z a, IsInfinitesimal ((E z a).curvRadius (piU T / 2) - 1))
    (hb_A : ∀ z, IsInfinitesimal ((E z false).aMin / bA - 1))
    (hb_B : ∀ z, IsInfinitesimal ((E z true).aMin / bB - 1)) :
    ∃ E_cfg : (Fin 3 → Fin M) → Bool → ShapeEllipseU T, IsMinimalTwoSliceConfig T M E_cfg := by
  have hM0 : 0 < M := by omega
  let idx0 : (Fin 3 → Fin M) × Bool := (fun _ => ⟨0, hM0⟩, false)
  have huniv_ne : (Finset.univ : Finset ((Fin 3 → Fin M) × Bool)).Nonempty := ⟨idx0, Finset.mem_univ _⟩
  let err_fn : (Fin 3 → Fin M) × Bool → T.carrier := fun p =>
    let e := E p.1 p.2
    max (b0 / bA) (max (bA / bB) (max bB
      (max |e.curvRadius (piU T / 2) - 1|
      (max |e.aMax ^ 2 / e.aMin - 1|
      (max |e.halfWidth (0, 1) / e.aMin - 1|
      (max (|1 - e.supportFn (0, 1)| / b0)
        (if p.2 then |e.aMin / bB - 1| else |e.aMin / bA - 1|)))))))
  set μ : T.carrier := Finset.univ.sup' huniv_ne err_fn
  have hμ_ge_base : b0 / bA ≤ μ := le_trans (le_max_left _ _) (Finset.le_sup' err_fn (Finset.mem_univ idx0))
  have hμ_pos : 0 < μ := lt_of_lt_of_le (div_pos hb0_pos hbA_pos) hμ_ge_base
  have hμ_inf : IsInfinitesimal μ := by
    rw [isInfinitesimal_iff_lt]; intro ε hε
    rw [abs_of_pos hμ_pos, Finset.sup'_lt_iff]
    intro p _
    dsimp only [err_fn]
    have h1 := (isInfinitesimal_iff_lt.mp hb0_A.2) ε hε; rw [abs_of_pos (div_pos hb0_pos hbA_pos)] at h1
    have h2 := (isInfinitesimal_iff_lt.mp hbA_B.2) ε hε; rw [abs_of_pos (div_pos hbA_pos hbB_pos)] at h2
    have h3 := (isInfinitesimal_iff_lt.mp hbB_inf) ε hε; rw [abs_of_pos hbB_pos] at h3
    have h4 := (isInfinitesimal_iff_lt.mp (hR_N p.1 p.2)) ε hε
    have h5 := (isInfinitesimal_iff_lt.mp (ha2b p.1 p.2)) ε hε
    have h6 := (isInfinitesimal_iff_lt.mp (hw_b p.1 p.2)) ε hε
    have h7 := (isInfinitesimal_iff_lt.mp (hΔ0 p.1 p.2).2) ε hε; rw [abs_div, abs_of_pos hb0_pos] at h7
    have h8 : (if p.2 then |(E p.1 p.2).aMin / bB - 1| else |(E p.1 p.2).aMin / bA - 1|) < ofReal T ε := by
      cases hp2 : p.2
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact (isInfinitesimal_iff_lt.mp (hb_A p.1)) ε hε
      · simp only [↓reduceIte]; exact (isInfinitesimal_iff_lt.mp (hb_B p.1)) ε hε
    exact max_lt h1 (max_lt h2 (max_lt h3 (max_lt h4 (max_lt h5 (max_lt h6 (max_lt h7 h8))))))
  set sμ := sqrtU T μ
  have hsμ_pos : 0 < sμ := sqrtU_pos T hμ_pos
  have hsμ_sq : sμ ^ 2 = μ := sqrtU_sq T hμ_pos.le
  have hsμ_inf : IsInfinitesimal sμ := by
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
    have h := (isInfinitesimal_iff_lt.mp hμ_inf) (ε ^ 2) (by positivity)
    rw [abs_of_pos hμ_pos, map_pow] at h
    rw [abs_of_pos hsμ_pos]; nlinarith only [h, hsμ_sq, hsμ_pos, hεT]
  have hμ_o_sμ : IsLittleO μ sμ := by
    refine ⟨hsμ_pos.ne', ?_⟩
    have heq : μ / sμ = sμ := by rw [div_eq_iff hsμ_pos.ne', ← sq, hsμ_sq]
    rwa [heq]
  set ρ := sqrtU T (sμ * bA)
  have hρ_pos : 0 < ρ := sqrtU_pos T (mul_pos hsμ_pos hbA_pos)
  have hρ_sq : ρ ^ 2 = sμ * bA := sqrtU_sq T (mul_pos hsμ_pos hbA_pos).le
  have hμ_sm : μ ≤ (1 / 10 ^ 10 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hμ_inf) (1 / 10 ^ 10) (by norm_num)
    rw [abs_of_pos hμ_pos, map_div₀, map_one, map_pow, map_ofNat] at h; exact h.le
  have hsμ_sm : sμ ≤ (1 / 10 ^ 5 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsμ_inf) (1 / 10 ^ 5) (by norm_num)
    rw [abs_of_pos hsμ_pos, map_div₀, map_one, map_pow, map_ofNat] at h; exact h.le
  -- Bound boosted dual quartic coefficients for EVERY `(z, a)`!
  have hboost_coeffs : ∀ (z : Fin 3 → Fin M) (a : Bool),
      let eb := boostShapeEllipseU (E z a) ρ (hsubB z a) hρ_pos
      0 ≤ eb.dualCoeff0 ∧ eb.dualCoeff0 ≤ 10 * μ * sμ ∧
      |eb.dualCoeff2| ≤ 400 * μ ∧
      (if a then 0 ≤ eb.dualCoeff4 ∧ eb.dualCoeff4 ≤ 10 * μ * sμ
       else 2 * sμ ≤ eb.dualCoeff4 ∧ eb.dualCoeff4 ≤ 8 * sμ) := by
    intro z a; dsimp only
    set e := E z a
    set bt := if a then bB else bA
    have hbt_pos : 0 < bt := by dsimp only [bt]; split_ifs <;> assumption
    have hle_μ := Finset.le_sup' err_fn (Finset.mem_univ (z, a))
    dsimp only [err_fn] at hle_μ
    have hb0A_le : b0 / bA ≤ μ := le_trans (le_max_left _ _) hle_μ
    have hbAB_le : bA / bB ≤ μ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle_μ
    have hbB_le : bB ≤ μ := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hle_μ
    have hR_le : |e.curvRadius (piU T / 2) - 1| ≤ μ :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hle_μ
    have ha2b_le : |e.aMax ^ 2 / e.aMin - 1| ≤ μ :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hle_μ
    have hw_le : |e.halfWidth (0, 1) / e.aMin - 1| ≤ μ :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))) hle_μ
    have hΔ_le : |1 - e.supportFn (0, 1)| / b0 ≤ μ :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))) hle_μ
    have hbt_rat : |e.aMin / bt - 1| ≤ μ := by
      have h := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))) hle_μ
      dsimp only [bt]; cases a <;> simpa using h
    have hbA_le_bt : bA ≤ bt := by
      dsimp only [bt]; cases a
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact le_rfl
      · simp only [↓reduceIte]; have := (div_le_iff₀ hbB_pos).mp hbAB_le; nlinarith only [this, hμ_sm, hbB_pos]
    have hbt_le_μ : bt ≤ μ := by
      dsimp only [bt]; cases a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have := (div_le_iff₀ hbB_pos).mp hbAB_le; nlinarith only [this, hbB_le, hμ_sm, hbB_pos]
      · simp only [↓reduceIte]; exact hbB_le
    set Δ₀ := 1 - e.supportFn (0, 1)
    have hΔ0_nn : 0 ≤ Δ₀ := by have := (aMax_le_one_of_subset_unitDisk (hsubB z a)).2 (0, 1) (by norm_num); dsimp only [Δ₀]; linarith
    have hΔ0_le_b0 : Δ₀ ≤ μ * b0 := by
      have := (div_le_iff₀ hb0_pos).mp hΔ_le; rwa [abs_of_nonneg hΔ0_nn] at this
    have hΔ0_le_μ2 : Δ₀ ≤ μ ^ 2 * bA := by
      have h1 : b0 ≤ μ * bA := (div_le_iff₀ hbA_pos).mp hb0A_le
      have h2 := mul_le_mul_of_nonneg_left h1 hμ_pos.le
      linarith only [hΔ0_le_b0, h2, show μ * (μ * bA) = μ ^ 2 * bA by ring]
    have hΔ0_le_μ2t : Δ₀ ≤ μ ^ 2 * bt := le_trans hΔ0_le_μ2 (mul_le_mul_of_nonneg_left hbA_le_bt (sq_nonneg μ))
    set w := sqrtU T e.s22
    have hw_eq : e.halfWidth (0, 1) = w := by simp [w, halfWidth, quadForm]
    have hw_pos : 0 < w := sqrtU_pos T e.s22_pos
    have hw_sq : w ^ 2 = e.s22 := sqrtU_sq T e.s22_pos.le
    have hb_bd : (1 - μ) * bt ≤ e.aMin ∧ e.aMin ≤ (1 + μ) * bt := by
      have h := abs_le.mp hbt_rat
      exact ⟨by have := (le_div_iff₀ hbt_pos).mp (show 1 - μ ≤ e.aMin / bt by linarith); linarith,
             by have := (div_le_iff₀ hbt_pos).mp (show e.aMin / bt ≤ 1 + μ by linarith); linarith⟩
    have hμ2 : μ ^ 2 ≤ μ := by nlinarith only [hμ_pos, hμ_sm]
    have h1mμ : 0 ≤ 1 - μ := by linarith only [hμ_sm]
    have hw_bd : (1 - 3 * μ) * bt ≤ w ∧ w ≤ (1 + 3 * μ) * bt := by
      rw [hw_eq] at hw_le; have h := abs_le.mp hw_le
      have h1 : (1 - μ) * e.aMin ≤ w := by have := (le_div_iff₀ (aMin_pos T e)).mp (show 1 - μ ≤ w / e.aMin by linarith); linarith
      have h2 : w ≤ (1 + μ) * e.aMin := by have := (div_le_iff₀ (aMin_pos T e)).mp (show w / e.aMin ≤ 1 + μ by linarith); linarith
      have hl : (1 - μ) * ((1 - μ) * bt) ≤ w := le_trans (mul_le_mul_of_nonneg_left hb_bd.1 h1mμ) h1
      have hu : w ≤ (1 + μ) * ((1 + μ) * bt) := le_trans h2 (mul_le_mul_of_nonneg_left hb_bd.2 (by linarith only [hμ_pos]))
      exact ⟨by nlinarith only [hl, hμ2, hμ_pos, hbt_pos], by nlinarith only [hu, hμ2, hμ_pos, hbt_pos]⟩
    have hcy_eq : e.cy = 1 - w - Δ₀ := by
      have hsf : e.supportFn (0, 1) = e.cy + w := by simp [w, supportFn, halfWidth, quadForm]
      dsimp only [Δ₀]; linarith [hsf]
    -- Raw dual coefficients of `e`:
    have hA0_nn : 0 ≤ e.dualCoeff0 := by
      dsimp only [ShapeEllipseU.dualCoeff0]; rw [hcy_eq]
      have : (1 - (1 - w - Δ₀)) ^ 2 - e.s22 = Δ₀ * (2 * w + Δ₀) := by linear_combination hw_sq
      rw [this]; positivity
    have hA0_ub : e.dualCoeff0 ≤ 3 * μ ^ 2 * bA * bt := by
      dsimp only [ShapeEllipseU.dualCoeff0]; rw [hcy_eq]
      have hid : (1 - (1 - w - Δ₀)) ^ 2 - e.s22 = Δ₀ * (2 * w + Δ₀) := by linear_combination hw_sq
      have h2w : 2 * w + Δ₀ ≤ 3 * bt := by nlinarith only [hw_bd.2, hΔ0_le_μ2t, hμ2, hμ_pos, hμ_sm, hbt_pos]
      rw [hid]; exact le_trans (mul_le_mul hΔ0_le_μ2 h2w (by positivity) (by positivity)) (by ring_nf; exact le_rfl)
    have hA4_bd : 3 ≤ e.dualCoeff4 ∧ e.dualCoeff4 ≤ 5 := by
      dsimp only [ShapeEllipseU.dualCoeff4]; rw [hcy_eq]
      have hid : (1 + (1 - w - Δ₀)) ^ 2 - e.s22 = (2 - Δ₀) ^ 2 - 2 * (2 - Δ₀) * w := by linear_combination hw_sq
      have hΔ_sm : Δ₀ ≤ 1 / 100 := by
        have h1 : μ ^ 2 * bt ≤ μ * bt := mul_le_mul_of_nonneg_right hμ2 hbt_pos.le
        nlinarith only [hΔ0_le_μ2t, h1, hbt_le_μ, hμ_pos, hμ_sm]
      have hw_sm : w ≤ 1 / 100 := by nlinarith only [hw_bd.2, hbt_le_μ, hμ_pos, hμ_sm]
      rw [hid]; constructor <;> nlinarith only [hw_sm, hΔ0_nn, hΔ_sm, hw_pos]
    have hmid_bd : (3 / 2 : T.carrier) * bt ≤ 1 - e.cy ^ 2 + e.s22 ∧ 1 - e.cy ^ 2 + e.s22 ≤ (5 / 2 : T.carrier) * bt := by
      rw [hcy_eq]
      have hid : 1 - (1 - w - Δ₀) ^ 2 + e.s22 = 2 * w + 2 * Δ₀ - 2 * w * Δ₀ - Δ₀ ^ 2 := by linear_combination -hw_sq
      have hΔ_le_bt : Δ₀ ≤ (1 / 100 : T.carrier) * bt := by
        have h1 : μ ^ 2 * bt ≤ μ * bt := mul_le_mul_of_nonneg_right hμ2 hbt_pos.le
        nlinarith only [hΔ0_le_μ2t, h1, hμ_pos, hμ_sm, hbt_pos]
      have hΔ_sm : Δ₀ ≤ 1 / 100 := by nlinarith only [hΔ_le_bt, hbt_le_μ, hμ_pos, hμ_sm]
      have hw_sm : w ≤ 1 / 100 := by nlinarith only [hw_bd.2, hbt_le_μ, hμ_pos, hμ_sm]
      have hwΔ : w * Δ₀ ≤ (1 / 100 : T.carrier) * bt := by nlinarith only [hw_sm, hΔ_le_bt, hΔ0_nn, hw_pos]
      have hΔ2 : Δ₀ ^ 2 ≤ (1 / 100 : T.carrier) * bt := by nlinarith only [hΔ_sm, hΔ_le_bt, hΔ0_nn]
      rw [hid]; constructor <;> nlinarith only [hw_bd.1, hw_bd.2, hw_pos, hΔ0_nn, hΔ_le_bt, hwΔ, hΔ2, sq_nonneg Δ₀, hμ_pos, hμ_sm, hbt_pos]
    -- Boost denominator `γ := boostGammaU ρ e` obeys `(3 / 4) * bt ≤ γ ≤ (3 / 2) * bt`!
    set γ := boostGammaU ρ e
    have hγ_pos : 0 < γ := boostGammaU_pos T e ρ (hsubB z a) hρ_pos
    have hγ_bd : (3 / 4 : T.carrier) * bt ≤ γ ∧ γ ≤ (3 / 2 : T.carrier) * bt := by
      dsimp only [γ, boostGammaU]
      have ht1_nn : 0 ≤ (1 / 4 : T.carrier) * ρ⁻¹ ^ 2 * e.dualCoeff0 := by positivity
      have ht1_ub : (1 / 4 : T.carrier) * ρ⁻¹ ^ 2 * e.dualCoeff0 ≤ (1 / 8 : T.carrier) * bt := by
        have h1 : ρ⁻¹ ^ 2 * e.dualCoeff0 ≤ ρ⁻¹ ^ 2 * (3 * μ ^ 2 * bA * bt) := mul_le_mul_of_nonneg_left hA0_ub (by positivity)
        have h2 : ρ⁻¹ ^ 2 * (3 * μ ^ 2 * bA * bt) = 3 * μ * sμ * bt := by
          rw [inv_pow, hρ_sq]; field_simp [hsμ_pos.ne', hbA_pos.ne']; rw [← hsμ_sq]
        have h3 : 3 * μ * sμ ≤ 1 / 2 := by nlinarith only [hμ_sm, hsμ_sm, hμ_pos, hsμ_pos]
        have h4 : 3 * μ * sμ * bt ≤ (1 / 2 : T.carrier) * bt := by nlinarith only [h3, hbt_pos]
        linarith only [h1, h2, h4]
      have ht3_nn : 0 ≤ (1 / 4 : T.carrier) * ρ ^ 2 * e.dualCoeff4 := by nlinarith only [hA4_bd.1, pow_pos hρ_pos 2]
      have ht3_ub : (1 / 4 : T.carrier) * ρ ^ 2 * e.dualCoeff4 ≤ (1 / 8 : T.carrier) * bt := by
        rw [hρ_sq]
        have h1 : sμ * bA ≤ (1 / 10 ^ 5 : T.carrier) * bt := mul_le_mul hsμ_sm hbA_le_bt hbA_pos.le (by norm_num)
        have h2 : (sμ * bA) * e.dualCoeff4 ≤ ((1 / 10 ^ 5 : T.carrier) * bt) * 5 :=
          mul_le_mul h1 hA4_bd.2 (by linarith only [hA4_bd.1]) (by positivity)
        linarith only [h2, hbt_pos, show (1 / 4 : T.carrier) * (sμ * bA) * e.dualCoeff4 = (1 / 4 : T.carrier) * ((sμ * bA) * e.dualCoeff4) by ring]
      exact ⟨by linarith only [ht1_nn, hmid_bd.1, ht3_nn, hbt_pos], by linarith only [ht1_ub, hmid_bd.2, ht3_ub, hbt_pos]⟩
    -- Bound `|e.dualCoeff2| ≤ 200 * μ * bt`!
    have hA2_bd : |e.dualCoeff2| ≤ 200 * μ * bt := by
      have hs11_le : e.s11 ≤ e.aMax ^ 2 := by
        obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp e
        have h := hdec 0; rw [cosU_zero, sinU_zero] at h
        have hq : e.quadForm (1, 0) = e.s11 := by simp [quadForm]
        rw [hq] at h; rw [h]; have : e.aMin ^ 2 ≤ e.aMax ^ 2 := by nlinarith only [aMin_le_aMax T e, aMin_pos T e]
        nlinarith only [cosU_sq_add_sinU_sq T (0 - ψ), this, sq_nonneg (sinU T (0 - ψ))]
      have ha2_ub : e.aMax ^ 2 ≤ (1 + 3 * μ) * bt := by
        have h1 : e.aMax ^ 2 ≤ (1 + μ) * e.aMin := by
          have := (div_le_iff₀ (aMin_pos T e)).mp (show e.aMax ^ 2 / e.aMin ≤ 1 + μ by linarith [(abs_le.mp ha2b_le).2]); linarith
        have hu : e.aMax ^ 2 ≤ (1 + μ) * ((1 + μ) * bt) := le_trans h1 (mul_le_mul_of_nonneg_left hb_bd.2 (by linarith only [hμ_pos]))
        nlinarith only [hu, hμ2, hμ_pos, hbt_pos]
      set R := e.curvRadius (piU T / 2)
      have hR_bd : 1 - μ ≤ R ∧ R ≤ 1 + μ := by have h := abs_le.mp hR_le; exact ⟨by linarith [h.1], by linarith [h.2]⟩
      have hdet_w : e.det / e.s22 = R * w := by
        have hR_def : R = e.det / w ^ 3 := by dsimp only [R, curvRadius, w]; rw [cosU_pi_div_two, sinU_pi_div_two]; simp [halfWidth, quadForm]
        rw [hR_def, ← hw_sq]; field_simp [hw_pos.ne']
      have hs12_div : e.s12 ^ 2 / e.s22 = e.s11 - R * w := by
        rw [← hdet_w]; have hd : e.s11 * e.s22 - e.s12 ^ 2 = e.det := rfl
        field_simp [e.s22_pos.ne']; linear_combination -hd
      have hs12_ub : e.s12 ^ 2 / e.s22 ≤ 8 * μ * bt := by
        have hRw_lb : (1 - 5 * μ) * bt ≤ R * w := by
          have h1 := mul_le_mul hR_bd.1 hw_bd.1 (by nlinarith only [hμ_sm, hbt_pos]) (by linarith only [hR_bd.1, hμ_sm])
          nlinarith only [h1, hμ2, hμ_pos, hbt_pos]
        rw [hs12_div]; linarith only [hs11_le, ha2_ub, hRw_lb]
      have hws11_bd : |w - e.s11| ≤ 14 * μ * bt := by
        have heq : w - e.s11 = (1 - R) * w - e.s12 ^ 2 / e.s22 := by linarith only [hs12_div]
        have hnn : 0 ≤ e.s12 ^ 2 / e.s22 := div_nonneg (sq_nonneg _) e.s22_pos.le
        have h1mRw : |(1 - R) * w| ≤ 2 * μ * bt := by
          rw [abs_mul, abs_of_pos hw_pos]
          have h1 : |1 - R| ≤ μ := by rw [abs_le]; constructor <;> linarith only [hR_bd.1, hR_bd.2]
          have h2 := mul_le_mul h1 hw_bd.2 hw_pos.le hμ_pos.le
          have h1p : (1 + 3 * μ) * bt ≤ 2 * bt := mul_le_mul_of_nonneg_right (by linarith only [hμ_sm]) hbt_pos.le
          have h3 : μ * ((1 + 3 * μ) * bt) ≤ 2 * μ * bt := by
            have := mul_le_mul_of_nonneg_left h1p hμ_pos.le; linarith only [this]
          linarith only [h2, h3]
        rw [heq, abs_le]; constructor <;> linarith only [(abs_le.mp h1mRw).1, (abs_le.mp h1mRw).2, hs12_ub, hnn, mul_pos hμ_pos hbt_pos]
      -- Bound `e.cx² ≤ 4 Δ₀ + 2 e.s12² / e.s22 ≤ 20 μ bt` via top point `q_top = (cx + s12/w, cy + w) ∈ e ⊆ B²`!
      have hcx2_ub : e.cx ^ 2 ≤ 20 * μ * bt := by
        have hq_mem : (e.cx + e.s12 / w, e.cy + w) ∈ e.toSet := by
          simp only [toSet, ellipseSetU, Set.mem_ofPred_eq]
          have hd : e.s11 * e.s22 - e.s12 ^ 2 = e.det := rfl
          have hid : e.s22 / e.det * (e.cx + e.s12 / w - e.cx) ^ 2 +
              2 * (-e.s12 / e.det) * (e.cx + e.s12 / w - e.cx) * (e.cy + w - e.cy) +
              e.s11 / e.det * (e.cy + w - e.cy) ^ 2 = 1 := by
            simp only [add_sub_cancel_left]
            field_simp [e.det_pos.ne', hw_pos.ne']
            rw [show w ^ 4 = (w ^ 2) ^ 2 by ring, hw_sq]; linear_combination e.s22 * hd
          linarith
        have hq_B : (e.cx + e.s12 / w) ^ 2 + (e.cy + w) ^ 2 ≤ 1 := hsubB z a hq_mem
        have hsum_sq : (e.cx + e.s12 / w) ^ 2 ≤ 2 * Δ₀ := by
          have hy_eq : e.cy + w = 1 - Δ₀ := by linarith only [hcy_eq]
          rw [hy_eq] at hq_B; nlinarith only [hq_B, hΔ0_nn]
        have htri : e.cx ^ 2 ≤ 2 * (e.cx + e.s12 / w) ^ 2 + 2 * (e.s12 / w) ^ 2 := by
          nlinarith only [sq_nonneg (e.cx + 2 * (e.s12 / w))]
        have hs12w : (e.s12 / w) ^ 2 = e.s12 ^ 2 / e.s22 := by rw [div_pow, hw_sq]
        rw [hs12w] at htri; nlinarith only [htri, hsum_sq, hΔ0_le_μ2t, hs12_ub, hμ2, hμ_pos, hμ_sm, hbt_pos]
      dsimp only [ShapeEllipseU.dualCoeff2]
      have hid : 2 * (1 - e.cy ^ 2 + e.s22) + 4 * (e.cx ^ 2 - e.s11) =
          4 * (w - e.s11) + 4 * Δ₀ * (1 - w) - 2 * Δ₀ ^ 2 + 4 * e.cx ^ 2 := by
        rw [hcy_eq]; linear_combination -2 * hw_sq
      have hΔ_le_μbt : Δ₀ ≤ μ * bt := le_trans hΔ0_le_μ2t (mul_le_mul_of_nonneg_right hμ2 hbt_pos.le)
      have hw_le1 : w ≤ 1 := by nlinarith only [hw_bd.2, hbt_le_μ, hμ_pos, hμ_sm]
      have hΔ_le1 : Δ₀ ≤ 1 := by nlinarith only [hΔ_le_μbt, hbt_le_μ, hμ_pos, hμ_sm]
      have hΔ2_le : Δ₀ ^ 2 ≤ μ * bt := by nlinarith only [hΔ_le_μbt, hΔ_le1, hΔ0_nn]
      rw [hid, abs_le]; constructor <;>
        nlinarith only [(abs_le.mp hws11_bd).1, (abs_le.mp hws11_bd).2, hΔ0_nn, hΔ_le_μbt, hw_pos, hw_le1, hΔ2_le,
          hcx2_ub, sq_nonneg e.cx, hμ_pos, hbt_pos]
    -- Apply `boostShapeEllipseU_dualCoeffs`!
    obtain ⟨hC0, _, hC2, _, hC4⟩ := boostShapeEllipseU_dualCoeffs T e ρ (hsubB z a) hρ_pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hC0]; exact div_nonneg (mul_nonneg (by positivity) hA0_nn) hγ_pos.le
    · rw [hC0, div_le_iff₀ hγ_pos]
      have h1 : ρ⁻¹ ^ 2 * e.dualCoeff0 ≤ 3 * μ * sμ * bt := by
        have h' := mul_le_mul_of_nonneg_left hA0_ub (by positivity : (0 : T.carrier) ≤ ρ⁻¹ ^ 2)
        have heq : ρ⁻¹ ^ 2 * (3 * μ ^ 2 * bA * bt) = 3 * μ * sμ * bt := by
          rw [inv_pow, hρ_sq]; field_simp [hsμ_pos.ne', hbA_pos.ne']; rw [← hsμ_sq]
        linarith only [h', heq]
      have h2 : 3 * μ * sμ * bt ≤ 10 * μ * sμ * γ := by
        have h' := mul_le_mul_of_nonneg_left hγ_bd.1 (show 0 ≤ 10 * μ * sμ by positivity)
        have hnn : 0 ≤ μ * sμ * bt := by positivity
        linarith only [h', hnn]
      linarith only [h1, h2]
    · rw [hC2, abs_div, abs_of_pos hγ_pos, div_le_iff₀ hγ_pos]
      nlinarith only [hA2_bd, hγ_bd.1, hμ_pos, hbt_pos]
    · by_cases ha : a = true
      · rw [if_pos ha]
        have hbt_eq : bt = bB := by dsimp only [bt]; rw [if_pos ha]
        rw [hC4, hρ_sq]
        have hsb_nn : 0 ≤ sμ * bA := mul_nonneg hsμ_pos.le hbA_pos.le
        refine ⟨div_nonneg (mul_nonneg hsb_nn (by linarith only [hA4_bd.1])) hγ_pos.le, ?_⟩
        rw [div_le_iff₀ hγ_pos]; rw [hbt_eq] at hγ_bd
        have h1 : bA ≤ μ * bB := (div_le_iff₀ hbB_pos).mp hbAB_le
        have h2 : sμ * bA * e.dualCoeff4 ≤ 5 * μ * sμ * bB := by
          have h1' : sμ * bA ≤ μ * sμ * bB := by nlinarith only [h1, hsμ_pos]
          have h2' : sμ * bA * e.dualCoeff4 ≤ (μ * sμ * bB) * 5 :=
            mul_le_mul h1' hA4_bd.2 (by linarith only [hA4_bd.1])
              (mul_nonneg (mul_nonneg hμ_pos.le hsμ_pos.le) hbB_pos.le)
          linarith only [h2']
        have h3 : 5 * μ * sμ * bB ≤ 10 * μ * sμ * γ := by
          have h' := mul_le_mul_of_nonneg_left hγ_bd.1 (show 0 ≤ 10 * μ * sμ by positivity)
          have hnn : 0 ≤ μ * sμ * bB := by positivity
          linarith only [h', hnn]
        linarith only [h2, h3]
      · rw [if_neg ha]
        have hbt_eq : bt = bA := by dsimp only [bt]; rw [if_neg ha]
        rw [hC4, hρ_sq, le_div_iff₀ hγ_pos, div_le_iff₀ hγ_pos]
        rw [hbt_eq] at hγ_bd
        have hsb_pos : 0 < sμ * bA := mul_pos hsμ_pos hbA_pos
        have h1 : 2 * sμ * γ ≤ 3 * sμ * bA := by nlinarith only [hγ_bd.2, hsμ_pos]
        have h2 : sμ * bA * e.dualCoeff4 ≤ sμ * bA * 5 := mul_le_mul_of_nonneg_left hA4_bd.2 hsb_pos.le
        have h3 : sμ * bA * 3 ≤ sμ * bA * e.dualCoeff4 := mul_le_mul_of_nonneg_left hA4_bd.1 hsb_pos.le
        have h4 : 6 * sμ * bA ≤ 8 * sμ * γ := by nlinarith only [hγ_bd.1, hsμ_pos]
        exact ⟨by linarith only [h1, h3, hsb_pos], by linarith only [h2, h4, hsb_pos]⟩
  -- Define boosted family `Eb` and re-normalized family `E_cfg` at `topM` on Slice B!
  set topM : Fin 3 → Fin M := fun _ => ⟨M - 1, by omega⟩
  set Eb : (Fin 3 → Fin M) → Bool → ShapeEllipseU T := fun z a => boostShapeEllipseU (E z a) ρ (hsubB z a) hρ_pos
  have hEb_subB : ∀ z a, (Eb z a).toSet ⊆ unitDisk2DU T := fun z a => boostShapeEllipseU_subset_unitDisk T (E z a) ρ (hsubB z a) hρ_pos
  have hEb_ord : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (Eb x a).toSet ⊆ (Eb y b).toSet := fun x y a b => by
    dsimp only [Eb]; rw [← boostShapeEllipseU_subset_iff]; exact hord x y a b
  -- Every Slice-B boosted ellipse is `(20000 * μ)`-nearDisk!
  have hEb_B_nd : ∀ z : Fin 3 → Fin M, (Eb z true).nearDisk (20000 * μ) := fun z => by
    obtain ⟨h0_nn, h0_ub, h2_ub, h4_bd⟩ := hboost_coeffs z true
    simp only [↓reduceIte] at h4_bd
    have h0_abs : |(Eb z true).dualCoeff0| ≤ 400 * μ := by rw [abs_of_nonneg h0_nn]; nlinarith only [h0_ub, hsμ_sm, hμ_pos]
    have h4_abs : |(Eb z true).dualCoeff4| ≤ 400 * μ := by rw [abs_of_nonneg h4_bd.1]; nlinarith only [h4_bd.2, hsμ_sm, hμ_pos]
    have hq_nn : ∀ w : T.carrier, 0 ≤ (Eb z true).dualCoeff0 + (Eb z true).dualCoeff1 * w + (Eb z true).dualCoeff2 * w ^ 2 +
        (Eb z true).dualCoeff3 * w ^ 3 + (Eb z true).dualCoeff4 * w ^ 4 := fun w => by
      rw [← dualQuartic_eq_poly_ultra]; exact (dualQuartic_part1_ultra T (Eb z true) (hEb_subB z true) w).2.1
    obtain ⟨h1_abs, h3_abs⟩ := nonneg_quartic_odd_le hq_nn h0_abs h2_ub h4_abs
    have hnd := nearDisk_of_dualCoeffs_le (hEb_subB z true) (M := 4000 * μ) (by positivity) (by nlinarith only [hμ_sm])
      (by linarith only [h0_abs, hμ_pos]) (by linarith only [h1_abs, hμ_pos]) (by linarith only [h2_ub, hμ_pos])
      (by linarith only [h3_abs, hμ_pos]) (by linarith only [h4_abs, hμ_pos])
    simpa only [show (5 : T.carrier) * (4000 * μ) = 20000 * μ by ring] using hnd
  -- Apply `B_top.northNorm` where `B_top := Eb topM true`!
  set B_top := Eb topM true
  set E_cfg : (Fin 3 → Fin M) → Bool → ShapeEllipseU T := fun z a => B_top.northNorm (Eb z a)
  obtain ⟨hpert_Q, hpert_nd⟩ := northNorm_nearDisk_perturb (B := B_top) (s := 20000 * μ) (by positivity) (by nlinarith only [hμ_sm]) (hEb_B_nd topM)
  have hcfg_topB : E_cfg topM true = unitDisk T := northNorm_self_eq_unitDisk B_top
  have hcfg_ord : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E_cfg x a).toSet ⊆ (E_cfg y b).toSet := fun x y a b => by
    dsimp only [E_cfg, northNorm]; rw [affineMap_subset_iff]; exact hEb_ord x y a b
  -- Dual coefficients of `E_A := E_cfg topM false` vs `Eb_A := Eb topM false`!
  set Eb_A := Eb topM false
  set E_A := E_cfg topM false
  obtain ⟨hA0_nn, hA0_ub, hA2_ub, hA4_bd⟩ := hboost_coeffs topM false
  simp only [Bool.false_eq_true, ↓reduceIte] at hA4_bd
  have hEbA_C4_pos : 0 < Eb_A.dualCoeff4 := by linarith only [hA4_bd.1, hsμ_pos]
  have hEbA_o0 : IsLittleO Eb_A.dualCoeff0 Eb_A.dualCoeff4 := by
    refine ⟨hEbA_C4_pos.ne', ?_⟩
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have h := (isInfinitesimal_iff_lt.mp hμ_inf) (ε / 5) (by positivity)
    rw [abs_of_pos hμ_pos, map_div₀, map_ofNat] at h
    rw [abs_div, abs_of_nonneg hA0_nn, abs_of_pos hEbA_C4_pos, div_lt_iff₀ hEbA_C4_pos]
    have h1 : 10 * μ * sμ < 2 * ofReal T ε * sμ := by nlinarith only [h, hsμ_pos]
    have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
    nlinarith only [hA0_ub, h1, hA4_bd.1, hεT]
  have hEbA_o2 : IsLittleO Eb_A.dualCoeff2 Eb_A.dualCoeff4 := by
    refine ⟨hEbA_C4_pos.ne', ?_⟩
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have h := (isInfinitesimal_iff_lt.mp hμ_o_sμ.2) (ε / 200) (by positivity)
    rw [abs_div, abs_of_pos hμ_pos, abs_of_pos hsμ_pos, div_lt_iff₀ hsμ_pos, map_div₀, map_ofNat] at h
    rw [abs_div, abs_of_pos hEbA_C4_pos, div_lt_iff₀ hEbA_C4_pos]
    have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
    nlinarith only [hA2_ub, h, hA4_bd.1, hεT]
  have hEbA_qnn : ∀ w : T.carrier, 0 ≤ Eb_A.dualCoeff0 + Eb_A.dualCoeff1 * w + Eb_A.dualCoeff2 * w ^ 2 +
      Eb_A.dualCoeff3 * w ^ 3 + Eb_A.dualCoeff4 * w ^ 4 := fun w => by
    rw [← dualQuartic_eq_poly_ultra]; exact (dualQuartic_part1_ultra T Eb_A (hEb_subB topM false) w).2.1
  obtain ⟨hEbA_o1, hEbA_o3⟩ := nonneg_quartic_odd_o hEbA_C4_pos hEbA_qnn hEbA_o0 hEbA_o2
  obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ := hpert_Q Eb_A (hEb_subB topM false)
  have hEA_C4_ge : sμ ≤ E_A.dualCoeff4 := by
    have h1 := (abs_le.mp hp4).1
    have h2 : 1000 * (20000 * μ) ≤ sμ := by
      have := (isInfinitesimal_iff_lt.mp hμ_o_sμ.2) (1 / 10 ^ 8) (by norm_num)
      rw [abs_div, abs_of_pos hμ_pos, abs_of_pos hsμ_pos, div_lt_iff₀ hsμ_pos, map_div₀, map_one, map_pow, map_ofNat] at this
      linarith only [this, hsμ_pos]
    linarith only [h1, h2, hA4_bd.1]
  have hEA_C4_le : E_A.dualCoeff4 ≤ 9 * sμ := by
    have h1 := (abs_le.mp hp4).2
    have h2 : 1000 * (20000 * μ) ≤ sμ := by
      have := (isInfinitesimal_iff_lt.mp hμ_o_sμ.2) (1 / 10 ^ 8) (by norm_num)
      rw [abs_div, abs_of_pos hμ_pos, abs_of_pos hsμ_pos, div_lt_iff₀ hsμ_pos, map_div₀, map_one, map_pow, map_ofNat] at this
      linarith only [this, hsμ_pos]
    linarith only [h1, h2, hA4_bd.2]
  have hEA_C4_pos : 0 < E_A.dualCoeff4 := lt_of_lt_of_le hsμ_pos hEA_C4_ge
  have hEA_ok : ∀ (x y : T.carrier), IsLittleO y Eb_A.dualCoeff4 → |x - y| ≤ 1000 * (20000 * μ) → IsLittleO x E_A.dualCoeff4 := by
    intro x y hy hd
    refine ⟨hEA_C4_pos.ne', ?_⟩
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have h1 := (isInfinitesimal_iff_lt.mp hy.2) (ε / 16) (by positivity)
    rw [abs_div, abs_of_pos hEbA_C4_pos, div_lt_iff₀ hEbA_C4_pos, map_div₀, map_ofNat] at h1
    have h2 := (isInfinitesimal_iff_lt.mp hμ_o_sμ.2) (ε / 40000000) (by positivity)
    rw [abs_div, abs_of_pos hμ_pos, abs_of_pos hsμ_pos, div_lt_iff₀ hsμ_pos, map_div₀, map_ofNat] at h2
    have htri : |x| ≤ |y| + |x - y| := by
      calc |x| = |y + (x - y)| := by congr 1; ring
        _ ≤ |y| + |x - y| := abs_add_le y (x - y)
    have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
    rw [abs_div, abs_of_pos hEA_C4_pos, div_lt_iff₀ hEA_C4_pos]
    have h1' : |y| < (ofReal T ε / 2) * sμ := by
      have := mul_le_mul_of_nonneg_left hA4_bd.2 (by linarith only [hεT] : (0 : T.carrier) ≤ ofReal T ε / 16)
      linarith only [h1, this]
    have h2' : |x - y| < (ofReal T ε / 2) * sμ := by linarith only [h2, hd, hsμ_pos, hεT]
    have h3' : ofReal T ε * sμ ≤ ofReal T ε * E_A.dualCoeff4 := mul_le_mul_of_nonneg_left hEA_C4_ge hεT.le
    linarith only [htri, h1', h2', h3']
  have hEA_o0 := hEA_ok _ _ hEbA_o0 hp0
  have hEA_o1 := hEA_ok _ _ hEbA_o1 hp1
  have hEA_o2 := hEA_ok _ _ hEbA_o2 hp2
  have hEA_o3 := hEA_ok _ _ hEbA_o3 hp3
  -- Slice B scale `sB := 60 * (20000 * μ) = 1200000 * μ ≪ sμ ≤ E_A.dualCoeff4`!
  set sB := 60 * (20000 * μ)
  have hsB_inf : IsInfinitesimal sB := by
    have heq : sB = μ * ofReal T 1200000 := by dsimp only [sB]; rw [map_ofNat]; ring
    rw [heq]; exact hμ_inf.mul_finite (isFinite_ofReal T 1200000)
  have hsB_o_C4 : IsLittleO sB E_A.dualCoeff4 := by
    refine ⟨hEA_C4_pos.ne', ?_⟩
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have h := (isInfinitesimal_iff_lt.mp hμ_o_sμ.2) (ε / 1200000) (by positivity)
    rw [abs_div, abs_of_pos hμ_pos, abs_of_pos hsμ_pos, div_lt_iff₀ hsμ_pos, map_div₀, map_ofNat] at h
    rw [abs_div, abs_of_pos (by dsimp only [sB]; positivity), abs_of_pos hEA_C4_pos, div_lt_iff₀ hEA_C4_pos]
    have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
    dsimp only [sB]; nlinarith only [h, hEA_C4_ge, hεT, hsμ_pos]
  -- `E_A` is `(5 * (10 * sμ))`-nearDisk!
  have hEA_subB : E_A.toSet ⊆ unitDisk2DU T := by
    rw [← unitDisk_toSet, ← hcfg_topB]; exact (hcfg_ord topM topM false true).mp ⟨le_rfl, Or.inl rfl⟩
  have hEA_nd : E_A.nearDisk (5 * (10 * sμ)) := by
    have hlt_sμ : ∀ x : T.carrier, IsLittleO x E_A.dualCoeff4 → |x| ≤ 10 * sμ := fun x hx => by
      have h := (isInfinitesimal_iff_lt.mp hx.2) 1 one_pos
      rw [abs_div, abs_of_pos hEA_C4_pos, map_one, div_lt_one hEA_C4_pos] at h; linarith only [h, hEA_C4_le, hsμ_pos]
    exact nearDisk_of_dualCoeffs_le hEA_subB (by positivity) (by nlinarith only [hsμ_sm])
      (hlt_sμ _ hEA_o0) (hlt_sμ _ hEA_o1) (hlt_sμ _ hEA_o2) (hlt_sμ _ hEA_o3)
      (by rw [abs_of_pos hEA_C4_pos]; linarith only [hEA_C4_le, hsμ_pos])
  have h50sμ_inf : IsInfinitesimal (5 * (10 * sμ)) := by
    have heq : 5 * (10 * sμ) = sμ * ofReal T 50 := by rw [map_ofNat]; ring
    rw [heq]; exact hsμ_inf.mul_finite (isFinite_ofReal T 50)
  -- `centroid_inf` and `shifted_coeffs_inf` directly from `hEA_o0..hEA_o3`!
  have hcA_inf : IsInfinitesimal (-E_A.dualCoeff3 / (4 * E_A.dualCoeff4)) := by
    have heq : -E_A.dualCoeff3 / (4 * E_A.dualCoeff4) = -(E_A.dualCoeff3 / E_A.dualCoeff4) * ofReal T (1 / 4) := by
      rw [map_div₀, map_one, map_ofNat]; ring
    rw [heq]; exact hEA_o3.2.neg.mul_finite (isFinite_ofReal T (1 / 4))
  have hshift_inf :
      let C4 := E_A.dualCoeff4
      let cA := -E_A.dualCoeff3 / (4 * C4)
      let α2 := (E_A.dualCoeff2 + 3 * E_A.dualCoeff3 * cA + 6 * C4 * cA ^ 2) / C4
      let α1 := (E_A.dualCoeff1 + 2 * E_A.dualCoeff2 * cA + 3 * E_A.dualCoeff3 * cA ^ 2 + 4 * C4 * cA ^ 3) / C4
      let α0 := (E_A.dualCoeff0 + E_A.dualCoeff1 * cA + E_A.dualCoeff2 * cA ^ 2 + E_A.dualCoeff3 * cA ^ 3 + C4 * cA ^ 4) / C4
      IsInfinitesimal α2 ∧ IsInfinitesimal α1 ∧ IsInfinitesimal α0 := by
    dsimp only
    set C4 := E_A.dualCoeff4; set cA := -E_A.dualCoeff3 / (4 * C4)
    have hC4ne : C4 ≠ 0 := hEA_C4_pos.ne'
    have hcA_f : IsFinite cA := hcA_inf.isFinite
    have hcA2 : IsInfinitesimal (cA ^ 2) := by rw [sq]; exact hcA_inf.mul_finite hcA_f
    have hcA3 : IsInfinitesimal (cA ^ 3) := by rw [pow_succ]; exact hcA2.mul_finite hcA_f
    have hcA4 : IsInfinitesimal (cA ^ 4) := by rw [pow_succ]; exact hcA3.mul_finite hcA_f
    have hmul_const : ∀ (x : T.carrier) (k : ℝ), IsInfinitesimal x → IsInfinitesimal (ofReal T k * x) := fun x k hx => by
      rw [mul_comm]; exact hx.mul_finite (isFinite_ofReal T k)
    refine ⟨?_, ?_, ?_⟩
    · have heq : (E_A.dualCoeff2 + 3 * E_A.dualCoeff3 * cA + 6 * C4 * cA ^ 2) / C4 =
          (E_A.dualCoeff2 / C4) + ofReal T 3 * ((E_A.dualCoeff3 / C4) * cA) + ofReal T 6 * cA ^ 2 := by
        rw [map_ofNat, map_ofNat]; field_simp [hC4ne]
      rw [heq]; exact (hEA_o2.2.add (hmul_const _ 3 (hEA_o3.2.mul_finite hcA_f))).add (hmul_const _ 6 hcA2)
    · have heq : (E_A.dualCoeff1 + 2 * E_A.dualCoeff2 * cA + 3 * E_A.dualCoeff3 * cA ^ 2 + 4 * C4 * cA ^ 3) / C4 =
          (E_A.dualCoeff1 / C4) + ofReal T 2 * ((E_A.dualCoeff2 / C4) * cA) +
          ofReal T 3 * ((E_A.dualCoeff3 / C4) * cA ^ 2) + ofReal T 4 * cA ^ 3 := by
        rw [map_ofNat, map_ofNat, map_ofNat]; field_simp [hC4ne]
      rw [heq]; exact ((hEA_o1.2.add (hmul_const _ 2 (hEA_o2.2.mul_finite hcA_f))).add
        (hmul_const _ 3 (hEA_o3.2.mul_finite hcA2.isFinite))).add (hmul_const _ 4 hcA3)
    · have heq : (E_A.dualCoeff0 + E_A.dualCoeff1 * cA + E_A.dualCoeff2 * cA ^ 2 + E_A.dualCoeff3 * cA ^ 3 + C4 * cA ^ 4) / C4 =
          (E_A.dualCoeff0 / C4) + (E_A.dualCoeff1 / C4) * cA + (E_A.dualCoeff2 / C4) * cA ^ 2 +
          (E_A.dualCoeff3 / C4) * cA ^ 3 + cA ^ 4 := by
        field_simp [hC4ne]
      rw [heq]; exact (((hEA_o0.2.add (hEA_o1.2.mul_finite hcA_f)).add (hEA_o2.2.mul_finite hcA2.isFinite)).add
        (hEA_o3.2.mul_finite hcA3.isFinite)).add hcA4
  exact ⟨E_cfg, {
    hM := hM
    order_emb := hcfg_ord
    top_B_unit := hcfg_topB
    topA_C4_pos := hEA_C4_pos
    has_sliceB_scale := ⟨sB, by dsimp only [sB]; positivity, hsB_inf, fun z => hpert_nd (Eb z true) (hEb_B_nd z), hsB_o_C4⟩
    has_topA_nearDisk := ⟨5 * (10 * sμ), by positivity, h50sμ_inf, hEA_nd⟩
    centroid_inf := hcA_inf
    shifted_coeffs_inf := hshift_inf
  }⟩


end EllipseOrders
