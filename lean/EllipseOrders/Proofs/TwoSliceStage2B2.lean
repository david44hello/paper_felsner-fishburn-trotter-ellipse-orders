module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.TwoSliceStage2B1

@[expose] public section

noncomputable section

namespace EllipseOrders

open Filter UltraTree ShapeEllipseU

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

set_option maxHeartbeats 3200000 in
/-- Helper for Subcase 2b: given nested boosted ellipses `t_lo ⊆ t₁ ⊆ t₂ ⊆ t_hi ⊆ B²_T` (`s̃`-nearDisk,
`s̃ ∈ m_K`) whose rotated diagonal `(t_lo*, t_hi*)` has `A0*, max(0, A2*) ≪ Λd := f_{t_lo → t_hi}(0, -1)`
and sub-edge `f_{t₁ → t₂}(0, -1) ≥ (1 / 4) Λd`, we have:
1. `f_{t₁ → t₂}(u(w0)) ≪ Λd`, and
2. for every standard `ε > 0`, there is standard `c > 0` such that `f_{t₁ → t₂}(u) < c Λd` forces
   `|u.1 - u(w0).1| < ε ∧ |u.2 - u(w0).2| < ε`. -/
lemma stage2_quartic_pin_of_small_A0_M2 {T : UltraTree}
    (t_lo t₁ t₂ t_hi : ShapeEllipseU T)
    (hlo1 : t_lo.toSet ⊆ t₁.toSet) (h12 : t₁.toSet ⊆ t₂.toSet)
    (h2hi : t₂.toSet ⊆ t_hi.toSet) (hhiB : t_hi.toSet ⊆ unitDisk2DU T)
    {sTilde : T.carrier} (hsT0 : 0 ≤ sTilde) (hsT_inf : IsInfinitesimal sTilde)
    (hnd_tlo : t_lo.nearDisk sTilde) (hnd_thi : t_hi.nearDisk sTilde)
    {w0 θ0 : ℝ} (hw0 : w0 ≠ 0)
    (hθ0_c : Real.cos θ0 = (1 - w0 ^ 2) / (1 + w0 ^ 2))
    (hθ0_s : Real.sin θ0 = 2 * w0 / (1 + w0 ^ 2))
    (hΛ_pos : 0 < t_hi.supportFn (0, -1) - t_lo.supportFn (0, -1))
    (hA0_o : IsLittleO ((t_hi.rotate (ofReal T θ0)).northNorm (t_lo.rotate (ofReal T θ0))).dualCoeff0
      (t_hi.supportFn (0, -1) - t_lo.supportFn (0, -1)))
    (hM2_o : IsLittleO (max 0 ((t_hi.rotate (ofReal T θ0)).northNorm (t_lo.rotate (ofReal T θ0))).dualCoeff2)
      (t_hi.supportFn (0, -1) - t_lo.supportFn (0, -1)))
    (hsub_south : (1 / 4 : T.carrier) * (t_hi.supportFn (0, -1) - t_lo.supportFn (0, -1)) ≤
      t₂.supportFn (0, -1) - t₁.supportFn (0, -1)) :
    let Λd := t_hi.supportFn (0, -1) - t_lo.supportFn (0, -1)
    let u0 := uStereoU T (ofReal T w0)
    IsLittleO (t₂.supportFn u0 - t₁.supportFn u0) Λd ∧
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
        t₂.supportFn u - t₁.supportFn u < ofReal T c * Λd →
        |u.1 - u0.1| < ofReal T ε ∧ |u.2 - u0.2| < ofReal T ε := by
  set Λd := t_hi.supportFn (0, -1) - t_lo.supportFn (0, -1)
  set u0 := uStereoU T (ofReal T w0)
  have hsT_small : sTilde ≤ (1 / 100000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsT_inf) (1 / 100000) (by norm_num)
    rw [abs_of_nonneg hsT0, map_div₀, map_one, map_ofNat] at h; exact h.le
  have hnd_t1 : t₁.nearDisk sTilde := fun θ => by
    have hlo := (subset_iff_supportTheta_le T t_lo t₁).mp hlo1 θ
    have hhi := (subset_iff_supportTheta_le T t₁ t_hi).mp (h12.trans h2hi) θ
    rw [abs_le]; constructor <;> linarith [(abs_le.mp (hnd_tlo θ)).1, (abs_le.mp (hnd_thi θ)).2]
  have hnd_t2 : t₂.nearDisk sTilde := fun θ => by
    have hlo := (subset_iff_supportTheta_le T t_lo t₂).mp (hlo1.trans h12) θ
    have hhi := (subset_iff_supportTheta_le T t₂ t_hi).mp h2hi θ
    rw [abs_le]; constructor <;> linarith [(abs_le.mp (hnd_tlo θ)).1, (abs_le.mp (hnd_thi θ)).2]
  set r_lo := t_lo.rotate (ofReal T θ0)
  set r₁ := t₁.rotate (ofReal T θ0)
  set r₂ := t₂.rotate (ofReal T θ0)
  set r_hi := t_hi.rotate (ofReal T θ0)
  have hr_lo_hi : r_lo.toSet ⊆ r_hi.toSet := (rotate_subset_iff _ _ _).mpr (hlo1.trans (h12.trans h2hi))
  have hr12 : r₁.toSet ⊆ r₂.toSet := (rotate_subset_iff _ _ _).mpr h12
  have hr_hi_B : r_hi.toSet ⊆ unitDisk2DU T := by
    have hru : ((unitDisk T).rotate (ofReal T θ0)).toSet = unitDisk2DU T := by
      simpa [rotNP, neg_neg] using rotNP_unitDisk (T := T) (-ofReal T θ0)
    rw [← hru]; exact (rotate_subset_iff _ _ _).mpr (by rwa [unitDisk_toSet])
  have hr2_B : r₂.toSet ⊆ unitDisk2DU T := ((rotate_subset_iff _ _ _).mpr h2hi).trans hr_hi_B
  have hnd_rlo : r_lo.nearDisk sTilde := fun α => by rw [rotate_supportTheta]; exact hnd_tlo _
  have hnd_r1 : r₁.nearDisk sTilde := fun α => by rw [rotate_supportTheta]; exact hnd_t1 _
  have hnd_r2 : r₂.nearDisk sTilde := fun α => by rw [rotate_supportTheta]; exact hnd_t2 _
  have hnd_rhi : r_hi.nearDisk sTilde := fun α => by rw [rotate_supportTheta]; exact hnd_thi _
  have hc_eq : cosU T (ofReal T θ0) = ofReal T (Real.cos θ0) := lift1_ofReal Real.cos T θ0
  have hs_eq : sinU T (ofReal T θ0) = ofReal T (Real.sin θ0) := lift1_ofReal Real.sin T θ0
  have hrot_u0 : ∀ t : ShapeEllipseU T, (t.rotate (ofReal T θ0)).supportFn (0, 1) = t.supportFn u0 := fun t => by
    dsimp only [rotate]; rw [t.affineMap_supportFn, hc_eq, hs_eq, hθ0_c, hθ0_s]
    simp only [mul_zero, zero_add, mul_one, neg_mul, neg_zero]
    congr 1; unfold u0 uStereoU; ext
    · dsimp only; rw [map_div₀, map_mul, map_ofNat, map_add, map_one, map_pow]
    · dsimp only; rw [map_div₀, map_sub, map_add, map_one, map_pow]
  set wS : ℝ := 1 / w0
  have hwS_ne : wS ≠ 0 := div_ne_zero (by norm_num) hw0
  have hrot_south : ∀ t : ShapeEllipseU T, (t.rotate (ofReal T θ0)).supportFn (uStereoU T (ofReal T wS)) = t.supportFn (0, -1) := fun t => by
    dsimp only [rotate]; rw [t.affineMap_supportFn, hc_eq, hs_eq, hθ0_c, hθ0_s]; unfold uStereoU
    simp only [zero_mul, zero_add]
    have hne : (1 : ℝ) + wS ^ 2 ≠ 0 := by positivity
    have hne2 : (1 : ℝ) + w0 ^ 2 ≠ 0 := by positivity
    congr 1; apply Prod.ext
    · simp only [← map_pow, ← map_one (ofReal T), ← map_ofNat (ofReal T), ← map_mul, ← map_add, ← map_sub, ← map_div₀]
      rw [show ((1 - w0 ^ 2) / (1 + w0 ^ 2)) * (2 * wS / (1 + wS ^ 2)) +
        (2 * w0 / (1 + w0 ^ 2)) * ((1 - wS ^ 2) / (1 + wS ^ 2)) = 0 by dsimp only [wS]; field_simp [hw0, hne, hne2]; ring]
      exact map_zero _
    · simp only [← map_pow, ← map_one (ofReal T), ← map_ofNat (ofReal T), ← map_mul, ← map_add, ← map_sub, ← map_div₀, ← map_neg]
      rw [show -(2 * w0 / (1 + w0 ^ 2)) * (2 * wS / (1 + wS ^ 2)) +
        ((1 - w0 ^ 2) / (1 + w0 ^ 2)) * ((1 - wS ^ 2) / (1 + wS ^ 2)) = -1 by dsimp only [wS]; field_simp [hw0, hne, hne2]; ring]
  set eDiag := r_hi.northNorm r_lo
  set eSub := r₂.northNorm r₁
  have heDiag_B : eDiag.toSet ⊆ unitDisk2DU T := by rw [← northNorm_self r_hi]; exact northNorm_subset_mono r_hi hr_lo_hi
  have heSub_B : eSub.toSet ⊆ unitDisk2DU T := by rw [← northNorm_self r₂]; exact northNorm_subset_mono r₂ hr12
  have hbr_d := northNorm_dualCoeffs_bridge r_lo r_hi sTilde hsT0 hsT_small hr_lo_hi hr_hi_B hnd_rlo hnd_rhi
  have hbr_s := northNorm_dualCoeffs_bridge r₁ r₂ sTilde hsT0 hsT_small hr12 hr2_B hnd_r1 hnd_r2
  have hqb_d := dualQuartic_coeff_bounds_ultra T eDiag heDiag_B
  have hqb_s := dualQuartic_coeff_bounds_ultra T eSub heSub_B
  have ha0_d_nn : 0 ≤ a0Edge r_lo r_hi := by rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hr_lo_hi (0, 1)]
  have ha0_s_nn : 0 ≤ a0Edge r₁ r₂ := by rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hr12 (0, 1)]
  have ha0_s_le_d : a0Edge r₁ r₂ ≤ a0Edge r_lo r_hi := by
    rw [a0Edge_eq_supportFn, a0Edge_eq_supportFn]
    dsimp only [r₁, r₂, r_lo, r_hi]
    have h1 := (subset_iff_supportFn_le T _ _).mp ((rotate_subset_iff t_lo t₁ (ofReal T θ0)).mpr hlo1) (0, 1)
    have h2 := (subset_iff_supportFn_le T _ _).mp ((rotate_subset_iff t₂ t_hi (ofReal T θ0)).mpr h2hi) (0, 1)
    linarith only [h1, h2]
  have ha0_d_o : IsLittleO (a0Edge r_lo r_hi) Λd := by
    rw [isLittleO_pos_iff ha0_d_nn hΛ_pos]; intro C hC
    have h := (isLittleO_pos_iff hqb_d.1 hΛ_pos).mp hA0_o (C * 2) (by linarith)
    have hlo : (1 / 2 : T.carrier) * a0Edge r_lo r_hi ≤ eDiag.dualCoeff0 := by nlinarith only [hbr_d.2.2.1, ha0_d_nn, hsT0, hsT_small]
    have hC_nn : 0 ≤ ofReal T C := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hC.le
    rw [map_mul, map_ofNat] at h; nlinarith only [h, hlo, hC_nn]
  have ha0_s_o : IsLittleO (a0Edge r₁ r₂) Λd := by
    rw [isLittleO_pos_iff ha0_s_nn hΛ_pos]; intro C hC
    have h := (isLittleO_pos_iff ha0_d_nn hΛ_pos).mp ha0_d_o C hC
    have hC_nn : 0 ≤ ofReal T C := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hC.le
    exact le_trans (mul_le_mul_of_nonneg_left ha0_s_le_d hC_nn) h
  have hA0s_o : IsLittleO eSub.dualCoeff0 Λd := by
    rw [isLittleO_pos_iff hqb_s.1 hΛ_pos]; intro C hC
    have h := (isLittleO_pos_iff ha0_s_nn hΛ_pos).mp ha0_s_o (3 * C) (by linarith)
    have hhi : eSub.dualCoeff0 ≤ 3 * a0Edge r₁ r₂ := by nlinarith only [hbr_s.2.2.2.1, ha0_s_nn, hsT0, hsT_small]
    have hC_nn : 0 ≤ ofReal T C := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hC.le
    rw [map_mul, map_ofNat] at h; nlinarith only [h, hhi, hC_nn]
  have hPart1 : IsLittleO (t₂.supportFn u0 - t₁.supportFn u0) Λd := by
    have heq : t₂.supportFn u0 - t₁.supportFn u0 = a0Edge r₁ r₂ := by rw [a0Edge_eq_supportFn, hrot_u0, hrot_u0]
    rw [heq]; exact ha0_s_o
  -- Helper: `Q(w) / (2 (1+w²)²) ≤ 1 - h(u(w)) ≤ Q(w) / (1+w²)²` for `(1/10)`-nearDisk `e ⊆ B²`
  have hq_vs_gap : ∀ (e : ShapeEllipseU T), e.toSet ⊆ unitDisk2DU T → e.nearDisk (1 / 10 : T.carrier) → ∀ w : T.carrier,
      e.dualQuartic w / (2 * (1 + w ^ 2) ^ 2) ≤ 1 - e.supportFn (uStereoU T w) ∧
      1 - e.supportFn (uStereoU T w) ≤ e.dualQuartic w / ((1 + w ^ 2) ^ 2) := by
    intro e heB hne w
    have hp1 := dualQuartic_part1_ultra T e heB w
    refine ⟨hp1.2.2.2, ?_⟩
    set u := uStereoU T w
    have hu_unit : u.1 ^ 2 + u.2 ^ 2 = 1 := by
      dsimp only [u, uStereoU]; have hpos : (0 : T.carrier) < 1 + w ^ 2 := by positivity
      field_simp [hpos.ne']; ring
    obtain ⟨α, hcα, hsα⟩ := exists_cosU_sinU T (-u.1, -u.2) (by linarith only [hu_unit])
    have hneg_ge : (9 / 10 : T.carrier) ≤ e.supportFn (-u.1, -u.2) := by
      have h1 := (abs_le.mp (hne α)).1; have heq : e.supportFn (-u.1, -u.2) = e.supportTheta α := by rw [supportTheta, hcα, hsα]
      linarith
    have h1mg_nn : 0 ≤ 1 - e.supportFn u := by
      have h := (subset_iff_supportFn_le T e (unitDisk T)).mp (by rwa [unitDisk_toSet]) u
      have hu1 : (unitDisk T).supportFn u = 1 := unitDisk_supportFn_of_unit hu_unit
      linarith
    have hpos : (0 : T.carrier) < (1 + w ^ 2) ^ 2 := by positivity
    rw [le_div_iff₀ hpos, hp1.1]
    have hmul : 0 ≤ (1 + w ^ 2) ^ 2 * (1 - e.supportFn u) := mul_nonneg hpos.le h1mg_nn
    nlinarith only [hneg_ge, hmul]
  have heDiag_nd : eDiag.nearDisk (1 / 10 : T.carrier) := fun α =>
    le_trans ((northNorm_nearDisk_of_nearDisk r_lo r_hi sTilde hsT0 hsT_small hr_lo_hi hr_hi_B hnd_rlo hnd_rhi).1 α) (by linarith only [hsT_small])
  have heSub_nd : eSub.nearDisk (1 / 10 : T.carrier) := fun α =>
    le_trans ((northNorm_nearDisk_of_nearDisk r₁ r₂ sTilde hsT0 hsT_small hr12 hr2_B hnd_r1 hnd_r2).1 α) (by linarith only [hsT_small])
  -- Helper: transfer any standard real `t` through `e₂.northNorm e₁` (`sTilde`-nearDisk): `f(u(t)) ≍ Q(t') / (1 + t'²)²` with `t' = t + o(1)`!
  have htr_real : ∀ (e₁ e₂ : ShapeEllipseU T), e₁.toSet ⊆ e₂.toSet → e₂.toSet ⊆ unitDisk2DU T →
      e₁.nearDisk sTilde → e₂.nearDisk sTilde → ∀ t : ℝ,
      ∃ t' : T.carrier, IsInfinitesimal (t' - ofReal T t) ∧
        (1 / 4 : T.carrier) * ((e₂.northNorm e₁).dualQuartic t' / (1 + t' ^ 2) ^ 2) ≤
          e₂.supportFn (uStereoU T (ofReal T t)) - e₁.supportFn (uStereoU T (ofReal T t)) ∧
        e₂.supportFn (uStereoU T (ofReal T t)) - e₁.supportFn (uStereoU T (ofReal T t)) ≤
          2 * ((e₂.northNorm e₁).dualQuartic t' / (1 + t' ^ 2) ^ 2) := by
    intro e₁ e₂ h12' h2B' hn1' hn2' t
    set ut := uStereoU T (ofReal T t)
    have hut_unit : ut.1 ^ 2 + ut.2 ^ 2 = 1 := by
      dsimp only [ut, uStereoU]; have hpos : (0 : T.carrier) < 1 + ofReal T t ^ 2 := by positivity
      field_simp [hpos.ne']; ring
    obtain ⟨r_tr, vt, hvt_unit, hr_lo, hr_hi, hvt1, hvt2, _, htr⟩ :=
      northNorm_supportDiff_unit_transfer e₁ e₂ sTilde hsT0 hsT_inf h12' h2B' hn2' ut hut_unit
    have h1put_eq : 1 + ut.2 = ofReal T (2 / (1 + t ^ 2)) := by
      dsimp only [ut, uStereoU]; rw [map_div₀, map_ofNat, map_add, map_one, map_pow]
      have hpos : (0 : T.carrier) < 1 + ofReal T t ^ 2 := by positivity
      field_simp [hpos.ne']; ring
    have h1put_pos : 0 < 1 + ut.2 := by rw [h1put_eq, ← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
    have h1pvt_ge : (1 + ut.2) / 2 ≤ 1 + vt.2 := by
      have hs_lt := (isInfinitesimal_iff_lt.mp hsT_inf) (1 / (100 * (1 + t ^ 2))) (by positivity)
      rw [abs_of_nonneg hsT0] at hs_lt
      have hmul : 100 * sTilde < (1 + ut.2) / 2 := by
        rw [h1put_eq]
        have h1 : ofReal T (1 / (100 * (1 + t ^ 2))) = (1 / 100 : T.carrier) * (ofReal T (2 / (1 + t ^ 2)) / 2) := by
          rw [← map_ofNat (ofReal T) 2, ← map_div₀, ← map_ofNat (ofReal T) 100, ← map_one (ofReal T), ← map_div₀, ← map_mul]
          congr 1; field_simp [(show (1 : ℝ) + t ^ 2 ≠ 0 by positivity)]
        rw [h1] at hs_lt; linarith only [hs_lt]
      linarith only [(abs_le.mp hvt2).1, hmul]
    have h1pvt_pos : 0 < 1 + vt.2 := lt_of_lt_of_le (by linarith only [h1put_pos]) h1pvt_ge
    set t' := vt.1 / (1 + vt.2)
    have hvt_ne : vt ≠ (0, -1) := fun h => by rw [h] at h1pvt_pos; norm_num at h1pvt_pos
    have hvt_eq : vt = uStereoU T t' := (uStereoU_eq_of_ne_south hvt_unit hvt_ne).2.symm
    have ht'_inf : IsInfinitesimal (t' - ofReal T t) := by
      have ht_eq : ofReal T t = ut.1 / (1 + ut.2) := by
        dsimp only [ut, uStereoU]; have hpos : (0 : T.carrier) < 1 + ofReal T t ^ 2 := by positivity
        field_simp [hpos.ne']; ring
      have hid : t' - ofReal T t = ((vt.1 - ut.1) * (1 + ut.2) - ut.1 * (vt.2 - ut.2)) / ((1 + vt.2) * (1 + ut.2)) := by
        dsimp only [t']; rw [ht_eq]; field_simp [h1pvt_pos.ne', h1put_pos.ne']; ring
      rw [hid, div_eq_mul_inv]
      have hv1_i : IsInfinitesimal (vt.1 - ut.1) := (hsT_inf.mul_finite (isFinite_ofReal T 100)).of_abs_le (by
        rw [abs_mul, abs_of_nonneg hsT0, map_ofNat, abs_of_pos (by norm_num : (0 : T.carrier) < 100), mul_comm]; exact hvt1)
      have hv2_i : IsInfinitesimal (vt.2 - ut.2) := (hsT_inf.mul_finite (isFinite_ofReal T 100)).of_abs_le (by
        rw [abs_mul, abs_of_nonneg hsT0, map_ofNat, abs_of_pos (by norm_num : (0 : T.carrier) < 100), mul_comm]; exact hvt2)
      have hu1_f : IsFinite ut.1 := ⟨1, by rw [map_one, abs_le]; constructor <;> nlinarith [hut_unit, sq_nonneg ut.2]⟩
      have hu2_f : IsFinite (1 + ut.2) := ⟨2, by rw [map_ofNat, abs_le]; constructor <;> nlinarith [hut_unit, sq_nonneg ut.1]⟩
      have hden_f : IsFinite ((1 + vt.2) * (1 + ut.2))⁻¹ := by
        have hpos_d : 0 < (1 + vt.2) * (1 + ut.2) := mul_pos h1pvt_pos h1put_pos
        have hge : ofReal T (2 / (1 + t ^ 2) ^ 2) ≤ (1 + vt.2) * (1 + ut.2) := by
          have h1 : (1 + ut.2) ^ 2 / 2 ≤ (1 + vt.2) * (1 + ut.2) := by nlinarith only [h1pvt_ge, h1put_pos]
          have h2 : (1 + ut.2) ^ 2 / 2 = ofReal T (2 / (1 + t ^ 2) ^ 2) := by
            rw [h1put_eq, ← map_pow, ← map_ofNat (ofReal T) 2, ← map_div₀]
            congr 1; field_simp [(show (1 : ℝ) + t ^ 2 ≠ 0 by positivity)]
          linarith only [h1, h2]
        refine ⟨(1 + t ^ 2) ^ 2 / 2, ?_⟩
        rw [abs_of_pos (inv_pos.mpr hpos_d), inv_le_iff_one_le_mul₀ hpos_d]
        have hprod : ofReal T ((1 + t ^ 2) ^ 2 / 2) * ofReal T (2 / (1 + t ^ 2) ^ 2) = 1 := by
          rw [← map_mul, show ((1 + t ^ 2) ^ 2 / 2) * (2 / (1 + t ^ 2) ^ 2) = 1 by field_simp [(show (1 : ℝ) + t ^ 2 ≠ 0 by positivity)], map_one]
        have hposC : 0 < ofReal T ((1 + t ^ 2) ^ 2 / 2) := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
        nlinarith only [hge, hprod, hposC]
      exact ((hv1_i.mul_finite hu2_f).sub (hu1_f.mul_infinitesimal hv2_i)).mul_finite hden_f
    have hnn_B : (e₂.northNorm e₁).toSet ⊆ unitDisk2DU T := by rw [← northNorm_self e₂]; exact northNorm_subset_mono e₂ h12'
    have hnn_nd : (e₂.northNorm e₁).nearDisk (1 / 10 : T.carrier) := fun α =>
      le_trans ((northNorm_nearDisk_of_nearDisk e₁ e₂ sTilde hsT0 hsT_small h12' h2B' hn1' hn2').1 α) (by linarith only [hsT_small])
    have hq := hq_vs_gap (e₂.northNorm e₁) hnn_B hnn_nd t'
    have hq_nn : 0 ≤ (e₂.northNorm e₁).dualQuartic t' / (1 + t' ^ 2) ^ 2 :=
      div_nonneg (dualQuartic_part1_ultra T _ hnn_B t').2.1 (by positivity)
    rw [hvt_eq] at htr
    refine ⟨t', ht'_inf, ?_, ?_⟩
    · have h1 : (e₂.northNorm e₁).dualQuartic t' / (2 * (1 + t' ^ 2) ^ 2) =
          (1 / 2 : T.carrier) * ((e₂.northNorm e₁).dualQuartic t' / (1 + t' ^ 2) ^ 2) := by
        have hpos_d : (0 : T.carrier) < (1 + t' ^ 2) ^ 2 := by positivity
        field_simp [hpos_d.ne']
      rw [h1] at hq; rw [htr]; nlinarith only [hq.1, hr_lo, hq_nn]
    · have h1mg_nn : 0 ≤ 1 - (e₂.northNorm e₁).supportFn (uStereoU T t') :=
        le_trans (div_nonneg (dualQuartic_part1_ultra T _ hnn_B t').2.1 (by positivity)) hq.1
      rw [htr]; nlinarith only [hq.2, hr_hi, hq_nn, h1mg_nn]
  -- Helper: from `A0 ≪ X`, `max 0 A2 ≪ X`, `A4 ≤ C * X`, conclude `|A1|, |A2|, |A3| ≪ X`!
  have hcoeff_small : ∀ (e : ShapeEllipseU T) (X : T.carrier) (CX : ℝ),
      e.toSet ⊆ unitDisk2DU T → 0 < X → 0 < CX →
      IsLittleO e.dualCoeff0 X → IsLittleO (max 0 e.dualCoeff2) X → e.dualCoeff4 ≤ ofReal T CX * X →
      IsLittleO e.dualCoeff1 X ∧ IsLittleO e.dualCoeff2 X ∧ IsLittleO e.dualCoeff3 X := by
    intro e X CX heB hX_pos hCX h0o h2o h4le
    have hqb := dualQuartic_coeff_bounds_ultra T e heB
    have hCX_posT : 0 < ofReal T CX := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hCX
    have hA0A4_o : IsLittleO (sqrtU T (e.dualCoeff0 * e.dualCoeff4)) X := by
      rw [isLittleO_pos_iff (sqrtU_nonneg _ _) hX_pos]; intro C hC
      have h0 := isLittleO_lt_mul_of_pos h0o hqb.1 hX_pos (show (0 : ℝ) < 1 / (C ^ 2 * CX) by positivity)
      have hC_posT : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
      have hsq := sqrtU_sq T (mul_nonneg hqb.1 hqb.2.1)
      have hprod : (ofReal T C * sqrtU T (e.dualCoeff0 * e.dualCoeff4)) ^ 2 ≤ X ^ 2 := by
        rw [mul_pow, hsq]
        have h1 : e.dualCoeff0 * e.dualCoeff4 ≤ (ofReal T (1 / (C ^ 2 * CX)) * X) * (ofReal T CX * X) :=
          mul_le_mul h0.le h4le hqb.2.1 (mul_nonneg (by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)) hX_pos.le)
        have hcancel : ofReal T C ^ 2 * (ofReal T (1 / (C ^ 2 * CX)) * ofReal T CX) = 1 := by
          rw [← map_pow, ← map_mul, ← map_mul, show C ^ 2 * (1 / (C ^ 2 * CX) * CX) = 1 by field_simp [hC.ne', hCX.ne'], map_one]
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (ofReal T C))
        rw [show ofReal T C ^ 2 * (ofReal T (1 / (C ^ 2 * CX)) * X * (ofReal T CX * X)) =
          (ofReal T C ^ 2 * (ofReal T (1 / (C ^ 2 * CX)) * ofReal T CX)) * X ^ 2 by ring, hcancel, one_mul] at h2
        exact h2
      nlinarith only [hprod, hX_pos, mul_nonneg hC_posT.le (sqrtU_nonneg T (e.dualCoeff0 * e.dualCoeff4))]
    have h2_o : IsLittleO e.dualCoeff2 X := by
      rw [isLittleO_iff_forall hX_pos.ne']; intro C hC
      have hC_posT : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
      have h1 := isLittleO_lt_mul_of_pos h2o (le_max_left _ _) hX_pos (show (0 : ℝ) < 1 / C by positivity)
      have h2 := isLittleO_lt_mul_of_pos hA0A4_o (sqrtU_nonneg _ _) hX_pos (show (0 : ℝ) < 1 / (2 * C) by positivity)
      have habs : |e.dualCoeff2| ≤ ofReal T (1 / C) * X := by
        rw [abs_le]; constructor
        · have h2' : 2 * ofReal T (1 / (2 * C)) = ofReal T (1 / C) := by
            rw [← map_ofNat (ofReal T) 2, ← map_mul]; congr 1; field_simp [hC.ne']
          rw [show ofReal T (1 / C) * X = 2 * (ofReal T (1 / (2 * C)) * X) by rw [← h2']; ring]
          linarith only [hqb.2.2.1, h2]
        · linarith only [le_max_right 0 e.dualCoeff2, h1]
      have hm := mul_le_mul_of_nonneg_left habs hC_posT.le
      have hcancel : ofReal T C * ofReal T (1 / C) = 1 := by
        rw [← map_mul, show C * (1 / C) = 1 by field_simp [hC.ne'], map_one]
      rw [abs_of_pos hX_pos]
      rw [show ofReal T C * (ofReal T (1 / C) * X) = (ofReal T C * ofReal T (1 / C)) * X by ring, hcancel, one_mul] at hm
      exact hm
    set Γ := max 0 e.dualCoeff2 + 2 * sqrtU T (e.dualCoeff0 * e.dualCoeff4)
    have hΓ_nn : 0 ≤ Γ := add_nonneg (le_max_left _ _) (mul_nonneg (by norm_num) (sqrtU_nonneg _ _))
    have hinner_o : IsLittleO Γ X := by
      rw [isLittleO_pos_iff hΓ_nn hX_pos]; intro C hC
      have h1 := (isLittleO_pos_iff (le_max_left _ _) hX_pos).mp h2o (2 * C) (by linarith)
      have h2 := (isLittleO_pos_iff (sqrtU_nonneg _ _) hX_pos).mp hA0A4_o (4 * C) (by linarith)
      rw [map_mul, map_ofNat] at h1 h2
      dsimp only [Γ]; linarith only [h1, h2]
    have h3_o : IsLittleO e.dualCoeff3 X := by
      rw [isLittleO_iff_forall hX_pos.ne']; intro C hC
      have hi := isLittleO_lt_mul_of_pos hinner_o hΓ_nn hX_pos (show (0 : ℝ) < 1 / (64 * C ^ 2 * CX) by positivity)
      have hsq := sqrtU_sq T (mul_nonneg hqb.2.1 hΓ_nn)
      have hC_posT : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
      have hprod : (8 * ofReal T C * sqrtU T (e.dualCoeff4 * Γ)) ^ 2 ≤ X ^ 2 := by
        rw [mul_pow, hsq]
        have h1 : e.dualCoeff4 * Γ ≤ (ofReal T CX * X) * (ofReal T (1 / (64 * C ^ 2 * CX)) * X) :=
          mul_le_mul h4le hi.le hΓ_nn (mul_nonneg hCX_posT.le hX_pos.le)
        have hcancel : (8 * ofReal T C) ^ 2 * (ofReal T CX * ofReal T (1 / (64 * C ^ 2 * CX))) = 1 := by
          rw [mul_pow, ← map_ofNat (ofReal T) 8, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_mul]
          rw [show (8 : ℝ) ^ 2 * C ^ 2 * (CX * (1 / (64 * C ^ 2 * CX))) = 1 by field_simp [hC.ne', hCX.ne']; ring, map_one]
        have hm := mul_le_mul_of_nonneg_left h1 (sq_nonneg (8 * ofReal T C))
        rw [show (8 * ofReal T C) ^ 2 * (ofReal T CX * X * (ofReal T (1 / (64 * C ^ 2 * CX)) * X)) =
          ((8 * ofReal T C) ^ 2 * (ofReal T CX * ofReal T (1 / (64 * C ^ 2 * CX)))) * X ^ 2 by ring, hcancel, one_mul] at hm
        exact hm
      have hsr : 8 * ofReal T C * sqrtU T (e.dualCoeff4 * Γ) ≤ X := by
        nlinarith only [hprod, hX_pos, mul_nonneg (by positivity : (0 : T.carrier) ≤ 8 * ofReal T C) (sqrtU_nonneg T (e.dualCoeff4 * Γ))]
      rw [abs_of_pos hX_pos]
      have hm := mul_le_mul_of_nonneg_left hqb.2.2.2.2 hC_posT.le
      linarith only [hm, hsr]
    have h1_o : IsLittleO e.dualCoeff1 X := by
      rw [isLittleO_iff_forall hX_pos.ne']; intro C hC
      have h0 := isLittleO_lt_mul_of_pos h0o hqb.1 hX_pos one_pos
      have hi := isLittleO_lt_mul_of_pos hinner_o hΓ_nn hX_pos (show (0 : ℝ) < 1 / (49 * C ^ 2) by positivity)
      have hsq := sqrtU_sq T (mul_nonneg hqb.1 hΓ_nn)
      have hC_posT : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
      have hprod : (7 * ofReal T C * sqrtU T (e.dualCoeff0 * Γ)) ^ 2 ≤ X ^ 2 := by
        rw [mul_pow, hsq]; rw [map_one, one_mul] at h0
        have h1 : e.dualCoeff0 * Γ ≤ X * (ofReal T (1 / (49 * C ^ 2)) * X) := mul_le_mul h0.le hi.le hΓ_nn hX_pos.le
        have hcancel : (7 * ofReal T C) ^ 2 * ofReal T (1 / (49 * C ^ 2)) = 1 := by
          rw [mul_pow, ← map_ofNat (ofReal T) 7, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
          rw [show (7 : ℝ) ^ 2 * C ^ 2 * (1 / (49 * C ^ 2)) = 1 by field_simp [hC.ne']; ring, map_one]
        have hm := mul_le_mul_of_nonneg_left h1 (sq_nonneg (7 * ofReal T C))
        rw [show (7 * ofReal T C) ^ 2 * (X * (ofReal T (1 / (49 * C ^ 2)) * X)) =
          ((7 * ofReal T C) ^ 2 * ofReal T (1 / (49 * C ^ 2))) * X ^ 2 by ring, hcancel, one_mul] at hm
        exact hm
      have hsr : 7 * ofReal T C * sqrtU T (e.dualCoeff0 * Γ) ≤ X := by
        nlinarith only [hprod, hX_pos, mul_nonneg (by positivity : (0 : T.carrier) ≤ 7 * ofReal T C) (sqrtU_nonneg T (e.dualCoeff0 * Γ))]
      rw [abs_of_pos hX_pos]
      have hm := mul_le_mul_of_nonneg_left hqb.2.2.2.1 hC_posT.le
      linarith only [hm, hsr]
    exact ⟨h1_o, h2_o, h3_o⟩
  -- Step 1A: Prove `eDiag.dualCoeff4 ≤ C_d * Λd` (`C_d := 1000 * (1 + wS²)² / wS⁴`)!
  set C_d : ℝ := 1000 * (1 + wS ^ 2) ^ 2 / wS ^ 4
  have hCd_pos : 0 < C_d := by positivity
  have hA4d_le : eDiag.dualCoeff4 ≤ ofReal T C_d * Λd := by
    by_contra hgt; push Not at hgt
    obtain ⟨wS', hwS'_inf, hlo_S, _⟩ := htr_real r_lo r_hi hr_lo_hi hr_hi_B hnd_rlo hnd_rhi wS
    have hfS : r_hi.supportFn (uStereoU T (ofReal T wS)) - r_lo.supportFn (uStereoU T (ofReal T wS)) = Λd := by
      dsimp only [r_hi, r_lo, Λd]; rw [hrot_south, hrot_south]
    rw [hfS] at hlo_S
    have hA4_pos : 0 < eDiag.dualCoeff4 := lt_trans (mul_pos (by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hCd_pos) hΛ_pos) hgt
    have h0o4 : IsLittleO eDiag.dualCoeff0 eDiag.dualCoeff4 := by
      rw [isLittleO_pos_iff hqb_d.1 hA4_pos]; intro C hC
      have h := (isLittleO_pos_iff hqb_d.1 hΛ_pos).mp hA0_o (C / C_d) (div_pos hC hCd_pos)
      have hCd_nn : 0 ≤ ofReal T C_d := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hCd_pos.le
      have hm := mul_le_mul_of_nonneg_left h hCd_nn
      rw [← mul_assoc, ← map_mul, mul_div_cancel₀ C hCd_pos.ne'] at hm
      exact le_trans hm hgt.le
    have h2o4 : IsLittleO (max 0 eDiag.dualCoeff2) eDiag.dualCoeff4 := by
      rw [isLittleO_pos_iff (le_max_left _ _) hA4_pos]; intro C hC
      have h := (isLittleO_pos_iff (le_max_left _ _) hΛ_pos).mp hM2_o (C / C_d) (div_pos hC hCd_pos)
      have hCd_nn : 0 ≤ ofReal T C_d := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hCd_pos.le
      have hm := mul_le_mul_of_nonneg_left h hCd_nn
      rw [← mul_assoc, ← map_mul, mul_div_cancel₀ C hCd_pos.ne'] at hm
      exact le_trans hm hgt.le
    obtain ⟨h1o4, h2o4', h3o4⟩ := hcoeff_small eDiag eDiag.dualCoeff4 1 heDiag_B hA4_pos one_pos h0o4 h2o4 (by rw [map_one, one_mul])
    have hwS'_bd : (1 / 2 : T.carrier) * ofReal T |wS| ≤ |wS'| ∧ |wS'| ≤ 2 * ofReal T |wS| := by
      have h := (isInfinitesimal_iff_lt.mp hwS'_inf) (|wS| / 2) (by positivity)
      have h2_eq : ofReal T (|wS| / 2) = ofReal T |wS| / 2 := by rw [map_div₀, map_ofNat]
      rw [h2_eq] at h
      have h1 := abs_sub_abs_le_abs_sub (ofReal T wS) wS'; rw [abs_sub_comm, ← ofReal_abs] at h1
      have h2 := abs_sub_abs_le_abs_sub wS' (ofReal T wS); rw [← ofReal_abs] at h2
      constructor <;> linarith only [h, h1, h2]
    set ε0 : ℝ := wS ^ 4 / (1000 * (1 + 2 * |wS|) ^ 3)
    have hε0 : 0 < ε0 := by positivity
    have hε0_nn : (0 : T.carrier) ≤ ofReal T ε0 := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hε0.le
    have h0e := (isLittleO_lt_mul_of_pos h0o4 hqb_d.1 hA4_pos hε0).le
    have h1e : |eDiag.dualCoeff1| ≤ ofReal T ε0 * eDiag.dualCoeff4 := by
      have h := (isLittleO_iff_forall hA4_pos.ne').mp h1o4 (1 / ε0) (by positivity); rw [abs_of_pos hA4_pos] at h
      have hmul := mul_le_mul_of_nonneg_left h hε0_nn
      have hc : ofReal T ε0 * ofReal T (1 / ε0) = 1 := by rw [← map_mul, show ε0 * (1 / ε0) = 1 by field_simp [hε0.ne'], map_one]
      rw [show ofReal T ε0 * (ofReal T (1 / ε0) * |eDiag.dualCoeff1|) = (ofReal T ε0 * ofReal T (1 / ε0)) * |eDiag.dualCoeff1| by ring, hc, one_mul] at hmul
      exact hmul
    have h2e : |eDiag.dualCoeff2| ≤ ofReal T ε0 * eDiag.dualCoeff4 := by
      have h := (isLittleO_iff_forall hA4_pos.ne').mp h2o4' (1 / ε0) (by positivity); rw [abs_of_pos hA4_pos] at h
      have hmul := mul_le_mul_of_nonneg_left h hε0_nn
      have hc : ofReal T ε0 * ofReal T (1 / ε0) = 1 := by rw [← map_mul, show ε0 * (1 / ε0) = 1 by field_simp [hε0.ne'], map_one]
      rw [show ofReal T ε0 * (ofReal T (1 / ε0) * |eDiag.dualCoeff2|) = (ofReal T ε0 * ofReal T (1 / ε0)) * |eDiag.dualCoeff2| by ring, hc, one_mul] at hmul
      exact hmul
    have h3e : |eDiag.dualCoeff3| ≤ ofReal T ε0 * eDiag.dualCoeff4 := by
      have h := (isLittleO_iff_forall hA4_pos.ne').mp h3o4 (1 / ε0) (by positivity); rw [abs_of_pos hA4_pos] at h
      have hmul := mul_le_mul_of_nonneg_left h hε0_nn
      have hc : ofReal T ε0 * ofReal T (1 / ε0) = 1 := by rw [← map_mul, show ε0 * (1 / ε0) = 1 by field_simp [hε0.ne'], map_one]
      rw [show ofReal T ε0 * (ofReal T (1 / ε0) * |eDiag.dualCoeff3|) = (ofReal T ε0 * ofReal T (1 / ε0)) * |eDiag.dualCoeff3| by ring, hc, one_mul] at hmul
      exact hmul
    have hB : 1 + |wS'| ≤ ofReal T (1 + 2 * |wS|) := by rw [map_add, map_one, map_mul, map_ofNat]; linarith only [hwS'_bd.2]
    have hB_ge1 : (1 : T.carrier) ≤ ofReal T (1 + 2 * |wS|) := by rw [← map_one (ofReal T)]; exact (ofReal_le_iff T).mpr (by linarith [abs_nonneg wS])
    have hpow_le : ∀ k : ℕ, k ≤ 3 → |wS'| ^ k ≤ ofReal T (1 + 2 * |wS|) ^ 3 := fun k hk => by
      have h1 : |wS'| ≤ ofReal T (1 + 2 * |wS|) := by linarith only [hB]
      calc |wS'| ^ k ≤ ofReal T (1 + 2 * |wS|) ^ k := pow_le_pow_left₀ (abs_nonneg _) h1 k
        _ ≤ ofReal T (1 + 2 * |wS|) ^ 3 := pow_le_pow_right₀ hB_ge1 hk
    have hpoly := dualQuartic_eq_poly_ultra T eDiag wS'
    have hlow_sum : -(4 * ofReal T ε0 * ofReal T (1 + 2 * |wS|) ^ 3 * eDiag.dualCoeff4) ≤
        eDiag.dualCoeff0 + eDiag.dualCoeff1 * wS' + eDiag.dualCoeff2 * wS' ^ 2 + eDiag.dualCoeff3 * wS' ^ 3 := by
      have h0nn : 0 ≤ eDiag.dualCoeff0 := hqb_d.1
      have hε4_nn : 0 ≤ ofReal T ε0 * eDiag.dualCoeff4 := mul_nonneg hε0_nn hA4_pos.le
      have ht1 : -(ofReal T ε0 * ofReal T (1 + 2 * |wS|) ^ 3 * eDiag.dualCoeff4) ≤ eDiag.dualCoeff1 * wS' := by
        have := (abs_le.mp (show |eDiag.dualCoeff1 * wS'| ≤ ofReal T ε0 * eDiag.dualCoeff4 * ofReal T (1 + 2 * |wS|) ^ 3 by
          rw [abs_mul]; exact mul_le_mul h1e (by simpa using hpow_le 1 (by omega)) (abs_nonneg _) hε4_nn)).1
        linarith only [this]
      have ht2 : -(ofReal T ε0 * ofReal T (1 + 2 * |wS|) ^ 3 * eDiag.dualCoeff4) ≤ eDiag.dualCoeff2 * wS' ^ 2 := by
        have := (abs_le.mp (show |eDiag.dualCoeff2 * wS' ^ 2| ≤ ofReal T ε0 * eDiag.dualCoeff4 * ofReal T (1 + 2 * |wS|) ^ 3 by
          rw [abs_mul, abs_pow]; exact mul_le_mul h2e (hpow_le 2 (by omega)) (pow_nonneg (abs_nonneg _) 2) hε4_nn)).1
        linarith only [this]
      have ht3 : -(ofReal T ε0 * ofReal T (1 + 2 * |wS|) ^ 3 * eDiag.dualCoeff4) ≤ eDiag.dualCoeff3 * wS' ^ 3 := by
        have := (abs_le.mp (show |eDiag.dualCoeff3 * wS' ^ 3| ≤ ofReal T ε0 * eDiag.dualCoeff4 * ofReal T (1 + 2 * |wS|) ^ 3 by
          rw [abs_mul, abs_pow]; exact mul_le_mul h3e (hpow_le 3 (by omega)) (pow_nonneg (abs_nonneg _) 3) hε4_nn)).1
        linarith only [this]
      have hε_nn : 0 ≤ ofReal T ε0 * ofReal T (1 + 2 * |wS|) ^ 3 * eDiag.dualCoeff4 :=
        mul_nonneg (mul_nonneg hε0_nn (pow_nonneg (by linarith only [hB_ge1]) 3)) hA4_pos.le
      linarith only [h0nn, ht1, ht2, ht3, hε_nn]
    have hε_eq : ofReal T ε0 * ofReal T (1 + 2 * |wS|) ^ 3 = (1 / 1000 : T.carrier) * ofReal T (wS ^ 4) := by
      dsimp only [ε0]; rw [← map_pow, ← map_mul, ← map_ofNat (ofReal T) 1000, ← map_one (ofReal T), ← map_div₀, ← map_mul]
      congr 1; field_simp [(show (1 : ℝ) + 2 * |wS| ≠ 0 by positivity)]
    have hw4 : (1 / 16 : T.carrier) * ofReal T (wS ^ 4) ≤ wS' ^ 4 := by
      have hnn : (0 : T.carrier) ≤ (1 / 2 : T.carrier) * ofReal T |wS| :=
        mul_nonneg (by norm_num) (by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (abs_nonneg wS))
      have h1 := pow_le_pow_left₀ hnn hwS'_bd.1 4
      rw [mul_pow, ← map_pow, show |wS| ^ 4 = wS ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs],
          show |wS'| ^ 4 = wS' ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]] at h1
      have : ((1 / 2 : T.carrier)) ^ 4 = 1 / 16 := by norm_num
      rwa [this] at h1
    have hq_ge : (1 / 32 : T.carrier) * ofReal T (wS ^ 4) * eDiag.dualCoeff4 ≤ eDiag.dualQuartic wS' := by
      rw [hpoly]
      rw [show 4 * ofReal T ε0 * ofReal T (1 + 2 * |wS|) ^ 3 * eDiag.dualCoeff4 =
        4 * (ofReal T ε0 * ofReal T (1 + 2 * |wS|) ^ 3) * eDiag.dualCoeff4 by ring, hε_eq] at hlow_sum
      have hm := mul_le_mul_of_nonneg_left hw4 hA4_pos.le
      have hw4_pos : 0 < ofReal T (wS ^ 4) := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
      nlinarith only [hlow_sum, hm, hw4_pos, hA4_pos]
    have hden_ub : (1 + wS' ^ 2) ^ 2 ≤ 16 * ofReal T ((1 + wS ^ 2) ^ 2) := by
      have hsq : wS' ^ 2 ≤ 4 * ofReal T (wS ^ 2) := by
        have h1 := pow_le_pow_left₀ (abs_nonneg wS') hwS'_bd.2 2
        rw [sq_abs, mul_pow, ← map_pow, sq_abs, show (2 : T.carrier) ^ 2 = 4 by norm_num] at h1; exact h1
      have h1 : 1 + wS' ^ 2 ≤ 4 * ofReal T (1 + wS ^ 2) := by rw [map_add, map_one]; linarith only [hsq]
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, ← map_pow, show (4 : T.carrier) ^ 2 = 16 by norm_num] at h2; exact h2
    have hcontra : 4 * (1 + wS' ^ 2) ^ 2 * Λd < eDiag.dualQuartic wS' := by
      have hstep1 : 4 * (1 + wS' ^ 2) ^ 2 * Λd ≤ 64 * ofReal T ((1 + wS ^ 2) ^ 2) * Λd := by
        have := mul_le_mul_of_nonneg_right hden_ub hΛ_pos.le; linarith only [this]
      have hstep2 : (1 / 32 : T.carrier) * ofReal T (wS ^ 4) * (ofReal T C_d * Λd) =
          (1000 / 32 : T.carrier) * ofReal T ((1 + wS ^ 2) ^ 2) * Λd := by
        dsimp only [C_d]; rw [map_div₀, map_mul, map_ofNat]
        have hne : ofReal T (wS ^ 4) ≠ 0 := by
          have : 0 < ofReal T (wS ^ 4) := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
          exact this.ne'
        field_simp [hne]
      -- Wait: `1000 / 32 = 31.25 < 64`! Use `wS'² ≤ 2 * (1 + wS²)` instead of `4` (since `wS' = wS + o(1)` ⇒ `|wS'| ≤ (5/4) |wS|`)!
      have hwS'_tight : |wS'| ≤ (5 / 4 : T.carrier) * ofReal T |wS| := by
        have h := (isInfinitesimal_iff_lt.mp hwS'_inf) (|wS| / 4) (by positivity)
        have h4_eq : ofReal T (|wS| / 4) = ofReal T |wS| / 4 := by rw [map_div₀, map_ofNat]
        rw [h4_eq] at h
        have h2 := abs_sub_abs_le_abs_sub wS' (ofReal T wS); rw [← ofReal_abs] at h2
        linarith only [h, h2]
      have hden_tight : (1 + wS' ^ 2) ^ 2 ≤ 4 * ofReal T ((1 + wS ^ 2) ^ 2) := by
        have hsq : wS' ^ 2 ≤ 2 * ofReal T (wS ^ 2) := by
          have h1 := pow_le_pow_left₀ (abs_nonneg wS') hwS'_tight 2
          rw [sq_abs, mul_pow, ← map_pow, sq_abs] at h1
          have hw2_nn : 0 ≤ ofReal T (wS ^ 2) := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (sq_nonneg wS)
          nlinarith only [h1, hw2_nn]
        have h1 : 1 + wS' ^ 2 ≤ 2 * ofReal T (1 + wS ^ 2) := by rw [map_add, map_one]; linarith only [hsq]
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        rw [mul_pow, ← map_pow, show (2 : T.carrier) ^ 2 = 4 by norm_num] at h2; exact h2
      have hstep1' : 4 * (1 + wS' ^ 2) ^ 2 * Λd ≤ 16 * ofReal T ((1 + wS ^ 2) ^ 2) * Λd := by
        have := mul_le_mul_of_nonneg_right hden_tight hΛ_pos.le; linarith only [this]
      have hpos4 : 0 < ofReal T (wS ^ 4) := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
      have hpos1 : 0 < ofReal T ((1 + wS ^ 2) ^ 2) := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
      have hstep3 : (1 / 32 : T.carrier) * ofReal T (wS ^ 4) * (ofReal T C_d * Λd) < (1 / 32 : T.carrier) * ofReal T (wS ^ 4) * eDiag.dualCoeff4 :=
        mul_lt_mul_of_pos_left hgt (by positivity)
      nlinarith only [hstep1', hstep2, hstep3, hq_ge, hpos1, hΛ_pos]
    have hden_pos : (0 : T.carrier) < (1 + wS' ^ 2) ^ 2 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hden_pos] at hlo_S
    linarith only [hlo_S, hcontra]
  -- Step 1B: `eDiag` has `A0, |A1|, |A2|, |A3| ≪ Λd`, and `eSub` has `A4 ≤ 4 C_d Λd`, `|A1|, |A2|, |A3| ≤ C' Λd`!
  obtain ⟨h1d_o, h2d_o, h3d_o⟩ := hcoeff_small eDiag Λd C_d heDiag_B hΛ_pos hCd_pos hA0_o hM2_o hA4d_le
  have hA4s_le : eSub.dualCoeff4 ≤ ofReal T (4 * C_d) * Λd := by
    have ha4_le : a4Edge r₁ r₂ ≤ a4Edge r_lo r_hi := by
      rw [a4Edge_eq_supportFn, a4Edge_eq_supportFn]
      dsimp only [r₁, r₂, r_lo, r_hi]
      have h1 := (subset_iff_supportFn_le T _ _).mp ((rotate_subset_iff t_lo t₁ (ofReal T θ0)).mpr hlo1) (0, -1)
      have h2 := (subset_iff_supportFn_le T _ _).mp ((rotate_subset_iff t₂ t_hi (ofReal T θ0)).mpr h2hi) (0, -1)
      linarith only [h1, h2]
    have ha4_d_nn : 0 ≤ a4Edge r_lo r_hi := by rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hr_lo_hi (0, -1)]
    have ha4_s_nn : 0 ≤ a4Edge r₁ r₂ := by rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hr12 (0, -1)]
    have h1 : eSub.dualCoeff4 ≤ 3 * a4Edge r₁ r₂ := by nlinarith only [hbr_s.2.2.2.2.2.1, ha4_s_nn, hsT0, hsT_small]
    have h2 : a4Edge r_lo r_hi ≤ (4 / 3 : T.carrier) * eDiag.dualCoeff4 := by nlinarith only [hbr_d.2.2.2.2.1, ha4_d_nn, hsT0, hsT_small]
    rw [map_mul, map_ofNat]; nlinarith only [h1, h2, ha4_le, hA4d_le, hqb_d.2.1]
  -- Rough bound `|eSub.dualCoeff2|, |eSub.dualCoeff1|, |eSub.dualCoeff3| ≤ C_r * Λd` via `supportMaxDiff r₁ r₂ ≤ 4 C_d Λd`!
  have hΔ_diag_le : supportMaxDiff r_lo r_hi ≤ 4 * ofReal T C_d * Λd := by
    obtain ⟨θm, hθm⟩ := exists_eq_supportMaxDiff r_lo r_hi
    rw [← hθm]
    set u := (cosU T θm, sinU T θm)
    have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := cosU_sq_add_sinU_sq T θm
    obtain ⟨r_tr, v, hv_unit, _, hr_hi, _, _, _, htr⟩ :=
      northNorm_supportDiff_unit_transfer r_lo r_hi sTilde hsT0 hsT_inf hr_lo_hi hr_hi_B hnd_rhi u hu
    change r_hi.supportFn u - r_lo.supportFn u ≤ _
    rw [htr]
    have hgap_le : 1 - eDiag.supportFn v ≤ 2 * ofReal T C_d * Λd := by
      by_cases hvs : 1 + v.2 = 0
      · have hv_eq : v = (0, -1) := by ext <;> nlinarith [hv_unit, hvs]
        rw [hv_eq]
        have h1 : 1 - eDiag.supportFn (0, -1) = a4Edge eDiag (unitDisk T) := by
          rw [a4Edge_eq_supportFn, unitDisk_supportFn_of_unit (v := (0, -1)) (by norm_num)]
        have hbr_s' := dualQuartic_eq_poly_ultra T eDiag 0
        -- Direct: `eDiag.dualCoeff4 = (1 - eDiag.supportFn (0, -1)) * (1 + eDiag.supportFn (0, 1))`!
        have hcd4 : (1 / 2 : T.carrier) * (1 - eDiag.supportFn (0, -1)) ≤ eDiag.dualCoeff4 := by
          -- By `northNorm_dualCoeffs_bridge` on `eDiag ⊆ unitDisk`? Even simpler: `a4Edge r_lo r_hi ≤ (4/3) eDiag.dualCoeff4`
          -- and `eDiag = r_hi.northNorm r_lo`, wait: `eDiag.northNorm_dualCoeffs_bridge` already bounds `1 - eDiag.supportFn (0, -1)`!
          -- In fact, `eDiag.dualCoeff4 = (1 - (eDiag.cy - √eDiag.s22)) * (1 + (eDiag.cy + √eDiag.s22))`? Wait:
          -- `eDiag.supportFn (0, -1) = -eDiag.cy + √eDiag.s22`, `eDiag.dualCoeff4 = 1 - 2 (-eDiag.cy) + eDiag.cy² - eDiag.s22 = (1 + eDiag.cy)² - eDiag.s22`!
          -- Wait: `(1 + eDiag.cy)² - eDiag.s22 = (1 - (-eDiag.cy + √eDiag.s22)) * (1 + (-eDiag.cy + √eDiag.s22))` NO:
          -- `(1 + cy - √s22) * (1 + cy + √s22) = (1 - (-cy + √s22)) * (1 + cy + √s22) = (1 - eDiag.supportFn (0, -1)) * (1 + eDiag.supportFn (0, 1))`!
          have hid : eDiag.dualCoeff4 = (1 - eDiag.supportFn (0, -1)) * (1 + eDiag.supportFn (0, 1)) := by
            dsimp only [ShapeEllipseU.dualCoeff4, supportFn, halfWidth, quadForm]
            have hsq := sqrtU_sq T eDiag.s22_pos.le
            simp only [mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), mul_one, mul_neg, neg_zero, one_pow, neg_sq, add_zero, zero_add]
            nlinarith only [hsq]
          have htop_ge : (1 / 2 : T.carrier) ≤ 1 + eDiag.supportFn (0, 1) := by
            have hnd0 := (abs_le.mp (heDiag_nd (piU T / 2))).1
            have heq : eDiag.supportTheta (piU T / 2) = eDiag.supportFn (0, 1) := by
              rw [supportTheta, cosU_pi_div_two, sinU_pi_div_two]
            linarith
          have h1m_nn : 0 ≤ 1 - eDiag.supportFn (0, -1) := by
            have h := (subset_iff_supportFn_le T eDiag (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, -1)
            have hu1 : (unitDisk T).supportFn (0, -1) = 1 := unitDisk_supportFn_of_unit (v := (0, -1)) (by norm_num)
            linarith
          rw [hid]; nlinarith only [htop_ge, h1m_nn]
        nlinarith only [hcd4, hA4d_le]
      · set w := v.1 / (1 + v.2)
        have hv_ne : v ≠ (0, -1) := fun h => hvs (by rw [h]; norm_num)
        have hv_eq : v = uStereoU T w := (uStereoU_eq_of_ne_south hv_unit hv_ne).2.symm
        rw [hv_eq]
        have h1 := (hq_vs_gap eDiag heDiag_B heDiag_nd w).2
        have hpoly := dualQuartic_eq_poly_ultra T eDiag w
        have h0s := (isLittleO_lt_mul_of_pos hA0_o hqb_d.1 hΛ_pos (show (0 : ℝ) < C_d / 10 by positivity)).le
        have hCd10_nn : (0 : T.carrier) ≤ ofReal T (C_d / 10) := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)
        have h1s : |eDiag.dualCoeff1| ≤ ofReal T (C_d / 10) * Λd := by
          have h := (isLittleO_iff_forall hΛ_pos.ne').mp h1d_o (10 / C_d) (by positivity); rw [abs_of_pos hΛ_pos] at h
          have hm := mul_le_mul_of_nonneg_left h hCd10_nn
          have hc : ofReal T (C_d / 10) * ofReal T (10 / C_d) = 1 := by rw [← map_mul, show (C_d / 10) * (10 / C_d) = 1 by field_simp [hCd_pos.ne'], map_one]
          rw [show ofReal T (C_d / 10) * (ofReal T (10 / C_d) * |eDiag.dualCoeff1|) = (ofReal T (C_d / 10) * ofReal T (10 / C_d)) * |eDiag.dualCoeff1| by ring, hc, one_mul] at hm
          exact hm
        have h2s : |eDiag.dualCoeff2| ≤ ofReal T (C_d / 10) * Λd := by
          have h := (isLittleO_iff_forall hΛ_pos.ne').mp h2d_o (10 / C_d) (by positivity); rw [abs_of_pos hΛ_pos] at h
          have hm := mul_le_mul_of_nonneg_left h hCd10_nn
          have hc : ofReal T (C_d / 10) * ofReal T (10 / C_d) = 1 := by rw [← map_mul, show (C_d / 10) * (10 / C_d) = 1 by field_simp [hCd_pos.ne'], map_one]
          rw [show ofReal T (C_d / 10) * (ofReal T (10 / C_d) * |eDiag.dualCoeff2|) = (ofReal T (C_d / 10) * ofReal T (10 / C_d)) * |eDiag.dualCoeff2| by ring, hc, one_mul] at hm
          exact hm
        have h3s : |eDiag.dualCoeff3| ≤ ofReal T (C_d / 10) * Λd := by
          have h := (isLittleO_iff_forall hΛ_pos.ne').mp h3d_o (10 / C_d) (by positivity); rw [abs_of_pos hΛ_pos] at h
          have hm := mul_le_mul_of_nonneg_left h hCd10_nn
          have hc : ofReal T (C_d / 10) * ofReal T (10 / C_d) = 1 := by rw [← map_mul, show (C_d / 10) * (10 / C_d) = 1 by field_simp [hCd_pos.ne'], map_one]
          rw [show ofReal T (C_d / 10) * (ofReal T (10 / C_d) * |eDiag.dualCoeff3|) = (ofReal T (C_d / 10) * ofReal T (10 / C_d)) * |eDiag.dualCoeff3| by ring, hc, one_mul] at hm
          exact hm
        have hw_le : (1 : T.carrier) ≤ (1 + w ^ 2) ^ 2 ∧ |w| ≤ (1 + w ^ 2) ^ 2 ∧ w ^ 2 ≤ (1 + w ^ 2) ^ 2 ∧
            |w| ^ 3 ≤ (1 + w ^ 2) ^ 2 ∧ w ^ 4 ≤ (1 + w ^ 2) ^ 2 := by
          have hw2 : |w| ^ 2 = w ^ 2 := sq_abs w
          refine ⟨by nlinarith [sq_nonneg w], ?_, by nlinarith [sq_nonneg w], ?_, by nlinarith [sq_nonneg w]⟩
          · have h1 : 0 ≤ (|w| - 1) ^ 2 := sq_nonneg _; rw [sub_sq, hw2] at h1; nlinarith only [h1, sq_nonneg w]
          · have h1 : 0 ≤ (|w| - 1) ^ 2 * w ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
            have h3 : |w| ^ 3 = |w| * w ^ 2 := by rw [pow_succ, hw2, mul_comm]
            have h4 : (|w| - 1) ^ 2 * w ^ 2 = w ^ 4 - 2 * (|w| * w ^ 2) + w ^ 2 := by
              rw [sub_sq, hw2]; ring
            nlinarith only [h1, h3, h4, sq_nonneg w]
        have hq_le : eDiag.dualQuartic w ≤ 2 * ofReal T C_d * Λd * (1 + w ^ 2) ^ 2 := by
          rw [hpoly]
          have hCd_posT : 0 < ofReal T C_d := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hCd_pos
          have h10 : ofReal T (C_d / 10) = ofReal T C_d / 10 := by rw [map_div₀, map_ofNat]
          rw [h10] at h0s h1s h2s h3s
          have ht1 : eDiag.dualCoeff1 * w ≤ (ofReal T C_d / 10 * Λd) * (1 + w ^ 2) ^ 2 := by
            have := le_abs_self (eDiag.dualCoeff1 * w); rw [abs_mul] at this
            exact le_trans this (mul_le_mul h1s hw_le.2.1 (abs_nonneg w) (by positivity))
          have ht2 : eDiag.dualCoeff2 * w ^ 2 ≤ (ofReal T C_d / 10 * Λd) * (1 + w ^ 2) ^ 2 := by
            have := le_abs_self (eDiag.dualCoeff2 * w ^ 2); rw [abs_mul, abs_of_nonneg (sq_nonneg w)] at this
            exact le_trans this (mul_le_mul h2s hw_le.2.2.1 (sq_nonneg w) (by positivity))
          have ht3 : eDiag.dualCoeff3 * w ^ 3 ≤ (ofReal T C_d / 10 * Λd) * (1 + w ^ 2) ^ 2 := by
            have := le_abs_self (eDiag.dualCoeff3 * w ^ 3); rw [abs_mul, abs_pow] at this
            exact le_trans this (mul_le_mul h3s hw_le.2.2.2.1 (pow_nonneg (abs_nonneg w) 3) (by positivity))
          have ht4 : eDiag.dualCoeff4 * w ^ 4 ≤ (ofReal T C_d * Λd) * (1 + w ^ 2) ^ 2 :=
            mul_le_mul hA4d_le hw_le.2.2.2.2 (by positivity) (by positivity)
          have ht0 : eDiag.dualCoeff0 ≤ (ofReal T C_d / 10 * Λd) * (1 + w ^ 2) ^ 2 :=
            le_trans h0s (le_mul_of_one_le_right (by positivity) hw_le.1)
          linarith only [ht0, ht1, ht2, ht3, ht4,
            show (0 : T.carrier) ≤ ofReal T C_d * Λd * (1 + w ^ 2) ^ 2 by positivity,
            show (ofReal T C_d / 10 * Λd) * (1 + w ^ 2) ^ 2 = (1 / 10 : T.carrier) * (ofReal T C_d * Λd * (1 + w ^ 2) ^ 2) by ring]
        have hpos : (0 : T.carrier) < (1 + w ^ 2) ^ 2 := by positivity
        exact le_trans h1 ((div_le_iff₀ hpos).mpr hq_le)
    have hCd_posT : 0 < ofReal T C_d := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hCd_pos
    have h1m_nn : 0 ≤ 1 - eDiag.supportFn v := by
      have h := (subset_iff_supportFn_le T eDiag (unitDisk T)).mp (by rwa [unitDisk_toSet]) v
      have hu1 : (unitDisk T).supportFn v = 1 := unitDisk_supportFn_of_unit hv_unit
      linarith
    nlinarith only [hgap_le, hr_hi, h1m_nn, hCd_posT, hΛ_pos]
  have hSub_rough : |eSub.dualCoeff1| ≤ 1000 * ofReal T C_d * Λd ∧
      |eSub.dualCoeff2| ≤ 1000 * ofReal T C_d * Λd ∧
      |eSub.dualCoeff3| ≤ 1000 * ofReal T C_d * Λd := by
    have hΔ_sub : supportMaxDiff r₁ r₂ ≤ 4 * ofReal T C_d * Λd := by
      obtain ⟨θm, hθm⟩ := exists_eq_supportMaxDiff r₁ r₂
      rw [← hθm]
      have h1 := (subset_iff_supportTheta_le T r_lo r₁).mp ((rotate_subset_iff _ _ _).mpr hlo1) θm
      have h2 := (subset_iff_supportTheta_le T r₂ r_hi).mp ((rotate_subset_iff _ _ _).mpr h2hi) θm
      have h3 := le_supportMaxDiff r_lo r_hi θm
      linarith only [h1, h2, h3, hΔ_diag_le]
    have hd2_s := (nearDisk_deriv4_le_scale r₁ r₂ sTilde hsT0 (by linarith) hr12 hr2_B hnd_r1 hnd_r2 (piU T / 2)).1
    have ha2_s : |a2Edge r₁ r₂| ≤ 30 * ofReal T C_d * Λd := by
      have heq : r₂.supportDeriv2 (piU T / 2) - r₁.supportDeriv2 (piU T / 2) = 2 * a2Edge r₁ r₂ := by
        unfold a2Edge npDiff2; simp only [add_zero]; ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2)] at hd2_s
      linarith only [hd2_s, hΔ_sub]
    have hCd_posT : 0 < ofReal T C_d := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hCd_pos
    set M := ofReal T C_d * Λd
    have hM_pos : 0 < M := mul_pos hCd_posT hΛ_pos
    have ha2_s' : |a2Edge r₁ r₂| ≤ 30 * M := by
      linarith only [ha2_s, show 30 * ofReal T C_d * Λd = 30 * M by dsimp only [M]; ring]
    have hA2_s : |eSub.dualCoeff2| ≤ 1000 * M := by
      have ha0_le : a0Edge r₁ r₂ ≤ M := (isLittleO_lt_mul_of_pos ha0_s_o ha0_s_nn hΛ_pos hCd_pos).le
      have ha4_le : a4Edge r₁ r₂ ≤ 4 * M := by
        have h1 : a4Edge r₁ r₂ ≤ supportMaxDiff r₁ r₂ := by rw [a4Edge_eq_supportFn]; exact le_supportMaxDiff_unit r₁ r₂ (u := (0, -1)) (by norm_num)
        linarith only [h1, hΔ_sub, show 4 * ofReal T C_d * Λd = 4 * M by dsimp only [M]; ring]
      have hsq_le : sqrtU T (a0Edge r₁ r₂ * (max 0 (a2Edge r₁ r₂) + sqrtU T (a0Edge r₁ r₂ * a4Edge r₁ r₂))) ≤ 10 * M := by
        have ha4_nn : 0 ≤ a4Edge r₁ r₂ := by rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hr12 (0, -1)]
        have hs1 : sqrtU T (a0Edge r₁ r₂ * a4Edge r₁ r₂) ≤ 2 * M := by
          have hsq := sqrtU_sq T (mul_nonneg ha0_s_nn ha4_nn)
          have hm := mul_le_mul ha0_le ha4_le ha4_nn hM_pos.le
          nlinarith only [hm, hsq, sqrtU_nonneg T (a0Edge r₁ r₂ * a4Edge r₁ r₂), hM_pos]
        have hm : max 0 (a2Edge r₁ r₂) ≤ 30 * M := max_le (by positivity) (abs_le.mp ha2_s').2
        have hsq := sqrtU_sq T (mul_nonneg ha0_s_nn (add_nonneg (le_max_left 0 (a2Edge r₁ r₂)) (sqrtU_nonneg T (a0Edge r₁ r₂ * a4Edge r₁ r₂))))
        have hprod : a0Edge r₁ r₂ * (max 0 (a2Edge r₁ r₂) + sqrtU T (a0Edge r₁ r₂ * a4Edge r₁ r₂)) ≤ M * (32 * M) :=
          mul_le_mul ha0_le (by linarith only [hm, hs1]) (add_nonneg (le_max_left _ _) (sqrtU_nonneg _ _)) hM_pos.le
        nlinarith only [hprod, hsq, sqrtU_nonneg T (a0Edge r₁ r₂ * (max 0 (a2Edge r₁ r₂) + sqrtU T (a0Edge r₁ r₂ * a4Edge r₁ r₂))), hM_pos]
      have htri := abs_sub_abs_le_abs_sub eSub.dualCoeff2 (8 * a2Edge r₁ r₂)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 8)] at htri
      have hst_a2 : sTilde * |a2Edge r₁ r₂| ≤ (1 / 100000 : T.carrier) * (30 * M) :=
        mul_le_mul hsT_small ha2_s' (abs_nonneg _) (by norm_num)
      have hst_a0 : sTilde * a0Edge r₁ r₂ ≤ (1 / 100000 : T.carrier) * M :=
        mul_le_mul hsT_small ha0_le ha0_s_nn (by norm_num)
      have hst_sq : sTilde * sqrtU T (a0Edge r₁ r₂ * (max 0 (a2Edge r₁ r₂) + sqrtU T (a0Edge r₁ r₂ * a4Edge r₁ r₂))) ≤ (1 / 100000 : T.carrier) * (10 * M) :=
        mul_le_mul hsT_small hsq_le (sqrtU_nonneg _ _) (by norm_num)
      have hbr2 := hbr_s.2.2.2.2.2.2.1
      nlinarith only [htri, hbr2, ha0_le, ha2_s', hsq_le, hst_a2, hst_a0, hst_sq, hsT0, hsT_small, hM_pos]
    have hA0_le : eSub.dualCoeff0 ≤ M := (isLittleO_lt_mul_of_pos hA0s_o hqb_s.1 hΛ_pos hCd_pos).le
    have hA4_le' : eSub.dualCoeff4 ≤ 4 * M := by
      have h1 : eSub.dualCoeff4 ≤ 4 * ofReal T C_d * Λd := by simpa only [map_mul, map_ofNat] using hA4s_le
      linarith only [h1, show 4 * ofReal T C_d * Λd = 4 * M by dsimp only [M]; ring]
    have hsq04 : sqrtU T (eSub.dualCoeff0 * eSub.dualCoeff4) ≤ 2 * M := by
      have hsq := sqrtU_sq T (mul_nonneg hqb_s.1 hqb_s.2.1)
      have hm := mul_le_mul hA0_le hA4_le' hqb_s.2.1 hM_pos.le
      nlinarith only [hm, hsq, sqrtU_nonneg T (eSub.dualCoeff0 * eSub.dualCoeff4), hM_pos]
    set Γs := max 0 eSub.dualCoeff2 + 2 * sqrtU T (eSub.dualCoeff0 * eSub.dualCoeff4)
    have hinner : Γs ≤ 1004 * M := by
      have hmax : max 0 eSub.dualCoeff2 ≤ 1000 * M := max_le (by positivity) (abs_le.mp hA2_s).2
      dsimp only [Γs]; linarith only [hmax, hsq04]
    have hnn : 0 ≤ Γs := add_nonneg (le_max_left _ _) (mul_nonneg (by norm_num) (sqrtU_nonneg _ _))
    have h1_bd : |eSub.dualCoeff1| ≤ 1000 * M := by
      have hsq := sqrtU_sq T (mul_nonneg hqb_s.1 hnn)
      have hm := mul_le_mul hA0_le hinner hnn hM_pos.le
      have hs : sqrtU T (eSub.dualCoeff0 * Γs) ≤ 32 * M := by
        nlinarith only [hm, hsq, sqrtU_nonneg T (eSub.dualCoeff0 * Γs), hM_pos]
      linarith only [hqb_s.2.2.2.1, hs, hM_pos]
    have h3_bd : |eSub.dualCoeff3| ≤ 1000 * M := by
      have hsq := sqrtU_sq T (mul_nonneg hqb_s.2.1 hnn)
      have hm := mul_le_mul hA4_le' hinner hnn (by positivity)
      have hs : sqrtU T (eSub.dualCoeff4 * Γs) ≤ 64 * M := by
        nlinarith only [hm, hsq, sqrtU_nonneg T (eSub.dualCoeff4 * Γs), hM_pos]
      linarith only [hqb_s.2.2.2.2, hs, hM_pos]
    have hM_eq : 1000 * M = 1000 * ofReal T C_d * Λd := by dsimp only [M]; ring
    exact ⟨by linarith only [h1_bd, hM_eq], by linarith only [hA2_s, hM_eq], by linarith only [h3_bd, hM_eq]⟩
  -- Step 1C: Upgrade `max 0 eSub.dualCoeff2 ≪ Λd` by evaluating `eSub.dualQuartic` at `±t`!
  have hM2s_o : IsLittleO (max 0 eSub.dualCoeff2) Λd := by
    rw [isLittleO_pos_iff (le_max_left _ _) hΛ_pos]; intro C hC
    -- Choose standard `t ∈ (0, 1/4)` with `500 * C_d * t² ≤ 1 / C`!
    set t : ℝ := min (1 / 4) (1 / Real.sqrt (1000 * C * C_d + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_le : t ≤ 1 / 4 := min_le_left _ _
    have ht2_le : 500 * C_d * t ^ 2 ≤ 1 / C := by
      have h1 : t ≤ 1 / Real.sqrt (1000 * C * C_d + 1) := min_le_right _ _
      have h2 : t ^ 2 ≤ 1 / (1000 * C * C_d + 1) := by
        have hs := pow_le_pow_left₀ ht_pos.le h1 2
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity)] at hs; exact hs
      have h3 : 500 * C_d * t ^ 2 ≤ 500 * C_d / (1000 * C * C_d + 1) := by
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 500 * C_d)
        rwa [mul_one_div] at this
      have h4 : 500 * C_d / (1000 * C * C_d + 1) ≤ 1 / C := by
        rw [div_le_div_iff₀ (by positivity) hC]; nlinarith
      linarith
    obtain ⟨tp_s, htp_s, hlo_ps, _⟩ := htr_real r₁ r₂ hr12 hr2_B hnd_r1 hnd_r2 t
    obtain ⟨tm_s, htm_s, hlo_ms, _⟩ := htr_real r₁ r₂ hr12 hr2_B hnd_r1 hnd_r2 (-t)
    obtain ⟨tp_d, htp_d, _, hhi_pd⟩ := htr_real r_lo r_hi hr_lo_hi hr_hi_B hnd_rlo hnd_rhi t
    obtain ⟨tm_d, htm_d, _, hhi_md⟩ := htr_real r_lo r_hi hr_lo_hi hr_hi_B hnd_rlo hnd_rhi (-t)
    have hsub_le_d : ∀ u : T.carrier × T.carrier,
        r₂.supportFn u - r₁.supportFn u ≤ r_hi.supportFn u - r_lo.supportFn u := fun u => by
      dsimp only [r₁, r₂, r_lo, r_hi]
      have h1 := (subset_iff_supportFn_le T _ _).mp ((rotate_subset_iff t_lo t₁ (ofReal T θ0)).mpr hlo1) u
      have h2 := (subset_iff_supportFn_le T _ _).mp ((rotate_subset_iff t₂ t_hi (ofReal T θ0)).mpr h2hi) u
      linarith only [h1, h2]
    have hCd_posT : 0 < ofReal T C_d := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hCd_pos
    have ht_posT : 0 < ofReal T t := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T ht_pos
    -- Upper bound `eDiag.dualQuartic tp_d + eDiag.dualQuartic tm_d ≤ 6 * C_d * t⁴ * Λd`
    have hdiag_ub : ∀ w' : T.carrier, IsInfinitesimal (w' - ofReal T t) ∨ IsInfinitesimal (w' - ofReal T (-t)) →
        eDiag.dualQuartic w' ≤ 4 * ofReal T C_d * ofReal T t ^ 4 * Λd := by
      intro w' hw'
      have haw' : |w'| ≤ (5 / 4 : T.carrier) * ofReal T t := by
        rcases hw' with h | h
        · have hlt := (isInfinitesimal_iff_lt.mp h) (t / 4) (by positivity)
          rw [map_div₀, map_ofNat] at hlt
          have htri := abs_sub_abs_le_abs_sub w' (ofReal T t); rw [abs_of_pos ht_posT] at htri
          linarith only [hlt, htri]
        · have hlt := (isInfinitesimal_iff_lt.mp h) (t / 4) (by positivity)
          rw [map_div₀, map_ofNat, map_neg] at hlt
          have htri := abs_sub_abs_le_abs_sub w' (ofReal T (-t))
          rw [map_neg, abs_neg, abs_of_pos ht_posT] at htri
          linarith only [hlt, htri]
      have haw'_le1 : |w'| ≤ 1 := by
        have ht1 : ofReal T t ≤ (1 / 4 : T.carrier) := by
          have := (ofReal_le_iff T).mpr ht_le; rwa [map_div₀, map_one, map_ofNat] at this
        linarith only [haw', ht1]
      have hw4 : w' ^ 4 ≤ 3 * ofReal T t ^ 4 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg w') haw' 4
        rw [mul_pow, show |w'| ^ 4 = w' ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]] at h1
        have : ((5 / 4 : T.carrier)) ^ 4 ≤ 3 := by norm_num
        nlinarith only [h1, this, pow_nonneg ht_posT.le 4]
      set η := C_d * t ^ 4 / 10
      have hη : 0 < η := by positivity
      have hη_nn : 0 ≤ ofReal T η := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hη.le
      have h0 := (isLittleO_lt_mul_of_pos hA0_o hqb_d.1 hΛ_pos hη).le
      have h1 : |eDiag.dualCoeff1| ≤ ofReal T η * Λd := by
        have h := (isLittleO_iff_forall hΛ_pos.ne').mp h1d_o (1 / η) (by positivity); rw [abs_of_pos hΛ_pos] at h
        have hm := mul_le_mul_of_nonneg_left h hη_nn
        have hc : ofReal T η * ofReal T (1 / η) = 1 := by rw [← map_mul, show η * (1 / η) = 1 by field_simp [hη.ne'], map_one]
        rw [show ofReal T η * (ofReal T (1 / η) * |eDiag.dualCoeff1|) = (ofReal T η * ofReal T (1 / η)) * |eDiag.dualCoeff1| by ring, hc, one_mul] at hm
        exact hm
      have h2 : |eDiag.dualCoeff2| ≤ ofReal T η * Λd := by
        have h := (isLittleO_iff_forall hΛ_pos.ne').mp h2d_o (1 / η) (by positivity); rw [abs_of_pos hΛ_pos] at h
        have hm := mul_le_mul_of_nonneg_left h hη_nn
        have hc : ofReal T η * ofReal T (1 / η) = 1 := by rw [← map_mul, show η * (1 / η) = 1 by field_simp [hη.ne'], map_one]
        rw [show ofReal T η * (ofReal T (1 / η) * |eDiag.dualCoeff2|) = (ofReal T η * ofReal T (1 / η)) * |eDiag.dualCoeff2| by ring, hc, one_mul] at hm
        exact hm
      have h3 : |eDiag.dualCoeff3| ≤ ofReal T η * Λd := by
        have h := (isLittleO_iff_forall hΛ_pos.ne').mp h3d_o (1 / η) (by positivity); rw [abs_of_pos hΛ_pos] at h
        have hm := mul_le_mul_of_nonneg_left h hη_nn
        have hc : ofReal T η * ofReal T (1 / η) = 1 := by rw [← map_mul, show η * (1 / η) = 1 by field_simp [hη.ne'], map_one]
        rw [show ofReal T η * (ofReal T (1 / η) * |eDiag.dualCoeff3|) = (ofReal T η * ofReal T (1 / η)) * |eDiag.dualCoeff3| by ring, hc, one_mul] at hm
        exact hm
      have hη_eq : ofReal T η = ofReal T C_d * ofReal T t ^ 4 / 10 := by
        dsimp only [η]; rw [map_div₀, map_mul, map_pow, map_ofNat]
      rw [dualQuartic_eq_poly_ultra]
      rw [hη_eq] at h0 h1 h2 h3
      have ht1 : eDiag.dualCoeff1 * w' ≤ ofReal T C_d * ofReal T t ^ 4 / 10 * Λd := by
        have := le_abs_self (eDiag.dualCoeff1 * w'); rw [abs_mul] at this
        exact le_trans this (le_trans (mul_le_mul h1 haw'_le1 (abs_nonneg w') (by positivity)) (by linarith))
      have ht2 : eDiag.dualCoeff2 * w' ^ 2 ≤ ofReal T C_d * ofReal T t ^ 4 / 10 * Λd := by
        have := le_abs_self (eDiag.dualCoeff2 * w' ^ 2); rw [abs_mul, abs_of_nonneg (sq_nonneg w')] at this
        have hsq : w' ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [haw'_le1, abs_nonneg w']
        exact le_trans this (le_trans (mul_le_mul h2 hsq (sq_nonneg w') (by positivity)) (by linarith))
      have ht3 : eDiag.dualCoeff3 * w' ^ 3 ≤ ofReal T C_d * ofReal T t ^ 4 / 10 * Λd := by
        have := le_abs_self (eDiag.dualCoeff3 * w' ^ 3); rw [abs_mul, abs_pow] at this
        have hc : |w'| ^ 3 ≤ 1 := by nlinarith only [haw'_le1, abs_nonneg w', sq_nonneg |w'|]
        exact le_trans this (le_trans (mul_le_mul h3 hc (pow_nonneg (abs_nonneg w') 3) (by positivity)) (by linarith))
      have ht4 : eDiag.dualCoeff4 * w' ^ 4 ≤ 3 * ofReal T C_d * ofReal T t ^ 4 * Λd := by
        have hm := mul_le_mul hA4d_le hw4 (by positivity) (by positivity)
        linarith only [hm, show ofReal T C_d * Λd * (3 * ofReal T t ^ 4) = 3 * ofReal T C_d * ofReal T t ^ 4 * Λd by ring]
      linarith only [h0, ht1, ht2, ht3, ht4,
        show (0 : T.carrier) ≤ ofReal T C_d * ofReal T t ^ 4 * Λd by positivity,
        show ofReal T C_d * ofReal T t ^ 4 / 10 * Λd = (1 / 10 : T.carrier) * (ofReal T C_d * ofReal T t ^ 4 * Λd) by ring,
        show 3 * ofReal T C_d * ofReal T t ^ 4 * Λd = 3 * (ofReal T C_d * ofReal T t ^ 4 * Λd) by ring,
        show 4 * ofReal T C_d * ofReal T t ^ 4 * Λd = 4 * (ofReal T C_d * ofReal T t ^ 4 * Λd) by ring]
    have hsum_ub : eSub.dualQuartic tp_s + eSub.dualQuartic tm_s ≤ 160 * ofReal T C_d * ofReal T t ^ 4 * Λd := by
      have hden_s : ∀ w' : T.carrier, IsInfinitesimal (w' - ofReal T t) ∨ IsInfinitesimal (w' - ofReal T (-t)) →
          (1 + w' ^ 2) ^ 2 ≤ 2 := by
        intro w' hw'
        have hlt : |w'| ≤ (1 / 2 : T.carrier) := by
          have ht4 : ofReal T t ≤ (1 / 4 : T.carrier) := by have := (ofReal_le_iff T).mpr ht_le; rwa [map_div₀, map_one, map_ofNat] at this
          rcases hw' with h | h
          · have h1 := (isInfinitesimal_iff_lt.mp h) (1 / 4) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h1
            have htri := abs_sub_abs_le_abs_sub w' (ofReal T t); rw [abs_of_pos ht_posT] at htri; linarith only [h1, htri, ht4]
          · have h1 := (isInfinitesimal_iff_lt.mp h) (1 / 4) (by norm_num); rw [map_div₀, map_one, map_ofNat, map_neg] at h1
            have htri := abs_sub_abs_le_abs_sub w' (ofReal T (-t)); rw [map_neg, abs_neg, abs_of_pos ht_posT] at htri; linarith only [h1, htri, ht4]
        have hsq : w' ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith only [hlt, abs_nonneg w']
        nlinarith only [hsq]
      have h1p : eSub.dualQuartic tp_s ≤ 16 * eDiag.dualQuartic tp_d := by
        have h1 := le_trans hlo_ps (le_trans (hsub_le_d _) hhi_pd)
        have hdp_ge : (1 : T.carrier) ≤ (1 + tp_d ^ 2) ^ 2 := by nlinarith [sq_nonneg tp_d]
        have hq_nn := (dualQuartic_part1_ultra T eDiag heDiag_B tp_d).2.1
        have hdiv_d : eDiag.dualQuartic tp_d / (1 + tp_d ^ 2) ^ 2 ≤ eDiag.dualQuartic tp_d := by
          rw [div_le_iff₀ (by positivity)]; nlinarith only [hdp_ge, hq_nn]
        have hsp_le := hden_s tp_s (Or.inl htp_s)
        have hq_s_nn := (dualQuartic_part1_ultra T eSub heSub_B tp_s).2.1
        have hdiv_s : eSub.dualQuartic tp_s / 8 ≤ (1 / 4 : T.carrier) * (eSub.dualQuartic tp_s / (1 + tp_s ^ 2) ^ 2) := by
          have hpos_d : (0 : T.carrier) < (1 + tp_s ^ 2) ^ 2 := by positivity
          rw [show (1 / 4 : T.carrier) * (eSub.dualQuartic tp_s / (1 + tp_s ^ 2) ^ 2) =
            eSub.dualQuartic tp_s / (4 * (1 + tp_s ^ 2) ^ 2) by field_simp [hpos_d.ne']]
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith only [hsp_le, hq_s_nn]
        linarith only [h1, hdiv_d, hdiv_s]
      have h1m : eSub.dualQuartic tm_s ≤ 16 * eDiag.dualQuartic tm_d := by
        have h1 := le_trans hlo_ms (le_trans (hsub_le_d _) hhi_md)
        have hdm_ge : (1 : T.carrier) ≤ (1 + tm_d ^ 2) ^ 2 := by nlinarith [sq_nonneg tm_d]
        have hq_nn := (dualQuartic_part1_ultra T eDiag heDiag_B tm_d).2.1
        have hdiv_d : eDiag.dualQuartic tm_d / (1 + tm_d ^ 2) ^ 2 ≤ eDiag.dualQuartic tm_d := by
          rw [div_le_iff₀ (by positivity)]; nlinarith only [hdm_ge, hq_nn]
        have hsm_le := hden_s tm_s (Or.inr htm_s)
        have hq_s_nn := (dualQuartic_part1_ultra T eSub heSub_B tm_s).2.1
        have hdiv_s : eSub.dualQuartic tm_s / 8 ≤ (1 / 4 : T.carrier) * (eSub.dualQuartic tm_s / (1 + tm_s ^ 2) ^ 2) := by
          have hpos_d : (0 : T.carrier) < (1 + tm_s ^ 2) ^ 2 := by positivity
          rw [show (1 / 4 : T.carrier) * (eSub.dualQuartic tm_s / (1 + tm_s ^ 2) ^ 2) =
            eSub.dualQuartic tm_s / (4 * (1 + tm_s ^ 2) ^ 2) by field_simp [hpos_d.ne']]
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith only [hsm_le, hq_s_nn]
        linarith only [h1, hdiv_d, hdiv_s]
      linarith only [h1p, h1m, hdiag_ub tp_d (Or.inl htp_d), hdiag_ub tm_d (Or.inr htm_d),
        show (0 : T.carrier) ≤ ofReal T C_d * ofReal T t ^ 4 * Λd by positivity]
    -- Lower bound `eSub.dualQuartic tp_s + eSub.dualQuartic tm_s ≥ eSub.dualCoeff2 * t² - 10 * C_d * t⁴ * Λd` (when `eSub.dualCoeff2 ≥ 0`)!
    have hA2_ub : max 0 eSub.dualCoeff2 ≤ 500 * ofReal T C_d * ofReal T t ^ 2 * Λd := by
      refine max_le (by positivity) ?_
      by_cases hneg : eSub.dualCoeff2 ≤ 0
      · exact le_trans hneg (by positivity)
      push Not at hneg
      have hsum_inf : IsInfinitesimal (tp_s + tm_s) := by
        have hid : tp_s + tm_s = (tp_s - ofReal T t) + (tm_s - ofReal T (-t)) := by rw [map_neg]; ring
        rw [hid]; exact htp_s.add htm_s
      have hcube_inf : IsInfinitesimal (tp_s ^ 3 + tm_s ^ 3) := by
        have hid : tp_s ^ 3 + tm_s ^ 3 = (tp_s + tm_s) * (tp_s ^ 2 - tp_s * tm_s + tm_s ^ 2) := by ring
        rw [hid]
        have hfp : IsFinite tp_s := by
          have : tp_s = (tp_s - ofReal T t) + ofReal T t := by ring
          rw [this]; exact htp_s.isFinite.add (isFinite_ofReal T t)
        have hfm : IsFinite tm_s := by
          have : tm_s = (tm_s - ofReal T (-t)) + ofReal T (-t) := by ring
          rw [this]; exact htm_s.isFinite.add (isFinite_ofReal T (-t))
        rw [sq, sq]
        exact hsum_inf.mul_finite (((hfp.mul hfp).sub (hfp.mul hfm)).add (hfm.mul hfm))
      have hsq_ge : ofReal T t ^ 2 ≤ tp_s ^ 2 + tm_s ^ 2 := by
        have h1 := (isInfinitesimal_iff_lt.mp htp_s) (t / 4) (by positivity); rw [map_div₀, map_ofNat] at h1
        have htp_ge : (3 / 4 : T.carrier) * ofReal T t ≤ tp_s := by linarith only [(abs_lt.mp h1).1]
        have hsq := pow_le_pow_left₀ (by positivity) htp_ge 2
        have h2 := (isInfinitesimal_iff_lt.mp htm_s) (t / 4) (by positivity); rw [map_div₀, map_ofNat, map_neg] at h2
        have htm_le : tm_s ≤ -(3 / 4 : T.carrier) * ofReal T t := by linarith only [(abs_lt.mp h2).2]
        have hsq2 : ((3 / 4 : T.carrier) * ofReal T t) ^ 2 ≤ tm_s ^ 2 := by nlinarith only [htm_le, ht_posT]
        nlinarith only [hsq, hsq2, sq_nonneg (ofReal T t)]
      have hodd1 : |eSub.dualCoeff1 * (tp_s + tm_s)| ≤ 10 * ofReal T C_d * ofReal T t ^ 4 * Λd := by
        have h := (isInfinitesimal_iff_lt.mp hsum_inf) (t ^ 4 / 100) (by positivity)
        rw [map_div₀, map_pow, map_ofNat] at h
        rw [abs_mul]; exact le_trans (mul_le_mul hSub_rough.1 h.le (abs_nonneg _) (by positivity)) (by
          have : 1000 * ofReal T C_d * Λd * (ofReal T t ^ 4 / 100) = 10 * ofReal T C_d * ofReal T t ^ 4 * Λd := by ring
          linarith only [this])
      have hodd3 : |eSub.dualCoeff3 * (tp_s ^ 3 + tm_s ^ 3)| ≤ 10 * ofReal T C_d * ofReal T t ^ 4 * Λd := by
        have h := (isInfinitesimal_iff_lt.mp hcube_inf) (t ^ 4 / 100) (by positivity)
        rw [map_div₀, map_pow, map_ofNat] at h
        rw [abs_mul]; exact le_trans (mul_le_mul hSub_rough.2.2 h.le (abs_nonneg _) (by positivity)) (by
          have : 1000 * ofReal T C_d * Λd * (ofReal T t ^ 4 / 100) = 10 * ofReal T C_d * ofReal T t ^ 4 * Λd := by ring
          linarith only [this])
      have hp1 := dualQuartic_eq_poly_ultra T eSub tp_s
      have hp2 := dualQuartic_eq_poly_ultra T eSub tm_s
      have hlow : eSub.dualCoeff2 * ofReal T t ^ 2 - 20 * ofReal T C_d * ofReal T t ^ 4 * Λd ≤
          eSub.dualQuartic tp_s + eSub.dualQuartic tm_s := by
        rw [hp1, hp2]
        have h0nn : 0 ≤ eSub.dualCoeff0 := hqb_s.1
        have h4nn : 0 ≤ eSub.dualCoeff4 * (tp_s ^ 4 + tm_s ^ 4) := mul_nonneg hqb_s.2.1 (by positivity)
        have h2ge : eSub.dualCoeff2 * ofReal T t ^ 2 ≤ eSub.dualCoeff2 * (tp_s ^ 2 + tm_s ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_ge hneg.le
        have ho1 := (abs_le.mp hodd1).1; have ho3 := (abs_le.mp hodd3).1
        linarith only [h0nn, h4nn, h2ge, ho1, ho3,
          show eSub.dualCoeff1 * tp_s + eSub.dualCoeff1 * tm_s = eSub.dualCoeff1 * (tp_s + tm_s) by ring,
          show eSub.dualCoeff2 * tp_s ^ 2 + eSub.dualCoeff2 * tm_s ^ 2 = eSub.dualCoeff2 * (tp_s ^ 2 + tm_s ^ 2) by ring,
          show eSub.dualCoeff3 * tp_s ^ 3 + eSub.dualCoeff3 * tm_s ^ 3 = eSub.dualCoeff3 * (tp_s ^ 3 + tm_s ^ 3) by ring,
          show eSub.dualCoeff4 * tp_s ^ 4 + eSub.dualCoeff4 * tm_s ^ 4 = eSub.dualCoeff4 * (tp_s ^ 4 + tm_s ^ 4) by ring]
      have hcomb : eSub.dualCoeff2 * ofReal T t ^ 2 ≤ (500 * ofReal T C_d * ofReal T t ^ 2 * Λd) * ofReal T t ^ 2 := by
        have h1 : eSub.dualCoeff2 * ofReal T t ^ 2 ≤ 180 * ofReal T C_d * ofReal T t ^ 4 * Λd := by linarith only [hlow, hsum_ub]
        linarith only [h1,
          show (0 : T.carrier) ≤ ofReal T C_d * ofReal T t ^ 4 * Λd by positivity,
          show 180 * ofReal T C_d * ofReal T t ^ 4 * Λd = 180 * (ofReal T C_d * ofReal T t ^ 4 * Λd) by ring,
          show (500 * ofReal T C_d * ofReal T t ^ 2 * Λd) * ofReal T t ^ 2 = 500 * (ofReal T C_d * ofReal T t ^ 4 * Λd) by ring]
      exact le_of_mul_le_mul_right hcomb (pow_pos ht_posT 2)
    have hmul := mul_le_mul_of_nonneg_left hA2_ub (show 0 ≤ ofReal T C by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hC.le)
    have hT_le : ofReal T C * (500 * ofReal T C_d * ofReal T t ^ 2) ≤ 1 := by
      have hR : C * (500 * C_d * t ^ 2) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left ht2_le hC.le
        rwa [mul_one_div_cancel hC.ne'] at this
      have hT := (ofReal_le_iff T).mpr hR
      simpa only [map_mul, map_pow, map_ofNat, map_one] using hT
    nlinarith only [hmul, hT_le, hΛ_pos]
  -- Step 1D: Now `eSub` has `A0, |A1|, |A2|, |A3| ≪ Λd`, and evaluating at `u_S` gives `eSub.dualCoeff4 ≥ c0 * Λd`!
  obtain ⟨h1s_o, h2s_o, h3s_o⟩ := hcoeff_small eSub Λd (4 * C_d) heSub_B hΛ_pos (by positivity) hA0s_o hM2s_o hA4s_le
  set c0 : ℝ := (1 + wS ^ 2) ^ 2 / (64 * wS ^ 4)
  have hc0_pos : 0 < c0 := by positivity
  have hA4s_ge : ofReal T c0 * Λd ≤ eSub.dualCoeff4 := by
    obtain ⟨wS', hwS'_inf, _, hhi_S⟩ := htr_real r₁ r₂ hr12 hr2_B hnd_r1 hnd_r2 wS
    have hfS : (1 / 4 : T.carrier) * Λd ≤ r₂.supportFn (uStereoU T (ofReal T wS)) - r₁.supportFn (uStereoU T (ofReal T wS)) := by
      dsimp only [r₁, r₂]; rw [hrot_south, hrot_south]; exact hsub_south
    have hq_ge : (1 / 8 : T.carrier) * (1 + wS' ^ 2) ^ 2 * Λd ≤ eSub.dualQuartic wS' := by
      have h1 := le_trans hfS hhi_S
      have hpos : (0 : T.carrier) < (1 + wS' ^ 2) ^ 2 := by positivity
      rw [mul_div_assoc', le_div_iff₀ hpos] at h1; linarith only [h1]
    have hwS'_bd : (1 / 2 : T.carrier) * ofReal T |wS| ≤ |wS'| ∧ |wS'| ≤ (5 / 4 : T.carrier) * ofReal T |wS| := by
      have h := (isInfinitesimal_iff_lt.mp hwS'_inf) (|wS| / 4) (by positivity)
      have h4_eq : ofReal T (|wS| / 4) = ofReal T |wS| / 4 := by rw [map_div₀, map_ofNat]
      rw [h4_eq] at h
      have h1 := abs_sub_abs_le_abs_sub (ofReal T wS) wS'; rw [abs_sub_comm, ← ofReal_abs] at h1
      have h2 := abs_sub_abs_le_abs_sub wS' (ofReal T wS); rw [← ofReal_abs] at h2
      constructor <;> linarith only [h, h1, h2]
    have hden_ge : (1 / 4 : T.carrier) * ofReal T ((1 + wS ^ 2) ^ 2) ≤ (1 + wS' ^ 2) ^ 2 := by
      have hwS'_34 : (3 / 4 : T.carrier) * ofReal T |wS| ≤ |wS'| := by
        have h := (isInfinitesimal_iff_lt.mp hwS'_inf) (|wS| / 4) (by positivity)
        have h4_eq : ofReal T (|wS| / 4) = ofReal T |wS| / 4 := by rw [map_div₀, map_ofNat]
        rw [h4_eq] at h
        have h1 := abs_sub_abs_le_abs_sub (ofReal T wS) wS'; rw [abs_sub_comm, ← ofReal_abs] at h1; linarith only [h, h1]
      have hsq' : (1 / 2 : T.carrier) * ofReal T (wS ^ 2) ≤ wS' ^ 2 := by
        have hnn : (0 : T.carrier) ≤ (3 / 4 : T.carrier) * ofReal T |wS| :=
          mul_nonneg (by norm_num) (by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (abs_nonneg wS))
        have h1 := pow_le_pow_left₀ hnn hwS'_34 2
        rw [mul_pow, ← map_pow, sq_abs, sq_abs] at h1
        have hw2_nn : 0 ≤ ofReal T (wS ^ 2) := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (sq_nonneg wS)
        nlinarith only [h1, hw2_nn]
      have h1' : (1 / 2 : T.carrier) * ofReal T (1 + wS ^ 2) ≤ 1 + wS' ^ 2 := by rw [map_add, map_one]; linarith only [hsq']
      have hnn1 : (0 : T.carrier) ≤ (1 / 2 : T.carrier) * ofReal T (1 + wS ^ 2) :=
        mul_nonneg (by norm_num) (by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity))
      have h2' := pow_le_pow_left₀ hnn1 h1' 2
      rw [mul_pow, ← map_pow, show ((1 / 2 : T.carrier)) ^ 2 = 1 / 4 by norm_num] at h2'; exact h2'
    have hw4_ub : wS' ^ 4 ≤ 3 * ofReal T (wS ^ 4) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg wS') hwS'_bd.2 4
      rw [mul_pow, ← map_pow, show |wS| ^ 4 = wS ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs],
          show |wS'| ^ 4 = wS' ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]] at h1
      have hw4_nn : 0 ≤ ofReal T (wS ^ 4) := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)
      have : ((5 / 4 : T.carrier)) ^ 4 ≤ 3 := by norm_num
      nlinarith only [h1, this, hw4_nn]
    set η := (1 + wS ^ 2) ^ 2 / (1000 * (1 + 2 * |wS|) ^ 3)
    have hη : 0 < η := by positivity
    have hη_nn : 0 ≤ ofReal T η := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hη.le
    have h0 := (isLittleO_lt_mul_of_pos hA0s_o hqb_s.1 hΛ_pos hη).le
    have h1 : |eSub.dualCoeff1| ≤ ofReal T η * Λd := by
      have h := (isLittleO_iff_forall hΛ_pos.ne').mp h1s_o (1 / η) (by positivity); rw [abs_of_pos hΛ_pos] at h
      have hm := mul_le_mul_of_nonneg_left h hη_nn
      have hc : ofReal T η * ofReal T (1 / η) = 1 := by rw [← map_mul, show η * (1 / η) = 1 by field_simp [hη.ne'], map_one]
      rw [show ofReal T η * (ofReal T (1 / η) * |eSub.dualCoeff1|) = (ofReal T η * ofReal T (1 / η)) * |eSub.dualCoeff1| by ring, hc, one_mul] at hm
      exact hm
    have h2 : |eSub.dualCoeff2| ≤ ofReal T η * Λd := by
      have h := (isLittleO_iff_forall hΛ_pos.ne').mp h2s_o (1 / η) (by positivity); rw [abs_of_pos hΛ_pos] at h
      have hm := mul_le_mul_of_nonneg_left h hη_nn
      have hc : ofReal T η * ofReal T (1 / η) = 1 := by rw [← map_mul, show η * (1 / η) = 1 by field_simp [hη.ne'], map_one]
      rw [show ofReal T η * (ofReal T (1 / η) * |eSub.dualCoeff2|) = (ofReal T η * ofReal T (1 / η)) * |eSub.dualCoeff2| by ring, hc, one_mul] at hm
      exact hm
    have h3 : |eSub.dualCoeff3| ≤ ofReal T η * Λd := by
      have h := (isLittleO_iff_forall hΛ_pos.ne').mp h3s_o (1 / η) (by positivity); rw [abs_of_pos hΛ_pos] at h
      have hm := mul_le_mul_of_nonneg_left h hη_nn
      have hc : ofReal T η * ofReal T (1 / η) = 1 := by rw [← map_mul, show η * (1 / η) = 1 by field_simp [hη.ne'], map_one]
      rw [show ofReal T η * (ofReal T (1 / η) * |eSub.dualCoeff3|) = (ofReal T η * ofReal T (1 / η)) * |eSub.dualCoeff3| by ring, hc, one_mul] at hm
      exact hm
    have hB_ge1 : (1 : T.carrier) ≤ ofReal T (1 + 2 * |wS|) := by rw [← map_one (ofReal T)]; exact (ofReal_le_iff T).mpr (by linarith [abs_nonneg wS])
    have hpow_le : ∀ k : ℕ, k ≤ 3 → |wS'| ^ k ≤ ofReal T (1 + 2 * |wS|) ^ 3 := fun k hk => by
      have h1' : |wS'| ≤ ofReal T (1 + 2 * |wS|) := by
        have hwS_nn : (0 : T.carrier) ≤ ofReal T |wS| := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (abs_nonneg wS)
        rw [map_add, map_one, map_mul, map_ofNat]; linarith only [hwS'_bd.2, hwS_nn]
      calc |wS'| ^ k ≤ ofReal T (1 + 2 * |wS|) ^ k := pow_le_pow_left₀ (abs_nonneg _) h1' k
        _ ≤ ofReal T (1 + 2 * |wS|) ^ 3 := pow_le_pow_right₀ hB_ge1 hk
    have hη_eq : ofReal T η * ofReal T (1 + 2 * |wS|) ^ 3 = (1 / 1000 : T.carrier) * ofReal T ((1 + wS ^ 2) ^ 2) := by
      dsimp only [η]; rw [← map_pow, ← map_mul, ← map_ofNat (ofReal T) 1000, ← map_one (ofReal T), ← map_div₀, ← map_mul]
      congr 1; field_simp [(show (1 : ℝ) + 2 * |wS| ≠ 0 by positivity)]
    have htail_ub : eSub.dualCoeff0 + eSub.dualCoeff1 * wS' + eSub.dualCoeff2 * wS' ^ 2 + eSub.dualCoeff3 * wS' ^ 3 ≤
        (4 / 1000 : T.carrier) * ofReal T ((1 + wS ^ 2) ^ 2) * Λd := by
      have ht0 : eSub.dualCoeff0 ≤ ofReal T η * ofReal T (1 + 2 * |wS|) ^ 3 * Λd := by
        have h1' : (1 : T.carrier) ≤ ofReal T (1 + 2 * |wS|) ^ 3 := one_le_pow₀ hB_ge1
        have hm := mul_le_mul_of_nonneg_left h1' (mul_nonneg hη_nn hΛ_pos.le)
        linarith only [h0, hm, show ofReal T η * Λd * ofReal T (1 + 2 * |wS|) ^ 3 = ofReal T η * ofReal T (1 + 2 * |wS|) ^ 3 * Λd by ring]
      have ht1 : eSub.dualCoeff1 * wS' ≤ ofReal T η * ofReal T (1 + 2 * |wS|) ^ 3 * Λd := by
        have := le_abs_self (eSub.dualCoeff1 * wS'); rw [abs_mul] at this
        have hw1 : |wS'| ≤ ofReal T (1 + 2 * |wS|) ^ 3 := by rw [← pow_one |wS'|]; exact hpow_le 1 (by omega)
        have hm := mul_le_mul h1 hw1 (abs_nonneg wS') (mul_nonneg hη_nn hΛ_pos.le)
        linarith only [this, hm, show ofReal T η * Λd * ofReal T (1 + 2 * |wS|) ^ 3 = ofReal T η * ofReal T (1 + 2 * |wS|) ^ 3 * Λd by ring]
      have ht2 : eSub.dualCoeff2 * wS' ^ 2 ≤ ofReal T η * ofReal T (1 + 2 * |wS|) ^ 3 * Λd := by
        have := le_abs_self (eSub.dualCoeff2 * wS' ^ 2); rw [abs_mul, abs_pow] at this
        have hm := mul_le_mul h2 (hpow_le 2 (by omega)) (pow_nonneg (abs_nonneg wS') 2) (mul_nonneg hη_nn hΛ_pos.le)
        linarith only [this, hm, show ofReal T η * Λd * ofReal T (1 + 2 * |wS|) ^ 3 = ofReal T η * ofReal T (1 + 2 * |wS|) ^ 3 * Λd by ring]
      have ht3 : eSub.dualCoeff3 * wS' ^ 3 ≤ ofReal T η * ofReal T (1 + 2 * |wS|) ^ 3 * Λd := by
        have := le_abs_self (eSub.dualCoeff3 * wS' ^ 3); rw [abs_mul, abs_pow] at this
        have hm := mul_le_mul h3 (hpow_le 3 (by omega)) (pow_nonneg (abs_nonneg wS') 3) (mul_nonneg hη_nn hΛ_pos.le)
        linarith only [this, hm, show ofReal T η * Λd * ofReal T (1 + 2 * |wS|) ^ 3 = ofReal T η * ofReal T (1 + 2 * |wS|) ^ 3 * Λd by ring]
      rw [hη_eq] at ht0 ht1 ht2 ht3; linarith only [ht0, ht1, ht2, ht3]
    have hpoly := dualQuartic_eq_poly_ultra T eSub wS'
    have hpos4 : 0 < ofReal T (wS ^ 4) := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
    have hwS'_11 : |wS'| ≤ (11 / 10 : T.carrier) * ofReal T |wS| := by
      have h := (isInfinitesimal_iff_lt.mp hwS'_inf) (|wS| / 10) (by positivity)
      have h10_eq : ofReal T (|wS| / 10) = ofReal T |wS| / 10 := by rw [map_div₀, map_ofNat]
      rw [h10_eq] at h
      have h2 := abs_sub_abs_le_abs_sub wS' (ofReal T wS); rw [← ofReal_abs] at h2; linarith only [h, h2]
    have hw4_15 : wS' ^ 4 ≤ (3 / 2 : T.carrier) * ofReal T (wS ^ 4) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg wS') hwS'_11 4
      rw [mul_pow, ← map_pow, show |wS| ^ 4 = wS ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs],
          show |wS'| ^ 4 = wS' ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]] at h1
      have hw4_nn : 0 ≤ ofReal T (wS ^ 4) := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)
      have : ((11 / 10 : T.carrier)) ^ 4 ≤ 3 / 2 := by norm_num
      nlinarith only [h1, this, hw4_nn]
    have h4_15 : (1 / 32 - 4 / 1000 : T.carrier) * ofReal T ((1 + wS ^ 2) ^ 2) * Λd ≤ eSub.dualCoeff4 * ((3 / 2 : T.carrier) * ofReal T (wS ^ 4)) := by
      have hm := mul_le_mul_of_nonneg_left hw4_15 hqb_s.2.1
      have h1 : (1 / 32 : T.carrier) * ofReal T ((1 + wS ^ 2) ^ 2) * Λd ≤ eSub.dualQuartic wS' := by
        have := mul_le_mul_of_nonneg_right hden_ge hΛ_pos.le; linarith only [hq_ge, this]
      rw [hpoly] at h1; linarith only [h1, htail_ub, hm]
    have hlhs : ofReal T c0 * Λd * ((3 / 2 : T.carrier) * ofReal T (wS ^ 4)) ≤
        (1 / 32 - 4 / 1000 : T.carrier) * ofReal T ((1 + wS ^ 2) ^ 2) * Λd := by
      have heq : ofReal T c0 * Λd * ((3 / 2 : T.carrier) * ofReal T (wS ^ 4)) =
          (3 / 128 : T.carrier) * ofReal T ((1 + wS ^ 2) ^ 2) * Λd := by
        dsimp only [c0]; rw [map_div₀, map_mul, map_ofNat]; field_simp [hpos4.ne']; try ring
      have hpos1 : 0 < ofReal T ((1 + wS ^ 2) ^ 2) := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
      rw [heq]; nlinarith only [hpos1, hΛ_pos]
    exact le_of_mul_le_mul_right (le_trans hlhs h4_15) (by positivity)
  -- Step 2: For any standard `ε > 0`, lower-bound `f_{t₁ → t₂}(u)` outside `|u - u0| < ε`!
  refine ⟨hPart1, fun ε hε => ?_⟩
  set ε1 := min ε (1 / 2)
  have hε1_pos : 0 < ε1 := lt_min hε (by norm_num)
  have hε1_le : ε1 ≤ 1 / 2 := min_le_right _ _
  set c_out : ℝ := c0 * ε1 ^ 4 / 100000
  refine ⟨c_out, by positivity, fun u hu hlt => ?_⟩
  by_contra hfar
  -- Rotate `u` to `u* = (cos θ0 u.1 - sin θ0 u.2, sin θ0 u.1 + cos θ0 u.2)` so `r_*.supportFn u* = t_*.supportFn u`!
  -- Check: `(t.rotate θ0).supportFn u* = t.supportFn (cos θ0 u*.1 + sin θ0 u*.2, -sin θ0 u*.1 + cos θ0 u*.2) = t.supportFn u`!
  set cR := ofReal T (Real.cos θ0)
  set sR := ofReal T (Real.sin θ0)
  have hcsR : cR ^ 2 + sR ^ 2 = 1 := by
    dsimp only [cR, sR]; rw [← map_pow, ← map_pow, ← map_add, Real.cos_sq_add_sin_sq, map_one]
  set us : T.carrier × T.carrier := (cR * u.1 - sR * u.2, sR * u.1 + cR * u.2)
  have hus_unit : us.1 ^ 2 + us.2 ^ 2 = 1 := by dsimp only [us]; nlinarith only [hu, hcsR]
  have hrot_sf : ∀ t : ShapeEllipseU T, (t.rotate (ofReal T θ0)).supportFn us = t.supportFn u := fun t => by
    dsimp only [rotate]; rw [t.affineMap_supportFn, hc_eq, hs_eq]; simp only [zero_mul, add_zero, zero_add]
    congr 1; ext <;> dsimp only [us, cR, sR]
    · linear_combination u.1 * hcsR
    · linear_combination u.2 * hcsR
  have hfar_sq : ofReal T (ε1 ^ 2) ≤ (u.1 - u0.1) ^ 2 + (u.2 - u0.2) ^ 2 := by
    have hnot : ofReal T ε ≤ |u.1 - u0.1| ∨ ofReal T ε ≤ |u.2 - u0.2| := by
      by_contra h; push Not at h; exact hfar h
    have hε1_T : ofReal T ε1 ≤ ofReal T ε := (ofReal_le_iff T).mpr (min_le_left _ _)
    have hε1_nn : 0 ≤ ofReal T ε1 := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hε1_pos.le
    rcases hnot with h | h
    · have h1 := pow_le_pow_left₀ hε1_nn (le_trans hε1_T h) 2
      rw [← map_pow, sq_abs] at h1; nlinarith [sq_nonneg (u.2 - u0.2)]
    · have h1 := pow_le_pow_left₀ hε1_nn (le_trans hε1_T h) 2
      rw [← map_pow, sq_abs] at h1; nlinarith [sq_nonneg (u.1 - u0.1)]
  have h1m_us2 : ofReal T (ε1 ^ 2 / 2) ≤ 1 - us.2 := by
    have hu0_eq : u0.1 = sR ∧ u0.2 = cR := by
      dsimp only [u0, uStereoU, sR, cR]; rw [hθ0_s, hθ0_c]
      constructor <;> simp only [map_div₀, map_mul, map_sub, map_add, map_one, map_ofNat, map_pow]
    have hid : (u.1 - u0.1) ^ 2 + (u.2 - u0.2) ^ 2 = 2 * (1 - us.2) := by
      rw [hu0_eq.1, hu0_eq.2]; dsimp only [us]; nlinarith only [hu, hcsR]
    rw [map_div₀, map_ofNat]; linarith only [hfar_sq, hid]
  obtain ⟨r_tr, vs, hvs_unit, hr_lo, _, _, hvs2, _, htr⟩ :=
    northNorm_supportDiff_unit_transfer r₁ r₂ sTilde hsT0 hsT_inf hr12 hr2_B hnd_r2 us hus_unit
  have h1m_vs2 : ofReal T (ε1 ^ 2 / 4) ≤ 1 - vs.2 := by
    have hs := (isInfinitesimal_iff_lt.mp hsT_inf) (ε1 ^ 2 / 400) (by positivity)
    rw [abs_of_nonneg hsT0] at hs
    have h100 : 100 * sTilde < ofReal T (ε1 ^ 2 / 4) := by
      have : ofReal T (ε1 ^ 2 / 400) = (1 / 100 : T.carrier) * ofReal T (ε1 ^ 2 / 4) := by
        rw [← map_ofNat (ofReal T) 100, ← map_one (ofReal T), ← map_div₀, ← map_mul]; congr 1; ring
      rw [this] at hs; linarith only [hs]
    have h2_4 : ofReal T (ε1 ^ 2 / 2) = 2 * ofReal T (ε1 ^ 2 / 4) := by
      rw [← map_ofNat (ofReal T) 2, ← map_mul]; congr 1; ring
    linarith only [(abs_le.mp hvs2).2, h1m_us2, h100, h2_4]
  -- Lower bound `1 - eSub.supportFn vs ≥ (c0 * ε1⁴ / 50000) * Λd`!
  have hgap_ge : ofReal T (2 * c_out) * Λd ≤ 1 - eSub.supportFn vs := by
    by_cases hvs_s : 1 + vs.2 = 0
    · have hveq : vs = (0, -1) := Prod.ext (by nlinarith only [hvs_unit, hvs_s]) (by linarith only [hvs_s])
      rw [hveq]
      have hid : eSub.dualCoeff4 = (1 - eSub.supportFn (0, -1)) * (1 + eSub.supportFn (0, 1)) := by
        dsimp only [ShapeEllipseU.dualCoeff4, supportFn, halfWidth, quadForm]
        have hsq := sqrtU_sq T eSub.s22_pos.le
        simp only [mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), mul_one, mul_neg, neg_zero, one_pow, neg_sq, add_zero, zero_add]
        nlinarith only [hsq]
      have htop_le : 1 + eSub.supportFn (0, 1) ≤ 2 := by
        have h := (subset_iff_supportFn_le T eSub (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, 1)
        have hu1 : (unitDisk T).supportFn (0, 1) = 1 := unitDisk_supportFn_of_unit (v := (0, 1)) (by norm_num)
        linarith
      have h1m_nn : 0 ≤ 1 - eSub.supportFn (0, -1) := by
        have h := (subset_iff_supportFn_le T eSub (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, -1)
        have hu1 : (unitDisk T).supportFn (0, -1) = 1 := unitDisk_supportFn_of_unit (v := (0, -1)) (by norm_num)
        linarith
      have hge1 : eSub.dualCoeff4 / 2 ≤ 1 - eSub.supportFn (0, -1) := by rw [hid]; nlinarith only [htop_le, h1m_nn]
      have hc2_le : ofReal T (2 * c_out) ≤ ofReal T c0 / 2 := by
        rw [← map_ofNat (ofReal T) 2, ← map_div₀]; exact (ofReal_le_iff T).mpr (by
          dsimp only [c_out]
          have h1 : ε1 ^ 4 ≤ 1 := pow_le_one₀ hε1_pos.le (by linarith only [hε1_le])
          nlinarith only [h1, hc0_pos])
      have hm := mul_le_mul_of_nonneg_right hc2_le hΛ_pos.le
      linarith only [hge1, hA4s_ge, hm]
    · set w := vs.1 / (1 + vs.2)
      have hvs_ne : vs ≠ (0, -1) := fun h => hvs_s (by rw [h]; norm_num)
      have hveq : vs = uStereoU T w := (uStereoU_eq_of_ne_south hvs_unit hvs_ne).2.symm
      have h1p_pos : 0 < 1 + vs.2 := lt_of_le_of_ne (by nlinarith [hvs_unit, sq_nonneg vs.1]) (Ne.symm hvs_s)
      have hw2_eq : w ^ 2 = (1 - vs.2) / (1 + vs.2) := by
        dsimp only [w]; rw [div_pow]; field_simp [h1p_pos.ne']
        nlinarith only [hvs_unit]
      have hfrac_ge : ofReal T (ε1 ^ 4 / 1000) ≤ w ^ 4 / (1 + w ^ 2) ^ 2 := by
        have h1mw_eq : w ^ 2 / (1 + w ^ 2) = (1 - vs.2) / 2 := by
          rw [hw2_eq]; field_simp [h1p_pos.ne']; ring
        have hsq : w ^ 4 / (1 + w ^ 2) ^ 2 = ((1 - vs.2) / 2) ^ 2 := by
          rw [← h1mw_eq]; field_simp [(show (0 : T.carrier) < 1 + w ^ 2 by positivity).ne']; try ring
        rw [hsq]
        have hge : ofReal T (ε1 ^ 2 / 8) ≤ (1 - vs.2) / 2 := by
          have : ofReal T (ε1 ^ 2 / 8) = ofReal T (ε1 ^ 2 / 4) / 2 := by rw [← map_ofNat (ofReal T) 2, ← map_div₀]; congr 1; ring
          rw [this]; linarith only [h1m_vs2]
        have h2 := pow_le_pow_left₀ (by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)) hge 2
        rw [← map_pow] at h2
        have hR : ε1 ^ 4 / 1000 ≤ (ε1 ^ 2 / 8) ^ 2 := by nlinarith [pow_nonneg hε1_pos.le 4]
        exact le_trans ((ofReal_le_iff T).mpr hR) h2
      rw [hveq]
      have hlo_q := (hq_vs_gap eSub heSub_B heSub_nd w).1
      -- Since `A0, |A1|, |A2|, |A3| ≪ Λd`, each of `|A_k * w^k| / (1 + w²)² ≤ (c0 * ε1⁴ / 10000) * Λd`!
      set η := c0 * ε1 ^ 4 / 10000
      have hη : 0 < η := by positivity
      have hη_nn : 0 ≤ ofReal T η := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hη.le
      have h0 := (isLittleO_lt_mul_of_pos hA0s_o hqb_s.1 hΛ_pos hη).le
      have h1 : |eSub.dualCoeff1| ≤ ofReal T η * Λd := by
        have h := (isLittleO_iff_forall hΛ_pos.ne').mp h1s_o (1 / η) (by positivity); rw [abs_of_pos hΛ_pos] at h
        have hm := mul_le_mul_of_nonneg_left h hη_nn
        have hc : ofReal T η * ofReal T (1 / η) = 1 := by rw [← map_mul, show η * (1 / η) = 1 by field_simp [hη.ne'], map_one]
        rw [show ofReal T η * (ofReal T (1 / η) * |eSub.dualCoeff1|) = (ofReal T η * ofReal T (1 / η)) * |eSub.dualCoeff1| by ring, hc, one_mul] at hm
        exact hm
      have h2 : |eSub.dualCoeff2| ≤ ofReal T η * Λd := by
        have h := (isLittleO_iff_forall hΛ_pos.ne').mp h2s_o (1 / η) (by positivity); rw [abs_of_pos hΛ_pos] at h
        have hm := mul_le_mul_of_nonneg_left h hη_nn
        have hc : ofReal T η * ofReal T (1 / η) = 1 := by rw [← map_mul, show η * (1 / η) = 1 by field_simp [hη.ne'], map_one]
        rw [show ofReal T η * (ofReal T (1 / η) * |eSub.dualCoeff2|) = (ofReal T η * ofReal T (1 / η)) * |eSub.dualCoeff2| by ring, hc, one_mul] at hm
        exact hm
      have h3 : |eSub.dualCoeff3| ≤ ofReal T η * Λd := by
        have h := (isLittleO_iff_forall hΛ_pos.ne').mp h3s_o (1 / η) (by positivity); rw [abs_of_pos hΛ_pos] at h
        have hm := mul_le_mul_of_nonneg_left h hη_nn
        have hc : ofReal T η * ofReal T (1 / η) = 1 := by rw [← map_mul, show η * (1 / η) = 1 by field_simp [hη.ne'], map_one]
        rw [show ofReal T η * (ofReal T (1 / η) * |eSub.dualCoeff3|) = (ofReal T η * ofReal T (1 / η)) * |eSub.dualCoeff3| by ring, hc, one_mul] at hm
        exact hm
      have hw_le : (1 : T.carrier) ≤ (1 + w ^ 2) ^ 2 ∧ |w| ≤ (1 + w ^ 2) ^ 2 ∧ w ^ 2 ≤ (1 + w ^ 2) ^ 2 ∧
          |w| ^ 3 ≤ (1 + w ^ 2) ^ 2 := by
        have hw2 : |w| ^ 2 = w ^ 2 := sq_abs w
        refine ⟨by nlinarith [sq_nonneg w], ?_, by nlinarith [sq_nonneg w], ?_⟩
        · have h1' : 0 ≤ (|w| - 1) ^ 2 := sq_nonneg _; rw [sub_sq, hw2] at h1'; nlinarith only [h1', sq_nonneg w]
        · have h1' : 0 ≤ (|w| - 1) ^ 2 * w ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
          have h3' : |w| ^ 3 = |w| * w ^ 2 := by rw [pow_succ, hw2, mul_comm]
          have h4' : (|w| - 1) ^ 2 * w ^ 2 = w ^ 4 - 2 * (|w| * w ^ 2) + w ^ 2 := by rw [sub_sq, hw2]; ring
          nlinarith only [h1', h3', h4', sq_nonneg w]
      have hden_pos : (0 : T.carrier) < (1 + w ^ 2) ^ 2 := by positivity
      have hq_lb : ofReal T (4 * c_out) * Λd * (1 + w ^ 2) ^ 2 ≤ eSub.dualQuartic w := by
        rw [dualQuartic_eq_poly_ultra]
        have ht1 : -(ofReal T η * Λd * (1 + w ^ 2) ^ 2) ≤ eSub.dualCoeff1 * w := by
          have := (abs_le.mp (show |eSub.dualCoeff1 * w| ≤ ofReal T η * Λd * (1 + w ^ 2) ^ 2 by
            rw [abs_mul]; exact mul_le_mul h1 hw_le.2.1 (abs_nonneg w) (by positivity))).1; linarith only [this]
        have ht2 : -(ofReal T η * Λd * (1 + w ^ 2) ^ 2) ≤ eSub.dualCoeff2 * w ^ 2 := by
          have := (abs_le.mp (show |eSub.dualCoeff2 * w ^ 2| ≤ ofReal T η * Λd * (1 + w ^ 2) ^ 2 by
            rw [abs_mul, abs_of_nonneg (sq_nonneg w)]; exact mul_le_mul h2 hw_le.2.2.1 (sq_nonneg w) (by positivity))).1; linarith only [this]
        have ht3 : -(ofReal T η * Λd * (1 + w ^ 2) ^ 2) ≤ eSub.dualCoeff3 * w ^ 3 := by
          have := (abs_le.mp (show |eSub.dualCoeff3 * w ^ 3| ≤ ofReal T η * Λd * (1 + w ^ 2) ^ 2 by
            rw [abs_mul, abs_pow]; exact mul_le_mul h3 hw_le.2.2.2 (pow_nonneg (abs_nonneg w) 3) (by positivity))).1; linarith only [this]
        have ht4 : ofReal T (c0 * ε1 ^ 4 / 1000) * Λd * (1 + w ^ 2) ^ 2 ≤ eSub.dualCoeff4 * w ^ 4 := by
          have h1' : ofReal T (ε1 ^ 4 / 1000) * (1 + w ^ 2) ^ 2 ≤ w ^ 4 := (le_div_iff₀ hden_pos).mp hfrac_ge
          have hnn' : (0 : T.carrier) ≤ ofReal T (ε1 ^ 4 / 1000) * (1 + w ^ 2) ^ 2 :=
            mul_nonneg (by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)) hden_pos.le
          have hm := mul_le_mul hA4s_ge h1' hnn' hqb_s.2.1
          have heq : ofReal T c0 * Λd * (ofReal T (ε1 ^ 4 / 1000) * (1 + w ^ 2) ^ 2) =
              ofReal T (c0 * ε1 ^ 4 / 1000) * Λd * (1 + w ^ 2) ^ 2 := by
            rw [show c0 * ε1 ^ 4 / 1000 = c0 * (ε1 ^ 4 / 1000) by ring, map_mul]; ring
          linarith only [hm, heq]
        have hgap_c : ofReal T (4 * c_out) + 3 * ofReal T η ≤ ofReal T (c0 * ε1 ^ 4 / 1000) := by
          rw [← map_ofNat (ofReal T) 3, ← map_mul, ← map_add]
          exact (ofReal_le_iff T).mpr (by dsimp only [c_out, η]; linarith only [show 0 < c0 * ε1 ^ 4 by positivity])
        have hm := mul_le_mul_of_nonneg_right hgap_c (mul_nonneg hΛ_pos.le hden_pos.le)
        linarith only [hqb_s.1, ht1, ht2, ht3, ht4, hm,
          show (ofReal T (4 * c_out) + 3 * ofReal T η) * (Λd * (1 + w ^ 2) ^ 2) =
            ofReal T (4 * c_out) * Λd * (1 + w ^ 2) ^ 2 + 3 * (ofReal T η * Λd * (1 + w ^ 2) ^ 2) by ring]
      have h1' : ofReal T (2 * c_out) * Λd ≤ eSub.dualQuartic w / (2 * (1 + w ^ 2) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have heq : ofReal T (2 * c_out) * Λd * (2 * (1 + w ^ 2) ^ 2) = ofReal T (4 * c_out) * Λd * (1 + w ^ 2) ^ 2 := by
          rw [map_mul, map_ofNat, map_mul, map_ofNat]; ring
        linarith only [hq_lb, heq]
      exact le_trans h1' hlo_q
  have hdiff_eq : t₂.supportFn u - t₁.supportFn u = r_tr * (1 - eSub.supportFn vs) := by
    rw [← hrot_sf t₂, ← hrot_sf t₁]; exact htr
  have hcout_posT : 0 < ofReal T c_out := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
  have h2c : ofReal T (2 * c_out) = 2 * ofReal T c_out := by rw [map_mul, map_ofNat]
  rw [h2c] at hgap_ge
  rw [hdiff_eq] at hlt
  have h1m_nn : 0 ≤ 1 - eSub.supportFn vs := le_trans (by positivity) hgap_ge
  nlinarith only [hlt, hgap_ge, hr_lo, h1m_nn, hcout_posT, hΛ_pos]


end EllipseOrders
