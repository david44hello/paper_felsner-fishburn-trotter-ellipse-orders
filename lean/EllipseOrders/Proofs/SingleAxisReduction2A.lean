module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.SingleAxisReduction1
public import EllipseOrders.Proofs.QuadSandwich

@[expose] public section

noncomputable section

namespace EllipseOrders

open Filter UltraTree ShapeEllipseU

set_option maxHeartbeats 1200000 in
/-- Step 2b inner control (Steps 4.1–4.3): proves `1 - E₁.supportFn (0, 1) = o(b)`,
`p_*.1 = o(a)`, `‖p_*‖² ≤ 1 + 24 η₁ b`, and `p_*.2 ≥ 1/2`. -/
private lemma step2b_inner_control {T : UltraTree} {E₁ F₂ : ShapeEllipseU T}
    (hE1_B : E₁.toSet ⊆ unitDisk2DU T)
    (hB_F2 : (unitDisk T).toSet ⊆ F₂.toSet)
    (hcx0 : E₁.cx = 0) (hcy_pos : 0 < E₁.cy)
    (hE1_area : IsInfinitesimal E₁.area) (hE1_osc : IsInnerCurvOsc E₁ (unitDisk T))
    {η₁ : T.carrier} (hη1_nn : 0 ≤ η₁) (hη1_inf : IsInfinitesimal η₁)
    {q_star : T.carrier × T.carrier} (hq_mem : q_star ∈ E₁.toSet)
    (hp_not : (E₁.cx + (1 + 2 * η₁) * (q_star.1 - E₁.cx), E₁.cy + (1 + 2 * η₁) * (q_star.2 - E₁.cy)) ∉ F₂.toSet) :
    let p_star : T.carrier × T.carrier :=
      (E₁.cx + (1 + 2 * η₁) * (q_star.1 - E₁.cx), E₁.cy + (1 + 2 * η₁) * (q_star.2 - E₁.cy))
    IsInfinitesimal E₁.aMax ∧
    IsInfinitesimal (E₁.aMax ^ 2 / E₁.aMin - 1) ∧
    E₁.aMax ^ 2 ≤ 2 * E₁.aMin ∧
    IsLittleO (1 - E₁.supportFn (0, 1)) E₁.aMin ∧
    IsLittleO p_star.1 E₁.aMax ∧
    p_star.1 ^ 2 + p_star.2 ^ 2 ≤ 1 + 24 * η₁ * E₁.aMin ∧
    (1 / 2 : T.carrier) ≤ p_star.2 := by
  dsimp only
  set a := E₁.aMax; set b := E₁.aMin
  have ha_pos : 0 < a := aMax_pos T E₁; have hb_pos : 0 < b := aMin_pos T E₁
  have hba : b ≤ a := aMin_le_aMax T E₁
  obtain ⟨θ_p, hmax_p, hgap_p, hR_p, ha_inf, ha2b, hwb_p, hc_near⟩ := horocycle_of_innerCurvOsc hE1_B hE1_area hE1_osc
  have hb_inf : IsInfinitesimal b := by
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have h := (isInfinitesimal_iff_lt.mp ha_inf) ε hε; rw [abs_of_pos ha_pos] at h; rw [abs_of_pos hb_pos]; linarith
  -- Step 4.1: Since `E₁.cx = 0` and `0 < E₁.cy`, `E₁.cy = 1 + o(1)` and `w₁(0, 1) / b = 1 + o(1)`, `R₁(π/2) = 1 + o(1)`!
  have hcy_ge_half : (1 / 2 : T.carrier) ≤ E₁.cy := by
    have h1 := (isInfinitesimal_iff_lt.mp hc_near) (1 / 16) (by norm_num)
    rw [abs_of_nonneg (by positivity), map_div₀, map_one, map_ofNat] at h1
    have hsq : (E₁.cy - 1) ^ 2 ≤ 1 / 4 := by
      have hc0 : (0 - cosU T θ_p) ^ 2 + (E₁.cy - sinU T θ_p) ^ 2 < 1 / 16 := by rwa [hcx0] at h1
      have hcs := cosU_sq_add_sinU_sq T θ_p
      have htri : |E₁.cy - 1| ≤ 1 / 2 := by
        -- `E₁.cy ≥ sin θ_p - 1/4` and `cos² θ_p < 1/16 ⇒ |sin θ_p| ≥ 3/4`; since `0 < E₁.cy`, `E₁.cy ≥ 1/2`!
        have hc2 : cosU T θ_p ^ 2 < 1 / 16 := by linarith [sq_nonneg (E₁.cy - sinU T θ_p)]
        have hs2 : 15 / 16 < sinU T θ_p ^ 2 := by linarith
        have hsy : (E₁.cy - sinU T θ_p) ^ 2 < 1 / 16 := by linarith [sq_nonneg (0 - cosU T θ_p)]
        have hcy_le1 : E₁.cy ≤ 1 := by
          have := (aMax_le_one_of_subset_unitDisk hE1_B).2 (0, 1) (by norm_num)
          dsimp only [supportFn, halfWidth] at this; linarith [sqrtU_nonneg T (E₁.quadForm (0, 1))]
        have hsin_pos : 0 < sinU T θ_p := by nlinarith only [hsy, hs2, hcy_pos]
        have hsin_ge : (3 / 4 : T.carrier) ≤ sinU T θ_p := by nlinarith only [hs2, hsin_pos]
        have hdiff : -(1 / 4 : T.carrier) ≤ E₁.cy - sinU T θ_p := by nlinarith only [hsy]
        rw [abs_le]; constructor <;> linarith
      have := (abs_le.mp htri).1; have := (abs_le.mp htri).2; nlinarith
    have hcy_le1 : E₁.cy ≤ 1 := by
      have := (aMax_le_one_of_subset_unitDisk hE1_B).2 (0, 1) (by norm_num)
      dsimp only [supportFn, halfWidth] at this; linarith [sqrtU_nonneg T (E₁.quadForm (0, 1))]
    nlinarith only [hsq, hcy_le1]
  have hcos_θp_o_a : IsLittleO (cosU T θ_p) a := by
    have hge_north := hmax_p (piU T / 2)
    have hsupN : E₁.supportTheta (piU T / 2) = E₁.cy + E₁.halfWidth (0, 1) := by
      dsimp only [supportTheta, supportFn]; rw [cosU_pi_div_two, sinU_pi_div_two, hcx0]; ring
    have hsupP : E₁.supportTheta θ_p = E₁.cy * sinU T θ_p + E₁.halfWidth (cosU T θ_p, sinU T θ_p) := by
      dsimp only [supportTheta, supportFn]; rw [hcx0]; ring
    rw [hsupN, hsupP] at hge_north
    have hwN_ge_b : b ≤ E₁.halfWidth (0, 1) := by
      obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp E₁
      have hq : b ^ 2 ≤ E₁.quadForm (0, 1) := by
        have h := hdec (piU T / 2); rw [cosU_pi_div_two, sinU_pi_div_two] at h; rw [h]
        have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith only [hb_pos, hba]
        nlinarith only [cosU_sq_add_sinU_sq T (piU T / 2 - ψ), hb2, sq_nonneg (cosU T (piU T / 2 - ψ))]
      have := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos hb_pos] at this
    have h1m_sin : (1 / 2 : T.carrier) * cosU T θ_p ^ 2 ≤ 1 - sinU T θ_p := by
      have hcs := cosU_sq_add_sinU_sq T θ_p
      have hs_le : sinU T θ_p ≤ 1 := by nlinarith [hcs, sq_nonneg (cosU T θ_p)]
      have h1 : (1 - sinU T θ_p) * (1 + sinU T θ_p) = cosU T θ_p ^ 2 := by linear_combination -hcs
      nlinarith only [h1, hs_le, sq_nonneg (sinU T θ_p)]
    have hcos_sq_le : (1 / 4 : T.carrier) * cosU T θ_p ^ 2 ≤ E₁.halfWidth (cosU T θ_p, sinU T θ_p) - b := by
      have h1 : E₁.cy * (1 - sinU T θ_p) ≤ E₁.halfWidth (cosU T θ_p, sinU T θ_p) - b := by linarith only [hge_north, hwN_ge_b]
      nlinarith only [h1, h1m_sin, hcy_ge_half, sq_nonneg (cosU T θ_p)]
    refine ⟨ha_pos.ne', ?_⟩
    rw [isInfinitesimal_iff_lt]; intro ε hε
    rw [abs_div, abs_of_pos ha_pos, div_lt_iff₀ ha_pos]
    have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
    have hw_lt := (isInfinitesimal_iff_lt.mp hwb_p) (ε ^ 2 / 8) (by positivity)
    have hwp_ge : b ≤ E₁.halfWidth (cosU T θ_p, sinU T θ_p) := by
      obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp E₁
      have hq : b ^ 2 ≤ E₁.quadForm (cosU T θ_p, sinU T θ_p) := by
        rw [hdec θ_p]; have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith only [hb_pos, hba]
        nlinarith only [cosU_sq_add_sinU_sq T (θ_p - ψ), hb2, sq_nonneg (cosU T (θ_p - ψ))]
      have := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos hb_pos] at this
    rw [abs_of_nonneg (by rw [sub_nonneg, one_le_div hb_pos]; exact hwp_ge), div_sub_one hb_pos.ne', div_lt_iff₀ hb_pos,
      map_div₀, map_pow, map_ofNat] at hw_lt
    have ha2b_le2 : b ≤ 2 * a ^ 2 := by
      have h := (isInfinitesimal_iff_lt.mp ha2b) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h
      have := (le_div_iff₀ hb_pos).mp (show 1 / 2 ≤ a ^ 2 / b by linarith [(abs_le.mp h.le).1]); linarith
    have hsq : cosU T θ_p ^ 2 < (ofReal T ε * a) ^ 2 := by
      have h4 : (ofReal T ε * a) ^ 2 = ofReal T ε ^ 2 * a ^ 2 := by ring
      rw [h4]; nlinarith only [hcos_sq_le, hw_lt, ha2b_le2, ha_pos, hεT]
    have hpos_r : 0 ≤ ofReal T ε * a := by positivity
    nlinarith only [hsq, sq_abs (cosU T θ_p), abs_nonneg (cosU T θ_p), hpos_r]
  -- Deduce `w := E₁.halfWidth (0, 1) = √E₁.s22` satisfies `w / b = 1 + o(1)` and `R(π/2) = 1 + o(1)`!
  set w := E₁.halfWidth (0, 1)
  have hw_eq : w = sqrtU T E₁.s22 := by simp [w, halfWidth, quadForm]
  have hw_pos : 0 < w := by rw [hw_eq]; exact sqrtU_pos T E₁.s22_pos
  have hw_ge_b : b ≤ w := by
    obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp E₁
    have hq : b ^ 2 ≤ E₁.quadForm (0, 1) := by
      have h := hdec (piU T / 2); rw [cosU_pi_div_two, sinU_pi_div_two] at h; rw [h]
      have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith only [hb_pos, hba]
      nlinarith only [cosU_sq_add_sinU_sq T (piU T / 2 - ψ), hb2, sq_nonneg (cosU T (piU T / 2 - ψ))]
    have := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos hb_pos] at this
  have hw_inf : IsInfinitesimal (w / b - 1) := by
    obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp E₁
    have hw_sq : w ^ 2 = a ^ 2 * sinU T ψ ^ 2 + b ^ 2 * cosU T ψ ^ 2 := by
      have h := hdec (piU T / 2); rw [cosU_pi_div_two, sinU_pi_div_two] at h
      have h1 : cosU T (piU T / 2 - ψ) = sinU T ψ := by rw [cosU_sub, cosU_pi_div_two, sinU_pi_div_two]; ring
      have h2 : sinU T (piU T / 2 - ψ) = cosU T ψ := by rw [sinU_sub, cosU_pi_div_two, sinU_pi_div_two]; ring
      rw [h1, h2] at h; rw [hw_eq, sqrtU_sq T E₁.s22_pos.le]; simpa [quadForm] using h
    have hwp_sq : E₁.halfWidth (cosU T θ_p, sinU T θ_p) ^ 2 = a ^ 2 * cosU T (θ_p - ψ) ^ 2 + b ^ 2 * sinU T (θ_p - ψ) ^ 2 := by
      dsimp only [halfWidth]; rw [sqrtU_sq T (quadForm_nonneg T E₁ _), hdec θ_p]
    -- Show `|cos(θ_p - ψ)| = o(a)`, then since `|cos θ_p| = o(a)` and `sin θ_p > 1/2`, `|sin ψ| = o(a)`, so `w² = b²(1 + o(1))`!
    have hsin_θp_ge : (1 / 2 : T.carrier) ≤ sinU T θ_p := by
      have h1 := (isInfinitesimal_iff_lt.mp hc_near) (1 / 16) (by norm_num)
      rw [abs_of_nonneg (by positivity), map_div₀, map_one, map_ofNat] at h1
      have hsy : (E₁.cy - sinU T θ_p) ^ 2 < 1 / 16 := by linarith [sq_nonneg (E₁.cx - cosU T θ_p)]
      have hc2 : cosU T θ_p ^ 2 < 1 / 16 := by rw [hcx0] at h1; linarith [sq_nonneg (E₁.cy - sinU T θ_p)]
      have hs2 : 15 / 16 < sinU T θ_p ^ 2 := by linarith [cosU_sq_add_sinU_sq T θ_p]
      have hsin_pos : 0 < sinU T θ_p := by nlinarith only [hsy, hs2, hcy_pos]
      nlinarith only [hs2, hsin_pos]
    have hcos_diff_o_a : IsLittleO (cosU T (θ_p - ψ)) a := by
      refine ⟨ha_pos.ne', ?_⟩
      rw [isInfinitesimal_iff_lt]; intro ε hε
      rw [abs_div, abs_of_pos ha_pos, div_lt_iff₀ ha_pos]
      have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
      have hdiff_sq : (a ^ 2 - b ^ 2) * cosU T (θ_p - ψ) ^ 2 = E₁.halfWidth (cosU T θ_p, sinU T θ_p) ^ 2 - b ^ 2 := by
        have hcs := cosU_sq_add_sinU_sq T (θ_p - ψ); linear_combination -hwp_sq - b ^ 2 * hcs
      have hb_le_ha : b ≤ (1 / 2 : T.carrier) * a := by
        have ha2b' := (isInfinitesimal_iff_lt.mp ha2b) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at ha2b'
        have ha_sm := (isInfinitesimal_iff_lt.mp ha_inf) (1 / 4) (by norm_num); rw [abs_of_pos ha_pos, map_div₀, map_one, map_ofNat] at ha_sm
        have h1 : b ≤ 2 * a ^ 2 := by have := (le_div_iff₀ hb_pos).mp (show 1 / 2 ≤ a ^ 2 / b by linarith [(abs_le.mp ha2b'.le).1]); linarith
        nlinarith only [h1, ha_sm, ha_pos]
      have ha2_sub : (1 / 2 : T.carrier) * a ^ 2 ≤ a ^ 2 - b ^ 2 := by nlinarith only [hb_le_ha, hb_pos, ha_pos]
      have hwp_ge : b ≤ E₁.halfWidth (cosU T θ_p, sinU T θ_p) := by
        have hq : b ^ 2 ≤ E₁.quadForm (cosU T θ_p, sinU T θ_p) := by
          rw [hdec θ_p]; have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith only [hb_pos, hba]
          nlinarith only [cosU_sq_add_sinU_sq T (θ_p - ψ), hb2, sq_nonneg (cosU T (θ_p - ψ))]
        have := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos hb_pos] at this
      have hwp_o_b : E₁.halfWidth (cosU T θ_p, sinU T θ_p) ≤ 2 * b := by
        have h := (isInfinitesimal_iff_lt.mp hwb_p) 1 one_pos; rw [map_one] at h
        have := (div_le_iff₀ hb_pos).mp (show E₁.halfWidth (cosU T θ_p, sinU T θ_p) / b ≤ 2 by linarith [(abs_le.mp h.le).2]); linarith
      have hw_lt := (isInfinitesimal_iff_lt.mp hwb_p) (min 1 (ε ^ 2 / 32)) (lt_min one_pos (by positivity))
      rw [abs_of_nonneg (by rw [sub_nonneg, one_le_div hb_pos]; exact hwp_ge)] at hw_lt
      have hw_le1 : E₁.halfWidth (cosU T θ_p, sinU T θ_p) / b - 1 < ofReal T (ε ^ 2 / 32) :=
        lt_of_lt_of_le hw_lt ((ofReal_le_iff T).mpr (min_le_right _ _))
      rw [map_div₀, map_pow, map_ofNat] at hw_le1
      have hw_sub : E₁.halfWidth (cosU T θ_p, sinU T θ_p) - b < (ofReal T ε ^ 2 / 32) * b := by
        rwa [div_sub_one hb_pos.ne', div_lt_iff₀ hb_pos] at hw_le1
      have hwb2 : E₁.halfWidth (cosU T θ_p, sinU T θ_p) ^ 2 - b ^ 2 < (ofReal T ε ^ 2 / 8) * b ^ 2 := by
        nlinarith only [hw_sub, hwp_ge, hwp_o_b, hb_pos, hεT]
      have ha2b_le2 : b ≤ 2 * a ^ 2 := by
        have ha2b' := (isInfinitesimal_iff_lt.mp ha2b) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at ha2b'
        have := (le_div_iff₀ hb_pos).mp (show 1 / 2 ≤ a ^ 2 / b by linarith [(abs_le.mp ha2b'.le).1]); linarith
      have hsq_c : cosU T (θ_p - ψ) ^ 2 < (ofReal T ε * a) ^ 2 := by
        have h1 : (1 / 2 : T.carrier) * a ^ 2 * cosU T (θ_p - ψ) ^ 2 ≤ E₁.halfWidth (cosU T θ_p, sinU T θ_p) ^ 2 - b ^ 2 := by
          rw [← hdiff_sq]; exact mul_le_mul_of_nonneg_right ha2_sub (sq_nonneg _)
        have h2 : b ^ 2 ≤ 4 * a ^ 4 := by nlinarith only [ha2b_le2, hb_pos]
        have h3 : (1 / 2 : T.carrier) * a ^ 2 * cosU T (θ_p - ψ) ^ 2 < (ofReal T ε ^ 2 / 2) * a ^ 4 := by nlinarith only [h1, hwb2, h2, hεT]
        have h4 : (ofReal T ε * a) ^ 2 = ofReal T ε ^ 2 * a ^ 2 := by ring
        rw [h4]; nlinarith only [h3, ha_pos]
      have hpos_r : 0 ≤ ofReal T ε * a := mul_nonneg hεT.le ha_pos.le
      nlinarith only [hsq_c, sq_abs (cosU T (θ_p - ψ)), abs_nonneg (cosU T (θ_p - ψ)), hpos_r]
    have hsinψ_o_a : IsLittleO (sinU T ψ) a := by
      refine ⟨ha_pos.ne', ?_⟩
      rw [isInfinitesimal_iff_lt]; intro ε hε
      rw [abs_div, abs_of_pos ha_pos, div_lt_iff₀ ha_pos]
      have h1 := (isInfinitesimal_iff_lt.mp hcos_diff_o_a.2) (ε / 4) (by positivity)
      have h2 := (isInfinitesimal_iff_lt.mp hcos_θp_o_a.2) (ε / 4) (by positivity)
      rw [abs_div, abs_of_pos ha_pos, div_lt_iff₀ ha_pos, map_div₀, map_ofNat] at h1 h2
      have hrel : sinU T θ_p * sinU T ψ = cosU T (θ_p - ψ) - cosU T θ_p * cosU T ψ := by rw [cosU_sub]; ring
      have hcψ_le1 : |cosU T ψ| ≤ 1 := by nlinarith [cosU_sq_add_sinU_sq T ψ, sq_abs (cosU T ψ)]
      have hprod : (1 / 2 : T.carrier) * |sinU T ψ| ≤ |cosU T (θ_p - ψ)| + |cosU T θ_p| := by
        have h3 : |sinU T θ_p * sinU T ψ| ≤ |cosU T (θ_p - ψ)| + |cosU T θ_p * cosU T ψ| := by
          rw [hrel]; exact abs_sub _ _
        rw [abs_mul, abs_of_pos (by linarith : (0 : T.carrier) < sinU T θ_p), abs_mul] at h3
        have h4 : |cosU T θ_p| * |cosU T ψ| ≤ |cosU T θ_p| := by nlinarith [hcψ_le1, abs_nonneg (cosU T θ_p)]
        have h5 : (1 / 2 : T.carrier) * |sinU T ψ| ≤ sinU T θ_p * |sinU T ψ| := mul_le_mul_of_nonneg_right hsin_θp_ge (abs_nonneg _)
        linarith only [h3, h4, h5]
      linarith only [h1, h2, hprod]
    rw [isInfinitesimal_iff_lt]; intro ε hε
    rw [abs_of_nonneg (by rw [sub_nonneg, one_le_div hb_pos]; exact hw_ge_b), div_sub_one hb_pos.ne', div_lt_iff₀ hb_pos]
    have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
    have hsψ := (isInfinitesimal_iff_lt.mp hsinψ_o_a.2) (min 1 (ε / 4)) (lt_min one_pos (by positivity))
    rw [abs_div, abs_of_pos ha_pos, div_lt_iff₀ ha_pos] at hsψ
    have hsψ1 : |sinU T ψ| < ofReal T (ε / 4) * a := lt_of_lt_of_le hsψ (mul_le_mul_of_nonneg_right ((ofReal_le_iff T).mpr (min_le_right _ _)) ha_pos.le)
    have hsψ2 : |sinU T ψ| < a := lt_of_lt_of_le hsψ (by have := mul_le_mul_of_nonneg_right ((ofReal_le_iff T).mpr (min_le_left 1 (ε / 4))) ha_pos.le; rwa [map_one, one_mul] at this)
    rw [map_div₀, map_ofNat] at hsψ1
    have ha2_le : a ^ 2 ≤ 2 * b := by
      have h := (isInfinitesimal_iff_lt.mp ha2b) 1 one_pos; rw [map_one] at h
      have := (div_le_iff₀ hb_pos).mp (show a ^ 2 / b ≤ 2 by linarith [(abs_le.mp h.le).2]); linarith
    have hw2_sub : w ^ 2 - b ^ 2 ≤ a ^ 2 * sinU T ψ ^ 2 := by
      have hcs := cosU_sq_add_sinU_sq T ψ; nlinarith only [hw_sq, hcs, sq_nonneg b, sq_nonneg (sinU T ψ)]
    have hsin2 : sinU T ψ ^ 2 ≤ (ofReal T ε / 4) * a ^ 2 := by
      have h1 : |sinU T ψ| * |sinU T ψ| ≤ (ofReal T ε / 4 * a) * a := mul_le_mul hsψ1.le hsψ2.le (abs_nonneg _) (by positivity)
      rw [← sq, sq_abs] at h1; linarith only [h1, show ofReal T ε / 4 * a * a = ofReal T ε / 4 * a ^ 2 by ring]
    have hw_lt : w ^ 2 - b ^ 2 < 2 * ofReal T ε * b ^ 2 := by
      have h1 : a ^ 2 * sinU T ψ ^ 2 ≤ (ofReal T ε / 4) * (a ^ 2) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsin2 (sq_nonneg a); linarith only [this, show a ^ 2 * (ofReal T ε / 4 * a ^ 2) = ofReal T ε / 4 * (a ^ 2) ^ 2 by ring]
      have h2 : (a ^ 2) ^ 2 ≤ 4 * b ^ 2 := by nlinarith only [ha2_le, sq_nonneg a]
      have hpos : 0 < ofReal T ε * b ^ 2 := by positivity
      nlinarith only [hw2_sub, h1, h2, hεT, hpos]
    nlinarith only [hw_lt, hw_ge_b, hb_pos]
  -- Deduce `R := E₁.curvRadius (piU T / 2) = 1 + o(1)` and `s12² / s22 = o(b)`!
  set R := E₁.curvRadius (piU T / 2)
  have hR_inf : IsInfinitesimal (R - 1) := by
    have hR_eq : R = (a ^ 2 / b) * (b / w) ^ 3 := by
      dsimp only [R]; rw [curvRadius_eq_principal, cosU_pi_div_two, sinU_pi_div_two]
      change (a * b) ^ 2 / w ^ 3 = _; field_simp [hb_pos.ne', hw_pos.ne']
    have hbw_inf : IsInfinitesimal (b / w - 1) := by
      have hge : (1 / 2 : T.carrier) ≤ w / b := by
        have h := (isInfinitesimal_iff_lt.mp hw_inf) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
      have heq : b / w - 1 = -(w / b - 1) * (w / b)⁻¹ := by field_simp [hb_pos.ne', hw_pos.ne']; ring
      rw [heq]; exact hw_inf.neg.mul_finite ⟨2, by rw [abs_of_pos (inv_pos.mpr (div_pos hw_pos hb_pos)), map_ofNat, inv_le_comm₀ (div_pos hw_pos hb_pos) two_pos]; simpa only [one_div] using hge⟩
    have hf1 : IsFinite (1 : T.carrier) := by simpa only [map_one] using isFinite_ofReal T 1
    have hbw_fin : IsFinite (b / w) := by have := hbw_inf.isFinite.add hf1; rwa [sub_add_cancel] at this
    have hbw3_inf : IsInfinitesimal ((b / w) ^ 3 - 1) := by
      have hid : (b / w) ^ 3 - 1 = (b / w - 1) * (b / w * (b / w) + b / w + 1) := by ring
      rw [hid]; exact hbw_inf.mul_finite (((hbw_fin.mul hbw_fin).add hbw_fin).add hf1)
    have ha2b_fin : IsFinite (a ^ 2 / b) := by have := ha2b.isFinite.add hf1; rwa [sub_add_cancel] at this
    rw [hR_eq]
    have hid : (a ^ 2 / b) * (b / w) ^ 3 - 1 = ((b / w) ^ 3 - 1) * (a ^ 2 / b) + (a ^ 2 / b - 1) := by ring
    rw [hid]; exact (hbw3_inf.mul_finite ha2b_fin).add ha2b
  -- Step 4.2: Energy bound from `p_* ∉ F₂`!
  set v : T.carrier × T.carrier := (q_star.1, q_star.2 - E₁.cy)
  set p_star : T.carrier × T.carrier := (E₁.cx + (1 + 2 * η₁) * (q_star.1 - E₁.cx), E₁.cy + (1 + 2 * η₁) * (q_star.2 - E₁.cy))
  have hp_eq : p_star = (q_star.1 + 2 * η₁ * v.1, q_star.2 + 2 * η₁ * v.2) := by
    dsimp only [p_star, v]; rw [hcx0]; ext <;> ring
  have hq_B : q_star.1 ^ 2 + q_star.2 ^ 2 ≤ 1 := hE1_B hq_mem
  have hp_gt1 : 1 < p_star.1 ^ 2 + p_star.2 ^ 2 := by
    by_contra hle; push Not at hle
    exact hp_not (hB_F2 (by rwa [unitDisk_toSet]))
  have hv_norm : v.1 ^ 2 + v.2 ^ 2 ≤ a ^ 2 := by
    -- Any `q ∈ E₁` satisfies `‖q - c‖ ≤ a` (since `⟨q - c, u⟩ ≤ w_E(u) ≤ a` for `u = (q - c)/‖q - c‖`)!
    by_cases hv0 : v.1 ^ 2 + v.2 ^ 2 = 0
    · rw [hv0]; exact sq_nonneg a
    · set rv := sqrtU T (v.1 ^ 2 + v.2 ^ 2)
      have hrv_pos : 0 < rv := sqrtU_pos T (lt_of_le_of_ne (by positivity) (Ne.symm hv0))
      have hrv_sq : rv ^ 2 = v.1 ^ 2 + v.2 ^ 2 := sqrtU_sq T (by positivity)
      have hu1 : (v.1 / rv) ^ 2 + (v.2 / rv) ^ 2 = 1 := by
        have hxy : v.1 ^ 2 + v.2 ^ 2 = rv ^ 2 := hrv_sq.symm; field_simp [hrv_pos.ne']; exact hxy
      have hmem_sf := dot_le_supportFn T E₁ hq_mem (v.1 / rv, v.2 / rv)
      have hdot : (v.1 / rv) * q_star.1 + (v.2 / rv) * q_star.2 - (E₁.cx * (v.1 / rv) + E₁.cy * (v.2 / rv)) = rv := by
        rw [hcx0]; dsimp only [v]; have hxy : q_star.1 ^ 2 + (q_star.2 - E₁.cy) ^ 2 = rv ^ 2 := hrv_sq.symm
        field_simp [hrv_pos.ne']; linarith
      have hw_le_a : E₁.halfWidth (v.1 / rv, v.2 / rv) ≤ a := by
        obtain ⟨α, hc, hs⟩ := exists_cosU_sinU T (v.1 / rv, v.2 / rv) hu1
        obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp E₁
        have hq : E₁.quadForm (v.1 / rv, v.2 / rv) ≤ a ^ 2 := by
          have h1 := hdec α; rw [hc, hs] at h1; rw [h1]
          have : b ^ 2 ≤ a ^ 2 := by nlinarith only [hba, hb_pos]
          nlinarith only [cosU_sq_add_sinU_sq T (α - ψ), this, sq_nonneg (sinU T (α - ψ))]
        have hsr := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos ha_pos] at hsr
      dsimp only [supportFn] at hmem_sf
      have hrv_le : rv ≤ a := by linarith
      rw [← hrv_sq]; exact pow_le_pow_left₀ hrv_pos.le hrv_le 2
  have hv2_le_w : v.2 ≤ w := by
    have h1 := dot_le_supportFn T E₁ hq_mem (0, 1)
    dsimp only [supportFn, w, v] at h1 ⊢; linarith
  have hw_le2b : w ≤ 2 * b := by
    have h := (isInfinitesimal_iff_lt.mp hw_inf) 1 one_pos; rw [map_one] at h
    have := (div_le_iff₀ hb_pos).mp (show w / b ≤ 2 by linarith [(abs_le.mp h.le).2]); linarith
  have ha2_le2b : a ^ 2 ≤ 2 * b := by
    have h := (isInfinitesimal_iff_lt.mp ha2b) 1 one_pos; rw [map_one] at h
    have := (div_le_iff₀ hb_pos).mp (show a ^ 2 / b ≤ 2 by linarith [(abs_le.mp h.le).2]); linarith
  have hη1_le1 : η₁ ≤ 1 := by
    have h := (isInfinitesimal_iff_lt.mp hη1_inf) 1 one_pos; rw [abs_of_nonneg hη1_nn, map_one] at h; exact h.le
  have hcy_le1 : E₁.cy ≤ 1 := by
    have := (aMax_le_one_of_subset_unitDisk hE1_B).2 (0, 1) (by norm_num)
    dsimp only [supportFn, halfWidth] at this; linarith [sqrtU_nonneg T (E₁.quadForm (0, 1))]
  have hp_norm_ub : p_star.1 ^ 2 + p_star.2 ^ 2 ≤ (q_star.1 ^ 2 + q_star.2 ^ 2) + 24 * η₁ * b := by
    have hexp : p_star.1 ^ 2 + p_star.2 ^ 2 =
        (q_star.1 ^ 2 + q_star.2 ^ 2) + 4 * η₁ * (E₁.cy * v.2) + (4 * η₁ + 4 * η₁ ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
      rw [hp_eq]; dsimp only [v]; ring
    have h1 : E₁.cy * v.2 ≤ 2 * b := by nlinarith only [hv2_le_w, hw_le2b, hcy_pos, hcy_le1, hb_pos]
    have h2 : (4 * η₁ + 4 * η₁ ^ 2) * (v.1 ^ 2 + v.2 ^ 2) ≤ 16 * η₁ * b := by
      have hη2 : η₁ ^ 2 ≤ η₁ := by nlinarith only [hη1_nn, hη1_le1]
      have hv2b : v.1 ^ 2 + v.2 ^ 2 ≤ 2 * b := le_trans hv_norm ha2_le2b
      nlinarith only [hη2, hv2b, hη1_nn, hb_pos, sq_nonneg v.1, sq_nonneg v.2]
    nlinarith only [hexp, h1, h2, hη1_nn]
  have h1m_q : 1 - (q_star.1 ^ 2 + q_star.2 ^ 2) ≤ 24 * η₁ * b := by linarith only [hp_gt1, hp_norm_ub]
  have hp_le_1p : p_star.1 ^ 2 + p_star.2 ^ 2 ≤ 1 + 24 * η₁ * b := by linarith only [hq_B, hp_norm_ub]
  -- Step 4.3: Pure-Cartesian ellipse bound ⇒ `δ₁ := 1 - (E₁.cy + w) = o(b)` and `q_star.1 = o(a)`!
  set δ₁ : T.carrier := 1 - E₁.supportFn (0, 1)
  have hδ1_eq : δ₁ = 1 - (E₁.cy + w) := by dsimp only [δ₁, supportFn, w]; rw [hcx0]; ring
  have hδ1_nn : 0 ≤ δ₁ := by
    have := (aMax_le_one_of_subset_unitDisk hE1_B).2 (0, 1) (by norm_num); dsimp only [δ₁]; linarith
  have hs12_o_b : IsLittleO (E₁.s12 ^ 2 / E₁.s22) b := by
    have hs11_le : E₁.s11 ≤ a ^ 2 := by
      obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp E₁
      have h := hdec 0; rw [cosU_zero, sinU_zero] at h
      have hq : E₁.quadForm (1, 0) = E₁.s11 := by simp [quadForm]
      rw [hq] at h; rw [h]; have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith only [hb_pos, hba]
      nlinarith only [cosU_sq_add_sinU_sq T (0 - ψ), hb2, sq_nonneg (sinU T (0 - ψ))]
    have hdet_eq : E₁.det / E₁.s22 = R * w := by
      have hw_sq : w ^ 2 = E₁.s22 := by rw [hw_eq]; exact sqrtU_sq T E₁.s22_pos.le
      have hR_def : R = E₁.det / w ^ 3 := by dsimp only [R, curvRadius, w]; rw [cosU_pi_div_two, sinU_pi_div_two]
      rw [hR_def, ← hw_sq]; field_simp [hw_pos.ne']
    have hs12_eq : E₁.s12 ^ 2 / E₁.s22 = E₁.s11 - R * w := by
      rw [← hdet_eq]; have hd : E₁.s11 * E₁.s22 - E₁.s12 ^ 2 = E₁.det := rfl
      field_simp [E₁.s22_pos.ne']; linear_combination -hd
    refine ⟨hb_pos.ne', ?_⟩
    rw [isInfinitesimal_iff_lt]; intro ε hε
    rw [abs_div, abs_of_nonneg (div_nonneg (sq_nonneg _) E₁.s22_pos.le), abs_of_pos hb_pos, div_lt_iff₀ hb_pos]
    have h1 := (isInfinitesimal_iff_lt.mp ha2b) (ε / 4) (by positivity)
    have h2 := (isInfinitesimal_iff_lt.mp hR_inf) (ε / 4) (by positivity)
    rw [map_div₀, map_ofNat] at h1 h2
    have ha2_ub : a ^ 2 ≤ (1 + ofReal T ε / 4) * b := by
      have := (div_le_iff₀ hb_pos).mp (show a ^ 2 / b ≤ 1 + ofReal T ε / 4 by linarith [(abs_le.mp h1.le).2]); linarith
    have hR_lb : 1 - ofReal T ε / 4 ≤ R := by linarith [(abs_le.mp h2.le).1]
    have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
    have hRw : (1 - ofReal T ε / 4) * b ≤ R * w := by
      rcases le_total 0 (1 - ofReal T ε / 4) with hp | hn
      · exact le_trans (mul_le_mul_of_nonneg_left hw_ge_b hp) (mul_le_mul_of_nonneg_right hR_lb hw_pos.le)
      · have hR_pos : 0 ≤ R := div_nonneg E₁.det_pos.le (pow_nonneg (sqrtU_nonneg T _) 3)
        have : 0 ≤ R * w := mul_nonneg hR_pos hw_pos.le
        nlinarith only [hn, hb_pos, this]
    rw [hs12_eq]; nlinarith only [hs11_le, ha2_ub, hRw, hεT, hb_pos]
  set t := w - v.2
  have ht_bounds : 0 ≤ t ∧ t ≤ 2 * w := by
    have hneg_w : -w ≤ v.2 := by
      have h1 := dot_le_supportFn T E₁ hq_mem (0, -1)
      have hn : E₁.halfWidth (0, -1) = w := by dsimp only [w, halfWidth, quadForm]; congr 1; ring
      dsimp only [supportFn] at h1; rw [hn] at h1; dsimp only [v]; linarith
    exact ⟨by dsimp only [t]; linarith only [hv2_le_w], by dsimp only [t]; linarith only [hneg_w]⟩
  have hu_cart : (v.1 - (E₁.s12 / E₁.s22) * v.2) ^ 2 ≤ 2 * R * t - (R / w) * t ^ 2 := by
    have hq_eq : E₁.s22 / E₁.det * v.1 ^ 2 + 2 * (-E₁.s12 / E₁.det) * v.1 * v.2 + E₁.s11 / E₁.det * v.2 ^ 2 ≤ 1 := by
      simpa [toSet, ellipseSetU, v, hcx0] using hq_mem
    have hmul_det : E₁.s22 * v.1 ^ 2 - 2 * E₁.s12 * v.1 * v.2 + E₁.s11 * v.2 ^ 2 ≤ E₁.det := by
      have h1 := mul_le_mul_of_nonneg_right hq_eq E₁.det_pos.le
      have h2 : (E₁.s22 / E₁.det * v.1 ^ 2 + 2 * (-E₁.s12 / E₁.det) * v.1 * v.2 + E₁.s11 / E₁.det * v.2 ^ 2) * E₁.det =
          E₁.s22 * v.1 ^ 2 - 2 * E₁.s12 * v.1 * v.2 + E₁.s11 * v.2 ^ 2 := by field_simp [E₁.det_pos.ne']; ring
      linarith only [h1, h2]
    have hcomp : (E₁.s22 * v.1 - E₁.s12 * v.2) ^ 2 + E₁.det * v.2 ^ 2 ≤ E₁.s22 * E₁.det := by
      have hd : E₁.s11 * E₁.s22 - E₁.s12 ^ 2 = E₁.det := rfl
      have hid : (E₁.s22 * v.1 - E₁.s12 * v.2) ^ 2 + E₁.det * v.2 ^ 2 =
          E₁.s22 * (E₁.s22 * v.1 ^ 2 - 2 * E₁.s12 * v.1 * v.2 + E₁.s11 * v.2 ^ 2) := by linear_combination -v.2 ^ 2 * hd
      rw [hid]; exact mul_le_mul_of_nonneg_left hmul_det E₁.s22_pos.le
    have hw_sq : w ^ 2 = E₁.s22 := by rw [hw_eq]; exact sqrtU_sq T E₁.s22_pos.le
    have hR_def : R = E₁.det / w ^ 3 := by dsimp only [R, curvRadius, w]; rw [cosU_pi_div_two, sinU_pi_div_two]
    have hdiv := div_le_div_of_nonneg_right hcomp (pow_pos E₁.s22_pos 2).le
    have hlhs_eq : (E₁.s22 * v.1 - E₁.s12 * v.2) ^ 2 / E₁.s22 ^ 2 = (v.1 - (E₁.s12 / E₁.s22) * v.2) ^ 2 := by
      field_simp [E₁.s22_pos.ne']
    have hrhs_eq : (E₁.s22 * E₁.det - E₁.det * v.2 ^ 2) / E₁.s22 ^ 2 = 2 * R * t - (R / w) * t ^ 2 := by
      rw [hR_def, ← hw_sq]; dsimp only [t]; field_simp [hw_pos.ne']; ring
    rw [add_div] at hdiv; rw [← hlhs_eq, ← hrhs_eq]; linarith [show (E₁.s22 * E₁.det - E₁.det * v.2 ^ 2) / E₁.s22 ^ 2 =
      E₁.s22 * E₁.det / E₁.s22 ^ 2 - E₁.det * v.2 ^ 2 / E₁.s22 ^ 2 by ring]
  -- Deduce BOTH `δ₁ = o(b)` AND `t = o(b)` from `2 δ₁ + 2 t - (δ₁ + t)² - v.1² ≤ 24 η₁ b`!
  have hδ1_and_t : IsLittleO δ₁ b ∧ IsLittleO t b := by
    have hkey : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → δ₁ + (1 / (4 * b)) * t ^ 2 < ofReal T ε * b := fun ε hε hε1 => by
      have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
      have hR_lt := (isInfinitesimal_iff_lt.mp hR_inf) (ε / 100) (by positivity)
      have hη1_lt := (isInfinitesimal_iff_lt.mp hη1_inf) (ε / 100) (by positivity)
      have hb_lt := (isInfinitesimal_iff_lt.mp hb_inf) (1 / 100) (by norm_num)
      have hs12_lt := (isInfinitesimal_iff_lt.mp hs12_o_b.2) (ε ^ 2 / 40000) (by positivity)
      rw [abs_of_nonneg hη1_nn, map_div₀, map_ofNat] at hη1_lt
      rw [abs_of_pos hb_pos, map_div₀, map_one, map_ofNat] at hb_lt
      rw [abs_div, abs_of_nonneg (div_nonneg (sq_nonneg _) E₁.s22_pos.le), abs_of_pos hb_pos, div_lt_iff₀ hb_pos,
        map_div₀, map_pow, map_ofNat] at hs12_lt
      rw [map_div₀, map_ofNat] at hR_lt
      have hR_ub : R ≤ 1 + ofReal T ε / 100 := by linarith only [(abs_le.mp hR_lt.le).2]
      have hR_lb : 1 - ofReal T ε / 100 ≤ R := by linarith only [(abs_le.mp hR_lt.le).1]
      -- Bound `B := (s12/s22) * v.2`: `B² ≤ s12² / s22 < (ε² / 40000) b`!
      set A := v.1 - (E₁.s12 / E₁.s22) * v.2
      set B := (E₁.s12 / E₁.s22) * v.2
      have hB2 : B ^ 2 < (ofReal T ε ^ 2 / 40000) * b := by
        have hv2_sq : v.2 ^ 2 ≤ E₁.s22 := by
          have hw_sq : w ^ 2 = E₁.s22 := by rw [hw_eq]; exact sqrtU_sq T E₁.s22_pos.le
          rw [← hw_sq]; dsimp only [t] at ht_bounds; nlinarith only [ht_bounds.1, ht_bounds.2, hw_pos]
        have hB_le : B ^ 2 ≤ E₁.s12 ^ 2 / E₁.s22 := by
          dsimp only [B]; rw [mul_pow, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos E₁.s22_pos 2) E₁.s22_pos]
          have h1 := mul_le_mul_of_nonneg_left hv2_sq (sq_nonneg E₁.s12)
          have h2 := mul_le_mul_of_nonneg_right h1 E₁.s22_pos.le
          linarith only [h2, show E₁.s12 ^ 2 * E₁.s22 * E₁.s22 = E₁.s12 ^ 2 * E₁.s22 ^ 2 by ring]
        linarith only [hB_le, hs12_lt]
      -- `v.1² = (A + B)² ≤ (1 + ε/100) A² + (101/ε) B² ≤ (1 + ε/100) A² + (ε/200) b`!
      have hv1_ub : v.1 ^ 2 ≤ (1 + ofReal T ε / 100) * A ^ 2 + (ofReal T ε / 200) * b := by
        have hv1_eq : v.1 = A + B := by dsimp only [A, B]; ring
        have hAM : 2 * A * B ≤ (ofReal T ε / 100) * A ^ 2 + (100 / ofReal T ε) * B ^ 2 := by
          have hsq : 0 ≤ (ofReal T ε / 100 * A - 10 * B) ^ 2 := sq_nonneg _
          -- Multiply `hsq` by `100 / ε`? Even simpler: `(ε/100) * (2 A B) ≤ (ε/100)² A² + B²`!
          have hsq2 : 0 ≤ (ofReal T ε / 100 * A - B) ^ 2 := sq_nonneg _
          have h1 : 2 * (ofReal T ε / 100) * (A * B) ≤ (ofReal T ε / 100) ^ 2 * A ^ 2 + B ^ 2 := by nlinarith only [hsq2]
          have hdiv := div_le_div_of_nonneg_right h1 (show (0 : T.carrier) < ofReal T ε / 100 by positivity).le
          have hl : 2 * (ofReal T ε / 100) * (A * B) / (ofReal T ε / 100) = 2 * A * B := by field_simp [hεT.ne']
          have hr : ((ofReal T ε / 100) ^ 2 * A ^ 2 + B ^ 2) / (ofReal T ε / 100) =
              (ofReal T ε / 100) * A ^ 2 + (100 / ofReal T ε) * B ^ 2 := by field_simp [hεT.ne']
          linarith only [hdiv, hl, hr]
        have hB_term : (1 + 100 / ofReal T ε) * B ^ 2 ≤ (ofReal T ε / 200) * b := by
          have hε_le1T : ofReal T ε ≤ 1 := by have := (ofReal_le_iff T).mpr hε1; rwa [map_one] at this
          have h1 : 1 + 100 / ofReal T ε ≤ 101 / ofReal T ε := by
            have : (1 : T.carrier) ≤ 1 / ofReal T ε := by rw [le_div_iff₀ hεT, one_mul]; exact hε_le1T
            linarith only [this, show 101 / ofReal T ε = 1 / ofReal T ε + 100 / ofReal T ε by ring]
          have h2 : (1 + 100 / ofReal T ε) * B ^ 2 ≤ (101 / ofReal T ε) * ((ofReal T ε ^ 2 / 40000) * b) :=
            mul_le_mul h1 hB2.le (sq_nonneg B) (by positivity)
          have h3 : (101 / ofReal T ε) * ((ofReal T ε ^ 2 / 40000) * b) = (101 / 40000 : T.carrier) * ofReal T ε * b := by
            field_simp [hεT.ne']
          have h4 : 0 ≤ ofReal T ε * b := by positivity
          linarith only [h2, h3, h4]
        rw [hv1_eq]; nlinarith only [hAM, hB_term]
      -- Plug `hu_cart` into `hv1_ub`, and combine with `1 - (q_star.1² + q_star.2²) = 2 δ₁ + 2 t - (δ₁ + t)² - v.1² ≤ 24 η₁ b`!
      have hq_id : 1 - (q_star.1 ^ 2 + q_star.2 ^ 2) = 2 * δ₁ + 2 * t - (δ₁ + t) ^ 2 - v.1 ^ 2 := by
        have hq2 : q_star.2 = 1 - δ₁ - t := by dsimp only [t, v]; linarith only [hδ1_eq]
        rw [hq2]; dsimp only [v]; ring
      have hδ1_le_half : δ₁ ≤ 1 / 2 := by
        linarith only [hcy_ge_half, hδ1_eq, hw_pos]
      have h2δ_sub : δ₁ ≤ 2 * δ₁ - 2 * δ₁ ^ 2 := by nlinarith only [hδ1_nn, hδ1_le_half]
      have hδt_sq : (δ₁ + t) ^ 2 ≤ 2 * δ₁ ^ 2 + 2 * t ^ 2 := by nlinarith only [sq_nonneg (δ₁ - t)]
      have hε_le1T : ofReal T ε ≤ 1 := by have := (ofReal_le_iff T).mpr hε1; rwa [map_one] at this
      have ht_le4b : t ≤ 4 * b := by linarith only [ht_bounds.2, hw_le2b]
      have hR_over_w : (1 / (3 * b)) ≤ R / w := by
        rw [le_div_iff₀ hw_pos, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : T.carrier) < 3 * b)]
        nlinarith only [hR_lb, hε_le1T, hw_le2b, hb_pos]
      have h2t_err : 2 * t - (1 + ofReal T ε / 100) * (2 * R * t) ≥ -(ofReal T ε / 5) * b := by
        have h1 : (1 + ofReal T ε / 100) * R ≤ 1 + ofReal T ε / 40 := by nlinarith only [hR_ub, hεT, hε_le1T]
        have h2 : 2 * t * ((1 + ofReal T ε / 100) * R - 1) ≤ 2 * (4 * b) * (ofReal T ε / 40) := by
          have h3 : 2 * t * ((1 + ofReal T ε / 100) * R - 1) ≤ 2 * t * (ofReal T ε / 40) :=
            mul_le_mul_of_nonneg_left (by linarith only [h1]) (by linarith only [ht_bounds.1])
          have h4 : 2 * t * (ofReal T ε / 40) ≤ 2 * (4 * b) * (ofReal T ε / 40) :=
            mul_le_mul_of_nonneg_right (by linarith only [ht_le4b]) (by positivity)
          linarith only [h3, h4]
        linarith only [h2]
      have ht2_coeff : (1 / (4 * b)) * t ^ 2 ≤ (1 + ofReal T ε / 100) * (R / w) * t ^ 2 - 2 * t ^ 2 := by
        have h1 : (1 / (4 * b)) + 2 ≤ R / w := by
          have hb_sm : 2 ≤ 1 / (12 * b) := by
            rw [le_div_iff₀ (by positivity : (0 : T.carrier) < 12 * b)]; linarith only [hb_lt]
          have heq : (1 / (4 * b)) + 1 / (12 * b) = 1 / (3 * b) := by field_simp [hb_pos.ne']; ring
          linarith only [hR_over_w, hb_sm, heq]
        have h2 : (1 / (4 * b) + 2) * t ^ 2 ≤ (1 + ofReal T ε / 100) * (R / w) * t ^ 2 := by
          have h3 : (R / w) ≤ (1 + ofReal T ε / 100) * (R / w) := by
            have : 0 ≤ R / w := div_nonneg (by linarith only [hR_lb, hε_le1T]) hw_pos.le
            nlinarith only [this, hεT]
          exact mul_le_mul_of_nonneg_right (le_trans h1 h3) (sq_nonneg t)
        linarith only [h2]
      have hA_bound : (1 + ofReal T ε / 100) * A ^ 2 ≤ (1 + ofReal T ε / 100) * (2 * R * t - (R / w) * t ^ 2) :=
        mul_le_mul_of_nonneg_left hu_cart (by positivity)
      have h24η : 24 * η₁ * b < (24 / 100 : T.carrier) * ofReal T ε * b := by
        have := mul_lt_mul_of_pos_right hη1_lt hb_pos
        linarith only [this, show 24 * (ofReal T ε / 100 * b) = (24 / 100 : T.carrier) * ofReal T ε * b by ring]
      have hεb_pos : 0 < ofReal T ε * b := mul_pos hεT hb_pos
      linarith only [h1m_q, hq_id, h2δ_sub, hδt_sq, hv1_ub, hA_bound, h2t_err, ht2_coeff, h24η, hεb_pos]
    constructor
    · refine ⟨hb_pos.ne', ?_⟩
      rw [isInfinitesimal_iff_lt]; intro ε₀ hε₀
      set ε := min ε₀ 1
      have h := hkey ε (lt_min hε₀ one_pos) (min_le_right _ _)
      have hle : ofReal T ε ≤ ofReal T ε₀ := (ofReal_le_iff T).mpr (min_le_left _ _)
      rw [abs_div, abs_of_nonneg hδ1_nn, abs_of_pos hb_pos, div_lt_iff₀ hb_pos]
      have htnn : 0 ≤ (1 / (4 * b)) * t ^ 2 := by positivity
      exact lt_of_lt_of_le (by linarith only [h, htnn]) (mul_le_mul_of_nonneg_right hle hb_pos.le)
    · refine ⟨hb_pos.ne', ?_⟩
      rw [isInfinitesimal_iff_lt]; intro ε₀ hε₀
      set ε := min ε₀ 1
      have hε : 0 < ε := lt_min hε₀ one_pos
      have hε1 : ε ≤ 1 := min_le_right _ _
      have h := hkey (ε ^ 2 / 4) (by positivity) (by nlinarith only [hε, hε1])
      rw [map_div₀, map_pow, map_ofNat] at h
      have hsq : t ^ 2 < (ofReal T ε * b) ^ 2 := by
        have h1 : (1 / (4 * b)) * t ^ 2 < (ofReal T ε ^ 2 / 4) * b := by linarith only [h, hδ1_nn]
        have h2 := mul_lt_mul_of_pos_left h1 (show (0 : T.carrier) < 4 * b by positivity)
        have hl : 4 * b * ((1 / (4 * b)) * t ^ 2) = t ^ 2 := by field_simp [hb_pos.ne']
        have hr : 4 * b * ((ofReal T ε ^ 2 / 4) * b) = (ofReal T ε * b) ^ 2 := by ring
        linarith only [h2, hl, hr]
      have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
      have ht_lt : t < ofReal T ε * b := by
        have hpos_r : 0 ≤ ofReal T ε * b := by positivity
        nlinarith only [hsq, ht_bounds.1, hpos_r]
      have hle : ofReal T ε ≤ ofReal T ε₀ := (ofReal_le_iff T).mpr (min_le_left _ _)
      rw [abs_div, abs_of_nonneg ht_bounds.1, abs_of_pos hb_pos, div_lt_iff₀ hb_pos]
      exact lt_of_lt_of_le ht_lt (mul_le_mul_of_nonneg_right hle hb_pos.le)
  have hδ1_o_b : IsLittleO δ₁ b := hδ1_and_t.1
  have ht_o_b : IsLittleO t b := hδ1_and_t.2
  -- Deduce `q_star.1 = o(a)` (hence `p_star.1 = o(a)` and `p_star.1² = o(b)`)!
  have hp1_o_sqrtb : IsLittleO p_star.1 a := by
    have hv1_o_a : IsLittleO v.1 a := by
      refine ⟨ha_pos.ne', ?_⟩
      rw [isInfinitesimal_iff_lt]; intro ε hε
      rw [abs_div, abs_of_pos ha_pos, div_lt_iff₀ ha_pos]
      have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
      have ht_lt := (isInfinitesimal_iff_lt.mp ht_o_b.2) (ε ^ 2 / 32) (by positivity)
      have hs12_lt := (isInfinitesimal_iff_lt.mp hs12_o_b.2) (ε ^ 2 / 32) (by positivity)
      rw [abs_div, abs_of_nonneg ht_bounds.1, abs_of_pos hb_pos, div_lt_iff₀ hb_pos, map_div₀, map_pow, map_ofNat] at ht_lt
      rw [abs_div, abs_of_nonneg (div_nonneg (sq_nonneg _) E₁.s22_pos.le), abs_of_pos hb_pos, div_lt_iff₀ hb_pos,
        map_div₀, map_pow, map_ofNat] at hs12_lt
      have hR_le2 : R ≤ 2 := by
        have h := (isInfinitesimal_iff_lt.mp hR_inf) 1 one_pos; rw [map_one] at h; linarith only [(abs_le.mp h.le).2]
      have hR_nn : 0 ≤ R := div_nonneg E₁.det_pos.le (pow_nonneg (sqrtU_nonneg T _) 3)
      have hA2 : (v.1 - (E₁.s12 / E₁.s22) * v.2) ^ 2 ≤ 4 * t := by
        have htnn : 0 ≤ (R / w) * t ^ 2 := mul_nonneg (div_nonneg hR_nn hw_pos.le) (sq_nonneg t)
        nlinarith only [hu_cart, hR_le2, ht_bounds.1, htnn]
      have hB2 : ((E₁.s12 / E₁.s22) * v.2) ^ 2 ≤ E₁.s12 ^ 2 / E₁.s22 := by
        have hv2_sq : v.2 ^ 2 ≤ E₁.s22 := by
          have hw_sq : w ^ 2 = E₁.s22 := by rw [hw_eq]; exact sqrtU_sq T E₁.s22_pos.le
          rw [← hw_sq]; dsimp only [t] at ht_bounds; nlinarith only [ht_bounds.1, ht_bounds.2, hw_pos]
        rw [mul_pow, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos E₁.s22_pos 2) E₁.s22_pos]
        have h1 := mul_le_mul_of_nonneg_left hv2_sq (sq_nonneg E₁.s12)
        have h2 := mul_le_mul_of_nonneg_right h1 E₁.s22_pos.le
        linarith only [h2, show E₁.s12 ^ 2 * E₁.s22 * E₁.s22 = E₁.s12 ^ 2 * E₁.s22 ^ 2 by ring]
      have hv1_sq : v.1 ^ 2 ≤ 2 * (v.1 - (E₁.s12 / E₁.s22) * v.2) ^ 2 + 2 * ((E₁.s12 / E₁.s22) * v.2) ^ 2 := by
        nlinarith only [sq_nonneg ((v.1 - (E₁.s12 / E₁.s22) * v.2) - (E₁.s12 / E₁.s22) * v.2)]
      have hb_le2a2 : b ≤ 2 * a ^ 2 := by
        have h := (isInfinitesimal_iff_lt.mp ha2b) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h
        have hle' : (1 / 2 : T.carrier) ≤ a ^ 2 / b := by linarith only [(abs_le.mp h.le).1]
        have := (le_div_iff₀ hb_pos).mp hle'; linarith only [this]
      have hsq : v.1 ^ 2 < (ofReal T ε * a) ^ 2 := by
        have h4 : (ofReal T ε * a) ^ 2 = ofReal T ε ^ 2 * a ^ 2 := by ring
        rw [h4]; nlinarith only [hv1_sq, hA2, hB2, ht_lt, hs12_lt, hb_le2a2, ha_pos, hεT]
      have hpos_r : 0 ≤ ofReal T ε * a := mul_nonneg hεT.le ha_pos.le
      nlinarith only [hsq, sq_abs v.1, abs_nonneg v.1, hpos_r]
    have hp1_eq : p_star.1 = (1 + 2 * η₁) * v.1 := by rw [hp_eq]; dsimp only [v]; ring
    rw [hp1_eq]; refine ⟨ha_pos.ne', ?_⟩
    have heq : (1 + 2 * η₁) * v.1 / a = (v.1 / a) * (1 + 2 * η₁) := by ring
    rw [heq]; exact hv1_o_a.2.mul_finite ⟨3, by rw [abs_of_pos (by linarith only [hη1_nn]), map_ofNat]; linarith only [hη1_le1]⟩
  have hp2_ge_half : (1 / 2 : T.carrier) ≤ p_star.2 := by
    have h1 : p_star.2 = (1 - δ₁ - t) + 2 * η₁ * (w - t) := by
      rw [hp_eq]; dsimp only [v, t]; linarith only [hδ1_eq]
    have hδ_lt := (isInfinitesimal_iff_lt.mp hδ1_o_b.2) 1 one_pos
    have ht_lt := (isInfinitesimal_iff_lt.mp ht_o_b.2) 1 one_pos
    have hb_sm := (isInfinitesimal_iff_lt.mp hb_inf) (1 / 16) (by norm_num)
    rw [abs_div, abs_of_nonneg hδ1_nn, abs_of_pos hb_pos, map_one, div_lt_one hb_pos] at hδ_lt
    rw [abs_div, abs_of_nonneg ht_bounds.1, abs_of_pos hb_pos, map_one, div_lt_one hb_pos] at ht_lt
    rw [abs_of_pos hb_pos, map_div₀, map_one, map_ofNat] at hb_sm
    nlinarith only [h1, hδ_lt, ht_lt, hb_sm, hη1_nn, hη1_le1, ht_bounds.2, hw_le2b]
  exact ⟨ha_inf, ha2b, ha2_le2b, hδ1_o_b, hp1_o_sqrtb, hp_le_1p, hp2_ge_half⟩

/-- Step 2b helper 1: Given `p ∉ F₂.toSet`, produce a separating unit normal `ug`
with `ug.1 ^ 2 + ug.2 ^ 2 = 1` and `F₂.supportFn ug < ug.1 * p.1 + ug.2 * p.2`. -/
private lemma step2b_sep_unit {T : UltraTree} {F₂ : ShapeEllipseU T} {p : T.carrier × T.carrier}
    (hp_not : p ∉ F₂.toSet) :
    ∃ ug : T.carrier × T.carrier,
      ug.1 ^ 2 + ug.2 ^ 2 = 1 ∧ F₂.supportFn ug < ug.1 * p.1 + ug.2 * p.2 := by
  let dx := p.1 - F₂.cx; let dy := p.2 - F₂.cy
  let gx := F₂.s22 * dx - F₂.s12 * dy; let gy := -F₂.s12 * dx + F₂.s11 * dy
  have hQ_gt1 : 1 < F₂.s22 / F₂.det * dx ^ 2 + 2 * (-F₂.s12 / F₂.det) * dx * dy + F₂.s11 / F₂.det * dy ^ 2 := by
    by_contra hle; push Not at hle; exact hp_not hle
  have hgd_eq : gx * dx + gy * dy = F₂.det * (F₂.s22 / F₂.det * dx ^ 2 + 2 * (-F₂.s12 / F₂.det) * dx * dy + F₂.s11 / F₂.det * dy ^ 2) := by
    dsimp only [gx, gy]; field_simp [F₂.det_pos.ne']; ring
  have hgd_pos : F₂.det < gx * dx + gy * dy := by rw [hgd_eq]; nlinarith only [hQ_gt1, F₂.det_pos]
  have hg_ne : gx ^ 2 + gy ^ 2 ≠ 0 := by
    intro h0
    have hgx0 : gx = 0 := by nlinarith only [h0, sq_nonneg gx, sq_nonneg gy]
    have hgy0 : gy = 0 := by nlinarith only [h0, sq_nonneg gx, sq_nonneg gy]
    rw [hgx0, hgy0] at hgd_pos; linarith only [hgd_pos, F₂.det_pos]
  let rg := sqrtU T (gx ^ 2 + gy ^ 2)
  have hrg_pos : 0 < rg := sqrtU_pos T (lt_of_le_of_ne (add_nonneg (sq_nonneg gx) (sq_nonneg gy)) (Ne.symm hg_ne))
  have hrg_sq : rg ^ 2 = gx ^ 2 + gy ^ 2 := sqrtU_sq T (add_nonneg (sq_nonneg gx) (sq_nonneg gy))
  refine ⟨(gx / rg, gy / rg), ?_, ?_⟩
  · have hxy : gx ^ 2 + gy ^ 2 = rg ^ 2 := hrg_sq.symm
    field_simp [hrg_pos.ne']; exact hxy
  · have hq_g : F₂.quadForm (gx, gy) = F₂.det * (gx * dx + gy * dy) := by
      have hd : F₂.s11 * F₂.s22 - F₂.s12 ^ 2 = F₂.det := rfl
      dsimp only [quadForm, gx, gy]; linear_combination (F₂.s22 * dx ^ 2 - 2 * F₂.s12 * dx * dy + F₂.s11 * dy ^ 2) * hd
    have hq_ug : F₂.quadForm (gx / rg, gy / rg) = F₂.det * (gx * dx + gy * dy) / rg ^ 2 := by
      dsimp only [quadForm]; rw [← hq_g]; dsimp only [quadForm]; field_simp [hrg_pos.ne']
    have hdot_ug : (gx / rg) * dx + (gy / rg) * dy = (gx * dx + gy * dy) / rg := by ring
    have hw_lt : F₂.halfWidth (gx / rg, gy / rg) < (gx * dx + gy * dy) / rg := by
      have hsq : F₂.quadForm (gx / rg, gy / rg) < ((gx * dx + gy * dy) / rg) ^ 2 := by
        rw [hq_ug, div_pow, div_lt_div_iff_of_pos_right (pow_pos hrg_pos 2)]
        have hpos_gd : 0 < gx * dx + gy * dy := lt_trans F₂.det_pos hgd_pos
        nlinarith only [hgd_pos, hpos_gd]
      have hsr := sqrtU_le_sqrtU T hsq.le
      have hpos_r : 0 < (gx * dx + gy * dy) / rg := div_pos (lt_trans F₂.det_pos hgd_pos) hrg_pos
      rw [sqrtU_sq_eq_abs, abs_of_pos hpos_r] at hsr
      have hne_w : F₂.halfWidth (gx / rg, gy / rg) ≠ (gx * dx + gy * dy) / rg := by
        intro heq; have h1 := congrArg (· ^ 2) heq
        rw [show F₂.halfWidth (gx / rg, gy / rg) ^ 2 = F₂.quadForm (gx / rg, gy / rg) from
          sqrtU_sq T (quadForm_nonneg T F₂ (gx / rg, gy / rg))] at h1
        linarith only [hsq, h1]
      exact lt_of_le_of_ne hsr hne_w
    dsimp only [supportFn]
    have hsplit : (gx / rg) * p.1 + (gy / rg) * p.2 - (F₂.cx * (gx / rg) + F₂.cy * (gy / rg)) =
        (gx / rg) * dx + (gy / rg) * dy := by
      dsimp only [dx, dy]; ring
    linarith only [hw_lt, hdot_ug, hsplit]

/-- Step 2b helper 2 (opaque variables): control `F₂.supportFn (u1, u2) - 1 = o(b)`,
`u1 = o(a)`, and `0 < u2` from the separating unit normal. -/
private lemma step2b_ug_control {T : UltraTree} {F₂ : ShapeEllipseU T}
    {a b p1 p2 u1 u2 η₁ : T.carrier}
    (ha_pos : 0 < a) (hb_pos : 0 < b)
    (ha_inf : IsInfinitesimal a) (ha2b : IsInfinitesimal (a ^ 2 / b - 1))
    (hη1_nn : 0 ≤ η₁) (hη1_inf : IsInfinitesimal η₁)
    (hp1_o_a : IsLittleO p1 a) (hp_le_1p : p1 ^ 2 + p2 ^ 2 ≤ 1 + 24 * η₁ * b)
    (hp2_ge_half : (1 / 2 : T.carrier) ≤ p2)
    (hug_unit : u1 ^ 2 + u2 ^ 2 = 1)
    (hF2_ug_ge1 : 1 ≤ F₂.supportFn (u1, u2))
    (hsep_ug : F₂.supportFn (u1, u2) < u1 * p1 + u2 * p2) :
    IsLittleO (F₂.supportFn (u1, u2) - 1) b ∧ IsLittleO u1 a ∧ 0 < u2 := by
  have hdot_le_norm : u1 * p1 + u2 * p2 ≤ 1 + 12 * η₁ * b := by
    have hCS : (u1 * p1 + u2 * p2) ^ 2 ≤ (u1 ^ 2 + u2 ^ 2) * (p1 ^ 2 + p2 ^ 2) := by
      nlinarith only [sq_nonneg (u1 * p2 - u2 * p1)]
    rw [hug_unit, one_mul] at hCS
    have hsq : (u1 * p1 + u2 * p2) ^ 2 ≤ (1 + 12 * η₁ * b) ^ 2 := by
      nlinarith only [hCS, hp_le_1p, sq_nonneg (12 * η₁ * b)]
    have hpos : 0 ≤ 1 + 12 * η₁ * b := add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) hη1_nn) hb_pos.le)
    nlinarith only [hsq, hpos]
  have hF2_ug_o_b : IsLittleO (F₂.supportFn (u1, u2) - 1) b := by
    refine ⟨hb_pos.ne', ?_⟩
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have h := (isInfinitesimal_iff_lt.mp hη1_inf) (ε / 12) (div_pos hε (by norm_num))
    rw [abs_of_nonneg hη1_nn, map_div₀, map_ofNat] at h
    rw [abs_div, abs_of_nonneg (by linarith only [hF2_ug_ge1]), abs_of_pos hb_pos, div_lt_iff₀ hb_pos]
    have h1 : 12 * η₁ * b < ofReal T ε * b := by nlinarith only [h, hb_pos]
    linarith only [hsep_ug, hdot_le_norm, h1]
  have hp2_le : p2 ≤ 1 + 12 * η₁ * b := by
    have hsq : p2 ^ 2 ≤ (1 + 12 * η₁ * b) ^ 2 := by nlinarith only [hp_le_1p, sq_nonneg p1, sq_nonneg (12 * η₁ * b)]
    have hpos : 0 ≤ 1 + 12 * η₁ * b := add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) hη1_nn) hb_pos.le)
    nlinarith only [hsq, hpos]
  have hug1_o_a : IsLittleO u1 a := by
    refine ⟨ha_pos.ne', ?_⟩
    rw [isInfinitesimal_iff_lt]; intro ε₀ hε₀
    set ε := min ε₀ 1
    have hε : 0 < ε := lt_min hε₀ one_pos
    have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
    have hle : ofReal T ε ≤ ofReal T ε₀ := (ofReal_le_iff T).mpr (min_le_left _ _)
    have hp1_lt := (isInfinitesimal_iff_lt.mp hp1_o_a.2) (ε / 16) (div_pos hε (by norm_num))
    have hη1_lt := (isInfinitesimal_iff_lt.mp hη1_inf) (ε ^ 2 / 256) (div_pos (pow_pos hε 2) (by norm_num))
    rw [abs_div, abs_of_pos ha_pos, div_lt_iff₀ ha_pos, map_div₀, map_ofNat] at hp1_lt
    rw [abs_of_nonneg hη1_nn, map_div₀, map_pow, map_ofNat] at hη1_lt
    have ha2_lb : (1 / 2 : T.carrier) * b ≤ a ^ 2 := by
      have h := (isInfinitesimal_iff_lt.mp ha2b) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h
      have hle' : (1 / 2 : T.carrier) ≤ a ^ 2 / b := by linarith only [(abs_le.mp h.le).1]
      have := (le_div_iff₀ hb_pos).mp hle'; linarith only [this]
    have hug2_le : u2 ≤ 1 - (1 / 2 : T.carrier) * u1 ^ 2 := by
      have h1 : (1 - u2) * (1 + u2) = u1 ^ 2 := by linear_combination -hug_unit
      have hu2_le1 : u2 ≤ 1 := by nlinarith only [hug_unit, sq_nonneg u1]
      nlinarith only [h1, hu2_le1, sq_nonneg u2]
    have h1 : 1 < |u1| * |p1| + p2 * (1 - (1 / 2 : T.carrier) * u1 ^ 2) := by
      have h_abs : u1 * p1 ≤ |u1| * |p1| := by have := le_abs_self (u1 * p1); rwa [abs_mul] at this
      have h_m : u2 * p2 ≤ p2 * (1 - (1 / 2 : T.carrier) * u1 ^ 2) := by
        have := mul_le_mul_of_nonneg_left hug2_le (show 0 ≤ p2 by linarith only [hp2_ge_half]); linarith only [this]
      linarith only [hF2_ug_ge1, hsep_ug, h_abs, h_m]
    have h2 : (1 / 4 : T.carrier) * u1 ^ 2 < |u1| * (ofReal T ε / 16 * a) + 12 * η₁ * b := by
      have hm : |u1| * |p1| ≤ |u1| * (ofReal T ε / 16 * a) := mul_le_mul_of_nonneg_left hp1_lt.le (abs_nonneg _)
      nlinarith only [h1, hm, hp2_ge_half, hp2_le, sq_nonneg u1]
    have hAM : |u1| * (ofReal T ε / 16 * a) ≤ (1 / 8 : T.carrier) * u1 ^ 2 + (ofReal T ε ^ 2 / 128) * a ^ 2 := by
      have hsq : 0 ≤ (|u1| - ofReal T ε / 4 * a) ^ 2 := sq_nonneg _
      nlinarith only [hsq, sq_abs u1]
    have h12η : 12 * η₁ * b < (12 / 256 : T.carrier) * ofReal T ε ^ 2 * (2 * a ^ 2) := by
      have h1' : 12 * η₁ * b < 12 * (ofReal T ε ^ 2 / 256) * b := by nlinarith only [hη1_lt, hb_pos]
      have h2' : 12 * (ofReal T ε ^ 2 / 256) * b ≤ 12 * (ofReal T ε ^ 2 / 256) * (2 * a ^ 2) :=
        mul_le_mul_of_nonneg_left (show b ≤ 2 * a ^ 2 by linarith only [ha2_lb])
          (show (0 : T.carrier) ≤ 12 * (ofReal T ε ^ 2 / 256) from
            mul_nonneg (by norm_num) (div_nonneg (sq_nonneg (ofReal T ε)) (by norm_num)))
      linarith only [h1', h2']
    have hsq : u1 ^ 2 < (ofReal T ε * a) ^ 2 := by
      have h4 : (ofReal T ε * a) ^ 2 = ofReal T ε ^ 2 * a ^ 2 := by ring
      rw [h4]; nlinarith only [h2, hAM, h12η, ha_pos, hεT]
    rw [abs_div, abs_of_pos ha_pos, div_lt_iff₀ ha_pos]
    have hpos_r : 0 ≤ ofReal T ε * a := mul_nonneg hεT.le ha_pos.le
    have hlt : |u1| < ofReal T ε * a := by nlinarith only [hsq, sq_abs u1, abs_nonneg u1, hpos_r]
    exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hle ha_pos.le)
  have hug2_pos : 0 < u2 := by
    have h1 := (isInfinitesimal_iff_lt.mp hug1_o_a.2) 1 one_pos
    have ha_sm := (isInfinitesimal_iff_lt.mp ha_inf) (1 / 4) (by norm_num)
    rw [abs_div, abs_of_pos ha_pos, map_one, div_lt_one ha_pos] at h1
    rw [abs_of_pos ha_pos, map_div₀, map_one, map_ofNat] at ha_sm
    have hp1_sm := (isInfinitesimal_iff_lt.mp hp1_o_a.2) 1 one_pos
    rw [abs_div, abs_of_pos ha_pos, map_one, div_lt_one ha_pos] at hp1_sm
    have habs : |u1 * p1| ≤ 1 / 16 := by
      rw [abs_mul]; nlinarith only [h1, ha_sm, hp1_sm, abs_nonneg u1, abs_nonneg p1]
    have : 0 < u2 * p2 := by linarith only [hF2_ug_ge1, hsep_ug, (abs_le.mp habs).2]
    nlinarith only [this, hp2_ge_half]
  exact ⟨hF2_ug_o_b, hug1_o_a, hug2_pos⟩

/-- Step 2b helper 3 (opaque variables): integrate `nearDisk_deriv2_ultra` from `θ_*` to `π/2`
to prove `F₂.supportFn (0, 1) - 1 = o(b)`. -/
private lemma step2b_F2_north_o_b {T : UltraTree} {F₂ : ShapeEllipseU T}
    {a b u1 u2 η₃ : T.carrier}
    (ha_pos : 0 < a) (hb_pos : 0 < b) (ha2_le2b : a ^ 2 ≤ 2 * b)
    (hB_F2 : (unitDisk T).toSet ⊆ F₂.toSet)
    (hη3_nn : 0 ≤ η₃) (hη3_inf : IsInfinitesimal η₃) (hF2_nd : F₂.nearDisk η₃)
    (hug_unit : u1 ^ 2 + u2 ^ 2 = 1) (hug2_pos : 0 < u2)
    (hF2_ug_ge1 : 1 ≤ F₂.supportFn (u1, u2))
    (hF2_ug_o_b : IsLittleO (F₂.supportFn (u1, u2) - 1) b)
    (hug1_o_a : IsLittleO u1 a) :
    IsLittleO (F₂.supportFn (0, 1) - 1) b := by
  have hδu_ex : ∃ δ_u : T.carrier, cosU T δ_u = u2 ∧ sinU T δ_u = u1 ∧ |δ_u| ≤ 2 * |u1| := by
    obtain ⟨δ_u, hlo, hhi, hcd, hsd⟩ := exists_cosU_sinU_Icc T (u2, u1) (by linarith only [hug_unit])
    have hδ_half : |δ_u| ≤ piU T / 2 := by
      by_contra hgt; push Not at hgt
      have hcos_np : ∀ (T' : UltraTree) (x : T'.carrier), piU T' / 2 < |x| → |x| ≤ piU T' → cosU T' x ≤ 0 := by
        intro T'
        induction T' with
        | real =>
            intro (x : ℝ) hx1 hx2
            change Real.pi / 2 < |x| at hx1; change |x| ≤ Real.pi at hx2; change Real.cos x ≤ 0
            rw [← Real.cos_abs]
            exact Real.cos_nonpos_of_pi_div_two_le_of_le hx1.le (by linarith [Real.pi_pos])
        | ultra F U ih =>
            intro x hx1 hx2
            obtain ⟨fx, rfl⟩ := exists_mkU x
            simp only [piU, ofReal_ultra, mkU_div, mkU_ofNat, mkU_abs, mkU_lt_iff, mkU_le_iff] at hx1 hx2
            simp only [cosU, lift1_ultra, mkU_zero, mkU_le_iff]
            exact (hx1.and hx2).mono fun n ⟨h1, h2⟩ => ih n (fx n) h1 h2
      have := hcos_np T δ_u hgt (abs_le.mpr ⟨hlo, hhi⟩); linarith only [this, hcd, hug2_pos]
    have hhalf_sin : ∀ (T' : UltraTree) (x : T'.carrier), |x| ≤ piU T' / 2 → (1 / 2 : T'.carrier) * |x| ≤ |sinU T' x| := by
      intro T'
      induction T' with
      | real =>
          intro (x : ℝ) hx
          change |x| ≤ Real.pi / 2 at hx; change (1 / 2 : ℝ) * |x| ≤ |Real.sin x|
          have h1 := Real.mul_le_sin (abs_nonneg x) hx
          have h2 : (1 / 2 : ℝ) ≤ 2 / Real.pi := by rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
          have hsin_nn : 0 ≤ Real.sin |x| := le_trans (mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) (abs_nonneg x)) h1
          have habs_sin : |Real.sin x| = Real.sin |x| := by
            rcases le_total 0 x with hx0 | hx0
            · rw [abs_of_nonneg hx0] at hsin_nn ⊢; exact abs_of_nonneg hsin_nn
            · rw [abs_of_nonpos hx0] at hsin_nn ⊢; rw [Real.sin_neg] at hsin_nn ⊢
              rw [← abs_neg, abs_of_nonneg hsin_nn]
          rw [habs_sin]; nlinarith [h1, h2, abs_nonneg x]
      | ultra F U ih =>
          intro x hx
          obtain ⟨fx, rfl⟩ := exists_mkU x
          simp only [piU, ofReal_ultra, mkU_div, mkU_ofNat, mkU_abs, mkU_le_iff] at hx
          simp only [sinU, lift1_ultra, mkU_mul, mkU_div, mkU_one, mkU_ofNat, mkU_abs, mkU_le_iff]
          exact hx.mono fun n hn => ih n (fx n) hn
    have hlb := hhalf_sin T δ_u hδ_half; rw [hsd] at hlb
    exact ⟨δ_u, hcd, hsd, by linarith only [hlb]⟩
  obtain ⟨δ_u, hcδ, hsδ, hδ_le⟩ := hδu_ex
  let θ_star := piU T / 2 - δ_u
  have hθs_eq : (cosU T θ_star, sinU T θ_star) = (u1, u2) := by
    dsimp only [θ_star]; ext
    · rw [cosU_sub, cosU_pi_div_two, sinU_pi_div_two, hsδ]; ring
    · rw [sinU_sub, cosU_pi_div_two, sinU_pi_div_two, hcδ]; ring
  have hη3_sm : η₃ ≤ (1 / 40 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hη3_inf) (1 / 40) (by norm_num)
    rw [abs_of_nonneg hη3_nn, map_div₀, map_one, map_ofNat] at h; exact h.le
  let sc := (1 + η₃)⁻¹
  have h1p3_pos : (0 : T.carrier) < 1 + η₃ := by linarith only [hη3_nn]
  have hsc_pos : 0 < sc := inv_pos.mpr h1p3_pos
  have hsc_ge : (1 / 2 : T.carrier) ≤ sc := by dsimp only [sc]; rw [one_div, inv_le_inv₀ two_pos h1p3_pos]; linarith only [hη3_sm]
  have hdet_sc : sc * sc - 0 * 0 ≠ 0 := by
    have hsq : sc * sc - 0 * 0 = sc ^ 2 := by ring
    rw [hsq]; exact pow_ne_zero 2 hsc_pos.ne'
  let U_s := (unitDisk T).affineMap sc 0 0 sc 0 0 hdet_sc
  let F_s := F₂.affineMap sc 0 0 sc 0 0 hdet_sc
  have hsf_sc : ∀ (e : ShapeEllipseU T) (θ : T.carrier), (e.affineMap sc 0 0 sc 0 0 hdet_sc).supportTheta θ = sc * e.supportTheta θ := fun e θ => by
    dsimp only [supportTheta, supportFn, halfWidth, quadForm, affineMap]
    simp only [zero_mul, mul_zero, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0)]
    have h1 : e.s11 * sc ^ 2 * cosU T θ ^ 2 + 2 * (e.s12 * (sc * sc)) * cosU T θ * sinU T θ + e.s22 * sc ^ 2 * sinU T θ ^ 2 =
        sc ^ 2 * (e.s11 * cosU T θ ^ 2 + 2 * e.s12 * cosU T θ * sinU T θ + e.s22 * sinU T θ ^ 2) := by ring
    rw [h1, sqrtU_mul T (sq_nonneg sc), sqrtU_sq_eq_abs, abs_of_pos hsc_pos]; ring
  have hFs_subB : F_s.toSet ⊆ unitDisk2DU T := by
    rw [← unitDisk_toSet, subset_iff_supportTheta_le]; intro θ
    dsimp only [F_s]; rw [unitDisk_supportTheta, hsf_sc]
    have h1 := (abs_le.mp (hF2_nd θ)).2
    rw [show sc * F₂.supportTheta θ = F₂.supportTheta θ / (1 + η₃) by dsimp only [sc]; rw [div_eq_mul_inv, mul_comm],
      div_le_one h1p3_pos]
    linarith only [h1]
  have hUs_nd : U_s.nearDisk (2 * η₃) := fun θ => by
    dsimp only [U_s]; rw [hsf_sc, unitDisk_supportTheta, mul_one]
    have heq : sc - 1 = -η₃ / (1 + η₃) := by dsimp only [sc]; field_simp [h1p3_pos.ne']; ring
    rw [heq, abs_div, abs_neg, abs_of_nonneg hη3_nn, abs_of_pos h1p3_pos, div_le_iff₀ h1p3_pos]; nlinarith only [hη3_nn]
  have hFs_nd : F_s.nearDisk (2 * η₃) := fun θ => by
    dsimp only [F_s]; rw [hsf_sc]; have h1 := abs_le.mp (hF2_nd θ)
    have heq : sc * F₂.supportTheta θ - 1 = (F₂.supportTheta θ - 1 - η₃) / (1 + η₃) := by
      dsimp only [sc]; field_simp [h1p3_pos.ne']; ring
    rw [heq, abs_div, abs_of_pos h1p3_pos, div_le_iff₀ h1p3_pos]
    have hnum : |F₂.supportTheta θ - 1 - η₃| ≤ 2 * η₃ := by rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hη3_nn]
    nlinarith only [hnum, hη3_nn]
  have hlip := (nearDisk_deriv2_ultra T U_s F_s (2 * η₃) (by linarith only [hη3_nn]) (by linarith only [hη3_sm])
    ((affineMap_subset_iff _ _ _ _ _ _ _ _ _).mpr hB_F2) hFs_subB hUs_nd hFs_nd).2.2 θ_star (piU T / 2)
  dsimp only [U_s, F_s] at hlip
  rw [hsf_sc, hsf_sc, hsf_sc, hsf_sc, unitDisk_supportTheta, unitDisk_supportTheta, ← mul_sub, ← mul_sub] at hlip
  have hF2_N_nn : 0 ≤ F₂.supportFn (0, 1) - 1 := by
    have h1 := (subset_iff_supportFn_le T (unitDisk T) F₂).mp hB_F2 (0, 1)
    have hu : (unitDisk T).supportFn (0, 1) = 1 := by
      dsimp only [unitDisk, supportFn, halfWidth, quadForm]
      simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, zero_pow (by norm_num : 2 ≠ 0), one_pow, sqrtU_one]
    linarith only [h1, hu]
  have hsupN_eq : F₂.supportTheta (piU T / 2) = F₂.supportFn (0, 1) := by dsimp only [supportTheta]; rw [cosU_pi_div_two, sinU_pi_div_two]
  have hsupS_eq : F₂.supportTheta θ_star = F₂.supportFn (u1, u2) := by dsimp only [supportTheta]; rw [hθs_eq]
  rw [hsupN_eq, hsupS_eq] at hlip
  have hdiff_θ : |piU T / 2 - θ_star| = |δ_u| := by dsimp only [θ_star]; rw [sub_sub_cancel]
  rw [hdiff_θ] at hlip
  have hsqrt_le : sqrtU T (sc * (F₂.supportFn (0, 1) - 1)) ≤
      sqrtU T (sc * (F₂.supportFn (u1, u2) - 1)) + sqrtU T (5 * (2 * η₃)) * (2 * |u1|) := by
    have h1 := (abs_sub_le_iff.mp hlip).1
    have h2 := mul_le_mul_of_nonneg_left hδ_le (sqrtU_nonneg T (5 * (2 * η₃)))
    linarith only [h1, h2]
  refine ⟨hb_pos.ne', ?_⟩
  rw [isInfinitesimal_iff_lt]; intro ε hε
  rw [abs_div, abs_of_nonneg hF2_N_nn, abs_of_pos hb_pos, div_lt_iff₀ hb_pos]
  have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
  have hF2_lt := (isInfinitesimal_iff_lt.mp hF2_ug_o_b.2) (ε / 16) (div_pos hε (by norm_num))
  rw [abs_div, abs_of_nonneg (by linarith only [hF2_ug_ge1]), abs_of_pos hb_pos, div_lt_iff₀ hb_pos, map_div₀, map_ofNat] at hF2_lt
  have hug1_lt := (isInfinitesimal_iff_lt.mp hug1_o_a.2) 1 one_pos
  rw [abs_div, abs_of_pos ha_pos, map_one, div_lt_one ha_pos] at hug1_lt
  have hη3_lt := (isInfinitesimal_iff_lt.mp hη3_inf) (ε / 640) (div_pos hε (by norm_num))
  rw [abs_of_nonneg hη3_nn, map_div₀, map_ofNat] at hη3_lt
  have hsc_le1 : sc ≤ 1 := by dsimp only [sc]; exact inv_le_one_of_one_le₀ (by linarith only [hη3_nn])
  have hsq_le : sc * (F₂.supportFn (0, 1) - 1) ≤
      2 * (sc * (F₂.supportFn (u1, u2) - 1)) + 2 * (10 * η₃ * (4 * u1 ^ 2)) := by
    have h1 := pow_le_pow_left₀ (sqrtU_nonneg T _) hsqrt_le 2
    rw [sqrtU_sq T (mul_nonneg hsc_pos.le hF2_N_nn)] at h1
    have h2 : (sqrtU T (sc * (F₂.supportFn (u1, u2) - 1)) + sqrtU T (5 * (2 * η₃)) * (2 * |u1|)) ^ 2 ≤
        2 * sqrtU T (sc * (F₂.supportFn (u1, u2) - 1)) ^ 2 + 2 * (sqrtU T (5 * (2 * η₃)) * (2 * |u1|)) ^ 2 := by
      nlinarith only [sq_nonneg (sqrtU T (sc * (F₂.supportFn (u1, u2) - 1)) - sqrtU T (5 * (2 * η₃)) * (2 * |u1|))]
    rw [sqrtU_sq T (mul_nonneg hsc_pos.le (by linarith only [hF2_ug_ge1])), mul_pow, sqrtU_sq T (by linarith only [hη3_nn]), mul_pow, sq_abs] at h2
    have h3 : 5 * (2 * η₃) * (2 ^ 2 * u1 ^ 2) = 10 * η₃ * (4 * u1 ^ 2) := by ring
    linarith only [h1, h2, h3]
  have hterm1 : 2 * (sc * (F₂.supportFn (u1, u2) - 1)) ≤ (ofReal T ε / 8) * b := by
    have : sc * (F₂.supportFn (u1, u2) - 1) ≤ F₂.supportFn (u1, u2) - 1 := by
      have hsub : 0 ≤ F₂.supportFn (u1, u2) - 1 := by linarith only [hF2_ug_ge1]
      nlinarith only [hsc_le1, hsub]
    linarith only [this, hF2_lt]
  have hterm2 : 2 * (10 * η₃ * (4 * u1 ^ 2)) ≤ (ofReal T ε / 4) * b := by
    have hug1_sq : u1 ^ 2 ≤ a ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg u1) hug1_lt.le 2; rwa [sq_abs] at this
    have h1 : 80 * η₃ * u1 ^ 2 ≤ 80 * (ofReal T ε / 640) * (2 * b) :=
      mul_le_mul (show 80 * η₃ ≤ 80 * (ofReal T ε / 640) by linarith only [hη3_lt])
        (le_trans hug1_sq ha2_le2b) (sq_nonneg u1)
        (show (0 : T.carrier) ≤ 80 * (ofReal T ε / 640) from
          mul_nonneg (by norm_num) (div_nonneg hεT.le (by norm_num)))
    linarith only [h1]
  have hcomb : (1 / 2 : T.carrier) * (F₂.supportFn (0, 1) - 1) ≤ (3 / 8 : T.carrier) * ofReal T ε * b := by
    have h1 := mul_le_mul_of_nonneg_right hsc_ge hF2_N_nn
    linarith only [h1, hsq_le, hterm1, hterm2]
  have hpos_eb : 0 < ofReal T ε * b := mul_pos hεT hb_pos
  linarith only [hcomb, hpos_eb]

/-- **Step 2b (Step-Back-by-1 Control):** Given `E₁ ⊆ unitDisk2DU T ⊆ F₂` with `F₂` `η₃`-nearDisk,
`E₁.cx = 0`, `0 < E₁.cy`, `IsInfinitesimal E₁.area`, `IsInnerCurvOsc E₁ (unitDisk T)`, and a witness
`q_* ∈ E₁.toSet` whose `(1 + 2 η₁)`-dilation around `E₁.c` (`p_*`) escapes `F₂.toSet`:
proves `1 - E₁.supportFn (0, 1) = o(b₁)`, `F₂.supportFn (0, 1) - 1 = o(b₁)`, and hence
`1 - (F₂.northNorm E₁).supportFn (0, 1) = o(b₁)`! -/
lemma step2b_gap_control {T : UltraTree} {E₁ F₂ : ShapeEllipseU T}
    (hE1_B : E₁.toSet ⊆ unitDisk2DU T)
    (hB_F2 : (unitDisk T).toSet ⊆ F₂.toSet)
    {η₃ : T.carrier} (hη3_nn : 0 ≤ η₃) (hη3_inf : IsInfinitesimal η₃) (hF2_nd : F₂.nearDisk η₃)
    (hcx0 : E₁.cx = 0) (hcy_pos : 0 < E₁.cy)
    (hE1_area : IsInfinitesimal E₁.area) (hE1_osc : IsInnerCurvOsc E₁ (unitDisk T))
    {η₁ : T.carrier} (hη1_nn : 0 ≤ η₁) (hη1_inf : IsInfinitesimal η₁)
    {q_star : T.carrier × T.carrier} (hq_mem : q_star ∈ E₁.toSet)
    (hp_not : (E₁.cx + (1 + 2 * η₁) * (q_star.1 - E₁.cx), E₁.cy + (1 + 2 * η₁) * (q_star.2 - E₁.cy)) ∉ F₂.toSet) :
    IsLittleO (1 - E₁.supportFn (0, 1)) E₁.aMin ∧
    IsLittleO (F₂.supportFn (0, 1) - 1) E₁.aMin ∧
    IsLittleO (1 - (F₂.northNorm E₁).supportFn (0, 1)) E₁.aMin := by
  have ha_pos : 0 < E₁.aMax := aMax_pos T E₁
  have hb_pos : 0 < E₁.aMin := aMin_pos T E₁
  obtain ⟨ha_inf, ha2b, ha2_le2b, hδ1_o_b, hp1_o_a, hp_le_1p, hp2_ge_half⟩ :=
    step2b_inner_control hE1_B hB_F2 hcx0 hcy_pos hE1_area hE1_osc hη1_nn hη1_inf hq_mem hp_not
  obtain ⟨ug, hug_unit, hsep_ug⟩ := step2b_sep_unit hp_not
  have hF2_ug_ge1 : 1 ≤ F₂.supportFn (ug.1, ug.2) := by
    have h1 := (subset_iff_supportFn_le T (unitDisk T) F₂).mp hB_F2 (ug.1, ug.2)
    have hu1 : (unitDisk T).supportFn (ug.1, ug.2) = 1 := by
      dsimp only [unitDisk, supportFn, halfWidth, quadForm]
      simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul]; rw [hug_unit, sqrtU_one]
    linarith only [h1, hu1]
  obtain ⟨hF2_ug_o_b, hug1_o_a, hug2_pos⟩ :=
    step2b_ug_control ha_pos hb_pos ha_inf ha2b hη1_nn hη1_inf hp1_o_a hp_le_1p hp2_ge_half hug_unit hF2_ug_ge1 hsep_ug
  have hF2_north_o_b : IsLittleO (F₂.supportFn (0, 1) - 1) E₁.aMin :=
    step2b_F2_north_o_b ha_pos hb_pos ha2_le2b hB_F2 hη3_nn hη3_inf hF2_nd hug_unit hug2_pos hF2_ug_ge1 hF2_ug_o_b hug1_o_a
  refine ⟨hδ1_o_b, hF2_north_o_b, ?_⟩
  rw [northNorm_north_gap]
  have hsF_ge : (1 / 2 : T.carrier) ≤ sqrtU T F₂.s22 := by
    have h1 := (abs_le.mp (hF2_nd (piU T / 2))).1
    have h2 := (abs_le.mp (hF2_nd (-(piU T / 2)))).1
    have hsf1 : F₂.supportTheta (piU T / 2) = F₂.cy + sqrtU T F₂.s22 := by
      simp [supportTheta, supportFn, halfWidth, quadForm, cosU_pi_div_two, sinU_pi_div_two]
    have hsf2 : F₂.supportTheta (-(piU T / 2)) = -F₂.cy + sqrtU T F₂.s22 := by
      simp [supportTheta, supportFn, halfWidth, quadForm, cosU_neg, cosU_pi_div_two, sinU_neg, sinU_pi_div_two]
    have hη3_sm := (isInfinitesimal_iff_lt.mp hη3_inf) (1 / 2) (by norm_num)
    rw [abs_of_nonneg hη3_nn, map_div₀, map_one, map_ofNat] at hη3_sm
    rw [hsf1] at h1; rw [hsf2] at h2; linarith only [h1, h2, hη3_sm]
  have hsF_pos : 0 < sqrtU T F₂.s22 := sqrtU_pos T F₂.s22_pos
  have heq : (F₂.supportFn (0, 1) - E₁.supportFn (0, 1)) / sqrtU T F₂.s22 =
      ((F₂.supportFn (0, 1) - 1) + (1 - E₁.supportFn (0, 1))) * (sqrtU T F₂.s22)⁻¹ := by ring
  rw [heq]; refine ⟨hb_pos.ne', ?_⟩
  have heq2 : ((F₂.supportFn (0, 1) - 1) + (1 - E₁.supportFn (0, 1))) * (sqrtU T F₂.s22)⁻¹ / E₁.aMin =
      ((F₂.supportFn (0, 1) - 1) / E₁.aMin + (1 - E₁.supportFn (0, 1)) / E₁.aMin) * (sqrtU T F₂.s22)⁻¹ := by ring
  rw [heq2]
  exact (hF2_north_o_b.2.add hδ1_o_b.2).mul_finite ⟨2, by
    rw [abs_of_pos (inv_pos.mpr hsF_pos), map_ofNat, inv_le_comm₀ hsF_pos two_pos]; simpa only [one_div] using hsF_ge⟩


end EllipseOrders
