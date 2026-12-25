module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.SingleAxisReduction2
public import EllipseOrders.Proofs.TwoSliceWall

@[expose] public section

noncomputable section

namespace EllipseOrders

open Filter UltraTree ShapeEllipseU

/-! ### Part 6: Master Single-Axis Refutation (`thm_single_axis_refutation`, Interface #3) -/

/-- Helper: if `B` is `η`-nearDisk (`η ∈ m_K`), then `B.northNorm` preserves `aMax` and `aMin`
up to a `1 + o(1)` multiplicative factor! -/
private lemma nearDisk_northNorm_aMax_aMin_ratio {T : UltraTree} {B : ShapeEllipseU T}
    {η : T.carrier} (hη0 : 0 ≤ η) (hη_inf : IsInfinitesimal η) (hB_nd : B.nearDisk η)
    (e : ShapeEllipseU T) :
    IsInfinitesimal ((B.northNorm e).aMax / e.aMax - 1) ∧
    IsInfinitesimal ((B.northNorm e).aMin / e.aMin - 1) := by
  -- From `B.nearDisk η`, `B(0, 1 - η) ⊆ B ⊆ B(0, 1 + η)`, so for every `u`, `(1 + η)⁻¹ ≤ ‖Mᵀ u‖ ≤ (1 - η)⁻¹`!
  have hη_sm : η ≤ (1 / 2 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hη_inf) (1 / 2) (by norm_num)
    rw [abs_of_nonneg hη0, map_div₀, map_one, map_ofNat] at h; exact h.le
  have h1m_pos : (0 : T.carrier) < 1 - η := by linarith
  have h1p_pos : (0 : T.carrier) < 1 + η := by linarith
  have hdet_m : (1 - η) * (1 - η) - 0 * 0 ≠ 0 := by
    have hsq : (1 - η) * (1 - η) - 0 * 0 = (1 - η) ^ 2 := by ring
    rw [hsq]; exact pow_ne_zero 2 h1m_pos.ne'
  have hdet_p : (1 + η) * (1 + η) - 0 * 0 ≠ 0 := by
    have hsq : (1 + η) * (1 + η) - 0 * 0 = (1 + η) ^ 2 := by ring
    rw [hsq]; exact pow_ne_zero 2 h1p_pos.ne'
  set B_in := (unitDisk T).affineMap (1 - η) 0 0 (1 - η) 0 0 hdet_m
  set B_out := (unitDisk T).affineMap (1 + η) 0 0 (1 + η) 0 0 hdet_p
  have hBin_sub : B_in.toSet ⊆ B.toSet := by
    rw [subset_iff_supportTheta_le]; intro θ
    have h1 : B_in.supportTheta θ = 1 - η := by
      dsimp only [B_in, supportTheta, supportFn, halfWidth, quadForm, affineMap, unitDisk]
      simp only [zero_mul, mul_zero, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0)]
      have : 1 * (1 - η) ^ 2 * cosU T θ ^ 2 + 1 * (1 - η) ^ 2 * sinU T θ ^ 2 = (1 - η) ^ 2 := by linear_combination (1 - η) ^ 2 * cosU_sq_add_sinU_sq T θ
      rw [this, sqrtU_sq_eq_abs, abs_of_pos h1m_pos]
    rw [h1]; linarith [(abs_le.mp (hB_nd θ)).1]
  have hBout_sup : B.toSet ⊆ B_out.toSet := by
    rw [subset_iff_supportTheta_le]; intro θ
    have h1 : B_out.supportTheta θ = 1 + η := by
      dsimp only [B_out, supportTheta, supportFn, halfWidth, quadForm, affineMap, unitDisk]
      simp only [zero_mul, mul_zero, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0)]
      have : 1 * (1 + η) ^ 2 * cosU T θ ^ 2 + 1 * (1 + η) ^ 2 * sinU T θ ^ 2 = (1 + η) ^ 2 := by linear_combination (1 + η) ^ 2 * cosU_sq_add_sinU_sq T θ
      rw [this, sqrtU_sq_eq_abs, abs_of_pos h1p_pos]
    rw [h1]; linarith [(abs_le.mp (hB_nd θ)).2]
  -- Under `B.northNorm`, `B.northNorm B_in ⊆ unitDisk T ⊆ B.northNorm B_out`, giving `(1 - η) * M(B²) ⊆ B² ⊆ (1 + η) * M(B²)`!
  -- Equivalently for EVERY `u`, `(1 + η)⁻¹ * ‖u‖ ≤ ‖Mᵀ u‖ ≤ (1 - η)⁻¹ * ‖u‖`!
  -- Even faster: `e` is sandwiched between `B(c, aMin)` and `B(c, aMax)`, and `B.northNorm (B(0, 1))` has `aMax ≤ (1 - η)⁻¹` and `aMin ≥ (1 + η)⁻¹`!
  -- Wait: for ANY linear map `M` with `s_min(M) ≥ (1 + η)⁻¹` and `s_max(M) ≤ (1 - η)⁻¹`:
  -- `(1 + η)⁻¹ * e.aMax ≤ (M e).aMax ≤ (1 - η)⁻¹ * e.aMax` AND `(1 + η)⁻¹ * e.aMin ≤ (M e).aMin ≤ (1 - η)⁻¹ * e.aMin`!
  -- Prove `s_min` / `s_max` directly via `(B.northNorm (unitDisk T)).halfWidth u`!
  have hU_sub : (B.northNorm B_in).toSet ⊆ unitDisk2DU T := by
    rw [← unitDisk_toSet, ← northNorm_self_eq_unitDisk B]; dsimp only [northNorm]; rw [affineMap_subset_iff]; exact hBin_sub
  have hU_sup : (unitDisk T).toSet ⊆ (B.northNorm B_out).toSet := by
    rw [← northNorm_self_eq_unitDisk B]; dsimp only [northNorm]; rw [affineMap_subset_iff]; exact hBout_sup
  -- For ANY `u = (u1, u2)`, `(B.northNorm (unitDisk T)).quadForm u = (m11 u1 + m12 u2)^2?`
  -- Note `B.northNorm (unitDisk T)` has `quadForm u = (m11 u1)^2 + (m12 u1 + m22 u2)^2 = ‖Mᵀ u‖²`!
  -- Let's check `(B.northNorm e).aMax` vs `e.aMax` using `Ball_out := B(e.c, e.aMax)` and `Ball_in := B(e.c, e.aMin)`:
  have hM_norm : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
      (1 + η)⁻¹ ≤ (B.northNorm (unitDisk T)).halfWidth u ∧ (B.northNorm (unitDisk T)).halfWidth u ≤ (1 - η)⁻¹ := fun u hu => by
    have hq_in : (B.northNorm B_in).quadForm u = (1 - η) ^ 2 * (B.northNorm (unitDisk T)).quadForm u := by
      dsimp only [B_in, northNorm, affineMap, unitDisk, quadForm]; ring
    have hq_out : (B.northNorm B_out).quadForm u = (1 + η) ^ 2 * (B.northNorm (unitDisk T)).quadForm u := by
      dsimp only [B_out, northNorm, affineMap, unitDisk, quadForm]; ring
    have hw_in : (B.northNorm B_in).halfWidth u = (1 - η) * (B.northNorm (unitDisk T)).halfWidth u := by
      dsimp only [halfWidth]; rw [hq_in, sqrtU_mul T (sq_nonneg _), sqrtU_sq_eq_abs, abs_of_pos h1m_pos]
    have hw_out : (B.northNorm B_out).halfWidth u = (1 + η) * (B.northNorm (unitDisk T)).halfWidth u := by
      dsimp only [halfWidth]; rw [hq_out, sqrtU_mul T (sq_nonneg _), sqrtU_sq_eq_abs, abs_of_pos h1p_pos]
    constructor
    · have h1 := (subset_iff_supportFn_le T (unitDisk T) (B.northNorm B_out)).mp hU_sup u
      have h2 := (subset_iff_supportFn_le T (unitDisk T) (B.northNorm B_out)).mp hU_sup (-u.1, -u.2)
      have hu1 : (unitDisk T).supportFn u = 1 := by
        dsimp only [unitDisk, supportFn, halfWidth, quadForm]; simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul]; rw [hu, sqrtU_one]
      have hu2 : (unitDisk T).supportFn (-u.1, -u.2) = 1 := by
        dsimp only [unitDisk, supportFn, halfWidth, quadForm]; simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, neg_sq]; rw [hu, sqrtU_one]
      have hn : (B.northNorm B_out).halfWidth (-u.1, -u.2) = (B.northNorm B_out).halfWidth u := by dsimp only [halfWidth, quadForm]; congr 1; ring
      rw [hu1] at h1; rw [hu2] at h2; dsimp only [supportFn] at h1 h2; rw [hn] at h2
      have hge1 : 1 ≤ (B.northNorm B_out).halfWidth u := by linarith
      rw [hw_out] at hge1; rw [inv_le_iff_one_le_mul₀' h1p_pos]
      linarith only [hge1]
    · have h1 := (aMax_le_one_of_subset_unitDisk hU_sub).2 u hu
      have h2 := (aMax_le_one_of_subset_unitDisk hU_sub).2 (-u.1, -u.2) (by rw [neg_sq, neg_sq]; exact hu)
      have hn : (B.northNorm B_in).halfWidth (-u.1, -u.2) = (B.northNorm B_in).halfWidth u := by dsimp only [halfWidth, quadForm]; congr 1; ring
      dsimp only [supportFn] at h1 h2; rw [hn] at h2
      have hle1 : (B.northNorm B_in).halfWidth u ≤ 1 := by linarith
      rw [hw_in] at hle1; rw [← one_div, le_div_iff₀ h1m_pos]
      linarith only [hle1]
  -- Now compare `B.northNorm e` with `B.northNorm (Ball(e.c, e.aMax))` and `B.northNorm (Ball(e.c, e.aMin))`,
  -- AND symmetrically via `e.aMax` / `e.aMin`!
  -- Even simpler: `e` has `(M e).halfWidth u = e.halfWidth (Mᵀ u) = ‖Mᵀ u‖ * e.halfWidth (Mᵀ u / ‖Mᵀ u‖)`,
  -- where `(1 + η)⁻¹ ≤ ‖Mᵀ u‖ ≤ (1 - η)⁻¹` and `e.aMin ≤ e.halfWidth (unit) ≤ e.aMax`!
  -- Wait: for `aMax`, `(M e).aMax = max_u (M e).halfWidth u = max_u ‖Mᵀ u‖ * e.halfWidth (Mᵀ u / ‖Mᵀ u‖)`:
  --   Upper bound: `≤ (1 - η)⁻¹ * e.aMax`!
  --   Lower bound: choose `u` so `Mᵀ u` aligns with `e`'s major axis (`(Mᵀ)⁻¹ u_maj / ‖(Mᵀ)⁻¹ u_maj‖`)!
  --   Then `(M e).aMax ≥ (M e).halfWidth u = ‖Mᵀ u‖ * e.aMax ≥ (1 + η)⁻¹ * e.aMax`!
  -- And symmetrically for `aMin`:
  --   Lower bound: `∀ u, (M e).halfWidth u = ‖Mᵀ u‖ * e.halfWidth (Mᵀ u / ‖Mᵀ u‖) ≥ (1 + η)⁻¹ * e.aMin` ⇒ `(M e).aMin ≥ (1 + η)⁻¹ * e.aMin`!
  --   Upper bound: choose `u` so `Mᵀ u` aligns with `e`'s minor axis ⇒ `(M e).aMin ≤ (1 - η)⁻¹ * e.aMin`!
  set m11 := sqrtU T (B.s22 / B.det); set m12 := -B.s12 / sqrtU T (B.s22 * B.det); set m22 := 1 / sqrtU T B.s22
  have hm11_pos : 0 < m11 := sqrtU_pos T (div_pos B.s22_pos B.det_pos)
  have hm22_pos : 0 < m22 := one_div_pos.mpr (sqrtU_pos T B.s22_pos)
  have hMT_hw : ∀ u : T.carrier × T.carrier,
      (B.northNorm e).halfWidth u = e.halfWidth (m11 * u.1, m12 * u.1 + m22 * u.2) ∧
      (B.northNorm (unitDisk T)).halfWidth u = sqrtU T ((m11 * u.1) ^ 2 + (m12 * u.1 + m22 * u.2) ^ 2) := fun u => by
    constructor
    · dsimp only [northNorm, affineMap, halfWidth, quadForm, m11, m12, m22]; congr 1; ring
    · dsimp only [northNorm, affineMap, unitDisk, halfWidth, quadForm, m11, m12, m22]; congr 1; ring
  have hhw_scale : ∀ (e' : ShapeEllipseU T) (v : T.carrier × T.carrier) (r : T.carrier), 0 < r →
      e'.halfWidth v = r * e'.halfWidth (v.1 / r, v.2 / r) := fun e' v r hr => by
    dsimp only [halfWidth, quadForm]
    have hq : e'.s11 * v.1 ^ 2 + 2 * e'.s12 * v.1 * v.2 + e'.s22 * v.2 ^ 2 =
        r ^ 2 * (e'.s11 * (v.1 / r) ^ 2 + 2 * e'.s12 * (v.1 / r) * (v.2 / r) + e'.s22 * (v.2 / r) ^ 2) := by field_simp [hr.ne']
    rw [hq, sqrtU_mul T (sq_nonneg r), sqrtU_sq_eq_abs, abs_of_pos hr]
  have hhw_bounds : ∀ (e' : ShapeEllipseU T) (u : T.carrier × T.carrier), u.1 ^ 2 + u.2 ^ 2 = 1 →
      e'.aMin ≤ e'.halfWidth u ∧ e'.halfWidth u ≤ e'.aMax := fun e' u hu => by
    obtain ⟨α, hc, hs⟩ := exists_cosU_sinU T u hu
    obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp e'
    have h1 := hdec α; rw [hc, hs] at h1
    have hba : e'.aMin ^ 2 ≤ e'.aMax ^ 2 := by nlinarith only [aMin_le_aMax T e', aMin_pos T e']
    constructor
    · have hq : e'.aMin ^ 2 ≤ e'.quadForm u := by rw [h1]; nlinarith only [cosU_sq_add_sinU_sq T (α - ψ), hba, sq_nonneg (cosU T (α - ψ))]
      have hsr := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos (aMin_pos T e')] at hsr
    · have hq : e'.quadForm u ≤ e'.aMax ^ 2 := by rw [h1]; nlinarith only [cosU_sq_add_sinU_sq T (α - ψ), hba, sq_nonneg (sinU T (α - ψ))]
      have hsr := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos (aMax_pos T e')] at hsr
  have hpre : ∀ w : T.carrier × T.carrier, w.1 ^ 2 + w.2 ^ 2 = 1 →
      ∃ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 ∧
        (B.northNorm e).halfWidth u = (B.northNorm (unitDisk T)).halfWidth u * e.halfWidth w := fun w hw => by
    -- Solve `Mᵀ u₀ = w`: `u₀ = (w.1 / m11, (w.2 - m12 * (w.1 / m11)) / m22)`!
    set u0 : T.carrier × T.carrier := (w.1 / m11, (w.2 - m12 * (w.1 / m11)) / m22)
    have hMT_u0 : (m11 * u0.1, m12 * u0.1 + m22 * u0.2) = w := by
      dsimp only [u0]; ext
      · exact mul_div_cancel₀ _ hm11_pos.ne'
      · rw [mul_div_cancel₀ _ hm22_pos.ne']; ring
    have hu0_ne : u0.1 ^ 2 + u0.2 ^ 2 ≠ 0 := by
      intro h0
      have h1 : u0.1 = 0 := by nlinarith [sq_nonneg u0.1, sq_nonneg u0.2]
      have h2 : u0.2 = 0 := by nlinarith [sq_nonneg u0.1, sq_nonneg u0.2]
      rw [h1, h2] at hMT_u0; simp only [mul_zero, add_zero] at hMT_u0
      have hw1 : w.1 = 0 := (congrArg Prod.fst hMT_u0).symm
      have hw2 : w.2 = 0 := (congrArg Prod.snd hMT_u0).symm
      rw [hw1, hw2] at hw; norm_num at hw
    set r0 := sqrtU T (u0.1 ^ 2 + u0.2 ^ 2)
    have hr0_pos : 0 < r0 := sqrtU_pos T (lt_of_le_of_ne (by positivity) (Ne.symm hu0_ne))
    set u : T.carrier × T.carrier := (u0.1 / r0, u0.2 / r0)
    have hu_unit : u.1 ^ 2 + u.2 ^ 2 = 1 := by
      dsimp only [u]; have hxy : u0.1 ^ 2 + u0.2 ^ 2 = r0 ^ 2 := (sqrtU_sq T (by positivity)).symm
      field_simp [hr0_pos.ne']; exact hxy
    have hMT_u : (m11 * u.1, m12 * u.1 + m22 * u.2) = (w.1 / r0, w.2 / r0) := by
      have h1 := congrArg Prod.fst hMT_u0; have h2 := congrArg Prod.snd hMT_u0
      dsimp only [u]; ext <;> (field_simp [hr0_pos.ne']; linarith)
    refine ⟨u, hu_unit, ?_⟩
    have hMT_u1 : m11 * u.1 = w.1 / r0 := congrArg Prod.fst hMT_u
    have hMT_u2 : m12 * u.1 + m22 * u.2 = w.2 / r0 := congrArg Prod.snd hMT_u
    rw [(hMT_hw u).1, (hMT_hw u).2, hMT_u, hMT_u1, hMT_u2]
    have hnorm : sqrtU T ((w.1 / r0) ^ 2 + (w.2 / r0) ^ 2) = 1 / r0 := by
      have h1 : (w.1 / r0) ^ 2 + (w.2 / r0) ^ 2 = (1 / r0) ^ 2 := by
        rw [div_pow, div_pow, ← add_div, hw, div_pow, one_pow]
      rw [h1, sqrtU_sq_eq_abs, abs_of_pos (one_div_pos.mpr hr0_pos)]
    rw [hnorm]
    have hsc := hhw_scale e w r0 hr0_pos
    field_simp [hr0_pos.ne'] at hsc ⊢; linarith
  have haMax_sand : (1 + η)⁻¹ * e.aMax ≤ (B.northNorm e).aMax ∧ (B.northNorm e).aMax ≤ (1 - η)⁻¹ * e.aMax := by
    constructor
    · obtain ⟨ψ, hmax, _⟩ := exists_principal_angle e
      obtain ⟨u, hu, heq⟩ := hpre (cosU T ψ, sinU T ψ) (cosU_sq_add_sinU_sq T ψ)
      rw [hmax] at heq
      have h1 := (hhw_bounds (B.northNorm e) u hu).2
      have h2 := (hM_norm u hu).1
      rw [heq] at h1; exact le_trans (mul_le_mul_of_nonneg_right h2 (aMax_pos T e).le) h1
    · obtain ⟨ψ, hmax, _⟩ := exists_principal_angle (B.northNorm e)
      set u := (cosU T ψ, sinU T ψ)
      have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := cosU_sq_add_sinU_sq T ψ
      set v := (m11 * u.1, m12 * u.1 + m22 * u.2)
      set r := (B.northNorm (unitDisk T)).halfWidth u
      have hr_pos : 0 < r := sqrtU_pos T (quadForm_pos T _ (by rw [hu]; exact one_ne_zero))
      have hr_eq : r = sqrtU T (v.1 ^ 2 + v.2 ^ 2) := (hMT_hw u).2
      have hv_unit : (v.1 / r) ^ 2 + (v.2 / r) ^ 2 = 1 := by
        have hxy : v.1 ^ 2 + v.2 ^ 2 = r ^ 2 := by rw [hr_eq, sqrtU_sq T (by positivity)]
        field_simp [hr_pos.ne']; exact hxy
      have h1 : (B.northNorm e).aMax = r * e.halfWidth (v.1 / r, v.2 / r) := by
        rw [← hmax, (hMT_hw u).1]; exact hhw_scale e v r hr_pos
      rw [h1]; exact mul_le_mul (hM_norm u hu).2 (hhw_bounds e _ hv_unit).2 (sqrtU_nonneg T _) (inv_pos.mpr h1m_pos).le
  have haMin_sand : (1 + η)⁻¹ * e.aMin ≤ (B.northNorm e).aMin ∧ (B.northNorm e).aMin ≤ (1 - η)⁻¹ * e.aMin := by
    constructor
    · obtain ⟨ψ, _, hmin⟩ := exists_principal_angle (B.northNorm e)
      set u := (-sinU T ψ, cosU T ψ)
      have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := by dsimp only [u]; rw [neg_sq, add_comm]; exact cosU_sq_add_sinU_sq T ψ
      set v := (m11 * u.1, m12 * u.1 + m22 * u.2)
      set r := (B.northNorm (unitDisk T)).halfWidth u
      have hr_pos : 0 < r := sqrtU_pos T (quadForm_pos T _ (by rw [hu]; exact one_ne_zero))
      have hr_eq : r = sqrtU T (v.1 ^ 2 + v.2 ^ 2) := (hMT_hw u).2
      have hv_unit : (v.1 / r) ^ 2 + (v.2 / r) ^ 2 = 1 := by
        have hxy : v.1 ^ 2 + v.2 ^ 2 = r ^ 2 := by rw [hr_eq, sqrtU_sq T (by positivity)]
        field_simp [hr_pos.ne']; exact hxy
      have h1 : (B.northNorm e).aMin = r * e.halfWidth (v.1 / r, v.2 / r) := by
        rw [← hmin, (hMT_hw u).1]; exact hhw_scale e v r hr_pos
      rw [h1]; exact mul_le_mul (hM_norm u hu).1 (hhw_bounds e _ hv_unit).1 (aMin_pos T e).le hr_pos.le
    · obtain ⟨ψ, _, hmin⟩ := exists_principal_angle e
      obtain ⟨u, hu, heq⟩ := hpre (-sinU T ψ, cosU T ψ) (by rw [neg_sq, add_comm]; exact cosU_sq_add_sinU_sq T ψ)
      rw [hmin] at heq
      have h1 := (hhw_bounds (B.northNorm e) u hu).1
      have h2 := (hM_norm u hu).2
      rw [heq] at h1; exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (aMin_pos T e).le)
  have hrat_inf : ∀ {x y : T.carrier}, 0 < y → (1 + η)⁻¹ * y ≤ x → x ≤ (1 - η)⁻¹ * y → IsInfinitesimal (x / y - 1) := by
    intro x y hy hlo hhi
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have hη_lt := (isInfinitesimal_iff_lt.mp hη_inf) (ε / 2) (by positivity)
    rw [abs_of_nonneg hη0, map_div₀, map_ofNat] at hη_lt
    have h1 : (1 + η)⁻¹ ≤ x / y := (le_div_iff₀ hy).mpr hlo
    have h2 : x / y ≤ (1 - η)⁻¹ := (div_le_iff₀ hy).mpr hhi
    have hlo_b : 1 - 2 * η ≤ (1 + η)⁻¹ := by rw [← one_div, le_div_iff₀ h1p_pos]; nlinarith only [hη0, hη_sm]
    have hhi_b : (1 - η)⁻¹ ≤ 1 + 2 * η := by rw [← one_div, div_le_iff₀ h1m_pos]; nlinarith only [hη0, hη_sm]
    rw [abs_lt]; constructor <;> linarith
  exact ⟨hrat_inf (aMax_pos T e) haMax_sand.1 haMax_sand.2, hrat_inf (aMin_pos T e) haMin_sand.1 haMin_sand.2⟩

set_option maxHeartbeats 1600000 in
/-- **Master Single-Axis Refutation (`thm:II1_red` + `thm:wall1`, Interface #3):**
Locked signature matching `TrackBAdapter.cor_5_12_case_ii_refutation_of_trackA`. -/
theorem thm_single_axis_refutation :
    ∃ M_1ax : ℕ, 2 ≤ M_1ax ∧
      ∀ (T : UltraTree) (E : (Fin 4 → Fin M_1ax) → ShapeEllipseU T),
        (∀ x y : Fin 4 → Fin M_1ax, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet) →
        (∀ x y : Fin 4 → Fin M_1ax, x 3 < y 3 → IsLittleO (E x).area (E y).area) →
        (∀ x y : Fin 4 → Fin M_1ax, x 3 = y 3 → x ≤ y →
          IsInfinitesimal ((E y).area / (E x).area - 1)) →
        False := by
  classical
  set M_2s := Classical.choose thm_4_2_wall1
  have hM2s_ge2 : 2 ≤ M_2s := (Classical.choose_spec thm_4_2_wall1).1
  have hwall1 := (Classical.choose_spec thm_4_2_wall1).2
  set M := max M_2s nonosc_N
  have hM_2s : M_2s ≤ M := le_max_left _ _
  have hM_no : nonosc_N ≤ M := le_max_right _ _
  have hM_ge4 : 4 ≤ M := le_trans nonosc_N_ge_4 hM_no
  set M_1ax := max 10 (M + 1)
  refine ⟨M_1ax, le_trans (by norm_num : 2 ≤ 10) (le_max_left _ _), fun T E hord harea hpinch => ?_⟩
  have h10_le : 10 ≤ M_1ax := le_max_left _ _
  have hMp1_le : M + 1 ≤ M_1ax := le_max_right _ _
  -- Package 3D spatial × 10-slice family `E3`:
  let mk4 : (Fin 3 → Fin (M + 1)) → Fin 10 → (Fin 4 → Fin M_1ax) := fun z t =>
    ![⟨(z 0).1, by have := (z 0).2; omega⟩, ⟨(z 1).1, by have := (z 1).2; omega⟩,
      ⟨(z 2).1, by have := (z 2).2; omega⟩, ⟨t.1, by have := t.2; omega⟩]
  let E3 : (Fin 3 → Fin (M + 1)) → Fin 10 → ShapeEllipseU T := fun z t => E (mk4 z t)
  have hE3_ord : ∀ (x y : Fin 3 → Fin (M + 1)) (a b : Fin 10), (x ≤ y ∧ a ≤ b) ↔ (E3 x a).toSet ⊆ (E3 y b).toSet := fun x y a b => by
    dsimp only [E3]; rw [← hord]; constructor
    · rintro ⟨hxy, hab⟩ i; fin_cases i
      · exact hxy 0
      · exact hxy 1
      · exact hxy 2
      · exact hab
    · intro h; refine ⟨fun j => ?_, h 3⟩
      fin_cases j
      · exact h 0
      · exact h 1
      · exact h 2
  have hE3_area : ∀ (x y : Fin 3 → Fin (M + 1)) (a b : Fin 10), a < b → IsLittleO (E3 x a).area (E3 y b).area := fun x y a b hab =>
    harea (mk4 x a) (mk4 y b) hab
  have hE3_pinch : ∀ (x y : Fin 3 → Fin (M + 1)) (a : Fin 10), x ≤ y → IsInfinitesimal ((E3 y a).area / (E3 x a).area - 1) := fun x y a hxy =>
    hpinch (mk4 x a) (mk4 y a) rfl (fun i => by fin_cases i; exact hxy 0; exact hxy 1; exact hxy 2; exact le_rfl)
  -- Step 0: 1D Ramsey `R(3, 4) ≤ 10` colored by `∃ v ∈ [M]³, IsInnerCurvOsc (E3 v t₁) (E3 v t₂)`!
  let castM : (Fin 3 → Fin M) → (Fin 3 → Fin (M + 1)) := fun v j => ⟨(v j).1, by have := (v j).2; omega⟩
  let col : Fin 10 → Fin 10 → Bool := fun t₁ t₂ =>
    decide (∃ v : Fin 3 → Fin M, IsInnerCurvOsc (E3 (castM v) t₁) (E3 (castM v) t₂))
  rcases ramsey_3_4_10 col with
    ⟨t₁, t₂, t₃, ht12, ht23, hc12, hc13, hc23⟩ |
    ⟨s₁, s₂, s₃, s₄, hs12, hs23, hs34, _, _, hcs14, _, hcs24, hcs34⟩
  · -- ========================================================================
    -- CASE 1: Non-osculating triple `t₁ < t₂ < t₃` → `thm_3_7_nonosc`!
    -- ========================================================================
    let tSeq : Fin 3 → Fin 10 := ![t₁, t₂, t₃]
    have htMono : StrictMono tSeq := by
      intro a b hab
      fin_cases a <;> fin_cases b
      all_goals first | exact absurd hab (by decide) | exact ht12 | exact ht23 | exact lt_trans ht12 ht23
    let castNo : (Fin 3 → Fin nonosc_N) → (Fin 3 → Fin M) := fun x j => ⟨(x j).1, lt_of_lt_of_le (x j).2 hM_no⟩
    let E_no : (Fin 3 → Fin nonosc_N) → Fin 3 → ShapeEllipseU T := fun x a => E3 (castM (castNo x)) (tSeq a)
    refine thm_3_7_nonosc E_no ?_ ?_ ?_ ?_ ?_
    · intro x y a b; dsimp only [E_no]; rw [← hE3_ord]
      exact ⟨fun ⟨hxy, hab⟩ => ⟨fun j => hxy j, htMono.monotone hab⟩, fun ⟨hxy, hab⟩ => ⟨fun j => hxy j, htMono.le_iff_le.mp hab⟩⟩
    · intro x y a b hab; exact hE3_area _ _ _ _ (htMono hab)
    · intro x y a hxy; exact hE3_pinch _ _ _ (fun j => hxy j)
    · intro x hosc
      have htrue : col t₁ t₂ = true := decide_eq_true ⟨castNo x, hosc⟩
      rw [hc12] at htrue; exact Bool.false_ne_true htrue
    · intro x hosc
      have htrue : col t₂ t₃ = true := decide_eq_true ⟨castNo x, hosc⟩
      rw [hc23] at htrue; exact Bool.false_ne_true htrue
  · -- ========================================================================
    -- CASE 2: Osculating 4-clique `s₁ < s₂ < s₃ < s₄` → Steps 2a, 2b, 2c → `thm_4_2_wall1`!
    -- ========================================================================
    let sSeq : Fin 4 → Fin 10 := ![s₁, s₂, s₃, s₄]
    have hsMono : StrictMono sSeq := by
      intro a b hab
      fin_cases a <;> fin_cases b
      all_goals first | exact absurd hab (by decide) | exact hs12 | exact hs23 | exact hs34 |
        exact lt_trans hs12 hs23 | exact lt_trans hs23 hs34 | exact lt_trans hs12 (lt_trans hs23 hs34)
    let F0 : (Fin 3 → Fin (M + 1)) → Fin 4 → ShapeEllipseU T := fun z a => E3 z (sSeq a)
    have hF0_ord : ∀ x y a b, (x ≤ y ∧ a ≤ b) ↔ (F0 x a).toSet ⊆ (F0 y b).toSet := fun x y a b => by
      dsimp only [F0]; rw [← hE3_ord]
      exact ⟨fun ⟨hxy, hab⟩ => ⟨hxy, hsMono.monotone hab⟩, fun ⟨hxy, hab⟩ => ⟨hxy, hsMono.le_iff_le.mp hab⟩⟩
    have hF0_area : ∀ x y a b, a < b → IsLittleO (F0 x a).area (F0 y b).area := fun x y a b hab =>
      hE3_area x y (sSeq a) (sSeq b) (hsMono hab)
    have hF0_pinch : ∀ x y a, x ≤ y → IsInfinitesimal ((F0 y a).area / (F0 x a).area - 1) := fun x y a hxy =>
      hE3_pinch x y (sSeq a) hxy
    obtain ⟨v0, hv0_osc⟩ := of_decide_eq_true hcs14
    obtain ⟨v1, hv1_osc⟩ := of_decide_eq_true hcs24
    obtain ⟨v2, hv2_osc⟩ := of_decide_eq_true hcs34
    -- Normalize at `F0 (castM v0) 3 ↦ unitDisk T`, then rotate so `c(v0, 0)` lies on the positive `y`-axis!
    set E_v03 := F0 (castM v0) 3
    let H0 : (Fin 3 → Fin (M + 1)) → Fin 4 → ShapeEllipseU T := fun z a => E_v03.northNorm (F0 z a)
    have hH0_v03 : H0 (castM v0) 3 = unitDisk T := northNorm_self_eq_unitDisk E_v03
    have hH0_v00_sub : (H0 (castM v0) 0).toSet ⊆ unitDisk2DU T := by
      rw [← unitDisk_toSet, ← hH0_v03]; dsimp only [H0, northNorm]; rw [affineMap_subset_iff]
      exact (hF0_ord _ _ 0 3).mp ⟨le_rfl, by decide⟩
    have hH0_v00_area : IsInfinitesimal (H0 (castM v0) 0).area := by
      have hdet_ne : sqrtU T (E_v03.s22 / E_v03.det) * (1 / sqrtU T E_v03.s22) - -E_v03.s12 / sqrtU T (E_v03.s22 * E_v03.det) * 0 ≠ 0 := by
        simp only [mul_zero, sub_zero]; exact mul_ne_zero (sqrtU_pos T (div_pos E_v03.s22_pos E_v03.det_pos)).ne' (one_div_ne_zero (sqrtU_pos T E_v03.s22_pos).ne')
      have h1 : IsLittleO (H0 (castM v0) 0).area (unitDisk T).area := by
        rw [← hH0_v03, isLittleO_pos_iff (H0 (castM v0) 0).area_pos.le (H0 (castM v0) 3).area_pos]; intro C hC
        have ha := (isLittleO_pos_iff (F0 (castM v0) 0).area_pos.le (F0 (castM v0) 3).area_pos).mp (hF0_area _ _ 0 3 (by decide)) C hC
        dsimp only [H0, northNorm]; rw [affineMap_area, affineMap_area]
        have h2 := mul_le_mul_of_nonneg_left ha (abs_pos.mpr hdet_ne).le
        linarith only [h2, show |sqrtU T (E_v03.s22 / E_v03.det) * (1 / sqrtU T E_v03.s22) - -E_v03.s12 / sqrtU T (E_v03.s22 * E_v03.det) * 0| *
          (ofReal T C * (F0 (castM v0) 0).area) = ofReal T C * (|sqrtU T (E_v03.s22 / E_v03.det) * (1 / sqrtU T E_v03.s22) -
          -E_v03.s12 / sqrtU T (E_v03.s22 * E_v03.det) * 0| * (F0 (castM v0) 0).area) by ring]
      have hu : (unitDisk T).area = piU T := by simp [ShapeEllipseU.area, unitDisk, ShapeEllipseU.det, sqrtU_one]
      have hpi : 0 < piU T := by have : ofReal T 0 < ofReal T Real.pi := (ofReal_lt_iff T).2 Real.pi_pos; simpa [piU, map_zero] using this
      have hpi4 : piU T < 4 := by have : ofReal T Real.pi < ofReal T 4 := ofReal_strictMono T Real.pi_lt_four; simpa [piU, map_ofNat] using this
      rw [hu] at h1; rw [isInfinitesimal_iff_lt]; intro ε hε
      have h2 := (isLittleO_pos_iff (H0 (castM v0) 0).area_pos.le hpi).mp h1 (4 / ε) (by positivity)
      have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
      rw [map_div₀, map_ofNat] at h2; rw [abs_of_pos (H0 (castM v0) 0).area_pos]
      have hm := mul_le_mul_of_nonneg_right h2 hεT.le
      rw [show (4 : T.carrier) / ofReal T ε * (H0 (castM v0) 0).area * ofReal T ε = 4 * (H0 (castM v0) 0).area by field_simp [hεT.ne']] at hm
      nlinarith only [hm, hpi4, hεT]
    have hH0_v00_osc : IsInnerCurvOsc (H0 (castM v0) 0) (unitDisk T) := by
      rw [← hH0_v03]; dsimp only [H0, northNorm]; rw [isInnerCurvOsc_affineMap]; exact hv0_osc
    obtain ⟨θ_p0, _, _, _, _, _, _, hc_near0⟩ := horocycle_of_innerCurvOsc hH0_v00_sub hH0_v00_area hH0_v00_osc
    set c0x := (H0 (castM v0) 0).cx; set c0y := (H0 (castM v0) 0).cy
    have hc0_ne : c0x ^ 2 + c0y ^ 2 ≠ 0 := by
      intro h0
      have hx0 : c0x = 0 := by nlinarith [sq_nonneg c0x, sq_nonneg c0y]
      have hy0 : c0y = 0 := by nlinarith [sq_nonneg c0x, sq_nonneg c0y]
      have h1 := (isInfinitesimal_iff_lt.mp hc_near0) (1 / 2) (by norm_num)
      rw [abs_of_nonneg (by positivity), map_div₀, map_one, map_ofNat] at h1
      change (c0x - cosU T θ_p0) ^ 2 + (c0y - sinU T θ_p0) ^ 2 < 1 / 2 at h1
      rw [hx0, hy0, zero_sub, zero_sub, neg_sq, neg_sq, cosU_sq_add_sinU_sq] at h1; norm_num at h1
    set rc0 := sqrtU T (c0x ^ 2 + c0y ^ 2)
    have hrc0_pos : 0 < rc0 := sqrtU_pos T (lt_of_le_of_ne (by positivity) (Ne.symm hc0_ne))
    have hc0_unit : (c0x / rc0) ^ 2 + (c0y / rc0) ^ 2 = 1 := by
      have hxy : c0x ^ 2 + c0y ^ 2 = rc0 ^ 2 := (sqrtU_sq T (by positivity)).symm; field_simp [hrc0_pos.ne']; exact hxy
    obtain ⟨α_rot, hc_rot, hs_rot⟩ := exists_cosU_sinU T (c0x / rc0, c0y / rc0) hc0_unit
    -- Rotate by `piU T / 2 - α_rot` so `(c0x, c0y)` maps to `(0, rc0)`!
    set β_rot := piU T / 2 - α_rot
    let H1 : (Fin 3 → Fin (M + 1)) → Fin 4 → ShapeEllipseU T := fun z a => (H0 z a).rotate β_rot
    have hH1_ord : ∀ x y a b, (x ≤ y ∧ a ≤ b) ↔ (H1 x a).toSet ⊆ (H1 y b).toSet := fun x y a b => by
      dsimp only [H1, H0, northNorm]; rw [rotate_subset_iff, affineMap_subset_iff]; exact hF0_ord x y a b
    have hH1_area_eq : ∀ z a, (H1 z a).area = |sqrtU T (E_v03.s22 / E_v03.det) * (1 / sqrtU T E_v03.s22) -
        -E_v03.s12 / sqrtU T (E_v03.s22 * E_v03.det) * 0| * (F0 z a).area := fun z a => by
      have hrot_area : ∀ e : ShapeEllipseU T, (e.rotate β_rot).area = e.area := fun e => by
        dsimp only [rotate]; rw [affineMap_area]
        have : cosU T β_rot * cosU T β_rot - -sinU T β_rot * sinU T β_rot = 1 := by linarith [cosU_sq_add_sinU_sq T β_rot]
        rw [this, abs_one, one_mul]
      dsimp only [H1]; rw [hrot_area]; dsimp only [H0, northNorm]; exact affineMap_area _ _ _ _ _ _ _ _
    have hdet_v03_ne : sqrtU T (E_v03.s22 / E_v03.det) * (1 / sqrtU T E_v03.s22) - -E_v03.s12 / sqrtU T (E_v03.s22 * E_v03.det) * 0 ≠ 0 := by
      simp only [mul_zero, sub_zero]; exact mul_ne_zero (sqrtU_pos T (div_pos E_v03.s22_pos E_v03.det_pos)).ne' (one_div_ne_zero (sqrtU_pos T E_v03.s22_pos).ne')
    have hH1_area : ∀ x y a b, a < b → IsLittleO (H1 x a).area (H1 y b).area := fun x y a b hab => by
      rw [isLittleO_pos_iff (H1 x a).area_pos.le (H1 y b).area_pos]; intro C hC
      have ha := (isLittleO_pos_iff (F0 x a).area_pos.le (F0 y b).area_pos).mp (hF0_area x y a b hab) C hC
      rw [hH1_area_eq, hH1_area_eq]
      have h2 := mul_le_mul_of_nonneg_left ha (abs_pos.mpr hdet_v03_ne).le
      linarith only [h2, show |sqrtU T (E_v03.s22 / E_v03.det) * (1 / sqrtU T E_v03.s22) - -E_v03.s12 / sqrtU T (E_v03.s22 * E_v03.det) * 0| *
        (ofReal T C * (F0 x a).area) = ofReal T C * (|sqrtU T (E_v03.s22 / E_v03.det) * (1 / sqrtU T E_v03.s22) -
        -E_v03.s12 / sqrtU T (E_v03.s22 * E_v03.det) * 0| * (F0 x a).area) by ring]
    have hH1_pinch : ∀ x y a, x ≤ y → IsInfinitesimal ((H1 y a).area / (H1 x a).area - 1) := fun x y a hxy => by
      have hrat : (H1 y a).area / (H1 x a).area = (F0 y a).area / (F0 x a).area := by
        rw [hH1_area_eq, hH1_area_eq]; exact mul_div_mul_left _ _ (abs_pos.mpr hdet_v03_ne).ne'
      rw [hrat]; exact hF0_pinch x y a hxy
    have hH1_v03 : H1 (castM v0) 3 = unitDisk T := by
      dsimp only [H1]; rw [hH0_v03]; apply ShapeEllipseU.ext <;> simp [rotate, affineMap, unitDisk]
      · exact cosU_sq_add_sinU_sq T β_rot
      · ring
      · linarith [cosU_sq_add_sinU_sq T β_rot]
    have hH1_v00_c : (H1 (castM v0) 0).cx = 0 ∧ (H1 (castM v0) 0).cy = rc0 := by
      have hcβ : cosU T β_rot = sinU T α_rot := by dsimp only [β_rot]; rw [cosU_sub, cosU_pi_div_two, sinU_pi_div_two]; ring
      have hsβ : sinU T β_rot = cosU T α_rot := by dsimp only [β_rot]; rw [sinU_sub, cosU_pi_div_two, sinU_pi_div_two]; ring
      constructor
      · dsimp only [H1, rotate, affineMap]; rw [hcβ, hsβ, hc_rot, hs_rot]; change c0y / rc0 * c0x + -(c0x / rc0) * c0y + 0 = 0; ring
      · dsimp only [H1, rotate, affineMap]; rw [hcβ, hsβ, hc_rot, hs_rot]
        change c0x / rc0 * c0x + c0y / rc0 * c0y + 0 = rc0
        have hxy : c0x ^ 2 + c0y ^ 2 = rc0 ^ 2 := (sqrtU_sq T (by positivity)).symm
        field_simp [hrc0_pos.ne']; linarith
    -- Step 2b: Apply `step2b_gap_control` to `E₁ := H1 (castM v0) 0` and `F₂ := H1 topM 3`!
    set topM : Fin 3 → Fin (M + 1) := fun _ => ⟨M - 1, by omega⟩
    set botM : Fin 3 → Fin (M + 1) := fun _ => ⟨0, by omega⟩
    set topP : Fin 3 → Fin (M + 1) := fun _ => ⟨M, by omega⟩
    set p_out : Fin 3 → Fin (M + 1) := ![⟨M, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
    set F₂ := H1 topM 3
    have hv0_le_topM : castM v0 ≤ topM := fun j => by change (v0 j).1 ≤ M - 1; have := (v0 j).2; omega
    have hB_sub_F2 : (unitDisk T).toSet ⊆ F₂.toSet := by
      rw [← hH1_v03]; exact (hH1_ord _ _ 3 3).mp ⟨hv0_le_topM, le_rfl⟩
    -- `F₂` is `(2 * (sqrtU T F₂.det - 1))`-nearDisk!
    have hF2_nd_ex : ∃ η₃ : T.carrier, 0 ≤ η₃ ∧ IsInfinitesimal η₃ ∧ F₂.nearDisk η₃ := by
      have hF2_sd : F₂.area / (unitDisk T).area = sqrtU T F₂.det := by
        have hu : (unitDisk T).area = piU T := by simp [ShapeEllipseU.area, unitDisk, ShapeEllipseU.det, sqrtU_one]
        have hpi : 0 < piU T := by have : ofReal T 0 < ofReal T Real.pi := (ofReal_lt_iff T).2 Real.pi_pos; simpa [piU, map_zero] using this
        rw [hu]; dsimp only [ShapeEllipseU.area]; field_simp [hpi.ne']
      have hF2_sd_inf : IsInfinitesimal (sqrtU T F₂.det - 1) := by
        rw [← hF2_sd, ← hH1_v03]; exact hH1_pinch _ _ 3 hv0_le_topM
      have hF2_aMin_ge1 : (1 : T.carrier) ≤ F₂.aMin := by
        obtain ⟨ψ, _, hmin⟩ := exists_principal_angle F₂
        have h1 := (subset_iff_supportFn_le T (unitDisk T) F₂).mp hB_sub_F2 (-sinU T ψ, cosU T ψ)
        have h2 := (subset_iff_supportFn_le T (unitDisk T) F₂).mp hB_sub_F2 (sinU T ψ, -cosU T ψ)
        have hu1 : (unitDisk T).supportFn (-sinU T ψ, cosU T ψ) = 1 := by
          dsimp only [unitDisk, supportFn, halfWidth, quadForm]; simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, neg_sq]; rw [add_comm, cosU_sq_add_sinU_sq, sqrtU_one]
        have hu2 : (unitDisk T).supportFn (sinU T ψ, -cosU T ψ) = 1 := by
          dsimp only [unitDisk, supportFn, halfWidth, quadForm]; simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, neg_sq]; rw [add_comm, cosU_sq_add_sinU_sq, sqrtU_one]
        have hneg : F₂.halfWidth (sinU T ψ, -cosU T ψ) = F₂.halfWidth (-sinU T ψ, cosU T ψ) := by dsimp only [halfWidth, quadForm]; congr 1; ring
        rw [hu1] at h1; rw [hu2] at h2; dsimp only [supportFn] at h1 h2; rw [hneg] at h2; rw [hmin] at h1 h2; linarith
      have hF2_aMax_le : F₂.aMax ≤ sqrtU T F₂.det := by have hprod := aMin_mul_aMax T F₂; nlinarith only [hprod, hF2_aMin_ge1, aMax_pos T F₂]
      refine ⟨2 * (sqrtU T F₂.det - 1), by linarith [aMin_le_aMax T F₂, hF2_aMin_ge1, hF2_aMax_le], ?_, fun θ => ?_⟩
      · rw [show (2 : T.carrier) * (sqrtU T F₂.det - 1) = (sqrtU T F₂.det - 1) * ofReal T 2 by rw [map_ofNat]; ring]
        exact hF2_sd_inf.mul_finite (isFinite_ofReal T 2)
      · have hlo := (subset_iff_supportTheta_le T (unitDisk T) F₂).mp hB_sub_F2 θ
        rw [unitDisk_supportTheta] at hlo
        have h1 := (subset_iff_supportFn_le T (unitDisk T) F₂).mp hB_sub_F2 (-cosU T θ, -sinU T θ)
        have hu : (unitDisk T).supportFn (-cosU T θ, -sinU T θ) = 1 := by
          dsimp only [unitDisk, supportFn, halfWidth, quadForm]; simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, neg_sq]; rw [cosU_sq_add_sinU_sq, sqrtU_one]
        have hneg : F₂.halfWidth (-cosU T θ, -sinU T θ) = F₂.halfWidth (cosU T θ, sinU T θ) := by dsimp only [halfWidth, quadForm]; congr 1; ring
        have hw_le : F₂.halfWidth (cosU T θ, sinU T θ) ≤ F₂.aMax := by
          obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp F₂
          have hq : F₂.quadForm (cosU T θ, sinU T θ) ≤ F₂.aMax ^ 2 := by
            rw [hdec θ]; have : F₂.aMin ^ 2 ≤ F₂.aMax ^ 2 := by nlinarith only [aMin_le_aMax T F₂, aMin_pos T F₂]
            nlinarith only [cosU_sq_add_sinU_sq T (θ - ψ), this, sq_nonneg (sinU T (θ - ψ))]
          have hsr := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos (aMax_pos T F₂)] at hsr
        rw [hu] at h1; dsimp only [supportTheta, supportFn] at hlo h1 ⊢; simp only [mul_neg] at h1; rw [hneg] at h1
        rw [abs_le]; constructor <;> linarith [aMin_le_aMax T F₂, hF2_aMin_ge1, hF2_aMax_le, hlo, h1, hw_le]
    obtain ⟨η₃, hη3_nn, hη3_inf, hF2_nd⟩ := hF2_nd_ex
    -- Extract witness `q_* ∈ H1 (castM v0) 0` whose `(1 + 4 η_h)`-dilation escapes `F₂`!
    have hv0_le_topP : castM v0 ≤ topP := fun j => by change (v0 j).1 ≤ M; have := (v0 j).2; omega
    obtain ⟨η_h, hηh_nn, hηh_inf, _, _, _, _, hcover_0⟩ :=
      homothetic_of_area_pinch ((hH1_ord _ _ 0 0).mp ⟨hv0_le_topP, le_rfl⟩) (hH1_pinch _ _ 0 hv0_le_topP)
    have hpout_not : ¬((H1 p_out 0).toSet ⊆ F₂.toSet) := fun h => by
      have hle := ((hH1_ord p_out topM 0 3).mpr h).1 0
      change M ≤ M - 1 at hle; omega
    rw [Set.not_subset] at hpout_not
    obtain ⟨p_star, hp_mem_out, hp_not_F2⟩ := hpout_not
    have hp_mem_topP : p_star ∈ (H1 topP 0).toSet :=
      ((hH1_ord p_out topP 0 0).mp ⟨fun j => by fin_cases j <;> simp [p_out, topP, Fin.le_def], le_rfl⟩) hp_mem_out
    obtain ⟨q_star, hq_mem, hp_eq_q⟩ := hcover_0 p_star hp_mem_topP
    have hH1_v00_sub : (H1 (castM v0) 0).toSet ⊆ unitDisk2DU T := by
      rw [← unitDisk_toSet, ← hH1_v03]; exact (hH1_ord _ _ 0 3).mp ⟨le_rfl, by decide⟩
    have hH1_v00_area : IsInfinitesimal (H1 (castM v0) 0).area := by
      have : (H1 (castM v0) 0).area = (H0 (castM v0) 0).area := by
        dsimp only [H1, rotate]; rw [affineMap_area]
        have : cosU T β_rot * cosU T β_rot - -sinU T β_rot * sinU T β_rot = 1 := by linarith [cosU_sq_add_sinU_sq T β_rot]
        rw [this, abs_one, one_mul]
      rwa [this]
    have hH1_v00_osc : IsInnerCurvOsc (H1 (castM v0) 0) (unitDisk T) := by
      rw [← hH1_v03]; dsimp only [H1, rotate]; rw [isInnerCurvOsc_affineMap, hH0_v03]; exact hH0_v00_osc
    have h2ηh_inf : IsInfinitesimal (2 * η_h) := by
      rw [show (2 : T.carrier) * η_h = η_h * ofReal T 2 by rw [map_ofNat]; ring]
      exact hηh_inf.mul_finite (isFinite_ofReal T 2)
    have hstep2b := step2b_gap_control hH1_v00_sub hB_sub_F2 hη3_nn hη3_inf hF2_nd
      hH1_v00_c.1 (by rw [hH1_v00_c.2]; exact hrc0_pos) hH1_v00_area hH1_v00_osc
      (by linarith) h2ηh_inf hq_mem (by
        have heq : (1 + 2 * (2 * η_h)) = 1 + 4 * η_h := by ring
        rwa [heq, ← hp_eq_q])
    -- Now normalize ALL of `H1` by `F₂.northNorm` → global frame `G` with `G topM 3 = unitDisk T`!
    let G : (Fin 3 → Fin (M + 1)) → Fin 4 → ShapeEllipseU T := fun z a => F₂.northNorm (H1 z a)
    have hG_top3 : G topM 3 = unitDisk T := northNorm_self_eq_unitDisk F₂
    have hG_ord : ∀ x y a b, (x ≤ y ∧ a ≤ b) ↔ (G x a).toSet ⊆ (G y b).toSet := fun x y a b => by
      dsimp only [G, northNorm]; rw [affineMap_subset_iff]; exact hH1_ord x y a b
    have hdet_F2_ne : sqrtU T (F₂.s22 / F₂.det) * (1 / sqrtU T F₂.s22) - -F₂.s12 / sqrtU T (F₂.s22 * F₂.det) * 0 ≠ 0 := by
      simp only [mul_zero, sub_zero]; exact mul_ne_zero (sqrtU_pos T (div_pos F₂.s22_pos F₂.det_pos)).ne' (one_div_ne_zero (sqrtU_pos T F₂.s22_pos).ne')
    have hG_area_eq : ∀ z a, (G z a).area = |sqrtU T (F₂.s22 / F₂.det) * (1 / sqrtU T F₂.s22) -
        -F₂.s12 / sqrtU T (F₂.s22 * F₂.det) * 0| * (H1 z a).area := fun z a => by
      dsimp only [G, northNorm]; exact affineMap_area _ _ _ _ _ _ _ _
    have hG_area : ∀ x y a b, a < b → IsLittleO (G x a).area (G y b).area := fun x y a b hab => by
      rw [isLittleO_pos_iff (G x a).area_pos.le (G y b).area_pos]; intro C hC
      have ha := (isLittleO_pos_iff (H1 x a).area_pos.le (H1 y b).area_pos).mp (hH1_area x y a b hab) C hC
      rw [hG_area_eq, hG_area_eq]
      have h2 := mul_le_mul_of_nonneg_left ha (abs_pos.mpr hdet_F2_ne).le
      linarith only [h2, show |sqrtU T (F₂.s22 / F₂.det) * (1 / sqrtU T F₂.s22) - -F₂.s12 / sqrtU T (F₂.s22 * F₂.det) * 0| *
        (ofReal T C * (H1 x a).area) = ofReal T C * (|sqrtU T (F₂.s22 / F₂.det) * (1 / sqrtU T F₂.s22) -
        -F₂.s12 / sqrtU T (F₂.s22 * F₂.det) * 0| * (H1 x a).area) by ring]
    have hG_pinch : ∀ x y a, x ≤ y → IsInfinitesimal ((G y a).area / (G x a).area - 1) := fun x y a hxy => by
      have hrat : (G y a).area / (G x a).area = (H1 y a).area / (H1 x a).area := by
        rw [hG_area_eq, hG_area_eq]; exact mul_div_mul_left _ _ (abs_pos.mpr hdet_F2_ne).ne'
      rw [hrat]; exact hH1_pinch x y a hxy
    have hG_subB : ∀ (z : Fin 3 → Fin M) (a : Fin 4), (G (castM z) a).toSet ⊆ unitDisk2DU T := fun z a => by
      rw [← unitDisk_toSet, ← hG_top3]
      exact (hG_ord _ _ a 3).mp ⟨fun j => by change (z j).1 ≤ M - 1; have := (z j).2; omega, Fin.le_last a⟩
    have hG_osc : ∀ k : Fin 3, let vk := match k with | 0 => v0 | 1 => v1 | 2 => v2
        IsInnerCurvOsc (G (castM vk) k.castSucc) (G (castM vk) 3) := fun k => by
      dsimp only [G, H1, H0, northNorm, rotate]
      rw [isInnerCurvOsc_affineMap, isInnerCurvOsc_affineMap, isInnerCurvOsc_affineMap]
      fin_cases k
      · exact hv0_osc
      · exact hv1_osc
      · exact hv2_osc
    -- Slice `3` on `[M]³` is uniformly `ηG3`-nearDisk!
    have hG_bot3_sub : (G botM 3).toSet ⊆ unitDisk2DU T := by
      rw [← unitDisk_toSet, ← hG_top3]; exact (hG_ord botM topM 3 3).mp ⟨fun j => Nat.zero_le _, le_rfl⟩
    obtain ⟨hηG3_nn, hηG3_inf, hG_bot3_nd⟩ := nearDisk_of_area_pinch (e := G botM 3) hG_bot3_sub
      (by rw [← hG_top3]; exact hG_pinch botM topM 3 (fun j => Nat.zero_le _))
    set ηG3 := 2 * (1 - sqrtU T (G botM 3).det)
    have hG3_nd : ∀ z : Fin 3 → Fin M, (G (castM z) 3).nearDisk ηG3 := fun z θ => by
      have h1 := (subset_iff_supportTheta_le T _ _).mp ((hG_ord botM (castM z) 3 3).mp ⟨fun j => Nat.zero_le _, le_rfl⟩) θ
      have h2 := (subset_iff_supportTheta_le T _ _).mp ((hG_ord (castM z) topM 3 3).mp ⟨fun j => by change (z j).1 ≤ M - 1; have := (z j).2; omega, le_rfl⟩) θ
      rw [hG_top3, unitDisk_supportTheta] at h2
      rw [abs_le]; constructor <;> linarith [(abs_le.mp (hG_bot3_nd θ)).1, hηG3_nn]
    -- Reference minor semi-axes `b0, b1, b2`!
    set b0 := (G (castM v0) 0).aMin
    set b1 := (G (castM v1) 1).aMin
    set b2 := (G (castM v2) 2).aMin
    have hb0_pos : 0 < b0 := aMin_pos T _; have hb1_pos : 0 < b1 := aMin_pos T _; have hb2_pos : 0 < b2 := aMin_pos T _
    -- From `hstep2b.2.2` + `nearDisk_northNorm_aMax_aMin_ratio`, `1 - (G (castM v0) 0).supportFn (0, 1) = o(b0)`!
    have hG_v00_gap : IsLittleO (1 - (G (castM v0) 0).supportFn (0, 1)) b0 := by
      have hrat := (nearDisk_northNorm_aMax_aMin_ratio hη3_nn hη3_inf hF2_nd (H1 (castM v0) 0)).2
      have hge : (1 / 2 : T.carrier) ≤ b0 / (H1 (castM v0) 0).aMin := by
        have h := (isInfinitesimal_iff_lt.mp hrat) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
      refine ⟨hb0_pos.ne', ?_⟩
      have heq : (1 - (G (castM v0) 0).supportFn (0, 1)) / b0 =
          ((1 - (G (castM v0) 0).supportFn (0, 1)) / (H1 (castM v0) 0).aMin) * ((H1 (castM v0) 0).aMin / b0) := by
        field_simp [hb0_pos.ne', (aMin_pos T (H1 (castM v0) 0)).ne']
      rw [heq]
      exact hstep2b.2.2.2.mul_finite ⟨2, by
        rw [abs_of_pos (div_pos (aMin_pos T _) hb0_pos), map_ofNat, div_le_iff₀ hb0_pos]
        have := (le_div_iff₀ (aMin_pos T _)).mp hge; linarith⟩
    -- Transfer `1 - (G botM 0).supportFn (0, 1) = o(b0)` via `supportFn_gap_of_area_pinch`!
    -- First show `(G (castM v0) 0).halfWidth (0, 1) ≤ 2 * b0` (since `G (castM v0) 0` is a horocycle with `1 - h(0,1) = o(b0)`!)
    have hG_v00_horo : IsInfinitesimal (G (castM v0) 0).aMax ∧
        IsInfinitesimal ((G (castM v0) 0).aMax ^ 2 / b0 - 1) ∧
        IsInfinitesimal ((G (castM v0) 0).halfWidth (0, 1) / b0 - 1) := by
      have hG0_sub : (G (castM v0) 0).toSet ⊆ unitDisk2DU T := hG_subB v0 0
      -- `G (castM v0) 0` is `F₂.northNorm (H1 (castM v0) 0)` where `H1 (castM v0) 0` has `a ∈ m_K`, `a²/b = 1 + o(1)`, `w(0,1)/b = 1 + o(1)`!
      -- Even simpler: use `G (castM v0) 3` (`ηG3`-nearDisk) + `horocycle_of_innerCurvOsc` + `horocycle_width_at_north`!
      set G03 := G (castM v0) 3
      set E0' := G03.northNorm (G (castM v0) 0)
      have hE0'_sub : E0'.toSet ⊆ unitDisk2DU T := by
        rw [← unitDisk_toSet, ← northNorm_self_eq_unitDisk G03]; dsimp only [E0', northNorm]; rw [affineMap_subset_iff]
        exact (hG_ord _ _ 0 3).mp ⟨le_rfl, by decide⟩
      have hE0'_osc : IsInnerCurvOsc E0' (unitDisk T) := by
        rw [← northNorm_self_eq_unitDisk G03]; dsimp only [E0', northNorm]; rw [isInnerCurvOsc_affineMap]; exact hG_osc 0
      have hE0'_area : IsInfinitesimal E0'.area := by
        have h1 : IsLittleO E0'.area (unitDisk T).area := by
          rw [← northNorm_self_eq_unitDisk G03, isLittleO_pos_iff E0'.area_pos.le (G03.northNorm G03).area_pos]; intro C hC
          have ha := (isLittleO_pos_iff (G (castM v0) 0).area_pos.le G03.area_pos).mp (hG_area _ _ 0 3 (by decide)) C hC
          have hd : sqrtU T (G03.s22 / G03.det) * (1 / sqrtU T G03.s22) - -G03.s12 / sqrtU T (G03.s22 * G03.det) * 0 ≠ 0 := by
            simp only [mul_zero, sub_zero]; exact mul_ne_zero (sqrtU_pos T (div_pos G03.s22_pos G03.det_pos)).ne' (one_div_ne_zero (sqrtU_pos T G03.s22_pos).ne')
          dsimp only [E0', northNorm]; rw [affineMap_area, affineMap_area]
          have h2 := mul_le_mul_of_nonneg_left ha (abs_pos.mpr hd).le
          linarith only [h2, show |sqrtU T (G03.s22 / G03.det) * (1 / sqrtU T G03.s22) - -G03.s12 / sqrtU T (G03.s22 * G03.det) * 0| *
            (ofReal T C * (G (castM v0) 0).area) = ofReal T C * (|sqrtU T (G03.s22 / G03.det) * (1 / sqrtU T G03.s22) -
            -G03.s12 / sqrtU T (G03.s22 * G03.det) * 0| * (G (castM v0) 0).area) by ring]
        have hu : (unitDisk T).area = piU T := by simp [ShapeEllipseU.area, unitDisk, ShapeEllipseU.det, sqrtU_one]
        have hpi : 0 < piU T := by have : ofReal T 0 < ofReal T Real.pi := (ofReal_lt_iff T).2 Real.pi_pos; simpa [piU, map_zero] using this
        have hpi4 : piU T < 4 := by have : ofReal T Real.pi < ofReal T 4 := ofReal_strictMono T Real.pi_lt_four; simpa [piU, map_ofNat] using this
        rw [hu] at h1; rw [isInfinitesimal_iff_lt]; intro ε hε
        have h2 := (isLittleO_pos_iff E0'.area_pos.le hpi).mp h1 (4 / ε) (by positivity)
        have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
        rw [map_div₀, map_ofNat] at h2; rw [abs_of_pos E0'.area_pos]
        have hm := mul_le_mul_of_nonneg_right h2 hεT.le
        rw [show (4 : T.carrier) / ofReal T ε * E0'.area * ofReal T ε = 4 * E0'.area by field_simp [hεT.ne']] at hm
        nlinarith only [hm, hpi4, hεT]
      obtain ⟨θ_p', hmax', _, _, ha_inf', ha2b', hwb', _⟩ := horocycle_of_innerCurvOsc hE0'_sub hE0'_area hE0'_osc
      obtain ⟨hrat_a, hrat_b⟩ := nearDisk_northNorm_aMax_aMin_ratio hηG3_nn hηG3_inf (hG3_nd v0) (G (castM v0) 0)
      have ha_ge : (1 / 2 : T.carrier) ≤ E0'.aMax / (G (castM v0) 0).aMax := by
        have h := (isInfinitesimal_iff_lt.mp hrat_a) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
      have hb_ge : (1 / 2 : T.carrier) ≤ E0'.aMin / b0 := by
        have h := (isInfinitesimal_iff_lt.mp hrat_b) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
      have ha_inf0 : IsInfinitesimal (G (castM v0) 0).aMax := by
        have heq : (G (castM v0) 0).aMax = E0'.aMax * ((G (castM v0) 0).aMax / E0'.aMax) := by field_simp [(aMax_pos T E0').ne']
        rw [heq]; exact ha_inf'.mul_finite ⟨2, by
          rw [abs_of_pos (div_pos (aMax_pos T _) (aMax_pos T _)), map_ofNat, div_le_iff₀ (aMax_pos T _)]
          have := (le_div_iff₀ (aMax_pos T _)).mp ha_ge; linarith⟩
      have ha2b0 : IsInfinitesimal ((G (castM v0) 0).aMax ^ 2 / b0 - 1) := by
        have hf1 : IsFinite (1 : T.carrier) := by simpa only [map_one] using isFinite_ofReal T 1
        have hinv_inf : ∀ {x : T.carrier}, 0 < x → IsInfinitesimal (x - 1) → IsInfinitesimal (x⁻¹ - 1) := by
          intro x hx hxi
          have hge : (1 / 2 : T.carrier) ≤ x := by have h := (isInfinitesimal_iff_lt.mp hxi) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
          have heq : x⁻¹ - 1 = -(x - 1) * x⁻¹ := by field_simp [hx.ne']; ring
          rw [heq]; exact hxi.neg.mul_finite ⟨2, by rw [abs_of_pos (inv_pos.mpr hx), map_ofNat, inv_le_comm₀ hx two_pos]; simpa only [one_div] using hge⟩
        have hra_inv := hinv_inf (div_pos (aMax_pos T E0') (aMax_pos T (G (castM v0) 0))) hrat_a
        have hra_fin : IsFinite ((E0'.aMax / (G (castM v0) 0).aMax)⁻¹) := by have := hra_inv.isFinite.add hf1; rwa [sub_add_cancel] at this
        have hrb_fin : IsFinite (E0'.aMin / b0) := by have := hrat_b.isFinite.add hf1; rwa [sub_add_cancel] at this
        have hprod1 : IsInfinitesimal ((E0'.aMax / (G (castM v0) 0).aMax)⁻¹ ^ 2 - 1) := by
          set X := (E0'.aMax / (G (castM v0) 0).aMax)⁻¹
          rw [show X ^ 2 - 1 = (X - 1) * (X + 1) by ring]; exact hra_inv.mul_finite (hra_fin.add hf1)
        have heq : (G (castM v0) 0).aMax ^ 2 / b0 =
            (E0'.aMax ^ 2 / E0'.aMin) * (E0'.aMin / b0) * ((E0'.aMax / (G (castM v0) 0).aMax)⁻¹ ^ 2) := by
          field_simp [(aMax_pos T E0').ne', (aMax_pos T (G (castM v0) 0)).ne', (aMin_pos T E0').ne', hb0_pos.ne']
        rw [heq]
        set X1 := E0'.aMax ^ 2 / E0'.aMin; set X2 := E0'.aMin / b0; set X3 := (E0'.aMax / (G (castM v0) 0).aMax)⁻¹ ^ 2
        have hX1_f : IsFinite X1 := by have := ha2b'.isFinite.add hf1; rwa [sub_add_cancel] at this
        have h12 : IsInfinitesimal (X1 * X2 - 1) := by
          rw [show X1 * X2 - 1 = (X1 - 1) * X2 + (X2 - 1) by ring]; exact (ha2b'.mul_finite hrb_fin).add hrat_b
        have h12_f : IsFinite (X1 * X2) := by have := h12.isFinite.add hf1; rwa [sub_add_cancel] at this
        rw [show X1 * X2 * X3 - 1 = (X3 - 1) * (X1 * X2) + (X1 * X2 - 1) by ring]
        exact (hprod1.mul_finite h12_f).add h12
      -- `1 - E0'.supportFn (0, 1) = (G03.supportFn (0, 1) - (G (castM v0) 0).supportFn (0, 1)) / √G03.s22 = o(E0'.aMin)`!
      have hE0'_gap : IsLittleO (1 - E0'.supportFn (0, 1)) E0'.aMin := by
        rw [northNorm_north_gap]
        have hsG_ge : (1 / 2 : T.carrier) ≤ sqrtU T G03.s22 := by
          have h1 := (abs_le.mp (hG3_nd v0 (piU T / 2))).1; have h2 := (abs_le.mp (hG3_nd v0 (-(piU T / 2)))).1
          have hsf1 : G03.supportTheta (piU T / 2) = G03.cy + sqrtU T G03.s22 := by simp [supportTheta, supportFn, halfWidth, quadForm, cosU_pi_div_two, sinU_pi_div_two]
          have hsf2 : G03.supportTheta (-(piU T / 2)) = -G03.cy + sqrtU T G03.s22 := by simp [supportTheta, supportFn, halfWidth, quadForm, cosU_neg, cosU_pi_div_two, sinU_neg, sinU_pi_div_two]
          have hη_sm := (isInfinitesimal_iff_lt.mp hηG3_inf) (1 / 2) (by norm_num); rw [abs_of_nonneg hηG3_nn, map_div₀, map_one, map_ofNat] at hη_sm
          rw [hsf1] at h1; rw [hsf2] at h2; linarith
        have hG03_le1 : G03.supportFn (0, 1) ≤ 1 := (aMax_le_one_of_subset_unitDisk (hG_subB v0 3)).2 (0, 1) (by norm_num)
        have hdiff_nn : 0 ≤ G03.supportFn (0, 1) - (G (castM v0) 0).supportFn (0, 1) := by
          have := (subset_iff_supportFn_le T _ _).mp ((hG_ord (castM v0) (castM v0) 0 3).mp ⟨le_rfl, by decide⟩) (0, 1); linarith
        refine ⟨(aMin_pos T E0').ne', ?_⟩
        rw [isInfinitesimal_iff_lt]; intro ε hε
        have h1 := (isInfinitesimal_iff_lt.mp hG_v00_gap.2) (ε / 4) (by positivity)
        have hgap0_nn : 0 ≤ 1 - (G (castM v0) 0).supportFn (0, 1) := by
          have := (aMax_le_one_of_subset_unitDisk hG0_sub).2 (0, 1) (by norm_num); linarith
        rw [abs_div, abs_of_nonneg hgap0_nn, abs_of_pos hb0_pos, div_lt_iff₀ hb0_pos, map_div₀, map_ofNat] at h1
        rw [abs_div, abs_div, abs_of_nonneg hdiff_nn, abs_of_pos (sqrtU_pos T G03.s22_pos), abs_of_pos (aMin_pos T E0'),
          div_lt_iff₀ (aMin_pos T E0'), div_lt_iff₀ (sqrtU_pos T G03.s22_pos)]
        have hbm : (1 / 2 : T.carrier) * b0 ≤ E0'.aMin := by have := (le_div_iff₀ hb0_pos).mp hb_ge; linarith
        have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
        have hprod : (1 / 4 : T.carrier) * b0 ≤ E0'.aMin * sqrtU T G03.s22 := by nlinarith only [hbm, hsG_ge, hb0_pos]
        have hmul : (ofReal T ε / 4) * b0 ≤ ofReal T ε * (E0'.aMin * sqrtU T G03.s22) := by nlinarith only [hprod, hεT]
        linarith only [h1, hG03_le1, hmul]
      obtain ⟨hw_E0', _⟩ := horocycle_width_at_north hE0'_sub ha_inf' ha2b' θ_p' hmax' hwb' hE0'_gap
      -- `E0'.halfWidth (0, 1) = (G (castM v0) 0).halfWidth (0, 1) / √G03.s22`!
      have hsG_inf : IsInfinitesimal (sqrtU T G03.s22 - 1) := by
        have h1 := abs_le.mp (hG3_nd v0 (piU T / 2)); have h2 := abs_le.mp (hG3_nd v0 (-(piU T / 2)))
        have hsf1 : G03.supportTheta (piU T / 2) = G03.cy + sqrtU T G03.s22 := by simp [supportTheta, supportFn, halfWidth, quadForm, cosU_pi_div_two, sinU_pi_div_two]
        have hsf2 : G03.supportTheta (-(piU T / 2)) = -G03.cy + sqrtU T G03.s22 := by simp [supportTheta, supportFn, halfWidth, quadForm, cosU_neg, cosU_pi_div_two, sinU_neg, sinU_pi_div_two]
        rw [hsf1] at h1; rw [hsf2] at h2
        have hbd : |sqrtU T G03.s22 - 1| ≤ ηG3 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [isInfinitesimal_iff_lt]; intro ε hε
        have h := (isInfinitesimal_iff_lt.mp hηG3_inf) ε hε; rw [abs_of_nonneg hηG3_nn] at h; linarith
      have hw_rel : (G (castM v0) 0).halfWidth (0, 1) / b0 = (E0'.halfWidth (0, 1) / E0'.aMin) * (E0'.aMin / b0) * sqrtU T G03.s22 := by
        have hw_eq' : E0'.halfWidth (0, 1) = (G (castM v0) 0).halfWidth (0, 1) / sqrtU T G03.s22 := by
          dsimp only [E0', northNorm, affineMap, halfWidth, quadForm]
          simp only [zero_mul, mul_zero, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0), one_pow, mul_one]
          rw [div_pow, one_pow, ← mul_div_assoc, mul_comm _ (1 : T.carrier), one_mul,
            sqrtU_div T (G (castM v0) 0).s22_pos.le, sqrtU_sq_eq_abs, abs_of_pos (sqrtU_pos T G03.s22_pos)]
        rw [hw_eq']; field_simp [(aMin_pos T E0').ne', hb0_pos.ne', (sqrtU_pos T G03.s22_pos).ne']
      have hf1 : IsFinite (1 : T.carrier) := by simpa only [map_one] using isFinite_ofReal T 1
      have hX1_f : IsFinite (E0'.halfWidth (0, 1) / E0'.aMin) := by have := hw_E0'.isFinite.add hf1; rwa [sub_add_cancel] at this
      have hX2_f : IsFinite (E0'.aMin / b0) := by have := hrat_b.isFinite.add hf1; rwa [sub_add_cancel] at this
      have h12 : IsInfinitesimal ((E0'.halfWidth (0, 1) / E0'.aMin) * (E0'.aMin / b0) - 1) := by
        rw [show (E0'.halfWidth (0, 1) / E0'.aMin) * (E0'.aMin / b0) - 1 =
          (E0'.halfWidth (0, 1) / E0'.aMin - 1) * (E0'.aMin / b0) + (E0'.aMin / b0 - 1) by ring]
        exact (hw_E0'.mul_finite hX2_f).add hrat_b
      have h12_f : IsFinite ((E0'.halfWidth (0, 1) / E0'.aMin) * (E0'.aMin / b0)) := by have := h12.isFinite.add hf1; rwa [sub_add_cancel] at this
      refine ⟨ha_inf0, ha2b0, ?_⟩
      rw [hw_rel, show (E0'.halfWidth (0, 1) / E0'.aMin) * (E0'.aMin / b0) * sqrtU T G03.s22 - 1 =
        (sqrtU T G03.s22 - 1) * ((E0'.halfWidth (0, 1) / E0'.aMin) * (E0'.aMin / b0)) +
        ((E0'.halfWidth (0, 1) / E0'.aMin) * (E0'.aMin / b0) - 1) by ring]
      exact (hsG_inf.mul_finite h12_f).add h12
    -- Uniform north-pole gap `1 - (G (castM z) a).supportFn (0, 1) = o(b0)` for ALL `z ∈ [M]³` and `a : Fin 4`!
    have hG_bot0_gap : IsLittleO (1 - (G botM 0).supportFn (0, 1)) b0 := by
      obtain ⟨η_b, hηb0, hηb_inf, hgap_sf⟩ := supportFn_gap_of_area_pinch
        ((hG_ord botM (castM v0) 0 0).mp ⟨fun j => Nat.zero_le _, le_rfl⟩)
        (hG_pinch botM (castM v0) 0 (fun j => Nat.zero_le _))
      have hw_le2 : (G (castM v0) 0).halfWidth (0, 1) ≤ 2 * b0 := by
        have h := (isInfinitesimal_iff_lt.mp hG_v00_horo.2.2) 1 one_pos; rw [map_one] at h
        have := (div_le_iff₀ hb0_pos).mp (show (G (castM v0) 0).halfWidth (0, 1) / b0 ≤ 2 by linarith [(abs_le.mp h.le).2]); linarith
      have h1 := hgap_sf (0, 1)
      have hgap_bot_nn : 0 ≤ 1 - (G botM 0).supportFn (0, 1) := by
        have hbot_sub : (G botM 0).toSet ⊆ unitDisk2DU T := by
          rw [← unitDisk_toSet, ← hG_top3]; exact (hG_ord botM topM 0 3).mp ⟨fun j => Nat.zero_le _, by decide⟩
        have := (aMax_le_one_of_subset_unitDisk hbot_sub).2 (0, 1) (by norm_num)
        linarith
      have hgap_v0_nn : 0 ≤ 1 - (G (castM v0) 0).supportFn (0, 1) := by
        have := (aMax_le_one_of_subset_unitDisk (hG_subB v0 0)).2 (0, 1) (by norm_num); linarith
      refine ⟨hb0_pos.ne', ?_⟩
      rw [isInfinitesimal_iff_lt]; intro ε hε
      have hg1 := (isInfinitesimal_iff_lt.mp hG_v00_gap.2) (ε / 2) (by positivity)
      have hg2 := (isInfinitesimal_iff_lt.mp hηb_inf) (ε / 4) (by positivity)
      rw [abs_div, abs_of_nonneg hgap_v0_nn, abs_of_pos hb0_pos, div_lt_iff₀ hb0_pos, map_div₀, map_ofNat] at hg1
      rw [abs_of_nonneg hηb0, map_div₀, map_ofNat] at hg2
      rw [abs_div, abs_of_nonneg hgap_bot_nn, abs_of_pos hb0_pos, div_lt_iff₀ hb0_pos]
      have h2 : η_b * (G (castM v0) 0).halfWidth (0, 1) ≤ (ofReal T ε / 2) * b0 := by nlinarith only [hg2, hw_le2, hηb0, hb0_pos]
      linarith only [h1, hg1, h2]
    have hG_all_gap : ∀ (z : Fin 3 → Fin M) (a : Fin 4), IsLittleO (1 - (G (castM z) a).supportFn (0, 1)) b0 := fun z a => by
      have hle := (subset_iff_supportFn_le T _ _).mp ((hG_ord botM (castM z) 0 a).mp ⟨fun j => Nat.zero_le _, Fin.zero_le a⟩) (0, 1)
      have hnn : 0 ≤ 1 - (G (castM z) a).supportFn (0, 1) := by
        have := (aMax_le_one_of_subset_unitDisk (hG_subB z a)).2 (0, 1) (by norm_num); linarith
      have hnn0 : 0 ≤ 1 - (G botM 0).supportFn (0, 1) := by linarith
      refine ⟨hb0_pos.ne', ?_⟩
      rw [isInfinitesimal_iff_lt]; intro ε hε
      have h := (isInfinitesimal_iff_lt.mp hG_bot0_gap.2) ε hε
      rw [abs_div, abs_of_nonneg hnn0, abs_of_pos hb0_pos, div_lt_iff₀ hb0_pos] at h
      rw [abs_div, abs_of_nonneg hnn, abs_of_pos hb0_pos, div_lt_iff₀ hb0_pos]; linarith
    -- Helper: extract horocycle + north-pole curvature properties for slices `k = 1, 2`!
    have hslice_horo : ∀ (k : Fin 3), let vk := match k with | 0 => v0 | 1 => v1 | 2 => v2
        let e := G (castM vk) k.castSucc
        IsInfinitesimal e.aMax ∧ IsInfinitesimal (e.aMax ^ 2 / e.aMin - 1) := fun k => by
      dsimp only
      set vk := match k with | 0 => v0 | 1 => v1 | 2 => v2
      set e := G (castM vk) k.castSucc
      set Gk3 := G (castM vk) 3
      set Ek' := Gk3.northNorm e
      have hEk'_sub : Ek'.toSet ⊆ unitDisk2DU T := by
        rw [← unitDisk_toSet, ← northNorm_self_eq_unitDisk Gk3]; dsimp only [Ek', northNorm]; rw [affineMap_subset_iff]
        exact (hG_ord _ _ k.castSucc 3).mp ⟨le_rfl, Fin.le_last _⟩
      have hEk'_osc : IsInnerCurvOsc Ek' (unitDisk T) := by
        rw [← northNorm_self_eq_unitDisk Gk3]; dsimp only [Ek', northNorm]; rw [isInnerCurvOsc_affineMap]; exact hG_osc k
      have hEk'_area : IsInfinitesimal Ek'.area := by
        have h1 : IsLittleO Ek'.area (unitDisk T).area := by
          rw [← northNorm_self_eq_unitDisk Gk3, isLittleO_pos_iff Ek'.area_pos.le (Gk3.northNorm Gk3).area_pos]; intro C hC
          have ha := (isLittleO_pos_iff e.area_pos.le Gk3.area_pos).mp (hG_area _ _ k.castSucc 3 (by have := k.2; change k.1 < 3; omega)) C hC
          have hd : sqrtU T (Gk3.s22 / Gk3.det) * (1 / sqrtU T Gk3.s22) - -Gk3.s12 / sqrtU T (Gk3.s22 * Gk3.det) * 0 ≠ 0 := by
            simp only [mul_zero, sub_zero]; exact mul_ne_zero (sqrtU_pos T (div_pos Gk3.s22_pos Gk3.det_pos)).ne' (one_div_ne_zero (sqrtU_pos T Gk3.s22_pos).ne')
          dsimp only [Ek', northNorm]; rw [affineMap_area, affineMap_area]
          have h2 := mul_le_mul_of_nonneg_left ha (abs_pos.mpr hd).le
          linarith only [h2, show |sqrtU T (Gk3.s22 / Gk3.det) * (1 / sqrtU T Gk3.s22) - -Gk3.s12 / sqrtU T (Gk3.s22 * Gk3.det) * 0| *
            (ofReal T C * e.area) = ofReal T C * (|sqrtU T (Gk3.s22 / Gk3.det) * (1 / sqrtU T Gk3.s22) -
            -Gk3.s12 / sqrtU T (Gk3.s22 * Gk3.det) * 0| * e.area) by ring]
        have hu : (unitDisk T).area = piU T := by simp [ShapeEllipseU.area, unitDisk, ShapeEllipseU.det, sqrtU_one]
        have hpi : 0 < piU T := by have : ofReal T 0 < ofReal T Real.pi := (ofReal_lt_iff T).2 Real.pi_pos; simpa [piU, map_zero] using this
        have hpi4 : piU T < 4 := by have : ofReal T Real.pi < ofReal T 4 := ofReal_strictMono T Real.pi_lt_four; simpa [piU, map_ofNat] using this
        rw [hu] at h1; rw [isInfinitesimal_iff_lt]; intro ε hε
        have h2 := (isLittleO_pos_iff Ek'.area_pos.le hpi).mp h1 (4 / ε) (by positivity)
        have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
        rw [map_div₀, map_ofNat] at h2; rw [abs_of_pos Ek'.area_pos]
        have hm := mul_le_mul_of_nonneg_right h2 hεT.le
        rw [show (4 : T.carrier) / ofReal T ε * Ek'.area * ofReal T ε = 4 * Ek'.area by field_simp [hεT.ne']] at hm
        nlinarith only [hm, hpi4, hεT]
      obtain ⟨_, _, _, _, ha_inf', ha2b', _, _⟩ := horocycle_of_innerCurvOsc hEk'_sub hEk'_area hEk'_osc
      obtain ⟨hrat_a, hrat_b⟩ := nearDisk_northNorm_aMax_aMin_ratio hηG3_nn hηG3_inf (hG3_nd vk) e
      have ha_ge : (1 / 2 : T.carrier) ≤ Ek'.aMax / e.aMax := by
        have h := (isInfinitesimal_iff_lt.mp hrat_a) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
      have ha_inf_e : IsInfinitesimal e.aMax := by
        have heq : e.aMax = Ek'.aMax * (e.aMax / Ek'.aMax) := by field_simp [(aMax_pos T Ek').ne']
        rw [heq]; exact ha_inf'.mul_finite ⟨2, by
          rw [abs_of_pos (div_pos (aMax_pos T _) (aMax_pos T _)), map_ofNat, div_le_iff₀ (aMax_pos T _)]
          have := (le_div_iff₀ (aMax_pos T _)).mp ha_ge; linarith⟩
      have hf1 : IsFinite (1 : T.carrier) := by simpa only [map_one] using isFinite_ofReal T 1
      have hinv_inf : ∀ {x : T.carrier}, 0 < x → IsInfinitesimal (x - 1) → IsInfinitesimal (x⁻¹ - 1) := by
        intro x hx hxi
        have hge : (1 / 2 : T.carrier) ≤ x := by have h := (isInfinitesimal_iff_lt.mp hxi) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
        have heq : x⁻¹ - 1 = -(x - 1) * x⁻¹ := by field_simp [hx.ne']; ring
        rw [heq]; exact hxi.neg.mul_finite ⟨2, by rw [abs_of_pos (inv_pos.mpr hx), map_ofNat, inv_le_comm₀ hx two_pos]; simpa only [one_div] using hge⟩
      have hra_inv := hinv_inf (div_pos (aMax_pos T Ek') (aMax_pos T e)) hrat_a
      have hra_fin : IsFinite ((Ek'.aMax / e.aMax)⁻¹) := by have := hra_inv.isFinite.add hf1; rwa [sub_add_cancel] at this
      have hrb_fin : IsFinite (Ek'.aMin / e.aMin) := by have := hrat_b.isFinite.add hf1; rwa [sub_add_cancel] at this
      have hprod1 : IsInfinitesimal ((Ek'.aMax / e.aMax)⁻¹ ^ 2 - 1) := by
        set X := (Ek'.aMax / e.aMax)⁻¹
        rw [show X ^ 2 - 1 = (X - 1) * (X + 1) by ring]; exact hra_inv.mul_finite (hra_fin.add hf1)
      have ha2b_e : IsInfinitesimal (e.aMax ^ 2 / e.aMin - 1) := by
        have heq : e.aMax ^ 2 / e.aMin = (Ek'.aMax ^ 2 / Ek'.aMin) * (Ek'.aMin / e.aMin) * ((Ek'.aMax / e.aMax)⁻¹ ^ 2) := by
          field_simp [(aMax_pos T Ek').ne', (aMax_pos T e).ne', (aMin_pos T Ek').ne', (aMin_pos T e).ne']
        rw [heq]
        set X1 := Ek'.aMax ^ 2 / Ek'.aMin; set X2 := Ek'.aMin / e.aMin; set X3 := (Ek'.aMax / e.aMax)⁻¹ ^ 2
        have h12 : IsInfinitesimal (X1 * X2 - 1) := by
          rw [show X1 * X2 - 1 = (X1 - 1) * X2 + (X2 - 1) by ring]; exact (ha2b'.mul_finite hrb_fin).add hrat_b
        have h12_f : IsFinite (X1 * X2) := by have := h12.isFinite.add hf1; rwa [sub_add_cancel] at this
        rw [show X1 * X2 * X3 - 1 = (X3 - 1) * (X1 * X2) + (X1 * X2 - 1) by ring]
        exact (hprod1.mul_finite h12_f).add h12
      exact ⟨ha_inf_e, ha2b_e⟩
    -- Deduce `b0 ≪ b1 ≪ b2 ∈ m_K` from `area = π a b = π b^(3/2)(1 + o(1))`!
    have hb_littleO : ∀ (e₁ e₂ : ShapeEllipseU T),
        IsLittleO e₁.area e₂.area →
        IsInfinitesimal (e₁.aMax ^ 2 / e₁.aMin - 1) →
        IsInfinitesimal (e₂.aMax ^ 2 / e₂.aMin - 1) →
        IsLittleO e₁.aMin e₂.aMin := by
      intro e₁ e₂ hA h1 h2
      have hpi : 0 < piU T := by have : ofReal T 0 < ofReal T Real.pi := (ofReal_lt_iff T).2 Real.pi_pos; simpa [piU, map_zero] using this
      have ha1_ge : (1 / 2 : T.carrier) * e₁.aMin ≤ e₁.aMax ^ 2 := by
        have h := (isInfinitesimal_iff_lt.mp h1) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h
        have := (le_div_iff₀ (aMin_pos T e₁)).mp (show 1 / 2 ≤ e₁.aMax ^ 2 / e₁.aMin by linarith [(abs_le.mp h.le).1]); linarith
      have ha2_le : e₂.aMax ^ 2 ≤ 2 * e₂.aMin := by
        have h := (isInfinitesimal_iff_lt.mp h2) 1 one_pos; rw [map_one] at h
        have := (div_le_iff₀ (aMin_pos T e₂)).mp (show e₂.aMax ^ 2 / e₂.aMin ≤ 2 by linarith [(abs_le.mp h.le).2]); linarith
      refine ⟨(aMin_pos T e₂).ne', ?_⟩
      rw [isInfinitesimal_iff_lt]; intro ε hε
      have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
      have hA_lt := (isLittleO_pos_iff e₁.area_pos.le e₂.area_pos).mp hA (2 / (ε * Real.sqrt ε)) (by positivity)
      have h1_sq : (piU T) ^ 2 * ((1 / 2 : T.carrier) * e₁.aMin ^ 3) ≤ e₁.area ^ 2 := by
        have hAe : e₁.area = piU T * (e₁.aMin * e₁.aMax) := by dsimp only [ShapeEllipseU.area]; rw [aMin_mul_aMax T e₁]
        have h1' : (1 / 2 : T.carrier) * e₁.aMin ^ 3 ≤ e₁.aMin ^ 2 * e₁.aMax ^ 2 := by
          have := mul_le_mul_of_nonneg_left ha1_ge (sq_nonneg e₁.aMin)
          linarith only [this, show e₁.aMin ^ 2 * ((1 / 2 : T.carrier) * e₁.aMin) = (1 / 2 : T.carrier) * e₁.aMin ^ 3 by ring]
        rw [hAe, mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left h1' (sq_nonneg (piU T))
      have h2_sq : e₂.area ^ 2 ≤ (piU T) ^ 2 * (2 * e₂.aMin ^ 3) := by
        have hAe : e₂.area = piU T * (e₂.aMin * e₂.aMax) := by dsimp only [ShapeEllipseU.area]; rw [aMin_mul_aMax T e₂]
        have h2' : e₂.aMin ^ 2 * e₂.aMax ^ 2 ≤ 2 * e₂.aMin ^ 3 := by
          have := mul_le_mul_of_nonneg_left ha2_le (sq_nonneg e₂.aMin)
          linarith only [this, show e₂.aMin ^ 2 * (2 * e₂.aMin) = 2 * e₂.aMin ^ 3 by ring]
        rw [hAe, mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left h2' (sq_nonneg (piU T))
      have hA_lt2 := (isLittleO_pos_iff e₁.area_pos.le e₂.area_pos).mp hA (4 / (ε * Real.sqrt ε)) (by positivity)
      have hC_sq2 : (ofReal T (4 / (ε * Real.sqrt ε))) ^ 2 * e₁.area ^ 2 ≤ e₂.area ^ 2 := by
        have hpos_C : (0 : T.carrier) < ofReal T (4 / (ε * Real.sqrt ε)) := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
        have := pow_le_pow_left₀ (mul_nonneg hpos_C.le e₁.area_pos.le) hA_lt2 2; rwa [mul_pow] at this
      have hC2_eq2 : (ofReal T (4 / (ε * Real.sqrt ε))) ^ 2 = 16 / (ofReal T ε) ^ 3 := by
        rw [← map_pow, show (4 / (ε * Real.sqrt ε)) ^ 2 = 16 / ε ^ 3 by
          rw [div_pow, mul_pow, Real.sq_sqrt hε.le]; ring, map_div₀, map_pow, map_ofNat]
      rw [hC2_eq2] at hC_sq2
      have h3_lt : e₁.aMin ^ 3 < (ofReal T ε * e₂.aMin) ^ 3 := by
        have h1' : 16 / (ofReal T ε) ^ 3 * ((piU T) ^ 2 * ((1 / 2 : T.carrier) * e₁.aMin ^ 3)) ≤ (piU T) ^ 2 * (2 * e₂.aMin ^ 3) :=
          le_trans (mul_le_mul_of_nonneg_left h1_sq (by positivity)) (le_trans hC_sq2 h2_sq)
        have h1'' : (piU T) ^ 2 * (8 / (ofReal T ε) ^ 3 * e₁.aMin ^ 3) ≤ (piU T) ^ 2 * (2 * e₂.aMin ^ 3) := by
          linarith only [h1', show 16 / (ofReal T ε) ^ 3 * ((piU T) ^ 2 * ((1 / 2 : T.carrier) * e₁.aMin ^ 3)) =
            (piU T) ^ 2 * (8 / (ofReal T ε) ^ 3 * e₁.aMin ^ 3) by ring]
        have h2' : 8 / (ofReal T ε) ^ 3 * e₁.aMin ^ 3 ≤ 2 * e₂.aMin ^ 3 := le_of_mul_le_mul_left h1'' (pow_pos hpi 2)
        have h3' := mul_le_mul_of_nonneg_right h2' (pow_pos hεT 3).le
        have hl : 8 / ofReal T ε ^ 3 * e₁.aMin ^ 3 * ofReal T ε ^ 3 = 8 * e₁.aMin ^ 3 := by field_simp [hεT.ne']
        have hr : (ofReal T ε * e₂.aMin) ^ 3 = e₂.aMin ^ 3 * ofReal T ε ^ 3 := by rw [mul_pow, mul_comm]
        rw [hl] at h3'; rw [hr]; linarith only [h3', pow_pos (aMin_pos T e₁) 3]
      rw [abs_div, abs_of_pos (aMin_pos T e₁), abs_of_pos (aMin_pos T e₂), div_lt_iff₀ (aMin_pos T e₂)]
      by_contra hge; push Not at hge
      have := pow_le_pow_left₀ (mul_nonneg hεT.le (aMin_pos T e₂).le) hge 3; linarith only [this, h3_lt]
    have hb0_b1 : IsLittleO b0 b1 := hb_littleO _ _ (hG_area _ _ 0 1 (by decide)) (hslice_horo 0).2 (hslice_horo 1).2
    have hb1_b2 : IsLittleO b1 b2 := hb_littleO _ _ (hG_area _ _ 1 2 (by decide)) (hslice_horo 1).2 (hslice_horo 2).2
    have hb2_inf : IsInfinitesimal b2 := by
      rw [isInfinitesimal_iff_lt]; intro ε hε
      have h := (isInfinitesimal_iff_lt.mp (hslice_horo 2).1) ε hε
      rw [abs_of_pos (aMax_pos T _)] at h; rw [abs_of_pos hb2_pos]
      change (G (castM v2) 2).aMax < ofReal T ε at h
      change (G (castM v2) 2).aMin < ofReal T ε
      linarith [h, aMin_le_aMax T (G (castM v2) 2)]
    -- North-pole width and curvature for ALL `z : Fin 3 → Fin M` on Slices `1` and `2`!
    have hG_slice_ctrl : ∀ (k : Fin 3), (k = 1 ∨ k = 2) →
        let bk := match k with | 0 => b0 | 1 => b1 | 2 => b2
        ∀ z : Fin 3 → Fin M,
          IsInfinitesimal ((G (castM z) k.castSucc).aMin / bk - 1) ∧
          IsInfinitesimal ((G (castM z) k.castSucc).aMax ^ 2 / (G (castM z) k.castSucc).aMin - 1) ∧
          IsInfinitesimal ((G (castM z) k.castSucc).halfWidth (0, 1) / (G (castM z) k.castSucc).aMin - 1) ∧
          IsInfinitesimal ((G (castM z) k.castSucc).curvRadius (piU T / 2) - 1) := by
      intro k hk; dsimp only
      set vk := match k with | 0 => v0 | 1 => v1 | 2 => v2
      set bk := match k with | 0 => b0 | 1 => b1 | 2 => b2
      have hbk_eq : bk = (G (castM vk) k.castSucc).aMin := by rcases hk with rfl | rfl <;> rfl
      have hbk_pos : 0 < bk := by rw [hbk_eq]; exact aMin_pos T _
      have hb0_bk : IsLittleO b0 bk := by
        rcases hk with rfl | rfl
        · exact hb0_b1
        · refine ⟨hb2_pos.ne', ?_⟩
          have heq : b0 / b2 = (b0 / b1) * (b1 / b2) := by field_simp [hb1_pos.ne', hb2_pos.ne']
          rw [heq]; exact hb0_b1.2.mul_finite hb1_b2.2.isFinite
      -- First prove width & curvature at `(castM vk, k)` via `horocycle_width_at_north` + `northNorm_north_curvRadius`!
      set e_vk := G (castM vk) k.castSucc
      set Gk3 := G (castM vk) 3
      set Ek' := Gk3.northNorm e_vk
      have hEk'_sub : Ek'.toSet ⊆ unitDisk2DU T := by
        rw [← unitDisk_toSet, ← northNorm_self_eq_unitDisk Gk3]; dsimp only [Ek', northNorm]; rw [affineMap_subset_iff]
        exact (hG_ord _ _ k.castSucc 3).mp ⟨le_rfl, Fin.le_last _⟩
      have hEk'_osc : IsInnerCurvOsc Ek' (unitDisk T) := by
        rw [← northNorm_self_eq_unitDisk Gk3]; dsimp only [Ek', northNorm]; rw [isInnerCurvOsc_affineMap]; exact hG_osc k
      have hEk'_area : IsInfinitesimal Ek'.area := by
        have h1 : IsLittleO Ek'.area (unitDisk T).area := by
          rw [← northNorm_self_eq_unitDisk Gk3, isLittleO_pos_iff Ek'.area_pos.le (Gk3.northNorm Gk3).area_pos]; intro C hC
          have ha := (isLittleO_pos_iff e_vk.area_pos.le Gk3.area_pos).mp (hG_area _ _ k.castSucc 3 (by have := k.2; change k.1 < 3; omega)) C hC
          have hd : sqrtU T (Gk3.s22 / Gk3.det) * (1 / sqrtU T Gk3.s22) - -Gk3.s12 / sqrtU T (Gk3.s22 * Gk3.det) * 0 ≠ 0 := by
            simp only [mul_zero, sub_zero]; exact mul_ne_zero (sqrtU_pos T (div_pos Gk3.s22_pos Gk3.det_pos)).ne' (one_div_ne_zero (sqrtU_pos T Gk3.s22_pos).ne')
          dsimp only [Ek', northNorm]; rw [affineMap_area, affineMap_area]
          have h2 := mul_le_mul_of_nonneg_left ha (abs_pos.mpr hd).le
          linarith only [h2, show |sqrtU T (Gk3.s22 / Gk3.det) * (1 / sqrtU T Gk3.s22) - -Gk3.s12 / sqrtU T (Gk3.s22 * Gk3.det) * 0| *
            (ofReal T C * e_vk.area) = ofReal T C * (|sqrtU T (Gk3.s22 / Gk3.det) * (1 / sqrtU T Gk3.s22) -
            -Gk3.s12 / sqrtU T (Gk3.s22 * Gk3.det) * 0| * e_vk.area) by ring]
        have hu : (unitDisk T).area = piU T := by simp [ShapeEllipseU.area, unitDisk, ShapeEllipseU.det, sqrtU_one]
        have hpi : 0 < piU T := by have : ofReal T 0 < ofReal T Real.pi := (ofReal_lt_iff T).2 Real.pi_pos; simpa [piU, map_zero] using this
        have hpi4 : piU T < 4 := by have : ofReal T Real.pi < ofReal T 4 := ofReal_strictMono T Real.pi_lt_four; simpa [piU, map_ofNat] using this
        rw [hu] at h1; rw [isInfinitesimal_iff_lt]; intro ε hε
        have h2 := (isLittleO_pos_iff Ek'.area_pos.le hpi).mp h1 (4 / ε) (by positivity)
        have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
        rw [map_div₀, map_ofNat] at h2; rw [abs_of_pos Ek'.area_pos]
        have hm := mul_le_mul_of_nonneg_right h2 hεT.le
        rw [show (4 : T.carrier) / ofReal T ε * Ek'.area * ofReal T ε = 4 * Ek'.area by field_simp [hεT.ne']] at hm
        nlinarith only [hm, hpi4, hεT]
      obtain ⟨θ_p', hmax', _, _, ha_inf', ha2b', hwb', _⟩ := horocycle_of_innerCurvOsc hEk'_sub hEk'_area hEk'_osc
      obtain ⟨_, hrat_b⟩ := nearDisk_northNorm_aMax_aMin_ratio hηG3_nn hηG3_inf (hG3_nd vk) e_vk
      have hEk'_gap : IsLittleO (1 - Ek'.supportFn (0, 1)) Ek'.aMin := by
        rw [northNorm_north_gap]
        have hsG_ge : (1 / 2 : T.carrier) ≤ sqrtU T Gk3.s22 := by
          have h1 := (abs_le.mp (hG3_nd vk (piU T / 2))).1; have h2 := (abs_le.mp (hG3_nd vk (-(piU T / 2)))).1
          have hsf1 : Gk3.supportTheta (piU T / 2) = Gk3.cy + sqrtU T Gk3.s22 := by simp [supportTheta, supportFn, halfWidth, quadForm, cosU_pi_div_two, sinU_pi_div_two]
          have hsf2 : Gk3.supportTheta (-(piU T / 2)) = -Gk3.cy + sqrtU T Gk3.s22 := by simp [supportTheta, supportFn, halfWidth, quadForm, cosU_neg, cosU_pi_div_two, sinU_neg, sinU_pi_div_two]
          have hη_sm := (isInfinitesimal_iff_lt.mp hηG3_inf) (1 / 2) (by norm_num); rw [abs_of_nonneg hηG3_nn, map_div₀, map_one, map_ofNat] at hη_sm
          rw [hsf1] at h1; rw [hsf2] at h2; linarith
        have hGk3_le1 : Gk3.supportFn (0, 1) ≤ 1 := (aMax_le_one_of_subset_unitDisk (hG_subB vk 3)).2 (0, 1) (by norm_num)
        have hdiff_nn : 0 ≤ Gk3.supportFn (0, 1) - e_vk.supportFn (0, 1) := by
          have := (subset_iff_supportFn_le T _ _).mp ((hG_ord (castM vk) (castM vk) k.castSucc 3).mp ⟨le_rfl, Fin.le_last _⟩) (0, 1); linarith
        have hgap_b0 := hG_all_gap vk k.castSucc
        have hgap_bk : IsLittleO (1 - e_vk.supportFn (0, 1)) bk := by
          refine ⟨hbk_pos.ne', ?_⟩
          have heq : (1 - e_vk.supportFn (0, 1)) / bk = ((1 - e_vk.supportFn (0, 1)) / b0) * (b0 / bk) := by field_simp [hb0_pos.ne', hbk_pos.ne']
          rw [heq]; exact hgap_b0.2.mul_finite hb0_bk.2.isFinite
        have hbm : (1 / 2 : T.carrier) * bk ≤ Ek'.aMin := by
          have h := (isInfinitesimal_iff_lt.mp hrat_b) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h
          rw [← hbk_eq] at h; have := (le_div_iff₀ hbk_pos).mp (show 1 / 2 ≤ Ek'.aMin / bk by linarith [(abs_le.mp h.le).1]); linarith
        refine ⟨(aMin_pos T Ek').ne', ?_⟩
        rw [isInfinitesimal_iff_lt]; intro ε hε
        have h1 := (isInfinitesimal_iff_lt.mp hgap_bk.2) (ε / 4) (by positivity)
        have hnn : 0 ≤ 1 - e_vk.supportFn (0, 1) := by have := (aMax_le_one_of_subset_unitDisk (hG_subB vk k.castSucc)).2 (0, 1) (by norm_num); linarith
        rw [abs_div, abs_of_nonneg hnn, abs_of_pos hbk_pos, div_lt_iff₀ hbk_pos, map_div₀, map_ofNat] at h1
        rw [abs_div, abs_div, abs_of_nonneg hdiff_nn, abs_of_pos (sqrtU_pos T Gk3.s22_pos), abs_of_pos (aMin_pos T Ek'),
          div_lt_iff₀ (aMin_pos T Ek'), div_lt_iff₀ (sqrtU_pos T Gk3.s22_pos)]
        have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
        have hprod : (1 / 4 : T.carrier) * bk ≤ Ek'.aMin * sqrtU T Gk3.s22 := by nlinarith only [hbm, hsG_ge, hbk_pos]
        have hmul : (ofReal T ε / 4) * bk ≤ ofReal T ε * (Ek'.aMin * sqrtU T Gk3.s22) := by nlinarith only [hprod, hεT]
        linarith only [h1, hGk3_le1, hmul]
      obtain ⟨hw_Ek', _⟩ := horocycle_width_at_north hEk'_sub ha_inf' ha2b' θ_p' hmax' hwb' hEk'_gap
      -- Transfer `hw_Ek'` to `e_vk`:
      have hsG_inf : IsInfinitesimal (sqrtU T Gk3.s22 - 1) := by
        have h1 := abs_le.mp (hG3_nd vk (piU T / 2)); have h2 := abs_le.mp (hG3_nd vk (-(piU T / 2)))
        have hsf1 : Gk3.supportTheta (piU T / 2) = Gk3.cy + sqrtU T Gk3.s22 := by simp [supportTheta, supportFn, halfWidth, quadForm, cosU_pi_div_two, sinU_pi_div_two]
        have hsf2 : Gk3.supportTheta (-(piU T / 2)) = -Gk3.cy + sqrtU T Gk3.s22 := by simp [supportTheta, supportFn, halfWidth, quadForm, cosU_neg, cosU_pi_div_two, sinU_neg, sinU_pi_div_two]
        rw [hsf1] at h1; rw [hsf2] at h2
        have hbd : |sqrtU T Gk3.s22 - 1| ≤ ηG3 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [isInfinitesimal_iff_lt]; intro ε hε
        have h := (isInfinitesimal_iff_lt.mp hηG3_inf) ε hε; rw [abs_of_nonneg hηG3_nn] at h; linarith
      have hw_vk_inf : IsInfinitesimal (e_vk.halfWidth (0, 1) / bk - 1) := by
        have hw_rel : e_vk.halfWidth (0, 1) / bk = (Ek'.halfWidth (0, 1) / Ek'.aMin) * (Ek'.aMin / bk) * sqrtU T Gk3.s22 := by
          have hw_eq' : Ek'.halfWidth (0, 1) = e_vk.halfWidth (0, 1) / sqrtU T Gk3.s22 := by
            dsimp only [Ek', northNorm, affineMap, halfWidth, quadForm]
            simp only [zero_mul, mul_zero, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0), one_pow, mul_one]
            rw [div_pow, one_pow, ← mul_div_assoc, mul_comm _ (1 : T.carrier), one_mul,
              sqrtU_div T e_vk.s22_pos.le, sqrtU_sq_eq_abs, abs_of_pos (sqrtU_pos T Gk3.s22_pos)]
          rw [hw_eq']; field_simp [(aMin_pos T Ek').ne', hbk_pos.ne', (sqrtU_pos T Gk3.s22_pos).ne']
        have hf1 : IsFinite (1 : T.carrier) := by simpa only [map_one] using isFinite_ofReal T 1
        have hrat_b' : IsInfinitesimal (Ek'.aMin / bk - 1) := by rwa [hbk_eq]
        have hX2_f : IsFinite (Ek'.aMin / bk) := by have := hrat_b'.isFinite.add hf1; rwa [sub_add_cancel] at this
        have h12 : IsInfinitesimal ((Ek'.halfWidth (0, 1) / Ek'.aMin) * (Ek'.aMin / bk) - 1) := by
          rw [show (Ek'.halfWidth (0, 1) / Ek'.aMin) * (Ek'.aMin / bk) - 1 =
            (Ek'.halfWidth (0, 1) / Ek'.aMin - 1) * (Ek'.aMin / bk) + (Ek'.aMin / bk - 1) by ring]
          exact (hw_Ek'.mul_finite hX2_f).add hrat_b'
        have h12_f : IsFinite ((Ek'.halfWidth (0, 1) / Ek'.aMin) * (Ek'.aMin / bk)) := by have := h12.isFinite.add hf1; rwa [sub_add_cancel] at this
        rw [hw_rel, show (Ek'.halfWidth (0, 1) / Ek'.aMin) * (Ek'.aMin / bk) * sqrtU T Gk3.s22 - 1 =
          (sqrtU T Gk3.s22 - 1) * ((Ek'.halfWidth (0, 1) / Ek'.aMin) * (Ek'.aMin / bk)) +
          ((Ek'.halfWidth (0, 1) / Ek'.aMin) * (Ek'.aMin / bk) - 1) by ring]
        exact (hsG_inf.mul_finite h12_f).add h12
      -- Now transfer from `e_vk` across ALL `z : Fin 3 → Fin M` via `homothetic_of_area_pinch` on `G botM k ⊆ G z k ⊆ G topM k`!
      obtain ⟨η_lo, hηlo0, hηlo_inf, hhw_lo, haM_lo, ham_lo, _, _⟩ :=
        homothetic_of_area_pinch ((hG_ord botM topM k.castSucc k.castSucc).mp ⟨fun j => Nat.zero_le _, le_rfl⟩)
          (hG_pinch botM topM k.castSucc (fun j => Nat.zero_le _))
      intro z
      set ez := G (castM z) k.castSucc
      -- Every `ez` and `e_vk` sit between `G botM k` and `G topM k`, so their `aMax`, `aMin`, `halfWidth (0, 1)` are `1 + o(1)` of `e_vk`!
      have hrat_pair : ∀ (x y x_lo x_hi : T.carrier), 0 < x → 0 < y → 0 < x_hi →
          (1 - η_lo) * x_hi ≤ x_lo → x_lo ≤ x → x ≤ x_hi → x_lo ≤ y → y ≤ x_hi →
          IsInfinitesimal (x / y - 1) := by
        intro x y x_lo x_hi hx hy hxhi h1 h2 h3 h4 h5
        have hη_sm : η_lo ≤ (1 / 2 : T.carrier) := by
          have h := (isInfinitesimal_iff_lt.mp hηlo_inf) (1 / 2) (by norm_num); rw [abs_of_nonneg hηlo0, map_div₀, map_one, map_ofNat] at h; exact h.le
        rw [isInfinitesimal_iff_lt]; intro ε hε
        have hη_lt := (isInfinitesimal_iff_lt.mp hηlo_inf) (ε / 2) (by positivity); rw [abs_of_nonneg hηlo0, map_div₀, map_ofNat] at hη_lt
        have hbd1 : (1 - η_lo) * y ≤ x := by nlinarith only [h1, h2, h5, hηlo0, hη_sm]
        have hbd2 : (1 - η_lo) * x ≤ y := by nlinarith only [h1, h3, h4, hηlo0, hη_sm]
        have hdiv1 : 1 - η_lo ≤ x / y := (le_div_iff₀ hy).mpr hbd1
        have hdiv2 : x / y ≤ 1 + 2 * η_lo := by
          rw [div_le_iff₀ hy]
          have h12 : 1 ≤ (1 + 2 * η_lo) * (1 - η_lo) := by nlinarith only [hηlo0, hη_sm]
          have hmul := mul_le_mul_of_nonneg_left hbd2 (show (0 : T.carrier) ≤ 1 + 2 * η_lo by linarith only [hηlo0])
          have hmul2 : x ≤ (1 + 2 * η_lo) * ((1 - η_lo) * x) := by
            have := mul_le_mul_of_nonneg_right h12 hx.le; linarith only [this]
          linarith only [hmul, hmul2]
        rw [abs_lt]; constructor <;> linarith
      have haM_sub : ∀ e₁ e₂ : ShapeEllipseU T, e₁.toSet ⊆ e₂.toSet → e₁.aMax ≤ e₂.aMax ∧ e₁.aMin ≤ e₂.aMin ∧ e₁.halfWidth (0, 1) ≤ e₂.halfWidth (0, 1) := by
        intro e₁ e₂ hs
        have hhw : ∀ u : T.carrier × T.carrier, e₁.halfWidth u ≤ e₂.halfWidth u := fun u => by
          have h1 := (subset_iff_supportFn_le T e₁ e₂).mp hs u; have h2 := (subset_iff_supportFn_le T e₁ e₂).mp hs (-u.1, -u.2)
          have hn1 : e₁.halfWidth (-u.1, -u.2) = e₁.halfWidth u := by dsimp only [halfWidth, quadForm]; congr 1; ring
          have hn2 : e₂.halfWidth (-u.1, -u.2) = e₂.halfWidth u := by dsimp only [halfWidth, quadForm]; congr 1; ring
          dsimp only [supportFn] at h1 h2; rw [hn1, hn2] at h2; linarith
        refine ⟨?_, ?_, hhw (0, 1)⟩
        · obtain ⟨ψ, hmax, _⟩ := exists_principal_angle e₁
          have h1 := hhw (cosU T ψ, sinU T ψ); rw [hmax] at h1
          obtain ⟨ψ₂, hdec2⟩ := exists_principal_angle_decomp e₂
          have hq : e₂.quadForm (cosU T ψ, sinU T ψ) ≤ e₂.aMax ^ 2 := by
            rw [hdec2 ψ]; have : e₂.aMin ^ 2 ≤ e₂.aMax ^ 2 := by nlinarith only [aMin_le_aMax T e₂, aMin_pos T e₂]
            nlinarith only [cosU_sq_add_sinU_sq T (ψ - ψ₂), this, sq_nonneg (sinU T (ψ - ψ₂))]
          have hsr := sqrtU_le_sqrtU T hq; rw [sqrtU_sq_eq_abs, abs_of_pos (aMax_pos T e₂)] at hsr
          change e₂.halfWidth _ ≤ _ at hsr; linarith
        · obtain ⟨ψ, _, hmin⟩ := exists_principal_angle e₂
          have h1 := hhw (-sinU T ψ, cosU T ψ); rw [hmin] at h1
          obtain ⟨α, hc, hs'⟩ := exists_cosU_sinU T (-sinU T ψ, cosU T ψ) (by rw [neg_sq, add_comm]; exact cosU_sq_add_sinU_sq T ψ)
          obtain ⟨ψ₁, hdec1⟩ := exists_principal_angle_decomp e₁
          have hq : e₁.aMin ^ 2 ≤ e₁.quadForm (-sinU T ψ, cosU T ψ) := by
            have := hdec1 α; rw [hc, hs'] at this; rw [this]
            have : e₁.aMin ^ 2 ≤ e₁.aMax ^ 2 := by nlinarith only [aMin_le_aMax T e₁, aMin_pos T e₁]
            nlinarith only [cosU_sq_add_sinU_sq T (α - ψ₁), this, sq_nonneg (cosU T (α - ψ₁))]
          have hsr := sqrtU_le_sqrtU T hq; rw [sqrtU_sq_eq_abs, abs_of_pos (aMin_pos T e₁)] at hsr
          change e₁.aMin ≤ e₁.halfWidth _ at hsr; linarith
      have hz_lo := haM_sub _ _ ((hG_ord botM (castM z) k.castSucc k.castSucc).mp ⟨fun j => Nat.zero_le _, le_rfl⟩)
      have hz_hi := haM_sub _ _ ((hG_ord (castM z) topM k.castSucc k.castSucc).mp ⟨fun j => by change (z j).1 ≤ M - 1; have := (z j).2; omega, le_rfl⟩)
      have hv_lo := haM_sub _ _ ((hG_ord botM (castM vk) k.castSucc k.castSucc).mp ⟨fun j => Nat.zero_le _, le_rfl⟩)
      have hv_hi := haM_sub _ _ ((hG_ord (castM vk) topM k.castSucc k.castSucc).mp ⟨fun j => by change (vk j).1 ≤ M - 1; have := (vk j).2; omega, le_rfl⟩)
      have hrb : IsInfinitesimal (ez.aMin / bk - 1) := by
        rw [hbk_eq]; exact hrat_pair _ _ _ _ (aMin_pos T ez) (aMin_pos T e_vk) (aMin_pos T _) ham_lo.1 hz_lo.2.1 hz_hi.2.1 hv_lo.2.1 hv_hi.2.1
      have hra : IsInfinitesimal (ez.aMax / e_vk.aMax - 1) :=
        hrat_pair _ _ _ _ (aMax_pos T ez) (aMax_pos T e_vk) (aMax_pos T _) haM_lo.1 hz_lo.1 hz_hi.1 hv_lo.1 hv_hi.1
      have hrw : IsInfinitesimal (ez.halfWidth (0, 1) / e_vk.halfWidth (0, 1) - 1) :=
        hrat_pair _ _ _ _ (sqrtU_pos T (quadForm_pos T ez (by norm_num))) (sqrtU_pos T (quadForm_pos T e_vk (by norm_num)))
          (sqrtU_pos T (quadForm_pos T _ (by norm_num))) (hhw_lo (0, 1)).1 hz_lo.2.2 hz_hi.2.2 hv_lo.2.2 hv_hi.2.2
      have hf1 : IsFinite (1 : T.carrier) := by simpa only [map_one] using isFinite_ofReal T 1
      have hinv_inf : ∀ {x : T.carrier}, 0 < x → IsInfinitesimal (x - 1) → IsInfinitesimal (x⁻¹ - 1) := by
        intro x hx hxi
        have hge : (1 / 2 : T.carrier) ≤ x := by have h := (isInfinitesimal_iff_lt.mp hxi) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
        have heq : x⁻¹ - 1 = -(x - 1) * x⁻¹ := by field_simp [hx.ne']; ring
        rw [heq]; exact hxi.neg.mul_finite ⟨2, by rw [abs_of_pos (inv_pos.mpr hx), map_ofNat, inv_le_comm₀ hx two_pos]; simpa only [one_div] using hge⟩
      have ha2b_z : IsInfinitesimal (ez.aMax ^ 2 / ez.aMin - 1) := by
        have hrb_inv := hinv_inf (div_pos (aMin_pos T ez) hbk_pos) hrb
        have hra_f : IsFinite (ez.aMax / e_vk.aMax) := by have := hra.isFinite.add hf1; rwa [sub_add_cancel] at this
        have hra2 : IsInfinitesimal ((ez.aMax / e_vk.aMax) ^ 2 - 1) := by
          rw [show (ez.aMax / e_vk.aMax) ^ 2 - 1 = (ez.aMax / e_vk.aMax - 1) * (ez.aMax / e_vk.aMax + 1) by ring]
          exact hra.mul_finite (hra_f.add hf1)
        have ha2b_vk : IsInfinitesimal (e_vk.aMax ^ 2 / bk - 1) := by rw [hbk_eq]; exact (hslice_horo k).2
        have hX1_f : IsFinite (e_vk.aMax ^ 2 / bk) := by have := ha2b_vk.isFinite.add hf1; rwa [sub_add_cancel] at this
        have hX2_f : IsFinite ((ez.aMin / bk)⁻¹) := by have := hrb_inv.isFinite.add hf1; rwa [sub_add_cancel] at this
        have h12 : IsInfinitesimal ((e_vk.aMax ^ 2 / bk) * (ez.aMin / bk)⁻¹ - 1) := by
          rw [show (e_vk.aMax ^ 2 / bk) * (ez.aMin / bk)⁻¹ - 1 = (e_vk.aMax ^ 2 / bk - 1) * (ez.aMin / bk)⁻¹ + ((ez.aMin / bk)⁻¹ - 1) by ring]
          exact (ha2b_vk.mul_finite hX2_f).add hrb_inv
        have h12_f : IsFinite ((e_vk.aMax ^ 2 / bk) * (ez.aMin / bk)⁻¹) := by have := h12.isFinite.add hf1; rwa [sub_add_cancel] at this
        have heq : ez.aMax ^ 2 / ez.aMin = (e_vk.aMax ^ 2 / bk) * (ez.aMin / bk)⁻¹ * (ez.aMax / e_vk.aMax) ^ 2 := by
          field_simp [(aMax_pos T ez).ne', (aMax_pos T e_vk).ne', (aMin_pos T ez).ne', hbk_pos.ne']
        rw [heq, show (e_vk.aMax ^ 2 / bk) * (ez.aMin / bk)⁻¹ * (ez.aMax / e_vk.aMax) ^ 2 - 1 =
          ((ez.aMax / e_vk.aMax) ^ 2 - 1) * ((e_vk.aMax ^ 2 / bk) * (ez.aMin / bk)⁻¹) + ((e_vk.aMax ^ 2 / bk) * (ez.aMin / bk)⁻¹ - 1) by ring]
        exact (hra2.mul_finite h12_f).add h12
      have hw_z : IsInfinitesimal (ez.halfWidth (0, 1) / ez.aMin - 1) := by
        have hrb_inv := hinv_inf (div_pos (aMin_pos T ez) hbk_pos) hrb
        have hX2_f : IsFinite ((ez.aMin / bk)⁻¹) := by have := hrb_inv.isFinite.add hf1; rwa [sub_add_cancel] at this
        have h12 : IsInfinitesimal ((e_vk.halfWidth (0, 1) / bk) * (ez.aMin / bk)⁻¹ - 1) := by
          rw [show (e_vk.halfWidth (0, 1) / bk) * (ez.aMin / bk)⁻¹ - 1 = (e_vk.halfWidth (0, 1) / bk - 1) * (ez.aMin / bk)⁻¹ + ((ez.aMin / bk)⁻¹ - 1) by ring]
          exact (hw_vk_inf.mul_finite hX2_f).add hrb_inv
        have h12_f : IsFinite ((e_vk.halfWidth (0, 1) / bk) * (ez.aMin / bk)⁻¹) := by have := h12.isFinite.add hf1; rwa [sub_add_cancel] at this
        have hwevk_pos : 0 < e_vk.halfWidth (0, 1) := sqrtU_pos T (quadForm_pos T e_vk (by norm_num))
        have heq : ez.halfWidth (0, 1) / ez.aMin = (e_vk.halfWidth (0, 1) / bk) * (ez.aMin / bk)⁻¹ * (ez.halfWidth (0, 1) / e_vk.halfWidth (0, 1)) := by
          field_simp [(aMin_pos T ez).ne', hbk_pos.ne', hwevk_pos.ne']
        rw [heq, show (e_vk.halfWidth (0, 1) / bk) * (ez.aMin / bk)⁻¹ * (ez.halfWidth (0, 1) / e_vk.halfWidth (0, 1)) - 1 =
          (ez.halfWidth (0, 1) / e_vk.halfWidth (0, 1) - 1) * ((e_vk.halfWidth (0, 1) / bk) * (ez.aMin / bk)⁻¹) +
          ((e_vk.halfWidth (0, 1) / bk) * (ez.aMin / bk)⁻¹ - 1) by ring]
        exact (hrw.mul_finite h12_f).add h12
      have hR_z : IsInfinitesimal (ez.curvRadius (piU T / 2) - 1) := by
        have hw_pos_z : 0 < ez.halfWidth (0, 1) := sqrtU_pos T (quadForm_pos T ez (by norm_num))
        have hR_eq : ez.curvRadius (piU T / 2) = (ez.aMax ^ 2 / ez.aMin) * (ez.aMin / ez.halfWidth (0, 1)) ^ 3 := by
          rw [curvRadius_eq_principal, cosU_pi_div_two, sinU_pi_div_two]
          field_simp [(aMin_pos T ez).ne', hw_pos_z.ne']
        have hbw := hinv_inf (div_pos hw_pos_z (aMin_pos T ez)) hw_z
        have hbw_eq : (ez.halfWidth (0, 1) / ez.aMin)⁻¹ = ez.aMin / ez.halfWidth (0, 1) := inv_div _ _
        rw [hbw_eq] at hbw
        have hbw_f : IsFinite (ez.aMin / ez.halfWidth (0, 1)) := by have := hbw.isFinite.add hf1; rwa [sub_add_cancel] at this
        have hbw3 : IsInfinitesimal ((ez.aMin / ez.halfWidth (0, 1)) ^ 3 - 1) := by
          set X := ez.aMin / ez.halfWidth (0, 1)
          rw [show X ^ 3 - 1 = (X - 1) * (X * X + X + 1) by ring]
          exact hbw.mul_finite (((hbw_f.mul hbw_f).add hbw_f).add hf1)
        have ha2b_f : IsFinite (ez.aMax ^ 2 / ez.aMin) := by have := ha2b_z.isFinite.add hf1; rwa [sub_add_cancel] at this
        rw [hR_eq, show (ez.aMax ^ 2 / ez.aMin) * (ez.aMin / ez.halfWidth (0, 1)) ^ 3 - 1 =
          ((ez.aMin / ez.halfWidth (0, 1)) ^ 3 - 1) * (ez.aMax ^ 2 / ez.aMin) + (ez.aMax ^ 2 / ez.aMin - 1) by ring]
        exact (hbw3.mul_finite ha2b_f).add ha2b_z
      exact ⟨hrb, ha2b_z, hw_z, hR_z⟩
    -- Restrict `G` to `(Fin 3 → Fin M_2s) × Bool` (slices `1` and `2`), run `step2c_boost_to_wall1` + `hwall1`!
    let emb2s : (Fin 3 → Fin M_2s) → (Fin 3 → Fin M) := fun z j => ⟨(z j).1, lt_of_lt_of_le (z j).2 hM_2s⟩
    let E_2s : (Fin 3 → Fin M_2s) → Bool → ShapeEllipseU T := fun z a => G (castM (emb2s z)) (if a then 2 else 1)
    have hE2s_ord : ∀ (x y : Fin 3 → Fin M_2s) (a b : Bool),
        (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E_2s x a).toSet ⊆ (E_2s y b).toSet := fun x y a b => by
      dsimp only [E_2s]; rw [← hG_ord]
      cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, or_false, or_true, and_true]
      · exact ⟨fun h => ⟨fun j => h j, le_rfl⟩, fun ⟨h, _⟩ j => h j⟩
      · exact ⟨fun h => ⟨fun j => h j, by decide⟩, fun ⟨h, _⟩ j => h j⟩
      · exact ⟨fun ⟨_, h⟩ => absurd h (by decide), fun ⟨_, h⟩ => absurd h (by decide)⟩
      · exact ⟨fun h => ⟨fun j => h j, le_rfl⟩, fun ⟨h, _⟩ j => h j⟩
    obtain ⟨E_cfg, hcfg⟩ := step2c_boost_to_wall1 hM2s_ge2 E_2s hE2s_ord
      (fun z a => by dsimp only [E_2s]; cases a <;> exact hG_subB _ _)
      b0 b1 b2 hb0_pos hb1_pos hb2_pos hb2_inf hb0_b1 hb1_b2
      (fun z a => by dsimp only [E_2s]; cases a <;> exact hG_all_gap _ _)
      (fun z a => by dsimp only [E_2s]; cases a; exact (hG_slice_ctrl 1 (Or.inl rfl) (emb2s z)).2.1; exact (hG_slice_ctrl 2 (Or.inr rfl) (emb2s z)).2.1)
      (fun z a => by dsimp only [E_2s]; cases a; exact (hG_slice_ctrl 1 (Or.inl rfl) (emb2s z)).2.2.1; exact (hG_slice_ctrl 2 (Or.inr rfl) (emb2s z)).2.2.1)
      (fun z a => by dsimp only [E_2s]; cases a; exact (hG_slice_ctrl 1 (Or.inl rfl) (emb2s z)).2.2.2; exact (hG_slice_ctrl 2 (Or.inr rfl) (emb2s z)).2.2.2)
      (fun z => (hG_slice_ctrl 1 (Or.inl rfl) (emb2s z)).1)
      (fun z => (hG_slice_ctrl 2 (Or.inr rfl) (emb2s z)).1)
    exact hwall1 T E_cfg hcfg

end EllipseOrders
