module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.TwoSliceStage2B2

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

private lemma abs_le_two_of_Icc_cosU_pos : (T : UltraTree) → ∀ φ : T.carrier,
    -piU T ≤ φ → φ ≤ piU T → 0 < cosU T φ → |φ| ≤ 2
  | .real, φ, hlo, hhi, hcos => by
      let x : ℝ := φ
      have hxlo : -Real.pi ≤ x := hlo
      have hxhi : x ≤ Real.pi := hhi
      have hcos' : (0 : ℝ) < Real.cos x := hcos
      change |x| ≤ 2
      by_contra hgt; push Not at hgt
      have hax_le : |x| ≤ Real.pi := abs_le.mpr ⟨hxlo, hxhi⟩
      have hc_le : Real.cos |x| ≤ Real.cos (Real.pi / 2) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨abs_nonneg x, hax_le⟩ (by linarith [Real.pi_lt_four])
      rw [Real.cos_abs, Real.cos_pi_div_two] at hc_le
      linarith
  | .ultra F U, φ, hlo, hhi, hcos => by
      obtain ⟨fφ, rfl⟩ := exists_mkU φ
      have hpi : piU (.ultra F U) = mkU (U := U) (fun n => piU (F n)) := by simp only [piU, ofReal_ultra]
      rw [hpi, mkU_neg, mkU_le_iff] at hlo
      rw [hpi, mkU_le_iff] at hhi
      have hcos' : ∀ᶠ n in (U : Filter ℕ), (0 : (F n).carrier) < cosU (F n) (fφ n) := by
        simpa only [mkU_zero, cosU_ultra, mkU_lt_iff] using hcos
      simpa only [mkU_abs, mkU_ofNat, mkU_le_iff] using
        ((hlo.and hhi).and hcos').mono fun n ⟨⟨h1, h2⟩, h3⟩ => abs_le_two_of_Icc_cosU_pos (F n) (fφ n) h1 h2 h3

set_option maxHeartbeats 3200000 in
/-- Subcase 2b Pullback Pinning Lemma (`lem:exactQ(5)`):
Given `e_lo ⊆ e₁ ⊆ e₂ ⊆ e_hi ⊆ e_top ⊆ B²_T` (`sB`-nearDisk, `sB ∈ m_K`), infinitesimal `r_G > 0`,
a standard nonzero `w0 : ℝ`, and `θ0 : ℝ` with `(sin θ0, cos θ0) = u(w0)`:
if `ẽ_lo, ẽ_hi` are `s̃`-nearDisk (`s̃ ∈ m_K`), `1 - h_{T_np(e₂)}(u(w)) ≤ a4_G * (r_G^4 + w^4)` (`a4_G ∈ m_K`),
rotated `ẽ_lo* ⊆ ẽ_hi*` has `A0*, max(0, A2*) ≪ Λd`, and `f̃_{e₁ → e₂}(0, -1) ≥ (1 / 4) Λd`,
then EVERY `φ_test ∈ [-2, 2]` obeying `∀ φ, |φ| ≤ 1 / 10 → npDiff e₁ e₂ φ_test ≤ npDiff e₁ e₂ φ`
satisfies `IsLittleO (φ_test - (-2 * ofReal T w0 * r_G)) r_G`! -/
lemma stage2_subcase2b_pullback_pin {T : UltraTree}
    (e_lo e₁ e₂ e_hi e_top : ShapeEllipseU T)
    (hlo1 : e_lo.toSet ⊆ e₁.toSet) (h12 : e₁.toSet ⊆ e₂.toSet)
    (h2hi : e₂.toSet ⊆ e_hi.toSet) (hhi_top : e_hi.toSet ⊆ e_top.toSet)
    (htopB : e_top.toSet ⊆ unitDisk2DU T)
    {sB : T.carrier} (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (hnd_lo : e_lo.nearDisk sB) (hnd1 : e₁.nearDisk sB) (hnd2 : e₂.nearDisk sB)
    (hnd_hi : e_hi.nearDisk sB) (hnd_top : e_top.nearDisk sB)
    {rG : T.carrier} (hrG_pos : 0 < rG) (hrG_inf : IsInfinitesimal rG)
    {a4G : T.carrier} (ha4G0 : 0 ≤ a4G) (ha4G_inf : IsInfinitesimal a4G)
    (hgap_e2 : ∀ w : T.carrier, |w| ≤ 1 →
      1 - (e_top.northNorm e₂).supportFn (uStereoU T w) ≤ a4G * (rG ^ 4 + w ^ 4))
    {w0 θ0 : ℝ} (hw0 : w0 ≠ 0)
    (hθ0_c : Real.cos θ0 = (1 - w0 ^ 2) / (1 + w0 ^ 2))
    (hθ0_s : Real.sin θ0 = 2 * w0 / (1 + w0 ^ 2))
    {sTilde : T.carrier} (hsT0 : 0 ≤ sTilde) (hsT_inf : IsInfinitesimal sTilde)
    (hnd_tlo : (boostShapeEllipseU (e_top.northNorm e_lo) rG
      (by rw [← northNorm_self e_top]; exact northNorm_subset_mono e_top (hlo1.trans (h12.trans (h2hi.trans hhi_top)))) hrG_pos).nearDisk sTilde)
    (hnd_thi : (boostShapeEllipseU (e_top.northNorm e_hi) rG
      (by rw [← northNorm_self e_top]; exact northNorm_subset_mono e_top hhi_top) hrG_pos).nearDisk sTilde)
    (hΛ_pos : 0 <
      (boostShapeEllipseU (e_top.northNorm e_hi) rG
        (by rw [← northNorm_self e_top]; exact northNorm_subset_mono e_top hhi_top) hrG_pos).supportFn (0, -1) -
      (boostShapeEllipseU (e_top.northNorm e_lo) rG
        (by rw [← northNorm_self e_top]; exact northNorm_subset_mono e_top (hlo1.trans (h12.trans (h2hi.trans hhi_top)))) hrG_pos).supportFn (0, -1))
    (hA0_o : IsLittleO
      (((boostShapeEllipseU (e_top.northNorm e_hi) rG
          (by rw [← northNorm_self e_top]; exact northNorm_subset_mono e_top hhi_top) hrG_pos).rotate (ofReal T θ0)).northNorm
        ((boostShapeEllipseU (e_top.northNorm e_lo) rG
          (by rw [← northNorm_self e_top]; exact northNorm_subset_mono e_top (hlo1.trans (h12.trans (h2hi.trans hhi_top)))) hrG_pos).rotate (ofReal T θ0))).dualCoeff0
      ((boostShapeEllipseU (e_top.northNorm e_hi) rG
        (by rw [← northNorm_self e_top]; exact northNorm_subset_mono e_top hhi_top) hrG_pos).supportFn (0, -1) -
       (boostShapeEllipseU (e_top.northNorm e_lo) rG
        (by rw [← northNorm_self e_top]; exact northNorm_subset_mono e_top (hlo1.trans (h12.trans (h2hi.trans hhi_top)))) hrG_pos).supportFn (0, -1)))
    (hM2_o : IsLittleO
      (max 0 (((boostShapeEllipseU (e_top.northNorm e_hi) rG
          (by rw [← northNorm_self e_top]; exact northNorm_subset_mono e_top hhi_top) hrG_pos).rotate (ofReal T θ0)).northNorm
        ((boostShapeEllipseU (e_top.northNorm e_lo) rG
          (by rw [← northNorm_self e_top]; exact northNorm_subset_mono e_top (hlo1.trans (h12.trans (h2hi.trans hhi_top)))) hrG_pos).rotate (ofReal T θ0))).dualCoeff2)
      ((boostShapeEllipseU (e_top.northNorm e_hi) rG
        (by rw [← northNorm_self e_top]; exact northNorm_subset_mono e_top hhi_top) hrG_pos).supportFn (0, -1) -
       (boostShapeEllipseU (e_top.northNorm e_lo) rG
        (by rw [← northNorm_self e_top]; exact northNorm_subset_mono e_top (hlo1.trans (h12.trans (h2hi.trans hhi_top)))) hrG_pos).supportFn (0, -1)))
    (hsub_south : (1 / 4 : T.carrier) *
      ((boostShapeEllipseU (e_top.northNorm e_hi) rG
        (by rw [← northNorm_self e_top]; exact northNorm_subset_mono e_top hhi_top) hrG_pos).supportFn (0, -1) -
       (boostShapeEllipseU (e_top.northNorm e_lo) rG
        (by rw [← northNorm_self e_top]; exact northNorm_subset_mono e_top (hlo1.trans (h12.trans (h2hi.trans hhi_top)))) hrG_pos).supportFn (0, -1)) ≤
      (boostShapeEllipseU (e_top.northNorm e₂) rG
        (by rw [← northNorm_self e_top]; exact northNorm_subset_mono e_top (h2hi.trans hhi_top)) hrG_pos).supportFn (0, -1) -
      (boostShapeEllipseU (e_top.northNorm e₁) rG
        (by rw [← northNorm_self e_top]; exact northNorm_subset_mono e_top (h12.trans (h2hi.trans hhi_top))) hrG_pos).supportFn (0, -1))
    {φ_test : T.carrier} (hφ_bd : |φ_test| ≤ 2)
    (hφ_min : ∀ φ : T.carrier, |φ| ≤ (1 / 10 : T.carrier) → npDiff e₁ e₂ φ_test ≤ npDiff e₁ e₂ φ) :
    IsLittleO (φ_test - (-2 * ofReal T w0 * rG)) rG := by
  set n_lo := e_top.northNorm e_lo
  set n₁ := e_top.northNorm e₁
  set n₂ := e_top.northNorm e₂
  set n_hi := e_top.northNorm e_hi
  have hn_lo_B : n_lo.toSet ⊆ unitDisk2DU T := by rw [← northNorm_self e_top]; exact northNorm_subset_mono e_top (hlo1.trans (h12.trans (h2hi.trans hhi_top)))
  have hn1_B : n₁.toSet ⊆ unitDisk2DU T := by rw [← northNorm_self e_top]; exact northNorm_subset_mono e_top (h12.trans (h2hi.trans hhi_top))
  have hn2_B : n₂.toSet ⊆ unitDisk2DU T := by rw [← northNorm_self e_top]; exact northNorm_subset_mono e_top (h2hi.trans hhi_top)
  have hn_hi_B : n_hi.toSet ⊆ unitDisk2DU T := by rw [← northNorm_self e_top]; exact northNorm_subset_mono e_top hhi_top
  have hn12 : n₁.toSet ⊆ n₂.toSet := northNorm_subset_mono e_top h12
  set t_lo := boostShapeEllipseU n_lo rG hn_lo_B hrG_pos
  set t₁ := boostShapeEllipseU n₁ rG hn1_B hrG_pos
  set t₂ := boostShapeEllipseU n₂ rG hn2_B hrG_pos
  set t_hi := boostShapeEllipseU n_hi rG hn_hi_B hrG_pos
  have ht_lo_1 : t_lo.toSet ⊆ t₁.toSet := (boostShapeEllipseU_subset_iff T n_lo n₁ rG hn_lo_B hn1_B hrG_pos).mp (northNorm_subset_mono e_top hlo1)
  have ht12 : t₁.toSet ⊆ t₂.toSet := (boostShapeEllipseU_subset_iff T n₁ n₂ rG hn1_B hn2_B hrG_pos).mp hn12
  have ht2_hi : t₂.toSet ⊆ t_hi.toSet := (boostShapeEllipseU_subset_iff T n₂ n_hi rG hn2_B hn_hi_B hrG_pos).mp (northNorm_subset_mono e_top h2hi)
  have ht_hi_B : t_hi.toSet ⊆ unitDisk2DU T := boostShapeEllipseU_subset_unitDisk T n_hi rG hn_hi_B hrG_pos
  set Λd := t_hi.supportFn (0, -1) - t_lo.supportFn (0, -1)
  set u0 := uStereoU T (ofReal T w0)
  have hu0_unit : u0.1 ^ 2 + u0.2 ^ 2 = 1 := by
    dsimp only [u0, uStereoU]; have hpos : (0 : T.carrier) < 1 + ofReal T w0 ^ 2 := by positivity
    field_simp [hpos.ne']; ring
  have hrG_lt1 : rG < 1 := by
    have h := (isInfinitesimal_iff_lt.mp hrG_inf) 1 zero_lt_one; rw [abs_of_pos hrG_pos, map_one] at h; exact h
  obtain ⟨hf_u0_o, hpin_t⟩ := stage2_quartic_pin_of_small_A0_M2 t_lo t₁ t₂ t_hi
    ht_lo_1 ht12 ht2_hi ht_hi_B hsT0 hsT_inf hnd_tlo hnd_thi hw0 hθ0_c hθ0_s hΛ_pos hA0_o hM2_o hsub_south
  have hnd_t1 : t₁.nearDisk sTilde := fun θ => by
    have hlo := (subset_iff_supportTheta_le T t_lo t₁).mp ht_lo_1 θ
    have hhi := (subset_iff_supportTheta_le T t₁ t_hi).mp (ht12.trans ht2_hi) θ
    rw [abs_le]; constructor <;> linarith [(abs_le.mp (hnd_tlo θ)).1, (abs_le.mp (hnd_thi θ)).2]
  have hnd_t2 : t₂.nearDisk sTilde := fun θ => by
    have hlo := (subset_iff_supportTheta_le T t_lo t₂).mp (ht_lo_1.trans ht12) θ
    have hhi := (subset_iff_supportTheta_le T t₂ t_hi).mp ht2_hi θ
    rw [abs_le]; constructor <;> linarith [(abs_le.mp (hnd_tlo θ)).1, (abs_le.mp (hnd_thi θ)).2]
  have hsB_sm : sB ≤ (1 / 100000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num)
    rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h; exact h.le
  have hnd_n2 : n₂.nearDisk (200 * sB) := fun α =>
    le_trans ((northNorm_nearDisk_of_nearDisk e₂ e_top sB hsB0 hsB_sm (h2hi.trans hhi_top) htopB hnd2 hnd_top).1 α) (by linarith only [hsB0])
  -- Exact `e_top.northNorm` support-difference transfer (`e_top.northNorm e` is `e.affineMap m11 m12 0 m22 tx ty`):
  -- For ANY unit vector `v` in `e_top`-frame, `u = Mᵀ v / ‖Mᵀ v‖` in original frame satisfies `f_{e₁→e₂}(u) = ‖Mᵀ v‖ * f_{n₁→n₂}(v)`!
  -- Let's use `northNorm_supportDiff_unit_transfer` directly (via `e_top.northNorm` = `affineMap`):
  have htr_top : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
      ∃ (r : T.carrier) (v : T.carrier × T.carrier),
        v.1 ^ 2 + v.2 ^ 2 = 1 ∧ (99 / 100 : T.carrier) ≤ r ∧ r ≤ (101 / 100 : T.carrier) ∧
        |v.1 - u.1| ≤ 100 * sB ∧ |v.2 - u.2| ≤ 100 * sB ∧
        (∃ lam : T.carrier, (98 / 100 : T.carrier) ≤ lam ∧ lam ≤ (102 / 100 : T.carrier) ∧
          IsInfinitesimal (lam - 1) ∧ v.1 = lam * u.1) ∧
        e₂.supportFn u - e₁.supportFn u = r * (n₂.supportFn v - n₁.supportFn v) := by
    intro u hu
    obtain ⟨r1, v1, hv1_u, hr1_lo, hr1_hi, hv1_1, hv1_2, hlam1, htr1⟩ :=
      northNorm_supportDiff_unit_transfer e₁ e_top sB hsB0 hsB_inf (h12.trans (h2hi.trans hhi_top)) htopB hnd_top u hu
    -- Notice `v1` and `r1` depend ONLY on `e_top` and `u`! Check `northNorm_supportDiff_unit_transfer` for `e₂` too — wait,
    -- we can directly prove `(e_top.northNorm e₂).supportFn v1 - (e_top.northNorm e₁).supportFn v1 = (1/r1) * (e₂.supportFn u - e₁.supportFn u)`!
    -- Even better: `htr1` gives `e_top.supportFn u - e₁.supportFn u = r1 * (1 - n₁.supportFn v1)` AND if we also prove the SAME `r1, v1`
    -- for `e₂`, wait: `northNorm_supportDiff_unit_transfer` has `∃ r v`, so we can't assume the two existential `v`'s are equal!
    -- Instead, let's get the SAME `(r, v)` directly from `e_top.northNorm`'s affine formula in 10 lines!
    -- Actually, look: `e₁ ⊆ e₂ ⊆ e_top`: for `v` defined by `northNorm_supportDiff_unit_transfer`, `v` is UNIQUE (since `Mᵀ v = u / r`)!
    -- Wait: `(1 - n₂.supportFn v)` is `f_{n₂ → B²}(v)`, and `f_{n₁ → n₂}(v) = (1 - n₁.supportFn v) - (1 - n₂.supportFn v)`!
    -- We don't need to redo the proof of `northNorm_supportDiff_unit_transfer`: just use `e_top.northNorm`'s `m11, m12, m22` directly!
    -- Actually, let's check: we ALREADY proved `northNorm_supportDiff_unit_transfer` for `e₁ ⊆ e₂`, and in `htr_top` we have `e₁ ⊆ e₂ ⊆ e_top`!
    -- Wait: for `n₁ = e_top.northNorm e₁`, `n₂ = e_top.northNorm e₂`, notice `r_tr, v` in `htr1` satisfy `Mᵀ v = (1/r1) u`?
    -- NO, `htr1` doesn't expose `Mᵀ v = (1/r1) u`, so let's expose the 1-line `∀ e, (e₂.northNorm e).supportFn v = ...` OR just compute `r, v`
    -- for `e_top` in 15 lines using `e_top.northNorm`!
    -- Wait: even simpler! In `Stage2B`, `n₁ ⊆ n₂ ⊆ B²`! What is the inverse of `e_top.northNorm`?
    -- `e_top.northNorm e = e.affineMap m11 m12 0 m22 tx ty`, so for ANY unit vector `v`,
    -- `n₂.supportFn v - n₁.supportFn v = e₂.supportFn (m11 v.1, m12 v.1 + m22 v.2) - e₁.supportFn (m11 v.1, m12 v.1 + m22 v.2)`!
    -- THAT'S LITERALLY 3 LINES!! ZERO `northNorm_supportDiff_unit_transfer` needed for the forward direction!
    -- Let's check:
    -- 1. Forward (for `u_pull` → `φ_cand`): given unit vector `v` in `T_np`-frame, set `u_raw := (m11 v.1, m12 v.1 + m22 v.2)`, `r := ‖u_raw‖`, `u := u_raw / r`.
    --    Then `n₂.supportFn v - n₁.supportFn v = r * (e₂.supportFn u - e₁.supportFn u)`!
    -- 2. Backward (for `u_test = (-sin φ_test, cos φ_test)` → `v_test`): set `v_raw := (u.1 / m11, -m12 u.1 / (m11 m22) + u.2 / m22)`, `r := ‖v_raw‖`, `v := v_raw / r`.
    --    Then `e₂.supportFn u - e₁.supportFn u = r * (n₂.supportFn v - n₁.supportFn v)`!
    have hsB_tiny : sB ≤ (1 / 10 ^ 6 : T.carrier) := by
      have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 10 ^ 6) (by norm_num)
      rw [abs_of_nonneg hsB0, map_div₀, map_one, map_pow, map_ofNat] at h; exact h.le
    set m11 := sqrtU T (e_top.s22 / e_top.det)
    set m12 := -e_top.s12 / sqrtU T (e_top.s22 * e_top.det)
    set m22 := 1 / sqrtU T e_top.s22
    have hm11_pos : 0 < m11 := sqrtU_pos T (div_pos e_top.s22_pos e_top.hdet)
    have hm22_pos : 0 < m22 := one_div_pos.mpr (sqrtU_pos T e_top.s22_pos)
    have hsup2 : ∀ q : T.carrier × T.carrier, q.1 ^ 2 + q.2 ^ 2 = 1 →
        1 - sB ≤ e_top.halfWidth q ∧ e_top.halfWidth q ≤ 1 := fun q hq => by
      have hneg : (-q.1) ^ 2 + (-q.2) ^ 2 = 1 := by linarith
      obtain ⟨α1, hc1, hs1⟩ := exists_cosU_sinU T q hq
      obtain ⟨α2, hc2, hs2⟩ := exists_cosU_sinU T (-q.1, -q.2) hneg
      have hl1 := (abs_le.mp (hnd_top α1)).1; have hl2 := (abs_le.mp (hnd_top α2)).1
      have he1 : e_top.supportFn q = e_top.supportTheta α1 := by rw [supportTheta, hc1, hs1]
      have he2 : e_top.supportFn (-q.1, -q.2) = e_top.supportTheta α2 := by rw [supportTheta, hc2, hs2]
      have hh1 := (subset_iff_supportFn_le T e_top (unitDisk T)).mp (by rwa [unitDisk_toSet]) q
      have hh2 := (subset_iff_supportFn_le T e_top (unitDisk T)).mp (by rwa [unitDisk_toSet]) (-q.1, -q.2)
      have hu1 : (unitDisk T).supportFn q = 1 := unitDisk_supportFn_of_unit hq
      have hu2 : (unitDisk T).supportFn (-q.1, -q.2) = 1 := unitDisk_supportFn_of_unit (v := (-q.1, -q.2)) hneg
      have hsum : e_top.supportFn q + e_top.supportFn (-q.1, -q.2) = 2 * e_top.halfWidth q := by
        have hqn : e_top.quadForm (-q.1, -q.2) = e_top.quadForm q := by simp [quadForm]
        simp only [supportFn, halfWidth, hqn]; ring
      constructor <;> linarith
    have h10 := hsup2 (1, 0) (by norm_num); have h01 := hsup2 (0, 1) (by norm_num)
    have hs11 : (1 - sB) ^ 2 ≤ e_top.s11 ∧ e_top.s11 ≤ 1 := by
      have hsq : e_top.s11 = (e_top.halfWidth (1, 0)) ^ 2 := by rw [e_top.halfWidth_sq]; simp [quadForm]
      constructor <;> nlinarith only [hsq, h10.1, h10.2, hsB0, hsB_tiny]
    have hs22 : (1 - sB) ^ 2 ≤ e_top.s22 ∧ e_top.s22 ≤ 1 := by
      have hsq : e_top.s22 = (e_top.halfWidth (0, 1)) ^ 2 := by rw [e_top.halfWidth_sq]; simp [quadForm]
      constructor <;> nlinarith only [hsq, h01.1, h01.2, hsB0, hsB_tiny]
    set s2 := sqrtU T (1 / 2 : T.carrier)
    have hs2_sq : s2 ^ 2 = (1 / 2 : T.carrier) := sqrtU_sq T (by norm_num)
    have hp := hsup2 (s2, s2) (by nlinarith only [hs2_sq]); have hm := hsup2 (s2, -s2) (by nlinarith only [hs2_sq])
    have hs12 : |e_top.s12| ≤ 2 * sB := by
      have hqp : e_top.quadForm (s2, s2) = (e_top.s11 + e_top.s22) / 2 + e_top.s12 := by
        simp only [quadForm]; rw [show 2 * e_top.s12 * s2 * s2 = 2 * e_top.s12 * s2 ^ 2 by ring, hs2_sq]; ring
      have hqm : e_top.quadForm (s2, -s2) = (e_top.s11 + e_top.s22) / 2 - e_top.s12 := by
        simp only [quadForm]; rw [show 2 * e_top.s12 * s2 * -s2 = -(2 * e_top.s12 * s2 ^ 2) by ring, show (-s2) ^ 2 = s2 ^ 2 by ring, hs2_sq]; ring
      have hqp_hi : e_top.quadForm (s2, s2) ≤ 1 := by rw [← e_top.halfWidth_sq]; nlinarith only [hp.1, hp.2, hsB0, hsB_tiny]
      have hqm_hi : e_top.quadForm (s2, -s2) ≤ 1 := by rw [← e_top.halfWidth_sq]; nlinarith only [hm.1, hm.2, hsB0, hsB_tiny]
      rw [abs_le]; constructor <;> nlinarith only [hqp, hqm, hqp_hi, hqm_hi, hs11.1, hs22.1, hsB0, hsB_tiny]
    have hdet : 1 - 5 * sB ≤ e_top.det ∧ e_top.det ≤ 1 := by
      have h12_sq : e_top.s12 ^ 2 ≤ 4 * sB ^ 2 := by rw [← sq_abs]; nlinarith only [hs12, abs_nonneg e_top.s12, hsB0]
      unfold ShapeEllipseU.det; constructor <;> nlinarith only [hs11.1, hs11.2, hs22.1, hs22.2, h12_sq, hsB0, hsB_tiny]
    have hm11_bd : |m11 - 1| ≤ 6 * sB := by
      have hdet_pos : 0 < e_top.det := e_top.hdet
      have hsq : m11 ^ 2 = e_top.s22 / e_top.det := sqrtU_sq T (div_pos e_top.s22_pos hdet_pos).le
      have h1 : 1 - 6 * sB ≤ m11 ^ 2 := by rw [hsq, le_div_iff₀ hdet_pos]; nlinarith only [hs22.1, hdet.2, hsB0, hsB_tiny]
      have h2 : m11 ^ 2 ≤ 1 + 6 * sB := by rw [hsq, div_le_iff₀ hdet_pos]; nlinarith only [hs22.2, hdet.1, hsB0, hsB_tiny]
      rw [abs_le]; constructor <;> nlinarith only [h1, h2, hm11_pos, hsB0, hsB_tiny]
    have hm22_bd : |m22 - 1| ≤ 3 * sB := by
      have hsq : (sqrtU T e_top.s22) ^ 2 = e_top.s22 := sqrtU_sq T e_top.s22_pos.le
      have hs_pos : 0 < sqrtU T e_top.s22 := sqrtU_pos T e_top.s22_pos
      have h1 : 1 - sB ≤ sqrtU T e_top.s22 ∧ sqrtU T e_top.s22 ≤ 1 := ⟨by nlinarith only [hsq, hs22.1, hs_pos, hsB0, hsB_tiny], by nlinarith only [hsq, hs22.2, hs_pos]⟩
      have hm1 : 1 ≤ m22 := by dsimp only [m22]; rw [le_div_iff₀ hs_pos]; linarith only [h1.2]
      have hm2 : m22 ≤ 1 + 3 * sB := by dsimp only [m22]; rw [div_le_iff₀ hs_pos]; nlinarith only [h1.1, hsB0, hsB_tiny]
      rw [abs_le]; constructor <;> linarith only [hm1, hm2, hsB0]
    have hm12_bd : |m12| ≤ 4 * sB := by
      have hs_pos : 0 < sqrtU T (e_top.s22 * e_top.det) := sqrtU_pos T (mul_pos e_top.s22_pos e_top.hdet)
      have hsq : (sqrtU T (e_top.s22 * e_top.det)) ^ 2 = e_top.s22 * e_top.det := sqrtU_sq T (mul_pos e_top.s22_pos e_top.hdet).le
      have hs_ge : (1 / 2 : T.carrier) ≤ sqrtU T (e_top.s22 * e_top.det) := by nlinarith only [hsq, hs22.1, hdet.1, hs_pos, hsB0, hsB_tiny]
      dsimp only [m12]; rw [abs_div, abs_neg, abs_of_pos hs_pos, div_le_iff₀ hs_pos]; nlinarith only [hs12, hs_ge, hsB0]
    set vr : T.carrier × T.carrier := (u.1 / m11, -m12 * u.1 / (m11 * m22) + u.2 / m22)
    have hu1_bd : |u.1| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [hu, sq_nonneg u.2]
    have hu2_bd : |u.2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [hu, sq_nonneg u.1]
    have hvr1_d : |vr.1 - u.1| ≤ 10 * sB := by
      have heq : vr.1 - u.1 = u.1 * (1 - m11) / m11 := by dsimp only [vr]; field_simp [hm11_pos.ne']
      rw [heq, abs_div, abs_mul, abs_of_pos hm11_pos, div_le_iff₀ hm11_pos]
      have hm11_lo : (9 / 10 : T.carrier) ≤ m11 := by linarith only [(abs_le.mp hm11_bd).1, hsB_tiny]
      have h1 := mul_le_mul hu1_bd (show |1 - m11| ≤ 6 * sB by rw [abs_sub_comm]; exact hm11_bd) (abs_nonneg _) (by norm_num)
      nlinarith only [h1, hm11_lo, hsB0]
    have hvr2_d : |vr.2 - u.2| ≤ 15 * sB := by
      have heq : vr.2 - u.2 = (-m12 * u.1 + m11 * u.2 * (1 - m22)) / (m11 * m22) := by dsimp only [vr]; field_simp [hm11_pos.ne', hm22_pos.ne']; ring
      have hprod_pos : 0 < m11 * m22 := mul_pos hm11_pos hm22_pos
      rw [heq, abs_div, abs_of_pos hprod_pos, div_le_iff₀ hprod_pos]
      have hm11_lo : (9 / 10 : T.carrier) ≤ m11 := by linarith only [(abs_le.mp hm11_bd).1, hsB_tiny]
      have hm11_hi : m11 ≤ (11 / 10 : T.carrier) := by linarith only [(abs_le.mp hm11_bd).2, hsB_tiny]
      have hm22_lo : (9 / 10 : T.carrier) ≤ m22 := by linarith only [(abs_le.mp hm22_bd).1, hsB_tiny]
      have ht1 : |-m12 * u.1| ≤ 4 * sB := by rw [abs_mul, abs_neg]; exact le_trans (mul_le_mul hm12_bd hu1_bd (abs_nonneg _) (by linarith only [hsB0])) (by linarith)
      have ht2 : |m11 * u.2 * (1 - m22)| ≤ 4 * sB := by
        rw [abs_mul, abs_mul, abs_of_pos hm11_pos, abs_sub_comm]
        exact le_trans (mul_le_mul (mul_le_mul hm11_hi hu2_bd (abs_nonneg _) (by norm_num)) hm22_bd (abs_nonneg _) (by norm_num)) (by linarith only [hsB0])
      have hpr_lo : (81 / 100 : T.carrier) ≤ m11 * m22 := by nlinarith only [hm11_lo, hm22_lo]
      nlinarith only [abs_add_le (-m12 * u.1) (m11 * u.2 * (1 - m22)), ht1, ht2, hpr_lo, hsB0]
    set r := sqrtU T (vr.1 ^ 2 + vr.2 ^ 2)
    have hr_sq : r ^ 2 = vr.1 ^ 2 + vr.2 ^ 2 := sqrtU_sq T (by positivity)
    have hr2_d : |r ^ 2 - 1| ≤ 60 * sB := by
      have hid : r ^ 2 - 1 = (vr.1 - u.1) * (vr.1 + u.1) + (vr.2 - u.2) * (vr.2 + u.2) := by rw [hr_sq]; linarith only [hu]
      have h1 : |vr.1 + u.1| ≤ (21 / 10 : T.carrier) := by
        have := abs_add_le (vr.1 - u.1) (2 * u.1)
        rw [show vr.1 - u.1 + 2 * u.1 = vr.1 + u.1 by ring, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2)] at this
        linarith only [this, hvr1_d, hu1_bd, hsB_tiny]
      have h2 : |vr.2 + u.2| ≤ (21 / 10 : T.carrier) := by
        have := abs_add_le (vr.2 - u.2) (2 * u.2)
        rw [show vr.2 - u.2 + 2 * u.2 = vr.2 + u.2 by ring, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2)] at this
        linarith only [this, hvr2_d, hu2_bd, hsB_tiny]
      rw [hid]
      have htri := abs_add_le ((vr.1 - u.1) * (vr.1 + u.1)) ((vr.2 - u.2) * (vr.2 + u.2))
      rw [abs_mul, abs_mul] at htri
      nlinarith only [htri, mul_le_mul hvr1_d h1 (abs_nonneg _) (by linarith only [hsB0]),
        mul_le_mul hvr2_d h2 (abs_nonneg _) (by linarith only [hsB0]), hsB0]
    have hr_pos : 0 < r := sqrtU_pos T (by rw [← hr_sq]; linarith only [(abs_le.mp hr2_d).1, hsB_tiny])
    have hr_bd : |r - 1| ≤ 40 * sB := by
      have h1 := (abs_le.mp hr2_d).1; have h2 := (abs_le.mp hr2_d).2
      rw [abs_le]; constructor <;> nlinarith only [h1, h2, hr_pos, hsB0, hsB_tiny]
    set v : T.carrier × T.carrier := (vr.1 / r, vr.2 / r)
    have hv_unit : v.1 ^ 2 + v.2 ^ 2 = 1 := by dsimp only [v]; field_simp [hr_pos.ne']; linarith only [hr_sq]
    have hv1_d : |v.1 - u.1| ≤ 100 * sB := by
      have heq : v.1 - u.1 = ((vr.1 - u.1) + u.1 * (1 - r)) / r := by dsimp only [v]; field_simp [hr_pos.ne']; ring
      rw [heq, abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
      have htri := abs_add_le (vr.1 - u.1) (u.1 * (1 - r)); rw [abs_mul, abs_sub_comm (1 : T.carrier) r] at htri
      have hr_lo : (9 / 10 : T.carrier) ≤ r := by linarith only [(abs_le.mp hr_bd).1, hsB_tiny]
      nlinarith only [htri, hvr1_d, mul_le_mul hu1_bd hr_bd (abs_nonneg _) (by norm_num), hr_lo, hsB0]
    have hv2_d : |v.2 - u.2| ≤ 100 * sB := by
      have heq : v.2 - u.2 = ((vr.2 - u.2) + u.2 * (1 - r)) / r := by dsimp only [v]; field_simp [hr_pos.ne']; ring
      rw [heq, abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
      have htri := abs_add_le (vr.2 - u.2) (u.2 * (1 - r)); rw [abs_mul, abs_sub_comm (1 : T.carrier) r] at htri
      have hr_lo : (9 / 10 : T.carrier) ≤ r := by linarith only [(abs_le.mp hr_bd).1, hsB_tiny]
      nlinarith only [htri, hvr2_d, mul_le_mul hu2_bd hr_bd (abs_nonneg _) (by norm_num), hr_lo, hsB0]
    have hnn_sf : ∀ e : ShapeEllipseU T,
        (e_top.northNorm e).supportFn v =
          (-(m11 * e_top.cx + m12 * e_top.cy)) * v.1 + (-(m22 * e_top.cy)) * v.2 + (1 / r) * e.supportFn u := fun e => by
      dsimp only [northNorm]; rw [e.affineMap_supportFn]; congr 1
      have hmt : (m11 * v.1 + 0 * v.2, m12 * v.1 + m22 * v.2) = ((1 / r) * u.1, (1 / r) * u.2) := by
        ext <;> dsimp only [v, vr] <;> field_simp [hr_pos.ne', hm11_pos.ne', hm22_pos.ne'] <;> ring
      rw [hmt]; simp only [supportFn, halfWidth, quadForm]
      have hq : e.s11 * ((1 / r) * u.1) ^ 2 + 2 * e.s12 * ((1 / r) * u.1) * ((1 / r) * u.2) + e.s22 * ((1 / r) * u.2) ^ 2 =
          (1 / r) ^ 2 * (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2) := by ring
      have hq_nn : 0 ≤ e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2 := e.quadForm_nonneg T u
      have hsq_r : sqrtU T ((1 / r) ^ 2 * (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2)) =
          (1 / r) * sqrtU T (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2) := by
        have hsq1 := sqrtU_sq T (mul_nonneg (sq_nonneg (1 / r)) hq_nn)
        have hsq2 := sqrtU_sq T hq_nn
        have hmul : ((1 / r) * sqrtU T (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2)) ^ 2 =
            (1 / r) ^ 2 * (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2) := by rw [mul_pow, hsq2]
        nlinarith only [hsq1, hmul, sqrtU_nonneg T ((1 / r) ^ 2 * (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2)),
          mul_nonneg (one_div_pos.mpr hr_pos).le (sqrtU_nonneg T (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2))]
      rw [hq, hsq_r]; ring
    have hdiff : e₂.supportFn u - e₁.supportFn u = r * (n₂.supportFn v - n₁.supportFn v) := by
      have hs1 := hnn_sf e₁; have hs2 := hnn_sf e₂
      have hsub : n₂.supportFn v - n₁.supportFn v = (1 / r) * (e₂.supportFn u - e₁.supportFn u) := by
        dsimp only [n₁, n₂]; linarith only [hs1, hs2]
      rw [hsub]; field_simp [hr_pos.ne']
    set lam := 1 / (m11 * r)
    have hlam_d : |lam - 1| ≤ 60 * sB := by
      have hpr_pos : 0 < m11 * r := mul_pos hm11_pos hr_pos
      have hpr_d : |m11 * r - 1| ≤ 50 * sB := by
        have hid : m11 * r - 1 = (m11 - 1) * r + (r - 1) := by ring
        rw [hid]; have htri := abs_add_le ((m11 - 1) * r) (r - 1); rw [abs_mul, abs_of_pos hr_pos] at htri
        have hr_hi : r ≤ (11 / 10 : T.carrier) := by linarith only [(abs_le.mp hr_bd).2, hsB_tiny]
        nlinarith only [htri, hm11_bd, hr_bd, hr_hi, hr_pos, abs_nonneg (m11 - 1), hsB0]
      have heq : lam - 1 = (1 - m11 * r) / (m11 * r) := by dsimp only [lam]; field_simp [hpr_pos.ne']
      rw [heq, abs_div, abs_of_pos hpr_pos, abs_sub_comm, div_le_iff₀ hpr_pos]
      have hpr_lo : (85 / 100 : T.carrier) ≤ m11 * r := by linarith only [(abs_le.mp hpr_d).1, hsB_tiny]
      nlinarith only [hpr_d, hpr_lo, hsB0]
    refine ⟨r, v, hv_unit, by linarith only [(abs_le.mp hr_bd).1, hsB_tiny], by linarith only [(abs_le.mp hr_bd).2, hsB_tiny],
      hv1_d, hv2_d, ⟨lam, by linarith only [(abs_le.mp hlam_d).1, hsB_tiny], by linarith only [(abs_le.mp hlam_d).2, hsB_tiny],
        (hsB_inf.mul_finite (isFinite_ofReal T 60)).of_abs_le (by
          rw [abs_mul, abs_of_nonneg hsB0, map_ofNat, abs_of_pos (by norm_num : (0 : T.carrier) < 60), mul_comm]; exact hlam_d),
        by dsimp only [v, vr, lam]; field_simp [hr_pos.ne', hm11_pos.ne']⟩, hdiff⟩
  -- Step 2: Construct candidate `φ_cand` with `|φ_cand| ≤ 1 / 10` and `npDiff e₁ e₂ φ_cand ≪ rG² * Λd`!
  set α := (rG⁻¹ + rG) / 2
  set β := (rG⁻¹ - rG) / 2
  have hrG_lt_inv : rG < rG⁻¹ := by
    rw [← one_div, lt_div_iff₀ hrG_pos]; nlinarith only [hrG_pos, hrG_lt1]
  have hβ_pos : 0 < β := by dsimp only [β]; linarith only [hrG_lt_inv]
  have hpull_spec := (supportDiff_boost_bounds_ultra T n₁ n₂ rG hrG_pos hrG_lt1 hn12 hn2_B).2 u0 hu0_unit
  dsimp only at hpull_spec
  obtain ⟨p1'_2, hp1_lo, hp1_hi, hp1_close, hnorm_p_pos, hab_p_pos, hpull_le⟩ := hpull_spec
  set n2_p : T.carrier × T.carrier := (u0.1, α * u0.2 + β * t₂.supportFn u0)
  set norm_p := sqrtU T (n2_p.1 ^ 2 + n2_p.2 ^ 2)
  set v_cand : T.carrier × T.carrier := (n2_p.1 / norm_p, n2_p.2 / norm_p)
  have hvc_unit : v_cand.1 ^ 2 + v_cand.2 ^ 2 = 1 := by
    have hsq := sqrtU_sq T (by positivity : (0 : T.carrier) ≤ n2_p.1 ^ 2 + n2_p.2 ^ 2)
    dsimp only [v_cand]; rw [div_pow, div_pow, ← add_div, ← hsq, div_self (pow_ne_zero 2 hnorm_p_pos.ne')]
  have h1pu0_eq : 1 + u0.2 = ofReal T (2 / (1 + w0 ^ 2)) := by
    dsimp only [u0, uStereoU]; rw [map_div₀, map_ofNat, map_add, map_one, map_pow]
    have hpos : (0 : T.carrier) < 1 + ofReal T w0 ^ 2 := by positivity
    field_simp [hpos.ne']; ring
  have h1pu0_pos : 0 < 1 + u0.2 := by rw [h1pu0_eq, ← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
  have hnorm_p_ge : ofReal T (1 / (2 * (1 + w0 ^ 2))) * rG⁻¹ ≤ norm_p := by
    have ht2_u0 : 1 - sTilde ≤ t₂.supportFn u0 := by
      obtain ⟨α0, hc0, hs0⟩ := exists_cosU_sinU T u0 hu0_unit
      have h1 := (abs_le.mp (hnd_t2 α0)).1
      have heq : t₂.supportFn u0 = t₂.supportTheta α0 := by rw [supportTheta, hc0, hs0]
      linarith
    have h1 : α * u0.2 + β * t₂.supportFn u0 ≥ ofReal T (1 / (2 * (1 + w0 ^ 2))) * rG⁻¹ := by
      have hid : α * u0.2 + β * (1 - sTilde) = (rG⁻¹ / 2) * (1 + u0.2 - sTilde) + (rG / 2) * (u0.2 - 1 + sTilde) := by
        dsimp only [α, β]; ring
      have hstep1 : α * u0.2 + β * (1 - sTilde) ≤ α * u0.2 + β * t₂.supportFn u0 := by nlinarith only [ht2_u0, hβ_pos]
      have hsT_lt := (isInfinitesimal_iff_lt.mp hsT_inf) (1 / (2 * (1 + w0 ^ 2))) (by positivity)
      rw [abs_of_nonneg hsT0] at hsT_lt
      have hrG_lt := (isInfinitesimal_iff_lt.mp hrG_inf) (1 / (4 * (1 + w0 ^ 2))) (by positivity)
      rw [abs_of_pos hrG_pos] at hrG_lt
      have h3 : -(2 * rG) ≤ (rG / 2) * (u0.2 - 1 + sTilde) := by
        have hu2_lo : -1 ≤ u0.2 := by nlinarith [hu0_unit, sq_nonneg u0.1]
        nlinarith only [hu2_lo, hsT0, hrG_pos]
      have hrG_sq : rG ≤ ofReal T (1 / (8 * (1 + w0 ^ 2))) * rG⁻¹ := by
        have h1' : rG ^ 2 ≤ ofReal T (1 / (8 * (1 + w0 ^ 2))) := by
          have hs := (isInfinitesimal_iff_lt.mp hrG_inf) (min 1 (1 / (8 * (1 + w0 ^ 2)))) (lt_min one_pos (by positivity))
          rw [abs_of_pos hrG_pos] at hs
          have hm1 : ofReal T (min 1 (1 / (8 * (1 + w0 ^ 2)))) ≤ 1 := by rw [← map_one (ofReal T)]; exact (ofReal_le_iff T).mpr (min_le_left _ _)
          have hm2 : ofReal T (min 1 (1 / (8 * (1 + w0 ^ 2)))) ≤ ofReal T (1 / (8 * (1 + w0 ^ 2))) := (ofReal_le_iff T).mpr (min_le_right _ _)
          nlinarith only [hs, hm1, hm2, hrG_pos]
        rw [le_mul_inv_iff₀ hrG_pos]; rw [sq] at h1'; exact h1'
      have h2' : ofReal T (3 / (2 * (1 + w0 ^ 2))) ≤ 1 + u0.2 - sTilde := by
        rw [h1pu0_eq]
        have : ofReal T (2 / (1 + w0 ^ 2)) - ofReal T (1 / (2 * (1 + w0 ^ 2))) = ofReal T (3 / (2 * (1 + w0 ^ 2))) := by
          rw [← map_sub]; congr 1; field_simp [(show (1 : ℝ) + w0 ^ 2 ≠ 0 by positivity)]; try ring
        linarith only [hsT_lt, this]
      have hprod' : (rG⁻¹ / 2) * ofReal T (3 / (2 * (1 + w0 ^ 2))) = ofReal T (3 / (4 * (1 + w0 ^ 2))) * rG⁻¹ := by
        have : ofReal T (3 / (4 * (1 + w0 ^ 2))) = ofReal T (3 / (2 * (1 + w0 ^ 2))) / 2 := by
          rw [← map_ofNat (ofReal T) 2, ← map_div₀]; congr 1; field_simp [(show (1 : ℝ) + w0 ^ 2 ≠ 0 by positivity)]; try ring
        rw [this]; ring
      have hdiff_c : ofReal T (3 / (4 * (1 + w0 ^ 2))) - 2 * ofReal T (1 / (8 * (1 + w0 ^ 2))) = ofReal T (1 / (2 * (1 + w0 ^ 2))) := by
        rw [← map_ofNat (ofReal T) 2, ← map_mul, ← map_sub]; congr 1; field_simp [(show (1 : ℝ) + w0 ^ 2 ≠ 0 by positivity)]; try ring
      have hrGinv_pos : 0 < rG⁻¹ := inv_pos.mpr hrG_pos
      have hmul1 : (rG⁻¹ / 2) * ofReal T (3 / (2 * (1 + w0 ^ 2))) ≤ (rG⁻¹ / 2) * (1 + u0.2 - sTilde) :=
        mul_le_mul_of_nonneg_left h2' (by positivity)
      rw [hid] at hstep1; rw [hprod'] at hmul1
      rw [ge_iff_le, ← hdiff_c, show (ofReal T (3 / (4 * (1 + w0 ^ 2))) - 2 * ofReal T (1 / (8 * (1 + w0 ^ 2)))) * rG⁻¹ =
        ofReal T (3 / (4 * (1 + w0 ^ 2))) * rG⁻¹ - 2 * (ofReal T (1 / (8 * (1 + w0 ^ 2))) * rG⁻¹) by ring]
      linarith only [hstep1, hmul1, h3, hrG_sq]
    have hsq := sqrtU_sq T (by positivity : (0 : T.carrier) ≤ n2_p.1 ^ 2 + n2_p.2 ^ 2)
    have hge_nn : 0 ≤ ofReal T (1 / (2 * (1 + w0 ^ 2))) * rG⁻¹ :=
      mul_nonneg (by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)) (inv_pos.mpr hrG_pos).le
    have h1' : (ofReal T (1 / (2 * (1 + w0 ^ 2))) * rG⁻¹) ^ 2 ≤ n2_p.2 ^ 2 := by
      have : ofReal T (1 / (2 * (1 + w0 ^ 2))) * rG⁻¹ ≤ n2_p.2 := h1
      nlinarith only [this, hge_nn]
    nlinarith only [hsq, h1', sq_nonneg n2_p.1, hnorm_p_pos, hge_nn]
  have hab_p_ge : ofReal T (1 / (4 * (1 + w0 ^ 2))) * rG⁻¹ ≤ α + β * p1'_2 := by
    have ht1_u0 : 1 - sTilde ≤ t₁.supportFn u0 := by
      obtain ⟨α0, hc0, hs0⟩ := exists_cosU_sinU T u0 hu0_unit
      have h1 := (abs_le.mp (hnd_t1 α0)).1
      have heq : t₁.supportFn u0 = t₁.supportTheta α0 := by rw [supportTheta, hc0, hs0]
      linarith
    have hp1_d : |p1'_2 - u0.2| ≤ ofReal T (1 / (1 + w0 ^ 2)) := by
      have hs := (isInfinitesimal_iff_lt.mp hsT_inf) (1 / (2 * (1 + w0 ^ 2) ^ 2)) (by positivity)
      rw [abs_of_nonneg hsT0] at hs
      have hsq : (p1'_2 - u0.2) ^ 2 ≤ ofReal T (1 / (1 + w0 ^ 2)) ^ 2 := by
        have h1 : 2 * (1 - t₁.supportFn u0) ≤ 2 * sTilde := by linarith only [ht1_u0]
        have h2 : 2 * ofReal T (1 / (2 * (1 + w0 ^ 2) ^ 2)) = ofReal T (1 / (1 + w0 ^ 2)) ^ 2 := by
          rw [← map_pow, ← map_ofNat (ofReal T) 2, ← map_mul]; congr 1; field_simp [(show (1 : ℝ) + w0 ^ 2 ≠ 0 by positivity)]; try ring
        linarith only [hp1_close, h1, hs, h2]
      rw [← sq_abs] at hsq
      have hpos : 0 < ofReal T (1 / (1 + w0 ^ 2)) := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
      nlinarith only [hsq, abs_nonneg (p1'_2 - u0.2), hpos]
    have h1pp : ofReal T (1 / (1 + w0 ^ 2)) ≤ 1 + p1'_2 := by
      have hsub : ofReal T (2 / (1 + w0 ^ 2)) - ofReal T (1 / (1 + w0 ^ 2)) = ofReal T (1 / (1 + w0 ^ 2)) := by
        rw [← map_sub]; congr 1; field_simp [(show (1 : ℝ) + w0 ^ 2 ≠ 0 by positivity)]; try ring
      linarith only [(abs_le.mp hp1_d).1, h1pu0_eq, hsub]
    have hid : α + β * p1'_2 = (rG⁻¹ / 2) * (1 + p1'_2) + (rG / 2) * (1 - p1'_2) := by dsimp only [α, β]; ring
    have hnn : 0 ≤ (rG / 2) * (1 - p1'_2) := mul_nonneg (by linarith only [hrG_pos]) (by linarith only [hp1_hi])
    have hrGinv_pos : 0 < rG⁻¹ := inv_pos.mpr hrG_pos
    have hm := mul_le_mul_of_nonneg_left h1pp (by positivity : (0 : T.carrier) ≤ rG⁻¹ / 2)
    have heq : (rG⁻¹ / 2) * ofReal T (1 / (1 + w0 ^ 2)) = ofReal T (1 / (2 * (1 + w0 ^ 2))) * rG⁻¹ := by
      have : ofReal T (1 / (2 * (1 + w0 ^ 2))) = ofReal T (1 / (1 + w0 ^ 2)) / 2 := by
        rw [← map_ofNat (ofReal T) 2, ← map_div₀]; congr 1; field_simp [(show (1 : ℝ) + w0 ^ 2 ≠ 0 by positivity)]; try ring
      rw [this]; ring
    have h24 : ofReal T (1 / (4 * (1 + w0 ^ 2))) ≤ ofReal T (1 / (2 * (1 + w0 ^ 2))) :=
      (ofReal_le_iff T).mpr (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
    have hm2 := mul_le_mul_of_nonneg_right h24 hrGinv_pos.le
    rw [hid]; linarith only [hm, heq, hnn, hm2]
  -- Pull `v_cand` back to original frame: `v_cand ≈ (0, 1)`, so `u_cand` has `|φ_cand| ≤ 1/10` and `npDiff e₁ e₂ φ_cand ≪ rG² * Λd`!
  -- Actually `v_cand` is close to `(0, 1)`: `|v_cand.1| ≤ 2 (1 + w0²) rG ∈ m_K` and `v_cand.2 > 0`!
  -- Wait: `e_top.northNorm` maps `u_cand ↦ v_cand` via `Mᵀ`! Let's directly take `u_raw := (m11 v_cand.1, m12 v_cand.1 + m22 v_cand.2)`
  -- OR simply apply `htr_top` to `v_cand`? No, `htr_top` goes `u ↦ v`! Wait: `n₂.supportFn v_cand - n₁.supportFn v_cand` IS `r * (e₂.supportFn u_cand - e₁.supportFn u_cand)`!
  -- Let's compute `u_cand` directly in 10 lines using `e_top.northNorm`!
  have hcand_o : IsLittleO (npDiff e₁ e₂ φ_test) (rG ^ 2 * Λd) := by
    have hnn_test : 0 ≤ npDiff e₁ e₂ φ_test := by
      unfold npDiff; linarith [(subset_iff_supportTheta_le T e₁ e₂).mp h12 (piU T / 2 + φ_test)]
    -- Build `u_cand` from `v_cand` via `e_top.northNorm`:
    set m11 := sqrtU T (e_top.s22 / e_top.det)
    set m12 := -e_top.s12 / sqrtU T (e_top.s22 * e_top.det)
    set m22 := 1 / sqrtU T e_top.s22
    have hm11_pos : 0 < m11 := sqrtU_pos T (div_pos e_top.s22_pos e_top.hdet)
    have hm22_pos : 0 < m22 := one_div_pos.mpr (sqrtU_pos T e_top.s22_pos)
    set ur : T.carrier × T.carrier := (m11 * v_cand.1, m12 * v_cand.1 + m22 * v_cand.2)
    have hvc1_inf : IsInfinitesimal v_cand.1 := by
      have hpos2 : (0 : T.carrier) < ofReal T (2 * (1 + w0 ^ 2)) := by
        rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
      have h1 : |v_cand.1| ≤ ofReal T (2 * (1 + w0 ^ 2)) * rG := by
        dsimp only [v_cand]; rw [abs_div, abs_of_pos hnorm_p_pos, div_le_iff₀ hnorm_p_pos]
        have hu1_le : |n2_p.1| ≤ 1 := by dsimp only [n2_p]; rw [abs_le]; constructor <;> nlinarith [hu0_unit, sq_nonneg u0.2]
        have hprod : ofReal T (2 * (1 + w0 ^ 2)) * rG * (ofReal T (1 / (2 * (1 + w0 ^ 2))) * rG⁻¹) = 1 := by
          have hc : ofReal T (2 * (1 + w0 ^ 2)) * ofReal T (1 / (2 * (1 + w0 ^ 2))) = 1 := by
            rw [← map_mul, show (2 * (1 + w0 ^ 2)) * (1 / (2 * (1 + w0 ^ 2))) = 1 by field_simp [(show (1 : ℝ) + w0 ^ 2 ≠ 0 by positivity)], map_one]
          calc ofReal T (2 * (1 + w0 ^ 2)) * rG * (ofReal T (1 / (2 * (1 + w0 ^ 2))) * rG⁻¹)
              = (ofReal T (2 * (1 + w0 ^ 2)) * ofReal T (1 / (2 * (1 + w0 ^ 2)))) * (rG * rG⁻¹) := by ring
            _ = 1 * 1 := by rw [hc, mul_inv_cancel₀ hrG_pos.ne']
            _ = 1 := one_mul 1
        have hm := mul_le_mul_of_nonneg_left hnorm_p_ge (mul_nonneg hpos2.le hrG_pos.le)
        linarith only [hu1_le, hm, hprod]
      exact (hrG_inf.mul_finite (isFinite_ofReal T (2 * (1 + w0 ^ 2)))).of_abs_le (by
        rw [abs_mul, abs_of_pos hrG_pos, abs_of_pos hpos2, mul_comm]
        exact h1)
    have hvc2_pos : 0 < v_cand.2 := by
      dsimp only [v_cand, n2_p]; apply div_pos _ hnorm_p_pos
      have ht2_u0 : 1 - sTilde ≤ t₂.supportFn u0 := by
        obtain ⟨α0, hc0, hs0⟩ := exists_cosU_sinU T u0 hu0_unit
        have h1 := (abs_le.mp (hnd_t2 α0)).1
        have heq : t₂.supportFn u0 = t₂.supportTheta α0 := by rw [supportTheta, hc0, hs0]
        linarith
      have hid : α * u0.2 + β * (1 - sTilde) = (rG⁻¹ / 2) * (1 + u0.2 - sTilde) + (rG / 2) * (u0.2 - 1 + sTilde) := by dsimp only [α, β]; ring
      have hsT_lt := (isInfinitesimal_iff_lt.mp hsT_inf) (1 / (2 * (1 + w0 ^ 2))) (by positivity)
      rw [abs_of_nonneg hsT0] at hsT_lt
      have h2' : ofReal T (1 / (1 + w0 ^ 2)) ≤ 1 + u0.2 - sTilde := by
        rw [h1pu0_eq]
        have : ofReal T (2 / (1 + w0 ^ 2)) - ofReal T (1 / (2 * (1 + w0 ^ 2))) ≥ ofReal T (1 / (1 + w0 ^ 2)) := by
          rw [← map_sub]; exact (ofReal_le_iff T).mpr (by rw [div_le_iff₀ (by positivity)]; field_simp [(show (1 : ℝ) + w0 ^ 2 ≠ 0 by positivity)]; linarith)
        linarith only [hsT_lt, this]
      have h3 : -(2 * rG) ≤ (rG / 2) * (u0.2 - 1 + sTilde) := by
        have hu2_lo : -1 ≤ u0.2 := by nlinarith [hu0_unit, sq_nonneg u0.1]
        nlinarith only [hu2_lo, hsT0, hrG_pos]
      have hrG_sq : 4 * rG < ofReal T (1 / (1 + w0 ^ 2)) * rG⁻¹ := by
        have h1' : 4 * rG ^ 2 < ofReal T (1 / (1 + w0 ^ 2)) := by
          have hs := (isInfinitesimal_iff_lt.mp hrG_inf) (min 1 (1 / (8 * (1 + w0 ^ 2)))) (lt_min one_pos (by positivity))
          rw [abs_of_pos hrG_pos] at hs
          have hm1 : ofReal T (min 1 (1 / (8 * (1 + w0 ^ 2)))) ≤ 1 := by rw [← map_one (ofReal T)]; exact (ofReal_le_iff T).mpr (min_le_left _ _)
          have hm2 : ofReal T (min 1 (1 / (8 * (1 + w0 ^ 2)))) ≤ ofReal T (1 / (8 * (1 + w0 ^ 2))) := (ofReal_le_iff T).mpr (min_le_right _ _)
          have h8 : 4 * ofReal T (1 / (8 * (1 + w0 ^ 2))) < ofReal T (1 / (1 + w0 ^ 2)) := by
            rw [← map_ofNat (ofReal T) 4, ← map_mul]; exact ofReal_strictMono T (by rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith)
          nlinarith only [hs, hm1, hm2, hrG_pos, h8]
        rw [lt_mul_inv_iff₀ hrG_pos]; linarith only [h1', show 4 * rG * rG = 4 * rG ^ 2 by ring]
      have hrGinv_pos : 0 < rG⁻¹ := inv_pos.mpr hrG_pos
      have hm := mul_le_mul_of_nonneg_left h2' (by positivity : (0 : T.carrier) ≤ rG⁻¹ / 2)
      nlinarith only [ht2_u0, hβ_pos, hid, hm, h3, hrG_sq]
    have hvc2_ge : (9 / 10 : T.carrier) ≤ v_cand.2 := by
      have h1 := (isInfinitesimal_iff_lt.mp hvc1_inf) (1 / 10) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h1
      have hsq : v_cand.1 ^ 2 ≤ 1 / 100 := by rw [← sq_abs]; nlinarith only [h1, abs_nonneg v_cand.1]
      nlinarith only [hvc_unit, hsq, hvc2_pos]
    -- Show `ur.2 > 1/2` and `|ur.1| ≤ 1/20`, so `u_cand = ur / ‖ur‖` has `u_cand = (-sin φ_cand, cos φ_cand)` with `|φ_cand| ≤ 1/10`!
    obtain ⟨r_b, v_b, _, hr_blo, _, _, _, _, _⟩ := htr_top (0, 1) (by norm_num)
    -- Bound `m11, m22, m12` from `hnd_top` via 4 lines:
    have hm_bds : (1 / 2 : T.carrier) ≤ m11 ∧ m11 ≤ 2 ∧ (1 / 2 : T.carrier) ≤ m22 ∧ m22 ≤ 2 ∧ |m12| ≤ 1 / 50 := by
      have hsB_tiny : sB ≤ (1 / 10 ^ 6 : T.carrier) := by
        have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 10 ^ 6) (by norm_num)
        rw [abs_of_nonneg hsB0, map_div₀, map_one, map_pow, map_ofNat] at h; exact h.le
      have hsup2 : ∀ q : T.carrier × T.carrier, q.1 ^ 2 + q.2 ^ 2 = 1 → 1 - sB ≤ e_top.halfWidth q ∧ e_top.halfWidth q ≤ 1 := fun q hq => by
        obtain ⟨α1, hc1, hs1⟩ := exists_cosU_sinU T q hq
        obtain ⟨α2, hc2, hs2⟩ := exists_cosU_sinU T (-q.1, -q.2) (by linarith)
        have hl1 := (abs_le.mp (hnd_top α1)).1; have hl2 := (abs_le.mp (hnd_top α2)).1
        have he1 : e_top.supportFn q = e_top.supportTheta α1 := by rw [supportTheta, hc1, hs1]
        have he2 : e_top.supportFn (-q.1, -q.2) = e_top.supportTheta α2 := by rw [supportTheta, hc2, hs2]
        have hh1 := (subset_iff_supportFn_le T e_top (unitDisk T)).mp (by rwa [unitDisk_toSet]) q
        have hh2 := (subset_iff_supportFn_le T e_top (unitDisk T)).mp (by rwa [unitDisk_toSet]) (-q.1, -q.2)
        have hu1 : (unitDisk T).supportFn q = 1 := unitDisk_supportFn_of_unit hq
        have hu2 : (unitDisk T).supportFn (-q.1, -q.2) = 1 := unitDisk_supportFn_of_unit (v := (-q.1, -q.2)) (by linarith)
        have hsum : e_top.supportFn q + e_top.supportFn (-q.1, -q.2) = 2 * e_top.halfWidth q := by
          have hqn : e_top.quadForm (-q.1, -q.2) = e_top.quadForm q := by simp [quadForm]
          simp only [supportFn, halfWidth, hqn]; ring
        constructor <;> linarith
      have h10 := hsup2 (1, 0) (by norm_num); have h01 := hsup2 (0, 1) (by norm_num)
      have hs11 : (1 - sB) ^ 2 ≤ e_top.s11 ∧ e_top.s11 ≤ 1 := by
        have hsq : e_top.s11 = (e_top.halfWidth (1, 0)) ^ 2 := by rw [e_top.halfWidth_sq]; simp [quadForm]
        constructor <;> nlinarith only [hsq, h10.1, h10.2, hsB0, hsB_tiny]
      have hs22 : (1 - sB) ^ 2 ≤ e_top.s22 ∧ e_top.s22 ≤ 1 := by
        have hsq : e_top.s22 = (e_top.halfWidth (0, 1)) ^ 2 := by rw [e_top.halfWidth_sq]; simp [quadForm]
        constructor <;> nlinarith only [hsq, h01.1, h01.2, hsB0, hsB_tiny]
      set s2 := sqrtU T (1 / 2 : T.carrier)
      have hs2_sq : s2 ^ 2 = (1 / 2 : T.carrier) := sqrtU_sq T (by norm_num)
      have hp := hsup2 (s2, s2) (by nlinarith only [hs2_sq]); have hm := hsup2 (s2, -s2) (by nlinarith only [hs2_sq])
      have hs12 : |e_top.s12| ≤ 2 * sB := by
        have hqp : e_top.quadForm (s2, s2) = (e_top.s11 + e_top.s22) / 2 + e_top.s12 := by
          simp only [quadForm]; rw [show 2 * e_top.s12 * s2 * s2 = 2 * e_top.s12 * s2 ^ 2 by ring, hs2_sq]; ring
        have hqm : e_top.quadForm (s2, -s2) = (e_top.s11 + e_top.s22) / 2 - e_top.s12 := by
          simp only [quadForm]; rw [show 2 * e_top.s12 * s2 * -s2 = -(2 * e_top.s12 * s2 ^ 2) by ring, show (-s2) ^ 2 = s2 ^ 2 by ring, hs2_sq]; ring
        rw [abs_le]; constructor <;> nlinarith only [hqp, hqm, show e_top.quadForm (s2, s2) ≤ 1 by rw [← e_top.halfWidth_sq]; nlinarith only [hp.1, hp.2, hsB0, hsB_tiny],
          show e_top.quadForm (s2, -s2) ≤ 1 by rw [← e_top.halfWidth_sq]; nlinarith only [hm.1, hm.2, hsB0, hsB_tiny], hs11.1, hs22.1, hsB0, hsB_tiny]
      have hdet : 1 - 5 * sB ≤ e_top.det ∧ e_top.det ≤ 1 := by
        have h12_sq : e_top.s12 ^ 2 ≤ 4 * sB ^ 2 := by rw [← sq_abs]; nlinarith only [hs12, abs_nonneg e_top.s12, hsB0]
        unfold ShapeEllipseU.det; constructor <;> nlinarith only [hs11.1, hs11.2, hs22.1, hs22.2, h12_sq, hsB0, hsB_tiny]
      have hdet_pos : 0 < e_top.det := e_top.hdet
      have hm11_sq : m11 ^ 2 = e_top.s22 / e_top.det := sqrtU_sq T (div_pos e_top.s22_pos hdet_pos).le
      have hm11_lo : 1 / 2 ≤ m11 := by
        have : 1 / 4 ≤ m11 ^ 2 := by rw [hm11_sq, le_div_iff₀ hdet_pos]; nlinarith only [hs22.1, hdet.2, hsB0, hsB_tiny]
        nlinarith only [this, hm11_pos]
      have hm11_hi : m11 ≤ 2 := by
        have : m11 ^ 2 ≤ 4 := by rw [hm11_sq, div_le_iff₀ hdet_pos]; nlinarith only [hs22.2, hdet.1, hsB0, hsB_tiny]
        nlinarith only [this, hm11_pos]
      have hs22_sq : (sqrtU T e_top.s22) ^ 2 = e_top.s22 := sqrtU_sq T e_top.s22_pos.le
      have hs22_pos : 0 < sqrtU T e_top.s22 := sqrtU_pos T e_top.s22_pos
      have hs22_bd : 1 / 2 ≤ sqrtU T e_top.s22 ∧ sqrtU T e_top.s22 ≤ 1 := ⟨by nlinarith only [hs22_sq, hs22.1, hs22_pos, hsB0, hsB_tiny], by nlinarith only [hs22_sq, hs22.2, hs22_pos]⟩
      have hm22_lo : 1 / 2 ≤ m22 := by dsimp only [m22]; rw [le_div_iff₀ hs22_pos]; linarith only [hs22_bd.2]
      have hm22_hi : m22 ≤ 2 := by dsimp only [m22]; rw [div_le_iff₀ hs22_pos]; linarith only [hs22_bd.1]
      have hm12_hi : |m12| ≤ 1 / 50 := by
        have hsp := sqrtU_pos T (mul_pos e_top.s22_pos hdet_pos)
        have hsq' := sqrtU_sq T (mul_pos e_top.s22_pos hdet_pos).le
        have hge' : 1 / 2 ≤ sqrtU T (e_top.s22 * e_top.det) := by nlinarith only [hsq', hs22.1, hdet.1, hsp, hsB0, hsB_tiny]
        dsimp only [m12]; rw [abs_div, abs_neg, abs_of_pos hsp, div_le_iff₀ hsp]; nlinarith only [hs12, hge', hsB0, hsB_tiny]
      exact ⟨hm11_lo, hm11_hi, hm22_lo, hm22_hi, hm12_hi⟩
    set r_u := sqrtU T (ur.1 ^ 2 + ur.2 ^ 2)
    have hvc1_small : |v_cand.1| ≤ (1 / 100 : T.carrier) := by
      have h := (isInfinitesimal_iff_lt.mp hvc1_inf) (1 / 100) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; exact h.le
    have hur2_ge : (1 / 3 : T.carrier) ≤ ur.2 := by
      dsimp only [ur]
      have h1 : |m12 * v_cand.1| ≤ 1 / 5000 := by
        rw [abs_mul]; exact le_trans (mul_le_mul hm_bds.2.2.2.2 hvc1_small (abs_nonneg _) (by norm_num)) (by norm_num)
      nlinarith only [(abs_le.mp h1).1, hm_bds.2.2.1, hvc2_ge]
    have hur1_le : |ur.1| ≤ (1 / 50 : T.carrier) := by
      dsimp only [ur]; rw [abs_mul, abs_of_pos hm11_pos]; nlinarith only [hm_bds.2.1, hvc1_small, abs_nonneg v_cand.1]
    have hru_pos : 0 < r_u := sqrtU_pos T (by nlinarith only [hur2_ge, sq_nonneg ur.1])
    have hru_ge : (1 / 3 : T.carrier) ≤ r_u := by
      have hsq := sqrtU_sq T (by positivity : (0 : T.carrier) ≤ ur.1 ^ 2 + ur.2 ^ 2)
      nlinarith only [hsq, hur2_ge, sq_nonneg ur.1, hru_pos]
    set u_cand : T.carrier × T.carrier := (ur.1 / r_u, ur.2 / r_u)
    have huc_unit : u_cand.1 ^ 2 + u_cand.2 ^ 2 = 1 := by
      have hsq := sqrtU_sq T (by positivity : (0 : T.carrier) ≤ ur.1 ^ 2 + ur.2 ^ 2)
      dsimp only [u_cand]; rw [div_pow, div_pow, ← add_div, ← hsq, div_self (pow_ne_zero 2 hru_pos.ne')]
    have huc_2_pos : (1 / 2 : T.carrier) < u_cand.2 := by
      have hsq := sqrtU_sq T (by positivity : (0 : T.carrier) ≤ ur.1 ^ 2 + ur.2 ^ 2)
      have hru_le : r_u ≤ 3 / 2 * ur.2 := by nlinarith only [hsq, hur2_ge, hur1_le, abs_nonneg ur.1, hru_pos, sq_abs ur.1]
      dsimp only [u_cand]; rw [lt_div_iff₀ hru_pos]; linarith only [hru_le, hur2_ge]
    obtain ⟨φ_c, hφc_lo, hφc_hi, hφc_c, hφc_s⟩ := exists_cosU_sinU_Icc T (u_cand.2, -u_cand.1) (by nlinarith only [huc_unit])
    have hφc_bd : |φ_c| ≤ 2 :=
      abs_le_two_of_Icc_cosU_pos T φ_c hφc_lo hφc_hi (by linarith only [hφc_c, huc_2_pos])
    have hφc_le10' : |φ_c| ≤ (1 / 10 : T.carrier) := by
      have hvc1_tiny : |v_cand.1| ≤ (1 / 1000 : T.carrier) := by
        have h := (isInfinitesimal_iff_lt.mp hvc1_inf) (1 / 1000) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; exact h.le
      have hur1_t : |ur.1| ≤ (1 / 500 : T.carrier) := by dsimp only [ur]; rw [abs_mul, abs_of_pos hm11_pos]; nlinarith only [hm_bds.2.1, hvc1_tiny, abs_nonneg v_cand.1]
      have huc1_t : |u_cand.1| ≤ (3 / 500 : T.carrier) := by dsimp only [u_cand]; rw [abs_div, abs_of_pos hru_pos, div_le_iff₀ hru_pos]; nlinarith only [hur1_t, hru_ge]
      have h1 := (abs_sub_sinU_of_cosU_gt_half T φ_c hφc_bd (by linarith only [hφc_c, huc_2_pos])).1
      rw [hφc_s, abs_neg] at h1; linarith only [h1, huc1_t]
    have hdiff_cand : npDiff e₁ e₂ φ_c = (1 / r_u) * (n₂.supportFn v_cand - n₁.supportFn v_cand) := by
      have hnp_eq : npDiff e₁ e₂ φ_c = e₂.supportFn u_cand - e₁.supportFn u_cand := by
        unfold npDiff supportTheta
        rw [cosU_pi_div_two_add, sinU_pi_div_two_add, hφc_c, hφc_s, neg_neg]
      rw [hnp_eq]
      have hnn_sf : ∀ e : ShapeEllipseU T,
          (e_top.northNorm e).supportFn v_cand =
            (-(m11 * e_top.cx + m12 * e_top.cy)) * v_cand.1 + (-(m22 * e_top.cy)) * v_cand.2 + r_u * e.supportFn u_cand := fun e => by
        dsimp only [northNorm]; rw [e.affineMap_supportFn]; congr 1
        have hmt : (m11 * v_cand.1 + 0 * v_cand.2, m12 * v_cand.1 + m22 * v_cand.2) = (r_u * u_cand.1, r_u * u_cand.2) := by
          ext <;> dsimp only [u_cand, ur] <;> field_simp [hru_pos.ne'] <;> ring
        rw [hmt]; simp only [supportFn, halfWidth, quadForm]
        have hq : e.s11 * (r_u * u_cand.1) ^ 2 + 2 * e.s12 * (r_u * u_cand.1) * (r_u * u_cand.2) + e.s22 * (r_u * u_cand.2) ^ 2 =
            r_u ^ 2 * (e.s11 * u_cand.1 ^ 2 + 2 * e.s12 * u_cand.1 * u_cand.2 + e.s22 * u_cand.2 ^ 2) := by ring
        have hq_nn : 0 ≤ e.s11 * u_cand.1 ^ 2 + 2 * e.s12 * u_cand.1 * u_cand.2 + e.s22 * u_cand.2 ^ 2 := e.quadForm_nonneg T u_cand
        have hsq_r : sqrtU T (r_u ^ 2 * (e.s11 * u_cand.1 ^ 2 + 2 * e.s12 * u_cand.1 * u_cand.2 + e.s22 * u_cand.2 ^ 2)) =
            r_u * sqrtU T (e.s11 * u_cand.1 ^ 2 + 2 * e.s12 * u_cand.1 * u_cand.2 + e.s22 * u_cand.2 ^ 2) := by
          have hsq1 := sqrtU_sq T (mul_nonneg (sq_nonneg r_u) hq_nn)
          have hsq2 := sqrtU_sq T hq_nn
          have hmul : (r_u * sqrtU T (e.s11 * u_cand.1 ^ 2 + 2 * e.s12 * u_cand.1 * u_cand.2 + e.s22 * u_cand.2 ^ 2)) ^ 2 =
              r_u ^ 2 * (e.s11 * u_cand.1 ^ 2 + 2 * e.s12 * u_cand.1 * u_cand.2 + e.s22 * u_cand.2 ^ 2) := by rw [mul_pow, hsq2]
          nlinarith only [hsq1, hmul, sqrtU_nonneg T (r_u ^ 2 * (e.s11 * u_cand.1 ^ 2 + 2 * e.s12 * u_cand.1 * u_cand.2 + e.s22 * u_cand.2 ^ 2)),
            mul_nonneg hru_pos.le (sqrtU_nonneg T (e.s11 * u_cand.1 ^ 2 + 2 * e.s12 * u_cand.1 * u_cand.2 + e.s22 * u_cand.2 ^ 2))]
        rw [hq, hsq_r]; ring
      have hs1 := hnn_sf e₁; have hs2 := hnn_sf e₂
      have hsub : n₂.supportFn v_cand - n₁.supportFn v_cand = r_u * (e₂.supportFn u_cand - e₁.supportFn u_cand) := by
        dsimp only [n₁, n₂]; linarith only [hs1, hs2]
      rw [hsub]; field_simp [hru_pos.ne']
    have htest_le : npDiff e₁ e₂ φ_test ≤ ofReal T (24 * (1 + w0 ^ 2) ^ 2) * rG ^ 2 * (t₂.supportFn u0 - t₁.supportFn u0) := by
      have h1 := hφ_min φ_c hφc_le10'
      rw [hdiff_cand] at h1
      have hprod_ge : ofReal T (1 / (8 * (1 + w0 ^ 2) ^ 2)) * (rG ^ 2)⁻¹ ≤ norm_p * (α + β * p1'_2) := by
        have hm := mul_le_mul hnorm_p_ge hab_p_ge (mul_nonneg (by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)) (inv_pos.mpr hrG_pos).le) hnorm_p_pos.le
        have heq : ofReal T (1 / (2 * (1 + w0 ^ 2))) * rG⁻¹ * (ofReal T (1 / (4 * (1 + w0 ^ 2))) * rG⁻¹) =
            ofReal T (1 / (8 * (1 + w0 ^ 2) ^ 2)) * (rG ^ 2)⁻¹ := by
          rw [show ofReal T (1 / (2 * (1 + w0 ^ 2))) * rG⁻¹ * (ofReal T (1 / (4 * (1 + w0 ^ 2))) * rG⁻¹) =
              (ofReal T (1 / (2 * (1 + w0 ^ 2))) * ofReal T (1 / (4 * (1 + w0 ^ 2)))) * (rG⁻¹ ^ 2) by ring,
            ← map_mul, ← inv_pow]
          congr 1; congr 1; field_simp [(show (1 : ℝ) + w0 ^ 2 ≠ 0 by positivity)]; try ring
        linarith only [hm, heq]
      have htu0_nn : 0 ≤ t₂.supportFn u0 - t₁.supportFn u0 := by linarith [(subset_iff_supportFn_le T t₁ t₂).mp ht12 u0]
      have hdiv_le : (t₂.supportFn u0 - t₁.supportFn u0) / (norm_p * (α + β * p1'_2)) ≤
          ofReal T (8 * (1 + w0 ^ 2) ^ 2) * rG ^ 2 * (t₂.supportFn u0 - t₁.supportFn u0) := by
        rw [div_le_iff₀ (mul_pos hnorm_p_pos hab_p_pos)]
        have hprod_1 : ofReal T (8 * (1 + w0 ^ 2) ^ 2) * rG ^ 2 * (ofReal T (1 / (8 * (1 + w0 ^ 2) ^ 2)) * (rG ^ 2)⁻¹) = 1 := by
          have hc : ofReal T (8 * (1 + w0 ^ 2) ^ 2) * ofReal T (1 / (8 * (1 + w0 ^ 2) ^ 2)) = 1 := by
            rw [← map_mul, show (8 * (1 + w0 ^ 2) ^ 2) * (1 / (8 * (1 + w0 ^ 2) ^ 2)) = 1 by field_simp [(show (1 : ℝ) + w0 ^ 2 ≠ 0 by positivity)], map_one]
          calc ofReal T (8 * (1 + w0 ^ 2) ^ 2) * rG ^ 2 * (ofReal T (1 / (8 * (1 + w0 ^ 2) ^ 2)) * (rG ^ 2)⁻¹)
              = (ofReal T (8 * (1 + w0 ^ 2) ^ 2) * ofReal T (1 / (8 * (1 + w0 ^ 2) ^ 2))) * (rG ^ 2 * (rG ^ 2)⁻¹) := by ring
            _ = 1 * 1 := by rw [hc, mul_inv_cancel₀ (pow_pos hrG_pos 2).ne']
            _ = 1 := one_mul 1
        have h8_pos : (0 : T.carrier) < ofReal T (8 * (1 + w0 ^ 2) ^ 2) := by
          rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
        have hm := mul_le_mul_of_nonneg_left hprod_ge (mul_nonneg (mul_nonneg h8_pos.le (sq_nonneg rG)) htu0_nn)
        rw [show ofReal T (8 * (1 + w0 ^ 2) ^ 2) * rG ^ 2 * (t₂.supportFn u0 - t₁.supportFn u0) *
          (ofReal T (1 / (8 * (1 + w0 ^ 2) ^ 2)) * (rG ^ 2)⁻¹) =
          (ofReal T (8 * (1 + w0 ^ 2) ^ 2) * rG ^ 2 * (ofReal T (1 / (8 * (1 + w0 ^ 2) ^ 2)) * (rG ^ 2)⁻¹)) * (t₂.supportFn u0 - t₁.supportFn u0) by ring,
          hprod_1, one_mul] at hm
        exact hm
      have hru_inv : 1 / r_u ≤ 3 := by rw [div_le_iff₀ hru_pos]; linarith only [hru_ge]
      have hn_nn : 0 ≤ n₂.supportFn v_cand - n₁.supportFn v_cand := by linarith [(subset_iff_supportFn_le T n₁ n₂).mp hn12 v_cand]
      have hstep : (1 / r_u) * (n₂.supportFn v_cand - n₁.supportFn v_cand) ≤
          3 * (ofReal T (8 * (1 + w0 ^ 2) ^ 2) * rG ^ 2 * (t₂.supportFn u0 - t₁.supportFn u0)) :=
        mul_le_mul hru_inv (le_trans hpull_le hdiv_le) hn_nn (by norm_num)
      have h24 : 3 * ofReal T (8 * (1 + w0 ^ 2) ^ 2) = ofReal T (24 * (1 + w0 ^ 2) ^ 2) := by
        rw [← map_ofNat (ofReal T) 3, ← map_mul]; congr 1; ring
      rw [show 3 * (ofReal T (8 * (1 + w0 ^ 2) ^ 2) * rG ^ 2 * (t₂.supportFn u0 - t₁.supportFn u0)) =
        (3 * ofReal T (8 * (1 + w0 ^ 2) ^ 2)) * rG ^ 2 * (t₂.supportFn u0 - t₁.supportFn u0) by ring, h24] at hstep
      linarith only [h1, hstep]
    rw [isLittleO_pos_iff hnn_test (mul_pos (sq_pos_of_pos hrG_pos) hΛ_pos)]
    intro C hC
    have htu0_nn : 0 ≤ t₂.supportFn u0 - t₁.supportFn u0 := by linarith [(subset_iff_supportFn_le T t₁ t₂).mp ht12 u0]
    have h := (isLittleO_pos_iff htu0_nn hΛ_pos).mp hf_u0_o (C * (24 * (1 + w0 ^ 2) ^ 2)) (mul_pos hC (by positivity))
    rw [map_mul] at h
    have hm := mul_le_mul_of_nonneg_left htest_le (show 0 ≤ ofReal T C by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hC.le)
    have hm2 := mul_le_mul_of_nonneg_right h (sq_nonneg rG)
    linarith only [hm, hm2,
      show ofReal T C * (ofReal T (24 * (1 + w0 ^ 2) ^ 2) * rG ^ 2 * (t₂.supportFn u0 - t₁.supportFn u0)) =
        ofReal T C * ofReal T (24 * (1 + w0 ^ 2) ^ 2) * (t₂.supportFn u0 - t₁.supportFn u0) * rG ^ 2 by ring,
      show Λd * rG ^ 2 = rG ^ 2 * Λd by ring]
  -- Step 3: Push `u_test := (-sin φ_test, cos φ_test)` through `htr_top` and `supportDiff_boost_bounds_ultra.1`!
  set u_test : T.carrier × T.carrier := (-sinU T φ_test, cosU T φ_test)
  have hut_unit : u_test.1 ^ 2 + u_test.2 ^ 2 = 1 := by
    dsimp only [u_test]; rw [neg_sq]; exact sinU_sq_add_cosU_sq T φ_test
  have hnp_test_eq : npDiff e₁ e₂ φ_test = e₂.supportFn u_test - e₁.supportFn u_test := by
    unfold npDiff supportTheta; rw [cosU_pi_div_two_add, sinU_pi_div_two_add]
  obtain ⟨r_t, v_t, hvt_unit, hr_tlo, _, hvt1, hvt2, ⟨lam, _, _, hlam_inf, hv1_lam⟩, htr_t⟩ :=
    htr_top u_test hut_unit
  have hpush_t := (supportDiff_boost_bounds_ultra T n₁ n₂ rG hrG_pos hrG_lt1 hn12 hn2_B).1 v_t hvt_unit
  dsimp only at hpush_t
  obtain ⟨p1_2, hp1_lo', hp1_hi', hnorm_t_pos, hab_t_pos, hpush_le⟩ := hpush_t
  set n2_t : T.carrier × T.carrier := (v_t.1, α * v_t.2 - β * n₂.supportFn v_t)
  set norm_t := sqrtU T (n2_t.1 ^ 2 + n2_t.2 ^ 2)
  set u'_t : T.carrier × T.carrier := (n2_t.1 / norm_t, n2_t.2 / norm_t)
  have hu't_unit : u'_t.1 ^ 2 + u'_t.2 ^ 2 = 1 := by
    have hsq := sqrtU_sq T (by positivity : (0 : T.carrier) ≤ n2_t.1 ^ 2 + n2_t.2 ^ 2)
    dsimp only [u'_t]; rw [div_pow, div_pow, ← add_div, ← hsq, div_self (pow_ne_zero 2 hnorm_t_pos.ne')]
  have hab_t_ge : rG ≤ α - β * p1_2 := by
    have hid : α - β * p1_2 = (rG⁻¹ / 2) * (1 - p1_2) + (rG / 2) * (1 + p1_2) := by dsimp only [α, β]; ring
    rw [hid]; nlinarith only [hp1_lo', hp1_hi', hrG_lt_inv, hrG_pos]
  -- Lower bound `norm_t ≥ (1 / 4) * rG` (both when `v_t.2 ≤ 1 / 2` and when `v_t.2 > 1 / 2`)!
  have hnorm_t_ge : (1 / 4 : T.carrier) * rG ≤ norm_t := by
    by_cases hv2 : v_t.2 ≤ 1 / 2
    · -- `n₂.supportFn v_t ≥ 3 / 4`, so `n2_t.2 ≤ -(1 / 16) * rG⁻¹`!
      obtain ⟨αt, hct, hst⟩ := exists_cosU_sinU T v_t hvt_unit
      have hn2_ge : (3 / 4 : T.carrier) ≤ n₂.supportFn v_t := by
        have h1 := (abs_le.mp (hnd_n2 αt)).1
        have heq : n₂.supportFn v_t = n₂.supportTheta αt := by rw [supportTheta, hct, hst]
        have hs := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 1000) (by norm_num); rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at hs
        linarith only [h1, heq, hs]
      have hn2t_le : n2_t.2 ≤ -(1 / 16 : T.carrier) * rG⁻¹ := by
        have hid : n2_t.2 = (rG⁻¹ / 2) * (v_t.2 - n₂.supportFn v_t) + (rG / 2) * (v_t.2 + n₂.supportFn v_t) := by
          dsimp only [n2_t, α, β]; ring
        have hdiff_le : v_t.2 - n₂.supportFn v_t ≤ -(1 / 4 : T.carrier) := by linarith only [hv2, hn2_ge]
        have hsum_le : v_t.2 + n₂.supportFn v_t ≤ 2 := by
          have hle1 := (subset_iff_supportFn_le T n₂ (unitDisk T)).mp (by rwa [unitDisk_toSet]) v_t
          have hu1 : (unitDisk T).supportFn v_t = 1 := unitDisk_supportFn_of_unit hvt_unit
          linarith only [hv2, hle1, hu1]
        have hrG_sq : rG ≤ (1 / 16 : T.carrier) * rG⁻¹ := by
          have h := (isInfinitesimal_iff_lt.mp hrG_inf) (1 / 4) (by norm_num); rw [abs_of_pos hrG_pos, map_div₀, map_one, map_ofNat] at h
          rw [le_mul_inv_iff₀ hrG_pos]; nlinarith only [h, hrG_pos]
        have hrGinv_pos : 0 < rG⁻¹ := inv_pos.mpr hrG_pos
        rw [hid]; nlinarith only [hdiff_le, hsum_le, hrG_sq, hrG_pos, hrGinv_pos]
      have hsq := sqrtU_sq T (by positivity : (0 : T.carrier) ≤ n2_t.1 ^ 2 + n2_t.2 ^ 2)
      have h1 : ((1 / 16 : T.carrier) * rG⁻¹) ^ 2 ≤ n2_t.2 ^ 2 := by
        have hrGinv_pos : 0 < rG⁻¹ := inv_pos.mpr hrG_pos; nlinarith only [hn2t_le, hrGinv_pos]
      have h2 : (1 / 4 : T.carrier) * rG ≤ (1 / 16 : T.carrier) * rG⁻¹ := by
        have h := (isInfinitesimal_iff_lt.mp hrG_inf) (1 / 4) (by norm_num); rw [abs_of_pos hrG_pos, map_div₀, map_one, map_ofNat] at h
        rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ hrG_pos]; nlinarith only [h, hrG_pos]
      nlinarith only [hsq, h1, h2, sq_nonneg n2_t.1, hnorm_t_pos, hrG_pos]
    · push Not at hv2
      set w := v_t.1 / (1 + v_t.2)
      have h1p_pos : 0 < 1 + v_t.2 := by linarith only [hv2]
      have hvt_ne : v_t ≠ (0, -1) := fun h => by rw [h] at h1p_pos; norm_num at h1p_pos
      have hv_eq : v_t = uStereoU T w := (uStereoU_eq_of_ne_south hvt_unit hvt_ne).2.symm
      have hw_le1 : |w| ≤ 1 := by
        have hw2 : w ^ 2 = (1 - v_t.2) / (1 + v_t.2) := by
          dsimp only [w]; rw [div_pow]; field_simp [h1p_pos.ne']; nlinarith only [hvt_unit]
        have hle1 : w ^ 2 ≤ 1 := by rw [hw2, div_le_iff₀ h1p_pos]; linarith only [hv2]
        rw [← sq_abs] at hle1; nlinarith only [hle1, abs_nonneg w]
      have hgap := hgap_e2 w hw_le1
      rw [← hv_eq] at hgap
      have h1m_nn : 0 ≤ 1 - n₂.supportFn v_t := by
        have hle1 := (subset_iff_supportFn_le T n₂ (unitDisk T)).mp (by rwa [unitDisk_toSet]) v_t
        have hu1 : (unitDisk T).supportFn v_t = 1 := unitDisk_supportFn_of_unit hvt_unit
        linarith only [hle1, hu1]
      -- `n2_t.1 = 2 w / (1+w²)` and `n2_t.2 = (rG - rG⁻¹ w²) / (1+w²) + β (1 - n₂.supportFn v_t)`!
      set err := β * (1 - n₂.supportFn v_t)
      have herr_bd : |err| ≤ (1 / 100 : T.carrier) * ((rG + rG⁻¹ * w ^ 2) / (1 + w ^ 2)) := by
        have hβ_le : β ≤ rG⁻¹ := by dsimp only [β]; linarith only [hrG_pos, inv_pos.mpr hrG_pos]
        have herr_nn : 0 ≤ err := mul_nonneg hβ_pos.le h1m_nn
        rw [abs_of_nonneg herr_nn]
        have ha4_tiny : a4G ≤ (1 / 200 : T.carrier) := by
          have h := (isInfinitesimal_iff_lt.mp ha4G_inf) (1 / 200) (by norm_num); rw [abs_of_nonneg ha4G0, map_div₀, map_one, map_ofNat] at h; exact h.le
        have h1 : err ≤ rG⁻¹ * (a4G * (rG ^ 4 + w ^ 4)) :=
          le_trans (mul_le_mul_of_nonneg_left hgap hβ_pos.le) (mul_le_mul_of_nonneg_right hβ_le (mul_nonneg ha4G0 (by positivity)))
        have h2 : rG⁻¹ * (rG ^ 4 + w ^ 4) ≤ rG + rG⁻¹ * w ^ 2 := by
          have hr3 : rG ^ 3 ≤ rG := by
            have hsq : rG ^ 2 ≤ 1 := by nlinarith only [hrG_pos, hrG_lt1]
            nlinarith only [hsq, hrG_pos]
          have hw4 : w ^ 4 ≤ w ^ 2 := by
            have hsq : w ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [hw_le1, abs_nonneg w]
            nlinarith only [hsq, sq_nonneg w]
          have heq : rG⁻¹ * (rG ^ 4 + w ^ 4) = rG ^ 3 + rG⁻¹ * w ^ 4 := by field_simp [hrG_pos.ne']; try ring
          rw [heq]; have : rG⁻¹ * w ^ 4 ≤ rG⁻¹ * w ^ 2 := mul_le_mul_of_nonneg_left hw4 (inv_pos.mpr hrG_pos).le
          linarith only [hr3, this]
        have hden : 1 + w ^ 2 ≤ 2 := by
          have hsq : w ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [hw_le1, abs_nonneg w]
          linarith only [hsq]
        have h3 : (1 / 200 : T.carrier) * (rG + rG⁻¹ * w ^ 2) ≤ (1 / 100 : T.carrier) * ((rG + rG⁻¹ * w ^ 2) / (1 + w ^ 2)) := by
          rw [mul_div_assoc', le_div_iff₀ (by positivity)]
          have hpos : 0 ≤ rG + rG⁻¹ * w ^ 2 := by positivity
          nlinarith only [hden, hpos]
        have h4 : rG⁻¹ * (a4G * (rG ^ 4 + w ^ 4)) = a4G * (rG⁻¹ * (rG ^ 4 + w ^ 4)) := by ring
        have h5 := mul_le_mul ha4_tiny h2 (by positivity) (by norm_num)
        linarith only [h1, h4, h5, h3]
      have hbase_sq : (2 * w / (1 + w ^ 2)) ^ 2 + ((rG - rG⁻¹ * w ^ 2) / (1 + w ^ 2)) ^ 2 =
          ((rG + rG⁻¹ * w ^ 2) / (1 + w ^ 2)) ^ 2 := by
        have hpos : (0 : T.carrier) < 1 + w ^ 2 := by positivity
        field_simp [hpos.ne', hrG_pos.ne']; ring
      have hn2_1 : n2_t.1 = 2 * w / (1 + w ^ 2) := by dsimp only [n2_t]; rw [hv_eq]; rfl
      have hn2_2 : n2_t.2 = (rG - rG⁻¹ * w ^ 2) / (1 + w ^ 2) + err := by
        dsimp only [n2_t, err, α, β]; rw [hv_eq]; unfold uStereoU
        have hpos : (0 : T.carrier) < 1 + w ^ 2 := by positivity
        field_simp [hpos.ne', hrG_pos.ne']; ring
      set B := (rG + rG⁻¹ * w ^ 2) / (1 + w ^ 2)
      have hB_pos : 0 < B := div_pos (by positivity) (by positivity)
      have hsq_ge : (1 / 2 * B) ^ 2 ≤ n2_t.1 ^ 2 + n2_t.2 ^ 2 := by
        rw [hn2_1, hn2_2]
        have h1 : |(rG - rG⁻¹ * w ^ 2) / (1 + w ^ 2)| ≤ B := by
          dsimp only [B]; rw [abs_div, abs_of_pos (by positivity : (0 : T.carrier) < 1 + w ^ 2), div_le_div_iff_of_pos_right (by positivity)]
          rw [abs_le]; constructor <;> nlinarith only [hrG_pos, inv_pos.mpr hrG_pos, sq_nonneg w]
        have hcross : |2 * ((rG - rG⁻¹ * w ^ 2) / (1 + w ^ 2)) * err| ≤ (1 / 50 : T.carrier) * B ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2)]
          have hm := mul_le_mul h1 herr_bd (abs_nonneg err) hB_pos.le
          nlinarith only [hm, sq_nonneg B]
        have hexp : (2 * w / (1 + w ^ 2)) ^ 2 + ((rG - rG⁻¹ * w ^ 2) / (1 + w ^ 2) + err) ^ 2 =
            B ^ 2 + 2 * ((rG - rG⁻¹ * w ^ 2) / (1 + w ^ 2)) * err + err ^ 2 := by
          linear_combination hbase_sq
        rw [hexp]; nlinarith only [(abs_le.mp hcross).1, sq_nonneg err, sq_nonneg B]
      have hB_ge : (1 / 2 : T.carrier) * rG ≤ B := by
        dsimp only [B]; rw [le_div_iff₀ (by positivity)]
        have hden : 1 + w ^ 2 ≤ 2 := by
          have hsq : w ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [hw_le1, abs_nonneg w]
          linarith only [hsq]
        nlinarith only [hden, hrG_pos, mul_nonneg (inv_pos.mpr hrG_pos).le (sq_nonneg w)]
      have hsq := sqrtU_sq T (by positivity : (0 : T.carrier) ≤ n2_t.1 ^ 2 + n2_t.2 ^ 2)
      nlinarith only [hsq, hsq_ge, hB_ge, hnorm_t_pos, hB_pos, hrG_pos]
  -- Deduce `t₂.supportFn u'_t - t₁.supportFn u'_t ≪ Λd`, hence `u'_t - u0` is infinitesimal!
  have hu't_close : IsInfinitesimal (u'_t.1 - u0.1) ∧ IsInfinitesimal (u'_t.2 - u0.2) := by
    have hft_o : IsLittleO (t₂.supportFn u'_t - t₁.supportFn u'_t) Λd := by
      have hft_nn : 0 ≤ t₂.supportFn u'_t - t₁.supportFn u'_t := sub_nonneg.mpr ((subset_iff_supportFn_le T t₁ t₂).mp ht12 u'_t)
      rw [isLittleO_pos_iff hft_nn hΛ_pos]; intro C hC
      have h1 := (isLittleO_pos_iff (sub_nonneg.mpr ((subset_iff_supportTheta_le T e₁ e₂).mp h12 (piU T / 2 + φ_test)))
        (mul_pos (sq_pos_of_pos hrG_pos) hΛ_pos)).mp hcand_o (8 * C) (by linarith only [hC])
      change ofReal T (8 * C) * npDiff e₁ e₂ φ_test ≤ rG ^ 2 * Λd at h1
      rw [hnp_test_eq, htr_t] at h1
      have hprod_ge : (1 / 4 : T.carrier) * rG ^ 2 ≤ norm_t * (α - β * p1_2) := by
        have hm := mul_le_mul hnorm_t_ge hab_t_ge hrG_pos.le hnorm_t_pos.le
        linarith only [hm, show (1 / 4 : T.carrier) * rG * rG = (1 / 4 : T.carrier) * rG ^ 2 by ring]
      have hle_t : (1 / 4 : T.carrier) * rG ^ 2 * (t₂.supportFn u'_t - t₁.supportFn u'_t) ≤ n₂.supportFn v_t - n₁.supportFn v_t :=
        le_trans (mul_le_mul_of_nonneg_right hprod_ge hft_nn) hpush_le
      have hn_nn : 0 ≤ n₂.supportFn v_t - n₁.supportFn v_t := sub_nonneg.mpr ((subset_iff_supportFn_le T n₁ n₂).mp hn12 v_t)
      have hr_le : (1 / 2 : T.carrier) * (n₂.supportFn v_t - n₁.supportFn v_t) ≤ r_t * (n₂.supportFn v_t - n₁.supportFn v_t) := by
        nlinarith only [hr_tlo, hn_nn]
      have hcomb : (1 / 8 : T.carrier) * rG ^ 2 * (t₂.supportFn u'_t - t₁.supportFn u'_t) ≤ r_t * (n₂.supportFn v_t - n₁.supportFn v_t) := by
        linarith only [hle_t, hr_le]
      have hC_posT : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
      rw [map_mul, map_ofNat] at h1
      have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : T.carrier) ≤ 8 * ofReal T C)
      have hstep : ofReal T C * (t₂.supportFn u'_t - t₁.supportFn u'_t) * rG ^ 2 ≤ Λd * rG ^ 2 := by
        linarith only [h1, hmul,
          show 8 * ofReal T C * ((1 / 8 : T.carrier) * rG ^ 2 * (t₂.supportFn u'_t - t₁.supportFn u'_t)) =
            ofReal T C * (t₂.supportFn u'_t - t₁.supportFn u'_t) * rG ^ 2 by ring,
          show rG ^ 2 * Λd = Λd * rG ^ 2 by ring]
      exact le_of_mul_le_mul_right hstep (sq_pos_of_pos hrG_pos)
    constructor <;> (rw [isInfinitesimal_iff_lt]; intro ε hε; obtain ⟨c, hc, hpin⟩ := hpin_t ε hε)
    · have hlt := isLittleO_lt_mul_of_pos hft_o (sub_nonneg.mpr ((subset_iff_supportFn_le T t₁ t₂).mp ht12 u'_t)) hΛ_pos hc
      exact (hpin u'_t hu't_unit hlt).1
    · have hlt := isLittleO_lt_mul_of_pos hft_o (sub_nonneg.mpr ((subset_iff_supportFn_le T t₁ t₂).mp ht12 u'_t)) hΛ_pos hc
      exact (hpin u'_t hu't_unit hlt).2
  -- Step 4: Invert `u'_t = u0 + o(1)` back to `v_t` (`v_t.2 > 1/2`, `w / rG = w0 + o(1)`) and then to `φ_test`!
  have hv2_gt : (1 / 2 : T.carrier) < v_t.2 := by
    by_contra hle; push Not at hle
    obtain ⟨αt, hct, hst⟩ := exists_cosU_sinU T v_t hvt_unit
    have hn2_ge : (3 / 4 : T.carrier) ≤ n₂.supportFn v_t := by
      have h1 := (abs_le.mp (hnd_n2 αt)).1
      have heq : n₂.supportFn v_t = n₂.supportTheta αt := by rw [supportTheta, hct, hst]
      have hs := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 1000) (by norm_num); rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at hs
      linarith only [h1, heq, hs]
    have hnorm_big : (1 / 16 : T.carrier) * rG⁻¹ ≤ norm_t := by
      have hid : n2_t.2 = (rG⁻¹ / 2) * (v_t.2 - n₂.supportFn v_t) + (rG / 2) * (v_t.2 + n₂.supportFn v_t) := by dsimp only [n2_t, α, β]; ring
      have hsum_le : v_t.2 + n₂.supportFn v_t ≤ 2 := by
        have hle1 := (subset_iff_supportFn_le T n₂ (unitDisk T)).mp (by rwa [unitDisk_toSet]) v_t
        have hu1 : (unitDisk T).supportFn v_t = 1 := unitDisk_supportFn_of_unit hvt_unit
        linarith only [hle, hle1, hu1]
      have hrG_sq : rG ≤ (1 / 16 : T.carrier) * rG⁻¹ := by
        have h := (isInfinitesimal_iff_lt.mp hrG_inf) (1 / 4) (by norm_num); rw [abs_of_pos hrG_pos, map_div₀, map_one, map_ofNat] at h
        rw [le_mul_inv_iff₀ hrG_pos]; nlinarith only [h, hrG_pos]
      have hn2t_le : n2_t.2 ≤ -(1 / 16 : T.carrier) * rG⁻¹ := by
        have hrGinv_pos : 0 < rG⁻¹ := inv_pos.mpr hrG_pos
        rw [hid]; nlinarith only [hle, hn2_ge, hsum_le, hrG_sq, hrG_pos, hrGinv_pos]
      have hsq := sqrtU_sq T (by positivity : (0 : T.carrier) ≤ n2_t.1 ^ 2 + n2_t.2 ^ 2)
      have hrGinv_pos : 0 < rG⁻¹ := inv_pos.mpr hrG_pos
      nlinarith only [hsq, hn2t_le, sq_nonneg n2_t.1, hnorm_t_pos, hrGinv_pos]
    have hu'1_tiny : |u'_t.1| ≤ 16 * rG := by
      dsimp only [u'_t]; rw [abs_div, abs_of_pos hnorm_t_pos, div_le_iff₀ hnorm_t_pos]
      have hv1_le : |n2_t.1| ≤ 1 := by dsimp only [n2_t]; rw [abs_le]; constructor <;> nlinarith only [hvt_unit, sq_nonneg v_t.2, sq_nonneg (v_t.1 + 1), sq_nonneg (v_t.1 - 1)]
      have hm := mul_le_mul_of_nonneg_left hnorm_big (by positivity : (0 : T.carrier) ≤ 16 * rG)
      have h1 : 16 * rG * ((1 / 16 : T.carrier) * rG⁻¹) = 1 := by field_simp [hrG_pos.ne']
      linarith only [hv1_le, hm, h1]
    have hu01_ne : (2 * w0 / (1 + w0 ^ 2)) ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hw0) (by positivity)
    have hlt1 := (isInfinitesimal_iff_lt.mp hu't_close.1) (|2 * w0 / (1 + w0 ^ 2)| / 2) (by positivity)
    have hlt2 := (isInfinitesimal_iff_lt.mp hrG_inf) (|2 * w0 / (1 + w0 ^ 2)| / 64) (by positivity)
    rw [abs_of_pos hrG_pos] at hlt2
    have hu01_eq : |u0.1| = ofReal T |2 * w0 / (1 + w0 ^ 2)| := by
      rw [ofReal_abs]; congr 1; dsimp only [u0, uStereoU]
      rw [map_div₀, map_mul, map_ofNat, map_add, map_one, map_pow]
    have htri := abs_sub_abs_le_abs_sub u0.1 u'_t.1; rw [abs_sub_comm, hu01_eq] at htri
    rw [map_div₀, map_ofNat] at hlt1 hlt2
    have hX_nn : (0 : T.carrier) ≤ ofReal T |2 * w0 / (1 + w0 ^ 2)| := by
      rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (abs_nonneg _)
    linarith only [htri, hlt1, hlt2, hu'1_tiny, hX_nn]
  -- Now `v_t.2 > 1 / 2`, write `w := v_t.1 / (1 + v_t.2)` (`|w| ≤ 1`, `v_t = uStereoU T w`) and prove `w / rG - w0` is infinitesimal!
  set w := v_t.1 / (1 + v_t.2)
  have h1p_pos : 0 < 1 + v_t.2 := by linarith only [hv2_gt]
  have hvt_ne : v_t ≠ (0, -1) := fun h => by rw [h] at h1p_pos; norm_num at h1p_pos
  have hvt_eq : v_t = uStereoU T w := (uStereoU_eq_of_ne_south hvt_unit hvt_ne).2.symm
  have hw_le1 : |w| ≤ 1 := by
    have hw2 : w ^ 2 = (1 - v_t.2) / (1 + v_t.2) := by dsimp only [w]; rw [div_pow]; field_simp [h1p_pos.ne']; nlinarith only [hvt_unit]
    have hle1 : w ^ 2 ≤ 1 := by rw [hw2, div_le_iff₀ h1p_pos]; linarith only [hv2_gt]
    rw [← sq_abs] at hle1; nlinarith only [hle1, abs_nonneg w]
  have hgap := hgap_e2 w hw_le1; rw [← hvt_eq] at hgap
  have h1m_nn : 0 ≤ 1 - n₂.supportFn v_t := by
    have hle1 := (subset_iff_supportFn_le T n₂ (unitDisk T)).mp (by rwa [unitDisk_toSet]) v_t
    have hu1 : (unitDisk T).supportFn v_t = 1 := unitDisk_supportFn_of_unit hvt_unit
    linarith only [hle1, hu1]
  set wt := w / rG
  -- Show `u'_t = uStereoU T wt + o(1)` (since `err / ((rG + rG⁻¹ w²)/(1+w²))` is infinitesimal!)
  have hu't_wt : IsInfinitesimal (u'_t.1 - (uStereoU T wt).1) ∧ IsInfinitesimal (u'_t.2 - (uStereoU T wt).2) := by
    set B := (rG + rG⁻¹ * w ^ 2) / (1 + w ^ 2)
    have hB_pos : 0 < B := div_pos (by positivity) (by positivity)
    set err := β * (1 - n₂.supportFn v_t)
    have herr_oB : IsLittleO err B := by
      have herr_nn : 0 ≤ err := mul_nonneg hβ_pos.le h1m_nn
      rw [isLittleO_pos_iff herr_nn hB_pos]; intro C hC
      have ha4_lt := (isInfinitesimal_iff_lt.mp ha4G_inf) (1 / (2 * C)) (by positivity)
      rw [abs_of_nonneg ha4G0] at ha4_lt
      have hβ_le : β ≤ rG⁻¹ := by dsimp only [β]; linarith only [hrG_pos, inv_pos.mpr hrG_pos]
      have h1 : err ≤ a4G * (rG⁻¹ * (rG ^ 4 + w ^ 4)) := by
        have := le_trans (mul_le_mul_of_nonneg_left hgap hβ_pos.le) (mul_le_mul_of_nonneg_right hβ_le (mul_nonneg ha4G0 (by positivity)))
        linarith only [this, show rG⁻¹ * (a4G * (rG ^ 4 + w ^ 4)) = a4G * (rG⁻¹ * (rG ^ 4 + w ^ 4)) by ring]
      have h2 : rG⁻¹ * (rG ^ 4 + w ^ 4) ≤ rG + rG⁻¹ * w ^ 2 := by
        have hr3 : rG ^ 3 ≤ rG := by
          have hsq : rG ^ 2 ≤ 1 := by nlinarith only [hrG_pos, hrG_lt1]
          nlinarith only [hsq, hrG_pos]
        have hw4 : w ^ 4 ≤ w ^ 2 := by
          have hsq : w ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [hw_le1, abs_nonneg w]
          nlinarith only [hsq, sq_nonneg w]
        have heq : rG⁻¹ * (rG ^ 4 + w ^ 4) = rG ^ 3 + rG⁻¹ * w ^ 4 := by field_simp [hrG_pos.ne']; try ring
        rw [heq]; linarith only [hr3, mul_le_mul_of_nonneg_left hw4 (inv_pos.mpr hrG_pos).le]
      have hden : 1 + w ^ 2 ≤ 2 := by
        have hsq : w ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [hw_le1, abs_nonneg w]
        linarith only [hsq]
      have h3 : rG + rG⁻¹ * w ^ 2 ≤ 2 * B := by dsimp only [B]; rw [mul_div_assoc', le_div_iff₀ (by positivity)]; nlinarith only [hden, show 0 ≤ rG + rG⁻¹ * w ^ 2 by positivity]
      have hC_posT : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
      have hcancel : ofReal T C * ofReal T (1 / (2 * C)) * 2 = 1 := by
        rw [← map_ofNat (ofReal T) 2, ← map_mul, ← map_mul, show C * (1 / (2 * C)) * 2 = 1 by field_simp [hC.ne'], map_one]
      have h12C_nn : (0 : T.carrier) ≤ ofReal T (1 / (2 * C)) := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)
      have hm1 := mul_le_mul ha4_lt.le (le_trans h2 h3) (by positivity) h12C_nn
      have hm2 := mul_le_mul_of_nonneg_left (le_trans h1 hm1) hC_posT.le
      rw [show ofReal T C * (ofReal T (1 / (2 * C)) * (2 * B)) = (ofReal T C * ofReal T (1 / (2 * C)) * 2) * B by ring, hcancel, one_mul] at hm2
      exact hm2
    have hn2_1 : n2_t.1 = B * (uStereoU T wt).1 := by
      dsimp only [n2_t, B, wt]; rw [hvt_eq]; unfold uStereoU
      have h1 : (0 : T.carrier) < 1 + w ^ 2 := by positivity
      have h2 : (0 : T.carrier) < 1 + (w / rG) ^ 2 := by positivity
      field_simp [h1.ne', h2.ne', hrG_pos.ne']; try ring
    have hn2_2 : n2_t.2 = B * (uStereoU T wt).2 + err := by
      dsimp only [n2_t, B, wt, err, α, β]; rw [hvt_eq]; unfold uStereoU
      have h1 : (0 : T.carrier) < 1 + w ^ 2 := by positivity
      have h2 : (0 : T.carrier) < 1 + (w / rG) ^ 2 := by positivity
      field_simp [h1.ne', h2.ne', hrG_pos.ne']; ring
    have huwt_unit : (uStereoU T wt).1 ^ 2 + (uStereoU T wt).2 ^ 2 = 1 := by
      unfold uStereoU
      have hpos : (0 : T.carrier) < 1 + wt ^ 2 := by positivity
      field_simp [hpos.ne']; ring
    have hnorm_ratio : IsInfinitesimal (norm_t / B - 1) := by
      have hsq : norm_t ^ 2 = B ^ 2 + 2 * B * (uStereoU T wt).2 * err + err ^ 2 := by
        have hs := sqrtU_sq T (by positivity : (0 : T.carrier) ≤ n2_t.1 ^ 2 + n2_t.2 ^ 2)
        rw [hs, hn2_1, hn2_2]; linear_combination B ^ 2 * huwt_unit
      have hdiv_sq : (norm_t / B) ^ 2 - 1 = 2 * (uStereoU T wt).2 * (err / B) + (err / B) ^ 2 := by
        rw [div_pow, hsq]; field_simp [hB_pos.ne']; ring
      have heB_inf : IsInfinitesimal (err / B) := by
        rw [isInfinitesimal_iff_lt]; intro δ hδ
        have herr_nn : 0 ≤ err := mul_nonneg hβ_pos.le h1m_nn
        have hlt := isLittleO_lt_mul_of_pos herr_oB herr_nn hB_pos hδ
        rw [abs_of_nonneg (div_nonneg herr_nn hB_pos.le), div_lt_iff₀ hB_pos]; exact hlt
      have hdsq_inf : IsInfinitesimal ((norm_t / B) ^ 2 - 1) := by
        rw [hdiv_sq, sq]
        have hf : IsFinite (2 * (uStereoU T wt).2) := ⟨2, by
          rw [map_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2)]
          have hle : |(uStereoU T wt).2| ≤ 1 := by
            rw [abs_le]; constructor <;> nlinarith only [huwt_unit, sq_nonneg (uStereoU T wt).1, sq_nonneg ((uStereoU T wt).2 + 1), sq_nonneg ((uStereoU T wt).2 - 1)]
          linarith only [hle]⟩
        exact (hf.mul_infinitesimal heB_inf).add (heB_inf.mul_finite heB_inf.isFinite)
      exact hdsq_inf.of_abs_le (by
        have h1 : |(norm_t / B) ^ 2 - 1| = |norm_t / B - 1| * (norm_t / B + 1) := by
          rw [show (norm_t / B) ^ 2 - 1 = (norm_t / B - 1) * (norm_t / B + 1) by ring, abs_mul,
              abs_of_pos (by positivity : (0 : T.carrier) < norm_t / B + 1)]
        rw [h1]; nlinarith only [div_pos hnorm_t_pos hB_pos, abs_nonneg (norm_t / B - 1)])
    have hinv_fin : IsFinite (B / norm_t) := by
      have hge : (1 / 2 : T.carrier) ≤ norm_t / B := by
        have h := (isInfinitesimal_iff_lt.mp hnorm_ratio) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h
        linarith only [(abs_lt.mp h).1]
      refine ⟨2, ?_⟩
      rw [map_ofNat, abs_of_pos (div_pos hB_pos hnorm_t_pos), div_le_iff₀ hnorm_t_pos]
      have h1 := (le_div_iff₀ hB_pos).mp hge; linarith only [h1]
    have hinv_m1 : IsInfinitesimal (B / norm_t - 1) := by
      have hid : B / norm_t - 1 = -(norm_t / B - 1) * (B / norm_t) := by field_simp [hB_pos.ne', hnorm_t_pos.ne']; try ring
      rw [hid]; exact hnorm_ratio.neg.mul_finite hinv_fin
    have heB_inf : IsInfinitesimal (err / B) := by
      rw [isInfinitesimal_iff_lt]; intro δ hδ
      have herr_nn : 0 ≤ err := mul_nonneg hβ_pos.le h1m_nn
      have hlt := isLittleO_lt_mul_of_pos herr_oB herr_nn hB_pos hδ
      rw [abs_of_nonneg (div_nonneg herr_nn hB_pos.le), div_lt_iff₀ hB_pos]; exact hlt
    constructor
    · have hid : u'_t.1 - (uStereoU T wt).1 = (B / norm_t - 1) * (uStereoU T wt).1 := by
        dsimp only [u'_t]; rw [hn2_1]; field_simp [hnorm_t_pos.ne']; try ring
      rw [hid]; exact hinv_m1.mul_finite ⟨1, by rw [map_one, abs_le]; constructor <;> nlinarith only [huwt_unit, sq_nonneg (uStereoU T wt).2, sq_nonneg ((uStereoU T wt).1 + 1), sq_nonneg ((uStereoU T wt).1 - 1)]⟩
    · have hid : u'_t.2 - (uStereoU T wt).2 = (B / norm_t - 1) * (uStereoU T wt).2 + (err / B) * (B / norm_t) := by
        dsimp only [u'_t]; rw [hn2_2]; field_simp [hnorm_t_pos.ne', hB_pos.ne']; try ring
      rw [hid]; exact (hinv_m1.mul_finite ⟨1, by rw [map_one, abs_le]; constructor <;> nlinarith only [huwt_unit, sq_nonneg (uStereoU T wt).1, sq_nonneg ((uStereoU T wt).2 + 1), sq_nonneg ((uStereoU T wt).2 - 1)]⟩).add
        (heB_inf.mul_finite hinv_fin)
  -- Since `uStereoU T wt - u0` is infinitesimal and `1 + u0.2 = 2/(1+w0²) > 0`, `wt - ofReal T w0` is infinitesimal!
  have hwt_close : IsInfinitesimal (wt - ofReal T w0) := by
    have h1 : IsInfinitesimal ((uStereoU T wt).1 - u0.1) := by
      have : (uStereoU T wt).1 - u0.1 = (u'_t.1 - u0.1) - (u'_t.1 - (uStereoU T wt).1) := by ring
      rw [this]; exact hu't_close.1.sub hu't_wt.1
    have h2 : IsInfinitesimal ((uStereoU T wt).2 - u0.2) := by
      have : (uStereoU T wt).2 - u0.2 = (u'_t.2 - u0.2) - (u'_t.2 - (uStereoU T wt).2) := by ring
      rw [this]; exact hu't_close.2.sub hu't_wt.2
    have h1p_wt_ge : (1 + u0.2) / 2 ≤ 1 + (uStereoU T wt).2 := by
      have hlt := (isInfinitesimal_iff_lt.mp h2) (1 / (1 + w0 ^ 2)) (by positivity)
      have h2eq : (1 + u0.2) / 2 = ofReal T (1 / (1 + w0 ^ 2)) := by
        rw [h1pu0_eq, ← map_ofNat (ofReal T) 2, ← map_div₀]; congr 1; field_simp [(show (1 : ℝ) + w0 ^ 2 ≠ 0 by positivity)]; try ring
      rw [← h2eq] at hlt; linarith only [(abs_lt.mp hlt).1]
    have h1p_wt_pos : 0 < 1 + (uStereoU T wt).2 := lt_of_lt_of_le (by linarith only [h1pu0_pos]) h1p_wt_ge
    have hwt_eq : wt = (uStereoU T wt).1 / (1 + (uStereoU T wt).2) := by
      unfold uStereoU
      have hpos : (0 : T.carrier) < 1 + wt ^ 2 := by positivity
      field_simp [hpos.ne']; ring
    have hw0_eq : ofReal T w0 = u0.1 / (1 + u0.2) := by
      dsimp only [u0, uStereoU]
      have hpos : (0 : T.carrier) < 1 + ofReal T w0 ^ 2 := by positivity
      field_simp [hpos.ne']; ring
    have hid : wt - ofReal T w0 = (((uStereoU T wt).1 - u0.1) * (1 + u0.2) - u0.1 * ((uStereoU T wt).2 - u0.2)) /
        ((1 + (uStereoU T wt).2) * (1 + u0.2)) := by
      conv_lhs => rw [hwt_eq, hw0_eq]
      field_simp [h1p_wt_pos.ne', h1pu0_pos.ne']; ring
    rw [hid, div_eq_mul_inv]
    have hden_f : IsFinite ((1 + (uStereoU T wt).2) * (1 + u0.2))⁻¹ := by
      have hpos_d : 0 < (1 + (uStereoU T wt).2) * (1 + u0.2) := mul_pos h1p_wt_pos h1pu0_pos
      have hge : ofReal T (2 / (1 + w0 ^ 2) ^ 2) ≤ (1 + (uStereoU T wt).2) * (1 + u0.2) := by
        have h1' : (1 + u0.2) ^ 2 / 2 ≤ (1 + (uStereoU T wt).2) * (1 + u0.2) := by nlinarith only [h1p_wt_ge, h1pu0_pos]
        have h2' : (1 + u0.2) ^ 2 / 2 = ofReal T (2 / (1 + w0 ^ 2) ^ 2) := by
          rw [h1pu0_eq, ← map_pow, ← map_ofNat (ofReal T) 2, ← map_div₀]; congr 1; field_simp [(show (1 : ℝ) + w0 ^ 2 ≠ 0 by positivity)]; try ring
        linarith only [h1', h2']
      refine ⟨(1 + w0 ^ 2) ^ 2 / 2, ?_⟩
      rw [abs_of_pos (inv_pos.mpr hpos_d), inv_le_iff_one_le_mul₀ hpos_d]
      have hprod : ofReal T ((1 + w0 ^ 2) ^ 2 / 2) * ofReal T (2 / (1 + w0 ^ 2) ^ 2) = 1 := by
        rw [← map_mul, show ((1 + w0 ^ 2) ^ 2 / 2) * (2 / (1 + w0 ^ 2) ^ 2) = 1 by field_simp [(show (1 : ℝ) + w0 ^ 2 ≠ 0 by positivity)], map_one]
      have hposC : 0 < ofReal T ((1 + w0 ^ 2) ^ 2 / 2) := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
      nlinarith only [hge, hprod, hposC]
    have hu1_f : IsFinite u0.1 := ⟨1, by rw [map_one, abs_le]; constructor <;> nlinarith only [hu0_unit, sq_nonneg u0.2, sq_nonneg (u0.1 + 1), sq_nonneg (u0.1 - 1)]⟩
    have hu2_f : IsFinite (1 + u0.2) := ⟨2, by rw [map_ofNat, abs_le]; constructor <;> nlinarith only [hu0_unit, sq_nonneg u0.1, sq_nonneg (u0.2 + 1), sq_nonneg (u0.2 - 1)]⟩
    exact ((h1.mul_finite hu2_f).sub (hu1_f.mul_infinitesimal h2)).mul_finite hden_f
  -- Finally, convert `w / rG = w0 + o(1)` to `φ_test = -2 * w0 * rG + o(rG)`!
  have hwt_fin : IsFinite wt := by
    have : wt = (wt - ofReal T w0) + ofReal T w0 := by ring
    rw [this]; exact hwt_close.isFinite.add (isFinite_ofReal T w0)
  have hw_inf : IsInfinitesimal w := by
    have : w = wt * rG := by dsimp only [wt]; field_simp [hrG_pos.ne']
    rw [this]; exact hwt_fin.mul_infinitesimal hrG_inf
  have hv1_ratio : IsInfinitesimal (v_t.1 / rG - 2 * ofReal T w0) := by
    have hv1_eq : v_t.1 / rG = 2 * wt / (1 + w ^ 2) := by
      rw [hvt_eq]; dsimp only [uStereoU, wt]; field_simp [hrG_pos.ne', (show (1 : T.carrier) + w ^ 2 ≠ 0 by positivity)]; try ring
    have hid : v_t.1 / rG - 2 * ofReal T w0 = (2 * (wt - ofReal T w0) - 2 * ofReal T w0 * w ^ 2) / (1 + w ^ 2) := by
      rw [hv1_eq]; field_simp [(show (1 : T.carrier) + w ^ 2 ≠ 0 by positivity)]; ring
    rw [hid, div_eq_mul_inv]
    have hden_f : IsFinite (1 + w ^ 2)⁻¹ := ⟨1, by
      rw [abs_of_pos (inv_pos.mpr (by positivity : (0 : T.carrier) < 1 + w ^ 2)), map_one, inv_le_one_iff₀]
      exact Or.inr (by nlinarith only [sq_nonneg w])⟩
    have hnum : IsInfinitesimal (2 * (wt - ofReal T w0) - 2 * ofReal T w0 * w ^ 2) := by
      have h1 : IsInfinitesimal (2 * (wt - ofReal T w0)) := by
        have := (isFinite_ofReal T 2).mul_infinitesimal hwt_close; rwa [map_ofNat] at this
      have h2 : IsInfinitesimal (2 * ofReal T w0 * w ^ 2) := by
        rw [sq, ← mul_assoc]; exact ((isFinite_ofReal T (2 * w0)).mul_infinitesimal hw_inf).mul_finite hw_inf.isFinite |>
          fun h => by rwa [map_mul, map_ofNat] at h
      exact h1.sub h2
    exact hnum.mul_finite hden_f
  have hsin_ratio : IsInfinitesimal (sinU T φ_test / rG - (-2 * ofReal T w0)) := by
    -- `v_t.1 = lam * u_test.1 = -lam * sinU T φ_test` with `lam - 1` infinitesimal!
    have hlam_pos : (1 / 2 : T.carrier) < lam := by
      have h := (isInfinitesimal_iff_lt.mp hlam_inf) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith only [(abs_lt.mp h).1]
    have hlam_inv_f : IsFinite lam⁻¹ := ⟨2, by
      rw [abs_of_pos (inv_pos.mpr (by linarith only [hlam_pos])), map_ofNat, inv_le_iff_one_le_mul₀ (by linarith only [hlam_pos])]
      linarith only [hlam_pos]⟩
    have hid : sinU T φ_test / rG - (-2 * ofReal T w0) =
        (-(v_t.1 / rG - 2 * ofReal T w0) + 2 * ofReal T w0 * (lam - 1)) * lam⁻¹ := by
      have h1 : v_t.1 = lam * (-sinU T φ_test) := hv1_lam
      rw [h1]; field_simp [hrG_pos.ne', (show lam ≠ 0 by linarith only [hlam_pos])]; ring
    rw [hid]
    have h2 : IsInfinitesimal (2 * ofReal T w0 * (lam - 1)) := by
      have := (isFinite_ofReal T (2 * w0)).mul_infinitesimal hlam_inf; rwa [map_mul, map_ofNat] at this
    exact (hv1_ratio.neg.add h2).mul_finite hlam_inv_f
  have hcos_gt : (1 / 2 : T.carrier) < cosU T φ_test := by
    have hv2_ge : (3 / 4 : T.carrier) ≤ v_t.2 := by
      have h1 := (isInfinitesimal_iff_lt.mp hw_inf) (1 / 10) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h1
      have hsq : w ^ 2 ≤ 1 / 100 := by rw [← sq_abs]; nlinarith only [h1, abs_nonneg w]
      rw [hvt_eq]; dsimp only [uStereoU]; rw [le_div_iff₀ (by positivity)]; linarith only [hsq]
    have hs := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 1000) (by norm_num); rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at hs
    have : v_t.2 - u_test.2 ≤ 100 * sB := (abs_le.mp hvt2).2
    dsimp only [u_test] at this; linarith only [hv2_ge, hs, this]
  have hinv_ang := abs_sub_sinU_of_cosU_gt_half T φ_test hφ_bd hcos_gt
  have hφ_o_rG : IsInfinitesimal ((φ_test - sinU T φ_test) / rG) := by
    have hsin_f : IsFinite (sinU T φ_test / rG) := by
      have : sinU T φ_test / rG = (sinU T φ_test / rG - (-2 * ofReal T w0)) + ofReal T (-2 * w0) := by
        rw [map_mul, map_neg, map_ofNat]; ring
      rw [this]; exact hsin_ratio.isFinite.add (isFinite_ofReal T (-2 * w0))
    obtain ⟨M, hM⟩ := hsin_f
    have hM_nn : (0 : T.carrier) ≤ ofReal T M := le_trans (abs_nonneg _) hM
    have hφ_le_rG : |φ_test| ≤ 2 * ofReal T M * rG := by
      rw [abs_div, abs_of_pos hrG_pos, div_le_iff₀ hrG_pos] at hM
      nlinarith only [hinv_ang.1, hM]
    have hbd : |(φ_test - sinU T φ_test) / rG| ≤ (2 * ofReal T M) ^ 3 * rG ^ 2 := by
      rw [abs_div, abs_of_pos hrG_pos, div_le_iff₀ hrG_pos]
      have h3 := pow_le_pow_left₀ (abs_nonneg φ_test) hφ_le_rG 3
      rw [mul_pow] at h3
      linarith only [hinv_ang.2, h3, show (2 * ofReal T M) ^ 3 * rG ^ 3 = (2 * ofReal T M) ^ 3 * rG ^ 2 * rG by ring]
    have hrG2_inf : IsInfinitesimal (rG ^ 2) := by rw [sq]; exact hrG_inf.mul_finite hrG_inf.isFinite
    have hprod_inf : IsInfinitesimal (ofReal T ((2 * M) ^ 3) * rG ^ 2) := (isFinite_ofReal T ((2 * M) ^ 3)).mul_infinitesimal hrG2_inf
    exact hprod_inf.of_abs_le (by
      have heq : ofReal T ((2 * M) ^ 3) = (2 * ofReal T M) ^ 3 := by rw [map_pow, map_mul, map_ofNat]
      have hnn3 : (0 : T.carrier) ≤ (2 * ofReal T M) ^ 3 := pow_nonneg (by linarith only [hM_nn]) 3
      rw [heq, abs_mul, abs_of_nonneg hnn3, abs_of_nonneg (sq_nonneg rG)]
      exact hbd)
  have htot_inf : IsInfinitesimal ((φ_test - (-2 * ofReal T w0 * rG)) / rG) := by
    have hid : (φ_test - (-2 * ofReal T w0 * rG)) / rG =
        (φ_test - sinU T φ_test) / rG + (sinU T φ_test / rG - (-2 * ofReal T w0)) := by
      field_simp [hrG_pos.ne']; ring
    rw [hid]; exact hφ_o_rG.add hsin_ratio
  exact ⟨hrG_pos.ne', htot_inf⟩

end EllipseOrders
