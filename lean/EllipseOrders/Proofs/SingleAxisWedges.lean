module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.UltraDualQuartic
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section

/-!
# Section 3.1: Curvature-Wedge Rigidity and Refutation of Non-Osculating Regimes

Proves:
- `lem_3_4_join_meet` (`lem:join_meet`: Join/Meet Support-Wedge Rigidity over every `T : UltraTree`),
- `lem_3_6_chord_basin_full_diam` (`lem:chord_basin` for full-diameter inner shadow `[-1, 1] × {0}`),
- `outer_slab_quadratic_bound` (quadratic outer support wedge for `muMax ≥ 1/2` with infinite area),
- `thm_3_6_nonosc_full_diam` (exact Track A ↔ Track B interface theorem for `thm:branchM1`,
  `r = 2, χ₁* = χ₂* = p`),
- `lem_3_2_A2_identity_part2` (exact dual-quartic `A₀, A₂, A₄` identity of `lem:A2_identity(2)`),
- `lem_3_1_osc_equiv` (`lem:osc_equiv`: single-pair affine equivalence of outer/inner osculation),
- `lem_3_3_outer_curv` (`lem:outer_curv`: exact outer curvature lower bound for `st(R_+) > 1`).
-/

namespace EllipseOrders

open Filter UltraTree ShapeEllipseU

/-! ### Part 0: Fast `unitDisk` Support Helpers -/

lemma unitDisk_supportTheta (T : UltraTree) (θ : T.carrier) :
    (unitDisk T).supportTheta θ = 1 := by
  simp [supportTheta, unitDisk, supportFn, halfWidth, quadForm,
    cosU_sq_add_sinU_sq, sqrtU_one]

lemma unitDisk_supportDeriv2 (T : UltraTree) (θ : T.carrier) :
    (unitDisk T).supportDeriv2 θ = 0 := by
  simp [supportDeriv2, curvRadius, supportTheta, unitDisk, supportFn, halfWidth, quadForm, det,
    cosU_sq_add_sinU_sq, sqrtU_one]

lemma cosU_zero (T : UltraTree) : cosU T 0 = 1 := by
  have h : (0 : T.carrier) = ofReal T 0 := (map_zero (ofReal T)).symm
  rw [h]; change lift1 Real.cos T (ofReal T 0) = 1
  rw [lift1_ofReal, Real.cos_zero, map_one]

lemma sinU_zero (T : UltraTree) : sinU T 0 = 0 := by
  have h : (0 : T.carrier) = ofReal T 0 := (map_zero (ofReal T)).symm
  rw [h]; change lift1 Real.sin T (ofReal T 0) = ofReal T 0
  rw [lift1_ofReal, Real.sin_zero]

lemma exists_principal_angle_decomp {T : UltraTree} (e : ShapeEllipseU T) :
    ∃ ψ : T.carrier, ∀ α : T.carrier,
      e.quadForm (cosU T α, sinU T α) =
        e.aMax ^ 2 * cosU T (α - ψ) ^ 2 + e.aMin ^ 2 * sinU T (α - ψ) ^ 2 := by
  obtain ⟨ψ, hmax, hmin⟩ := exists_principal_angle e
  refine ⟨ψ, fun α => ?_⟩
  set c := cosU T ψ
  set s := sinU T ψ
  have hsc : c ^ 2 + s ^ 2 = 1 := cosU_sq_add_sinU_sq T ψ
  have hq11 : e.s11 * c ^ 2 + 2 * e.s12 * c * s + e.s22 * s ^ 2 = e.aMax ^ 2 := by
    have h := congrArg (· ^ 2) hmax
    dsimp only [halfWidth] at h
    rw [sqrtU_sq T (quadForm_nonneg T e (c, s))] at h
    exact h
  have hq22 : e.s11 * (-s) ^ 2 + 2 * e.s12 * (-s) * c + e.s22 * c ^ 2 = e.aMin ^ 2 := by
    have h := congrArg (· ^ 2) hmin
    dsimp only [halfWidth] at h
    rw [sqrtU_sq T (quadForm_nonneg T e (-s, c))] at h
    exact h
  set q12 : T.carrier := (e.s22 - e.s11) * c * s + e.s12 * (c ^ 2 - s ^ 2)
  have hdet_eq : e.det = e.aMin ^ 2 * e.aMax ^ 2 := by
    have h := congrArg (· ^ 2) (aMin_mul_aMax T e)
    rw [mul_pow, sqrtU_sq T e.det_pos.le] at h
    exact h.symm
  have hq12_sq : q12 ^ 2 = 0 := by
    have hid : (e.s11 * c ^ 2 + 2 * e.s12 * c * s + e.s22 * s ^ 2) *
        (e.s11 * (-s) ^ 2 + 2 * e.s12 * (-s) * c + e.s22 * c ^ 2) - q12 ^ 2 =
        (e.s11 * e.s22 - e.s12 ^ 2) * (c ^ 2 + s ^ 2) ^ 2 := by
      simp only [q12]; ring
    rw [hq11, hq22, hsc, one_pow, mul_one] at hid
    have hd : e.s11 * e.s22 - e.s12 ^ 2 = e.det := rfl
    rw [hd, hdet_eq] at hid
    linarith
  have hq12 : q12 = 0 := sq_eq_zero_iff.mp hq12_sq
  have hcos_α : cosU T α = cosU T (α - ψ) * c - sinU T (α - ψ) * s := by
    have heq : α = (α - ψ) + ψ := by ring
    conv_lhs => rw [heq]
    exact cosU_add T (α - ψ) ψ
  have hsin_α : sinU T α = sinU T (α - ψ) * c + cosU T (α - ψ) * s := by
    have heq : α = (α - ψ) + ψ := by ring
    conv_lhs => rw [heq]
    exact sinU_add T (α - ψ) ψ
  simp only [quadForm]
  rw [hcos_α, hsin_α]
  linear_combination cosU T (α - ψ) ^ 2 * hq11 + sinU T (α - ψ) ^ 2 * hq22 +
    2 * cosU T (α - ψ) * sinU T (α - ψ) * hq12

/-! ### Part 1: Join/Meet Support-Wedge Rigidity (`lem:join_meet`) and Bridge Contradiction -/

/-- One-step support-wedge transfer: if `F, H` are nonnegative Case-I support differences
(`|√F(θ₂) - √F(θ₁)|, |√H(θ₂) - √H(θ₁)| ≤ √(5 η) |θ₂ - θ₁|`), and at a witness `α` we have
`F(α) < H(α)` and `c (α - θ₀)² < H(α)` with `r := √(5 η / c) < 1`, then
`(1 - r) √F(θ₀) ≤ (1 + r) √H(θ₀)`. -/
lemma support_wedge_step {T : UltraTree}
    {F H : T.carrier → T.carrier} {η c θ₀ α : T.carrier}
    (hη0 : 0 ≤ η) (hc : 0 < c)
    (hFnn : ∀ θ, 0 ≤ F θ) (_hHnn : ∀ θ, 0 ≤ H θ)
    (hFlip : ∀ θ₁ θ₂, |sqrtU T (F θ₂) - sqrtU T (F θ₁)| ≤ sqrtU T (5 * η) * |θ₂ - θ₁|)
    (hHlip : ∀ θ₁ θ₂, |sqrtU T (H θ₂) - sqrtU T (H θ₁)| ≤ sqrtU T (5 * η) * |θ₂ - θ₁|)
    (hFH : F α < H α) (hquad : c * (α - θ₀) ^ 2 < H α) :
    let r := sqrtU T (5 * η / c)
    (1 - r) * sqrtU T (F θ₀) ≤ (1 + r) * sqrtU T (H θ₀) := by
  dsimp only
  set r := sqrtU T (5 * η / c)
  have hHα_pos : 0 < H α := lt_of_le_of_lt (hFnn α) hFH
  have hr_nn : 0 ≤ r := sqrtU_nonneg T _
  -- `|α - θ₀| ≤ √(H α / c)`
  have hdist_sq : (α - θ₀) ^ 2 ≤ H α / c := by
    rw [le_div_iff₀ hc]; linarith
  have hdist : |α - θ₀| ≤ sqrtU T (H α) / sqrtU T c := by
    have h1 := sqrtU_le_sqrtU T hdist_sq
    rw [sqrtU_sq_eq_abs, sqrtU_div T hHα_pos.le] at h1
    exact h1
  -- `√(5 η) * |α - θ₀| ≤ r * √(H α)`
  have hstep_bd : sqrtU T (5 * η) * |α - θ₀| ≤ r * sqrtU T (H α) := by
    have h5nn : 0 ≤ 5 * η := by linarith
    have hsc : 0 < sqrtU T c := sqrtU_pos T hc
    have hreq : r = sqrtU T (5 * η) / sqrtU T c := sqrtU_div T h5nn
    calc sqrtU T (5 * η) * |α - θ₀|
        ≤ sqrtU T (5 * η) * (sqrtU T (H α) / sqrtU T c) :=
          mul_le_mul_of_nonneg_left hdist (sqrtU_nonneg T _)
      _ = (sqrtU T (5 * η) / sqrtU T c) * sqrtU T (H α) := by ring
      _ = r * sqrtU T (H α) := by rw [← hreq]
  -- Bound `√H(α)` from above by `√H(θ₀) / (1 - r)` (expressed without division)
  have hH_tri : (1 - r) * sqrtU T (H α) ≤ sqrtU T (H θ₀) := by
    have hl := (abs_sub_le_iff.mp (hHlip θ₀ α)).1
    linarith
  -- Bound `√F(θ₀)` from above by `(1 + r) √H(α)`
  have hF_tri : sqrtU T (F θ₀) ≤ (1 + r) * sqrtU T (H α) := by
    have hl := (abs_sub_le_iff.mp (hFlip α θ₀)).1
    have hFα : sqrtU T (F α) ≤ sqrtU T (H α) := sqrtU_le_sqrtU T hFH.le
    have habs_comm : |θ₀ - α| = |α - θ₀| := abs_sub_comm θ₀ α
    rw [habs_comm] at hl
    linarith
  by_cases hr1 : 1 - r ≤ 0
  · have h1 : (1 - r) * sqrtU T (F θ₀) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hr1 (sqrtU_nonneg T _)
    have h2 : 0 ≤ (1 + r) * sqrtU T (H θ₀) :=
      mul_nonneg (by linarith) (sqrtU_nonneg T _)
    linarith
  · push Not at hr1
    have h1 : (1 - r) * sqrtU T (F θ₀) ≤ (1 - r) * ((1 + r) * sqrtU T (H α)) :=
      mul_le_mul_of_nonneg_left hF_tri hr1.le
    have h2 : (1 + r) * ((1 - r) * sqrtU T (H α)) ≤ (1 + r) * sqrtU T (H θ₀) :=
      mul_le_mul_of_nonneg_left hH_tri (by linarith)
    linarith

/-- **Lemma 3.4 (`lem:join_meet`) + Bridge Closure:** Unified wedge-contradiction engine.
Given Case-I ellipses `m ⊆ u ⊆ w`, `y3 ⊆ w`, `m ⊆ z3` inside `B²_T` (`nearDisk η`, `IsInfinitesimal η`)
together with lower/upper quadratic wedges `Ψ_{w,-}(θ) ≥ c_- (θ - θ_*)²` and
`Ψ_{m,+}(θ) ≥ c_+ (θ - θ_{m,+})²` (standard `c_-, c_+ > 0`) on an arc `I`, plus the 5 witness
angles in `I`, a contradiction ensues. -/
theorem wedge_five_witness_contradiction {T : UltraTree}
    {Em Eu Ew Ey Ez Ew_lo Em_hi : ShapeEllipseU T}
    {η : T.carrier} (hη0 : 0 ≤ η) (hη_inf : IsInfinitesimal η)
    (hmu : Em.toSet ⊆ Eu.toSet) (huw : Eu.toSet ⊆ Ew.toSet)
    (hyw : Ey.toSet ⊆ Ew.toSet) (hmz : Em.toSet ⊆ Ez.toSet)
    (hwB : Ew.toSet ⊆ unitDisk2DU T) (hzB : Ez.toSet ⊆ unitDisk2DU T)
    (hnm : Em.nearDisk η) (hnu : Eu.nearDisk η) (hnw : Ew.nearDisk η)
    (hny : Ey.nearDisk η) (hnz : Ez.nearDisk η)
    {I : T.carrier → Prop} {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    {θ_lo θ_hi : T.carrier}
    (hquad_lo : ∀ θ, I θ → ofReal T c_lo * (θ - θ_lo) ^ 2 ≤ Ew.supportTheta θ - Ew_lo.supportTheta θ)
    (hquad_hi : ∀ θ, I θ → ofReal T c_hi * (θ - θ_hi) ^ 2 ≤ Em_hi.supportTheta θ - Em.supportTheta θ)
    -- Join witnesses at `w`:
    (hwit_J1 : ∃ θ, I θ ∧ Ey.supportTheta θ < Em.supportTheta θ ∧ Ey.supportTheta θ < Ew_lo.supportTheta θ)
    (hwit_J2 : ∃ θ, I θ ∧ Eu.supportTheta θ < Ey.supportTheta θ ∧ Eu.supportTheta θ < Ew_lo.supportTheta θ)
    -- Meet witnesses at `m`:
    (hwit_M1 : ∃ θ, I θ ∧ Ew.supportTheta θ < Ez.supportTheta θ ∧ Em_hi.supportTheta θ < Ez.supportTheta θ)
    (hwit_M2 : ∃ θ, I θ ∧ Ez.supportTheta θ < Eu.supportTheta θ ∧ Em_hi.supportTheta θ < Eu.supportTheta θ)
    -- Bridge witness:
    (hwit_B : ∃ θ, I θ ∧ Em_hi.supportTheta θ < Ew_lo.supportTheta θ) :
    False := by
  have hη20 : η ≤ (1 / 20 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hη_inf) (1 / 20) (by norm_num)
    rw [abs_of_nonneg hη0] at h
    have h20 : ofReal T (1 / 20 : ℝ) = (1 / 20 : T.carrier) := by
      rw [map_div₀, map_one, map_ofNat]
    linarith
  set c_star_r : ℝ := min c_lo c_hi
  have hc_star_r : 0 < c_star_r := lt_min hc_lo hc_hi
  set c_star : T.carrier := ofReal T c_star_r
  have hc_star : 0 < c_star := by
    rw [← map_zero (ofReal T), ofReal_lt_iff]; exact hc_star_r
  have hq_lo : ∀ θ, I θ → c_star * (θ - θ_lo) ^ 2 ≤ Ew.supportTheta θ - Ew_lo.supportTheta θ := fun θ hI => by
    have hle : c_star ≤ ofReal T c_lo := (ofReal_le_iff T).2 (min_le_left _ _)
    have hsq : 0 ≤ (θ - θ_lo) ^ 2 := sq_nonneg _
    exact le_trans (mul_le_mul_of_nonneg_right hle hsq) (hquad_lo θ hI)
  have hq_hi : ∀ θ, I θ → c_star * (θ - θ_hi) ^ 2 ≤ Em_hi.supportTheta θ - Em.supportTheta θ := fun θ hI => by
    have hle : c_star ≤ ofReal T c_hi := (ofReal_le_iff T).2 (min_le_right _ _)
    have hsq : 0 ≤ (θ - θ_hi) ^ 2 := sq_nonneg _
    exact le_trans (mul_le_mul_of_nonneg_right hle hsq) (hquad_hi θ hI)
  -- Support-difference functions and Lipschitz bounds via `nearDisk_deriv2_ultra`
  let F : T.carrier → T.carrier := fun θ => Ew.supportTheta θ - Em.supportTheta θ
  let P : T.carrier → T.carrier := fun θ => Eu.supportTheta θ - Em.supportTheta θ
  let H2 : T.carrier → T.carrier := fun θ => Ew.supportTheta θ - Eu.supportTheta θ
  let H1J : T.carrier → T.carrier := fun θ => Ew.supportTheta θ - Ey.supportTheta θ
  let H1M : T.carrier → T.carrier := fun θ => Ez.supportTheta θ - Em.supportTheta θ
  have hmw : Em.toSet ⊆ Ew.toSet := hmu.trans huw
  have huB : Eu.toSet ⊆ unitDisk2DU T := huw.trans hwB
  have hFnn : ∀ θ, 0 ≤ F θ := fun θ => sub_nonneg.mpr ((subset_iff_supportTheta_le T _ _).mp hmw θ)
  have hPnn : ∀ θ, 0 ≤ P θ := fun θ => sub_nonneg.mpr ((subset_iff_supportTheta_le T _ _).mp hmu θ)
  have hH2nn : ∀ θ, 0 ≤ H2 θ := fun θ => sub_nonneg.mpr ((subset_iff_supportTheta_le T _ _).mp huw θ)
  have hH1Jnn : ∀ θ, 0 ≤ H1J θ := fun θ => sub_nonneg.mpr ((subset_iff_supportTheta_le T _ _).mp hyw θ)
  have hH1Mnn : ∀ θ, 0 ≤ H1M θ := fun θ => sub_nonneg.mpr ((subset_iff_supportTheta_le T _ _).mp hmz θ)
  have hFlip := (nearDisk_deriv2_ultra T Em Ew η hη0 hη20 hmw hwB hnm hnw).2.2
  have hPlip := (nearDisk_deriv2_ultra T Em Eu η hη0 hη20 hmu huB hnm hnu).2.2
  have hH2lip := (nearDisk_deriv2_ultra T Eu Ew η hη0 hη20 huw hwB hnu hnw).2.2
  have hH1Jlip := (nearDisk_deriv2_ultra T Ey Ew η hη0 hη20 hyw hwB hny hnw).2.2
  have hH1Mlip := (nearDisk_deriv2_ultra T Em Ez η hη0 hη20 hmz hzB hnm hnz).2.2
  -- Ratio `r := √(5 η / c_star) < 1 / 100` (since `η` is infinitesimal and `c_star` is standard!)
  set r : T.carrier := sqrtU T (5 * η / c_star)
  have hr_nn : 0 ≤ r := sqrtU_nonneg T _
  have hr_lt : r < (1 / 100 : T.carrier) := by
    have hbound : 5 * η / c_star < (1 / 10000 : T.carrier) := by
      have hε : 0 < c_star_r / 50000 := by positivity
      have hη_lt := (isInfinitesimal_iff_lt.mp hη_inf) (c_star_r / 50000) hε
      rw [abs_of_nonneg hη0] at hη_lt
      have hcast : ofReal T (c_star_r / 50000) = c_star / 50000 := by
        rw [map_div₀, map_ofNat]
      rw [hcast] at hη_lt
      rw [div_lt_iff₀ hc_star]
      linarith
    have hsq : r ^ 2 < (1 / 100 : T.carrier) ^ 2 := by
      rw [sqrtU_sq T (div_nonneg (by linarith) hc_star.le)]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  -- 1. Join at `w`: `(1 - r)² √F(θ_lo) ≤ (1 + r)² √H2(θ_lo)`
  obtain ⟨αJ, hαJI, hαJ1, hαJ2⟩ := hwit_J1
  obtain ⟨γJ, hγJI, hγJ1, hγJ2⟩ := hwit_J2
  have hJ1 := support_wedge_step hη0 hc_star hFnn hH1Jnn hFlip hH1Jlip
    (by simp only [F, H1J]; linarith)
    (lt_of_le_of_lt (hq_lo αJ hαJI) (by simp only [H1J]; linarith))
  have hJ2 := support_wedge_step hη0 hc_star hH1Jnn hH2nn hH1Jlip hH2lip
    (by simp only [H1J, H2]; linarith)
    (lt_of_le_of_lt (hq_lo γJ hγJI) (by simp only [H2]; linarith))
  have hJ_comb : (1 - r) ^ 2 * sqrtU T (F θ_lo) ≤ (1 + r) ^ 2 * sqrtU T (H2 θ_lo) := by
    have h1 : (1 - r) * ((1 - r) * sqrtU T (F θ_lo)) ≤ (1 - r) * ((1 + r) * sqrtU T (H1J θ_lo)) :=
      mul_le_mul_of_nonneg_left hJ1 (by linarith)
    have h2 : (1 + r) * ((1 - r) * sqrtU T (H1J θ_lo)) ≤ (1 + r) * ((1 + r) * sqrtU T (H2 θ_lo)) :=
      mul_le_mul_of_nonneg_left hJ2 (by linarith)
    nlinarith only [h1, h2]
  -- 2. Meet at `m`: `(1 - r)² √F(θ_hi) ≤ (1 + r)² √P(θ_hi)`
  obtain ⟨αM, hαMI, hαM1, hαM2⟩ := hwit_M1
  obtain ⟨γM, hγMI, hγM1, hγM2⟩ := hwit_M2
  have hM1 := support_wedge_step hη0 hc_star hFnn hH1Mnn hFlip hH1Mlip
    (by simp only [F, H1M]; linarith)
    (lt_of_le_of_lt (hq_hi αM hαMI) (by simp only [H1M]; linarith))
  have hM2 := support_wedge_step hη0 hc_star hH1Mnn hPnn hH1Mlip hPlip
    (by simp only [H1M, P]; linarith)
    (lt_of_le_of_lt (hq_hi γM hγMI) (by simp only [P]; linarith))
  have hM_comb : (1 - r) ^ 2 * sqrtU T (F θ_hi) ≤ (1 + r) ^ 2 * sqrtU T (P θ_hi) := by
    have h1 : (1 - r) * ((1 - r) * sqrtU T (F θ_hi)) ≤ (1 - r) * ((1 + r) * sqrtU T (H1M θ_hi)) :=
      mul_le_mul_of_nonneg_left hM1 (by linarith)
    have h2 : (1 + r) * ((1 - r) * sqrtU T (H1M θ_hi)) ≤ (1 + r) * ((1 + r) * sqrtU T (P θ_hi)) :=
      mul_le_mul_of_nonneg_left hM2 (by linarith)
    nlinarith only [h1, h2]
  -- 3. Bridge at `ψB`: `c_star (ψB - θ_lo)² + c_star (ψB - θ_hi)² < F(ψB)`
  obtain ⟨ψB, hψBI, hψB⟩ := hwit_B
  have hB_sum : c_star * (ψB - θ_lo) ^ 2 + c_star * (ψB - θ_hi) ^ 2 < F ψB := by
    have h1 := hq_lo ψB hψBI
    have h2 := hq_hi ψB hψBI
    simp only [F]; linarith
  have hFψ_pos : 0 < F ψB := by
    have h1 : 0 ≤ c_star * (ψB - θ_lo) ^ 2 := mul_nonneg hc_star.le (sq_nonneg _)
    have h2 : 0 ≤ c_star * (ψB - θ_hi) ^ 2 := mul_nonneg hc_star.le (sq_nonneg _)
    linarith
  have hsqFψ_pos : 0 < sqrtU T (F ψB) := sqrtU_pos T hFψ_pos
  have hdist_lo : |ψB - θ_lo| ≤ sqrtU T (F ψB) / sqrtU T c_star := by
    have h1 : (ψB - θ_lo) ^ 2 ≤ F ψB / c_star := by
      rw [le_div_iff₀ hc_star]
      have h2 : 0 ≤ c_star * (ψB - θ_hi) ^ 2 := mul_nonneg hc_star.le (sq_nonneg _)
      linarith
    have h2 := sqrtU_le_sqrtU T h1
    rw [sqrtU_sq_eq_abs, sqrtU_div T hFψ_pos.le] at h2
    exact h2
  have hdist_hi : |ψB - θ_hi| ≤ sqrtU T (F ψB) / sqrtU T c_star := by
    have h1 : (ψB - θ_hi) ^ 2 ≤ F ψB / c_star := by
      rw [le_div_iff₀ hc_star]
      have h2 : 0 ≤ c_star * (ψB - θ_lo) ^ 2 := mul_nonneg hc_star.le (sq_nonneg _)
      linarith
    have h2 := sqrtU_le_sqrtU T h1
    rw [sqrtU_sq_eq_abs, sqrtU_div T hFψ_pos.le] at h2
    exact h2
  have hr_eq : r = sqrtU T (5 * η) / sqrtU T c_star := sqrtU_div T (by linarith)
  have h5_dist_lo : sqrtU T (5 * η) * |ψB - θ_lo| ≤ r * sqrtU T (F ψB) := by
    calc sqrtU T (5 * η) * |ψB - θ_lo|
        ≤ sqrtU T (5 * η) * (sqrtU T (F ψB) / sqrtU T c_star) :=
          mul_le_mul_of_nonneg_left hdist_lo (sqrtU_nonneg T _)
      _ = (sqrtU T (5 * η) / sqrtU T c_star) * sqrtU T (F ψB) := by ring
      _ = r * sqrtU T (F ψB) := by rw [← hr_eq]
  have h5_dist_hi : sqrtU T (5 * η) * |ψB - θ_hi| ≤ r * sqrtU T (F ψB) := by
    calc sqrtU T (5 * η) * |ψB - θ_hi|
        ≤ sqrtU T (5 * η) * (sqrtU T (F ψB) / sqrtU T c_star) :=
          mul_le_mul_of_nonneg_left hdist_hi (sqrtU_nonneg T _)
      _ = (sqrtU T (5 * η) / sqrtU T c_star) * sqrtU T (F ψB) := by ring
      _ = r * sqrtU T (F ψB) := by rw [← hr_eq]
  -- Compare `√F(θ_lo)` and `√F(θ_hi)` to `√F(ψB)`
  have hF_hi_lb : (1 - r) * sqrtU T (F ψB) ≤ sqrtU T (F θ_hi) := by
    have h := (abs_sub_le_iff.mp (hFlip θ_hi ψB)).1
    linarith
  have hF_lo_ub : sqrtU T (F θ_lo) ≤ (1 + r) * sqrtU T (F ψB) := by
    have h := (abs_sub_le_iff.mp (hFlip ψB θ_lo)).1
    rw [abs_sub_comm] at h
    linarith
  -- Lower bound `√P(θ_hi) ≥ (3/4) √F(ψB)`
  have hP_hi_lb : (3 / 4 : T.carrier) * sqrtU T (F ψB) ≤ sqrtU T (P θ_hi) := by
    have h1 : (99 / 100 : T.carrier) ^ 2 ≤ (1 - r) ^ 2 := by nlinarith only [hr_nn, hr_lt]
    have h2 : (1 + r) ^ 2 ≤ (101 / 100 : T.carrier) ^ 2 := by nlinarith only [hr_nn, hr_lt]
    have h3 : (99 / 100 : T.carrier) * sqrtU T (F ψB) ≤ sqrtU T (F θ_hi) := by
      nlinarith only [hF_hi_lb, hr_lt, hsqFψ_pos]
    have h4 : (99 / 100 : T.carrier) ^ 3 * sqrtU T (F ψB) ≤ (1 + r) ^ 2 * sqrtU T (P θ_hi) := by
      nlinarith only [hM_comb, h1, h3, sqrtU_nonneg T (F θ_hi)]
    nlinarith only [h4, h2, sqrtU_nonneg T (P θ_hi), hsqFψ_pos]
  -- Upper bound `√P(θ_lo) ≤ (1/2) √F(ψB)` using `P(θ_lo) = F(θ_lo) - H2(θ_lo)`
  have hP_lo_ub : sqrtU T (P θ_lo) ≤ (1 / 2 : T.carrier) * sqrtU T (F ψB) := by
    have hPFH : P θ_lo = F θ_lo - H2 θ_lo := by simp only [P, F, H2]; ring
    have h1 : (99 / 100 : T.carrier) ^ 2 ≤ (1 - r) ^ 2 := by nlinarith only [hr_nn, hr_lt]
    have h2 : (1 + r) ^ 2 ≤ (101 / 100 : T.carrier) ^ 2 := by nlinarith only [hr_nn, hr_lt]
    have hH2_lb : (95 / 100 : T.carrier) * sqrtU T (F θ_lo) ≤ sqrtU T (H2 θ_lo) := by
      nlinarith only [hJ_comb, h1, h2, sqrtU_nonneg T (F θ_lo), sqrtU_nonneg T (H2 θ_lo)]
    have hH2_sq : ((95 / 100 : T.carrier) * sqrtU T (F θ_lo)) ^ 2 ≤ H2 θ_lo := by
      have hnn : 0 ≤ (95 / 100 : T.carrier) * sqrtU T (F θ_lo) :=
        mul_nonneg (by norm_num) (sqrtU_nonneg T _)
      have := mul_self_le_mul_self hnn hH2_lb
      rw [← sq, ← sq, sqrtU_sq T (hH2nn θ_lo)] at this
      exact this
    have hF_sq : (sqrtU T (F θ_lo)) ^ 2 = F θ_lo := sqrtU_sq T (hFnn θ_lo)
    have hP_sq : P θ_lo ≤ (1 / 5 : T.carrier) * F θ_lo := by
      nlinarith only [hPFH, hH2_sq, hF_sq, hFnn θ_lo]
    have hF_ub_sq : F θ_lo ≤ ((101 / 100 : T.carrier) * sqrtU T (F ψB)) ^ 2 := by
      have hle : sqrtU T (F θ_lo) ≤ (101 / 100 : T.carrier) * sqrtU T (F ψB) := by
        nlinarith only [hF_lo_ub, hr_lt, hsqFψ_pos]
      have := mul_self_le_mul_self (sqrtU_nonneg T _) hle
      rw [← sq, ← sq, hF_sq] at this
      exact this
    have hP_sq2 : (sqrtU T (P θ_lo)) ^ 2 ≤ ((1 / 2 : T.carrier) * sqrtU T (F ψB)) ^ 2 := by
      rw [sqrtU_sq T (hPnn θ_lo)]
      nlinarith only [hP_sq, hF_ub_sq, hsqFψ_pos]
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hP_sq2
  -- Finally apply `hPlip` between `θ_lo` and `θ_hi`!
  have hP_jump : sqrtU T (P θ_hi) - sqrtU T (P θ_lo) ≤ 2 * r * sqrtU T (F ψB) := by
    have h1 := (abs_sub_le_iff.mp (hPlip θ_lo θ_hi)).1
    have htri : |θ_hi - θ_lo| ≤ |ψB - θ_lo| + |ψB - θ_hi| := by
      have heq : θ_hi - θ_lo = (ψB - θ_lo) - (ψB - θ_hi) := by ring
      rw [heq]; exact abs_sub _ _
    have hmul := mul_le_mul_of_nonneg_left htri (sqrtU_nonneg T (5 * η))
    linarith only [h1, hmul, h5_dist_lo, h5_dist_hi]
  -- `(3/4 - 1/2) √F(ψB) = (1/4) √F(ψB) ≤ 2 r √F(ψB) < (2/100) √F(ψB)`, contradiction!
  nlinarith only [hP_hi_lb, hP_lo_ub, hP_jump, hr_lt, hsqFψ_pos]

/-! ### Part 2: Trig Helpers on `[-1/4, 1/4]` Over Every `T : UltraTree` -/

private lemma cosU_ge_nine_tenths : (T : UltraTree) → ∀ θ : T.carrier,
    |θ| ≤ (1 / 4 : T.carrier) → (9 / 10 : T.carrier) ≤ cosU T θ
  | .real, θ, hθ => by
      let x : ℝ := θ
      have hx : |x| ≤ (1 / 4 : ℝ) := hθ
      have h1 : (1 : ℝ) - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
      have hsq : x ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      change (9 / 10 : ℝ) ≤ Real.cos x
      linarith
  | .ultra F U, θ, hθ => by
      obtain ⟨fθ, rfl⟩ := exists_mkU θ
      have hθ' : ∀ᶠ n in (U : Filter ℕ), |fθ n| ≤ (1 / 4 : (F n).carrier) := by
        simpa only [mkU_abs, mkU_one, mkU_ofNat, mkU_div, mkU_le_iff] using hθ
      simp only [cosU_ultra, mkU_ofNat, mkU_div, mkU_le_iff]
      exact hθ'.mono fun n hn => cosU_ge_nine_tenths (F n) (fθ n) hn

private lemma cosU_quarter_le (T : UltraTree) :
    cosU T (1 / 4 : T.carrier) ≤ (98 / 100 : T.carrier) := by
  have hreal : Real.cos (1 / 4 : ℝ) ≤ (98 / 100 : ℝ) := by
    have hs : (1 / 4 : ℝ) - (1 / 4 : ℝ) ^ 3 / 6 < Real.sin (1 / 4) :=
      Real.sin_gt_sub_cube (by norm_num)
    have hs' : (24 / 100 : ℝ) < Real.sin (1 / 4) := by linarith
    have hsc : Real.sin (1 / 4) ^ 2 + Real.cos (1 / 4) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    nlinarith only [hs', hsc]
  have h1 : (1 / 4 : T.carrier) = ofReal T (1 / 4 : ℝ) := by rw [map_div₀, map_one, map_ofNat]
  have h2 : (98 / 100 : T.carrier) = ofReal T (98 / 100 : ℝ) := by
    rw [map_div₀, map_ofNat, map_ofNat]
  rw [h1, h2]
  change lift1 Real.cos T (ofReal T (1 / 4 : ℝ)) ≤ ofReal T (98 / 100 : ℝ)
  rw [lift1_ofReal, ofReal_le_iff]
  exact hreal

private lemma abs_sinU_ge_half : (T : UltraTree) → ∀ θ : T.carrier,
    |θ| ≤ (1 : T.carrier) → |θ| / 2 ≤ |sinU T θ|
  | .real, θ, hθ => by
      let x : ℝ := θ
      have hx : |x| ≤ (1 : ℝ) := hθ
      change |x| / 2 ≤ |Real.sin x|
      by_cases h0 : (0 : ℝ) ≤ x
      · rw [abs_of_nonneg h0] at hx ⊢
        by_cases hzero : x = 0
        · simp [hzero]
        · have hpos : 0 < x := lt_of_le_of_ne h0 (Ne.symm hzero)
          have hgt : x - x ^ 3 / 6 < Real.sin x := Real.sin_gt_sub_cube hpos
          have hnn : 0 ≤ Real.sin x :=
            Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_gt_three])
          rw [abs_of_nonneg hnn]
          nlinarith only [hgt, hpos, hx, sq_nonneg x]
      · have hneg : x < 0 := lt_of_not_ge h0
        have hpos : 0 < -x := by linarith
        rw [abs_of_neg hneg] at hx ⊢
        have hgt : (-x) - (-x) ^ 3 / 6 < Real.sin (-x) := Real.sin_gt_sub_cube hpos
        have hnn : 0 ≤ Real.sin (-x) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hpos.le (by linarith [Real.pi_gt_three])
        rw [← abs_neg (Real.sin x), ← Real.sin_neg, abs_of_nonneg hnn]
        nlinarith only [hgt, hpos, hx, sq_nonneg x]
  | .ultra F U, θ, hθ => by
      obtain ⟨fθ, rfl⟩ := exists_mkU θ
      have hθ' : ∀ᶠ n in (U : Filter ℕ), |fθ n| ≤ (1 : (F n).carrier) := by
        simpa only [mkU_abs, mkU_one, mkU_le_iff] using hθ
      simp only [sinU_ultra, mkU_abs, mkU_ofNat, mkU_div, mkU_le_iff]
      exact hθ'.mono fun n hn => abs_sinU_ge_half (F n) (fθ n) hn

/-! ### Part 3: Full-Diameter Inner Chord Basin (`lem:chord_basin`) and Outer Slab Wedge -/

set_option maxHeartbeats 800000 in
/-- Full-diameter inner quadratic bound (`lem:chord_basin` for `st(E_-) = [-1, 1] × {0}`):
if `E_- ⊆ B²_T` has infinitesimal area and `1 - δ ≤ h_{E_-}(±1, 0)` with infinitesimal `δ ≥ 0`,
then there is an interior minimizer `θ_* ∈ (-1/4, 1/4)` of `1 - h_{E_-}(θ)` with
`1 - h_{E_-}(θ) ≥ (1/8) (θ - θ_*)²` on all `|θ| ≤ 1/4`. -/
theorem lem_3_6_chord_basin_full_diam {T : UltraTree} (E : ShapeEllipseU T)
    (hEB : E.toSet ⊆ unitDisk2DU T)
    (hArea : IsInfinitesimal E.area)
    {δ : T.carrier} (hδ0 : 0 ≤ δ) (hδ : IsInfinitesimal δ)
    (hR : 1 - δ ≤ E.supportFn (1, 0)) (hL : 1 - δ ≤ E.supportFn (-1, 0)) :
    ∃ θ_star : T.carrier, |θ_star| < (1 / 4 : T.carrier) ∧
      ∀ θ : T.carrier, |θ| ≤ (1 / 4 : T.carrier) →
        (1 / 8 : T.carrier) * (θ - θ_star) ^ 2 ≤ 1 - E.supportTheta θ := by
  -- Extract bounds on `cx, cy, s11, s12, s22, det`
  have hsup_le1 : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 → E.supportFn u ≤ 1 := by
    intro u hu
    have hsub : E.toSet ⊆ (unitDisk T).toSet := by rwa [unitDisk_toSet]
    have h := (subset_iff_supportFn_le T E (unitDisk T)).mp hsub u
    simpa [unitDisk, supportFn, halfWidth, quadForm, hu, sqrtU_one] using h
  have hR_le : E.supportFn (1, 0) ≤ 1 := hsup_le1 (1, 0) (by ring)
  have hL_le : E.supportFn (-1, 0) ≤ 1 := hsup_le1 (-1, 0) (by ring)
  have hR_eq : E.supportFn (1, 0) = E.cx + sqrtU T E.s11 := by
    simp [supportFn, halfWidth, quadForm]
  have hL_eq : E.supportFn (-1, 0) = -E.cx + sqrtU T E.s11 := by
    simp [supportFn, halfWidth, quadForm]
  have hw1_lb : 1 - δ ≤ sqrtU T E.s11 := by linarith
  have hw1_ub : sqrtU T E.s11 ≤ 1 := by linarith
  have hcx_abs : |E.cx| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
  -- `δ < 1/1000`
  have hδ_sm : δ < (1 / 1000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hδ) (1 / 1000) (by norm_num)
    rw [abs_of_nonneg hδ0] at h
    have hc : ofReal T (1 / 1000 : ℝ) = (1 / 1000 : T.carrier) := by rw [map_div₀, map_one, map_ofNat]
    linarith
  -- `det` is infinitesimal (`E.area = π √det`)
  have hdet_sm : E.det < (1 / 10000 : T.carrier) := by
    have hpi : (3 : T.carrier) < piU T := by
      have : ofReal T 3 < ofReal T Real.pi := (ofReal_lt_iff T).2 Real.pi_gt_three
      simpa [piU, map_ofNat] using this
    have hA_sm : E.area < (1 / 100 : T.carrier) := by
      have h := (isInfinitesimal_iff_lt.mp hArea) (1 / 100) (by norm_num)
      rw [abs_of_pos E.area_pos] at h
      have hc : ofReal T (1 / 100 : ℝ) = (1 / 100 : T.carrier) := by rw [map_div₀, map_one, map_ofNat]
      linarith
    have hsd : sqrtU T E.det < (1 / 100 : T.carrier) := by
      have hAe : E.area = piU T * sqrtU T E.det := rfl
      nlinarith only [hA_sm, hpi, hAe, sqrtU_nonneg T E.det]
    have hsq := mul_self_lt_mul_self (sqrtU_nonneg T E.det) hsd
    rw [← sq, sqrtU_sq T E.det_pos.le] at hsq
    nlinarith only [hsq]
  -- Support points at `(1, 0)` and `(-1, 0)` lie in `B²_T`, bounding `cy` and `s12`
  obtain ⟨pR, hpR_mem, hpR_dot⟩ := exists_support_point T E (u := (1, 0)) (by norm_num)
  have hpRx : 1 - δ ≤ pR.1 := by have : pR.1 * 1 + pR.2 * 0 = E.supportFn (1, 0) := hpR_dot; linarith
  have hpR_disk := hEB hpR_mem
  simp only [unitDisk2DU, Set.mem_ofPred_eq] at hpR_disk
  have hpRy_sq : pR.2 ^ 2 ≤ 2 * δ := by nlinarith only [hpRx, hpR_disk, hδ0, hδ_sm]
  -- Center `(cx, cy) ∈ E.toSet` is midpoint of extreme points; also `(cx + √s11, cy + s12/√s11) ∈ B²_T`
  -- Directly bound `s22` and `|s12|` via `det = s11 s22 - s12²` and `s11 ≥ (1 - δ)²`:
  -- Wait: test `(0, 1)` and `(0, -1)`! Wait: `s22` could be large if `s12` is large!
  -- Rule out large `s12`: `pR` is the UNIQUE support point at `(1, 0)`, namely `(cx + √s11, cy + s12/√s11)`!
  have hpR_eq : pR.1 = E.cx + sqrtU T E.s11 ∧ pR.2 = E.cy + E.s12 / sqrtU T E.s11 := by
    have hx : pR.1 = E.cx + sqrtU T E.s11 := by
      have : pR.1 * 1 + pR.2 * 0 = E.supportFn (1, 0) := hpR_dot
      linarith [hR_eq]
    refine ⟨hx, ?_⟩
    simp only [toSet, ellipseSetU, Set.mem_ofPred_eq] at hpR_mem
    have hpR_mul : E.s22 * (pR.1 - E.cx) ^ 2 - 2 * E.s12 * (pR.1 - E.cx) * (pR.2 - E.cy) +
        E.s11 * (pR.2 - E.cy) ^ 2 ≤ E.det := by
      have hm := mul_le_mul_of_nonneg_left hpR_mem E.det_pos.le
      have hid : E.det * (E.s22 / E.det * (pR.1 - E.cx) ^ 2 +
          2 * (-E.s12 / E.det) * (pR.1 - E.cx) * (pR.2 - E.cy) +
          E.s11 / E.det * (pR.2 - E.cy) ^ 2) =
          E.s22 * (pR.1 - E.cx) ^ 2 - 2 * E.s12 * (pR.1 - E.cx) * (pR.2 - E.cy) +
          E.s11 * (pR.2 - E.cy) ^ 2 := by field_simp [E.det_pos.ne']; ring
      linarith
    have hs11 : (sqrtU T E.s11) ^ 2 = E.s11 := sqrtU_sq T E.hs11.le
    have hsq_le : (E.s11 * (pR.2 - E.cy) - E.s12 * sqrtU T E.s11) ^ 2 ≤ 0 := by
      have hdet_eq : E.det = E.s11 * E.s22 - E.s12 ^ 2 := rfl
      have hid : (E.s11 * (pR.2 - E.cy) - E.s12 * sqrtU T E.s11) ^ 2 =
          E.s11 * ((E.s22 * (pR.1 - E.cx) ^ 2 - 2 * E.s12 * (pR.1 - E.cx) * (pR.2 - E.cy) +
            E.s11 * (pR.2 - E.cy) ^ 2) - (E.s11 * E.s22 - E.s12 ^ 2)) := by
        rw [hx]; have : E.cx + sqrtU T E.s11 - E.cx = sqrtU T E.s11 := by ring
        rw [this]; linear_combination -E.s11 * E.s22 * hs11 + E.s12 ^ 2 * hs11
      have hmul : E.s11 * ((E.s22 * (pR.1 - E.cx) ^ 2 - 2 * E.s12 * (pR.1 - E.cx) * (pR.2 - E.cy) +
          E.s11 * (pR.2 - E.cy) ^ 2) - (E.s11 * E.s22 - E.s12 ^ 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos E.hs11.le (by linarith)
      linarith
    have h0 : E.s11 * (pR.2 - E.cy) - E.s12 * sqrtU T E.s11 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
    have hw_pos : 0 < sqrtU T E.s11 := sqrtU_pos T E.hs11
    have hmul : sqrtU T E.s11 * (pR.2 - (E.cy + E.s12 / sqrtU T E.s11)) = 0 := by
      have h1 : sqrtU T E.s11 * (sqrtU T E.s11 * (pR.2 - (E.cy + E.s12 / sqrtU T E.s11))) =
          E.s11 * (pR.2 - E.cy) - E.s12 * sqrtU T E.s11 := by
        field_simp [hw_pos.ne']; linear_combination (pR.2 - E.cy) * hs11
      have h2 : sqrtU T E.s11 * (sqrtU T E.s11 * (pR.2 - (E.cy + E.s12 / sqrtU T E.s11))) = 0 := by
        linarith
      exact (mul_eq_zero.mp h2).resolve_left hw_pos.ne'
    have hdiff := (mul_eq_zero.mp hmul).resolve_left hw_pos.ne'
    linarith
  obtain ⟨pL, hpL_mem, hpL_dot⟩ := exists_support_point T E (u := (-1, 0)) (by norm_num)
  have hpLx : pL.1 ≤ -(1 - δ) := by have : pL.1 * (-1) + pL.2 * 0 = E.supportFn (-1, 0) := hpL_dot; linarith
  have hpL_disk := hEB hpL_mem
  simp only [unitDisk2DU, Set.mem_ofPred_eq] at hpL_disk
  have hpLy_sq : pL.2 ^ 2 ≤ 2 * δ := by nlinarith only [hpLx, hpL_disk, hδ0, hδ_sm]
  have hpL_eq : pL.1 = E.cx - sqrtU T E.s11 ∧ pL.2 = E.cy - E.s12 / sqrtU T E.s11 := by
    have hx : pL.1 = E.cx - sqrtU T E.s11 := by
      have : pL.1 * (-1) + pL.2 * 0 = E.supportFn (-1, 0) := hpL_dot
      linarith [hL_eq]
    refine ⟨hx, ?_⟩
    simp only [toSet, ellipseSetU, Set.mem_ofPred_eq] at hpL_mem
    have hpL_mul : E.s22 * (pL.1 - E.cx) ^ 2 - 2 * E.s12 * (pL.1 - E.cx) * (pL.2 - E.cy) +
        E.s11 * (pL.2 - E.cy) ^ 2 ≤ E.det := by
      have hm := mul_le_mul_of_nonneg_left hpL_mem E.det_pos.le
      have hid : E.det * (E.s22 / E.det * (pL.1 - E.cx) ^ 2 +
          2 * (-E.s12 / E.det) * (pL.1 - E.cx) * (pL.2 - E.cy) +
          E.s11 / E.det * (pL.2 - E.cy) ^ 2) =
          E.s22 * (pL.1 - E.cx) ^ 2 - 2 * E.s12 * (pL.1 - E.cx) * (pL.2 - E.cy) +
          E.s11 * (pL.2 - E.cy) ^ 2 := by field_simp [E.det_pos.ne']; ring
      linarith
    have hs11 : (sqrtU T E.s11) ^ 2 = E.s11 := sqrtU_sq T E.hs11.le
    have hsq_le : (E.s11 * (pL.2 - E.cy) + E.s12 * sqrtU T E.s11) ^ 2 ≤ 0 := by
      have hdet_eq : E.det = E.s11 * E.s22 - E.s12 ^ 2 := rfl
      have hid : (E.s11 * (pL.2 - E.cy) + E.s12 * sqrtU T E.s11) ^ 2 =
          E.s11 * ((E.s22 * (pL.1 - E.cx) ^ 2 - 2 * E.s12 * (pL.1 - E.cx) * (pL.2 - E.cy) +
            E.s11 * (pL.2 - E.cy) ^ 2) - (E.s11 * E.s22 - E.s12 ^ 2)) := by
        rw [hx]; have : E.cx - sqrtU T E.s11 - E.cx = -sqrtU T E.s11 := by ring
        rw [this]; linear_combination -E.s11 * E.s22 * hs11 + E.s12 ^ 2 * hs11
      have hmul : E.s11 * ((E.s22 * (pL.1 - E.cx) ^ 2 - 2 * E.s12 * (pL.1 - E.cx) * (pL.2 - E.cy) +
          E.s11 * (pL.2 - E.cy) ^ 2) - (E.s11 * E.s22 - E.s12 ^ 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos E.hs11.le (by linarith)
      linarith
    have h0 : E.s11 * (pL.2 - E.cy) + E.s12 * sqrtU T E.s11 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
    have hw_pos : 0 < sqrtU T E.s11 := sqrtU_pos T E.hs11
    have hmul : sqrtU T E.s11 * (pL.2 - (E.cy - E.s12 / sqrtU T E.s11)) = 0 := by
      have h1 : sqrtU T E.s11 * (sqrtU T E.s11 * (pL.2 - (E.cy - E.s12 / sqrtU T E.s11))) =
          E.s11 * (pL.2 - E.cy) + E.s12 * sqrtU T E.s11 := by
        field_simp [hw_pos.ne']; linear_combination (pL.2 - E.cy) * hs11
      have h2 : sqrtU T E.s11 * (sqrtU T E.s11 * (pL.2 - (E.cy - E.s12 / sqrtU T E.s11))) = 0 := by
        linarith
      exact (mul_eq_zero.mp h2).resolve_left hw_pos.ne'
    have hdiff := (mul_eq_zero.mp hmul).resolve_left hw_pos.ne'
    linarith
  -- From `pR.2² ≤ 2δ` and `pL.2² ≤ 2δ`: `|cy| ≤ 1/20` and `|s12| ≤ 1/20` and `s22 ≤ 1/20`!
  have hcy_sq : E.cy ^ 2 ≤ 2 * δ := by
    have : (2 * E.cy) ^ 2 ≤ 2 * (pR.2 ^ 2 + pL.2 ^ 2) := by
      have heq : 2 * E.cy = pR.2 + pL.2 := by linarith [hpR_eq.2, hpL_eq.2]
      rw [heq]; nlinarith [sq_nonneg (pR.2 - pL.2)]
    linarith
  have hs12_div_sq : (E.s12 / sqrtU T E.s11) ^ 2 ≤ 2 * δ := by
    have : (2 * (E.s12 / sqrtU T E.s11)) ^ 2 ≤ 2 * (pR.2 ^ 2 + pL.2 ^ 2) := by
      have heq : 2 * (E.s12 / sqrtU T E.s11) = pR.2 - pL.2 := by linarith [hpR_eq.2, hpL_eq.2]
      rw [heq]; nlinarith [sq_nonneg (pR.2 + pL.2)]
    linarith
  have hs11_lb : (99 / 100 : T.carrier) ≤ E.s11 := by
    have h1 := mul_self_le_mul_self (by linarith) hw1_lb
    rw [← sq, ← sq, sqrtU_sq T E.hs11.le] at h1
    nlinarith only [h1, hδ0, hδ_sm]
  have hs11_ub : E.s11 ≤ 1 := by
    have h1 := mul_self_le_mul_self (sqrtU_nonneg T E.s11) hw1_ub
    rw [← sq, ← sq, sqrtU_sq T E.hs11.le] at h1
    linarith
  have hs12_abs : |E.s12| ≤ (1 / 20 : T.carrier) := by
    have h1 : E.s12 ^ 2 ≤ 2 * δ * E.s11 := by
      have hmul := mul_le_mul_of_nonneg_right hs12_div_sq E.hs11.le
      have hid : (E.s12 / sqrtU T E.s11) ^ 2 * E.s11 = E.s12 ^ 2 := by
        rw [div_pow, sqrtU_sq T E.hs11.le]; field_simp [E.hs11.ne']
      linarith
    have hsq : |E.s12| ^ 2 ≤ (1 / 20 : T.carrier) ^ 2 := by
      rw [sq_abs]; nlinarith only [h1, hs11_ub, hδ0, hδ_sm]
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) hsq
  have hcy_abs : |E.cy| ≤ (1 / 20 : T.carrier) := by
    have hsq : |E.cy| ^ 2 ≤ (1 / 20 : T.carrier) ^ 2 := by
      rw [sq_abs]; linarith only [hcy_sq, hδ_sm]
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) hsq
  have hs22_ub : E.s22 ≤ (1 / 20 : T.carrier) := by
    have hdet_eq : E.s11 * E.s22 = E.det + E.s12 ^ 2 := by simp only [det]; ring
    have hs12_sq : E.s12 ^ 2 ≤ (1 / 400 : T.carrier) := by
      have := pow_le_pow_left₀ (abs_nonneg E.s12) hs12_abs 2
      rw [sq_abs] at this; linarith
    nlinarith only [hdet_eq, hdet_sm, hs12_sq, hs11_lb, E.s22_pos]
  -- Now on `[-1/4, 1/4]`, show `(1 - h_E)''(θ) = h_E(θ) - R_E(θ) ≥ 1/4`!
  have hd2_lb : ∀ θ : T.carrier, |θ| ≤ (1 / 4 : T.carrier) →
      (1 / 4 : T.carrier) ≤ (unitDisk T).supportDeriv2 θ - E.supportDeriv2 θ := by
    intro θ hθ
    have hcos : (9 / 10 : T.carrier) ≤ cosU T θ := cosU_ge_nine_tenths T θ hθ
    have hcos_le : cosU T θ ≤ 1 := by
      have := cosU_sq_add_sinU_sq T θ
      nlinarith only [this, sq_nonneg (sinU T θ), sq_nonneg (cosU T θ - 1)]
    have hsin : |sinU T θ| ≤ (1 / 4 : T.carrier) := le_trans (abs_sinU_le T θ) hθ
    have hq_lb : (1 / 2 : T.carrier) ≤ E.quadForm (cosU T θ, sinU T θ) := by
      simp only [quadForm]
      have h1 : (99 / 100 : T.carrier) * (9 / 10 : T.carrier) ^ 2 ≤ E.s11 * cosU T θ ^ 2 := by
        have hc2 : (9 / 10 : T.carrier) ^ 2 ≤ cosU T θ ^ 2 := by nlinarith only [hcos]
        nlinarith only [hs11_lb, hc2]
      have h2 : -(1 / 20 : T.carrier) * 1 * (1 / 4 : T.carrier) ≤ E.s12 * cosU T θ * sinU T θ := by
        have habs : |E.s12 * cosU T θ * sinU T θ| ≤ (1 / 20 : T.carrier) * 1 * (1 / 4 : T.carrier) := by
          rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < cosU T θ)]
          have h12c : |E.s12| * cosU T θ ≤ (1 / 20 : T.carrier) * 1 := by nlinarith only [hs12_abs, hcos_le, hcos]
          nlinarith only [h12c, hsin, abs_nonneg (sinU T θ)]
        linarith [(abs_le.mp habs).1]
      have h3 : 0 ≤ E.s22 * sinU T θ ^ 2 := mul_nonneg E.s22_pos.le (sq_nonneg _)
      linarith
    have hw_lb : (1 / 2 : T.carrier) ≤ E.halfWidth (cosU T θ, sinU T θ) := by
      have hsq : ((1 / 2 : T.carrier)) ^ 2 ≤ E.quadForm (cosU T θ, sinU T θ) := by linarith
      have h := sqrtU_le_sqrtU T hsq
      rw [sqrtU_sq_eq_abs, abs_of_pos (by norm_num : (0 : T.carrier) < 1 / 2)] at h
      exact h
    have hR_ub : E.curvRadius θ ≤ (1 / 100 : T.carrier) := by
      unfold curvRadius
      have hw3 : (1 / 8 : T.carrier) ≤ (E.halfWidth (cosU T θ, sinU T θ)) ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : T.carrier) ≤ 1 / 2) hw_lb 3
        linarith
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hh_lb : (4 / 10 : T.carrier) ≤ E.supportTheta θ := by
      simp only [supportTheta, supportFn]
      have hcx_t : -(1 / 1000 : T.carrier) ≤ E.cx * cosU T θ := by
        have := (abs_le.mp hcx_abs).1
        nlinarith only [this, hcos, hcos_le, hδ_sm]
      have hcy_t : -(1 / 80 : T.carrier) ≤ E.cy * sinU T θ := by
        have habs : |E.cy * sinU T θ| ≤ (1 / 20 : T.carrier) * (1 / 4 : T.carrier) := by
          rw [abs_mul]; nlinarith only [hcy_abs, hsin, abs_nonneg (sinU T θ)]
        have := (abs_le.mp habs).1; linarith
      linarith
    have hud2 : (unitDisk T).supportDeriv2 θ = 0 := unitDisk_supportDeriv2 T θ
    rw [hud2]; unfold supportDeriv2; linarith
  -- Global minimizer `θ_star` of `1 - h_E(θ)` on `[-1/4, 1/4]`
  obtain ⟨θ_star, hlo, hhi, hmin, hstat⟩ :=
    exists_min_supportDiffU T E (unitDisk T) (a := -(1 / 4 : T.carrier)) (b := (1 / 4 : T.carrier)) (by norm_num)
  have hu_sup : ∀ θ, (unitDisk T).supportTheta θ = 1 := unitDisk_supportTheta T
  -- Show `θ_star` is strictly interior (`|θ_star| < 1/4`) by comparing `0` vs `±1/4`
  have hval0 : (unitDisk T).supportTheta 0 - E.supportTheta 0 ≤ δ := by
    rw [hu_sup 0]
    have h0 : E.supportTheta 0 = E.supportFn (1, 0) := by
      unfold supportTheta; rw [cosU_zero, sinU_zero]
    rw [h0]; linarith
  have hval_end : ∀ s : T.carrier, s = 1 / 4 ∨ s = -(1 / 4) →
      (1 / 100 : T.carrier) < (unitDisk T).supportTheta s - E.supportTheta s := by
    intro s hs
    rw [hu_sup s]
    have hcos_s : cosU T s ≤ (98 / 100 : T.carrier) := by
      rcases hs with rfl | rfl
      · exact cosU_quarter_le T
      · rw [cosU_neg]; exact cosU_quarter_le T
    have hsin_s : |sinU T s| ≤ (1 / 4 : T.carrier) := by
      have : |s| ≤ (1 / 4 : T.carrier) := by rcases hs with rfl | rfl <;> norm_num
      exact le_trans (abs_sinU_le T s) this
    -- `w_E(s) ≤ √(s11 cos² + 2 |s12| |sin| + s22 sin²) ≤ 0.985`? Even easier:
    -- `w_E(s) = √(s11 cos² s + 2 s12 cos s sin s + s22 sin² s)` with `s11 ≤ 1`, `cos s ≤ 0.98`,
    -- `|s12| ≤ 1/20` isn't tight enough for `0.98` — use `2 * δ < 1/500`, so `|s12|, |cy|, s22 ≤ 1/100`?
    -- Better: `h_E(s) = cx cos s + cy sin s + √(s11 cos² s + 2 s12 cos s sin s + s22 sin² s)`
    -- Use `hcy_sq ≤ 2δ < 1/500`, `hs12_div_sq ≤ 2δ < 1/500`, `hdet_sm < 1/10000` -> `|cy| ≤ 1/20` (Wait: `1/20 * 1/4 = 0.0125`),
    -- actually `2 * δ < 2/1000 = 1/500 < (1/22)²`, let's use `δ < 1/100000` so `|cy|, |s12|, s22 ≤ 1/200`!
    have hδ_tiny : δ < (1 / 100000 : T.carrier) := by
      have h := (isInfinitesimal_iff_lt.mp hδ) (1 / 100000) (by norm_num)
      rw [abs_of_nonneg hδ0] at h
      have hc : ofReal T (1 / 100000 : ℝ) = (1 / 100000 : T.carrier) := by
        rw [map_div₀, map_one, map_ofNat]
      linarith
    have hcy_t : |E.cy| ≤ (1 / 200 : T.carrier) := by
      have hsq : |E.cy| ^ 2 ≤ (1 / 200 : T.carrier) ^ 2 := by rw [sq_abs]; linarith only [hcy_sq, hδ_tiny]
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) hsq
    have hs12_t : |E.s12| ≤ (1 / 200 : T.carrier) := by
      have h1 : E.s12 ^ 2 ≤ 2 * δ * E.s11 := by
        have hmul := mul_le_mul_of_nonneg_right hs12_div_sq E.hs11.le
        have hid : (E.s12 / sqrtU T E.s11) ^ 2 * E.s11 = E.s12 ^ 2 := by
          rw [div_pow, sqrtU_sq T E.hs11.le]; field_simp [E.hs11.ne']
        linarith
      have hsq : |E.s12| ^ 2 ≤ (1 / 200 : T.carrier) ^ 2 := by
        rw [sq_abs]; nlinarith only [h1, hs11_ub, hδ0, hδ_tiny]
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) hsq
    have hs22_t : E.s22 ≤ (1 / 200 : T.carrier) := by
      have hdet_eq : E.s11 * E.s22 = E.det + E.s12 ^ 2 := by simp only [det]; ring
      have hs12_sq : E.s12 ^ 2 ≤ (1 / 40000 : T.carrier) := by
        have := pow_le_pow_left₀ (abs_nonneg E.s12) hs12_t 2; rw [sq_abs] at this; linarith
      nlinarith only [hdet_eq, hdet_sm, hs12_sq, hs11_lb, E.s22_pos]
    have hcos_pos : 0 < cosU T s := by
      have : |s| ≤ (1 / 4 : T.carrier) := by rcases hs with rfl | rfl <;> norm_num
      linarith [cosU_ge_nine_tenths T s this]
    have hq_ub : E.quadForm (cosU T s, sinU T s) ≤ (985 / 1000 : T.carrier) ^ 2 := by
      simp only [quadForm]
      have h1 : E.s11 * cosU T s ^ 2 ≤ (98 / 100 : T.carrier) ^ 2 := by
        have hc2 : cosU T s ^ 2 ≤ (98 / 100 : T.carrier) ^ 2 := by nlinarith only [hcos_pos, hcos_s]
        nlinarith only [hs11_ub, E.hs11, hc2]
      have h2 : E.s12 * cosU T s * sinU T s ≤ (1 / 800 : T.carrier) := by
        have habs : |E.s12 * cosU T s * sinU T s| ≤ (1 / 200 : T.carrier) * 1 * (1 / 4 : T.carrier) := by
          rw [abs_mul, abs_mul, abs_of_pos hcos_pos]
          have h12c : |E.s12| * cosU T s ≤ (1 / 200 : T.carrier) * 1 := by
            nlinarith only [hs12_t, hcos_s, hcos_pos]
          nlinarith only [h12c, hsin_s, abs_nonneg (sinU T s)]
        have := (abs_le.mp habs).2; linarith
      have h3 : E.s22 * sinU T s ^ 2 ≤ (1 / 3200 : T.carrier) := by
        have hs2 : sinU T s ^ 2 ≤ (1 / 16 : T.carrier) := by
          have := pow_le_pow_left₀ (abs_nonneg _) hsin_s 2; rw [sq_abs] at this; linarith
        nlinarith only [hs22_t, E.s22_pos, hs2]
      linarith
    have hw_ub : E.halfWidth (cosU T s, sinU T s) ≤ (985 / 1000 : T.carrier) := by
      have h := sqrtU_le_sqrtU T hq_ub
      rw [sqrtU_sq_eq_abs, abs_of_pos (by norm_num : (0 : T.carrier) < 985 / 1000)] at h
      exact h
    have hcx_ub : E.cx * cosU T s ≤ (1 / 1000 : T.carrier) := by
      have := (abs_le.mp hcx_abs).2; nlinarith only [this, hcos_pos, hcos_s, hδ_sm]
    have hcy_ub : E.cy * sinU T s ≤ (1 / 800 : T.carrier) := by
      have habs : |E.cy * sinU T s| ≤ (1 / 200 : T.carrier) * (1 / 4 : T.carrier) := by
        rw [abs_mul]; nlinarith only [hcy_t, hsin_s, abs_nonneg (sinU T s)]
      have := (abs_le.mp habs).2; linarith
    simp only [supportTheta, supportFn]
    linarith
  have hlo_lt : -(1 / 4 : T.carrier) < θ_star := by
    apply lt_of_le_of_ne hlo
    intro heq
    have hm := hmin 0 (by norm_num) (by norm_num)
    have he := hval_end (-(1 / 4)) (Or.inr rfl)
    rw [← heq] at hm; linarith
  have hhi_lt : θ_star < (1 / 4 : T.carrier) := by
    apply lt_of_le_of_ne hhi
    intro heq
    have hm := hmin 0 (by norm_num) (by norm_num)
    have he := hval_end (1 / 4) (Or.inl rfl)
    rw [heq] at hm; linarith
  have hderiv0 : (unitDisk T).supportDeriv1 θ_star - E.supportDeriv1 θ_star = 0 :=
    hstat hlo_lt hhi_lt
  -- Apply `taylor2_boundsU` on `[-1/4, 1/4]`!
  refine ⟨θ_star, abs_lt.mpr ⟨hlo_lt, hhi_lt⟩, fun θ hθ => ?_⟩
  have hM_bd : ∃ M : T.carrier, ∀ φ : T.carrier, -(1 / 4 : T.carrier) ≤ φ → φ ≤ (1 / 4 : T.carrier) →
      (1 / 4 : T.carrier) ≤ (unitDisk T).supportDeriv2 φ - E.supportDeriv2 φ ∧
      (unitDisk T).supportDeriv2 φ - E.supportDeriv2 φ ≤ M := by
    refine ⟨10, fun φ h1 h2 => ⟨hd2_lb φ (abs_le.mpr ⟨h1, h2⟩), ?_⟩⟩
    have hud2 : (unitDisk T).supportDeriv2 φ = 0 := unitDisk_supportDeriv2 T φ
    rw [hud2]; unfold supportDeriv2
    have hRnn : 0 ≤ E.curvRadius φ := div_nonneg E.det_pos.le (pow_nonneg (sqrtU_nonneg T _) 3)
    have hh_le : E.supportTheta φ ≤ 1 := hsup_le1 (cosU T φ, sinU T φ) (cosU_sq_add_sinU_sq T φ)
    linarith
  obtain ⟨M, hM⟩ := hM_bd
  have htay := (taylor2_boundsU T E (unitDisk T) hM hlo hhi (abs_le.mp hθ).1 (abs_le.mp hθ).2).1
  dsimp only at htay
  rw [hderiv0, zero_mul, add_zero] at htay
  have hmin_nn : 0 ≤ (unitDisk T).supportTheta θ_star - E.supportTheta θ_star := by
    rw [hu_sup θ_star]
    have hle : E.supportTheta θ_star ≤ 1 :=
      hsup_le1 (cosU T θ_star, sinU T θ_star) (cosU_sq_add_sinU_sq T θ_star)
    linarith
  rw [hu_sup θ] at htay
  linarith

set_option maxHeartbeats 1200000 in
/-- Outer slab quadratic bound (for `thm_3_6_nonosc_full_diam` / `thm:branchM1`):
if `E₀ ⊆ Ehi`, `E₀.nearDisk η` (`IsInfinitesimal η`), `IsInfinite Ehi.area`, `1/2 ≤ E₀.muMax Ehi`,
and `Ehi.supportTheta ψ_B ≤ 2` at some `ψ_B` with `|ψ_B| ≤ 1/8`, then there exists `θ_+ ∈ (-1/4, 1/4)`
such that `Ehi.supportTheta θ - E₀.supportTheta θ ≥ (θ - θ_+)²` on all `|θ| ≤ 1/4`. -/
theorem outer_slab_quadratic_bound {T : UltraTree} (E₀ Ehi : ShapeEllipseU T)
    {η : T.carrier} (hη0 : 0 ≤ η) (hη_inf : IsInfinitesimal η)
    (h0B : E₀.toSet ⊆ unitDisk2DU T) (hnd0 : E₀.nearDisk η)
    (hsub : E₀.toSet ⊆ Ehi.toSet)
    (hInfArea : IsInfinite Ehi.area)
    (hMu : (1 / 2 : T.carrier) ≤ E₀.muMax Ehi)
    {ψB : T.carrier} (hψB_abs : |ψB| ≤ (1 / 8 : T.carrier))
    (hψB_fin : Ehi.supportTheta ψB ≤ 2) :
    ∃ θ_hi : T.carrier, |θ_hi| < (1 / 4 : T.carrier) ∧
      ∀ θ : T.carrier, |θ| ≤ (1 / 4 : T.carrier) →
        (1 : T.carrier) * (θ - θ_hi) ^ 2 ≤ Ehi.supportTheta θ - E₀.supportTheta θ := by
  have hη20 : η ≤ (1 / 20 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hη_inf) (1 / 20) (by norm_num)
    rw [abs_of_nonneg hη0] at h
    have hc : ofReal T (1 / 20 : ℝ) = (1 / 20 : T.carrier) := by rw [map_div₀, map_one, map_ofNat]
    linarith
  -- Step 1: `aMin Ehi ≤ 3` and `aMax Ehi` is infinite!
  have haMin_le : Ehi.aMin ≤ 3 := by
    obtain ⟨u, hu, hmu_eq⟩ := exists_unit_halfWidth_div_eq_muMax T E₀ Ehi
    have hw0_le : E₀.halfWidth u ≤ 1 := by
      have hsub' : E₀.toSet ⊆ (unitDisk T).toSet := by rwa [unitDisk_toSet]
      have := subset_halfWidth_le hsub' u
      simpa [unitDisk, halfWidth, quadForm, hu, sqrtU_one] using this
    -- `aMin Ehi ≤ Ehi.halfWidth u` for every unit `u`
    obtain ⟨ψ, hax⟩ := exists_principal_angle_decomp Ehi
    have hw_ge_aMin : Ehi.aMin ≤ Ehi.halfWidth u := by
      obtain ⟨α, hcos, hsin⟩ := exists_cosU_sinU T u hu
      have hq := hax α
      have hu_eq : u = (cosU T α, sinU T α) := Prod.ext hcos.symm hsin.symm
      rw [hu_eq]; unfold halfWidth
      have hlb : Ehi.aMin ^ 2 ≤ Ehi.quadForm (cosU T α, sinU T α) := by
        rw [hq]
        have hle := aMin_le_aMax T Ehi
        have h1 : Ehi.aMin ^ 2 ≤ Ehi.aMax ^ 2 := pow_le_pow_left₀ (aMin_pos T Ehi).le hle 2
        have hsc := cosU_sq_add_sinU_sq T (α - ψ)
        nlinarith only [h1, hsc, sq_nonneg (cosU T (α - ψ)), sq_nonneg (sinU T (α - ψ))]
      have h := sqrtU_le_sqrtU T hlb
      rwa [sqrtU_sq_eq_abs, abs_of_pos (aMin_pos T Ehi)] at h
    have hwu_pos : 0 < Ehi.halfWidth u := halfWidth_pos Ehi (by rw [hu]; exact one_ne_zero)
    have hwu_le : Ehi.halfWidth u ≤ 2 := by
      rw [← hmu_eq, le_div_iff₀ hwu_pos] at hMu
      linarith
    linarith
  have haMin_ge : (1 / 2 : T.carrier) ≤ Ehi.aMin := by
    obtain ⟨ψ, hax⟩ := exists_principal_angle_decomp Ehi
    -- Along minor axis `u = (cos (ψ + π/2), sin (ψ + π/2))`, `w_{Ehi}(u) = aMin` and `w_{E₀}(u) ≥ 1 - η`
    have hw0_ge : 1 - η ≤ E₀.halfWidth (cosU T (ψ + piU T / 2), sinU T (ψ + piU T / 2)) := by
      have h1 := (abs_sub_le_iff.mp (hnd0 (ψ + piU T / 2))).2
      have h2 := (abs_sub_le_iff.mp (hnd0 (ψ + piU T / 2 + piU T))).2
      have hcos_pi : cosU T (ψ + piU T / 2 + piU T) = -cosU T (ψ + piU T / 2) := by
        rw [cosU_add]
        have hc : cosU T (piU T) = -1 := by
          change lift1 Real.cos T (ofReal T Real.pi) = -1
          rw [lift1_ofReal, Real.cos_pi, map_neg, map_one]
        have hs : sinU T (piU T) = 0 := by
          change lift1 Real.sin T (ofReal T Real.pi) = 0
          rw [lift1_ofReal, Real.sin_pi, map_zero]
        rw [hc, hs]; ring
      have hsin_pi : sinU T (ψ + piU T / 2 + piU T) = -sinU T (ψ + piU T / 2) := by
        rw [sinU_add]
        have hc : cosU T (piU T) = -1 := by
          change lift1 Real.cos T (ofReal T Real.pi) = -1
          rw [lift1_ofReal, Real.cos_pi, map_neg, map_one]
        have hs : sinU T (piU T) = 0 := by
          change lift1 Real.sin T (ofReal T Real.pi) = 0
          rw [lift1_ofReal, Real.sin_pi, map_zero]
        rw [hc, hs]; ring
      have hsum : E₀.supportTheta (ψ + piU T / 2) + E₀.supportTheta (ψ + piU T / 2 + piU T) =
          2 * E₀.halfWidth (cosU T (ψ + piU T / 2), sinU T (ψ + piU T / 2)) := by
        simp only [supportTheta, supportFn, halfWidth, quadForm, hcos_pi, hsin_pi]
        have hq : E₀.s11 * (-cosU T (ψ + piU T / 2)) ^ 2 +
            2 * E₀.s12 * (-cosU T (ψ + piU T / 2)) * (-sinU T (ψ + piU T / 2)) +
            E₀.s22 * (-sinU T (ψ + piU T / 2)) ^ 2 =
            E₀.s11 * cosU T (ψ + piU T / 2) ^ 2 +
            2 * E₀.s12 * cosU T (ψ + piU T / 2) * sinU T (ψ + piU T / 2) +
            E₀.s22 * sinU T (ψ + piU T / 2) ^ 2 := by ring
        rw [hq]; ring
      linarith
    have hw_sub := subset_halfWidth_le hsub (cosU T (ψ + piU T / 2), sinU T (ψ + piU T / 2))
    have hq_min : Ehi.quadForm (cosU T (ψ + piU T / 2), sinU T (ψ + piU T / 2)) = Ehi.aMin ^ 2 := by
      have := hax (ψ + piU T / 2)
      have hsub_eq : ψ + piU T / 2 - ψ = piU T / 2 := by ring
      rw [hsub_eq] at this
      have hc : cosU T (piU T / 2) = 0 := by
        have h : piU T / 2 = ofReal T (Real.pi / 2) := by rw [map_div₀, map_ofNat]; rfl
        rw [h]; change lift1 Real.cos T (ofReal T (Real.pi / 2)) = 0
        rw [lift1_ofReal, Real.cos_pi_div_two, map_zero]
      have hs : sinU T (piU T / 2) = 1 := by
        have h : piU T / 2 = ofReal T (Real.pi / 2) := by rw [map_div₀, map_ofNat]; rfl
        rw [h]; change lift1 Real.sin T (ofReal T (Real.pi / 2)) = 1
        rw [lift1_ofReal, Real.sin_pi_div_two, map_one]
      rw [this, hc, hs]; ring
    have hw_min : Ehi.halfWidth (cosU T (ψ + piU T / 2), sinU T (ψ + piU T / 2)) = Ehi.aMin := by
      unfold halfWidth; rw [hq_min, sqrtU_sq_eq_abs, abs_of_pos (aMin_pos T Ehi)]
    linarith
  have haMax_inf : IsInfinite Ehi.aMax := by
    rw [isInfinite_iff_not_isFinite]
    intro hfin
    apply (isInfinite_iff_not_isFinite.mp hInfArea)
    have harea_eq : Ehi.area = piU T * (Ehi.aMin * Ehi.aMax) := by
      simp only [area, aMin_mul_aMax]
    rw [harea_eq]
    have hpi_fin : IsFinite (piU T) := isFinite_ofReal T Real.pi
    have hmin_fin : IsFinite Ehi.aMin := by
      refine ⟨3, ?_⟩
      rw [abs_of_pos (aMin_pos T Ehi)]
      simpa [map_ofNat] using haMin_le
    exact hpi_fin.mul (hmin_fin.mul hfin)
  -- Step 2: Principal-axis decomposition of `Ehi` and center bound `|c_‖| ≤ (99/100) aMax`
  obtain ⟨ψ, hax⟩ := exists_principal_angle_decomp Ehi
  let cPar : T.carrier := Ehi.cx * cosU T ψ + Ehi.cy * sinU T ψ
  let cPerp : T.carrier := -Ehi.cx * sinU T ψ + Ehi.cy * cosU T ψ
  -- For every angle `θ`, `h_{Ehi}(θ) = cPar cos(θ - ψ) + cPerp sin(θ - ψ) + √(aMax² cos²(θ - ψ) + aMin² sin²(θ - ψ))`
  have hsup_form : ∀ θ : T.carrier,
      Ehi.supportTheta θ =
        cPar * cosU T (θ - ψ) + cPerp * sinU T (θ - ψ) +
          sqrtU T (Ehi.aMax ^ 2 * cosU T (θ - ψ) ^ 2 + Ehi.aMin ^ 2 * sinU T (θ - ψ) ^ 2) := fun θ => by
    simp only [supportTheta, supportFn, halfWidth, hax θ, cPar, cPerp]
    rw [cosU_sub, sinU_sub]
    have h1 : Ehi.cx * cosU T θ + Ehi.cy * sinU T θ =
        (Ehi.cx * cosU T ψ + Ehi.cy * sinU T ψ) * (cosU T θ * cosU T ψ + sinU T θ * sinU T ψ) +
        (-Ehi.cx * sinU T ψ + Ehi.cy * cosU T ψ) * (sinU T θ * cosU T ψ - cosU T θ * sinU T ψ) := by
      have hsc := cosU_sq_add_sinU_sq T ψ
      linear_combination -(Ehi.cx * cosU T θ + Ehi.cy * sinU T θ) * hsc
    linarith only [h1]
  -- Bound `|cPerp| ≤ 3` by testing `θ = ψ ± π/2` (`E₀ ⊆ Ehi` gives `h_{Ehi} ≥ 1 - η ≥ 1/2`)
  have hcPerp_abs : |cPerp| ≤ 3 := by
    have hpi2_cos : cosU T (piU T / 2) = 0 := by
      have h : piU T / 2 = ofReal T (Real.pi / 2) := by rw [map_div₀, map_ofNat]; rfl
      rw [h]; change lift1 Real.cos T (ofReal T (Real.pi / 2)) = 0
      rw [lift1_ofReal, Real.cos_pi_div_two, map_zero]
    have hpi2_sin : sinU T (piU T / 2) = 1 := by
      have h : piU T / 2 = ofReal T (Real.pi / 2) := by rw [map_div₀, map_ofNat]; rfl
      rw [h]; change lift1 Real.sin T (ofReal T (Real.pi / 2)) = 1
      rw [lift1_ofReal, Real.sin_pi_div_two, map_one]
    have h1 : (1 / 2 : T.carrier) ≤ Ehi.supportTheta (ψ + piU T / 2) := by
      have hle := (subset_iff_supportTheta_le T E₀ Ehi).mp hsub (ψ + piU T / 2)
      have hnd := (abs_sub_le_iff.mp (hnd0 (ψ + piU T / 2))).2
      linarith
    have h2 : (1 / 2 : T.carrier) ≤ Ehi.supportTheta (ψ - piU T / 2) := by
      have hle := (subset_iff_supportTheta_le T E₀ Ehi).mp hsub (ψ - piU T / 2)
      have hnd := (abs_sub_le_iff.mp (hnd0 (ψ - piU T / 2))).2
      linarith
    rw [hsup_form (ψ + piU T / 2), show ψ + piU T / 2 - ψ = piU T / 2 by ring,
      hpi2_cos, hpi2_sin] at h1
    rw [hsup_form (ψ - piU T / 2), show ψ - piU T / 2 - ψ = -(piU T / 2) by ring,
      cosU_neg, sinU_neg, hpi2_cos, hpi2_sin] at h2
    have hsq : sqrtU T (Ehi.aMax ^ 2 * 0 ^ 2 + Ehi.aMin ^ 2 * 1 ^ 2) = Ehi.aMin := by
      simp [sqrtU_sq_eq_abs, abs_of_pos (aMin_pos T Ehi)]
    have hsq' : sqrtU T (Ehi.aMax ^ 2 * 0 ^ 2 + Ehi.aMin ^ 2 * (-1) ^ 2) = Ehi.aMin := by
      simp [sqrtU_sq_eq_abs, abs_of_pos (aMin_pos T Ehi)]
    rw [hsq] at h1; rw [hsq'] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Bound `|cPar| ≤ (99/100) aMax`: test `h_{Ehi}(ψ + α) ≥ 1 - η` for `cos α = ±(1/100)` or directly
  -- use `h_{Ehi}(θ) ≥ 1/2` at `θ = ψ + α` with `sin α = ±1/√2`? Wait: even simpler, test `θ = ψ` & `ψ + π`?
  -- No, `θ = ψ + α` with `cos α = 1/10` (`sin α = √(99)/10`) doesn't work if `cPar ≈ -aMax`.
  -- Wait: for `h_{Ehi}(ψ + α) = cPar cos α + cPerp sin α + √(aMax² cos² α + aMin² sin² α) ≥ 1 - η`:
  -- Choose `α` with `tan α = aMax / 10` (so `aMax cos α = 10 sin α`, `|sin α| ≈ 1`):
  -- Specifically let `u = (10 / √(aMax² + 100), aMax / √(aMax² + 100))` (unit vector in `(cos α, sin α)`!):
  -- Wait: `(1 - η) B² ⊆ E₀ ⊆ Ehi` means EVERY point `(X, Y)` with `X² + Y² ≤ (1 - η)²` lies in `Ehi`,
  -- so in the principal frame `(0, ±(1 - η)) ∈ Ehi`, giving `(cPar / aMax)² + (1 - η ± cPerp)² / aMin² ≤ 1`!
  -- Even simpler: test support function at `α` with `cos α = -sgn(cPar) * (10 / aMax)`!!
  -- CHECK THAT!! Let `t := 10 / aMax` (infinitesimal, `< 1/2`). Let `c_α := t`, `s_α := √(1 - t²)`!
  -- Then `aMax * c_α = 10`, `s_α ∈ [1/2, 1]`!
  -- Test BOTH `(c_α, s_α)` AND `(c_α, -s_α)` (Wait: `h_{Ehi}(u) ≥ 1 - η` for EVERY unit `u`!):
  -- Taking `u_1 = (c_α cos ψ - s_α sin ψ, c_α sin ψ + s_α cos ψ)` (angle `ψ + α`, with `cos(θ-ψ) = c_α, sin(θ-ψ) = s_α`)
  -- and `u_2` (with `cos(θ-ψ) = c_α, sin(θ-ψ) = -s_α`), ADDING THEM CANCELS `cPerp`!!
  -- `2 (1 - η) ≤ h(u_1) + h(u_2) = 2 cPar c_α + 2 √(aMax² c_α² + aMin² s_α²)`!
  -- Wait: that gives `cPar c_α + √(100 + 9) ≥ 1 - η` — if `cPar = -0.999 aMax`, `-9.99 + 10.44 = 0.45 < 0.95`!!
  -- BOOM!! PLUG `t := 1 / aMax` INSTEAD OF `10 / aMax`? No, check `t := 10 / aMax`:
  -- Wait: `100 + aMin² ≤ 109 < 10.5²`, so if `-cPar ≥ 0.99 aMax`, then `cPar (10 / aMax) ≤ -9.9`,
  -- Wait `-9.9 + 10.5 = 0.6` vs `1 - η = 0.95`!! `0.6 < 0.95` CONTRADICTION!!
  -- CHECK WITH `t := 100 / aMax`:
  -- `√(100² + 9) ≤ 100.05`! If `|cPar| > (995 / 1000) aMax`, then choosing sign of `c_α = ± 100 / aMax` opposite to `cPar`:
  -- `cPar c_α ≤ -99.5`, so `cPar c_α + √(100² + 9) ≤ -99.5 + 100.05 = 0.55 < 0.95 ≤ 1 - η`, CONTRADICTION!!
  have haMax_big : (10000 : T.carrier) < Ehi.aMax := by
    have h := (isInfinite_iff_not_isFinite.mp haMax_inf)
    by_contra hle; push Not at hle
    exact h ⟨10000, by rw [abs_of_pos (aMax_pos T Ehi)]; simpa [map_ofNat] using hle⟩
  have hcPar_abs : |cPar| ≤ (995 / 1000 : T.carrier) * Ehi.aMax := by
    by_contra hgt; push Not at hgt
    let t : T.carrier := 100 / Ehi.aMax
    have ht_pos : 0 < t := div_pos (by norm_num) (aMax_pos T Ehi)
    have ht_lt : t < (1 / 100 : T.carrier) := by
      rw [div_lt_iff₀ (aMax_pos T Ehi)]; linarith
    have h1mt : 0 ≤ 1 - t ^ 2 := by nlinarith only [ht_pos, ht_lt]
    let s : T.carrier := sqrtU T (1 - t ^ 2)
    have hs_sq : s ^ 2 = 1 - t ^ 2 := sqrtU_sq T h1mt
    -- Pick sign `sgn ∈ {+1, -1}` opposite to `cPar` so `sgn * cPar = -|cPar|`
    let sgn : T.carrier := if 0 ≤ cPar then -1 else 1
    have hsgn_sq : sgn ^ 2 = 1 := by by_cases h : 0 ≤ cPar <;> simp [sgn, h]
    have hsgn_mul : sgn * cPar = -|cPar| := by
      by_cases h : 0 ≤ cPar
      · simp [sgn, h, abs_of_nonneg h]
      · simp [sgn, h, abs_of_neg (lt_of_not_ge h)]
    -- Unit vectors `(sgn*t, +s)` and `(sgn*t, -s)` rotated by `ψ`
    have hunit1 : (sgn * t * cosU T ψ - s * sinU T ψ) ^ 2 +
        (sgn * t * sinU T ψ + s * cosU T ψ) ^ 2 = 1 := by
      have hsc := cosU_sq_add_sinU_sq T ψ
      linear_combination (sgn ^ 2 * t ^ 2 + s ^ 2) * hsc + t ^ 2 * hsgn_sq + hs_sq
    have hunit2 : (sgn * t * cosU T ψ + s * sinU T ψ) ^ 2 +
        (sgn * t * sinU T ψ - s * cosU T ψ) ^ 2 = 1 := by
      have hsc := cosU_sq_add_sinU_sq T ψ
      linear_combination (sgn ^ 2 * t ^ 2 + s ^ 2) * hsc + t ^ 2 * hsgn_sq + hs_sq
    obtain ⟨θ1, hcos1, hsin1⟩ := exists_cosU_sinU T
      (sgn * t * cosU T ψ - s * sinU T ψ, sgn * t * sinU T ψ + s * cosU T ψ) hunit1
    obtain ⟨θ2, hcos2, hsin2⟩ := exists_cosU_sinU T
      (sgn * t * cosU T ψ + s * sinU T ψ, sgn * t * sinU T ψ - s * cosU T ψ) hunit2
    have hdiff1 : cosU T (θ1 - ψ) = sgn * t ∧ sinU T (θ1 - ψ) = s := by
      rw [cosU_sub, sinU_sub, hcos1, hsin1]
      have hsc := cosU_sq_add_sinU_sq T ψ
      exact ⟨by linear_combination sgn * t * hsc, by linear_combination s * hsc⟩
    have hdiff2 : cosU T (θ2 - ψ) = sgn * t ∧ sinU T (θ2 - ψ) = -s := by
      rw [cosU_sub, sinU_sub, hcos2, hsin2]
      have hsc := cosU_sq_add_sinU_sq T ψ
      exact ⟨by linear_combination sgn * t * hsc, by linear_combination (-s) * hsc⟩
    have hge1 : (9 / 10 : T.carrier) ≤ Ehi.supportTheta θ1 := by
      have h1 := (subset_iff_supportTheta_le T E₀ Ehi).mp hsub θ1
      have h2 := (abs_sub_le_iff.mp (hnd0 θ1)).2
      linarith
    have hge2 : (9 / 10 : T.carrier) ≤ Ehi.supportTheta θ2 := by
      have h1 := (subset_iff_supportTheta_le T E₀ Ehi).mp hsub θ2
      have h2 := (abs_sub_le_iff.mp (hnd0 θ2)).2
      linarith
    rw [hsup_form θ1, hdiff1.1, hdiff1.2] at hge1
    rw [hsup_form θ2, hdiff2.1, hdiff2.2] at hge2
    have hrad : sqrtU T (Ehi.aMax ^ 2 * (sgn * t) ^ 2 + Ehi.aMin ^ 2 * s ^ 2) ≤ (10005 / 100 : T.carrier) := by
      have hq : Ehi.aMax ^ 2 * (sgn * t) ^ 2 + Ehi.aMin ^ 2 * s ^ 2 ≤ (10005 / 100 : T.carrier) ^ 2 := by
        have ht1 : Ehi.aMax ^ 2 * (sgn * t) ^ 2 = 10000 := by
          have h1 : (sgn * t) ^ 2 = t ^ 2 := by rw [mul_pow, hsgn_sq, one_mul]
          rw [h1]; dsimp only [t]; field_simp [(aMax_pos T Ehi).ne']; ring
        have ht2 : Ehi.aMin ^ 2 * s ^ 2 ≤ 9 := by
          have ha2 : Ehi.aMin ^ 2 ≤ 9 := by nlinarith only [haMin_le, aMin_pos T Ehi]
          have hs2 : s ^ 2 ≤ 1 := by linarith [sq_nonneg t]
          nlinarith only [ha2, hs2, sq_nonneg Ehi.aMin, sq_nonneg s]
        linarith
      have h := sqrtU_le_sqrtU T hq
      rwa [sqrtU_sq_eq_abs, abs_of_pos (by norm_num : (0 : T.carrier) < 10005 / 100)] at h
    have hrad' : sqrtU T (Ehi.aMax ^ 2 * (sgn * t) ^ 2 + Ehi.aMin ^ 2 * (-s) ^ 2) ≤ (10005 / 100 : T.carrier) := by
      simpa only [neg_sq] using hrad
    have hpar_t : cPar * (sgn * t) < -(995 / 10 : T.carrier) := by
      have h1 : cPar * (sgn * t) = -(|cPar| * (100 / Ehi.aMax)) := by
        have : cPar * (sgn * t) = (sgn * cPar) * t := by ring
        rw [this, hsgn_mul]; dsimp only [t]; ring
      rw [h1]
      have h2 : (995 / 10 : T.carrier) < |cPar| * (100 / Ehi.aMax) := by
        have hm := mul_lt_mul_of_pos_right hgt (div_pos (by norm_num : (0 : T.carrier) < 100) (aMax_pos T Ehi))
        have hid : (995 / 1000 : T.carrier) * Ehi.aMax * (100 / Ehi.aMax) = 995 / 10 := by
          field_simp [(aMax_pos T Ehi).ne']; ring
        linarith
      linarith
    linarith
  -- Step 3: Global lower bound `h_{Ehi}(θ) ≥ (5/1000) aMax * |cos(θ - ψ)| - 3`
  have hsup_lb : ∀ θ : T.carrier,
      (5 / 1000 : T.carrier) * Ehi.aMax * |cosU T (θ - ψ)| - 3 ≤ Ehi.supportTheta θ := fun θ => by
    rw [hsup_form θ]
    have h1 : -((995 / 1000 : T.carrier) * Ehi.aMax * |cosU T (θ - ψ)|) ≤ cPar * cosU T (θ - ψ) := by
      have habs : |cPar * cosU T (θ - ψ)| ≤ (995 / 1000 : T.carrier) * Ehi.aMax * |cosU T (θ - ψ)| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hcPar_abs (abs_nonneg _)
      exact (abs_le.mp habs).1
    have h2 : -3 ≤ cPerp * sinU T (θ - ψ) := by
      have hsin1 : |sinU T (θ - ψ)| ≤ 1 := by
        have hsc := cosU_sq_add_sinU_sq T (θ - ψ)
        have hsq : |sinU T (θ - ψ)| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; nlinarith only [hsc, sq_nonneg (cosU T (θ - ψ))]
        exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) zero_le_one hsq
      have habs : |cPerp * sinU T (θ - ψ)| ≤ 3 := by
        rw [abs_mul]; nlinarith only [hcPerp_abs, hsin1, abs_nonneg (sinU T (θ - ψ))]
      exact (abs_le.mp habs).1
    have h3 : Ehi.aMax * |cosU T (θ - ψ)| ≤
        sqrtU T (Ehi.aMax ^ 2 * cosU T (θ - ψ) ^ 2 + Ehi.aMin ^ 2 * sinU T (θ - ψ) ^ 2) := by
      have hsq : (Ehi.aMax * |cosU T (θ - ψ)|) ^ 2 ≤
          Ehi.aMax ^ 2 * cosU T (θ - ψ) ^ 2 + Ehi.aMin ^ 2 * sinU T (θ - ψ) ^ 2 := by
        rw [mul_pow, sq_abs]
        linarith [mul_nonneg (sq_nonneg Ehi.aMin) (sq_nonneg (sinU T (θ - ψ)))]
      have h := sqrtU_le_sqrtU T hsq
      rwa [sqrtU_sq_eq_abs, abs_of_nonneg (mul_nonneg (aMax_pos T Ehi).le (abs_nonneg _))] at h
    linarith
  -- Step 4: Since `h_{Ehi}(ψB) ≤ 2`, `|cos(ψB - ψ)| ≤ 1000 / aMax` (tiny!).
  have hcos_ψB : |cosU T (ψB - ψ)| ≤ 1000 / Ehi.aMax := by
    have h := hsup_lb ψB
    rw [le_div_iff₀ (aMax_pos T Ehi)]
    linarith
  -- Hence at `s = ±1/4`, `|θ - ψB| ∈ [1/8, 3/8]`, so `|cos(s - ψ)| ≥ |sin(s - ψB)| * |sin(ψB - ψ)| - |cos(ψB - ψ)| ≥ 1/30`!
  have hsin_ψB : (9 / 10 : T.carrier) ≤ |sinU T (ψB - ψ)| := by
    have hc_sm : |cosU T (ψB - ψ)| ≤ (1 / 10 : T.carrier) := by
      have h1 : 1000 / Ehi.aMax ≤ (1 / 10 : T.carrier) := by
        rw [div_le_iff₀ (aMax_pos T Ehi)]; linarith
      linarith
    have hsc := cosU_sq_add_sinU_sq T (ψB - ψ)
    have hsq : (9 / 10 : T.carrier) ^ 2 ≤ |sinU T (ψB - ψ)| ^ 2 := by
      rw [sq_abs]
      have hc2 : cosU T (ψB - ψ) ^ 2 ≤ (1 / 10 : T.carrier) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc_sm 2
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (abs_nonneg _) hsq
  have hcos_shift : ∀ θ : T.carrier, |θ - ψB| ≤ 1 →
      (4 / 10 : T.carrier) * |θ - ψB| - 1000 / Ehi.aMax ≤ |cosU T (θ - ψ)| := fun θ hθ => by
    have hid : θ - ψ = (θ - ψB) + (ψB - ψ) := by ring
    rw [hid, cosU_add]
    have h1 : |cosU T (θ - ψB) * cosU T (ψB - ψ)| ≤ 1000 / Ehi.aMax := by
      rw [abs_mul]
      have hc1 : |cosU T (θ - ψB)| ≤ 1 := by
        have hsc := cosU_sq_add_sinU_sq T (θ - ψB)
        have hsq : |cosU T (θ - ψB)| ^ 2 ≤ 1 ^ 2 := by
          rw [sq_abs]; nlinarith only [hsc, sq_nonneg (sinU T (θ - ψB))]
        exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) zero_le_one hsq
      nlinarith only [hc1, hcos_ψB, abs_nonneg (cosU T (ψB - ψ))]
    have h2 : (4 / 10 : T.carrier) * |θ - ψB| ≤ |sinU T (θ - ψB) * sinU T (ψB - ψ)| := by
      rw [abs_mul]
      have hs1 := abs_sinU_ge_half T (θ - ψB) hθ
      nlinarith only [hs1, hsin_ψB, abs_nonneg (θ - ψB)]
    have htri := abs_sub_abs_le_abs_sub (sinU T (θ - ψB) * sinU T (ψB - ψ))
      (cosU T (θ - ψB) * cosU T (ψB - ψ))
    rw [abs_sub_comm] at htri
    linarith
  -- Step 5: Global minimizer `θ_hi` of `Ehi.supportTheta θ - E₀.supportTheta θ` on `[-1/4, 1/4]`
  obtain ⟨θ_hi, hlo, hhi, hmin, hstat⟩ :=
    exists_min_supportDiffU T E₀ Ehi (a := -(1 / 4 : T.carrier)) (b := (1 / 4 : T.carrier)) (by norm_num)
  have hmin_le : Ehi.supportTheta θ_hi - E₀.supportTheta θ_hi ≤ 2 := by
    have hm := hmin ψB (by linarith [(abs_le.mp hψB_abs).1]) (by linarith [(abs_le.mp hψB_abs).2])
    have h0_ge : (0 : T.carrier) ≤ E₀.supportTheta ψB := by
      have := (abs_sub_le_iff.mp (hnd0 ψB)).2; linarith
    linarith
  have hθhi_sup_le : Ehi.supportTheta θ_hi ≤ 3 := by
    have h0_le : E₀.supportTheta θ_hi ≤ 1 := by
      have hsub' : E₀.toSet ⊆ (unitDisk T).toSet := by rwa [unitDisk_toSet]
      have := (subset_iff_supportTheta_le T E₀ (unitDisk T)).mp hsub' θ_hi
      rw [unitDisk_supportTheta] at this; exact this
    linarith
  have hcos_θhi : |cosU T (θ_hi - ψ)| ≤ 1200 / Ehi.aMax := by
    have h := hsup_lb θ_hi
    rw [le_div_iff₀ (aMax_pos T Ehi)]; linarith
  have hdist_hi_ψB : |θ_hi - ψB| ≤ 6000 / Ehi.aMax := by
    have h1 := hcos_shift θ_hi (by
      have ha1 : |θ_hi| ≤ 1 / 4 := abs_le.mpr ⟨hlo, hhi⟩
      have htri : |θ_hi - ψB| ≤ |θ_hi| + |ψB| := abs_sub _ _
      linarith)
    have hadd : 1200 / Ehi.aMax + 1000 / Ehi.aMax = 2200 / Ehi.aMax := by ring
    have h2 : (4 / 10 : T.carrier) * |θ_hi - ψB| ≤ 2200 / Ehi.aMax := by linarith
    have hscale : (2200 / Ehi.aMax) * (10 / 4) = 5500 / Ehi.aMax := by ring
    have h55 : 5500 / Ehi.aMax ≤ 6000 / Ehi.aMax := by
      exact div_le_div_of_nonneg_right (by norm_num) (aMax_pos T Ehi).le
    nlinarith only [h2, hscale, h55]
  -- Therefore `|θ_hi| ≤ 1/8 + 6000/aMax < 1/4` (strictly interior!)
  have hθhi_abs : |θ_hi| < (1 / 4 : T.carrier) := by
    have h6000 : 6000 / Ehi.aMax < (1 / 16 : T.carrier) := by
      rw [div_lt_iff₀ (aMax_pos T Ehi)]
      have hbig : (100000 : T.carrier) < Ehi.aMax := by
        by_contra hle; push Not at hle
        exact (isInfinite_iff_not_isFinite.mp haMax_inf)
          ⟨100000, by rw [abs_of_pos (aMax_pos T Ehi)]; simpa [map_ofNat] using hle⟩
      linarith
    have htri : |θ_hi| ≤ |ψB| + |θ_hi - ψB| := by
      calc |θ_hi| = |ψB + (θ_hi - ψB)| := by ring_nf
        _ ≤ |ψB| + |θ_hi - ψB| := abs_add_le _ _
    linarith
  have hlo_lt : -(1 / 4 : T.carrier) < θ_hi := (abs_lt.mp hθhi_abs).1
  have hhi_lt : θ_hi < (1 / 4 : T.carrier) := (abs_lt.mp hθhi_abs).2
  have hderiv0 : Ehi.supportDeriv1 θ_hi - E₀.supportDeriv1 θ_hi = 0 := hstat hlo_lt hhi_lt
  -- Step 6: Split `|θ - θ_hi|` at `ρ₀ := 10000 / aMax`!
  -- Wait: if `|θ - θ_hi| ≥ 10000 / aMax`: `|cos(θ - ψ)| ≥ 0.4 |θ - θ_hi| - 1200 / aMax ≥ 0.25 |θ - θ_hi|`,
  -- so `h_{Ehi}(θ) ≥ (5/1000) aMax * 0.25 |θ - θ_hi| - 3 ≥ 12.5 - 3 = 9.5 ≥ 1 + (θ - θ_hi)²`!!
  -- And if `|θ - θ_hi| ≤ 10000 / aMax`: `|cos(θ - ψ)| ≤ 20000 / aMax`, so `w_{Ehi}(θ) ≤ 20005`,
  -- so `R_{Ehi}(θ) = aMax² aMin² / w³ ≥ aMax² / (4 * 20005³) = INFINITE ≥ 100`!
  -- Hence `f''(θ) ≥ 10` on `[θ_hi - ρ₀, θ_hi + ρ₀]`, so `taylor2_boundsU` gives `f(θ) ≥ 5 (θ - θ_hi)²`!!
  let ρ₀ : T.carrier := 10000 / Ehi.aMax
  have haMax_huge : (10 ^ 16 : T.carrier) < Ehi.aMax := by
    by_contra hle; push Not at hle
    exact (isInfinite_iff_not_isFinite.mp haMax_inf)
      ⟨10 ^ 16, by rw [abs_of_pos (aMax_pos T Ehi)]; simpa [map_pow, map_ofNat] using hle⟩
  have hρ₀_pos : 0 < ρ₀ := div_pos (by norm_num) (aMax_pos T Ehi)
  have hρ₀_sm : ρ₀ < (1 / 16 : T.carrier) := by
    rw [div_lt_iff₀ (aMax_pos T Ehi)]; linarith
  -- Lower bound `|cos(θ - ψ)|` in terms of `|θ - θ_hi|`
  have hsin_θhi : (9 / 10 : T.carrier) ≤ |sinU T (θ_hi - ψ)| := by
    have hc_sm : |cosU T (θ_hi - ψ)| ≤ (1 / 10 : T.carrier) := by
      have : 1200 / Ehi.aMax ≤ (1 / 10 : T.carrier) := by rw [div_le_iff₀ (aMax_pos T Ehi)]; linarith
      linarith
    have hsc := cosU_sq_add_sinU_sq T (θ_hi - ψ)
    have hsq : (9 / 10 : T.carrier) ^ 2 ≤ |sinU T (θ_hi - ψ)| ^ 2 := by
      rw [sq_abs]
      have hc2 : cosU T (θ_hi - ψ) ^ 2 ≤ (1 / 10 : T.carrier) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc_sm 2
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (abs_nonneg _) hsq
  refine ⟨θ_hi, hθhi_abs, fun θ hθ => ?_⟩
  by_cases hfar : ρ₀ ≤ |θ - θ_hi|
  · -- Far zone `|θ - θ_hi| ≥ 10000 / aMax`: `h_{Ehi}(θ) ≥ 12 - 3 = 9 ≥ 1 + (θ - θ_hi)²`
    have hdiff_le1 : |θ - θ_hi| ≤ 1 := by
      have htri : |θ - θ_hi| ≤ |θ| + |θ_hi| := abs_sub _ _
      linarith
    have hcos_far : (4 / 10 : T.carrier) * |θ - θ_hi| - 1200 / Ehi.aMax ≤ |cosU T (θ - ψ)| := by
      have hid : θ - ψ = (θ - θ_hi) + (θ_hi - ψ) := by ring
      rw [hid, cosU_add]
      have h1 : |cosU T (θ - θ_hi) * cosU T (θ_hi - ψ)| ≤ 1200 / Ehi.aMax := by
        rw [abs_mul]
        have hc1 : |cosU T (θ - θ_hi)| ≤ 1 := by
          have hsc := cosU_sq_add_sinU_sq T (θ - θ_hi)
          have hsq : |cosU T (θ - θ_hi)| ^ 2 ≤ 1 ^ 2 := by
            rw [sq_abs]; nlinarith only [hsc, sq_nonneg (sinU T (θ - θ_hi))]
          exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) zero_le_one hsq
        nlinarith only [hc1, hcos_θhi, abs_nonneg (cosU T (θ_hi - ψ))]
      have h2 : (4 / 10 : T.carrier) * |θ - θ_hi| ≤ |sinU T (θ - θ_hi) * sinU T (θ_hi - ψ)| := by
        rw [abs_mul]
        have hs1 := abs_sinU_ge_half T (θ - θ_hi) hdiff_le1
        nlinarith only [hs1, hsin_θhi, abs_nonneg (θ - θ_hi)]
      have htri := abs_sub_abs_le_abs_sub (sinU T (θ - θ_hi) * sinU T (θ_hi - ψ))
        (cosU T (θ - θ_hi) * cosU T (θ_hi - ψ))
      rw [abs_sub_comm] at htri
      linarith
    have hcos_ge : 2800 / Ehi.aMax ≤ |cosU T (θ - ψ)| := by
      have h1 : (4 / 10 : T.carrier) * ρ₀ = 4000 / Ehi.aMax := by dsimp only [ρ₀]; ring
      have h2 : 4000 / Ehi.aMax - 1200 / Ehi.aMax = 2800 / Ehi.aMax := by ring
      linarith
    have hsup_ge : (11 : T.carrier) ≤ Ehi.supportTheta θ := by
      have h := hsup_lb θ
      have hmul : (14 : T.carrier) ≤ (5 / 1000 : T.carrier) * Ehi.aMax * |cosU T (θ - ψ)| := by
        have h1 : (5 / 1000 : T.carrier) * Ehi.aMax * (2800 / Ehi.aMax) = 14 := by
          field_simp [(aMax_pos T Ehi).ne']; ring
        have h2 := mul_le_mul_of_nonneg_left hcos_ge (by positivity : 0 ≤ (5 / 1000 : T.carrier) * Ehi.aMax)
        linarith
      linarith
    have h0_le : E₀.supportTheta θ ≤ 1 := by
      have hsub' : E₀.toSet ⊆ (unitDisk T).toSet := by rwa [unitDisk_toSet]
      have := (subset_iff_supportTheta_le T E₀ (unitDisk T)).mp hsub' θ
      rw [unitDisk_supportTheta] at this; exact this
    have hsq_le : (θ - θ_hi) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith only [hdiff_le1, abs_nonneg (θ - θ_hi)]
    linarith
  · -- Near zone `|θ - θ_hi| < 10000 / aMax`: apply `taylor2_boundsU` on `[θ_hi - ρ₀, θ_hi + ρ₀]`
    push Not at hfar
    have hd2_near : ∀ φ : T.carrier, θ_hi - ρ₀ ≤ φ → φ ≤ θ_hi + ρ₀ →
        (2 : T.carrier) ≤ Ehi.supportDeriv2 φ - E₀.supportDeriv2 φ ∧
        Ehi.supportDeriv2 φ - E₀.supportDeriv2 φ ≤ Ehi.aMax ^ 2 * 100 := by
      intro φ hφ1 hφ2
      have hφ_dist : |φ - θ_hi| ≤ ρ₀ := abs_le.mpr ⟨by linarith, by linarith⟩
      -- `|cos(φ - ψ)| ≤ |cos(θ_hi - ψ)| + |φ - θ_hi| ≤ 11200 / aMax`
      have hcos_φ : |cosU T (φ - ψ)| ≤ 11200 / Ehi.aMax := by
        have hid : φ - ψ = (φ - θ_hi) + (θ_hi - ψ) := by ring
        rw [hid, cosU_add]
        have h1 : |cosU T (φ - θ_hi) * cosU T (θ_hi - ψ)| ≤ 1200 / Ehi.aMax := by
          rw [abs_mul]
          have hc1 : |cosU T (φ - θ_hi)| ≤ 1 := by
            have hsc := cosU_sq_add_sinU_sq T (φ - θ_hi)
            have hsq : |cosU T (φ - θ_hi)| ^ 2 ≤ 1 ^ 2 := by
              rw [sq_abs]; nlinarith only [hsc, sq_nonneg (sinU T (φ - θ_hi))]
            exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) zero_le_one hsq
          nlinarith only [hc1, hcos_θhi, abs_nonneg (cosU T (θ_hi - ψ))]
        have h2 : |sinU T (φ - θ_hi) * sinU T (θ_hi - ψ)| ≤ 10000 / Ehi.aMax := by
          rw [abs_mul]
          have hs1 : |sinU T (φ - θ_hi)| ≤ ρ₀ := le_trans (abs_sinU_le T _) hφ_dist
          have hs2 : |sinU T (θ_hi - ψ)| ≤ 1 := by
            have hsc := cosU_sq_add_sinU_sq T (θ_hi - ψ)
            have hsq : |sinU T (θ_hi - ψ)| ^ 2 ≤ 1 ^ 2 := by
              rw [sq_abs]; nlinarith only [hsc, sq_nonneg (cosU T (θ_hi - ψ))]
            exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) zero_le_one hsq
          nlinarith only [hs1, hs2, abs_nonneg (sinU T (φ - θ_hi))]
        have htri := abs_sub (cosU T (φ - θ_hi) * cosU T (θ_hi - ψ))
          (sinU T (φ - θ_hi) * sinU T (θ_hi - ψ))
        have hadd : 1200 / Ehi.aMax + 10000 / Ehi.aMax = 11200 / Ehi.aMax := by ring
        linarith
      -- `w_{Ehi}(φ) ≤ 12000` and `w_{Ehi}(φ) ≥ aMin ≥ 1/2`
      have hw_ub : Ehi.halfWidth (cosU T φ, sinU T φ) ≤ 12000 := by
        unfold halfWidth; rw [hax φ]
        have hq : Ehi.aMax ^ 2 * cosU T (φ - ψ) ^ 2 + Ehi.aMin ^ 2 * sinU T (φ - ψ) ^ 2 ≤ 12000 ^ 2 := by
          have h1 : Ehi.aMax ^ 2 * cosU T (φ - ψ) ^ 2 ≤ 11200 ^ 2 := by
            have hc2 : cosU T (φ - ψ) ^ 2 ≤ (11200 / Ehi.aMax) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcos_φ 2
            have hm := mul_le_mul_of_nonneg_left hc2 (sq_nonneg Ehi.aMax)
            have hid : Ehi.aMax ^ 2 * (11200 / Ehi.aMax) ^ 2 = 11200 ^ 2 := by
              field_simp [(aMax_pos T Ehi).ne']
            linarith
          have h2 : Ehi.aMin ^ 2 * sinU T (φ - ψ) ^ 2 ≤ 9 := by
            have hs2 : sinU T (φ - ψ) ^ 2 ≤ 1 := by
              linarith [cosU_sq_add_sinU_sq T (φ - ψ), sq_nonneg (cosU T (φ - ψ))]
            have ha2 : Ehi.aMin ^ 2 ≤ 9 := by nlinarith only [haMin_le, aMin_pos T Ehi]
            nlinarith only [ha2, hs2, sq_nonneg Ehi.aMin, sq_nonneg (sinU T (φ - ψ))]
          linarith
        have h := sqrtU_le_sqrtU T hq
        rwa [sqrtU_sq_eq_abs, abs_of_pos (by norm_num : (0 : T.carrier) < 12000)] at h
      have hw_lb : (1 / 2 : T.carrier) ≤ Ehi.halfWidth (cosU T φ, sinU T φ) := by
        unfold halfWidth; rw [hax φ]
        have hq : (1 / 2 : T.carrier) ^ 2 ≤
            Ehi.aMax ^ 2 * cosU T (φ - ψ) ^ 2 + Ehi.aMin ^ 2 * sinU T (φ - ψ) ^ 2 := by
          have hsc := cosU_sq_add_sinU_sq T (φ - ψ)
          have hle := aMin_le_aMax T Ehi
          have h1 : Ehi.aMin ^ 2 ≤ Ehi.aMax ^ 2 := pow_le_pow_left₀ (aMin_pos T Ehi).le hle 2
          have h2 : (1 / 4 : T.carrier) ≤ Ehi.aMin ^ 2 := by nlinarith only [haMin_ge]
          nlinarith only [h1, h2, hsc, sq_nonneg (cosU T (φ - ψ)), sq_nonneg (sinU T (φ - ψ))]
        have h := sqrtU_le_sqrtU T hq
        rwa [sqrtU_sq_eq_abs, abs_of_pos (by norm_num : (0 : T.carrier) < 1 / 2)] at h
      -- `det Ehi = aMin² * aMax²`, so `R_{Ehi}(φ) ≥ (1/4) aMax² / 12000³ ≥ 100000`
      have hdet_eq : Ehi.det = Ehi.aMin ^ 2 * Ehi.aMax ^ 2 := by
        have h := aMin_mul_aMax T Ehi
        have hsq := congrArg (· ^ 2) h
        rw [mul_pow, sqrtU_sq T Ehi.det_pos.le] at hsq
        exact hsq.symm
      have hR_lb : (100000 : T.carrier) ≤ Ehi.curvRadius φ := by
        unfold curvRadius; rw [hdet_eq]
        have hw3 : (Ehi.halfWidth (cosU T φ, sinU T φ)) ^ 3 ≤ 12000 ^ 3 :=
          pow_le_pow_left₀ (by linarith) hw_ub 3
        have hw3_pos : 0 < (Ehi.halfWidth (cosU T φ, sinU T φ)) ^ 3 := by positivity
        rw [le_div_iff₀ hw3_pos]
        have ha2 : (1 / 4 : T.carrier) ≤ Ehi.aMin ^ 2 := by nlinarith only [haMin_ge]
        have hbig2 : (10 ^ 16 : T.carrier) ^ 2 ≤ Ehi.aMax ^ 2 :=
          pow_le_pow_left₀ (by norm_num) haMax_huge.le 2
        nlinarith only [ha2, hbig2, hw3, sq_nonneg Ehi.aMax]
      have hR_ub : Ehi.curvRadius φ ≤ Ehi.aMax ^ 2 * 80 := by
        unfold curvRadius; rw [hdet_eq]
        have hw3 : (1 / 8 : T.carrier) ≤ (Ehi.halfWidth (cosU T φ, sinU T φ)) ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : T.carrier) ≤ 1 / 2) hw_lb 3; linarith
        rw [div_le_iff₀ (by linarith)]
        have ha2 : Ehi.aMin ^ 2 ≤ 9 := by nlinarith only [haMin_le, aMin_pos T Ehi]
        nlinarith only [ha2, hw3, sq_nonneg Ehi.aMax]
      -- `h_{Ehi}(φ) ≤ 30000` (since `|cPar| ≤ aMax`, `|cos(φ - ψ)| ≤ 11200/aMax`, `|cPerp| ≤ 3`, `w ≤ 12000`)
      have hh_ub : Ehi.supportTheta φ ≤ 30000 := by
        rw [hsup_form φ]
        have h1 : cPar * cosU T (φ - ψ) ≤ 11200 := by
          have habs : |cPar * cosU T (φ - ψ)| ≤ ((995 / 1000 : T.carrier) * Ehi.aMax) * (11200 / Ehi.aMax) := by
            rw [abs_mul]; exact mul_le_mul hcPar_abs hcos_φ (abs_nonneg _) (by positivity)
          have hid : ((995 / 1000 : T.carrier) * Ehi.aMax) * (11200 / Ehi.aMax) = 11144 := by
            field_simp [(aMax_pos T Ehi).ne']; ring
          have := (abs_le.mp habs).2; linarith
        have h2 : cPerp * sinU T (φ - ψ) ≤ 3 := by
          have hsin1 : |sinU T (φ - ψ)| ≤ 1 := by
            have hsc := cosU_sq_add_sinU_sq T (φ - ψ)
            have hsq : |sinU T (φ - ψ)| ^ 2 ≤ 1 ^ 2 := by
              rw [sq_abs]; nlinarith only [hsc, sq_nonneg (cosU T (φ - ψ))]
            exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) zero_le_one hsq
          have habs : |cPerp * sinU T (φ - ψ)| ≤ 3 := by
            rw [abs_mul]; nlinarith only [hcPerp_abs, hsin1, abs_nonneg (sinU T (φ - ψ))]
          exact (abs_le.mp habs).2
        have h3 : sqrtU T (Ehi.aMax ^ 2 * cosU T (φ - ψ) ^ 2 + Ehi.aMin ^ 2 * sinU T (φ - ψ) ^ 2) ≤ 12000 := by
          simpa only [halfWidth, hax φ] using hw_ub
        linarith
      have hh_lb : 0 ≤ Ehi.supportTheta φ := by
        have h1 := (subset_iff_supportTheta_le T E₀ Ehi).mp hsub φ
        have h2 := (abs_sub_le_iff.mp (hnd0 φ)).2
        linarith
      -- `|E₀.supportDeriv2 φ| ≤ 10 η ≤ 1` (by `nearDisk_deriv2_ultra` on `E₀ ⊆ unitDisk`)
      have hd2_0 : |E₀.supportDeriv2 φ| ≤ 1 := by
        have hnd_u : (unitDisk T).nearDisk η := fun t => by
          rw [unitDisk_supportTheta]; simpa using hη0
        have h := (nearDisk_deriv2_ultra T E₀ (unitDisk T) η hη0 hη20
          (by rwa [unitDisk_toSet]) (by rw [unitDisk_toSet]) hnd0 hnd_u).1 φ
        have hud2 : (unitDisk T).supportDeriv2 φ = 0 := unitDisk_supportDeriv2 T φ
        rw [hud2, zero_sub, abs_neg] at h
        linarith
      have hd2_0_lo := (abs_le.mp hd2_0).1
      have hd2_0_hi := (abs_le.mp hd2_0).2
      have haMax_sq_big : (10000 : T.carrier) ≤ Ehi.aMax ^ 2 := by
        nlinarith only [haMax_huge]
      have hd2_hi : Ehi.supportDeriv2 φ = Ehi.curvRadius φ - Ehi.supportTheta φ := rfl
      rw [hd2_hi]
      exact ⟨by linarith, by linarith⟩
    have htay := (taylor2_boundsU T E₀ Ehi hd2_near (θ₁ := θ_hi) (θ₂ := θ)
      (by linarith) (by linarith)
      (by linarith [(abs_le.mp hfar.le).1]) (by linarith [(abs_le.mp hfar.le).2])).1
    dsimp only at htay
    rw [hderiv0, zero_mul, add_zero] at htay
    have hmin_nn : 0 ≤ Ehi.supportTheta θ_hi - E₀.supportTheta θ_hi :=
      sub_nonneg.mpr ((subset_iff_supportTheta_le T E₀ Ehi).mp hsub θ_hi)
    linarith

/-! ### Part 4: Track A ↔ Track B Interface Theorem `thm_3_6_nonosc_full_diam` -/

set_option maxHeartbeats 800000 in
/-- **Theorem 3.6 (Full-Diameter Interface for `thm:branchM1`, `r = 2, χ₁* = χ₂* = p`):**
Refutes over every `T : UltraTree` a 3-slice `[4]^2 × Fin 3` Case-I-on-middle-slice ellipse order
normalized at `E 2 2 1 = B²_T` with full-diameter inner shadow `[-1, 1] × {0}` on `(2, 2, 0)`,
infinite outer area + `muMax ≥ 1/2` on `(0, 2, 2)`, and the 5 required witnesses of `lem:join_meet`
and the bridge pair inside `[-1/4, 1/4]`. -/
theorem thm_3_6_nonosc_full_diam (T : UltraTree)
    (E : Fin 4 → Fin 4 → Fin 3 → ShapeEllipseU T)
    (hmono : ∀ i₁ j₁ t₁ i₂ j₂ t₂, i₁ ≤ i₂ → j₁ ≤ j₂ → t₁ ≤ t₂ →
      (E i₁ j₁ t₁).toSet ⊆ (E i₂ j₂ t₂).toSet)
    (hnorm : E 2 2 1 = ShapeEllipseU.unitDisk T)
    (hCaseI : ∃ η : T.carrier, 0 ≤ η ∧ IsInfinitesimal η ∧
      ∀ i j, (E i j 1).nearDisk η)
    (hInnerArea : IsInfinitesimal (E 2 2 0).area)
    (hInnerDiam : ∃ δ : T.carrier, 0 ≤ δ ∧ IsInfinitesimal δ ∧
      1 - δ ≤ (E 2 2 0).supportFn (1, 0) ∧
      1 - δ ≤ (E 2 2 0).supportFn (-1, 0))
    (hOuterArea : IsInfinite (E 0 2 2).area)
    (hOuterMu : (1 / 2 : T.carrier) ≤ (E 0 2 1).muMax (E 0 2 2))
    -- 5 witness pairs on `m=(0,2), u=(1,2), w=(2,2), y3=(2,1), z3=(0,3)` in `[-1/4, 1/4]`:
    (hwit_my : ∃ θ : T.carrier, |θ| ≤ (1 / 4 : T.carrier) ∧
      (E 2 1 1).supportTheta θ < (E 0 2 0).supportTheta θ)
    (hwit_yu : ∃ θ : T.carrier, |θ| ≤ (1 / 4 : T.carrier) ∧
      (E 1 2 1).supportTheta θ < (E 2 1 0).supportTheta θ)
    (hwit_zw : ∃ θ : T.carrier, |θ| ≤ (1 / 4 : T.carrier) ∧
      (E 2 2 2).supportTheta θ < (E 0 3 1).supportTheta θ)
    (hwit_uz : ∃ θ : T.carrier, |θ| ≤ (1 / 4 : T.carrier) ∧
      (E 0 3 2).supportTheta θ < (E 1 2 1).supportTheta θ)
    (hwit_wm : ∃ θ : T.carrier, |θ| ≤ (1 / 4 : T.carrier) ∧
      (E 0 2 2).supportTheta θ < (E 2 2 0).supportTheta θ) :
    False := by
  obtain ⟨η, hη0, hη_inf, hnd⟩ := hCaseI
  obtain ⟨δ, hδ0, hδ_inf, hR, hL⟩ := hInnerDiam
  have hwB : (E 2 2 1).toSet ⊆ unitDisk2DU T := by rw [hnorm, unitDisk_toSet]
  have h220B : (E 2 2 0).toSet ⊆ unitDisk2DU T :=
    (hmono 2 2 0 2 2 1 le_rfl le_rfl (by decide)).trans hwB
  -- Inner chord basin on `E 2 2 0 ⊆ B²_T`
  obtain ⟨θ_lo, hθlo_abs, hquad_lo⟩ :=
    lem_3_6_chord_basin_full_diam (E 2 2 0) h220B hInnerArea hδ0 hδ_inf hR hL
  -- Note: `E 0 3 1` might not be `⊆ B²_T` since `3 > 2`, so work in the `E 2 3 1 = B²_T` frame?
  -- WAIT: `z3 = (0, 3)` has `j = 3 > 2`, so `E 0 3 1` is NOT necessarily `⊆ E 2 2 1 = B²_T`,
  -- ONLY `nearDisk η`! Wait: `E 0 3 1.nearDisk η` implies `E 0 3 1 ⊆ (1 + η) B²_T`, so scaling
  -- all ellipses by `(1 + η)⁻¹` puts `E 0 3 1, E 2 2 1 ⊆ B²_T` with `nearDisk (2 η)`!
  -- Even simpler: scale all ellipses by `s := (1 + η)⁻¹` via `affineMap s 0 0 s 0 0`!
  have h1p_pos : (0 : T.carrier) < 1 + η := by linarith
  let sc : T.carrier := (1 + η)⁻¹
  have hsc_pos : 0 < sc := inv_pos.mpr h1p_pos
  have hsc_det : sc * sc - 0 * 0 ≠ 0 := by simp [hsc_pos.ne']
  let Es : Fin 4 → Fin 4 → Fin 3 → ShapeEllipseU T := fun i j t =>
    (E i j t).affineMap sc 0 0 sc 0 0 hsc_det
  have hEs_sub : ∀ i₁ j₁ t₁ i₂ j₂ t₂, i₁ ≤ i₂ → j₁ ≤ j₂ → t₁ ≤ t₂ →
      (Es i₁ j₁ t₁).toSet ⊆ (Es i₂ j₂ t₂).toSet := fun _ _ _ _ _ _ h1 h2 h3 =>
    (affineMap_subset_iff _ _ _ _ _ _ _ _ hsc_det).mpr (hmono _ _ _ _ _ _ h1 h2 h3)
  have hEs_sup : ∀ i j t θ, (Es i j t).supportTheta θ = sc * (E i j t).supportTheta θ := fun i j t θ => by
    unfold Es supportTheta
    rw [affineMap_supportFn]
    simp only [zero_mul, add_zero, zero_add]
    simp only [supportFn, halfWidth, quadForm]
    have hq : (E i j t).s11 * (sc * cosU T θ) ^ 2 +
        2 * (E i j t).s12 * (sc * cosU T θ) * (sc * sinU T θ) +
        (E i j t).s22 * (sc * sinU T θ) ^ 2 =
        sc ^ 2 * ((E i j t).s11 * cosU T θ ^ 2 +
        2 * (E i j t).s12 * cosU T θ * sinU T θ +
        (E i j t).s22 * sinU T θ ^ 2) := by ring
    rw [hq, sqrtU_mul T (sq_nonneg sc), sqrtU_sq_eq_abs, abs_of_pos hsc_pos]
    ring
  have hEs_subB : ∀ i j, (Es i j 1).toSet ⊆ unitDisk2DU T := fun i j => by
    rw [← unitDisk_toSet, subset_iff_supportTheta_le]
    intro θ
    rw [hEs_sup]
    have hle : (E i j 1).supportTheta θ ≤ 1 + η := by
      have := (abs_sub_le_iff.mp (hnd i j θ)).1; linarith
    have hu : (unitDisk T).supportTheta θ = 1 := unitDisk_supportTheta T θ
    rw [hu]
    have hmul := mul_le_mul_of_nonneg_left hle hsc_pos.le
    have h1 : sc * (1 + η) = 1 := inv_mul_cancel₀ h1p_pos.ne'
    linarith
  have hEs_nd : ∀ i j, (Es i j 1).nearDisk (2 * η) := fun i j θ => by
    rw [hEs_sup]
    have h := abs_sub_le_iff.mp (hnd i j θ)
    have hsc_le1 : sc ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h1 : sc * (E i j 1).supportTheta θ - 1 ≤ 2 * η := by
      have hm := mul_le_mul_of_nonneg_left (show (E i j 1).supportTheta θ ≤ 1 + η by linarith) hsc_pos.le
      have hinv : sc * (1 + η) = 1 := inv_mul_cancel₀ h1p_pos.ne'
      linarith
    have h2 : 1 - sc * (E i j 1).supportTheta θ ≤ 2 * η := by
      have hm := mul_le_mul_of_nonneg_left (show 1 - η ≤ (E i j 1).supportTheta θ by linarith) hsc_pos.le
      have hsc_lb : (1 + η) * (1 - 2 * η) ≤ 1 - η := by nlinarith only [hη0]
      have hsc_lb2 : 1 - 2 * η ≤ sc * (1 - η) := by
        have hm2 := mul_le_mul_of_nonneg_left hsc_lb hsc_pos.le
        have hinv : sc * ((1 + η) * (1 - 2 * η)) = 1 - 2 * η := by
          rw [← mul_assoc, inv_mul_cancel₀ h1p_pos.ne', one_mul]
        linarith
      linarith
    exact abs_sub_le_iff.mpr ⟨h1, h2⟩
  -- Outer slab wedge on `E 0 2 1 ⊆ E 0 2 2`: first note `|ψB| ≤ 1/8` from `hwit_wm`!
  obtain ⟨ψB, hψB_abs, hψB_lt⟩ := hwit_wm
  have hψB_tight : |ψB| ≤ (1 / 8 : T.carrier) := by
    -- `h(2,2,0)(ψB) > h(0,2,2)(ψB) ≥ h(0,2,1)(ψB) ≥ 1 - η`, so `(1/8)(ψB - θ_lo)² ≤ 1 - h(2,2,0)(ψB) < η`!
    have h01 : 1 - η ≤ (E 0 2 1).supportTheta ψB := by
      have := (abs_sub_le_iff.mp (hnd 0 2 ψB)).2; linarith
    have h02 : (E 0 2 1).supportTheta ψB ≤ (E 0 2 2).supportTheta ψB :=
      (subset_iff_supportTheta_le T _ _).mp (hmono 0 2 1 0 2 2 le_rfl le_rfl (by decide)) ψB
    have hqB := hquad_lo ψB hψB_abs
    have hq0 := hquad_lo 0 (by norm_num)
    have h0_val : 1 - (E 2 2 0).supportTheta 0 ≤ δ := by
      have h0 : (E 2 2 0).supportTheta 0 = (E 2 2 0).supportFn (1, 0) := by
        unfold supportTheta; rw [cosU_zero, sinU_zero]
      rw [h0]; linarith
    have hη_sm : η < (1 / 10000 : T.carrier) := by
      have h := (isInfinitesimal_iff_lt.mp hη_inf) (1 / 10000) (by norm_num)
      rw [abs_of_nonneg hη0] at h
      have hc : ofReal T (1 / 10000 : ℝ) = (1 / 10000 : T.carrier) := by rw [map_div₀, map_one, map_ofNat]
      linarith
    have hδ_sm : δ < (1 / 10000 : T.carrier) := by
      have h := (isInfinitesimal_iff_lt.mp hδ_inf) (1 / 10000) (by norm_num)
      rw [abs_of_nonneg hδ0] at h
      have hc : ofReal T (1 / 10000 : ℝ) = (1 / 10000 : T.carrier) := by rw [map_div₀, map_one, map_ofNat]
      linarith
    have hd1 : |ψB - θ_lo| ≤ (1 / 20 : T.carrier) := by
      have hsq : |ψB - θ_lo| ^ 2 ≤ (1 / 20 : T.carrier) ^ 2 := by rw [sq_abs]; linarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) hsq
    have hd2 : |θ_lo| ≤ (1 / 20 : T.carrier) := by
      have hsq : |θ_lo| ^ 2 ≤ (1 / 20 : T.carrier) ^ 2 := by
        have : (0 - θ_lo) ^ 2 = |θ_lo| ^ 2 := by rw [zero_sub, neg_sq, sq_abs]
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) hsq
    have htri : |ψB| ≤ |ψB - θ_lo| + |θ_lo| := by
      calc |ψB| = |(ψB - θ_lo) + θ_lo| := by ring_nf
        _ ≤ |ψB - θ_lo| + |θ_lo| := abs_add_le _ _
    linarith
  have hψB_fin : (E 0 2 2).supportTheta ψB ≤ 2 := by
    have hle : (E 2 2 0).supportTheta ψB ≤ 1 := by
      have hsub220 : (E 2 2 0).toSet ⊆ (unitDisk T).toSet := by rw [unitDisk_toSet]; exact h220B
      have := (subset_iff_supportTheta_le T _ _).mp hsub220 ψB
      rw [unitDisk_supportTheta] at this; exact this
    linarith
  have h021B : (E 0 2 1).toSet ⊆ unitDisk2DU T :=
    (hmono 0 2 1 2 2 1 (by decide) le_rfl le_rfl).trans hwB
  obtain ⟨θ_hi, _hθhi_abs, hquad_hi⟩ :=
    outer_slab_quadratic_bound (E 0 2 1) (E 0 2 2) hη0 hη_inf h021B (hnd 0 2)
      (hmono 0 2 1 0 2 2 le_rfl le_rfl (by decide)) hOuterArea hOuterMu hψB_tight hψB_fin
  -- Check `sc ≥ 1/2` so scaled quadratic constants stay `≥ 1/16` and `≥ 1/2`!
  have hsc_ge : (1 / 2 : T.carrier) ≤ sc := by
    have hη1 : η ≤ 1 := by
      have h := (isInfinitesimal_iff_lt.mp hη_inf) 1 one_pos
      rw [abs_of_nonneg hη0, map_one] at h; exact h.le
    rw [show sc = (1 + η)⁻¹ from rfl, le_inv_comm₀ (by norm_num) h1p_pos]
    linarith
  -- Apply `wedge_five_witness_contradiction` on the scaled ellipses `Es`!
  have h2η_inf : IsInfinitesimal (2 * η) := by
    have h2 : IsFinite (2 : T.carrier) := ⟨2, by rw [abs_of_pos two_pos, map_ofNat]⟩
    exact h2.mul_infinitesimal hη_inf
  refine wedge_five_witness_contradiction (T := T)
    (Em := Es 0 2 1) (Eu := Es 1 2 1) (Ew := Es 2 2 1) (Ey := Es 2 1 1) (Ez := Es 0 3 1)
    (Ew_lo := Es 2 2 0) (Em_hi := Es 0 2 2)
    (η := 2 * η) (by linarith) h2η_inf
    (hEs_sub 0 2 1 1 2 1 (by decide) le_rfl le_rfl)
    (hEs_sub 1 2 1 2 2 1 (by decide) le_rfl le_rfl)
    (hEs_sub 2 1 1 2 2 1 le_rfl (by decide) le_rfl)
    (hEs_sub 0 2 1 0 3 1 le_rfl (by decide) le_rfl)
    (hEs_subB 2 2) (hEs_subB 0 3)
    (hEs_nd 0 2) (hEs_nd 1 2) (hEs_nd 2 2) (hEs_nd 2 1) (hEs_nd 0 3)
    (I := fun θ => |θ| ≤ (1 / 4 : T.carrier))
    (c_lo := 1 / 16) (c_hi := 1 / 2) (by norm_num) (by norm_num)
    (θ_lo := θ_lo) (θ_hi := θ_hi)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro θ hI
    rw [hEs_sup, hEs_sup, ← mul_sub]
    have hw1 : (E 2 2 1).supportTheta θ = 1 := by
      rw [hnorm]; exact unitDisk_supportTheta T θ
    rw [hw1]
    have hq := hquad_lo θ hI
    have hc : ofReal T (1 / 16 : ℝ) = (1 / 16 : T.carrier) := by rw [map_div₀, map_one, map_ofNat]
    rw [hc]
    nlinarith only [hq, hsc_ge, sq_nonneg (θ - θ_lo)]
  · intro θ hI
    rw [hEs_sup, hEs_sup, ← mul_sub]
    have hq := hquad_hi θ hI
    have hc : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by rw [map_div₀, map_one, map_ofNat]
    rw [hc]
    nlinarith only [hq, hsc_ge, sq_nonneg (θ - θ_hi)]
  · obtain ⟨θ, hI, hlt⟩ := hwit_my
    refine ⟨θ, hI, ?_, ?_⟩
    · rw [hEs_sup, hEs_sup]
      have hm := (subset_iff_supportTheta_le T _ _).mp (hmono 0 2 0 0 2 1 le_rfl le_rfl (by decide)) θ
      exact mul_lt_mul_of_pos_left (lt_of_lt_of_le hlt hm) hsc_pos
    · rw [hEs_sup, hEs_sup]
      have hm := (subset_iff_supportTheta_le T _ _).mp (hmono 0 2 0 2 2 0 (by decide) le_rfl le_rfl) θ
      exact mul_lt_mul_of_pos_left (lt_of_lt_of_le hlt hm) hsc_pos
  · obtain ⟨θ, hI, hlt⟩ := hwit_yu
    refine ⟨θ, hI, ?_, ?_⟩
    · rw [hEs_sup, hEs_sup]
      have hm := (subset_iff_supportTheta_le T _ _).mp (hmono 2 1 0 2 1 1 le_rfl le_rfl (by decide)) θ
      exact mul_lt_mul_of_pos_left (lt_of_lt_of_le hlt hm) hsc_pos
    · rw [hEs_sup, hEs_sup]
      have hm := (subset_iff_supportTheta_le T _ _).mp (hmono 2 1 0 2 2 0 le_rfl (by decide) le_rfl) θ
      exact mul_lt_mul_of_pos_left (lt_of_lt_of_le hlt hm) hsc_pos
  · obtain ⟨θ, hI, hlt⟩ := hwit_zw
    refine ⟨θ, hI, ?_, ?_⟩
    · rw [hEs_sup, hEs_sup]
      have hm := (subset_iff_supportTheta_le T _ _).mp (hmono 2 2 1 2 2 2 le_rfl le_rfl (by decide)) θ
      exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hm hlt) hsc_pos
    · rw [hEs_sup, hEs_sup]
      have hm := (subset_iff_supportTheta_le T _ _).mp (hmono 0 2 2 2 2 2 (by decide) le_rfl le_rfl) θ
      exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hm hlt) hsc_pos
  · obtain ⟨θ, hI, hlt⟩ := hwit_uz
    refine ⟨θ, hI, ?_, ?_⟩
    · rw [hEs_sup, hEs_sup]
      have hm := (subset_iff_supportTheta_le T _ _).mp (hmono 0 3 1 0 3 2 le_rfl le_rfl (by decide)) θ
      exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hm hlt) hsc_pos
    · rw [hEs_sup, hEs_sup]
      have hm := (subset_iff_supportTheta_le T _ _).mp (hmono 0 2 2 0 3 2 le_rfl (by decide) le_rfl) θ
      exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hm hlt) hsc_pos
  · exact ⟨ψB, hψB_abs, by rw [hEs_sup, hEs_sup]; exact mul_lt_mul_of_pos_left hψB_lt hsc_pos⟩

/-! ### Part 5: Exact Dual-Quartic `A₂` Identity (`lem:A2_identity(2)`) -/

/-- **Lemma 3.2(2) (`lem:A2_identity(2)`):** Exact algebraic identity expressing `dualCoeff0`,
`dualCoeff2`, and `dualCoeff4` in terms of `Δ₀ := 1 - h_E(0, 1)`, `w₀ := w_E(0, 1) = √s22`,
`x_* := cx + s12 / w₀`, and `R_E(0, 1) = det / w₀³`. -/
lemma lem_3_2_A2_identity_exact {T : UltraTree} (e : ShapeEllipseU T) :
    let w₀ := sqrtU T e.s22
    let Δ₀ := 1 - (e.cy + w₀)
    let x_star := e.cx + e.s12 / w₀
    let R₀ := e.det / w₀ ^ 3
    e.dualCoeff0 = Δ₀ * (Δ₀ + 2 * w₀) ∧
    e.dualCoeff2 = 4 * (Δ₀ + w₀ * (1 - R₀) + x_star ^ 2 - 2 * x_star * (e.s12 / w₀) -
      (1 / 2) * Δ₀ ^ 2 - Δ₀ * w₀) ∧
    e.dualCoeff4 = (2 - Δ₀ - w₀) ^ 2 - w₀ ^ 2 := by
  dsimp only
  set w₀ := sqrtU T e.s22
  have hw₀_pos : 0 < w₀ := sqrtU_pos T e.s22_pos
  have hw₀_sq : w₀ ^ 2 = e.s22 := sqrtU_sq T e.s22_pos.le
  refine ⟨?_, ?_, ?_⟩
  · unfold ShapeEllipseU.dualCoeff0; rw [← hw₀_sq]; ring
  · unfold ShapeEllipseU.dualCoeff2 ShapeEllipseU.det
    field_simp [hw₀_pos.ne']
    rw [← hw₀_sq]; ring
  · unfold ShapeEllipseU.dualCoeff4; rw [← hw₀_sq]; ring

end EllipseOrders
