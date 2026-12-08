module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.TwoSliceStage2C

@[expose] public section

noncomputable section

/-!
# Stage 2D of `thm:wall1` — Unified Single-Pass Subcase-2b Engine

Implements the complete single-pass Stage-2 engine `stage2_single_pass_subcase2b` used identically
by BOTH Pass 1 (unrotated) and Pass 2 (`R_{-φ_*}`-rotated):

1. Defines the pure-`C0` parameter thresholds:
   - `stage2_K4_req C0 := 10^23 * (1 + C0)^4`
   - `stage2_C0_boost C0 := 4000 * (1 + C0) * (stage2_K4_req C0)^3`
   - `stage2_Ch_req C0 := 4 * 10^12 * (1 + stage2_C0_boost C0)^2 + 1`
   and the grid-size tower `stage2_L_core → stage2_N1 → stage2_N_G → stage2_N_rat → stage2_M_req`.
2. Refutes Case 1 (`k0 ≠ k4 ∨ isGrow0 ≠ isGrow4`) via `stage2_case1_refute`.
3. Runs anchor-aligned `ratio_ramsey_ultra` on interior `[1, M - 2]³` and refutes Subcase 2a
   (`∃ j, cStar j ≠ 0`) via `stage2_case2a_refute`.
4. Extracts universal edge-ratio stability (`stage2_subcase2b_edge_ratio_bounds`), refutes
   `r_G ≳ 1` via `stage2_balanced_pole_refute`, and obtains `0 < r_G`, `IsInfinitesimal r_G`,
   `r_G ^ 4 = R4_ref`.
5. On the `(m1 + 1)`-margin interior `G_int ≅ [N1]³ ⊆ G`, normalizes by `e_top := E_G top_int true`,
   boosts by `g_{r_G}`, proves `sTilde`-nearDisk + `lem_4_6_boost_floor` ceiling floor, and invokes
   `ceiling_lock_single_zero` to lock a subgrid `H* ≅ [L_core]³ ⊆ G_int` to a single standard unit
   vector `p1 ∈ S¹_ℝ`.
6. Refutes BOTH poles `p1 = (0, +1)` and `p1 = (0, -1)` (the latter via `rotate_pi_northNorm_and_coeffs`)
   using `stage2_balanced_pole_refute`.
7. Produces `w0 ≠ 0`, `θ0` (`(sin θ0, cos θ0) = uStereo w0 = p1`), `G`, `G_int`, `H*`, `e_top`,
   `rG`, `sTilde`, `a4G`, together with all estimates needed by `stage2_subcase2b_extract_pinned_box`
   and `stage2_subcase2b_pullback_pin`!
-/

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

/-! ### Part 1: Pure-`C0` Thresholds & Size Tower -/

/-- Subcase-2a/2b ratio-Ramsey threshold `K4 ≥ 10^23 * (1 + C0)^4`. -/
def stage2_K4_req (C0 : ℕ) : ℝ := 10 ^ 23 * (1 + (C0 : ℝ)) ^ 4

lemma stage2_K4_req_ge_2 (C0 : ℕ) : 2 ≤ stage2_K4_req C0 := by
  unfold stage2_K4_req
  have h1 : (1 : ℝ) ≤ (1 + (C0 : ℝ)) ^ 4 := one_le_pow₀ (by linarith [show (0 : ℝ) ≤ (C0 : ℝ) from Nat.cast_nonneg C0])
  nlinarith

lemma stage2_K4_req_gt_1 (C0 : ℕ) : 1 < stage2_K4_req C0 := by
  linarith [stage2_K4_req_ge_2 C0]

/-- Boosted (and `R_π`-rotated boosted) balance constant `C0_boost(C0) = 4000 (1 + C0) K4³`. -/
def stage2_C0_boost (C0 : ℕ) : ℝ := 4000 * (1 + (C0 : ℝ)) * (stage2_K4_req C0) ^ 3

lemma stage2_C0_boost_nonneg (C0 : ℕ) : 0 ≤ stage2_C0_boost C0 := by
  unfold stage2_C0_boost; have := stage2_K4_req_ge_2 C0; positivity

/-- Required `IsLexFactor` strength `Ch_req(C0)` on input `S` so that after 1 restriction to `G`
and boost factor-4 loss, `Ch_G / 4 ≥ 10^12 * (1 + C0_boost(C0))^2`! -/
def stage2_Ch_req (C0 : ℕ) : ℝ := 4 * 10 ^ 12 * (1 + stage2_C0_boost C0) ^ 2 + 2

lemma stage2_Ch_req_ge_case1 (C0 : ℕ) : 10 ^ 12 * (1 + (C0 : ℝ)) ^ 2 + 2 ≤ stage2_Ch_req C0 := by
  unfold stage2_Ch_req
  have h1 : (C0 : ℝ) ≤ stage2_C0_boost C0 := by
    unfold stage2_C0_boost
    have hK : (1 : ℝ) ≤ (stage2_K4_req C0) ^ 3 := one_le_pow₀ (by linarith [stage2_K4_req_ge_2 C0])
    nlinarith
  have hnn : 0 ≤ (C0 : ℝ) := Nat.cast_nonneg C0
  nlinarith

/-- Locked boosted subgrid side `L_core(m1, L_out) = max (2 * wall1_m2 + 3) (max (2 * m1 + 4) L_out)`. -/
def stage2_L_core (m1 L_out : ℕ) : ℕ :=
  max (2 * wall1_m2 + 3) (max (2 * m1 + 4) L_out)

lemma stage2_L_core_ge_3 (m1 L_out : ℕ) : 3 ≤ stage2_L_core m1 L_out := by
  have := wall1_m2_ge_4; dsimp only [stage2_L_core]; omega

lemma stage2_L_core_ge_m2 (m1 L_out : ℕ) : 2 * wall1_m2 + 3 ≤ stage2_L_core m1 L_out :=
  le_max_left _ _

lemma stage2_L_core_ge_2m1 (m1 L_out : ℕ) : 2 * m1 + 4 ≤ stage2_L_core m1 L_out :=
  le_trans (le_max_left _ _) (le_max_right _ _)

lemma stage2_L_core_ge_out (m1 L_out : ℕ) : L_out ≤ stage2_L_core m1 L_out :=
  le_trans (le_max_right _ _) (le_max_right _ _)

/-- Ceiling-lock box side `N1(m1, L_out) := M_antip(L_core(m1, L_out))`. -/
def stage2_N1 (m1 L_out : ℕ) : ℕ :=
  Classical.choose (ceiling_lock_single_zero (stage2_L_core m1 L_out) (stage2_L_core_ge_3 m1 L_out))

lemma stage2_N1_ge (m1 L_out : ℕ) : stage2_L_core m1 L_out + 2 ≤ stage2_N1 m1 L_out :=
  (Classical.choose_spec (ceiling_lock_single_zero (stage2_L_core m1 L_out) (stage2_L_core_ge_3 m1 L_out))).1

/-- Ratio-Ramsey output grid side `N_G(m1, L_out) := max (2 * m1 + 5) (N1 + 2 * m1 + 2)`. -/
def stage2_N_G (m1 L_out : ℕ) : ℕ :=
  max (2 * m1 + 5) (stage2_N1 m1 L_out + 2 * m1 + 2)

/-- Interior ratio-Ramsey input side `N_rat(C0, m1, L_out)`. -/
def stage2_N_rat (C0 m1 L_out : ℕ) : ℕ :=
  Classical.choose (ratio_ramsey_ultra (stage2_K4_req C0) (stage2_K4_req_gt_1 C0) (stage2_N_G m1 L_out - 2))

/-- Single-pass input grid side `stage2_M_req(C0, m1, L_out)`. -/
def stage2_M_req (C0 m1 L_out : ℕ) : ℕ :=
  max (2 * m1 + 4) (stage2_N_rat C0 m1 L_out + 2)

lemma stage2_M_req_ge_2m1 (C0 m1 L_out : ℕ) : 2 * m1 + 4 ≤ stage2_M_req C0 m1 L_out :=
  le_max_left _ _

lemma stage2_M_req_ge_N_G (C0 m1 L_out : ℕ) : stage2_N_G m1 L_out ≤ stage2_M_req C0 m1 L_out := by
  have h1 : stage2_N_G m1 L_out - 2 ≤ stage2_N_rat C0 m1 L_out :=
    (Classical.choose_spec (ratio_ramsey_ultra (stage2_K4_req C0) (stage2_K4_req_gt_1 C0) (stage2_N_G m1 L_out - 2))).1
  have h2 : stage2_N_rat C0 m1 L_out + 2 ≤ stage2_M_req C0 m1 L_out := le_max_right _ _
  omega

/-! ### Part 2: Elementary Boost, Quartic-Gap, and Unit-Circle Helpers -/

/-- Tight `[4/5, 5/4] * rG²` transfer of south-pole support differences under `boostShapeEllipseU · rG`
for ANY two ellipses `e₁, e₂ ⊆ unitDisk2DU T` with infinitesimal `1 - e_i.supportFn (0, -1)`! -/
lemma boost_south_diff_tight {T : UltraTree}
    (e₁ e₂ : ShapeEllipseU T) (h1B : e₁.toSet ⊆ unitDisk2DU T) (h2B : e₂.toSet ⊆ unitDisk2DU T)
    (hle : e₁.supportFn (0, -1) ≤ e₂.supportFn (0, -1))
    (h4_1 : IsInfinitesimal (1 - e₁.supportFn (0, -1)))
    (h4_2 : IsInfinitesimal (1 - e₂.supportFn (0, -1)))
    {rG : T.carrier} (hrG_pos : 0 < rG) (hrG_inf : IsInfinitesimal rG) :
    let e₁' := boostShapeEllipseU e₁ rG h1B hrG_pos
    let e₂' := boostShapeEllipseU e₂ rG h2B hrG_pos
    (4 / 5 : T.carrier) * rG ^ 2 * (e₂.supportFn (0, -1) - e₁.supportFn (0, -1)) ≤
      e₂'.supportFn (0, -1) - e₁'.supportFn (0, -1) ∧
    e₂'.supportFn (0, -1) - e₁'.supportFn (0, -1) ≤
      (5 / 4 : T.carrier) * rG ^ 2 * (e₂.supportFn (0, -1) - e₁.supportFn (0, -1)) := by
  set α := (rG⁻¹ + rG) / 2
  set β := (rG⁻¹ - rG) / 2
  have hab : α ^ 2 - β ^ 2 = 1 := by dsimp only [α, β]; field_simp [hrG_pos.ne']; ring
  have hrG_sm : rG < (1 / 10 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hrG_inf) (1 / 10) (by norm_num)
    rwa [abs_of_pos hrG_pos, map_div₀, map_one, map_ofNat] at h
  have h1m_bd : ∀ (e : ShapeEllipseU T), e.toSet ⊆ unitDisk2DU T → IsInfinitesimal (1 - e.supportFn (0, -1)) →
      0 ≤ 1 - e.supportFn (0, -1) ∧ 1 - e.supportFn (0, -1) ≤ (1 / 10 : T.carrier) := fun e heB hinf => by
    have h1 := (subset_iff_supportFn_le T e (unitDisk T)).mp (by rw [unitDisk_toSet]; exact heB) (0, -1)
    have hu : (unitDisk T).supportFn (0, -1) = 1 := unitDisk_supportFn_of_unit (v := (0, -1)) (by norm_num)
    have hnn : 0 ≤ 1 - e.supportFn (0, -1) := by linarith
    have hlt := (isInfinitesimal_iff_lt.mp hinf) (1 / 10) (by norm_num)
    rw [abs_of_nonneg hnn, map_div₀, map_one, map_ofNat] at hlt
    exact ⟨hnn, hlt.le⟩
  have hden_bd : ∀ (e : ShapeEllipseU T), e.toSet ⊆ unitDisk2DU T → IsInfinitesimal (1 - e.supportFn (0, -1)) →
      (9 / 10 : T.carrier) * rG⁻¹ ≤ α + β * e.supportFn (0, -1) ∧
      α + β * e.supportFn (0, -1) ≤ (11 / 10 : T.carrier) * rG⁻¹ := fun e heB hinf => by
    obtain ⟨hnn, hle10⟩ := h1m_bd e heB hinf
    set δ := 1 - e.supportFn (0, -1)
    have hid : α + β * e.supportFn (0, -1) = rG⁻¹ * (1 - δ / 2) + rG * (δ / 2) := by
      dsimp only [α, β, δ]; ring
    have hinv_pos : 0 < rG⁻¹ := inv_pos.mpr hrG_pos
    have hrG_le_inv : rG ≤ rG⁻¹ := by
      have : rG * rG ≤ 1 := by nlinarith only [hrG_pos, hrG_sm]
      rw [← one_div, le_div_iff₀ hrG_pos]; exact this
    rw [hid]; constructor
    · have : (9 / 10 : T.carrier) ≤ 1 - δ / 2 := by linarith only [hle10]
      nlinarith only [this, hinv_pos, hrG_pos, hnn]
    · have h1 : rG * (δ / 2) ≤ rG⁻¹ * (1 / 20 : T.carrier) := by
        have := mul_le_mul hrG_le_inv (show δ / 2 ≤ 1 / 20 by linarith only [hle10]) (by linarith only [hnn]) hinv_pos.le
        exact this
      nlinarith only [h1, hinv_pos, hnn]
  have hp1 := boostShapeEllipseU_supportFn_poles T e₁ rG h1B hrG_pos
  have hp2 := boostShapeEllipseU_supportFn_poles T e₂ rG h2B hrG_pos
  have hd1 := hden_bd e₁ h1B h4_1
  have hd2 := hden_bd e₂ h2B h4_2
  set D1 := α + β * e₁.supportFn (0, -1)
  set D2 := α + β * e₂.supportFn (0, -1)
  have hD1_pos : 0 < D1 := hp1.2.1
  have hD2_pos : 0 < D2 := hp2.2.1
  have hdiff_eq : (boostShapeEllipseU e₂ rG h2B hrG_pos).supportFn (0, -1) -
      (boostShapeEllipseU e₁ rG h1B hrG_pos).supportFn (0, -1) =
      (e₂.supportFn (0, -1) - e₁.supportFn (0, -1)) / (D1 * D2) := by
    rw [hp2.2.2.2, hp1.2.2.2, div_sub_div _ _ hD2_pos.ne' hD1_pos.ne']
    have hnum : (α * e₂.supportFn (0, -1) + β) * D1 - D2 * (α * e₁.supportFn (0, -1) + β) =
        (α ^ 2 - β ^ 2) * (e₂.supportFn (0, -1) - e₁.supportFn (0, -1)) := by dsimp only [D1, D2]; ring
    rw [hnum, hab, one_mul, mul_comm D2 D1]
  have hinv_pos : 0 < rG⁻¹ := inv_pos.mpr hrG_pos
  have hprod_lo : (81 / 100 : T.carrier) * rG⁻¹ ^ 2 ≤ D1 * D2 := by
    have := mul_le_mul hd1.1 hd2.1 (by positivity) hD1_pos.le
    linarith only [this, show (9 / 10 : T.carrier) * rG⁻¹ * ((9 / 10 : T.carrier) * rG⁻¹) = (81 / 100 : T.carrier) * rG⁻¹ ^ 2 by ring]
  have hprod_hi : D1 * D2 ≤ (121 / 100 : T.carrier) * rG⁻¹ ^ 2 := by
    have := mul_le_mul hd1.2 hd2.2 hD2_pos.le (by positivity)
    linarith only [this, show (11 / 10 : T.carrier) * rG⁻¹ * ((11 / 10 : T.carrier) * rG⁻¹) = (121 / 100 : T.carrier) * rG⁻¹ ^ 2 by ring]
  have hdiff_nn : 0 ≤ e₂.supportFn (0, -1) - e₁.supportFn (0, -1) := sub_nonneg.mpr hle
  have hinv_sq : rG ^ 2 * rG⁻¹ ^ 2 = 1 := by field_simp [hrG_pos.ne']
  dsimp only; rw [hdiff_eq]
  constructor
  · rw [le_div_iff₀ (mul_pos hD1_pos hD2_pos)]
    have h1 := mul_le_mul_of_nonneg_left hprod_hi (show 0 ≤ (4 / 5 : T.carrier) * rG ^ 2 * (e₂.supportFn (0, -1) - e₁.supportFn (0, -1)) by positivity)
    have h2 : (4 / 5 : T.carrier) * rG ^ 2 * (e₂.supportFn (0, -1) - e₁.supportFn (0, -1)) * ((121 / 100 : T.carrier) * rG⁻¹ ^ 2) =
        (484 / 500 : T.carrier) * (e₂.supportFn (0, -1) - e₁.supportFn (0, -1)) := by
      have : rG ^ 2 * rG⁻¹ ^ 2 = 1 := hinv_sq; linear_combination (484 / 500 : T.carrier) * (e₂.supportFn (0, -1) - e₁.supportFn (0, -1)) * this
    linarith only [h1, h2, hdiff_nn]
  · rw [div_le_iff₀ (mul_pos hD1_pos hD2_pos)]
    have h1 := mul_le_mul_of_nonneg_left hprod_lo (show 0 ≤ (5 / 4 : T.carrier) * rG ^ 2 * (e₂.supportFn (0, -1) - e₁.supportFn (0, -1)) by positivity)
    have h2 : (5 / 4 : T.carrier) * rG ^ 2 * (e₂.supportFn (0, -1) - e₁.supportFn (0, -1)) * ((81 / 100 : T.carrier) * rG⁻¹ ^ 2) =
        (405 / 400 : T.carrier) * (e₂.supportFn (0, -1) - e₁.supportFn (0, -1)) := by
      have : rG ^ 2 * rG⁻¹ ^ 2 = 1 := hinv_sq; linear_combination (405 / 400 : T.carrier) * (e₂.supportFn (0, -1) - e₁.supportFn (0, -1)) * this
    linarith only [h1, h2, hdiff_nn]

/-- Quartic support-gap bound for a normalized ellipse `e ⊆ unitDisk2DU T` (`e.nearDisk (1/4)`)
whose dual coefficients obey `A0 ≤ C rG⁴ d4`, `max 0 A2 ≤ C rG² d4`, `A4 ≤ C d4`:
`∀ w, 1 - e.supportFn (uStereoU T w) ≤ 40 * C * d4 * (rG⁴ + w⁴)`. -/
lemma northNorm_gap_le_quartic {T : UltraTree} (e : ShapeEllipseU T)
    (heB : e.toSet ⊆ unitDisk2DU T) (hnd : e.nearDisk (1 / 4 : T.carrier))
    {C_box rG d4 : T.carrier} (hC : 0 ≤ C_box) (hrG : 0 ≤ rG) (hd4 : 0 ≤ d4)
    (hA0 : e.dualCoeff0 ≤ C_box * rG ^ 4 * d4)
    (hA2 : max 0 e.dualCoeff2 ≤ C_box * rG ^ 2 * d4)
    (hA4 : e.dualCoeff4 ≤ C_box * d4) :
    ∀ w : T.carrier, 1 - e.supportFn (uStereoU T w) ≤ 40 * C_box * d4 * (rG ^ 4 + w ^ 4) := by
  have hqb := dualQuartic_coeff_bounds_ultra T e heB
  have hA0_nn : 0 ≤ e.dualCoeff0 := hqb.1
  have hA4_nn : 0 ≤ e.dualCoeff4 := hqb.2.1
  have hsq04 : sqrtU T (e.dualCoeff0 * e.dualCoeff4) ≤ C_box * rG ^ 2 * d4 := by
    have h1 := mul_le_mul hA0 hA4 hA4_nn (by positivity)
    have hsq := sqrtU_sq T (mul_nonneg hA0_nn hA4_nn)
    have hr : (C_box * rG ^ 2 * d4) ^ 2 = C_box * rG ^ 4 * d4 * (C_box * d4) := by ring
    nlinarith only [h1, hsq, hr, sqrtU_nonneg T (e.dualCoeff0 * e.dualCoeff4), show 0 ≤ C_box * rG ^ 2 * d4 by positivity]
  have hΓ : max 0 e.dualCoeff2 + 2 * sqrtU T (e.dualCoeff0 * e.dualCoeff4) ≤ 3 * C_box * rG ^ 2 * d4 := by
    linarith only [hA2, hsq04]
  have hA2_abs : |e.dualCoeff2| ≤ 2 * C_box * rG ^ 2 * d4 := by
    rw [abs_le]; constructor
    · linarith only [hqb.2.2.1, hsq04]
    · exact le_trans (le_max_right _ _) (by linarith only [hA2, show 0 ≤ C_box * rG ^ 2 * d4 by positivity])
  have hA1_abs : |e.dualCoeff1| ≤ 14 * C_box * rG ^ 3 * d4 := by
    have hΓ_nn : 0 ≤ max 0 e.dualCoeff2 + 2 * sqrtU T (e.dualCoeff0 * e.dualCoeff4) :=
      add_nonneg (le_max_left _ _) (mul_nonneg zero_le_two (sqrtU_nonneg _ _))
    have hm := mul_le_mul hA0 hΓ hΓ_nn (by positivity)
    have hsq := sqrtU_sq T (mul_nonneg hA0_nn hΓ_nn)
    have hr : (2 * C_box * rG ^ 3 * d4) ^ 2 = 4 * (C_box * rG ^ 4 * d4 * (C_box * rG ^ 2 * d4)) := by ring
    have hroot : sqrtU T (e.dualCoeff0 * (max 0 e.dualCoeff2 + 2 * sqrtU T (e.dualCoeff0 * e.dualCoeff4))) ≤
        2 * C_box * rG ^ 3 * d4 := by
      have h34 : C_box * rG ^ 4 * d4 * (3 * C_box * rG ^ 2 * d4) ≤ 4 * (C_box * rG ^ 4 * d4 * (C_box * rG ^ 2 * d4)) := by
        have : 0 ≤ C_box * rG ^ 4 * d4 * (C_box * rG ^ 2 * d4) := by positivity
        linarith
      nlinarith only [hm, h34, hsq, hr, sqrtU_nonneg T (e.dualCoeff0 * (max 0 e.dualCoeff2 + 2 * sqrtU T (e.dualCoeff0 * e.dualCoeff4))),
        show 0 ≤ 2 * C_box * rG ^ 3 * d4 by positivity]
    linarith only [hqb.2.2.2.1, hroot]
  have hA3_abs : |e.dualCoeff3| ≤ 16 * C_box * rG * d4 := by
    have hΓ_nn : 0 ≤ max 0 e.dualCoeff2 + 2 * sqrtU T (e.dualCoeff0 * e.dualCoeff4) :=
      add_nonneg (le_max_left _ _) (mul_nonneg zero_le_two (sqrtU_nonneg _ _))
    have hm := mul_le_mul hA4 hΓ hΓ_nn (by positivity)
    have hsq := sqrtU_sq T (mul_nonneg hA4_nn hΓ_nn)
    have hr : (2 * C_box * rG * d4) ^ 2 = 4 * (C_box * d4 * (C_box * rG ^ 2 * d4)) := by ring
    have hroot : sqrtU T (e.dualCoeff4 * (max 0 e.dualCoeff2 + 2 * sqrtU T (e.dualCoeff0 * e.dualCoeff4))) ≤
        2 * C_box * rG * d4 := by
      have h34 : C_box * d4 * (3 * C_box * rG ^ 2 * d4) ≤ 4 * (C_box * d4 * (C_box * rG ^ 2 * d4)) := by
        have : 0 ≤ C_box * d4 * (C_box * rG ^ 2 * d4) := by positivity
        linarith
      nlinarith only [hm, h34, hsq, hr, sqrtU_nonneg T (e.dualCoeff4 * (max 0 e.dualCoeff2 + 2 * sqrtU T (e.dualCoeff0 * e.dualCoeff4))),
        show 0 ≤ 2 * C_box * rG * d4 by positivity]
    linarith only [hqb.2.2.2.2, hroot]
  intro w
  have hu_unit : (-(uStereoU T w).1) ^ 2 + (-(uStereoU T w).2) ^ 2 = 1 := by
    have := uStereoU_unit T w; linarith [neg_sq (uStereoU T w).1, neg_sq (uStereoU T w).2]
  obtain ⟨θ, hc, hs⟩ := exists_cosU_sinU T (-(uStereoU T w).1, -(uStereoU T w).2) hu_unit
  have hneg_ge : (3 / 4 : T.carrier) ≤ e.supportFn (-(uStereoU T w).1, -(uStereoU T w).2) := by
    have h1 := (abs_le.mp (hnd θ)).1
    have h2 : e.supportFn (-(uStereoU T w).1, -(uStereoU T w).2) = e.supportTheta θ := by
      unfold supportTheta; rw [hc, hs]
    linarith
  have hgap_nn : 0 ≤ 1 - e.supportFn (uStereoU T w) := by
    have h1 := (subset_iff_supportFn_le T e (unitDisk T)).mp (by rw [unitDisk_toSet]; exact heB) (uStereoU T w)
    have hu : (unitDisk T).supportFn (uStereoU T w) = 1 := by
      have hsq := uStereoU_unit T w
      simp only [unitDisk, supportFn, halfWidth, quadForm, zero_mul, add_zero, one_mul, mul_zero]
      rw [show (uStereoU T w).1 ^ 2 + (uStereoU T w).2 ^ 2 = 1 from hsq, sqrtU_one]; ring
    linarith
  have hle_Q : 1 - e.supportFn (uStereoU T w) ≤ e.dualQuartic w := by
    have hfac := (dualQuartic_part1_ultra T e heB w).1
    have h1 : 1 ≤ (1 + w ^ 2) ^ 2 := one_le_pow₀ (by nlinarith [sq_nonneg w])
    have h2 : 1 ≤ 1 + e.supportFn (-(uStereoU T w).1, -(uStereoU T w).2) := by linarith
    have hm1 := mul_le_mul_of_nonneg_right h1 hgap_nn
    have hm2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg (1 + w ^ 2)) hgap_nn)
    linarith only [hfac, hm1, hm2]
  have hQ_eq := dualQuartic_eq_poly_ultra T e w
  have hw4_eq : |w| ^ 4 = w ^ 4 := by
    have : |w| ^ 2 = w ^ 2 := sq_abs w
    calc |w| ^ 4 = (|w| ^ 2) ^ 2 := by ring
      _ = (w ^ 2) ^ 2 := by rw [this]
      _ = w ^ 4 := by ring
  have hr3w : rG ^ 3 * |w| ≤ rG ^ 4 + w ^ 4 := by
    rcases le_total |w| rG with h | h
    · have : rG ^ 3 * |w| ≤ rG ^ 3 * rG := mul_le_mul_of_nonneg_left h (by positivity)
      have : rG ^ 3 * rG = rG ^ 4 := by ring
      nlinarith only [this, ‹rG ^ 3 * |w| ≤ rG ^ 3 * rG›, show 0 ≤ w ^ 4 by positivity]
    · have h3 : rG ^ 3 ≤ |w| ^ 3 := pow_le_pow_left₀ hrG h 3
      have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg w)
      have heq : |w| ^ 3 * |w| = w ^ 4 := by rw [← pow_succ, hw4_eq]
      nlinarith only [h4, heq, show 0 ≤ rG ^ 4 by positivity]
  have hrw3 : rG * |w| ^ 3 ≤ rG ^ 4 + w ^ 4 := by
    rcases le_total |w| rG with h | h
    · have h3 : |w| ^ 3 ≤ rG ^ 3 := pow_le_pow_left₀ (abs_nonneg w) h 3
      have h4 := mul_le_mul_of_nonneg_left h3 hrG
      have heq : rG * rG ^ 3 = rG ^ 4 := by ring
      nlinarith only [h4, heq, show 0 ≤ w ^ 4 by positivity]
    · have h4 := mul_le_mul_of_nonneg_right h (show 0 ≤ |w| ^ 3 by positivity)
      have heq : |w| * |w| ^ 3 = w ^ 4 := by rw [← pow_succ', hw4_eq]
      nlinarith only [h4, heq, show 0 ≤ rG ^ 4 by positivity]
  have hr2w2 : rG ^ 2 * w ^ 2 ≤ rG ^ 4 + w ^ 4 := by nlinarith [sq_nonneg (rG ^ 2 - w ^ 2)]
  have ht1 : e.dualCoeff1 * w ≤ 14 * C_box * d4 * (rG ^ 4 + w ^ 4) := by
    have h1 : e.dualCoeff1 * w ≤ |e.dualCoeff1| * |w| := by rw [← abs_mul]; exact le_abs_self _
    have h2 := mul_le_mul_of_nonneg_right hA1_abs (abs_nonneg w)
    have h3 := mul_le_mul_of_nonneg_left hr3w (show 0 ≤ 14 * C_box * d4 by positivity)
    linarith only [h1, h2, h3, show 14 * C_box * rG ^ 3 * d4 * |w| = 14 * C_box * d4 * (rG ^ 3 * |w|) by ring]
  have ht2 : e.dualCoeff2 * w ^ 2 ≤ 2 * C_box * d4 * (rG ^ 4 + w ^ 4) := by
    have h1 := mul_le_mul_of_nonneg_right (abs_le.mp hA2_abs).2 (sq_nonneg w)
    have h2 := mul_le_mul_of_nonneg_left hr2w2 (show 0 ≤ 2 * C_box * d4 by positivity)
    linarith only [h1, h2, show 2 * C_box * rG ^ 2 * d4 * w ^ 2 = 2 * C_box * d4 * (rG ^ 2 * w ^ 2) by ring]
  have ht3 : e.dualCoeff3 * w ^ 3 ≤ 16 * C_box * d4 * (rG ^ 4 + w ^ 4) := by
    have h1 : e.dualCoeff3 * w ^ 3 ≤ |e.dualCoeff3| * |w| ^ 3 := by
      have : |w ^ 3| = |w| ^ 3 := abs_pow w 3
      rw [← this, ← abs_mul]; exact le_abs_self _
    have h2 := mul_le_mul_of_nonneg_right hA3_abs (show 0 ≤ |w| ^ 3 by positivity)
    have h3 := mul_le_mul_of_nonneg_left hrw3 (show 0 ≤ 16 * C_box * d4 by positivity)
    linarith only [h1, h2, h3, show 16 * C_box * rG * d4 * |w| ^ 3 = 16 * C_box * d4 * (rG * |w| ^ 3) by ring]
  have ht0 : e.dualCoeff0 ≤ C_box * d4 * (rG ^ 4 + w ^ 4) := by
    have : 0 ≤ C_box * d4 * w ^ 4 := by positivity
    linarith only [hA0, this, show C_box * d4 * (rG ^ 4 + w ^ 4) = C_box * rG ^ 4 * d4 + C_box * d4 * w ^ 4 by ring]
  have ht4 : e.dualCoeff4 * w ^ 4 ≤ C_box * d4 * (rG ^ 4 + w ^ 4) := by
    have h1 := mul_le_mul_of_nonneg_right hA4 (show 0 ≤ w ^ 4 by positivity)
    have : 0 ≤ C_box * d4 * rG ^ 4 := by positivity
    linarith only [h1, this, show C_box * d4 * (rG ^ 4 + w ^ 4) = C_box * d4 * rG ^ 4 + C_box * d4 * w ^ 4 by ring]
  have hbase : 0 ≤ C_box * d4 * (rG ^ 4 + w ^ 4) := by positivity
  linarith only [hle_Q, hQ_eq, ht0, ht1, ht2, ht3, ht4, hbase]

/-- Any standard unit vector `p1 ≠ (0, ±1)` has a finite nonzero stereographic parameter `w0 ≠ 0`
and rotation angle `θ0` (`cos θ0 = (1 - w0²)/(1 + w0²) = p1.2`, `sin θ0 = 2 w0/(1 + w0²) = p1.1`),
such that rotating witnesses concentrated near `p1` by `rotate (ofReal T θ0)` concentrates them at `(0, +1)`! -/
lemma exists_unit_stereo_of_ne_poles (p1 : ℝ × ℝ) (hp1 : p1.1 ^ 2 + p1.2 ^ 2 = 1)
    (hneN : p1 ≠ (0, 1)) (hneS : p1 ≠ (0, -1)) :
    ∃ w0 θ0 : ℝ, w0 ≠ 0 ∧
      Real.cos θ0 = (1 - w0 ^ 2) / (1 + w0 ^ 2) ∧
      Real.sin θ0 = 2 * w0 / (1 + w0 ^ 2) ∧
      Real.cos θ0 = p1.2 ∧ Real.sin θ0 = p1.1 := by
  have hp1_1_ne : p1.1 ≠ 0 := by
    intro h0
    have hsq : p1.2 ^ 2 = 1 := by rw [h0] at hp1; linarith
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact hneN (Prod.ext h0 h1)
    · exact hneS (Prod.ext h0 hm1)
  have h1p2_ne : 1 + p1.2 ≠ 0 := by
    intro h0
    have hm1 : p1.2 = -1 := by linarith
    have hsq : p1.1 ^ 2 = 0 := by rw [hm1] at hp1; linarith
    exact hp1_1_ne (sq_eq_zero_iff.mp hsq)
  set w0 : ℝ := p1.1 / (1 + p1.2)
  have hw0 : w0 ≠ 0 := div_ne_zero hp1_1_ne h1p2_ne
  have hden : 1 + w0 ^ 2 = 2 / (1 + p1.2) := by
    dsimp only [w0]
    field_simp [h1p2_ne]
    linear_combination hp1
  have hc_eq : (1 - w0 ^ 2) / (1 + w0 ^ 2) = p1.2 := by
    have h1p_pos : (0 : ℝ) < 1 + w0 ^ 2 := by positivity
    rw [div_eq_iff h1p_pos.ne', hden]
    dsimp only [w0]; field_simp [h1p2_ne]; linear_combination -hp1
  have hs_eq : 2 * w0 / (1 + w0 ^ 2) = p1.1 := by
    have h1p_pos : (0 : ℝ) < 1 + w0 ^ 2 := by positivity
    rw [div_eq_iff h1p_pos.ne', hden]
    dsimp only [w0]; field_simp [h1p2_ne]
  obtain ⟨θ0, hcos, hsin⟩ := exists_cos_sin_of_sq_add_sq_eq_one (u := (p1.2, p1.1)) (by dsimp only; linarith)
  exact ⟨w0, θ0, hw0, by rw [hcos, hc_eq], by rw [hsin, hs_eq], hcos, hsin⟩

/-- Rotating a witness concentrated near `(sin θ0, cos θ0)` by `e.rotate (ofReal T θ0)` puts the
rotated witness infinitesimally close to `(0, +1)` (hence `u ≠ (0, -1)` and `IsInfinitesimal (u.1 / (1 + u.2))`)! -/
lemma rotate_witness_to_north {T : UltraTree} {θ0 : ℝ} {e₁ e₂ : ShapeEllipseU T}
    (hconc : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
      e₂.supportFn u < e₁.supportFn u →
      IsInfinitesimal (u.1 - ofReal T (Real.sin θ0)) ∧ IsInfinitesimal (u.2 - ofReal T (Real.cos θ0))) :
    ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
      (e₂.rotate (ofReal T θ0)).supportFn u < (e₁.rotate (ofReal T θ0)).supportFn u →
      u ≠ (0, -1) ∧ IsInfinitesimal (u.1 / (1 + u.2)) := by
  intro u hu hsep
  set c := cosU T (ofReal T θ0)
  set s := sinU T (ofReal T θ0)
  have hc_eq : c = ofReal T (Real.cos θ0) := by
    dsimp only [c]; simpa [cosU] using lift1_ofReal Real.cos T θ0
  have hs_eq : s = ofReal T (Real.sin θ0) := by
    dsimp only [s]; simpa [sinU] using lift1_ofReal Real.sin T θ0
  have hcs : c ^ 2 + s ^ 2 = 1 := cosU_sq_add_sinU_sq T (ofReal T θ0)
  set u0 : T.carrier × T.carrier := (u.1 * c + u.2 * s, -u.1 * s + u.2 * c)
  have hu0 : u0.1 ^ 2 + u0.2 ^ 2 = 1 := by
    dsimp only [u0]; linear_combination (c ^ 2 + s ^ 2) * hu + hcs
  have hsf : ∀ e : ShapeEllipseU T, (e.rotate (ofReal T θ0)).supportFn u = e.supportFn u0 := fun e => by
    dsimp only [rotate, u0, c, s]
    rw [e.affineMap_supportFn]
    simp only [zero_mul, add_zero, zero_add]
    congr 1; ext <;> ring
  rw [hsf e₂, hsf e₁] at hsep
  obtain ⟨h1, h2⟩ := hconc u0 hu0 hsep
  rw [← hs_eq] at h1; rw [← hc_eq] at h2
  have hc_fin : IsFinite c := by rw [hc_eq]; exact isFinite_ofReal T _
  have hs_fin : IsFinite s := by rw [hs_eq]; exact isFinite_ofReal T _
  have hu1_eq : u.1 = (u0.1 - s) * c - (u0.2 - c) * s := by
    dsimp only [u0]; linear_combination -u.1 * hcs
  have hu2_eq : u.2 - 1 = (u0.1 - s) * s + (u0.2 - c) * c := by
    dsimp only [u0]; linear_combination (-u.2 + 1) * hcs
  have hu1_inf : IsInfinitesimal u.1 := by
    rw [hu1_eq]; exact IsInfinitesimal.sub (IsInfinitesimal.mul_finite h1 hc_fin) (IsInfinitesimal.mul_finite h2 hs_fin)
  have hu2_inf : IsInfinitesimal (u.2 - 1) := by
    rw [hu2_eq]; exact IsInfinitesimal.add (IsInfinitesimal.mul_finite h1 hs_fin) (IsInfinitesimal.mul_finite h2 hc_fin)
  have h1pu2 : (1 : T.carrier) ≤ 1 + u.2 := by
    have hlt := (isInfinitesimal_iff_lt.mp hu2_inf) 1 one_pos
    rw [map_one] at hlt; linarith [(abs_le.mp hlt.le).1]
  refine ⟨fun h => by rw [h] at h1pu2; norm_num at h1pu2, ?_⟩
  have hinv_fin : IsFinite ((1 + u.2)⁻¹) := by
    refine ⟨1, ?_⟩
    rw [abs_of_pos (inv_pos.mpr (by linarith)), map_one, inv_le_one₀ (by linarith)]
    exact h1pu2
  rw [div_eq_mul_inv]
  exact IsInfinitesimal.mul_finite hu1_inf hinv_fin

/-! ### Part 3: Unified Single-Pass Subcase-2b Engine -/

set_option maxHeartbeats 1600000 in
/-- Unified Single-Pass Subcase-2b Engine (Theorem 4.2 Stage 2, used in BOTH Pass 1 and Pass 2):
given a `(C0, m1)`-balanced grid `E` of side `M ≥ stage2_M_req C0 m1 L_out` with `m1 ≥ 25`,
infinitesimal `sB`-nearDisk Slice B, ceiling scale `sB ≪ dualScale(E top false)`, north-concentrated
witnesses, and `IsLexFactor` (`Ch ≥ stage2_Ch_req C0`) for both `h_4` and `h_0`, rules out Case 1,
Subcase 2a, `r_G ≳ 1`, `p_1 = (0, +1)`, and `p_1 = (0, -1)`, and returns:
- a `StrictMono` subgrid `G : Fin 3 → Fin (stage2_N_G m1 L_out) → Fin M`,
- a locked interior offset `off : Fin 3 → ℕ` (`∀ j, off j + stage2_L_core m1 L_out ≤ stage2_N1 m1 L_out`),
- `rG > 0` (`IsInfinitesimal rG`, `rG ^ 4 = R4_ref`),
- `w0 ≠ 0`, `θ0` (`cos θ0 = (1 - w0²)/(1 + w0²)`, `sin θ0 = 2 w0/(1 + w0²)`),
- `sTilde ≥ 0` (`IsInfinitesimal sTilde`), `a4G ≥ 0` (`IsInfinitesimal a4G`),
such that `k0 = k4 ∧ isGrow0 = isGrow4` AND every estimate required by
`stage2_subcase2b_extract_pinned_box` and `stage2_subcase2b_pullback_pin` holds on `G` and `H*`! -/
theorem stage2_single_pass_subcase2b {T : UltraTree} {M m1 C0 L_out : ℕ}
    (hm1 : 25 ≤ m1) (hM : stage2_M_req C0 m1 L_out ≤ M)
    (E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T)
    (sB : T.carrier) (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (hom : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E x a).toSet ⊆ (E y b).toSet)
    (hdisk : ∀ z, (E z true).toSet ⊆ unitDisk2DU T)
    (hnd : ∀ z, (E z true).nearDisk sB)
    (hceil : IsLittleO sB (dualScale (E (fun _ => ⟨M - 1, by have := stage2_M_req_ge_2m1 C0 m1 L_out; omega⟩) false)))
    (hwit : ∀ y z u, u.1 ^ 2 + u.2 ^ 2 = 1 → (E z true).supportFn u < (E y false).supportFn u →
      u ≠ (0, -1) ∧ IsInfinitesimal (u.1 / (1 + u.2)))
    (hbal : ∀ (B : Fin 3 → Fin m1 → Fin M), (∀ j, StrictMono (B j)) →
      M2Box (by omega : 1 ≤ m1) E B ≤
        ofReal T C0 * (A0Box (by omega : 1 ≤ m1) E B +
          sqrtU T (a4Box (by omega : 1 ≤ m1) E B * A0Box (by omega : 1 ≤ m1) E B)))
    {k4 k0 : Fin 3} {Ch : ℝ} {isGrow4 isGrow0 : Bool}
    (hCh : stage2_Ch_req C0 ≤ Ch)
    (hlex4 : IsLexFactor T M (fun z => (E z true).supportFn (0, -1)) k4 1 Ch isGrow4)
    (hlex0 : IsLexFactor T M (fun z => (E z true).supportFn (0, 1)) k0 1 Ch isGrow0) :
    k0 = k4 ∧ isGrow0 = isGrow4 ∧
    ∃ (G : Fin 3 → Fin (stage2_N_G m1 L_out) → Fin M)
      (off : Fin 3 → ℕ)
      (rG sTilde a4G : T.carrier) (w0 θ0 : ℝ)
      (hG_mono : ∀ j, StrictMono (G j))
      (hoff : ∀ j, off j + stage2_L_core m1 L_out ≤ stage2_N1 m1 L_out)
      (hrG_pos : 0 < rG),
      IsInfinitesimal rG ∧
      0 ≤ sTilde ∧ IsInfinitesimal sTilde ∧
      0 ≤ a4G ∧ IsInfinitesimal a4G ∧
      w0 ≠ 0 ∧
      Real.cos θ0 = (1 - w0 ^ 2) / (1 + w0 ^ 2) ∧
      Real.sin θ0 = 2 * w0 / (1 + w0 ^ 2) ∧
      let N_G := stage2_N_G m1 L_out
      let N1 := stage2_N1 m1 L_out
      let L_c := stage2_L_core m1 L_out
      let E_G : (Fin 3 → Fin N_G) → Bool → ShapeEllipseU T := fun x b => E (fun j => G j (x j)) b
      let top_int : Fin 3 → Fin N_G := fun _ => ⟨m1 + 1 + (N1 - 1), by
        have h1 : N1 + 2 * m1 + 2 ≤ N_G := le_max_right _ _
        have h2 := stage2_N1_ge m1 L_out; have h3 := stage2_L_core_ge_3 m1 L_out; omega⟩
      let e_top := E_G top_int true
      let H_star : Fin 3 → Fin L_c → Fin N_G := fun j i => ⟨m1 + 1 + (off j + i.1), by
        have h1 : N1 + 2 * m1 + 2 ≤ N_G := le_max_right _ _
        have h2 := hoff j; omega⟩
      -- (1) Inherited `IsLexFactor` on `E_G` with factor `Ch - 1`
      IsLexFactor T N_G (fun z => (E_G z true).supportFn (0, 1)) k4 1 (Ch - 1) isGrow4 ∧
      IsLexFactor T N_G (fun z => (E_G z true).supportFn (0, -1)) k4 1 (Ch - 1) isGrow4 ∧
      -- (2) Universal edge-ratio stability on interior edges of `E_G`
      (∀ (p q : Fin 3 → Fin N_G), p ≤ q → (p k4).1 < (q k4).1 →
        (∀ i, 1 ≤ (p i).1 ∧ (p i).1 + 1 < N_G) → (∀ i, 1 ≤ (q i).1 ∧ (q i).1 + 1 < N_G) →
        let d0 := (E_G q true).supportFn (0, 1) - (E_G p true).supportFn (0, 1)
        let d4 := (E_G q true).supportFn (0, -1) - (E_G p true).supportFn (0, -1)
        0 < d0 ∧ 0 < d4 ∧
        (1 / (4 * ofReal T (stage2_K4_req C0) ^ 3)) * rG ^ 4 * d4 ≤ d0 ∧
        d0 ≤ (4 * ofReal T (stage2_K4_req C0) ^ 3) * rG ^ 4 * d4) ∧
      -- (3) On all `x : Fin 3 → Fin L_c`, `E_G (H_star x) b ⊆ e_top`, `h0_tiny`, `h4_inf`, `hgap`, `hnd_Eb`
      (∀ (x : Fin 3 → Fin L_c) (b : Bool), (E_G (fun j => H_star j (x j)) b).toSet ⊆ e_top.toSet) ∧
      (∀ x : Fin 3 → Fin L_c,
        IsLittleO (1 - (e_top.northNorm (E_G (fun j => H_star j (x j)) true)).supportFn (0, 1)) (rG ^ 2) ∧
        IsInfinitesimal (1 - (e_top.northNorm (E_G (fun j => H_star j (x j)) true)).supportFn (0, -1)) ∧
        (∀ w : T.carrier, 1 - (e_top.northNorm (E_G (fun j => H_star j (x j)) true)).supportFn (uStereoU T w) ≤
          a4G * (rG ^ 4 + w ^ 4)) ∧
        (boostShapeEllipseU (e_top.northNorm (E_G (fun j => H_star j (x j)) true)) rG
          (by
            rw [← northNorm_self e_top]
            exact northNorm_subset_mono _
              ((hom _ _ true true).mp ⟨fun j => (hG_mono j).monotone (by
                show m1 + 1 + (off j + (x j).1) ≤ m1 + 1 + (N1 - 1)
                have := hoff j; have := (x j).2; omega), Or.inr rfl⟩))
          hrG_pos).nearDisk sTilde) ∧
      -- (4) Rotated boosted ceiling floor on ANY top corner in `H_star`
      (∀ (top_x : Fin 3 → Fin L_c),
        IsLittleO sTilde (dualScale
          ((boostShapeEllipseU (e_top.northNorm (E_G (fun j => H_star j (top_x j)) false)) rG
            (by
              rw [← northNorm_self e_top]
              exact northNorm_subset_mono _
                ((hom _ _ false true).mp ⟨fun j => (hG_mono j).monotone (by
                  show m1 + 1 + (off j + (top_x j).1) ≤ m1 + 1 + (N1 - 1)
                  have := hoff j; have := (top_x j).2; omega), Or.inl rfl⟩))
            hrG_pos).rotate (ofReal T θ0)))) ∧
      -- (5) Rotated boosted witness localization on all `y, z : Fin 3 → Fin L_c`
      (∀ (y z : Fin 3 → Fin L_c) (u : T.carrier × T.carrier),
        u.1 ^ 2 + u.2 ^ 2 = 1 →
        ((boostShapeEllipseU (e_top.northNorm (E_G (fun j => H_star j (z j)) true)) rG
            (by
              rw [← northNorm_self e_top]
              exact northNorm_subset_mono _
                ((hom _ _ true true).mp ⟨fun j => (hG_mono j).monotone (by
                  show m1 + 1 + (off j + (z j).1) ≤ m1 + 1 + (N1 - 1)
                  have := hoff j; have := (z j).2; omega), Or.inr rfl⟩))
            hrG_pos).rotate (ofReal T θ0)).supportFn u <
        ((boostShapeEllipseU (e_top.northNorm (E_G (fun j => H_star j (y j)) false)) rG
            (by
              rw [← northNorm_self e_top]
              exact northNorm_subset_mono _
                ((hom _ _ false true).mp ⟨fun j => (hG_mono j).monotone (by
                  show m1 + 1 + (off j + (y j).1) ≤ m1 + 1 + (N1 - 1)
                  have := hoff j; have := (y j).2; omega), Or.inl rfl⟩))
            hrG_pos).rotate (ofReal T θ0)).supportFn u →
        u ≠ (0, -1) ∧ IsInfinitesimal (u.1 / (1 + u.2))) := by
  classical
  set L_c := stage2_L_core m1 L_out
  set N1 := stage2_N1 m1 L_out
  set N_G := stage2_N_G m1 L_out
  set N_rat := stage2_N_rat C0 m1 L_out
  set K4 := stage2_K4_req C0
  set C0_b := stage2_C0_boost C0
  have hLc3 : 3 ≤ L_c := stage2_L_core_ge_3 m1 L_out
  have hLc_2m1 : 2 * m1 + 4 ≤ L_c := stage2_L_core_ge_2m1 m1 L_out
  have hN1_ge : L_c + 2 ≤ N1 := stage2_N1_ge m1 L_out
  have hNG_2m1 : 2 * m1 + 5 ≤ N_G := le_max_left _ _
  have hNG_N1 : N1 + 2 * m1 + 2 ≤ N_G := le_max_right _ _
  have hM_2m1 : 2 * m1 + 4 ≤ M := le_trans (stage2_M_req_ge_2m1 C0 m1 L_out) hM
  have hM_rat : N_rat + 2 ≤ M := le_trans (le_max_right _ _) hM
  have hK4_ge2 : 2 ≤ K4 := stage2_K4_req_ge_2 C0
  have hK4_gt1 : 1 < K4 := stage2_K4_req_gt_1 C0
  have hCh_case1 : 10 ^ 12 * (1 + (C0 : ℝ)) ^ 2 + 2 ≤ Ch := le_trans (stage2_Ch_req_ge_case1 C0) hCh
  have hCh_1000 : 1000 ≤ Ch := by
    have : (1 : ℝ) ≤ (1 + (C0 : ℝ)) ^ 2 := one_le_pow₀ (by linarith [show (0 : ℝ) ≤ (C0 : ℝ) from Nat.cast_nonneg C0])
    linarith
  have hCh_m1_1000 : 1000 ≤ Ch - 1 := by
    have : (1 : ℝ) ≤ (1 + (C0 : ℝ)) ^ 2 := one_le_pow₀ (by linarith [show (0 : ℝ) ≤ (C0 : ℝ) from Nat.cast_nonneg C0])
    linarith
  -- Step 1: Refute Case 1 (`k0 ≠ k4 ∨ isGrow0 ≠ isGrow4`) via `stage2_case1_refute`!
  have hsame : k0 = k4 ∧ isGrow0 = isGrow4 := by
    by_contra hne
    have hdiff : k0 ≠ k4 ∨ isGrow0 ≠ isGrow4 := by tauto
    exact stage2_case1_refute hm1 hM_2m1 E sB hsB0 hsB_inf hom hdisk hnd hwit hbal
      (by linarith) hlex4 hlex0 hdiff
  obtain ⟨hk0_eq, hgr0_eq⟩ := hsame
  subst k0
  subst isGrow0
  refine ⟨rfl, rfl, ?_⟩
  have hmono : ∀ x y, x ≤ y → (E x true).toSet ⊆ (E y true).toSet := fun x y hxy => (hom x y true true).mp ⟨hxy, Or.inr rfl⟩
  have hmon0 : ∀ x y, x ≤ y → (E x true).supportFn (0, 1) ≤ (E y true).supportFn (0, 1) := fun x y h =>
    (subset_iff_supportFn_le T _ _).mp (hmono x y h) (0, 1)
  have hmon4 : ∀ x y, x ≤ y → (E x true).supportFn (0, -1) ≤ (E y true).supportFn (0, -1) := fun x y h =>
    (subset_iff_supportFn_le T _ _).mp (hmono x y h) (0, -1)
  -- Step 2: Anchor-aligned `ratio_ramsey_ultra` on interior `[1, N_rat]` of `M`!
  set anchor_M : Fin 3 → Fin M := fun _ => if isGrow4 then ⟨0, by omega⟩ else ⟨M - 1, by omega⟩
  let R4_M : (Fin 3 → Fin M) → T.carrier := fun x =>
    if isGrow4 then
      ((E x true).supportFn (0, 1) - (E anchor_M true).supportFn (0, 1)) /
        ((E x true).supportFn (0, -1) - (E anchor_M true).supportFn (0, -1))
    else
      ((E anchor_M true).supportFn (0, 1) - (E x true).supportFn (0, 1)) /
        ((E anchor_M true).supportFn (0, -1) - (E x true).supportFn (0, -1))
  let lift_rat : (Fin 3 → Fin N_rat) → (Fin 3 → Fin M) := fun x j => ⟨(x j).1 + 1, by have := (x j).2; omega⟩
  have hρ_pos : ∀ x : Fin 3 → Fin N_rat, 0 < R4_M (lift_rat x) := fun x => by
    dsimp only [R4_M]
    cases hG : isGrow4 <;> simp only [hG, Bool.false_eq_true, ↓reduceIte]
    · have hle : lift_rat x ≤ anchor_M := fun j => by
        simp only [anchor_M, hG, Bool.false_eq_true, ↓reduceIte, lift_rat, Fin.le_def]; have := (x j).2; omega
      have hlt : (lift_rat x k4).1 < (anchor_M k4).1 := by
        simp only [anchor_M, hG, Bool.false_eq_true, ↓reduceIte, lift_rat]; have := (x k4).2; omega
      have h0p := (lex_monotone_box_span_compare hCh_1000 hlex0 hmon0 (lift_rat x) anchor_M (lift_rat x) (lift_rat x)
        hle hlt le_rfl (by simp only [hG, Bool.false_eq_true, ↓reduceIte, lift_rat]; have := (x k4).2; omega)).1
      have h4p := (lex_monotone_box_span_compare hCh_1000 hlex4 hmon4 (lift_rat x) anchor_M (lift_rat x) (lift_rat x)
        hle hlt le_rfl (by simp only [hG, Bool.false_eq_true, ↓reduceIte, lift_rat]; have := (x k4).2; omega)).1
      exact div_pos h0p h4p
    · have hle : anchor_M ≤ lift_rat x := fun j => by
        simp only [anchor_M, hG, ↓reduceIte, lift_rat, Fin.le_def]; omega
      have hlt : (anchor_M k4).1 < (lift_rat x k4).1 := by
        simp only [anchor_M, hG, ↓reduceIte, lift_rat]; omega
      have h0p := (lex_monotone_box_span_compare hCh_1000 hlex0 hmon0 anchor_M (lift_rat x) (lift_rat x) (lift_rat x)
        hle hlt le_rfl (by simp only [hG, ↓reduceIte, lift_rat]; omega)).1
      have h4p := (lex_monotone_box_span_compare hCh_1000 hlex4 hmon4 anchor_M (lift_rat x) (lift_rat x) (lift_rat x)
        hle hlt le_rfl (by simp only [hG, ↓reduceIte, lift_rat]; omega)).1
      exact div_pos h0p h4p
  have hrat_spec := (Classical.choose_spec (ratio_ramsey_ultra K4 hK4_gt1 (N_G - 2))).2
  obtain ⟨ι, cStar, hι_mono, hcStar_val, hι_band⟩ := hrat_spec T (fun x => R4_M (lift_rat x)) hρ_pos
  have hι_lt : ∀ j i, (ι j i).1 < N_rat := fun j i => (ι j i).2
  -- Build anchor-aligned `G : Fin 3 → Fin N_G → Fin M`
  let G : Fin 3 → Fin N_G → Fin M := fun j i =>
    if h0 : i.1 = 0 then ⟨0, by omega⟩
    else if hlast : i.1 = N_G - 1 then ⟨M - 1, by omega⟩
    else ⟨(ι j ⟨i.1 - 1, by omega⟩).1 + 1, by have := hι_lt j ⟨i.1 - 1, by omega⟩; omega⟩
  have hG_mono : ∀ j, StrictMono (G j) := fun j a b hab => by
    have hab' : a.1 < b.1 := hab
    dsimp only [G]
    split_ifs with ha0 hal hb0 hbl hb0' hbl'
    · omega
    · simp only [Fin.lt_def]; omega
    · simp only [Fin.lt_def]; omega
    · omega
    · omega
    · omega
    · omega
    · simp only [Fin.lt_def]; have := hι_lt j ⟨a.1 - 1, by omega⟩; omega
    · simp only [Fin.lt_def]
      have hlt : (⟨a.1 - 1, by omega⟩ : Fin (N_G - 2)) < ⟨b.1 - 1, by omega⟩ := by simp only [Fin.lt_def]; omega
      have := hι_mono j hlt; simp only [Fin.lt_def] at this; omega
  let E_G : (Fin 3 → Fin N_G) → Bool → ShapeEllipseU T := fun x b => E (fun j => G j (x j)) b
  have hEG_hom : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E_G x a).toSet ⊆ (E_G y b).toSet := fun x y a b => by
    dsimp only [E_G]; rw [← hom]
    exact and_congr_left' ⟨fun h j => (hG_mono j).monotone (h j), fun h j => (hG_mono j).le_iff_le.mp (h j)⟩
  have hEG_mono : ∀ x y, x ≤ y → (E_G x true).toSet ⊆ (E_G y true).toSet := fun x y h => (hEG_hom x y true true).mp ⟨h, Or.inr rfl⟩
  have hEG_disk : ∀ z, (E_G z true).toSet ⊆ unitDisk2DU T := fun z => hdisk _
  have hEG_nd : ∀ z, (E_G z true).nearDisk sB := fun z => hnd _
  have hEG_wit : ∀ y z u, u.1 ^ 2 + u.2 ^ 2 = 1 → (E_G z true).supportFn u < (E_G y false).supportFn u →
      u ≠ (0, -1) ∧ IsInfinitesimal (u.1 / (1 + u.2)) := fun y z u hu hsep => hwit _ _ u hu hsep
  have hEG_bal : ∀ (B : Fin 3 → Fin m1 → Fin N_G), (∀ j, StrictMono (B j)) →
      M2Box (by omega : 1 ≤ m1) E_G B ≤
        ofReal T C0 * (A0Box (by omega : 1 ≤ m1) E_G B +
          sqrtU T (a4Box (by omega : 1 ≤ m1) E_G B * A0Box (by omega : 1 ≤ m1) E_G B)) := fun B hB =>
    hbal (fun j i => G j (B j i)) (fun j => (hG_mono j).comp (hB j))
  have hlex0_G : IsLexFactor T N_G (fun z => (E_G z true).supportFn (0, 1)) k4 1 (Ch - 1) isGrow4 :=
    hlex0.restrict (by linarith) G hG_mono
  have hlex4_G : IsLexFactor T N_G (fun z => (E_G z true).supportFn (0, -1)) k4 1 (Ch - 1) isGrow4 :=
    hlex4.restrict (by linarith) G hG_mono
  -- Verify anchor alignment: `R4_G(x) = R4_M(lift_rat (ι (x - 1)))` for every interior `x`!
  set anchor_G : Fin 3 → Fin N_G := fun _ => if isGrow4 then ⟨0, by omega⟩ else ⟨N_G - 1, by omega⟩
  have hG_anchor : (fun j => G j (anchor_G j)) = anchor_M := by
    ext j; cases hG' : isGrow4 <;> simp [anchor_G, anchor_M, G, hG']
    · have : N_G - 1 ≠ 0 := by omega
      simp [this]
  have hG_int_eq : ∀ (x : Fin 3 → Fin N_G) (hx : ∀ i, 1 ≤ (x i).1 ∧ (x i).1 + 1 < N_G),
      (fun j => G j (x j)) = lift_rat (fun j => ι j ⟨(x j).1 - 1, by have := (x j).2; have := hx j; omega⟩) := fun x hx => by
    ext j; have := hx j; simp only [G, lift_rat]
    have h0 : (x j).1 ≠ 0 := by omega
    have h1 : (x j).1 ≠ N_G - 1 := by omega
    simp [h0, h1]
  have hband_G :
      let R4_G : (Fin 3 → Fin N_G) → T.carrier := fun x =>
        if isGrow4 then
          ((E_G x true).supportFn (0, 1) - (E_G anchor_G true).supportFn (0, 1)) /
            ((E_G x true).supportFn (0, -1) - (E_G anchor_G true).supportFn (0, -1))
        else
          ((E_G anchor_G true).supportFn (0, 1) - (E_G x true).supportFn (0, 1)) /
            ((E_G anchor_G true).supportFn (0, -1) - (E_G x true).supportFn (0, -1))
      ∀ (j : Fin 3) (x y : Fin 3 → Fin N_G),
        (∀ i, 1 ≤ (x i).1 ∧ (x i).1 + 1 < N_G) →
        (∀ i, 1 ≤ (y i).1 ∧ (y i).1 + 1 < N_G) →
        (∀ i, i ≠ j → x i = y i) → x j < y j →
        (cStar j = 1 → ofReal T K4 * R4_G x < R4_G y) ∧
        (cStar j = -1 → ofReal T K4 * R4_G y < R4_G x) ∧
        (cStar j = 0 → R4_G x ≤ ofReal T K4 * R4_G y ∧ R4_G y ≤ ofReal T K4 * R4_G x) := by
    dsimp only
    intro j x y hx hy hxy hlt
    let x' : Fin 3 → Fin (N_G - 2) := fun i => ⟨(x i).1 - 1, by have := hx i; omega⟩
    let y' : Fin 3 → Fin (N_G - 2) := fun i => ⟨(y i).1 - 1, by have := hy i; omega⟩
    have hxy' : ∀ i, i ≠ j → x' i = y' i := fun i hi => by ext; simp [x', y', hxy i hi]
    have hlt' : x' j < y' j := by simp only [x', y', Fin.lt_def] at hlt ⊢; have := hx j; have := hy j; omega
    have hb := hι_band j x' y' hxy' hlt'
    have hRx : (if isGrow4 then ((E_G x true).supportFn (0, 1) - (E_G anchor_G true).supportFn (0, 1)) /
          ((E_G x true).supportFn (0, -1) - (E_G anchor_G true).supportFn (0, -1))
        else ((E_G anchor_G true).supportFn (0, 1) - (E_G x true).supportFn (0, 1)) /
          ((E_G anchor_G true).supportFn (0, -1) - (E_G x true).supportFn (0, -1))) =
        R4_M (lift_rat (fun i => ι i (x' i))) := by
      dsimp only [E_G, R4_M]; rw [hG_anchor, hG_int_eq x hx]
    have hRy : (if isGrow4 then ((E_G y true).supportFn (0, 1) - (E_G anchor_G true).supportFn (0, 1)) /
          ((E_G y true).supportFn (0, -1) - (E_G anchor_G true).supportFn (0, -1))
        else ((E_G anchor_G true).supportFn (0, 1) - (E_G y true).supportFn (0, 1)) /
          ((E_G anchor_G true).supportFn (0, -1) - (E_G y true).supportFn (0, -1))) =
        R4_M (lift_rat (fun i => ι i (y' i))) := by
      dsimp only [E_G, R4_M]; rw [hG_anchor, hG_int_eq y hy]
    rwa [hRx, hRy]
  -- Step 3: Refute Subcase 2a (`∃ j, cStar j ≠ 0`) via `stage2_case2a_refute` (permuting `k4 ↔ 0`)!
  have hall0 : ∀ j : Fin 3, cStar j = 0 := by
    by_contra hne; push Not at hne
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 k4
    let E_σ : (Fin 3 → Fin N_G) → Bool → ShapeEllipseU T := fun x b => E_G (fun j => x (σ j)) b
    have hEσ_hom : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E_σ x a).toSet ⊆ (E_σ y b).toSet := fun x y a b => by
      dsimp only [E_σ]; rw [← hEG_hom]
      exact and_congr_left' ⟨fun h j => h (σ j), fun h j => by simpa [σ] using h (σ j)⟩
    have hEσ_bal : ∀ (B : Fin 3 → Fin m1 → Fin N_G), (∀ j, StrictMono (B j)) →
        M2Box (by omega : 1 ≤ m1) E_σ B ≤
          ofReal T C0 * (A0Box (by omega : 1 ≤ m1) E_σ B +
            sqrtU T (a4Box (by omega : 1 ≤ m1) E_σ B * A0Box (by omega : 1 ≤ m1) E_σ B)) := fun B hB => by
      let Bσ : Fin 3 → Fin m1 → Fin N_G := fun j => B (σ j)
      have hBσ : ∀ j, StrictMono (Bσ j) := fun j => hB (σ j)
      have hA0 : A0Box (by omega) E_σ B = A0Box (by omega) E_G Bσ := by
        apply le_antisymm <;> refine Finset.sup'_le _ _ fun z _ => ?_
        · simpa [boxNorthNorm, E_σ, Bσ] using le_A0Box (by omega) E_G Bσ (fun j => z (σ j))
        · simpa [boxNorthNorm, E_σ, Bσ] using le_A0Box (by omega) E_σ B (fun j => z (σ.symm j))
      have hM2 : M2Box (by omega) E_σ B = M2Box (by omega) E_G Bσ := by
        apply le_antisymm <;> refine Finset.sup'_le _ _ fun z _ => ?_
        · simpa [boxNorthNorm, E_σ, Bσ] using le_M2Box (by omega) E_G Bσ (fun j => z (σ j))
        · simpa [boxNorthNorm, E_σ, Bσ] using le_M2Box (by omega) E_σ B (fun j => z (σ.symm j))
      have ha4 : a4Box (by omega) E_σ B = a4Box (by omega) E_G Bσ := by
        apply le_antisymm <;> refine Finset.sup'_le _ _ fun z _ => ?_
        · simpa [boxNorthNorm, E_σ, Bσ] using le_a4Box (by omega) E_G Bσ (fun j => z (σ j))
        · simpa [boxNorthNorm, E_σ, Bσ] using le_a4Box (by omega) E_σ B (fun j => z (σ.symm j))
      rw [hA0, hM2, ha4]; exact hEG_bal Bσ hBσ
    have hlex4_σ : IsLexFactor T N_G (fun z => (E_σ z true).supportFn (0, -1)) 0 1 (Ch - 1) isGrow4 := by
      simpa [σ, E_σ] using hlex4_G.permute σ
    have hlex0_σ : IsLexFactor T N_G (fun z => (E_σ z true).supportFn (0, 1)) 0 1 (Ch - 1) isGrow4 := by
      simpa [σ, E_σ] using hlex0_G.permute σ
    have hne_σ : ∃ j : Fin 3, cStar (σ j) ≠ 0 := by
      rcases hne with ⟨j, hj⟩; exact ⟨σ j, by simpa [σ] using hj⟩
    exact stage2_case2a_refute hm1 hNG_2m1 E_σ sB hsB0 hsB_inf hEσ_hom (fun _ => hEG_disk _)
      (fun _ => hEG_nd _) (fun _ _ u hu hsep => hEG_wit _ _ u hu hsep) hEσ_bal
      (by linarith) le_rfl hlex4_σ hlex0_σ (fun j => cStar (σ j)) hne_σ
      (fun j x y hx hy hxy hlt => by
        have h := hband_G (σ j) (fun i => x (σ i)) (fun i => y (σ i))
          (fun i => hx (σ i)) (fun i => hy (σ i))
          (fun i hi => hxy (σ i) (fun heq => hi (by simpa [σ] using congrArg σ heq)))
          (by simpa [σ] using hlt)
        simpa [E_σ, anchor_G, K4, stage2_K4_req] using h)
      (fun j => hcStar_val (σ j))
  -- Step 4: Universal edge-ratio stability via `stage2_subcase2b_edge_ratio_bounds`!
  set p_ref : Fin 3 → Fin N_G := fun _ => ⟨1, by omega⟩
  obtain ⟨hR4_pos, hR4_edge⟩ := stage2_subcase2b_edge_ratio_bounds (by omega : 4 ≤ N_G) hEG_mono
    hCh_m1_1000 hlex0_G hlex4_G hK4_ge2
    (fun j x y hx hy hxy hlt => by
      have h := (hband_G j x y hx hy hxy hlt).2.2 (hall0 j)
      exact ⟨h.2, h.1⟩)
    p_ref (fun _ => by simp only [p_ref]; omega)
  set R4_ref : T.carrier :=
    if isGrow4 then ((E_G p_ref true).supportFn (0, 1) - (E_G anchor_G true).supportFn (0, 1)) /
      ((E_G p_ref true).supportFn (0, -1) - (E_G anchor_G true).supportFn (0, -1))
    else ((E_G anchor_G true).supportFn (0, 1) - (E_G p_ref true).supportFn (0, 1)) /
      ((E_G anchor_G true).supportFn (0, -1) - (E_G p_ref true).supportFn (0, -1))
  -- Step 5: Refute `r_G ≳ 1` (`¬ IsInfinitesimal R4_ref`) via `stage2_balanced_pole_refute` on interior `[1, N_G - 2]³`!
  have hR4_inf : IsInfinitesimal R4_ref := by
    by_contra hnot_inf
    rw [isInfinitesimal_iff_lt] at hnot_inf; push Not at hnot_inf
    rcases hnot_inf with ⟨ε, hε_pos, hε_le⟩
    rw [abs_of_pos hR4_pos] at hε_le
    let ι_in : Fin 3 → Fin (N_G - 2) → Fin N_G := fun _ i => ⟨i.1 + 1, by have := i.2; omega⟩
    have hι_in : ∀ j, StrictMono (ι_in j) := fun _ _ _ h => by simp only [ι_in, Fin.lt_def] at h ⊢; omega
    let E_in : (Fin 3 → Fin (N_G - 2)) → Bool → ShapeEllipseU T := fun x b => E_G (fun j => ι_in j (x j)) b
    have hEin_hom : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E_in x a).toSet ⊆ (E_in y b).toSet := fun x y a b => by
      dsimp only [E_in]; rw [← hEG_hom]
      exact and_congr_left' ⟨fun h j => (hι_in j).monotone (h j), fun h j => (hι_in j).le_iff_le.mp (h j)⟩
    have hCh_m2_ge : 10 ^ 12 * (1 + (C0 : ℝ)) ^ 2 ≤ Ch - 1 - 1 := by linarith
    have hlex0_in : IsLexFactor T (N_G - 2) (fun z => (E_in z true).supportFn (0, 1)) k4 1 (Ch - 1 - 1) isGrow4 :=
      hlex0_G.restrict (by linarith) ι_in hι_in
    have hlex4_in : IsLexFactor T (N_G - 2) (fun z => (E_in z true).supportFn (0, -1)) k4 1 (Ch - 1 - 1) isGrow4 :=
      hlex4_G.restrict (by linarith) ι_in hι_in
    exact stage2_balanced_pole_refute (by omega : 4 ≤ m1) (by omega : 2 * m1 + 4 ≤ N_G - 2)
      hEin_hom (fun _ => hEG_disk _) hsB0 hsB_inf (fun _ => hEG_nd _) (Nat.cast_nonneg C0)
      (fun B hB => hEG_bal (fun j i => ι_in j (B j i)) (fun j => (hι_in j).comp (hB j)))
      hCh_m2_ge hlex0_in hlex4_in (fun y z u hu hsep => by
        obtain ⟨hneS, hw_inf⟩ := hEG_wit _ _ u hu hsep
        have h1pu2 : 0 < 1 + u.2 := by
          have hle : -1 ≤ u.2 := by nlinarith [sq_nonneg u.1]
          have hne : u.2 ≠ -1 := fun h => hneS (Prod.ext (sq_eq_zero_iff.mp (by rw [h] at hu; linarith)) h)
          exact lt_of_le_of_ne (by linarith) (fun h => hne (by linarith))
        refine ⟨h1pu2, hw_inf, fun p q hpq hlt _ => ?_⟩
        set c_thr : ℝ := ε / (10 ^ 13 * (1 + (C0 : ℝ)) ^ 2 * K4 ^ 3)
        have hc_thr_pos : 0 < c_thr := by positivity
        have hw4_inf : IsInfinitesimal ((u.1 / (1 + u.2)) ^ 4) := by
          have hw2 : IsInfinitesimal ((u.1 / (1 + u.2)) ^ 2) := by
            rw [sq]; exact IsInfinitesimal.mul_finite hw_inf hw_inf.isFinite
          have : (u.1 / (1 + u.2)) ^ 4 = (u.1 / (1 + u.2)) ^ 2 * (u.1 / (1 + u.2)) ^ 2 := by ring
          rw [this]; exact IsInfinitesimal.mul_finite hw2 hw2.isFinite
        have hw4_lt := (isInfinitesimal_iff_lt.mp hw4_inf) c_thr hc_thr_pos
        rw [abs_of_nonneg (show 0 ≤ (u.1 / (1 + u.2)) ^ 4 by positivity)] at hw4_lt
        obtain ⟨_, hd4_p, hrat_lo, _⟩ := hR4_edge (fun j => ι_in j (p j)) (fun j => ι_in j (q j))
          (fun j => (hι_in j).monotone (hpq j)) (hι_in k4 hlt)
          (fun i => by dsimp only [ι_in]; have := (p i).2; omega)
          (fun i => by dsimp only [ι_in]; have := (q i).2; omega)
        have hK4_posT : (0 : T.carrier) < ofReal T K4 := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by linarith)
        have hrat_pq : (1 / (4 * ofReal T K4 ^ 3)) * ofReal T ε *
            ((E_in q true).supportFn (0, -1) - (E_in p true).supportFn (0, -1)) ≤
            (E_in q true).supportFn (0, 1) - (E_in p true).supportFn (0, 1) := by
          have hm := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hε_le (show 0 ≤ 1 / (4 * ofReal T K4 ^ 3) by positivity)) hd4_p.le
          exact le_trans hm hrat_lo
        have hmul_c : ofReal T c_thr ≤ (1 / (10 ^ 12 * (1 + ofReal T (C0 : ℝ)) ^ 2)) * ((1 / (4 * ofReal T K4 ^ 3)) * ofReal T ε) := by
          have hR : c_thr ≤ (1 / (10 ^ 12 * (1 + (C0 : ℝ)) ^ 2)) * ((1 / (4 * K4 ^ 3)) * ε) := by
            dsimp only [c_thr]
            have h1 : (0 : ℝ) < (1 + (C0 : ℝ)) ^ 2 := by positivity
            have h2 : (0 : ℝ) < K4 ^ 3 := by positivity
            rw [div_le_iff₀ (by positivity)]
            have : (1 / (10 ^ 12 * (1 + (C0 : ℝ)) ^ 2)) * ((1 / (4 * K4 ^ 3)) * ε) * (10 ^ 13 * (1 + (C0 : ℝ)) ^ 2 * K4 ^ 3) = (5 / 2 : ℝ) * ε := by
              field_simp [h1.ne', h2.ne']; ring
            linarith
          have hT := (ofReal_le_iff T).mpr hR
          simpa [map_mul, map_div₀, map_one, map_pow, map_add, map_ofNat] using hT
        have h1 := mul_le_mul_of_nonneg_right (le_trans hw4_lt.le hmul_c) hd4_p.le
        have h2 := mul_le_mul_of_nonneg_left hrat_pq (show (0 : T.carrier) ≤ 1 / (10 ^ 12 * (1 + ofReal T (C0 : ℝ)) ^ 2) by
          have : (0 : T.carrier) ≤ ofReal T (C0 : ℝ) := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (Nat.cast_nonneg C0)
          positivity)
        linarith only [h1, h2,
          show (1 / (10 ^ 12 * (1 + ofReal T (C0 : ℝ)) ^ 2) : T.carrier) * ((1 / (4 * ofReal T K4 ^ 3)) * ofReal T ε) *
            ((E_in q true).supportFn (0, -1) - (E_in p true).supportFn (0, -1)) =
            (1 / (10 ^ 12 * (1 + ofReal T (C0 : ℝ)) ^ 2) : T.carrier) * ((1 / (4 * ofReal T K4 ^ 3)) * ofReal T ε *
            ((E_in q true).supportFn (0, -1) - (E_in p true).supportFn (0, -1))) by ring])
  -- Step 6: Extract `rG := √(√R4_ref)` with `0 < rG`, `IsInfinitesimal rG`, `rG ^ 4 = R4_ref`!
  set rG : T.carrier := sqrtU T (sqrtU T R4_ref)
  have hrG_pos : 0 < rG := sqrtU_pos T (sqrtU_pos T hR4_pos)
  have hrG4 : rG ^ 4 = R4_ref := by
    have h1 := sqrtU_sq T (sqrtU_nonneg T R4_ref)
    have h2 := sqrtU_sq T hR4_pos.le
    calc rG ^ 4 = (rG ^ 2) ^ 2 := by ring
      _ = (sqrtU T R4_ref) ^ 2 := by rw [h1]
      _ = R4_ref := h2
  have hrG_inf : IsInfinitesimal rG := by
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have h4 := (isInfinitesimal_iff_lt.mp hR4_inf) (ε ^ 4) (pow_pos hε 4)
    rw [abs_of_pos hR4_pos, ← hrG4, map_pow] at h4
    rw [abs_of_pos hrG_pos]
    by_contra hge; push Not at hge
    have hεT : 0 < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
    have hpow := pow_le_pow_left₀ hεT.le hge 4
    linarith
  have hrG_lt1 : rG < 1 := by
    have h := (isInfinitesimal_iff_lt.mp hrG_inf) 1 one_pos; rwa [abs_of_pos hrG_pos, map_one] at h
  have hR4_le1 : R4_ref ≤ 1 := by
    rw [← hrG4]
    have : rG ^ 2 ≤ 1 := by nlinarith only [hrG_pos, hrG_lt1]
    nlinarith only [this, sq_nonneg rG]
  have hrG2_eq : sqrtU T R4_ref = rG ^ 2 := (sqrtU_sq T (sqrtU_nonneg T R4_ref)).symm
  -- Step 7: Reserve `(m1 + 1)`-margin interior `G_int : Fin 3 → Fin N1 → Fin N_G`, normalize by `e_top`,
  -- and apply `stage2_subcase2b_enclose_box_scale` to `G_int`!
  let G_int : Fin 3 → Fin N1 → Fin N_G := fun j i => ⟨m1 + 1 + i.1, by have := i.2; omega⟩
  have hG_int_mono : ∀ j, StrictMono (G_int j) := fun j a b hab => by
    simp only [G_int, Fin.lt_def] at hab ⊢; omega
  have hG_int_mgn : ∀ j, m1 + 1 ≤ (G_int j ⟨0, by omega⟩).1 ∧ (G_int j ⟨N1 - 1, by omega⟩).1 + m1 + 1 < N_G := fun j => by
    simp only [G_int]; omega
  set bot_int : Fin 3 → Fin N_G := fun j => G_int j ⟨0, by omega⟩
  set top_int : Fin 3 → Fin N_G := fun j => G_int j ⟨N1 - 1, by omega⟩
  set e_top : ShapeEllipseU T := E_G top_int true
  obtain ⟨_, hA0_int, ha4_int, hM2_int⟩ := stage2_subcase2b_enclose_box_scale (by omega : 4 ≤ m1) (by omega : 2 ≤ N1)
    hEG_mono hEG_disk hsB0 hsB_inf hEG_nd (Nat.cast_nonneg C0)
    (fun B hB => by simpa [map_natCast] using hEG_bal B hB)
    hCh_m1_1000 hlex0_G hlex4_G hK4_ge2 hR4_pos hR4_le1 hR4_edge G_int hG_int_mono hG_int_mgn
  set d4_int : T.carrier := (E_G top_int true).supportFn (0, -1) - (E_G bot_int true).supportFn (0, -1)
  have hd4_int_pos : 0 < d4_int := (hR4_edge bot_int top_int
    (fun j => (hG_int_mono j).monotone (by simp [Fin.le_def]))
    (hG_int_mono k4 (by simp only [Fin.lt_def]; omega))
    (fun j => by dsimp only [bot_int, G_int]; omega)
    (fun j => by dsimp only [top_int, G_int]; omega)).2.1
  have hd4_int_le_2sB : d4_int ≤ 2 * sB := by
    have h1 := abs_le.mp (hEG_nd top_int (-(piU T / 2)))
    have h2 := abs_le.mp (hEG_nd bot_int (-(piU T / 2)))
    have hs_eq : ∀ e : ShapeEllipseU T, e.supportTheta (-(piU T / 2)) = e.supportFn (0, -1) := fun e => by
      unfold supportTheta; rw [cosU_neg, cosU_pi_div_two, sinU_neg, sinU_pi_div_two]
    rw [hs_eq] at h1 h2; dsimp only [d4_int]; linarith
  have hd4_int_inf : IsInfinitesimal d4_int := by
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (ε / 2) (by positivity)
    rw [abs_of_nonneg hsB0, map_div₀, map_ofNat] at h
    rw [abs_of_pos hd4_int_pos]; linarith
  have hsB_small : sB ≤ (1 / 100000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num)
    rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h
    exact h.le
  -- `e_top.northNorm` bounds on every `x : Fin 3 → Fin N1`
  have htop_int_sub : ∀ (x : Fin 3 → Fin N1) (b : Bool), (E_G (fun j => G_int j (x j)) b).toSet ⊆ e_top.toSet := fun x b =>
    (hEG_hom _ _ b true).mp ⟨fun j => (hG_int_mono j).monotone (by change (x j).1 ≤ N1 - 1; omega), Or.inr rfl⟩
  have he_top_s22_ge : (1 / 2 : T.carrier) ≤ sqrtU T e_top.s22 := by
    have h1 := (abs_le.mp (hEG_nd top_int (piU T / 2))).1
    have h2 := (abs_le.mp (hEG_nd top_int (-(piU T / 2)))).1
    have hN : e_top.supportTheta (piU T / 2) = e_top.supportFn (0, 1) := by
      unfold supportTheta; rw [cosU_pi_div_two, sinU_pi_div_two]
    have hS : e_top.supportTheta (-(piU T / 2)) = e_top.supportFn (0, -1) := by
      unfold supportTheta; rw [cosU_neg, cosU_pi_div_two, sinU_neg, sinU_pi_div_two]
    have hsum : e_top.supportFn (0, 1) + e_top.supportFn (0, -1) = 2 * sqrtU T e_top.s22 := by
      simp [supportFn, halfWidth, quadForm]; ring
    rw [hN] at h1; rw [hS] at h2; linarith
  have he_top_s22_pos : 0 < sqrtU T e_top.s22 := sqrtU_pos T e_top.s22_pos
  have h1m_n_eq : ∀ e : ShapeEllipseU T,
      1 - (e_top.northNorm e).supportFn (0, 1) = (1 / sqrtU T e_top.s22) * (e_top.supportFn (0, 1) - e.supportFn (0, 1)) ∧
      1 - (e_top.northNorm e).supportFn (0, -1) = (1 / sqrtU T e_top.s22) * (e_top.supportFn (0, -1) - e.supportFn (0, -1)) := fun e => by
    have hsf : ∀ sgn : T.carrier, sgn ^ 2 = 1 →
        (e_top.northNorm e).supportFn (0, sgn) =
          (1 / sqrtU T e_top.s22) * (-sgn * e_top.cy + e.supportFn (0, sgn)) := fun sgn hsgn => by
      dsimp only [northNorm]; rw [e.affineMap_supportFn]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      have hsq1 := sqrtU_sq T (mul_nonneg e.s22_pos.le (sq_nonneg (1 / sqrtU T e_top.s22 * sgn)))
      have hsq2 := sqrtU_sq T e.s22_pos.le
      have hsr : sqrtU T (e.s22 * (1 / sqrtU T e_top.s22 * sgn) ^ 2) = (1 / sqrtU T e_top.s22) * sqrtU T e.s22 := by
        have hmul : ((1 / sqrtU T e_top.s22) * sqrtU T e.s22) ^ 2 = e.s22 * (1 / sqrtU T e_top.s22 * sgn) ^ 2 := by
          rw [mul_pow, mul_pow, hsgn, hsq2]; ring
        nlinarith only [hsq1, hmul, sqrtU_nonneg T (e.s22 * (1 / sqrtU T e_top.s22 * sgn) ^ 2),
          mul_nonneg (one_div_pos.mpr he_top_s22_pos).le (sqrtU_nonneg T e.s22)]
      have he_sf : e.supportFn (0, sgn) = sgn * e.cy + sqrtU T e.s22 := by
        simp only [supportFn, halfWidth, quadForm, zero_mul, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0), mul_zero, hsgn, mul_one]; ring
      have he2 : e.supportFn (0, 1 / sqrtU T e_top.s22 * sgn) = (1 / sqrtU T e_top.s22) * e.supportFn (0, sgn) := by
        simp only [supportFn, halfWidth, quadForm, zero_mul, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0), mul_zero, hsgn, mul_one]
        rw [hsr]; ring
      rw [he2]; ring
    have htop1 : e_top.supportFn (0, 1) = e_top.cy + sqrtU T e_top.s22 := by
      simp [supportFn, halfWidth, quadForm]
    have htopm1 : e_top.supportFn (0, -1) = -e_top.cy + sqrtU T e_top.s22 := by
      simp [supportFn, halfWidth, quadForm]
    constructor
    · rw [hsf 1 (by norm_num), htop1]; field_simp [he_top_s22_pos.ne']; ring
    · rw [hsf (-1) (by norm_num), htopm1]; field_simp [he_top_s22_pos.ne']; ring
  have h0_tiny_int : ∀ x : Fin 3 → Fin N1,
      IsLittleO (1 - (e_top.northNorm (E_G (fun j => G_int j (x j)) true)).supportFn (0, 1)) (rG ^ 2) := fun x => by
    have hsub : (E_G (fun j => G_int j (x j)) true).toSet ⊆ e_top.toSet := htop_int_sub x true
    have hbr := northNorm_dualCoeffs_bridge _ _ sB hsB0 hsB_small hsub (hEG_disk _) (hEG_nd _) (hEG_nd _)
    have hA0_le : (e_top.northNorm (E_G (fun j => G_int j (x j)) true)).dualCoeff0 ≤ ofReal T (100 * K4 ^ 3) * R4_ref * d4_int :=
      le_trans (le_A0Box (by omega : 1 ≤ N1) E_G G_int x) hA0_int
    have ha0_nn : 0 ≤ e_top.supportFn (0, 1) - (E_G (fun j => G_int j (x j)) true).supportFn (0, 1) :=
      sub_nonneg.mpr ((subset_iff_supportFn_le T _ _).mp hsub (0, 1))
    have ha0_le : e_top.supportFn (0, 1) - (E_G (fun j => G_int j (x j)) true).supportFn (0, 1) ≤
        2 * (e_top.northNorm (E_G (fun j => G_int j (x j)) true)).dualCoeff0 := by
      rw [a0Edge_eq_supportFn] at hbr; nlinarith only [hbr.2.2.1, ha0_nn, hsB0, hsB_small]
    have hinv_le2 : 1 / sqrtU T e_top.s22 ≤ 2 := by rw [div_le_iff₀ he_top_s22_pos]; linarith only [he_top_s22_ge]
    have h1m_le : 1 - (e_top.northNorm (E_G (fun j => G_int j (x j)) true)).supportFn (0, 1) ≤
        4 * ofReal T (100 * K4 ^ 3) * R4_ref * d4_int := by
      rw [(h1m_n_eq _).1]
      have hm := mul_le_mul_of_nonneg_right hinv_le2 ha0_nn
      linarith only [hm, ha0_le, hA0_le]
    have h1m_nn : 0 ≤ 1 - (e_top.northNorm (E_G (fun j => G_int j (x j)) true)).supportFn (0, 1) := by
      rw [(h1m_n_eq _).1]; exact mul_nonneg (one_div_pos.mpr he_top_s22_pos).le ha0_nn
    rw [isLittleO_pos_iff h1m_nn (sq_pos_of_pos hrG_pos)]; intro C hC
    have h4K_pos : 0 < 4 * (100 * K4 ^ 3) := by positivity
    have hd_lt := (isInfinitesimal_iff_lt.mp hd4_int_inf) (1 / (C * (4 * (100 * K4 ^ 3)))) (by positivity)
    rw [abs_of_pos hd4_int_pos] at hd_lt
    have hC_posT : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
    have h4_eq : 4 * ofReal T (100 * K4 ^ 3) = ofReal T (4 * (100 * K4 ^ 3)) := by rw [← map_ofNat (ofReal T) 4, ← map_mul]
    have h1 : ofReal T C * (4 * ofReal T (100 * K4 ^ 3) * R4_ref * d4_int) ≤ R4_ref := by
      rw [h4_eq]
      have hm := mul_le_mul_of_nonneg_left hd_lt.le (show 0 ≤ ofReal T C * ofReal T (4 * (100 * K4 ^ 3)) * R4_ref by
        have h4T : (0 : T.carrier) < ofReal T (4 * (100 * K4 ^ 3)) := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T h4K_pos
        exact mul_nonneg (mul_nonneg hC_posT.le h4T.le) hR4_pos.le)
      have hsimp : ofReal T C * ofReal T (4 * (100 * K4 ^ 3)) * R4_ref * ofReal T (1 / (C * (4 * (100 * K4 ^ 3)))) = R4_ref := by
        have h1' : ofReal T C * ofReal T (4 * (100 * K4 ^ 3)) * ofReal T (1 / (C * (4 * (100 * K4 ^ 3)))) = 1 := by
          rw [← map_mul, ← map_mul, mul_one_div_cancel (mul_ne_zero hC.ne' h4K_pos.ne'), map_one]
        linear_combination R4_ref * h1'
      linarith only [hm, hsimp, show ofReal T C * (ofReal T (4 * (100 * K4 ^ 3)) * R4_ref * d4_int) =
        ofReal T C * ofReal T (4 * (100 * K4 ^ 3)) * R4_ref * d4_int by ring]
    have hR4_le_r2 : R4_ref ≤ rG ^ 2 := by rw [← hrG4]; nlinarith [sq_nonneg rG, hrG_pos, hrG_lt1]
    exact le_trans (mul_le_mul_of_nonneg_left h1m_le hC_posT.le) (le_trans h1 hR4_le_r2)
  have h4_inf_int : ∀ x : Fin 3 → Fin N1,
      IsInfinitesimal (1 - (e_top.northNorm (E_G (fun j => G_int j (x j)) true)).supportFn (0, -1)) := fun x => by
    have hsub : (E_G (fun j => G_int j (x j)) true).toSet ⊆ e_top.toSet := htop_int_sub x true
    have hbot : (E_G bot_int true).toSet ⊆ (E_G (fun j => G_int j (x j)) true).toSet :=
      hEG_mono _ _ fun j => (hG_int_mono j).monotone (by simp [Fin.le_def])
    have ha4_nn : 0 ≤ e_top.supportFn (0, -1) - (E_G (fun j => G_int j (x j)) true).supportFn (0, -1) :=
      sub_nonneg.mpr ((subset_iff_supportFn_le T _ _).mp hsub (0, -1))
    have ha4_le : e_top.supportFn (0, -1) - (E_G (fun j => G_int j (x j)) true).supportFn (0, -1) ≤ d4_int := by
      have := (subset_iff_supportFn_le T _ _).mp hbot (0, -1); dsimp only [d4_int]; linarith
    have hinv_le2 : 1 / sqrtU T e_top.s22 ≤ 2 := by rw [div_le_iff₀ he_top_s22_pos]; linarith only [he_top_s22_ge]
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have h := (isInfinitesimal_iff_lt.mp hd4_int_inf) (ε / 2) (by positivity)
    rw [abs_of_pos hd4_int_pos, map_div₀, map_ofNat] at h
    rw [(h1m_n_eq _).2, abs_of_nonneg (mul_nonneg (one_div_pos.mpr he_top_s22_pos).le ha4_nn)]
    have hm := mul_le_mul_of_nonneg_right hinv_le2 ha4_nn
    linarith only [hm, ha4_le, h]
  -- Quartic gap `hgap_int` on every `x : Fin 3 → Fin N1` via `northNorm_gap_le_quartic`!
  set C_box : T.carrier := ofReal T (20000 * (1 + (C0 : ℝ)) * K4 ^ 3)
  have hC_box_nn : 0 ≤ C_box := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)
  set a4G : T.carrier := 40 * C_box * d4_int
  have ha4G_nn : 0 ≤ a4G := by positivity
  have ha4G_inf : IsInfinitesimal a4G := by
    have : a4G = d4_int * ofReal T (40 * (20000 * (1 + (C0 : ℝ)) * K4 ^ 3)) := by
      dsimp only [a4G, C_box]; rw [← map_ofNat (ofReal T) 40, ← map_mul]; ring
    rw [this]; exact IsInfinitesimal.mul_finite hd4_int_inf (isFinite_ofReal T _)
  have hgap_int : ∀ (x : Fin 3 → Fin N1) (w : T.carrier),
      1 - (e_top.northNorm (E_G (fun j => G_int j (x j)) true)).supportFn (uStereoU T w) ≤
        a4G * (rG ^ 4 + w ^ 4) := fun x w => by
    set gx := e_top.northNorm (E_G (fun j => G_int j (x j)) true)
    have hgxB : gx.toSet ⊆ unitDisk2DU T := by rw [← northNorm_self]; exact northNorm_subset_mono _ (htop_int_sub x true)
    have hgx_A0 : gx.dualCoeff0 ≤ C_box * rG ^ 4 * d4_int := by
      have h1 := le_trans (le_A0Box (by omega : 1 ≤ N1) E_G G_int x) hA0_int
      rw [← hrG4] at h1
      have hle : ofReal T (100 * K4 ^ 3) ≤ C_box := (ofReal_le_iff T).mpr (by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ K4) 3])
      exact le_trans h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) hd4_int_pos.le)
    have hgx_A2 : max 0 gx.dualCoeff2 ≤ C_box * rG ^ 2 * d4_int := by
      have h1 := le_trans (le_M2Box (by omega : 1 ≤ N1) E_G G_int x) hM2_int
      rwa [hrG2_eq] at h1
    have hgx_A4 : gx.dualCoeff4 ≤ C_box * d4_int := by
      have h1 := le_trans (le_a4Box (by omega : 1 ≤ N1) E_G G_int x) ha4_int
      have hle : (100 : T.carrier) ≤ C_box := by
        have := (ofReal_le_iff T).mpr (show (100 : ℝ) ≤ 20000 * (1 + (C0 : ℝ)) * K4 ^ 3 by
          have : (1 : ℝ) ≤ K4 ^ 3 := one_le_pow₀ (by linarith); nlinarith)
        rwa [map_ofNat] at this
      exact le_trans h1 (mul_le_mul_of_nonneg_right hle hd4_int_pos.le)
    have hgx_nd : gx.nearDisk (1 / 4 : T.carrier) := by
      have hds := dualScale_le_20_main gx hgxB
      have hmax : max (max gx.dualCoeff0 (max 0 gx.dualCoeff2)) gx.dualCoeff4 ≤ C_box * d4_int := by
        have hr4_le : rG ^ 4 ≤ 1 := by rw [hrG4]; exact hR4_le1
        have hr2_le : rG ^ 2 ≤ 1 := by nlinarith only [hrG_pos, hrG_lt1]
        have h0' : gx.dualCoeff0 ≤ C_box * d4_int :=
          le_trans hgx_A0 (by nlinarith [mul_le_mul_of_nonneg_left hr4_le hC_box_nn, hd4_int_pos])
        have h2' : max 0 gx.dualCoeff2 ≤ C_box * d4_int :=
          le_trans hgx_A2 (by nlinarith [mul_le_mul_of_nonneg_left hr2_le hC_box_nn, hd4_int_pos])
        exact max_le (max_le h0' h2') hgx_A4
      have hsm : dualScale gx ≤ (1 / 100 : T.carrier) := by
        have hinf_Cd : IsInfinitesimal (C_box * d4_int) := by
          rw [mul_comm]; exact IsInfinitesimal.mul_finite hd4_int_inf (isFinite_ofReal T _)
        have hlt := (isInfinitesimal_iff_lt.mp hinf_Cd) (1 / 2000) (by norm_num)
        rw [abs_of_nonneg (by positivity), map_div₀, map_one, map_ofNat] at hlt
        linarith only [hds, hmax, hlt]
      have hnd_ds := nearDisk_of_dualScale_small gx hgxB hsm
      intro θ; exact le_trans (hnd_ds θ) (by linarith only [hsm])
    exact northNorm_gap_le_quartic gx hgxB hgx_nd hC_box_nn hrG_pos.le hd4_int_pos.le hgx_A0 hgx_A2 hgx_A4 w
  -- Step 8: Boost `E_G` on `G_int` by `g_{rG} ∘ T_np(e_top)`!
  let E_int : (Fin 3 → Fin N1) → Bool → ShapeEllipseU T := fun x b => E_G (fun j => G_int j (x j)) b
  have hEint_mono : ∀ x y, x ≤ y → (E_int x true).toSet ⊆ (E_int y true).toSet := fun x y h =>
    hEG_mono _ _ fun j => (hG_int_mono j).monotone (h j)
  let Eb : (Fin 3 → Fin N1) → Bool → ShapeEllipseU T := fun x b =>
    boostShapeEllipseU (e_top.northNorm (E_int x b)) rG
      (by rw [← northNorm_self]; exact northNorm_subset_mono _ (htop_int_sub x b)) hrG_pos
  have hEb_hom : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (Eb x a).toSet ⊆ (Eb y b).toSet := fun x y a b => by
    dsimp only [Eb, E_int]
    rw [← boostShapeEllipseU_subset_iff, northNorm_subset_iff, ← hEG_hom]
    exact and_congr_left' ⟨fun h j => (hG_int_mono j).monotone (h j), fun h j => (hG_int_mono j).le_iff_le.mp (h j)⟩
  have hEb_disk : ∀ x, (Eb x true).toSet ⊆ unitDisk2DU T := fun x => boostShapeEllipseU_subset_unitDisk T _ _ _ hrG_pos
  -- Prove `Eb x true` is `sTilde`-nearDisk for ALL `x : Fin 3 → Fin N1`!
  set sTilde : T.carrier := ofReal T (10 ^ 7 * (1 + (C0 : ℝ)) * K4 ^ 3) * (rG ^ 2 * d4_int)
  have hsT0 : 0 ≤ sTilde := by
    have : 0 ≤ ofReal T (10 ^ 7 * (1 + (C0 : ℝ)) * K4 ^ 3) := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)
    positivity
  have hsT_inf : IsInfinitesimal sTilde := by
    have h1 : IsInfinitesimal (rG ^ 2 * d4_int) :=
      IsInfinitesimal.mul_finite (by rw [sq]; exact IsInfinitesimal.mul_finite hrG_inf hrG_inf.isFinite) hd4_int_inf.isFinite
    dsimp only [sTilde]; rw [mul_comm]; exact IsInfinitesimal.mul_finite h1 (isFinite_ofReal T _)
  have hEb_nd : ∀ x : Fin 3 → Fin N1, (Eb x true).nearDisk sTilde := by
    have hbe := boost_box_dualCoeff_equiv (by omega : 1 ≤ N1) hEint_mono e_top (fun x => htop_int_sub x true)
      hrG_pos hrG_inf h0_tiny_int h4_inf_int (fun _ i => i) (fun _ _ _ h => h)
    dsimp only at hbe
    -- Note `E_int (fun _ => ⟨N1 - 1, _⟩) true = e_top`, so `Eb top_N1 true = unitDisk T`,
    -- and `(unitDisk T).northNorm (Eb x true) = Eb x true`!
    have htop_eq : Eb (fun _ => ⟨N1 - 1, by omega⟩) true = unitDisk T := by
      dsimp only [Eb, E_int]
      have h1 : e_top.northNorm (E_G (fun j => G_int j ⟨N1 - 1, by omega⟩) true) = unitDisk T := by
        change e_top.northNorm e_top = unitDisk T
        have hs22 : 0 < e_top.s22 := e_top.s22_pos
        have hdet : 0 < e_top.det := e_top.det_pos
        have hsq1 : sqrtU T (e_top.s22 / e_top.det) ^ 2 = e_top.s22 / e_top.det := sqrtU_sq T (div_nonneg hs22.le hdet.le)
        have hsq2 : sqrtU T (e_top.s22 * e_top.det) ^ 2 = e_top.s22 * e_top.det := sqrtU_sq T (mul_nonneg hs22.le hdet.le)
        have hsq3 : sqrtU T e_top.s22 ^ 2 = e_top.s22 := sqrtU_sq T hs22.le
        have hmul12 : sqrtU T (e_top.s22 / e_top.det) * sqrtU T (e_top.s22 * e_top.det) = e_top.s22 := by
          have hsq : (sqrtU T (e_top.s22 / e_top.det) * sqrtU T (e_top.s22 * e_top.det)) ^ 2 = e_top.s22 ^ 2 := by
            rw [mul_pow, hsq1, hsq2]; field_simp [hdet.ne']
          nlinarith only [hsq, hs22, mul_nonneg (sqrtU_nonneg T (e_top.s22 / e_top.det)) (sqrtU_nonneg T (e_top.s22 * e_top.det))]
        have hmul23 : sqrtU T (e_top.s22 * e_top.det) * sqrtU T e_top.s22 = e_top.s22 * sqrtU T e_top.det := by
          have hsq : (sqrtU T (e_top.s22 * e_top.det) * sqrtU T e_top.s22) ^ 2 = (e_top.s22 * sqrtU T e_top.det) ^ 2 := by
            rw [mul_pow, mul_pow, hsq2, hsq3, sqrtU_sq T hdet.le]; ring
          nlinarith only [hsq, hs22, mul_nonneg (sqrtU_nonneg T (e_top.s22 * e_top.det)) (sqrtU_nonneg T e_top.s22),
            mul_nonneg hs22.le (sqrtU_nonneg T e_top.det)]
        have hp1 : 0 < sqrtU T (e_top.s22 / e_top.det) := sqrtU_pos T (div_pos hs22 hdet)
        have hp2 : 0 < sqrtU T (e_top.s22 * e_top.det) := sqrtU_pos T (mul_pos hs22 hdet)
        have hp3 : 0 < sqrtU T e_top.s22 := sqrtU_pos T hs22
        apply ShapeEllipseU.ext
        · dsimp only [northNorm, affineMap, unitDisk]; ring
        · dsimp only [northNorm, affineMap, unitDisk]; ring
        · dsimp only [northNorm, affineMap, unitDisk]
          have hd : e_top.s11 * e_top.s22 - e_top.s12 ^ 2 = e_top.det := rfl
          have : e_top.s11 * sqrtU T (e_top.s22 / e_top.det) ^ 2 +
              2 * e_top.s12 * sqrtU T (e_top.s22 / e_top.det) * (-e_top.s12 / sqrtU T (e_top.s22 * e_top.det)) +
              e_top.s22 * (-e_top.s12 / sqrtU T (e_top.s22 * e_top.det)) ^ 2 = 1 := by
            rw [hsq1, div_pow, neg_sq, hsq2]
            have hsimp : 2 * e_top.s12 * sqrtU T (e_top.s22 / e_top.det) * (-e_top.s12 / sqrtU T (e_top.s22 * e_top.det)) =
                -2 * e_top.s12 ^ 2 / e_top.det := by
              rw [eq_div_iff hdet.ne']
              have h1' : sqrtU T (e_top.s22 / e_top.det) / sqrtU T (e_top.s22 * e_top.det) = 1 / e_top.det := by
                rw [div_eq_div_iff hp2.ne' hdet.ne', one_mul]
                have := congrArg (· * e_top.det) (show sqrtU T (e_top.s22 / e_top.det) ^ 2 = e_top.s22 / e_top.det from hsq1)
                have hsq_l : (sqrtU T (e_top.s22 / e_top.det) * e_top.det) ^ 2 = e_top.s22 * e_top.det := by
                  rw [mul_pow, hsq1]; field_simp [hdet.ne']
                nlinarith only [hsq_l, hsq2, mul_nonneg hp1.le hdet.le, hp2]
              have h2' : 2 * e_top.s12 * sqrtU T (e_top.s22 / e_top.det) * (-e_top.s12 / sqrtU T (e_top.s22 * e_top.det)) * e_top.det =
                  -2 * e_top.s12 ^ 2 * (sqrtU T (e_top.s22 / e_top.det) / sqrtU T (e_top.s22 * e_top.det)) * e_top.det := by ring
              rw [h2', h1']; field_simp [hdet.ne']
            rw [hsimp, show e_top.s22 * (e_top.s12 ^ 2 / (e_top.s22 * e_top.det)) = e_top.s12 ^ 2 / e_top.det by field_simp [hs22.ne', hdet.ne']]
            field_simp [hdet.ne']; linear_combination hd
          exact this
        · dsimp only [northNorm, affineMap, unitDisk]
          simp only [mul_zero, zero_mul, add_zero, zero_add]
          have h1' : sqrtU T (e_top.s22 / e_top.det) / sqrtU T e_top.s22 = 1 / sqrtU T e_top.det := by
            rw [div_eq_div_iff hp3.ne' (sqrtU_pos T hdet).ne', one_mul]
            have hsq : (sqrtU T (e_top.s22 / e_top.det) * sqrtU T e_top.det) ^ 2 = e_top.s22 := by
              rw [mul_pow, hsq1, sqrtU_sq T hdet.le]; field_simp [hdet.ne']
            nlinarith only [hsq, hsq3, mul_nonneg hp1.le (sqrtU_nonneg T e_top.det), hp3]
          have h2' : e_top.s22 / (sqrtU T (e_top.s22 * e_top.det) * sqrtU T e_top.s22) = 1 / sqrtU T e_top.det := by
            rw [hmul23]; field_simp [hs22.ne', (sqrtU_pos T hdet).ne']
          have halg : e_top.s12 * (sqrtU T (e_top.s22 / e_top.det) * (1 / sqrtU T e_top.s22)) +
              e_top.s22 * (-e_top.s12 / sqrtU T (e_top.s22 * e_top.det)) * (1 / sqrtU T e_top.s22) =
              e_top.s12 * (sqrtU T (e_top.s22 / e_top.det) / sqrtU T e_top.s22 -
                e_top.s22 / (sqrtU T (e_top.s22 * e_top.det) * sqrtU T e_top.s22)) := by ring
          rw [halg, h1', h2', sub_self, mul_zero]
        · dsimp only [northNorm, affineMap, unitDisk]
          simp only [mul_zero, zero_mul, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0)]
          rw [div_pow, one_pow, hsq3]; field_simp [hs22.ne']
      simpa only [h1] using boostShapeEllipseU_unitDisk T rG hrG_pos
    have hnn_id : ∀ x : Fin 3 → Fin N1, (Eb (fun _ => ⟨N1 - 1, by omega⟩) true).northNorm (Eb x true) = Eb x true := fun x => by
      rw [htop_eq]
      apply ShapeEllipseU.ext <;>
        simp [northNorm, unitDisk, affineMap, det, sqrtU_one]
    intro x
    set gx := Eb x true
    have hgx_A0 : gx.dualCoeff0 ≤ ofReal T (200 * K4 ^ 3) * (rG ^ 2 * d4_int) := by
      have h1 : gx.dualCoeff0 ≤ A0Box (by omega : 1 ≤ N1) Eb (fun _ i => i) := by
        have := le_A0Box (by omega : 1 ≤ N1) Eb (fun _ i => i) x
        change ((Eb (fun _ => ⟨N1 - 1, by omega⟩) true).northNorm (Eb x true)).dualCoeff0 ≤ _ at this
        rwa [hnn_id x] at this
      have h2 := le_trans h1 (le_trans hbe.2.1 (mul_le_mul_of_nonneg_left hA0_int (by positivity)))
      have hsimp : 2 * rG⁻¹ ^ 2 * (ofReal T (100 * K4 ^ 3) * R4_ref * d4_int) =
          ofReal T (200 * K4 ^ 3) * (rG ^ 2 * d4_int) := by
        rw [← hrG4, map_mul, map_mul, map_ofNat, map_ofNat]; field_simp [hrG_pos.ne']; ring
      exact le_trans h2 hsimp.le
    have hgx_A2 : max 0 gx.dualCoeff2 ≤ ofReal T (40000 * (1 + (C0 : ℝ)) * K4 ^ 3) * (rG ^ 2 * d4_int) := by
      have h1 : max 0 gx.dualCoeff2 ≤ M2Box (by omega : 1 ≤ N1) Eb (fun _ i => i) := by
        have := le_M2Box (by omega : 1 ≤ N1) Eb (fun _ i => i) x
        change max 0 ((Eb (fun _ => ⟨N1 - 1, by omega⟩) true).northNorm (Eb x true)).dualCoeff2 ≤ _ at this
        rwa [hnn_id x] at this
      have h2 := le_trans h1 (le_trans hbe.2.2.2.1 (mul_le_mul_of_nonneg_left hM2_int zero_le_two))
      rw [hrG2_eq] at h2
      have hsimp : 2 * (ofReal T (20000 * (1 + (C0 : ℝ)) * K4 ^ 3) * rG ^ 2 * d4_int) =
          ofReal T (40000 * (1 + (C0 : ℝ)) * K4 ^ 3) * (rG ^ 2 * d4_int) := by
        have h2c : 2 * ofReal T (20000 * (1 + (C0 : ℝ)) * K4 ^ 3) = ofReal T (40000 * (1 + (C0 : ℝ)) * K4 ^ 3) := by
          rw [← map_ofNat (ofReal T) 2, ← map_mul]; congr 1; ring
        rw [← h2c]; ring
      linarith only [h2, hsimp]
    have hgx_A4 : gx.dualCoeff4 ≤ 800 * (rG ^ 2 * d4_int) := by
      have h1 : gx.dualCoeff4 ≤ a4Box (by omega : 1 ≤ N1) Eb (fun _ i => i) := by
        have := le_a4Box (by omega : 1 ≤ N1) Eb (fun _ i => i) x
        change ((Eb (fun _ => ⟨N1 - 1, by omega⟩) true).northNorm (Eb x true)).dualCoeff4 ≤ _ at this
        rwa [hnn_id x] at this
      have h2 := le_trans h1 (le_trans hbe.2.2.2.2.2 (mul_le_mul_of_nonneg_left ha4_int (by positivity)))
      linarith only [h2]
    have hmax_le : max (max gx.dualCoeff0 (max 0 gx.dualCoeff2)) gx.dualCoeff4 ≤
        ofReal T (40000 * (1 + (C0 : ℝ)) * K4 ^ 3) * (rG ^ 2 * d4_int) := by
      have h1 : ofReal T (200 * K4 ^ 3) ≤ ofReal T (40000 * (1 + (C0 : ℝ)) * K4 ^ 3) :=
        (ofReal_le_iff T).mpr (by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ K4) 3])
      have h2 : (800 : T.carrier) ≤ ofReal T (40000 * (1 + (C0 : ℝ)) * K4 ^ 3) := by
        have := (ofReal_le_iff T).mpr (show (800 : ℝ) ≤ 40000 * (1 + (C0 : ℝ)) * K4 ^ 3 by
          have : (1 : ℝ) ≤ K4 ^ 3 := one_le_pow₀ (by linarith); nlinarith)
        rwa [map_ofNat] at this
      exact max_le (max_le (le_trans hgx_A0 (mul_le_mul_of_nonneg_right h1 (by positivity))) hgx_A2)
        (le_trans hgx_A4 (mul_le_mul_of_nonneg_right h2 (by positivity)))
    have hds_le : dualScale gx ≤ ofReal T (800000 * (1 + (C0 : ℝ)) * K4 ^ 3) * (rG ^ 2 * d4_int) := by
      have h20 := dualScale_le_20_main gx (hEb_disk x)
      have h20_eq : 20 * ofReal T (40000 * (1 + (C0 : ℝ)) * K4 ^ 3) = ofReal T (800000 * (1 + (C0 : ℝ)) * K4 ^ 3) := by
        rw [← map_ofNat (ofReal T) 20, ← map_mul]; congr 1; ring
      calc dualScale gx ≤ 20 * max (max gx.dualCoeff0 (max 0 gx.dualCoeff2)) gx.dualCoeff4 := h20
        _ ≤ 20 * (ofReal T (40000 * (1 + (C0 : ℝ)) * K4 ^ 3) * (rG ^ 2 * d4_int)) :=
            mul_le_mul_of_nonneg_left hmax_le (by norm_num : (0 : T.carrier) ≤ 20)
        _ = 20 * ofReal T (40000 * (1 + (C0 : ℝ)) * K4 ^ 3) * (rG ^ 2 * d4_int) := by ring
        _ = ofReal T (800000 * (1 + (C0 : ℝ)) * K4 ^ 3) * (rG ^ 2 * d4_int) := by rw [h20_eq]
    have h5ds_le : 5 * dualScale gx ≤ sTilde := by
      have h5 : 5 * ofReal T (800000 * (1 + (C0 : ℝ)) * K4 ^ 3) ≤ ofReal T (10 ^ 7 * (1 + (C0 : ℝ)) * K4 ^ 3) := by
        rw [← map_ofNat (ofReal T) 5, ← map_mul]
        exact (ofReal_le_iff T).mpr (by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ K4) 3])
      have hm := mul_le_mul_of_nonneg_left hds_le (by norm_num : (0 : T.carrier) ≤ 5)
      have hm2 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ rG ^ 2 * d4_int by positivity)
      dsimp only [sTilde]
      linarith only [hm, hm2,
        show 5 * (ofReal T (800000 * (1 + (C0 : ℝ)) * K4 ^ 3) * (rG ^ 2 * d4_int)) =
          5 * ofReal T (800000 * (1 + (C0 : ℝ)) * K4 ^ 3) * (rG ^ 2 * d4_int) by ring]
    have hds_sm : dualScale gx ≤ (1 / 100 : T.carrier) := by
      have hlt := (isInfinitesimal_iff_lt.mp hsT_inf) (1 / 20) (by norm_num)
      rw [abs_of_nonneg hsT0, map_div₀, map_one, map_ofNat] at hlt; linarith only [h5ds_le, hlt]
    intro θ; exact le_trans (nearDisk_of_dualScale_small gx (hEb_disk x) hds_sm θ) h5ds_le
  -- Step 9: Ceiling floor `sTilde ≪ dualScale (Eb top_N1 false)` via `lem_4_6_boost_floor`!
  set top_N1 : Fin 3 → Fin N1 := fun _ => ⟨N1 - 1, by omega⟩
  have hceil_Eb : IsLittleO sTilde (dualScale (Eb top_N1 false)) := by
    set F_sub := E_int top_N1 false
    set F_top := E (fun _ => ⟨M - 1, by omega⟩) false
    have hF_sub_top : F_sub.toSet ⊆ F_top.toSet :=
      (hom _ _ false false).mp ⟨fun j => by change (G j _).1 ≤ M - 1; omega, Or.inl rfl⟩
    have hF_top_B : F_top.toSet ⊆ unitDisk2DU T :=
      ((hom _ _ false true).mp ⟨le_rfl, Or.inl rfl⟩).trans (hdisk _)
    have hΛ1 := isLittleO_dualScale_of_subset F_sub F_top sB hsB0 hsB_inf hF_sub_top hF_top_B hceil
    have hFe2 : F_sub.toSet ⊆ e_top.toSet := (hEG_hom _ _ false true).mp ⟨le_rfl, Or.inl rfl⟩
    have hΛ2 := isLittleO_dualScale_northNorm e_top F_sub sB hsB0 hsB_inf hFe2 (hEG_disk _) (hEG_nd _) hΛ1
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
      (2 * sB) d4_int rG (rG ^ 2 * d4_int) (by linarith) h2sB_inf hΛ2_2sB hd4_int_pos
      (by linarith only [hd4_int_le_2sB, hsB0]) hrG_pos hrG_inf rfl
    have hpos := lt_of_le_of_ne (dualScale_nonneg _) (Ne.symm hfloor.1)
    rw [isLittleO_pos_iff hsT0 hpos]; intro C hC
    set D : ℝ := C * (10 ^ 7 * (1 + (C0 : ℝ)) * K4 ^ 3)
    have h := (isLittleO_pos_iff (show 0 ≤ rG ^ 2 * d4_int by positivity) hpos).mp hfloor D (by positivity)
    dsimp only [sTilde, D] at h ⊢
    rw [map_mul] at h; linarith only [h, show ofReal T C * (ofReal T (10 ^ 7 * (1 + (C0 : ℝ)) * K4 ^ 3) * (rG ^ 2 * d4_int)) =
      ofReal T C * ofReal T (10 ^ 7 * (1 + (C0 : ℝ)) * K4 ^ 3) * (rG ^ 2 * d4_int) by ring]
  -- Step 10: Invoke `ceiling_lock_single_zero L_c` on `Eb`!
  have hcl_spec := (Classical.choose_spec (ceiling_lock_single_zero L_c hLc3)).2
  obtain ⟨p1, off, hp1_unit, hoff, hlock⟩ := hcl_spec T Eb sTilde hsT0 hsT_inf hEb_hom hEb_disk hEb_nd hceil_Eb
  have hoff' : ∀ j, off j + L_c ≤ N1 := hoff
  -- Step 11: Build `H_N1 : Fin 3 → Fin L_c → Fin N1`, establish boosted `IsLexFactor` and balance,
  -- and refute BOTH `p1 = (0, 1)` AND `p1 = (0, -1)` via `stage2_balanced_pole_refute`!
  let H_N1 : Fin 3 → Fin L_c → Fin N1 := fun j i => ⟨off j + i.1, by have := hoff' j; have := i.2; omega⟩
  have hHN1_mono : ∀ j, StrictMono (H_N1 j) := fun j a b hab => by simp only [H_N1, Fin.lt_def] at hab ⊢; omega
  let H_star : Fin 3 → Fin L_c → Fin N_G := fun j i => G_int j (H_N1 j i)
  have hHstar_mono : ∀ j, StrictMono (H_star j) := fun j => (hG_int_mono j).comp (hHN1_mono j)
  let Eb_H : (Fin 3 → Fin L_c) → Bool → ShapeEllipseU T := fun x b => Eb (fun j => H_N1 j (x j)) b
  have hEbH_hom : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (Eb_H x a).toSet ⊆ (Eb_H y b).toSet := fun x y a b => by
    dsimp only [Eb_H]; rw [← hEb_hom]
    exact and_congr_left' ⟨fun h j => (hHN1_mono j).monotone (h j), fun h j => (hHN1_mono j).le_iff_le.mp (h j)⟩
  have hEbH_disk : ∀ x, (Eb_H x true).toSet ⊆ unitDisk2DU T := fun x => hEb_disk _
  have hEbH_nd : ∀ x, (Eb_H x true).nearDisk sTilde := fun x => hEb_nd _
  -- Boosted `IsLexFactor` on `Eb_H` with factor `(Ch - 1) / 4`!
  have hbp_int := boost_poles_diff_and_lex (E := fun x b => e_top.northNorm (E_int x b))
    (fun x => by rw [← northNorm_self]; exact northNorm_subset_mono _ (htop_int_sub x true))
    hrG_pos hrG_inf h0_tiny_int h4_inf_int
  have hCh_H_ge : 10 ^ 12 * (1 + C0_b) ^ 2 ≤ (Ch - 1 - 1) / 4 := by
    have : stage2_Ch_req C0 ≤ Ch := hCh; unfold stage2_Ch_req at this; linarith
  have hCh_H_1000 : 1000 ≤ (Ch - 1 - 1) / 4 := by
    have : (1 : ℝ) ≤ (1 + C0_b) ^ 2 := one_le_pow₀ (by linarith [stage2_C0_boost_nonneg C0])
    linarith
  have hlex0_EbH : IsLexFactor T L_c (fun x => (Eb_H x true).supportFn (0, 1)) k4 1 ((Ch - 1 - 1) / 4) isGrow4 := by
    have hlex0_H := hlex0_G.restrict (by linarith) H_star hHstar_mono
    have hsf0 : ∀ x y : Fin 3 → Fin L_c,
        (E_G (fun j => H_star j (x j)) true).supportFn (0, 1) ≤ (E_G (fun j => H_star j (y j)) true).supportFn (0, 1) →
        (1 / 2 : T.carrier) * (rG⁻¹ ^ 2 / sqrtU T e_top.s22) *
          ((E_G (fun j => H_star j (y j)) true).supportFn (0, 1) - (E_G (fun j => H_star j (x j)) true).supportFn (0, 1)) ≤
          (Eb_H y true).supportFn (0, 1) - (Eb_H x true).supportFn (0, 1) ∧
        (Eb_H y true).supportFn (0, 1) - (Eb_H x true).supportFn (0, 1) ≤
          2 * (rG⁻¹ ^ 2 / sqrtU T e_top.s22) *
          ((E_G (fun j => H_star j (y j)) true).supportFn (0, 1) - (E_G (fun j => H_star j (x j)) true).supportFn (0, 1)) := fun x y hle => by
      have hndiff : (e_top.northNorm (E_int (fun j => H_N1 j (y j)) true)).supportFn (0, 1) -
          (e_top.northNorm (E_int (fun j => H_N1 j (x j)) true)).supportFn (0, 1) =
          (1 / sqrtU T e_top.s22) * ((E_G (fun j => H_star j (y j)) true).supportFn (0, 1) -
            (E_G (fun j => H_star j (x j)) true).supportFn (0, 1)) := by
        have h1 := (h1m_n_eq (E_G (fun j => H_star j (x j)) true)).1
        have h2 := (h1m_n_eq (E_G (fun j => H_star j (y j)) true)).1
        dsimp only [E_int, H_star]; linarith
      have hnle : (e_top.northNorm (E_int (fun j => H_N1 j (x j)) true)).supportFn (0, 1) ≤
          (e_top.northNorm (E_int (fun j => H_N1 j (y j)) true)).supportFn (0, 1) := by
        have : 0 ≤ (1 / sqrtU T e_top.s22) * ((E_G (fun j => H_star j (y j)) true).supportFn (0, 1) -
            (E_G (fun j => H_star j (x j)) true).supportFn (0, 1)) :=
          mul_nonneg (one_div_pos.mpr he_top_s22_pos).le (sub_nonneg.mpr hle)
        linarith only [hndiff, this]
      have hbp := hbp_int.1 (fun j => H_N1 j (x j)) (fun j => H_N1 j (y j)) hnle
      dsimp only [Eb_H, Eb]; rw [hndiff] at hbp
      have halg : ∀ a : T.carrier, a * rG⁻¹ ^ 2 * ((1 / sqrtU T e_top.s22) *
          ((E_G (fun j => H_star j (y j)) true).supportFn (0, 1) - (E_G (fun j => H_star j (x j)) true).supportFn (0, 1))) =
          a * (rG⁻¹ ^ 2 / sqrtU T e_top.s22) *
          ((E_G (fun j => H_star j (y j)) true).supportFn (0, 1) - (E_G (fun j => H_star j (x j)) true).supportFn (0, 1)) := fun a => by ring
      rw [halg (1 / 2), halg 2] at hbp; exact hbp
    exact isLexFactor_of_equiv_diffs (by linarith) hlex0_H
      (sc := rG⁻¹ ^ 2 / sqrtU T e_top.s22) (div_pos (pow_pos (inv_pos.mpr hrG_pos) 2) he_top_s22_pos)
      hsf0
  have hlex4_EbH : IsLexFactor T L_c (fun x => (Eb_H x true).supportFn (0, -1)) k4 1 ((Ch - 1 - 1) / 4) isGrow4 := by
    have hlex4_H := hlex4_G.restrict (by linarith) H_star hHstar_mono
    have hsf4 : ∀ x y : Fin 3 → Fin L_c,
        (E_G (fun j => H_star j (x j)) true).supportFn (0, -1) ≤ (E_G (fun j => H_star j (y j)) true).supportFn (0, -1) →
        (1 / 2 : T.carrier) * (rG ^ 2 / sqrtU T e_top.s22) *
          ((E_G (fun j => H_star j (y j)) true).supportFn (0, -1) - (E_G (fun j => H_star j (x j)) true).supportFn (0, -1)) ≤
          (Eb_H y true).supportFn (0, -1) - (Eb_H x true).supportFn (0, -1) ∧
        (Eb_H y true).supportFn (0, -1) - (Eb_H x true).supportFn (0, -1) ≤
          2 * (rG ^ 2 / sqrtU T e_top.s22) *
          ((E_G (fun j => H_star j (y j)) true).supportFn (0, -1) - (E_G (fun j => H_star j (x j)) true).supportFn (0, -1)) := fun x y hle => by
      have hndiff : (e_top.northNorm (E_int (fun j => H_N1 j (y j)) true)).supportFn (0, -1) -
          (e_top.northNorm (E_int (fun j => H_N1 j (x j)) true)).supportFn (0, -1) =
          (1 / sqrtU T e_top.s22) * ((E_G (fun j => H_star j (y j)) true).supportFn (0, -1) -
            (E_G (fun j => H_star j (x j)) true).supportFn (0, -1)) := by
        have h1 := (h1m_n_eq (E_G (fun j => H_star j (x j)) true)).2
        have h2 := (h1m_n_eq (E_G (fun j => H_star j (y j)) true)).2
        dsimp only [E_int, H_star]; linarith
      have hnle : (e_top.northNorm (E_int (fun j => H_N1 j (x j)) true)).supportFn (0, -1) ≤
          (e_top.northNorm (E_int (fun j => H_N1 j (y j)) true)).supportFn (0, -1) := by
        have : 0 ≤ (1 / sqrtU T e_top.s22) * ((E_G (fun j => H_star j (y j)) true).supportFn (0, -1) -
            (E_G (fun j => H_star j (x j)) true).supportFn (0, -1)) :=
          mul_nonneg (one_div_pos.mpr he_top_s22_pos).le (sub_nonneg.mpr hle)
        linarith only [hndiff, this]
      have hbp := hbp_int.2 (fun j => H_N1 j (x j)) (fun j => H_N1 j (y j)) hnle
      dsimp only [Eb_H, Eb]; rw [hndiff] at hbp
      have halg : ∀ a : T.carrier, a * rG ^ 2 * ((1 / sqrtU T e_top.s22) *
          ((E_G (fun j => H_star j (y j)) true).supportFn (0, -1) - (E_G (fun j => H_star j (x j)) true).supportFn (0, -1))) =
          a * (rG ^ 2 / sqrtU T e_top.s22) *
          ((E_G (fun j => H_star j (y j)) true).supportFn (0, -1) - (E_G (fun j => H_star j (x j)) true).supportFn (0, -1)) := fun a => by ring
      rw [halg (1 / 2), halg 2] at hbp; exact hbp
    exact isLexFactor_of_equiv_diffs (by linarith) hlex4_H
      (sc := rG ^ 2 / sqrtU T e_top.s22) (div_pos (pow_pos hrG_pos 2) he_top_s22_pos)
      hsf4
  -- Boosted box balance on `Eb_H`: BOTH `M2Box ≤ C0_b * (A0Box + √(a4Box * A0Box))` AND `A0Box ≤ 384 K4³ a4Box`!
  have hEbH_bal_both : ∀ (B : Fin 3 → Fin m1 → Fin L_c), (∀ j, StrictMono (B j)) →
      M2Box (by omega : 1 ≤ m1) Eb_H B ≤
        ofReal T C0_b * (A0Box (by omega : 1 ≤ m1) Eb_H B +
          sqrtU T (a4Box (by omega : 1 ≤ m1) Eb_H B * A0Box (by omega : 1 ≤ m1) Eb_H B)) ∧
      M2Box (by omega : 1 ≤ m1) Eb_H B ≤
        ofReal T C0_b * (a4Box (by omega : 1 ≤ m1) Eb_H B +
          sqrtU T (A0Box (by omega : 1 ≤ m1) Eb_H B * a4Box (by omega : 1 ≤ m1) Eb_H B)) := by
    intro B hB
    let B_N1 : Fin 3 → Fin m1 → Fin N1 := fun j i => H_N1 j (B j i)
    have hBN1 : ∀ j, StrictMono (B_N1 j) := fun j => (hHN1_mono j).comp (hB j)
    let B_G : Fin 3 → Fin m1 → Fin N_G := fun j i => G_int j (B_N1 j i)
    have hBG : ∀ j, StrictMono (B_G j) := fun j => (hG_int_mono j).comp (hBN1 j)
    have hbe := boost_box_dualCoeff_equiv (by omega : 1 ≤ m1) hEint_mono e_top (fun x => htop_int_sub x true)
      hrG_pos hrG_inf h0_tiny_int h4_inf_int B_N1 hBN1
    dsimp only at hbe
    have hbal_G := hEG_bal B_G hBG
    -- Relate `M2Box Eb_H B`, `A0Box Eb_H B`, `a4Box Eb_H B` to `E_G B_G`
    have hA0_nn_G : 0 ≤ A0Box (by omega) E_G B_G := A0Box_nonneg (by omega) hEG_mono B_G hBG
    have ha4_nn_G : 0 ≤ a4Box (by omega) E_G B_G := a4Box_nonneg (by omega) hEG_mono B_G hBG
    have hA0_nn_b : 0 ≤ A0Box (by omega) Eb_H B := A0Box_nonneg (by omega) (fun x y h => (hEbH_hom x y true true).mp ⟨h, Or.inr rfl⟩) B hB
    have ha4_nn_b : 0 ≤ a4Box (by omega) Eb_H B := a4Box_nonneg (by omega) (fun x y h => (hEbH_hom x y true true).mp ⟨h, Or.inr rfl⟩) B hB
    have hA0_G_le : A0Box (by omega) E_G B_G ≤ 8 * rG ^ 2 * A0Box (by omega) Eb_H B := by
      have hm := mul_le_mul_of_nonneg_left hbe.1 (show 0 ≤ 8 * rG ^ 2 by positivity)
      have hsimp : 8 * rG ^ 2 * ((1 / 8 : T.carrier) * rG⁻¹ ^ 2 * A0Box (by omega) E_G B_G) = A0Box (by omega) E_G B_G := by
        field_simp [hrG_pos.ne']
      exact le_trans hsimp.symm.le hm
    have hsqrt_le : sqrtU T (a4Box (by omega) E_G B_G * A0Box (by omega) E_G B_G) ≤
        4 * sqrtU T (a4Box (by omega) Eb_H B * A0Box (by omega) Eb_H B) := by
      have hprod := mul_le_mul hbe.2.2.2.2.1 hbe.1
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg rG⁻¹)) hA0_nn_G) ha4_nn_b
      change (1 / 2 : T.carrier) * rG ^ 2 * a4Box (by omega) E_G B_G *
          ((1 / 8 : T.carrier) * rG⁻¹ ^ 2 * A0Box (by omega) E_G B_G) ≤
          a4Box (by omega) Eb_H B * A0Box (by omega) Eb_H B at hprod
      have hsimp : (1 / 2 : T.carrier) * rG ^ 2 * a4Box (by omega) E_G B_G *
          ((1 / 8 : T.carrier) * rG⁻¹ ^ 2 * A0Box (by omega) E_G B_G) =
          (1 / 16 : T.carrier) * (a4Box (by omega) E_G B_G * A0Box (by omega) E_G B_G) := by
        field_simp [hrG_pos.ne']; ring
      rw [hsimp] at hprod
      have hsq1 := sqrtU_sq T (mul_nonneg ha4_nn_G hA0_nn_G)
      have hsq2 := sqrtU_sq T (mul_nonneg ha4_nn_b hA0_nn_b)
      have hr : (4 * sqrtU T (a4Box (by omega) Eb_H B * A0Box (by omega) Eb_H B)) ^ 2 =
          16 * (a4Box (by omega) Eb_H B * A0Box (by omega) Eb_H B) := by rw [mul_pow, hsq2]; ring
      nlinarith only [hprod, hsq1, hr, sqrtU_nonneg T (a4Box (by omega) E_G B_G * A0Box (by omega) E_G B_G),
        sqrtU_nonneg T (a4Box (by omega) Eb_H B * A0Box (by omega) Eb_H B)]
    have hM2_16C0 : M2Box (by omega) Eb_H B ≤
        16 * ofReal T (C0 : ℝ) * (A0Box (by omega) Eb_H B +
          sqrtU T (a4Box (by omega) Eb_H B * A0Box (by omega) Eb_H B)) := by
      have hr2_le1 : rG ^ 2 ≤ 1 := by nlinarith only [hrG_pos, hrG_lt1]
      have hA0_le8 : A0Box (by omega) E_G B_G ≤ 8 * A0Box (by omega) Eb_H B := by
        nlinarith only [hA0_G_le, hr2_le1, hA0_nn_b]
      have hC0_nn : (0 : T.carrier) ≤ ofReal T (C0 : ℝ) := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (Nat.cast_nonneg C0)
      have h1 := le_trans hbe.2.2.2.1 (mul_le_mul_of_nonneg_left hbal_G zero_le_two)
      have h2 := mul_le_mul_of_nonneg_left (show A0Box (by omega) E_G B_G + sqrtU T (a4Box (by omega) E_G B_G * A0Box (by omega) E_G B_G) ≤
        8 * (A0Box (by omega) Eb_H B + sqrtU T (a4Box (by omega) Eb_H B * A0Box (by omega) Eb_H B)) by
        linarith only [hA0_le8, hsqrt_le, hA0_nn_b, sqrtU_nonneg T (a4Box (by omega) Eb_H B * A0Box (by omega) Eb_H B)]) (show 0 ≤ 2 * ofReal T (C0 : ℝ) by positivity)
      calc M2Box (by omega) Eb_H B
          ≤ 2 * (ofReal T (C0 : ℝ) * (A0Box (by omega) E_G B_G + sqrtU T (a4Box (by omega) E_G B_G * A0Box (by omega) E_G B_G))) := h1
        _ = 2 * ofReal T (C0 : ℝ) * (A0Box (by omega) E_G B_G + sqrtU T (a4Box (by omega) E_G B_G * A0Box (by omega) E_G B_G)) := by ring
        _ ≤ 2 * ofReal T (C0 : ℝ) * (8 * (A0Box (by omega) Eb_H B + sqrtU T (a4Box (by omega) Eb_H B * A0Box (by omega) Eb_H B))) := h2
        _ = 16 * ofReal T (C0 : ℝ) * (A0Box (by omega) Eb_H B + sqrtU T (a4Box (by omega) Eb_H B * A0Box (by omega) Eb_H B)) := by ring
    -- Also prove `A0Box Eb_H B ≤ 96 * K4³ * a4Box Eb_H B`!
    have hA0_le_a4 : A0Box (by omega) Eb_H B ≤ ofReal T (96 * K4 ^ 3) * a4Box (by omega) Eb_H B := by
      have hsp := (box_A0_a4_le_of_span (by omega : 1 ≤ m1) hBG hEG_mono hEG_disk hsB0 hsB_inf hEG_nd).1
      set bot_B : Fin 3 → Fin N_G := fun j => B_G j ⟨0, by omega⟩
      set top_B : Fin 3 → Fin N_G := fun j => B_G j ⟨m1 - 1, by omega⟩
      have hbot_in : ∀ i, 1 ≤ (bot_B i).1 ∧ (bot_B i).1 + 1 < N_G := fun i => by
        dsimp only [bot_B, B_G, G_int, B_N1, H_N1]; have := hoff' i; have := (B i ⟨0, by omega⟩).2; omega
      have htop_in : ∀ i, 1 ≤ (top_B i).1 ∧ (top_B i).1 + 1 < N_G := fun i => by
        dsimp only [top_B, B_G, G_int, B_N1, H_N1]; have := hoff' i; have := (B i ⟨m1 - 1, by omega⟩).2; omega
      have hrat := (hR4_edge bot_B top_B
        (fun j => (hBG j).monotone (by simp [Fin.le_def]))
        (hBG k4 (by simp only [Fin.lt_def]; omega)) hbot_in htop_in).2.2.2
      have hsub_bt : (E_G bot_B true).toSet ⊆ (E_G top_B true).toSet :=
        hEG_mono _ _ fun j => (hBG j).monotone (by simp [Fin.le_def])
      have hbr := northNorm_dualCoeffs_bridge _ _ sB hsB0 hsB_small hsub_bt (hEG_disk _) (hEG_nd _) (hEG_nd _)
      have hd4_bt_nn : 0 ≤ (E_G top_B true).supportFn (0, -1) - (E_G bot_B true).supportFn (0, -1) :=
        sub_nonneg.mpr ((subset_iff_supportFn_le T _ _).mp hsub_bt (0, -1))
      have hd4_le_2a4 : (E_G top_B true).supportFn (0, -1) - (E_G bot_B true).supportFn (0, -1) ≤
          2 * a4Box (by omega) E_G B_G := by
        have h1 : (E_G top_B true).supportFn (0, -1) - (E_G bot_B true).supportFn (0, -1) ≤
            2 * ((E_G top_B true).northNorm (E_G bot_B true)).dualCoeff4 := by
          rw [a4Edge_eq_supportFn] at hbr; nlinarith only [hbr.2.2.2.2.1, hd4_bt_nn, hsB0, hsB_small]
        have h2 : ((E_G top_B true).northNorm (E_G bot_B true)).dualCoeff4 ≤ a4Box (by omega) E_G B_G :=
          le_a4Box (by omega : 1 ≤ m1) E_G B_G (fun _ => ⟨0, by omega⟩)
        linarith only [h1, h2]
      have hK4_posT : (0 : T.carrier) < ofReal T K4 := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by linarith)
      have hA0_G_bound : A0Box (by omega) E_G B_G ≤ 24 * ofReal T K4 ^ 3 * rG ^ 4 * a4Box (by omega) E_G B_G := by
        have h1 := le_trans hsp (mul_le_mul_of_nonneg_left hrat (by norm_num : (0 : T.carrier) ≤ 21 / 10))
        have h2 := mul_le_mul_of_nonneg_left hd4_le_2a4 (mul_nonneg (by norm_num : (0 : T.carrier) ≤ 21 / 10) (mul_nonneg (mul_nonneg (by norm_num : (0 : T.carrier) ≤ 4) (pow_nonneg hK4_posT.le 3)) hR4_pos.le))
        rw [← hrG4] at h1 h2
        have h3 : (21 / 10 : T.carrier) * (4 * ofReal T K4 ^ 3 * rG ^ 4) * (2 * a4Box (by omega) E_G B_G) ≤
            24 * ofReal T K4 ^ 3 * rG ^ 4 * a4Box (by omega) E_G B_G := by
          have : 0 ≤ ofReal T K4 ^ 3 * rG ^ 4 * a4Box (by omega) E_G B_G := by positivity
          linarith
        linarith only [h1, h2, h3,
          show (21 / 10 : T.carrier) * (4 * ofReal T K4 ^ 3 * rG ^ 4 * ((E_G top_B true).supportFn (0, -1) - (E_G bot_B true).supportFn (0, -1))) =
            (21 / 10 : T.carrier) * (4 * ofReal T K4 ^ 3 * rG ^ 4) * ((E_G top_B true).supportFn (0, -1) - (E_G bot_B true).supportFn (0, -1)) by ring]
      have h1 := le_trans hbe.2.1 (mul_le_mul_of_nonneg_left hA0_G_bound (show 0 ≤ 2 * rG⁻¹ ^ 2 by positivity))
      have h2 := mul_le_mul_of_nonneg_left hbe.2.2.2.2.1 (show 0 ≤ 96 * ofReal T K4 ^ 3 by positivity)
      have hsimp1 : 2 * rG⁻¹ ^ 2 * (24 * ofReal T K4 ^ 3 * rG ^ 4 * a4Box (by omega) E_G B_G) =
          48 * ofReal T K4 ^ 3 * rG ^ 2 * a4Box (by omega) E_G B_G := by field_simp [hrG_pos.ne']; ring
      have hsimp2 : 96 * ofReal T K4 ^ 3 * ((1 / 2 : T.carrier) * rG ^ 2 * a4Box (by omega) E_G B_G) =
          48 * ofReal T K4 ^ 3 * rG ^ 2 * a4Box (by omega) E_G B_G := by ring
      have hcast : ofReal T (96 * K4 ^ 3) = 96 * ofReal T K4 ^ 3 := by rw [map_mul, map_pow, map_ofNat]
      rw [hcast]
      calc A0Box (by omega) Eb_H B
          ≤ 2 * rG⁻¹ ^ 2 * (24 * ofReal T K4 ^ 3 * rG ^ 4 * a4Box (by omega) E_G B_G) := h1
        _ = 48 * ofReal T K4 ^ 3 * rG ^ 2 * a4Box (by omega) E_G B_G := hsimp1
        _ = 96 * ofReal T K4 ^ 3 * ((1 / 2 : T.carrier) * rG ^ 2 * a4Box (by omega) E_G B_G) := hsimp2.symm
        _ ≤ 96 * ofReal T K4 ^ 3 * a4Box (by omega) Eb_H B := h2
    have h16_le : 16 * ofReal T (C0 : ℝ) ≤ ofReal T C0_b := by
      rw [← map_ofNat (ofReal T) 16, ← map_mul]
      exact (ofReal_le_iff T).mpr (by
        unfold C0_b stage2_C0_boost
        have hK : (1 : ℝ) ≤ K4 ^ 3 := one_le_pow₀ (by linarith)
        nlinarith)
    constructor
    · exact le_trans hM2_16C0 (mul_le_mul_of_nonneg_right h16_le (add_nonneg hA0_nn_b (sqrtU_nonneg _ _)))
    · have hC0_nn : (0 : T.carrier) ≤ ofReal T (C0 : ℝ) := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (Nat.cast_nonneg C0)
      have hmul := mul_le_mul_of_nonneg_left (show A0Box (by omega) Eb_H B + sqrtU T (a4Box (by omega) Eb_H B * A0Box (by omega) Eb_H B) ≤
          ofReal T (96 * K4 ^ 3) * (a4Box (by omega) Eb_H B + sqrtU T (A0Box (by omega) Eb_H B * a4Box (by omega) Eb_H B)) by
        have hge1 : (1 : T.carrier) ≤ ofReal T (96 * K4 ^ 3) := by
          have := (ofReal_le_iff T).mpr (show (1 : ℝ) ≤ 96 * K4 ^ 3 by have : (1 : ℝ) ≤ K4 ^ 3 := one_le_pow₀ (by linarith); nlinarith)
          rwa [map_one] at this
        have hcomm : a4Box (by omega) Eb_H B * A0Box (by omega) Eb_H B = A0Box (by omega) Eb_H B * a4Box (by omega) Eb_H B := mul_comm _ _
        rw [hcomm]
        have hsq := mul_le_mul_of_nonneg_right hge1 (sqrtU_nonneg T (A0Box (by omega) Eb_H B * a4Box (by omega) Eb_H B))
        linarith only [hA0_le_a4, hsq]) (show 0 ≤ 16 * ofReal T (C0 : ℝ) by positivity)
      have hcoef : 16 * ofReal T (C0 : ℝ) * ofReal T (96 * K4 ^ 3) ≤ ofReal T C0_b := by
        rw [← map_ofNat (ofReal T) 16, ← map_mul, ← map_mul]
        exact (ofReal_le_iff T).mpr (by unfold C0_b stage2_C0_boost; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ K4) 3])
      have hfin := mul_le_mul_of_nonneg_right hcoef (add_nonneg ha4_nn_b (sqrtU_nonneg T (A0Box (by omega) Eb_H B * a4Box (by omega) Eb_H B)))
      linarith only [hM2_16C0, hmul, hfin,
        show 16 * ofReal T (C0 : ℝ) * (ofReal T (96 * K4 ^ 3) * (a4Box (by omega) Eb_H B + sqrtU T (A0Box (by omega) Eb_H B * a4Box (by omega) Eb_H B))) =
          16 * ofReal T (C0 : ℝ) * ofReal T (96 * K4 ^ 3) * (a4Box (by omega) Eb_H B + sqrtU T (A0Box (by omega) Eb_H B * a4Box (by omega) Eb_H B)) by ring]
  -- Helper: boosted ratio bounds on ALL interior edges `p ≤ q` of `Eb_H` (`p k4 < q k4`)!
  have hEbH_ratio : ∀ (p q : Fin 3 → Fin L_c), p ≤ q → (p k4).1 < (q k4).1 →
      (1 / (16 * ofReal T K4 ^ 3)) * ((Eb_H q true).supportFn (0, -1) - (Eb_H p true).supportFn (0, -1)) ≤
        (Eb_H q true).supportFn (0, 1) - (Eb_H p true).supportFn (0, 1) ∧
      (1 / (16 * ofReal T K4 ^ 3)) * ((Eb_H q true).supportFn (0, 1) - (Eb_H p true).supportFn (0, 1)) ≤
        (Eb_H q true).supportFn (0, -1) - (Eb_H p true).supportFn (0, -1) := by
    intro p q hpq hlt
    set pG : Fin 3 → Fin N_G := fun j => H_star j (p j)
    set qG : Fin 3 → Fin N_G := fun j => H_star j (q j)
    have hpG_in : ∀ i, 1 ≤ (pG i).1 ∧ (pG i).1 + 1 < N_G := fun i => by
      dsimp only [pG, H_star, G_int, H_N1]; have := hoff' i; have := (p i).2; omega
    have hqG_in : ∀ i, 1 ≤ (qG i).1 ∧ (qG i).1 + 1 < N_G := fun i => by
      dsimp only [qG, H_star, G_int, H_N1]; have := hoff' i; have := (q i).2; omega
    obtain ⟨hd0p, hd4p, hlo, hhi⟩ := hR4_edge pG qG
      (fun j => (hHstar_mono j).monotone (hpq j)) (hHstar_mono k4 hlt) hpG_in hqG_in
    set d0 := (E_G qG true).supportFn (0, 1) - (E_G pG true).supportFn (0, 1)
    set d4 := (E_G qG true).supportFn (0, -1) - (E_G pG true).supportFn (0, -1)
    have hnd0 : (e_top.northNorm (E_G qG true)).supportFn (0, 1) - (e_top.northNorm (E_G pG true)).supportFn (0, 1) =
        (1 / sqrtU T e_top.s22) * d0 := by
      have h1 := (h1m_n_eq (E_G pG true)).1; have h2 := (h1m_n_eq (E_G qG true)).1; dsimp only [d0]; linarith
    have hnd4 : (e_top.northNorm (E_G qG true)).supportFn (0, -1) - (e_top.northNorm (E_G pG true)).supportFn (0, -1) =
        (1 / sqrtU T e_top.s22) * d4 := by
      have h1 := (h1m_n_eq (E_G pG true)).2; have h2 := (h1m_n_eq (E_G qG true)).2; dsimp only [d4]; linarith
    have hb0 := hbp_int.1 (fun j => H_N1 j (p j)) (fun j => H_N1 j (q j)) (by
      have : 0 ≤ (1 / sqrtU T e_top.s22) * d0 := mul_nonneg (one_div_pos.mpr he_top_s22_pos).le hd0p.le
      dsimp only [E_int]; linarith only [hnd0, this])
    have hb4 := hbp_int.2 (fun j => H_N1 j (p j)) (fun j => H_N1 j (q j)) (by
      have : 0 ≤ (1 / sqrtU T e_top.s22) * d4 := mul_nonneg (one_div_pos.mpr he_top_s22_pos).le hd4p.le
      dsimp only [E_int]; linarith only [hnd4, this])
    dsimp only [Eb_H, Eb, E_int] at hb0 hb4 ⊢
    rw [hnd0] at hb0; rw [hnd4] at hb4
    have hK4_posT : (0 : T.carrier) < ofReal T K4 := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by linarith)
    rw [← hrG4] at hlo hhi
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hb4.2 (show 0 ≤ 1 / (16 * ofReal T K4 ^ 3) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hlo (show 0 ≤ (1 / 2 : T.carrier) * rG⁻¹ ^ 2 * (1 / sqrtU T e_top.s22) by positivity)
      have hsimp1 : (1 / (16 * ofReal T K4 ^ 3)) * (2 * rG ^ 2 * (1 / sqrtU T e_top.s22 * d4)) =
          (1 / 2 : T.carrier) * rG⁻¹ ^ 2 * (1 / sqrtU T e_top.s22) * (1 / (4 * ofReal T K4 ^ 3) * rG ^ 4 * d4) := by
        field_simp [hrG_pos.ne', he_top_s22_pos.ne', hK4_posT.ne']; ring
      have hsimp2 : (1 / 2 : T.carrier) * rG⁻¹ ^ 2 * (1 / sqrtU T e_top.s22) * d0 =
          (1 / 2 : T.carrier) * rG⁻¹ ^ 2 * (1 / sqrtU T e_top.s22 * d0) := by ring
      linarith only [h1, h2, hb0.1, hsimp1, hsimp2]
    · have h1 := mul_le_mul_of_nonneg_left hb0.2 (show 0 ≤ 1 / (16 * ofReal T K4 ^ 3) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hhi (show 0 ≤ (1 / (16 * ofReal T K4 ^ 3)) * (2 * rG⁻¹ ^ 2 * (1 / sqrtU T e_top.s22)) by positivity)
      have hsimp1 : (1 / (16 * ofReal T K4 ^ 3)) * (2 * rG⁻¹ ^ 2 * (1 / sqrtU T e_top.s22 * d0)) =
          (1 / (16 * ofReal T K4 ^ 3)) * (2 * rG⁻¹ ^ 2 * (1 / sqrtU T e_top.s22)) * d0 := by ring
      have hsimp2 : (1 / (16 * ofReal T K4 ^ 3)) * (2 * rG⁻¹ ^ 2 * (1 / sqrtU T e_top.s22)) * (4 * ofReal T K4 ^ 3 * rG ^ 4 * d4) =
          (1 / 2 : T.carrier) * rG ^ 2 * (1 / sqrtU T e_top.s22 * d4) := by
        field_simp [hrG_pos.ne', he_top_s22_pos.ne', hK4_posT.ne']; ring
      linarith only [h1, h2, hb4.1, hsimp1, hsimp2]
  -- Refute `p1 = (0, 1)` via `stage2_balanced_pole_refute` on `Eb_H`!
  have hp1_neN : p1 ≠ (0, 1) := by
    intro hp1_eq
    exact stage2_balanced_pole_refute (by omega : 4 ≤ m1) hLc_2m1
      hEbH_hom hEbH_disk hsT0 hsT_inf hEbH_nd (stage2_C0_boost_nonneg C0)
      (fun B hB => (hEbH_bal_both B hB).1) hCh_H_ge hlex0_EbH hlex4_EbH
      (fun y z u hu hsep => by
        obtain ⟨hu1, hu2⟩ := hlock (fun j => H_N1 j (y j)) (fun j => H_N1 j (z j))
          (fun j => by dsimp only [H_N1]; have := (y j).2; omega)
          (fun j => by dsimp only [H_N1]; omega) u hu hsep
        rw [hp1_eq] at hu1 hu2
        rw [map_zero, sub_zero] at hu1
        rw [map_one] at hu2
        have h1pu2 : (1 : T.carrier) ≤ 1 + u.2 := by
          have h := (isInfinitesimal_iff_lt.mp hu2) 1 one_pos; rw [map_one] at h; linarith [(abs_le.mp h.le).1]
        have hw_inf : IsInfinitesimal (u.1 / (1 + u.2)) := by
          rw [div_eq_mul_inv]
          refine IsInfinitesimal.mul_finite hu1 ⟨1, ?_⟩
          rw [abs_of_pos (inv_pos.mpr (by linarith)), map_one, inv_le_one₀ (by linarith)]; exact h1pu2
        refine ⟨by linarith, hw_inf, fun p q hpq hlt _ => ?_⟩
        have hw4_inf : IsInfinitesimal ((u.1 / (1 + u.2)) ^ 4) := by
          have hw2 : IsInfinitesimal ((u.1 / (1 + u.2)) ^ 2) := by
            rw [sq]; exact IsInfinitesimal.mul_finite hw_inf hw_inf.isFinite
          rw [show (u.1 / (1 + u.2)) ^ 4 = (u.1 / (1 + u.2)) ^ 2 * (u.1 / (1 + u.2)) ^ 2 by ring]
          exact IsInfinitesimal.mul_finite hw2 hw2.isFinite
        set c_thr : ℝ := 1 / (16 * 10 ^ 12 * (1 + C0_b) ^ 2 * K4 ^ 3)
        have hc_pos : 0 < c_thr := by have := stage2_C0_boost_nonneg C0; positivity
        have hw4_lt := (isInfinitesimal_iff_lt.mp hw4_inf) c_thr hc_pos
        rw [abs_of_nonneg (show 0 ≤ (u.1 / (1 + u.2)) ^ 4 by positivity)] at hw4_lt
        have hrat := (hEbH_ratio p q hpq hlt).1
        have hd4_nn : 0 ≤ (Eb_H q true).supportFn (0, -1) - (Eb_H p true).supportFn (0, -1) :=
          sub_nonneg.mpr ((subset_iff_supportFn_le T _ _).mp ((hEbH_hom p q true true).mp ⟨hpq, Or.inr rfl⟩) (0, -1))
        have hc_eq : ofReal T c_thr = (1 / (10 ^ 12 * (1 + ofReal T C0_b) ^ 2)) * (1 / (16 * ofReal T K4 ^ 3)) := by
          dsimp only [c_thr]
          simp only [map_div₀, map_one, map_mul, map_pow, map_add, map_ofNat]
          have h1 : (0 : T.carrier) < 1 + ofReal T C0_b := by
            have : (0 : T.carrier) ≤ ofReal T C0_b := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (stage2_C0_boost_nonneg C0)
            linarith
          have h2 : (0 : T.carrier) < ofReal T K4 := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by linarith)
          field_simp [h1.ne', h2.ne']
        rw [hc_eq] at hw4_lt
        have h1 := mul_le_mul_of_nonneg_right hw4_lt.le hd4_nn
        have h2 := mul_le_mul_of_nonneg_left hrat (show (0 : T.carrier) ≤ 1 / (10 ^ 12 * (1 + ofReal T C0_b) ^ 2) by
          have : (0 : T.carrier) ≤ ofReal T C0_b := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (stage2_C0_boost_nonneg C0)
          positivity)
        change (u.1 / (1 + u.2)) ^ 4 * ((Eb_H q true).supportFn (0, -1) - (Eb_H p true).supportFn (0, -1)) ≤
          1 / (10 ^ 12 * (1 + ofReal T C0_b) ^ 2) * ((Eb_H q true).supportFn (0, 1) - (Eb_H p true).supportFn (0, 1))
        linarith only [h1, h2,
          show (1 / (10 ^ 12 * (1 + ofReal T C0_b) ^ 2) : T.carrier) * (1 / (16 * ofReal T K4 ^ 3)) *
            ((Eb_H q true).supportFn (0, -1) - (Eb_H p true).supportFn (0, -1)) =
            (1 / (10 ^ 12 * (1 + ofReal T C0_b) ^ 2) : T.carrier) * ((1 / (16 * ofReal T K4 ^ 3)) *
            ((Eb_H q true).supportFn (0, -1) - (Eb_H p true).supportFn (0, -1))) by ring])
  -- Refute `p1 = (0, -1)` via `stage2_balanced_pole_refute` on `R_π(Eb_H)`!
  have hp1_neS : p1 ≠ (0, -1) := by
    intro hp1_eq
    let Eb_pi : (Fin 3 → Fin L_c) → Bool → ShapeEllipseU T := fun x b => (Eb_H x b).rotate (piU T)
    have hcos_pi : cosU T (piU T) = -1 := by simpa [cosU, piU, Real.cos_pi, map_neg, map_one] using lift1_ofReal Real.cos T Real.pi
    have hsin_pi : sinU T (piU T) = 0 := by simpa [sinU, piU, Real.sin_pi, map_zero] using lift1_ofReal Real.sin T Real.pi
    have hsf_pi : ∀ (e : ShapeEllipseU T) (u : T.carrier × T.carrier),
        (e.rotate (piU T)).supportFn u = e.supportFn (-u.1, -u.2) := fun e u => by
      dsimp only [rotate]; rw [e.affineMap_supportFn, hcos_pi, hsin_pi]
      simp only [zero_mul, add_zero, zero_add, mul_zero, neg_zero]
      congr 1; ext <;> ring
    have hpi_hom : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (Eb_pi x a).toSet ⊆ (Eb_pi y b).toSet := fun x y a b => by
      dsimp only [Eb_pi]; rw [rotate_subset_iff, ← hEbH_hom]
    have hpi_disk : ∀ x, (Eb_pi x true).toSet ⊆ unitDisk2DU T := fun x => by
      dsimp only [Eb_pi]
      have hru : ((unitDisk T).rotate (piU T)).toSet = unitDisk2DU T := by
        simpa [rotNP, neg_neg] using rotNP_unitDisk (T := T) (-piU T)
      rw [← hru]; exact (rotate_subset_iff _ _ _).mpr (by rw [unitDisk_toSet]; exact hEbH_disk x)
    have hpi_nd : ∀ x, (Eb_pi x true).nearDisk sTilde := fun x α => by
      dsimp only [Eb_pi]; rw [rotate_supportTheta]; exact hEbH_nd x _
    have hpi_bal : ∀ (B : Fin 3 → Fin m1 → Fin L_c), (∀ j, StrictMono (B j)) →
        M2Box (by omega : 1 ≤ m1) Eb_pi B ≤
          ofReal T C0_b * (A0Box (by omega : 1 ≤ m1) Eb_pi B +
            sqrtU T (a4Box (by omega : 1 ≤ m1) Eb_pi B * A0Box (by omega : 1 ≤ m1) Eb_pi B)) := fun B hB => by
      have hA0_eq : A0Box (by omega) Eb_pi B = a4Box (by omega) Eb_H B := by
        apply le_antisymm <;> refine Finset.sup'_le _ _ fun z _ => ?_
        · have h := rotate_pi_northNorm_and_coeffs (Eb_H (fun j => B j ⟨m1 - 1, by omega⟩) true) (Eb_H (fun j => B j (z j)) true)
          have h2 := rotate_pi_northNorm_and_coeffs (Eb_H (fun j => B j ⟨m1 - 1, by omega⟩) true)
            ((Eb_H (fun j => B j ⟨m1 - 1, by omega⟩) true).northNorm (Eb_H (fun j => B j (z j)) true))
          dsimp only [boxNorthNorm, Eb_pi]
          rw [h.1, h2.2.1]; exact le_a4Box (by omega) Eb_H B z
        · have h := rotate_pi_northNorm_and_coeffs (Eb_H (fun j => B j ⟨m1 - 1, by omega⟩) true) (Eb_H (fun j => B j (z j)) true)
          have h2 := rotate_pi_northNorm_and_coeffs (Eb_H (fun j => B j ⟨m1 - 1, by omega⟩) true)
            ((Eb_H (fun j => B j ⟨m1 - 1, by omega⟩) true).northNorm (Eb_H (fun j => B j (z j)) true))
          have h1 := le_A0Box (by omega) Eb_pi B z
          dsimp only [boxNorthNorm, Eb_pi] at h1
          rw [h.1, h2.2.1] at h1; exact h1
      have ha4_eq : a4Box (by omega) Eb_pi B = A0Box (by omega) Eb_H B := by
        apply le_antisymm <;> refine Finset.sup'_le _ _ fun z _ => ?_
        · have h := rotate_pi_northNorm_and_coeffs (Eb_H (fun j => B j ⟨m1 - 1, by omega⟩) true) (Eb_H (fun j => B j (z j)) true)
          have h2 := rotate_pi_northNorm_and_coeffs (Eb_H (fun j => B j ⟨m1 - 1, by omega⟩) true)
            ((Eb_H (fun j => B j ⟨m1 - 1, by omega⟩) true).northNorm (Eb_H (fun j => B j (z j)) true))
          dsimp only [boxNorthNorm, Eb_pi]
          rw [h.1, h2.2.2.2]; exact le_A0Box (by omega) Eb_H B z
        · have h := rotate_pi_northNorm_and_coeffs (Eb_H (fun j => B j ⟨m1 - 1, by omega⟩) true) (Eb_H (fun j => B j (z j)) true)
          have h2 := rotate_pi_northNorm_and_coeffs (Eb_H (fun j => B j ⟨m1 - 1, by omega⟩) true)
            ((Eb_H (fun j => B j ⟨m1 - 1, by omega⟩) true).northNorm (Eb_H (fun j => B j (z j)) true))
          have h1 := le_a4Box (by omega) Eb_pi B z
          dsimp only [boxNorthNorm, Eb_pi] at h1
          rw [h.1, h2.2.2.2] at h1; exact h1
      have hM2_eq : M2Box (by omega) Eb_pi B = M2Box (by omega) Eb_H B := by
        apply le_antisymm <;> refine Finset.sup'_le _ _ fun z _ => ?_
        · have h := rotate_pi_northNorm_and_coeffs (Eb_H (fun j => B j ⟨m1 - 1, by omega⟩) true) (Eb_H (fun j => B j (z j)) true)
          have h2 := rotate_pi_northNorm_and_coeffs (Eb_H (fun j => B j ⟨m1 - 1, by omega⟩) true)
            ((Eb_H (fun j => B j ⟨m1 - 1, by omega⟩) true).northNorm (Eb_H (fun j => B j (z j)) true))
          dsimp only [boxNorthNorm, Eb_pi]
          rw [h.1, h2.2.2.1]; exact le_M2Box (by omega) Eb_H B z
        · have h := rotate_pi_northNorm_and_coeffs (Eb_H (fun j => B j ⟨m1 - 1, by omega⟩) true) (Eb_H (fun j => B j (z j)) true)
          have h2 := rotate_pi_northNorm_and_coeffs (Eb_H (fun j => B j ⟨m1 - 1, by omega⟩) true)
            ((Eb_H (fun j => B j ⟨m1 - 1, by omega⟩) true).northNorm (Eb_H (fun j => B j (z j)) true))
          have h1 := le_M2Box (by omega) Eb_pi B z
          dsimp only [boxNorthNorm, Eb_pi] at h1
          rw [h.1, h2.2.2.1] at h1; exact h1
      rw [hM2_eq, hA0_eq, ha4_eq]; exact (hEbH_bal_both B hB).2
    have hlex0_pi : IsLexFactor T L_c (fun x => (Eb_pi x true).supportFn (0, 1)) k4 1 ((Ch - 1 - 1) / 4) isGrow4 := by
      have heq : (fun x => (Eb_pi x true).supportFn (0, 1)) = (fun x => (Eb_H x true).supportFn (0, -1)) := by
        ext x; dsimp only [Eb_pi]; rw [hsf_pi]; simp
      rw [heq]; exact hlex4_EbH
    have hlex4_pi : IsLexFactor T L_c (fun x => (Eb_pi x true).supportFn (0, -1)) k4 1 ((Ch - 1 - 1) / 4) isGrow4 := by
      have heq : (fun x => (Eb_pi x true).supportFn (0, -1)) = (fun x => (Eb_H x true).supportFn (0, 1)) := by
        ext x; dsimp only [Eb_pi]; rw [hsf_pi]; simp
      rw [heq]; exact hlex0_EbH
    exact stage2_balanced_pole_refute (by omega : 4 ≤ m1) hLc_2m1
      hpi_hom hpi_disk hsT0 hsT_inf hpi_nd (stage2_C0_boost_nonneg C0)
      hpi_bal hCh_H_ge hlex0_pi hlex4_pi
      (fun y z u hu hsep => by
        dsimp only [Eb_pi] at hsep
        rw [hsf_pi, hsf_pi] at hsep
        obtain ⟨hu1, hu2⟩ := hlock (fun j => H_N1 j (y j)) (fun j => H_N1 j (z j))
          (fun j => by dsimp only [H_N1]; have := (y j).2; omega)
          (fun j => by dsimp only [H_N1]; omega) (-u.1, -u.2) (by linarith [neg_sq u.1, neg_sq u.2]) hsep
        rw [hp1_eq] at hu1 hu2
        rw [map_zero, sub_zero] at hu1
        rw [map_neg, map_one] at hu2
        have hu1' : IsInfinitesimal u.1 := by simpa using hu1.neg
        have hu2' : IsInfinitesimal (u.2 - 1) := by
          have := hu2.neg; rwa [show -(-u.2 - -1) = u.2 - 1 by ring] at this
        have h1pu2 : (1 : T.carrier) ≤ 1 + u.2 := by
          have h := (isInfinitesimal_iff_lt.mp hu2') 1 one_pos; rw [map_one] at h; linarith [(abs_le.mp h.le).1]
        have hw_inf : IsInfinitesimal (u.1 / (1 + u.2)) := by
          rw [div_eq_mul_inv]
          refine IsInfinitesimal.mul_finite hu1' ⟨1, ?_⟩
          rw [abs_of_pos (inv_pos.mpr (by linarith)), map_one, inv_le_one₀ (by linarith)]; exact h1pu2
        refine ⟨by linarith, hw_inf, fun p q hpq hlt _ => ?_⟩
        have hw4_inf : IsInfinitesimal ((u.1 / (1 + u.2)) ^ 4) := by
          have hw2 : IsInfinitesimal ((u.1 / (1 + u.2)) ^ 2) := by
            rw [sq]; exact IsInfinitesimal.mul_finite hw_inf hw_inf.isFinite
          rw [show (u.1 / (1 + u.2)) ^ 4 = (u.1 / (1 + u.2)) ^ 2 * (u.1 / (1 + u.2)) ^ 2 by ring]
          exact IsInfinitesimal.mul_finite hw2 hw2.isFinite
        set c_thr : ℝ := 1 / (16 * 10 ^ 12 * (1 + C0_b) ^ 2 * K4 ^ 3)
        have hc_pos : 0 < c_thr := by have := stage2_C0_boost_nonneg C0; positivity
        have hw4_lt := (isInfinitesimal_iff_lt.mp hw4_inf) c_thr hc_pos
        rw [abs_of_nonneg (show 0 ≤ (u.1 / (1 + u.2)) ^ 4 by positivity)] at hw4_lt
        have hrat := (hEbH_ratio p q hpq hlt).2
        dsimp only [Eb_pi]; rw [hsf_pi, hsf_pi, hsf_pi, hsf_pi]; simp only [neg_zero, neg_neg]
        have hd0_nn : 0 ≤ (Eb_H q true).supportFn (0, 1) - (Eb_H p true).supportFn (0, 1) :=
          sub_nonneg.mpr ((subset_iff_supportFn_le T _ _).mp ((hEbH_hom p q true true).mp ⟨hpq, Or.inr rfl⟩) (0, 1))
        have hc_eq : ofReal T c_thr = (1 / (10 ^ 12 * (1 + ofReal T C0_b) ^ 2)) * (1 / (16 * ofReal T K4 ^ 3)) := by
          dsimp only [c_thr]
          simp only [map_div₀, map_one, map_mul, map_pow, map_add, map_ofNat]
          have h1 : (0 : T.carrier) < 1 + ofReal T C0_b := by
            have : (0 : T.carrier) ≤ ofReal T C0_b := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (stage2_C0_boost_nonneg C0)
            linarith
          have h2 : (0 : T.carrier) < ofReal T K4 := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by linarith)
          field_simp [h1.ne', h2.ne']
        rw [hc_eq] at hw4_lt
        have h1 := mul_le_mul_of_nonneg_right hw4_lt.le hd0_nn
        have h2 := mul_le_mul_of_nonneg_left hrat (show (0 : T.carrier) ≤ 1 / (10 ^ 12 * (1 + ofReal T C0_b) ^ 2) by
          have : (0 : T.carrier) ≤ ofReal T C0_b := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (stage2_C0_boost_nonneg C0)
          positivity)
        change (u.1 / (1 + u.2)) ^ 4 * ((Eb_H q true).supportFn (0, 1) - (Eb_H p true).supportFn (0, 1)) ≤
          1 / (10 ^ 12 * (1 + ofReal T C0_b) ^ 2) * ((Eb_H q true).supportFn (0, -1) - (Eb_H p true).supportFn (0, -1))
        linarith only [h1, h2,
          show (1 / (10 ^ 12 * (1 + ofReal T C0_b) ^ 2) : T.carrier) * (1 / (16 * ofReal T K4 ^ 3)) *
            ((Eb_H q true).supportFn (0, 1) - (Eb_H p true).supportFn (0, 1)) =
            (1 / (10 ^ 12 * (1 + ofReal T C0_b) ^ 2) : T.carrier) * ((1 / (16 * ofReal T K4 ^ 3)) *
            ((Eb_H q true).supportFn (0, 1) - (Eb_H p true).supportFn (0, 1))) by ring])
  -- Step 12: Extract `w0 ≠ 0` and `θ0` via `exists_unit_stereo_of_ne_poles`, and package all outputs!
  obtain ⟨w0, θ0, hw0, hθ0_c, hθ0_s, hcos_p1, hsin_p1⟩ := exists_unit_stereo_of_ne_poles p1 hp1_unit hp1_neN hp1_neS
  refine ⟨G, off, rG, sTilde, a4G, w0, θ0, hG_mono, hoff, hrG_pos, hrG_inf, hsT0, hsT_inf,
    ha4G_nn, ha4G_inf, hw0, hθ0_c, hθ0_s, hlex0_G, hlex4_G, ?_, ?_, ?_, ?_, ?_⟩
  · -- (2) Edge-ratio stability with `rG ^ 4`
    intro p q hpq hlt hp hq
    have h := hR4_edge p q hpq hlt hp hq
    rwa [← hrG4] at h
  · -- (3a) `E_G (H_star x) b ⊆ e_top`
    intro x b; exact htop_int_sub (fun j => H_N1 j (x j)) b
  · -- (3b) `h0_tiny`, `h4_inf`, `hgap`, `hnd_Eb`
    intro x
    exact ⟨h0_tiny_int (fun j => H_N1 j (x j)),
           h4_inf_int (fun j => H_N1 j (x j)),
           hgap_int (fun j => H_N1 j (x j)),
           hEb_nd (fun j => H_N1 j (x j))⟩
  · -- (4) Rotated boosted ceiling floor on any `top_x : Fin 3 → Fin L_c`
    intro top_x
    have hsub : (Eb (fun j => H_N1 j (top_x j)) false).toSet ⊆ (Eb top_N1 false).toSet :=
      (hEb_hom _ _ false false).mp ⟨fun j => by change off j + (top_x j).1 ≤ N1 - 1; have := hoff' j; have := (top_x j).2; omega, Or.inl rfl⟩
    have htopB : (Eb top_N1 false).toSet ⊆ unitDisk2DU T :=
      ((hEb_hom top_N1 top_N1 false true).mp ⟨le_rfl, Or.inl rfl⟩).trans (hEb_disk top_N1)
    have h1 := isLittleO_dualScale_of_subset _ _ sTilde hsT0 hsT_inf hsub htopB hceil_Eb
    have hsubB : (Eb (fun j => H_N1 j (top_x j)) false).toSet ⊆ unitDisk2DU T := hsub.trans htopB
    exact isLittleO_dualScale_rotate _ (ofReal T θ0) sTilde hsubB hsT0 hsT_inf h1
  · -- (5) Rotated boosted witness localization on all `y, z : Fin 3 → Fin L_c`
    intro y z u hu hsep
    exact rotate_witness_to_north (θ0 := θ0) (fun u' hu' hsep' => by
      have h := hlock (fun j => H_N1 j (y j)) (fun j => H_N1 j (z j))
        (fun j => by dsimp only [H_N1]; have := (y j).2; omega)
        (fun j => by dsimp only [H_N1]; omega) u' hu' hsep'
      rwa [hsin_p1, hcos_p1]) u hu hsep

end EllipseOrders
