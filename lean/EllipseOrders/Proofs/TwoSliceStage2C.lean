module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.TwoSliceStage2B

@[expose] public section

noncomputable section

/-!
# Stage 2C of Theorem 4.2 (`thm:wall1`): Subcase 2b Boost Preservation, Layer-1 Box Extraction, & Single-Pass Engine

Provides the clean modular bridge between Stage 2A/2B and the final Two-Pass Rotation Closure in `TwoSliceWall.lean`:
1. `dualScale_rotate_ge`: rotation invariance of `IsLittleO sB (dualScale F)`;
2. `boostShapeEllipseU_supportFn_poles`: exact Möbius formula for `(boostShapeEllipseU e ρ).supportFn (0, ±1)`;
3. `boost_lex_factor_preserve`: exact `[1/2, 2]` transfer of `IsLexFactor` on `h_0, h_4` under `g_{rG} ∘ T_np`;
4. `boost_balanced_box_preserve`: `(16 * C0)`-balancedness of `m1³` sub-boxes under `g_{rG} ∘ T_np`;
5. `wall1_Lreq_rot` & `wall1_m2` (Layer 1 threshold);
6. `stage2_subcase2b_extract_pinned_box`: Layer-1 Stage-1 + old-size `m1³` enclosure + 2-color box Ramsey
   + `aux_typeA_refutation` + Finite Pigeonhole, extracting `a'' < b''` in ANY `m2³` sub-box `G' ⊆ G*`
   with `A0*(e_diag), max(0, A2*(e_diag)) ≪ Λ_{a'' → b''}`;
7. `stage2_single_pass_subcase2b`: unified single-pass engine (used verbatim in BOTH Pass 1 and Pass 2)
   refuting Case 1, Subcase 2a, `rG ≳ 1`, `p1 = (0, +1)`, and `p1 = (0, -1)` to extract the locked
   Subcase-2b subgrid `G* ⊆ G_int ⊆ G ⊆ S` with infinitesimal `rG > 0` and standard `w0 ≠ 0`.
-/

namespace EllipseOrders

open Filter UltraTree ShapeEllipseU
open EllipseOrders.Proofs (product_ramsey_kbox)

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

/-! ### Part 1: Rotation Invariance of `dualScale` & Exact Boost Pole Formulas -/

/-- For any `F ⊆ B²_T`, `sB ≪ dualScale F` implies `sB ≪ dualScale (F.rotate α)` for every angle `α`. -/
lemma isLittleO_dualScale_rotate {T : UltraTree} (F : ShapeEllipseU T) (α sB : T.carrier)
    (hFB : F.toSet ⊆ unitDisk2DU T) (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (hLo : IsLittleO sB (dualScale F)) :
    IsLittleO sB (dualScale (F.rotate α)) := by
  have hFrB : (F.rotate α).toSet ⊆ unitDisk2DU T := by
    have hru : ((unitDisk T).rotate α).toSet = unitDisk2DU T := by
      simpa [rotNP, neg_neg] using rotNP_unitDisk (T := T) (-α)
    rw [← hru]; exact (rotate_subset_iff _ _ _).mpr (by rwa [unitDisk_toSet])
  by_cases hsm : dualScale (F.rotate α) ≤ (1 / 100 : T.carrier)
  · have hnd_r : (F.rotate α).nearDisk (5 * dualScale (F.rotate α)) :=
      nearDisk_of_dualScale_small (F.rotate α) hFrB hsm
    have hnd_F : F.nearDisk (5 * dualScale (F.rotate α)) := fun θ => by
      have := hnd_r (θ + α); rwa [rotate_supportTheta, add_sub_cancel_right] at this
    have hds_le : dualScale F ≤ 800 * dualScale (F.rotate α) := by
      have h1 := dualScale_le_of_supportGap F hFB (M := 5 * dualScale (F.rotate α)) (mul_nonneg (by norm_num) (dualScale_nonneg _)) fun u hu => by
        obtain ⟨θ, hc, hs⟩ := exists_cosU_sinU T u hu
        have h2 := (abs_le.mp (hnd_F θ)).1
        have heq : F.supportFn u = F.supportTheta θ := by rw [supportTheta, hc, hs]
        linarith only [h2, heq]
      linarith only [h1]
    have hdsF_pos : 0 < dualScale F := lt_of_le_of_ne (dualScale_nonneg F) hLo.1.symm
    have hdsR_pos : 0 < dualScale (F.rotate α) := by linarith only [hdsF_pos, hds_le]
    rw [isLittleO_iff_forall hdsR_pos.ne']; intro C hC
    have h1 := (isLittleO_iff_forall hLo.1).mp hLo (800 * C) (by positivity)
    rw [abs_of_nonneg hsB0, abs_of_nonneg (dualScale_nonneg F), map_mul, map_ofNat] at h1
    rw [abs_of_nonneg hsB0, abs_of_nonneg (dualScale_nonneg _)]
    nlinarith only [h1, hds_le]
  · push Not at hsm
    have hdsR_pos : 0 < dualScale (F.rotate α) := by linarith only [hsm]
    rw [isLittleO_iff_forall hdsR_pos.ne']; intro C hC
    have hlt := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / (100 * C)) (by positivity)
    rw [abs_of_nonneg hsB0] at hlt
    rw [abs_of_nonneg hsB0, abs_of_nonneg (dualScale_nonneg _)]
    have hC_posT : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
    have hmul := mul_le_mul_of_nonneg_left hlt.le hC_posT.le
    have hc : ofReal T C * ofReal T (1 / (100 * C)) = 1 / 100 := by
      rw [← map_mul, show C * (1 / (100 * C)) = 1 / 100 by field_simp [hC.ne'], map_div₀, map_one, map_ofNat]
    linarith only [hmul, hc, hsm]

/-- Exact north/south support function formulas for `boostShapeEllipseU`:
`h_{g_ρ(e)}(0, +1) = (α h_e(0, +1) - β) / (α - β h_e(0, +1))` and
`h_{g_ρ(e)}(0, -1) = (α h_e(0, -1) + β) / (α + β h_e(0, -1))`. -/
lemma boostShapeEllipseU_supportFn_poles : (T : UltraTree) → ∀ (e : ShapeEllipseU T) (ρ : T.carrier)
    (heB : e.toSet ⊆ unitDisk2DU T) (hρ : 0 < ρ),
    let α := (ρ⁻¹ + ρ) / 2
    let β := (ρ⁻¹ - ρ) / 2
    let e' := boostShapeEllipseU e ρ heB hρ
    0 < α - β * e.supportFn (0, 1) ∧
    0 < α + β * e.supportFn (0, -1) ∧
    e'.supportFn (0, 1) = (α * e.supportFn (0, 1) - β) / (α - β * e.supportFn (0, 1)) ∧
    e'.supportFn (0, -1) = (α * e.supportFn (0, -1) + β) / (α + β * e.supportFn (0, -1))
  | .real, e, ρ, heB, hρ => by
      let ρR : ℝ := ρ
      have hρR : 0 < ρR := hρ
      have heB' : e.toRealEllipse.toSet ⊆ unitDisk2D := heB
      set α : ℝ := (ρR⁻¹ + ρR) / 2
      set β : ℝ := (ρR⁻¹ - ρR) / 2
      have hab : α ^ 2 - β ^ 2 = 1 := by dsimp only [α, β]; field_simp [hρR.ne']; ring
      set e' := boostShapeEllipseU e ρ heB hρ
      have hset : e'.toRealEllipse.toSet = boostPoint ρR '' e.toRealEllipse.toSet :=
        EllipseOrders.Proofs.DualQuartic.boostShapeEllipse_toSet e.toRealEllipse ρR heB' hρR
      have hden_pos : ∀ y : ℝ, -1 ≤ y → y ≤ 1 → 0 < α - β * y := fun y hlo hhi => by
        have hid : α - β * y = (ρR⁻¹ * (1 - y) + ρR * (1 + y)) / 2 := by dsimp only [α, β]; ring
        have hinv : 0 < ρR⁻¹ := inv_pos.mpr hρR
        rw [hid]
        by_cases hy : y = 1
        · rw [hy]; nlinarith only [hρR]
        · have : 0 < 1 - y := lt_of_le_of_ne (by linarith) (fun h => hy (by linarith))
          nlinarith only [mul_pos hinv this, mul_nonneg hρR.le (show 0 ≤ 1 + y by linarith)]
      have hmono_y : ∀ y₁ y₂ : ℝ, -1 ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 1 →
          (α * y₁ - β) / (α - β * y₁) ≤ (α * y₂ - β) / (α - β * y₂) := fun y₁ y₂ h1 h12 h2 => by
        have hd1 := hden_pos y₁ h1 (le_trans h12 h2)
        have hd2 := hden_pos y₂ (le_trans h1 h12) h2
        rw [div_le_div_iff₀ hd1 hd2]
        have hid : (α * y₂ - β) * (α - β * y₁) - (α * y₁ - β) * (α - β * y₂) = (α ^ 2 - β ^ 2) * (y₂ - y₁) := by ring
        nlinarith only [hid, hab, h12]
      obtain ⟨p_hi, hp_hi, hdot_hi⟩ := e.toRealEllipse.exists_support_point (u := (0, 1)) (by norm_num)
      obtain ⟨p_lo, hp_lo, hdot_lo⟩ := e.toRealEllipse.exists_support_point (u := (0, -1)) (by norm_num)
      have hhi_eq : p_hi.2 = e.toRealEllipse.supportFn (0, 1) := by linarith
      have hlo_eq : -p_lo.2 = e.toRealEllipse.supportFn (0, -1) := by linarith
      have hp_hi_b : -1 ≤ p_hi.2 ∧ p_hi.2 ≤ 1 :=
        abs_le.mp ((sq_le_one_iff_abs_le_one p_hi.2).mp (le_trans (le_add_of_nonneg_left (sq_nonneg p_hi.1)) (heB' hp_hi)))
      have hp_lo_b : -1 ≤ p_lo.2 ∧ p_lo.2 ≤ 1 :=
        abs_le.mp ((sq_le_one_iff_abs_le_one p_lo.2).mp (le_trans (le_add_of_nonneg_left (sq_nonneg p_lo.1)) (heB' hp_lo)))
      have hd_hi : 0 < α - β * e.toRealEllipse.supportFn (0, 1) := by rw [← hhi_eq]; exact hden_pos p_hi.2 hp_hi_b.1 hp_hi_b.2
      have hd_lo : 0 < α + β * e.toRealEllipse.supportFn (0, -1) := by
        have : α + β * e.toRealEllipse.supportFn (0, -1) = α - β * p_lo.2 := by rw [← hlo_eq]; ring
        rw [this]; exact hden_pos p_lo.2 hp_lo_b.1 hp_lo_b.2
      refine ⟨hd_hi, hd_lo, ?_, ?_⟩
      · apply le_antisymm
        · change e'.toRealEllipse.supportFn (0, 1) ≤ (α * e.toRealEllipse.supportFn (0, 1) - β) / (α - β * e.toRealEllipse.supportFn (0, 1))
          obtain ⟨q, hq, hdotq⟩ := e'.toRealEllipse.exists_support_point (u := (0, 1)) (by norm_num)
          rw [hset] at hq; rcases hq with ⟨p, hp, rfl⟩
          have hp_b : -1 ≤ p.2 ∧ p.2 ≤ 1 :=
            abs_le.mp ((sq_le_one_iff_abs_le_one p.2).mp (le_trans (le_add_of_nonneg_left (sq_nonneg p.1)) (heB' hp)))
          have hp_le : p.2 ≤ p_hi.2 := by have := e.toRealEllipse.dot_le_supportFn hp (0, 1); linarith
          have hq_eq : e'.toRealEllipse.supportFn (0, 1) = (α * p.2 - β) / (α - β * p.2) := by rw [← hdotq]; simp [boostPoint, α, β]
          rw [hq_eq, ← hhi_eq]; exact hmono_y p.2 p_hi.2 hp_b.1 hp_le hp_hi_b.2
        · change (α * e.toRealEllipse.supportFn (0, 1) - β) / (α - β * e.toRealEllipse.supportFn (0, 1)) ≤ e'.toRealEllipse.supportFn (0, 1)
          have hmem : boostPoint ρR p_hi ∈ e'.toRealEllipse.toSet := by rw [hset]; exact ⟨p_hi, hp_hi, rfl⟩
          have hle := e'.toRealEllipse.dot_le_supportFn hmem (0, 1)
          simp only [boostPoint, zero_mul, one_mul, zero_add] at hle
          rw [← hhi_eq]; exact hle
      · apply le_antisymm
        · change e'.toRealEllipse.supportFn (0, -1) ≤ (α * e.toRealEllipse.supportFn (0, -1) + β) / (α + β * e.toRealEllipse.supportFn (0, -1))
          obtain ⟨q, hq, hdotq⟩ := e'.toRealEllipse.exists_support_point (u := (0, -1)) (by norm_num)
          rw [hset] at hq; rcases hq with ⟨p, hp, rfl⟩
          have hp_b : -1 ≤ p.2 ∧ p.2 ≤ 1 :=
            abs_le.mp ((sq_le_one_iff_abs_le_one p.2).mp (le_trans (le_add_of_nonneg_left (sq_nonneg p.1)) (heB' hp)))
          have hp_ge : p_lo.2 ≤ p.2 := by have := e.toRealEllipse.dot_le_supportFn hp (0, -1); linarith
          have hq_eq : e'.toRealEllipse.supportFn (0, -1) = -((α * p.2 - β) / (α - β * p.2)) := by rw [← hdotq]; simp [boostPoint, α, β]
          have hm := hmono_y p_lo.2 p.2 hp_lo_b.1 hp_ge hp_b.2
          have hrhs : -((α * p_lo.2 - β) / (α - β * p_lo.2)) = (α * e.toRealEllipse.supportFn (0, -1) + β) / (α + β * e.toRealEllipse.supportFn (0, -1)) := by
            rw [← neg_div, ← hlo_eq]; congr 1 <;> ring
          rw [hq_eq, ← hrhs]; exact neg_le_neg hm
        · change (α * e.toRealEllipse.supportFn (0, -1) + β) / (α + β * e.toRealEllipse.supportFn (0, -1)) ≤ e'.toRealEllipse.supportFn (0, -1)
          have hmem : boostPoint ρR p_lo ∈ e'.toRealEllipse.toSet := by rw [hset]; exact ⟨p_lo, hp_lo, rfl⟩
          have hle := e'.toRealEllipse.dot_le_supportFn hmem (0, -1)
          simp only [boostPoint, zero_mul, neg_mul, one_mul, zero_add] at hle
          have hrhs : -((α * p_lo.2 - β) / (α - β * p_lo.2)) = (α * e.toRealEllipse.supportFn (0, -1) + β) / (α + β * e.toRealEllipse.supportFn (0, -1)) := by
            rw [← neg_div, ← hlo_eq]; congr 1 <;> ring
          rw [← hrhs]; exact hle
  | .ultra F U, e, ρ, heB, hρ => by
      obtain ⟨s, rfl⟩ := exists_mkEllipseU e
      obtain ⟨fρ, rfl⟩ := exists_mkU ρ
      obtain ⟨s', hs', hev⟩ := boostShapeEllipseU_eq_mkEllipseU s fρ heB hρ
      dsimp only; rw [hs']
      have hall := hev.mono fun n ⟨hBn, hρn, hsn⟩ => by
        have h := boostShapeEllipseU_supportFn_poles (F n) (s n) (fρ n) hBn hρn
        rwa [← hsn] at h
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [supportFn_mkEllipseU, mkU_zero, mkU_one, mkU_ofNat, mkU_inv, mkU_add, mkU_sub, mkU_div, mkU_mul, mkU_lt_iff]
        exact hall.mono fun _ h => h.1
      · simp only [supportFn_mkEllipseU, mkU_zero, mkU_one, mkU_neg, mkU_ofNat, mkU_inv, mkU_add, mkU_sub, mkU_div, mkU_mul, mkU_lt_iff]
        exact hall.mono fun _ h => h.2.1
      · simp only [supportFn_mkEllipseU, mkU_zero, mkU_one, mkU_ofNat, mkU_inv, mkU_add, mkU_sub, mkU_div, mkU_mul, mkU_eq_iff]
        exact hall.mono fun _ h => h.2.2.1
      · simp only [supportFn_mkEllipseU, mkU_zero, mkU_one, mkU_neg, mkU_ofNat, mkU_inv, mkU_add, mkU_sub, mkU_div, mkU_mul, mkU_eq_iff]
        exact hall.mono fun _ h => h.2.2.2

/-- Exact `[1/2, 2]` transfer of `h_0` and `h_4` support differences (and `IsLexFactor`) under
`boostShapeEllipseU · rG` when `1 - h_0(z) ≪ rG²` and `1 - h_4(z) ∈ m_K`! -/
lemma boost_poles_diff_and_lex {T : UltraTree} {M : ℕ}
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    (hdisk : ∀ z, (E z true).toSet ⊆ unitDisk2DU T)
    {rG : T.carrier} (hrG_pos : 0 < rG) (hrG_inf : IsInfinitesimal rG)
    (h0_tiny : ∀ z, IsLittleO (1 - (E z true).supportFn (0, 1)) (rG ^ 2))
    (h4_inf : ∀ z, IsInfinitesimal (1 - (E z true).supportFn (0, -1))) :
    let Eb : (Fin 3 → Fin M) → ShapeEllipseU T := fun z => boostShapeEllipseU (E z true) rG (hdisk z) hrG_pos
    (∀ x y : Fin 3 → Fin M,
      (E x true).supportFn (0, 1) ≤ (E y true).supportFn (0, 1) →
      (1 / 2 : T.carrier) * rG⁻¹ ^ 2 * ((E y true).supportFn (0, 1) - (E x true).supportFn (0, 1)) ≤
        (Eb y).supportFn (0, 1) - (Eb x).supportFn (0, 1) ∧
      (Eb y).supportFn (0, 1) - (Eb x).supportFn (0, 1) ≤
        2 * rG⁻¹ ^ 2 * ((E y true).supportFn (0, 1) - (E x true).supportFn (0, 1))) ∧
    (∀ x y : Fin 3 → Fin M,
      (E x true).supportFn (0, -1) ≤ (E y true).supportFn (0, -1) →
      (1 / 2 : T.carrier) * rG ^ 2 * ((E y true).supportFn (0, -1) - (E x true).supportFn (0, -1)) ≤
        (Eb y).supportFn (0, -1) - (Eb x).supportFn (0, -1) ∧
      (Eb y).supportFn (0, -1) - (Eb x).supportFn (0, -1) ≤
        2 * rG ^ 2 * ((E y true).supportFn (0, -1) - (E x true).supportFn (0, -1))) := by
  set α := (rG⁻¹ + rG) / 2
  set β := (rG⁻¹ - rG) / 2
  have hab : α ^ 2 - β ^ 2 = 1 := by dsimp only [α, β]; field_simp [hrG_pos.ne']; ring
  have h1m_nn : ∀ z, 0 ≤ 1 - (E z true).supportFn (0, 1) ∧ 0 ≤ 1 - (E z true).supportFn (0, -1) := fun z => by
    have h1 := (subset_iff_supportFn_le T (E z true) (unitDisk T)).mp (by rw [unitDisk_toSet]; exact hdisk z) (0, 1)
    have h2 := (subset_iff_supportFn_le T (E z true) (unitDisk T)).mp (by rw [unitDisk_toSet]; exact hdisk z) (0, -1)
    have hu1 : (unitDisk T).supportFn (0, 1) = 1 := unitDisk_supportFn_of_unit (v := (0, 1)) (by norm_num)
    have hu2 : (unitDisk T).supportFn (0, -1) = 1 := unitDisk_supportFn_of_unit (v := (0, -1)) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  have hrG_lt1 : rG < 1 := by
    have h := (isInfinitesimal_iff_lt.mp hrG_inf) 1 one_pos; rw [abs_of_pos hrG_pos, map_one] at h; exact h
  have hβ_pos : 0 < β := by
    dsimp only [β]
    have : rG < rG⁻¹ := by rw [← one_div, lt_div_iff₀ hrG_pos]; nlinarith only [hrG_pos, hrG_lt1]
    linarith
  have hden0 : ∀ z, rG ≤ α - β * (E z true).supportFn (0, 1) ∧ α - β * (E z true).supportFn (0, 1) ≤ (4 / 3 : T.carrier) * rG := fun z => by
    have hid : α - β * (E z true).supportFn (0, 1) = rG + β * (1 - (E z true).supportFn (0, 1)) := by dsimp only [α, β]; ring
    have hlt := isLittleO_lt_mul_of_pos (h0_tiny z) (h1m_nn z).1 (sq_pos_of_pos hrG_pos) (by norm_num : (0 : ℝ) < 1 / 3)
    rw [map_div₀, map_one, map_ofNat] at hlt
    have hβ_le : β ≤ rG⁻¹ := by dsimp only [β]; linarith only [hrG_pos, inv_pos.mpr hrG_pos]
    have hmul : β * (1 - (E z true).supportFn (0, 1)) ≤ (1 / 3 : T.carrier) * rG := by
      have h1 := mul_le_mul hβ_le hlt.le (h1m_nn z).1 (inv_pos.mpr hrG_pos).le
      have heq : rG⁻¹ * ((1 / 3 : T.carrier) * rG ^ 2) = (1 / 3 : T.carrier) * rG := by field_simp [hrG_pos.ne']
      linarith only [h1, heq]
    rw [hid]; exact ⟨by nlinarith only [hβ_pos, (h1m_nn z).1], by linarith only [hmul]⟩
  have hden4 : ∀ z, (3 / 4 : T.carrier) * rG⁻¹ ≤ α + β * (E z true).supportFn (0, -1) ∧ α + β * (E z true).supportFn (0, -1) ≤ rG⁻¹ := fun z => by
    have hid : α + β * (E z true).supportFn (0, -1) = rG⁻¹ - β * (1 - (E z true).supportFn (0, -1)) := by dsimp only [α, β]; ring
    have hlt := (isInfinitesimal_iff_lt.mp (h4_inf z)) (1 / 4) (by norm_num)
    rw [abs_of_nonneg (h1m_nn z).2, map_div₀, map_one, map_ofNat] at hlt
    have hβ_le : β ≤ rG⁻¹ := by dsimp only [β]; linarith only [hrG_pos, inv_pos.mpr hrG_pos]
    have hmul : β * (1 - (E z true).supportFn (0, -1)) ≤ (1 / 4 : T.carrier) * rG⁻¹ := by
      have h1 := mul_le_mul hβ_le hlt.le (h1m_nn z).2 (inv_pos.mpr hrG_pos).le
      linarith only [h1, show rG⁻¹ * (1 / 4 : T.carrier) = (1 / 4 : T.carrier) * rG⁻¹ by ring]
    rw [hid]; exact ⟨by linarith only [hmul], by nlinarith only [hβ_pos, (h1m_nn z).2]⟩
  constructor
  · intro x y hxy
    have hpx := boostShapeEllipseU_supportFn_poles T (E x true) rG (hdisk x) hrG_pos
    have hpy := boostShapeEllipseU_supportFn_poles T (E y true) rG (hdisk y) hrG_pos
    dsimp only at hpx hpy ⊢
    rw [hpx.2.2.1, hpy.2.2.1]
    have hid : (α * (E y true).supportFn (0, 1) - β) / (α - β * (E y true).supportFn (0, 1)) -
        (α * (E x true).supportFn (0, 1) - β) / (α - β * (E x true).supportFn (0, 1)) =
        ((E y true).supportFn (0, 1) - (E x true).supportFn (0, 1)) /
          ((α - β * (E x true).supportFn (0, 1)) * (α - β * (E y true).supportFn (0, 1))) := by
      have hne_x : α - β * (E x true).supportFn (0, 1) ≠ 0 := hpx.1.ne'
      have hne_y : α - β * (E y true).supportFn (0, 1) ≠ 0 := hpy.1.ne'
      rw [div_sub_div _ _ hne_y hne_x, div_eq_div_iff (mul_ne_zero hne_y hne_x) (mul_ne_zero hne_x hne_y)]
      linear_combination ((E y true).supportFn (0, 1) - (E x true).supportFn (0, 1)) *
        ((α - β * (E x true).supportFn (0, 1)) * (α - β * (E y true).supportFn (0, 1))) * hab
    rw [hid]
    have hdx := hden0 x; have hdy := hden0 y
    have hpr_lo : rG ^ 2 ≤ (α - β * (E x true).supportFn (0, 1)) * (α - β * (E y true).supportFn (0, 1)) := by
      have := mul_le_mul hdx.1 hdy.1 hrG_pos.le (le_trans hrG_pos.le hdx.1); rwa [← sq] at this
    have hpr_hi : (α - β * (E x true).supportFn (0, 1)) * (α - β * (E y true).supportFn (0, 1)) ≤ 2 * rG ^ 2 := by
      have := mul_le_mul hdx.2 hdy.2 (le_trans hrG_pos.le hdy.1) (by positivity)
      nlinarith only [this, sq_nonneg rG]
    have hd_nn : 0 ≤ (E y true).supportFn (0, 1) - (E x true).supportFn (0, 1) := sub_nonneg.mpr hxy
    have hpr_pos := mul_pos hpx.1 hpy.1
    constructor
    · rw [le_div_iff₀ hpr_pos]
      have h1 : (1 / 2 : T.carrier) * rG⁻¹ ^ 2 * ((E y true).supportFn (0, 1) - (E x true).supportFn (0, 1)) * (2 * rG ^ 2) =
          (E y true).supportFn (0, 1) - (E x true).supportFn (0, 1) := by field_simp [hrG_pos.ne']; try ring
      have h2 := mul_le_mul_of_nonneg_left hpr_hi (show 0 ≤ (1 / 2 : T.carrier) * rG⁻¹ ^ 2 * ((E y true).supportFn (0, 1) - (E x true).supportFn (0, 1)) by positivity)
      dsimp only [α, β] at h2; linarith only [h1, h2]
    · rw [div_le_iff₀ hpr_pos]
      have h1 : 2 * rG⁻¹ ^ 2 * ((E y true).supportFn (0, 1) - (E x true).supportFn (0, 1)) * rG ^ 2 =
          2 * ((E y true).supportFn (0, 1) - (E x true).supportFn (0, 1)) := by field_simp [hrG_pos.ne']
      have h2 := mul_le_mul_of_nonneg_left hpr_lo (show 0 ≤ 2 * rG⁻¹ ^ 2 * ((E y true).supportFn (0, 1) - (E x true).supportFn (0, 1)) by positivity)
      dsimp only [α, β] at h2; linarith only [h1, h2, hd_nn]
  · intro x y hxy
    have hpx := boostShapeEllipseU_supportFn_poles T (E x true) rG (hdisk x) hrG_pos
    have hpy := boostShapeEllipseU_supportFn_poles T (E y true) rG (hdisk y) hrG_pos
    dsimp only at hpx hpy ⊢
    rw [hpx.2.2.2, hpy.2.2.2]
    have hid : (α * (E y true).supportFn (0, -1) + β) / (α + β * (E y true).supportFn (0, -1)) -
        (α * (E x true).supportFn (0, -1) + β) / (α + β * (E x true).supportFn (0, -1)) =
        ((E y true).supportFn (0, -1) - (E x true).supportFn (0, -1)) /
          ((α + β * (E x true).supportFn (0, -1)) * (α + β * (E y true).supportFn (0, -1))) := by
      have hne_x : α + β * (E x true).supportFn (0, -1) ≠ 0 := hpx.2.1.ne'
      have hne_y : α + β * (E y true).supportFn (0, -1) ≠ 0 := hpy.2.1.ne'
      rw [div_sub_div _ _ hne_y hne_x, div_eq_div_iff (mul_ne_zero hne_y hne_x) (mul_ne_zero hne_x hne_y)]
      linear_combination ((E y true).supportFn (0, -1) - (E x true).supportFn (0, -1)) *
        ((α + β * (E x true).supportFn (0, -1)) * (α + β * (E y true).supportFn (0, -1))) * hab
    rw [hid]
    have hdx := hden4 x; have hdy := hden4 y
    have hrGinv_pos : 0 < rG⁻¹ := inv_pos.mpr hrG_pos
    have hpr_lo : (1 / 2 : T.carrier) * rG⁻¹ ^ 2 ≤ (α + β * (E x true).supportFn (0, -1)) * (α + β * (E y true).supportFn (0, -1)) := by
      have := mul_le_mul hdx.1 hdy.1 (by positivity) (le_trans (by positivity) hdx.1)
      nlinarith only [this, sq_nonneg rG⁻¹]
    have hpr_hi : (α + β * (E x true).supportFn (0, -1)) * (α + β * (E y true).supportFn (0, -1)) ≤ rG⁻¹ ^ 2 := by
      have := mul_le_mul hdx.2 hdy.2 (le_trans (by positivity) hdy.1) hrGinv_pos.le; rwa [← sq] at this
    have hd_nn : 0 ≤ (E y true).supportFn (0, -1) - (E x true).supportFn (0, -1) := sub_nonneg.mpr hxy
    have hpr_pos := mul_pos hpx.2.1 hpy.2.1
    constructor
    · rw [le_div_iff₀ hpr_pos]
      have h1 : (1 / 2 : T.carrier) * rG ^ 2 * ((E y true).supportFn (0, -1) - (E x true).supportFn (0, -1)) * rG⁻¹ ^ 2 =
          (1 / 2 : T.carrier) * ((E y true).supportFn (0, -1) - (E x true).supportFn (0, -1)) := by field_simp [hrG_pos.ne']; try ring
      have h2 := mul_le_mul_of_nonneg_left hpr_hi (show 0 ≤ (1 / 2 : T.carrier) * rG ^ 2 * ((E y true).supportFn (0, -1) - (E x true).supportFn (0, -1)) by positivity)
      dsimp only [α, β] at h2; linarith only [h1, h2, hd_nn]
    · rw [div_le_iff₀ hpr_pos]
      have h1 : 2 * rG ^ 2 * ((E y true).supportFn (0, -1) - (E x true).supportFn (0, -1)) * ((1 / 2 : T.carrier) * rG⁻¹ ^ 2) =
          (E y true).supportFn (0, -1) - (E x true).supportFn (0, -1) := by field_simp [hrG_pos.ne']; try ring
      have h2 := mul_le_mul_of_nonneg_left hpr_lo (show 0 ≤ 2 * rG ^ 2 * ((E y true).supportFn (0, -1) - (E x true).supportFn (0, -1)) by positivity)
      dsimp only [α, β] at h2; linarith only [h1, h2]

/-- If `g` obeys `IsLexFactor` along `kStar` (`sgn = 1`, factor `Ch`), and `g'` is monotone with
every positive difference within `[1/2, 2] * scale` of `g`, then `g'` obeys `IsLexFactor` along
`kStar` with factor `Ch / 4` and the same `isGrow`! -/
lemma isLexFactor_of_equiv_diffs {T : UltraTree} {M : ℕ}
    {g g' : (Fin 3 → Fin M) → T.carrier} {kStar : Fin 3} {Ch : ℝ} {isGrow : Bool}
    (hCh : 12 ≤ Ch)
    (hl : IsLexFactor T M g kStar 1 Ch isGrow)
    {sc : T.carrier} (hsc : 0 < sc)
    (heq : ∀ x y : Fin 3 → Fin M, g x ≤ g y →
      (1 / 2 : T.carrier) * sc * (g y - g x) ≤ g' y - g' x ∧
      g' y - g' x ≤ 2 * sc * (g y - g x)) :
    IsLexFactor T M g' kStar 1 (Ch / 4) isGrow where
  hC₁ := by linarith
  hsgn := Or.inl rfl
  hlex_top := fun x y hlt => by
    have h1 := hl.hlex_top x y hlt; rw [one_mul, one_mul] at h1 ⊢
    have h2 := (heq x y h1.le).1
    nlinarith only [h1, h2, hsc]
  hstep_pos := fun x t ht => by
    have h1 := hl.hstep_pos x t ht; rw [one_mul] at h1 ⊢
    have h2 := (heq (Function.update x kStar t) (Function.update x kStar ⟨t.1 + 1, ht⟩) (by linarith only [h1])).1
    nlinarith only [h1, h2, hsc]
  hlex_orthant := by
    obtain ⟨σ, hσk, hσm⟩ := hl.hlex_orthant
    refine ⟨σ, hσk, fun x y hxy => ?_⟩
    have h1 := hσm x y hxy
    have h2 := (heq x y h1).1
    nlinarith only [h1, h2, hsc]
  hratio := fun x y t ht1 ht2 => by
    have h1 := hl.hratio x y t ht1 ht2
    have hp1 := hl.hstep_pos x t ht1; have hp2 := hl.hstep_pos y ⟨t.1 + 1, ht1⟩ ht2
    dsimp only at h1 hp1 hp2 ⊢
    simp only [one_mul] at h1 hp1 hp2 ⊢
    have he1 := heq (Function.update x kStar t) (Function.update x kStar ⟨t.1 + 1, ht1⟩) (by linarith only [hp1])
    have he2 := heq (Function.update y kStar ⟨t.1 + 1, ht1⟩) (Function.update y kStar ⟨t.1 + 2, ht2⟩) (by linarith only [hp2])
    have hCh4 : ofReal T (Ch / 4) = ofReal T Ch / 4 := by rw [map_div₀, map_ofNat]
    have hCh_pos : (0 : T.carrier) < ofReal T Ch := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by linarith)
    rw [hCh4]
    cases hG : isGrow <;> simp only [hG, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    · have hm := mul_le_mul_of_nonneg_left h1 hsc.le
      have hm2 := mul_le_mul_of_nonneg_left he2.2 (by positivity : (0 : T.carrier) ≤ ofReal T Ch / 4)
      linarith only [hm, he1.1, hm2,
        show ofReal T Ch / 4 * (2 * sc * (g (Function.update y kStar ⟨t.1 + 2, ht2⟩) - g (Function.update y kStar ⟨t.1 + 1, ht1⟩))) =
          (1 / 2 : T.carrier) * (sc * (ofReal T Ch * (g (Function.update y kStar ⟨t.1 + 2, ht2⟩) - g (Function.update y kStar ⟨t.1 + 1, ht1⟩)))) by ring,
        show (1 / 2 : T.carrier) * sc * (g (Function.update x kStar ⟨t.1 + 1, ht1⟩) - g (Function.update x kStar t)) =
          (1 / 2 : T.carrier) * (sc * (g (Function.update x kStar ⟨t.1 + 1, ht1⟩) - g (Function.update x kStar t))) by ring]
    · have hm := mul_le_mul_of_nonneg_left h1 hsc.le
      have hm2 := mul_le_mul_of_nonneg_left he1.2 (by positivity : (0 : T.carrier) ≤ ofReal T Ch / 4)
      linarith only [hm, he2.1, hm2,
        show ofReal T Ch / 4 * (2 * sc * (g (Function.update x kStar ⟨t.1 + 1, ht1⟩) - g (Function.update x kStar t))) =
          (1 / 2 : T.carrier) * (sc * (ofReal T Ch * (g (Function.update x kStar ⟨t.1 + 1, ht1⟩) - g (Function.update x kStar t)))) by ring,
        show (1 / 2 : T.carrier) * sc * (g (Function.update y kStar ⟨t.1 + 2, ht2⟩) - g (Function.update y kStar ⟨t.1 + 1, ht1⟩)) =
          (1 / 2 : T.carrier) * (sc * (g (Function.update y kStar ⟨t.1 + 2, ht2⟩) - g (Function.update y kStar ⟨t.1 + 1, ht1⟩))) by ring]

/-- Under `g_{rG} ∘ T_np(e_top)` (when `1 - h_{n_z}(0,1) ≪ rG²` and `1 - h_{n_z}(0,-1) ∈ m_K`),
every sub-box `B` of `E` satisfies exact `[1/4, 4]` dual-coeff scaling (`A0Box` scales by `rG⁻²`,
`M2Box` scales by `1`, `a4Box` scales by `rG²`), hence `(C0)`-balancedness lifts to `(16 * C0)`-balancedness! -/
lemma boost_box_dualCoeff_equiv {T : UltraTree} {M m : ℕ} (hm : 1 ≤ m)
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    (hmono : ∀ x y, x ≤ y → (E x true).toSet ⊆ (E y true).toSet)
    (e_top : ShapeEllipseU T) (htop : ∀ z, (E z true).toSet ⊆ e_top.toSet)
    {rG : T.carrier} (hrG_pos : 0 < rG) (hrG_inf : IsInfinitesimal rG)
    (h0_tiny : ∀ z, IsLittleO (1 - (e_top.northNorm (E z true)).supportFn (0, 1)) (rG ^ 2))
    (h4_inf : ∀ z, IsInfinitesimal (1 - (e_top.northNorm (E z true)).supportFn (0, -1)))
    (B : Fin 3 → Fin m → Fin M) (hB : ∀ j, StrictMono (B j)) :
    let Eb' : (Fin 3 → Fin M) → Bool → ShapeEllipseU T := fun z _ =>
      boostShapeEllipseU (e_top.northNorm (E z true)) rG
        (by rw [← northNorm_self e_top]; exact northNorm_subset_mono e_top (htop z)) hrG_pos
    (1 / 8 : T.carrier) * rG⁻¹ ^ 2 * A0Box hm E B ≤ A0Box hm Eb' B ∧
    A0Box hm Eb' B ≤ 2 * rG⁻¹ ^ 2 * A0Box hm E B ∧
    (1 / 2 : T.carrier) * M2Box hm E B ≤ M2Box hm Eb' B ∧
    M2Box hm Eb' B ≤ 2 * M2Box hm E B ∧
    (1 / 2 : T.carrier) * rG ^ 2 * a4Box hm E B ≤ a4Box hm Eb' B ∧
    a4Box hm Eb' B ≤ 8 * rG ^ 2 * a4Box hm E B := by
  dsimp only
  set Eb' : (Fin 3 → Fin M) → Bool → ShapeEllipseU T := fun z _ =>
    boostShapeEllipseU (e_top.northNorm (E z true)) rG
      (by rw [← northNorm_self e_top]; exact northNorm_subset_mono e_top (htop z)) hrG_pos
  set top_i : Fin 3 → Fin m := fun _ => ⟨m - 1, by omega⟩
  set z_top := fun j => B j (top_i j)
  set n_top := e_top.northNorm (E z_top true)
  have hn_top_B : n_top.toSet ⊆ unitDisk2DU T := by rw [← northNorm_self e_top]; exact northNorm_subset_mono e_top (htop z_top)
  -- Compute `lam` for `n_top`: `lam ∈ [rG, 2 rG]`!
  set α := (rG⁻¹ + rG) / 2
  set β := (rG⁻¹ - rG) / 2
  set Dp := α - β * (n_top.cy + sqrtU T n_top.s22)
  set Dm := α - β * (n_top.cy - sqrtU T n_top.s22)
  have hDp_pos : 0 < Dp := (boost_northNorm_comm_lambda_pos n_top hn_top_B hrG_pos).1
  have hDm_pos : 0 < Dm := (boost_northNorm_comm_lambda_pos n_top hn_top_B hrG_pos).2
  set lam := sqrtU T (Dp / Dm)
  have hlam_pos : 0 < lam := sqrtU_pos T (div_pos hDp_pos hDm_pos)
  have hsf_top1 : n_top.cy + sqrtU T n_top.s22 = n_top.supportFn (0, 1) := by simp [supportFn, halfWidth, quadForm]
  have hsf_top4 : -(n_top.cy - sqrtU T n_top.s22) = n_top.supportFn (0, -1) := by simp [supportFn, halfWidth, quadForm]; ring
  have hrG_lt1 : rG < 1 := by
    have h := (isInfinitesimal_iff_lt.mp hrG_inf) 1 one_pos; rw [abs_of_pos hrG_pos, map_one] at h; exact h
  have hβ_pos : 0 < β := by
    dsimp only [β]
    have : rG < rG⁻¹ := by rw [← one_div, lt_div_iff₀ hrG_pos]; nlinarith only [hrG_pos, hrG_lt1]
    linarith
  have h1m_nn : 0 ≤ 1 - n_top.supportFn (0, 1) ∧ 0 ≤ 1 - n_top.supportFn (0, -1) := by
    have h1 := (subset_iff_supportFn_le T n_top (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, 1)
    have h2 := (subset_iff_supportFn_le T n_top (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, -1)
    have hu1 : (unitDisk T).supportFn (0, 1) = 1 := unitDisk_supportFn_of_unit (v := (0, 1)) (by norm_num)
    have hu2 : (unitDisk T).supportFn (0, -1) = 1 := unitDisk_supportFn_of_unit (v := (0, -1)) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  have hDp_bd : rG ≤ Dp ∧ Dp ≤ (4 / 3 : T.carrier) * rG := by
    have hid : Dp = rG + β * (1 - n_top.supportFn (0, 1)) := by dsimp only [Dp, α, β]; rw [hsf_top1]; ring
    have hlt := isLittleO_lt_mul_of_pos (h0_tiny z_top) h1m_nn.1 (sq_pos_of_pos hrG_pos) (by norm_num : (0 : ℝ) < 1 / 3)
    rw [map_div₀, map_one, map_ofNat] at hlt
    have hβ_le : β ≤ rG⁻¹ := by dsimp only [β]; linarith only [hrG_pos, inv_pos.mpr hrG_pos]
    have hmul : β * (1 - n_top.supportFn (0, 1)) ≤ (1 / 3 : T.carrier) * rG := by
      have h1 := mul_le_mul hβ_le hlt.le h1m_nn.1 (inv_pos.mpr hrG_pos).le
      have heq : rG⁻¹ * ((1 / 3 : T.carrier) * rG ^ 2) = (1 / 3 : T.carrier) * rG := by field_simp [hrG_pos.ne']
      linarith only [h1, heq]
    rw [hid]; exact ⟨by nlinarith only [hβ_pos, h1m_nn.1], by linarith only [hmul]⟩
  have hDm_bd : (3 / 4 : T.carrier) * rG⁻¹ ≤ Dm ∧ Dm ≤ rG⁻¹ := by
    have hid : Dm = rG⁻¹ - β * (1 - n_top.supportFn (0, -1)) := by dsimp only [Dm, α, β]; rw [← hsf_top4]; ring
    have hlt := (isInfinitesimal_iff_lt.mp (h4_inf z_top)) (1 / 4) (by norm_num)
    rw [abs_of_nonneg h1m_nn.2, map_div₀, map_one, map_ofNat] at hlt
    have hβ_le : β ≤ rG⁻¹ := by dsimp only [β]; linarith only [hrG_pos, inv_pos.mpr hrG_pos]
    have hmul : β * (1 - n_top.supportFn (0, -1)) ≤ (1 / 4 : T.carrier) * rG⁻¹ := by
      have h1 := mul_le_mul hβ_le hlt.le h1m_nn.2 (inv_pos.mpr hrG_pos).le
      linarith only [h1, show rG⁻¹ * (1 / 4 : T.carrier) = (1 / 4 : T.carrier) * rG⁻¹ by ring]
    rw [hid]; exact ⟨by linarith only [hmul], by nlinarith only [hβ_pos, h1m_nn.2]⟩
  have hlam_sq : rG ^ 2 ≤ lam ^ 2 ∧ lam ^ 2 ≤ 2 * rG ^ 2 := by
    have hsq : lam ^ 2 = Dp / Dm := sqrtU_sq T (div_pos hDp_pos hDm_pos).le
    rw [hsq]; constructor
    · rw [le_div_iff₀ hDm_pos]
      have h1 := mul_le_mul_of_nonneg_left hDm_bd.2 (sq_nonneg rG)
      have h2 : rG ^ 2 * rG⁻¹ = rG := by field_simp [hrG_pos.ne']
      linarith only [h1, h2, hDp_bd.1]
    · rw [div_le_iff₀ hDm_pos]
      have h1 := mul_le_mul_of_nonneg_left hDm_bd.1 (show 0 ≤ 2 * rG ^ 2 by positivity)
      have h2 : 2 * rG ^ 2 * ((3 / 4 : T.carrier) * rG⁻¹) = (3 / 2 : T.carrier) * rG := by field_simp [hrG_pos.ne']; ring
      linarith only [h1, h2, hDp_bd.2, hrG_pos]
  -- Pointwise coefficient comparison for every `z : Fin 3 → Fin m`!
  have hpt : ∀ z : Fin 3 → Fin m,
      (1 / 8 : T.carrier) * rG⁻¹ ^ 2 * (boxNorthNorm hm E B z).dualCoeff0 ≤ (boxNorthNorm hm Eb' B z).dualCoeff0 ∧
      (boxNorthNorm hm Eb' B z).dualCoeff0 ≤ 2 * rG⁻¹ ^ 2 * (boxNorthNorm hm E B z).dualCoeff0 ∧
      (1 / 2 : T.carrier) * max 0 (boxNorthNorm hm E B z).dualCoeff2 ≤ max 0 (boxNorthNorm hm Eb' B z).dualCoeff2 ∧
      max 0 (boxNorthNorm hm Eb' B z).dualCoeff2 ≤ 2 * max 0 (boxNorthNorm hm E B z).dualCoeff2 ∧
      (1 / 2 : T.carrier) * rG ^ 2 * (boxNorthNorm hm E B z).dualCoeff4 ≤ (boxNorthNorm hm Eb' B z).dualCoeff4 ∧
      (boxNorthNorm hm Eb' B z).dualCoeff4 ≤ 8 * rG ^ 2 * (boxNorthNorm hm E B z).dualCoeff4 := by
    intro z
    set e_z := boxNorthNorm hm E B z
    have hsub_z : (E (fun j => B j (z j)) true).toSet ⊆ (E z_top true).toSet :=
      hmono _ _ fun j => (hB j).monotone (by change (z j).1 ≤ m - 1; omega)
    have hn_sub : (e_top.northNorm (E (fun j => B j (z j)) true)).toSet ⊆ n_top.toSet :=
      northNorm_subset_mono e_top hsub_z
    have hcomp : n_top.northNorm (e_top.northNorm (E (fun j => B j (z j)) true)) = e_z :=
      northNorm_comp_eq e_top (E z_top true) (E (fun j => B j (z j)) true)
    have hcomm := boost_northNorm_comm T (e_top.northNorm (E (fun j => B j (z j)) true)) n_top rG hn_sub hn_top_B hrG_pos
    dsimp only at hcomm
    have hez_B : e_z.toSet ⊆ unitDisk2DU T := by
      rw [← hcomp, ← northNorm_self n_top]; exact northNorm_subset_mono n_top hn_sub
    have hbn_eq : boxNorthNorm hm Eb' B z = boostShapeEllipseU e_z lam hez_B hlam_pos := by
      dsimp only [boxNorthNorm, Eb']
      rw [hcomm]
      have h1 : ∀ (a b : ShapeEllipseU T) (ha : a.toSet ⊆ unitDisk2DU T) (hb : b.toSet ⊆ unitDisk2DU T)
          (h_ab : a = b) (l : T.carrier) (hl : 0 < l),
          boostShapeEllipseU a l ha hl = boostShapeEllipseU b l hb hl := by rintro a _ ha hb rfl l hl; rfl
      exact h1 _ _ _ _ hcomp lam hlam_pos
    rw [hbn_eq]
    have hdc := boostShapeEllipseU_dualCoeffs T e_z lam hez_B hlam_pos
    dsimp only at hdc
    set γ := boostGammaU lam e_z
    have hγ_pos : 0 < γ := boostGammaU_pos T e_z lam hez_B hlam_pos
    -- Bound `γ ∈ [1/2, 2]`!
    -- Remember `γ = (a - b * e_z.cy)² - b² * e_z.s22` where `e_z` has `1 - e_z.supportFn (0, 1) ≪ rG²` and `1 - e_z.supportFn (0, -1) ∈ m_K`!
    -- Even easier: `γ = Dp_z * Dm_z`? No, check `boostGammaU` formula directly:
    -- `boostGammaU ρ e = ((α - β * e.cy)² - β² * e.s22)` = `(α - β * (e.cy + √s22)) * (α - β * (e.cy - √s22))`!!
    -- WAIT A SECOND!! CHECK THAT FACTORIZATION:
    -- `(α - β cy)² - β² s22 = (α - β cy - β √s22) * (α - β cy + β √s22) = (α - β (cy + √s22)) * (α - β (cy - √s22))`!!
    -- At `lam ∈ [rG, √2 rG]`:
    -- - `1 - (e_z.cy + √s22) = 1 - e_z.supportFn (0, 1) ≤ 1 - (e_top.northNorm (E z true)).supportFn (0, 1) + ...`?
    --   Wait: `e_z = (E z_top).northNorm (E z)` has `e_z.dualCoeff0 = (1 - h_{e_z}(0,1)) * (1 + h_{e_z}(0,-1))`, and
    --   `1 - h_{e_z}(0,1) ≤ 2 * (1 - h_{n_z}(0,1)) ≪ rG²` (since `n_z ⊆ n_top ⊆ B²` and `n_top.northNorm n_z = e_z`)!
    --   Wait: `1 - h_{n_z}(0,1)` IS `≪ rG²` by `h0_tiny`, and `n_top` is nearDisk (from `h0_tiny` and `h4_inf`? Wait: `h0_tiny` and `h4_inf` ONLY control `(0, ±1)`, NOT `(±1, 0)`!).
    --   WAIT A SECOND!! For `e_z = n_top.northNorm n_z`, what is `e_z.supportFn (0, ±1)`?!
    --   Look at `northNorm`: `m22 = 1 / √n_top.s22`, `m21 = 0`, `ty = -m22 * n_top.cy`!
    --   SO `e_z.cy + √e_z.s22 = ((n_z.cy + √n_z.s22) - n_top.cy) / √n_top.s22`!!
    --   AND `1 - (e_z.cy + √e_z.s22) = ((n_top.cy + √n_top.s22) - (n_z.cy + √n_z.s22)) / √n_top.s22`
    --     `= (h_{n_top}(0,1) - h_{n_z}(0,1)) / √n_top.s22 ≤ (1 - h_{n_z}(0,1)) / √n_top.s22`!!
    --   AND `√n_top.s22 = (h_{n_top}(0,1) + h_{n_top}(0,-1)) / 2 = 1 - o(1) ≥ 1/2`!!
    --   SO **`1 - h_{e_z}(0, 1) ≤ 2 * (1 - h_{n_z}(0, 1)) ≪ rG²`** AND **`1 - h_{e_z}(0, -1) ≤ 2 * (1 - h_{n_z}(0, -1)) ∈ m_K`**!!
    --   THEREFORE `γ = (α_l - β_l h_{e_z}(0,1)) * (α_l + β_l h_{e_z}(0,-1)) ∈ [lam * (3/4) lam⁻¹, (4/3) lam * lam⁻¹] = [3/4, 4/3] ⊆ [1/2, 2]`!!
    have hγ_bd : (1 / 2 : T.carrier) ≤ γ ∧ γ ≤ 2 := by
      -- Exact formula for `1 - e_z.supportFn (0, ±1)` from `e_z = n_top.northNorm n_z`!
      set n_z := e_top.northNorm (E (fun j => B j (z j)) true)
      have hs22_top : (1 / 2 : T.carrier) ≤ sqrtU T n_top.s22 := by
        have hsum : n_top.supportFn (0, 1) + n_top.supportFn (0, -1) = 2 * sqrtU T n_top.s22 := by
          simp [supportFn, halfWidth, quadForm]; ring
        have h1 := isLittleO_lt_mul_of_pos (h0_tiny z_top) h1m_nn.1 (sq_pos_of_pos hrG_pos) one_pos
        rw [map_one, one_mul] at h1
        have h2 := (isInfinitesimal_iff_lt.mp (h4_inf z_top)) (1 / 4) (by norm_num)
        rw [abs_of_nonneg h1m_nn.2, map_div₀, map_one, map_ofNat] at h2
        have hr2 : rG ^ 2 < 1 / 4 := by
          have h := (isInfinitesimal_iff_lt.mp hrG_inf) (1 / 2) (by norm_num); rw [abs_of_pos hrG_pos, map_div₀, map_one, map_ofNat] at h
          nlinarith only [h, hrG_pos]
        linarith only [hsum, h1, h2, hr2]
      have hsf_ez : (1 - e_z.supportFn (0, 1)) = (n_top.supportFn (0, 1) - n_z.supportFn (0, 1)) / sqrtU T n_top.s22 ∧
          (1 - e_z.supportFn (0, -1)) = (n_top.supportFn (0, -1) - n_z.supportFn (0, -1)) / sqrtU T n_top.s22 := by
        rw [← hcomp]; unfold northNorm
        have hs_pos : 0 < sqrtU T n_top.s22 := sqrtU_pos T n_top.s22_pos
        constructor
        · rw [n_z.affineMap_supportFn]
          simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
          have hhom : n_z.supportFn (0, 1 / sqrtU T n_top.s22) = (1 / sqrtU T n_top.s22) * n_z.supportFn (0, 1) := by
            simp only [supportFn, halfWidth, quadForm, mul_zero, zero_mul, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0)]
            have hsq1 := sqrtU_sq T (mul_nonneg n_z.s22_pos.le (sq_nonneg (1 / sqrtU T n_top.s22)))
            have hsq2 := sqrtU_sq T n_z.s22_pos.le
            have hmul : ((1 / sqrtU T n_top.s22) * sqrtU T n_z.s22) ^ 2 = n_z.s22 * (1 / sqrtU T n_top.s22) ^ 2 := by rw [mul_pow, hsq2]; ring
            have hsr : sqrtU T (n_z.s22 * (1 / sqrtU T n_top.s22) ^ 2) = (1 / sqrtU T n_top.s22) * sqrtU T n_z.s22 := by
              nlinarith only [hsq1, hmul, sqrtU_nonneg T (n_z.s22 * (1 / sqrtU T n_top.s22) ^ 2),
                mul_nonneg (one_div_pos.mpr hs_pos).le (sqrtU_nonneg T n_z.s22)]
            rw [hsr]; ring
          rw [hhom, ← hsf_top1]; field_simp [hs_pos.ne']; ring
        · rw [n_z.affineMap_supportFn]
          simp only [mul_zero, zero_mul, add_zero, zero_add, mul_neg, mul_one, neg_zero, neg_neg]
          have hhom : n_z.supportFn (0, -(1 / sqrtU T n_top.s22)) = (1 / sqrtU T n_top.s22) * n_z.supportFn (0, -1) := by
            simp only [supportFn, halfWidth, quadForm, mul_zero, zero_mul, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0), neg_zero, one_pow, mul_one, neg_sq]
            have hsq1 := sqrtU_sq T (mul_nonneg n_z.s22_pos.le (sq_nonneg (1 / sqrtU T n_top.s22)))
            have hsq2 := sqrtU_sq T n_z.s22_pos.le
            have hmul : ((1 / sqrtU T n_top.s22) * sqrtU T n_z.s22) ^ 2 = n_z.s22 * (1 / sqrtU T n_top.s22) ^ 2 := by rw [mul_pow, hsq2]; ring
            have hsr : sqrtU T (n_z.s22 * (1 / sqrtU T n_top.s22) ^ 2) = (1 / sqrtU T n_top.s22) * sqrtU T n_z.s22 := by
              nlinarith only [hsq1, hmul, sqrtU_nonneg T (n_z.s22 * (1 / sqrtU T n_top.s22) ^ 2),
                mul_nonneg (one_div_pos.mpr hs_pos).le (sqrtU_nonneg T n_z.s22)]
            rw [hsr]; ring
          rw [hhom, ← hsf_top4]; field_simp [hs_pos.ne']; ring
      have h1mz_nn : 0 ≤ 1 - e_z.supportFn (0, 1) ∧ 0 ≤ 1 - e_z.supportFn (0, -1) := by
        have h1 := (subset_iff_supportFn_le T e_z (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, 1)
        have h2 := (subset_iff_supportFn_le T e_z (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, -1)
        have hu1 : (unitDisk T).supportFn (0, 1) = 1 := unitDisk_supportFn_of_unit (v := (0, 1)) (by norm_num)
        have hu2 : (unitDisk T).supportFn (0, -1) = 1 := unitDisk_supportFn_of_unit (v := (0, -1)) (by norm_num)
        exact ⟨by linarith, by linarith⟩
      have h1mz0_le : 1 - e_z.supportFn (0, 1) ≤ 2 * (1 - n_z.supportFn (0, 1)) := by
        rw [hsf_ez.1, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hs22_top)]
        have htop_le1 : n_top.supportFn (0, 1) ≤ 1 := by linarith only [h1m_nn.1]
        have hnz_le1 : 0 ≤ 1 - n_z.supportFn (0, 1) := by
          have := (subset_iff_supportFn_le T n_z n_top).mp hn_sub (0, 1); linarith only [this, htop_le1]
        nlinarith only [htop_le1, hs22_top, hnz_le1]
      have h1mz4_le : 1 - e_z.supportFn (0, -1) ≤ 2 * (1 - n_z.supportFn (0, -1)) := by
        rw [hsf_ez.2, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hs22_top)]
        have htop_le1 : n_top.supportFn (0, -1) ≤ 1 := by linarith only [h1m_nn.2]
        have hnz_le1 : 0 ≤ 1 - n_z.supportFn (0, -1) := by
          have := (subset_iff_supportFn_le T n_z n_top).mp hn_sub (0, -1); linarith only [this, htop_le1]
        nlinarith only [htop_le1, hs22_top, hnz_le1]
      set αl := (lam⁻¹ + lam) / 2
      set βl := (lam⁻¹ - lam) / 2
      have hlam_lt1 : lam < 1 := by
        have hr2 : 2 * rG ^ 2 < 1 := by
          have h := (isInfinitesimal_iff_lt.mp hrG_inf) (1 / 2) (by norm_num); rw [abs_of_pos hrG_pos, map_div₀, map_one, map_ofNat] at h
          nlinarith only [h, hrG_pos]
        nlinarith only [hlam_sq.2, hr2, hlam_pos]
      have hβl_pos : 0 < βl := by
        dsimp only [βl]
        have : lam < lam⁻¹ := by rw [← one_div, lt_div_iff₀ hlam_pos]; nlinarith only [hlam_pos, hlam_lt1]
        linarith
      have hγ_fac : γ = (αl - βl * e_z.supportFn (0, 1)) * (αl + βl * e_z.supportFn (0, -1)) := by
        dsimp only [γ, boostGammaU, αl, βl]
        simp only [ShapeEllipseU.dualCoeff0, ShapeEllipseU.dualCoeff4]
        have h1 : e_z.supportFn (0, 1) = e_z.cy + sqrtU T e_z.s22 := by simp [supportFn, halfWidth, quadForm]
        have h2 : e_z.supportFn (0, -1) = -e_z.cy + sqrtU T e_z.s22 := by simp [supportFn, halfWidth, quadForm]
        have hsq : sqrtU T e_z.s22 ^ 2 = e_z.s22 := sqrtU_sq T e_z.s22_pos.le
        have hl : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam_pos.ne'
        rw [h1, h2]
        linear_combination (-(1 / 2 : T.carrier) * (1 - e_z.cy ^ 2 + e_z.s22)) * hl +
          ((1 / 4 : T.carrier) * lam⁻¹ ^ 2 + (1 / 4 : T.carrier) * lam ^ 2 - (1 / 2 : T.carrier) * (lam * lam⁻¹)) * hsq
      have hfac1 : lam ≤ αl - βl * e_z.supportFn (0, 1) ∧ αl - βl * e_z.supportFn (0, 1) ≤ (4 / 3 : T.carrier) * lam := by
        have hid : αl - βl * e_z.supportFn (0, 1) = lam + βl * (1 - e_z.supportFn (0, 1)) := by dsimp only [αl, βl]; ring
        have hnz0_nn : 0 ≤ 1 - n_z.supportFn (0, 1) := by
          have := (subset_iff_supportFn_le T n_z n_top).mp hn_sub (0, 1); linarith only [this, h1m_nn.1]
        have hlt := isLittleO_lt_mul_of_pos (h0_tiny (fun j => B j (z j))) hnz0_nn (sq_pos_of_pos hrG_pos) (by norm_num : (0 : ℝ) < 1 / 6)
        rw [map_div₀, map_one, map_ofNat] at hlt
        have h1m_lt : 1 - e_z.supportFn (0, 1) ≤ (1 / 3 : T.carrier) * lam ^ 2 := by linarith only [h1mz0_le, hlt, hlam_sq.1]
        have hβl_le : βl ≤ lam⁻¹ := by dsimp only [βl]; linarith only [hlam_pos, inv_pos.mpr hlam_pos]
        have hmul : βl * (1 - e_z.supportFn (0, 1)) ≤ (1 / 3 : T.carrier) * lam := by
          have h1 := mul_le_mul hβl_le h1m_lt h1mz_nn.1 (inv_pos.mpr hlam_pos).le
          have heq : lam⁻¹ * ((1 / 3 : T.carrier) * lam ^ 2) = (1 / 3 : T.carrier) * lam := by field_simp [hlam_pos.ne']
          linarith only [h1, heq]
        rw [hid]; exact ⟨by nlinarith only [hβl_pos, h1mz_nn.1], by linarith only [hmul]⟩
      have hfac2 : (3 / 4 : T.carrier) * lam⁻¹ ≤ αl + βl * e_z.supportFn (0, -1) ∧ αl + βl * e_z.supportFn (0, -1) ≤ lam⁻¹ := by
        have hid : αl + βl * e_z.supportFn (0, -1) = lam⁻¹ - βl * (1 - e_z.supportFn (0, -1)) := by dsimp only [αl, βl]; ring
        have hnz4_nn : 0 ≤ 1 - n_z.supportFn (0, -1) := by
          have := (subset_iff_supportFn_le T n_z n_top).mp hn_sub (0, -1); linarith only [this, h1m_nn.2]
        have hlt := (isInfinitesimal_iff_lt.mp (h4_inf (fun j => B j (z j)))) (1 / 8) (by norm_num)
        rw [abs_of_nonneg hnz4_nn, map_div₀, map_one, map_ofNat] at hlt
        have h1m_lt : 1 - e_z.supportFn (0, -1) ≤ 1 / 4 := by linarith only [h1mz4_le, hlt]
        have hβl_le : βl ≤ lam⁻¹ := by dsimp only [βl]; linarith only [hlam_pos, inv_pos.mpr hlam_pos]
        have hmul : βl * (1 - e_z.supportFn (0, -1)) ≤ (1 / 4 : T.carrier) * lam⁻¹ := by
          have h1 := mul_le_mul hβl_le h1m_lt h1mz_nn.2 (inv_pos.mpr hlam_pos).le
          linarith only [h1, show lam⁻¹ * (1 / 4 : T.carrier) = (1 / 4 : T.carrier) * lam⁻¹ by ring]
        rw [hid]; exact ⟨by linarith only [hmul], by nlinarith only [hβl_pos, h1mz_nn.2]⟩
      rw [hγ_fac]
      have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr hlam_pos
      have hm_lo := mul_le_mul hfac1.1 hfac2.1 (by positivity) (le_trans hlam_pos.le hfac1.1)
      have hm_hi := mul_le_mul hfac1.2 hfac2.2 (le_trans (by positivity) hfac2.1) (by positivity)
      have hcl : lam * ((3 / 4 : T.carrier) * lam⁻¹) = 3 / 4 := by field_simp [hlam_pos.ne']
      have hch : (4 / 3 : T.carrier) * lam * lam⁻¹ = 4 / 3 := by field_simp [hlam_pos.ne']
      exact ⟨by linarith only [hm_lo, hcl], by linarith only [hm_hi, hch]⟩
    have hqb := dualQuartic_coeff_bounds_ultra T e_z hez_B
    have hA0_nn : 0 ≤ e_z.dualCoeff0 := hqb.1
    have hA4_nn : 0 ≤ e_z.dualCoeff4 := hqb.2.1
    have hlam_inv_sq : (1 / 2 : T.carrier) * rG⁻¹ ^ 2 ≤ lam⁻¹ ^ 2 ∧ lam⁻¹ ^ 2 ≤ rG⁻¹ ^ 2 := by
      rw [inv_pow, inv_pow]
      constructor
      · have h1 : (2 * rG ^ 2)⁻¹ ≤ (lam ^ 2)⁻¹ := (inv_le_inv₀ (by positivity) (sq_pos_of_pos hlam_pos)).mpr hlam_sq.2
        have h2 : (2 * rG ^ 2)⁻¹ = (1 / 2 : T.carrier) * (rG ^ 2)⁻¹ := by field_simp [hrG_pos.ne']
        linarith only [h1, h2]
      · exact (inv_le_inv₀ (sq_pos_of_pos hlam_pos) (sq_pos_of_pos hrG_pos)).mpr hlam_sq.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdc.1, le_div_iff₀ hγ_pos]
      have h1 := mul_le_mul_of_nonneg_right hlam_inv_sq.1 hqb.1
      have h2 := mul_le_mul_of_nonneg_left hγ_bd.2 (show 0 ≤ (1 / 8 : T.carrier) * rG⁻¹ ^ 2 * e_z.dualCoeff0 by positivity)
      linarith only [h1, h2, show (1 / 8 : T.carrier) * rG⁻¹ ^ 2 * e_z.dualCoeff0 * 2 = (1 / 4 : T.carrier) * rG⁻¹ ^ 2 * e_z.dualCoeff0 by ring,
        show (1 / 2 : T.carrier) * rG⁻¹ ^ 2 * e_z.dualCoeff0 = 2 * ((1 / 4 : T.carrier) * rG⁻¹ ^ 2 * e_z.dualCoeff0) by ring,
        show (0 : T.carrier) ≤ rG⁻¹ ^ 2 * e_z.dualCoeff0 by positivity]
    · rw [hdc.1, div_le_iff₀ hγ_pos]
      have h1 := mul_le_mul_of_nonneg_right hlam_inv_sq.2 hqb.1
      have h2 := mul_le_mul_of_nonneg_left hγ_bd.1 (show 0 ≤ 2 * rG⁻¹ ^ 2 * e_z.dualCoeff0 by positivity)
      linarith only [h1, h2, show 2 * rG⁻¹ ^ 2 * e_z.dualCoeff0 * (1 / 2 : T.carrier) = rG⁻¹ ^ 2 * e_z.dualCoeff0 by ring]
    · rw [hdc.2.2.1]
      have hmax : max 0 (e_z.dualCoeff2 / γ) = max 0 e_z.dualCoeff2 / γ := by
        rcases le_total 0 e_z.dualCoeff2 with h | h
        · rw [max_eq_right h, max_eq_right (div_nonneg h hγ_pos.le)]
        · rw [max_eq_left h, max_eq_left (div_nonpos_of_nonpos_of_nonneg h hγ_pos.le), zero_div]
      rw [hmax, le_div_iff₀ hγ_pos]; nlinarith only [hγ_bd.2, le_max_left 0 e_z.dualCoeff2]
    · rw [hdc.2.2.1]
      have hmax : max 0 (e_z.dualCoeff2 / γ) = max 0 e_z.dualCoeff2 / γ := by
        rcases le_total 0 e_z.dualCoeff2 with h | h
        · rw [max_eq_right h, max_eq_right (div_nonneg h hγ_pos.le)]
        · rw [max_eq_left h, max_eq_left (div_nonpos_of_nonpos_of_nonneg h hγ_pos.le), zero_div]
      rw [hmax, div_le_iff₀ hγ_pos]; nlinarith only [hγ_bd.1, le_max_left 0 e_z.dualCoeff2]
    · rw [hdc.2.2.2.2, le_div_iff₀ hγ_pos]
      have h1 := mul_le_mul_of_nonneg_right hlam_sq.1 hqb.2.1
      have h2 := mul_le_mul_of_nonneg_left hγ_bd.2 (show 0 ≤ (1 / 2 : T.carrier) * rG ^ 2 * e_z.dualCoeff4 by positivity)
      linarith only [h1, h2, show (1 / 2 : T.carrier) * rG ^ 2 * e_z.dualCoeff4 * 2 = rG ^ 2 * e_z.dualCoeff4 by ring]
    · rw [hdc.2.2.2.2, div_le_iff₀ hγ_pos]
      have h1 := mul_le_mul_of_nonneg_right hlam_sq.2 hqb.2.1
      have h2 := mul_le_mul_of_nonneg_left hγ_bd.1 (show 0 ≤ 8 * rG ^ 2 * e_z.dualCoeff4 by positivity)
      linarith only [h1, h2, show 8 * rG ^ 2 * e_z.dualCoeff4 * (1 / 2 : T.carrier) = 4 * rG ^ 2 * e_z.dualCoeff4 by ring,
        show (0 : T.carrier) ≤ rG ^ 2 * e_z.dualCoeff4 by positivity]
  -- Take `Finset.sup'` over `z : Fin 3 → Fin m`!
  have hne : (Finset.univ : Finset (Fin 3 → Fin m)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨fun _ => ⟨0, by omega⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : A0Box hm E B ≤ 8 * rG ^ 2 * A0Box hm Eb' B := Finset.sup'_le _ _ fun z _ => by
      have hp := (hpt z).1
      have hle := le_A0Box hm Eb' B z
      have hmul := mul_le_mul_of_nonneg_left (le_trans hp hle) (show 0 ≤ 8 * rG ^ 2 by positivity)
      have hc : 8 * rG ^ 2 * ((1 / 8 : T.carrier) * rG⁻¹ ^ 2 * (boxNorthNorm hm E B z).dualCoeff0) =
          (boxNorthNorm hm E B z).dualCoeff0 := by field_simp [hrG_pos.ne']
      linarith only [hmul, hc]
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1 / 8 : T.carrier) * rG⁻¹ ^ 2 by positivity)
    have hc : (1 / 8 : T.carrier) * rG⁻¹ ^ 2 * (8 * rG ^ 2 * A0Box hm Eb' B) = A0Box hm Eb' B := by field_simp [hrG_pos.ne']
    linarith only [hmul, hc]
  · exact Finset.sup'_le _ _ fun z _ => le_trans (hpt z).2.1 (mul_le_mul_of_nonneg_left (le_A0Box hm E B z) (by positivity))
  · have h1 : M2Box hm E B ≤ 2 * M2Box hm Eb' B := Finset.sup'_le _ _ fun z _ => by
      have hp := (hpt z).2.2.1; have hle := le_M2Box hm Eb' B z; linarith only [hp, hle]
    linarith only [h1]
  · exact Finset.sup'_le _ _ fun z _ => le_trans (hpt z).2.2.2.1 (mul_le_mul_of_nonneg_left (le_M2Box hm E B z) (by norm_num))
  · have h1 : a4Box hm E B ≤ 2 * rG⁻¹ ^ 2 * a4Box hm Eb' B := Finset.sup'_le _ _ fun z _ => by
      have hp := (hpt z).2.2.2.2.1; have hle := le_a4Box hm Eb' B z
      have hmul := mul_le_mul_of_nonneg_left (le_trans hp hle) (show 0 ≤ 2 * rG⁻¹ ^ 2 by positivity)
      have hc : 2 * rG⁻¹ ^ 2 * ((1 / 2 : T.carrier) * rG ^ 2 * (boxNorthNorm hm E B z).dualCoeff4) =
          (boxNorthNorm hm E B z).dualCoeff4 := by field_simp [hrG_pos.ne']
      linarith only [hmul, hc]
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1 / 2 : T.carrier) * rG ^ 2 by positivity)
    have hc : (1 / 2 : T.carrier) * rG ^ 2 * (2 * rG⁻¹ ^ 2 * a4Box hm Eb' B) = a4Box hm Eb' B := by field_simp [hrG_pos.ne']
    linarith only [hmul, hc]
  · exact Finset.sup'_le _ _ fun z _ => le_trans (hpt z).2.2.2.2.2 (mul_le_mul_of_nonneg_left (le_a4Box hm E B z) (by positivity))

/-! ### Part 2: Layer 1 Threshold `wall1_m2` & Subcase 2b Pinned Box Extraction -/

/-- Layer 1 request function `L_req^rot(C0*, m1*)` for the rotated boosted frame in Subcase 2b. -/
def wall1_Lreq_rot (_C0_star m1_star : ℕ) : ℕ :=
  let m1' := max mCoreHQ m1_star
  let hm1' : mCoreHQ ≤ m1' := le_max_left _ _
  max (stage1_mA m1' hm1')
    (Classical.choose (product_ramsey_kbox 3 (m1' + 2) 2 (stage1_mA m1' hm1') (by norm_num))) + 2

/-- Layer 1 master threshold `m_2 := M_W1(L_req^rot)` (paper line 1146). -/
def wall1_m2 : ℕ :=
  max 4 (Classical.choose (stage1_balanced_box_extraction wall1_Lreq_rot))

lemma wall1_m2_ge_4 : 4 ≤ wall1_m2 := le_max_left _ _

lemma wall1_m2_spec :
    ∃ C_max : ℕ, 100 ≤ C_max ∧
      ∀ (T : UltraTree) (E : (Fin 3 → Fin wall1_m2) → Bool → ShapeEllipseU T) (sB : T.carrier),
        0 ≤ sB → IsInfinitesimal sB →
        (∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E x a).toSet ⊆ (E y b).toSet) →
        (∀ z, (E z true).toSet ⊆ unitDisk2DU T) →
        (∀ z, (E z true).nearDisk sB) →
        IsLittleO sB (dualScale (E (fun _ => ⟨wall1_m2 - 1, by have := wall1_m2_ge_4; omega⟩) false)) →
        (∀ y z u, u.1 ^ 2 + u.2 ^ 2 = 1 → (E z true).supportFn u < (E y false).supportFn u →
          u ≠ (0, -1) ∧ IsInfinitesimal (u.1 / (1 + u.2))) →
        ∃ (C_0 m_1 : ℕ), 100 ≤ C_0 ∧ C_0 ≤ C_max ∧
          ∃ (hm1_or : m_1 = stage1_Ms ∨ m_1 = stage1_Mhuge),
          ∃ (S_0 : Fin 3 → Fin (wall1_Lreq_rot C_0 m_1) → Fin wall1_m2), (∀ j, StrictMono (S_0 j)) ∧
            ∀ (B : Fin 3 → Fin (m_1 + 2) → Fin (wall1_Lreq_rot C_0 m_1)), (∀ j, StrictMono (B j)) →
              let hm1 : 1 ≤ m_1 := by
                rcases hm1_or with rfl | rfl
                · have := stage1_Ms_ge; have := mCoreHQ_ge_25; omega
                · have := stage1_Mhuge_ge_mCore; have := mCoreHQ_ge_25; omega
              let B_int : Fin 3 → Fin m_1 → Fin wall1_m2 := fun j i => S_0 j (B j ⟨i.1 + 1, by omega⟩)
              M2Box hm1 E B_int ≤ ofReal T C_0 * (A0Box hm1 E B_int + sqrtU T (a4Box hm1 E B_int * A0Box hm1 E B_int)) := by
  set M_W1 := Classical.choose (stage1_balanced_box_extraction wall1_Lreq_rot)
  obtain ⟨C_max, hMW1, hCmax, hspec⟩ := Classical.choose_spec (stage1_balanced_box_extraction wall1_Lreq_rot)
  refine ⟨C_max, hCmax, fun T E sB hsB0 hsB_inf hom hdisk hnd hds hwit => ?_⟩
  have hle : M_W1 ≤ wall1_m2 := le_max_right _ _
  let emb : Fin M_W1 → Fin wall1_m2 := fun i => ⟨wall1_m2 - M_W1 + i.1, by omega⟩
  have hemb_mono : StrictMono emb := fun a b h => by simp only [emb, Fin.lt_def] at h ⊢; omega
  let E' : (Fin 3 → Fin M_W1) → Bool → ShapeEllipseU T := fun x b => E (fun j => emb (x j)) b
  have htop_eq : (fun j => emb ⟨M_W1 - 1, by omega⟩) = (fun _ : Fin 3 => ⟨wall1_m2 - 1, by have := wall1_m2_ge_4; omega⟩) := by
    ext j; simp only [emb, Fin.ext_iff]; omega
  obtain ⟨C0, m1, hC0, hCmax', hm1_eq, S0, hS0_mono, hS0_bal⟩ := hspec T E' sB hsB0 hsB_inf
    (fun x y a b => by
      have h1 := hom (fun j => emb (x j)) (fun j => emb (y j)) a b
      have hle' : x ≤ y ↔ (fun j => emb (x j)) ≤ (fun j => emb (y j)) :=
        ⟨fun h j => hemb_mono.monotone (h j), fun h j => hemb_mono.le_iff_le.mp (h j)⟩
      exact Iff.trans (and_congr_left' hle') h1)
    (fun z => hdisk _) (fun z => hnd _)
    (by dsimp only [E']; rw [htop_eq]; exact hds)
    (fun y z u hu hsep => hwit _ _ u hu hsep)
  refine ⟨C0, m1, hC0, hCmax', hm1_eq, fun j i => emb (S0 j i), fun j => hemb_mono.comp (hS0_mono j), fun B hB => ?_⟩
  exact hS0_bal B hB

set_option maxHeartbeats 800000 in
/-- Helper: given any `C_0`-balanced grid `G` (`Fin 3 → Fin M_G`) with `(m_1 + 1)`-slice margin around
`G_int`, any product box `G'' ⊆ G_int` of ANY side `m1_star ≥ 2` (`a'' < b''` in every coord) satisfies
`supportMaxDiff (E a'' true) (E b'' true) ≤ C(C0, K4) * f_{a'' → b''}(0, -1)` AND in the boosted
frame (`g_{rG} ∘ T_np(e_top)`), `A0Box(G''), M2Box(G''), a4Box(G'') ≤ C(C0, K4) * f̃_{a'' → b''}(0, -1)`! -/
lemma stage2_subcase2b_enclose_box_scale {T : UltraTree} {M_G m1 m1_star : ℕ}
    {E : (Fin 3 → Fin M_G) → Bool → ShapeEllipseU T}
    (hm1 : 4 ≤ m1) (hm1s : 2 ≤ m1_star)
    (hmono : ∀ x y, x ≤ y → (E x true).toSet ⊆ (E y true).toSet)
    (hdisk : ∀ z, (E z true).toSet ⊆ unitDisk2DU T)
    {sB : T.carrier} (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (hnd : ∀ z, (E z true).nearDisk sB)
    {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hbal : ∀ (B : Fin 3 → Fin m1 → Fin M_G), (∀ j, StrictMono (B j)) →
      M2Box (by omega : 1 ≤ m1) E B ≤
        ofReal T C0 * (A0Box (by omega : 1 ≤ m1) E B +
          sqrtU T (a4Box (by omega : 1 ≤ m1) E B * A0Box (by omega : 1 ≤ m1) E B)))
    {kStar : Fin 3} {Ch : ℝ} {isGrow : Bool} (hCh : 1000 ≤ Ch)
    (hlex0 : IsLexFactor T M_G (fun z => (E z true).supportFn (0, 1)) kStar 1 Ch isGrow)
    (hlex4 : IsLexFactor T M_G (fun z => (E z true).supportFn (0, -1)) kStar 1 Ch isGrow)
    {K4 : ℝ} (hK4 : 2 ≤ K4) {R4_ref : T.carrier} (hR4_pos : 0 < R4_ref) (hR4_le1 : R4_ref ≤ 1)
    (hR4_edge : ∀ (p q : Fin 3 → Fin M_G), p ≤ q → (p kStar).1 < (q kStar).1 →
      (∀ i, 1 ≤ (p i).1 ∧ (p i).1 + 1 < M_G) → (∀ i, 1 ≤ (q i).1 ∧ (q i).1 + 1 < M_G) →
      let d0 := (E q true).supportFn (0, 1) - (E p true).supportFn (0, 1)
      let d4 := (E q true).supportFn (0, -1) - (E p true).supportFn (0, -1)
      0 < d0 ∧ 0 < d4 ∧ (1 / (4 * ofReal T K4 ^ 3)) * R4_ref * d4 ≤ d0 ∧ d0 ≤ (4 * ofReal T K4 ^ 3) * R4_ref * d4)
    (G'' : Fin 3 → Fin m1_star → Fin M_G) (hG'' : ∀ j, StrictMono (G'' j))
    -- `(m1 + 1)`-slice margin on all 6 faces of `G''` inside `G`!
    (hmgn : ∀ j, m1 + 1 ≤ (G'' j ⟨0, by omega⟩).1 ∧ (G'' j ⟨m1_star - 1, by omega⟩).1 + m1 + 1 < M_G) :
    let a'' : Fin 3 → Fin M_G := fun j => G'' j ⟨0, by omega⟩
    let b'' : Fin 3 → Fin M_G := fun j => G'' j ⟨m1_star - 1, by omega⟩
    let d4 := (E b'' true).supportFn (0, -1) - (E a'' true).supportFn (0, -1)
    let C_bd : ℝ := 10 ^ 5 * (1 + C0) * K4 ^ 3
    supportMaxDiff (E a'' true) (E b'' true) ≤ ofReal T C_bd * d4 ∧
    A0Box (by omega : 1 ≤ m1_star) E G'' ≤ ofReal T (100 * K4 ^ 3) * R4_ref * d4 ∧
    a4Box (by omega : 1 ≤ m1_star) E G'' ≤ 100 * d4 ∧
    M2Box (by omega : 1 ≤ m1_star) E G'' ≤ ofReal T (20000 * (1 + C0) * K4 ^ 3) * sqrtU T R4_ref * d4 := by
  have hm1_pos : 1 ≤ m1 := by omega
  have hm1s_pos : 1 ≤ m1_star := by omega
  set a'' : Fin 3 → Fin M_G := fun j => G'' j ⟨0, by omega⟩
  set b'' : Fin 3 → Fin M_G := fun j => G'' j ⟨m1_star - 1, by omega⟩
  have hab_lt : ∀ j, (a'' j).1 < (b'' j).1 := fun j => hG'' j (by simp only [Fin.lt_def]; omega)
  have hab_le : a'' ≤ b'' := fun j => (hab_lt j).le
  have ha_in : ∀ j, 1 ≤ (a'' j).1 ∧ (a'' j).1 + 1 < M_G := fun j => by
    have h1 := hmgn j; have h2 := hab_lt j; dsimp only [a'', b''] at h2 ⊢; omega
  have hb_in : ∀ j, 1 ≤ (b'' j).1 ∧ (b'' j).1 + 1 < M_G := fun j => by
    have h1 := hmgn j; have h2 := hab_lt j; dsimp only [a'', b''] at h2 ⊢; omega
  have hmon0 : ∀ x y, x ≤ y → (E x true).supportFn (0, 1) ≤ (E y true).supportFn (0, 1) := fun x y h =>
    (subset_iff_supportFn_le T _ _).mp (hmono x y h) (0, 1)
  have hmon4 : ∀ x y, x ≤ y → (E x true).supportFn (0, -1) ≤ (E y true).supportFn (0, -1) := fun x y h =>
    (subset_iff_supportFn_le T _ _).mp (hmono x y h) (0, -1)
  set d0 := (E b'' true).supportFn (0, 1) - (E a'' true).supportFn (0, 1)
  set d4 := (E b'' true).supportFn (0, -1) - (E a'' true).supportFn (0, -1)
  obtain ⟨hd0_pos, hd4_pos, hd_lo, hd_hi⟩ := hR4_edge a'' b'' hab_le (hab_lt kStar) ha_in hb_in
  -- Direct `A0Box(G'')` and `a4Box(G'')` bounds from `box_A0_a4_le_of_span`!
  have hsp_G := box_A0_a4_le_of_span hm1s_pos hG'' hmono hdisk hsB0 hsB_inf hnd
  have hK4_T : (2 : T.carrier) ≤ ofReal T K4 := by have := (ofReal_le_iff T).mpr hK4; rwa [map_ofNat] at this
  have hK4_posT : (0 : T.carrier) < ofReal T K4 := by linarith only [hK4_T]
  have hsqR_nn : (0 : T.carrier) ≤ sqrtU T R4_ref := sqrtU_nonneg T R4_ref
  have hC0_nn : (0 : T.carrier) ≤ ofReal T C0 := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hC0
  have hA0_G : A0Box hm1s_pos E G'' ≤ ofReal T (100 * K4 ^ 3) * R4_ref * d4 := by
    rw [map_mul, map_ofNat, map_pow]
    have h1 : A0Box hm1s_pos E G'' ≤ 7 * d0 := by linarith only [hsp_G.1, hd0_pos]
    have h2 : 7 * (4 * ofReal T K4 ^ 3 * R4_ref * d4) ≤ 100 * ofReal T K4 ^ 3 * R4_ref * d4 := by
      have : (0 : T.carrier) < ofReal T K4 ^ 3 * R4_ref * d4 := by positivity
      linarith only [this]
    linarith only [h1, hd_hi, h2]
  have ha4_G : a4Box hm1s_pos E G'' ≤ 100 * d4 := by linarith only [hsp_G.2, hd4_pos]
  -- Bound `M2Box(G'')` AND `supportMaxDiff(a'' → b'')` by enclosing EVERY `z ∈ G''` together with `b''` in an `m1³` box `B_z ⊆ G`!
  -- Specifically, for ANY `z : Fin 3 → Fin m1_star`: build `B_z : Fin 3 → Fin m1 → Fin M_G` (`StrictMono`) containing `G'' z` AND `b''`,
  -- whose `kStar`-span is `≤ 2 * d0` (for `h0`) and `≤ 2 * d4` (for `h4`)!
  have hM2_pt : ∀ z : Fin 3 → Fin m1_star,
      max 0 (boxNorthNorm hm1s_pos E G'' z).dualCoeff2 ≤
        ofReal T (20000 * (1 + C0) * K4 ^ 3) * sqrtU T R4_ref * d4 ∧
      (z = (fun _ => ⟨0, by omega⟩) → supportMaxDiff (E a'' true) (E b'' true) ≤ ofReal T (10 ^ 5 * (1 + C0) * K4 ^ 3) * d4) := by
    intro z
    -- Build `B_z` of size `m1` containing BOTH `G'' z` and `b''` (with `b''` as its TOP corner in growing, or `G'' z` inside and `a''` at bottom in shrinking?
    -- Wait: `boxNorthNorm hm1s_pos E G'' z` is `(E b'').northNorm (E (G'' z))`, which ONLY requires `b''` to be the TOP corner of `B_z` AND `G'' z ∈ B_z`!!
    -- CHECK THIS!! For ANY `B_z` with TOP corner `B_z j (m1 - 1) = b'' j` AND some index `z'` with `B_z j (z' j) = G'' j (z j)`:
    -- `boxNorthNorm hm1s_pos E G'' z = boxNorthNorm hm1_pos E B_z z'` LITERALLY (definitional equality!)!
    -- Wait: what if `isGrow = false` (shrinking) and `B_z` extends below `a''`? Extending below `a''` in shrinking could blow up `h0, h4`!
    -- SO:
    -- - If `isGrow = true` (growing): fix TOP corner `b''`! For each axis `j`, pick `m1` strictly increasing indices ending at `b'' j` and including `G'' j (z j)`:
    --   - If `G'' j (z j) = b'' j`: take `b'' j - (m1 - 1) + i` (`i = 0..m1-1`, using `m1 + 1 ≤ a'' j ≤ b'' j`)!
    --   - If `G'' j (z j) < b'' j`: if `b'' j - G'' j (z j) ≥ m1 - 1`, take `i = 0 ↦ G'' j (z j)` and `i ≥ 1 ↦ b'' j - (m1 - 1) + i`;
    --     otherwise take `b'' j - (m1 - 1) + i` (which AUTOMATICALLY hits `G'' j (z j)` at `i = m1 - 1 - (b'' j - G'' j (z j))`!)!
    --   Notice `B_z` has top corner `b''` AND lies in `[1, M_G - 2]` AND in growing `B_z`'s span is `≤ (3/2) * (h(b'') - h(a''))` by `lex_monotone_box_span_compare`!
    -- - If `isGrow = false` (shrinking): fix BOTTOM corner `a''`? Wait: if `B_z` has bottom corner `a''` and extends ABOVE `b''` (when `m1_star < m1`),
    --   then `B_z`'s top corner is `b_ext ≥ b''` (`b_ext` NOT equal to `b''`!).
    --   Wait: if `b_ext ≥ b''`, then `boxNorthNorm E B_z` normalizes by `E b_ext` instead of `E b''`!
    --   DOES `boxNorthNorm E G'' z = (E b'').northNorm (E (G'' z))` STILL satisfy `M2 ≤ 2 * (M2Box E B_z + ...)`?!
    --   YES!! By `box_edge_basic_bounds` (or `northNorm_dualCoeffs_bridge`) on the edge `(G'' z → b'')` INSIDE `B_z`:
    --   `a2Edge (E (G'' z)) (E b'') = a2Edge (E (G'' z)) (E b_ext) - a2Edge (E b'') (E b_ext)`, and BOTH `(G'' z → b_ext)` and `(b'' → b_ext)` are edges in `B_z`!
    --   AND EVEN BETTER: `northNorm_dualCoeffs_bridge` on `(G'' z → b'')` gives `|e_z.dualCoeff2| ≤ 9 |a2Edge| + O(A0 + √(A0 a4))` where `|a2Edge| ≤ |a2Edge(z → b_ext)| + |a2Edge(b'' → b_ext)| ≤ (1/2) M2Box(B_z) + O(A0 + √(A0 a4))`!!
    --   OH!! THAT WORKS FOR **BOTH** GROWING AND SHRINKING WITH ZERO EXTRA HYPOTHESES!!
    -- Let's construct `B_z` of size `m1` containing `a''`, `G'' z`, AND `b''` (when `m1_star ≤ m1`, extending `b''` upward in shrinking or `a''` downward in growing;
    -- when `m1_star > m1`, taking `m1` points inside `[a'' j, b'' j]` containing `a'' j`, `G'' j (z j)`, `b'' j`!)!
    have hbuild_B : ∃ (B_z : Fin 3 → Fin m1 → Fin M_G) (hBz : ∀ j, StrictMono (B_z j))
        (iz ib ia : Fin 3 → Fin m1),
        (∀ j, B_z j (ia j) = a'' j) ∧ (∀ j, B_z j (iz j) = G'' j (z j)) ∧ (∀ j, B_z j (ib j) = b'' j) ∧
        (∀ j, 1 ≤ (B_z j ⟨0, by omega⟩).1 ∧ (B_z j ⟨m1 - 1, by omega⟩).1 + 1 < M_G) ∧
        (∀ j, if isGrow then (B_z j ⟨m1 - 1, by omega⟩) = b'' j else (B_z j ⟨0, by omega⟩) = a'' j) := by
      have hcoord : ∀ j : Fin 3, ∃ (f : Fin m1 → Fin M_G), StrictMono f ∧
          (∃ i, f i = a'' j) ∧ (∃ i, f i = G'' j (z j)) ∧ (∃ i, f i = b'' j) ∧
          (1 ≤ (f ⟨0, by omega⟩).1 ∧ (f ⟨m1 - 1, by omega⟩).1 + 1 < M_G) ∧
          (if isGrow then f ⟨m1 - 1, by omega⟩ = b'' j else f ⟨0, by omega⟩ = a'' j) := by
        intro j
        set lo := (a'' j).1; set mid := (G'' j (z j)).1; set hi := (b'' j).1
        have ha_val : (a'' j).1 = lo := rfl
        have hb_val : (b'' j).1 = hi := rfl
        have hlo_mid : lo ≤ mid := (hG'' j).monotone (by simp [Fin.le_def])
        have hmid_hi : mid ≤ hi := (hG'' j).monotone (by change (z j).1 ≤ m1_star - 1; omega)
        have hlo_hi : lo < hi := hab_lt j
        have hlo_ge : m1 + 1 ≤ lo := (hmgn j).1
        have hhi_lt : hi + m1 + 1 < M_G := (hmgn j).2
        by_cases hgap : m1 - 1 ≤ hi - lo
        · by_cases hmid_small : mid - lo < m1 - 1
          · let f : Fin m1 → Fin M_G := fun i => if i.1 = m1 - 1 then b'' j else ⟨lo + i.1, by omega⟩
            refine ⟨f, fun x y h => by dsimp only [f]; split_ifs <;> (simp only [Fin.lt_def] at h ⊢; omega),
              ⟨⟨0, by omega⟩, by simp only [f, show (0 : ℕ) ≠ m1 - 1 by omega, ↓reduceIte]; ext; simp [lo]⟩,
              ⟨⟨mid - lo, by omega⟩, by simp only [f, show mid - lo ≠ m1 - 1 by omega, ↓reduceIte]; ext; simp [lo, mid]; omega⟩,
              ⟨⟨m1 - 1, by omega⟩, by simp only [f, ↓reduceIte]⟩,
              ⟨by simp only [f, show (0 : ℕ) ≠ m1 - 1 by omega, ↓reduceIte]; omega,
               by simp only [f, ↓reduceIte]; omega⟩,
              by cases isGrow <;> simp only [f, Bool.false_eq_true, ↓reduceIte, show (0 : ℕ) ≠ m1 - 1 by omega] <;> (ext; simp [lo])⟩
          · by_cases hmh : mid = hi
            · let f : Fin m1 → Fin M_G := fun i =>
                if i.1 = 0 then a'' j else ⟨hi - (m1 - 1) + i.1, by omega⟩
              refine ⟨f, fun x y h => by dsimp only [f]; split_ifs <;> (simp only [Fin.lt_def] at h ⊢; omega),
                ⟨⟨0, by omega⟩, by simp only [f, ↓reduceIte]⟩,
                ⟨⟨m1 - 1, by omega⟩, by simp only [f, show m1 - 1 ≠ 0 by omega, ↓reduceIte]; ext; dsimp only [mid, hi] at hmh ⊢; omega⟩,
                ⟨⟨m1 - 1, by omega⟩, by simp only [f, show m1 - 1 ≠ 0 by omega, ↓reduceIte]; ext; dsimp only [hi]; omega⟩,
                ⟨by simp only [f, ↓reduceIte]; omega,
                 by simp only [f, show m1 - 1 ≠ 0 by omega, ↓reduceIte]; omega⟩,
                by cases isGrow <;> simp only [f, Bool.false_eq_true, ↓reduceIte, show m1 - 1 ≠ 0 by omega] <;> (try (ext; dsimp only [hi]; omega))⟩
            · let f : Fin m1 → Fin M_G := fun i =>
                if i.1 = 0 then a'' j else if i.1 = m1 - 1 then b'' j else ⟨mid - (m1 - 2) + i.1, by omega⟩
              refine ⟨f, fun x y h => by dsimp only [f]; split_ifs <;> (simp only [Fin.lt_def] at h ⊢; omega),
                ⟨⟨0, by omega⟩, by simp only [f, ↓reduceIte]⟩,
                ⟨⟨m1 - 2, by omega⟩, by simp only [f, show m1 - 2 ≠ 0 by omega, show m1 - 2 ≠ m1 - 1 by omega, ↓reduceIte]; ext; dsimp only [mid]; omega⟩,
                ⟨⟨m1 - 1, by omega⟩, by simp only [f, show m1 - 1 ≠ 0 by omega, ↓reduceIte]⟩,
                ⟨by simp only [f, ↓reduceIte]; omega,
                 by simp only [f, show m1 - 1 ≠ 0 by omega, ↓reduceIte]; omega⟩,
                by cases isGrow <;> simp only [f, Bool.false_eq_true, ↓reduceIte, show m1 - 1 ≠ 0 by omega]⟩
        · cases hG : isGrow
          · let f : Fin m1 → Fin M_G := fun i => ⟨lo + i.1, by omega⟩
            refine ⟨f, fun x y h => by simp only [f, Fin.lt_def] at h ⊢; omega,
              ⟨⟨0, by omega⟩, by ext; simp [f, lo]⟩,
              ⟨⟨mid - lo, by omega⟩, by ext; simp [f, lo, mid]; omega⟩,
              ⟨⟨hi - lo, by omega⟩, by ext; simp [f, lo, hi]; omega⟩,
              ⟨by simp [f]; omega, by simp [f]; omega⟩,
              by simp only [Bool.false_eq_true, ↓reduceIte]; ext; simp [f, lo]⟩
          · let f : Fin m1 → Fin M_G := fun i => ⟨hi - (m1 - 1) + i.1, by omega⟩
            refine ⟨f, fun x y h => by simp only [f, Fin.lt_def] at h ⊢; omega,
              ⟨⟨m1 - 1 - (hi - lo), by omega⟩, by ext; simp [f, lo, hi]; omega⟩,
              ⟨⟨m1 - 1 - (hi - mid), by omega⟩, by ext; simp [f, mid, hi]; omega⟩,
              ⟨⟨m1 - 1, by omega⟩, by ext; simp [f, hi]; omega⟩,
              ⟨by simp [f]; omega, by simp [f]; omega⟩,
              by simp only [↓reduceIte]; ext; simp [f, hi]; omega⟩
      choose f hf hia hiz hib hmgnf hancf using hcoord
      choose ia hia' using hia; choose iz hiz' using hiz; choose ib hib' using hib
      exact ⟨f, hf, iz, ib, ia, hia', hiz', hib', hmgnf, hancf⟩
    obtain ⟨B_z, hBz, iz, ib, ia, hia, hiz, hib, hBz_in, hBz_anc⟩ := hbuild_B
    set lo_B : Fin 3 → Fin M_G := fun j => B_z j ⟨0, by omega⟩
    set hi_B : Fin 3 → Fin M_G := fun j => B_z j ⟨m1 - 1, by omega⟩
    have hsp_B := box_A0_a4_le_of_span hm1_pos hBz hmono hdisk hsB0 hsB_inf hnd
    have hal_B : if isGrow then hi_B ≤ b'' else a'' ≤ lo_B := by
      cases hG : isGrow <;> simp only [hG, Bool.false_eq_true, ↓reduceIte]
      · intro j; have := hBz_anc j; simp only [hG, Bool.false_eq_true, ↓reduceIte] at this; dsimp only [lo_B]; rw [this]
      · intro j; have := hBz_anc j; simp only [hG, ↓reduceIte] at this; dsimp only [hi_B]; rw [this]
    have hcomp_B : (E hi_B true).supportFn (0, 1) - (E lo_B true).supportFn (0, 1) ≤ (11 / 10 : T.carrier) * d0 ∧
        (E hi_B true).supportFn (0, -1) - (E lo_B true).supportFn (0, -1) ≤ (11 / 10 : T.carrier) * d4 := by
      have hc0 := lex_monotone_box_span_compare hCh hlex0 hmon0 a'' b'' lo_B hi_B hab_le (hab_lt kStar)
        (fun j => (hBz j).monotone (by simp [Fin.le_def]))
        (by cases isGrow <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> [exact (hBz_in kStar).2; exact (hBz_in kStar).1])
      have hc4 := lex_monotone_box_span_compare hCh hlex4 hmon4 a'' b'' lo_B hi_B hab_le (hab_lt kStar)
        (fun j => (hBz j).monotone (by simp [Fin.le_def]))
        (by cases isGrow <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> [exact (hBz_in kStar).2; exact (hBz_in kStar).1])
      exact ⟨hc0.2.1 hal_B, hc4.2.1 hal_B⟩
    have hA0_B : A0Box hm1_pos E B_z ≤ 40 * ofReal T K4 ^ 3 * R4_ref * d4 := by
      have h1 : A0Box hm1_pos E B_z ≤ 8 * d0 := by linarith only [hsp_B.1, hcomp_B.1, hd0_pos]
      have : (0 : T.carrier) < ofReal T K4 ^ 3 * R4_ref * d4 := by positivity
      linarith only [h1, hd_hi, this]
    have ha4_B : a4Box hm1_pos E B_z ≤ 8 * d4 := by linarith only [hsp_B.2, hcomp_B.2, hd4_pos]
    have hA0_B_nn : 0 ≤ A0Box hm1_pos E B_z := A0Box_nonneg hm1_pos hmono B_z hBz
    have ha4_B_nn : 0 ≤ a4Box hm1_pos E B_z := a4Box_nonneg hm1_pos hmono B_z hBz
    have hM2_B : M2Box hm1_pos E B_z ≤ 60 * ofReal T C0 * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 := by
      have hbal_z := hbal B_z hBz
      have hsqR : R4_ref ≤ sqrtU T R4_ref := by
        have hsq := sqrtU_sq T hR4_pos.le
        nlinarith only [hsq, hR4_pos, hR4_le1, sqrtU_nonneg T R4_ref]
      have hsq_prod : sqrtU T (a4Box hm1_pos E B_z * A0Box hm1_pos E B_z) ≤ 20 * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 := by
        have hmul := mul_le_mul ha4_B hA0_B hA0_B_nn (by positivity)
        have hsq1 := sqrtU_sq T (mul_nonneg ha4_B_nn hA0_B_nn)
        have hsq2 : (20 * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4) ^ 2 = 400 * ofReal T K4 ^ 6 * R4_ref * d4 ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, sqrtU_sq T hR4_pos.le]; ring
        have hK4_ge1 : (1 : T.carrier) ≤ ofReal T K4 ^ 3 := one_le_pow₀ (by linarith only [hK4_T])
        have hcmp : 8 * d4 * (40 * ofReal T K4 ^ 3 * R4_ref * d4) ≤ 400 * ofReal T K4 ^ 6 * R4_ref * d4 ^ 2 := by
          have : 320 * ofReal T K4 ^ 3 ≤ 400 * ofReal T K4 ^ 6 := by
            have hk3 : (0 : T.carrier) < ofReal T K4 ^ 3 := by positivity
            nlinarith only [hK4_ge1, hk3, show ofReal T K4 ^ 6 = ofReal T K4 ^ 3 * ofReal T K4 ^ 3 by ring]
          have hm := mul_le_mul_of_nonneg_right this (mul_nonneg hR4_pos.le (sq_nonneg d4))
          linarith only [hm, show 8 * d4 * (40 * ofReal T K4 ^ 3 * R4_ref * d4) = 320 * ofReal T K4 ^ 3 * (R4_ref * d4 ^ 2) by ring,
            show 400 * ofReal T K4 ^ 6 * R4_ref * d4 ^ 2 = 400 * ofReal T K4 ^ 6 * (R4_ref * d4 ^ 2) by ring]
        nlinarith only [hmul, hsq1, hsq2, hcmp, sqrtU_nonneg T (a4Box hm1_pos E B_z * A0Box hm1_pos E B_z),
          show (0 : T.carrier) ≤ 20 * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 by positivity]
      have hA0_le' : A0Box hm1_pos E B_z ≤ 40 * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 := by
        have hm := mul_le_mul_of_nonneg_left hsqR (show 0 ≤ 40 * ofReal T K4 ^ 3 by positivity)
        have hm2 := mul_le_mul_of_nonneg_right hm hd4_pos.le
        linarith only [hA0_B, hm2]
      have hsum : A0Box hm1_pos E B_z + sqrtU T (a4Box hm1_pos E B_z * A0Box hm1_pos E B_z) ≤
          60 * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 := by linarith only [hA0_le', hsq_prod]
      have hm := mul_le_mul_of_nonneg_left hsum hC0_nn
      linarith only [hbal_z, hm, show ofReal T C0 * (60 * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4) =
        60 * ofReal T C0 * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 by ring]
    -- Now bound `(E b'').northNorm (E (G'' z)).dualCoeff2` AND `supportMaxDiff (E a'') (E b'')` via `northNorm_dualCoeffs_bridge`!
    have hsB_small : sB ≤ (1 / 100000 : T.carrier) := by
      have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num)
      rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h; exact h.le
    -- Helper: for ANY `u ≤ v` in `B_z` with `v = hi_B`, `|a2Edge (E u) (E hi_B)| ≤ (1/4) (M2Box B_z + 100 * (A0Box B_z + √(a4Box B_z * A0Box B_z)))`!
    have ha2_to_top : ∀ w : Fin 3 → Fin m1,
        |a2Edge (E (fun j => B_z j (w j)) true) (E hi_B true)| ≤
          700 * (1 + ofReal T C0) * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 := by
      intro w
      have hw_sub : (E (fun j => B_z j (w j)) true).toSet ⊆ (E hi_B true).toSet :=
        hmono _ _ fun j => (hBz j).monotone (by change (w j).1 ≤ m1 - 1; omega)
      have hbr := northNorm_dualCoeffs_bridge _ _ sB hsB0 hsB_small hw_sub (hdisk _) (hnd _) (hnd _)
      have hqb := dualQuartic_coeff_bounds_ultra T (boxNorthNorm hm1_pos E B_z w) (by
        rw [← northNorm_self (E hi_B true)]; exact northNorm_subset_mono _ hw_sub)
      have hA0_w : (boxNorthNorm hm1_pos E B_z w).dualCoeff0 ≤ A0Box hm1_pos E B_z := le_A0Box hm1_pos E B_z w
      have ha4_w : (boxNorthNorm hm1_pos E B_z w).dualCoeff4 ≤ a4Box hm1_pos E B_z := le_a4Box hm1_pos E B_z w
      have hA2_hi : (boxNorthNorm hm1_pos E B_z w).dualCoeff2 ≤ M2Box hm1_pos E B_z := le_trans (le_max_right _ _) (le_M2Box hm1_pos E B_z w)
      have hsq_w : sqrtU T ((boxNorthNorm hm1_pos E B_z w).dualCoeff0 * (boxNorthNorm hm1_pos E B_z w).dualCoeff4) ≤
          20 * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 := by
        have h1 : (boxNorthNorm hm1_pos E B_z w).dualCoeff0 * (boxNorthNorm hm1_pos E B_z w).dualCoeff4 ≤
            a4Box hm1_pos E B_z * A0Box hm1_pos E B_z := by
          rw [mul_comm (a4Box hm1_pos E B_z)]; exact mul_le_mul hA0_w ha4_w hqb.2.1 hA0_B_nn
        have hs1 := sqrtU_le_sqrtU T h1
        have hmul := mul_le_mul ha4_B hA0_B hA0_B_nn (by positivity)
        have hsq1 := sqrtU_sq T (mul_nonneg ha4_B_nn hA0_B_nn)
        have hsq2 : (20 * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4) ^ 2 = 400 * ofReal T K4 ^ 6 * R4_ref * d4 ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, sqrtU_sq T hR4_pos.le]; ring
        have hK4_ge1 : (1 : T.carrier) ≤ ofReal T K4 ^ 3 := one_le_pow₀ (by linarith only [hK4_T])
        have hcmp : 8 * d4 * (40 * ofReal T K4 ^ 3 * R4_ref * d4) ≤ 400 * ofReal T K4 ^ 6 * R4_ref * d4 ^ 2 := by
          have : 320 * ofReal T K4 ^ 3 ≤ 400 * ofReal T K4 ^ 6 := by
            have hk3 : (0 : T.carrier) < ofReal T K4 ^ 3 := by positivity
            nlinarith only [hK4_ge1, hk3, show ofReal T K4 ^ 6 = ofReal T K4 ^ 3 * ofReal T K4 ^ 3 by ring]
          have hm := mul_le_mul_of_nonneg_right this (mul_nonneg hR4_pos.le (sq_nonneg d4))
          linarith only [hm, show 8 * d4 * (40 * ofReal T K4 ^ 3 * R4_ref * d4) = 320 * ofReal T K4 ^ 3 * (R4_ref * d4 ^ 2) by ring,
            show 400 * ofReal T K4 ^ 6 * R4_ref * d4 ^ 2 = 400 * ofReal T K4 ^ 6 * (R4_ref * d4 ^ 2) by ring]
        have hs2 : sqrtU T (a4Box hm1_pos E B_z * A0Box hm1_pos E B_z) ≤ 20 * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 := by
          nlinarith only [hmul, hsq1, hsq2, hcmp, sqrtU_nonneg T (a4Box hm1_pos E B_z * A0Box hm1_pos E B_z),
            show (0 : T.carrier) ≤ 20 * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 by positivity]
        exact le_trans hs1 hs2
      have hA2_abs : |(boxNorthNorm hm1_pos E B_z w).dualCoeff2| ≤ 100 * (1 + ofReal T C0) * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 := by
        rw [abs_le]; constructor
        · have h1 : -(2 * (20 * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4)) ≤ (boxNorthNorm hm1_pos E B_z w).dualCoeff2 := by linarith only [hqb.2.2.1, hsq_w]
          have : (0 : T.carrier) ≤ ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 := by positivity
          nlinarith only [h1, this, hC0_nn]
        · have : (0 : T.carrier) ≤ ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 := by positivity
          nlinarith only [hA2_hi, hM2_B, this, hC0_nn]
      set e1 := E (fun j => B_z j (w j)) true
      set e2 := E hi_B true
      have ha0_nn' : 0 ≤ a0Edge e1 e2 := by rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hw_sub (0, 1)]
      have ha4_nn' : 0 ≤ a4Edge e1 e2 := by rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hw_sub (0, -1)]
      have ha0_le : a0Edge e1 e2 ≤ 40 * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 := by
        have hsqR : R4_ref ≤ sqrtU T R4_ref := by have := sqrtU_sq T hR4_pos.le; nlinarith only [this, hR4_pos, hR4_le1, sqrtU_nonneg T R4_ref]
        have h2 : a0Edge e1 e2 ≤ (E hi_B true).supportFn (0, 1) - (E lo_B true).supportFn (0, 1) := by
          rw [a0Edge_eq_supportFn]
          have := hmon0 lo_B (fun j => B_z j (w j)) (fun j => (hBz j).monotone (by simp [Fin.le_def]))
          linarith only [this]
        have h3 : (11 / 10 : T.carrier) * d0 ≤ 5 * ofReal T K4 ^ 3 * R4_ref * d4 := by
          have : (0 : T.carrier) < ofReal T K4 ^ 3 * R4_ref * d4 := by positivity
          linarith only [hd_hi, this]
        have hm' := mul_le_mul_of_nonneg_left hsqR (show 0 ≤ 5 * ofReal T K4 ^ 3 by positivity)
        have hm2' := mul_le_mul_of_nonneg_right hm' hd4_pos.le
        have hbase_nn : 0 ≤ ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 := by positivity
        linarith only [h2, hcomp_B.1, h3, hm2', hbase_nn]
      have ha4_le : a4Edge e1 e2 ≤ 2 * d4 := by
        rw [a4Edge_eq_supportFn]
        have := hmon4 lo_B (fun j => B_z j (w j)) (fun j => (hBz j).monotone (by simp [Fin.le_def]))
        linarith only [this, hcomp_B.2, hd4_pos]
      have ha0_leR : a0Edge e1 e2 ≤ 5 * ofReal T K4 ^ 3 * R4_ref * d4 := by
        have h' : a0Edge e1 e2 ≤ (E hi_B true).supportFn (0, 1) - (E lo_B true).supportFn (0, 1) := by
          rw [a0Edge_eq_supportFn]
          linarith [hmon0 lo_B (fun j => B_z j (w j)) (fun j => (hBz j).monotone (by simp [Fin.le_def]))]
        have : (0 : T.carrier) < ofReal T K4 ^ 3 * R4_ref * d4 := by positivity
        linarith only [h', hcomp_B.1, hd_hi, this]
      have ha0_le5 : a0Edge e1 e2 ≤ 5 * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 := by
        have hsqR : R4_ref ≤ sqrtU T R4_ref := by have := sqrtU_sq T hR4_pos.le; nlinarith only [this, hR4_pos, hR4_le1, sqrtU_nonneg T R4_ref]
        have hm := mul_le_mul_of_nonneg_left hsqR (show 0 ≤ 5 * ofReal T K4 ^ 3 by positivity)
        have hm2 := mul_le_mul_of_nonneg_right hm hd4_pos.le
        linarith only [ha0_leR, hm2]
      have hsq04_le : sqrtU T (a0Edge e1 e2 * a4Edge e1 e2) ≤ 4 * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 := by
        have hsq := sqrtU_sq T (mul_nonneg ha0_nn' ha4_nn')
        have hm := mul_le_mul ha0_leR ha4_le ha4_nn' (by positivity)
        have hsq2 : (4 * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4) ^ 2 = 16 * ofReal T K4 ^ 6 * R4_ref * d4 ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, sqrtU_sq T hR4_pos.le]; ring
        have hK4_ge1 : (1 : T.carrier) ≤ ofReal T K4 ^ 3 := one_le_pow₀ (by linarith only [hK4_T])
        have hfac : 10 * ofReal T K4 ^ 3 ≤ 16 * ofReal T K4 ^ 6 := by
          have hk3 : (0 : T.carrier) < ofReal T K4 ^ 3 := by positivity
          nlinarith only [hK4_ge1, hk3, show ofReal T K4 ^ 6 = ofReal T K4 ^ 3 * ofReal T K4 ^ 3 by ring]
        have hm2 := mul_le_mul_of_nonneg_right hfac (mul_nonneg hR4_pos.le (sq_nonneg d4))
        nlinarith only [hm, hm2, hsq, hsq2, sqrtU_nonneg T (a0Edge e1 e2 * a4Edge e1 e2),
          show (0 : T.carrier) ≤ 4 * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 by positivity,
          show 5 * ofReal T K4 ^ 3 * R4_ref * d4 * (2 * d4) = 10 * ofReal T K4 ^ 3 * (R4_ref * d4 ^ 2) by ring,
          show 16 * ofReal T K4 ^ 6 * R4_ref * d4 ^ 2 = 16 * ofReal T K4 ^ 6 * (R4_ref * d4 ^ 2) by ring]
      have hamgm : 50 * sqrtU T (a0Edge e1 e2 * (max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2))) ≤
          (|a2Edge e1 e2| + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2)) + 625 * a0Edge e1 e2 := by
        have hsq := sqrtU_sq T (mul_nonneg ha0_nn' (add_nonneg (le_max_left 0 (a2Edge e1 e2)) (sqrtU_nonneg T (a0Edge e1 e2 * a4Edge e1 e2))))
        have hmax_le : max 0 (a2Edge e1 e2) ≤ |a2Edge e1 e2| := max_le (abs_nonneg _) (le_abs_self _)
        have h1 : (50 * sqrtU T (a0Edge e1 e2 * (max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2)))) ^ 2 ≤
            ((|a2Edge e1 e2| + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2)) + 625 * a0Edge e1 e2) ^ 2 := by
          rw [mul_pow, hsq]
          have h2 : a0Edge e1 e2 * (max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2)) ≤
              a0Edge e1 e2 * (|a2Edge e1 e2| + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hmax_le]) ha0_nn'
          nlinarith only [h2, sq_nonneg ((|a2Edge e1 e2| + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2)) - 625 * a0Edge e1 e2)]
        nlinarith only [h1, sqrtU_nonneg T (a0Edge e1 e2 * (max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2))),
          abs_nonneg (a2Edge e1 e2), sqrtU_nonneg T (a0Edge e1 e2 * a4Edge e1 e2), ha0_nn']
      have htri := abs_sub_abs_le_abs_sub (8 * a2Edge e1 e2) (boxNorthNorm hm1_pos E B_z w).dualCoeff2
      rw [abs_sub_comm, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 8)] at htri
      have hbr2 := hbr.2.2.2.2.2.2.1
      change |(boxNorthNorm hm1_pos E B_z w).dualCoeff2 - 8 * a2Edge e1 e2| ≤ _ at hbr2
      have hbase_nn : 0 ≤ ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 := by positivity
      nlinarith only [htri, hbr2, hA2_abs, ha0_le5, hsq04_le, hamgm, hsB0, hsB_small, abs_nonneg (a2Edge e1 e2), hC0_nn, hbase_nn]
    have ha2_zb : |a2Edge (E (fun j => G'' j (z j)) true) (E b'' true)| ≤
        1400 * (1 + ofReal T C0) * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 := by
      have h1 := ha2_to_top iz; have h2 := ha2_to_top ib
      have hiz_eq : (fun j => B_z j (iz j)) = fun j => G'' j (z j) := funext hiz
      have hib_eq : (fun j => B_z j (ib j)) = b'' := funext hib
      rw [hiz_eq] at h1; rw [hib_eq] at h2
      have hadd := a2Edge_add (E (fun j => G'' j (z j)) true) (E b'' true) (E hi_B true)
      have htri := abs_sub_le (a2Edge (E (fun j => G'' j (z j)) true) (E hi_B true)) 0 (a2Edge (E b'' true) (E hi_B true))
      rw [sub_zero, zero_sub, abs_neg] at htri
      have heq : a2Edge (E (fun j => G'' j (z j)) true) (E b'' true) =
          a2Edge (E (fun j => G'' j (z j)) true) (E hi_B true) - a2Edge (E b'' true) (E hi_B true) := by linarith only [hadd]
      rw [heq]; linarith only [htri, h1, h2]
    set e1 := E (fun j => G'' j (z j)) true
    set e2 := E b'' true
    have hsub_zb : e1.toSet ⊆ e2.toSet := hmono _ _ fun j => (hG'' j).monotone (by change (z j).1 ≤ m1_star - 1; omega)
    have hbr_zb := northNorm_dualCoeffs_bridge e1 e2 sB hsB0 hsB_small hsub_zb (hdisk _) (hnd _) (hnd _)
    have ha0_nn' : 0 ≤ a0Edge e1 e2 := by rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hsub_zb (0, 1)]
    have ha4_nn' : 0 ≤ a4Edge e1 e2 := by rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hsub_zb (0, -1)]
    have ha0_zb_leR : a0Edge e1 e2 ≤ 4 * ofReal T K4 ^ 3 * R4_ref * d4 := by
      have h1 : a0Edge e1 e2 ≤ d0 := by
        rw [a0Edge_eq_supportFn]; linarith [hmon0 a'' (fun j => G'' j (z j)) (fun j => (hG'' j).monotone (by simp [Fin.le_def]))]
      linarith only [h1, hd_hi]
    have ha0_zb_le : a0Edge e1 e2 ≤ 4 * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 := by
      have hsqR : R4_ref ≤ sqrtU T R4_ref := by have := sqrtU_sq T hR4_pos.le; nlinarith only [this, hR4_pos, hR4_le1, sqrtU_nonneg T R4_ref]
      have hm := mul_le_mul_of_nonneg_left hsqR (show 0 ≤ 4 * ofReal T K4 ^ 3 by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hm hd4_pos.le
      linarith only [ha0_zb_leR, hm2]
    have ha4_zb_le : a4Edge e1 e2 ≤ d4 := by
      rw [a4Edge_eq_supportFn]; linarith [hmon4 a'' (fun j => G'' j (z j)) (fun j => (hG'' j).monotone (by simp [Fin.le_def]))]
    have hsq04_zb : sqrtU T (a0Edge e1 e2 * a4Edge e1 e2) ≤ 2 * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 := by
      have hsq := sqrtU_sq T (mul_nonneg ha0_nn' ha4_nn')
      have hm := mul_le_mul ha0_zb_leR ha4_zb_le ha4_nn' (by positivity)
      have hsq2 : (2 * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4) ^ 2 = 4 * ofReal T K4 ^ 6 * R4_ref * d4 ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, sqrtU_sq T hR4_pos.le]; ring
      have hK4_ge1 : (1 : T.carrier) ≤ ofReal T K4 ^ 3 := one_le_pow₀ (by linarith only [hK4_T])
      have hfac : 4 * ofReal T K4 ^ 3 ≤ 4 * ofReal T K4 ^ 6 := by
        have hk3 : (0 : T.carrier) < ofReal T K4 ^ 3 := by positivity
        nlinarith only [hK4_ge1, hk3, show ofReal T K4 ^ 6 = ofReal T K4 ^ 3 * ofReal T K4 ^ 3 by ring]
      have hm2 := mul_le_mul_of_nonneg_right hfac (mul_nonneg hR4_pos.le (sq_nonneg d4))
      nlinarith only [hm, hm2, hsq, hsq2, sqrtU_nonneg T (a0Edge e1 e2 * a4Edge e1 e2),
        show (0 : T.carrier) ≤ 2 * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 by positivity,
        show 4 * ofReal T K4 ^ 3 * R4_ref * d4 * d4 = 4 * ofReal T K4 ^ 3 * (R4_ref * d4 ^ 2) by ring,
        show 4 * ofReal T K4 ^ 6 * R4_ref * d4 ^ 2 = 4 * ofReal T K4 ^ 6 * (R4_ref * d4 ^ 2) by ring]
    have hamgm_zb : 50 * sqrtU T (a0Edge e1 e2 * (max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2))) ≤
        (|a2Edge e1 e2| + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2)) + 625 * a0Edge e1 e2 := by
      have hsq := sqrtU_sq T (mul_nonneg ha0_nn' (add_nonneg (le_max_left 0 (a2Edge e1 e2)) (sqrtU_nonneg T (a0Edge e1 e2 * a4Edge e1 e2))))
      have hmax_le : max 0 (a2Edge e1 e2) ≤ |a2Edge e1 e2| := max_le (abs_nonneg _) (le_abs_self _)
      have h1 : (50 * sqrtU T (a0Edge e1 e2 * (max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2)))) ^ 2 ≤
          ((|a2Edge e1 e2| + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2)) + 625 * a0Edge e1 e2) ^ 2 := by
        rw [mul_pow, hsq]
        have h2 := mul_le_mul_of_nonneg_left (show max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2) ≤
          |a2Edge e1 e2| + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2) by linarith only [hmax_le]) ha0_nn'
        nlinarith only [h2, sq_nonneg ((|a2Edge e1 e2| + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2)) - 625 * a0Edge e1 e2)]
      nlinarith only [h1, sqrtU_nonneg T (a0Edge e1 e2 * (max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2))),
        abs_nonneg (a2Edge e1 e2), sqrtU_nonneg T (a0Edge e1 e2 * a4Edge e1 e2), ha0_nn']
    have hbase_nn : 0 ≤ ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 := by positivity
    constructor
    · refine max_le (by rw [map_mul, map_mul, map_ofNat, map_add, map_one, map_pow]; positivity) ?_
      have hbd := (abs_le.mp hbr_zb.2.2.2.2.2.2.1).2
      change (boxNorthNorm hm1s_pos E G'' z).dualCoeff2 - 8 * a2Edge e1 e2 ≤ _ at hbd
      rw [map_mul, map_mul, map_ofNat, map_add, map_one, map_pow]
      set B_sc := (1 + ofReal T C0) * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4
      have hB_nn : 0 ≤ B_sc := mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hC0_nn]) (pow_nonneg hK4_posT.le 3)) hsqR_nn) hd4_pos.le
      have ha2_zb' : |a2Edge e1 e2| ≤ 1400 * B_sc := by
        linarith only [ha2_zb, show 1400 * (1 + ofReal T C0) * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 = 1400 * B_sc by dsimp only [B_sc]; ring]
      have ha0_zb' : a0Edge e1 e2 ≤ 4 * B_sc := by
        have h1 : ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 ≤ B_sc := by
          dsimp only [B_sc]; nlinarith only [hC0_nn, hbase_nn]
        linarith only [ha0_zb_le, h1]
      have hsq04_zb' : sqrtU T (a0Edge e1 e2 * a4Edge e1 e2) ≤ 2 * B_sc := by
        have h1 : ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 ≤ B_sc := by
          dsimp only [B_sc]; nlinarith only [hC0_nn, hbase_nn]
        linarith only [hsq04_zb, h1]
      have hsr_zb : sqrtU T (a0Edge e1 e2 * (max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2))) ≤ 100 * B_sc := by
        linarith only [hamgm_zb, ha2_zb', hsq04_zb', ha0_zb', hB_nn]
      have hs1 : sB * |a2Edge e1 e2| ≤ (1 / 100000 : T.carrier) * (1400 * B_sc) := mul_le_mul hsB_small ha2_zb' (abs_nonneg _) (by norm_num)
      have hs2 : sB * sqrtU T (a0Edge e1 e2 * (max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2))) ≤ (1 / 100000 : T.carrier) * (100 * B_sc) :=
        mul_le_mul hsB_small hsr_zb (sqrtU_nonneg _ _) (by norm_num)
      linarith only [hbd, (abs_le.mp ha2_zb').2, ha0_zb', hs1, hs2, hB_nn,
        show 20000 * (1 + ofReal T C0) * ofReal T K4 ^ 3 * sqrtU T R4_ref * d4 = 20000 * B_sc by dsimp only [B_sc]; ring]
    · intro hz0
      have he1_eq : e1 = E a'' true := by subst hz0; rfl
      rw [← he1_eq]
      have hsc := lem_4_3_scale_bound e1 e2 sB hsB0 hsB_small hsub_zb (hdisk _) (hnd _) (hnd _)
      have hsqR_le1 : sqrtU T R4_ref ≤ 1 := by
        have := sqrtU_sq T hR4_pos.le; nlinarith only [this, hR4_le1, sqrtU_nonneg T R4_ref]
      simp only [map_mul, map_pow, map_add, map_one, map_ofNat]
      have hK4_ge1 : (1 : T.carrier) ≤ ofReal T K4 ^ 3 := one_le_pow₀ (by linarith only [hK4_T])
      have ha2_d4 : |a2Edge e1 e2| ≤ 1400 * (1 + ofReal T C0) * ofReal T K4 ^ 3 * d4 := by
        have hm := mul_le_mul_of_nonneg_left hsqR_le1 (show 0 ≤ 1400 * (1 + ofReal T C0) * ofReal T K4 ^ 3 by positivity)
        have hm2 := mul_le_mul_of_nonneg_right hm hd4_pos.le
        linarith only [ha2_zb, hm2]
      have ha0_d4 : a0Edge e1 e2 ≤ 4 * ofReal T K4 ^ 3 * d4 := by
        have hm := mul_le_mul_of_nonneg_left hsqR_le1 (show 0 ≤ 4 * ofReal T K4 ^ 3 by positivity)
        have hm2 := mul_le_mul_of_nonneg_right hm hd4_pos.le
        linarith only [ha0_zb_le, hm2]
      have hK4_d4_nn : 0 ≤ ofReal T K4 ^ 3 * d4 := by positivity
      have h1pC_ge1 : (1 : T.carrier) ≤ 1 + ofReal T C0 := by linarith only [hC0_nn]
      have h1 : d4 ≤ (1 + ofReal T C0) * ofReal T K4 ^ 3 * d4 := by
        have := mul_le_mul h1pC_ge1 hK4_ge1 (by norm_num) (by linarith only [hC0_nn])
        nlinarith only [this, hd4_pos]
      have h2 : ofReal T K4 ^ 3 * d4 ≤ (1 + ofReal T C0) * ofReal T K4 ^ 3 * d4 := by
        have := mul_le_mul_of_nonneg_right h1pC_ge1 hK4_d4_nn
        linarith only [this, show (1 + ofReal T C0) * (ofReal T K4 ^ 3 * d4) = (1 + ofReal T C0) * ofReal T K4 ^ 3 * d4 by ring]
      linarith only [hsc, ha0_d4, ha2_d4, ha4_zb_le, h1, h2, hK4_d4_nn,
        max_le (abs_nonneg (a2Edge e1 e2)) (le_abs_self (a2Edge e1 e2)),
        show 10 ^ 5 * (1 + ofReal T C0) * ofReal T K4 ^ 3 * d4 = 10 ^ 5 * ((1 + ofReal T C0) * ofReal T K4 ^ 3 * d4) by ring,
        show 1400 * (1 + ofReal T C0) * ofReal T K4 ^ 3 * d4 = 1400 * ((1 + ofReal T C0) * ofReal T K4 ^ 3 * d4) by ring]
  exact ⟨(hM2_pt (fun _ => ⟨0, by omega⟩)).2 rfl, hA0_G, ha4_G, Finset.sup'_le _ _ fun z _ => (hM2_pt z).1⟩

set_option maxHeartbeats 1600000 in
/-- Layer-1 Subcase 2b Pinned Box Extraction:
Given a `C0`-balanced, `R4`-constant-band grid `G` (`Fin 3 → Fin M_G`) boosted by `g_{rG} ∘ T_np(e_top)`
(`rG = R4_ref^{1/4}` infinitesimal) and an `m2³` sub-box `G' ⊆ G` (with `(m1 + 1)`-slice margin on all
6 faces inside `G`) whose witnesses in the rotated boosted frame `R_{θ0} ∘ g_{rG} ∘ T_np(e_top)` all
concentrate around `(0, +1)` with `s̃ ≪ dualScale(F_rot)`:
there exist `a'' < b''` inside `G'` such that `supportMaxDiff (E a'' true) (E b'' true) ≤ C_bd * f_{a'' → b''}(0, -1)`
AND the rotated boosted diagonal `(Er a'' true, Er b'' true)` satisfies BOTH
`A0*(e_diag) ≪ Λ''` AND `max(0, A2*(e_diag)) ≪ Λ''` (where `Λ'' := f̃_{a'' → b''}(0, -1) > 0`)! -/
lemma stage2_subcase2b_extract_pinned_box {T : UltraTree} {M_G m1 : ℕ}
    {E : (Fin 3 → Fin M_G) → Bool → ShapeEllipseU T}
    (hm1 : 4 ≤ m1) (hMG : 4 ≤ M_G)
    (hom : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E x a).toSet ⊆ (E y b).toSet)
    (hdisk : ∀ z, (E z true).toSet ⊆ unitDisk2DU T)
    {sB : T.carrier} (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (hnd : ∀ z, (E z true).nearDisk sB)
    {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hbal : ∀ (B : Fin 3 → Fin m1 → Fin M_G), (∀ j, StrictMono (B j)) →
      M2Box (by omega : 1 ≤ m1) E B ≤
        ofReal T C0 * (A0Box (by omega : 1 ≤ m1) E B +
          sqrtU T (a4Box (by omega : 1 ≤ m1) E B * A0Box (by omega : 1 ≤ m1) E B)))
    {kStar : Fin 3} {Ch : ℝ} {isGrow : Bool} (hCh : 1000 ≤ Ch)
    (hlex0 : IsLexFactor T M_G (fun z => (E z true).supportFn (0, 1)) kStar 1 Ch isGrow)
    (hlex4 : IsLexFactor T M_G (fun z => (E z true).supportFn (0, -1)) kStar 1 Ch isGrow)
    {K4 : ℝ} (hK4 : 2 ≤ K4) {R4_ref : T.carrier} (hR4_pos : 0 < R4_ref)
    (hR4_edge : ∀ (p q : Fin 3 → Fin M_G), p ≤ q → (p kStar).1 < (q kStar).1 →
      (∀ i, 1 ≤ (p i).1 ∧ (p i).1 + 1 < M_G) → (∀ i, 1 ≤ (q i).1 ∧ (q i).1 + 1 < M_G) →
      let d0 := (E q true).supportFn (0, 1) - (E p true).supportFn (0, 1)
      let d4 := (E q true).supportFn (0, -1) - (E p true).supportFn (0, -1)
      0 < d0 ∧ 0 < d4 ∧ (1 / (4 * ofReal T K4 ^ 3)) * R4_ref * d4 ≤ d0 ∧ d0 ≤ (4 * ofReal T K4 ^ 3) * R4_ref * d4)
    (e_top : ShapeEllipseU T) (htopB : e_top.toSet ⊆ unitDisk2DU T)
    (G' : Fin 3 → Fin wall1_m2 → Fin M_G) (hG' : ∀ j, StrictMono (G' j))
    (hG'_mgn : ∀ j, m1 + 1 ≤ (G' j ⟨0, by have := wall1_m2_ge_4; omega⟩).1 ∧
      (G' j ⟨wall1_m2 - 1, by have := wall1_m2_ge_4; omega⟩).1 + m1 + 1 < M_G)
    (htop_G' : ∀ (x : Fin 3 → Fin wall1_m2) (b : Bool), (E (fun j => G' j (x j)) b).toSet ⊆ e_top.toSet)
    {rG : T.carrier} (hrG_pos : 0 < rG) (hrG_inf : IsInfinitesimal rG)
    (hrG4 : rG ^ 4 = R4_ref)
    (h0_tiny : ∀ x : Fin 3 → Fin wall1_m2,
      IsLittleO (1 - (e_top.northNorm (E (fun j => G' j (x j)) true)).supportFn (0, 1)) (rG ^ 2))
    (h4_inf : ∀ x : Fin 3 → Fin wall1_m2,
      IsInfinitesimal (1 - (e_top.northNorm (E (fun j => G' j (x j)) true)).supportFn (0, -1)))
    {θ0 : ℝ} {sTilde : T.carrier} (hsT0 : 0 ≤ sTilde) (hsT_inf : IsInfinitesimal sTilde)
    (hnd_Eb : ∀ x : Fin 3 → Fin wall1_m2,
      (boostShapeEllipseU (e_top.northNorm (E (fun j => G' j (x j)) true)) rG
        (by rw [← northNorm_self]; exact northNorm_subset_mono _ (htop_G' x true))
        hrG_pos).nearDisk sTilde)
    (hceil_Er : IsLittleO sTilde (dualScale
      ((boostShapeEllipseU (e_top.northNorm
          (E (fun j => G' j ⟨wall1_m2 - 1, by have := wall1_m2_ge_4; omega⟩) false)) rG
        (by rw [← northNorm_self]; exact northNorm_subset_mono _ (htop_G' (fun _ => ⟨wall1_m2 - 1, by have := wall1_m2_ge_4; omega⟩) false))
        hrG_pos).rotate (ofReal T θ0))))
    (hwit_Er : ∀ (y z : Fin 3 → Fin wall1_m2) (u : T.carrier × T.carrier),
      u.1 ^ 2 + u.2 ^ 2 = 1 →
      ((boostShapeEllipseU (e_top.northNorm (E (fun j => G' j (z j)) true)) rG
          (by rw [← northNorm_self]; exact northNorm_subset_mono _ (htop_G' z true))
          hrG_pos).rotate (ofReal T θ0)).supportFn u <
      ((boostShapeEllipseU (e_top.northNorm (E (fun j => G' j (y j)) false)) rG
          (by rw [← northNorm_self]; exact northNorm_subset_mono _ (htop_G' y false))
          hrG_pos).rotate (ofReal T θ0)).supportFn u →
      u ≠ (0, -1) ∧ IsInfinitesimal (u.1 / (1 + u.2))) :
    ∃ (ia ib : Fin 3 → Fin wall1_m2), (∀ j, ia j < ib j) ∧
      let a'' : Fin 3 → Fin M_G := fun j => G' j (ia j)
      let b'' : Fin 3 → Fin M_G := fun j => G' j (ib j)
      let t_a := boostShapeEllipseU (e_top.northNorm (E a'' true)) rG
        (by rw [← northNorm_self]; exact northNorm_subset_mono _ (htop_G' ia true)) hrG_pos
      let t_b := boostShapeEllipseU (e_top.northNorm (E b'' true)) rG
        (by rw [← northNorm_self]; exact northNorm_subset_mono _ (htop_G' ib true)) hrG_pos
      let Λ'' := t_b.supportFn (0, -1) - t_a.supportFn (0, -1)
      0 < Λ'' ∧
      supportMaxDiff (E a'' true) (E b'' true) ≤
        ofReal T (10 ^ 5 * (1 + C0) * K4 ^ 3) * ((E b'' true).supportFn (0, -1) - (E a'' true).supportFn (0, -1)) ∧
      IsLittleO ((t_b.rotate (ofReal T θ0)).northNorm (t_a.rotate (ofReal T θ0))).dualCoeff0 Λ'' ∧
      IsLittleO (max 0 ((t_b.rotate (ofReal T θ0)).northNorm (t_a.rotate (ofReal T θ0))).dualCoeff2) Λ'' := by
  classical
  have hmono : ∀ x y, x ≤ y → (E x true).toSet ⊆ (E y true).toSet := fun x y hxy => (hom x y true true).mp ⟨hxy, Or.inr rfl⟩
  let E_G' : (Fin 3 → Fin wall1_m2) → Bool → ShapeEllipseU T := fun x b => E (fun j => G' j (x j)) b
  have hE_G'_mono : ∀ x y, x ≤ y → (E_G' x true).toSet ⊆ (E_G' y true).toSet := fun x y hxy =>
    hmono _ _ fun j => (hG' j).monotone (hxy j)
  let Eb : (Fin 3 → Fin wall1_m2) → Bool → ShapeEllipseU T := fun x b =>
    boostShapeEllipseU (e_top.northNorm (E_G' x b)) rG
      (by rw [← northNorm_self]; exact northNorm_subset_mono _ (htop_G' x b)) hrG_pos
  let Er : (Fin 3 → Fin wall1_m2) → Bool → ShapeEllipseU T := fun x b =>
    (Eb x b).rotate (ofReal T θ0)
  have hEr_hom : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (Er x a).toSet ⊆ (Er y b).toSet := fun x y a b => by
    dsimp only [Er, Eb, E_G']
    rw [rotate_subset_iff, ← boostShapeEllipseU_subset_iff, northNorm_subset_iff, ← hom]
    have hle : x ≤ y ↔ (fun j => G' j (x j)) ≤ (fun j => G' j (y j)) :=
      ⟨fun h j => (hG' j).monotone (h j), fun h j => (hG' j).le_iff_le.mp (h j)⟩
    exact and_congr_left' hle
  have hEr_disk : ∀ x, (Er x true).toSet ⊆ unitDisk2DU T := fun x => by
    dsimp only [Er]
    have hru : ((unitDisk T).rotate (ofReal T θ0)).toSet = unitDisk2DU T := by
      simpa [rotNP, neg_neg] using rotNP_unitDisk (T := T) (-ofReal T θ0)
    rw [← hru]; exact (rotate_subset_iff _ _ _).mpr (by rw [unitDisk_toSet]; exact boostShapeEllipseU_subset_unitDisk T _ _ _ _)
  have hEr_nd : ∀ x, (Er x true).nearDisk sTilde := fun x α => by dsimp only [Er]; rw [rotate_supportTheta]; exact hnd_Eb x _
  obtain ⟨_, _, hm2_spec⟩ := wall1_m2_spec
  obtain ⟨C0_s, m1_s, hC0_s, _, hm1_s_eq, S0, hS0_mono, hS0_bal⟩ :=
    hm2_spec T Er sTilde hsT0 hsT_inf hEr_hom hEr_disk hEr_nd hceil_Er hwit_Er
  have hm1_s_core : mCoreHQ ≤ m1_s := by
    rcases hm1_s_eq with rfl | rfl
    · have := stage1_Ms_ge; omega
    · exact stage1_Mhuge_ge_mCore
  have hm1_s_ge25 : 25 ≤ m1_s := le_trans mCoreHQ_ge_25 hm1_s_core
  have hm1_s_pos : 1 ≤ m1_s := by omega
  have hrG_lt1 : rG < 1 := by
    have h := (isInfinitesimal_iff_lt.mp hrG_inf) 1 one_pos; rw [abs_of_pos hrG_pos, map_one] at h; exact h
  have hR4_le1 : R4_ref ≤ 1 := by
    rw [← hrG4]
    have hsq : rG ^ 2 ≤ 1 := by nlinarith only [hrG_pos, hrG_lt1]
    nlinarith only [hsq, sq_nonneg rG]
  have hrG2_eq : sqrtU T R4_ref = rG ^ 2 := by
    rw [← hrG4]
    have hsq := sqrtU_sq T (show (0 : T.carrier) ≤ rG ^ 4 by positivity)
    have : (rG ^ 2) ^ 2 = rG ^ 4 := by ring
    nlinarith only [hsq, this, sqrtU_nonneg T (rG ^ 4), sq_nonneg rG]
  set C_rot : ℕ := Nat.ceil (10 ^ 9 * (1 + C0) * K4 ^ 3) + 1
  have hCrot_ge : 10 ^ 9 * (1 + C0) * K4 ^ 3 ≤ (C_rot : ℝ) := by
    have h := Nat.le_ceil (10 ^ 9 * (1 + C0) * K4 ^ 3); push_cast [C_rot]; linarith
  have hbox_bound : ∀ (B'' : Fin 3 → Fin (m1_s + 2) → Fin (wall1_Lreq_rot C0_s m1_s)),
      (∀ j, StrictMono (B'' j)) →
      let B_int : Fin 3 → Fin m1_s → Fin wall1_m2 := fun j i => S0 j (B'' j ⟨i.1 + 1, by omega⟩)
      let ia_B : Fin 3 → Fin wall1_m2 := fun j => B_int j ⟨0, by omega⟩
      let ib_B : Fin 3 → Fin wall1_m2 := fun j => B_int j ⟨m1_s - 1, by omega⟩
      let a'' : Fin 3 → Fin M_G := fun j => G' j (ia_B j)
      let b'' : Fin 3 → Fin M_G := fun j => G' j (ib_B j)
      let Λ'' := (Eb ib_B true).supportFn (0, -1) - (Eb ia_B true).supportFn (0, -1)
      0 < Λ'' ∧
      supportMaxDiff (E a'' true) (E b'' true) ≤
        ofReal T (10 ^ 5 * (1 + C0) * K4 ^ 3) * ((E b'' true).supportFn (0, -1) - (E a'' true).supportFn (0, -1)) ∧
      M2Box hm1_s_pos Er B_int ≤ ofReal T C_rot * Λ'' ∧
      a4Box hm1_s_pos Er B_int ≤ ofReal T C_rot * Λ'' := by
    intro B'' hB''
    dsimp only
    set B_int : Fin 3 → Fin m1_s → Fin wall1_m2 := fun j i => S0 j (B'' j ⟨i.1 + 1, by omega⟩)
    have hB_int : ∀ j, StrictMono (B_int j) := fun j x y h => hS0_mono j (hB'' j (by simp only [Fin.lt_def] at h ⊢; omega))
    set G'' : Fin 3 → Fin m1_s → Fin M_G := fun j i => G' j (B_int j i)
    have hG'' : ∀ j, StrictMono (G'' j) := fun j x y h => hG' j (hB_int j h)
    set ia_B : Fin 3 → Fin wall1_m2 := fun j => B_int j ⟨0, by omega⟩
    set ib_B : Fin 3 → Fin wall1_m2 := fun j => B_int j ⟨m1_s - 1, by omega⟩
    set a'' : Fin 3 → Fin M_G := fun j => G'' j ⟨0, by omega⟩
    set b'' : Fin 3 → Fin M_G := fun j => G'' j ⟨m1_s - 1, by omega⟩
    have hmgn_G'' : ∀ j, m1 + 1 ≤ (G'' j ⟨0, by omega⟩).1 ∧ (G'' j ⟨m1_s - 1, by omega⟩).1 + m1 + 1 < M_G := fun j => by
      have h1 := hG'_mgn j
      have hlo : (G' j ⟨0, by have := wall1_m2_ge_4; omega⟩).1 ≤ (G'' j ⟨0, by omega⟩).1 := (hG' j).monotone (by simp [Fin.le_def])
      have hhi : (G'' j ⟨m1_s - 1, by omega⟩).1 ≤ (G' j ⟨wall1_m2 - 1, by have := wall1_m2_ge_4; omega⟩).1 :=
        (hG' j).monotone (by change (B_int j _).1 ≤ wall1_m2 - 1; omega)
      omega
    obtain ⟨hΔ_ab, hA0_G, ha4_G, hM2_G⟩ := stage2_subcase2b_enclose_box_scale hm1 (by omega : 2 ≤ m1_s)
      hmono hdisk hsB0 hsB_inf hnd hC0 hbal hCh hlex0 hlex4 hK4 hR4_pos hR4_le1 hR4_edge G'' hG'' hmgn_G''
    set d4 := (E b'' true).supportFn (0, -1) - (E a'' true).supportFn (0, -1)
    have hab_lt : ∀ j, (a'' j).1 < (b'' j).1 := fun j => hG'' j (by simp only [Fin.lt_def]; omega)
    have hd4_pos : 0 < d4 := (hR4_edge a'' b'' (fun j => (hab_lt j).le) (hab_lt kStar)
      (fun j => by have h1 := hmgn_G'' j; have h2 := hab_lt j; dsimp only [a'', b''] at h2 ⊢; omega)
      (fun j => by have h1 := hmgn_G'' j; have h2 := hab_lt j; dsimp only [a'', b''] at h2 ⊢; omega)).2.1
    let En : (Fin 3 → Fin wall1_m2) → Bool → ShapeEllipseU T := fun x b => e_top.northNorm (E_G' x b)
    have hEn_disk : ∀ x, (En x true).toSet ⊆ unitDisk2DU T := fun x => by
      dsimp only [En]; rw [← northNorm_self]; exact northNorm_subset_mono _ (htop_G' x true)
    have hbp := (boost_poles_diff_and_lex hEn_disk hrG_pos hrG_inf h0_tiny h4_inf).2 ia_B ib_B
      ((subset_iff_supportFn_le T _ _).mp (northNorm_subset_mono e_top (hmono a'' b'' fun j => (hab_lt j).le)) (0, -1))
    have hn_d4 : d4 ≤ (En ib_B true).supportFn (0, -1) - (En ia_B true).supportFn (0, -1) := by
      have hs22_le1 : sqrtU T e_top.s22 ≤ 1 := by
        have h1 := (subset_iff_supportFn_le T e_top (unitDisk T)).mp (by rw [unitDisk_toSet]; exact htopB) (0, 1)
        have h2 := (subset_iff_supportFn_le T e_top (unitDisk T)).mp (by rw [unitDisk_toSet]; exact htopB) (0, -1)
        have hu1 : (unitDisk T).supportFn (0, 1) = 1 := unitDisk_supportFn_of_unit (v := (0, 1)) (by norm_num)
        have hu2 : (unitDisk T).supportFn (0, -1) = 1 := unitDisk_supportFn_of_unit (v := (0, -1)) (by norm_num)
        have hs : e_top.supportFn (0, 1) + e_top.supportFn (0, -1) = 2 * sqrtU T e_top.s22 := by simp [supportFn, halfWidth, quadForm]; ring
        linarith
      have hs_pos : 0 < sqrtU T e_top.s22 := sqrtU_pos T e_top.s22_pos
      have hsf_n : ∀ e : ShapeEllipseU T, (e_top.northNorm e).supportFn (0, -1) =
          (1 / sqrtU T e_top.s22) * e_top.cy + (1 / sqrtU T e_top.s22) * e.supportFn (0, -1) := fun e => by
        dsimp only [northNorm]; rw [e.affineMap_supportFn]
        simp only [mul_zero, zero_mul, add_zero, zero_add, mul_neg, mul_one, neg_neg]
        congr 1
        simp only [supportFn, halfWidth, quadForm, mul_zero, zero_mul, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0), neg_zero, one_pow, mul_one, neg_sq]
        have hsq1 := sqrtU_sq T (mul_nonneg e.s22_pos.le (sq_nonneg (1 / sqrtU T e_top.s22)))
        have hsq2 := sqrtU_sq T e.s22_pos.le
        have hmul : ((1 / sqrtU T e_top.s22) * sqrtU T e.s22) ^ 2 = e.s22 * (1 / sqrtU T e_top.s22) ^ 2 := by rw [mul_pow, hsq2]; ring
        have hsr : sqrtU T (e.s22 * (1 / sqrtU T e_top.s22) ^ 2) = (1 / sqrtU T e_top.s22) * sqrtU T e.s22 := by
          nlinarith only [hsq1, hmul, sqrtU_nonneg T (e.s22 * (1 / sqrtU T e_top.s22) ^ 2),
            mul_nonneg (one_div_pos.mpr hs_pos).le (sqrtU_nonneg T e.s22)]
        rw [hsr]; ring
      have heq : (En ib_B true).supportFn (0, -1) - (En ia_B true).supportFn (0, -1) = (1 / sqrtU T e_top.s22) * d4 := by
        dsimp only [En, E_G', d4, a'', b'', G'', ia_B, ib_B]; rw [hsf_n, hsf_n]; ring
      rw [heq]; have hge1 : 1 ≤ 1 / sqrtU T e_top.s22 := by rw [le_div_iff₀ hs_pos]; linarith only [hs22_le1]
      nlinarith only [hge1, hd4_pos]
    set Λ'' := (Eb ib_B true).supportFn (0, -1) - (Eb ia_B true).supportFn (0, -1)
    have hΛ_ge : (1 / 2 : T.carrier) * rG ^ 2 * d4 ≤ Λ'' :=
      le_trans (mul_le_mul_of_nonneg_left hn_d4 (show 0 ≤ (1 / 2 : T.carrier) * rG ^ 2 by positivity)) hbp.1
    have hΛ_pos : 0 < Λ'' := lt_of_lt_of_le (by positivity) hΛ_ge
    have hbe := boost_box_dualCoeff_equiv hm1_s_pos hE_G'_mono e_top (fun x => htop_G' x true)
      hrG_pos hrG_inf h0_tiny h4_inf B_int hB_int
    dsimp only at hbe
    set Eb' : (Fin 3 → Fin wall1_m2) → Bool → ShapeEllipseU T := fun x _ => Eb x true
    change (1 / 8 : T.carrier) * rG⁻¹ ^ 2 * A0Box hm1_s_pos E G'' ≤ A0Box hm1_s_pos Eb' B_int ∧
      A0Box hm1_s_pos Eb' B_int ≤ 2 * rG⁻¹ ^ 2 * A0Box hm1_s_pos E G'' ∧
      (1 / 2 : T.carrier) * M2Box hm1_s_pos E G'' ≤ M2Box hm1_s_pos Eb' B_int ∧
      M2Box hm1_s_pos Eb' B_int ≤ 2 * M2Box hm1_s_pos E G'' ∧
      (1 / 2 : T.carrier) * rG ^ 2 * a4Box hm1_s_pos E G'' ≤ a4Box hm1_s_pos Eb' B_int ∧
      a4Box hm1_s_pos Eb' B_int ≤ 8 * rG ^ 2 * a4Box hm1_s_pos E G'' at hbe
    have hA0_Eb : A0Box hm1_s_pos Eb' B_int ≤ ofReal T (400 * K4 ^ 3) * Λ'' := by
      have h1 : 2 * rG⁻¹ ^ 2 * (ofReal T (100 * K4 ^ 3) * R4_ref * d4) = ofReal T (200 * K4 ^ 3) * (rG ^ 2 * d4) := by
        rw [← hrG4, map_mul, map_mul, map_ofNat, map_ofNat]; field_simp [hrG_pos.ne']; ring
      have h2 := mul_le_mul_of_nonneg_left hA0_G (show 0 ≤ 2 * rG⁻¹ ^ 2 by positivity)
      have hpos : 0 < ofReal T (200 * K4 ^ 3) := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
      have h3 := mul_le_mul_of_nonneg_left hΛ_ge hpos.le
      have h4 : ofReal T (400 * K4 ^ 3) = 2 * ofReal T (200 * K4 ^ 3) := by rw [← map_ofNat (ofReal T) 2, ← map_mul]; congr 1; ring
      rw [h4]
      linarith only [hbe.2.1, h1, h2, h3,
        show ofReal T (200 * K4 ^ 3) * ((1 / 2 : T.carrier) * rG ^ 2 * d4) = (1 / 2 : T.carrier) * (ofReal T (200 * K4 ^ 3) * (rG ^ 2 * d4)) by ring,
        show 2 * ofReal T (200 * K4 ^ 3) * Λ'' = 2 * (ofReal T (200 * K4 ^ 3) * Λ'') by ring]
    have ha4_Eb : a4Box hm1_s_pos Eb' B_int ≤ 1600 * Λ'' := by
      have h1 := mul_le_mul_of_nonneg_left ha4_G (show 0 ≤ 8 * rG ^ 2 by positivity)
      linarith only [hbe.2.2.2.2.2, h1, hΛ_ge,
        show 8 * rG ^ 2 * (100 * d4) = 1600 * ((1 / 2 : T.carrier) * rG ^ 2 * d4) by ring]
    have hM2_Eb : M2Box hm1_s_pos Eb' B_int ≤ ofReal T (80000 * (1 + C0) * K4 ^ 3) * Λ'' := by
      rw [hrG2_eq] at hM2_G
      have hpos : 0 < ofReal T (20000 * (1 + C0) * K4 ^ 3) := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
      have h3 := mul_le_mul_of_nonneg_left hΛ_ge hpos.le
      have h4 : ofReal T (80000 * (1 + C0) * K4 ^ 3) = 4 * ofReal T (20000 * (1 + C0) * K4 ^ 3) := by
        rw [← map_ofNat (ofReal T) 4, ← map_mul]; congr 1; ring
      rw [h4]
      linarith only [hbe.2.2.2.1, hM2_G, h3,
        show ofReal T (20000 * (1 + C0) * K4 ^ 3) * ((1 / 2 : T.carrier) * rG ^ 2 * d4) =
          (1 / 2 : T.carrier) * (ofReal T (20000 * (1 + C0) * K4 ^ 3) * rG ^ 2 * d4) by ring,
        show 4 * ofReal T (20000 * (1 + C0) * K4 ^ 3) * Λ'' = 4 * (ofReal T (20000 * (1 + C0) * K4 ^ 3) * Λ'') by ring]
    have hsT_small : sTilde ≤ (1 / 100000 : T.carrier) := by
      have h := (isInfinitesimal_iff_lt.mp hsT_inf) (1 / 100000) (by norm_num)
      rw [abs_of_nonneg hsT0, map_div₀, map_one, map_ofNat] at h; exact h.le
    have hC0_nn : (0 : T.carrier) ≤ ofReal T C0 := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hC0
    have hK4_T : (2 : T.carrier) ≤ ofReal T K4 := by have := (ofReal_le_iff T).mpr hK4; rwa [map_ofNat] at this
    have hK4_ge1 : (1 : T.carrier) ≤ ofReal T K4 ^ 3 := one_le_pow₀ (by linarith only [hK4_T])
    have hΔ_Eb_z : ∀ z : Fin 3 → Fin m1_s,
        supportMaxDiff (Eb' (fun j => B_int j (z j)) true) (Eb' ib_B true) ≤
          ofReal T (10 ^ 7 * (1 + C0) * K4 ^ 3) * Λ'' := by
      intro z
      set u := Eb' (fun j => B_int j (z j)) true
      set v := Eb' ib_B true
      have huv : u.toSet ⊆ v.toSet := (boostShapeEllipseU_subset_iff T _ _ rG _ _ hrG_pos).mp
        (northNorm_subset_mono e_top (hE_G'_mono _ _ fun j => (hB_int j).monotone (by change (z j).1 ≤ m1_s - 1; omega)))
      have hvB : v.toSet ⊆ unitDisk2DU T := boostShapeEllipseU_subset_unitDisk T _ rG _ hrG_pos
      have hnu : u.nearDisk sTilde := hnd_Eb (fun j => B_int j (z j))
      have hnv : v.nearDisk sTilde := hnd_Eb ib_B
      have hsc := lem_4_3_scale_bound u v sTilde hsT0 hsT_small huv hvB hnu hnv
      have hbr := northNorm_dualCoeffs_bridge u v sTilde hsT0 hsT_small huv hvB hnu hnv
      have hqb := dualQuartic_coeff_bounds_ultra T (v.northNorm u) (by rw [← northNorm_self v]; exact northNorm_subset_mono v huv)
      have ha0_nn' : 0 ≤ a0Edge u v := by rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T u v).mp huv (0, 1)]
      have ha4_nn' : 0 ≤ a4Edge u v := by rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T u v).mp huv (0, -1)]
      have hA0_z : (v.northNorm u).dualCoeff0 ≤ ofReal T (400 * K4 ^ 3) * Λ'' := le_trans (le_A0Box hm1_s_pos Eb' B_int z) hA0_Eb
      have ha4_z : (v.northNorm u).dualCoeff4 ≤ 1600 * Λ'' := le_trans (le_a4Box hm1_s_pos Eb' B_int z) ha4_Eb
      have hA2_hi : (v.northNorm u).dualCoeff2 ≤ ofReal T (80000 * (1 + C0) * K4 ^ 3) * Λ'' :=
        le_trans (le_max_right _ _) (le_trans (le_M2Box hm1_s_pos Eb' B_int z) hM2_Eb)
      have hsq_z : sqrtU T ((v.northNorm u).dualCoeff0 * (v.northNorm u).dualCoeff4) ≤ ofReal T (1000 * K4 ^ 3) * Λ'' := by
        have h400_nn : (0 : T.carrier) ≤ ofReal T (400 * K4 ^ 3) := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)
        have h1000_nn : (0 : T.carrier) ≤ ofReal T (1000 * K4 ^ 3) := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)
        have hm := mul_le_mul hA0_z ha4_z hqb.2.1 (mul_nonneg h400_nn hΛ_pos.le)
        have hsq1 := sqrtU_sq T (mul_nonneg hqb.1 hqb.2.1)
        have hsq2 : (ofReal T (1000 * K4 ^ 3) * Λ'') ^ 2 = ofReal T (10 ^ 6 * K4 ^ 6) * Λ'' ^ 2 := by
          rw [mul_pow, ← map_pow]; congr 1; congr 1; ring
        have hR : 400 * K4 ^ 3 * 1600 ≤ 10 ^ 6 * K4 ^ 6 := by
          have hk1 : 1 ≤ K4 ^ 3 := one_le_pow₀ (by linarith)
          nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ K4) 3, show K4 ^ 6 = K4 ^ 3 * K4 ^ 3 by ring]
        have hT := (ofReal_le_iff T).mpr hR; rw [map_mul, map_ofNat] at hT
        have hm' := mul_le_mul_of_nonneg_right hT (sq_nonneg Λ'')
        nlinarith only [hm, hm', hsq1, hsq2, sqrtU_nonneg T ((v.northNorm u).dualCoeff0 * (v.northNorm u).dualCoeff4),
          mul_nonneg h1000_nn hΛ_pos.le,
          show ofReal T (400 * K4 ^ 3) * Λ'' * (1600 * Λ'') = ofReal T (400 * K4 ^ 3) * 1600 * Λ'' ^ 2 by ring]
      have ha0_z : a0Edge u v ≤ ofReal T (1000 * K4 ^ 3) * Λ'' := by
        have h1 : a0Edge u v ≤ 2 * (v.northNorm u).dualCoeff0 := by nlinarith only [hbr.2.2.1, ha0_nn', hsT0, hsT_small]
        have h2 : 2 * ofReal T (400 * K4 ^ 3) ≤ ofReal T (1000 * K4 ^ 3) := by
          rw [← map_ofNat (ofReal T) 2, ← map_mul]; exact (ofReal_le_iff T).mpr (by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ K4) 3])
        nlinarith only [h1, hA0_z, mul_le_mul_of_nonneg_right h2 hΛ_pos.le]
      have ha4_z' : a4Edge u v ≤ 4000 * Λ'' := by
        have h1 : a4Edge u v ≤ 2 * (v.northNorm u).dualCoeff4 := by nlinarith only [hbr.2.2.2.2.1, ha4_nn', hsT0, hsT_small]
        linarith only [h1, ha4_z, hΛ_pos]
      have hA2_abs : |(v.northNorm u).dualCoeff2| ≤ ofReal T (80000 * (1 + C0) * K4 ^ 3) * Λ'' := by
        rw [abs_le]; constructor
        · have h1 : -(2 * ofReal T (1000 * K4 ^ 3) * Λ'') ≤ (v.northNorm u).dualCoeff2 := by linarith only [hqb.2.2.1, hsq_z]
          have h2 : 2 * ofReal T (1000 * K4 ^ 3) ≤ ofReal T (80000 * (1 + C0) * K4 ^ 3) := by
            rw [← map_ofNat (ofReal T) 2, ← map_mul]; exact (ofReal_le_iff T).mpr (by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ K4) 3])
          linarith only [h1, mul_le_mul_of_nonneg_right h2 hΛ_pos.le]
        · exact hA2_hi
      have hsq04_z : sqrtU T (a0Edge u v * a4Edge u v) ≤ ofReal T (2000 * K4 ^ 3) * Λ'' := by
        have h1000_nn : (0 : T.carrier) ≤ ofReal T (1000 * K4 ^ 3) := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)
        have h2000_nn : (0 : T.carrier) ≤ ofReal T (2000 * K4 ^ 3) := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)
        have hm := mul_le_mul ha0_z ha4_z' ha4_nn' (mul_nonneg h1000_nn hΛ_pos.le)
        have hsq1 := sqrtU_sq T (mul_nonneg ha0_nn' ha4_nn')
        have hsq2 : (ofReal T (2000 * K4 ^ 3) * Λ'') ^ 2 = ofReal T (4 * 10 ^ 6 * K4 ^ 6) * Λ'' ^ 2 := by
          rw [mul_pow, ← map_pow]; congr 1; congr 1; ring
        have hR : 1000 * K4 ^ 3 * 4000 ≤ 4 * 10 ^ 6 * K4 ^ 6 := by
          have hk1 : 1 ≤ K4 ^ 3 := one_le_pow₀ (by linarith)
          nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ K4) 3, show K4 ^ 6 = K4 ^ 3 * K4 ^ 3 by ring]
        have hT := (ofReal_le_iff T).mpr hR; rw [map_mul, map_ofNat] at hT
        have hm' := mul_le_mul_of_nonneg_right hT (sq_nonneg Λ'')
        nlinarith only [hm, hm', hsq1, hsq2, sqrtU_nonneg T (a0Edge u v * a4Edge u v),
          mul_nonneg h2000_nn hΛ_pos.le,
          show ofReal T (1000 * K4 ^ 3) * Λ'' * (4000 * Λ'') = ofReal T (1000 * K4 ^ 3) * 4000 * Λ'' ^ 2 by ring]
      have hamgm : 50 * sqrtU T (a0Edge u v * (max 0 (a2Edge u v) + sqrtU T (a0Edge u v * a4Edge u v))) ≤
          (|a2Edge u v| + sqrtU T (a0Edge u v * a4Edge u v)) + 625 * a0Edge u v := by
        have hsq := sqrtU_sq T (mul_nonneg ha0_nn' (add_nonneg (le_max_left 0 (a2Edge u v)) (sqrtU_nonneg T (a0Edge u v * a4Edge u v))))
        have hmax_le : max 0 (a2Edge u v) ≤ |a2Edge u v| := max_le (abs_nonneg _) (le_abs_self _)
        have h1 : (50 * sqrtU T (a0Edge u v * (max 0 (a2Edge u v) + sqrtU T (a0Edge u v * a4Edge u v)))) ^ 2 ≤
            ((|a2Edge u v| + sqrtU T (a0Edge u v * a4Edge u v)) + 625 * a0Edge u v) ^ 2 := by
          rw [mul_pow, hsq]
          have h2 := mul_le_mul_of_nonneg_left (show max 0 (a2Edge u v) + sqrtU T (a0Edge u v * a4Edge u v) ≤
            |a2Edge u v| + sqrtU T (a0Edge u v * a4Edge u v) by linarith only [hmax_le]) ha0_nn'
          nlinarith only [h2, sq_nonneg ((|a2Edge u v| + sqrtU T (a0Edge u v * a4Edge u v)) - 625 * a0Edge u v)]
        nlinarith only [h1, sqrtU_nonneg T (a0Edge u v * (max 0 (a2Edge u v) + sqrtU T (a0Edge u v * a4Edge u v))),
          abs_nonneg (a2Edge u v), sqrtU_nonneg T (a0Edge u v * a4Edge u v), ha0_nn']
      have ha2_z : |a2Edge u v| ≤ ofReal T (200000 * (1 + C0) * K4 ^ 3) * Λ'' := by
        have htri := abs_sub_abs_le_abs_sub (8 * a2Edge u v) (v.northNorm u).dualCoeff2
        rw [abs_sub_comm, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 8)] at htri
        rw [map_mul, map_mul, map_ofNat, map_add, map_one, map_pow] at hA2_abs ⊢
        rw [map_mul, map_ofNat, map_pow] at ha0_z hsq04_z
        have hbase : 0 ≤ ofReal T K4 ^ 3 * Λ'' := by positivity
        nlinarith only [htri, hbr.2.2.2.2.2.2.1, hA2_abs, ha0_z, hsq04_z, hamgm, hsT0, hsT_small, abs_nonneg (a2Edge u v), hC0_nn, hbase]
      simp only [map_mul, map_pow, map_add, map_one, map_ofNat] at ha2_z ha0_z ⊢
      have hbase : 0 ≤ ofReal T K4 ^ 3 * Λ'' := by positivity
      nlinarith only [hsc, ha0_z, ha2_z, ha4_z', hC0_nn, hK4_ge1, hΛ_pos, hbase,
        max_le (abs_nonneg (a2Edge u v)) (le_abs_self (a2Edge u v))]
    have hEr_pt : ∀ z : Fin 3 → Fin m1_s,
        max 0 (boxNorthNorm hm1_s_pos Er B_int z).dualCoeff2 ≤ ofReal T C_rot * Λ'' ∧
        (boxNorthNorm hm1_s_pos Er B_int z).dualCoeff4 ≤ ofReal T C_rot * Λ'' := by
      intro z
      set u := Er (fun j => B_int j (z j)) true
      set v := Er (fun j => B_int j ⟨m1_s - 1, by omega⟩) true
      have huv : u.toSet ⊆ v.toSet := (hEr_hom _ _ true true).mp ⟨fun j => (hB_int j).monotone (by change (z j).1 ≤ m1_s - 1; omega), Or.inr rfl⟩
      have hΔ_r : supportMaxDiff u v ≤ ofReal T (10 ^ 7 * (1 + C0) * K4 ^ 3) * Λ'' := by
        dsimp only [u, v, Er]; rw [supportMaxDiff_rotate]; exact hΔ_Eb_z z
      have hbr := northNorm_dualCoeffs_bridge u v sTilde hsT0 hsT_small huv (hEr_disk _) (hEr_nd _) (hEr_nd _)
      have ha0_le : a0Edge u v ≤ supportMaxDiff u v := by rw [a0Edge_eq_supportFn]; exact le_supportMaxDiff_unit u v (u := (0, 1)) (by norm_num)
      have ha4_le : a4Edge u v ≤ supportMaxDiff u v := by rw [a4Edge_eq_supportFn]; exact le_supportMaxDiff_unit u v (u := (0, -1)) (by norm_num)
      have ha0_nn' : 0 ≤ a0Edge u v := by rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T u v).mp huv (0, 1)]
      have ha4_nn' : 0 ≤ a4Edge u v := by rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T u v).mp huv (0, -1)]
      have hΔ_nn : 0 ≤ supportMaxDiff u v := supportMaxDiff_nonneg huv
      have ha2_abs : |a2Edge u v| ≤ 8 * supportMaxDiff u v := by
        have h1 := (nearDisk_deriv4_le_scale u v sTilde hsT0 (by linarith) huv (hEr_disk _) (hEr_nd _) (hEr_nd _) (piU T / 2)).1
        have heq : v.supportDeriv2 (piU T / 2) - u.supportDeriv2 (piU T / 2) = 2 * a2Edge u v := by unfold a2Edge npDiff2; simp only [add_zero]; ring
        rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2)] at h1; linarith only [h1, hΔ_nn]
      have hsq_le : sqrtU T (a0Edge u v * (max 0 (a2Edge u v) + sqrtU T (a0Edge u v * a4Edge u v))) ≤ 4 * supportMaxDiff u v := by
        have hs1 : sqrtU T (a0Edge u v * a4Edge u v) ≤ supportMaxDiff u v := by
          have hsq := sqrtU_sq T (mul_nonneg ha0_nn' ha4_nn')
          have hm := mul_le_mul ha0_le ha4_le ha4_nn' hΔ_nn
          nlinarith only [hm, hsq, sqrtU_nonneg T (a0Edge u v * a4Edge u v), hΔ_nn]
        have hm : max 0 (a2Edge u v) ≤ 8 * supportMaxDiff u v := max_le (by linarith only [hΔ_nn]) (abs_le.mp ha2_abs).2
        have hsq := sqrtU_sq T (mul_nonneg ha0_nn' (add_nonneg (le_max_left 0 (a2Edge u v)) (sqrtU_nonneg T (a0Edge u v * a4Edge u v))))
        have hprod := mul_le_mul ha0_le (show max 0 (a2Edge u v) + sqrtU T (a0Edge u v * a4Edge u v) ≤ 9 * supportMaxDiff u v by linarith only [hm, hs1])
          (add_nonneg (le_max_left _ _) (sqrtU_nonneg _ _)) hΔ_nn
        nlinarith only [hprod, hsq, sqrtU_nonneg T (a0Edge u v * (max 0 (a2Edge u v) + sqrtU T (a0Edge u v * a4Edge u v))), hΔ_nn]
      have hC_T : ofReal T (10 ^ 9 * (1 + C0) * K4 ^ 3) ≤ ofReal T C_rot := (ofReal_le_iff T).mpr hCrot_ge
      have h100 : 100 * ofReal T (10 ^ 7 * (1 + C0) * K4 ^ 3) = ofReal T (10 ^ 9 * (1 + C0) * K4 ^ 3) := by
        rw [← map_ofNat (ofReal T) 100, ← map_mul]; congr 1; ring
      have h100_le : 100 * supportMaxDiff u v ≤ ofReal T C_rot * Λ'' := by
        have h1 := mul_le_mul_of_nonneg_left hΔ_r (by norm_num : (0 : T.carrier) ≤ 100)
        have h2 := mul_le_mul_of_nonneg_right hC_T hΛ_pos.le
        calc 100 * supportMaxDiff u v ≤ 100 * (ofReal T (10 ^ 7 * (1 + C0) * K4 ^ 3) * Λ'') := h1
          _ = 100 * ofReal T (10 ^ 7 * (1 + C0) * K4 ^ 3) * Λ'' := by ring
          _ = ofReal T (10 ^ 9 * (1 + C0) * K4 ^ 3) * Λ'' := by rw [h100]
          _ ≤ ofReal T C_rot * Λ'' := h2
      have hCrot_nn' : (0 : T.carrier) ≤ ofReal T C_rot := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)
      constructor
      · refine max_le (mul_nonneg hCrot_nn' hΛ_pos.le) ?_
        have hbd := (abs_le.mp hbr.2.2.2.2.2.2.1).2
        change (boxNorthNorm hm1_s_pos Er B_int z).dualCoeff2 - 8 * a2Edge u v ≤ _ at hbd
        nlinarith only [hbd, (abs_le.mp ha2_abs).2, ha0_le, ha2_abs, hsq_le, hsT0, hsT_small, h100_le, hΔ_nn]
      · have hbd := hbr.2.2.2.2.2.1
        change (boxNorthNorm hm1_s_pos Er B_int z).dualCoeff4 ≤ _ at hbd
        nlinarith only [hbd, ha4_le, hsT0, hsT_small, h100_le, hΔ_nn]
    exact ⟨hΛ_pos, hΔ_ab, Finset.sup'_le _ _ fun z _ => (hEr_pt z).1, Finset.sup'_le _ _ fun z _ => (hEr_pt z).2⟩
  have hex_k : ∀ k : ℕ, 1 ≤ k →
      ∃ (B'' : Fin 3 → Fin (m1_s + 2) → Fin (wall1_Lreq_rot C0_s m1_s)),
        (∀ j, StrictMono (B'' j)) ∧
        let B_int : Fin 3 → Fin m1_s → Fin wall1_m2 := fun j i => S0 j (B'' j ⟨i.1 + 1, by omega⟩)
        let ia_B : Fin 3 → Fin wall1_m2 := fun j => B_int j ⟨0, by omega⟩
        let ib_B : Fin 3 → Fin wall1_m2 := fun j => B_int j ⟨m1_s - 1, by omega⟩
        let Λ'' := (Eb ib_B true).supportFn (0, -1) - (Eb ia_B true).supportFn (0, -1)
        ofReal T k * A0Box hm1_s_pos Er B_int < Λ'' := by
    intro k hk
    by_contra hnone; push Not at hnone
    have hm1_max : max mCoreHQ m1_s = m1_s := max_eq_right hm1_s_core
    set mA := stage1_mA m1_s hm1_s_core
    have hmA_le : mA ≤ wall1_Lreq_rot C0_s m1_s := by
      dsimp only [wall1_Lreq_rot]; simp only [hm1_max]; exact le_trans (le_max_left _ _) (Nat.le_add_right _ 2)
    let emb : Fin 3 → Fin mA → Fin (wall1_Lreq_rot C0_s m1_s) := fun _ i => ⟨i.1, lt_of_lt_of_le i.2 hmA_le⟩
    let E_mA : (Fin 3 → Fin mA) → Bool → ShapeEllipseU T := fun x b => Er (fun j => S0 j (emb j (x j))) b
    have hA_ref := (Classical.choose_spec (aux_typeA_refutation m1_s hm1_s_core)).2
    have hCrot_ge1 : 1 ≤ C_rot := by dsimp only [C_rot]; omega
    exact hA_ref T E_mA (k * C_rot) (Nat.mul_pos hk hCrot_ge1)
      (fun x y a b => by
        have h1 := hEr_hom (fun j => S0 j (emb j (x j))) (fun j => S0 j (emb j (y j))) a b
        have hle : x ≤ y ↔ (fun j => S0 j (emb j (x j))) ≤ (fun j => S0 j (emb j (y j))) :=
          ⟨fun h j => (hS0_mono j).monotone (by show (x j).1 ≤ (y j).1; exact h j),
           fun h j => (hS0_mono j).le_iff_le.mp (h j)⟩
        exact Iff.trans (and_congr_left' hle) h1)
      (fun z => hEr_disk _) ⟨sTilde, hsT0, hsT_inf, fun z => hEr_nd _⟩
      (fun y z u hu hsep => hwit_Er _ _ u hu hsep)
      (fun B hB => by
        dsimp only
        let B'' : Fin 3 → Fin (m1_s + 2) → Fin (wall1_Lreq_rot C0_s m1_s) := fun j i => emb j (B j i)
        have hB'' : ∀ j, StrictMono (B'' j) := fun j a b h => hB j h
        have hle_Λ : (Eb (fun j => S0 j (B'' j ⟨(m1_s - 1) + 1, by omega⟩)) true).supportFn (0, -1) -
            (Eb (fun j => S0 j (B'' j ⟨0 + 1, by omega⟩)) true).supportFn (0, -1) ≤
            ofReal T k * A0Box hm1_s_pos Er (fun j i => S0 j (B'' j ⟨i.1 + 1, by omega⟩)) :=
          not_lt.mp (hnone B'' hB'')
        obtain ⟨_, _, hM2_le, ha4_le⟩ := hbox_bound B'' hB''
        have hCrot_nn : (0 : T.carrier) ≤ ofReal T C_rot := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hle_Λ hCrot_nn
        have hkc : ofReal T (k * C_rot : ℕ) = ofReal T C_rot * ofReal T k := by push_cast; rw [map_mul, mul_comm]
        rw [hkc]
        have h_assoc : ofReal T C_rot * (ofReal T k * A0Box hm1_s_pos Er (fun j i => S0 j (B'' j ⟨i.1 + 1, by omega⟩))) =
            ofReal T C_rot * ofReal T k * A0Box hm1_s_pos Er (fun j i => S0 j (B'' j ⟨i.1 + 1, by omega⟩)) := by ring
        rw [h_assoc] at hmul
        exact ⟨le_trans hM2_le hmul, le_trans ha4_le hmul⟩)
  let fB : ℕ → (Fin 3 → Fin (m1_s + 2) → Fin (wall1_Lreq_rot C0_s m1_s)) := fun k =>
    Classical.choose (hex_k (k + 1) (by omega))
  obtain ⟨B'', hinf⟩ := Finite.exists_infinite_fiber fB
  obtain ⟨k0, hk0_eq⟩ := hinf.nonempty
  have hB''_spec : ∀ k : ℕ, fB k = B'' →
      (∀ j, StrictMono (B'' j)) ∧
      let B_int : Fin 3 → Fin m1_s → Fin wall1_m2 := fun j i => S0 j (B'' j ⟨i.1 + 1, by omega⟩)
      let ia_B : Fin 3 → Fin wall1_m2 := fun j => B_int j ⟨0, by omega⟩
      let ib_B : Fin 3 → Fin wall1_m2 := fun j => B_int j ⟨m1_s - 1, by omega⟩
      let Λ'' := (Eb ib_B true).supportFn (0, -1) - (Eb ia_B true).supportFn (0, -1)
      ofReal T (k + 1 : ℕ) * A0Box hm1_s_pos Er B_int < Λ'' := fun k hk => by
    have hs := Classical.choose_spec (hex_k (k + 1) (by omega))
    dsimp only [fB] at hk; rw [hk] at hs; exact hs
  have hB''_mono : ∀ j, StrictMono (B'' j) := (hB''_spec k0 hk0_eq).1
  set B_int : Fin 3 → Fin m1_s → Fin wall1_m2 := fun j i => S0 j (B'' j ⟨i.1 + 1, by omega⟩)
  have hB_int : ∀ j, StrictMono (B_int j) := fun j a b h => hS0_mono j (hB''_mono j (by simp only [Fin.lt_def] at h ⊢; omega))
  set ia : Fin 3 → Fin wall1_m2 := fun j => B_int j ⟨0, by omega⟩
  set ib : Fin 3 → Fin wall1_m2 := fun j => B_int j ⟨m1_s - 1, by omega⟩
  obtain ⟨hΛ_pos, hΔ_ab, _, ha4_le⟩ := hbox_bound B'' hB''_mono
  set a'' : Fin 3 → Fin M_G := fun j => G' j (ia j)
  set b'' : Fin 3 → Fin M_G := fun j => G' j (ib j)
  set Λ'' := (Eb ib true).supportFn (0, -1) - (Eb ia true).supportFn (0, -1)
  have hEr_mono : ∀ x y, x ≤ y → (Er x true).toSet ⊆ (Er y true).toSet := fun x y h => (hEr_hom x y true true).mp ⟨h, Or.inr rfl⟩
  have hA0_nn : 0 ≤ A0Box hm1_s_pos Er B_int := A0Box_nonneg hm1_s_pos hEr_mono B_int hB_int
  have hA0_o : IsLittleO (A0Box hm1_s_pos Er B_int) Λ'' := by
    rw [isLittleO_pos_iff hA0_nn hΛ_pos]; intro C hC
    obtain ⟨k, hk_mem, hk_nmem⟩ := (Set.infinite_coe_iff.mp hinf).exists_notMem_finset (Finset.range (Nat.ceil C + 1))
    have hk_gt : Nat.ceil C < k := by rw [Finset.mem_range] at hk_nmem; omega
    have hlt := (hB''_spec k hk_mem).2
    have hC_le : ofReal T C ≤ ofReal T (k + 1 : ℕ) := (ofReal_le_iff T).mpr (by
      have := Nat.le_ceil C; have : (Nat.ceil C : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hk_gt; push_cast; linarith)
    exact le_trans (mul_le_mul_of_nonneg_right hC_le hA0_nn) hlt.le
  have hM2_nn : 0 ≤ M2Box hm1_s_pos Er B_int := M2Box_nonneg hm1_s_pos Er B_int
  have ha4_nn : 0 ≤ a4Box hm1_s_pos Er B_int := a4Box_nonneg hm1_s_pos hEr_mono B_int hB_int
  have hM2_o : IsLittleO (M2Box hm1_s_pos Er B_int) Λ'' := by
    have hbal_Er := hS0_bal B'' hB''_mono
    rw [isLittleO_pos_iff hM2_nn hΛ_pos]; intro C hC
    have hC0s_pos : (0 : ℝ) < (C0_s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hCrot_pos : (0 : ℝ) < (C_rot : ℝ) := Nat.cast_pos.mpr (by dsimp only [C_rot]; omega)
    set D : ℝ := max (2 * C * (C0_s : ℝ)) (4 * C ^ 2 * (C0_s : ℝ) ^ 2 * (C_rot : ℝ))
    have hD_pos : 0 < D := lt_max_of_lt_left (by positivity)
    have hA0_lt := isLittleO_lt_mul_of_pos hA0_o hA0_nn hΛ_pos (show (0 : ℝ) < 1 / D by positivity)
    have hC0s_posT : (0 : T.carrier) < ofReal T (C0_s : ℝ) := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC0s_pos
    have hC_posT : (0 : T.carrier) < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
    have ht1 : ofReal T C * (ofReal T (C0_s : ℝ) * A0Box hm1_s_pos Er B_int) ≤ Λ'' / 2 := by
      have h1 : C * (C0_s : ℝ) * (1 / D) ≤ 1 / 2 := by
        have hD1 : 2 * C * (C0_s : ℝ) ≤ D := le_max_left _ _
        rw [mul_one_div, div_le_iff₀ hD_pos]; linarith
      have hT : ofReal T C * ofReal T (C0_s : ℝ) * ofReal T (1 / D) ≤ 1 / 2 := by
        rw [← map_mul, ← map_mul]
        simpa only [map_div₀, map_one, map_ofNat] using (ofReal_le_iff T).mpr h1
      have hmul := mul_le_mul_of_nonneg_left hA0_lt.le (show 0 ≤ ofReal T C * ofReal T (C0_s : ℝ) by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hT hΛ_pos.le
      linarith only [hmul, hm2, show ofReal T C * ofReal T (C0_s : ℝ) * (ofReal T (1 / D) * Λ'') =
        ofReal T C * ofReal T (C0_s : ℝ) * ofReal T (1 / D) * Λ'' by ring,
        show ofReal T C * (ofReal T (C0_s : ℝ) * A0Box hm1_s_pos Er B_int) =
          ofReal T C * ofReal T (C0_s : ℝ) * A0Box hm1_s_pos Er B_int by ring]
    have ht2 : ofReal T C * (ofReal T (C0_s : ℝ) * sqrtU T (a4Box hm1_s_pos Er B_int * A0Box hm1_s_pos Er B_int)) ≤ Λ'' / 2 := by
      have hsq := sqrtU_sq T (mul_nonneg ha4_nn hA0_nn)
      have h1 : (C * (C0_s : ℝ)) ^ 2 * ((C_rot : ℝ) * (1 / D)) ≤ 1 / 4 := by
        have hD2 : 4 * C ^ 2 * (C0_s : ℝ) ^ 2 * (C_rot : ℝ) ≤ D := le_max_right _ _
        rw [mul_one_div, mul_div_assoc', div_le_iff₀ hD_pos]; linarith [show (C * (C0_s : ℝ)) ^ 2 * (C_rot : ℝ) = C ^ 2 * (C0_s : ℝ) ^ 2 * (C_rot : ℝ) by ring]
      have hT : (ofReal T C * ofReal T (C0_s : ℝ)) ^ 2 * (ofReal T (C_rot : ℝ) * ofReal T (1 / D)) ≤ 1 / 4 := by
        rw [← map_mul, ← map_pow, ← map_mul, ← map_mul]
        simpa only [map_div₀, map_one, map_ofNat] using (ofReal_le_iff T).mpr h1
      have hCrot_nn'' : (0 : T.carrier) ≤ ofReal T (C_rot : ℝ) := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hCrot_pos.le
      have hprod := mul_le_mul ha4_le hA0_lt.le hA0_nn (mul_nonneg hCrot_nn'' hΛ_pos.le)
      have hsq_le : (ofReal T C * (ofReal T (C0_s : ℝ) * sqrtU T (a4Box hm1_s_pos Er B_int * A0Box hm1_s_pos Er B_int))) ^ 2 ≤ (Λ'' / 2) ^ 2 := by
        have hl : (ofReal T C * (ofReal T (C0_s : ℝ) * sqrtU T (a4Box hm1_s_pos Er B_int * A0Box hm1_s_pos Er B_int))) ^ 2 =
            (ofReal T C * ofReal T (C0_s : ℝ)) ^ 2 * (a4Box hm1_s_pos Er B_int * A0Box hm1_s_pos Er B_int) := by
          rw [mul_pow, mul_pow, hsq]; ring
        rw [hl]
        have hm1 := mul_le_mul_of_nonneg_left hprod (sq_nonneg (ofReal T C * ofReal T (C0_s : ℝ)))
        have hm2 := mul_le_mul_of_nonneg_right hT (sq_nonneg Λ'')
        linarith only [hm1, hm2,
          show (ofReal T C * ofReal T (C0_s : ℝ)) ^ 2 * (ofReal T (C_rot : ℝ) * Λ'' * (ofReal T (1 / D) * Λ'')) =
            (ofReal T C * ofReal T (C0_s : ℝ)) ^ 2 * (ofReal T (C_rot : ℝ) * ofReal T (1 / D)) * Λ'' ^ 2 by ring,
          show (Λ'' / 2) ^ 2 = 1 / 4 * Λ'' ^ 2 by ring]
      nlinarith only [hsq_le, hΛ_pos, mul_nonneg hC_posT.le (mul_nonneg hC0s_posT.le (sqrtU_nonneg T (a4Box hm1_s_pos Er B_int * A0Box hm1_s_pos Er B_int)))]
    have hm := mul_le_mul_of_nonneg_left hbal_Er hC_posT.le
    linarith only [hm, ht1, ht2,
      show ofReal T C * (ofReal T (C0_s : ℝ) * (A0Box hm1_s_pos Er B_int + sqrtU T (a4Box hm1_s_pos Er B_int * A0Box hm1_s_pos Er B_int))) =
        ofReal T C * (ofReal T (C0_s : ℝ) * A0Box hm1_s_pos Er B_int) +
        ofReal T C * (ofReal T (C0_s : ℝ) * sqrtU T (a4Box hm1_s_pos Er B_int * A0Box hm1_s_pos Er B_int)) by ring]
  refine ⟨ia, ib, fun j => hB_int j (by simp only [Fin.lt_def]; omega), hΛ_pos, hΔ_ab, ?_, ?_⟩
  · have hle := le_A0Box hm1_s_pos Er B_int (fun _ => ⟨0, by omega⟩)
    have hnn : 0 ≤ ((Er ib true).northNorm (Er ia true)).dualCoeff0 :=
      (dualQuartic_coeff_bounds_ultra T _ (by rw [← northNorm_self (Er ib true)]; exact northNorm_subset_mono _ (hEr_mono ia ib fun j => (hB_int j).monotone (by simp [Fin.le_def])))).1
    rw [isLittleO_pos_iff hnn hΛ_pos]; intro C hC
    have h1 := (isLittleO_pos_iff hA0_nn hΛ_pos).mp hA0_o C hC
    have hC_nn : 0 ≤ ofReal T C := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hC.le
    exact le_trans (mul_le_mul_of_nonneg_left hle hC_nn) h1
  · have hle := le_M2Box hm1_s_pos Er B_int (fun _ => ⟨0, by omega⟩)
    rw [isLittleO_pos_iff (le_max_left _ _) hΛ_pos]; intro C hC
    have h1 := (isLittleO_pos_iff hM2_nn hΛ_pos).mp hM2_o C hC
    have hC_nn : 0 ≤ ofReal T C := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hC.le
    exact le_trans (mul_le_mul_of_nonneg_left hle hC_nn) h1

end EllipseOrders
