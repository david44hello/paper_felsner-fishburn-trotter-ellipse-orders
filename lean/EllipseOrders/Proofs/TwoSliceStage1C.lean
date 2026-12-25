module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.TwoSliceStage1B

@[expose] public section

noncomputable section

/-!
# Stage 1 Finale: Case (d) South-Pole Refutation & Balanced-Box Extraction Theorem

Completes Stage 1 of Theorem 4.2 (`thm:wall1`):
1. `stage1_case_d_south`: rules out `p₁(B₀) = (0, -1)` and `p₁(B') ≠ (0, +1)` (final 2 pairs of
   Stage 1) via `R_π` + 3-color Type A/B/C + `aux_typeA_refutation` + Finite Pigeonhole +
   exact `boost_bpull_stereo_eq` / `boost_fpush_stereo_eq` + `thm_4_4_hquad`;
2. `stage1_balanced_box_extraction`: ultraproduct compactness (`UltraTree.ultra T_n defaultUltra`) +
   Product Ramsey proving the Balanced-Box Extraction Theorem (`(eq:good_box)`).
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

private lemma finite_pigeonhole_nat' {α : Type*} [Fintype α] (f : ℕ → α) :
    ∃ a : α, ∀ N : ℕ, ∃ n ≥ N, f n = a := by
  classical
  by_contra h; push Not at h
  choose N hN using h
  let M := Finset.univ.sup N
  exact hN (f M) M (Finset.le_sup (f := N) (Finset.mem_univ (f M))) rfl

/-! ### Part 4: Stage 1 Case (d) Refutation (`p₁(B₀) = (0, -1)` & `p₁(B') ≠ (0, +1)`) -/

set_option maxHeartbeats 1600000 in
/-- **Stage 1 Case (d) Refutation (Section 4.3(d), final 2 pairs)**:
If one huge box `B₀` of interior side `M_huge` in its `g_{ρ₀} ∘ T_np` frame has contiguous `M_rot`-core
`B₀*` locked to the SOUTH pole `p₁(B₀) = (0, -1)`, while every size-`M_s` sub-box `B' ⊆ B₀*` is
strictly quadratic-dominated, type-1, inf-scale, and has its OWN boosted core `B'*` locked to a point
`p₁(B') ≠ (0, +1)`, then `False`! -/
theorem stage1_case_d_south {T : UltraTree} {M : ℕ}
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
    (off : Fin 3 → ℕ) (hoff : ∀ j, off j + stage1_Mrot ≤ stage1_Mhuge)
    -- Locked south-pole witnesses on `B₀*` in `B₀`'s boosted frame `E_b`
    (hEb_nd :
      let hm_h : 1 ≤ stage1_Mhuge := by have := stage1_Mhuge_ge_mCore; have := mCoreHQ_ge_25; omega
      let e_top0 := E (fun j => B0_int j ⟨stage1_Mhuge - 1, by omega⟩) true
      let ρ₀ := sqrtU T (M2Box hm_h E B0_int / a4Box hm_h E B0_int)
      let E_b : (Fin 3 → Fin stage1_Mhuge) → Bool → ShapeEllipseU T := fun x a =>
        boostShapeEllipseU (e_top0.northNorm (E (fun j => B0_int j (x j)) a)) ρ₀
          (by
            rw [← e_top0.northNorm_self]
            exact (northNorm_subset_iff e_top0 _ _).mpr
              ((hord _ _ a true).mp ⟨fun j => (hB0 j).monotone (by change (x j).1 ≤ stage1_Mhuge - 1; omega), Or.inr rfl⟩))
          (sqrtU_pos T (div_pos hM2_0 (lt_trans hM2_0 htype1_0)))
      (∀ z, (E_b z true).nearDisk (200 * M2Box hm_h E B0_int)) ∧
      IsInfinitesimal (200 * M2Box hm_h E B0_int) ∧
      ∀ (y z : Fin 3 → Fin stage1_Mhuge),
        (∀ j, (y j).1 < off j + stage1_Mrot) →
        (∀ j, off j ≤ (z j).1) →
        ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
          (E_b z true).supportFn u < (E_b y false).supportFn u →
          IsInfinitesimal u.1 ∧ IsInfinitesimal (u.2 - (-1)))
    -- Every size-`M_s` sub-box `B' ⊆ B₀_int` is strictly quadratic-dominated, type-1, inf-scale,
    -- AND its own boosted core `B'*` avoids `(0, +1)`!
    (hsub_non_north : ∀ (B' : Fin 3 → Fin stage1_Ms → Fin stage1_Mhuge) (hB' : ∀ j, StrictMono (B' j)),
      let hm_s : 1 ≤ stage1_Ms := by have := stage1_Ms_ge; have := mCoreHQ_ge_25; omega
      let B_orig : Fin 3 → Fin stage1_Ms → Fin M := fun j i => B0_int j (B' j i)
      ∃ (hM2' : 0 < M2Box hm_s E B_orig)
        (_hdom' : IsLittleO (A0Box hm_s E B_orig + sqrtU T (a4Box hm_s E B_orig * A0Box hm_s E B_orig)) (M2Box hm_s E B_orig))
        (htype1' : M2Box hm_s E B_orig < a4Box hm_s E B_orig),
        IsInfinitesimal (sqrtU T (M2Box hm_s E B_orig / a4Box hm_s E B_orig)) ∧
        let e_top' := E (fun j => B_orig j ⟨stage1_Ms - 1, by omega⟩) true
        let ρ' := sqrtU T (M2Box hm_s E B_orig / a4Box hm_s E B_orig)
        have hρ'_pos : 0 < ρ' := sqrtU_pos T (div_pos hM2' (lt_trans hM2' htype1'))
        let E_b' : (Fin 3 → Fin stage1_Ms) → Bool → ShapeEllipseU T := fun x a =>
          boostShapeEllipseU (e_top'.northNorm (E (fun j => B_orig j (x j)) a)) ρ'
            (by
              rw [← e_top'.northNorm_self]
              exact (northNorm_subset_iff e_top' _ _).mpr
                ((hord _ _ a true).mp ⟨fun j => (hB0 j).monotone ((hB' j).monotone (by change (x j).1 ≤ stage1_Ms - 1; omega)), Or.inr rfl⟩))
            hρ'_pos
        ∃ (p' : ℝ × ℝ) (off' : Fin 3 → ℕ),
          p'.1 ^ 2 + p'.2 ^ 2 = 1 ∧ p' ≠ (0, 1) ∧
          (∀ j, off' j + mCoreHQ ≤ stage1_Ms) ∧
          ∀ (y z : Fin 3 → Fin stage1_Ms),
            (∀ j, (y j).1 < off' j + mCoreHQ) →
            (∀ j, off' j ≤ (z j).1) →
            ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
              (E_b' z true).supportFn u < (E_b' y false).supportFn u →
              IsInfinitesimal (u.1 - ofReal T p'.1) ∧ IsInfinitesimal (u.2 - ofReal T p'.2)) :
    False := by
  classical
  have hm_h : 1 ≤ stage1_Mhuge := by have := stage1_Mhuge_ge_mCore; have := mCoreHQ_ge_25; omega
  have hm_s_core : mCoreHQ ≤ stage1_Ms := by have := stage1_Ms_ge; omega
  have hm_s : 1 ≤ stage1_Ms := by have := stage1_Ms_ge; have := mCoreHQ_ge_25; omega
  set e_top0 := E (fun j => B0_int j ⟨stage1_Mhuge - 1, by omega⟩) true
  set M2_0 := M2Box hm_h E B0_int; set a4_0 := a4Box hm_h E B0_int
  have ha4_0 : 0 < a4_0 := lt_trans hM2_0 htype1_0
  set ρ₀ := sqrtU T (M2_0 / a4_0)
  have hρ0_pos : 0 < ρ₀ := sqrtU_pos T (div_pos hM2_0 ha4_0)
  have hρ0_sq : ρ₀ ^ 2 = M2_0 / a4_0 := sqrtU_sq T (div_nonneg hM2_0.le ha4_0.le)
  let E_b : (Fin 3 → Fin stage1_Mhuge) → Bool → ShapeEllipseU T := fun x a =>
    boostShapeEllipseU (e_top0.northNorm (E (fun j => B0_int j (x j)) a)) ρ₀
      (by
        rw [← e_top0.northNorm_self]
        exact (northNorm_subset_iff e_top0 _ _).mpr
          ((hord _ _ a true).mp ⟨fun j => (hB0 j).monotone (by change (x j).1 ≤ stage1_Mhuge - 1; omega), Or.inr rfl⟩))
      hρ0_pos
  obtain ⟨hEb_near, h200M2_inf, hEb_lock⟩ := hEb_nd
  set s_b := 200 * M2_0
  have hs_b0 : 0 ≤ s_b := by linarith only [hM2_0]
  have hsB_small : sB ≤ (1 / 100000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num); rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h; exact h.le
  have hmono : ∀ x y, x ≤ y → (E x true).toSet ⊆ (E y true).toSet := fun x y h => (hord x y true true).mp ⟨h, Or.inr rfl⟩
  have ha4_0_le : a4_0 ≤ 8 * sB := by
    dsimp only [a4_0, a4Box]; rw [Finset.sup'_le_iff]; intro z _
    exact (northNorm_nearDisk_of_nearDisk _ e_top0 sB hsB0 hsB_small
      (hmono _ _ fun j => (hB0 j).monotone (by change (z j).1 ≤ stage1_Mhuge - 1; omega)) (hdisk _) (hnd _) (hnd _)).2
  have ha4_0_inf : IsInfinitesimal a4_0 := by
    rw [isInfinitesimal_iff_lt]; intro ε hε; rw [abs_of_pos ha4_0]
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (ε / 8) (by positivity)
    rw [abs_of_nonneg hsB0, map_div₀, map_ofNat] at h; linarith only [h, ha4_0_le]
  -- Apply `R_π` (`rotate (piU T)`) to `E_b` on `B₀* ≅ [M_rot]³`!
  let core : Fin 3 → Fin stage1_Mrot → Fin stage1_Mhuge := fun j i => ⟨off j + i.1, by have := hoff j; omega⟩
  have hcore_mono : ∀ j, StrictMono (core j) := fun j a b h => by simp only [core, Fin.lt_def] at h ⊢; omega
  let E_rot : (Fin 3 → Fin stage1_Mrot) → Bool → ShapeEllipseU T :=
    fun x a => (E_b (fun j => core j (x j)) a).rotate (piU T)
  have hcos_pi : cosU T (piU T) = -1 := by
    simpa [cosU, piU, Real.cos_pi, map_neg, map_one] using lift1_ofReal Real.cos T Real.pi
  have hsin_pi : sinU T (piU T) = 0 := by
    simpa [sinU, piU, Real.sin_pi, map_zero] using lift1_ofReal Real.sin T Real.pi
  have hsf_pi : ∀ (e : ShapeEllipseU T) (u : T.carrier × T.carrier),
      (e.rotate (piU T)).supportFn u = e.supportFn (-u.1, -u.2) := fun e u => by
    dsimp only [rotate]; rw [e.affineMap_supportFn, hcos_pi, hsin_pi]
    simp only [neg_zero, zero_mul, add_zero, zero_add, neg_one_mul]
  have hErot_ord : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E_rot x a).toSet ⊆ (E_rot y b).toSet := fun x y a b => by
    dsimp only [E_rot, E_b]
    rw [rotate_subset_iff, ← boostShapeEllipseU_subset_iff, northNorm_subset_iff, ← hord]
    exact ⟨fun ⟨h1, h2⟩ => ⟨fun j => (hB0 j).monotone ((hcore_mono j).monotone (h1 j)), h2⟩,
           fun ⟨h1, h2⟩ => ⟨fun j => (hcore_mono j).le_iff_le.mp ((hB0 j).le_iff_le.mp (h1 j)), h2⟩⟩
  have hErot_disk : ∀ z, (E_rot z true).toSet ⊆ unitDisk2DU T := fun z => by
    have hru : ((unitDisk T).rotate (piU T)).toSet = unitDisk2DU T := by
      have := rotNP_unitDisk (T := T) (-piU T)
      simpa [rotNP, neg_neg] using this
    rw [← hru]; exact (rotate_subset_iff _ _ _).mpr (by rw [unitDisk_toSet]; exact boostShapeEllipseU_subset_unitDisk T _ _ _ hρ0_pos)
  have hErot_nd : ∀ z, (E_rot z true).nearDisk s_b := fun z α => by
    dsimp only [E_rot]; rw [rotate_supportTheta]; exact hEb_near _ _
  -- Every witness `u` of `E_rot(y, A) ⊈ E_rot(z, B)` concentrates infinitesimally at `(0, +1)`!
  have hErot_wit : ∀ y z u, u.1 ^ 2 + u.2 ^ 2 = 1 → (E_rot z true).supportFn u < (E_rot y false).supportFn u →
      u ≠ (0, -1) ∧ IsInfinitesimal (u.1 / (1 + u.2)) := fun y z u hu hsep => by
    rw [hsf_pi, hsf_pi] at hsep
    have hlock := hEb_lock (fun j => core j (y j)) (fun j => core j (z j))
      (fun j => by dsimp only [core]; exact Nat.add_lt_add_left (y j).2 (off j))
      (fun j => by dsimp only [core]; exact Nat.le_add_right _ _)
      (-u.1, -u.2) (by linarith) hsep
    have hu1_inf : IsInfinitesimal u.1 := by simpa using hlock.1.neg
    have hu2_inf : IsInfinitesimal (u.2 - 1) := by
      have heq : u.2 - 1 = -(-u.2 - -1) := by ring
      rw [heq]; exact hlock.2.neg
    have hu2_gt : (1 / 2 : T.carrier) < u.2 := by
      have h := (isInfinitesimal_iff_lt.mp hu2_inf) (1 / 2) (by norm_num)
      rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_lt.mp h).1]
    have hne : u ≠ (0, -1) := fun h => by rw [h] at hu2_gt; norm_num at hu2_gt
    have hinv_fin : IsFinite (1 + u.2)⁻¹ := ⟨1, by
      rw [abs_of_pos (inv_pos.mpr (by linarith)), map_one, inv_le_one₀ (by linarith)]; linarith⟩
    exact ⟨hne, by rw [div_eq_mul_inv]; exact hu1_inf.mul_finite hinv_fin⟩
  -- Exact coefficient swap under `R_π` for any size-`M_s` sub-box `B' ⊆ B₀*`!
  have hrot_coeffs : ∀ (B' : Fin 3 → Fin stage1_Ms → Fin stage1_Mrot),
      let B_b : Fin 3 → Fin stage1_Ms → Fin stage1_Mhuge := fun j i => core j (B' j i)
      A0Box hm_s E_rot B' = a4Box hm_s E_b B_b ∧
      M2Box hm_s E_rot B' = M2Box hm_s E_b B_b ∧
      a4Box hm_s E_rot B' = A0Box hm_s E_b B_b := fun B' => by
    have hpt : ∀ z : Fin 3 → Fin stage1_Ms,
        (boxNorthNorm hm_s E_rot B' z).dualCoeff0 = (boxNorthNorm hm_s E_b (fun j i => core j (B' j i)) z).dualCoeff4 ∧
        (boxNorthNorm hm_s E_rot B' z).dualCoeff2 = (boxNorthNorm hm_s E_b (fun j i => core j (B' j i)) z).dualCoeff2 ∧
        (boxNorthNorm hm_s E_rot B' z).dualCoeff4 = (boxNorthNorm hm_s E_b (fun j i => core j (B' j i)) z).dualCoeff0 := fun z => by
      dsimp only [boxNorthNorm, E_rot]
      have h1 := rotate_pi_northNorm_and_coeffs (E_b (fun j => core j (B' j ⟨stage1_Ms - 1, by omega⟩)) true)
        (E_b (fun j => core j (B' j (z j))) true)
      rw [h1.1]
      have h2 := rotate_pi_northNorm_and_coeffs (E_b (fun j => core j (B' j ⟨stage1_Ms - 1, by omega⟩)) true)
        ((E_b (fun j => core j (B' j ⟨stage1_Ms - 1, by omega⟩)) true).northNorm (E_b (fun j => core j (B' j (z j))) true))
      exact ⟨h2.2.1, h2.2.2.1, h2.2.2.2⟩
    refine ⟨?_, ?_, ?_⟩
    · unfold A0Box a4Box; congr 1; ext z; exact (hpt z).1
    · unfold M2Box; congr 1; ext z; rw [(hpt z).2.1]
    · unfold a4Box A0Box; congr 1; ext z; exact (hpt z).2.2
  -- For each `k : ℕ`, 3-color `(M_s + 2)³`-boxes in `B₀*` into Type A(`k+100`) / Type B(`k+100`) / Type C(`k+100`)!
  set mA := stage1_mA stage1_Ms hm_s_core
  set mHQ := stage1_MHQ stage1_Ms hm_s_core
  set L_ram := max mA mHQ
  have hram_spec := Classical.choose_spec (product_ramsey_kbox 3 (stage1_Ms + 2) 3 L_ram (by norm_num))
  have hMrot_ge_ram : Classical.choose (product_ramsey_kbox 3 (stage1_Ms + 2) 3 L_ram (by norm_num)) ≤ stage1_Mrot :=
    le_max_right _ _
  have hBC_k : ∀ k : ℕ, ∃ (G : Fin 3 → Fin mHQ → Fin stage1_Mrot) (isC : Bool), (∀ j, StrictMono (G j)) ∧
      ∀ (B : Fin 3 → Fin (stage1_Ms + 2) → Fin mHQ), (∀ j, StrictMono (B j)) →
        let B_int : Fin 3 → Fin stage1_Ms → Fin stage1_Mrot := fun j i => G j (B j ⟨i.1 + 1, by omega⟩)
        if isC then
          ofReal T (k + 100) * A0Box hm_s E_rot B_int < a4Box hm_s E_rot B_int ∧
          M2Box hm_s E_rot B_int < a4Box hm_s E_rot B_int
        else
          ofReal T (k + 100) * A0Box hm_s E_rot B_int < M2Box hm_s E_rot B_int ∧
          a4Box hm_s E_rot B_int ≤ M2Box hm_s E_rot B_int := by
    intro k
    let col : (Fin 3 → Fin (stage1_Ms + 2) → Fin (Classical.choose (product_ramsey_kbox 3 (stage1_Ms + 2) 3 L_ram (by norm_num)))) → Fin 3 :=
      fun B =>
        let B_int : Fin 3 → Fin stage1_Ms → Fin stage1_Mrot :=
          fun j i => ⟨(B j ⟨i.1 + 1, by omega⟩).1, lt_of_lt_of_le (B j _).2 hMrot_ge_ram⟩
        if max (M2Box hm_s E_rot B_int) (a4Box hm_s E_rot B_int) ≤ ofReal T (k + 100) * A0Box hm_s E_rot B_int then 0
        else if a4Box hm_s E_rot B_int ≤ M2Box hm_s E_rot B_int then 1 else 2
    obtain ⟨ι, cStar, hι, hmono_c⟩ := hram_spec col
    fin_cases cStar
    · -- Color 0: Type-A(`k + 100`) contradicts `aux_typeA_refutation`!
      exfalso
      let S : Fin 3 → Fin mA → Fin stage1_Mrot := fun j i =>
        ⟨(ι j ⟨i.1, lt_of_lt_of_le i.2 (le_max_left _ _)⟩).1, lt_of_lt_of_le (ι j _).2 hMrot_ge_ram⟩
      have hS : ∀ j, StrictMono (S j) := fun j a b h => hι j h
      let E_A : (Fin 3 → Fin mA) → Bool → ShapeEllipseU T := fun x a => E_rot (fun j => S j (x j)) a
      refine (Classical.choose_spec (aux_typeA_refutation stage1_Ms hm_s_core)).2 T E_A (k + 100) (by omega)
        (fun x y a b => by
          rw [← hErot_ord]
          exact and_congr_left' ⟨fun h j => (hS j).monotone (h j), fun h j => (hS j).le_iff_le.mp (h j)⟩)
        (fun z => hErot_disk _)
        ⟨s_b, hs_b0, h200M2_inf, fun z => hErot_nd _⟩
        (fun y z u hu hsep => hErot_wit _ _ u hu hsep)
        (fun B hB => ?_)
      let B_ram : Fin 3 → Fin (stage1_Ms + 2) → Fin L_ram := fun j i => ⟨(B j i).1, lt_of_lt_of_le (B j i).2 (le_max_left _ _)⟩
      have hcol := hmono_c B_ram (fun j a b h => hB j h)
      dsimp only [col] at hcol
      split_ifs at hcol with hle
      · have hmap : ofReal T ((k + 100 : ℕ) : ℝ) = ofReal T (k + 100) := by push_cast; rfl
        change M2Box hm_s E_rot (fun j i => S j (B j ⟨i.1 + 1, by omega⟩)) ≤
            ofReal T ((k + 100 : ℕ) : ℝ) * A0Box hm_s E_rot (fun j i => S j (B j ⟨i.1 + 1, by omega⟩)) ∧
          a4Box hm_s E_rot (fun j i => S j (B j ⟨i.1 + 1, by omega⟩)) ≤
            ofReal T ((k + 100 : ℕ) : ℝ) * A0Box hm_s E_rot (fun j i => S j (B j ⟨i.1 + 1, by omega⟩))
        rw [hmap]
        exact ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩
      · exact absurd hcol (by decide)
      · exact absurd hcol (by decide)
    · -- Color 1: Type-B(`k + 100`) on `mHQ`!
      let G : Fin 3 → Fin mHQ → Fin stage1_Mrot := fun j i =>
        ⟨(ι j ⟨i.1, lt_of_lt_of_le i.2 (le_max_right _ _)⟩).1, lt_of_lt_of_le (ι j _).2 hMrot_ge_ram⟩
      refine ⟨G, false, fun j a b h => hι j h, fun B hB => ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      let B_ram : Fin 3 → Fin (stage1_Ms + 2) → Fin L_ram := fun j i => ⟨(B j i).1, lt_of_lt_of_le (B j i).2 (le_max_right _ _)⟩
      have hcol := hmono_c B_ram (fun j a b h => hB j h)
      dsimp only [col] at hcol
      split_ifs at hcol with h1 h2
      · exact absurd hcol (by decide)
      · push Not at h1; rw [max_eq_left h2] at h1; exact ⟨h1, h2⟩
      · exact absurd hcol (by decide)
    · -- Color 2: Type-C(`k + 100`) on `mHQ`!
      let G : Fin 3 → Fin mHQ → Fin stage1_Mrot := fun j i =>
        ⟨(ι j ⟨i.1, lt_of_lt_of_le i.2 (le_max_right _ _)⟩).1, lt_of_lt_of_le (ι j _).2 hMrot_ge_ram⟩
      refine ⟨G, true, fun j a b h => hι j h, fun B hB => ?_⟩
      simp only [↓reduceIte]
      let B_ram : Fin 3 → Fin (stage1_Ms + 2) → Fin L_ram := fun j i => ⟨(B j i).1, lt_of_lt_of_le (B j i).2 (le_max_right _ _)⟩
      have hcol := hmono_c B_ram (fun j a b h => hB j h)
      dsimp only [col] at hcol
      split_ifs at hcol with h1 h2
      · exact absurd hcol (by decide)
      · exact absurd hcol (by decide)
      · push Not at h1 h2; rw [max_eq_right h2.le] at h1; exact ⟨h1, h2⟩
  -- Finite Pigeonhole over `(G, isC)`!
  choose G_seq isC_seq hG_mono hG_prop using hBC_k
  obtain ⟨⟨⟨G_star, hGs_mono⟩, isC_star⟩, hGs_inf⟩ :=
    finite_pigeonhole_nat' (fun k => ((⟨G_seq k, hG_mono k⟩ : { G : Fin 3 → Fin mHQ → Fin stage1_Mrot // ∀ j, StrictMono (G j) }), isC_seq k))
  -- Build `IsHQuad` on `E_hq := E_rot ∘ G_star` (in BOTH Type-B and Type-C!) to contradict `thm_4_4_hquad`!
  let E_hq : (Fin 3 → Fin mHQ) → Bool → ShapeEllipseU T := fun x a => E_rot (fun j => G_star j (x j)) a
  refine (Classical.choose_spec (thm_4_4_hquad stage1_Ms hm_s_core)).2 T E_hq ?_
  refine ⟨hm_s_core,
    fun x y a b => by rw [← hErot_ord]; exact and_congr_left' ⟨fun h j => (hGs_mono j).monotone (h j), fun h j => (hGs_mono j).le_iff_le.mp (h j)⟩,
    fun z => hErot_disk _,
    ⟨s_b, hs_b0, h200M2_inf, fun z => hErot_nd _⟩,
    fun B hB => ?_⟩
  set B_int : Fin 3 → Fin stage1_Ms → Fin stage1_Mrot := fun j i => G_star j (B j ⟨i.1 + 1, by omega⟩)
  have hB_int : ∀ j, StrictMono (B_int j) := fun j a b h => hGs_mono j (hB j (by simp only [Fin.lt_def] at h ⊢; omega))
  set B_b : Fin 3 → Fin stage1_Ms → Fin stage1_Mhuge := fun j i => core j (B_int j i)
  have hB_b : ∀ j, StrictMono (B_b j) := fun j => (hcore_mono j).comp (hB_int j)
  set B_orig : Fin 3 → Fin stage1_Ms → Fin M := fun j i => B0_int j (B_b j i)
  have hB_orig : ∀ j, StrictMono (B_orig j) := fun j => (hB0 j).comp (hB_b j)
  -- Pull boost equivalence and original-frame properties of `B_b`!
  obtain ⟨lam, hlam_lo, hlam_hi, hA0b_lo, hA0b_hi, hM2b_lo, hM2b_hi, ha4b_lo, ha4b_hi⟩ :=
    boosted_subbox_dualCoeff_equiv hm_h hm_s E sB hsB0 hsB_inf hord hdisk hnd B0_int hB0 hM2_0 hdom_0 htype1_0 hρ0_inf B_b hB_b
  obtain ⟨hM2_o_pos, hdom_o, htype1_o, hρ'_inf, p', off', hp'_unit, hp'_ne, hoff', hEb'_lock⟩ := hsub_non_north B_b hB_b
  have hrc := hrot_coeffs B_int
  have hmono_rot : ∀ x y, x ≤ y → (E_rot x true).toSet ⊆ (E_rot y true).toSet := fun x y h => (hErot_ord x y true true).mp ⟨h, Or.inr rfl⟩
  have hA0r_nn : 0 ≤ A0Box hm_s E_rot B_int := A0Box_nonneg hm_s hmono_rot B_int hB_int
  have ha4r_nn : 0 ≤ a4Box hm_s E_rot B_int := a4Box_nonneg hm_s hmono_rot B_int hB_int
  have hM2r_pos : 0 < M2Box hm_s E_rot B_int := by rw [hrc.2.1]; linarith only [hM2b_lo, hM2_o_pos]
  have hlam_pos : 0 < lam := lt_of_lt_of_le hρ0_pos hlam_lo
  -- `√(a4_rot * A0_rot) ≪ M2_rot` directly from boost invariance!
  have hsq_rot_o : IsLittleO (sqrtU T (a4Box hm_s E_rot B_int * A0Box hm_s E_rot B_int)) (M2Box hm_s E_rot B_int) := by
    have hA0o_nn : 0 ≤ A0Box hm_s E B_orig := A0Box_nonneg hm_s hmono B_orig hB_orig
    have ha4o_nn : 0 ≤ a4Box hm_s E B_orig := a4Box_nonneg hm_s hmono B_orig hB_orig
    have hprod_le : a4Box hm_s E_rot B_int * A0Box hm_s E_rot B_int ≤ 4 * (a4Box hm_s E B_orig * A0Box hm_s E B_orig) := by
      rw [hrc.1, hrc.2.2]
      have ha4b_nn : 0 ≤ a4Box hm_s E_b B_b := by rw [← hrc.1]; exact hA0r_nn
      have h1 := mul_le_mul hA0b_hi ha4b_hi ha4b_nn (mul_nonneg (by positivity) hA0o_nn)
      have hsimp : (2 * lam⁻¹ ^ 2 * A0Box hm_s E B_orig) * (2 * lam ^ 2 * a4Box hm_s E B_orig) =
          4 * (a4Box hm_s E B_orig * A0Box hm_s E B_orig) := by field_simp [hlam_pos.ne']; ring
      linarith only [h1, hsimp]
    have hsq_le : sqrtU T (a4Box hm_s E_rot B_int * A0Box hm_s E_rot B_int) ≤ 2 * sqrtU T (a4Box hm_s E B_orig * A0Box hm_s E B_orig) := by
      have h1 := sqrtU_le_sqrtU T hprod_le
      rw [sqrtU_mul T (by norm_num : (0 : T.carrier) ≤ 4)] at h1
      have h4 : sqrtU T (4 : T.carrier) = 2 := by
        have hsq := sqrtU_sq T (by norm_num : (0 : T.carrier) ≤ 4); nlinarith only [hsq, sqrtU_nonneg T (4 : T.carrier)]
      rwa [h4] at h1
    rw [isLittleO_pos_iff (sqrtU_nonneg _ _) hM2r_pos]
    intro C hC
    have h1 := (isLittleO_pos_iff (add_nonneg hA0o_nn (sqrtU_nonneg _ _)) hM2_o_pos).mp hdom_o (4 * C) (by positivity)
    rw [map_mul, map_ofNat] at h1
    have hC_pos : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
    have h2 : ofReal T C * sqrtU T (a4Box hm_s E_rot B_int * A0Box hm_s E_rot B_int) ≤
        2 * ofReal T C * sqrtU T (a4Box hm_s E B_orig * A0Box hm_s E B_orig) := by
      have := mul_le_mul_of_nonneg_left hsq_le hC_pos.le; linarith only [this]
    have h3 : 4 * ofReal T C * sqrtU T (a4Box hm_s E B_orig * A0Box hm_s E B_orig) ≤ M2Box hm_s E B_orig := by
      nlinarith only [h1, hA0o_nn, hC_pos]
    rw [hrc.2.1]; linarith only [h2, h3, hM2b_lo]
  cases hC : isC_star
  · -- Type-B (`a4_rot ≤ M2_rot` and `A0_rot ≪ M2_rot`)!
    have hB_all : ∀ k : ℕ, ∃ k' ≥ k,
        ofReal T (k' + 100) * A0Box hm_s E_rot B_int < M2Box hm_s E_rot B_int ∧
        a4Box hm_s E_rot B_int ≤ M2Box hm_s E_rot B_int := fun k => by
      obtain ⟨k', hk', heq⟩ := hGs_inf k
      have hGeq : G_seq k' = G_star := congrArg (fun p => p.1.1) heq
      have hCeq : isC_seq k' = false := by have := congrArg Prod.snd heq; rwa [hC] at this
      have hp := hG_prop k' B hB; rw [hGeq, hCeq] at hp; simp only [Bool.false_eq_true, ↓reduceIte] at hp
      exact ⟨k', hk', hp⟩
    have ha4_le_M2 : a4Box hm_s E_rot B_int ≤ M2Box hm_s E_rot B_int := (hB_all 0).choose_spec.2.2
    have hA0_o : IsLittleO (A0Box hm_s E_rot B_int) (M2Box hm_s E_rot B_int) := by
      rw [isLittleO_pos_iff hA0r_nn hM2r_pos]; intro C hC'
      obtain ⟨k', hk', hlt, _⟩ := hB_all (Nat.ceil C + 1)
      have hC_le : ofReal T C ≤ ofReal T (k' + 100) := by
        have hR : C ≤ (k' + 100 : ℝ) := by
          have h1 := Nat.le_ceil C
          have h2 : (Nat.ceil C + 1 : ℝ) ≤ k' := by exact_mod_cast hk'
          linarith
        exact (ofReal_le_iff T).mpr hR
      exact le_trans (mul_le_mul_of_nonneg_right hC_le hA0r_nn) hlt.le
    have hdom_rot : IsLittleO (A0Box hm_s E_rot B_int + sqrtU T (a4Box hm_s E_rot B_int * A0Box hm_s E_rot B_int)) (M2Box hm_s E_rot B_int) := by
      rw [isLittleO_pos_iff (add_nonneg hA0r_nn (sqrtU_nonneg _ _)) hM2r_pos]; intro C hC'
      have h1 := (isLittleO_pos_iff hA0r_nn hM2r_pos).mp hA0_o (2 * C) (by positivity)
      have h2 := (isLittleO_pos_iff (sqrtU_nonneg _ _) hM2r_pos).mp hsq_rot_o (2 * C) (by positivity)
      rw [map_mul, map_ofNat] at h1 h2; linarith only [h1, h2]
    refine ⟨hM2r_pos, hdom_rot, fun _ => 0, fun _ => by simp; exact hm_s_core, fun y z _ _ u hu hsep => ?_⟩
    obtain ⟨hne, hw_inf⟩ := hErot_wit _ _ u hu hsep
    refine ⟨hne, hw_inf, ?_⟩
    set w := u.1 / (1 + u.2)
    change IsLittleO (a4Box hm_s E_rot B_int * w ^ 2) (M2Box hm_s E_rot B_int)
    rw [isLittleO_pos_iff (mul_nonneg ha4r_nn (sq_nonneg w)) hM2r_pos]; intro C hC'
    have hw2_lt : w ^ 2 ≤ (ofReal T C)⁻¹ := by
      have h := (isInfinitesimal_iff_lt.mp hw_inf) (1 / Real.sqrt (C + 1)) (by positivity)
      have hsq := pow_le_pow_left₀ (abs_nonneg w) h.le 2; rw [sq_abs] at hsq
      have hR : (1 / Real.sqrt (C + 1)) ^ 2 ≤ C⁻¹ := by
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity), one_div]; exact inv_anti₀ hC' (by linarith)
      have hT := (ofReal_le_iff T).mpr hR; rw [map_pow, map_inv₀] at hT; exact le_trans hsq hT
    have hC_pos : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC'
    have h1 : ofReal T C * w ^ 2 ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hw2_lt hC_pos.le; rwa [mul_inv_cancel₀ hC_pos.ne'] at this
    have h2 := mul_le_mul_of_nonneg_right h1 hM2r_pos.le; rw [one_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha4_le_M2 (sq_nonneg w)) hC_pos.le
    linarith only [h2, h3, show ofReal T C * (M2Box hm_s E_rot B_int * w ^ 2) = ofReal T C * w ^ 2 * M2Box hm_s E_rot B_int by ring]
  · -- Type-C (`M2_rot < a4_rot` and `√(a4_rot * A0_rot) ≪ M2_rot` ⇒ `A0_rot ≪ M2_rot` AND pullback contradicts `p' ≠ (0, 1)`!)
    have hC_0 : M2Box hm_s E_rot B_int < a4Box hm_s E_rot B_int := by
      obtain ⟨k', _, heq⟩ := hGs_inf 0
      have hGeq : G_seq k' = G_star := congrArg (fun p => p.1.1) heq
      have hCeq : isC_seq k' = true := by have := congrArg Prod.snd heq; rwa [hC] at this
      have hp := hG_prop k' B hB; rw [hGeq, hCeq] at hp; simp only [↓reduceIte] at hp; exact hp.2
    have hA0_o : IsLittleO (A0Box hm_s E_rot B_int) (M2Box hm_s E_rot B_int) := by
      rw [isLittleO_pos_iff hA0r_nn hM2r_pos]; intro C hC'
      have h1 := (isLittleO_pos_iff (sqrtU_nonneg _ _) hM2r_pos).mp hsq_rot_o (Real.sqrt C + 1) (by positivity)
      have hC_pos : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC'
      have hsq_pos : 0 < ofReal T (Real.sqrt C + 1) := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
      have hsq := pow_le_pow_left₀ (mul_nonneg hsq_pos.le (sqrtU_nonneg _ _)) h1 2
      rw [mul_pow, sqrtU_sq T (mul_nonneg ha4r_nn hA0r_nn)] at hsq
      have hC_le : ofReal T C ≤ ofReal T (Real.sqrt C + 1) ^ 2 := by
        have hR : C ≤ (Real.sqrt C + 1) ^ 2 := by nlinarith [Real.sq_sqrt hC'.le, Real.sqrt_nonneg C]
        have hT := (ofReal_le_iff T).mpr hR; rwa [map_pow] at hT
      have hprod : ofReal T C * (M2Box hm_s E_rot B_int * A0Box hm_s E_rot B_int) ≤ M2Box hm_s E_rot B_int ^ 2 := by
        have h2 := mul_le_mul_of_nonneg_right hC_le (mul_nonneg ha4r_nn hA0r_nn)
        have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC_0.le hA0r_nn) hC_pos.le
        exact le_trans h3 (le_trans h2 hsq)
      nlinarith only [hprod, hM2r_pos]
    have hdom_rot : IsLittleO (A0Box hm_s E_rot B_int + sqrtU T (a4Box hm_s E_rot B_int * A0Box hm_s E_rot B_int)) (M2Box hm_s E_rot B_int) := by
      rw [isLittleO_pos_iff (add_nonneg hA0r_nn (sqrtU_nonneg _ _)) hM2r_pos]; intro C hC'
      have h1 := (isLittleO_pos_iff hA0r_nn hM2r_pos).mp hA0_o (2 * C) (by positivity)
      have h2 := (isLittleO_pos_iff (sqrtU_nonneg _ _) hM2r_pos).mp hsq_rot_o (2 * C) (by positivity)
      rw [map_mul, map_ofNat] at h1 h2; linarith only [h1, h2]
    -- Use `off'` (the `mCoreHQ`-core of `B'` in `E_b'` where witnesses lock to `p' ≠ (0, 1)`)!
    refine ⟨hM2r_pos, hdom_rot, off', hoff', fun y z hy ⟨z', hz'⟩ u hu hsep => ?_⟩
    obtain ⟨hne, hw_inf⟩ := hErot_wit _ _ u hu hsep
    refine ⟨hne, hw_inf, ?_⟩
    set w_rot := u.1 / (1 + u.2)
    -- Prove `IsLittleO (a4Box_rot * w_rot ^ 2) M2Box_rot` by contradiction via pullback → `E_b'`!
    change IsLittleO (a4Box hm_s E_rot B_int * w_rot ^ 2) (M2Box hm_s E_rot B_int)
    rw [isLittleO_pos_iff (mul_nonneg ha4r_nn (sq_nonneg w_rot)) hM2r_pos]
    intro C hC'
    by_contra hgt; push Not at hgt
    have hw_ne0 : w_rot ≠ 0 := by
      intro h0; rw [h0, zero_pow (by norm_num), mul_zero, mul_zero] at hgt; linarith only [hgt, hM2r_pos]
    have hw2_pos : 0 < w_rot ^ 2 := sq_pos_of_ne_zero hw_ne0
    have hC_pos : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC'
    -- So `ρ₀² / w_rot² ≤ 16 C * (A0_orig / M2_orig)` (infinitesimal!) AND `(ρ₀ / |w_rot|) ≪ ρ' = √(M2_orig / a4_orig)`!
    have hA0o_nn : 0 ≤ A0Box hm_s E B_orig := A0Box_nonneg hm_s hmono B_orig hB_orig
    have ha4o_pos : 0 < a4Box hm_s E B_orig := lt_trans hM2_o_pos htype1_o
    have hρ0_w2_le : ρ₀ ^ 2 / w_rot ^ 2 ≤ 16 * ofReal T C * (A0Box hm_s E B_orig / M2Box hm_s E B_orig) := by
      have ha4r_le : a4Box hm_s E_rot B_int ≤ 2 * ρ₀⁻¹ ^ 2 * A0Box hm_s E B_orig := by
        rw [hrc.2.2]
        have hinv : lam⁻¹ ^ 2 ≤ ρ₀⁻¹ ^ 2 := pow_le_pow_left₀ (inv_pos.mpr hlam_pos).le ((inv_le_inv₀ hlam_pos hρ0_pos).mpr hlam_lo) 2
        have h1 := mul_le_mul_of_nonneg_right hinv hA0o_nn
        linarith only [hA0b_hi, h1]
      have hM2r_ge : (1 / 2 : T.carrier) * M2Box hm_s E B_orig ≤ M2Box hm_s E_rot B_int := by rw [hrc.2.1]; exact hM2b_lo
      have hstep : M2Box hm_s E B_orig ≤ 4 * ofReal T C * ρ₀⁻¹ ^ 2 * A0Box hm_s E B_orig * w_rot ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha4r_le hw2_pos.le) hC_pos.le
        have h2 : (1 / 2 : T.carrier) * M2Box hm_s E B_orig ≤ 2 * ofReal T C * ρ₀⁻¹ ^ 2 * A0Box hm_s E B_orig * w_rot ^ 2 := by
          linarith only [hM2r_ge, hgt, h1, show ofReal T C * (2 * ρ₀⁻¹ ^ 2 * A0Box hm_s E B_orig * w_rot ^ 2) =
            2 * ofReal T C * ρ₀⁻¹ ^ 2 * A0Box hm_s E B_orig * w_rot ^ 2 by ring]
        linarith only [h2]
      rw [div_le_iff₀ hw2_pos, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hM2_o_pos]
      have hmul := mul_le_mul_of_nonneg_left hstep (sq_nonneg ρ₀)
      have hsimp : ρ₀ ^ 2 * (4 * ofReal T C * ρ₀⁻¹ ^ 2 * A0Box hm_s E B_orig * w_rot ^ 2) =
          4 * ofReal T C * A0Box hm_s E B_orig * w_rot ^ 2 := by field_simp [hρ0_pos.ne']
      nlinarith only [hmul, hsimp, hM2_o_pos, hA0o_nn, hC_pos, hw2_pos]
    have hρ0_w_inf : IsInfinitesimal (ρ₀ / w_rot) := by
      rw [isInfinitesimal_iff_lt]; intro ε hε
      have hA0_lt := isLittleO_lt_mul_of_pos hdom_o (add_nonneg hA0o_nn (sqrtU_nonneg _ _)) hM2_o_pos
        (by positivity : (0 : ℝ) < ε ^ 2 / (16 * C))
      have hA0_div : 16 * ofReal T C * (A0Box hm_s E B_orig / M2Box hm_s E B_orig) < ofReal T ε ^ 2 := by
        rw [mul_div_assoc', div_lt_iff₀ hM2_o_pos]
        have hmap : ofReal T (ε ^ 2 / (16 * C)) * M2Box hm_s E B_orig = ofReal T ε ^ 2 / (16 * ofReal T C) * M2Box hm_s E B_orig := by
          rw [map_div₀, map_pow, map_mul, map_ofNat]
        rw [hmap] at hA0_lt
        have h1 : A0Box hm_s E B_orig < ofReal T ε ^ 2 / (16 * ofReal T C) * M2Box hm_s E B_orig := by
          linarith [sqrtU_nonneg T (a4Box hm_s E B_orig * A0Box hm_s E B_orig)]
        have h2 := mul_lt_mul_of_pos_left h1 (by positivity : (0 : T.carrier) < 16 * ofReal T C)
        have hsimp : 16 * ofReal T C * (ofReal T ε ^ 2 / (16 * ofReal T C) * M2Box hm_s E B_orig) = ofReal T ε ^ 2 * M2Box hm_s E B_orig := by
          field_simp [hC_pos.ne']
        linarith only [h2, hsimp]
      have hsq : (ρ₀ / w_rot) ^ 2 < ofReal T ε ^ 2 := by rw [div_pow]; exact lt_of_le_of_lt hρ0_w2_le hA0_div
      rw [← sq_abs (ρ₀ / w_rot)] at hsq
      have hε_pos : 0 < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
      nlinarith only [hsq, abs_nonneg (ρ₀ / w_rot), hε_pos]
    set ρ' := sqrtU T (M2Box hm_s E B_orig / a4Box hm_s E B_orig)
    have hρ'_pos : 0 < ρ' := sqrtU_pos T (div_pos hM2_o_pos ha4o_pos)
    have hρ'_sq : ρ' ^ 2 = M2Box hm_s E B_orig / a4Box hm_s E B_orig := sqrtU_sq T (div_nonneg hM2_o_pos.le ha4o_pos.le)
    have hρ0_w_o_ρ' : IsLittleO |ρ₀ / w_rot| ρ' := by
      rw [isLittleO_pos_iff (abs_nonneg _) hρ'_pos]; intro K hK
      have h1 := isLittleO_lt_mul_of_pos hdom_o (add_nonneg hA0o_nn (sqrtU_nonneg _ _)) hM2_o_pos
        (by positivity : (0 : ℝ) < 1 / (4 * K * Real.sqrt C))
      have hsq_lt : sqrtU T (a4Box hm_s E B_orig * A0Box hm_s E B_orig) < ofReal T (1 / (4 * K * Real.sqrt C)) * M2Box hm_s E B_orig := by
        linarith only [h1, hA0o_nn]
      have hsq2 : (a4Box hm_s E B_orig * A0Box hm_s E B_orig) ≤ (1 / (16 * ofReal T K ^ 2 * ofReal T C)) * M2Box hm_s E B_orig ^ 2 := by
        have h2 := pow_le_pow_left₀ (sqrtU_nonneg _ _) hsq_lt.le 2
        rw [sqrtU_sq T (mul_nonneg ha4o_pos.le hA0o_nn), mul_pow] at h2
        have hmap : ofReal T (1 / (4 * K * Real.sqrt C)) ^ 2 = 1 / (16 * ofReal T K ^ 2 * ofReal T C) := by
          rw [← map_pow]
          have hR : (1 / (4 * K * Real.sqrt C)) ^ 2 = 1 / (16 * K ^ 2 * C) := by
            rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt hC'.le]; ring
          rw [hR, map_div₀, map_one, map_mul, map_mul, map_pow, map_ofNat]
        rwa [hmap] at h2
      have hK_pos : 0 < ofReal T K := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hK
      have hratio : (ofReal T K * |ρ₀ / w_rot|) ^ 2 ≤ ρ' ^ 2 := by
        rw [mul_pow, sq_abs, div_pow, hρ'_sq]
        have h1' := mul_le_mul_of_nonneg_left hρ0_w2_le (sq_nonneg (ofReal T K))
        have h2' : ofReal T K ^ 2 * (16 * ofReal T C * (A0Box hm_s E B_orig / M2Box hm_s E B_orig)) ≤
            M2Box hm_s E B_orig / a4Box hm_s E B_orig := by
          rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hM2_o_pos ha4o_pos]
          have h3 := mul_le_mul_of_nonneg_left hsq2 (by positivity : (0 : T.carrier) ≤ 16 * ofReal T K ^ 2 * ofReal T C)
          have hsimp : 16 * ofReal T K ^ 2 * ofReal T C * (1 / (16 * ofReal T K ^ 2 * ofReal T C) * M2Box hm_s E B_orig ^ 2) =
              M2Box hm_s E B_orig ^ 2 := by field_simp [hK_pos.ne', hC_pos.ne']
          linarith only [h3, hsimp, show ofReal T K ^ 2 * (16 * ofReal T C * A0Box hm_s E B_orig) * a4Box hm_s E B_orig =
            16 * ofReal T K ^ 2 * ofReal T C * (a4Box hm_s E B_orig * A0Box hm_s E B_orig) by ring,
            show M2Box hm_s E B_orig * M2Box hm_s E B_orig = M2Box hm_s E B_orig ^ 2 by ring]
        exact le_trans h1' h2'
      nlinarith only [hratio, hK_pos, abs_nonneg (ρ₀ / w_rot), hρ'_pos]
    -- Step 1: Undo `R_π` and `g_{ρ₀}` to get separating normal `u_H` in `e_top0.northNorm` frame!
    set y_h : Fin 3 → Fin stage1_Mhuge := fun j => core j (G_star j (y j))
    set z_h : Fin 3 → Fin stage1_Mhuge := fun j => core j (G_star j (z j))
    set H_y := e_top0.northNorm (E (fun j => B0_int j (y_h j)) false)
    set H_z := e_top0.northNorm (E (fun j => B0_int j (z_h j)) true)
    have hHy_B : H_y.toSet ⊆ unitDisk2DU T := by
      rw [← e_top0.northNorm_self]; exact (northNorm_subset_iff e_top0 _ _).mpr
        ((hord _ _ false true).mp ⟨fun j => (hB0 j).monotone (by change (y_h j).1 ≤ stage1_Mhuge - 1; omega), Or.inr rfl⟩)
    have hHz_B : H_z.toSet ⊆ unitDisk2DU T := by
      rw [← e_top0.northNorm_self]; exact (northNorm_subset_iff e_top0 _ _).mpr
        ((hord _ _ true true).mp ⟨fun j => (hB0 j).monotone (by change (z_h j).1 ≤ stage1_Mhuge - 1; omega), Or.inr rfl⟩)
    -- `u_b := -u = uStereoU T (-1 / w_rot)` separates `E_b(y_h, A) ⊈ E_b(z_h, B)`!
    set w_b := -w_rot⁻¹
    have hu_b_eq : uStereoU T w_b = (-u.1, -u.2) := by
      have huw := (uStereoU_eq_of_ne_south hu hne).2
      have hu1 : u.1 = 2 * w_rot / (1 + w_rot ^ 2) := (congrArg Prod.fst huw).symm
      have hu2 : u.2 = (1 - w_rot ^ 2) / (1 + w_rot ^ 2) := (congrArg Prod.snd huw).symm
      have h1w : (1 + w_rot ^ 2 : T.carrier) ≠ 0 := by positivity
      have h1wb : (1 + w_b ^ 2 : T.carrier) ≠ 0 := by positivity
      unfold uStereoU; rw [hu1, hu2]; ext <;> dsimp only [w_b] <;> field_simp [hw_ne0, h1w, h1wb] <;> ring
    have hsep_b : (E_b z_h true).supportFn (uStereoU T w_b) < (E_b y_h false).supportFn (uStereoU T w_b) := by
      rw [hu_b_eq]; rw [hsf_pi, hsf_pi] at hsep; exact hsep
    have hpull := boost_sep_pullback T H_y H_z ρ₀ hHy_B hHz_B hρ0_pos (uStereoU T w_b) (uStereoU_unit T w_b) hsep_b
    dsimp only at hpull
    set k_b := (E_b z_h true).supportFn (uStereoU T w_b)
    set n_H := ((uStereoU T w_b).1, (ρ₀⁻¹ + ρ₀) / 2 * (uStereoU T w_b).2 + (ρ₀⁻¹ - ρ₀) / 2 * k_b)
    set r_H := sqrtU T (n_H.1 ^ 2 + n_H.2 ^ 2)
    have hrH_pos : 0 < r_H := hpull.1
    set u_H : T.carrier × T.carrier := (n_H.1 / r_H, n_H.2 / r_H)
    have huH_unit : u_H.1 ^ 2 + u_H.2 ^ 2 = 1 := by
      have hsq := sqrtU_sq T (by positivity : 0 ≤ n_H.1 ^ 2 + n_H.2 ^ 2)
      dsimp only [u_H]; field_simp [hrH_pos.ne']; linarith
    have hbp := boost_bpull_stereo_eq (T := T) (ρ := ρ₀) (w := w_b) (k := k_b) hρ0_pos.ne'
    -- Evaluate `k_b` deficit: `0 ≤ 1 - k_b ≤ 200 * M2_0 = 200 * ρ₀² * a4_0`!
    have h1mk_b : 0 ≤ 1 - k_b ∧ 1 - k_b ≤ 200 * M2_0 := by
      obtain ⟨α, hcα, hsα⟩ := exists_cosU_sinU T (uStereoU T w_b) (uStereoU_unit T w_b)
      have h1 := (abs_le.mp (hEb_near z_h α)).1
      have heq : (E_b z_h true).supportTheta α = k_b := by unfold supportTheta; rw [hcα, hsα]
      have h2 := (subset_iff_supportFn_le T (E_b z_h true) (unitDisk T)).mp
        (by rw [unitDisk_toSet]; exact boostShapeEllipseU_subset_unitDisk T _ _ _ hρ0_pos) (uStereoU T w_b)
      have hu1 : (unitDisk T).supportFn (uStereoU T w_b) = 1 := by
        simp [unitDisk, supportFn, halfWidth, quadForm, uStereoU_unit, sqrtU_one]
      exact ⟨by linarith, by linarith⟩
    -- Scale `hbp` by `S_H := ρ₀ * (1 + w_b²) > 0`:
    -- `S_H * n_H.1 = -2 * (ρ₀ / w_rot)` and `S_H * n_H.2 = 1 - (ρ₀ / w_rot)² - ((1 - ρ₀²)/2)(1 + w_rot⁻²)(1 - k_b) > 1/2`!
    set S_H := ρ₀ * (1 + w_b ^ 2)
    have hSH_pos : 0 < S_H := mul_pos hρ0_pos (by positivity)
    have hSH_n1 : S_H * n_H.1 = -2 * (ρ₀ / w_rot) := by
      have h1 := hbp.1; dsimp only [S_H, n_H, w_b] at h1 ⊢; rw [h1]; field_simp [hw_ne0]
    have hSH_n2_gt : (1 / 2 : T.carrier) < S_H * n_H.2 := by
      have h2 := hbp.2; dsimp only [S_H, n_H] at h2 ⊢; rw [h2]
      have hρw_sm : (ρ₀ / w_rot) ^ 2 < 1 / 10 := by
        have h := (isInfinitesimal_iff_lt.mp hρ0_w_inf) (1 / 4) (by norm_num)
        rw [map_div₀, map_one, map_ofNat] at h
        have hsq := pow_le_pow_left₀ (abs_nonneg _) h.le 2; rw [sq_abs] at hsq; norm_num at hsq; linarith
      have hw_sm : w_rot ^ 2 < 1 := by
        have h := (isInfinitesimal_iff_lt.mp hw_inf) 1 zero_lt_one; rw [map_one] at h
        have hlt := abs_lt.mp h; nlinarith only [hlt.1, hlt.2]
      have hρ0_le1 : ρ₀ ^ 2 ≤ 1 := by
        have h := (isInfinitesimal_iff_lt.mp hρ0_inf) 1 zero_lt_one; rw [abs_of_pos hρ0_pos, map_one] at h; nlinarith only [h, hρ0_pos]
      have ha4_sm : a4_0 < 1 / 2000 := by
        have h := (isInfinitesimal_iff_lt.mp ha4_0_inf) (1 / 2000) (by norm_num)
        rw [abs_of_pos ha4_0, map_div₀, map_one, map_ofNat] at h; exact h
      have hwb_eq : ρ₀ ^ 2 * w_b ^ 2 = (ρ₀ / w_rot) ^ 2 := by dsimp only [w_b]; field_simp [hw_ne0]
      have herr_le : ((1 - ρ₀ ^ 2) / 2) * (1 + w_b ^ 2) * (1 - k_b) ≤ 1 / 10 := by
        have h1 : 1 + w_b ^ 2 ≤ 2 / w_rot ^ 2 := by
          dsimp only [w_b]; rw [neg_sq, inv_pow, le_div_iff₀ hw2_pos]; field_simp [hw_ne0]; linarith
        have h2 : (1 + w_b ^ 2) * (1 - k_b) ≤ 400 * a4_0 * (ρ₀ / w_rot) ^ 2 := by
          have hM2_eq : M2_0 = ρ₀ ^ 2 * a4_0 := by rw [hρ0_sq]; field_simp [ha4_0.ne']
          have hm1 := mul_le_mul h1 h1mk_b.2 h1mk_b.1 (by positivity)
          rw [hM2_eq] at hm1
          have hsimp : 2 / w_rot ^ 2 * (200 * (ρ₀ ^ 2 * a4_0)) = 400 * a4_0 * (ρ₀ / w_rot) ^ 2 := by field_simp [hw_ne0]; ring
          linarith only [hm1, hsimp]
        have h3 : 400 * a4_0 * (ρ₀ / w_rot) ^ 2 ≤ 1 / 10 := by nlinarith only [ha4_sm, hρw_sm, ha4_0, sq_nonneg (ρ₀ / w_rot)]
        have hfac : 0 ≤ (1 - ρ₀ ^ 2) / 2 ∧ (1 - ρ₀ ^ 2) / 2 ≤ 1 := ⟨by linarith only [hρ0_le1], by linarith only [sq_nonneg ρ₀]⟩
        nlinarith only [h2, h3, hfac.1, hfac.2, h1mk_b.1, show 0 ≤ 1 + w_b ^ 2 by positivity]
      rw [hwb_eq]; linarith only [hρw_sm, herr_le]
    have huH_n2_pos : 0 < n_H.2 := by nlinarith only [hSH_n2_gt, hSH_pos]
    have huH_ne : u_H ≠ (0, -1) := fun h => by
      have : n_H.2 / r_H = -1 := congrArg Prod.snd h
      have : 0 < n_H.2 / r_H := div_pos huH_n2_pos hrH_pos
      linarith
    set w_H := u_H.1 / (1 + u_H.2)
    have hwH_le : |w_H| ≤ 2 * |ρ₀ / w_rot| := by
      have hden_ge : n_H.2 < r_H := by
        have hsq := sqrtU_sq T (by positivity : 0 ≤ n_H.1 ^ 2 + n_H.2 ^ 2)
        have h1 : n_H.1 ≠ 0 := by intro h0; rw [h0, mul_zero] at hSH_n1; exact div_ne_zero hρ0_pos.ne' hw_ne0 (by linarith only [hSH_n1])
        nlinarith only [hsq, sq_pos_of_ne_zero h1, hrH_pos, huH_n2_pos]
      have hwH_eq : w_H = n_H.1 / (r_H + n_H.2) := by
        dsimp only [w_H, u_H]; field_simp [hrH_pos.ne', (show r_H + n_H.2 ≠ 0 by linarith)]
      have hSH_den : (1 : T.carrier) < S_H * (r_H + n_H.2) := by nlinarith only [hSH_n2_gt, hden_ge, hSH_pos]
      rw [hwH_eq, abs_div, abs_of_pos (show 0 < r_H + n_H.2 by linarith only [hrH_pos, huH_n2_pos]), div_le_iff₀ (show 0 < r_H + n_H.2 by linarith only [hrH_pos, huH_n2_pos])]
      have h1 : S_H * |n_H.1| = 2 * |ρ₀ / w_rot| := by
        rw [← abs_of_pos hSH_pos, ← abs_mul, hSH_n1, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : T.carrier) < 2)]
      have h2 := mul_le_mul_of_nonneg_left hSH_den.le (abs_nonneg (ρ₀ / w_rot))
      have h3 : S_H * |n_H.1| ≤ S_H * (2 * |ρ₀ / w_rot| * (r_H + n_H.2)) := by
        rw [h1]; nlinarith only [h2, abs_nonneg (ρ₀ / w_rot)]
      exact le_of_mul_le_mul_left h3 hSH_pos
    have hwH_inf : IsInfinitesimal w_H := by
      have h2 := (isFinite_ofReal T 2).mul_infinitesimal hρ0_w_inf
      rw [map_ofNat] at h2
      exact h2.of_abs_le (by rwa [abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2)])
    -- Step 2: Push `u_H` from `e_top0.northNorm` into `B'`'s own `e_top'.northNorm` frame (using `northNorm_comp_eq`!)
    -- Note: `e_top'.northNorm (E(y_h, A)) = H_top'.northNorm H_y` and `e_top'.northNorm (E(z_h, B)) = H_top'.northNorm H_z`!
    set e_top' := E (fun j => B_orig j ⟨stage1_Ms - 1, by omega⟩) true
    set H_top' := e_top0.northNorm e_top'
    have hHtop'_B : H_top'.toSet ⊆ unitDisk2DU T := by
      rw [← e_top0.northNorm_self]; exact (northNorm_subset_iff e_top0 _ _).mpr
        (hmono _ _ fun j => (hB0 j).monotone (by change (B_b j _).1 ≤ stage1_Mhuge - 1; omega))
    have hHtop'_nd : H_top'.nearDisk (4 * sB) :=
      (northNorm_nearDisk_of_nearDisk _ e_top0 sB hsB0 hsB_small
        (hmono _ _ fun j => (hB0 j).monotone (by change (B_b j _).1 ≤ stage1_Mhuge - 1; omega)) (hdisk _) (hnd _) (hnd _)).1
    have h4sB_sm : 4 * sB ≤ (1 / 100000 : T.carrier) := by
      have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 400000) (by norm_num)
      rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h; linarith only [h]
    obtain ⟨u', hu', hu'_ne, hsep', hw'_inf, _, hw'_hi⟩ :=
      northNorm_sep_pushforward H_top' H_y H_z (4 * sB) (by linarith) h4sB_sm
        hHtop'_B hHtop'_nd u_H huH_unit huH_ne hwH_inf hpull.2
    -- Note `H_top'.northNorm H_y = e_top'.northNorm (E(y_h, A))` and `H_top'.northNorm H_z = e_top'.northNorm (E(z_h, B))`!
    have hcomp_y : H_top'.northNorm H_y = e_top'.northNorm (E (fun j => B0_int j (y_h j)) false) := northNorm_comp_eq e_top0 _ _
    have hcomp_z : H_top'.northNorm H_z = e_top'.northNorm (E (fun j => B0_int j (z_h j)) true) := northNorm_comp_eq e_top0 _ _
    rw [hcomp_y, hcomp_z] at hsep'
    -- Moreover, `E(B_orig y_idx, A) ⊇ E(y_h, A)` and `E(B_orig z', B) ⊆ E(z_h, B)`!
    -- Wait: `y_h j ≤ B_b j (off' j + mCoreHQ - 1)` AND `B_b j (off' j + z' j) ≤ z_h j`!
    set y_s : Fin 3 → Fin stage1_Ms := fun j => ⟨off' j + mCoreHQ - 1, by have := hoff' j; have := mCoreHQ_ge_25; omega⟩
    set z_s : Fin 3 → Fin stage1_Ms := fun j => ⟨off' j + (z' j).1, by have := hoff' j; have := (z' j).2; omega⟩
    have hy_sub : (E (fun j => B0_int j (y_h j)) false).toSet ⊆ (E (fun j => B_orig j (y_s j)) false).toSet := by
      refine (hord _ _ false false).mp ⟨fun j => (hB0 j).monotone ((hcore_mono j).monotone ?_), Or.inl rfl⟩
      have h1 := hy j
      have hys_eq : B_int j (y_s j) = G_star j (B j ⟨off' j + (mCoreHQ - 1) + 1, by have := hoff' j; have := mCoreHQ_ge_25; omega⟩) := by
        dsimp only [B_int, y_s]; congr 2; ext; dsimp only; have := mCoreHQ_ge_25; omega
      change G_star j (y j) ≤ B_int j (y_s j)
      rw [hys_eq]; exact (hGs_mono j).monotone h1
    have hz_sub : (E (fun j => B_orig j (z_s j)) true).toSet ⊆ (E (fun j => B0_int j (z_h j)) true).toSet := by
      refine (hord _ _ true true).mp ⟨fun j => (hB0 j).monotone ((hcore_mono j).monotone ?_), Or.inr rfl⟩
      exact (hGs_mono j).monotone (hz' j)
    have hsep'_s : (e_top'.northNorm (E (fun j => B_orig j (z_s j)) true)).supportFn u' <
        (e_top'.northNorm (E (fun j => B_orig j (y_s j)) false)).supportFn u' := by
      have h1 := (subset_iff_supportFn_le T _ _).mp ((northNorm_subset_iff e_top' _ _).mpr hy_sub) u'
      have h2 := (subset_iff_supportFn_le T _ _).mp ((northNorm_subset_iff e_top' _ _).mpr hz_sub) u'
      linarith only [hsep', h1, h2]
    -- Step 3: Push `u'` forward through `g_{ρ'}` into `B'`'s boosted frame `E_b'`!
    have hys_B : (e_top'.northNorm (E (fun j => B_orig j (y_s j)) false)).toSet ⊆ unitDisk2DU T := by
      rw [← e_top'.northNorm_self]; exact (northNorm_subset_iff e_top' _ _).mpr
        ((hord _ _ false true).mp ⟨fun j => (hB_orig j).monotone (by change (y_s j).1 ≤ stage1_Ms - 1; omega), Or.inr rfl⟩)
    have hzs_B : (e_top'.northNorm (E (fun j => B_orig j (z_s j)) true)).toSet ⊆ unitDisk2DU T := by
      rw [← e_top'.northNorm_self]; exact (northNorm_subset_iff e_top' _ _).mpr
        ((hord _ _ true true).mp ⟨fun j => (hB_orig j).monotone (by change (z_s j).1 ≤ stage1_Ms - 1; omega), Or.inr rfl⟩)
    have hpush' := boost_sep_pushforward T _ _ ρ' hys_B hzs_B hρ'_pos u' hu' hsep'_s
    dsimp only at hpush'
    set w' := u'.1 / (1 + u'.2)
    have hw'_o_ρ' : IsLittleO |w'| ρ' := by
      rw [isLittleO_pos_iff (abs_nonneg _) hρ'_pos]; intro K hK
      have h1 := (isLittleO_pos_iff (abs_nonneg _) hρ'_pos).mp hρ0_w_o_ρ' (4 * K) (by positivity)
      rw [map_mul, map_ofNat] at h1
      have hK_pos : 0 < ofReal T K := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hK
      have hle : |w'| ≤ 4 * |ρ₀ / w_rot| := le_trans hw'_hi (by linarith only [hwH_le])
      nlinarith only [h1, hle, hK_pos]
    set k' := (e_top'.northNorm (E (fun j => B_orig j (z_s j)) true)).supportFn u'
    set eps' := 1 - k'
    have heps'_nn : 0 ≤ eps' := by
      have h := (subset_iff_supportFn_le T (e_top'.northNorm (E (fun j => B_orig j (z_s j)) true)) (unitDisk T)).mp (by rw [unitDisk_toSet]; exact hzs_B) u'
      have hu1 : (unitDisk T).supportFn u' = 1 := unitDisk_supportFn_of_unit hu'
      dsimp only [eps', k']; linarith only [h, hu1]
    set n' := (u'.1, (ρ'⁻¹ + ρ') / 2 * u'.2 - (ρ'⁻¹ - ρ') / 2 * k')
    set r' := sqrtU T (n'.1 ^ 2 + n'.2 ^ 2)
    have hr'_pos : 0 < r' := hpush'.1
    set u_t : T.carrier × T.carrier := (n'.1 / r', n'.2 / r')
    have hu_t_unit : u_t.1 ^ 2 + u_t.2 ^ 2 = 1 := by
      have hsq := sqrtU_sq T (by positivity : 0 ≤ n'.1 ^ 2 + n'.2 ^ 2)
      dsimp only [u_t]; field_simp [hr'_pos.ne']; linarith
    -- By `boost_fpush_stereo_eq`, `u_t ≈ (0, +1)` (infinitesimal!)!
    have hfp := boost_fpush_stereo_eq (T := T) (ρ := ρ') (w := w') (eps' := eps') hρ'_pos.ne'
    have hu'_eq : uStereoU T w' = u' := (uStereoU_eq_of_ne_south hu' hu'_ne).2
    have hk'_eq : 1 - eps' = k' := by dsimp only [eps']; ring
    rw [hu'_eq, hk'_eq] at hfp
    set S' := ρ'⁻¹ * (1 + w' ^ 2)
    have hS'_pos : 0 < S' := mul_pos (inv_pos.mpr hρ'_pos) (by positivity)
    set X := S' * n'.1; set Y := S' * n'.2
    have hX_inf : IsInfinitesimal X := by
      have hX_eq : X = 2 * (w' / ρ') := by dsimp only [X, S', n']; rw [hfp.1]; field_simp [hρ'_pos.ne']
      rw [hX_eq]
      have hdiv_inf : IsInfinitesimal (w' / ρ') := by
        rw [isInfinitesimal_iff_lt]; intro ε hε
        rw [abs_div, abs_of_pos hρ'_pos, div_lt_iff₀ hρ'_pos]
        exact isLittleO_lt_mul_of_pos hw'_o_ρ' (abs_nonneg w') hρ'_pos hε
      have := (isFinite_ofReal T 2).mul_infinitesimal hdiv_inf; rwa [map_ofNat] at this
    have hY_ge : (1 / 2 : T.carrier) ≤ Y := by
      dsimp only [Y, S', n']; rw [hfp.2]
      have hρ'_le1 : ρ' ≤ 1 := by
        have h := (isInfinitesimal_iff_lt.mp hρ'_inf) 1 zero_lt_one; rw [abs_of_pos hρ'_pos, map_one] at h; exact h.le
      have hρ'inv_ge1 : (1 : T.carrier) ≤ ρ'⁻¹ ^ 2 := by
        rw [inv_pow, one_le_inv₀ (sq_pos_of_pos hρ'_pos)]; nlinarith only [hρ'_pos, hρ'_le1]
      have hterm_nn : 0 ≤ (ρ'⁻¹ ^ 2 - 1) / 2 * (1 + w' ^ 2) * eps' := by
        have : 0 ≤ (ρ'⁻¹ ^ 2 - 1) / 2 := by linarith only [hρ'inv_ge1]
        exact mul_nonneg (mul_nonneg this (by positivity)) heps'_nn
      have hwr : ρ'⁻¹ ^ 2 * w' ^ 2 ≤ 1 / 2 := by
        have h1 := isLittleO_lt_mul_of_pos hw'_o_ρ' (abs_nonneg w') hρ'_pos (by norm_num : (0 : ℝ) < 1 / 2)
        rw [map_div₀, map_one, map_ofNat] at h1
        have hsq := pow_le_pow_left₀ (abs_nonneg w') h1.le 2; rw [sq_abs] at hsq
        have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg ρ'⁻¹)
        have hsimp : ρ'⁻¹ ^ 2 * (1 / 2 * ρ') ^ 2 = 1 / 4 := by field_simp [hρ'_pos.ne']; ring
        linarith only [hmul, hsimp]
      linarith only [hwr, hterm_nn]
    have hut1_inf : IsInfinitesimal u_t.1 := by
      have hden_ge : Y ≤ S' * r' := by
        have hsq : (S' * r') ^ 2 = X ^ 2 + Y ^ 2 := by
          dsimp only [X, Y]; rw [mul_pow, sqrtU_sq T (by positivity : 0 ≤ n'.1 ^ 2 + n'.2 ^ 2)]; ring
        have hSr_pos : 0 < S' * r' := mul_pos hS'_pos hr'_pos
        nlinarith only [hsq, sq_nonneg X, hSr_pos, hY_ge]
      have hle : |u_t.1| ≤ 2 * |X| := by
        have heq : u_t.1 = X / (S' * r') := by dsimp only [u_t, X]; field_simp [hS'_pos.ne', hr'_pos.ne']
        rw [heq, abs_div, abs_of_pos (mul_pos hS'_pos hr'_pos), div_le_iff₀ (mul_pos hS'_pos hr'_pos)]
        nlinarith only [hden_ge, hY_ge, abs_nonneg X]
      have h2X := (isFinite_ofReal T 2).mul_infinitesimal hX_inf; rw [map_ofNat] at h2X
      exact h2X.of_abs_le (by rwa [abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2)])
    have hut2_inf : IsInfinitesimal (u_t.2 - 1) := by
      have hpos_y : 0 < u_t.2 := by
        have heq : u_t.2 = Y / (S' * r') := by dsimp only [u_t, Y]; field_simp [hS'_pos.ne', hr'_pos.ne']
        rw [heq]; exact div_pos (by linarith only [hY_ge]) (mul_pos hS'_pos hr'_pos)
      have hle : |u_t.2 - 1| ≤ u_t.1 ^ 2 := by
        have h1 : 1 - u_t.2 = u_t.1 ^ 2 / (1 + u_t.2) := by
          rw [eq_div_iff (by linarith only [hpos_y])]; nlinarith only [hu_t_unit]
        have hu2_le1 : u_t.2 ≤ 1 := by nlinarith only [hu_t_unit, sq_nonneg u_t.1, hpos_y]
        rw [abs_sub_comm, abs_of_nonneg (by linarith only [hu2_le1]), h1, div_le_iff₀ (by linarith only [hpos_y])]
        nlinarith only [sq_nonneg u_t.1, hpos_y]
      have hsq_inf : IsInfinitesimal (u_t.1 ^ 2) := by rw [sq]; exact hut1_inf.mul_finite hut1_inf.isFinite
      exact hsq_inf.of_abs_le (by rwa [abs_of_nonneg (sq_nonneg u_t.1)])
    -- Lock `u_t` to `p'` via `hEb'_lock`, forcing `p' = (0, 1)` — CONTRADICTION to `hp'_ne`!
    have hlock' := hEb'_lock y_s z_s
      (fun j => by dsimp only [y_s]; have := mCoreHQ_ge_25; omega)
      (fun j => by dsimp only [z_s]; omega)
      u_t hu_t_unit hpush'.2
    have hp1_0 : p'.1 = 0 := by
      have hinf := hut1_inf.sub hlock'.1
      have heq : u_t.1 - (u_t.1 - ofReal T p'.1) = ofReal T p'.1 := by ring
      rw [heq] at hinf
      by_contra hne0
      have h := (isInfinitesimal_iff_lt.mp hinf) |p'.1| (abs_pos.mpr hne0)
      have habs : |ofReal T p'.1| = ofReal T |p'.1| := by
        rcases le_total 0 p'.1 with h0 | h0
        · rw [abs_of_nonneg h0, abs_of_nonneg (by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr h0)]
        · rw [abs_of_nonpos h0, map_neg, abs_of_nonpos (by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr h0)]
      rw [habs] at h; exact lt_irrefl _ h
    have hp2_1 : p'.2 = 1 := by
      have hinf := hut2_inf.sub hlock'.2
      have heq : (u_t.2 - 1) - (u_t.2 - ofReal T p'.2) = ofReal T (p'.2 - 1) := by rw [map_sub, map_one]; ring
      rw [heq] at hinf
      by_contra hne1
      have h := (isInfinitesimal_iff_lt.mp hinf) |p'.2 - 1| (abs_pos.mpr (sub_ne_zero.mpr hne1))
      have habs : |ofReal T (p'.2 - 1)| = ofReal T |p'.2 - 1| := by
        rcases le_total 0 (p'.2 - 1) with h0 | h0
        · rw [abs_of_nonneg h0, abs_of_nonneg (by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr h0)]
        · rw [abs_of_nonpos h0, map_neg, abs_of_nonpos (by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr h0)]
      rw [habs] at h; exact lt_irrefl _ h
    exact hp'_ne (Prod.ext hp1_0 hp2_1)

/-! ### Part 5: Stage 1 Balanced-Box Extraction Theorem (`(eq:good_box)` in `thm:wall1`) -/

private lemma max_mkU {F : ℕ → UltraTree} {U : Ultrafilter ℕ}
    (a b : ∀ n, (F n).carrier) :
    max (mkU (U := U) a) (mkU (U := U) b) = mkU (fun n => max (a n) (b n)) := by
  rcases le_total (mkU (U := U) a) (mkU (U := U) b) with hle | hle
  · have h1 : max (mkU (U := U) a) (mkU (U := U) b) = mkU b := max_eq_right hle
    rw [h1, mkU_eq_iff]; rw [mkU_le_iff] at hle
    exact hle.mono fun n hn => (max_eq_right hn).symm
  · have h1 : max (mkU (U := U) a) (mkU (U := U) b) = mkU a := max_eq_left hle
    rw [h1, mkU_eq_iff]; rw [mkU_le_iff] at hle
    exact hle.mono fun n hn => (max_eq_left hn).symm

private lemma sup'_mkU {ι : Type*} {F : ℕ → UltraTree} {U : Ultrafilter ℕ}
    (s : Finset ι) (hs : s.Nonempty) (f : ∀ n, ι → (F n).carrier) :
    s.sup' hs (fun i => mkU (U := U) (fun n => f n i)) =
      mkU (U := U) (fun n => s.sup' hs (fun i => f n i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp
    · rw [Finset.sup'_insert ht, ih ht, max_mkU]
      congr 1; ext n; rw [Finset.sup'_insert ht]

private lemma dualScale_mkEllipseU {F : ℕ → UltraTree} {U : Ultrafilter ℕ}
    (s : ∀ n, ShapeEllipseU (F n)) :
    dualScale (mkEllipseU (U := U) s) = mkU (fun n => dualScale (s n)) := by
  unfold dualScale
  rw [dualCoeff0_mkEllipseU, dualCoeff1_mkEllipseU, dualCoeff2_mkEllipseU,
      dualCoeff3_mkEllipseU, dualCoeff4_mkEllipseU]
  simp only [mkU_abs, max_mkU]

private lemma northNorm_mkEllipseU_ultra {F : ℕ → UltraTree} {U : Ultrafilter ℕ}
    (s₁ s₂ : ∀ n, ShapeEllipseU (F n)) :
    (mkEllipseU (U := U) s₂).northNorm (mkEllipseU (U := U) s₁) =
      mkEllipseU (U := U) (fun n => (s₂ n).northNorm (s₁ n)) := by
  apply ShapeEllipseU.ext <;>
    (dsimp only [northNorm, affineMap]; try rw [det_mkEllipseU]
     simp only [mkEllipseU, mkU_ofNat, mkU_zero, mkU_one, mkU_div, mkU_mul, mkU_neg, mkU_add, mkU_pow, sqrtU_ultra])

private lemma stage1_refute_north_helper {T : UltraTree} {M m_box : ℕ}
    (hm_c : mCoreHQ ≤ m_box)
    (E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T)
    (sB : T.carrier) (hsB_nn : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (hord : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E x a).toSet ⊆ (E y b).toSet)
    (hdisk : ∀ z, (E z true).toSet ⊆ unitDisk2DU T)
    (hnd : ∀ z, (E z true).nearDisk sB)
    (hwit : ∀ y z u, u.1 ^ 2 + u.2 ^ 2 = 1 → (E z true).supportFn u < (E y false).supportFn u →
      u ≠ (0, -1) ∧ IsInfinitesimal (u.1 / (1 + u.2)))
    (S_hq : Fin 3 → Fin (stage1_MHQ m_box hm_c) → Fin M) (hShq : ∀ j, StrictMono (S_hq j))
    (hnorth : ∀ (B : Fin 3 → Fin (m_box + 2) → Fin (stage1_MHQ m_box hm_c)) (hB : ∀ j, StrictMono (B j)),
      let hm : 1 ≤ m_box := by have := mCoreHQ_ge_25; omega
      let B_int : Fin 3 → Fin m_box → Fin M := fun j i => S_hq j (B j ⟨i.1 + 1, by omega⟩)
      ∃ (hM2 : 0 < M2Box hm E B_int)
        (_hdom : IsLittleO (A0Box hm E B_int + sqrtU T (a4Box hm E B_int * A0Box hm E B_int)) (M2Box hm E B_int))
        (ht1 : M2Box hm E B_int < a4Box hm E B_int),
        IsInfinitesimal (sqrtU T (M2Box hm E B_int / a4Box hm E B_int)) ∧
        let e_top := E (fun j => B_int j ⟨m_box - 1, by omega⟩) true
        let ρ := sqrtU T (M2Box hm E B_int / a4Box hm E B_int)
        let E_b : (Fin 3 → Fin m_box) → Bool → ShapeEllipseU T := fun x a =>
          boostShapeEllipseU (e_top.northNorm (E (fun j => B_int j (x j)) a)) ρ
            (by
              rw [← e_top.northNorm_self]
              exact (northNorm_subset_iff e_top _ _).mpr
                ((hord _ _ a true).mp ⟨fun j => (hShq j).monotone ((hB j).monotone (Fin.le_def.mpr (by dsimp only; omega))), Or.inr rfl⟩))
            (sqrtU_pos T (div_pos hM2 (lt_trans hM2 ht1)))
        ∃ off : Fin 3 → ℕ, (∀ j, off j + mCoreHQ ≤ m_box) ∧
          ∀ (y z : Fin 3 → Fin m_box),
            (∀ j, (y j).1 < off j + mCoreHQ) → (∀ j, off j ≤ (z j).1) →
            ∀ u_t : T.carrier × T.carrier, u_t.1 ^ 2 + u_t.2 ^ 2 = 1 →
              (E_b z true).supportFn u_t < (E_b y false).supportFn u_t →
              IsInfinitesimal u_t.1 ∧ IsInfinitesimal (u_t.2 - 1)) :
    False := by
  refine (Classical.choose_spec (thm_4_4_hquad m_box hm_c)).2 T (fun x a => E (fun j => S_hq j (x j)) a) ?_
  refine ⟨hm_c,
    fun x y a b => by rw [← hord]; exact and_congr_left' ⟨fun h j => (hShq j).monotone (h j), fun h j => (hShq j).le_iff_le.mp (h j)⟩,
    fun z => hdisk _, ⟨sB, hsB_nn, hsB_inf, fun z => hnd _⟩,
    fun B hB => ?_⟩
  have hm : 1 ≤ m_box := by have := mCoreHQ_ge_25; omega
  obtain ⟨hM2, hdom, ht1, hρ_inf, off, hoff, hpush_n⟩ := hnorth B hB
  set B_int : Fin 3 → Fin m_box → Fin M := fun j i => S_hq j (B j ⟨i.1 + 1, by omega⟩)
  have hB_int : ∀ j, StrictMono (B_int j) := fun j a b h => hShq j (hB j (by simp only [Fin.lt_def] at h ⊢; omega))
  have hmono : ∀ x y, x ≤ y → (E x true).toSet ⊆ (E y true).toSet := fun x y h => (hord x y true true).mp ⟨h, Or.inr rfl⟩
  have hsB_sm : sB ≤ (1 / 100000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num)
    rw [abs_of_nonneg hsB_nn, map_div₀, map_one, map_ofNat] at h; exact h.le
  have ha4_le : a4Box hm E B_int ≤ 8 * sB := by
    dsimp only [a4Box]; rw [Finset.sup'_le_iff]; intro z _
    exact (northNorm_nearDisk_of_nearDisk _ _ sB hsB_nn hsB_sm
      (hmono _ _ fun j => (hB_int j).monotone (by change (z j).1 ≤ m_box - 1; omega)) (hdisk _) (hnd _) (hnd _)).2
  have ha4_inf : IsInfinitesimal (a4Box hm E B_int) := by
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have ha4_pos : 0 < a4Box hm E B_int := lt_trans hM2 ht1
    rw [abs_of_pos ha4_pos]
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (ε / 8) (by positivity)
    rw [abs_of_nonneg hsB_nn, map_div₀, map_ofNat] at h; linarith only [h, ha4_le]
  have hM2_inf : IsInfinitesimal (M2Box hm E B_int) := by
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have hM2' : 0 < M2Box hm E B_int := hM2
    have ht1' : M2Box hm E B_int < a4Box hm E B_int := ht1
    rw [abs_of_pos hM2']
    have h := (isInfinitesimal_iff_lt.mp ha4_inf) ε hε; rw [abs_of_pos (lt_trans hM2' ht1')] at h; linarith only [h, ht1']
  refine ⟨hM2, hdom, off, hoff, fun y z hy ⟨z', hz'⟩ u hu hsep => ?_⟩
  obtain ⟨hne, hw_inf⟩ := hwit _ _ u hu hsep
  refine ⟨hne, hw_inf, ?_⟩
  set y_s : Fin 3 → Fin m_box := fun j => ⟨off j + mCoreHQ - 1, by have := hoff j; have := mCoreHQ_ge_25; omega⟩
  set z_s : Fin 3 → Fin m_box := fun j => ⟨off j + (z' j).1, by have := hoff j; have := (z' j).2; omega⟩
  have hy_sub : (E (fun j => S_hq j (y j)) false).toSet ⊆ (E (fun j => B_int j (y_s j)) false).toSet := by
    refine (hord _ _ false false).mp ⟨fun j => (hShq j).monotone ?_, Or.inl rfl⟩
    have h1 := hy j
    have hys_eq : B j ⟨(y_s j).1 + 1, by omega⟩ = B j ⟨off j + (mCoreHQ - 1) + 1, by have := hoff j; have := mCoreHQ_ge_25; omega⟩ := by
      congr 1; ext; dsimp only [y_s]; have := mCoreHQ_ge_25; omega
    change y j ≤ B j ⟨(y_s j).1 + 1, by omega⟩
    rw [hys_eq]; exact h1
  have hz_sub : (E (fun j => B_int j (z_s j)) true).toSet ⊆ (E (fun j => S_hq j (z j)) true).toSet :=
    (hord _ _ true true).mp ⟨fun j => (hShq j).monotone (hz' j), Or.inr rfl⟩
  have hsep_s : (E (fun j => B_int j (z_s j)) true).supportFn u < (E (fun j => B_int j (y_s j)) false).supportFn u := by
    have h1 := (subset_iff_supportFn_le T _ _).mp hy_sub u
    have h2 := (subset_iff_supportFn_le T _ _).mp hz_sub u
    linarith only [hsep, h1, h2]
  exact boost_pushforward_north_implies_o
    (E (fun j => B_int j ⟨m_box - 1, by omega⟩) true)
    (E (fun j => B_int j (y_s j)) false)
    (E (fun j => B_int j (z_s j)) true)
    sB (A0Box hm E B_int) (M2Box hm E B_int) (a4Box hm E B_int)
    hsB_nn hsB_inf (hdisk _) (hnd _)
    ((hord _ _ false true).mp ⟨fun j => (hB_int j).monotone (by change (y_s j).1 ≤ m_box - 1; omega), Or.inr rfl⟩)
    ((hord _ _ true true).mp ⟨fun j => (hB_int j).monotone (by change (z_s j).1 ≤ m_box - 1; omega), Or.inr rfl⟩)
    (A0Box_nonneg hm hmono B_int hB_int) hM2 (lt_trans hM2 ht1) ha4_inf hM2_inf hdom hρ_inf
    (le_A0Box hm E B_int z_s) (le_trans (le_max_right 0 _) (le_M2Box hm E B_int z_s)) (le_a4Box hm E B_int z_s)
    u hu hne hw_inf hsep_s
    (fun u_t hu_t hsep_t => hpush_n y_s z_s (fun j => by dsimp only [y_s]; have := mCoreHQ_ge_25; omega) (fun j => by dsimp only [z_s]; omega) u_t hu_t hsep_t)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 2000 in
set_option linter.constructorNameAsVariable false in
/-- **Stage 1: Balanced-Box Extraction Theorem (`(eq:good_box)` in `thm:wall1`)**.
For any request function `L_req : ℕ → ℕ → ℕ`, there exist finite integers `M_W1, C_max : ℕ`
(with `100 ≤ C_max`) such that EVERY `[M_W1]³ × {A, B}` two-slice grid over ANY `T : UltraTree`
satisfying the Stage-1 hypotheses yields `C_0 ∈ [100, C_max]`, `m_1 ∈ {stage1_Ms, stage1_Mhuge}`,
and a subgrid `S_0 ≅ [L_req C_0 m_1]³` on which every `(m_1 + 2)³`-box is `C_0`-balanced:
`M2Box ≤ C_0 * (A0Box + √(a4Box * A0Box))`! -/
theorem stage1_balanced_box_extraction (L_req : ℕ → ℕ → ℕ) :
    ∃ (M_W1 C_max : ℕ) (_hMW1 : 1 ≤ M_W1), 100 ≤ C_max ∧
      ∀ (T : UltraTree) (E : (Fin 3 → Fin M_W1) → Bool → ShapeEllipseU T) (sB : T.carrier),
        0 ≤ sB → IsInfinitesimal sB →
        (∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E x a).toSet ⊆ (E y b).toSet) →
        (∀ z, (E z true).toSet ⊆ unitDisk2DU T) →
        (∀ z, (E z true).nearDisk sB) →
        IsLittleO sB (dualScale (E (fun _ => ⟨M_W1 - 1, by omega⟩) false)) →
        (∀ y z u, u.1 ^ 2 + u.2 ^ 2 = 1 → (E z true).supportFn u < (E y false).supportFn u →
          u ≠ (0, -1) ∧ IsInfinitesimal (u.1 / (1 + u.2))) →
        ∃ (C_0 m_1 : ℕ), 100 ≤ C_0 ∧ C_0 ≤ C_max ∧
          ∃ (hm1_or : m_1 = stage1_Ms ∨ m_1 = stage1_Mhuge),
          ∃ (S_0 : Fin 3 → Fin (L_req C_0 m_1) → Fin M_W1), (∀ j, StrictMono (S_0 j)) ∧
            ∀ (B : Fin 3 → Fin (m_1 + 2) → Fin (L_req C_0 m_1)), (∀ j, StrictMono (B j)) →
              let hm1 : 1 ≤ m_1 := by
                rcases hm1_or with rfl | rfl
                · have := stage1_Ms_ge; have := mCoreHQ_ge_25; omega
                · have := stage1_Mhuge_ge_mCore; have := mCoreHQ_ge_25; omega
              let B_int : Fin 3 → Fin m_1 → Fin M_W1 := fun j i => S_0 j (B j ⟨i.1 + 1, by omega⟩)
              M2Box hm1 E B_int ≤ ofReal T C_0 * (A0Box hm1 E B_int + sqrtU T (a4Box hm1 E B_int * A0Box hm1 E B_int)) := by
  classical
  have hm_s_core : mCoreHQ ≤ stage1_Ms := by have := stage1_Ms_ge; omega
  have hm_h_core : mCoreHQ ≤ stage1_Mhuge := stage1_Mhuge_ge_mCore
  have hm_s : 1 ≤ stage1_Ms := by have := stage1_Ms_ge; have := mCoreHQ_ge_25; omega
  have hm_h : 1 ≤ stage1_Mhuge := by have := stage1_Mhuge_ge_mCore; have := mCoreHQ_ge_25; omega
  -- Pre-budgeted Stage-1 target sizes (`M_S1_inner` and `M_S1`)
  set L_core := max (max (stage1_MHQ stage1_Ms hm_s_core) (stage1_MHQ stage1_Mhuge hm_h_core)) (stage1_Mhuge + 2)
  obtain ⟨M_3h, hM3h⟩ := product_ramsey_kbox 3 (stage1_Mhuge + 2) 3 L_core (by norm_num)
  obtain ⟨M_S1_inner, hM_inner⟩ := product_ramsey_kbox 3 (stage1_Ms + 2) 3 M_3h (by norm_num)
  obtain ⟨M_2h, hM2h⟩ := product_ramsey_kbox 3 (stage1_Mhuge + 2) 2 M_S1_inner (by norm_num)
  obtain ⟨M_S1_raw, hM_S1_raw⟩ := product_ramsey_kbox 3 (stage1_Ms + 2) 2 M_2h (by norm_num)
  set M_S1 := max (max M_S1_raw L_core) 1
  have hM_S1_pos : 0 < M_S1 := by omega
  have hM_S1_ge_raw : M_S1_raw ≤ M_S1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM_S1_ge_core : L_core ≤ M_S1 := le_trans (le_max_right _ _) (le_max_left _ _)
  -- Proof by contradiction via ultraproduct compactness!
  by_contra hno
  -- For each `n : ℕ`, set `N_n := n + 100` and extract a counterexample `S_n ≅ [M_S1]³` monochromatic in `{type-0, type-1}`!
  have hex_n : ∀ n : ℕ, ∃ (T_n : UltraTree) (E_n : (Fin 3 → Fin M_S1) → Bool → ShapeEllipseU T_n)
      (sB_n : T_n.carrier) (isT1_s isT1_h : Bool),
      0 ≤ sB_n ∧ IsInfinitesimal sB_n ∧
      (∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E_n x a).toSet ⊆ (E_n y b).toSet) ∧
      (∀ z, (E_n z true).toSet ⊆ unitDisk2DU T_n) ∧
      (∀ z, (E_n z true).nearDisk sB_n) ∧
      IsLittleO sB_n (dualScale (E_n (fun _ => ⟨M_S1 - 1, by omega⟩) false)) ∧
      (∀ y z u, u.1 ^ 2 + u.2 ^ 2 = 1 → (E_n z true).supportFn u < (E_n y false).supportFn u →
        u ≠ (0, -1) ∧ IsInfinitesimal (u.1 / (1 + u.2))) ∧
      (∀ (B : Fin 3 → Fin (stage1_Ms + 2) → Fin M_S1), (∀ j, StrictMono (B j)) →
        let B_int : Fin 3 → Fin stage1_Ms → Fin M_S1 := fun j i => B j ⟨i.1 + 1, by omega⟩
        ofReal T_n (n + 100 : ℕ) * (A0Box hm_s E_n B_int + sqrtU T_n (a4Box hm_s E_n B_int * A0Box hm_s E_n B_int)) < M2Box hm_s E_n B_int ∧
        (if isT1_s then M2Box hm_s E_n B_int < a4Box hm_s E_n B_int else a4Box hm_s E_n B_int ≤ M2Box hm_s E_n B_int)) ∧
      (∀ (B : Fin 3 → Fin (stage1_Mhuge + 2) → Fin M_S1), (∀ j, StrictMono (B j)) →
        let B_int : Fin 3 → Fin stage1_Mhuge → Fin M_S1 := fun j i => B j ⟨i.1 + 1, by omega⟩
        ofReal T_n (n + 100 : ℕ) * (A0Box hm_h E_n B_int + sqrtU T_n (a4Box hm_h E_n B_int * A0Box hm_h E_n B_int)) < M2Box hm_h E_n B_int ∧
        (if isT1_h then M2Box hm_h E_n B_int < a4Box hm_h E_n B_int else a4Box hm_h E_n B_int ≤ M2Box hm_h E_n B_int)) := by
    intro n
    set N_n := n + 100
    set L_n := max M_S1 (max (L_req N_n stage1_Ms) (L_req N_n stage1_Mhuge))
    obtain ⟨R_h, hRh⟩ := product_ramsey_kbox 3 (stage1_Mhuge + 2) 3 L_n (by norm_num)
    obtain ⟨R_s, hRs⟩ := product_ramsey_kbox 3 (stage1_Ms + 2) 3 R_h (by norm_num)
    set M_n := max R_s 1
    have hfail := hno; push Not at hfail
    obtain ⟨T_n, E_big, sB_n, hsB0_n, hsB_inf_n, hord_n, hdisk_n, hnd_n, hceil_n, hwit_n, hno_bal⟩ :=
      hfail M_n N_n (by omega) (by omega)
    -- 3-color `(M_s + 2)³`-boxes on `[R_s]³ ⊆ [M_n]³`!
    let col_s : (Fin 3 → Fin (stage1_Ms + 2) → Fin R_s) → Fin 3 := fun B =>
      let B_int : Fin 3 → Fin stage1_Ms → Fin M_n := fun j i => ⟨(B j ⟨i.1 + 1, by omega⟩).1, lt_of_lt_of_le (B j _).2 (le_max_left _ _)⟩
      if M2Box hm_s E_big B_int ≤ ofReal T_n (N_n : ℕ) * (A0Box hm_s E_big B_int + sqrtU T_n (a4Box hm_s E_big B_int * A0Box hm_s E_big B_int)) then 0
      else if a4Box hm_s E_big B_int ≤ M2Box hm_s E_big B_int then 1 else 2
    obtain ⟨ι_s, cs, hι_s, hcs⟩ := hRs col_s
    -- 3-color `(M_huge + 2)³`-boxes on `[R_h]³` via `ι_s`!
    let col_h : (Fin 3 → Fin (stage1_Mhuge + 2) → Fin R_h) → Fin 3 := fun B =>
      let B_int : Fin 3 → Fin stage1_Mhuge → Fin M_n := fun j i => ⟨(ι_s j (B j ⟨i.1 + 1, by omega⟩)).1, lt_of_lt_of_le (ι_s j _).2 (le_max_left _ _)⟩
      if M2Box hm_h E_big B_int ≤ ofReal T_n (N_n : ℕ) * (A0Box hm_h E_big B_int + sqrtU T_n (a4Box hm_h E_big B_int * A0Box hm_h E_big B_int)) then 0
      else if a4Box hm_h E_big B_int ≤ M2Box hm_h E_big B_int then 1 else 2
    obtain ⟨ι_h, ch, hι_h, hch⟩ := hRh col_h
    -- Neither `cs` nor `ch` can be `0` (`balanced(N_n)`), by `hno_bal`!
    have hcs_ne0 : cs ≠ 0 := by
      intro h0
      let S_0 : Fin 3 → Fin (L_req N_n stage1_Ms) → Fin M_n := fun j i =>
        ⟨(ι_s j (ι_h j ⟨i.1, lt_of_lt_of_le i.2 (le_trans (le_max_left _ _) (le_max_right _ _))⟩)).1,
         lt_of_lt_of_le (ι_s j _).2 (le_max_left _ _)⟩
      obtain ⟨B, hB, hfail_B⟩ := hno_bal N_n stage1_Ms (by omega) le_rfl (Or.inl rfl) S_0 (fun j a b h => hι_s j (hι_h j h))
      let B_ram : Fin 3 → Fin (stage1_Ms + 2) → Fin R_h := fun j i =>
        ι_h j ⟨(B j i).1, lt_of_lt_of_le (B j i).2 (le_trans (le_max_left _ _) (le_max_right _ _))⟩
      have hc := hcs B_ram (fun j a b h => hι_h j (hB j h)); rw [h0] at hc
      dsimp only [col_s] at hc; split_ifs at hc with hle
      · exact hfail_B hle
      · exact absurd hc (by decide)
      · exact absurd hc (by decide)
    have hch_ne0 : ch ≠ 0 := by
      intro h0
      let S_0 : Fin 3 → Fin (L_req N_n stage1_Mhuge) → Fin M_n := fun j i =>
        ⟨(ι_s j (ι_h j ⟨i.1, lt_of_lt_of_le i.2 (le_trans (le_max_right _ _) (le_max_right _ _))⟩)).1,
         lt_of_lt_of_le (ι_s j _).2 (le_max_left _ _)⟩
      obtain ⟨B, hB, hfail_B⟩ := hno_bal N_n stage1_Mhuge (by omega) le_rfl (Or.inr rfl) S_0 (fun j a b h => hι_s j (hι_h j h))
      let B_ram : Fin 3 → Fin (stage1_Mhuge + 2) → Fin L_n := fun j i =>
        ⟨(B j i).1, lt_of_lt_of_le (B j i).2 (le_trans (le_max_right _ _) (le_max_right _ _))⟩
      have hc := hch B_ram (fun j a b h => hB j h); rw [h0] at hc
      dsimp only [col_h] at hc; split_ifs at hc with hle
      · exact hfail_B hle
      · exact absurd hc (by decide)
      · exact absurd hc (by decide)
    -- Extract `S_n : [M_S1]³ ⊆ [L_n]³ ⊆ [M_n]³`!
    let S_n : Fin 3 → Fin M_S1 → Fin M_n := fun j i =>
      ⟨(ι_s j (ι_h j ⟨i.1, lt_of_lt_of_le i.2 (le_max_left _ _)⟩)).1, lt_of_lt_of_le (ι_s j _).2 (le_max_left _ _)⟩
    have hSn_mono : ∀ j, StrictMono (S_n j) := fun j a b h => hι_s j (hι_h j h)
    let E_n : (Fin 3 → Fin M_S1) → Bool → ShapeEllipseU T_n := fun x a => E_big (fun j => S_n j (x j)) a
    have hceil_sub : IsLittleO sB_n (dualScale (E_n (fun _ => ⟨M_S1 - 1, by omega⟩) false)) :=
      isLittleO_dualScale_of_subset _ _ sB_n hsB0_n hsB_inf_n
        ((hord_n _ _ false false).mp ⟨fun j => by change (S_n j _).1 ≤ M_n - 1; omega, Or.inl rfl⟩)
        (((hord_n _ _ false true).mp ⟨le_rfl, Or.inl rfl⟩).trans (hdisk_n _)) hceil_n
    refine ⟨T_n, E_n, sB_n, decide (cs = 2), decide (ch = 2), hsB0_n, hsB_inf_n,
      fun x y a b => by rw [← hord_n]; exact and_congr_left' ⟨fun h j => (hSn_mono j).monotone (h j), fun h j => (hSn_mono j).le_iff_le.mp (h j)⟩,
      fun z => hdisk_n _, fun z => hnd_n _, hceil_sub, fun y z u hu hsep => hwit_n _ _ u hu hsep,
      fun B hB => ?_, fun B hB => ?_⟩
    · let B_ram : Fin 3 → Fin (stage1_Ms + 2) → Fin R_h := fun j i => ι_h j ⟨(B j i).1, lt_of_lt_of_le (B j i).2 (le_max_left _ _)⟩
      have hc := hcs B_ram (fun j a b h => hι_h j (hB j h))
      dsimp only [col_s] at hc
      split_ifs at hc with h1 h2
      · exact absurd hc.symm hcs_ne0
      · push Not at h1
        have hcs1 : cs = 1 := hc.symm
        simp only [hcs1, Fin.reduceEq, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨h1, h2⟩
      · push Not at h1 h2
        have hcs2 : cs = 2 := hc.symm
        simp only [hcs2, decide_true, ↓reduceIte]
        exact ⟨h1, h2⟩
    · let B_ram : Fin 3 → Fin (stage1_Mhuge + 2) → Fin L_n := fun j i => ⟨(B j i).1, lt_of_lt_of_le (B j i).2 (le_max_left _ _)⟩
      have hc := hch B_ram (fun j a b h => hB j h)
      dsimp only [col_h] at hc
      split_ifs at hc with h1 h2
      · exact absurd hc.symm hch_ne0
      · push Not at h1
        have hch1 : ch = 1 := hc.symm
        simp only [hch1, Fin.reduceEq, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨h1, h2⟩
      · push Not at h1 h2
        have hch2 : ch = 2 := hc.symm
        simp only [hch2, decide_true, ↓reduceIte]
        exact ⟨h1, h2⟩
  -- Pass to the ultraproduct `T* := UltraTree.ultra T_n defaultUltra`!
  choose T_seq E_seq sB_seq isT1_s_seq isT1_h_seq hsB0_s hsB_inf_s hord_s hdisk_s hnd_s hceil_s hwit_s hbox_s hbox_h using hex_n
  set Tstar : UltraTree := UltraTree.ultra T_seq defaultUltra
  let Estar : (Fin 3 → Fin M_S1) → Bool → ShapeEllipseU Tstar :=
    fun x a => mkEllipseU (U := defaultUltra) (fun n => E_seq n x a)
  set sBstar : Tstar.carrier := mkU (U := defaultUltra) sB_seq
  have hsBstar_nn : 0 ≤ sBstar := by rw [mkU_zero, mkU_le_iff]; exact Filter.Eventually.of_forall hsB0_s
  have hsBstar_inf : IsInfinitesimal sBstar := by
    rw [isInfinitesimal_iff_lt]; intro ε hε
    rw [mkU_abs, ofReal_ultra, mkU_lt_iff]
    exact Filter.Eventually.of_forall fun n => (isInfinitesimal_iff_lt.mp (hsB_inf_s n)) ε hε
  have hord_star : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (Estar x a).toSet ⊆ (Estar y b).toSet := fun x y a b => by
    dsimp only [Estar]; rw [toSet_subset_mkEllipseU_iff]
    constructor
    · intro h; exact Filter.Eventually.of_forall fun n => (hord_s n x y a b).mp h
    · intro hev
      obtain ⟨n, hn⟩ := hev.exists
      exact (hord_s n x y a b).mpr hn
  have hdisk_star : ∀ z, (Estar z true).toSet ⊆ unitDisk2DU Tstar := fun z => by
    dsimp only [Estar]; rw [← unitDisk_toSet]
    have hud : unitDisk Tstar = mkEllipseU (U := defaultUltra) (fun n => unitDisk (T_seq n)) := by
      apply ShapeEllipseU.ext <;> simp only [unitDisk, mkEllipseU, Tstar, mkU_zero, mkU_one]
    rw [hud, toSet_subset_mkEllipseU_iff]
    exact Filter.Eventually.of_forall fun n => by rw [unitDisk_toSet]; exact hdisk_s n z
  have hnd_star : ∀ z, (Estar z true).nearDisk sBstar := fun z θ => by
    obtain ⟨fθ, rfl⟩ := exists_mkU θ
    have hsf : (Estar z true).supportTheta (mkU fθ) = mkU (fun n => (E_seq n z true).supportTheta (fθ n)) := by
      unfold supportTheta; dsimp only [Estar, Tstar]; simp only [cosU_ultra, sinU_ultra, supportFn_mkEllipseU]
    rw [hsf, mkU_one, mkU_sub, mkU_abs, mkU_le_iff]
    exact Filter.Eventually.of_forall fun n => hnd_s n z (fθ n)
  have hceil_star : IsLittleO sBstar (dualScale (Estar (fun _ => ⟨M_S1 - 1, by omega⟩) false)) := by
    have hds_eq : dualScale (Estar (fun _ => ⟨M_S1 - 1, by omega⟩) false) =
        mkU (fun n => dualScale (E_seq n (fun _ => ⟨M_S1 - 1, by omega⟩) false)) := dualScale_mkEllipseU _
    have hds_pos : 0 < dualScale (Estar (fun _ => ⟨M_S1 - 1, by omega⟩) false) := by
      rw [hds_eq, mkU_zero, mkU_lt_iff]
      exact Filter.Eventually.of_forall fun n => lt_of_le_of_ne (dualScale_nonneg _) (Ne.symm (hceil_s n).1)
    rw [isLittleO_pos_iff hsBstar_nn hds_pos]; intro C hC
    rw [hds_eq, ofReal_ultra, mkU_mul, mkU_le_iff]
    exact Filter.Eventually.of_forall fun n =>
      (isLittleO_pos_iff (hsB0_s n) (lt_of_le_of_ne (dualScale_nonneg _) (Ne.symm (hceil_s n).1))).mp (hceil_s n) C hC
  have hwit_star : ∀ y z u, u.1 ^ 2 + u.2 ^ 2 = 1 → (Estar z true).supportFn u < (Estar y false).supportFn u →
      u ≠ (0, -1) ∧ IsInfinitesimal (u.1 / (1 + u.2)) := fun y z u hu hsep => by
    obtain ⟨fu1, h1⟩ := exists_mkU u.1; obtain ⟨fu2, h2⟩ := exists_mkU u.2
    have hu_eq : u = (mkU fu1, mkU fu2) := Prod.ext h1.symm h2.symm
    rw [hu_eq] at hu hsep ⊢
    have hu_ev : ∀ᶠ n in (defaultUltra : Filter ℕ), (fu1 n) ^ 2 + (fu2 n) ^ 2 = 1 := by
      dsimp only [Tstar] at hu
      rw [mkU_pow, mkU_pow, mkU_add, mkU_one, mkU_eq_iff] at hu
      exact hu
    have hsep_ev : ∀ᶠ n in (defaultUltra : Filter ℕ), (E_seq n z true).supportFn (fu1 n, fu2 n) < (E_seq n y false).supportFn (fu1 n, fu2 n) := by
      dsimp only [Estar, Tstar] at hsep; simpa only [supportFn_mkEllipseU, mkU_lt_iff] using hsep
    have hw_ev : ∀ᶠ n in (defaultUltra : Filter ℕ), (fu1 n, fu2 n) ≠ (0, -1) ∧ IsInfinitesimal (fu1 n / (1 + fu2 n)) :=
      (hu_ev.and hsep_ev).mono fun n ⟨a, b⟩ => hwit_s n y z (fu1 n, fu2 n) a b
    -- On `hw_ev`, `|w_n| < 1`, so `fu2 n > 0`, hence `mkU fu2 ≥ 0 > -1` and `u ≠ (0, -1)`!
    have hpos_u2 : ∀ᶠ n in (defaultUltra : Filter ℕ), (0 : (T_seq n).carrier) < fu2 n :=
      (hu_ev.and hw_ev).mono fun n ⟨hun, hne_n, hinf_n⟩ => by
        have hw1 := (isInfinitesimal_iff_lt.mp hinf_n) 1 zero_lt_one; rw [map_one] at hw1
        have hst := (uStereoU_eq_of_ne_south hun hne_n).2
        have h2 : fu2 n = (1 - (fu1 n / (1 + fu2 n)) ^ 2) / (1 + (fu1 n / (1 + fu2 n)) ^ 2) := (congrArg Prod.snd hst).symm
        rw [h2]; apply div_pos _ (by positivity)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hw1.le 2; rw [sq_abs] at hsq
        have hlt : (fu1 n / (1 + fu2 n)) ^ 2 < 1 := by
          have := (abs_lt.mp hw1); nlinarith only [this.1, this.2]
        linarith
    have hu2_pos : (0 : Tstar.carrier) < mkU fu2 := by rw [mkU_zero, mkU_lt_iff]; exact hpos_u2
    refine ⟨fun h => by
      have h2 : mkU fu2 = (-1 : Tstar.carrier) := congrArg Prod.snd h
      rw [h2] at hu2_pos; norm_num at hu2_pos, ?_⟩
    rw [isInfinitesimal_iff_lt]; intro ε hε
    rw [mkU_one, mkU_add, mkU_div, mkU_abs, ofReal_ultra, mkU_lt_iff]
    exact hw_ev.mono fun n ⟨_, hinf_n⟩ => (isInfinitesimal_iff_lt.mp hinf_n) ε hε
  -- Ultraproduct commutation of `A0Box`, `M2Box`, `a4Box`!
  have hbox_comm : ∀ {m : ℕ} (hm : 1 ≤ m) (B_int : Fin 3 → Fin m → Fin M_S1),
      A0Box hm Estar B_int = mkU (fun n => A0Box hm (E_seq n) B_int) ∧
      M2Box hm Estar B_int = mkU (fun n => M2Box hm (E_seq n) B_int) ∧
      a4Box hm Estar B_int = mkU (fun n => a4Box hm (E_seq n) B_int) := fun {m} hm B_int => by
    have hnn : ∀ z : Fin 3 → Fin m, boxNorthNorm hm Estar B_int z = mkEllipseU (fun n => boxNorthNorm hm (E_seq n) B_int z) := fun z =>
      northNorm_mkEllipseU_ultra (fun n => E_seq n (fun j => B_int j (z j)) true)
        (fun n => E_seq n (fun j => B_int j ⟨m - 1, by omega⟩) true)
    refine ⟨?_, ?_, ?_⟩
    · unfold A0Box
      have : (fun z => (boxNorthNorm hm Estar B_int z).dualCoeff0) = (fun z => mkU (fun n => (boxNorthNorm hm (E_seq n) B_int z).dualCoeff0)) := by
        ext z; rw [hnn z, dualCoeff0_mkEllipseU]
      rw [this]; exact sup'_mkU _ _ _
    · unfold M2Box
      have : (fun z => max 0 (boxNorthNorm hm Estar B_int z).dualCoeff2) = (fun z => mkU (fun n => max 0 (boxNorthNorm hm (E_seq n) B_int z).dualCoeff2)) := by
        ext z; rw [hnn z, dualCoeff2_mkEllipseU, mkU_zero, max_mkU]
      rw [this]; exact sup'_mkU _ _ _
    · unfold a4Box
      have : (fun z => (boxNorthNorm hm Estar B_int z).dualCoeff4) = (fun z => mkU (fun n => (boxNorthNorm hm (E_seq n) B_int z).dualCoeff4)) := by
        ext z; rw [hnn z, dualCoeff4_mkEllipseU]
      rw [this]; exact sup'_mkU _ _ _
  -- Extract monochromatic `isT1_s*` and `isT1_h*` via ultrafilter completeness!
  have hpart : ∀ (f : ℕ → Bool), ∃ b : Bool, ∀ᶠ n in (defaultUltra : Filter ℕ), f n = b := fun f => by
    rcases defaultUltra.mem_or_compl_mem {n | f n = true} with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, Filter.Eventually.mono h fun n hn => by cases hf : f n <;> simp [hf] at hn ⊢⟩
  obtain ⟨isT1_s, hisT1_s⟩ := hpart isT1_s_seq
  obtain ⟨isT1_h, hisT1_h⟩ := hpart isT1_h_seq
  -- Helper: strict quadratic dominance on `Estar` at BOTH sizes `M_s` and `M_huge`!
  have hdom_star_s : ∀ (B : Fin 3 → Fin (stage1_Ms + 2) → Fin M_S1), (∀ j, StrictMono (B j)) →
      let B_int : Fin 3 → Fin stage1_Ms → Fin M_S1 := fun j i => B j ⟨i.1 + 1, by omega⟩
      0 < M2Box hm_s Estar B_int ∧
      IsLittleO (A0Box hm_s Estar B_int + sqrtU Tstar (a4Box hm_s Estar B_int * A0Box hm_s Estar B_int)) (M2Box hm_s Estar B_int) ∧
      (if isT1_s then M2Box hm_s Estar B_int < a4Box hm_s Estar B_int else a4Box hm_s Estar B_int ≤ M2Box hm_s Estar B_int) := fun B hB => by
    set B_int : Fin 3 → Fin stage1_Ms → Fin M_S1 := fun j i => B j ⟨i.1 + 1, by omega⟩
    have hc := hbox_comm hm_s B_int
    have hM2_pos : 0 < M2Box hm_s Estar B_int := by
      rw [hc.2.1, mkU_zero, mkU_lt_iff]
      exact Filter.Eventually.of_forall fun n => by
        have h1 := (hbox_s n B hB).1
        have hmono_n : ∀ x y, x ≤ y → (E_seq n x true).toSet ⊆ (E_seq n y true).toSet := fun x y h => (hord_s n x y true true).mp ⟨h, Or.inr rfl⟩
        have hB_int : ∀ j, StrictMono (B_int j) := fun j a b h => hB j (by simp only [Fin.lt_def] at h ⊢; omega)
        have hnn : 0 ≤ A0Box hm_s (E_seq n) B_int + sqrtU (T_seq n) (a4Box hm_s (E_seq n) B_int * A0Box hm_s (E_seq n) B_int) :=
          add_nonneg (A0Box_nonneg hm_s hmono_n B_int hB_int) (sqrtU_nonneg _ _)
        have hN_pos : (0 : (T_seq n).carrier) ≤ ofReal (T_seq n) (n + 100 : ℕ) := by
          rw [← map_zero (ofReal _)]; exact (ofReal_le_iff _).mpr (by positivity)
        exact lt_of_le_of_lt (mul_nonneg hN_pos hnn) h1
    have hmono_star : ∀ x y, x ≤ y → (Estar x true).toSet ⊆ (Estar y true).toSet := fun x y h => (hord_star x y true true).mp ⟨h, Or.inr rfl⟩
    have hB_int : ∀ j, StrictMono (B_int j) := fun j a b h => hB j (by simp only [Fin.lt_def] at h ⊢; omega)
    have hdom : IsLittleO (A0Box hm_s Estar B_int + sqrtU Tstar (a4Box hm_s Estar B_int * A0Box hm_s Estar B_int)) (M2Box hm_s Estar B_int) := by
      rw [isLittleO_pos_iff (add_nonneg (A0Box_nonneg hm_s hmono_star B_int hB_int) (sqrtU_nonneg _ _)) hM2_pos]
      intro C hC
      rw [hc.1, hc.2.1, hc.2.2, ofReal_ultra, mkU_mul, sqrtU_ultra, mkU_add, mkU_mul, mkU_le_iff]
      refine eventually_defaultUltra_of_forall_ge (Nat.ceil C) fun n hn => ?_
      have h1 := (hbox_s n B hB).1
      have hmono_n : ∀ x y, x ≤ y → (E_seq n x true).toSet ⊆ (E_seq n y true).toSet := fun x y h => (hord_s n x y true true).mp ⟨h, Or.inr rfl⟩
      have hnn : 0 ≤ A0Box hm_s (E_seq n) B_int + sqrtU (T_seq n) (a4Box hm_s (E_seq n) B_int * A0Box hm_s (E_seq n) B_int) :=
        add_nonneg (A0Box_nonneg hm_s hmono_n B_int hB_int) (sqrtU_nonneg _ _)
      have hC_le : ofReal (T_seq n) C ≤ ofReal (T_seq n) (n + 100 : ℕ) := by
        apply (ofReal_le_iff _).mpr
        have h1 := Nat.le_ceil C
        have h2 : (Nat.ceil C : ℝ) ≤ n := by exact_mod_cast hn
        push_cast; linarith
      exact le_trans (mul_le_mul_of_nonneg_right hC_le hnn) h1.le
    refine ⟨hM2_pos, hdom, ?_⟩
    cases hT : isT1_s <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [hc.2.2, hc.2.1, mkU_le_iff]
      exact hisT1_s.mono fun n hn => by
        have h := (hbox_s n B hB).2; rw [hn, hT] at h; simpa using h
    · rw [hc.2.1, hc.2.2, mkU_lt_iff]
      exact hisT1_s.mono fun n hn => by
        have h := (hbox_s n B hB).2; rw [hn, hT] at h; simpa using h
  have hdom_star_h : ∀ (B : Fin 3 → Fin (stage1_Mhuge + 2) → Fin M_S1), (∀ j, StrictMono (B j)) →
      let B_int : Fin 3 → Fin stage1_Mhuge → Fin M_S1 := fun j i => B j ⟨i.1 + 1, by omega⟩
      0 < M2Box hm_h Estar B_int ∧
      IsLittleO (A0Box hm_h Estar B_int + sqrtU Tstar (a4Box hm_h Estar B_int * A0Box hm_h Estar B_int)) (M2Box hm_h Estar B_int) ∧
      (if isT1_h then M2Box hm_h Estar B_int < a4Box hm_h Estar B_int else a4Box hm_h Estar B_int ≤ M2Box hm_h Estar B_int) := fun B hB => by
    set B_int : Fin 3 → Fin stage1_Mhuge → Fin M_S1 := fun j i => B j ⟨i.1 + 1, by omega⟩
    have hc := hbox_comm hm_h B_int
    have hM2_pos : 0 < M2Box hm_h Estar B_int := by
      rw [hc.2.1, mkU_zero, mkU_lt_iff]
      exact Filter.Eventually.of_forall fun n => by
        have h1 := (hbox_h n B hB).1
        have hmono_n : ∀ x y, x ≤ y → (E_seq n x true).toSet ⊆ (E_seq n y true).toSet := fun x y h => (hord_s n x y true true).mp ⟨h, Or.inr rfl⟩
        have hB_int : ∀ j, StrictMono (B_int j) := fun j a b h => hB j (by simp only [Fin.lt_def] at h ⊢; omega)
        have hnn : 0 ≤ A0Box hm_h (E_seq n) B_int + sqrtU (T_seq n) (a4Box hm_h (E_seq n) B_int * A0Box hm_h (E_seq n) B_int) :=
          add_nonneg (A0Box_nonneg hm_h hmono_n B_int hB_int) (sqrtU_nonneg _ _)
        have hN_pos : (0 : (T_seq n).carrier) ≤ ofReal (T_seq n) (n + 100 : ℕ) := by
          rw [← map_zero (ofReal _)]; exact (ofReal_le_iff _).mpr (by positivity)
        exact lt_of_le_of_lt (mul_nonneg hN_pos hnn) h1
    have hmono_star : ∀ x y, x ≤ y → (Estar x true).toSet ⊆ (Estar y true).toSet := fun x y h => (hord_star x y true true).mp ⟨h, Or.inr rfl⟩
    have hB_int : ∀ j, StrictMono (B_int j) := fun j a b h => hB j (by simp only [Fin.lt_def] at h ⊢; omega)
    have hdom : IsLittleO (A0Box hm_h Estar B_int + sqrtU Tstar (a4Box hm_h Estar B_int * A0Box hm_h Estar B_int)) (M2Box hm_h Estar B_int) := by
      rw [isLittleO_pos_iff (add_nonneg (A0Box_nonneg hm_h hmono_star B_int hB_int) (sqrtU_nonneg _ _)) hM2_pos]
      intro C hC
      rw [hc.1, hc.2.1, hc.2.2, ofReal_ultra, mkU_mul, sqrtU_ultra, mkU_add, mkU_mul, mkU_le_iff]
      refine eventually_defaultUltra_of_forall_ge (Nat.ceil C) fun n hn => ?_
      have h1 := (hbox_h n B hB).1
      have hmono_n : ∀ x y, x ≤ y → (E_seq n x true).toSet ⊆ (E_seq n y true).toSet := fun x y h => (hord_s n x y true true).mp ⟨h, Or.inr rfl⟩
      have hnn : 0 ≤ A0Box hm_h (E_seq n) B_int + sqrtU (T_seq n) (a4Box hm_h (E_seq n) B_int * A0Box hm_h (E_seq n) B_int) :=
        add_nonneg (A0Box_nonneg hm_h hmono_n B_int hB_int) (sqrtU_nonneg _ _)
      have hC_le : ofReal (T_seq n) C ≤ ofReal (T_seq n) (n + 100 : ℕ) := by
        apply (ofReal_le_iff _).mpr
        have h1 := Nat.le_ceil C
        have h2 : (Nat.ceil C : ℝ) ≤ n := by exact_mod_cast hn
        push_cast; linarith
      exact le_trans (mul_le_mul_of_nonneg_right hC_le hnn) h1.le
    refine ⟨hM2_pos, hdom, ?_⟩
    cases hT : isT1_h <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [hc.2.2, hc.2.1, mkU_le_iff]
      exact hisT1_h.mono fun n hn => by
        have h := (hbox_h n B hB).2; rw [hn, hT] at h; simpa using h
    · rw [hc.2.1, hc.2.2, mkU_lt_iff]
      exact hisT1_h.mono fun n hn => by
        have h := (hbox_h n B hB).2; rw [hn, hT] at h; simpa using h
  -- Helper: refutation of any finite-scale or type-0 monochromatic subgrid of side `M_HQ(m_box)`!
  have hrefute_hquad_of_non_inf : ∀ {m_box L : ℕ} (hm_c : mCoreHQ ≤ m_box)
      (hL : stage1_MHQ m_box hm_c ≤ L)
      (S : Fin 3 → Fin L → Fin M_S1) (hS : ∀ j, StrictMono (S j)),
      (∀ (B : Fin 3 → Fin (m_box + 2) → Fin L), (∀ j, StrictMono (B j)) →
        let hm : 1 ≤ m_box := by have := mCoreHQ_ge_25; omega
        let B_int : Fin 3 → Fin m_box → Fin M_S1 := fun j i => S j (B j ⟨i.1 + 1, by omega⟩)
        0 < M2Box hm Estar B_int ∧
        IsLittleO (A0Box hm Estar B_int + sqrtU Tstar (a4Box hm Estar B_int * A0Box hm Estar B_int)) (M2Box hm Estar B_int) ∧
        (a4Box hm Estar B_int ≤ M2Box hm Estar B_int ∨ ¬IsInfinitesimal (sqrtU Tstar (M2Box hm Estar B_int / a4Box hm Estar B_int)))) →
      False := fun {m_box L} hm_c hL S hS hbox_ok => by
    let S' : Fin 3 → Fin (stage1_MHQ m_box hm_c) → Fin M_S1 := fun j i => S j ⟨i.1, lt_of_lt_of_le i.2 hL⟩
    have hS' : ∀ j, StrictMono (S' j) := fun j a b h => hS j h
    refine (Classical.choose_spec (thm_4_4_hquad m_box hm_c)).2 Tstar (fun x a => Estar (fun j => S' j (x j)) a) ?_
    refine ⟨hm_c,
      fun x y a b => by rw [← hord_star]; exact and_congr_left' ⟨fun h j => (hS' j).monotone (h j), fun h j => (hS' j).le_iff_le.mp (h j)⟩,
      fun z => hdisk_star _, ⟨sBstar, hsBstar_nn, hsBstar_inf, fun z => hnd_star _⟩,
      fun B hB => ?_⟩
    have hm : 1 ≤ m_box := by have := mCoreHQ_ge_25; omega
    let B' : Fin 3 → Fin (m_box + 2) → Fin L := fun j i => ⟨(B j i).1, lt_of_lt_of_le (B j i).2 hL⟩
    obtain ⟨hM2_pos, hdom, hcase⟩ := hbox_ok B' (fun j a b h => hB j h)
    set B_int : Fin 3 → Fin m_box → Fin M_S1 := fun j i => S' j (B j ⟨i.1 + 1, by omega⟩)
    have hB_int : ∀ j, StrictMono (B_int j) := fun j a b h => hS' j (hB j (by simp only [Fin.lt_def] at h ⊢; omega))
    have ha4_nn : 0 ≤ a4Box hm Estar B_int := a4Box_nonneg hm (fun x y h => (hord_star x y true true).mp ⟨h, Or.inr rfl⟩) B_int hB_int
    refine ⟨hM2_pos, hdom, fun _ => 0, fun _ => by simp; exact hm_c, fun y z _ _ u hu hsep => ?_⟩
    obtain ⟨hne, hw_inf⟩ := hwit_star _ _ u hu hsep
    refine ⟨hne, hw_inf, ?_⟩
    set w := u.1 / (1 + u.2)
    change IsLittleO (a4Box hm Estar B_int * w ^ 2) (M2Box hm Estar B_int)
    rw [isLittleO_pos_iff (mul_nonneg ha4_nn (sq_nonneg w)) hM2_pos]
    intro C hC
    rcases hcase with ha4_le | hfin
    · have hw2_le : ofReal Tstar C * w ^ 2 ≤ 1 := by
        have h := (isInfinitesimal_iff_lt.mp hw_inf) (1 / Real.sqrt (C + 1)) (by positivity)
        have hsq := pow_le_pow_left₀ (abs_nonneg w) h.le 2; rw [sq_abs] at hsq
        have hR : C * (1 / Real.sqrt (C + 1)) ^ 2 ≤ 1 := by
          rw [div_pow, one_pow, Real.sq_sqrt (by positivity), mul_one_div, div_le_one (by positivity)]; linarith
        have hT := (ofReal_le_iff Tstar).mpr hR; rw [map_mul, map_pow, map_one] at hT
        have hC_pos : 0 < ofReal Tstar C := by rw [← map_zero (ofReal Tstar)]; exact ofReal_strictMono Tstar hC
        exact le_trans (mul_le_mul_of_nonneg_left hsq hC_pos.le) hT
      have h1 := mul_le_mul_of_nonneg_right hw2_le hM2_pos.le
      have hC_pos : 0 < ofReal Tstar C := by rw [← map_zero (ofReal Tstar)]; exact ofReal_strictMono Tstar hC
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha4_le (sq_nonneg w)) hC_pos.le
      exact le_trans h2 (by convert h1 using 1 <;> ring)
    · -- `¬IsInfinitesimal (√(M2 / a4))` ⇒ `∃ c > 0, c ≤ √(M2 / a4)` ⇒ `a4 ≤ c⁻² M2`!
      rw [isInfinitesimal_iff_lt] at hfin; push Not at hfin
      obtain ⟨c, hc, hge⟩ := hfin
      have ha4_pos : 0 < a4Box hm Estar B_int := by
        by_contra h0; push Not at h0
        have ha0 : a4Box hm Estar B_int = 0 := le_antisymm h0 ha4_nn
        have hge0 : ofReal Tstar c ≤ 0 := by simpa only [ha0, div_zero, sqrtU_zero, abs_zero] using hge
        have hc_pos : 0 < ofReal Tstar c := by rw [← map_zero (ofReal Tstar)]; exact ofReal_strictMono Tstar hc
        exact not_lt.mpr hge0 hc_pos
      rw [abs_of_nonneg (sqrtU_nonneg _ _)] at hge
      have hsq : ofReal Tstar c ^ 2 ≤ M2Box hm Estar B_int / a4Box hm Estar B_int := by
        have h1 := pow_le_pow_left₀ (by rw [← map_zero (ofReal Tstar)]; exact (ofReal_le_iff Tstar).mpr hc.le) hge 2
        rwa [sqrtU_sq Tstar (div_nonneg hM2_pos.le ha4_pos.le)] at h1
      rw [le_div_iff₀ ha4_pos] at hsq
      have hw2_le : ofReal Tstar C * w ^ 2 ≤ ofReal Tstar c ^ 2 := by
        have h := (isInfinitesimal_iff_lt.mp hw_inf) (c / Real.sqrt (C + 1)) (by positivity)
        have hsq' := pow_le_pow_left₀ (abs_nonneg w) h.le 2; rw [sq_abs] at hsq'
        have hR : C * (c / Real.sqrt (C + 1)) ^ 2 ≤ c ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by positivity)]
          have h1 : C / (C + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          calc C * (c ^ 2 / (C + 1)) = c ^ 2 * (C / (C + 1)) := by ring
            _ ≤ c ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
            _ = c ^ 2 := mul_one _
        have hT := (ofReal_le_iff Tstar).mpr hR; rw [map_mul, map_pow, map_pow] at hT
        have hC_pos : 0 < ofReal Tstar C := by rw [← map_zero (ofReal Tstar)]; exact ofReal_strictMono Tstar hC
        exact le_trans (mul_le_mul_of_nonneg_left hsq' hC_pos.le) hT
      have h1 := mul_le_mul_of_nonneg_right hw2_le ha4_pos.le
      exact le_trans (by convert h1 using 1; ring) hsq
  -- Bullet 1: If either size `M_s` or `M_huge` is type-0 (`isT1 = false`), immediate contradiction!
  cases hTs : isT1_s
  · exact hrefute_hquad_of_non_inf hm_s_core (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM_S1_ge_core)
      (fun _ i => i) (fun _ _ _ h => h) (fun B hB => by
        obtain ⟨h1, h2, h3⟩ := hdom_star_s B hB; rw [hTs] at h3; exact ⟨h1, h2, Or.inl h3⟩)
  cases hTh : isT1_h
  · exact hrefute_hquad_of_non_inf hm_h_core (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM_S1_ge_core)
      (fun _ i => i) (fun _ _ _ h => h) (fun B hB => by
        obtain ⟨h1, h2, h3⟩ := hdom_star_h B hB; rw [hTh] at h3; exact ⟨h1, h2, Or.inl h3⟩)
  -- Bullet 2: Both sizes are type-1! Run two 2-color Product Ramsey passes separating finite-scale vs inf-scale!
  let col2_s : (Fin 3 → Fin (stage1_Ms + 2) → Fin M_S1_raw) → Fin 2 := fun B =>
    let B_int : Fin 3 → Fin stage1_Ms → Fin M_S1 := fun j i => ⟨(B j ⟨i.1 + 1, by omega⟩).1, lt_of_lt_of_le (B j _).2 hM_S1_ge_raw⟩
    if IsInfinitesimal (sqrtU Tstar (M2Box hm_s Estar B_int / a4Box hm_s Estar B_int)) then 1 else 0
  obtain ⟨ι2_s, c2s, hι2_s, hc2s⟩ := hM_S1_raw col2_s
  let col2_h : (Fin 3 → Fin (stage1_Mhuge + 2) → Fin M_2h) → Fin 2 := fun B =>
    let B_int : Fin 3 → Fin stage1_Mhuge → Fin M_S1 := fun j i => ⟨(ι2_s j (B j ⟨i.1 + 1, by omega⟩)).1, lt_of_lt_of_le (ι2_s j _).2 hM_S1_ge_raw⟩
    if IsInfinitesimal (sqrtU Tstar (M2Box hm_h Estar B_int / a4Box hm_h Estar B_int)) then 1 else 0
  obtain ⟨ι2_h, c2h, hι2_h, hc2h⟩ := hM2h col2_h
  let S1' : Fin 3 → Fin M_S1_inner → Fin M_S1 := fun j i =>
    ⟨(ι2_s j (ι2_h j i)).1, lt_of_lt_of_le (ι2_s j _).2 hM_S1_ge_raw⟩
  have hS1'_mono : ∀ j, StrictMono (S1' j) := fun j a b h => hι2_s j (hι2_h j h)
  -- Note `M_S1_inner ≥ M_3h ≥ L_core ≥ max(M_HQ(M_s), M_HQ(M_huge), M_huge + 2)`!
  have hM_inner_ge_core : L_core ≤ M_S1_inner := by
    obtain ⟨ιa, _, hιa, _⟩ := hM_inner (fun _ => 0)
    obtain ⟨ιb, _, hιb, _⟩ := hM3h (fun _ => 0)
    have h1 : L_core ≤ M_3h := by
      by_contra hlt; push Not at hlt
      have hinj := (hιb 0).injective
      have hcard := Fintype.card_le_of_injective (ιb 0) hinj
      simp only [Fintype.card_fin] at hcard; omega
    have h2 : M_3h ≤ M_S1_inner := by
      by_contra hlt; push Not at hlt
      have hinj := (hιa 0).injective
      have hcard := Fintype.card_le_of_injective (ιa 0) hinj
      simp only [Fintype.card_fin] at hcard; omega
    omega
  fin_cases c2s
  · -- `c2s = 0` (finite-scale at size `M_s`) → contradicts `thm_4_4_hquad`!
    exact hrefute_hquad_of_non_inf hm_s_core (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM_inner_ge_core)
      S1' hS1'_mono (fun B hB => by
        let B_full : Fin 3 → Fin (stage1_Ms + 2) → Fin M_S1 := fun j i => S1' j (B j i)
        obtain ⟨h1, h2, _⟩ := hdom_star_s B_full (fun j a b h => hS1'_mono j (hB j h))
        let B_ram : Fin 3 → Fin (stage1_Ms + 2) → Fin M_2h := fun j i => ι2_h j (B j i)
        have hc := hc2s B_ram (fun j a b h => hι2_h j (hB j h))
        dsimp only [col2_s] at hc; split_ifs at hc with hinf
        · exact absurd hc (by decide)
        · exact ⟨h1, h2, Or.inr hinf⟩)
  fin_cases c2h
  · -- `c2h = 0` (finite-scale at size `M_huge`) → contradicts `thm_4_4_hquad`!
    exact hrefute_hquad_of_non_inf hm_h_core (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM_inner_ge_core)
      S1' hS1'_mono (fun B hB => by
        let B_full : Fin 3 → Fin (stage1_Mhuge + 2) → Fin M_S1 := fun j i => S1' j (B j i)
        obtain ⟨h1, h2, _⟩ := hdom_star_h B_full (fun j a b h => hS1'_mono j (hB j h))
        have hc := hc2h B hB
        dsimp only [col2_h] at hc; split_ifs at hc with hinf
        · exact absurd hc (by decide)
        · exact ⟨h1, h2, Or.inr hinf⟩)
  -- Bullet 3: Both sizes are inf-scale on `S1' ≅ [M_S1_inner]³`!
  -- Apply `stage1_boosted_box_lock` on every `(M_s + 2)`-box and every `(M_huge + 2)`-box in `S1'`!
  have hS1'_s_ok : ∀ (B : Fin 3 → Fin (stage1_Ms + 2) → Fin M_S1_inner), (∀ j, StrictMono (B j)) →
      let B_int : Fin 3 → Fin stage1_Ms → Fin M_S1 := fun j i => S1' j (B j ⟨i.1 + 1, by omega⟩)
      0 < M2Box hm_s Estar B_int ∧
      IsLittleO (A0Box hm_s Estar B_int + sqrtU Tstar (a4Box hm_s Estar B_int * A0Box hm_s Estar B_int)) (M2Box hm_s Estar B_int) ∧
      M2Box hm_s Estar B_int < a4Box hm_s Estar B_int ∧
      IsInfinitesimal (sqrtU Tstar (M2Box hm_s Estar B_int / a4Box hm_s Estar B_int)) := fun B hB => by
    obtain ⟨h1, h2, h3⟩ := hdom_star_s (fun j i => S1' j (B j i)) (fun j a b h => hS1'_mono j (hB j h))
    rw [hTs] at h3; simp only [↓reduceIte] at h3
    have hc := hc2s (fun j i => ι2_h j (B j i)) (fun j a b h => hι2_h j (hB j h))
    dsimp only [col2_s] at hc; split_ifs at hc with hinf
    · exact ⟨h1, h2, h3, hinf⟩
    · exact absurd hc (by decide)
  have hS1'_h_ok : ∀ (B : Fin 3 → Fin (stage1_Mhuge + 2) → Fin M_S1_inner), (∀ j, StrictMono (B j)) →
      let B_int : Fin 3 → Fin stage1_Mhuge → Fin M_S1 := fun j i => S1' j (B j ⟨i.1 + 1, by omega⟩)
      0 < M2Box hm_h Estar B_int ∧
      IsLittleO (A0Box hm_h Estar B_int + sqrtU Tstar (a4Box hm_h Estar B_int * A0Box hm_h Estar B_int)) (M2Box hm_h Estar B_int) ∧
      M2Box hm_h Estar B_int < a4Box hm_h Estar B_int ∧
      IsInfinitesimal (sqrtU Tstar (M2Box hm_h Estar B_int / a4Box hm_h Estar B_int)) := fun B hB => by
    obtain ⟨h1, h2, h3⟩ := hdom_star_h (fun j i => S1' j (B j i)) (fun j a b h => hS1'_mono j (hB j h))
    rw [hTh] at h3; simp only [↓reduceIte] at h3
    have hc := hc2h B hB
    dsimp only [col2_h] at hc; split_ifs at hc with hinf
    · exact ⟨h1, h2, h3, hinf⟩
    · exact absurd hc (by decide)
  -- For any `B` of size `M_s + 2` (or `M_huge + 2`), classify its locked point `p₁(B)` into `Fin 3`:
  -- 0 = `(0, +1)`, 1 = `(0, -1)`, 2 = finite (`p₁.1 ≠ 0`)!
  let classifyPt : ℝ × ℝ → Fin 3 := fun p => if p = (0, 1) then 0 else if p = (0, -1) then 1 else 2
  have hlock_s : ∀ (B : Fin 3 → Fin (stage1_Ms + 2) → Fin M_S1_inner) (hB : ∀ j, StrictMono (B j)),
      let B_int : Fin 3 → Fin stage1_Ms → Fin M_S1 := fun j i => S1' j (B j ⟨i.1 + 1, by omega⟩)
      have hok := hS1'_s_ok B hB
      let e_top := Estar (fun j => B_int j ⟨stage1_Ms - 1, by omega⟩) true
      let ρ := sqrtU Tstar (M2Box hm_s Estar B_int / a4Box hm_s Estar B_int)
      let E_b : (Fin 3 → Fin stage1_Ms) → Bool → ShapeEllipseU Tstar := fun x a =>
        boostShapeEllipseU (e_top.northNorm (Estar (fun j => B_int j (x j)) a)) ρ
          (by
            rw [← e_top.northNorm_self]
            exact (northNorm_subset_iff e_top _ _).mpr
              ((hord_star _ _ a true).mp ⟨fun j => (hS1'_mono j).monotone ((hB j).monotone (Fin.le_def.mpr (by dsimp only; omega))), Or.inr rfl⟩))
          (sqrtU_pos Tstar (div_pos hok.1 (lt_trans hok.1 hok.2.2.1)))
      ∃ (p_1 : ℝ × ℝ) (off : Fin 3 → ℕ),
        p_1.1 ^ 2 + p_1.2 ^ 2 = 1 ∧ (∀ j, off j + mCoreHQ ≤ stage1_Ms) ∧
        ∀ (y z : Fin 3 → Fin stage1_Ms),
          (∀ j, (y j).1 < off j + mCoreHQ) → (∀ j, off j ≤ (z j).1) →
          ∀ u : Tstar.carrier × Tstar.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
            (E_b z true).supportFn u < (E_b y false).supportFn u →
            IsInfinitesimal (u.1 - ofReal Tstar p_1.1) ∧ IsInfinitesimal (u.2 - ofReal Tstar p_1.2) := fun B hB => by
    have hok := hS1'_s_ok B hB
    exact (stage1_boosted_box_lock (m_core := mCoreHQ) (by have := mCoreHQ_ge_25; omega) Estar sBstar hsBstar_nn hsBstar_inf
      hord_star hdisk_star hnd_star hM_S1_pos hceil_star
      (fun j i => S1' j (B j ⟨i.1 + 1, by have hi : i.1 < stage1_Ms := i.2; omega⟩))
      (fun j a b h => hS1'_mono j (hB j (by simp only [Fin.lt_def] at h ⊢; omega)))
      hok.1 hok.2.1 hok.2.2.1 hok.2.2.2).2.2
  have hlock_h : ∀ (B : Fin 3 → Fin (stage1_Mhuge + 2) → Fin M_S1_inner) (hB : ∀ j, StrictMono (B j)),
      let B_int : Fin 3 → Fin stage1_Mhuge → Fin M_S1 := fun j i => S1' j (B j ⟨i.1 + 1, by omega⟩)
      have hok := hS1'_h_ok B hB
      let e_top := Estar (fun j => B_int j ⟨stage1_Mhuge - 1, by omega⟩) true
      let ρ := sqrtU Tstar (M2Box hm_h Estar B_int / a4Box hm_h Estar B_int)
      let E_b : (Fin 3 → Fin stage1_Mhuge) → Bool → ShapeEllipseU Tstar := fun x a =>
        boostShapeEllipseU (e_top.northNorm (Estar (fun j => B_int j (x j)) a)) ρ
          (by
            rw [← e_top.northNorm_self]
            exact (northNorm_subset_iff e_top _ _).mpr
              ((hord_star _ _ a true).mp ⟨fun j => (hS1'_mono j).monotone ((hB j).monotone (Fin.le_def.mpr (by dsimp only; omega))), Or.inr rfl⟩))
          (sqrtU_pos Tstar (div_pos hok.1 (lt_trans hok.1 hok.2.2.1)))
      (∀ z, (E_b z true).nearDisk (200 * M2Box hm_h Estar B_int)) ∧
      IsInfinitesimal (200 * M2Box hm_h Estar B_int) ∧
      ∃ (p_1 : ℝ × ℝ) (off : Fin 3 → ℕ),
        p_1.1 ^ 2 + p_1.2 ^ 2 = 1 ∧ (∀ j, off j + max 3 stage1_Mrot ≤ stage1_Mhuge) ∧
        ∀ (y z : Fin 3 → Fin stage1_Mhuge),
          (∀ j, (y j).1 < off j + max 3 stage1_Mrot) → (∀ j, off j ≤ (z j).1) →
          ∀ u : Tstar.carrier × Tstar.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
            (E_b z true).supportFn u < (E_b y false).supportFn u →
            IsInfinitesimal (u.1 - ofReal Tstar p_1.1) ∧ IsInfinitesimal (u.2 - ofReal Tstar p_1.2) := fun B hB => by
    have hok := hS1'_h_ok B hB
    exact stage1_boosted_box_lock (m_core := max 3 stage1_Mrot) (le_max_left _ _) Estar sBstar hsBstar_nn hsBstar_inf
      hord_star hdisk_star hnd_star hM_S1_pos hceil_star
      (fun j i => S1' j (B j ⟨i.1 + 1, by have hi : i.1 < stage1_Mhuge := i.2; omega⟩))
      (fun j a b h => hS1'_mono j (hB j (by simp only [Fin.lt_def] at h ⊢; omega)))
      hok.1 hok.2.1 hok.2.2.1 hok.2.2.2
  -- 3-color `(M_s + 2)`-boxes and then `(M_huge + 2)`-boxes by `classifyPt p_1`!
  let col3_s : (Fin 3 → Fin (stage1_Ms + 2) → Fin M_S1_inner) → Fin 3 := fun B =>
    if hB : ∀ j, StrictMono (B j) then classifyPt (Classical.choose (hlock_s B hB)) else 0
  obtain ⟨ι3_s, c3s, hι3_s, hc3s⟩ := hM_inner col3_s
  let col3_h : (Fin 3 → Fin (stage1_Mhuge + 2) → Fin M_3h) → Fin 3 := fun B =>
    if hB : ∀ j, StrictMono (B j) then
      classifyPt (Classical.choose (hlock_h (fun j i => ι3_s j (B j i)) (fun j a b h => hι3_s j (hB j h))).2.2)
    else 0
  obtain ⟨ι3_h, c3h, hι3_h, hc3h⟩ := hM3h col3_h
  let S3 : Fin 3 → Fin L_core → Fin M_S1_inner := fun j i => ι3_s j (ι3_h j i)
  have hS3_mono : ∀ j, StrictMono (S3 j) := fun j a b h => hι3_s j (hι3_h j h)
  -- Helper for Case (a) (`p₁ = (0, +1)` at either size): `boost_pushforward_north_implies_o` ⇒ `IsHQuad` ⇒ `thm_4_4_hquad`!
  have hrefute_north : ∀ {m_box : ℕ} (hm_c : mCoreHQ ≤ m_box) (hL : stage1_MHQ m_box hm_c ≤ L_core),
      (∀ (B : Fin 3 → Fin (m_box + 2) → Fin (stage1_MHQ m_box hm_c)) (hB : ∀ j, StrictMono (B j)),
        let hm : 1 ≤ m_box := by have := mCoreHQ_ge_25; omega
        let B_int : Fin 3 → Fin m_box → Fin M_S1 := fun j i => S1' j (S3 j ⟨(B j ⟨i.1 + 1, by omega⟩).1, lt_of_lt_of_le (B j _).2 hL⟩)
        ∃ (hM2 : 0 < M2Box hm Estar B_int)
          (_hdom : IsLittleO (A0Box hm Estar B_int + sqrtU Tstar (a4Box hm Estar B_int * A0Box hm Estar B_int)) (M2Box hm Estar B_int))
          (ht1 : M2Box hm Estar B_int < a4Box hm Estar B_int),
          IsInfinitesimal (sqrtU Tstar (M2Box hm Estar B_int / a4Box hm Estar B_int)) ∧
          let e_top := Estar (fun j => B_int j ⟨m_box - 1, by omega⟩) true
          let ρ := sqrtU Tstar (M2Box hm Estar B_int / a4Box hm Estar B_int)
          let E_b : (Fin 3 → Fin m_box) → Bool → ShapeEllipseU Tstar := fun x a =>
            boostShapeEllipseU (e_top.northNorm (Estar (fun j => B_int j (x j)) a)) ρ
              (by
                rw [← e_top.northNorm_self]
                exact (northNorm_subset_iff e_top _ _).mpr
                  ((hord_star _ _ a true).mp ⟨fun j => (hS1'_mono j).monotone ((hS3_mono j).monotone ((hB j).monotone (Fin.le_def.mpr (by dsimp only; omega)))), Or.inr rfl⟩))
              (sqrtU_pos Tstar (div_pos hM2 (lt_trans hM2 ht1)))
          ∃ off : Fin 3 → ℕ, (∀ j, off j + mCoreHQ ≤ m_box) ∧
            ∀ (y z : Fin 3 → Fin m_box),
              (∀ j, (y j).1 < off j + mCoreHQ) → (∀ j, off j ≤ (z j).1) →
              ∀ u_t : Tstar.carrier × Tstar.carrier, u_t.1 ^ 2 + u_t.2 ^ 2 = 1 →
                (E_b z true).supportFn u_t < (E_b y false).supportFn u_t →
                IsInfinitesimal u_t.1 ∧ IsInfinitesimal (u_t.2 - 1)) →
      False := fun {m_box} hm_c hL hnorth =>
    stage1_refute_north_helper hm_c Estar sBstar hsBstar_nn hsBstar_inf hord_star hdisk_star hnd_star hwit_star
      (fun j i => S1' j (S3 j ⟨i.1, lt_of_lt_of_le i.2 hL⟩))
      (fun j a b h => hS1'_mono j (hS3_mono j h))
      hnorth
  -- Check all 9 pairs `(c3h, c3s) ∈ Fin 3 × Fin 3`!
  -- First rule out `c3s = 0` (3 pairs) and `c3h = 0` (2 more pairs)!
  fin_cases c3s
  · -- `c3s = 0`: every `M_s`-box in `S3` locks to `(0, +1)`!
    exact hrefute_north hm_s_core (le_trans (le_max_left _ _) (le_max_left _ _)) (fun B hB => by
      let B_in : Fin 3 → Fin (stage1_Ms + 2) → Fin M_S1_inner := fun j i => S3 j ⟨(B j i).1, lt_of_lt_of_le (B j i).2 (le_trans (le_max_left _ _) (le_max_left _ _))⟩
      have hB_in : ∀ j, StrictMono (B_in j) := fun j a b h => hS3_mono j (hB j h)
      have hok := hS1'_s_ok B_in hB_in
      have hspec := Classical.choose_spec (hlock_s B_in hB_in)
      set p1 := Classical.choose (hlock_s B_in hB_in)
      have hp1_eq : p1 = (0, 1) := by
        have hc := hc3s (fun j i => ι3_h j ⟨(B j i).1, lt_of_lt_of_le (B j i).2 (le_trans (le_max_left _ _) (le_max_left _ _))⟩)
          (fun j a b h => hι3_h j (hB j h))
        dsimp only [col3_s, classifyPt] at hc; rw [dif_pos hB_in] at hc
        split_ifs at hc with h1 h2
        · exact h1
        · exact absurd hc (by decide)
        · exact absurd hc (by decide)
      obtain ⟨off, _, hoff, hlk⟩ := hspec
      refine ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2, off, hoff, fun y z hy hz u_t hu_t hsep_t => ?_⟩
      have h := hlk y z hy hz u_t hu_t hsep_t
      rw [hp1_eq] at h; simpa [map_zero, map_one, sub_zero] using h)
  -- Now `c3s ∈ {1, 2}` (`p₁(B') ≠ (0, +1)` for every size-`M_s` box `B' ⊆ S3`!). Check `c3h`!
  · fin_cases c3h
    · -- `c3h = 0`: every `M_huge`-box in `S3` locks to `(0, +1)`!
      exact hrefute_north hm_h_core (le_trans (le_max_right _ _) (le_max_left _ _)) (fun B hB => by
        let B_in : Fin 3 → Fin (stage1_Mhuge + 2) → Fin M_S1_inner := fun j i => S3 j ⟨(B j i).1, lt_of_lt_of_le (B j i).2 (le_trans (le_max_right _ _) (le_max_left _ _))⟩
        have hB_in : ∀ j, StrictMono (B_in j) := fun j a b h => hS3_mono j (hB j h)
        have hok := hS1'_h_ok B_in hB_in
        have hspec := Classical.choose_spec (hlock_h B_in hB_in).2.2
        set p1 := Classical.choose (hlock_h B_in hB_in).2.2
        have hp1_eq : p1 = (0, 1) := by
          have hc := hc3h (fun j i => ⟨(B j i).1, lt_of_lt_of_le (B j i).2 (le_trans (le_max_right _ _) (le_max_left _ _))⟩)
            (fun j a b h => hB j h)
          dsimp only [col3_h, classifyPt] at hc
          split_ifs at hc with hmon h1 h2
          · exact h1
          · exact absurd hc (by decide)
          · exact absurd hc (by decide)
          · exact absurd (fun j a b h => hι3_h j (hB j h)) hmon
        obtain ⟨off, _, hoff, hlk⟩ := hspec
        have hMrot_ge : mCoreHQ ≤ max 3 stage1_Mrot := by
          have h1 := stage1_Ms_ge
          have h2 : stage1_Ms + 2 ≤ stage1_Mrot := le_trans (Classical.choose_spec (thm_4_4_hquad stage1_Ms hm_s_core)).1 (le_trans (le_max_right _ _) (le_max_left _ _))
          omega
        refine ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2, off, fun j => by have := hoff j; omega, fun y z hy hz u_t hu_t hsep_t => ?_⟩
        have h := hlk y z (fun j => by have := hy j; omega) hz u_t hu_t hsep_t
        rw [hp1_eq] at h; simpa [map_zero, map_one, sub_zero] using h)
    · -- `c3h = 1, c3s = 1` → Case (d) (`stage1_case_d_south`)!
      let B0 : Fin 3 → Fin (stage1_Mhuge + 2) → Fin L_core := fun _ i => ⟨i.1, lt_of_lt_of_le i.2 (le_max_right _ _)⟩
      have hB0 : ∀ j, StrictMono (B0 j) := fun _ _ _ h => h
      let B0_in : Fin 3 → Fin (stage1_Mhuge + 2) → Fin M_S1_inner := fun j i => S3 j (B0 j i)
      have hB0_in : ∀ j, StrictMono (B0_in j) := fun j a b h => hS3_mono j (hB0 j h)
      have hok0 := hS1'_h_ok B0_in hB0_in
      have hlk0 := hlock_h B0_in hB0_in
      set p0 := Classical.choose hlk0.2.2
      obtain ⟨off0, hp0_unit, hoff0, hlk0_w⟩ := Classical.choose_spec hlk0.2.2
      have hp0_eq : p0 = (0, -1) := by
        have hc := hc3h B0 hB0
        dsimp only [col3_h, classifyPt] at hc
        split_ifs at hc with hmon h1 h2
        · exact absurd hc (by decide)
        · exact h2
        · exact absurd hc (by decide)
        · exact absurd (fun j a b h => hι3_h j (hB0 j h)) hmon
      refine stage1_case_d_south Estar sBstar hsBstar_nn hsBstar_inf hord_star hdisk_star hnd_star
        (fun j i => S1' j (B0_in j ⟨i.1 + 1, by omega⟩)) (fun j a b h => hS1'_mono j (hB0_in j (by simp only [Fin.lt_def] at h ⊢; omega)))
        hok0.1 hok0.2.1 hok0.2.2.1 hok0.2.2.2 off0 (fun j => by have := hoff0 j; omega)
        ⟨hlk0.1, hlk0.2.1, fun y z hy hz u hu hsep => by
          have h := hlk0_w y z (fun j => by have := hy j; omega) hz u hu hsep
          change IsInfinitesimal (u.1 - ofReal Tstar p0.1) ∧ IsInfinitesimal (u.2 - ofReal Tstar p0.2) at h
          rw [hp0_eq] at h; simpa [map_zero, map_neg, map_one, sub_zero] using h⟩
        (fun B' hB' => ?_)
      -- Pad `B' : [M_s]³ ⊆ [M_huge]³` with `0` and `M_huge + 1` in `B0` to form an `(M_s + 2)`-box in `S3`!
      let B'_pad : Fin 3 → Fin (stage1_Ms + 2) → Fin L_core := fun j i =>
        if h0 : i.1 = 0 then B0 j ⟨0, by omega⟩
        else if hhi : i.1 = stage1_Ms + 1 then B0 j ⟨stage1_Mhuge + 1, by omega⟩
        else B0 j ⟨(B' j ⟨i.1 - 1, by omega⟩).1 + 1, by omega⟩
      have hB'_pad : ∀ j, StrictMono (B'_pad j) := fun j a b hab => by
        dsimp only [B'_pad, B0]; split_ifs with ha0 ha1 hb0 hb1 hb0' hb1' <;> simp only [Fin.lt_def]
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · have := hB' j (show (⟨a.1 - 1, by omega⟩ : Fin stage1_Ms) < ⟨b.1 - 1, by omega⟩ by simp only [Fin.lt_def]; omega)
          exact Nat.add_lt_add_right this 1
      let B'_in : Fin 3 → Fin (stage1_Ms + 2) → Fin M_S1_inner := fun j i => S3 j (B'_pad j i)
      have hB'_in : ∀ j, StrictMono (B'_in j) := fun j a b h => hS3_mono j (hB'_pad j h)
      have hpad_int : (fun j (i : Fin stage1_Ms) => S1' j (B'_in j ⟨i.1 + 1, by omega⟩)) =
          (fun j i => S1' j (B0_in j ⟨(B' j i).1 + 1, by omega⟩)) := by
        funext j i; dsimp only [B'_in, B'_pad, B0_in]
        rw [dif_neg (by omega), dif_neg (by omega)]
        have hi : (⟨i.1 + 1 - 1, by omega⟩ : Fin stage1_Ms) = i := by ext; dsimp only; omega
        simp only [hi]
      have hpad_pt : ∀ j (i : Fin stage1_Ms), S1' j (B'_in j ⟨i.1 + 1, by omega⟩) = S1' j (B0_in j ⟨(B' j i).1 + 1, by omega⟩) :=
        fun j i => congrFun (congrFun hpad_int j) i
      have hpad_top : ∀ j, S1' j (B'_in j ⟨stage1_Ms - 1 + 1, by omega⟩) = S1' j (B0_in j ⟨(B' j ⟨stage1_Ms - 1, by omega⟩).1 + 1, by omega⟩) :=
        fun j => hpad_pt j ⟨stage1_Ms - 1, by omega⟩
      have hok' := hS1'_s_ok B'_in hB'_in
      have hspec' := Classical.choose_spec (hlock_s B'_in hB'_in)
      set p' := Classical.choose (hlock_s B'_in hB'_in)
      have hp'_ne : p' ≠ (0, 1) := by
        have hc := hc3s (fun j i => ι3_h j (B'_pad j i)) (fun j a b h => hι3_h j (hB'_pad j h))
        dsimp only [col3_s, classifyPt] at hc; rw [dif_pos hB'_in] at hc
        intro h0; rw [if_pos h0] at hc; exact absurd hc (by decide)
      obtain ⟨off', hp'_u, hoff', hlk'⟩ := hspec'
      rw [hpad_int] at hok'
      refine ⟨hok'.1, hok'.2.1, hok'.2.2.1, hok'.2.2.2, p', off', hp'_u, hp'_ne, hoff', fun y z hy hz u hu hsep => hlk' y z hy hz u hu ?_⟩
      convert hsep using 2 <;> simp only [hpad_int, hpad_pt, hpad_top]
    · -- `c3h = 2, c3s = 1` → Case (c) (`stage1_case_c_finite_w0`)!
      let B0 : Fin 3 → Fin (stage1_Mhuge + 2) → Fin L_core := fun _ i => ⟨i.1, lt_of_lt_of_le i.2 (le_max_right _ _)⟩
      have hB0 : ∀ j, StrictMono (B0 j) := fun _ _ _ h => h
      let B0_in : Fin 3 → Fin (stage1_Mhuge + 2) → Fin M_S1_inner := fun j i => S3 j (B0 j i)
      have hB0_in : ∀ j, StrictMono (B0_in j) := fun j a b h => hS3_mono j (hB0 j h)
      have hok0 := hS1'_h_ok B0_in hB0_in
      have hlk0 := hlock_h B0_in hB0_in
      set p0 := Classical.choose hlk0.2.2
      obtain ⟨off0, hp0_unit, hoff0, hlk0_w⟩ := Classical.choose_spec hlk0.2.2
      have hp0_x : p0.1 ≠ 0 := by
        have hc := hc3h B0 hB0
        dsimp only [col3_h, classifyPt] at hc
        split_ifs at hc with hmon h1 h2
        · exact absurd hc (by decide)
        · exact absurd hc (by decide)
        · intro hx0
          have hy2 : p0.2 ^ 2 = 1 := by nlinarith only [hp0_unit, hx0]
          rcases sq_eq_one_iff.mp hy2 with h | h
          · exact h1 (Prod.ext hx0 h)
          · exact h2 (Prod.ext hx0 h)
        · exact absurd (fun j a b h => hι3_h j (hB0 j h)) hmon
      refine stage1_case_c_finite_w0 Estar sBstar hsBstar_nn hsBstar_inf hord_star hdisk_star hnd_star
        (fun j i => S1' j (B0_in j ⟨i.1 + 1, by omega⟩)) (fun j a b h => hS1'_mono j (hB0_in j (by simp only [Fin.lt_def] at h ⊢; omega)))
        hok0.1 hok0.2.1 hok0.2.2.1 hok0.2.2.2 p0 hp0_unit hp0_x off0 (fun j => by have := hoff0 j; omega)
        (fun B' hB' => ?_)
        ⟨hlk0.1, hlk0.2.1, fun y z hy hz u hu hsep => hlk0_w y z (fun j => by have := hy j; omega) hz u hu hsep⟩
      let B'_pad : Fin 3 → Fin (stage1_Ms + 2) → Fin M_S1_inner := fun j i =>
        if h0 : i.1 = 0 then B0_in j ⟨0, by omega⟩
        else if hhi : i.1 = stage1_Ms + 1 then B0_in j ⟨stage1_Mhuge + 1, by omega⟩
        else B0_in j ⟨(B' j ⟨i.1 - 1, by omega⟩).1 + 1, by omega⟩
      have hB'_pad : ∀ j, StrictMono (B'_pad j) := fun j a b hab => by
        dsimp only [B'_pad]; split_ifs with ha0 ha1 hb0 hb1 hb0' hb1' <;> apply hB0_in j <;> simp only [Fin.lt_def]
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · have := hB' j (show (⟨a.1 - 1, by omega⟩ : Fin stage1_Ms) < ⟨b.1 - 1, by omega⟩ by simp only [Fin.lt_def]; omega)
          exact Nat.add_lt_add_right this 1
      have hok' := hS1'_s_ok B'_pad hB'_pad
      have hpad_int : (fun j (i : Fin stage1_Ms) => S1' j (B'_pad j ⟨i.1 + 1, by omega⟩)) =
          (fun j i => S1' j (B0_in j ⟨(B' j i).1 + 1, by omega⟩)) := by
        funext j i; dsimp only [B'_pad]
        rw [dif_neg (by omega), dif_neg (by omega)]
        have hi : (⟨i.1 + 1 - 1, by omega⟩ : Fin stage1_Ms) = i := by ext; dsimp only; omega
        simp only [hi]
      rw [hpad_int] at hok'; exact ⟨hok'.1, hok'.2.1⟩
  · -- `c3s = 2` (symmetric to `c3s = 1`, identical check on `c3h`!)
    fin_cases c3h
    · exact hrefute_north hm_h_core (le_trans (le_max_right _ _) (le_max_left _ _)) (fun B hB => by
        let B_in : Fin 3 → Fin (stage1_Mhuge + 2) → Fin M_S1_inner := fun j i => S3 j ⟨(B j i).1, lt_of_lt_of_le (B j i).2 (le_trans (le_max_right _ _) (le_max_left _ _))⟩
        have hB_in : ∀ j, StrictMono (B_in j) := fun j a b h => hS3_mono j (hB j h)
        have hok := hS1'_h_ok B_in hB_in
        have hspec := Classical.choose_spec (hlock_h B_in hB_in).2.2
        set p1 := Classical.choose (hlock_h B_in hB_in).2.2
        have hp1_eq : p1 = (0, 1) := by
          have hc := hc3h (fun j i => ⟨(B j i).1, lt_of_lt_of_le (B j i).2 (le_trans (le_max_right _ _) (le_max_left _ _))⟩)
            (fun j a b h => hB j h)
          dsimp only [col3_h, classifyPt] at hc
          split_ifs at hc with hmon h1 h2
          · exact h1
          · exact absurd hc (by decide)
          · exact absurd hc (by decide)
          · exact absurd (fun j a b h => hι3_h j (hB j h)) hmon
        obtain ⟨off, _, hoff, hlk⟩ := hspec
        have hMrot_ge : mCoreHQ ≤ max 3 stage1_Mrot := by
          have h1 := stage1_Ms_ge
          have h2 : stage1_Ms + 2 ≤ stage1_Mrot := le_trans (Classical.choose_spec (thm_4_4_hquad stage1_Ms hm_s_core)).1 (le_trans (le_max_right _ _) (le_max_left _ _))
          omega
        refine ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2, off, fun j => by have := hoff j; omega, fun y z hy hz u_t hu_t hsep_t => ?_⟩
        have h := hlk y z (fun j => by have := hy j; omega) hz u_t hu_t hsep_t
        rw [hp1_eq] at h; simpa [map_zero, map_one, sub_zero] using h)
    · -- `c3h = 1, c3s = 2` → Case (d) (`stage1_case_d_south`)!
      let B0 : Fin 3 → Fin (stage1_Mhuge + 2) → Fin L_core := fun _ i => ⟨i.1, lt_of_lt_of_le i.2 (le_max_right _ _)⟩
      have hB0 : ∀ j, StrictMono (B0 j) := fun _ _ _ h => h
      let B0_in : Fin 3 → Fin (stage1_Mhuge + 2) → Fin M_S1_inner := fun j i => S3 j (B0 j i)
      have hB0_in : ∀ j, StrictMono (B0_in j) := fun j a b h => hS3_mono j (hB0 j h)
      have hok0 := hS1'_h_ok B0_in hB0_in
      have hlk0 := hlock_h B0_in hB0_in
      set p0 := Classical.choose hlk0.2.2
      obtain ⟨off0, hp0_unit, hoff0, hlk0_w⟩ := Classical.choose_spec hlk0.2.2
      have hp0_eq : p0 = (0, -1) := by
        have hc := hc3h B0 hB0
        dsimp only [col3_h, classifyPt] at hc
        split_ifs at hc with hmon h1 h2
        · exact absurd hc (by decide)
        · exact h2
        · exact absurd hc (by decide)
        · exact absurd (fun j a b h => hι3_h j (hB0 j h)) hmon
      refine stage1_case_d_south Estar sBstar hsBstar_nn hsBstar_inf hord_star hdisk_star hnd_star
        (fun j i => S1' j (B0_in j ⟨i.1 + 1, by omega⟩)) (fun j a b h => hS1'_mono j (hB0_in j (by simp only [Fin.lt_def] at h ⊢; omega)))
        hok0.1 hok0.2.1 hok0.2.2.1 hok0.2.2.2 off0 (fun j => by have := hoff0 j; omega)
        ⟨hlk0.1, hlk0.2.1, fun y z hy hz u hu hsep => by
          have h := hlk0_w y z (fun j => by have := hy j; omega) hz u hu hsep
          change IsInfinitesimal (u.1 - ofReal Tstar p0.1) ∧ IsInfinitesimal (u.2 - ofReal Tstar p0.2) at h
          rw [hp0_eq] at h; simpa [map_zero, map_neg, map_one, sub_zero] using h⟩
        (fun B' hB' => ?_)
      let B'_pad : Fin 3 → Fin (stage1_Ms + 2) → Fin L_core := fun j i =>
        if h0 : i.1 = 0 then B0 j ⟨0, by omega⟩
        else if hhi : i.1 = stage1_Ms + 1 then B0 j ⟨stage1_Mhuge + 1, by omega⟩
        else B0 j ⟨(B' j ⟨i.1 - 1, by omega⟩).1 + 1, by omega⟩
      have hB'_pad : ∀ j, StrictMono (B'_pad j) := fun j a b hab => by
        dsimp only [B'_pad, B0]; split_ifs with ha0 ha1 hb0 hb1 hb0' hb1' <;> simp only [Fin.lt_def]
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · have := hB' j (show (⟨a.1 - 1, by omega⟩ : Fin stage1_Ms) < ⟨b.1 - 1, by omega⟩ by simp only [Fin.lt_def]; omega)
          exact Nat.add_lt_add_right this 1
      let B'_in : Fin 3 → Fin (stage1_Ms + 2) → Fin M_S1_inner := fun j i => S3 j (B'_pad j i)
      have hB'_in : ∀ j, StrictMono (B'_in j) := fun j a b h => hS3_mono j (hB'_pad j h)
      have hpad_int : (fun j (i : Fin stage1_Ms) => S1' j (B'_in j ⟨i.1 + 1, by omega⟩)) =
          (fun j i => S1' j (B0_in j ⟨(B' j i).1 + 1, by omega⟩)) := by
        funext j i; dsimp only [B'_in, B'_pad, B0_in]
        rw [dif_neg (by omega), dif_neg (by omega)]
        have hi : (⟨i.1 + 1 - 1, by omega⟩ : Fin stage1_Ms) = i := by ext; dsimp only; omega
        simp only [hi]
      have hpad_pt : ∀ j (i : Fin stage1_Ms), S1' j (B'_in j ⟨i.1 + 1, by omega⟩) = S1' j (B0_in j ⟨(B' j i).1 + 1, by omega⟩) :=
        fun j i => congrFun (congrFun hpad_int j) i
      have hpad_top : ∀ j, S1' j (B'_in j ⟨stage1_Ms - 1 + 1, by omega⟩) = S1' j (B0_in j ⟨(B' j ⟨stage1_Ms - 1, by omega⟩).1 + 1, by omega⟩) :=
        fun j => hpad_pt j ⟨stage1_Ms - 1, by omega⟩
      have hok' := hS1'_s_ok B'_in hB'_in
      have hspec' := Classical.choose_spec (hlock_s B'_in hB'_in)
      set p' := Classical.choose (hlock_s B'_in hB'_in)
      have hp'_ne : p' ≠ (0, 1) := by
        have hc := hc3s (fun j i => ι3_h j (B'_pad j i)) (fun j a b h => hι3_h j (hB'_pad j h))
        dsimp only [col3_s, classifyPt] at hc; rw [dif_pos hB'_in] at hc
        intro h0; rw [if_pos h0] at hc; exact absurd hc (by decide)
      obtain ⟨off', hp'_u, hoff', hlk'⟩ := hspec'
      rw [hpad_int] at hok'
      refine ⟨hok'.1, hok'.2.1, hok'.2.2.1, hok'.2.2.2, p', off', hp'_u, hp'_ne, hoff', fun y z hy hz u hu hsep => hlk' y z hy hz u hu ?_⟩
      convert hsep using 2 <;> simp only [hpad_int, hpad_pt, hpad_top]
    · -- `c3h = 2, c3s = 2` → Case (c) (`stage1_case_c_finite_w0`)!
      let B0 : Fin 3 → Fin (stage1_Mhuge + 2) → Fin L_core := fun _ i => ⟨i.1, lt_of_lt_of_le i.2 (le_max_right _ _)⟩
      have hB0 : ∀ j, StrictMono (B0 j) := fun _ _ _ h => h
      let B0_in : Fin 3 → Fin (stage1_Mhuge + 2) → Fin M_S1_inner := fun j i => S3 j (B0 j i)
      have hB0_in : ∀ j, StrictMono (B0_in j) := fun j a b h => hS3_mono j (hB0 j h)
      have hok0 := hS1'_h_ok B0_in hB0_in
      have hlk0 := hlock_h B0_in hB0_in
      set p0 := Classical.choose hlk0.2.2
      obtain ⟨off0, hp0_unit, hoff0, hlk0_w⟩ := Classical.choose_spec hlk0.2.2
      have hp0_x : p0.1 ≠ 0 := by
        have hc := hc3h B0 hB0
        dsimp only [col3_h, classifyPt] at hc
        split_ifs at hc with hmon h1 h2
        · exact absurd hc (by decide)
        · exact absurd hc (by decide)
        · intro hx0
          have hy2 : p0.2 ^ 2 = 1 := by nlinarith only [hp0_unit, hx0]
          rcases sq_eq_one_iff.mp hy2 with h | h
          · exact h1 (Prod.ext hx0 h)
          · exact h2 (Prod.ext hx0 h)
        · exact absurd (fun j a b h => hι3_h j (hB0 j h)) hmon
      refine stage1_case_c_finite_w0 Estar sBstar hsBstar_nn hsBstar_inf hord_star hdisk_star hnd_star
        (fun j i => S1' j (B0_in j ⟨i.1 + 1, by omega⟩)) (fun j a b h => hS1'_mono j (hB0_in j (by simp only [Fin.lt_def] at h ⊢; omega)))
        hok0.1 hok0.2.1 hok0.2.2.1 hok0.2.2.2 p0 hp0_unit hp0_x off0 (fun j => by have := hoff0 j; omega)
        (fun B' hB' => ?_)
        ⟨hlk0.1, hlk0.2.1, fun y z hy hz u hu hsep => hlk0_w y z (fun j => by have := hy j; omega) hz u hu hsep⟩
      let B'_pad : Fin 3 → Fin (stage1_Ms + 2) → Fin M_S1_inner := fun j i =>
        if h0 : i.1 = 0 then B0_in j ⟨0, by omega⟩
        else if hhi : i.1 = stage1_Ms + 1 then B0_in j ⟨stage1_Mhuge + 1, by omega⟩
        else B0_in j ⟨(B' j ⟨i.1 - 1, by omega⟩).1 + 1, by omega⟩
      have hB'_pad : ∀ j, StrictMono (B'_pad j) := fun j a b hab => by
        dsimp only [B'_pad]; split_ifs with ha0 ha1 hb0 hb1 hb0' hb1' <;> apply hB0_in j <;> simp only [Fin.lt_def]
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · have := hB' j (show (⟨a.1 - 1, by omega⟩ : Fin stage1_Ms) < ⟨b.1 - 1, by omega⟩ by simp only [Fin.lt_def]; omega)
          exact Nat.add_lt_add_right this 1
      have hok' := hS1'_s_ok B'_pad hB'_pad
      have hpad_int : (fun j (i : Fin stage1_Ms) => S1' j (B'_pad j ⟨i.1 + 1, by omega⟩)) =
          (fun j i => S1' j (B0_in j ⟨(B' j i).1 + 1, by omega⟩)) := by
        funext j i; dsimp only [B'_pad]
        rw [dif_neg (by omega), dif_neg (by omega)]
        have hi : (⟨i.1 + 1 - 1, by omega⟩ : Fin stage1_Ms) = i := by ext; dsimp only; omega
        simp only [hi]
      rw [hpad_int] at hok'; exact ⟨hok'.1, hok'.2.1⟩

end EllipseOrders
