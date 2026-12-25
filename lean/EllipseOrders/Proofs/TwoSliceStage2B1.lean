module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.TwoSliceStage2A
public import EllipseOrders.Proofs.HQuadStep2

@[expose] public section

noncomputable section

/-!
# Stage 2B of Theorem 4.2 (`thm:wall1`): Subcase 2a Refutation & Subcase 2b Boost-Pinning

Implements Case 2 (`k* = k_4`, same `(h_0, h_4)` direction) of Stage 2 of Theorem 4.2:
1. `stage2_case2a_refute`: complete refutation of Subcase 2a (Appendix C, growing & shrinking,
   all 3 axes) when the `R4 := f(0, +1) / f(0, -1)` Ratio-Ramsey triple has some `c_j* ≠ 0`;
2. `supportDiff_boost_lower_ultra` & `supportDiff_boost_upper_ultra`: direct `UltraTree` lift
   of Lemma 2.1(5) (`lem_2_1_support_diff_bounds_proved`);
3. `stage2_subcase2b_pin`: complete Subcase 2b (`(c_1*, c_2*, c_3*) = (0, 0, 0)`):
   - refutes `r_G ≳ 1` (unboosted comparison),
   - boosts `G` by `g_{r_G} ∘ T_np(e_top)`, applies `lem_4_6_boost_floor` + `ceiling_lock_single_zero`,
   - refutes `p_1 = (0, +1)` and `p_1 = (0, -1)`,
   - forces finite `p_1 = u(w̃_0)` (`w̃_0 ≠ 0`) and pins every `m_2³` sub-box `G' ⊆ G*` via
     Layer-1 `stage1_balanced_box_extraction` + `aux_typeA_refutation` + Finite Pigeonhole
     to a `C_0*`-balanced box `G'' ⊆ G'` whose canonical edge `e*(G'')` minimizes at
     `φ_0 + o(r_G)` (`φ_0 = -2 (m22 / m11) w̃_0 r_G ≠ 0`, infinitesimal)!
-/

namespace EllipseOrders

open Filter UltraTree ShapeEllipseU

/-- Monotonicity of `northNorm` with respect to set inclusion. -/
lemma northNorm_subset_mono {T : UltraTree} (e₀ : ShapeEllipseU T) {e₁ e₂ : ShapeEllipseU T}
    (h : e₁.toSet ⊆ e₂.toSet) :
    (northNorm e₀ e₁).toSet ⊆ (northNorm e₀ e₂).toSet :=
  (northNorm_subset_iff e₀ e₁ e₂).mpr h

/-- Nonnegative dual-quartic coefficient bounds for any `e : ShapeEllipseU T` inside `unitDisk2DU T`. -/
lemma dualQuartic_coeff_bounds_ultra (T : UltraTree) (e : ShapeEllipseU T)
    (heB : e.toSet ⊆ unitDisk2DU T) :
    let Γ := max 0 e.dualCoeff2 + 2 * sqrtU T (e.dualCoeff0 * e.dualCoeff4)
    0 ≤ e.dualCoeff0 ∧ 0 ≤ e.dualCoeff4 ∧
    -2 * sqrtU T (e.dualCoeff0 * e.dualCoeff4) ≤ e.dualCoeff2 ∧
    |e.dualCoeff1| ≤ 7 * sqrtU T (e.dualCoeff0 * Γ) ∧
    |e.dualCoeff3| ≤ 8 * sqrtU T (e.dualCoeff4 * Γ) :=
  nonneg_quartic_coeff_bounds_ultra T e.dualCoeff0 e.dualCoeff1 e.dualCoeff2 e.dualCoeff3 e.dualCoeff4
    fun w => by rw [← dualQuartic_eq_poly_ultra T e w]; exact (dualQuartic_part1_ultra T e heB w).2.1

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

/-! ### Part 1: Subcase 2a Refutation (Appendix C, Growing & Shrinking, All 3 Axes) -/

set_option maxHeartbeats 1600000 in
/-- **Stage 2 Subcase 2a Refutation (Appendix C)**:
On a `C_0`-balanced grid `G` of side `M ≥ 2 * m1 + 5` (`m1 ≥ 25`) where `h_4` and `h_0` BOTH obey
`IsLexFactor` along axis `0` with the SAME direction `isGrow` and factor `C_h ≥ 10^12 (1 + C_0)²`,
and `R4(x) := (h_0(x) - h_0(anchor)) / (h_4(x) - h_4(anchor))` (growing: `anchor = 0`; shrinking:
`R4(x) := (h_0(anchor) - h_0(x)) / (h_4(anchor) - h_4(x))` with `anchor = M - 1`) obeys Ratio-Ramsey
on `[1, M - 2]³` with threshold `K_4 ≥ 10^23 * (1 + C_0)^4` and band triple `cStar : Fin 3 → ℤ`
having SOME `cStar j ≠ 0`, we obtain `False`! -/
theorem stage2_case2a_refute {T : UltraTree} {M m1 C0 : ℕ}
    (hm1 : 25 ≤ m1) (hM : 2 * m1 + 5 ≤ M)
    (E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T)
    (sB : T.carrier) (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (hord : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E x a).toSet ⊆ (E y b).toSet)
    (hdisk : ∀ z, (E z true).toSet ⊆ unitDisk2DU T)
    (hnd : ∀ z, (E z true).nearDisk sB)
    (hwit : ∀ y z u, u.1 ^ 2 + u.2 ^ 2 = 1 → (E z true).supportFn u < (E y false).supportFn u →
      u ≠ (0, -1) ∧ IsInfinitesimal (u.1 / (1 + u.2)))
    (hbal : ∀ (B : Fin 3 → Fin m1 → Fin M), (∀ j, StrictMono (B j)) →
      M2Box (by omega) E B ≤ ofReal T C0 * (A0Box (by omega) E B + sqrtU T (a4Box (by omega) E B * A0Box (by omega) E B)))
    {Ch K4 : ℝ} {isGrow : Bool}
    (hCh : 10 ^ 12 * (1 + (C0 : ℝ)) ^ 2 ≤ Ch)
    (hK4 : 10 ^ 23 * (1 + (C0 : ℝ)) ^ 4 ≤ K4)
    (hlex4 : IsLexFactor T M (fun z => (E z true).supportFn (0, -1)) 0 1 Ch isGrow)
    (hlex0 : IsLexFactor T M (fun z => (E z true).supportFn (0, 1)) 0 1 Ch isGrow)
    (cStar : Fin 3 → ℤ) (hcStar_ne : ∃ j : Fin 3, cStar j ≠ 0)
    (hband :
      let anchor : Fin 3 → Fin M := fun _ => if isGrow then ⟨0, by omega⟩ else ⟨M - 1, by omega⟩
      let R4 : (Fin 3 → Fin M) → T.carrier := fun x =>
        if isGrow then
          ((E x true).supportFn (0, 1) - (E anchor true).supportFn (0, 1)) /
            ((E x true).supportFn (0, -1) - (E anchor true).supportFn (0, -1))
        else
          ((E anchor true).supportFn (0, 1) - (E x true).supportFn (0, 1)) /
            ((E anchor true).supportFn (0, -1) - (E x true).supportFn (0, -1))
      ∀ (j : Fin 3) (x y : Fin 3 → Fin M),
        (∀ i, 1 ≤ (x i).1 ∧ (x i).1 + 1 < M) →
        (∀ i, 1 ≤ (y i).1 ∧ (y i).1 + 1 < M) →
        (∀ i, i ≠ j → x i = y i) → x j < y j →
        (cStar j = 1 → ofReal T K4 * R4 x < R4 y) ∧
        (cStar j = -1 → ofReal T K4 * R4 y < R4 x) ∧
        (cStar j = 0 → R4 x ≤ ofReal T K4 * R4 y ∧ R4 y ≤ ofReal T K4 * R4 x))
    (hcStar_val : ∀ j, cStar j = -1 ∨ cStar j = 0 ∨ cStar j = 1) :
    False := by
  have hm1_pos : 1 ≤ m1 := by omega
  have hCh1000 : 1000 ≤ Ch := by have h0 : (0 : ℝ) ≤ C0 := Nat.cast_nonneg C0; nlinarith [hCh, h0]
  have hC0_nn : (0 : T.carrier) ≤ ofReal T C0 := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)
  have h1pC_ge1 : (1 : T.carrier) ≤ 1 + ofReal T C0 := by linarith only [hC0_nn]
  have hCh_T : 10 ^ 12 * (1 + ofReal T C0) ^ 2 ≤ ofReal T Ch := by
    have h := (ofReal_le_iff T).mpr hCh; simpa [map_mul, map_pow, map_add, map_one, map_ofNat] using h
  have hK4_T : 10 ^ 23 * (1 + ofReal T C0) ^ 4 ≤ ofReal T K4 := by
    have h := (ofReal_le_iff T).mpr hK4; simpa [map_mul, map_pow, map_add, map_one, map_ofNat] using h
  -- Swap transverse axes `1 ↔ 2` if `cStar 0 = 0 ∧ cStar 1 = 0` (so `cStar' 0 ≠ 0 ∨ cStar' 1 ≠ 0`)!
  set sw : Bool := decide (cStar 0 = 0 ∧ cStar 1 = 0)
  let σ : Equiv.Perm (Fin 3) := if sw then Equiv.swap 1 2 else Equiv.refl _
  have hσ0 : σ 0 = 0 := by dsimp only [σ]; split_ifs <;> decide
  have hσ0_symm : σ.symm 0 = 0 := by dsimp only [σ]; split_ifs <;> decide
  let E' : (Fin 3 → Fin M) → Bool → ShapeEllipseU T := fun x a => E (fun j => x (σ.symm j)) a
  let c' : Fin 3 → ℤ := fun j => cStar (σ j)
  have hc'_ne : c' 0 ≠ 0 ∨ c' 1 ≠ 0 := by
    dsimp only [c', σ, sw]; split_ifs with h01
    · rw [decide_eq_true_eq] at h01
      right; rcases hcStar_ne with ⟨j, hj⟩
      fin_cases j
      · exact absurd h01.1 hj
      · exact absurd h01.2 hj
      · simpa using hj
    · rw [decide_eq_true_eq] at h01
      push Not at h01
      by_cases h0 : cStar 0 = 0
      · exact Or.inr (by simpa using h01 h0)
      · exact Or.inl (by simpa using h0)
  have hord' : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E' x a).toSet ⊆ (E' y b).toSet := fun x y a b => by
    dsimp only [E']; rw [← hord]
    exact and_congr_left' ⟨fun h j => h (σ.symm j), fun h j => by simpa using h (σ j)⟩
  have hmono' : ∀ x y, x ≤ y → (E' x true).toSet ⊆ (E' y true).toSet := fun x y h => (hord' x y true true).mp ⟨h, Or.inr rfl⟩
  have hbal' : ∀ (B : Fin 3 → Fin m1 → Fin M), (∀ j, StrictMono (B j)) →
      M2Box hm1_pos E' B ≤ ofReal T C0 * (A0Box hm1_pos E' B + sqrtU T (a4Box hm1_pos E' B * A0Box hm1_pos E' B)) := fun B hB => by
    let Bσ : Fin 3 → Fin m1 → Fin M := fun j i => B (σ.symm j) i
    have hBσ : ∀ j, StrictMono (Bσ j) := fun j => hB (σ.symm j)
    have heq_box : ∀ (g : ShapeEllipseU T → T.carrier),
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨fun _ => ⟨0, by omega⟩⟩) (fun z => g (boxNorthNorm hm1_pos E' B z)) =
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨fun _ => ⟨0, by omega⟩⟩) (fun z => g (boxNorthNorm hm1_pos E Bσ z)) := fun g => by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun z _ => ?_
        have := Finset.le_sup' (f := fun z => g (boxNorthNorm hm1_pos E Bσ z)) (Finset.mem_univ (fun j => z (σ.symm j)))
        have hbn : boxNorthNorm hm1_pos E Bσ (fun j => z (σ.symm j)) = boxNorthNorm hm1_pos E' B z := rfl
        rwa [hbn] at this
      · refine Finset.sup'_le _ _ fun z _ => ?_
        have := Finset.le_sup' (f := fun z => g (boxNorthNorm hm1_pos E' B z)) (Finset.mem_univ (fun j => z (σ j)))
        have hbn : boxNorthNorm hm1_pos E' B (fun j => z (σ j)) = boxNorthNorm hm1_pos E Bσ z := by
          unfold boxNorthNorm E' Bσ; congr 1 <;> (congr 1; ext j; simp)
        rwa [hbn] at this
    have hA0_eq : A0Box hm1_pos E' B = A0Box hm1_pos E Bσ := heq_box ShapeEllipseU.dualCoeff0
    have hM2_eq : M2Box hm1_pos E' B = M2Box hm1_pos E Bσ := heq_box (fun e => max 0 e.dualCoeff2)
    have ha4_eq : a4Box hm1_pos E' B = a4Box hm1_pos E Bσ := heq_box ShapeEllipseU.dualCoeff4
    rw [hA0_eq, hM2_eq, ha4_eq]
    exact hbal Bσ hBσ
  have hlex4' : IsLexFactor T M (fun z => (E' z true).supportFn (0, -1)) 0 1 Ch isGrow := by
    have hp := hlex4.permute σ.symm; rwa [hσ0_symm] at hp
  have hlex0' : IsLexFactor T M (fun z => (E' z true).supportFn (0, 1)) 0 1 Ch isGrow := by
    have hp := hlex0.permute σ.symm; rwa [hσ0_symm] at hp
  have hmon0 : ∀ u v, u ≤ v → (E' u true).supportFn (0, 1) ≤ (E' v true).supportFn (0, 1) := fun u v h =>
    (subset_iff_supportFn_le T _ _).mp (hmono' u v h) (0, 1)
  have hmon4 : ∀ u v, u ≤ v → (E' u true).supportFn (0, -1) ≤ (E' v true).supportFn (0, -1) := fun u v h =>
    (subset_iff_supportFn_le T _ _).mp (hmono' u v h) (0, -1)
  let anchor : Fin 3 → Fin M := fun _ => if isGrow then ⟨0, by omega⟩ else ⟨M - 1, by omega⟩
  let R4' : (Fin 3 → Fin M) → T.carrier := fun x =>
    if isGrow then
      ((E' x true).supportFn (0, 1) - (E' anchor true).supportFn (0, 1)) /
        ((E' x true).supportFn (0, -1) - (E' anchor true).supportFn (0, -1))
    else
      ((E' anchor true).supportFn (0, 1) - (E' x true).supportFn (0, 1)) /
        ((E' anchor true).supportFn (0, -1) - (E' x true).supportFn (0, -1))
  have hband' : ∀ (j : Fin 3) (x y : Fin 3 → Fin M),
      (∀ i, 1 ≤ (x i).1 ∧ (x i).1 + 1 < M) →
      (∀ i, 1 ≤ (y i).1 ∧ (y i).1 + 1 < M) →
      (∀ i, i ≠ j → x i = y i) → x j < y j →
      (c' j = 1 → ofReal T K4 * R4' x < R4' y) ∧
      (c' j = -1 → ofReal T K4 * R4' y < R4' x) ∧
      (c' j = 0 → R4' x ≤ ofReal T K4 * R4' y ∧ R4' y ≤ ofReal T K4 * R4' x) := fun j x y hx hy hxy hlt => by
    have hb := hband (σ j) (fun i => x (σ.symm i)) (fun i => y (σ.symm i))
      (fun i => hx (σ.symm i)) (fun i => hy (σ.symm i))
      (fun i hi => hxy (σ.symm i) (fun h => hi (by rw [← h, Equiv.apply_symm_apply])))
      (by simpa using hlt)
    have hanc : (fun i => anchor (σ.symm i)) = anchor := rfl
    simpa [c', R4', E', hanc] using hb
  -- Core contradiction helper: given `y ≰ z`, `P_1 = (a1 → b1)` in `B1`, `P_2 = (a2 → b2)` in `B2`,
  -- `P_3 = (a3 → b3)` in `B3` with `P_1 + P_2 - P_3 ≤ E'(z) - E'(y)`, `B1, B2` aligned, `B3` separated from BOTH `P_1, P_2`,
  -- AND `R4(P_1)` vs `R4(P_2)` separated by factor `K4`, derive `False`!
  have hrefute_2a : ∀ (y z : Fin 3 → Fin M) (_hnot : ¬(y ≤ z))
      (B1 B2 B3 : Fin 3 → Fin m1 → Fin M)
      (hB1 : ∀ j, StrictMono (B1 j)) (hB2 : ∀ j, StrictMono (B2 j)) (hB3 : ∀ j, StrictMono (B3 j))
      (a1 b1 a2 b2 a3 b3 : Fin 3 → Fin m1) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3),
      (∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
        ((E' (fun j => B1 j (b1 j)) true).supportFn u - (E' (fun j => B1 j (a1 j)) true).supportFn u) +
        ((E' (fun j => B2 j (b2 j)) true).supportFn u - (E' (fun j => B2 j (a2 j)) true).supportFn u) -
        ((E' (fun j => B3 j (b3 j)) true).supportFn u - (E' (fun j => B3 j (a3 j)) true).supportFn u) ≤
        (E' z true).supportFn u - (E' y true).supportFn u) →
      let p1_0 := (E' (fun j => B1 j (b1 j)) true).supportFn (0, 1) - (E' (fun j => B1 j (a1 j)) true).supportFn (0, 1)
      let p1_4 := (E' (fun j => B1 j (b1 j)) true).supportFn (0, -1) - (E' (fun j => B1 j (a1 j)) true).supportFn (0, -1)
      let p2_0 := (E' (fun j => B2 j (b2 j)) true).supportFn (0, 1) - (E' (fun j => B2 j (a2 j)) true).supportFn (0, 1)
      let p2_4 := (E' (fun j => B2 j (b2 j)) true).supportFn (0, -1) - (E' (fun j => B2 j (a2 j)) true).supportFn (0, -1)
      0 < p1_0 → 0 < p1_4 → 0 < p2_0 → 0 < p2_4 →
      A0Box hm1_pos E' B1 ≤ 3 * p1_0 → a4Box hm1_pos E' B1 ≤ 3 * p1_4 →
      A0Box hm1_pos E' B2 ≤ 3 * p2_0 → a4Box hm1_pos E' B2 ≤ 3 * p2_4 →
      10 ^ 11 * (1 + ofReal T C0) ^ 2 * A0Box hm1_pos E' B3 ≤ min p1_0 p2_0 →
      10 ^ 11 * (1 + ofReal T C0) ^ 2 * a4Box hm1_pos E' B3 ≤ min p1_4 p2_4 →
      ((1 / 2 : T.carrier) * ofReal T K4 * (p1_0 / p1_4) ≤ p2_0 / p2_4 ∨
       (1 / 2 : T.carrier) * ofReal T K4 * (p2_0 / p2_4) ≤ p1_0 / p1_4) →
      False := by
    intro y z hnot B1 B2 B3 hB1 hB2 hB3 a1 b1 a2 b2 a3 b3 h1 h2 h3 hdom
    dsimp only
    intro hp10 hp14 hp20 hp24 hA0_1 ha4_1 hA0_2 ha4_2 hA0_3 ha4_3 hsep_rat
    -- Extract witness `u = uStereoU T w` of `E'(y, A) ⊈ E'(z, B)`!
    have hnsub : ¬((E' y false).toSet ⊆ (E' z true).toSet) := fun hs => hnot ((hord' y z false true).mpr hs).1
    rw [subset_iff_supportTheta_le] at hnsub; push Not at hnsub
    rcases hnsub with ⟨θ, hsep_θ⟩
    set u := (cosU T θ, sinU T θ)
    have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := cosU_sq_add_sinU_sq T θ
    have hsep : (E' z true).supportFn u < (E' y false).supportFn u := hsep_θ
    have hsep_B : (E' z true).supportFn u < (E' y true).supportFn u :=
      lt_of_lt_of_le hsep ((subset_iff_supportFn_le T _ _).mp ((hord' y y false true).mp ⟨le_rfl, Or.inl rfl⟩) u)
    obtain ⟨hne, hw_inf⟩ := hwit _ _ u hu hsep
    set w := u.1 / (1 + u.2)
    have hu_eq : uStereoU T w = u := (uStereoU_eq_of_ne_south hu hne).2
    set P1_w := (E' (fun j => B1 j (b1 j)) true).supportFn (uStereoU T w) - (E' (fun j => B1 j (a1 j)) true).supportFn (uStereoU T w)
    set P2_w := (E' (fun j => B2 j (b2 j)) true).supportFn (uStereoU T w) - (E' (fun j => B2 j (a2 j)) true).supportFn (uStereoU T w)
    set P3_w := (E' (fun j => B3 j (b3 j)) true).supportFn (uStereoU T w) - (E' (fun j => B3 j (a3 j)) true).supportFn (uStereoU T w)
    have hP1_nn : 0 ≤ P1_w := sub_nonneg.mpr ((subset_iff_supportFn_le T _ _).mp (hmono' _ _ fun j => (hB1 j).monotone (h1 j)) _)
    have hP2_nn : 0 ≤ P2_w := sub_nonneg.mpr ((subset_iff_supportFn_le T _ _).mp (hmono' _ _ fun j => (hB2 j).monotone (h2 j)) _)
    have hdom_w : P1_w + P2_w - P3_w < 0 := by
      have h := hdom u hu; rw [← hu_eq] at h hsep_B; linarith only [h, hsep_B]
    have hP3_up := balanced_edge_upper hm1_pos hB3 hmono' (fun _ => hdisk _) hsB0 hsB_inf (fun _ => hnd _) (hbal' B3 hB3) h3 hw_inf
    -- Helper: given `(B_hi, B_lo)` with `R(hi) ≥ (1/2) K4 * R(lo)`, split `w^4` at `10^11 (1+C0)² R(lo)`!
    have hsplit : ∀ (B_hi B_lo : Fin 3 → Fin m1 → Fin M)
        (hBhi : ∀ j, StrictMono (B_hi j)) (hBlo : ∀ j, StrictMono (B_lo j))
        (ahi bhi alo blo : Fin 3 → Fin m1) (hhi : ahi ≤ bhi) (hlo : alo ≤ blo),
        let Phi_0 := (E' (fun j => B_hi j (bhi j)) true).supportFn (0, 1) - (E' (fun j => B_hi j (ahi j)) true).supportFn (0, 1)
        let Phi_4 := (E' (fun j => B_hi j (bhi j)) true).supportFn (0, -1) - (E' (fun j => B_hi j (ahi j)) true).supportFn (0, -1)
        let Plo_0 := (E' (fun j => B_lo j (blo j)) true).supportFn (0, 1) - (E' (fun j => B_lo j (alo j)) true).supportFn (0, 1)
        let Plo_4 := (E' (fun j => B_lo j (blo j)) true).supportFn (0, -1) - (E' (fun j => B_lo j (alo j)) true).supportFn (0, -1)
        let Phi_w := (E' (fun j => B_hi j (bhi j)) true).supportFn (uStereoU T w) - (E' (fun j => B_hi j (ahi j)) true).supportFn (uStereoU T w)
        let Plo_w := (E' (fun j => B_lo j (blo j)) true).supportFn (uStereoU T w) - (E' (fun j => B_lo j (alo j)) true).supportFn (uStereoU T w)
        0 < Phi_0 → 0 < Phi_4 → 0 < Plo_0 → 0 < Plo_4 →
        A0Box hm1_pos E' B_hi ≤ 3 * Phi_0 → a4Box hm1_pos E' B_hi ≤ 3 * Phi_4 →
        A0Box hm1_pos E' B_lo ≤ 3 * Plo_0 → a4Box hm1_pos E' B_lo ≤ 3 * Plo_4 →
        10 ^ 11 * (1 + ofReal T C0) ^ 2 * A0Box hm1_pos E' B3 ≤ min Phi_0 Plo_0 →
        10 ^ 11 * (1 + ofReal T C0) ^ 2 * a4Box hm1_pos E' B3 ≤ min Phi_4 Plo_4 →
        (1 / 2 : T.carrier) * ofReal T K4 * (Plo_0 / Plo_4) ≤ Phi_0 / Phi_4 →
        Phi_w + Plo_w - P3_w < 0 → 0 ≤ Phi_w → 0 ≤ Plo_w → False := by
      intro B_hi B_lo hBhi hBlo ahi bhi alo blo hhi hlo
      dsimp only
      intro hhi0 hhi4 hlo0 hlo4 hAhi hahi hAlo halo hA3 ha43 hrat hneg hPhi_nn hPlo_nn
      set Phi_0 := (E' (fun j => B_hi j (bhi j)) true).supportFn (0, 1) - (E' (fun j => B_hi j (ahi j)) true).supportFn (0, 1)
      set Phi_4 := (E' (fun j => B_hi j (bhi j)) true).supportFn (0, -1) - (E' (fun j => B_hi j (ahi j)) true).supportFn (0, -1)
      set Plo_0 := (E' (fun j => B_lo j (blo j)) true).supportFn (0, 1) - (E' (fun j => B_lo j (alo j)) true).supportFn (0, 1)
      set Plo_4 := (E' (fun j => B_lo j (blo j)) true).supportFn (0, -1) - (E' (fun j => B_lo j (alo j)) true).supportFn (0, -1)
      set R_lo := Plo_0 / Plo_4
      have hRlo_pos : 0 < R_lo := div_pos hlo0 hlo4
      rcases le_total (w ^ 4) (10 ^ 11 * (1 + ofReal T C0) ^ 2 * R_lo) with hw_sm | hw_big
      · -- Zone A (`w⁴ ≤ 10^11 (1+C0)² R_lo`): North Zone on `B_hi`!
        have hhi4_w4 : 10 ^ 11 * (1 + ofReal T C0) ^ 2 * (Phi_4 * w ^ 4) ≤ Phi_0 := by
          have h1 : 10 ^ 22 * (1 + ofReal T C0) ^ 4 * R_lo ≤ Phi_0 / Phi_4 := by
            have hK2 : 10 ^ 22 * (1 + ofReal T C0) ^ 4 ≤ (1 / 2 : T.carrier) * ofReal T K4 := by
              nlinarith only [hK4_T, sq_nonneg ((1 + ofReal T C0) ^ 2)]
            exact le_trans (mul_le_mul_of_nonneg_right hK2 hRlo_pos.le) hrat
          rw [le_div_iff₀ hhi4] at h1
          have h2 := mul_le_mul_of_nonneg_left hw_sm hhi4.le
          have h3 : 10 ^ 11 * (1 + ofReal T C0) ^ 2 * (Phi_4 * w ^ 4) ≤ 10 ^ 22 * (1 + ofReal T C0) ^ 4 * R_lo * Phi_4 := by
            have hstep := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : T.carrier) ≤ 10 ^ 11 * (1 + ofReal T C0) ^ 2)
            linarith only [hstep, show 10 ^ 11 * (1 + ofReal T C0) ^ 2 * (Phi_4 * (10 ^ 11 * (1 + ofReal T C0) ^ 2 * R_lo)) =
              10 ^ 22 * (1 + ofReal T C0) ^ 4 * R_lo * Phi_4 by ring]
          exact le_trans h3 h1
        have ha4_hi_w4 : 10 ^ 10 * (1 + ofReal T C0) ^ 2 * (a4Box hm1_pos E' B_hi * w ^ 4) ≤ Phi_0 := by
          have h1 := mul_le_mul_of_nonneg_right hahi (show 0 ≤ w ^ 4 by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : T.carrier) ≤ 10 ^ 10 * (1 + ofReal T C0) ^ 2)
          have hnn : 0 ≤ (1 + ofReal T C0) ^ 2 * (Phi_4 * w ^ 4) := mul_nonneg (sq_nonneg _) (mul_nonneg hhi4.le (by positivity))
          linarith only [h2, hhi4_w4, hnn,
            show 10 ^ 10 * (1 + ofReal T C0) ^ 2 * (3 * Phi_4 * w ^ 4) =
              3 * 10 ^ 10 * ((1 + ofReal T C0) ^ 2 * (Phi_4 * w ^ 4)) by ring,
            show 10 ^ 11 * (1 + ofReal T C0) ^ 2 * (Phi_4 * w ^ 4) =
              10 ^ 11 * ((1 + ofReal T C0) ^ 2 * (Phi_4 * w ^ 4)) by ring]
        have hPhi_ge := (balanced_edge_lower_zones hm1_pos hBhi hmono' (fun _ => hdisk _) hsB0 hsB_inf (fun _ => hnd _)
          (hbal' B_hi hBhi) hhi hw_inf).1 hAhi ha4_hi_w4
        have hP3_le : P3_w ≤ (1 / 100 : T.carrier) * Phi_0 := by
          have h1pC2 : 1 + ofReal T C0 ≤ (1 + ofReal T C0) ^ 2 := by nlinarith only [h1pC_ge1]
          have hA3_hi : 10 ^ 11 * (1 + ofReal T C0) * A0Box hm1_pos E' B3 ≤ Phi_0 := by
            have h1 := le_trans hA3 (min_le_left _ _)
            have hm := mul_le_mul_of_nonneg_right h1pC2 (A0Box_nonneg hm1_pos hmono' B3 hB3)
            linarith only [h1, hm,
              show 10 ^ 11 * (1 + ofReal T C0) ^ 2 * A0Box hm1_pos E' B3 =
                10 ^ 11 * ((1 + ofReal T C0) ^ 2 * A0Box hm1_pos E' B3) by ring,
              show 10 ^ 11 * (1 + ofReal T C0) * A0Box hm1_pos E' B3 =
                10 ^ 11 * ((1 + ofReal T C0) * A0Box hm1_pos E' B3) by ring]
          have ha43_hi : 10 ^ 11 * (1 + ofReal T C0) * (a4Box hm1_pos E' B3 * w ^ 4) ≤ Phi_0 := by
            have h1 := le_trans ha43 (min_le_left _ _)
            have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ w ^ 4 by positivity)
            have h3 : Phi_4 * w ^ 4 ≤ Phi_0 := by
              have hge1 : (1 : T.carrier) ≤ 10 ^ 11 * (1 + ofReal T C0) ^ 2 := by nlinarith only [h1pC_ge1]
              nlinarith only [hhi4_w4, hge1, mul_nonneg hhi4.le (show 0 ≤ w ^ 4 by positivity)]
            have hm := mul_le_mul_of_nonneg_right h1pC2 (mul_nonneg (a4Box_nonneg hm1_pos hmono' B3 hB3) (show 0 ≤ w ^ 4 by positivity))
            linarith only [h2, h3, hm,
              show 10 ^ 11 * (1 + ofReal T C0) ^ 2 * a4Box hm1_pos E' B3 * w ^ 4 =
                10 ^ 11 * ((1 + ofReal T C0) ^ 2 * (a4Box hm1_pos E' B3 * w ^ 4)) by ring,
              show 10 ^ 11 * (1 + ofReal T C0) * (a4Box hm1_pos E' B3 * w ^ 4) =
                10 ^ 11 * ((1 + ofReal T C0) * (a4Box hm1_pos E' B3 * w ^ 4)) by ring]
          linarith only [hP3_up, hA3_hi, ha43_hi, hhi0,
            show 40 * (1 + ofReal T C0) * (A0Box hm1_pos E' B3 + a4Box hm1_pos E' B3 * w ^ 4) =
              (40 / 10 ^ 11 : T.carrier) * (10 ^ 11 * (1 + ofReal T C0) * A0Box hm1_pos E' B3) +
              (40 / 10 ^ 11 : T.carrier) * (10 ^ 11 * (1 + ofReal T C0) * (a4Box hm1_pos E' B3 * w ^ 4)) by ring]
        linarith only [hneg, hPhi_ge, hPlo_nn, hP3_le, hhi0]
      · -- Zone B (`w⁴ ≥ 10^11 (1+C0)² R_lo`): South Zone on `B_lo`!
        have hlo0_sm : 10 ^ 11 * (1 + ofReal T C0) ^ 2 * Plo_0 ≤ Plo_4 * w ^ 4 := by
          have h1 := mul_le_mul_of_nonneg_left hw_big hlo4.le
          have hsimp : Plo_4 * (10 ^ 11 * (1 + ofReal T C0) ^ 2 * R_lo) = 10 ^ 11 * (1 + ofReal T C0) ^ 2 * Plo_0 := by
            dsimp only [R_lo]; field_simp [hlo4.ne']
          linarith only [h1, hsimp]
        have hA0_lo_sm : 10 ^ 10 * (1 + ofReal T C0) ^ 2 * A0Box hm1_pos E' B_lo ≤ Plo_4 * w ^ 4 := by
          have h1 := mul_le_mul_of_nonneg_left hAlo (by positivity : (0 : T.carrier) ≤ 10 ^ 10 * (1 + ofReal T C0) ^ 2)
          have hnn : 0 ≤ (1 + ofReal T C0) ^ 2 * Plo_0 := mul_nonneg (sq_nonneg _) hlo0.le
          linarith only [h1, hlo0_sm, hnn,
            show 10 ^ 10 * (1 + ofReal T C0) ^ 2 * (10 * Plo_0) = 10 ^ 11 * ((1 + ofReal T C0) ^ 2 * Plo_0) by ring,
            show 10 ^ 11 * (1 + ofReal T C0) ^ 2 * Plo_0 = 10 ^ 11 * ((1 + ofReal T C0) ^ 2 * Plo_0) by ring]
        have hPlo_ge := (balanced_edge_lower_zones hm1_pos hBlo hmono' (fun _ => hdisk _) hsB0 hsB_inf (fun _ => hnd _)
          (hbal' B_lo hBlo) hlo hw_inf).2 halo hA0_lo_sm
        have hPlo4w4_pos : 0 < Plo_4 * w ^ 4 := by
          have : 0 < 10 ^ 11 * (1 + ofReal T C0) ^ 2 * Plo_0 := mul_pos (by positivity) hlo0
          linarith only [hlo0_sm, this]
        have hP3_le : P3_w ≤ (1 / 100 : T.carrier) * (Plo_4 * w ^ 4) := by
          have h1pC2 : 1 + ofReal T C0 ≤ (1 + ofReal T C0) ^ 2 := by nlinarith only [h1pC_ge1]
          have ha43_lo : 10 ^ 11 * (1 + ofReal T C0) * (a4Box hm1_pos E' B3 * w ^ 4) ≤ Plo_4 * w ^ 4 := by
            have h1 := le_trans ha43 (min_le_right _ _)
            have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ w ^ 4 by positivity)
            have hm := mul_le_mul_of_nonneg_right h1pC2 (mul_nonneg (a4Box_nonneg hm1_pos hmono' B3 hB3) (show 0 ≤ w ^ 4 by positivity))
            linarith only [h2, hm,
              show 10 ^ 11 * (1 + ofReal T C0) ^ 2 * a4Box hm1_pos E' B3 * w ^ 4 =
                10 ^ 11 * ((1 + ofReal T C0) ^ 2 * (a4Box hm1_pos E' B3 * w ^ 4)) by ring,
              show 10 ^ 11 * (1 + ofReal T C0) * (a4Box hm1_pos E' B3 * w ^ 4) =
                10 ^ 11 * ((1 + ofReal T C0) * (a4Box hm1_pos E' B3 * w ^ 4)) by ring]
          have hA3_lo : 10 ^ 11 * (1 + ofReal T C0) * A0Box hm1_pos E' B3 ≤ Plo_4 * w ^ 4 := by
            have h1 := le_trans hA3 (min_le_right _ _)
            have h2 : Plo_0 ≤ Plo_4 * w ^ 4 := by
              have hge1 : (1 : T.carrier) ≤ 10 ^ 11 * (1 + ofReal T C0) ^ 2 := by nlinarith only [h1pC_ge1]
              nlinarith only [hlo0_sm, hge1, hlo0]
            have hm := mul_le_mul_of_nonneg_right h1pC2 (A0Box_nonneg hm1_pos hmono' B3 hB3)
            linarith only [h1, h2, hm,
              show 10 ^ 11 * (1 + ofReal T C0) ^ 2 * A0Box hm1_pos E' B3 =
                10 ^ 11 * ((1 + ofReal T C0) ^ 2 * A0Box hm1_pos E' B3) by ring,
              show 10 ^ 11 * (1 + ofReal T C0) * A0Box hm1_pos E' B3 =
                10 ^ 11 * ((1 + ofReal T C0) * A0Box hm1_pos E' B3) by ring]
          linarith only [hP3_up, hA3_lo, ha43_lo, hPlo4w4_pos,
            show 40 * (1 + ofReal T C0) * (A0Box hm1_pos E' B3 + a4Box hm1_pos E' B3 * w ^ 4) =
              (40 / 10 ^ 11 : T.carrier) * (10 ^ 11 * (1 + ofReal T C0) * A0Box hm1_pos E' B3) +
              (40 / 10 ^ 11 : T.carrier) * (10 ^ 11 * (1 + ofReal T C0) * (a4Box hm1_pos E' B3 * w ^ 4)) by ring]
        linarith only [hneg, hPhi_nn, hPlo_ge, hP3_le, hPlo4w4_pos]
    rcases hsep_rat with hrat | hrat
    · exact hsplit B2 B1 hB2 hB1 a2 b2 a1 b1 h2 h1 hp20 hp24 hp10 hp14 hA0_2 ha4_2 hA0_1 ha4_1
        (by rw [min_comm]; exact hA0_3) (by rw [min_comm]; exact ha4_3) hrat (by linarith only [hdom_w]) hP2_nn hP1_nn
    · exact hsplit B1 B2 hB1 hB2 a1 b1 a2 b2 h1 h2 hp10 hp14 hp20 hp24 hA0_1 ha4_1 hA0_2 ha4_2
        hA0_3 ha4_3 hrat hdom_w hP1_nn hP2_nn
  -- Helper: under `isGrow` (both `h_0` and `h_4`), any edge `a ≤ b` with `a 0 < b 0` and top corner `b` (growing)
  -- or bottom corner `a` (shrinking) has `(h_0(b) - h_0(a)) / (h_4(b) - h_4(a)) ∈ [(10/11), (11/10)] * R4'(dom_corner)`!
  have hR4_edge_equiv : ∀ (x y : Fin 3 → Fin M), x ≤ y → (x 0).1 < (y 0).1 →
      (if isGrow then 1 ≤ (x 0).1 ∧ (y 0).1 + 1 < M else 1 ≤ (x 0).1 ∧ (y 0).1 + 1 < M) →
      let p0 := (E' y true).supportFn (0, 1) - (E' x true).supportFn (0, 1)
      let p4 := (E' y true).supportFn (0, -1) - (E' x true).supportFn (0, -1)
      let dom := if isGrow then y else x
      0 < p0 ∧ 0 < p4 ∧
      (10 / 11 : T.carrier) * R4' dom ≤ p0 / p4 ∧ p0 / p4 ≤ (11 / 10 : T.carrier) * R4' dom := by
    intro x y hxy hlt hmgn
    cases hG : isGrow <;> simp only [hG, Bool.false_eq_true, ↓reduceIte] at hmgn ⊢
    · -- Shrinking (`dom = x`, `anchor = M - 1`, `x ≤ anchor`, `x 0 < M - 1`)
      -- Every step in that telescope is at slice `x 0 + 1` (which HAS `x 0 + 1 + 1 < M` since `y 0 + 1 < M` and `x 0 < y 0`!!)!
      have hx1 : (x 0).1 + 1 < M := by omega
      have hx2 : (x 0).1 + 1 + 1 < M := by omega
      have hspan_anc : ∀ (h : (Fin 3 → Fin M) → T.carrier),
          IsLexFactor T M h 0 1 Ch false → (∀ u v, u ≤ v → h u ≤ h v) →
          0 < h y - h x ∧ h y - h x ≤ h anchor - h x ∧ h anchor - h x ≤ (11 / 10 : T.carrier) * (h y - h x) := fun h hl hm => by
        have hpos : 0 < h y - h x := by have := hl.hlex_top x y hlt; rw [one_mul, one_mul] at this; linarith
        have hle1 : h y - h x ≤ h anchor - h x := by
          have : y ≤ anchor := fun j => by dsimp only [anchor]; simp only [hG, Bool.false_eq_true, ↓reduceIte, Fin.le_def]; omega
          linarith [hm y anchor this]
        have hx_upd : Function.update x 0 ⟨(x 0).1, (x 0).2⟩ = x := by ext j; by_cases hj : j = 0 <;> simp [hj]
        have hstep_le : h (Function.update x 0 ⟨(x 0).1 + 1, hx1⟩) - h x ≤ h y - h x := by
          have : Function.update x 0 ⟨(x 0).1 + 1, hx1⟩ ≤ y := fun j => by
            by_cases hj : j = 0; · subst hj; simp only [Function.update_self, Fin.le_def]; omega
            · simp only [Function.update_of_ne hj]; exact hxy j
          linarith [hm _ _ this]
        have hstep_pos : 0 < h (Function.update x 0 ⟨(x 0).1 + 1, hx1⟩) - h x := by
          simpa [hx_upd, one_mul] using hl.hstep_pos x ⟨(x 0).1, (x 0).2⟩ hx1
        set x1 := Function.update x 0 ⟨(x 0).1 + 1, hx1⟩
        set a1 := Function.update anchor 0 ⟨(x 0).1 + 1, hx1⟩
        have hsw := (hl.slice_diff_lt_step (x := a1) (y := x1) (by simp [a1, x1])).1 (by simp [x1]; omega)
        rw [one_mul, one_mul] at hsw
        have hx1_upd : Function.update x1 0 ⟨(x 0).1 + 1, hx1⟩ = x1 := by ext j; by_cases hj : j = 0 <;> simp [x1, hj]
        have hx1_upd2 : Function.update x1 0 ⟨(x1 0).1 + 1, by simp [x1]; omega⟩ = Function.update x1 0 ⟨(x 0).1 + 1 + 1, hx2⟩ := by
          ext j; by_cases hj : j = 0 <;> simp [x1, hj]
        rw [hx1_upd2] at hsw
        have hpow_x := hl.step_pow_lt x x1 (t₁ := (x 0).1) (t₂ := (x 0).1 + 1) (by omega) hx1 hx2
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Nat.add_sub_cancel_left, pow_one, hx_upd, hx1_upd] at hpow_x
        have hsx1_pos : 0 < h (Function.update x1 0 ⟨(x 0).1 + 1 + 1, hx2⟩) - h x1 := by
          have := hl.hstep_pos x1 ⟨(x 0).1 + 1, hx1⟩ (by show (x 0).1 + 1 + 1 < M; omega)
          simpa [hx1_upd, one_mul] using this
        have hCh_ge1000 : (1000 : T.carrier) ≤ ofReal T Ch := by have := (ofReal_le_iff T).mpr hCh1000; rwa [map_ofNat] at this
        have h1000_x := le_trans (mul_le_mul_of_nonneg_right hCh_ge1000 hsx1_pos.le) hpow_x
        have htel := hl.telescope_le anchor (a := (x 0).1 + 1) (b := M - 1) (by omega) (by omega)
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at htel
        have hanc_upd : Function.update anchor 0 ⟨M - 1, by omega⟩ = anchor := by
          ext j; by_cases hj : j = 0 <;> simp [anchor, hG, hj]
        rw [hanc_upd] at htel
        have hpow_a := hl.step_pow_lt x anchor (t₁ := (x 0).1) (t₂ := (x 0).1 + 1) (by omega) hx1 hx2
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Nat.add_sub_cancel_left, pow_one, hx_upd] at hpow_a
        have hsa_pos : 0 < h (Function.update anchor 0 ⟨(x 0).1 + 1 + 1, hx2⟩) - h a1 := by
          have := hl.hstep_pos anchor ⟨(x 0).1 + 1, hx1⟩ (by show (x 0).1 + 1 + 1 < M; omega)
          simpa [a1, one_mul] using this
        have hfrac : ofReal T (Ch / (Ch - 1)) ≤ (1002 / 1000 : T.carrier) := by
          have hR : Ch / (Ch - 1) ≤ 1002 / 1000 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          have hT := (ofReal_le_iff T).mpr hR; have hRHS : ofReal T (1002 / 1000 : ℝ) = (1002 / 1000 : T.carrier) := by rw [map_div₀, map_ofNat, map_ofNat]
          rwa [hRHS] at hT
        have htel2 := le_trans htel.2 (mul_le_mul_of_nonneg_right hfrac hsa_pos.le)
        have h1000_a := le_trans (mul_le_mul_of_nonneg_right hCh_ge1000 hsa_pos.le) hpow_a
        exact ⟨hpos, hle1, by linarith only [htel2, h1000_a, hsw, h1000_x, hstep_le, hstep_pos]⟩
      obtain ⟨hp0, hle0, hhi0⟩ := hspan_anc (fun z => (E' z true).supportFn (0, 1)) (by simpa [hG] using hlex0') hmon0
      obtain ⟨hp4, hle4, hhi4⟩ := hspan_anc (fun z => (E' z true).supportFn (0, -1)) (by simpa [hG] using hlex4') hmon4
      have hanc4_pos : 0 < (E' anchor true).supportFn (0, -1) - (E' x true).supportFn (0, -1) := lt_of_lt_of_le hp4 hle4
      refine ⟨hp0, hp4, ?_, ?_⟩
      · dsimp only [R4']; simp only [hG, Bool.false_eq_true, ↓reduceIte]
        rw [mul_div_assoc', div_le_div_iff₀ hanc4_pos hp4]
        have h1 := mul_le_mul hhi0 hle4 hp4.le (by linarith only [hp0])
        linarith only [h1, hp0, hp4]
      · dsimp only [R4']; simp only [hG, Bool.false_eq_true, ↓reduceIte]
        rw [mul_div_assoc', div_le_div_iff₀ hp4 hanc4_pos]
        have h1 := mul_le_mul hle0 hhi4 hanc4_pos.le (by linarith only [hp0, hle0])
        linarith only [h1, hp0, hp4]
    · -- Growing (`dom = y`, `anchor = 0`, `anchor ≤ y`, `0 < x 0 < y 0`)
      have hspan_anc : ∀ (h : (Fin 3 → Fin M) → T.carrier),
          IsLexFactor T M h 0 1 Ch true → (∀ u v, u ≤ v → h u ≤ h v) →
          0 < h y - h x ∧ h y - h x ≤ h y - h anchor ∧ h y - h anchor ≤ (11 / 10 : T.carrier) * (h y - h x) := fun h hl hm => by
        have hpos : 0 < h y - h x := by have := hl.hlex_top x y hlt; rw [one_mul, one_mul] at this; linarith
        have hle1 : h y - h x ≤ h y - h anchor := by
          have : anchor ≤ x := fun j => by dsimp only [anchor]; simp only [hG, ↓reduceIte, Fin.le_def]; omega
          linarith [hm anchor x this]
        have hy_upd : Function.update y 0 ⟨(y 0).1, (y 0).2⟩ = y := by ext j; by_cases hj : j = 0 <;> simp [hj]
        have hym1_eq : (y 0).1 - 1 + 1 = (y 0).1 := by omega
        have hym2_eq : (y 0).1 - 2 + 1 = (y 0).1 - 1 := by omega
        have hstep_le : h y - h (Function.update y 0 ⟨(y 0).1 - 1, by omega⟩) ≤ h y - h x := by
          have : x ≤ Function.update y 0 ⟨(y 0).1 - 1, by omega⟩ := fun j => by
            by_cases hj : j = 0; · subst hj; simp only [Function.update_self, Fin.le_def]; omega
            · simp only [Function.update_of_ne hj]; exact hxy j
          linarith [hm _ _ this]
        have hstep_pos : 0 < h y - h (Function.update y 0 ⟨(y 0).1 - 1, by omega⟩) := by
          have := hl.hstep_pos y ⟨(y 0).1 - 1, by omega⟩ (by show (y 0).1 - 1 + 1 < M; omega)
          simpa [hym1_eq, hy_upd, one_mul] using this
        set ym1 := Function.update y 0 ⟨(y 0).1 - 1, by omega⟩
        set am1 := Function.update anchor 0 ⟨(y 0).1 - 1, by omega⟩
        have hsw := (hl.slice_diff_lt_step (x := ym1) (y := am1) (by simp [ym1, am1])).2 (by simp [ym1]; omega)
        rw [one_mul, one_mul] at hsw
        have hym1_upd2 : Function.update ym1 0 ⟨(ym1 0).1 - 1, by simp [ym1]; omega⟩ = Function.update y 0 ⟨(y 0).1 - 2, by omega⟩ := by
          ext j; by_cases hj : j = 0
          · subst hj; simp only [Function.update_self, ym1, Fin.ext_iff]; omega
          · simp [ym1, hj]
        rw [hym1_upd2] at hsw
        have hpow_y := hl.step_pow_lt y y (t₁ := (y 0).1 - 2) (t₂ := (y 0).1 - 1) (by omega) (by omega) (by omega)
        have hsub1 : (y 0).1 - 1 - ((y 0).1 - 2) = 1 := by omega
        simp only [↓reduceIte, one_mul, hym1_eq, hym2_eq, hy_upd, hsub1, pow_one] at hpow_y
        have hsy_pos : 0 < h ym1 - h (Function.update y 0 ⟨(y 0).1 - 2, by omega⟩) := by
          have := hl.hstep_pos y ⟨(y 0).1 - 2, by omega⟩ (by show (y 0).1 - 2 + 1 < M; omega)
          simpa [hym2_eq, ym1, one_mul] using this
        have hCh_ge1000 : (1000 : T.carrier) ≤ ofReal T Ch := by have := (ofReal_le_iff T).mpr hCh1000; rwa [map_ofNat] at this
        have h1000_y := le_trans (mul_le_mul_of_nonneg_right hCh_ge1000 hsy_pos.le) hpow_y
        have htel := hl.telescope_le anchor (a := 0) (b := (y 0).1 - 1) (by omega) (by omega)
        simp only [↓reduceIte, one_mul] at htel
        have hanc_upd : Function.update anchor 0 ⟨0, by omega⟩ = anchor := by ext j; by_cases hj : j = 0 <;> simp [anchor, hG, hj]
        have hsub2 : (y 0).1 - 1 - 1 = (y 0).1 - 2 := by omega
        simp only [hanc_upd, hsub2] at htel
        have hpow_a := hl.step_pow_lt anchor y (t₁ := (y 0).1 - 2) (t₂ := (y 0).1 - 1) (by omega) (by omega) (by omega)
        simp only [↓reduceIte, one_mul, hym1_eq, hym2_eq, hy_upd, hsub1, pow_one] at hpow_a
        have hsa_pos : 0 < h am1 - h (Function.update anchor 0 ⟨(y 0).1 - 2, by omega⟩) := by
          have := hl.hstep_pos anchor ⟨(y 0).1 - 2, by omega⟩ (by show (y 0).1 - 2 + 1 < M; omega)
          simpa [hym2_eq, am1, one_mul] using this
        have hfrac : ofReal T (Ch / (Ch - 1)) ≤ (1002 / 1000 : T.carrier) := by
          have hR : Ch / (Ch - 1) ≤ 1002 / 1000 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          have hT := (ofReal_le_iff T).mpr hR; have hRHS : ofReal T (1002 / 1000 : ℝ) = (1002 / 1000 : T.carrier) := by rw [map_div₀, map_ofNat, map_ofNat]
          rwa [hRHS] at hT
        have htel2 := le_trans htel.2 (mul_le_mul_of_nonneg_right hfrac hsa_pos.le)
        have h1000_a := le_trans (mul_le_mul_of_nonneg_right hCh_ge1000 hsa_pos.le) hpow_a
        exact ⟨hpos, hle1, by linarith only [htel2, h1000_a, hsw, h1000_y, hstep_le, hstep_pos]⟩
      obtain ⟨hp0, hle0, hhi0⟩ := hspan_anc (fun z => (E' z true).supportFn (0, 1)) (by simpa [hG] using hlex0') hmon0
      obtain ⟨hp4, hle4, hhi4⟩ := hspan_anc (fun z => (E' z true).supportFn (0, -1)) (by simpa [hG] using hlex4') hmon4
      have hanc4_pos : 0 < (E' y true).supportFn (0, -1) - (E' anchor true).supportFn (0, -1) := lt_of_lt_of_le hp4 hle4
      refine ⟨hp0, hp4, ?_, ?_⟩
      · dsimp only [R4']; simp only [hG, ↓reduceIte]
        rw [mul_div_assoc', div_le_div_iff₀ hanc4_pos hp4]
        have h1 := mul_le_mul hhi0 hle4 hp4.le (by linarith only [hp0])
        linarith only [h1, hp0, hp4]
      · dsimp only [R4']; simp only [hG, ↓reduceIte]
        rw [mul_div_assoc', div_le_div_iff₀ hp4 hanc4_pos]
        have h1 := mul_le_mul hle0 hhi4 hanc4_pos.le (by linarith only [hp0, hle0])
        linarith only [h1, hp0, hp4]
  -- Helper: separated `B3` bound (`d = 1` step suffices since `C_h ≥ 10^12 (1 + C0)²`)!
  have hB3_sep : ∀ (B3 : Fin 3 → Fin m1 → Fin M) (hB3 : ∀ j, StrictMono (B3 j))
      (x y : Fin 3 → Fin M), x ≤ y → (x 0).1 < (y 0).1 →
      (if isGrow then 0 < (B3 0 ⟨0, by omega⟩).1 else (B3 0 ⟨m1 - 1, by omega⟩).1 + 1 < M) →
      (if isGrow then (B3 0 ⟨m1 - 1, by omega⟩).1 + 1 ≤ (y 0).1 else (x 0).1 + 1 ≤ (B3 0 ⟨0, by omega⟩).1) →
      10 ^ 11 * (1 + ofReal T C0) ^ 2 * A0Box hm1_pos E' B3 ≤ (E' y true).supportFn (0, 1) - (E' x true).supportFn (0, 1) ∧
      10 ^ 11 * (1 + ofReal T C0) ^ 2 * a4Box hm1_pos E' B3 ≤ (E' y true).supportFn (0, -1) - (E' x true).supportFn (0, -1) := by
    intro B3 hB3 x y hxy hlt hmgn hsep
    have hCh_ge : 10 ^ 11 * (1 + ofReal T C0) ^ 2 * (63 / 10 : T.carrier) ≤ ofReal T Ch := by
      have : (1 : T.carrier) ≤ (1 + ofReal T C0) ^ 2 := by nlinarith only [hC0_nn]
      nlinarith only [hCh_T, this]
    have hsp := box_A0_a4_le_of_span hm1_pos hB3 hmono' (fun _ => hdisk _) hsB0 hsB_inf (fun _ => hnd _)
    have hc0 := (lex_monotone_box_span_compare hCh1000 hlex0' hmon0 x y
      (fun j => B3 j ⟨0, by omega⟩) (fun j => B3 j ⟨m1 - 1, by omega⟩) hxy hlt (fun j => (hB3 j).monotone (by simp [Fin.le_def])) hmgn).2.2 1 le_rfl hsep
    have hc4 := (lex_monotone_box_span_compare hCh1000 hlex4' hmon4 x y
      (fun j => B3 j ⟨0, by omega⟩) (fun j => B3 j ⟨m1 - 1, by omega⟩) hxy hlt (fun j => (hB3 j).monotone (by simp [Fin.le_def])) hmgn).2.2 1 le_rfl hsep
    rw [pow_one] at hc0 hc4
    have hs0_nn : 0 ≤ (E' (fun j => B3 j ⟨m1 - 1, by omega⟩) true).supportFn (0, 1) - (E' (fun j => B3 j ⟨0, by omega⟩) true).supportFn (0, 1) :=
      sub_nonneg.mpr (hmon0 _ _ fun j => (hB3 j).monotone (by simp [Fin.le_def]))
    have hs4_nn : 0 ≤ (E' (fun j => B3 j ⟨m1 - 1, by omega⟩) true).supportFn (0, -1) - (E' (fun j => B3 j ⟨0, by omega⟩) true).supportFn (0, -1) :=
      sub_nonneg.mpr (hmon4 _ _ fun j => (hB3 j).monotone (by simp [Fin.le_def]))
    constructor
    · have h1 := mul_le_mul_of_nonneg_right hCh_ge hs0_nn
      have h2 := mul_le_mul_of_nonneg_left hsp.1 (by positivity : (0 : T.carrier) ≤ 10 ^ 11 * (1 + ofReal T C0) ^ 2)
      linarith only [h1, h2, hc0]
    · have h1 := mul_le_mul_of_nonneg_right hCh_ge hs4_nn
      have h2 := mul_le_mul_of_nonneg_left hsp.2 (by positivity : (0 : T.carrier) ≤ 10 ^ 11 * (1 + ofReal T C0) ^ 2)
      linarith only [h1, h2, hc4]
  -- Helper: aligned `B1` / `B2` box bound!
  have hB_al : ∀ (B : Fin 3 → Fin m1 → Fin M) (hB : ∀ j, StrictMono (B j))
      (a b : Fin 3 → Fin m1), a ≤ b → (B 0 (a 0)).1 < (B 0 (b 0)).1 →
      (if isGrow then 0 < (B 0 ⟨0, by omega⟩).1 else (B 0 ⟨m1 - 1, by omega⟩).1 + 1 < M) →
      (if isGrow then (fun j => B j ⟨m1 - 1, by omega⟩) ≤ (fun j => B j (b j))
       else (fun j => B j (a j)) ≤ (fun j => B j ⟨0, by omega⟩)) →
      A0Box hm1_pos E' B ≤ 3 * ((E' (fun j => B j (b j)) true).supportFn (0, 1) - (E' (fun j => B j (a j)) true).supportFn (0, 1)) ∧
      a4Box hm1_pos E' B ≤ 3 * ((E' (fun j => B j (b j)) true).supportFn (0, -1) - (E' (fun j => B j (a j)) true).supportFn (0, -1)) := by
    intro B hB a b hab hlt hmgn hal
    have hsp := box_A0_a4_le_of_span hm1_pos hB hmono' (fun _ => hdisk _) hsB0 hsB_inf (fun _ => hnd _)
    have hc0 := lex_monotone_box_span_compare hCh1000 hlex0' hmon0 (fun j => B j (a j)) (fun j => B j (b j))
      (fun j => B j ⟨0, by omega⟩) (fun j => B j ⟨m1 - 1, by omega⟩)
      (fun j => (hB j).monotone (hab j)) hlt (fun j => (hB j).monotone (by simp [Fin.le_def])) hmgn
    have hc4 := lex_monotone_box_span_compare hCh1000 hlex4' hmon4 (fun j => B j (a j)) (fun j => B j (b j))
      (fun j => B j ⟨0, by omega⟩) (fun j => B j ⟨m1 - 1, by omega⟩)
      (fun j => (hB j).monotone (hab j)) hlt (fun j => (hB j).monotone (by simp [Fin.le_def])) hmgn
    exact ⟨by nlinarith only [hsp.1, hc0.2.1 hal, hc0.1], by nlinarith only [hsp.2, hc4.2.1 hal, hc4.1]⟩
  -- Split into Shrinking vs Growing (Appendix C exact boxes)!
  cases hG : isGrow
  · -- **Shrinking** (`isGrow = false`, anchor = `M - 1` > `2*m1 + 2`):
    -- `u_join = (2*m1 + 2, m1 + 3, m1 + 3)`, `z_rev = (2*m1 + 2, m1 + 3, m1 + 2)`, `u_rev = (m1 + 1, m1 + 3, m1 + 3)`
    -- If `c' 0 ≠ 0`: `y_rev = (1, m1 + 3, m1 + 3)` (step along axis 0: `y_rev → u_rev`)
    -- If `c' 0 = 0`: `y_rev = (1, 1, m1 + 3)` (2 steps along axis 1: `(1, 1, m1+3) → (1, 5, m1+3) → (1, m1+3, m1+3)`, 1 step along axis 0 to `u_rev`)!
    let B1 : Fin 3 → Fin m1 → Fin M := fun j i =>
      match j with
      | ⟨0, _⟩ => if i.1 = 0 then ⟨1, by omega⟩ else ⟨2 + i.1, by omega⟩
      | ⟨1, _⟩ => if c' 0 ≠ 0 then ⟨m1 + 3 + i.1, by omega⟩ else if i.1 = 0 then ⟨1, by omega⟩ else ⟨4 + i.1, by omega⟩
      | ⟨2, _⟩ => ⟨m1 + 3 + i.1, by omega⟩
    let B2 : Fin 3 → Fin m1 → Fin M := fun j i =>
      match j with
      | ⟨0, _⟩ => if i.1 = 0 then ⟨m1 + 1, by omega⟩ else ⟨m1 + 3 + i.1, by omega⟩
      | ⟨1, _⟩ => ⟨m1 + 3 + i.1, by omega⟩
      | ⟨2, _⟩ => ⟨m1 + 3 + i.1, by omega⟩
    let B3 : Fin 3 → Fin m1 → Fin M := fun j i =>
      match j with
      | ⟨0, _⟩ => ⟨m1 + 3 + i.1, by omega⟩
      | ⟨1, _⟩ => ⟨m1 + 3 + i.1, by omega⟩
      | ⟨2, _⟩ => ⟨m1 + 2 + i.1, by omega⟩
    have hB1 : ∀ j, StrictMono (B1 j) := fun j a b h => by
      fin_cases j
      · dsimp only [B1]; split_ifs <;> (simp only [Fin.lt_def] at h ⊢; omega)
      · dsimp only [B1]; split_ifs <;> (simp only [Fin.lt_def] at h ⊢; omega)
      · simp only [B1, Fin.lt_def] at h ⊢; omega
    have hB2 : ∀ j, StrictMono (B2 j) := fun j a b h => by
      fin_cases j
      · dsimp only [B2]; split_ifs <;> (simp only [Fin.lt_def] at h ⊢; omega)
      · simp only [B2, Fin.lt_def] at h ⊢; omega
      · simp only [B2, Fin.lt_def] at h ⊢; omega
    have hB3 : ∀ j, StrictMono (B3 j) := fun j a b h => by fin_cases j <;> (simp only [B3, Fin.lt_def] at h ⊢; omega)
    let a1 : Fin 3 → Fin m1 := fun _ => ⟨0, by omega⟩
    let b1 : Fin 3 → Fin m1 := ![⟨m1 - 1, by omega⟩, if c' 0 ≠ 0 then ⟨0, by omega⟩ else ⟨m1 - 1, by omega⟩, ⟨0, by omega⟩]
    let a2 : Fin 3 → Fin m1 := fun _ => ⟨0, by omega⟩
    let b2 : Fin 3 → Fin m1 := ![⟨m1 - 1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
    let a3 : Fin 3 → Fin m1 := ![⟨m1 - 1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
    let b3 : Fin 3 → Fin m1 := ![⟨m1 - 1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩]
    have h1 : a1 ≤ b1 := fun j => by fin_cases j <;> (simp [a1, b1, Fin.le_def]; try split_ifs <;> omega)
    have h2 : a2 ≤ b2 := fun j => by fin_cases j <;> simp [a2, b2, Fin.le_def]
    have h3 : a3 ≤ b3 := fun j => by fin_cases j <;> simp [a3, b3, Fin.le_def]
    set y_rev := fun j => B1 j (a1 j)
    set z_rev := fun j => B3 j (a3 j)
    have hnot : ¬(y_rev ≤ z_rev) := fun hle => by
      have h := hle 2; simp [y_rev, z_rev, B1, B3, a1, a3, Fin.le_def] at h
    have hu_rev_eq : (fun j => B1 j (b1 j)) = (fun j => B2 j (a2 j)) := by
      ext j; fin_cases j
      · by_cases hc0' : c' 0 ≠ 0 <;> (simp [B1, B2, b1, a2, hc0', show m1 - 1 ≠ 0 by omega]; try omega)
      · by_cases hc0' : c' 0 ≠ 0 <;> (simp [B1, B2, b1, a2, hc0', show m1 - 1 ≠ 0 by omega]; try omega)
      · simp [B1, B2, b1, a2]
    have hu_join_eq : (fun j => B2 j (b2 j)) = (fun j => B3 j (b3 j)) := by
      ext j; fin_cases j
      · simp [B2, B3, b2, b3, show m1 - 1 ≠ 0 by omega]; try omega
      · simp [B2, B3, b2, b3]
      · simp [B2, B3, b2, b3]
    have hdom : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
        ((E' (fun j => B1 j (b1 j)) true).supportFn u - (E' (fun j => B1 j (a1 j)) true).supportFn u) +
        ((E' (fun j => B2 j (b2 j)) true).supportFn u - (E' (fun j => B2 j (a2 j)) true).supportFn u) -
        ((E' (fun j => B3 j (b3 j)) true).supportFn u - (E' (fun j => B3 j (a3 j)) true).supportFn u) ≤
        (E' z_rev true).supportFn u - (E' y_rev true).supportFn u := fun u _ => by
      rw [hu_rev_eq, hu_join_eq]; dsimp only [y_rev, z_rev]; linarith
    obtain ⟨hp10, hp14, hr1_lo, hr1_hi⟩ := hR4_edge_equiv (fun j => B1 j (a1 j)) (fun j => B1 j (b1 j))
      (fun j => (hB1 j).monotone (h1 j)) (by simp [B1, a1, b1]; split_ifs <;> (try dsimp only; try omega))
      (by simp [hG, B1, a1, b1]; split_ifs <;> (try dsimp only; try omega))
    obtain ⟨hp20, hp24, hr2_lo, hr2_hi⟩ := hR4_edge_equiv (fun j => B2 j (a2 j)) (fun j => B2 j (b2 j))
      (fun j => (hB2 j).monotone (h2 j)) (by simp [B2, a2, b2]; split_ifs <;> (try dsimp only; try omega))
      (by simp [hG, B2, a2, b2]; split_ifs <;> (try dsimp only; try omega))
    have hB1_al := hB_al B1 hB1 a1 b1 h1 (by simp [B1, a1, b1]; split_ifs <;> (try dsimp only; try omega))
      (by simp [hG, B1]; split_ifs <;> (try dsimp only; try omega))
      (by simp only [hG, Bool.false_eq_true, ↓reduceIte]; intro j; exact le_rfl)
    have hB2_al := hB_al B2 hB2 a2 b2 h2 (by simp [B2, a2, b2]; split_ifs <;> (try dsimp only; try omega))
      (by simp [hG, B2]; split_ifs <;> (try dsimp only; try omega))
      (by simp only [hG, Bool.false_eq_true, ↓reduceIte]; intro j; exact le_rfl)
    have hB3_1 := hB3_sep B3 hB3 (fun j => B1 j (a1 j)) (fun j => B1 j (b1 j)) (fun j => (hB1 j).monotone (h1 j))
      (by simp [B1, a1, b1]; split_ifs <;> (try dsimp only; try omega)) (by simp [hG, B3]; omega)
      (by simp [hG, B1, B3, a1])
    have hB3_2 := hB3_sep B3 hB3 (fun j => B2 j (a2 j)) (fun j => B2 j (b2 j)) (fun j => (hB2 j).monotone (h2 j))
      (by simp [B2, a2, b2]; split_ifs <;> (try dsimp only; try omega)) (by simp [hG, B3]; omega)
      (by simp [hG, B2, B3, a2])
    -- Ratio separation between `R4' y_rev` and `R4' u_rev` (`u_rev = B2 a2`)!
    set u_rev := fun j => B2 j (a2 j)
    have hR4_sep : ofReal T K4 * R4' y_rev < R4' u_rev ∨ ofReal T K4 * R4' u_rev < R4' y_rev := by
      have hy_in : ∀ i, 1 ≤ (y_rev i).1 ∧ (y_rev i).1 + 1 < M := fun i => by
        fin_cases i <;> (by_cases hc0' : c' 0 ≠ 0 <;> (simp [y_rev, B1, a1, hc0', show m1 - 1 ≠ 0 by omega]; try omega))
      have hu_in : ∀ i, 1 ≤ (u_rev i).1 ∧ (u_rev i).1 + 1 < M := fun i => by
        fin_cases i <;> (by_cases hc0' : c' 0 ≠ 0 <;> (simp [u_rev, B2, a2, hc0', show m1 - 1 ≠ 0 by omega]; try omega))
      by_cases hc0 : c' 0 ≠ 0
      · have hb := hband' 0 y_rev u_rev hy_in hu_in
          (fun i hi => by
            fin_cases i
            · exact absurd rfl hi
            · simp [y_rev, u_rev, B1, B2, a1, a2, hc0]
            · simp [y_rev, u_rev, B1, B2, a1, a2])
          (by simp [y_rev, u_rev, B1, B2, a1, a2, Fin.lt_def]; omega)
        rcases hcStar_val (σ 0) with h | h | h
        · exact Or.inr (hb.2.1 h)
        · exact absurd h hc0
        · exact Or.inl (hb.1 h)
      · push Not at hc0
        have hc1 : c' 1 ≠ 0 := hc'_ne.resolve_left (not_not.mpr hc0)
        -- 2-step walk along axis 1: `y_rev = (1, 1, m1+3) → p_mid = (1, 5, m1+3) → p_top = (1, m1+3, m1+3)`, then 1 step along axis 0 to `u_rev`!
        let p_mid : Fin 3 → Fin M := ![⟨1, by omega⟩, ⟨5, by omega⟩, ⟨m1 + 3, by omega⟩]
        let p_top : Fin 3 → Fin M := ![⟨1, by omega⟩, ⟨m1 + 3, by omega⟩, ⟨m1 + 3, by omega⟩]
        have hpm_in : ∀ i, 1 ≤ (p_mid i).1 ∧ (p_mid i).1 + 1 < M := fun i => by fin_cases i <;> (simp [p_mid]; try omega)
        have hpt_in : ∀ i, 1 ≤ (p_top i).1 ∧ (p_top i).1 + 1 < M := fun i => by fin_cases i <;> (simp [p_top]; try omega)
        have hb1 := hband' 1 y_rev p_mid hy_in hpm_in
          (fun i hi => by
            fin_cases i
            · simp [y_rev, p_mid, B1, a1]
            · exact absurd rfl hi
            · simp [y_rev, p_mid, B1, a1])
          (by simp [y_rev, p_mid, B1, a1, hc0, Fin.lt_def])
        have hb2 := hband' 1 p_mid p_top hpm_in hpt_in
          (fun i hi => by
            fin_cases i
            · simp [p_mid, p_top]
            · exact absurd rfl hi
            · simp [p_mid, p_top])
          (by simp [p_mid, p_top, Fin.lt_def]; omega)
        have hb0 := (hband' 0 p_top u_rev hpt_in hu_in
          (fun i hi => by
            fin_cases i
            · exact absurd rfl hi
            · simp [p_top, u_rev, B2, a2]
            · simp [p_top, u_rev, B2, a2])
          (by simp [p_top, u_rev, B2, a2, Fin.lt_def]; omega)).2.2 hc0
        have hK_pos : (0 : T.carrier) < ofReal T K4 := by
          rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (lt_of_lt_of_le (by positivity) hK4)
        rcases hcStar_val (σ 1) with h | h | h
        · right
          have h1' := hb1.2.1 h; have h2' := hb2.2.1 h
          have h3' := mul_lt_mul_of_pos_left h2' hK_pos
          have h4' : ofReal T K4 ^ 2 * R4' p_top < R4' y_rev := by nlinarith only [h1', h3', hK_pos]
          have h5' := mul_le_mul_of_nonneg_left hb0.2 hK_pos.le
          nlinarith only [h4', h5', hK_pos]
        · exact absurd h hc1
        · left
          have h1' := hb1.1 h; have h2' := hb2.1 h
          have h3' := mul_lt_mul_of_pos_left h1' hK_pos
          have h4' : ofReal T K4 ^ 2 * R4' y_rev < R4' p_top := by nlinarith only [h2', h3', hK_pos]
          have h5' := mul_le_mul_of_nonneg_left hb0.1 hK_pos.le
          nlinarith only [h4', h5', hK_pos]
    simp only [hG, Bool.false_eq_true, ↓reduceIte] at hr1_lo hr1_hi hr2_lo hr2_hi
    have hK_pos : (0 : T.carrier) < ofReal T K4 := by
      rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (lt_of_lt_of_le (by positivity) hK4)
    have hR4_y_nn : 0 ≤ R4' y_rev := by linarith only [hr1_hi, div_pos hp10 hp14]
    have hR4_u_nn : 0 ≤ R4' u_rev := by linarith only [hr2_hi, div_pos hp20 hp24]
    refine hrefute_2a y_rev z_rev hnot B1 B2 B3 hB1 hB2 hB3 a1 b1 a2 b2 a3 b3 h1 h2 h3 hdom
      hp10 hp14 hp20 hp24 hB1_al.1 hB1_al.2 hB2_al.1 hB2_al.2
      (le_min hB3_1.1 hB3_2.1) (le_min hB3_1.2 hB3_2.2) ?_
    rcases hR4_sep with hlt | hlt
    · left; nlinarith only [hlt, hr1_hi, hr2_lo, hK_pos, hR4_y_nn, hR4_u_nn]
    · right; nlinarith only [hlt, hr2_hi, hr1_lo, hK_pos, hR4_y_nn, hR4_u_nn]
  · -- **Growing** (`isGrow = true`, anchor = `0` < `1`):
    -- `m = (1, m1, m1)`, `y = (1, m1, m1+1)`, `u = (m1+2, m1, m1)`, `v = (2*m1+2, m1, m1)`, `w = (2*m1+2, 2*m1+2, m1)`
    let B1 : Fin 3 → Fin m1 → Fin M := fun j i =>
      match j with
      | ⟨0, _⟩ => if i.1 = 0 then ⟨1, by omega⟩ else ⟨3 + i.1, by omega⟩
      | ⟨1, _⟩ => ⟨i.1 + 1, by omega⟩
      | ⟨2, _⟩ => ⟨i.1 + 1, by omega⟩
    let B2 : Fin 3 → Fin m1 → Fin M := fun j i =>
      match j with
      | ⟨0, _⟩ => if i.1 = 0 then ⟨m1 + 2, by omega⟩ else ⟨m1 + 3 + i.1, by omega⟩
      | ⟨1, _⟩ => if c' 0 ≠ 0 then ⟨i.1 + 1, by omega⟩ else if i.1 = 0 then ⟨m1, by omega⟩ else ⟨m1 + 3 + i.1, by omega⟩
      | ⟨2, _⟩ => ⟨i.1 + 1, by omega⟩
    let B3 : Fin 3 → Fin m1 → Fin M := fun j i =>
      match j with
      | ⟨0, _⟩ => ⟨i.1 + 1, by omega⟩
      | ⟨1, _⟩ => ⟨i.1 + 1, by omega⟩
      | ⟨2, _⟩ => ⟨i.1 + 2, by omega⟩
    have hB1 : ∀ j, StrictMono (B1 j) := fun j a b h => by
      fin_cases j
      · dsimp only [B1]; split_ifs <;> (simp only [Fin.lt_def] at h ⊢; omega)
      · simp only [B1, Fin.lt_def] at h ⊢; omega
      · simp only [B1, Fin.lt_def] at h ⊢; omega
    have hB2 : ∀ j, StrictMono (B2 j) := fun j a b h => by
      fin_cases j
      · dsimp only [B2]; split_ifs <;> (simp only [Fin.lt_def] at h ⊢; omega)
      · dsimp only [B2]; split_ifs <;> (simp only [Fin.lt_def] at h ⊢; omega)
      · simp only [B2, Fin.lt_def] at h ⊢; omega
    have hB3 : ∀ j, StrictMono (B3 j) := fun j a b h => by fin_cases j <;> (simp only [B3, Fin.lt_def] at h ⊢; omega)
    let a1 : Fin 3 → Fin m1 := ![⟨0, by omega⟩, ⟨m1 - 1, by omega⟩, ⟨m1 - 1, by omega⟩]
    let b1 : Fin 3 → Fin m1 := fun _ => ⟨m1 - 1, by omega⟩
    let a2 : Fin 3 → Fin m1 := ![⟨0, by omega⟩, if c' 0 ≠ 0 then ⟨m1 - 1, by omega⟩ else ⟨0, by omega⟩, ⟨m1 - 1, by omega⟩]
    let b2 : Fin 3 → Fin m1 := fun _ => ⟨m1 - 1, by omega⟩
    let a3 : Fin 3 → Fin m1 := ![⟨0, by omega⟩, ⟨m1 - 1, by omega⟩, ⟨m1 - 2, by omega⟩]
    let b3 : Fin 3 → Fin m1 := ![⟨0, by omega⟩, ⟨m1 - 1, by omega⟩, ⟨m1 - 1, by omega⟩]
    have h1 : a1 ≤ b1 := fun j => by fin_cases j <;> simp [a1, b1, Fin.le_def]
    have h2 : a2 ≤ b2 := fun j => by fin_cases j <;> (simp [a2, b2, Fin.le_def]; try split_ifs <;> omega)
    have h3 : a3 ≤ b3 := fun j => by fin_cases j <;> (simp [a3, b3, Fin.le_def]; try omega)
    set y_pt := fun j => B3 j (b3 j)
    set z_pt := fun j => B2 j (b2 j)
    have hnot : ¬(y_pt ≤ z_pt) := fun hle => by
      have h := hle 2; simp [y_pt, z_pt, B3, B2, b3, b2, Fin.le_def] at h
    have hm_eq : (fun j => B1 j (a1 j)) = (fun j => B3 j (a3 j)) := by
      ext j; fin_cases j <;> (simp [B1, B3, a1, a3]; try omega)
    have hu_eq : (fun j => B1 j (b1 j)) = (fun j => B2 j (a2 j)) := by
      ext j; fin_cases j
      · by_cases hc0' : c' 0 ≠ 0 <;> (simp [B1, B2, b1, a2, hc0', show m1 - 1 ≠ 0 by omega]; try omega)
      · by_cases hc0' : c' 0 ≠ 0 <;> (simp [B1, B2, b1, a2, hc0', show m1 - 1 ≠ 0 by omega]; try omega)
      · simp [B1, B2, b1, a2]
    have hdom : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
        ((E' (fun j => B1 j (b1 j)) true).supportFn u - (E' (fun j => B1 j (a1 j)) true).supportFn u) +
        ((E' (fun j => B2 j (b2 j)) true).supportFn u - (E' (fun j => B2 j (a2 j)) true).supportFn u) -
        ((E' (fun j => B3 j (b3 j)) true).supportFn u - (E' (fun j => B3 j (a3 j)) true).supportFn u) ≤
        (E' z_pt true).supportFn u - (E' y_pt true).supportFn u := fun u _ => by
      rw [hm_eq, hu_eq]; dsimp only [y_pt, z_pt]; linarith
    obtain ⟨hp10, hp14, hr1_lo, hr1_hi⟩ := hR4_edge_equiv (fun j => B1 j (a1 j)) (fun j => B1 j (b1 j))
      (fun j => (hB1 j).monotone (h1 j)) (by simp [B1, a1, b1]; split_ifs <;> (try dsimp only; try omega))
      (by simp [hG, B1, a1, b1]; split_ifs <;> (try dsimp only; try omega))
    obtain ⟨hp20, hp24, hr2_lo, hr2_hi⟩ := hR4_edge_equiv (fun j => B2 j (a2 j)) (fun j => B2 j (b2 j))
      (fun j => (hB2 j).monotone (h2 j)) (by simp [B2, a2, b2]; split_ifs <;> (try dsimp only; try omega))
      (by simp [hG, B2, a2, b2]; split_ifs <;> (try dsimp only; try omega))
    have hB1_al := hB_al B1 hB1 a1 b1 h1 (by simp [B1, a1, b1]; split_ifs <;> (try dsimp only; try omega))
      (by simp [hG, B1])
      (by simp only [hG, ↓reduceIte]; intro j; exact le_rfl)
    have hB2_al := hB_al B2 hB2 a2 b2 h2 (by simp [B2, a2, b2]; split_ifs <;> (try dsimp only; try omega))
      (by simp [hG, B2])
      (by simp only [hG, ↓reduceIte]; intro j; exact le_rfl)
    have hB3_1 := hB3_sep B3 hB3 (fun j => B1 j (a1 j)) (fun j => B1 j (b1 j)) (fun j => (hB1 j).monotone (h1 j))
      (by simp [B1, a1, b1]; split_ifs <;> (try dsimp only; try omega)) (by simp [hG, B3])
      (by simp [hG, B1, B3, b1]; split_ifs <;> (try dsimp only; try omega))
    have hB3_2 := hB3_sep B3 hB3 (fun j => B2 j (a2 j)) (fun j => B2 j (b2 j)) (fun j => (hB2 j).monotone (h2 j))
      (by simp [B2, a2, b2]; split_ifs <;> (try dsimp only; try omega)) (by simp [hG, B3])
      (by simp [hG, B2, B3, b2]; split_ifs <;> (try dsimp only; try omega))
    set u_pt := fun j => B1 j (b1 j)
    have hR4_sep : ofReal T K4 * R4' u_pt < R4' z_pt ∨ ofReal T K4 * R4' z_pt < R4' u_pt := by
      have hu_in : ∀ i, 1 ≤ (u_pt i).1 ∧ (u_pt i).1 + 1 < M := fun i => by
        fin_cases i <;> (by_cases hc0' : c' 0 ≠ 0 <;> (simp [u_pt, B1, b1, hc0', show m1 - 1 ≠ 0 by omega]; try omega))
      have hz_in : ∀ i, 1 ≤ (z_pt i).1 ∧ (z_pt i).1 + 1 < M := fun i => by
        fin_cases i <;> (by_cases hc0' : c' 0 ≠ 0 <;> (simp [z_pt, B2, b2, hc0', show m1 - 1 ≠ 0 by omega]; try omega))
      by_cases hc0 : c' 0 ≠ 0
      · have hb := hband' 0 u_pt z_pt hu_in hz_in
          (fun i hi => by
            fin_cases i
            · exact absurd rfl hi
            · simp [u_pt, z_pt, B1, B2, b1, b2, hc0]
            · simp [u_pt, z_pt, B1, B2, b1, b2])
          (Fin.lt_def.mpr (by simp [u_pt, z_pt, B1, B2, b1, b2, hc0, show m1 - 1 ≠ 0 by omega]; omega))
        rcases hcStar_val (σ 0) with h | h | h
        · exact Or.inr (hb.2.1 h)
        · exact absurd h hc0
        · exact Or.inl (hb.1 h)
      · push Not at hc0
        have hc1 : c' 1 ≠ 0 := hc'_ne.resolve_left (not_not.mpr hc0)
        let v_pt : Fin 3 → Fin M := ![⟨2 * m1 + 2, by omega⟩, ⟨m1, by omega⟩, ⟨m1, by omega⟩]
        let v_mid : Fin 3 → Fin M := ![⟨2 * m1 + 2, by omega⟩, ⟨m1 + 4, by omega⟩, ⟨m1, by omega⟩]
        have hv_in : ∀ i, 1 ≤ (v_pt i).1 ∧ (v_pt i).1 + 1 < M := fun i => by fin_cases i <;> (simp [v_pt]; try omega)
        have hvm_in : ∀ i, 1 ≤ (v_mid i).1 ∧ (v_mid i).1 + 1 < M := fun i => by fin_cases i <;> (simp [v_mid]; try omega)
        have hb0 := (hband' 0 u_pt v_pt hu_in hv_in
          (fun i hi => by
            fin_cases i
            · exact absurd rfl hi
            · simp [u_pt, v_pt, B1, b1]; omega
            · simp [u_pt, v_pt, B1, b1]; omega)
          (Fin.lt_def.mpr (by simp [u_pt, v_pt, B1, b1, hc0, show m1 - 1 ≠ 0 by omega]; omega))).2.2 hc0
        have hb1 := hband' 1 v_pt v_mid hv_in hvm_in
          (fun i hi => by
            fin_cases i
            · simp [v_pt, v_mid]
            · exact absurd rfl hi
            · simp [v_pt, v_mid])
          (by simp [v_pt, v_mid, Fin.lt_def])
        have hb2 := hband' 1 v_mid z_pt hvm_in hz_in
          (fun i hi => by
            fin_cases i
            · simp [v_mid, z_pt, B2, b2, hc0, show m1 - 1 ≠ 0 by omega]; try omega
            · exact absurd rfl hi
            · simp [v_mid, z_pt, B2, b2]; omega)
          (Fin.lt_def.mpr (by simp [v_mid, z_pt, B2, b2, hc0, show m1 - 1 ≠ 0 by omega]; omega))
        have hK_pos : (0 : T.carrier) < ofReal T K4 := by
          rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (lt_of_lt_of_le (by positivity) hK4)
        rcases hcStar_val (σ 1) with h | h | h
        · right
          have h1' := hb1.2.1 h; have h2' := hb2.2.1 h
          have h3' := mul_lt_mul_of_pos_left h2' hK_pos
          have h4' : ofReal T K4 ^ 2 * R4' z_pt < R4' v_pt := by nlinarith only [h1', h3', hK_pos]
          have h5' := mul_le_mul_of_nonneg_left hb0.2 hK_pos.le
          nlinarith only [h4', h5', hK_pos]
        · exact absurd h hc1
        · left
          have h1' := hb1.1 h; have h2' := hb2.1 h
          have h3' := mul_lt_mul_of_pos_left h1' hK_pos
          have h4' : ofReal T K4 ^ 2 * R4' v_pt < R4' z_pt := by nlinarith only [h2', h3', hK_pos]
          have h5' := mul_le_mul_of_nonneg_left hb0.1 hK_pos.le
          nlinarith only [h4', h5', hK_pos]
    simp only [hG, ↓reduceIte] at hr1_lo hr1_hi hr2_lo hr2_hi
    have hK_pos : (0 : T.carrier) < ofReal T K4 := by
      rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (lt_of_lt_of_le (by positivity) hK4)
    have hR4_u_nn : 0 ≤ R4' u_pt := by linarith only [hr1_hi, div_pos hp10 hp14]
    have hR4_z_nn : 0 ≤ R4' z_pt := by linarith only [hr2_hi, div_pos hp20 hp24]
    refine hrefute_2a y_pt z_pt hnot B1 B2 B3 hB1 hB2 hB3 a1 b1 a2 b2 a3 b3 h1 h2 h3 hdom
      hp10 hp14 hp20 hp24 hB1_al.1 hB1_al.2 hB2_al.1 hB2_al.2
      (le_min hB3_1.1 hB3_2.1) (le_min hB3_1.2 hB3_2.2) ?_
    rcases hR4_sep with hlt | hlt
    · left; nlinarith only [hlt, hr1_hi, hr2_lo, hK_pos, hR4_u_nn, hR4_z_nn]
    · right; nlinarith only [hlt, hr2_hi, hr1_lo, hK_pos, hR4_u_nn, hR4_z_nn]

/-! ### Part 2: Exact Boost Support-Difference Transfer (`lem_2_1_support_diff_bounds` over `UltraTree`) -/

/-- Exact two-way projective support-difference bounds under `boostShapeEllipseU` over every `T : UltraTree`
(direct `UltraTree` lift of `DualQuartic.lem_2_1_support_diff_bounds_proved`). -/
lemma supportDiff_boost_bounds_ultra : (T : UltraTree) → ∀ (e₁ e₂ : ShapeEllipseU T) (ρ : T.carrier)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (h12 : e₁.toSet ⊆ e₂.toSet) (h2B : e₂.toSet ⊆ unitDisk2DU T),
    let e₁' := boostShapeEllipseU e₁ ρ (h12.trans h2B) hρ0
    let e₂' := boostShapeEllipseU e₂ ρ h2B hρ0
    let α := (ρ⁻¹ + ρ) / 2
    let β := (ρ⁻¹ - ρ) / 2
    (∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
      let h₂ := e₂.supportFn u
      let n2 := (u.1, α * u.2 - β * h₂)
      let norm2 := sqrtU T (n2.1 ^ 2 + n2.2 ^ 2)
      ∃ p₁_2 : T.carrier, -1 ≤ p₁_2 ∧ p₁_2 ≤ 1 ∧
        0 < norm2 ∧ 0 < α - β * p₁_2 ∧
        norm2 * (α - β * p₁_2) *
          (e₂'.supportFn (n2.1 / norm2, n2.2 / norm2) - e₁'.supportFn (n2.1 / norm2, n2.2 / norm2)) ≤
          e₂.supportFn u - e₁.supportFn u) ∧
    (∀ u' : T.carrier × T.carrier, u'.1 ^ 2 + u'.2 ^ 2 = 1 →
      let h₂' := e₂'.supportFn u'
      let n2 := (u'.1, α * u'.2 + β * h₂')
      let norm2 := sqrtU T (n2.1 ^ 2 + n2.2 ^ 2)
      ∃ p₁'_2 : T.carrier, -1 ≤ p₁'_2 ∧ p₁'_2 ≤ 1 ∧
        (p₁'_2 - u'.2) ^ 2 ≤ 2 * (1 - e₁'.supportFn u') ∧
        0 < norm2 ∧ 0 < α + β * p₁'_2 ∧
        e₂.supportFn (n2.1 / norm2, n2.2 / norm2) - e₁.supportFn (n2.1 / norm2, n2.2 / norm2) ≤
          (e₂'.supportFn u' - e₁'.supportFn u') / (norm2 * (α + β * p₁'_2)))
  | .real, e₁, e₂, ρ, hρ0, hρ1, h12, h2B => by
      let ρR : ℝ := ρ
      have hρ0R : 0 < ρR := hρ0; have hρ1R : ρR < 1 := hρ1
      have h12R : e₁.toRealEllipse.toSet ⊆ e₂.toRealEllipse.toSet := h12
      have h2BR : e₂.toRealEllipse.toSet ⊆ unitDisk2D := h2B
      set e₁' := boostShapeEllipseU e₁ ρ (h12.trans h2B) hρ0
      set e₂' := boostShapeEllipseU e₂ ρ h2B hρ0
      have he1' : e₁'.toRealEllipse.toSet = boostPoint ρR '' e₁.toRealEllipse.toSet :=
        EllipseOrders.Proofs.DualQuartic.boostShapeEllipse_toSet e₁.toRealEllipse ρR (h12R.trans h2BR) hρ0R
      have he2' : e₂'.toRealEllipse.toSet = boostPoint ρR '' e₂.toRealEllipse.toSet :=
        EllipseOrders.Proofs.DualQuartic.boostShapeEllipse_toSet e₂.toRealEllipse ρR h2BR hρ0R
      have hcore := EllipseOrders.Proofs.DualQuartic.lem_2_1_support_diff_bounds_proved
        e₁.toRealEllipse e₂.toRealEllipse e₁'.toRealEllipse e₂'.toRealEllipse ρR hρ0R hρ1R h12R h2BR he1' he2'
      constructor
      · intro u hu
        let uR : ℝ × ℝ := u
        have huR : uR.1 ^ 2 + uR.2 ^ 2 = 1 := hu
        obtain ⟨p₁, hp₁, hdot₁⟩ := e₁.toRealEllipse.exists_support_point (u := uR) (by rw [huR]; norm_num)
        have hp₁_disk : p₁.1 ^ 2 + p₁.2 ^ 2 ≤ 1 := h2BR (h12R hp₁)
        have hres := hcore.1 uR p₁ huR hp₁ hdot₁
        have hp₁_abs : |p₁.2| ≤ (1 : ℝ) :=
          (sq_le_one_iff_abs_le_one p₁.2).mp (le_trans (le_add_of_nonneg_left (sq_nonneg p₁.1)) hp₁_disk)
        exact ⟨p₁.2, (abs_le.mp hp₁_abs).1, (abs_le.mp hp₁_abs).2, hres.1, hres.2.1, hres.2.2⟩
      · intro u' hu'
        let u'R : ℝ × ℝ := u'
        have hu'R : u'R.1 ^ 2 + u'R.2 ^ 2 = 1 := hu'
        obtain ⟨p₁', hp₁', hdot₁'⟩ := e₁'.toRealEllipse.exists_support_point (u := u'R) (by rw [hu'R]; norm_num)
        have hsub' : e₁'.toRealEllipse.toSet ⊆ unitDisk2D :=
          boostShapeEllipseU_subset_unitDisk .real e₁ ρ (h12.trans h2B) hρ0
        have hp₁'_disk : p₁'.1 ^ 2 + p₁'.2 ^ 2 ≤ 1 := hsub' hp₁'
        have hres := hcore.2 u'R p₁' hu'R hp₁' hdot₁'
        have hp₁'_abs : |p₁'.2| ≤ (1 : ℝ) :=
          (sq_le_one_iff_abs_le_one p₁'.2).mp (le_trans (le_add_of_nonneg_left (sq_nonneg p₁'.1)) hp₁'_disk)
        have hclose : (p₁'.2 - u'R.2) ^ 2 ≤ 2 * (1 - e₁'.toRealEllipse.supportFn u'R) :=
          calc (p₁'.2 - u'R.2) ^ 2
              ≤ (p₁'.1 - u'R.1) ^ 2 + (p₁'.2 - u'R.2) ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
            _ = (p₁'.1 ^ 2 + p₁'.2 ^ 2) + (u'R.1 ^ 2 + u'R.2 ^ 2) - 2 * (u'R.1 * p₁'.1 + u'R.2 * p₁'.2) := by ring
            _ ≤ 1 + 1 - 2 * e₁'.toRealEllipse.supportFn u'R := by
                rw [hu'R, hdot₁']; exact sub_le_sub_right (add_le_add hp₁'_disk le_rfl) _
            _ = 2 * (1 - e₁'.toRealEllipse.supportFn u'R) := by ring
        exact ⟨p₁'.2, (abs_le.mp hp₁'_abs).1, (abs_le.mp hp₁'_abs).2, hclose, hres.1, hres.2.1, hres.2.2⟩
  | .ultra F U, e₁, e₂, ρ, hρ0, hρ1, h12, h2B => by
      obtain ⟨s₁, rfl⟩ := exists_mkEllipseU e₁
      obtain ⟨s₂, rfl⟩ := exists_mkEllipseU e₂
      obtain ⟨fρ, rfl⟩ := exists_mkU ρ
      have h12_ev : ∀ᶠ n in (U : Filter ℕ), (s₁ n).toSet ⊆ (s₂ n).toSet := by simpa only [toSet_subset_mkEllipseU_iff] using h12
      have hρ1_ev : ∀ᶠ n in (U : Filter ℕ), fρ n < 1 := by simpa only [mkU_one, mkU_lt_iff] using hρ1
      obtain ⟨s₁', hs₁', hev₁'⟩ := boostShapeEllipseU_eq_mkEllipseU s₁ fρ (h12.trans h2B) hρ0
      obtain ⟨s₂', hs₂', hev₂'⟩ := boostShapeEllipseU_eq_mkEllipseU s₂ fρ h2B hρ0
      dsimp only; rw [hs₁', hs₂']
      constructor
      · intro u hu
        obtain ⟨fu1, h1⟩ := exists_mkU u.1; obtain ⟨fu2, h2⟩ := exists_mkU u.2
        have hu_eq : u = (mkU fu1, mkU fu2) := Prod.ext h1.symm h2.symm
        rw [hu_eq] at hu ⊢
        have hu_ev : ∀ᶠ n in (U : Filter ℕ), (fu1 n) ^ 2 + (fu2 n) ^ 2 = 1 := by
          simpa only [mkU_pow, mkU_add, mkU_one, mkU_eq_iff] using hu
        have hex : ∀ᶠ n in (U : Filter ℕ),
            ∃ p₁_2 : (F n).carrier, -1 ≤ p₁_2 ∧ p₁_2 ≤ 1 ∧
              let α := ((fρ n)⁻¹ + fρ n) / 2
              let β := ((fρ n)⁻¹ - fρ n) / 2
              let h₂ := (s₂ n).supportFn (fu1 n, fu2 n)
              let n2 := (fu1 n, α * fu2 n - β * h₂)
              let norm2 := sqrtU (F n) (n2.1 ^ 2 + n2.2 ^ 2)
              0 < norm2 ∧ 0 < α - β * p₁_2 ∧
              norm2 * (α - β * p₁_2) *
                ((s₂' n).supportFn (n2.1 / norm2, n2.2 / norm2) - (s₁' n).supportFn (n2.1 / norm2, n2.2 / norm2)) ≤
                (s₂ n).supportFn (fu1 n, fu2 n) - (s₁ n).supportFn (fu1 n, fu2 n) :=
          (h12_ev.and (hρ1_ev.and (hev₁'.and (hev₂'.and hu_ev)))).mono fun n ⟨h12n, hρ1n, ⟨_, _, hs1n⟩, ⟨h2Bn, hρ0n, hs2n⟩, hun⟩ => by
            rw [hs1n, hs2n]
            exact (supportDiff_boost_bounds_ultra (F n) (s₁ n) (s₂ n) (fρ n) hρ0n hρ1n h12n h2Bn).1 (fu1 n, fu2 n) hun
        classical
        let fp : ∀ n, (F n).carrier := fun n =>
          if h : ∃ p₁_2 : (F n).carrier, -1 ≤ p₁_2 ∧ p₁_2 ≤ 1 ∧
              let α := ((fρ n)⁻¹ + fρ n) / 2; let β := ((fρ n)⁻¹ - fρ n) / 2
              let h₂ := (s₂ n).supportFn (fu1 n, fu2 n); let n2 := (fu1 n, α * fu2 n - β * h₂)
              let norm2 := sqrtU (F n) (n2.1 ^ 2 + n2.2 ^ 2)
              0 < norm2 ∧ 0 < α - β * p₁_2 ∧
              norm2 * (α - β * p₁_2) *
                ((s₂' n).supportFn (n2.1 / norm2, n2.2 / norm2) - (s₁' n).supportFn (n2.1 / norm2, n2.2 / norm2)) ≤
                (s₂ n).supportFn (fu1 n, fu2 n) - (s₁ n).supportFn (fu1 n, fu2 n)
          then Classical.choose h else 0
        have hfp : ∀ᶠ n in (U : Filter ℕ), -1 ≤ fp n ∧ fp n ≤ 1 ∧
            let α := ((fρ n)⁻¹ + fρ n) / 2; let β := ((fρ n)⁻¹ - fρ n) / 2
            let h₂ := (s₂ n).supportFn (fu1 n, fu2 n); let n2 := (fu1 n, α * fu2 n - β * h₂)
            let norm2 := sqrtU (F n) (n2.1 ^ 2 + n2.2 ^ 2)
            0 < norm2 ∧ 0 < α - β * fp n ∧
            norm2 * (α - β * fp n) *
              ((s₂' n).supportFn (n2.1 / norm2, n2.2 / norm2) - (s₁' n).supportFn (n2.1 / norm2, n2.2 / norm2)) ≤
              (s₂ n).supportFn (fu1 n, fu2 n) - (s₁ n).supportFn (fu1 n, fu2 n) :=
          hex.mono fun n hn => by dsimp only [fp]; rw [dif_pos hn]; exact Classical.choose_spec hn
        refine ⟨mkU fp, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [mkU_one, mkU_neg, mkU_le_iff]; exact hfp.mono fun _ h => h.1
        · simp only [mkU_one, mkU_le_iff]; exact hfp.mono fun _ h => h.2.1
        · simp only [supportFn_mkEllipseU, mkU_zero, mkU_ofNat, mkU_inv, mkU_add, mkU_sub, mkU_div, mkU_mul, mkU_pow, sqrtU_ultra, mkU_lt_iff]
          exact hfp.mono fun _ h => h.2.2.1
        · simp only [mkU_zero, mkU_ofNat, mkU_inv, mkU_add, mkU_sub, mkU_div, mkU_mul, mkU_lt_iff]
          exact hfp.mono fun _ h => h.2.2.2.1
        · simp only [supportFn_mkEllipseU, mkU_ofNat, mkU_inv, mkU_add, mkU_sub, mkU_div, mkU_mul, mkU_pow, sqrtU_ultra, mkU_le_iff]
          exact hfp.mono fun _ h => h.2.2.2.2
      · intro u' hu'
        obtain ⟨fu1, h1⟩ := exists_mkU u'.1; obtain ⟨fu2, h2⟩ := exists_mkU u'.2
        have hu_eq : u' = (mkU fu1, mkU fu2) := Prod.ext h1.symm h2.symm
        rw [hu_eq] at hu' ⊢
        have hu_ev : ∀ᶠ n in (U : Filter ℕ), (fu1 n) ^ 2 + (fu2 n) ^ 2 = 1 := by
          simpa only [mkU_pow, mkU_add, mkU_one, mkU_eq_iff] using hu'
        have hex : ∀ᶠ n in (U : Filter ℕ),
            ∃ p₁'_2 : (F n).carrier, -1 ≤ p₁'_2 ∧ p₁'_2 ≤ 1 ∧
              (p₁'_2 - fu2 n) ^ 2 ≤ 2 * (1 - (s₁' n).supportFn (fu1 n, fu2 n)) ∧
              let α := ((fρ n)⁻¹ + fρ n) / 2; let β := ((fρ n)⁻¹ - fρ n) / 2
              let h₂' := (s₂' n).supportFn (fu1 n, fu2 n); let n2 := (fu1 n, α * fu2 n + β * h₂')
              let norm2 := sqrtU (F n) (n2.1 ^ 2 + n2.2 ^ 2)
              0 < norm2 ∧ 0 < α + β * p₁'_2 ∧
              (s₂ n).supportFn (n2.1 / norm2, n2.2 / norm2) - (s₁ n).supportFn (n2.1 / norm2, n2.2 / norm2) ≤
                ((s₂' n).supportFn (fu1 n, fu2 n) - (s₁' n).supportFn (fu1 n, fu2 n)) / (norm2 * (α + β * p₁'_2)) :=
          (h12_ev.and (hρ1_ev.and (hev₁'.and (hev₂'.and hu_ev)))).mono fun n ⟨h12n, hρ1n, ⟨_, _, hs1n⟩, ⟨h2Bn, hρ0n, hs2n⟩, hun⟩ => by
            rw [hs1n, hs2n]
            exact (supportDiff_boost_bounds_ultra (F n) (s₁ n) (s₂ n) (fρ n) hρ0n hρ1n h12n h2Bn).2 (fu1 n, fu2 n) hun
        classical
        let fp : ∀ n, (F n).carrier := fun n =>
          if h : ∃ p₁'_2 : (F n).carrier, -1 ≤ p₁'_2 ∧ p₁'_2 ≤ 1 ∧
              (p₁'_2 - fu2 n) ^ 2 ≤ 2 * (1 - (s₁' n).supportFn (fu1 n, fu2 n)) ∧
              let α := ((fρ n)⁻¹ + fρ n) / 2; let β := ((fρ n)⁻¹ - fρ n) / 2
              let h₂' := (s₂' n).supportFn (fu1 n, fu2 n); let n2 := (fu1 n, α * fu2 n + β * h₂')
              let norm2 := sqrtU (F n) (n2.1 ^ 2 + n2.2 ^ 2)
              0 < norm2 ∧ 0 < α + β * p₁'_2 ∧
              (s₂ n).supportFn (n2.1 / norm2, n2.2 / norm2) - (s₁ n).supportFn (n2.1 / norm2, n2.2 / norm2) ≤
                ((s₂' n).supportFn (fu1 n, fu2 n) - (s₁' n).supportFn (fu1 n, fu2 n)) / (norm2 * (α + β * p₁'_2))
          then Classical.choose h else 0
        have hfp : ∀ᶠ n in (U : Filter ℕ), -1 ≤ fp n ∧ fp n ≤ 1 ∧
            (fp n - fu2 n) ^ 2 ≤ 2 * (1 - (s₁' n).supportFn (fu1 n, fu2 n)) ∧
            let α := ((fρ n)⁻¹ + fρ n) / 2; let β := ((fρ n)⁻¹ - fρ n) / 2
            let h₂' := (s₂' n).supportFn (fu1 n, fu2 n); let n2 := (fu1 n, α * fu2 n + β * h₂')
            let norm2 := sqrtU (F n) (n2.1 ^ 2 + n2.2 ^ 2)
            0 < norm2 ∧ 0 < α + β * fp n ∧
            (s₂ n).supportFn (n2.1 / norm2, n2.2 / norm2) - (s₁ n).supportFn (n2.1 / norm2, n2.2 / norm2) ≤
              ((s₂' n).supportFn (fu1 n, fu2 n) - (s₁' n).supportFn (fu1 n, fu2 n)) / (norm2 * (α + β * fp n)) :=
          hex.mono fun n hn => by dsimp only [fp]; rw [dif_pos hn]; exact Classical.choose_spec hn
        refine ⟨mkU fp, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [mkU_one, mkU_neg, mkU_le_iff]; exact hfp.mono fun _ h => h.1
        · simp only [mkU_one, mkU_le_iff]; exact hfp.mono fun _ h => h.2.1
        · simp only [supportFn_mkEllipseU, mkU_one, mkU_ofNat, mkU_sub, mkU_pow, mkU_mul, mkU_le_iff]
          exact hfp.mono fun _ h => h.2.2.1
        · simp only [supportFn_mkEllipseU, mkU_zero, mkU_ofNat, mkU_inv, mkU_add, mkU_sub, mkU_div, mkU_mul, mkU_pow, sqrtU_ultra, mkU_lt_iff]
          exact hfp.mono fun _ h => h.2.2.2.1
        · simp only [mkU_zero, mkU_ofNat, mkU_inv, mkU_add, mkU_sub, mkU_div, mkU_mul, mkU_lt_iff]
          exact hfp.mono fun _ h => h.2.2.2.2.1
        · simp only [supportFn_mkEllipseU, mkU_ofNat, mkU_inv, mkU_add, mkU_sub, mkU_div, mkU_mul, mkU_pow, sqrtU_ultra, mkU_le_iff]
          exact hfp.mono fun _ h => h.2.2.2.2.2

/-! ### Part 3: Canonical Minimizer `phiMinU`, Unit-Vector Transfer, Shift Bound, Pole Refutation, & Subcase 2b Pullback Pinning -/

set_option maxHeartbeats 800000 in
/-- Exact unit-vector transfer under `e₂.northNorm`:
if `e₁ ⊆ e₂ ⊆ B²_T` and `e₂.nearDisk sB` (`sB` infinitesimal), then for EVERY unit vector
`u ∈ S¹_T` (`u.1² + u.2² = 1`), there exist `r ∈ [99/100, 101/100]` and unit vector `v ∈ S¹_T`
(`|v.1 - u.1| ≤ 100 sB`, `|v.2 - u.2| ≤ 100 sB`, `v.1 = lam * u.1` with `lam - 1` infinitesimal)
such that `e₂.supportFn u - e₁.supportFn u = r * (1 - (e₂.northNorm e₁).supportFn v)`. -/
lemma northNorm_supportDiff_unit_transfer {T : UltraTree} (e₁ e₂ : ShapeEllipseU T)
    (sB : T.carrier) (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (h12 : e₁.toSet ⊆ e₂.toSet) (h2B : e₂.toSet ⊆ unitDisk2DU T) (hn2 : e₂.nearDisk sB)
    (u : T.carrier × T.carrier) (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    ∃ (r : T.carrier) (v : T.carrier × T.carrier),
      v.1 ^ 2 + v.2 ^ 2 = 1 ∧
      (99 / 100 : T.carrier) ≤ r ∧ r ≤ (101 / 100 : T.carrier) ∧
      |v.1 - u.1| ≤ 100 * sB ∧ |v.2 - u.2| ≤ 100 * sB ∧
      (∃ lam : T.carrier, (98 / 100 : T.carrier) ≤ lam ∧ lam ≤ (102 / 100 : T.carrier) ∧
        IsInfinitesimal (lam - 1) ∧ v.1 = lam * u.1) ∧
      e₂.supportFn u - e₁.supportFn u = r * (1 - (e₂.northNorm e₁).supportFn v) := by
  have hsB_tiny : sB ≤ (1 / 10 ^ 6 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 10 ^ 6) (by norm_num)
    rw [abs_of_nonneg hsB0, map_div₀, map_one, map_pow, map_ofNat] at h; exact h.le
  have hsup2 : ∀ q : T.carrier × T.carrier, q.1 ^ 2 + q.2 ^ 2 = 1 →
      1 - sB ≤ e₂.halfWidth q ∧ e₂.halfWidth q ≤ 1 := fun q hq => by
    have hneg : (-q.1) ^ 2 + (-q.2) ^ 2 = 1 := by linarith
    obtain ⟨α1, hc1, hs1⟩ := exists_cosU_sinU T q hq
    obtain ⟨α2, hc2, hs2⟩ := exists_cosU_sinU T (-q.1, -q.2) hneg
    have hl1 := (abs_le.mp (hn2 α1)).1; have hl2 := (abs_le.mp (hn2 α2)).1
    have he1 : e₂.supportFn q = e₂.supportTheta α1 := by rw [supportTheta, hc1, hs1]
    have he2 : e₂.supportFn (-q.1, -q.2) = e₂.supportTheta α2 := by rw [supportTheta, hc2, hs2]
    have hh1 := (subset_iff_supportFn_le T e₂ (unitDisk T)).mp (by rwa [unitDisk_toSet]) q
    have hh2 := (subset_iff_supportFn_le T e₂ (unitDisk T)).mp (by rwa [unitDisk_toSet]) (-q.1, -q.2)
    have hu1 : (unitDisk T).supportFn q = 1 := unitDisk_supportFn_of_unit hq
    have hu2 : (unitDisk T).supportFn (-q.1, -q.2) = 1 := unitDisk_supportFn_of_unit (v := (-q.1, -q.2)) hneg
    have hsum : e₂.supportFn q + e₂.supportFn (-q.1, -q.2) = 2 * e₂.halfWidth q := by
      have hqn : e₂.quadForm (-q.1, -q.2) = e₂.quadForm q := by simp [quadForm]
      simp only [supportFn, halfWidth, hqn]; ring
    constructor <;> linarith
  have h10 := hsup2 (1, 0) (by norm_num); have h01 := hsup2 (0, 1) (by norm_num)
  have hs11 : (1 - sB) ^ 2 ≤ e₂.s11 ∧ e₂.s11 ≤ 1 := by
    have hsq : e₂.s11 = (e₂.halfWidth (1, 0)) ^ 2 := by rw [e₂.halfWidth_sq]; simp [quadForm]
    constructor <;> nlinarith only [hsq, h10.1, h10.2, hsB0, hsB_tiny]
  have hs22 : (1 - sB) ^ 2 ≤ e₂.s22 ∧ e₂.s22 ≤ 1 := by
    have hsq : e₂.s22 = (e₂.halfWidth (0, 1)) ^ 2 := by rw [e₂.halfWidth_sq]; simp [quadForm]
    constructor <;> nlinarith only [hsq, h01.1, h01.2, hsB0, hsB_tiny]
  set s2 := sqrtU T (1 / 2 : T.carrier)
  have hs2_sq : s2 ^ 2 = (1 / 2 : T.carrier) := sqrtU_sq T (by norm_num)
  have hp := hsup2 (s2, s2) (by nlinarith only [hs2_sq]); have hm := hsup2 (s2, -s2) (by nlinarith only [hs2_sq])
  have hs12 : |e₂.s12| ≤ 2 * sB := by
    have hqp : e₂.quadForm (s2, s2) = (e₂.s11 + e₂.s22) / 2 + e₂.s12 := by
      simp only [quadForm]; rw [show 2 * e₂.s12 * s2 * s2 = 2 * e₂.s12 * s2 ^ 2 by ring, hs2_sq]; ring
    have hqm : e₂.quadForm (s2, -s2) = (e₂.s11 + e₂.s22) / 2 - e₂.s12 := by
      simp only [quadForm]; rw [show 2 * e₂.s12 * s2 * -s2 = -(2 * e₂.s12 * s2 ^ 2) by ring, show (-s2) ^ 2 = s2 ^ 2 by ring, hs2_sq]; ring
    have hqp_hi : e₂.quadForm (s2, s2) ≤ 1 := by rw [← e₂.halfWidth_sq]; nlinarith only [hp.1, hp.2, hsB0, hsB_tiny]
    have hqm_hi : e₂.quadForm (s2, -s2) ≤ 1 := by rw [← e₂.halfWidth_sq]; nlinarith only [hm.1, hm.2, hsB0, hsB_tiny]
    rw [abs_le]; constructor <;> nlinarith only [hqp, hqm, hqp_hi, hqm_hi, hs11.1, hs22.1, hsB0, hsB_tiny]
  have hdet : 1 - 5 * sB ≤ e₂.det ∧ e₂.det ≤ 1 := by
    have h12_sq : e₂.s12 ^ 2 ≤ 4 * sB ^ 2 := by rw [← sq_abs]; nlinarith only [hs12, abs_nonneg e₂.s12, hsB0]
    unfold ShapeEllipseU.det; constructor <;> nlinarith only [hs11.1, hs11.2, hs22.1, hs22.2, h12_sq, hsB0, hsB_tiny]
  set m11 := sqrtU T (e₂.s22 / e₂.det)
  set m12 := -e₂.s12 / sqrtU T (e₂.s22 * e₂.det)
  set m22 := 1 / sqrtU T e₂.s22
  have hm11_pos : 0 < m11 := sqrtU_pos T (div_pos e₂.s22_pos e₂.hdet)
  have hm22_pos : 0 < m22 := one_div_pos.mpr (sqrtU_pos T e₂.s22_pos)
  have hm11_bd : |m11 - 1| ≤ 6 * sB := by
    have hsq : m11 ^ 2 = e₂.s22 / e₂.det := sqrtU_sq T (div_pos e₂.s22_pos e₂.det_pos).le
    have h1 : 1 - 6 * sB ≤ m11 ^ 2 := by rw [hsq, le_div_iff₀ e₂.det_pos]; nlinarith only [hs22.1, hdet.2, hsB0, hsB_tiny]
    have h2 : m11 ^ 2 ≤ 1 + 6 * sB := by rw [hsq, div_le_iff₀ e₂.det_pos]; nlinarith only [hs22.2, hdet.1, hsB0, hsB_tiny]
    rw [abs_le]; constructor <;> nlinarith only [h1, h2, hm11_pos, hsB0, hsB_tiny]
  have hm22_bd : |m22 - 1| ≤ 3 * sB := by
    have hsq : (sqrtU T e₂.s22) ^ 2 = e₂.s22 := sqrtU_sq T e₂.s22_pos.le
    have hs_pos : 0 < sqrtU T e₂.s22 := sqrtU_pos T e₂.s22_pos
    have h1 : 1 - sB ≤ sqrtU T e₂.s22 ∧ sqrtU T e₂.s22 ≤ 1 := ⟨by nlinarith only [hsq, hs22.1, hs_pos, hsB0, hsB_tiny], by nlinarith only [hsq, hs22.2, hs_pos]⟩
    have hm1 : 1 ≤ m22 := by dsimp only [m22]; rw [le_div_iff₀ hs_pos]; linarith only [h1.2]
    have hm2 : m22 ≤ 1 + 3 * sB := by dsimp only [m22]; rw [div_le_iff₀ hs_pos]; nlinarith only [h1.1, hsB0, hsB_tiny]
    rw [abs_le]; constructor <;> linarith only [hm1, hm2, hsB0]
  have hm12_bd : |m12| ≤ 4 * sB := by
    have hs_pos : 0 < sqrtU T (e₂.s22 * e₂.det) := sqrtU_pos T (mul_pos e₂.s22_pos e₂.hdet)
    have hsq : (sqrtU T (e₂.s22 * e₂.det)) ^ 2 = e₂.s22 * e₂.det := sqrtU_sq T (mul_pos e₂.s22_pos e₂.hdet).le
    have hs_ge : (1 / 2 : T.carrier) ≤ sqrtU T (e₂.s22 * e₂.det) := by
      nlinarith only [hsq, hs22.1, hdet.1, hs_pos, hsB0, hsB_tiny]
    dsimp only [m12]; rw [abs_div, abs_neg, abs_of_pos hs_pos, div_le_iff₀ hs_pos]
    nlinarith only [hs12, hs_ge, hsB0]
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
    have heq : vr.2 - u.2 = (-m12 * u.1 + m11 * u.2 * (1 - m22)) / (m11 * m22) := by
      dsimp only [vr]; field_simp [hm11_pos.ne', hm22_pos.ne']; ring
    have hprod_pos : 0 < m11 * m22 := mul_pos hm11_pos hm22_pos
    rw [heq, abs_div, abs_of_pos hprod_pos, div_le_iff₀ hprod_pos]
    have hm11_lo : (9 / 10 : T.carrier) ≤ m11 := by linarith only [(abs_le.mp hm11_bd).1, hsB_tiny]
    have hm11_hi : m11 ≤ (11 / 10 : T.carrier) := by linarith only [(abs_le.mp hm11_bd).2, hsB_tiny]
    have hm22_lo : (9 / 10 : T.carrier) ≤ m22 := by linarith only [(abs_le.mp hm22_bd).1, hsB_tiny]
    have ht1 : |-m12 * u.1| ≤ 4 * sB := by
      rw [abs_mul, abs_neg]; exact le_trans (mul_le_mul hm12_bd hu1_bd (abs_nonneg _) (by linarith only [hsB0])) (by linarith)
    have ht2 : |m11 * u.2 * (1 - m22)| ≤ 4 * sB := by
      rw [abs_mul, abs_mul, abs_of_pos hm11_pos, abs_sub_comm]
      have h1 := mul_le_mul hm11_hi hu2_bd (abs_nonneg _) (by norm_num)
      have h2 := mul_le_mul h1 hm22_bd (abs_nonneg _) (by norm_num)
      linarith only [h2, hsB0]
    have htri := abs_add_le (-m12 * u.1) (m11 * u.2 * (1 - m22))
    have hpr_lo : (81 / 100 : T.carrier) ≤ m11 * m22 := by nlinarith only [hm11_lo, hm22_lo]
    nlinarith only [htri, ht1, ht2, hpr_lo, hsB0]
  set r := sqrtU T (vr.1 ^ 2 + vr.2 ^ 2)
  have hr_sq : r ^ 2 = vr.1 ^ 2 + vr.2 ^ 2 := sqrtU_sq T (by positivity)
  have hr2_d : |r ^ 2 - 1| ≤ 60 * sB := by
    have hid : r ^ 2 - 1 = (vr.1 - u.1) * (vr.1 + u.1) + (vr.2 - u.2) * (vr.2 + u.2) := by
      rw [hr_sq]; linarith only [hu]
    have h1 : |vr.1 + u.1| ≤ (21 / 10 : T.carrier) := by
      have := abs_add_le (vr.1 - u.1) (2 * u.1)
      have heq : vr.1 - u.1 + 2 * u.1 = vr.1 + u.1 := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2)] at this
      linarith only [this, hvr1_d, hu1_bd, hsB_tiny]
    have h2 : |vr.2 + u.2| ≤ (21 / 10 : T.carrier) := by
      have := abs_add_le (vr.2 - u.2) (2 * u.2)
      have heq : vr.2 - u.2 + 2 * u.2 = vr.2 + u.2 := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2)] at this
      linarith only [this, hvr2_d, hu2_bd, hsB_tiny]
    rw [hid]
    have htri := abs_add_le ((vr.1 - u.1) * (vr.1 + u.1)) ((vr.2 - u.2) * (vr.2 + u.2))
    rw [abs_mul, abs_mul] at htri
    have hm1 := mul_le_mul hvr1_d h1 (abs_nonneg _) (by linarith only [hsB0])
    have hm2 := mul_le_mul hvr2_d h2 (abs_nonneg _) (by linarith only [hsB0])
    nlinarith only [htri, hm1, hm2, hsB0]
  have hr_pos : 0 < r := by
    have hpos : (0 : T.carrier) < vr.1 ^ 2 + vr.2 ^ 2 := by rw [← hr_sq]; linarith only [(abs_le.mp hr2_d).1, hsB_tiny]
    exact sqrtU_pos T hpos
  have hr_bd : |r - 1| ≤ 40 * sB := by
    have h1 := (abs_le.mp hr2_d).1; have h2 := (abs_le.mp hr2_d).2
    rw [abs_le]; constructor <;> nlinarith only [h1, h2, hr_pos, hsB0, hsB_tiny]
  set v : T.carrier × T.carrier := (vr.1 / r, vr.2 / r)
  have hv_unit : v.1 ^ 2 + v.2 ^ 2 = 1 := by
    dsimp only [v]; field_simp [hr_pos.ne']; linarith only [hr_sq]
  have hv1_d : |v.1 - u.1| ≤ 100 * sB := by
    have heq : v.1 - u.1 = ((vr.1 - u.1) + u.1 * (1 - r)) / r := by dsimp only [v]; field_simp [hr_pos.ne']; ring
    rw [heq, abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
    have htri := abs_add_le (vr.1 - u.1) (u.1 * (1 - r))
    rw [abs_mul, abs_sub_comm (1 : T.carrier) r] at htri
    have hm1 := mul_le_mul hu1_bd hr_bd (abs_nonneg _) (by norm_num)
    have hr_lo : (9 / 10 : T.carrier) ≤ r := by linarith only [(abs_le.mp hr_bd).1, hsB_tiny]
    nlinarith only [htri, hvr1_d, hm1, hr_lo, hsB0]
  have hv2_d : |v.2 - u.2| ≤ 100 * sB := by
    have heq : v.2 - u.2 = ((vr.2 - u.2) + u.2 * (1 - r)) / r := by dsimp only [v]; field_simp [hr_pos.ne']; ring
    rw [heq, abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
    have htri := abs_add_le (vr.2 - u.2) (u.2 * (1 - r))
    rw [abs_mul, abs_sub_comm (1 : T.carrier) r] at htri
    have hm1 := mul_le_mul hu2_bd hr_bd (abs_nonneg _) (by norm_num)
    have hr_lo : (9 / 10 : T.carrier) ≤ r := by linarith only [(abs_le.mp hr_bd).1, hsB_tiny]
    nlinarith only [htri, hvr2_d, hm1, hr_lo, hsB0]
  have hdiff : e₂.supportFn u - e₁.supportFn u = r * (1 - (e₂.northNorm e₁).supportFn v) := by
    have hnn_sf : ∀ e : ShapeEllipseU T,
        (e₂.northNorm e).supportFn v =
          (-(m11 * e₂.cx + m12 * e₂.cy)) * v.1 + (-(m22 * e₂.cy)) * v.2 + (1 / r) * e.supportFn u := fun e => by
      dsimp only [northNorm]; rw [e.affineMap_supportFn]
      congr 1
      have hmt : (m11 * v.1 + 0 * v.2, m12 * v.1 + m22 * v.2) = ((1 / r) * u.1, (1 / r) * u.2) := by
        ext <;> dsimp only [v, vr] <;> field_simp [hr_pos.ne', hm11_pos.ne', hm22_pos.ne'] <;> ring
      rw [hmt]
      simp only [supportFn, halfWidth, quadForm]
      have hq : e.s11 * ((1 / r) * u.1) ^ 2 + 2 * e.s12 * ((1 / r) * u.1) * ((1 / r) * u.2) + e.s22 * ((1 / r) * u.2) ^ 2 =
          (1 / r) ^ 2 * (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2) := by ring
      have hpos_r : 0 ≤ (1 / r) := (one_div_pos.mpr hr_pos).le
      have hq_nn : 0 ≤ e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2 := e.quadForm_nonneg T u
      have hsq_r : sqrtU T ((1 / r) ^ 2 * (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2)) =
          (1 / r) * sqrtU T (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2) := by
        have hsq1 := sqrtU_sq T (mul_nonneg (sq_nonneg (1 / r)) hq_nn)
        have hsq2 := sqrtU_sq T hq_nn
        have hmul : ((1 / r) * sqrtU T (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2)) ^ 2 =
            (1 / r) ^ 2 * (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2) := by rw [mul_pow, hsq2]
        nlinarith only [hsq1, hmul, sqrtU_nonneg T ((1 / r) ^ 2 * (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2)),
          mul_nonneg hpos_r (sqrtU_nonneg T (e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2))]
      rw [hq, hsq_r]; ring
    have hself : (e₂.northNorm e₂).supportFn v = 1 := by
      have h1 := (subset_iff_supportFn_le T (e₂.northNorm e₂) (unitDisk T)).mp (by rw [northNorm_self, unitDisk_toSet]) v
      have h2 := (subset_iff_supportFn_le T (unitDisk T) (e₂.northNorm e₂)).mp (by rw [northNorm_self, unitDisk_toSet]) v
      have hu1 : (unitDisk T).supportFn v = 1 := unitDisk_supportFn_of_unit hv_unit
      linarith
    have hs1 := hnn_sf e₁; have hs2 := hnn_sf e₂
    have hsub : 1 - (e₂.northNorm e₁).supportFn v = (1 / r) * (e₂.supportFn u - e₁.supportFn u) := by linarith only [hself, hs1, hs2]
    rw [hsub]; field_simp [hr_pos.ne']
  set lam := 1 / (m11 * r)
  have hlam_d : |lam - 1| ≤ 60 * sB := by
    have hpr_pos : 0 < m11 * r := mul_pos hm11_pos hr_pos
    have hpr_d : |m11 * r - 1| ≤ 50 * sB := by
      have hid : m11 * r - 1 = (m11 - 1) * r + (r - 1) := by ring
      rw [hid]
      have htri := abs_add_le ((m11 - 1) * r) (r - 1)
      rw [abs_mul, abs_of_pos hr_pos] at htri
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

/-- Small-angle inversion on `[-2, 2]`: if `|φ| ≤ 2` and `cosU T φ > 1 / 2`, then
`|φ| ≤ 2 * |sinU T φ|` and `|φ - sinU T φ| ≤ |φ| ^ 3` over every `T : UltraTree`. -/
lemma abs_sub_sinU_of_cosU_gt_half : (T : UltraTree) → ∀ φ : T.carrier,
    |φ| ≤ 2 → (1 / 2 : T.carrier) < cosU T φ →
    |φ| ≤ 2 * |sinU T φ| ∧ |φ - sinU T φ| ≤ |φ| ^ 3
  | .real, φ, hφ, hcos => by
      let x : ℝ := φ
      have hx2 : |x| ≤ 2 := hφ
      have hcos' : (1 / 2 : ℝ) < Real.cos x := hcos
      have hpi_gt : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
      have hax_lt : |x| < Real.pi / 3 := by
        by_contra hge; push Not at hge
        have hc_le : Real.cos |x| ≤ Real.cos (Real.pi / 3) :=
          Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨abs_nonneg x, by linarith⟩ hge
        rw [Real.cos_abs, Real.cos_pi_div_three] at hc_le
        linarith
      have hax_lt11 : |x| < 11 / 10 := by linarith [Real.pi_lt_d2]
      have hsub : |x - Real.sin x| ≤ |x| ^ 3 / 4 := by
        rcases le_total 0 x with h0 | h0
        · by_cases hz : x = 0
          · simp [hz]
          · have hpos : 0 < x := lt_of_le_of_ne h0 (Ne.symm hz)
            have hgt := Real.sin_gt_sub_cube hpos
            have hle_s := Real.sin_le h0
            rw [abs_of_nonneg (by linarith), abs_of_pos hpos]; nlinarith [pow_nonneg h0 3]
        · by_cases hz : x = 0
          · simp [hz]
          · have hneg : x < 0 := lt_of_le_of_ne h0 hz
            have hpos : 0 < -x := by linarith
            have hgt := Real.sin_gt_sub_cube hpos
            have hle_s := Real.sin_le hpos.le
            rw [Real.sin_neg] at hgt hle_s
            rw [abs_of_nonpos (by linarith), abs_of_neg hneg]; nlinarith [pow_nonneg hpos.le 3]
      have htri : |x| - |Real.sin x| ≤ |x - Real.sin x| := abs_sub_abs_le_abs_sub x (Real.sin x)
      have hcube : |x| ^ 3 / 4 ≤ (1 / 2 : ℝ) * |x| := by
        have hsq : |x| ^ 2 ≤ 2 := by nlinarith [abs_nonneg x]
        have : |x| ^ 3 = |x| ^ 2 * |x| := by ring
        nlinarith [abs_nonneg x]
      change |x| ≤ 2 * |Real.sin x| ∧ |x - Real.sin x| ≤ |x| ^ 3
      exact ⟨by linarith, le_trans hsub (div_le_self (pow_nonneg (abs_nonneg x) 3) (by norm_num))⟩
  | .ultra F U, φ, hφ, hcos => by
      obtain ⟨fφ, rfl⟩ := exists_mkU φ
      have hφ' : ∀ᶠ n in (U : Filter ℕ), |fφ n| ≤ (2 : (F n).carrier) := by simpa only [mkU_abs, mkU_ofNat, mkU_le_iff] using hφ
      have hcos' : ∀ᶠ n in (U : Filter ℕ), (1 / 2 : (F n).carrier) < cosU (F n) (fφ n) := by
        simpa only [mkU_one, mkU_ofNat, mkU_div, cosU_ultra, mkU_lt_iff] using hcos
      have hall := (hφ'.and hcos').mono fun n ⟨h1, h2⟩ => abs_sub_sinU_of_cosU_gt_half (F n) (fφ n) h1 h2
      constructor
      · simpa only [mkU_ofNat, mkU_abs, mkU_mul, sinU_ultra, mkU_le_iff] using hall.mono fun _ h => h.1
      · simpa only [mkU_abs, mkU_sub, mkU_pow, sinU_ultra, mkU_le_iff] using hall.mono fun _ h => h.2

/-- Canonical global minimizer `φ_min ∈ [-π/2, π/2]` of `φ ↦ e₂.supportTheta (π/2 + φ) - e₁.supportTheta (π/2 + φ)`
over every `T : UltraTree`. -/
noncomputable def phiMinU : (T : UltraTree) → ShapeEllipseU T → ShapeEllipseU T → T.carrier
  | .real, e₁, e₂ => by
      classical
      have hcont : ContinuousOn (fun φ : ℝ => e₂.toRealEllipse.supportFn (Real.cos (Real.pi / 2 + φ), Real.sin (Real.pi / 2 + φ)) -
          e₁.toRealEllipse.supportFn (Real.cos (Real.pi / 2 + φ), Real.sin (Real.pi / 2 + φ))) (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
        have h1 : ∀ e : ShapeEllipse, Continuous (fun φ : ℝ => e.supportFn (Real.cos (Real.pi / 2 + φ), Real.sin (Real.pi / 2 + φ))) := fun e => by
          unfold ShapeEllipse.supportFn ShapeEllipse.halfWidth
          fun_prop
        exact ((h1 e₂.toRealEllipse).sub (h1 e₁.toRealEllipse)).continuousOn
      have hne : (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)).Nonempty := ⟨0, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      exact Classical.choose (isCompact_Icc.exists_isMinOn hne hcont)
  | .ultra F U, e₁, e₂ =>
      let s₁ := Classical.choose (exists_mkEllipseU e₁)
      let s₂ := Classical.choose (exists_mkEllipseU e₂)
      mkU (U := U) (fun n => phiMinU (F n) (s₁ n) (s₂ n))

lemma phiMinU_spec : (T : UltraTree) → ∀ (e₁ e₂ : ShapeEllipseU T),
    -(piU T / 2) ≤ phiMinU T e₁ e₂ ∧ phiMinU T e₁ e₂ ≤ piU T / 2 ∧
    ∀ φ : T.carrier, -(piU T / 2) ≤ φ → φ ≤ piU T / 2 →
      npDiff e₁ e₂ (phiMinU T e₁ e₂) ≤ npDiff e₁ e₂ φ
  | .real, e₁, e₂ => by
      classical
      dsimp only [phiMinU, npDiff]
      have hcont : ContinuousOn (fun φ : ℝ => e₂.toRealEllipse.supportFn (Real.cos (Real.pi / 2 + φ), Real.sin (Real.pi / 2 + φ)) -
          e₁.toRealEllipse.supportFn (Real.cos (Real.pi / 2 + φ), Real.sin (Real.pi / 2 + φ))) (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
        have h1 : ∀ e : ShapeEllipse, Continuous (fun φ : ℝ => e.supportFn (Real.cos (Real.pi / 2 + φ), Real.sin (Real.pi / 2 + φ))) := fun e => by
          unfold ShapeEllipse.supportFn ShapeEllipse.halfWidth
          fun_prop
        exact ((h1 e₂.toRealEllipse).sub (h1 e₁.toRealEllipse)).continuousOn
      have hne : (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)).Nonempty := ⟨0, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hspec := Classical.choose_spec (isCompact_Icc.exists_isMinOn hne hcont)
      exact ⟨hspec.1.1, hspec.1.2, fun φ h1 h2 => hspec.2 ⟨h1, h2⟩⟩
  | .ultra F U, e₁, e₂ => by
      dsimp only [phiMinU]
      set s₁ := Classical.choose (exists_mkEllipseU e₁)
      set s₂ := Classical.choose (exists_mkEllipseU e₂)
      have hs₁ : e₁ = mkEllipseU (U := U) s₁ := (Classical.choose_spec (exists_mkEllipseU e₁)).symm
      have hs₂ : e₂ = mkEllipseU (U := U) s₂ := (Classical.choose_spec (exists_mkEllipseU e₂)).symm
      have hpi : piU (.ultra F U) / 2 = mkU (U := U) (fun n => piU (F n) / 2) := by
        simp only [piU, ofReal_ultra, mkU_ofNat, mkU_div]
      refine ⟨?_, ?_, ?_⟩
      · rw [hpi, mkU_neg, mkU_le_iff]; exact Filter.Eventually.of_forall fun n => (phiMinU_spec (F n) (s₁ n) (s₂ n)).1
      · rw [hpi, mkU_le_iff]; exact Filter.Eventually.of_forall fun n => (phiMinU_spec (F n) (s₁ n) (s₂ n)).2.1
      · intro φ h1 h2
        obtain ⟨fφ, rfl⟩ := exists_mkU φ
        rw [hpi, mkU_neg, mkU_le_iff] at h1
        rw [hpi, mkU_le_iff] at h2
        rw [hs₁, hs₂]
        unfold npDiff
        simp only [hpi, mkU_add, supportTheta_mkEllipseU, mkU_sub, mkU_le_iff]
        exact (h1.and h2).mono fun n ⟨hn1, hn2⟩ => (phiMinU_spec (F n) (s₁ n) (s₂ n)).2.2 (fφ n) hn1 hn2

/-- Global Lipschitz bound on `θ ↦ h_{e₂}(θ) - h_{e₁}(θ)` for near-disk `e₁ ⊆ e₂ ⊆ B²_T`:
`|f(θ + δ) - f(θ)| ≤ 300 * supportMaxDiff e₁ e₂ * |δ|` for every `θ` and `|δ| ≤ 1`. -/
lemma supportDiff_shift_le_of_nearDisk {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (sB : T.carrier)
    (hsB0 : 0 ≤ sB) (hsB : sB ≤ (1 / 100000 : T.carrier))
    (h12 : e₁.toSet ⊆ e₂.toSet) (h2B : e₂.toSet ⊆ unitDisk2DU T)
    (hn1 : e₁.nearDisk sB) (hn2 : e₂.nearDisk sB)
    (θ δ : T.carrier) (hδ : |δ| ≤ 1) :
    |(e₂.supportTheta (θ + δ) - e₁.supportTheta (θ + δ)) -
      (e₂.supportTheta θ - e₁.supportTheta θ)| ≤ 300 * supportMaxDiff e₁ e₂ * |δ| := by
  set c := θ - piU T / 2
  set r1 := rotNP e₁ c
  set r2 := rotNP e₂ c
  have h12' : r1.toSet ⊆ r2.toSet := (rotNP_subset_iff e₁ e₂ c).mpr h12
  have h2B' : r2.toSet ⊆ unitDisk2DU T := by
    rw [← rotNP_unitDisk (T := T) c]; exact (rotNP_subset_iff e₂ (unitDisk T) c).mpr (by rwa [unitDisk_toSet])
  have hn1' : r1.nearDisk sB := rotNP_nearDisk hn1 c
  have hn2' : r2.nearDisk sB := rotNP_nearDisk hn2 c
  have hΔ_eq : supportMaxDiff r1 r2 = supportMaxDiff e₁ e₂ := supportMaxDiff_rotNP e₁ e₂ c
  set Δ := supportMaxDiff r1 r2
  have hΔ0 : 0 ≤ Δ := supportMaxDiff_nonneg h12'
  have hderiv := lem_4_3_deriv_bounds r1 r2 sB hsB0 hsB h12' h2B' hn1' hn2'
  have hd2 := nearDisk_deriv4_le_scale r1 r2 sB hsB0 (by linarith) h12' h2B' hn1' hn2' (piU T / 2)
  have ha0_nn : 0 ≤ a0Edge r1 r2 := by rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T r1 r2).mp h12' (0, 1)]
  have ha0_le : a0Edge r1 r2 ≤ Δ := by
    rw [a0Edge_eq_supportFn]; exact le_supportMaxDiff_unit r1 r2 (u := (0, 1)) (by norm_num)
  have ha2_abs : |a2Edge r1 r2| ≤ (15 / 2 : T.carrier) * Δ := by
    have heq : r2.supportDeriv2 (piU T / 2) - r1.supportDeriv2 (piU T / 2) = 2 * a2Edge r1 r2 := by
      unfold a2Edge npDiff2; simp only [add_zero]; ring
    have h1 := hd2.1; rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2)] at h1; linarith
  have hsqrt_le : sqrtU T (Δ * (max 0 (a2Edge r1 r2) + sqrtU T (a0Edge r1 r2 * Δ))) ≤ 3 * Δ := by
    have hs1 : sqrtU T (a0Edge r1 r2 * Δ) ≤ Δ := by
      have hsq := sqrtU_sq T (mul_nonneg ha0_nn hΔ0)
      nlinarith only [ha0_le, hΔ0, hsq, sqrtU_nonneg T (a0Edge r1 r2 * Δ)]
    have hm : max 0 (a2Edge r1 r2) ≤ (15 / 2 : T.carrier) * Δ := max_le (by linarith only [hΔ0]) (abs_le.mp ha2_abs).2
    have hsq := sqrtU_sq T (mul_nonneg hΔ0 (add_nonneg (le_max_left (0 : T.carrier) (a2Edge r1 r2)) (sqrtU_nonneg T (a0Edge r1 r2 * Δ))))
    nlinarith only [hs1, hm, hΔ0, hsq, sqrtU_nonneg T (Δ * (max 0 (a2Edge r1 r2) + sqrtU T (a0Edge r1 r2 * Δ)))]
  have ha1_abs : |a1Edge r1 r2| ≤ 75 * Δ := by
    have h1 := hderiv.2.1
    have hs_le : sqrtU T (a0Edge r1 r2 * (max 0 (a2Edge r1 r2) + sqrtU T (a0Edge r1 r2 * Δ))) ≤
        sqrtU T (Δ * (max 0 (a2Edge r1 r2) + sqrtU T (a0Edge r1 r2 * Δ))) :=
      sqrtU_le_sqrtU T (mul_le_mul_of_nonneg_right ha0_le (add_nonneg (le_max_left _ _) (sqrtU_nonneg _ _)))
    linarith only [h1, hs_le, hsqrt_le]
  have hf3_abs : |npDiff3 r1 r2 0| ≤ 1200 * Δ := by linarith only [hderiv.2.2, hsqrt_le]
  have htay := taylor4_boundsU T r1 r2 (a := piU T / 2 - 1) (b := piU T / 2 + 1) (M := 120 * Δ)
    (fun t _ _ => (nearDisk_deriv4_le_scale r1 r2 sB hsB0 (by linarith) h12' h2B' hn1' hn2' t).2)
    (θ₁ := piU T / 2) (θ₂ := piU T / 2 + δ) (by linarith) (by linarith)
    (by linarith [(abs_le.mp hδ).1]) (by linarith [(abs_le.mp hδ).2])
  dsimp only at htay
  have hsub_eq : piU T / 2 + δ - piU T / 2 = δ := by ring
  rw [hsub_eq] at htay
  have hrot1 : r2.supportTheta (piU T / 2 + δ) - r1.supportTheta (piU T / 2 + δ) =
      e₂.supportTheta (θ + δ) - e₁.supportTheta (θ + δ) := by
    rw [rotNP_supportTheta, rotNP_supportTheta]
    have : piU T / 2 + δ + c = θ + δ := by dsimp only [c]; ring
    rw [this]
  have hrot0 : r2.supportTheta (piU T / 2) - r1.supportTheta (piU T / 2) =
      e₂.supportTheta θ - e₁.supportTheta θ := by
    rw [rotNP_supportTheta, rotNP_supportTheta]
    have : piU T / 2 + c = θ := by dsimp only [c]; ring
    rw [this]
  rw [hrot1, hrot0] at htay
  have hd2_le : |δ| ^ 2 ≤ |δ| := by nlinarith only [hδ, abs_nonneg δ]
  have hd3_le : |δ| ^ 3 ≤ |δ| := by nlinarith only [hδ, hd2_le, abs_nonneg δ]
  have hd4_le : |δ| ^ 4 ≤ |δ| := by nlinarith only [hδ, hd3_le, abs_nonneg δ]
  have hf1_eq : r2.supportDeriv1 (piU T / 2) - r1.supportDeriv1 (piU T / 2) = a1Edge r1 r2 := by
    unfold a1Edge npDiff1; simp only [add_zero]
  have hf2_eq : (r2.supportDeriv2 (piU T / 2) - r1.supportDeriv2 (piU T / 2)) / 2 = a2Edge r1 r2 := by
    unfold a2Edge npDiff2; simp only [add_zero]
  have hf3_eq : r2.supportDeriv3 (piU T / 2) - r1.supportDeriv3 (piU T / 2) = npDiff3 r1 r2 0 := by
    unfold npDiff3; simp only [add_zero]
  rw [hf1_eq, hf2_eq, hf3_eq] at htay
  have htri : |(e₂.supportTheta (θ + δ) - e₁.supportTheta (θ + δ)) - (e₂.supportTheta θ - e₁.supportTheta θ)| ≤
      |a1Edge r1 r2 * δ + a2Edge r1 r2 * δ ^ 2 + npDiff3 r1 r2 0 / 6 * δ ^ 3| + 120 * Δ / 24 * δ ^ 4 := by
    have h1 := abs_sub_abs_le_abs_sub ((e₂.supportTheta (θ + δ) - e₁.supportTheta (θ + δ)) - (e₂.supportTheta θ - e₁.supportTheta θ))
      (a1Edge r1 r2 * δ + a2Edge r1 r2 * δ ^ 2 + npDiff3 r1 r2 0 / 6 * δ ^ 3)
    have h2 : (e₂.supportTheta (θ + δ) - e₁.supportTheta (θ + δ)) - (e₂.supportTheta θ - e₁.supportTheta θ) -
        (a1Edge r1 r2 * δ + a2Edge r1 r2 * δ ^ 2 + npDiff3 r1 r2 0 / 6 * δ ^ 3) =
        (e₂.supportTheta (θ + δ) - e₁.supportTheta (θ + δ)) -
        ((e₂.supportTheta θ - e₁.supportTheta θ) + a1Edge r1 r2 * δ + a2Edge r1 r2 * δ ^ 2 + npDiff3 r1 r2 0 / 6 * δ ^ 3) := by ring
    rw [h2] at h1; linarith only [h1, htay]
  have hsum : |a1Edge r1 r2 * δ + a2Edge r1 r2 * δ ^ 2 + npDiff3 r1 r2 0 / 6 * δ ^ 3| ≤
      75 * Δ * |δ| + (15 / 2 : T.carrier) * Δ * |δ| ^ 2 + 200 * Δ * |δ| ^ 3 := by
    have h1 := abs_add_le (a1Edge r1 r2 * δ + a2Edge r1 r2 * δ ^ 2) (npDiff3 r1 r2 0 / 6 * δ ^ 3)
    have h2 := abs_add_le (a1Edge r1 r2 * δ) (a2Edge r1 r2 * δ ^ 2)
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : T.carrier) < 6), abs_pow] at h1
    rw [abs_mul, abs_mul, abs_pow] at h2
    have hm1 := mul_le_mul_of_nonneg_right ha1_abs (abs_nonneg δ)
    have hm2 := mul_le_mul_of_nonneg_right ha2_abs (sq_nonneg |δ|)
    have hm3 := mul_le_mul_of_nonneg_right (show |npDiff3 r1 r2 0| / 6 ≤ 200 * Δ by linarith only [hf3_abs]) (pow_nonneg (abs_nonneg δ) 3)
    linarith only [h1, h2, hm1, hm2, hm3]
  have hpow4 : δ ^ 4 = |δ| ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  rw [hpow4] at htri
  rw [← hΔ_eq]
  nlinarith only [htri, hsum, hd2_le, hd3_le, hd4_le, hΔ0, abs_nonneg δ]

/-- Universal balanced-box north-pole refutation (Appendix C Subcase 2b):
refutes `r_G ≳ 1` (unboosted), `p_1 = (0, +1)` (boosted), AND `p_1 = (0, -1)` (boosted + `R_π`)
in one stroke! -/
lemma stage2_balanced_pole_refute {T : UltraTree} {M m1 : ℕ}
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    (hm1 : 4 ≤ m1) (hM : 2 * m1 + 4 ≤ M)
    (hom : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E x a).toSet ⊆ (E y b).toSet)
    (hdisk : ∀ z, (E z true).toSet ⊆ unitDisk2DU T)
    {sB : T.carrier} (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (hnd : ∀ z, (E z true).nearDisk sB)
    {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hbal : ∀ (B : Fin 3 → Fin m1 → Fin M), (∀ j, StrictMono (B j)) →
      M2Box (by omega : 1 ≤ m1) E B ≤
        ofReal T C0 * (A0Box (by omega : 1 ≤ m1) E B +
          sqrtU T (a4Box (by omega : 1 ≤ m1) E B * A0Box (by omega : 1 ≤ m1) E B)))
    {kStar : Fin 3} {Ch : ℝ} {isGrow : Bool}
    (hCh : 10 ^ 12 * (1 + C0) ^ 2 ≤ Ch)
    (hlex0 : IsLexFactor T M (fun z => (E z true).supportFn (0, 1)) kStar 1 Ch isGrow)
    (hlex4 : IsLexFactor T M (fun z => (E z true).supportFn (0, -1)) kStar 1 Ch isGrow)
    (hwit_north : ∀ (y z : Fin 3 → Fin M) (u : T.carrier × T.carrier),
      u.1 ^ 2 + u.2 ^ 2 = 1 → (E z true).supportFn u < (E y false).supportFn u →
      0 < 1 + u.2 ∧ IsInfinitesimal (u.1 / (1 + u.2)) ∧
      ∀ (p q : Fin 3 → Fin M), p ≤ q → (p kStar).1 < (q kStar).1 →
        (1 ≤ (p kStar).1 ∧ (q kStar).1 + 1 < M) →
        (u.1 / (1 + u.2)) ^ 4 * ((E q true).supportFn (0, -1) - (E p true).supportFn (0, -1)) ≤
          (1 / (10 ^ 12 * (1 + ofReal T C0) ^ 2) : T.carrier) *
            ((E q true).supportFn (0, 1) - (E p true).supportFn (0, 1))) :
    False := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 kStar
  let E' : (Fin 3 → Fin M) → Bool → ShapeEllipseU T := fun x b => E (fun j => x (σ j)) b
  have hmono' : ∀ x y, x ≤ y → (E' x true).toSet ⊆ (E' y true).toSet := fun x y hxy =>
    (hom _ _ true true).mp ⟨fun j => hxy (σ j), Or.inr rfl⟩
  have hmon0 : ∀ x y, x ≤ y → (E' x true).supportFn (0, 1) ≤ (E' y true).supportFn (0, 1) := fun x y hxy =>
    (subset_iff_supportFn_le T _ _).mp (hmono' x y hxy) (0, 1)
  have hmon4 : ∀ x y, x ≤ y → (E' x true).supportFn (0, -1) ≤ (E' y true).supportFn (0, -1) := fun x y hxy =>
    (subset_iff_supportFn_le T _ _).mp (hmono' x y hxy) (0, -1)
  have hm1_pos : 1 ≤ m1 := by omega
  have hbal' : ∀ (B : Fin 3 → Fin m1 → Fin M), (∀ j, StrictMono (B j)) →
      M2Box hm1_pos E' B ≤ ofReal T C0 * (A0Box hm1_pos E' B + sqrtU T (a4Box hm1_pos E' B * A0Box hm1_pos E' B)) := by
    intro B hB
    let Bσ : Fin 3 → Fin m1 → Fin M := fun j => B (σ j)
    have hBσ : ∀ j, StrictMono (Bσ j) := fun j => hB (σ j)
    have hA0 : A0Box hm1_pos E' B = A0Box hm1_pos E Bσ := by
      apply le_antisymm <;> refine Finset.sup'_le _ _ fun z _ => ?_
      · simpa [boxNorthNorm, E', Bσ] using le_A0Box hm1_pos E Bσ (fun j => z (σ j))
      · simpa [boxNorthNorm, E', Bσ] using le_A0Box hm1_pos E' B (fun j => z (σ.symm j))
    have hM2 : M2Box hm1_pos E' B = M2Box hm1_pos E Bσ := by
      apply le_antisymm <;> refine Finset.sup'_le _ _ fun z _ => ?_
      · simpa [boxNorthNorm, E', Bσ] using le_M2Box hm1_pos E Bσ (fun j => z (σ j))
      · simpa [boxNorthNorm, E', Bσ] using le_M2Box hm1_pos E' B (fun j => z (σ.symm j))
    have ha4 : a4Box hm1_pos E' B = a4Box hm1_pos E Bσ := by
      apply le_antisymm <;> refine Finset.sup'_le _ _ fun z _ => ?_
      · simpa [boxNorthNorm, E', Bσ] using le_a4Box hm1_pos E Bσ (fun j => z (σ j))
      · simpa [boxNorthNorm, E', Bσ] using le_a4Box hm1_pos E' B (fun j => z (σ.symm j))
    rw [hA0, hM2, ha4]; exact hbal Bσ hBσ
  have hlex0' : IsLexFactor T M (fun z => (E' z true).supportFn (0, 1)) 0 1 Ch isGrow := by
    simpa [σ, E'] using hlex0.permute σ
  have hlex4' : IsLexFactor T M (fun z => (E' z true).supportFn (0, -1)) 0 1 Ch isGrow := by
    simpa [σ, E'] using hlex4.permute σ
  have hCh1000 : 1000 ≤ Ch := by nlinarith
  have hC0_nn : (0 : T.carrier) ≤ ofReal T C0 := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hC0
  have hCh_T : 10 ^ 12 * (1 + ofReal T C0) ^ 2 ≤ ofReal T Ch := by
    have h := (ofReal_le_iff T).mpr hCh
    rwa [map_mul, map_pow, map_ofNat, map_pow, map_add, map_one] at h
  have hB3_sep : ∀ (B3 : Fin 3 → Fin m1 → Fin M) (hB3 : ∀ j, StrictMono (B3 j))
      (x y : Fin 3 → Fin M), x ≤ y → (x 0).1 < (y 0).1 →
      (if isGrow then 0 < (B3 0 ⟨0, by omega⟩).1 else (B3 0 ⟨m1 - 1, by omega⟩).1 + 1 < M) →
      (if isGrow then (B3 0 ⟨m1 - 1, by omega⟩).1 + 1 ≤ (y 0).1 else (x 0).1 + 1 ≤ (B3 0 ⟨0, by omega⟩).1) →
      10 ^ 11 * (1 + ofReal T C0) ^ 2 * A0Box hm1_pos E' B3 ≤ (E' y true).supportFn (0, 1) - (E' x true).supportFn (0, 1) ∧
      10 ^ 11 * (1 + ofReal T C0) ^ 2 * a4Box hm1_pos E' B3 ≤ (E' y true).supportFn (0, -1) - (E' x true).supportFn (0, -1) := by
    intro B3 hB3 x y hxy hlt hmgn hsep
    have hCh_ge : 10 ^ 11 * (1 + ofReal T C0) ^ 2 * (63 / 10 : T.carrier) ≤ ofReal T Ch := by
      have : (1 : T.carrier) ≤ (1 + ofReal T C0) ^ 2 := by nlinarith only [hC0_nn]
      nlinarith only [hCh_T, this]
    have hsp := box_A0_a4_le_of_span hm1_pos hB3 hmono' (fun _ => hdisk _) hsB0 hsB_inf (fun _ => hnd _)
    have hc0 := (lex_monotone_box_span_compare hCh1000 hlex0' hmon0 x y
      (fun j => B3 j ⟨0, by omega⟩) (fun j => B3 j ⟨m1 - 1, by omega⟩) hxy hlt (fun j => (hB3 j).monotone (by simp [Fin.le_def])) hmgn).2.2 1 le_rfl hsep
    have hc4 := (lex_monotone_box_span_compare hCh1000 hlex4' hmon4 x y
      (fun j => B3 j ⟨0, by omega⟩) (fun j => B3 j ⟨m1 - 1, by omega⟩) hxy hlt (fun j => (hB3 j).monotone (by simp [Fin.le_def])) hmgn).2.2 1 le_rfl hsep
    rw [pow_one] at hc0 hc4
    have hs0_nn : 0 ≤ (E' (fun j => B3 j ⟨m1 - 1, by omega⟩) true).supportFn (0, 1) - (E' (fun j => B3 j ⟨0, by omega⟩) true).supportFn (0, 1) :=
      sub_nonneg.mpr (hmon0 _ _ fun j => (hB3 j).monotone (by simp [Fin.le_def]))
    have hs4_nn : 0 ≤ (E' (fun j => B3 j ⟨m1 - 1, by omega⟩) true).supportFn (0, -1) - (E' (fun j => B3 j ⟨0, by omega⟩) true).supportFn (0, -1) :=
      sub_nonneg.mpr (hmon4 _ _ fun j => (hB3 j).monotone (by simp [Fin.le_def]))
    constructor
    · linarith only [mul_le_mul_of_nonneg_right hCh_ge hs0_nn, mul_le_mul_of_nonneg_left hsp.1 (by positivity : (0 : T.carrier) ≤ 10 ^ 11 * (1 + ofReal T C0) ^ 2), hc0]
    · linarith only [mul_le_mul_of_nonneg_right hCh_ge hs4_nn, mul_le_mul_of_nonneg_left hsp.2 (by positivity : (0 : T.carrier) ≤ 10 ^ 11 * (1 + ofReal T C0) ^ 2), hc4]
  have hB_al : ∀ (B : Fin 3 → Fin m1 → Fin M) (hB : ∀ j, StrictMono (B j))
      (a b : Fin 3 → Fin m1), a ≤ b → (B 0 (a 0)).1 < (B 0 (b 0)).1 →
      (if isGrow then 0 < (B 0 ⟨0, by omega⟩).1 else (B 0 ⟨m1 - 1, by omega⟩).1 + 1 < M) →
      (if isGrow then (fun j => B j ⟨m1 - 1, by omega⟩) ≤ (fun j => B j (b j))
       else (fun j => B j (a j)) ≤ (fun j => B j ⟨0, by omega⟩)) →
      0 < (E' (fun j => B j (b j)) true).supportFn (0, 1) - (E' (fun j => B j (a j)) true).supportFn (0, 1) ∧
      A0Box hm1_pos E' B ≤ 3 * ((E' (fun j => B j (b j)) true).supportFn (0, 1) - (E' (fun j => B j (a j)) true).supportFn (0, 1)) ∧
      a4Box hm1_pos E' B ≤ 3 * ((E' (fun j => B j (b j)) true).supportFn (0, -1) - (E' (fun j => B j (a j)) true).supportFn (0, -1)) := by
    intro B hB a b hab hlt hmgn hal
    have hsp := box_A0_a4_le_of_span hm1_pos hB hmono' (fun _ => hdisk _) hsB0 hsB_inf (fun _ => hnd _)
    have hc0 := lex_monotone_box_span_compare hCh1000 hlex0' hmon0 (fun j => B j (a j)) (fun j => B j (b j))
      (fun j => B j ⟨0, by omega⟩) (fun j => B j ⟨m1 - 1, by omega⟩)
      (fun j => (hB j).monotone (hab j)) hlt (fun j => (hB j).monotone (by simp [Fin.le_def])) hmgn
    have hc4 := lex_monotone_box_span_compare hCh1000 hlex4' hmon4 (fun j => B j (a j)) (fun j => B j (b j))
      (fun j => B j ⟨0, by omega⟩) (fun j => B j ⟨m1 - 1, by omega⟩)
      (fun j => (hB j).monotone (hab j)) hlt (fun j => (hB j).monotone (by simp [Fin.le_def])) hmgn
    exact ⟨hc0.1, by nlinarith only [hsp.1, hc0.2.1 hal, hc0.1], by nlinarith only [hsp.2, hc4.2.1 hal, hc4.1]⟩
  have hclose : ∀ (B1 B3 : Fin 3 → Fin m1 → Fin M) (hB1 : ∀ j, StrictMono (B1 j)) (hB3 : ∀ j, StrictMono (B3 j))
      (a1 b1 a3 b3 : Fin 3 → Fin m1) (y z : Fin 3 → Fin M),
      a1 ≤ b1 → a3 ≤ b3 → ¬(y ≤ z) →
      (B1 0 (a1 0)).1 < (B1 0 (b1 0)).1 →
      1 ≤ (B1 0 (a1 0)).1 ∧ (B1 0 (b1 0)).1 + 1 < M →
      (if isGrow then 0 < (B1 0 ⟨0, by omega⟩).1 else (B1 0 ⟨m1 - 1, by omega⟩).1 + 1 < M) →
      (if isGrow then (fun j => B1 j ⟨m1 - 1, by omega⟩) ≤ (fun j => B1 j (b1 j))
       else (fun j => B1 j (a1 j)) ≤ (fun j => B1 j ⟨0, by omega⟩)) →
      (if isGrow then 0 < (B3 0 ⟨0, by omega⟩).1 else (B3 0 ⟨m1 - 1, by omega⟩).1 + 1 < M) →
      (if isGrow then (B3 0 ⟨m1 - 1, by omega⟩).1 + 1 ≤ (B1 0 (b1 0)).1 else (B1 0 (a1 0)).1 + 1 ≤ (B3 0 ⟨0, by omega⟩).1) →
      (∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
        ((E' (fun j => B1 j (b1 j)) true).supportFn u - (E' (fun j => B1 j (a1 j)) true).supportFn u) -
        ((E' (fun j => B3 j (b3 j)) true).supportFn u - (E' (fun j => B3 j (a3 j)) true).supportFn u) ≤
        (E' z true).supportFn u - (E' y true).supportFn u) →
      False := by
    intro B1 B3 hB1 hB3 a1 b1 a3 b3 y z h1 h3 hnot hlt1 hmgn_e hmgn1 hal1 hmgn3 hsep3 hdom
    have hnsub : ¬((E' y false).toSet ⊆ (E' z true).toSet) := fun hsub =>
      hnot fun j => by
        have h := ((hom _ _ false true).mpr hsub).1 (σ j)
        simpa [σ] using h
    rw [subset_iff_supportTheta_le] at hnsub; push Not at hnsub
    rcases hnsub with ⟨θw, hθw⟩
    set u := (cosU T θw, sinU T θw)
    have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := cosU_sq_add_sinU_sq T θw
    obtain ⟨hsouth, hw_inf, hw_rat⟩ := hwit_north (fun j => y (σ j)) (fun j => z (σ j)) u hu hθw
    set w := u.1 / (1 + u.2)
    have hP1_p := hB_al B1 hB1 a1 b1 h1 hlt1 hmgn1 hal1
    have hB3_p := hB3_sep B3 hB3 (fun j => B1 j (a1 j)) (fun j => B1 j (b1 j))
      (fun j => (hB1 j).monotone (h1 j)) hlt1 hmgn3 hsep3
    have hw_p1 := hw_rat (fun j => B1 (σ j) (a1 (σ j))) (fun j => B1 (σ j) (b1 (σ j)))
      (fun j => (hB1 (σ j)).monotone (h1 (σ j)))
      (by simpa [σ] using hlt1)
      (by simpa [σ] using hmgn_e)
    set q0 := (E' (fun j => B1 j (b1 j)) true).supportFn (0, 1) - (E' (fun j => B1 j (a1 j)) true).supportFn (0, 1)
    set q4 := (E' (fun j => B1 j (b1 j)) true).supportFn (0, -1) - (E' (fun j => B1 j (a1 j)) true).supportFn (0, -1)
    have hq0_pos : 0 < q0 := hP1_p.1
    have hC01_pos : (0 : T.carrier) < 1 + ofReal T C0 := by linarith only [hC0_nn]
    have hw_q4 : w ^ 4 * q4 ≤ (1 / (10 ^ 12 * (1 + ofReal T C0) ^ 2) : T.carrier) * q0 := hw_p1
    have hne_s : u ≠ (0, -1) := fun h => by rw [h] at hsouth; norm_num at hsouth
    have hu_eq : uStereoU T w = u := (uStereoU_eq_of_ne_south hu hne_s).2
    set C0n : ℕ := Nat.ceil C0
    have hC0_le_n : ofReal T C0 ≤ ofReal T (C0n : ℝ) := (ofReal_le_iff T).mpr (Nat.le_ceil C0)
    have h1pCn_le : 1 + ofReal T (C0n : ℝ) ≤ 2 * (1 + ofReal T C0) := by
      have hR : (1 : ℝ) + (C0n : ℝ) ≤ 2 * (1 + C0) := by
        have hlt := Nat.ceil_lt_add_one hC0
        linarith
      have hT := (ofReal_le_iff T).mpr hR
      rwa [map_add, map_one, map_mul, map_ofNat, map_add, map_one] at hT
    have hbal_n : ∀ (B : Fin 3 → Fin m1 → Fin M), (∀ j, StrictMono (B j)) →
        M2Box hm1_pos E' B ≤ ofReal T (C0n : ℝ) * (A0Box hm1_pos E' B + sqrtU T (a4Box hm1_pos E' B * A0Box hm1_pos E' B)) :=
      fun B hB => le_trans (hbal' B hB) (mul_le_mul_of_nonneg_right hC0_le_n (add_nonneg (A0Box_nonneg hm1_pos hmono' B hB) (sqrtU_nonneg _ _)))
    have hw_a4B1' : 10 ^ 10 * (1 + ofReal T (C0n : ℝ)) ^ 2 * (a4Box hm1_pos E' B1 * w ^ 4) ≤ q0 := by
      have hm := mul_le_mul_of_nonneg_right hP1_p.2.2 (show 0 ≤ w ^ 4 by positivity)
      have h1' : (3 : T.carrier) * (w ^ 4 * q4) ≤ (3 / (10 ^ 12 * (1 + ofReal T C0) ^ 2) : T.carrier) * q0 := by
        have := mul_le_mul_of_nonneg_left hw_q4 (by norm_num : (0 : T.carrier) ≤ 3)
        linarith only [this, show (3 : T.carrier) * ((1 / (10 ^ 12 * (1 + ofReal T C0) ^ 2) : T.carrier) * q0) =
          (3 / (10 ^ 12 * (1 + ofReal T C0) ^ 2) : T.carrier) * q0 by ring]
      have h2' : a4Box hm1_pos E' B1 * w ^ 4 ≤ (3 / (10 ^ 12 * (1 + ofReal T C0) ^ 2) : T.carrier) * q0 := by
        linarith only [hm, h1', show q4 * w ^ 4 = w ^ 4 * q4 by ring]
      have hsq_Cn : (1 + ofReal T (C0n : ℝ)) ^ 2 ≤ 4 * (1 + ofReal T C0) ^ 2 := by
        have hCn_nn : (0 : T.carrier) ≤ 1 + ofReal T (C0n : ℝ) := by linarith only [hC0_nn, hC0_le_n]
        nlinarith only [h1pCn_le, hCn_nn, hC01_pos]
      have h3' := mul_le_mul_of_nonneg_left h2' (by positivity : (0 : T.carrier) ≤ 10 ^ 10 * (1 + ofReal T (C0n : ℝ)) ^ 2)
      have h4' : 10 ^ 10 * (1 + ofReal T (C0n : ℝ)) ^ 2 * ((3 / (10 ^ 12 * (1 + ofReal T C0) ^ 2) : T.carrier) * q0) ≤
          10 ^ 10 * (4 * (1 + ofReal T C0) ^ 2) * ((3 / (10 ^ 12 * (1 + ofReal T C0) ^ 2) : T.carrier) * q0) := by
        have hpos_r : 0 ≤ (3 / (10 ^ 12 * (1 + ofReal T C0) ^ 2) : T.carrier) * q0 := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_Cn (by positivity)) hpos_r
      have hsimp : 10 ^ 10 * (4 * (1 + ofReal T C0) ^ 2) * ((3 / (10 ^ 12 * (1 + ofReal T C0) ^ 2) : T.carrier) * q0) = (12 / 100 : T.carrier) * q0 := by
        field_simp [hC01_pos.ne']; ring
      linarith only [h3', h4', hsimp, hq0_pos]
    have hP1_lo := (balanced_edge_lower_zones hm1_pos hB1 hmono' (fun _ => hdisk _) hsB0 hsB_inf (fun _ => hnd _)
      (hbal_n B1 hB1) h1 hw_inf).1 hP1_p.2.1 hw_a4B1'
    have hP3_hi_n := balanced_edge_upper hm1_pos hB3 hmono' (fun _ => hdisk _) hsB0 hsB_inf (fun _ => hnd _)
      (hbal_n B3 hB3) h3 hw_inf
    rw [hu_eq] at hP1_lo hP3_hi_n
    have hA0B3_nn : 0 ≤ A0Box hm1_pos E' B3 := A0Box_nonneg hm1_pos hmono' B3 hB3
    have ha4B3_nn : 0 ≤ a4Box hm1_pos E' B3 := a4Box_nonneg hm1_pos hmono' B3 hB3
    have hP3_hi : (E' (fun j => B3 j (b3 j)) true).supportFn u - (E' (fun j => B3 j (a3 j)) true).supportFn u ≤
        80 * (1 + ofReal T C0) * (A0Box hm1_pos E' B3 + a4Box hm1_pos E' B3 * w ^ 4) := by
      have hm := mul_le_mul_of_nonneg_right h1pCn_le (add_nonneg hA0B3_nn (mul_nonneg ha4B3_nn (show 0 ≤ w ^ 4 by positivity)))
      linarith only [hP3_hi_n, hm,
        show 40 * (1 + ofReal T (C0n : ℝ)) * (A0Box hm1_pos E' B3 + a4Box hm1_pos E' B3 * w ^ 4) =
          40 * ((1 + ofReal T (C0n : ℝ)) * (A0Box hm1_pos E' B3 + a4Box hm1_pos E' B3 * w ^ 4)) by ring,
        show 80 * (1 + ofReal T C0) * (A0Box hm1_pos E' B3 + a4Box hm1_pos E' B3 * w ^ 4) =
          40 * (2 * (1 + ofReal T C0) * (A0Box hm1_pos E' B3 + a4Box hm1_pos E' B3 * w ^ 4)) by ring]
    have hA0B3_le : 80 * (1 + ofReal T C0) * A0Box hm1_pos E' B3 ≤ (1 / 10 : T.carrier) * q0 := by
      have hfac : 80 * (1 + ofReal T C0) ≤ (1 / 10 : T.carrier) * (10 ^ 11 * (1 + ofReal T C0) ^ 2) := by
        nlinarith only [hC0_nn]
      exact le_trans (mul_le_mul_of_nonneg_right hfac hA0B3_nn) (by linarith only [hB3_p.1])
    have ha4B3_le : 80 * (1 + ofReal T C0) * (a4Box hm1_pos E' B3 * w ^ 4) ≤ (1 / 10 : T.carrier) * q0 := by
      have hm := mul_le_mul_of_nonneg_right hB3_p.2 (show 0 ≤ w ^ 4 by positivity)
      have ha4_w : a4Box hm1_pos E' B3 * w ^ 4 ≤ q4 * w ^ 4 := by
        have hge1 : (1 : T.carrier) ≤ 10 ^ 11 * (1 + ofReal T C0) ^ 2 := by nlinarith only [hC0_nn]
        have := mul_le_mul_of_nonneg_right hge1 (mul_nonneg ha4B3_nn (show 0 ≤ w ^ 4 by positivity))
        linarith only [hm, this]
      have hfac : 80 * (1 + ofReal T C0) * (1 / (10 ^ 12 * (1 + ofReal T C0) ^ 2) : T.carrier) ≤ 1 / 10 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hC0_nn]
      have h1' : 80 * (1 + ofReal T C0) * (a4Box hm1_pos E' B3 * w ^ 4) ≤
          80 * (1 + ofReal T C0) * ((1 / (10 ^ 12 * (1 + ofReal T C0) ^ 2) : T.carrier) * q0) :=
        mul_le_mul_of_nonneg_left (le_trans ha4_w (by linarith only [hw_q4])) (by positivity)
      have h2' := mul_le_mul_of_nonneg_right hfac hq0_pos.le
      linarith only [h1', h2', show 80 * (1 + ofReal T C0) * ((1 / (10 ^ 12 * (1 + ofReal T C0) ^ 2) : T.carrier) * q0) =
        80 * (1 + ofReal T C0) * (1 / (10 ^ 12 * (1 + ofReal T C0) ^ 2) : T.carrier) * q0 by ring]
    have hAB_y : (E' y false).supportFn u ≤ (E' y true).supportFn u :=
      (subset_iff_supportFn_le T _ _).mp ((hom (fun j => y (σ j)) (fun j => y (σ j)) false true).mp ⟨le_rfl, Or.inl rfl⟩) u
    have hθw' : (E' z true).supportFn u < (E' y false).supportFn u := hθw
    change (3 / 4 : T.carrier) * q0 ≤ _ at hP1_lo
    rw [mul_add] at hP3_hi
    have hd := hdom u hu
    linarith only [hd, hP1_lo, hP3_hi, hA0B3_le, ha4B3_le, hq0_pos, hθw', hAB_y]
  cases hG : isGrow
  · let B1 : Fin 3 → Fin m1 → Fin M := fun j i =>
      match j with
      | ⟨0, _⟩ => if i.1 = 0 then ⟨1, by omega⟩ else ⟨2 + i.1, by omega⟩
      | ⟨1, _⟩ => ⟨m1 + 3 + i.1, by omega⟩
      | ⟨2, _⟩ => ⟨m1 + 3 + i.1, by omega⟩
    let B3 : Fin 3 → Fin m1 → Fin M := fun j i =>
      match j with
      | ⟨0, _⟩ => ⟨m1 + 3 + i.1, by omega⟩
      | ⟨1, _⟩ => ⟨m1 + 3 + i.1, by omega⟩
      | ⟨2, _⟩ => ⟨m1 + 2 + i.1, by omega⟩
    have hB1 : ∀ j, StrictMono (B1 j) := fun j a b h => by
      fin_cases j
      · dsimp only [B1]; split_ifs <;> (simp only [Fin.lt_def] at h ⊢; omega)
      · simp only [B1, Fin.lt_def] at h ⊢; omega
      · simp only [B1, Fin.lt_def] at h ⊢; omega
    have hB3 : ∀ j, StrictMono (B3 j) := fun j a b h => by fin_cases j <;> (simp only [B3, Fin.lt_def] at h ⊢; omega)
    let a1 : Fin 3 → Fin m1 := fun _ => ⟨0, by omega⟩
    let b1 : Fin 3 → Fin m1 := ![⟨m1 - 1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
    let a3 : Fin 3 → Fin m1 := ![⟨m1 - 1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
    let b3 : Fin 3 → Fin m1 := ![⟨m1 - 1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩]
    refine hclose B1 B3 hB1 hB3 a1 b1 a3 b3 (fun j => B1 j (a1 j)) (fun j => B3 j (a3 j))
      (fun j => by fin_cases j <;> simp [a1, b1, Fin.le_def])
      (fun j => by fin_cases j <;> simp [a3, b3, Fin.le_def])
      (fun hle => by have h := hle 2; simp [B1, B3, a1, a3, Fin.le_def] at h)
      (by simp [B1, a1, b1]; split_ifs <;> (try dsimp only; try omega))
      (by simp [B1, a1, b1]; split_ifs <;> (try dsimp only; try omega))
      (by simp [hG, B1]; split_ifs <;> (try dsimp only; try omega))
      (by simp only [hG, Bool.false_eq_true, ↓reduceIte]; intro j; exact le_rfl)
      (by simp [hG, B3]; omega)
      (by simp [hG, B1, B3, a1])
      (fun u _ => by
        have hP2_le : (fun j => B1 j (b1 j)) ≤ fun j => B3 j (b3 j) := fun j => by
          fin_cases j
          · simp [B1, B3, b1, b3, Fin.le_def]; split_ifs <;> (dsimp only; omega)
          · simp [B1, B3, b1, b3, Fin.le_def]
          · simp [B1, B3, b1, b3, Fin.le_def]
        have hP2_nn := (subset_iff_supportFn_le T _ _).mp (hmono' _ _ hP2_le) u
        linarith)
  · let B1 : Fin 3 → Fin m1 → Fin M := fun j i =>
      match j with
      | ⟨0, _⟩ => if i.1 = 0 then ⟨1, by omega⟩ else ⟨3 + i.1, by omega⟩
      | ⟨1, _⟩ => ⟨1 + i.1, by omega⟩
      | ⟨2, _⟩ => ⟨1 + i.1, by omega⟩
    let B3 : Fin 3 → Fin m1 → Fin M := fun j i =>
      match j with
      | ⟨0, _⟩ => ⟨1 + i.1, by omega⟩
      | ⟨1, _⟩ => ⟨1 + i.1, by omega⟩
      | ⟨2, _⟩ => ⟨2 + i.1, by omega⟩
    have hB1 : ∀ j, StrictMono (B1 j) := fun j a b h => by
      fin_cases j
      · dsimp only [B1]; split_ifs <;> (simp only [Fin.lt_def] at h ⊢; omega)
      · simp only [B1, Fin.lt_def] at h ⊢; omega
      · simp only [B1, Fin.lt_def] at h ⊢; omega
    have hB3 : ∀ j, StrictMono (B3 j) := fun j a b h => by fin_cases j <;> (simp only [B3, Fin.lt_def] at h ⊢; omega)
    let a1 : Fin 3 → Fin m1 := ![⟨0, by omega⟩, ⟨m1 - 1, by omega⟩, ⟨m1 - 1, by omega⟩]
    let b1 : Fin 3 → Fin m1 := fun _ => ⟨m1 - 1, by omega⟩
    let a3 : Fin 3 → Fin m1 := ![⟨0, by omega⟩, ⟨m1 - 1, by omega⟩, ⟨m1 - 2, by omega⟩]
    let b3 : Fin 3 → Fin m1 := ![⟨0, by omega⟩, ⟨m1 - 1, by omega⟩, ⟨m1 - 1, by omega⟩]
    refine hclose B1 B3 hB1 hB3 a1 b1 a3 b3 (fun j => B3 j (b3 j)) (fun j => B1 j (b1 j))
      (fun j => by fin_cases j <;> simp [a1, b1, Fin.le_def])
      (fun j => by fin_cases j <;> simp [a3, b3, Fin.le_def] <;> omega)
      (fun hle => by have h := hle 2; simp [B1, B3, b1, b3, Fin.le_def] at h)
      (by simp [B1, a1, b1]; split_ifs <;> (dsimp only; omega))
      (by simp [B1, a1, b1]; split_ifs <;> (dsimp only; omega))
      (by simp [hG, B1])
      (by simp only [hG, ↓reduceIte]; intro j; exact le_rfl)
      (by simp [hG, B3])
      (by simp [hG, B1, B3, b1]; split_ifs <;> (dsimp only; omega))
      (fun u _ => by
        have hm_eq : (fun j => B1 j (a1 j)) = fun j => B3 j (a3 j) := by
          ext j; fin_cases j
          · simp [B1, B3, a1, a3]
          · simp [B1, B3, a1, a3]
          · simp [B1, B3, a1, a3]; omega
        rw [hm_eq]; linarith)

/-- Subcase 2b universal ratio stability: in a constant-band `(0, 0, 0)` grid `G`, every interior
comparable edge `(p ≤ q)` with `p k* < q k*` has `f_{p→q}(0,+1) / f_{p→q}(0,-1) ∈ [(4 K4³)⁻¹, 4 K4³] * R4_ref`. -/
lemma stage2_subcase2b_edge_ratio_bounds {T : UltraTree} {M : ℕ}
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    (hM : 4 ≤ M)
    (hmono : ∀ x y, x ≤ y → (E x true).toSet ⊆ (E y true).toSet)
    {kStar : Fin 3} {Ch : ℝ} {isGrow : Bool}
    (hCh : 1000 ≤ Ch)
    (hlex0 : IsLexFactor T M (fun z => (E z true).supportFn (0, 1)) kStar 1 Ch isGrow)
    (hlex4 : IsLexFactor T M (fun z => (E z true).supportFn (0, -1)) kStar 1 Ch isGrow)
    {K4 : ℝ} (hK4 : 2 ≤ K4)
    (hR4_const :
      let anchor : Fin 3 → Fin M := fun _ => if isGrow then ⟨0, by omega⟩ else ⟨M - 1, by omega⟩
      let R4 : (Fin 3 → Fin M) → T.carrier := fun x =>
        if isGrow then ((E x true).supportFn (0, 1) - (E anchor true).supportFn (0, 1)) /
          ((E x true).supportFn (0, -1) - (E anchor true).supportFn (0, -1))
        else ((E anchor true).supportFn (0, 1) - (E x true).supportFn (0, 1)) /
          ((E anchor true).supportFn (0, -1) - (E x true).supportFn (0, -1))
      ∀ (j : Fin 3) (x y : Fin 3 → Fin M),
        (∀ i, 1 ≤ (x i).1 ∧ (x i).1 + 1 < M) →
        (∀ i, 1 ≤ (y i).1 ∧ (y i).1 + 1 < M) →
        (∀ i, i ≠ j → x i = y i) → (x j).1 < (y j).1 →
        R4 y ≤ ofReal T K4 * R4 x ∧ R4 x ≤ ofReal T K4 * R4 y)
    (p_ref : Fin 3 → Fin M) (hp_ref : ∀ i, 1 ≤ (p_ref i).1 ∧ (p_ref i).1 + 1 < M) :
    let anchor : Fin 3 → Fin M := fun _ => if isGrow then ⟨0, by omega⟩ else ⟨M - 1, by omega⟩
    let R4_ref : T.carrier :=
      if isGrow then ((E p_ref true).supportFn (0, 1) - (E anchor true).supportFn (0, 1)) /
        ((E p_ref true).supportFn (0, -1) - (E anchor true).supportFn (0, -1))
      else ((E anchor true).supportFn (0, 1) - (E p_ref true).supportFn (0, 1)) /
        ((E anchor true).supportFn (0, -1) - (E p_ref true).supportFn (0, -1))
    0 < R4_ref ∧
    ∀ (p q : Fin 3 → Fin M), p ≤ q → (p kStar).1 < (q kStar).1 →
      (∀ i, 1 ≤ (p i).1 ∧ (p i).1 + 1 < M) → (∀ i, 1 ≤ (q i).1 ∧ (q i).1 + 1 < M) →
      let d0 := (E q true).supportFn (0, 1) - (E p true).supportFn (0, 1)
      let d4 := (E q true).supportFn (0, -1) - (E p true).supportFn (0, -1)
      0 < d0 ∧ 0 < d4 ∧
      (1 / (4 * ofReal T K4 ^ 3)) * R4_ref * d4 ≤ d0 ∧
      d0 ≤ (4 * ofReal T K4 ^ 3) * R4_ref * d4 := by
  set anchor : Fin 3 → Fin M := fun _ => if isGrow then ⟨0, by omega⟩ else ⟨M - 1, by omega⟩
  let R4 : (Fin 3 → Fin M) → T.carrier := fun x =>
    if isGrow then ((E x true).supportFn (0, 1) - (E anchor true).supportFn (0, 1)) /
      ((E x true).supportFn (0, -1) - (E anchor true).supportFn (0, -1))
    else ((E anchor true).supportFn (0, 1) - (E x true).supportFn (0, 1)) /
      ((E anchor true).supportFn (0, -1) - (E x true).supportFn (0, -1))
  have hmon0 : ∀ x y, x ≤ y → (E x true).supportFn (0, 1) ≤ (E y true).supportFn (0, 1) := fun x y h =>
    (subset_iff_supportFn_le T _ _).mp (hmono x y h) (0, 1)
  have hmon4 : ∀ x y, x ≤ y → (E x true).supportFn (0, -1) ≤ (E y true).supportFn (0, -1) := fun x y h =>
    (subset_iff_supportFn_le T _ _).mp (hmono x y h) (0, -1)
  have hK4_T : (2 : T.carrier) ≤ ofReal T K4 := by
    have h := (ofReal_le_iff T).mpr hK4; rwa [map_ofNat] at h
  have hK4_pos : (0 : T.carrier) < ofReal T K4 := by linarith only [hK4_T]
  have hstep1 : ∀ (j : Fin 3) (x y : Fin 3 → Fin M),
      (∀ i, 1 ≤ (x i).1 ∧ (x i).1 + 1 < M) → (∀ i, 1 ≤ (y i).1 ∧ (y i).1 + 1 < M) →
      (∀ i, i ≠ j → x i = y i) →
      R4 y ≤ ofReal T K4 * R4 x ∧ R4 x ≤ ofReal T K4 * R4 y := by
    intro j x y hx hy heq
    rcases lt_trichotomy (x j).1 (y j).1 with hlt | heqj | hgt
    · exact hR4_const j x y hx hy heq hlt
    · have hxy : x = y := funext fun i => by
        by_cases hi : i = j
        · subst hi; exact Fin.ext heqj
        · exact heq i hi
      subst hxy
      have hnn : 0 ≤ R4 x := by
        dsimp only [R4]; cases hG : isGrow <;> simp only [hG, Bool.false_eq_true, ↓reduceIte]
        · exact div_nonneg (sub_nonneg.mpr (hmon0 _ _ fun i => by simp [anchor, hG, Fin.le_def]; omega))
            (sub_nonneg.mpr (hmon4 _ _ fun i => by simp [anchor, hG, Fin.le_def]; omega))
        · exact div_nonneg (sub_nonneg.mpr (hmon0 _ _ fun i => by simp [anchor, hG, Fin.le_def]))
            (sub_nonneg.mpr (hmon4 _ _ fun i => by simp [anchor, hG, Fin.le_def]))
      exact ⟨by nlinarith only [hK4_T, hnn], by nlinarith only [hK4_T, hnn]⟩
    · exact (hR4_const j y x hy hx (fun i hi => (heq i hi).symm) hgt).symm
  have hwalk3 : ∀ (x y : Fin 3 → Fin M),
      (∀ i, 1 ≤ (x i).1 ∧ (x i).1 + 1 < M) → (∀ i, 1 ≤ (y i).1 ∧ (y i).1 + 1 < M) →
      R4 y ≤ ofReal T K4 ^ 3 * R4 x ∧ R4 x ≤ ofReal T K4 ^ 3 * R4 y := by
    intro x y hx hy
    set w1 : Fin 3 → Fin M := Function.update x 0 (y 0)
    set w2 : Fin 3 → Fin M := Function.update w1 1 (y 1)
    have hw1 : ∀ i, 1 ≤ (w1 i).1 ∧ (w1 i).1 + 1 < M := fun i => by
      by_cases h : i = 0
      · subst h; simpa [w1] using hy 0
      · simpa [w1, h] using hx i
    have hw2 : ∀ i, 1 ≤ (w2 i).1 ∧ (w2 i).1 + 1 < M := fun i => by
      by_cases h : i = 1
      · subst h; simpa [w2] using hy 1
      · simpa [w2, h] using hw1 i
    have hs0 := hstep1 0 x w1 hx hw1 (fun i hi => by simp [w1, hi])
    have hs1 := hstep1 1 w1 w2 hw1 hw2 (fun i hi => by simp [w2, hi])
    have hs2 := hstep1 2 w2 y hw2 hy (fun i hi => by
      fin_cases i
      · simp [w2, w1]
      · simp [w2]
      · exact absurd rfl hi)
    constructor
    · calc R4 y ≤ ofReal T K4 * R4 w2 := hs2.1
        _ ≤ ofReal T K4 * (ofReal T K4 * R4 w1) := mul_le_mul_of_nonneg_left hs1.1 hK4_pos.le
        _ ≤ ofReal T K4 * (ofReal T K4 * (ofReal T K4 * R4 x)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs0.1 hK4_pos.le) hK4_pos.le
        _ = ofReal T K4 ^ 3 * R4 x := by ring
    · calc R4 x ≤ ofReal T K4 * R4 w1 := hs0.2
        _ ≤ ofReal T K4 * (ofReal T K4 * R4 w2) := mul_le_mul_of_nonneg_left hs1.2 hK4_pos.le
        _ ≤ ofReal T K4 * (ofReal T K4 * (ofReal T K4 * R4 y)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs2.2 hK4_pos.le) hK4_pos.le
        _ = ofReal T K4 ^ 3 * R4 y := by ring
  have hR4_pos : ∀ x : Fin 3 → Fin M, (∀ i, 1 ≤ (x i).1 ∧ (x i).1 + 1 < M) → 0 < R4 x := by
    intro x hx
    dsimp only [R4]; cases hG : isGrow <;> simp only [hG, Bool.false_eq_true, ↓reduceIte]
    · have h0 := hlex0.hlex_top x anchor (by simp [anchor, hG, Fin.lt_def]; have := (hx kStar).2; omega)
      have h4 := hlex4.hlex_top x anchor (by simp [anchor, hG, Fin.lt_def]; have := (hx kStar).2; omega)
      rw [one_mul, one_mul] at h0 h4; exact div_pos (by linarith) (by linarith)
    · have h0 := hlex0.hlex_top anchor x (by simp [anchor, hG, Fin.lt_def]; have := (hx kStar).1; omega)
      have h4 := hlex4.hlex_top anchor x (by simp [anchor, hG, Fin.lt_def]; have := (hx kStar).1; omega)
      rw [one_mul, one_mul] at h0 h4; exact div_pos (by linarith) (by linarith)
  refine ⟨hR4_pos p_ref hp_ref, fun p q hpq hlt hp hq => ?_⟩
  have hcmp : ∀ (h : (Fin 3 → Fin M) → T.carrier),
      IsLexFactor T M h kStar 1 Ch isGrow → (∀ a b, a ≤ b → h a ≤ h b) →
      0 < h q - h p ∧
      (if isGrow then
        h q - h p ≤ h q - h anchor ∧ h q - h anchor ≤ (3 / 2 : T.carrier) * (h q - h p)
       else
        h q - h p ≤ h anchor - h p ∧ h anchor - h p ≤ (3 / 2 : T.carrier) * (h q - h p)) := by
    intro h hl hmon
    have hpos : 0 < h q - h p := by
      have := hl.hlex_top p q (by simp only [Fin.lt_def]; exact hlt); rw [one_mul, one_mul] at this; linarith
    refine ⟨hpos, ?_⟩
    have hCh_T : (1000 : T.carrier) ≤ ofReal T Ch := by have := (ofReal_le_iff T).mpr hCh; rwa [map_ofNat] at this
    have hfrac : ofReal T (Ch / (Ch - 1)) ≤ (1002 / 1000 : T.carrier) := by
      have hR : Ch / (Ch - 1) ≤ 1002 / 1000 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hT := (ofReal_le_iff T).mpr hR; have hRHS : ofReal T (1002 / 1000 : ℝ) = (1002 / 1000 : T.carrier) := by rw [map_div₀, map_ofNat, map_ofNat]
      rwa [hRHS] at hT
    cases hG : isGrow <;> simp only [hG, Bool.false_eq_true, ↓reduceIte]
    · have hqa : q ≤ anchor := fun i => by simp [anchor, hG, Fin.le_def]; omega
      have hle1 : h q - h p ≤ h anchor - h p := by linarith [hmon q anchor hqa]
      have hp2 : (p kStar).1 + 2 < M := by have := (hq kStar).2; omega
      have hanc_upd : Function.update anchor kStar ⟨M - 1, by omega⟩ = anchor := by
        ext j; by_cases hj : j = kStar <;> simp [anchor, hG, hj]
      set p1 := Function.update p kStar ⟨(p kStar).1 + 1, by omega⟩
      have hp_upd : Function.update p kStar ⟨(p kStar).1, (p kStar).2⟩ = p := by ext j; by_cases hj : j = kStar <;> simp [hj]
      have hp1_le : h p1 - h p ≤ h q - h p := by
        have h1 : p1 ≤ q := fun j => by
          by_cases hj : j = kStar
          · subst hj; simp only [p1, Function.update_self, Fin.le_def]; omega
          · simp only [p1, Function.update_of_ne hj]; exact hpq j
        linarith [hmon p1 q h1]
      have hsw1 := (hl.slice_diff_lt_step (x := Function.update anchor kStar ⟨(p kStar).1 + 1, by omega⟩)
        (y := p1) (by simp [p1])).1 (by simp [p1]; omega)
      have hp1_upd : Function.update p1 kStar ⟨(p1 kStar).1 + 1, by simp [p1]; omega⟩ =
          Function.update p kStar ⟨(p kStar).1 + 2, hp2⟩ := by
        ext j; by_cases hj : j = kStar <;> simp [p1, hj]
      rw [one_mul, one_mul, hp1_upd] at hsw1
      have hpow := hl.step_pow_lt p p (t₁ := (p kStar).1) (t₂ := (p kStar).1 + 1) (by omega) (by omega) (by omega)
      simp only [hG, Bool.false_eq_true, ↓reduceIte, one_mul, Nat.add_sub_cancel_left, pow_one, hp_upd] at hpow
      have hp2_pos : 0 < h (Function.update p kStar ⟨(p kStar).1 + 2, hp2⟩) - h p1 := by
        simpa [p1, one_mul] using hl.hstep_pos p ⟨(p kStar).1 + 1, by omega⟩ hp2
      have h1000 : 1000 * (h (Function.update p kStar ⟨(p kStar).1 + 2, hp2⟩) - h p1) ≤ h p1 - h p :=
        le_trans (mul_le_mul_of_nonneg_right hCh_T hp2_pos.le) (by simpa [p1] using hpow)
      have htel_p1 := hl.telescope_le anchor (a := (p kStar).1 + 1) (b := M - 1) (by omega) (by omega)
      simp only [hG, Bool.false_eq_true, ↓reduceIte, one_mul, hanc_upd] at htel_p1
      have hs1_pos : 0 < h (Function.update anchor kStar ⟨(p kStar).1 + 2, hp2⟩) -
          h (Function.update anchor kStar ⟨(p kStar).1 + 1, by omega⟩) := by
        simpa [one_mul] using hl.hstep_pos anchor ⟨(p kStar).1 + 1, by omega⟩ hp2
      have htel_p1' := le_trans htel_p1.2 (mul_le_mul_of_nonneg_right hfrac hs1_pos.le)
      have hpow_a := hl.step_pow_lt p anchor (t₁ := (p kStar).1) (t₂ := (p kStar).1 + 1) (by omega) (by omega) (by omega)
      simp only [hG, Bool.false_eq_true, ↓reduceIte, one_mul, Nat.add_sub_cancel_left, pow_one, hp_upd] at hpow_a
      have h1000_a := le_trans (mul_le_mul_of_nonneg_right hCh_T hs1_pos.le) (by simpa [p1] using hpow_a)
      exact ⟨hle1, by linarith only [htel_p1', h1000_a, hsw1, h1000, hp1_le, hpos]⟩
    · have hap : anchor ≤ p := fun i => by simp [anchor, hG, Fin.le_def]
      have hle1 : h q - h p ≤ h q - h anchor := by linarith [hmon anchor p hap]
      have hqm1_ge1 : 1 ≤ (q kStar).1 - 1 := by have := (hp kStar).1; omega
      set qm1 := Function.update q kStar ⟨(q kStar).1 - 1, by omega⟩
      have hq_upd : Function.update q kStar ⟨(q kStar).1, (q kStar).2⟩ = q := by ext j; by_cases hj : j = kStar <;> simp [hj]
      have hqm1_le : h q - h qm1 ≤ h q - h p := by
        have h1 : p ≤ qm1 := fun j => by
          by_cases hj : j = kStar
          · subst hj; simp only [qm1, Function.update_self, Fin.le_def]; omega
          · simp only [qm1, Function.update_of_ne hj]; exact hpq j
        linarith [hmon p qm1 h1]
      set am1 := Function.update anchor kStar ⟨(q kStar).1 - 1, by omega⟩
      have hsw := (hl.slice_diff_lt_step (x := qm1) (y := am1) (by simp [qm1, am1])).2 (by simp [qm1]; omega)
      rw [one_mul, one_mul] at hsw
      have hqm2_eq : Function.update qm1 kStar ⟨(qm1 kStar).1 - 1, by simp [qm1]; omega⟩ =
          Function.update q kStar ⟨(q kStar).1 - 2, by omega⟩ := by ext j; by_cases hj : j = kStar <;> (simp [qm1, hj]; try omega)
      rw [hqm2_eq] at hsw
      have hpow_q := hl.step_pow_lt q q (t₁ := (q kStar).1 - 2) (t₂ := (q kStar).1 - 1) (by omega) (by omega) (by omega)
      have hq1_e : (q kStar).1 - 1 + 1 = (q kStar).1 := by omega
      have hq2_e : (q kStar).1 - 2 + 1 = (q kStar).1 - 1 := by omega
      have hsub1 : (q kStar).1 - 1 - ((q kStar).1 - 2) = 1 := by omega
      simp only [hG, ↓reduceIte, one_mul, hq1_e, hq2_e, hq_upd, hsub1, pow_one] at hpow_q
      have hsq_pos : 0 < h qm1 - h (Function.update q kStar ⟨(q kStar).1 - 2, by omega⟩) := by
        simpa [hq2_e, qm1, one_mul] using hl.hstep_pos q ⟨(q kStar).1 - 2, by omega⟩ (by dsimp only; omega)
      have h1000_q := le_trans (mul_le_mul_of_nonneg_right hCh_T hsq_pos.le) (by simpa [qm1] using hpow_q)
      have htel := hl.telescope_le anchor (a := 0) (b := (q kStar).1 - 1) (by omega) (by omega)
      simp only [hG, ↓reduceIte, one_mul] at htel
      have hanc_upd : Function.update anchor kStar ⟨0, by omega⟩ = anchor := by ext j; by_cases hj : j = kStar <;> simp [anchor, hG, hj]
      have hsub2 : (q kStar).1 - 1 - 1 = (q kStar).1 - 2 := by omega
      simp only [hanc_upd, hsub2] at htel
      have hpow_a := hl.step_pow_lt anchor q (t₁ := (q kStar).1 - 2) (t₂ := (q kStar).1 - 1) (by omega) (by omega) (by omega)
      simp only [hG, ↓reduceIte, one_mul, hq1_e, hq2_e, hq_upd, hsub1, pow_one] at hpow_a
      have hsa_pos : 0 < h am1 - h (Function.update anchor kStar ⟨(q kStar).1 - 2, by omega⟩) := by
        simpa [hq2_e, am1, one_mul] using hl.hstep_pos anchor ⟨(q kStar).1 - 2, by omega⟩ (by dsimp only; omega)
      have htel2 := le_trans htel.2 (mul_le_mul_of_nonneg_right hfrac hsa_pos.le)
      have h1000_a := le_trans (mul_le_mul_of_nonneg_right hCh_T hsa_pos.le) (by simpa [qm1] using hpow_a)
      exact ⟨hle1, by linarith only [htel2, h1000_a, hsw, h1000_q, hqm1_le, hpos]⟩
  obtain ⟨hp0, hc0⟩ := hcmp (fun z => (E z true).supportFn (0, 1)) hlex0 hmon0
  obtain ⟨hp4, hc4⟩ := hcmp (fun z => (E z true).supportFn (0, -1)) hlex4 hmon4
  refine ⟨hp0, hp4, ?_, ?_⟩
  · cases hG : isGrow <;> simp only [hG, Bool.false_eq_true, ↓reduceIte] at hc0 hc4 ⊢
    · have hw := hwalk3 p_ref p hp_ref hp
      have hR4p_eq : R4 p = ((E anchor true).supportFn (0, 1) - (E p true).supportFn (0, 1)) /
          ((E anchor true).supportFn (0, -1) - (E p true).supportFn (0, -1)) := by simp [R4, hG]
      have hden_pos : 0 < (E anchor true).supportFn (0, -1) - (E p true).supportFn (0, -1) := lt_of_lt_of_le hp4 hc4.1
      have h2 : R4 p * ((E anchor true).supportFn (0, -1) - (E p true).supportFn (0, -1)) =
          (E anchor true).supportFn (0, 1) - (E p true).supportFn (0, 1) := by rw [hR4p_eq, div_mul_cancel₀ _ hden_pos.ne']
      have hR4p_pos := hR4_pos p hp
      have hmul : (1 / (4 * ofReal T K4 ^ 3)) * R4 p_ref * ((E q true).supportFn (0, -1) - (E p true).supportFn (0, -1)) ≤
          ((1 / 4 : T.carrier) * R4 p) * ((E anchor true).supportFn (0, -1) - (E p true).supportFn (0, -1)) := by
        have hstep1 : (1 / (4 * ofReal T K4 ^ 3)) * R4 p_ref ≤ (1 / 4 : T.carrier) * R4 p := by
          rw [mul_comm, ← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
          linarith only [hw.2, show (1 / 4 : T.carrier) * R4 p * (4 * ofReal T K4 ^ 3) = ofReal T K4 ^ 3 * R4 p by ring]
        exact mul_le_mul hstep1 hc4.1 hp4.le (by positivity)
      have hmul' : (1 / (4 * ofReal T K4 ^ 3)) * R4 p_ref * ((E q true).supportFn (0, -1) - (E p true).supportFn (0, -1)) ≤
          (1 / 4 : T.carrier) * ((E anchor true).supportFn (0, 1) - (E p true).supportFn (0, 1)) := by
        linarith only [hmul, h2,
          show ((1 / 4 : T.carrier) * R4 p) * ((E anchor true).supportFn (0, -1) - (E p true).supportFn (0, -1)) =
            (1 / 4 : T.carrier) * (R4 p * ((E anchor true).supportFn (0, -1) - (E p true).supportFn (0, -1))) by ring]
      dsimp only [R4] at hmul'; simp only [hG, Bool.false_eq_true, ↓reduceIte] at hmul'
      linarith only [hmul', hc0.2, hp0]
    · have hw := hwalk3 p_ref q hp_ref hq
      have hR4q_eq : R4 q = ((E q true).supportFn (0, 1) - (E anchor true).supportFn (0, 1)) /
          ((E q true).supportFn (0, -1) - (E anchor true).supportFn (0, -1)) := by simp [R4, hG]
      have hden_pos : 0 < (E q true).supportFn (0, -1) - (E anchor true).supportFn (0, -1) := lt_of_lt_of_le hp4 hc4.1
      have h2 : R4 q * ((E q true).supportFn (0, -1) - (E anchor true).supportFn (0, -1)) =
          (E q true).supportFn (0, 1) - (E anchor true).supportFn (0, 1) := by rw [hR4q_eq, div_mul_cancel₀ _ hden_pos.ne']
      have hR4q_pos := hR4_pos q hq
      have hmul : (1 / (4 * ofReal T K4 ^ 3)) * R4 p_ref * ((E q true).supportFn (0, -1) - (E p true).supportFn (0, -1)) ≤
          ((1 / 4 : T.carrier) * R4 q) * ((E q true).supportFn (0, -1) - (E anchor true).supportFn (0, -1)) := by
        have hstep1 : (1 / (4 * ofReal T K4 ^ 3)) * R4 p_ref ≤ (1 / 4 : T.carrier) * R4 q := by
          rw [mul_comm, ← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
          linarith only [hw.2, show (1 / 4 : T.carrier) * R4 q * (4 * ofReal T K4 ^ 3) = ofReal T K4 ^ 3 * R4 q by ring]
        exact mul_le_mul hstep1 hc4.1 hp4.le (by positivity)
      have hmul' : (1 / (4 * ofReal T K4 ^ 3)) * R4 p_ref * ((E q true).supportFn (0, -1) - (E p true).supportFn (0, -1)) ≤
          (1 / 4 : T.carrier) * ((E q true).supportFn (0, 1) - (E anchor true).supportFn (0, 1)) := by
        linarith only [hmul, h2,
          show ((1 / 4 : T.carrier) * R4 q) * ((E q true).supportFn (0, -1) - (E anchor true).supportFn (0, -1)) =
            (1 / 4 : T.carrier) * (R4 q * ((E q true).supportFn (0, -1) - (E anchor true).supportFn (0, -1))) by ring]
      dsimp only [R4] at hmul'; simp only [hG, ↓reduceIte] at hmul'
      linarith only [hmul', hc0.2, hp0]
  · cases hG : isGrow <;> simp only [hG, Bool.false_eq_true, ↓reduceIte] at hc0 hc4 ⊢
    · have hw := hwalk3 p_ref p hp_ref hp
      have hR4p_eq : R4 p = ((E anchor true).supportFn (0, 1) - (E p true).supportFn (0, 1)) /
          ((E anchor true).supportFn (0, -1) - (E p true).supportFn (0, -1)) := by simp [R4, hG]
      have hden_pos : 0 < (E anchor true).supportFn (0, -1) - (E p true).supportFn (0, -1) := lt_of_lt_of_le hp4 hc4.1
      have h2 : (E anchor true).supportFn (0, 1) - (E p true).supportFn (0, 1) =
          R4 p * ((E anchor true).supportFn (0, -1) - (E p true).supportFn (0, -1)) := by rw [hR4p_eq, div_mul_cancel₀ _ hden_pos.ne']
      have hR4p_pos := hR4_pos p hp
      have hR4_ref_pos := hR4_pos p_ref hp_ref
      have hmul : R4 p * ((E anchor true).supportFn (0, -1) - (E p true).supportFn (0, -1)) ≤
          (ofReal T K4 ^ 3 * R4 p_ref) * ((3 / 2 : T.carrier) * ((E q true).supportFn (0, -1) - (E p true).supportFn (0, -1))) :=
        mul_le_mul hw.1 hc4.2 hden_pos.le (by positivity)
      have hpos_m : (0 : T.carrier) < ofReal T K4 ^ 3 * R4 p_ref * ((E q true).supportFn (0, -1) - (E p true).supportFn (0, -1)) := by positivity
      have hgoal : (E q true).supportFn (0, 1) - (E p true).supportFn (0, 1) ≤
          (4 * ofReal T K4 ^ 3) * R4 p_ref * ((E q true).supportFn (0, -1) - (E p true).supportFn (0, -1)) := by
        linarith only [hc0.1, h2, hmul, hpos_m,
          show (ofReal T K4 ^ 3 * R4 p_ref) * ((3 / 2 : T.carrier) * ((E q true).supportFn (0, -1) - (E p true).supportFn (0, -1))) =
            (3 / 2 : T.carrier) * (ofReal T K4 ^ 3 * R4 p_ref * ((E q true).supportFn (0, -1) - (E p true).supportFn (0, -1))) by ring,
          show (4 * ofReal T K4 ^ 3) * R4 p_ref * ((E q true).supportFn (0, -1) - (E p true).supportFn (0, -1)) =
            4 * (ofReal T K4 ^ 3 * R4 p_ref * ((E q true).supportFn (0, -1) - (E p true).supportFn (0, -1))) by ring]
      dsimp only [R4] at hgoal; simp only [hG, Bool.false_eq_true, ↓reduceIte] at hgoal; exact hgoal
    · have hw := hwalk3 p_ref q hp_ref hq
      have hR4q_eq : R4 q = ((E q true).supportFn (0, 1) - (E anchor true).supportFn (0, 1)) /
          ((E q true).supportFn (0, -1) - (E anchor true).supportFn (0, -1)) := by simp [R4, hG]
      have hden_pos : 0 < (E q true).supportFn (0, -1) - (E anchor true).supportFn (0, -1) := lt_of_lt_of_le hp4 hc4.1
      have h2 : (E q true).supportFn (0, 1) - (E anchor true).supportFn (0, 1) =
          R4 q * ((E q true).supportFn (0, -1) - (E anchor true).supportFn (0, -1)) := by rw [hR4q_eq, div_mul_cancel₀ _ hden_pos.ne']
      have hR4q_pos := hR4_pos q hq
      have hR4_ref_pos := hR4_pos p_ref hp_ref
      have hmul : R4 q * ((E q true).supportFn (0, -1) - (E anchor true).supportFn (0, -1)) ≤
          (ofReal T K4 ^ 3 * R4 p_ref) * ((3 / 2 : T.carrier) * ((E q true).supportFn (0, -1) - (E p true).supportFn (0, -1))) :=
        mul_le_mul hw.1 hc4.2 hden_pos.le (by positivity)
      have hpos_m : (0 : T.carrier) < ofReal T K4 ^ 3 * R4 p_ref * ((E q true).supportFn (0, -1) - (E p true).supportFn (0, -1)) := by positivity
      have hgoal : (E q true).supportFn (0, 1) - (E p true).supportFn (0, 1) ≤
          (4 * ofReal T K4 ^ 3) * R4 p_ref * ((E q true).supportFn (0, -1) - (E p true).supportFn (0, -1)) := by
        linarith only [hc0.1, h2, hmul, hpos_m,
          show (ofReal T K4 ^ 3 * R4 p_ref) * ((3 / 2 : T.carrier) * ((E q true).supportFn (0, -1) - (E p true).supportFn (0, -1))) =
            (3 / 2 : T.carrier) * (ofReal T K4 ^ 3 * R4 p_ref * ((E q true).supportFn (0, -1) - (E p true).supportFn (0, -1))) by ring,
          show (4 * ofReal T K4 ^ 3) * R4 p_ref * ((E q true).supportFn (0, -1) - (E p true).supportFn (0, -1)) =
            4 * (ofReal T K4 ^ 3 * R4 p_ref * ((E q true).supportFn (0, -1) - (E p true).supportFn (0, -1))) by ring]
      dsimp only [R4] at hgoal; simp only [hG, ↓reduceIte] at hgoal; exact hgoal


end EllipseOrders
