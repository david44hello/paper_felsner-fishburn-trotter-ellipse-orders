module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.HQuadStep3
public import EllipseOrders.Proofs.SevenVertex

@[expose] public section

noncomputable section

/-!
# Stage 1 of Master Two-Slice Obstruction (`thm:wall1`): Balanced-Box Extraction

Formalizes Stage 1 of Theorem 4.2 (`thm:wall1`) over every `T : UltraTree`:
1. `aux_typeA_refutation`: Auxiliary Type-A(`k`) Refutation (Section 4.3(b)) — rules out
   any rotated boosted grid where every `(m_box + 2)³`-box obeys `A₀ ≥ (1/k) max(M₂, a₄)`;
2. `ceiling_zero_dichotomy`: real-quartic zero-set classification (`|Z(F)| ∈ {0, 1, 2}`) +
   `lem_4_5_seven_vertex` locking every boosted box's witnesses to a single standard point
   `p₁(B) ∈ {(0, 1), (0, -1), u(w₀)}`;
3. `stage1_nine_pairs_refutation`: rules out all 9 pairs `(p₁(B₀), p₁(B'))` via `thm_4_4_hquad`,
   `aux_typeA_refutation`, Finite Pigeonhole, and `(eq:bpull)`/`(eq:fpush)`;
4. `stage1_balanced_box_extraction`: ultraproduct compactness + 3-color Product Ramsey proving
   the Balanced-Box Extraction Theorem (`(eq:good_box)`).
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

/-! ### Part 1: Auxiliary Type-A(`k`) Refutation (Section 4.3(b)) -/

/-- For a Type-A(`k`) box `B_int` (`max(M₂, a₄) ≤ k * A₀`, `sB` infinitesimal), every edge `z₁ ≤ z₂`
inside `B_int` satisfies `Δ(z₁ → z₂) ≤ 50 * (1 + k) * A0Box`, and therefore at any infinitesimal
angle `φ`, `|npDiff z₁ z₂ φ - npDiff z₁ z₂ 0| ≤ (1 / 100) * A0Box` (in fact `o(A0Box)`!). -/
lemma typeA_box_inf_angle_approx {T : UltraTree} {M m : ℕ} (hm : 1 ≤ m)
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    {B_int : Fin 3 → Fin m → Fin M} (hB : ∀ j, StrictMono (B_int j))
    (hmono : ∀ x y, x ≤ y → (E x true).toSet ⊆ (E y true).toSet)
    (hdisk : ∀ z, (E z true).toSet ⊆ unitDisk2DU T)
    {sB : T.carrier} (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (hnd : ∀ z, (E z true).nearDisk sB)
    (k : ℕ) (hk : 1 ≤ k)
    (hTypeA : M2Box hm E B_int ≤ ofReal T k * A0Box hm E B_int ∧
              a4Box hm E B_int ≤ ofReal T k * A0Box hm E B_int)
    {z₁ z₂ : Fin 3 → Fin m} (hz : z₁ ≤ z₂)
    {φ : T.carrier} (hφ_inf : IsInfinitesimal φ)
    {ε : ℝ} (hε : 0 < ε) :
    |npDiff (E (fun j => B_int j (z₁ j)) true) (E (fun j => B_int j (z₂ j)) true) φ -
      a0Edge (E (fun j => B_int j (z₁ j)) true) (E (fun j => B_int j (z₂ j)) true)| ≤
    ofReal T ε * A0Box hm E B_int := by
  set u := E (fun j => B_int j (z₁ j)) true
  set v := E (fun j => B_int j (z₂ j)) true
  set w := E (fun j => B_int j ⟨m - 1, by omega⟩) true
  set A0 := A0Box hm E B_int
  have hA0_nn : 0 ≤ A0 := A0Box_nonneg hm hmono B_int hB
  have hsB_small : sB ≤ (1 / 100000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num)
    rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h; exact h.le
  have huv : u.toSet ⊆ v.toSet := hmono _ _ fun j => (hB j).monotone (hz j)
  have hvw : v.toSet ⊆ w.toSet := hmono _ _ fun j => (hB j).monotone (by change (z₂ j).1 ≤ m - 1; omega)
  have huw : u.toSet ⊆ w.toSet := huv.trans hvw
  -- Bound `Δ(u → v) ≤ Δ(u → w) ≤ 20 * (a0 + max 0 a2 + a4)` where each term is `≤ O(k) * A0`!
  have hΔ_le : supportMaxDiff u v ≤ ofReal T (100 * (k : ℝ)) * A0 := by
    have hmonoΔ : supportMaxDiff u v ≤ supportMaxDiff u w := by
      obtain ⟨θ, hθ⟩ := exists_eq_supportMaxDiff u v; rw [← hθ]
      have h1 := (subset_iff_supportTheta_le T v w).mp hvw θ
      exact le_trans (by linarith) (le_supportMaxDiff u w θ)
    have hscale := lem_4_3_scale_bound u w sB hsB0 hsB_small huw (hdisk _) (hnd _) (hnd _)
    obtain ⟨hsub', _, hA0_lo, hA0_hi, hA4_lo, hA4_hi, hA2_bnd, _⟩ :=
      northNorm_dualCoeffs_bridge u w sB hsB0 hsB_small huw (hdisk _) (hnd _) (hnd _)
    have ha0_nn : 0 ≤ a0Edge u w := by rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T u w).mp huw (0, 1)]
    have ha4_nn : 0 ≤ a4Edge u w := by rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T u w).mp huw (0, -1)]
    have ha0_le : a0Edge u w ≤ A0 := by
      have h1 : (w.northNorm u).dualCoeff0 ≤ A0 := le_A0Box hm E B_int z₁
      nlinarith only [hA0_lo, h1, ha0_nn, hsB0, hsB_small]
    have ha4_le : a4Edge u w ≤ ofReal T k * A0 := by
      have h1 : (w.northNorm u).dualCoeff4 ≤ a4Box hm E B_int := le_a4Box hm E B_int z₁
      nlinarith only [hA4_lo, h1, hTypeA.2, ha4_nn, hsB0, hsB_small]
    have hk_ge1 : (1 : T.carrier) ≤ ofReal T k := by
      have := (ofReal_le_iff T).mpr (show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk); rwa [map_one] at this
    have ha2_le : max 0 (a2Edge u w) ≤ ofReal T (3 * (k : ℝ)) * A0 := by
      apply max_le
      · have h3k : 0 ≤ ofReal T (3 * (k : ℝ)) := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)
        exact mul_nonneg h3k hA0_nn
      · by_cases hpos : 0 ≤ a2Edge u w
        · rw [abs_of_nonneg hpos, max_eq_right hpos] at hA2_bnd
          have hlo := (abs_le.mp hA2_bnd).1
          have hA2_u : (w.northNorm u).dualCoeff2 ≤ M2Box hm E B_int :=
            le_trans (le_max_right _ _) (le_M2Box hm E B_int z₁)
          -- `sqrtU (a0 * (a2 + sqrtU (a0 * a4))) ≤ a0 + a2 + a4`!
          have hsq1 : sqrtU T (a0Edge u w * a4Edge u w) ≤ a0Edge u w + a4Edge u w := by
            have hs := sqrtU_sq T (mul_nonneg ha0_nn ha4_nn)
            nlinarith only [hs, sq_nonneg (a0Edge u w - a4Edge u w), ha0_nn, ha4_nn, sqrtU_nonneg T (a0Edge u w * a4Edge u w)]
          have hsq2 : sqrtU T (a0Edge u w * (a2Edge u w + sqrtU T (a0Edge u w * a4Edge u w))) ≤ a0Edge u w + a2Edge u w + a4Edge u w := by
            have h1 : a0Edge u w * (a2Edge u w + sqrtU T (a0Edge u w * a4Edge u w)) ≤ (a0Edge u w + a2Edge u w + a4Edge u w) ^ 2 := by
              nlinarith only [hsq1, ha0_nn, hpos, ha4_nn]
            have hs := sqrtU_sq T (mul_nonneg ha0_nn (add_nonneg hpos (sqrtU_nonneg T (a0Edge u w * a4Edge u w))))
            nlinarith only [h1, hs, sqrtU_nonneg T (a0Edge u w * (a2Edge u w + sqrtU T (a0Edge u w * a4Edge u w))), ha0_nn, hpos, ha4_nn]
          have hmap3 : ofReal T (3 * (k : ℝ)) = 3 * ofReal T k := by rw [map_mul, map_ofNat]
          rw [hmap3]
          have hkA0 : A0 ≤ ofReal T k * A0 := by nlinarith only [hk_ge1, hA0_nn]
          nlinarith only [hlo, hA2_u, hTypeA.1, ha0_le, ha4_le, hsq2, hpos, ha0_nn, ha4_nn, hsB0, hsB_small, hkA0]
        · push Not at hpos
          have h3k : 0 ≤ ofReal T (3 * (k : ℝ)) := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)
          exact le_trans hpos.le (mul_nonneg h3k hA0_nn)
    have hmap100 : ofReal T (100 * (k : ℝ)) = 100 * ofReal T k := by rw [map_mul, map_ofNat]
    have hmap3 : ofReal T (3 * (k : ℝ)) = 3 * ofReal T k := by rw [map_mul, map_ofNat]
    rw [hmap100]; rw [hmap3] at ha2_le
    have hkA0 : A0 ≤ ofReal T k * A0 := by nlinarith only [hk_ge1, hA0_nn]
    linarith only [hmonoΔ, hscale, ha0_le, ha2_le, ha4_le, hkA0]
  -- Apply 2nd-order Taylor (`|f''| ≤ 15 Δ`) + 1st-derivative bound (`|f'(0)| ≤ √(30 Δ f(0)) ≤ 6 Δ`)!
  set Δ := supportMaxDiff u v
  have hΔ0 : 0 ≤ Δ := supportMaxDiff_nonneg huv
  have ht := (taylor2_boundsU T u v (a := min (piU T / 2) (piU T / 2 + φ)) (b := max (piU T / 2) (piU T / 2 + φ))
    (m := -(15 * Δ)) (M := 15 * Δ)
    (fun α _ _ => abs_le.mp (nearDisk_deriv4_le_scale u v sB hsB0 (by linarith) huv (hdisk _) (hnd _) (hnd _) α).1)
    (θ₁ := piU T / 2) (θ₂ := piU T / 2 + φ) (min_le_left _ _) (le_max_left _ _) (min_le_right _ _) (le_max_right _ _))
  dsimp only at ht; rw [show (piU T / 2 + φ) - piU T / 2 = φ by ring] at ht
  have hd1_sq := nearDisk_deriv1_le_sqrt_delta u v sB hsB0 (by linarith) huv (hdisk _) (hnd _) (hnd _) (piU T / 2)
  have hf0_le_Δ : v.supportTheta (piU T / 2) - u.supportTheta (piU T / 2) ≤ Δ := le_supportMaxDiff u v (piU T / 2)
  have hd1_le : |v.supportDeriv1 (piU T / 2) - u.supportDeriv1 (piU T / 2)| ≤ 6 * Δ := by
    have h1 : (v.supportDeriv1 (piU T / 2) - u.supportDeriv1 (piU T / 2)) ^ 2 ≤ (6 * Δ) ^ 2 := by
      nlinarith only [hd1_sq, hf0_le_Δ, hΔ0]
    have hsq : |v.supportDeriv1 (piU T / 2) - u.supportDeriv1 (piU T / 2)| ^ 2 = (v.supportDeriv1 (piU T / 2) - u.supportDeriv1 (piU T / 2)) ^ 2 := sq_abs _
    nlinarith only [h1, hsq, abs_nonneg (v.supportDeriv1 (piU T / 2) - u.supportDeriv1 (piU T / 2)), hΔ0]
  have hφ_bd : |φ| ≤ ofReal T (min (1 / 2) (ε / (1500 * (k : ℝ)))) :=
    hφ_inf (min (1 / 2) (ε / (1500 * (k : ℝ)))) (lt_min (by norm_num) (by positivity))
  have hφ_le1 : |φ| ≤ 1 / 2 := le_trans hφ_bd (by
    have h := (ofReal_le_iff T).mpr (min_le_left (1 / 2 : ℝ) (ε / (1500 * (k : ℝ))))
    rwa [map_div₀, map_one, map_ofNat] at h)
  have hφ_le_eps : |φ| ≤ ofReal T (ε / (1500 * (k : ℝ))) :=
    le_trans hφ_bd ((ofReal_le_iff T).mpr (min_le_right _ _))
  have hdiff_le : |npDiff u v φ - a0Edge u v| ≤ 14 * Δ * |φ| := by
    have h1 : |(v.supportDeriv1 (piU T / 2) - u.supportDeriv1 (piU T / 2)) * φ| ≤ 6 * Δ * |φ| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hd1_le (abs_nonneg φ)
    have h2 : 15 * Δ / 2 * φ ^ 2 ≤ 8 * Δ * |φ| := by
      have hsq : φ ^ 2 ≤ (1 / 2 : T.carrier) * |φ| := by rw [← sq_abs φ]; nlinarith only [hφ_le1, abs_nonneg φ]
      nlinarith only [hsq, hΔ0, abs_nonneg φ]
    have h1' := abs_le.mp h1
    change |(v.supportTheta (piU T / 2 + φ) - u.supportTheta (piU T / 2 + φ)) -
      (v.supportTheta (piU T / 2 + 0) - u.supportTheta (piU T / 2 + 0))| ≤ _
    rw [add_zero, abs_le]; constructor <;> linarith only [ht.1, ht.2, h1'.1, h1'.2, h2, hΔ0, abs_nonneg φ]
  have hprod : 14 * Δ * |φ| ≤ ofReal T ε * A0 := by
    have h1 : 14 * Δ * |φ| ≤ 14 * (ofReal T (100 * (k : ℝ)) * A0) * ofReal T (ε / (1500 * (k : ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hΔ_le (by norm_num)) hφ_le_eps (abs_nonneg φ)
        (mul_nonneg (by norm_num) (mul_nonneg (by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)) hA0_nn))
    have hR : 14 * (100 * (k : ℝ)) * (ε / (1500 * (k : ℝ))) ≤ ε := by
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      have heq : 14 * (100 * (k : ℝ)) * (ε / (1500 * (k : ℝ))) = (14 / 15) * ε := by field_simp [hk0]; ring
      linarith
    have hT := (ofReal_le_iff T).mpr hR
    rw [map_mul, map_mul, map_ofNat] at hT
    have heq : 14 * (ofReal T (100 * (k : ℝ)) * A0) * ofReal T (ε / (1500 * (k : ℝ))) =
        (14 * ofReal T (100 * (k : ℝ)) * ofReal T (ε / (1500 * (k : ℝ)))) * A0 := by ring
    rw [heq] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right hT hA0_nn)
  exact le_trans hdiff_le hprod

set_option maxHeartbeats 800000 in
/-- **Auxiliary Type-A(`k`) Refutation (Section 4.3(b))**:
For any `m_box ≥ 25`, there exists `m_A(m_box)` (independent of `k` and `T`!) such that
NO `[m_A]³` two-slice grid over any `T : UltraTree` with Slice-B near-disk, all witnesses
in `m_T` (infinitesimal `w_* = u₁ / (1 + u₂)`), and every `(m_box + 2)³`-box obeying Type-A(`k`)
(`M2Box ≤ k * A0Box ∧ a4Box ≤ k * A0Box`) for some `k ≥ 1` can exist! -/
theorem aux_typeA_refutation (m_box : ℕ) (hm_box : mCoreHQ ≤ m_box) :
    ∃ m_A : ℕ, 2 * m_box + 4 ≤ m_A ∧
      ∀ (T : UltraTree) (E : (Fin 3 → Fin m_A) → Bool → ShapeEllipseU T) (k : ℕ),
        1 ≤ k →
        (∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E x a).toSet ⊆ (E y b).toSet) →
        (∀ z, (E z true).toSet ⊆ unitDisk2DU T) →
        (∃ sB : T.carrier, 0 ≤ sB ∧ IsInfinitesimal sB ∧ ∀ z, (E z true).nearDisk sB) →
        -- All witnesses of `E(y, A) ⊈ E(z, B)` are infinitesimal around `(0, +1)`
        (∀ y z u, u.1 ^ 2 + u.2 ^ 2 = 1 → (E z true).supportFn u < (E y false).supportFn u →
          u ≠ (0, -1) ∧ IsInfinitesimal (u.1 / (1 + u.2))) →
        -- Every `(m_box + 2)³`-box is Type-A(`k`)
        (∀ (B : Fin 3 → Fin (m_box + 2) → Fin m_A), (∀ j, StrictMono (B j)) →
          let hm : 1 ≤ m_box := by have := mCoreHQ_ge_25; omega
          let B_int : Fin 3 → Fin m_box → Fin m_A := fun j i => B j ⟨i.1 + 1, by omega⟩
          M2Box hm E B_int ≤ ofReal T k * A0Box hm E B_int ∧
          a4Box hm E B_int ≤ ofReal T k * A0Box hm E B_int) →
        False := by
  classical
  have hm25 : 25 ≤ m_box := le_trans mCoreHQ_ge_25 hm_box
  have hm1 : 1 ≤ m_box := by omega
  set M_sub : ℕ := 2 * m_box + 4
  -- Use `lex_ramsey_hereditary` (`C' = 20`, side `M_sub`) to get strict shrinking or growing steps!
  obtain ⟨m_lex, hlex_ge, hlex_her⟩ := lex_ramsey_hereditary M_sub 20 (by omega) (by norm_num)
  set m_A : ℕ := max (max M_sub mCoreHQ) m_lex
  refine ⟨m_A, le_trans (le_max_left _ _) (le_max_left _ _), fun T E k hk hord hdisk ⟨sB, hsB0, hsB_inf, hnd⟩ hwit hTypeA => ?_⟩
  have hsB_small : sB ≤ (1 / 100000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num)
    rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h; exact h.le
  -- Lift `hlex_her` on `h₀(z) = h_{E(z, B)}(0, 1)` on `[m_lex]³ ⊆ [m_A]³`
  let emb0 : Fin 3 → Fin m_lex → Fin m_A := fun _ t => ⟨t.1, lt_of_lt_of_le t.2 (le_max_right _ _)⟩
  have hemb0 : ∀ j, StrictMono (emb0 j) := fun _ _ _ h => h
  have hh0_nonconst : ∀ (ι : Fin 3 → Fin M_sub → Fin m_lex), (∀ j, StrictMono (ι j)) →
      ∃ x y : Fin 3 → Fin M_sub, (E (fun j => emb0 j (ι j (x j))) true).supportFn (0, 1) ≠
        (E (fun j => emb0 j (ι j (y j))) true).supportFn (0, 1) := by
    intro ι hι; by_contra hconst; push Not at hconst
    let ιc : Fin 3 → Fin mCoreHQ → Fin M_sub := fun _ i => ⟨i.1, by omega⟩
    have hιc : ∀ j, StrictMono (ιc j) := fun _ _ _ h => h
    obtain ⟨x, y, hne⟩ := mCoreHQ_support_nonconst (E := fun x => E (fun j => emb0 j (ι j (ιc j (x j)))) true)
      (fun x y => by
        rw [← hord _ _ true true]; simp only [or_true, and_true]
        exact ⟨fun h j => (hemb0 j).monotone ((hι j).monotone ((hιc j).monotone (h j))),
               fun h j => (hιc j).le_iff_le.mp ((hι j).le_iff_le.mp ((hemb0 j).le_iff_le.mp (h j)))⟩)
      (0, 1) (by norm_num)
    exact hne (hconst _ _)
  obtain ⟨ι0, k₀, sgn₀, isGrow, hι0, hsgn₀_val, hlex0⟩ :=
    hlex_her T (fun z => (E (fun j => emb0 j (z j)) true).supportFn (0, 1)) hh0_nonconst
  have hsgn₀_pos : sgn₀ = 1 :=
    hsgn₀_val (fun x y hxy => (subset_iff_supportFn_le T _ _).mp
      ((hord _ _ true true).mp ⟨fun j => (hemb0 j).monotone (hxy j), Or.inr rfl⟩) (0, 1))
  rw [hsgn₀_pos] at hlex0
  let π : Equiv.Perm (Fin 3) := Equiv.swap k₀ 0
  have hπ_k : π k₀ = 0 := Equiv.swap_apply_left k₀ 0
  have hπ_invol : ∀ j, π (π j) = j := fun j => Equiv.swap_apply_self k₀ 0 j
  let E' : (Fin 3 → Fin M_sub) → Bool → ShapeEllipseU T := fun x a => E (fun j => emb0 j (ι0 j (x (π j)))) a
  have hord' : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E' x a).toSet ⊆ (E' y b).toSet := fun x y a b => by
    rw [← hord]; constructor <;> rintro ⟨h, hab⟩
    · exact ⟨fun j => (hemb0 j).monotone ((hι0 j).monotone (h (π j))), hab⟩
    · exact ⟨fun j => by have := (hι0 (π j)).le_iff_le.mp ((hemb0 (π j)).le_iff_le.mp (h (π j))); simpa [hπ_invol] using this, hab⟩
  have hmono' : ∀ x y, x ≤ y → (E' x true).toSet ⊆ (E' y true).toSet := fun x y h => (hord' x y true true).mp ⟨h, Or.inr rfl⟩
  have hdisk' : ∀ z, (E' z true).toSet ⊆ unitDisk2DU T := fun z => hdisk _
  have hnd' : ∀ z, (E' z true).nearDisk sB := fun z => hnd _
  have hTypeA' : ∀ (B : Fin 3 → Fin (m_box + 2) → Fin M_sub), (∀ j, StrictMono (B j)) →
      let B_int : Fin 3 → Fin m_box → Fin M_sub := fun j i => B j ⟨i.1 + 1, by omega⟩
      M2Box hm1 E' B_int ≤ ofReal T k * A0Box hm1 E' B_int ∧
      a4Box hm1 E' B_int ≤ ofReal T k * A0Box hm1 E' B_int := fun B hB => by
    let B_orig : Fin 3 → Fin (m_box + 2) → Fin m_A := fun j t => emb0 j (ι0 j (B (π j) t))
    have hB_orig : ∀ j, StrictMono (B_orig j) := fun j a b h => hemb0 j (hι0 j (hB (π j) h))
    have hTA := hTypeA B_orig hB_orig
    have hEq_A0 : A0Box hm1 E' (fun j i => B j ⟨i.1 + 1, by omega⟩) = A0Box hm1 E (fun j i => B_orig j ⟨i.1 + 1, by omega⟩) := by
      unfold A0Box boxNorthNorm; apply le_antisymm
      · refine Finset.sup'_le _ _ fun z _ => ?_
        have hm := Finset.le_sup' (f := fun z' : Fin 3 → Fin m_box =>
          ((E (fun j => B_orig j ⟨m_box - 1 + 1, by omega⟩) true).northNorm (E (fun j => B_orig j ⟨(z' j).1 + 1, by omega⟩) true)).dualCoeff0)
          (Finset.mem_univ (fun j => z (π j)))
        exact hm
      · refine Finset.sup'_le _ _ fun z _ => ?_
        have hm := Finset.le_sup' (f := fun z' : Fin 3 → Fin m_box =>
          ((E' (fun j => B j ⟨m_box - 1 + 1, by omega⟩) true).northNorm (E' (fun j => B j ⟨(z' j).1 + 1, by omega⟩) true)).dualCoeff0)
          (Finset.mem_univ (fun j => z (π j)))
        refine le_trans (le_of_eq ?_) hm
        congr 1; apply congrArg₂ ShapeEllipseU.northNorm <;> (dsimp only [E', B_orig]; try (congr 2; ext j; simp [hπ_invol]))
    have hEq_M2 : M2Box hm1 E' (fun j i => B j ⟨i.1 + 1, by omega⟩) = M2Box hm1 E (fun j i => B_orig j ⟨i.1 + 1, by omega⟩) := by
      unfold M2Box boxNorthNorm; apply le_antisymm
      · refine Finset.sup'_le _ _ fun z _ => ?_
        have hm := Finset.le_sup' (f := fun z' : Fin 3 → Fin m_box =>
          max 0 ((E (fun j => B_orig j ⟨m_box - 1 + 1, by omega⟩) true).northNorm (E (fun j => B_orig j ⟨(z' j).1 + 1, by omega⟩) true)).dualCoeff2)
          (Finset.mem_univ (fun j => z (π j)))
        exact hm
      · refine Finset.sup'_le _ _ fun z _ => ?_
        have hm := Finset.le_sup' (f := fun z' : Fin 3 → Fin m_box =>
          max 0 ((E' (fun j => B j ⟨m_box - 1 + 1, by omega⟩) true).northNorm (E' (fun j => B j ⟨(z' j).1 + 1, by omega⟩) true)).dualCoeff2)
          (Finset.mem_univ (fun j => z (π j)))
        refine le_trans (le_of_eq ?_) hm
        congr 1; congr 1; apply congrArg₂ ShapeEllipseU.northNorm <;> (dsimp only [E', B_orig]; try (congr 2; ext j; simp [hπ_invol]))
    have hEq_a4 : a4Box hm1 E' (fun j i => B j ⟨i.1 + 1, by omega⟩) = a4Box hm1 E (fun j i => B_orig j ⟨i.1 + 1, by omega⟩) := by
      unfold a4Box boxNorthNorm; apply le_antisymm
      · refine Finset.sup'_le _ _ fun z _ => ?_
        have hm := Finset.le_sup' (f := fun z' : Fin 3 → Fin m_box =>
          ((E (fun j => B_orig j ⟨m_box - 1 + 1, by omega⟩) true).northNorm (E (fun j => B_orig j ⟨(z' j).1 + 1, by omega⟩) true)).dualCoeff4)
          (Finset.mem_univ (fun j => z (π j)))
        exact hm
      · refine Finset.sup'_le _ _ fun z _ => ?_
        have hm := Finset.le_sup' (f := fun z' : Fin 3 → Fin m_box =>
          ((E' (fun j => B j ⟨m_box - 1 + 1, by omega⟩) true).northNorm (E' (fun j => B j ⟨(z' j).1 + 1, by omega⟩) true)).dualCoeff4)
          (Finset.mem_univ (fun j => z (π j)))
        refine le_trans (le_of_eq ?_) hm
        congr 1; apply congrArg₂ ShapeEllipseU.northNorm <;> (dsimp only [E', B_orig]; try (congr 2; ext j; simp [hπ_invol]))
    exact ⟨by rw [hEq_A0, hEq_M2]; exact hTA.1, by rw [hEq_A0, hEq_a4]; exact hTA.2⟩
  -- Helper: extract infinitesimal witness angle `φ` for any `y ≰ z` in `E'`
  have hex_angle : ∀ y z : Fin 3 → Fin M_sub, ¬(y ≤ z) →
      ∃ φ : T.carrier, IsInfinitesimal φ ∧
        (E' z true).supportTheta (piU T / 2 + φ) < (E' y true).supportTheta (piU T / 2 + φ) := fun y z hnot => by
    have hnsub : ¬((E' y false).toSet ⊆ (E' z true).toSet) := fun h => hnot ((hord' y z false true).mpr h).1
    rw [subset_iff_supportTheta_le] at hnsub; push Not at hnsub
    rcases hnsub with ⟨θw, hθw⟩
    set uw := (cosU T θw, sinU T θw)
    have huw : uw.1 ^ 2 + uw.2 ^ 2 = 1 := cosU_sq_add_sinU_sq T θw
    have hθw' : (E' z true).supportFn uw < (E' y false).supportFn uw := hθw
    obtain ⟨hne, hwinf⟩ := hwit _ _ uw huw hθw'
    obtain ⟨φ, hφ_inf, hφ_c, hφ_s, _, _⟩ := witness_angle_of_stereo_inf huw hne hwinf
    have hAB := (subset_iff_supportTheta_le T (E' y false) (E' y true)).mp
      ((hord' y y false true).mp ⟨le_rfl, Or.inl rfl⟩) (piU T / 2 + φ)
    have heq_z : (E' z true).supportTheta (piU T / 2 + φ) = (E' z true).supportFn uw := by
      unfold supportTheta; rw [hφ_c, hφ_s]
    have heq_y : (E' y false).supportTheta (piU T / 2 + φ) = (E' y false).supportFn uw := by
      unfold supportTheta; rw [hφ_c, hφ_s]
    exact ⟨φ, hφ_inf, by linarith only [hθw', hAB, heq_z, heq_y]⟩
  -- Helper: `A0Box(B_int) ≤ 3 * (h₀(B_int top) - h₀(B_int bot))` for ANY `B_int`!
  have hA0_le_span : ∀ (B : Fin 3 → Fin (m_box + 2) → Fin M_sub), (∀ j, StrictMono (B j)) →
      let B_int : Fin 3 → Fin m_box → Fin M_sub := fun j i => B j ⟨i.1 + 1, by omega⟩
      A0Box hm1 E' B_int ≤ 3 * ((E' (fun j => B_int j ⟨m_box - 1, by omega⟩) true).supportFn (0, 1) -
        (E' (fun j => B_int j ⟨0, by omega⟩) true).supportFn (0, 1)) := fun B hB => by
    set B_int : Fin 3 → Fin m_box → Fin M_sub := fun j i => B j ⟨i.1 + 1, by omega⟩
    have hB_int : ∀ j, StrictMono (B_int j) := fun j a b h => hB j (by simp only [Fin.lt_def] at h ⊢; omega)
    refine Finset.sup'_le _ _ fun z _ => ?_
    have hzw := hmono' (fun j => B_int j (z j)) (fun j => B_int j ⟨m_box - 1, by omega⟩)
      fun j => (hB_int j).monotone (by change (z j).1 ≤ m_box - 1; omega)
    have hbz := hmono' (fun j => B_int j ⟨0, by omega⟩) (fun j => B_int j (z j))
      fun j => (hB_int j).monotone (by simp [Fin.le_def])
    obtain ⟨_, _, _, hA0_hi, _, _, _, _⟩ := northNorm_dualCoeffs_bridge _ _ sB hsB0 hsB_small hzw
      (hdisk' (fun j => B_int j ⟨m_box - 1, by omega⟩))
      (hnd' (fun j => B_int j (z j))) (hnd' (fun j => B_int j ⟨m_box - 1, by omega⟩))
    rw [a0Edge_eq_supportFn] at hA0_hi
    have h1 := (subset_iff_supportFn_le T _ _).mp hbz (0, 1)
    have h2 := (subset_iff_supportFn_le T _ _).mp hzw (0, 1)
    dsimp only [boxNorthNorm]
    nlinarith only [hA0_hi, h1, h2, hsB0, hsB_small]
  -- Permute `hlex0` to axis `0` of `E'`!
  let h0' : (Fin 3 → Fin M_sub) → T.carrier := fun x => (E' x true).supportFn (0, 1)
  have hlex' : IsLexFactor T M_sub h0' 0 1 20 isGrow := by
    have h1 := hlex0.permute π
    rw [hπ_k] at h1
    exact h1
  have hstrict' : ∀ x y : Fin 3 → Fin M_sub, x 0 < y 0 → h0' x < h0' y := fun x y hlt => by
    simpa only [one_mul] using hlex'.hlex_top x y hlt
  have hstep_pos' : ∀ (x : Fin 3 → Fin M_sub) (t : Fin M_sub) (ht : t.1 + 1 < M_sub),
      0 < h0' (Function.update x 0 ⟨t.1 + 1, ht⟩) - h0' (Function.update x 0 t) := fun x t ht => by
    simpa only [one_mul] using hlex'.hstep_pos x t ht
  -- Dispatch shrinking (`isGrow = false`) vs growing (`isGrow = true`)!
  cases hG : isGrow
  · -- **Branch 1 (Shrinking steps `C' = 20 > 10`):**
    let y : Fin 3 → Fin M_sub := ![⟨1, by omega⟩, ⟨2, by omega⟩, ⟨2, by omega⟩]
    let z : Fin 3 → Fin M_sub := ![⟨3, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩]
    let w : Fin 3 → Fin M_sub := ![⟨3, by omega⟩, ⟨2, by omega⟩, ⟨2, by omega⟩]
    obtain ⟨φ, hφ_inf, hφ_lt⟩ := hex_angle y z (fun h => by have h1 := h 1; simp only [y, z, Fin.le_def, Matrix.cons_val_one, Matrix.cons_val_zero] at h1; omega)
    have hshr' : ∀ (x y : Fin 3 → Fin M_sub) (t : Fin M_sub) (ht : t.1 + 2 < M_sub),
        10 * (h0' (Function.update y 0 ⟨t.1 + 2, ht⟩) - h0' (Function.update y 0 ⟨t.1 + 1, by omega⟩)) <
          h0' (Function.update x 0 ⟨t.1 + 1, by omega⟩) - h0' (Function.update x 0 t) := fun x y t ht => by
      have h1 := hlex'.hratio x y t (by omega) ht
      simp only [hG, Bool.false_eq_true, ↓reduceIte, one_mul, map_ofNat] at h1
      have hpos := hstep_pos' y ⟨t.1 + 1, by omega⟩ (by dsimp; omega)
      linarith only [h1, hpos]
    -- Geometric bound for shrinking steps: for any `x` and `1 ≤ a < b < M_sub`, `h0'(x[b]) - h0'(x[a]) ≤ (10/9) * step(x, a)`!
    have hgeom : ∀ (x : Fin 3 → Fin M_sub) (a b : ℕ) (hab : a < b) (hb : b < M_sub),
        h0' (Function.update x 0 ⟨b, hb⟩) - h0' (Function.update x 0 ⟨a, by omega⟩) ≤
          (10 / 9 : T.carrier) * (h0' (Function.update x 0 ⟨a + 1, by omega⟩) - h0' (Function.update x 0 ⟨a, by omega⟩)) := by
      intro x a b hab hb
      set step := fun s (hs : s + 1 < M_sub) => h0' (Function.update x 0 ⟨s + 1, hs⟩) - h0' (Function.update x 0 ⟨s, by omega⟩)
      have hdec : ∀ d : ℕ, ∀ (hd : a + d + 1 < M_sub),
          (10 : T.carrier) ^ d * step (a + d) hd ≤ step a (by omega) := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have h1 := ih (by omega)
          have h2 := hshr' x x ⟨a + d, by omega⟩ (by omega)
          have hst_pos : 0 < step (a + (d + 1)) hd := hstep_pos' x ⟨a + d + 1, by omega⟩ (by omega)
          have hpow : (10 : T.carrier) ^ (d + 1) * step (a + (d + 1)) hd = (10 : T.carrier) ^ d * (10 * step (a + (d + 1)) hd) := by ring
          rw [hpow]; exact le_trans (mul_le_mul_of_nonneg_left h2.le (by positivity)) h1
      have hsum : ∀ n : ℕ, (hn : a + n < M_sub) →
          h0' (Function.update x 0 ⟨a + n, hn⟩) - h0' (Function.update x 0 ⟨a, by omega⟩) ≤
            (10 / 9 : T.carrier) * (1 - (1 / 10 : T.carrier) ^ n) * step a (by omega) := by
        intro n; induction n with
        | zero => intro _; simp
        | succ n ih =>
          intro hn
          have h1 := ih (by omega)
          have h2 := hdec n (by omega)
          have hpow_pos : (0 : T.carrier) < 10 ^ n := by positivity
          have h3 : step (a + n) (by omega) ≤ (1 / 10 : T.carrier) ^ n * step a (by omega) := by
            rw [one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ hpow_pos]; linarith only [h2]
          have hst_a_pos : 0 < step a (by omega) := hstep_pos' x ⟨a, by omega⟩ (by dsimp; omega)
          have halg' : (10 / 9 : T.carrier) * (1 - (1 / 10 : T.carrier) ^ n) * step a (by omega) + (1 / 10 : T.carrier) ^ n * step a (by omega) =
              (10 / 9 : T.carrier) * (1 - (1 / 10 : T.carrier) ^ (n + 1)) * step a (by omega) := by ring
          have hupd : Function.update x 0 ⟨a + (n + 1), hn⟩ = Function.update x 0 ⟨a + n + 1, by omega⟩ := by
            ext j; by_cases hj : j = 0 <;> simp [hj]; omega
          have ht : h0' (Function.update x 0 ⟨a + n + 1, by omega⟩) - h0' (Function.update x 0 ⟨a, by omega⟩) =
              (h0' (Function.update x 0 ⟨a + n, by omega⟩) - h0' (Function.update x 0 ⟨a, by omega⟩)) + step (a + n) (by omega) := by
            dsimp only [step]; ring
          rw [hupd, ht]
          linarith only [h1, h3, halg']
      have hres := hsum (b - a) (by omega)
      have hupd : Function.update x 0 ⟨a + (b - a), by omega⟩ = Function.update x 0 ⟨b, hb⟩ := by
        ext j; by_cases hj : j = 0 <;> simp [hj]; omega
      rw [hupd] at hres
      have hst_a_pos : 0 < step a (by omega) := hstep_pos' x ⟨a, by omega⟩ (by dsimp; omega)
      have hpow_nn : (0 : T.carrier) ≤ (1 / 10 : T.carrier) ^ (b - a) := by positivity
      nlinarith only [hres, hst_a_pos, hpow_nn]
    -- Define `B_P` (`B_P_int = [1, m_box] × [2, m_box + 1]²`) and `B_N` (`B_N_int = [3, m_box + 2] × [1, m_box]²`)
    let B_P : Fin 3 → Fin (m_box + 2) → Fin M_sub := fun j t => if j = 0 then ⟨t.1, by omega⟩ else ⟨t.1 + 1, by omega⟩
    let B_N : Fin 3 → Fin (m_box + 2) → Fin M_sub := fun j t => if j = 0 then ⟨t.1 + 2, by omega⟩ else ⟨t.1, by omega⟩
    have hBP : ∀ j, StrictMono (B_P j) := fun j a b h => by by_cases hj : j = 0 <;> simp only [B_P, hj, ↓reduceIte, Fin.lt_def] <;> have : a.1 < b.1 := h <;> omega
    have hBN : ∀ j, StrictMono (B_N j) := fun j a b h => by by_cases hj : j = 0 <;> simp only [B_N, hj, ↓reduceIte, Fin.lt_def] <;> have : a.1 < b.1 := h <;> omega
    set BP_int : Fin 3 → Fin m_box → Fin M_sub := fun j i => B_P j ⟨i.1 + 1, by omega⟩
    set BN_int : Fin 3 → Fin m_box → Fin M_sub := fun j i => B_N j ⟨i.1 + 1, by omega⟩
    have hBP_int : ∀ j, StrictMono (BP_int j) := fun j a b h => hBP j (by simp only [Fin.lt_def] at h ⊢; omega)
    have hBN_int : ∀ j, StrictMono (BN_int j) := fun j a b h => hBN j (by simp only [Fin.lt_def] at h ⊢; omega)
    set P0 := a0Edge (E' y true) (E' w true)
    have hP0_ge_step : h0' (Function.update y 0 ⟨2, by omega⟩) - h0' y ≤ P0 := by
      dsimp only [P0]; rw [a0Edge_eq_supportFn]
      have h1 : h0' (Function.update y 0 ⟨2, by omega⟩) < h0' w := hstrict' _ w (by simp [w])
      linarith
    have hy_step_pos : 0 < h0' (Function.update y 0 ⟨2, by omega⟩) - h0' y := by
      have hy0 : Function.update y 0 ⟨1, by omega⟩ = y := by ext j; fin_cases j <;> simp [y]
      have h1 := hstep_pos' y ⟨1, by omega⟩ (by change 1 + 1 < M_sub; omega)
      rwa [hy0] at h1
    -- `A0Box(BP_int) ≤ 4 * P0`
    have hA0P : A0Box hm1 E' BP_int ≤ 4 * P0 := by
      have hspan : A0Box hm1 E' BP_int ≤ 3 * (h0' (fun j => BP_int j ⟨m_box - 1, by omega⟩) - h0' (fun j => BP_int j ⟨0, by omega⟩)) :=
        hA0_le_span B_P hBP
      have hbot : (fun j => BP_int j ⟨0, by omega⟩) = y := by ext j; fin_cases j <;> simp [BP_int, B_P, y]
      rw [hbot] at hspan
      have htop_lt : h0' (fun j => BP_int j ⟨m_box - 1, by omega⟩) < h0' (Function.update y 0 ⟨m_box + 1, by omega⟩) :=
        hstrict' (fun j => BP_int j ⟨m_box - 1, by omega⟩) (Function.update y 0 ⟨m_box + 1, by omega⟩)
          (Fin.lt_def.mpr (by simp only [BP_int, B_P, Function.update_self, ↓reduceIte]; omega))
      have hgy := hgeom y 1 (m_box + 1) (by omega) (by omega)
      have hy0 : Function.update y 0 ⟨1, by omega⟩ = y := by ext j; fin_cases j <;> simp [y]
      rw [hy0] at hgy
      linarith only [hspan, htop_lt, hgy, hP0_ge_step, hy_step_pos]
    -- `N0 = h0' w - h0' z < (1 / 100) * P0` AND `A0Box(BN_int) ≤ (1 / 20) * P0`
    have hstep3_lt : ∀ q : Fin 3 → Fin M_sub,
        h0' (Function.update q 0 ⟨4, by omega⟩) - h0' (Function.update q 0 ⟨3, by omega⟩) < (1 / 100 : T.carrier) * P0 := fun q => by
      have h1 := hshr' y (Function.update q 0 ⟨3, by omega⟩) ⟨1, by omega⟩ (by change 1 + 2 < M_sub; omega)
      have h2 := hshr' (Function.update q 0 ⟨3, by omega⟩) q ⟨2, by omega⟩ (by change 2 + 2 < M_sub; omega)
      have hy0 : Function.update y 0 ⟨1, by omega⟩ = y := by ext j; fin_cases j <;> simp [y]
      rw [hy0] at h1; simp only [Function.update_idem] at h1 h2
      linarith only [h1, h2, hP0_ge_step]
    have hN0_lt : a0Edge (E' z true) (E' w true) < (1 / 100 : T.carrier) * P0 := by
      rw [a0Edge_eq_supportFn]
      have h1 : h0' w < h0' (Function.update z 0 ⟨4, by omega⟩) := hstrict' w _ (by simp [w])
      have hz0 : Function.update z 0 ⟨3, by omega⟩ = z := by ext j; fin_cases j <;> simp [z]
      have h2 := hstep3_lt z; rw [hz0] at h2; linarith only [h1, h2]
    have hA0N : A0Box hm1 E' BN_int ≤ (1 / 20 : T.carrier) * P0 := by
      have hspan : A0Box hm1 E' BN_int ≤ 3 * (h0' (fun j => BN_int j ⟨m_box - 1, by omega⟩) - h0' (fun j => BN_int j ⟨0, by omega⟩)) :=
        hA0_le_span B_N hBN
      have hbot : (fun j => BN_int j ⟨0, by omega⟩) = z := by ext j; fin_cases j <;> simp [BN_int, B_N, z]
      rw [hbot] at hspan
      have htop_lt : h0' (fun j => BN_int j ⟨m_box - 1, by omega⟩) < h0' (Function.update z 0 ⟨m_box + 3, by omega⟩) :=
        hstrict' (fun j => BN_int j ⟨m_box - 1, by omega⟩) (Function.update z 0 ⟨m_box + 3, by omega⟩)
          (Fin.lt_def.mpr (by simp only [BN_int, B_N, Function.update_self, ↓reduceIte]; omega))
      have hgz := hgeom z 3 (m_box + 3) (by omega) (by omega)
      have hz0 : Function.update z 0 ⟨3, by omega⟩ = z := by ext j; fin_cases j <;> simp [z]
      have h31 : Function.update z 0 ⟨3 + 1, by omega⟩ = Function.update z 0 ⟨4, by omega⟩ := by ext j; by_cases hj : j = 0 <;> simp [hj]
      rw [hz0, h31] at hgz
      have h3 := hstep3_lt z; rw [hz0] at h3
      linarith only [hspan, htop_lt, hgz, h3, hP0_ge_step, hy_step_pos]
    have hP_app := typeA_box_inf_angle_approx hm1 hBP_int hmono' hdisk' hsB0 hsB_inf hnd' k hk (hTypeA' B_P hBP)
      (z₁ := ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]) (z₂ := ![⟨2, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩])
      (fun j => by fin_cases j <;> simp [Fin.le_def]) hφ_inf (by norm_num : (0 : ℝ) < 1 / 100)
    have hN_app := typeA_box_inf_angle_approx hm1 hBN_int hmono' hdisk' hsB0 hsB_inf hnd' k hk (hTypeA' B_N hBN)
      (z₁ := ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]) (z₂ := ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩])
      (fun j => by fin_cases j <;> simp [Fin.le_def]) hφ_inf (by norm_num : (0 : ℝ) < 1 / 10)
    have hy_eq : (fun j => BP_int j ((![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩] : Fin 3 → Fin m_box) j)) = y := by ext j; fin_cases j <;> simp [BP_int, B_P, y]
    have hw_eq1 : (fun j => BP_int j ((![⟨2, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩] : Fin 3 → Fin m_box) j)) = w := by ext j; fin_cases j <;> simp [BP_int, B_P, w]
    have hz_eq : (fun j => BN_int j ((![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩] : Fin 3 → Fin m_box) j)) = z := by ext j; fin_cases j <;> simp [BN_int, B_N, z]
    have hw_eq2 : (fun j => BN_int j ((![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩] : Fin 3 → Fin m_box) j)) = w := by ext j; fin_cases j <;> simp [BN_int, B_N, w]
    rw [hy_eq, hw_eq1] at hP_app; rw [hz_eq, hw_eq2] at hN_app
    rw [map_div₀, map_one, map_ofNat] at hP_app hN_app
    have hP_lo := (abs_le.mp hP_app).1; have hN_hi := (abs_le.mp hN_app).2
    have hPN_eq : npDiff (E' y true) (E' w true) φ - npDiff (E' z true) (E' w true) φ =
        (E' z true).supportTheta (piU T / 2 + φ) - (E' y true).supportTheta (piU T / 2 + φ) := by unfold npDiff; ring
    linarith only [hP_lo, hN_hi, hA0P, hA0N, hN0_lt, hP0_ge_step, hy_step_pos, hPN_eq, hφ_lt]
  · -- **Branch 3 (Growing steps `C' = 10`):**
    -- `y = (m_box + 1, m_box + 1, m_box + 1) ≰ (2 * m_box, m_box, m_box) = z` (0-indexed!),
    -- meet `m0 = (m_box + 1, m_box, m_box)`,
    -- `B_P` (`B_P_int = [m_box + 1, 2 * m_box] × [1, m_box]²`, top corner `z`),
    -- `B_N` (`B_N_int = [2, m_box + 1] × [2, m_box + 1]²`, top slice `m_box + 1`)!
    let y : Fin 3 → Fin M_sub := ![⟨m_box + 1, by omega⟩, ⟨m_box + 1, by omega⟩, ⟨m_box + 1, by omega⟩]
    let z : Fin 3 → Fin M_sub := ![⟨2 * m_box, by omega⟩, ⟨m_box, by omega⟩, ⟨m_box, by omega⟩]
    let m0 : Fin 3 → Fin M_sub := ![⟨m_box + 1, by omega⟩, ⟨m_box, by omega⟩, ⟨m_box, by omega⟩]
    obtain ⟨φ, hφ_inf, hφ_lt⟩ := hex_angle y z (fun h => by have h1 := h 1; simp only [y, z, Fin.le_def, Matrix.cons_val_one, Matrix.cons_val_zero] at h1; omega)
    have hgrw' : ∀ (x y : Fin 3 → Fin M_sub) (t : Fin M_sub) (ht : t.1 + 2 < M_sub),
        10 * (h0' (Function.update x 0 ⟨t.1 + 1, by omega⟩) - h0' (Function.update x 0 t)) <
          h0' (Function.update y 0 ⟨t.1 + 2, ht⟩) - h0' (Function.update y 0 ⟨t.1 + 1, by omega⟩) := fun x y t ht => by
      have h1 := hlex'.hratio x y t (by omega) ht
      simp only [hG, ↓reduceIte, one_mul, map_ofNat] at h1
      have hpos := hstep_pos' x t (by omega)
      linarith only [h1, hpos]
    have hgeom : ∀ (x : Fin 3 → Fin M_sub) (a b : ℕ) (hab : a < b) (hb : b < M_sub),
        h0' (Function.update x 0 ⟨b, hb⟩) - h0' (Function.update x 0 ⟨a, by omega⟩) ≤
          (10 / 9 : T.carrier) * (h0' (Function.update x 0 ⟨b, hb⟩) - h0' (Function.update x 0 ⟨b - 1, by omega⟩)) := by
      intro x a b hab hb
      set step := fun s (hs : s + 1 < M_sub) => h0' (Function.update x 0 ⟨s + 1, hs⟩) - h0' (Function.update x 0 ⟨s, by omega⟩)
      have hdec : ∀ d : ℕ, d ≤ b - 1 →
          (10 : T.carrier) ^ d * step (b - 1 - d) (by omega) ≤ step (b - 1) (by omega) := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have h1 := ih (by omega)
          have h2 := hgrw' x x ⟨b - 1 - (d + 1), by omega⟩ (by dsimp; omega)
          have h2' : 10 * step (b - 1 - (d + 1)) (by omega) ≤ step (b - 1 - d) (by omega) := by
            dsimp only [step]
            have hu1 : Function.update x 0 ⟨b - 1 - (d + 1) + 1, by omega⟩ = Function.update x 0 ⟨b - 1 - d, by omega⟩ := by
              ext j; by_cases hj : j = 0 <;> simp [hj]; omega
            have hu2 : Function.update x 0 ⟨b - 1 - (d + 1) + 2, by omega⟩ = Function.update x 0 ⟨b - 1 - d + 1, by omega⟩ := by
              ext j; by_cases hj : j = 0 <;> simp [hj]; omega
            rw [hu1]; rw [hu1, hu2] at h2; exact h2.le
          have hpow : (10 : T.carrier) ^ (d + 1) * step (b - 1 - (d + 1)) (by omega) =
              (10 : T.carrier) ^ d * (10 * step (b - 1 - (d + 1)) (by omega)) := by ring
          rw [hpow]; exact le_trans (mul_le_mul_of_nonneg_left h2' (by positivity)) h1
      have hsum : ∀ n : ℕ, n ≤ b →
          h0' (Function.update x 0 ⟨b, hb⟩) - h0' (Function.update x 0 ⟨b - n, by omega⟩) ≤
            (10 / 9 : T.carrier) * (1 - (1 / 10 : T.carrier) ^ n) * step (b - 1) (by omega) := by
        intro n; induction n with
        | zero => intro _; simp
        | succ n ih =>
          intro hn
          have h1 := ih (by omega)
          have h2 := hdec n (by omega)
          have hpow_pos : (0 : T.carrier) < 10 ^ n := by positivity
          have h3 : step (b - 1 - n) (by omega) ≤ (1 / 10 : T.carrier) ^ n * step (b - 1) (by omega) := by
            rw [one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ hpow_pos]; linarith only [h2]
          have halg' : (10 / 9 : T.carrier) * (1 - (1 / 10 : T.carrier) ^ n) * step (b - 1) (by omega) + (1 / 10 : T.carrier) ^ n * step (b - 1) (by omega) =
              (10 / 9 : T.carrier) * (1 - (1 / 10 : T.carrier) ^ (n + 1)) * step (b - 1) (by omega) := by ring
          have hupd1 : Function.update x 0 ⟨b - (n + 1), by omega⟩ = Function.update x 0 ⟨b - 1 - n, by omega⟩ := by
            ext j; by_cases hj : j = 0 <;> simp [hj]; omega
          have hupd2 : Function.update x 0 ⟨b - 1 - n + 1, by omega⟩ = Function.update x 0 ⟨b - n, by omega⟩ := by
            ext j; by_cases hj : j = 0 <;> simp [hj]; omega
          have ht : h0' (Function.update x 0 ⟨b, hb⟩) - h0' (Function.update x 0 ⟨b - (n + 1), by omega⟩) =
              (h0' (Function.update x 0 ⟨b, hb⟩) - h0' (Function.update x 0 ⟨b - n, by omega⟩)) + step (b - 1 - n) (by omega) := by
            dsimp only [step]; rw [hupd1, hupd2]; ring
          rw [ht]
          linarith only [h1, h3, halg']
      have hres := hsum (b - a) (by omega)
      have hupd_ba : Function.update x 0 ⟨b - (b - a), by omega⟩ = Function.update x 0 ⟨a, by omega⟩ := by
        ext j; by_cases hj : j = 0 <;> simp [hj]; omega
      rw [hupd_ba] at hres
      have hb1 : b - 1 + 1 = b := by omega
      have hst_pos : 0 < step (b - 1) (by omega) := hstep_pos' x ⟨b - 1, by omega⟩ (by dsimp; omega)
      have hpow_nn : (0 : T.carrier) ≤ (1 / 10 : T.carrier) ^ (b - a) := by positivity
      have hst_eq : step (b - 1) (by omega) = h0' (Function.update x 0 ⟨b, hb⟩) - h0' (Function.update x 0 ⟨b - 1, by omega⟩) := by
        dsimp only [step]; simp only [hb1]
      rw [hst_eq] at hres hst_pos
      nlinarith only [hres, hst_pos, hpow_nn]
    let B_P : Fin 3 → Fin (m_box + 2) → Fin M_sub := fun j t => if j = 0 then ⟨t.1 + m_box, by omega⟩ else ⟨t.1, by omega⟩
    let B_N : Fin 3 → Fin (m_box + 2) → Fin M_sub := fun j t => ⟨t.1 + 1, by omega⟩
    have hBP : ∀ j, StrictMono (B_P j) := fun j a b h => by by_cases hj : j = 0 <;> simp only [B_P, hj, ↓reduceIte, Fin.lt_def] <;> have : a.1 < b.1 := h <;> omega
    have hBN : ∀ j, StrictMono (B_N j) := fun _ a b h => by simp only [B_N, Fin.lt_def]; have : a.1 < b.1 := h; omega
    set BP_int : Fin 3 → Fin m_box → Fin M_sub := fun j i => B_P j ⟨i.1 + 1, by omega⟩
    set BN_int : Fin 3 → Fin m_box → Fin M_sub := fun j i => B_N j ⟨i.1 + 1, by omega⟩
    have hBP_int : ∀ j, StrictMono (BP_int j) := fun j a b h => hBP j (by simp only [Fin.lt_def] at h ⊢; omega)
    have hBN_int : ∀ j, StrictMono (BN_int j) := fun j a b h => hBN j (by simp only [Fin.lt_def] at h ⊢; omega)
    set P0 := a0Edge (E' m0 true) (E' z true)
    have hz_step_pos : 0 < h0' z - h0' (Function.update z 0 ⟨2 * m_box - 1, by omega⟩) := by
      have hz0 : Function.update z 0 ⟨2 * m_box - 1 + 1, by omega⟩ = z := by ext j; fin_cases j <;> simp [z]; omega
      simpa [hz0] using hstep_pos' z ⟨2 * m_box - 1, by omega⟩ (by dsimp; omega)
    have hP0_ge_step : h0' z - h0' (Function.update z 0 ⟨2 * m_box - 1, by omega⟩) ≤ P0 := by
      dsimp only [P0]; rw [a0Edge_eq_supportFn]
      have h1 : h0' m0 < h0' (Function.update z 0 ⟨2 * m_box - 1, by omega⟩) := hstrict' m0 _ (by simp [m0]; omega)
      linarith
    have hA0P : A0Box hm1 E' BP_int ≤ 4 * P0 := by
      have hspan : A0Box hm1 E' BP_int ≤ 3 * (h0' (fun j => BP_int j ⟨m_box - 1, by omega⟩) - h0' (fun j => BP_int j ⟨0, by omega⟩)) :=
        hA0_le_span B_P hBP
      have htop : (fun j => BP_int j ⟨m_box - 1, by omega⟩) = z := by ext j; fin_cases j <;> simp [BP_int, B_P, z] <;> omega
      rw [htop] at hspan
      have hbot_gt : h0' (Function.update z 0 ⟨m_box, by omega⟩) < h0' (fun j => BP_int j ⟨0, by omega⟩) :=
        hstrict' (Function.update z 0 ⟨m_box, by omega⟩) (fun j => BP_int j ⟨0, by omega⟩)
          (Fin.lt_def.mpr (by simp only [BP_int, B_P, Function.update_self, ↓reduceIte]; omega))
      have hgz := hgeom z m_box (2 * m_box) (by omega) (by omega)
      have hz0 : Function.update z 0 ⟨2 * m_box, by omega⟩ = z := by ext j; fin_cases j <;> simp [z]
      rw [hz0] at hgz
      linarith only [hspan, hbot_gt, hgz, hP0_ge_step, hz_step_pos]
    have hstepm_lt : ∀ q : Fin 3 → Fin M_sub,
        h0' (Function.update q 0 ⟨m_box + 1, by omega⟩) - h0' (Function.update q 0 ⟨m_box, by omega⟩) < (1 / 100 : T.carrier) * P0 := fun q => by
      have hchain : ∀ d : ℕ, 1 ≤ d → ∀ (hd : m_box + d + 1 ≤ 2 * m_box),
          (10 : T.carrier) ^ d * (h0' (Function.update q 0 ⟨m_box + 1, by omega⟩) - h0' (Function.update q 0 ⟨m_box, by omega⟩)) ≤
            h0' (Function.update z 0 ⟨m_box + d + 1, by omega⟩) - h0' (Function.update z 0 ⟨m_box + d, by omega⟩) := by
        intro d; induction d with
        | zero => intro h0; omega
        | succ d ih =>
          intro _ hd
          rcases Nat.eq_zero_or_pos d with rfl | hd_pos
          · simp only [pow_one, Nat.zero_add]
            exact (hgrw' q z ⟨m_box, by omega⟩ (by dsimp; omega)).le
          · have hprev := ih hd_pos (by omega)
            have hnext := hgrw' z z ⟨m_box + d, by omega⟩ (by dsimp; omega)
            have hupd1 : Function.update z 0 ⟨m_box + (d + 1), by omega⟩ = Function.update z 0 ⟨m_box + d + 1, by omega⟩ := by
              ext j; by_cases hj : j = 0 <;> simp [hj]; omega
            have hupd2 : Function.update z 0 ⟨m_box + (d + 1) + 1, by omega⟩ = Function.update z 0 ⟨m_box + d + 2, by omega⟩ := by
              ext j; by_cases hj : j = 0 <;> simp [hj]; omega
            rw [hupd1, hupd2]
            have hpow : (10 : T.carrier) ^ (d + 1) * (h0' (Function.update q 0 ⟨m_box + 1, by omega⟩) - h0' (Function.update q 0 ⟨m_box, by omega⟩)) =
                10 * ((10 : T.carrier) ^ d * (h0' (Function.update q 0 ⟨m_box + 1, by omega⟩) - h0' (Function.update q 0 ⟨m_box, by omega⟩))) := by ring
            rw [hpow]; linarith only [hprev, hnext]
      have hc := hchain (m_box - 1) (by omega) (by omega)
      have hupd1 : Function.update z 0 ⟨m_box + (m_box - 1) + 1, by omega⟩ = z := by ext j; fin_cases j <;> simp [z]; omega
      have hupd2 : Function.update z 0 ⟨m_box + (m_box - 1), by omega⟩ = Function.update z 0 ⟨2 * m_box - 1, by omega⟩ := by
        ext j; by_cases hj : j = 0 <;> simp [hj]; omega
      rw [hupd1, hupd2] at hc
      have h100 : (100 : T.carrier) < (10 : T.carrier) ^ (m_box - 1) := by
        have h2 : (100 : T.carrier) < 10 ^ 3 := by norm_num
        exact lt_of_lt_of_le h2 (pow_le_pow_right₀ (by norm_num) (by omega))
      have hq_pos : 0 < h0' (Function.update q 0 ⟨m_box + 1, by omega⟩) - h0' (Function.update q 0 ⟨m_box, by omega⟩) :=
        hstep_pos' q ⟨m_box, by omega⟩ (by dsimp; omega)
      have hlt := lt_of_lt_of_le (mul_lt_mul_of_pos_right h100 hq_pos) hc
      linarith only [hlt, hP0_ge_step]
    have hN0_lt : a0Edge (E' m0 true) (E' y true) < (1 / 100 : T.carrier) * P0 := by
      rw [a0Edge_eq_supportFn]
      have h1 : h0' (Function.update y 0 ⟨m_box, by omega⟩) < h0' m0 := hstrict' _ m0 (by simp [m0])
      have hy0 : Function.update y 0 ⟨m_box + 1, by omega⟩ = y := by ext j; fin_cases j <;> simp [y]
      have h2 := hstepm_lt y; rw [hy0] at h2; linarith only [h1, h2]
    have hA0N : A0Box hm1 E' BN_int ≤ (1 / 20 : T.carrier) * P0 := by
      have hspan : A0Box hm1 E' BN_int ≤ 3 * (h0' (fun j => BN_int j ⟨m_box - 1, by omega⟩) - h0' (fun j => BN_int j ⟨0, by omega⟩)) :=
        hA0_le_span B_N hBN
      have htop : (fun j => BN_int j ⟨m_box - 1, by omega⟩) = y := by ext j; fin_cases j <;> simp [BN_int, B_N, y] <;> omega
      rw [htop] at hspan
      have hbot_gt : h0' (Function.update y 0 ⟨1, by omega⟩) < h0' (fun j => BN_int j ⟨0, by omega⟩) :=
        hstrict' (Function.update y 0 ⟨1, by omega⟩) (fun j => BN_int j ⟨0, by omega⟩)
          (Fin.lt_def.mpr (by simp only [BN_int, B_N, Function.update_self]; omega))
      have hgy := hgeom y 1 (m_box + 1) (by omega) (by omega)
      have hy0 : Function.update y 0 ⟨m_box + 1, by omega⟩ = y := by ext j; fin_cases j <;> simp [y]
      have hm11 : Function.update y 0 ⟨m_box + 1 - 1, by omega⟩ = Function.update y 0 ⟨m_box, by omega⟩ := by
        ext j; by_cases hj : j = 0 <;> simp [hj]
      rw [hy0, hm11] at hgy
      have h3 := hstepm_lt y; rw [hy0] at h3
      linarith only [hspan, hbot_gt, hgy, h3, hP0_ge_step, hz_step_pos]
    have hP_app := typeA_box_inf_angle_approx hm1 hBP_int hmono' hdisk' hsB0 hsB_inf hnd' k hk (hTypeA' B_P hBP)
      (z₁ := ![⟨0, by omega⟩, ⟨m_box - 1, by omega⟩, ⟨m_box - 1, by omega⟩])
      (z₂ := ![⟨m_box - 1, by omega⟩, ⟨m_box - 1, by omega⟩, ⟨m_box - 1, by omega⟩])
      (fun j => by fin_cases j <;> simp [Fin.le_def]) hφ_inf (by norm_num : (0 : ℝ) < 1 / 100)
    have hN_app := typeA_box_inf_angle_approx hm1 hBN_int hmono' hdisk' hsB0 hsB_inf hnd' k hk (hTypeA' B_N hBN)
      (z₁ := ![⟨m_box - 1, by omega⟩, ⟨m_box - 2, by omega⟩, ⟨m_box - 2, by omega⟩])
      (z₂ := ![⟨m_box - 1, by omega⟩, ⟨m_box - 1, by omega⟩, ⟨m_box - 1, by omega⟩])
      (fun j => by fin_cases j <;> simp [Fin.le_def] <;> omega) hφ_inf (by norm_num : (0 : ℝ) < 1 / 10)
    have hm0_eq1 : (fun j => BP_int j ((![⟨0, by omega⟩, ⟨m_box - 1, by omega⟩, ⟨m_box - 1, by omega⟩] : Fin 3 → Fin m_box) j)) = m0 := by
      ext j; fin_cases j <;> simp [BP_int, B_P, m0] <;> omega
    have hz_eq : (fun j => BP_int j ((![⟨m_box - 1, by omega⟩, ⟨m_box - 1, by omega⟩, ⟨m_box - 1, by omega⟩] : Fin 3 → Fin m_box) j)) = z := by
      ext j; fin_cases j <;> simp [BP_int, B_P, z] <;> omega
    have hm0_eq2 : (fun j => BN_int j ((![⟨m_box - 1, by omega⟩, ⟨m_box - 2, by omega⟩, ⟨m_box - 2, by omega⟩] : Fin 3 → Fin m_box) j)) = m0 := by
      ext j; fin_cases j <;> simp [BN_int, B_N, m0] <;> omega
    have hy_eq : (fun j => BN_int j ((![⟨m_box - 1, by omega⟩, ⟨m_box - 1, by omega⟩, ⟨m_box - 1, by omega⟩] : Fin 3 → Fin m_box) j)) = y := by
      ext j; fin_cases j <;> simp [BN_int, B_N, y] <;> omega
    rw [hm0_eq1, hz_eq] at hP_app; rw [hm0_eq2, hy_eq] at hN_app
    rw [map_div₀, map_one, map_ofNat] at hP_app hN_app
    have hP_lo := (abs_le.mp hP_app).1; have hN_hi := (abs_le.mp hN_app).2
    have hPN_eq : npDiff (E' m0 true) (E' z true) φ - npDiff (E' m0 true) (E' y true) φ =
        (E' z true).supportTheta (piU T / 2 + φ) - (E' y true).supportTheta (piU T / 2 + φ) := by unfold npDiff; ring
    linarith only [hP_lo, hN_hi, hA0P, hA0N, hN0_lt, hP0_ge_step, hz_step_pos, hPN_eq, hφ_lt]

/-! ### Part 2: Ceiling Normalized Dual-Quartic Zero-Set Dichotomy (`|Z(F)| ≤ 2`) -/

/-- Homogenized dual quartic on `S¹`: `Q_hom(c, p) = c₀ (1 + p₂)² + c₁ p₁ (1 + p₂) + c₂ p₁² + c₃ p₁ (1 - p₂) + c₄ (1 - p₂)²`. -/
def qHomReal (c0 c1 c2 c3 c4 : ℝ) (p : ℝ × ℝ) : ℝ :=
  c0 * (1 + p.2) ^ 2 + c1 * p.1 * (1 + p.2) + c2 * p.1 ^ 2 + c3 * p.1 * (1 - p.2) + c4 * (1 - p.2) ^ 2

/-- Real algebra: a nonnegative quartic `P(w) = c₀ + c₁ w + c₂ w² + c₃ w³ + c₄ w⁴ ≥ 0` on `ℝ`
with `max |c_k| = 1` has at most TWO distinct zeros on `S¹_ℝ` (via `qHomReal`). -/
lemma qHomReal_at_most_two_zeros {c0 c1 c2 c3 c4 : ℝ}
    (hmax : max (max |c0| |c1|) (max (max |c2| |c3|) |c4|) = 1)
    (hnn : ∀ w : ℝ, 0 ≤ c0 + c1 * w + c2 * w ^ 2 + c3 * w ^ 3 + c4 * w ^ 4) :
    ∀ p₁ p₂ p₃ : ℝ × ℝ,
      p₁.1 ^ 2 + p₁.2 ^ 2 = 1 → p₂.1 ^ 2 + p₂.2 ^ 2 = 1 → p₃.1 ^ 2 + p₃.2 ^ 2 = 1 →
      qHomReal c0 c1 c2 c3 c4 p₁ = 0 → qHomReal c0 c1 c2 c3 c4 p₂ = 0 → qHomReal c0 c1 c2 c3 c4 p₃ = 0 →
      p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃ := by
  have hP_double : ∀ r : ℝ, c0 + c1 * r + c2 * r ^ 2 + c3 * r ^ 3 + c4 * r ^ 4 = 0 →
      ∃ b0 b1 b2 : ℝ, ∀ w : ℝ, c0 + c1 * w + c2 * w ^ 2 + c3 * w ^ 3 + c4 * w ^ 4 =
        (w - r) ^ 2 * (b0 + b1 * w + b2 * w ^ 2) := fun r hr => by
    -- Expand `P(r + t) = P(r) + P'(r) t + t^2 (A + B t + c4 t^2)`; nonnegativity forces `P'(r) = 0`!
    set d1 := c1 + 2 * c2 * r + 3 * c3 * r ^ 2 + 4 * c4 * r ^ 3
    set d2 := c2 + 3 * c3 * r + 6 * c4 * r ^ 2
    set d3 := c3 + 4 * c4 * r
    have hexp : ∀ t : ℝ, c0 + c1 * (r + t) + c2 * (r + t) ^ 2 + c3 * (r + t) ^ 3 + c4 * (r + t) ^ 4 =
        d1 * t + d2 * t ^ 2 + d3 * t ^ 3 + c4 * t ^ 4 := fun t => by
      have hid : c0 + c1 * (r + t) + c2 * (r + t) ^ 2 + c3 * (r + t) ^ 3 + c4 * (r + t) ^ 4 =
          (c0 + c1 * r + c2 * r ^ 2 + c3 * r ^ 3 + c4 * r ^ 4) +
          d1 * t + d2 * t ^ 2 + d3 * t ^ 3 + c4 * t ^ 4 := by dsimp only [d1, d2, d3]; ring
      rw [hid, hr, zero_add]
    have hd1 : d1 = 0 := by
      by_contra hne
      set M := |d2| + |d3| + |c4| + 1
      set ε := min 1 (|d1| / (2 * M))
      have hM : 0 < M := by positivity
      have hε : 0 < ε := lt_min zero_lt_one (div_pos (abs_pos.mpr hne) (by positivity))
      set t := if 0 < d1 then -ε else ε
      have ht_abs : |t| = ε := by dsimp only [t]; split_ifs <;> simp [abs_of_pos hε]
      have ht_le1 : |t| ≤ 1 := by rw [ht_abs]; exact min_le_left _ _
      have hd1t : d1 * t = -(|d1| * ε) := by
        dsimp only [t]; split_ifs with h
        · rw [abs_of_pos h]; ring
        · push Not at h; rw [abs_of_nonpos h]; ring
      have hrem : |d2 * t ^ 2 + d3 * t ^ 3 + c4 * t ^ 4| ≤ M * ε ^ 2 := by
        have h1 := abs_add_le (d2 * t ^ 2 + d3 * t ^ 3) (c4 * t ^ 4)
        have h2 := abs_add_le (d2 * t ^ 2) (d3 * t ^ 3)
        simp only [abs_mul, abs_pow, ht_abs] at h1 h2
        have h3 : ε ^ 3 ≤ ε ^ 2 := by nlinarith only [hε, min_le_left (1 : ℝ) (|d1| / (2 * M))]
        have h4 : ε ^ 4 ≤ ε ^ 2 := by nlinarith only [h3, hε, min_le_left (1 : ℝ) (|d1| / (2 * M))]
        dsimp only [M]; nlinarith only [h1, h2, h3, h4, abs_nonneg d2, abs_nonneg d3, abs_nonneg c4, hε]
      have hMε : M * ε ^ 2 ≤ (1 / 2) * |d1| * ε := by
        have h1 : ε ≤ |d1| / (2 * M) := min_le_right _ _
        have h2 : ε * (2 * M) ≤ |d1| := (le_div_iff₀ (by positivity)).mp h1
        nlinarith only [h2, hε]
      have hpos := hnn (r + t); rw [hexp t, hd1t] at hpos
      have hru := (abs_le.mp hrem).2
      nlinarith only [hpos, hru, hMε, abs_pos.mpr hne, hε]
    refine ⟨d2 - d3 * r + c4 * r ^ 2, d3 - 2 * c4 * r, c4, fun w => ?_⟩
    have h := hexp (w - r); rw [add_sub_cancel, hd1, zero_mul, zero_add] at h
    rw [h]; ring
  have hQ_to_P : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 1 → p ≠ (0, -1) →
      qHomReal c0 c1 c2 c3 c4 p = 0 →
      c0 + c1 * (p.1 / (1 + p.2)) + c2 * (p.1 / (1 + p.2)) ^ 2 +
        c3 * (p.1 / (1 + p.2)) ^ 3 + c4 * (p.1 / (1 + p.2)) ^ 4 = 0 := fun p hp hne hq => by
    have h1p : 1 + p.2 ≠ 0 := by
      intro h0
      have hp2 : p.2 = -1 := by linarith
      have hp1 : p.1 = 0 := by nlinarith only [hp, hp2]
      exact hne (Prod.ext hp1 hp2)
    have h1m : 1 - p.2 = p.1 ^ 2 / (1 + p.2) := by
      rw [eq_div_iff h1p]; nlinarith only [hp]
    have hid : qHomReal c0 c1 c2 c3 c4 p = (1 + p.2) ^ 2 *
        (c0 + c1 * (p.1 / (1 + p.2)) + c2 * (p.1 / (1 + p.2)) ^ 2 +
          c3 * (p.1 / (1 + p.2)) ^ 3 + c4 * (p.1 / (1 + p.2)) ^ 4) := by
      unfold qHomReal; rw [h1m]; field_simp [h1p]
    rw [hid] at hq
    exact (mul_eq_zero.mp hq).resolve_left (pow_ne_zero 2 h1p)
  have hstereo_inj : ∀ p q : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 1 → q.1 ^ 2 + q.2 ^ 2 = 1 →
      p ≠ (0, -1) → q ≠ (0, -1) → p.1 / (1 + p.2) = q.1 / (1 + q.2) → p = q := fun p q hp hq hnp hnq heq => by
    set w := p.1 / (1 + p.2)
    have h1p : 1 + p.2 ≠ 0 := fun h0 => hnp (Prod.ext (by nlinarith only [hp, h0]) (by linarith))
    have h1q : 1 + q.2 ≠ 0 := fun h0 => hnq (Prod.ext (by nlinarith only [hq, h0]) (by linarith))
    have hp_eq : p = (2 * w / (1 + w ^ 2), (1 - w ^ 2) / (1 + w ^ 2)) := by
      have hw : p.1 = w * (1 + p.2) := ((eq_div_iff h1p).mp rfl).symm
      have h1w : 1 + w ^ 2 ≠ 0 := by positivity
      have h2 : (1 + p.2) * (1 + w ^ 2) = 2 := by dsimp only [w]; field_simp [h1p]; nlinarith only [hp]
      ext
      · rw [eq_div_iff h1w]; calc p.1 * (1 + w ^ 2) = w * ((1 + p.2) * (1 + w ^ 2)) := by rw [hw]; ring
          _ = 2 * w := by rw [h2]; ring
      · rw [eq_div_iff h1w]; nlinarith only [h2]
    have hq_eq : q = (2 * w / (1 + w ^ 2), (1 - w ^ 2) / (1 + w ^ 2)) := by
      have hw : q.1 = w * (1 + q.2) := ((eq_div_iff h1q).mp heq).symm
      have h1w : 1 + w ^ 2 ≠ 0 := by positivity
      have h2 : (1 + q.2) * (1 + w ^ 2) = 2 := by rw [heq]; field_simp [h1q]; nlinarith only [hq]
      ext
      · rw [eq_div_iff h1w]; calc q.1 * (1 + w ^ 2) = w * ((1 + q.2) * (1 + w ^ 2)) := by rw [hw]; ring
          _ = 2 * w := by rw [h2]; ring
      · rw [eq_div_iff h1w]; nlinarith only [h2]
    rw [hp_eq, hq_eq]
  -- Core contradiction: if `P` has 3 distinct real roots (or `c4 = 0` and 2 distinct real roots), `c0=c1=c2=c3=c4=0`!
  have hzero_all_false : c0 = 0 → c1 = 0 → c2 = 0 → c3 = 0 → c4 = 0 → False := fun h0 h1 h2 h3 h4 => by
    rw [h0, h1, h2, h3, h4] at hmax; norm_num at hmax
  have h3roots_false : ∀ r1 r2 r3 : ℝ, r1 ≠ r2 → r1 ≠ r3 → r2 ≠ r3 →
      (c0 + c1 * r1 + c2 * r1 ^ 2 + c3 * r1 ^ 3 + c4 * r1 ^ 4 = 0) →
      (c0 + c1 * r2 + c2 * r2 ^ 2 + c3 * r2 ^ 3 + c4 * r2 ^ 4 = 0) →
      (c0 + c1 * r3 + c2 * r3 ^ 2 + c3 * r3 ^ 3 + c4 * r3 ^ 4 = 0) → False := fun r1 r2 r3 h12 h13 h23 hr1 hr2 hr3 => by
    obtain ⟨b0, b1, b2, hfac1⟩ := hP_double r1 hr1
    have hq_nn : ∀ w : ℝ, 0 ≤ b0 + b1 * w + b2 * w ^ 2 := fun w => by
      by_cases hw : w = r1
      · subst w
        -- Continuity at `r1`: for all `t ≠ 0`, `b0 + b1 (r1 + t) + b2 (r1 + t)^2 ≥ 0`
        by_contra hneg; push Not at hneg
        set M' := |b1| + |b2| * (2 * |r1| + 1) + 1
        set δ := min 1 (-(b0 + b1 * r1 + b2 * r1 ^ 2) / (2 * M'))
        have hδ : 0 < δ := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
        have hp' := hnn (r1 + δ); rw [hfac1 (r1 + δ)] at hp'
        have hδ2 : 0 < (r1 + δ - r1) ^ 2 := by rw [add_sub_cancel_left]; positivity
        have hq'' : 0 ≤ b0 + b1 * (r1 + δ) + b2 * (r1 + δ) ^ 2 := nonneg_of_mul_nonneg_right hp' hδ2
        have hδ1 : δ ≤ 1 := min_le_left _ _
        have hδM : δ * (2 * M') ≤ -(b0 + b1 * r1 + b2 * r1 ^ 2) := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
        have hb1 := (abs_le.mp (show |b1 * δ| ≤ |b1| * δ by rw [abs_mul, abs_of_pos hδ])).2
        have hb2 : b2 * (2 * r1 * δ + δ ^ 2) ≤ |b2| * (2 * |r1| + 1) * δ := by
          have h3 : |b2 * (2 * r1 * δ + δ ^ 2)| ≤ |b2| * (2 * |r1| + 1) * δ := by
            rw [abs_mul]
            have h4 : |2 * r1 * δ + δ ^ 2| ≤ (2 * |r1| + 1) * δ := by
              have := abs_add_le (2 * r1 * δ) (δ ^ 2)
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hδ, abs_pow, abs_of_pos hδ] at this
              nlinarith only [this, hδ, hδ1, abs_nonneg r1]
            nlinarith only [h4, abs_nonneg b2]
          exact (abs_le.mp h3).2
        have hid : b0 + b1 * (r1 + δ) + b2 * (r1 + δ) ^ 2 = (b0 + b1 * r1 + b2 * r1 ^ 2) + b1 * δ + b2 * (2 * r1 * δ + δ ^ 2) := by ring
        have hsum : b1 * δ + b2 * (2 * r1 * δ + δ ^ 2) < M' * δ := by
          have hM_def : M' * δ = |b1| * δ + |b2| * (2 * |r1| + 1) * δ + δ := by dsimp only [M']; ring
          linarith only [hb1, hb2, hM_def, hδ]
        have hM'_pos : 0 < M' := by dsimp only [M']; positivity
        have h2M : 2 * (M' * δ) = δ * (2 * M') := by ring
        nlinarith only [hq'', hid, hsum, hδM, h2M, hM'_pos, hδ]
      · have hp := hnn w; rw [hfac1 w] at hp
        exact nonneg_of_mul_nonneg_right hp (sq_pos_of_ne_zero (sub_ne_zero.mpr hw))
    have hq2 : b0 + b1 * r2 + b2 * r2 ^ 2 = 0 := by
      rw [hfac1 r2] at hr2; exact (mul_eq_zero.mp hr2).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr h12.symm))
    have hq3 : b0 + b1 * r3 + b2 * r3 ^ 2 = 0 := by
      rw [hfac1 r3] at hr3; exact (mul_eq_zero.mp hr3).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr h13.symm))
    -- A nonnegative quadratic with 2 distinct roots `r2 ≠ r3` must be identically `0`!
    have hb_z : b0 = 0 ∧ b1 = 0 ∧ b2 = 0 := by
      -- Since `b0 + b1 w + b2 w^2 = b2 (w - r2) (w - r3)` has opposite sign at `(r2 + r3)/2` unless `b2 = 0`!
      have hfac2 : ∀ w : ℝ, b0 + b1 * w + b2 * w ^ 2 = b2 * (w - r2) * (w - r3) := fun w => by
        have h1 : b1 = -b2 * (r2 + r3) := by
          have hsub : b1 * (r2 - r3) + b2 * (r2 - r3) * (r2 + r3) = 0 := by linarith only [hq2, hq3]
          have hmul : (r2 - r3) * (b1 + b2 * (r2 + r3)) = 0 := by linarith only [hsub]
          have := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h23)
          linarith
        have h0 : b0 = b2 * r2 * r3 := by rw [h1] at hq2; nlinarith only [hq2]
        rw [h0, h1]; ring
      have hmid := hq_nn ((r2 + r3) / 2); rw [hfac2] at hmid
      have hfar := hq_nn (max r2 r3 + 1); rw [hfac2] at hfar
      have hne0 : (r2 - r3) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr h23)
      have hb2_le : b2 ≤ 0 := by nlinarith only [hmid, hne0]
      have hb2_ge : 0 ≤ b2 := by
        have h1 : 0 < (max r2 r3 + 1 - r2) * (max r2 r3 + 1 - r3) :=
          mul_pos (by linarith [le_max_left r2 r3]) (by linarith [le_max_right r2 r3])
        nlinarith only [hfar, h1]
      have hb2 : b2 = 0 := le_antisymm hb2_le hb2_ge
      have hb1 : b1 = 0 := by
        have h1 := hfac2 (r2 + 1); rw [hb2] at h1 hq2; linarith
      have hb0 : b0 = 0 := by rw [hb1, hb2] at hq2; linarith
      exact ⟨hb0, hb1, hb2⟩
    have hPz : ∀ w : ℝ, c0 + c1 * w + c2 * w ^ 2 + c3 * w ^ 3 + c4 * w ^ 4 = 0 := fun w => by
      rw [hfac1 w, hb_z.1, hb_z.2.1, hb_z.2.2]; ring
    have h0 := hPz 0; have h1 := hPz 1; have hm1 := hPz (-1); have h2 := hPz 2; have hm2 := hPz (-2)
    exact hzero_all_false (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hc4_2roots_false : c4 = 0 → ∀ r1 r2 : ℝ, r1 ≠ r2 →
      (c0 + c1 * r1 + c2 * r1 ^ 2 + c3 * r1 ^ 3 + c4 * r1 ^ 4 = 0) →
      (c0 + c1 * r2 + c2 * r2 ^ 2 + c3 * r2 ^ 3 + c4 * r2 ^ 4 = 0) → False := fun hc4 r1 r2 h12 hr1 hr2 => by
    -- `c4 = 0` and `P ≥ 0` forces `c3 = 0`!
    have hc3 : c3 = 0 := by
      by_contra hne
      set M := |c0| + |c1| + |c2| + 1
      set R := max 1 (2 * M / |c3|)
      have hR : 1 ≤ R := le_max_left _ _
      set w := if 0 < c3 then -R else R
      have hw_abs : |w| = R := by dsimp only [w]; split_ifs <;> simp [abs_of_pos (by linarith : 0 < R)]
      have hc3w : c3 * w ^ 3 = -(|c3| * R ^ 3) := by
        dsimp only [w]; split_ifs with h
        · rw [abs_of_pos h]; ring
        · push Not at h; rw [abs_of_nonpos h]; ring
      have hrem : |c0 + c1 * w + c2 * w ^ 2| ≤ M * R ^ 2 := by
        have h1 := abs_add_le (c0 + c1 * w) (c2 * w ^ 2); have h2 := abs_add_le c0 (c1 * w)
        simp only [abs_mul, abs_pow, hw_abs] at h1 h2
        have hR2 : 1 ≤ R ^ 2 := by nlinarith only [hR]
        have hR12 : R ≤ R ^ 2 := by nlinarith only [hR]
        dsimp only [M]; nlinarith only [h1, h2, hR2, hR12, abs_nonneg c0, abs_nonneg c1, abs_nonneg c2]
      have hMR : M * R ^ 2 ≤ (1 / 2) * |c3| * R ^ 3 := by
        have h1 : 2 * M / |c3| ≤ R := le_max_right _ _
        have h2 : 2 * M ≤ R * |c3| := (div_le_iff₀ (abs_pos.mpr hne)).mp h1
        nlinarith only [h2, hR]
      have hp := hnn w; rw [hc4, zero_mul, add_zero, hc3w] at hp
      have hru := (abs_le.mp hrem).2
      have hR3 : 0 < |c3| * R ^ 3 := mul_pos (abs_pos.mpr hne) (by positivity)
      nlinarith only [hp, hru, hMR, hR3]
    -- Now `P(w) = c0 + c1 w + c2 w^2 ≥ 0` has 2 distinct roots `r1 ≠ r2`, so `c0 = c1 = c2 = 0`!
    rw [hc4, hc3] at hr1 hr2
    have hfac : ∀ w : ℝ, c0 + c1 * w + c2 * w ^ 2 = c2 * (w - r1) * (w - r2) := fun w => by
      have h1 : c1 = -c2 * (r1 + r2) := by
        have hmul : (r1 - r2) * (c1 + c2 * (r1 + r2)) = 0 := by linarith only [hr1, hr2]
        linarith [(mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h12)]
      have h0 : c0 = c2 * r1 * r2 := by rw [h1] at hr1; nlinarith only [hr1]
      rw [h0, h1]; ring
    have hq_nn : ∀ w : ℝ, 0 ≤ c0 + c1 * w + c2 * w ^ 2 := fun w => by have := hnn w; rw [hc3, hc4] at this; linarith
    have hmid := hq_nn ((r1 + r2) / 2); rw [hfac] at hmid
    have hfar := hq_nn (max r1 r2 + 1); rw [hfac] at hfar
    have hne0 : 0 < (r1 - r2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h12)
    have hc2_le : c2 ≤ 0 := by nlinarith only [hmid, hne0]
    have hc2_ge : 0 ≤ c2 := by
      have h1 : 0 < (max r1 r2 + 1 - r1) * (max r1 r2 + 1 - r2) :=
        mul_pos (by linarith [le_max_left r1 r2]) (by linarith [le_max_right r1 r2])
      nlinarith only [hfar, h1]
    have hc2 : c2 = 0 := le_antisymm hc2_le hc2_ge
    have hc1 : c1 = 0 := by have := hfac (r1 + 1); rw [hc2] at this hr1; linarith
    have hc0 : c0 = 0 := by rw [hc1, hc2] at hr1; linarith
    exact hzero_all_false hc0 hc1 hc2 hc3 hc4
  -- Now finish for any `p₁, p₂, p₃ ∈ S¹_ℝ`!
  intro p₁ p₂ p₃ hp₁ hp₂ hp₃ hq₁ hq₂ hq₃
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨h12, h13, h23⟩
  by_cases hs1 : p₁ = (0, -1)
  · have hc4 : c4 = 0 := by rw [hs1] at hq₁; unfold qHomReal at hq₁; norm_num at hq₁; exact hq₁
    have h2ne : p₂ ≠ (0, -1) := fun h => h12 (hs1.trans h.symm)
    have h3ne : p₃ ≠ (0, -1) := fun h => h13 (hs1.trans h.symm)
    exact hc4_2roots_false hc4 _ _ (fun h => h23 (hstereo_inj p₂ p₃ hp₂ hp₃ h2ne h3ne h))
      (hQ_to_P p₂ hp₂ h2ne hq₂) (hQ_to_P p₃ hp₃ h3ne hq₃)
  · by_cases hs2 : p₂ = (0, -1)
    · have hc4 : c4 = 0 := by rw [hs2] at hq₂; unfold qHomReal at hq₂; norm_num at hq₂; exact hq₂
      have h3ne : p₃ ≠ (0, -1) := fun h => h23 (hs2.trans h.symm)
      exact hc4_2roots_false hc4 _ _ (fun h => h13 (hstereo_inj p₁ p₃ hp₁ hp₃ hs1 h3ne h))
        (hQ_to_P p₁ hp₁ hs1 hq₁) (hQ_to_P p₃ hp₃ h3ne hq₃)
    · by_cases hs3 : p₃ = (0, -1)
      · have hc4 : c4 = 0 := by rw [hs3] at hq₃; unfold qHomReal at hq₃; norm_num at hq₃; exact hq₃
        exact hc4_2roots_false hc4 _ _ (fun h => h12 (hstereo_inj p₁ p₂ hp₁ hp₂ hs1 hs2 h))
          (hQ_to_P p₁ hp₁ hs1 hq₁) (hQ_to_P p₂ hp₂ hs2 hq₂)
      · exact h3roots_false _ _ _
          (fun h => h12 (hstereo_inj p₁ p₂ hp₁ hp₂ hs1 hs2 h))
          (fun h => h13 (hstereo_inj p₁ p₃ hp₁ hp₃ hs1 hs3 h))
          (fun h => h23 (hstereo_inj p₂ p₃ hp₂ hp₃ hs2 hs3 h))
          (hQ_to_P p₁ hp₁ hs1 hq₁) (hQ_to_P p₂ hp₂ hs2 hq₂) (hQ_to_P p₃ hp₃ hs3 hq₃)

/-- For any ceiling `F ⊆ unitDisk2DU T` with `Λ := dualScale F > 0`, every standard unit vector
`q ∈ S¹_ℝ` where `Q_F^*(q) > 0` gives `1 - F.supportFn (ofReal T q.1, ofReal T q.2) ≥ (Q_F^*(q) / 16) * Λ`,
and every unit vector `u ∈ S¹_T` with `1 - F.supportFn u ≤ η ≪ Λ` has `Q_F^*(st u) = 0`! -/
lemma ceiling_qHom_gap_and_witness {T : UltraTree} (F : ShapeEllipseU T)
    (hFB : F.toSet ⊆ unitDisk2DU T) (hΛ : 0 < dualScale F) :
    let Λ := dualScale F
    let c0 := st T (F.dualCoeff0 / Λ); let c1 := st T (F.dualCoeff1 / Λ)
    let c2 := st T (F.dualCoeff2 / Λ); let c3 := st T (F.dualCoeff3 / Λ)
    let c4 := st T (F.dualCoeff4 / Λ)
    max (max |c0| |c1|) (max (max |c2| |c3|) |c4|) = 1 ∧
    (∀ w : ℝ, 0 ≤ c0 + c1 * w + c2 * w ^ 2 + c3 * w ^ 3 + c4 * w ^ 4) ∧
    (∀ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 = 1 → 0 < qHomReal c0 c1 c2 c3 c4 q →
      ofReal T (qHomReal c0 c1 c2 c3 c4 q / 16) * Λ ≤
        1 - F.supportFn (ofReal T q.1, ofReal T q.2)) ∧
    (∀ (η : T.carrier) (u : T.carrier × T.carrier), 0 ≤ η → IsLittleO η Λ →
      u.1 ^ 2 + u.2 ^ 2 = 1 → 1 - F.supportFn u ≤ η →
      let p : ℝ × ℝ := (st T u.1, st T u.2)
      p.1 ^ 2 + p.2 ^ 2 = 1 ∧
      IsInfinitesimal (u.1 - ofReal T p.1) ∧ IsInfinitesimal (u.2 - ofReal T p.2) ∧
      qHomReal c0 c1 c2 c3 c4 p = 0) := by
  set Λ := dualScale F
  have hfin : ∀ k ∈ ({F.dualCoeff0, F.dualCoeff1, F.dualCoeff2, F.dualCoeff3, F.dualCoeff4} : Finset T.carrier),
      IsFinite (k / Λ) := fun k hk => by
    refine ⟨1, ?_⟩
    rw [abs_div, abs_of_pos hΛ, map_one, div_le_one hΛ]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    unfold Λ dualScale
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hf0 : IsFinite (F.dualCoeff0 / Λ) := hfin _ (by simp)
  have hf1 : IsFinite (F.dualCoeff1 / Λ) := hfin _ (by simp)
  have hf2 : IsFinite (F.dualCoeff2 / Λ) := hfin _ (by simp)
  have hf3 : IsFinite (F.dualCoeff3 / Λ) := hfin _ (by simp)
  have hf4 : IsFinite (F.dualCoeff4 / Λ) := hfin _ (by simp)
  -- Universal exact bound: for EVERY `u ∈ S¹_T`, `qHom_U / 8 ≤ 1 - F.supportFn u`!
  have hqU_le : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
      (F.dualCoeff0 * (1 + u.2) ^ 2 + F.dualCoeff1 * u.1 * (1 + u.2) + F.dualCoeff2 * u.1 ^ 2 +
        F.dualCoeff3 * u.1 * (1 - u.2) + F.dualCoeff4 * (1 - u.2) ^ 2) / 8 ≤ 1 - F.supportFn u := fun u hu => by
    by_cases hs : u = (0, -1)
    · rw [hs]; dsimp only
      have hfac : F.dualCoeff4 = (1 - F.supportFn (0, -1)) * (1 + F.supportFn (0, 1)) := by
        have hw1 : F.halfWidth (0, 1) = sqrtU T F.s22 := by simp [halfWidth, quadForm]
        have hw2 : F.halfWidth (0, -1) = sqrtU T F.s22 := by simp [halfWidth, quadForm]
        have hsq := sqrtU_sq T F.s22_pos.le
        dsimp only [ShapeEllipseU.dualCoeff4, supportFn]; rw [hw1, hw2]; nlinarith only [hsq]
      have h1 := (subset_iff_supportFn_le T F (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, 1)
      have h2 := (subset_iff_supportFn_le T F (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, -1)
      have hu1 : (unitDisk T).supportFn (0, 1) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
      have hu2 : (unitDisk T).supportFn (0, -1) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
      have hnn : 0 ≤ 1 - F.supportFn (0, -1) := by linarith
      rw [hfac]; nlinarith only [h1, hu1, hnn]
    · have h1p : 1 + u.2 ≠ 0 := fun h0 => hs (Prod.ext (by nlinarith only [hu, h0]) (by linarith))
      have h1p_pos : 0 < 1 + u.2 := lt_of_le_of_ne (by nlinarith only [hu, sq_nonneg u.1]) (Ne.symm h1p)
      set w := u.1 / (1 + u.2)
      have h4 := (dualQuartic_part1_ultra T F hFB w).2.2.2
      rw [dualQuartic_eq_poly_ultra] at h4
      have hu_eq : uStereoU T w = u := by
        have hw : u.1 = w * (1 + u.2) := ((eq_div_iff h1p).mp rfl).symm
        have h1w : 1 + w ^ 2 ≠ 0 := by positivity
        have h2 : (1 + u.2) * (1 + w ^ 2) = 2 := by dsimp only [w]; field_simp [h1p]; nlinarith only [hu]
        unfold uStereoU; ext
        · rw [div_eq_iff h1w]; calc 2 * w = w * ((1 + u.2) * (1 + w ^ 2)) := by rw [h2]; ring
            _ = u.1 * (1 + w ^ 2) := by rw [hw]; ring
        · rw [div_eq_iff h1w]; nlinarith only [h2]
      rw [hu_eq] at h4
      have hid : F.dualCoeff0 * (1 + u.2) ^ 2 + F.dualCoeff1 * u.1 * (1 + u.2) + F.dualCoeff2 * u.1 ^ 2 +
          F.dualCoeff3 * u.1 * (1 - u.2) + F.dualCoeff4 * (1 - u.2) ^ 2 =
          4 * (F.dualCoeff0 + F.dualCoeff1 * w + F.dualCoeff2 * w ^ 2 + F.dualCoeff3 * w ^ 3 + F.dualCoeff4 * w ^ 4) / (1 + w ^ 2) ^ 2 := by
        have h1m : 1 - u.2 = u.1 ^ 2 / (1 + u.2) := by rw [eq_div_iff h1p]; nlinarith only [hu]
        have h1w : 1 + w ^ 2 = 2 / (1 + u.2) := by dsimp only [w]; field_simp [h1p]; nlinarith only [hu]
        rw [h1m, h1w]; dsimp only [w]; field_simp [h1p]; ring
      rw [hid]
      have hdiv_eq : 4 * (F.dualCoeff0 + F.dualCoeff1 * w + F.dualCoeff2 * w ^ 2 + F.dualCoeff3 * w ^ 3 + F.dualCoeff4 * w ^ 4) /
          (1 + w ^ 2) ^ 2 / 8 =
          (F.dualCoeff0 + F.dualCoeff1 * w + F.dualCoeff2 * w ^ 2 + F.dualCoeff3 * w ^ 3 + F.dualCoeff4 * w ^ 4) /
          (2 * (1 + w ^ 2) ^ 2) := by
        field_simp [(by positivity : (1 + w ^ 2 : T.carrier) ≠ 0)]; ring
      rw [hdiv_eq]; exact h4
  set c0 := st T (F.dualCoeff0 / Λ); set c1 := st T (F.dualCoeff1 / Λ)
  set c2 := st T (F.dualCoeff2 / Λ); set c3 := st T (F.dualCoeff3 / Λ); set c4 := st T (F.dualCoeff4 / Λ)
  have hst_abs : ∀ x : T.carrier, IsFinite x → |st T x| = st T |x| := fun x hx => by
    have h1 := hx.isInfinitesimal_sub_st
    have h2 : IsInfinitesimal (|x| - ofReal T |st T x|) := by
      have htri : |(|x| - |ofReal T (st T x)|)| ≤ |x - ofReal T (st T x)| := abs_abs_sub_abs_le_abs_sub x _
      rw [← ofReal_abs] at htri
      exact h1.of_abs_le htri
    exact (st_eq_of_isInfinitesimal_sub h2).symm
  -- (1) `max |c_k| = 1`
  have hmax1 : max (max |c0| |c1|) (max (max |c2| |c3|) |c4|) = 1 := by
    have hle1 : ∀ x : T.carrier, IsFinite x → |x| ≤ 1 → |st T x| ≤ 1 := fun x hx h1 => by
      rw [hst_abs x hx]; have := st_mono (by exact ⟨1, by rwa [abs_abs, map_one]⟩) (isFinite_one T) h1
      rwa [show st T 1 = 1 from by simpa [map_one] using st_ofReal T 1] at this
    have hle_all : max (max |c0| |c1|) (max (max |c2| |c3|) |c4|) ≤ 1 := by
      refine max_le (max_le ?_ ?_) (max_le (max_le ?_ ?_) ?_)
      · exact hle1 _ hf0 (by rw [abs_div, abs_of_pos hΛ, div_le_one hΛ]; exact le_trans (le_max_left _ _) (le_max_left _ _))
      · exact hle1 _ hf1 (by rw [abs_div, abs_of_pos hΛ, div_le_one hΛ]; exact le_trans (le_max_right _ _) (le_max_left _ _))
      · exact hle1 _ hf2 (by rw [abs_div, abs_of_pos hΛ, div_le_one hΛ]; exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      · exact hle1 _ hf3 (by rw [abs_div, abs_of_pos hΛ, div_le_one hΛ]; exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      · exact hle1 _ hf4 (by rw [abs_div, abs_of_pos hΛ, div_le_one hΛ]; exact le_trans (le_max_right _ _) (le_max_right _ _))
    have hge1 : 1 ≤ max (max |c0| |c1|) (max (max |c2| |c3|) |c4|) := by
      have hst1 : ∀ x : T.carrier, |x| = Λ → |st T (x / Λ)| = 1 := fun x hx => by
        have hfx : IsFinite (x / Λ) := ⟨1, by rw [abs_div, abs_of_pos hΛ, hx, div_self hΛ.ne', map_one]⟩
        rw [hst_abs _ hfx, abs_div, abs_of_pos hΛ, hx, div_self hΛ.ne']
        simpa [map_one] using st_ofReal T 1
      have hcases : |F.dualCoeff0| = Λ ∨ |F.dualCoeff1| = Λ ∨ |F.dualCoeff2| = Λ ∨ |F.dualCoeff3| = Λ ∨ |F.dualCoeff4| = Λ := by
        unfold Λ dualScale
        rcases max_choice (max |F.dualCoeff0| |F.dualCoeff1|) (max (max |F.dualCoeff2| |F.dualCoeff3|) |F.dualCoeff4|) with hL | hR
        · rw [hL]; rcases max_choice |F.dualCoeff0| |F.dualCoeff1| with h0 | h1
          · exact Or.inl h0.symm
          · exact Or.inr (Or.inl h1.symm)
        · rw [hR]; rcases max_choice (max |F.dualCoeff2| |F.dualCoeff3|) |F.dualCoeff4| with h23 | h4
          · rw [h23]; rcases max_choice |F.dualCoeff2| |F.dualCoeff3| with h2 | h3
            · exact Or.inr (Or.inr (Or.inl h2.symm))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h3.symm)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h4.symm)))
      rcases hcases with h0 | h1 | h2 | h3 | h4
      · exact le_trans (hst1 _ h0).ge (le_trans (le_max_left _ _) (le_max_left _ _))
      · exact le_trans (hst1 _ h1).ge (le_trans (le_max_right _ _) (le_max_left _ _))
      · exact le_trans (hst1 _ h2).ge (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      · exact le_trans (hst1 _ h3).ge (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      · exact le_trans (hst1 _ h4).ge (le_trans (le_max_right _ _) (le_max_right _ _))
    exact le_antisymm hle_all hge1
  -- (2) `P*(w) ≥ 0` on `ℝ`
  have hPnn : ∀ w : ℝ, 0 ≤ c0 + c1 * w + c2 * w ^ 2 + c3 * w ^ 3 + c4 * w ^ 4 := fun w => by
    have hq := (dualQuartic_part1_ultra T F hFB (ofReal T w)).2.1
    rw [dualQuartic_eq_poly_ultra] at hq
    have hdiv : 0 ≤ F.dualCoeff0 / Λ + (F.dualCoeff1 / Λ) * ofReal T w + (F.dualCoeff2 / Λ) * ofReal T w ^ 2 +
        (F.dualCoeff3 / Λ) * ofReal T w ^ 3 + (F.dualCoeff4 / Λ) * ofReal T w ^ 4 := by
      have h1 := div_nonneg hq hΛ.le
      linarith only [h1, show (F.dualCoeff0 + F.dualCoeff1 * ofReal T w + F.dualCoeff2 * ofReal T w ^ 2 +
        F.dualCoeff3 * ofReal T w ^ 3 + F.dualCoeff4 * ofReal T w ^ 4) / Λ =
        F.dualCoeff0 / Λ + (F.dualCoeff1 / Λ) * ofReal T w + (F.dualCoeff2 / Λ) * ofReal T w ^ 2 +
        (F.dualCoeff3 / Λ) * ofReal T w ^ 3 + (F.dualCoeff4 / Λ) * ofReal T w ^ 4 by field_simp [hΛ.ne']]
    have hdiff : IsInfinitesimal ((F.dualCoeff0 / Λ + (F.dualCoeff1 / Λ) * ofReal T w + (F.dualCoeff2 / Λ) * ofReal T w ^ 2 +
        (F.dualCoeff3 / Λ) * ofReal T w ^ 3 + (F.dualCoeff4 / Λ) * ofReal T w ^ 4) -
        ofReal T (c0 + c1 * w + c2 * w ^ 2 + c3 * w ^ 3 + c4 * w ^ 4)) := by
      have hid : (F.dualCoeff0 / Λ + (F.dualCoeff1 / Λ) * ofReal T w + (F.dualCoeff2 / Λ) * ofReal T w ^ 2 +
          (F.dualCoeff3 / Λ) * ofReal T w ^ 3 + (F.dualCoeff4 / Λ) * ofReal T w ^ 4) -
          ofReal T (c0 + c1 * w + c2 * w ^ 2 + c3 * w ^ 3 + c4 * w ^ 4) =
          (F.dualCoeff0 / Λ - ofReal T c0) + (F.dualCoeff1 / Λ - ofReal T c1) * ofReal T w +
          (F.dualCoeff2 / Λ - ofReal T c2) * ofReal T (w ^ 2) +
          (F.dualCoeff3 / Λ - ofReal T c3) * ofReal T (w ^ 3) +
          (F.dualCoeff4 / Λ - ofReal T c4) * ofReal T (w ^ 4) := by
        simp only [map_add, map_mul, map_pow]; ring
      rw [hid]
      exact (((hf0.isInfinitesimal_sub_st.add (hf1.isInfinitesimal_sub_st.mul_finite (isFinite_ofReal T w))).add
        (hf2.isInfinitesimal_sub_st.mul_finite (isFinite_ofReal T (w ^ 2)))).add
        (hf3.isInfinitesimal_sub_st.mul_finite (isFinite_ofReal T (w ^ 3)))).add
        (hf4.isInfinitesimal_sub_st.mul_finite (isFinite_ofReal T (w ^ 4)))
    by_contra hneg; push Not at hneg
    have hlt := (isInfinitesimal_iff_lt.mp hdiff) (-(c0 + c1 * w + c2 * w ^ 2 + c3 * w ^ 3 + c4 * w ^ 4)) (by linarith)
    rw [map_neg] at hlt
    have h2 := (abs_le.mp hlt.le).2
    linarith only [hdiv, hlt, (abs_lt.mp hlt).2]
  -- Helper: for any finite `u ∈ S¹_T` with standard part `p`, `(qHom_U u / Λ) - ofReal T (qHomReal p)` is infinitesimal!
  have hq_inf : ∀ (u : T.carrier × T.carrier) (p : ℝ × ℝ),
      IsInfinitesimal (u.1 - ofReal T p.1) → IsInfinitesimal (u.2 - ofReal T p.2) →
      IsInfinitesimal ((F.dualCoeff0 / Λ * (1 + u.2) ^ 2 + F.dualCoeff1 / Λ * u.1 * (1 + u.2) +
        F.dualCoeff2 / Λ * u.1 ^ 2 + F.dualCoeff3 / Λ * u.1 * (1 - u.2) + F.dualCoeff4 / Λ * (1 - u.2) ^ 2) -
        ofReal T (qHomReal c0 c1 c2 c3 c4 p)) := fun u p h1 h2 => by
    have hfu1 : IsFinite u.1 := by
      have : u.1 = (u.1 - ofReal T p.1) + ofReal T p.1 := by ring
      rw [this]; exact h1.isFinite.add (isFinite_ofReal T p.1)
    have hfu2 : IsFinite u.2 := by
      have : u.2 = (u.2 - ofReal T p.2) + ofReal T p.2 := by ring
      rw [this]; exact h2.isFinite.add (isFinite_ofReal T p.2)
    have hprod_inf : ∀ (a b : T.carrier) (ar br : ℝ),
        IsInfinitesimal (a - ofReal T ar) → IsInfinitesimal (b - ofReal T br) →
        IsInfinitesimal (a * b - ofReal T (ar * br)) := fun a b ar br ha hb => by
      have hid : a * b - ofReal T (ar * br) = (a - ofReal T ar) * b + ofReal T ar * (b - ofReal T br) := by rw [map_mul]; ring
      rw [hid]
      have hfb : IsFinite b := by rw [show b = (b - ofReal T br) + ofReal T br by ring]; exact hb.isFinite.add (isFinite_ofReal T br)
      exact (ha.mul_finite hfb).add (by rw [mul_comm]; exact hb.mul_finite (isFinite_ofReal T ar))
    have h1p : IsInfinitesimal ((1 + u.2) - ofReal T (1 + p.2)) := by
      rw [map_add, map_one]; simpa [add_sub_add_left_eq_sub] using h2
    have h1m : IsInfinitesimal ((1 - u.2) - ofReal T (1 - p.2)) := by
      rw [map_sub, map_one]; have : (1 - u.2) - (1 - ofReal T p.2) = -(u.2 - ofReal T p.2) := by ring
      rw [this]; exact h2.neg
    have ht0 := hprod_inf (F.dualCoeff0 / Λ) ((1 + u.2) ^ 2) c0 ((1 + p.2) ^ 2) hf0.isInfinitesimal_sub_st
      (by rw [sq, sq]; exact hprod_inf _ _ _ _ h1p h1p)
    have ht1 := hprod_inf (F.dualCoeff1 / Λ * u.1) (1 + u.2) (c1 * p.1) (1 + p.2)
      (hprod_inf _ _ _ _ hf1.isInfinitesimal_sub_st h1) h1p
    have ht2 := hprod_inf (F.dualCoeff2 / Λ) (u.1 ^ 2) c2 (p.1 ^ 2) hf2.isInfinitesimal_sub_st
      (by rw [sq, sq]; exact hprod_inf _ _ _ _ h1 h1)
    have ht3 := hprod_inf (F.dualCoeff3 / Λ * u.1) (1 - u.2) (c3 * p.1) (1 - p.2)
      (hprod_inf _ _ _ _ hf3.isInfinitesimal_sub_st h1) h1m
    have ht4 := hprod_inf (F.dualCoeff4 / Λ) ((1 - u.2) ^ 2) c4 ((1 - p.2) ^ 2) hf4.isInfinitesimal_sub_st
      (by rw [sq, sq]; exact hprod_inf _ _ _ _ h1m h1m)
    have hsum := (((ht0.add ht1).add ht2).add ht3).add ht4
    convert hsum using 1; unfold qHomReal; simp only [map_add, map_mul, map_pow]; ring
  -- (3) Standard gap at `q ∈ S¹_ℝ` with `qHomReal q > 0`
  refine ⟨hmax1, hPnn, fun q hq hq_pos => ?_, fun η u hη0 hη_o hu hF_u => ?_⟩
  · have hinf := hq_inf (ofReal T q.1, ofReal T q.2) q (by simp [isInfinitesimal_zero]) (by simp [isInfinitesimal_zero])
    have hlt := (isInfinitesimal_iff_lt.mp hinf) (qHomReal c0 c1 c2 c3 c4 q / 2) (half_pos hq_pos)
    have hlo := (abs_lt.mp hlt).1
    have hq_ge : ofReal T (qHomReal c0 c1 c2 c3 c4 q / 2) ≤
        F.dualCoeff0 / Λ * (1 + ofReal T q.2) ^ 2 + F.dualCoeff1 / Λ * ofReal T q.1 * (1 + ofReal T q.2) +
        F.dualCoeff2 / Λ * ofReal T q.1 ^ 2 + F.dualCoeff3 / Λ * ofReal T q.1 * (1 - ofReal T q.2) +
        F.dualCoeff4 / Λ * (1 - ofReal T q.2) ^ 2 := by
      rw [map_div₀, map_ofNat] at hlo ⊢; linarith only [hlo]
    have hmul := mul_le_mul_of_nonneg_right hq_ge hΛ.le
    have hdiv8 := hqU_le (ofReal T q.1, ofReal T q.2) (by rw [← map_pow, ← map_pow, ← map_add, hq, map_one])
    have heq : (F.dualCoeff0 / Λ * (1 + ofReal T q.2) ^ 2 + F.dualCoeff1 / Λ * ofReal T q.1 * (1 + ofReal T q.2) +
        F.dualCoeff2 / Λ * ofReal T q.1 ^ 2 + F.dualCoeff3 / Λ * ofReal T q.1 * (1 - ofReal T q.2) +
        F.dualCoeff4 / Λ * (1 - ofReal T q.2) ^ 2) * Λ =
        F.dualCoeff0 * (1 + ofReal T q.2) ^ 2 + F.dualCoeff1 * ofReal T q.1 * (1 + ofReal T q.2) +
        F.dualCoeff2 * ofReal T q.1 ^ 2 + F.dualCoeff3 * ofReal T q.1 * (1 - ofReal T q.2) +
        F.dualCoeff4 * (1 - ofReal T q.2) ^ 2 := by field_simp [hΛ.ne']
    rw [heq] at hmul
    have h16 : ofReal T (qHomReal c0 c1 c2 c3 c4 q / 16) = ofReal T (qHomReal c0 c1 c2 c3 c4 q / 2) / 8 := by
      rw [map_div₀, map_div₀, map_ofNat, map_ofNat]; ring
    rw [h16]; linarith only [hmul, hdiv8]
  · -- (4) Witness `u` with `1 - F.supportFn u ≤ η ≪ Λ` has `st u ∈ S¹_ℝ` and `qHomReal (st u) = 0`!
    have hfu1 : IsFinite u.1 := ⟨1, by rw [map_one, abs_le]; constructor <;> nlinarith only [hu, sq_nonneg u.2]⟩
    have hfu2 : IsFinite u.2 := ⟨1, by rw [map_one, abs_le]; constructor <;> nlinarith only [hu, sq_nonneg u.1]⟩
    set p : ℝ × ℝ := (st T u.1, st T u.2)
    have h1 := hfu1.isInfinitesimal_sub_st; have h2 := hfu2.isInfinitesimal_sub_st
    have hp_unit : p.1 ^ 2 + p.2 ^ 2 = 1 := by
      have hsq1 : IsInfinitesimal (u.1 ^ 2 - ofReal T (p.1 ^ 2)) := by
        have : u.1 ^ 2 - ofReal T (p.1 ^ 2) = (u.1 - ofReal T p.1) * (u.1 + ofReal T p.1) := by rw [map_pow]; ring
        rw [this]; exact h1.mul_finite (hfu1.add (isFinite_ofReal T p.1))
      have hsq2 : IsInfinitesimal (u.2 ^ 2 - ofReal T (p.2 ^ 2)) := by
        have : u.2 ^ 2 - ofReal T (p.2 ^ 2) = (u.2 - ofReal T p.2) * (u.2 + ofReal T p.2) := by rw [map_pow]; ring
        rw [this]; exact h2.mul_finite (hfu2.add (isFinite_ofReal T p.2))
      have hsum := hsq1.add hsq2
      have heq : (u.1 ^ 2 - ofReal T (p.1 ^ 2)) + (u.2 ^ 2 - ofReal T (p.2 ^ 2)) = ofReal T (1 - (p.1 ^ 2 + p.2 ^ 2)) := by
        rw [map_sub, map_add, map_one]; linarith only [hu]
      rw [heq] at hsum
      by_contra hne
      have hpos : 0 < |1 - (p.1 ^ 2 + p.2 ^ 2)| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
      have hlt := (isInfinitesimal_iff_lt.mp hsum) |1 - (p.1 ^ 2 + p.2 ^ 2)| hpos
      rw [ofReal_abs] at hlt; exact lt_irrefl _ hlt
    refine ⟨hp_unit, h1, h2, ?_⟩
    have hq_nn_p : 0 ≤ qHomReal c0 c1 c2 c3 c4 p := by
      by_cases hs : p = (0, -1)
      · rw [hs]; unfold qHomReal; norm_num
        have h4 := (dualQuartic_part1_ultra T F hFB 0).2.1
        -- `c4 = st (A4 / Λ) ≥ 0` since `A4 ≥ 0`!
        have hA4_nn : 0 ≤ F.dualCoeff4 := (nonneg_quartic_coeff_bounds_ultra T _ _ _ _ _ fun w => by
          rw [← dualQuartic_eq_poly_ultra]; exact (dualQuartic_part1_ultra T F hFB w).2.1).2.1
        have hst := st_mono (isFinite_zero T) hf4 (div_nonneg hA4_nn hΛ.le)
        have hz : st T (0 : T.carrier) = 0 := by simpa [map_zero] using st_ofReal T 0
        linarith only [hst, hz]
      · have h1p : 1 + p.2 ≠ 0 := fun h0 => hs (Prod.ext (by nlinarith only [hp_unit, h0]) (by linarith))
        have h1m : 1 - p.2 = p.1 ^ 2 / (1 + p.2) := by rw [eq_div_iff h1p]; nlinarith only [hp_unit]
        have hid : qHomReal c0 c1 c2 c3 c4 p = (1 + p.2) ^ 2 *
            (c0 + c1 * (p.1 / (1 + p.2)) + c2 * (p.1 / (1 + p.2)) ^ 2 +
              c3 * (p.1 / (1 + p.2)) ^ 3 + c4 * (p.1 / (1 + p.2)) ^ 4) := by
          unfold qHomReal; rw [h1m]; field_simp [h1p]
        rw [hid]; exact mul_nonneg (sq_nonneg _) (hPnn _)
    by_contra hne0
    have hpos : 0 < qHomReal c0 c1 c2 c3 c4 p := lt_of_le_of_ne hq_nn_p (Ne.symm hne0)
    have hinf := hq_inf u p h1 h2
    have hlt := (isInfinitesimal_iff_lt.mp hinf) (qHomReal c0 c1 c2 c3 c4 p / 2) (half_pos hpos)
    have hlo := (abs_lt.mp hlt).1
    have hq_ge : ofReal T (qHomReal c0 c1 c2 c3 c4 p / 2) ≤
        F.dualCoeff0 / Λ * (1 + u.2) ^ 2 + F.dualCoeff1 / Λ * u.1 * (1 + u.2) +
        F.dualCoeff2 / Λ * u.1 ^ 2 + F.dualCoeff3 / Λ * u.1 * (1 - u.2) + F.dualCoeff4 / Λ * (1 - u.2) ^ 2 := by
      rw [map_div₀, map_ofNat] at hlo ⊢; linarith only [hlo]
    have hmul := mul_le_mul_of_nonneg_right hq_ge hΛ.le
    have heq : (F.dualCoeff0 / Λ * (1 + u.2) ^ 2 + F.dualCoeff1 / Λ * u.1 * (1 + u.2) +
        F.dualCoeff2 / Λ * u.1 ^ 2 + F.dualCoeff3 / Λ * u.1 * (1 - u.2) + F.dualCoeff4 / Λ * (1 - u.2) ^ 2) * Λ =
        F.dualCoeff0 * (1 + u.2) ^ 2 + F.dualCoeff1 * u.1 * (1 + u.2) +
        F.dualCoeff2 * u.1 ^ 2 + F.dualCoeff3 * u.1 * (1 - u.2) + F.dualCoeff4 * (1 - u.2) ^ 2 := by field_simp [hΛ.ne']
    rw [heq] at hmul
    have hdiv8 := hqU_le u hu
    have hη_lt := isLittleO_lt_mul_of_pos hη_o hη0 hΛ (by positivity : (0 : ℝ) < qHomReal c0 c1 c2 c3 c4 p / 16)
    have h16 : ofReal T (qHomReal c0 c1 c2 c3 c4 p / 16) = ofReal T (qHomReal c0 c1 c2 c3 c4 p / 2) / 8 := by
      rw [map_div₀, map_div₀, map_ofNat, map_ofNat]; ring
    rw [h16] at hη_lt
    linarith only [hmul, hdiv8, hF_u, hη_lt]

/-- **Universal Witness-Locking Theorem (combining `ceiling_qHom_gap_and_witness` + `lem_4_5_seven_vertex`)**:
For any `m_core ≥ 3`, there exists `M_antip(m_core)` such that on ANY `[M_antip]³` two-slice grid
with `E z true ⊆ unitDisk2DU T`, `(E z true).nearDisk η`, and ceiling `F := E top false` obeying
`η ≪ dualScale F`, there exists a contiguous interior sub-box `H* ≅ [m_core]³` AND a single standard
unit vector `p_1 ∈ S¹_ℝ` such that EVERY witness `u` of `E(y, A) ⊈ E(z, B)` (for `y ≤ top(H*)`, `z ≥ z' ∈ H*`)
concentrates infinitesimally at `p_1`! -/
theorem ceiling_lock_single_zero (m_core : ℕ) (hm : 3 ≤ m_core) :
    ∃ M_antip : ℕ, ∃ (_hM : m_core + 2 ≤ M_antip),
      ∀ (T : UltraTree) (E : (Fin 3 → Fin M_antip) → Bool → ShapeEllipseU T) (η : T.carrier),
        0 ≤ η → IsInfinitesimal η →
        (∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E x a).toSet ⊆ (E y b).toSet) →
        (∀ z, (E z true).toSet ⊆ unitDisk2DU T) →
        (∀ z, (E z true).nearDisk η) →
        IsLittleO η (dualScale (E (fun _ => ⟨M_antip - 1, by omega⟩) false)) →
        ∃ (p_1 : ℝ × ℝ) (off : Fin 3 → ℕ),
          p_1.1 ^ 2 + p_1.2 ^ 2 = 1 ∧
          (∀ j : Fin 3, off j + m_core ≤ M_antip) ∧
          ∀ (y z : Fin 3 → Fin M_antip),
            (∀ j : Fin 3, (y j).1 < off j + m_core) →
            (∀ j : Fin 3, off j ≤ (z j).1) →
            ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
              (E z true).supportFn u < (E y false).supportFn u →
              IsInfinitesimal (u.1 - ofReal T p_1.1) ∧ IsInfinitesimal (u.2 - ofReal T p_1.2) := by
  classical
  obtain ⟨M_antip, hM_ge, h7v⟩ := lem_4_5_seven_vertex m_core hm
  refine ⟨M_antip, hM_ge, fun T E η hη0 hη_inf hom hB_disk hB_near hη_o_Λ => ?_⟩
  set top : Fin 3 → Fin M_antip := fun _ => ⟨M_antip - 1, by omega⟩
  set F := E top false
  have hFB : F.toSet ⊆ unitDisk2DU T :=
    ((hom top top false true).mp ⟨le_rfl, Or.inl rfl⟩).trans (hB_disk top)
  have hΛ_pos : 0 < dualScale F := lt_of_le_of_ne (dualScale_nonneg F) (Ne.symm hη_o_Λ.1)
  obtain ⟨hmax1, hPnn, hgap, hwit_zero⟩ := ceiling_qHom_gap_and_witness F hFB hΛ_pos
  set c0 := st T (F.dualCoeff0 / dualScale F); set c1 := st T (F.dualCoeff1 / dualScale F)
  set c2 := st T (F.dualCoeff2 / dualScale F); set c3 := st T (F.dualCoeff3 / dualScale F)
  set c4 := st T (F.dualCoeff4 / dualScale F)
  -- Helper: any witness `u` of `E(y, A) ⊈ E(z, B)` satisfies `1 - F.supportFn u ≤ η`, hence `st u` is a zero of `qHomReal`!
  have hwit_to_zero : ∀ y z u, u.1 ^ 2 + u.2 ^ 2 = 1 → (E z true).supportFn u < (E y false).supportFn u →
      let p : ℝ × ℝ := (st T u.1, st T u.2)
      p.1 ^ 2 + p.2 ^ 2 = 1 ∧ IsInfinitesimal (u.1 - ofReal T p.1) ∧ IsInfinitesimal (u.2 - ofReal T p.2) ∧
      qHomReal c0 c1 c2 c3 c4 p = 0 := fun y z u hu hsep => by
    have hF_ge : (E y false).supportFn u ≤ F.supportFn u :=
      (subset_iff_supportFn_le T _ _).mp ((hom y top false false).mp ⟨fun j => by change (y j).1 ≤ M_antip - 1; omega, Or.inl rfl⟩) u
    obtain ⟨θ, hc, hs⟩ := exists_cosU_sinU T u hu
    have hB_ge : 1 - η ≤ (E z true).supportFn u := by
      have h1 := (abs_le.mp (hB_near z θ)).1
      have heq : (E z true).supportTheta θ = (E z true).supportFn u := by unfold supportTheta; rw [hc, hs]
      linarith
    exact hwit_zero η u hη0 hη_o_Λ hu (by linarith)
  -- Case split on whether `qHomReal` has 0, 1, or 2 zeros on `S¹_ℝ`!
  let Z : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 = 1 ∧ qHomReal c0 c1 c2 c3 c4 p = 0}
  by_cases hZ0 : ¬∃ p₁ ∈ Z, True
  · -- 0 zeros: contradicts existence of a witness for `y = (1, 0, 0) ≰ (0, 0, 0) = z`!
    exfalso
    let y : Fin 3 → Fin M_antip := ![⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
    let z : Fin 3 → Fin M_antip := fun _ => ⟨0, by omega⟩
    have hnot : ¬(y ≤ z) := fun h => by have h0 := h 0; simp [y, z, Fin.le_def] at h0
    have hnsub : ¬((E y false).toSet ⊆ (E z true).toSet) := fun h => hnot ((hom y z false true).mpr h).1
    rw [subset_iff_supportTheta_le] at hnsub; push Not at hnsub
    rcases hnsub with ⟨θ, hθ⟩
    have hz := hwit_to_zero y z (cosU T θ, sinU T θ) (cosU_sq_add_sinU_sq T θ) hθ
    exact hZ0 ⟨(st T (cosU T θ), st T (sinU T θ)), ⟨hz.1, hz.2.2.2⟩, trivial⟩
  · push Not at hZ0
    rcases hZ0 with ⟨p₁, ⟨hp₁_u, hp₁_z⟩, _⟩
    by_cases hZ2 : ∃ p₂ ∈ Z, p₂ ≠ p₁
    · -- 2 distinct zeros `{p₁, p₂}`: invoke `lem_4_5_seven_vertex`!
      rcases hZ2 with ⟨p₂, ⟨hp₂_u, hp₂_z⟩, hne21⟩
      have huniq : ∀ p ∈ Z, p = p₁ ∨ p = p₂ := fun p ⟨hp_u, hp_z⟩ => by
        rcases qHomReal_at_most_two_zeros hmax1 hPnn p₁ p₂ p hp₁_u hp₂_u hp_u hp₁_z hp₂_z hp_z with h12 | h1p | h2p
        · exact absurd h12.symm hne21
        · exact Or.inl h1p.symm
        · exact Or.inr h2p.symm
      obtain ⟨p_keep, off, hp_mem, hoff, hlock⟩ := h7v T E η (dualScale F) p₁ p₂ hp₁_u hp₂_u hne21.symm
        hη0 hη_inf hΛ_pos hη_o_Λ hom hB_disk hB_near
        (fun q hq hq1 hq2 => by
          have hq_pos : 0 < qHomReal c0 c1 c2 c3 c4 q := by
            have hnn : 0 ≤ qHomReal c0 c1 c2 c3 c4 q := by
              by_cases hs : q = (0, -1)
              · rw [hs]; unfold qHomReal; norm_num
                have hA4_nn : 0 ≤ F.dualCoeff4 := (nonneg_quartic_coeff_bounds_ultra T _ _ _ _ _ fun w => by
                  rw [← dualQuartic_eq_poly_ultra]; exact (dualQuartic_part1_ultra T F hFB w).2.1).2.1
                have hf4 : IsFinite (F.dualCoeff4 / dualScale F) := ⟨1, by
                  rw [abs_div, abs_of_pos hΛ_pos, map_one, div_le_one hΛ_pos]
                  exact le_trans (le_max_right _ _) (le_max_right _ _)⟩
                have hst := st_mono (isFinite_zero T) hf4 (div_nonneg hA4_nn hΛ_pos.le)
                have hz : st T (0 : T.carrier) = 0 := by simpa [map_zero] using st_ofReal T 0
                linarith only [hst, hz]
              · have h1q : 1 + q.2 ≠ 0 := fun h0 => hs (Prod.ext (by nlinarith only [hq, h0]) (by linarith))
                have h1m : 1 - q.2 = q.1 ^ 2 / (1 + q.2) := by rw [eq_div_iff h1q]; nlinarith only [hq]
                have hid : qHomReal c0 c1 c2 c3 c4 q = (1 + q.2) ^ 2 *
                    (c0 + c1 * (q.1 / (1 + q.2)) + c2 * (q.1 / (1 + q.2)) ^ 2 +
                      c3 * (q.1 / (1 + q.2)) ^ 3 + c4 * (q.1 / (1 + q.2)) ^ 4) := by
                  unfold qHomReal; rw [h1m]; field_simp [h1q]
                rw [hid]; exact mul_nonneg (sq_nonneg _) (hPnn _)
            refine lt_of_le_of_ne hnn fun heq => ?_
            rcases huniq q ⟨hq, heq.symm⟩ with rfl | rfl
            · exact hq1 rfl
            · exact hq2 rfl
          exact ⟨qHomReal c0 c1 c2 c3 c4 q / 16, by positivity, hgap q hq hq_pos⟩)
        (fun y z u hu hsep => by
          have hz := hwit_to_zero y z u hu hsep
          rcases huniq (st T u.1, st T u.2) ⟨hz.1, hz.2.2.2⟩ with h1 | h2
          · left; rw [← h1]; exact ⟨hz.2.1, hz.2.2.1⟩
          · right; rw [← h2]; exact ⟨hz.2.1, hz.2.2.1⟩)
      exact ⟨p_keep, off, hp_mem.elim (fun h => h ▸ hp₁_u) (fun h => h ▸ hp₂_u), hoff, hlock⟩
    · -- Unique zero `{p₁}`: `off = 0` already locks ALL witnesses to `p₁`!
      push Not at hZ2
      refine ⟨p₁, fun _ => 0, hp₁_u, fun _ => by dsimp only; omega, fun y z _ _ u hu hsep => ?_⟩
      have hz := hwit_to_zero y z u hu hsep
      have heq : (st T u.1, st T u.2) = p₁ := hZ2 _ ⟨hz.1, hz.2.2.2⟩
      rw [← heq]; exact ⟨hz.2.1, hz.2.2.1⟩

/-! ### Part 3: Boosted Box Frame, Witness Pushforward/Pullback, and Nine-Pair Refutation -/

set_option maxHeartbeats 600000 in
/-- Exact multiplicative witness transport under `e₂.northNorm`:
if `e₂.nearDisk sB` (`sB ≤ 10⁻⁵`), then any separating normal `u` (`w := u₁ / (1 + u₂)` infinitesimal)
for `e_A ⊈ e_B` pushes forward to a separating normal `u'` for `e₂.northNorm e_A ⊈ e₂.northNorm e_B`
with `u' ≠ (0, -1)` and `|w'| ∈ [1/2, 2] * |w|` (and `w' = 0 ↔ w = 0`)! -/
lemma northNorm_sep_pushforward {T : UltraTree} (e₂ e_A e_B : ShapeEllipseU T)
    (sB : T.carrier) (hsB0 : 0 ≤ sB) (hsB : sB ≤ (1 / 100000 : T.carrier))
    (h2B : e₂.toSet ⊆ unitDisk2DU T) (hn2 : e₂.nearDisk sB)
    (u : T.carrier × T.carrier) (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hu_ne : u ≠ (0, -1)) (hw_inf : IsInfinitesimal (u.1 / (1 + u.2)))
    (hsep : e_B.supportFn u < e_A.supportFn u) :
    let w := u.1 / (1 + u.2)
    ∃ u' : T.carrier × T.carrier,
      u'.1 ^ 2 + u'.2 ^ 2 = 1 ∧ u' ≠ (0, -1) ∧
      (e₂.northNorm e_B).supportFn u' < (e₂.northNorm e_A).supportFn u' ∧
      let w' := u'.1 / (1 + u'.2)
      IsInfinitesimal w' ∧ (1 / 2 : T.carrier) * |w| ≤ |w'| ∧ |w'| ≤ 2 * |w| := by
  set w := u.1 / (1 + u.2)
  set m11 := sqrtU T (e₂.s22 / e₂.det)
  set m12 := -e₂.s12 / sqrtU T (e₂.s22 * e₂.det)
  set m22 := 1 / sqrtU T e₂.s22
  -- Parameter bounds on `m11, m12, m22` from `e₂.nearDisk sB`
  have hpar : (99 / 100 : T.carrier) ≤ m11 ∧ m11 ≤ (101 / 100 : T.carrier) ∧
      |m12| ≤ (1 / 100 : T.carrier) ∧ (1 : T.carrier) ≤ m22 ∧ m22 ≤ (101 / 100 : T.carrier) := by
    have hsup2 : ∀ v : T.carrier × T.carrier, v.1 ^ 2 + v.2 ^ 2 = 1 →
        1 - sB ≤ e₂.halfWidth v ∧ e₂.halfWidth v ≤ 1 := fun v hv => by
      have hneg : (-v.1) ^ 2 + (-v.2) ^ 2 = 1 := by linarith
      obtain ⟨α1, hc1, hs1⟩ := exists_cosU_sinU T v hv
      obtain ⟨α2, hc2, hs2⟩ := exists_cosU_sinU T (-v.1, -v.2) hneg
      have hl1 := (abs_le.mp (hn2 α1)).1; have hl2 := (abs_le.mp (hn2 α2)).1
      have he1 : e₂.supportFn v = e₂.supportTheta α1 := by rw [supportTheta, hc1, hs1]
      have he2 : e₂.supportFn (-v.1, -v.2) = e₂.supportTheta α2 := by rw [supportTheta, hc2, hs2]
      have hh1 := (subset_iff_supportFn_le T e₂ (unitDisk T)).mp (by rwa [unitDisk_toSet]) v
      have hh2 := (subset_iff_supportFn_le T e₂ (unitDisk T)).mp (by rwa [unitDisk_toSet]) (-v.1, -v.2)
      have hu1 : (unitDisk T).supportFn v = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, hv, sqrtU_one]
      have hu2 : (unitDisk T).supportFn (-v.1, -v.2) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, hv, sqrtU_one]
      have hsum : e₂.supportFn v + e₂.supportFn (-v.1, -v.2) = 2 * e₂.halfWidth v := by
        have hqn : e₂.quadForm (-v.1, -v.2) = e₂.quadForm v := by simp [quadForm]
        simp only [supportFn, halfWidth, hqn]; ring
      constructor <;> linarith
    have h10 := hsup2 (1, 0) (by norm_num); have h01 := hsup2 (0, 1) (by norm_num)
    have hs11 : (1 - sB) ^ 2 ≤ e₂.s11 ∧ e₂.s11 ≤ 1 := by
      have hsq : e₂.s11 = (e₂.halfWidth (1, 0)) ^ 2 := by rw [e₂.halfWidth_sq]; simp [quadForm]
      constructor <;> nlinarith only [hsq, h10.1, h10.2, hsB0, hsB]
    have hs22 : (1 - sB) ^ 2 ≤ e₂.s22 ∧ e₂.s22 ≤ 1 := by
      have hsq : e₂.s22 = (e₂.halfWidth (0, 1)) ^ 2 := by rw [e₂.halfWidth_sq]; simp [quadForm]
      constructor <;> nlinarith only [hsq, h01.1, h01.2, hsB0, hsB]
    set s2 := sqrtU T (1 / 2 : T.carrier)
    have hs2_sq : s2 ^ 2 = (1 / 2 : T.carrier) := sqrtU_sq T (by norm_num)
    have hp := hsup2 (s2, s2) (by nlinarith only [hs2_sq])
    have hm := hsup2 (s2, -s2) (by nlinarith only [hs2_sq])
    have hs12 : |e₂.s12| ≤ 2 * sB := by
      have hqp : e₂.quadForm (s2, s2) = (e₂.s11 + e₂.s22) / 2 + e₂.s12 := by
        simp only [quadForm]; rw [show 2 * e₂.s12 * s2 * s2 = 2 * e₂.s12 * s2 ^ 2 by ring, hs2_sq]; ring
      have hqm : e₂.quadForm (s2, -s2) = (e₂.s11 + e₂.s22) / 2 - e₂.s12 := by
        simp only [quadForm]
        rw [show 2 * e₂.s12 * s2 * -s2 = -(2 * e₂.s12 * s2 ^ 2) by ring, show (-s2) ^ 2 = s2 ^ 2 by ring, hs2_sq]; ring
      have hqp_hi : e₂.quadForm (s2, s2) ≤ 1 := by rw [← e₂.halfWidth_sq]; nlinarith only [hp.1, hp.2, hsB0, hsB]
      have hqm_hi : e₂.quadForm (s2, -s2) ≤ 1 := by rw [← e₂.halfWidth_sq]; nlinarith only [hm.1, hm.2, hsB0, hsB]
      rw [abs_le]; constructor <;> nlinarith only [hqp, hqm, hqp_hi, hqm_hi, hs11.1, hs22.1, hsB0, hsB]
    have hdet : 1 - 5 * sB ≤ e₂.det ∧ e₂.det ≤ 1 := by
      have h1 := abs_le.mp hs12; have hsq : e₂.s12 ^ 2 ≤ 4 * sB ^ 2 := by nlinarith only [h1.1, h1.2]
      have hdeq : e₂.det = e₂.s11 * e₂.s22 - e₂.s12 ^ 2 := rfl
      constructor <;> nlinarith only [hdeq, hs11.1, hs11.2, hs22.1, hs22.2, hsq, sq_nonneg e₂.s12, hsB0, hsB]
    have hw2_pos : 0 < sqrtU T e₂.s22 := sqrtU_pos T e₂.s22_pos
    have hw2_b : 1 - sB ≤ sqrtU T e₂.s22 ∧ sqrtU T e₂.s22 ≤ 1 := by
      have hsq := sqrtU_sq T e₂.s22_pos.le; constructor <;> nlinarith only [hsq, hs22.1, hs22.2, hw2_pos, hsB0, hsB]
    have hm22_lo : 1 ≤ m22 := by dsimp only [m22]; rw [one_le_div hw2_pos]; exact hw2_b.2
    have hm22_hi : m22 ≤ 101 / 100 := by dsimp only [m22]; rw [div_le_iff₀ hw2_pos]; nlinarith only [hw2_b.1, hsB0, hsB]
    have hm11_pos : 0 < m11 := sqrtU_pos T (div_pos e₂.s22_pos e₂.det_pos)
    have hm11_sq : m11 ^ 2 = e₂.s22 / e₂.det := sqrtU_sq T (div_nonneg e₂.s22_pos.le e₂.det_pos.le)
    have hm11_lo : 99 / 100 ≤ m11 := by
      have hlo : (99 / 100 : T.carrier) ^ 2 ≤ e₂.s22 / e₂.det := by rw [le_div_iff₀ e₂.det_pos]; nlinarith only [hs22.1, hdet.2, hsB0, hsB]
      nlinarith only [hm11_sq, hlo, hm11_pos]
    have hm11_hi : m11 ≤ 101 / 100 := by
      have hhi : e₂.s22 / e₂.det ≤ (101 / 100 : T.carrier) ^ 2 := by rw [div_le_iff₀ e₂.det_pos]; nlinarith only [hs22.2, hdet.1, hsB0, hsB]
      nlinarith only [hm11_sq, hhi, hm11_pos]
    have hm12_b : |m12| ≤ 1 / 100 := by
      have hden_pos : 0 < sqrtU T (e₂.s22 * e₂.det) := sqrtU_pos T (mul_pos e₂.s22_pos e₂.det_pos)
      have hden_lo : (9 / 10 : T.carrier) ≤ sqrtU T (e₂.s22 * e₂.det) := by
        have hsq := sqrtU_sq T (mul_nonneg e₂.s22_pos.le e₂.det_pos.le); nlinarith only [hsq, hs22.1, hdet.1, hden_pos, hsB0, hsB]
      dsimp only [m12]; rw [abs_div, abs_neg, abs_of_pos hden_pos, div_le_iff₀ hden_pos]; nlinarith only [hs12, hden_lo, hsB0, hsB]
    exact ⟨hm11_lo, hm11_hi, hm12_b, hm22_lo, hm22_hi⟩
  -- Solve `Aᵀ v = u` (`v₁ = u₁ / m11`, `v₂ = (u₂ - m12 * v₁) / m22`)
  have hm11_pos : 0 < m11 := by linarith only [hpar.1]
  have hm22_pos : 0 < m22 := by linarith only [hpar.2.2.2.1]
  set v1 := u.1 / m11
  set v2 := (u.2 - m12 * v1) / m22
  have hAT : (m11 * v1 + 0 * v2, m12 * v1 + m22 * v2) = u := by
    ext <;> dsimp only [v1, v2] <;> field_simp [hm11_pos.ne', hm22_pos.ne'] <;> ring
  have hw_small : |w| ≤ (1 / 10 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hw_inf) (1 / 10) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; exact h.le
  have h1p : 1 + u.2 ≠ 0 := fun h0 => hu_ne (Prod.ext (by nlinarith only [hu, h0]) (by linarith))
  have hu_stereo : u.1 = 2 * w / (1 + w ^ 2) ∧ u.2 = (1 - w ^ 2) / (1 + w ^ 2) := by
    have hw : u.1 = w * (1 + u.2) := ((eq_div_iff h1p).mp rfl).symm
    have h1w : 1 + w ^ 2 ≠ 0 := by positivity
    have h2 : (1 + u.2) * (1 + w ^ 2) = 2 := by dsimp only [w]; field_simp [h1p]; nlinarith only [hu]
    exact ⟨by rw [eq_div_iff h1w]; calc u.1 * (1 + w ^ 2) = w * ((1 + u.2) * (1 + w ^ 2)) := by rw [hw]; ring
                _ = 2 * w := by rw [h2]; ring,
           by rw [eq_div_iff h1w]; nlinarith only [h2]⟩
  have hu2_lo : (9 / 10 : T.carrier) ≤ u.2 := by
    rw [hu_stereo.2, le_div_iff₀ (by positivity)]
    have hsq : w ^ 2 ≤ 1 / 100 := by rw [← sq_abs w]; nlinarith only [hw_small, abs_nonneg w]
    nlinarith only [hsq]
  have hu1_b : (19 / 10 : T.carrier) * |w| ≤ |u.1| ∧ |u.1| ≤ 2 * |w| := by
    rw [hu_stereo.1, abs_div (2 * w), abs_mul 2 w, abs_of_pos (by norm_num : (0 : T.carrier) < 2), abs_of_pos (by positivity : (0 : T.carrier) < 1 + w ^ 2)]
    have hsq : w ^ 2 ≤ 1 / 100 := by rw [← sq_abs w]; nlinarith only [hw_small, abs_nonneg w]
    rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> nlinarith only [hsq, abs_nonneg w]
  have hv1_b : (18 / 10 : T.carrier) * |w| ≤ |v1| ∧ |v1| ≤ (21 / 10 : T.carrier) * |w| := by
    dsimp only [v1]; rw [abs_div u.1 m11, abs_of_pos hm11_pos, le_div_iff₀ hm11_pos, div_le_iff₀ hm11_pos]
    constructor <;> nlinarith only [hu1_b.1, hu1_b.2, hpar.1, hpar.2.1, abs_nonneg w]
  have hv2_b : (85 / 100 : T.carrier) ≤ v2 ∧ v2 ≤ (105 / 100 : T.carrier) := by
    dsimp only [v2]; rw [le_div_iff₀ hm22_pos, div_le_iff₀ hm22_pos]
    have hu2_hi : u.2 ≤ 1 := by nlinarith only [hu, sq_nonneg u.1]
    have hm12v1 : |m12 * v1| ≤ 1 / 100 := by
      rw [abs_mul]; nlinarith only [hpar.2.2.1, hv1_b.2, hw_small, abs_nonneg v1, abs_nonneg w]
    have h1 := abs_le.mp hm12v1
    constructor <;> nlinarith only [hu2_lo, hu2_hi, h1.1, h1.2, hpar.2.2.2.1, hpar.2.2.2.2]
  have hr_sq_pos : 0 < v1 ^ 2 + v2 ^ 2 := by nlinarith only [hv2_b.1, sq_nonneg v1]
  set r := sqrtU T (v1 ^ 2 + v2 ^ 2)
  have hr_pos : 0 < r := sqrtU_pos T hr_sq_pos
  have hr_sq : r ^ 2 = v1 ^ 2 + v2 ^ 2 := sqrtU_sq T hr_sq_pos.le
  have hr_b : (85 / 100 : T.carrier) ≤ r ∧ r ≤ (115 / 100 : T.carrier) := by
    have hv1_hi : |v1| ≤ 21 / 100 := by linarith only [hv1_b.2, hw_small]
    have hv1_sq : v1 ^ 2 ≤ 1 / 20 := by rw [← sq_abs v1]; nlinarith only [hv1_hi, abs_nonneg v1]
    constructor <;> nlinarith only [hr_sq, hv2_b.1, hv2_b.2, hv1_sq, sq_nonneg v1, hr_pos]
  set u' : T.carrier × T.carrier := (v1 / r, v2 / r)
  have hu' : u'.1 ^ 2 + u'.2 ^ 2 = 1 := by dsimp only [u']; field_simp [hr_pos.ne']; linarith
  have hu'_ne : u' ≠ (0, -1) := by
    intro h; have h2 := congrArg Prod.snd h; dsimp only [u'] at h2
    have hv2_neg : v2 = -r := by rw [div_eq_iff hr_pos.ne'] at h2; linarith
    linarith only [hv2_neg, hv2_b.1, hr_pos]
  have hsep' : (e₂.northNorm e_B).supportFn u' < (e₂.northNorm e_A).supportFn u' := by
    have hhom : ∀ e : ShapeEllipseU T, e.supportFn (v1, v2) = r * e.supportFn u' := fun e => by
      have hq : e.quadForm (v1, v2) = r ^ 2 * e.quadForm u' := by simp only [quadForm, u']; field_simp [hr_pos.ne']
      have hw : e.halfWidth (v1, v2) = r * e.halfWidth u' := by
        simp only [halfWidth, hq, sqrtU_mul T (sq_nonneg r), sqrtU_sq_eq_abs, abs_of_pos hr_pos]
      simp only [supportFn, hw, u']; field_simp [hr_pos.ne']
    have hdiff : (e₂.northNorm e_A).supportFn (v1, v2) - (e₂.northNorm e_B).supportFn (v1, v2) =
        e_A.supportFn u - e_B.supportFn u := by
      dsimp only [northNorm]; rw [e_A.affineMap_supportFn, e_B.affineMap_supportFn]; dsimp only
      change (_ + e_A.supportFn (m11 * v1 + 0 * v2, m12 * v1 + m22 * v2)) -
        (_ + e_B.supportFn (m11 * v1 + 0 * v2, m12 * v1 + m22 * v2)) = _
      rw [hAT]; ring
    rw [hhom (e₂.northNorm e_A), hhom (e₂.northNorm e_B)] at hdiff
    nlinarith only [hdiff, hsep, hr_pos]
  set w' := u'.1 / (1 + u'.2)
  have hw'_eq : w' = v1 / (r + v2) := by dsimp only [w', u']; field_simp [hr_pos.ne']
  have hrpv2_pos : 0 < r + v2 := by linarith only [hr_b.1, hv2_b.1]
  have hw'_b : (1 / 2 : T.carrier) * |w| ≤ |w'| ∧ |w'| ≤ 2 * |w| := by
    rw [hw'_eq, abs_div v1 (r + v2), abs_of_pos hrpv2_pos, le_div_iff₀ hrpv2_pos, div_le_iff₀ hrpv2_pos]
    constructor <;> nlinarith only [hv1_b.1, hv1_b.2, hr_b.1, hr_b.2, hv2_b.1, hv2_b.2, abs_nonneg w]
  exact ⟨u', hu', hu'_ne, hsep', (hw_inf.mul_finite (isFinite_ofReal T 2)).of_abs_le
    (by rw [abs_mul, map_ofNat, abs_of_pos (by norm_num : (0 : T.carrier) < 2)]; linarith only [hw'_b.2, abs_nonneg w]),
    hw'_b.1, hw'_b.2⟩

set_option maxHeartbeats 800000 in
/-- **Pushforward North-Locking (`(eq:fpush)` for Stage 1(a))**:
If a box `B_int` in its `e_top.northNorm` frame obeys `A₀ + √(a₄ A₀) ≪ M₂` and `ρ := √(M₂ / a₄)` is
infinitesimal (`0 < M₂ < a₄ ≤ 20 sB`), and every separating normal pushed into the `g_ρ`-boosted frame
concentrates at `(0, +1)`, then in the ORIGINAL frame EVERY witness `u` (`w := u₁ / (1 + u₂)` inf)
obeys `IsLittleO (a4Box * w^2) M2Box`! -/
lemma boost_pushforward_north_implies_o {T : UltraTree} (e_top e_A e_B : ShapeEllipseU T)
    (sB A0 M2 a4 : T.carrier) (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (h2B : e_top.toSet ⊆ unitDisk2DU T) (hn_top : e_top.nearDisk sB)
    (hAB_sub : e_A.toSet ⊆ e_top.toSet) (hB_sub : e_B.toSet ⊆ e_top.toSet)
    (hA0_nn : 0 ≤ A0) (hM2_pos : 0 < M2) (ha4_pos : 0 < a4)
    (ha4_inf : IsInfinitesimal a4) (hM2_inf : IsInfinitesimal M2)
    (hdom : IsLittleO (A0 + sqrtU T (a4 * A0)) M2)
    (hρ_inf : IsInfinitesimal (sqrtU T (M2 / a4)))
    -- `e_B' := e_top.northNorm e_B` has dual coefficients bounded by `(A0, M2, a4)`
    (hB'_A0 : (e_top.northNorm e_B).dualCoeff0 ≤ A0)
    (hB'_A2 : (e_top.northNorm e_B).dualCoeff2 ≤ M2)
    (hB'_A4 : (e_top.northNorm e_B).dualCoeff4 ≤ a4)
    -- Witness `u` in the original frame with infinitesimal `w = u₁ / (1 + u₂)`
    (u : T.carrier × T.carrier) (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (hu_ne : u ≠ (0, -1))
    (hw_inf : IsInfinitesimal (u.1 / (1 + u.2)))
    (hsep : e_B.supportFn u < e_A.supportFn u)
    -- All witnesses of `g_ρ(northNorm e_A) ⊈ g_ρ(northNorm e_B)` concentrate at `(0, +1)`!
    (hpush_north : ∀ u_t : T.carrier × T.carrier, u_t.1 ^ 2 + u_t.2 ^ 2 = 1 →
      (boostShapeEllipseU (e_top.northNorm e_B) (sqrtU T (M2 / a4))
        (by rw [← e_top.northNorm_self]; exact (northNorm_subset_iff e_top e_B e_top).mpr hB_sub)
        (sqrtU_pos T (div_pos hM2_pos ha4_pos))).supportFn u_t <
      (boostShapeEllipseU (e_top.northNorm e_A) (sqrtU T (M2 / a4))
        (by rw [← e_top.northNorm_self]; exact (northNorm_subset_iff e_top e_A e_top).mpr hAB_sub)
        (sqrtU_pos T (div_pos hM2_pos ha4_pos))).supportFn u_t →
      IsInfinitesimal u_t.1 ∧ IsInfinitesimal (u_t.2 - 1)) :
    IsLittleO (a4 * (u.1 / (1 + u.2)) ^ 2) M2 := by
  have hsB_small : sB ≤ (1 / 100000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num); rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h; exact h.le
  obtain ⟨u', hu', hu'_ne, hsep', hw'_inf, hw'_lo, hw'_hi⟩ :=
    northNorm_sep_pushforward e_top e_A e_B sB hsB0 hsB_small h2B hn_top u hu hu_ne hw_inf hsep
  set w := u.1 / (1 + u.2)
  set w' := u'.1 / (1 + u'.2)
  set ρ := sqrtU T (M2 / a4)
  have hρ_pos : 0 < ρ := sqrtU_pos T (div_pos hM2_pos ha4_pos)
  have hρ_sq : ρ ^ 2 = M2 / a4 := sqrtU_sq T (div_nonneg hM2_pos.le ha4_pos.le)
  have h1B' : (e_top.northNorm e_A).toSet ⊆ unitDisk2DU T := by rw [← e_top.northNorm_self]; exact (northNorm_subset_iff e_top e_A e_top).mpr hAB_sub
  have h2B' : (e_top.northNorm e_B).toSet ⊆ unitDisk2DU T := by rw [← e_top.northNorm_self]; exact (northNorm_subset_iff e_top e_B e_top).mpr hB_sub
  -- Push `u'` forward through `boost_sep_pushforward`!
  have hpush := boost_sep_pushforward T (e_top.northNorm e_A) (e_top.northNorm e_B) ρ h1B' h2B' hρ_pos u' hu' hsep'
  set k₀ := (e_top.northNorm e_B).supportFn u'
  set eps' := 1 - k₀
  set α := (ρ⁻¹ + ρ) / 2
  set β := (ρ⁻¹ - ρ) / 2
  set n := (u'.1, α * u'.2 - β * k₀)
  set r := sqrtU T (n.1 ^ 2 + n.2 ^ 2)
  have hr_pos : 0 < r := hpush.1
  have hr_sq : r ^ 2 = n.1 ^ 2 + n.2 ^ 2 := sqrtU_sq T (by positivity)
  have hu_t_unit : (n.1 / r) ^ 2 + (n.2 / r) ^ 2 = 1 := by field_simp [hr_pos.ne']; linarith
  have hnorth := hpush_north (n.1 / r, n.2 / r) hu_t_unit hpush.2
  -- Prove `IsLittleO (a4 * w'^2) M2` (which immediately transfers to `w` via `|w| ≤ 2 |w'|`)!
  have hw'_o : IsLittleO (a4 * w' ^ 2) M2 := by
    rw [isLittleO_pos_iff (mul_nonneg ha4_pos.le (sq_nonneg w')) hM2_pos]
    intro C hC
    by_contra hgt; push Not at hgt
    -- So `M2 < C * a4 * w'^2`, i.e., `(w' / ρ)^2 > 1 / C`!
    set t := w' / ρ
    have ht2_gt : (ofReal T C)⁻¹ < t ^ 2 := by
      have hC_pos : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
      rw [inv_lt_iff_one_lt_mul₀' hC_pos]
      have heq : t ^ 2 = a4 * w' ^ 2 / M2 := by dsimp only [t]; rw [div_pow, hρ_sq]; field_simp [hM2_pos.ne', ha4_pos.ne']
      rw [heq, ← mul_div_assoc, one_lt_div hM2_pos]; exact hgt
    -- Bound `eps' = 1 - k₀ ≤ (A0 + |A1| |w'| + M2 w'^2 + |A3| |w'|^3 + a4 w'^4) / (1 + w'^2)^2`
    have hu'_stereo : u' = uStereoU T w' := by
      have h1p : 1 + u'.2 ≠ 0 := fun h0 => hu'_ne (Prod.ext (by nlinarith only [hu', h0]) (by linarith))
      have hw : u'.1 = w' * (1 + u'.2) := ((eq_div_iff h1p).mp rfl).symm
      have h1w : 1 + w' ^ 2 ≠ 0 := by positivity
      have h2 : (1 + u'.2) * (1 + w' ^ 2) = 2 := by dsimp only [w']; field_simp [h1p]; nlinarith only [hu']
      unfold uStereoU; ext
      · rw [eq_div_iff h1w]; calc u'.1 * (1 + w' ^ 2) = w' * ((1 + u'.2) * (1 + w' ^ 2)) := by rw [hw]; ring
          _ = 2 * w' := by rw [h2]; ring
      · rw [eq_div_iff h1w]; nlinarith only [h2]
    have hq_nn : ∀ x, 0 ≤ (e_top.northNorm e_B).dualCoeff0 + (e_top.northNorm e_B).dualCoeff1 * x +
        (e_top.northNorm e_B).dualCoeff2 * x ^ 2 + (e_top.northNorm e_B).dualCoeff3 * x ^ 3 +
        (e_top.northNorm e_B).dualCoeff4 * x ^ 4 := fun x => by
      rw [← dualQuartic_eq_poly_ultra]; exact (dualQuartic_part1_ultra T _ h2B' x).2.1
    have hqb := nonneg_quartic_coeff_bounds_ultra T _ _ _ _ _ hq_nn
    have hM2_sm : M2 ≤ 1 / 10000 := by
      have h := (isInfinitesimal_iff_lt.mp hM2_inf) (1 / 10000) (by norm_num); rw [abs_of_pos hM2_pos, map_div₀, map_one, map_ofNat] at h; exact h.le
    have ha4_sm : a4 ≤ 1 / 10000 := by
      have h := (isInfinitesimal_iff_lt.mp ha4_inf) (1 / 10000) (by norm_num); rw [abs_of_pos ha4_pos, map_div₀, map_one, map_ofNat] at h; exact h.le
    have hw'_sm : |w'| ≤ 1 / 10000 := by
      have h := (isInfinitesimal_iff_lt.mp hw'_inf) (1 / 10000) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; exact h.le
    have hA0_lt : A0 < (1 / 1000 : T.carrier) * M2 ∧ sqrtU T (a4 * A0) < (1 / 1000 : T.carrier) * M2 := by
      have h := isLittleO_lt_mul_of_pos hdom (add_nonneg hA0_nn (sqrtU_nonneg _ _)) hM2_pos (by norm_num : (0 : ℝ) < 1 / 1000)
      rw [map_div₀, map_one, map_ofNat] at h
      exact ⟨by linarith only [h, sqrtU_nonneg T (a4 * A0)], by linarith only [h, hA0_nn]⟩
    have heps_le : eps' ≤ ((e_top.northNorm e_B).dualCoeff0 + |(e_top.northNorm e_B).dualCoeff1| * |w'| +
        M2 * w' ^ 2 + |(e_top.northNorm e_B).dualCoeff3| * |w'| ^ 3 + a4 * w' ^ 4) / (1 + w' ^ 2) ^ 2 := by
      set e' := e_top.northNorm e_B
      have hfac := (dualQuartic_part1_ultra T e' h2B' w').1
      rw [← hu'_stereo, dualQuartic_eq_poly_ultra] at hfac
      have hs1_le : e'.supportFn (0, 1) ≤ 1 := by
        have h := (subset_iff_supportFn_le T e' (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, 1)
        simpa [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one] using h
      have hs2_le : e'.supportFn (0, -1) ≤ 1 := by
        have h := (subset_iff_supportFn_le T e' (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, -1)
        simpa [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one] using h
      have hs_sum : e'.supportFn (0, 1) + e'.supportFn (0, -1) = 2 * sqrtU T e'.s22 := by
        simp only [supportFn, halfWidth, quadForm]; ring
      have hA0_fac : e'.dualCoeff0 = (1 - e'.supportFn (0, 1)) * (1 + e'.supportFn (0, -1)) := by
        have hsq := sqrtU_sq T e'.s22_pos.le
        simp [ShapeEllipseU.dualCoeff0, supportFn, halfWidth, quadForm]; nlinarith only [hsq]
      have hA4_fac : e'.dualCoeff4 = (1 - e'.supportFn (0, -1)) * (1 + e'.supportFn (0, 1)) := by
        have hsq := sqrtU_sq T e'.s22_pos.le
        simp [ShapeEllipseU.dualCoeff4, supportFn, halfWidth, quadForm]; nlinarith only [hsq]
      have hs22_pos : 0 < sqrtU T e'.s22 := sqrtU_pos T e'.s22_pos
      have hs11_pos : 0 < e'.s11 := by
        have hd := e'.det_pos; dsimp only [ShapeEllipseU.det] at hd
        nlinarith only [hd, sq_nonneg e'.s12, e'.s22_pos]
      have hs_both : (99 / 100 : T.carrier) ≤ e'.supportFn (0, 1) ∧ (99 / 100 : T.carrier) ≤ e'.supportFn (0, -1) := by
        have h0_sm : (1 - e'.supportFn (0, 1)) * (1 + e'.supportFn (0, -1)) ≤ 1 / 10000 := by
          rw [← hA0_fac]; linarith only [hB'_A0, hA0_lt.1, hM2_sm, hM2_pos]
        have h4_sm : (1 - e'.supportFn (0, -1)) * (1 + e'.supportFn (0, 1)) ≤ 1 / 10000 := by
          rw [← hA4_fac]; linarith only [hB'_A4, ha4_sm]
        by_cases h1 : (0 : T.carrier) ≤ e'.supportFn (0, 1)
        · have hs2_ge : (99 / 100 : T.carrier) ≤ e'.supportFn (0, -1) := by nlinarith only [h4_sm, h1]
          exact ⟨by nlinarith only [h0_sm, hs2_ge], hs2_ge⟩
        · have h2 : (0 : T.carrier) < e'.supportFn (0, -1) := by linarith only [hs_sum, hs22_pos, h1]
          have hs1_ge : (99 / 100 : T.carrier) ≤ e'.supportFn (0, 1) := by nlinarith only [h0_sm, h2]
          exact ⟨hs1_ge, by nlinarith only [h4_sm, hs1_ge]⟩
      have hs22_ge : (9 / 10 : T.carrier) ≤ e'.s22 := by
        have hsq := sqrtU_sq T e'.s22_pos.le; nlinarith only [hsq, hs_sum, hs_both.1, hs_both.2, hs22_pos]
      have hs11_le : e'.s11 ≤ 1 := by
        have h1 := (subset_iff_supportFn_le T e' (unitDisk T)).mp (by rwa [unitDisk_toSet]) (1, 0)
        have h2 := (subset_iff_supportFn_le T e' (unitDisk T)).mp (by rwa [unitDisk_toSet]) (-1, 0)
        have hu1 : (unitDisk T).supportFn (1, 0) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
        have hu2 : (unitDisk T).supportFn (-1, 0) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
        have hsum : e'.supportFn (1, 0) + e'.supportFn (-1, 0) = 2 * sqrtU T e'.s11 := by
          simp only [supportFn, halfWidth, quadForm]; ring
        have hsq := sqrtU_sq T hs11_pos.le; nlinarith only [h1, h2, hu1, hu2, hsum, hsq, sqrtU_pos T hs11_pos]
      have hs22_le : e'.s22 ≤ 1 := by
        have hsq := sqrtU_sq T e'.s22_pos.le; nlinarith only [hsq, hs_sum, hs1_le, hs2_le, hs22_pos]
      have hs12_le : |e'.s12| ≤ 1 := by
        have hd := e'.det_pos; dsimp only [ShapeEllipseU.det] at hd
        have hsq : e'.s12 ^ 2 ≤ 1 := by nlinarith only [hd, hs11_le, hs22_le, hs11_pos, e'.s22_pos]
        rw [← sq_abs e'.s12] at hsq; nlinarith only [hsq, abs_nonneg e'.s12]
      have hu'_b : |u'.1| ≤ 1 / 1000 ∧ (99 / 100 : T.carrier) ≤ u'.2 := by
        have h1w : (1 : T.carrier) ≤ 1 + w' ^ 2 := by linarith [sq_nonneg w']
        have hw2 : w' ^ 2 ≤ 1 / 100000 := by rw [← sq_abs w']; nlinarith only [hw'_sm, abs_nonneg w']
        have hu1_eq : u'.1 = 2 * w' / (1 + w' ^ 2) := by rw [hu'_stereo]; rfl
        have hu2_eq : u'.2 = (1 - w' ^ 2) / (1 + w' ^ 2) := by rw [hu'_stereo]; rfl
        refine ⟨?_, ?_⟩
        · rw [hu1_eq, abs_div (2 * w'), abs_mul 2 w', abs_of_pos (by norm_num : (0 : T.carrier) < 2),
            abs_of_pos (by positivity : (0 : T.carrier) < 1 + w' ^ 2), div_le_iff₀ (by positivity)]
          nlinarith only [hw'_sm, h1w]
        · rw [hu2_eq, le_div_iff₀ (by positivity)]; nlinarith only [hw2]
      have hq_ge : (1 / 2 : T.carrier) ≤ e'.quadForm u' := by
        have h12 : |2 * e'.s12 * u'.1 * u'.2| ≤ 2 * (1 / 1000) := by
          have hu2_le : |u'.2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hu', sq_nonneg u'.1]
          have h1 : |2 * e'.s12 * u'.1 * u'.2| = 2 * |e'.s12| * |u'.1| * |u'.2| := by
            simp only [abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2)]
          have hp12 : |e'.s12| * |u'.1| ≤ 1 / 1000 := by nlinarith only [hs12_le, hu'_b.1, abs_nonneg e'.s12, abs_nonneg u'.1]
          rw [h1]; nlinarith only [hp12, hu2_le, abs_nonneg u'.2, abs_nonneg e'.s12, abs_nonneg u'.1]
        have h12' := (abs_le.mp h12).1
        dsimp only [ShapeEllipseU.quadForm]
        nlinarith only [hs22_ge, hu'_b.2, hs11_pos, sq_nonneg u'.1, h12']
      have hhw_ge : (3 / 5 : T.carrier) ≤ e'.halfWidth u' := by
        have hsq := e'.halfWidth_sq u'
        have hnn : 0 ≤ e'.halfWidth u' := sqrtU_nonneg T (e'.quadForm u')
        nlinarith only [hsq, hq_ge, hnn]
      have hsup_u'_le : e'.supportFn u' ≤ 1 := by
        have h := (subset_iff_supportFn_le T e' (unitDisk T)).mp (by rwa [unitDisk_toSet]) u'
        simpa [unitDisk, supportFn, halfWidth, quadForm, hu', sqrtU_one] using h
      have hneg_ge : (1 : T.carrier) ≤ 1 + e'.supportFn (-u'.1, -u'.2) := by
        have hsum : e'.supportFn u' + e'.supportFn (-u'.1, -u'.2) = 2 * e'.halfWidth u' := by
          have hqn : e'.quadForm (-u'.1, -u'.2) = e'.quadForm u' := by simp [quadForm]
          simp only [supportFn, halfWidth, hqn]; ring
        linarith only [hsum, hhw_ge, hsup_u'_le]
      have hup : eps' ≤ (e'.dualCoeff0 + e'.dualCoeff1 * w' + e'.dualCoeff2 * w' ^ 2 +
          e'.dualCoeff3 * w' ^ 3 + e'.dualCoeff4 * w' ^ 4) / (1 + w' ^ 2) ^ 2 := by
        have heps_nn' : 0 ≤ eps' := by dsimp only [eps', k₀]; linarith only [hsup_u'_le]
        rw [le_div_iff₀ (by positivity : (0 : T.carrier) < (1 + w' ^ 2) ^ 2)]
        have hfac' : (1 + w' ^ 2) ^ 2 * eps' * (1 + e'.supportFn (-u'.1, -u'.2)) =
            e'.dualCoeff0 + e'.dualCoeff1 * w' + e'.dualCoeff2 * w' ^ 2 + e'.dualCoeff3 * w' ^ 3 + e'.dualCoeff4 * w' ^ 4 := by
          dsimp only [eps', k₀]; exact hfac.symm
        have hnn : 0 ≤ (1 + w' ^ 2) ^ 2 * eps' := mul_nonneg (sq_nonneg _) heps_nn'
        nlinarith only [hfac', hneg_ge, hnn]
      have h1 := le_abs_self (e'.dualCoeff1 * w'); rw [abs_mul] at h1
      have h3 := le_abs_self (e'.dualCoeff3 * w' ^ 3); rw [abs_mul, abs_pow] at h3
      have h2 : e'.dualCoeff2 * w' ^ 2 ≤ M2 * w' ^ 2 := mul_le_mul_of_nonneg_right hB'_A2 (sq_nonneg w')
      have h4 : e'.dualCoeff4 * w' ^ 4 ≤ a4 * w' ^ 4 := mul_le_mul_of_nonneg_right hB'_A4 (by positivity)
      have hden : (0 : T.carrier) < (1 + w' ^ 2) ^ 2 := by positivity
      exact le_trans hup (div_le_div_of_nonneg_right (by linarith only [h1, h2, h3, h4]) hden.le)
    -- Show `ρ⁻¹^2 * (1 + w'^2) * eps' ≤ (1 / 100) * (1 + t^2)`!
    have hΓ_le : max 0 (e_top.northNorm e_B).dualCoeff2 +
        2 * sqrtU T ((e_top.northNorm e_B).dualCoeff0 * (e_top.northNorm e_B).dualCoeff4) ≤ 2 * M2 := by
      have hm1 : max 0 (e_top.northNorm e_B).dualCoeff2 ≤ M2 := max_le hM2_pos.le hB'_A2
      have hm2 : sqrtU T ((e_top.northNorm e_B).dualCoeff0 * (e_top.northNorm e_B).dualCoeff4) ≤ sqrtU T (a4 * A0) := by
        rw [mul_comm a4 A0]; exact sqrtU_le_sqrtU T (mul_le_mul hB'_A0 hB'_A4 hqb.2.1 hA0_nn)
      linarith only [hm1, hm2, hA0_lt.2, hM2_pos]
    have hA1_le : |(e_top.northNorm e_B).dualCoeff1| ≤ 10 * sqrtU T (A0 * M2) := by
      have h1 := hqb.2.2.2.1
      have h2 : (e_top.northNorm e_B).dualCoeff0 * (max 0 (e_top.northNorm e_B).dualCoeff2 +
          2 * sqrtU T ((e_top.northNorm e_B).dualCoeff0 * (e_top.northNorm e_B).dualCoeff4)) ≤ 2 * (A0 * M2) := by
        have hm := mul_le_mul hB'_A0 hΓ_le (add_nonneg (le_max_left _ _) (mul_nonneg (by norm_num) (sqrtU_nonneg _ _))) hA0_nn
        linarith only [hm]
      have h3 := sqrtU_le_sqrtU T h2
      rw [sqrtU_mul T (by norm_num : (0 : T.carrier) ≤ 2)] at h3
      have hs2 : sqrtU T (2 : T.carrier) ≤ 10 / 7 := by
        have hsq := sqrtU_sq T (by norm_num : (0 : T.carrier) ≤ 2); nlinarith only [hsq, sqrtU_nonneg T (2 : T.carrier)]
      nlinarith only [h1, h3, hs2, sqrtU_nonneg T (A0 * M2)]
    have hA3_le : |(e_top.northNorm e_B).dualCoeff3| ≤ 12 * sqrtU T (a4 * M2) := by
      have h1 := hqb.2.2.2.2
      have h2 : (e_top.northNorm e_B).dualCoeff4 * (max 0 (e_top.northNorm e_B).dualCoeff2 +
          2 * sqrtU T ((e_top.northNorm e_B).dualCoeff0 * (e_top.northNorm e_B).dualCoeff4)) ≤ 2 * (a4 * M2) := by
        have hm := mul_le_mul hB'_A4 hΓ_le (add_nonneg (le_max_left _ _) (mul_nonneg (by norm_num) (sqrtU_nonneg _ _))) ha4_pos.le
        linarith only [hm]
      have h3 := sqrtU_le_sqrtU T h2
      rw [sqrtU_mul T (by norm_num : (0 : T.carrier) ≤ 2)] at h3
      have hs2 : sqrtU T (2 : T.carrier) ≤ 3 / 2 := by
        have hsq := sqrtU_sq T (by norm_num : (0 : T.carrier) ≤ 2); nlinarith only [hsq, sqrtU_nonneg T (2 : T.carrier)]
      nlinarith only [h1, h3, hs2, sqrtU_nonneg T (a4 * M2)]
    have hρinv2 : ρ⁻¹ ^ 2 = a4 / M2 := by rw [inv_pow, hρ_sq, inv_div]
    have hε_small : ((ρ⁻¹ ^ 2 - 1) / 2) * (1 + w' ^ 2) * eps' ≤ (1 / 100 : T.carrier) * (1 + t ^ 2) := by
      -- Since `eps' ≥ 0` and `1 + w'^2 ≥ 1`, `((ρ⁻¹^2 - 1)/2)(1 + w'^2) eps' ≤ (1/2) ρ⁻¹^2 * (A0 + |A1||w'| + M2 w'^2 + |A3||w'|^3 + a4 w'^4)`!
      have heps_nn : 0 ≤ eps' := by
        dsimp only [eps', k₀]
        have h1 := (subset_iff_supportFn_le T (e_top.northNorm e_B) (unitDisk T)).mp (by rwa [unitDisk_toSet]) u'
        have hu1 : (unitDisk T).supportFn u' = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, hu', sqrtU_one]
        linarith
      have h1w_ge1 : (1 : T.carrier) ≤ 1 + w' ^ 2 := by linarith [sq_nonneg w']
      have hnum_le : (1 + w' ^ 2) * eps' ≤ A0 + |(e_top.northNorm e_B).dualCoeff1| * |w'| +
          M2 * w' ^ 2 + |(e_top.northNorm e_B).dualCoeff3| * |w'| ^ 3 + a4 * w' ^ 4 := by
        have h1 := mul_le_mul_of_nonneg_left heps_le (by positivity : (0 : T.carrier) ≤ 1 + w' ^ 2)
        have h2 : (1 + w' ^ 2) * ((e_top.northNorm e_B).dualCoeff0 + |(e_top.northNorm e_B).dualCoeff1| * |w'| +
            M2 * w' ^ 2 + |(e_top.northNorm e_B).dualCoeff3| * |w'| ^ 3 + a4 * w' ^ 4) / (1 + w' ^ 2) ^ 2 =
            ((e_top.northNorm e_B).dualCoeff0 + |(e_top.northNorm e_B).dualCoeff1| * |w'| +
            M2 * w' ^ 2 + |(e_top.northNorm e_B).dualCoeff3| * |w'| ^ 3 + a4 * w' ^ 4) / (1 + w' ^ 2) := by
          field_simp [(by positivity : (1 + w' ^ 2 : T.carrier) ≠ 0)]
        have hnn_n : 0 ≤ (e_top.northNorm e_B).dualCoeff0 + |(e_top.northNorm e_B).dualCoeff1| * |w'| +
            M2 * w' ^ 2 + |(e_top.northNorm e_B).dualCoeff3| * |w'| ^ 3 + a4 * w' ^ 4 := by
          have := hqb.1; positivity
        have hdiv_le : ((e_top.northNorm e_B).dualCoeff0 + |(e_top.northNorm e_B).dualCoeff1| * |w'| +
            M2 * w' ^ 2 + |(e_top.northNorm e_B).dualCoeff3| * |w'| ^ 3 + a4 * w' ^ 4) / (1 + w' ^ 2) ≤
            (e_top.northNorm e_B).dualCoeff0 + |(e_top.northNorm e_B).dualCoeff1| * |w'| +
            M2 * w' ^ 2 + |(e_top.northNorm e_B).dualCoeff3| * |w'| ^ 3 + a4 * w' ^ 4 :=
          div_le_self hnn_n h1w_ge1
        linarith only [h1, h2, hdiv_le, hB'_A0,
          show (1 + w' ^ 2) * ((e_top.northNorm e_B).dualCoeff0 + |(e_top.northNorm e_B).dualCoeff1| * |w'| +
            M2 * w' ^ 2 + |(e_top.northNorm e_B).dualCoeff3| * |w'| ^ 3 + a4 * w' ^ 4) / (1 + w' ^ 2) ^ 2 =
            (1 + w' ^ 2) * (((e_top.northNorm e_B).dualCoeff0 + |(e_top.northNorm e_B).dualCoeff1| * |w'| +
            M2 * w' ^ 2 + |(e_top.northNorm e_B).dualCoeff3| * |w'| ^ 3 + a4 * w' ^ 4) / (1 + w' ^ 2) ^ 2) by ring]
      have hρ_le1 : ρ ≤ 1 := by
        have h := (isInfinitesimal_iff_lt.mp hρ_inf) 1 zero_lt_one; rw [abs_of_pos hρ_pos, map_one] at h; exact h.le
      have hρinv2_ge1 : (1 : T.carrier) ≤ ρ⁻¹ ^ 2 := by rw [inv_pow, one_le_inv₀ (sq_pos_of_pos hρ_pos)]; nlinarith only [hρ_pos, hρ_le1]
      -- Bound each of the 5 terms multiplied by `a4 / M2`!
      have ht0 : (a4 / M2) * A0 ≤ 1 / 1000 := by
        have h1 : a4 * A0 ≤ (1 / 1000 : T.carrier) ^ 2 * M2 ^ 2 := by
          have hs := sqrtU_sq T (mul_nonneg ha4_pos.le hA0_nn)
          have hsq := pow_le_pow_left₀ (sqrtU_nonneg _ _) hA0_lt.2.le 2
          rw [hs, mul_pow] at hsq; exact hsq
        rw [div_mul_eq_mul_div, div_le_iff₀ hM2_pos]; nlinarith only [h1, hM2_sm, hM2_pos]
      have ht2 : (a4 / M2) * (M2 * w' ^ 2) ≤ 1 / 1000 := by
        have heq : (a4 / M2) * (M2 * w' ^ 2) = a4 * w' ^ 2 := by field_simp [hM2_pos.ne']
        rw [heq]; have hw2 : w' ^ 2 ≤ 1 := by rw [← sq_abs w']; nlinarith only [hw'_sm, abs_nonneg w']
        nlinarith only [ha4_sm, ha4_pos, hw2]
      have ht4 : (a4 / M2) * (a4 * w' ^ 4) ≤ (1 / 1000 : T.carrier) * t ^ 2 := by
        have heq : (a4 / M2) * (a4 * w' ^ 4) = (a4 * w' ^ 2) * t ^ 2 := by
          dsimp only [t]; rw [div_pow w' ρ, hρ_sq]; field_simp [hM2_pos.ne', ha4_pos.ne']
        rw [heq]; have hw2 : w' ^ 2 ≤ 1 := by rw [← sq_abs w']; nlinarith only [hw'_sm, abs_nonneg w']
        have haw : a4 * w' ^ 2 ≤ 1 / 1000 := by nlinarith only [ha4_sm, ha4_pos, hw2]
        nlinarith only [haw, sq_nonneg t]
      have ht1 : (a4 / M2) * (|(e_top.northNorm e_B).dualCoeff1| * |w'|) ≤ (1 / 1000 : T.carrier) * (1 + t ^ 2) := by
        have hid1 : (a4 / M2) * sqrtU T (A0 * M2) * ρ = sqrtU T (a4 * A0) := by
          have hsq1 : ((a4 / M2) * sqrtU T (A0 * M2) * ρ) ^ 2 = a4 * A0 := by
            rw [mul_pow, mul_pow, sqrtU_sq T (mul_nonneg hA0_nn hM2_pos.le), hρ_sq]; field_simp [hM2_pos.ne', ha4_pos.ne']
          have hsq2 : sqrtU T (a4 * A0) ^ 2 = a4 * A0 := sqrtU_sq T (mul_nonneg ha4_pos.le hA0_nn)
          have hnn1 : 0 ≤ (a4 / M2) * sqrtU T (A0 * M2) * ρ := mul_nonneg (mul_nonneg (div_nonneg ha4_pos.le hM2_pos.le) (sqrtU_nonneg _ _)) hρ_pos.le
          nlinarith only [hsq1, hsq2, hnn1, sqrtU_nonneg T (a4 * A0)]
        have hm1 : |w'| = ρ * |t| := by dsimp only [t]; rw [abs_div w' ρ, abs_of_pos hρ_pos]; field_simp [hρ_pos.ne']
        have hstep : (a4 / M2) * (|(e_top.northNorm e_B).dualCoeff1| * |w'|) ≤ 10 * sqrtU T (a4 * A0) * |t| := by
          calc (a4 / M2) * (|(e_top.northNorm e_B).dualCoeff1| * |w'|)
              ≤ (a4 / M2) * (10 * sqrtU T (A0 * M2) * |w'|) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA1_le (abs_nonneg w')) (div_nonneg ha4_pos.le hM2_pos.le)
            _ = (a4 / M2) * (10 * sqrtU T (A0 * M2) * (ρ * |t|)) := by rw [hm1]
            _ = 10 * ((a4 / M2) * sqrtU T (A0 * M2) * ρ) * |t| := by ring
            _ = 10 * sqrtU T (a4 * A0) * |t| := by rw [hid1]
        have hsqt : |t| ≤ 1 + t ^ 2 := by rw [← sq_abs t]; nlinarith only [sq_nonneg (|t| - 1)]
        have hsm : 10 * sqrtU T (a4 * A0) ≤ 1 / 1000 := by linarith only [hA0_lt.2, hM2_sm]
        nlinarith only [hstep, hsqt, hsm, abs_nonneg t]
      have ht3 : (a4 / M2) * (|(e_top.northNorm e_B).dualCoeff3| * |w'| ^ 3) ≤ (1 / 1000 : T.carrier) * (1 + t ^ 2) := by
        have hm1 : |w'| = ρ * |t| := by dsimp only [t]; rw [abs_div w' ρ, abs_of_pos hρ_pos]; field_simp [hρ_pos.ne']
        have hid3' : (a4 / M2) * sqrtU T (a4 * M2) * ρ ^ 2 = sqrtU T (a4 * M2) := by
          rw [hρ_sq]; field_simp [hM2_pos.ne', ha4_pos.ne']
        have hstep' : (a4 / M2) * (|(e_top.northNorm e_B).dualCoeff3| * |w'| ^ 3) ≤ 12 * sqrtU T (a4 * M2) * |w'| * t ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA3_le (pow_nonneg (abs_nonneg w') 3)) (div_nonneg ha4_pos.le hM2_pos.le)
          have heq : (a4 / M2) * (12 * sqrtU T (a4 * M2) * |w'| ^ 3) =
              12 * ((a4 / M2) * sqrtU T (a4 * M2) * ρ ^ 2) * |w'| * t ^ 2 := by
            have h3 : |w'| ^ 3 = ρ ^ 2 * |w'| * t ^ 2 := by rw [← sq_abs t, show |w'| ^ 3 = (ρ * |t|) ^ 2 * |w'| by rw [← hm1]; ring]; ring
            rw [h3]; ring
          rw [heq, hid3'] at hm; exact hm
        have hs_am : sqrtU T (a4 * M2) ≤ 1 / 10000 := by
          have hsq := sqrtU_sq T (mul_nonneg ha4_pos.le hM2_pos.le)
          nlinarith only [hsq, ha4_sm, hM2_sm, ha4_pos, hM2_pos, sqrtU_nonneg T (a4 * M2)]
        have h12 : 12 * sqrtU T (a4 * M2) * |w'| ≤ 1 / 1000 := by
          nlinarith only [hs_am, hw'_sm, sqrtU_nonneg T (a4 * M2), abs_nonneg w']
        nlinarith only [hstep', h12, sq_nonneg t]
      have hfac : (ρ⁻¹ ^ 2 - 1) / 2 ≤ a4 / M2 := by rw [hρinv2]; nlinarith only [hρinv2_ge1, hρinv2]
      have hcomb : (a4 / M2) * ((1 + w' ^ 2) * eps') ≤ (1 / 100 : T.carrier) * (1 + t ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left hnum_le (div_nonneg ha4_pos.le hM2_pos.le)
        linarith only [hm, ht0, ht1, ht2, ht3, ht4, sq_nonneg t,
          show (a4 / M2) * (A0 + |(e_top.northNorm e_B).dualCoeff1| * |w'| + M2 * w' ^ 2 +
            |(e_top.northNorm e_B).dualCoeff3| * |w'| ^ 3 + a4 * w' ^ 4) =
            (a4 / M2) * A0 + (a4 / M2) * (|(e_top.northNorm e_B).dualCoeff1| * |w'|) +
            (a4 / M2) * (M2 * w' ^ 2) + (a4 / M2) * (|(e_top.northNorm e_B).dualCoeff3| * |w'| ^ 3) +
            (a4 / M2) * (a4 * w' ^ 4) by ring]
      have hnn_e : 0 ≤ (1 + w' ^ 2) * eps' := mul_nonneg (by positivity) heps_nn
      rw [mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_right hfac hnn_e) hcomb
    -- Now use `boost_fpush_stereo_eq` to show `n.2 / r` is bounded strictly below `1`, contradicting `hnorth.2`!
    have hfp := boost_fpush_stereo_eq (T := T) (ρ := ρ) (w := w') (eps' := eps') hρ_pos.ne'
    set S := ρ⁻¹ * (1 + w' ^ 2)
    have hS_pos : 0 < S := by positivity
    have hSn1 : S * n.1 = 2 * t := by
      have h1 := hfp.1; dsimp only [S, t, n]
      rw [hu'_stereo]
      have : 2 * ρ⁻¹ * w' = 2 * (w' / ρ) := by field_simp [hρ_pos.ne']
      linarith only [h1, this]
    have hSn2 : S * n.2 = 1 - t ^ 2 + ((ρ⁻¹ ^ 2 - 1) / 2) * (1 + w' ^ 2) * eps' := by
      have h2 := hfp.2
      have hteq : ρ⁻¹ ^ 2 * w' ^ 2 = t ^ 2 := by dsimp only [t]; field_simp [hρ_pos.ne']
      have he2 : 1 - eps' = k₀ := by dsimp only [eps']; ring
      dsimp only [S, n, α, β]; rw [hu'_stereo, ← he2, ← hteq]; exact h2
    -- Since `n.2 / r = 1 + o(1)`, we have `(S * r) - (S * n.2)` is `o(S * r)`!
    -- Meanwhile `(S * r)^2 = (S * n.1)^2 + (S * n.2)^2 ≥ (2 t)^2` AND `S * n.2 ≤ 1 - t^2 + (1/100)(1 + t^2) = 101/100 - (99/100) t^2`!
    -- Wait: `(S * r) - (S * n.2) = (S * r) * (1 - n.2 / r)`!
    -- Let `δ := 1 / (10 * (C + 1))`! From `hnorth.2`, `1 - n.2 / r < δ`, so `S * n.2 > (1 - δ) * (S * r)`!
    -- Case 1: if `t^2 ≥ 2`, then `S * n.2 ≤ 101/100 - (99/100) * 2 < 0`, while `(1 - δ) * S * r > 0`, IMMEDIATE contradiction!
    -- Case 2: if `t^2 < 2`, then `S * n.2 ≤ (101/100) - (99/100) t^2` and `S * r ≥ (S * n.1)^2 / ...`:
    -- Even better: for ALL `t` (`t^2 > 1 / C`), `S * n.1 = 2 t` gives `(S * n.1 / (S * r))^2 = (n.1 / r)^2`!
    -- From `hnorth.1`, `(n.1 / r)^2` is infinitesimal (`< 1 / (100 * (C + 1)^2)`), AND from `hnorth.2`, `n.2 / r > 9/10` (`n.2 > 0`)!
    -- Since `n.2 > 0`, `S * n.2 > 0` forces `t^2 ≤ 2`!
    -- Then `S * r ≤ |S * n.1| + |S * n.2| ≤ 4 + 2 = 6` (since `t^2 ≤ 2` → `|2 t| ≤ 4` and `0 < S * n.2 ≤ 2`!),
    -- so `(n.1 / r)^2 = (S * n.1)^2 / (S * r)^2 = 4 t^2 / (S * r)^2 ≥ 4 t^2 / 36 = t^2 / 9 > 1 / (9 * C)` —
    -- CONTRADICTING `IsInfinitesimal (n.1 / r)`!!
    have hn2_pos : 0 < n.2 / r := by
      have h := (isInfinitesimal_iff_lt.mp hnorth.2) (1 / 2) (by norm_num)
      rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_lt.mp h).1]
    have hSn2_pos : 0 < S * n.2 := by
      have h1 : 0 < n.2 := by nlinarith only [hn2_pos, hr_pos, div_mul_cancel₀ n.2 hr_pos.ne']
      exact mul_pos hS_pos h1
    have ht2_le2 : t ^ 2 ≤ 2 := by linarith only [hSn2, hε_small, hSn2_pos]
    have hSn2_le2 : S * n.2 ≤ 2 := by linarith only [hSn2, hε_small, ht2_le2, sq_nonneg t]
    have hSr_le6 : S * r ≤ 6 := by
      have hsq : (S * r) ^ 2 = (S * n.1) ^ 2 + (S * n.2) ^ 2 := by
        rw [mul_pow, hr_sq]; ring
      rw [hSn1] at hsq
      have h1 : (2 * t) ^ 2 + (S * n.2) ^ 2 ≤ 36 := by nlinarith only [ht2_le2, hSn2_pos, hSn2_le2]
      have hnn : 0 ≤ S * r := mul_nonneg hS_pos.le hr_pos.le
      nlinarith only [hsq, h1, hnn]
    have hn1_sq : (n.1 / r) ^ 2 = (2 * t) ^ 2 / (S * r) ^ 2 := by
      rw [← hSn1]; field_simp [hS_pos.ne', hr_pos.ne']
    have hn1_ge : (ofReal T (9 * C))⁻¹ < (n.1 / r) ^ 2 := by
      rw [hn1_sq, lt_div_iff₀ (sq_pos_of_pos (mul_pos hS_pos hr_pos))]
      have h9C : (ofReal T (9 * C))⁻¹ = (1 / 9 : T.carrier) * (ofReal T C)⁻¹ := by
        rw [map_mul, map_ofNat, mul_inv]; ring
      rw [h9C]
      have hSr2 : (S * r) ^ 2 ≤ 36 := by nlinarith only [hSr_le6, mul_pos hS_pos hr_pos]
      have hC_pos : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
      have hinv_pos : 0 < (ofReal T C)⁻¹ := inv_pos.mpr hC_pos
      nlinarith only [ht2_gt, hSr2, hinv_pos]
    have hinf_n1 := (isInfinitesimal_iff_lt.mp hnorth.1) (1 / (4 * max C 1)) (by positivity)
    have hsq_inf := pow_le_pow_left₀ (abs_nonneg (n.1 / r)) hinf_n1.le 2
    rw [sq_abs] at hsq_inf
    have hR : (1 / (4 * max C 1)) ^ 2 ≤ (9 * C)⁻¹ := by
      have hm1 : C ≤ max C 1 := le_max_left _ _; have hm2 : 1 ≤ max C 1 := le_max_right _ _
      rw [div_pow, one_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hm1, hm2, hC]
    have hT := (ofReal_le_iff T).mpr hR; rw [map_pow, map_inv₀] at hT
    linarith only [hn1_ge, hsq_inf, hT]
  -- Transfer `IsLittleO (a4 * w'^2) M2` to `w` via `|w| ≤ 2 |w'|`!
  rw [isLittleO_pos_iff (mul_nonneg ha4_pos.le (sq_nonneg w)) hM2_pos]
  intro C hC
  have h1 := (isLittleO_pos_iff (mul_nonneg ha4_pos.le (sq_nonneg w')) hM2_pos).mp hw'_o (4 * C) (by positivity)
  rw [map_mul, map_ofNat] at h1
  have hw2 : w ^ 2 ≤ 4 * w' ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg w) (show |w| ≤ 2 * |w'| by linarith only [hw'_lo]) 2
    rw [mul_pow, sq_abs, sq_abs] at h; linarith only [h]
  have hC_nn : 0 ≤ ofReal T C := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hC.le
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw2 ha4_pos.le) hC_nn
  linarith only [hm, h1]

end EllipseOrders
