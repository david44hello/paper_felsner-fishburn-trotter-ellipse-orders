module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.Case1Refutation
public import EllipseOrders.Proofs.QuadSandwich

@[expose] public section

noncomputable section

/-!
# Track A ↔ Track B Interface Adapter (`TrackBAdapter.lean`)

Provides exact zero-friction bridges between Track A's locked signatures
(`QuadSandwich.IsMinimalTwoSliceConfig` / `TwoSliceWall.thm_4_2_wall1`, and the finite-grid
single-axis refutation `SingleAxisReduction.thm_single_axis_refutation`) and Track B's
`Case1Refutation.cor_5_12_case_ii_refutation_of`:

- `isMinimalTwoSliceConfig_of_hyp` / `isMinimalTwoSliceHyp_of_config`: exact equivalence
  `IsMinimalTwoSliceHyp T M E ↔ IsMinimalTwoSliceConfig T M E`;
- `singleAxis_hier_refutation_of_fin`: restricts an `r = 1` hierarchical order
  `IsHierarchicalOrder ultraReal 1 E'` on `ℕ⁴` to `[M_1ax]^4` and applies Track A's
  finite-grid single-axis refutation;
- `cor_5_12_case_ii_refutation_of_trackA`: takes Track A's `hWall1_cfg` and
  `hSingleAxis_fin` directly and produces `∃ M_exp : ℕ, 2 ≤ M_exp ∧ ¬ HasExpAreaGridEmbedding M_exp`.
-/

namespace EllipseOrders.Proofs

open UltraTree ShapeEllipseU

/-- Exact forward bridge `IsMinimalTwoSliceHyp → QuadSandwich.IsMinimalTwoSliceConfig`. -/
lemma isMinimalTwoSliceConfig_of_hyp {T : UltraTree} {M : ℕ}
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    (h : IsMinimalTwoSliceHyp T M E) :
    IsMinimalTwoSliceConfig T M E where
  hM := h.hM
  order_emb := h.order_emb
  top_B_unit := h.top_B_unit
  topA_C4_pos := h.topA_C4_pos
  has_sliceB_scale := h.has_sliceB_scale
  has_topA_nearDisk := h.has_topA_nearDisk
  centroid_inf := h.centroid_inf
  shifted_coeffs_inf := h.shifted_coeffs_inf

/-- Exact backward bridge `QuadSandwich.IsMinimalTwoSliceConfig → IsMinimalTwoSliceHyp`. -/
lemma isMinimalTwoSliceHyp_of_config {T : UltraTree} {M : ℕ}
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    (h : IsMinimalTwoSliceConfig T M E) :
    IsMinimalTwoSliceHyp T M E where
  hM := h.hM
  order_emb := h.order_emb
  top_B_unit := h.top_B_unit
  topA_C4_pos := h.topA_C4_pos
  has_sliceB_scale := h.has_sliceB_scale
  has_topA_nearDisk := h.has_topA_nearDisk
  centroid_inf := h.centroid_inf
  shifted_coeffs_inf := h.shifted_coeffs_inf

/-- Exact iff bridge `IsMinimalTwoSliceHyp ↔ QuadSandwich.IsMinimalTwoSliceConfig`. -/
lemma isMinimalTwoSliceHyp_iff_config {T : UltraTree} {M : ℕ}
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T} :
    IsMinimalTwoSliceHyp T M E ↔ IsMinimalTwoSliceConfig T M E :=
  ⟨isMinimalTwoSliceConfig_of_hyp, isMinimalTwoSliceHyp_of_config⟩

/-- Restricting an `r = 1` hierarchical order on `ℕ⁴` over `ultraReal` to `[M_1ax]^4` yields
Track A's finite-grid single-axis refutation hypothesis. -/
theorem singleAxis_hier_refutation_of_fin
    (hSingleAxis_fin : ∃ M_1ax : ℕ, 2 ≤ M_1ax ∧
      ∀ (T : UltraTree) (E : (Fin 4 → Fin M_1ax) → ShapeEllipseU T),
        (∀ x y, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet) →
        (∀ x y, x 3 < y 3 → IsLittleO (E x).area (E y).area) →
        (∀ x y, x 3 = y 3 → x ≤ y → IsInfinitesimal ((E y).area / (E x).area - 1)) →
        False)
    (E' : (Fin 4 → ℕ) → ShapeEllipseU ultraReal)
    (hH : IsHierarchicalOrder ultraReal 1 E') :
    False := by
  obtain ⟨M_1ax, _, hRef⟩ := hSingleAxis_fin
  let E_fin : (Fin 4 → Fin M_1ax) → ShapeEllipseU ultraReal :=
    fun x => E' (fun i => (x i).1)
  refine hRef ultraReal E_fin ?_ ?_ ?_
  · intro x y
    dsimp only [E_fin]
    rw [← hH.ord]
    exact ⟨fun hxy i => Fin.le_def.1 (hxy i), fun hxy i => Fin.le_def.2 (hxy i)⟩
  · intro x y hlt
    exact hH.expDom 3 (by decide) (fun i => (x i).1) (fun i => (y i).1)
      (fun k hk => by omega) (Fin.lt_def.1 hlt)
  · intro x y h3 _
    exact hH.pinched (fun i => (x i).1) (fun i => (y i).1) fun k hk => by
      have hk3 : k = 3 := by omega
      subst hk3
      exact congrArg Fin.val h3

/-- **Complete Case-II Refutation (`cor:frontB` -> `C22`) from Track A's Locked Signatures:**
Directly accepts Track A's `thm_4_2_wall1` (`IsMinimalTwoSliceConfig`) and
`thm_single_axis_refutation` (finite `[M_1ax]^4` single-axis refutation) and produces
`∃ M_exp : ℕ, 2 ≤ M_exp ∧ ¬ HasExpAreaGridEmbedding M_exp` ready for `Paper/Statements.lean`. -/
theorem cor_5_12_case_ii_refutation_of_trackA
    (hWall1_cfg : ∃ M_2s : ℕ, 2 ≤ M_2s ∧
      ∀ (T : UltraTree) (E : (Fin 3 → Fin M_2s) → Bool → ShapeEllipseU T),
        IsMinimalTwoSliceConfig T M_2s E → False)
    (hSingleAxis_fin : ∃ M_1ax : ℕ, 2 ≤ M_1ax ∧
      ∀ (T : UltraTree) (E : (Fin 4 → Fin M_1ax) → ShapeEllipseU T),
        (∀ x y, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet) →
        (∀ x y, x 3 < y 3 → IsLittleO (E x).area (E y).area) →
        (∀ x y, x 3 = y 3 → x ≤ y → IsInfinitesimal ((E y).area / (E x).area - 1)) →
        False) :
    ∃ M_exp : ℕ, 2 ≤ M_exp ∧ ¬ HasExpAreaGridEmbedding M_exp := by
  refine cor_5_12_case_ii_refutation_of (singleAxis_hier_refutation_of_fin hSingleAxis_fin) ?_
  obtain ⟨M_2s, hM2s, hW⟩ := hWall1_cfg
  exact ⟨M_2s, hM2s, fun T' E' hHyp => hW T' E' (isMinimalTwoSliceConfig_of_hyp hHyp)⟩

end EllipseOrders.Proofs
