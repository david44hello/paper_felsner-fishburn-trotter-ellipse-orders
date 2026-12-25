module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.SingleAxisCurv
public import EllipseOrders.Proofs.ProductRamsey

@[expose] public section

noncomputable section

/-!
# Theorem 3.7 (`thm:nonosc`) & 1D Ramsey `R(3, 4) ≤ 10`

Formalizes:
1. `ramsey_3_4_10`: 1D Ramsey theorem `R(3, 4) ≤ 10` on `Fin 10`;
2. `IsInnerOsc` & `aMax_aMin_eq_of_affineMap_unitDisk`: affine-invariant osculation predicate;
3. `wedge_five_witness_two_arcs`: two-arc generalization of `wedge_five_witness_contradiction`
   (supporting two-basin inner arcs `I_lo ⊆ I_hi`);
4. `thm_3_7_nonosc`: complete refutation of non-osculating triples `{-1, 0, +1}` on `[N]³`
   via Cases (A1) singleton shadow (`lem_3_5_two_basin`) and (A2) chord shadow
   (`lem_3_6_chord_basin` + 8-color `product_ramsey_box_proved`), both closed by
   `lem_3_3_outer_curv` + `wedge_five_witness_two_arcs`!
-/

namespace EllipseOrders

open Filter UltraTree ShapeEllipseU

/-! ### Part 1: 1D Ramsey `R(3, 4) ≤ 10` -/

/-- Exact 1D Ramsey `R(3, 3) = 6` on any 6-element finset `S` of `Fin 10`. -/
private lemma ramsey_3_3_finset (col : Fin 10 → Fin 10 → Bool) (S : Finset (Fin 10)) (hS : 6 ≤ S.card) :
    (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < b ∧ b < c ∧ col a b = false ∧ col a c = false ∧ col b c = false) ∨
    (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < b ∧ b < c ∧ col a b = true ∧ col a c = true ∧ col b c = true) := by
  classical
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  set x := S.min' hne
  have hxS : x ∈ S := Finset.min'_mem S hne
  have hx_lt : ∀ y ∈ S.erase x, x < y := fun y hy =>
    lt_of_le_of_ne (Finset.min'_le S y (Finset.mem_of_mem_erase hy)) (Ne.symm (Finset.ne_of_mem_erase hy))
  set S0 := (S.erase x).filter (fun y => col x y = false)
  set S1 := (S.erase x).filter (fun y => col x y = true)
  have hdisj : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun y _ h0 h1 => by rw [h0] at h1; exact Bool.false_ne_true h1
  have hunion : S0 ∪ S1 = S.erase x := by
    ext y; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]; cases col x y <;> simp
  have hcard : S0.card + S1.card = (S.erase x).card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have herase : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hxS
  have h3 : 3 ≤ S0.card ∨ 3 ≤ S1.card := by omega
  rcases h3 with h0 | h1
  · obtain ⟨T, hTS0, hTcard⟩ := Finset.exists_subset_card_eq h0
    let L := T.sort (· ≤ ·)
    have hLlen : L.length = 3 := by rw [Finset.length_sort, hTcard]
    have hLsort : L.Pairwise (· < ·) := by
      have h1' := T.pairwise_sort (· ≤ ·)
      have hnd := T.sort_nodup (· ≤ ·)
      exact (h1'.and hnd).imp fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
    set a := L[0]'(by omega); set b := L[1]'(by omega); set c := L[2]'(by omega)
    have hab : a < b := List.pairwise_iff_getElem.mp hLsort 0 1 (by omega) (by omega) (by omega)
    have hbc : b < c := List.pairwise_iff_getElem.mp hLsort 1 2 (by omega) (by omega) (by omega)
    have hmem : ∀ i (hi : i < L.length), L[i]'hi ∈ S0 := fun i hi =>
      hTS0 ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
    have ha0 := hmem 0 (by omega); have hb0 := hmem 1 (by omega); have hc0 := hmem 2 (by omega)
    have haS := Finset.mem_of_mem_erase (Finset.mem_filter.mp ha0).1
    have hbS := Finset.mem_of_mem_erase (Finset.mem_filter.mp hb0).1
    have hcS := Finset.mem_of_mem_erase (Finset.mem_filter.mp hc0).1
    have hxa := hx_lt a (Finset.mem_filter.mp ha0).1
    have hxb := hx_lt b (Finset.mem_filter.mp hb0).1
    have hxc := hx_lt c (Finset.mem_filter.mp hc0).1
    cases h1 : col a b
    · exact Or.inl ⟨x, hxS, a, haS, b, hbS, hxa, hab, (Finset.mem_filter.mp ha0).2, (Finset.mem_filter.mp hb0).2, h1⟩
    · cases h2 : col a c
      · exact Or.inl ⟨x, hxS, a, haS, c, hcS, hxa, lt_trans hab hbc, (Finset.mem_filter.mp ha0).2, (Finset.mem_filter.mp hc0).2, h2⟩
      · cases h3 : col b c
        · exact Or.inl ⟨x, hxS, b, hbS, c, hcS, hxb, hbc, (Finset.mem_filter.mp hb0).2, (Finset.mem_filter.mp hc0).2, h3⟩
        · exact Or.inr ⟨a, haS, b, hbS, c, hcS, hab, hbc, h1, h2, h3⟩
  · obtain ⟨T, hTS1, hTcard⟩ := Finset.exists_subset_card_eq h1
    let L := T.sort (· ≤ ·)
    have hLlen : L.length = 3 := by rw [Finset.length_sort, hTcard]
    have hLsort : L.Pairwise (· < ·) := by
      have h1' := T.pairwise_sort (· ≤ ·)
      have hnd := T.sort_nodup (· ≤ ·)
      exact (h1'.and hnd).imp fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
    set a := L[0]'(by omega); set b := L[1]'(by omega); set c := L[2]'(by omega)
    have hab : a < b := List.pairwise_iff_getElem.mp hLsort 0 1 (by omega) (by omega) (by omega)
    have hbc : b < c := List.pairwise_iff_getElem.mp hLsort 1 2 (by omega) (by omega) (by omega)
    have hmem : ∀ i (hi : i < L.length), L[i]'hi ∈ S1 := fun i hi =>
      hTS1 ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
    have ha1 := hmem 0 (by omega); have hb1 := hmem 1 (by omega); have hc1 := hmem 2 (by omega)
    have haS := Finset.mem_of_mem_erase (Finset.mem_filter.mp ha1).1
    have hbS := Finset.mem_of_mem_erase (Finset.mem_filter.mp hb1).1
    have hcS := Finset.mem_of_mem_erase (Finset.mem_filter.mp hc1).1
    have hxa := hx_lt a (Finset.mem_filter.mp ha1).1
    have hxb := hx_lt b (Finset.mem_filter.mp hb1).1
    have hxc := hx_lt c (Finset.mem_filter.mp hc1).1
    cases h1 : col a b
    · cases h2 : col a c
      · cases h3 : col b c
        · exact Or.inl ⟨a, haS, b, hbS, c, hcS, hab, hbc, h1, h2, h3⟩
        · exact Or.inr ⟨x, hxS, b, hbS, c, hcS, hxb, hbc, (Finset.mem_filter.mp hb1).2, (Finset.mem_filter.mp hc1).2, h3⟩
      · exact Or.inr ⟨x, hxS, a, haS, c, hcS, hxa, lt_trans hab hbc, (Finset.mem_filter.mp ha1).2, (Finset.mem_filter.mp hc1).2, h2⟩
    · exact Or.inr ⟨x, hxS, a, haS, b, hbS, hxa, hab, (Finset.mem_filter.mp ha1).2, (Finset.mem_filter.mp hb1).2, h1⟩

/-- 1D Ramsey `R(3, 4) ≤ 10` on `Fin 10`: every 2-coloring of ordered pairs has EITHER
a color-`false` triple `a < b < c` OR a color-`true` 4-clique `a < b < c < d`! -/
theorem ramsey_3_4_10 (col : Fin 10 → Fin 10 → Bool) :
    (∃ a b c : Fin 10, a < b ∧ b < c ∧ col a b = false ∧ col a c = false ∧ col b c = false) ∨
    (∃ a b c d : Fin 10, a < b ∧ b < c ∧ c < d ∧
      col a b = true ∧ col a c = true ∧ col a d = true ∧
      col b c = true ∧ col b d = true ∧ col c d = true) := by
  classical
  set S : Finset (Fin 10) := Finset.univ.erase 0
  have hScard : S.card = 9 := by simp [S]
  have h0_lt : ∀ y ∈ S, (0 : Fin 10) < y := fun y hy =>
    lt_of_le_of_ne (Fin.zero_le y) (Ne.symm (Finset.ne_of_mem_erase hy))
  set S0 := S.filter (fun y => col 0 y = false)
  set S1 := S.filter (fun y => col 0 y = true)
  have hdisj : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun y _ h0 h1 => by rw [h0] at h1; exact Bool.false_ne_true h1
  have hunion : S0 ∪ S1 = S := by ext y; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]; cases col 0 y <;> simp
  have hcard : S0.card + S1.card = 9 := by rw [← Finset.card_union_of_disjoint hdisj, hunion, hScard]
  have hsplit : 4 ≤ S0.card ∨ 6 ≤ S1.card := by omega
  rcases hsplit with h0 | h1
  · -- `≥ 4` false-neighbors of `0`: either some pair inside is `false` (triangle with `0`), or all 6 pairs are `true` (4-clique!)
    obtain ⟨T, hTS0, hTcard⟩ := Finset.exists_subset_card_eq h0
    let L := T.sort (· ≤ ·)
    have hLlen : L.length = 4 := by rw [Finset.length_sort, hTcard]
    have hLsort : L.Pairwise (· < ·) := by
      have h1' := T.pairwise_sort (· ≤ ·); have hnd := T.sort_nodup (· ≤ ·)
      exact (h1'.and hnd).imp fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
    set a := L[0]'(by omega); set b := L[1]'(by omega); set c := L[2]'(by omega); set d := L[3]'(by omega)
    have hab : a < b := List.pairwise_iff_getElem.mp hLsort 0 1 (by omega) (by omega) (by omega)
    have hbc : b < c := List.pairwise_iff_getElem.mp hLsort 1 2 (by omega) (by omega) (by omega)
    have hcd : c < d := List.pairwise_iff_getElem.mp hLsort 2 3 (by omega) (by omega) (by omega)
    have hmem : ∀ i (hi : i < L.length), L[i]'hi ∈ S0 := fun i hi =>
      hTS0 ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
    have ha0 := Finset.mem_filter.mp (hmem 0 (by omega))
    have hb0 := Finset.mem_filter.mp (hmem 1 (by omega))
    have hc0 := Finset.mem_filter.mp (hmem 2 (by omega))
    have hd0 := Finset.mem_filter.mp (hmem 3 (by omega))
    cases h_ab : col a b
    · exact Or.inl ⟨0, a, b, h0_lt a ha0.1, hab, ha0.2, hb0.2, h_ab⟩
    · cases h_ac : col a c
      · exact Or.inl ⟨0, a, c, h0_lt a ha0.1, lt_trans hab hbc, ha0.2, hc0.2, h_ac⟩
      · cases h_ad : col a d
        · exact Or.inl ⟨0, a, d, h0_lt a ha0.1, lt_trans hab (lt_trans hbc hcd), ha0.2, hd0.2, h_ad⟩
        · cases h_bc : col b c
          · exact Or.inl ⟨0, b, c, h0_lt b hb0.1, hbc, hb0.2, hc0.2, h_bc⟩
          · cases h_bd : col b d
            · exact Or.inl ⟨0, b, d, h0_lt b hb0.1, lt_trans hbc hcd, hb0.2, hd0.2, h_bd⟩
            · cases h_cd : col c d
              · exact Or.inl ⟨0, c, d, h0_lt c hc0.1, hcd, hc0.2, hd0.2, h_cd⟩
              · exact Or.inr ⟨a, b, c, d, hab, hbc, hcd, h_ab, h_ac, h_ad, h_bc, h_bd, h_cd⟩
  · -- `≥ 6` true-neighbors of `0`: apply `ramsey_3_3_finset`!
    rcases ramsey_3_3_finset col S1 h1 with
      ⟨a, _, b, _, c, _, hab, hbc, h1', h2', h3'⟩ |
      ⟨a, ha, b, hb, c, hc, hab, hbc, h1', h2', h3'⟩
    · exact Or.inl ⟨a, b, c, hab, hbc, h1', h2', h3'⟩
    · have ha1 := Finset.mem_filter.mp ha; have hb1 := Finset.mem_filter.mp hb; have hc1 := Finset.mem_filter.mp hc
      exact Or.inr ⟨0, a, b, c, h0_lt a ha1.1, hab, hbc, ha1.2, hb1.2, hc1.2, h1', h2', h3'⟩

/-! ### Part 2: Affine-Invariant Osculation Predicate `IsInnerOsc` -/

/-- Affine-invariant inner osculation predicate for `e₁ ⊆ e₂`:
in the `e₂ ↦ unitDisk T` normalization (`e' := e₂.northNorm e₁`), `e'.aMax ∈ m_K` and `e'.aMax² / e'.aMin = 1 + o(1)`. -/
def IsInnerOsc {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) : Prop :=
  let e' := e₂.northNorm e₁
  IsInfinitesimal e'.aMax ∧ IsInfinitesimal (e'.aMax ^ 2 / e'.aMin - 1)

/-- `e.northNorm e = unitDisk T` as `ShapeEllipseU T` equality. -/
lemma northNorm_self_eq_unitDisk {T : UltraTree} (e : ShapeEllipseU T) :
    e.northNorm e = unitDisk T := by
  have hs22 : 0 < e.s22 := e.s22_pos
  have hdet2 : 0 < e.det := e.det_pos
  have hsq1 : sqrtU T (e.s22 / e.det) ^ 2 = e.s22 / e.det := sqrtU_sq T (div_nonneg hs22.le hdet2.le)
  have hsq2 : sqrtU T (e.s22 * e.det) ^ 2 = e.s22 * e.det := sqrtU_sq T (mul_nonneg hs22.le hdet2.le)
  have hsq3 : sqrtU T e.s22 ^ 2 = e.s22 := sqrtU_sq T hs22.le
  have hp1 : 0 < sqrtU T (e.s22 / e.det) := sqrtU_pos T (div_pos hs22 hdet2)
  have hp2 : 0 < sqrtU T (e.s22 * e.det) := sqrtU_pos T (mul_pos hs22 hdet2)
  have hp3 : 0 < sqrtU T e.s22 := sqrtU_pos T hs22
  have hmul23 : sqrtU T (e.s22 * e.det) * sqrtU T e.s22 = e.s22 * sqrtU T e.det := by
    have hsq : (sqrtU T (e.s22 * e.det) * sqrtU T e.s22) ^ 2 = (e.s22 * sqrtU T e.det) ^ 2 := by
      rw [mul_pow, mul_pow, hsq2, hsq3, sqrtU_sq T hdet2.le]; ring
    nlinarith only [hsq, hs22, mul_nonneg hp2.le hp3.le, mul_nonneg hs22.le (sqrtU_nonneg T e.det)]
  apply ShapeEllipseU.ext
  · dsimp only [northNorm, affineMap, unitDisk]; ring
  · dsimp only [northNorm, affineMap, unitDisk]; ring
  · dsimp only [northNorm, affineMap, unitDisk]
    have hd : e.s11 * e.s22 - e.s12 ^ 2 = e.det := rfl
    rw [hsq1, div_pow, neg_sq, hsq2]
    have h1' : sqrtU T (e.s22 / e.det) / sqrtU T (e.s22 * e.det) = 1 / e.det := by
      rw [div_eq_div_iff hp2.ne' hdet2.ne', one_mul]
      have hsq_l : (sqrtU T (e.s22 / e.det) * e.det) ^ 2 = e.s22 * e.det := by
        rw [mul_pow, hsq1]; field_simp [hdet2.ne']
      nlinarith only [hsq_l, hsq2, mul_nonneg hp1.le hdet2.le, hp2]
    have hsimp : 2 * e.s12 * sqrtU T (e.s22 / e.det) * (-e.s12 / sqrtU T (e.s22 * e.det)) =
        -2 * e.s12 ^ 2 / e.det := by
      rw [eq_div_iff hdet2.ne']
      have h2' : 2 * e.s12 * sqrtU T (e.s22 / e.det) * (-e.s12 / sqrtU T (e.s22 * e.det)) * e.det =
          -2 * e.s12 ^ 2 * (sqrtU T (e.s22 / e.det) / sqrtU T (e.s22 * e.det)) * e.det := by ring
      rw [h2', h1']; field_simp [hdet2.ne']
    rw [hsimp]; field_simp [hs22.ne', hdet2.ne']; linear_combination hd
  · dsimp only [northNorm, affineMap, unitDisk]
    simp only [mul_zero, zero_mul, add_zero, zero_add]
    have h1' : sqrtU T (e.s22 / e.det) / sqrtU T e.s22 = 1 / sqrtU T e.det := by
      rw [div_eq_div_iff hp3.ne' (sqrtU_pos T hdet2).ne', one_mul]
      have hsq : (sqrtU T (e.s22 / e.det) * sqrtU T e.det) ^ 2 = e.s22 := by
        rw [mul_pow, hsq1, sqrtU_sq T hdet2.le]; field_simp [hdet2.ne']
      nlinarith only [hsq, hsq3, mul_nonneg hp1.le (sqrtU_nonneg T e.det), hp3]
    have h2' : e.s22 / (sqrtU T (e.s22 * e.det) * sqrtU T e.s22) = 1 / sqrtU T e.det := by
      rw [hmul23]; field_simp [hs22.ne', (sqrtU_pos T hdet2).ne']
    have halg : e.s12 * (sqrtU T (e.s22 / e.det) * (1 / sqrtU T e.s22)) +
        e.s22 * (-e.s12 / sqrtU T (e.s22 * e.det)) * (1 / sqrtU T e.s22) =
        e.s12 * (sqrtU T (e.s22 / e.det) / sqrtU T e.s22 -
          e.s22 / (sqrtU T (e.s22 * e.det) * sqrtU T e.s22)) := by ring
    rw [halg, h1', h2', sub_self, mul_zero]
  · dsimp only [northNorm, affineMap, unitDisk]
    simp only [mul_zero, zero_mul, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0)]
    rw [div_pow, one_pow, hsq3]; field_simp [hs22.ne']

/-- Affine invariance of `(aMax, aMin)` under any normalization `e₂ ↦ unitDisk T`:
if `e₂.affineMap m11 m12 m21 m22 tx ty hdet = unitDisk T`, then `e₁.affineMap ...` has the EXACT SAME
`trace = s11 + s22`, `det`, `aMax`, and `aMin` as `e₂.northNorm e₁`! -/
lemma aMax_aMin_eq_of_affineMap_unitDisk {T : UltraTree} (e₁ e₂ : ShapeEllipseU T)
    (m11 m12 m21 m22 tx ty : T.carrier) (hdet : m11 * m22 - m12 * m21 ≠ 0)
    (hunit : e₂.affineMap m11 m12 m21 m22 tx ty hdet = unitDisk T) :
    let f := e₁.affineMap m11 m12 m21 m22 tx ty hdet
    let g := e₂.northNorm e₁
    f.s11 + f.s22 = g.s11 + g.s22 ∧ f.det = g.det ∧ f.aMax = g.aMax ∧ f.aMin = g.aMin := by
  -- From `hunit`, `M Σ₂ Mᵀ = I`, so `Mᵀ M = Σ₂⁻¹`!
  -- Specifically: `m11² + m21² = e₂.s22 / e₂.det`, `m11 m12 + m21 m22 = -e₂.s12 / e₂.det`,
  -- `m12² + m22² = e₂.s11 / e₂.det`, and `(m11 m22 - m12 m21)² = 1 / e₂.det`!
  -- Therefore `tr(M Σ₁ Mᵀ) = tr(Σ₁ (Mᵀ M)) = (e₁.s11 e₂.s22 - 2 e₁.s12 e₂.s12 + e₁.s22 e₂.s11) / e₂.det`
  -- and `det(M Σ₁ Mᵀ) = e₁.det / e₂.det` — BOTH depend ONLY on `(e₁, e₂)` and NOT on `M`!
  have htr_det : ∀ (a11 a12 a21 a22 bx by_ : T.carrier) (hd : a11 * a22 - a12 * a21 ≠ 0),
      e₂.affineMap a11 a12 a21 a22 bx by_ hd = unitDisk T →
      (e₁.affineMap a11 a12 a21 a22 bx by_ hd).s11 + (e₁.affineMap a11 a12 a21 a22 bx by_ hd).s22 =
        (e₁.s11 * e₂.s22 - 2 * e₁.s12 * e₂.s12 + e₁.s22 * e₂.s11) / e₂.det ∧
      (e₁.affineMap a11 a12 a21 a22 bx by_ hd).det = e₁.det / e₂.det := by
    intro a11 a12 a21 a22 bx by_ hd hu
    have hs11 : e₂.s11 * a11 ^ 2 + 2 * e₂.s12 * a11 * a12 + e₂.s22 * a12 ^ 2 = 1 :=
      congrArg ShapeEllipseU.s11 hu
    have hs12 : e₂.s11 * a11 * a21 + e₂.s12 * (a11 * a22 + a12 * a21) + e₂.s22 * a12 * a22 = 0 :=
      congrArg ShapeEllipseU.s12 hu
    have hs22 : e₂.s11 * a21 ^ 2 + 2 * e₂.s12 * a21 * a22 + e₂.s22 * a22 ^ 2 = 1 :=
      congrArg ShapeEllipseU.s22 hu
    have hdet_u : (a11 * a22 - a12 * a21) ^ 2 * e₂.det = 1 := by
      have := congrArg ShapeEllipseU.det hu
      rw [affineMap_det] at this; simpa [unitDisk, ShapeEllipseU.det] using this
    set D := a11 * a22 - a12 * a21
    have hD2 : D ^ 2 * e₂.det = 1 := hdet_u
    -- Solve `Mᵀ M = Σ₂⁻¹`:
    -- Note `a11² + a21² = e₂.s22 * D²`, `a11 a12 + a21 a22 = -e₂.s12 * D²`, `a12² + a22² = e₂.s11 * D²`!
    have hM1 : a11 ^ 2 + a21 ^ 2 = e₂.s22 * D ^ 2 := by
      -- Multiply by `e₂.det`? Check algebraic identity:
      -- `(a11² + a21²) = a22² (e₂.s11 a11² + 2 e₂.s12 a11 a12 + e₂.s22 a12²) - 2 a12 a22 (...) + a12² (...)`!
      have hid : a22 ^ 2 * (e₂.s11 * a11 ^ 2 + 2 * e₂.s12 * a11 * a12 + e₂.s22 * a12 ^ 2) -
          2 * a12 * a22 * (e₂.s11 * a11 * a21 + e₂.s12 * (a11 * a22 + a12 * a21) + e₂.s22 * a12 * a22) +
          a12 ^ 2 * (e₂.s11 * a21 ^ 2 + 2 * e₂.s12 * a21 * a22 + e₂.s22 * a22 ^ 2) =
          e₂.s11 * D ^ 2 := by dsimp only [D]; ring
      -- Symmetric for `s22`:
      have hid2 : a21 ^ 2 * (e₂.s11 * a11 ^ 2 + 2 * e₂.s12 * a11 * a12 + e₂.s22 * a12 ^ 2) -
          2 * a11 * a21 * (e₂.s11 * a11 * a21 + e₂.s12 * (a11 * a22 + a12 * a21) + e₂.s22 * a12 * a22) +
          a11 ^ 2 * (e₂.s11 * a21 ^ 2 + 2 * e₂.s12 * a21 * a22 + e₂.s22 * a22 ^ 2) =
          e₂.s22 * D ^ 2 := by dsimp only [D]; ring
      rw [hs11, hs12, hs22] at hid2; linarith
    have hM3 : a12 ^ 2 + a22 ^ 2 = e₂.s11 * D ^ 2 := by
      have hid : a22 ^ 2 * (e₂.s11 * a11 ^ 2 + 2 * e₂.s12 * a11 * a12 + e₂.s22 * a12 ^ 2) -
          2 * a12 * a22 * (e₂.s11 * a11 * a21 + e₂.s12 * (a11 * a22 + a12 * a21) + e₂.s22 * a12 * a22) +
          a12 ^ 2 * (e₂.s11 * a21 ^ 2 + 2 * e₂.s12 * a21 * a22 + e₂.s22 * a22 ^ 2) =
          e₂.s11 * D ^ 2 := by dsimp only [D]; ring
      rw [hs11, hs12, hs22] at hid; linarith
    have hM2 : a11 * a12 + a21 * a22 = -e₂.s12 * D ^ 2 := by
      have hid : -a21 * a22 * (e₂.s11 * a11 ^ 2 + 2 * e₂.s12 * a11 * a12 + e₂.s22 * a12 ^ 2) +
          (a11 * a22 + a12 * a21) * (e₂.s11 * a11 * a21 + e₂.s12 * (a11 * a22 + a12 * a21) + e₂.s22 * a12 * a22) -
          a11 * a12 * (e₂.s11 * a21 ^ 2 + 2 * e₂.s12 * a21 * a22 + e₂.s22 * a22 ^ 2) =
          e₂.s12 * D ^ 2 := by dsimp only [D]; ring
      rw [hs11, hs12, hs22] at hid; linarith
    have hD2_eq : D ^ 2 = 1 / e₂.det := by rw [eq_div_iff e₂.det_pos.ne']; exact hD2
    constructor
    · dsimp only [affineMap]
      have htr : (e₁.s11 * a11 ^ 2 + 2 * e₁.s12 * a11 * a12 + e₁.s22 * a12 ^ 2) +
          (e₁.s11 * a21 ^ 2 + 2 * e₁.s12 * a21 * a22 + e₁.s22 * a22 ^ 2) =
          e₁.s11 * (a11 ^ 2 + a21 ^ 2) + 2 * e₁.s12 * (a11 * a12 + a21 * a22) + e₁.s22 * (a12 ^ 2 + a22 ^ 2) := by ring
      rw [htr, hM1, hM2, hM3, hD2_eq]; ring
    · rw [affineMap_det]; change D ^ 2 * e₁.det = _; rw [hD2_eq]; ring
  have hgn : e₂.northNorm e₂ = unitDisk T := northNorm_self_eq_unitDisk e₂
  have hdet_nn : sqrtU T (e₂.s22 / e₂.det) * (1 / sqrtU T e₂.s22) - -e₂.s12 / sqrtU T (e₂.s22 * e₂.det) * 0 ≠ 0 := by
    simp only [mul_zero, sub_zero]
    exact mul_ne_zero (sqrtU_pos T (div_pos e₂.s22_pos e₂.det_pos)).ne' (one_div_ne_zero (sqrtU_pos T e₂.s22_pos).ne')
  obtain ⟨hf_tr, hf_det⟩ := htr_det m11 m12 m21 m22 tx ty hdet hunit
  obtain ⟨hg_tr, hg_det⟩ := htr_det (sqrtU T (e₂.s22 / e₂.det)) (-e₂.s12 / sqrtU T (e₂.s22 * e₂.det)) 0
    (1 / sqrtU T e₂.s22) (-(sqrtU T (e₂.s22 / e₂.det) * e₂.cx + -e₂.s12 / sqrtU T (e₂.s22 * e₂.det) * e₂.cy))
    (-(1 / sqrtU T e₂.s22 * e₂.cy)) hdet_nn hgn
  set f := e₁.affineMap m11 m12 m21 m22 tx ty hdet
  set g := e₂.northNorm e₁
  have htr : f.s11 + f.s22 = g.s11 + g.s22 := hf_tr.trans hg_tr.symm
  have hdt : f.det = g.det := hf_det.trans hg_det.symm
  have hdisc : (f.s11 - f.s22) ^ 2 + 4 * f.s12 ^ 2 = (g.s11 - g.s22) ^ 2 + 4 * g.s12 ^ 2 := by
    have h1 : (f.s11 - f.s22) ^ 2 + 4 * f.s12 ^ 2 = (f.s11 + f.s22) ^ 2 - 4 * f.det := by dsimp only [ShapeEllipseU.det]; ring
    have h2 : (g.s11 - g.s22) ^ 2 + 4 * g.s12 ^ 2 = (g.s11 + g.s22) ^ 2 - 4 * g.det := by dsimp only [ShapeEllipseU.det]; ring
    rw [h1, h2, htr, hdt]
  refine ⟨htr, hdt, ?_, ?_⟩
  · dsimp only [ShapeEllipseU.aMax, ShapeEllipseU.trace]; rw [htr, hdisc]
  · dsimp only [ShapeEllipseU.aMin, ShapeEllipseU.trace]; rw [htr, hdisc]

/-- Exact affine inverse of `e₂.northNorm`. -/
private lemma northNorm_inv_affineMap {T : UltraTree} (e₂ e : ShapeEllipseU T)
    (hdetN : (1 / sqrtU T (e₂.s22 / e₂.det)) * (1 / (1 / sqrtU T e₂.s22)) -
      (-(-e₂.s12 / sqrtU T (e₂.s22 * e₂.det)) / (sqrtU T (e₂.s22 / e₂.det) * (1 / sqrtU T e₂.s22))) * 0 ≠ 0) :
    (e₂.northNorm e).affineMap
      (1 / sqrtU T (e₂.s22 / e₂.det))
      (-(-e₂.s12 / sqrtU T (e₂.s22 * e₂.det)) / (sqrtU T (e₂.s22 / e₂.det) * (1 / sqrtU T e₂.s22)))
      0 (1 / (1 / sqrtU T e₂.s22)) e₂.cx e₂.cy hdetN = e := by
  have hp1 : sqrtU T (e₂.s22 / e₂.det) ≠ 0 := (sqrtU_pos T (div_pos e₂.s22_pos e₂.det_pos)).ne'
  have hp2 : sqrtU T (e₂.s22 * e₂.det) ≠ 0 := (sqrtU_pos T (mul_pos e₂.s22_pos e₂.det_pos)).ne'
  have hp3 : sqrtU T e₂.s22 ≠ 0 := (sqrtU_pos T e₂.s22_pos).ne'
  apply ShapeEllipseU.ext <;> (dsimp only [northNorm, affineMap]; field_simp [hp1, hp2, hp3]; ring)

/-- Affine-invariant inner curvature osculation predicate for `e₁ ⊆ e₂`:
in the `e₂ ↦ unitDisk T` normalization (`e' := e₂.northNorm e₁`), there is a global maximizer `θ_p`
of `e'.supportTheta` with `IsInfinitesimal (1 - e'.supportTheta θ_p)` and `IsInfinitesimal (e'.curvRadius θ_p - 1)`. -/
def IsInnerCurvOsc {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) : Prop :=
  let e' := e₂.northNorm e₁
  ∃ θ_p : T.carrier, (∀ θ : T.carrier, e'.supportTheta θ ≤ e'.supportTheta θ_p) ∧
    IsInfinitesimal (1 - e'.supportTheta θ_p) ∧
    IsInfinitesimal (e'.curvRadius θ_p - 1)

/-- `IsInnerCurvOsc` holds for `e₁, e₂` iff the curvature-osculation condition holds in ANY
affine normalization sending `e₂ ↦ unitDisk T`! -/
lemma isInnerCurvOsc_iff_of_affineMap_unitDisk {T : UltraTree} (e₁ e₂ : ShapeEllipseU T)
    (m11 m12 m21 m22 tx ty : T.carrier) (hdet : m11 * m22 - m12 * m21 ≠ 0)
    (hunit : e₂.affineMap m11 m12 m21 m22 tx ty hdet = unitDisk T) :
    (let f := e₁.affineMap m11 m12 m21 m22 tx ty hdet
     ∃ θ_p : T.carrier, (∀ θ : T.carrier, f.supportTheta θ ≤ f.supportTheta θ_p) ∧
       IsInfinitesimal (1 - f.supportTheta θ_p) ∧ IsInfinitesimal (f.curvRadius θ_p - 1)) ↔
    IsInnerCurvOsc e₁ e₂ := by
  set p11 := sqrtU T (e₂.s22 / e₂.det)
  set p12 := -e₂.s12 / sqrtU T (e₂.s22 * e₂.det)
  set p22 := 1 / sqrtU T e₂.s22
  have hp11_pos : 0 < p11 := sqrtU_pos T (div_pos e₂.s22_pos e₂.det_pos)
  have hp22_pos : 0 < p22 := one_div_pos.mpr (sqrtU_pos T e₂.s22_pos)
  set n11 := 1 / p11; set n12 := -p12 / (p11 * p22); set n22 := 1 / p22
  have hdetN : n11 * n22 - n12 * 0 ≠ 0 := by
    simp only [mul_zero, sub_zero]; exact mul_ne_zero (one_div_pos.mpr hp11_pos).ne' (one_div_pos.mpr hp22_pos).ne'
  have hinvN : ∀ e : ShapeEllipseU T, (e₂.northNorm e).affineMap n11 n12 0 n22 e₂.cx e₂.cy hdetN = e :=
    fun e => northNorm_inv_affineMap e₂ e hdetN
  set o11 := m11 * n11; set o12 := m11 * n12 + m12 * n22
  set o21 := m21 * n11; set o22 := m21 * n12 + m22 * n22
  set ox := m11 * e₂.cx + m12 * e₂.cy + tx; set oy := m21 * e₂.cx + m22 * e₂.cy + ty
  have hdetO : o11 * o22 - o12 * o21 ≠ 0 := by
    have : o11 * o22 - o12 * o21 = (m11 * m22 - m12 * m21) * (n11 * n22) := by
      dsimp only [o11, o12, o21, o22]; ring
    rw [this]; exact mul_ne_zero hdet (mul_ne_zero (one_div_pos.mpr hp11_pos).ne' (one_div_pos.mpr hp22_pos).ne')
  have hcomp : ∀ e : ShapeEllipseU T,
      (e₂.northNorm e).affineMap o11 o12 o21 o22 ox oy hdetO = e.affineMap m11 m12 m21 m22 tx ty hdet := fun e => by
    have h1 := hinvN e
    conv_rhs => rw [← h1]
    apply ShapeEllipseU.ext <;> (dsimp only [affineMap, o11, o12, o21, o22, ox, oy]; ring)
  have hO_unit : (unitDisk T).affineMap o11 o12 o21 o22 ox oy hdetO = unitDisk T := by
    have h1 := hcomp e₂
    rw [northNorm_self_eq_unitDisk e₂, hunit] at h1; exact h1
  have hox : ox = 0 := by simpa [affineMap, unitDisk] using congrArg ShapeEllipseU.cx hO_unit
  have hoy : oy = 0 := by simpa [affineMap, unitDisk] using congrArg ShapeEllipseU.cy hO_unit
  have ho11 : o11 ^ 2 + o12 ^ 2 = 1 := by simpa [affineMap, unitDisk] using congrArg ShapeEllipseU.s11 hO_unit
  have ho12 : o11 * o21 + o12 * o22 = 0 := by simpa [affineMap, unitDisk] using congrArg ShapeEllipseU.s12 hO_unit
  have ho22 : o21 ^ 2 + o22 ^ 2 = 1 := by simpa [affineMap, unitDisk] using congrArg ShapeEllipseU.s22 hO_unit
  have hD2 : (o11 * o22 - o12 * o21) ^ 2 = 1 := by
    have := congrArg ShapeEllipseU.det hO_unit
    rw [affineMap_det] at this; simpa [unitDisk, ShapeEllipseU.det] using this
  have hot1 : o11 ^ 2 + o21 ^ 2 = 1 := by
    have hid : o21 ^ 2 * (o11 ^ 2 + o12 ^ 2) - 2 * o11 * o21 * (o11 * o21 + o12 * o22) + o11 ^ 2 * (o21 ^ 2 + o22 ^ 2) =
        (o11 * o22 - o12 * o21) ^ 2 := by ring
    rw [ho11, ho12, ho22, hD2] at hid; linarith
  have hot2 : o12 ^ 2 + o22 ^ 2 = 1 := by
    have hid : o22 ^ 2 * (o11 ^ 2 + o12 ^ 2) - 2 * o12 * o22 * (o11 * o21 + o12 * o22) + o12 ^ 2 * (o21 ^ 2 + o22 ^ 2) =
        (o11 * o22 - o12 * o21) ^ 2 := by ring
    rw [ho11, ho12, ho22, hD2] at hid; linarith
  have hot12 : o11 * o12 + o21 * o22 = 0 := by
    have hid : -o21 * o22 * (o11 ^ 2 + o12 ^ 2) + (o11 * o22 + o12 * o21) * (o11 * o21 + o12 * o22) - o11 * o12 * (o21 ^ 2 + o22 ^ 2) = 0 := by ring
    rw [ho11, ho12, ho22] at hid; linarith
  set f := e₁.affineMap m11 m12 m21 m22 tx ty hdet
  set g := e₂.northNorm e₁
  have hfg : f = g.affineMap o11 o12 o21 o22 ox oy hdetO := (hcomp e₁).symm
  have hdet_eq : f.det = g.det := by rw [hfg, affineMap_det, hD2, one_mul]
  have hfwd : ∀ θ : T.carrier, ∃ θ' : T.carrier, f.supportTheta θ = g.supportTheta θ' ∧ f.curvRadius θ = g.curvRadius θ' := fun θ => by
    set v : T.carrier × T.carrier := (o11 * cosU T θ + o21 * sinU T θ, o12 * cosU T θ + o22 * sinU T θ)
    have hv1 : v.1 ^ 2 + v.2 ^ 2 = 1 := by
      dsimp only [v]
      have : (o11 * cosU T θ + o21 * sinU T θ) ^ 2 + (o12 * cosU T θ + o22 * sinU T θ) ^ 2 =
          (o11 ^ 2 + o12 ^ 2) * cosU T θ ^ 2 + 2 * (o11 * o21 + o12 * o22) * cosU T θ * sinU T θ + (o21 ^ 2 + o22 ^ 2) * sinU T θ ^ 2 := by ring
      rw [this, ho11, ho12, ho22]; linear_combination cosU_sq_add_sinU_sq T θ
    obtain ⟨θ', hc', hs'⟩ := exists_cosU_sinU T v hv1
    refine ⟨θ', ?_, ?_⟩
    · dsimp only [supportTheta]; rw [hfg, g.affineMap_supportFn, hox, hoy, hc', hs']; dsimp only [v]; ring
    · dsimp only [curvRadius, halfWidth]; rw [hdet_eq, hfg, hc', hs']
      have hq : (g.affineMap o11 o12 o21 o22 ox oy hdetO).quadForm (cosU T θ, sinU T θ) = g.quadForm v := by
        dsimp only [affineMap, quadForm, v]; ring
      rw [hq]
  have hbwd : ∀ θ' : T.carrier, ∃ θ : T.carrier, f.supportTheta θ = g.supportTheta θ' ∧ f.curvRadius θ = g.curvRadius θ' := fun θ' => by
    set u : T.carrier × T.carrier := (o11 * cosU T θ' + o12 * sinU T θ', o21 * cosU T θ' + o22 * sinU T θ')
    have hu1 : u.1 ^ 2 + u.2 ^ 2 = 1 := by
      dsimp only [u]
      have : (o11 * cosU T θ' + o12 * sinU T θ') ^ 2 + (o21 * cosU T θ' + o22 * sinU T θ') ^ 2 =
          (o11 ^ 2 + o21 ^ 2) * cosU T θ' ^ 2 + 2 * (o11 * o12 + o21 * o22) * cosU T θ' * sinU T θ' + (o12 ^ 2 + o22 ^ 2) * sinU T θ' ^ 2 := by ring
      rw [this, hot1, hot12, hot2]; linear_combination cosU_sq_add_sinU_sq T θ'
    obtain ⟨θ, hc, hs⟩ := exists_cosU_sinU T u hu1
    have hOTu : (o11 * cosU T θ + o21 * sinU T θ, o12 * cosU T θ + o22 * sinU T θ) = (cosU T θ', sinU T θ') := by
      rw [hc, hs]; dsimp only [u]; ext
      · linear_combination cosU T θ' * hot1 + sinU T θ' * hot12
      · linear_combination cosU T θ' * hot12 + sinU T θ' * hot2
    refine ⟨θ, ?_, ?_⟩
    · dsimp only [supportTheta]; rw [hfg, g.affineMap_supportFn, hox, hoy, hOTu]; ring
    · dsimp only [curvRadius, halfWidth]; rw [hdet_eq, hfg]
      have hq : (g.affineMap o11 o12 o21 o22 ox oy hdetO).quadForm (cosU T θ, sinU T θ) =
          g.quadForm (o11 * cosU T θ + o21 * sinU T θ, o12 * cosU T θ + o22 * sinU T θ) := by
        dsimp only [affineMap, quadForm]; ring
      rw [hq, hOTu]
  dsimp only [IsInnerCurvOsc]
  constructor
  · rintro ⟨θ_p, hmax, hgap, hR⟩
    obtain ⟨θ_p', hsup, hcurv⟩ := hfwd θ_p
    refine ⟨θ_p', fun θ' => ?_, by rwa [← hsup], by rwa [← hcurv]⟩
    obtain ⟨θ, hsup', _⟩ := hbwd θ'; rw [← hsup', ← hsup]; exact hmax θ
  · rintro ⟨θ_p', hmax, hgap, hR⟩
    obtain ⟨θ_p, hsup, hcurv⟩ := hbwd θ_p'
    refine ⟨θ_p, fun θ => ?_, by rwa [hsup], by rwa [hcurv]⟩
    obtain ⟨θ', hsup', _⟩ := hfwd θ; rw [hsup', hsup]; exact hmax θ'

/-- Full affine invariance of `IsInnerCurvOsc`. -/
lemma isInnerCurvOsc_affineMap {T : UltraTree} (e₁ e₂ : ShapeEllipseU T)
    (m11 m12 m21 m22 tx ty : T.carrier) (hdet : m11 * m22 - m12 * m21 ≠ 0) :
    IsInnerCurvOsc (e₁.affineMap m11 m12 m21 m22 tx ty hdet) (e₂.affineMap m11 m12 m21 m22 tx ty hdet) ↔
      IsInnerCurvOsc e₁ e₂ := by
  set f₁ := e₁.affineMap m11 m12 m21 m22 tx ty hdet
  set f₂ := e₂.affineMap m11 m12 m21 m22 tx ty hdet
  set p11 := sqrtU T (f₂.s22 / f₂.det)
  set p12 := -f₂.s12 / sqrtU T (f₂.s22 * f₂.det)
  set p22 := 1 / sqrtU T f₂.s22
  set px := -(p11 * f₂.cx + p12 * f₂.cy)
  set py := -(p22 * f₂.cy)
  have hdetP : p11 * p22 - p12 * 0 ≠ 0 := by
    simp only [mul_zero, sub_zero]
    exact mul_ne_zero (sqrtU_pos T (div_pos f₂.s22_pos f₂.det_pos)).ne' (one_div_ne_zero (sqrtU_pos T f₂.s22_pos).ne')
  set c11 := p11 * m11 + p12 * m21
  set c12 := p11 * m12 + p12 * m22
  set c21 := p22 * m21
  set c22 := p22 * m22
  set ctx := p11 * tx + p12 * ty + px
  set cty := p22 * ty + py
  have hdetC : c11 * c22 - c12 * c21 ≠ 0 := by
    have : c11 * c22 - c12 * c21 = (p11 * p22) * (m11 * m22 - m12 * m21) := by dsimp only [c11, c12, c21, c22]; ring
    rw [this]; exact mul_ne_zero (by simpa using hdetP) hdet
  have hcomp : ∀ e : ShapeEllipseU T,
      f₂.northNorm (e.affineMap m11 m12 m21 m22 tx ty hdet) =
      e.affineMap c11 c12 c21 c22 ctx cty hdetC := fun e => by
    apply ShapeEllipseU.ext <;> (dsimp only [northNorm, affineMap, c11, c12, c21, c22, ctx, cty, p11, p12, p22, px, py]; ring)
  have hunit : e₂.affineMap c11 c12 c21 c22 ctx cty hdetC = unitDisk T := by
    rw [← hcomp e₂]; exact northNorm_self_eq_unitDisk f₂
  have hiff := isInnerCurvOsc_iff_of_affineMap_unitDisk e₁ e₂ c11 c12 c21 c22 ctx cty hdetC hunit
  dsimp only [IsInnerCurvOsc] at hiff ⊢
  rw [hcomp e₁]; exact hiff

/-- Full affine invariance of `IsInnerOsc`: applying any invertible affine map to both ellipses preserves `IsInnerOsc`. -/
lemma isInnerOsc_affineMap {T : UltraTree} (e₁ e₂ : ShapeEllipseU T)
    (m11 m12 m21 m22 tx ty : T.carrier) (hdet : m11 * m22 - m12 * m21 ≠ 0) :
    IsInnerOsc (e₁.affineMap m11 m12 m21 m22 tx ty hdet) (e₂.affineMap m11 m12 m21 m22 tx ty hdet) ↔
      IsInnerOsc e₁ e₂ := by
  set f₁ := e₁.affineMap m11 m12 m21 m22 tx ty hdet
  set f₂ := e₂.affineMap m11 m12 m21 m22 tx ty hdet
  set p11 := sqrtU T (f₂.s22 / f₂.det)
  set p12 := -f₂.s12 / sqrtU T (f₂.s22 * f₂.det)
  set p22 := 1 / sqrtU T f₂.s22
  set px := -(p11 * f₂.cx + p12 * f₂.cy)
  set py := -(p22 * f₂.cy)
  have hdetP : p11 * p22 - p12 * 0 ≠ 0 := by
    simp only [mul_zero, sub_zero]
    exact mul_ne_zero (sqrtU_pos T (div_pos f₂.s22_pos f₂.det_pos)).ne' (one_div_ne_zero (sqrtU_pos T f₂.s22_pos).ne')
  set c11 := p11 * m11 + p12 * m21
  set c12 := p11 * m12 + p12 * m22
  set c21 := p22 * m21
  set c22 := p22 * m22
  set ctx := p11 * tx + p12 * ty + px
  set cty := p22 * ty + py
  have hdetC : c11 * c22 - c12 * c21 ≠ 0 := by
    have : c11 * c22 - c12 * c21 = (p11 * p22) * (m11 * m22 - m12 * m21) := by dsimp only [c11, c12, c21, c22]; ring
    rw [this]; exact mul_ne_zero (by simpa using hdetP) hdet
  have hcomp : ∀ e : ShapeEllipseU T,
      f₂.northNorm (e.affineMap m11 m12 m21 m22 tx ty hdet) =
      e.affineMap c11 c12 c21 c22 ctx cty hdetC := fun e => by
    apply ShapeEllipseU.ext <;> (dsimp only [northNorm, affineMap, c11, c12, c21, c22, ctx, cty, p11, p12, p22, px, py]; ring)
  have hunit : e₂.affineMap c11 c12 c21 c22 ctx cty hdetC = unitDisk T := by
    rw [← hcomp e₂]; exact northNorm_self_eq_unitDisk f₂
  obtain ⟨_, _, haMax, haMin⟩ := aMax_aMin_eq_of_affineMap_unitDisk e₁ e₂ c11 c12 c21 c22 ctx cty hdetC hunit
  dsimp only [IsInnerOsc]; rw [hcomp e₁, haMax, haMin]

private lemma exists_angle_in_pi_window_real (θ₀ θ : ℝ) :
    ∃ θ' : ℝ, Real.cos θ' = Real.cos θ ∧ Real.sin θ' = Real.sin θ ∧ |θ' - θ₀| ≤ Real.pi := by
  set k : ℤ := Int.floor ((θ - θ₀ + Real.pi) / (2 * Real.pi))
  refine ⟨θ - (k : ℝ) * (2 * Real.pi), ?_, ?_, ?_⟩
  · have := Real.cos_sub_int_mul_two_pi θ k; simpa [mul_comm] using this
  · have := Real.sin_sub_int_mul_two_pi θ k; simpa [mul_comm] using this
  · have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hlo : (k : ℝ) ≤ (θ - θ₀ + Real.pi) / (2 * Real.pi) := Int.floor_le _
    have hhi : (θ - θ₀ + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ hpi] at hlo; rw [div_lt_iff₀ hpi] at hhi
    rw [abs_le]; constructor <;> linarith

/-- Shift any angle `θ` by an integer multiple of `2 π` into `[θ₀ - π, θ₀ + π]`. -/
private lemma exists_angle_in_pi_window : (T : UltraTree) → ∀ (θ₀ θ : T.carrier),
    ∃ θ' : T.carrier, cosU T θ' = cosU T θ ∧ sinU T θ' = sinU T θ ∧ |θ' - θ₀| ≤ piU T
  | .real, θ₀, θ => exists_angle_in_pi_window_real θ₀ θ
  | .ultra F U, θ₀, θ => by
      obtain ⟨f₀, rfl⟩ := exists_mkU θ₀
      obtain ⟨fθ, rfl⟩ := exists_mkU θ
      have hall : ∀ n, ∃ θ' : (F n).carrier,
          cosU (F n) θ' = cosU (F n) (fθ n) ∧ sinU (F n) θ' = sinU (F n) (fθ n) ∧ |θ' - f₀ n| ≤ piU (F n) :=
        fun n => exists_angle_in_pi_window (F n) (f₀ n) (fθ n)
      refine ⟨mkU (U := U) fun n => Classical.choose (hall n), ?_, ?_, ?_⟩
      · simp only [cosU, lift1_ultra, mkU_eq_iff]; exact Filter.Eventually.of_forall fun n => (Classical.choose_spec (hall n)).1
      · simp only [sinU, lift1_ultra, mkU_eq_iff]; exact Filter.Eventually.of_forall fun n => (Classical.choose_spec (hall n)).2.1
      · simp only [piU, ofReal_ultra, mkU_sub, mkU_abs, mkU_le_iff]; exact Filter.Eventually.of_forall fun n => (Classical.choose_spec (hall n)).2.2

private lemma lift1_arcsin_props_real (x : ℝ) (hx : |x| ≤ (1 / 2 : ℝ)) :
    Real.sin (Real.arcsin x) = x ∧ Real.cos (Real.arcsin x) = Real.sqrt (1 - x ^ 2) ∧ |Real.arcsin x| ≤ 2 * |x| := by
  have hx1 : -1 ≤ x ∧ x ≤ 1 := ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
  refine ⟨Real.sin_arcsin hx1.1 hx1.2, Real.cos_arcsin x, ?_⟩
  have h2x_le : 2 * |x| ≤ 1 := by linarith
  have hsin_ge : |x| ≤ Real.sin (2 * |x|) := by
    by_cases h0 : x = 0
    · subst h0; simp
    · have hpos : 0 < 2 * |x| := by positivity
      have h := (Real.sin_gt_sub_cube hpos).le
      have hsq : (2 * |x|) ^ 2 ≤ 1 := by nlinarith [abs_nonneg x]
      have hcu : (2 * |x|) ^ 3 ≤ 2 * |x| := by nlinarith [abs_nonneg x]
      linarith
  have h1 : Real.arcsin (Real.sin (2 * |x|)) = 2 * |x| :=
    Real.arcsin_sin (by linarith [Real.pi_gt_three, abs_nonneg x]) (by linarith [Real.pi_gt_three])
  have h2 : Real.arcsin (Real.sin (-(2 * |x|))) = -(2 * |x|) :=
    Real.arcsin_sin (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three, abs_nonneg x])
  rw [abs_le]; constructor
  · rw [← h2]; apply Real.arcsin_le_arcsin; rw [Real.sin_neg]; linarith [neg_abs_le x]
  · rw [← h1]; apply Real.arcsin_le_arcsin; linarith [le_abs_self x]

/-- Properties of `lift1 Real.arcsin T x` for `|x| ≤ 1 / 2`: `sin = x`, `cos = √(1 - x²)`, `|arcsin x| ≤ 2 |x|`. -/
private lemma lift1_arcsin_props : (T : UltraTree) → ∀ x : T.carrier, |x| ≤ (1 / 2 : T.carrier) →
    sinU T (lift1 Real.arcsin T x) = x ∧
    cosU T (lift1 Real.arcsin T x) = sqrtU T (1 - x ^ 2) ∧
    |lift1 Real.arcsin T x| ≤ 2 * |x|
  | .real, x, hx => lift1_arcsin_props_real x hx
  | .ultra F U, x, hx => by
      obtain ⟨fx, rfl⟩ := exists_mkU x
      simp only [mkU_abs, mkU_div, mkU_one, mkU_ofNat, mkU_le_iff] at hx
      have hall := hx.mono fun n hn => lift1_arcsin_props (F n) (fx n) hn
      refine ⟨?_, ?_, ?_⟩
      · simp only [sinU, lift1_ultra, mkU_eq_iff]; exact hall.mono fun _ h => h.1
      · simp only [cosU, lift1_ultra, sqrtU_ultra, mkU_sub, mkU_one, mkU_pow, mkU_eq_iff]; exact hall.mono fun _ h => h.2.1
      · simp only [lift1_ultra, mkU_abs, mkU_mul, mkU_ofNat, mkU_le_iff]; exact hall.mono fun _ h => h.2.2

/-- `piU T > 0` for any `T : UltraTree`. -/
private lemma piU_pos (T : UltraTree) : (0 : T.carrier) < piU T := by
  have : ofReal T 0 < ofReal T Real.pi := (ofReal_lt_iff T).2 Real.pi_pos
  simpa [piU, map_zero] using this

/-- Every `E ⊆ unitDisk2DU T` has a global maximizer `θ_p` of `E.supportTheta` with `E.supportDeriv1 θ_p = 0` and `E.curvRadius θ_p ≤ 1`. -/
lemma exists_global_max_supportTheta {T : UltraTree} (E : ShapeEllipseU T)
    (hEB : E.toSet ⊆ unitDisk2DU T) :
    ∃ θ_p : T.carrier, (∀ θ : T.carrier, E.supportTheta θ ≤ E.supportTheta θ_p) ∧
      E.supportDeriv1 θ_p = 0 ∧ E.curvRadius θ_p ≤ 1 := by
  have hpi : 0 < piU T := piU_pos T
  obtain ⟨θ₀, hlo, hhi, hmin, _⟩ := exists_min_supportDiffU T E (unitDisk T)
    (a := -(2 * piU T)) (b := 2 * piU T) (by linarith)
  obtain ⟨θ_p, hc_eq, hs_eq, hwin⟩ := exists_angle_in_pi_window T 0 θ₀
  rw [sub_zero] at hwin
  have hsup_eq : E.supportTheta θ_p = E.supportTheta θ₀ := by
    dsimp only [supportTheta]; rw [hc_eq, hs_eq]
  have hglob : ∀ θ : T.carrier, E.supportTheta θ ≤ E.supportTheta θ_p := fun θ => by
    obtain ⟨θ', hc', hs', hw'⟩ := exists_angle_in_pi_window T 0 θ
    rw [sub_zero] at hw'
    have hm := hmin θ' (by linarith [(abs_le.mp hw').1]) (by linarith [(abs_le.mp hw').2])
    rw [unitDisk_supportTheta, unitDisk_supportTheta] at hm
    have heq : E.supportTheta θ' = E.supportTheta θ := by dsimp only [supportTheta]; rw [hc', hs']
    linarith
  have hmin_p : ∀ θ : T.carrier, -(2 * piU T) ≤ θ → θ ≤ 2 * piU T →
      (unitDisk T).supportTheta θ_p - E.supportTheta θ_p ≤ (unitDisk T).supportTheta θ - E.supportTheta θ := fun θ _ _ => by
    rw [unitDisk_supportTheta, unitDisk_supportTheta]; linarith [hglob θ]
  have ha_lt : -(2 * piU T) < θ_p := by linarith [(abs_le.mp hwin).1]
  have hb_lt : θ_p < 2 * piU T := by linarith [(abs_le.mp hwin).2]
  have hd2 := supportDeriv2_le_of_isMinOn T E (unitDisk T) ha_lt hb_lt hmin_p
  rw [unitDisk_supportDeriv2] at hd2
  unfold supportDeriv2 at hd2
  have hsup1 : E.supportTheta θ_p ≤ 1 :=
    (aMax_le_one_of_subset_unitDisk hEB).2 (cosU T θ_p, sinU T θ_p) (cosU_sq_add_sinU_sq T θ_p)
  have hd1 : E.supportDeriv1 θ_p = 0 := by
    have hM : ∀ φ : T.carrier, θ_p - 1 ≤ φ → φ ≤ θ_p + 1 →
        -(E.det / E.aMin ^ 3 + 2) ≤ (unitDisk T).supportDeriv2 φ - E.supportDeriv2 φ ∧
        (unitDisk T).supportDeriv2 φ - E.supportDeriv2 φ ≤ E.det / E.aMin ^ 3 + 2 := fun φ _ _ => by
      rw [unitDisk_supportDeriv2, zero_sub]; unfold supportDeriv2
      have hsup_le : E.supportTheta φ ≤ 1 :=
        (aMax_le_one_of_subset_unitDisk hEB).2 (cosU T φ, sinU T φ) (cosU_sq_add_sinU_sq T φ)
      have hsup_ge : -1 ≤ E.supportTheta φ := by
        have hneg := (aMax_le_one_of_subset_unitDisk hEB).2 (-cosU T φ, -sinU T φ)
          (by linarith [cosU_sq_add_sinU_sq T φ, neg_sq (cosU T φ), neg_sq (sinU T φ)])
        have hw_eq : E.halfWidth (-cosU T φ, -sinU T φ) = E.halfWidth (cosU T φ, sinU T φ) := by
          dsimp only [halfWidth, quadForm]; congr 1; ring
        dsimp only [supportTheta, supportFn] at hneg ⊢; rw [hw_eq] at hneg
        have hlin : E.cx * -cosU T φ + E.cy * -sinU T φ = -(E.cx * cosU T φ + E.cy * sinU T φ) := by ring
        have hw_nn : 0 ≤ E.halfWidth (cosU T φ, sinU T φ) := sqrtU_nonneg T _
        linarith
      have hR_le : E.curvRadius φ ≤ E.det / E.aMin ^ 3 := by
        dsimp only [curvRadius]
        have hw_ge : E.aMin ≤ E.halfWidth (cosU T φ, sinU T φ) := by
          obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp E
          have hq : E.aMin ^ 2 ≤ E.quadForm (cosU T φ, sinU T φ) := by
            rw [hdec φ]; have hba := aMin_le_aMax T E; have hb := aMin_pos T E
            have : E.aMin ^ 2 ≤ E.aMax ^ 2 := by nlinarith only [hba, hb]
            nlinarith only [cosU_sq_add_sinU_sq T (φ - ψ), this, sq_nonneg (cosU T (φ - ψ))]
          have := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos (aMin_pos T E)] at this
        exact div_le_div_of_nonneg_left E.det_pos.le (pow_pos (aMin_pos T E) 3) (pow_le_pow_left₀ (aMin_pos T E).le hw_ge 3)
      have hR_nn : 0 ≤ E.curvRadius φ := div_nonneg E.det_pos.le (pow_nonneg (sqrtU_nonneg T _) 3)
      exact ⟨by linarith, by linarith⟩
    set M := E.det / E.aMin ^ 3 + 2
    have hM_pos : 0 < M := by have := div_pos E.det_pos (pow_pos (aMin_pos T E) 3); dsimp only [M]; linarith
    have hud1 : (unitDisk T).supportDeriv1 θ_p = 0 := by dsimp only [unitDisk, supportDeriv1, quadThetaDeriv1]; ring
    by_contra hne
    set d := -E.supportDeriv1 θ_p
    have hd_ne : d ≠ 0 := neg_ne_zero.mpr hne
    set s : T.carrier := if 0 < d then -1 else 1
    set δ : T.carrier := min 1 (|d| / (2 * M))
    have hδ_pos : 0 < δ := lt_min one_pos (div_pos (abs_pos.mpr hd_ne) (by linarith))
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_leM : δ ≤ |d| / (2 * M) := min_le_right _ _
    have hs_abs : |s * δ| ≤ 1 := by
      dsimp only [s]; split_ifs <;> rw [abs_mul, abs_of_pos hδ_pos] <;> simp [hδ_le1]
    have ht := (taylor2_boundsU T E (unitDisk T) hM (θ₁ := θ_p) (θ₂ := θ_p + s * δ)
      (by linarith) (by linarith) (by linarith [(abs_le.mp hs_abs).1]) (by linarith [(abs_le.mp hs_abs).2])).2
    dsimp only at ht
    rw [unitDisk_supportTheta, unitDisk_supportTheta, hud1, zero_sub, show θ_p + s * δ - θ_p = s * δ by ring] at ht
    have hds : d * (s * δ) = -(|d| * δ) := by
      dsimp only [s]; split_ifs with h0
      · rw [abs_of_pos h0]; ring
      · rw [abs_of_neg (lt_of_le_of_ne (le_of_not_gt h0) hd_ne)]; ring
    have hs2 : (s * δ) ^ 2 = δ ^ 2 := by dsimp only [s]; split_ifs <;> ring
    have hMδ : M * δ ≤ |d| / 2 := by
      have := (le_div_iff₀ (by linarith : (0 : T.carrier) < 2 * M)).mp hδ_leM; linarith
    have hneg : d * (s * δ) + M / 2 * (s * δ) ^ 2 < 0 := by
      rw [hds, hs2]
      have h1 : M / 2 * δ ^ 2 ≤ (|d| / 4) * δ := by
        have := mul_le_mul_of_nonneg_right hMδ hδ_pos.le; linarith
      have h2 : 0 < |d| * δ := mul_pos (abs_pos.mpr hd_ne) hδ_pos
      linarith
    have hge := hglob (θ_p + s * δ)
    dsimp only [d] at hneg; linarith
  exact ⟨θ_p, hglob, hd1, by linarith⟩

set_option maxHeartbeats 800000 in
/-- Helper for `isInnerCurvOsc_of_outer_curv_osc`: if `E₁ ⊆ B²` has `a ∈ m_K`, `a²/b = 1 + o(1)`,
`w₁(0)/b = 1 + o(1)`, and `1 - h_{E₁}(0) = o(b)`, then at ANY global maximizer `θ₁` of `E₁.supportTheta`,
`w₁(θ₁)/b = 1 + o(1)` and `R_{E₁}(θ₁) = 1 + o(1)`! -/
private lemma inner_curv_osc_of_aligned_horocycle {T : UltraTree} (E₁ : ShapeEllipseU T)
    (hE1_sub : E₁.toSet ⊆ unitDisk2DU T)
    (ha_inf : IsInfinitesimal E₁.aMax)
    (ha2b_1 : IsInfinitesimal (E₁.aMax ^ 2 / E₁.aMin - 1))
    (hw0_inf : IsInfinitesimal (E₁.halfWidth (1, 0) / E₁.aMin - 1))
    (hgap0_o_b : IsLittleO (1 - E₁.supportTheta 0) E₁.aMin) :
    ∃ θ₁ : T.carrier, (∀ θ : T.carrier, E₁.supportTheta θ ≤ E₁.supportTheta θ₁) ∧
      IsInfinitesimal (1 - E₁.supportTheta θ₁) ∧
      IsInfinitesimal (E₁.curvRadius θ₁ - 1) := by
  set a := E₁.aMax; set b := E₁.aMin
  have ha_pos : 0 < a := aMax_pos T E₁; have hb_pos : 0 < b := aMin_pos T E₁
  have hba : b ≤ a := aMin_le_aMax T E₁
  have hb_inf : IsInfinitesimal b := by
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have h := (isInfinitesimal_iff_lt.mp ha_inf) ε hε
    rw [abs_of_pos ha_pos] at h; rw [abs_of_pos hb_pos]; linarith
  set w0 := E₁.halfWidth (1, 0)
  have hw0_eq : w0 = sqrtU T E₁.s11 := by simp [w0, halfWidth, quadForm]
  have hw0_pos : 0 < w0 := by rw [hw0_eq]; exact sqrtU_pos T E₁.hs11
  obtain ⟨ψ, hdec1⟩ := exists_principal_angle_decomp E₁
  have hw0_ge_b : b ≤ w0 := by
    have hq : b ^ 2 ≤ E₁.quadForm (1, 0) := by
      have h0 := hdec1 0; rw [cosU_zero, sinU_zero] at h0; rw [h0]
      have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith only [hb_pos, hba]
      nlinarith only [cosU_sq_add_sinU_sq T (0 - ψ), hb2, sq_nonneg (cosU T (0 - ψ))]
    have := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos hb_pos] at this
  have hw0_o_b : w0 ≤ 2 * b := by
    have h := (isInfinitesimal_iff_lt.mp hw0_inf) 1 one_pos; rw [map_one] at h
    have := (div_le_iff₀ hb_pos).mp (show w0 / b ≤ 2 by linarith [(abs_le.mp h.le).2]); linarith
  have hsup0_le1 : E₁.supportTheta 0 ≤ 1 := by
    have := (aMax_le_one_of_subset_unitDisk hE1_sub).2 (cosU T 0, sinU T 0) (cosU_sq_add_sinU_sq T 0)
    exact this
  have hgap0_nn : 0 ≤ 1 - E₁.supportTheta 0 := by linarith
  have hcy_o_a : IsLittleO E₁.cy a := by
    have hq0_mem : (E₁.cx + E₁.s11 / w0, E₁.cy + E₁.s12 / w0) ∈ E₁.toSet := by
      simp only [toSet, ellipseSetU, Set.mem_ofPred_eq]
      have hw0_sq : w0 ^ 2 = E₁.s11 := by rw [hw0_eq]; exact sqrtU_sq T E₁.hs11.le
      have hdet1 : E₁.s11 * E₁.s22 - E₁.s12 ^ 2 = E₁.det := rfl
      have hid : E₁.s22 / E₁.det * (E₁.cx + E₁.s11 / w0 - E₁.cx) ^ 2 +
          2 * (-E₁.s12 / E₁.det) * (E₁.cx + E₁.s11 / w0 - E₁.cx) * (E₁.cy + E₁.s12 / w0 - E₁.cy) +
          E₁.s11 / E₁.det * (E₁.cy + E₁.s12 / w0 - E₁.cy) ^ 2 = 1 := by
        field_simp [E₁.det_pos.ne', hw0_pos.ne']; rw [hw0_sq]; linear_combination E₁.s11 * hdet1
      linarith
    have hq0_B : (E₁.cx + E₁.s11 / w0) ^ 2 + (E₁.cy + E₁.s12 / w0) ^ 2 ≤ 1 := by
      have := hE1_sub hq0_mem; simpa [unitDisk2DU] using this
    have hq0_x : E₁.cx + E₁.s11 / w0 = E₁.supportTheta 0 := by
      have hw0_sq : w0 ^ 2 = E₁.s11 := by rw [hw0_eq]; exact sqrtU_sq T E₁.hs11.le
      have : E₁.s11 / w0 = w0 := by rw [div_eq_iff hw0_pos.ne', ← sq, hw0_sq]
      rw [this]; dsimp only [supportTheta, supportFn, w0]; rw [cosU_zero, sinU_zero]; ring
    have hs12_div : (E₁.s12 / w0) ^ 2 ≤ a ^ 2 * (1 - (b / w0) ^ 2) := by
      have hw0_sq : w0 ^ 2 = E₁.s11 := by rw [hw0_eq]; exact sqrtU_sq T E₁.hs11.le
      have hs22_le : E₁.s22 ≤ a ^ 2 := by
        have h := hdec1 (piU T / 2)
        have hq : E₁.quadForm (cosU T (piU T / 2), sinU T (piU T / 2)) = E₁.s22 := by
          simp [quadForm, cosU_pi_div_two, sinU_pi_div_two]
        rw [hq] at h; rw [h]
        have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith only [hb_pos, hba]
        nlinarith only [cosU_sq_add_sinU_sq T (piU T / 2 - ψ), hb2, sq_nonneg (sinU T (piU T / 2 - ψ))]
      have hdet_eq : E₁.det = a ^ 2 * b ^ 2 := by
        have hprod := aMin_mul_aMax T E₁
        have hsq := sqrtU_sq T E₁.det_pos.le; rw [← hprod] at hsq
        nlinarith only [hsq, show (b * a) ^ 2 = a ^ 2 * b ^ 2 by ring]
      have hdet_def : E₁.s11 * E₁.s22 - E₁.s12 ^ 2 = E₁.det := rfl
      rw [div_pow, hw0_sq, div_le_iff₀ E₁.hs11]
      have h1 : E₁.s12 ^ 2 = E₁.s11 * E₁.s22 - a ^ 2 * b ^ 2 := by linarith
      rw [h1, div_pow, hw0_sq]; field_simp [E₁.hs11.ne']
      nlinarith only [hs22_le, E₁.hs11]
    refine ⟨ha_pos.ne', ?_⟩
    rw [isInfinitesimal_iff_lt]; intro ε hε
    rw [abs_div, abs_of_pos ha_pos, div_lt_iff₀ ha_pos]
    have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
    have hgap_lt := (isInfinitesimal_iff_lt.mp hgap0_o_b.2) (ε ^ 2 / 32) (by positivity)
    rw [abs_div, abs_of_nonneg hgap0_nn, abs_of_pos hb_pos, div_lt_iff₀ hb_pos, map_div₀, map_pow, map_ofNat] at hgap_lt
    have ha2b_le2 : b ≤ 2 * a ^ 2 := by
      have h := (isInfinitesimal_iff_lt.mp ha2b_1) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h
      have := (le_div_iff₀ hb_pos).mp (show 1 / 2 ≤ a ^ 2 / b by linarith [(abs_le.mp h.le).1]); linarith
    have hqy_sq : (E₁.cy + E₁.s12 / w0) ^ 2 ≤ (ofReal T ε / 2 * a) ^ 2 := by
      have h1 : (E₁.cy + E₁.s12 / w0) ^ 2 ≤ 2 * (1 - E₁.supportTheta 0) := by
        rw [hq0_x] at hq0_B; nlinarith only [hq0_B, hsup0_le1]
      have h2 : (ofReal T ε / 2 * a) ^ 2 = (ofReal T ε ^ 2 / 4) * a ^ 2 := by ring
      rw [h2]; nlinarith only [h1, hgap_lt, ha2b_le2, ha_pos, hεT]
    have hqy_abs : |E₁.cy + E₁.s12 / w0| ≤ ofReal T ε / 2 * a := by
      have hpos_r : 0 ≤ ofReal T ε / 2 * a := by positivity
      nlinarith only [hqy_sq, sq_abs (E₁.cy + E₁.s12 / w0), abs_nonneg (E₁.cy + E₁.s12 / w0), hpos_r]
    have hw_lt := (isInfinitesimal_iff_lt.mp hw0_inf) (ε ^ 2 / 32) (by positivity)
    rw [abs_of_nonneg (by rw [sub_nonneg, one_le_div hb_pos]; exact hw0_ge_b), map_div₀, map_pow, map_ofNat] at hw_lt
    have h1m_bw : 1 - (b / w0) ^ 2 < ofReal T ε ^ 2 / 8 := by
      have h1 : w0 - b < (ofReal T ε ^ 2 / 32) * b := by rwa [div_sub_one hb_pos.ne', div_lt_iff₀ hb_pos] at hw_lt
      have h2 : 1 - (b / w0) ^ 2 = (w0 - b) * (w0 + b) / w0 ^ 2 := by field_simp [hw0_pos.ne']; ring
      rw [h2, div_lt_iff₀ (pow_pos hw0_pos 2)]
      have hwb_sq : b ^ 2 ≤ w0 ^ 2 := by nlinarith only [hw0_ge_b, hb_pos]
      have hprod_lt : (w0 - b) * (w0 + b) < (ofReal T ε ^ 2 / 32) * b * (3 * b) := by
        have hsum_le : w0 + b ≤ 3 * b := by linarith only [hw0_o_b]
        have hpos_s : 0 < w0 + b := by linarith only [hw0_ge_b, hb_pos]
        have hm1 : (w0 - b) * (w0 + b) < ((ofReal T ε ^ 2 / 32) * b) * (w0 + b) := mul_lt_mul_of_pos_right h1 hpos_s
        have hm2 : ((ofReal T ε ^ 2 / 32) * b) * (w0 + b) ≤ ((ofReal T ε ^ 2 / 32) * b) * (3 * b) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
        linarith only [hm1, hm2]
      have hε2_pos : (0 : T.carrier) < ofReal T ε ^ 2 := pow_pos hεT 2
      nlinarith only [hprod_lt, hwb_sq, hε2_pos]
    have hs12_sq : (E₁.s12 / w0) ^ 2 < (ofReal T ε / 2 * a) ^ 2 := by
      have h1 : a ^ 2 * (1 - (b / w0) ^ 2) < a ^ 2 * (ofReal T ε ^ 2 / 8) :=
        mul_lt_mul_of_pos_left h1m_bw (pow_pos ha_pos 2)
      have h2 : (ofReal T ε / 2 * a) ^ 2 = (ofReal T ε ^ 2 / 4) * a ^ 2 := by ring
      rw [h2]; nlinarith only [hs12_div, h1, ha_pos, hεT]
    have hs12_abs : |E₁.s12 / w0| < ofReal T ε / 2 * a := by
      have hpos_r : 0 ≤ ofReal T ε / 2 * a := by positivity
      nlinarith only [hs12_sq, sq_abs (E₁.s12 / w0), abs_nonneg (E₁.s12 / w0), hpos_r]
    have htri : |E₁.cy| ≤ |E₁.cy + E₁.s12 / w0| + |E₁.s12 / w0| := by
      simpa only [add_sub_cancel_right] using abs_sub (E₁.cy + E₁.s12 / w0) (E₁.s12 / w0)
    linarith only [htri, hqy_abs, hs12_abs]
  have hcosψ_o_a : IsLittleO (cosU T ψ) a := by
    refine ⟨ha_pos.ne', ?_⟩
    rw [isInfinitesimal_iff_lt]; intro ε hε
    rw [abs_div, abs_of_pos ha_pos, div_lt_iff₀ ha_pos]
    have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
    have h0 := hdec1 0; rw [cosU_zero, sinU_zero, zero_sub, cosU_neg, sinU_neg] at h0
    have hw0_sq : w0 ^ 2 = a ^ 2 * cosU T ψ ^ 2 + b ^ 2 * sinU T ψ ^ 2 := by
      rw [hw0_eq, sqrtU_sq T E₁.hs11.le]; simpa [quadForm] using h0
    have hdiff_sq : (a ^ 2 - b ^ 2) * cosU T ψ ^ 2 = w0 ^ 2 - b ^ 2 := by
      have hcs := cosU_sq_add_sinU_sq T ψ; linear_combination -hw0_sq - b ^ 2 * hcs
    have hb_le_ha : b ≤ (1 / 2 : T.carrier) * a := by
      have ha2b := (isInfinitesimal_iff_lt.mp ha2b_1) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at ha2b
      have ha_sm := (isInfinitesimal_iff_lt.mp ha_inf) (1 / 4) (by norm_num); rw [abs_of_pos ha_pos, map_div₀, map_one, map_ofNat] at ha_sm
      have h1 : b ≤ 2 * a ^ 2 := by have := (le_div_iff₀ hb_pos).mp (show 1 / 2 ≤ a ^ 2 / b by linarith [(abs_le.mp ha2b.le).1]); linarith
      nlinarith only [h1, ha_sm, ha_pos]
    have ha2_sub : (1 / 2 : T.carrier) * a ^ 2 ≤ a ^ 2 - b ^ 2 := by nlinarith only [hb_le_ha, hb_pos, ha_pos]
    have hw_lt := (isInfinitesimal_iff_lt.mp hw0_inf) (min 1 (ε ^ 2 / 32)) (lt_min one_pos (by positivity))
    rw [abs_of_nonneg (by rw [sub_nonneg, one_le_div hb_pos]; exact hw0_ge_b)] at hw_lt
    have hw_le1 : w0 / b - 1 < ofReal T (ε ^ 2 / 32) := lt_of_lt_of_le hw_lt ((ofReal_le_iff T).mpr (min_le_right _ _))
    rw [map_div₀, map_pow, map_ofNat] at hw_le1
    have hw_sub : w0 - b < (ofReal T ε ^ 2 / 32) * b := by rwa [div_sub_one hb_pos.ne', div_lt_iff₀ hb_pos] at hw_le1
    have hwb2 : w0 ^ 2 - b ^ 2 < (ofReal T ε ^ 2 / 8) * b ^ 2 := by nlinarith only [hw_sub, hw0_ge_b, hw0_o_b, hb_pos, hεT]
    have ha2b_le2 : b ≤ 2 * a ^ 2 := by
      have ha2b := (isInfinitesimal_iff_lt.mp ha2b_1) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at ha2b
      have := (le_div_iff₀ hb_pos).mp (show 1 / 2 ≤ a ^ 2 / b by linarith [(abs_le.mp ha2b.le).1]); linarith
    have hsq_c : cosU T ψ ^ 2 < (ofReal T ε * a) ^ 2 := by
      have h1 : (1 / 2 : T.carrier) * a ^ 2 * cosU T ψ ^ 2 ≤ w0 ^ 2 - b ^ 2 := by
        rw [← hdiff_sq]; exact mul_le_mul_of_nonneg_right ha2_sub (sq_nonneg _)
      have h2 : b ^ 2 ≤ 4 * a ^ 4 := by nlinarith only [ha2b_le2, hb_pos]
      have h3 : (1 / 2 : T.carrier) * a ^ 2 * cosU T ψ ^ 2 < (ofReal T ε ^ 2 / 2) * a ^ 4 := by nlinarith only [h1, hwb2, h2, hεT]
      have h4 : (ofReal T ε * a) ^ 2 = ofReal T ε ^ 2 * a ^ 2 := by ring
      rw [h4]; nlinarith only [h3, ha_pos]
    have hpos_r : 0 ≤ ofReal T ε * a := by positivity
    nlinarith only [hsq_c, sq_abs (cosU T ψ), abs_nonneg (cosU T ψ), hpos_r]
  obtain ⟨θ₁, hmax1, hstat1, hR1_le1⟩ := exists_global_max_supportTheta E₁ hE1_sub
  have hsup1_le1 : E₁.supportTheta θ₁ ≤ 1 := (aMax_le_one_of_subset_unitDisk hE1_sub).2 (cosU T θ₁, sinU T θ₁) (cosU_sq_add_sinU_sq T θ₁)
  have hgap1_nn : 0 ≤ 1 - E₁.supportTheta θ₁ := by linarith
  have hgap1_inf : IsInfinitesimal (1 - E₁.supportTheta θ₁) := by
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have h1 := (isInfinitesimal_iff_lt.mp hgap0_o_b.2) 1 one_pos
    rw [abs_div, abs_of_nonneg hgap0_nn, abs_of_pos hb_pos, map_one, div_lt_one hb_pos] at h1
    have h2 := (isInfinitesimal_iff_lt.mp hb_inf) ε hε; rw [abs_of_pos hb_pos] at h2
    rw [abs_of_nonneg hgap1_nn]; linarith [hmax1 0]
  set w1 := E₁.halfWidth (cosU T θ₁, sinU T θ₁)
  have hw1_ge_b : b ≤ w1 := by
    have hq : b ^ 2 ≤ E₁.quadForm (cosU T θ₁, sinU T θ₁) := by
      rw [hdec1 θ₁]; have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith only [hb_pos, hba]
      nlinarith only [cosU_sq_add_sinU_sq T (θ₁ - ψ), hb2, sq_nonneg (cosU T (θ₁ - ψ))]
    have := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos hb_pos] at this
  have hw1_inf : IsInfinitesimal (w1 / b - 1) := by
    rw [isInfinitesimal_iff_lt]; intro ε₀ hε₀
    rw [abs_of_nonneg (by rw [sub_nonneg, one_le_div hb_pos]; exact hw1_ge_b)]
    by_contra hge; push Not at hge
    set ε := min ε₀ 1
    have hε : 0 < ε := lt_min hε₀ one_pos
    have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
    have hε_le1 : ofReal T ε ≤ 1 := by have := (ofReal_le_iff T).mpr (min_le_right ε₀ 1); rwa [map_one] at this
    have hw1_ge : (1 + ofReal T ε) * b ≤ w1 := by
      have h1 : ofReal T ε ≤ w1 / b - 1 := le_trans ((ofReal_le_iff T).mpr (min_le_left _ _)) hge
      have := (le_div_iff₀ hb_pos).mp (show 1 + ofReal T ε ≤ w1 / b by linarith); linarith
    set s := |sinU T θ₁|
    have hs_nn : 0 ≤ s := abs_nonneg _
    have hlb_sq : (2 + ofReal T ε) * b * (w1 - b) ≤ w1 ^ 2 - b ^ 2 := by
      have h1 : (2 + ofReal T ε) * b ≤ w1 + b := by linarith only [hw1_ge]
      have h2 : 0 ≤ w1 - b := by linarith only [hw1_ge_b]
      nlinarith only [h1, h2]
    have hub_sq : w1 ^ 2 - b ^ 2 ≤ a ^ 2 * (s + |cosU T ψ|) ^ 2 := by
      have hq : w1 ^ 2 = a ^ 2 * cosU T (θ₁ - ψ) ^ 2 + b ^ 2 * sinU T (θ₁ - ψ) ^ 2 := by
        dsimp only [w1, halfWidth]; rw [sqrtU_sq T (quadForm_nonneg T E₁ _), hdec1 θ₁]
      have hcs1 : cosU T (θ₁ - ψ) ^ 2 + sinU T (θ₁ - ψ) ^ 2 = 1 := cosU_sq_add_sinU_sq T (θ₁ - ψ)
      have hsub_eq : w1 ^ 2 - b ^ 2 = (a ^ 2 - b ^ 2) * cosU T (θ₁ - ψ) ^ 2 := by linear_combination hq + b ^ 2 * hcs1
      have hcos_abs : |cosU T (θ₁ - ψ)| ≤ s + |cosU T ψ| := by
        rw [cosU_sub]
        have hc1 : |cosU T θ₁| ≤ 1 := by nlinarith [cosU_sq_add_sinU_sq T θ₁, sq_abs (cosU T θ₁)]
        have hs1 : |sinU T ψ| ≤ 1 := by nlinarith [cosU_sq_add_sinU_sq T ψ, sq_abs (sinU T ψ)]
        have h1 : |cosU T θ₁ * cosU T ψ| ≤ |cosU T ψ| := by rw [abs_mul]; nlinarith [abs_nonneg (cosU T ψ)]
        have h2 : |sinU T θ₁ * sinU T ψ| ≤ s := by rw [abs_mul]; nlinarith [hs_nn]
        linarith [abs_add_le (cosU T θ₁ * cosU T ψ) (sinU T θ₁ * sinU T ψ)]
      have hsq_le : cosU T (θ₁ - ψ) ^ 2 ≤ (s + |cosU T ψ|) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hcos_abs 2; rwa [sq_abs] at this
      have ha2_ge : b ^ 2 ≤ a ^ 2 := by nlinarith only [hba, hb_pos]
      nlinarith only [hsub_eq, hsq_le, ha2_ge, sq_nonneg b, sq_nonneg (cosU T (θ₁ - ψ))]
    have hcx_ge : 1 - ofReal T ε / 100 ≤ E₁.cx := by
      have hsup0 : E₁.supportTheta 0 = E₁.cx + w0 := by dsimp only [supportTheta, supportFn, w0]; rw [cosU_zero, sinU_zero]; ring
      have h1 := (isInfinitesimal_iff_lt.mp hgap0_o_b.2) 1 one_pos
      rw [abs_div, abs_of_nonneg hgap0_nn, abs_of_pos hb_pos, map_one, div_lt_one hb_pos] at h1
      have h2 := (isInfinitesimal_iff_lt.mp hb_inf) (ε / 300) (by positivity)
      rw [abs_of_pos hb_pos, map_div₀, map_ofNat] at h2
      linarith only [hsup0, h1, h2, hw0_o_b]
    have h1m_cos : (1 / 2 : T.carrier) * s ^ 2 ≤ 1 - cosU T θ₁ := by
      have hcs := cosU_sq_add_sinU_sq T θ₁
      have hc_le : cosU T θ₁ ≤ 1 := by nlinarith [hcs, sq_nonneg (sinU T θ₁)]
      have h1 : (1 - cosU T θ₁) * (1 + cosU T θ₁) = s ^ 2 := by rw [show s ^ 2 = sinU T θ₁ ^ 2 from sq_abs _]; linear_combination -hcs
      nlinarith only [h1, hc_le, sq_nonneg (cosU T θ₁)]
    have ha2b_ub : a ^ 2 ≤ (1 + ofReal T ε / 100) * b := by
      have h := (isInfinitesimal_iff_lt.mp ha2b_1) (ε / 100) (by positivity)
      rw [map_div₀, map_ofNat] at h
      have := (div_le_iff₀ hb_pos).mp (show a ^ 2 / b ≤ 1 + ofReal T ε / 100 by linarith [(abs_le.mp h.le).2]); linarith
    have ha2b_lb : (1 / 2 : T.carrier) * b ≤ a ^ 2 := by
      have h := (isInfinitesimal_iff_lt.mp ha2b_1) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h
      have := (le_div_iff₀ hb_pos).mp (show 1 / 2 ≤ a ^ 2 / b by linarith [(abs_le.mp h.le).1]); linarith
    have hgap0_sm : 1 - E₁.supportTheta 0 < (ofReal T ε ^ 2 / 400) * b := by
      have h := (isInfinitesimal_iff_lt.mp hgap0_o_b.2) (ε ^ 2 / 400) (by positivity)
      rwa [abs_div, abs_of_nonneg hgap0_nn, abs_of_pos hb_pos, div_lt_iff₀ hb_pos, map_div₀, map_pow, map_ofNat] at h
    have hw0_sm : w0 - b < (ofReal T ε ^ 2 / 400) * b := by
      have h := (isInfinitesimal_iff_lt.mp hw0_inf) (ε ^ 2 / 400) (by positivity)
      rw [abs_of_nonneg (by rw [sub_nonneg, one_le_div hb_pos]; exact hw0_ge_b), div_sub_one hb_pos.ne', div_lt_iff₀ hb_pos, map_div₀, map_pow, map_ofNat] at h
      exact h
    have hcy_sm : |E₁.cy| < (ofReal T ε ^ 2 / 128) * a := by
      have h := (isInfinitesimal_iff_lt.mp hcy_o_a.2) (ε ^ 2 / 128) (by positivity)
      rwa [abs_div, abs_of_pos ha_pos, div_lt_iff₀ ha_pos, map_div₀, map_pow, map_ofNat] at h
    have hcosψ_sm : |cosU T ψ| < (ofReal T ε ^ 2 / 128) * a := by
      have h := (isInfinitesimal_iff_lt.mp hcosψ_o_a.2) (ε ^ 2 / 128) (by positivity)
      rwa [abs_div, abs_of_pos ha_pos, div_lt_iff₀ ha_pos, map_div₀, map_pow, map_ofNat] at h
    have hw1_lb : (1 / 2 - ofReal T ε / 200) * s ^ 2 - |E₁.cy| * s - (ofReal T ε ^ 2 / 200) * b ≤ w1 - b := by
      have hsup0 : E₁.supportTheta 0 = E₁.cx + w0 := by dsimp only [supportTheta, supportFn, w0]; rw [cosU_zero, sinU_zero]; ring
      have hsup1 : E₁.supportTheta θ₁ = E₁.cx * cosU T θ₁ + E₁.cy * sinU T θ₁ + w1 := rfl
      have hge0 : E₁.supportTheta 0 ≤ E₁.supportTheta θ₁ := hmax1 0
      have hcy_s : E₁.cy * sinU T θ₁ ≤ |E₁.cy| * s := by have := le_abs_self (E₁.cy * sinU T θ₁); rwa [abs_mul] at this
      have hcx_pos : 0 < E₁.cx := by linarith only [hcx_ge, hε_le1]
      have h1 : E₁.cx * ((1 / 2 : T.carrier) * s ^ 2) ≤ E₁.cx * (1 - cosU T θ₁) := mul_le_mul_of_nonneg_left h1m_cos hcx_pos.le
      nlinarith only [hsup0, hsup1, hge0, hcy_s, h1, hcx_ge, hw0_ge_b, hgap0_sm, hw0_sm, sq_nonneg s, hb_pos, hεT]
    have hcomb : (2 + ofReal T ε) * b * ((1 / 2 - ofReal T ε / 200) * s ^ 2 - |E₁.cy| * s - (ofReal T ε ^ 2 / 200) * b) ≤
        a ^ 2 * (s + |cosU T ψ|) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left hw1_lb (by positivity)) (le_trans hlb_sq hub_sq)
    have hε2_le : ofReal T ε ^ 2 ≤ ofReal T ε := by nlinarith only [hεT, hε_le1]
    have ham1 : |E₁.cy| * s ≤ (ofReal T ε / 32) * s ^ 2 + (ofReal T ε ^ 2 / 128) * a ^ 2 := by
      have h1 : |E₁.cy| * s ≤ (ofReal T ε ^ 2 / 128) * a * s := mul_le_mul_of_nonneg_right hcy_sm.le hs_nn
      have hsq : 0 ≤ (ofReal T ε / 128) * (2 * s - ofReal T ε * a) ^ 2 := by positivity
      have hε3 : ofReal T ε ^ 3 ≤ ofReal T ε ^ 2 := by nlinarith only [hεT, hε_le1, sq_nonneg (ofReal T ε)]
      have has : 0 ≤ ofReal T ε ^ 2 * a * s := by positivity
      have h2 : (ofReal T ε ^ 2 / 128) * a * s ≤ (ofReal T ε / 32) * s ^ 2 + (ofReal T ε ^ 2 / 128) * a ^ 2 := by
        nlinarith only [hsq, hε3, sq_nonneg a, has]
      linarith only [h1, h2]
    have ham2 : 2 * s * |cosU T ψ| ≤ (ofReal T ε / 16) * s ^ 2 + (ofReal T ε ^ 2 / 64) * a ^ 2 := by
      have h1 : 2 * s * |cosU T ψ| ≤ (ofReal T ε ^ 2 / 64) * a * s := by
        have := mul_le_mul_of_nonneg_left hcosψ_sm.le (by positivity : (0 : T.carrier) ≤ 2 * s); linarith only [this]
      have hsq : 0 ≤ (ofReal T ε / 64) * (2 * s - ofReal T ε * a) ^ 2 := by positivity
      have hε3 : ofReal T ε ^ 3 ≤ ofReal T ε ^ 2 := by nlinarith only [hεT, hε_le1, sq_nonneg (ofReal T ε)]
      have has : 0 ≤ ofReal T ε ^ 2 * a * s := by positivity
      have h2 : (ofReal T ε ^ 2 / 64) * a * s ≤ (ofReal T ε / 16) * s ^ 2 + (ofReal T ε ^ 2 / 64) * a ^ 2 := by
        nlinarith only [hsq, hε3, sq_nonneg a, has]
      linarith only [h1, h2]
    have hcosψ_sq : |cosU T ψ| ^ 2 ≤ (ofReal T ε ^ 2 / 128) * a ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hcosψ_sm.le 2; rw [mul_pow] at h1
      have hε2_1 : ofReal T ε ^ 2 ≤ 1 := by nlinarith only [hεT, hε_le1]
      have hε4 : ofReal T ε ^ 4 ≤ ofReal T ε ^ 2 := by nlinarith only [hε2_1, sq_nonneg (ofReal T ε)]
      have h1' : (ofReal T ε ^ 2 / 128) ^ 2 * a ^ 2 ≤ (ofReal T ε ^ 2 / 128) * a ^ 2 := by
        have : (ofReal T ε ^ 2 / 128) ^ 2 = ofReal T ε ^ 4 / 16384 := by ring
        rw [this]; nlinarith only [hε4, sq_nonneg a, sq_nonneg (ofReal T ε)]
      linarith only [h1, h1']
    have hε2a_ub : ofReal T ε ^ 2 * a ^ 2 ≤ (101 / 100 : T.carrier) * ofReal T ε ^ 2 * b := by
      have h1 : a ^ 2 ≤ (101 / 100 : T.carrier) * b := by nlinarith only [ha2b_ub, hε_le1, hb_pos]
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg (ofReal T ε))
      linarith only [this, show ofReal T ε ^ 2 * ((101 / 100 : T.carrier) * b) = (101 / 100 : T.carrier) * ofReal T ε ^ 2 * b by ring]
    have hs_sq_tiny : s ^ 2 ≤ (ofReal T ε / 3) * b := by
      have hrhs : a ^ 2 * (s + |cosU T ψ|) ^ 2 ≤ (1 + ofReal T ε / 100) * b * ((1 + ofReal T ε / 16) * s ^ 2 + (ofReal T ε ^ 2 / 32) * a ^ 2) := by
        have h1 : (s + |cosU T ψ|) ^ 2 ≤ (1 + ofReal T ε / 16) * s ^ 2 + (ofReal T ε ^ 2 / 32) * a ^ 2 := by
          nlinarith only [ham2, hcosψ_sq, sq_nonneg s, sq_nonneg a, hεT]
        exact mul_le_mul ha2b_ub h1 (sq_nonneg _) (by positivity)
      have hlhs : (2 + ofReal T ε) * b * ((1 / 2 - ofReal T ε / 200 - ofReal T ε / 32) * s ^ 2 - (ofReal T ε ^ 2 / 128) * a ^ 2 - (ofReal T ε ^ 2 / 200) * b) ≤
          (2 + ofReal T ε) * b * ((1 / 2 - ofReal T ε / 200) * s ^ 2 - |E₁.cy| * s - (ofReal T ε ^ 2 / 200) * b) :=
        mul_le_mul_of_nonneg_left (by linarith only [ham1]) (by positivity)
      have h3 := le_trans hlhs (le_trans hcomb hrhs)
      have hcancel : (2 + ofReal T ε) * ((1 / 2 - ofReal T ε / 200 - ofReal T ε / 32) * s ^ 2 - (ofReal T ε ^ 2 / 128) * a ^ 2 - (ofReal T ε ^ 2 / 200) * b) ≤
          (1 + ofReal T ε / 100) * ((1 + ofReal T ε / 16) * s ^ 2 + (ofReal T ε ^ 2 / 32) * a ^ 2) := by
        nlinarith only [h3, hb_pos]
      have hεs2 : (1 / 4 : T.carrier) * ofReal T ε * s ^ 2 ≤
          ((2 + ofReal T ε) * (1 / 2 - ofReal T ε / 200 - ofReal T ε / 32) - (1 + ofReal T ε / 100) * (1 + ofReal T ε / 16)) * s ^ 2 := by
        have hcoef : (1 / 4 : T.carrier) * ofReal T ε ≤
            (2 + ofReal T ε) * (1 / 2 - ofReal T ε / 200 - ofReal T ε / 32) - (1 + ofReal T ε / 100) * (1 + ofReal T ε / 16) := by
          nlinarith only [hεT, hε_le1]
        exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg s)
      have h4 : (ofReal T ε / 4) * s ^ 2 ≤ (ofReal T ε ^ 2 / 12) * b := by
        have h3a : (2 + ofReal T ε) * (ofReal T ε ^ 2 / 128 * a ^ 2) ≤ (3 / 128 : T.carrier) * (ofReal T ε ^ 2 * a ^ 2) := by
          have : 0 ≤ ofReal T ε ^ 2 * a ^ 2 := by positivity
          nlinarith only [hε_le1, this]
        have h3b : (1 + ofReal T ε / 100) * (ofReal T ε ^ 2 / 32 * a ^ 2) ≤ (101 / 3200 : T.carrier) * (ofReal T ε ^ 2 * a ^ 2) := by
          have : 0 ≤ ofReal T ε ^ 2 * a ^ 2 := by positivity
          nlinarith only [hε_le1, this]
        have h3c : (2 + ofReal T ε) * (ofReal T ε ^ 2 / 200 * b) ≤ (3 / 200 : T.carrier) * (ofReal T ε ^ 2 * b) := by
          have : 0 ≤ ofReal T ε ^ 2 * b := by positivity
          nlinarith only [hε_le1, this]
        nlinarith only [hcancel, hεs2, h3a, h3b, h3c, hε2a_ub, sq_nonneg (ofReal T ε), hb_pos]
      nlinarith only [h4, hεT]
    have hcontra_ub : w1 ^ 2 - b ^ 2 ≤ ofReal T ε * b ^ 2 := by
      have h1 : (s + |cosU T ψ|) ^ 2 ≤ 2 * s ^ 2 + 2 * |cosU T ψ| ^ 2 := by nlinarith [sq_nonneg (s - |cosU T ψ|)]
      have h2 : (s + |cosU T ψ|) ^ 2 ≤ (7 / 10 : T.carrier) * ofReal T ε * b := by
        have hε2b : ofReal T ε ^ 2 * b ≤ ofReal T ε * b := by nlinarith only [hε2_le, hb_pos]
        nlinarith only [h1, hs_sq_tiny, hcosψ_sq, hε2a_ub, hε2b]
      have h3 := mul_le_mul ha2b_ub h2 (sq_nonneg _) (by positivity)
      have h4 : (1 + ofReal T ε / 100) * b * ((7 / 10 : T.carrier) * ofReal T ε * b) ≤ ofReal T ε * b ^ 2 := by
        have hεb2 : 0 ≤ ofReal T ε * b ^ 2 := by positivity
        nlinarith only [hε_le1, hεb2]
      linarith only [hub_sq, h3, h4]
    have hcontra_lb : 2 * ofReal T ε * b ^ 2 ≤ w1 ^ 2 - b ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hw1_ge 2
      have hε2b2 : 0 ≤ ofReal T ε ^ 2 * b ^ 2 := by positivity
      nlinarith only [hsq, hε2b2]
    have hpos_eb2 : 0 < ofReal T ε * b ^ 2 := by positivity
    linarith only [hcontra_ub, hcontra_lb, hpos_eb2]
  have hR1_inf : IsInfinitesimal (E₁.curvRadius θ₁ - 1) :=
    (lem_3_2_curv_pinch E₁ hE1_sub ha_inf θ₁ hmax1 hgap1_inf hstat1 hR1_le1).mpr ⟨ha2b_1, hw1_inf⟩
  exact ⟨θ₁, hmax1, hgap1_inf, hR1_inf⟩

set_option maxHeartbeats 800000 in
/-- Exact affine duality of curvature osculation: outer curvature osculation of `unitDisk T ⊆ E_hi`
(with `IsLittleO (unitDisk T).area E_hi.area`) implies `IsInnerCurvOsc (unitDisk T) E_hi`! -/
lemma isInnerCurvOsc_of_outer_curv_osc {T : UltraTree} (E_hi : ShapeEllipseU T)
    (hsub : (unitDisk T).toSet ⊆ E_hi.toSet)
    (harea : IsLittleO (unitDisk T).area E_hi.area)
    (θ_m : T.carrier) (hgap_m : IsInfinitesimal (E_hi.supportTheta θ_m - 1))
    (hstat_m : E_hi.supportDeriv1 θ_m = 0)
    (hR_m : IsInfinitesimal (E_hi.curvRadius θ_m - 1)) :
    IsInnerCurvOsc (unitDisk T) E_hi := by
  obtain ⟨E_aux, q11, q12, q21, q22, qx, qy, hdetQ, hunitQ, haux_eq, _, haMax_aux, ha2b_aux, _, _, _, _⟩ :=
    lem_3_1_osc_equiv E_hi hsub harea θ_m hgap_m hstat_m hR_m
  obtain ⟨_, _, haMax_eq, haMin_eq⟩ := aMax_aMin_eq_of_affineMap_unitDisk (unitDisk T) E_hi q11 q12 q21 q22 qx qy hdetQ hunitQ
  set E₀' := E_hi.northNorm (unitDisk T)
  have hE0'_sub : E₀'.toSet ⊆ unitDisk2DU T := by
    rw [← unitDisk_toSet, ← northNorm_self_eq_unitDisk E_hi]; dsimp only [E₀', northNorm]
    rw [affineMap_subset_iff]; exact hsub
  have haMax_inf : IsInfinitesimal E₀'.aMax := by rwa [← haMax_eq, ← haux_eq]
  have ha2b_inf : IsInfinitesimal (E₀'.aMax ^ 2 / E₀'.aMin - 1) := by rwa [← haMax_eq, ← haMin_eq, ← haux_eq]
  set m11 := sqrtU T (E_hi.s22 / E_hi.det)
  set m12 := -E_hi.s12 / sqrtU T (E_hi.s22 * E_hi.det)
  set m22 := 1 / sqrtU T E_hi.s22
  have hs22 : 0 < E_hi.s22 := E_hi.s22_pos
  have hdet : 0 < E_hi.det := E_hi.det_pos
  have hm11_sq : m11 ^ 2 = E_hi.s22 / E_hi.det := sqrtU_sq T (div_nonneg hs22.le hdet.le)
  have hm22_sq : m22 ^ 2 = 1 / E_hi.s22 := by
    dsimp only [m22]; rw [div_pow, one_pow, sqrtU_sq T hs22.le]
  have hm12_sq : m12 ^ 2 = E_hi.s12 ^ 2 / (E_hi.s22 * E_hi.det) := by
    dsimp only [m12]; rw [div_pow, neg_sq, sqrtU_sq T (mul_nonneg hs22.le hdet.le)]
  have hm11_m12 : m11 * m12 = -E_hi.s12 / E_hi.det := by
    have hp1 : 0 < sqrtU T (E_hi.s22 / E_hi.det) := sqrtU_pos T (div_pos hs22 hdet)
    have hp2 : 0 < sqrtU T (E_hi.s22 * E_hi.det) := sqrtU_pos T (mul_pos hs22 hdet)
    have hrat : sqrtU T (E_hi.s22 / E_hi.det) / sqrtU T (E_hi.s22 * E_hi.det) = 1 / E_hi.det := by
      rw [div_eq_div_iff hp2.ne' hdet.ne', one_mul]
      have hsq : (sqrtU T (E_hi.s22 / E_hi.det) * E_hi.det) ^ 2 = E_hi.s22 * E_hi.det := by
        rw [mul_pow, sqrtU_sq T (div_nonneg hs22.le hdet.le)]; field_simp [hdet.ne']
      nlinarith only [hsq, sqrtU_sq T (mul_nonneg hs22.le hdet.le), mul_nonneg hp1.le hdet.le, hp2]
    dsimp only [m11, m12]
    have halg : sqrtU T (E_hi.s22 / E_hi.det) * (-E_hi.s12 / sqrtU T (E_hi.s22 * E_hi.det)) =
        -E_hi.s12 * (sqrtU T (E_hi.s22 / E_hi.det) / sqrtU T (E_hi.s22 * E_hi.det)) := by ring
    rw [halg, hrat]; ring
  have hm12_m22 : m12 ^ 2 + m22 ^ 2 = E_hi.s11 / E_hi.det := by
    rw [hm12_sq, hm22_sq]; field_simp [hs22.ne', hdet.ne']
    have hd : E_hi.s11 * E_hi.s22 - E_hi.s12 ^ 2 = E_hi.det := rfl
    linear_combination -hd
  set u1 := cosU T θ_m; set u2 := sinU T θ_m
  have hu12 : u1 ^ 2 + u2 ^ 2 = 1 := cosU_sq_add_sinU_sq T θ_m
  set w_hi := E_hi.halfWidth (u1, u2)
  have hw_pos : 0 < w_hi := sqrtU_pos T (quadForm_pos T E_hi (by rw [hu12]; exact one_ne_zero))
  have hw_sq : w_hi ^ 2 = E_hi.s11 * u1 ^ 2 + 2 * E_hi.s12 * u1 * u2 + E_hi.s22 * u2 ^ 2 :=
    sqrtU_sq T (quadForm_nonneg T E_hi (u1, u2))
  set z1 := E_hi.s11 * u1 + E_hi.s12 * u2
  set z2 := E_hi.s12 * u1 + E_hi.s22 * u2
  set v : T.carrier × T.carrier := ((m11 * z1 + m12 * z2) / w_hi, (m22 * z2) / w_hi)
  have hv_unit : v.1 ^ 2 + v.2 ^ 2 = 1 := by
    dsimp only [v]; rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_pos hw_pos 2).ne']
    have hexp : (m11 * z1 + m12 * z2) ^ 2 + (m22 * z2) ^ 2 =
        m11 ^ 2 * z1 ^ 2 + 2 * (m11 * m12) * z1 * z2 + (m12 ^ 2 + m22 ^ 2) * z2 ^ 2 := by ring
    rw [hexp, hm11_sq, hm11_m12, hm12_m22, hw_sq]; dsimp only [z1, z2]
    have hd : E_hi.s11 * E_hi.s22 - E_hi.s12 ^ 2 = E_hi.det := rfl
    field_simp [hdet.ne']
    linear_combination (E_hi.s11 * u1 ^ 2 + 2 * E_hi.s12 * u1 * u2 + E_hi.s22 * u2 ^ 2) * hd
  have hE0'_s : E₀'.s11 = m11 ^ 2 + m12 ^ 2 ∧ E₀'.s12 = m12 * m22 ∧ E₀'.s22 = m22 ^ 2 ∧
      E₀'.cx = -(m11 * E_hi.cx + m12 * E_hi.cy) ∧ E₀'.cy = -(m22 * E_hi.cy) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (dsimp only [E₀', northNorm, affineMap, unitDisk, m11, m12, m22]; ring)
  have hE0'_q : E₀'.quadForm v = 1 / w_hi ^ 2 := by
    dsimp only [quadForm, v]; rw [hE0'_s.1, hE0'_s.2.1, hE0'_s.2.2.1]
    have hexp : (m11 ^ 2 + m12 ^ 2) * ((m11 * z1 + m12 * z2) / w_hi) ^ 2 +
        2 * (m12 * m22) * ((m11 * z1 + m12 * z2) / w_hi) * (m22 * z2 / w_hi) +
        m22 ^ 2 * (m22 * z2 / w_hi) ^ 2 =
        ((m11 ^ 2 * z1 + (m11 * m12) * z2) ^ 2 + ((m11 * m12) * z1 + (m12 ^ 2 + m22 ^ 2) * z2) ^ 2) / w_hi ^ 2 := by
      field_simp [hw_pos.ne']; ring
    rw [hexp, hm11_sq, hm11_m12, hm12_m22]; dsimp only [z1, z2]
    have hd : E_hi.s11 * E_hi.s22 - E_hi.s12 ^ 2 = E_hi.det := rfl
    have h1 : E_hi.s22 / E_hi.det * (E_hi.s11 * u1 + E_hi.s12 * u2) + -E_hi.s12 / E_hi.det * (E_hi.s12 * u1 + E_hi.s22 * u2) = u1 := by
      field_simp [hdet.ne']; linear_combination u1 * hd
    have h2 : -E_hi.s12 / E_hi.det * (E_hi.s11 * u1 + E_hi.s12 * u2) + E_hi.s11 / E_hi.det * (E_hi.s12 * u1 + E_hi.s22 * u2) = u2 := by
      field_simp [hdet.ne']; linear_combination u2 * hd
    rw [h1, h2, hu12]
  have hE0'_w : E₀'.halfWidth v = 1 / w_hi := by
    dsimp only [halfWidth]; rw [hE0'_q]
    have h1 : 1 / w_hi ^ 2 = (1 / w_hi) ^ 2 := by ring
    rw [h1, sqrtU_sq_eq_abs, abs_of_pos (one_div_pos.mpr hw_pos)]
  have hE0'_det : E₀'.det = 1 / E_hi.det := by
    dsimp only [ShapeEllipseU.det]; rw [hE0'_s.1, hE0'_s.2.1, hE0'_s.2.2.1]
    have : (m11 ^ 2 + m12 ^ 2) * m22 ^ 2 - (m12 * m22) ^ 2 = m11 ^ 2 * m22 ^ 2 := by ring
    rw [this, hm11_sq, hm22_sq]
    have hd : E_hi.s22 * E_hi.s11 - E_hi.s12 ^ 2 = E_hi.det := by dsimp only [ShapeEllipseU.det]; ring
    field_simp [hs22.ne', hdet.ne']; rw [hd, div_self hdet.ne']
  have hE0'_sup : 1 - E₀'.supportFn v = (E_hi.supportTheta θ_m - 1) / w_hi := by
    dsimp only [supportFn, supportTheta]; rw [hE0'_w, hE0'_s.2.2.2.1, hE0'_s.2.2.2.2]; dsimp only [v]
    have hdot : -(m11 * E_hi.cx + m12 * E_hi.cy) * ((m11 * z1 + m12 * z2) / w_hi) +
        -(m22 * E_hi.cy) * (m22 * z2 / w_hi) =
        -(E_hi.cx * (m11 ^ 2 * z1 + (m11 * m12) * z2) + E_hi.cy * ((m11 * m12) * z1 + (m12 ^ 2 + m22 ^ 2) * z2)) / w_hi := by
      field_simp [hw_pos.ne']; ring
    rw [hdot, hm11_sq, hm11_m12, hm12_m22]; dsimp only [z1, z2]
    have hd : E_hi.s11 * E_hi.s22 - E_hi.s12 ^ 2 = E_hi.det := rfl
    have h1 : E_hi.s22 / E_hi.det * (E_hi.s11 * u1 + E_hi.s12 * u2) + -E_hi.s12 / E_hi.det * (E_hi.s12 * u1 + E_hi.s22 * u2) = u1 := by
      field_simp [hdet.ne']; linear_combination u1 * hd
    have h2 : -E_hi.s12 / E_hi.det * (E_hi.s11 * u1 + E_hi.s12 * u2) + E_hi.s11 / E_hi.det * (E_hi.s12 * u1 + E_hi.s22 * u2) = u2 := by
      field_simp [hdet.ne']; linear_combination u2 * hd
    rw [h1, h2]; change 1 - (-(E_hi.cx * u1 + E_hi.cy * u2) / w_hi + 1 / w_hi) = (E_hi.cx * u1 + E_hi.cy * u2 + w_hi - 1) / w_hi
    field_simp [hw_pos.ne']; ring
  obtain ⟨θ_v, hcv, hsv⟩ := exists_cosU_sinU T v hv_unit
  set E₁ := E₀'.rotate (-θ_v)
  have hE1_sub : E₁.toSet ⊆ unitDisk2DU T := by
    have hru : ((unitDisk T).rotate (-θ_v)).toSet = unitDisk2DU T := by
      simpa [rotNP, neg_neg] using rotNP_unitDisk (T := T) θ_v
    rw [← hru]; exact (rotate_subset_iff _ _ _).mpr (by rwa [unitDisk_toSet])
  have hE1_sup : ∀ θ : T.carrier, E₁.supportTheta θ = E₀'.supportTheta (θ + θ_v) := fun θ => by
    dsimp only [E₁]; rw [rotate_supportTheta]; congr 1; ring
  have hE1_curv : ∀ θ : T.carrier, E₁.curvRadius θ = E₀'.curvRadius (θ + θ_v) := fun θ => by
    dsimp only [E₁]; rw [curvRadius_rotate]; congr 1; ring
  have hE1_a : E₁.aMax = E₀'.aMax ∧ E₁.aMin = E₀'.aMin := by
    have hru : (unitDisk T).rotate (-θ_v) = unitDisk T := by
      apply ShapeEllipseU.ext <;> simp [rotate, affineMap, unitDisk]
      · exact cosU_sq_add_sinU_sq T (-θ_v)
      · ring
      · linarith [cosU_sq_add_sinU_sq T (-θ_v)]
    have h1 := aMax_aMin_eq_of_affineMap_unitDisk E₀' (unitDisk T) _ _ _ _ _ _ _ hru
    have hu : (unitDisk T).northNorm E₀' = E₀' := by
      apply ShapeEllipseU.ext <;> simp [northNorm, unitDisk, affineMap, ShapeEllipseU.det, sqrtU_one]
    rw [hu] at h1; exact ⟨h1.2.2.1, h1.2.2.2⟩
  have ha_inf : IsInfinitesimal E₁.aMax := by rw [hE1_a.1]; exact haMax_inf
  have ha2b_1 : IsInfinitesimal (E₁.aMax ^ 2 / E₁.aMin - 1) := by rw [hE1_a.1, hE1_a.2]; exact ha2b_inf
  have hR0_eq : E₁.curvRadius 0 = 1 / E_hi.curvRadius θ_m := by
    rw [hE1_curv, zero_add]; dsimp only [curvRadius]; rw [hE0'_det, hcv, hsv, hE0'_w]
    change (1 / E_hi.det) / (1 / w_hi) ^ 3 = 1 / (E_hi.det / w_hi ^ 3)
    field_simp [hdet.ne', hw_pos.ne']
  have hR0_inf : IsInfinitesimal (E₁.curvRadius 0 - 1) := by
    rw [hR0_eq]
    have hRm_ge : (1 / 2 : T.carrier) ≤ E_hi.curvRadius θ_m := by
      have h := (isInfinitesimal_iff_lt.mp hR_m) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
    have hRm_pos : 0 < E_hi.curvRadius θ_m := by linarith
    have heq : 1 / E_hi.curvRadius θ_m - 1 = -(E_hi.curvRadius θ_m - 1) * (E_hi.curvRadius θ_m)⁻¹ := by
      field_simp [hRm_pos.ne']; ring
    rw [heq]; exact hR_m.neg.mul_finite ⟨2, by
      rw [abs_of_pos (inv_pos.mpr hRm_pos), map_ofNat, inv_le_comm₀ hRm_pos two_pos]; simpa only [one_div] using hRm_ge⟩
  set w0 := E₁.halfWidth (1, 0)
  have hw0_pos : 0 < w0 := sqrtU_pos T (quadForm_pos T E₁ (by norm_num))
  have hb_pos : 0 < E₁.aMin := aMin_pos T E₁
  have hw0_ge_b : E₁.aMin ≤ w0 := by
    obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp E₁
    have hq : E₁.aMin ^ 2 ≤ E₁.quadForm (1, 0) := by
      have h0 := hdec 0; rw [cosU_zero, sinU_zero] at h0; rw [h0]
      have hb2 : E₁.aMin ^ 2 ≤ E₁.aMax ^ 2 := by nlinarith only [hb_pos, aMin_le_aMax T E₁]
      nlinarith only [cosU_sq_add_sinU_sq T (0 - ψ), hb2, sq_nonneg (cosU T (0 - ψ))]
    have := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos hb_pos] at this
  have hw0_inf : IsInfinitesimal (w0 / E₁.aMin - 1) := by
    have hR0_f : E₁.curvRadius 0 = (E₁.aMax ^ 2 / E₁.aMin) * (E₁.aMin / w0) ^ 3 := by
      rw [curvRadius_eq_principal]
      change (E₁.aMax * E₁.aMin) ^ 2 / (E₁.halfWidth (cosU T 0, sinU T 0)) ^ 3 = _
      rw [cosU_zero, sinU_zero]; change (E₁.aMax * E₁.aMin) ^ 2 / w0 ^ 3 = _
      field_simp [hb_pos.ne', hw0_pos.ne']
    rw [isInfinitesimal_iff_lt]; intro ε hε
    rw [abs_of_nonneg (by rw [sub_nonneg, one_le_div hb_pos]; exact hw0_ge_b)]
    by_contra hge; push Not at hge
    set δ := min ε 1
    have hδ : 0 < δ := lt_min hε one_pos
    have hδ_le : ofReal T δ ≤ w0 / E₁.aMin - 1 := le_trans ((ofReal_le_iff T).mpr (min_le_left _ _)) hge
    have hwb : 1 + ofReal T δ ≤ w0 / E₁.aMin := by linarith
    have hδT : (0 : T.carrier) < ofReal T δ := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hδ
    have hbw : E₁.aMin / w0 ≤ (1 + ofReal T δ)⁻¹ := by
      rw [div_le_iff₀ hw0_pos]
      have h1 : (1 + ofReal T δ) * E₁.aMin ≤ w0 := (le_div_iff₀ hb_pos).mp hwb
      have := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr (by linarith : (0 : T.carrier) < 1 + ofReal T δ)).le
      rwa [← mul_assoc, inv_mul_cancel₀ (by linarith : (1 : T.carrier) + ofReal T δ ≠ 0), one_mul] at this
    have hbw3 : (E₁.aMin / w0) ^ 3 ≤ ((1 + ofReal T δ)⁻¹) ^ 3 := pow_le_pow_left₀ (div_nonneg hb_pos.le hw0_pos.le) hbw 3
    have h1 := (isInfinitesimal_iff_lt.mp ha2b_1) (δ / 4) (by positivity)
    have h2 := (isInfinitesimal_iff_lt.mp hR0_inf) (δ / 4) (by positivity)
    rw [map_div₀, map_ofNat] at h1 h2
    have ha2b_le : E₁.aMax ^ 2 / E₁.aMin ≤ 1 + ofReal T δ / 4 := by linarith [(abs_le.mp h1.le).2]
    have hR0_ge : 1 - ofReal T δ / 4 ≤ (E₁.aMax ^ 2 / E₁.aMin) * (E₁.aMin / w0) ^ 3 := by rw [← hR0_f]; linarith [(abs_le.mp h2.le).1]
    have hmul : (E₁.aMax ^ 2 / E₁.aMin) * (E₁.aMin / w0) ^ 3 ≤ (1 + ofReal T δ / 4) * ((1 + ofReal T δ)⁻¹) ^ 3 :=
      mul_le_mul ha2b_le hbw3 (pow_nonneg (div_nonneg hb_pos.le hw0_pos.le) 3) (by linarith)
    have hprod : (1 - ofReal T δ / 4) * (1 + ofReal T δ) ^ 3 ≤ 1 + ofReal T δ / 4 := by
      have hpos3 : (0 : T.carrier) < (1 + ofReal T δ) ^ 3 := pow_pos (by linarith) 3
      have := mul_le_mul_of_nonneg_right (le_trans hR0_ge hmul) hpos3.le
      rwa [mul_assoc, ← mul_pow, inv_mul_cancel₀ (by linarith : (1 : T.carrier) + ofReal T δ ≠ 0), one_pow, mul_one] at this
    have hexp : (1 - ofReal T δ / 4) * (1 + ofReal T δ) ^ 3 =
        1 + (11 / 4 : T.carrier) * ofReal T δ + (9 / 4 : T.carrier) * ofReal T δ ^ 2 +
        (1 / 4 : T.carrier) * ofReal T δ ^ 3 - (1 / 4 : T.carrier) * ofReal T δ ^ 4 := by ring
    have hδ_le1 : ofReal T δ ≤ 1 := by have := (ofReal_le_iff T).mpr (min_le_right ε 1); rwa [map_one] at this
    have hδ2_1 : ofReal T δ ^ 2 ≤ 1 := by nlinarith only [hδT, hδ_le1]
    have hδ4 : ofReal T δ ^ 4 ≤ ofReal T δ ^ 2 := by nlinarith only [hδ2_1, sq_nonneg (ofReal T δ)]
    have hδ3 : 0 ≤ ofReal T δ ^ 3 := pow_nonneg hδT.le 3
    rw [hexp] at hprod; linarith only [hprod, hδT, hδ4, hδ3, sq_nonneg (ofReal T δ)]
  have hw0_o_b : w0 ≤ 2 * E₁.aMin := by
    have h := (isInfinitesimal_iff_lt.mp hw0_inf) 1 one_pos; rw [map_one] at h
    have := (div_le_iff₀ hb_pos).mp (show w0 / E₁.aMin ≤ 2 by linarith [(abs_le.mp h.le).2]); linarith
  have hgap0_eq : 1 - E₁.supportTheta 0 = (E_hi.supportTheta θ_m - 1) * w0 := by
    have hw0_inv : w0 = 1 / w_hi := by
      have hq : E₁.quadForm (1, 0) = E₀'.quadForm v := by
        dsimp only [E₁, rotate, affineMap, quadForm]; rw [cosU_neg, sinU_neg, hcv, hsv]; ring
      dsimp only [w0, halfWidth]; rw [hq]; exact hE0'_w
    rw [hE1_sup, zero_add]; change 1 - E₀'.supportFn (cosU T θ_v, sinU T θ_v) = _
    rw [hcv, hsv, hE0'_sup, hw0_inv]; ring
  have hgap0_o_b : IsLittleO (1 - E₁.supportTheta 0) E₁.aMin := by
    rw [hgap0_eq]; refine ⟨hb_pos.ne', ?_⟩
    have heq : (E_hi.supportTheta θ_m - 1) * w0 / E₁.aMin = (E_hi.supportTheta θ_m - 1) * (w0 / E₁.aMin) := by ring
    rw [heq]; exact hgap_m.mul_finite ⟨2, by rw [abs_of_pos (div_pos hw0_pos hb_pos), map_ofNat, div_le_iff₀ hb_pos]; linarith⟩
  obtain ⟨θ₁, hmax1, hgap1_inf, hR1_inf⟩ :=
    inner_curv_osc_of_aligned_horocycle E₁ hE1_sub ha_inf ha2b_1 hw0_inf hgap0_o_b
  dsimp only [IsInnerCurvOsc]
  refine ⟨θ₁ + θ_v, fun θ => ?_, ?_, ?_⟩
  · have h1 := hmax1 (θ - θ_v); rw [hE1_sup, hE1_sup, sub_add_cancel] at h1; exact h1
  · rwa [← hE1_sup θ₁]
  · rwa [← hE1_curv θ₁]

/-! ### Part 3: Two-Arc Wedge Contradiction (`wedge_five_witness_two_arcs`) -/

/-- Two-arc generalization of `wedge_five_witness_contradiction`:
allows `hquad_lo` (and join witnesses `J1, J2`) on a sub-arc `I_lo` while `hquad_hi` (and meet
witnesses `M1, M2`) hold on `I_hi`, with the bridge witness `ψB` lying in `I_lo ∩ I_hi`! -/
theorem wedge_five_witness_two_arcs {T : UltraTree}
    {Em Eu Ew Ey Ez Ew_lo Em_hi : ShapeEllipseU T}
    {η : T.carrier} (hη0 : 0 ≤ η) (hη_inf : IsInfinitesimal η)
    (hmu : Em.toSet ⊆ Eu.toSet) (huw : Eu.toSet ⊆ Ew.toSet)
    (hyw : Ey.toSet ⊆ Ew.toSet) (hmz : Em.toSet ⊆ Ez.toSet)
    (hwB : Ew.toSet ⊆ unitDisk2DU T) (hzB : Ez.toSet ⊆ unitDisk2DU T)
    (hnm : Em.nearDisk η) (hnu : Eu.nearDisk η) (hnw : Ew.nearDisk η)
    (hny : Ey.nearDisk η) (hnz : Ez.nearDisk η)
    {I_lo I_hi : T.carrier → Prop} {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    {θ_lo θ_hi : T.carrier}
    (hquad_lo : ∀ θ, I_lo θ → ofReal T c_lo * (θ - θ_lo) ^ 2 ≤ Ew.supportTheta θ - Ew_lo.supportTheta θ)
    (hquad_hi : ∀ θ, I_hi θ → ofReal T c_hi * (θ - θ_hi) ^ 2 ≤ Em_hi.supportTheta θ - Em.supportTheta θ)
    (hwit_J1 : ∃ θ, I_lo θ ∧ Ey.supportTheta θ < Em.supportTheta θ ∧ Ey.supportTheta θ < Ew_lo.supportTheta θ)
    (hwit_J2 : ∃ θ, I_lo θ ∧ Eu.supportTheta θ < Ey.supportTheta θ ∧ Eu.supportTheta θ < Ew_lo.supportTheta θ)
    (hwit_M1 : ∃ θ, I_hi θ ∧ Ew.supportTheta θ < Ez.supportTheta θ ∧ Em_hi.supportTheta θ < Ez.supportTheta θ)
    (hwit_M2 : ∃ θ, I_hi θ ∧ Ez.supportTheta θ < Eu.supportTheta θ ∧ Em_hi.supportTheta θ < Eu.supportTheta θ)
    (hwit_B : ∃ θ, I_lo θ ∧ I_hi θ ∧ Em_hi.supportTheta θ < Ew_lo.supportTheta θ) :
    False := by
  have hη20 : η ≤ (1 / 20 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hη_inf) (1 / 20) (by norm_num)
    rw [abs_of_nonneg hη0, map_div₀, map_one, map_ofNat] at h; exact h.le
  set c_star_r : ℝ := min c_lo c_hi
  have hc_star_r : 0 < c_star_r := lt_min hc_lo hc_hi
  set c_star : T.carrier := ofReal T c_star_r
  have hc_star : 0 < c_star := by rw [← map_zero (ofReal T), ofReal_lt_iff]; exact hc_star_r
  have hq_lo : ∀ θ, I_lo θ → c_star * (θ - θ_lo) ^ 2 ≤ Ew.supportTheta θ - Ew_lo.supportTheta θ := fun θ hI =>
    le_trans (mul_le_mul_of_nonneg_right ((ofReal_le_iff T).2 (min_le_left _ _)) (sq_nonneg _)) (hquad_lo θ hI)
  have hq_hi : ∀ θ, I_hi θ → c_star * (θ - θ_hi) ^ 2 ≤ Em_hi.supportTheta θ - Em.supportTheta θ := fun θ hI =>
    le_trans (mul_le_mul_of_nonneg_right ((ofReal_le_iff T).2 (min_le_right _ _)) (sq_nonneg _)) (hquad_hi θ hI)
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
  set r : T.carrier := sqrtU T (5 * η / c_star)
  have hr_nn : 0 ≤ r := sqrtU_nonneg T _
  have hr_lt : r < (1 / 100 : T.carrier) := by
    have hbound : 5 * η / c_star < (1 / 10000 : T.carrier) := by
      have hη_lt := (isInfinitesimal_iff_lt.mp hη_inf) (c_star_r / 50000) (by positivity)
      rw [abs_of_nonneg hη0, map_div₀, map_ofNat] at hη_lt
      rw [div_lt_iff₀ hc_star]; linarith
    have hsq : r ^ 2 < (1 / 100 : T.carrier) ^ 2 := by
      rw [sqrtU_sq T (div_nonneg (by linarith) hc_star.le)]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  obtain ⟨αJ, hαJI, hαJ1, hαJ2⟩ := hwit_J1
  obtain ⟨γJ, hγJI, hγJ1, hγJ2⟩ := hwit_J2
  have hJ1 := support_wedge_step hη0 hc_star hFnn hH1Jnn hFlip hH1Jlip
    (by simp only [F, H1J]; linarith) (lt_of_le_of_lt (hq_lo αJ hαJI) (by simp only [H1J]; linarith))
  have hJ2 := support_wedge_step hη0 hc_star hH1Jnn hH2nn hH1Jlip hH2lip
    (by simp only [H1J, H2]; linarith) (lt_of_le_of_lt (hq_lo γJ hγJI) (by simp only [H2]; linarith))
  have hJ_comb : (1 - r) ^ 2 * sqrtU T (F θ_lo) ≤ (1 + r) ^ 2 * sqrtU T (H2 θ_lo) := by
    have h1 := mul_le_mul_of_nonneg_left hJ1 (by linarith : (0 : T.carrier) ≤ 1 - r)
    have h2 := mul_le_mul_of_nonneg_left hJ2 (by linarith : (0 : T.carrier) ≤ 1 + r)
    nlinarith only [h1, h2]
  obtain ⟨αM, hαMI, hαM1, hαM2⟩ := hwit_M1
  obtain ⟨γM, hγMI, hγM1, hγM2⟩ := hwit_M2
  have hM1 := support_wedge_step hη0 hc_star hFnn hH1Mnn hFlip hH1Mlip
    (by simp only [F, H1M]; linarith) (lt_of_le_of_lt (hq_hi αM hαMI) (by simp only [H1M]; linarith))
  have hM2 := support_wedge_step hη0 hc_star hH1Mnn hPnn hH1Mlip hPlip
    (by simp only [H1M, P]; linarith) (lt_of_le_of_lt (hq_hi γM hγMI) (by simp only [P]; linarith))
  have hM_comb : (1 - r) ^ 2 * sqrtU T (F θ_hi) ≤ (1 + r) ^ 2 * sqrtU T (P θ_hi) := by
    have h1 := mul_le_mul_of_nonneg_left hM1 (by linarith : (0 : T.carrier) ≤ 1 - r)
    have h2 := mul_le_mul_of_nonneg_left hM2 (by linarith : (0 : T.carrier) ≤ 1 + r)
    nlinarith only [h1, h2]
  obtain ⟨ψB, hψBI_lo, hψBI_hi, hψB⟩ := hwit_B
  have hB_sum : c_star * (ψB - θ_lo) ^ 2 + c_star * (ψB - θ_hi) ^ 2 < F ψB := by
    have h1 := hq_lo ψB hψBI_lo; have h2 := hq_hi ψB hψBI_hi; simp only [F]; linarith
  have hFψ_pos : 0 < F ψB := by nlinarith [mul_nonneg hc_star.le (sq_nonneg (ψB - θ_lo)), mul_nonneg hc_star.le (sq_nonneg (ψB - θ_hi))]
  have hsqFψ_pos : 0 < sqrtU T (F ψB) := sqrtU_pos T hFψ_pos
  have hdist_lo : |ψB - θ_lo| ≤ sqrtU T (F ψB) / sqrtU T c_star := by
    have h1 : (ψB - θ_lo) ^ 2 ≤ F ψB / c_star := by
      rw [le_div_iff₀ hc_star]; linarith [mul_nonneg hc_star.le (sq_nonneg (ψB - θ_hi))]
    have h2 := sqrtU_le_sqrtU T h1; rwa [sqrtU_sq_eq_abs, sqrtU_div T hFψ_pos.le] at h2
  have hdist_hi : |ψB - θ_hi| ≤ sqrtU T (F ψB) / sqrtU T c_star := by
    have h1 : (ψB - θ_hi) ^ 2 ≤ F ψB / c_star := by
      rw [le_div_iff₀ hc_star]; linarith [mul_nonneg hc_star.le (sq_nonneg (ψB - θ_lo))]
    have h2 := sqrtU_le_sqrtU T h1; rwa [sqrtU_sq_eq_abs, sqrtU_div T hFψ_pos.le] at h2
  have hr_eq : r = sqrtU T (5 * η) / sqrtU T c_star := sqrtU_div T (by linarith)
  have h5_dist_lo : sqrtU T (5 * η) * |ψB - θ_lo| ≤ r * sqrtU T (F ψB) := by
    calc sqrtU T (5 * η) * |ψB - θ_lo|
        ≤ sqrtU T (5 * η) * (sqrtU T (F ψB) / sqrtU T c_star) := mul_le_mul_of_nonneg_left hdist_lo (sqrtU_nonneg T _)
      _ = (sqrtU T (5 * η) / sqrtU T c_star) * sqrtU T (F ψB) := by ring
      _ = r * sqrtU T (F ψB) := by rw [← hr_eq]
  have h5_dist_hi : sqrtU T (5 * η) * |ψB - θ_hi| ≤ r * sqrtU T (F ψB) := by
    calc sqrtU T (5 * η) * |ψB - θ_hi|
        ≤ sqrtU T (5 * η) * (sqrtU T (F ψB) / sqrtU T c_star) := mul_le_mul_of_nonneg_left hdist_hi (sqrtU_nonneg T _)
      _ = (sqrtU T (5 * η) / sqrtU T c_star) * sqrtU T (F ψB) := by ring
      _ = r * sqrtU T (F ψB) := by rw [← hr_eq]
  have hF_hi_lb : (1 - r) * sqrtU T (F ψB) ≤ sqrtU T (F θ_hi) := by
    have h := (abs_sub_le_iff.mp (hFlip θ_hi ψB)).1; linarith
  have hF_lo_ub : sqrtU T (F θ_lo) ≤ (1 + r) * sqrtU T (F ψB) := by
    have h := (abs_sub_le_iff.mp (hFlip ψB θ_lo)).1; rw [abs_sub_comm] at h; linarith
  have h1r : (99 / 100 : T.carrier) ^ 2 ≤ (1 - r) ^ 2 := by nlinarith only [hr_nn, hr_lt]
  have h2r : (1 + r) ^ 2 ≤ (101 / 100 : T.carrier) ^ 2 := by nlinarith only [hr_nn, hr_lt]
  have hP_hi_lb : (3 / 4 : T.carrier) * sqrtU T (F ψB) ≤ sqrtU T (P θ_hi) := by
    have h3 : (99 / 100 : T.carrier) * sqrtU T (F ψB) ≤ sqrtU T (F θ_hi) := by nlinarith only [hF_hi_lb, hr_lt, hsqFψ_pos]
    have h4 : (99 / 100 : T.carrier) ^ 3 * sqrtU T (F ψB) ≤ (1 + r) ^ 2 * sqrtU T (P θ_hi) := by
      nlinarith only [hM_comb, h1r, h3, sqrtU_nonneg T (F θ_hi)]
    nlinarith only [h4, h2r, sqrtU_nonneg T (P θ_hi), hsqFψ_pos]
  have hP_lo_ub : sqrtU T (P θ_lo) ≤ (1 / 2 : T.carrier) * sqrtU T (F ψB) := by
    have hPFH : P θ_lo = F θ_lo - H2 θ_lo := by simp only [P, F, H2]; ring
    have hH2_lb : (95 / 100 : T.carrier) * sqrtU T (F θ_lo) ≤ sqrtU T (H2 θ_lo) := by
      nlinarith only [hJ_comb, h1r, h2r, sqrtU_nonneg T (F θ_lo), sqrtU_nonneg T (H2 θ_lo)]
    have hH2_sq : ((95 / 100 : T.carrier) * sqrtU T (F θ_lo)) ^ 2 ≤ H2 θ_lo := by
      have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) (sqrtU_nonneg T (F θ_lo))) hH2_lb 2
      rwa [sqrtU_sq T (hH2nn θ_lo)] at h
    have hF_sq : sqrtU T (F θ_lo) ^ 2 = F θ_lo := sqrtU_sq T (hFnn θ_lo)
    have hP_sq : P θ_lo ≤ (1 / 10 : T.carrier) * F θ_lo := by
      rw [hPFH]; nlinarith only [hH2_sq, hF_sq, hFnn θ_lo]
    have hsq_le : sqrtU T (P θ_lo) ^ 2 ≤ ((1 / 2 : T.carrier) * sqrtU T (F ψB)) ^ 2 := by
      rw [sqrtU_sq T (hPnn θ_lo), mul_pow, sqrtU_sq T hFψ_pos.le]
      have hF_lo_sq : F θ_lo ≤ ((101 / 100 : T.carrier) * sqrtU T (F ψB)) ^ 2 := by
        have h := pow_le_pow_left₀ (sqrtU_nonneg T (F θ_lo)) (show sqrtU T (F θ_lo) ≤ (101 / 100) * sqrtU T (F ψB) by nlinarith only [hF_lo_ub, hr_lt, hsqFψ_pos]) 2
        rwa [sqrtU_sq T (hFnn θ_lo)] at h
      rw [mul_pow, sqrtU_sq T hFψ_pos.le] at hF_lo_sq
      nlinarith only [hP_sq, hF_lo_sq, hFψ_pos]
    nlinarith only [hsq_le, sqrtU_nonneg T (P θ_lo), hsqFψ_pos]
  -- Lipschitz contradiction on `√P` between `θ_lo` and `θ_hi`!
  have hP_diff : sqrtU T (P θ_hi) - sqrtU T (P θ_lo) ≤ 2 * r * sqrtU T (F ψB) := by
    have hl := (abs_sub_le_iff.mp (hPlip θ_lo θ_hi)).1
    have htri : |θ_hi - θ_lo| ≤ |ψB - θ_lo| + |ψB - θ_hi| := by
      have heq : θ_hi - θ_lo = (ψB - θ_lo) - (ψB - θ_hi) := by ring
      rw [heq]; exact abs_sub _ _
    have hmul := mul_le_mul_of_nonneg_left htri (sqrtU_nonneg T (5 * η))
    linarith only [hl, hmul, h5_dist_lo, h5_dist_hi]
  nlinarith only [hP_hi_lb, hP_lo_ub, hP_diff, hr_lt, hsqFψ_pos]

/-! ### Part 4: Theorem 3.7 (`thm:nonosc`) — Refutation of Non-Osculating Triples -/

/-- Required 3D grid size for `thm_3_7_nonosc`: `max 4 (R_Prod^{(3)}(4; 8))`. -/
def nonosc_N : ℕ :=
  max 4 (Classical.choose (EllipseOrders.Proofs.product_ramsey_box_proved 3 4 8 (by norm_num)))

lemma nonosc_N_ge_4 : 4 ≤ nonosc_N := le_max_left _ _


set_option maxHeartbeats 800000 in
/-- Outer quadratic wedge for `unitDisk T ⊆ E_hi` when `IsLittleO (unitDisk T).area E_hi.area`,
`¬ IsInnerCurvOsc (unitDisk T) E_hi`, and `E_hi.supportTheta θ_p - 1` is infinitesimal at `θ_p`. -/
private lemma outer_wedge_unitDisk_of_not_innerOsc {T : UltraTree} (E_hi : ShapeEllipseU T)
    (hsub : (unitDisk T).toSet ⊆ E_hi.toSet)
    (harea : IsLittleO (unitDisk T).area E_hi.area)
    (hnot_osc : ¬ IsInnerCurvOsc (unitDisk T) E_hi)
    (θ_p : T.carrier) (hgap_inf : IsInfinitesimal (E_hi.supportTheta θ_p - 1)) :
    ∃ (φ₁ c_p : ℝ) (θ_m : T.carrier), 0 < φ₁ ∧ 0 < c_p ∧
      IsInfinitesimal (θ_m - θ_p) ∧
      ∀ θ : T.carrier, |θ - θ_p| ≤ ofReal T φ₁ →
        ofReal T c_p * (θ - θ_m) ^ 2 ≤ E_hi.supportTheta θ - 1 := by
  set E_r := E_hi.rotate (-θ_p)
  have hr_sup : ∀ (φ : T.carrier), E_r.supportTheta φ = E_hi.supportTheta (θ_p + φ) := fun φ => by
    dsimp only [E_r]; rw [rotate_supportTheta]; congr 1; ring
  have hEr_inf_area : IsLittleO (unitDisk T).area E_r.area := by
    have h1 : E_r.area = E_hi.area := by
      dsimp only [E_r, rotate]; rw [affineMap_area]
      have : cosU T (-θ_p) * cosU T (-θ_p) - -sinU T (-θ_p) * sinU T (-θ_p) = 1 := by linarith [cosU_sq_add_sinU_sq T (-θ_p)]
      rw [this, abs_one, one_mul]
    rwa [h1]
  set A0 : T.carrier := (1 - E_r.cx) ^ 2 - E_r.s11
  set A4 : T.carrier := (1 + E_r.cx) ^ 2 - E_r.s11
  set A1 : T.carrier := -4 * E_r.cy * (1 - E_r.cx) - 4 * E_r.s12
  set A3 : T.carrier := -4 * E_r.cy * (1 + E_r.cx) + 4 * E_r.s12
  set A2 : T.carrier := 2 * (1 - E_r.cx ^ 2 + 2 * E_r.cy ^ 2 + E_r.s11 - 2 * E_r.s22)
  set Sc : T.carrier := max |A0| (max |A1| (max |A2| (max |A3| |A4|)))
  have hSc_ge1 : (1 : T.carrier) ≤ Sc := by
    by_contra hlt; push Not at hlt
    have hA0 : |A0| ≤ 1 := le_trans (le_max_left _ _) hlt.le
    have hA1 : |A1| ≤ 1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlt.le
    have hA2 : |A2| ≤ 1 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlt.le
    have hA3 : |A3| ≤ 1 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hlt.le
    have hA4 : |A4| ≤ 1 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hlt.le
    have hcx : |E_r.cx| ≤ 1 := by
      have : A4 - A0 = 4 * E_r.cx := by dsimp only [A0, A4]; ring
      rw [abs_le]; constructor <;> linarith [(abs_le.mp hA0).1, (abs_le.mp hA0).2, (abs_le.mp hA4).1, (abs_le.mp hA4).2]
    have hcy : |E_r.cy| ≤ 1 := by
      have : A1 + A3 = -8 * E_r.cy := by dsimp only [A1, A3]; ring
      rw [abs_le]; constructor <;> linarith [(abs_le.mp hA1).1, (abs_le.mp hA1).2, (abs_le.mp hA3).1, (abs_le.mp hA3).2]
    have hs11 : E_r.s11 ≤ 10 := by
      have : A4 + A0 = 2 * (1 + E_r.cx ^ 2 - E_r.s11) := by dsimp only [A0, A4]; ring
      have hc2 : E_r.cx ^ 2 ≤ 1 := by have := pow_le_pow_left₀ (abs_nonneg _) hcx 2; rwa [sq_abs, one_pow] at this
      linarith [(abs_le.mp hA0).1, (abs_le.mp hA4).1]
    have hs22 : E_r.s22 ≤ 10 := by
      have : A2 + A0 + A4 = 4 * (1 + E_r.cy ^ 2 - E_r.s22) := by dsimp only [A0, A2, A4]; ring
      have hc2 : E_r.cy ^ 2 ≤ 1 := by have := pow_le_pow_left₀ (abs_nonneg _) hcy 2; rwa [sq_abs, one_pow] at this
      linarith [(abs_le.mp hA0).1, (abs_le.mp hA2).1, (abs_le.mp hA4).1]
    have hdet_le : E_r.det ≤ 100 := by
      have : E_r.det = E_r.s11 * E_r.s22 - E_r.s12 ^ 2 := rfl
      nlinarith only [this, hs11, hs22, E_r.hs11, E_r.s22_pos, sq_nonneg E_r.s12]
    have hsd_le : sqrtU T E_r.det ≤ 10 := by
      have hsq := sqrtU_sq T E_r.det_pos.le; nlinarith only [hdet_le, hsq, sqrtU_nonneg T E_r.det]
    have hC := (isLittleO_pos_iff (unitDisk T).area_pos.le E_r.area_pos).mp hEr_inf_area 20 (by norm_num)
    have hpi : 0 < piU T := by have : ofReal T 0 < ofReal T Real.pi := (ofReal_lt_iff T).2 Real.pi_pos; simpa [piU, map_zero] using this
    have hu : (unitDisk T).area = piU T := by simp [ShapeEllipseU.area, unitDisk, ShapeEllipseU.det, sqrtU_one]
    rw [hu, map_ofNat] at hC; dsimp only [ShapeEllipseU.area] at hC; nlinarith only [hC, hsd_le, hpi]
  have hSc_pos : 0 < Sc := by linarith
  set c0 : ℝ := st T (A0 / Sc); set c1 : ℝ := st T (A1 / Sc); set c2 : ℝ := st T (A2 / Sc)
  set c3 : ℝ := st T (A3 / Sc); set c4 : ℝ := st T (A4 / Sc)
  let p_std : Polynomial ℝ :=
    Polynomial.C c0 + Polynomial.C c1 * Polynomial.X + Polynomial.C c2 * Polynomial.X ^ 2 +
    Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c4 * Polynomial.X ^ 4
  have hp_ne : p_std ≠ 0 := by
    have hdiv_fin : ∀ x : T.carrier, |x| ≤ Sc → IsFinite (x / Sc) := fun x hx =>
      ⟨1, by rw [abs_div, abs_of_pos hSc_pos, map_one, div_le_one hSc_pos]; exact hx⟩
    have hmax1 : max |c0| (max |c1| (max |c2| (max |c3| |c4|))) = 1 := by
      have hle : ∀ x : T.carrier, |x| ≤ Sc → |st T (x / Sc)| ≤ 1 := fun x hx => by
        have hfin := hdiv_fin x hx
        have habs : |x / Sc| ≤ ofReal T 1 := by rw [abs_div, abs_of_pos hSc_pos, map_one, div_le_one hSc_pos]; exact hx
        have h1 := (abs_le.mp habs).1; have h2 := (abs_le.mp habs).2
        rw [abs_le]; constructor
        · have hm := st_mono (isFinite_ofReal T (-1)) hfin (by rwa [map_neg])
          rwa [st_ofReal] at hm
        · have hm := st_mono hfin (isFinite_ofReal T 1) h2
          rwa [st_ofReal] at hm
      have heq_one : ∀ x : T.carrier, |x| = Sc → |st T (x / Sc)| = 1 := fun x hx => by
        rcases eq_or_eq_neg_of_abs_eq hx with h | h
        · rw [h, div_self hSc_pos.ne', ← map_one (ofReal T), st_ofReal, abs_one]
        · rw [h, neg_div, div_self hSc_pos.ne', ← map_one (ofReal T), ← map_neg (ofReal T), st_ofReal, abs_neg, abs_one]
      have h0 := hle A0 (le_max_left _ _)
      have h1 := hle A1 (le_trans (le_max_left _ _) (le_max_right _ _))
      have h2 := hle A2 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      have h3 := hle A3 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      have h4 := hle A4 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      apply le_antisymm (max_le h0 (max_le h1 (max_le h2 (max_le h3 h4))))
      rcases max_choice |A0| (max |A1| (max |A2| (max |A3| |A4|))) with h | h
      · exact le_trans (by rw [heq_one A0 h.symm]) (le_max_left _ _)
      · rcases max_choice |A1| (max |A2| (max |A3| |A4|)) with h' | h'
        · exact le_trans (by rw [heq_one A1 (h.trans h').symm]) (le_trans (le_max_left _ _) (le_max_right _ _))
        · rcases max_choice |A2| (max |A3| |A4|) with h'' | h''
          · exact le_trans (by rw [heq_one A2 (h.trans (h'.trans h'')).symm]) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
          · rcases max_choice |A3| |A4| with h''' | h'''
            · exact le_trans (by rw [heq_one A3 (h.trans (h'.trans (h''.trans h'''))).symm]) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
            · exact le_trans (by rw [heq_one A4 (h.trans (h'.trans (h''.trans h'''))).symm]) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    intro hp0
    have hc : ∀ k : ℕ, p_std.coeff k = 0 := fun k => by rw [hp0]; simp
    have hc0 : c0 = 0 := by simpa [p_std] using hc 0
    have hc1 : c1 = 0 := by simpa [p_std] using hc 1
    have hc2 : c2 = 0 := by simpa [p_std] using hc 2
    have hc3 : c3 = 0 := by simpa [p_std] using hc 3
    have hc4 : c4 = 0 := by simpa [p_std] using hc 4
    rw [hc0, hc1, hc2, hc3, hc4] at hmax1; norm_num at hmax1
  have hroot_of_inf : ∀ φ : T.carrier, |φ| ≤ (1 / 4 : T.carrier) →
      IsInfinitesimal (E_r.supportTheta φ - 1) →
      p_std.eval (Real.tan (st T φ / 2)) = 0 := by
    intro φ hφ hinf_diff
    have hφ_fin : IsFinite φ := ⟨1, by rw [map_one]; linarith⟩
    have h1m_inf : IsInfinitesimal (1 - E_r.supportTheta φ) := by
      have heq : 1 - E_r.supportTheta φ = -(E_r.supportTheta φ - 1) := by ring
      rw [heq]; exact hinf_diff.neg
    set w : T.carrier := sinU T φ / (1 + cosU T φ)
    have hcos_ge : (1 / 2 : T.carrier) ≤ cosU T φ := by
      have h2 : 1 - cosU T φ = 2 * sinU T (φ / 2) ^ 2 := by
        have := cosU_add T (φ / 2) (φ / 2); rw [show φ / 2 + φ / 2 = φ by ring] at this; linarith [cosU_sq_add_sinU_sq T (φ / 2)]
      have hs2 : sinU T (φ / 2) ^ 2 ≤ (φ / 2) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (abs_sinU_le T (φ / 2)) 2; rwa [sq_abs, sq_abs] at this
      have hq : φ ^ 2 ≤ 1 / 16 := by have := pow_le_pow_left₀ (abs_nonneg φ) hφ 2; rw [sq_abs] at this; linarith
      linarith
    have h1pc_pos : (0 : T.carrier) < 1 + cosU T φ := by linarith
    have hu_eq : (1 - w ^ 2) / (1 + w ^ 2) = cosU T φ ∧ 2 * w / (1 + w ^ 2) = sinU T φ := by
      have hcs := cosU_sq_add_sinU_sq T φ
      have h1pw : 1 + w ^ 2 = 2 / (1 + cosU T φ) := by
        dsimp only [w]; field_simp [h1pc_pos.ne']; linear_combination hcs
      have h1pw_pos : (0 : T.carrier) < 1 + w ^ 2 := by positivity
      constructor
      · rw [div_eq_iff h1pw_pos.ne', h1pw]; dsimp only [w]; field_simp [h1pc_pos.ne']; linear_combination -hcs
      · rw [div_eq_iff h1pw_pos.ne', h1pw]; dsimp only [w]; field_simp [h1pc_pos.ne']
    have hP_eq : A0 + A1 * w + A2 * w ^ 2 + A3 * w ^ 3 + A4 * w ^ 4 =
        (1 + w ^ 2) ^ 2 * (1 - E_r.supportTheta φ) * (1 - 2 * (E_r.cx * cosU T φ + E_r.cy * sinU T φ) + E_r.supportTheta φ) := by
      have h1pw_pos : (0 : T.carrier) < 1 + w ^ 2 := by positivity
      have hfac : (1 - E_r.supportTheta φ) * (1 - 2 * (E_r.cx * cosU T φ + E_r.cy * sinU T φ) + E_r.supportTheta φ) =
          (1 - E_r.cx * cosU T φ - E_r.cy * sinU T φ) ^ 2 - E_r.quadForm (cosU T φ, sinU T φ) := by
        dsimp only [supportTheta, supportFn, halfWidth]
        have hsq := sqrtU_sq T (quadForm_nonneg T E_r (cosU T φ, sinU T φ))
        linear_combination -hsq
      have hrhs : (1 + w ^ 2) ^ 2 * (1 - E_r.supportTheta φ) *
          (1 - 2 * (E_r.cx * cosU T φ + E_r.cy * sinU T φ) + E_r.supportTheta φ) =
          (1 + w ^ 2) ^ 2 * ((1 - E_r.cx * cosU T φ - E_r.cy * sinU T φ) ^ 2 - E_r.quadForm (cosU T φ, sinU T φ)) := by
        rw [mul_assoc, hfac]
      rw [hrhs]; dsimp only [A0, A1, A2, A3, A4, quadForm]
      rw [← hu_eq.1, ← hu_eq.2]
      field_simp [h1pw_pos.ne']; ring
    have hcx_le : |E_r.cx| ≤ Sc := by
      have : A4 - A0 = 4 * E_r.cx := by dsimp only [A0, A4]; ring
      have hA0 : |A0| ≤ Sc := le_max_left _ _
      have hA4 : |A4| ≤ Sc := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      rw [abs_le]; constructor <;> linarith [(abs_le.mp hA0).1, (abs_le.mp hA0).2, (abs_le.mp hA4).1, (abs_le.mp hA4).2]
    have hcy_le : |E_r.cy| ≤ Sc := by
      have : A1 + A3 = -8 * E_r.cy := by dsimp only [A1, A3]; ring
      have hA1 : |A1| ≤ Sc := le_trans (le_max_left _ _) (le_max_right _ _)
      have hA3 : |A3| ≤ Sc := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      rw [abs_le]; constructor <;> linarith [(abs_le.mp hA1).1, (abs_le.mp hA1).2, (abs_le.mp hA3).1, (abs_le.mp hA3).2]
    have hw_le1 : |w| ≤ 1 := by
      dsimp only [w]; rw [abs_div, abs_of_pos h1pc_pos, div_le_one h1pc_pos]
      linarith [abs_sinU_le T φ, hφ, hcos_ge]
    have hP_div_inf : IsInfinitesimal ((A0 + A1 * w + A2 * w ^ 2 + A3 * w ^ 3 + A4 * w ^ 4) / Sc) := by
      rw [hP_eq]
      have hfac_fin : IsFinite ((1 + w ^ 2) ^ 2 * ((1 - 2 * (E_r.cx * cosU T φ + E_r.cy * sinU T φ) + E_r.supportTheta φ) / Sc)) := by
        have hw2_le : 1 + w ^ 2 ≤ 2 := by have := pow_le_pow_left₀ (abs_nonneg w) hw_le1 2; rw [sq_abs, one_pow] at this; linarith
        have h1_fin : IsFinite ((1 + w ^ 2) ^ 2) := ⟨4, by rw [abs_of_pos (by positivity), map_ofNat]; nlinarith [sq_nonneg w]⟩
        have h2_fin : IsFinite ((1 - 2 * (E_r.cx * cosU T φ + E_r.cy * sinU T φ) + E_r.supportTheta φ) / Sc) := by
          have hsup_bd : |E_r.supportTheta φ| ≤ 2 := by
            have h := (isInfinitesimal_iff_lt.mp h1m_inf) 1 one_pos; rw [map_one] at h
            rw [abs_le]; constructor <;> linarith [(abs_le.mp h.le).1, (abs_le.mp h.le).2]
          have hc1 : |E_r.cx * cosU T φ| ≤ Sc := by
            rw [abs_mul]; have : |cosU T φ| ≤ 1 := by nlinarith [cosU_sq_add_sinU_sq T φ, sq_abs (cosU T φ)]
            exact le_trans (mul_le_mul hcx_le this (abs_nonneg _) hSc_pos.le) (by rw [mul_one])
          have hc2 : |E_r.cy * sinU T φ| ≤ Sc := by
            rw [abs_mul]; have : |sinU T φ| ≤ 1 := by nlinarith [cosU_sq_add_sinU_sq T φ, sq_abs (sinU T φ)]
            exact le_trans (mul_le_mul hcy_le this (abs_nonneg _) hSc_pos.le) (by rw [mul_one])
          refine ⟨10, ?_⟩
          rw [abs_div, abs_of_pos hSc_pos, map_ofNat, div_le_iff₀ hSc_pos]
          rw [abs_le]; constructor <;> linarith [(abs_le.mp hsup_bd).1, (abs_le.mp hsup_bd).2,
            (abs_le.mp hc1).1, (abs_le.mp hc1).2, (abs_le.mp hc2).1, (abs_le.mp hc2).2, hSc_ge1]
        exact h1_fin.mul h2_fin
      have heq : (1 + w ^ 2) ^ 2 * (1 - E_r.supportTheta φ) * (1 - 2 * (E_r.cx * cosU T φ + E_r.cy * sinU T φ) + E_r.supportTheta φ) / Sc =
          (1 - E_r.supportTheta φ) * ((1 + w ^ 2) ^ 2 * ((1 - 2 * (E_r.cx * cosU T φ + E_r.cy * sinU T φ) + E_r.supportTheta φ) / Sc)) := by ring
      rw [heq]; exact IsInfinitesimal.mul_finite h1m_inf hfac_fin
    have hst_w : st T w = Real.tan (st T φ / 2) := by
      have hsin_fin : IsFinite (sinU T φ) := ⟨1, by rw [map_one]; nlinarith [cosU_sq_add_sinU_sq T φ, sq_abs (sinU T φ)]⟩
      have hcos_fin : IsFinite (cosU T φ) := ⟨1, by rw [map_one]; nlinarith [cosU_sq_add_sinU_sq T φ, sq_abs (cosU T φ)]⟩
      have hf1 : IsFinite (1 : T.carrier) := by simpa only [map_one] using isFinite_ofReal T 1
      have hden_fin : IsFinite (1 + cosU T φ) := hf1.add hcos_fin
      have hst_den : st T (1 + cosU T φ) = 1 + Real.cos (st T φ) := by
        rw [st_add hf1 hcos_fin, st_one, st_cosU hφ_fin]
      have hst_den_pos : 0 < 1 + Real.cos (st T φ) := by
        have hst_φ : |st T φ| ≤ 1 / 4 := by
          rw [abs_le]; constructor
          · have hm := st_mono (isFinite_ofReal T (-(1 / 4))) hφ_fin (by
              have := (abs_le.mp hφ).1; rwa [map_neg, map_div₀, map_one, map_ofNat])
            rwa [st_ofReal] at hm
          · have hm := st_mono hφ_fin (isFinite_ofReal T (1 / 4)) (by
              have := (abs_le.mp hφ).2; rwa [map_div₀, map_one, map_ofNat])
            rwa [st_ofReal] at hm
        have := Real.cos_pos_of_mem_Ioo (show st T φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) by
          constructor <;> linarith [(abs_le.mp hst_φ).1, (abs_le.mp hst_φ).2, Real.pi_gt_three])
        linarith
      have hdiv : st T w = st T (sinU T φ) / st T (1 + cosU T φ) := by
        apply st_eq_of_isInfinitesimal_sub
        have hden_ne : ofReal T (st T (1 + cosU T φ)) ≠ 0 := by
          rw [hst_den]; intro h0; have := (ofReal_lt_iff T).mpr hst_den_pos; rw [map_zero] at this; linarith
        have hid : w - ofReal T (st T (sinU T φ) / st T (1 + cosU T φ)) =
            ((sinU T φ - ofReal T (st T (sinU T φ))) * ofReal T (st T (1 + cosU T φ)) -
             ofReal T (st T (sinU T φ)) * ((1 + cosU T φ) - ofReal T (st T (1 + cosU T φ)))) *
            ((1 + cosU T φ) * ofReal T (st T (1 + cosU T φ)))⁻¹ := by
          dsimp only [w]; rw [map_div₀]; field_simp [h1pc_pos.ne', hden_ne]; ring
        rw [hid]
        have h1 := hsin_fin.isInfinitesimal_sub_st.mul_finite (isFinite_ofReal T (st T (1 + cosU T φ)))
        have h2 := hden_fin.isInfinitesimal_sub_st.mul_finite (isFinite_ofReal T (st T (sinU T φ)))
        have hnum : IsInfinitesimal ((sinU T φ - ofReal T (st T (sinU T φ))) * ofReal T (st T (1 + cosU T φ)) -
            ofReal T (st T (sinU T φ)) * ((1 + cosU T φ) - ofReal T (st T (1 + cosU T φ)))) := by
          have : ofReal T (st T (sinU T φ)) * ((1 + cosU T φ) - ofReal T (st T (1 + cosU T φ))) =
              ((1 + cosU T φ) - ofReal T (st T (1 + cosU T φ))) * ofReal T (st T (sinU T φ)) := by ring
          rw [this]; exact h1.sub h2
        have hinv_fin : IsFinite (((1 + cosU T φ) * ofReal T (st T (1 + cosU T φ)))⁻¹) := by
          have hd_pos : 0 < ofReal T (st T (1 + cosU T φ)) := by
            rw [hst_den, ← map_zero (ofReal T)]; exact ofReal_strictMono T hst_den_pos
          have hprod_pos : 0 < (1 + cosU T φ) * ofReal T (st T (1 + cosU T φ)) := mul_pos h1pc_pos hd_pos
          refine ⟨(st T (1 + cosU T φ))⁻¹, ?_⟩
          rw [abs_of_pos (inv_pos.mpr hprod_pos), map_inv₀, inv_le_inv₀ hprod_pos hd_pos]
          nlinarith only [hcos_ge, hd_pos]
        exact hnum.mul_finite hinv_fin
      rw [st_sinU hφ_fin, hst_den] at hdiv
      rw [hdiv]
      have hx : st T φ = 2 * (st T φ / 2) := by ring
      rw [hx, Real.sin_two_mul, Real.cos_two_mul, Real.tan_eq_sin_div_cos]
      have hc_ne : Real.cos (st T φ / 2) ≠ 0 := by
        intro h0; rw [hx, Real.cos_two_mul, h0] at hst_den_pos; norm_num at hst_den_pos
      field_simp [hc_ne]; ring
    have hw_fin : IsFinite w := ⟨1, by rw [map_one]; exact hw_le1⟩
    have hf0 : IsFinite (A0 / Sc) := ⟨1, by rw [abs_div, abs_of_pos hSc_pos, map_one, div_le_one hSc_pos]; exact le_max_left _ _⟩
    have hf1 : IsFinite (A1 / Sc) := ⟨1, by rw [abs_div, abs_of_pos hSc_pos, map_one, div_le_one hSc_pos]; exact le_trans (le_max_left _ _) (le_max_right _ _)⟩
    have hf2 : IsFinite (A2 / Sc) := ⟨1, by rw [abs_div, abs_of_pos hSc_pos, map_one, div_le_one hSc_pos]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))⟩
    have hf3 : IsFinite (A3 / Sc) := ⟨1, by rw [abs_div, abs_of_pos hSc_pos, map_one, div_le_one hSc_pos]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))⟩
    have hf4 : IsFinite (A4 / Sc) := ⟨1, by rw [abs_div, abs_of_pos hSc_pos, map_one, div_le_one hSc_pos]; exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))⟩
    have hsplit_eq : (A0 + A1 * w + A2 * w ^ 2 + A3 * w ^ 3 + A4 * w ^ 4) / Sc =
        (A0 / Sc) + (A1 / Sc) * w + (A2 / Sc) * (w * w) + (A3 / Sc) * (w * (w * w)) + (A4 / Sc) * ((w * w) * (w * w)) := by ring
    have hst0 := st_eq_zero_of_isInfinitesimal hP_div_inf
    rw [hsplit_eq] at hst0
    have hw2_fin := hw_fin.mul hw_fin
    have hw3_fin := hw_fin.mul hw2_fin
    have hw4_fin := hw2_fin.mul hw2_fin
    have ht1_fin := hf1.mul hw_fin
    have ht2_fin := hf2.mul hw2_fin
    have ht3_fin := hf3.mul hw3_fin
    have ht4_fin := hf4.mul hw4_fin
    rw [st_add (((hf0.add ht1_fin).add ht2_fin).add ht3_fin) ht4_fin,
        st_add ((hf0.add ht1_fin).add ht2_fin) ht3_fin,
        st_add (hf0.add ht1_fin) ht2_fin,
        st_add hf0 ht1_fin,
        st_mul hf1 hw_fin, st_mul hf2 hw2_fin, st_mul hf3 hw3_fin, st_mul hf4 hw4_fin,
        st_mul hw2_fin hw2_fin, st_mul hw_fin hw2_fin, st_mul hw_fin hw_fin] at hst0
    simp only [p_std, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    rw [← hst_w]; dsimp only [c0, c1, c2, c3, c4]; linarith
  classical
  set R_nz : Finset ℝ := (p_std.roots.toFinset).filter (fun r => r ≠ 0)
  set φ₀ : ℝ := if h : R_nz.Nonempty then min (1 / 4) ((R_nz.inf' h (fun r => |r|)) / 2) else 1 / 4
  have hφ₀_pos : 0 < φ₀ := by
    dsimp only [φ₀]; split_ifs with h
    · refine lt_min (by norm_num) (div_pos ((Finset.lt_inf'_iff h).mpr fun r hr => abs_pos.mpr (Finset.mem_filter.mp hr).2) two_pos)
    · norm_num
  have hφ₀_le : φ₀ ≤ 1 / 4 := by dsimp only [φ₀]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have hφ₀_T_pos : (0 : T.carrier) < ofReal T φ₀ := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hφ₀_pos
  obtain ⟨θ_m, hlo, hhi, hmin, hstat⟩ := exists_min_supportDiffU T (unitDisk T) E_hi
    (a := θ_p - ofReal T φ₀) (b := θ_p + ofReal T φ₀) (by linarith)
  have hgap_m_inf : IsInfinitesimal (E_hi.supportTheta θ_m - 1) := by
    have hle := hmin θ_p (by linarith) (by linarith)
    rw [unitDisk_supportTheta, unitDisk_supportTheta] at hle
    have hnn : 0 ≤ E_hi.supportTheta θ_m - 1 := by
      have := (subset_iff_supportTheta_le T (unitDisk T) E_hi).mp hsub θ_m
      rw [unitDisk_supportTheta] at this; linarith
    have hnn_p : 0 ≤ E_hi.supportTheta θ_p - 1 := by
      have := (subset_iff_supportTheta_le T (unitDisk T) E_hi).mp hsub θ_p
      rw [unitDisk_supportTheta] at this; linarith
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have h := (isInfinitesimal_iff_lt.mp hgap_inf) ε hε
    rw [abs_of_nonneg hnn_p] at h; rw [abs_of_nonneg hnn]; linarith
  have hθm_inf : IsInfinitesimal (θ_m - θ_p) := by
    have hφm_le : |θ_m - θ_p| ≤ ofReal T φ₀ := abs_le.mpr ⟨by linarith, by linarith⟩
    have hφm_q : |θ_m - θ_p| ≤ (1 / 4 : T.carrier) := by
      have := (ofReal_le_iff T).mpr hφ₀_le; rw [map_div₀, map_one, map_ofNat] at this; linarith
    have hroot := hroot_of_inf (θ_m - θ_p) hφm_q (by
      rw [hr_sup, show θ_p + (θ_m - θ_p) = θ_m by ring]; exact hgap_m_inf)
    have hφm_fin : IsFinite (θ_m - θ_p) := ⟨1, by rw [map_one]; linarith⟩
    set r_st : ℝ := st T (θ_m - θ_p)
    have hr_abs : |r_st| ≤ φ₀ := by
      rw [abs_le]; constructor
      · have hm := st_mono (isFinite_ofReal T (-φ₀)) hφm_fin (by have := (abs_le.mp hφm_le).1; rwa [map_neg])
        rwa [st_ofReal] at hm
      · have hm := st_mono hφm_fin (isFinite_ofReal T φ₀) (abs_le.mp hφm_le).2
        rwa [st_ofReal] at hm
    have htan0 : Real.tan (r_st / 2) = 0 := by
      by_contra hne
      have hmem : Real.tan (r_st / 2) ∈ R_nz := by
        rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
        exact ⟨hroot, hne⟩
      have hne_R : R_nz.Nonempty := ⟨_, hmem⟩
      have hle_inf : R_nz.inf' hne_R (fun r => |r|) ≤ |Real.tan (r_st / 2)| := Finset.inf'_le _ hmem
      have hφ0_eq : φ₀ ≤ (R_nz.inf' hne_R (fun r => |r|)) / 2 := by
        dsimp only [φ₀]; rw [dif_pos hne_R]; exact min_le_right _ _
      have hx_le : |r_st / 2| ≤ 1 / 8 := by rw [abs_div, abs_of_pos (two_pos (α := ℝ))]; linarith [hr_abs, hφ₀_le]
      have htan_le : |Real.tan (r_st / 2)| ≤ 2 * |r_st / 2| := by
        rw [Real.tan_eq_sin_div_cos, abs_div]
        have hsin : |Real.sin (r_st / 2)| ≤ |r_st / 2| := Real.abs_sin_le_abs
        have hcos : (1 / 2 : ℝ) ≤ |Real.cos (r_st / 2)| := by
          have hc := Real.one_sub_sq_div_two_le_cos (x := r_st / 2)
          have hsq : (r_st / 2) ^ 2 ≤ 1 / 64 := by have := pow_le_pow_left₀ (abs_nonneg _) hx_le 2; rw [sq_abs] at this; linarith
          rw [abs_of_pos (by linarith)]; linarith
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < |Real.cos (r_st / 2)|)]
        nlinarith only [hsin, hcos, abs_nonneg (r_st / 2)]
      rw [abs_div, abs_of_pos (two_pos (α := ℝ))] at htan_le
      have hpos_t : 0 < |Real.tan (r_st / 2)| := abs_pos.mpr hne
      linarith
    have hr0 : r_st = 0 := by
      have hsin0 : Real.sin (r_st / 2) = 0 := by
        rw [Real.tan_eq_sin_div_cos, div_eq_zero_iff] at htan0
        rcases htan0 with h | h
        · exact h
        · have hc := Real.one_sub_sq_div_two_le_cos (x := r_st / 2)
          have hx : |r_st / 2| ≤ 1 / 8 := by rw [abs_div, abs_of_pos (two_pos (α := ℝ))]; linarith [hr_abs, hφ₀_le]
          have hsq : (r_st / 2) ^ 2 ≤ 1 / 64 := by have := pow_le_pow_left₀ (abs_nonneg _) hx 2; rw [sq_abs] at this; linarith
          linarith
      have hsin_inj := Real.sin_eq_zero_iff_of_lt_of_lt (show -(Real.pi) < r_st / 2 by linarith [(abs_le.mp hr_abs).1, hφ₀_le, Real.pi_gt_three])
        (show r_st / 2 < Real.pi by linarith [(abs_le.mp hr_abs).2, hφ₀_le, Real.pi_gt_three])
      linarith [hsin_inj.mp hsin0]
    rw [isInfinitesimal_iff_isFinite_and_st_eq_zero]; exact ⟨hφm_fin, hr0⟩
  have hθm_lt : |θ_m - θ_p| < ofReal T φ₀ := (isInfinitesimal_iff_lt.mp hθm_inf) φ₀ hφ₀_pos
  have hud1 : (unitDisk T).supportDeriv1 θ_m = 0 := by dsimp only [unitDisk, supportDeriv1, quadThetaDeriv1]; ring
  have hstat_m : E_hi.supportDeriv1 θ_m = 0 := by
    have h := hstat (by linarith [(abs_lt.mp hθm_lt).1]) (by linarith [(abs_lt.mp hθm_lt).2])
    linarith
  have hd2_m : (unitDisk T).supportDeriv2 θ_m ≤ E_hi.supportDeriv2 θ_m :=
    supportDeriv2_le_of_isMinOn T (unitDisk T) E_hi (by linarith [(abs_lt.mp hθm_lt).1]) (by linarith [(abs_lt.mp hθm_lt).2]) hmin
  have hR_ge1 : (1 : T.carrier) ≤ E_hi.curvRadius θ_m := by
    rw [unitDisk_supportDeriv2] at hd2_m; unfold supportDeriv2 at hd2_m
    have hsup1 : 1 ≤ E_hi.supportTheta θ_m := by
      have := (subset_iff_supportTheta_le T (unitDisk T) E_hi).mp hsub θ_m
      rwa [unitDisk_supportTheta] at this
    linarith
  have hR_gt : ∃ δ₀ : ℝ, 0 < δ₀ ∧ 1 + ofReal T δ₀ ≤ E_hi.curvRadius θ_m := by
    by_contra hno; push Not at hno
    have hR_inf : IsInfinitesimal (E_hi.curvRadius θ_m - 1) := by
      rw [isInfinitesimal_iff_lt]; intro ε hε
      rw [abs_of_nonneg (by linarith)]; linarith [hno ε hε]
    exact hnot_osc (isInnerCurvOsc_of_outer_curv_osc E_hi hsub harea θ_m hgap_m_inf hstat_m hR_inf)
  obtain ⟨δ₀, hδ₀, hR_ge⟩ := hR_gt
  have hzero_inf : IsInfinitesimal (0 : T.carrier) := by
    rw [isInfinitesimal_iff_lt]; intro ε hε
    rw [abs_zero, ← map_zero (ofReal T)]; exact ofReal_strictMono T hε
  obtain ⟨φ₁, c_p, hφ₁, hc_p, hquad⟩ := lem_3_3_outer_curv (unitDisk T) E_hi hsub le_rfl hzero_inf
    (fun θ => by rw [unitDisk_supportTheta, sub_self, abs_zero]) harea θ_m (by rw [hstat_m, hud1])
    (by rw [unitDisk_supportTheta]; exact hgap_m_inf) hδ₀ hR_ge
  refine ⟨φ₁ / 2, c_p, θ_m, by positivity, hc_p, hθm_inf, fun θ hθ => ?_⟩
  have h1 := hquad (θ - θ_m) (by
    have htri : |θ - θ_m| ≤ |θ - θ_p| + |θ_m - θ_p| := by
      have : θ - θ_m = (θ - θ_p) - (θ_m - θ_p) := by ring
      rw [this]; exact abs_sub _ _
    have h2 := (isInfinitesimal_iff_lt.mp hθm_inf) (φ₁ / 2) (by positivity)
    rw [map_div₀, map_ofNat] at hθ h2; linarith)
  have hnn : 0 ≤ E_hi.supportTheta θ_m - 1 := by
    have := (subset_iff_supportTheta_le T (unitDisk T) E_hi).mp hsub θ_m
    rw [unitDisk_supportTheta] at this; linarith
  rw [unitDisk_supportTheta, unitDisk_supportTheta, show θ_m + (θ - θ_m) = θ by ring] at h1; linarith

private lemma lift1_arcsin_sinU_real (x : ℝ) (hx : |x| ≤ (1 / 2 : ℝ)) :
    Real.arcsin (Real.sin x) = x :=
  Real.arcsin_sin (by linarith [(abs_le.mp hx).1, Real.pi_gt_three]) (by linarith [(abs_le.mp hx).2, Real.pi_gt_three])

/-- Helper: `lift1 Real.arcsin T (sinU T x) = x` for `|x| ≤ 1 / 2`. -/
private lemma lift1_arcsin_sinU : (T : UltraTree) → ∀ x : T.carrier, |x| ≤ (1 / 2 : T.carrier) →
    lift1 Real.arcsin T (sinU T x) = x
  | .real, x, hx => lift1_arcsin_sinU_real x hx
  | .ultra F U, x, hx => by
      obtain ⟨fx, rfl⟩ := exists_mkU x
      simp only [mkU_abs, mkU_div, mkU_one, mkU_ofNat, mkU_le_iff] at hx
      simp only [sinU, lift1_ultra, mkU_eq_iff]
      exact hx.mono fun n hn => lift1_arcsin_sinU (F n) (fx n) hn

/-- For any `η`-nearDisk ellipse `E_lo` with `η ∈ m_K`, the upper-triangular `northNorm` matrix
`M = (m11, m12; 0, m22)` and its inverse `N = (n11, n12; 0, n22)` are both `I + o(1)`! -/
private lemma nearDisk_northNorm_inv_inf {T : UltraTree} (E_lo : ShapeEllipseU T)
    {η : T.carrier} (hη0 : 0 ≤ η) (hη_inf : IsInfinitesimal η) (hnd : E_lo.nearDisk η) :
    let m11 := sqrtU T (E_lo.s22 / E_lo.det)
    let m12 := -E_lo.s12 / sqrtU T (E_lo.s22 * E_lo.det)
    let m22 := 1 / sqrtU T E_lo.s22
    let n11 := 1 / m11
    let n12 := -m12 / (m11 * m22)
    let n22 := 1 / m22
    0 < m11 ∧ 0 < m22 ∧
    IsInfinitesimal (m11 - 1) ∧ IsInfinitesimal m12 ∧ IsInfinitesimal (m22 - 1) ∧
    IsInfinitesimal (n11 - 1) ∧ IsInfinitesimal n12 ∧ IsInfinitesimal (n22 - 1) := by
  dsimp only
  have hη_sm : η ≤ (1 / 100 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hη_inf) (1 / 100) (by norm_num)
    rw [abs_of_nonneg hη0, map_div₀, map_one, map_ofNat] at h; exact h.le
  have hcos_pi : cosU T (piU T) = -1 := by simpa [cosU, piU, Real.cos_pi, map_neg, map_one] using lift1_ofReal Real.cos T Real.pi
  have hsin_pi : sinU T (piU T) = 0 := by simpa [sinU, piU, Real.sin_pi, map_zero] using lift1_ofReal Real.sin T Real.pi
  have hs11_inf : IsInfinitesimal (E_lo.s11 - 1) := by
    have h0 := abs_le.mp (hnd 0); have hpi := abs_le.mp (hnd (piU T))
    have hsf0 : E_lo.supportTheta 0 = E_lo.cx + sqrtU T E_lo.s11 := by
      simp [supportTheta, supportFn, halfWidth, quadForm, cosU_zero, sinU_zero]
    have hsfpi : E_lo.supportTheta (piU T) = -E_lo.cx + sqrtU T E_lo.s11 := by
      simp [supportTheta, supportFn, halfWidth, quadForm, hcos_pi, hsin_pi]
    rw [hsf0] at h0; rw [hsfpi] at hpi
    have hsr : |sqrtU T E_lo.s11 - 1| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq := sqrtU_sq T E_lo.hs11.le
    have hbd : |E_lo.s11 - 1| ≤ 3 * η := by
      have hid : E_lo.s11 - 1 = (sqrtU T E_lo.s11 - 1) * (sqrtU T E_lo.s11 + 1) := by linear_combination -hsq
      rw [hid, abs_mul]
      have hsp : |sqrtU T E_lo.s11 + 1| ≤ 3 := by rw [abs_le]; constructor <;> linarith [(abs_le.mp hsr).1, (abs_le.mp hsr).2, hη_sm]
      exact le_trans (mul_le_mul hsr hsp (abs_nonneg _) hη0) (by linarith)
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have h := (isInfinitesimal_iff_lt.mp hη_inf) (ε / 3) (by positivity)
    rw [abs_of_nonneg hη0, map_div₀, map_ofNat] at h; linarith
  have hs22_inf : IsInfinitesimal (E_lo.s22 - 1) := by
    have h0 := abs_le.mp (hnd (piU T / 2)); have hpi := abs_le.mp (hnd (-(piU T / 2)))
    have hsf0 : E_lo.supportTheta (piU T / 2) = E_lo.cy + sqrtU T E_lo.s22 := by
      simp [supportTheta, supportFn, halfWidth, quadForm, cosU_pi_div_two, sinU_pi_div_two]
    have hsfpi : E_lo.supportTheta (-(piU T / 2)) = -E_lo.cy + sqrtU T E_lo.s22 := by
      simp [supportTheta, supportFn, halfWidth, quadForm, cosU_neg, cosU_pi_div_two, sinU_neg, sinU_pi_div_two]
    rw [hsf0] at h0; rw [hsfpi] at hpi
    have hsr : |sqrtU T E_lo.s22 - 1| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq := sqrtU_sq T E_lo.s22_pos.le
    have hbd : |E_lo.s22 - 1| ≤ 3 * η := by
      have hid : E_lo.s22 - 1 = (sqrtU T E_lo.s22 - 1) * (sqrtU T E_lo.s22 + 1) := by linear_combination -hsq
      rw [hid, abs_mul]
      have hsp : |sqrtU T E_lo.s22 + 1| ≤ 3 := by rw [abs_le]; constructor <;> linarith [(abs_le.mp hsr).1, (abs_le.mp hsr).2, hη_sm]
      exact le_trans (mul_le_mul hsr hsp (abs_nonneg _) hη0) (by linarith)
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have h := (isInfinitesimal_iff_lt.mp hη_inf) (ε / 3) (by positivity)
    rw [abs_of_nonneg hη0, map_div₀, map_ofNat] at h; linarith
  have hs12_inf : IsInfinitesimal E_lo.s12 := by
    have h1 := abs_le.mp (hnd (piU T / 4)); have h2 := abs_le.mp (hnd (piU T / 4 + piU T))
    have hc4 : cosU T (piU T / 4) = ofReal T (Real.sqrt 2 / 2) := by
      have : piU T / 4 = ofReal T (Real.pi / 4) := by dsimp only [piU]; rw [map_div₀, map_ofNat]
      rw [this]; simpa [cosU, Real.cos_pi_div_four] using lift1_ofReal Real.cos T (Real.pi / 4)
    have hs4 : sinU T (piU T / 4) = ofReal T (Real.sqrt 2 / 2) := by
      have : piU T / 4 = ofReal T (Real.pi / 4) := by dsimp only [piU]; rw [map_div₀, map_ofNat]
      rw [this]; simpa [sinU, Real.sin_pi_div_four] using lift1_ofReal Real.sin T (Real.pi / 4)
    have hsq2 : (ofReal T (Real.sqrt 2 / 2)) ^ 2 = (1 / 2 : T.carrier) := by
      rw [← map_pow, show (Real.sqrt 2 / 2) ^ 2 = 1 / 2 by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num, map_div₀, map_one, map_ofNat]
    have hq4 : E_lo.quadForm (cosU T (piU T / 4), sinU T (piU T / 4)) = (E_lo.s11 + 2 * E_lo.s12 + E_lo.s22) / 2 := by
      dsimp only [quadForm]; rw [hc4, hs4]; linear_combination (E_lo.s11 + 2 * E_lo.s12 + E_lo.s22) * hsq2
    have hsum : E_lo.supportTheta (piU T / 4) + E_lo.supportTheta (piU T / 4 + piU T) =
        2 * sqrtU T ((E_lo.s11 + 2 * E_lo.s12 + E_lo.s22) / 2) := by
      have hc : cosU T (piU T / 4 + piU T) = -cosU T (piU T / 4) := by rw [cosU_add, hcos_pi, hsin_pi]; ring
      have hs : sinU T (piU T / 4 + piU T) = -sinU T (piU T / 4) := by rw [sinU_add, hcos_pi, hsin_pi]; ring
      have hqn : E_lo.quadForm (-cosU T (piU T / 4), -sinU T (piU T / 4)) = E_lo.quadForm (cosU T (piU T / 4), sinU T (piU T / 4)) := by
        dsimp only [quadForm]; ring
      dsimp only [supportTheta, supportFn, halfWidth]; rw [hc, hs, hqn, hq4]; ring
    have hsr : |sqrtU T ((E_lo.s11 + 2 * E_lo.s12 + E_lo.s22) / 2) - 1| ≤ η := by
      rw [abs_le]; constructor <;> linarith
    have hq_nn : 0 ≤ (E_lo.s11 + 2 * E_lo.s12 + E_lo.s22) / 2 := by rw [← hq4]; exact quadForm_nonneg T E_lo _
    have hsq := sqrtU_sq T hq_nn
    have hq_inf : IsInfinitesimal ((E_lo.s11 + 2 * E_lo.s12 + E_lo.s22) / 2 - 1) := by
      have hid : (E_lo.s11 + 2 * E_lo.s12 + E_lo.s22) / 2 - 1 =
          (sqrtU T ((E_lo.s11 + 2 * E_lo.s12 + E_lo.s22) / 2) - 1) * (sqrtU T ((E_lo.s11 + 2 * E_lo.s12 + E_lo.s22) / 2) + 1) := by
        linear_combination -hsq
      have hbd : |(E_lo.s11 + 2 * E_lo.s12 + E_lo.s22) / 2 - 1| ≤ 3 * η := by
        rw [hid, abs_mul]
        have hsp : |sqrtU T ((E_lo.s11 + 2 * E_lo.s12 + E_lo.s22) / 2) + 1| ≤ 3 := by
          rw [abs_le]; constructor <;> linarith [(abs_le.mp hsr).1, (abs_le.mp hsr).2, hη_sm]
        exact le_trans (mul_le_mul hsr hsp (abs_nonneg _) hη0) (by linarith)
      rw [isInfinitesimal_iff_lt]; intro ε hε
      have h := (isInfinitesimal_iff_lt.mp hη_inf) (ε / 3) (by positivity)
      rw [abs_of_nonneg hη0, map_div₀, map_ofNat] at h; linarith
    have heq : E_lo.s12 = ((E_lo.s11 + 2 * E_lo.s12 + E_lo.s22) / 2 - 1) - (E_lo.s11 - 1) * (1 / 2) - (E_lo.s22 - 1) * (1 / 2) := by ring
    rw [heq]
    have hf_half : IsFinite (1 / 2 : T.carrier) := ⟨1, by rw [abs_of_pos (by norm_num), map_one]; norm_num⟩
    exact (hq_inf.sub (hs11_inf.mul_finite hf_half)).sub (hs22_inf.mul_finite hf_half)
  set m11 := sqrtU T (E_lo.s22 / E_lo.det)
  set m12 := -E_lo.s12 / sqrtU T (E_lo.s22 * E_lo.det)
  set m22 := 1 / sqrtU T E_lo.s22
  have hm11_pos : 0 < m11 := sqrtU_pos T (div_pos E_lo.s22_pos E_lo.det_pos)
  have hm22_pos : 0 < m22 := one_div_pos.mpr (sqrtU_pos T E_lo.s22_pos)
  have hf1_T : IsFinite (1 : T.carrier) := by simpa only [map_one] using isFinite_ofReal T 1
  have hdet_inf : IsInfinitesimal (E_lo.det - 1) := by
    have heq : E_lo.det - 1 = (E_lo.s11 - 1) * E_lo.s22 + (E_lo.s22 - 1) - E_lo.s12 * E_lo.s12 := by dsimp only [ShapeEllipseU.det]; ring
    have hs22_fin : IsFinite E_lo.s22 := by have := hs22_inf.isFinite.add hf1_T; rwa [sub_add_cancel] at this
    rw [heq]; exact ((hs11_inf.mul_finite hs22_fin).add hs22_inf).sub (hs12_inf.mul_finite hs12_inf.isFinite)
  have hsqrt_inf : ∀ x : T.carrier, 0 < x → IsInfinitesimal (x - 1) → IsInfinitesimal (sqrtU T x - 1) := fun x hx hxi => by
    have hsq := sqrtU_sq T hx.le
    have h1p : (1 : T.carrier) ≤ sqrtU T x + 1 := by linarith [sqrtU_nonneg T x]
    have heq : sqrtU T x - 1 = (x - 1) * (sqrtU T x + 1)⁻¹ := by
      have : (sqrtU T x - 1) * (sqrtU T x + 1) = x - 1 := by linear_combination hsq
      field_simp [(show (0 : T.carrier) < sqrtU T x + 1 by linarith).ne']; linarith
    rw [heq]; exact hxi.mul_finite ⟨1, by rw [abs_of_pos (inv_pos.mpr (by linarith)), map_one, inv_le_one₀ (by linarith)]; exact h1p⟩
  have hinv_inf : ∀ x : T.carrier, 0 < x → IsInfinitesimal (x - 1) → IsInfinitesimal (1 / x - 1) := fun x hx hxi => by
    have hx_ge : (1 / 2 : T.carrier) ≤ x := by
      have h := (isInfinitesimal_iff_lt.mp hxi) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
    have heq : 1 / x - 1 = -(x - 1) * x⁻¹ := by field_simp [hx.ne']; ring
    rw [heq]; exact hxi.neg.mul_finite ⟨2, by rw [abs_of_pos (inv_pos.mpr hx), map_ofNat, inv_le_comm₀ hx two_pos]; simpa only [one_div] using hx_ge⟩
  have hm22_inf : IsInfinitesimal (m22 - 1) := hinv_inf (sqrtU T E_lo.s22) (sqrtU_pos T E_lo.s22_pos) (hsqrt_inf E_lo.s22 E_lo.s22_pos hs22_inf)
  have hm11_inf : IsInfinitesimal (m11 - 1) := by
    have hrat_inf : IsInfinitesimal (E_lo.s22 / E_lo.det - 1) := by
      have hdet_ge : (1 / 2 : T.carrier) ≤ E_lo.det := by
        have h := (isInfinitesimal_iff_lt.mp hdet_inf) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
      have heq : E_lo.s22 / E_lo.det - 1 = ((E_lo.s22 - 1) - (E_lo.det - 1)) * E_lo.det⁻¹ := by field_simp [E_lo.det_pos.ne']; ring
      rw [heq]; exact (hs22_inf.sub hdet_inf).mul_finite ⟨2, by rw [abs_of_pos (inv_pos.mpr E_lo.det_pos), map_ofNat, inv_le_comm₀ E_lo.det_pos two_pos]; simpa only [one_div] using hdet_ge⟩
    exact hsqrt_inf _ (div_pos E_lo.s22_pos E_lo.det_pos) hrat_inf
  have hm12_inf : IsInfinitesimal m12 := by
    have hp_ge : (1 / 4 : T.carrier) ≤ E_lo.s22 * E_lo.det := by
      have h1 : (1 / 2 : T.carrier) ≤ E_lo.s22 := by
        have h := (isInfinitesimal_iff_lt.mp hs22_inf) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
      have h2 : (1 / 2 : T.carrier) ≤ E_lo.det := by
        have h := (isInfinitesimal_iff_lt.mp hdet_inf) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
      nlinarith
    have hsr_ge : (1 / 2 : T.carrier) ≤ sqrtU T (E_lo.s22 * E_lo.det) := by
      have hsq := sqrtU_sq T (mul_pos E_lo.s22_pos E_lo.det_pos).le; nlinarith only [hp_ge, hsq, sqrtU_nonneg T (E_lo.s22 * E_lo.det)]
    dsimp only [m12]; rw [div_eq_mul_inv]
    exact hs12_inf.neg.mul_finite ⟨2, by rw [abs_of_pos (inv_pos.mpr (sqrtU_pos T (mul_pos E_lo.s22_pos E_lo.det_pos))), map_ofNat,
      inv_le_comm₀ (sqrtU_pos T (mul_pos E_lo.s22_pos E_lo.det_pos)) two_pos]; simpa only [one_div] using hsr_ge⟩
  have hn11_inf : IsInfinitesimal (1 / m11 - 1) := hinv_inf m11 hm11_pos hm11_inf
  have hn22_inf : IsInfinitesimal (1 / m22 - 1) := hinv_inf m22 hm22_pos hm22_inf
  have hn12_inf : IsInfinitesimal (-m12 / (m11 * m22)) := by
    have hm11_ge : (1 / 2 : T.carrier) ≤ m11 := by
      have h := (isInfinitesimal_iff_lt.mp hm11_inf) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
    have hm22_ge : (1 / 2 : T.carrier) ≤ m22 := by
      have h := (isInfinitesimal_iff_lt.mp hm22_inf) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
    rw [div_eq_mul_inv]
    refine hm12_inf.neg.mul_finite ⟨4, ?_⟩
    rw [abs_of_pos (inv_pos.mpr (mul_pos hm11_pos hm22_pos)), map_ofNat,
      inv_le_comm₀ (mul_pos hm11_pos hm22_pos) (by norm_num)]
    have h4 : (4 : T.carrier)⁻¹ = 1 / 4 := by norm_num
    rw [h4]; nlinarith
  exact ⟨hm11_pos, hm22_pos, hm11_inf, hm12_inf, hm22_inf, hn11_inf, hn12_inf, hn22_inf⟩

/-- Given a near-identity lower-triangular linear action `v(α) = (a11 cos α, a12 cos α + a22 sin α)`
(`a11 - 1, a12, a22 - 1 ∈ m_K`), `r := ‖v(α)‖ = 1 + o(1)` and there is an angle `ψ = α + o(1)` with
`(cos ψ, sin ψ) = v(α) / r`! -/
private lemma nearId_angle_map {T : UltraTree} {a11 a12 a22 : T.carrier}
    (ha11 : IsInfinitesimal (a11 - 1)) (ha12 : IsInfinitesimal a12) (ha22 : IsInfinitesimal (a22 - 1))
    (α : T.carrier) :
    let v : T.carrier × T.carrier := (a11 * cosU T α, a12 * cosU T α + a22 * sinU T α)
    let r : T.carrier := sqrtU T (v.1 ^ 2 + v.2 ^ 2)
    0 < r ∧ IsInfinitesimal (r - 1) ∧
    ∃ ψ : T.carrier, cosU T ψ = v.1 / r ∧ sinU T ψ = v.2 / r ∧ IsInfinitesimal (ψ - α) := by
  dsimp only
  set v : T.carrier × T.carrier := (a11 * cosU T α, a12 * cosU T α + a22 * sinU T α)
  have hc_fin : IsFinite (cosU T α) := ⟨1, by rw [map_one]; nlinarith [cosU_sq_add_sinU_sq T α, sq_abs (cosU T α)]⟩
  have hs_fin : IsFinite (sinU T α) := ⟨1, by rw [map_one]; nlinarith [cosU_sq_add_sinU_sq T α, sq_abs (sinU T α)]⟩
  have hv1_inf : IsInfinitesimal (v.1 - cosU T α) := by
    rw [show v.1 - cosU T α = (a11 - 1) * cosU T α by dsimp only [v]; ring]; exact ha11.mul_finite hc_fin
  have hv2_inf : IsInfinitesimal (v.2 - sinU T α) := by
    rw [show v.2 - sinU T α = a12 * cosU T α + (a22 - 1) * sinU T α by dsimp only [v]; ring]
    exact (ha12.mul_finite hc_fin).add (ha22.mul_finite hs_fin)
  have hv2_inf_sq : IsInfinitesimal (v.1 ^ 2 + v.2 ^ 2 - 1) := by
    have hv1_f : IsFinite v.1 := by have := hv1_inf.isFinite.add hc_fin; rwa [sub_add_cancel] at this
    have hv2_f : IsFinite v.2 := by have := hv2_inf.isFinite.add hs_fin; rwa [sub_add_cancel] at this
    have hid : v.1 ^ 2 + v.2 ^ 2 - 1 = (v.1 - cosU T α) * (v.1 + cosU T α) + (v.2 - sinU T α) * (v.2 + sinU T α) := by
      linear_combination cosU_sq_add_sinU_sq T α
    rw [hid]; exact (hv1_inf.mul_finite (hv1_f.add hc_fin)).add (hv2_inf.mul_finite (hv2_f.add hs_fin))
  have hv2_pos : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    have h := (isInfinitesimal_iff_lt.mp hv2_inf_sq) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
  set r := sqrtU T (v.1 ^ 2 + v.2 ^ 2)
  have hr_pos : 0 < r := sqrtU_pos T hv2_pos
  have hr_inf : IsInfinitesimal (r - 1) := by
    have hsq := sqrtU_sq T hv2_pos.le
    have h1p : (1 : T.carrier) ≤ r + 1 := by linarith
    have heq : r - 1 = (v.1 ^ 2 + v.2 ^ 2 - 1) * (r + 1)⁻¹ := by
      have : (r - 1) * (r + 1) = v.1 ^ 2 + v.2 ^ 2 - 1 := by linear_combination hsq
      field_simp [(show (0 : T.carrier) < r + 1 by linarith).ne']; linarith
    rw [heq]; exact hv2_inf_sq.mul_finite ⟨1, by rw [abs_of_pos (inv_pos.mpr (by linarith)), map_one, inv_le_one₀ (by linarith)]; exact h1p⟩
  refine ⟨hr_pos, hr_inf, ?_⟩
  set x := v.1 / r; set y := v.2 / r
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    dsimp only [x, y]; rw [div_pow, div_pow, ← add_div, sqrtU_sq T hv2_pos.le, div_self hv2_pos.ne']
  set c_d := x * cosU T α + y * sinU T α
  set s_d := -x * sinU T α + y * cosU T α
  have hcs_d : c_d ^ 2 + s_d ^ 2 = 1 := by
    have hid : c_d ^ 2 + s_d ^ 2 = (x ^ 2 + y ^ 2) * (cosU T α ^ 2 + sinU T α ^ 2) := by dsimp only [c_d, s_d]; ring
    rw [hid, hxy, cosU_sq_add_sinU_sq, mul_one]
  have hr_ge : (1 / 2 : T.carrier) ≤ r := by
    have h := (isInfinitesimal_iff_lt.mp hr_inf) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
  have hsd_inf : IsInfinitesimal s_d := by
    have hnum_inf : IsInfinitesimal (-(v.1 * sinU T α) + v.2 * cosU T α) := by
      have heq : -(v.1 * sinU T α) + v.2 * cosU T α =
          ((a22 - 1) - (a11 - 1)) * (cosU T α * sinU T α) + a12 * (cosU T α * cosU T α) := by dsimp only [v]; ring
      rw [heq]; exact ((ha22.sub ha11).mul_finite (hc_fin.mul hs_fin)).add (ha12.mul_finite (hc_fin.mul hc_fin))
    have heq : s_d = (-(v.1 * sinU T α) + v.2 * cosU T α) * r⁻¹ := by dsimp only [s_d, x, y]; field_simp [hr_pos.ne']
    rw [heq]; exact hnum_inf.mul_finite ⟨2, by rw [abs_of_pos (inv_pos.mpr hr_pos), map_ofNat, inv_le_comm₀ hr_pos two_pos]; simpa only [one_div] using hr_ge⟩
  have hcd_pos : 0 < c_d := by
    have hnum_inf : IsInfinitesimal (v.1 * cosU T α + v.2 * sinU T α - 1) := by
      have heq : v.1 * cosU T α + v.2 * sinU T α - 1 =
          (a11 - 1) * (cosU T α * cosU T α) + a12 * (cosU T α * sinU T α) + (a22 - 1) * (sinU T α * sinU T α) := by
        dsimp only [v]; linear_combination cosU_sq_add_sinU_sq T α
      rw [heq]; exact ((ha11.mul_finite (hc_fin.mul hc_fin)).add (ha12.mul_finite (hc_fin.mul hs_fin))).add (ha22.mul_finite (hs_fin.mul hs_fin))
    have hnum_ge : (1 / 2 : T.carrier) ≤ v.1 * cosU T α + v.2 * sinU T α := by
      have h := (isInfinitesimal_iff_lt.mp hnum_inf) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
    have heq : c_d = (v.1 * cosU T α + v.2 * sinU T α) / r := by dsimp only [c_d, x, y]; ring
    rw [heq]; exact div_pos (by linarith) hr_pos
  have hsd_le : |s_d| ≤ (1 / 2 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsd_inf) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; exact h.le
  set δ := lift1 Real.arcsin T s_d
  obtain ⟨hsin_δ, hcos_δ, hδ_le⟩ := lift1_arcsin_props T s_d hsd_le
  have hcos_eq : cosU T δ = c_d := by
    rw [hcos_δ, show 1 - s_d ^ 2 = c_d ^ 2 by linarith, sqrtU_sq_eq_abs, abs_of_pos hcd_pos]
  refine ⟨α + δ, ?_, ?_, ?_⟩
  · rw [cosU_add, hcos_eq, hsin_δ]; dsimp only [c_d, s_d]; linear_combination x * cosU_sq_add_sinU_sq T α
  · rw [sinU_add, hcos_eq, hsin_δ]; dsimp only [c_d, s_d]; linear_combination y * cosU_sq_add_sinU_sq T α
  · rw [add_sub_cancel_left, isInfinitesimal_iff_lt]; intro ε hε
    have h := (isInfinitesimal_iff_lt.mp hsd_inf) (ε / 2) (by positivity)
    rw [map_div₀, map_ofNat] at h; linarith

set_option maxHeartbeats 800000 in
/-- Pull back `outer_wedge_unitDisk_of_not_innerOsc` through `E_lo.northNorm` for any `η`-nearDisk `E_lo ⊆ E_hi`. -/
private lemma outer_wedge_of_not_innerOsc {T : UltraTree} (E_lo E_hi : ShapeEllipseU T)
    (hsub : E_lo.toSet ⊆ E_hi.toSet)
    {η : T.carrier} (hη0 : 0 ≤ η) (hη_inf : IsInfinitesimal η) (hnd : E_lo.nearDisk η)
    (harea : IsLittleO E_lo.area E_hi.area)
    (hnot_osc : ¬ IsInnerCurvOsc E_lo E_hi)
    (θ_p : T.carrier) (hgap_inf : IsInfinitesimal (E_hi.supportTheta θ_p - E_lo.supportTheta θ_p)) :
    ∃ (φ₁ c_p : ℝ) (θ_m : T.carrier), 0 < φ₁ ∧ 0 < c_p ∧
      IsInfinitesimal (θ_m - θ_p) ∧
      ∀ θ : T.carrier, |θ - θ_p| ≤ ofReal T φ₁ →
        ofReal T c_p * (θ - θ_m) ^ 2 ≤ E_hi.supportTheta θ - E_lo.supportTheta θ := by
  obtain ⟨hm11_pos, hm22_pos, hm11_inf, hm12_inf, hm22_inf, hn11_inf, hn12_inf, hn22_inf⟩ :=
    nearDisk_northNorm_inv_inf E_lo hη0 hη_inf hnd
  set m11 := sqrtU T (E_lo.s22 / E_lo.det)
  set m12 := -E_lo.s12 / sqrtU T (E_lo.s22 * E_lo.det)
  set m22 := 1 / sqrtU T E_lo.s22
  set n11 := 1 / m11; set n12 := -m12 / (m11 * m22); set n22 := 1 / m22
  have hdetM : m11 * m22 - m12 * 0 ≠ 0 := by simp only [mul_zero, sub_zero]; exact mul_ne_zero hm11_pos.ne' hm22_pos.ne'
  have hdetN : n11 * n22 - n12 * 0 ≠ 0 := by
    simp only [mul_zero, sub_zero]; exact mul_ne_zero (one_div_pos.mpr hm11_pos).ne' (one_div_pos.mpr hm22_pos).ne'
  set E_hi_n := E_lo.northNorm E_hi
  have hElo_unit : E_lo.northNorm E_lo = unitDisk T := northNorm_self_eq_unitDisk E_lo
  have hinv_map : ∀ e : ShapeEllipseU T,
      (E_lo.northNorm e).affineMap n11 n12 0 n22 E_lo.cx E_lo.cy hdetN = e :=
    fun e => northNorm_inv_affineMap E_lo e hdetN
  have hsub_n : (unitDisk T).toSet ⊆ E_hi_n.toSet := by
    rw [← hElo_unit]; dsimp only [E_hi_n, northNorm]; rw [affineMap_subset_iff]; exact hsub
  have harea_n : IsLittleO (unitDisk T).area E_hi_n.area := by
    have h1 : (unitDisk T).area = |m11 * m22 - m12 * 0| * E_lo.area := by
      rw [← hElo_unit]; dsimp only [northNorm, m11, m12, m22]; exact affineMap_area _ _ _ _ _ _ _ _
    have h2 : E_hi_n.area = |m11 * m22 - m12 * 0| * E_hi.area := by
      dsimp only [E_hi_n, northNorm, m11, m12, m22]; exact affineMap_area _ _ _ _ _ _ _ _
    rw [isLittleO_pos_iff (unitDisk T).area_pos.le E_hi_n.area_pos]; intro C hC
    have h3 := (isLittleO_pos_iff E_lo.area_pos.le E_hi.area_pos).mp harea C hC
    rw [h1, h2]
    have hdet_pos : (0 : T.carrier) < |m11 * m22 - m12 * 0| := abs_pos.mpr hdetM
    have := mul_le_mul_of_nonneg_left h3 hdet_pos.le
    linarith only [this, show |m11 * m22 - m12 * 0| * (ofReal T C * E_lo.area) = ofReal T C * (|m11 * m22 - m12 * 0| * E_lo.area) by ring]
  have hnot_osc_n : ¬ IsInnerCurvOsc (unitDisk T) E_hi_n := by
    rw [← hElo_unit]; dsimp only [E_hi_n, northNorm]; rwa [isInnerCurvOsc_affineMap]
  have hpull_theta : ∀ α : T.carrier,
      ∃ r ψ : T.carrier, 0 < r ∧ IsInfinitesimal (r - 1) ∧ IsInfinitesimal (ψ - α) ∧
        cosU T ψ = n11 * cosU T α / r ∧ sinU T ψ = (n12 * cosU T α + n22 * sinU T α) / r ∧
        E_hi.supportTheta α - E_lo.supportTheta α = r * (E_hi_n.supportTheta ψ - 1) := fun α => by
    obtain ⟨hr_pos, hr_inf, ψ, hcψ, hsψ, hψ_inf⟩ := nearId_angle_map hn11_inf hn12_inf hn22_inf α
    set v : T.carrier × T.carrier := (n11 * cosU T α, n12 * cosU T α + n22 * sinU T α)
    set r := sqrtU T (v.1 ^ 2 + v.2 ^ 2)
    refine ⟨r, ψ, hr_pos, hr_inf, hψ_inf, hcψ, hsψ, ?_⟩
    have h1 := congrArg (fun e => e.supportFn (cosU T α, sinU T α)) (hinv_map E_hi)
    have h2 := congrArg (fun e => e.supportFn (cosU T α, sinU T α)) (hinv_map E_lo)
    rw [E_hi_n.affineMap_supportFn] at h1
    rw [hElo_unit, (unitDisk T).affineMap_supportFn] at h2
    have hv_eq : (n11 * cosU T α + 0 * sinU T α, n12 * cosU T α + n22 * sinU T α) = v := by simp only [zero_mul, add_zero, v]
    rw [hv_eq] at h1 h2
    have hu_sf : (unitDisk T).supportFn v = r := by
      dsimp only [unitDisk, supportFn, halfWidth, quadForm, r]
      simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul]
    have hhom : E_hi_n.supportFn v = r * E_hi_n.supportTheta ψ := by
      dsimp only [supportTheta, supportFn, halfWidth, quadForm]; rw [hcψ, hsψ]
      have hq : E_hi_n.s11 * v.1 ^ 2 + 2 * E_hi_n.s12 * v.1 * v.2 + E_hi_n.s22 * v.2 ^ 2 =
          r ^ 2 * (E_hi_n.s11 * (v.1 / r) ^ 2 + 2 * E_hi_n.s12 * (v.1 / r) * (v.2 / r) + E_hi_n.s22 * (v.2 / r) ^ 2) := by
        field_simp [hr_pos.ne']
      rw [hq, sqrtU_mul T (sq_nonneg r), sqrtU_sq_eq_abs, abs_of_pos hr_pos]; field_simp [hr_pos.ne']
    change E_hi.supportFn (cosU T α, sinU T α) - E_lo.supportFn (cosU T α, sinU T α) = _
    rw [← h1, ← h2, hu_sf, hhom]; ring
  obtain ⟨rp, θ_p', hrp_pos, hrp_inf, hθp'_inf, _, _, hpull_p⟩ := hpull_theta θ_p
  have hgap_p'_inf : IsInfinitesimal (E_hi_n.supportTheta θ_p' - 1) := by
    have hrp_ge : (1 / 2 : T.carrier) ≤ rp := by
      have h := (isInfinitesimal_iff_lt.mp hrp_inf) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
    have heq : E_hi_n.supportTheta θ_p' - 1 = (E_hi.supportTheta θ_p - E_lo.supportTheta θ_p) * rp⁻¹ := by
      rw [hpull_p]; field_simp [hrp_pos.ne']
    rw [heq]; exact hgap_inf.mul_finite ⟨2, by rw [abs_of_pos (inv_pos.mpr hrp_pos), map_ofNat, inv_le_comm₀ hrp_pos two_pos]; simpa only [one_div] using hrp_ge⟩
  obtain ⟨φ₁', c_p', θ_n, hφ₁', hc_p', hθn_inf, hquad_n⟩ :=
    outer_wedge_unitDisk_of_not_innerOsc E_hi_n hsub_n harea_n hnot_osc_n θ_p' hgap_p'_inf
  obtain ⟨hrm_pos, hrm_inf, θ_m, hcm, hsm, hθmn_inf⟩ := nearId_angle_map hm11_inf hm12_inf hm22_inf θ_n
  set rm := sqrtU T ((m11 * cosU T θ_n) ^ 2 + (m12 * cosU T θ_n + m22 * sinU T θ_n) ^ 2)
  have hθm_inf : IsInfinitesimal (θ_m - θ_p) := by
    have heq : θ_m - θ_p = (θ_m - θ_n) + (θ_n - θ_p') + (θ_p' - θ_p) := by ring
    rw [heq]; exact (hθmn_inf.add hθn_inf).add hθp'_inf
  have hn11_ge : (9 / 10 : T.carrier) ≤ n11 := by
    have h := (isInfinitesimal_iff_lt.mp hn11_inf) (1 / 10) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
  have hn22_ge : (9 / 10 : T.carrier) ≤ n22 := by
    have h := (isInfinitesimal_iff_lt.mp hn22_inf) (1 / 10) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
  have hrm_ge : (9 / 10 : T.carrier) ≤ rm := by
    have h := (isInfinitesimal_iff_lt.mp hrm_inf) (1 / 10) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
  set φ₁ : ℝ := min (1 / 4) (φ₁' / 2)
  refine ⟨φ₁, c_p' / 32, θ_m, lt_min (by norm_num) (by positivity), by positivity, hθm_inf, fun θ hθ => ?_⟩
  obtain ⟨rθ, ψ, hr_pos, hr_inf, hψθ_inf, hcψ, hsψ, hpull⟩ := hpull_theta θ
  have hψ_in : |ψ - θ_p'| ≤ ofReal T φ₁' := by
    have htri : |ψ - θ_p'| ≤ |θ - θ_p| + |ψ - θ| + |θ_p' - θ_p| := by
      have : ψ - θ_p' = (θ - θ_p) + (ψ - θ) - (θ_p' - θ_p) := by ring
      rw [this]; linarith [abs_sub ((θ - θ_p) + (ψ - θ)) (θ_p' - θ_p), abs_add_le (θ - θ_p) (ψ - θ)]
    have h1 : |θ - θ_p| ≤ ofReal T (φ₁' / 2) := le_trans hθ ((ofReal_le_iff T).mpr (min_le_right _ _))
    have h2 := (isInfinitesimal_iff_lt.mp hψθ_inf) (φ₁' / 4) (by positivity)
    have h3 := (isInfinitesimal_iff_lt.mp hθp'_inf) (φ₁' / 4) (by positivity)
    rw [map_div₀, map_ofNat] at h1 h2 h3; linarith only [htri, h1, h2, h3]
  have hqn := hquad_n ψ hψ_in
  have hcross : sinU T (ψ - θ_n) = (n11 * n22 * rm / rθ) * sinU T (θ - θ_m) := by
    rw [sinU_sub, sinU_sub, hcψ, hsψ, hcm, hsm]
    dsimp only [n11, n12, n22]
    field_simp [hr_pos.ne', hrm_pos.ne', hm11_pos.ne', hm22_pos.ne']; ring
  have hr_le : rθ ≤ (11 / 10 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hr_inf) (1 / 10) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).2]
  have hr_ge : (1 / 2 : T.carrier) ≤ rθ := by
    have h := (isInfinitesimal_iff_lt.mp hr_inf) (1 / 2) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
  have hcoef_ge : (1 / 2 : T.carrier) ≤ n11 * n22 * rm / rθ := by
    have h12 : (81 / 100 : T.carrier) ≤ n11 * n22 := by nlinarith only [hn11_ge, hn22_ge]
    rw [le_div_iff₀ hr_pos]; nlinarith only [h12, hrm_ge, hr_le, hr_pos]
  have hθm_sm : |θ - θ_m| ≤ (1 / 2 : T.carrier) := by
    have h1 : |θ - θ_p| ≤ (1 / 4 : T.carrier) := le_trans hθ (by have := (ofReal_le_iff T).mpr (min_le_left (1 / 4) (φ₁' / 2)); rwa [map_div₀, map_one, map_ofNat] at this)
    have h2 := (isInfinitesimal_iff_lt.mp hθm_inf) (1 / 4) (by norm_num)
    rw [map_div₀, map_one, map_ofNat] at h2
    have htri : |θ - θ_m| ≤ |θ - θ_p| + |θ_m - θ_p| := by
      have : θ - θ_m = (θ - θ_p) - (θ_m - θ_p) := by ring
      rw [this]; exact abs_sub _ _
    linarith only [htri, h1, h2]
  have hsin_lb : (1 / 2 : T.carrier) * |θ - θ_m| ≤ |sinU T (θ - θ_m)| := by
    have hs_le : |sinU T (θ - θ_m)| ≤ (1 / 2 : T.carrier) := le_trans (abs_sinU_le T (θ - θ_m)) hθm_sm
    have h3 := (lift1_arcsin_props T (sinU T (θ - θ_m)) hs_le).2.2
    rw [lift1_arcsin_sinU T (θ - θ_m) hθm_sm] at h3
    linarith only [h3]
  have hψ_dist : (1 / 4 : T.carrier) * |θ - θ_m| ≤ |ψ - θ_n| := by
    have h1 := abs_sinU_le T (ψ - θ_n)
    rw [hcross, abs_mul, abs_of_pos (by linarith only [hcoef_ge] : (0 : T.carrier) < n11 * n22 * rm / rθ)] at h1
    have hm := mul_le_mul hcoef_ge hsin_lb (by positivity) (by linarith only [hcoef_ge])
    linarith only [h1, hm]
  have hsq_dist : (1 / 16 : T.carrier) * (θ - θ_m) ^ 2 ≤ (ψ - θ_n) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hψ_dist 2
    rw [mul_pow, sq_abs, sq_abs] at this; linarith only [this]
  rw [hpull]
  have hcp_pos : (0 : T.carrier) < ofReal T c_p' := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hc_p'
  have h1 : ofReal T c_p' * ((1 / 16 : T.carrier) * (θ - θ_m) ^ 2) ≤ E_hi_n.supportTheta ψ - 1 :=
    le_trans (mul_le_mul_of_nonneg_left hsq_dist hcp_pos.le) hqn
  have h2 := mul_le_mul hr_ge h1 (by positivity) hr_pos.le
  rw [map_div₀, map_ofNat]
  linarith only [h2, show (1 / 2 : T.carrier) * (ofReal T c_p' * ((1 / 16 : T.carrier) * (θ - θ_m) ^ 2)) =
    ofReal T c_p' / 32 * (θ - θ_m) ^ 2 by ring]

private lemma half_abs_le_abs_sinU_real (x : ℝ) (hx : |x| ≤ Real.pi / 2) :
    (1 / 2 : ℝ) * |x| ≤ |Real.sin x| := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → y ≤ Real.pi / 2 → (1 / 2 : ℝ) * y ≤ Real.sin y := fun y hy0 hy1 => by
    have h1 := Real.mul_le_sin hy0 hy1
    have h2 : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
    nlinarith
  by_cases hx0 : 0 ≤ x
  · rw [abs_of_nonneg hx0] at hx ⊢
    have h := hnonneg x hx0 hx
    rw [abs_of_nonneg (by linarith)]; exact h
  · push Not at hx0
    rw [abs_of_neg hx0] at hx ⊢
    have h := hnonneg (-x) (by linarith) hx
    rw [Real.sin_neg] at h
    rw [abs_of_nonpos (by linarith)]; linarith

/-- On `|x| ≤ π / 2`, `(1 / 2) * |x| ≤ |sinU T x|`. -/
private lemma half_abs_le_abs_sinU : (T : UltraTree) → ∀ x : T.carrier,
    |x| ≤ piU T / 2 → (1 / 2 : T.carrier) * |x| ≤ |sinU T x|
  | .real, x, hx => half_abs_le_abs_sinU_real x hx
  | .ultra F U, x, hx => by
      obtain ⟨fx, rfl⟩ := exists_mkU x
      simp only [piU, ofReal_ultra, mkU_abs, mkU_div, mkU_ofNat, mkU_le_iff] at hx
      simp only [sinU, lift1_ultra, mkU_mul, mkU_div, mkU_one, mkU_ofNat, mkU_abs, mkU_le_iff]
      exact hx.mono fun n hn => half_abs_le_abs_sinU (F n) (fx n) hn

/-- If `|θ - θ₀| ≤ π` and `(cos θ - cos θ₀)² + (sin θ - sin θ₀)²` is infinitesimal, then `θ - θ₀` is infinitesimal. -/
private lemma isInfinitesimal_angle_of_chord_inf {T : UltraTree} {θ₀ θ : T.carrier}
    (hwin : |θ - θ₀| ≤ piU T)
    (hch : IsInfinitesimal ((cosU T θ - cosU T θ₀) ^ 2 + (sinU T θ - sinU T θ₀) ^ 2)) :
    IsInfinitesimal (θ - θ₀) := by
  have hid : (cosU T θ - cosU T θ₀) ^ 2 + (sinU T θ - sinU T θ₀) ^ 2 = 4 * sinU T ((θ - θ₀) / 2) ^ 2 := by
    have hcs1 := cosU_sq_add_sinU_sq T θ
    have hcs2 := cosU_sq_add_sinU_sq T θ₀
    have hsub := cosU_sub T θ θ₀
    have hdbl : 1 - cosU T (θ - θ₀) = 2 * sinU T ((θ - θ₀) / 2) ^ 2 := by
      have := cosU_add T ((θ - θ₀) / 2) ((θ - θ₀) / 2)
      rw [show (θ - θ₀) / 2 + (θ - θ₀) / 2 = θ - θ₀ by ring] at this
      linarith [cosU_sq_add_sinU_sq T ((θ - θ₀) / 2)]
    linear_combination hcs1 + hcs2 + 2 * hsub + 2 * hdbl
  have h2pos : (0 : T.carrier) < 2 := by norm_num
  have hhalf_le : |(θ - θ₀) / 2| ≤ piU T / 2 := by rw [abs_div, abs_of_pos h2pos]; linarith
  have hsin_lb := half_abs_le_abs_sinU T ((θ - θ₀) / 2) hhalf_le
  have hsq_lb : (1 / 4 : T.carrier) * (θ - θ₀) ^ 2 ≤ (cosU T θ - cosU T θ₀) ^ 2 + (sinU T θ - sinU T θ₀) ^ 2 := by
    rw [hid]
    have h := pow_le_pow_left₀ (by positivity) hsin_lb 2
    rw [mul_pow, sq_abs, sq_abs, div_pow] at h
    linarith
  rw [isInfinitesimal_iff_lt]; intro ε hε
  have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
  have h := (isInfinitesimal_iff_lt.mp hch) (ε ^ 2 / 4) (by positivity)
  rw [abs_of_nonneg (by positivity), map_div₀, map_pow, map_ofNat] at h
  have hsq : |θ - θ₀| ^ 2 < (ofReal T ε) ^ 2 := by rw [sq_abs]; linarith
  nlinarith only [hsq, abs_nonneg (θ - θ₀), hεT]

/-- Area-pinched sub-ellipse preserves `aMax` up to factor `1 / 2`:
if `e₁ ⊆ e₂` and `IsInfinitesimal (e₂.area / e₁.area - 1)`, then `(1 / 2) * e₂.aMax ≤ e₁.aMax`. -/
private lemma half_aMax_le_of_area_pinch {T : UltraTree} {e₁ e₂ : ShapeEllipseU T}
    (hsub : e₁.toSet ⊆ e₂.toSet) (hpinch : IsInfinitesimal (e₂.area / e₁.area - 1)) :
    (1 / 2 : T.carrier) * e₂.aMax ≤ e₁.aMax := by
  set H := e₂.northNorm e₁
  have he2u : e₂.northNorm e₂ = unitDisk T := northNorm_self_eq_unitDisk e₂
  have hHB : H.toSet ⊆ unitDisk2DU T := by
    rw [← unitDisk_toSet, ← he2u]; dsimp only [H, northNorm]; rw [affineMap_subset_iff]; exact hsub
  have hH_pinch : IsInfinitesimal ((unitDisk T).area / H.area - 1) := by
    have h1 : (unitDisk T).area / H.area = e₂.area / e₁.area := by
      rw [← he2u]; dsimp only [H, northNorm]
      rw [affineMap_area, affineMap_area]
      have hd : |sqrtU T (e₂.s22 / e₂.det) * (1 / sqrtU T e₂.s22) - -e₂.s12 / sqrtU T (e₂.s22 * e₂.det) * 0| ≠ 0 := by
        simp only [mul_zero, sub_zero]
        exact (abs_pos.mpr (mul_ne_zero (sqrtU_pos T (div_pos e₂.s22_pos e₂.det_pos)).ne' (one_div_ne_zero (sqrtU_pos T e₂.s22_pos).ne'))).ne'
      exact mul_div_mul_left _ _ hd
    rwa [h1]
  obtain ⟨hη0, hη_inf, hH_nd⟩ := nearDisk_of_area_pinch hHB hH_pinch
  have hη_sm : 2 * (1 - sqrtU T H.det) ≤ (1 / 2 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hη_inf) (1 / 2) (by norm_num)
    rw [abs_of_nonneg hη0, map_div₀, map_one, map_ofNat] at h; exact h.le
  -- `B(0, 1/2) ⊆ H`, so pulling back by `(e₂.northNorm)⁻¹` gives `(1/2) * e₂.halfWidth u ≤ e₁.halfWidth u`!
  set Bh := (unitDisk T).affineMap (1 / 2) 0 0 (1 / 2) 0 0 (by norm_num)
  have hBh_sub : Bh.toSet ⊆ H.toSet := by
    rw [subset_iff_supportTheta_le]; intro θ
    have h1 : Bh.supportTheta θ = 1 / 2 := by
      dsimp only [Bh, supportTheta, supportFn, halfWidth, quadForm, affineMap, unitDisk]
      simp only [zero_mul, mul_zero, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0)]
      have : 1 * (1 / 2 : T.carrier) ^ 2 * cosU T θ ^ 2 + 1 * (1 / 2 : T.carrier) ^ 2 * sinU T θ ^ 2 = (1 / 2) ^ 2 := by
        linear_combination (1 / 4 : T.carrier) * cosU_sq_add_sinU_sq T θ
      rw [this, sqrtU_sq_eq_abs, abs_of_pos (by norm_num : (0 : T.carrier) < 1 / 2)]
    rw [h1]; linarith [(abs_le.mp (hH_nd θ)).1, hη_sm]
  -- Invert `e₂.northNorm`!
  set m11 := sqrtU T (e₂.s22 / e₂.det); set m12 := -e₂.s12 / sqrtU T (e₂.s22 * e₂.det); set m22 := 1 / sqrtU T e₂.s22
  have hm11_pos : 0 < m11 := sqrtU_pos T (div_pos e₂.s22_pos e₂.det_pos)
  have hm22_pos : 0 < m22 := one_div_pos.mpr (sqrtU_pos T e₂.s22_pos)
  set n11 := 1 / m11; set n12 := -m12 / (m11 * m22); set n22 := 1 / m22
  have hdetN : n11 * n22 - n12 * 0 ≠ 0 := by
    simp only [mul_zero, sub_zero]; exact mul_ne_zero (one_div_pos.mpr hm11_pos).ne' (one_div_pos.mpr hm22_pos).ne'
  have hinv : ∀ e : ShapeEllipseU T, (e₂.northNorm e).affineMap n11 n12 0 n22 e₂.cx e₂.cy hdetN = e :=
    fun e => northNorm_inv_affineMap e₂ e hdetN
  set e₂_half := Bh.affineMap n11 n12 0 n22 e₂.cx e₂.cy hdetN
  have he2h_sub : e₂_half.toSet ⊆ e₁.toSet := by
    rw [← hinv e₁]; exact (affineMap_subset_iff _ _ _ _ _ _ _ _ _).mpr hBh_sub
  have he2h_hw : ∀ u : T.carrier × T.carrier, e₂_half.halfWidth u = (1 / 2 : T.carrier) * e₂.halfWidth u := fun u => by
    have h1 := congrArg (fun e => e.quadForm u) (hinv e₂)
    rw [he2u] at h1
    have hq : e₂_half.quadForm u = (1 / 4 : T.carrier) * e₂.quadForm u := by
      rw [← h1]; dsimp only [e₂_half, Bh, unitDisk, affineMap, quadForm]; ring
    dsimp only [halfWidth]; rw [hq, show (1 / 4 : T.carrier) = (1 / 2) ^ 2 by norm_num,
      sqrtU_mul T (by positivity), sqrtU_sq_eq_abs, abs_of_pos (by norm_num : (0 : T.carrier) < 1 / 2)]
  obtain ⟨ψ, hmax2, _⟩ := exists_principal_angle e₂
  have h1 := (subset_iff_supportFn_le T e₂_half e₁).mp he2h_sub (cosU T ψ, sinU T ψ)
  have h2 := (subset_iff_supportFn_le T e₂_half e₁).mp he2h_sub (-cosU T ψ, -sinU T ψ)
  have hneg1 : e₁.halfWidth (-cosU T ψ, -sinU T ψ) = e₁.halfWidth (cosU T ψ, sinU T ψ) := by dsimp only [halfWidth, quadForm]; congr 1; ring
  have hnegh : e₂_half.halfWidth (-cosU T ψ, -sinU T ψ) = e₂_half.halfWidth (cosU T ψ, sinU T ψ) := by dsimp only [halfWidth, quadForm]; congr 1; ring
  dsimp only [supportFn] at h1 h2; rw [hneg1, hnegh] at h2
  have hle_hw : e₂_half.halfWidth (cosU T ψ, sinU T ψ) ≤ e₁.halfWidth (cosU T ψ, sinU T ψ) := by linarith
  rw [he2h_hw, hmax2] at hle_hw
  have hle_aMax : e₁.halfWidth (cosU T ψ, sinU T ψ) ≤ e₁.aMax := by
    obtain ⟨ψ₁, hdec1⟩ := exists_principal_angle_decomp e₁
    have hq : e₁.quadForm (cosU T ψ, sinU T ψ) ≤ e₁.aMax ^ 2 := by
      rw [hdec1 ψ]; have hba := aMin_le_aMax T e₁; have hb := aMin_pos T e₁
      have : e₁.aMin ^ 2 ≤ e₁.aMax ^ 2 := by nlinarith only [hba, hb]
      nlinarith only [cosU_sq_add_sinU_sq T (ψ - ψ₁), this, sq_nonneg (sinU T (ψ - ψ₁))]
    have := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos (aMax_pos T e₁)] at this
  linarith

/-- Unified 5-vertex closure on a normalized `[4]³` subgrid `G : (Fin 3 → Fin 4) → Fin 3 → ShapeEllipseU T`. -/
private lemma nonosc_close_on_4cube {T : UltraTree}
    (G : (Fin 3 → Fin 4) → Fin 3 → ShapeEllipseU T)
    (hord : ∀ (x y : Fin 3 → Fin 4) (a b : Fin 3), (x ≤ y ∧ a ≤ b) ↔ (G x a).toSet ⊆ (G y b).toSet)
    {η : T.carrier} (hη0 : 0 ≤ η) (hη_inf : IsInfinitesimal η)
    (hnd : ∀ x : Fin 3 → Fin 4, (G x 1).nearDisk η)
    {I_lo I_hi : T.carrier → Prop} {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    {θ_lo θ_hi : T.carrier}
    (hquad_lo : ∀ θ, I_lo θ → ofReal T c_lo * (θ - θ_lo) ^ 2 ≤
      (G ![2, 2, 2] 1).supportTheta θ - (G ![2, 2, 2] 0).supportTheta θ)
    (hquad_hi : ∀ θ, I_hi θ → ofReal T c_hi * (θ - θ_hi) ^ 2 ≤
      (G ![0, 2, 2] 2).supportTheta θ - (G ![0, 2, 2] 1).supportTheta θ)
    (ψ₁ ψ₂ αM γM : T.carrier)
    (hψ₁_lo : I_lo ψ₁) (hψ₁_hi : I_hi ψ₁)
    (hψ₁_wit : (G ![1, 3, 3] 2).supportTheta ψ₁ < (G ![2, 0, 0] 0).supportTheta ψ₁)
    (hψ₂_lo : I_lo ψ₂)
    (hψ₂_wit : (G ![3, 1, 3] 2).supportTheta ψ₂ < (G ![0, 2, 0] 0).supportTheta ψ₂)
    (hαM_hi : I_hi αM)
    (hαM_wit : (G ![2, 2, 2] 2).supportTheta αM < (G ![0, 3, 0] 0).supportTheta αM)
    (hγM_hi : I_hi γM)
    (hγM_wit : (G ![0, 3, 2] 2).supportTheta γM < (G ![1, 2, 0] 0).supportTheta γM) :
    False := by
  have hη_le1 : η ≤ 1 := by
    have h := (isInfinitesimal_iff_lt.mp hη_inf) 1 one_pos; rw [abs_of_nonneg hη0, map_one] at h; exact h.le
  have h1p_pos : (0 : T.carrier) < 1 + η := by linarith
  set sc : T.carrier := (1 + η)⁻¹
  have hsc_pos : 0 < sc := inv_pos.mpr h1p_pos
  have hsc_ge : (1 / 2 : T.carrier) ≤ sc := by
    dsimp only [sc]; rw [one_div, inv_le_inv₀ two_pos h1p_pos]; linarith
  have hdet_sc : sc * sc - 0 * 0 ≠ 0 := by
    have hsq : sc * sc - 0 * 0 = sc ^ 2 := by ring
    rw [hsq]; positivity
  set Gs : (Fin 3 → Fin 4) → Fin 3 → ShapeEllipseU T := fun x a => (G x a).affineMap sc 0 0 sc 0 0 hdet_sc
  have hGs_sup : ∀ x a θ, (Gs x a).supportTheta θ = sc * (G x a).supportTheta θ := fun x a θ => by
    dsimp only [Gs, supportTheta, supportFn, halfWidth, quadForm, affineMap]
    simp only [zero_mul, mul_zero, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0)]
    have h1 : (G x a).s11 * sc ^ 2 * cosU T θ ^ 2 + 2 * ((G x a).s12 * (sc * sc)) * cosU T θ * sinU T θ +
        (G x a).s22 * sc ^ 2 * sinU T θ ^ 2 =
        sc ^ 2 * ((G x a).s11 * cosU T θ ^ 2 + 2 * (G x a).s12 * cosU T θ * sinU T θ + (G x a).s22 * sinU T θ ^ 2) := by ring
    rw [h1, sqrtU_mul T (sq_nonneg sc), sqrtU_sq_eq_abs, abs_of_pos hsc_pos]; ring
  have hGs_sub : ∀ x y a b, x ≤ y → a ≤ b → (Gs x a).toSet ⊆ (Gs y b).toSet := fun x y a b hxy hab =>
    (affineMap_subset_iff _ _ _ _ _ _ _ _ _).mpr ((hord x y a b).mp ⟨hxy, hab⟩)
  have hGs_subB : ∀ x, (Gs x 1).toSet ⊆ unitDisk2DU T := fun x => by
    rw [← unitDisk_toSet, subset_iff_supportTheta_le]; intro θ
    rw [unitDisk_supportTheta, hGs_sup]
    have h1 := (abs_le.mp (hnd x θ)).2
    rw [show sc * (G x 1).supportTheta θ = (G x 1).supportTheta θ / (1 + η) by rw [div_eq_mul_inv, mul_comm], div_le_one h1p_pos]
    linarith
  have hGs_nd : ∀ x, (Gs x 1).nearDisk (2 * η) := fun x θ => by
    rw [hGs_sup]; have h1 := abs_le.mp (hnd x θ)
    have hdiv : sc * (G x 1).supportTheta θ - 1 = ((G x 1).supportTheta θ - 1 - η) / (1 + η) := by
      dsimp only [sc]; field_simp [h1p_pos.ne']; ring
    rw [hdiv, abs_div, abs_of_pos h1p_pos, div_le_iff₀ h1p_pos]
    have hnum : |(G x 1).supportTheta θ - 1 - η| ≤ 2 * η := by rw [abs_le]; constructor <;> linarith
    nlinarith only [hnum, hη0]
  have h2η_inf : IsInfinitesimal (2 * η) := by
    rw [show (2 : T.carrier) * η = η * ofReal T 2 by rw [map_ofNat]; ring]
    exact hη_inf.mul_finite (isFinite_ofReal T 2)
  have hGs_le : ∀ x y a b θ, x ≤ y → a ≤ b → (Gs x a).supportTheta θ ≤ (Gs y b).supportTheta θ := fun x y a b θ hxy hab =>
    (subset_iff_supportTheta_le T _ _).mp (hGs_sub x y a b hxy hab) θ
  have hGs_lt : ∀ x y a b θ, (G x a).supportTheta θ < (G y b).supportTheta θ → (Gs x a).supportTheta θ < (Gs y b).supportTheta θ := fun x y a b θ h => by
    rw [hGs_sup, hGs_sup]; exact mul_lt_mul_of_pos_left h hsc_pos
  have hle_dec : ∀ (x y : Fin 3 → Fin 4), (∀ i : Fin 3, x i ≤ y i) → x ≤ y := fun _ _ h => h
  refine wedge_five_witness_two_arcs (T := T)
    (Em := Gs ![0, 2, 2] 1) (Eu := Gs ![1, 2, 2] 1) (Ew := Gs ![2, 2, 2] 1)
    (Ey := Gs ![2, 1, 2] 1) (Ez := Gs ![0, 3, 2] 1)
    (Ew_lo := Gs ![2, 2, 2] 0) (Em_hi := Gs ![0, 2, 2] 2)
    (η := 2 * η) (by linarith) h2η_inf
    (hGs_sub _ _ _ _ (hle_dec _ _ (by decide)) le_rfl)
    (hGs_sub _ _ _ _ (hle_dec _ _ (by decide)) le_rfl)
    (hGs_sub _ _ _ _ (hle_dec _ _ (by decide)) le_rfl)
    (hGs_sub _ _ _ _ (hle_dec _ _ (by decide)) le_rfl)
    (hGs_subB _) (hGs_subB _)
    (hGs_nd _) (hGs_nd _) (hGs_nd _) (hGs_nd _) (hGs_nd _)
    (I_lo := I_lo) (I_hi := I_hi) (c_lo := c_lo / 2) (c_hi := c_hi / 2) (by positivity) (by positivity)
    (θ_lo := θ_lo) (θ_hi := θ_hi)
    (fun θ hI => by
      rw [hGs_sup, hGs_sup, ← mul_sub, map_div₀, map_ofNat]
      have h1 := hquad_lo θ hI
      have hc_pos : (0 : T.carrier) < ofReal T c_lo := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hc_lo
      have h2 := mul_le_mul hsc_ge h1 (by positivity) hsc_pos.le
      linarith only [h2, show (1 / 2 : T.carrier) * (ofReal T c_lo * (θ - θ_lo) ^ 2) = ofReal T c_lo / 2 * (θ - θ_lo) ^ 2 by ring])
    (fun θ hI => by
      rw [hGs_sup, hGs_sup, ← mul_sub, map_div₀, map_ofNat]
      have h1 := hquad_hi θ hI
      have hc_pos : (0 : T.carrier) < ofReal T c_hi := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hc_hi
      have h2 := mul_le_mul hsc_ge h1 (by positivity) hsc_pos.le
      linarith only [h2, show (1 / 2 : T.carrier) * (ofReal T c_hi * (θ - θ_hi) ^ 2) = ofReal T c_hi / 2 * (θ - θ_hi) ^ 2 by ring])
    -- J1 at `ψ₂`: `y = (2,1,2,1) ≤ (3,1,3,2) < (0,2,0,0) ≤ min((0,2,2,1), (2,2,2,0))`!
    ⟨ψ₂, hψ₂_lo,
      lt_of_le_of_lt (hGs_le _ _ _ _ ψ₂ (hle_dec _ _ (by decide)) (by decide))
        (lt_of_lt_of_le (hGs_lt _ _ _ _ ψ₂ hψ₂_wit) (hGs_le _ _ _ _ ψ₂ (hle_dec _ _ (by decide)) (by decide))),
      lt_of_le_of_lt (hGs_le _ _ _ _ ψ₂ (hle_dec _ _ (by decide)) (by decide))
        (lt_of_lt_of_le (hGs_lt _ _ _ _ ψ₂ hψ₂_wit) (hGs_le _ _ _ _ ψ₂ (hle_dec _ _ (by decide)) le_rfl))⟩
    -- J2 at `ψ₁`: `u = (1,2,2,1) ≤ (1,3,3,2) < (2,0,0,0) ≤ min((2,1,2,1), (2,2,2,0))`!
    ⟨ψ₁, hψ₁_lo,
      lt_of_le_of_lt (hGs_le _ _ _ _ ψ₁ (hle_dec _ _ (by decide)) (by decide))
        (lt_of_lt_of_le (hGs_lt _ _ _ _ ψ₁ hψ₁_wit) (hGs_le _ _ _ _ ψ₁ (hle_dec _ _ (by decide)) (by decide))),
      lt_of_le_of_lt (hGs_le _ _ _ _ ψ₁ (hle_dec _ _ (by decide)) (by decide))
        (lt_of_lt_of_le (hGs_lt _ _ _ _ ψ₁ hψ₁_wit) (hGs_le _ _ _ _ ψ₁ (hle_dec _ _ (by decide)) le_rfl))⟩
    -- M1 at `αM`: `max((2,2,2,1), (0,2,2,2)) ≤ (2,2,2,2) < (0,3,0,0) ≤ (0,3,2,1) = z`!
    ⟨αM, hαM_hi,
      lt_of_le_of_lt (hGs_le _ _ _ _ αM le_rfl (by decide))
        (lt_of_lt_of_le (hGs_lt _ _ _ _ αM hαM_wit) (hGs_le _ _ _ _ αM (hle_dec _ _ (by decide)) (by decide))),
      lt_of_le_of_lt (hGs_le _ _ _ _ αM (hle_dec _ _ (by decide)) le_rfl)
        (lt_of_lt_of_le (hGs_lt _ _ _ _ αM hαM_wit) (hGs_le _ _ _ _ αM (hle_dec _ _ (by decide)) (by decide)))⟩
    -- M2 at `γM`: `max((0,3,2,1), (0,2,2,2)) ≤ (0,3,2,2) < (1,2,0,0) ≤ (1,2,2,1) = u`!
    ⟨γM, hγM_hi,
      lt_of_le_of_lt (hGs_le _ _ _ _ γM le_rfl (by decide))
        (lt_of_lt_of_le (hGs_lt _ _ _ _ γM hγM_wit) (hGs_le _ _ _ _ γM (hle_dec _ _ (by decide)) (by decide))),
      lt_of_le_of_lt (hGs_le _ _ _ _ γM (hle_dec _ _ (by decide)) le_rfl)
        (lt_of_lt_of_le (hGs_lt _ _ _ _ γM hγM_wit) (hGs_le _ _ _ _ γM (hle_dec _ _ (by decide)) (by decide)))⟩
    -- Bridge at `ψ₁`: `(0,2,2,2) ≤ (1,3,3,2) < (2,0,0,0) ≤ (2,2,2,0)`!
    ⟨ψ₁, hψ₁_lo, hψ₁_hi,
      lt_of_le_of_lt (hGs_le _ _ _ _ ψ₁ (hle_dec _ _ (by decide)) le_rfl)
        (lt_of_lt_of_le (hGs_lt _ _ _ _ ψ₁ hψ₁_wit) (hGs_le _ _ _ _ ψ₁ (hle_dec _ _ (by decide)) le_rfl))⟩

private lemma perm_vec3_eq {α : Type*} (σ : Equiv.Perm (Fin 3)) (k : Fin 3) (a b : α) :
    (fun j : Fin 3 => if σ.symm j = k then a else b) =
      (if σ k = 0 then ![a, b, b] else if σ k = 1 then ![b, a, b] else ![b, b, a]) := by
  ext j
  have h0 : σ k = 0 ∨ σ k = 1 ∨ σ k = 2 := by generalize σ k = m; fin_cases m <;> simp
  rcases h0 with h | h | h <;> fin_cases j <;> simp [Equiv.symm_apply_eq, h]

set_option maxHeartbeats 2400000 in
/-- **Theorem 3.7 (`thm:nonosc`):** Complete refutation of non-osculating 3-slice single-axis
configurations on `[nonosc_N]³ × Fin 3` via Cases (A1) singleton shadow (`lem_3_5_two_basin`)
and (A2) chord shadow (`lem_3_6_chord_basin` + 8-color `product_ramsey_box_proved`), both closed
by `outer_wedge_of_not_innerOsc` + `nonosc_close_on_4cube`. -/
theorem thm_3_7_nonosc {T : UltraTree}
    (E : (Fin 3 → Fin nonosc_N) → Fin 3 → ShapeEllipseU T)
    (hord : ∀ (x y : Fin 3 → Fin nonosc_N) (a b : Fin 3),
      (x ≤ y ∧ a ≤ b) ↔ (E x a).toSet ⊆ (E y b).toSet)
    (harea : ∀ (x y : Fin 3 → Fin nonosc_N) (a b : Fin 3),
      a < b → IsLittleO (E x a).area (E y b).area)
    (hpinch : ∀ (x y : Fin 3 → Fin nonosc_N) (a : Fin 3),
      x ≤ y → IsInfinitesimal ((E y a).area / (E x a).area - 1))
    (hnot_osc_01 : ∀ x : Fin 3 → Fin nonosc_N, ¬ IsInnerCurvOsc (E x 0) (E x 1))
    (hnot_osc_12 : ∀ x : Fin 3 → Fin nonosc_N, ¬ IsInnerCurvOsc (E x 1) (E x 2)) :
    False := by
  have hN4 : 4 ≤ nonosc_N := nonosc_N_ge_4
  set topN : Fin 3 → Fin nonosc_N := fun _ => ⟨nonosc_N - 1, by omega⟩
  set botN : Fin 3 → Fin nonosc_N := fun _ => ⟨0, by omega⟩
  set E_top := E topN 1
  set F : (Fin 3 → Fin nonosc_N) → Fin 3 → ShapeEllipseU T := fun x a => E_top.northNorm (E x a)
  have hF_top1 : F topN 1 = unitDisk T := northNorm_self_eq_unitDisk E_top
  have hF_ord : ∀ x y a b, (x ≤ y ∧ a ≤ b) ↔ (F x a).toSet ⊆ (F y b).toSet := fun x y a b => by
    dsimp only [F, northNorm]; rw [affineMap_subset_iff]; exact hord x y a b
  have hdet_top_ne : sqrtU T (E_top.s22 / E_top.det) * (1 / sqrtU T E_top.s22) -
      -E_top.s12 / sqrtU T (E_top.s22 * E_top.det) * 0 ≠ 0 := by
    simp only [mul_zero, sub_zero]
    exact mul_ne_zero (sqrtU_pos T (div_pos E_top.s22_pos E_top.det_pos)).ne' (one_div_ne_zero (sqrtU_pos T E_top.s22_pos).ne')
  have hF_area_eq : ∀ x a, (F x a).area = |sqrtU T (E_top.s22 / E_top.det) * (1 / sqrtU T E_top.s22) -
      -E_top.s12 / sqrtU T (E_top.s22 * E_top.det) * 0| * (E x a).area := fun x a => by
    dsimp only [F, northNorm]; exact affineMap_area _ _ _ _ _ _ _ _
  have hF_area : ∀ x y a b, a < b → IsLittleO (F x a).area (F y b).area := fun x y a b hab => by
    rw [isLittleO_pos_iff (F x a).area_pos.le (F y b).area_pos]; intro C hC
    have h1 := (isLittleO_pos_iff (E x a).area_pos.le (E y b).area_pos).mp (harea x y a b hab) C hC
    rw [hF_area_eq, hF_area_eq]
    have hdp := abs_pos.mpr hdet_top_ne
    have h2 := mul_le_mul_of_nonneg_left h1 hdp.le
    linarith only [h2, show |sqrtU T (E_top.s22 / E_top.det) * (1 / sqrtU T E_top.s22) - -E_top.s12 / sqrtU T (E_top.s22 * E_top.det) * 0| *
      (ofReal T C * (E x a).area) = ofReal T C * (|sqrtU T (E_top.s22 / E_top.det) * (1 / sqrtU T E_top.s22) -
      -E_top.s12 / sqrtU T (E_top.s22 * E_top.det) * 0| * (E x a).area) by ring]
  have hF_pinch : ∀ x y a, x ≤ y → IsInfinitesimal ((F y a).area / (F x a).area - 1) := fun x y a hxy => by
    have hrat : (F y a).area / (F x a).area = (E y a).area / (E x a).area := by
      rw [hF_area_eq, hF_area_eq]; exact mul_div_mul_left _ _ (abs_pos.mpr hdet_top_ne).ne'
    rw [hrat]; exact hpinch x y a hxy
  have hF_not01 : ∀ x, ¬ IsInnerCurvOsc (F x 0) (F x 1) := fun x => by
    dsimp only [F, northNorm]; rw [isInnerCurvOsc_affineMap]; exact hnot_osc_01 x
  have hF_not12 : ∀ x, ¬ IsInnerCurvOsc (F x 1) (F x 2) := fun x => by
    dsimp only [F, northNorm]; rw [isInnerCurvOsc_affineMap]; exact hnot_osc_12 x
  have hbot_le : ∀ x : Fin 3 → Fin nonosc_N, botN ≤ x := fun x j => Nat.zero_le (x j).1
  have hle_top : ∀ x : Fin 3 → Fin nonosc_N, x ≤ topN := fun x j => by change (x j).1 ≤ nonosc_N - 1; have := (x j).2; omega
  -- `F botN 1 ⊆ F x 1 ⊆ F topN 1 = unitDisk T` gives uniform `η_F`-nearDisk on slice `1`!
  obtain ⟨hηF0, hηF_inf, hbot_nd⟩ := nearDisk_of_area_pinch (e := F botN 1)
    (by rw [← unitDisk_toSet, ← hF_top1]; exact (hF_ord botN topN 1 1).mp ⟨hbot_le topN, le_rfl⟩)
    (by rw [← hF_top1]; exact hF_pinch botN topN 1 (hbot_le topN))
  set ηF : T.carrier := 2 * (1 - sqrtU T (F botN 1).det)
  have hF_nd : ∀ x : Fin 3 → Fin nonosc_N, (F x 1).nearDisk ηF := fun x θ => by
    have h1 := (subset_iff_supportTheta_le T _ _).mp ((hF_ord botN x 1 1).mp ⟨hbot_le x, le_rfl⟩) θ
    have h2 := (subset_iff_supportTheta_le T _ _).mp ((hF_ord x topN 1 1).mp ⟨hle_top x, le_rfl⟩) θ
    rw [hF_top1, unitDisk_supportTheta] at h2
    have hb := (abs_le.mp (hbot_nd θ)).1
    rw [abs_le]; constructor <;> linarith
  -- Helper: witness extraction for `¬(x ≤ y)` on `F`: `∃ θ, (F y 2).supportTheta θ < (F x 0).supportTheta θ`!
  have hwit_F : ∀ x y : Fin 3 → Fin nonosc_N, ¬(x ≤ y) →
      ∃ θ : T.carrier, (F y 2).supportTheta θ < (F x 0).supportTheta θ := fun x y hnot => by
    have hnsub : ¬((F x 0).toSet ⊆ (F y 2).toSet) := fun h => hnot ((hF_ord x y 0 2).mpr h).1
    rw [subset_iff_supportTheta_le] at hnsub; push Not at hnsub; exact hnsub
  -- Helper: re-normalize any `[4]³` subgrid `emb : Fin 3 → Fin 4 → Fin nonosc_N` at `(2, 2, 2, 1)`!
  -- Now split into Case A1 (`IsInfinitesimal (F topN 0).aMax`) vs Case A2 (`¬ IsInfinitesimal (F topN 0).aMax`)!
  by_cases hA1 : IsInfinitesimal (F topN 0).aMax
  · -- ========================================================================
    -- CASE (A1): SINGLETON SHADOW (`IsInfinitesimal (F topN 0).aMax`)
    -- ========================================================================
    -- Take the first `[4]³` subgrid `e4 x a := F (fun j => ⟨(x j).1, by omega⟩) a` and renormalize at `w := ![2, 2, 2]`!
    set emb4 : Fin 3 → Fin 4 → Fin nonosc_N := fun _ i => ⟨i.1, by omega⟩
    set Ew_ref := F (fun j => emb4 j 2) 1
    set G : (Fin 3 → Fin 4) → Fin 3 → ShapeEllipseU T := fun x a => Ew_ref.northNorm (F (fun j => emb4 j (x j)) a)
    have hG_w1 : G ![2, 2, 2] 1 = unitDisk T := by
      have heq : (fun j : Fin 3 => emb4 j ((![2, 2, 2] : Fin 3 → Fin 4) j)) = fun j => emb4 j 2 := by
        ext j; fin_cases j <;> rfl
      dsimp only [G]; rw [heq]; exact northNorm_self_eq_unitDisk Ew_ref
    have hG_ord : ∀ x y a b, (x ≤ y ∧ a ≤ b) ↔ (G x a).toSet ⊆ (G y b).toSet := fun x y a b => by
      dsimp only [G, northNorm]; rw [affineMap_subset_iff, ← hF_ord]
      constructor
      · rintro ⟨hxy, hab⟩; exact ⟨fun j => hxy j, hab⟩
      · rintro ⟨hxy, hab⟩; exact ⟨fun j => hxy j, hab⟩
    have hdet_w_ne : sqrtU T (Ew_ref.s22 / Ew_ref.det) * (1 / sqrtU T Ew_ref.s22) -
        -Ew_ref.s12 / sqrtU T (Ew_ref.s22 * Ew_ref.det) * 0 ≠ 0 := by
      simp only [mul_zero, sub_zero]
      exact mul_ne_zero (sqrtU_pos T (div_pos Ew_ref.s22_pos Ew_ref.det_pos)).ne' (one_div_ne_zero (sqrtU_pos T Ew_ref.s22_pos).ne')
    have hG_area_eq : ∀ x a, (G x a).area = |sqrtU T (Ew_ref.s22 / Ew_ref.det) * (1 / sqrtU T Ew_ref.s22) -
        -Ew_ref.s12 / sqrtU T (Ew_ref.s22 * Ew_ref.det) * 0| * (F (fun j => emb4 j (x j)) a).area := fun x a => by
      dsimp only [G, northNorm]; exact affineMap_area _ _ _ _ _ _ _ _
    have hG_area : ∀ x y a b, a < b → IsLittleO (G x a).area (G y b).area := fun x y a b hab => by
      rw [isLittleO_pos_iff (G x a).area_pos.le (G y b).area_pos]; intro C hC
      have h1 := (isLittleO_pos_iff (F (fun j => emb4 j (x j)) a).area_pos.le (F (fun j => emb4 j (y j)) b).area_pos).mp (hF_area _ _ a b hab) C hC
      rw [hG_area_eq, hG_area_eq]
      have hdp := abs_pos.mpr hdet_w_ne
      have h2 := mul_le_mul_of_nonneg_left h1 hdp.le
      linarith only [h2, show |sqrtU T (Ew_ref.s22 / Ew_ref.det) * (1 / sqrtU T Ew_ref.s22) -
        -Ew_ref.s12 / sqrtU T (Ew_ref.s22 * Ew_ref.det) * 0| * (ofReal T C * (F (fun j => emb4 j (x j)) a).area) =
        ofReal T C * (|sqrtU T (Ew_ref.s22 / Ew_ref.det) * (1 / sqrtU T Ew_ref.s22) -
        -Ew_ref.s12 / sqrtU T (Ew_ref.s22 * Ew_ref.det) * 0| * (F (fun j => emb4 j (x j)) a).area) by ring]
    have hG_pinch : ∀ x y a, x ≤ y → IsInfinitesimal ((G y a).area / (G x a).area - 1) := fun x y a hxy => by
      have hrat : (G y a).area / (G x a).area = (F (fun j => emb4 j (y j)) a).area / (F (fun j => emb4 j (x j)) a).area := by
        rw [hG_area_eq, hG_area_eq]; exact mul_div_mul_left _ _ (abs_pos.mpr hdet_w_ne).ne'
      rw [hrat]; exact hF_pinch _ _ a (fun j => hxy j)
    have hG_not01 : ∀ x, ¬ IsInnerCurvOsc (G x 0) (G x 1) := fun x => by
      dsimp only [G, northNorm]; rw [isInnerCurvOsc_affineMap]; exact hF_not01 _
    have hG_not12 : ∀ x, ¬ IsInnerCurvOsc (G x 1) (G x 2) := fun x => by
      dsimp only [G, northNorm]; rw [isInnerCurvOsc_affineMap]; exact hF_not12 _
    -- Uniform `ηG`-nearDisk on slice `1` of `G` (since `G (3,3,3) 1 ⊇ G (2,2,2) 1 = B²` and `G (0,0,0) 1 ⊆ G (2,2,2) 1 = B²`)!
    -- Apply `nearDisk_of_area_pinch` to `G (0,0,0) 1 ⊆ B²` and `G_top_inv := (G (3,3,3) 1).northNorm (G (2,2,2) 1)`!
    -- Even simpler: `Ew_ref ⊆ F topN 1 = B²`, so `G (3,3,3) 1 ⊆ Ew_ref.northNorm (F topN 1)`:
    -- Since `F (botN) 1 ⊆ Ew_ref ⊆ F topN 1 = B²` and `area(F topN 1)/area(Ew_ref) = 1 + o(1)`:
    -- In fact, `G (0,0,0) 1 ⊆ unitDisk T = G (2,2,2) 1 ⊆ G (3,3,3) 1`, and for ANY `e ⊇ unitDisk T` with `e.area / π = 1 + o(1)`:
    -- `e.aMin ≥ 1` and `e.aMax = √(e.det) / e.aMin ≤ √(e.det) = 1 + o(1)`, and `|e.cx cos + e.cy sin| ≤ e.aMax - 1`?
    -- Check! `e ⊇ B²` ⇒ `h_e(θ) ≥ 1` and `h_e(θ) + h_e(θ + π) = 2 w_e(θ) ≤ 2 aMax`, so `1 ≤ h_e(θ) ≤ 2 aMax - 1 = 1 + 2 (aMax - 1)`!!
    -- WHOA!! `1 ≤ h_e(θ) ≤ 2 * sqrtU T e.det - 1` FOR EVERY `e ⊇ B²`!! THAT'S 5 LINES!!
    have hG_nd_ex : ∃ ηG : T.carrier, 0 ≤ ηG ∧ IsInfinitesimal ηG ∧ ∀ x : Fin 3 → Fin 4, (G x 1).nearDisk ηG := by
      have h0_sub : (G ![0, 0, 0] 1).toSet ⊆ unitDisk2DU T := by
        rw [← unitDisk_toSet, ← hG_w1]; exact (hG_ord ![0, 0, 0] ![2, 2, 2] 1 1).mp ⟨fun j => by fin_cases j <;> decide, le_rfl⟩
      obtain ⟨hη1_nn, hη1_inf, hη1_nd⟩ := nearDisk_of_area_pinch h0_sub
        (by rw [← hG_w1]; exact hG_pinch ![0, 0, 0] ![2, 2, 2] 1 (fun j => by fin_cases j <;> decide))
      set E3 := G ![3, 3, 3] 1
      have hB_sub_E3 : (unitDisk T).toSet ⊆ E3.toSet := by
        rw [← hG_w1]; exact (hG_ord ![2, 2, 2] ![3, 3, 3] 1 1).mp ⟨fun j => by fin_cases j <;> decide, le_rfl⟩
      have hE3_pinch : IsInfinitesimal (E3.area / (unitDisk T).area - 1) := by
        rw [← hG_w1]; exact hG_pinch ![2, 2, 2] ![3, 3, 3] 1 (fun j => by fin_cases j <;> decide)
      have hE3_sd : E3.area / (unitDisk T).area = sqrtU T E3.det := by
        have hu : (unitDisk T).area = piU T := by simp [ShapeEllipseU.area, unitDisk, ShapeEllipseU.det, sqrtU_one]
        rw [hu]; dsimp only [ShapeEllipseU.area]; field_simp [(piU_pos T).ne']
      have hE3_sd_inf : IsInfinitesimal (sqrtU T E3.det - 1) := by rwa [← hE3_sd]
      have hE3_aMin_ge1 : (1 : T.carrier) ≤ E3.aMin := by
        obtain ⟨ψ, _, hmin⟩ := exists_principal_angle E3
        have h1 := (subset_iff_supportFn_le T (unitDisk T) E3).mp hB_sub_E3 (-sinU T ψ, cosU T ψ)
        have h2 := (subset_iff_supportFn_le T (unitDisk T) E3).mp hB_sub_E3 (sinU T ψ, -cosU T ψ)
        have hu1 : (unitDisk T).supportFn (-sinU T ψ, cosU T ψ) = 1 := by
          dsimp only [unitDisk, supportFn, halfWidth, quadForm]
          simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, neg_sq]
          rw [add_comm, cosU_sq_add_sinU_sq, sqrtU_one]
        have hu2 : (unitDisk T).supportFn (sinU T ψ, -cosU T ψ) = 1 := by
          dsimp only [unitDisk, supportFn, halfWidth, quadForm]
          simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, neg_sq]
          rw [add_comm, cosU_sq_add_sinU_sq, sqrtU_one]
        have hneg : E3.halfWidth (sinU T ψ, -cosU T ψ) = E3.halfWidth (-sinU T ψ, cosU T ψ) := by
          dsimp only [halfWidth, quadForm]; congr 1; ring
        rw [hu1] at h1; rw [hu2] at h2; dsimp only [supportFn] at h1 h2; rw [hneg] at h2; rw [hmin] at h1 h2; linarith
      have hE3_aMax_le : E3.aMax ≤ sqrtU T E3.det := by
        have hprod := aMin_mul_aMax T E3; nlinarith only [hprod, hE3_aMin_ge1, aMax_pos T E3]
      have hE3_sup_le : ∀ θ : T.carrier, E3.supportTheta θ ≤ 1 + 2 * (sqrtU T E3.det - 1) := fun θ => by
        have h1 := (subset_iff_supportFn_le T (unitDisk T) E3).mp hB_sub_E3 (-cosU T θ, -sinU T θ)
        have hu : (unitDisk T).supportFn (-cosU T θ, -sinU T θ) = 1 := by
          dsimp only [unitDisk, supportFn, halfWidth, quadForm]; simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, neg_sq]
          rw [cosU_sq_add_sinU_sq, sqrtU_one]
        have hneg : E3.halfWidth (-cosU T θ, -sinU T θ) = E3.halfWidth (cosU T θ, sinU T θ) := by
          dsimp only [halfWidth, quadForm]; congr 1; ring
        have hw_le : E3.halfWidth (cosU T θ, sinU T θ) ≤ E3.aMax := by
          obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp E3
          have hq : E3.quadForm (cosU T θ, sinU T θ) ≤ E3.aMax ^ 2 := by
            rw [hdec θ]; have : E3.aMin ^ 2 ≤ E3.aMax ^ 2 := by nlinarith only [aMin_le_aMax T E3, aMin_pos T E3]
            nlinarith only [cosU_sq_add_sinU_sq T (θ - ψ), this, sq_nonneg (sinU T (θ - ψ))]
          have := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos (aMax_pos T E3)] at this
        rw [hu] at h1; dsimp only [supportTheta, supportFn] at h1 ⊢; rw [hneg] at h1; linarith
      set ηG := max (2 * (1 - sqrtU T (G ![0, 0, 0] 1).det)) (2 * (sqrtU T E3.det - 1))
      have h2sd_nn : 0 ≤ 2 * (sqrtU T E3.det - 1) := by linarith [aMin_le_aMax T E3, hE3_aMin_ge1, hE3_aMax_le]
      have h2sd_inf : IsInfinitesimal (2 * (sqrtU T E3.det - 1)) := by
        rw [show (2 : T.carrier) * (sqrtU T E3.det - 1) = (sqrtU T E3.det - 1) * ofReal T 2 by rw [map_ofNat]; ring]
        exact hE3_sd_inf.mul_finite (isFinite_ofReal T 2)
      refine ⟨ηG, le_trans hη1_nn (le_max_left _ _), ?_, fun x θ => ?_⟩
      · rw [isInfinitesimal_iff_lt]; intro ε hε
        have h1 := (isInfinitesimal_iff_lt.mp hη1_inf) ε hε; rw [abs_of_nonneg hη1_nn] at h1
        have h2 := (isInfinitesimal_iff_lt.mp h2sd_inf) ε hε; rw [abs_of_nonneg h2sd_nn] at h2
        rw [abs_of_nonneg (le_trans hη1_nn (le_max_left _ _))]; exact max_lt h1 h2
      · have hlo := (subset_iff_supportTheta_le T _ _).mp ((hG_ord ![0, 0, 0] x 1 1).mp ⟨fun j => by fin_cases j <;> exact Fin.zero_le _, le_rfl⟩) θ
        have hhi := (subset_iff_supportTheta_le T _ _).mp ((hG_ord x ![3, 3, 3] 1 1).mp ⟨fun j => by fin_cases j <;> exact Fin.le_last _, le_rfl⟩) θ
        have h1 := (abs_le.mp (hη1_nd θ)).1
        have h2 := hE3_sup_le θ
        have hm1 : 2 * (1 - sqrtU T (G ![0, 0, 0] 1).det) ≤ ηG := le_max_left _ _
        have hm2 : 2 * (sqrtU T E3.det - 1) ≤ ηG := le_max_right _ _
        rw [abs_le]; constructor <;> linarith
    obtain ⟨ηG, hηG0, hηG_inf, hG_nd⟩ := hG_nd_ex
    -- Show `IsInfinitesimal (G ![3, 3, 3] 0).aMax` (hence also `IsInfinitesimal (G ![2, 2, 2] 0).aMax`)!
    have hG30_aMax_inf : IsInfinitesimal (G ![3, 3, 3] 0).aMax := by
      -- Since `F (3,3,3) 0 ⊆ F topN 0` and `Ew_ref.northNorm` has finite entries (as `Ew_ref.nearDisk ηF`),
      -- `(G (3,3,3) 0).s11 + (G (3,3,3) 0).s22 = tr(M Σ Mᵀ) = O((F topN 0).aMax²) ∈ m_K`!
      have hsub3 : (G ![3, 3, 3] 0).toSet ⊆ (Ew_ref.northNorm (F topN 0)).toSet := by
        dsimp only [G, northNorm]; rw [affineMap_subset_iff]; exact (hF_ord _ _ 0 0).mp ⟨hle_top _, le_rfl⟩
      have hG3_le : (G ![3, 3, 3] 0).aMax ≤ (Ew_ref.northNorm (F topN 0)).aMax := by
        obtain ⟨ψ, hmax, _⟩ := exists_principal_angle (G ![3, 3, 3] 0)
        have h1 := (subset_iff_supportFn_le T _ _).mp hsub3 (cosU T ψ, sinU T ψ)
        have h2 := (subset_iff_supportFn_le T _ _).mp hsub3 (-cosU T ψ, -sinU T ψ)
        have hn1 : (G ![3, 3, 3] 0).halfWidth (-cosU T ψ, -sinU T ψ) = (G ![3, 3, 3] 0).halfWidth (cosU T ψ, sinU T ψ) := by dsimp only [halfWidth, quadForm]; congr 1; ring
        have hn2 : (Ew_ref.northNorm (F topN 0)).halfWidth (-cosU T ψ, -sinU T ψ) = (Ew_ref.northNorm (F topN 0)).halfWidth (cosU T ψ, sinU T ψ) := by dsimp only [halfWidth, quadForm]; congr 1; ring
        dsimp only [supportFn] at h1 h2; rw [hn1, hn2] at h2; rw [hmax] at h1 h2
        have hle_hw : (G ![3, 3, 3] 0).aMax ≤ (Ew_ref.northNorm (F topN 0)).halfWidth (cosU T ψ, sinU T ψ) := by linarith
        obtain ⟨ψ₂, hdec2⟩ := exists_principal_angle_decomp (Ew_ref.northNorm (F topN 0))
        have hq : (Ew_ref.northNorm (F topN 0)).quadForm (cosU T ψ, sinU T ψ) ≤ (Ew_ref.northNorm (F topN 0)).aMax ^ 2 := by
          rw [hdec2 ψ]; have : (Ew_ref.northNorm (F topN 0)).aMin ^ 2 ≤ (Ew_ref.northNorm (F topN 0)).aMax ^ 2 := by
            nlinarith only [aMin_le_aMax T (Ew_ref.northNorm (F topN 0)), aMin_pos T (Ew_ref.northNorm (F topN 0))]
          nlinarith only [cosU_sq_add_sinU_sq T (ψ - ψ₂), this, sq_nonneg (sinU T (ψ - ψ₂))]
        have hsr := sqrtU_le_sqrtU T hq; rw [sqrtU_sq_eq_abs, abs_of_pos (aMax_pos T _)] at hsr
        change (Ew_ref.northNorm (F topN 0)).halfWidth _ ≤ _ at hsr; linarith
      -- Bound `(Ew_ref.northNorm (F topN 0)).aMax ≤ 2 * (F topN 0).aMax` (since `B(0, 1/2) ⊆ Ew_ref`, so `Ew_ref.northNorm` expands by `≤ 2`!)
      have hB_half_Ew : ((unitDisk T).affineMap (1 / 2) 0 0 (1 / 2) 0 0 (by norm_num)).toSet ⊆ Ew_ref.toSet := by
        rw [subset_iff_supportTheta_le]; intro θ
        have h1 : ((unitDisk T).affineMap (1 / 2) 0 0 (1 / 2) 0 0 (by norm_num)).supportTheta θ = 1 / 2 := by
          dsimp only [supportTheta, supportFn, halfWidth, quadForm, affineMap, unitDisk]
          simp only [zero_mul, mul_zero, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0)]
          have : 1 * (1 / 2 : T.carrier) ^ 2 * cosU T θ ^ 2 + 1 * (1 / 2 : T.carrier) ^ 2 * sinU T θ ^ 2 = (1 / 2) ^ 2 := by
            linear_combination (1 / 4 : T.carrier) * cosU_sq_add_sinU_sq T θ
          rw [this, sqrtU_sq_eq_abs, abs_of_pos (by norm_num : (0 : T.carrier) < 1 / 2)]
        have hηF_sm : ηF ≤ (1 / 4 : T.carrier) := by
          have h := (isInfinitesimal_iff_lt.mp hηF_inf) (1 / 4) (by norm_num)
          rw [abs_of_nonneg hηF0, map_div₀, map_one, map_ofNat] at h; exact h.le
        have hnd_w := hF_nd (fun j => emb4 j 2) θ
        change |Ew_ref.supportTheta θ - 1| ≤ ηF at hnd_w
        rw [h1]; linarith [(abs_le.mp hnd_w).1, hηF_sm]
      -- In `Ew_ref.northNorm` frame, `B(c, aMax_top)` maps to an ellipse inside `(2 * aMax_top) * unitDisk` (Wait: `F topN 0` fits inside a ball of radius `aMax_top` around its center, so `Ew_ref.northNorm (F topN 0)` fits inside `2 * aMax_top * unitDisk` around its center)!
      set Ball := (unitDisk T).affineMap (F topN 0).aMax 0 0 (F topN 0).aMax (F topN 0).cx (F topN 0).cy (by
        have hsq : (F topN 0).aMax * (F topN 0).aMax - 0 * 0 = (F topN 0).aMax ^ 2 := by ring
        rw [hsq]; exact pow_ne_zero 2 (aMax_pos T _).ne')
      have htop_sub_Ball : (F topN 0).toSet ⊆ Ball.toSet := by
        rw [subset_iff_supportTheta_le]; intro θ
        have hB_sf : Ball.supportTheta θ = (F topN 0).cx * cosU T θ + (F topN 0).cy * sinU T θ + (F topN 0).aMax := by
          dsimp only [Ball, supportTheta, supportFn, halfWidth, quadForm, affineMap, unitDisk]
          simp only [zero_mul, mul_zero, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0)]
          have : 1 * (F topN 0).aMax ^ 2 * cosU T θ ^ 2 + 1 * (F topN 0).aMax ^ 2 * sinU T θ ^ 2 = (F topN 0).aMax ^ 2 := by
            linear_combination (F topN 0).aMax ^ 2 * cosU_sq_add_sinU_sq T θ
          rw [this, sqrtU_sq_eq_abs, abs_of_pos (aMax_pos T _)]
        rw [hB_sf]; dsimp only [supportTheta, supportFn]
        obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp (F topN 0)
        have hq : (F topN 0).quadForm (cosU T θ, sinU T θ) ≤ (F topN 0).aMax ^ 2 := by
          rw [hdec θ]; have : (F topN 0).aMin ^ 2 ≤ (F topN 0).aMax ^ 2 := by
            nlinarith only [aMin_le_aMax T (F topN 0), aMin_pos T (F topN 0)]
          nlinarith only [cosU_sq_add_sinU_sq T (θ - ψ), this, sq_nonneg (sinU T (θ - ψ))]
        have hsr := sqrtU_le_sqrtU T hq; rw [sqrtU_sq_eq_abs, abs_of_pos (aMax_pos T (F topN 0))] at hsr
        change (F topN 0).halfWidth _ ≤ _ at hsr; linarith
      -- Moreover `Ball` shifted to `0` is `(2 * aMax_top)` times `B(0, 1/2) ⊆ Ew_ref`, so `Ew_ref.northNorm Ball` has `halfWidth u ≤ 2 * aMax_top`!
      have haMax_le_2 : (Ew_ref.northNorm (F topN 0)).aMax ≤ 2 * (F topN 0).aMax := by
        have h1 : (Ew_ref.northNorm (F topN 0)).toSet ⊆ (Ew_ref.northNorm Ball).toSet := by
          dsimp only [northNorm]; rw [affineMap_subset_iff]; exact htop_sub_Ball
        have h2 : (Ew_ref.northNorm ((unitDisk T).affineMap (1 / 2) 0 0 (1 / 2) 0 0 (by norm_num))).toSet ⊆ (Ew_ref.northNorm Ew_ref).toSet := by
          dsimp only [northNorm]; rw [affineMap_subset_iff]; exact hB_half_Ew
        rw [northNorm_self_eq_unitDisk Ew_ref, unitDisk_toSet] at h2
        have hBhalf_aMax : (Ew_ref.northNorm ((unitDisk T).affineMap (1 / 2) 0 0 (1 / 2) 0 0 (by norm_num))).aMax ≤ 1 :=
          (aMax_le_one_of_subset_unitDisk h2).1
        -- `Ball` has `s11 = a², s12 = 0, s22 = a²`, while `B(0, 1/2)` has `s11 = 1/4, s12 = 0, s22 = 1/4`!
        -- So `(Ew_ref.northNorm Ball).quadForm u = 4 * a² * (Ew_ref.northNorm B(0, 1/2)).quadForm u ≤ 4 * a²`!
        obtain ⟨ψ, hmax, _⟩ := exists_principal_angle (Ew_ref.northNorm (F topN 0))
        have hs1 := (subset_iff_supportFn_le T _ _).mp h1 (cosU T ψ, sinU T ψ)
        have hs2 := (subset_iff_supportFn_le T _ _).mp h1 (-cosU T ψ, -sinU T ψ)
        have hn1 : (Ew_ref.northNorm (F topN 0)).halfWidth (-cosU T ψ, -sinU T ψ) = (Ew_ref.northNorm (F topN 0)).halfWidth (cosU T ψ, sinU T ψ) := by dsimp only [halfWidth, quadForm]; congr 1; ring
        have hn2 : (Ew_ref.northNorm Ball).halfWidth (-cosU T ψ, -sinU T ψ) = (Ew_ref.northNorm Ball).halfWidth (cosU T ψ, sinU T ψ) := by dsimp only [halfWidth, quadForm]; congr 1; ring
        dsimp only [supportFn] at hs1 hs2; rw [hn1, hn2] at hs2; rw [hmax] at hs1 hs2
        have hle_b : (Ew_ref.northNorm (F topN 0)).aMax ≤ (Ew_ref.northNorm Ball).halfWidth (cosU T ψ, sinU T ψ) := by linarith
        have hq_rel : (Ew_ref.northNorm Ball).quadForm (cosU T ψ, sinU T ψ) =
            (2 * (F topN 0).aMax) ^ 2 * (Ew_ref.northNorm ((unitDisk T).affineMap (1 / 2) 0 0 (1 / 2) 0 0 (by norm_num))).quadForm (cosU T ψ, sinU T ψ) := by
          dsimp only [northNorm, Ball, affineMap, unitDisk, quadForm]; ring
        have hq_bh : (Ew_ref.northNorm ((unitDisk T).affineMap (1 / 2) 0 0 (1 / 2) 0 0 (by norm_num))).quadForm (cosU T ψ, sinU T ψ) ≤ 1 := by
          set Bhalf := Ew_ref.northNorm ((unitDisk T).affineMap (1 / 2) 0 0 (1 / 2) 0 0 (by norm_num))
          obtain ⟨ψ₃, hdec3⟩ := exists_principal_angle_decomp Bhalf
          rw [hdec3 ψ]
          have hle1 : Bhalf.aMax ^ 2 ≤ 1 := by
            nlinarith only [hBhalf_aMax, aMax_pos T Bhalf]
          have hle2 : Bhalf.aMin ^ 2 ≤ 1 := by
            nlinarith only [aMin_le_aMax T Bhalf, hBhalf_aMax, aMin_pos T Bhalf]
          nlinarith only [cosU_sq_add_sinU_sq T (ψ - ψ₃), hle1, hle2, sq_nonneg (cosU T (ψ - ψ₃)), sq_nonneg (sinU T (ψ - ψ₃))]
        have hq_le : (Ew_ref.northNorm Ball).quadForm (cosU T ψ, sinU T ψ) ≤ (2 * (F topN 0).aMax) ^ 2 := by
          rw [hq_rel]; nlinarith only [hq_bh, sq_nonneg (2 * (F topN 0).aMax)]
        have hsr := sqrtU_le_sqrtU T hq_le
        rw [sqrtU_sq_eq_abs, abs_of_pos (by have := aMax_pos T (F topN 0); positivity)] at hsr
        exact le_trans hle_b hsr
      rw [isInfinitesimal_iff_lt]; intro ε hε
      have h := (isInfinitesimal_iff_lt.mp hA1) (ε / 2) (by positivity)
      rw [abs_of_pos (aMax_pos T (F topN 0)), map_div₀, map_ofNat] at h
      rw [abs_of_pos (aMax_pos T (G ![3, 3, 3] 0))]; linarith
    -- Also `IsInfinitesimal (G ![2, 2, 2] 0).aMax` since `G ![2, 2, 2] 0 ⊆ G ![3, 3, 3] 0`!
    set Ew_lo := G ![2, 2, 2] 0
    have hEw_lo_subB : Ew_lo.toSet ⊆ unitDisk2DU T := by
      rw [← unitDisk_toSet, ← hG_w1]; exact (hG_ord ![2, 2, 2] ![2, 2, 2] 0 1).mp ⟨le_rfl, by decide⟩
    have hEw_lo_aMax_inf : IsInfinitesimal Ew_lo.aMax := by
      have hsub := (hG_ord ![2, 2, 2] ![3, 3, 3] 0 0).mp ⟨fun j => by fin_cases j <;> decide, le_rfl⟩
      have hle : Ew_lo.aMax ≤ (G ![3, 3, 3] 0).aMax := by
        obtain ⟨ψ, hmax, _⟩ := exists_principal_angle Ew_lo
        have h1 := (subset_iff_supportFn_le T _ _).mp hsub (cosU T ψ, sinU T ψ)
        have h2 := (subset_iff_supportFn_le T _ _).mp hsub (-cosU T ψ, -sinU T ψ)
        have hn1 : Ew_lo.halfWidth (-cosU T ψ, -sinU T ψ) = Ew_lo.halfWidth (cosU T ψ, sinU T ψ) := by dsimp only [halfWidth, quadForm]; congr 1; ring
        have hn2 : (G ![3, 3, 3] 0).halfWidth (-cosU T ψ, -sinU T ψ) = (G ![3, 3, 3] 0).halfWidth (cosU T ψ, sinU T ψ) := by dsimp only [halfWidth, quadForm]; congr 1; ring
        dsimp only [supportFn] at h1 h2; rw [hn1, hn2] at h2; rw [hmax] at h1 h2
        have hle_hw : Ew_lo.aMax ≤ (G ![3, 3, 3] 0).halfWidth (cosU T ψ, sinU T ψ) := by linarith
        obtain ⟨ψ₂, hdec2⟩ := exists_principal_angle_decomp (G ![3, 3, 3] 0)
        have hq : (G ![3, 3, 3] 0).quadForm (cosU T ψ, sinU T ψ) ≤ (G ![3, 3, 3] 0).aMax ^ 2 := by
          rw [hdec2 ψ]; have : (G ![3, 3, 3] 0).aMin ^ 2 ≤ (G ![3, 3, 3] 0).aMax ^ 2 := by
            nlinarith only [aMin_le_aMax T (G ![3, 3, 3] 0), aMin_pos T (G ![3, 3, 3] 0)]
          nlinarith only [cosU_sq_add_sinU_sq T (ψ - ψ₂), this, sq_nonneg (sinU T (ψ - ψ₂))]
        have hsr := sqrtU_le_sqrtU T hq; rw [sqrtU_sq_eq_abs, abs_of_pos (aMax_pos T (G ![3, 3, 3] 0))] at hsr
        change (G ![3, 3, 3] 0).halfWidth _ ≤ _ at hsr; linarith
      rw [isInfinitesimal_iff_lt]; intro ε hε
      have h := (isInfinitesimal_iff_lt.mp hG30_aMax_inf) ε hε
      rw [abs_of_pos (aMax_pos T (G ![3, 3, 3] 0))] at h
      rw [abs_of_pos (aMax_pos T Ew_lo)]; linarith
    -- Global maximizer `θ_p` of `Ew_lo.supportTheta`, with `1 - Ew_lo.supportTheta θ_p ∈ m_K` and `Ew_lo.curvRadius θ_p ≤ 1 - 2 δ₀`!
    obtain ⟨θ_p, hmax_p, hstat_p, hR_le1⟩ := exists_global_max_supportTheta Ew_lo hEw_lo_subB
    -- Helper: any `(x, 0) ⊄ (y, 2)` witness on `G`, shifted into `[θ_p - π, θ_p + π]`, is infinitesimally close to `θ_p`!
    have hwit_G : ∀ x y : Fin 3 → Fin 4, ¬(x ≤ y) →
        ∃ θ : T.carrier, (G y 2).supportTheta θ < (G x 0).supportTheta θ ∧ IsInfinitesimal (θ - θ_p) := by
      intro x y hnot
      have hnsub : ¬((G x 0).toSet ⊆ (G y 2).toSet) := fun h => hnot ((hG_ord x y 0 2).mpr h).1
      rw [subset_iff_supportTheta_le] at hnsub; push Not at hnsub
      obtain ⟨θ_raw, hlt_raw⟩ := hnsub
      obtain ⟨θ, hc, hs, hwin⟩ := exists_angle_in_pi_window T θ_p θ_raw
      have hlt : (G y 2).supportTheta θ < (G x 0).supportTheta θ := by
        have h1 : (G y 2).supportTheta θ = (G y 2).supportTheta θ_raw := by dsimp only [supportTheta]; rw [hc, hs]
        have h2 : (G x 0).supportTheta θ = (G x 0).supportTheta θ_raw := by dsimp only [supportTheta]; rw [hc, hs]
        linarith
      refine ⟨θ, hlt, ?_⟩
      -- Both `u(θ)` and `u(θ_p)` have inner product `1 - o(1)` with `(G ![3, 3, 3] 0).center`!
      set E30 := G ![3, 3, 3] 0
      have h30_sup_p : 1 - E30.supportTheta θ_p ≤ ηG := by
        have h1 := (subset_iff_supportTheta_le T _ _).mp ((hG_ord ![2, 2, 2] ![3, 3, 3] 0 0).mp ⟨fun j => by fin_cases j <;> decide, le_rfl⟩) θ_p
        -- Need `1 - Ew_lo.supportTheta θ_p ≤ ηG`: use witness `θ_w` of `![2, 0, 0] ⊄ ![1, 3, 3]`!
        have hnsub_w : ¬((G ![2, 0, 0] 0).toSet ⊆ (G ![1, 3, 3] 2).toSet) := fun h => by
          have := ((hG_ord ![2, 0, 0] ![1, 3, 3] 0 2).mpr h).1 0; simp at this
        rw [subset_iff_supportTheta_le] at hnsub_w; push Not at hnsub_w
        obtain ⟨θ_w, hlt_w⟩ := hnsub_w
        have hw1 := (subset_iff_supportTheta_le T _ _).mp ((hG_ord ![1, 3, 3] ![1, 3, 3] 1 2).mp ⟨le_rfl, by decide⟩) θ_w
        have hw2 := (subset_iff_supportTheta_le T _ _).mp ((hG_ord ![2, 0, 0] ![2, 2, 2] 0 0).mp ⟨fun j => by fin_cases j <;> decide, le_rfl⟩) θ_w
        have hnd_w := (abs_le.mp (hG_nd ![1, 3, 3] θ_w)).1
        have hm_w := hmax_p θ_w
        linarith
      have h30_sup_θ : 1 - E30.supportTheta θ ≤ ηG := by
        have h1 := (subset_iff_supportTheta_le T _ _).mp ((hG_ord y y 1 2).mp ⟨le_rfl, by decide⟩) θ
        have h2 := (subset_iff_supportTheta_le T _ _).mp ((hG_ord x ![3, 3, 3] 0 0).mp ⟨fun j => by fin_cases j <;> exact Fin.le_last _, le_rfl⟩) θ
        have hnd_y := (abs_le.mp (hG_nd y θ)).1
        linarith
      have h30_le1 : ∀ α, E30.supportTheta α ≤ 1 + ηG := fun α => by
        have h1 := (subset_iff_supportTheta_le T _ _).mp ((hG_ord ![3, 3, 3] ![3, 3, 3] 0 1).mp ⟨le_rfl, by decide⟩) α
        have h2 := (abs_le.mp (hG_nd ![3, 3, 3] α)).2; linarith
      have hc_norm : E30.cx ^ 2 + E30.cy ^ 2 ≤ (1 + ηG) ^ 2 := by
        -- Test `u = (cx, cy) / r` or simply `cx² + cy² = ⟨c, c⟩`!
        by_cases hc0 : E30.cx ^ 2 + E30.cy ^ 2 = 0
        · rw [hc0]; positivity
        · set r := sqrtU T (E30.cx ^ 2 + E30.cy ^ 2)
          have hr_pos : 0 < r := sqrtU_pos T (lt_of_le_of_ne (by positivity) (Ne.symm hc0))
          have hr_sq : r ^ 2 = E30.cx ^ 2 + E30.cy ^ 2 := sqrtU_sq T (by positivity)
          -- `E30.supportFn (cx/r, cy/r) ≤ 1 + ηG` since `E30 ⊆ G (3,3,3) 1 ⊆ (1 + ηG) B²`!
          have hsub_r : E30.toSet ⊆ ((unitDisk T).affineMap (1 + ηG) 0 0 (1 + ηG) 0 0 (by
              have : (1 + ηG) * (1 + ηG) - 0 * 0 = (1 + ηG) ^ 2 := by ring
              rw [this]; positivity)).toSet := by
            rw [subset_iff_supportTheta_le]; intro α
            have h1 : ((unitDisk T).affineMap (1 + ηG) 0 0 (1 + ηG) 0 0 (by
                have : (1 + ηG) * (1 + ηG) - 0 * 0 = (1 + ηG) ^ 2 := by ring
                rw [this]; positivity)).supportTheta α = 1 + ηG := by
              dsimp only [supportTheta, supportFn, halfWidth, quadForm, affineMap, unitDisk]
              simp only [zero_mul, mul_zero, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0)]
              have : 1 * (1 + ηG) ^ 2 * cosU T α ^ 2 + 1 * (1 + ηG) ^ 2 * sinU T α ^ 2 = (1 + ηG) ^ 2 := by
                linear_combination (1 + ηG) ^ 2 * cosU_sq_add_sinU_sq T α
              rw [this, sqrtU_sq_eq_abs, abs_of_pos (by linarith)]
            rw [h1]; exact h30_le1 α
          have hsf := (subset_iff_supportFn_le T _ _).mp hsub_r (E30.cx / r, E30.cy / r)
          have hsf_rhs : ((unitDisk T).affineMap (1 + ηG) 0 0 (1 + ηG) 0 0 (by
              have : (1 + ηG) * (1 + ηG) - 0 * 0 = (1 + ηG) ^ 2 := by ring
              rw [this]; positivity)).supportFn (E30.cx / r, E30.cy / r) = 1 + ηG := by
            dsimp only [supportFn, halfWidth, quadForm, affineMap, unitDisk]
            simp only [zero_mul, mul_zero, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0)]
            have hq : 1 * (1 + ηG) ^ 2 * (E30.cx / r) ^ 2 + 1 * (1 + ηG) ^ 2 * (E30.cy / r) ^ 2 = (1 + ηG) ^ 2 := by
              have hxy : E30.cx ^ 2 + E30.cy ^ 2 = r ^ 2 := hr_sq.symm
              rw [div_pow, div_pow, one_mul, ← mul_add, ← add_div, hxy, div_self (pow_pos hr_pos 2).ne', mul_one]
            rw [hq, sqrtU_sq_eq_abs, abs_of_pos (by linarith)]
          rw [hsf_rhs] at hsf
          have hsf_lhs : r ≤ E30.supportFn (E30.cx / r, E30.cy / r) := by
            dsimp only [supportFn]
            have hdot : E30.cx * (E30.cx / r) + E30.cy * (E30.cy / r) = r := by
              field_simp [hr_pos.ne']; linear_combination -hr_sq
            have hw_nn : 0 ≤ E30.halfWidth (E30.cx / r, E30.cy / r) := sqrtU_nonneg T _
            linarith
          have hr_le : r ≤ 1 + ηG := le_trans hsf_lhs hsf
          rw [← hr_sq]; exact pow_le_pow_left₀ hr_pos.le hr_le 2
      -- Bound `⟨c, u(θ_p)⟩ ≥ 1 - ηG - E30.aMax` and `⟨c, u(θ)⟩ ≥ 1 - ηG - E30.aMax`!
      have hhw_le : ∀ α, E30.halfWidth (cosU T α, sinU T α) ≤ E30.aMax := fun α => by
        obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp E30
        have hq : E30.quadForm (cosU T α, sinU T α) ≤ E30.aMax ^ 2 := by
          rw [hdec α]; have : E30.aMin ^ 2 ≤ E30.aMax ^ 2 := by nlinarith only [aMin_le_aMax T E30, aMin_pos T E30]
          nlinarith only [cosU_sq_add_sinU_sq T (α - ψ), this, sq_nonneg (sinU T (α - ψ))]
        have := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos (aMax_pos T E30)] at this
      have hdot_p : 1 - ηG - E30.aMax ≤ E30.cx * cosU T θ_p + E30.cy * sinU T θ_p := by
        dsimp only [supportTheta, supportFn] at h30_sup_p; linarith [hhw_le θ_p]
      have hdot_θ : 1 - ηG - E30.aMax ≤ E30.cx * cosU T θ + E30.cy * sinU T θ := by
        dsimp only [supportTheta, supportFn] at h30_sup_θ; linarith [hhw_le θ]
      -- `‖u(θ) - u(θ_p)‖² = 4 - ‖u(θ) + u(θ_p)‖²`, and `((1 + ηG)² * ‖u(θ) + u(θ_p)‖²) ≥ (⟨c, u(θ) + u(θ_p)⟩)² ≥ (2 - 2 ηG - 2 E30.aMax)²`!
      have hch_le : (cosU T θ - cosU T θ_p) ^ 2 + (sinU T θ - sinU T θ_p) ^ 2 ≤ 16 * (ηG + E30.aMax) := by
        have hcs_sum : (cosU T θ + cosU T θ_p) ^ 2 + (sinU T θ + sinU T θ_p) ^ 2 +
            ((cosU T θ - cosU T θ_p) ^ 2 + (sinU T θ - sinU T θ_p) ^ 2) = 4 := by
          linear_combination 2 * cosU_sq_add_sinU_sq T θ + 2 * cosU_sq_add_sinU_sq T θ_p
        have hCS : (E30.cx * (cosU T θ + cosU T θ_p) + E30.cy * (sinU T θ + sinU T θ_p)) ^ 2 ≤
            (E30.cx ^ 2 + E30.cy ^ 2) * ((cosU T θ + cosU T θ_p) ^ 2 + (sinU T θ + sinU T θ_p) ^ 2) := by
          nlinarith [sq_nonneg (E30.cx * (sinU T θ + sinU T θ_p) - E30.cy * (cosU T θ + cosU T θ_p))]
        have hηa_sm : ηG + E30.aMax ≤ (1 / 4 : T.carrier) := by
          have h1 := (isInfinitesimal_iff_lt.mp hηG_inf) (1 / 8) (by norm_num); rw [abs_of_nonneg hηG0, map_div₀, map_one, map_ofNat] at h1
          have h2 := (isInfinitesimal_iff_lt.mp hG30_aMax_inf) (1 / 8) (by norm_num); rw [abs_of_pos (aMax_pos T E30), map_div₀, map_one, map_ofNat] at h2
          linarith
        have hsum_ge : 2 - 2 * (ηG + E30.aMax) ≤ E30.cx * (cosU T θ + cosU T θ_p) + E30.cy * (sinU T θ + sinU T θ_p) := by
          linarith only [hdot_p, hdot_θ]
        have hsq_ge : (2 - 2 * (ηG + E30.aMax)) ^ 2 ≤
            (1 + ηG) ^ 2 * ((cosU T θ + cosU T θ_p) ^ 2 + (sinU T θ + sinU T θ_p) ^ 2) := by
          have h1 : (2 - 2 * (ηG + E30.aMax)) ^ 2 ≤ (E30.cx * (cosU T θ + cosU T θ_p) + E30.cy * (sinU T θ + sinU T θ_p)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hsum_ge 2
          have h2 := mul_le_mul_of_nonneg_right hc_norm (by positivity : (0 : T.carrier) ≤ (cosU T θ + cosU T θ_p) ^ 2 + (sinU T θ + sinU T θ_p) ^ 2)
          linarith
        have hch_nn : 0 ≤ (cosU T θ - cosU T θ_p) ^ 2 + (sinU T θ - sinU T θ_p) ^ 2 := by positivity
        have h1p2_ge : (1 : T.carrier) ≤ (1 + ηG) ^ 2 := by nlinarith only [hηG0]
        have hch_mul : (1 + ηG) ^ 2 * ((cosU T θ - cosU T θ_p) ^ 2 + (sinU T θ - sinU T θ_p) ^ 2) ≤
            4 * (1 + ηG) ^ 2 - (2 - 2 * (ηG + E30.aMax)) ^ 2 := by
          have hsub_cs : (cosU T θ + cosU T θ_p) ^ 2 + (sinU T θ + sinU T θ_p) ^ 2 =
              4 - ((cosU T θ - cosU T θ_p) ^ 2 + (sinU T θ - sinU T θ_p) ^ 2) := by linarith only [hcs_sum]
          rw [hsub_cs] at hsq_ge; linarith only [hsq_ge]
        have h4diff : 4 * (1 + ηG) ^ 2 - (2 - 2 * (ηG + E30.aMax)) ^ 2 ≤ 16 * (ηG + E30.aMax) := by
          have ha_pos := aMax_pos T E30
          nlinarith only [hηG0, ha_pos]
        nlinarith only [hch_nn, h1p2_ge, hch_mul, h4diff]
      have hch_inf : IsInfinitesimal ((cosU T θ - cosU T θ_p) ^ 2 + (sinU T θ - sinU T θ_p) ^ 2) := by
        rw [isInfinitesimal_iff_lt]; intro ε hε
        have h1 := (isInfinitesimal_iff_lt.mp (hηG_inf.add hG30_aMax_inf)) (ε / 16) (by positivity)
        rw [abs_of_nonneg (by linarith [aMax_pos T E30]), map_div₀, map_ofNat] at h1
        rw [abs_of_nonneg (by positivity)]; linarith
      exact isInfinitesimal_angle_of_chord_inf hwin hch_inf
    -- Extract the 3 crossed-facet witnesses `ψ₁, ψ₂, ψ₃` on `G`!
    obtain ⟨ψ₁, hψ₁_wit, hψ₁_inf⟩ := hwit_G ![2, 0, 0] ![1, 3, 3] (fun h => by have := h 0; simp at this)
    obtain ⟨ψ₂, hψ₂_wit, hψ₂_inf⟩ := hwit_G ![0, 2, 0] ![3, 1, 3] (fun h => by have := h 1; simp at this)
    obtain ⟨ψ₃, hψ₃_wit, hψ₃_inf⟩ := hwit_G ![0, 0, 2] ![3, 3, 1] (fun h => by have := h 2; simp at this)
    -- Show `1 - Ew_lo.supportTheta θ_p ∈ m_K` and `Ew_lo.curvRadius θ_p ≤ 1 - 2 δ₀`!
    have hgap_p_inf : IsInfinitesimal (1 - Ew_lo.supportTheta θ_p) := by
      have hw1 := (subset_iff_supportTheta_le T _ _).mp ((hG_ord ![1, 3, 3] ![1, 3, 3] 1 2).mp ⟨le_rfl, by decide⟩) ψ₁
      have hw2 := (subset_iff_supportTheta_le T _ _).mp ((hG_ord ![2, 0, 0] ![2, 2, 2] 0 0).mp ⟨fun j => by fin_cases j <;> decide, le_rfl⟩) ψ₁
      have hnd1 := (abs_le.mp (hG_nd ![1, 3, 3] ψ₁)).1
      have hsup1 : Ew_lo.supportTheta θ_p ≤ 1 := (aMax_le_one_of_subset_unitDisk hEw_lo_subB).2 (cosU T θ_p, sinU T θ_p) (cosU_sq_add_sinU_sq T θ_p)
      have hle : 1 - Ew_lo.supportTheta θ_p ≤ ηG := by linarith [hmax_p ψ₁]
      rw [isInfinitesimal_iff_lt]; intro ε hε
      have h := (isInfinitesimal_iff_lt.mp hηG_inf) ε hε; rw [abs_of_nonneg hηG0] at h
      rw [abs_of_nonneg (by linarith)]; linarith
    have hR_lt_ex : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧ Ew_lo.curvRadius θ_p ≤ 1 - ofReal T (2 * δ₀) := by
      by_contra hno; push Not at hno
      have hR_inf : IsInfinitesimal (Ew_lo.curvRadius θ_p - 1) := by
        rw [isInfinitesimal_iff_lt]; intro ε hε
        have h1 := hno (min (1 / 2) (ε / 2)) (lt_min (by norm_num) (by positivity)) (min_le_left _ _)
        have h2 : ofReal T (2 * min (1 / 2) (ε / 2)) ≤ ofReal T ε := (ofReal_le_iff T).mpr (by linarith [min_le_right (1 / 2) (ε / 2)])
        rw [abs_of_nonpos (by linarith)]; linarith
      apply hG_not01 ![2, 2, 2]
      dsimp only [IsInnerCurvOsc]; rw [hG_w1]
      have hu_norm : (unitDisk T).northNorm Ew_lo = Ew_lo := by
        apply ShapeEllipseU.ext <;> simp [northNorm, unitDisk, affineMap, ShapeEllipseU.det, sqrtU_one]
      rw [hu_norm]; exact ⟨θ_p, hmax_p, hgap_p_inf, hR_inf⟩
    obtain ⟨δ₀, hδ₀, hδ₀_le, hR_lt⟩ := hR_lt_ex
    obtain ⟨φ₁_lo, c_m, θ_split, θ_L, θ_R, hφ₁_lo, hc_m, h2basin⟩ :=
      lem_3_5_two_basin Ew_lo hEw_lo_subB hEw_lo_aMax_inf θ_p hmax_p hgap_p_inf hstat_p hδ₀ hδ₀_le hR_lt
    -- Pigeonhole on `{ψ₁, ψ₂, ψ₃}` vs `{≤ θ_split, ≥ θ_split}` → pick two axes `σ(0), σ(1)` on the SAME side!
    have hpig : ∃ (σ : Equiv.Perm (Fin 3)) (isL : Bool),
        let ψ_a := if σ 0 = 0 then ψ₁ else if σ 0 = 1 then ψ₂ else ψ₃
        let ψ_b := if σ 1 = 0 then ψ₁ else if σ 1 = 1 then ψ₂ else ψ₃
        (if isL then ψ_a ≤ θ_split ∧ ψ_b ≤ θ_split else θ_split ≤ ψ_a ∧ θ_split ≤ ψ_b) := by
      by_cases h1 : ψ₁ ≤ θ_split
      · by_cases h2 : ψ₂ ≤ θ_split
        · exact ⟨1, true, by simp [h1, h2]⟩
        · by_cases h3 : ψ₃ ≤ θ_split
          · exact ⟨Equiv.swap 1 2, true, by simp [Equiv.swap_apply_def, h1, h3]⟩
          · exact ⟨Equiv.swap 0 2, false, by simp [Equiv.swap_apply_def, le_of_not_ge h2, le_of_not_ge h3]⟩
      · by_cases h2 : ψ₂ ≤ θ_split
        · by_cases h3 : ψ₃ ≤ θ_split
          · exact ⟨Equiv.swap 0 2, true, by simp [Equiv.swap_apply_def, h2, h3]⟩
          · exact ⟨Equiv.swap 1 2, false, by simp [Equiv.swap_apply_def, le_of_not_ge h1, le_of_not_ge h3]⟩
        · exact ⟨1, false, by simp [le_of_not_ge h1, le_of_not_ge h2]⟩
    obtain ⟨σ, isL, hside⟩ := hpig
    dsimp only at hside
    -- Permute coordinates of `G` by `σ` (`Gp x a := G (x ∘ σ⁻¹) a`)!
    set Gp : (Fin 3 → Fin 4) → Fin 3 → ShapeEllipseU T := fun x a => G (fun j => x (σ.symm j)) a
    have hGp_ord : ∀ x y a b, (x ≤ y ∧ a ≤ b) ↔ (Gp x a).toSet ⊆ (Gp y b).toSet := fun x y a b => by
      dsimp only [Gp]; rw [← hG_ord]; constructor
      · rintro ⟨hxy, hab⟩; exact ⟨fun j => hxy (σ.symm j), hab⟩
      · rintro ⟨hxy, hab⟩; exact ⟨fun j => by simpa using hxy (σ j), hab⟩
    have hGp_222 : ∀ a, Gp ![2, 2, 2] a = G ![2, 2, 2] a := fun a => by
      dsimp only [Gp]; congr 1; ext j
      have : ∀ k : Fin 3, (![2, 2, 2] : Fin 3 → Fin 4) k = 2 := fun k => by fin_cases k <;> rfl
      rw [this (σ.symm j), this j]
    set ψ_a := if σ 0 = 0 then ψ₁ else if σ 0 = 1 then ψ₂ else ψ₃
    set ψ_b := if σ 1 = 0 then ψ₁ else if σ 1 = 1 then ψ₂ else ψ₃
    have hψa_inf : IsInfinitesimal (ψ_a - θ_p) := by dsimp only [ψ_a]; split_ifs <;> assumption
    have hψb_inf : IsInfinitesimal (ψ_b - θ_p) := by dsimp only [ψ_b]; split_ifs <;> assumption
    have hψa_wit : (Gp ![1, 3, 3] 2).supportTheta ψ_a < (Gp ![2, 0, 0] 0).supportTheta ψ_a := by
      have h0 : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 := by generalize σ 0 = k; fin_cases k <;> simp
      have h1 : (fun j : Fin 3 => (![1, 3, 3] : Fin 3 → Fin 4) (σ.symm j)) =
          if σ 0 = 0 then ![1, 3, 3] else if σ 0 = 1 then ![3, 1, 3] else ![3, 3, 1] := by
        rw [← perm_vec3_eq σ 0 (1 : Fin 4) 3]; ext j; generalize σ.symm j = m; fin_cases m <;> rfl
      have h2 : (fun j : Fin 3 => (![2, 0, 0] : Fin 3 → Fin 4) (σ.symm j)) =
          if σ 0 = 0 then ![2, 0, 0] else if σ 0 = 1 then ![0, 2, 0] else ![0, 0, 2] := by
        rw [← perm_vec3_eq σ 0 (2 : Fin 4) 0]; ext j; generalize σ.symm j = m; fin_cases m <;> rfl
      dsimp only [Gp, ψ_a]; rw [h1, h2]
      rcases h0 with h | h | h <;> rw [h] <;> simp only [Fin.reduceEq, ↓reduceIte, hψ₁_wit, hψ₂_wit, hψ₃_wit]
    have hψb_wit : (Gp ![3, 1, 3] 2).supportTheta ψ_b < (Gp ![0, 2, 0] 0).supportTheta ψ_b := by
      have h0 : σ 1 = 0 ∨ σ 1 = 1 ∨ σ 1 = 2 := by generalize σ 1 = k; fin_cases k <;> simp
      have h1 : (fun j : Fin 3 => (![3, 1, 3] : Fin 3 → Fin 4) (σ.symm j)) =
          if σ 1 = 0 then ![1, 3, 3] else if σ 1 = 1 then ![3, 1, 3] else ![3, 3, 1] := by
        rw [← perm_vec3_eq σ 1 (1 : Fin 4) 3]; ext j; generalize σ.symm j = m; fin_cases m <;> rfl
      have h2 : (fun j : Fin 3 => (![0, 2, 0] : Fin 3 → Fin 4) (σ.symm j)) =
          if σ 1 = 0 then ![2, 0, 0] else if σ 1 = 1 then ![0, 2, 0] else ![0, 0, 2] := by
        rw [← perm_vec3_eq σ 1 (2 : Fin 4) 0]; ext j; generalize σ.symm j = m; fin_cases m <;> rfl
      dsimp only [Gp, ψ_b]; rw [h1, h2]
      rcases h0 with h | h | h <;> rw [h] <;> simp only [Fin.reduceEq, ↓reduceIte, hψ₁_wit, hψ₂_wit, hψ₃_wit]
    -- Outer wedge at `(Gp ![0, 2, 2] 1, Gp ![0, 2, 2] 2)` at `ψ_a`!
    set x022 : Fin 3 → Fin 4 := fun j => (![0, 2, 2] : Fin 3 → Fin 4) (σ.symm j)
    have hgap_out_inf : IsInfinitesimal ((Gp ![0, 2, 2] 2).supportTheta ψ_a - (Gp ![0, 2, 2] 1).supportTheta ψ_a) := by
      have h1 := (subset_iff_supportTheta_le T _ _).mp ((hGp_ord ![0, 2, 2] ![1, 3, 3] 2 2).mp ⟨fun j => by fin_cases j <;> decide, le_rfl⟩) ψ_a
      have h2 := (subset_iff_supportTheta_le T _ _).mp ((hGp_ord ![2, 0, 0] ![2, 2, 2] 0 0).mp ⟨fun j => by fin_cases j <;> decide, le_rfl⟩) ψ_a
      have h3 := (subset_iff_supportTheta_le T _ _).mp ((hGp_ord ![0, 2, 2] ![0, 2, 2] 1 2).mp ⟨le_rfl, by decide⟩) ψ_a
      have hsup1 : Ew_lo.supportTheta ψ_a ≤ 1 := (aMax_le_one_of_subset_unitDisk hEw_lo_subB).2 (cosU T ψ_a, sinU T ψ_a) (cosU_sq_add_sinU_sq T ψ_a)
      have hnd_m : 1 - ηG ≤ (Gp ![0, 2, 2] 1).supportTheta ψ_a := by
        have := (abs_le.mp (hG_nd x022 ψ_a)).1; change -ηG ≤ (Gp ![0, 2, 2] 1).supportTheta ψ_a - 1 at this; linarith
      rw [hGp_222 0] at h2
      have hle : (Gp ![0, 2, 2] 2).supportTheta ψ_a - (Gp ![0, 2, 2] 1).supportTheta ψ_a ≤ ηG := by linarith
      rw [isInfinitesimal_iff_lt]; intro ε hε
      have h := (isInfinitesimal_iff_lt.mp hηG_inf) ε hε; rw [abs_of_nonneg hηG0] at h
      rw [abs_of_nonneg (by linarith)]; linarith
    obtain ⟨φ₁_hi, c_p, θ_hi, hφ₁_hi, hc_p, hθhi_inf, hquad_hi⟩ :=
      outer_wedge_of_not_innerOsc (Gp ![0, 2, 2] 1) (Gp ![0, 2, 2] 2)
        ((hGp_ord ![0, 2, 2] ![0, 2, 2] 1 2).mp ⟨le_rfl, by decide⟩) hηG0 hηG_inf (hG_nd x022)
        (hG_area x022 x022 1 2 (by decide)) (hG_not12 x022) ψ_a hgap_out_inf
    -- Meet witnesses `αM, γM` on `Gp`:
    have hwit_Gp : ∀ x y : Fin 3 → Fin 4, ¬(x ≤ y) →
        ∃ θ : T.carrier, (Gp y 2).supportTheta θ < (Gp x 0).supportTheta θ ∧ IsInfinitesimal (θ - θ_p) := fun x y hnot =>
      hwit_G (fun j => x (σ.symm j)) (fun j => y (σ.symm j)) (fun h => hnot fun j => by simpa using h (σ j))
    obtain ⟨αM, hαM_wit, hαM_inf⟩ := hwit_Gp ![0, 3, 0] ![2, 2, 2] (fun h => by have := h 1; simp at this)
    obtain ⟨γM, hγM_wit, hγM_inf⟩ := hwit_Gp ![1, 2, 0] ![0, 3, 2] (fun h => by have := h 0; simp at this)
    have hinf_in : ∀ θ θ₀ : T.carrier, ∀ φ : ℝ, 0 < φ → IsInfinitesimal (θ - θ₀) → |θ - θ₀| ≤ ofReal T φ := fun θ θ₀ φ hφ hi =>
      ((isInfinitesimal_iff_lt.mp hi) φ hφ).le
    have hαM_in_hi : |αM - ψ_a| ≤ ofReal T φ₁_hi :=
      hinf_in αM ψ_a φ₁_hi hφ₁_hi (by rw [show αM - ψ_a = (αM - θ_p) - (ψ_a - θ_p) by ring]; exact hαM_inf.sub hψa_inf)
    have hγM_in_hi : |γM - ψ_a| ≤ ofReal T φ₁_hi :=
      hinf_in γM ψ_a φ₁_hi hφ₁_hi (by rw [show γM - ψ_a = (γM - θ_p) - (ψ_a - θ_p) by ring]; exact hγM_inf.sub hψa_inf)
    cases isL
    · -- Both `ψ_a, ψ_b ≥ θ_split`:
      simp only [Bool.false_eq_true, ↓reduceIte] at hside
      exact nonosc_close_on_4cube Gp hGp_ord hηG0 hηG_inf (fun x => hG_nd (fun j => x (σ.symm j))) hc_m hc_p
        (I_lo := fun θ => |θ - θ_p| ≤ ofReal T φ₁_lo ∧ θ_split ≤ θ)
        (I_hi := fun θ => |θ - ψ_a| ≤ ofReal T φ₁_hi)
        (θ_lo := θ_R) (θ_hi := θ_hi)
        (fun θ ⟨h1, h2⟩ => by rw [hGp_222 1, hGp_222 0, hG_w1, unitDisk_supportTheta]; exact (h2basin θ h1).2 h2)
        hquad_hi ψ_a ψ_b αM γM
        ⟨hinf_in ψ_a θ_p φ₁_lo hφ₁_lo hψa_inf, hside.1⟩
        (by rw [sub_self, abs_zero, ← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hφ₁_hi.le)
        hψa_wit
        ⟨hinf_in ψ_b θ_p φ₁_lo hφ₁_lo hψb_inf, hside.2⟩
        hψb_wit hαM_in_hi hαM_wit hγM_in_hi hγM_wit
    · -- Both `ψ_a, ψ_b ≤ θ_split`:
      simp only [↓reduceIte] at hside
      exact nonosc_close_on_4cube Gp hGp_ord hηG0 hηG_inf (fun x => hG_nd (fun j => x (σ.symm j))) hc_m hc_p
        (I_lo := fun θ => |θ - θ_p| ≤ ofReal T φ₁_lo ∧ θ ≤ θ_split)
        (I_hi := fun θ => |θ - ψ_a| ≤ ofReal T φ₁_hi)
        (θ_lo := θ_L) (θ_hi := θ_hi)
        (fun θ ⟨h1, h2⟩ => by rw [hGp_222 1, hGp_222 0, hG_w1, unitDisk_supportTheta]; exact (h2basin θ h1).1 h2)
        hquad_hi ψ_a ψ_b αM γM
        ⟨hinf_in ψ_a θ_p φ₁_lo hφ₁_lo hψa_inf, hside.1⟩
        (by rw [sub_self, abs_zero, ← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hφ₁_hi.le)
        hψa_wit
        ⟨hinf_in ψ_b θ_p φ₁_lo hφ₁_lo hψb_inf, hside.2⟩
        hψb_wit hαM_in_hi hαM_wit hγM_in_hi hγM_wit
  · -- ========================================================================
    -- CASE (A2): CHORD SHADOW (`¬ IsInfinitesimal (F topN 0).aMax`)
    -- ========================================================================
    -- Extract standard `L₀ ∈ (0, 1]` with `ofReal T L₀ ≤ (F topN 0).aMax`!
    set E_ch := F topN 0
    have hEch_subB : E_ch.toSet ⊆ unitDisk2DU T := by
      rw [← unitDisk_toSet, ← hF_top1]; exact (hF_ord topN topN 0 1).mp ⟨le_rfl, by decide⟩
    have hEch_aMax_le1 : E_ch.aMax ≤ 1 := (aMax_le_one_of_subset_unitDisk hEch_subB).1
    have hL₀_ex : ∃ L₀ : ℝ, 0 < L₀ ∧ L₀ ≤ 1 ∧ ofReal T L₀ ≤ E_ch.aMax := by
      rw [isInfinitesimal_iff_lt] at hA1; push Not at hA1
      obtain ⟨ε, hε, hge⟩ := hA1
      rw [abs_of_pos (aMax_pos T E_ch)] at hge
      exact ⟨min 1 ε, lt_min one_pos hε, min_le_left _ _, le_trans ((ofReal_le_iff T).mpr (min_le_right _ _)) hge⟩
    obtain ⟨L₀, hL₀, hL₀_le, ha_ge⟩ := hL₀_ex
    have hL₀T_pos : (0 : T.carrier) < ofReal T L₀ := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hL₀
    -- Show `E_ch.aMin` is infinitesimal (from `IsLittleO E_ch.area (unitDisk T).area` and `aMax ≥ L₀`)!
    have hEch_area_inf : IsInfinitesimal E_ch.area := by
      have h := hF_area topN topN 0 1 (by decide)
      rw [hF_top1] at h
      have hu : (unitDisk T).area = piU T := by simp [ShapeEllipseU.area, unitDisk, ShapeEllipseU.det, sqrtU_one]
      rw [hu] at h
      rw [isInfinitesimal_iff_lt]; intro ε hε
      have h1 := (isLittleO_pos_iff E_ch.area_pos.le (piU_pos T)).mp h (4 / ε) (by positivity)
      have hpi4 : piU T < 4 := by have : ofReal T Real.pi < ofReal T 4 := ofReal_strictMono T Real.pi_lt_four; simpa [piU, map_ofNat] using this
      have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
      rw [map_div₀, map_ofNat] at h1
      rw [abs_of_pos E_ch.area_pos]
      have hm := mul_le_mul_of_nonneg_right h1 hεT.le
      rw [show (4 : T.carrier) / ofReal T ε * E_ch.area * ofReal T ε = 4 * E_ch.area by field_simp [hεT.ne']] at hm
      nlinarith only [hm, hpi4, hεT]
    have hEch_aMin_inf : IsInfinitesimal E_ch.aMin := by
      have hpi3 : (3 : T.carrier) < piU T := by have : ofReal T 3 < ofReal T Real.pi := ofReal_strictMono T Real.pi_gt_three; simpa [piU, map_ofNat] using this
      have hprod := aMin_mul_aMax T E_ch
      rw [isInfinitesimal_iff_lt]; intro ε hε
      have h1 := (isInfinitesimal_iff_lt.mp hEch_area_inf) (3 * L₀ * ε) (by positivity)
      rw [abs_of_pos E_ch.area_pos, map_mul, map_mul, map_ofNat] at h1
      have hAe : E_ch.area = piU T * (E_ch.aMin * E_ch.aMax) := by dsimp only [ShapeEllipseU.area]; rw [hprod]
      rw [abs_of_pos (aMin_pos T E_ch)]
      have h3 : 3 * ofReal T L₀ * E_ch.aMin < piU T * (E_ch.aMin * E_ch.aMax) := by
        have h1' : ofReal T L₀ * E_ch.aMin ≤ E_ch.aMin * E_ch.aMax := by nlinarith only [ha_ge, aMin_pos T E_ch]
        have hpos' : 0 < ofReal T L₀ * E_ch.aMin := mul_pos hL₀T_pos (aMin_pos T E_ch)
        nlinarith only [h1', hpi3, hpos']
      nlinarith only [h1, hAe, h3, hL₀T_pos]
    -- Chord endpoints `P, Q := c ± a * (cos ψ_c, sin ψ_c)` with `‖P - Q‖ = 2 a ≥ 2 L₀`!
    obtain ⟨ψ_c, hdec_c⟩ := exists_principal_angle_decomp E_ch
    set P : T.carrier × T.carrier := (E_ch.cx + E_ch.aMax * cosU T ψ_c, E_ch.cy + E_ch.aMax * sinU T ψ_c)
    set Q : T.carrier × T.carrier := (E_ch.cx - E_ch.aMax * cosU T ψ_c, E_ch.cy - E_ch.aMax * sinU T ψ_c)
    have hEch_q_all : ∀ u : T.carrier × T.carrier,
        E_ch.quadForm u = E_ch.aMax ^ 2 * (u.1 * cosU T ψ_c + u.2 * sinU T ψ_c) ^ 2 +
          E_ch.aMin ^ 2 * (-u.1 * sinU T ψ_c + u.2 * cosU T ψ_c) ^ 2 := by
      have hs11 : E_ch.s11 = E_ch.aMax ^ 2 * cosU T ψ_c ^ 2 + E_ch.aMin ^ 2 * sinU T ψ_c ^ 2 := by
        have h := hdec_c 0; simp [quadForm, cosU_zero, sinU_zero, cosU_neg, sinU_neg] at h; exact h
      have hs22 : E_ch.s22 = E_ch.aMax ^ 2 * sinU T ψ_c ^ 2 + E_ch.aMin ^ 2 * cosU T ψ_c ^ 2 := by
        have h := hdec_c (piU T / 2)
        have h1 : cosU T (piU T / 2 - ψ_c) = sinU T ψ_c := by rw [cosU_sub, cosU_pi_div_two, sinU_pi_div_two]; ring
        have h2 : sinU T (piU T / 2 - ψ_c) = cosU T ψ_c := by rw [sinU_sub, cosU_pi_div_two, sinU_pi_div_two]; ring
        simp only [quadForm, cosU_pi_div_two, sinU_pi_div_two, zero_pow (by norm_num : 2 ≠ 0), one_pow, mul_zero, mul_one, zero_add, add_zero] at h
        rw [h1, h2] at h; exact h
      have hs12 : E_ch.s12 = (E_ch.aMax ^ 2 - E_ch.aMin ^ 2) * cosU T ψ_c * sinU T ψ_c := by
        have h := hdec_c (piU T / 4)
        have hc4 : cosU T (piU T / 4) = ofReal T (Real.sqrt 2 / 2) := by
          have : piU T / 4 = ofReal T (Real.pi / 4) := by dsimp only [piU]; rw [map_div₀, map_ofNat]
          rw [this]; simpa [cosU, Real.cos_pi_div_four] using lift1_ofReal Real.cos T (Real.pi / 4)
        have hs4 : sinU T (piU T / 4) = ofReal T (Real.sqrt 2 / 2) := by
          have : piU T / 4 = ofReal T (Real.pi / 4) := by dsimp only [piU]; rw [map_div₀, map_ofNat]
          rw [this]; simpa [sinU, Real.sin_pi_div_four] using lift1_ofReal Real.sin T (Real.pi / 4)
        have hsq2 : (ofReal T (Real.sqrt 2 / 2)) ^ 2 = (1 / 2 : T.carrier) := by
          rw [← map_pow, show (Real.sqrt 2 / 2) ^ 2 = 1 / 2 by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num, map_div₀, map_one, map_ofNat]
        dsimp only [quadForm] at h; rw [cosU_sub, sinU_sub, hc4, hs4] at h
        have h1 : E_ch.s11 * (ofReal T (Real.sqrt 2 / 2)) ^ 2 + 2 * E_ch.s12 * ofReal T (Real.sqrt 2 / 2) * ofReal T (Real.sqrt 2 / 2) +
            E_ch.s22 * (ofReal T (Real.sqrt 2 / 2)) ^ 2 = (E_ch.s11 + E_ch.s22) / 2 + E_ch.s12 := by
          linear_combination (E_ch.s11 + 2 * E_ch.s12 + E_ch.s22) * hsq2
        have h2 : E_ch.aMax ^ 2 * (ofReal T (Real.sqrt 2 / 2) * cosU T ψ_c + ofReal T (Real.sqrt 2 / 2) * sinU T ψ_c) ^ 2 +
            E_ch.aMin ^ 2 * (ofReal T (Real.sqrt 2 / 2) * cosU T ψ_c - ofReal T (Real.sqrt 2 / 2) * sinU T ψ_c) ^ 2 =
            (E_ch.aMax ^ 2 + E_ch.aMin ^ 2) / 2 * (cosU T ψ_c ^ 2 + sinU T ψ_c ^ 2) +
            (E_ch.aMax ^ 2 - E_ch.aMin ^ 2) * cosU T ψ_c * sinU T ψ_c := by
          linear_combination (E_ch.aMax ^ 2 * (cosU T ψ_c + sinU T ψ_c) ^ 2 + E_ch.aMin ^ 2 * (cosU T ψ_c - sinU T ψ_c) ^ 2) * hsq2
        have htr : E_ch.s11 + E_ch.s22 = (E_ch.aMax ^ 2 + E_ch.aMin ^ 2) * (cosU T ψ_c ^ 2 + sinU T ψ_c ^ 2) := by
          rw [hs11, hs22]; ring
        linarith
      intro u; dsimp only [quadForm]; rw [hs11, hs12, hs22]; ring
    have hPQ_norm : P.1 ^ 2 + P.2 ^ 2 ≤ 1 ∧ Q.1 ^ 2 + Q.2 ^ 2 ≤ 1 := by
      have hgen : ∀ s : T.carrier, s ^ 2 = 1 →
          let X : T.carrier × T.carrier := (E_ch.cx + s * E_ch.aMax * cosU T ψ_c, E_ch.cy + s * E_ch.aMax * sinU T ψ_c)
          X.1 ^ 2 + X.2 ^ 2 ≤ 1 := fun s hs => by
        dsimp only
        set X : T.carrier × T.carrier := (E_ch.cx + s * E_ch.aMax * cosU T ψ_c, E_ch.cy + s * E_ch.aMax * sinU T ψ_c)
        by_cases hX0 : X.1 ^ 2 + X.2 ^ 2 = 0
        · rw [hX0]; norm_num
        · set r := sqrtU T (X.1 ^ 2 + X.2 ^ 2)
          have hr_pos : 0 < r := sqrtU_pos T (lt_of_le_of_ne (by positivity) (Ne.symm hX0))
          have hr_sq : r ^ 2 = X.1 ^ 2 + X.2 ^ 2 := sqrtU_sq T (by positivity)
          have hu1 : (X.1 / r) ^ 2 + (X.2 / r) ^ 2 = 1 := by field_simp [hr_pos.ne']; linear_combination -hr_sq
          have hsf_le1 := (aMax_le_one_of_subset_unitDisk hEch_subB).2 (X.1 / r, X.2 / r) hu1
          have hw_ge : s * E_ch.aMax * (cosU T ψ_c * (X.1 / r) + sinU T ψ_c * (X.2 / r)) ≤ E_ch.halfWidth (X.1 / r, X.2 / r) := by
            have hq : (s * E_ch.aMax * (cosU T ψ_c * (X.1 / r) + sinU T ψ_c * (X.2 / r))) ^ 2 ≤ E_ch.quadForm (X.1 / r, X.2 / r) := by
              rw [hEch_q_all]; have hnn : 0 ≤ E_ch.aMin ^ 2 * (-(X.1 / r) * sinU T ψ_c + (X.2 / r) * cosU T ψ_c) ^ 2 := by positivity
              have heq : (s * E_ch.aMax * (cosU T ψ_c * (X.1 / r) + sinU T ψ_c * (X.2 / r))) ^ 2 =
                  E_ch.aMax ^ 2 * ((X.1 / r) * cosU T ψ_c + (X.2 / r) * sinU T ψ_c) ^ 2 := by
                linear_combination E_ch.aMax ^ 2 * ((X.1 / r) * cosU T ψ_c + (X.2 / r) * sinU T ψ_c) ^ 2 * hs
              linarith
            have := sqrtU_le_sqrtU T hq; rw [sqrtU_sq_eq_abs] at this; exact le_trans (le_abs_self _) this
          have hr_le : r ≤ E_ch.supportFn (X.1 / r, X.2 / r) := by
            dsimp only [supportFn]
            have hdot : X.1 * (X.1 / r) + X.2 * (X.2 / r) = r := by field_simp [hr_pos.ne']; linear_combination -hr_sq
            have hsplit : X.1 * (X.1 / r) + X.2 * (X.2 / r) =
                (E_ch.cx * (X.1 / r) + E_ch.cy * (X.2 / r)) + s * E_ch.aMax * (cosU T ψ_c * (X.1 / r) + sinU T ψ_c * (X.2 / r)) := by
              dsimp only [X]; ring
            linarith
          have : r ≤ 1 := le_trans hr_le hsf_le1
          rw [← hr_sq]; nlinarith only [this, hr_pos]
      exact ⟨by simpa [P] using hgen 1 (by norm_num), by simpa [Q, sub_eq_add_neg] using hgen (-1) (by norm_num)⟩
    -- Dichotomy: every `θ` with `1 - E_ch.supportTheta θ ∈ m_K` has `(cos θ, sin θ)` infinitesimally close to `P` OR to `Q`!
    have hdich : ∀ θ : T.carrier, IsInfinitesimal (1 - E_ch.supportTheta θ) →
        IsInfinitesimal ((cosU T θ - P.1) ^ 2 + (sinU T θ - P.2) ^ 2) ∨
        IsInfinitesimal ((cosU T θ - Q.1) ^ 2 + (sinU T θ - Q.2) ^ 2) := fun θ hgap => by
      have hw_le : E_ch.halfWidth (cosU T θ, sinU T θ) ≤ E_ch.aMax * |cosU T (θ - ψ_c)| + E_ch.aMin := by
        have hq : E_ch.quadForm (cosU T θ, sinU T θ) ≤ (E_ch.aMax * |cosU T (θ - ψ_c)| + E_ch.aMin) ^ 2 := by
          rw [hdec_c θ]
          have hs2 : sinU T (θ - ψ_c) ^ 2 ≤ 1 := by nlinarith [cosU_sq_add_sinU_sq T (θ - ψ_c), sq_nonneg (cosU T (θ - ψ_c))]
          have h1 : E_ch.aMin ^ 2 * sinU T (θ - ψ_c) ^ 2 ≤ E_ch.aMin ^ 2 := by nlinarith only [hs2, sq_nonneg E_ch.aMin]
          have h2 : (E_ch.aMax * |cosU T (θ - ψ_c)|) ^ 2 = E_ch.aMax ^ 2 * cosU T (θ - ψ_c) ^ 2 := by rw [mul_pow, sq_abs]
          have h3 : 0 ≤ 2 * (E_ch.aMax * |cosU T (θ - ψ_c)|) * E_ch.aMin := by
            have := aMax_pos T E_ch; have := aMin_pos T E_ch; positivity
          nlinarith only [h1, h2, h3]
        have := sqrtU_le_sqrtU T hq
        rwa [sqrtU_sq_eq_abs, abs_of_pos (by have := aMax_pos T E_ch; have := aMin_pos T E_ch; positivity)] at this
      have hdot_P : P.1 * cosU T θ + P.2 * sinU T θ = E_ch.cx * cosU T θ + E_ch.cy * sinU T θ + E_ch.aMax * cosU T (θ - ψ_c) := by
        dsimp only [P]; rw [cosU_sub]; ring
      have hdot_Q : Q.1 * cosU T θ + Q.2 * sinU T θ = E_ch.cx * cosU T θ + E_ch.cy * sinU T θ - E_ch.aMax * cosU T (θ - ψ_c) := by
        dsimp only [Q]; rw [cosU_sub]; ring
      by_cases hcos0 : 0 ≤ cosU T (θ - ψ_c)
      · left
        rw [abs_of_nonneg hcos0] at hw_le
        have h1m : 1 - (P.1 * cosU T θ + P.2 * sinU T θ) ≤ (1 - E_ch.supportTheta θ) + E_ch.aMin := by
          dsimp only [supportTheta, supportFn] at *; linarith
        have hdist : (cosU T θ - P.1) ^ 2 + (sinU T θ - P.2) ^ 2 ≤ 2 * ((1 - E_ch.supportTheta θ) + E_ch.aMin) := by
          have hid : (cosU T θ - P.1) ^ 2 + (sinU T θ - P.2) ^ 2 =
              (cosU T θ ^ 2 + sinU T θ ^ 2) + (P.1 ^ 2 + P.2 ^ 2) - 2 * (P.1 * cosU T θ + P.2 * sinU T θ) := by ring
          rw [hid, cosU_sq_add_sinU_sq]; linarith [hPQ_norm.1]
        rw [isInfinitesimal_iff_lt]; intro ε hε
        have h := (isInfinitesimal_iff_lt.mp (hgap.add hEch_aMin_inf)) (ε / 2) (by positivity)
        have hgap_nn : 0 ≤ 1 - E_ch.supportTheta θ := by
          have h1 : E_ch.supportTheta θ ≤ 1 := (aMax_le_one_of_subset_unitDisk hEch_subB).2 (cosU T θ, sinU T θ) (cosU_sq_add_sinU_sq T θ)
          linarith
        rw [abs_of_nonneg (by linarith [aMin_pos T E_ch]), map_div₀, map_ofNat] at h
        rw [abs_of_nonneg (by positivity)]; linarith
      · right
        push Not at hcos0; rw [abs_of_neg hcos0] at hw_le
        have h1m : 1 - (Q.1 * cosU T θ + Q.2 * sinU T θ) ≤ (1 - E_ch.supportTheta θ) + E_ch.aMin := by
          dsimp only [supportTheta, supportFn] at *; linarith
        have hdist : (cosU T θ - Q.1) ^ 2 + (sinU T θ - Q.2) ^ 2 ≤ 2 * ((1 - E_ch.supportTheta θ) + E_ch.aMin) := by
          have hid : (cosU T θ - Q.1) ^ 2 + (sinU T θ - Q.2) ^ 2 =
              (cosU T θ ^ 2 + sinU T θ ^ 2) + (Q.1 ^ 2 + Q.2 ^ 2) - 2 * (Q.1 * cosU T θ + Q.2 * sinU T θ) := by ring
          rw [hid, cosU_sq_add_sinU_sq]; linarith [hPQ_norm.2]
        rw [isInfinitesimal_iff_lt]; intro ε hε
        have h := (isInfinitesimal_iff_lt.mp (hgap.add hEch_aMin_inf)) (ε / 2) (by positivity)
        have hgap_nn : 0 ≤ 1 - E_ch.supportTheta θ := by
          have h1 : E_ch.supportTheta θ ≤ 1 := (aMax_le_one_of_subset_unitDisk hEch_subB).2 (cosU T θ, sinU T θ) (cosU_sq_add_sinU_sq T θ)
          linarith
        rw [abs_of_nonneg (by linarith [aMin_pos T E_ch]), map_div₀, map_ofNat] at h
        rw [abs_of_nonneg (by positivity)]; linarith
    -- 8-coloring of `2³`-boxes `(a < b)` on `[nonosc_N]³`:
    classical
    have hbox_wit : ∀ (a b : Fin 3 → Fin nonosc_N), (∀ i, a i < b i) → ∀ j : Fin 3,
        ∃ θ : T.carrier,
          (F (Function.update b j (a j)) 2).supportTheta θ < (F (Function.update a j (b j)) 0).supportTheta θ ∧
          (IsInfinitesimal ((cosU T θ - P.1) ^ 2 + (sinU T θ - P.2) ^ 2) ∨
           IsInfinitesimal ((cosU T θ - Q.1) ^ 2 + (sinU T θ - Q.2) ^ 2)) := fun a b hab j => by
      obtain ⟨θ, hlt⟩ := hwit_F (Function.update a j (b j)) (Function.update b j (a j)) (fun h => by
        have hj := h j; simp only [Function.update_self] at hj; exact not_lt_of_ge hj (hab j))
      have hgap : IsInfinitesimal (1 - E_ch.supportTheta θ) := by
        have h1 := (subset_iff_supportTheta_le T _ _).mp ((hF_ord (Function.update b j (a j)) (Function.update b j (a j)) 1 2).mp ⟨le_rfl, by decide⟩) θ
        have h2 := (subset_iff_supportTheta_le T _ _).mp ((hF_ord (Function.update a j (b j)) topN 0 0).mp ⟨hle_top _, le_rfl⟩) θ
        have hnd_b := (abs_le.mp (hF_nd (Function.update b j (a j)) θ)).1
        have hsup1 : E_ch.supportTheta θ ≤ 1 := (aMax_le_one_of_subset_unitDisk hEch_subB).2 (cosU T θ, sinU T θ) (cosU_sq_add_sinU_sq T θ)
        rw [isInfinitesimal_iff_lt]; intro ε hε
        have h := (isInfinitesimal_iff_lt.mp hηF_inf) ε hε; rw [abs_of_nonneg hηF0] at h
        rw [abs_of_nonneg (by linarith)]; linarith
      exact ⟨θ, hlt, hdich θ hgap⟩
    let chi : (Fin 3 → Fin nonosc_N) → (Fin 3 → Fin nonosc_N) → Fin 3 → Bool := fun a b j =>
      if h : ∀ i, a i < b i then
        if IsInfinitesimal ((cosU T (Classical.choose (hbox_wit a b h j)) - P.1) ^ 2 +
            (sinU T (Classical.choose (hbox_wit a b h j)) - P.2) ^ 2) then false else true
      else false
    let col : (Fin 3 → Fin nonosc_N) → (Fin 3 → Fin nonosc_N) → Fin 8 := fun a b =>
      ⟨(if chi a b 0 then 1 else 0) + 2 * (if chi a b 1 then 1 else 0) + 4 * (if chi a b 2 then 1 else 0), by
        cases chi a b 0 <;> cases chi a b 1 <;> cases chi a b 2 <;> decide⟩
    set N_ram := Classical.choose (EllipseOrders.Proofs.product_ramsey_box_proved 3 4 8 (by norm_num))
    have hN_le : N_ram ≤ nonosc_N := le_max_right _ _
    have hram := Classical.choose_spec (EllipseOrders.Proofs.product_ramsey_box_proved 3 4 8 (by norm_num))
      (fun box => col (fun i => ⟨(box i).1.1, lt_of_lt_of_le (box i).1.2 hN_le⟩) (fun i => ⟨(box i).2.1, lt_of_lt_of_le (box i).2.2 hN_le⟩))
    obtain ⟨emb_r, c_star, hemb_r, hmono_col⟩ := hram
    set emb : Fin 3 → Fin 4 → Fin nonosc_N := fun i t => ⟨(emb_r i t).1, lt_of_lt_of_le (emb_r i t).2 hN_le⟩
    have hemb : ∀ i, StrictMono (emb i) := fun i t₁ t₂ ht => hemb_r i ht
    -- Decode `c_star : Fin 8` into `(χ₀*, χ₁*, χ₂*) : Fin 3 → Bool`!
    set c0 : Bool := decide (c_star.1 % 2 = 1)
    set c1 : Bool := decide ((c_star.1 / 2) % 2 = 1)
    set c2 : Bool := decide (c_star.1 / 4 = 1)
    have hchi_const : ∀ (a b : Fin 3 → Fin 4), (∀ i, a i < b i) →
        chi (fun i => emb i (a i)) (fun i => emb i (b i)) 0 = c0 ∧
        chi (fun i => emb i (a i)) (fun i => emb i (b i)) 1 = c1 ∧
        chi (fun i => emb i (a i)) (fun i => emb i (b i)) 2 = c2 := fun a b hab => by
      have hc := hmono_col a b hab
      have hval : (col (fun i => emb i (a i)) (fun i => emb i (b i))).1 = c_star.1 := congrArg Fin.val hc
      have hcs8 := c_star.2
      dsimp only [col, c0, c1, c2] at hval ⊢
      cases h0 : chi (fun i => emb i (a i)) (fun i => emb i (b i)) 0 <;>
        cases h1 : chi (fun i => emb i (a i)) (fun i => emb i (b i)) 1 <;>
        cases h2 : chi (fun i => emb i (a i)) (fun i => emb i (b i)) 2 <;>
        (simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte] at hval; rw [← hval]; decide)
    have hpig : ∃ (σ : Equiv.Perm (Fin 3)) (c_win : Bool),
        (if σ 0 = 0 then c0 else if σ 0 = 1 then c1 else c2) = c_win ∧
        (if σ 1 = 0 then c0 else if σ 1 = 1 then c1 else c2) = c_win := by
      cases c0 <;> cases c1 <;> cases c2
      · exact ⟨1, false, by simp⟩
      · exact ⟨1, false, by simp⟩
      · exact ⟨Equiv.swap 1 2, false, by simp [Equiv.swap_apply_def]⟩
      · exact ⟨Equiv.swap 0 2, true, by simp [Equiv.swap_apply_def]⟩
      · exact ⟨Equiv.swap 0 2, false, by simp [Equiv.swap_apply_def]⟩
      · exact ⟨Equiv.swap 1 2, true, by simp [Equiv.swap_apply_def]⟩
      · exact ⟨1, true, by simp⟩
      · exact ⟨1, true, by simp⟩
    obtain ⟨σ, c_win, hσ0, hσ1⟩ := hpig
    set R : T.carrier × T.carrier := if c_win then Q else P
    -- Helper: for any box `(a < b)` on the `σ`-permuted `[4]³` and `j ∈ {0, 1}`, get a witness close to `R`!
    have hbox_R : ∀ (a b : Fin 3 → Fin 4), (∀ i, a i < b i) → ∀ j : Fin 3, (j = 0 ∨ j = 1) →
        ∃ θ : T.carrier,
          (F (fun i => emb i (Function.update b j (a j) (σ.symm i))) 2).supportTheta θ <
          (F (fun i => emb i (Function.update a j (b j) (σ.symm i))) 0).supportTheta θ ∧
          IsInfinitesimal ((cosU T θ - R.1) ^ 2 + (sinU T θ - R.2) ^ 2) := by
      intro a b hab j hj
      set a' : Fin 3 → Fin 4 := fun i => a (σ.symm i)
      set b' : Fin 3 → Fin 4 := fun i => b (σ.symm i)
      have hab' : ∀ i, a' i < b' i := fun i => hab (σ.symm i)
      have hemb_ab : ∀ i, emb i (a' i) < emb i (b' i) := fun i => hemb i (hab' i)
      set j' := σ j
      set θ := Classical.choose (hbox_wit (fun i => emb i (a' i)) (fun i => emb i (b' i)) hemb_ab j')
      have hspec := Classical.choose_spec (hbox_wit (fun i => emb i (a' i)) (fun i => emb i (b' i)) hemb_ab j')
      have hupd1 : Function.update (fun i => emb i (b' i)) j' (emb j' (a' j')) =
          fun i => emb i (Function.update b j (a j) (σ.symm i)) := by
        ext i; by_cases hi : i = j'
        · subst hi; simp [j', a', b']
        · have hne : σ.symm i ≠ j := fun h => by
            apply hi; dsimp only [j']; rw [← h, Equiv.apply_symm_apply]
          simp [hi, hne, b']
      have hupd2 : Function.update (fun i => emb i (a' i)) j' (emb j' (b' j')) =
          fun i => emb i (Function.update a j (b j) (σ.symm i)) := by
        ext i; by_cases hi : i = j'
        · subst hi; simp [j', a', b']
        · have hne : σ.symm i ≠ j := fun h => by
            apply hi; dsimp only [j']; rw [← h, Equiv.apply_symm_apply]
          simp [hi, hne, a']
      have hlt : (F (fun i => emb i (Function.update b j (a j) (σ.symm i))) 2).supportTheta θ <
          (F (fun i => emb i (Function.update a j (b j) (σ.symm i))) 0).supportTheta θ := by
        rw [← hupd1, ← hupd2]; exact hspec.1
      have hchi_j : chi (fun i => emb i (a' i)) (fun i => emb i (b' i)) j' = c_win := by
        have hc := hchi_const a' b' hab'
        rcases hj with rfl | rfl
        · dsimp only [j'] at *; cases h0 : σ 0 using Fin.cases
          · simp [h0] at hσ0; rw [← hσ0]; exact hc.1
          · rename_i k; fin_cases k
            · simp [h0] at hσ0; rw [← hσ0]; exact hc.2.1
            · simp [h0] at hσ0; rw [← hσ0]; exact hc.2.2
        · dsimp only [j'] at *; cases h1 : σ 1 using Fin.cases
          · simp [h1] at hσ1; rw [← hσ1]; exact hc.1
          · rename_i k; fin_cases k
            · simp [h1] at hσ1; rw [← hσ1]; exact hc.2.1
            · simp [h1] at hσ1; rw [← hσ1]; exact hc.2.2
      refine ⟨θ, hlt, ?_⟩
      dsimp only [chi] at hchi_j; rw [dif_pos hemb_ab] at hchi_j
      split_ifs at hchi_j with hP
      · have hcw : c_win = false := hchi_j.symm
        simp only [R, hcw, Bool.false_eq_true, ↓reduceIte]; exact hP
      · have hcw : c_win = true := hchi_j.symm
        simp only [R, hcw, ↓reduceIte]
        exact hspec.2.resolve_left hP
    -- Extract the 4 witnesses in `F` (all close to `R`!):
    obtain ⟨ψ₁_raw, hψ₁_F, hψ₁_R⟩ := hbox_R ![1, 0, 0] ![2, 3, 3] (fun i => by fin_cases i <;> decide) 0 (Or.inl rfl)
    obtain ⟨ψ₂_raw, hψ₂_F, hψ₂_R⟩ := hbox_R ![0, 1, 0] ![3, 2, 3] (fun i => by fin_cases i <;> decide) 1 (Or.inr rfl)
    obtain ⟨αM_raw, hαM_F, hαM_R⟩ := hbox_R ![0, 2, 0] ![2, 3, 2] (fun i => by fin_cases i <;> decide) 1 (Or.inr rfl)
    obtain ⟨γM_raw, hγM_F, hγM_R⟩ := hbox_R ![0, 2, 0] ![1, 3, 2] (fun i => by fin_cases i <;> decide) 0 (Or.inl rfl)
    -- Shift `ψ₂, αM, γM` into `[ψ₁_raw - π, ψ₁_raw + π]`! They are ALL infinitesimally close to `ψ₁_raw`!
    set ψ₁ := ψ₁_raw
    have hshift_inf : ∀ θ_raw : T.carrier,
        IsInfinitesimal ((cosU T θ_raw - R.1) ^ 2 + (sinU T θ_raw - R.2) ^ 2) →
        ∃ θ : T.carrier, cosU T θ = cosU T θ_raw ∧ sinU T θ = sinU T θ_raw ∧ IsInfinitesimal (θ - ψ₁) := fun θ_raw hR => by
      obtain ⟨θ, hc, hs, hwin⟩ := exists_angle_in_pi_window T ψ₁ θ_raw
      refine ⟨θ, hc, hs, isInfinitesimal_angle_of_chord_inf hwin ?_⟩
      have hle : (cosU T θ - cosU T ψ₁) ^ 2 + (sinU T θ - sinU T ψ₁) ^ 2 ≤
          2 * ((cosU T θ_raw - R.1) ^ 2 + (sinU T θ_raw - R.2) ^ 2) +
          2 * ((cosU T ψ₁ - R.1) ^ 2 + (sinU T ψ₁ - R.2) ^ 2) := by
        rw [hc, hs]; nlinarith [sq_nonneg (cosU T θ_raw + cosU T ψ₁ - 2 * R.1), sq_nonneg (sinU T θ_raw + sinU T ψ₁ - 2 * R.2)]
      rw [isInfinitesimal_iff_lt]; intro ε hε
      have h1 := (isInfinitesimal_iff_lt.mp (hR.add hψ₁_R)) (ε / 2) (by positivity)
      rw [abs_of_nonneg (by positivity), map_div₀, map_ofNat] at h1
      rw [abs_of_nonneg (by positivity)]; linarith
    obtain ⟨ψ₂, hc2, hs2, hψ₂_inf⟩ := hshift_inf ψ₂_raw hψ₂_R
    obtain ⟨αM, hcα, hsα, hαM_inf⟩ := hshift_inf αM_raw hαM_R
    obtain ⟨γM, hcγ, hsγ, hγM_inf⟩ := hshift_inf γM_raw hγM_R
    -- Re-normalize the `σ`-permuted `[4]³` subgrid `F_sub x a := F (fun i => emb i (x (σ.symm i))) a` at `w = ![2, 2, 2]`!
    set Fsub : (Fin 3 → Fin 4) → Fin 3 → ShapeEllipseU T := fun x a => F (fun i => emb i (x (σ.symm i))) a
    have hFsub_ord : ∀ x y a b, (x ≤ y ∧ a ≤ b) ↔ (Fsub x a).toSet ⊆ (Fsub y b).toSet := fun x y a b => by
      dsimp only [Fsub]; rw [← hF_ord]; constructor
      · rintro ⟨hxy, hab⟩; exact ⟨fun i => (hemb i).monotone (hxy (σ.symm i)), hab⟩
      · rintro ⟨hxy, hab⟩; exact ⟨fun i => by have := (hemb (σ i)).le_iff_le.mp (hxy (σ i)); simpa using this, hab⟩
    set Ew_ref := Fsub ![2, 2, 2] 1
    set G : (Fin 3 → Fin 4) → Fin 3 → ShapeEllipseU T := fun x a => Ew_ref.northNorm (Fsub x a)
    -- Wait: notice `hψ₁_F`, `hψ₂_F`, `hαM_F`, `hγM_F` are in `Fsub`, NOT `G`!
    -- Even better: `Ew_ref = Fsub ![2, 2, 2] 1` is `ηF`-nearDisk, so `Ew_ref ⊆ F topN 1 = unitDisk T` ALREADY!
    -- We don't even NEED to re-normalize `Fsub` to `G` for the witnesses — just apply `lem_3_6_chord_basin` to `Fsub ![2, 2, 2] 0 ⊆ F topN 1 = unitDisk T`?!
    -- WAIT A SECOND!! STOP EVERYTHING AND CHECK THAT!!
    -- For `nonosc_close_on_4cube` on `Fsub` ITSELF:
    -- `hquad_lo` wants: `ofReal T c_lo * (θ - θ_lo)^2 ≤ (Fsub ![2, 2, 2] 1).supportTheta θ - (Fsub ![2, 2, 2] 0).supportTheta θ`!
    -- Compare `(Fsub ![2, 2, 2] 1).supportTheta θ` vs `1`: they differ by `≤ ηF` (NOT `0`!), so we MUST normalize `Fsub ![2, 2, 2] 1 ↦ unitDisk T` (so `G ![2, 2, 2] 1 = unitDisk T` EXACTLY, and `G` has `1 - (G ![2, 2, 2] 0).supportTheta = (G ![2, 2, 2] 1).supportTheta - (G ![2, 2, 2] 0).supportTheta`!)!
    -- And how do the witnesses `ψ₁, ψ₂, αM, γM` transform under `Ew_ref.northNorm`?!
    -- Because `Ew_ref` is `ηF`-nearDisk, its `northNorm` inverse `N = I + O(ηF)` transforms EVERY witness angle `θ` by an INFINITESIMAL shift `θ' = θ + o(1)` (using `hmap_angle` from `outer_wedge_of_not_innerOsc`!)!!
    -- EVEN SIMPLER!! Just test the 4 non-inclusions DIRECTLY on `G`!
    -- Wait: if `(Fsub x 0) ⊄ (Fsub y 2)` witnesses at `θ_raw` with `θ_raw` near `R`, then in `G = Ew_ref.northNorm ∘ Fsub`, the EXACT SAME non-inclusion `(G x 0) ⊄ (G y 2)` witnesses at `θ' = Φ(θ_raw)` where `Φ(θ) = angle(Nᵀ u(θ) / ‖Nᵀ u(θ)‖)` satisfies `|Φ(θ) - θ| ∈ m_K` AND `(G y 2).supportTheta (Φ θ) < (G x 0).supportTheta (Φ θ)`!!
    -- CHECK THAT!!
    -- `Fsub x 0 = (G x 0).affineMap N (cx, cy)`, so `Fsub x 0 (u(θ)) - Fsub y 2 (u(θ)) = ‖Nᵀ u(θ)‖ * (G x 0 (u(Φ θ)) - G y 2 (u(Φ θ)))`!!
    -- **SO `Fsub y 2 (θ) < Fsub x 0 (θ)` ⟺ `G y 2 (Φ θ) < G x 0 (Φ θ)` WITH `|Φ θ - θ| ∈ m_K`!!**
    -- OH!! MY!! GOD!! ONE 3-LINE PULLBACK MAPS ALL 4 WITNESSES DIRECTLY TO `G` PRESERVING `IsInfinitesimal (θ' - ψ₁')`!!
    have hG_w1 : G ![2, 2, 2] 1 = unitDisk T := northNorm_self_eq_unitDisk Ew_ref
    have hG_ord : ∀ x y a b, (x ≤ y ∧ a ≤ b) ↔ (G x a).toSet ⊆ (G y b).toSet := fun x y a b => by
      dsimp only [G, northNorm]; rw [affineMap_subset_iff]; exact hFsub_ord x y a b
    have hdet_w_ne : sqrtU T (Ew_ref.s22 / Ew_ref.det) * (1 / sqrtU T Ew_ref.s22) -
        -Ew_ref.s12 / sqrtU T (Ew_ref.s22 * Ew_ref.det) * 0 ≠ 0 := by
      simp only [mul_zero, sub_zero]
      exact mul_ne_zero (sqrtU_pos T (div_pos Ew_ref.s22_pos Ew_ref.det_pos)).ne' (one_div_ne_zero (sqrtU_pos T Ew_ref.s22_pos).ne')
    have hG_area_eq : ∀ x a, (G x a).area = |sqrtU T (Ew_ref.s22 / Ew_ref.det) * (1 / sqrtU T Ew_ref.s22) -
        -Ew_ref.s12 / sqrtU T (Ew_ref.s22 * Ew_ref.det) * 0| * (Fsub x a).area := fun x a => by
      dsimp only [G, northNorm]; exact affineMap_area _ _ _ _ _ _ _ _
    have hG_area : ∀ x y a b, a < b → IsLittleO (G x a).area (G y b).area := fun x y a b hab => by
      rw [isLittleO_pos_iff (G x a).area_pos.le (G y b).area_pos]; intro C hC
      have h1 := (isLittleO_pos_iff (Fsub x a).area_pos.le (Fsub y b).area_pos).mp (hF_area _ _ a b hab) C hC
      rw [hG_area_eq, hG_area_eq]
      have hdp := abs_pos.mpr hdet_w_ne
      have h2 := mul_le_mul_of_nonneg_left h1 hdp.le
      linarith only [h2, show |sqrtU T (Ew_ref.s22 / Ew_ref.det) * (1 / sqrtU T Ew_ref.s22) -
        -Ew_ref.s12 / sqrtU T (Ew_ref.s22 * Ew_ref.det) * 0| * (ofReal T C * (Fsub x a).area) =
        ofReal T C * (|sqrtU T (Ew_ref.s22 / Ew_ref.det) * (1 / sqrtU T Ew_ref.s22) -
        -Ew_ref.s12 / sqrtU T (Ew_ref.s22 * Ew_ref.det) * 0| * (Fsub x a).area) by ring]
    have hG_pinch : ∀ x y a, x ≤ y → IsInfinitesimal ((G y a).area / (G x a).area - 1) := fun x y a hxy => by
      have hrat : (G y a).area / (G x a).area = (Fsub y a).area / (Fsub x a).area := by
        rw [hG_area_eq, hG_area_eq]; exact mul_div_mul_left _ _ (abs_pos.mpr hdet_w_ne).ne'
      rw [hrat]; exact hF_pinch _ _ a (fun i => (hemb i).monotone (hxy (σ.symm i)))
    have hG_not12 : ∀ x, ¬ IsInnerCurvOsc (G x 1) (G x 2) := fun x => by
      dsimp only [G, northNorm]; rw [isInnerCurvOsc_affineMap]; exact hF_not12 _
    have hEw_nd : Ew_ref.nearDisk ηF := hF_nd _
    have hpush_wit : ∀ (x y : Fin 3 → Fin 4) (θ : T.carrier),
        (Fsub y 2).supportTheta θ < (Fsub x 0).supportTheta θ →
        ∃ θ' : T.carrier, (G y 2).supportTheta θ' < (G x 0).supportTheta θ' ∧ IsInfinitesimal (θ' - θ) := by
      obtain ⟨hm11_pos, hm22_pos, _, _, _, hn11_inf, hn12_inf, hn22_inf⟩ :=
        nearDisk_northNorm_inv_inf Ew_ref hηF0 hηF_inf hEw_nd
      set m11 := sqrtU T (Ew_ref.s22 / Ew_ref.det); set m12 := -Ew_ref.s12 / sqrtU T (Ew_ref.s22 * Ew_ref.det); set m22 := 1 / sqrtU T Ew_ref.s22
      set n11 := 1 / m11; set n12 := -m12 / (m11 * m22); set n22 := 1 / m22
      have hdetN : n11 * n22 - n12 * 0 ≠ 0 := by
        simp only [mul_zero, sub_zero]; exact mul_ne_zero (one_div_pos.mpr hm11_pos).ne' (one_div_pos.mpr hm22_pos).ne'
      have hinv : ∀ e : ShapeEllipseU T, (Ew_ref.northNorm e).affineMap n11 n12 0 n22 Ew_ref.cx Ew_ref.cy hdetN = e :=
        fun e => northNorm_inv_affineMap Ew_ref e hdetN
      intro x y θ hlt
      obtain ⟨hr_pos, _, θ', hc', hs', hθ'_inf⟩ := nearId_angle_map hn11_inf hn12_inf hn22_inf θ
      set v : T.carrier × T.carrier := (n11 * cosU T θ, n12 * cosU T θ + n22 * sinU T θ)
      set r := sqrtU T (v.1 ^ 2 + v.2 ^ 2)
      have hdiff_eq : (Fsub x 0).supportTheta θ - (Fsub y 2).supportTheta θ =
          r * ((G x 0).supportTheta θ' - (G y 2).supportTheta θ') := by
        have h1 := congrArg (fun e => e.supportFn (cosU T θ, sinU T θ)) (hinv (Fsub x 0))
        have h2 := congrArg (fun e => e.supportFn (cosU T θ, sinU T θ)) (hinv (Fsub y 2))
        rw [(G x 0).affineMap_supportFn] at h1; rw [(G y 2).affineMap_supportFn] at h2
        have hv_eq : (n11 * cosU T θ + 0 * sinU T θ, n12 * cosU T θ + n22 * sinU T θ) = v := by simp only [zero_mul, add_zero, v]
        rw [hv_eq] at h1 h2
        have hhom : ∀ e : ShapeEllipseU T, e.supportFn v = r * e.supportTheta θ' := fun e => by
          dsimp only [supportTheta, supportFn, halfWidth, quadForm]; rw [hc', hs']
          have hq : e.s11 * v.1 ^ 2 + 2 * e.s12 * v.1 * v.2 + e.s22 * v.2 ^ 2 =
              r ^ 2 * (e.s11 * (v.1 / r) ^ 2 + 2 * e.s12 * (v.1 / r) * (v.2 / r) + e.s22 * (v.2 / r) ^ 2) := by field_simp [hr_pos.ne']
          rw [hq, sqrtU_mul T (sq_nonneg r), sqrtU_sq_eq_abs, abs_of_pos hr_pos]; field_simp [hr_pos.ne']
        change (Fsub x 0).supportFn (cosU T θ, sinU T θ) - (Fsub y 2).supportFn (cosU T θ, sinU T θ) = _
        rw [← h1, ← h2, hhom (G x 0), hhom (G y 2)]; ring
      exact ⟨θ', by nlinarith only [hdiff_eq, hlt, hr_pos], hθ'_inf⟩
    -- Push the 4 witnesses into `G`!
    have hψ₁_F' : (Fsub ![1, 3, 3] 2).supportTheta ψ₁ < (Fsub ![2, 0, 0] 0).supportTheta ψ₁ := by
      have h1 : Function.update (![2, 3, 3] : Fin 3 → Fin 4) 0 1 = ![1, 3, 3] := by ext i; fin_cases i <;> rfl
      have h2 : Function.update (![1, 0, 0] : Fin 3 → Fin 4) 0 2 = ![2, 0, 0] := by ext i; fin_cases i <;> rfl
      dsimp only [Fsub]; rw [← h1, ← h2]; exact hψ₁_F
    have hψ₂_F' : (Fsub ![3, 1, 3] 2).supportTheta ψ₂ < (Fsub ![0, 2, 0] 0).supportTheta ψ₂ := by
      have h1 : Function.update (![3, 2, 3] : Fin 3 → Fin 4) 1 1 = ![3, 1, 3] := by ext i; fin_cases i <;> rfl
      have h2 : Function.update (![0, 1, 0] : Fin 3 → Fin 4) 1 2 = ![0, 2, 0] := by ext i; fin_cases i <;> rfl
      have heq1 : (Fsub ![3, 1, 3] 2).supportTheta ψ₂ = (Fsub ![3, 1, 3] 2).supportTheta ψ₂_raw := by dsimp only [supportTheta]; rw [hc2, hs2]
      have heq2 : (Fsub ![0, 2, 0] 0).supportTheta ψ₂ = (Fsub ![0, 2, 0] 0).supportTheta ψ₂_raw := by dsimp only [supportTheta]; rw [hc2, hs2]
      rw [heq1, heq2]; dsimp only [Fsub]; rw [← h1, ← h2]; exact hψ₂_F
    have hαM_F' : (Fsub ![2, 2, 2] 2).supportTheta αM < (Fsub ![0, 3, 0] 0).supportTheta αM := by
      have h1 : Function.update (![2, 3, 2] : Fin 3 → Fin 4) 1 2 = ![2, 2, 2] := by ext i; fin_cases i <;> rfl
      have h2 : Function.update (![0, 2, 0] : Fin 3 → Fin 4) 1 3 = ![0, 3, 0] := by ext i; fin_cases i <;> rfl
      have heq1 : (Fsub ![2, 2, 2] 2).supportTheta αM = (Fsub ![2, 2, 2] 2).supportTheta αM_raw := by dsimp only [supportTheta]; rw [hcα, hsα]
      have heq2 : (Fsub ![0, 3, 0] 0).supportTheta αM = (Fsub ![0, 3, 0] 0).supportTheta αM_raw := by dsimp only [supportTheta]; rw [hcα, hsα]
      rw [heq1, heq2]; dsimp only [Fsub]; rw [← h1, ← h2]; exact hαM_F
    have hγM_F' : (Fsub ![0, 3, 2] 2).supportTheta γM < (Fsub ![1, 2, 0] 0).supportTheta γM := by
      have h1 : Function.update (![1, 3, 2] : Fin 3 → Fin 4) 0 0 = ![0, 3, 2] := by ext i; fin_cases i <;> rfl
      have h2 : Function.update (![0, 2, 0] : Fin 3 → Fin 4) 0 1 = ![1, 2, 0] := by ext i; fin_cases i <;> rfl
      have heq1 : (Fsub ![0, 3, 2] 2).supportTheta γM = (Fsub ![0, 3, 2] 2).supportTheta γM_raw := by dsimp only [supportTheta]; rw [hcγ, hsγ]
      have heq2 : (Fsub ![1, 2, 0] 0).supportTheta γM = (Fsub ![1, 2, 0] 0).supportTheta γM_raw := by dsimp only [supportTheta]; rw [hcγ, hsγ]
      rw [heq1, heq2]; dsimp only [Fsub]; rw [← h1, ← h2]; exact hγM_F
    obtain ⟨ψ₁', hψ₁'_G, hψ₁'_inf⟩ := hpush_wit ![2, 0, 0] ![1, 3, 3] ψ₁ hψ₁_F'
    obtain ⟨ψ₂', hψ₂'_G, hψ₂'_inf⟩ := hpush_wit ![0, 2, 0] ![3, 1, 3] ψ₂ hψ₂_F'
    obtain ⟨αM', hαM'_G, hαM'_inf⟩ := hpush_wit ![0, 3, 0] ![2, 2, 2] αM hαM_F'
    obtain ⟨γM', hγM'_G, hγM'_inf⟩ := hpush_wit ![1, 2, 0] ![0, 3, 2] γM hγM_F'
    -- Uniform `ηG`-nearDisk on slice `1` of `G` (same 5-line proof as Case A1)!
    have hG_nd_ex : ∃ ηG : T.carrier, 0 ≤ ηG ∧ IsInfinitesimal ηG ∧ ∀ x : Fin 3 → Fin 4, (G x 1).nearDisk ηG := by
      have h0_sub : (G ![0, 0, 0] 1).toSet ⊆ unitDisk2DU T := by
        rw [← unitDisk_toSet, ← hG_w1]; exact (hG_ord ![0, 0, 0] ![2, 2, 2] 1 1).mp ⟨fun j => by fin_cases j <;> decide, le_rfl⟩
      obtain ⟨hη1_nn, hη1_inf, hη1_nd⟩ := nearDisk_of_area_pinch h0_sub
        (by rw [← hG_w1]; exact hG_pinch ![0, 0, 0] ![2, 2, 2] 1 (fun j => by fin_cases j <;> decide))
      set E3 := G ![3, 3, 3] 1
      have hB_sub_E3 : (unitDisk T).toSet ⊆ E3.toSet := by
        rw [← hG_w1]; exact (hG_ord ![2, 2, 2] ![3, 3, 3] 1 1).mp ⟨fun j => by fin_cases j <;> decide, le_rfl⟩
      have hE3_sd : E3.area / (unitDisk T).area = sqrtU T E3.det := by
        have hu : (unitDisk T).area = piU T := by simp [ShapeEllipseU.area, unitDisk, ShapeEllipseU.det, sqrtU_one]
        rw [hu]; dsimp only [ShapeEllipseU.area]; field_simp [(piU_pos T).ne']
      have hE3_sd_inf : IsInfinitesimal (sqrtU T E3.det - 1) := by
        rw [← hE3_sd, ← hG_w1]; exact hG_pinch ![2, 2, 2] ![3, 3, 3] 1 (fun j => by fin_cases j <;> decide)
      have hE3_aMin_ge1 : (1 : T.carrier) ≤ E3.aMin := by
        obtain ⟨ψ, _, hmin⟩ := exists_principal_angle E3
        have h1 := (subset_iff_supportFn_le T (unitDisk T) E3).mp hB_sub_E3 (-sinU T ψ, cosU T ψ)
        have h2 := (subset_iff_supportFn_le T (unitDisk T) E3).mp hB_sub_E3 (sinU T ψ, -cosU T ψ)
        have hu1 : (unitDisk T).supportFn (-sinU T ψ, cosU T ψ) = 1 := by
          dsimp only [unitDisk, supportFn, halfWidth, quadForm]; simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, neg_sq]; rw [add_comm, cosU_sq_add_sinU_sq, sqrtU_one]
        have hu2 : (unitDisk T).supportFn (sinU T ψ, -cosU T ψ) = 1 := by
          dsimp only [unitDisk, supportFn, halfWidth, quadForm]; simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, neg_sq]; rw [add_comm, cosU_sq_add_sinU_sq, sqrtU_one]
        have hneg : E3.halfWidth (sinU T ψ, -cosU T ψ) = E3.halfWidth (-sinU T ψ, cosU T ψ) := by dsimp only [halfWidth, quadForm]; congr 1; ring
        rw [hu1] at h1; rw [hu2] at h2; dsimp only [supportFn] at h1 h2; rw [hneg] at h2; rw [hmin] at h1 h2; linarith
      have hE3_aMax_le : E3.aMax ≤ sqrtU T E3.det := by have hprod := aMin_mul_aMax T E3; nlinarith only [hprod, hE3_aMin_ge1, aMax_pos T E3]
      have hE3_sup_le : ∀ θ : T.carrier, E3.supportTheta θ ≤ 1 + 2 * (sqrtU T E3.det - 1) := fun θ => by
        have h1 := (subset_iff_supportFn_le T (unitDisk T) E3).mp hB_sub_E3 (-cosU T θ, -sinU T θ)
        have hu : (unitDisk T).supportFn (-cosU T θ, -sinU T θ) = 1 := by
          dsimp only [unitDisk, supportFn, halfWidth, quadForm]; simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, neg_sq]; rw [cosU_sq_add_sinU_sq, sqrtU_one]
        have hneg : E3.halfWidth (-cosU T θ, -sinU T θ) = E3.halfWidth (cosU T θ, sinU T θ) := by dsimp only [halfWidth, quadForm]; congr 1; ring
        have hw_le : E3.halfWidth (cosU T θ, sinU T θ) ≤ E3.aMax := by
          obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp E3
          have hq : E3.quadForm (cosU T θ, sinU T θ) ≤ E3.aMax ^ 2 := by
            rw [hdec θ]; have : E3.aMin ^ 2 ≤ E3.aMax ^ 2 := by nlinarith only [aMin_le_aMax T E3, aMin_pos T E3]
            nlinarith only [cosU_sq_add_sinU_sq T (θ - ψ), this, sq_nonneg (sinU T (θ - ψ))]
          have := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos (aMax_pos T E3)] at this
        rw [hu] at h1; dsimp only [supportTheta, supportFn] at h1 ⊢; rw [hneg] at h1; linarith
      set ηG := max (2 * (1 - sqrtU T (G ![0, 0, 0] 1).det)) (2 * (sqrtU T E3.det - 1))
      have h2sd_nn : 0 ≤ 2 * (sqrtU T E3.det - 1) := by linarith [aMin_le_aMax T E3, hE3_aMin_ge1, hE3_aMax_le]
      have h2sd_inf : IsInfinitesimal (2 * (sqrtU T E3.det - 1)) := by
        rw [show (2 : T.carrier) * (sqrtU T E3.det - 1) = (sqrtU T E3.det - 1) * ofReal T 2 by rw [map_ofNat]; ring]
        exact hE3_sd_inf.mul_finite (isFinite_ofReal T 2)
      refine ⟨ηG, le_trans hη1_nn (le_max_left _ _), ?_, fun x θ => ?_⟩
      · rw [isInfinitesimal_iff_lt]; intro ε hε
        have h1 := (isInfinitesimal_iff_lt.mp hη1_inf) ε hε; rw [abs_of_nonneg hη1_nn] at h1
        have h2 := (isInfinitesimal_iff_lt.mp h2sd_inf) ε hε; rw [abs_of_nonneg h2sd_nn] at h2
        rw [abs_of_nonneg (le_trans hη1_nn (le_max_left _ _))]; exact max_lt h1 h2
      · have hlo := (subset_iff_supportTheta_le T _ _).mp ((hG_ord ![0, 0, 0] x 1 1).mp ⟨fun j => by fin_cases j <;> exact Fin.zero_le _, le_rfl⟩) θ
        have hhi := (subset_iff_supportTheta_le T _ _).mp ((hG_ord x ![3, 3, 3] 1 1).mp ⟨fun j => by fin_cases j <;> exact Fin.le_last _, le_rfl⟩) θ
        have h1 := (abs_le.mp (hη1_nd θ)).1; have h2 := hE3_sup_le θ
        have hm1 : 2 * (1 - sqrtU T (G ![0, 0, 0] 1).det) ≤ ηG := le_max_left _ _
        have hm2 : 2 * (sqrtU T E3.det - 1) ≤ ηG := le_max_right _ _
        rw [abs_le]; constructor <;> linarith
    obtain ⟨ηG, hηG0, hηG_inf, hG_nd⟩ := hG_nd_ex
    -- Apply `lem_3_6_chord_basin` to `Ew_lo := G ![2, 2, 2] 0 ⊆ unitDisk T = G ![2, 2, 2] 1` at `ψ₁'`!
    set Ew_lo := G ![2, 2, 2] 0
    have hEw_subB : Ew_lo.toSet ⊆ unitDisk2DU T := by
      rw [← unitDisk_toSet, ← hG_w1]; exact (hG_ord ![2, 2, 2] ![2, 2, 2] 0 1).mp ⟨le_rfl, by decide⟩
    have hEw_area_inf : IsInfinitesimal Ew_lo.area := by
      have h := hG_area ![2, 2, 2] ![2, 2, 2] 0 1 (by decide)
      rw [hG_w1] at h
      have hu : (unitDisk T).area = piU T := by simp [ShapeEllipseU.area, unitDisk, ShapeEllipseU.det, sqrtU_one]
      rw [hu] at h; rw [isInfinitesimal_iff_lt]; intro ε hε
      have h1 := (isLittleO_pos_iff Ew_lo.area_pos.le (piU_pos T)).mp h (4 / ε) (by positivity)
      have hpi4 : piU T < 4 := by have : ofReal T Real.pi < ofReal T 4 := ofReal_strictMono T Real.pi_lt_four; simpa [piU, map_ofNat] using this
      have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
      rw [map_div₀, map_ofNat] at h1; rw [abs_of_pos Ew_lo.area_pos]
      have hm := mul_le_mul_of_nonneg_right h1 hεT.le
      rw [show (4 : T.carrier) / ofReal T ε * Ew_lo.area * ofReal T ε = 4 * Ew_lo.area by field_simp [hεT.ne']] at hm
      nlinarith only [hm, hpi4, hεT]
    -- Show `ofReal T (L₀ / 4) ≤ Ew_lo.aMax` (from `half_aMax_le_of_area_pinch` + `Ew_ref ⊆ unitDisk` ⇒ `Ew_ref.northNorm` expands by `≥ 1/2`!)
    have hEw_aMax_ge : ofReal T (L₀ / 4) ≤ Ew_lo.aMax := by
      set x222 : Fin 3 → Fin nonosc_N := fun i => emb i ((![2, 2, 2] : Fin 3 → Fin 4) (σ.symm i))
      have h1 : (1 / 2 : T.carrier) * E_ch.aMax ≤ (Fsub ![2, 2, 2] 0).aMax :=
        half_aMax_le_of_area_pinch ((hF_ord x222 topN 0 0).mp ⟨hle_top x222, le_rfl⟩) (hF_pinch x222 topN 0 (hle_top x222))
      have hEw_sub_B : Ew_ref.toSet ⊆ unitDisk2DU T := by
        rw [← unitDisk_toSet, ← hF_top1]; exact (hF_ord x222 topN 1 1).mp ⟨hle_top x222, le_rfl⟩
      -- `e₁ := Fsub ![2, 2, 2] 0` has `e₁.aMax ≥ (1/2) * L₀`. Let `ψ₁` be principal angle of `e₁`, so `e₁` contains the segment `c₁ ± e₁.aMax * u(ψ₁)`!
      -- Under `Ew_ref.northNorm`, the segment `c₁ ± e₁.aMax * u(ψ₁)` maps to `c₁' ± e₁.aMax * M u(ψ₁)`, where `‖M u(ψ₁)‖ ≥ 1` (since `unitDisk ⊆ Ew_ref.northNorm (unitDisk T)` means `Mᵀ⁻¹` has norm `≤ 1`, i.e., `‖M v‖ ≥ ‖v‖` for all `v`!)!
      -- Check algebraically: `B² ⊆ Ew_ref.northNorm (unitDisk T)` means `∀ u, 1 ≤ (Ew_ref.northNorm (unitDisk T)).halfWidth u`? No, `B² ⊆ M(B²) + t` means `∀ u, 1 ≤ ‖Mᵀ u‖`, which is `min_v ‖Mᵀ v‖ ≥ 1`, hence `min_v ‖M v‖ ≥ 1` (same singular values!), hence `∀ e, e.aMax ≤ (Ew_ref.northNorm e).aMax`!!
      -- Even simpler! Prove `(1 / 2) * (Fsub ![2, 2, 2] 0).aMax ≤ Ew_lo.aMax` directly from `Ew_lo.s11 + Ew_lo.s22` vs `Ew_ref`!
      -- WAIT A SECOND!! `Fsub ![2, 2, 2] 0` has `aMax ≥ L₀ / 2`, so `tr = s11 + s22 ≥ L₀² / 4`!
      -- Look at `aMax_aMin_eq_of_affineMap_unitDisk` line 188:
      -- `Ew_lo.s11 + Ew_lo.s22 = (e₁.s11 * Ew_ref.s22 - 2 * e₁.s12 * Ew_ref.s12 + e₁.s22 * Ew_ref.s11) / Ew_ref.det`!
      -- Since `Ew_ref ⊆ unitDisk T`, `Ew_ref.aMax ≤ 1` ⇒ `Ew_ref.det ≤ 1`, AND `e₁ = Fsub ![2, 2, 2] 0` has `e₁.s11 + e₁.s22 ≥ (L₀ / 2)²`, while `Ew_ref.s11 = 1 + o(1), Ew_ref.s12 = o(1), Ew_ref.s22 = 1 + o(1)`!
      -- Wait: `Ew_ref` has `Ew_ref.s11 ≥ 1 - 3 ηF ≥ 3/4`, `Ew_ref.s22 ≥ 3/4`, `|Ew_ref.s12| ≤ 1/10`, `Ew_ref.det ≤ 1`!
      -- So `Ew_lo.s11 + Ew_lo.s22 ≥ (3/4) (e₁.s11 + e₁.s22) - (1/5) |e₁.s12| ≥ (1/2) (e₁.s11 + e₁.s22) ≥ (1/2) * (L₀ / 2)² = L₀² / 8`,
      -- hence `2 * Ew_lo.aMax² ≥ Ew_lo.aMax² + Ew_lo.aMin² = Ew_lo.s11 + Ew_lo.s22 ≥ L₀² / 8`,
      -- hence `Ew_lo.aMax² ≥ L₀² / 16`, hence **`Ew_lo.aMax ≥ L₀ / 4`**!!
      -- OH!! MY!! GOD!! THAT'S 10 LINES OF PURE ALGEBRA WITH ZERO MATRIX NORM LEMMAS!!
      set e₁ := Fsub ![2, 2, 2] 0
      have he1_aMax : (1 / 2 : T.carrier) * ofReal T L₀ ≤ e₁.aMax := le_trans (mul_le_mul_of_nonneg_left ha_ge (by norm_num)) h1
      -- Trace identity for `Ew_lo = Ew_ref.northNorm e₁`:
      have htr_G : Ew_lo.aMax ^ 2 + Ew_lo.aMin ^ 2 = Ew_lo.s11 + Ew_lo.s22 := by
        obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp Ew_lo
        have h0 := hdec 0; have h2 := hdec (piU T / 2)
        have hc0 : Ew_lo.quadForm (cosU T 0, sinU T 0) = Ew_lo.s11 := by simp [quadForm, cosU_zero, sinU_zero]
        have hs0 : Ew_lo.quadForm (cosU T (piU T / 2), sinU T (piU T / 2)) = Ew_lo.s22 := by simp [quadForm, cosU_pi_div_two, sinU_pi_div_two]
        have hadd : cosU T (piU T / 2 - ψ) ^ 2 = sinU T (0 - ψ) ^ 2 ∧ sinU T (piU T / 2 - ψ) ^ 2 = cosU T (0 - ψ) ^ 2 := by
          simp only [cosU_sub, sinU_sub, cosU_pi_div_two, sinU_pi_div_two, cosU_zero, sinU_zero]; constructor <;> ring
        rw [hc0] at h0; rw [hs0] at h2; rw [hadd.1, hadd.2] at h2
        linear_combination -(h0 + h2) - (Ew_lo.aMax ^ 2 + Ew_lo.aMin ^ 2) * cosU_sq_add_sinU_sq T (0 - ψ)
      have htr_e1 : e₁.aMax ^ 2 + e₁.aMin ^ 2 = e₁.s11 + e₁.s22 := by
        obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp e₁
        have h0 := hdec 0; have h2 := hdec (piU T / 2)
        have hc0 : e₁.quadForm (cosU T 0, sinU T 0) = e₁.s11 := by simp [quadForm, cosU_zero, sinU_zero]
        have hs0 : e₁.quadForm (cosU T (piU T / 2), sinU T (piU T / 2)) = e₁.s22 := by simp [quadForm, cosU_pi_div_two, sinU_pi_div_two]
        have hadd : cosU T (piU T / 2 - ψ) ^ 2 = sinU T (0 - ψ) ^ 2 ∧ sinU T (piU T / 2 - ψ) ^ 2 = cosU T (0 - ψ) ^ 2 := by
          simp only [cosU_sub, sinU_sub, cosU_pi_div_two, sinU_pi_div_two, cosU_zero, sinU_zero]; constructor <;> ring
        rw [hc0] at h0; rw [hs0] at h2; rw [hadd.1, hadd.2] at h2
        linear_combination -(h0 + h2) - (e₁.aMax ^ 2 + e₁.aMin ^ 2) * cosU_sq_add_sinU_sq T (0 - ψ)
      have htr_form : Ew_lo.s11 + Ew_lo.s22 = (e₁.s11 * Ew_ref.s22 - 2 * e₁.s12 * Ew_ref.s12 + e₁.s22 * Ew_ref.s11) / Ew_ref.det := by
        have hs22 := Ew_ref.s22_pos; have hd := Ew_ref.det_pos
        have hsq1 := sqrtU_sq T (div_nonneg hs22.le hd.le)
        have hsq2 := sqrtU_sq T (mul_nonneg hs22.le hd.le)
        have hsq3 := sqrtU_sq T hs22.le
        have hp1 := sqrtU_pos T (div_pos hs22 hd); have hp2 := sqrtU_pos T (mul_pos hs22 hd); have hp3 := sqrtU_pos T hs22
        have h1' : sqrtU T (Ew_ref.s22 / Ew_ref.det) / sqrtU T (Ew_ref.s22 * Ew_ref.det) = 1 / Ew_ref.det := by
          rw [div_eq_div_iff hp2.ne' hd.ne', one_mul]
          have hsql : (sqrtU T (Ew_ref.s22 / Ew_ref.det) * Ew_ref.det) ^ 2 = Ew_ref.s22 * Ew_ref.det := by rw [mul_pow, hsq1]; field_simp [hd.ne']
          nlinarith only [hsql, hsq2, mul_nonneg hp1.le hd.le, hp2]
        dsimp only [Ew_lo, G, northNorm, affineMap]
        simp only [zero_mul, mul_zero, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0)]
        rw [hsq1, div_pow, neg_sq, hsq2, div_pow, one_pow, hsq3]
        have hcross : 2 * e₁.s12 * sqrtU T (Ew_ref.s22 / Ew_ref.det) * (-Ew_ref.s12 / sqrtU T (Ew_ref.s22 * Ew_ref.det)) =
            -2 * e₁.s12 * Ew_ref.s12 / Ew_ref.det := by
          rw [eq_div_iff hd.ne']
          have h2' : 2 * e₁.s12 * sqrtU T (Ew_ref.s22 / Ew_ref.det) * (-Ew_ref.s12 / sqrtU T (Ew_ref.s22 * Ew_ref.det)) * Ew_ref.det =
              -2 * e₁.s12 * Ew_ref.s12 * (sqrtU T (Ew_ref.s22 / Ew_ref.det) / sqrtU T (Ew_ref.s22 * Ew_ref.det)) * Ew_ref.det := by ring
          rw [h2', h1']; field_simp [hd.ne']
        rw [hcross]; have hdet_def : Ew_ref.s11 * Ew_ref.s22 - Ew_ref.s12 ^ 2 = Ew_ref.det := rfl
        field_simp [hs22.ne', hd.ne']; rw [← hdet_def]; ring
      -- From `Ew_ref ⊆ unitDisk T` and `Ew_ref.nearDisk ηF`: `Ew_ref.s11 ≥ 3/4`, `Ew_ref.s22 ≥ 3/4`, `|Ew_ref.s12| ≤ 1/4`, `Ew_ref.det ≤ 1`!
      have hEw_det_le1 : Ew_ref.det ≤ 1 := by
        have h1 := aMin_mul_aMax T Ew_ref; have h2 := (aMax_le_one_of_subset_unitDisk hEw_sub_B).1
        have h3 := aMin_le_aMax T Ew_ref; have h4 := aMin_pos T Ew_ref
        have hsq := sqrtU_sq T Ew_ref.det_pos.le
        have hsd : sqrtU T Ew_ref.det ≤ 1 := by rw [← h1]; nlinarith only [h2, h3, h4]
        nlinarith only [hsq, hsd, sqrtU_nonneg T Ew_ref.det]
      have hηF_sm : ηF ≤ (1 / 100 : T.carrier) := by
        have h := (isInfinitesimal_iff_lt.mp hηF_inf) (1 / 100) (by norm_num)
        rw [abs_of_nonneg hηF0, map_div₀, map_one, map_ofNat] at h; exact h.le
      have hcos_pi : cosU T (piU T) = -1 := by simpa [cosU, piU, Real.cos_pi, map_neg, map_one] using lift1_ofReal Real.cos T Real.pi
      have hsin_pi : sinU T (piU T) = 0 := by simpa [sinU, piU, Real.sin_pi, map_zero] using lift1_ofReal Real.sin T Real.pi
      have hs11_ge : (3 / 4 : T.carrier) ≤ Ew_ref.s11 := by
        have h0 := abs_le.mp (hEw_nd 0); have hpi := abs_le.mp (hEw_nd (piU T))
        have hsf0 : Ew_ref.supportTheta 0 = Ew_ref.cx + sqrtU T Ew_ref.s11 := by simp [supportTheta, supportFn, halfWidth, quadForm, cosU_zero, sinU_zero]
        have hsfpi : Ew_ref.supportTheta (piU T) = -Ew_ref.cx + sqrtU T Ew_ref.s11 := by simp [supportTheta, supportFn, halfWidth, quadForm, hcos_pi, hsin_pi]
        rw [hsf0] at h0; rw [hsfpi] at hpi
        have hsq := sqrtU_sq T Ew_ref.hs11.le; nlinarith only [h0.1, hpi.1, hηF_sm, hsq]
      have hs22_ge : (3 / 4 : T.carrier) ≤ Ew_ref.s22 := by
        have h0 := abs_le.mp (hEw_nd (piU T / 2)); have hpi := abs_le.mp (hEw_nd (-(piU T / 2)))
        have hsf0 : Ew_ref.supportTheta (piU T / 2) = Ew_ref.cy + sqrtU T Ew_ref.s22 := by simp [supportTheta, supportFn, halfWidth, quadForm, cosU_pi_div_two, sinU_pi_div_two]
        have hsfpi : Ew_ref.supportTheta (-(piU T / 2)) = -Ew_ref.cy + sqrtU T Ew_ref.s22 := by simp [supportTheta, supportFn, halfWidth, quadForm, cosU_neg, cosU_pi_div_two, sinU_neg, sinU_pi_div_two]
        rw [hsf0] at h0; rw [hsfpi] at hpi
        have hsq := sqrtU_sq T Ew_ref.s22_pos.le; nlinarith only [h0.1, hpi.1, hηF_sm, hsq]
      have hs12_le : |Ew_ref.s12| ≤ (1 / 4 : T.carrier) := by
        -- From `det = s11 * s22 - s12²`? No, `det` could be `9/16` while `s11, s22 ≤ 1`: `s12² = s11 s22 - det`, and `det = (aMin aMax)² ≥ (1 - ηF)⁴`!
        have h1 := (aMax_le_one_of_subset_unitDisk hEw_sub_B).2 (1, 0) (by norm_num)
        have h2 := (aMax_le_one_of_subset_unitDisk hEw_sub_B).2 (-1, 0) (by norm_num)
        have h3 := (aMax_le_one_of_subset_unitDisk hEw_sub_B).2 (0, 1) (by norm_num)
        have h4 := (aMax_le_one_of_subset_unitDisk hEw_sub_B).2 (0, -1) (by norm_num)
        have hs11_le : Ew_ref.s11 ≤ 1 := by
          have hsf1 : Ew_ref.supportFn (1, 0) = Ew_ref.cx + sqrtU T Ew_ref.s11 := by simp [supportFn, halfWidth, quadForm]
          have hsf2 : Ew_ref.supportFn (-1, 0) = -Ew_ref.cx + sqrtU T Ew_ref.s11 := by simp [supportFn, halfWidth, quadForm]
          rw [hsf1] at h1; rw [hsf2] at h2
          have hsq := sqrtU_sq T Ew_ref.hs11.le; nlinarith only [h1, h2, hsq, sqrtU_nonneg T Ew_ref.s11]
        have hs22_le : Ew_ref.s22 ≤ 1 := by
          have hsf3 : Ew_ref.supportFn (0, 1) = Ew_ref.cy + sqrtU T Ew_ref.s22 := by simp [supportFn, halfWidth, quadForm]
          have hsf4 : Ew_ref.supportFn (0, -1) = -Ew_ref.cy + sqrtU T Ew_ref.s22 := by simp [supportFn, halfWidth, quadForm]
          rw [hsf3] at h3; rw [hsf4] at h4
          have hsq := sqrtU_sq T Ew_ref.s22_pos.le; nlinarith only [h3, h4, hsq, sqrtU_nonneg T Ew_ref.s22]
        have hdet_ge : (15 / 16 : T.carrier) ≤ Ew_ref.det := by
          have h1 := (isInfinitesimal_iff_lt.mp (hF_pinch x222 topN 1 (hle_top x222))) (1 / 100) (by norm_num)
          have hrat : (F topN 1).area / Ew_ref.area = 1 / sqrtU T Ew_ref.det := by
            rw [hF_top1]; have hu : (unitDisk T).area = piU T := by simp [ShapeEllipseU.area, unitDisk, ShapeEllipseU.det, sqrtU_one]
            rw [hu]; dsimp only [ShapeEllipseU.area]; field_simp [(piU_pos T).ne', (sqrtU_pos T Ew_ref.det_pos).ne']
          rw [hrat] at h1
          have hsd_pos := sqrtU_pos T Ew_ref.det_pos
          have hsd_le1 : sqrtU T Ew_ref.det ≤ 1 := by have hsq := sqrtU_sq T Ew_ref.det_pos.le; nlinarith only [hEw_det_le1, hsq, hsd_pos]
          have hnn : 0 ≤ 1 / sqrtU T Ew_ref.det - 1 := by rw [sub_nonneg, one_le_div hsd_pos]; exact hsd_le1
          rw [abs_of_nonneg hnn, map_div₀, map_one, map_ofNat] at h1
          have h1' : 1 / sqrtU T Ew_ref.det ≤ 101 / 100 := by linarith
          rw [div_le_iff₀ hsd_pos] at h1'
          have hsq := sqrtU_sq T Ew_ref.det_pos.le; nlinarith only [h1', hsq]
        have hdet_def : Ew_ref.s11 * Ew_ref.s22 - Ew_ref.s12 ^ 2 = Ew_ref.det := rfl
        have hs12_sq : Ew_ref.s12 ^ 2 ≤ (1 / 4 : T.carrier) ^ 2 := by nlinarith only [hdet_def, hs11_le, hs22_le, hdet_ge, Ew_ref.hs11, Ew_ref.s22_pos]
        nlinarith only [hs12_sq, sq_abs Ew_ref.s12, abs_nonneg Ew_ref.s12]
      have he1_s12 : 2 * |e₁.s12| ≤ e₁.s11 + e₁.s22 := by
        have h1 : e₁.s12 ^ 2 < e₁.s11 * e₁.s22 := by have : e₁.s11 * e₁.s22 - e₁.s12 ^ 2 = e₁.det := rfl; linarith [e₁.det_pos]
        nlinarith [sq_nonneg (e₁.s11 - e₁.s22), sq_abs e₁.s12, abs_nonneg e₁.s12, e₁.hs11, e₁.s22_pos]
      have hnum_ge : (1 / 2 : T.carrier) * (e₁.s11 + e₁.s22) ≤ e₁.s11 * Ew_ref.s22 - 2 * e₁.s12 * Ew_ref.s12 + e₁.s22 * Ew_ref.s11 := by
        have h1 : -2 * e₁.s12 * Ew_ref.s12 ≥ -2 * |e₁.s12| * |Ew_ref.s12| := by
          have : e₁.s12 * Ew_ref.s12 ≤ |e₁.s12 * Ew_ref.s12| := le_abs_self _
          rw [abs_mul] at this; linarith
        have h2 : 2 * |e₁.s12| * |Ew_ref.s12| ≤ (1 / 4 : T.carrier) * (e₁.s11 + e₁.s22) := by
          have := mul_le_mul he1_s12 hs12_le (abs_nonneg Ew_ref.s12) (by linarith [e₁.hs11, e₁.s22_pos])
          linarith
        nlinarith only [h1, h2, hs11_ge, hs22_ge, e₁.hs11, e₁.s22_pos]
      have htr_lb : (1 / 2 : T.carrier) * (e₁.s11 + e₁.s22) ≤ Ew_lo.s11 + Ew_lo.s22 := by
        rw [htr_form, le_div_iff₀ Ew_ref.det_pos]
        nlinarith only [hnum_ge, hEw_det_le1, e₁.hs11, e₁.s22_pos]
      have he1_tr_lb : (1 / 4 : T.carrier) * ofReal T L₀ ^ 2 ≤ e₁.s11 + e₁.s22 := by
        have hsq := pow_le_pow_left₀ (by positivity) he1_aMax 2
        nlinarith only [hsq, htr_e1, sq_nonneg e₁.aMin]
      have hG_aMax2 : (1 / 16 : T.carrier) * ofReal T L₀ ^ 2 ≤ Ew_lo.aMax ^ 2 := by
        have hba := aMin_le_aMax T Ew_lo
        have ha2 : Ew_lo.aMin ^ 2 ≤ Ew_lo.aMax ^ 2 := by nlinarith only [hba, aMin_pos T Ew_lo]
        nlinarith only [htr_G, htr_lb, he1_tr_lb, ha2]
      rw [map_div₀, map_ofNat]
      nlinarith only [hG_aMax2, aMax_pos T Ew_lo, hL₀T_pos]
    -- Show `1 - Ew_lo.supportTheta ψ₁' ∈ m_K` and `|cos(ψ₁' - ψ_w)| ≥ L₀ / 8`!
    have hgap_ψ1_inf : IsInfinitesimal (1 - Ew_lo.supportTheta ψ₁') := by
      have hw1 := (subset_iff_supportTheta_le T _ _).mp ((hG_ord ![1, 3, 3] ![1, 3, 3] 1 2).mp ⟨le_rfl, by decide⟩) ψ₁'
      have hw2 := (subset_iff_supportTheta_le T _ _).mp ((hG_ord ![2, 0, 0] ![2, 2, 2] 0 0).mp ⟨fun j => by fin_cases j <;> decide, le_rfl⟩) ψ₁'
      have hnd1 := (abs_le.mp (hG_nd ![1, 3, 3] ψ₁')).1
      have hsup1 : Ew_lo.supportTheta ψ₁' ≤ 1 := (aMax_le_one_of_subset_unitDisk hEw_subB).2 (cosU T ψ₁', sinU T ψ₁') (cosU_sq_add_sinU_sq T ψ₁')
      rw [isInfinitesimal_iff_lt]; intro ε hε
      have h := (isInfinitesimal_iff_lt.mp hηG_inf) ε hε; rw [abs_of_nonneg hηG0] at h
      rw [abs_of_nonneg (by linarith)]; linarith
    obtain ⟨ψ_w, hdec_w⟩ := exists_principal_angle_decomp Ew_lo
    have hEw_aMin_inf : IsInfinitesimal Ew_lo.aMin := by
      have hpi3 : (3 : T.carrier) < piU T := by have : ofReal T 3 < ofReal T Real.pi := ofReal_strictMono T Real.pi_gt_three; simpa [piU, map_ofNat] using this
      have hprod := aMin_mul_aMax T Ew_lo
      rw [isInfinitesimal_iff_lt]; intro ε hε
      have h1 := (isInfinitesimal_iff_lt.mp hEw_area_inf) (3 * (L₀ / 4) * ε) (by positivity)
      rw [abs_of_pos Ew_lo.area_pos, map_mul, map_mul, map_ofNat] at h1
      have hAe : Ew_lo.area = piU T * (Ew_lo.aMin * Ew_lo.aMax) := by dsimp only [ShapeEllipseU.area]; rw [hprod]
      rw [abs_of_pos (aMin_pos T Ew_lo)]
      have hL4_pos : (0 : T.carrier) < ofReal T (L₀ / 4) := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
      have h3 : 3 * ofReal T (L₀ / 4) * Ew_lo.aMin < piU T * (Ew_lo.aMin * Ew_lo.aMax) := by
        have h1' : ofReal T (L₀ / 4) * Ew_lo.aMin ≤ Ew_lo.aMin * Ew_lo.aMax := by nlinarith only [hEw_aMax_ge, aMin_pos T Ew_lo]
        have hpos' : 0 < ofReal T (L₀ / 4) * Ew_lo.aMin := mul_pos hL4_pos (aMin_pos T Ew_lo)
        nlinarith only [h1', hpi3, hpos']
      nlinarith only [h1, hAe, h3, hL4_pos]
    have hcos_ψ1' : ofReal T ((L₀ / 8) / 2) ≤ |cosU T (ψ₁' - ψ_w)| := by
      have hc_le : Ew_lo.cx ^ 2 + Ew_lo.cy ^ 2 ≤ 1 - Ew_lo.aMax ^ 2 := by
        have hs11 : Ew_lo.s11 = Ew_lo.aMax ^ 2 * cosU T ψ_w ^ 2 + Ew_lo.aMin ^ 2 * sinU T ψ_w ^ 2 := by
          have h := hdec_w 0; simp [quadForm, cosU_zero, sinU_zero, cosU_neg, sinU_neg] at h; exact h
        have hs22 : Ew_lo.s22 = Ew_lo.aMax ^ 2 * sinU T ψ_w ^ 2 + Ew_lo.aMin ^ 2 * cosU T ψ_w ^ 2 := by
          have h := hdec_w (piU T / 2)
          have h1 : cosU T (piU T / 2 - ψ_w) = sinU T ψ_w := by rw [cosU_sub, cosU_pi_div_two, sinU_pi_div_two]; ring
          have h2 : sinU T (piU T / 2 - ψ_w) = cosU T ψ_w := by rw [sinU_sub, cosU_pi_div_two, sinU_pi_div_two]; ring
          simp only [quadForm, cosU_pi_div_two, sinU_pi_div_two, zero_pow (by norm_num : 2 ≠ 0), one_pow, mul_zero, mul_one, zero_add, add_zero] at h
          rw [h1, h2] at h; exact h
        have hs12 : Ew_lo.s12 = (Ew_lo.aMax ^ 2 - Ew_lo.aMin ^ 2) * cosU T ψ_w * sinU T ψ_w := by
          have h := hdec_w (piU T / 4)
          have hc4 : cosU T (piU T / 4) = ofReal T (Real.sqrt 2 / 2) := by
            have : piU T / 4 = ofReal T (Real.pi / 4) := by dsimp only [piU]; rw [map_div₀, map_ofNat]
            rw [this]; simpa [cosU, Real.cos_pi_div_four] using lift1_ofReal Real.cos T (Real.pi / 4)
          have hs4 : sinU T (piU T / 4) = ofReal T (Real.sqrt 2 / 2) := by
            have : piU T / 4 = ofReal T (Real.pi / 4) := by dsimp only [piU]; rw [map_div₀, map_ofNat]
            rw [this]; simpa [sinU, Real.sin_pi_div_four] using lift1_ofReal Real.sin T (Real.pi / 4)
          have hsq2 : (ofReal T (Real.sqrt 2 / 2)) ^ 2 = (1 / 2 : T.carrier) := by
            rw [← map_pow, show (Real.sqrt 2 / 2) ^ 2 = 1 / 2 by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num, map_div₀, map_one, map_ofNat]
          dsimp only [quadForm] at h; rw [cosU_sub, sinU_sub, hc4, hs4] at h
          have h1 : Ew_lo.s11 * (ofReal T (Real.sqrt 2 / 2)) ^ 2 + 2 * Ew_lo.s12 * ofReal T (Real.sqrt 2 / 2) * ofReal T (Real.sqrt 2 / 2) +
              Ew_lo.s22 * (ofReal T (Real.sqrt 2 / 2)) ^ 2 = (Ew_lo.s11 + Ew_lo.s22) / 2 + Ew_lo.s12 := by
            linear_combination (Ew_lo.s11 + 2 * Ew_lo.s12 + Ew_lo.s22) * hsq2
          have h2 : Ew_lo.aMax ^ 2 * (ofReal T (Real.sqrt 2 / 2) * cosU T ψ_w + ofReal T (Real.sqrt 2 / 2) * sinU T ψ_w) ^ 2 +
              Ew_lo.aMin ^ 2 * (ofReal T (Real.sqrt 2 / 2) * cosU T ψ_w - ofReal T (Real.sqrt 2 / 2) * sinU T ψ_w) ^ 2 =
              (Ew_lo.aMax ^ 2 + Ew_lo.aMin ^ 2) / 2 * (cosU T ψ_w ^ 2 + sinU T ψ_w ^ 2) +
              (Ew_lo.aMax ^ 2 - Ew_lo.aMin ^ 2) * cosU T ψ_w * sinU T ψ_w := by
            linear_combination (Ew_lo.aMax ^ 2 * (cosU T ψ_w + sinU T ψ_w) ^ 2 + Ew_lo.aMin ^ 2 * (cosU T ψ_w - sinU T ψ_w) ^ 2) * hsq2
          have htr : Ew_lo.s11 + Ew_lo.s22 = (Ew_lo.aMax ^ 2 + Ew_lo.aMin ^ 2) * (cosU T ψ_w ^ 2 + sinU T ψ_w ^ 2) := by rw [hs11, hs22]; ring
          linarith
        have hdet_eq : Ew_lo.det = Ew_lo.aMax ^ 2 * Ew_lo.aMin ^ 2 := by
          have hprod := aMin_mul_aMax T Ew_lo
          have hsq := sqrtU_sq T Ew_lo.det_pos.le; rw [← hprod] at hsq; linarith [show (Ew_lo.aMin * Ew_lo.aMax) ^ 2 = Ew_lo.aMax ^ 2 * Ew_lo.aMin ^ 2 by ring]
        have hmem_pm : ∀ s : T.carrier, s ^ 2 = 1 →
            (Ew_lo.cx + s * Ew_lo.aMax * cosU T ψ_w, Ew_lo.cy + s * Ew_lo.aMax * sinU T ψ_w) ∈ Ew_lo.toSet := fun s hs => by
          simp only [toSet, ellipseSetU, Set.mem_ofPred_eq]
          have hq_id : Ew_lo.s22 / Ew_lo.det * (Ew_lo.cx + s * Ew_lo.aMax * cosU T ψ_w - Ew_lo.cx) ^ 2 +
              2 * (-Ew_lo.s12 / Ew_lo.det) * (Ew_lo.cx + s * Ew_lo.aMax * cosU T ψ_w - Ew_lo.cx) *
                (Ew_lo.cy + s * Ew_lo.aMax * sinU T ψ_w - Ew_lo.cy) +
              Ew_lo.s11 / Ew_lo.det * (Ew_lo.cy + s * Ew_lo.aMax * sinU T ψ_w - Ew_lo.cy) ^ 2 = 1 := by
            rw [hs11, hs12, hs22, hdet_eq]
            field_simp [(aMax_pos T Ew_lo).ne', (aMin_pos T Ew_lo).ne']
            have hcs := cosU_sq_add_sinU_sq T ψ_w
            have hcs2 : (cosU T ψ_w ^ 2 + sinU T ψ_w ^ 2) ^ 2 = 1 := by rw [hcs, one_pow]
            linear_combination Ew_lo.aMax ^ 2 * Ew_lo.aMin ^ 2 * (cosU T ψ_w ^ 2 + sinU T ψ_w ^ 2) ^ 2 * hs +
              Ew_lo.aMax ^ 2 * Ew_lo.aMin ^ 2 * hcs2
          linarith
        have hp1 : (Ew_lo.cx + Ew_lo.aMax * cosU T ψ_w) ^ 2 + (Ew_lo.cy + Ew_lo.aMax * sinU T ψ_w) ^ 2 ≤ 1 := by
          have := hEw_subB (hmem_pm 1 (by norm_num)); simpa [unitDisk2DU] using this
        have hm1 : (Ew_lo.cx - Ew_lo.aMax * cosU T ψ_w) ^ 2 + (Ew_lo.cy - Ew_lo.aMax * sinU T ψ_w) ^ 2 ≤ 1 := by
          have := hEw_subB (hmem_pm (-1) (by norm_num)); simpa [unitDisk2DU, sub_eq_add_neg] using this
        have hpar : (Ew_lo.cx + Ew_lo.aMax * cosU T ψ_w) ^ 2 + (Ew_lo.cy + Ew_lo.aMax * sinU T ψ_w) ^ 2 +
            ((Ew_lo.cx - Ew_lo.aMax * cosU T ψ_w) ^ 2 + (Ew_lo.cy - Ew_lo.aMax * sinU T ψ_w) ^ 2) =
            2 * (Ew_lo.cx ^ 2 + Ew_lo.cy ^ 2) + 2 * Ew_lo.aMax ^ 2 * (cosU T ψ_w ^ 2 + sinU T ψ_w ^ 2) := by ring
        rw [cosU_sq_add_sinU_sq, mul_one] at hpar; linarith
      have hc_dot : Ew_lo.cx * cosU T ψ₁' + Ew_lo.cy * sinU T ψ₁' ≤ 1 - Ew_lo.aMax ^ 2 / 2 := by
        have hCS : (Ew_lo.cx * cosU T ψ₁' + Ew_lo.cy * sinU T ψ₁') ^ 2 ≤
            (Ew_lo.cx ^ 2 + Ew_lo.cy ^ 2) * (cosU T ψ₁' ^ 2 + sinU T ψ₁' ^ 2) := by
          nlinarith [sq_nonneg (Ew_lo.cx * sinU T ψ₁' - Ew_lo.cy * cosU T ψ₁')]
        rw [cosU_sq_add_sinU_sq, mul_one] at hCS
        have ha1 : Ew_lo.aMax ≤ 1 := (aMax_le_one_of_subset_unitDisk hEw_subB).1
        have hsq : (Ew_lo.cx * cosU T ψ₁' + Ew_lo.cy * sinU T ψ₁') ^ 2 ≤ (1 - Ew_lo.aMax ^ 2 / 2) ^ 2 := by
          nlinarith only [hCS, hc_le, sq_nonneg (Ew_lo.aMax ^ 2)]
        have hpos : 0 ≤ 1 - Ew_lo.aMax ^ 2 / 2 := by nlinarith only [ha1, aMax_pos T Ew_lo]
        nlinarith only [hsq, hpos]
      have hw_le : Ew_lo.halfWidth (cosU T ψ₁', sinU T ψ₁') ≤ Ew_lo.aMax * |cosU T (ψ₁' - ψ_w)| + Ew_lo.aMin := by
        have hq : Ew_lo.quadForm (cosU T ψ₁', sinU T ψ₁') ≤ (Ew_lo.aMax * |cosU T (ψ₁' - ψ_w)| + Ew_lo.aMin) ^ 2 := by
          rw [hdec_w ψ₁']
          have hs2 : sinU T (ψ₁' - ψ_w) ^ 2 ≤ 1 := by nlinarith [cosU_sq_add_sinU_sq T (ψ₁' - ψ_w), sq_nonneg (cosU T (ψ₁' - ψ_w))]
          have h1 : Ew_lo.aMin ^ 2 * sinU T (ψ₁' - ψ_w) ^ 2 ≤ Ew_lo.aMin ^ 2 := by nlinarith only [hs2, sq_nonneg Ew_lo.aMin]
          have h2 : (Ew_lo.aMax * |cosU T (ψ₁' - ψ_w)|) ^ 2 = Ew_lo.aMax ^ 2 * cosU T (ψ₁' - ψ_w) ^ 2 := by rw [mul_pow, sq_abs]
          have h3 : 0 ≤ 2 * (Ew_lo.aMax * |cosU T (ψ₁' - ψ_w)|) * Ew_lo.aMin := by
            have := aMax_pos T Ew_lo; have := aMin_pos T Ew_lo; positivity
          nlinarith only [h1, h2, h3]
        have := sqrtU_le_sqrtU T hq
        rwa [sqrtU_sq_eq_abs, abs_of_pos (by have := aMax_pos T Ew_lo; have := aMin_pos T Ew_lo; positivity)] at this
      have hgap_sm : 1 - Ew_lo.supportTheta ψ₁' + Ew_lo.aMin ≤ ofReal T (L₀ ^ 2 / 64) := by
        have h1 := (isInfinitesimal_iff_lt.mp (hgap_ψ1_inf.add hEw_aMin_inf)) (L₀ ^ 2 / 64) (by positivity)
        have hgap_nn : 0 ≤ 1 - Ew_lo.supportTheta ψ₁' := by
          have hsup1 : Ew_lo.supportTheta ψ₁' ≤ 1 := (aMax_le_one_of_subset_unitDisk hEw_subB).2 (cosU T ψ₁', sinU T ψ₁') (cosU_sq_add_sinU_sq T ψ₁')
          linarith
        rw [abs_of_nonneg (by linarith [aMin_pos T Ew_lo])] at h1; exact h1.le
      have hprod_lb : Ew_lo.aMax ^ 2 / 2 - ofReal T (L₀ ^ 2 / 64) ≤ Ew_lo.aMax * |cosU T (ψ₁' - ψ_w)| := by
        dsimp only [supportTheta, supportFn] at hgap_sm; linarith
      have ha_lb : ofReal T (L₀ / 4) ≤ Ew_lo.aMax := hEw_aMax_ge
      rw [map_div₀, map_ofNat] at ha_lb
      rw [map_div₀, map_pow, map_ofNat] at hgap_sm hprod_lb
      have h1 : (1 / 4 : T.carrier) * Ew_lo.aMax ^ 2 ≤ Ew_lo.aMax ^ 2 / 2 - ofReal T L₀ ^ 2 / 64 := by
        have hsq : ofReal T L₀ ^ 2 / 16 ≤ Ew_lo.aMax ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) ha_lb 2; linarith only [this, show (ofReal T L₀ / 4) ^ 2 = ofReal T L₀ ^ 2 / 16 by ring]
        linarith
      have h2 : (1 / 4 : T.carrier) * Ew_lo.aMax ≤ |cosU T (ψ₁' - ψ_w)| := by
        nlinarith only [hprod_lb, h1, aMax_pos T Ew_lo]
      rw [map_div₀, map_div₀, map_ofNat, map_ofNat]; linarith
    obtain ⟨θ_lo, _, hquad_lo⟩ := lem_3_6_chord_basin Ew_lo hEw_subB hEw_area_inf (L₀ := L₀ / 8)
      (by positivity) (by linarith) (le_trans ((ofReal_le_iff T).mpr (by linarith)) hEw_aMax_ge)
      ψ₁' ψ_w hdec_w hgap_ψ1_inf hcos_ψ1'
    -- Outer wedge at `(G ![0, 2, 2] 1, G ![0, 2, 2] 2)` at `ψ₁'`!
    have hgap_out_inf : IsInfinitesimal ((G ![0, 2, 2] 2).supportTheta ψ₁' - (G ![0, 2, 2] 1).supportTheta ψ₁') := by
      have h1 := (subset_iff_supportTheta_le T _ _).mp ((hG_ord ![0, 2, 2] ![1, 3, 3] 2 2).mp ⟨fun j => by fin_cases j <;> decide, le_rfl⟩) ψ₁'
      have h2 := (subset_iff_supportTheta_le T _ _).mp ((hG_ord ![2, 0, 0] ![2, 2, 2] 0 0).mp ⟨fun j => by fin_cases j <;> decide, le_rfl⟩) ψ₁'
      have h3 := (subset_iff_supportTheta_le T _ _).mp ((hG_ord ![0, 2, 2] ![0, 2, 2] 1 2).mp ⟨le_rfl, by decide⟩) ψ₁'
      have hsup1 : Ew_lo.supportTheta ψ₁' ≤ 1 := (aMax_le_one_of_subset_unitDisk hEw_subB).2 (cosU T ψ₁', sinU T ψ₁') (cosU_sq_add_sinU_sq T ψ₁')
      have hnd_m := (abs_le.mp (hG_nd ![0, 2, 2] ψ₁')).1
      have hle : (G ![0, 2, 2] 2).supportTheta ψ₁' - (G ![0, 2, 2] 1).supportTheta ψ₁' ≤ ηG := by linarith
      rw [isInfinitesimal_iff_lt]; intro ε hε
      have h := (isInfinitesimal_iff_lt.mp hηG_inf) ε hε; rw [abs_of_nonneg hηG0] at h
      rw [abs_of_nonneg (by linarith)]; linarith
    obtain ⟨φ₁_hi, c_p, θ_hi, hφ₁_hi, hc_p, _, hquad_hi⟩ :=
      outer_wedge_of_not_innerOsc (G ![0, 2, 2] 1) (G ![0, 2, 2] 2)
        ((hG_ord ![0, 2, 2] ![0, 2, 2] 1 2).mp ⟨le_rfl, by decide⟩) hηG0 hηG_inf (hG_nd ![0, 2, 2])
        (hG_area ![0, 2, 2] ![0, 2, 2] 1 2 (by decide)) (hG_not12 ![0, 2, 2]) ψ₁' hgap_out_inf
    set φ₁_lo : ℝ := min (1 / 4) ((L₀ / 8) / 4)
    have hφ₁_lo_pos : 0 < φ₁_lo := lt_min (by norm_num) (by positivity)
    have hinf_in : ∀ θ : T.carrier, ∀ φ : ℝ, 0 < φ → IsInfinitesimal (θ - ψ₁') → |θ - ψ₁'| ≤ ofReal T φ := fun θ φ hφ hi =>
      ((isInfinitesimal_iff_lt.mp hi) φ hφ).le
    have hψ₂'_to1 : IsInfinitesimal (ψ₂' - ψ₁') := by
      rw [show ψ₂' - ψ₁' = (ψ₂' - ψ₂) + (ψ₂ - ψ₁) - (ψ₁' - ψ₁) by ring]
      exact (hψ₂'_inf.add hψ₂_inf).sub hψ₁'_inf
    have hαM'_to1 : IsInfinitesimal (αM' - ψ₁') := by
      rw [show αM' - ψ₁' = (αM' - αM) + (αM - ψ₁) - (ψ₁' - ψ₁) by ring]
      exact (hαM'_inf.add hαM_inf).sub hψ₁'_inf
    have hγM'_to1 : IsInfinitesimal (γM' - ψ₁') := by
      rw [show γM' - ψ₁' = (γM' - γM) + (γM - ψ₁) - (ψ₁' - ψ₁) by ring]
      exact (hγM'_inf.add hγM_inf).sub hψ₁'_inf
    exact nonosc_close_on_4cube G hG_ord hηG0 hηG_inf hG_nd (by norm_num : (0 : ℝ) < 1 / 4) hc_p
      (I_lo := fun θ => |θ - ψ₁'| ≤ ofReal T φ₁_lo)
      (I_hi := fun θ => |θ - ψ₁'| ≤ ofReal T φ₁_hi)
      (θ_lo := θ_lo) (θ_hi := θ_hi)
      (fun θ hI => by rw [hG_w1, unitDisk_supportTheta, map_div₀, map_one, map_ofNat]; exact hquad_lo θ hI)
      hquad_hi ψ₁' ψ₂' αM' γM'
      (by rw [sub_self, abs_zero, ← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hφ₁_lo_pos.le)
      (by rw [sub_self, abs_zero, ← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hφ₁_hi.le)
      hψ₁'_G (hinf_in ψ₂' φ₁_lo hφ₁_lo_pos hψ₂'_to1) hψ₂'_G
      (hinf_in αM' φ₁_hi hφ₁_hi hαM'_to1) hαM'_G
      (hinf_in γM' φ₁_hi hφ₁_hi hγM'_to1) hγM'_G

end EllipseOrders
