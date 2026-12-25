module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.HQuadStep2

@[expose] public section

noncomputable section

/-!
# Step 3 & Master Closure of `thm:hquad` (Theorem 4.4)

Formalizes Section 4.2 Step 3 and Theorem 4.4 (`thm:hquad`) of the paper over every `T : UltraTree`:
1. `hquad_step2_refute`: full Step 2 wrapper handling `k₂ = 1` via `Equiv.swap 1 2`;
2. `hquad_rot_invariance`: pure Euclidean rotation `R_{c_*}` invariance of `IsHQuad` and `(eq:inv2)`
   (`M2Box_rot ∈ [1/2, 2] M2Box`);
3. `hquad_retained_edge_pinning`: Retained-Edge Pinning Claim `(eq:pin4)` (Shrink & Grow,
   working uniformly for Pass 1 `c_off = 0` and Pass 2 `c_off = c_*`);
4. `thm_4_4_hquad`: Master Single-Grid Quadratic-Dominance Closure (`∃ M_hq, ∀ T E, IsHQuad ... → False`).
-/

namespace EllipseOrders

open Filter UltraTree ShapeEllipseU

private lemma sinU_cosU_small_bounds_hq : (T : UltraTree) → ∀ φ : T.carrier, |φ| ≤ (1 / 5 : T.carrier) →
    (9 / 10 : T.carrier) * |φ| ≤ |sinU T φ| ∧ (9 / 10 : T.carrier) ≤ cosU T φ
  | .real, φ, hφ => by
      let x : ℝ := φ
      change |x| ≤ 1 / 5 at hφ
      change (9 / 10 : ℝ) * |x| ≤ |Real.sin x| ∧ (9 / 10 : ℝ) ≤ Real.cos x
      have hcos : (9 / 10 : ℝ) ≤ Real.cos x := by
        have h := Real.one_sub_sq_div_two_le_cos (x := x)
        have hsq : x ^ 2 ≤ 1 / 25 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
        linarith
      have hsin : (9 / 10 : ℝ) * |x| ≤ |Real.sin x| := by
        have hsub : |x - Real.sin x| ≤ |x| ^ 3 / 4 := by
          rcases le_total 0 x with h0 | h0
          · by_cases hz : x = 0
            · simp [hz]
            · have hpos : 0 < x := lt_of_le_of_ne h0 (Ne.symm hz)
              have hgt := Real.sin_gt_sub_cube hpos
              have hle_s := Real.sin_le h0
              rw [abs_of_nonneg (by linarith), abs_of_pos hpos]
              nlinarith [pow_nonneg h0 3]
          · by_cases hz : x = 0
            · simp [hz]
            · have hneg : x < 0 := lt_of_le_of_ne h0 hz
              have hpos : 0 < -x := by linarith
              have hgt := Real.sin_gt_sub_cube hpos
              have hle_s := Real.sin_le hpos.le
              rw [Real.sin_neg] at hgt hle_s
              rw [abs_of_nonpos (by linarith), abs_of_neg hneg]
              nlinarith [pow_nonneg hpos.le 3]
        have htri : |x| - |Real.sin x| ≤ |x - Real.sin x| := abs_sub_abs_le_abs_sub x (Real.sin x)
        have hcube : |x| ^ 3 / 4 ≤ (1 / 10 : ℝ) * |x| := by
          have hsq : |x| ^ 2 ≤ 1 / 25 := by nlinarith [abs_nonneg x]
          have : |x| ^ 3 = |x| ^ 2 * |x| := by ring
          nlinarith [abs_nonneg x]
        linarith
      exact ⟨hsin, hcos⟩
  | .ultra F U, φ, hφ => by
      obtain ⟨fφ, rfl⟩ := exists_mkU φ
      have hφ' : ∀ᶠ n in (U : Filter ℕ), |fφ n| ≤ (1 / 5 : (F n).carrier) := by
        simpa only [mkU_abs, mkU_one, mkU_ofNat, mkU_div, mkU_le_iff] using hφ
      have hall := hφ'.mono fun n hn => sinU_cosU_small_bounds_hq (F n) (fφ n) hn
      constructor
      · simpa only [mkU_ofNat, mkU_div, mkU_abs, mkU_mul, sinU_ultra, mkU_le_iff] using
          hall.mono fun _ h => h.1
      · simpa only [mkU_ofNat, mkU_div, cosU_ultra, mkU_le_iff] using
          hall.mono fun _ h => h.2

lemma hquad3_isLittleO_lt_mul_of_pos {T : UltraTree} {x y : T.carrier}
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

/-! ### Part 1: Full Step 2 Wrapper (Including `k₂ = 1` via Axis Swap `1 ↔ 2`) -/

/-- Permuting axes of an `IsLexFactor` function by `π : Equiv.Perm (Fin 3)` preserves `IsLexFactor`. -/
lemma IsLexFactor.permute {T : UltraTree} {M : ℕ} {g : (Fin 3 → Fin M) → T.carrier}
    {k : Fin 3} {sgn : T.carrier} {C₁ : ℝ} {isGrow : Bool}
    (hlex : IsLexFactor T M g k sgn C₁ isGrow) (π : Equiv.Perm (Fin 3)) :
    IsLexFactor T M (fun x => g (fun j => x (π j))) (π k) sgn C₁ isGrow where
  hsgn := hlex.hsgn
  hC₁ := hlex.hC₁
  hlex_top := fun x y hlt => hlex.hlex_top (fun j => x (π j)) (fun j => y (π j)) hlt
  hlex_orthant := by
    obtain ⟨σ, hσk, hσm⟩ := hlex.hlex_orthant
    refine ⟨fun j => σ (π.symm j), by simpa using hσk, fun x y hxy => ?_⟩
    exact hσm (fun j => x (π j)) (fun j => y (π j)) (fun j => by
      have hj := hxy (π j); simpa using hj)
  hstep_pos := fun x t ht => by
    have h1 := hlex.hstep_pos (fun j => x (π j)) t ht
    have hupd : ∀ s : Fin M,
        (fun j => Function.update x (π k) s (π j)) =
          Function.update (fun j => x (π j)) k s := fun s => by
      ext j; by_cases hj : j = k
      · subst hj; simp
      · have hne : π j ≠ π k := fun h => hj (π.injective h)
        simp [hj, hne]
    simpa [hupd] using h1
  hratio := fun x x' t ht1 ht2 => by
    have h1 := hlex.hratio (fun j => x (π j)) (fun j => x' (π j)) t ht1 ht2
    have hupd : ∀ (z : Fin 3 → Fin M) (s : Fin M),
        (fun j => Function.update z (π k) s (π j)) = Function.update (fun j => z (π j)) k s := fun z s => by
      ext j; by_cases hj : j = k
      · subst hj; simp
      · have hne : π j ≠ π k := fun h => hj (π.injective h)
        simp [hj, hne]
    simpa [hupd] using h1

/-- Full Step 2 refutation for any `k₂ ≠ 0 ∨ isGrow₂ ≠ isGrow₀` (handling `k₂ = 1` via `Equiv.swap 1 2`). -/
theorem hquad_step2_refute {T : UltraTree} {m_box M₂ M₃ : ℕ}
    {E₂ : (Fin 3 → Fin M₂) → Bool → ShapeEllipseU T}
    (hm_box : mCoreHQ ≤ m_box)
    (hord₂ : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E₂ x a).toSet ⊆ (E₂ y b).toSet)
    (hdisk₂ : ∀ z, (E₂ z true).toSet ⊆ unitDisk2DU T)
    (hnd₂_ex : ∃ sB : T.carrier, 0 ≤ sB ∧ IsInfinitesimal sB ∧ ∀ z, (E₂ z true).nearDisk sB)
    {k₂ : Fin 3} {C₁ : ℝ} {isGrow₀ isGrow₂ : Bool} (hC₁ : 10 ^ 8 - 1 ≤ C₁)
    (hcase : k₂ ≠ 0 ∨ isGrow₂ ≠ isGrow₀)
    (hM₃ : 4 * m_box + 40 ≤ M₃)
    (emb : Fin 3 → Fin M₃ → Fin M₂) (hemb : ∀ j, StrictMono (emb j))
    (hHQ₃ : IsHQuad T m_box M₃ (fun x a => E₂ (fun j => emb j (x j)) a))
    (hmargin_lo : ∀ j (i : Fin M₃), m_box + 2 ≤ (emb j i).1)
    (hmargin_hi : ∀ j (i : Fin M₃), (emb j i).1 + m_box + 2 < M₂)
    (hlex0_3 : IsLexFactor T M₃ (fun x => (E₂ (fun j => emb j (x j)) true).supportFn (0, 1)) 0 1 C₁ isGrow₀)
    (hdom_orig : ∀ v : Fin 3 → Fin M₃,
      let u := fun j => emb j (v j)
      let eL := eOrigLo k₂ isGrow₂ u (by change 1 ≤ (u k₂).1; dsimp only [u]; have := hmargin_lo k₂ (v k₂); omega)
      let eH := eOrigHi k₂ isGrow₂ u (by change (u k₂).1 + 1 < _; dsimp only [u]; have := hmargin_hi k₂ (v k₂); omega)
      0 < a2Edge (E₂ eL true) (E₂ eH true) ∧
      a0Edge (E₂ eL true) (E₂ eH true) * supportMaxDiff (E₂ eL true) (E₂ eH true) ≤
        (1 / 10 ^ 10 : T.carrier) * a2Edge (E₂ eL true) (E₂ eH true) ^ 2)
    (hM2_sep : ∀ (B : Fin 3 → Fin (m_box + 2) → Fin M₃) (_hB : ∀ j, StrictMono (B j))
      (v : Fin 3 → Fin M₃),
      (if isGrow₂
        then (B k₂ ⟨m_box, by have := mCoreHQ_ge_25; omega⟩).1 + 3 ≤ (v k₂).1
        else (v k₂).1 + 3 ≤ (B k₂ ⟨1, by have := mCoreHQ_ge_25; omega⟩).1) →
      let hm : 1 ≤ m_box := by have := mCoreHQ_ge_25; omega
      let E₃ : (Fin 3 → Fin M₃) → Bool → ShapeEllipseU T := fun x a => E₂ (fun j => emb j (x j)) a
      let B_int : Fin 3 → Fin m_box → Fin M₃ := fun j i => B j ⟨i.1 + 1, by omega⟩
      let u := fun j => emb j (v j)
      let eL := eOrigLo k₂ isGrow₂ u (by change 1 ≤ (u k₂).1; dsimp only [u]; have := hmargin_lo k₂ (v k₂); omega)
      let eH := eOrigHi k₂ isGrow₂ u (by change (u k₂).1 + 1 < _; dsimp only [u]; have := hmargin_hi k₂ (v k₂); omega)
      M2Box hm E₃ B_int ≤ (1 / 10 ^ 14 : T.carrier) * a2Edge (E₂ eL true) (E₂ eH true))
    (hM2_cap : ∀ (B_sup : Fin 3 → Fin (m_box + 2) → Fin M₃) (_hB : ∀ j, StrictMono (B_sup j)),
      let hm : 1 ≤ m_box := by have := mCoreHQ_ge_25; omega
      let E₃ : (Fin 3 → Fin M₃) → Bool → ShapeEllipseU T := fun x a => E₂ (fun j => emb j (x j)) a
      let B_sup_int : Fin 3 → Fin m_box → Fin M₃ := fun j i => B_sup j ⟨i.1 + 1, by omega⟩
      ∃ xs : Fin 3 → Fin M₃,
        let us := fun j => emb j (xs j)
        let eL := eOrigLo k₂ isGrow₂ us (by change 1 ≤ (us k₂).1; dsimp only [us]; have := hmargin_lo k₂ (xs k₂); omega)
        let eH := eOrigHi k₂ isGrow₂ us (by change (us k₂).1 + 1 < _; dsimp only [us]; have := hmargin_hi k₂ (xs k₂); omega)
        (fun j => emb j (B_sup_int j ⟨0, by omega⟩)) ≤ eL ∧
        eH ≤ (fun j => emb j (B_sup_int j ⟨m_box - 1, by omega⟩)) ∧
        M2Box hm E₃ B_sup_int ≤ 40 * a2Edge (E₂ eL true) (E₂ eH true))
    (c_ρ : Fin 3 → Int) (hc_ρ : ∀ j, c_ρ j = -1 ∨ c_ρ j = 0 ∨ c_ρ j = 1)
    (hK_pair : ∀ (j : Fin 3) (x y : Fin 3 → Fin M₃),
      (∀ i, i ≠ j → x i = y i) → x j < y j →
      let r := fun v : Fin 3 → Fin M₃ =>
        let u := fun i => emb i (v i)
        let eL := eOrigLo k₂ isGrow₂ u (by change 1 ≤ (u k₂).1; dsimp only [u]; have := hmargin_lo k₂ (v k₂); omega)
        let eH := eOrigHi k₂ isGrow₂ u (by change (u k₂).1 + 1 < _; dsimp only [u]; have := hmargin_hi k₂ (v k₂); omega)
        sqrtU T (a2Edge (E₂ eL true) (E₂ eH true) / supportMaxDiff (E₂ eL true) (E₂ eH true))
      (c_ρ j = 1 → (10 ^ 9 : T.carrier) * r x < r y) ∧
      (c_ρ j = -1 → (10 ^ 9 : T.carrier) * r y < r x) ∧
      (c_ρ j = 0 → r x ≤ (2 * 10 ^ 10 : T.carrier) * r y ∧ r y ≤ (2 * 10 ^ 10 : T.carrier) * r x)) :
    False := by
  have hk₂_cases : k₂ = 0 ∨ k₂ = 1 ∨ k₂ = 2 := by fin_cases k₂ <;> simp
  rcases hk₂_cases with rfl | rfl | rfl
  · have hne : isGrow₂ ≠ isGrow₀ := hcase.resolve_left (by simp)
    exact hquad_step2_refute_norm hm_box hord₂ hdisk₂ hnd₂_ex hC₁ (Or.inr ⟨rfl, hne⟩) hM₃ emb hemb hHQ₃
      hmargin_lo hmargin_hi hlex0_3 hdom_orig hM2_sep hM2_cap c_ρ hc_ρ hK_pair
  · let π : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have hπ0 : π 0 = 0 := by decide
    have hπ1 : π 1 = 2 := by decide
    have hπ2 : π 2 = 1 := by decide
    have hπ_symm : π.symm = π := Equiv.symm_swap 1 2
    have hπ_invol : ∀ j, π (π j) = j := fun j => by fin_cases j <;> decide
    let E₂' : (Fin 3 → Fin M₂) → Bool → ShapeEllipseU T := fun x a => E₂ (fun j => x (π j)) a
    let emb' : Fin 3 → Fin M₃ → Fin M₂ := fun j => emb (π j)
    have hemb' : ∀ j, StrictMono (emb' j) := fun j => hemb (π j)
    have hord₂' : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E₂' x a).toSet ⊆ (E₂' y b).toSet := fun x y a b => by
      rw [← hord₂]; constructor <;> rintro ⟨h, hab⟩
      · exact ⟨fun j => h (π j), hab⟩
      · exact ⟨fun j => by simpa [hπ_invol] using h (π j), hab⟩
    have hHQ₃' : IsHQuad T m_box M₃ (fun x a => E₂' (fun j => emb' j (x j)) a) := by
      have h1 := hHQ₃.permute π
      have heq : (fun (x : Fin 3 → Fin M₃) a => E₂' (fun j => emb' j (x j)) a) =
          fun (x : Fin 3 → Fin M₃) a => E₂ (fun j => emb j (x (π j))) a := by
        funext x a; dsimp only [E₂', emb']; congr 2; ext j; rw [hπ_invol]
      rw [heq]; exact h1
    have hlex0_3' : IsLexFactor T M₃ (fun x => (E₂' (fun j => emb' j (x j)) true).supportFn (0, 1)) 0 1 C₁ isGrow₀ := by
      have h1 := hlex0_3.permute π
      rw [hπ0] at h1
      have heq : (fun (x : Fin 3 → Fin M₃) => (E₂' (fun j => emb' j (x j)) true).supportFn (0, 1)) =
          fun (x : Fin 3 → Fin M₃) => (E₂ (fun j => emb j (x (π j))) true).supportFn (0, 1) := by
        funext x; dsimp only [E₂', emb']; congr 3; ext j; rw [hπ_invol]
      rw [heq]; exact h1
    have hsw_orig : ∀ (v : Fin 3 → Fin M₃),
        let u' := fun j => emb' j (v j)
        let u := fun j => emb j (v (π j))
        (fun j => eOrigLo 2 isGrow₂ u' (by change 1 ≤ (emb (π 2) (v 2)).1; have := hmargin_lo (π 2) (v 2); omega) (π j)) =
          eOrigLo 1 isGrow₂ u (by change 1 ≤ (emb 1 (v (π 1))).1; have := hmargin_lo 1 (v (π 1)); omega) ∧
        (fun j => eOrigHi 2 isGrow₂ u' (by change (emb (π 2) (v 2)).1 + 1 < M₂; have := hmargin_hi (π 2) (v 2); omega) (π j)) =
          eOrigHi 1 isGrow₂ u (by change (emb 1 (v (π 1))).1 + 1 < M₂; have := hmargin_hi 1 (v (π 1)); omega) := fun v => by
      constructor <;> (ext j; cases isGrow₂ <;> fin_cases j <;> simp [eOrigLo, eOrigHi, emb', hπ0, hπ1, hπ2])
    refine hquad_step2_refute_norm hm_box hord₂' (fun z => hdisk₂ _)
      (by obtain ⟨sB, h0, hi, hnd⟩ := hnd₂_ex; exact ⟨sB, h0, hi, fun z => hnd _⟩)
      (k₂ := 2) (isGrow₂ := isGrow₂) hC₁ (Or.inl rfl) hM₃ emb' hemb' hHQ₃'
      (fun j i => hmargin_lo (π j) i) (fun j i => hmargin_hi (π j) i) hlex0_3' ?_ ?_ ?_
      (fun j => c_ρ (π j)) (fun j => hc_ρ (π j)) ?_
    · intro v
      have h := hdom_orig (fun j => v (π j))
      have hs := hsw_orig v
      simpa only [E₂', hs.1, hs.2] using h
    · intro B hB v hsep
      have h1 := hM2_sep (fun j => B (π j)) (fun j => hB (π j)) (fun j => v (π j)) (by simpa [hπ1] using hsep)
      have hs := hsw_orig v
      have hM2_eq : M2Box (by have := hm_box; have := mCoreHQ_ge_25; omega)
            (fun x a => E₂' (fun j => emb' j (x j)) a) (fun j (i : Fin m_box) => B j ⟨i.1 + 1, by omega⟩) =
          M2Box (by have := hm_box; have := mCoreHQ_ge_25; omega)
            (fun x a => E₂ (fun j => emb j (x j)) a) (fun j (i : Fin m_box) => B (π j) ⟨i.1 + 1, by omega⟩) := by
        unfold M2Box boxNorthNorm
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun z _ => ?_
          have hmem := Finset.le_sup' (f := fun z' : Fin 3 → Fin m_box =>
            max 0 ((E₂ (fun j => emb j (B (π j) ⟨m_box - 1 + 1, by omega⟩)) true).northNorm
              (E₂ (fun j => emb j (B (π j) ⟨(z' j).1 + 1, by omega⟩)) true)).dualCoeff2)
            (Finset.mem_univ (fun j => z (π j)))
          refine le_trans (le_of_eq ?_) hmem
          congr 1; congr 1; congr 1 <;> (dsimp only [E₂', emb']; congr 2; ext j; simp [hπ_invol])
        · refine Finset.sup'_le _ _ fun z _ => ?_
          have hmem := Finset.le_sup' (f := fun z' : Fin 3 → Fin m_box =>
            max 0 ((E₂' (fun j => emb' j (B j ⟨m_box - 1 + 1, by omega⟩)) true).northNorm
              (E₂' (fun j => emb' j (B j ⟨(z' j).1 + 1, by omega⟩)) true)).dualCoeff2)
            (Finset.mem_univ (fun j => z (π j)))
          refine le_trans (le_of_eq ?_) hmem
          congr 1; congr 1; congr 1 <;> (dsimp only [E₂', emb']; congr 2; ext j; simp [hπ_invol])
      dsimp only at h1 ⊢
      rw [hM2_eq]; simpa only [E₂', hs.1, hs.2] using h1
    · intro B_sup hB
      obtain ⟨xs, hlo, hhi, hcap⟩ := hM2_cap (fun j => B_sup (π j)) (fun j => hB (π j))
      refine ⟨fun j => xs (π j), ?_, ?_, ?_⟩
      · intro j; have h := hlo (π j); have hs := (hsw_orig (fun i => xs (π i))).1
        have hxs : (fun i => xs (π (π i))) = xs := by ext i; rw [hπ_invol]
        have hse : eOrigLo 2 isGrow₂ (fun i => emb' i (xs (π i)))
              (by change 1 ≤ (emb (π 2) (xs (π 2))).1; have := hmargin_lo (π 2) (xs (π 2)); omega) j =
            eOrigLo 1 isGrow₂ (fun i => emb i (xs i))
              (by change 1 ≤ (emb 1 (xs 1)).1; have := hmargin_lo 1 (xs 1); omega) (π j) := by
          have := congrFun hs (π j); simpa [hπ_invol, hxs] using this
        simpa [emb', hse, hπ_invol] using h
      · intro j; have h := hhi (π j); have hs := (hsw_orig (fun i => xs (π i))).2
        have hxs : (fun i => xs (π (π i))) = xs := by ext i; rw [hπ_invol]
        have hse : eOrigHi 2 isGrow₂ (fun i => emb' i (xs (π i)))
              (by change (emb (π 2) (xs (π 2))).1 + 1 < M₂; have := hmargin_hi (π 2) (xs (π 2)); omega) j =
            eOrigHi 1 isGrow₂ (fun i => emb i (xs i))
              (by change (emb 1 (xs 1)).1 + 1 < M₂; have := hmargin_hi 1 (xs 1); omega) (π j) := by
          have := congrFun hs (π j); simpa [hπ_invol, hxs] using this
        simpa [emb', hse, hπ_invol] using h
      · have hs := hsw_orig (fun i => xs (π i))
        have hxs : (fun i => xs (π (π i))) = xs := by ext i; rw [hπ_invol]
        have hM2_eq : M2Box (by have := hm_box; have := mCoreHQ_ge_25; omega)
              (fun x a => E₂' (fun j => emb' j (x j)) a) (fun j (i : Fin m_box) => B_sup j ⟨i.1 + 1, by omega⟩) =
            M2Box (by have := hm_box; have := mCoreHQ_ge_25; omega)
              (fun x a => E₂ (fun j => emb j (x j)) a) (fun j (i : Fin m_box) => B_sup (π j) ⟨i.1 + 1, by omega⟩) := by
          unfold M2Box boxNorthNorm
          apply le_antisymm
          · refine Finset.sup'_le _ _ fun z _ => ?_
            have hmem := Finset.le_sup' (f := fun z' : Fin 3 → Fin m_box =>
              max 0 ((E₂ (fun j => emb j (B_sup (π j) ⟨m_box - 1 + 1, by omega⟩)) true).northNorm
                (E₂ (fun j => emb j (B_sup (π j) ⟨(z' j).1 + 1, by omega⟩)) true)).dualCoeff2)
              (Finset.mem_univ (fun j => z (π j)))
            refine le_trans (le_of_eq ?_) hmem
            congr 1; congr 1; congr 1 <;> (dsimp only [E₂', emb']; congr 2; ext j; simp [hπ_invol])
          · refine Finset.sup'_le _ _ fun z _ => ?_
            have hmem := Finset.le_sup' (f := fun z' : Fin 3 → Fin m_box =>
              max 0 ((E₂' (fun j => emb' j (B_sup j ⟨m_box - 1 + 1, by omega⟩)) true).northNorm
                (E₂' (fun j => emb' j (B_sup j ⟨(z' j).1 + 1, by omega⟩)) true)).dualCoeff2)
              (Finset.mem_univ (fun j => z (π j)))
            refine le_trans (le_of_eq ?_) hmem
            congr 1; congr 1; congr 1 <;> (dsimp only [E₂', emb']; congr 2; ext j; simp [hπ_invol])
        have hs1 : (fun j => eOrigLo 2 isGrow₂ (fun i => emb' i (xs (π i)))
              (by change 1 ≤ (emb (π 2) (xs (π 2))).1; have := hmargin_lo (π 2) (xs (π 2)); omega) (π j)) =
            eOrigLo 1 isGrow₂ (fun i => emb i (xs i))
              (by change 1 ≤ (emb 1 (xs 1)).1; have := hmargin_lo 1 (xs 1); omega) := by
          ext j; cases isGrow₂ <;> fin_cases j <;> simp [eOrigLo, emb', hπ0, hπ1, hπ2]
        have hs2 : (fun j => eOrigHi 2 isGrow₂ (fun i => emb' i (xs (π i)))
              (by change (emb (π 2) (xs (π 2))).1 + 1 < M₂; have := hmargin_hi (π 2) (xs (π 2)); omega) (π j)) =
            eOrigHi 1 isGrow₂ (fun i => emb i (xs i))
              (by change (emb 1 (xs 1)).1 + 1 < M₂; have := hmargin_hi 1 (xs 1); omega) := by
          ext j; cases isGrow₂ <;> fin_cases j <;> simp [eOrigHi, emb', hπ0, hπ1, hπ2]
        rw [hM2_eq]; dsimp only [E₂']; rw [hs1, hs2]; exact hcap
    · intro j x y hxy hlt
      have hp := hK_pair (π j) (fun i => x (π i)) (fun i => y (π i))
        (fun i hi => hxy (π i) (fun h => hi (by simpa [hπ_invol] using congrArg π h)))
        (by simpa [hπ_invol] using hlt)
      have hsx := hsw_orig x; have hsy := hsw_orig y
      simpa only [E₂', hsx.1, hsx.2, hsy.1, hsy.2] using hp
  · exact hquad_step2_refute_norm hm_box hord₂ hdisk₂ hnd₂_ex hC₁ (Or.inl rfl) hM₃ emb hemb hHQ₃
      hmargin_lo hmargin_hi hlex0_3 hdom_orig hM2_sep hM2_cap c_ρ hc_ρ hK_pair

/-! ### Part 2: Pure Rotation `R_{c_*}` Invariance of `IsHQuad` & Box Curvature `(eq:inv2)` -/

/-- Exact global 1st-derivative bound `|f_e'(θ)| ≤ √(30 Δ_e f_e(θ))` for any near-disk pair `e₁ ⊆ e₂`,
used for south-pole Taylor transfer under pure rotation `R_{c_*}`. -/
lemma nearDisk_deriv1_le_sqrt_delta {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (sB : T.carrier)
    (hsB0 : 0 ≤ sB) (hsB : sB ≤ (1 / 100 : T.carrier))
    (h12 : e₁.toSet ⊆ e₂.toSet) (h2B : e₂.toSet ⊆ unitDisk2DU T)
    (hn1 : e₁.nearDisk sB) (hn2 : e₂.nearDisk sB) (θ : T.carrier) :
    (e₂.supportDeriv1 θ - e₁.supportDeriv1 θ) ^ 2 ≤
      30 * supportMaxDiff e₁ e₂ * (e₂.supportTheta θ - e₁.supportTheta θ) := by
  set Δ := supportMaxDiff e₁ e₂
  set f0 := e₂.supportTheta θ - e₁.supportTheta θ
  set f1 := e₂.supportDeriv1 θ - e₁.supportDeriv1 θ
  have hΔ0 : 0 ≤ Δ := supportMaxDiff_nonneg h12
  have hf0_nn : 0 ≤ f0 := by linarith [(subset_iff_supportTheta_le T e₁ e₂).mp h12 θ]
  by_cases hΔz : Δ = 0
  · have hf0_z : f0 = 0 := le_antisymm (by rw [← hΔz]; exact le_supportMaxDiff e₁ e₂ θ) hf0_nn
    have h1 : ∀ t : T.carrier, e₂.supportTheta t - e₁.supportTheta t = 0 := fun t =>
      le_antisymm (by rw [← hΔz]; exact le_supportMaxDiff e₁ e₂ t)
        (by linarith [(subset_iff_supportTheta_le T e₁ e₂).mp h12 t])
    have hd2 : ∀ α : T.carrier, |e₂.supportDeriv2 α - e₁.supportDeriv2 α| ≤ 0 := fun α => by
      have h := (nearDisk_deriv4_le_scale e₁ e₂ sB hsB0 hsB h12 h2B hn1 hn2 α).1
      dsimp only [Δ] at hΔz; rwa [hΔz, mul_zero] at h
    have ht := (taylor2_boundsU T e₁ e₂ (a := θ - 1) (b := θ + 1) (m := 0) (M := 0)
      (fun α _ _ => by have := abs_le.mp (hd2 α); exact ⟨by linarith, by linarith⟩)
      (θ₁ := θ) (θ₂ := θ + 1) (by linarith) (by linarith) (by linarith) (by linarith))
    dsimp only at ht
    rw [h1 (θ + 1), h1 θ] at ht
    have hf1_z : f1 = 0 := by linarith [ht.1, ht.2]
    rw [hf1_z, hΔz]; norm_num
  · have hΔ_pos : 0 < Δ := lt_of_le_of_ne hΔ0 (Ne.symm hΔz)
    set t := -f1 / (15 * Δ)
    have ht := (taylor2_boundsU T e₁ e₂ (a := min θ (θ + t)) (b := max θ (θ + t))
      (m := -(15 * Δ)) (M := 15 * Δ)
      (fun α _ _ => abs_le.mp (nearDisk_deriv4_le_scale e₁ e₂ sB hsB0 hsB h12 h2B hn1 hn2 α).1)
      (θ₁ := θ) (θ₂ := θ + t) (min_le_left _ _) (le_max_left _ _) (min_le_right _ _) (le_max_right _ _)).2
    dsimp only at ht
    rw [show θ + t - θ = t by ring] at ht
    have hnn : 0 ≤ e₂.supportTheta (θ + t) - e₁.supportTheta (θ + t) := by
      linarith [(subset_iff_supportTheta_le T e₁ e₂).mp h12 (θ + t)]
    have hval : f1 * t + 15 * Δ / 2 * t ^ 2 = -f1 ^ 2 / (30 * Δ) := by
      dsimp only [t]; field_simp [hΔ_pos.ne']; ring
    have hle : 0 ≤ f0 + (-f1 ^ 2 / (30 * Δ)) := by linarith only [hnn, ht, hval]
    rw [neg_div] at hle
    have hdiv : f1 ^ 2 / (30 * Δ) ≤ f0 := by linarith only [hle]
    rw [div_le_iff₀ (by positivity)] at hdiv
    linarith only [hdiv]

set_option maxHeartbeats 800000 in
/-- Pure Rotation `R_{c_*}` Invariance of `IsHQuad` and Box Curvature `(eq:inv2)`:
if `E` obeys `IsHQuad` on `S` and `cStar` is infinitesimal with `a4Box(B_int) * cStar^2 ≪ M2Box(B_int)`
for EVERY `(m_box + 2)³`-box `B` in `S`, then `E_rot x a := rotNP (E x a) cStar` ALSO obeys `IsHQuad`
on `S`, with `M2Box_rot(B_int) ∈ [1/2, 2] * M2Box(B_int)` and `|f_e''(cStar) - f_e''(0)| ≪ M2Box(B_int)`
for every edge `e` sandwiched in `B_int`! -/
theorem hquad_rot_invariance {T : UltraTree} {m_box M : ℕ}
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    (hHQ : IsHQuad T m_box M E) (cStar : T.carrier) (hc_inf : IsInfinitesimal cStar)
    (hc_tr : ∀ (B : Fin 3 → Fin (m_box + 2) → Fin M) (_hB : ∀ j, StrictMono (B j)),
      let hm : 1 ≤ m_box := by have := hHQ.hm_box; have := mCoreHQ_ge_25; omega
      let B_int : Fin 3 → Fin m_box → Fin M := fun j i => B j ⟨i.1 + 1, by omega⟩
      IsLittleO (a4Box hm E B_int * cStar ^ 2) (M2Box hm E B_int)) :
    let E_rot : (Fin 3 → Fin M) → Bool → ShapeEllipseU T := fun x a => rotNP (E x a) cStar
    let hm : 1 ≤ m_box := by have := hHQ.hm_box; have := mCoreHQ_ge_25; omega
    IsHQuad T m_box M E_rot ∧
    (∀ (B : Fin 3 → Fin (m_box + 2) → Fin M) (_hB : ∀ j, StrictMono (B j)),
      let B_int : Fin 3 → Fin m_box → Fin M := fun j i => B j ⟨i.1 + 1, by omega⟩
      (1 / 2 : T.carrier) * M2Box hm E B_int ≤ M2Box hm E_rot B_int ∧
      M2Box hm E_rot B_int ≤ 2 * M2Box hm E B_int) ∧
    (∀ (B : Fin 3 → Fin (m_box + 2) → Fin M) (_hB : ∀ j, StrictMono (B j))
      (e₁ e₂ : ShapeEllipseU T),
      let B_int : Fin 3 → Fin m_box → Fin M := fun j i => B j ⟨i.1 + 1, by omega⟩
      (E (fun j => B_int j ⟨0, by omega⟩) true).toSet ⊆ e₁.toSet →
      e₁.toSet ⊆ e₂.toSet →
      e₂.toSet ⊆ (E (fun j => B_int j ⟨m_box - 1, by omega⟩) true).toSet →
      IsLittleO |a2Edge (rotNP e₁ cStar) (rotNP e₂ cStar) - a2Edge e₁ e₂| (M2Box hm E B_int)) := by
  have hm25 : 25 ≤ m_box := le_trans mCoreHQ_ge_25 hHQ.hm_box
  have hm : 1 ≤ m_box := by omega
  set E_rot : (Fin 3 → Fin M) → Bool → ShapeEllipseU T := fun x a => rotNP (E x a) cStar
  obtain ⟨sB, hsB0, hsB_inf, hnd⟩ := hHQ.has_sliceB_nearDisk
  have hsB_small : sB ≤ (1 / 100000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num)
    rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h; exact h.le
  have hmono : ∀ u v, u ≤ v → (E u true).toSet ⊆ (E v true).toSet := fun u v huv =>
    (hHQ.order_emb u v true true).mp ⟨huv, Or.inr rfl⟩
  have hord_rot : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E_rot x a).toSet ⊆ (E_rot y b).toSet := fun x y a b => by
    dsimp only [E_rot, rotNP]; rw [rotate_subset_iff]; exact hHQ.order_emb x y a b
  have hdisk_rot : ∀ x, (E_rot x true).toSet ⊆ unitDisk2DU T := fun x => by
    dsimp only [E_rot]; rw [← rotNP_unitDisk cStar]
    exact (rotNP_subset_iff (E x true) (unitDisk T) cStar).mpr (by rw [unitDisk_toSet]; exact hHQ.sliceB_disk x)
  have hnd_rot : ∀ x, (E_rot x true).nearDisk sB := fun x => rotNP_nearDisk (hnd x) cStar
  -- First prove `(eq:inv2)` for ANY sandwiched edge `e₁ ⊆ e₂` in `B_int`!
  have hinv2 : ∀ (B : Fin 3 → Fin (m_box + 2) → Fin M) (hB : ∀ j, StrictMono (B j))
      (e₁ e₂ : ShapeEllipseU T),
      let B_int : Fin 3 → Fin m_box → Fin M := fun j i => B j ⟨i.1 + 1, by omega⟩
      (E (fun j => B_int j ⟨0, by omega⟩) true).toSet ⊆ e₁.toSet →
      e₁.toSet ⊆ e₂.toSet →
      e₂.toSet ⊆ (E (fun j => B_int j ⟨m_box - 1, by omega⟩) true).toSet →
      IsLittleO |a2Edge (rotNP e₁ cStar) (rotNP e₂ cStar) - a2Edge e₁ e₂| (M2Box hm E B_int) := by
    intro B hB e₁ e₂ B_int hlo h12 hhi
    have hB_int : ∀ j, StrictMono (B_int j) := fun j a b hab => hB j (by simp only [Fin.lt_def] at hab ⊢; omega)
    obtain ⟨hM2_pos, hdom, _⟩ := hHQ.box_cond B hB
    have htr := hc_tr B hB
    set bot_i : Fin 3 → Fin m_box := fun _ => ⟨0, by omega⟩
    set top_i : Fin 3 → Fin m_box := fun _ => ⟨m_box - 1, by omega⟩
    have hlo' : (E (fun j => B_int j (bot_i j)) true).toSet ⊆ e₁.toSet := hlo
    have hhi' : e₂.toSet ⊆ (E (fun j => B_int j (top_i j)) true).toSet := hhi
    have hnd1 : e₁.nearDisk sB := fun θ => by
      have ha := (subset_iff_supportTheta_le T _ _).mp hlo' θ
      have hb := (subset_iff_supportTheta_le T _ _).mp (Set.Subset.trans h12 hhi') θ
      have n1 := abs_le.mp (hnd (fun j => B_int j (bot_i j)) θ)
      have n2 := abs_le.mp (hnd (fun j => B_int j (top_i j)) θ)
      rw [abs_le]; constructor <;> linarith
    have hnd2 : e₂.nearDisk sB := fun θ => by
      have ha := (subset_iff_supportTheta_le T _ _).mp (Set.Subset.trans hlo' h12) θ
      have hb := (subset_iff_supportTheta_le T _ _).mp hhi' θ
      have n1 := abs_le.mp (hnd (fun j => B_int j (bot_i j)) θ)
      have n2 := abs_le.mp (hnd (fun j => B_int j (top_i j)) θ)
      rw [abs_le]; constructor <;> linarith
    have h2B : e₂.toSet ⊆ unitDisk2DU T := Set.Subset.trans hhi' (hHQ.sliceB_disk (fun j => B_int j (top_i j)))
    have hderiv := lem_4_3_deriv_bounds e₁ e₂ sB hsB0 hsB_small h12 h2B hnd1 hnd2
    set Δ := supportMaxDiff e₁ e₂
    have hΔ0 : 0 ≤ Δ := supportMaxDiff_nonneg h12
    have hbasic := box_edge_basic_bounds hm hB_int hmono hHQ.sliceB_disk hsB0 hsB_inf hnd
      hM2_pos hdom (z₁ := bot_i) (z₂ := top_i) (fun j => by simp [bot_i, top_i, Fin.le_def])
    have hΔ_le : Δ ≤ 20 * (A0Box hm E B_int + M2Box hm E B_int / 4 + a4Box hm E B_int) := by
      have hmonoΔ : Δ ≤ supportMaxDiff (E (fun j => B_int j (bot_i j)) true) (E (fun j => B_int j (top_i j)) true) := by
        obtain ⟨θ, hθ⟩ := exists_eq_supportMaxDiff e₁ e₂
        dsimp only [Δ]; rw [← hθ]
        have h1 := (subset_iff_supportTheta_le T _ _).mp hlo' θ
        have h2 := (subset_iff_supportTheta_le T _ _).mp hhi' θ
        exact le_trans (by linarith) (le_supportMaxDiff _ _ θ)
      exact le_trans hmonoΔ hbasic.2.2.2.1
    have ha0_le : a0Edge e₁ e₂ ≤ A0Box hm E B_int := by
      have h1 : a0Edge e₁ e₂ ≤ a0Edge (E (fun j => B_int j (bot_i j)) true) (E (fun j => B_int j (top_i j)) true) := by
        rw [a0Edge_eq_supportFn, a0Edge_eq_supportFn]
        have ha := (subset_iff_supportFn_le T _ _).mp hlo' (0, 1)
        have hb := (subset_iff_supportFn_le T _ _).mp hhi' (0, 1)
        linarith
      exact le_trans h1 hbasic.1
    have ha2_le : max 0 (a2Edge e₁ e₂) ≤ M2Box hm E B_int / 2 := by
      have ha2_lo_gen : ∀ (A B : ShapeEllipseU T),
          (E (fun j => B_int j (bot_i j)) true).toSet ⊆ A.toSet → A.toSet ⊆ B.toSet →
          B.toSet ⊆ (E (fun j => B_int j (top_i j)) true).toSet →
          -(M2Box hm E B_int / 8) ≤ a2Edge A B := fun A B hA hAB hB' => by
        have hnA : A.nearDisk sB := fun θ => by
          have ha := (subset_iff_supportTheta_le T _ _).mp hA θ
          have hb := (subset_iff_supportTheta_le T _ _).mp (Set.Subset.trans hAB hB') θ
          have n1 := abs_le.mp (hnd (fun j => B_int j (bot_i j)) θ)
          have n2 := abs_le.mp (hnd (fun j => B_int j (top_i j)) θ)
          rw [abs_le]; constructor <;> linarith
        have hnB : B.nearDisk sB := fun θ => by
          have ha := (subset_iff_supportTheta_le T _ _).mp (Set.Subset.trans hA hAB) θ
          have hb := (subset_iff_supportTheta_le T _ _).mp hB' θ
          have n1 := abs_le.mp (hnd (fun j => B_int j (bot_i j)) θ)
          have n2 := abs_le.mp (hnd (fun j => B_int j (top_i j)) θ)
          rw [abs_le]; constructor <;> linarith
        obtain ⟨hsub', _, _, hA0_hi', _, hA4_hi', hA2_b', _⟩ :=
          northNorm_dualCoeffs_bridge A B sB hsB0 hsB_small hAB (hB'.trans (hHQ.sliceB_disk _)) hnA hnB
        have hq_nn : ∀ w, 0 ≤ (B.northNorm A).dualCoeff0 + (B.northNorm A).dualCoeff1 * w +
            (B.northNorm A).dualCoeff2 * w ^ 2 + (B.northNorm A).dualCoeff3 * w ^ 3 +
            (B.northNorm A).dualCoeff4 * w ^ 4 := fun w => by
          rw [← dualQuartic_eq_poly_ultra]; exact (dualQuartic_part1_ultra T _ hsub' w).2.1
        have hqb := nonneg_quartic_coeff_bounds_ultra T _ _ _ _ _ hq_nn
        have ha0_AB : a0Edge A B ≤ A0Box hm E B_int := by
          have h1 : a0Edge A B ≤ a0Edge (E (fun j => B_int j (bot_i j)) true) (E (fun j => B_int j (top_i j)) true) := by
            rw [a0Edge_eq_supportFn, a0Edge_eq_supportFn]
            have := (subset_iff_supportFn_le T _ _).mp hA (0, 1); have := (subset_iff_supportFn_le T _ _).mp hB' (0, 1); linarith
          exact le_trans h1 hbasic.1
        have ha4_AB : a4Edge A B ≤ a4Box hm E B_int := by
          have h1 : a4Edge A B ≤ a4Edge (E (fun j => B_int j (bot_i j)) true) (E (fun j => B_int j (top_i j)) true) := by
            rw [a4Edge_eq_supportFn, a4Edge_eq_supportFn]
            have := (subset_iff_supportFn_le T _ _).mp hA (0, -1); have := (subset_iff_supportFn_le T _ _).mp hB' (0, -1); linarith
          exact le_trans h1 hbasic.2.1
        have ha0_nn' : 0 ≤ a0Edge A B := by rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T A B).mp hAB (0, 1)]
        have ha4_nn' : 0 ≤ a4Edge A B := by rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T A B).mp hAB (0, -1)]
        have hA0_nn := A0Box_nonneg hm hmono B_int hB_int
        have hdom_tiny := hquad3_isLittleO_lt_mul_of_pos hdom (add_nonneg hA0_nn (sqrtU_nonneg _ _)) hM2_pos (by norm_num : (0 : ℝ) < 1 / 100000)
        rw [map_div₀, map_one, map_ofNat] at hdom_tiny
        have hsq04 : sqrtU T (a0Edge A B * a4Edge A B) ≤ sqrtU T (a4Box hm E B_int * A0Box hm E B_int) := by
          rw [mul_comm (a4Box hm E B_int) (A0Box hm E B_int)]
          exact sqrtU_le_sqrtU T (mul_le_mul ha0_AB ha4_AB ha4_nn' hA0_nn)
        have hsq' : sqrtU T ((B.northNorm A).dualCoeff0 * (B.northNorm A).dualCoeff4) ≤
            3 * sqrtU T (a4Box hm E B_int * A0Box hm E B_int) := by
          have h1 : (B.northNorm A).dualCoeff0 ≤ 3 * a0Edge A B := by nlinarith only [hA0_hi', ha0_nn', hsB0, hsB_small]
          have h2 : (B.northNorm A).dualCoeff4 ≤ 3 * a4Edge A B := by nlinarith only [hA4_hi', ha4_nn', hsB0, hsB_small]
          have hm1 : (B.northNorm A).dualCoeff0 * (B.northNorm A).dualCoeff4 ≤ 9 * (a0Edge A B * a4Edge A B) := by
            have := mul_le_mul h1 h2 hqb.2.1 (by linarith); linarith
          calc sqrtU T ((B.northNorm A).dualCoeff0 * (B.northNorm A).dualCoeff4)
              ≤ sqrtU T (9 * (a0Edge A B * a4Edge A B)) := sqrtU_le_sqrtU T hm1
            _ = sqrtU T 9 * sqrtU T (a0Edge A B * a4Edge A B) := sqrtU_mul T (by norm_num)
            _ = 3 * sqrtU T (a0Edge A B * a4Edge A B) := by
                have h9 : sqrtU T (9 : T.carrier) = 3 := by
                  have := sqrtU_sq_eq_abs T (3 : T.carrier); rw [abs_of_pos (by norm_num : (0 : T.carrier) < 3)] at this
                  have h32 : (3 : T.carrier) ^ 2 = 9 := by norm_num
                  rwa [h32] at this
                rw [h9]
            _ ≤ 3 * sqrtU T (a4Box hm E B_int * A0Box hm E B_int) := by linarith only [hsq04]
        by_cases hneg : a2Edge A B < 0
        · rw [abs_of_neg hneg, max_eq_left hneg.le] at hA2_b'
          have hhi' := (abs_le.mp hA2_b').2
          have hsq2 : sqrtU T (a0Edge A B * sqrtU T (a0Edge A B * a4Edge A B)) ≤ M2Box hm E B_int / 1000 := by
            have hm1 : a0Edge A B * sqrtU T (a0Edge A B * a4Edge A B) ≤ (M2Box hm E B_int / 1000) ^ 2 := by
              nlinarith only [ha0_AB, hsq04, hdom_tiny, ha0_nn', hA0_nn, sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int),
                sqrtU_nonneg T (a0Edge A B * a4Edge A B), hM2_pos]
            have hs := sqrtU_sq T (mul_nonneg ha0_nn' (sqrtU_nonneg T (a0Edge A B * a4Edge A B)))
            nlinarith only [hm1, hs, sqrtU_nonneg T (a0Edge A B * sqrtU T (a0Edge A B * a4Edge A B)), hM2_pos]
          rw [zero_add] at hhi'
          have hdom_tiny' : A0Box hm E B_int + sqrtU T (a4Box hm E B_int * A0Box hm E B_int) <
              (1 / 100000 : T.carrier) * M2Box hm E B_int := hdom_tiny
          have hsB_sq2 : 10000 * sB * sqrtU T (a0Edge A B * sqrtU T (a0Edge A B * a4Edge A B)) ≤
              M2Box hm E B_int / 10000 := by
            rw [mul_assoc]
            have h := mul_le_mul hsB_small hsq2 (sqrtU_nonneg _ _) (by norm_num)
            linarith only [h]
          nlinarith only [hhi', hqb.2.2.1, hsq', hsB_sq2, ha0_AB, hdom_tiny', hsB0, hsB_small, hM2_pos,
            hA0_nn, sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int), hneg]
        · linarith only [hM2_pos, hneg]
      have hadd : a2Edge e₁ e₂ = a2Edge (E (fun j => B_int j (bot_i j)) true) (E (fun j => B_int j (top_i j)) true) -
          a2Edge (E (fun j => B_int j (bot_i j)) true) e₁ - a2Edge e₂ (E (fun j => B_int j (top_i j)) true) := by
        unfold a2Edge npDiff2; ring
      have h1 := (abs_le.mp hbasic.2.2.1).2
      have h2 := ha2_lo_gen (E (fun j => B_int j (bot_i j)) true) e₁ le_rfl hlo' (Set.Subset.trans h12 hhi')
      have h3 := ha2_lo_gen e₂ (E (fun j => B_int j (top_i j)) true) (Set.Subset.trans hlo' h12) hhi' le_rfl
      exact max_le (by linarith only [hM2_pos]) (by linarith only [hadd, h1, h2, h3])
    -- Now prove `Δ * cStar^2 ≪ M2Box` and `|a2(rot e₁, rot e₂) - a2(e₁, e₂)| ≪ M2Box`!
    have hΔc2_o : IsLittleO (Δ * cStar ^ 2) (M2Box hm E B_int) := by
      rw [isLittleO_pos_iff (mul_nonneg hΔ0 (sq_nonneg cStar)) hM2_pos]
      intro C hC
      have hC_pos : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
      have hA0_lt : A0Box hm E B_int < M2Box hm E B_int := by
        have h := hquad3_isLittleO_lt_mul_of_pos hdom (add_nonneg (A0Box_nonneg hm hmono B_int hB_int) (sqrtU_nonneg _ _)) hM2_pos zero_lt_one
        rw [map_one, one_mul] at h; linarith [sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int)]
      have hc2_lt : ofReal T C * cStar ^ 2 ≤ (1 / 50 : T.carrier) := by
        have h1 := (isInfinitesimal_iff_lt.mp hc_inf) (1 / (10 * max C 1)) (by positivity)
        have hsq := pow_le_pow_left₀ (abs_nonneg cStar) h1.le 2
        rw [sq_abs] at hsq; simp only [map_div₀, map_one, map_mul, map_ofNat] at hsq
        have hR : C * (1 / (10 * max C 1)) ^ 2 ≤ 1 / 50 := by
          have hm1 : C ≤ max C 1 := le_max_left _ _
          have hm2 : 1 ≤ max C 1 := le_max_right _ _
          rw [div_pow, one_pow, mul_div_assoc', mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        have hT := (ofReal_le_iff T).mpr hR
        simp only [map_mul, map_pow, map_div₀, map_one, map_ofNat] at hT
        nlinarith only [hsq, hT, hC_pos]
      have ha4_lt : ofReal T C * (a4Box hm E B_int * cStar ^ 2) ≤ M2Box hm E B_int / 40 := by
        have h := (isLittleO_pos_iff (mul_nonneg (a4Box_nonneg hm hmono B_int hB_int) (sq_nonneg cStar)) hM2_pos).mp
          htr (40 * C) (by positivity)
        rw [map_mul, map_ofNat] at h; linarith only [h]
      have h1 : Δ * cStar ^ 2 ≤ 20 * (A0Box hm E B_int + M2Box hm E B_int / 4) * cStar ^ 2 +
          20 * (a4Box hm E B_int * cStar ^ 2) := by
        have hm1 := mul_le_mul_of_nonneg_right hΔ_le (sq_nonneg cStar)
        linarith only [hm1, show 20 * (A0Box hm E B_int + M2Box hm E B_int / 4 + a4Box hm E B_int) * cStar ^ 2 =
          20 * (A0Box hm E B_int + M2Box hm E B_int / 4) * cStar ^ 2 + 20 * (a4Box hm E B_int * cStar ^ 2) by ring]
      have h2 : ofReal T C * (20 * (A0Box hm E B_int + M2Box hm E B_int / 4) * cStar ^ 2) ≤ M2Box hm E B_int / 2 := by
        have hA : 20 * (A0Box hm E B_int + M2Box hm E B_int / 4) ≤ 25 * M2Box hm E B_int := by linarith only [hA0_lt, hM2_pos]
        have heq : ofReal T C * (20 * (A0Box hm E B_int + M2Box hm E B_int / 4) * cStar ^ 2) =
            (20 * (A0Box hm E B_int + M2Box hm E B_int / 4)) * (ofReal T C * cStar ^ 2) := by ring
        have hnn : 0 ≤ ofReal T C * cStar ^ 2 := mul_nonneg hC_pos.le (sq_nonneg cStar)
        rw [heq]; nlinarith only [hA, hc2_lt, hnn, hM2_pos]
      have h3 : ofReal T C * (20 * (a4Box hm E B_int * cStar ^ 2)) ≤ M2Box hm E B_int / 2 := by
        have heq : ofReal T C * (20 * (a4Box hm E B_int * cStar ^ 2)) =
            20 * (ofReal T C * (a4Box hm E B_int * cStar ^ 2)) := by ring
        rw [heq]; linarith only [ha4_lt]
      have hmul := mul_le_mul_of_nonneg_left h1 hC_pos.le
      linarith only [hmul, h2, h3]
    -- Apply `taylor2_deriv2_boundsU` between `π/2` and `π/2 + cStar`!
    have hdiff_le : |a2Edge (rotNP e₁ cStar) (rotNP e₂ cStar) - a2Edge e₁ e₂| ≤
        (1 / 2 : T.carrier) * |npDiff3 e₁ e₂ 0| * |cStar| + 100 * Δ * cStar ^ 2 := by
      have ht := taylor2_deriv2_boundsU T e₁ e₂
        (a := min (piU T / 2) (piU T / 2 + cStar)) (b := max (piU T / 2) (piU T / 2 + cStar))
        (M := 400 * Δ) (fun θ _ _ => hderiv.1 θ)
        (min_le_left _ _) (le_max_left _ _) (min_le_right _ _) (le_max_right _ _)
      dsimp only at ht
      rw [show (piU T / 2 + cStar) - piU T / 2 = cStar by ring] at ht
      have hrw : a2Edge (rotNP e₁ cStar) (rotNP e₂ cStar) - a2Edge e₁ e₂ =
          ((e₂.supportDeriv2 (piU T / 2 + cStar) - e₁.supportDeriv2 (piU T / 2 + cStar)) -
            (e₂.supportDeriv2 (piU T / 2) - e₁.supportDeriv2 (piU T / 2))) / 2 := by
        unfold a2Edge; rw [npDiff2_rotNP, zero_add]; unfold npDiff2; simp; ring
      have hf3 : e₂.supportDeriv3 (piU T / 2) - e₁.supportDeriv3 (piU T / 2) = npDiff3 e₁ e₂ 0 := by simp [npDiff3]
      rw [hf3] at ht
      have htri := abs_le.mp ht
      have hterm := abs_le.mp (show |npDiff3 e₁ e₂ 0 * cStar| ≤ |npDiff3 e₁ e₂ 0| * |cStar| from (abs_mul _ _).le)
      rw [hrw, abs_div, abs_of_pos (by norm_num : (0 : T.carrier) < 2), div_le_iff₀ (by norm_num : (0 : T.carrier) < 2), abs_le]
      constructor <;> linarith only [htri.1, htri.2, hterm.1, hterm.2]
    -- Bound `|npDiff3 e₁ e₂ 0| * |cStar| ≤ 400 * √((Δ * cStar^2) * M2Box)`!
    have ha0Δ_le : sqrtU T (a0Edge e₁ e₂ * Δ) ≤ M2Box hm E B_int / 2 := by
      have ha0_nn' : 0 ≤ a0Edge e₁ e₂ := by rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T e₁ e₂).mp h12 (0, 1)]
      have h1 : a0Edge e₁ e₂ * Δ ≤ (1 / 4 : T.carrier) * M2Box hm E B_int ^ 2 := by
        have hdom1 := hquad3_isLittleO_lt_mul_of_pos hdom (add_nonneg (A0Box_nonneg hm hmono B_int hB_int) (sqrtU_nonneg _ _)) hM2_pos (by norm_num : (0 : ℝ) < 1 / 1000)
        rw [map_div₀, map_one, map_ofNat] at hdom1
        have hA0_nn := A0Box_nonneg hm hmono B_int hB_int
        have ha4_nn := a4Box_nonneg hm hmono B_int hB_int
        have hsq04 := sqrtU_sq T (mul_nonneg ha4_nn hA0_nn)
        have hprod : a4Box hm E B_int * A0Box hm E B_int ≤ (1 / 10 ^ 6 : T.carrier) * M2Box hm E B_int ^ 2 := by
          have hnn := sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int)
          nlinarith only [hdom1, hsq04, hnn, hA0_nn, hM2_pos]
        have hmul := mul_le_mul_of_nonneg_left hΔ_le ha0_nn'
        have ha0_a4 : a0Edge e₁ e₂ * a4Box hm E B_int ≤ a4Box hm E B_int * A0Box hm E B_int := by
          rw [mul_comm (a4Box hm E B_int)]; exact mul_le_mul_of_nonneg_right ha0_le ha4_nn
        nlinarith only [hmul, ha0_le, ha0_a4, hprod, hdom1, hA0_nn, ha0_nn', hM2_pos,
          sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int)]
      have hsq := sqrtU_sq T (mul_nonneg ha0_nn' hΔ0)
      nlinarith only [h1, hsq, sqrtU_nonneg T (a0Edge e₁ e₂ * Δ), hM2_pos]
    rw [isLittleO_pos_iff (abs_nonneg _) hM2_pos]
    intro C hC
    have hC_pos : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
    have hΔ1 : (200 * ofReal T C + 160000 * ofReal T C ^ 2) * (Δ * cStar ^ 2) ≤ M2Box hm E B_int := by
      have h := (isLittleO_pos_iff (mul_nonneg hΔ0 (sq_nonneg cStar)) hM2_pos).mp hΔc2_o (200 * C + 160000 * C ^ 2) (by positivity)
      have hmap : ofReal T (200 * C + 160000 * C ^ 2) = 200 * ofReal T C + 160000 * ofReal T C ^ 2 := by
        rw [map_add, map_mul, map_mul, map_pow, map_ofNat, map_ofNat]
      rwa [hmap] at h
    have ht1 : ofReal T C * ((1 / 2 : T.carrier) * |npDiff3 e₁ e₂ 0| * |cStar|) ≤ M2Box hm E B_int / 2 := by
      have h3 : |npDiff3 e₁ e₂ 0| ≤ 400 * sqrtU T (Δ * M2Box hm E B_int) :=
        le_trans hderiv.2.2 (mul_le_mul_of_nonneg_left
          (sqrtU_le_sqrtU T (mul_le_mul_of_nonneg_left (by linarith only [ha2_le, ha0Δ_le]) hΔ0)) (by norm_num))
      have hsq_le : (200 * ofReal T C * sqrtU T (Δ * M2Box hm E B_int) * |cStar|) ^ 2 ≤ (M2Box hm E B_int / 2) ^ 2 := by
        have hs := sqrtU_sq T (mul_nonneg hΔ0 hM2_pos.le)
        have hl : (200 * ofReal T C * sqrtU T (Δ * M2Box hm E B_int) * |cStar|) ^ 2 =
            (40000 * ofReal T C ^ 2 * (Δ * cStar ^ 2)) * M2Box hm E B_int := by
          rw [mul_pow, mul_pow, mul_pow, hs, sq_abs]; ring
        rw [hl]
        have hstep : 40000 * ofReal T C ^ 2 * (Δ * cStar ^ 2) ≤ M2Box hm E B_int / 4 := by
          have hΔc_nn : 0 ≤ Δ * cStar ^ 2 := mul_nonneg hΔ0 (sq_nonneg cStar)
          nlinarith only [hΔ1, hC_pos, hΔc_nn]
        nlinarith only [hstep, hM2_pos]
      have hnn : 0 ≤ 200 * ofReal T C * sqrtU T (Δ * M2Box hm E B_int) * |cStar| :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_pos.le) (sqrtU_nonneg _ _)) (abs_nonneg cStar)
      have hstep2 : 200 * ofReal T C * sqrtU T (Δ * M2Box hm E B_int) * |cStar| ≤ M2Box hm E B_int / 2 := by
        nlinarith only [hsq_le, hnn, hM2_pos]
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (show 0 ≤ ofReal T C * (1 / 2 : T.carrier) by positivity)) (abs_nonneg cStar)
      linarith only [hmul, hstep2, show ofReal T C * (1 / 2 : T.carrier) * (400 * sqrtU T (Δ * M2Box hm E B_int)) * |cStar| =
        200 * ofReal T C * sqrtU T (Δ * M2Box hm E B_int) * |cStar| by ring,
        show ofReal T C * ((1 / 2 : T.carrier) * |npDiff3 e₁ e₂ 0| * |cStar|) =
        ofReal T C * (1 / 2 : T.carrier) * |npDiff3 e₁ e₂ 0| * |cStar| by ring]
    have ht2 : ofReal T C * (100 * Δ * cStar ^ 2) ≤ M2Box hm E B_int / 2 := by
      have hstep : 100 * ofReal T C * (Δ * cStar ^ 2) ≤ M2Box hm E B_int / 2 := by
        have hΔc_nn : 0 ≤ Δ * cStar ^ 2 := mul_nonneg hΔ0 (sq_nonneg cStar)
        nlinarith only [hΔ1, hC_pos, hΔc_nn]
      linarith only [hstep, show ofReal T C * (100 * Δ * cStar ^ 2) = 100 * ofReal T C * (Δ * cStar ^ 2) by ring]
    have hmul := mul_le_mul_of_nonneg_left hdiff_le hC_pos.le
    linarith only [hmul, ht1, ht2]
  -- Now prove `M2Box_rot ∈ [1/2, 2] * M2Box` AND all `IsHQuad.box_cond` properties for EVERY box `B`!
  have hbox_all : ∀ (B : Fin 3 → Fin (m_box + 2) → Fin M) (hB : ∀ j, StrictMono (B j)),
      let B_int : Fin 3 → Fin m_box → Fin M := fun j i => B j ⟨i.1 + 1, by omega⟩
      ((1 / 2 : T.carrier) * M2Box hm E B_int ≤ M2Box hm E_rot B_int ∧
        M2Box hm E_rot B_int ≤ 2 * M2Box hm E B_int) ∧
      (0 < M2Box hm E_rot B_int ∧
        IsLittleO (A0Box hm E_rot B_int + sqrtU T (a4Box hm E_rot B_int * A0Box hm E_rot B_int)) (M2Box hm E_rot B_int) ∧
        ∃ off : Fin 3 → ℕ, ∃ hoff : (∀ j, off j + mCoreHQ ≤ m_box),
          ∀ (y z : Fin 3 → Fin M),
            (∀ j, y j ≤ B j ⟨off j + (mCoreHQ - 1) + 1, by have := hoff j; have := mCoreHQ_ge_25; omega⟩) →
            (∃ z' : Fin 3 → Fin mCoreHQ, ∀ j, B j ⟨off j + (z' j).1 + 1, by have := hoff j; have := (z' j).2; omega⟩ ≤ z j) →
            ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
              (E_rot z true).supportFn u < (E_rot y false).supportFn u →
              u ≠ (0, -1) ∧ let w := u.1 / (1 + u.2); IsInfinitesimal w ∧
              IsLittleO (a4Box hm E_rot B_int * w ^ 2) (M2Box hm E_rot B_int)) := by
    intro B hB
    set B_int : Fin 3 → Fin m_box → Fin M := fun j i => B j ⟨i.1 + 1, by omega⟩
    have hB_int : ∀ j, StrictMono (B_int j) := fun j a b hab => hB j (by simp only [Fin.lt_def] at hab ⊢; omega)
    obtain ⟨hM2_pos, hdom, off, hoff, hwit⟩ := hHQ.box_cond B hB
    have htr := hc_tr B hB
    set bot_i : Fin 3 → Fin m_box := fun _ => ⟨0, by omega⟩
    set top_i : Fin 3 → Fin m_box := fun _ => ⟨m_box - 1, by omega⟩
    have hmono_rot : ∀ u v, u ≤ v → (E_rot u true).toSet ⊆ (E_rot v true).toSet := fun u v huv =>
      (hord_rot u v true true).mp ⟨huv, Or.inr rfl⟩
    -- (i) `A0Box_rot ≤ 10 * A0Box + 10 * M2Box * cStar^2`
    have hA0_rot_le : A0Box hm E_rot B_int ≤ 10 * A0Box hm E B_int + 1200 * M2Box hm E B_int * cStar ^ 2 := by
      refine Finset.sup'_le _ _ fun z _ => ?_
      have hzw_r : (E_rot (fun j => B_int j (z j)) true).toSet ⊆ (E_rot (fun j => B_int j (top_i j)) true).toSet :=
        hmono_rot _ _ fun j => (hB_int j).monotone (by change (z j).1 ≤ m_box - 1; omega)
      obtain ⟨_, _, _, hA0_hi, _, _, _, _⟩ := northNorm_dualCoeffs_bridge _ _ sB hsB0 hsB_small hzw_r
        (hdisk_rot _) (hnd_rot _) (hnd_rot _)
      have ha0_eq : a0Edge (E_rot (fun j => B_int j (z j)) true) (E_rot (fun j => B_int j (top_i j)) true) =
          npDiff (E (fun j => B_int j (z j)) true) (E (fun j => B_int j (top_i j)) true) cStar := by
        unfold a0Edge; rw [npDiff_rotNP, zero_add]
      have hq_up := box_edge_quad_upper hm hB_int hmono hHQ.sliceB_disk hsB0 hsB_inf hnd hM2_pos hdom
        (z₁ := z) (z₂ := top_i) (fun j => by change (z j).1 ≤ m_box - 1; omega) (φ := cStar) hc_inf htr
      have ha0_nn' : 0 ≤ a0Edge (E_rot (fun j => B_int j (z j)) true) (E_rot (fun j => B_int j (top_i j)) true) := by
        rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hzw_r (0, 1)]
      have hbasic_z := box_edge_basic_bounds hm hB_int hmono hHQ.sliceB_disk hsB0 hsB_inf hnd hM2_pos hdom
        (z₁ := z) (z₂ := top_i) (fun j => by change (z j).1 ≤ m_box - 1; omega)
      change (boxNorthNorm hm E_rot B_int z).dualCoeff0 ≤ _
      dsimp only [boxNorthNorm]
      dsimp only [top_i] at hA0_hi hq_up hbasic_z ha0_eq ha0_nn'
      change npDiff _ _ cStar ≤ 2 * a0Edge _ _ + 500 * M2Box hm E B_int * cStar ^ 2 at hq_up
      rw [ha0_eq] at hA0_hi ha0_nn'
      nlinarith only [hA0_hi, hq_up, hbasic_z.1, ha0_nn', hsB0, hsB_small, A0Box_nonneg hm hmono B_int hB_int, hM2_pos, sq_nonneg cStar]
    -- (ii) `a4Box_rot ≤ 7 * a4Box + 600 * M2Box * cStar^2`
    have ha4_rot_le : a4Box hm E_rot B_int ≤ 7 * a4Box hm E B_int + 600 * M2Box hm E B_int * cStar ^ 2 := by
      refine Finset.sup'_le _ _ fun z _ => ?_
      have hzw : (E (fun j => B_int j (z j)) true).toSet ⊆ (E (fun j => B_int j (top_i j)) true).toSet :=
        hmono _ _ fun j => (hB_int j).monotone (by change (z j).1 ≤ m_box - 1; omega)
      have hzw_r : (E_rot (fun j => B_int j (z j)) true).toSet ⊆ (E_rot (fun j => B_int j (top_i j)) true).toSet :=
        hmono_rot _ _ fun j => (hB_int j).monotone (by change (z j).1 ≤ m_box - 1; omega)
      obtain ⟨_, _, _, _, _, hA4_hi, _, _⟩ := northNorm_dualCoeffs_bridge _ _ sB hsB0 hsB_small hzw_r
        (hdisk_rot _) (hnd_rot _) (hnd_rot _)
      set e1 := E (fun j => B_int j (z j)) true
      set e2 := E (fun j => B_int j (top_i j)) true
      set Δ := supportMaxDiff e1 e2
      have hΔ0 : 0 ≤ Δ := supportMaxDiff_nonneg hzw
      have hbasic_z := box_edge_basic_bounds hm hB_int hmono hHQ.sliceB_disk hsB0 hsB_inf hnd hM2_pos hdom
        (z₁ := z) (z₂ := top_i) (fun j => by change (z j).1 ≤ m_box - 1; omega)
      -- South-pole Taylor bound on `e1 ⊆ e2` around `θ_s := piU T / 2 + piU T`:
      set θs := piU T / 2 + piU T
      have ht := (taylor2_boundsU T e1 e2 (a := min θs (θs + cStar)) (b := max θs (θs + cStar))
        (m := -(15 * Δ)) (M := 15 * Δ)
        (fun α _ _ => abs_le.mp (nearDisk_deriv4_le_scale e1 e2 sB hsB0 (by linarith) hzw (hHQ.sliceB_disk _) (hnd _) (hnd _) α).1)
        (θ₁ := θs) (θ₂ := θs + cStar) (min_le_left _ _) (le_max_left _ _) (min_le_right _ _) (le_max_right _ _)).2
      dsimp only at ht; rw [show θs + cStar - θs = cStar by ring] at ht
      have hd1_sq := nearDisk_deriv1_le_sqrt_delta e1 e2 sB hsB0 (by linarith) hzw (hHQ.sliceB_disk _) (hnd _) (hnd _) θs
      have hf0_eq : e2.supportTheta θs - e1.supportTheta θs = a4Edge e1 e2 := rfl
      have hrot_eq : a4Edge (rotNP e1 cStar) (rotNP e2 cStar) = e2.supportTheta (θs + cStar) - e1.supportTheta (θs + cStar) := by
        unfold a4Edge npDiff; rw [rotNP_supportTheta, rotNP_supportTheta]
      have ha4_nn' : 0 ≤ a4Edge e1 e2 := by rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T e1 e2).mp hzw (0, -1)]
      have hf1c : (e2.supportDeriv1 θs - e1.supportDeriv1 θs) * cStar ≤ a4Edge e1 e2 + 15 * Δ * cStar ^ 2 := by
        have h1 : ((e2.supportDeriv1 θs - e1.supportDeriv1 θs) * cStar) ^ 2 ≤ (a4Edge e1 e2 + 15 * Δ * cStar ^ 2) ^ 2 := by
          have hl : ((e2.supportDeriv1 θs - e1.supportDeriv1 θs) * cStar) ^ 2 =
              (e2.supportDeriv1 θs - e1.supportDeriv1 θs) ^ 2 * cStar ^ 2 := by ring
          rw [hl]; rw [hf0_eq] at hd1_sq
          have hm := mul_le_mul_of_nonneg_right hd1_sq (sq_nonneg cStar)
          nlinarith only [hm, sq_nonneg (a4Edge e1 e2 - 15 * Δ * cStar ^ 2)]
        have hr_nn : 0 ≤ a4Edge e1 e2 + 15 * Δ * cStar ^ 2 := by positivity
        nlinarith only [h1, hr_nn]
      have ha4_rot_step : a4Edge (rotNP e1 cStar) (rotNP e2 cStar) ≤ 2 * a4Edge e1 e2 + 23 * Δ * cStar ^ 2 := by
        rw [hrot_eq]; rw [hf0_eq] at ht; nlinarith only [ht, hf1c, hΔ0, sq_nonneg cStar]
      have hA0_lt : A0Box hm E B_int < M2Box hm E B_int := by
        have h := hquad3_isLittleO_lt_mul_of_pos hdom (add_nonneg (A0Box_nonneg hm hmono B_int hB_int) (sqrtU_nonneg _ _)) hM2_pos zero_lt_one
        rw [map_one, one_mul] at h; linarith [sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int)]
      have hc2_small : cStar ^ 2 ≤ 1 / 10000 := by
        have h := (isInfinitesimal_iff_lt.mp hc_inf) (1 / 100) (by norm_num)
        rw [map_div₀, map_one, map_ofNat] at h
        have hsq := pow_le_pow_left₀ (abs_nonneg cStar) h.le 2
        rw [sq_abs] at hsq; nlinarith only [hsq]
      have h23Δ : 23 * Δ * cStar ^ 2 ≤ a4Box hm E B_int + 250 * M2Box hm E B_int * cStar ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hbasic_z.2.2.2.1 (show 0 ≤ 23 * cStar ^ 2 by positivity)
        have h2 : 23 * (20 * a4Box hm E B_int) * cStar ^ 2 ≤ a4Box hm E B_int := by
          nlinarith only [hc2_small, a4Box_nonneg hm hmono B_int hB_int, sq_nonneg cStar]
        have h3 : 23 * (20 * (A0Box hm E B_int + M2Box hm E B_int / 4)) * cStar ^ 2 ≤ 250 * M2Box hm E B_int * cStar ^ 2 := by
          have hA : 23 * (20 * (A0Box hm E B_int + M2Box hm E B_int / 4)) ≤ 600 * M2Box hm E B_int := by linarith only [hA0_lt, hM2_pos]
          -- Wait: `23 * 20 * (1/4) = 115`, and `A0Box < (1/100) M2Box` gives `23 * 20 * (26/100) < 120 < 250`!
          have hA0_tiny := hquad3_isLittleO_lt_mul_of_pos hdom (add_nonneg (A0Box_nonneg hm hmono B_int hB_int) (sqrtU_nonneg _ _)) hM2_pos (by norm_num : (0 : ℝ) < 1 / 100)
          rw [map_div₀, map_one, map_ofNat] at hA0_tiny
          have hA' : 23 * (20 * (A0Box hm E B_int + M2Box hm E B_int / 4)) ≤ 250 * M2Box hm E B_int := by
            linarith only [hA0_tiny, sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int), hM2_pos]
          nlinarith only [hA', sq_nonneg cStar]
        linarith only [h1, h2, h3, show 20 * (A0Box hm E B_int + M2Box hm E B_int / 4 + a4Box hm E B_int) * (23 * cStar ^ 2) =
          23 * (20 * (A0Box hm E B_int + M2Box hm E B_int / 4)) * cStar ^ 2 + 23 * (20 * a4Box hm E B_int) * cStar ^ 2 by ring,
          show Δ * (23 * cStar ^ 2) = 23 * Δ * cStar ^ 2 by ring]
      have ha4_r_nn : 0 ≤ a4Edge (rotNP e1 cStar) (rotNP e2 cStar) := by
        rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hzw_r (0, -1)]
      change (boxNorthNorm hm E_rot B_int z).dualCoeff4 ≤ _
      dsimp only [boxNorthNorm]
      nlinarith only [hA4_hi, ha4_rot_step, hbasic_z.2.1, h23Δ, ha4_r_nn, hsB0, hsB_small,
        a4Box_nonneg hm hmono B_int hB_int, hM2_pos, sq_nonneg cStar]
    -- (iii) `M2Box_rot ∈ [1/2, 2] * M2Box` via `hinv2` + `northNorm_dualCoeffs_bridge`!
    have hA0_rot_o : IsLittleO (A0Box hm E_rot B_int) (M2Box hm E B_int) := by
      rw [isLittleO_pos_iff (A0Box_nonneg hm hmono_rot B_int hB_int) hM2_pos]
      intro C hC
      have hC_pos : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
      have h1 := (isLittleO_pos_iff (add_nonneg (A0Box_nonneg hm hmono B_int hB_int) (sqrtU_nonneg _ _)) hM2_pos).mp hdom (20 * C) (by positivity)
      rw [map_mul, map_ofNat] at h1
      have hA0_b : 10 * ofReal T C * A0Box hm E B_int ≤ M2Box hm E B_int / 2 := by
        have hnn := sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int)
        nlinarith only [h1, hnn, hC_pos]
      have hc2_b : 1200 * ofReal T C * cStar ^ 2 ≤ 1 / 2 := by
        have h := (isInfinitesimal_iff_lt.mp hc_inf) (1 / (100 * max C 1)) (by positivity)
        have hsq := pow_le_pow_left₀ (abs_nonneg cStar) h.le 2
        rw [sq_abs] at hsq; simp only [map_div₀, map_one, map_mul, map_ofNat] at hsq
        have hR : 1200 * C * (1 / (100 * max C 1)) ^ 2 ≤ 1 / 2 := by
          have hm1 : C ≤ max C 1 := le_max_left _ _; have hm2 : 1 ≤ max C 1 := le_max_right _ _
          rw [div_pow, one_pow, mul_div_assoc', mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have hT := (ofReal_le_iff T).mpr hR; simp only [map_mul, map_pow, map_div₀, map_one, map_ofNat] at hT
        nlinarith only [hsq, hT, hC_pos]
      have hmul := mul_le_mul_of_nonneg_left hA0_rot_le hC_pos.le
      nlinarith only [hmul, hA0_b, hc2_b, hM2_pos]
    have ha4A0_rot_o : IsLittleO (sqrtU T (a4Box hm E_rot B_int * A0Box hm E_rot B_int)) (M2Box hm E B_int) := by
      have hprod_o : IsLittleO (a4Box hm E_rot B_int * A0Box hm E_rot B_int) (M2Box hm E B_int ^ 2) := by
        rw [isLittleO_pos_iff (mul_nonneg (a4Box_nonneg hm hmono_rot B_int hB_int) (A0Box_nonneg hm hmono_rot B_int hB_int)) (sq_pos_of_pos hM2_pos)]
        intro C hC
        have hC_pos : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
        have hmul := mul_le_mul ha4_rot_le hA0_rot_le (A0Box_nonneg hm hmono_rot B_int hB_int)
          (by have := a4Box_nonneg hm hmono B_int hB_int; positivity)
        -- 4 terms: `70 a4 A0`, `70 a4 M2 c^2`, `6000 M2 c^2 A0`, `6000 M2^2 c^4`
        have ht1 : ofReal T C * (70 * (a4Box hm E B_int * A0Box hm E B_int)) ≤ M2Box hm E B_int ^ 2 / 4 := by
          have h := (isLittleO_pos_iff (add_nonneg (A0Box_nonneg hm hmono B_int hB_int) (sqrtU_nonneg _ _)) hM2_pos).mp hdom (20 * max C 1) (by positivity)
          have h1 : ofReal T (20 * max C 1) * sqrtU T (a4Box hm E B_int * A0Box hm E B_int) ≤ M2Box hm E B_int := by
            have hA0_nn := A0Box_nonneg hm hmono B_int hB_int
            have hpos : 0 < ofReal T (20 * max C 1) := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
            nlinarith only [h, hA0_nn, hpos]
          have hpos20 : 0 ≤ ofReal T (20 * max C 1) := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)
          have hsq := pow_le_pow_left₀ (mul_nonneg hpos20 (sqrtU_nonneg _ _)) h1 2
          rw [mul_pow, sqrtU_sq T (mul_nonneg (a4Box_nonneg hm hmono B_int hB_int) (A0Box_nonneg hm hmono B_int hB_int))] at hsq
          have hR : 280 * C ≤ (20 * max C 1) ^ 2 := by have := le_max_left C 1; have := le_max_right C 1; nlinarith
          have hT := (ofReal_le_iff T).mpr hR; rw [map_mul, map_pow, map_ofNat] at hT
          nlinarith only [hsq, hT, mul_nonneg (a4Box_nonneg hm hmono B_int hB_int) (A0Box_nonneg hm hmono B_int hB_int)]
        have ht2 : ofReal T C * (8400 * (a4Box hm E B_int * cStar ^ 2) * M2Box hm E B_int) ≤ M2Box hm E B_int ^ 2 / 4 := by
          have h := (isLittleO_pos_iff (mul_nonneg (a4Box_nonneg hm hmono B_int hB_int) (sq_nonneg cStar)) hM2_pos).mp htr (33600 * C) (by positivity)
          rw [map_mul, map_ofNat] at h
          have hm1 := mul_le_mul_of_nonneg_right h hM2_pos.le
          linarith only [hm1, show ofReal T C * (8400 * (a4Box hm E B_int * cStar ^ 2) * M2Box hm E B_int) =
            (33600 * ofReal T C * (a4Box hm E B_int * cStar ^ 2)) * M2Box hm E B_int / 4 by ring]
        have ht3 : ofReal T C * (6000 * M2Box hm E B_int * cStar ^ 2 * A0Box hm E B_int) ≤ M2Box hm E B_int ^ 2 / 4 := by
          have hc1 : cStar ^ 2 ≤ 1 := by
            have h := (isInfinitesimal_iff_lt.mp hc_inf) 1 zero_lt_one; rw [map_one] at h
            have hsq := pow_le_pow_left₀ (abs_nonneg cStar) h.le 2; rw [sq_abs] at hsq; linarith
          have h := (isLittleO_pos_iff (add_nonneg (A0Box_nonneg hm hmono B_int hB_int) (sqrtU_nonneg _ _)) hM2_pos).mp hdom (24000 * C) (by positivity)
          rw [map_mul, map_ofNat] at h
          have hA : 24000 * ofReal T C * A0Box hm E B_int ≤ M2Box hm E B_int := by
            nlinarith only [h, sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int), hC_pos]
          have hstep : 24000 * ofReal T C * (A0Box hm E B_int * cStar ^ 2) ≤ M2Box hm E B_int := by
            have hnn_a : 0 ≤ 24000 * ofReal T C * A0Box hm E B_int := mul_nonneg (by positivity) (A0Box_nonneg hm hmono B_int hB_int)
            nlinarith only [hA, hc1, hnn_a, sq_nonneg cStar]
          have hm1 := mul_le_mul_of_nonneg_right hstep hM2_pos.le
          linarith only [hm1, show ofReal T C * (6000 * M2Box hm E B_int * cStar ^ 2 * A0Box hm E B_int) =
            24000 * ofReal T C * (A0Box hm E B_int * cStar ^ 2) * M2Box hm E B_int / 4 by ring]
        have ht4 : ofReal T C * (720000 * M2Box hm E B_int ^ 2 * cStar ^ 4) ≤ M2Box hm E B_int ^ 2 / 4 := by
          have hc4 : 2880000 * ofReal T C * cStar ^ 4 ≤ 1 := by
            have h := (isInfinitesimal_iff_lt.mp hc_inf) (1 / (100 * max C 1)) (by positivity)
            have h4 := pow_le_pow_left₀ (abs_nonneg cStar) h.le 4
            rw [show |cStar| ^ 4 = cStar ^ 4 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]] at h4
            simp only [map_div₀, map_one, map_mul, map_ofNat] at h4
            have hR : 2880000 * C * (1 / (100 * max C 1)) ^ 4 ≤ 1 := by
              have hm1 : C ≤ max C 1 := le_max_left _ _; have hm2 : 1 ≤ max C 1 := le_max_right _ _
              rw [div_pow, one_pow, mul_div_assoc', mul_one, div_le_one (by positivity)]
              have h4m : (max C 1) ^ 4 ≥ max C 1 := by
                have h2 : (max C 1) ^ 2 ≥ max C 1 := by nlinarith
                nlinarith
              nlinarith
            have hT := (ofReal_le_iff T).mpr hR; simp only [map_mul, map_pow, map_div₀, map_one, map_ofNat] at hT
            nlinarith only [h4, hT, hC_pos]
          have hm1 := mul_le_mul_of_nonneg_right hc4 (sq_nonneg (M2Box hm E B_int))
          linarith only [hm1, show ofReal T C * (720000 * M2Box hm E B_int ^ 2 * cStar ^ 4) =
            2880000 * ofReal T C * cStar ^ 4 * M2Box hm E B_int ^ 2 / 4 by ring]
        have hmC := mul_le_mul_of_nonneg_left hmul hC_pos.le
        linarith only [hmC, ht1, ht2, ht3, ht4,
          show ofReal T C * ((7 * a4Box hm E B_int + 600 * M2Box hm E B_int * cStar ^ 2) *
            (10 * A0Box hm E B_int + 1200 * M2Box hm E B_int * cStar ^ 2)) =
            ofReal T C * (70 * (a4Box hm E B_int * A0Box hm E B_int)) +
            ofReal T C * (8400 * (a4Box hm E B_int * cStar ^ 2) * M2Box hm E B_int) +
            ofReal T C * (6000 * M2Box hm E B_int * cStar ^ 2 * A0Box hm E B_int) +
            ofReal T C * (720000 * M2Box hm E B_int ^ 2 * cStar ^ 4) by ring]
      rw [isLittleO_pos_iff (sqrtU_nonneg _ _) hM2_pos]
      intro C hC
      have h := (isLittleO_pos_iff (mul_nonneg (a4Box_nonneg hm hmono_rot B_int hB_int) (A0Box_nonneg hm hmono_rot B_int hB_int)) (sq_pos_of_pos hM2_pos)).mp hprod_o (C ^ 2) (by positivity)
      rw [map_pow] at h
      have hsq := sqrtU_sq T (mul_nonneg (a4Box_nonneg hm hmono_rot B_int hB_int) (A0Box_nonneg hm hmono_rot B_int hB_int))
      have hC_pos : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
      have hnn : 0 ≤ ofReal T C * sqrtU T (a4Box hm E_rot B_int * A0Box hm E_rot B_int) :=
        mul_nonneg hC_pos.le (sqrtU_nonneg _ _)
      have hsq2 : (ofReal T C * sqrtU T (a4Box hm E_rot B_int * A0Box hm E_rot B_int)) ^ 2 ≤ M2Box hm E B_int ^ 2 := by
        rw [mul_pow, hsq]; exact h
      nlinarith only [hsq2, hnn, hM2_pos]
    -- Compare `M2Box_rot` and `M2Box` vertex-by-vertex!
    have hvertex_diff : ∀ z : Fin 3 → Fin m_box,
        |(boxNorthNorm hm E_rot B_int z).dualCoeff2 - (boxNorthNorm hm E B_int z).dualCoeff2| ≤
          M2Box hm E B_int / 4 := fun z => by
      have hzw : (E (fun j => B_int j (z j)) true).toSet ⊆ (E (fun j => B_int j (top_i j)) true).toSet :=
        hmono _ _ fun j => (hB_int j).monotone (by change (z j).1 ≤ m_box - 1; omega)
      have hzw_r : (E_rot (fun j => B_int j (z j)) true).toSet ⊆ (E_rot (fun j => B_int j (top_i j)) true).toSet :=
        hmono_rot _ _ fun j => (hB_int j).monotone (by change (z j).1 ≤ m_box - 1; omega)
      obtain ⟨_, _, _, _, _, _, hA2_orig, _⟩ := northNorm_dualCoeffs_bridge _ _ sB hsB0 hsB_small hzw
        (hHQ.sliceB_disk _) (hnd _) (hnd _)
      obtain ⟨_, _, _, _, _, _, hA2_rot, _⟩ := northNorm_dualCoeffs_bridge _ _ sB hsB0 hsB_small hzw_r
        (hdisk_rot _) (hnd_rot _) (hnd_rot _)
      have hdiff_a2 : |a2Edge (E_rot (fun j => B_int j (z j)) true) (E_rot (fun j => B_int j (top_i j)) true) -
          a2Edge (E (fun j => B_int j (z j)) true) (E (fun j => B_int j (top_i j)) true)| <
          (1 / 1000 : T.carrier) * M2Box hm E B_int := by
        have h := hquad3_isLittleO_lt_mul_of_pos (hinv2 B hB _ _
          (hmono _ _ fun j => (hB_int j).monotone (by simp [Fin.le_def])) hzw le_rfl)
          (abs_nonneg _) hM2_pos (by norm_num : (0 : ℝ) < 1 / 1000)
        rwa [map_div₀, map_one, map_ofNat] at h
      have hbasic_z := box_edge_basic_bounds hm hB_int hmono hHQ.sliceB_disk hsB0 hsB_inf hnd hM2_pos hdom
        (z₁ := z) (z₂ := top_i) (fun j => by change (z j).1 ≤ m_box - 1; omega)
      have hA0_lt : A0Box hm E B_int + sqrtU T (a4Box hm E B_int * A0Box hm E B_int) <
          (1 / 10000 : T.carrier) * M2Box hm E B_int := by
        have h := hquad3_isLittleO_lt_mul_of_pos hdom (add_nonneg (A0Box_nonneg hm hmono B_int hB_int) (sqrtU_nonneg _ _)) hM2_pos (by norm_num : (0 : ℝ) < 1 / 10000)
        rwa [map_div₀, map_one, map_ofNat] at h
      have hA0r_lt := hquad3_isLittleO_lt_mul_of_pos hA0_rot_o (A0Box_nonneg hm hmono_rot B_int hB_int) hM2_pos (by norm_num : (0 : ℝ) < 1 / 10000)
      rw [map_div₀, map_one, map_ofNat] at hA0r_lt
      have hsq_r_lt := hquad3_isLittleO_lt_mul_of_pos ha4A0_rot_o (sqrtU_nonneg _ _) hM2_pos (by norm_num : (0 : ℝ) < 1 / 10000)
      rw [map_div₀, map_one, map_ofNat] at hsq_r_lt
      -- Bound `a0(rot) ≤ A0Box_rot` and `a4(rot) ≤ a4Box_rot`
      have ha0_r_le : a0Edge (E_rot (fun j => B_int j (z j)) true) (E_rot (fun j => B_int j (top_i j)) true) ≤ A0Box hm E_rot B_int := by
        obtain ⟨_, _, hA0_lo, _, _, _, _, _⟩ := northNorm_dualCoeffs_bridge _ _ sB hsB0 hsB_small hzw_r (hdisk_rot _) (hnd_rot _) (hnd_rot _)
        have hle := le_A0Box hm E_rot B_int z
        dsimp only [boxNorthNorm] at hle
        have hnn : 0 ≤ a0Edge (E_rot (fun j => B_int j (z j)) true) (E_rot (fun j => B_int j (top_i j)) true) := by
          rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hzw_r (0, 1)]
        nlinarith only [hA0_lo, hle, hnn, hsB0, hsB_small]
      have ha4_r_le : a4Edge (E_rot (fun j => B_int j (z j)) true) (E_rot (fun j => B_int j (top_i j)) true) ≤ a4Box hm E_rot B_int := by
        obtain ⟨_, _, _, _, hA4_lo, _, _, _⟩ := northNorm_dualCoeffs_bridge _ _ sB hsB0 hsB_small hzw_r (hdisk_rot _) (hnd_rot _) (hnd_rot _)
        have hle := le_a4Box hm E_rot B_int z
        dsimp only [boxNorthNorm] at hle
        have hnn : 0 ≤ a4Edge (E_rot (fun j => B_int j (z j)) true) (E_rot (fun j => B_int j (top_i j)) true) := by
          rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hzw_r (0, -1)]
        nlinarith only [hA4_lo, hle, hnn, hsB0, hsB_small]
      have ha2_r_abs : |a2Edge (E_rot (fun j => B_int j (z j)) true) (E_rot (fun j => B_int j (top_i j)) true)| ≤ M2Box hm E B_int := by
        have h1 := abs_le.mp hbasic_z.2.2.1; have h2 := abs_le.mp hdiff_a2.le
        rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hM2_pos]
      have hsq_orig : sqrtU T (a0Edge (E (fun j => B_int j (z j)) true) (E (fun j => B_int j (top_i j)) true) *
          (max 0 (a2Edge (E (fun j => B_int j (z j)) true) (E (fun j => B_int j (top_i j)) true)) +
            sqrtU T (a0Edge (E (fun j => B_int j (z j)) true) (E (fun j => B_int j (top_i j)) true) *
              a4Edge (E (fun j => B_int j (z j)) true) (E (fun j => B_int j (top_i j)) true)))) ≤ M2Box hm E B_int := by
        set eo1 := E (fun j => B_int j (z j)) true
        set eo2 := E (fun j => B_int j (top_i j)) true
        have ha0_nn' : 0 ≤ a0Edge eo1 eo2 := by
          rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hzw (0, 1)]
        have ha4_nn' : 0 ≤ a4Edge eo1 eo2 := by
          rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hzw (0, -1)]
        have hs04 : sqrtU T (a0Edge eo1 eo2 * a4Edge eo1 eo2) ≤ sqrtU T (a4Box hm E B_int * A0Box hm E B_int) := by
          rw [mul_comm (a4Box hm E B_int)]; exact sqrtU_le_sqrtU T (mul_le_mul hbasic_z.1 hbasic_z.2.1 ha4_nn' (A0Box_nonneg hm hmono B_int hB_int))
        have hm2 : max 0 (a2Edge eo1 eo2) ≤ M2Box hm E B_int / 4 := max_le (by linarith only [hM2_pos]) (abs_le.mp hbasic_z.2.2.1).2
        have hmul : a0Edge eo1 eo2 * (max 0 (a2Edge eo1 eo2) + sqrtU T (a0Edge eo1 eo2 * a4Edge eo1 eo2)) ≤ M2Box hm E B_int ^ 2 := by
          nlinarith only [hbasic_z.1, hs04, hm2, hA0_lt, ha0_nn', A0Box_nonneg hm hmono B_int hB_int, hM2_pos,
            sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int), sqrtU_nonneg T (a0Edge eo1 eo2 * a4Edge eo1 eo2)]
        have hsq := sqrtU_sq T (mul_nonneg ha0_nn' (add_nonneg (le_max_left 0 (a2Edge eo1 eo2)) (sqrtU_nonneg T (a0Edge eo1 eo2 * a4Edge eo1 eo2))))
        nlinarith only [hmul, hsq, sqrtU_nonneg T (a0Edge eo1 eo2 * (max 0 (a2Edge eo1 eo2) + sqrtU T (a0Edge eo1 eo2 * a4Edge eo1 eo2))), hM2_pos]
      have hsq_rot : sqrtU T (a0Edge (E_rot (fun j => B_int j (z j)) true) (E_rot (fun j => B_int j (top_i j)) true) *
          (max 0 (a2Edge (E_rot (fun j => B_int j (z j)) true) (E_rot (fun j => B_int j (top_i j)) true)) +
            sqrtU T (a0Edge (E_rot (fun j => B_int j (z j)) true) (E_rot (fun j => B_int j (top_i j)) true) *
              a4Edge (E_rot (fun j => B_int j (z j)) true) (E_rot (fun j => B_int j (top_i j)) true)))) ≤ M2Box hm E B_int := by
        set er1 := E_rot (fun j => B_int j (z j)) true
        set er2 := E_rot (fun j => B_int j (top_i j)) true
        have ha0_nn' : 0 ≤ a0Edge er1 er2 := by
          rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hzw_r (0, 1)]
        have ha4_nn' : 0 ≤ a4Edge er1 er2 := by
          rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hzw_r (0, -1)]
        have hs04 : sqrtU T (a0Edge er1 er2 * a4Edge er1 er2) ≤ sqrtU T (a4Box hm E_rot B_int * A0Box hm E_rot B_int) := by
          rw [mul_comm (a4Box hm E_rot B_int)]; exact sqrtU_le_sqrtU T (mul_le_mul ha0_r_le ha4_r_le ha4_nn' (A0Box_nonneg hm hmono_rot B_int hB_int))
        have hm2 : max 0 (a2Edge er1 er2) ≤ M2Box hm E B_int := max_le hM2_pos.le (abs_le.mp ha2_r_abs).2
        have hmul : a0Edge er1 er2 * (max 0 (a2Edge er1 er2) + sqrtU T (a0Edge er1 er2 * a4Edge er1 er2)) ≤ M2Box hm E B_int ^ 2 := by
          nlinarith only [ha0_r_le, hs04, hm2, hA0r_lt, hsq_r_lt, ha0_nn', A0Box_nonneg hm hmono_rot B_int hB_int, hM2_pos,
            sqrtU_nonneg T (a4Box hm E_rot B_int * A0Box hm E_rot B_int), sqrtU_nonneg T (a0Edge er1 er2 * a4Edge er1 er2)]
        have hsq := sqrtU_sq T (mul_nonneg ha0_nn' (add_nonneg (le_max_left 0 (a2Edge er1 er2)) (sqrtU_nonneg T (a0Edge er1 er2 * a4Edge er1 er2))))
        nlinarith only [hmul, hsq, sqrtU_nonneg T (a0Edge er1 er2 * (max 0 (a2Edge er1 er2) + sqrtU T (a0Edge er1 er2 * a4Edge er1 er2))), hM2_pos]
      have ho := abs_le.mp hA2_orig; have hr := abs_le.mp hA2_rot; have hd := abs_le.mp hdiff_a2.le
      have hb1_abs := hbasic_z.2.2.1
      have ha0_o_le := hbasic_z.1
      have hsB_a2o : 200 * sB * |a2Edge (E (fun j => B_int j (z j)) true) (E (fun j => B_int j (top_i j)) true)| ≤
          M2Box hm E B_int / 2000 := by
        rw [mul_assoc]; have h := mul_le_mul hsB_small hb1_abs (abs_nonneg _) (by norm_num); linarith only [h]
      have hsB_a2r : 200 * sB * |a2Edge (E_rot (fun j => B_int j (z j)) true) (E_rot (fun j => B_int j (top_i j)) true)| ≤
          M2Box hm E B_int / 500 := by
        rw [mul_assoc]; have h := mul_le_mul hsB_small ha2_r_abs (abs_nonneg _) (by norm_num); linarith only [h]
      have hsB_sqo : 10000 * sB * sqrtU T (a0Edge (E (fun j => B_int j (z j)) true) (E (fun j => B_int j (top_i j)) true) *
          (max 0 (a2Edge (E (fun j => B_int j (z j)) true) (E (fun j => B_int j (top_i j)) true)) +
            sqrtU T (a0Edge (E (fun j => B_int j (z j)) true) (E (fun j => B_int j (top_i j)) true) *
              a4Edge (E (fun j => B_int j (z j)) true) (E (fun j => B_int j (top_i j)) true)))) ≤
          M2Box hm E B_int / 10 := by
        rw [mul_assoc]; have h := mul_le_mul hsB_small hsq_orig (sqrtU_nonneg _ _) (by norm_num); linarith only [h]
      have hsB_sqr : 10000 * sB * sqrtU T (a0Edge (E_rot (fun j => B_int j (z j)) true) (E_rot (fun j => B_int j (top_i j)) true) *
          (max 0 (a2Edge (E_rot (fun j => B_int j (z j)) true) (E_rot (fun j => B_int j (top_i j)) true)) +
            sqrtU T (a0Edge (E_rot (fun j => B_int j (z j)) true) (E_rot (fun j => B_int j (top_i j)) true) *
              a4Edge (E_rot (fun j => B_int j (z j)) true) (E_rot (fun j => B_int j (top_i j)) true)))) ≤
          M2Box hm E B_int / 10 := by
        rw [mul_assoc]; have h := mul_le_mul hsB_small hsq_rot (sqrtU_nonneg _ _) (by norm_num); linarith only [h]
      rw [abs_le]
      change -(M2Box hm E B_int / 4) ≤ _ ∧ _ ≤ M2Box hm E B_int / 4
      dsimp only [boxNorthNorm]
      dsimp only [top_i] at ho hr hd ha0_o_le ha0_r_le hsB_a2o hsB_a2r hsB_sqo hsB_sqr
      constructor <;> linarith only [ho.1, ho.2, hr.1, hr.2, hd.1, hd.2,
        ha0_o_le, ha0_r_le, hA0_lt, hA0r_lt, hsB_a2o, hsB_a2r, hsB_sqo, hsB_sqr, hM2_pos,
        A0Box_nonneg hm hmono B_int hB_int, sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int)]
    have hM2_rot_range : (1 / 2 : T.carrier) * M2Box hm E B_int ≤ M2Box hm E_rot B_int ∧
        M2Box hm E_rot B_int ≤ 2 * M2Box hm E B_int := by
      constructor
      · obtain ⟨z_s, _, hmax_eq⟩ := Finset.exists_mem_eq_sup'
          (Finset.univ_nonempty_iff.mpr ⟨fun _ => ⟨0, by omega⟩⟩)
          (fun z : Fin 3 → Fin m_box => max 0 (boxNorthNorm hm E B_int z).dualCoeff2)
        have h1 : M2Box hm E B_int = max 0 (boxNorthNorm hm E B_int z_s).dualCoeff2 := hmax_eq
        have hpos : 0 < (boxNorthNorm hm E B_int z_s).dualCoeff2 := by
          by_contra hle; push Not at hle; rw [max_eq_left hle] at h1; linarith
        rw [max_eq_right hpos.le] at h1
        have hdiff := (abs_le.mp (hvertex_diff z_s)).1
        have hle := le_M2Box hm E_rot B_int z_s
        have hmax := le_max_right (0 : T.carrier) (boxNorthNorm hm E_rot B_int z_s).dualCoeff2
        linarith only [h1, hdiff, hle, hmax, hM2_pos]
      · refine Finset.sup'_le _ _ fun z _ => max_le (by linarith only [hM2_pos]) ?_
        have hdiff := (abs_le.mp (hvertex_diff z)).2
        have hle := le_M2Box hm E B_int z
        have hmax := le_max_right (0 : T.carrier) (boxNorthNorm hm E B_int z).dualCoeff2
        linarith only [hdiff, hle, hmax, hM2_pos]
    have hM2_rot_pos : 0 < M2Box hm E_rot B_int := by linarith only [hM2_rot_range.1, hM2_pos]
    have hdom_rot : IsLittleO (A0Box hm E_rot B_int + sqrtU T (a4Box hm E_rot B_int * A0Box hm E_rot B_int)) (M2Box hm E_rot B_int) := by
      rw [isLittleO_pos_iff (add_nonneg (A0Box_nonneg hm hmono_rot B_int hB_int) (sqrtU_nonneg _ _)) hM2_rot_pos]
      intro C hC
      have h1 := (isLittleO_pos_iff (A0Box_nonneg hm hmono_rot B_int hB_int) hM2_pos).mp hA0_rot_o (4 * C) (by positivity)
      have h2 := (isLittleO_pos_iff (sqrtU_nonneg _ _) hM2_pos).mp ha4A0_rot_o (4 * C) (by positivity)
      rw [map_mul, map_ofNat] at h1 h2
      have hC_pos : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
      nlinarith only [h1, h2, hM2_rot_range.1, hC_pos]
    -- Witness transfer: rotate back by `-cStar`!
    refine ⟨hM2_rot_range, hM2_rot_pos, hdom_rot, off, hoff, fun y z hy hz u_r hu_r hsep_r => ?_⟩
    -- Unrotated witness `u = rot(-cStar) u_r`
    set u : T.carrier × T.carrier := (cosU T cStar * u_r.1 - sinU T cStar * u_r.2, sinU T cStar * u_r.1 + cosU T cStar * u_r.2)
    have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := by
      have hcs := cosU_sq_add_sinU_sq T cStar
      dsimp only [u]; nlinarith only [hu_r, hcs]
    have hsep_orig : (E z true).supportFn u < (E y false).supportFn u := by
      -- `rotNP e cStar = e.rotate (-cStar)`, whose `supportFn u_r` equals `e.supportFn (rot(cStar) u_r)`!
      -- Wait: `supportTheta_rotNP` says `(rotNP e cStar).supportTheta θ = e.supportTheta (θ + cStar)`!
      obtain ⟨θ, hct, hst⟩ := exists_cosU_sinU T u_r hu_r
      have hu_eq : u = (cosU T (θ + cStar), sinU T (θ + cStar)) := by
        ext
        · dsimp only [u]; rw [cosU_add, hct, hst]; ring
        · dsimp only [u]; rw [sinU_add, hct, hst]; ring
      rw [hu_eq]
      change (E z true).supportTheta (θ + cStar) < (E y false).supportTheta (θ + cStar)
      rw [← rotNP_supportTheta, ← rotNP_supportTheta]
      change (E_rot z true).supportFn (cosU T θ, sinU T θ) < (E_rot y false).supportFn (cosU T θ, sinU T θ)
      rwa [hct, hst]
    obtain ⟨hu_ne, hw_inf, hw_loc⟩ := hwit y z hy hz u hu hsep_orig
    obtain ⟨φ, hφ_inf, hφ_c, hφ_s, hφ_lo, hφ_hi⟩ := witness_angle_of_stereo_inf hu hu_ne hw_inf
    set ψ := φ - cStar
    have hψ_inf : IsInfinitesimal ψ := hφ_inf.sub hc_inf
    have hu_r_eq : u_r = (-sinU T ψ, cosU T ψ) := by
      have h1 : u.1 = -sinU T φ := by rw [← hφ_c, cosU_pi_div_two_add]
      have h2 : u.2 = cosU T φ := by rw [← hφ_s, sinU_pi_div_two_add]
      have hcs := cosU_sq_add_sinU_sq T cStar
      have hs : sinU T ψ = sinU T φ * cosU T cStar - cosU T φ * sinU T cStar := by
        dsimp only [ψ]; rw [sub_eq_add_neg, sinU_add, cosU_neg, sinU_neg]; ring
      have hc : cosU T ψ = cosU T φ * cosU T cStar + sinU T φ * sinU T cStar := by
        dsimp only [ψ]; rw [sub_eq_add_neg, cosU_add, cosU_neg, sinU_neg]; ring
      ext
      · rw [hs]; dsimp only [u] at h1 h2; linear_combination cosU T cStar * h1 + sinU T cStar * h2 - u_r.1 * hcs
      · rw [hc]; dsimp only [u] at h1 h2; linear_combination -sinU T cStar * h1 + cosU T cStar * h2 - u_r.2 * hcs
    have hψ_fifth : |ψ| ≤ (1 / 5 : T.carrier) := by
      have h := (isInfinitesimal_iff_lt.mp hψ_inf) (1 / 5) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; exact h.le
    obtain ⟨hsin_lo, hcos_lo⟩ := sinU_cosU_small_bounds_hq T ψ hψ_fifth
    have hsin_hi : |sinU T ψ| ≤ |ψ| := abs_sinU_le T ψ
    have hu_r_ne : u_r ≠ (0, -1) := by
      intro h; have h2 := congrArg Prod.snd h; rw [hu_r_eq] at h2; dsimp at h2; linarith only [h2, hcos_lo]
    set wr := u_r.1 / (1 + u_r.2)
    have hden_pos : 0 < 1 + u_r.2 := by rw [hu_r_eq]; dsimp; linarith only [hcos_lo]
    have hwr_b : (1 / 3 : T.carrier) * |ψ| ≤ |wr| ∧ |wr| ≤ |ψ| := by
      have hwr_eq : wr = -sinU T ψ / (1 + cosU T ψ) := by dsimp only [wr]; rw [hu_r_eq]
      have h1pc_pos : (0 : T.carrier) < 1 + cosU T ψ := by linarith only [hcos_lo]
      rw [hwr_eq, abs_div, abs_neg, abs_of_pos h1pc_pos, le_div_iff₀ h1pc_pos, div_le_iff₀ h1pc_pos]
      have hcos_le1 : cosU T ψ ≤ 1 := by nlinarith only [cosU_sq_add_sinU_sq T ψ, sq_nonneg (sinU T ψ)]
      constructor <;> nlinarith only [hsin_lo, hsin_hi, hcos_lo, hcos_le1, abs_nonneg ψ]
    have hwr_inf : IsInfinitesimal wr := hψ_inf.of_abs_le hwr_b.2
    refine ⟨hu_r_ne, hwr_inf, ?_⟩
    -- Prove `IsLittleO (a4Box_rot * wr^2) M2Box_rot` (works for ALL `wr`, including `wr = 0`!)
    rw [isLittleO_pos_iff (mul_nonneg (a4Box_nonneg hm hmono_rot B_int hB_int) (sq_nonneg wr)) hM2_rot_pos]
    intro C hC
    have hC_pos : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
    have hwr2 : wr ^ 2 ≤ 2 * φ ^ 2 + 2 * cStar ^ 2 := by
      have h1 : wr ^ 2 ≤ ψ ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg wr) hwr_b.2 2
        rwa [sq_abs, sq_abs] at this
      have h2 : ψ ^ 2 ≤ 2 * φ ^ 2 + 2 * cStar ^ 2 := by
        dsimp only [ψ]; nlinarith only [sq_nonneg (φ + cStar)]
      linarith only [h1, h2]
    have hφ2_le : φ ^ 2 ≤ 9 * (u.1 / (1 + u.2)) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg φ) hφ_hi 2
      rw [mul_pow, sq_abs, sq_abs] at h; linarith only [h]
    have ha4_nn := a4Box_nonneg hm hmono B_int hB_int
    have h1 : a4Box hm E_rot B_int * wr ^ 2 ≤
        126 * (a4Box hm E B_int * (u.1 / (1 + u.2)) ^ 2) +
        14 * (a4Box hm E B_int * cStar ^ 2) +
        600 * M2Box hm E B_int * cStar ^ 2 * wr ^ 2 := by
      have hm1 := mul_le_mul_of_nonneg_right ha4_rot_le (sq_nonneg wr)
      have hm2 := mul_le_mul_of_nonneg_left hwr2 (show 0 ≤ 7 * a4Box hm E B_int by linarith only [ha4_nn])
      have hm3 := mul_le_mul_of_nonneg_left hφ2_le (show 0 ≤ 14 * a4Box hm E B_int by linarith only [ha4_nn])
      linarith only [hm1, hm2, hm3,
        show (7 * a4Box hm E B_int + 600 * M2Box hm E B_int * cStar ^ 2) * wr ^ 2 =
          7 * a4Box hm E B_int * wr ^ 2 + 600 * M2Box hm E B_int * cStar ^ 2 * wr ^ 2 by ring,
        show 7 * a4Box hm E B_int * (2 * φ ^ 2 + 2 * cStar ^ 2) =
          14 * a4Box hm E B_int * φ ^ 2 + 14 * (a4Box hm E B_int * cStar ^ 2) by ring,
        show 14 * a4Box hm E B_int * (9 * (u.1 / (1 + u.2)) ^ 2) =
          126 * (a4Box hm E B_int * (u.1 / (1 + u.2)) ^ 2) by ring]
    have hw_b := (isLittleO_pos_iff (mul_nonneg ha4_nn (sq_nonneg _)) hM2_pos).mp hw_loc (1000 * C) (by positivity)
    have hc_b := (isLittleO_pos_iff (mul_nonneg ha4_nn (sq_nonneg cStar)) hM2_pos).mp htr (1000 * C) (by positivity)
    rw [map_mul, map_ofNat] at hw_b hc_b
    have hcw_b : 600 * ofReal T C * cStar ^ 2 * wr ^ 2 ≤ 1 / 6 := by
      have h1' := (isInfinitesimal_iff_lt.mp hc_inf) (1 / (100 * max C 1)) (by positivity)
      have h2' := (isInfinitesimal_iff_lt.mp hwr_inf) 1 zero_lt_one
      rw [map_one] at h2'
      have hsq1 := pow_le_pow_left₀ (abs_nonneg cStar) h1'.le 2
      have hsq2 := pow_le_pow_left₀ (abs_nonneg wr) h2'.le 2
      rw [sq_abs] at hsq1 hsq2; simp only [map_div₀, map_one, map_mul, map_ofNat] at hsq1
      have hR : 600 * C * (1 / (100 * max C 1)) ^ 2 ≤ 1 / 6 := by
        have := le_max_left C 1; have := le_max_right C 1
        rw [div_pow, one_pow, mul_div_assoc', mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have hT := (ofReal_le_iff T).mpr hR; simp only [map_mul, map_pow, map_div₀, map_one, map_ofNat] at hT
      have hstep : 600 * ofReal T C * cStar ^ 2 ≤ 1 / 6 := by nlinarith only [hsq1, hT, hC_pos]
      nlinarith only [hstep, hsq2, sq_nonneg wr, hC_pos, sq_nonneg cStar]
    have hmul := mul_le_mul_of_nonneg_left h1 hC_pos.le
    have hstep3 : ofReal T C * (600 * M2Box hm E B_int * cStar ^ 2 * wr ^ 2) ≤ (1 / 6 : T.carrier) * M2Box hm E B_int := by
      have heq : ofReal T C * (600 * M2Box hm E B_int * cStar ^ 2 * wr ^ 2) =
          (600 * ofReal T C * cStar ^ 2 * wr ^ 2) * M2Box hm E B_int := by ring
      rw [heq]; nlinarith only [hcw_b, hM2_pos]
    linarith only [hmul, hw_b, hc_b, hstep3, hM2_rot_range.1, hM2_pos,
      show ofReal T C * (126 * (a4Box hm E B_int * (u.1 / (1 + u.2)) ^ 2) +
        14 * (a4Box hm E B_int * cStar ^ 2) + 600 * M2Box hm E B_int * cStar ^ 2 * wr ^ 2) =
        (126 / 1000 : T.carrier) * (1000 * ofReal T C * (a4Box hm E B_int * (u.1 / (1 + u.2)) ^ 2)) +
        (14 / 1000 : T.carrier) * (1000 * ofReal T C * (a4Box hm E B_int * cStar ^ 2)) +
        ofReal T C * (600 * M2Box hm E B_int * cStar ^ 2 * wr ^ 2) by ring]
  exact ⟨⟨hHQ.hm_box, hord_rot, hdisk_rot, ⟨sB, hsB0, hsB_inf, hnd_rot⟩, fun B hB => (hbox_all B hB).2⟩,
    fun B hB => (hbox_all B hB).1, hinv2⟩

/-! ### Part 3: Retained-Edge Pinning Claim `(eq:pin4)` (Shrink & Grow) -/

set_option maxHeartbeats 1200000 in
/-- Retained-Edge Pinning Claim `(eq:pin4)` (Section 4.2 Step 3), working uniformly for
Pass 1 (`c_off = 0`) and Pass 2 (`c_off = c_*`) in both Shrink (`isGrow = false`) and Grow (`isGrow = true`). -/
theorem hquad_retained_edge_pinning {T : UltraTree} {m_box M₂ M_cur : ℕ}
    {E₂ : (Fin 3 → Fin M₂) → Bool → ShapeEllipseU T}
    (hHQ₂ : IsHQuad T m_box M₂ E₂)
    {C₁ : ℝ} {isGrow : Bool} (hC₁ : 10 ^ 8 - 1 ≤ C₁)
    (emb : Fin 3 → Fin M_cur → Fin M₂) (hemb : ∀ j, StrictMono (emb j))
    (hmargin_lo : ∀ j (i : Fin M_cur), m_box + 2 ≤ (emb j i).1)
    (hmargin_hi : ∀ j (i : Fin M_cur), (emb j i).1 + m_box + 2 < M₂)
    (c_off : T.carrier)
    (hHQ_cur : IsHQuad T m_box M_cur (fun x a => rotNP (E₂ (fun j => emb j (x j)) a) c_off))
    (hlex0_cur : IsLexFactor T M_cur (fun x => (rotNP (E₂ (fun j => emb j (x j)) true) c_off).supportFn (0, 1)) 0 1 C₁ isGrow)
    -- Original rotated edge `e_cur(v)` for each `v ∈ S'` with its quadratic minimizer `c_q(v)`
    (c_q : (Fin 3 → Fin M_cur) → T.carrier)
    (hcur_orig : ∀ v : Fin 3 → Fin M_cur,
      let u := fun j => emb j (v j)
      let A := rotNP (E₂ (eOrigLo 0 isGrow u (by change 1 ≤ (u 0).1; dsimp only [u]; have := hmargin_lo 0 (v 0); omega)) true) c_off
      let B := rotNP (E₂ (eOrigHi 0 isGrow u (by change (u 0).1 + 1 < _; dsimp only [u]; have := hmargin_hi 0 (v 0); omega)) true) c_off
      let ρ := sqrtU T (a2Edge A B / supportMaxDiff A B)
      0 < a2Edge A B ∧
      a0Edge A B * supportMaxDiff A B ≤ (1 / 10 ^ 10 : T.carrier) * a2Edge A B ^ 2 ∧
      npDiff1 A B (c_q v) = 0 ∧ |c_q v| < ρ / 1000)
    -- Retained `S'`-unit `x₀`-edge `E_ret(u)` has `a₂` within `[99/100, 101/100]` of `e_cur(u)` AND obeys `a0 * Δ ≤ 10⁻¹⁰ a2²`
    (hret_edge : ∀ (v : Fin 3 → Fin M_cur) (hv : if isGrow then 1 ≤ (v 0).1 else (v 0).1 + 1 < M_cur),
      let E_cur : (Fin 3 → Fin M_cur) → Bool → ShapeEllipseU T := fun x a => rotNP (E₂ (fun j => emb j (x j)) a) c_off
      let r_lo : Fin 3 → Fin M_cur := if hG : isGrow then Function.update v 0 ⟨(v 0).1 - 1, by simp [hG] at hv; omega⟩ else v
      let r_hi : Fin 3 → Fin M_cur := if hG : isGrow then v else Function.update v 0 ⟨(v 0).1 + 1, by simp [hG] at hv; exact hv⟩
      let u := fun j => emb j (v j)
      let A := rotNP (E₂ (eOrigLo 0 isGrow u (by change 1 ≤ (u 0).1; dsimp only [u]; have := hmargin_lo 0 (v 0); omega)) true) c_off
      let B := rotNP (E₂ (eOrigHi 0 isGrow u (by change (u 0).1 + 1 < _; dsimp only [u]; have := hmargin_hi 0 (v 0); omega)) true) c_off
      (99 / 100 : T.carrier) * a2Edge A B ≤ a2Edge (E_cur r_lo true) (E_cur r_hi true) ∧
      a2Edge (E_cur r_lo true) (E_cur r_hi true) ≤ (101 / 100 : T.carrier) * a2Edge A B ∧
      a0Edge (E_cur r_lo true) (E_cur r_hi true) * supportMaxDiff (E_cur r_lo true) (E_cur r_hi true) ≤
        (1 / 10 ^ 10 : T.carrier) * a2Edge (E_cur r_lo true) (E_cur r_hi true) ^ 2)
    -- `B_sup` and `s₀` separated by `≥ 3` slices on the dominant side
    (B_sup : Fin 3 → Fin (m_box + 2) → Fin M_cur) (hB_sup : ∀ j, StrictMono (B_sup j))
    (s₀ : ℕ)
    (hs₀ : if isGrow
      then (B_sup 0 ⟨m_box, by have := hHQ₂.hm_box; have := mCoreHQ_ge_25; omega⟩).1 + 4 ≤ s₀ ∧ s₀ + 5 < M_cur
      else s₀ + 8 ≤ (B_sup 0 ⟨1, by have := hHQ₂.hm_box; have := mCoreHQ_ge_25; omega⟩).1)
    -- Curvature separation `M2Box_cur(B_sup_int) ≤ 10⁻²¹ * a2(e_cur(v))` for every `v` with `v 0 ∈ [s₀, s₀ + 5]`
    (hM2_sep21 : ∀ v : Fin 3 → Fin M_cur, s₀ ≤ (v 0).1 → (v 0).1 ≤ s₀ + 5 →
      let hm : 1 ≤ m_box := by have := hHQ₂.hm_box; have := mCoreHQ_ge_25; omega
      let E_cur : (Fin 3 → Fin M_cur) → Bool → ShapeEllipseU T := fun x a => rotNP (E₂ (fun j => emb j (x j)) a) c_off
      let B_sup_int : Fin 3 → Fin m_box → Fin M_cur := fun j i => B_sup j ⟨i.1 + 1, by omega⟩
      let u := fun j => emb j (v j)
      let A := rotNP (E₂ (eOrigLo 0 isGrow u (by change 1 ≤ (u 0).1; dsimp only [u]; have := hmargin_lo 0 (v 0); omega)) true) c_off
      let B := rotNP (E₂ (eOrigHi 0 isGrow u (by change (u 0).1 + 1 < _; dsimp only [u]; have := hmargin_hi 0 (v 0); omega)) true) c_off
      M2Box hm E_cur B_sup_int ≤ (1 / 10 ^ 21 : T.carrier) * a2Edge A B)
    -- Box capture on `B_sup` (for `c_ρ = 0`)
    (hM2_cap : let hm : 1 ≤ m_box := by have := hHQ₂.hm_box; have := mCoreHQ_ge_25; omega
      let E_cur : (Fin 3 → Fin M_cur) → Bool → ShapeEllipseU T := fun x a => rotNP (E₂ (fun j => emb j (x j)) a) c_off
      let B_sup_int : Fin 3 → Fin m_box → Fin M_cur := fun j i => B_sup j ⟨i.1 + 1, by omega⟩
      ∃ xs : Fin 3 → Fin M_cur,
        let us := fun j => emb j (xs j)
        let As := rotNP (E₂ (eOrigLo 0 isGrow us (by change 1 ≤ (us 0).1; dsimp only [us]; have := hmargin_lo 0 (xs 0); omega)) true) c_off
        let Bs := rotNP (E₂ (eOrigHi 0 isGrow us (by change (us 0).1 + 1 < _; dsimp only [us]; have := hmargin_hi 0 (xs 0); omega)) true) c_off
        (E_cur (fun j => B_sup_int j ⟨0, by omega⟩) true).toSet ⊆ As.toSet ∧
        Bs.toSet ⊆ (E_cur (fun j => B_sup_int j ⟨m_box - 1, by omega⟩) true).toSet ∧
        M2Box hm E_cur B_sup_int ≤ 40 * a2Edge As Bs)
    -- Ratio grid `c_ρ` on `ρ_Δ(e_cur(v))`
    (c_ρ : Fin 3 → Int) (hc_ρ : ∀ j, c_ρ j = -1 ∨ c_ρ j = 0 ∨ c_ρ j = 1)
    (hK_pair : ∀ (j : Fin 3) (x y : Fin 3 → Fin M_cur),
      (∀ i, i ≠ j → x i = y i) → x j < y j →
      let r := fun v : Fin 3 → Fin M_cur =>
        let u := fun i => emb i (v i)
        let A := rotNP (E₂ (eOrigLo 0 isGrow u (by change 1 ≤ (u 0).1; dsimp only [u]; have := hmargin_lo 0 (v 0); omega)) true) c_off
        let B := rotNP (E₂ (eOrigHi 0 isGrow u (by change (u 0).1 + 1 < _; dsimp only [u]; have := hmargin_hi 0 (v 0); omega)) true) c_off
        sqrtU T (a2Edge A B / supportMaxDiff A B)
      (c_ρ j = 1 → (10 ^ 9 : T.carrier) * r x < r y) ∧
      (c_ρ j = -1 → (10 ^ 9 : T.carrier) * r y < r x) ∧
      (c_ρ j = 0 → r x ≤ (2 * 10 ^ 10 : T.carrier) * r y ∧ r y ≤ (2 * 10 ^ 10 : T.carrier) * r x)) :
    let hm : 1 ≤ m_box := by have := hHQ₂.hm_box; have := mCoreHQ_ge_25; omega
    let E_cur : (Fin 3 → Fin M_cur) → Bool → ShapeEllipseU T := fun x a => rotNP (E₂ (fun j => emb j (x j)) a) c_off
    let B_sup_int : Fin 3 → Fin m_box → Fin M_cur := fun j i => B_sup j ⟨i.1 + 1, by omega⟩
    ∃ (V : Fin 3 → Fin 6 → Fin M_cur) (ψ_star : T.carrier),
      (∀ j, StrictMono (V j)) ∧
      (∀ a : Fin 6, (V 0 a).1 = s₀ + a.1) ∧
      (∀ (j : Fin 3) (a : Fin 6), j ≠ 0 →
        (B_sup j ⟨1, by omega⟩).1 ≤ (V j a).1 ∧ (V j a).1 ≤ (B_sup j ⟨m_box, by omega⟩).1) ∧
      ψ_star ≠ 0 ∧ IsInfinitesimal ψ_star ∧
      IsLittleO (a4Box hm E_cur B_sup_int * ψ_star ^ 2) (M2Box hm E_cur B_sup_int) ∧
      ∀ (a : Fin 3 → Fin 6),
        (a = ![2, 2, 2] ∨ a = ![4, 2, 2] ∨ a = ![2, 4, 2] ∨ a = ![2, 2, 4]) →
        let v := fun j => V j (a j)
        let u := fun j => emb j (v j)
        let A := rotNP (E₂ (eOrigLo 0 isGrow u (by change 1 ≤ (u 0).1; dsimp only [u]; have := hmargin_lo 0 (v 0); omega)) true) c_off
        let B := rotNP (E₂ (eOrigHi 0 isGrow u (by change (u 0).1 + 1 < _; dsimp only [u]; have := hmargin_hi 0 (v 0); omega)) true) c_off
        |ψ_star| < (1 / 10 ^ 6 : T.carrier) * sqrtU T (a2Edge A B / supportMaxDiff A B) ∧
        |c_q v - ψ_star| < (1 / 10 ^ 4 : T.carrier) * |ψ_star| := by
  have hm25 : 25 ≤ m_box := le_trans mCoreHQ_ge_25 hHQ₂.hm_box
  have hm : 1 ≤ m_box := by omega
  set E_cur : (Fin 3 → Fin M_cur) → Bool → ShapeEllipseU T := fun x a => rotNP (E₂ (fun j => emb j (x j)) a) c_off
  set B_sup_int : Fin 3 → Fin m_box → Fin M_cur := fun j i => B_sup j ⟨i.1 + 1, by omega⟩
  have hB_sup_int : ∀ j, StrictMono (B_sup_int j) := fun j a b hab => hB_sup j (by simp only [Fin.lt_def] at hab ⊢; omega)
  obtain ⟨hM2_sup_pos, hdom_sup, off_sup, hoff_sup, hwit_sup⟩ := hHQ_cur.box_cond B_sup hB_sup
  obtain ⟨sB, hsB0, hsB_inf, hnd_cur⟩ := hHQ_cur.has_sliceB_nearDisk
  have hsB_small : sB ≤ (1 / 100000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num)
    rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h; exact h.le
  have hmono_cur : ∀ u v, u ≤ v → (E_cur u true).toSet ⊆ (E_cur v true).toSet := fun u v huv =>
    (hHQ_cur.order_emb u v true true).mp ⟨huv, Or.inr rfl⟩
  have hmono₂ : ∀ u v, u ≤ v → (E₂ u true).toSet ⊆ (E₂ v true).toSet := fun u v huv =>
    (hHQ₂.order_emb u v true true).mp ⟨huv, Or.inr rfl⟩
  have hc_lt : ∀ j (r : ℕ), r < 25 → off_sup j + r + 1 < m_box + 2 := fun j r hr => by
    have := hoff_sup j; have := mCoreHQ_ge_25; omega
  let core (j : Fin 3) (r : ℕ) (hr : r < 25) : Fin M_cur := B_sup j ⟨off_sup j + r + 1, hc_lt j r hr⟩
  have hcore_in : ∀ j (r : ℕ) (hr : r < 25), (B_sup j ⟨1, by omega⟩).1 ≤ (core j r hr).1 ∧
      (core j r hr).1 ≤ (B_sup j ⟨m_box, by omega⟩).1 := fun j r hr => by
    have := hoff_sup j; have := mCoreHQ_ge_25
    constructor
    · exact (hB_sup j).monotone (by simp [Fin.le_def])
    · exact (hB_sup j).monotone (by simp [Fin.le_def]; omega)
  have hs₀_lt : s₀ + 5 < M_cur := by
    cases hG : isGrow <;> simp only [hG, Bool.false_eq_true, ↓reduceIte] at hs₀
    · have := (B_sup 0 ⟨1, by omega⟩).2; omega
    · exact hs₀.2
  -- Define `V`, `y`, `z`, `zN_lo`, `zN_hi`, `P_lo`, `P_hi` in both Shrink & Grow!
  let V : Fin 3 → Fin 6 → Fin M_cur := fun j t => match j with
    | 0 => ⟨s₀ + t.1, by omega⟩
    | 1 => core 1 (if isGrow then t.1 else t.1 + 1) (by cases isGrow <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
    | 2 => core 2 (if isGrow then t.1 else t.1 + 1) (by cases isGrow <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
  have hV_mono : ∀ j, StrictMono (V j) := fun j a b hab => by
    fin_cases j
    · simp only [V, Fin.lt_def]; exact Nat.add_lt_add_left hab _
    · apply hB_sup 1; cases isGrow <;> simp only [Bool.false_eq_true, ↓reduceIte, Fin.lt_def] <;> omega
    · apply hB_sup 2; cases isGrow <;> simp only [Bool.false_eq_true, ↓reduceIte, Fin.lt_def] <;> omega
  have hV_trans : ∀ (j : Fin 3) (a : Fin 6), j ≠ 0 →
      (B_sup j ⟨1, by omega⟩).1 ≤ (V j a).1 ∧ (V j a).1 ≤ (B_sup j ⟨m_box, by omega⟩).1 := fun j a hj => by
    fin_cases j
    · exact absurd rfl hj
    · exact hcore_in 1 (if isGrow then a.1 else a.1 + 1) (by cases isGrow <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
    · exact hcore_in 2 (if isGrow then a.1 else a.1 + 1) (by cases isGrow <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
  -- Construct `(y, z, zN_lo, zN_hi, P_lo, P_hi)` unifying Shrink & Grow!
  let y : Fin 3 → Fin M_cur := if isGrow
    then ![core 0 0 (by omega), core 1 6 (by omega), core 2 6 (by omega)]
    else ![⟨s₀, by omega⟩, core 1 1 (by omega), core 2 1 (by omega)]
  let z : Fin 3 → Fin M_cur := if isGrow
    then ![⟨s₀ + 5, by omega⟩, core 1 5 (by omega), core 2 5 (by omega)]
    else ![core 0 0 (by omega), core 1 0 (by omega), core 2 0 (by omega)]
  let zN_lo : Fin 3 → Fin m_box := if isGrow
    then ![⟨off_sup 0, by have := hoff_sup 0; have := mCoreHQ_ge_25; omega⟩,
           ⟨off_sup 1, by have := hoff_sup 1; have := mCoreHQ_ge_25; omega⟩,
           ⟨off_sup 2, by have := hoff_sup 2; have := mCoreHQ_ge_25; omega⟩]
    else ![⟨off_sup 0, by have := hoff_sup 0; have := mCoreHQ_ge_25; omega⟩,
           ⟨off_sup 1, by have := hoff_sup 1; have := mCoreHQ_ge_25; omega⟩,
           ⟨off_sup 2, by have := hoff_sup 2; have := mCoreHQ_ge_25; omega⟩]
  let zN_hi : Fin 3 → Fin m_box :=
    ![⟨off_sup 0, by have := hoff_sup 0; have := mCoreHQ_ge_25; omega⟩,
      ⟨off_sup 1 + 6, by have := hoff_sup 1; have := mCoreHQ_ge_25; omega⟩,
      ⟨off_sup 2 + 6, by have := hoff_sup 2; have := mCoreHQ_ge_25; omega⟩]
  let P_lo : Fin 3 → Fin M_cur := if isGrow
    then ![core 0 0 (by omega), core 1 0 (by omega), core 2 0 (by omega)]
    else ![⟨s₀, by omega⟩, core 1 1 (by omega), core 2 1 (by omega)]
  let P_hi : Fin 3 → Fin M_cur := if isGrow
    then ![⟨s₀ + 5, by omega⟩, core 1 5 (by omega), core 2 5 (by omega)]
    else ![core 0 0 (by omega), core 1 6 (by omega), core 2 6 (by omega)]
  have hnot : ¬(y ≤ z) := by
    intro hle; have h1 := hle 1
    cases hG : isGrow <;> simp only [y, z, hG, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_one, Matrix.head_cons] at h1
    · have hlt : core 1 0 (by omega) < core 1 1 (by omega) := hB_sup 1 (by simp only [Fin.lt_def]; omega)
      exact not_lt_of_ge h1 hlt
    · have hlt : core 1 5 (by omega) < core 1 6 (by omega) := hB_sup 1 (by simp only [Fin.lt_def]; omega)
      exact not_lt_of_ge h1 hlt
  -- Obtain witness `u_w` of `E_cur(y, A) ⊈ E_cur(z, B)` locked to `B_sup_core`!
  have hnsub : ¬((E_cur y false).toSet ⊆ (E_cur z true).toSet) := fun h => hnot ((hHQ_cur.order_emb y z false true).mpr h).1
  rw [subset_iff_supportTheta_le] at hnsub; push Not at hnsub
  rcases hnsub with ⟨θw, hθw⟩
  set uw := (cosU T θw, sinU T θw)
  have huw : uw.1 ^ 2 + uw.2 ^ 2 = 1 := cosU_sq_add_sinU_sq T θw
  have hsep_w : (E_cur z true).supportFn uw < (E_cur y false).supportFn uw := hθw
  have hy_sup : ∀ j, y j ≤ B_sup j ⟨off_sup j + (mCoreHQ - 1) + 1, by have := hoff_sup j; have := mCoreHQ_ge_25; omega⟩ := by
    intro j; cases hG : isGrow <;> simp only [hG, Bool.false_eq_true, ↓reduceIte] at hs₀ <;> fin_cases j <;> simp [y, hG, core]
    · have h1 : s₀ ≤ (B_sup 0 ⟨1, by omega⟩).1 := by omega
      have h2 := (hB_sup 0).monotone (show (⟨1, by omega⟩ : Fin (m_box + 2)) ≤ ⟨off_sup 0 + (mCoreHQ - 1) + 1, by have := hoff_sup 0; have := mCoreHQ_ge_25; omega⟩ by simp [Fin.le_def])
      exact le_trans h1 h2
    · exact (hB_sup 1).monotone (by simp [Fin.le_def]; have := mCoreHQ_ge_25; omega)
    · exact (hB_sup 2).monotone (by simp [Fin.le_def]; have := mCoreHQ_ge_25; omega)
    · exact (hB_sup 0).monotone (by simp [Fin.le_def])
    · exact (hB_sup 1).monotone (by simp [Fin.le_def]; have := mCoreHQ_ge_25; omega)
    · exact (hB_sup 2).monotone (by simp [Fin.le_def]; have := mCoreHQ_ge_25; omega)
  have hz_sup : ∃ z' : Fin 3 → Fin mCoreHQ, ∀ j, B_sup j ⟨off_sup j + (z' j).1 + 1, by have := hoff_sup j; have := (z' j).2; omega⟩ ≤ z j := by
    cases hG : isGrow <;> simp only [hG, Bool.false_eq_true, ↓reduceIte] at hs₀
    · refine ⟨fun _ => ⟨0, by have := mCoreHQ_ge_25; omega⟩, fun j => ?_⟩
      fin_cases j <;> simp [z, hG, core]
    · refine ⟨![⟨24, by have := mCoreHQ_ge_25; omega⟩, ⟨5, by have := mCoreHQ_ge_25; omega⟩, ⟨5, by have := mCoreHQ_ge_25; omega⟩], fun j => ?_⟩
      fin_cases j <;> simp [z, hG, core]
      have h1 : (B_sup 0 ⟨off_sup 0 + 24 + 1, by have := hoff_sup 0; have := mCoreHQ_ge_25; omega⟩).1 ≤ (B_sup 0 ⟨m_box, by omega⟩).1 :=
        (hB_sup 0).monotone (show (⟨off_sup 0 + 24 + 1, by have := hoff_sup 0; have := mCoreHQ_ge_25; omega⟩ : Fin (m_box + 2)) ≤ ⟨m_box, by omega⟩ by
          have := hoff_sup 0; have := mCoreHQ_ge_25; simp [Fin.le_def]; omega)
      change (B_sup 0 ⟨off_sup 0 + 24 + 1, _⟩).1 ≤ s₀ + 5; omega
  obtain ⟨huw_ne, hww_inf, hww_loc⟩ := hwit_sup y z hy_sup hz_sup uw huw hsep_w
  obtain ⟨ψ_star, hψ_inf, hψ_c, hψ_s, _, hψ_hi⟩ := witness_angle_of_stereo_inf huw huw_ne hww_inf
  have hψ_loc : IsLittleO (a4Box hm E_cur B_sup_int * ψ_star ^ 2) (M2Box hm E_cur B_sup_int) := by
    set w := uw.1 / (1 + uw.2)
    have ha4_nn := a4Box_nonneg hm hmono_cur B_sup_int hB_sup_int
    rw [isLittleO_pos_iff (mul_nonneg ha4_nn (sq_nonneg ψ_star)) hM2_sup_pos]
    intro C hC
    have h1 := (isLittleO_pos_iff (mul_nonneg ha4_nn (sq_nonneg w)) hM2_sup_pos).mp hww_loc (9 * C) (by positivity)
    have h2 : ψ_star ^ 2 ≤ 9 * w ^ 2 := by have h := pow_le_pow_left₀ (abs_nonneg ψ_star) hψ_hi 2; rw [mul_pow, sq_abs, sq_abs] at h; linarith only [h]
    have hC_nn : 0 ≤ ofReal T C := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hC.le
    rw [map_mul, map_ofNat] at h1
    have hm1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 ha4_nn) hC_nn
    linarith only [hm1, h1]
  -- Fundamental witness inequality: `npDiff P_wide ψ_star < npDiff N ψ_star`
  have hPN_lt : npDiff (E_cur P_lo true) (E_cur P_hi true) ψ_star <
      npDiff (E_cur (fun j => B_sup_int j (zN_lo j)) true) (E_cur (fun j => B_sup_int j (zN_hi j)) true) ψ_star := by
    have hzy_neg : (E_cur z true).supportTheta (piU T / 2 + ψ_star) - (E_cur y true).supportTheta (piU T / 2 + ψ_star) < 0 := by
      have hAB := (subset_iff_supportTheta_le T (E_cur y false) (E_cur y true)).mp
        ((hHQ_cur.order_emb y y false true).mp ⟨le_rfl, Or.inl rfl⟩) (piU T / 2 + ψ_star)
      have heq_z : (E_cur z true).supportTheta (piU T / 2 + ψ_star) = (E_cur z true).supportFn uw := by
        unfold supportTheta; rw [hψ_c, hψ_s]
      have heq_y : (E_cur y false).supportTheta (piU T / 2 + ψ_star) = (E_cur y false).supportFn uw := by
        unfold supportTheta; rw [hψ_c, hψ_s]
      linarith only [hsep_w, hAB, heq_z, heq_y]
    have hN_lo : (fun j => B_sup_int j (zN_lo j)) = ![core 0 0 (by omega), core 1 0 (by omega), core 2 0 (by omega)] := by
      ext j; cases isGrow <;> fin_cases j <;> simp [B_sup_int, zN_lo, core]
    have hN_hi : (fun j => B_sup_int j (zN_hi j)) = ![core 0 0 (by omega), core 1 6 (by omega), core 2 6 (by omega)] := by
      ext j; fin_cases j <;> simp [B_sup_int, zN_hi, core]
    rw [hN_lo, hN_hi]
    unfold npDiff
    cases hG : isGrow <;> simp only [y, z, P_lo, P_hi, hG, Bool.false_eq_true, ↓reduceIte] at hzy_neg ⊢ <;> linarith only [hzy_neg]
  -- Upper bound on `N(ψ_star)` from `box_edge_quad_upper`: `N(ψ_star) ≤ 2 N(0) + 500 M2Box_cur(B_sup_int) ψ_star²`
  have hN_le : zN_lo ≤ zN_hi := fun j => by cases isGrow <;> fin_cases j <;> simp [zN_lo, zN_hi, Fin.le_def]
  have hN_ub := box_edge_quad_upper hm hB_sup_int hmono_cur hHQ_cur.sliceB_disk hsB0 hsB_inf hnd_cur
    hM2_sup_pos hdom_sup hN_le hψ_inf hψ_loc
  -- Helper: for ANY `a : Fin 3 → Fin 6`, `v = V a` has BOTH `e_cur(v)` AND `E_ret(v)` inside `[P_lo, P_hi]`,
  -- AND `N(0) < 10⁻²³ a0(E_ret(v))`, AND `|ψ_star| > (1/100) √(a0(E_ret(v)) / a2(E_ret(v))) > 0`,
  -- AND `N(ψ_star) < 10⁻¹⁷ a2(e_cur(v)) ψ_star²`!
  have hN_tiny_for_V : ∀ (a : Fin 3 → Fin 6),
      let v := fun j => V j (a j)
      let u := fun j => emb j (v j)
      let A := rotNP (E₂ (eOrigLo 0 isGrow u (by change 1 ≤ (u 0).1; dsimp only [u]; have := hmargin_lo 0 (v 0); omega)) true) c_off
      let B := rotNP (E₂ (eOrigHi 0 isGrow u (by change (u 0).1 + 1 < _; dsimp only [u]; have := hmargin_hi 0 (v 0); omega)) true) c_off
      (E_cur P_lo true).toSet ⊆ A.toSet ∧ A.toSet ⊆ B.toSet ∧ B.toSet ⊆ (E_cur P_hi true).toSet ∧
      ψ_star ≠ 0 ∧
      npDiff (E_cur (fun j => B_sup_int j (zN_lo j)) true) (E_cur (fun j => B_sup_int j (zN_hi j)) true) ψ_star <
        (1 / 10 ^ 17 : T.carrier) * a2Edge A B * ψ_star ^ 2 := by
    intro a
    set v := fun j => V j (a j)
    set u := fun j => emb j (v j)
    set A := rotNP (E₂ (eOrigLo 0 isGrow u (by change 1 ≤ (u 0).1; dsimp only [u]; have := hmargin_lo 0 (v 0); omega)) true) c_off
    set B := rotNP (E₂ (eOrigHi 0 isGrow u (by change (u 0).1 + 1 < _; dsimp only [u]; have := hmargin_hi 0 (v 0); omega)) true) c_off
    have hv_step : if isGrow then 1 ≤ (v 0).1 else (v 0).1 + 1 < M_cur := by
      cases hG : isGrow <;> simp only [hG, Bool.false_eq_true, ↓reduceIte] at hs₀ ⊢
      · have := (B_sup 0 ⟨1, by omega⟩).2; simp [v, V]; omega
      · simp [v, V]; omega
    set r_lo : Fin 3 → Fin M_cur := if hG : isGrow then Function.update v 0 ⟨(v 0).1 - 1, by simp [hG] at hv_step; omega⟩ else v
    set r_hi : Fin 3 → Fin M_cur := if hG : isGrow then v else Function.update v 0 ⟨(v 0).1 + 1, by simp [hG] at hv_step; exact hv_step⟩
    have hr_sand : P_lo ≤ r_lo ∧ r_lo ≤ r_hi ∧ r_hi ≤ P_hi := by
      cases hG : isGrow <;> simp only [hG, Bool.false_eq_true, ↓reduceIte] at hs₀
      · refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
        · fin_cases j
          · simp [P_lo, r_lo, v, V, hG, Fin.le_def]
          · simp only [P_lo, r_lo, v, V, hG, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, Matrix.cons_val_one, Matrix.head_cons]; exact (hB_sup 1).monotone (Fin.le_def.mpr (by dsimp; omega))
          · simp only [P_lo, r_lo, v, V, hG, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; exact (hB_sup 2).monotone (Fin.le_def.mpr (by dsimp; omega))
        · fin_cases j
          · simp [r_lo, r_hi, v, V, hG, Fin.le_def]
          · simp only [r_lo, r_hi, hG, Bool.false_eq_true, ↓reduceDIte, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]; exact le_rfl
          · simp only [r_lo, r_hi, hG, Bool.false_eq_true, ↓reduceDIte, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]; exact le_rfl
        · fin_cases j
          · simp only [r_hi, P_hi, v, V, hG, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, Function.update_self, Matrix.cons_val_zero, Fin.le_def]
            have h1 := (hcore_in 0 0 (by omega)).1; change s₀ + (a 0).1 + 1 ≤ (core 0 0 (by omega)).1; omega
          · simp only [r_hi, P_hi, v, V, hG, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0), Matrix.cons_val_one, Matrix.head_cons]
            exact (hB_sup 1).monotone (Fin.le_def.mpr (by dsimp; omega))
          · simp only [r_hi, P_hi, v, V, hG, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            exact (hB_sup 2).monotone (Fin.le_def.mpr (by dsimp; omega))
      · refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
        · fin_cases j
          · simp only [P_lo, r_lo, v, V, hG, ↓reduceDIte, ↓reduceIte, Function.update_self, Matrix.cons_val_zero, Fin.le_def]
            have h1 := (hcore_in 0 0 (by omega)).2; change (core 0 0 (by omega)).1 ≤ s₀ + (a 0).1 - 1; omega
          · simp only [P_lo, r_lo, v, V, hG, ↓reduceDIte, ↓reduceIte, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0), Matrix.cons_val_one, Matrix.head_cons]
            exact (hB_sup 1).monotone (Fin.le_def.mpr (by dsimp; omega))
          · simp only [P_lo, r_lo, v, V, hG, ↓reduceDIte, ↓reduceIte, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            exact (hB_sup 2).monotone (Fin.le_def.mpr (by dsimp; omega))
        · fin_cases j
          · simp [r_lo, r_hi, v, V, hG, Fin.le_def]
          · simp only [r_lo, r_hi, hG, ↓reduceDIte, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]; exact le_rfl
          · simp only [r_lo, r_hi, hG, ↓reduceDIte, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]; exact le_rfl
        · fin_cases j
          · simp [r_hi, P_hi, v, V, hG, Fin.le_def]; omega
          · simp only [r_hi, P_hi, v, V, hG, ↓reduceDIte, ↓reduceIte, Matrix.cons_val_one, Matrix.head_cons]; exact (hB_sup 1).monotone (Fin.le_def.mpr (by dsimp; omega))
          · simp only [r_hi, P_hi, v, V, hG, ↓reduceDIte, ↓reduceIte, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; exact (hB_sup 2).monotone (Fin.le_def.mpr (by dsimp; omega))
    have hAB_in_ret : (E_cur r_lo true).toSet ⊆ A.toSet ∧ A.toSet ⊆ B.toSet ∧ B.toSet ⊆ (E_cur r_hi true).toSet := by
      dsimp only [E_cur, A, B, rotNP]; rw [rotate_subset_iff, rotate_subset_iff, rotate_subset_iff]
      refine ⟨hmono₂ _ _ fun j => ?_, hmono₂ _ _ (eOrigLo_le_eOrigHi 0 isGrow u _ _), hmono₂ _ _ fun j => ?_⟩
      · by_cases hG : isGrow = true <;> by_cases hj : j = 0
        · subst hj; simp only [r_lo, eOrigLo, u, hG, ↓reduceDIte, ↓reduceIte, Function.update_self, Fin.le_def]
          simp only [hG, ↓reduceIte] at hs₀
          have hlt : (⟨(v 0).1 - 1, by simp [v, V]; omega⟩ : Fin M_cur) < v 0 := by simp only [Fin.lt_def, v, V]; omega
          have h1 : (emb 0 ⟨(v 0).1 - 1, by simp [v, V]; omega⟩).1 < (emb 0 (v 0)).1 := hemb 0 hlt; omega
        · simp only [r_lo, eOrigLo, u, hG, ↓reduceDIte, ↓reduceIte, Function.update_of_ne hj]; exact le_rfl
        · simp only [r_lo, eOrigLo, u, hG, ↓reduceDIte, ↓reduceIte]; exact le_rfl
        · simp only [r_lo, eOrigLo, u, hG, ↓reduceDIte, ↓reduceIte]; exact le_rfl
      · by_cases hG : isGrow = true <;> by_cases hj : j = 0
        · simp only [r_hi, eOrigHi, u, hG, ↓reduceDIte, ↓reduceIte]; exact le_rfl
        · simp only [r_hi, eOrigHi, u, hG, ↓reduceDIte, ↓reduceIte]; exact le_rfl
        · subst hj; simp only [r_hi, eOrigHi, u, hG, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, Function.update_self, Fin.le_def]
          simp only [hG, Bool.false_eq_true, ↓reduceIte] at hs₀
          have hlt : v 0 < (⟨(v 0).1 + 1, by have := (B_sup 0 ⟨1, by omega⟩).2; simp [v, V]; omega⟩ : Fin M_cur) := by simp only [Fin.lt_def]; omega
          exact hemb 0 hlt
        · simp only [r_hi, eOrigHi, u, hG, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, Function.update_of_ne hj]; exact le_rfl
    have hret_b := hret_edge v hv_step
    have hcur_v := hcur_orig v
    have ha2_ret_pos : 0 < a2Edge (E_cur r_lo true) (E_cur r_hi true) := by linarith only [hret_b.1, hcur_v.1]
    -- `N(0) < 10⁻²³ a0(E_ret(v))` via `≥ 3`-slice separation on `hlex0_cur`!
    have hN0_tiny : a0Edge (E_cur (fun j => B_sup_int j (zN_lo j)) true) (E_cur (fun j => B_sup_int j (zN_hi j)) true) <
        (1 / 10 ^ 23 : T.carrier) * a0Edge (E_cur r_lo true) (E_cur r_hi true) := by
      rw [a0Edge_eq_supportFn, a0Edge_eq_supportFn]
      have hC1_ge : (10 ^ 8 - 1 : T.carrier) ≤ ofReal T C₁ := by
        have := (ofReal_le_iff T).mpr hC₁; rwa [map_sub, map_pow, map_ofNat, map_one] at this
      have hC1_3 : (10 ^ 23 : T.carrier) < (ofReal T C₁) ^ 3 := by
        have h1 : (5 * 10 ^ 7 : T.carrier) ≤ ofReal T C₁ := by linarith only [hC1_ge]
        have h2 := pow_le_pow_left₀ (by positivity) h1 3
        have h3 : ((5 * 10 ^ 7 : T.carrier)) ^ 3 = 125 * 10 ^ 21 := by norm_num
        linarith only [h2, h3]
      set zn0 := fun j => B_sup_int j (zN_lo j)
      set zn1 := fun j => B_sup_int j (zN_hi j)
      have hzn_eq : zn0 0 = zn1 0 := by cases isGrow <;> simp [zn0, zn1, zN_lo, zN_hi]
      have hzn0_in := hcore_in 0 0 (by omega)
      have hzn0_val : zn0 0 = core 0 0 (by omega) := by cases isGrow <;> simp [zn0, B_sup_int, zN_lo, core]
      cases hG : isGrow <;> simp only [hG, Bool.false_eq_true, ↓reduceIte] at hs₀ <;> rw [hG] at hlex0_cur
      · -- Shrinking (`s₀ + 8 ≤ B_sup 0 1`, `r_lo = v`, `r_hi = update v 0 (v 0 + 1)`)
        have hzn_lt : (zn0 0).1 + 1 < M_cur := by
          have := hoff_sup 0; have := mCoreHQ_ge_25
          have h1 : core 0 0 (by omega) < B_sup 0 ⟨m_box + 1, by omega⟩ := hB_sup 0 (by simp only [Fin.lt_def]; omega)
          rw [hzn0_val]; have := (B_sup 0 ⟨m_box + 1, by omega⟩).2; omega
        have hsw := (hlex0_cur.slice_diff_lt_step (x := zn1) (y := zn0) hzn_eq.symm).1 hzn_lt
        rw [one_mul, one_mul] at hsw
        have hpow := isLexFactor_sep_step_pos (by linarith) hlex0_cur (x₁ := v) (x₂ := zn0)
          (t₁ := (v 0).1) (t₂ := (zn0 0).1) (d := 3) (by omega) (by have := (B_sup 0 ⟨1, by omega⟩).2; simp [v, V]; omega) hzn_lt
          (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hzn0_val]; simp [v, V]; omega)
        have hv_upd : Function.update v 0 ⟨(v 0).1, (v 0).2⟩ = v := by ext j; by_cases hj : j = 0 <;> simp [hj]
        have hzn_upd : Function.update zn0 0 ⟨(zn0 0).1, (zn0 0).2⟩ = zn0 := by ext j; by_cases hj : j = 0 <;> simp [hj]
        rw [hv_upd, hzn_upd] at hpow
        have hstep_pos : 0 < (E_cur (Function.update zn0 0 ⟨(zn0 0).1 + 1, hzn_lt⟩) true).supportFn (0, 1) -
            (E_cur zn0 true).supportFn (0, 1) := by
          simpa [hzn_upd, one_mul] using hlex0_cur.hstep_pos zn0 ⟨(zn0 0).1, (zn0 0).2⟩ hzn_lt
        have hr_lo_eq : r_lo = v := by simp [r_lo, hG]
        have hr_hi_eq : r_hi = Function.update v 0 ⟨(v 0).1 + 1, by have := (B_sup 0 ⟨1, by omega⟩).2; simp [v, V]; omega⟩ := by simp [r_hi, hG]
        rw [hr_lo_eq, hr_hi_eq]
        have h23 := lt_of_lt_of_le (mul_lt_mul_of_pos_right hC1_3 hstep_pos) hpow
        linarith only [hsw, h23]
      · -- Growing (`B_sup 0 m_box + 4 ≤ s₀`, `r_lo = update v 0 (v 0 - 1)`, `r_hi = v`)
        have hzn_pos : 1 ≤ (zn1 0).1 := by
          have h1 : B_sup 0 ⟨0, by omega⟩ < core 0 0 (by omega) := hB_sup 0 (by simp only [Fin.lt_def]; omega)
          rw [← hzn_eq, hzn0_val]; omega
        have hsw := (hlex0_cur.slice_diff_lt_step (x := zn1) (y := zn0) hzn_eq.symm).2 hzn_pos
        rw [one_mul, one_mul] at hsw
        have hpow := isLexFactor_sep_step_pos (by linarith) hlex0_cur (x₁ := v) (x₂ := zn1)
          (t₁ := (v 0).1 - 1) (t₂ := (zn1 0).1 - 1) (d := 3) (by omega) (by simp [v, V]; omega) (by omega)
          (by simp only [↓reduceIte]; rw [← hzn_eq, hzn0_val]; simp [v, V]; omega)
        have hv1 : (v 0).1 - 1 + 1 = (v 0).1 := by simp [v, V]; omega
        have hzn1 : (zn1 0).1 - 1 + 1 = (zn1 0).1 := by omega
        have hv_upd : Function.update v 0 ⟨(v 0).1 - 1 + 1, by simp [v, V]; omega⟩ = v := by ext j; by_cases hj : j = 0 <;> simp [hj, hv1]
        have hzn_upd : Function.update zn1 0 ⟨(zn1 0).1 - 1 + 1, by omega⟩ = zn1 := by ext j; by_cases hj : j = 0 <;> simp [hj, hzn1]
        rw [hv_upd, hzn_upd] at hpow
        have hstep_pos : 0 < (E_cur zn1 true).supportFn (0, 1) -
            (E_cur (Function.update zn1 0 ⟨(zn1 0).1 - 1, by omega⟩) true).supportFn (0, 1) := by
          simpa [hzn_upd, one_mul] using hlex0_cur.hstep_pos zn1 ⟨(zn1 0).1 - 1, by omega⟩ (by simp only [Fin.val_mk]; omega)
        have hr_lo_eq : r_lo = Function.update v 0 ⟨(v 0).1 - 1, by simp [v, V]; omega⟩ := by simp [r_lo, hG]
        have hr_hi_eq : r_hi = v := by simp [r_hi, hG]
        rw [hr_lo_eq, hr_hi_eq]
        have h23 := lt_of_lt_of_le (mul_lt_mul_of_pos_right hC1_3 hstep_pos) hpow
        linarith only [hsw, h23]
    -- Small-angle baseline on `E_ret(v)` forces `|ψ_star| > (1/100) √(a0(E_ret(v)) / a2(E_ret(v))) > 0`!
    have hM2_v := hM2_sep21 v (by simp [v, V]) (by simp [v, V]; omega)
    have ha0_ret_pos : 0 < a0Edge (E_cur r_lo true) (E_cur r_hi true) := by
      have hN0_nn : 0 ≤ a0Edge (E_cur (fun j => B_sup_int j (zN_lo j)) true) (E_cur (fun j => B_sup_int j (zN_hi j)) true) := by
        rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp (hmono_cur _ _ fun j => (hB_sup_int j).monotone (hN_le j)) (0, 1)]
      linarith only [hN0_nn, hN0_tiny]
    have hψ_gt : (1 / 100 : T.carrier) * sqrtU T (a0Edge (E_cur r_lo true) (E_cur r_hi true) / a2Edge (E_cur r_lo true) (E_cur r_hi true)) < |ψ_star| := by
      by_contra hle; push Not at hle
      have hbase := (lem_4_3_two_zone_dip (E_cur r_lo true) (E_cur r_hi true) sB hsB0 hsB_small
        (hmono_cur _ _ hr_sand.2.1) (hHQ_cur.sliceB_disk _) (hnd_cur _) (hnd_cur _) ha2_ret_pos hret_b.2.2).2.2 ψ_star hle
      have hret_le_P : npDiff (E_cur r_lo true) (E_cur r_hi true) ψ_star ≤ npDiff (E_cur P_lo true) (E_cur P_hi true) ψ_star := by
        unfold npDiff
        have h1 := (subset_iff_supportTheta_le T _ _).mp (hmono_cur _ _ hr_sand.1) (piU T / 2 + ψ_star)
        have h2 := (subset_iff_supportTheta_le T _ _).mp (hmono_cur _ _ hr_sand.2.2) (piU T / 2 + ψ_star)
        linarith
      have hψ2_le : ψ_star ^ 2 ≤ (1 / 10000 : T.carrier) * (a0Edge (E_cur r_lo true) (E_cur r_hi true) / a2Edge (E_cur r_lo true) (E_cur r_hi true)) := by
        have hsq := pow_le_pow_left₀ (abs_nonneg ψ_star) hle 2
        rw [sq_abs, mul_pow, sqrtU_sq T (div_nonneg ha0_ret_pos.le ha2_ret_pos.le)] at hsq
        norm_num at hsq; exact hsq
      have hM2_ψ2 : 500 * M2Box hm E_cur B_sup_int * ψ_star ^ 2 ≤ (1 / 10 ^ 20 : T.carrier) * a0Edge (E_cur r_lo true) (E_cur r_hi true) := by
        have h1 : M2Box hm E_cur B_sup_int * ψ_star ^ 2 ≤ (1 / 10 ^ 21 : T.carrier) * a2Edge A B *
            ((1 / 10000 : T.carrier) * (a0Edge (E_cur r_lo true) (E_cur r_hi true) / a2Edge (E_cur r_lo true) (E_cur r_hi true))) :=
          mul_le_mul hM2_v hψ2_le (sq_nonneg ψ_star) (by linarith only [hcur_v.1])
        have h2 : a2Edge A B / a2Edge (E_cur r_lo true) (E_cur r_hi true) ≤ 2 := by
          rw [div_le_iff₀ ha2_ret_pos]; linarith only [hret_b.1, hcur_v.1]
        have heq : (1 / 10 ^ 21 : T.carrier) * a2Edge A B *
            ((1 / 10000 : T.carrier) * (a0Edge (E_cur r_lo true) (E_cur r_hi true) / a2Edge (E_cur r_lo true) (E_cur r_hi true))) =
            (1 / 10 ^ 25 : T.carrier) * (a2Edge A B / a2Edge (E_cur r_lo true) (E_cur r_hi true)) *
              a0Edge (E_cur r_lo true) (E_cur r_hi true) := by ring
        rw [heq] at h1
        have h3 : (1 / 10 ^ 25 : T.carrier) * (a2Edge A B / a2Edge (E_cur r_lo true) (E_cur r_hi true)) ≤ 2 / 10 ^ 25 := by
          linarith only [h2]
        have h4 : M2Box hm E_cur B_sup_int * ψ_star ^ 2 ≤ (2 / 10 ^ 25 : T.carrier) * a0Edge (E_cur r_lo true) (E_cur r_hi true) := by
          nlinarith only [h1, h3, ha0_ret_pos]
        linarith only [h4, ha0_ret_pos]
      change _ ≤ 2 * a0Edge _ _ + 500 * M2Box hm E_cur B_sup_int * ψ_star ^ 2 at hN_ub
      linarith only [hbase, hret_le_P, hPN_lt, hN_ub, hN0_tiny, hM2_ψ2, ha0_ret_pos]
    have hψ_ne : ψ_star ≠ 0 := by
      have hpos : 0 < (1 / 100 : T.carrier) * sqrtU T (a0Edge (E_cur r_lo true) (E_cur r_hi true) / a2Edge (E_cur r_lo true) (E_cur r_hi true)) :=
        mul_pos (by norm_num) (sqrtU_pos T (div_pos ha0_ret_pos ha2_ret_pos))
      intro h0; rw [h0, abs_zero] at hψ_gt; linarith
    have ha0_lt_ψ2 : a0Edge (E_cur r_lo true) (E_cur r_hi true) < 10000 * a2Edge (E_cur r_lo true) (E_cur r_hi true) * ψ_star ^ 2 := by
      have hsq := pow_lt_pow_left₀ hψ_gt (mul_nonneg (by norm_num) (sqrtU_nonneg _ _)) (by norm_num : 2 ≠ 0)
      rw [sq_abs, mul_pow, sqrtU_sq T (div_nonneg ha0_ret_pos.le ha2_ret_pos.le)] at hsq
      have hmul := mul_lt_mul_of_pos_right hsq (show (0 : T.carrier) < 10000 * a2Edge (E_cur r_lo true) (E_cur r_hi true) by positivity)
      have hl : (1 / 100 : T.carrier) ^ 2 * (a0Edge (E_cur r_lo true) (E_cur r_hi true) / a2Edge (E_cur r_lo true) (E_cur r_hi true)) *
          (10000 * a2Edge (E_cur r_lo true) (E_cur r_hi true)) = a0Edge (E_cur r_lo true) (E_cur r_hi true) := by
        field_simp [ha2_ret_pos.ne']; norm_num
      linarith only [hmul, hl]
    refine ⟨(hmono_cur _ _ hr_sand.1).trans hAB_in_ret.1, hAB_in_ret.2.1, hAB_in_ret.2.2.trans (hmono_cur _ _ hr_sand.2.2), hψ_ne, ?_⟩
    have hψ2_pos : 0 < ψ_star ^ 2 := sq_pos_of_ne_zero hψ_ne
    have hN0_ψ2 : 2 * a0Edge (E_cur (fun j => B_sup_int j (zN_lo j)) true) (E_cur (fun j => B_sup_int j (zN_hi j)) true) <
        (1 / 10 ^ 18 : T.carrier) * a2Edge A B * ψ_star ^ 2 := by
      have h1 : (1 / 10 ^ 23 : T.carrier) * (10000 * a2Edge (E_cur r_lo true) (E_cur r_hi true) * ψ_star ^ 2) ≤
          (2 / 10 ^ 19 : T.carrier) * a2Edge A B * ψ_star ^ 2 := by
        nlinarith only [hret_b.2.1, hcur_v.1, hψ2_pos]
      nlinarith only [hN0_tiny, ha0_lt_ψ2, h1, hcur_v.1, hψ2_pos]
    have hM2_ψ2 : 500 * M2Box hm E_cur B_sup_int * ψ_star ^ 2 ≤ (500 / 10 ^ 21 : T.carrier) * a2Edge A B * ψ_star ^ 2 := by
      nlinarith only [hM2_v, hψ2_pos]
    change npDiff _ _ ψ_star < _
    change npDiff _ _ ψ_star ≤ 2 * a0Edge _ _ + 500 * M2Box hm E_cur B_sup_int * ψ_star ^ 2 at hN_ub
    nlinarith only [hN_ub, hN0_ψ2, hM2_ψ2, hcur_v.1, hψ2_pos]
  -- Extract `ψ_star ≠ 0` from `a = ![2, 2, 2]`
  have hψ_ne : ψ_star ≠ 0 := (hN_tiny_for_V ![2, 2, 2]).2.2.2.1
  have hψ_fifth : |ψ_star| ≤ (1 / 5 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hψ_inf) (1 / 5) (by norm_num); rw [map_div₀, map_one, map_ofNat] at h; exact h.le
  -- Helper: nearDisk for any ellipse sandwiched between `E_cur P_lo` and `E_cur P_hi`
  have hsand_nd : ∀ (X : ShapeEllipseU T) (u1 u2 : Fin 3 → Fin M_cur),
      (E_cur u1 true).toSet ⊆ X.toSet → X.toSet ⊆ (E_cur u2 true).toSet →
      X.toSet ⊆ unitDisk2DU T ∧ X.nearDisk sB := fun X u1 u2 h1 h2 => by
    refine ⟨h2.trans (hHQ_cur.sliceB_disk u2), fun θ => ?_⟩
    have ha := (subset_iff_supportTheta_le T _ _).mp h1 θ
    have hb := (subset_iff_supportTheta_le T _ _).mp h2 θ
    have n1 := abs_le.mp (hnd_cur u1 θ); have n2 := abs_le.mp (hnd_cur u2 θ)
    rw [abs_le]; constructor <;> linarith
  -- Now prove `(eq:pin4)` for each of the 4 vertices `a ∈ V_4`!
  refine ⟨V, ψ_star, hV_mono, fun a => rfl, hV_trans, hψ_ne, hψ_inf, hψ_loc, fun a ha_mem => ?_⟩
  set v := fun j => V j (a j)
  set u := fun j => emb j (v j)
  set A := rotNP (E₂ (eOrigLo 0 isGrow u (by change 1 ≤ (u 0).1; dsimp only [u]; have := hmargin_lo 0 (v 0); omega)) true) c_off
  set B := rotNP (E₂ (eOrigHi 0 isGrow u (by change (u 0).1 + 1 < _; dsimp only [u]; have := hmargin_hi 0 (v 0); omega)) true) c_off
  obtain ⟨hPA, hAB, hBP, _, hN_lt_v⟩ := hN_tiny_for_V a
  have hcur_v := hcur_orig v
  -- Step A: Prove `|ψ_star| < 10⁻⁶ * ρ_Δ(A, B)`!
  have hψ_lt_ρ : |ψ_star| < (1 / 10 ^ 6 : T.carrier) * sqrtU T (a2Edge A B / supportMaxDiff A B) := by
    by_cases hall0 : ∀ j : Fin 3, c_ρ j = 0
    · -- `(c_1^*, c_2^*, c_3^*) = (0, 0, 0)`: compare `|ψ_star| ≪ ρ_tr(B_sup)` to `ρ_Δ(As, Bs) ≤ 10^30 ρ_Δ(A, B)`!
      obtain ⟨xs, hxs_lo, hxs_hi, hM2s⟩ := hM2_cap
      set us := fun j => emb j (xs j)
      set As := rotNP (E₂ (eOrigLo 0 isGrow us (by change 1 ≤ (us 0).1; dsimp only [us]; have := hmargin_lo 0 (xs 0); omega)) true) c_off
      set Bs := rotNP (E₂ (eOrigHi 0 isGrow us (by change (us 0).1 + 1 < _; dsimp only [us]; have := hmargin_hi 0 (xs 0); omega)) true) c_off
      have hr_pos_all : ∀ w : Fin 3 → Fin M_cur,
          let uw := fun j => emb j (w j)
          let Aw := rotNP (E₂ (eOrigLo 0 isGrow uw (by change 1 ≤ (uw 0).1; dsimp only [uw]; have := hmargin_lo 0 (w 0); omega)) true) c_off
          let Bw := rotNP (E₂ (eOrigHi 0 isGrow uw (by change (uw 0).1 + 1 < _; dsimp only [uw]; have := hmargin_hi 0 (w 0); omega)) true) c_off
          0 < sqrtU T (a2Edge Aw Bw / supportMaxDiff Aw Bw) := fun w => by
        have hcw := hcur_orig w
        set uw := fun j => emb j (w j)
        set Aw := rotNP (E₂ (eOrigLo 0 isGrow uw (by change 1 ≤ (uw 0).1; dsimp only [uw]; have := hmargin_lo 0 (w 0); omega)) true) c_off
        set Bw := rotNP (E₂ (eOrigHi 0 isGrow uw (by change (uw 0).1 + 1 < _; dsimp only [uw]; have := hmargin_hi 0 (w 0); omega)) true) c_off
        have hABw : Aw.toSet ⊆ Bw.toSet := by
          dsimp only [Aw, Bw, rotNP]; rw [rotate_subset_iff]; exact hmono₂ _ _ (eOrigLo_le_eOrigHi 0 isGrow uw _ _)
        obtain ⟨sB2, hsB20, hsB2_inf, hnd2⟩ := hHQ₂.has_sliceB_nearDisk
        have hsB2_sm : sB2 ≤ (1 / 100 : T.carrier) := by
          have h := (isInfinitesimal_iff_lt.mp hsB2_inf) (1 / 100) (by norm_num); rw [abs_of_nonneg hsB20, map_div₀, map_one, map_ofNat] at h; exact h.le
        have hBw_disk : Bw.toSet ⊆ unitDisk2DU T := by
          dsimp only [Bw]; rw [← rotNP_unitDisk c_off]; exact (rotNP_subset_iff _ _ c_off).mpr (by rw [unitDisk_toSet]; exact hHQ₂.sliceB_disk _)
        have hΔ_pos : 0 < supportMaxDiff Aw Bw := by
          have h2 := (nearDisk_deriv4_le_scale Aw Bw sB2 hsB20 hsB2_sm hABw hBw_disk
            (rotNP_nearDisk (hnd2 _) c_off) (rotNP_nearDisk (hnd2 _) c_off) (piU T / 2)).1
          have heq : Bw.supportDeriv2 (piU T / 2) - Aw.supportDeriv2 (piU T / 2) = 2 * a2Edge Aw Bw := by unfold a2Edge npDiff2; simp; ring
          rw [heq, abs_of_pos (by linarith only [hcw.1])] at h2; linarith only [h2, hcw.1]
        exact sqrtU_pos T (div_pos hcw.1 hΔ_pos)
      have hρ_le := ratio_ramsey_all_zero_le (K₀ := 2 * 10 ^ 10) (by norm_num) hr_pos_all
        (fun j x y hxy hlt => by
          have h := (hK_pair j x y hxy hlt).2.2 (hall0 j)
          have h10 : ofReal T (2 * 10 ^ 10 : ℝ) = (2 * 10 ^ 10 : T.carrier) := by rw [map_mul, map_pow, map_ofNat, map_ofNat]
          rwa [h10]) v xs
      have h10_30 : (ofReal T (2 * 10 ^ 10 : ℝ)) ^ 3 = (8 * 10 ^ 30 : T.carrier) := by rw [map_mul, map_pow, map_ofNat, map_ofNat]; norm_num
      rw [h10_30] at hρ_le
      -- Bound `|ψ_star| ≤ 10⁻³⁷ ρ_Δ(As, Bs)` from `hψ_loc` and `hM2s`!
      set bot_i : Fin 3 → Fin m_box := fun _ => ⟨0, by omega⟩
      set top_i : Fin 3 → Fin m_box := fun _ => ⟨m_box - 1, by omega⟩
      have hΔs_le : supportMaxDiff As Bs ≤ 20 * (A0Box hm E_cur B_sup_int + M2Box hm E_cur B_sup_int / 4 + a4Box hm E_cur B_sup_int) := by
        have hmonoΔ : supportMaxDiff As Bs ≤ supportMaxDiff (E_cur (fun j => B_sup_int j (bot_i j)) true)
            (E_cur (fun j => B_sup_int j (top_i j)) true) := by
          obtain ⟨θ, hθ⟩ := exists_eq_supportMaxDiff As Bs
          rw [← hθ]
          have h1 := (subset_iff_supportTheta_le T _ _).mp hxs_lo θ
          have h2 := (subset_iff_supportTheta_le T _ _).mp hxs_hi θ
          exact le_trans (by linarith) (le_supportMaxDiff _ _ θ)
        exact le_trans hmonoΔ (box_edge_basic_bounds hm hB_sup_int hmono_cur hHQ_cur.sliceB_disk hsB0 hsB_inf hnd_cur
          hM2_sup_pos hdom_sup (z₁ := bot_i) (z₂ := top_i) (fun j => by simp [bot_i, top_i, Fin.le_def])).2.2.2.1
      have ha2s_pos : 0 < a2Edge As Bs := by linarith only [hM2_sup_pos, hM2s]
      have hΔs_pos : 0 < supportMaxDiff As Bs := by
        have hABs : As.toSet ⊆ Bs.toSet := by dsimp only [As, Bs, rotNP]; rw [rotate_subset_iff]; exact hmono₂ _ _ (eOrigLo_le_eOrigHi 0 isGrow us _ _)
        have hnAs := hsand_nd As (fun j => B_sup_int j (bot_i j)) (fun j => B_sup_int j (top_i j)) hxs_lo (hABs.trans hxs_hi)
        have hnBs := hsand_nd Bs (fun j => B_sup_int j (bot_i j)) (fun j => B_sup_int j (top_i j)) (hxs_lo.trans hABs) hxs_hi
        have h2 := (nearDisk_deriv4_le_scale As Bs sB hsB0 (by linarith) hABs hnBs.1 hnAs.2 hnBs.2 (piU T / 2)).1
        have heq : Bs.supportDeriv2 (piU T / 2) - As.supportDeriv2 (piU T / 2) = 2 * a2Edge As Bs := by unfold a2Edge npDiff2; simp; ring
        rw [heq, abs_of_pos (by linarith)] at h2; linarith
      have hψ2_pos : 0 < ψ_star ^ 2 := sq_pos_of_ne_zero hψ_ne
      have hA0_lt : A0Box hm E_cur B_sup_int < M2Box hm E_cur B_sup_int := by
        have h := hquad3_isLittleO_lt_mul_of_pos hdom_sup (add_nonneg (A0Box_nonneg hm hmono_cur B_sup_int hB_sup_int) (sqrtU_nonneg _ _)) hM2_sup_pos zero_lt_one
        rw [map_one, one_mul] at h; linarith [sqrtU_nonneg T (a4Box hm E_cur B_sup_int * A0Box hm E_cur B_sup_int)]
      have h3 : a4Box hm E_cur B_sup_int * ψ_star ^ 2 < (1 / 10 ^ 78 : T.carrier) * M2Box hm E_cur B_sup_int := by
        have h := hquad3_isLittleO_lt_mul_of_pos hψ_loc (mul_nonneg (a4Box_nonneg hm hmono_cur B_sup_int hB_sup_int) (sq_nonneg ψ_star))
          hM2_sup_pos (by norm_num : (0 : ℝ) < 1 / 10 ^ 78)
        rwa [map_div₀, map_one, map_pow, map_ofNat] at h
      have hψ2_tiny : ψ_star ^ 2 < (1 / 10 ^ 80 : T.carrier) := by
        have h := (isInfinitesimal_iff_lt.mp hψ_inf) (1 / (2 * 10 ^ 40)) (by norm_num)
        simp only [map_div₀, map_one, map_mul, map_pow, map_ofNat] at h
        have hsq := pow_le_pow_left₀ (abs_nonneg ψ_star) h.le 2; rw [sq_abs] at hsq
        have hp : ((1 / (2 * 10 ^ 40) : T.carrier)) ^ 2 < 1 / 10 ^ 80 := by norm_num
        linarith only [hsq, hp]
      have hΔs_ψ2 : supportMaxDiff As Bs * ψ_star ^ 2 < (1 / 10 ^ 76 : T.carrier) * M2Box hm E_cur B_sup_int := by
        have hm1 := mul_le_mul_of_nonneg_right hΔs_le hψ2_pos.le
        have hA : 20 * (A0Box hm E_cur B_sup_int + M2Box hm E_cur B_sup_int / 4) ≤ 25 * M2Box hm E_cur B_sup_int := by linarith only [hA0_lt, hM2_sup_pos]
        have h2 : 20 * (A0Box hm E_cur B_sup_int + M2Box hm E_cur B_sup_int / 4) * ψ_star ^ 2 < (1 / 10 ^ 77 : T.carrier) * M2Box hm E_cur B_sup_int := by
          nlinarith only [hA, hψ2_tiny, hM2_sup_pos, hψ2_pos]
        linarith only [hm1, h2, h3, hM2_sup_pos,
          show 20 * (A0Box hm E_cur B_sup_int + M2Box hm E_cur B_sup_int / 4 + a4Box hm E_cur B_sup_int) * ψ_star ^ 2 =
            20 * (A0Box hm E_cur B_sup_int + M2Box hm E_cur B_sup_int / 4) * ψ_star ^ 2 + 20 * (a4Box hm E_cur B_sup_int * ψ_star ^ 2) by ring]
      have hψ2_lt_s : ψ_star ^ 2 ≤ (1 / 10 ^ 74 : T.carrier) * (a2Edge As Bs / supportMaxDiff As Bs) := by
        rw [← mul_div_assoc, le_div_iff₀ hΔs_pos]; nlinarith only [hΔs_ψ2, hM2s, ha2s_pos]
      have hψ_lt_s : |ψ_star| ≤ (1 / 10 ^ 37 : T.carrier) * sqrtU T (a2Edge As Bs / supportMaxDiff As Bs) := by
        have hsq := sqrtU_sq T (div_nonneg ha2s_pos.le hΔs_pos.le)
        have hcsq : |ψ_star| ^ 2 = ψ_star ^ 2 := sq_abs ψ_star
        have hr : ((1 / 10 ^ 37 : T.carrier) * sqrtU T (a2Edge As Bs / supportMaxDiff As Bs)) ^ 2 =
            (1 / 10 ^ 74 : T.carrier) * (a2Edge As Bs / supportMaxDiff As Bs) := by rw [mul_pow, hsq]; norm_num
        nlinarith only [hψ2_lt_s, hcsq, hr, abs_nonneg ψ_star, sqrtU_nonneg T (a2Edge As Bs / supportMaxDiff As Bs)]
      have hpos_r := hr_pos_all v
      nlinarith only [hψ_lt_s, hρ_le, hpos_r]
    · -- Some `c_ρ kρ ≠ 0`: pick the decreasing-`ρ_Δ` neighbor `a_low ∈ Fin 3 → Fin 6` of `a` along `kρ`!
      push Not at hall0
      rcases hall0 with ⟨kρ, hkρ⟩
      have ha_k_mid : 2 ≤ (a kρ).1 ∧ (a kρ).1 ≤ 4 := by
        rcases ha_mem with rfl | rfl | rfl | rfl <;> fin_cases kρ <;> simp
      rcases hc_ρ kρ with hneg | h0 | hpos
      · -- `c_ρ kρ = -1`: `a_low = update a kρ (a kρ + 1)` has `10^9 * ρ(v_low) < ρ(v)`!
        set a_low : Fin 3 → Fin 6 := Function.update a kρ ⟨(a kρ).1 + 1, by omega⟩
        set v_low := fun j => V j (a_low j)
        set u_low := fun j => emb j (v_low j)
        set A_low := rotNP (E₂ (eOrigLo 0 isGrow u_low (by change 1 ≤ (u_low 0).1; dsimp only [u_low]; have := hmargin_lo 0 (v_low 0); omega)) true) c_off
        set B_low := rotNP (E₂ (eOrigHi 0 isGrow u_low (by change (u_low 0).1 + 1 < _; dsimp only [u_low]; have := hmargin_hi 0 (v_low 0); omega)) true) c_off
        obtain ⟨hPA_l, hAB_l, hBP_l, _, hN_lt_l⟩ := hN_tiny_for_V a_low
        have hcur_l := hcur_orig v_low
        have hndA_l := hsand_nd A_low P_lo P_hi hPA_l (hAB_l.trans hBP_l)
        have hndB_l := hsand_nd B_low P_lo P_hi (hPA_l.trans hAB_l) hBP_l
        have hψ_lt_500 : |ψ_star| < 500 * sqrtU T (a2Edge A_low B_low / supportMaxDiff A_low B_low) := by
          by_contra hge; push Not at hge
          have houter := (lem_4_3_two_zone_dip A_low B_low sB hsB0 hsB_small hAB_l hndB_l.1 hndA_l.2 hndB_l.2 hcur_l.1 hcur_l.2.1).2.1 ψ_star hge hψ_fifth
          have hdom_l : npDiff A_low B_low ψ_star ≤ npDiff (E_cur P_lo true) (E_cur P_hi true) ψ_star := by
            unfold npDiff
            have h1 := (subset_iff_supportTheta_le T _ _).mp hPA_l (piU T / 2 + ψ_star)
            have h2 := (subset_iff_supportTheta_le T _ _).mp hBP_l (piU T / 2 + ψ_star)
            linarith
          have hψ2_pos : 0 < ψ_star ^ 2 := sq_pos_of_ne_zero hψ_ne
          nlinarith only [houter, hdom_l, hPN_lt, hN_lt_l, hcur_l.1, hψ2_pos]
        have hgap := (hK_pair kρ v v_low (fun i hi => by simp [v, v_low, a_low, hi])
          (hV_mono kρ (by simp only [a_low, Function.update_self, Fin.lt_def]; omega))).2.1 hneg
        linarith only [hψ_lt_500, hgap, sqrtU_nonneg T (a2Edge A_low B_low / supportMaxDiff A_low B_low)]
      · exact absurd h0 hkρ
      · -- `c_ρ kρ = +1`: `a_low = update a kρ (a kρ - 1)` has `10^9 * ρ(v_low) < ρ(v)`!
        set a_low : Fin 3 → Fin 6 := Function.update a kρ ⟨(a kρ).1 - 1, by omega⟩
        set v_low := fun j => V j (a_low j)
        set u_low := fun j => emb j (v_low j)
        set A_low := rotNP (E₂ (eOrigLo 0 isGrow u_low (by change 1 ≤ (u_low 0).1; dsimp only [u_low]; have := hmargin_lo 0 (v_low 0); omega)) true) c_off
        set B_low := rotNP (E₂ (eOrigHi 0 isGrow u_low (by change (u_low 0).1 + 1 < _; dsimp only [u_low]; have := hmargin_hi 0 (v_low 0); omega)) true) c_off
        obtain ⟨hPA_l, hAB_l, hBP_l, _, hN_lt_l⟩ := hN_tiny_for_V a_low
        have hcur_l := hcur_orig v_low
        have hndA_l := hsand_nd A_low P_lo P_hi hPA_l (hAB_l.trans hBP_l)
        have hndB_l := hsand_nd B_low P_lo P_hi (hPA_l.trans hAB_l) hBP_l
        have hψ_lt_500 : |ψ_star| < 500 * sqrtU T (a2Edge A_low B_low / supportMaxDiff A_low B_low) := by
          by_contra hge; push Not at hge
          have houter := (lem_4_3_two_zone_dip A_low B_low sB hsB0 hsB_small hAB_l hndB_l.1 hndA_l.2 hndB_l.2 hcur_l.1 hcur_l.2.1).2.1 ψ_star hge hψ_fifth
          have hdom_l : npDiff A_low B_low ψ_star ≤ npDiff (E_cur P_lo true) (E_cur P_hi true) ψ_star := by
            unfold npDiff
            have h1 := (subset_iff_supportTheta_le T _ _).mp hPA_l (piU T / 2 + ψ_star)
            have h2 := (subset_iff_supportTheta_le T _ _).mp hBP_l (piU T / 2 + ψ_star)
            linarith
          have hψ2_pos : 0 < ψ_star ^ 2 := sq_pos_of_ne_zero hψ_ne
          nlinarith only [houter, hdom_l, hPN_lt, hN_lt_l, hcur_l.1, hψ2_pos]
        have hgap := (hK_pair kρ v_low v (fun i hi => by simp [v, v_low, a_low, hi])
          (hV_mono kρ (by simp only [a_low, Function.update_self, Fin.lt_def]; omega))).1 hpos
        linarith only [hψ_lt_500, hgap, sqrtU_nonneg T (a2Edge A_low B_low / supportMaxDiff A_low B_low)]
  -- Step B: Quadratic basin on `e_cur(v)` (`|ψ_star| < ρ / 1000`) gives `|c_q v - ψ_star| < 10⁻⁴ |ψ_star|`!
  have hndA := hsand_nd A P_lo P_hi hPA (hAB.trans hBP)
  have hndB := hsand_nd B P_lo P_hi (hPA.trans hAB) hBP
  have hbasin := lem_4_3_quad_basin A B sB hsB0 hsB_small hAB hndB.1 hndA.2 hndB.2 hcur_v.1 hcur_v.2.1
  rcases hbasin.2.2.2.2 with ⟨c_q', hc'_lo, hc'_hi, hc'_crit, _, _, hc'_uniq, hsand_q⟩
  have hcq_eq : c_q v = c_q' := hc'_uniq (c_q v) (abs_le.mp hcur_v.2.2.2.le).1 (abs_le.mp hcur_v.2.2.2.le).2 hcur_v.2.2.1
  have hψ_in : |ψ_star| ≤ sqrtU T (a2Edge A B / supportMaxDiff A B) / 1000 := by
    have hnn := sqrtU_nonneg T (a2Edge A B / supportMaxDiff A B)
    linarith only [hψ_lt_ρ, hnn]
  have hq_lo := (hsand_q ψ_star (abs_le.mp hψ_in).1 (abs_le.mp hψ_in).2).1
  rw [← hcq_eq] at hq_lo
  have hmin_nn : 0 ≤ npDiff A B (c_q v) := by
    unfold npDiff; linarith [(subset_iff_supportTheta_le T A B).mp hAB (piU T / 2 + c_q v)]
  have hAB_le_P : npDiff A B ψ_star ≤ npDiff (E_cur P_lo true) (E_cur P_hi true) ψ_star := by
    unfold npDiff
    have h1 := (subset_iff_supportTheta_le T _ _).mp hPA (piU T / 2 + ψ_star)
    have h2 := (subset_iff_supportTheta_le T _ _).mp hBP (piU T / 2 + ψ_star)
    linarith
  have hsq_lt : (a2Edge A B / 2) * (ψ_star - c_q v) ^ 2 < (1 / 10 ^ 17 : T.carrier) * a2Edge A B * ψ_star ^ 2 := by
    linarith only [hq_lo, hmin_nn, hAB_le_P, hPN_lt, hN_lt_v]
  have hdiff_sq : (c_q v - ψ_star) ^ 2 < ((1 / 10 ^ 4 : T.carrier) * |ψ_star|) ^ 2 := by
    have h1 : (ψ_star - c_q v) ^ 2 < (2 / 10 ^ 17 : T.carrier) * ψ_star ^ 2 := by nlinarith only [hsq_lt, hcur_v.1]
    have h2 : (c_q v - ψ_star) ^ 2 = (ψ_star - c_q v) ^ 2 := by ring
    have h3 : ((1 / 10 ^ 4 : T.carrier) * |ψ_star|) ^ 2 = (1 / 10 ^ 8 : T.carrier) * ψ_star ^ 2 := by rw [mul_pow, sq_abs]; norm_num
    have hψ2_pos : 0 < ψ_star ^ 2 := sq_pos_of_ne_zero hψ_ne
    linarith only [h1, h2, h3, hψ2_pos]
  have hpin : |c_q v - ψ_star| < (1 / 10 ^ 4 : T.carrier) * |ψ_star| := by
    have hcsq : |c_q v - ψ_star| ^ 2 = (c_q v - ψ_star) ^ 2 := sq_abs _
    nlinarith only [hdiff_sq, hcsq, abs_nonneg (c_q v - ψ_star), abs_nonneg ψ_star]
  exact ⟨hψ_lt_ρ, hpin⟩

/-! ### Part 4: Master Single-Grid Quadratic-Dominance Closure (`thm_4_4_hquad`) -/

/-- Helper: given `hlex2` (`C₁ ≥ 10^8 - 1`) on `S₂`, `B_sup` in `S₃ ⊆ S₂^{int}`, produces the
box-capture witness `xs` with `M2Box(B_sup_int) ≤ 20 * a2(e_orig(xs))` (and `≤ 40 * a2_rot(e_orig(xs))`
when rotated by `cStar` obeying `M2Box_rot ≤ 2 * M2Box` and `a2_rot ≥ (999/1000) a2`). -/
lemma hquad_unrot_box_cap {T : UltraTree} {m_box M₂ M₃ : ℕ}
    {E₂ : (Fin 3 → Fin M₂) → Bool → ShapeEllipseU T}
    (hHQ₂ : IsHQuad T m_box M₂ E₂)
    {k₂ : Fin 3} {C₁ : ℝ} {isGrow₂ : Bool} (hC₁ : 10 ^ 8 - 1 ≤ C₁)
    (hlex2 : IsLexFactor T M₂ (fun z => (E₂ z true).supportDeriv2 (piU T / 2) / 2) k₂ 1 C₁ isGrow₂)
    (emb : Fin 3 → Fin M₃ → Fin M₂) (hemb : ∀ j, StrictMono (emb j))
    (hmargin_lo : ∀ j (i : Fin M₃), m_box + 2 ≤ (emb j i).1)
    (hmargin_hi : ∀ j (i : Fin M₃), (emb j i).1 + m_box + 2 < M₂)
    (B_sup : Fin 3 → Fin (m_box + 2) → Fin M₃) (hB_sup : ∀ j, StrictMono (B_sup j)) :
    let hm : 1 ≤ m_box := by have := hHQ₂.hm_box; have := mCoreHQ_ge_25; omega
    let E₃ : (Fin 3 → Fin M₃) → Bool → ShapeEllipseU T := fun x a => E₂ (fun j => emb j (x j)) a
    let B_sup_int : Fin 3 → Fin m_box → Fin M₃ := fun j i => B_sup j ⟨i.1 + 1, by omega⟩
    ∃ xs : Fin 3 → Fin M₃,
      let us := fun j => emb j (xs j)
      let eL := eOrigLo k₂ isGrow₂ us (by change 1 ≤ (us k₂).1; dsimp only [us]; have := hmargin_lo k₂ (xs k₂); omega)
      let eH := eOrigHi k₂ isGrow₂ us (by change (us k₂).1 + 1 < _; dsimp only [us]; have := hmargin_hi k₂ (xs k₂); omega)
      (fun j => emb j (B_sup_int j ⟨0, by omega⟩)) ≤ eL ∧
      eH ≤ (fun j => emb j (B_sup_int j ⟨m_box - 1, by omega⟩)) ∧
      M2Box hm E₃ B_sup_int ≤ 12 * a2Edge (E₂ eL true) (E₂ eH true) := by
  have hm25 : 25 ≤ m_box := le_trans mCoreHQ_ge_25 hHQ₂.hm_box
  have hm : 1 ≤ m_box := by omega
  set E₃ : (Fin 3 → Fin M₃) → Bool → ShapeEllipseU T := fun x a => E₂ (fun j => emb j (x j)) a
  have hHQ₃ := hHQ₂.restrict emb hemb
  have hlex2_3 := hlex2.restrict (by linarith) emb hemb
  obtain ⟨z_lo, z_hi, hz_le, hz_other, hz_k, hM2_le10⟩ := hquad_box_M2_le_10_step hHQ₃ (by linarith) hlex2_3 B_sup hB_sup
  set B_sup_int : Fin 3 → Fin m_box → Fin M₃ := fun j i => B_sup j ⟨i.1 + 1, by omega⟩
  set xs : Fin 3 → Fin M₃ := fun j => B_sup_int j (if isGrow₂ then z_hi j else z_lo j)
  set us : Fin 3 → Fin M₂ := fun j => emb j (xs j)
  have hfrac : ofReal T (C₁ / (C₁ - 1)) ≤ (101 / 100 : T.carrier) := by
    have hR : C₁ / (C₁ - 1) ≤ 101 / 100 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hT := (ofReal_le_iff T).mpr hR
    simpa only [map_div₀, map_ofNat] using hT
  have hlt_k : (emb k₂ (B_sup_int k₂ (z_lo k₂))).1 < (emb k₂ (B_sup_int k₂ (z_hi k₂))).1 := by
    apply hemb k₂; apply hB_sup k₂
    cases hG : isGrow₂ <;> simp only [hG, Bool.false_eq_true, ↓reduceIte] at hz_k <;> simp only [Fin.lt_def] <;> omega
  refine ⟨xs, ?_⟩
  cases hG : isGrow₂
  · set a := (us k₂).1
    set b := (emb k₂ (B_sup_int k₂ (z_hi k₂))).1
    have hab : a < b := by simpa [a, b, us, xs, hG] using hlt_k
    have hlo_eq : (fun j => emb j (B_sup_int j (z_lo j))) = us := by ext j; simp [us, xs, hG]
    have hhi_eq : (fun j => emb j (B_sup_int j (z_hi j))) = Function.update us k₂ ⟨b, by omega⟩ := by
      ext j; by_cases hj : j = k₂
      · subst hj; simp [b]
      · simp [hj, us, xs, hG, hz_other j hj]
    have htel := hlex2.telescope_le us (a := a) (b := b) hab (by omega)
    rw [hG] at htel; simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at htel
    have hu_eq : Function.update us k₂ ⟨a, by omega⟩ = us := by ext j; by_cases hj : j = k₂ <;> simp [us, a, hj]
    have hehi_eq : eOrigHi k₂ false us (by have := hmargin_hi k₂ (xs k₂); omega) =
        Function.update us k₂ ⟨a + 1, by omega⟩ := by ext j; by_cases hj : j = k₂ <;> simp [eOrigHi, a, hj]
    have hstep_pos : 0 < a2Edge (E₂ (eOrigLo k₂ false us (by change 1 ≤ (us k₂).1; dsimp only [us]; have := hmargin_lo k₂ (xs k₂); omega)) true) (E₂ (eOrigHi k₂ false us (by change (us k₂).1 + 1 < _; dsimp only [us]; have := hmargin_hi k₂ (xs k₂); omega)) true) := by
      have h1 := hlex2.hstep_pos us ⟨a, by omega⟩ (by dsimp only [a, us]; have := hmargin_hi k₂ (xs k₂); omega)
      rw [hu_eq, one_mul] at h1
      have heq : a2Edge (E₂ (eOrigLo k₂ false us (by change 1 ≤ (us k₂).1; dsimp only [us]; have := hmargin_lo k₂ (xs k₂); omega)) true) (E₂ (eOrigHi k₂ false us (by change (us k₂).1 + 1 < _; dsimp only [us]; have := hmargin_hi k₂ (xs k₂); omega)) true) =
          (E₂ (Function.update us k₂ ⟨a + 1, by omega⟩) true).supportDeriv2 (piU T / 2) / 2 -
          (E₂ us true).supportDeriv2 (piU T / 2) / 2 := by unfold a2Edge npDiff2; rw [hehi_eq]; simp [eOrigLo]; ring
      linarith
    have hEq_ret : a2Edge (E₃ (fun j => B_sup_int j (z_lo j)) true) (E₃ (fun j => B_sup_int j (z_hi j)) true) =
        (E₂ (Function.update us k₂ ⟨b, by omega⟩) true).supportDeriv2 (piU T / 2) / 2 -
        (E₂ us true).supportDeriv2 (piU T / 2) / 2 := by unfold a2Edge npDiff2 E₃; rw [hlo_eq, hhi_eq]; simp; ring
    have hEq_orig : a2Edge (E₂ (eOrigLo k₂ false us (by change 1 ≤ (us k₂).1; dsimp only [us]; have := hmargin_lo k₂ (xs k₂); omega)) true) (E₂ (eOrigHi k₂ false us (by change (us k₂).1 + 1 < _; dsimp only [us]; have := hmargin_hi k₂ (xs k₂); omega)) true) =
        (E₂ (Function.update us k₂ ⟨a + 1, by omega⟩) true).supportDeriv2 (piU T / 2) / 2 -
        (E₂ us true).supportDeriv2 (piU T / 2) / 2 := by unfold a2Edge npDiff2; rw [hehi_eq]; simp [eOrigLo]; ring
    rw [hu_eq] at htel
    have h2 := le_trans htel.2 (mul_le_mul_of_nonneg_right hfrac (by linarith [hstep_pos, hEq_orig]))
    refine ⟨le_trans (fun j => (hemb j).monotone ((hB_sup j).monotone (show (⟨0 + 1, by omega⟩ : Fin (m_box + 2)) ≤ ⟨(z_lo j).1 + 1, by omega⟩ by simp only [Fin.le_def]; omega)))
        (by rw [hlo_eq]; intro j; simp only [eOrigLo, Bool.false_eq_true, ↓reduceIte]; exact le_rfl),
      le_trans (by
        rw [hehi_eq, hhi_eq]; intro j; by_cases hj : j = k₂
        · subst hj; simp only [Function.update_self, Fin.le_def]; omega
        · simp only [Function.update_of_ne hj]; exact le_rfl)
        (fun j => (hemb j).monotone ((hB_sup j).monotone (show (⟨(z_hi j).1 + 1, by omega⟩ : Fin (m_box + 2)) ≤ ⟨m_box - 1 + 1, by omega⟩ by simp only [Fin.le_def]; omega))),
      by linarith only [hM2_le10, h2, hEq_ret, hEq_orig, hstep_pos]⟩
  · set a := (emb k₂ (B_sup_int k₂ (z_lo k₂))).1
    set b := (us k₂).1
    have hab : a < b := by simpa [a, b, us, xs, hG] using hlt_k
    have hhi_eq : (fun j => emb j (B_sup_int j (z_hi j))) = us := by ext j; simp [us, xs, hG]
    have hlo_eq : (fun j => emb j (B_sup_int j (z_lo j))) = Function.update us k₂ ⟨a, by omega⟩ := by
      ext j; by_cases hj : j = k₂
      · subst hj; simp [a]
      · simp [hj, us, xs, hG, hz_other j hj]
    have htel := hlex2.telescope_le us (a := a) (b := b) hab (by omega)
    simp only [hG, ↓reduceIte, one_mul] at htel
    have hu_eq : Function.update us k₂ ⟨b, by omega⟩ = us := by ext j; by_cases hj : j = k₂ <;> simp [us, b, hj]
    have helo_eq : eOrigLo k₂ true us (by change 1 ≤ (us k₂).1; dsimp only [us]; have := hmargin_lo k₂ (xs k₂); omega) =
        Function.update us k₂ ⟨b - 1, by omega⟩ := by ext j; by_cases hj : j = k₂ <;> simp [eOrigLo, b, hj]
    have hb1 : b - 1 + 1 = b := by omega
    have hstep_pos : 0 < a2Edge (E₂ (eOrigLo k₂ true us (by change 1 ≤ (us k₂).1; dsimp only [us]; have := hmargin_lo k₂ (xs k₂); omega)) true) (E₂ (eOrigHi k₂ true us (by change (us k₂).1 + 1 < _; dsimp only [us]; have := hmargin_hi k₂ (xs k₂); omega)) true) := by
      have h1 := hlex2.hstep_pos us ⟨b - 1, by omega⟩ (by simp only [Fin.val_mk]; omega)
      simp only [hb1, hu_eq, one_mul] at h1
      have heq : a2Edge (E₂ (eOrigLo k₂ true us (by change 1 ≤ (us k₂).1; dsimp only [us]; have := hmargin_lo k₂ (xs k₂); omega)) true) (E₂ (eOrigHi k₂ true us (by change (us k₂).1 + 1 < _; dsimp only [us]; have := hmargin_hi k₂ (xs k₂); omega)) true) =
          (E₂ us true).supportDeriv2 (piU T / 2) / 2 -
          (E₂ (Function.update us k₂ ⟨b - 1, by omega⟩) true).supportDeriv2 (piU T / 2) / 2 := by
        unfold a2Edge npDiff2; rw [helo_eq]; simp [eOrigHi]; ring
      linarith
    have hEq_ret : a2Edge (E₃ (fun j => B_sup_int j (z_lo j)) true) (E₃ (fun j => B_sup_int j (z_hi j)) true) =
        (E₂ us true).supportDeriv2 (piU T / 2) / 2 -
        (E₂ (Function.update us k₂ ⟨a, by omega⟩) true).supportDeriv2 (piU T / 2) / 2 := by
      unfold a2Edge npDiff2 E₃; rw [hlo_eq, hhi_eq]; simp; ring
    have hEq_orig : a2Edge (E₂ (eOrigLo k₂ true us (by change 1 ≤ (us k₂).1; dsimp only [us]; have := hmargin_lo k₂ (xs k₂); omega)) true) (E₂ (eOrigHi k₂ true us (by change (us k₂).1 + 1 < _; dsimp only [us]; have := hmargin_hi k₂ (xs k₂); omega)) true) =
        (E₂ us true).supportDeriv2 (piU T / 2) / 2 -
        (E₂ (Function.update us k₂ ⟨b - 1, by omega⟩) true).supportDeriv2 (piU T / 2) / 2 := by
      unfold a2Edge npDiff2; rw [helo_eq]; simp [eOrigHi]; ring
    rw [hu_eq] at htel
    have h2 := le_trans htel.2 (mul_le_mul_of_nonneg_right hfrac (by linarith [hstep_pos, hEq_orig]))
    refine ⟨le_trans (fun j => (hemb j).monotone ((hB_sup j).monotone (show (⟨0 + 1, by omega⟩ : Fin (m_box + 2)) ≤ ⟨(z_lo j).1 + 1, by omega⟩ by simp only [Fin.le_def]; omega)))
        (by
          rw [helo_eq, hlo_eq]; intro j; by_cases hj : j = k₂
          · subst hj; simp only [Function.update_self, Fin.le_def]; omega
          · simp only [Function.update_of_ne hj]; exact le_rfl),
      le_trans (by rw [hhi_eq]; intro j; simp only [eOrigHi, ↓reduceIte]; exact le_rfl)
        (fun j => (hemb j).monotone ((hB_sup j).monotone (show (⟨(z_hi j).1 + 1, by omega⟩ : Fin (m_box + 2)) ≤ ⟨m_box - 1 + 1, by omega⟩ by simp only [Fin.le_def]; omega))),
      by linarith only [hM2_le10, h2, hEq_ret, hEq_orig, hstep_pos]⟩

/-- Helper: `M2Box(B_int) ≤ (1 / 10^21) * a2(e_orig(v))` when `B_int` is separated by `≥ 4` `S₃`-slices
from `v` on the dominant `k₂`-side (`C₁ ≥ 10^8 - 1`). -/
lemma M2Box_le_21_of_k2_sep {T : UltraTree} {m_box M₂ M₃ : ℕ}
    {E₂ : (Fin 3 → Fin M₂) → Bool → ShapeEllipseU T}
    (hHQ₂ : IsHQuad T m_box M₂ E₂)
    {k₂ : Fin 3} {C₁ : ℝ} {isGrow₂ : Bool} (hC₁ : 10 ^ 8 - 1 ≤ C₁)
    (hlex2 : IsLexFactor T M₂ (fun z => (E₂ z true).supportDeriv2 (piU T / 2) / 2) k₂ 1 C₁ isGrow₂)
    (emb : Fin 3 → Fin M₃ → Fin M₂) (hemb : ∀ j, StrictMono (emb j))
    (hmargin_lo : ∀ j (i : Fin M₃), m_box + 2 ≤ (emb j i).1)
    (hmargin_hi : ∀ j (i : Fin M₃), (emb j i).1 + m_box + 2 < M₂)
    (B : Fin 3 → Fin (m_box + 2) → Fin M₃) (hB : ∀ j, StrictMono (B j))
    (v : Fin 3 → Fin M₃)
    (hsep : if isGrow₂
      then (B k₂ ⟨m_box, by have := hHQ₂.hm_box; have := mCoreHQ_ge_25; omega⟩).1 + 4 ≤ (v k₂).1
      else (v k₂).1 + 4 ≤ (B k₂ ⟨1, by have := hHQ₂.hm_box; have := mCoreHQ_ge_25; omega⟩).1) :
    let hm : 1 ≤ m_box := by have := hHQ₂.hm_box; have := mCoreHQ_ge_25; omega
    let E₃ : (Fin 3 → Fin M₃) → Bool → ShapeEllipseU T := fun x a => E₂ (fun j => emb j (x j)) a
    let B_int : Fin 3 → Fin m_box → Fin M₃ := fun j i => B j ⟨i.1 + 1, by omega⟩
    let u := fun j => emb j (v j)
    let eL := eOrigLo k₂ isGrow₂ u (by change 1 ≤ (u k₂).1; dsimp only [u]; have := hmargin_lo k₂ (v k₂); omega)
    let eH := eOrigHi k₂ isGrow₂ u (by change (u k₂).1 + 1 < _; dsimp only [u]; have := hmargin_hi k₂ (v k₂); omega)
    M2Box hm E₃ B_int ≤ (1 / 10 ^ 23 : T.carrier) * a2Edge (E₂ eL true) (E₂ eH true) := by
  have hm25 : 25 ≤ m_box := le_trans mCoreHQ_ge_25 hHQ₂.hm_box
  have hm : 1 ≤ m_box := by omega
  obtain ⟨xs, hxs_lo, hxs_hi, hcap⟩ := hquad_unrot_box_cap hHQ₂ hC₁ hlex2 emb hemb hmargin_lo hmargin_hi B hB
  have hstrict_gap : ∀ (p q : Fin M₃) (d : ℕ), p.1 + d ≤ q.1 → (emb k₂ p).1 + d ≤ (emb k₂ q).1 := by
    intro p q d; induction d generalizing p with
    | zero => intro h; exact (hemb k₂).monotone (Fin.le_def.mpr (by omega))
    | succ d ih =>
      intro h; have h1 : (emb k₂ p).1 + 1 ≤ (emb k₂ ⟨p.1 + 1, by omega⟩).1 := hemb k₂ (by simp only [Fin.lt_def]; omega)
      have h2 := ih ⟨p.1 + 1, by omega⟩ (by simp; omega); omega
  have hC1_ge : (10 ^ 7 : T.carrier) ≤ ofReal T C₁ := by
    have h := (ofReal_le_iff T).mpr (show (10 ^ 7 : ℝ) ≤ C₁ by linarith); rwa [map_pow, map_ofNat] at h
  have hC1_4 : (10 ^ 28 : T.carrier) ≤ (ofReal T C₁) ^ 4 := by
    have h1 := pow_le_pow_left₀ (by positivity) hC1_ge 4
    have h2 : ((10 ^ 7 : T.carrier)) ^ 4 = 10 ^ 28 := by norm_num
    linarith
  set u := fun j => emb j (v j)
  set us := fun j => emb j (xs j)
  cases hG : isGrow₂ <;> rw [hG] at hsep
  · have hlo_k : (emb k₂ (B k₂ ⟨1, by omega⟩)).1 ≤ (us k₂).1 := by simpa [eOrigLo, hG] using hxs_lo k₂
    have hgap : (u k₂).1 + 4 ≤ (us k₂).1 := by
      simp only [Bool.false_eq_true, ↓reduceIte] at hsep
      have := hstrict_gap (v k₂) (B k₂ ⟨1, by omega⟩) 4 hsep; dsimp only [u]; omega
    have hpow := isLexFactor_sep_step_pos (by linarith) hlex2 (x₁ := u) (x₂ := us)
      (t₁ := (u k₂).1) (t₂ := (us k₂).1) (d := 4) (by omega)
      (by dsimp only [u]; have := hmargin_hi k₂ (v k₂); omega) (by dsimp only [us]; have := hmargin_hi k₂ (xs k₂); omega) (by rw [hG]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    have hu_eq : Function.update u k₂ ⟨(u k₂).1, (u k₂).2⟩ = u := by ext j; by_cases hj : j = k₂ <;> simp [hj]
    have hus_eq : Function.update us k₂ ⟨(us k₂).1, (us k₂).2⟩ = us := by ext j; by_cases hj : j = k₂ <;> simp [hj]
    rw [hu_eq, hus_eq] at hpow
    have hstep_pos : 0 < a2Edge (E₂ (eOrigLo k₂ false us (by change 1 ≤ (us k₂).1; dsimp only [us]; have := hmargin_lo k₂ (xs k₂); omega)) true) (E₂ (eOrigHi k₂ false us (by change (us k₂).1 + 1 < _; dsimp only [us]; have := hmargin_hi k₂ (xs k₂); omega)) true) := by
      have := hlex2.hstep_pos us ⟨(us k₂).1, (us k₂).2⟩ (by dsimp only [us]; have := hmargin_hi k₂ (xs k₂); omega)
      rw [hus_eq, one_mul] at this
      have heq : a2Edge (E₂ (eOrigLo k₂ false us (by change 1 ≤ (us k₂).1; dsimp only [us]; have := hmargin_lo k₂ (xs k₂); omega)) true) (E₂ (eOrigHi k₂ false us (by change (us k₂).1 + 1 < _; dsimp only [us]; have := hmargin_hi k₂ (xs k₂); omega)) true) =
          (E₂ (Function.update us k₂ ⟨(us k₂).1 + 1, by dsimp only [us]; have := hmargin_hi k₂ (xs k₂); omega⟩) true).supportDeriv2 (piU T / 2) / 2 -
          (E₂ us true).supportDeriv2 (piU T / 2) / 2 := by unfold a2Edge npDiff2 eOrigLo eOrigHi; simp; ring
      linarith
    have heq_u : a2Edge (E₂ (eOrigLo k₂ false u (by change 1 ≤ (u k₂).1; dsimp only [u]; have := hmargin_lo k₂ (v k₂); omega)) true) (E₂ (eOrigHi k₂ false u (by change (u k₂).1 + 1 < _; dsimp only [u]; have := hmargin_hi k₂ (v k₂); omega)) true) =
        (E₂ (Function.update u k₂ ⟨(u k₂).1 + 1, by dsimp only [u]; have := hmargin_hi k₂ (v k₂); omega⟩) true).supportDeriv2 (piU T / 2) / 2 -
        (E₂ u true).supportDeriv2 (piU T / 2) / 2 := by unfold a2Edge npDiff2 eOrigLo eOrigHi; simp; ring
    have heq_us : a2Edge (E₂ (eOrigLo k₂ false us (by change 1 ≤ (us k₂).1; dsimp only [us]; have := hmargin_lo k₂ (xs k₂); omega)) true) (E₂ (eOrigHi k₂ false us (by change (us k₂).1 + 1 < _; dsimp only [us]; have := hmargin_hi k₂ (xs k₂); omega)) true) =
        (E₂ (Function.update us k₂ ⟨(us k₂).1 + 1, by dsimp only [us]; have := hmargin_hi k₂ (xs k₂); omega⟩) true).supportDeriv2 (piU T / 2) / 2 -
        (E₂ us true).supportDeriv2 (piU T / 2) / 2 := by unfold a2Edge npDiff2 eOrigLo eOrigHi; simp; ring
    have h28 := le_trans (mul_le_mul_of_nonneg_right hC1_4 (by linarith [hstep_pos, heq_us])) hpow
    rw [hG] at hcap; dsimp only; rw [heq_u]; linarith only [hcap, h28, heq_us, hstep_pos]
  · have hhi_k : (us k₂).1 ≤ (emb k₂ (B k₂ ⟨m_box, by omega⟩)).1 := by
      have h := hxs_hi k₂
      have hm1 : m_box - 1 + 1 = m_box := by omega
      simpa [eOrigHi, hG, hm1] using h
    have hgap : (us k₂).1 + 4 ≤ (u k₂).1 := by
      simp only [↓reduceIte] at hsep
      have := hstrict_gap (B k₂ ⟨m_box, by omega⟩) (v k₂) 4 hsep; dsimp only [u]; omega
    have hpow := isLexFactor_sep_step_pos (by linarith) hlex2 (x₁ := u) (x₂ := us)
      (t₁ := (u k₂).1 - 1) (t₂ := (us k₂).1 - 1) (d := 4) (by omega)
      (by dsimp only [u]; have := hmargin_lo k₂ (v k₂); have := hmargin_hi k₂ (v k₂); omega) (by dsimp only [us]; have := hmargin_lo k₂ (xs k₂); have := hmargin_hi k₂ (xs k₂); omega) (by simp only [hG, ↓reduceIte]; have := hgap; dsimp only [u, us] at this ⊢; have := hmargin_lo k₂ (v k₂); have := hmargin_lo k₂ (xs k₂); omega)
    have hu1 : (u k₂).1 - 1 + 1 = (u k₂).1 := by dsimp only [u]; have := hmargin_lo k₂ (v k₂); omega
    have hus1 : (us k₂).1 - 1 + 1 = (us k₂).1 := by dsimp only [us]; have := hmargin_lo k₂ (xs k₂); omega
    have hu_eq : Function.update u k₂ ⟨(u k₂).1 - 1 + 1, by omega⟩ = u := by ext j; by_cases hj : j = k₂ <;> simp [hj, hu1]
    have hus_eq : Function.update us k₂ ⟨(us k₂).1 - 1 + 1, by omega⟩ = us := by ext j; by_cases hj : j = k₂ <;> simp [hj, hus1]
    rw [hu_eq, hus_eq] at hpow
    have hstep_pos : 0 < a2Edge (E₂ (eOrigLo k₂ true us (by change 1 ≤ (us k₂).1; dsimp only [us]; have := hmargin_lo k₂ (xs k₂); omega)) true) (E₂ (eOrigHi k₂ true us (by change (us k₂).1 + 1 < _; dsimp only [us]; have := hmargin_hi k₂ (xs k₂); omega)) true) := by
      have := hlex2.hstep_pos us ⟨(us k₂).1 - 1, by omega⟩ (by simp only [Fin.val_mk]; omega)
      rw [hus_eq, one_mul] at this
      have heq : a2Edge (E₂ (eOrigLo k₂ true us (by change 1 ≤ (us k₂).1; dsimp only [us]; have := hmargin_lo k₂ (xs k₂); omega)) true) (E₂ (eOrigHi k₂ true us (by change (us k₂).1 + 1 < _; dsimp only [us]; have := hmargin_hi k₂ (xs k₂); omega)) true) =
          (E₂ us true).supportDeriv2 (piU T / 2) / 2 -
          (E₂ (Function.update us k₂ ⟨(us k₂).1 - 1, by omega⟩) true).supportDeriv2 (piU T / 2) / 2 := by
        unfold a2Edge npDiff2 eOrigLo eOrigHi; simp; ring
      linarith
    have heq_u : a2Edge (E₂ (eOrigLo k₂ true u (by change 1 ≤ (u k₂).1; dsimp only [u]; have := hmargin_lo k₂ (v k₂); omega)) true) (E₂ (eOrigHi k₂ true u (by change (u k₂).1 + 1 < _; dsimp only [u]; have := hmargin_hi k₂ (v k₂); omega)) true) =
        (E₂ u true).supportDeriv2 (piU T / 2) / 2 -
        (E₂ (Function.update u k₂ ⟨(u k₂).1 - 1, by omega⟩) true).supportDeriv2 (piU T / 2) / 2 := by
      unfold a2Edge npDiff2 eOrigLo eOrigHi; simp; ring
    have heq_us : a2Edge (E₂ (eOrigLo k₂ true us (by change 1 ≤ (us k₂).1; dsimp only [us]; have := hmargin_lo k₂ (xs k₂); omega)) true) (E₂ (eOrigHi k₂ true us (by change (us k₂).1 + 1 < _; dsimp only [us]; have := hmargin_hi k₂ (xs k₂); omega)) true) =
        (E₂ us true).supportDeriv2 (piU T / 2) / 2 -
        (E₂ (Function.update us k₂ ⟨(us k₂).1 - 1, by omega⟩) true).supportDeriv2 (piU T / 2) / 2 := by
      unfold a2Edge npDiff2 eOrigLo eOrigHi; simp; ring
    have h28 := le_trans (mul_le_mul_of_nonneg_right hC1_4 (by linarith [hstep_pos, heq_us])) hpow
    rw [hG] at hcap; dsimp only; rw [heq_u]; linarith only [hcap, h28, heq_us, hstep_pos]


end EllipseOrders
