module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.HQuadStep3A

@[expose] public section

noncomputable section

namespace EllipseOrders

open Filter UltraTree ShapeEllipseU

private lemma isLexFactor_retained_step_ratio {T : UltraTree} {M₂ M_cur : ℕ}
    {g : (Fin 3 → Fin M₂) → T.carrier} {C₁ : ℝ} {isGrow : Bool}
    (hC₁ : 1000 ≤ C₁) (hlex : IsLexFactor T M₂ g 0 1 C₁ isGrow)
    (emb : Fin 3 → Fin M_cur → Fin M₂) (hemb : ∀ j, StrictMono (emb j))
    (v : Fin 3 → Fin M_cur)
    (hlo : 1 ≤ (emb 0 (v 0)).1) (hhi : (emb 0 (v 0)).1 + 1 < M₂)
    (hv : if isGrow then 1 ≤ (v 0).1 else (v 0).1 + 1 < M_cur) :
    let r_lo : Fin 3 → Fin M_cur := if hG : isGrow then Function.update v 0 ⟨(v 0).1 - 1, by simp [hG] at hv; omega⟩ else v
    let r_hi : Fin 3 → Fin M_cur := if hG : isGrow then v else Function.update v 0 ⟨(v 0).1 + 1, by simp [hG] at hv; exact hv⟩
    let u := fun j => emb j (v j)
    let u_lo := fun j => emb j (r_lo j)
    let u_hi := fun j => emb j (r_hi j)
    0 < g (eOrigHi 0 isGrow u hhi) - g (eOrigLo 0 isGrow u hlo) ∧
    (99 / 100 : T.carrier) * (g (eOrigHi 0 isGrow u hhi) - g (eOrigLo 0 isGrow u hlo)) ≤ g u_hi - g u_lo ∧
    g u_hi - g u_lo ≤ (101 / 100 : T.carrier) * (g (eOrigHi 0 isGrow u hhi) - g (eOrigLo 0 isGrow u hlo)) := by
  have hfrac : ofReal T (C₁ / (C₁ - 1)) ≤ (101 / 100 : T.carrier) := by
    have hR : C₁ / (C₁ - 1) ≤ 101 / 100 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h101 : ofReal T (101 / 100 : ℝ) = (101 / 100 : T.carrier) := by rw [map_div₀, map_ofNat, map_ofNat]
    exact le_trans ((ofReal_le_iff T).mpr hR) h101.le
  set u := fun j => emb j (v j)
  cases isGrow <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢
  · set a := (u 0).1
    set v_hi : Fin 3 → Fin M_cur := Function.update v 0 ⟨(v 0).1 + 1, hv⟩
    set b := (emb 0 (v_hi 0)).1
    have hab : a < b := hemb 0 (by simp only [v_hi, Function.update_self, Fin.lt_def]; omega)
    have htel := hlex.telescope_le u (a := a) (b := b) hab (emb 0 (v_hi 0)).2
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at htel
    have hu_eq : Function.update u 0 ⟨a, (u 0).2⟩ = u := by ext j; by_cases hj : j = 0 <;> simp [u, a, hj]
    have hhi_eq : (fun j => emb j (v_hi j)) = Function.update u 0 ⟨b, (emb 0 (v_hi 0)).2⟩ := by
      ext j; by_cases hj : j = 0
      · subst hj; simp [b]
      · simp [v_hi, u, hj]
    have hehi_eq : eOrigHi 0 false u hhi = Function.update u 0 ⟨a + 1, hhi⟩ := by
      ext j; by_cases hj : j = 0 <;> simp [eOrigHi, a, hj]
    have helo_eq : eOrigLo 0 false u hlo = u := by ext j; simp [eOrigLo]
    have hpos : 0 < g (Function.update u 0 ⟨a + 1, hhi⟩) - g u := by
      have := hlex.hstep_pos u ⟨a, (u 0).2⟩ hhi; rwa [hu_eq, one_mul] at this
    rw [hu_eq] at htel
    simp only [↓reduceDIte, Bool.false_eq_true]
    change 0 < g (eOrigHi 0 false u hhi) - g (eOrigLo 0 false u hlo) ∧
      (99 / 100 : T.carrier) * (g (eOrigHi 0 false u hhi) - g (eOrigLo 0 false u hlo)) ≤ g (fun j => emb j (v_hi j)) - g u ∧
      g (fun j => emb j (v_hi j)) - g u ≤ (101 / 100 : T.carrier) * (g (eOrigHi 0 false u hhi) - g (eOrigLo 0 false u hlo))
    rw [helo_eq, hehi_eq, hhi_eq]
    have h2 := le_trans htel.2 (mul_le_mul_of_nonneg_right hfrac hpos.le)
    exact ⟨hpos, by linarith only [htel.1, hpos], h2⟩
  · set b := (u 0).1
    set v_lo : Fin 3 → Fin M_cur := Function.update v 0 ⟨(v 0).1 - 1, by omega⟩
    set a := (emb 0 (v_lo 0)).1
    have hab : a < b := hemb 0 (by simp only [v_lo, Function.update_self, Fin.lt_def]; omega)
    have htel := hlex.telescope_le u (a := a) (b := b) hab (u 0).2
    simp only [↓reduceIte, one_mul] at htel
    have hu_eq : Function.update u 0 ⟨b, (u 0).2⟩ = u := by ext j; by_cases hj : j = 0 <;> simp [u, b, hj]
    have hlo_eq : (fun j => emb j (v_lo j)) = Function.update u 0 ⟨a, (emb 0 (v_lo 0)).2⟩ := by
      ext j; by_cases hj : j = 0
      · subst hj; simp [a]
      · simp [v_lo, u, hj]
    have helo_eq : eOrigLo 0 true u hlo = Function.update u 0 ⟨b - 1, by omega⟩ := by
      ext j; by_cases hj : j = 0 <;> simp [eOrigLo, b, hj]
    have hehi_eq : eOrigHi 0 true u hhi = u := by ext j; simp [eOrigHi]
    have hb1 : b - 1 + 1 = b := by omega
    have hpos : 0 < g u - g (Function.update u 0 ⟨b - 1, by omega⟩) := by
      have := hlex.hstep_pos u ⟨b - 1, by omega⟩ (by dsimp; omega)
      simp only [hb1, hu_eq, one_mul] at this; exact this
    rw [hu_eq] at htel
    simp only [↓reduceDIte]
    change 0 < g (eOrigHi 0 true u hhi) - g (eOrigLo 0 true u hlo) ∧
      (99 / 100 : T.carrier) * (g (eOrigHi 0 true u hhi) - g (eOrigLo 0 true u hlo)) ≤ g u - g (fun j => emb j (v_lo j)) ∧
      g u - g (fun j => emb j (v_lo j)) ≤ (101 / 100 : T.carrier) * (g (eOrigHi 0 true u hhi) - g (eOrigLo 0 true u hlo))
    rw [helo_eq, hehi_eq, hlo_eq]
    have h2 := le_trans htel.2 (mul_le_mul_of_nonneg_right hfrac hpos.le)
    exact ⟨hpos, by linarith only [htel.1, hpos], h2⟩

set_option maxHeartbeats 2400000 in
/-- **Pass 2 of Theorem 4.4 (`Step 3.5`)**: Given `cStar` pinned by Pass 1 on `S_{Pass2} ⊆ S_3`
with `IsInfinitesimal cStar`, uniform `|cStar| ≤ 10⁻⁶ ρ_Δ(e_orig(u))`, box quadratic-dominance
transfer `a4Box * cStar² ≪ M2Box`, and `(eq:hs15)` on `S_3`, rotate `S_{Pass2}` by `R_{cStar}`
and derive `False` via either Step 2 (`k₀' ≠ 0 ∨ isGrow₀' ≠ isGrow₀`) or Pass 2 `(eq:pin4)`. -/
private lemma hquad_step3_pass2 {T : UltraTree} {m_box L_2 L_3 L_P2 L_P2_in L_fin : ℕ}
    (hm_box : mCoreHQ ≤ m_box)
    (hLfin : L_fin = 4 * m_box + 40)
    (hLP2i_ge : L_fin ≤ L_P2_in)
    (hLP2_eq : L_P2 = L_P2_in + 2 * m_box + 6)
    (hLP2_lex : ∀ (T : UltraTree) (f : (Fin 3 → Fin L_P2_in) → T.carrier),
      (∀ (ι : Fin 3 → Fin L_fin → Fin L_P2_in), (∀ j, StrictMono (ι j)) →
        ∃ (x y : Fin 3 → Fin L_fin), f (fun j => ι j (x j)) ≠ f (fun j => ι j (y j))) →
      ∃ (ι : Fin 3 → Fin L_fin → Fin L_P2_in) (k₁ : Fin 3) (sgn : T.carrier) (isGrow : Bool),
        (∀ j, StrictMono (ι j)) ∧ (Monotone f → sgn = 1) ∧
        IsLexFactor T L_fin (fun x => f (fun j => ι j (x j))) k₁ sgn (10 ^ 8 + 10) isGrow)
    {E₂ : (Fin 3 → Fin L_2) → Bool → ShapeEllipseU T}
    (hHQ₂ : IsHQuad T m_box L_2 E₂)
    {C₂ : ℝ} (hC₂ : 10 ^ 8 - 1 ≤ C₂) {isGrow₀ : Bool}
    (hlex2_raw : IsLexFactor T L_2 (fun z => (E₂ z true).supportDeriv2 (piU T / 2) / 2) 0 1 C₂ isGrow₀)
    (emb3 : Fin 3 → Fin L_3 → Fin L_2) (hemb3 : ∀ j, StrictMono (emb3 j))
    (hlo3 : ∀ j (i : Fin L_3), m_box + 2 ≤ (emb3 j i).1)
    (hhi3 : ∀ j (i : Fin L_3), (emb3 j i).1 + m_box + 2 < L_2)
    (emb_P2 : Fin 3 → Fin L_P2 → Fin L_3) (hemb_P2 : ∀ j, StrictMono (emb_P2 j))
    (cq3 : (Fin 3 → Fin L_3) → T.carrier)
    (horig3 : ∀ v : Fin 3 → Fin L_3,
      let u := fun j => emb3 j (v j)
      let eL := eOrigLo 0 isGrow₀ u (by change 1 ≤ (u 0).1; dsimp only [u]; have := hlo3 0 (v 0); omega)
      let eH := eOrigHi 0 isGrow₀ u (by change (u 0).1 + 1 < _; dsimp only [u]; have := hhi3 0 (v 0); omega)
      let A := E₂ eL true; let B := E₂ eH true
      0 < a2Edge A B ∧
      a0Edge A B * supportMaxDiff A B ≤ (1 / 10 ^ 12 : T.carrier) * a2Edge A B ^ 2 ∧
      0 < sqrtU T (a2Edge A B / supportMaxDiff A B) ∧
      npDiff1 A B (cq3 v) = 0 ∧
      |cq3 v| ≤ (6 / 100 : T.carrier) * (sqrtU T (a2Edge A B / supportMaxDiff A B) / 1000))
    (cStar : T.carrier) (hc_inf : IsInfinitesimal cStar)
    (hP1_box_tr : ∀ (B : Fin 3 → Fin (m_box + 2) → Fin L_P2) (_hB : ∀ j, StrictMono (B j)),
      let hm1 : 1 ≤ m_box := by have := hm_box; have := mCoreHQ_ge_25; omega
      let E_P2 : (Fin 3 → Fin L_P2) → Bool → ShapeEllipseU T := fun x a => E₂ (fun j => emb3 j (emb_P2 j (x j))) a
      let B_int : Fin 3 → Fin m_box → Fin L_P2 := fun j i => B j ⟨i.1 + 1, by omega⟩
      IsLittleO (a4Box hm1 E_P2 B_int * cStar ^ 2) (M2Box hm1 E_P2 B_int))
    (hc_unif : ∀ u : Fin 3 → Fin L_P2,
      let u2 := fun j => emb3 j (emb_P2 j (u j))
      let A := E₂ (eOrigLo 0 isGrow₀ u2 (by change 1 ≤ (u2 0).1; dsimp only [u2]; have := hlo3 0 (emb_P2 0 (u 0)); omega)) true
      let B := E₂ (eOrigHi 0 isGrow₀ u2 (by change (u2 0).1 + 1 < _; dsimp only [u2]; have := hhi3 0 (emb_P2 0 (u 0)); omega)) true
      |cStar| ≤ (1 / 10 ^ 6 : T.carrier) * sqrtU T (a2Edge A B / supportMaxDiff A B))
    {k_c : Fin 3}
    (hhs15_3 : (∀ v : Fin 3 → Fin L_3, cq3 v = cStar) ∨
      (∀ v₁ v₂ : Fin 3 → Fin L_3, (v₁ k_c).1 + 2 ≤ (v₂ k_c).1 →
        15 * min |cq3 v₁ - cStar| |cq3 v₂ - cStar| < |cq3 v₂ - cq3 v₁|))
    (c_ρ : Fin 3 → Int) (hc_ρ : ∀ j, c_ρ j = -1 ∨ c_ρ j = 0 ∨ c_ρ j = 1)
    (hK3 : ∀ (j : Fin 3) (x y : Fin 3 → Fin L_3), (∀ i, i ≠ j → x i = y i) → x j < y j →
      let r3 := fun w : Fin 3 → Fin L_3 =>
        let uw := fun i => emb3 i (w i)
        sqrtU T (a2Edge (E₂ (eOrigLo 0 isGrow₀ uw (by change 1 ≤ (uw 0).1; dsimp only [uw]; have := hlo3 0 (w 0); omega)) true)
                        (E₂ (eOrigHi 0 isGrow₀ uw (by change (uw 0).1 + 1 < _; dsimp only [uw]; have := hhi3 0 (w 0); omega)) true) /
          supportMaxDiff (E₂ (eOrigLo 0 isGrow₀ uw (by change 1 ≤ (uw 0).1; dsimp only [uw]; have := hlo3 0 (w 0); omega)) true)
                         (E₂ (eOrigHi 0 isGrow₀ uw (by change (uw 0).1 + 1 < _; dsimp only [uw]; have := hhi3 0 (w 0); omega)) true))
      (c_ρ j = 1 → (10 ^ 10 : T.carrier) * r3 x < r3 y) ∧
      (c_ρ j = -1 → (10 ^ 10 : T.carrier) * r3 y < r3 x) ∧
      (c_ρ j = 0 → r3 x ≤ (10 ^ 10 : T.carrier) * r3 y ∧ r3 y ≤ (10 ^ 10 : T.carrier) * r3 x)) :
    False := by
  have hm25 : 25 ≤ m_box := le_trans mCoreHQ_ge_25 hm_box
  have hm1 : 1 ≤ m_box := by omega
  have hmono₂ : ∀ u v, u ≤ v → (E₂ u true).toSet ⊆ (E₂ v true).toSet := fun u v huv =>
    (hHQ₂.order_emb u v true true).mp ⟨huv, Or.inr rfl⟩
  obtain ⟨sB₂, hsB₂0, hsB₂_inf, hnd₂⟩ := hHQ₂.has_sliceB_nearDisk
  have hsB₂_sm : sB₂ ≤ (1 / 100000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB₂_inf) (1 / 100000) (by norm_num)
    rw [abs_of_nonneg hsB₂0, map_div₀, map_one, map_ofNat] at h; exact h.le
  let emb_P2_2 : Fin 3 → Fin L_P2 → Fin L_2 := fun j t => emb3 j (emb_P2 j t)
  have hemb_P2_2 : ∀ j, StrictMono (emb_P2_2 j) := fun j a b h => hemb3 j (hemb_P2 j h)
  let E_P2 : (Fin 3 → Fin L_P2) → Bool → ShapeEllipseU T := fun x a => E₂ (fun j => emb_P2_2 j (x j)) a
  have hHQ_P2 : IsHQuad T m_box L_P2 E_P2 := hHQ₂.restrict emb_P2_2 hemb_P2_2
  obtain ⟨hHQ_P2_rot, hM2_rot_range, hinv2_P2⟩ := hquad_rot_invariance hHQ_P2 cStar hc_inf hP1_box_tr
  let E_P2_rot : (Fin 3 → Fin L_P2) → Bool → ShapeEllipseU T := fun x a => rotNP (E_P2 x a) cStar
  -- Line-wise rotation covariance on ALL `u ∈ S_{Pass2}`!
  have hcov_P2 : ∀ u : Fin 3 → Fin L_P2,
      let u2 := fun j => emb_P2_2 j (u j)
      let A := E₂ (eOrigLo 0 isGrow₀ u2 (by change 1 ≤ (u2 0).1; dsimp only [u2, emb_P2_2]; have := hlo3 0 (emb_P2 0 (u 0)); omega)) true
      let B := E₂ (eOrigHi 0 isGrow₀ u2 (by change (u2 0).1 + 1 < _; dsimp only [u2, emb_P2_2]; have := hhi3 0 (emb_P2 0 (u 0)); omega)) true
      let Ar := rotNP A cStar; let Br := rotNP B cStar
      (999 / 1000 : T.carrier) * a2Edge A B < a2Edge Ar Br ∧
      a2Edge Ar Br < (1001 / 1000 : T.carrier) * a2Edge A B ∧
      (999 / 1000 : T.carrier) * sqrtU T (a2Edge A B / supportMaxDiff A B) < sqrtU T (a2Edge Ar Br / supportMaxDiff Ar Br) ∧
      sqrtU T (a2Edge Ar Br / supportMaxDiff Ar Br) < (1001 / 1000 : T.carrier) * sqrtU T (a2Edge A B / supportMaxDiff A B) ∧
      a0Edge Ar Br * supportMaxDiff Ar Br < (1 / 10 ^ 10 : T.carrier) * a2Edge Ar Br ^ 2 ∧
      npDiff1 Ar Br (cq3 (fun j => emb_P2 j (u j)) - cStar) = 0 ∧
      |cq3 (fun j => emb_P2 j (u j)) - cStar| < sqrtU T (a2Edge Ar Br / supportMaxDiff Ar Br) / 1000 := fun u => by
    have hi := horig3 (fun j => emb_P2 j (u j))
    exact lem_4_3_rot_covariance _ _ sB₂ cStar hsB₂0 hsB₂_sm
      (hmono₂ _ _ (eOrigLo_le_eOrigHi 0 isGrow₀ _ _ _)) (hHQ₂.sliceB_disk _) (hnd₂ _) (hnd₂ _)
      hi.1 hi.2.1 (hc_unif u) hi.2.2.2.2 hi.2.2.2.1
  -- Re-extract `h₀^{rot}` on the inner `[m_box + 3, L_P2 - m_box - 4]³` (`L_P2_in`) of `E_P2_rot` via `hLP2_lex` (`C' = 10^8`)!
  let emb_in : Fin 3 → Fin L_P2_in → Fin L_P2 := fun _ t => ⟨t.1 + m_box + 3, by omega⟩
  have hemb_in : ∀ j, StrictMono (emb_in j) := fun _ _ _ h => by simp only [emb_in, Fin.lt_def] at h ⊢; omega
  have hh0r_nonconst : ∀ (ι : Fin 3 → Fin L_fin → Fin L_P2_in), (∀ j, StrictMono (ι j)) →
      ∃ x y : Fin 3 → Fin L_fin, (E_P2_rot (fun j => emb_in j (ι j (x j))) true).supportFn (0, 1) ≠
        (E_P2_rot (fun j => emb_in j (ι j (y j))) true).supportFn (0, 1) := by
    intro ι hι; by_contra hconst; push Not at hconst
    have hHQ' := (hHQ_P2_rot.restrict emb_in hemb_in).restrict ι hι
    let ιc : Fin 3 → Fin mCoreHQ → Fin L_fin := fun _ i => ⟨i.1, by omega⟩
    have hιc : ∀ j, StrictMono (ιc j) := fun _ _ _ h => h
    obtain ⟨x, y, hne⟩ := mCoreHQ_support_nonconst (E := fun x => E_P2_rot (fun j => emb_in j (ι j (ιc j (x j)))) true)
      (fun x y => by
        dsimp only [E_P2_rot]
        rw [← hHQ'.order_emb (fun j => ιc j (x j)) (fun j => ιc j (y j)) true true]; simp only [or_true, and_true]
        exact ⟨fun h j => (hιc j).monotone (h j), fun h j => (hιc j).le_iff_le.mp (h j)⟩)
      (0, 1) (by norm_num)
    exact hne (hconst _ _)
  obtain ⟨ι_rot0, k₀', sgn₀', isGrow₀', hι_rot0, hsgn₀'_val, hlex0_rot⟩ :=
    hLP2_lex T (fun z => (E_P2_rot (fun j => emb_in j (z j)) true).supportFn (0, 1)) hh0r_nonconst
  let ι_rot : Fin 3 → Fin L_fin → Fin L_P2 := fun j t => emb_in j (ι_rot0 j t)
  have hι_rot : ∀ j, StrictMono (ι_rot j) := fun j a b h => hemb_in j (hι_rot0 j h)
  have hι_rot_lo : ∀ j (t : Fin L_fin), m_box + 2 ≤ (ι_rot j t).1 := fun j t => by simp [ι_rot, emb_in]; omega
  have hι_rot_hi : ∀ j (t : Fin L_fin), (ι_rot j t).1 + m_box + 2 < L_P2 := fun j t => by simp [ι_rot, emb_in]; omega
  have hsgn₀'_pos : sgn₀' = 1 :=
    hsgn₀'_val (fun x y hxy => (subset_iff_supportFn_le T _ _).mp
      ((hHQ_P2_rot.order_emb _ _ true true).mp ⟨fun j => (hemb_in j).monotone (hxy j), Or.inr rfl⟩) (0, 1))
  rw [hsgn₀'_pos] at hlex0_rot
  by_cases hpass2_step2 : k₀' ≠ 0 ∨ isGrow₀' ≠ isGrow₀
  · -- Permute `k₀' ↦ 0` via `π' := Equiv.swap k₀' 0` and apply `hquad_step2_refute` to `E₂_rot := rotNP (E₂ ·) cStar`!
    let π' : Equiv.Perm (Fin 3) := Equiv.swap k₀' 0
    have hπ'_k : π' k₀' = 0 := Equiv.swap_apply_left k₀' 0
    have hπ'_invol : ∀ j, π' (π' j) = j := fun j => Equiv.swap_apply_self k₀' 0 j
    let E₂_rot_p : (Fin 3 → Fin L_2) → Bool → ShapeEllipseU T := fun x a => rotNP (E₂ (fun j => x (π' j)) a) cStar
    let emb_rot_p : Fin 3 → Fin L_fin → Fin L_2 := fun j t => emb_P2_2 (π' j) (ι_rot (π' j) t)
    have hemb_rot_p : ∀ j, StrictMono (emb_rot_p j) := fun j a b h => hemb_P2_2 (π' j) (hι_rot (π' j) h)
    have hHQ_rot_p : IsHQuad T m_box L_fin (fun x a => E₂_rot_p (fun j => emb_rot_p j (x j)) a) := by
      have h1 := (hHQ_P2_rot.restrict ι_rot hι_rot).permute π'
      have heq : (fun (x : Fin 3 → Fin L_fin) a => E₂_rot_p (fun j => emb_rot_p j (x j)) a) =
          fun (x : Fin 3 → Fin L_fin) a => E_P2_rot (fun j => ι_rot j (x (π' j))) a := by
        funext x a; dsimp only [E₂_rot_p, emb_rot_p, E_P2_rot, E_P2]; congr 3; ext j; rw [hπ'_invol]
      rw [heq]; exact h1
    have hlex0_rot_p : IsLexFactor T L_fin (fun x => (E₂_rot_p (fun j => emb_rot_p j (x j)) true).supportFn (0, 1)) 0 1 (10 ^ 8 + 10) isGrow₀' := by
      have h1 := hlex0_rot.permute π'
      rw [hπ'_k] at h1
      have heq : (fun (x : Fin 3 → Fin L_fin) => (E₂_rot_p (fun j => emb_rot_p j (x j)) true).supportFn (0, 1)) =
          fun (x : Fin 3 → Fin L_fin) => (E_P2_rot (fun j => emb_in j (ι_rot0 j (x (π' j)))) true).supportFn (0, 1) := by
        funext x; dsimp only [E₂_rot_p, emb_rot_p, E_P2_rot, E_P2, ι_rot]; congr 4; ext j; rw [hπ'_invol]
      rw [heq]; exact h1
    have hord₂_p : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E₂_rot_p x a).toSet ⊆ (E₂_rot_p y b).toSet := fun x y a b => by
      dsimp only [E₂_rot_p, rotNP]; rw [rotate_subset_iff, ← hHQ₂.order_emb]
      exact ⟨fun ⟨h, hab⟩ => ⟨fun j => h (π' j), hab⟩, fun ⟨h, hab⟩ => ⟨fun j => by simpa [hπ'_invol] using h (π' j), hab⟩⟩
    have hdisk₂_p : ∀ z, (E₂_rot_p z true).toSet ⊆ unitDisk2DU T := fun z => by
      dsimp only [E₂_rot_p]; rw [← rotNP_unitDisk cStar]; exact (rotNP_subset_iff _ _ cStar).mpr (by rw [unitDisk_toSet]; exact hHQ₂.sliceB_disk _)
    have hnd₂_p : ∃ sB : T.carrier, 0 ≤ sB ∧ IsInfinitesimal sB ∧ ∀ z, (E₂_rot_p z true).nearDisk sB :=
      ⟨sB₂, hsB₂0, hsB₂_inf, fun z => rotNP_nearDisk (hnd₂ _) cStar⟩
    have hsw_e : ∀ v : Fin 3 → Fin L_fin,
        let u := fun j => emb_rot_p j (v j)
        let u0 := fun j => emb_P2_2 j (ι_rot j (v (π' j)))
        (fun j => eOrigLo (π' 0) isGrow₀ u (by change 1 ≤ (emb_P2_2 (π' (π' 0)) (ι_rot (π' (π' 0)) (v (π' 0)))).1; rw [hπ'_invol]; dsimp only [emb_P2_2]; have := hlo3 0 (emb_P2 0 (ι_rot 0 (v (π' 0)))); omega) (π' j)) =
          eOrigLo 0 isGrow₀ u0 (by change 1 ≤ (emb_P2_2 0 (ι_rot 0 (v (π' 0)))).1; dsimp only [emb_P2_2]; have := hlo3 0 (emb_P2 0 (ι_rot 0 (v (π' 0)))); omega) ∧
        (fun j => eOrigHi (π' 0) isGrow₀ u (by change (emb_P2_2 (π' (π' 0)) (ι_rot (π' (π' 0)) (v (π' 0)))).1 + 1 < L_2; rw [hπ'_invol]; dsimp only [emb_P2_2]; have := hhi3 0 (emb_P2 0 (ι_rot 0 (v (π' 0)))); omega) (π' j)) =
          eOrigHi 0 isGrow₀ u0 (by change (emb_P2_2 0 (ι_rot 0 (v (π' 0)))).1 + 1 < L_2; dsimp only [emb_P2_2]; have := hhi3 0 (emb_P2 0 (ι_rot 0 (v (π' 0)))); omega) := fun v => by
      constructor <;> (ext j; cases isGrow₀ <;> by_cases hj : j = 0 <;> simp [eOrigLo, eOrigHi, emb_rot_p, hj, hπ'_invol] <;>
        try (have hne : π' j ≠ π' 0 := fun h => hj (by simpa [hπ'_invol] using congrArg π' h); simp [hne]))
    have hcase' : π' 0 ≠ 0 ∨ isGrow₀ ≠ isGrow₀' := by
      rcases hpass2_step2 with hk | hd
      · left; intro h; exact hk (by simpa [π', Equiv.swap_apply_right] using h)
      · right; exact hd.symm
    refine hquad_step2_refute hm_box hord₂_p hdisk₂_p hnd₂_p (k₂ := π' 0) (by norm_num : (10 ^ 8 - 1 : ℝ) ≤ 10 ^ 8 + 10)
      hcase' (by omega) emb_rot_p hemb_rot_p hHQ_rot_p
      (fun j i => hlo3 (π' j) _) (fun j i => hhi3 (π' j) _) hlex0_rot_p ?_ ?_ ?_
      (fun j => c_ρ (π' j)) (fun j => hc_ρ (π' j)) ?_
    · intro v
      have hc := hcov_P2 (fun j => ι_rot j (v (π' j)))
      have hi := horig3 (fun j => emb_P2 j (ι_rot j (v (π' j))))
      have hs := hsw_e v
      dsimp only [E₂_rot_p]; rw [hs.1, hs.2]
      exact ⟨by linarith only [hc.1, hi.1], hc.2.2.2.2.1.le⟩
    · intro B hB v hsep
      let B_P2 : Fin 3 → Fin (m_box + 2) → Fin L_P2 := fun j t => ι_rot j (B (π' j) t)
      have hB_P2 : ∀ j, StrictMono (B_P2 j) := fun j a b h => hι_rot j (hB (π' j) h)
      have hM2_2 := (hM2_rot_range B_P2 hB_P2).2
      have hsep3 : if isGrow₀ then (emb_P2 0 (B_P2 0 ⟨m_box, by omega⟩)).1 + 3 ≤ (emb_P2 0 (ι_rot 0 (v (π' 0)))).1
          else (emb_P2 0 (ι_rot 0 (v (π' 0)))).1 + 3 ≤ (emb_P2 0 (B_P2 0 ⟨1, by omega⟩)).1 := by
        have hstrict_g : ∀ (p q : Fin L_fin) (d : ℕ), p.1 + d ≤ q.1 → (emb_P2 0 (ι_rot 0 p)).1 + d ≤ (emb_P2 0 (ι_rot 0 q)).1 := by
          intro p q d; induction d generalizing p with
          | zero => intro h; exact (hemb_P2 0).monotone ((hι_rot 0).monotone (Fin.le_def.mpr h))
          | succ d ih => intro h; have h1 : (emb_P2 0 (ι_rot 0 p)).1 + 1 ≤ (emb_P2 0 (ι_rot 0 ⟨p.1 + 1, by omega⟩)).1 := hemb_P2 0 (hι_rot 0 (by simp only [Fin.lt_def]; omega)); have h2 := ih ⟨p.1 + 1, by omega⟩ (by simp; omega); omega
        cases hG : isGrow₀ <;> simp only [B_P2, hπ'_invol, hG, Bool.false_eq_true, ↓reduceIte] at hsep ⊢
        · exact hstrict_g _ _ 3 hsep
        · exact hstrict_g _ _ 3 hsep
      have hM2_18 := M2Box_le_of_k2_sep hHQ₂ hC₂ hlex2_raw emb3 hemb3 (fun j i => hlo3 j _) (fun j i => hhi3 j _)
        (fun j t => emb_P2 j (B_P2 j t)) (fun j a b h => hemb_P2 j (hB_P2 j h)) (fun j => emb_P2 j (ι_rot j (v (π' j)))) hsep3
      have hM2_eq : M2Box hm1 (fun x a => E₂_rot_p (fun j => emb_rot_p j (x j)) a) (fun j i => B j ⟨i.1 + 1, by omega⟩) =
          M2Box hm1 E_P2_rot (fun j i => B_P2 j ⟨i.1 + 1, by omega⟩) := by
        unfold M2Box boxNorthNorm
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun z _ => ?_
          have hm := Finset.le_sup' (f := fun z' : Fin 3 → Fin m_box =>
            max 0 ((E_P2_rot (fun j => B_P2 j ⟨m_box - 1 + 1, by omega⟩) true).northNorm
              (E_P2_rot (fun j => B_P2 j ⟨(z' j).1 + 1, by omega⟩) true)).dualCoeff2) (Finset.mem_univ (fun j => z (π' j)))
          refine le_trans (le_of_eq ?_) hm
          congr 1; congr 1; congr 1 <;> (dsimp only [E₂_rot_p, emb_rot_p, E_P2_rot, E_P2, B_P2]; congr 3; ext j; simp [hπ'_invol])
        · refine Finset.sup'_le _ _ fun z _ => ?_
          have hm := Finset.le_sup' (f := fun z' : Fin 3 → Fin m_box =>
            max 0 ((E₂_rot_p (fun j => emb_rot_p j (B j ⟨m_box - 1 + 1, by omega⟩)) true).northNorm
              (E₂_rot_p (fun j => emb_rot_p j (B j ⟨(z' j).1 + 1, by omega⟩)) true)).dualCoeff2) (Finset.mem_univ (fun j => z (π' j)))
          refine le_trans (le_of_eq ?_) hm
          congr 1; congr 1; congr 1 <;> (dsimp only [E₂_rot_p, emb_rot_p, E_P2_rot, E_P2, B_P2]; congr 3; ext j; simp [hπ'_invol])
      have hc := hcov_P2 (fun j => ι_rot j (v (π' j)))
      have hs := hsw_e v
      have hM2_2' : M2Box hm1 E_P2_rot (fun j i => B_P2 j ⟨i.1 + 1, by omega⟩) ≤
          2 * M2Box hm1 E_P2 (fun j i => B_P2 j ⟨i.1 + 1, by omega⟩) := hM2_2
      have hM2_18' : M2Box hm1 E_P2 (fun j i => B_P2 j ⟨i.1 + 1, by omega⟩) ≤
          (1 / 10 ^ 18 : T.carrier) * a2Edge (E₂ (eOrigLo 0 isGrow₀ (fun j => emb_P2_2 j (ι_rot j (v (π' j))))
                (by change 1 ≤ (emb_P2_2 0 (ι_rot 0 (v (π' 0)))).1; dsimp only [emb_P2_2]; have := hlo3 0 (emb_P2 0 (ι_rot 0 (v (π' 0)))); omega)) true)
              (E₂ (eOrigHi 0 isGrow₀ (fun j => emb_P2_2 j (ι_rot j (v (π' j))))
                (by change (emb_P2_2 0 (ι_rot 0 (v (π' 0)))).1 + 1 < L_2; dsimp only [emb_P2_2]; have := hhi3 0 (emb_P2 0 (ι_rot 0 (v (π' 0)))); omega)) true) := hM2_18
      dsimp only [E₂_rot_p]; rw [hM2_eq, hs.1, hs.2]
      linarith only [hM2_2', hM2_18', hc.1, (horig3 (fun j => emb_P2 j (ι_rot j (v (π' j))))).1]
    · intro B_sup hB
      let B_P2 : Fin 3 → Fin (m_box + 2) → Fin L_P2 := fun j t => ι_rot j (B_sup (π' j) t)
      have hB_P2 : ∀ j, StrictMono (B_P2 j) := fun j a b h => hι_rot j (hB (π' j) h)
      have hM2_2 := (hM2_rot_range B_P2 hB_P2).2
      obtain ⟨xs, hxs_lo, hxs_hi, hcap⟩ := hquad_unrot_box_cap hHQ₂ hC₂ hlex2_raw
        (fun j t => emb_P2_2 j (ι_rot j t)) (fun j a b h => hemb_P2_2 j (hι_rot j h))
        (fun j i => hlo3 j _) (fun j i => hhi3 j _) (fun j t => B_sup (π' j) t) (fun j => hB (π' j))
      have hM2_eq : M2Box hm1 (fun x a => E₂_rot_p (fun j => emb_rot_p j (x j)) a) (fun j i => B_sup j ⟨i.1 + 1, by omega⟩) =
          M2Box hm1 E_P2_rot (fun j i => B_P2 j ⟨i.1 + 1, by omega⟩) := by
        unfold M2Box boxNorthNorm
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun z _ => ?_
          have hm := Finset.le_sup' (f := fun z' : Fin 3 → Fin m_box =>
            max 0 ((E_P2_rot (fun j => B_P2 j ⟨m_box - 1 + 1, by omega⟩) true).northNorm
              (E_P2_rot (fun j => B_P2 j ⟨(z' j).1 + 1, by omega⟩) true)).dualCoeff2) (Finset.mem_univ (fun j => z (π' j)))
          refine le_trans (le_of_eq ?_) hm
          congr 1; congr 1; congr 1 <;> (dsimp only [E₂_rot_p, emb_rot_p, E_P2_rot, E_P2, B_P2]; congr 3; ext j; simp [hπ'_invol])
        · refine Finset.sup'_le _ _ fun z _ => ?_
          have hm := Finset.le_sup' (f := fun z' : Fin 3 → Fin m_box =>
            max 0 ((E₂_rot_p (fun j => emb_rot_p j (B_sup j ⟨m_box - 1 + 1, by omega⟩)) true).northNorm
              (E₂_rot_p (fun j => emb_rot_p j (B_sup j ⟨(z' j).1 + 1, by omega⟩)) true)).dualCoeff2) (Finset.mem_univ (fun j => z (π' j)))
          refine le_trans (le_of_eq ?_) hm
          congr 1; congr 1; congr 1 <;> (dsimp only [E₂_rot_p, emb_rot_p, E_P2_rot, E_P2, B_P2]; congr 3; ext j; simp [hπ'_invol])
      have hs1 : (fun j => eOrigLo (π' 0) isGrow₀ (fun i => emb_rot_p i (xs (π' i)))
            (by change 1 ≤ (emb_P2_2 (π' (π' 0)) (ι_rot (π' (π' 0)) (xs (π' (π' 0))))).1; rw [hπ'_invol]; dsimp only [emb_P2_2]; have := hlo3 0 (emb_P2 0 (ι_rot 0 (xs 0))); omega) (π' j)) =
          eOrigLo 0 isGrow₀ (fun i => emb_P2_2 i (ι_rot i (xs i)))
            (by change 1 ≤ (emb_P2_2 0 (ι_rot 0 (xs 0))).1; dsimp only [emb_P2_2]; have := hlo3 0 (emb_P2 0 (ι_rot 0 (xs 0))); omega) := by
        ext j; cases isGrow₀ <;> by_cases hj : j = 0 <;> simp [eOrigLo, emb_rot_p, hj, hπ'_invol] <;>
          try (have hne : π' j ≠ π' 0 := fun h => hj (by simpa [hπ'_invol] using congrArg π' h); simp [hne])
      have hs2 : (fun j => eOrigHi (π' 0) isGrow₀ (fun i => emb_rot_p i (xs (π' i)))
            (by change (emb_P2_2 (π' (π' 0)) (ι_rot (π' (π' 0)) (xs (π' (π' 0))))).1 + 1 < L_2; rw [hπ'_invol]; dsimp only [emb_P2_2]; have := hhi3 0 (emb_P2 0 (ι_rot 0 (xs 0))); omega) (π' j)) =
          eOrigHi 0 isGrow₀ (fun i => emb_P2_2 i (ι_rot i (xs i)))
            (by change (emb_P2_2 0 (ι_rot 0 (xs 0))).1 + 1 < L_2; dsimp only [emb_P2_2]; have := hhi3 0 (emb_P2 0 (ι_rot 0 (xs 0))); omega) := by
        ext j; cases isGrow₀ <;> by_cases hj : j = 0 <;> simp [eOrigHi, emb_rot_p, hj, hπ'_invol] <;>
          try (have hne : π' j ≠ π' 0 := fun h => hj (by simpa [hπ'_invol] using congrArg π' h); simp [hne])
      refine ⟨fun j => xs (π' j), ?_, ?_, ?_⟩
      · intro j; have h := hxs_lo (π' j)
        have hse : eOrigLo (π' 0) isGrow₀ (fun i => emb_rot_p i (xs (π' i)))
              (by change 1 ≤ (emb_P2_2 (π' (π' 0)) (ι_rot (π' (π' 0)) (xs (π' (π' 0))))).1; rw [hπ'_invol]; dsimp only [emb_P2_2]; have := hlo3 0 (emb_P2 0 (ι_rot 0 (xs 0))); omega) j =
            eOrigLo 0 isGrow₀ (fun i => emb_P2_2 i (ι_rot i (xs i)))
              (by change 1 ≤ (emb_P2_2 0 (ι_rot 0 (xs 0))).1; dsimp only [emb_P2_2]; have := hlo3 0 (emb_P2 0 (ι_rot 0 (xs 0))); omega) (π' j) := by
          have := congrFun hs1 (π' j); simpa [hπ'_invol] using this
        simpa [emb_rot_p, hse, hπ'_invol] using h
      · intro j; have h := hxs_hi (π' j)
        have hse : eOrigHi (π' 0) isGrow₀ (fun i => emb_rot_p i (xs (π' i)))
              (by change (emb_P2_2 (π' (π' 0)) (ι_rot (π' (π' 0)) (xs (π' (π' 0))))).1 + 1 < L_2; rw [hπ'_invol]; dsimp only [emb_P2_2]; have := hhi3 0 (emb_P2 0 (ι_rot 0 (xs 0))); omega) j =
            eOrigHi 0 isGrow₀ (fun i => emb_P2_2 i (ι_rot i (xs i)))
              (by change (emb_P2_2 0 (ι_rot 0 (xs 0))).1 + 1 < L_2; dsimp only [emb_P2_2]; have := hhi3 0 (emb_P2 0 (ι_rot 0 (xs 0))); omega) (π' j) := by
          have := congrFun hs2 (π' j); simpa [hπ'_invol] using this
        simpa [emb_rot_p, hse, hπ'_invol] using h
      · have hc := hcov_P2 (fun j => ι_rot j (xs j))
        have hcap' : M2Box hm1 E_P2 (fun j i => B_P2 j ⟨i.1 + 1, by omega⟩) ≤
            12 * a2Edge (E₂ (eOrigLo 0 isGrow₀ (fun i => emb_P2_2 i (ι_rot i (xs i)))
                  (by change 1 ≤ (emb_P2_2 0 (ι_rot 0 (xs 0))).1; dsimp only [emb_P2_2]; have := hlo3 0 (emb_P2 0 (ι_rot 0 (xs 0))); omega)) true)
                (E₂ (eOrigHi 0 isGrow₀ (fun i => emb_P2_2 i (ι_rot i (xs i)))
                  (by change (emb_P2_2 0 (ι_rot 0 (xs 0))).1 + 1 < L_2; dsimp only [emb_P2_2]; have := hhi3 0 (emb_P2 0 (ι_rot 0 (xs 0))); omega)) true) := hcap
        have hM2_2' : M2Box hm1 E_P2_rot (fun j i => B_P2 j ⟨i.1 + 1, by omega⟩) ≤
            2 * M2Box hm1 E_P2 (fun j i => B_P2 j ⟨i.1 + 1, by omega⟩) := hM2_2
        dsimp only [E₂_rot_p]; rw [hM2_eq, hs1, hs2]
        linarith only [hM2_2', hcap', hc.1, (horig3 (fun j => emb_P2 j (ι_rot j (xs j)))).1]
    · intro j x y hxy hlt
      have hp := hK3 (π' j) (fun i => emb_P2 i (ι_rot i (x (π' i))))
        (fun i => emb_P2 i (ι_rot i (y (π' i))))
        (fun i hi => by rw [hxy (π' i) (fun h => hi (by simpa [hπ'_invol] using congrArg π' h))])
        (hemb_P2 (π' j) (hι_rot (π' j) (by simpa [hπ'_invol] using hlt)))
      have hcx := hcov_P2 (fun i => ι_rot i (x (π' i)))
      have hcy := hcov_P2 (fun i => ι_rot i (y (π' i)))
      have hsx := hsw_e x; have hsy := hsw_e y
      dsimp only [E₂_rot_p]; rw [hsx.1, hsx.2, hsy.1, hsy.2]
      have hrx := (horig3 (fun i => emb_P2 i (ι_rot i (x (π' i))))).2.2.1
      have hry := (horig3 (fun i => emb_P2 i (ι_rot i (y (π' i))))).2.2.1
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have h1 := hp.1 h; nlinarith only [h1, hcx.2.2.2.1, hcy.2.2.1, hrx, hry]
      · have h1 := hp.2.1 h; nlinarith only [h1, hcy.2.2.2.1, hcx.2.2.1, hrx, hry]
      · have h1 := hp.2.2 h
        constructor <;> nlinarith only [h1.1, h1.2, hcx.2.2.1, hcx.2.2.2.1, hcy.2.2.1, hcy.2.2.2.1, hrx, hry]
  · -- **Pass 2 (`k₀' = 0 ∧ isGrow₀' = isGrow₀`)**: ONE call to `hquad_retained_edge_pinning` on `S_rot` (`c_off = cStar`)!
    push Not at hpass2_step2
    rcases hpass2_step2 with ⟨hk₀', hdir₀'⟩
    subst hk₀'; subst isGrow₀'
    let emb_rot : Fin 3 → Fin L_fin → Fin L_2 := fun j t => emb_P2_2 j (ι_rot j t)
    have hemb_rot : ∀ j, StrictMono (emb_rot j) := fun j a b h => hemb_P2_2 j (hι_rot j h)
    have hHQ_rot : IsHQuad T m_box L_fin (fun x a => rotNP (E₂ (fun j => emb_rot j (x j)) a) cStar) :=
      hHQ_P2_rot.restrict ι_rot hι_rot
    let p_r : ℕ := if isGrow₀ then m_box + 4 else 2 * m_box + 20
    let s₀_r : ℕ := if isGrow₀ then 2 * m_box + 10 else 2 * m_box + 8
    let B_r : Fin 3 → Fin (m_box + 2) → Fin L_fin := fun j t =>
      if j = 0 then ⟨p_r - 1 + t.1, by cases hG : isGrow₀ <;> simp only [p_r, hG, Bool.false_eq_true, ↓reduceIte] <;> have := t.2 <;> omega⟩
      else ⟨m_box + 3 + t.1, by have := t.2; omega⟩
    have hBr : ∀ j, StrictMono (B_r j) := fun j a b h => by by_cases hj : j = 0 <;> simp only [B_r, hj, ↓reduceIte, Fin.lt_def] <;> omega
    have hs₀_r_ok : if isGrow₀ then (B_r 0 ⟨m_box, by omega⟩).1 + 4 ≤ s₀_r ∧ s₀_r + 5 < L_fin
        else s₀_r + 8 ≤ (B_r 0 ⟨1, by omega⟩).1 := by
      cases hG : isGrow₀ <;> simp [B_r, p_r, s₀_r, hG] <;> omega
    have hret_pass2 : ∀ (v : Fin 3 → Fin L_fin) (hv : if isGrow₀ then 1 ≤ (v 0).1 else (v 0).1 + 1 < L_fin),
        let E_cur : (Fin 3 → Fin L_fin) → Bool → ShapeEllipseU T := fun x a => rotNP (E₂ (fun j => emb_rot j (x j)) a) cStar
        let r_lo : Fin 3 → Fin L_fin := if hG : isGrow₀ then Function.update v 0 ⟨(v 0).1 - 1, by simp [hG] at hv; omega⟩ else v
        let r_hi : Fin 3 → Fin L_fin := if hG : isGrow₀ then v else Function.update v 0 ⟨(v 0).1 + 1, by simp [hG] at hv; exact hv⟩
        let u := fun j => emb_rot j (v j)
        let A := rotNP (E₂ (eOrigLo 0 isGrow₀ u (by change 1 ≤ (u 0).1; dsimp only [u, emb_rot, emb_P2_2]; have := hlo3 0 (emb_P2 0 (ι_rot 0 (v 0))); omega)) true) cStar
        let B := rotNP (E₂ (eOrigHi 0 isGrow₀ u (by change (u 0).1 + 1 < _; dsimp only [u, emb_rot, emb_P2_2]; have := hhi3 0 (emb_P2 0 (ι_rot 0 (v 0))); omega)) true) cStar
        (99 / 100 : T.carrier) * a2Edge A B ≤ a2Edge (E_cur r_lo true) (E_cur r_hi true) ∧
        a2Edge (E_cur r_lo true) (E_cur r_hi true) ≤ (101 / 100 : T.carrier) * a2Edge A B ∧
        a0Edge (E_cur r_lo true) (E_cur r_hi true) * supportMaxDiff (E_cur r_lo true) (E_cur r_hi true) ≤
          (1 / 10 ^ 10 : T.carrier) * a2Edge (E_cur r_lo true) (E_cur r_hi true) ^ 2 := by
      intro v hv
      set E_cur : (Fin 3 → Fin L_fin) → Bool → ShapeEllipseU T := fun x a => rotNP (E₂ (fun j => emb_rot j (x j)) a) cStar
      set r_lo : Fin 3 → Fin L_fin := if hG : isGrow₀ then Function.update v 0 ⟨(v 0).1 - 1, by simp [hG] at hv; omega⟩ else v
      set r_hi : Fin 3 → Fin L_fin := if hG : isGrow₀ then v else Function.update v 0 ⟨(v 0).1 + 1, by simp [hG] at hv; exact hv⟩
      set p_lo : Fin 3 → Fin L_P2 := fun j => ι_rot j (r_lo j)
      set p_hi : Fin 3 → Fin L_P2 := fun j => ι_rot j (r_hi j)
      set u := fun j => emb_rot j (v j)
      have hu_lo_m : 1 ≤ (u 0).1 := by dsimp only [u, emb_rot, emb_P2_2]; have := hlo3 0 (emb_P2 0 (ι_rot 0 (v 0))); omega
      have hu_hi_m : (u 0).1 + 1 < L_2 := by dsimp only [u, emb_rot, emb_P2_2]; have := hhi3 0 (emb_P2 0 (ι_rot 0 (v 0))); omega
      set A0 := E₂ (eOrigLo 0 isGrow₀ u hu_lo_m) true
      set B0 := E₂ (eOrigHi 0 isGrow₀ u hu_hi_m) true
      have hlex2_P2 := hlex2_raw.restrict (by linarith) emb_P2_2 hemb_P2_2
      obtain ⟨σ₂, hσ₂0, hσ₂m⟩ := hlex2_P2.hlex_orthant
      have hσ₂0_true : σ₂ 0 = true := by simpa using hσ₂0
      have hlt0 : (p_lo 0).1 < (p_hi 0).1 := by
        cases hG : isGrow₀ <;> simp only [hG, Bool.false_eq_true, ↓reduceIte] at hv
        · exact hι_rot 0 (by simp only [r_lo, r_hi, hG, Bool.false_eq_true, ↓reduceDIte, Function.update_self, Fin.lt_def]; omega)
        · exact hι_rot 0 (by simp only [r_lo, r_hi, hG, ↓reduceDIte, Function.update_self, Fin.lt_def]; omega)
      have hlo_m : ∀ j, m_box + 2 ≤ (p_lo j).1 := fun j => hι_rot_lo j _
      have hhi_m : ∀ j, (p_hi j).1 + m_box + 2 < L_P2 := fun j => hι_rot_hi j _
      have heq_other : ∀ j, j ≠ 0 → p_lo j = p_hi j := fun j hj => by cases isGrow₀ <;> simp [p_lo, p_hi, r_lo, r_hi, hj]
      let B_v : Fin 3 → Fin (m_box + 2) → Fin L_P2 := fun j t =>
        if hj : j = 0 then
          if isGrow₀ then
            if t.1 = m_box + 1 then ⟨(p_hi 0).1 + 1, by have := hhi_m 0; omega⟩
            else if t.1 = m_box then p_hi 0
            else ⟨(p_lo 0).1 + t.1 - (m_box - 1), by have := hlo_m 0; have := hhi_m 0; omega⟩
          else
            if t.1 = 0 then ⟨(p_lo 0).1 - 1, by have := hlo_m 0; omega⟩
            else if t.1 = 1 then p_lo 0
            else ⟨(p_hi 0).1 + (t.1 - 2), by have := hhi_m 0; omega⟩
        else if isGrow₀ then
          if σ₂ j then
            ⟨(p_hi j).1 - m_box + t.1, by have := hlo_m j; have := hhi_m j; have := heq_other j hj; omega⟩
          else
            ⟨(p_hi j).1 - 1 + t.1, by have := hlo_m j; have := hhi_m j; have := heq_other j hj; omega⟩
        else if σ₂ j then
          ⟨(p_lo j).1 - 1 + t.1, by have := hlo_m j; have := hhi_m j; have := heq_other j hj; omega⟩
        else
          ⟨(p_lo j).1 - m_box + t.1, by have := hlo_m j; have := hhi_m j; have := heq_other j hj; omega⟩
      have hBv_mono : ∀ j, StrictMono (B_v j) := fun j a b hab => by
        have hab' : a.1 < b.1 := hab
        have ha2 := a.2; have hb2 := b.2
        by_cases hj : j = 0
        · subst hj; cases hG : isGrow₀ <;> simp only [B_v, ↓reduceDIte, hG, Bool.false_eq_true, ↓reduceIte, Fin.lt_def] <;>
            split_ifs <;> (try dsimp only) <;> have := hlo_m 0 <;> have := hhi_m 0 <;> have := hlt0 <;> omega
        · cases hG : isGrow₀ <;> by_cases hσ : σ₂ j <;> simp only [B_v, hj, ↓reduceDIte, hG, hσ, Bool.false_eq_true, ↓reduceIte, Fin.lt_def] <;> omega
      set Bv_int : Fin 3 → Fin m_box → Fin L_P2 := fun j i => B_v j ⟨i.1 + 1, by omega⟩
      have hBv_int : ∀ j, StrictMono (Bv_int j) := fun j a b h => hBv_mono j (by simp only [Fin.lt_def] at h ⊢; omega)
      set max_i : Fin 3 → Fin m_box := fun j => if σ₂ j then ⟨m_box - 1, by omega⟩ else ⟨0, by omega⟩
      set min_i : Fin 3 → Fin m_box := fun j => if σ₂ j then ⟨0, by omega⟩ else ⟨m_box - 1, by omega⟩
      let z_lo : Fin 3 → Fin m_box := if isGrow₀ then Function.update max_i 0 ⟨m_box - 2, by omega⟩ else min_i
      let z_hi : Fin 3 → Fin m_box := if isGrow₀ then max_i else Function.update min_i 0 ⟨1, by omega⟩
      have hz_le : z_lo ≤ z_hi := fun j => by
        cases hG : isGrow₀ <;> by_cases hj : j = 0 <;> simp [z_lo, z_hi, max_i, min_i, hG, hj, hσ₂0_true, Fin.le_def] <;> omega
      have hz_lo_eq : (fun j => Bv_int j (z_lo j)) = p_lo := by
        ext j; by_cases hj : j = 0
        · subst hj; cases hG : isGrow₀ <;> simp [Bv_int, B_v, z_lo, max_i, min_i, hG, hσ₂0_true] <;> split_ifs <;> (try dsimp only) <;> have := hlo_m 0 <;> omega
        · cases hG : isGrow₀
          · by_cases hσ : σ₂ j <;> simp [Bv_int, B_v, z_lo, min_i, hG, hj, hσ] <;> have := hlo_m j <;> omega
          · by_cases hσ : σ₂ j <;> simp [Bv_int, B_v, z_lo, max_i, hG, hj, hσ] <;> rw [← heq_other j hj] <;> have := hlo_m j <;> omega
      have hz_hi_eq : (fun j => Bv_int j (z_hi j)) = p_hi := by
        ext j; by_cases hj : j = 0
        · subst hj; cases hG : isGrow₀ <;> simp [Bv_int, B_v, z_hi, max_i, min_i, hG, hσ₂0_true] <;> split_ifs <;> (try dsimp only) <;> omega
        · cases hG : isGrow₀
          · by_cases hσ : σ₂ j <;> simp [Bv_int, B_v, z_hi, min_i, hG, hj, hσ] <;> rw [← heq_other j hj] <;> have := hlo_m j <;> omega
          · by_cases hσ : σ₂ j <;> simp [Bv_int, B_v, z_hi, max_i, hG, hj, hσ] <;> have := hlo_m j <;> have := heq_other j hj <;> omega
      have ha2_orig_pos : 0 < a2Edge A0 B0 := (horig3 (fun j => emb_P2 j (ι_rot j (v j)))).1
      have ha2_unrot_b : a2Edge A0 B0 ≤ a2Edge (E_P2 p_lo true) (E_P2 p_hi true) ∧
          a2Edge (E_P2 p_lo true) (E_P2 p_hi true) ≤ (100001 / 100000 : T.carrier) * a2Edge A0 B0 := by
        have h1 : a2Edge A0 B0 = (E₂ (eOrigHi 0 isGrow₀ u hu_hi_m) true).supportDeriv2 (piU T / 2) / 2 -
            (E₂ (eOrigLo 0 isGrow₀ u hu_lo_m) true).supportDeriv2 (piU T / 2) / 2 := by unfold a2Edge npDiff2 A0 B0; simp; ring
        have h2 : a2Edge (E_P2 p_lo true) (E_P2 p_hi true) =
            (E_P2 p_hi true).supportDeriv2 (piU T / 2) / 2 - (E_P2 p_lo true).supportDeriv2 (piU T / 2) / 2 := by
          unfold a2Edge npDiff2; simp; ring
        have h100001 : ofReal T (100001 / 100000 : ℝ) = (100001 / 100000 : T.carrier) := by rw [map_div₀, map_ofNat, map_ofNat]
        have hfrac : ofReal T (C₂ / (C₂ - 1)) ≤ (100001 / 100000 : T.carrier) :=
          le_trans ((ofReal_le_iff T).mpr (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)) h100001.le
        cases hG : isGrow₀ <;> simp only [hG, Bool.false_eq_true, ↓reduceIte] at hv
        · set a := (u 0).1; set b := (emb_P2_2 0 (p_hi 0)).1
          have hab : a < b := hemb_P2_2 0 (by simpa [p_lo, r_lo, hG] using hlt0)
          have htel := hlex2_raw.telescope_le u (a := a) (b := b) hab (emb_P2_2 0 (p_hi 0)).2
          simp only [hG, Bool.false_eq_true, ↓reduceIte, one_mul] at htel
          have hu_eq : Function.update u 0 ⟨a, (u 0).2⟩ = u := by ext j; by_cases hj : j = 0 <;> simp [u, a, hj]
          have hhi_eq : (fun j => emb_P2_2 j (p_hi j)) = Function.update u 0 ⟨b, (emb_P2_2 0 (p_hi 0)).2⟩ := by
            ext j; by_cases hj : j = 0
            · subst hj; simp [b]
            · simp [hj, u, emb_rot, p_hi, r_hi, hG]
          have hlo_eq : (fun j => emb_P2_2 j (p_lo j)) = u := by ext j; simp [u, emb_rot, p_lo, r_lo, hG]
          rw [hu_eq] at htel
          have hstep_eq : a2Edge A0 B0 = (E₂ (Function.update u 0 ⟨a + 1, hu_hi_m⟩) true).supportDeriv2 (piU T / 2) / 2 -
              (E₂ u true).supportDeriv2 (piU T / 2) / 2 := by
            rw [h1]; unfold eOrigLo eOrigHi; simp [hG, a]
          have hret_eq : a2Edge (E_P2 p_lo true) (E_P2 p_hi true) =
              (E₂ (Function.update u 0 ⟨b, (emb_P2_2 0 (p_hi 0)).2⟩) true).supportDeriv2 (piU T / 2) / 2 -
              (E₂ u true).supportDeriv2 (piU T / 2) / 2 := by
            rw [h2]; dsimp only [E_P2]; rw [hhi_eq, hlo_eq]
          rw [hstep_eq, hret_eq]
          exact ⟨htel.1, le_trans htel.2 (mul_le_mul_of_nonneg_right hfrac (by linarith only [ha2_orig_pos, hstep_eq]))⟩
        · set a := (emb_P2_2 0 (p_lo 0)).1; set b := (u 0).1
          have hab : a < b := hemb_P2_2 0 (by simpa [p_hi, r_hi, hG] using hlt0)
          have htel := hlex2_raw.telescope_le u (a := a) (b := b) hab (u 0).2
          simp only [hG, ↓reduceIte, one_mul] at htel
          have hu_eq : Function.update u 0 ⟨b, (u 0).2⟩ = u := by ext j; by_cases hj : j = 0 <;> simp [u, b, hj]
          have hlo_eq : (fun j => emb_P2_2 j (p_lo j)) = Function.update u 0 ⟨a, (emb_P2_2 0 (p_lo 0)).2⟩ := by
            ext j; by_cases hj : j = 0
            · subst hj; simp [a]
            · simp [hj, u, emb_rot, p_lo, r_lo, hG]
          have hhi_eq : (fun j => emb_P2_2 j (p_hi j)) = u := by ext j; simp [u, emb_rot, p_hi, r_hi, hG]
          rw [hu_eq] at htel
          have hstep_eq : a2Edge A0 B0 = (E₂ u true).supportDeriv2 (piU T / 2) / 2 -
              (E₂ (Function.update u 0 ⟨b - 1, by omega⟩) true).supportDeriv2 (piU T / 2) / 2 := by
            rw [h1]; unfold eOrigLo eOrigHi; simp [hG, b]
          have hret_eq : a2Edge (E_P2 p_lo true) (E_P2 p_hi true) =
              (E₂ u true).supportDeriv2 (piU T / 2) / 2 -
              (E₂ (Function.update u 0 ⟨a, (emb_P2_2 0 (p_lo 0)).2⟩) true).supportDeriv2 (piU T / 2) / 2 := by
            rw [h2]; dsimp only [E_P2]; rw [hhi_eq, hlo_eq]
          rw [hstep_eq, hret_eq]
          exact ⟨htel.1, le_trans htel.2 (mul_le_mul_of_nonneg_right hfrac (by linarith only [ha2_orig_pos, hstep_eq]))⟩
      obtain ⟨hM2_v_pos, _⟩ := hHQ_P2.box_cond B_v hBv_mono
      have hM2_v_le : M2Box hm1 E_P2 Bv_int ≤ 26 * a2Edge A0 B0 := by
        obtain ⟨xs, hxs_lo, hxs_hi, hcap⟩ := hquad_unrot_box_cap hHQ₂ hC₂ hlex2_raw emb_P2_2 hemb_P2_2
          (fun j i => hlo3 j _) (fun j i => hhi3 j _) B_v hBv_mono
        set uxs := fun j => emb_P2_2 j (xs j)
        have huxs_lo : 1 ≤ (uxs 0).1 := by dsimp only [uxs, emb_P2_2]; have := hlo3 0 (emb_P2 0 (xs 0)); omega
        have huxs_hi : (uxs 0).1 + 1 < L_2 := by dsimp only [uxs, emb_P2_2]; have := hhi3 0 (emb_P2 0 (xs 0)); omega
        have ha2_xs_le : a2Edge (E₂ (eOrigLo 0 isGrow₀ uxs huxs_lo) true)
            (E₂ (eOrigHi 0 isGrow₀ uxs huxs_hi) true) ≤ (21 / 10 : T.carrier) * a2Edge A0 B0 := by
          have hEq_xs : a2Edge (E₂ (eOrigLo 0 isGrow₀ uxs huxs_lo) true) (E₂ (eOrigHi 0 isGrow₀ uxs huxs_hi) true) =
              (E₂ (eOrigHi 0 isGrow₀ uxs huxs_hi) true).supportDeriv2 (piU T / 2) / 2 -
              (E₂ (eOrigLo 0 isGrow₀ uxs huxs_lo) true).supportDeriv2 (piU T / 2) / 2 := by unfold a2Edge npDiff2; simp; ring
          have hEq_u : a2Edge A0 B0 = (E₂ (eOrigHi 0 isGrow₀ u hu_hi_m) true).supportDeriv2 (piU T / 2) / 2 -
              (E₂ (eOrigLo 0 isGrow₀ u hu_lo_m) true).supportDeriv2 (piU T / 2) / 2 := by unfold a2Edge npDiff2 A0 B0; simp; ring
          have hpos_xs : 0 < a2Edge (E₂ (eOrigLo 0 isGrow₀ uxs huxs_lo) true) (E₂ (eOrigHi 0 isGrow₀ uxs huxs_hi) true) :=
            (horig3 (fun j => emb_P2 j (xs j))).1
          cases hG : isGrow₀
          · have hlo0 : (u 0).1 ≤ (uxs 0).1 := by
              have h := hxs_lo 0; simp [eOrigLo, hG, Bv_int, B_v, p_lo, r_lo, u, emb_rot] at h; exact h
            rcases eq_or_lt_of_le hlo0 with heq | hlt
            · have hsw2 := (hlex2_raw.slice_diff_lt_step (x := Function.update uxs 0 ⟨(uxs 0).1 + 1, huxs_hi⟩)
                (y := Function.update u 0 ⟨(u 0).1 + 1, hu_hi_m⟩) (by ext; simp [heq])).1
                (by simp only [Function.update_self]; have := hhi3 0 (emb_P2 0 (ι_rot 0 (v 0))); dsimp only [u, emb_rot, emb_P2_2]; omega)
              have hu_le_uxs : (E₂ u true).supportDeriv2 (piU T / 2) / 2 ≤ (E₂ uxs true).supportDeriv2 (piU T / 2) / 2 := by
                have hu_p : u = fun j => emb_P2_2 j (p_lo j) := by ext j; simp [u, emb_rot, p_lo, r_lo, hG]
                rw [hu_p]
                apply hσ₂m p_lo xs
                intro j; by_cases hj : j = 0
                · subst hj; simp only [hσ₂0_true, ↓reduceIte]
                  exact (hemb_P2_2 0).le_iff_le.mp (by simpa [p_lo, r_lo, hG, u, emb_rot] using hlo0)
                · by_cases hσ : σ₂ j <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte]
                  · have h := hxs_lo j; simp only [eOrigLo, hG, Bool.false_eq_true, ↓reduceIte] at h
                    have hle := (hemb_P2_2 j).le_iff_le.mp h
                    have hb : B_v j ⟨0 + 1, by omega⟩ = p_lo j := by apply Fin.ext; simp [B_v, hj, hG, hσ]; have := hlo_m j; omega
                    rwa [hb] at hle
                  · have h := hxs_hi j; simp only [eOrigHi, hG, Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hj] at h
                    have hle := (hemb_P2_2 j).le_iff_le.mp h
                    have hb : B_v j ⟨m_box - 1 + 1, by omega⟩ = p_lo j := by apply Fin.ext; simp [B_v, hj, hG, hσ]; have := hlo_m j; omega
                    rwa [hb] at hle
              have hu_hi2 : (u 0).1 + 1 + 1 < L_2 := by dsimp only [u, emb_rot, emb_P2_2]; have := hhi3 0 (emb_P2 0 (ι_rot 0 (v 0))); omega
              have hpow := hlex2_raw.step_pow_lt u (Function.update u 0 ⟨(u 0).1 + 1, hu_hi_m⟩)
                (t₁ := (u 0).1) (t₂ := (u 0).1 + 1) (by omega) hu_hi_m hu_hi2
              simp only [hG, Bool.false_eq_true, ↓reduceIte, one_mul, Function.update_idem] at hpow
              have hu_u : Function.update u 0 ⟨(u 0).1, (u 0).2⟩ = u := by ext j; by_cases hj : j = 0 <;> simp [hj]
              rw [hu_u] at hpow; rw [one_mul, one_mul] at hsw2
              have hC : (1000 : T.carrier) ≤ ofReal T C₂ ^ ((u 0).1 + 1 - (u 0).1) := by
                have h1 : (u 0).1 + 1 - (u 0).1 = 1 := by omega
                rw [h1, pow_one]
                have := (ofReal_le_iff T).mpr (by linarith : (1000 : ℝ) ≤ C₂); rwa [map_ofNat] at this
              have hst2_pos : 0 < (E₂ (Function.update u 0 ⟨(u 0).1 + 1 + 1, hu_hi2⟩) true).supportDeriv2 (piU T / 2) / 2 -
                  (E₂ (Function.update u 0 ⟨(u 0).1 + 1, hu_hi_m⟩) true).supportDeriv2 (piU T / 2) / 2 := by
                simpa [Function.update_idem, one_mul] using hlex2_raw.hstep_pos u ⟨(u 0).1 + 1, hu_hi_m⟩ (by dsimp; omega)
              have h1000 := le_trans (mul_le_mul_of_nonneg_right hC hst2_pos.le) hpow
              simp only [hG] at hEq_xs hEq_u
              rw [hEq_xs, hEq_u]; simp only [eOrigLo, eOrigHi, Bool.false_eq_true, ↓reduceIte]
              have hupd_eq : Function.update (Function.update u 0 ⟨(u 0).1 + 1, hu_hi_m⟩) 0
                  ⟨(Function.update u 0 ⟨(u 0).1 + 1, hu_hi_m⟩ 0).1 + 1, by simp only [Function.update_self]; omega⟩ =
                  Function.update u 0 ⟨(u 0).1 + 1 + 1, hu_hi2⟩ := by
                ext j; by_cases hj : j = 0 <;> simp [hj]
              rw [hupd_eq] at hsw2
              linarith only [hu_le_uxs, hsw2, h1000, hst2_pos]
            · have hpow := isLexFactor_sep_step_pos (by linarith) hlex2_raw (x₁ := u) (x₂ := uxs)
                (t₁ := (u 0).1) (t₂ := (uxs 0).1) (d := 1) (by omega) hu_hi_m huxs_hi (by simp [hG]; omega)
              have hu_u : Function.update u 0 ⟨(u 0).1, (u 0).2⟩ = u := by ext j; by_cases hj : j = 0 <;> simp [hj]
              have huxs_u : Function.update uxs 0 ⟨(uxs 0).1, (uxs 0).2⟩ = uxs := by ext j; by_cases hj : j = 0 <;> simp [hj]
              rw [hu_u, huxs_u, pow_one] at hpow
              have hC : (1 : T.carrier) ≤ ofReal T C₂ := by
                have := (ofReal_le_iff T).mpr (by linarith : (1 : ℝ) ≤ C₂); rwa [map_one] at this
              simp only [hG] at hEq_xs hEq_u hpos_xs
              rw [hEq_xs] at hpos_xs; rw [hEq_xs, hEq_u]
              simp only [eOrigLo, eOrigHi, Bool.false_eq_true, ↓reduceIte] at hpos_xs ⊢
              nlinarith only [hpow, hC, hpos_xs]
          · have hhi0 : (uxs 0).1 ≤ (u 0).1 := by
              have h := hxs_hi 0; have hm1' : m_box - 1 + 1 = m_box := by omega
              simp [eOrigHi, hG, Bv_int, B_v, p_hi, r_hi, u, emb_rot, hm1'] at h; exact h
            rcases eq_or_lt_of_le hhi0 with heq | hlt
            · have hu_lo2 : 2 ≤ (u 0).1 := by dsimp only [u, emb_rot, emb_P2_2]; have := hlo3 0 (emb_P2 0 (ι_rot 0 (v 0))); omega
              have huxs_le_u : (E₂ uxs true).supportDeriv2 (piU T / 2) / 2 ≤ (E₂ u true).supportDeriv2 (piU T / 2) / 2 := by
                have hu_p : u = fun j => emb_P2_2 j (p_hi j) := by ext j; simp [u, emb_rot, p_hi, r_hi, hG]
                rw [hu_p]
                apply hσ₂m xs p_hi
                intro j; by_cases hj : j = 0
                · subst hj; simp only [hσ₂0_true, ↓reduceIte]
                  exact (hemb_P2_2 0).le_iff_le.mp (by simpa [p_hi, r_hi, hG, u, emb_rot] using hhi0)
                · by_cases hσ : σ₂ j <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte]
                  · have h := hxs_hi j; simp only [eOrigHi, hG, ↓reduceIte] at h
                    have hle := (hemb_P2_2 j).le_iff_le.mp h
                    have hb : B_v j ⟨m_box - 1 + 1, by omega⟩ = p_hi j := by apply Fin.ext; simp [B_v, hj, hG, hσ]; have := hlo_m j; have := heq_other j hj; omega
                    rwa [hb] at hle
                  · have h := hxs_lo j; simp only [eOrigLo, hG, ↓reduceIte, Function.update_of_ne hj] at h
                    have hle := (hemb_P2_2 j).le_iff_le.mp h
                    have hb : B_v j ⟨0 + 1, by omega⟩ = p_hi j := by apply Fin.ext; simp [B_v, hj, hG, hσ]; have := hlo_m j; have := heq_other j hj; omega
                    rwa [hb] at hle
              have hsw2 := (hlex2_raw.slice_diff_lt_step (x := Function.update u 0 ⟨(u 0).1 - 1, by omega⟩)
                (y := Function.update uxs 0 ⟨(uxs 0).1 - 1, by omega⟩) (by ext; simp [heq])).2 (by simp; omega)
              have hpow := hlex2_raw.step_pow_lt u u
                (t₁ := (u 0).1 - 2) (t₂ := (u 0).1 - 1) (by omega) (by omega) (by omega)
              simp only [hG, ↓reduceIte, one_mul, Function.update_idem] at hpow
              have h1 : (u 0).1 - 1 + 1 = (u 0).1 := by omega
              have h2 : (u 0).1 - 2 + 1 = (u 0).1 - 1 := by omega
              have hu_u : Function.update u 0 ⟨(u 0).1 - 1 + 1, by omega⟩ = u := by ext j; by_cases hj : j = 0 <;> simp [hj, h1]
              have hu_1 : Function.update u 0 ⟨(u 0).1 - 2 + 1, by omega⟩ =
                  Function.update u 0 ⟨(u 0).1 - 1, by omega⟩ := by ext j; by_cases hj : j = 0 <;> simp [hj, h2]
              have hu_2 : Function.update (Function.update u 0 ⟨(u 0).1 - 1, by omega⟩) 0
                  ⟨(Function.update u 0 ⟨(u 0).1 - 1, by omega⟩ 0).1 - 1, by simp; omega⟩ =
                  Function.update u 0 ⟨(u 0).1 - 2, by omega⟩ := by ext j; by_cases hj : j = 0 <;> simp [hj]; omega
              rw [hu_u, hu_1] at hpow; rw [one_mul, one_mul] at hsw2; rw [hu_2] at hsw2
              have hC : (1000 : T.carrier) ≤ ofReal T C₂ ^ ((u 0).1 - 1 - ((u 0).1 - 2)) := by
                have hsub : (u 0).1 - 1 - ((u 0).1 - 2) = 1 := by omega
                rw [hsub, pow_one]; have := (ofReal_le_iff T).mpr (by linarith : (1000 : ℝ) ≤ C₂); rwa [map_ofNat] at this
              have hst_pos : 0 < (E₂ (Function.update u 0 ⟨(u 0).1 - 1, by omega⟩) true).supportDeriv2 (piU T / 2) / 2 -
                  (E₂ (Function.update u 0 ⟨(u 0).1 - 2, by omega⟩) true).supportDeriv2 (piU T / 2) / 2 := by
                have := hlex2_raw.hstep_pos u ⟨(u 0).1 - 2, by omega⟩ (by dsimp; omega)
                simpa [hu_1, one_mul] using this
              have h1000 := le_trans (mul_le_mul_of_nonneg_right hC hst_pos.le) hpow
              simp only [hG] at hEq_xs hEq_u
              rw [hEq_xs, hEq_u]; simp only [eOrigLo, eOrigHi, ↓reduceIte]
              have ha2p := ha2_orig_pos; rw [hEq_u] at ha2p; simp only [eOrigLo, eOrigHi, ↓reduceIte] at ha2p
              linarith only [huxs_le_u, hsw2, h1000, hst_pos, ha2p]
            · have hpow := isLexFactor_sep_step_pos (by linarith) hlex2_raw (x₁ := u) (x₂ := uxs)
                (t₁ := (u 0).1 - 1) (t₂ := (uxs 0).1 - 1) (d := 1) (by omega)
                (by omega) (by omega) (by simp [hG]; omega)
              have h1 : (u 0).1 - 1 + 1 = (u 0).1 := by omega
              have h2 : (uxs 0).1 - 1 + 1 = (uxs 0).1 := by omega
              have hu_u : Function.update u 0 ⟨(u 0).1 - 1 + 1, by omega⟩ = u := by ext j; by_cases hj : j = 0 <;> simp [hj, h1]
              have huxs_u : Function.update uxs 0 ⟨(uxs 0).1 - 1 + 1, by omega⟩ = uxs := by ext j; by_cases hj : j = 0 <;> simp [hj, h2]
              rw [hu_u, huxs_u, pow_one] at hpow
              have hC : (1 : T.carrier) ≤ ofReal T C₂ := by
                have := (ofReal_le_iff T).mpr (by linarith : (1 : ℝ) ≤ C₂); rwa [map_one] at this
              simp only [hG] at hEq_xs hEq_u hpos_xs
              rw [hEq_xs] at hpos_xs; rw [hEq_xs, hEq_u]
              simp only [eOrigLo, eOrigHi, ↓reduceIte] at hpos_xs ⊢
              nlinarith only [hpow, hC, hpos_xs]
        linarith only [hcap, ha2_xs_le, ha2_orig_pos]
      have hinv_ret := hquad3_isLittleO_lt_mul_of_pos (hinv2_P2 B_v hBv_mono (E_P2 p_lo true) (E_P2 p_hi true)
        (by rw [← hz_lo_eq]; exact hmono₂ _ _ fun j => (hemb_P2_2 j).monotone ((hBv_int j).monotone (by simp [Fin.le_def])))
        (by rw [← hz_lo_eq, ← hz_hi_eq]; exact hmono₂ _ _ fun j => (hemb_P2_2 j).monotone ((hBv_int j).monotone (hz_le j)))
        (by rw [← hz_hi_eq]; exact hmono₂ _ _ fun j => (hemb_P2_2 j).monotone ((hBv_int j).monotone (by change (z_hi j).1 ≤ m_box - 1; omega))))
        (abs_nonneg _) hM2_v_pos (by norm_num : (0 : ℝ) < 1 / 100000)
      rw [map_div₀, map_one, map_ofNat] at hinv_ret
      have hc_v := hcov_P2 (fun j => ι_rot j (v j))
      have hd_ret := abs_le.mp hinv_ret.le
      have hrat_lo : (99 / 100 : T.carrier) * a2Edge (rotNP A0 cStar) (rotNP B0 cStar) ≤ a2Edge (E_cur r_lo true) (E_cur r_hi true) := by
        change _ ≤ a2Edge (rotNP (E_P2 p_lo true) cStar) (rotNP (E_P2 p_hi true) cStar)
        linarith only [hd_ret.1, ha2_unrot_b.1, hM2_v_le, hc_v.2.1, ha2_orig_pos]
      have hrat_hi : a2Edge (E_cur r_lo true) (E_cur r_hi true) ≤ (101 / 100 : T.carrier) * a2Edge (rotNP A0 cStar) (rotNP B0 cStar) := by
        change a2Edge (rotNP (E_P2 p_lo true) cStar) (rotNP (E_P2 p_hi true) cStar) ≤ _
        linarith only [hd_ret.2, ha2_unrot_b.2, hM2_v_le, hc_v.1, ha2_orig_pos]
      refine ⟨hrat_lo, hrat_hi, ?_⟩
      obtain ⟨hM2_vr_pos, hdom_vr, _⟩ := hHQ_P2_rot.box_cond B_v hBv_mono
      have hM2_vr_le : M2Box hm1 E_P2_rot Bv_int ≤ 60 * a2Edge (E_cur r_lo true) (E_cur r_hi true) := by
        have h2 := (hM2_rot_range B_v hBv_mono).2
        linarith only [h2, hM2_v_le, hc_v.1, hrat_lo, ha2_orig_pos]
      have hmono_P2r : ∀ x y, x ≤ y → (E_P2_rot x true).toSet ⊆ (E_P2_rot y true).toSet := fun x y h =>
        (hHQ_P2_rot.order_emb x y true true).mp ⟨h, Or.inr rfl⟩
      obtain ⟨sBr, hsBr0, hsBr_inf, hndr⟩ := hHQ_P2_rot.has_sliceB_nearDisk
      have hbasic_vr := box_edge_basic_bounds hm1 hBv_int hmono_P2r hHQ_P2_rot.sliceB_disk hsBr0 hsBr_inf hndr
        hM2_vr_pos hdom_vr hz_le
      rw [hz_lo_eq, hz_hi_eq] at hbasic_vr
      have hlo_hi_r : (E_P2_rot p_lo true).toSet ⊆ (E_P2_rot p_hi true).toSet := by
        rw [← hz_lo_eq, ← hz_hi_eq]; exact hmono_P2r _ _ fun j => (hBv_int j).monotone (hz_le j)
      have ha0_nn' : 0 ≤ a0Edge (E_P2_rot p_lo true) (E_P2_rot p_hi true) := by
        rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hlo_hi_r (0, 1)]
      have hΔ_nn' := supportMaxDiff_nonneg hlo_hi_r
      have hdom10 := hquad3_isLittleO_lt_mul_of_pos hbasic_vr.2.2.2.2 (mul_nonneg ha0_nn' hΔ_nn') (sq_pos_of_pos hM2_vr_pos)
        (by norm_num : (0 : ℝ) < 1 / (3600 * 10 ^ 10))
      rw [map_div₀, map_one, map_mul, map_pow, map_ofNat, map_ofNat] at hdom10
      have hsq : M2Box hm1 E_P2_rot Bv_int ^ 2 ≤ 3600 * a2Edge (E_cur r_lo true) (E_cur r_hi true) ^ 2 := by
        have := pow_le_pow_left₀ hM2_vr_pos.le hM2_vr_le 2; nlinarith only [this]
      have ha2_pos' : 0 < a2Edge (E_cur r_lo true) (E_cur r_hi true) := by linarith only [hM2_vr_pos, hM2_vr_le]
      change a0Edge (E_P2_rot p_lo true) (E_P2_rot p_hi true) * supportMaxDiff (E_P2_rot p_lo true) (E_P2_rot p_hi true) ≤ _
      nlinarith only [hdom10, hsq, ha2_pos']
    obtain ⟨Vr, ψr, hVrm, _, _, hψr_ne, _, _, hpinr⟩ :=
      hquad_retained_edge_pinning hHQ₂ (by norm_num : (10 ^ 8 - 1 : ℝ) ≤ 10 ^ 8 + 10) emb_rot hemb_rot
        (fun j i => hlo3 j _) (fun j i => hhi3 j _) cStar hHQ_rot hlex0_rot
        (fun v => cq3 (fun j => emb_P2 j (ι_rot j (v j))) - cStar)
        (fun v => by
          have hc := hcov_P2 (fun j => ι_rot j (v j))
          have hi := horig3 (fun j => emb_P2 j (ι_rot j (v j)))
          exact ⟨by linarith only [hc.1, hi.1], hc.2.2.2.2.1.le, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2⟩)
        hret_pass2 B_r hBr s₀_r hs₀_r_ok
        (fun v h1 h2 => by
          let B_P2 : Fin 3 → Fin (m_box + 2) → Fin L_P2 := fun j t => ι_rot j (B_r j t)
          have hB_P2 : ∀ j, StrictMono (B_P2 j) := fun j a b h => hι_rot j (hBr j h)
          have hM2_2 := (hM2_rot_range B_P2 hB_P2).2
          have hsep4 : if isGrow₀ then (emb_P2 0 (B_P2 0 ⟨m_box, by omega⟩)).1 + 4 ≤ (emb_P2 0 (ι_rot 0 (v 0))).1
              else (emb_P2 0 (ι_rot 0 (v 0))).1 + 4 ≤ (emb_P2 0 (B_P2 0 ⟨1, by omega⟩)).1 := by
            have hstrict_g : ∀ (p q : Fin L_fin) (d : ℕ), p.1 + d ≤ q.1 → (emb_P2 0 (ι_rot 0 p)).1 + d ≤ (emb_P2 0 (ι_rot 0 q)).1 := by
              intro p q d; induction d generalizing p with
              | zero => intro h; exact (hemb_P2 0).monotone ((hι_rot 0).monotone (Fin.le_def.mpr h))
              | succ d ih => intro h; have h1 : (emb_P2 0 (ι_rot 0 p)).1 + 1 ≤ (emb_P2 0 (ι_rot 0 ⟨p.1 + 1, by omega⟩)).1 := hemb_P2 0 (hι_rot 0 (by simp only [Fin.lt_def]; omega)); have h2 := ih ⟨p.1 + 1, by omega⟩ (by simp; omega); omega
            cases hG : isGrow₀ <;> simp only [B_r, p_r, s₀_r, hG, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
              simp only [B_P2, hG, Bool.false_eq_true, ↓reduceIte]
            · exact hstrict_g (v 0) (B_r 0 ⟨1, by omega⟩) 4 (by simp only [B_r, p_r, hG, Bool.false_eq_true, ↓reduceIte]; omega)
            · exact hstrict_g (B_r 0 ⟨m_box, by omega⟩) (v 0) 4 (by simp only [B_r, p_r, hG, ↓reduceIte]; omega)
          have h23 := M2Box_le_21_of_k2_sep hHQ₂ hC₂ hlex2_raw emb3 hemb3
            (fun j i => hlo3 j _) (fun j i => hhi3 j _)
            (fun j t => emb_P2 j (B_P2 j t)) (fun j a b h => hemb_P2 j (hB_P2 j h))
            (fun j => emb_P2 j (ι_rot j (v j))) hsep4
          have hhc := hcov_P2 (fun j => ι_rot j (v j))
          have hi := horig3 (fun j => emb_P2 j (ι_rot j (v j)))
          have hM2_2' : M2Box hm1 (fun x a => rotNP (E₂ (fun j => emb_rot j (x j)) a) cStar) (fun j i => B_r j ⟨i.1 + 1, by omega⟩) ≤
              2 * M2Box hm1 E_P2 (fun j i => B_P2 j ⟨i.1 + 1, by omega⟩) := hM2_2
          have h23' : M2Box hm1 E_P2 (fun j i => B_P2 j ⟨i.1 + 1, by omega⟩) ≤
              (1 / 10 ^ 23 : T.carrier) * a2Edge (E₂ (eOrigLo 0 isGrow₀ (fun j => emb_P2_2 j (ι_rot j (v j)))
                    (by change 1 ≤ (emb_P2_2 0 (ι_rot 0 (v 0))).1; dsimp only [emb_P2_2]; have := hlo3 0 (emb_P2 0 (ι_rot 0 (v 0))); omega)) true)
                  (E₂ (eOrigHi 0 isGrow₀ (fun j => emb_P2_2 j (ι_rot j (v j)))
                    (by change (emb_P2_2 0 (ι_rot 0 (v 0))).1 + 1 < L_2; dsimp only [emb_P2_2]; have := hhi3 0 (emb_P2 0 (ι_rot 0 (v 0))); omega)) true) := h23
          linarith only [hM2_2', h23', hhc.1, hi.1])
        (by
          let B_P2 : Fin 3 → Fin (m_box + 2) → Fin L_P2 := fun j t => ι_rot j (B_r j t)
          have hB_P2 : ∀ j, StrictMono (B_P2 j) := fun j a b h => hι_rot j (hBr j h)
          have hM2_2 := (hM2_rot_range B_P2 hB_P2).2
          obtain ⟨xs, hlo, hhi, hcap⟩ := hquad_unrot_box_cap hHQ₂ hC₂ hlex2_raw emb_rot hemb_rot
            (fun j i => hlo3 j _) (fun j i => hhi3 j _) B_r hBr
          have hc := hcov_P2 (fun j => ι_rot j (xs j))
          have hi := horig3 (fun j => emb_P2 j (ι_rot j (xs j)))
          have hM2_2' : M2Box hm1 (fun x a => rotNP (E₂ (fun j => emb_rot j (x j)) a) cStar) (fun j i => B_r j ⟨i.1 + 1, by omega⟩) ≤
              2 * M2Box hm1 E_P2 (fun j i => B_P2 j ⟨i.1 + 1, by omega⟩) := hM2_2
          have hcap' : M2Box hm1 E_P2 (fun j i => B_P2 j ⟨i.1 + 1, by omega⟩) ≤
              12 * a2Edge (E₂ (eOrigLo 0 isGrow₀ (fun j => emb_P2_2 j (ι_rot j (xs j)))
                    (by change 1 ≤ (emb_P2_2 0 (ι_rot 0 (xs 0))).1; dsimp only [emb_P2_2]; have := hlo3 0 (emb_P2 0 (ι_rot 0 (xs 0))); omega)) true)
                  (E₂ (eOrigHi 0 isGrow₀ (fun j => emb_P2_2 j (ι_rot j (xs j)))
                    (by change (emb_P2_2 0 (ι_rot 0 (xs 0))).1 + 1 < L_2; dsimp only [emb_P2_2]; have := hhi3 0 (emb_P2 0 (ι_rot 0 (xs 0))); omega)) true) := hcap
          refine ⟨xs, ?_, ?_, by linarith only [hM2_2', hcap', hc.1, hi.1]⟩
          · dsimp only [rotNP]; rw [rotate_subset_iff]; exact hmono₂ _ _ hlo
          · dsimp only [rotNP]; rw [rotate_subset_iff]; exact hmono₂ _ _ hhi)
        c_ρ hc_ρ (fun j x y hxy hlt => by
          have hp := hK3 j (fun i => emb_P2 i (ι_rot i (x i))) (fun i => emb_P2 i (ι_rot i (y i)))
            (fun i hi => by rw [hxy i hi]) (hemb_P2 j (hι_rot j hlt))
          have hcx := hcov_P2 (fun i => ι_rot i (x i)); have hcy := hcov_P2 (fun i => ι_rot i (y i))
          have hrx := (horig3 (fun i => emb_P2 i (ι_rot i (x i)))).2.2.1
          have hry := (horig3 (fun i => emb_P2 i (ι_rot i (y i)))).2.2.1
          exact ⟨fun h => by have := hp.1 h; nlinarith only [this, hcx.2.2.2.1, hcy.2.2.1, hrx, hry],
                 fun h => by have := hp.2.1 h; nlinarith only [this, hcy.2.2.2.1, hcx.2.2.1, hrx, hry],
                 fun h => by have := hp.2.2 h; constructor <;> nlinarith only [this.1, this.2, hcx.2.2.1, hcx.2.2.2.1, hcy.2.2.1, hcy.2.2.2.1, hrx, hry]⟩)
    -- Final contradiction against either `cq3 ≡ cStar` or `(eq:hs15)`!
    have hψr_pos : 0 < |ψr| := abs_pos.mpr hψr_ne
    rcases hhs15_3 with hconst | hsep
    · have h := (hpinr ![2, 2, 2] (Or.inl rfl)).2
      rw [hconst, sub_self, zero_sub, abs_neg] at h
      linarith only [h, hψr_pos]
    · set a₁ : Fin 3 → Fin 6 := ![2, 2, 2]
      set a₂ : Fin 3 → Fin 6 := Function.update a₁ k_c 4
      have ha₂_mem : a₂ = ![2, 2, 2] ∨ a₂ = ![4, 2, 2] ∨ a₂ = ![2, 4, 2] ∨ a₂ = ![2, 2, 4] := by
        fin_cases k_c
        · right; left; ext j; fin_cases j <;> simp [a₂, a₁]
        · right; right; left; ext j; fin_cases j <;> simp [a₂, a₁]
        · right; right; right; ext j; fin_cases j <;> simp [a₂, a₁]
      set w₁ : Fin 3 → Fin L_3 := fun j => emb_P2 j (ι_rot j (Vr j (a₁ j)))
      set w₂ : Fin 3 → Fin L_3 := fun j => emb_P2 j (ι_rot j (Vr j (a₂ j)))
      have h1 : |cq3 w₁ - cStar - ψr| < (1 / 10 ^ 4 : T.carrier) * |ψr| := (hpinr a₁ (Or.inl rfl)).2
      have h2 : |cq3 w₂ - cStar - ψr| < (1 / 10 ^ 4 : T.carrier) * |ψr| := (hpinr a₂ ha₂_mem).2
      have hw_sep : (w₁ k_c).1 + 2 ≤ (w₂ k_c).1 := by
        have ha1k : a₁ k_c = 2 := by fin_cases k_c <;> rfl
        have ha2k : a₂ k_c = 4 := by simp [a₂]
        have hs1 : (emb_P2 k_c (ι_rot k_c (Vr k_c 2))).1 + 1 ≤ (emb_P2 k_c (ι_rot k_c (Vr k_c 3))).1 :=
          hemb_P2 k_c (hι_rot k_c (hVrm k_c (by decide)))
        have hs2 : (emb_P2 k_c (ι_rot k_c (Vr k_c 3))).1 + 1 ≤ (emb_P2 k_c (ι_rot k_c (Vr k_c 4))).1 :=
          hemb_P2 k_c (hι_rot k_c (hVrm k_c (by decide)))
        simp only [w₁, w₂, ha1k, ha2k]; omega
      have h15 := hsep w₁ w₂ hw_sep
      have hdiff : |cq3 w₂ - cq3 w₁| < (2 / 10 ^ 4 : T.carrier) * |ψr| := by
        have htri := abs_sub (cq3 w₂ - cStar - ψr) (cq3 w₁ - cStar - ψr)
        have heq : (cq3 w₂ - cStar - ψr) - (cq3 w₁ - cStar - ψr) = cq3 w₂ - cq3 w₁ := by ring
        rw [heq] at htri; linarith only [htri, h1, h2]
      have hge1 : (9999 / 10000 : T.carrier) * |ψr| < |cq3 w₁ - cStar| := by
        have htri := abs_sub_abs_le_abs_sub ψr (cq3 w₁ - cStar)
        rw [abs_sub_comm ψr (cq3 w₁ - cStar)] at htri; linarith only [htri, h1]
      have hge2 : (9999 / 10000 : T.carrier) * |ψr| < |cq3 w₂ - cStar| := by
        have htri := abs_sub_abs_le_abs_sub ψr (cq3 w₂ - cStar)
        rw [abs_sub_comm ψr (cq3 w₂ - cStar)] at htri; linarith only [htri, h2]
      have hmin_ge : (9999 / 10000 : T.carrier) * |ψr| < min |cq3 w₁ - cStar| |cq3 w₂ - cStar| :=
        lt_min hge1 hge2
      linarith only [h15, hdiff, hmin_ge, hψr_pos]

set_option maxHeartbeats 2400000 in
/-- **Theorem 4.4 (`thm:hquad`)**: Single-Grid Quadratic-Dominance Closure over every `T : UltraTree`.
No large `[M_hq]³` grid can satisfy Hypothesis `(H-Quad)` (`IsHQuad`). -/
theorem thm_4_4_hquad (m_box : ℕ) (hm_box : mCoreHQ ≤ m_box) :
    ∃ M_hq : ℕ, m_box + 2 ≤ M_hq ∧
      ∀ (T : UltraTree) (E : (Fin 3 → Fin M_hq) → Bool → ShapeEllipseU T),
        IsHQuad T m_box M_hq E → False := by
  classical
  have hm25 : 25 ≤ m_box := le_trans mCoreHQ_ge_25 hm_box
  have hm1 : 1 ≤ m_box := by omega
  -- Bottom-up Ramsey thresholds matching Section 4.2 + Appendix B
  set L_fin : ℕ := 4 * m_box + 40
  obtain ⟨L_P2_in, hLP2i_ge, hLP2_lex⟩ := lex_ramsey_hereditary L_fin (10 ^ 8 + 10) (by omega) (by norm_num)
  set L_P2 : ℕ := L_P2_in + 2 * m_box + 6
  set L_3 : ℕ := L_P2 + 4 * m_box + 62
  obtain ⟨L_c, hLc_ge, hLc_ratio⟩ := ratio_ramsey_ultra (10 ^ 10) (by norm_num) (max L_fin L_3)
  obtain ⟨L_2_int, hL2i_ge, hL2i_ext⟩ := lex_ramsey_extremal_ratio L_c (by omega)
  set L_2 : ℕ := L_2_int + 2 * m_box + 6
  obtain ⟨L_1, hL1_ge, hL1_lex⟩ := lex_ramsey_hereditary L_2 (10 ^ 8 + 10) (by omega) (by norm_num)
  obtain ⟨M_hq, hMhq_ge, hMhq_lex⟩ := lex_ramsey_hereditary L_1 (10 ^ 8 + 10) (by omega) (by norm_num)
  refine ⟨M_hq, by omega, fun T E hHQ => ?_⟩
  -- Step 1a: Regularize `h₀(z) = h_{E(z, B)}(0, 1)` via `lex_ramsey_hereditary`
  have hh0_nonconst : ∀ (ι : Fin 3 → Fin L_1 → Fin M_hq), (∀ j, StrictMono (ι j)) →
      ∃ x y : Fin 3 → Fin L_1, (E (fun j => ι j (x j)) true).supportFn (0, 1) ≠
        (E (fun j => ι j (y j)) true).supportFn (0, 1) := by
    intro ι hι
    by_contra hconst; push Not at hconst
    let E' : (Fin 3 → Fin L_1) → Bool → ShapeEllipseU T := fun x a => E (fun j => ι j (x j)) a
    have hHQ' := hHQ.restrict ι hι
    let ιc : Fin 3 → Fin mCoreHQ → Fin L_1 := fun j i => ⟨i.1, by omega⟩
    have hιc : ∀ j, StrictMono (ιc j) := fun j a b h => h
    have hmono : ∀ x y : Fin 3 → Fin mCoreHQ, x ≤ y ↔ (E' (fun j => ιc j (x j)) true).toSet ⊆ (E' (fun j => ιc j (y j)) true).toSet :=
      fun x y => by
        rw [← hHQ'.order_emb _ _ true true]
        simp only [or_true, and_true]
        constructor <;> intro h j
        · exact (hιc j).monotone (h j)
        · exact (hιc j).le_iff_le.mp (h j)
    obtain ⟨x, y, hne⟩ := mCoreHQ_support_nonconst (E := fun x => E' (fun j => ιc j (x j)) true) hmono (0, 1) (by norm_num)
    exact hne (hconst _ _)
  obtain ⟨ι1, k₀, sgn₀, isGrow₀, hι1, hsgn₀_val, hlex0_raw⟩ :=
    hMhq_lex T (fun z => (E z true).supportFn (0, 1)) hh0_nonconst
  -- Force `sgn₀ = 1` (since `h₀` is monotone increasing along every axis!)
  have hsgn₀_pos : sgn₀ = 1 :=
    hsgn₀_val (fun x y hxy => (subset_iff_supportFn_le T _ _).mp ((hHQ.order_emb x y true true).mp ⟨hxy, Or.inr rfl⟩) (0, 1))
  rw [hsgn₀_pos] at hlex0_raw
  -- Permute `k₀ ↦ 0` to obtain `S_1` of side `L_1`!
  let π₀ : Equiv.Perm (Fin 3) := Equiv.swap k₀ 0
  have hπ₀_k : π₀ k₀ = 0 := Equiv.swap_apply_left k₀ 0
  have hπ₀_invol : ∀ j, π₀ (π₀ j) = j := fun j => Equiv.swap_apply_self k₀ 0 j
  let E₁ : (Fin 3 → Fin L_1) → Bool → ShapeEllipseU T := fun x a => E (fun j => ι1 j (x (π₀ j))) a
  have hHQ₁ : IsHQuad T m_box L_1 E₁ := (hHQ.restrict ι1 hι1).permute π₀
  have hlex0_1 : IsLexFactor T L_1 (fun x => (E₁ x true).supportFn (0, 1)) 0 1 (10 ^ 8 + 10) isGrow₀ := by
    have h1 := hlex0_raw.permute π₀
    rw [hπ₀_k] at h1
    exact h1
  -- Step 1b: Regularize `α₂(z)` inside `S_1` via `lex_ramsey_hereditary`
  have hα2_nonconst : ∀ (ι : Fin 3 → Fin L_2 → Fin L_1), (∀ j, StrictMono (ι j)) →
      ∃ x y : Fin 3 → Fin L_2, (E₁ (fun j => ι j (x j)) true).supportDeriv2 (piU T / 2) / 2 ≠
        (E₁ (fun j => ι j (y j)) true).supportDeriv2 (piU T / 2) / 2 := by
    intro ι hι
    let B : Fin 3 → Fin (m_box + 2) → Fin L_2 := fun _ i => ⟨i.1, by omega⟩
    have hB : ∀ j, StrictMono (B j) := fun _ _ _ h => h
    obtain ⟨x, y, hne⟩ := hquad_alpha2_nonconst (hHQ₁.restrict ι hι) B hB
    exact ⟨fun j => B j (x j), fun j => B j (y j), hne⟩
  obtain ⟨ι2, k₂, sgn₂, isGrow₂, hι2, hsgn₂_val, hlex2_raw⟩ :=
    hL1_lex T (fun z => (E₁ z true).supportDeriv2 (piU T / 2) / 2) hα2_nonconst
  let E₂ : (Fin 3 → Fin L_2) → Bool → ShapeEllipseU T := fun x a => E₁ (fun j => ι2 j (x j)) a
  have hHQ₂ : IsHQuad T m_box L_2 E₂ := hHQ₁.restrict ι2 hι2
  have hsgn₂_pos : sgn₂ = 1 := hquad_alpha2_sgn_pos hHQ₂ (by omega) hlex2_raw
  rw [hsgn₂_pos] at hlex2_raw
  have hlex0_2 : IsLexFactor T L_2 (fun x => (E₂ x true).supportFn (0, 1)) 0 1 (10 ^ 8 + 10 - 1) isGrow₀ :=
    hlex0_1.restrict (by norm_num) ι2 hι2
  -- Define interior `S_2^{int}` (`emb_int : Fin 3 → Fin L_2_int → Fin L_2`, margin `m_box + 3`)
  let emb_int : Fin 3 → Fin L_2_int → Fin L_2 := fun _ t => ⟨t.1 + m_box + 3, by omega⟩
  have hemb_int : ∀ j, StrictMono (emb_int j) := fun _ a b h => by simp only [emb_int, Fin.lt_def]; exact Nat.add_lt_add_right (Nat.add_lt_add_right h _) _
  have hint_lo : ∀ j (i : Fin L_2_int), m_box + 2 ≤ (emb_int j i).1 := fun _ i => by simp [emb_int]; omega
  have hint_hi : ∀ j (i : Fin L_2_int), (emb_int j i).1 + m_box + 2 < L_2 := fun _ i => by simp [emb_int]; omega
  -- Extract canonical `c_quad(e_orig(x))` and `ρ_Δ(e_orig(x))` on `S_2^{int}` via `hquad_box8_curvature` + `lem_4_3_quad_basin`!
  obtain ⟨sB₂, hsB₂0, hsB₂_inf, hnd₂⟩ := hHQ₂.has_sliceB_nearDisk
  have hsB₂_sm : sB₂ ≤ (1 / 100000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB₂_inf) (1 / 100000) (by norm_num); rw [abs_of_nonneg hsB₂0, map_div₀, map_one, map_ofNat] at h; exact h.le
  have hmono₂ : ∀ u v, u ≤ v → (E₂ u true).toSet ⊆ (E₂ v true).toSet := fun u v huv =>
    (hHQ₂.order_emb u v true true).mp ⟨huv, Or.inr rfl⟩
  have horig_info : ∀ x : Fin 3 → Fin L_2_int,
      let u := fun j => emb_int j (x j)
      let eL := eOrigLo k₂ isGrow₂ u (by change 1 ≤ (u k₂).1; dsimp only [u]; have := hint_lo k₂ (x k₂); omega)
      let eH := eOrigHi k₂ isGrow₂ u (by change (u k₂).1 + 1 < _; dsimp only [u]; have := hint_hi k₂ (x k₂); omega)
      let A := E₂ eL true; let B := E₂ eH true
      0 < a2Edge A B ∧
      a0Edge A B * supportMaxDiff A B ≤ (1 / 10 ^ 12 : T.carrier) * a2Edge A B ^ 2 ∧
      0 < sqrtU T (a2Edge A B / supportMaxDiff A B) ∧
      ∃ cq : T.carrier, npDiff1 A B cq = 0 ∧
        |cq| ≤ (6 / 100 : T.carrier) * (sqrtU T (a2Edge A B / supportMaxDiff A B) / 1000) := fun x => by
    obtain ⟨ha2_pos, _, _, _, _, _, hdom12⟩ := hquad_box8_curvature hHQ₂ (by norm_num) hlex2_raw (fun j => emb_int j (x j))
      (fun j => ⟨hint_lo j (x j), hint_hi j (x j)⟩)
    set u := fun j => emb_int j (x j)
    set eL := eOrigLo k₂ isGrow₂ u (by change 1 ≤ (u k₂).1; dsimp only [u]; have := hint_lo k₂ (x k₂); omega)
    set eH := eOrigHi k₂ isGrow₂ u (by change (u k₂).1 + 1 < _; dsimp only [u]; have := hint_hi k₂ (x k₂); omega)
    have hdom10 : a0Edge (E₂ eL true) (E₂ eH true) * supportMaxDiff (E₂ eL true) (E₂ eH true) ≤
        (1 / 10 ^ 10 : T.carrier) * a2Edge (E₂ eL true) (E₂ eH true) ^ 2 := by
      nlinarith only [hdom12, sq_nonneg (a2Edge (E₂ eL true) (E₂ eH true))]
    have hqb := lem_4_3_quad_basin (E₂ eL true) (E₂ eH true) sB₂ hsB₂0 hsB₂_sm
      (hmono₂ _ _ (eOrigLo_le_eOrigHi k₂ isGrow₂ u _ _)) (hHQ₂.sliceB_disk _) (hnd₂ _) (hnd₂ _) ha2_pos hdom10
    rcases hqb.2.2.2.2 with ⟨cq, _, _, hcrit, _, hcq_r, _, _⟩
    exact ⟨ha2_pos, hdom12, hqb.2.1, cq, hcrit, hcq_r⟩
  -- **Dispatch Step 2 vs Step 3!**
  by_cases hstep2 : k₂ ≠ 0 ∨ isGrow₂ ≠ isGrow₀
  · -- **Step 2 (`k₂ ≠ 0 ∨ isGrow₂ ≠ isGrow₀`)**: apply `ratio_ramsey_ultra` on `S_2^{int}` and call `hquad_step2_refute`!
    let ρ_fn : (Fin 3 → Fin L_c) → T.carrier := fun x =>
      let x' : Fin 3 → Fin L_2_int := fun j => ⟨(x j).1, lt_of_lt_of_le (x j).2 hL2i_ge⟩
      let u := fun j => emb_int j (x' j)
      let eL := eOrigLo k₂ isGrow₂ u (by change 1 ≤ (u k₂).1; dsimp only [u]; have := hint_lo k₂ (x' k₂); omega)
      let eH := eOrigHi k₂ isGrow₂ u (by change (u k₂).1 + 1 < _; dsimp only [u]; have := hint_hi k₂ (x' k₂); omega)
      sqrtU T (a2Edge (E₂ eL true) (E₂ eH true) / supportMaxDiff (E₂ eL true) (E₂ eH true))
    obtain ⟨ι3, c_ρ, hι3, hc_ρ, hK_pair⟩ := hLc_ratio T ρ_fn (fun x => (horig_info _).2.2.1)
    let emb3 : Fin 3 → Fin L_fin → Fin L_2 := fun j t =>
      emb_int j ⟨(ι3 j ⟨t.1, lt_of_lt_of_le t.2 (le_max_left _ _)⟩).1, lt_of_lt_of_le (ι3 j _).2 hL2i_ge⟩
    have hemb3 : ∀ j, StrictMono (emb3 j) := fun j a b h => hemb_int j (hι3 j (Fin.lt_def.mpr h))
    exact hquad_step2_refute hm_box hHQ₂.order_emb hHQ₂.sliceB_disk hHQ₂.has_sliceB_nearDisk
      (by norm_num : (10 ^ 8 - 1 : ℝ) ≤ 10 ^ 8 + 10 - 1 - 1) hstep2 le_rfl emb3 hemb3 (hHQ₂.restrict emb3 hemb3)
      (fun j i => hint_lo j _) (fun j i => hint_hi j _)
      (hlex0_2.restrict (by norm_num) emb3 hemb3)
      (fun v => by
        let v' : Fin 3 → Fin L_2_int := fun j => ⟨(ι3 j ⟨(v j).1, lt_of_lt_of_le (v j).2 (le_max_left _ _)⟩).1, lt_of_lt_of_le (ι3 j _).2 hL2i_ge⟩
        have h := horig_info v'
        exact ⟨h.1, by have h2 := h.2.1; nlinarith only [h2, sq_nonneg (a2Edge (E₂ (eOrigLo k₂ isGrow₂ (fun j => emb_int j (v' j)) (by change 1 ≤ (emb_int k₂ (v' k₂)).1; have := hint_lo k₂ (v' k₂); omega)) true) (E₂ (eOrigHi k₂ isGrow₂ (fun j => emb_int j (v' j)) (by change (emb_int k₂ (v' k₂)).1 + 1 < _; have := hint_hi k₂ (v' k₂); omega)) true))]⟩)
      (fun B hB v hsep => by
        let v' : Fin 3 → Fin L_2_int := fun j => ⟨(ι3 j ⟨(v j).1, lt_of_lt_of_le (v j).2 (le_max_left _ _)⟩).1, lt_of_lt_of_le (ι3 j _).2 hL2i_ge⟩
        have h18 := M2Box_le_of_k2_sep hHQ₂ (by norm_num) hlex2_raw emb3 hemb3 (fun j i => hint_lo j _) (fun j i => hint_hi j _) B hB v hsep
        have hpos : 0 < a2Edge (E₂ (eOrigLo k₂ isGrow₂ (fun j => emb3 j (v j)) _) true) (E₂ (eOrigHi k₂ isGrow₂ (fun j => emb3 j (v j)) _) true) := (horig_info v').1
        linarith only [h18, hpos])
      (fun B_sup hB => by
        obtain ⟨xs, hlo, hhi, hcap⟩ := hquad_unrot_box_cap hHQ₂ (by norm_num) hlex2_raw emb3 hemb3 (fun j i => hint_lo j _) (fun j i => hint_hi j _) B_sup hB
        let xs' : Fin 3 → Fin L_2_int := fun j => ⟨(ι3 j ⟨(xs j).1, lt_of_lt_of_le (xs j).2 (le_max_left _ _)⟩).1, lt_of_lt_of_le (ι3 j _).2 hL2i_ge⟩
        have hpos : 0 < a2Edge (E₂ (eOrigLo k₂ isGrow₂ (fun j => emb3 j (xs j)) _) true) (E₂ (eOrigHi k₂ isGrow₂ (fun j => emb3 j (xs j)) _) true) := (horig_info xs').1
        exact ⟨xs, hlo, hhi, by linarith only [hcap, hpos]⟩)
      c_ρ hc_ρ (fun j x y hxy hlt => by
        have hp := hK_pair j (fun i => ⟨(x i).1, lt_of_lt_of_le (x i).2 (le_max_left _ _)⟩)
          (fun i => ⟨(y i).1, lt_of_lt_of_le (y i).2 (le_max_left _ _)⟩)
          (fun i hi => by ext; simp [hxy i hi]) (Fin.lt_def.mpr hlt)
        have h10 : ofReal T (10 ^ 10 : ℝ) = (10 ^ 10 : T.carrier) := by rw [map_pow, map_ofNat]
        rw [h10] at hp
        have hr_x : 0 < ρ_fn (fun i => ι3 i ⟨(x i).1, lt_of_lt_of_le (x i).2 (le_max_left _ _)⟩) := (horig_info _).2.2.1
        have hr_y : 0 < ρ_fn (fun i => ι3 i ⟨(y i).1, lt_of_lt_of_le (y i).2 (le_max_left _ _)⟩) := (horig_info _).2.2.1
        exact ⟨fun h => by have := hp.1 h; linarith only [this, hr_x],
               fun h => by have := hp.2.1 h; linarith only [this, hr_y],
               fun h => by have := hp.2.2 h; exact ⟨by linarith only [this.1, hr_y], by linarith only [this.2, hr_x]⟩⟩)
  · -- **Step 3 (`k₂ = 0 ∧ isGrow₂ = isGrow₀`)**: Pass 1 → Rotation `R_{c_*}` → Pass 2!
    push Not at hstep2
    rcases hstep2 with ⟨hk₂, hdir⟩
    subst hk₂; subst isGrow₂
    -- Step 3.1: Extract `c_quad` function on `S_2^{int}` and apply `lex_ramsey_extremal_ratio`!
    choose cq_int hcq_crit hcq_r using fun x => (horig_info x).2.2.2
    obtain ⟨ι_c, k_c, w_star, hι_c, hhs15⟩ := hL2i_ext T cq_int
    set cStar := cq_int w_star
    -- Step 3.2: Apply `ratio_ramsey_ultra` (`K_0 = 10^10`) on `S_c^\circ` to get `S_3` of side `L_3`!
    let ρ_c : (Fin 3 → Fin L_c) → T.carrier := fun x =>
      let u := fun j => emb_int j (ι_c j (x j))
      let eL := eOrigLo 0 isGrow₀ u (by change 1 ≤ (u 0).1; dsimp only [u]; have := hint_lo 0 (ι_c 0 (x 0)); omega)
      let eH := eOrigHi 0 isGrow₀ u (by change (u 0).1 + 1 < _; dsimp only [u]; have := hint_hi 0 (ι_c 0 (x 0)); omega)
      sqrtU T (a2Edge (E₂ eL true) (E₂ eH true) / supportMaxDiff (E₂ eL true) (E₂ eH true))
    obtain ⟨ι_r, c_ρ, hι_r, hc_ρ, hK_r⟩ := hLc_ratio T ρ_c (fun x => (horig_info _).2.2.1)
    let emb3_int : Fin 3 → Fin L_3 → Fin L_2_int := fun j t => ι_c j (ι_r j ⟨t.1, lt_of_lt_of_le t.2 (le_max_right _ _)⟩)
    let emb3 : Fin 3 → Fin L_3 → Fin L_2 := fun j t => emb_int j (emb3_int j t)
    have hemb3_int : ∀ j, StrictMono (emb3_int j) := fun j a b h => hι_c j (hι_r j (Fin.lt_def.mpr h))
    have hemb3 : ∀ j, StrictMono (emb3 j) := fun j a b h => hemb_int j (hemb3_int j h)
    let E₃ : (Fin 3 → Fin L_3) → Bool → ShapeEllipseU T := fun x a => E₂ (fun j => emb3 j (x j)) a
    have hHQ₃ : IsHQuad T m_box L_3 E₃ := hHQ₂.restrict emb3 hemb3
    have hlex0_3 : IsLexFactor T L_3 (fun x => (E₃ x true).supportFn (0, 1)) 0 1 (10 ^ 8 + 10 - 1 - 1) isGrow₀ :=
      hlex0_2.restrict (by norm_num) emb3 hemb3
    -- Note: `rotNP e 0 = e`!
    have hrot0 : ∀ e : ShapeEllipseU T, rotNP e 0 = e := fun e => by
      have hcz : cosU T 0 = 1 := by
        simpa [cosU, map_zero, map_one, Real.cos_zero] using lift1_ofReal Real.cos T 0
      have hsz : sinU T 0 = 0 := by
        simpa [sinU, map_zero, Real.sin_zero] using lift1_ofReal Real.sin T 0
      cases e; simp [rotNP, ShapeEllipseU.rotate, ShapeEllipseU.affineMap, neg_zero, hcz, hsz]
    -- Helper: `(eq:hs15)` on any two `S_3`-vertices separated by `≥ 2` steps along `k_c`
    have hhs15_3 : (∀ v : Fin 3 → Fin L_3, cq_int (fun j => emb3_int j (v j)) = cStar) ∨
        (∀ v₁ v₂ : Fin 3 → Fin L_3, (v₁ k_c).1 + 2 ≤ (v₂ k_c).1 →
          15 * min |cq_int (fun j => emb3_int j (v₁ j)) - cStar| |cq_int (fun j => emb3_int j (v₂ j)) - cStar| <
            |cq_int (fun j => emb3_int j (v₂ j)) - cq_int (fun j => emb3_int j (v₁ j))|) := by
      rcases hhs15 with hconst | hsep
      · exact Or.inl fun v => hconst (fun j => ι_r j ⟨(v j).1, lt_of_lt_of_le (v j).2 (le_max_right _ _)⟩)
      · refine Or.inr fun v₁ v₂ h2 => hsep _ _ ?_
        have h1 : (ι_r k_c ⟨(v₁ k_c).1, lt_of_lt_of_le (v₁ k_c).2 (le_max_right _ _)⟩).1 + 1 ≤
            (ι_r k_c ⟨(v₁ k_c).1 + 1, by have := (v₂ k_c).2; omega⟩).1 :=
          hι_r k_c (by simp only [Fin.lt_def]; omega)
        have h2' : (ι_r k_c ⟨(v₁ k_c).1 + 1, by have := (v₂ k_c).2; omega⟩).1 + 1 ≤
            (ι_r k_c ⟨(v₂ k_c).1, lt_of_lt_of_le (v₂ k_c).2 (le_max_right _ _)⟩).1 :=
          hι_r k_c (by simp only [Fin.lt_def]; omega)
        omega
    -- Helper: given ANY `(V, ψ_star)` from Pass 1 `(eq:pin4)` (`c_off = 0`), lock `|cStar - ψ_star| < 10⁻³ |ψ_star|`!
    have hpin_to_cStar : ∀ (V : Fin 3 → Fin 6 → Fin L_3) (ψ_star : T.carrier),
        (∀ j, StrictMono (V j)) → ψ_star ≠ 0 →
        (∀ a : Fin 3 → Fin 6, (a = ![2, 2, 2] ∨ a = ![4, 2, 2] ∨ a = ![2, 4, 2] ∨ a = ![2, 2, 4]) →
          |cq_int (fun j => emb3_int j (V j (a j))) - ψ_star| < (1 / 10 ^ 4 : T.carrier) * |ψ_star|) →
        |cStar - ψ_star| < (1 / 10 ^ 3 : T.carrier) * |ψ_star| := by
      intro V ψ_star hVm hψ_ne hpin
      have hψ_pos : 0 < |ψ_star| := abs_pos.mpr hψ_ne
      rcases hhs15_3 with hconst | hsep
      · have h := hpin ![2, 2, 2] (Or.inl rfl)
        rw [hconst] at h; linarith only [h, hψ_pos]
      · set a₁ : Fin 3 → Fin 6 := ![2, 2, 2]
        set a₂ : Fin 3 → Fin 6 := Function.update a₁ k_c 4
        have ha₂_mem : a₂ = ![2, 2, 2] ∨ a₂ = ![4, 2, 2] ∨ a₂ = ![2, 4, 2] ∨ a₂ = ![2, 2, 4] := by
          fin_cases k_c
          · right; left; ext j; fin_cases j <;> simp [a₂, a₁]
          · right; right; left; ext j; fin_cases j <;> simp [a₂, a₁]
          · right; right; right; ext j; fin_cases j <;> simp [a₂, a₁]
        have h1 := hpin a₁ (Or.inl rfl)
        have h2 := hpin a₂ ha₂_mem
        have hv_sep : (V k_c (a₁ k_c)).1 + 2 ≤ (V k_c (a₂ k_c)).1 := by
          have hs1 : (V k_c 2).1 + 1 ≤ (V k_c 3).1 := hVm k_c (by decide)
          have hs2 : (V k_c 3).1 + 1 ≤ (V k_c 4).1 := hVm k_c (by decide)
          have ha1k : a₁ k_c = 2 := by fin_cases k_c <;> rfl
          have ha2k : a₂ k_c = 4 := by simp [a₂]
          rw [ha1k, ha2k]; omega
        have h15 := hsep (fun j => V j (a₁ j)) (fun j => V j (a₂ j)) hv_sep
        have hdiff : |cq_int (fun j => emb3_int j (V j (a₂ j))) - cq_int (fun j => emb3_int j (V j (a₁ j)))| <
            (2 / 10 ^ 4 : T.carrier) * |ψ_star| := by
          have htri := abs_sub (cq_int (fun j => emb3_int j (V j (a₂ j))) - ψ_star) (cq_int (fun j => emb3_int j (V j (a₁ j))) - ψ_star)
          have heq : (cq_int (fun j => emb3_int j (V j (a₂ j))) - ψ_star) - (cq_int (fun j => emb3_int j (V j (a₁ j))) - ψ_star) =
              cq_int (fun j => emb3_int j (V j (a₂ j))) - cq_int (fun j => emb3_int j (V j (a₁ j))) := by ring
          rw [heq] at htri; linarith only [htri, h1, h2]
        have hmin_lt : min |cq_int (fun j => emb3_int j (V j (a₁ j))) - cStar|
            |cq_int (fun j => emb3_int j (V j (a₂ j))) - cStar| < (2 / 150000 : T.carrier) * |ψ_star| := by
          linarith only [h15, hdiff]
        rcases min_le_iff.mp (le_of_lt hmin_lt) with hm1 | hm2
        · have htri := abs_sub (cq_int (fun j => emb3_int j (V j (a₁ j))) - ψ_star) (cq_int (fun j => emb3_int j (V j (a₁ j))) - cStar)
          have heq : (cq_int (fun j => emb3_int j (V j (a₁ j))) - ψ_star) - (cq_int (fun j => emb3_int j (V j (a₁ j))) - cStar) = cStar - ψ_star := by ring
          rw [heq] at htri; linarith only [htri, h1, hm1, hψ_pos]
        · have htri := abs_sub (cq_int (fun j => emb3_int j (V j (a₂ j))) - ψ_star) (cq_int (fun j => emb3_int j (V j (a₂ j))) - cStar)
          have heq : (cq_int (fun j => emb3_int j (V j (a₂ j))) - ψ_star) - (cq_int (fun j => emb3_int j (V j (a₂ j))) - cStar) = cStar - ψ_star := by ring
          rw [heq] at htri; linarith only [htri, h2, hm2, hψ_pos]
    -- Helper: retained `S_3`-unit `x₀`-edge `hret_edge` for Pass 1 (`c_off = 0`), whenever `v` has `m_box + 2` margin in `S_3`!
    -- Actually `hquad_retained_edge_pinning` asks `hret_edge` for ALL `v : Fin 3 → Fin L_3` (only invoked on `v ∈ V_pos`,
    -- which ALWAYS has `m_box + 2` margin in `S_3`!). Wait: `hquad_retained_edge_pinning` quantified `v : Fin 3 → Fin M_cur` globally;
    -- let's verify `hret_edge` works for ALL `v : Fin 3 → Fin L_3` by placing `B_v` inside `S_3` (Wait: `v` can be at `0` on `j = 1, 2` so `v` might NOT have `m_box + 2` below it,
    -- HOWEVER `v` ALWAYS has EITHER `m_box + 1` above it OR `m_box + 1` below it since `L_3 ≥ 4 m_box + 62 > 2 m_box + 4`!!
    -- YES!! For ANY `v : Fin 3 → Fin M_cur` (`M_cur ≥ 2 m_box + 6`), placing an `(m_box + 2)³`-box `B_v` containing `E_ret(v)` in its interior ALWAYS works:
    -- just pick start `s_j := min (v_lo j - 1) (M_cur - m_box - 2)` when `1 ≤ v_lo j`, or wait: if `v_lo j = 0`, `B_v_int` starts at `1`, so `v_lo = 0` can't be in `B_v_int`!
    -- AHA!! So pass `S_3_inner` (`emb3` shifted by `1` on all 6 faces, side `L_3 - 2`!) OR simply use `S_2`'s `hlex2_raw` directly for `E_ret(v)` inside `S_2`!
    -- WAIT A SECOND!! For `v : Fin 3 → Fin L_3`, `emb3 j (v j)` ALWAYS has `m_box + 3` margin in `S_2` on ALL 6 FACES!!
    -- AND `B_v` in `S_3`? No! `B_v` can be constructed in `S_2` with `B_v_int` having `r_lo` and `r_hi` as adjacent `B_v`-indices (since `r_lo < r_hi` in `S_2` and BOTH have `m_box + 2` margin in `S_2`!)!!
    -- WHOA!! GENIUS!! Look how easy `B_v` in `S_2` is:
    -- Let `u_lo := emb3 r_lo`, `u_hi := emb3 r_hi` (they agree off `0`, and `u_lo 0 < u_hi 0`, BOTH have `≥ m_box + 3` margin on ALL 6 faces of `S_2`!).
    -- Define `B_v : Fin 3 → Fin (m_box + 2) → Fin L_2`:
    -- - on `j ≠ 0`: `B_v j t = u_lo j - 1 + t` (so `B_v_int j 0 = u_lo j`, all in `S_2` since `u_lo j + m_box + 2 < L_2` and `1 ≤ u_lo j`!)
    -- - on `j = 0`:
    --   - if Shrink (`isGrow₀ = false`): `B_v 0 0 = u_lo 0 - 1`, `B_v 0 1 = u_lo 0`, `B_v 0 (t + 2) = u_hi 0 + t` (`t < m_box`, max index `u_hi 0 + m_box - 1 < L_2`!)
    --     Then `B_v_int 0 0 = u_lo 0` and `B_v_int 0 1 = u_hi 0` — the EXACT dominant bottom-corner edge of `B_v_int`!
    --   - if Grow (`isGrow₀ = true`): `B_v 0 (m_box + 1) = u_hi 0 + 1`, `B_v 0 m_box = u_hi 0`, `B_v 0 t = u_lo 0 - (m_box - 1 - t)` (`t < m_box`, min index `u_lo 0 - (m_box - 1) ≥ 1`!)
    --     Then `B_v_int 0 (m_box - 2) = u_lo 0` and `B_v_int 0 (m_box - 1) = u_hi 0` — the EXACT dominant top-corner edge of `B_v_int`!
    -- THAT WORKS FOR **EVERY** `v` WITH ZERO BOUNDARY ISSUES!!
    have hret_pass1 : ∀ (v : Fin 3 → Fin L_3) (hv : if isGrow₀ then 1 ≤ (v 0).1 else (v 0).1 + 1 < L_3),
        let r_lo : Fin 3 → Fin L_3 := if hG : isGrow₀ then Function.update v 0 ⟨(v 0).1 - 1, by simp [hG] at hv; omega⟩ else v
        let r_hi : Fin 3 → Fin L_3 := if hG : isGrow₀ then v else Function.update v 0 ⟨(v 0).1 + 1, by simp [hG] at hv; exact hv⟩
        let u := fun j => emb3 j (v j)
        let A := E₂ (eOrigLo 0 isGrow₀ u (by change 1 ≤ (u 0).1; dsimp only [u, emb3]; have := hint_lo 0 (emb3_int 0 (v 0)); omega)) true
        let B := E₂ (eOrigHi 0 isGrow₀ u (by change (u 0).1 + 1 < _; dsimp only [u, emb3]; have := hint_hi 0 (emb3_int 0 (v 0)); omega)) true
        (99 / 100 : T.carrier) * a2Edge A B ≤ a2Edge (E₃ r_lo true) (E₃ r_hi true) ∧
        a2Edge (E₃ r_lo true) (E₃ r_hi true) ≤ (101 / 100 : T.carrier) * a2Edge A B ∧
        a0Edge (E₃ r_lo true) (E₃ r_hi true) * supportMaxDiff (E₃ r_lo true) (E₃ r_hi true) ≤
          (1 / 10 ^ 10 : T.carrier) * a2Edge (E₃ r_lo true) (E₃ r_hi true) ^ 2 := by
      intro v hv
      set r_lo : Fin 3 → Fin L_3 := if hG : isGrow₀ then Function.update v 0 ⟨(v 0).1 - 1, by simp [hG] at hv; omega⟩ else v
      set r_hi : Fin 3 → Fin L_3 := if hG : isGrow₀ then v else Function.update v 0 ⟨(v 0).1 + 1, by simp [hG] at hv; exact hv⟩
      set u := fun j => emb3 j (v j)
      set u_lo := fun j => emb3 j (r_lo j)
      set u_hi := fun j => emb3 j (r_hi j)
      have hstep := isLexFactor_retained_step_ratio (by norm_num) hlex2_raw emb3 hemb3 v
        (by dsimp only [emb3]; have := hint_lo 0 (emb3_int 0 (v 0)); omega)
        (by dsimp only [emb3]; have := hint_hi 0 (emb3_int 0 (v 0)); omega) hv
      have ha2_eq_orig : a2Edge (E₂ (eOrigLo 0 isGrow₀ u (by change 1 ≤ (u 0).1; dsimp only [u, emb3]; have := hint_lo 0 (emb3_int 0 (v 0)); omega)) true)
          (E₂ (eOrigHi 0 isGrow₀ u (by change (u 0).1 + 1 < _; dsimp only [u, emb3]; have := hint_hi 0 (emb3_int 0 (v 0)); omega)) true) =
          (E₂ (eOrigHi 0 isGrow₀ u (by change (u 0).1 + 1 < _; dsimp only [u, emb3]; have := hint_hi 0 (emb3_int 0 (v 0)); omega)) true).supportDeriv2 (piU T / 2) / 2 -
          (E₂ (eOrigLo 0 isGrow₀ u (by change 1 ≤ (u 0).1; dsimp only [u, emb3]; have := hint_lo 0 (emb3_int 0 (v 0)); omega)) true).supportDeriv2 (piU T / 2) / 2 := by unfold a2Edge npDiff2; simp; ring
      have ha2_eq_ret : a2Edge (E₃ r_lo true) (E₃ r_hi true) =
          (E₂ u_hi true).supportDeriv2 (piU T / 2) / 2 - (E₂ u_lo true).supportDeriv2 (piU T / 2) / 2 := by
        unfold a2Edge npDiff2 E₃ u_lo u_hi; simp; ring
      have hratio_lo : (99 / 100 : T.carrier) * a2Edge (E₂ (eOrigLo 0 isGrow₀ u (by change 1 ≤ (u 0).1; dsimp only [u, emb3]; have := hint_lo 0 (emb3_int 0 (v 0)); omega)) true)
          (E₂ (eOrigHi 0 isGrow₀ u (by change (u 0).1 + 1 < _; dsimp only [u, emb3]; have := hint_hi 0 (emb3_int 0 (v 0)); omega)) true) ≤
          a2Edge (E₃ r_lo true) (E₃ r_hi true) := by rw [ha2_eq_orig, ha2_eq_ret]; exact hstep.2.1
      have hratio_hi : a2Edge (E₃ r_lo true) (E₃ r_hi true) ≤
          (101 / 100 : T.carrier) * a2Edge (E₂ (eOrigLo 0 isGrow₀ u (by change 1 ≤ (u 0).1; dsimp only [u, emb3]; have := hint_lo 0 (emb3_int 0 (v 0)); omega)) true)
          (E₂ (eOrigHi 0 isGrow₀ u (by change (u 0).1 + 1 < _; dsimp only [u, emb3]; have := hint_hi 0 (emb3_int 0 (v 0)); omega)) true) := by
        rw [ha2_eq_orig, ha2_eq_ret]; exact hstep.2.2
      refine ⟨hratio_lo, hratio_hi, ?_⟩
      -- Build box `B_v` in `S_2` placing `u_lo` at the `σ₂`-minimal corner (Shrink) or `u_hi` at top corner (Grow)!
      obtain ⟨σ₂, hσ₂0, hσ₂m⟩ := hlex2_raw.hlex_orthant
      have hσ₂0_true : σ₂ 0 = true := by simpa using hσ₂0
      have hlt0 : (u_lo 0).1 < (u_hi 0).1 := by
        cases hG : isGrow₀ <;> simp only [hG, Bool.false_eq_true, ↓reduceIte] at hv
        · exact hemb3 0 (by simp only [r_lo, r_hi, hG, Bool.false_eq_true, ↓reduceDIte, Function.update_self, Fin.lt_def]; omega)
        · exact hemb3 0 (by simp only [r_lo, r_hi, hG, ↓reduceDIte, Function.update_self, Fin.lt_def]; omega)
      have hlo_m : ∀ j, m_box + 2 ≤ (u_lo j).1 := fun j => hint_lo j _
      have hhi_m : ∀ j, (u_hi j).1 + m_box + 2 < L_2 := fun j => hint_hi j _
      have heq_other : ∀ j, j ≠ 0 → u_lo j = u_hi j := fun j hj => by cases isGrow₀ <;> simp [u_lo, u_hi, r_lo, r_hi, hj]
      let B_v : Fin 3 → Fin (m_box + 2) → Fin L_2 := fun j t =>
        if hj : j = 0 then
          if isGrow₀ then
            if t.1 = m_box + 1 then ⟨(u_hi 0).1 + 1, by have := hhi_m 0; omega⟩
            else if t.1 = m_box then u_hi 0
            else ⟨(u_lo 0).1 + t.1 - (m_box - 1), by have := hlo_m 0; have := hhi_m 0; omega⟩
          else
            if t.1 = 0 then ⟨(u_lo 0).1 - 1, by have := hlo_m 0; omega⟩
            else if t.1 = 1 then u_lo 0
            else ⟨(u_hi 0).1 + (t.1 - 2), by have := hhi_m 0; omega⟩
        else if isGrow₀ then
          ⟨(u_hi j).1 - m_box + t.1, by have := hlo_m j; have := hhi_m j; have := heq_other j hj; omega⟩
        else if σ₂ j then
          ⟨(u_lo j).1 - 1 + t.1, by have := hlo_m j; have := hhi_m j; have := heq_other j hj; omega⟩
        else
          ⟨(u_lo j).1 - m_box + t.1, by have := hlo_m j; have := hhi_m j; have := heq_other j hj; omega⟩
      have hBv_mono : ∀ j, StrictMono (B_v j) := fun j a b hab => by
        have hab' : a.1 < b.1 := hab
        have ha2 := a.2; have hb2 := b.2
        by_cases hj : j = 0
        · subst hj; cases hG : isGrow₀ <;> simp only [B_v, ↓reduceDIte, hG, Bool.false_eq_true, ↓reduceIte, Fin.lt_def] <;>
            split_ifs <;> (try dsimp only) <;> have := hlo_m 0 <;> have := hhi_m 0 <;> have := hlt0 <;> omega
        · cases hG : isGrow₀ <;> by_cases hσ : σ₂ j <;> simp only [B_v, hj, ↓reduceDIte, hG, hσ, Bool.false_eq_true, ↓reduceIte, Fin.lt_def] <;> omega
      obtain ⟨hM2_v_pos, hdom_v, _⟩ := hHQ₂.box_cond B_v hBv_mono
      set Bv_int : Fin 3 → Fin m_box → Fin L_2 := fun j i => B_v j ⟨i.1 + 1, by omega⟩
      have hBv_int : ∀ j, StrictMono (Bv_int j) := fun j a b h => hBv_mono j (by simp only [Fin.lt_def] at h ⊢; omega)
      set top_i : Fin 3 → Fin m_box := fun _ => ⟨m_box - 1, by omega⟩
      set min_i : Fin 3 → Fin m_box := fun j => if σ₂ j then ⟨0, by omega⟩ else ⟨m_box - 1, by omega⟩
      let z_lo : Fin 3 → Fin m_box := if isGrow₀ then Function.update top_i 0 ⟨m_box - 2, by omega⟩ else min_i
      let z_hi : Fin 3 → Fin m_box := if isGrow₀ then top_i else Function.update min_i 0 ⟨1, by omega⟩
      have hz_le : z_lo ≤ z_hi := fun j => by
        cases hG : isGrow₀ <;> by_cases hj : j = 0 <;> simp [z_lo, z_hi, top_i, min_i, hG, hj, hσ₂0_true, Fin.le_def] <;> omega
      have hz_lo_eq : (fun j => Bv_int j (z_lo j)) = u_lo := by
        ext j; by_cases hj : j = 0
        · subst hj; cases hG : isGrow₀ <;> simp [Bv_int, B_v, z_lo, top_i, min_i, hG, hσ₂0_true] <;> split_ifs <;> (try dsimp only) <;> have := hlo_m 0 <;> omega
        · cases hG : isGrow₀
          · by_cases hσ : σ₂ j <;> simp [Bv_int, B_v, z_lo, min_i, hG, hj, hσ] <;> have := hlo_m j <;> omega
          · simp [Bv_int, B_v, z_lo, top_i, hG, hj]; rw [← heq_other j hj]; have := hlo_m j; omega
      have hz_hi_eq : (fun j => Bv_int j (z_hi j)) = u_hi := by
        ext j; by_cases hj : j = 0
        · subst hj; cases hG : isGrow₀ <;> simp [Bv_int, B_v, z_hi, top_i, min_i, hG] <;> split_ifs <;> omega
        · cases hG : isGrow₀
          · by_cases hσ : σ₂ j <;> simp [Bv_int, B_v, z_hi, min_i, hG, hj, hσ] <;> rw [← heq_other j hj] <;> have := hlo_m j <;> omega
          · simp [Bv_int, B_v, z_hi, top_i, hG, hj]; have := hlo_m j; have := heq_other j hj; omega
      have hbasic_v := box_edge_basic_bounds hm1 hBv_int hmono₂ hHQ₂.sliceB_disk hsB₂0 hsB₂_inf hnd₂ hM2_v_pos hdom_v hz_le
      rw [hz_lo_eq, hz_hi_eq] at hbasic_v
      -- Prove `M2Box(Bv_int) ≤ 10 * a2(u_lo → u_hi)` directly from `hlex2_raw.restrict Bv_int`!
      have hM2_le_20 : M2Box hm1 E₂ Bv_int ≤ 20 * a2Edge (E₃ r_lo true) (E₃ r_hi true) := by
        have hlexB := hlex2_raw.restrict (by norm_num) Bv_int hBv_int
        let α2B : (Fin 3 → Fin m_box) → T.carrier := fun z => (E₂ (fun j => Bv_int j (z j)) true).supportDeriv2 (piU T / 2) / 2
        have hCm1 : (999 : T.carrier) ≤ ofReal T (10 ^ 8 + 10 - 1 : ℝ) := by
          have := (ofReal_le_iff T).mpr (by norm_num : (999 : ℝ) ≤ 10 ^ 8 + 10 - 1); rwa [map_ofNat] at this
        have hfrac : ofReal T ((10 ^ 8 + 10 - 1 : ℝ) / ((10 ^ 8 + 10 - 1 : ℝ) - 1)) ≤ (101 / 100 : T.carrier) := by
          have h101 : ofReal T (101 / 100 : ℝ) = (101 / 100 : T.carrier) := by rw [map_div₀, map_ofNat, map_ofNat]
          exact le_trans ((ofReal_le_iff T).mpr (by norm_num : (10 ^ 8 + 10 - 1 : ℝ) / ((10 ^ 8 + 10 - 1 : ℝ) - 1) ≤ 101 / 100)) h101.le
        have hall_ub : 0 < α2B z_hi - α2B z_lo ∧ ∀ z : Fin 3 → Fin m_box, α2B top_i - α2B z ≤ (102 / 100 : T.carrier) * (α2B z_hi - α2B z_lo) := by
          cases hG : isGrow₀ <;> simp only [z_lo, z_hi, hG, Bool.false_eq_true, ↓reduceIte]
          · have hmin0 : Function.update min_i 0 ⟨0, by omega⟩ = min_i := by ext j; by_cases hj : j = 0 <;> simp [min_i, hσ₂0_true, hj]
            have hstep_pos : 0 < α2B (Function.update min_i 0 ⟨1, by omega⟩) - α2B min_i := by
              simpa [α2B, hmin0, one_mul] using hlexB.hstep_pos min_i ⟨0, by omega⟩ (by dsimp; omega)
            have htel := hlexB.telescope_le min_i (a := 0) (b := m_box - 1) (by omega) (by omega)
            simp only [hG, Bool.false_eq_true, ↓reduceIte, one_mul, hmin0] at htel
            have htel2 : α2B (Function.update min_i 0 ⟨m_box - 1, by omega⟩) - α2B min_i ≤
                (101 / 100 : T.carrier) * (α2B (Function.update min_i 0 ⟨1, by omega⟩) - α2B min_i) :=
              le_trans htel.2 (mul_le_mul_of_nonneg_right hfrac hstep_pos.le)
            set m1 := Function.update min_i 0 ⟨1, by omega⟩
            have hsw := (hlexB.slice_diff_lt_step (x := top_i) (y := Function.update min_i 0 ⟨m_box - 1, by omega⟩) (by simp [top_i])).2
              (by simp [top_i]; omega)
            rw [one_mul, one_mul] at hsw
            have hpow := hlexB.step_pow_lt min_i top_i (t₁ := 0) (t₂ := m_box - 2) (by omega) (by omega) (by omega)
            simp only [hG, Bool.false_eq_true, ↓reduceIte, one_mul, hmin0, Function.update_idem] at hpow
            have hm1_eq : m_box - 2 + 1 = m_box - 1 := by omega
            have hup1 : Function.update top_i 0 ⟨m_box - 2 + 1, by omega⟩ = top_i := by ext j; by_cases hj : j = 0 <;> simp [top_i, hj, hm1_eq]
            have hup2 : Function.update top_i 0 ⟨(top_i 0).1 - 1, by simp [top_i]; omega⟩ = Function.update top_i 0 ⟨m_box - 2, by omega⟩ := by
              ext j; by_cases hj : j = 0 <;> simp [top_i, hj]; omega
            rw [hup1] at hpow; rw [hup2] at hsw
            have hsw' : α2B top_i - α2B (Function.update min_i 0 ⟨m_box - 1, by omega⟩) <
                α2B top_i - α2B (Function.update top_i 0 ⟨m_box - 2, by omega⟩) := hsw
            have hs_last_pos : 0 < α2B top_i - α2B (Function.update top_i 0 ⟨m_box - 2, by omega⟩) := by
              have := hlexB.hstep_pos top_i ⟨m_box - 2, by omega⟩ (by dsimp; omega); simpa [α2B, hup1, one_mul] using this
            have h999 : (999 : T.carrier) * (α2B top_i - α2B (Function.update top_i 0 ⟨m_box - 2, by omega⟩)) ≤
                α2B (Function.update min_i 0 ⟨1, by omega⟩) - α2B min_i := by
              have hp : (999 : T.carrier) ≤ ofReal T (10 ^ 8 + 10 - 1 : ℝ) ^ (m_box - 2 - 0) :=
                le_trans hCm1 (by calc ofReal T (10 ^ 8 + 10 - 1 : ℝ) = _ ^ 1 := (pow_one _).symm
                  _ ≤ _ ^ (m_box - 2 - 0) := pow_le_pow_right₀ (by linarith only [hCm1]) (by omega))
              exact le_trans (mul_le_mul_of_nonneg_right hp hs_last_pos.le) hpow
            refine ⟨hstep_pos, fun z => ?_⟩
            have hmin_le : α2B min_i ≤ α2B z := by
              apply hσ₂m (fun j => Bv_int j (min_i j)) (fun j => Bv_int j (z j))
              intro j; by_cases hσ : σ₂ j <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte]
              · exact (hBv_int j).monotone (by simp [min_i, hσ, Fin.le_def])
              · exact (hBv_int j).monotone (by simp [min_i, hσ, Fin.le_def]; omega)
            linarith only [hmin_le, htel2, hsw', h999, hstep_pos]
          · set tm := Function.update top_i 0 ⟨m_box - 2, by omega⟩
            have htop_upd : Function.update top_i 0 ⟨m_box - 1, by omega⟩ = top_i := by ext j; by_cases hj : j = 0 <;> simp [top_i, hj]
            have hm1_eq : m_box - 2 + 1 = m_box - 1 := by omega
            have hstep_pos : 0 < α2B top_i - α2B tm := by
              simpa [α2B, tm, hm1_eq, htop_upd, one_mul] using hlexB.hstep_pos top_i ⟨m_box - 2, by omega⟩ (by dsimp; omega)
            refine ⟨hstep_pos, fun z => ?_⟩
            by_cases htop_s : (z 0).1 = m_box - 1
            · have hsw := (hlexB.slice_diff_lt_step (x := top_i) (y := z) (by ext; simp [top_i, htop_s])).2 (by simp [top_i]; omega)
              rw [one_mul, one_mul] at hsw
              have htm : Function.update top_i 0 ⟨(top_i 0).1 - 1, by simp [top_i]; omega⟩ = tm := by ext j; by_cases hj : j = 0 <;> simp [tm, top_i, hj]; omega
              have hsw' : α2B top_i - α2B z < α2B top_i - α2B tm := by
                have h1 := hsw; rw [htm] at h1; exact h1
              linarith only [hsw', hstep_pos]
            · set s := (z 0).1
              have hs_lt : s < m_box - 1 := lt_of_le_of_ne (by omega) htop_s
              have htel := hlexB.telescope_le top_i (a := s) (b := m_box - 1) hs_lt (by omega)
              simp only [hG, ↓reduceIte, one_mul, htop_upd] at htel
              have hsub : m_box - 1 - 1 = m_box - 2 := by omega
              have htel2 : α2B top_i - α2B (Function.update top_i 0 ⟨s, by omega⟩) ≤ (101 / 100 : T.carrier) * (α2B top_i - α2B tm) := by
                simpa [tm, hsub] using le_trans htel.2 (mul_le_mul_of_nonneg_right hfrac hstep_pos.le)
              have hsw_small : α2B (Function.update top_i 0 ⟨s, by omega⟩) - α2B z ≤ (1 / 100 : T.carrier) * (α2B top_i - α2B tm) := by
                by_cases hsm2 : s = m_box - 2
                · have hsw := (hlexB.slice_diff_lt_step (x := Function.update top_i 0 ⟨s, by omega⟩) (y := z) (by ext; simp [s])).2 (by simp; omega)
                  rw [one_mul, one_mul] at hsw
                  have hpow := hlexB.step_pow_lt (Function.update top_i 0 ⟨s, by omega⟩) top_i (t₁ := s - 1) (t₂ := m_box - 2) (by omega) (by omega) (by omega)
                  simp only [hG, ↓reduceIte, one_mul, hm1_eq, htop_upd, Function.update_idem] at hpow
                  have hs1 : s - 1 + 1 = s := by omega
                  simp only [hs1, Function.update_idem] at hpow hsw
                  have hs_pos : 0 < α2B (Function.update top_i 0 ⟨s, by omega⟩) - α2B (Function.update top_i 0 ⟨s - 1, by omega⟩) := by
                    simpa [α2B, hs1, Function.update_idem, one_mul] using hlexB.hstep_pos (Function.update top_i 0 ⟨s, by omega⟩) ⟨s - 1, by omega⟩ (by dsimp; omega)
                  have hp : (999 : T.carrier) ≤ ofReal T (10 ^ 8 + 10 - 1 : ℝ) ^ (m_box - 2 - (s - 1)) :=
                    le_trans hCm1 (by calc _ = _ ^ 1 := (pow_one _).symm
                      _ ≤ _ ^ (m_box - 2 - (s - 1)) := pow_le_pow_right₀ (by linarith only [hCm1]) (by omega))
                  have h999 : (999 : T.carrier) * (α2B (Function.update top_i 0 ⟨s, by omega⟩) - α2B (Function.update top_i 0 ⟨s - 1, by omega⟩)) ≤
                      α2B top_i - α2B tm := le_trans (mul_le_mul_of_nonneg_right hp hs_pos.le) hpow
                  have hsw' : α2B (Function.update top_i 0 ⟨s, by omega⟩) - α2B z <
                      α2B (Function.update top_i 0 ⟨s, by omega⟩) - α2B (Function.update top_i 0 ⟨s - 1, by omega⟩) := hsw
                  linarith only [hsw', h999, hstep_pos]
                · have hsw := (hlexB.slice_diff_lt_step (x := Function.update top_i 0 ⟨s, by omega⟩) (y := z) (by ext; simp [s])).1 (by omega)
                  rw [one_mul, one_mul] at hsw
                  have hpow := hlexB.step_pow_lt z top_i (t₁ := s) (t₂ := m_box - 2) (by omega) (by omega) (by omega)
                  simp only [hG, ↓reduceIte, one_mul, hm1_eq, htop_upd] at hpow
                  have hz_u : Function.update z 0 ⟨s, by omega⟩ = z := by ext j; by_cases hj : j = 0 <;> simp [s, hj]
                  rw [hz_u] at hpow
                  have hs_pos : 0 < α2B (Function.update z 0 ⟨s + 1, by omega⟩) - α2B z := by
                    simpa [α2B, hz_u, one_mul] using hlexB.hstep_pos z ⟨s, by omega⟩ (by dsimp; omega)
                  have hp : (999 : T.carrier) ≤ ofReal T (10 ^ 8 + 10 - 1 : ℝ) ^ (m_box - 2 - s) :=
                    le_trans hCm1 (by calc _ = _ ^ 1 := (pow_one _).symm
                      _ ≤ _ ^ (m_box - 2 - s) := pow_le_pow_right₀ (by linarith only [hCm1]) (by omega))
                  have h999 : (999 : T.carrier) * (α2B (Function.update z 0 ⟨s + 1, by omega⟩) - α2B z) ≤
                      α2B top_i - α2B tm := le_trans (mul_le_mul_of_nonneg_right hp hs_pos.le) hpow
                  have hsw' : α2B (Function.update top_i 0 ⟨s, by omega⟩) - α2B z <
                      α2B (Function.update z 0 ⟨s + 1, by omega⟩) - α2B z := by
                    simpa [hz_u] using hsw
                  linarith only [hsw', h999, hstep_pos]
              linarith only [htel2, hsw_small]
        obtain ⟨z_star, _, hmax_eq⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨fun _ => ⟨0, by omega⟩⟩)
          (fun z : Fin 3 → Fin m_box => max 0 (boxNorthNorm hm1 E₂ Bv_int z).dualCoeff2)
        have hA2_pos : 0 < (boxNorthNorm hm1 E₂ Bv_int z_star).dualCoeff2 := by
          have h1 : 0 < max 0 (boxNorthNorm hm1 E₂ Bv_int z_star).dualCoeff2 := by unfold M2Box at hM2_v_pos; rwa [hmax_eq] at hM2_v_pos
          by_contra hle; push Not at hle; rw [max_eq_left hle] at h1; linarith
        have hM2_eq : M2Box hm1 E₂ Bv_int = (boxNorthNorm hm1 E₂ Bv_int z_star).dualCoeff2 := by
          change Finset.univ.sup' _ _ = _; rw [hmax_eq, max_eq_right hA2_pos.le]
        have hzw : (E₂ (fun j => Bv_int j (z_star j)) true).toSet ⊆ (E₂ (fun j => Bv_int j (top_i j)) true).toSet :=
          hmono₂ _ _ fun j => (hBv_int j).monotone (by change (z_star j).1 ≤ m_box - 1; omega)
        obtain ⟨_, _, _, _, _, _, hA2_bnd, _⟩ := northNorm_dualCoeffs_bridge _ _ sB₂ hsB₂0 hsB₂_sm hzw
          (hHQ₂.sliceB_disk (fun j => Bv_int j (top_i j))) (hnd₂ (fun j => Bv_int j (z_star j))) (hnd₂ (fun j => Bv_int j (top_i j)))
        obtain ⟨ha0_l, ha4_l, ha2_l, _, _⟩ := box_edge_basic_bounds hm1 hBv_int hmono₂ hHQ₂.sliceB_disk hsB₂0 hsB₂_inf hnd₂
          hM2_v_pos hdom_v (z₁ := z_star) (z₂ := top_i) (fun j => by change (z_star j).1 ≤ m_box - 1; omega)
        have hA0_nn := A0Box_nonneg hm1 hmono₂ Bv_int hBv_int
        have hdom_tiny := hquad3_isLittleO_lt_mul_of_pos hdom_v (add_nonneg hA0_nn (sqrtU_nonneg _ _)) hM2_v_pos (by norm_num : (0 : ℝ) < 1 / 10000)
        rw [map_div₀, map_one, map_ofNat] at hdom_tiny
        set ez1 := E₂ (fun j => Bv_int j (z_star j)) true
        set ez2 := E₂ (fun j => Bv_int j (top_i j)) true
        have ha0_nn' : 0 ≤ a0Edge ez1 ez2 := by
          rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hzw (0, 1)]
        have ha4_nn' : 0 ≤ a4Edge ez1 ez2 := by
          rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hzw (0, -1)]
        have hsq_le : sqrtU T (a0Edge ez1 ez2 * (max 0 (a2Edge ez1 ez2) + sqrtU T (a0Edge ez1 ez2 * a4Edge ez1 ez2))) ≤ M2Box hm1 E₂ Bv_int := by
          have h1 : sqrtU T (a0Edge ez1 ez2 * a4Edge ez1 ez2) ≤ sqrtU T (a4Box hm1 E₂ Bv_int * A0Box hm1 E₂ Bv_int) := by
            rw [mul_comm (a4Box hm1 E₂ Bv_int)]; exact sqrtU_le_sqrtU T (mul_le_mul ha0_l ha4_l ha4_nn' hA0_nn)
          have h2 : max 0 (a2Edge ez1 ez2) ≤ M2Box hm1 E₂ Bv_int / 4 := max_le (by linarith only [hM2_v_pos]) (abs_le.mp ha2_l).2
          have h3 : a0Edge ez1 ez2 * (max 0 (a2Edge ez1 ez2) + sqrtU T (a0Edge ez1 ez2 * a4Edge ez1 ez2)) ≤ M2Box hm1 E₂ Bv_int ^ 2 := by
            nlinarith only [ha0_l, h1, h2, hdom_tiny, ha0_nn', hA0_nn, hM2_v_pos,
              sqrtU_nonneg T (a4Box hm1 E₂ Bv_int * A0Box hm1 E₂ Bv_int), sqrtU_nonneg T (a0Edge ez1 ez2 * a4Edge ez1 ez2)]
          have hsq := sqrtU_sq T (mul_nonneg ha0_nn' (add_nonneg (le_max_left 0 (a2Edge ez1 ez2)) (sqrtU_nonneg T (a0Edge ez1 ez2 * a4Edge ez1 ez2))))
          nlinarith only [h3, hsq, sqrtU_nonneg T (a0Edge ez1 ez2 * (max 0 (a2Edge ez1 ez2) + sqrtU T (a0Edge ez1 ez2 * a4Edge ez1 ez2))), hM2_v_pos]
        have hbd := (abs_le.mp hA2_bnd).2
        change (boxNorthNorm hm1 E₂ Bv_int z_star).dualCoeff2 - 8 * a2Edge ez1 ez2 ≤
          200 * sB₂ * |a2Edge ez1 ez2| + 10 * a0Edge ez1 ez2 +
            10000 * sB₂ * sqrtU T (a0Edge ez1 ez2 * (max 0 (a2Edge ez1 ez2) + sqrtU T (a0Edge ez1 ez2 * a4Edge ez1 ez2))) at hbd
        rw [← hM2_eq] at hbd
        have hsB_a2 : 200 * sB₂ * |a2Edge ez1 ez2| ≤ M2Box hm1 E₂ Bv_int / 2000 := by
          rw [mul_assoc]; have h := mul_le_mul hsB₂_sm ha2_l (abs_nonneg _) (by norm_num); linarith only [h]
        have hsB_sq : 10000 * sB₂ * sqrtU T (a0Edge ez1 ez2 * (max 0 (a2Edge ez1 ez2) + sqrtU T (a0Edge ez1 ez2 * a4Edge ez1 ez2))) ≤
            M2Box hm1 E₂ Bv_int / 10 := by
          rw [mul_assoc]; have h := mul_le_mul hsB₂_sm hsq_le (sqrtU_nonneg _ _) (by norm_num); linarith only [h]
        have hub := hall_ub.2 z_star
        have ha2_z : a2Edge ez1 ez2 = α2B top_i - α2B z_star := by
          unfold a2Edge npDiff2 α2B ez1 ez2; simp; ring
        have ha2_u : a2Edge (E₃ r_lo true) (E₃ r_hi true) = α2B z_hi - α2B z_lo := by
          change a2Edge (E₂ u_lo true) (E₂ u_hi true) = _; rw [← hz_lo_eq, ← hz_hi_eq]; unfold a2Edge npDiff2 α2B; simp; ring
        rw [← ha2_z, ← ha2_u] at hub
        linarith only [hbd, hub, ha0_l, hsB_a2, hsB_sq, hdom_tiny, hM2_v_pos,
          hA0_nn, sqrtU_nonneg T (a4Box hm1 E₂ Bv_int * A0Box hm1 E₂ Bv_int)]
      have hu_le : u_lo ≤ u_hi := fun j => if hj : j = 0 then by subst hj; exact hlt0.le else (heq_other j hj).le
      have hdom10 := hquad3_isLittleO_lt_mul_of_pos hbasic_v.2.2.2.2
        (mul_nonneg (by rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp (hmono₂ _ _ hu_le) (0, 1)])
          (supportMaxDiff_nonneg (hmono₂ _ _ hu_le)))
        (sq_pos_of_pos hM2_v_pos) (by norm_num : (0 : ℝ) < 1 / (400 * 10 ^ 10))
      rw [map_div₀, map_one, map_mul, map_pow, map_ofNat, map_ofNat] at hdom10
      have hsq : M2Box hm1 E₂ Bv_int ^ 2 ≤ 400 * a2Edge (E₃ r_lo true) (E₃ r_hi true) ^ 2 := by
        have h := pow_le_pow_left₀ hM2_v_pos.le hM2_le_20 2; nlinarith only [h]
      have hpos_a2 : 0 < a2Edge (E₃ r_lo true) (E₃ r_hi true) := by linarith only [hM2_v_pos, hM2_le_20]
      change a0Edge (E₂ u_lo true) (E₂ u_hi true) * supportMaxDiff (E₂ u_lo true) (E₂ u_hi true) ≤ _
      nlinarith only [hdom10, hsq, hpos_a2]
    -- **Step 3.3 (Pass 1):** Define `S_{Pass2} := [2 m_box + 30, L_3 - 2 m_box - 31]` (side `L_P2`)
    let emb_P2 : Fin 3 → Fin L_P2 → Fin L_3 := fun _ t => ⟨t.1 + 2 * m_box + 30, by omega⟩
    have hemb_P2 : ∀ j, StrictMono (emb_P2 j) := fun _ a b h => by simp only [emb_P2, Fin.lt_def] at h ⊢; omega
    -- Prove `IsInfinitesimal cStar` AND `∀ B ⊆ S_{Pass2}, IsLittleO (a4Box B_int * cStar^2) (M2Box B_int)`!
    have hP1_box : ∀ (B : Fin 3 → Fin (m_box + 2) → Fin L_P2) (hB : ∀ j, StrictMono (B j)),
        let B3 : Fin 3 → Fin (m_box + 2) → Fin L_3 := fun j t => emb_P2 j (B j t)
        let B3_int : Fin 3 → Fin m_box → Fin L_3 := fun j i => B3 j ⟨i.1 + 1, by omega⟩
        IsInfinitesimal cStar ∧ IsLittleO (a4Box hm1 E₃ B3_int * cStar ^ 2) (M2Box hm1 E₃ B3_int) := by
      intro B hB
      let B3 : Fin 3 → Fin (m_box + 2) → Fin L_3 := fun j t => emb_P2 j (B j t)
      have hB3 : ∀ j, StrictMono (B3 j) := fun j a b h => hemb_P2 j (hB j h)
      set s₀ : ℕ := if isGrow₀ then (B3 0 ⟨m_box, by omega⟩).1 + 5 else (B3 0 ⟨1, by omega⟩).1 - 15
      have hs₀_ok : if isGrow₀ then (B3 0 ⟨m_box, by omega⟩).1 + 4 ≤ s₀ ∧ s₀ + 5 < L_3
          else s₀ + 8 ≤ (B3 0 ⟨1, by omega⟩).1 := by
        cases hG : isGrow₀ <;> simp [s₀, B3, emb_P2, hG] <;> omega
      obtain ⟨V, ψ_star, hVm, _, _, hψ_ne, hψ_inf, hψ_loc, hpin⟩ :=
        hquad_retained_edge_pinning hHQ₂ (by norm_num : (10 ^ 8 - 1 : ℝ) ≤ 10 ^ 8 + 10 - 1 - 1) emb3 hemb3
          (fun j i => hint_lo j _) (fun j i => hint_hi j _) 0
          (by simpa [hrot0] using hHQ₃) (by simpa [hrot0] using hlex0_3)
          (fun v => cq_int (fun j => emb3_int j (v j)))
          (fun v => by
            simp only [hrot0]
            have hi := horig_info (fun j => emb3_int j (v j))
            have h1 := hcq_r (fun j => emb3_int j (v j))
            dsimp only [emb3] at ⊢
            have hsq_nn : 0 ≤ a2Edge (E₂ (eOrigLo 0 isGrow₀ (fun j => emb_int j (emb3_int j (v j))) (by change 1 ≤ (emb_int 0 (emb3_int 0 (v 0))).1; have := hint_lo 0 (emb3_int 0 (v 0)); omega)) true)
                (E₂ (eOrigHi 0 isGrow₀ (fun j => emb_int j (emb3_int j (v j))) (by change (emb_int 0 (emb3_int 0 (v 0))).1 + 1 < _; have := hint_hi 0 (emb3_int 0 (v 0)); omega)) true) ^ 2 := sq_nonneg _
            refine ⟨hi.1, by linarith only [hi.2.1, hsq_nn], hcq_crit (fun j => emb3_int j (v j)), by linarith only [h1, hi.2.2.1]⟩)
          (fun v hv => by simpa [hrot0] using hret_pass1 v hv)
          B3 hB3 s₀ hs₀_ok
          (fun v h1 h2 => by
            simp only [hrot0]
            have hsep4 : if isGrow₀ then (B3 0 ⟨m_box, by omega⟩).1 + 4 ≤ (v 0).1
                else (v 0).1 + 4 ≤ (B3 0 ⟨1, by omega⟩).1 := by
              cases hG : isGrow₀ <;> simp only [s₀, hG, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;>
                try (simp only [B3, emb_P2] at h1 h2 ⊢; omega)
            have h23 := M2Box_le_21_of_k2_sep hHQ₂ (by norm_num) hlex2_raw emb3 hemb3
              (fun j i => hint_lo j _) (fun j i => hint_hi j _) B3 hB3 v hsep4
            have hpos := (horig_info (fun j => emb3_int j (v j))).1
            linarith only [h23, hpos])
          (by
            simp only [hrot0]
            obtain ⟨xs, hlo, hhi, hcap⟩ := hquad_unrot_box_cap hHQ₂ (by norm_num) hlex2_raw emb3 hemb3
              (fun j i => hint_lo j _) (fun j i => hint_hi j _) B3 hB3
            have hpos := (horig_info (fun j => emb3_int j (xs j))).1
            exact ⟨xs, hmono₂ _ _ hlo, hmono₂ _ _ hhi, by dsimp only [emb3] at hcap ⊢; linarith only [hcap, hpos]⟩)
          c_ρ hc_ρ (fun j x y hxy hlt => by
            simp only [hrot0]
            have hp := hK_r j (fun i => ⟨(x i).1, lt_of_lt_of_le (x i).2 (le_max_right _ _)⟩)
              (fun i => ⟨(y i).1, lt_of_lt_of_le (y i).2 (le_max_right _ _)⟩)
              (fun i hi => by ext; simp [hxy i hi]) (Fin.lt_def.mpr hlt)
            have h10 : ofReal T (10 ^ 10 : ℝ) = (10 ^ 10 : T.carrier) := by rw [map_pow, map_ofNat]
            rw [h10] at hp
            have hrx := (horig_info (fun i => emb3_int i (x i))).2.2.1
            have hry := (horig_info (fun i => emb3_int i (y i))).2.2.1
            exact ⟨fun h => by have := hp.1 h; linarith only [this, hrx],
                   fun h => by have := hp.2.1 h; linarith only [this, hry],
                   fun h => by have := hp.2.2 h; exact ⟨by linarith only [this.1, hry], by linarith only [this.2, hrx]⟩⟩)
      have hc_close := hpin_to_cStar V ψ_star hVm hψ_ne (fun a ha => (hpin a ha).2)
      have hc_le_2ψ : |cStar| ≤ 2 * |ψ_star| := by
        have htri := abs_sub_abs_le_abs_sub cStar ψ_star
        linarith only [htri, hc_close, abs_nonneg ψ_star]
      refine ⟨(hψ_inf.mul_finite (isFinite_ofReal T 2)).of_abs_le (by rw [abs_mul, map_ofNat, abs_of_pos (by norm_num : (0 : T.carrier) < 2)]; linarith only [hc_le_2ψ, abs_nonneg ψ_star]), ?_⟩
      simp only [hrot0] at hψ_loc
      set B3_int : Fin 3 → Fin m_box → Fin L_3 := fun j i => B3 j ⟨i.1 + 1, by omega⟩
      have hB3_int : ∀ j, StrictMono (B3_int j) := fun j a b h => hB3 j (by simp only [Fin.lt_def] at h ⊢; omega)
      have hmono₃ : ∀ u v, u ≤ v → (E₃ u true).toSet ⊆ (E₃ v true).toSet := fun u v huv => (hHQ₃.order_emb u v true true).mp ⟨huv, Or.inr rfl⟩
      have hM2_pos := (hHQ₃.box_cond B3 hB3).1
      have ha4_nn := a4Box_nonneg hm1 hmono₃ B3_int hB3_int
      rw [isLittleO_pos_iff (mul_nonneg ha4_nn (sq_nonneg cStar)) hM2_pos]
      intro C hC
      have h1 := (isLittleO_pos_iff (mul_nonneg ha4_nn (sq_nonneg ψ_star)) hM2_pos).mp hψ_loc (4 * C) (by positivity)
      rw [map_mul, map_ofNat] at h1
      have hsq : cStar ^ 2 ≤ 4 * ψ_star ^ 2 := by have := pow_le_pow_left₀ (abs_nonneg cStar) hc_le_2ψ 2; rw [mul_pow, sq_abs, sq_abs] at this; linarith only [this]
      have hC_nn : 0 ≤ ofReal T C := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hC.le
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq ha4_nn) hC_nn
      linarith only [hmul, h1]
    -- Extract `IsInfinitesimal cStar` from the first box `[0, m_box + 1]^3 ⊆ S_{Pass2}`
    have hc_inf : IsInfinitesimal cStar := (hP1_box (fun _ t => ⟨t.1, by omega⟩) (fun _ _ _ h => h)).1
    -- Step 3.4: Uniform `|cStar| ≤ 10⁻⁶ * ρ_Δ(e_orig(u))` on ALL `u ∈ S_{Pass2}`!
    have hc_unif : ∀ u : Fin 3 → Fin L_P2,
        let u2 := fun j => emb3 j (emb_P2 j (u j))
        let A := E₂ (eOrigLo 0 isGrow₀ u2 (by change 1 ≤ (u2 0).1; dsimp only [u2, emb3]; have := hint_lo 0 (emb3_int 0 (emb_P2 0 (u 0))); omega)) true
        let B := E₂ (eOrigHi 0 isGrow₀ u2 (by change (u2 0).1 + 1 < _; dsimp only [u2, emb3]; have := hint_hi 0 (emb3_int 0 (emb_P2 0 (u 0))); omega)) true
        |cStar| ≤ (1 / 10 ^ 6 : T.carrier) * sqrtU T (a2Edge A B / supportMaxDiff A B) := by
      let r3 : (Fin 3 → Fin L_3) → T.carrier := fun w =>
        let uw := fun j => emb3 j (w j)
        sqrtU T (a2Edge (E₂ (eOrigLo 0 isGrow₀ uw (by change 1 ≤ (uw 0).1; dsimp only [uw, emb3]; have := hint_lo 0 (emb3_int 0 (w 0)); omega)) true)
                        (E₂ (eOrigHi 0 isGrow₀ uw (by change (uw 0).1 + 1 < _; dsimp only [uw, emb3]; have := hint_hi 0 (emb3_int 0 (w 0)); omega)) true) /
          supportMaxDiff (E₂ (eOrigLo 0 isGrow₀ uw (by change 1 ≤ (uw 0).1; dsimp only [uw, emb3]; have := hint_lo 0 (emb3_int 0 (w 0)); omega)) true)
                         (E₂ (eOrigHi 0 isGrow₀ uw (by change (uw 0).1 + 1 < _; dsimp only [uw, emb3]; have := hint_hi 0 (emb3_int 0 (w 0)); omega)) true))
      have hr3_pos : ∀ w, 0 < r3 w := fun w => (horig_info (fun j => emb3_int j (w j))).2.2.1
      have hK3 : ∀ (j : Fin 3) (x y : Fin 3 → Fin L_3), (∀ i, i ≠ j → x i = y i) → x j < y j →
          (c_ρ j = 1 → (10 ^ 10 : T.carrier) * r3 x < r3 y) ∧
          (c_ρ j = -1 → (10 ^ 10 : T.carrier) * r3 y < r3 x) ∧
          (c_ρ j = 0 → r3 x ≤ (10 ^ 10 : T.carrier) * r3 y ∧ r3 y ≤ (10 ^ 10 : T.carrier) * r3 x) := fun j x y hxy hlt => by
        have hp := hK_r j (fun i => ⟨(x i).1, lt_of_lt_of_le (x i).2 (le_max_right _ _)⟩)
          (fun i => ⟨(y i).1, lt_of_lt_of_le (y i).2 (le_max_right _ _)⟩)
          (fun i hi => by ext; simp [hxy i hi]) (Fin.lt_def.mpr hlt)
        have h10 : ofReal T (10 ^ 10 : ℝ) = (10 ^ 10 : T.carrier) := by rw [map_pow, map_ofNat]
        rwa [h10] at hp
      by_cases hall0 : ∀ j : Fin 3, c_ρ j = 0
      · -- All `c_ρ j = 0`: from `hP1_box` on `B_0 = [0, m_box + 1]³` + `hquad_unrot_box_cap` + `ratio_ramsey_all_zero_le`!
        let B0 : Fin 3 → Fin (m_box + 2) → Fin L_P2 := fun _ t => ⟨t.1, by omega⟩
        have hB0 : ∀ j, StrictMono (B0 j) := fun _ _ _ h => h
        let B3 : Fin 3 → Fin (m_box + 2) → Fin L_3 := fun j t => emb_P2 j (B0 j t)
        have hB3 : ∀ j, StrictMono (B3 j) := fun j a b h => hemb_P2 j (hB0 j h)
        have hc_loc := (hP1_box B0 hB0).2
        obtain ⟨xs, hxs_lo, hxs_hi, hM2s⟩ := hquad_unrot_box_cap hHQ₂ (by norm_num) hlex2_raw emb3 hemb3
          (fun j i => hint_lo j _) (fun j i => hint_hi j _) B3 hB3
        set B3_int : Fin 3 → Fin m_box → Fin L_3 := fun j i => B3 j ⟨i.1 + 1, by omega⟩
        have hB3_int : ∀ j, StrictMono (B3_int j) := fun j a b h => hB3 j (by simp only [Fin.lt_def] at h ⊢; omega)
        have hmono₃ : ∀ u v, u ≤ v → (E₃ u true).toSet ⊆ (E₃ v true).toSet := fun u v huv => (hHQ₃.order_emb u v true true).mp ⟨huv, Or.inr rfl⟩
        obtain ⟨hM2_pos, hdom_s, _⟩ := hHQ₃.box_cond B3 hB3
        set us := fun j => emb3 j (xs j)
        set As := E₂ (eOrigLo 0 isGrow₀ us (by change 1 ≤ (us 0).1; dsimp only [us, emb3]; have := hint_lo 0 (emb3_int 0 (xs 0)); omega)) true
        set Bs := E₂ (eOrigHi 0 isGrow₀ us (by change (us 0).1 + 1 < _; dsimp only [us, emb3]; have := hint_hi 0 (emb3_int 0 (xs 0)); omega)) true
        have ha2s_pos : 0 < a2Edge As Bs := (horig_info (fun j => emb3_int j (xs j))).1
        have hΔs_pos : 0 < supportMaxDiff As Bs := by
          have h2 := (nearDisk_deriv4_le_scale As Bs sB₂ hsB₂0 (by linarith) (hmono₂ _ _ (eOrigLo_le_eOrigHi 0 isGrow₀ us _ _)) (hHQ₂.sliceB_disk _) (hnd₂ _) (hnd₂ _) (piU T / 2)).1
          have heq : Bs.supportDeriv2 (piU T / 2) - As.supportDeriv2 (piU T / 2) = 2 * a2Edge As Bs := by unfold a2Edge npDiff2; simp; ring
          rw [heq, abs_of_pos (by linarith)] at h2; linarith
        set bot_i : Fin 3 → Fin m_box := fun _ => ⟨0, by omega⟩
        set top_i : Fin 3 → Fin m_box := fun _ => ⟨m_box - 1, by omega⟩
        have hΔs_le : supportMaxDiff As Bs ≤ 20 * (A0Box hm1 E₃ B3_int + M2Box hm1 E₃ B3_int / 4 + a4Box hm1 E₃ B3_int) := by
          have hmonoΔ : supportMaxDiff As Bs ≤ supportMaxDiff (E₃ (fun j => B3_int j (bot_i j)) true) (E₃ (fun j => B3_int j (top_i j)) true) := by
            obtain ⟨θ, hθ⟩ := exists_eq_supportMaxDiff As Bs; rw [← hθ]
            have h1 := (subset_iff_supportTheta_le T _ _).mp (hmono₂ _ _ hxs_lo) θ
            have h2 := (subset_iff_supportTheta_le T _ _).mp (hmono₂ _ _ hxs_hi) θ
            exact le_trans (by linarith) (le_supportMaxDiff _ _ θ)
          exact le_trans hmonoΔ (box_edge_basic_bounds hm1 hB3_int hmono₃
            (fun z => hHQ₂.sliceB_disk (fun j => emb3 j (z j))) hsB₂0 hsB₂_inf (fun z => hnd₂ (fun j => emb3 j (z j)))
            hM2_pos hdom_s (z₁ := bot_i) (z₂ := top_i) (fun j => by simp [bot_i, top_i, Fin.le_def])).2.2.2.1
        have hc_lt_s : |cStar| ≤ (1 / 10 ^ 37 : T.carrier) * r3 xs := by
          by_cases hc0 : cStar = 0
          · rw [hc0, abs_zero]; exact mul_nonneg (by positivity) (hr3_pos xs).le
          · have hc2_pos : 0 < cStar ^ 2 := sq_pos_of_ne_zero hc0
            have hA0_lt : A0Box hm1 E₃ B3_int < M2Box hm1 E₃ B3_int := by
              have h := hquad3_isLittleO_lt_mul_of_pos hdom_s (add_nonneg (A0Box_nonneg hm1 hmono₃ B3_int hB3_int) (sqrtU_nonneg _ _)) hM2_pos zero_lt_one
              rw [map_one, one_mul] at h; linarith [sqrtU_nonneg T (a4Box hm1 E₃ B3_int * A0Box hm1 E₃ B3_int)]
            have h3 : a4Box hm1 E₃ B3_int * cStar ^ 2 < (1 / 10 ^ 78 : T.carrier) * M2Box hm1 E₃ B3_int := by
              have h := hquad3_isLittleO_lt_mul_of_pos hc_loc (mul_nonneg (a4Box_nonneg hm1 hmono₃ B3_int hB3_int) (sq_nonneg cStar))
                hM2_pos (by norm_num : (0 : ℝ) < 1 / 10 ^ 78)
              rwa [map_div₀, map_one, map_pow, map_ofNat] at h
            have hc2_tiny : cStar ^ 2 < (1 / 10 ^ 80 : T.carrier) := by
              have h := (isInfinitesimal_iff_lt.mp hc_inf) (1 / 10 ^ 40) (by norm_num)
              rw [map_div₀, map_one, map_pow, map_ofNat] at h
              have hsq := pow_lt_pow_left₀ h (abs_nonneg cStar) (by norm_num : 2 ≠ 0); rw [sq_abs] at hsq
              have hp : ((1 / 10 ^ 40 : T.carrier)) ^ 2 = 1 / 10 ^ 80 := by norm_num
              linarith only [hsq, hp]
            have hΔc2 : supportMaxDiff As Bs * cStar ^ 2 < (1 / 10 ^ 76 : T.carrier) * M2Box hm1 E₃ B3_int := by
              have hm1' := mul_le_mul_of_nonneg_right hΔs_le hc2_pos.le
              have hA : 20 * (A0Box hm1 E₃ B3_int + M2Box hm1 E₃ B3_int / 4) ≤ 25 * M2Box hm1 E₃ B3_int := by linarith only [hA0_lt, hM2_pos]
              have h2 : 20 * (A0Box hm1 E₃ B3_int + M2Box hm1 E₃ B3_int / 4) * cStar ^ 2 < (1 / 10 ^ 77 : T.carrier) * M2Box hm1 E₃ B3_int := by
                nlinarith only [hA, hc2_tiny, hM2_pos, hc2_pos]
              linarith only [hm1', h2, h3, hM2_pos,
                show 20 * (A0Box hm1 E₃ B3_int + M2Box hm1 E₃ B3_int / 4 + a4Box hm1 E₃ B3_int) * cStar ^ 2 =
                  20 * (A0Box hm1 E₃ B3_int + M2Box hm1 E₃ B3_int / 4) * cStar ^ 2 + 20 * (a4Box hm1 E₃ B3_int * cStar ^ 2) by ring]
            have hc2_le : cStar ^ 2 ≤ (1 / 10 ^ 74 : T.carrier) * (a2Edge As Bs / supportMaxDiff As Bs) := by
              rw [← mul_div_assoc, le_div_iff₀ hΔs_pos]; nlinarith only [hΔc2, hM2s, ha2s_pos]
            have hsq := sqrtU_sq T (div_nonneg ha2s_pos.le hΔs_pos.le)
            have hcsq : |cStar| ^ 2 = cStar ^ 2 := sq_abs cStar
            have hr : ((1 / 10 ^ 37 : T.carrier) * r3 xs) ^ 2 = (1 / 10 ^ 74 : T.carrier) * (a2Edge As Bs / supportMaxDiff As Bs) := by
              rw [mul_pow]; dsimp only [r3]; rw [hsq]; norm_num
            nlinarith only [hc2_le, hcsq, hr, abs_nonneg cStar, (hr3_pos xs).le]
        intro u
        have hρ_le := ratio_ramsey_all_zero_le (K₀ := 10 ^ 10) (by norm_num) hr3_pos
          (fun j x y hxy hlt => by
            have h := (hK3 j x y hxy hlt).2.2 (hall0 j)
            have h10 : ofReal T (10 ^ 10 : ℝ) = (10 ^ 10 : T.carrier) := by rw [map_pow, map_ofNat]
            rwa [h10]) (fun j => emb_P2 j (u j)) xs
        have h10_30 : (ofReal T (10 ^ 10 : ℝ)) ^ 3 = (10 ^ 30 : T.carrier) := by rw [map_pow, map_ofNat]; norm_num
        rw [h10_30] at hρ_le
        have hpos := hr3_pos (fun j => emb_P2 j (u j))
        change |cStar| ≤ (1 / 10 ^ 6 : T.carrier) * r3 (fun j => emb_P2 j (u j))
        nlinarith only [hc_lt_s, hρ_le, hpos]
      · -- Some `c_ρ k_act ≠ 0`: apply Pass 1 `(eq:pin4)` ONCE at `B_corner` of Appendix B!
        push Not at hall0
        rcases hall0 with ⟨k_act, hk_act⟩
        -- Exact 0-indexed coordinates of `B_corner` & `s₀_c` from Appendix B (lines 1700–1703)
        let b_start : Fin 3 → ℕ := fun j =>
          if j = 0 then
            if isGrow₀ then (if c_ρ 0 = -1 then L_3 - 2 * m_box - 17 else m_box + 3)
            else (if c_ρ 0 = -1 then L_3 - 2 * m_box - 6 else m_box + 16)
          else if c_ρ j = -1 then L_3 - 2 * m_box - 4 else m_box + 3
        let s₀_c : ℕ :=
          if isGrow₀ then (if c_ρ 0 = -1 then L_3 - m_box - 14 else 2 * m_box + 6)
          else (if c_ρ 0 = -1 then L_3 - 2 * m_box - 19 else m_box + 3)
        let B_c : Fin 3 → Fin (m_box + 2) → Fin L_3 := fun j t =>
          ⟨b_start j - 1 + t.1, by
            fin_cases j <;> simp only [b_start, L_3] <;> cases isGrow₀ <;> split_ifs <;> omega⟩
        have hBc : ∀ j, StrictMono (B_c j) := fun j a b h => by simp only [B_c, Fin.lt_def]; exact Nat.add_lt_add_left h _
        have hs₀_c_ok : if isGrow₀ then (B_c 0 ⟨m_box, by omega⟩).1 + 4 ≤ s₀_c ∧ s₀_c + 5 < L_3
            else s₀_c + 8 ≤ (B_c 0 ⟨1, by omega⟩).1 := by
          cases hG : isGrow₀ <;> simp only [B_c, b_start, s₀_c, L_3, hG, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> omega
        obtain ⟨Vc, ψc, hVcm, hVc0, hVc_tr, hψc_ne, _, _, hpinc⟩ :=
          hquad_retained_edge_pinning hHQ₂ (by norm_num : (10 ^ 8 - 1 : ℝ) ≤ 10 ^ 8 + 10 - 1 - 1) emb3 hemb3
            (fun j i => hint_lo j _) (fun j i => hint_hi j _) 0
            (by simpa [hrot0] using hHQ₃) (by simpa [hrot0] using hlex0_3)
            (fun v => cq_int (fun j => emb3_int j (v j)))
            (fun v => by
              simp only [hrot0]; have hi := horig_info (fun j => emb3_int j (v j))
              have h1 := hcq_r (fun j => emb3_int j (v j))
              dsimp only [emb3] at ⊢
              have hsq_nn : 0 ≤ a2Edge (E₂ (eOrigLo 0 isGrow₀ (fun j => emb_int j (emb3_int j (v j))) (by change 1 ≤ (emb_int 0 (emb3_int 0 (v 0))).1; have := hint_lo 0 (emb3_int 0 (v 0)); omega)) true)
                  (E₂ (eOrigHi 0 isGrow₀ (fun j => emb_int j (emb3_int j (v j))) (by change (emb_int 0 (emb3_int 0 (v 0))).1 + 1 < _; have := hint_hi 0 (emb3_int 0 (v 0)); omega)) true) ^ 2 := sq_nonneg _
              exact ⟨hi.1, by linarith only [hi.2.1, hsq_nn], hcq_crit (fun j => emb3_int j (v j)), by linarith only [h1, hi.2.2.1]⟩)
            (fun v hv => by simpa [hrot0] using hret_pass1 v hv)
            B_c hBc s₀_c hs₀_c_ok
            (fun v h1 h2 => by
              simp only [hrot0]
              have hsep4 : if isGrow₀ then (B_c 0 ⟨m_box, by omega⟩).1 + 4 ≤ (v 0).1
                  else (v 0).1 + 4 ≤ (B_c 0 ⟨1, by omega⟩).1 := by
                cases hG : isGrow₀ <;> simp only [B_c, b_start, s₀_c, L_3, hG, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;> split_ifs at h1 h2 ⊢ <;> omega
              have h23 := M2Box_le_21_of_k2_sep hHQ₂ (by norm_num) hlex2_raw emb3 hemb3
                (fun j i => hint_lo j _) (fun j i => hint_hi j _) B_c hBc v hsep4
              linarith only [h23, (horig_info (fun j => emb3_int j (v j))).1])
            (by
              simp only [hrot0]
              obtain ⟨xs, hlo, hhi, hcap⟩ := hquad_unrot_box_cap hHQ₂ (by norm_num) hlex2_raw emb3 hemb3
                (fun j i => hint_lo j _) (fun j i => hint_hi j _) B_c hBc
              have hpos := (horig_info (fun j => emb3_int j (xs j))).1
              exact ⟨xs, hmono₂ _ _ hlo, hmono₂ _ _ hhi, by dsimp only [emb3] at hcap ⊢; linarith only [hcap, hpos]⟩)
            c_ρ hc_ρ (fun j x y hxy hlt => by
              simp only [hrot0]
              have hp := hK3 j x y hxy hlt
              exact ⟨fun h => by linarith only [hp.1 h, hr3_pos x], fun h => by linarith only [hp.2.1 h, hr3_pos y],
                fun h => by have := hp.2.2 h; exact ⟨by linarith only [this.1, hr3_pos y], by linarith only [this.2, hr3_pos x]⟩⟩)
        have hc_close := hpin_to_cStar Vc ψc hVcm hψc_ne (fun a ha => (hpinc a ha).2)
        have hvc_lt := (hpinc ![2, 2, 2] (Or.inl rfl)).1
        simp only [hrot0] at hvc_lt
        set vc : Fin 3 → Fin L_3 := fun j => Vc j 2
        have hc_le_vc : |cStar| ≤ (2 / 10 ^ 6 : T.carrier) * r3 vc := by
          have htri := abs_sub_abs_le_abs_sub cStar ψc
          have h2 : |cStar| ≤ 2 * |ψc| := by linarith only [htri, hc_close, abs_nonneg ψc]
          have hvc_eq1 : eOrigLo 0 isGrow₀ (fun j => emb3 j (Vc j (![2, 2, 2] j)))
                (by change 1 ≤ (emb3 0 (Vc 0 2)).1; dsimp only [emb3]; have := hint_lo 0 (emb3_int 0 (Vc 0 2)); omega) =
              eOrigLo 0 isGrow₀ (fun j => emb3 j (vc j))
                (by change 1 ≤ (emb3 0 (vc 0)).1; dsimp only [vc, emb3]; have := hint_lo 0 (emb3_int 0 (Vc 0 2)); omega) := by
            ext j; cases isGrow₀ <;> fin_cases j <;> simp [eOrigLo, vc]
          have hvc_eq2 : eOrigHi 0 isGrow₀ (fun j => emb3 j (Vc j (![2, 2, 2] j)))
                (by change (emb3 0 (Vc 0 2)).1 + 1 < L_2; dsimp only [emb3]; have := hint_hi 0 (emb3_int 0 (Vc 0 2)); omega) =
              eOrigHi 0 isGrow₀ (fun j => emb3 j (vc j))
                (by change (emb3 0 (vc 0)).1 + 1 < L_2; dsimp only [vc, emb3]; have := hint_hi 0 (emb3_int 0 (Vc 0 2)); omega) := by
            ext j; cases isGrow₀ <;> fin_cases j <;> simp [eOrigHi, vc]
          rw [hvc_eq1, hvc_eq2] at hvc_lt
          change |ψc| < (1 / 10 ^ 6 : T.carrier) * r3 vc at hvc_lt
          linarith only [h2, hvc_lt]
        -- Walk 3 axes from `vc` to `u3 := emb_P2 u`: every `c_ρ j ≠ 0` advances `≥ 3` steps (factor `10^30`), every `c_ρ j = 0` loses `≤ 10^10`!
        intro u
        set u3 : Fin 3 → Fin L_3 := fun j => emb_P2 j (u j)
        have haxis_step : ∀ (j : Fin 3) (x y : Fin 3 → Fin L_3), (∀ i, i ≠ j → x i = y i) →
            (c_ρ j = 1 → (x j).1 + 3 ≤ (y j).1 → (10 ^ 30 : T.carrier) * r3 x ≤ r3 y) ∧
            (c_ρ j = -1 → (y j).1 + 3 ≤ (x j).1 → (10 ^ 30 : T.carrier) * r3 x ≤ r3 y) ∧
            (c_ρ j = 0 → r3 x ≤ (10 ^ 10 : T.carrier) * r3 y) := fun j x y hxy => by
          refine ⟨fun hc h3 => ?_, fun hc h3 => ?_, fun hc => ?_⟩
          · set z1 := Function.update x j ⟨(x j).1 + 1, by have := (y j).2; omega⟩
            set z2 := Function.update x j ⟨(x j).1 + 2, by have := (y j).2; omega⟩
            have h1 := (hK3 j x z1 (fun i hi => by simp [z1, hi]) (by simp only [z1, Function.update_self, Fin.lt_def]; omega)).1 hc
            have h2 := (hK3 j z1 z2 (fun i hi => by simp [z1, z2, hi]) (by simp only [z1, z2, Function.update_self, Fin.lt_def]; omega)).1 hc
            have h3' := (hK3 j z2 y (fun i hi => by simp [z2, hi, hxy i hi]) (by simp only [z2, Function.update_self, Fin.lt_def]; omega)).1 hc
            nlinarith only [h1, h2, h3', hr3_pos x, hr3_pos z1, hr3_pos z2]
          · set z1 := Function.update y j ⟨(y j).1 + 1, by have := (x j).2; omega⟩
            set z2 := Function.update y j ⟨(y j).1 + 2, by have := (x j).2; omega⟩
            have h1 := (hK3 j z2 x (fun i hi => by simp [z2, hi, hxy i hi]) (by simp only [z2, Function.update_self, Fin.lt_def]; omega)).2.1 hc
            have h2 := (hK3 j z1 z2 (fun i hi => by simp [z1, z2, hi]) (by simp only [z1, z2, Function.update_self, Fin.lt_def]; omega)).2.1 hc
            have h3' := (hK3 j y z1 (fun i hi => by simp [z1, hi]) (by simp only [z1, Function.update_self, Fin.lt_def]; omega)).2.1 hc
            nlinarith only [h1, h2, h3', hr3_pos x, hr3_pos z1, hr3_pos z2, hr3_pos y]
          · rcases lt_trichotomy (x j) (y j) with hlt | heq | hgt
            · exact (hK3 j x y hxy hlt).2.2 hc |>.1
            · have : x = y := funext fun i => if hi : i = j then hi ▸ heq else hxy i hi
              subst this; have := hr3_pos x; nlinarith only [this]
            · exact (hK3 j y x (fun i hi => (hxy i hi).symm) hgt).2.2 hc |>.2
        have hgap_coord : ∀ j : Fin 3,
            (c_ρ j = 1 → (vc j).1 + 3 ≤ (u3 j).1) ∧ (c_ρ j = -1 → (u3 j).1 + 3 ≤ (vc j).1) := fun j => by
          match j with
          | 0 =>
            have hu_lo : 2 * m_box + 30 ≤ (u3 0).1 := by simp [u3, emb_P2]
            have hu_hi : (u3 0).1 ≤ L_3 - 2 * m_box - 31 := by simp [u3, emb_P2, L_3]; omega
            have hv0 : (vc 0).1 = s₀_c + 2 := hVc0 2
            constructor <;> intro hc <;> cases hG : isGrow₀ <;>
              simp only [s₀_c, L_3, hG, Bool.false_eq_true, ↓reduceIte] at hv0 hu_lo hu_hi <;>
              split_ifs at hv0 <;> omega
          | 1 =>
            have hu_lo : 2 * m_box + 30 ≤ (u3 1).1 := by simp [u3, emb_P2]
            have hu_hi : (u3 1).1 ≤ L_3 - 2 * m_box - 31 := by simp [u3, emb_P2, L_3]; omega
            have hv1 := hVc_tr 1 2 (by decide)
            change (B_c 1 ⟨1, _⟩).1 ≤ (vc 1).1 ∧ (vc 1).1 ≤ (B_c 1 ⟨m_box, _⟩).1 at hv1
            constructor <;> intro hc <;>
              simp only [B_c, b_start, L_3, (by decide : (1 : Fin 3) ≠ 0), ↓reduceIte] at hv1 hu_lo hu_hi <;>
              split_ifs at hv1 <;> omega
          | 2 =>
            have hu_lo : 2 * m_box + 30 ≤ (u3 2).1 := by simp [u3, emb_P2]
            have hu_hi : (u3 2).1 ≤ L_3 - 2 * m_box - 31 := by simp [u3, emb_P2, L_3]; omega
            have hv2 := hVc_tr 2 2 (by decide)
            change (B_c 2 ⟨1, _⟩).1 ≤ (vc 2).1 ∧ (vc 2).1 ≤ (B_c 2 ⟨m_box, _⟩).1 at hv2
            constructor <;> intro hc <;>
              simp only [B_c, b_start, L_3, (by decide : (2 : Fin 3) ≠ 0), ↓reduceIte] at hv2 hu_lo hu_hi <;>
              split_ifs at hv2 <;> omega
        set w1 : Fin 3 → Fin L_3 := Function.update vc 0 (u3 0)
        set w2 : Fin 3 → Fin L_3 := Function.update w1 1 (u3 1)
        have hw3 : Function.update w2 2 (u3 2) = u3 := by ext i; fin_cases i <;> simp [w1, w2]
        have hmul_j : ∀ (j : Fin 3) (x y : Fin 3 → Fin L_3), (∀ i, i ≠ j → x i = y i) →
            x j = vc j → y j = u3 j →
            (if c_ρ j = 0 then (1 / 10 ^ 10 : T.carrier) else (10 ^ 30 : T.carrier)) * r3 x ≤ r3 y := fun j x y hxy hx hy => by
          rcases hc_ρ j with hneg | h0 | hpos
          · have hne : c_ρ j ≠ 0 := by omega
            simp only [hne, ↓reduceIte]
            exact (haxis_step j x y hxy).2.1 hneg (by rw [hx, hy]; exact (hgap_coord j).2 hneg)
          · simp only [h0, ↓reduceIte]
            have h1 := (haxis_step j x y hxy).2.2 h0; linarith only [h1]
          · have hne : c_ρ j ≠ 0 := by omega
            simp only [hne, ↓reduceIte]
            exact (haxis_step j x y hxy).1 hpos (by rw [hx, hy]; exact (hgap_coord j).1 hpos)
        let fac (j : Fin 3) : T.carrier := if c_ρ j = 0 then (1 / 10 ^ 10 : T.carrier) else (10 ^ 30 : T.carrier)
        have hfac_pos : ∀ j, 0 < fac j := fun j => by dsimp only [fac]; split_ifs <;> positivity
        have hm0 : fac 0 * r3 vc ≤ r3 w1 := hmul_j 0 vc w1 (fun i hi => by simp [w1, hi]) rfl (by simp [w1])
        have hm1 : fac 1 * r3 w1 ≤ r3 w2 := hmul_j 1 w1 w2 (fun i hi => by simp [w2, hi]) (by simp [w1]) (by simp [w2])
        have hm2 : fac 2 * r3 w2 ≤ r3 u3 := hmul_j 2 w2 u3 (fun i hi => by fin_cases i <;> simp [w1, w2] at hi ⊢) (by simp [w2, w1]) rfl
        have hprod_ge : (10 ^ 10 : T.carrier) ≤ fac 0 * fac 1 * fac 2 := by
          have h0 : (1 / 10 ^ 10 : T.carrier) ≤ fac 0 := by dsimp only [fac]; split_ifs <;> norm_num
          have h1 : (1 / 10 ^ 10 : T.carrier) ≤ fac 1 := by dsimp only [fac]; split_ifs <;> norm_num
          have h2 : (1 / 10 ^ 10 : T.carrier) ≤ fac 2 := by dsimp only [fac]; split_ifs <;> norm_num
          fin_cases k_act
          · have hne : c_ρ 0 ≠ 0 := hk_act
            have hf : fac 0 = 10 ^ 30 := by dsimp only [fac]; simp [hne]
            rw [hf]; nlinarith only [h1, h2]
          · have hne : c_ρ 1 ≠ 0 := hk_act
            have hf : fac 1 = 10 ^ 30 := by dsimp only [fac]; simp [hne]
            rw [hf]; nlinarith only [h0, h2]
          · have hne : c_ρ 2 ≠ 0 := hk_act
            have hf : fac 2 = 10 ^ 30 := by dsimp only [fac]; simp [hne]
            rw [hf]; nlinarith only [h0, h1]
        have hcomb : fac 0 * fac 1 * fac 2 * r3 vc ≤ r3 u3 := by
          have h12 : fac 1 * (fac 0 * r3 vc) ≤ r3 w2 := le_trans (mul_le_mul_of_nonneg_left hm0 (hfac_pos 1).le) hm1
          have h123 : fac 2 * (fac 1 * (fac 0 * r3 vc)) ≤ r3 u3 := le_trans (mul_le_mul_of_nonneg_left h12 (hfac_pos 2).le) hm2
          linarith only [h123, show fac 2 * (fac 1 * (fac 0 * r3 vc)) = fac 0 * fac 1 * fac 2 * r3 vc by ring]
        have h10_vc : (10 ^ 10 : T.carrier) * r3 vc ≤ r3 u3 :=
          le_trans (mul_le_mul_of_nonneg_right hprod_ge (hr3_pos vc).le) hcomb
        change |cStar| ≤ (1 / 10 ^ 6 : T.carrier) * r3 u3
        linarith only [hc_le_vc, h10_vc, hr3_pos vc]
    -- **Step 3.5: Pure Rotation `R_{cStar}` on `S_{Pass2}` & Pass 2 Closure!**
    exact hquad_step3_pass2 hm_box rfl hLP2i_ge rfl hLP2_lex hHQ₂ (by norm_num) hlex2_raw
      emb3 hemb3 (fun j i => hint_lo j (emb3_int j i)) (fun j i => hint_hi j (emb3_int j i))
      emb_P2 hemb_P2
      (fun v => cq_int (fun j => emb3_int j (v j)))
      (fun v => by
        have hi := horig_info (fun j => emb3_int j (v j))
        exact ⟨hi.1, hi.2.1, hi.2.2.1, hcq_crit (fun j => emb3_int j (v j)), hcq_r (fun j => emb3_int j (v j))⟩)
      cStar hc_inf (fun B hB => (hP1_box B hB).2) hc_unif hhs15_3 c_ρ hc_ρ
      (fun j x y hxy hlt => by
        have hp := hK_r j (fun i => ⟨(x i).1, lt_of_lt_of_le (x i).2 (le_max_right _ _)⟩)
          (fun i => ⟨(y i).1, lt_of_lt_of_le (y i).2 (le_max_right _ _)⟩)
          (fun i hi => by ext; simp [hxy i hi]) (Fin.lt_def.mpr hlt)
        have h10 : ofReal T (10 ^ 10 : ℝ) = (10 ^ 10 : T.carrier) := by rw [map_pow, map_ofNat]
        rwa [h10] at hp)

end EllipseOrders
