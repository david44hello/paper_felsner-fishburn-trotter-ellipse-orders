module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.HQuadClosure

@[expose] public section

noncomputable section

/-!
# Step 2 of `thm:hquad` — Ratio Ramsey Over `UltraTree` & All 6 Placements of Appendix B

Formalizes:
1. `ratio_ramsey_ultra`: Universal `2^3`-box multiplicative ratio Ramsey (Lemma 2.5) over any
   `T : UltraTree` and any `K₀ > 1`, returning a constant sign triple `c_ρ : Fin 3 → Int`;
2. `hquad_dip_immunity_orig_edges` & `build_dip_immunity_from_Vpos`: dip-immunity of `P_wide`
   directly from original `S₂`-unit edges `e_orig(v)` on a `3 × 3 × 3` block `V_pos ⊂ S₃`;
3. `a0_const_slice_sep_le`, `a0_unit_sep_le`, `M2Box_le_of_k2_sep`: clean slice-separation
   bounds from `IsLexFactor` (`C₁ ≥ 10^8 - 1`);
4. `hquad_step2_refute`: complete refutation of all 6 explicit box placements of Appendix B
   (`Cases 1a, 1b, 2a, 2b, 3a, 3b`).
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

/-! ### Part 1: Universal `2^3`-Box Multiplicative Ratio Ramsey Over `UltraTree` -/

/-- Lemma 2.5 (`lem:ratio_ramsey`) over any `T : UltraTree` and any `K₀ > 1`:
extracts a subgrid `ι : Fin 3 → Fin M → Fin N` with constant ratio sign `c_ρ : Fin 3 → Int`
along all axis-aligned pairs `(x, y)` (`x j < y j`, agreeing off `j`). -/
theorem ratio_ramsey_ultra (K₀ : ℝ) (hK₀ : 1 < K₀) (M : ℕ) :
    ∃ N : ℕ, M ≤ N ∧ ∀ (T : UltraTree) (ρ : (Fin 3 → Fin N) → T.carrier),
      (∀ x, 0 < ρ x) →
      ∃ (ι : Fin 3 → Fin M → Fin N) (c_ρ : Fin 3 → Int),
        (∀ i, StrictMono (ι i)) ∧
        (∀ j, c_ρ j = -1 ∨ c_ρ j = 0 ∨ c_ρ j = 1) ∧
        (∀ (j : Fin 3) (x y : Fin 3 → Fin M),
          (∀ i, i ≠ j → x i = y i) → x j < y j →
          let rx := ρ (fun i => ι i (x i))
          let ry := ρ (fun i => ι i (y i))
          (c_ρ j = 1 → ofReal T K₀ * rx < ry) ∧
          (c_ρ j = -1 → ofReal T K₀ * ry < rx) ∧
          (c_ρ j = 0 → rx ≤ ofReal T K₀ * ry ∧ ry ≤ ofReal T K₀ * rx)) := by
  classical
  let e : (Fin 3 → Fin 3) ≃ Fin (Fintype.card (Fin 3 → Fin 3)) := Fintype.equivFin _
  have hCpos : 0 < Fintype.card (Fin 3 → Fin 3) := Fintype.card_pos
  obtain ⟨N0, hN0⟩ := EllipseOrders.Proofs.product_ramsey_box_proved
    3 (M + 1) (Fintype.card (Fin 3 → Fin 3)) hCpos
  refine ⟨max M N0, le_max_left _ _, fun T ρ hρ => ?_⟩
  have hN0_le : N0 ≤ max M N0 := le_max_right _ _
  let lift : (Fin 3 → Fin N0) → (Fin 3 → Fin (max M N0)) := fun x i => ⟨(x i).1, lt_of_lt_of_le (x i).2 hN0_le⟩
  let bandOf (rx ry : T.carrier) : Fin 3 :=
    if ofReal T K₀ * rx < ry then 2
    else if ofReal T K₀ * ry < rx then 0
    else 1
  let fin3ToInt (b : Fin 3) : Int :=
    if b = 0 then -1 else if b = 1 then 0 else 1
  let col : (Fin 3 → Fin N0 × Fin N0) → Fin (Fintype.card (Fin 3 → Fin 3)) := fun q =>
    e (fun j => bandOf (ρ (lift (fun i => (q i).1))) (ρ (lift (Function.update (fun i => (q i).1) j (q j).2))))
  obtain ⟨ι', cFin, hι', hcol⟩ := hN0 col
  let ι : Fin 3 → Fin M → Fin (max M N0) := fun i t => ⟨(ι' i t.castSucc).1, lt_of_lt_of_le (ι' i t.castSucc).2 hN0_le⟩
  let c_ρ : Fin 3 → Int := fun j => fin3ToInt (e.symm cFin j)
  have hι : ∀ i, StrictMono (ι i) := fun i a b hab => by
    change (ι' i a.castSucc).1 < (ι' i b.castSucc).1
    exact hι' i (Fin.castSucc_lt_castSucc_iff.mpr hab)
  refine ⟨ι, c_ρ, hι, fun j => by dsimp only [c_ρ, fin3ToInt]; split_ifs <;> omega, ?_⟩
  intro j x y hxy hlt
  let a : Fin 3 → Fin (M + 1) := fun i => (x i).castSucc
  let b : Fin 3 → Fin (M + 1) := fun i => if i = j then (y j).castSucc else Fin.last M
  have hab : ∀ i, a i < b i := fun i => by
    by_cases hij : i = j
    · subst hij; simpa [a, b] using Fin.castSucc_lt_castSucc_iff.mpr hlt
    · simp [a, b, hij, Fin.castSucc_lt_last]
  have hq := hcol a b hab
  have hband : bandOf (ρ (fun i => ι i (x i))) (ρ (fun i => ι i (y i))) = e.symm cFin j := by
    have h1 : e (fun k => bandOf (ρ (lift (fun i => ι' i (a i))))
        (ρ (lift (Function.update (fun i => ι' i (a i)) k (ι' k (b k)))))) = cFin := hq
    have h2 := congrFun (congrArg (fun z => e.symm z) h1) j
    rw [Equiv.symm_apply_apply] at h2
    have hax : lift (fun i => ι' i (a i)) = fun i => ι i (x i) := rfl
    have hby : lift (Function.update (fun i => ι' i (a i)) j (ι' j (b j))) = fun i => ι i (y i) := by
      ext i; by_cases hij : i = j
      · subst hij; simp [lift, ι, b]
      · simp [lift, ι, a, hij, hxy i hij]
    rwa [hax, hby] at h2
  dsimp only [c_ρ, fin3ToInt]
  have hband' : bandOf (ρ (fun i => ι i (x i))) (ρ (fun i => ι i (y i))) = e.symm cFin j := hband
  dsimp only [bandOf] at hband'
  split_ifs at hband' with h1 h2
  · rw [← hband']; refine ⟨fun _ => h1, fun h => by norm_num at h, fun h => by norm_num at h⟩
  · rw [← hband']; refine ⟨fun h => by norm_num at h, fun _ => h2, fun h => by norm_num at h⟩
  · rw [← hband']; refine ⟨fun h => by norm_num at h, fun h => by norm_num at h, fun _ => ⟨le_of_not_gt h2, le_of_not_gt h1⟩⟩

/-- When `∀ j, c_ρ j = 0`, any two points `x, y : Fin 3 → Fin M` satisfy `r y ≤ (ofReal T K₀)^3 * r x`. -/
lemma ratio_ramsey_all_zero_le {T : UltraTree} {M : ℕ} {K₀ : ℝ} (hK₀ : 1 < K₀)
    {r : (Fin 3 → Fin M) → T.carrier} (hr_pos : ∀ z, 0 < r z)
    (h0 : ∀ (j : Fin 3) (x y : Fin 3 → Fin M), (∀ i, i ≠ j → x i = y i) → x j < y j →
      r x ≤ ofReal T K₀ * r y ∧ r y ≤ ofReal T K₀ * r x)
    (x y : Fin 3 → Fin M) :
    r y ≤ (ofReal T K₀) ^ 3 * r x := by
  have hK_ge1 : (1 : T.carrier) ≤ ofReal T K₀ := by
    have := (ofReal_le_iff T).mpr hK₀.le; rwa [map_one] at this
  have hK_nn : 0 ≤ ofReal T K₀ := le_trans zero_le_one hK_ge1
  have hstep : ∀ (j : Fin 3) (a b : Fin 3 → Fin M), (∀ i, i ≠ j → a i = b i) →
      r b ≤ ofReal T K₀ * r a := fun j a b hab => by
    rcases lt_trichotomy (a j) (b j) with hlt | heq | hgt
    · exact (h0 j a b hab hlt).2
    · have : a = b := funext fun i => if hi : i = j then hi ▸ heq else hab i hi
      subst this; nlinarith only [hK_ge1, hr_pos a]
    · exact (h0 j b a (fun i hi => (hab i hi).symm) hgt).1
  set z1 : Fin 3 → Fin M := Function.update x 0 (y 0)
  set z2 : Fin 3 → Fin M := Function.update z1 1 (y 1)
  have hz3 : Function.update z2 2 (y 2) = y := by
    ext i; fin_cases i <;> simp [z1, z2]
  have h1 : r z1 ≤ ofReal T K₀ * r x := hstep 0 x z1 (fun i hi => by simp [z1, hi])
  have h2 : r z2 ≤ ofReal T K₀ * r z1 := hstep 1 z1 z2 (fun i hi => by simp [z2, hi])
  have h3 : r y ≤ ofReal T K₀ * r z2 := by
    rw [← hz3]; exact hstep 2 z2 (Function.update z2 2 (y 2)) (fun i hi => by simp [hi])
  have h23 : r z2 ≤ ofReal T K₀ ^ 2 * r x := by
    calc r z2 ≤ ofReal T K₀ * r z1 := h2
      _ ≤ ofReal T K₀ * (ofReal T K₀ * r x) := mul_le_mul_of_nonneg_left h1 hK_nn
      _ = ofReal T K₀ ^ 2 * r x := by ring
  calc r y ≤ ofReal T K₀ * r z2 := h3
    _ ≤ ofReal T K₀ * (ofReal T K₀ ^ 2 * r x) := mul_le_mul_of_nonneg_left h23 hK_nn
    _ = ofReal T K₀ ^ 3 * r x := by ring

/-! ### Part 2: Slice-Separation & Original-Edge Helpers -/

/-- Exact `S₂`-slice separation step bound (`1 ≤ d`, `C₁ ≥ 1000`):
a unit `k`-step separated by `≥ d` slices from a dominant `k`-step is `≤ C₁⁻ᵈ` times it. -/
lemma isLexFactor_sep_step_pos {T : UltraTree} {M : ℕ}
    {g : (Fin 3 → Fin M) → T.carrier} {k : Fin 3} {C₁ : ℝ} {isGrow : Bool}
    (hC₁ : 1000 ≤ C₁)
    (hlex : IsLexFactor T M g k 1 C₁ isGrow)
    {x₁ x₂ : Fin 3 → Fin M} {t₁ t₂ d : ℕ} (hd_pos : 1 ≤ d)
    (ht₁ : t₁ + 1 < M) (ht₂ : t₂ + 1 < M)
    (hd : if isGrow then t₂ + d ≤ t₁ else t₁ + d ≤ t₂) :
    (ofReal T C₁) ^ d *
      (g (Function.update x₂ k ⟨t₂ + 1, ht₂⟩) - g (Function.update x₂ k ⟨t₂, by omega⟩)) ≤
    g (Function.update x₁ k ⟨t₁ + 1, ht₁⟩) - g (Function.update x₁ k ⟨t₁, by omega⟩) := by
  have hC1_ge : (1 : T.carrier) ≤ ofReal T C₁ := by
    have := (ofReal_le_iff T).mpr (show (1 : ℝ) ≤ C₁ by linarith); rwa [map_one] at this
  have hs2_pos : 0 < g (Function.update x₂ k ⟨t₂ + 1, ht₂⟩) - g (Function.update x₂ k ⟨t₂, by omega⟩) := by
    simpa [one_mul] using hlex.hstep_pos x₂ ⟨t₂, by omega⟩ ht₂
  cases hG : isGrow <;> simp only [hG, Bool.false_eq_true, ↓reduceIte] at hd
  · have hlt : t₁ < t₂ := by omega
    have hpow := hlex.step_pow_lt x₁ x₂ hlt ht₁ ht₂
    rw [hG] at hpow; simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hpow
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1_ge (by omega)) hs2_pos.le) hpow
  · have hlt : t₂ < t₁ := by omega
    have hpow := hlex.step_pow_lt x₂ x₁ hlt ht₂ ht₁
    rw [hG] at hpow; simp only [↓reduceIte, one_mul] at hpow
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1_ge (by omega)) hs2_pos.le) hpow

/-- On any constant `k`-slice `t` separated by `≥ 2` slices from a dominant `k`-step at `s`
(`C₁ ≥ 10^8 - 1`), any two points `u, v` on slice `t` satisfy `g v - g u ≤ 10⁻¹⁴ * step(s)`. -/
lemma isLexFactor_const_slice_sep_le {T : UltraTree} {M : ℕ}
    {g : (Fin 3 → Fin M) → T.carrier} {k : Fin 3} {C₁ : ℝ} {isGrow : Bool}
    (hC₁ : 10 ^ 8 - 1 ≤ C₁)
    (hlex : IsLexFactor T M g k 1 C₁ isGrow)
    {x_s u v : Fin 3 → Fin M} {s t : ℕ}
    (hs : s + 1 < M) (hu : (u k).1 = t) (hv : (v k).1 = t)
    (hsep : if isGrow then t + 2 ≤ s ∧ 1 ≤ t else s + 2 ≤ t ∧ t + 1 < M) :
    g v - g u ≤ (1 / 10 ^ 14 : T.carrier) *
      (g (Function.update x_s k ⟨s + 1, hs⟩) - g (Function.update x_s k ⟨s, by omega⟩)) := by
  have hC1_ge : (10 ^ 7 : T.carrier) ≤ ofReal T C₁ := by
    have h := (ofReal_le_iff T).mpr (show (10 ^ 7 : ℝ) ≤ C₁ by linarith)
    rwa [map_pow, map_ofNat] at h
  have hC1_sq : (10 ^ 14 : T.carrier) ≤ (ofReal T C₁) ^ 2 := by
    have h1 : ((10 ^ 7 : T.carrier)) ^ 2 ≤ (ofReal T C₁) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hC1_ge 2
    have h2 : ((10 ^ 7 : T.carrier)) ^ 2 = 10 ^ 14 := by norm_num
    linarith
  have huv_eq : u k = v k := by ext; omega
  cases hG : isGrow <;> simp only [hG, Bool.false_eq_true, ↓reduceIte] at hsep
  · -- Shrinking (`s + 2 ≤ t`, `t + 1 < M`): `g v - g u < step(u, t)` and `C₁^2 * step(u, t) ≤ step(x_s, s)`
    have hsw := (hlex.slice_diff_lt_step (x := v) (y := u) huv_eq.symm).1 (by omega)
    rw [one_mul, one_mul] at hsw
    have hu_upd : Function.update u k ⟨(u k).1, (u k).2⟩ = u := by
      ext j; by_cases hj : j = k <;> simp [hj]
    have hpow := isLexFactor_sep_step_pos (by linarith) hlex (x₁ := x_s) (x₂ := u)
      (t₁ := s) (t₂ := t) (d := 2) (by omega) hs hsep.2 (by rw [hG]; exact hsep.1)
    have ht_eq1 : Function.update u k ⟨t, by omega⟩ = u := by ext j; by_cases hj : j = k <;> simp [hj, hu]
    have ht_eq2 : Function.update u k ⟨t + 1, hsep.2⟩ = Function.update u k ⟨(u k).1 + 1, by omega⟩ := by
      ext j; by_cases hj : j = k <;> simp [hj, hu]
    rw [ht_eq1, ht_eq2] at hpow
    have hstep_pos : 0 < g (Function.update u k ⟨(u k).1 + 1, by omega⟩) - g u := by
      have := hlex.hstep_pos u ⟨(u k).1, (u k).2⟩ (by show (u k).1 + 1 < M; omega)
      simpa [hu_upd, one_mul] using this
    have h14 : (10 ^ 14 : T.carrier) * (g (Function.update u k ⟨(u k).1 + 1, by omega⟩) - g u) ≤
        g (Function.update x_s k ⟨s + 1, hs⟩) - g (Function.update x_s k ⟨s, by omega⟩) :=
      le_trans (mul_le_mul_of_nonneg_right hC1_sq hstep_pos.le) hpow
    linarith only [hsw, h14]
  · -- Growing (`t + 2 ≤ s`, `1 ≤ t`): `g v - g u < step(v, t - 1)` and `C₁^2 * step(v, t - 1) ≤ step(x_s, s)`
    have hsw := (hlex.slice_diff_lt_step (x := v) (y := u) huv_eq.symm).2 (by omega)
    rw [one_mul, one_mul] at hsw
    have hv_upd : Function.update v k ⟨(v k).1, (v k).2⟩ = v := by ext j; by_cases hj : j = k <;> simp [hj]
    have hpow := isLexFactor_sep_step_pos (by linarith) hlex (x₁ := x_s) (x₂ := v)
      (t₁ := s) (t₂ := t - 1) (d := 2) (by omega) hs (by have := (v k).2; omega) (by simp only [hG, ↓reduceIte]; omega)
    have ht1 : t - 1 + 1 = t := by omega
    have hv_eq1 : Function.update v k ⟨t - 1 + 1, by have := (v k).2; omega⟩ = v := by ext j; by_cases hj : j = k <;> simp [hj, ht1, hv]
    have hv_eq2 : Function.update v k ⟨t - 1, by have := (v k).2; omega⟩ = Function.update v k ⟨(v k).1 - 1, by omega⟩ := by
      ext j; by_cases hj : j = k <;> simp [hj, hv]
    rw [hv_eq1, hv_eq2] at hpow
    have hstep_pos : 0 < g v - g (Function.update v k ⟨(v k).1 - 1, by omega⟩) := by
      have := hlex.hstep_pos v ⟨(v k).1 - 1, by omega⟩ (by show (v k).1 - 1 + 1 < M; have := (v k).2; omega)
      have hsub : (v k).1 - 1 + 1 = (v k).1 := by omega
      have hvv : Function.update v k ⟨(v k).1 - 1 + 1, by omega⟩ = v := by ext j; by_cases hj : j = k <;> simp [hj, hsub]
      simpa [hvv, one_mul] using this
    have h14 : (10 ^ 14 : T.carrier) * (g v - g (Function.update v k ⟨(v k).1 - 1, by omega⟩)) ≤
        g (Function.update x_s k ⟨s + 1, hs⟩) - g (Function.update x_s k ⟨s, by omega⟩) :=
      le_trans (mul_le_mul_of_nonneg_right hC1_sq hstep_pos.le) hpow
    linarith only [hsw, h14]

/-- For an `IsHQuad` box `B` in `S₃` whose interior `k₂`-range `[b_lo, b_hi]` is separated by
`≥ 3` `S₃`-slices from `v k₂` on the dominant `k₂`-side (`C₁ ≥ 10^8 - 1`),
`M2Box(B_int) ≤ 10⁻¹⁴ * a2(e_orig(emb(v)))`. -/
lemma M2Box_le_of_k2_sep {T : UltraTree} {m_box M₂ M₃ : ℕ}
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
      then (B k₂ ⟨m_box, by have := hHQ₂.hm_box; have := mCoreHQ_ge_25; omega⟩).1 + 3 ≤ (v k₂).1
      else (v k₂).1 + 3 ≤ (B k₂ ⟨1, by have := hHQ₂.hm_box; have := mCoreHQ_ge_25; omega⟩).1) :
    let hm : 1 ≤ m_box := by have := hHQ₂.hm_box; have := mCoreHQ_ge_25; omega
    let E₃ : (Fin 3 → Fin M₃) → Bool → ShapeEllipseU T := fun x a => E₂ (fun j => emb j (x j)) a
    let B_int : Fin 3 → Fin m_box → Fin M₃ := fun j i => B j ⟨i.1 + 1, by omega⟩
    let u := fun j => emb j (v j)
    let eL := eOrigLo k₂ isGrow₂ u (by change 1 ≤ (emb k₂ (v k₂)).1; have := hmargin_lo k₂ (v k₂); omega)
    let eH := eOrigHi k₂ isGrow₂ u (by change (emb k₂ (v k₂)).1 + 1 < M₂; have := hmargin_hi k₂ (v k₂); omega)
    M2Box hm E₃ B_int ≤ (1 / 10 ^ 18 : T.carrier) * a2Edge (E₂ eL true) (E₂ eH true) := by
  have hm25 : 25 ≤ m_box := le_trans mCoreHQ_ge_25 hHQ₂.hm_box
  have hm : 1 ≤ m_box := by omega
  set E₃ : (Fin 3 → Fin M₃) → Bool → ShapeEllipseU T := fun x a => E₂ (fun j => emb j (x j)) a
  have hHQ₃ := hHQ₂.restrict emb hemb
  have hlex2_3 := hlex2.restrict (by linarith) emb hemb
  obtain ⟨z_lo, z_hi, hz_le, hz_other, hz_k, hM2_le10⟩ := hquad_box_M2_le_10_step hHQ₃ (by linarith) hlex2_3 B hB
  set B_int : Fin 3 → Fin m_box → Fin M₃ := fun j i => B j ⟨i.1 + 1, by omega⟩
  have hC1_ge : (10 ^ 7 : T.carrier) ≤ ofReal T C₁ := by
    have h := (ofReal_le_iff T).mpr (show (10 ^ 7 : ℝ) ≤ C₁ by linarith); rwa [map_pow, map_ofNat] at h
  have hC1_sq : (10 ^ 14 : T.carrier) ≤ (ofReal T C₁) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hC1_ge 2
    have h2 : ((10 ^ 7 : T.carrier)) ^ 2 = 10 ^ 14 := by norm_num
    linarith
  have hfrac : ofReal T (C₁ / (C₁ - 1)) ≤ (101 / 100 : T.carrier) := by
    have hR : C₁ / (C₁ - 1) ≤ 101 / 100 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hT := (ofReal_le_iff T).mpr hR
    exact le_trans hT (by rw [map_div₀, map_ofNat, map_ofNat])
  have hstrict_gap : ∀ (p q : Fin M₃) (d : ℕ), p.1 + d ≤ q.1 → (emb k₂ p).1 + d ≤ (emb k₂ q).1 := by
    intro p q d; induction d generalizing p with
    | zero => intro h; exact (hemb k₂).monotone (show p ≤ q by rw [Fin.le_def]; omega)
    | succ d ih =>
      intro h
      have hlt : p < ⟨p.1 + 1, by omega⟩ := by simp [Fin.lt_def]
      have h1 : (emb k₂ p).1 + 1 ≤ (emb k₂ ⟨p.1 + 1, by omega⟩).1 := hemb k₂ hlt
      have h2 := ih ⟨p.1 + 1, by omega⟩ (by simp; omega)
      omega
  set u := fun j => emb j (v j)
  set w_lo := fun j => emb j (B_int j (z_lo j))
  set w_hi := fun j => emb j (B_int j (z_hi j))
  have ha2_eq_box : a2Edge (E₃ (fun j => B_int j (z_lo j)) true) (E₃ (fun j => B_int j (z_hi j)) true) =
      (E₂ w_hi true).supportDeriv2 (piU T / 2) / 2 - (E₂ w_lo true).supportDeriv2 (piU T / 2) / 2 := by
    unfold a2Edge npDiff2 E₃ w_lo w_hi; simp; ring
  rcases Bool.eq_false_or_eq_true isGrow₂ with rfl | rfl <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at hz_k hsep
  · -- Growing (`(B k₂ m_box).1 + 3 ≤ (v k₂).1`, `z_lo k₂ = m_box - 2`, `z_hi k₂ = m_box - 1`)
    set a := (w_lo k₂).1
    set b := (w_hi k₂).1
    have hab : a < b := by
      have hlt : B_int k₂ (z_lo k₂) < B_int k₂ (z_hi k₂) := hB k₂ (by simp [Fin.lt_def, hz_k.1, hz_k.2]; omega)
      exact hemb k₂ hlt
    have hlo_upd : w_lo = Function.update w_hi k₂ ⟨a, by omega⟩ := by
      funext j; by_cases hj : j = k₂
      · subst hj; exact Fin.ext (by simp [a])
      · simp [w_hi, w_lo, hz_other j hj, hj]
    have hhi_upd : Function.update w_hi k₂ ⟨b, by omega⟩ = w_hi := by
      funext j; by_cases hj : j = k₂
      · subst hj; exact Fin.ext (by simp [b])
      · simp [hj]
    have htel := hlex2.telescope_le w_hi (a := a) (b := b) hab (by omega)
    simp only [↓reduceIte, one_mul, hhi_upd, ← hlo_upd] at htel
    have hb1 : b - 1 + 1 = b := by omega
    have hstep_box_pos : 0 < (E₂ w_hi true).supportDeriv2 (piU T / 2) / 2 -
        (E₂ (Function.update w_hi k₂ ⟨b - 1, by omega⟩) true).supportDeriv2 (piU T / 2) / 2 := by
      have := hlex2.hstep_pos w_hi ⟨b - 1, by omega⟩ (by show b - 1 + 1 < M₂; omega); simpa [hb1, hhi_upd, one_mul] using this
    have hb_gap : b + 3 ≤ (u k₂).1 := by
      have h1 : B_int k₂ (z_hi k₂) = B k₂ ⟨m_box, by omega⟩ := by
        dsimp only [B_int]; congr 1; apply Fin.ext; simp only [hz_k.2]; omega
      have h2 := hstrict_gap (B k₂ ⟨m_box, by omega⟩) (v k₂) 3 hsep
      simpa [b, w_hi, u, h1] using h2
    have hpow := isLexFactor_sep_step_pos (by linarith) hlex2 (x₁ := u) (x₂ := w_hi)
      (t₁ := (u k₂).1 - 1) (t₂ := b - 1) (d := 3) (by omega) (by change (emb k₂ (v k₂)).1 - 1 + 1 < M₂; have := hmargin_lo k₂ (v k₂); omega)
      (by omega) (by simp only [↓reduceIte]; omega)
    have hu1 : (u k₂).1 - 1 + 1 = (u k₂).1 := by change (emb k₂ (v k₂)).1 - 1 + 1 = (emb k₂ (v k₂)).1; have := hmargin_lo k₂ (v k₂); omega
    have hu_upd : Function.update u k₂ ⟨(u k₂).1 - 1 + 1, by omega⟩ = u := by
      ext j; by_cases hj : j = k₂ <;> simp [hj, hu1]
    have hwb_upd : Function.update w_hi k₂ ⟨b - 1 + 1, by omega⟩ = w_hi := by
      ext j; by_cases hj : j = k₂ <;> simp [hj, hb1, b]
    rw [hu_upd, hwb_upd] at hpow
    have he_eq : a2Edge (E₂ (eOrigLo k₂ true u (by change 1 ≤ (emb k₂ (v k₂)).1; have := hmargin_lo k₂ (v k₂); omega)) true)
        (E₂ (eOrigHi k₂ true u (by change (emb k₂ (v k₂)).1 + 1 < M₂; have := hmargin_hi k₂ (v k₂); omega)) true) =
        (E₂ u true).supportDeriv2 (piU T / 2) / 2 -
        (E₂ (Function.update u k₂ ⟨(u k₂).1 - 1, by change (emb k₂ (v k₂)).1 - 1 < M₂; have := hmargin_lo k₂ (v k₂); omega⟩) true).supportDeriv2 (piU T / 2) / 2 := by
      unfold a2Edge npDiff2 eOrigLo eOrigHi; simp; ring
    have hC1_3 : (10 ^ 21 : T.carrier) ≤ (ofReal T C₁) ^ 3 := by
      have h1 := pow_le_pow_left₀ (by positivity) hC1_ge 3
      have h2 : ((10 ^ 7 : T.carrier)) ^ 3 = 10 ^ 21 := by norm_num
      linarith
    have hbox_le := le_trans htel.2 (mul_le_mul_of_nonneg_right hfrac hstep_box_pos.le)
    have h21 := le_trans (mul_le_mul_of_nonneg_right hC1_3 hstep_box_pos.le) hpow
    rw [ha2_eq_box] at hM2_le10; dsimp only; rw [he_eq]
    linarith only [hM2_le10, hbox_le, h21, hstep_box_pos]
  · -- Shrinking (`(v k₂).1 + 3 ≤ (B k₂ 1).1`, `z_lo k₂ = 0`, `z_hi k₂ = 1`)
    set a := (w_lo k₂).1
    set b := (w_hi k₂).1
    have hab : a < b := by
      have hlt : B_int k₂ (z_lo k₂) < B_int k₂ (z_hi k₂) := hB k₂ (by simp [Fin.lt_def, hz_k.1, hz_k.2])
      exact hemb k₂ hlt
    have hhi_upd : w_hi = Function.update w_lo k₂ ⟨b, by omega⟩ := by
      funext j; by_cases hj : j = k₂
      · subst hj; exact Fin.ext (by simp [b])
      · simp [w_hi, w_lo, hz_other j hj, hj]
    have hlo_upd : Function.update w_lo k₂ ⟨a, by omega⟩ = w_lo := by
      funext j; by_cases hj : j = k₂
      · subst hj; exact Fin.ext (by simp [a])
      · simp [hj]
    have htel := hlex2.telescope_le w_lo (a := a) (b := b) hab (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, hlo_upd, ← hhi_upd] at htel
    have hstep_box_pos : 0 < (E₂ (Function.update w_lo k₂ ⟨a + 1, by omega⟩) true).supportDeriv2 (piU T / 2) / 2 -
        (E₂ w_lo true).supportDeriv2 (piU T / 2) / 2 := by
      have := hlex2.hstep_pos w_lo ⟨a, by omega⟩ (by show a + 1 < M₂; omega); simpa [hlo_upd, one_mul] using this
    have ha_gap : (u k₂).1 + 3 ≤ a := by
      have h1 : B_int k₂ (z_lo k₂) = B k₂ ⟨1, by omega⟩ := by simp [B_int, hz_k.1]
      have h2 := hstrict_gap (v k₂) (B k₂ ⟨1, by omega⟩) 3 hsep
      simpa [a, w_lo, u, h1] using h2
    have hpow := isLexFactor_sep_step_pos (by linarith) hlex2 (x₁ := u) (x₂ := w_lo)
      (t₁ := (u k₂).1) (t₂ := a) (d := 3) (by omega) (by change (emb k₂ (v k₂)).1 + 1 < M₂; have := hmargin_hi k₂ (v k₂); omega)
      (by omega) (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    have hu_upd : Function.update u k₂ ⟨(u k₂).1, (u k₂).2⟩ = u := by ext j; by_cases hj : j = k₂ <;> simp [hj]
    rw [hlo_upd, hu_upd] at hpow
    have he_eq : a2Edge (E₂ (eOrigLo k₂ false u (by change 1 ≤ (emb k₂ (v k₂)).1; have := hmargin_lo k₂ (v k₂); omega)) true)
        (E₂ (eOrigHi k₂ false u (by change (emb k₂ (v k₂)).1 + 1 < M₂; have := hmargin_hi k₂ (v k₂); omega)) true) =
        (E₂ (Function.update u k₂ ⟨(u k₂).1 + 1, by change (emb k₂ (v k₂)).1 + 1 < M₂; have := hmargin_hi k₂ (v k₂); omega⟩) true).supportDeriv2 (piU T / 2) / 2 -
        (E₂ u true).supportDeriv2 (piU T / 2) / 2 := by
      unfold a2Edge npDiff2 eOrigLo eOrigHi; simp; ring
    have hC1_3 : (10 ^ 21 : T.carrier) ≤ (ofReal T C₁) ^ 3 := by
      have h1 := pow_le_pow_left₀ (by positivity) hC1_ge 3
      have h2 : ((10 ^ 7 : T.carrier)) ^ 3 = 10 ^ 21 := by norm_num
      linarith
    have hbox_le := le_trans htel.2 (mul_le_mul_of_nonneg_right hfrac hstep_box_pos.le)
    have h21 := le_trans (mul_le_mul_of_nonneg_right hC1_3 hstep_box_pos.le) hpow
    rw [ha2_eq_box] at hM2_le10; dsimp only; rw [he_eq]
    linarith only [hM2_le10, hbox_le, h21, hstep_box_pos]

/-! ### Part 3: Dip-Immunity From Original `S₂`-Edges & Master Step-2 Refutation -/

/-- Dip-immunity of `P_wide = npDiff (E P_lo true) (E P_hi true)` from original `S₂`-edges
sandwiched inside `[P_lo, P_hi]`:
- either TWO edges inside `[P_lo, P_hi]` have `10^9 * ρ_Δ(e₁) < ρ_Δ(e₂)` (disjoint dip annuli),
- or ONE edge `e₁` inside `[P_lo, P_hi]` and ONE edge `e_sup` inside `[B_sup_int bot, B_sup_int top]`
  satisfy `M2Box(B_sup_int) ≤ 40 * a2(e_sup)` and `ρ_Δ(e_sup) ≤ 10^31 * ρ_Δ(e₁)`. -/
lemma hquad_dip_immunity_orig_edges {T : UltraTree} {m_box M : ℕ}
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    (hHQ : IsHQuad T m_box M E)
    (B_sup : Fin 3 → Fin (m_box + 2) → Fin M) (hB_sup : ∀ j, StrictMono (B_sup j))
    (P_lo P_hi : Fin 3 → Fin M)
    (d_mid q_pos : T.carrier) (hd_nn : 0 ≤ d_mid) (hq_pos : 0 < q_pos)
    (h_disjoint_or_const :
      (∃ (A₁ B₁ A₂ B₂ : ShapeEllipseU T),
        (E P_lo true).toSet ⊆ A₁.toSet ∧ A₁.toSet ⊆ B₁.toSet ∧ B₁.toSet ⊆ (E P_hi true).toSet ∧
        (E P_lo true).toSet ⊆ A₂.toSet ∧ A₂.toSet ⊆ B₂.toSet ∧ B₂.toSet ⊆ (E P_hi true).toSet ∧
        a0Edge A₁ B₁ ≤ d_mid ∧ q_pos ≤ a2Edge A₁ B₁ ∧
        a0Edge A₁ B₁ * supportMaxDiff A₁ B₁ ≤ (1 / 10 ^ 10 : T.carrier) * a2Edge A₁ B₁ ^ 2 ∧
        a0Edge A₂ B₂ ≤ d_mid ∧ q_pos ≤ a2Edge A₂ B₂ ∧
        a0Edge A₂ B₂ * supportMaxDiff A₂ B₂ ≤ (1 / 10 ^ 10 : T.carrier) * a2Edge A₂ B₂ ^ 2 ∧
        (10 ^ 9 : T.carrier) * sqrtU T (a2Edge A₁ B₁ / supportMaxDiff A₁ B₁) <
          sqrtU T (a2Edge A₂ B₂ / supportMaxDiff A₂ B₂)) ∨
      (∃ (A₁ B₁ As Bs : ShapeEllipseU T),
        (E P_lo true).toSet ⊆ A₁.toSet ∧ A₁.toSet ⊆ B₁.toSet ∧ B₁.toSet ⊆ (E P_hi true).toSet ∧
        a0Edge A₁ B₁ ≤ d_mid ∧ q_pos ≤ a2Edge A₁ B₁ ∧
        a0Edge A₁ B₁ * supportMaxDiff A₁ B₁ ≤ (1 / 10 ^ 10 : T.carrier) * a2Edge A₁ B₁ ^ 2 ∧
        let hm : 1 ≤ m_box := by have := hHQ.hm_box; have := mCoreHQ_ge_25; omega
        let B_sup_int : Fin 3 → Fin m_box → Fin M := fun j i => B_sup j ⟨i.1 + 1, by omega⟩
        (E (fun j => B_sup_int j ⟨0, by omega⟩) true).toSet ⊆ As.toSet ∧
        As.toSet ⊆ Bs.toSet ∧
        Bs.toSet ⊆ (E (fun j => B_sup_int j ⟨m_box - 1, by omega⟩) true).toSet ∧
        M2Box hm E B_sup_int ≤ 40 * a2Edge As Bs ∧
        sqrtU T (a2Edge As Bs / supportMaxDiff As Bs) ≤
          (10 ^ 31 : T.carrier) * sqrtU T (a2Edge A₁ B₁ / supportMaxDiff A₁ B₁))) :
    let hm : 1 ≤ m_box := by have := hHQ.hm_box; have := mCoreHQ_ge_25; omega
    let B_sup_int : Fin 3 → Fin m_box → Fin M := fun j i => B_sup j ⟨i.1 + 1, by omega⟩
    ∀ φ : T.carrier,
      60 * sqrtU T (d_mid / q_pos) ≤ |φ| → IsInfinitesimal φ →
      IsLittleO (a4Box hm E B_sup_int * φ ^ 2) (M2Box hm E B_sup_int) →
      (1 / 8 : T.carrier) * q_pos * φ ^ 2 ≤ npDiff (E P_lo true) (E P_hi true) φ := by
  have hm : 1 ≤ m_box := by have := hHQ.hm_box; have := mCoreHQ_ge_25; omega
  obtain ⟨sB, hsB0, hsB_inf, hnd⟩ := hHQ.has_sliceB_nearDisk
  have hsB_small : sB ≤ (1 / 100000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num)
    rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h; exact h.le
  have hmono : ∀ u v, u ≤ v → (E u true).toSet ⊆ (E v true).toSet := fun u v huv =>
    (hHQ.order_emb u v true true).mp ⟨huv, Or.inr rfl⟩
  have hsand_nd : ∀ (X : ShapeEllipseU T) (u v : Fin 3 → Fin M),
      (E u true).toSet ⊆ X.toSet → X.toSet ⊆ (E v true).toSet →
      X.toSet ⊆ unitDisk2DU T ∧ X.nearDisk sB := fun X u v huX hXv => by
    refine ⟨hXv.trans (hHQ.sliceB_disk v), fun θ => ?_⟩
    have h1 := (subset_iff_supportTheta_le T (E u true) X).mp huX θ
    have h2 := (subset_iff_supportTheta_le T X (E v true)).mp hXv θ
    have hn1 := abs_le.mp (hnd u θ); have hn2 := abs_le.mp (hnd v θ)
    rw [abs_le]; constructor <;> linarith
  set B_sup_int : Fin 3 → Fin m_box → Fin M := fun j i => B_sup j ⟨i.1 + 1, by omega⟩
  have hB_sup_int : ∀ j, StrictMono (B_sup_int j) := fun j a b hab =>
    hB_sup j (show (⟨a.1 + 1, by omega⟩ : Fin (m_box + 2)) < ⟨b.1 + 1, by omega⟩ by simp only [Fin.lt_def]; omega)
  dsimp only
  intro φ hφ_lo hφ_inf hφ_loc
  have hφ_fifth : |φ| ≤ (1 / 5 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hφ_inf) (1 / 5) (by norm_num)
    rw [map_div₀, map_one, map_ofNat] at h; exact h.le
  rcases h_disjoint_or_const with
    ⟨A₁, B₁, A₂, B₂, hP1, h12a, h1P, hP2, h12b, h2P, ha0_1, ha2_1, hdom1, ha0_2, ha2_2, hdom2, hgap⟩ |
    ⟨A₁, B₁, As, Bs, hP1, h12a, h1P, ha0_1, ha2_1, hdom1, hBs_lo, hABs, hBs_hi, hM2s, hρ_le⟩
  · have ha2_1_pos : 0 < a2Edge A₁ B₁ := lt_of_lt_of_le hq_pos ha2_1
    have ha2_2_pos : 0 < a2Edge A₂ B₂ := lt_of_lt_of_le hq_pos ha2_2
    have hndA1 := hsand_nd A₁ P_lo P_hi hP1 (h12a.trans h1P)
    have hndB1 := hsand_nd B₁ P_lo P_hi (hP1.trans h12a) h1P
    have hndA2 := hsand_nd A₂ P_lo P_hi hP2 (h12b.trans h2P)
    have hndB2 := hsand_nd B₂ P_lo P_hi (hP2.trans h12b) h2P
    have hdip1 := lem_4_3_two_zone_dip A₁ B₁ sB hsB0 hsB_small h12a hndB1.1 hndA1.2 hndB1.2 ha2_1_pos hdom1
    have hdip2 := lem_4_3_two_zone_dip A₂ B₂ sB hsB0 hsB_small h12b hndB2.1 hndA2.2 hndB2.2 ha2_2_pos hdom2
    have hdom_np : ∀ (A B : ShapeEllipseU T), (E P_lo true).toSet ⊆ A.toSet → B.toSet ⊆ (E P_hi true).toSet →
        npDiff A B φ ≤ npDiff (E P_lo true) (E P_hi true) φ := fun A B hA hB => by
      unfold npDiff
      have h1 := (subset_iff_supportTheta_le T (E P_lo true) A).mp hA (piU T / 2 + φ)
      have h2 := (subset_iff_supportTheta_le T B (E P_hi true)).mp hB (piU T / 2 + φ)
      linarith
    have hlo1 : 60 * sqrtU T (a0Edge A₁ B₁ / a2Edge A₁ B₁) ≤ |φ| := by
      have hle : a0Edge A₁ B₁ / a2Edge A₁ B₁ ≤ d_mid / q_pos := by
        rw [div_le_div_iff₀ ha2_1_pos hq_pos]
        exact mul_le_mul ha0_1 ha2_1 hq_pos.le hd_nn
      exact le_trans (mul_le_mul_of_nonneg_left (sqrtU_le_sqrtU T hle) (by norm_num)) hφ_lo
    have hlo2 : 60 * sqrtU T (a0Edge A₂ B₂ / a2Edge A₂ B₂) ≤ |φ| := by
      have hle : a0Edge A₂ B₂ / a2Edge A₂ B₂ ≤ d_mid / q_pos := by
        rw [div_le_div_iff₀ ha2_2_pos hq_pos]
        exact mul_le_mul ha0_2 ha2_2 hq_pos.le hd_nn
      exact le_trans (mul_le_mul_of_nonneg_left (sqrtU_le_sqrtU T hle) (by norm_num)) hφ_lo
    by_cases hcase : |φ| ≤ sqrtU T (a2Edge A₂ B₂ / supportMaxDiff A₂ B₂) / 1000
    · have h1 := hdip2.1 φ hlo2 hcase
      have h2 := hdom_np A₂ B₂ hP2 h2P
      nlinarith only [h1, h2, ha2_2, sq_nonneg φ]
    · push Not at hcase
      have houter : 500 * sqrtU T (a2Edge A₁ B₁ / supportMaxDiff A₁ B₁) ≤ |φ| := by
        have hnn := sqrtU_nonneg T (a2Edge A₁ B₁ / supportMaxDiff A₁ B₁)
        nlinarith only [hcase, hgap, hnn]
      have h1 := hdip1.2.1 φ houter hφ_fifth
      have h2 := hdom_np A₁ B₁ hP1 h1P
      nlinarith only [h1, h2, ha2_1, hq_pos, sq_nonneg φ]
  · have ha2_1_pos : 0 < a2Edge A₁ B₁ := lt_of_lt_of_le hq_pos ha2_1
    have hndA1 := hsand_nd A₁ P_lo P_hi hP1 (h12a.trans h1P)
    have hndB1 := hsand_nd B₁ P_lo P_hi (hP1.trans h12a) h1P
    have hdip1 := lem_4_3_two_zone_dip A₁ B₁ sB hsB0 hsB_small h12a hndB1.1 hndA1.2 hndB1.2 ha2_1_pos hdom1
    have hlo1 : 60 * sqrtU T (a0Edge A₁ B₁ / a2Edge A₁ B₁) ≤ |φ| := by
      have hle : a0Edge A₁ B₁ / a2Edge A₁ B₁ ≤ d_mid / q_pos := by
        rw [div_le_div_iff₀ ha2_1_pos hq_pos]
        exact mul_le_mul ha0_1 ha2_1 hq_pos.le hd_nn
      exact le_trans (mul_le_mul_of_nonneg_left (sqrtU_le_sqrtU T hle) (by norm_num)) hφ_lo
    obtain ⟨hM2_sup_pos, hdom_sup, _⟩ := hHQ.box_cond B_sup hB_sup
    have ha2_s_pos : 0 < a2Edge As Bs := by linarith only [hM2_sup_pos, hM2s]
    set bot_i : Fin 3 → Fin m_box := fun _ => ⟨0, by omega⟩
    set top_i : Fin 3 → Fin m_box := fun _ => ⟨m_box - 1, by omega⟩
    have hndAs := hsand_nd As (fun j => B_sup_int j (bot_i j)) (fun j => B_sup_int j (top_i j)) hBs_lo (hABs.trans hBs_hi)
    have hndBs := hsand_nd Bs (fun j => B_sup_int j (bot_i j)) (fun j => B_sup_int j (top_i j)) (hBs_lo.trans hABs) hBs_hi
    have hΔs_le : supportMaxDiff As Bs ≤ 20 * (A0Box hm E B_sup_int + M2Box hm E B_sup_int / 4 + a4Box hm E B_sup_int) := by
      have hΔ_mono : supportMaxDiff As Bs ≤ supportMaxDiff (E (fun j => B_sup_int j (bot_i j)) true)
          (E (fun j => B_sup_int j (top_i j)) true) := by
        obtain ⟨θ, hθ⟩ := exists_eq_supportMaxDiff As Bs
        rw [← hθ]
        have h1 := (subset_iff_supportTheta_le T (E (fun j => B_sup_int j (bot_i j)) true) As).mp hBs_lo θ
        have h2 := (subset_iff_supportTheta_le T Bs (E (fun j => B_sup_int j (top_i j)) true)).mp hBs_hi θ
        exact le_trans (by linarith) (le_supportMaxDiff _ _ θ)
      exact le_trans hΔ_mono (box_edge_basic_bounds hm hB_sup_int hmono hHQ.sliceB_disk hsB0 hsB_inf hnd
        hM2_sup_pos hdom_sup (z₁ := bot_i) (z₂ := top_i) (fun j => by simp [bot_i, top_i, Fin.le_def])).2.2.2.1
    have hφ_in : |φ| ≤ sqrtU T (a2Edge A₁ B₁ / supportMaxDiff A₁ B₁) / 1000 := by
      by_cases hφ0 : φ = 0
      · rw [hφ0, abs_zero]; exact div_nonneg (sqrtU_nonneg _ _) (by norm_num)
      · have hφ2_pos : 0 < φ ^ 2 := sq_pos_of_ne_zero hφ0
        have hΔs_pos : 0 < supportMaxDiff As Bs := by
          have h2 := (nearDisk_deriv4_le_scale As Bs sB hsB0 (by linarith) hABs hndBs.1 hndAs.2 hndBs.2 (piU T / 2)).1
          have heq : Bs.supportDeriv2 (piU T / 2) - As.supportDeriv2 (piU T / 2) = 2 * a2Edge As Bs := by
            unfold a2Edge npDiff2; simp; ring
          rw [heq, abs_of_pos (by linarith)] at h2; linarith
        have hA0_lt : A0Box hm E B_sup_int < M2Box hm E B_sup_int := by
          have h := isLittleO_lt_mul_of_pos hdom_sup
            (add_nonneg (A0Box_nonneg hm hmono B_sup_int hB_sup_int) (sqrtU_nonneg _ _)) hM2_sup_pos zero_lt_one
          rw [map_one, one_mul] at h; linarith [sqrtU_nonneg T (a4Box hm E B_sup_int * A0Box hm E B_sup_int)]
        have h3 : a4Box hm E B_sup_int * φ ^ 2 < (1 / 10 ^ 74 : T.carrier) * M2Box hm E B_sup_int := by
          have h := isLittleO_lt_mul_of_pos hφ_loc (mul_nonneg (a4Box_nonneg hm hmono B_sup_int hB_sup_int) (sq_nonneg φ))
            hM2_sup_pos (by norm_num : (0 : ℝ) < 1 / 10 ^ 74)
          rwa [map_div₀, map_one, map_pow, map_ofNat] at h
        have hφ2_tiny : φ ^ 2 < (1 / 10 ^ 76 : T.carrier) := by
          have h := (isInfinitesimal_iff_lt.mp hφ_inf) (1 / 10 ^ 39) (by norm_num)
          rw [map_div₀, map_one, map_pow, map_ofNat] at h
          have hsq := pow_le_pow_left₀ (abs_nonneg φ) h.le 2
          rw [sq_abs] at hsq
          have hp : ((1 / 10 ^ 39 : T.carrier)) ^ 2 < 1 / 10 ^ 76 := by norm_num
          linarith only [hsq, hp]
        have hΔs_φ2 : supportMaxDiff As Bs * φ ^ 2 < (1 / 10 ^ 72 : T.carrier) * M2Box hm E B_sup_int := by
          have h1 : supportMaxDiff As Bs * φ ^ 2 ≤
              20 * (A0Box hm E B_sup_int + M2Box hm E B_sup_int / 4) * φ ^ 2 + 20 * (a4Box hm E B_sup_int * φ ^ 2) := by
            have hm1 := mul_le_mul_of_nonneg_right hΔs_le hφ2_pos.le
            linarith only [hm1, show 20 * (A0Box hm E B_sup_int + M2Box hm E B_sup_int / 4 + a4Box hm E B_sup_int) * φ ^ 2 =
              20 * (A0Box hm E B_sup_int + M2Box hm E B_sup_int / 4) * φ ^ 2 + 20 * (a4Box hm E B_sup_int * φ ^ 2) by ring]
          have h2 : 20 * (A0Box hm E B_sup_int + M2Box hm E B_sup_int / 4) * φ ^ 2 < (1 / 10 ^ 73 : T.carrier) * M2Box hm E B_sup_int := by
            have hA : 20 * (A0Box hm E B_sup_int + M2Box hm E B_sup_int / 4) ≤ 25 * M2Box hm E B_sup_int := by
              linarith only [hA0_lt, hM2_sup_pos]
            nlinarith only [hA, hφ2_tiny, hM2_sup_pos, hφ2_pos]
          linarith only [h1, h2, h3, hM2_sup_pos]
        have hφ2_lt_s : φ ^ 2 ≤ (1 / 10 ^ 70 : T.carrier) * (a2Edge As Bs / supportMaxDiff As Bs) := by
          rw [← mul_div_assoc, le_div_iff₀ hΔs_pos]
          nlinarith only [hΔs_φ2, hM2s, ha2_s_pos]
        have hφ_lt_s : |φ| ≤ (1 / 10 ^ 35 : T.carrier) * sqrtU T (a2Edge As Bs / supportMaxDiff As Bs) := by
          have hsq := sqrtU_sq T (div_nonneg ha2_s_pos.le hΔs_pos.le)
          have hcsq : |φ| ^ 2 = φ ^ 2 := sq_abs φ
          have hr : ((1 / 10 ^ 35 : T.carrier) * sqrtU T (a2Edge As Bs / supportMaxDiff As Bs)) ^ 2 =
              (1 / 10 ^ 70 : T.carrier) * (a2Edge As Bs / supportMaxDiff As Bs) := by
            rw [mul_pow, hsq]; norm_num
          nlinarith only [hφ2_lt_s, hcsq, hr, abs_nonneg φ, sqrtU_nonneg T (a2Edge As Bs / supportMaxDiff As Bs)]
        nlinarith only [hφ_lt_s, hρ_le, sqrtU_nonneg T (a2Edge A₁ B₁ / supportMaxDiff A₁ B₁)]
    have h1 := hdip1.1 φ hlo1 hφ_in
    have hdom : npDiff A₁ B₁ φ ≤ npDiff (E P_lo true) (E P_hi true) φ := by
      unfold npDiff
      have ha := (subset_iff_supportTheta_le T (E P_lo true) A₁).mp hP1 (piU T / 2 + φ)
      have hb := (subset_iff_supportTheta_le T B₁ (E P_hi true)).mp h1P (piU T / 2 + φ)
      linarith
    nlinarith only [h1, hdom, ha2_1, sq_nonneg φ]

def origLoOf {M₂ M₃ : ℕ} (k₂ : Fin 3) (isGrow₂ : Bool)
    (emb : Fin 3 → Fin M₃ → Fin M₂) (m_box : ℕ)
    (hlo : ∀ j (i : Fin M₃), m_box + 2 ≤ (emb j i).1)
    (v : Fin 3 → Fin M₃) : Fin 3 → Fin M₂ :=
  eOrigLo k₂ isGrow₂ (fun j => emb j (v j)) (by have := hlo k₂ (v k₂); omega)

def origHiOf {M₂ M₃ : ℕ} (k₂ : Fin 3) (isGrow₂ : Bool)
    (emb : Fin 3 → Fin M₃ → Fin M₂) (m_box : ℕ)
    (hhi : ∀ j (i : Fin M₃), (emb j i).1 + m_box + 2 < M₂)
    (v : Fin 3 → Fin M₃) : Fin 3 → Fin M₂ :=
  eOrigHi k₂ isGrow₂ (fun j => emb j (v j)) (by have := hhi k₂ (v k₂); omega)

structure Step2Ctx (T : UltraTree) (m_box M₂ M₃ : ℕ)
    (E₂ : (Fin 3 → Fin M₂) → Bool → ShapeEllipseU T)
    (k₂ : Fin 3) (C₁ : ℝ) (isGrow₀ isGrow₂ : Bool)
    (emb : Fin 3 → Fin M₃ → Fin M₂) where
  hm_box : mCoreHQ ≤ m_box
  hord₂ : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E₂ x a).toSet ⊆ (E₂ y b).toSet
  hdisk₂ : ∀ z, (E₂ z true).toSet ⊆ unitDisk2DU T
  hnd₂_ex : ∃ sB : T.carrier, 0 ≤ sB ∧ IsInfinitesimal sB ∧ ∀ z, (E₂ z true).nearDisk sB
  hC₁ : 10 ^ 8 - 1 ≤ C₁
  hM₃ : 4 * m_box + 40 ≤ M₃
  hemb : ∀ j, StrictMono (emb j)
  hHQ₃ : IsHQuad T m_box M₃ (fun x a => E₂ (fun j => emb j (x j)) a)
  hmargin_lo : ∀ j (i : Fin M₃), m_box + 2 ≤ (emb j i).1
  hmargin_hi : ∀ j (i : Fin M₃), (emb j i).1 + m_box + 2 < M₂
  hlex0_3 : IsLexFactor T M₃ (fun x => (E₂ (fun j => emb j (x j)) true).supportFn (0, 1)) 0 1 C₁ isGrow₀
  hdom_orig : ∀ v : Fin 3 → Fin M₃,
    0 < a2Edge (E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo v) true)
               (E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi v) true) ∧
    a0Edge (E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo v) true)
           (E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi v) true) *
      supportMaxDiff (E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo v) true)
                     (E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi v) true) ≤
      (1 / 10 ^ 10 : T.carrier) *
        a2Edge (E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo v) true)
               (E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi v) true) ^ 2
  hM2_sep : ∀ (B : Fin 3 → Fin (m_box + 2) → Fin M₃) (_hB : ∀ j, StrictMono (B j))
    (v : Fin 3 → Fin M₃),
    (if isGrow₂
      then (B k₂ ⟨m_box, by have := mCoreHQ_ge_25; omega⟩).1 + 3 ≤ (v k₂).1
      else (v k₂).1 + 3 ≤ (B k₂ ⟨1, by have := mCoreHQ_ge_25; omega⟩).1) →
    M2Box (by have := mCoreHQ_ge_25; omega) (fun x a => E₂ (fun j => emb j (x j)) a) (fun j (i : Fin m_box) => B j ⟨i.1 + 1, by omega⟩) ≤
      (1 / 10 ^ 14 : T.carrier) *
        a2Edge (E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo v) true)
               (E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi v) true)
  hM2_cap : ∀ (B_sup : Fin 3 → Fin (m_box + 2) → Fin M₃) (_hB : ∀ j, StrictMono (B_sup j)),
    ∃ xs : Fin 3 → Fin M₃,
      (fun j => emb j (B_sup j ⟨0 + 1, by have := mCoreHQ_ge_25; omega⟩)) ≤ origLoOf k₂ isGrow₂ emb m_box hmargin_lo xs ∧
      origHiOf k₂ isGrow₂ emb m_box hmargin_hi xs ≤ (fun j => emb j (B_sup j ⟨m_box - 1 + 1, by have := mCoreHQ_ge_25; omega⟩)) ∧
      M2Box (by have := mCoreHQ_ge_25; omega) (fun x a => E₂ (fun j => emb j (x j)) a) (fun j (i : Fin m_box) => B_sup j ⟨i.1 + 1, by omega⟩) ≤
        40 * a2Edge (E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo xs) true)
                    (E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi xs) true)
  c_ρ : Fin 3 → Int
  hc_ρ : ∀ j, c_ρ j = -1 ∨ c_ρ j = 0 ∨ c_ρ j = 1
  hK_pair : ∀ (j : Fin 3) (x y : Fin 3 → Fin M₃),
    (∀ i, i ≠ j → x i = y i) → x j < y j →
    (c_ρ j = 1 → (10 ^ 9 : T.carrier) *
      sqrtU T (a2Edge (E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo x) true) (E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi x) true) /
               supportMaxDiff (E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo x) true) (E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi x) true)) <
      sqrtU T (a2Edge (E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo y) true) (E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi y) true) /
               supportMaxDiff (E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo y) true) (E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi y) true))) ∧
    (c_ρ j = -1 → (10 ^ 9 : T.carrier) *
      sqrtU T (a2Edge (E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo y) true) (E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi y) true) /
               supportMaxDiff (E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo y) true) (E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi y) true)) <
      sqrtU T (a2Edge (E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo x) true) (E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi x) true) /
               supportMaxDiff (E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo x) true) (E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi x) true))) ∧
    (c_ρ j = 0 →
      sqrtU T (a2Edge (E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo x) true) (E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi x) true) /
               supportMaxDiff (E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo x) true) (E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi x) true)) ≤
        (2 * 10 ^ 10 : T.carrier) *
      sqrtU T (a2Edge (E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo y) true) (E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi y) true) /
               supportMaxDiff (E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo y) true) (E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi y) true)) ∧
      sqrtU T (a2Edge (E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo y) true) (E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi y) true) /
               supportMaxDiff (E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo y) true) (E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi y) true)) ≤
        (2 * 10 ^ 10 : T.carrier) *
      sqrtU T (a2Edge (E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo x) true) (E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi x) true) /
               supportMaxDiff (E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo x) true) (E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi x) true)))

set_option maxHeartbeats 1200000 in
lemma hquad_step2_finish {T : UltraTree} {m_box M₂ M₃ : ℕ}
    {E₂ : (Fin 3 → Fin M₂) → Bool → ShapeEllipseU T}
    {k₂ : Fin 3} {C₁ : ℝ} {isGrow₀ isGrow₂ : Bool}
    {emb : Fin 3 → Fin M₃ → Fin M₂}
    (ctx : Step2Ctx T m_box M₂ M₃ E₂ k₂ C₁ isGrow₀ isGrow₂ emb)
    (B_sup B1 : Fin 3 → Fin (m_box + 2) → Fin M₃)
        (hB_sup : ∀ j, StrictMono (B_sup j)) (hB1 : ∀ j, StrictMono (B1 j))
        (off_sup : Fin 3 → ℕ) (hoff_sup : ∀ j, off_sup j + mCoreHQ ≤ m_box)
        (hwit_sup : ∀ (y z : Fin 3 → Fin M₃),
          (∀ j, y j ≤ B_sup j ⟨off_sup j + (mCoreHQ - 1) + 1, by have := hoff_sup j; have := mCoreHQ_ge_25; omega⟩) →
          (∃ z' : Fin 3 → Fin mCoreHQ, ∀ j, B_sup j ⟨off_sup j + (z' j).1 + 1, by have := hoff_sup j; have := (z' j).2; omega⟩ ≤ z j) →
          ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
            ((fun x a => E₂ (fun j => emb j (x j)) a) z true).supportFn u < ((fun x a => E₂ (fun j => emb j (x j)) a) y false).supportFn u →
            u ≠ (0, -1) ∧ let w := u.1 / (1 + u.2); IsInfinitesimal w ∧
            IsLittleO (a4Box (by have := ctx.hm_box; have := mCoreHQ_ge_25; omega) (fun x a => E₂ (fun j => emb j (x j)) a) (fun j (i : Fin m_box) => B_sup j ⟨i.1 + 1, by omega⟩) * w ^ 2)
              (M2Box (by have := ctx.hm_box; have := mCoreHQ_ge_25; omega) (fun x a => E₂ (fun j => emb j (x j)) a) (fun j (i : Fin m_box) => B_sup j ⟨i.1 + 1, by omega⟩)))
        (y z : Fin 3 → Fin M₃) (hnot : ¬(y ≤ z))
        (hy_sup : ∀ j, y j ≤ B_sup j ⟨off_sup j + (mCoreHQ - 1) + 1, by have := hoff_sup j; have := mCoreHQ_ge_25; omega⟩)
        (hz_sup : ∃ z' : Fin 3 → Fin mCoreHQ, ∀ j, B_sup j ⟨off_sup j + (z' j).1 + 1, by have := hoff_sup j; have := (z' j).2; omega⟩ ≤ z j)
        (zN_lo zN_hi zS_lo zS_hi : Fin 3 → Fin m_box) (hN_le : zN_lo ≤ zN_hi) (hS_le : zS_lo ≤ zS_hi)
        (P_lo P_hi : Fin 3 → Fin M₃) (hP_le : P_lo ≤ P_hi)
        (hdecomp : ∀ φ : T.carrier,
          (1 / 2 : T.carrier) *
            (npDiff ((fun x a => E₂ (fun j => emb j (x j)) a) (fun j => B1 j ⟨(zS_lo j).1 + 1, by omega⟩) true) ((fun x a => E₂ (fun j => emb j (x j)) a) (fun j => B1 j ⟨(zS_hi j).1 + 1, by omega⟩) true) φ +
             npDiff ((fun x a => E₂ (fun j => emb j (x j)) a) P_lo true) ((fun x a => E₂ (fun j => emb j (x j)) a) P_hi true) φ) -
            npDiff ((fun x a => E₂ (fun j => emb j (x j)) a) (fun j => B_sup j ⟨(zN_lo j).1 + 1, by omega⟩) true) ((fun x a => E₂ (fun j => emb j (x j)) a) (fun j => B_sup j ⟨(zN_hi j).1 + 1, by omega⟩) true) φ ≤
          ((fun x a => E₂ (fun j => emb j (x j)) a) z true).supportTheta (piU T / 2 + φ) - ((fun x a => E₂ (fun j => emb j (x j)) a) y true).supportTheta (piU T / 2 + φ))
        (hA0_S1 : A0Box (by have := ctx.hm_box; have := mCoreHQ_ge_25; omega) (fun x a => E₂ (fun j => emb j (x j)) a) (fun j (i : Fin m_box) => B1 j ⟨i.1 + 1, by omega⟩) ≤
          3 * a0Edge ((fun x a => E₂ (fun j => emb j (x j)) a) (fun j => B1 j ⟨(zS_lo j).1 + 1, by omega⟩) true) ((fun x a => E₂ (fun j => emb j (x j)) a) (fun j => B1 j ⟨(zS_hi j).1 + 1, by omega⟩) true))
        (V : Fin 3 → Fin 3 → Fin M₃) (hV : ∀ j, StrictMono (V j))
        (hV_in : ∀ a : Fin 3 → Fin 3,
          (fun j => emb j (P_lo j)) ≤ origLoOf k₂ isGrow₂ emb m_box ctx.hmargin_lo (fun j => V j (a j)) ∧
          origHiOf k₂ isGrow₂ emb m_box ctx.hmargin_hi (fun j => V j (a j)) ≤ (fun j => emb j (P_hi j)))
        (hN0_sep : a0Edge ((fun x a => E₂ (fun j => emb j (x j)) a) (fun j => B_sup j ⟨(zN_lo j).1 + 1, by omega⟩) true)
            ((fun x a => E₂ (fun j => emb j (x j)) a) (fun j => B_sup j ⟨(zN_hi j).1 + 1, by omega⟩) true) ≤
          (1 / 10 ^ 14 : T.carrier) *
            a0Edge ((fun x a => E₂ (fun j => emb j (x j)) a) (fun j => B1 j ⟨(zS_lo j).1 + 1, by omega⟩) true) ((fun x a => E₂ (fun j => emb j (x j)) a) (fun j => B1 j ⟨(zS_hi j).1 + 1, by omega⟩) true))
        (hV_a0_sep : ∀ a : Fin 3 → Fin 3,
          a0Edge (E₂ (origLoOf k₂ isGrow₂ emb m_box ctx.hmargin_lo (fun j => V j (a j))) true)
                 (E₂ (origHiOf k₂ isGrow₂ emb m_box ctx.hmargin_hi (fun j => V j (a j))) true) ≤
            (1 / 10 ^ 14 : T.carrier) *
              a0Edge ((fun x a => E₂ (fun j => emb j (x j)) a) (fun j => B1 j ⟨(zS_lo j).1 + 1, by omega⟩) true) ((fun x a => E₂ (fun j => emb j (x j)) a) (fun j => B1 j ⟨(zS_hi j).1 + 1, by omega⟩) true))
        (hV_k2_B1 : ∀ a : Fin 3 → Fin 3,
          if isGrow₂ then (B1 k₂ ⟨m_box, by have := ctx.hm_box; have := mCoreHQ_ge_25; omega⟩).1 + 3 ≤ (V k₂ (a k₂)).1
          else (V k₂ (a k₂)).1 + 3 ≤ (B1 k₂ ⟨1, by have := ctx.hm_box; have := mCoreHQ_ge_25; omega⟩).1)
        (hV_k2_Bsup : ∀ a : Fin 3 → Fin 3,
          if isGrow₂ then (B_sup k₂ ⟨m_box, by have := ctx.hm_box; have := mCoreHQ_ge_25; omega⟩).1 + 3 ≤ (V k₂ (a k₂)).1
          else (V k₂ (a k₂)).1 + 3 ≤ (B_sup k₂ ⟨1, by have := ctx.hm_box; have := mCoreHQ_ge_25; omega⟩).1) :
    False := by
  have hm_box := ctx.hm_box
  have hord₂ := ctx.hord₂
  have hdisk₂ := ctx.hdisk₂
  have hnd₂_ex := ctx.hnd₂_ex
  have hC₁ := ctx.hC₁
  have hM₃ := ctx.hM₃
  have hemb := ctx.hemb
  have hHQ₃ := ctx.hHQ₃
  have hmargin_lo := ctx.hmargin_lo
  have hmargin_hi := ctx.hmargin_hi
  have hlex0_3 := ctx.hlex0_3
  have hdom_orig := ctx.hdom_orig
  have hM2_sep := ctx.hM2_sep
  have hM2_cap := ctx.hM2_cap
  let c_ρ := ctx.c_ρ
  have hc_ρ := ctx.hc_ρ
  have hK_pair := ctx.hK_pair
  have hm25 : 25 ≤ m_box := le_trans mCoreHQ_ge_25 hm_box
  have hm : 1 ≤ m_box := by omega
  set E₃ : (Fin 3 → Fin M₃) → Bool → ShapeEllipseU T := fun x a => E₂ (fun j => emb j (x j)) a
  have hmono₂ : ∀ u v, u ≤ v → (E₂ u true).toSet ⊆ (E₂ v true).toSet := fun u v huv =>
    (hord₂ u v true true).mp ⟨huv, Or.inr rfl⟩
  have hmono₃ : ∀ u v, u ≤ v → (E₃ u true).toSet ⊆ (E₃ v true).toSet := fun u v huv =>
    (hHQ₃.order_emb u v true true).mp ⟨huv, Or.inr rfl⟩
  -- Helper: `a0(e_orig(v)) ≤ a0(S₃-edge)` for `v` sandwiched between two `S₃`-points on same `x₀`-slice (when `k₂ = 2`),
  -- OR `v` at `x₀`-slice separated by `≥ 2` `S₃`-slices from `S₁` (when `k₂ = 0`)!
  have hr_pos : ∀ v : Fin 3 → Fin M₃,
      0 < sqrtU T (a2Edge (E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo v) true)
                          (E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi v) true) /
                   supportMaxDiff (E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo v) true)
                                  (E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi v) true)) := fun v => by
    have ha2 := (hdom_orig v).1
    obtain ⟨sB, hsB0, hsB_inf, hnd⟩ := hnd₂_ex
    have hsB_small : sB ≤ (1 / 100000 : T.carrier) := by
      have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num)
      rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h; exact h.le
    set eL := origLoOf k₂ isGrow₂ emb m_box hmargin_lo v
    set eH := origHiOf k₂ isGrow₂ emb m_box hmargin_hi v
    have hΔ_pos : 0 < supportMaxDiff (E₂ eL true) (E₂ eH true) := by
      have h2 := (nearDisk_deriv4_le_scale (E₂ eL true) (E₂ eH true) sB hsB0 (by linarith only [hsB_small])
        (hmono₂ _ _ (eOrigLo_le_eOrigHi k₂ isGrow₂ (fun j => emb j (v j)) _ _)) (hdisk₂ _) (hnd _) (hnd _) (piU T / 2)).1
      have heq : (E₂ eH true).supportDeriv2 (piU T / 2) - (E₂ eL true).supportDeriv2 (piU T / 2) =
          2 * a2Edge (E₂ eL true) (E₂ eH true) := by unfold a2Edge npDiff2; simp only [add_zero]; ring
      rw [heq, abs_of_pos (by linarith only [ha2])] at h2; linarith only [h2, ha2]
    exact sqrtU_pos T (div_pos ha2 hΔ_pos)
  let eL_V : (Fin 3 → Fin 3) → ShapeEllipseU T := fun a =>
    E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo (fun j => V j (a j))) true
  let eH_V : (Fin 3 → Fin 3) → ShapeEllipseU T := fun a =>
    E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi (fun j => V j (a j))) true
  have huniv_ne : (Finset.univ : Finset (Fin 3 → Fin 3)).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨q_pos, hq_pos, hq_le, a_min, ha_min⟩ :
      ∃ q_pos : T.carrier, 0 < q_pos ∧ (∀ a, q_pos ≤ a2Edge (eL_V a) (eH_V a)) ∧
        ∃ a_min, q_pos = a2Edge (eL_V a_min) (eH_V a_min) := by
    let f2 : (Fin 3 → Fin 3) → T.carrier := fun a => a2Edge (eL_V a) (eH_V a)
    obtain ⟨am, _, ham⟩ := Finset.exists_mem_eq_inf' huniv_ne f2
    exact ⟨Finset.univ.inf' huniv_ne f2,
      (Finset.lt_inf'_iff huniv_ne).mpr fun a _ => (hdom_orig (fun j => V j (a j))).1,
      fun a => Finset.inf'_le f2 (Finset.mem_univ a),
      am, ham⟩
  obtain ⟨d_V, hd_V_ge, hd_V_le⟩ :
      ∃ d_V : T.carrier, (∀ a, a0Edge (eL_V a) (eH_V a) ≤ d_V) ∧
        d_V ≤ (1 / 10 ^ 14 : T.carrier) *
          a0Edge (E₃ (fun j => B1 j ⟨(zS_lo j).1 + 1, by omega⟩) true) (E₃ (fun j => B1 j ⟨(zS_hi j).1 + 1, by omega⟩) true) := by
    let f0 : (Fin 3 → Fin 3) → T.carrier := fun a => a0Edge (eL_V a) (eH_V a)
    exact ⟨Finset.univ.sup' huniv_ne f0,
      fun a => Finset.le_sup' f0 (Finset.mem_univ a),
      Finset.sup'_le _ _ fun a _ => hV_a0_sep a⟩
  obtain ⟨d_mid, hd_mid_N, hd_mid_V, hsep_d⟩ :
      ∃ d_mid : T.carrier,
        a0Edge (E₃ (fun j => B_sup j ⟨(zN_lo j).1 + 1, by omega⟩) true) (E₃ (fun j => B_sup j ⟨(zN_hi j).1 + 1, by omega⟩) true) ≤ d_mid ∧
        d_V ≤ d_mid ∧
        d_mid ≤ (1 / 10 ^ 14 : T.carrier) *
          a0Edge (E₃ (fun j => B1 j ⟨(zS_lo j).1 + 1, by omega⟩) true) (E₃ (fun j => B1 j ⟨(zS_hi j).1 + 1, by omega⟩) true) :=
    ⟨max (a0Edge (E₃ (fun j => B_sup j ⟨(zN_lo j).1 + 1, by omega⟩) true) (E₃ (fun j => B_sup j ⟨(zN_hi j).1 + 1, by omega⟩) true)) d_V,
      le_max_left _ _, le_max_right _ _, max_le hN0_sep hd_V_le⟩
  have hd_nn : 0 ≤ d_mid := by
    have hle_N := (subset_iff_supportFn_le T
      (E₃ (fun j => B_sup j ⟨(zN_lo j).1 + 1, by omega⟩) true)
      (E₃ (fun j => B_sup j ⟨(zN_hi j).1 + 1, by omega⟩) true)).mp
      (hmono₃ _ _ fun j => (hB_sup j).monotone (by show (zN_lo j).1 + 1 ≤ (zN_hi j).1 + 1; have hle_j : (zN_lo j).1 ≤ (zN_hi j).1 := hN_le j; omega)) (0, 1)
    have ha0_nn : 0 ≤ a0Edge (E₃ (fun j => B_sup j ⟨(zN_lo j).1 + 1, by omega⟩) true)
        (E₃ (fun j => B_sup j ⟨(zN_hi j).1 + 1, by omega⟩) true) := by
      rw [a0Edge_eq_supportFn]; linarith only [hle_N]
    exact le_trans ha0_nn hd_mid_N
  have hsep_M1 : M2Box hm E₃ (fun j i => B1 j ⟨i.1 + 1, by omega⟩) ≤ (1 / 10 ^ 14 : T.carrier) * q_pos := by
    rw [ha_min]; exact hM2_sep B1 hB1 (fun j => V j (a_min j)) (hV_k2_B1 a_min)
  have hsep_Msup : M2Box hm E₃ (fun j i => B_sup j ⟨i.1 + 1, by omega⟩) ≤ (1 / 10 ^ 14 : T.carrier) * q_pos := by
    rw [ha_min]; exact hM2_sep B_sup hB_sup (fun j => V j (a_min j)) (hV_k2_Bsup a_min)
  have hdip : ∀ φ : T.carrier, 60 * sqrtU T (d_mid / q_pos) ≤ |φ| → IsInfinitesimal φ →
      IsLittleO (a4Box hm E₃ (fun j i => B_sup j ⟨i.1 + 1, by omega⟩) * φ ^ 2)
        (M2Box hm E₃ (fun j i => B_sup j ⟨i.1 + 1, by omega⟩)) →
      (1 / 8 : T.carrier) * q_pos * φ ^ 2 ≤ npDiff (E₃ P_lo true) (E₃ P_hi true) φ := by
    apply hquad_dip_immunity_orig_edges hHQ₃ B_sup hB_sup P_lo P_hi d_mid q_pos hd_nn hq_pos
    by_cases hall0 : ∀ j : Fin 3, c_ρ j = 0
    · right
      obtain ⟨xs, hxs_lo, hxs_hi, hM2s⟩ := hM2_cap B_sup hB_sup
      set v₁ : Fin 3 → Fin M₃ := fun j => V j 0
      set u₁ : Fin 3 → Fin M₂ := fun j => emb j (v₁ j)
      set us : Fin 3 → Fin M₂ := fun j => emb j (xs j)
      have hρ_le := ratio_ramsey_all_zero_le (K₀ := 2 * 10 ^ 10) (by norm_num) hr_pos
        (fun j x y hxy hlt => by
          have h := (hK_pair j x y hxy hlt).2.2 (hall0 j)
          have h10 : ofReal T (2 * 10 ^ 10 : ℝ) = (2 * 10 ^ 10 : T.carrier) := by rw [map_mul, map_pow, map_ofNat, map_ofNat]
          rwa [h10]) v₁ xs
      have h10_30 : (ofReal T (2 * 10 ^ 10 : ℝ)) ^ 3 = (8 * 10 ^ 30 : T.carrier) := by rw [map_mul, map_pow, map_ofNat, map_ofNat]; ring
      rw [h10_30] at hρ_le
      refine ⟨eL_V (fun _ => 0), eH_V (fun _ => 0),
              E₂ (origLoOf k₂ isGrow₂ emb m_box hmargin_lo xs) true,
              E₂ (origHiOf k₂ isGrow₂ emb m_box hmargin_hi xs) true,
        hmono₂ _ _ (hV_in (fun _ => 0)).1,
        hmono₂ _ _ (eOrigLo_le_eOrigHi k₂ isGrow₂ u₁ _ _),
        hmono₂ _ _ (hV_in (fun _ => 0)).2,
        le_trans (hd_V_ge (fun _ => 0)) hd_mid_V,
        hq_le (fun _ => 0),
        (hdom_orig v₁).2,
        hmono₂ _ _ hxs_lo, hmono₂ _ _ (eOrigLo_le_eOrigHi k₂ isGrow₂ us _ _), hmono₂ _ _ hxs_hi,
        hM2s, le_trans hρ_le (by have := (hr_pos v₁).le; nlinarith only [this])⟩
    · left
      push Not at hall0
      rcases hall0 with ⟨kρ, hkρ⟩
      set a₁ : Fin 3 → Fin 3 := fun _ => 0
      set a₂ : Fin 3 → Fin 3 := Function.update a₁ kρ 1
      set v₁ : Fin 3 → Fin M₃ := fun j => V j (a₁ j)
      set v₂ : Fin 3 → Fin M₃ := fun j => V j (a₂ j)
      have hv_eq : ∀ i, i ≠ kρ → v₁ i = v₂ i := fun i hi => by simp [v₁, v₂, a₁, a₂, hi]
      have hv_lt : v₁ kρ < v₂ kρ := hV kρ (by simp [a₁, a₂])
      have hpair := hK_pair kρ v₁ v₂ hv_eq hv_lt
      rcases hc_ρ kρ with hneg | h0 | hpos
      · refine ⟨eL_V a₂, eH_V a₂, eL_V a₁, eH_V a₁,
          hmono₂ _ _ (hV_in a₂).1, hmono₂ _ _ (eOrigLo_le_eOrigHi k₂ isGrow₂ _ _ _), hmono₂ _ _ (hV_in a₂).2,
          hmono₂ _ _ (hV_in a₁).1, hmono₂ _ _ (eOrigLo_le_eOrigHi k₂ isGrow₂ _ _ _), hmono₂ _ _ (hV_in a₁).2,
          le_trans (hd_V_ge a₂) hd_mid_V, hq_le a₂, (hdom_orig v₂).2,
          le_trans (hd_V_ge a₁) hd_mid_V, hq_le a₁, (hdom_orig v₁).2, hpair.2.1 hneg⟩
      · exact absurd h0 hkρ
      · refine ⟨eL_V a₁, eH_V a₁, eL_V a₂, eH_V a₂,
          hmono₂ _ _ (hV_in a₁).1, hmono₂ _ _ (eOrigLo_le_eOrigHi k₂ isGrow₂ _ _ _), hmono₂ _ _ (hV_in a₁).2,
          hmono₂ _ _ (hV_in a₂).1, hmono₂ _ _ (eOrigLo_le_eOrigHi k₂ isGrow₂ _ _ _), hmono₂ _ _ (hV_in a₂).2,
          le_trans (hd_V_ge a₁) hd_mid_V, hq_le a₁, (hdom_orig v₁).2,
          le_trans (hd_V_ge a₂) hd_mid_V, hq_le a₂, (hdom_orig v₂).2, hpair.1 hpos⟩
  exact hquad_two_zone_step2_engine hHQ₃ B_sup B1 hB_sup hB1 off_sup hoff_sup hwit_sup
    y z hnot hy_sup hz_sup zN_lo zN_hi zS_lo zS_hi hN_le hS_le P_lo P_hi hP_le hdecomp
    d_mid q_pos hd_nn hq_pos hA0_S1 hd_mid_N hsep_d hsep_M1 hsep_Msup hdip


lemma step2_a0_const {T : UltraTree} {M₃ : ℕ}
    {E₃ : (Fin 3 → Fin M₃) → Bool → ShapeEllipseU T}
    {C₁ : ℝ} {isGrow₀ : Bool} (hC₁ : 10 ^ 8 - 1 ≤ C₁)
    (hlex0_3 : IsLexFactor T M₃ (fun x => (E₃ x true).supportFn (0, 1)) 0 1 C₁ isGrow₀)
    (u v x_s : Fin 3 → Fin M₃) (s t : ℕ) (hs : s + 1 < M₃)
    (hu : (u 0).1 = t) (hv : (v 0).1 = t)
    (hsep : if isGrow₀ then t + 2 ≤ s ∧ 1 ≤ t else s + 2 ≤ t ∧ t + 1 < M₃) :
    a0Edge (E₃ u true) (E₃ v true) ≤
      (1 / 10 ^ 14 : T.carrier) *
        a0Edge (E₃ (Function.update x_s 0 ⟨s, by omega⟩) true) (E₃ (Function.update x_s 0 ⟨s + 1, hs⟩) true) := by
  rw [a0Edge_eq_supportFn, a0Edge_eq_supportFn]
  exact isLexFactor_const_slice_sep_le hC₁ hlex0_3 hs hu hv hsep

lemma step2_a0_step {T : UltraTree} {M₃ : ℕ}
    {E₃ : (Fin 3 → Fin M₃) → Bool → ShapeEllipseU T}
    {C₁ : ℝ} {isGrow₀ : Bool} (hC₁ : 10 ^ 8 - 1 ≤ C₁)
    (hlex0_3 : IsLexFactor T M₃ (fun x => (E₃ x true).supportFn (0, 1)) 0 1 C₁ isGrow₀)
    (x_s x_t : Fin 3 → Fin M₃) (s t : ℕ) (hs : s + 1 < M₃) (ht : t + 1 < M₃)
    (hsep : if isGrow₀ then t + 2 ≤ s else s + 2 ≤ t) :
    a0Edge (E₃ (Function.update x_t 0 ⟨t, by omega⟩) true) (E₃ (Function.update x_t 0 ⟨t + 1, ht⟩) true) ≤
      (1 / 10 ^ 14 : T.carrier) *
        a0Edge (E₃ (Function.update x_s 0 ⟨s, by omega⟩) true) (E₃ (Function.update x_s 0 ⟨s + 1, hs⟩) true) := by
  rw [a0Edge_eq_supportFn, a0Edge_eq_supportFn]
  have hpow := isLexFactor_sep_step_pos (by linarith only [hC₁]) hlex0_3 (x₁ := x_s) (x₂ := x_t)
    (t₁ := s) (t₂ := t) (d := 2) (by omega) hs ht hsep
  have hC1_ge : (10 ^ 7 : T.carrier) ≤ ofReal T C₁ := by
    have h := (ofReal_le_iff T).mpr (show (10 ^ 7 : ℝ) ≤ C₁ by linarith only [hC₁]); rwa [map_pow, map_ofNat] at h
  have hC1_sq : (10 ^ 14 : T.carrier) ≤ (ofReal T C₁) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hC1_ge 2
    have h2 : ((10 ^ 7 : T.carrier)) ^ 2 = 10 ^ 14 := by ring
    linarith only [h1, h2]
  have hst_pos : 0 < (E₃ (Function.update x_t 0 ⟨t + 1, ht⟩) true).supportFn (0, 1) -
      (E₃ (Function.update x_t 0 ⟨t, by omega⟩) true).supportFn (0, 1) := by
    simpa [one_mul] using hlex0_3.hstep_pos x_t ⟨t, by omega⟩ ht
  have h14 := le_trans (mul_le_mul_of_nonneg_right hC1_sq hst_pos.le) hpow
  linarith only [h14]

end EllipseOrders
