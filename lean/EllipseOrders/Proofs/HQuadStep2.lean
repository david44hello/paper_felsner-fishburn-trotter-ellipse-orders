module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.HQuadStep2A

@[expose] public section

noncomputable section

namespace EllipseOrders

open Filter UltraTree ShapeEllipseU

set_option maxHeartbeats 600000 in
private lemma hquad_step2_case2a {T : UltraTree} {m_box M₂ M₃ : ℕ}
    {E₂ : (Fin 3 → Fin M₂) → Bool → ShapeEllipseU T}
    {C₁ : ℝ} {emb : Fin 3 → Fin M₃ → Fin M₂}
    (ctx : Step2Ctx T m_box M₂ M₃ E₂ 2 C₁ false false emb) : False := by
  have hm_box := ctx.hm_box
  have hord₂ := ctx.hord₂
  have hC₁ := ctx.hC₁
  have hM₃ := ctx.hM₃
  have hemb := ctx.hemb
  have hHQ₃ := ctx.hHQ₃
  have hmargin_lo := ctx.hmargin_lo
  have hmargin_hi := ctx.hmargin_hi
  have hlex0_3 := ctx.hlex0_3
  have hm25 : 25 ≤ m_box := le_trans mCoreHQ_ge_25 hm_box
  have hm : 1 ≤ m_box := by omega
  set E₃ : (Fin 3 → Fin M₃) → Bool → ShapeEllipseU T := fun x a => E₂ (fun j => emb j (x j)) a
  have hmono₂ : ∀ u v, u ≤ v → (E₂ u true).toSet ⊆ (E₂ v true).toSet := fun u v huv =>
    (hord₂ u v true true).mp ⟨huv, Or.inr rfl⟩
  have hmono₃ : ∀ u v, u ≤ v → (E₃ u true).toSet ⊆ (E₃ v true).toSet := fun u v huv =>
    (hHQ₃.order_emb u v true true).mp ⟨huv, Or.inr rfl⟩
  have hfinish := hquad_step2_finish ctx
  have ha0_const_S3 := fun u v x_s s t hs hu hv (hsep : s + 2 ≤ t ∧ t + 1 < M₃) =>
    step2_a0_const hC₁ hlex0_3 u v x_s s t hs hu hv hsep
  have ha0_step_S3 := fun x_s x_t s t hs ht (hsep : s + 2 ≤ t) =>
    step2_a0_step hC₁ hlex0_3 x_s x_t s t hs ht hsep
  -- `B_sup_int = [9, m+8]² × [14, m+13]` (0-indexed)
  let p : Fin 3 → ℕ := ![9, 9, 14]
  let B_sup : Fin 3 → Fin (m_box + 2) → Fin M₃ := fun j t => ⟨p j - 1 + t.1, by fin_cases j <;> simp [p] <;> omega⟩
  have hB_sup : ∀ j, StrictMono (B_sup j) := fun j a b hab => by simp only [B_sup, Fin.lt_def]; exact Nat.add_lt_add_left hab _
  obtain ⟨_, _, off_sup, hoff_sup, hwit_sup⟩ := hHQ₃.box_cond B_sup hB_sup
  have hc_lt : ∀ j (r : ℕ), r < 25 → p j + off_sup j + r < M₃ := fun j r hr => by
    have := hoff_sup 0; have := hoff_sup 1; have := hoff_sup 2; have := mCoreHQ_ge_25; fin_cases j <;> simp [p] <;> omega
  let c (j : Fin 3) (r : ℕ) (hr : r < 25) : Fin M₃ := ⟨p j + off_sup j + r, hc_lt j r hr⟩
  -- `y = (c 0 0, c 1 1, 1)`, `z = (c 0 5, c 1 0, c 2 0)`, `w = (c 0 5, c 1 4, c 2 0)`
  let y : Fin 3 → Fin M₃ := ![c 0 0 (by omega), c 1 1 (by omega), ⟨1, by omega⟩]
  let z : Fin 3 → Fin M₃ := ![c 0 5 (by omega), c 1 0 (by omega), c 2 0 (by omega)]
  let w : Fin 3 → Fin M₃ := ![c 0 5 (by omega), c 1 4 (by omega), c 2 0 (by omega)]
  let qS : Fin 3 → Fin M₃ := ![c 0 1 (by omega), c 1 1 (by omega), c 2 0 (by omega)]
  let P_lo : Fin 3 → Fin M₃ := ![c 0 3 (by omega), c 1 1 (by omega), ⟨1, by omega⟩]
  let B1 : Fin 3 → Fin (m_box + 2) → Fin M₃ := fun j t =>
    ⟨(qS j).1 - 1 + t.1, by
      fin_cases j <;> simp [qS, c, p] <;> have := hoff_sup 0 <;> have := hoff_sup 1 <;>
        have := hoff_sup 2 <;> have := mCoreHQ_ge_25 <;> omega⟩
  have hB1 : ∀ j, StrictMono (B1 j) := fun j a b hab => by simp only [B1, Fin.lt_def]; exact Nat.add_lt_add_left hab _
  let zN_lo : Fin 3 → Fin m_box := ![⟨off_sup 0 + 5, by have := hoff_sup 0; have := mCoreHQ_ge_25; omega⟩,
    ⟨off_sup 1 + 0, by have := hoff_sup 1; have := mCoreHQ_ge_25; omega⟩,
    ⟨off_sup 2 + 0, by have := hoff_sup 2; have := mCoreHQ_ge_25; omega⟩]
  let zN_hi : Fin 3 → Fin m_box := ![⟨off_sup 0 + 5, by have := hoff_sup 0; have := mCoreHQ_ge_25; omega⟩,
    ⟨off_sup 1 + 4, by have := hoff_sup 1; have := mCoreHQ_ge_25; omega⟩,
    ⟨off_sup 2 + 0, by have := hoff_sup 2; have := mCoreHQ_ge_25; omega⟩]
  let zS_lo : Fin 3 → Fin m_box := fun _ => ⟨0, by omega⟩
  let zS_hi : Fin 3 → Fin m_box := Function.update zS_lo 0 ⟨1, by omega⟩
  let V : Fin 3 → Fin 3 → Fin M₃ := fun j t => match j with
    | 0 => ⟨(c 0 3 (by omega)).1 + t.1, by have := hoff_sup 0; have := mCoreHQ_ge_25; simp [c, p]; omega⟩
    | 1 => ⟨(c 1 1 (by omega)).1 + t.1, by have := hoff_sup 1; have := mCoreHQ_ge_25; simp [c, p]; omega⟩
    | 2 => ⟨1 + t.1, by omega⟩
  have hV : ∀ j, StrictMono (V j) := fun j a b hab => by fin_cases j <;> simp only [V, Fin.lt_def] <;> exact Nat.add_lt_add_left hab _
  have hS1_lo_eq : (fun j => B1 j ⟨(zS_lo j).1 + 1, by omega⟩) = qS := by
    ext j; fin_cases j <;> simp [B1, zS_lo, qS, c, p] <;> omega
  have hS1_hi_eq : (fun j => B1 j ⟨(zS_hi j).1 + 1, by omega⟩) =
      Function.update qS 0 ⟨(c 0 1 (by omega)).1 + 1, by have h := (c 0 2 (by omega)).2; simp only [c] at h ⊢; omega⟩ := by
    ext j; fin_cases j <;> simp [B1, zS_hi, zS_lo, qS, c, p] <;> omega
  have hN_lo_eq : (fun j => B_sup j ⟨(zN_lo j).1 + 1, by omega⟩) = z := by
    ext j; fin_cases j <;> simp [B_sup, zN_lo, z, c, p] <;> omega
  have hN_hi_eq : (fun j => B_sup j ⟨(zN_hi j).1 + 1, by omega⟩) = w := by
    ext j; fin_cases j <;> simp [B_sup, zN_hi, w, c, p] <;> omega
  refine hfinish B_sup B1 hB_sup hB1 off_sup hoff_sup hwit_sup y z
    (fun hle => by have h1 := hle 1; simp [y, z, c, Fin.le_def] at h1)
    (fun j => by fin_cases j <;> simp [y, B_sup, c, p, Fin.le_def] <;> have := mCoreHQ_ge_25 <;> omega)
    ⟨![⟨5, by have := mCoreHQ_ge_25; omega⟩, ⟨0, by have := mCoreHQ_ge_25; omega⟩, ⟨0, by have := mCoreHQ_ge_25; omega⟩],
      fun j => by fin_cases j <;> simp [z, B_sup, c, p, Fin.le_def] <;> omega⟩
    zN_lo zN_hi zS_lo zS_hi
    (fun j => by fin_cases j <;> simp [zN_lo, zN_hi, Fin.le_def])
    (fun j => by fin_cases j <;> simp [zS_lo, zS_hi, Fin.le_def])
    P_lo w (fun j => by fin_cases j <;> simp [P_lo, w, c, p, Fin.le_def] <;> omega)
    (fun φ => by
      rw [hS1_lo_eq, hS1_hi_eq, hN_lo_eq, hN_hi_eq]
      unfold npDiff
      have h1 : (E₃ y true).supportTheta (piU T / 2 + φ) ≤ (E₃ qS true).supportTheta (piU T / 2 + φ) :=
        (subset_iff_supportTheta_le T _ _).mp (hmono₃ _ _ fun j => by fin_cases j <;> simp [y, qS, c, p, Fin.le_def] <;> omega) _
      have h2 : (E₃ (Function.update qS 0 ⟨(c 0 1 (by omega)).1 + 1, by have h := (c 0 2 (by omega)).2; simp only [c] at h ⊢; omega⟩) true).supportTheta (piU T / 2 + φ) ≤
          (E₃ w true).supportTheta (piU T / 2 + φ) :=
        (subset_iff_supportTheta_le T _ _).mp (hmono₃ _ _ fun j => by fin_cases j <;> simp [qS, w, c, p, Fin.le_def] <;> omega) _
      have h3 : (E₃ y true).supportTheta (piU T / 2 + φ) ≤ (E₃ P_lo true).supportTheta (piU T / 2 + φ) :=
        (subset_iff_supportTheta_le T _ _).mp (hmono₃ _ _ fun j => by fin_cases j <;> simp [y, P_lo, c, p, Fin.le_def] <;> omega) _
      linarith)
    (hquad_box_A0_le_3_step hHQ₃ (by linarith) hlex0_3 B1 hB1)
    V hV
    (fun a => by
      constructor
      · intro j; simp [origLoOf, eOrigLo]
        exact (hemb j).monotone (by fin_cases j <;> simp [P_lo, V, Fin.le_def])
      · intro j; by_cases hj : j = 2
        · subst hj; simp only [origHiOf, eOrigHi, Bool.false_eq_true, ↓reduceIte, Function.update_self, Fin.le_def]
          have hlt : V 2 (a 2) < w 2 := by change (V 2 (a 2)).1 < (w 2).1; simp [V, w, c, p]; omega
          exact hemb 2 hlt
        · simp only [origHiOf, eOrigHi, Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hj]
          exact (hemb j).monotone (by fin_cases j <;> (try exact absurd rfl hj) <;> simp [V, w, c, Fin.le_def] <;> omega))
    (by
      rw [hN_lo_eq, hN_hi_eq, hS1_lo_eq, hS1_hi_eq]
      have hq_upd : Function.update qS 0 ⟨(c 0 1 (by omega)).1, by have := (c 0 1 (by omega)).2; exact this⟩ = qS := by
        ext j; fin_cases j <;> simp [qS]
      have hres := ha0_const_S3 z w qS (c 0 1 (by omega)).1 (c 0 5 (by omega)).1
        (by have h := (c 0 2 (by omega)).2; simp only [c] at h ⊢; omega) (by simp [z]) (by simp [w])
        ⟨by simp [c], by have h := (c 0 6 (by omega)).2; simp only [c] at h ⊢; omega⟩
      rwa [hq_upd] at hres)
    (fun a => by
      rw [hS1_lo_eq, hS1_hi_eq]; dsimp only [origLoOf, origHiOf]
      set v := fun j => V j (a j)
      set v_hi : Fin 3 → Fin M₃ := Function.update v 2 ⟨(v 2).1 + 1, by simp [v, V]; omega⟩
      have hle_v : eOrigHi 2 false (fun j => emb j (v j)) (by have := hmargin_hi 2 (v 2); omega) ≤
          fun j => emb j (v_hi j) := fun j => by
        by_cases hj : j = 2
        · subst hj; simp only [origHiOf, eOrigHi, Bool.false_eq_true, ↓reduceIte, Function.update_self, Fin.le_def]
          exact hemb 2 (by change (v 2).1 < (v_hi 2).1; simp [v_hi])
        · simp only [origHiOf, eOrigHi, Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hj, v_hi]; exact le_rfl
      have ha0_le : a0Edge (E₂ (eOrigLo 2 false (fun j => emb j (v j)) (by have := hmargin_lo 2 (v 2); omega)) true)
          (E₂ (eOrigHi 2 false (fun j => emb j (v j)) (by have := hmargin_hi 2 (v 2); omega)) true) ≤ a0Edge (E₃ v true) (E₃ v_hi true) := by
        rw [a0Edge_eq_supportFn, a0Edge_eq_supportFn]
        have h1 := (subset_iff_supportFn_le T _ _).mp (hmono₂ _ _ hle_v) (0, 1)
        change (E₂ _ true).supportFn (0, 1) - (E₂ _ true).supportFn (0, 1) ≤ _
        simp only [origLoOf, eOrigLo, Bool.false_eq_true, ↓reduceIte, E₃]; linarith
      have hq_upd : Function.update qS 0 ⟨(c 0 1 (by omega)).1, (c 0 1 (by omega)).2⟩ = qS := by
        ext j; fin_cases j <;> simp [qS]
      refine le_trans ha0_le ?_
      have hres := ha0_const_S3 v v_hi qS (c 0 1 (by omega)).1 (v 0).1
        (by have h := (c 0 2 (by omega)).2; simp only [c] at h ⊢; omega) rfl (by simp [v_hi])
        ⟨by simp [v, V, c], by have h := (c 0 6 (by omega)).2; simp only [v, V, c] at h ⊢; omega⟩
      rwa [hq_upd] at hres)
    (fun a => by simp [B1, qS, V, c, p]; omega)
    (fun a => by simp [B_sup, V, p]; omega)

set_option maxHeartbeats 600000 in
private lemma hquad_step2_case1a {T : UltraTree} {m_box M₂ M₃ : ℕ}
    {E₂ : (Fin 3 → Fin M₂) → Bool → ShapeEllipseU T}
    {C₁ : ℝ} {emb : Fin 3 → Fin M₃ → Fin M₂}
    (ctx : Step2Ctx T m_box M₂ M₃ E₂ 2 C₁ false true emb) : False := by
  have hm_box := ctx.hm_box
  have hord₂ := ctx.hord₂
  have hC₁ := ctx.hC₁
  have hM₃ := ctx.hM₃
  have hemb := ctx.hemb
  have hHQ₃ := ctx.hHQ₃
  have hmargin_lo := ctx.hmargin_lo
  have hmargin_hi := ctx.hmargin_hi
  have hlex0_3 := ctx.hlex0_3
  have hm25 : 25 ≤ m_box := le_trans mCoreHQ_ge_25 hm_box
  have hm : 1 ≤ m_box := by omega
  set E₃ : (Fin 3 → Fin M₃) → Bool → ShapeEllipseU T := fun x a => E₂ (fun j => emb j (x j)) a
  have hmono₂ : ∀ u v, u ≤ v → (E₂ u true).toSet ⊆ (E₂ v true).toSet := fun u v huv =>
    (hord₂ u v true true).mp ⟨huv, Or.inr rfl⟩
  have hmono₃ : ∀ u v, u ≤ v → (E₃ u true).toSet ⊆ (E₃ v true).toSet := fun u v huv =>
    (hHQ₃.order_emb u v true true).mp ⟨huv, Or.inr rfl⟩
  have hfinish := hquad_step2_finish ctx
  have ha0_const_S3 := fun u v x_s s t hs hu hv (hsep : s + 2 ≤ t ∧ t + 1 < M₃) =>
    step2_a0_const hC₁ hlex0_3 u v x_s s t hs hu hv hsep
  have ha0_step_S3 := fun x_s x_t s t hs ht (hsep : s + 2 ≤ t) =>
    step2_a0_step hC₁ hlex0_3 x_s x_t s t hs ht hsep
  -- `B_sup_int = [5, m+4] × [m+4, 2m+3]²` (0-indexed)
  let p : Fin 3 → ℕ := ![5, m_box + 4, m_box + 4]
  let B_sup : Fin 3 → Fin (m_box + 2) → Fin M₃ := fun j t => ⟨p j - 1 + t.1, by fin_cases j <;> simp [p] <;> omega⟩
  have hB_sup : ∀ j, StrictMono (B_sup j) := fun j a b hab => by simp only [B_sup, Fin.lt_def]; exact Nat.add_lt_add_left hab _
  obtain ⟨_, _, off_sup, hoff_sup, hwit_sup⟩ := hHQ₃.box_cond B_sup hB_sup
  have hc_lt : ∀ j (r : ℕ), r < 25 → p j + off_sup j + r < M₃ := fun j r hr => by
    have := hoff_sup 0; have := hoff_sup 1; have := hoff_sup 2; have := mCoreHQ_ge_25; fin_cases j <;> simp [p] <;> omega
  let c (j : Fin 3) (r : ℕ) (hr : r < 25) : Fin M₃ := ⟨p j + off_sup j + r, hc_lt j r hr⟩
  let y : Fin 3 → Fin M₃ := ![⟨2, by omega⟩, c 1 5 (by omega), c 2 0 (by omega)]
  let u1 : Fin 3 → Fin M₃ := ![c 0 0 (by omega), c 1 5 (by omega), c 2 0 (by omega)]
  let u0 : Fin 3 → Fin M₃ := ![c 0 0 (by omega), c 1 0 (by omega), c 2 0 (by omega)]
  let z : Fin 3 → Fin M₃ := ![c 0 3 (by omega), c 1 4 (by omega), ⟨3 * m_box + 9, by omega⟩]
  let B1 : Fin 3 → Fin (m_box + 2) → Fin M₃ := fun j t =>
    ⟨(y j).1 - 1 + t.1, by
      fin_cases j <;> simp [y, c, p] <;> have := hoff_sup 1 <;> have := hoff_sup 2 <;>
        have := mCoreHQ_ge_25 <;> omega⟩
  have hB1 : ∀ j, StrictMono (B1 j) := fun j a b hab => by simp only [B1, Fin.lt_def]; exact Nat.add_lt_add_left hab _
  let zN_lo : Fin 3 → Fin m_box := ![⟨off_sup 0, by have := hoff_sup 0; have := mCoreHQ_ge_25; omega⟩,
    ⟨off_sup 1, by have := hoff_sup 1; have := mCoreHQ_ge_25; omega⟩,
    ⟨off_sup 2, by have := hoff_sup 2; have := mCoreHQ_ge_25; omega⟩]
  let zN_hi : Fin 3 → Fin m_box := ![⟨off_sup 0, by have := hoff_sup 0; have := mCoreHQ_ge_25; omega⟩,
    ⟨off_sup 1 + 5, by have := hoff_sup 1; have := mCoreHQ_ge_25; omega⟩,
    ⟨off_sup 2, by have := hoff_sup 2; have := mCoreHQ_ge_25; omega⟩]
  let zS_lo : Fin 3 → Fin m_box := fun _ => ⟨0, by omega⟩
  let zS_hi : Fin 3 → Fin m_box := Function.update zS_lo 0 ⟨1, by omega⟩
  let V : Fin 3 → Fin 3 → Fin M₃ := fun j t => match j with
    | 0 => ⟨(c 0 0 (by omega)).1 + t.1, by have := hoff_sup 0; have := mCoreHQ_ge_25; simp [c, p]; omega⟩
    | 1 => ⟨(c 1 0 (by omega)).1 + t.1, by have := hoff_sup 1; have := mCoreHQ_ge_25; simp [c, p]; omega⟩
    | 2 => ⟨3 * m_box + 7 + t.1, by omega⟩
  have hV : ∀ j, StrictMono (V j) := fun j a b hab => by fin_cases j <;> simp only [V, Fin.lt_def] <;> exact Nat.add_lt_add_left hab _
  have hS1_lo_eq : (fun j => B1 j ⟨(zS_lo j).1 + 1, by omega⟩) = y := by
    ext j; fin_cases j <;> simp [B1, zS_lo, y, c, p] <;> omega
  have hS1_hi_eq : (fun j => B1 j ⟨(zS_hi j).1 + 1, by omega⟩) =
      Function.update y 0 ⟨3, by omega⟩ := by
    ext j; fin_cases j <;> simp [B1, zS_hi, zS_lo, y, c, p] <;> omega
  have hN_lo_eq : (fun j => B_sup j ⟨(zN_lo j).1 + 1, by omega⟩) = u0 := by
    ext j; fin_cases j <;> simp [B_sup, zN_lo, u0, c, p] <;> omega
  have hN_hi_eq : (fun j => B_sup j ⟨(zN_hi j).1 + 1, by omega⟩) = u1 := by
    ext j; fin_cases j <;> simp [B_sup, zN_hi, u1, c, p] <;> omega
  refine hfinish B_sup B1 hB_sup hB1 off_sup hoff_sup hwit_sup y z
    (fun hle => by have h1 := hle 1; simp [y, z, c, Fin.le_def] at h1)
    (fun j => by fin_cases j <;> simp [y, B_sup, c, p, Fin.le_def] <;> have := mCoreHQ_ge_25 <;> omega)
    ⟨![⟨3, by have := mCoreHQ_ge_25; omega⟩, ⟨4, by have := mCoreHQ_ge_25; omega⟩, ⟨0, by have := mCoreHQ_ge_25; omega⟩],
      fun j => by fin_cases j <;> simp [z, B_sup, c, p, Fin.le_def] <;> have := hoff_sup 2 <;> have := mCoreHQ_ge_25 <;> omega⟩
    zN_lo zN_hi zS_lo zS_hi
    (fun j => by fin_cases j <;> simp [zN_lo, zN_hi, Fin.le_def])
    (fun j => by fin_cases j <;> simp [zS_lo, zS_hi, Fin.le_def])
    u0 z (fun j => by fin_cases j <;> simp [u0, z, c, p, Fin.le_def] <;> have := hoff_sup 2 <;> have := mCoreHQ_ge_25 <;> omega)
    (fun φ => by
      rw [hS1_lo_eq, hS1_hi_eq, hN_lo_eq, hN_hi_eq]
      unfold npDiff
      have h1 : (E₃ (Function.update y 0 ⟨3, by omega⟩) true).supportTheta (piU T / 2 + φ) ≤
          (E₃ u1 true).supportTheta (piU T / 2 + φ) :=
        (subset_iff_supportTheta_le T _ _).mp (hmono₃ _ _ fun j => by fin_cases j <;> simp [y, u1, c, p, Fin.le_def] <;> omega) _
      have h2 : (E₃ y true).supportTheta (piU T / 2 + φ) ≤ (E₃ (Function.update y 0 ⟨3, by omega⟩) true).supportTheta (piU T / 2 + φ) :=
        (subset_iff_supportTheta_le T _ _).mp (hmono₃ _ _ fun j => by fin_cases j <;> simp [y, Fin.le_def]) _
      have h3 : (E₃ u0 true).supportTheta (piU T / 2 + φ) ≤ (E₃ z true).supportTheta (piU T / 2 + φ) :=
        (subset_iff_supportTheta_le T _ _).mp (hmono₃ _ _ fun j => by fin_cases j <;> simp [u0, z, c, p, Fin.le_def] <;> have := hoff_sup 2 <;> have := mCoreHQ_ge_25 <;> omega) _
      linarith)
    (hquad_box_A0_le_3_step hHQ₃ (by linarith) hlex0_3 B1 hB1)
    V hV
    (fun a => by
      constructor
      · intro j; by_cases hj : j = 2
        · subst hj; simp only [origLoOf, eOrigLo, ↓reduceIte, Function.update_self, Fin.le_def]
          have hlt : u0 2 < V 2 (a 2) := by
            have := hoff_sup 2; have := mCoreHQ_ge_25; change (u0 2).1 < (V 2 (a 2)).1; simp [u0, V, c, p]; omega
          have hlt' : (emb 2 (u0 2)).1 < (emb 2 (V 2 (a 2))).1 := hemb 2 hlt; omega
        · simp only [origLoOf, eOrigLo, ↓reduceIte, Function.update_of_ne hj]
          exact (hemb j).monotone (by fin_cases j <;> (try exact absurd rfl hj) <;> simp [u0, V, c, Fin.le_def])
      · intro j; simp [origHiOf, eOrigHi]
        exact (hemb j).monotone (by fin_cases j <;> simp [V, z, c, Fin.le_def] <;> omega))
    (by
      rw [hN_lo_eq, hN_hi_eq, hS1_lo_eq, hS1_hi_eq]
      have hy_upd : Function.update y 0 ⟨2, by omega⟩ = y := by ext j; fin_cases j <;> simp [y]
      have hres := ha0_const_S3 u0 u1 y 2 (c 0 0 (by omega)).1 (by omega) (by simp [u0]) (by simp [u1])
        ⟨by simp [c, p]; omega, by have h := (c 0 1 (by omega)).2; simp only [c] at h ⊢; omega⟩
      rwa [hy_upd] at hres)
    (fun a => by
      rw [hS1_lo_eq, hS1_hi_eq]; dsimp only [origLoOf, origHiOf]
      set v := fun j => V j (a j)
      set v_lo : Fin 3 → Fin M₃ := Function.update v 2 ⟨(v 2).1 - 1, by simp [v, V]; omega⟩
      have hle_v : (fun j => emb j (v_lo j)) ≤ eOrigLo 2 true (fun j => emb j (v j)) (by have := hmargin_lo 2 (v 2); omega) := fun j => by
        by_cases hj : j = 2
        · subst hj; simp only [origLoOf, eOrigLo, ↓reduceIte, Function.update_self, Fin.le_def]
          have hlt : (emb 2 (v_lo 2)).1 < (emb 2 (v 2)).1 := hemb 2 (by change (v_lo 2).1 < (v 2).1; simp [v_lo, v, V]); omega
        · simp only [origLoOf, eOrigLo, ↓reduceIte, Function.update_of_ne hj, v_lo]; exact le_rfl
      have ha0_le : a0Edge (E₂ (eOrigLo 2 true (fun j => emb j (v j)) (by have := hmargin_lo 2 (v 2); omega)) true)
          (E₂ (eOrigHi 2 true (fun j => emb j (v j)) (by have := hmargin_hi 2 (v 2); omega)) true) ≤ a0Edge (E₃ v_lo true) (E₃ v true) := by
        rw [a0Edge_eq_supportFn, a0Edge_eq_supportFn]
        have h1 := (subset_iff_supportFn_le T _ _).mp (hmono₂ _ _ hle_v) (0, 1)
        change (E₂ _ true).supportFn (0, 1) - (E₂ _ true).supportFn (0, 1) ≤ _
        simp only [origHiOf, eOrigHi, ↓reduceIte, E₃]; linarith
      have hy_upd : Function.update y 0 ⟨2, by omega⟩ = y := by ext j; fin_cases j <;> simp [y]
      refine le_trans ha0_le ?_
      have hres := ha0_const_S3 v_lo v y 2 (v 0).1 (by omega) (by simp [v_lo]) rfl
        ⟨by simp [v, V, c, p]; omega, by have h := (c 0 3 (by omega)).2; simp only [v, V, c] at h ⊢; omega⟩
      rwa [hy_upd] at hres)
    (fun a => by simp [B1, y, V, c, p]; have := hoff_sup 2; have := mCoreHQ_ge_25; omega)
    (fun a => by simp [B_sup, V, p]; omega)

set_option maxHeartbeats 600000 in
private lemma hquad_step2_case1b {T : UltraTree} {m_box M₂ M₃ : ℕ}
    {E₂ : (Fin 3 → Fin M₂) → Bool → ShapeEllipseU T}
    {C₁ : ℝ} {emb : Fin 3 → Fin M₃ → Fin M₂}
    (ctx : Step2Ctx T m_box M₂ M₃ E₂ 2 C₁ true false emb) : False := by
  have hm_box := ctx.hm_box
  have hord₂ := ctx.hord₂
  have hC₁ := ctx.hC₁
  have hM₃ := ctx.hM₃
  have hemb := ctx.hemb
  have hHQ₃ := ctx.hHQ₃
  have hmargin_lo := ctx.hmargin_lo
  have hmargin_hi := ctx.hmargin_hi
  have hlex0_3 := ctx.hlex0_3
  have hm25 : 25 ≤ m_box := le_trans mCoreHQ_ge_25 hm_box
  have hm : 1 ≤ m_box := by omega
  set E₃ : (Fin 3 → Fin M₃) → Bool → ShapeEllipseU T := fun x a => E₂ (fun j => emb j (x j)) a
  have hmono₂ : ∀ u v, u ≤ v → (E₂ u true).toSet ⊆ (E₂ v true).toSet := fun u v huv =>
    (hord₂ u v true true).mp ⟨huv, Or.inr rfl⟩
  have hmono₃ : ∀ u v, u ≤ v → (E₃ u true).toSet ⊆ (E₃ v true).toSet := fun u v huv =>
    (hHQ₃.order_emb u v true true).mp ⟨huv, Or.inr rfl⟩
  have hfinish := hquad_step2_finish ctx
  have ha0_const_S3 := fun u v x_s s t hs hu hv (hsep : t + 2 ≤ s ∧ 1 ≤ t) =>
    step2_a0_const hC₁ hlex0_3 u v x_s s t hs hu hv hsep
  have ha0_step_S3 := fun x_s x_t s t hs ht (hsep : t + 2 ≤ s) =>
    step2_a0_step hC₁ hlex0_3 x_s x_t s t hs ht hsep
  -- `B_sup_int = [m+9, 2m+8]³` (0-indexed)
  let p : Fin 3 → ℕ := ![m_box + 9, m_box + 9, m_box + 9]
  let B_sup : Fin 3 → Fin (m_box + 2) → Fin M₃ := fun j t => ⟨p j - 1 + t.1, by fin_cases j <;> simp [p] <;> omega⟩
  have hB_sup : ∀ j, StrictMono (B_sup j) := fun j a b hab => by simp only [B_sup, Fin.lt_def]; exact Nat.add_lt_add_left hab _
  obtain ⟨_, _, off_sup, hoff_sup, hwit_sup⟩ := hHQ₃.box_cond B_sup hB_sup
  have hc_lt : ∀ j (r : ℕ), r < 25 → p j + off_sup j + r < M₃ := fun j r hr => by
    have := hoff_sup 0; have := hoff_sup 1; have := hoff_sup 2; have := mCoreHQ_ge_25; fin_cases j <;> simp [p] <;> omega
  let c (j : Fin 3) (r : ℕ) (hr : r < 25) : Fin M₃ := ⟨p j + off_sup j + r, hc_lt j r hr⟩
  let y : Fin 3 → Fin M₃ := ![c 0 0 (by omega), c 1 1 (by omega), ⟨1, by omega⟩]
  let u1 : Fin 3 → Fin M₃ := ![c 0 3 (by omega), c 1 5 (by omega), c 2 24 (by omega)]
  let u0 : Fin 3 → Fin M₃ := ![c 0 3 (by omega), c 1 0 (by omega), c 2 24 (by omega)]
  let z : Fin 3 → Fin M₃ := ![⟨2 * m_box + 13, by omega⟩, c 1 0 (by omega), c 2 24 (by omega)]
  -- `B1_int = [m+14, 2m+13] × [c 1 0 - m + 1, c 1 0] × [c 2 24 - m + 1, c 2 24]`
  let B1 : Fin 3 → Fin (m_box + 2) → Fin M₃ := fun j t =>
    ⟨(z j).1 - m_box + t.1, by
      fin_cases j <;> simp [z, c, p] <;> have := hoff_sup 1 <;> have := hoff_sup 2 <;>
        have := mCoreHQ_ge_25 <;> omega⟩
  have hB1 : ∀ j, StrictMono (B1 j) := fun j a b hab => by simp only [B1, Fin.lt_def]; exact Nat.add_lt_add_left hab _
  let zN_lo : Fin 3 → Fin m_box := ![⟨off_sup 0 + 3, by have := hoff_sup 0; have := mCoreHQ_ge_25; omega⟩,
    ⟨off_sup 1, by have := hoff_sup 1; have := mCoreHQ_ge_25; omega⟩,
    ⟨off_sup 2 + 24, by have := hoff_sup 2; have := mCoreHQ_ge_25; omega⟩]
  let zN_hi : Fin 3 → Fin m_box := ![⟨off_sup 0 + 3, by have := hoff_sup 0; have := mCoreHQ_ge_25; omega⟩,
    ⟨off_sup 1 + 5, by have := hoff_sup 1; have := mCoreHQ_ge_25; omega⟩,
    ⟨off_sup 2 + 24, by have := hoff_sup 2; have := mCoreHQ_ge_25; omega⟩]
  let top_i : Fin 3 → Fin m_box := fun _ => ⟨m_box - 1, by omega⟩
  let zS_lo : Fin 3 → Fin m_box := Function.update top_i 0 ⟨m_box - 2, by omega⟩
  let zS_hi : Fin 3 → Fin m_box := top_i
  let V : Fin 3 → Fin 3 → Fin M₃ := fun j t => match j with
    | 0 => ⟨(c 0 0 (by omega)).1 + t.1, by have := hoff_sup 0; have := mCoreHQ_ge_25; simp [c, p]; omega⟩
    | 1 => ⟨(c 1 1 (by omega)).1 + t.1, by have := hoff_sup 1; have := mCoreHQ_ge_25; simp [c, p]; omega⟩
    | 2 => ⟨1 + t.1, by omega⟩
  have hV : ∀ j, StrictMono (V j) := fun j a b hab => by fin_cases j <;> simp only [V, Fin.lt_def] <;> exact Nat.add_lt_add_left hab _
  have hS1_hi_eq : (fun j => B1 j ⟨(zS_hi j).1 + 1, by omega⟩) = z := by
    ext j; fin_cases j <;> simp [B1, zS_hi, top_i, z, c, p] <;> omega
  have hS1_lo_eq : (fun j => B1 j ⟨(zS_lo j).1 + 1, by omega⟩) =
      Function.update z 0 ⟨2 * m_box + 12, by omega⟩ := by
    ext j; fin_cases j <;> simp [B1, zS_lo, top_i, z, c, p] <;> omega
  have hN_lo_eq : (fun j => B_sup j ⟨(zN_lo j).1 + 1, by omega⟩) = u0 := by
    ext j; fin_cases j <;> simp [B_sup, zN_lo, u0, c, p] <;> omega
  have hN_hi_eq : (fun j => B_sup j ⟨(zN_hi j).1 + 1, by omega⟩) = u1 := by
    ext j; fin_cases j <;> simp [B_sup, zN_hi, u1, c, p] <;> omega
  refine hfinish B_sup B1 hB_sup hB1 off_sup hoff_sup hwit_sup y z
    (fun hle => by have h1 := hle 1; simp [y, z, c, Fin.le_def] at h1)
    (fun j => by fin_cases j <;> simp [y, B_sup, c, p, Fin.le_def] <;> have := mCoreHQ_ge_25 <;> omega)
    ⟨![⟨3, by have := mCoreHQ_ge_25; omega⟩, ⟨0, by have := mCoreHQ_ge_25; omega⟩, ⟨24, by have := mCoreHQ_ge_25; omega⟩],
      fun j => by fin_cases j <;> simp [z, B_sup, c, p, Fin.le_def] <;> have := hoff_sup 0 <;> have := mCoreHQ_ge_25 <;> omega⟩
    zN_lo zN_hi zS_lo zS_hi
    (fun j => by fin_cases j <;> simp [zN_lo, zN_hi, Fin.le_def])
    (fun j => by fin_cases j <;> simp [zS_lo, zS_hi, top_i, Fin.le_def]; omega)
    y u1 (fun j => by fin_cases j <;> simp [y, u1, c, p, Fin.le_def] <;> omega)
    (fun φ => by
      rw [hS1_lo_eq, hS1_hi_eq, hN_lo_eq, hN_hi_eq]
      unfold npDiff
      have h1 : (E₃ u0 true).supportTheta (piU T / 2 + φ) ≤
          (E₃ (Function.update z 0 ⟨2 * m_box + 12, by omega⟩) true).supportTheta (piU T / 2 + φ) :=
        (subset_iff_supportTheta_le T _ _).mp (hmono₃ _ _ fun j => by
          fin_cases j <;> simp [u0, z, c, p, Fin.le_def] <;> have := hoff_sup 0 <;> have := mCoreHQ_ge_25 <;> omega) _
      have h2 : (E₃ (Function.update z 0 ⟨2 * m_box + 12, by omega⟩) true).supportTheta (piU T / 2 + φ) ≤
          (E₃ z true).supportTheta (piU T / 2 + φ) :=
        (subset_iff_supportTheta_le T _ _).mp (hmono₃ _ _ fun j => by fin_cases j <;> simp [z, Fin.le_def]) _
      have h3 : (E₃ y true).supportTheta (piU T / 2 + φ) ≤ (E₃ u1 true).supportTheta (piU T / 2 + φ) :=
        (subset_iff_supportTheta_le T _ _).mp (hmono₃ _ _ fun j => by fin_cases j <;> simp [y, u1, c, p, Fin.le_def] <;> omega) _
      linarith)
    (hquad_box_A0_le_3_step hHQ₃ (by linarith) hlex0_3 B1 hB1)
    V hV
    (fun a => by
      constructor
      · intro j; simp [origLoOf, eOrigLo]; exact (hemb j).monotone (by fin_cases j <;> simp [y, V, Fin.le_def])
      · intro j; by_cases hj : j = 2
        · subst hj; simp only [origHiOf, eOrigHi, Bool.false_eq_true, ↓reduceIte, Function.update_self, Fin.le_def]
          exact hemb 2 (by change (V 2 (a 2)).1 < (u1 2).1; simp [V, u1, c, p]; omega)
        · simp only [origHiOf, eOrigHi, Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hj]
          exact (hemb j).monotone (by fin_cases j <;> (try exact absurd rfl hj) <;> simp [V, u1, c, Fin.le_def] <;> omega))
    (by
      rw [hN_lo_eq, hN_hi_eq, hS1_lo_eq, hS1_hi_eq]
      have hz_upd : Function.update z 0 ⟨2 * m_box + 12 + 1, by omega⟩ = z := by ext j; fin_cases j <;> simp [z]
      have hres := ha0_const_S3 u0 u1 z (2 * m_box + 12) (c 0 3 (by omega)).1 (by omega) (by simp [u0]) (by simp [u1])
        ⟨by have := hoff_sup 0; have := mCoreHQ_ge_25; simp [c, p]; omega, by simp [c, p]⟩
      rwa [hz_upd] at hres)
    (fun a => by
      rw [hS1_lo_eq, hS1_hi_eq]; dsimp only [origLoOf, origHiOf]
      set v := fun j => V j (a j)
      set v_hi : Fin 3 → Fin M₃ := Function.update v 2 ⟨(v 2).1 + 1, by simp [v, V]; omega⟩
      have hle_v : eOrigHi 2 false (fun j => emb j (v j)) (by have := hmargin_hi 2 (v 2); omega) ≤
          fun j => emb j (v_hi j) := fun j => by
        by_cases hj : j = 2
        · subst hj; simp only [origHiOf, eOrigHi, Bool.false_eq_true, ↓reduceIte, Function.update_self, Fin.le_def]; exact hemb 2 (by change (v 2).1 < (v_hi 2).1; simp [v_hi])
        · simp only [origHiOf, eOrigHi, Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hj, v_hi]; exact le_rfl
      have ha0_le : a0Edge (E₂ (eOrigLo 2 false (fun j => emb j (v j)) (by have := hmargin_lo 2 (v 2); omega)) true)
          (E₂ (eOrigHi 2 false (fun j => emb j (v j)) (by have := hmargin_hi 2 (v 2); omega)) true) ≤ a0Edge (E₃ v true) (E₃ v_hi true) := by
        rw [a0Edge_eq_supportFn, a0Edge_eq_supportFn]
        have h1 := (subset_iff_supportFn_le T _ _).mp (hmono₂ _ _ hle_v) (0, 1)
        change (E₂ _ true).supportFn (0, 1) - (E₂ _ true).supportFn (0, 1) ≤ _
        simp only [origLoOf, eOrigLo, Bool.false_eq_true, ↓reduceIte, E₃]; linarith
      have hz_upd : Function.update z 0 ⟨2 * m_box + 12 + 1, by omega⟩ = z := by ext j; fin_cases j <;> simp [z]
      refine le_trans ha0_le ?_
      have hres := ha0_const_S3 v v_hi z (2 * m_box + 12) (v 0).1 (by omega) rfl (by simp [v_hi])
        ⟨by have := hoff_sup 0; have := mCoreHQ_ge_25; simp [v, V, c, p]; omega, by simp [v, V, c, p]; omega⟩
      rwa [hz_upd] at hres)
    (fun a => by simp [B1, z, V, c, p]; omega)
    (fun a => by simp [B_sup, V, p]; omega)

set_option maxHeartbeats 600000 in
private lemma hquad_step2_case2b {T : UltraTree} {m_box M₂ M₃ : ℕ}
    {E₂ : (Fin 3 → Fin M₂) → Bool → ShapeEllipseU T}
    {C₁ : ℝ} {emb : Fin 3 → Fin M₃ → Fin M₂}
    (ctx : Step2Ctx T m_box M₂ M₃ E₂ 2 C₁ true true emb) : False := by
  have hm_box := ctx.hm_box
  have hord₂ := ctx.hord₂
  have hC₁ := ctx.hC₁
  have hM₃ := ctx.hM₃
  have hemb := ctx.hemb
  have hHQ₃ := ctx.hHQ₃
  have hmargin_lo := ctx.hmargin_lo
  have hmargin_hi := ctx.hmargin_hi
  have hlex0_3 := ctx.hlex0_3
  have hm25 : 25 ≤ m_box := le_trans mCoreHQ_ge_25 hm_box
  have hm : 1 ≤ m_box := by omega
  set E₃ : (Fin 3 → Fin M₃) → Bool → ShapeEllipseU T := fun x a => E₂ (fun j => emb j (x j)) a
  have hmono₂ : ∀ u v, u ≤ v → (E₂ u true).toSet ⊆ (E₂ v true).toSet := fun u v huv =>
    (hord₂ u v true true).mp ⟨huv, Or.inr rfl⟩
  have hmono₃ : ∀ u v, u ≤ v → (E₃ u true).toSet ⊆ (E₃ v true).toSet := fun u v huv =>
    (hHQ₃.order_emb u v true true).mp ⟨huv, Or.inr rfl⟩
  have hfinish := hquad_step2_finish ctx
  have ha0_const_S3 := fun u v x_s s t hs hu hv (hsep : t + 2 ≤ s ∧ 1 ≤ t) =>
    step2_a0_const hC₁ hlex0_3 u v x_s s t hs hu hv hsep
  have ha0_step_S3 := fun x_s x_t s t hs ht (hsep : t + 2 ≤ s) =>
    step2_a0_step hC₁ hlex0_3 x_s x_t s t hs ht hsep
  -- `B_sup_int = [m+9, 2m+8]³` (0-indexed)
  let p : Fin 3 → ℕ := ![m_box + 9, m_box + 9, m_box + 9]
  let B_sup : Fin 3 → Fin (m_box + 2) → Fin M₃ := fun j t => ⟨p j - 1 + t.1, by fin_cases j <;> simp [p] <;> omega⟩
  have hB_sup : ∀ j, StrictMono (B_sup j) := fun j a b hab => by simp only [B_sup, Fin.lt_def]; exact Nat.add_lt_add_left hab _
  obtain ⟨_, _, off_sup, hoff_sup, hwit_sup⟩ := hHQ₃.box_cond B_sup hB_sup
  have hc_lt : ∀ j (r : ℕ), r < 25 → p j + off_sup j + r < M₃ := fun j r hr => by
    have := hoff_sup 0; have := hoff_sup 1; have := hoff_sup 2; have := mCoreHQ_ge_25; fin_cases j <;> simp [p] <;> omega
  let c (j : Fin 3) (r : ℕ) (hr : r < 25) : Fin M₃ := ⟨p j + off_sup j + r, hc_lt j r hr⟩
  let m0 : Fin 3 → Fin M₃ := ![c 0 0 (by omega), c 1 0 (by omega), c 2 0 (by omega)]
  let y : Fin 3 → Fin M₃ := ![c 0 0 (by omega), c 1 4 (by omega), c 2 0 (by omega)]
  let z' : Fin 3 → Fin M₃ := ![c 0 5 (by omega), c 1 3 (by omega), c 2 0 (by omega)]
  let z : Fin 3 → Fin M₃ := ![c 0 5 (by omega), c 1 3 (by omega), ⟨2 * m_box + 15, by omega⟩]
  let P_hi : Fin 3 → Fin M₃ := ![c 0 2 (by omega), c 1 3 (by omega), ⟨2 * m_box + 15, by omega⟩]
  let B1 : Fin 3 → Fin (m_box + 2) → Fin M₃ := fun j t =>
    ⟨(z' j).1 - m_box + t.1, by
      fin_cases j <;> simp [z', c, p] <;> have := hoff_sup 0 <;> have := hoff_sup 1 <;>
        have := hoff_sup 2 <;> have := mCoreHQ_ge_25 <;> omega⟩
  have hB1 : ∀ j, StrictMono (B1 j) := fun j a b hab => by simp only [B1, Fin.lt_def]; exact Nat.add_lt_add_left hab _
  let zN_lo : Fin 3 → Fin m_box := ![⟨off_sup 0, by have := hoff_sup 0; have := mCoreHQ_ge_25; omega⟩,
    ⟨off_sup 1, by have := hoff_sup 1; have := mCoreHQ_ge_25; omega⟩,
    ⟨off_sup 2, by have := hoff_sup 2; have := mCoreHQ_ge_25; omega⟩]
  let zN_hi : Fin 3 → Fin m_box := ![⟨off_sup 0, by have := hoff_sup 0; have := mCoreHQ_ge_25; omega⟩,
    ⟨off_sup 1 + 4, by have := hoff_sup 1; have := mCoreHQ_ge_25; omega⟩,
    ⟨off_sup 2, by have := hoff_sup 2; have := mCoreHQ_ge_25; omega⟩]
  let top_i : Fin 3 → Fin m_box := fun _ => ⟨m_box - 1, by omega⟩
  let zS_lo : Fin 3 → Fin m_box := Function.update top_i 0 ⟨m_box - 2, by omega⟩
  let zS_hi : Fin 3 → Fin m_box := top_i
  let V : Fin 3 → Fin 3 → Fin M₃ := fun j t => match j with
    | 0 => ⟨(c 0 0 (by omega)).1 + t.1, by have := hoff_sup 0; have := mCoreHQ_ge_25; simp [c, p]; omega⟩
    | 1 => ⟨(c 1 0 (by omega)).1 + t.1, by have := hoff_sup 1; have := mCoreHQ_ge_25; simp [c, p]; omega⟩
    | 2 => ⟨2 * m_box + 13 + t.1, by omega⟩
  have hV : ∀ j, StrictMono (V j) := fun j a b hab => by fin_cases j <;> simp only [V, Fin.lt_def] <;> exact Nat.add_lt_add_left hab _
  have hS1_hi_eq : (fun j => B1 j ⟨(zS_hi j).1 + 1, by omega⟩) = z' := by
    ext j; fin_cases j <;> simp [B1, zS_hi, top_i, z', c, p] <;> omega
  have hS1_lo_eq : (fun j => B1 j ⟨(zS_lo j).1 + 1, by omega⟩) =
      Function.update z' 0 ⟨(c 0 4 (by omega)).1, (c 0 4 (by omega)).2⟩ := by
    ext j; fin_cases j <;> simp [B1, zS_lo, top_i, z', c, p] <;> omega
  have hN_lo_eq : (fun j => B_sup j ⟨(zN_lo j).1 + 1, by omega⟩) = m0 := by
    ext j; fin_cases j <;> simp [B_sup, zN_lo, m0, c, p] <;> omega
  have hN_hi_eq : (fun j => B_sup j ⟨(zN_hi j).1 + 1, by omega⟩) = y := by
    ext j; fin_cases j <;> simp [B_sup, zN_hi, y, c, p] <;> omega
  refine hfinish B_sup B1 hB_sup hB1 off_sup hoff_sup hwit_sup y z
    (fun hle => by have h1 := hle 1; simp [y, z, c, Fin.le_def] at h1)
    (fun j => by fin_cases j <;> simp [y, B_sup, c, p, Fin.le_def] <;> have := mCoreHQ_ge_25 <;> omega)
    ⟨![⟨5, by have := mCoreHQ_ge_25; omega⟩, ⟨3, by have := mCoreHQ_ge_25; omega⟩, ⟨0, by have := mCoreHQ_ge_25; omega⟩],
      fun j => by fin_cases j <;> simp [z, B_sup, c, p, Fin.le_def] <;> have := hoff_sup 2 <;> have := mCoreHQ_ge_25 <;> omega⟩
    zN_lo zN_hi zS_lo zS_hi
    (fun j => by fin_cases j <;> simp [zN_lo, zN_hi, Fin.le_def])
    (fun j => by fin_cases j <;> simp [zS_lo, zS_hi, top_i, Fin.le_def]; omega)
    m0 P_hi (fun j => by fin_cases j <;> simp [m0, P_hi, c, p, Fin.le_def] <;> have := hoff_sup 2 <;> have := mCoreHQ_ge_25 <;> omega)
    (fun φ => by
      rw [hS1_lo_eq, hS1_hi_eq, hN_lo_eq, hN_hi_eq]
      unfold npDiff
      have h1 : (E₃ m0 true).supportTheta (piU T / 2 + φ) ≤
          (E₃ (Function.update z' 0 ⟨(c 0 4 (by omega)).1, (c 0 4 (by omega)).2⟩) true).supportTheta (piU T / 2 + φ) :=
        (subset_iff_supportTheta_le T _ _).mp (hmono₃ _ _ fun j => by fin_cases j <;> simp [m0, z', c, Fin.le_def] <;> omega) _
      have h2 : (E₃ z' true).supportTheta (piU T / 2 + φ) ≤ (E₃ z true).supportTheta (piU T / 2 + φ) :=
        (subset_iff_supportTheta_le T _ _).mp (hmono₃ _ _ fun j => by fin_cases j <;> simp [z', z, c, p, Fin.le_def] <;> have := hoff_sup 2 <;> have := mCoreHQ_ge_25 <;> omega) _
      have h3 : (E₃ P_hi true).supportTheta (piU T / 2 + φ) ≤ (E₃ z true).supportTheta (piU T / 2 + φ) :=
        (subset_iff_supportTheta_le T _ _).mp (hmono₃ _ _ fun j => by fin_cases j <;> simp [P_hi, z, c, Fin.le_def] <;> omega) _
      linarith)
    (hquad_box_A0_le_3_step hHQ₃ (by linarith) hlex0_3 B1 hB1)
    V hV
    (fun a => by
      constructor
      · intro j; by_cases hj : j = 2
        · subst hj; simp only [origLoOf, eOrigLo, ↓reduceIte, Function.update_self, Fin.le_def]
          have hlt : (emb 2 (m0 2)).1 < (emb 2 (V 2 (a 2))).1 := hemb 2 (by have := hoff_sup 2; have := mCoreHQ_ge_25; change (m0 2).1 < (V 2 (a 2)).1; simp [m0, V, c, p]; omega); omega
        · simp only [origLoOf, eOrigLo, ↓reduceIte, Function.update_of_ne hj]
          exact (hemb j).monotone (by fin_cases j <;> (try exact absurd rfl hj) <;> simp [m0, V, c, Fin.le_def])
      · intro j; simp [origHiOf, eOrigHi]; exact (hemb j).monotone (by fin_cases j <;> simp [V, P_hi, c, Fin.le_def] <;> omega))
    (by
      rw [hN_lo_eq, hN_hi_eq, hS1_lo_eq, hS1_hi_eq]
      have hz_upd : Function.update z' 0 ⟨(c 0 4 (by omega)).1 + 1, by have h := (c 0 5 (by omega)).2; simp only [c] at h ⊢; omega⟩ = z' := by
        ext j; fin_cases j <;> simp [z', c]
      have hres := ha0_const_S3 m0 y z' (c 0 4 (by omega)).1 (c 0 0 (by omega)).1
        (by have h := (c 0 5 (by omega)).2; simp only [c] at h ⊢; omega) (by simp [m0]) (by simp [y])
        ⟨by simp [c], by simp [c, p]; omega⟩
      rwa [hz_upd] at hres)
    (fun a => by
      rw [hS1_lo_eq, hS1_hi_eq]; dsimp only [origLoOf, origHiOf]
      set v := fun j => V j (a j)
      set v_lo : Fin 3 → Fin M₃ := Function.update v 2 ⟨(v 2).1 - 1, by simp [v, V]; omega⟩
      have hle_v : (fun j => emb j (v_lo j)) ≤ eOrigLo 2 true (fun j => emb j (v j)) (by have := hmargin_lo 2 (v 2); omega) := fun j => by
        by_cases hj : j = 2
        · subst hj; simp only [origLoOf, eOrigLo, ↓reduceIte, Function.update_self, Fin.le_def]
          have hlt : (emb 2 (v_lo 2)).1 < (emb 2 (v 2)).1 := hemb 2 (by change (v_lo 2).1 < (v 2).1; simp [v_lo, v, V]); omega
        · simp only [origLoOf, eOrigLo, ↓reduceIte, Function.update_of_ne hj, v_lo]; exact le_rfl
      have ha0_le : a0Edge (E₂ (eOrigLo 2 true (fun j => emb j (v j)) (by have := hmargin_lo 2 (v 2); omega)) true)
          (E₂ (eOrigHi 2 true (fun j => emb j (v j)) (by have := hmargin_hi 2 (v 2); omega)) true) ≤ a0Edge (E₃ v_lo true) (E₃ v true) := by
        rw [a0Edge_eq_supportFn, a0Edge_eq_supportFn]
        have h1 := (subset_iff_supportFn_le T _ _).mp (hmono₂ _ _ hle_v) (0, 1)
        change (E₂ _ true).supportFn (0, 1) - (E₂ _ true).supportFn (0, 1) ≤ _
        simp only [origHiOf, eOrigHi, ↓reduceIte, E₃]; linarith
      have hz_upd : Function.update z' 0 ⟨(c 0 4 (by omega)).1 + 1, by have h := (c 0 5 (by omega)).2; simp only [c] at h ⊢; omega⟩ = z' := by
        ext j; fin_cases j <;> simp [z', c]
      refine le_trans ha0_le ?_
      have hres := ha0_const_S3 v_lo v z' (c 0 4 (by omega)).1 (v 0).1
        (by have h := (c 0 5 (by omega)).2; simp only [c] at h ⊢; omega) (by simp [v_lo]) rfl
        ⟨by simp [v, V, c]; omega, by simp [v, V, c, p]; omega⟩
      rwa [hz_upd] at hres)
    (fun a => by simp [B1, z', V, c, p]; have := hoff_sup 2; have := mCoreHQ_ge_25; omega)
    (fun a => by simp [B_sup, V, p]; omega)

set_option maxHeartbeats 600000 in
private lemma hquad_step2_case3a {T : UltraTree} {m_box M₂ M₃ : ℕ}
    {E₂ : (Fin 3 → Fin M₂) → Bool → ShapeEllipseU T}
    {C₁ : ℝ} {emb : Fin 3 → Fin M₃ → Fin M₂}
    (ctx : Step2Ctx T m_box M₂ M₃ E₂ 0 C₁ false true emb) : False := by
  have hm_box := ctx.hm_box
  have hord₂ := ctx.hord₂
  have hC₁ := ctx.hC₁
  have hM₃ := ctx.hM₃
  have hemb := ctx.hemb
  have hHQ₃ := ctx.hHQ₃
  have hmargin_lo := ctx.hmargin_lo
  have hmargin_hi := ctx.hmargin_hi
  have hlex0_3 := ctx.hlex0_3
  have hm25 : 25 ≤ m_box := le_trans mCoreHQ_ge_25 hm_box
  have hm : 1 ≤ m_box := by omega
  set E₃ : (Fin 3 → Fin M₃) → Bool → ShapeEllipseU T := fun x a => E₂ (fun j => emb j (x j)) a
  have hmono₂ : ∀ u v, u ≤ v → (E₂ u true).toSet ⊆ (E₂ v true).toSet := fun u v huv =>
    (hord₂ u v true true).mp ⟨huv, Or.inr rfl⟩
  have hmono₃ : ∀ u v, u ≤ v → (E₃ u true).toSet ⊆ (E₃ v true).toSet := fun u v huv =>
    (hHQ₃.order_emb u v true true).mp ⟨huv, Or.inr rfl⟩
  have hfinish := hquad_step2_finish ctx
  have ha0_const_S3 := fun u v x_s s t hs hu hv (hsep : s + 2 ≤ t ∧ t + 1 < M₃) =>
    step2_a0_const hC₁ hlex0_3 u v x_s s t hs hu hv hsep
  have ha0_step_S3 := fun x_s x_t s t hs ht (hsep : s + 2 ≤ t) =>
    step2_a0_step hC₁ hlex0_3 x_s x_t s t hs ht hsep
  let p : Fin 3 → ℕ := ![5, 9, 9]
  let B_sup : Fin 3 → Fin (m_box + 2) → Fin M₃ := fun j t => ⟨p j - 1 + t.1, by fin_cases j <;> simp [p] <;> omega⟩
  have hB_sup : ∀ j, StrictMono (B_sup j) := fun j a b hab => by simp only [B_sup, Fin.lt_def]; exact Nat.add_lt_add_left hab _
  obtain ⟨_, _, off_sup, hoff_sup, hwit_sup⟩ := hHQ₃.box_cond B_sup hB_sup
  have hc_lt : ∀ j (r : ℕ), r < 25 → p j + off_sup j + r < M₃ := fun j r hr => by
    have := hoff_sup 0; have := hoff_sup 1; have := hoff_sup 2; have := mCoreHQ_ge_25; fin_cases j <;> simp [p] <;> omega
  let c (j : Fin 3) (r : ℕ) (hr : r < 25) : Fin M₃ := ⟨p j + off_sup j + r, hc_lt j r hr⟩
  let y : Fin 3 → Fin M₃ := ![⟨1, by omega⟩, c 1 4 (by omega), c 2 0 (by omega)]
  let u1 : Fin 3 → Fin M₃ := ![c 0 0 (by omega), c 1 4 (by omega), c 2 0 (by omega)]
  let u0 : Fin 3 → Fin M₃ := ![c 0 0 (by omega), c 1 0 (by omega), c 2 0 (by omega)]
  let z : Fin 3 → Fin M₃ := ![⟨m_box + 11, by omega⟩, c 1 3 (by omega), c 2 3 (by omega)]
  let B1 : Fin 3 → Fin (m_box + 2) → Fin M₃ := fun j t =>
    ⟨(y j).1 - 1 + t.1, by
      fin_cases j <;> simp [y, c, p] <;> have := hoff_sup 1 <;> have := hoff_sup 2 <;>
        have := mCoreHQ_ge_25 <;> omega⟩
  have hB1 : ∀ j, StrictMono (B1 j) := fun j a b hab => by simp only [B1, Fin.lt_def]; exact Nat.add_lt_add_left hab _
  let zN_lo : Fin 3 → Fin m_box := ![⟨off_sup 0, by have := hoff_sup 0; have := mCoreHQ_ge_25; omega⟩,
    ⟨off_sup 1, by have := hoff_sup 1; have := mCoreHQ_ge_25; omega⟩,
    ⟨off_sup 2, by have := hoff_sup 2; have := mCoreHQ_ge_25; omega⟩]
  let zN_hi : Fin 3 → Fin m_box := ![⟨off_sup 0, by have := hoff_sup 0; have := mCoreHQ_ge_25; omega⟩,
    ⟨off_sup 1 + 4, by have := hoff_sup 1; have := mCoreHQ_ge_25; omega⟩,
    ⟨off_sup 2, by have := hoff_sup 2; have := mCoreHQ_ge_25; omega⟩]
  let zS_lo : Fin 3 → Fin m_box := fun _ => ⟨0, by omega⟩
  let zS_hi : Fin 3 → Fin m_box := Function.update zS_lo 0 ⟨1, by omega⟩
  let V : Fin 3 → Fin 3 → Fin M₃ := fun j t => match j with
    | 0 => ⟨m_box + 9 + t.1, by omega⟩
    | 1 => ⟨(c 1 0 (by omega)).1 + t.1, by have := hoff_sup 1; have := mCoreHQ_ge_25; simp [c, p]; omega⟩
    | 2 => ⟨(c 2 0 (by omega)).1 + t.1, by have := hoff_sup 2; have := mCoreHQ_ge_25; simp [c, p]; omega⟩
  have hV : ∀ j, StrictMono (V j) := fun j a b hab => by fin_cases j <;> simp only [V, Fin.lt_def] <;> exact Nat.add_lt_add_left hab _
  have hS1_lo_eq : (fun j => B1 j ⟨(zS_lo j).1 + 1, by omega⟩) = y := by
    ext j; fin_cases j <;> simp [B1, zS_lo, y, c, p] <;> omega
  have hS1_hi_eq : (fun j => B1 j ⟨(zS_hi j).1 + 1, by omega⟩) = Function.update y 0 ⟨2, by omega⟩ := by
    ext j; fin_cases j <;> simp [B1, zS_hi, zS_lo, y, c, p] <;> omega
  have hN_lo_eq : (fun j => B_sup j ⟨(zN_lo j).1 + 1, by omega⟩) = u0 := by
    ext j; fin_cases j <;> simp [B_sup, zN_lo, u0, c, p] <;> omega
  have hN_hi_eq : (fun j => B_sup j ⟨(zN_hi j).1 + 1, by omega⟩) = u1 := by
    ext j; fin_cases j <;> simp [B_sup, zN_hi, u1, c, p] <;> omega
  refine hfinish B_sup B1 hB_sup hB1 off_sup hoff_sup hwit_sup y z
    (fun hle => by have h1 := hle 1; simp [y, z, c, Fin.le_def] at h1)
    (fun j => by fin_cases j <;> simp [y, B_sup, c, p, Fin.le_def] <;> have := mCoreHQ_ge_25 <;> omega)
    ⟨![⟨24, by have := mCoreHQ_ge_25; omega⟩, ⟨3, by have := mCoreHQ_ge_25; omega⟩, ⟨3, by have := mCoreHQ_ge_25; omega⟩],
      fun j => by fin_cases j <;> simp [z, B_sup, c, p, Fin.le_def] <;> have := hoff_sup 0 <;> have := mCoreHQ_ge_25 <;> omega⟩
    zN_lo zN_hi zS_lo zS_hi
    (fun j => by fin_cases j <;> simp [zN_lo, zN_hi, Fin.le_def])
    (fun j => by fin_cases j <;> simp [zS_lo, zS_hi, Fin.le_def])
    u0 z (fun j => by fin_cases j <;> simp [u0, z, c, p, Fin.le_def] <;> have := hoff_sup 0 <;> have := mCoreHQ_ge_25 <;> omega)
    (fun φ => by
      rw [hS1_lo_eq, hS1_hi_eq, hN_lo_eq, hN_hi_eq]
      unfold npDiff
      have h1 : (E₃ (Function.update y 0 ⟨2, by omega⟩) true).supportTheta (piU T / 2 + φ) ≤
          (E₃ u1 true).supportTheta (piU T / 2 + φ) :=
        (subset_iff_supportTheta_le T _ _).mp (hmono₃ _ _ fun j => by fin_cases j <;> simp [y, u1, c, p, Fin.le_def] <;> omega) _
      have h2 : (E₃ y true).supportTheta (piU T / 2 + φ) ≤ (E₃ (Function.update y 0 ⟨2, by omega⟩) true).supportTheta (piU T / 2 + φ) :=
        (subset_iff_supportTheta_le T _ _).mp (hmono₃ _ _ fun j => by fin_cases j <;> simp [y, Fin.le_def]) _
      have h3 : (E₃ u0 true).supportTheta (piU T / 2 + φ) ≤ (E₃ z true).supportTheta (piU T / 2 + φ) :=
        (subset_iff_supportTheta_le T _ _).mp (hmono₃ _ _ fun j => by fin_cases j <;> simp [u0, z, c, p, Fin.le_def] <;> have := hoff_sup 0 <;> have := mCoreHQ_ge_25 <;> omega) _
      linarith)
    (hquad_box_A0_le_3_step hHQ₃ (by linarith) hlex0_3 B1 hB1)
    V hV
    (fun a => by
      constructor
      · intro j; by_cases hj : j = 0
        · subst hj; simp only [origLoOf, eOrigLo, ↓reduceIte, Function.update_self, Fin.le_def]
          have hlt : (emb 0 (u0 0)).1 < (emb 0 (V 0 (a 0))).1 := hemb 0 (by have := hoff_sup 0; have := mCoreHQ_ge_25; change (u0 0).1 < (V 0 (a 0)).1; simp [u0, V, c, p]; omega); omega
        · simp only [origLoOf, eOrigLo, ↓reduceIte, Function.update_of_ne hj]
          exact (hemb j).monotone (by fin_cases j <;> (try exact absurd rfl hj) <;> simp [u0, V, c, Fin.le_def])
      · intro j; simp [origHiOf, eOrigHi]; exact (hemb j).monotone (by fin_cases j <;> simp [V, z, c, Fin.le_def] <;> omega))
    (by
      rw [hN_lo_eq, hN_hi_eq, hS1_lo_eq, hS1_hi_eq]
      have hy_upd : Function.update y 0 ⟨1, by omega⟩ = y := by ext j; fin_cases j <;> simp [y]
      have hres := ha0_const_S3 u0 u1 y 1 (c 0 0 (by omega)).1 (by omega) (by simp [u0]) (by simp [u1])
        ⟨by simp [c, p]; omega, by have h := (c 0 1 (by omega)).2; simp only [c] at h ⊢; omega⟩
      rwa [hy_upd] at hres)
    (fun a => by
      rw [hS1_lo_eq, hS1_hi_eq]; dsimp only [origLoOf, origHiOf]
      set v := fun j => V j (a j)
      set v_lo : Fin 3 → Fin M₃ := Function.update v 0 ⟨(v 0).1 - 1, by simp [v, V]; omega⟩
      have hle_v : (fun j => emb j (v_lo j)) ≤ eOrigLo 0 true (fun j => emb j (v j)) (by have := hmargin_lo 0 (v 0); omega) := fun j => by
        by_cases hj : j = 0
        · subst hj; simp only [origLoOf, eOrigLo, ↓reduceIte, Function.update_self, Fin.le_def]
          have hlt : (emb 0 (v_lo 0)).1 < (emb 0 (v 0)).1 := hemb 0 (by change (v_lo 0).1 < (v 0).1; simp [v_lo, v, V]); omega
        · simp only [origLoOf, eOrigLo, ↓reduceIte, Function.update_of_ne hj, v_lo]; exact le_rfl
      have ha0_le : a0Edge (E₂ (eOrigLo 0 true (fun j => emb j (v j)) (by have := hmargin_lo 0 (v 0); omega)) true)
          (E₂ (eOrigHi 0 true (fun j => emb j (v j)) (by have := hmargin_hi 0 (v 0); omega)) true) ≤ a0Edge (E₃ v_lo true) (E₃ v true) := by
        rw [a0Edge_eq_supportFn, a0Edge_eq_supportFn]
        have h1 := (subset_iff_supportFn_le T _ _).mp (hmono₂ _ _ hle_v) (0, 1)
        change (E₂ _ true).supportFn (0, 1) - (E₂ _ true).supportFn (0, 1) ≤ _
        simp only [origHiOf, eOrigHi, ↓reduceIte, E₃]; linarith
      have hy_upd : Function.update y 0 ⟨1, by omega⟩ = y := by ext j; fin_cases j <;> simp [y]
      have hv_upd : Function.update v 0 ⟨(v 0).1 - 1 + 1, by simp [v, V]; omega⟩ = v := by
        ext j; fin_cases j <;> simp [v, V]; omega
      refine le_trans ha0_le ?_
      have hres := ha0_step_S3 y v 1 ((v 0).1 - 1) (by omega) (by simp [v, V]; omega) (by simp [v, V]; omega)
      rwa [hy_upd, hv_upd] at hres)
    (fun a => by simp [B1, y, V]; omega)
    (fun a => by simp [B_sup, V, p]; omega)

set_option maxHeartbeats 600000 in
private lemma hquad_step2_case3b {T : UltraTree} {m_box M₂ M₃ : ℕ}
    {E₂ : (Fin 3 → Fin M₂) → Bool → ShapeEllipseU T}
    {C₁ : ℝ} {emb : Fin 3 → Fin M₃ → Fin M₂}
    (ctx : Step2Ctx T m_box M₂ M₃ E₂ 0 C₁ true false emb) : False := by
  have hm_box := ctx.hm_box
  have hord₂ := ctx.hord₂
  have hC₁ := ctx.hC₁
  have hM₃ := ctx.hM₃
  have hemb := ctx.hemb
  have hHQ₃ := ctx.hHQ₃
  have hmargin_lo := ctx.hmargin_lo
  have hmargin_hi := ctx.hmargin_hi
  have hlex0_3 := ctx.hlex0_3
  have hm25 : 25 ≤ m_box := le_trans mCoreHQ_ge_25 hm_box
  have hm : 1 ≤ m_box := by omega
  set E₃ : (Fin 3 → Fin M₃) → Bool → ShapeEllipseU T := fun x a => E₂ (fun j => emb j (x j)) a
  have hmono₂ : ∀ u v, u ≤ v → (E₂ u true).toSet ⊆ (E₂ v true).toSet := fun u v huv =>
    (hord₂ u v true true).mp ⟨huv, Or.inr rfl⟩
  have hmono₃ : ∀ u v, u ≤ v → (E₃ u true).toSet ⊆ (E₃ v true).toSet := fun u v huv =>
    (hHQ₃.order_emb u v true true).mp ⟨huv, Or.inr rfl⟩
  have hfinish := hquad_step2_finish ctx
  have ha0_const_S3 := fun u v x_s s t hs hu hv (hsep : t + 2 ≤ s ∧ 1 ≤ t) =>
    step2_a0_const hC₁ hlex0_3 u v x_s s t hs hu hv hsep
  have ha0_step_S3 := fun x_s x_t s t hs ht (hsep : t + 2 ≤ s) =>
    step2_a0_step hC₁ hlex0_3 x_s x_t s t hs ht hsep
  let p : Fin 3 → ℕ := ![14, m_box + 9, m_box + 9]
  let B_sup : Fin 3 → Fin (m_box + 2) → Fin M₃ := fun j t => ⟨p j - 1 + t.1, by fin_cases j <;> simp [p] <;> omega⟩
  have hB_sup : ∀ j, StrictMono (B_sup j) := fun j a b hab => by simp only [B_sup, Fin.lt_def]; exact Nat.add_lt_add_left hab _
  obtain ⟨_, _, off_sup, hoff_sup, hwit_sup⟩ := hHQ₃.box_cond B_sup hB_sup
  have hc_lt : ∀ j (r : ℕ), r < 25 → p j + off_sup j + r < M₃ := fun j r hr => by
    have := hoff_sup 0; have := hoff_sup 1; have := hoff_sup 2; have := mCoreHQ_ge_25; fin_cases j <;> simp [p] <;> omega
  let c (j : Fin 3) (r : ℕ) (hr : r < 25) : Fin M₃ := ⟨p j + off_sup j + r, hc_lt j r hr⟩
  let y : Fin 3 → Fin M₃ := ![⟨1, by omega⟩, c 1 1 (by omega), c 2 1 (by omega)]
  let u1 : Fin 3 → Fin M₃ := ![c 0 24 (by omega), c 1 4 (by omega), c 2 4 (by omega)]
  let u0 : Fin 3 → Fin M₃ := ![c 0 24 (by omega), c 1 0 (by omega), c 2 4 (by omega)]
  let z : Fin 3 → Fin M₃ := ![⟨m_box + 19, by omega⟩, c 1 0 (by omega), c 2 4 (by omega)]
  let B1 : Fin 3 → Fin (m_box + 2) → Fin M₃ := fun j t =>
    ⟨(z j).1 - m_box + t.1, by
      fin_cases j <;> simp [z, c, p] <;> have := hoff_sup 1 <;> have := hoff_sup 2 <;>
        have := mCoreHQ_ge_25 <;> omega⟩
  have hB1 : ∀ j, StrictMono (B1 j) := fun j a b hab => by simp only [B1, Fin.lt_def]; exact Nat.add_lt_add_left hab _
  let zN_lo : Fin 3 → Fin m_box := ![⟨off_sup 0 + 24, by have := hoff_sup 0; have := mCoreHQ_ge_25; omega⟩,
    ⟨off_sup 1, by have := hoff_sup 1; have := mCoreHQ_ge_25; omega⟩,
    ⟨off_sup 2 + 4, by have := hoff_sup 2; have := mCoreHQ_ge_25; omega⟩]
  let zN_hi : Fin 3 → Fin m_box := ![⟨off_sup 0 + 24, by have := hoff_sup 0; have := mCoreHQ_ge_25; omega⟩,
    ⟨off_sup 1 + 4, by have := hoff_sup 1; have := mCoreHQ_ge_25; omega⟩,
    ⟨off_sup 2 + 4, by have := hoff_sup 2; have := mCoreHQ_ge_25; omega⟩]
  let top_i : Fin 3 → Fin m_box := fun _ => ⟨m_box - 1, by omega⟩
  let zS_lo : Fin 3 → Fin m_box := Function.update top_i 0 ⟨m_box - 2, by omega⟩
  let zS_hi : Fin 3 → Fin m_box := top_i
  let V : Fin 3 → Fin 3 → Fin M₃ := fun j t => match j with
    | 0 => ⟨1 + t.1, by omega⟩
    | 1 => ⟨(c 1 1 (by omega)).1 + t.1, by have := hoff_sup 1; have := mCoreHQ_ge_25; simp [c, p]; omega⟩
    | 2 => ⟨(c 2 1 (by omega)).1 + t.1, by have := hoff_sup 2; have := mCoreHQ_ge_25; simp [c, p]; omega⟩
  have hV : ∀ j, StrictMono (V j) := fun j a b hab => by fin_cases j <;> simp only [V, Fin.lt_def] <;> exact Nat.add_lt_add_left hab _
  have hS1_hi_eq : (fun j => B1 j ⟨(zS_hi j).1 + 1, by omega⟩) = z := by
    ext j; fin_cases j <;> simp [B1, zS_hi, top_i, z, c, p] <;> omega
  have hS1_lo_eq : (fun j => B1 j ⟨(zS_lo j).1 + 1, by omega⟩) = Function.update z 0 ⟨m_box + 18, by omega⟩ := by
    ext j; fin_cases j <;> simp [B1, zS_lo, top_i, z, c, p] <;> omega
  have hN_lo_eq : (fun j => B_sup j ⟨(zN_lo j).1 + 1, by omega⟩) = u0 := by
    ext j; fin_cases j <;> simp [B_sup, zN_lo, u0, c, p] <;> omega
  have hN_hi_eq : (fun j => B_sup j ⟨(zN_hi j).1 + 1, by omega⟩) = u1 := by
    ext j; fin_cases j <;> simp [B_sup, zN_hi, u1, c, p] <;> omega
  refine hfinish B_sup B1 hB_sup hB1 off_sup hoff_sup hwit_sup y z
    (fun hle => by have h1 := hle 1; simp [y, z, c, Fin.le_def] at h1)
    (fun j => by fin_cases j <;> simp [y, B_sup, c, p, Fin.le_def] <;> have := mCoreHQ_ge_25 <;> omega)
    ⟨![⟨24, by have := mCoreHQ_ge_25; omega⟩, ⟨0, by have := mCoreHQ_ge_25; omega⟩, ⟨4, by have := mCoreHQ_ge_25; omega⟩],
      fun j => by fin_cases j <;> simp [z, B_sup, c, p, Fin.le_def] <;> have := hoff_sup 0 <;> have := mCoreHQ_ge_25 <;> omega⟩
    zN_lo zN_hi zS_lo zS_hi
    (fun j => by fin_cases j <;> simp [zN_lo, zN_hi, Fin.le_def])
    (fun j => by fin_cases j <;> simp [zS_lo, zS_hi, top_i, Fin.le_def]; omega)
    y u1 (fun j => by fin_cases j <;> simp [y, u1, c, p, Fin.le_def] <;> omega)
    (fun φ => by
      rw [hS1_lo_eq, hS1_hi_eq, hN_lo_eq, hN_hi_eq]
      unfold npDiff
      have h1 : (E₃ u0 true).supportTheta (piU T / 2 + φ) ≤
          (E₃ (Function.update z 0 ⟨m_box + 18, by omega⟩) true).supportTheta (piU T / 2 + φ) :=
        (subset_iff_supportTheta_le T _ _).mp (hmono₃ _ _ fun j => by
          fin_cases j <;> simp [u0, z, c, p, Fin.le_def] <;> have := hoff_sup 0 <;> have := mCoreHQ_ge_25 <;> omega) _
      have h2 : (E₃ (Function.update z 0 ⟨m_box + 18, by omega⟩) true).supportTheta (piU T / 2 + φ) ≤
          (E₃ z true).supportTheta (piU T / 2 + φ) :=
        (subset_iff_supportTheta_le T _ _).mp (hmono₃ _ _ fun j => by fin_cases j <;> simp [z, Fin.le_def]) _
      have h3 : (E₃ y true).supportTheta (piU T / 2 + φ) ≤ (E₃ u1 true).supportTheta (piU T / 2 + φ) :=
        (subset_iff_supportTheta_le T _ _).mp (hmono₃ _ _ fun j => by fin_cases j <;> simp [y, u1, c, p, Fin.le_def] <;> omega) _
      linarith)
    (hquad_box_A0_le_3_step hHQ₃ (by linarith) hlex0_3 B1 hB1)
    V hV
    (fun a => by
      constructor
      · intro j; simp [origLoOf, eOrigLo]; exact (hemb j).monotone (by fin_cases j <;> simp [y, V, Fin.le_def])
      · intro j; by_cases hj : j = 0
        · subst hj; simp only [origHiOf, eOrigHi, Bool.false_eq_true, ↓reduceIte, Function.update_self, Fin.le_def]
          exact hemb 0 (by change (V 0 (a 0)).1 < (u1 0).1; simp [V, u1, c, p]; omega)
        · simp only [origHiOf, eOrigHi, Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hj]
          exact (hemb j).monotone (by fin_cases j <;> (try exact absurd rfl hj) <;> simp [V, u1, c, Fin.le_def] <;> omega))
    (by
      rw [hN_lo_eq, hN_hi_eq, hS1_lo_eq, hS1_hi_eq]
      have hz_upd : Function.update z 0 ⟨m_box + 18 + 1, by omega⟩ = z := by ext j; fin_cases j <;> simp [z]
      have hres := ha0_const_S3 u0 u1 z (m_box + 18) (c 0 24 (by omega)).1 (by omega) (by simp [u0]) (by simp [u1])
        ⟨by have := hoff_sup 0; have := mCoreHQ_ge_25; simp [c, p]; omega, by simp [c, p]⟩
      rwa [hz_upd] at hres)
    (fun a => by
      rw [hS1_lo_eq, hS1_hi_eq]; dsimp only [origLoOf, origHiOf]
      set v := fun j => V j (a j)
      set v_hi : Fin 3 → Fin M₃ := Function.update v 0 ⟨(v 0).1 + 1, by simp [v, V]; omega⟩
      have hle_v : eOrigHi 0 false (fun j => emb j (v j)) (by have := hmargin_hi 0 (v 0); omega) ≤
          fun j => emb j (v_hi j) := fun j => by
        by_cases hj : j = 0
        · subst hj; simp only [origHiOf, eOrigHi, Bool.false_eq_true, ↓reduceIte, Function.update_self, Fin.le_def]; exact hemb 0 (by change (v 0).1 < (v_hi 0).1; simp [v_hi])
        · simp only [origHiOf, eOrigHi, Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hj, v_hi]; exact le_rfl
      have ha0_le : a0Edge (E₂ (eOrigLo 0 false (fun j => emb j (v j)) (by have := hmargin_lo 0 (v 0); omega)) true)
          (E₂ (eOrigHi 0 false (fun j => emb j (v j)) (by have := hmargin_hi 0 (v 0); omega)) true) ≤ a0Edge (E₃ v true) (E₃ v_hi true) := by
        rw [a0Edge_eq_supportFn, a0Edge_eq_supportFn]
        have h1 := (subset_iff_supportFn_le T _ _).mp (hmono₂ _ _ hle_v) (0, 1)
        change (E₂ _ true).supportFn (0, 1) - (E₂ _ true).supportFn (0, 1) ≤ _
        simp only [origLoOf, eOrigLo, Bool.false_eq_true, ↓reduceIte, E₃]; linarith
      have hz_upd : Function.update z 0 ⟨m_box + 18 + 1, by omega⟩ = z := by ext j; fin_cases j <;> simp [z]
      have hv_upd : Function.update v 0 ⟨(v 0).1, (v 0).2⟩ = v := by ext j; fin_cases j <;> simp [v]
      refine le_trans ha0_le ?_
      have hres := ha0_step_S3 z v (m_box + 18) (v 0).1 (by omega) (by simp [v, V]; omega) (by simp [v, V]; omega)
      rwa [hz_upd, hv_upd] at hres)
    (fun a => by simp [B1, z, V]; omega)
    (fun a => by simp [B_sup, V, p]; omega)

/-- Reusable Step-2 Refutation (works identically in Pass 1 unrotated AND Pass 2 rotated):
given an `IsHQuad` grid `E₃` of side `M₃ ≥ 4 * m_box + 40` embedded into ambient `E₂`
(where `h₀` on `E₃` is `IsLexFactor` along axis `0`, `k₂ = 2` or `(k₂ = 0 ∧ isGrow₂ ≠ isGrow₀)`,
every `v ∈ S₃` has an original edge `(A_orig v, B_orig v)` sandwiched in `S₂`, `ρ_Δ(A_orig v, B_orig v)`
obeys a `K_0 ≥ 10^9` ratio-Ramsey grid `c_ρ`, and `M2Box` obeys the slice-separation &
box-capture bounds), derives `False` via all 6 explicit box placements of Appendix B! -/
theorem hquad_step2_refute_norm {T : UltraTree} {m_box M₂ M₃ : ℕ}
    {E₂ : (Fin 3 → Fin M₂) → Bool → ShapeEllipseU T}
    (hm_box : mCoreHQ ≤ m_box)
    (hord₂ : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E₂ x a).toSet ⊆ (E₂ y b).toSet)
    (hdisk₂ : ∀ z, (E₂ z true).toSet ⊆ unitDisk2DU T)
    (hnd₂_ex : ∃ sB : T.carrier, 0 ≤ sB ∧ IsInfinitesimal sB ∧ ∀ z, (E₂ z true).nearDisk sB)
    {k₂ : Fin 3} {C₁ : ℝ} {isGrow₀ isGrow₂ : Bool} (hC₁ : 10 ^ 8 - 1 ≤ C₁)
    (hcase : k₂ = 2 ∨ (k₂ = 0 ∧ isGrow₂ ≠ isGrow₀))
    (hM₃ : 4 * m_box + 40 ≤ M₃)
    (emb : Fin 3 → Fin M₃ → Fin M₂) (hemb : ∀ j, StrictMono (emb j))
    (hHQ₃ : IsHQuad T m_box M₃ (fun x a => E₂ (fun j => emb j (x j)) a))
    (hmargin_lo : ∀ j (i : Fin M₃), m_box + 2 ≤ (emb j i).1)
    (hmargin_hi : ∀ j (i : Fin M₃), (emb j i).1 + m_box + 2 < M₂)
    -- `h₀` on `S₃` obeys `IsLexFactor` along axis `0` (in Pass 2 this is `h₀^{rot}`!)
    (hlex0_3 : IsLexFactor T M₃ (fun x => (E₂ (fun j => emb j (x j)) true).supportFn (0, 1)) 0 1 C₁ isGrow₀)
    -- Original `S₂`-unit `k₂`-edge `e_orig(v)` for each `v ∈ S₃` satisfies quad dominance & `0 < a₂`
    (hdom_orig : ∀ v : Fin 3 → Fin M₃,
      let u := fun j => emb j (v j)
      let eL := eOrigLo k₂ isGrow₂ u (by change 1 ≤ (emb k₂ (v k₂)).1; have := hmargin_lo k₂ (v k₂); omega)
      let eH := eOrigHi k₂ isGrow₂ u (by change (emb k₂ (v k₂)).1 + 1 < M₂; have := hmargin_hi k₂ (v k₂); omega)
      0 < a2Edge (E₂ eL true) (E₂ eH true) ∧
      a0Edge (E₂ eL true) (E₂ eH true) * supportMaxDiff (E₂ eL true) (E₂ eH true) ≤
        (1 / 10 ^ 10 : T.carrier) * a2Edge (E₂ eL true) (E₂ eH true) ^ 2)
    -- Box curvature separation: any box `B` in `S₃` separated by `≥ 3` `S₃`-slices from `v` on the dominant `k₂`-side
    (hM2_sep : ∀ (B : Fin 3 → Fin (m_box + 2) → Fin M₃) (_hB : ∀ j, StrictMono (B j))
      (v : Fin 3 → Fin M₃),
      (if isGrow₂
        then (B k₂ ⟨m_box, by have := mCoreHQ_ge_25; omega⟩).1 + 3 ≤ (v k₂).1
        else (v k₂).1 + 3 ≤ (B k₂ ⟨1, by have := mCoreHQ_ge_25; omega⟩).1) →
      let hm : 1 ≤ m_box := by have := mCoreHQ_ge_25; omega
      let E₃ : (Fin 3 → Fin M₃) → Bool → ShapeEllipseU T := fun x a => E₂ (fun j => emb j (x j)) a
      let B_int : Fin 3 → Fin m_box → Fin M₃ := fun j i => B j ⟨i.1 + 1, by omega⟩
      let u := fun j => emb j (v j)
      let eL := eOrigLo k₂ isGrow₂ u (by change 1 ≤ (emb k₂ (v k₂)).1; have := hmargin_lo k₂ (v k₂); omega)
      let eH := eOrigHi k₂ isGrow₂ u (by change (emb k₂ (v k₂)).1 + 1 < M₂; have := hmargin_hi k₂ (v k₂); omega)
      M2Box hm E₃ B_int ≤ (1 / 10 ^ 14 : T.carrier) * a2Edge (E₂ eL true) (E₂ eH true))
    -- Box curvature capture: every box `B_sup` in `S₃` contains an `S₃`-point `xs` whose `e_orig(xs)` lies in `B_sup_int`
    -- and captures `M2Box(B_sup_int) ≤ 40 * a2(e_orig(xs))`
    (hM2_cap : ∀ (B_sup : Fin 3 → Fin (m_box + 2) → Fin M₃) (_hB : ∀ j, StrictMono (B_sup j)),
      let hm : 1 ≤ m_box := by have := mCoreHQ_ge_25; omega
      let E₃ : (Fin 3 → Fin M₃) → Bool → ShapeEllipseU T := fun x a => E₂ (fun j => emb j (x j)) a
      let B_sup_int : Fin 3 → Fin m_box → Fin M₃ := fun j i => B_sup j ⟨i.1 + 1, by omega⟩
      ∃ xs : Fin 3 → Fin M₃,
        let us := fun j => emb j (xs j)
        let eL := eOrigLo k₂ isGrow₂ us (by change 1 ≤ (emb k₂ (xs k₂)).1; have := hmargin_lo k₂ (xs k₂); omega)
        let eH := eOrigHi k₂ isGrow₂ us (by change (emb k₂ (xs k₂)).1 + 1 < M₂; have := hmargin_hi k₂ (xs k₂); omega)
        (fun j => emb j (B_sup_int j ⟨0, by omega⟩)) ≤ eL ∧
        eH ≤ (fun j => emb j (B_sup_int j ⟨m_box - 1, by omega⟩)) ∧
        M2Box hm E₃ B_sup_int ≤ 40 * a2Edge (E₂ eL true) (E₂ eH true))
    -- `K_0 = 10^9`-band ratio grid on `ρ_Δ(e_orig(v))` (satisfied by `10^10` in Pass 1 and `[999/1000,1001/1000]`-rotated `10^10` in Pass 2!)
    (c_ρ : Fin 3 → Int) (hc_ρ : ∀ j, c_ρ j = -1 ∨ c_ρ j = 0 ∨ c_ρ j = 1)
    (hK_pair : ∀ (j : Fin 3) (x y : Fin 3 → Fin M₃),
      (∀ i, i ≠ j → x i = y i) → x j < y j →
      let r := fun v : Fin 3 → Fin M₃ =>
        let u := fun i => emb i (v i)
        let eL := eOrigLo k₂ isGrow₂ u (by change 1 ≤ (emb k₂ (v k₂)).1; have := hmargin_lo k₂ (v k₂); omega)
        let eH := eOrigHi k₂ isGrow₂ u (by change (emb k₂ (v k₂)).1 + 1 < M₂; have := hmargin_hi k₂ (v k₂); omega)
        sqrtU T (a2Edge (E₂ eL true) (E₂ eH true) / supportMaxDiff (E₂ eL true) (E₂ eH true))
      (c_ρ j = 1 → (10 ^ 9 : T.carrier) * r x < r y) ∧
      (c_ρ j = -1 → (10 ^ 9 : T.carrier) * r y < r x) ∧
      (c_ρ j = 0 → r x ≤ (2 * 10 ^ 10 : T.carrier) * r y ∧ r y ≤ (2 * 10 ^ 10 : T.carrier) * r x)) :
    False := by
  let ctx : Step2Ctx T m_box M₂ M₃ E₂ k₂ C₁ isGrow₀ isGrow₂ emb :=
    ⟨hm_box, hord₂, hdisk₂, hnd₂_ex, hC₁, hM₃, hemb, hHQ₃, hmargin_lo, hmargin_hi,
     hlex0_3, hdom_orig, hM2_sep, hM2_cap, c_ρ, hc_ρ, hK_pair⟩
  rcases hcase with rfl | ⟨rfl, hne⟩
  · cases isGrow₀ <;> cases isGrow₂
    · exact hquad_step2_case2a ctx
    · exact hquad_step2_case1a ctx
    · exact hquad_step2_case1b ctx
    · exact hquad_step2_case2b ctx
  · cases isGrow₀ <;> cases isGrow₂
    · exact absurd rfl hne
    · exact hquad_step2_case3a ctx
    · exact hquad_step2_case3b ctx
    · exact absurd rfl hne

end EllipseOrders
