module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.TwoSliceStage2D

@[expose] public section

noncomputable section

/-!
# Theorem 4.2 (`thm:wall1`) — Master Two-Slice Obstruction Theorem (Interface #2)

Completes the full formal proof of Theorem 4.2 (`thm:wall1`) over every `T : UltraTree`:
- Defines the forward three-layer Stage-1 threshold tower strictly bottom-up:
  - Layer 1 (`wall1_Lreq_rot`, `wall1_m2` from `TwoSliceStage2C`);
  - Layer 2 (`wall1_Lreq_Pass2`, `wall1_M_Pass2`);
  - Layer 3 (`wall1_Lreq_Pass1`, `wall1_M_2s`).
- Executes **Pass 1** (`stage1_balanced_box_extraction` → `h_4` lex → `phiMinU` extremal ratio →
  `h_0` lex → `stage2_single_pass_subcase2b` → two `k_c`-separated pinned boxes via
  `stage2_subcase2b_extract_pinned_box` + `stage2_subcase2b_pullback_pin`), forcing
  `IsInfinitesimal φ_*`.
- Executes **Pass 2** (pure rotation `R_{-φ_*}` on `H* ⊆ G_int` → `wall1_M_Pass2_spec` → `h_4'`, `h_0'`
  lex → `stage2_single_pass_subcase2b` → two `k_c`-separated pinned boxes + `supportDiff_shift_le_of_nearDisk`
  south-pole preservation + `stage2_subcase2b_pullback_pin`), contradicting both the constant and
  factor-15 separation branches of `lex_ramsey_extremal_ratio`!
- Exports **`thm_4_2_wall1`** (Interface #2).
-/

namespace EllipseOrders

open Filter UltraTree ShapeEllipseU

private lemma isLittleO_abs_lt_mul {T : UltraTree} {x y : T.carrier}
    (h : IsLittleO x y) (hy : 0 < y) {c : ℝ} (hc : 0 < c) :
    |x| < ofReal T c * y := by
  have h1 := (isInfinitesimal_iff_lt.mp h.2) c hc
  rwa [abs_div, abs_of_pos hy, div_lt_iff₀ hy] at h1

/-! ### Part 1: Modular Helpers (Non-Constancy, Infinitesimal Rotation Witnesses, Shell Dropping) -/

/-- `M_sym` threshold from Lemma 4.2(2) (`lem_4_2_support_nonconst`). -/
def wall1_Msym : ℕ := Classical.choose lem_4_2_support_nonconst

lemma wall1_Msym_ge : 2 ≤ wall1_Msym := (Classical.choose_spec lem_4_2_support_nonconst).1

/-- Any order-embedded `[M]³` family of ellipses with `wall1_Msym ≤ M` has non-constant support
function in EVERY unit direction `u0`! -/
lemma supportFn_not_const_of_ge_Msym {T : UltraTree} {M : ℕ} (hM : wall1_Msym ≤ M)
    (E : (Fin 3 → Fin M) → ShapeEllipseU T)
    (hord : ∀ x y : Fin 3 → Fin M, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet)
    (u0 : T.carrier × T.carrier) (hu0 : u0.1 ^ 2 + u0.2 ^ 2 = 1) :
    ∃ x y : Fin 3 → Fin M, (E x).supportFn u0 ≠ (E y).supportFn u0 := by
  by_contra hconst; push Not at hconst
  let emb : Fin wall1_Msym → Fin M := fun i => ⟨i.1, lt_of_lt_of_le i.2 hM⟩
  have hemb : StrictMono emb := fun _ _ h => h
  let E' : (Fin 3 → Fin wall1_Msym) → ShapeEllipseU T := fun x => E (fun j => emb (x j))
  have hord' : ∀ x y, x ≤ y ↔ (E' x).toSet ⊆ (E' y).toSet := fun x y => by
    dsimp only [E']; rw [← hord]
    exact ⟨fun h j => hemb.monotone (h j), fun h j => hemb.le_iff_le.mp (h j)⟩
  exact (Classical.choose_spec lem_4_2_support_nonconst).2 T E' u0 hu0 hord' (fun x y => hconst _ _)

/-- Rotating by an infinitesimal angle `α` preserves north-pole witness localization! -/
lemma rotate_inf_witness_to_north {T : UltraTree} {α : T.carrier} (hα_inf : IsInfinitesimal α)
    {e₁ e₂ : ShapeEllipseU T}
    (hwit : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
      e₂.supportFn u < e₁.supportFn u → u ≠ (0, -1) ∧ IsInfinitesimal (u.1 / (1 + u.2))) :
    ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
      (e₂.rotate α).supportFn u < (e₁.rotate α).supportFn u →
      u ≠ (0, -1) ∧ IsInfinitesimal (u.1 / (1 + u.2)) := by
  intro u hu hsep
  set c := cosU T α
  set s := sinU T α
  have hcs : c ^ 2 + s ^ 2 = 1 := cosU_sq_add_sinU_sq T α
  set u0 : T.carrier × T.carrier := (u.1 * c + u.2 * s, -u.1 * s + u.2 * c)
  have hu0 : u0.1 ^ 2 + u0.2 ^ 2 = 1 := by
    dsimp only [u0]; linear_combination (c ^ 2 + s ^ 2) * hu + hcs
  have hsf : ∀ e : ShapeEllipseU T, (e.rotate α).supportFn u = e.supportFn u0 := fun e => by
    dsimp only [rotate, u0, c, s]
    rw [e.affineMap_supportFn]
    simp only [zero_mul, add_zero, zero_add]
    congr 1; ext <;> ring
  rw [hsf e₂, hsf e₁] at hsep
  obtain ⟨hneS0, hw0_inf⟩ := hwit u0 hu0 hsep
  -- Since `u0 ≠ (0, -1)` and `w0 = u0.1 / (1 + u0.2)` is infinitesimal, `u0.1` and `u0.2 - 1` are infinitesimal!
  have hu0_eq := uStereoU_eq_of_ne_south hu0 hneS0
  set w0 := u0.1 / (1 + u0.2)
  have hw0_sq : IsInfinitesimal (w0 ^ 2) := by
    rw [sq]; exact IsInfinitesimal.mul_finite hw0_inf hw0_inf.isFinite
  have hden_ge : (1 : T.carrier) ≤ 1 + w0 ^ 2 := by nlinarith [sq_nonneg w0]
  have hinv_fin : IsFinite ((1 + w0 ^ 2)⁻¹) := by
    refine ⟨1, ?_⟩
    rw [abs_of_pos (inv_pos.mpr (by linarith)), map_one, inv_le_one₀ (by linarith)]; exact hden_ge
  have hu0_1_inf : IsInfinitesimal u0.1 := by
    have h1 : u0.1 = 2 * w0 / (1 + w0 ^ 2) := by
      have := congrArg Prod.fst hu0_eq.2; simpa [uStereoU, w0] using this.symm
    rw [h1, div_eq_mul_inv, show 2 * w0 = w0 * ofReal T 2 by rw [map_ofNat]; ring]
    exact IsInfinitesimal.mul_finite (IsInfinitesimal.mul_finite hw0_inf (isFinite_ofReal T 2)) hinv_fin
  have hu0_2_inf : IsInfinitesimal (u0.2 - 1) := by
    have h2 : u0.2 = (1 - w0 ^ 2) / (1 + w0 ^ 2) := by
      have := congrArg Prod.snd hu0_eq.2; simpa [uStereoU, w0] using this.symm
    have hsub : u0.2 - 1 = (-2 * w0 ^ 2) * (1 + w0 ^ 2)⁻¹ := by
      rw [h2]; have hpos : (0 : T.carrier) < 1 + w0 ^ 2 := by linarith
      field_simp [hpos.ne']; ring
    rw [hsub, show (-2 : T.carrier) * w0 ^ 2 = w0 ^ 2 * ofReal T (-2) by rw [map_neg, map_ofNat]; ring]
    exact IsInfinitesimal.mul_finite (IsInfinitesimal.mul_finite hw0_sq (isFinite_ofReal T (-2))) hinv_fin
  -- Also `s = sinU T α` and `c - 1 = cosU T α - 1` are infinitesimal since `IsInfinitesimal α`!
  have hs_inf : IsInfinitesimal s := by
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have hα_lt := (isInfinitesimal_iff_lt.mp hα_inf) ε hε
    have hsin_le : |s| ≤ |α| := abs_sinU_le T α
    linarith
  have hc_fin : IsFinite c := ⟨1, by rw [map_one]; nlinarith [hcs, sq_nonneg s, sq_abs c]⟩
  have hc_inf : IsInfinitesimal (c - 1) := by
    have hst_c : st T c = 1 := by
      dsimp only [c]; rw [st_cosU hα_inf.isFinite, st_eq_zero_of_isInfinitesimal hα_inf, Real.cos_zero]
    have h1 := hc_fin.isInfinitesimal_sub_st
    rwa [hst_c, map_one] at h1
  have hs_fin : IsFinite s := hs_inf.isFinite
  have hu1_eq : u.1 = u0.1 * c - (u0.2 - 1) * s - s := by
    dsimp only [u0]; linear_combination -u.1 * hcs
  have hu2_eq : u.2 - 1 = u0.1 * s + (u0.2 - 1) * c + (c - 1) := by
    dsimp only [u0]; linear_combination -u.2 * hcs
  have hu1_inf : IsInfinitesimal u.1 := by
    rw [hu1_eq]
    exact IsInfinitesimal.sub (IsInfinitesimal.sub (IsInfinitesimal.mul_finite hu0_1_inf hc_fin)
      (IsInfinitesimal.mul_finite hu0_2_inf hs_fin)) hs_inf
  have hu2_inf : IsInfinitesimal (u.2 - 1) := by
    rw [hu2_eq]
    exact IsInfinitesimal.add (IsInfinitesimal.add (IsInfinitesimal.mul_finite hu0_1_inf hs_fin)
      (IsInfinitesimal.mul_finite hu0_2_inf hc_fin)) hc_inf
  have h1pu2 : (1 : T.carrier) ≤ 1 + u.2 := by
    have hlt := (isInfinitesimal_iff_lt.mp hu2_inf) 1 one_pos; rw [map_one] at hlt; linarith [(abs_le.mp hlt.le).1]
  refine ⟨fun h => by rw [h] at h1pu2; norm_num at h1pu2, ?_⟩
  rw [div_eq_mul_inv]
  refine IsInfinitesimal.mul_finite hu1_inf ⟨1, ?_⟩
  rw [abs_of_pos (inv_pos.mpr (by linarith)), map_one, inv_le_one₀ (by linarith)]; exact h1pu2

/-- Dropping the 1-slice outer shell of a `(L + 2)`-grid whose `(m1 + 2)`-boxes have balanced interiors
yields a `[L]³` grid on which EVERY `StrictMono` `m1`-box `B` is `C0`-balanced! -/
lemma stage1_drop_shell_balanced {T : UltraTree} {M L m1 C0 : ℕ} (hm1 : 1 ≤ m1)
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    {S0 : Fin 3 → Fin (L + 2) → Fin M} (hS0 : ∀ j, StrictMono (S0 j))
    (hbal : ∀ (B : Fin 3 → Fin (m1 + 2) → Fin (L + 2)), (∀ j, StrictMono (B j)) →
      let B_int : Fin 3 → Fin m1 → Fin M := fun j i => S0 j (B j ⟨i.1 + 1, by omega⟩)
      M2Box hm1 E B_int ≤ ofReal T C0 * (A0Box hm1 E B_int + sqrtU T (a4Box hm1 E B_int * A0Box hm1 E B_int))) :
    let S_int : Fin 3 → Fin L → Fin M := fun j i => S0 j ⟨i.1 + 1, by omega⟩
    let E_int : (Fin 3 → Fin L) → Bool → ShapeEllipseU T := fun x b => E (fun j => S_int j (x j)) b
    (∀ j, StrictMono (S_int j)) ∧
    ∀ (B : Fin 3 → Fin m1 → Fin L), (∀ j, StrictMono (B j)) →
      M2Box hm1 E_int B ≤ ofReal T C0 * (A0Box hm1 E_int B + sqrtU T (a4Box hm1 E_int B * A0Box hm1 E_int B)) := by
  refine ⟨fun j a b h => hS0 j (by simp only [Fin.lt_def] at h ⊢; omega), fun B hB => ?_⟩
  let B_ext : Fin 3 → Fin (m1 + 2) → Fin (L + 2) := fun j i =>
    if h0 : i.1 = 0 then ⟨0, by omega⟩
    else if hlast : i.1 = m1 + 1 then ⟨L + 1, by omega⟩
    else ⟨(B j ⟨i.1 - 1, by omega⟩).1 + 1, by have := (B j ⟨i.1 - 1, by omega⟩).2; omega⟩
  have hB_ext : ∀ j, StrictMono (B_ext j) := fun j a b hab => by
    have hab' : a.1 < b.1 := hab
    dsimp only [B_ext]
    split_ifs with ha0 hal hb0 hbl hb0' hbl'
    · omega
    · simp only [Fin.lt_def]; omega
    · simp only [Fin.lt_def]; omega
    · omega
    · omega
    · omega
    · omega
    · simp only [Fin.lt_def]; have := (B j ⟨a.1 - 1, by omega⟩).2; omega
    · simp only [Fin.lt_def]
      have hlt : (⟨a.1 - 1, by omega⟩ : Fin m1) < ⟨b.1 - 1, by omega⟩ := by simp only [Fin.lt_def]; omega
      have := hB j hlt; simp only [Fin.lt_def] at this; omega
  have hB_int_eq : (fun j (i : Fin m1) => S0 j (B_ext j ⟨i.1 + 1, by omega⟩)) =
      (fun j (i : Fin m1) => S0 j ⟨(B j i).1 + 1, by omega⟩) := by
    ext j i
    have h1 : i.1 + 1 ≠ 0 := by omega
    have h2 : i.1 + 1 ≠ m1 + 1 := by omega
    simp only [B_ext, h1, h2, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
  have hres := hbal B_ext hB_ext
  dsimp only at hres
  rw [hB_int_eq] at hres
  exact hres

private lemma stage2_Ch_req_ge_1000 (C0 : ℕ) : 1001 ≤ stage2_Ch_req C0 := by
  have h1 := stage2_Ch_req_ge_case1 C0
  have h2 : (1 : ℝ) ≤ (1 + (C0 : ℝ)) ^ 2 := one_le_pow₀ (by linarith [show (0 : ℝ) ≤ (C0 : ℝ) from Nat.cast_nonneg C0])
  linarith

/-! ### Part 2: Forward Three-Layer Quantifier Chain (Layers 2 & 3) -/

/-- Layer 2 (`Pass 2`) inner target side `N_2s_p2(C0', m1')`. -/
def wall1_N2s_p2 (C0' m1' : ℕ) : ℕ := max wall1_Msym (stage2_M_req C0' m1' 2)

lemma wall1_N2s_p2_ge_2 (C0' m1' : ℕ) : 2 ≤ wall1_N2s_p2 C0' m1' :=
  le_trans wall1_Msym_ge (le_max_left _ _)

/-- Layer 2 `h0`-regularization side. -/
def wall1_Nh0_p2 (C0' m1' : ℕ) : ℕ :=
  max wall1_Msym (Classical.choose (lex_ramsey_hereditary (wall1_N2s_p2 C0' m1') (stage2_Ch_req C0')
    (wall1_N2s_p2_ge_2 C0' m1') (by linarith [stage2_Ch_req_ge_1000 C0'])))

lemma wall1_Nh0_p2_ge_2 (C0' m1' : ℕ) : 2 ≤ wall1_Nh0_p2 C0' m1' :=
  le_trans wall1_Msym_ge (le_max_left _ _)

/-- Layer 2 `h4`-regularization side. -/
def wall1_Nh4_p2 (C0' m1' : ℕ) : ℕ :=
  Classical.choose (lex_ramsey_hereditary (wall1_Nh0_p2 C0' m1') (stage2_Ch_req C0' + 1)
    (wall1_Nh0_p2_ge_2 C0' m1') (by linarith [stage2_Ch_req_ge_1000 C0']))

/-- Layer 2 request function `L_req^{Pass2}(C0', m1')`. -/
def wall1_Lreq_Pass2 (C0' m1' : ℕ) : ℕ := wall1_Nh4_p2 C0' m1' + 2

/-- Layer 2 Stage-1 threshold `M_Pass2 := max 4 (M_W1(L_req^{Pass2}))`. -/
def wall1_M_Pass2 : ℕ :=
  max 4 (Classical.choose (stage1_balanced_box_extraction wall1_Lreq_Pass2))

lemma wall1_M_Pass2_ge_4 : 4 ≤ wall1_M_Pass2 := le_max_left _ _

/-- Top-corner wrapper for `wall1_M_Pass2` matching `stage1_balanced_box_extraction`. -/
lemma wall1_M_Pass2_spec :
    ∃ C_max : ℕ, 100 ≤ C_max ∧
      ∀ (T : UltraTree) (E : (Fin 3 → Fin wall1_M_Pass2) → Bool → ShapeEllipseU T) (sB : T.carrier),
        0 ≤ sB → IsInfinitesimal sB →
        (∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E x a).toSet ⊆ (E y b).toSet) →
        (∀ z, (E z true).toSet ⊆ unitDisk2DU T) →
        (∀ z, (E z true).nearDisk sB) →
        IsLittleO sB (dualScale (E (fun _ => ⟨wall1_M_Pass2 - 1, by have := wall1_M_Pass2_ge_4; omega⟩) false)) →
        (∀ y z u, u.1 ^ 2 + u.2 ^ 2 = 1 → (E z true).supportFn u < (E y false).supportFn u →
          u ≠ (0, -1) ∧ IsInfinitesimal (u.1 / (1 + u.2))) →
        ∃ (C_0 m_1 : ℕ), 100 ≤ C_0 ∧ C_0 ≤ C_max ∧
          ∃ (hm1_or : m_1 = stage1_Ms ∨ m_1 = stage1_Mhuge),
          ∃ (S_0 : Fin 3 → Fin (wall1_Lreq_Pass2 C_0 m_1) → Fin wall1_M_Pass2), (∀ j, StrictMono (S_0 j)) ∧
            ∀ (B : Fin 3 → Fin (m_1 + 2) → Fin (wall1_Lreq_Pass2 C_0 m_1)), (∀ j, StrictMono (B j)) →
              let hm1 : 1 ≤ m_1 := by
                rcases hm1_or with rfl | rfl
                · have := stage1_Ms_ge; have := mCoreHQ_ge_25; omega
                · have := stage1_Mhuge_ge_mCore; have := mCoreHQ_ge_25; omega
              let B_int : Fin 3 → Fin m_1 → Fin wall1_M_Pass2 := fun j i => S_0 j (B j ⟨i.1 + 1, by omega⟩)
              M2Box hm1 E B_int ≤ ofReal T C_0 * (A0Box hm1 E B_int + sqrtU T (a4Box hm1 E B_int * A0Box hm1 E B_int)) := by
  set M_W1 := Classical.choose (stage1_balanced_box_extraction wall1_Lreq_Pass2)
  obtain ⟨C_max, hMW1, hCmax, hspec⟩ := Classical.choose_spec (stage1_balanced_box_extraction wall1_Lreq_Pass2)
  refine ⟨C_max, hCmax, fun T E sB hsB0 hsB_inf hom hdisk hnd hceil hwit => ?_⟩
  have hle : M_W1 ≤ wall1_M_Pass2 := le_max_right _ _
  let emb : Fin M_W1 → Fin wall1_M_Pass2 := fun i => ⟨wall1_M_Pass2 - M_W1 + i.1, by omega⟩
  have hemb : StrictMono emb := fun a b h => by simp only [emb, Fin.lt_def] at h ⊢; omega
  let E' : (Fin 3 → Fin M_W1) → Bool → ShapeEllipseU T := fun x b => E (fun j => emb (x j)) b
  have htop_eq : (fun _ : Fin 3 => emb ⟨M_W1 - 1, by omega⟩) =
      (fun _ : Fin 3 => ⟨wall1_M_Pass2 - 1, by have := wall1_M_Pass2_ge_4; omega⟩) := by
    ext j; simp only [emb, Fin.ext_iff]; omega
  obtain ⟨C_0, m_1, hC0_lo, hC0_hi, hm1_eq, S_0, hS0, hbal⟩ := hspec T E' sB hsB0 hsB_inf
    (fun x y a b => by
      dsimp only [E']; rw [← hom]
      exact and_congr_left' ⟨fun h j => hemb.monotone (h j), fun h j => hemb.le_iff_le.mp (h j)⟩)
    (fun z => hdisk _) (fun z => hnd _)
    (by dsimp only [E']; rw [htop_eq]; exact hceil)
    (fun y z u hu hsep => hwit _ _ u hu hsep)
  exact ⟨C_0, m_1, hC0_lo, hC0_hi, hm1_eq, fun j i => emb (S_0 j i),
    fun j => hemb.comp (hS0 j), fun B hB => hbal B hB⟩

/-- Layer 3 (`Pass 1`) inner target side `N_2s_p1(C0, m1)` (with `L_out := wall1_M_Pass2`). -/
def wall1_N2s_p1 (C0 m1 : ℕ) : ℕ := max wall1_Msym (stage2_M_req C0 m1 wall1_M_Pass2)

lemma wall1_N2s_p1_ge_2 (C0 m1 : ℕ) : 2 ≤ wall1_N2s_p1 C0 m1 :=
  le_trans wall1_Msym_ge (le_max_left _ _)

/-- Layer 3 `h0`-regularization side. -/
def wall1_Nh0_p1 (C0 m1 : ℕ) : ℕ :=
  max 2 (Classical.choose (lex_ramsey_hereditary (wall1_N2s_p1 C0 m1) (stage2_Ch_req C0)
    (wall1_N2s_p1_ge_2 C0 m1) (by linarith [stage2_Ch_req_ge_1000 C0])))

/-- Layer 3 `phiMinU` extremal-ratio regularization side. -/
def wall1_Nphi_p1 (C0 m1 : ℕ) : ℕ :=
  max wall1_Msym (Classical.choose (lex_ramsey_extremal_ratio (wall1_Nh0_p1 C0 m1) (le_max_left _ _)))

/-- Layer 3 `h4`-regularization side (on `Nphi_p1 + 2` so interior `[1, Nphi_p1]³` has 1-slice margin!). -/
def wall1_Nh4_p1 (C0 m1 : ℕ) : ℕ :=
  Classical.choose (lex_ramsey_hereditary (wall1_Nphi_p1 C0 m1 + 2) (stage2_Ch_req C0 + 1)
    (by have := wall1_Msym_ge; dsimp only [wall1_Nphi_p1]; omega)
    (by linarith [stage2_Ch_req_ge_1000 C0]))

/-- Layer 3 request function `L_req^{Pass1}(C0, m1)`. -/
def wall1_Lreq_Pass1 (C0 m1 : ℕ) : ℕ := wall1_Nh4_p1 C0 m1 + 2

/-- Master Two-Slice Obstruction Threshold `M_2s := max 2 (M_W1(L_req^{Pass1}))`. -/
def wall1_M_2s : ℕ :=
  max 2 (Classical.choose (stage1_balanced_box_extraction wall1_Lreq_Pass1))

/-! ### Part 3: Reusable Two-Box Pinned-Pullback Helper -/

/-- Given the output of `stage2_single_pass_subcase2b` on `E_G` (`N_G`), picks TWO disjoint
`wall1_m2³` boxes `G_bot, G_top` inside `H_star` separated by `≥ 2` steps along `k_c`,
and runs `stage2_subcase2b_extract_pinned_box` on EACH to obtain two pinned pairs
`(a1 < b1)` and `(a2 < b2)` in `H_star` with `(b1 k_c).1 + 2 ≤ (a2 k_c).1`! -/
private lemma wall1_extract_two_k_sep_pinned {T : UltraTree} {m1 C0 L_out : ℕ}
    (hm1 : 25 ≤ m1)
    {E_G : (Fin 3 → Fin (stage2_N_G m1 L_out)) → Bool → ShapeEllipseU T}
    {sB : T.carrier} (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (hEG_hom : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E_G x a).toSet ⊆ (E_G y b).toSet)
    (hEG_disk : ∀ z, (E_G z true).toSet ⊆ unitDisk2DU T)
    (hEG_nd : ∀ z, (E_G z true).nearDisk sB)
    (hEG_bal : ∀ (B : Fin 3 → Fin m1 → Fin (stage2_N_G m1 L_out)), (∀ j, StrictMono (B j)) →
      M2Box (by omega : 1 ≤ m1) E_G B ≤
        ofReal T (C0 : ℝ) * (A0Box (by omega : 1 ≤ m1) E_G B +
          sqrtU T (a4Box (by omega : 1 ≤ m1) E_G B * A0Box (by omega : 1 ≤ m1) E_G B)))
    {k4 : Fin 3} {Ch_G : ℝ} {isGrow4 : Bool}
    (hCh_G : 1000 ≤ Ch_G)
    (hlex0_G : IsLexFactor T (stage2_N_G m1 L_out) (fun z => (E_G z true).supportFn (0, 1)) k4 1 Ch_G isGrow4)
    (hlex4_G : IsLexFactor T (stage2_N_G m1 L_out) (fun z => (E_G z true).supportFn (0, -1)) k4 1 Ch_G isGrow4)
    {off : Fin 3 → ℕ} (hoff : ∀ j, off j + stage2_L_core m1 L_out ≤ stage2_N1 m1 L_out)
    {rG sTilde : T.carrier} {θ0 : ℝ}
    (hrG_pos : 0 < rG) (hrG_inf : IsInfinitesimal rG)
    (hsT0 : 0 ≤ sTilde) (hsT_inf : IsInfinitesimal sTilde)
    (hR4_edge : ∀ (p q : Fin 3 → Fin (stage2_N_G m1 L_out)), p ≤ q → (p k4).1 < (q k4).1 →
      (∀ i, 1 ≤ (p i).1 ∧ (p i).1 + 1 < stage2_N_G m1 L_out) →
      (∀ i, 1 ≤ (q i).1 ∧ (q i).1 + 1 < stage2_N_G m1 L_out) →
      let d0 := (E_G q true).supportFn (0, 1) - (E_G p true).supportFn (0, 1)
      let d4 := (E_G q true).supportFn (0, -1) - (E_G p true).supportFn (0, -1)
      0 < d0 ∧ 0 < d4 ∧
      (1 / (4 * ofReal T (stage2_K4_req C0) ^ 3)) * rG ^ 4 * d4 ≤ d0 ∧
      d0 ≤ (4 * ofReal T (stage2_K4_req C0) ^ 3) * rG ^ 4 * d4)
    (e_top : ShapeEllipseU T) (htopB : e_top.toSet ⊆ unitDisk2DU T)
    (H_star : Fin 3 → Fin (stage2_L_core m1 L_out) → Fin (stage2_N_G m1 L_out))
    (hH_def : ∀ j i, H_star j i = ⟨m1 + 1 + (off j + i.1), by
      have h1 : stage2_N1 m1 L_out + 2 * m1 + 2 ≤ stage2_N_G m1 L_out := le_max_right _ _
      have h2 := hoff j; omega⟩)
    (htop_H : ∀ (x : Fin 3 → Fin (stage2_L_core m1 L_out)) (b : Bool),
      (E_G (fun j => H_star j (x j)) b).toSet ⊆ e_top.toSet)
    (hH_props : ∀ x : Fin 3 → Fin (stage2_L_core m1 L_out),
      IsLittleO (1 - (e_top.northNorm (E_G (fun j => H_star j (x j)) true)).supportFn (0, 1)) (rG ^ 2) ∧
      IsInfinitesimal (1 - (e_top.northNorm (E_G (fun j => H_star j (x j)) true)).supportFn (0, -1)) ∧
      (boostShapeEllipseU (e_top.northNorm (E_G (fun j => H_star j (x j)) true)) rG
        (by rw [← northNorm_self]; exact northNorm_subset_mono _ (htop_H x true)) hrG_pos).nearDisk sTilde)
    (hceil_H : ∀ top_x : Fin 3 → Fin (stage2_L_core m1 L_out),
      IsLittleO sTilde (dualScale
        ((boostShapeEllipseU (e_top.northNorm (E_G (fun j => H_star j (top_x j)) false)) rG
          (by rw [← northNorm_self]; exact northNorm_subset_mono _ (htop_H top_x false)) hrG_pos).rotate (ofReal T θ0))))
    (hwit_H : ∀ (y z : Fin 3 → Fin (stage2_L_core m1 L_out)) (u : T.carrier × T.carrier),
      u.1 ^ 2 + u.2 ^ 2 = 1 →
      ((boostShapeEllipseU (e_top.northNorm (E_G (fun j => H_star j (z j)) true)) rG
          (by rw [← northNorm_self]; exact northNorm_subset_mono _ (htop_H z true)) hrG_pos).rotate (ofReal T θ0)).supportFn u <
      ((boostShapeEllipseU (e_top.northNorm (E_G (fun j => H_star j (y j)) false)) rG
          (by rw [← northNorm_self]; exact northNorm_subset_mono _ (htop_H y false)) hrG_pos).rotate (ofReal T θ0)).supportFn u →
      u ≠ (0, -1) ∧ IsInfinitesimal (u.1 / (1 + u.2)))
    (k_c : Fin 3) :
    ∃ (xa1 xb1 xa2 xb2 : Fin 3 → Fin (stage2_L_core m1 L_out)),
      (∀ j, xa1 j < xb1 j) ∧ (∀ j, xa2 j < xb2 j) ∧
      (xb1 k_c).1 + 2 ≤ (xa2 k_c).1 ∧
      ∀ p ∈ ({(xa1, xb1), (xa2, xb2)} : Finset _),
        let a'' : Fin 3 → Fin (stage2_N_G m1 L_out) := fun j => H_star j (p.1 j)
        let b'' : Fin 3 → Fin (stage2_N_G m1 L_out) := fun j => H_star j (p.2 j)
        let t_a := boostShapeEllipseU (e_top.northNorm (E_G a'' true)) rG
          (by rw [← northNorm_self]; exact northNorm_subset_mono _ (htop_H p.1 true)) hrG_pos
        let t_b := boostShapeEllipseU (e_top.northNorm (E_G b'' true)) rG
          (by rw [← northNorm_self]; exact northNorm_subset_mono _ (htop_H p.2 true)) hrG_pos
        let Λ'' := t_b.supportFn (0, -1) - t_a.supportFn (0, -1)
        0 < Λ'' ∧
        IsLittleO ((t_b.rotate (ofReal T θ0)).northNorm (t_a.rotate (ofReal T θ0))).dualCoeff0 Λ'' ∧
        IsLittleO (max 0 ((t_b.rotate (ofReal T θ0)).northNorm (t_a.rotate (ofReal T θ0))).dualCoeff2) Λ'' := by
  have hLc_m2 : 2 * wall1_m2 + 3 ≤ stage2_L_core m1 L_out := stage2_L_core_ge_m2 m1 L_out
  have hN1_NG : stage2_N1 m1 L_out + 2 * m1 + 2 ≤ stage2_N_G m1 L_out := le_max_right _ _
  have hm2_4 : 4 ≤ wall1_m2 := wall1_m2_ge_4
  -- Helper to extract one pinned box from any `StrictMono` `sub : Fin 3 → Fin wall1_m2 → Fin L_c`!
  have hex_one : ∀ (sub : Fin 3 → Fin wall1_m2 → Fin (stage2_L_core m1 L_out)),
      (∀ j, StrictMono (sub j)) →
      ∃ (ia ib : Fin 3 → Fin wall1_m2), (∀ j, ia j < ib j) ∧
        let xa : Fin 3 → Fin (stage2_L_core m1 L_out) := fun j => sub j (ia j)
        let xb : Fin 3 → Fin (stage2_L_core m1 L_out) := fun j => sub j (ib j)
        let a'' : Fin 3 → Fin (stage2_N_G m1 L_out) := fun j => H_star j (xa j)
        let b'' : Fin 3 → Fin (stage2_N_G m1 L_out) := fun j => H_star j (xb j)
        let t_a := boostShapeEllipseU (e_top.northNorm (E_G a'' true)) rG
          (by rw [← northNorm_self]; exact northNorm_subset_mono _ (htop_H xa true)) hrG_pos
        let t_b := boostShapeEllipseU (e_top.northNorm (E_G b'' true)) rG
          (by rw [← northNorm_self]; exact northNorm_subset_mono _ (htop_H xb true)) hrG_pos
        let Λ'' := t_b.supportFn (0, -1) - t_a.supportFn (0, -1)
        0 < Λ'' ∧
        IsLittleO ((t_b.rotate (ofReal T θ0)).northNorm (t_a.rotate (ofReal T θ0))).dualCoeff0 Λ'' ∧
        IsLittleO (max 0 ((t_b.rotate (ofReal T θ0)).northNorm (t_a.rotate (ofReal T θ0))).dualCoeff2) Λ'' := by
    intro sub hsub
    let G' : Fin 3 → Fin wall1_m2 → Fin (stage2_N_G m1 L_out) := fun j i => H_star j (sub j i)
    have hG' : ∀ j, StrictMono (G' j) := fun j a b hab => by
      dsimp only [G']; rw [hH_def, hH_def]; simp only [Fin.lt_def]
      have := hsub j hab; simp only [Fin.lt_def] at this; omega
    have hG'_mgn : ∀ j, m1 + 1 ≤ (G' j ⟨0, by omega⟩).1 ∧ (G' j ⟨wall1_m2 - 1, by omega⟩).1 + m1 + 1 < stage2_N_G m1 L_out := fun j => by
      dsimp only [G']; rw [hH_def, hH_def]; dsimp only; have := hoff j; have := (sub j ⟨wall1_m2 - 1, by omega⟩).2; omega
    obtain ⟨ia, ib, hlt, hΛ, _, hA0, hM2⟩ := stage2_subcase2b_extract_pinned_box (by omega : 4 ≤ m1) (by omega : 4 ≤ stage2_N_G m1 L_out)
      hEG_hom hEG_disk hsB0 hsB_inf hEG_nd (Nat.cast_nonneg C0) hEG_bal hCh_G hlex0_G hlex4_G
      (stage2_K4_req_ge_2 C0) (pow_pos hrG_pos 4) hR4_edge e_top htopB G' hG' hG'_mgn
      (fun x b => htop_H (fun j => sub j (x j)) b) hrG_pos hrG_inf rfl
      (fun x => (hH_props (fun j => sub j (x j))).1)
      (fun x => (hH_props (fun j => sub j (x j))).2.1)
      hsT0 hsT_inf
      (fun x => (hH_props (fun j => sub j (x j))).2.2)
      (hceil_H (fun j => sub j ⟨wall1_m2 - 1, by omega⟩))
      (fun y z u hu hsep => hwit_H (fun j => sub j (y j)) (fun j => sub j (z j)) u hu hsep)
    exact ⟨ia, ib, hlt, hΛ, hA0, hM2⟩
  let sub1 : Fin 3 → Fin wall1_m2 → Fin (stage2_L_core m1 L_out) := fun _ i => ⟨i.1, by omega⟩
  let sub2 : Fin 3 → Fin wall1_m2 → Fin (stage2_L_core m1 L_out) := fun j i =>
    if j = k_c then ⟨wall1_m2 + 2 + i.1, by omega⟩ else ⟨i.1, by omega⟩
  have hsub1 : ∀ j, StrictMono (sub1 j) := fun _ _ _ h => h
  have hsub2 : ∀ j, StrictMono (sub2 j) := fun j a b h => by
    dsimp only [sub2]; split_ifs <;> (simp only [Fin.lt_def] at h ⊢; omega)
  obtain ⟨ia1, ib1, hlt1, hp1⟩ := hex_one sub1 hsub1
  obtain ⟨ia2, ib2, hlt2, hp2⟩ := hex_one sub2 hsub2
  refine ⟨fun j => sub1 j (ia1 j), fun j => sub1 j (ib1 j), fun j => sub2 j (ia2 j), fun j => sub2 j (ib2 j),
    fun j => hsub1 j (hlt1 j), fun j => hsub2 j (hlt2 j), ?_, ?_⟩
  · dsimp only [sub1, sub2]; simp only [↓reduceIte]; have := (ib1 k_c).2; omega
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hp1
    · exact hp2

/-! ### Part 4: Master Two-Slice Obstruction Theorem (`thm_4_2_wall1`, Interface #2) -/

set_option maxHeartbeats 3200000 in
/-- **Theorem 4.2 (`thm:wall1`, Interface #2):** Master Two-Slice Obstruction Theorem.
There exists a finite integer `M_2s ≥ 2` such that no `T : UltraTree` admits a Minimal Two-Slice
Configuration `IsMinimalTwoSliceConfig T M_2s E`. -/
theorem thm_4_2_wall1 :
    ∃ M_2s : ℕ, 2 ≤ M_2s ∧
      ∀ (T : UltraTree) (E : (Fin 3 → Fin M_2s) → Bool → ShapeEllipseU T),
        IsMinimalTwoSliceConfig T M_2s E → False := by
  classical
  refine ⟨wall1_M_2s, le_max_left _ _, fun T E hcfg => ?_⟩
  -- Step 1: Unpack `IsMinimalTwoSliceConfig` and extract Stage 1 balanced subgrid `S0` (Pass 1)!
  let M_2s := wall1_M_2s
  have hM2s_ge2 : 2 ≤ M_2s := le_max_left _ _
  have hom := hcfg.order_emb
  set top_all : Fin 3 → Fin M_2s := fun _ => ⟨M_2s - 1, by omega⟩
  have hdisk : ∀ z, (E z true).toSet ⊆ unitDisk2DU T := fun z => by
    rw [← unitDisk_toSet, ← hcfg.top_B_unit]
    exact (hom z top_all true true).mp ⟨fun j => by change (z j).1 ≤ M_2s - 1; omega, Or.inr rfl⟩
  obtain ⟨sB, hsB0, hsB_inf, hnd, hsB_o_C4⟩ := hcfg.has_sliceB_scale
  have hceil_all : IsLittleO sB (dualScale (E top_all false)) := by
    have hC4_pos : 0 < (E top_all false).dualCoeff4 := hcfg.topA_C4_pos
    have hC4_le : (E top_all false).dualCoeff4 ≤ dualScale (E top_all false) := by
      unfold dualScale
      exact le_trans (le_abs_self _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hds_pos : 0 < dualScale (E top_all false) := lt_of_lt_of_le hC4_pos hC4_le
    rw [isLittleO_pos_iff hsB0 hds_pos]; intro C hC
    exact le_trans ((isLittleO_pos_iff hsB0 hC4_pos).mp hsB_o_C4 C hC) hC4_le
  have hwit_all : ∀ y z u, u.1 ^ 2 + u.2 ^ 2 = 1 → (E z true).supportFn u < (E y false).supportFn u →
      u ≠ (0, -1) ∧ IsInfinitesimal (u.1 / (1 + u.2)) := fun y z u hu hsep => lem_4_1_w1_loc hcfg hu hsep
  -- Embed `M_W1_p1` at the top corner of `wall1_M_2s` and apply `stage1_balanced_box_extraction wall1_Lreq_Pass1`!
  set M_W1_p1 := Classical.choose (stage1_balanced_box_extraction wall1_Lreq_Pass1)
  obtain ⟨C_max1, hMW1_p1, _, hspec1⟩ := Classical.choose_spec (stage1_balanced_box_extraction wall1_Lreq_Pass1)
  have hMW1_le : M_W1_p1 ≤ M_2s := le_max_right _ _
  let emb1 : Fin M_W1_p1 → Fin M_2s := fun i => ⟨M_2s - M_W1_p1 + i.1, by omega⟩
  have hemb1 : StrictMono emb1 := fun a b h => by simp only [emb1, Fin.lt_def] at h ⊢; omega
  have htop_emb1 : (fun _ : Fin 3 => emb1 ⟨M_W1_p1 - 1, by omega⟩) = top_all := by
    ext j; simp only [emb1, top_all, Fin.ext_iff]; omega
  obtain ⟨C0, m1, hC0_100, _, hm1_eq, S0_raw, hS0_raw, hbal_raw⟩ :=
    hspec1 T (fun x b => E (fun j => emb1 (x j)) b) sB hsB0 hsB_inf
      (fun x y a b => by
        rw [← hom]; exact and_congr_left' ⟨fun h j => hemb1.monotone (h j), fun h j => hemb1.le_iff_le.mp (h j)⟩)
      (fun z => hdisk _) (fun z => hnd _)
      (by rw [htop_emb1]; exact hceil_all)
      (fun y z u hu hsep => hwit_all _ _ u hu hsep)
  have hm1_25 : 25 ≤ m1 := by
    rcases hm1_eq with rfl | rfl
    · exact le_trans mCoreHQ_ge_25 (by have := stage1_Ms_ge; omega)
    · exact le_trans mCoreHQ_ge_25 stage1_Mhuge_ge_mCore
  have hm1_pos : 1 ≤ m1 := by omega
  -- Drop 1-slice outer shell of `S0_raw` to get `E_0` on `[N_h4_p1]³` with EVERY `m1`-box balanced!
  let N_h4_1 := wall1_Nh4_p1 C0 m1
  let N_phi_1 := wall1_Nphi_p1 C0 m1
  let N_h0_1 := wall1_Nh0_p1 C0 m1
  let N_2s_1 := wall1_N2s_p1 C0 m1
  obtain ⟨hS0_int, hbal_0⟩ := stage1_drop_shell_balanced hm1_pos
    (S0 := fun j i => emb1 (S0_raw j i)) (fun j => hemb1.comp (hS0_raw j)) (fun B hB => hbal_raw B hB)
  let S0_int : Fin 3 → Fin N_h4_1 → Fin M_2s := fun j i => emb1 (S0_raw j ⟨i.1 + 1, by change i.1 + 1 < N_h4_1 + 2; have := i.2; omega⟩)
  let E_0 : (Fin 3 → Fin N_h4_1) → Bool → ShapeEllipseU T := fun x b => E (fun j => S0_int j (x j)) b
  have hE0_hom : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E_0 x a).toSet ⊆ (E_0 y b).toSet := fun x y a b => by
    dsimp only [E_0]; rw [← hom]
    exact and_congr_left' ⟨fun h j => (hS0_int j).monotone (h j), fun h j => (hS0_int j).le_iff_le.mp (h j)⟩
  -- Step 2: Regularize `h_4` on `E_0` via `lex_ramsey_hereditary (N_phi_1 + 2) (stage2_Ch_req C0 + 1)`!
  have hNphi_ge_Msym : wall1_Msym ≤ N_phi_1 + 2 := le_trans (le_max_left _ _) (Nat.le_add_right _ 2)
  have hCh1_ge10 : 10 ≤ stage2_Ch_req C0 + 1 := by
    linarith [stage2_Ch_req_ge_1000 C0]
  have hlex4_spec := (Classical.choose_spec (lex_ramsey_hereditary (N_phi_1 + 2) (stage2_Ch_req C0 + 1)
    (by have := wall1_Msym_ge; omega) hCh1_ge10)).2
  have hE0_mon4 : Monotone (fun z => (E_0 z true).supportFn (0, -1)) := fun x y hxy =>
    (subset_iff_supportFn_le T _ _).mp ((hE0_hom x y true true).mp ⟨hxy, Or.inr rfl⟩) (0, -1)
  obtain ⟨ι4, k4, sgn4, isGrow4, hι4_mono, hsgn4_eq, hlex4_G0⟩ :=
    hlex4_spec T (fun z => (E_0 z true).supportFn (0, -1)) (fun ι hι =>
      supportFn_not_const_of_ge_Msym hNphi_ge_Msym (fun x => E_0 (fun j => ι j (x j)) true)
        (fun x y =>
          Iff.trans
            ⟨fun h => ⟨fun j => (hι j).monotone (h j), Or.inr rfl⟩,
             fun ⟨h, _⟩ j => (hι j).le_iff_le.mp (h j)⟩
            (hE0_hom (fun j => ι j (x j)) (fun j => ι j (y j)) true true))
        (0, -1) (by norm_num))
  have hsgn4_1 : sgn4 = 1 := hsgn4_eq hE0_mon4
  subst hsgn4_1
  let E_G0 : (Fin 3 → Fin (N_phi_1 + 2)) → Bool → ShapeEllipseU T := fun x b => E_0 (fun j => ι4 j (x j)) b
  have hEG0_hom : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E_G0 x a).toSet ⊆ (E_G0 y b).toSet := fun x y a b =>
    Iff.trans
      (and_congr_left' ⟨fun h j => (hι4_mono j).monotone (h j), fun h j => (hι4_mono j).le_iff_le.mp (h j)⟩)
      (hE0_hom (fun j => ι4 j (x j)) (fun j => ι4 j (y j)) a b)
  have hEG0_mono : ∀ x y, x ≤ y → (E_G0 x true).toSet ⊆ (E_G0 y true).toSet := fun x y h => (hEG0_hom x y true true).mp ⟨h, Or.inr rfl⟩
  have hEG0_mon4 : ∀ x y, x ≤ y → (E_G0 x true).supportFn (0, -1) ≤ (E_G0 y true).supportFn (0, -1) := fun x y h =>
    (subset_iff_supportFn_le T _ _).mp (hEG0_mono x y h) (0, -1)
  -- Step 3: Define interior shift `sh`, canonical `G_0`-unit `k4`-edge `(eUnitLo, eUnitHi)`, and `φ_fn := phiMinU`!
  let sh : (Fin 3 → Fin N_phi_1) → (Fin 3 → Fin (N_phi_1 + 2)) := fun x j => ⟨(x j).1 + 1, by have := (x j).2; omega⟩
  let eUnitLo : (Fin 3 → Fin N_phi_1) → (Fin 3 → Fin (N_phi_1 + 2)) := fun x =>
    eOrigLo k4 isGrow4 (sh x) (by change 1 ≤ (x k4).1 + 1; omega)
  let eUnitHi : (Fin 3 → Fin N_phi_1) → (Fin 3 → Fin (N_phi_1 + 2)) := fun x =>
    eOrigHi k4 isGrow4 (sh x) (by change (x k4).1 + 1 + 1 < N_phi_1 + 2; have := (x k4).2; omega)
  let φ_fn : (Fin 3 → Fin N_phi_1) → T.carrier := fun x =>
    phiMinU T (E_G0 (eUnitLo x) true) (E_G0 (eUnitHi x) true)
  -- Key interior-edge dominance on `G_0`: for ANY `a_p, b_p : Fin 3 → Fin N_phi_1` with `∀ j, a_p j < b_p j`,
  -- setting `x_dom := if isGrow4 then b_p else a_p`, `(eUnitLo x_dom, eUnitHi x_dom)` lies in `[sh a_p, sh b_p]`
  -- AND `f_{eUnit}(0, -1) ≥ (10 / 11) * f_{sh a_p → sh b_p}(0, -1)`!
  have heUnit_dom : ∀ (a_p b_p : Fin 3 → Fin N_phi_1), (∀ j, a_p j < b_p j) →
      let x_dom := if isGrow4 then b_p else a_p
      sh a_p ≤ eUnitLo x_dom ∧ eUnitLo x_dom ≤ eUnitHi x_dom ∧ eUnitHi x_dom ≤ sh b_p ∧
      (10 / 11 : T.carrier) * ((E_G0 (sh b_p) true).supportFn (0, -1) - (E_G0 (sh a_p) true).supportFn (0, -1)) ≤
        (E_G0 (eUnitHi x_dom) true).supportFn (0, -1) - (E_G0 (eUnitLo x_dom) true).supportFn (0, -1) := by
    intro a_p b_p hlt
    dsimp only
    set x_dom := if isGrow4 then b_p else a_p
    have h12 : eUnitLo x_dom ≤ eUnitHi x_dom := eOrigLo_le_eOrigHi k4 isGrow4 (sh x_dom) _ _
    have hlo_le : sh a_p ≤ eUnitLo x_dom := by
      cases hG : isGrow4 <;> intro j
      · simp only [x_dom, eUnitLo, eOrigLo, hG, Bool.false_eq_true, ↓reduceIte]; exact le_rfl
      · simp only [x_dom, eUnitLo, eOrigLo, hG, ↓reduceIte]
        by_cases hj : j = k4
        · subst j; simp only [Function.update_self, sh, Fin.le_def]; have := hlt k4; simp only [Fin.lt_def] at this; omega
        · simp only [Function.update_of_ne hj, sh, Fin.le_def]; have := (hlt j).le; simp only [Fin.le_def] at this; omega
    have hhi_le : eUnitHi x_dom ≤ sh b_p := by
      cases hG : isGrow4 <;> intro j
      · simp only [x_dom, eUnitHi, eOrigHi, hG, Bool.false_eq_true, ↓reduceIte]
        by_cases hj : j = k4
        · subst j; simp only [Function.update_self, sh, Fin.le_def]; have := hlt k4; simp only [Fin.lt_def] at this; omega
        · simp only [Function.update_of_ne hj, sh, Fin.le_def]; have := (hlt j).le; simp only [Fin.le_def] at this; omega
      · simp only [x_dom, eUnitHi, eOrigHi, hG, ↓reduceIte]; exact le_rfl
    have hCh_1000 : 1000 ≤ stage2_Ch_req C0 + 1 := by
      linarith [stage2_Ch_req_ge_1000 C0]
    have hlt_unit : (eUnitLo x_dom k4).1 < (eUnitHi x_dom k4).1 := by
      cases hG : isGrow4 <;> simp only [eUnitLo, eUnitHi, eOrigLo, eOrigHi, hG, Bool.false_eq_true, ↓reduceIte, Function.update_self, sh] <;> omega
    have hcomp := (lex_monotone_box_span_compare hCh_1000 hlex4_G0 hEG0_mon4
      (eUnitLo x_dom) (eUnitHi x_dom) (sh a_p) (sh b_p) h12 hlt_unit
      (fun j => by simp only [sh, Fin.le_def]; have := (hlt j).le; simp only [Fin.le_def] at this; omega)
      (by cases hG : isGrow4 <;> simp only [hG, Bool.false_eq_true, ↓reduceIte, sh] <;> have := (b_p k4).2 <;> omega)).2.1
      (by
        cases hG : isGrow4 <;> simp only [x_dom, eUnitLo, eUnitHi, eOrigLo, eOrigHi, hG, Bool.false_eq_true, ↓reduceIte, sh]
        · exact le_rfl
        · exact le_rfl)
    exact ⟨hlo_le, h12, hhi_le, by linarith only [hcomp]⟩
  -- Step 4: Regularize `φ_fn` via `lex_ramsey_extremal_ratio N_h0_1`!
  let N_phi_raw := Classical.choose (lex_ramsey_extremal_ratio N_h0_1 (le_max_left _ _))
  have hNphi_le : N_phi_raw ≤ N_phi_1 := le_max_right _ _
  have hphi_spec := (Classical.choose_spec (lex_ramsey_extremal_ratio N_h0_1 (le_max_left _ _))).2
  let lift_phi : (Fin 3 → Fin N_phi_raw) → (Fin 3 → Fin N_phi_1) := fun x j => ⟨(x j).1, lt_of_lt_of_le (x j).2 hNphi_le⟩
  obtain ⟨ι_phi_raw, k_c, wStar_raw, hι_phi_raw, hphi_dich⟩ := hphi_spec T (fun x => φ_fn (lift_phi x))
  let ι_phi : Fin 3 → Fin N_h0_1 → Fin N_phi_1 := fun j i => ⟨(ι_phi_raw j i).1, lt_of_lt_of_le (ι_phi_raw j i).2 hNphi_le⟩
  have hι_phi : ∀ j, StrictMono (ι_phi j) := fun j a b h => hι_phi_raw j h
  set φ_star : T.carrier := φ_fn (lift_phi wStar_raw)
  -- Step 5: Regularize `h_0` via `lex_ramsey_hereditary N_2s_1 (stage2_Ch_req C0)`!
  let N_h0_raw := Classical.choose (lex_ramsey_hereditary N_2s_1 (stage2_Ch_req C0)
    (wall1_N2s_p1_ge_2 C0 m1) (by linarith [stage2_Ch_req_ge_1000 C0]))
  have hNh0_le : N_h0_raw ≤ N_h0_1 := le_max_right _ _
  have hh0_spec := (Classical.choose_spec (lex_ramsey_hereditary N_2s_1 (stage2_Ch_req C0)
    (wall1_N2s_p1_ge_2 C0 m1) (by linarith [stage2_Ch_req_ge_1000 C0]))).2
  let lift_h0 : (Fin 3 → Fin N_h0_raw) → (Fin 3 → Fin N_h0_1) := fun x j => ⟨(x j).1, lt_of_lt_of_le (x j).2 hNh0_le⟩
  let E_h0 : (Fin 3 → Fin N_h0_raw) → Bool → ShapeEllipseU T := fun x b =>
    E_G0 (sh (fun j => ι_phi j (lift_h0 x j))) b
  have hEh0_hom : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E_h0 x a).toSet ⊆ (E_h0 y b).toSet := fun x y a b => by
    dsimp only [E_h0, sh, lift_h0]; rw [← hEG0_hom]
    exact and_congr_left' ⟨fun h j => by simp only [Fin.le_def]; have := (hι_phi j).monotone (show (⟨(x j).1, lt_of_lt_of_le (x j).2 hNh0_le⟩ : Fin N_h0_1) ≤ ⟨(y j).1, lt_of_lt_of_le (y j).2 hNh0_le⟩ from h j); simp only [Fin.le_def] at this; omega,
      fun h j => by
        have h1 : ι_phi j ⟨(x j).1, lt_of_lt_of_le (x j).2 hNh0_le⟩ ≤ ι_phi j ⟨(y j).1, lt_of_lt_of_le (y j).2 hNh0_le⟩ := by
          have := h j; simp only [Fin.le_def] at this ⊢; omega
        exact (hι_phi j).le_iff_le.mp h1⟩
  have hEh0_mon0 : Monotone (fun z => (E_h0 z true).supportFn (0, 1)) := fun x y hxy =>
    (subset_iff_supportFn_le T _ _).mp ((hEh0_hom x y true true).mp ⟨hxy, Or.inr rfl⟩) (0, 1)
  obtain ⟨ι_h0, k0, sgn0, isGrow0, hι_h0, hsgn0_eq, hlex0_S⟩ :=
    hh0_spec T (fun z => (E_h0 z true).supportFn (0, 1)) (fun ι hι =>
      supportFn_not_const_of_ge_Msym (le_max_left _ _) (fun x => E_h0 (fun j => ι j (x j)) true)
        (fun x y => by
          rw [← hEh0_hom _ _ true true]
          exact ⟨fun h => ⟨fun j => (hι j).monotone (h j), Or.inr rfl⟩,
                 fun ⟨h, _⟩ j => (hι j).le_iff_le.mp (h j)⟩)
        (0, 1) (by norm_num))
  have hsgn0_1 : sgn0 = 1 := hsgn0_eq hEh0_mon0
  subst hsgn0_1
  -- Compose Pass-1 embedding `S_to_h0 : Fin 3 → Fin N_2s_1 → Fin N_h0_1`, `S_to_phi`, `S_to_G0`, `S_to_0`!
  let S_to_h0 : Fin 3 → Fin N_2s_1 → Fin N_h0_1 := fun j i => ⟨(ι_h0 j i).1, lt_of_lt_of_le (ι_h0 j i).2 hNh0_le⟩
  have hS_to_h0 : ∀ j, StrictMono (S_to_h0 j) := fun j a b h => hι_h0 j h
  let S_to_phi : Fin 3 → Fin N_2s_1 → Fin N_phi_1 := fun j i => ι_phi j (S_to_h0 j i)
  have hS_to_phi : ∀ j, StrictMono (S_to_phi j) := fun j => (hι_phi j).comp (hS_to_h0 j)
  let S_to_G0 : Fin 3 → Fin N_2s_1 → Fin (N_phi_1 + 2) := fun j i => ⟨(S_to_phi j i).1 + 1, by have := (S_to_phi j i).2; omega⟩
  have hS_to_G0 : ∀ j, StrictMono (S_to_G0 j) := fun j a b h => by
    simp only [S_to_G0, Fin.lt_def]; have := hS_to_phi j h; simp only [Fin.lt_def] at this; omega
  let S_to_0 : Fin 3 → Fin N_2s_1 → Fin N_h4_1 := fun j i => ι4 j (S_to_G0 j i)
  have hS_to_0 : ∀ j, StrictMono (S_to_0 j) := fun j => (hι4_mono j).comp (hS_to_G0 j)
  let E_S : (Fin 3 → Fin N_2s_1) → Bool → ShapeEllipseU T := fun x b => E_0 (fun j => S_to_0 j (x j)) b
  have hES_hom : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E_S x a).toSet ⊆ (E_S y b).toSet := fun x y a b => by
    dsimp only [E_S]; rw [← hE0_hom]
    exact and_congr_left' ⟨fun h j => (hS_to_0 j).monotone (h j), fun h j => (hS_to_0 j).le_iff_le.mp (h j)⟩
  have hES_ceil : IsLittleO sB (dualScale (E_S (fun _ => ⟨N_2s_1 - 1, by have := wall1_N2s_p1_ge_2 C0 m1; omega⟩) false)) := by
    have hsub : (E_S (fun _ => ⟨N_2s_1 - 1, by have := wall1_N2s_p1_ge_2 C0 m1; omega⟩) false).toSet ⊆ (E top_all false).toSet :=
      (hom _ _ false false).mp ⟨fun j => by change (S0_int j _).1 ≤ M_2s - 1; omega, Or.inl rfl⟩
    have htopB : (E top_all false).toSet ⊆ unitDisk2DU T :=
      ((hom top_all top_all false true).mp ⟨le_rfl, Or.inl rfl⟩).trans (hdisk top_all)
    exact isLittleO_dualScale_of_subset _ _ sB hsB0 hsB_inf hsub htopB hceil_all
  have hlex4_S : IsLexFactor T N_2s_1 (fun z => (E_S z true).supportFn (0, -1)) k4 1 (stage2_Ch_req C0) isGrow4 := by
    have h := hlex4_G0.restrict (by linarith [stage2_Ch_req_ge_1000 C0]) S_to_G0 hS_to_G0
    simpa [E_S, E_G0, S_to_0] using h
  -- Step 6: Run Pass 1 `stage2_single_pass_subcase2b` with `L_out := wall1_M_Pass2`!
  obtain ⟨hk0_eq, hgr0_eq, G1, off1, rG1, sT1, a4G1, w0_1, θ0_1, hG1_mono, hoff1,
    hrG1_pos, hrG1_inf, hsT1_0, hsT1_inf, ha4G1_0, ha4G1_inf, hw0_1, hθ0_1_c, hθ0_1_s,
    hlex0_G1, hlex4_G1, hR4_G1, htop_H1, hH1_props, hceil_H1, hwit_H1⟩ :=
    stage2_single_pass_subcase2b (L_out := wall1_M_Pass2) hm1_25 (le_max_right _ _) E_S
      sB hsB0 hsB_inf hES_hom (fun _ => hdisk _) (fun _ => hnd _) hES_ceil
      (fun _ _ u hu hsep => hwit_all _ _ u hu hsep)
      (fun B hB => hbal_0 (fun j i => S_to_0 j (B j i)) (fun j => (hS_to_0 j).comp (hB j)))
      le_rfl hlex4_S hlex0_S
  -- Set up Pass 1 aliases
  let N_G1 := stage2_N_G m1 wall1_M_Pass2
  let N1_1 := stage2_N1 m1 wall1_M_Pass2
  let L_c1 := stage2_L_core m1 wall1_M_Pass2
  let E_G1 : (Fin 3 → Fin N_G1) → Bool → ShapeEllipseU T := fun x b => E_S (fun j => G1 j (x j)) b
  have hEG1_hom : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E_G1 x a).toSet ⊆ (E_G1 y b).toSet := fun x y a b =>
    Iff.trans
      (and_congr_left' ⟨fun h j => (hG1_mono j).monotone (h j), fun h j => (hG1_mono j).le_iff_le.mp (h j)⟩)
      (hES_hom (fun j => G1 j (x j)) (fun j => G1 j (y j)) a b)
  have hEG1_mono : ∀ x y, x ≤ y → (E_G1 x true).toSet ⊆ (E_G1 y true).toSet := fun x y h => (hEG1_hom x y true true).mp ⟨h, Or.inr rfl⟩
  let top_int1 : Fin 3 → Fin N_G1 := fun _ => ⟨m1 + 1 + (N1_1 - 1), by
    have h1 : N1_1 + 2 * m1 + 2 ≤ N_G1 := le_max_right _ _
    have h2 := stage2_N1_ge m1 wall1_M_Pass2; have h3 := stage2_L_core_ge_3 m1 wall1_M_Pass2; omega⟩
  let e_top1 : ShapeEllipseU T := E_G1 top_int1 true
  let H_star1 : Fin 3 → Fin L_c1 → Fin N_G1 := fun j i => ⟨m1 + 1 + (off1 j + i.1), by
    have h1 : N1_1 + 2 * m1 + 2 ≤ N_G1 := le_max_right _ _
    have h2 := hoff1 j; omega⟩
  have hHstar1_mono : ∀ j, StrictMono (H_star1 j) := fun j a b h => by
    simp only [H_star1, Fin.lt_def] at h ⊢; omega
  have hChG1_1000 : 1000 ≤ stage2_Ch_req C0 - 1 := by
    linarith [stage2_Ch_req_ge_1000 C0]
  -- Step 7: Extract two `k_c`-separated pinned boxes in `H_star1` and force `IsInfinitesimal φ_star`!
  obtain ⟨xa1, xb1, xa2, xb2, hlt1, hlt2, hsep12, hpinned1⟩ :=
    wall1_extract_two_k_sep_pinned hm1_25 hsB0 hsB_inf hEG1_hom (fun _ => hdisk _) (fun _ => hnd _)
      (fun B hB => hbal_0 (fun j i => S_to_0 j (G1 j (B j i)))
        (fun j => (hS_to_0 j).comp ((hG1_mono j).comp (hB j))))
      hChG1_1000 hlex0_G1 hlex4_G1 hoff1 hrG1_pos hrG1_inf hsT1_0 hsT1_inf hR4_G1
      e_top1 (hdisk _) H_star1 (fun _ _ => rfl) htop_H1
      (fun x => ⟨(hH1_props x).1, (hH1_props x).2.1, (hH1_props x).2.2.2⟩) hceil_H1 hwit_H1 k_c
  -- Pullback helper for Pass 1 on either pinned box `(xa, xb)`
  have hpull1 : ∀ (xa xb : Fin 3 → Fin L_c1), (∀ j, xa j < xb j) →
      (let a'' := fun j => H_star1 j (xa j); let b'' := fun j => H_star1 j (xb j)
       let t_a := boostShapeEllipseU (e_top1.northNorm (E_G1 a'' true)) rG1
         (by rw [← northNorm_self]; exact northNorm_subset_mono _ (htop_H1 xa true)) hrG1_pos
       let t_b := boostShapeEllipseU (e_top1.northNorm (E_G1 b'' true)) rG1
         (by rw [← northNorm_self]; exact northNorm_subset_mono _ (htop_H1 xb true)) hrG1_pos
       let Λ'' := t_b.supportFn (0, -1) - t_a.supportFn (0, -1)
       0 < Λ'' ∧
       IsLittleO ((t_b.rotate (ofReal T θ0_1)).northNorm (t_a.rotate (ofReal T θ0_1))).dualCoeff0 Λ'' ∧
       IsLittleO (max 0 ((t_b.rotate (ofReal T θ0_1)).northNorm (t_a.rotate (ofReal T θ0_1))).dualCoeff2) Λ'') →
      let a_phi : Fin 3 → Fin N_phi_1 := fun j => S_to_phi j (G1 j (H_star1 j (xa j)))
      let b_phi : Fin 3 → Fin N_phi_1 := fun j => S_to_phi j (G1 j (H_star1 j (xb j)))
      let x_dom := if isGrow4 then b_phi else a_phi
      IsLittleO (φ_fn x_dom - (-2 * ofReal T w0_1 * rG1)) rG1 := by
    intro xa xb hlt hpin
    dsimp only at hpin ⊢
    obtain ⟨hΛ_pos, hA0_o, hM2_o⟩ := hpin
    set a'' : Fin 3 → Fin N_G1 := fun j => H_star1 j (xa j)
    set b'' : Fin 3 → Fin N_G1 := fun j => H_star1 j (xb j)
    set a_phi : Fin 3 → Fin N_phi_1 := fun j => S_to_phi j (G1 j (a'' j))
    set b_phi : Fin 3 → Fin N_phi_1 := fun j => S_to_phi j (G1 j (b'' j))
    set x_dom := if isGrow4 then b_phi else a_phi
    have hphi_lt : ∀ j, a_phi j < b_phi j := fun j => hS_to_phi j (hG1_mono j (hHstar1_mono j (hlt j)))
    obtain ⟨hlo_u, hu12, hu_hi, hd4_dom⟩ := heUnit_dom a_phi b_phi hphi_lt
    have hE_a_eq : E_G1 a'' true = E_G0 (sh a_phi) true := rfl
    have hE_b_eq : E_G1 b'' true = E_G0 (sh b_phi) true := rfl
    set e_lo := E_G1 a'' true
    set e₁ := E_G0 (eUnitLo x_dom) true
    set e₂ := E_G0 (eUnitHi x_dom) true
    set e_hi := E_G1 b'' true
    have hlo1 : e_lo.toSet ⊆ e₁.toSet := by rw [hE_a_eq]; exact hEG0_mono _ _ hlo_u
    have h12 : e₁.toSet ⊆ e₂.toSet := hEG0_mono _ _ hu12
    have h2hi : e₂.toSet ⊆ e_hi.toSet := by rw [hE_b_eq]; exact hEG0_mono _ _ hu_hi
    have hhi_top : e_hi.toSet ⊆ e_top1.toSet := htop_H1 xb true
    -- `hgap_e2` transfers by monotonicity from `e_lo` (`H_star1 xa`) to `e₂`!
    have hgap_e2 : ∀ w : T.carrier, |w| ≤ 1 →
        1 - (e_top1.northNorm e₂).supportFn (uStereoU T w) ≤ a4G1 * (rG1 ^ 4 + w ^ 4) := fun w _ => by
      have h1 := (subset_iff_supportFn_le T _ _).mp (northNorm_subset_mono e_top1 (hlo1.trans h12)) (uStereoU T w)
      have h2 := (hH1_props xa).2.2.1 w
      linarith
    -- `hsub_south`: `(1/4) * Λ_boost(e_lo → e_hi) ≤ Λ_boost(e₁ → e₂)` via `boost_south_diff_tight`!
    have hsub_south :
        (1 / 4 : T.carrier) *
          ((boostShapeEllipseU (e_top1.northNorm e_hi) rG1
            (by rw [← northNorm_self]; exact northNorm_subset_mono _ hhi_top) hrG1_pos).supportFn (0, -1) -
           (boostShapeEllipseU (e_top1.northNorm e_lo) rG1
            (by rw [← northNorm_self]; exact northNorm_subset_mono _ (hlo1.trans (h12.trans (h2hi.trans hhi_top)))) hrG1_pos).supportFn (0, -1)) ≤
        (boostShapeEllipseU (e_top1.northNorm e₂) rG1
          (by rw [← northNorm_self]; exact northNorm_subset_mono _ (h2hi.trans hhi_top)) hrG1_pos).supportFn (0, -1) -
        (boostShapeEllipseU (e_top1.northNorm e₁) rG1
          (by rw [← northNorm_self]; exact northNorm_subset_mono _ (h12.trans (h2hi.trans hhi_top))) hrG1_pos).supportFn (0, -1) := by
      have h4_inf_sand : ∀ e : ShapeEllipseU T, e_lo.toSet ⊆ e.toSet → e.toSet ⊆ e_top1.toSet →
          IsInfinitesimal (1 - (e_top1.northNorm e).supportFn (0, -1)) := fun e h1 h2 => by
        have hlo_inf := (hH1_props xa).2.1
        have hle1 := (subset_iff_supportFn_le T _ _).mp (northNorm_subset_mono e_top1 h1) (0, -1)
        have hle2 := (subset_iff_supportFn_le T (e_top1.northNorm e) (unitDisk T)).mp
          (by rw [unitDisk_toSet, ← northNorm_self e_top1]; exact northNorm_subset_mono e_top1 h2) (0, -1)
        have hu1 : (unitDisk T).supportFn (0, -1) = 1 := unitDisk_supportFn_of_unit (v := (0, -1)) (by norm_num)
        rw [hu1] at hle2
        rw [isInfinitesimal_iff_lt]; intro ε hε
        have h := (isInfinitesimal_iff_lt.mp hlo_inf) ε hε
        rw [abs_of_nonneg (by linarith)] at h
        rw [abs_of_nonneg (by linarith)]; linarith
      have ht_lh := boost_south_diff_tight (e_top1.northNorm e_lo) (e_top1.northNorm e_hi)
        (by rw [← northNorm_self]; exact northNorm_subset_mono _ (hlo1.trans (h12.trans (h2hi.trans hhi_top))))
        (by rw [← northNorm_self]; exact northNorm_subset_mono _ hhi_top)
        ((subset_iff_supportFn_le T _ _).mp (northNorm_subset_mono e_top1 (hlo1.trans (h12.trans h2hi))) (0, -1))
        (h4_inf_sand e_lo le_rfl (hlo1.trans (h12.trans (h2hi.trans hhi_top))))
        (h4_inf_sand e_hi (hlo1.trans (h12.trans h2hi)) hhi_top) hrG1_pos hrG1_inf
      have ht_12 := boost_south_diff_tight (e_top1.northNorm e₁) (e_top1.northNorm e₂)
        (by rw [← northNorm_self]; exact northNorm_subset_mono _ (h12.trans (h2hi.trans hhi_top)))
        (by rw [← northNorm_self]; exact northNorm_subset_mono _ (h2hi.trans hhi_top))
        ((subset_iff_supportFn_le T _ _).mp (northNorm_subset_mono e_top1 h12) (0, -1))
        (h4_inf_sand e₁ hlo1 (h12.trans (h2hi.trans hhi_top)))
        (h4_inf_sand e₂ (hlo1.trans h12) (h2hi.trans hhi_top)) hrG1_pos hrG1_inf
      -- Note `(e_top1.northNorm e₂).supportFn (0, -1) - (e_top1.northNorm e₁).supportFn (0, -1)` scales by `1 / √s22` identically!
      have hs_pos : 0 < sqrtU T e_top1.s22 := sqrtU_pos T e_top1.s22_pos
      have hsf_n : ∀ e : ShapeEllipseU T, (e_top1.northNorm e).supportFn (0, -1) =
          (1 / sqrtU T e_top1.s22) * e_top1.cy + (1 / sqrtU T e_top1.s22) * e.supportFn (0, -1) := fun e => by
        dsimp only [northNorm]; rw [e.affineMap_supportFn]
        simp only [mul_zero, zero_mul, add_zero, zero_add, mul_neg, mul_one, neg_neg]
        congr 1
        simp only [supportFn, halfWidth, quadForm, mul_zero, zero_mul, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0), neg_sq, neg_zero, one_pow, mul_one]
        have hsq1 := sqrtU_sq T (mul_nonneg e.s22_pos.le (sq_nonneg (1 / sqrtU T e_top1.s22)))
        have hsq2 := sqrtU_sq T e.s22_pos.le
        have hsr : sqrtU T (e.s22 * (1 / sqrtU T e_top1.s22) ^ 2) = (1 / sqrtU T e_top1.s22) * sqrtU T e.s22 := by
          have hm : ((1 / sqrtU T e_top1.s22) * sqrtU T e.s22) ^ 2 = e.s22 * (1 / sqrtU T e_top1.s22) ^ 2 := by rw [mul_pow, hsq2]; ring
          nlinarith only [hsq1, hm, sqrtU_nonneg T (e.s22 * (1 / sqrtU T e_top1.s22) ^ 2),
            mul_nonneg (one_div_pos.mpr hs_pos).le (sqrtU_nonneg T e.s22)]
        rw [hsr]; ring
      have hnd_dom : (10 / 11 : T.carrier) * ((e_top1.northNorm e_hi).supportFn (0, -1) - (e_top1.northNorm e_lo).supportFn (0, -1)) ≤
          (e_top1.northNorm e₂).supportFn (0, -1) - (e_top1.northNorm e₁).supportFn (0, -1) := by
        rw [hsf_n e_hi, hsf_n e_lo, hsf_n e₂, hsf_n e₁]
        have hm := mul_le_mul_of_nonneg_left hd4_dom (one_div_pos.mpr hs_pos).le
        rw [show e_lo = E_G0 (sh a_phi) true from rfl, show e_hi = E_G0 (sh b_phi) true from rfl]
        dsimp only [e₁, e₂]
        linarith only [hm,
          show (1 / sqrtU T e_top1.s22) * ((10 / 11 : T.carrier) * ((E_G0 (sh b_phi) true).supportFn (0, -1) - (E_G0 (sh a_phi) true).supportFn (0, -1))) =
            (10 / 11 : T.carrier) * ((1 / sqrtU T e_top1.s22 * e_top1.cy + 1 / sqrtU T e_top1.s22 * (E_G0 (sh b_phi) true).supportFn (0, -1)) -
              (1 / sqrtU T e_top1.s22 * e_top1.cy + 1 / sqrtU T e_top1.s22 * (E_G0 (sh a_phi) true).supportFn (0, -1))) by ring,
          show (1 / sqrtU T e_top1.s22) * ((E_G0 (eUnitHi x_dom) true).supportFn (0, -1) - (E_G0 (eUnitLo x_dom) true).supportFn (0, -1)) =
            (1 / sqrtU T e_top1.s22 * e_top1.cy + 1 / sqrtU T e_top1.s22 * (E_G0 (eUnitHi x_dom) true).supportFn (0, -1)) -
              (1 / sqrtU T e_top1.s22 * e_top1.cy + 1 / sqrtU T e_top1.s22 * (E_G0 (eUnitLo x_dom) true).supportFn (0, -1)) by ring]
      have hnn : 0 ≤ (e_top1.northNorm e_hi).supportFn (0, -1) - (e_top1.northNorm e_lo).supportFn (0, -1) :=
        sub_nonneg.mpr ((subset_iff_supportFn_le T _ _).mp (northNorm_subset_mono e_top1 (hlo1.trans (h12.trans h2hi))) (0, -1))
      have hm1 := mul_le_mul_of_nonneg_left hnd_dom (show 0 ≤ (4 / 5 : T.carrier) * rG1 ^ 2 by positivity)
      have h2 := mul_le_mul_of_nonneg_left ht_lh.2 (by norm_num : (0 : T.carrier) ≤ 1 / 4)
      have h3 : (1 / 4 : T.carrier) * ((5 / 4 : T.carrier) * rG1 ^ 2 * ((e_top1.northNorm e_hi).supportFn (0, -1) - (e_top1.northNorm e_lo).supportFn (0, -1))) ≤
          (4 / 5 : T.carrier) * rG1 ^ 2 * ((10 / 11 : T.carrier) * ((e_top1.northNorm e_hi).supportFn (0, -1) - (e_top1.northNorm e_lo).supportFn (0, -1))) := by
        have : 0 ≤ rG1 ^ 2 * ((e_top1.northNorm e_hi).supportFn (0, -1) - (e_top1.northNorm e_lo).supportFn (0, -1)) := by positivity
        nlinarith only [this]
      linarith only [ht_12.1, hm1, h2, h3]
    have hφ_sp := phiMinU_spec T e₁ e₂
    have hpi_ge1 : (1 : T.carrier) ≤ piU T / 2 := by
      have hR : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
      simpa only [piU, map_div₀, map_one, map_ofNat] using (ofReal_le_iff T).mpr hR
    have hφ_bd : |φ_fn x_dom| ≤ 2 := by
      have hpi_le : piU T / 2 ≤ 2 := by
        have hR : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
        simpa only [piU, map_div₀, map_ofNat] using (ofReal_le_iff T).mpr hR
      exact le_trans (abs_le.mpr ⟨hφ_sp.1, hφ_sp.2.1⟩) hpi_le
    exact stage2_subcase2b_pullback_pin e_lo e₁ e₂ e_hi e_top1 hlo1 h12 h2hi hhi_top (hdisk _)
      hsB0 hsB_inf (hnd _) (hnd _) (hnd _) (hnd _) (hnd _)
      hrG1_pos hrG1_inf ha4G1_0 ha4G1_inf hgap_e2 hw0_1 hθ0_1_c hθ0_1_s hsT1_0 hsT1_inf
      (hH1_props xa).2.2.2 (hH1_props xb).2.2.2 hΛ_pos hA0_o hM2_o hsub_south hφ_bd
      (fun φ hφ => hφ_sp.2.2 φ (by linarith only [hpi_ge1, (abs_le.mp hφ).1]) (by linarith only [hpi_ge1, (abs_le.mp hφ).2]))
  have hpin1_a := hpull1 xa1 xb1 hlt1 (hpinned1 (xa1, xb1) (by simp))
  have hpin1_b := hpull1 xa2 xb2 hlt2 (hpinned1 (xa2, xb2) (by simp))
  -- Deduce `IsInfinitesimal φ_star` from `hpin1_a`, `hpin1_b`, and `hphi_dich`!
  have hφ_star_inf : IsInfinitesimal φ_star := by
    set v1_h0 : Fin 3 → Fin N_h0_1 := fun j => S_to_h0 j (G1 j (H_star1 j ((if isGrow4 then xb1 else xa1) j)))
    set v2_h0 : Fin 3 → Fin N_h0_1 := fun j => S_to_h0 j (G1 j (H_star1 j ((if isGrow4 then xb2 else xa2) j)))
    have hsep_v : (v1_h0 k_c).1 + 2 ≤ (v2_h0 k_c).1 := by
      have h1 : ((if isGrow4 then xb1 else xa1) k_c).1 + 2 ≤ ((if isGrow4 then xb2 else xa2) k_c).1 := by
        cases isGrow4 <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · have := hlt1 k_c; simp only [Fin.lt_def] at this; omega
        · have := hlt2 k_c; simp only [Fin.lt_def] at this; omega
      -- StrictMono preserves `+ 2` gaps!
      have hmono_gap : ∀ {A B : ℕ} (f : Fin A → Fin B), StrictMono f →
          ∀ (p q : Fin A), p.1 + 2 ≤ q.1 → (f p).1 + 2 ≤ (f q).1 := fun f hf p q h => by
        have hp1 : p.1 + 1 < q.1 := by omega
        have hlt_a : p < ⟨p.1 + 1, by omega⟩ := by simp [Fin.lt_def]
        have hlt_b : (⟨p.1 + 1, by omega⟩ : Fin _) < q := by simp only [Fin.lt_def]; omega
        have h1' : (f p).1 < (f ⟨p.1 + 1, by omega⟩).1 := hf hlt_a
        have h2' : (f ⟨p.1 + 1, by omega⟩).1 < (f q).1 := hf hlt_b
        omega
      exact hmono_gap (fun i => S_to_h0 k_c (G1 k_c (H_star1 k_c i)))
        ((hS_to_h0 k_c).comp ((hG1_mono k_c).comp (hHstar1_mono k_c))) _ _ h1
    set x1_p := fun j => ι_phi j (v1_h0 j)
    set x2_p := fun j => ι_phi j (v2_h0 j)
    have hx1_eq : x1_p = (if isGrow4 then fun j => S_to_phi j (G1 j (H_star1 j (xb1 j))) else fun j => S_to_phi j (G1 j (H_star1 j (xa1 j)))) := by
      cases isGrow4 <;> rfl
    have hx2_eq : x2_p = (if isGrow4 then fun j => S_to_phi j (G1 j (H_star1 j (xb2 j))) else fun j => S_to_phi j (G1 j (H_star1 j (xa2 j)))) := by
      cases isGrow4 <;> rfl
    dsimp only at hpin1_a hpin1_b
    rw [← hx1_eq] at hpin1_a; rw [← hx2_eq] at hpin1_b
    have hhw1 : |φ_fn x1_p - (-2 * ofReal T w0_1 * rG1)| < ofReal T (|w0_1| / 100) * rG1 :=
      isLittleO_abs_lt_mul hpin1_a hrG1_pos (by positivity)
    have hhw2 : |φ_fn x2_p - (-2 * ofReal T w0_1 * rG1)| < ofReal T (|w0_1| / 100) * rG1 :=
      isLittleO_abs_lt_mul hpin1_b hrG1_pos (by positivity)
    have hbd_x : ∀ y : T.carrier, |y - (-2 * ofReal T w0_1 * rG1)| < ofReal T (|w0_1| / 100) * rG1 →
        |y| ≤ ofReal T (3 * |w0_1|) * rG1 := fun y hy => by
      have htri : |y| ≤ |y - (-2 * ofReal T w0_1 * rG1)| + |-2 * ofReal T w0_1 * rG1| := by
        simpa [sub_add_cancel] using abs_add_le (y - (-2 * ofReal T w0_1 * rG1)) (-2 * ofReal T w0_1 * rG1)
      have h2 : |-2 * ofReal T w0_1 * rG1| = 2 * ofReal T |w0_1| * rG1 := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : T.carrier) < 2), abs_of_pos hrG1_pos, ← ofReal_abs]
      have h100 : ofReal T (|w0_1| / 100) = ofReal T |w0_1| / 100 := by rw [map_div₀, map_ofNat]
      have h3 : ofReal T (3 * |w0_1|) = 3 * ofReal T |w0_1| := by rw [map_mul, map_ofNat]
      have hwa_nn : (0 : T.carrier) ≤ ofReal T |w0_1| := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (abs_nonneg _)
      rw [h3]; rw [h100] at hy; nlinarith only [htri, hy, h2, hwa_nn, hrG1_pos]
    have hφ_le_rG : |φ_star| ≤ ofReal T (4 * |w0_1|) * rG1 := by
      rcases hphi_dich with hconst | hsep_ratio
      · have h1 : φ_fn x1_p = φ_star := hconst v1_h0
        rw [← h1]
        have hle := hbd_x (φ_fn x1_p) hhw1
        have h34 : ofReal T (3 * |w0_1|) ≤ ofReal T (4 * |w0_1|) := (ofReal_le_iff T).mpr (by linarith [abs_nonneg w0_1])
        exact le_trans hle (mul_le_mul_of_nonneg_right h34 hrG1_pos.le)
      · have hsep := hsep_ratio v1_h0 v2_h0 hsep_v
        have hdiff : |φ_fn x2_p - φ_fn x1_p| ≤ ofReal T (|w0_1| / 50) * rG1 := by
          have htri : |φ_fn x2_p - φ_fn x1_p| ≤
              |φ_fn x2_p - (-2 * ofReal T w0_1 * rG1)| + |φ_fn x1_p - (-2 * ofReal T w0_1 * rG1)| := by
            have heq : φ_fn x2_p - φ_fn x1_p = (φ_fn x2_p - (-2 * ofReal T w0_1 * rG1)) - (φ_fn x1_p - (-2 * ofReal T w0_1 * rG1)) := by ring
            rw [heq]; exact abs_sub _ _
          have h50 : ofReal T (|w0_1| / 100) + ofReal T (|w0_1| / 100) = ofReal T (|w0_1| / 50) := by
            rw [← map_add]; congr 1; ring
          calc |φ_fn x2_p - φ_fn x1_p|
              ≤ |φ_fn x2_p - (-2 * ofReal T w0_1 * rG1)| + |φ_fn x1_p - (-2 * ofReal T w0_1 * rG1)| := htri
            _ ≤ ofReal T (|w0_1| / 100) * rG1 + ofReal T (|w0_1| / 100) * rG1 := add_le_add hhw2.le hhw1.le
            _ = (ofReal T (|w0_1| / 100) + ofReal T (|w0_1| / 100)) * rG1 := by ring
            _ = ofReal T (|w0_1| / 50) * rG1 := by rw [h50]
        have hmin_lt : min |φ_fn x1_p - φ_star| |φ_fn x2_p - φ_star| ≤ ofReal T |w0_1| * rG1 := by
          have h1 : ofReal T (|w0_1| / 50) ≤ 15 * ofReal T |w0_1| := by
            rw [← map_ofNat (ofReal T) 15, ← map_mul]
            exact (ofReal_le_iff T).mpr (by linarith [abs_nonneg w0_1])
          have hm := mul_le_mul_of_nonneg_right h1 hrG1_pos.le
          linarith only [hsep, hdiff, hm]
        have hsum : ofReal T (3 * |w0_1|) + ofReal T |w0_1| = ofReal T (4 * |w0_1|) := by
          rw [← map_add]; congr 1; ring
        rcases le_total |φ_fn x1_p - φ_star| |φ_fn x2_p - φ_star| with hm | hm
        · rw [min_eq_left hm] at hmin_lt
          have htri : |φ_star| ≤ |φ_fn x1_p| + |φ_fn x1_p - φ_star| := by
            calc |φ_star| = |φ_fn x1_p - (φ_fn x1_p - φ_star)| := by congr 1; ring
              _ ≤ |φ_fn x1_p| + |φ_fn x1_p - φ_star| := abs_sub _ _
          have hle := hbd_x (φ_fn x1_p) hhw1
          calc |φ_star| ≤ |φ_fn x1_p| + |φ_fn x1_p - φ_star| := htri
            _ ≤ ofReal T (3 * |w0_1|) * rG1 + ofReal T |w0_1| * rG1 := add_le_add hle hmin_lt
            _ = (ofReal T (3 * |w0_1|) + ofReal T |w0_1|) * rG1 := by ring
            _ = ofReal T (4 * |w0_1|) * rG1 := by rw [hsum]
        · rw [min_eq_right hm] at hmin_lt
          have htri : |φ_star| ≤ |φ_fn x2_p| + |φ_fn x2_p - φ_star| := by
            calc |φ_star| = |φ_fn x2_p - (φ_fn x2_p - φ_star)| := by congr 1; ring
              _ ≤ |φ_fn x2_p| + |φ_fn x2_p - φ_star| := abs_sub _ _
          have hle := hbd_x (φ_fn x2_p) hhw2
          calc |φ_star| ≤ |φ_fn x2_p| + |φ_fn x2_p - φ_star| := htri
            _ ≤ ofReal T (3 * |w0_1|) * rG1 + ofReal T |w0_1| * rG1 := add_le_add hle hmin_lt
            _ = (ofReal T (3 * |w0_1|) + ofReal T |w0_1|) * rG1 := by ring
            _ = ofReal T (4 * |w0_1|) * rG1 := by rw [hsum]
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have h4w : 0 < 4 * |w0_1| := by positivity
    have hr_lt := (isInfinitesimal_iff_lt.mp hrG1_inf) (ε / (4 * |w0_1|)) (div_pos hε h4w)
    rw [abs_of_pos hrG1_pos] at hr_lt
    have hmul := mul_lt_mul_of_pos_left hr_lt (show 0 < ofReal T (4 * |w0_1|) by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T h4w)
    have hsimp : ofReal T (4 * |w0_1|) * ofReal T (ε / (4 * |w0_1|)) = ofReal T ε := by
      rw [← map_mul, mul_div_cancel₀ _ h4w.ne']
    rw [hsimp] at hmul; exact lt_of_le_of_lt hφ_le_rG hmul
  -- Step 8: **Pass 2 (One-Shot Pure Rotation `R_{-φ_star}` on `H_star1`!)**
  let M_P2 := wall1_M_Pass2
  have hMP2_le_Lc1 : M_P2 ≤ L_c1 := stage2_L_core_ge_out m1 M_P2
  let P2_to_H1 : Fin 3 → Fin M_P2 → Fin L_c1 := fun _ i => ⟨i.1, lt_of_lt_of_le i.2 hMP2_le_Lc1⟩
  have hP2_to_H1 : ∀ j, StrictMono (P2_to_H1 j) := fun _ _ _ h => h
  let E_rot : (Fin 3 → Fin M_P2) → Bool → ShapeEllipseU T := fun x b =>
    (E_G1 (fun j => H_star1 j (P2_to_H1 j (x j))) b).rotate (-φ_star)
  have hErot_hom : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E_rot x a).toSet ⊆ (E_rot y b).toSet := fun x y a b => by
    dsimp only [E_rot]; rw [rotate_subset_iff, ← hEG1_hom]
    exact and_congr_left' ⟨fun h j => (hHstar1_mono j).monotone ((hP2_to_H1 j).monotone (h j)),
      fun h j => (hP2_to_H1 j).le_iff_le.mp ((hHstar1_mono j).le_iff_le.mp (h j))⟩
  have hErot_disk : ∀ x, (E_rot x true).toSet ⊆ unitDisk2DU T := fun x => by
    dsimp only [E_rot]
    have hru : ((unitDisk T).rotate (-φ_star)).toSet = unitDisk2DU T := by
      simpa [rotNP, neg_neg] using rotNP_unitDisk (T := T) φ_star
    rw [← hru]; exact (rotate_subset_iff _ _ _).mpr (by rw [unitDisk_toSet]; exact hdisk _)
  have hErot_nd : ∀ x, (E_rot x true).nearDisk sB := fun x α => by
    dsimp only [E_rot]; rw [rotate_supportTheta]; exact hnd _ _
  have hErot_ceil : IsLittleO sB (dualScale (E_rot (fun _ => ⟨M_P2 - 1, by have := wall1_M_Pass2_ge_4; omega⟩) false)) := by
    have hsub : (E_G1 (fun j => H_star1 j (P2_to_H1 j ⟨M_P2 - 1, by have := wall1_M_Pass2_ge_4; omega⟩)) false).toSet ⊆
        (E top_all false).toSet :=
      (hom _ _ false false).mp ⟨fun j => by change (S0_int j _).1 ≤ M_2s - 1; omega, Or.inl rfl⟩
    have htopB : (E top_all false).toSet ⊆ unitDisk2DU T :=
      ((hom top_all top_all false true).mp ⟨le_rfl, Or.inl rfl⟩).trans (hdisk top_all)
    have h1 := isLittleO_dualScale_of_subset _ _ sB hsB0 hsB_inf hsub htopB hceil_all
    exact isLittleO_dualScale_rotate _ (-φ_star) sB (hsub.trans htopB) hsB0 hsB_inf h1
  have hErot_wit : ∀ y z u, u.1 ^ 2 + u.2 ^ 2 = 1 → (E_rot z true).supportFn u < (E_rot y false).supportFn u →
      u ≠ (0, -1) ∧ IsInfinitesimal (u.1 / (1 + u.2)) := fun y z u hu hsep =>
    rotate_inf_witness_to_north hφ_star_inf.neg (fun u' hu' hsep' => hwit_all _ _ u' hu' hsep') u hu hsep
  -- Pass 2 Stage 1 (`wall1_M_Pass2_spec`) → `(C0', m1', S0')`!
  obtain ⟨_, _, hspec2⟩ := wall1_M_Pass2_spec
  obtain ⟨C0', m1', hC0'_100, _, hm1'_eq, S0'_raw, hS0'_raw, hbal'_raw⟩ :=
    hspec2 T E_rot sB hsB0 hsB_inf hErot_hom hErot_disk hErot_nd hErot_ceil hErot_wit
  have hm1'_25 : 25 ≤ m1' := by
    rcases hm1'_eq with rfl | rfl
    · exact le_trans mCoreHQ_ge_25 (by have := stage1_Ms_ge; omega)
    · exact le_trans mCoreHQ_ge_25 stage1_Mhuge_ge_mCore
  have hm1'_pos : 1 ≤ m1' := by omega
  -- Drop 1-slice shell of `S0'_raw`!
  let N_h4_2 := wall1_Nh4_p2 C0' m1'
  let N_h0_2 := wall1_Nh0_p2 C0' m1'
  let N_2s_2 := wall1_N2s_p2 C0' m1'
  obtain ⟨hS0'_int, hbal'_0⟩ := stage1_drop_shell_balanced hm1'_pos hS0'_raw hbal'_raw
  let S0'_int : Fin 3 → Fin N_h4_2 → Fin M_P2 := fun j i => S0'_raw j ⟨i.1 + 1, by change i.1 + 1 < N_h4_2 + 2; have := i.2; omega⟩
  let E2_0 : (Fin 3 → Fin N_h4_2) → Bool → ShapeEllipseU T := fun x b => E_rot (fun j => S0'_int j (x j)) b
  have hE20_hom : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E2_0 x a).toSet ⊆ (E2_0 y b).toSet := fun x y a b => by
    dsimp only [E2_0]; rw [← hErot_hom]
    exact and_congr_left' ⟨fun h j => (hS0'_int j).monotone (h j), fun h j => (hS0'_int j).le_iff_le.mp (h j)⟩
  -- Pass 2 `h4'`-regularization (`N_h4_2` → `N_h0_2`)!
  have hlex4'_spec := (Classical.choose_spec (lex_ramsey_hereditary N_h0_2 (stage2_Ch_req C0' + 1)
    (wall1_Nh0_p2_ge_2 C0' m1') (by linarith [stage2_Ch_req_ge_1000 C0']))).2
  have hE20_mon4 : Monotone (fun z => (E2_0 z true).supportFn (0, -1)) := fun x y hxy =>
    (subset_iff_supportFn_le T _ _).mp ((hE20_hom x y true true).mp ⟨hxy, Or.inr rfl⟩) (0, -1)
  obtain ⟨ι4', k4', sgn4', isGrow4', hι4'_mono, hsgn4'_eq, hlex4'_G0⟩ :=
    hlex4'_spec T (fun z => (E2_0 z true).supportFn (0, -1)) (fun ι hι =>
      supportFn_not_const_of_ge_Msym (le_max_left _ _) (fun x => E2_0 (fun j => ι j (x j)) true)
        (fun x y =>
          Iff.trans
            ⟨fun h => ⟨fun j => (hι j).monotone (h j), Or.inr rfl⟩,
             fun ⟨h, _⟩ j => (hι j).le_iff_le.mp (h j)⟩
            (hE20_hom (fun j => ι j (x j)) (fun j => ι j (y j)) true true))
        (0, -1) (by norm_num))
  have hsgn4'_1 : sgn4' = 1 := hsgn4'_eq hE20_mon4
  subst hsgn4'_1
  -- Pass 2 `h0'`-regularization (`N_h0_2` → `N_2s_2`)!
  let N_h0_2_raw := Classical.choose (lex_ramsey_hereditary N_2s_2 (stage2_Ch_req C0')
    (wall1_N2s_p2_ge_2 C0' m1') (by linarith [stage2_Ch_req_ge_1000 C0']))
  have hNh02_le : N_h0_2_raw ≤ N_h0_2 := le_max_right _ _
  have hh0'_spec := (Classical.choose_spec (lex_ramsey_hereditary N_2s_2 (stage2_Ch_req C0')
    (wall1_N2s_p2_ge_2 C0' m1') (by linarith [stage2_Ch_req_ge_1000 C0']))).2
  let E2_h0 : (Fin 3 → Fin N_h0_2_raw) → Bool → ShapeEllipseU T := fun x b =>
    E2_0 (fun j => ι4' j ⟨(x j).1, lt_of_lt_of_le (x j).2 hNh02_le⟩) b
  have hE2h0_hom : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E2_h0 x a).toSet ⊆ (E2_h0 y b).toSet := fun x y a b =>
    Iff.trans
      (and_congr_left' ⟨fun h j => (hι4'_mono j).monotone (show (⟨(x j).1, lt_of_lt_of_le (x j).2 hNh02_le⟩ : Fin N_h0_2) ≤ ⟨(y j).1, lt_of_lt_of_le (y j).2 hNh02_le⟩ from h j),
        fun h j => (hι4'_mono j).le_iff_le.mp (h j)⟩)
      (hE20_hom (fun j => ι4' j ⟨(x j).1, lt_of_lt_of_le (x j).2 hNh02_le⟩) (fun j => ι4' j ⟨(y j).1, lt_of_lt_of_le (y j).2 hNh02_le⟩) a b)
  have hE2h0_mon0 : Monotone (fun z => (E2_h0 z true).supportFn (0, 1)) := fun x y hxy =>
    (subset_iff_supportFn_le T _ _).mp ((hE2h0_hom x y true true).mp ⟨hxy, Or.inr rfl⟩) (0, 1)
  obtain ⟨ι_h0', k0', sgn0', isGrow0', hι_h0', hsgn0'_eq, hlex0_S2⟩ :=
    hh0'_spec T (fun z => (E2_h0 z true).supportFn (0, 1)) (fun ι hι =>
      supportFn_not_const_of_ge_Msym (le_max_left _ _) (fun x => E2_h0 (fun j => ι j (x j)) true)
        (fun x y => by
          rw [← hE2h0_hom _ _ true true]
          exact ⟨fun h => ⟨fun j => (hι j).monotone (h j), Or.inr rfl⟩,
                 fun ⟨h, _⟩ j => (hι j).le_iff_le.mp (h j)⟩)
        (0, 1) (by norm_num))
  have hsgn0'_1 : sgn0' = 1 := hsgn0'_eq hE2h0_mon0
  subst hsgn0'_1
  let S2_to_h0 : Fin 3 → Fin N_2s_2 → Fin N_h0_2 := fun j i => ⟨(ι_h0' j i).1, lt_of_lt_of_le (ι_h0' j i).2 hNh02_le⟩
  have hS2_to_h0 : ∀ j, StrictMono (S2_to_h0 j) := fun j a b h => hι_h0' j h
  let S2_to_0 : Fin 3 → Fin N_2s_2 → Fin N_h4_2 := fun j i => ι4' j (S2_to_h0 j i)
  have hS2_to_0 : ∀ j, StrictMono (S2_to_0 j) := fun j => (hι4'_mono j).comp (hS2_to_h0 j)
  let E_S2 : (Fin 3 → Fin N_2s_2) → Bool → ShapeEllipseU T := fun x b => E2_0 (fun j => S2_to_0 j (x j)) b
  have hES2_hom : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E_S2 x a).toSet ⊆ (E_S2 y b).toSet := fun x y a b => by
    dsimp only [E_S2]; rw [← hE20_hom]
    exact and_congr_left' ⟨fun h j => (hS2_to_0 j).monotone (h j), fun h j => (hS2_to_0 j).le_iff_le.mp (h j)⟩
  have hES2_ceil : IsLittleO sB (dualScale (E_S2 (fun _ => ⟨N_2s_2 - 1, by have := wall1_N2s_p2_ge_2 C0' m1'; omega⟩) false)) := by
    have hsub : (E_S2 (fun _ => ⟨N_2s_2 - 1, by have := wall1_N2s_p2_ge_2 C0' m1'; omega⟩) false).toSet ⊆
        (E_rot (fun _ => ⟨M_P2 - 1, by have := wall1_M_Pass2_ge_4; omega⟩) false).toSet :=
      (hErot_hom _ _ false false).mp ⟨fun j => by change (S0'_int j _).1 ≤ M_P2 - 1; omega, Or.inl rfl⟩
    have htopB : (E_rot (fun _ => ⟨M_P2 - 1, by have := wall1_M_Pass2_ge_4; omega⟩) false).toSet ⊆ unitDisk2DU T :=
      ((hErot_hom _ _ false true).mp ⟨le_rfl, Or.inl rfl⟩).trans (hErot_disk _)
    exact isLittleO_dualScale_of_subset _ _ sB hsB0 hsB_inf hsub htopB hErot_ceil
  have hlex4_S2 : IsLexFactor T N_2s_2 (fun z => (E_S2 z true).supportFn (0, -1)) k4' 1 (stage2_Ch_req C0') isGrow4' := by
    have h := hlex4'_G0.restrict (by linarith [stage2_Ch_req_ge_1000 C0']) S2_to_h0 hS2_to_h0
    simpa [E_S2, S2_to_0] using h
  -- Step 9: Run Pass 2 `stage2_single_pass_subcase2b` (`L_out := 2`)!
  obtain ⟨_, _, G2, off2, rG2, sT2, a4G2, w0_2, θ0_2, hG2_mono, hoff2,
    hrG2_pos, hrG2_inf, hsT2_0, hsT2_inf, ha4G2_0, ha4G2_inf, hw0_2, hθ0_2_c, hθ0_2_s,
    hlex0_G2, hlex4_G2, hR4_G2, htop_H2, hH2_props, hceil_H2, hwit_H2⟩ :=
    stage2_single_pass_subcase2b (L_out := 2) hm1'_25 (le_max_right _ _) E_S2
      sB hsB0 hsB_inf hES2_hom (fun _ => hErot_disk _) (fun _ => hErot_nd _) hES2_ceil
      (fun _ _ u hu hsep => hErot_wit _ _ u hu hsep)
      (fun B hB => hbal'_0 (fun j i => S2_to_0 j (B j i)) (fun j => (hS2_to_0 j).comp (hB j)))
      le_rfl hlex4_S2 hlex0_S2
  let N_G2 := stage2_N_G m1' 2
  let N1_2 := stage2_N1 m1' 2
  let L_c2 := stage2_L_core m1' 2
  let E_G2 : (Fin 3 → Fin N_G2) → Bool → ShapeEllipseU T := fun x b => E_S2 (fun j => G2 j (x j)) b
  have hEG2_hom : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E_G2 x a).toSet ⊆ (E_G2 y b).toSet := fun x y a b =>
    Iff.trans
      (and_congr_left' ⟨fun h j => (hG2_mono j).monotone (h j), fun h j => (hG2_mono j).le_iff_le.mp (h j)⟩)
      (hES2_hom (fun j => G2 j (x j)) (fun j => G2 j (y j)) a b)
  let top_int2 : Fin 3 → Fin N_G2 := fun _ => ⟨m1' + 1 + (N1_2 - 1), by
    have h1 : N1_2 + 2 * m1' + 2 ≤ N_G2 := le_max_right _ _
    have h2 := stage2_N1_ge m1' 2; have h3 := stage2_L_core_ge_3 m1' 2; omega⟩
  let e_top2 : ShapeEllipseU T := E_G2 top_int2 true
  let H_star2 : Fin 3 → Fin L_c2 → Fin N_G2 := fun j i => ⟨m1' + 1 + (off2 j + i.1), by
    have h1 : N1_2 + 2 * m1' + 2 ≤ N_G2 := le_max_right _ _
    have h2 := hoff2 j; omega⟩
  have hHstar2_mono : ∀ j, StrictMono (H_star2 j) := fun j a b h => by
    simp only [H_star2, Fin.lt_def] at h ⊢; omega
  have hChG2_1000 : 1000 ≤ stage2_Ch_req C0' - 1 := by
    linarith [stage2_Ch_req_ge_1000 C0']
  -- Step 10: Extract two `k_c`-separated pinned boxes in `H_star2`!
  obtain ⟨ya1, yb1, ya2, yb2, hylt1, hylt2, hysep12, hpinned2⟩ :=
    wall1_extract_two_k_sep_pinned hm1'_25 hsB0 hsB_inf hEG2_hom (fun _ => hErot_disk _) (fun _ => hErot_nd _)
      (fun B hB => hbal'_0 (fun j i => S2_to_0 j (G2 j (B j i)))
        (fun j => (hS2_to_0 j).comp ((hG2_mono j).comp (hB j))))
      hChG2_1000 hlex0_G2 hlex4_G2 hoff2 hrG2_pos hrG2_inf hsT2_0 hsT2_inf hR4_G2
      e_top2 (hErot_disk _) H_star2 (fun _ _ => rfl) htop_H2
      (fun x => ⟨(hH2_props x).1, (hH2_props x).2.1, (hH2_props x).2.2.2⟩) hceil_H2 hwit_H2 k_c
  -- Map any `y : Fin 3 → Fin L_c2` back to `H_star1`, `N_G1`, `N_h0_1`, `N_phi_1`!
  let map2_to_H1 : Fin 3 → Fin L_c2 → Fin L_c1 := fun j i =>
    P2_to_H1 j (S0'_int j (S2_to_0 j (G2 j (H_star2 j i))))
  have hmap2_H1 : ∀ j, StrictMono (map2_to_H1 j) := fun j =>
    (hP2_to_H1 j).comp ((hS0'_int j).comp ((hS2_to_0 j).comp ((hG2_mono j).comp (hHstar2_mono j))))
  let map2_to_G1 : Fin 3 → Fin L_c2 → Fin N_G1 := fun j i => H_star1 j (map2_to_H1 j i)
  have hmap2_G1 : ∀ j, StrictMono (map2_to_G1 j) := fun j => (hHstar1_mono j).comp (hmap2_H1 j)
  let map2_to_h0 : Fin 3 → Fin L_c2 → Fin N_h0_1 := fun j i => S_to_h0 j (G1 j (map2_to_G1 j i))
  have hmap2_h0 : ∀ j, StrictMono (map2_to_h0 j) := fun j => (hS_to_h0 j).comp ((hG1_mono j).comp (hmap2_G1 j))
  let map2_to_phi : Fin 3 → Fin L_c2 → Fin N_phi_1 := fun j i => ι_phi j (map2_to_h0 j i)
  have hmap2_phi : ∀ j, StrictMono (map2_to_phi j) := fun j => (hι_phi j).comp (hmap2_h0 j)
  -- Pullback helper for Pass 2 on either pinned box `(ya, yb)`:
  -- uses Pass 1's `stage2_subcase2b_enclose_box_scale` + `supportDiff_shift_le_of_nearDisk`
  -- to preserve `f_{R_{-φ_star}(eUnit)}(0, -1) ≥ (3 / 4) * f_{R_{-φ_star}(a'' → b'')}(0, -1)`!
  have hpull2 : ∀ (ya yb : Fin 3 → Fin L_c2), (∀ j, ya j < yb j) →
      (let a'' := fun j => H_star2 j (ya j); let b'' := fun j => H_star2 j (yb j)
       let t_a := boostShapeEllipseU (e_top2.northNorm (E_G2 a'' true)) rG2
         (by rw [← northNorm_self]; exact northNorm_subset_mono _ (htop_H2 ya true)) hrG2_pos
       let t_b := boostShapeEllipseU (e_top2.northNorm (E_G2 b'' true)) rG2
         (by rw [← northNorm_self]; exact northNorm_subset_mono _ (htop_H2 yb true)) hrG2_pos
       let Λ'' := t_b.supportFn (0, -1) - t_a.supportFn (0, -1)
       0 < Λ'' ∧
       IsLittleO ((t_b.rotate (ofReal T θ0_2)).northNorm (t_a.rotate (ofReal T θ0_2))).dualCoeff0 Λ'' ∧
       IsLittleO (max 0 ((t_b.rotate (ofReal T θ0_2)).northNorm (t_a.rotate (ofReal T θ0_2))).dualCoeff2) Λ'') →
      let a_phi : Fin 3 → Fin N_phi_1 := fun j => map2_to_phi j (ya j)
      let b_phi : Fin 3 → Fin N_phi_1 := fun j => map2_to_phi j (yb j)
      let x_dom := if isGrow4 then b_phi else a_phi
      IsLittleO ((φ_fn x_dom - φ_star) - (-2 * ofReal T w0_2 * rG2)) rG2 := by
    intro ya yb hlt hpin
    dsimp only at hpin ⊢
    obtain ⟨hΛ_pos, hA0_o, hM2_o⟩ := hpin
    set a2'' : Fin 3 → Fin N_G2 := fun j => H_star2 j (ya j)
    set b2'' : Fin 3 → Fin N_G2 := fun j => H_star2 j (yb j)
    set a1_G : Fin 3 → Fin N_G1 := fun j => map2_to_G1 j (ya j)
    set b1_G : Fin 3 → Fin N_G1 := fun j => map2_to_G1 j (yb j)
    set a_phi : Fin 3 → Fin N_phi_1 := fun j => map2_to_phi j (ya j)
    set b_phi : Fin 3 → Fin N_phi_1 := fun j => map2_to_phi j (yb j)
    set x_dom := if isGrow4 then b_phi else a_phi
    have hphi_lt : ∀ j, a_phi j < b_phi j := fun j => hmap2_phi j (hlt j)
    obtain ⟨hlo_u, hu12, hu_hi, hd4_dom_unrot⟩ := heUnit_dom a_phi b_phi hphi_lt
    -- Unrotated ellipses
    set u_lo := E_G1 a1_G true
    set u₁ := E_G0 (eUnitLo x_dom) true
    set u₂ := E_G0 (eUnitHi x_dom) true
    set u_hi := E_G1 b1_G true
    have hu_a_eq : u_lo = E_G0 (sh a_phi) true := rfl
    have hu_b_eq : u_hi = E_G0 (sh b_phi) true := rfl
    have hulo1 : u_lo.toSet ⊆ u₁.toSet := by rw [hu_a_eq]; exact hEG0_mono _ _ hlo_u
    have hu12_sub : u₁.toSet ⊆ u₂.toSet := hEG0_mono _ _ hu12
    have hu2hi : u₂.toSet ⊆ u_hi.toSet := by rw [hu_b_eq]; exact hEG0_mono _ _ hu_hi
    -- Rotated ellipses (`E_G2 a2'' true = u_lo.rotate (-φ_star)`, `E_G2 b2'' true = u_hi.rotate (-φ_star)`!)
    set e_lo := E_G2 a2'' true
    set e₁ := u₁.rotate (-φ_star)
    set e₂ := u₂.rotate (-φ_star)
    set e_hi := E_G2 b2'' true
    have he_lo_eq : e_lo = u_lo.rotate (-φ_star) := rfl
    have he_hi_eq : e_hi = u_hi.rotate (-φ_star) := rfl
    have hlo1 : e_lo.toSet ⊆ e₁.toSet := by rw [he_lo_eq]; exact (rotate_subset_iff _ _ _).mpr hulo1
    have h12 : e₁.toSet ⊆ e₂.toSet := (rotate_subset_iff _ _ _).mpr hu12_sub
    have h2hi : e₂.toSet ⊆ e_hi.toSet := by rw [he_hi_eq]; exact (rotate_subset_iff _ _ _).mpr hu2hi
    have hhi_top : e_hi.toSet ⊆ e_top2.toSet := htop_H2 yb true
    -- Pass 1 `stage2_subcase2b_enclose_box_scale` on 2-point box `(a1_G, b1_G)` in `G1`!
    let G_pair : Fin 3 → Fin 2 → Fin N_G1 := fun j i => if i.1 = 0 then a1_G j else b1_G j
    have hG_pair : ∀ j, StrictMono (G_pair j) := fun j a b hab => by
      have ha : a.1 = 0 := by omega
      have hb : b.1 = 1 := by omega
      dsimp only [G_pair]; simp only [ha, hb, ↓reduceIte, one_ne_zero]
      exact hmap2_G1 j (hlt j)
    have hG_pair_mgn : ∀ j, m1 + 1 ≤ (G_pair j ⟨0, by omega⟩).1 ∧ (G_pair j ⟨1, by omega⟩).1 + m1 + 1 < N_G1 := fun j => by
      dsimp only [G_pair, a1_G, b1_G, map2_to_G1, H_star1]
      simp only [↓reduceIte, one_ne_zero]
      have h1 : N1_1 + 2 * m1 + 2 ≤ N_G1 := le_max_right _ _
      have h2 := hoff1 j
      have h3 := (map2_to_H1 j (yb j)).2
      omega
    have hrG1_lt1 : rG1 < 1 := by
      have h := (isInfinitesimal_iff_lt.mp hrG1_inf) 1 one_pos; rwa [abs_of_pos hrG1_pos, map_one] at h
    have hrG1_4_le1 : rG1 ^ 4 ≤ 1 := by
      have : rG1 ^ 2 ≤ 1 := by nlinarith only [hrG1_pos, hrG1_lt1]
      nlinarith only [this, sq_nonneg rG1]
    have hΔ_pair := (stage2_subcase2b_enclose_box_scale (by omega : 4 ≤ m1) le_rfl
      hEG1_mono (fun _ => hdisk _) hsB0 hsB_inf (fun _ => hnd _) (Nat.cast_nonneg C0)
      (fun B hB => hbal_0 (fun j i => S_to_0 j (G1 j (B j i)))
        (fun j => (hS_to_0 j).comp ((hG1_mono j).comp (hB j))))
      hChG1_1000 hlex0_G1 hlex4_G1 (stage2_K4_req_ge_2 C0) (pow_pos hrG1_pos 4) hrG1_4_le1 hR4_G1
      G_pair hG_pair hG_pair_mgn).1
    have hΔ_ulo_hi : supportMaxDiff u_lo u_hi ≤
        ofReal T (10 ^ 5 * (1 + (C0 : ℝ)) * (stage2_K4_req C0) ^ 3) * (u_hi.supportFn (0, -1) - u_lo.supportFn (0, -1)) := by
      simpa [G_pair, u_lo, u_hi] using hΔ_pair
    -- Compare rotated south-pole diffs to unrotated south-pole diffs via `supportDiff_shift_le_of_nearDisk`!
    set d4_unrot := u_hi.supportFn (0, -1) - u_lo.supportFn (0, -1)
    have hd4_unrot_pos : 0 < d4_unrot := (hR4_G1 a1_G b1_G
      (fun j => (hmap2_G1 j (hlt j)).le) (hmap2_G1 k4 (hlt k4))
      (fun j => by have := hG_pair_mgn j; dsimp only [G_pair] at this; simp only [↓reduceIte, one_ne_zero] at this; have hlt_j : (a1_G j).1 < (b1_G j).1 := hmap2_G1 j (hlt j); omega)
      (fun j => by have := hG_pair_mgn j; dsimp only [G_pair] at this; simp only [↓reduceIte, one_ne_zero] at this; have hlt_j : (a1_G j).1 < (b1_G j).1 := hmap2_G1 j (hlt j); omega)).2.1
    have hΔ_12_le : supportMaxDiff u₁ u₂ ≤ supportMaxDiff u_lo u_hi := by
      obtain ⟨θ, hθ⟩ := exists_eq_supportMaxDiff u₁ u₂
      rw [← hθ]
      have h1 := (subset_iff_supportTheta_le T u_lo u₁).mp hulo1 θ
      have h2 := (subset_iff_supportTheta_le T u₂ u_hi).mp hu2hi θ
      exact le_trans (by linarith) (le_supportMaxDiff u_lo u_hi θ)
    have hsB_sm : sB ≤ (1 / 100000 : T.carrier) := by
      have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num)
      rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h; exact h.le
    have hφs_sm : |φ_star| ≤ (1 / 2 : T.carrier) := by
      have h := (isInfinitesimal_iff_lt.mp hφ_star_inf) (1 / 2) (by norm_num)
      rw [map_div₀, map_one, map_ofNat] at h; exact h.le
    have hshift_err : 300 * supportMaxDiff u_lo u_hi * |φ_star| ≤ (1 / 20 : T.carrier) * d4_unrot := by
      set C1 : ℝ := 10 ^ 5 * (1 + (C0 : ℝ)) * (stage2_K4_req C0) ^ 3
      have hC1_pos : 0 < C1 := by have := stage2_K4_req_ge_2 C0; positivity
      have hφ_lt := (isInfinitesimal_iff_lt.mp hφ_star_inf) (1 / (6000 * C1)) (by positivity)
      have h1 := mul_le_mul_of_nonneg_left hΔ_ulo_hi (by norm_num : (0 : T.carrier) ≤ 300)
      have h2 := mul_le_mul h1 hφ_lt.le (abs_nonneg φ_star) (by
        have hC1T : (0 : T.carrier) ≤ ofReal T C1 := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hC1_pos.le
        exact mul_nonneg (by norm_num) (mul_nonneg hC1T hd4_unrot_pos.le))
      have hsimp : 300 * (ofReal T C1 * d4_unrot) * ofReal T (1 / (6000 * C1)) = (1 / 20 : T.carrier) * d4_unrot := by
        have h1' : (300 : T.carrier) * ofReal T C1 * ofReal T (1 / (6000 * C1)) = 1 / 20 := by
          rw [← map_ofNat (ofReal T) 300, ← map_mul, ← map_mul]
          have hR : (300 : ℝ) * C1 * (1 / (6000 * C1)) = 1 / 20 := by field_simp [hC1_pos.ne']; ring
          rw [hR, map_div₀, map_one, map_ofNat]
        linear_combination d4_unrot * h1'
      linarith only [h2, hsimp]
    have hrot_south_eq : ∀ e : ShapeEllipseU T, (e.rotate (-φ_star)).supportFn (0, -1) =
        e.supportTheta (-(piU T / 2) + φ_star) := fun e => by
      have h1 : (e.rotate (-φ_star)).supportFn (0, -1) = (e.rotate (-φ_star)).supportTheta (-(piU T / 2)) := by
        unfold supportTheta; rw [cosU_neg, cosU_pi_div_two, sinU_neg, sinU_pi_div_two]
      rw [h1, rotate_supportTheta, sub_neg_eq_add]
    have hunrot_south_eq : ∀ e : ShapeEllipseU T, e.supportFn (0, -1) = e.supportTheta (-(piU T / 2)) := fun e => by
      unfold supportTheta; rw [cosU_neg, cosU_pi_div_two, sinU_neg, sinU_pi_div_two]
    have hsh_lh := supportDiff_shift_le_of_nearDisk u_lo u_hi sB hsB0 (by linarith)
      (hulo1.trans (hu12_sub.trans hu2hi)) (hdisk _) (hnd _) (hnd _) (-(piU T / 2)) φ_star (by linarith only [hφs_sm])
    have hsh_12 := supportDiff_shift_le_of_nearDisk u₁ u₂ sB hsB0 (by linarith)
      hu12_sub (hdisk _) (hnd _) (hnd _) (-(piU T / 2)) φ_star (by linarith only [hφs_sm])
    have hrot_hi_le : e_hi.supportFn (0, -1) - e_lo.supportFn (0, -1) ≤ (21 / 20 : T.carrier) * d4_unrot := by
      rw [he_hi_eq, he_lo_eq, hrot_south_eq, hrot_south_eq]
      have h1 := (abs_le.mp hsh_lh).2
      rw [← hunrot_south_eq u_hi, ← hunrot_south_eq u_lo] at h1
      dsimp only [d4_unrot]; linarith only [h1, hshift_err]
    have hrot_12_ge : (4 / 5 : T.carrier) * d4_unrot ≤ e₂.supportFn (0, -1) - e₁.supportFn (0, -1) := by
      dsimp only [e₁, e₂]; rw [hrot_south_eq, hrot_south_eq]
      have h1 := (abs_le.mp hsh_12).1
      rw [← hunrot_south_eq u₂, ← hunrot_south_eq u₁] at h1
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ_12_le (by norm_num : (0 : T.carrier) ≤ 300)) (abs_nonneg φ_star)
      have hd4_dom' : (10 / 11 : T.carrier) * d4_unrot ≤ u₂.supportFn (0, -1) - u₁.supportFn (0, -1) := by
        simpa [d4_unrot, u_lo, u_hi, u₁, u₂, hu_a_eq, hu_b_eq] using hd4_dom_unrot
      linarith only [h1, h2, hshift_err, hd4_dom', hd4_unrot_pos]
    have hrot_dom : (3 / 4 : T.carrier) * (e_hi.supportFn (0, -1) - e_lo.supportFn (0, -1)) ≤
        e₂.supportFn (0, -1) - e₁.supportFn (0, -1) := by
      nlinarith only [hrot_hi_le, hrot_12_ge, hd4_unrot_pos]
    -- `hgap_e2` transfers by monotonicity from `e_lo` (`H_star2 ya`) to `e₂`!
    have hgap_e2 : ∀ w : T.carrier, |w| ≤ 1 →
        1 - (e_top2.northNorm e₂).supportFn (uStereoU T w) ≤ a4G2 * (rG2 ^ 4 + w ^ 4) := fun w _ => by
      have h1 := (subset_iff_supportFn_le T _ _).mp (northNorm_subset_mono e_top2 (hlo1.trans h12)) (uStereoU T w)
      have h2 := (hH2_props ya).2.2.1 w
      linarith
    -- `hsub_south` via `boost_south_diff_tight` (`(4/5) * (3/4) / (5/4) = 12/25 > 1/4`)!
    have hsub_south :
        (1 / 4 : T.carrier) *
          ((boostShapeEllipseU (e_top2.northNorm e_hi) rG2
            (by rw [← northNorm_self]; exact northNorm_subset_mono _ hhi_top) hrG2_pos).supportFn (0, -1) -
           (boostShapeEllipseU (e_top2.northNorm e_lo) rG2
            (by rw [← northNorm_self]; exact northNorm_subset_mono _ (hlo1.trans (h12.trans (h2hi.trans hhi_top)))) hrG2_pos).supportFn (0, -1)) ≤
        (boostShapeEllipseU (e_top2.northNorm e₂) rG2
          (by rw [← northNorm_self]; exact northNorm_subset_mono _ (h2hi.trans hhi_top)) hrG2_pos).supportFn (0, -1) -
        (boostShapeEllipseU (e_top2.northNorm e₁) rG2
          (by rw [← northNorm_self]; exact northNorm_subset_mono _ (h12.trans (h2hi.trans hhi_top))) hrG2_pos).supportFn (0, -1) := by
      have h4_inf_sand : ∀ e : ShapeEllipseU T, e_lo.toSet ⊆ e.toSet → e.toSet ⊆ e_top2.toSet →
          IsInfinitesimal (1 - (e_top2.northNorm e).supportFn (0, -1)) := fun e h1 h2 => by
        have hlo_inf := (hH2_props ya).2.1
        have hle1 := (subset_iff_supportFn_le T _ _).mp (northNorm_subset_mono e_top2 h1) (0, -1)
        have hle2 := (subset_iff_supportFn_le T (e_top2.northNorm e) (unitDisk T)).mp
          (by rw [unitDisk_toSet, ← northNorm_self e_top2]; exact northNorm_subset_mono e_top2 h2) (0, -1)
        have hu1 : (unitDisk T).supportFn (0, -1) = 1 := unitDisk_supportFn_of_unit (v := (0, -1)) (by norm_num)
        rw [hu1] at hle2
        rw [isInfinitesimal_iff_lt]; intro ε hε
        have h := (isInfinitesimal_iff_lt.mp hlo_inf) ε hε
        rw [abs_of_nonneg (by linarith)] at h
        rw [abs_of_nonneg (by linarith)]; linarith
      have ht_lh := boost_south_diff_tight (e_top2.northNorm e_lo) (e_top2.northNorm e_hi)
        (by rw [← northNorm_self]; exact northNorm_subset_mono _ (hlo1.trans (h12.trans (h2hi.trans hhi_top))))
        (by rw [← northNorm_self]; exact northNorm_subset_mono _ hhi_top)
        ((subset_iff_supportFn_le T _ _).mp (northNorm_subset_mono e_top2 (hlo1.trans (h12.trans h2hi))) (0, -1))
        (h4_inf_sand e_lo le_rfl (hlo1.trans (h12.trans (h2hi.trans hhi_top))))
        (h4_inf_sand e_hi (hlo1.trans (h12.trans h2hi)) hhi_top) hrG2_pos hrG2_inf
      have ht_12 := boost_south_diff_tight (e_top2.northNorm e₁) (e_top2.northNorm e₂)
        (by rw [← northNorm_self]; exact northNorm_subset_mono _ (h12.trans (h2hi.trans hhi_top)))
        (by rw [← northNorm_self]; exact northNorm_subset_mono _ (h2hi.trans hhi_top))
        ((subset_iff_supportFn_le T _ _).mp (northNorm_subset_mono e_top2 h12) (0, -1))
        (h4_inf_sand e₁ hlo1 (h12.trans (h2hi.trans hhi_top)))
        (h4_inf_sand e₂ (hlo1.trans h12) (h2hi.trans hhi_top)) hrG2_pos hrG2_inf
      have hs_pos : 0 < sqrtU T e_top2.s22 := sqrtU_pos T e_top2.s22_pos
      have hsf_n : ∀ e : ShapeEllipseU T, (e_top2.northNorm e).supportFn (0, -1) =
          (1 / sqrtU T e_top2.s22) * e_top2.cy + (1 / sqrtU T e_top2.s22) * e.supportFn (0, -1) := fun e => by
        dsimp only [northNorm]; rw [e.affineMap_supportFn]
        simp only [mul_zero, zero_mul, add_zero, zero_add, mul_neg, mul_one, neg_neg]
        congr 1
        simp only [supportFn, halfWidth, quadForm, mul_zero, zero_mul, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0), neg_sq, neg_zero, one_pow, mul_one]
        have hsq1 := sqrtU_sq T (mul_nonneg e.s22_pos.le (sq_nonneg (1 / sqrtU T e_top2.s22)))
        have hsq2 := sqrtU_sq T e.s22_pos.le
        have hsr : sqrtU T (e.s22 * (1 / sqrtU T e_top2.s22) ^ 2) = (1 / sqrtU T e_top2.s22) * sqrtU T e.s22 := by
          have hm : ((1 / sqrtU T e_top2.s22) * sqrtU T e.s22) ^ 2 = e.s22 * (1 / sqrtU T e_top2.s22) ^ 2 := by rw [mul_pow, hsq2]; ring
          nlinarith only [hsq1, hm, sqrtU_nonneg T (e.s22 * (1 / sqrtU T e_top2.s22) ^ 2),
            mul_nonneg (one_div_pos.mpr hs_pos).le (sqrtU_nonneg T e.s22)]
        rw [hsr]; ring
      have hnd_dom : (3 / 4 : T.carrier) * ((e_top2.northNorm e_hi).supportFn (0, -1) - (e_top2.northNorm e_lo).supportFn (0, -1)) ≤
          (e_top2.northNorm e₂).supportFn (0, -1) - (e_top2.northNorm e₁).supportFn (0, -1) := by
        rw [hsf_n e_hi, hsf_n e_lo, hsf_n e₂, hsf_n e₁]
        have hm := mul_le_mul_of_nonneg_left hrot_dom (one_div_pos.mpr hs_pos).le
        linarith only [hm,
          show (1 / sqrtU T e_top2.s22) * ((3 / 4 : T.carrier) * (e_hi.supportFn (0, -1) - e_lo.supportFn (0, -1))) =
            (3 / 4 : T.carrier) * ((1 / sqrtU T e_top2.s22 * e_top2.cy + 1 / sqrtU T e_top2.s22 * e_hi.supportFn (0, -1)) -
              (1 / sqrtU T e_top2.s22 * e_top2.cy + 1 / sqrtU T e_top2.s22 * e_lo.supportFn (0, -1))) by ring,
          show (1 / sqrtU T e_top2.s22) * (e₂.supportFn (0, -1) - e₁.supportFn (0, -1)) =
            (1 / sqrtU T e_top2.s22 * e_top2.cy + 1 / sqrtU T e_top2.s22 * e₂.supportFn (0, -1)) -
              (1 / sqrtU T e_top2.s22 * e_top2.cy + 1 / sqrtU T e_top2.s22 * e₁.supportFn (0, -1)) by ring]
      have hnn : 0 ≤ (e_top2.northNorm e_hi).supportFn (0, -1) - (e_top2.northNorm e_lo).supportFn (0, -1) :=
        sub_nonneg.mpr ((subset_iff_supportFn_le T _ _).mp (northNorm_subset_mono e_top2 (hlo1.trans (h12.trans h2hi))) (0, -1))
      have hm1 := mul_le_mul_of_nonneg_left hnd_dom (show 0 ≤ (4 / 5 : T.carrier) * rG2 ^ 2 by positivity)
      have h2 := mul_le_mul_of_nonneg_left ht_lh.2 (by norm_num : (0 : T.carrier) ≤ 1 / 4)
      have h3 : (1 / 4 : T.carrier) * ((5 / 4 : T.carrier) * rG2 ^ 2 * ((e_top2.northNorm e_hi).supportFn (0, -1) - (e_top2.northNorm e_lo).supportFn (0, -1))) ≤
          (4 / 5 : T.carrier) * rG2 ^ 2 * ((3 / 4 : T.carrier) * ((e_top2.northNorm e_hi).supportFn (0, -1) - (e_top2.northNorm e_lo).supportFn (0, -1))) := by
        have : 0 ≤ rG2 ^ 2 * ((e_top2.northNorm e_hi).supportFn (0, -1) - (e_top2.northNorm e_lo).supportFn (0, -1)) := by positivity
        nlinarith only [this]
      linarith only [ht_12.1, hm1, h2, h3]
    have hφ_sp := phiMinU_spec T u₁ u₂
    have hpi_ge1 : (1 : T.carrier) ≤ piU T / 2 := by
      have hR : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
      simpa only [piU, map_div₀, map_one, map_ofNat] using (ofReal_le_iff T).mpr hR
    have hφs_10 : |φ_star| ≤ (1 / 10 : T.carrier) := by
      have h := (isInfinitesimal_iff_lt.mp hφ_star_inf) (1 / 10) (by norm_num)
      rw [map_div₀, map_one, map_ofNat] at h; exact h.le
    have hφ_test_bd : |φ_fn x_dom - φ_star| ≤ 2 := by
      have htri : |φ_fn x_dom - φ_star| ≤ |φ_fn x_dom| + |φ_star| := abs_sub _ _
      have hpi_le : piU T / 2 ≤ (17 / 10 : T.carrier) := by
        have hR : Real.pi / 2 ≤ 17 / 10 := by linarith [Real.pi_lt_d2]
        simpa only [piU, map_div₀, map_ofNat] using (ofReal_le_iff T).mpr hR
      have h1 : |φ_fn x_dom| ≤ piU T / 2 := abs_le.mpr ⟨hφ_sp.1, hφ_sp.2.1⟩
      linarith only [htri, h1, hpi_le, hφs_10]
    have hφ_test_min : ∀ φ : T.carrier, |φ| ≤ (1 / 10 : T.carrier) →
        npDiff e₁ e₂ (φ_fn x_dom - φ_star) ≤ npDiff e₁ e₂ φ := fun φ hφ => by
      have hnp_rot : ∀ ψ : T.carrier, npDiff e₁ e₂ ψ = npDiff u₁ u₂ (ψ + φ_star) := fun ψ => by
        dsimp only [npDiff, e₁, e₂]
        rw [rotate_supportTheta, rotate_supportTheta]
        have heq : piU T / 2 + ψ - -φ_star = piU T / 2 + (ψ + φ_star) := by ring
        rw [heq]
      rw [hnp_rot, hnp_rot, sub_add_cancel]
      exact hφ_sp.2.2 (φ + φ_star)
        (by linarith only [hpi_ge1, (abs_le.mp hφ).1, (abs_le.mp hφs_10).1])
        (by linarith only [hpi_ge1, (abs_le.mp hφ).2, (abs_le.mp hφs_10).2])
    have hnd_e1 : e₁.nearDisk sB := fun α => by dsimp only [e₁]; rw [rotate_supportTheta]; exact hnd _ _
    have hnd_e2 : e₂.nearDisk sB := fun α => by dsimp only [e₂]; rw [rotate_supportTheta]; exact hnd _ _
    exact stage2_subcase2b_pullback_pin e_lo e₁ e₂ e_hi e_top2 hlo1 h12 h2hi hhi_top (hErot_disk _)
      hsB0 hsB_inf (hErot_nd _) hnd_e1 hnd_e2 (hErot_nd _) (hErot_nd _)
      hrG2_pos hrG2_inf ha4G2_0 ha4G2_inf hgap_e2 hw0_2 hθ0_2_c hθ0_2_s hsT2_0 hsT2_inf
      (hH2_props ya).2.2.2 (hH2_props yb).2.2.2 hΛ_pos hA0_o hM2_o hsub_south hφ_test_bd hφ_test_min
  -- Step 11: Final contradiction from Pass 2's two `k_c`-separated pinned boxes!
  have hpin2_a := hpull2 ya1 yb1 hylt1 (hpinned2 (ya1, yb1) (by simp))
  have hpin2_b := hpull2 ya2 yb2 hylt2 (hpinned2 (ya2, yb2) (by simp))
  set w1_h0 : Fin 3 → Fin N_h0_1 := fun j => map2_to_h0 j ((if isGrow4 then yb1 else ya1) j)
  set w2_h0 : Fin 3 → Fin N_h0_1 := fun j => map2_to_h0 j ((if isGrow4 then yb2 else ya2) j)
  have hsep_w : (w1_h0 k_c).1 + 2 ≤ (w2_h0 k_c).1 := by
    have h1 : ((if isGrow4 then yb1 else ya1) k_c).1 + 2 ≤ ((if isGrow4 then yb2 else ya2) k_c).1 := by
      cases isGrow4 <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · have := hylt1 k_c; simp only [Fin.lt_def] at this; omega
      · have := hylt2 k_c; simp only [Fin.lt_def] at this; omega
    have hp1 : ((if isGrow4 then yb1 else ya1) k_c).1 + 1 < ((if isGrow4 then yb2 else ya2) k_c).1 := by omega
    have hlt_a : (if isGrow4 then yb1 else ya1) k_c < ⟨((if isGrow4 then yb1 else ya1) k_c).1 + 1, by omega⟩ := by
      simp [Fin.lt_def]
    have hlt_b : (⟨((if isGrow4 then yb1 else ya1) k_c).1 + 1, by omega⟩ : Fin L_c2) < (if isGrow4 then yb2 else ya2) k_c := by
      simp [Fin.lt_def]; omega
    have h1' : (map2_to_h0 k_c ((if isGrow4 then yb1 else ya1) k_c)).1 <
        (map2_to_h0 k_c ⟨((if isGrow4 then yb1 else ya1) k_c).1 + 1, by omega⟩).1 := hmap2_h0 k_c hlt_a
    have h2' : (map2_to_h0 k_c ⟨((if isGrow4 then yb1 else ya1) k_c).1 + 1, by omega⟩).1 <
        (map2_to_h0 k_c ((if isGrow4 then yb2 else ya2) k_c)).1 := hmap2_h0 k_c hlt_b
    dsimp only [w1_h0, w2_h0]; omega
  set y1_p := fun j => ι_phi j (w1_h0 j)
  set y2_p := fun j => ι_phi j (w2_h0 j)
  have hy1_eq : y1_p = (if isGrow4 then fun j => map2_to_phi j (yb1 j) else fun j => map2_to_phi j (ya1 j)) := by
    cases isGrow4 <;> rfl
  have hy2_eq : y2_p = (if isGrow4 then fun j => map2_to_phi j (yb2 j) else fun j => map2_to_phi j (ya2 j)) := by
    cases isGrow4 <;> rfl
  dsimp only at hpin2_a hpin2_b
  rw [← hy1_eq] at hpin2_a; rw [← hy2_eq] at hpin2_b
  have hhw1 : |(φ_fn y1_p - φ_star) - (-2 * ofReal T w0_2 * rG2)| < ofReal T (|w0_2| / 100) * rG2 :=
    isLittleO_abs_lt_mul hpin2_a hrG2_pos (by positivity)
  have hhw2 : |(φ_fn y2_p - φ_star) - (-2 * ofReal T w0_2 * rG2)| < ofReal T (|w0_2| / 100) * rG2 :=
    isLittleO_abs_lt_mul hpin2_b hrG2_pos (by positivity)
  have hlo_abs : ∀ d : T.carrier, |d - (-2 * ofReal T w0_2 * rG2)| < ofReal T (|w0_2| / 100) * rG2 →
      (199 / 100 : T.carrier) * ofReal T |w0_2| * rG2 < |d| := fun d hd => by
    have htri := abs_sub_abs_le_abs_sub (-2 * ofReal T w0_2 * rG2) d
    rw [abs_sub_comm] at htri
    have h2 : |-2 * ofReal T w0_2 * rG2| = 2 * ofReal T |w0_2| * rG2 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : T.carrier) < 2), abs_of_pos hrG2_pos, ← ofReal_abs]
    have h100 : ofReal T (|w0_2| / 100) = ofReal T |w0_2| / 100 := by rw [map_div₀, map_ofNat]
    rw [h2] at htri; rw [h100] at hd; linarith only [htri, hd]
  have hd1_gt := hlo_abs (φ_fn y1_p - φ_star) hhw1
  have hd2_gt := hlo_abs (φ_fn y2_p - φ_star) hhw2
  have hw2_posT : (0 : T.carrier) < ofReal T |w0_2| * rG2 := by
    have : 0 < ofReal T |w0_2| := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (abs_pos.mpr hw0_2)
    positivity
  rcases hphi_dich with hconst | hsep_ratio
  · have heq : φ_fn y1_p = φ_star := hconst w1_h0
    rw [heq, sub_self, abs_zero] at hd1_gt; linarith only [hd1_gt, hw2_posT]
  · have hsep := hsep_ratio w1_h0 w2_h0 hsep_w
    have hdiff : |φ_fn y2_p - φ_fn y1_p| < (2 / 100 : T.carrier) * ofReal T |w0_2| * rG2 := by
      have htri : |φ_fn y2_p - φ_fn y1_p| ≤
          |(φ_fn y2_p - φ_star) - (-2 * ofReal T w0_2 * rG2)| +
          |(φ_fn y1_p - φ_star) - (-2 * ofReal T w0_2 * rG2)| := by
        have heq : φ_fn y2_p - φ_fn y1_p =
            ((φ_fn y2_p - φ_star) - (-2 * ofReal T w0_2 * rG2)) -
            ((φ_fn y1_p - φ_star) - (-2 * ofReal T w0_2 * rG2)) := by ring
        rw [heq]; exact abs_sub _ _
      have h100 : ofReal T (|w0_2| / 100) = ofReal T |w0_2| / 100 := by rw [map_div₀, map_ofNat]
      rw [h100] at hhw1 hhw2; linarith only [htri, hhw1, hhw2]
    have hmin_gt : (199 / 100 : T.carrier) * ofReal T |w0_2| * rG2 <
        min |φ_fn y1_p - φ_star| |φ_fn y2_p - φ_star| := lt_min hd1_gt hd2_gt
    linarith only [hsep, hdiff, hmin_gt, hw2_posT]

end EllipseOrders
