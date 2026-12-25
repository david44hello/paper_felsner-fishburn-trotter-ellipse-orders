module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Defs.Core
public import EllipseOrders.Proofs.ProductRamsey
public import EllipseOrders.Proofs.EllipseHelpers
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lemma 2.7 & Theorem 2.8 — Root Area-Growth Dichotomy (`C14`)

Proves `lem_2_7_and_thm_2_8_root_dichotomy_proved`:
1. Area-pinching vs. uniform `≥ 2×` exponential area growth via 5-color `2^4`-box Product Ramsey.
2. Root Area-Growth Dichotomy: if `[N]^4 ↪ (ℰ(ℝ²), ⊆)` for every `N`, then either Case I
   (arbitrarily large near-disk grids with `d_H ≤ ε`) or Case II (arbitrarily large uniform
   `≥ 2×` exponential-area grids) holds.
-/

namespace EllipseOrders.Proofs

open EllipseOrders

/-- If `E ⊆ B²_ℝ` and `π ≤ (1 + δ) * Area(E)` with `δ ≥ 0`, then `E.nearDisk (2 * δ)`. -/
private lemma nearDisk_of_subset_unitDisk_area {e : ShapeEllipse} {δ : ℝ} (hδ : 0 ≤ δ)
    (hsub : e.toSet ⊆ unitDisk2D) (harea : Real.pi ≤ (1 + δ) * e.area) :
    e.nearDisk (2 * δ) := by
  have haMax_le : e.aMax ≤ 1 := by
    have h1 := ShapeEllipse.subset_aMax_le (e₁ := e) (e₂ := unitDiskEllipse)
      (by rwa [unitDiskEllipse_toSet])
    have hu : unitDiskEllipse.aMax = 1 := by
      simp [unitDiskEllipse, ShapeEllipse.aMax, ShapeEllipse.trace]
    linarith
  have hprod : e.aMin * e.aMax = Real.sqrt e.det := e.aMin_mul_aMax
  have hdet_ge : 1 ≤ (1 + δ) * Real.sqrt e.det := by
    dsimp [ShapeEllipse.area] at harea
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have haMin_ge : 1 - δ ≤ e.aMin := by
    have h1 : 1 ≤ (1 + δ) * e.aMin := by
      have hpos : 0 < 1 + δ := by linarith
      have : e.aMin * e.aMax ≤ e.aMin * 1 :=
        mul_le_mul_of_nonneg_left haMax_le (le_of_lt e.aMin_pos)
      nlinarith
    have h2 : (1 + δ) * (1 - δ) = 1 - δ ^ 2 := by ring
    nlinarith [sq_nonneg δ]
  -- Bound `‖c‖ ≤ 1 - e.aMin ≤ δ`:
  have hc_le : Real.sqrt (e.cx ^ 2 + e.cy ^ 2) ≤ δ := by
    by_cases hc0 : e.cx ^ 2 + e.cy ^ 2 = 0
    · rw [hc0, Real.sqrt_zero]; exact hδ
    · let r := Real.sqrt (e.cx ^ 2 + e.cy ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hc0))
      have hr_sq : r ^ 2 = e.cx ^ 2 + e.cy ^ 2 := Real.sq_sqrt (by positivity)
      let u : ℝ × ℝ := (e.cx / r, e.cy / r)
      have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := by
        dsimp [u]
        have hrne : r ≠ 0 := ne_of_gt hr_pos
        field_simp; linarith
      have hsup_le : e.supportFn u ≤ 1 := by
        have := (ShapeEllipse.subset_iff_supportFn_le e unitDiskEllipse).mp
          (by rwa [unitDiskEllipse_toSet]) u
        rwa [unitDiskEllipse_supportFn u hu] at this
      have hdot : e.cx * u.1 + e.cy * u.2 = r := by
        dsimp [u]
        have hrne : r ≠ 0 := ne_of_gt hr_pos
        field_simp; linarith
      have hw_ge : e.aMin ≤ e.halfWidth u := (e.aMin_le_halfWidth_le_aMax hu).1
      dsimp [ShapeEllipse.supportFn] at hsup_le
      linarith
  -- Now bound `|h_e(cos θ, sin θ) - 1| ≤ 2 * δ` for every `θ`:
  intro θ
  have hu : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hsup_ub : e.supportFn (Real.cos θ, Real.sin θ) ≤ 1 :=
    (ShapeEllipse.subset_unitDisk_iff e).mp hsub θ
  have hw_ge : e.aMin ≤ e.halfWidth (Real.cos θ, Real.sin θ) :=
    (e.aMin_le_halfWidth_le_aMax hu).1
  have hcs : -(Real.sqrt (e.cx ^ 2 + e.cy ^ 2)) ≤ e.cx * Real.cos θ + e.cy * Real.sin θ := by
    have hsq : (e.cx * Real.cos θ + e.cy * Real.sin θ) ^ 2 ≤ e.cx ^ 2 + e.cy ^ 2 := by
      have hid : (e.cx ^ 2 + e.cy ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) -
          (e.cx * Real.cos θ + e.cy * Real.sin θ) ^ 2 =
          (e.cx * Real.sin θ - e.cy * Real.cos θ) ^ 2 := by ring
      rw [hu, mul_one] at hid
      nlinarith [sq_nonneg (e.cx * Real.sin θ - e.cy * Real.cos θ)]
    have habs : |e.cx * Real.cos θ + e.cy * Real.sin θ| ≤ Real.sqrt (e.cx ^ 2 + e.cy ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    exact neg_le_of_abs_le habs
  have hsup_lb : 1 - 2 * δ ≤ e.supportFn (Real.cos θ, Real.sin θ) := by
    dsimp [ShapeEllipse.supportFn]
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma hasExpAreaGridEmbedding_mono {M₁ M₂ : ℕ} (h : M₁ ≤ M₂)
    (hE : HasExpAreaGridEmbedding M₂) : HasExpAreaGridEmbedding M₁ := by
  obtain ⟨E, hord, hexp⟩ := hE
  refine ⟨fun x => E (fun i => Fin.castLE h (x i)), ?_, ?_⟩
  · intro x y
    have hle : x ≤ y ↔ (fun i => Fin.castLE h (x i)) ≤ (fun i => Fin.castLE h (y i)) := by
      constructor
      · intro hxy i; exact hxy i
      · intro hxy i; exact hxy i
    rw [hle, hord]
  · intro y t ht
    have ht2 : t.1 + 1 < M₂ := lt_of_lt_of_le ht h
    have h1 : (fun i : Fin 4 => Fin.castLE h (Fin.snoc (α := fun _ => Fin M₁) y t i)) =
        Fin.snoc (α := fun _ => Fin M₂) (fun i : Fin 3 => Fin.castLE h (y i)) (Fin.castLE h t) := by
      funext i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    have h2 : (fun i : Fin 4 => Fin.castLE h (Fin.snoc (α := fun _ => Fin M₁) y ⟨t.1 + 1, ht⟩ i)) =
        Fin.snoc (α := fun _ => Fin M₂) (fun i : Fin 3 => Fin.castLE h (y i)) ⟨(Fin.castLE h t).1 + 1, ht2⟩ := by
      funext i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [Fin.snoc_last]; rfl
      · simp only [Fin.snoc_castSucc]
    change 2 * (E (fun i => Fin.castLE h (Fin.snoc (α := fun _ => Fin M₁) y t i))).area ≤
      (E (fun i => Fin.castLE h (Fin.snoc (α := fun _ => Fin M₁) y ⟨t.1 + 1, ht⟩ i))).area
    rw [h1, h2]
    exact hexp (fun i => Fin.castLE h (y i)) (Fin.castLE h t) ht2

/-- Part 1 of C14: Lemma 2.7 (Area-Pinching vs. Uniform Exponential Area Growth). -/
theorem lem_2_7_area_dichotomy (M : ℕ) (ε : ℝ) (hM : 2 ≤ M) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ E : (Fin 4 → Fin N) → ShapeEllipse,
      (∀ x y, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet) →
      (∃ (ι : Fin 4 → Fin M → Fin N), (∀ i, StrictMono (ι i)) ∧
        ∀ x y : Fin 4 → Fin M,
          (E (fun i => ι i (y i))).area ≤ (1 + ε) * (E (fun i => ι i (x i))).area) ∨
      HasExpAreaGridEmbedding M := by
  let s : ℕ := Nat.ceil (16 / ε) + 1
  have hs_pos : 0 < s := Nat.succ_pos _
  have hpow16 : (16 : ℝ) ≤ (1 + ε) ^ s := by
    have hbern : 1 + (s : ℝ) * ε ≤ (1 + ε) ^ s := one_add_mul_le_pow (by linarith) s
    have hs_ge : 16 / ε ≤ (s : ℝ) := by
      have h1 : 16 / ε ≤ (Nat.ceil (16 / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (16 / ε) : ℝ) ≤ (s : ℝ) := by dsimp [s]; push_cast; linarith
      linarith
    have hmul : 16 ≤ (s : ℝ) * ε := by
      have := mul_le_mul_of_nonneg_right hs_ge (le_of_lt hε)
      rwa [div_mul_cancel₀ _ (ne_of_gt hε)] at this
    linarith
  let N₁ : ℕ := (M - 1) * s + 1
  have hM_le_N₁ : M ≤ N₁ := by
    have : M - 1 ≤ (M - 1) * s := Nat.le_mul_of_pos_right _ hs_pos
    dsimp [N₁]; omega
  obtain ⟨N, hN⟩ := product_ramsey_box_proved 4 (N₁ + 2) 5 (by norm_num)
  refine ⟨N, fun E hord => ?_⟩
  -- Telescoping path corners `p_0, p_1, p_2, p_3, p_4` of a `2^4`-box `q`:
  let path (q : Fin 4 → Fin N × Fin N) (k : ℕ) : Fin 4 → Fin N :=
    fun i => if i.1 < k then (q i).2 else (q i).1
  let col : (Fin 4 → Fin N × Fin N) → Fin 5 := fun q =>
    if (E (path q 4)).area ≤ (1 + ε) * (E (path q 0)).area then 0
    else if (1 + ε) * (E (path q 0)).area ^ 4 ≤ (E (path q 1)).area ^ 4 then 1
    else if (1 + ε) * (E (path q 1)).area ^ 4 ≤ (E (path q 2)).area ^ 4 then 2
    else if (1 + ε) * (E (path q 2)).area ^ 4 ≤ (E (path q 3)).area ^ 4 then 3
    else 4
  -- Key property of `col`: if `col q = k + 1`, then `(1 + ε) * area(path q k)^4 ≤ area(path q (k+1))^4`!
  have hcol_step : ∀ (q : Fin 4 → Fin N × Fin N) (k : Fin 4),
      col q = ⟨k.1 + 1, by omega⟩ →
      (1 + ε) * (E (path q k.1)).area ^ 4 ≤ (E (path q (k.1 + 1))).area ^ 4 := by
    intro q k hck
    fin_cases k
    · dsimp [col] at hck
      split_ifs at hck with h0 h1 h2 h3
      · simp at hck
      · exact h1
      · simp at hck
      · simp at hck
      · simp at hck
    · dsimp [col] at hck
      split_ifs at hck with h0 h1 h2 h3
      · simp at hck
      · simp at hck
      · exact h2
      · simp at hck
      · simp at hck
    · dsimp [col] at hck
      split_ifs at hck with h0 h1 h2 h3
      · simp at hck
      · simp at hck
      · simp at hck
      · exact h3
      · simp at hck
    · dsimp [col] at hck
      split_ifs at hck with h0 h1 h2 h3
      · simp at hck
      · simp at hck
      · simp at hck
      · simp at hck
      · push Not at h0 h1 h2 h3
        -- Product of 4 step ratios equals `area(path q 4)^4 / area(path q 0)^4 > (1 + ε)^4`,
        -- so if first 3 are `< 1 + ε`, the 4th must be `≥ 1 + ε`!
        by_contra h4
        push Not at h4
        have ha0 : 0 < (E (path q 0)).area := (E _).area_pos
        have ha1 : 0 < (E (path q 1)).area := (E _).area_pos
        have ha2 : 0 < (E (path q 2)).area := (E _).area_pos
        have ha3 : 0 < (E (path q 3)).area := (E _).area_pos
        have ha4 : 0 < (E (path q 4)).area := (E _).area_pos
        have hpos : 0 < 1 + ε := by linarith
        have hmul12 : (E (path q 2)).area ^ 4 < (1 + ε) ^ 2 * (E (path q 0)).area ^ 4 := by
          have : (1 + ε) * (E (path q 1)).area ^ 4 < (1 + ε) * ((1 + ε) * (E (path q 0)).area ^ 4) :=
            mul_lt_mul_of_pos_left h1 hpos
          nlinarith
        have hmul123 : (E (path q 3)).area ^ 4 < (1 + ε) ^ 3 * (E (path q 0)).area ^ 4 := by
          have : (1 + ε) * (E (path q 2)).area ^ 4 < (1 + ε) * ((1 + ε) ^ 2 * (E (path q 0)).area ^ 4) :=
            mul_lt_mul_of_pos_left hmul12 hpos
          nlinarith
        have hmul1234 : (E (path q 4)).area ^ 4 < (1 + ε) ^ 4 * (E (path q 0)).area ^ 4 := by
          have : (1 + ε) * (E (path q 3)).area ^ 4 < (1 + ε) * ((1 + ε) ^ 3 * (E (path q 0)).area ^ 4) :=
            mul_lt_mul_of_pos_left hmul123 hpos
          nlinarith
        have hbig : (1 + ε) ^ 4 * (E (path q 0)).area ^ 4 < (E (path q 4)).area ^ 4 := by
          have hpow := pow_lt_pow_left₀ h0 (le_of_lt (mul_pos hpos ha0)) (show 4 ≠ 0 by norm_num)
          rwa [mul_pow] at hpow
        linarith
  obtain ⟨ι', cStar, hι', hcol⟩ := hN col
  by_cases hc0 : cStar = 0
  · left
    let ι : Fin 4 → Fin M → Fin N := fun i x => ι' i ⟨x.1, by omega⟩
    refine ⟨ι, fun i a b hab => hι' i hab, fun x y => ?_⟩
    let a : Fin 4 → Fin (N₁ + 2) := fun _ => ⟨0, by omega⟩
    let b : Fin 4 → Fin (N₁ + 2) := fun _ => ⟨M - 1, by omega⟩
    have hab : ∀ i, a i < b i := fun _ => by change 0 < M - 1; omega
    have hq := hcol a b hab
    rw [hc0] at hq
    dsimp [col] at hq
    have hpinch : (E (path (fun i => (ι' i (a i), ι' i (b i))) 4)).area ≤
        (1 + ε) * (E (path (fun i => (ι' i (a i), ι' i (b i))) 0)).area := by
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hq
      split_ifs at hq <;> simp at hq
    have hlo_eq : path (fun i => (ι' i (a i), ι' i (b i))) 0 = fun i => ι' i (a i) := by
      funext i; simp [path]
    have hhi_eq : path (fun i => (ι' i (a i), ι' i (b i))) 4 = fun i => ι' i (b i) := by
      funext i; simp [path, i.2]
    rw [hlo_eq, hhi_eq] at hpinch
    have hle_y : (fun i => ι i (y i)) ≤ (fun i => ι' i (b i)) := fun i =>
      (hι' i).monotone (show (⟨(y i).1, by omega⟩ : Fin (N₁ + 2)) ≤ b i by
        change (y i).1 ≤ M - 1; omega)
    have hle_x : (fun i => ι' i (a i)) ≤ (fun i => ι i (x i)) := fun i =>
      (hι' i).monotone (show a i ≤ ⟨(x i).1, by omega⟩ by
        change 0 ≤ (x i).1; omega)
    have hy_area : (E (fun i => ι i (y i))).area ≤ (E (fun i => ι' i (b i))).area :=
      ShapeEllipse.subset_area_le ((hord _ _).mp hle_y)
    have hx_area : (E (fun i => ι' i (a i))).area ≤ (E (fun i => ι i (x i))).area :=
      ShapeEllipse.subset_area_le ((hord _ _).mp hle_x)
    have h1ε : 0 ≤ 1 + ε := by linarith
    nlinarith
  · right
    have hc_pos : 0 < cStar.1 := Fin.pos_of_ne_zero hc0
    let k : Fin 4 := ⟨cStar.1 - 1, by omega⟩
    have hcStar_eq : cStar = ⟨k.1 + 1, by omega⟩ := by
      apply Fin.ext; dsimp [k]; omega
    -- Every unit step along axis `k` inside `[N₁]^4` multiplies `area^4` by `≥ 1 + ε`:
    let ιInt : Fin 4 → Fin N₁ → Fin N := fun i x => ι' i ⟨x.1 + 1, by omega⟩
    have hunit : ∀ (u : Fin 4 → Fin N₁) (ht : (u k).1 + 1 < N₁),
        (1 + ε) * (E (fun i => ιInt i (u i))).area ^ 4 ≤
        (E (fun i => ιInt i (Function.update u k ⟨(u k).1 + 1, ht⟩ i))).area ^ 4 := by
      intro u ht
      let a : Fin 4 → Fin (N₁ + 2) := fun i =>
        if i.1 < k.1 then ⟨0, by omega⟩ else ⟨(u i).1 + 1, by omega⟩
      let b : Fin 4 → Fin (N₁ + 2) := fun i =>
        if i.1 < k.1 then ⟨(u i).1 + 1, by omega⟩
        else if i = k then ⟨(u k).1 + 2, by omega⟩
        else ⟨N₁ + 1, by omega⟩
      have hab : ∀ i, a i < b i := by
        intro i
        dsimp [a, b]
        split_ifs with h1 h2
        · change 0 < (u i).1 + 1; omega
        · rw [h2]; change (u k).1 + 1 < (u k).1 + 2; omega
        · change (u i).1 + 1 < N₁ + 1; omega
      have hq := hcol a b hab
      rw [hcStar_eq] at hq
      have hstep := hcol_step (fun i => (ι' i (a i), ι' i (b i))) k hq
      have hpk : path (fun i => (ι' i (a i), ι' i (b i))) k.1 = fun i => ιInt i (u i) := by
        funext i
        dsimp [path, a, b, ιInt]
        split_ifs with h1
        · rfl
        · rfl
      have hpk1 : path (fun i => (ι' i (a i), ι' i (b i))) (k.1 + 1) =
          fun i => ιInt i (Function.update u k ⟨(u k).1 + 1, ht⟩ i) := by
        funext i
        dsimp [path, a, b, ιInt]
        by_cases hik : i = k
        · rw [hik]
          have h1 : k.1 < k.1 + 1 := Nat.lt_succ_self _
          simp [h1]
        · have hne : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
          by_cases hlt : i.1 < k.1
          · have hlt1 : i.1 < k.1 + 1 := by omega
            simp [hlt, hlt1, hik]
          · have hlt1 : ¬ i.1 < k.1 + 1 := by omega
            simp [hlt, hlt1, hik]
      rw [hpk, hpk1] at hstep
      exact hstep
    -- Iterate `s` unit steps along axis `k`:
    have hstride : ∀ (u : Fin 4 → Fin N₁) (r : ℕ) (hr : (u k).1 + r < N₁),
        (1 + ε) ^ r * (E (fun i => ιInt i (u i))).area ^ 4 ≤
        (E (fun i => ιInt i (Function.update u k ⟨(u k).1 + r, hr⟩ i))).area ^ 4 := by
      intro u r
      induction r with
      | zero =>
        intro hr
        have heq : Function.update u k ⟨(u k).1 + 0, hr⟩ = u := by
          funext i
          by_cases hik : i = k
          · subst hik; simp
          · exact Function.update_of_ne hik _ u
        rw [heq]; simp
      | succ r ih =>
        intro hr
        have hr' : (u k).1 + r < N₁ := by omega
        have hprev := ih hr'
        let u' := Function.update u k ⟨(u k).1 + r, hr'⟩
        have hru' : (u' k).1 + 1 < N₁ := by simp only [u', Function.update_self]; omega
        have hnext := hunit u' hru'
        have hupd : Function.update u' k ⟨(u' k).1 + 1, hru'⟩ =
            Function.update u k ⟨(u k).1 + (r + 1), hr⟩ := by
          funext i
          by_cases hik : i = k
          · subst hik; simp [u', Nat.add_assoc]
          · simp [u', hik]
        rw [hupd] at hnext
        have h1 : (1 + ε) ^ (r + 1) * (E (fun i => ιInt i (u i))).area ^ 4 =
            (1 + ε) * ((1 + ε) ^ r * (E (fun i => ιInt i (u i))).area ^ 4) := by ring
        rw [h1]
        exact le_trans (mul_le_mul_of_nonneg_left hprev (by linarith)) hnext
    -- Swap axis `k` with axis `3 : Fin 4` and thin axis `k` by stride `s`:
    let perm : Equiv.Perm (Fin 4) := Equiv.swap k 3
    let emb : (Fin 4 → Fin M) → (Fin 4 → Fin N₁) := fun x i =>
      if i = k then ⟨(x 3).1 * s, by
        have hx : (x 3).1 ≤ M - 1 := by omega
        have : (x 3).1 * s ≤ (M - 1) * s := Nat.mul_le_mul_right s hx
        dsimp [N₁]; omega⟩
      else ⟨(x (perm i)).1, by omega⟩
    let E' : (Fin 4 → Fin M) → ShapeEllipse := fun x => E (fun i => ιInt i (emb x i))
    refine ⟨E', ?_, ?_⟩
    · intro x y
      rw [← hord]
      constructor
      · intro hxy i
        apply (hι' i).monotone
        dsimp [emb]
        split_ifs
        · change (x 3).1 * s + 1 ≤ (y 3).1 * s + 1
          exact Nat.add_le_add_right (Nat.mul_le_mul_right s (hxy 3)) 1
        · change (x (perm i)).1 + 1 ≤ (y (perm i)).1 + 1
          exact Nat.add_le_add_right (hxy (perm i)) 1
      · intro hle j
        let i := perm j
        have h1 := hle i
        have h2 : (emb x i).1 ≤ (emb y i).1 := by
          have := (hι' i).le_iff_le.mp h1
          change (emb x i).1 + 1 ≤ (emb y i).1 + 1 at this
          omega
        by_cases hj3 : j = 3
        · subst hj3
          have hik : i = k := by simp [i, perm]
          rw [hik] at h2
          simp only [emb, ↓reduceIte] at h2
          exact Nat.le_of_mul_le_mul_right h2 hs_pos
        · have hik : i ≠ k := by
            intro h
            have : perm i = perm k := congrArg perm h
            simp [i, perm] at this
            exact hj3 this
          simp only [emb, hik, ↓reduceIte] at h2
          simpa [i, perm] using h2
    · intro y t ht
      let x : Fin 4 → Fin M := Fin.snoc y t
      let x' : Fin 4 → Fin M := Fin.snoc y ⟨t.1 + 1, ht⟩
      have hx3 : x 3 = t := Fin.snoc_last (α := fun _ => Fin M) t y
      have hx'3 : x' 3 = ⟨t.1 + 1, ht⟩ := Fin.snoc_last (α := fun _ => Fin M) ⟨t.1 + 1, ht⟩ y
      have hts_lt : (emb x k).1 + s < N₁ := by
        have h1 : (t.1 + 1) ≤ M - 1 := by omega
        have h2 : (t.1 + 1) * s ≤ (M - 1) * s := Nat.mul_le_mul_right s h1
        have hembk : (emb x k).1 = t.1 * s := by simp [emb, hx3]
        rw [hembk]
        dsimp [N₁]; nlinarith
      have hupd : emb x' = Function.update (emb x) k ⟨(emb x k).1 + s, hts_lt⟩ := by
        funext i
        by_cases hik : i = k
        · subst hik
          apply Fin.ext
          simp only [emb, ↓reduceIte, hx3, hx'3, Function.update_self]
          ring
        · have hp3 : perm i ≠ 3 := by
            intro h
            apply hik
            have : perm (perm i) = perm 3 := congrArg perm h
            simpa [perm] using this
          apply Fin.ext
          simp only [emb, hik, ↓reduceIte, Function.update_of_ne hik]
          obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hp3
          rw [← hj]
          simp [x, x']
      have hst := hstride (emb x) s hts_lt
      rw [← hupd] at hst
      have h16 : (2 * (E' x).area) ^ 4 ≤ (E' x').area ^ 4 := by
        have h24 : (2 * (E' x).area) ^ 4 = 16 * (E' x).area ^ 4 := by ring
        rw [h24]
        have ha4 : 0 ≤ (E' x).area ^ 4 := by positivity
        exact le_trans (mul_le_mul_of_nonneg_right hpow16 ha4) hst
      have hpos2 : 0 ≤ (E' x').area := le_of_lt (E' x').area_pos
      by_contra hlt
      push Not at hlt
      have := pow_lt_pow_left₀ hlt hpos2 (show 4 ≠ 0 by norm_num)
      linarith

/-- C14: Lemma 2.7 & Theorem 2.8 (Root Area-Growth Dichotomy). -/
theorem lem_2_7_and_thm_2_8_root_dichotomy_proved :
    (∀ (M : ℕ) (ε : ℝ), 2 ≤ M → 0 < ε →
      ∃ N : ℕ, ∀ E : (Fin 4 → Fin N) → ShapeEllipse,
        (∀ x y, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet) →
        (∃ (ι : Fin 4 → Fin M → Fin N), (∀ i, StrictMono (ι i)) ∧
          ∀ x y : Fin 4 → Fin M,
            (E (fun i => ι i (y i))).area ≤ (1 + ε) * (E (fun i => ι i (x i))).area) ∨
        HasExpAreaGridEmbedding M) ∧
    ((∀ N : ℕ, HasEllipseGridEmbedding 4 N) →
      (∀ (N : ℕ) (ε : ℝ), 0 < ε → HasNearDiskGridEmbedding N ε) ∨
      (∀ M : ℕ, HasExpAreaGridEmbedding M)) := by
  refine ⟨lem_2_7_area_dichotomy, ?_⟩
  intro hAll
  by_cases hExp : ∀ M : ℕ, HasExpAreaGridEmbedding M
  · exact Or.inr hExp
  · left
    push Not at hExp
    obtain ⟨M₀, hNoM₀⟩ := hExp
    intro N ε hε
    by_cases hN0 : N = 0
    · subst hN0
      refine ⟨fun x => Fin.elim0 (x 0), fun x => Fin.elim0 (x 0), fun x => Fin.elim0 (x 0)⟩
    · by_cases hN1 : N = 1
      · subst hN1
        refine ⟨fun _ => unitDiskEllipse,
          fun _ => ⟨by rw [unitDiskEllipse_toSet], unitDiskEllipse_nearDisk ε (le_of_lt hε)⟩,
          fun x y => ?_⟩
        have hxy : x = y := funext fun i => Subsingleton.elim _ _
        simp [hxy]
      · have hN2 : 2 ≤ N := by omega
        let M := max N M₀
        have hM2 : 2 ≤ M := le_trans hN2 (le_max_left _ _)
        have hNoM : ¬ HasExpAreaGridEmbedding M := fun hM =>
          hNoM₀ (hasExpAreaGridEmbedding_mono (le_max_right N M₀) hM)
        obtain ⟨Nbig, hNbig⟩ := lem_2_7_area_dichotomy M (ε / 2) hM2 (half_pos hε)
        obtain ⟨Eset, hEell, hEord⟩ := hAll Nbig
        have hSh : ∀ x, ∃ e : ShapeEllipse, e.toSet = Eset x :=
          fun x => (isPlanarEllipse_iff_exists_shape (Eset x)).mp (hEell x)
        let E : (Fin 4 → Fin Nbig) → ShapeEllipse := fun x => Classical.choose (hSh x)
        have hEeq : ∀ x, (E x).toSet = Eset x := fun x => Classical.choose_spec (hSh x)
        have hEord' : ∀ x y, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet := by
          intro x y; rw [hEeq x, hEeq y]; exact hEord x y
        rcases hNbig E hEord' with ⟨ι, hι, hpinch⟩ | hExpM
        · let topC : Fin 4 → Fin M := fun _ => ⟨M - 1, by omega⟩
          let eTop : ShapeEllipse := E (fun i => ι i (topC i))
          let F : (Fin 4 → Fin N) → ShapeEllipse :=
            fun x => eTop.northNorm (E (fun i => ι i (Fin.castLE (le_max_left N M₀) (x i))))
          refine ⟨F, fun x => ?_, fun x y => ?_⟩
          · have hsub_top : (E (fun i => ι i (Fin.castLE (le_max_left N M₀) (x i)))).toSet ⊆
                eTop.toSet := by
              rw [← hEord']
              intro i
              apply (hι i).monotone
              change (x i).1 ≤ M - 1
              omega
            have hsubB : (F x).toSet ⊆ unitDisk2D := by
              rw [← eTop.northNorm_self]
              exact (ShapeEllipse.northNorm_subset_iff eTop _ _).mpr hsub_top
            have harea : Real.pi ≤ (1 + ε / 2) * (F x).area := by
              have h1 := hpinch (fun i => Fin.castLE (le_max_left N M₀) (x i)) topC
              -- Since `northNorm` is an affine map with `|det M| = 1 / √(eTop.det)`,
              -- `(F x).area = E(x).area / √(eTop.det) = π * E(x).area / eTop.area`!
              have hdet_pos : 0 < Real.sqrt (eTop.s22 / eTop.det) * (1 / Real.sqrt eTop.s22) :=
                mul_pos (Real.sqrt_pos.mpr (div_pos eTop.s22_pos eTop.hdet))
                  (one_div_pos.mpr (Real.sqrt_pos.mpr eTop.s22_pos))
              have hdet_eq : Real.sqrt (eTop.s22 / eTop.det) * (1 / Real.sqrt eTop.s22) -
                  (-eTop.s12 / Real.sqrt (eTop.s22 * eTop.det)) * 0 = 1 / Real.sqrt eTop.det := by
                rw [mul_zero, sub_zero, Real.sqrt_div (le_of_lt eTop.s22_pos)]
                have hne : Real.sqrt eTop.s22 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr eTop.s22_pos)
                field_simp
              have hFarea : (F x).area = Real.pi *
                  (E (fun i => ι i (Fin.castLE (le_max_left N M₀) (x i)))).area / eTop.area := by
                dsimp [F, ShapeEllipse.northNorm]
                rw [ShapeEllipse.affineMap_area, hdet_eq,
                  abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr eTop.det_pos))]
                dsimp [ShapeEllipse.area]
                have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
                have hrt : Real.sqrt eTop.det ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr eTop.det_pos)
                field_simp
              rw [hFarea]
              have htop_pos : 0 < eTop.area := eTop.area_pos
              rw [mul_div_assoc', le_div_iff₀ htop_pos]
              have hpi : 0 < Real.pi := Real.pi_pos
              nlinarith
            have hnear := nearDisk_of_subset_unitDisk_area (le_of_lt (half_pos hε)) hsubB harea
            have h2ε : 2 * (ε / 2) = ε := by ring
            rw [h2ε] at hnear
            exact ⟨hsubB, hnear⟩
          · dsimp [F]
            rw [ShapeEllipse.northNorm_subset_iff, ← hEord']
            constructor
            · intro hxy i; exact (hι i).monotone (hxy i)
            · intro hle i
              have := (hι i).le_iff_le.mp (hle i)
              exact this
        · exact (hNoM hExpM).elim

end EllipseOrders.Proofs
