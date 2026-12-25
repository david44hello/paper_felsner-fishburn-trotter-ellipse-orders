module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.QuadSandwich
public import EllipseOrders.Proofs.ProductRamsey

@[expose] public section

noncomputable section

/-!
# Single-Grid Quadratic-Dominance Closure (`thm:hquad`)

Formalizes Section 4.2 and Appendix B of the paper over every `T : UltraTree`:
- Reusable hereditary comparable-elimination (`lex_ramsey_hereditary`) and extremal-corner
  ratio separation (`lex_ramsey_extremal_ratio`) over `UltraTree`;
- Interior box dual-quartic scales (`A0Box`, `M2Box`, `a4Box`) and Hypothesis `(H-Quad)`
  (`IsHQuad`), with hereditariness on product subgrids;
- Step 1: Hereditary comparable-elimination on `h₀` and `α₂`, proving `(eq:box8)`
  (`M2Box B_x ∈ [7 a₂(e_orig(x)), 9 a₂(e_orig(x))]`) and `c_quad(e_orig(x))`, `ρ_Δ(e_orig(x))`;
- Step 2: All 6 explicit box placements of Appendix B (`Cases 1a, 1b, 2a, 2b, 3a, 3b`) with
  two-zone contradiction `(eq:sep14)`;
- Step 3: Case 4 (`k₂ = k₀ = 1`, same direction) via Retained-Edge Pinning `(eq:pin4)`,
  Pass 1 (with corner box `B_corner`), pure rotation `R_{c_*}` invariance `(eq:inv2)`, and
  Pass 2 closure;
- Master Theorem `thm_4_4_hquad`.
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

/-! ### Part 1: Reusable Lex-Ramsey Hereditary Comparable-Elimination & Extremal Ratio -/

/-- A function `g : (Fin 3 → Fin M) → T.carrier` has *hereditary factor-`C₁` decay/growth*
along top axis `k₁` with sign `sgn ∈ {1, -1}` (`isGrow = false` means shrinking, `true` means growing),
and full coordinatewise extremal-corner monotonicity via `σ : Fin 3 → T.carrier` (`σ k₁ = sgn`). -/
structure IsLexFactor (T : UltraTree) (M : ℕ) (g : (Fin 3 → Fin M) → T.carrier)
    (k₁ : Fin 3) (sgn : T.carrier) (C₁ : ℝ) (isGrow : Bool) : Prop where
  hsgn : sgn = 1 ∨ sgn = -1
  hC₁ : 2 ≤ C₁
  -- Strict signed lex order along top axis `k₁`: EVERY point on slice `t` is strictly below EVERY point on slice `t'` (when `t < t'`)
  hlex_top : ∀ (x y : Fin 3 → Fin M), x k₁ < y k₁ → sgn * g x < sgn * g y
  -- Existence of a sign vector `σ` making every `x` the `g`-minimum of its `σ`-positive orthant
  hlex_orthant : ∃ σ : Fin 3 → Bool,
    σ k₁ = (sgn == 1) ∧
    ∀ (x y : Fin 3 → Fin M),
      (∀ j, if σ j then x j ≤ y j else y j ≤ x j) → g x ≤ g y
  -- Positive unit steps along `k₁`
  hstep_pos : ∀ (x : Fin 3 → Fin M) (t : Fin M) (ht : t.1 + 1 < M),
    0 < sgn * (g (Function.update x k₁ ⟨t.1 + 1, ht⟩) - g (Function.update x k₁ t))
  -- Factor `C₁` adjacent-slice ratio
  hratio : ∀ (x x' : Fin 3 → Fin M) (t : Fin M) (ht1 : t.1 + 1 < M) (ht2 : t.1 + 2 < M),
    let s_lo := sgn * (g (Function.update x k₁ ⟨t.1 + 1, ht1⟩) - g (Function.update x k₁ t))
    let s_hi := sgn * (g (Function.update x' k₁ ⟨t.1 + 2, ht2⟩) - g (Function.update x' k₁ ⟨t.1 + 1, ht1⟩))
    if isGrow then ofReal T C₁ * s_lo ≤ s_hi else ofReal T C₁ * s_hi ≤ s_lo

/-- Step-ratio power inequality on strictly separated slices `t₁ < t₂` from `IsLexFactor`. -/
lemma IsLexFactor.step_pow_lt {T : UltraTree} {M : ℕ} {g : (Fin 3 → Fin M) → T.carrier}
    {k₁ : Fin 3} {sgn : T.carrier} {C₁ : ℝ} {isGrow : Bool}
    (h : IsLexFactor T M g k₁ sgn C₁ isGrow)
    (x x' : Fin 3 → Fin M) {t₁ t₂ : ℕ} (ht : t₁ < t₂) (h1 : t₁ + 1 < M) (h2 : t₂ + 1 < M) :
    let s₁ := sgn * (g (Function.update x k₁ ⟨t₁ + 1, h1⟩) - g (Function.update x k₁ ⟨t₁, by omega⟩))
    let s₂ := sgn * (g (Function.update x' k₁ ⟨t₂ + 1, h2⟩) - g (Function.update x' k₁ ⟨t₂, by omega⟩))
    if isGrow then ofReal T C₁ ^ (t₂ - t₁) * s₁ ≤ s₂
    else ofReal T C₁ ^ (t₂ - t₁) * s₂ ≤ s₁ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt ht)
  have ht2 : t₂ = t₁ + 1 + d := by omega
  subst ht2
  rw [show t₁ + 1 + d - t₁ = d + 1 by omega]
  clear ht hd
  induction d generalizing x' with
  | zero =>
    simp only [Nat.add_zero, Nat.zero_add, pow_one]
    exact h.hratio x x' ⟨t₁, by omega⟩ h1 h2
  | succ d ih =>
    have hmid : t₁ + 1 + d + 1 < M := by omega
    have hstep := h.hratio x' x' ⟨t₁ + 1 + d, by omega⟩ hmid h2
    have hprev := ih x' hmid
    have hC_nn : 0 ≤ ofReal T C₁ := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by linarith [h.hC₁])
    cases hG : isGrow <;> simp only [hG, Bool.false_eq_true, ↓reduceIte] at hstep hprev ⊢
    · have h1' := mul_le_mul_of_nonneg_left hstep (pow_nonneg hC_nn (d + 1))
      rw [pow_succ']
      calc ofReal T C₁ * ofReal T C₁ ^ (d + 1) * _
          = ofReal T C₁ ^ (d + 1) * (ofReal T C₁ * _) := by ring
        _ ≤ ofReal T C₁ ^ (d + 1) * _ := h1'
        _ ≤ _ := hprev
    · have h1' := mul_le_mul_of_nonneg_left hprev hC_nn
      rw [pow_succ']
      calc ofReal T C₁ * ofReal T C₁ ^ (d + 1) * _
          = ofReal T C₁ * (ofReal T C₁ ^ (d + 1) * _) := by ring
        _ ≤ ofReal T C₁ * _ := h1'
        _ ≤ _ := hstep

/-- Exact geometric sum bound: telescoping `g(x, b) - g(x, a)` from `IsLexFactor`. -/
lemma IsLexFactor.telescope_le {T : UltraTree} {M : ℕ} {g : (Fin 3 → Fin M) → T.carrier}
    {k₁ : Fin 3} {sgn : T.carrier} {C₁ : ℝ} {isGrow : Bool}
    (h : IsLexFactor T M g k₁ sgn C₁ isGrow)
    (x : Fin 3 → Fin M) {a b : ℕ} (hab : a < b) (hb : b < M) :
    let diff := sgn * (g (Function.update x k₁ ⟨b, hb⟩) - g (Function.update x k₁ ⟨a, by omega⟩))
    let s_bot := sgn * (g (Function.update x k₁ ⟨a + 1, by omega⟩) - g (Function.update x k₁ ⟨a, by omega⟩))
    let s_top := sgn * (g (Function.update x k₁ ⟨b, hb⟩) - g (Function.update x k₁ ⟨b - 1, by omega⟩))
    if isGrow then
      s_top ≤ diff ∧ diff ≤ ofReal T (C₁ / (C₁ - 1)) * s_top
    else
      s_bot ≤ diff ∧ diff ≤ ofReal T (C₁ / (C₁ - 1)) * s_bot := by
  have hC1 : (0 : ℝ) < C₁ - 1 := by linarith [h.hC₁]
  have hC_pos : (0 : T.carrier) < ofReal T C₁ := by
    rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by linarith [h.hC₁])
  have hCm1_pos : (0 : T.carrier) < ofReal T C₁ - 1 := by
    have : ofReal T (C₁ - 1) = ofReal T C₁ - 1 := by rw [map_sub, map_one]
    rw [← this, ← map_zero (ofReal T)]; exact ofReal_strictMono T hC1
  have hfrac_eq : ofReal T (C₁ / (C₁ - 1)) = ofReal T C₁ / (ofReal T C₁ - 1) := by
    rw [map_div₀, map_sub, map_one]
  -- Telescoping sum over `j ∈ a..b-1`
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  have hb_eq : b = a + 1 + d := by omega
  subst hb_eq
  cases hG : isGrow
  · simp only [Bool.false_eq_true, ↓reduceIte]
    -- Shrinking: prove by induction on `d` that `s_bot ≤ diff ∧ diff ≤ (1 + C₁⁻¹ + ... + C₁⁻ᵈ) * s_bot ≤ (C₁/(C₁-1)) s_bot`
    have hind : ∀ k : ℕ, (hk : a + 1 + k < M) →
        sgn * (g (Function.update x k₁ ⟨a + 1, by omega⟩) - g (Function.update x k₁ ⟨a, by omega⟩)) ≤
          sgn * (g (Function.update x k₁ ⟨a + 1 + k, hk⟩) - g (Function.update x k₁ ⟨a, by omega⟩)) ∧
        (ofReal T C₁ - 1) * (sgn * (g (Function.update x k₁ ⟨a + 1 + k, hk⟩) - g (Function.update x k₁ ⟨a, by omega⟩))) +
          sgn * (g (Function.update x k₁ ⟨a + 1 + k, hk⟩) - g (Function.update x k₁ ⟨a + k, by omega⟩)) ≤
          ofReal T C₁ * (sgn * (g (Function.update x k₁ ⟨a + 1, by omega⟩) - g (Function.update x k₁ ⟨a, by omega⟩))) := by
      intro k
      induction k with
      | zero =>
        intro hk
        refine ⟨le_rfl, ?_⟩
        simp only [Nat.add_zero]; ring_nf; exact le_rfl
      | succ k ih =>
        intro hk
        obtain ⟨hlo, hhi⟩ := ih (by omega)
        have hstep_pos := h.hstep_pos x ⟨a + 1 + k, by omega⟩ (by show a + 1 + k + 1 < M; omega)
        have hrat := h.hratio x x ⟨a + k, by omega⟩ (by show a + k + 1 < M; omega) (by show a + k + 2 < M; omega)
        dsimp only at hstep_pos hrat
        rw [hG] at hrat; simp only [Bool.false_eq_true, ↓reduceIte] at hrat
        have he1 : a + k + 1 = a + 1 + k := by omega
        have he2 : a + k + 2 = a + 1 + (k + 1) := by omega
        have he3 : a + 1 + k + 1 = a + 1 + (k + 1) := by omega
        simp only [he1, he2, he3] at hstep_pos hrat
        have htel : sgn * (g (Function.update x k₁ ⟨a + 1 + (k + 1), hk⟩) - g (Function.update x k₁ ⟨a, by omega⟩)) =
            sgn * (g (Function.update x k₁ ⟨a + 1 + k, by omega⟩) - g (Function.update x k₁ ⟨a, by omega⟩)) +
            sgn * (g (Function.update x k₁ ⟨a + 1 + (k + 1), hk⟩) - g (Function.update x k₁ ⟨a + 1 + k, by omega⟩)) := by
          ring
        refine ⟨by linarith only [hlo, hstep_pos, htel], ?_⟩
        rw [htel]
        have hrat' : ofReal T C₁ * (sgn * (g (Function.update x k₁ ⟨a + 1 + (k + 1), hk⟩) -
              g (Function.update x k₁ ⟨a + 1 + k, by omega⟩))) ≤
            sgn * (g (Function.update x k₁ ⟨a + 1 + k, by omega⟩) - g (Function.update x k₁ ⟨a + k, by omega⟩)) := hrat
        have he4 : a + (k + 1) = a + 1 + k := by omega
        simp only [he4]
        linarith only [hhi, hrat']
    obtain ⟨hlo, hhi⟩ := hind d hb
    have hlast_pos := h.hstep_pos x ⟨a + d, by omega⟩ (by show a + d + 1 < M; omega)
    dsimp only at hlast_pos
    have hed : a + d + 1 = a + 1 + d := by omega
    simp only [hed] at hlast_pos
    refine ⟨hlo, ?_⟩
    rw [hfrac_eq, div_mul_eq_mul_div, le_div_iff₀ hCm1_pos]
    linarith only [hhi, hlast_pos]
  · simp only [↓reduceIte]
    -- Growing: symmetric induction on `d`
    have hind : ∀ k : ℕ, (hk : a + 1 + k < M) →
        sgn * (g (Function.update x k₁ ⟨a + 1 + k, hk⟩) - g (Function.update x k₁ ⟨a + k, by omega⟩)) ≤
          sgn * (g (Function.update x k₁ ⟨a + 1 + k, hk⟩) - g (Function.update x k₁ ⟨a, by omega⟩)) ∧
        (ofReal T C₁ - 1) * (sgn * (g (Function.update x k₁ ⟨a + 1 + k, hk⟩) - g (Function.update x k₁ ⟨a, by omega⟩))) ≤
          ofReal T C₁ * (sgn * (g (Function.update x k₁ ⟨a + 1 + k, hk⟩) - g (Function.update x k₁ ⟨a + k, by omega⟩))) := by
      intro k
      induction k with
      | zero =>
        intro hk
        refine ⟨le_rfl, ?_⟩
        have hpos := h.hstep_pos x ⟨a, by omega⟩ hk
        simp only [Nat.add_zero]
        nlinarith only [hpos]
      | succ k ih =>
        intro hk
        obtain ⟨hlo, hhi⟩ := ih (by omega)
        have hstep_pos := h.hstep_pos x ⟨a + 1 + k, by omega⟩ (by show a + 1 + k + 1 < M; omega)
        have hrat := h.hratio x x ⟨a + k, by omega⟩ (by show a + k + 1 < M; omega) (by show a + k + 2 < M; omega)
        dsimp only at hstep_pos hrat
        rw [hG] at hrat; simp only [↓reduceIte] at hrat
        have he1 : a + k + 1 = a + 1 + k := by omega
        have he2 : a + k + 2 = a + 1 + (k + 1) := by omega
        have he3 : a + 1 + k + 1 = a + 1 + (k + 1) := by omega
        simp only [he1, he2, he3] at hstep_pos hrat
        have htel : sgn * (g (Function.update x k₁ ⟨a + 1 + (k + 1), hk⟩) - g (Function.update x k₁ ⟨a, by omega⟩)) =
            sgn * (g (Function.update x k₁ ⟨a + 1 + k, by omega⟩) - g (Function.update x k₁ ⟨a, by omega⟩)) +
            sgn * (g (Function.update x k₁ ⟨a + 1 + (k + 1), hk⟩) - g (Function.update x k₁ ⟨a + 1 + k, by omega⟩)) := by
          ring
        have hprev_pos := h.hstep_pos x ⟨a + k, by omega⟩ (by show a + k + 1 < M; omega)
        dsimp only at hprev_pos; simp only [he1] at hprev_pos
        have hprev_nn : 0 ≤ sgn * (g (Function.update x k₁ ⟨a + 1 + k, by omega⟩) - g (Function.update x k₁ ⟨a, by omega⟩)) :=
          le_trans hprev_pos.le hlo
        have he4 : a + (k + 1) = a + 1 + k := by omega
        simp only [he4]
        refine ⟨by linarith only [hprev_nn, htel], ?_⟩
        rw [htel]
        have hrat' : ofReal T C₁ * (sgn * (g (Function.update x k₁ ⟨a + 1 + k, by omega⟩) -
              g (Function.update x k₁ ⟨a + k, by omega⟩))) ≤
            sgn * (g (Function.update x k₁ ⟨a + 1 + (k + 1), hk⟩) - g (Function.update x k₁ ⟨a + 1 + k, by omega⟩)) := hrat
        linarith only [hhi, hrat']
    obtain ⟨hlo, hhi⟩ := hind d hb
    have heq_sub : a + 1 + d - 1 = a + d := by omega
    refine ⟨by simpa [heq_sub] using hlo, ?_⟩
    rw [hfrac_eq, div_mul_eq_mul_div, le_div_iff₀ hCm1_pos]
    simpa [heq_sub, mul_comm] using hhi

/-- Hereditary preservation of `IsLexFactor` on EVERY product subgrid `τ : Fin 3 → Fin M' → Fin M`
(with factor `C₁ - 1`, provided `C₁ ≥ 3`). -/
lemma IsLexFactor.restrict {T : UltraTree} {M M' : ℕ} {g : (Fin 3 → Fin M) → T.carrier}
    {k₁ : Fin 3} {sgn : T.carrier} {C₁ : ℝ} {isGrow : Bool}
    (h : IsLexFactor T M g k₁ sgn C₁ isGrow) (hC3 : 3 ≤ C₁)
    (τ : Fin 3 → Fin M' → Fin M) (hτ : ∀ j, StrictMono (τ j)) :
    IsLexFactor T M' (fun x => g (fun j => τ j (x j))) k₁ sgn (C₁ - 1) isGrow := by
  refine ⟨h.hsgn, by linarith, ?_, ?_, ?_, ?_⟩
  · intro x y hlt; exact h.hlex_top _ _ (hτ k₁ hlt)
  · obtain ⟨σ, hσk, hσm⟩ := h.hlex_orthant
    refine ⟨σ, hσk, fun x y hxy => hσm _ _ fun j => ?_⟩
    have hj := hxy j; split_ifs at hj ⊢ <;> exact (hτ j).monotone hj
  · intro x t ht
    have hlt : τ k₁ t < τ k₁ ⟨t.1 + 1, ht⟩ := hτ k₁ (by simp [Fin.lt_def])
    have heq1 : (fun j => τ j (Function.update x k₁ ⟨t.1 + 1, ht⟩ j)) =
        Function.update (fun j => τ j (x j)) k₁ (τ k₁ ⟨t.1 + 1, ht⟩) := by
      ext j; by_cases hj : j = k₁ <;> simp [hj]
    have heq0 : (fun j => τ j (Function.update x k₁ t j)) =
        Function.update (fun j => τ j (x j)) k₁ (τ k₁ t) := by
      ext j; by_cases hj : j = k₁ <;> simp [hj]
    rw [heq1, heq0]
    have htel := h.telescope_le (fun j => τ j (x j)) hlt (τ k₁ ⟨t.1 + 1, ht⟩).2
    have hstep_pos : ∀ (a : ℕ) (ha : a + 1 < M),
        0 < sgn * (g (Function.update (fun j => τ j (x j)) k₁ ⟨a + 1, ha⟩) -
          g (Function.update (fun j => τ j (x j)) k₁ ⟨a, by omega⟩)) := fun a ha =>
      h.hstep_pos _ ⟨a, by omega⟩ ha
    cases hG : isGrow <;> rw [hG] at htel <;> simp only [Bool.false_eq_true, ↓reduceIte] at htel
    · exact lt_of_lt_of_le (hstep_pos (τ k₁ t).1 (by omega)) htel.1
    · have hb1 : (τ k₁ ⟨t.1 + 1, ht⟩).1 - 1 + 1 = (τ k₁ ⟨t.1 + 1, ht⟩).1 := by omega
      have hp := hstep_pos ((τ k₁ ⟨t.1 + 1, ht⟩).1 - 1) (by omega)
      simp only [hb1] at hp
      exact lt_of_lt_of_le hp htel.1
  · intro x x' t ht1 ht2
    set a := (τ k₁ t).1
    set b := (τ k₁ ⟨t.1 + 1, ht1⟩).1
    set c := (τ k₁ ⟨t.1 + 2, ht2⟩).1
    have hab : a < b := hτ k₁ (by simp [Fin.lt_def])
    have hbc : b < c := hτ k₁ (by simp [Fin.lt_def])
    have heq_a : (fun j => τ j (Function.update x k₁ t j)) =
        Function.update (fun j => τ j (x j)) k₁ ⟨a, (τ k₁ t).2⟩ := by
      ext j; by_cases hj : j = k₁ <;> simp [hj, a]
    have heq_b : (fun j => τ j (Function.update x k₁ ⟨t.1 + 1, ht1⟩ j)) =
        Function.update (fun j => τ j (x j)) k₁ ⟨b, (τ k₁ ⟨t.1 + 1, ht1⟩).2⟩ := by
      ext j; by_cases hj : j = k₁ <;> simp [hj, b]
    have heq_b' : (fun j => τ j (Function.update x' k₁ ⟨t.1 + 1, ht1⟩ j)) =
        Function.update (fun j => τ j (x' j)) k₁ ⟨b, (τ k₁ ⟨t.1 + 1, ht1⟩).2⟩ := by
      ext j; by_cases hj : j = k₁ <;> simp [hj, b]
    have heq_c' : (fun j => τ j (Function.update x' k₁ ⟨t.1 + 2, ht2⟩ j)) =
        Function.update (fun j => τ j (x' j)) k₁ ⟨c, (τ k₁ ⟨t.1 + 2, ht2⟩).2⟩ := by
      ext j; by_cases hj : j = k₁ <;> simp [hj, c]
    dsimp only
    rw [heq_a, heq_b, heq_b', heq_c']
    have htel_lo := h.telescope_le (fun j => τ j (x j)) hab (τ k₁ ⟨t.1 + 1, ht1⟩).2
    have htel_hi := h.telescope_le (fun j => τ j (x' j)) hbc (τ k₁ ⟨t.1 + 2, ht2⟩).2
    have hCm1_pos : (0 : ℝ) < C₁ - 1 := by linarith
    have ha_lt : a < M := (τ k₁ t).2
    have hb_lt : b < M := (τ k₁ ⟨t.1 + 1, ht1⟩).2
    have hc_lt : c < M := (τ k₁ ⟨t.1 + 2, ht2⟩).2
    cases hG : isGrow <;> rw [hG] at htel_lo htel_hi <;> simp only [Bool.false_eq_true, ↓reduceIte] at htel_lo htel_hi ⊢
    · -- Shrinking: `s_hi ≤ (C₁/(C₁-1)) s_bot(b) ≤ (C₁/(C₁-1)) * C₁⁻¹ s_bot(a) = (C₁-1)⁻¹ s_bot(a) ≤ (C₁-1)⁻¹ s_lo`!
      have hpow := h.step_pow_lt (fun j => τ j (x j)) (fun j => τ j (x' j)) hab (by omega) (by omega)
      rw [hG] at hpow; simp only [Bool.false_eq_true, ↓reduceIte] at hpow
      have hpow1 : ofReal T C₁ * (sgn * (g (Function.update (fun j => τ j (x' j)) k₁ ⟨b + 1, by omega⟩) -
            g (Function.update (fun j => τ j (x' j)) k₁ ⟨b, by omega⟩))) ≤
          sgn * (g (Function.update (fun j => τ j (x j)) k₁ ⟨a + 1, by omega⟩) -
            g (Function.update (fun j => τ j (x j)) k₁ ⟨a, by omega⟩)) := by
        have hC_ge1 : (1 : T.carrier) ≤ ofReal T C₁ := by rw [← map_one (ofReal T)]; exact (ofReal_le_iff T).mpr (by linarith)
        have hp_ge : ofReal T C₁ ≤ ofReal T C₁ ^ (b - a) := by
          have hbma : 1 ≤ b - a := by omega
          calc ofReal T C₁ = ofReal T C₁ ^ 1 := (pow_one _).symm
            _ ≤ ofReal T C₁ ^ (b - a) := pow_le_pow_right₀ hC_ge1 hbma
        have hs_pos := h.hstep_pos (fun j => τ j (x' j)) ⟨b, hb_lt⟩ (by show b + 1 < M; omega)
        exact le_trans (mul_le_mul_of_nonneg_right hp_ge hs_pos.le) hpow
      have hCm1T_pos : (0 : T.carrier) < ofReal T (C₁ - 1) := by
        rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hCm1_pos
      have hmul := mul_le_mul_of_nonneg_left htel_hi.2 hCm1T_pos.le
      have hcancel : ofReal T (C₁ - 1) * ofReal T (C₁ / (C₁ - 1)) = ofReal T C₁ := by
        rw [← map_mul]; congr 1; field_simp [hCm1_pos.ne']
      rw [← mul_assoc (ofReal T (C₁ - 1)) (ofReal T (C₁ / (C₁ - 1))), hcancel] at hmul
      exact le_trans hmul (le_trans hpow1 htel_lo.1)
    · -- Growing: `s_lo ≤ (C₁/(C₁-1)) s_top(b) ≤ (C₁-1)⁻¹ s_top(c) ≤ (C₁-1)⁻¹ s_hi`!
      have hpow := h.step_pow_lt (fun j => τ j (x j)) (fun j => τ j (x' j)) (show b - 1 < c - 1 by omega)
        (by omega) (by omega)
      rw [hG] at hpow; simp only [↓reduceIte] at hpow
      have hpow1 : ofReal T C₁ * (sgn * (g (Function.update (fun j => τ j (x j)) k₁ ⟨b, by omega⟩) -
            g (Function.update (fun j => τ j (x j)) k₁ ⟨b - 1, by omega⟩))) ≤
          sgn * (g (Function.update (fun j => τ j (x' j)) k₁ ⟨c, by omega⟩) -
            g (Function.update (fun j => τ j (x' j)) k₁ ⟨c - 1, by omega⟩)) := by
        have hC_ge1 : (1 : T.carrier) ≤ ofReal T C₁ := by rw [← map_one (ofReal T)]; exact (ofReal_le_iff T).mpr (by linarith)
        have hp_ge : ofReal T C₁ ≤ ofReal T C₁ ^ (c - 1 - (b - 1)) := by
          have hbma : 1 ≤ c - 1 - (b - 1) := by omega
          calc ofReal T C₁ = ofReal T C₁ ^ 1 := (pow_one _).symm
            _ ≤ ofReal T C₁ ^ (c - 1 - (b - 1)) := pow_le_pow_right₀ hC_ge1 hbma
        have hs_pos := h.hstep_pos (fun j => τ j (x j)) ⟨b - 1, by omega⟩ (by show b - 1 + 1 < M; omega)
        have heq_b1 : b - 1 + 1 = b := by omega
        have heq_c1 : c - 1 + 1 = c := by omega
        simp only [heq_b1, heq_c1] at hpow hs_pos
        exact le_trans (mul_le_mul_of_nonneg_right hp_ge hs_pos.le) hpow
      have hCm1T_pos : (0 : T.carrier) < ofReal T (C₁ - 1) := by
        rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hCm1_pos
      have hmul := mul_le_mul_of_nonneg_left htel_lo.2 hCm1T_pos.le
      have hcancel : ofReal T (C₁ - 1) * ofReal T (C₁ / (C₁ - 1)) = ofReal T C₁ := by
        rw [← map_mul]; congr 1; field_simp [hCm1_pos.ne']
      rw [← mul_assoc (ofReal T (C₁ - 1)) (ofReal T (C₁ / (C₁ - 1))), hcancel] at hmul
      exact le_trans hmul (le_trans hpow1 htel_hi.1)

/-- Slice-width bound from strict top lex order: any two points `x, y` on the same `k₁`-slice `s`
satisfy `sgn * (g x - g y) < step(y, s)` (when `s + 1 < M`) and `< step(x, s - 1)` (when `0 < s`). -/
lemma IsLexFactor.slice_diff_lt_step {T : UltraTree} {M : ℕ} {g : (Fin 3 → Fin M) → T.carrier}
    {k₁ : Fin 3} {sgn : T.carrier} {C₁ : ℝ} {isGrow : Bool}
    (h : IsLexFactor T M g k₁ sgn C₁ isGrow)
    {x y : Fin 3 → Fin M} (hslice : x k₁ = y k₁) :
    (∀ hlt : (y k₁).1 + 1 < M,
      sgn * (g x - g y) < sgn * (g (Function.update y k₁ ⟨(y k₁).1 + 1, hlt⟩) - g y)) ∧
    (∀ hgt : 0 < (x k₁).1,
      sgn * (g x - g y) < sgn * (g x - g (Function.update x k₁ ⟨(x k₁).1 - 1, by omega⟩))) := by
  constructor
  · intro hlt
    have h1 := h.hlex_top x (Function.update y k₁ ⟨(y k₁).1 + 1, hlt⟩) (by simp [hslice, Fin.lt_def])
    linarith only [h1, show sgn * (g x - g y) = sgn * g x - sgn * g y by ring,
      show sgn * (g (Function.update y k₁ ⟨(y k₁).1 + 1, hlt⟩) - g y) =
        sgn * g (Function.update y k₁ ⟨(y k₁).1 + 1, hlt⟩) - sgn * g y by ring]
  · intro hgt
    have h1 := h.hlex_top (Function.update x k₁ ⟨(x k₁).1 - 1, by omega⟩) y (by
      simp [← hslice, Fin.lt_def]; omega)
    linarith only [h1, show sgn * (g x - g y) = sgn * g x - sgn * g y by ring,
      show sgn * (g x - g (Function.update x k₁ ⟨(x k₁).1 - 1, by omega⟩)) =
        sgn * g x - sgn * g (Function.update x k₁ ⟨(x k₁).1 - 1, by omega⟩) by ring]

/-- Helper: from `lem_2_6_lex_ramsey_ultra` (`hconst`, `hlex`), construct the orthant-monotonicity
sign vector `σ_bool : Fin 3 → Bool` required by `IsLexFactor.hlex_orthant`. -/
private lemma lex_orthant_of_lex_ramsey {T : UltraTree} {M : ℕ}
    {g : (Fin 3 → Fin M) → T.carrier} {active : List (Fin 3)} {σ : Fin 3 → T.carrier}
    {k₁ : Fin 3} {rest : List (Fin 3)} (hact : active = k₁ :: rest)
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1)
    (hconst : ∀ x y : Fin 3 → Fin M, (∀ k ∈ active, x k = y k) → g x = g y)
    (hlex : ∀ x y : Fin 3 → Fin M, ∀ p : Fin 3, p ∈ active →
      (∀ q ∈ active.takeWhile (· ≠ p), x q = y q) →
      ((σ p = 1 ∧ x p < y p) ∨ (σ p = -1 ∧ y p < x p)) → g x < g y) :
    ∃ σb : Fin 3 → Bool,
      σb k₁ = (σ k₁ == 1) ∧
      ∀ (x y : Fin 3 → Fin M),
        (∀ j, if σb j then x j ≤ y j else y j ≤ x j) → g x ≤ g y := by
  classical
  let σb : Fin 3 → Bool := fun j => decide (σ j = 1)
  have hσk : σb k₁ = (σ k₁ == 1) := by
    dsimp only [σb]
    rcases hσ k₁ with h1 | hm1
    · simp [h1]
    · have hne : (-1 : T.carrier) ≠ 1 := by intro h; linarith
      simp [hm1, hne]
  refine ⟨σb, hσk, fun x y hxy => ?_⟩
  by_cases heq : ∀ k ∈ active, x k = y k
  · exact le_of_eq (hconst x y heq)
  · -- Find the first `p ∈ active` where `x p ≠ y p`
    have hfirst : ∀ l : List (Fin 3), (∃ k ∈ l, x k ≠ y k) →
        ∃ p ∈ l, x p ≠ y p ∧ ∀ q ∈ l.takeWhile (· ≠ p), x q = y q := by
      intro l
      induction l with
      | nil => rintro ⟨_, hm, _⟩; simp at hm
      | cons a tl ih =>
        intro hex
        by_cases ha : x a = y a
        · have htl : ∃ k ∈ tl, x k ≠ y k := by
            rcases hex with ⟨k, hm, hne⟩
            rcases List.mem_cons.mp hm with rfl | hmem
            · exact absurd ha hne
            · exact ⟨k, hmem, hne⟩
          obtain ⟨p, hp_mem, hp_ne, htw⟩ := ih htl
          refine ⟨p, List.mem_cons_of_mem a hp_mem, hp_ne, ?_⟩
          intro q hq
          have hpa : a ≠ p := fun h => by subst h; exact hp_ne ha
          rw [List.takeWhile_cons_of_pos (by simp [hpa])] at hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact ha
          · exact htw q hq'
        · refine ⟨a, List.mem_cons_self, ha, ?_⟩
          intro q hq
          rw [List.takeWhile_cons_of_neg (by simp)] at hq
          simp at hq
    have hex : ∃ k ∈ active, x k ≠ y k := by push Not at heq; exact heq
    obtain ⟨p, hp_mem, hp_ne, htw⟩ := hfirst active hex
    apply le_of_lt
    apply hlex x y p hp_mem htw
    have hjp := hxy p
    dsimp only [σb] at hjp
    rcases hσ p with h1 | hm1
    · simp only [h1, decide_true, ↓reduceIte] at hjp
      exact Or.inl ⟨h1, lt_of_le_of_ne hjp hp_ne⟩
    · have hne : (-1 : T.carrier) ≠ 1 := by intro h; linarith
      simp only [hm1, hne, decide_false, Bool.false_eq_true, ↓reduceIte] at hjp
      exact Or.inr ⟨hm1, lt_of_le_of_ne hjp hp_ne.symm⟩

/-- Hereditary Comparable-Elimination Theorem: given `M ≥ 2` and `C' ≥ 10`, there exists `N` such
that any `f : (Fin 3 → Fin N) → T.carrier` that is non-constant on every `[M]^3` subgrid yields
a product subgrid `ι : Fin 3 → Fin M → Fin N` satisfying `IsLexFactor T M (f ∘ ι) k₁ sgn C' isGrow`
(and if `Monotone f`, `sgn = 1`). -/
theorem lex_ramsey_hereditary (M : ℕ) (C' : ℝ) (hM : 2 ≤ M) (hC' : 10 ≤ C') :
    ∃ N : ℕ, M ≤ N ∧ ∀ (T : UltraTree) (f : (Fin 3 → Fin N) → T.carrier),
      (∀ (ι : Fin 3 → Fin M → Fin N), (∀ j, StrictMono (ι j)) →
        ∃ x y : Fin 3 → Fin M, f (fun j => ι j (x j)) ≠ f (fun j => ι j (y j))) →
      ∃ (ι : Fin 3 → Fin M → Fin N) (k₁ : Fin 3) (sgn : T.carrier) (isGrow : Bool),
        (∀ j, StrictMono (ι j)) ∧
        (Monotone f → sgn = 1) ∧
        IsLexFactor T M (fun x => f (fun j => ι j (x j))) k₁ sgn C' isGrow := by
  -- Thinning base `B := ⌈10 * C'⌉₊` (so `B ≥ 10 * C' ≥ 100`), side `M_big := B ^ M + 2`
  set B : ℕ := Nat.ceil (10 * C')
  have hB_ge : 10 * C' ≤ (B : ℝ) := Nat.le_ceil (10 * C')
  have hB_ge100 : 100 ≤ B := by
    have : (100 : ℝ) ≤ (B : ℝ) := by linarith
    exact_mod_cast this
  set M_big : ℕ := B ^ M + 2
  have hM_le_big : M ≤ M_big := by
    have h1 : M < 2 ^ M := Nat.lt_two_pow_self
    have h2 : 2 ^ M ≤ B ^ M := Nat.pow_le_pow_left (by omega) M
    omega
  obtain ⟨N, hN⟩ := lem_2_6_lex_ramsey_ultra 3 M_big C' (by norm_num) (by omega) (by linarith)
  have hM_le_N : M ≤ N := by
    -- Instantiate `hN` on `.real` with constant function to get `StrictMono (Fin M_big → Fin N)` ⇒ `M_big ≤ N`!
    obtain ⟨ι, _, _, hι, _⟩ := hN .real (fun _ => (0 : ℝ))
    have hcard : M_big ≤ N := by
      have hinj := (hι 0).injective
      simpa using Fintype.card_le_of_injective (ι 0) hinj
    omega
  refine ⟨N, hM_le_N, ?_⟩
  intro T f hnonconst
  obtain ⟨ι, active, σ, hι, _hnodup, hσ, hmon, hconst, hlex, hsteps⟩ := hN T f
  -- `active` cannot be empty (otherwise `f ∘ ι` is constant on `[M]^3 ⊆ [M_big]^3`!)
  cases hact : active with
  | nil =>
    exfalso
    let emb : Fin 3 → Fin M → Fin N := fun j t => ι j ⟨t.1, lt_of_lt_of_le t.2 hM_le_big⟩
    obtain ⟨x, y, hne⟩ := hnonconst emb (fun j _ _ h => hι j h)
    have heq := hconst (fun j => ⟨(x j).1, lt_of_lt_of_le (x j).2 hM_le_big⟩)
      (fun j => ⟨(y j).1, lt_of_lt_of_le (y j).2 hM_le_big⟩) (by simp [hact])
    exact hne heq
  | cons k₁ rest =>
    obtain ⟨hstep_pos, hcomp | hshrink | hgrow⟩ := hsteps k₁ rest hact
    · -- Comparable `[Δ, 6 Δ]`: thin axis `k₁` to `t_j := B ^ j` (`0 ≤ j < M`) so gap `B^(j+1) - B^j = (B-1) B^j` grows by factor `B`!
      -- Ratio: `step_thin(t+1) / step_thin(t) ≥ (B-1) B^(t+1) Δ / (6 (B-1) B^t Δ) = B / 6 ≥ (10/6) C' > C'`!
      have hthin_lt : ∀ j : Fin M, B ^ j.1 < M_big := fun j => by
        have h1 : B ^ j.1 ≤ B ^ M := Nat.pow_le_pow_right (by omega) j.2.le
        dsimp only [M_big]; omega
      let emb : Fin 3 → Fin M → Fin N := fun k t =>
        if k = k₁ then ι k ⟨B ^ t.1, hthin_lt t⟩
        else ι k ⟨t.1, lt_of_lt_of_le t.2 hM_le_big⟩
      have hemb_mono : ∀ k, StrictMono (emb k) := fun k a b hab => by
        dsimp only [emb]; split_ifs
        · exact hι k (by simpa [Fin.lt_def] using Nat.pow_lt_pow_right (by omega) hab)
        · exact hι k hab
      obtain ⟨Δ, hΔ_pos, hΔ_b⟩ := hcomp
      refine ⟨emb, k₁, σ k₁, true, hemb_mono, fun hmf => hmon hmf k₁ (by simp [hact]), ?_⟩
      -- Helper: signed telescoping sum along `k₁` on `g := f ∘ ι` gives `L Δ ≤ σ k₁ * (g(b) - g(a)) ≤ 6 L Δ`
      have hg_tel : ∀ (x : Fin 3 → Fin M_big) (a b : ℕ) (hab : a ≤ b) (hb : b < M_big),
          ((b - a : ℕ) : T.carrier) * Δ ≤
            σ k₁ * (f (fun j => ι j (Function.update x k₁ ⟨b, hb⟩ j)) -
                    f (fun j => ι j (Function.update x k₁ ⟨a, by omega⟩ j))) ∧
          σ k₁ * (f (fun j => ι j (Function.update x k₁ ⟨b, hb⟩ j)) -
                  f (fun j => ι j (Function.update x k₁ ⟨a, by omega⟩ j))) ≤
            6 * ((b - a : ℕ) : T.carrier) * Δ := by
        intro x a b hab hb
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        rw [Nat.add_sub_cancel_left]
        revert hb
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hb
          obtain ⟨hlo, hhi⟩ := ih (by omega) (by omega)
          have h1 := hΔ_b x ⟨a + d, by omega⟩ hb
          have htel : σ k₁ * (f (fun j => ι j (Function.update x k₁ ⟨a + (d + 1), hb⟩ j)) -
                f (fun j => ι j (Function.update x k₁ ⟨a, by omega⟩ j))) =
              σ k₁ * (f (fun j => ι j (Function.update x k₁ ⟨a + d, by omega⟩ j)) -
                f (fun j => ι j (Function.update x k₁ ⟨a, by omega⟩ j))) +
              σ k₁ * (f (fun j => ι j (Function.update x k₁ ⟨a + d + 1, hb⟩ j)) -
                f (fun j => ι j (Function.update x k₁ ⟨a + d, by omega⟩ j))) := by ring
          rw [htel, Nat.cast_succ]
          constructor <;> linarith only [hlo, hhi, h1.1, h1.2]
      refine ⟨hσ k₁, by linarith, ?_, ?_, ?_, ?_⟩
      · intro x y hlt
        let x' : Fin 3 → Fin M_big := fun j => if j = k₁ then ⟨B ^ (x k₁).1, hthin_lt (x k₁)⟩ else ⟨(x j).1, lt_of_lt_of_le (x j).2 hM_le_big⟩
        let y' : Fin 3 → Fin M_big := fun j => if j = k₁ then ⟨B ^ (y k₁).1, hthin_lt (y k₁)⟩ else ⟨(y j).1, lt_of_lt_of_le (y j).2 hM_le_big⟩
        have hx' : (fun j => emb j (x j)) = (fun j => ι j (x' j)) := by
          ext j; by_cases hj : j = k₁
          · subst hj; simp [emb, x']
          · simp [emb, x', hj]
        have hy' : (fun j => emb j (y j)) = (fun j => ι j (y' j)) := by
          ext j; by_cases hj : j = k₁
          · subst hj; simp [emb, y']
          · simp [emb, y', hj]
        rw [hx', hy']
        have hlt' : x' k₁ < y' k₁ := by
          dsimp only [x', y']; simp only [↓reduceIte, Fin.lt_def]
          exact Nat.pow_lt_pow_right (by omega) hlt
        rcases hσ k₁ with h1 | hm1
        · rw [h1, one_mul, one_mul]
          exact hlex x' y' k₁ (by simp [hact]) (by simp [hact]) (Or.inl ⟨h1, hlt'⟩)
        · rw [hm1]
          have hgt := hlex y' x' k₁ (by simp [hact]) (by simp [hact]) (Or.inr ⟨hm1, hlt'⟩)
          linarith only [hgt]
      · obtain ⟨σb, hσk, hσm⟩ := lex_orthant_of_lex_ramsey hact hσ hconst hlex
        refine ⟨σb, hσk, fun x y hxy => ?_⟩
        let x' : Fin 3 → Fin M_big := fun j => if j = k₁ then ⟨B ^ (x k₁).1, hthin_lt (x k₁)⟩ else ⟨(x j).1, lt_of_lt_of_le (x j).2 hM_le_big⟩
        let y' : Fin 3 → Fin M_big := fun j => if j = k₁ then ⟨B ^ (y k₁).1, hthin_lt (y k₁)⟩ else ⟨(y j).1, lt_of_lt_of_le (y j).2 hM_le_big⟩
        have hx' : (fun j => emb j (x j)) = (fun j => ι j (x' j)) := by
          ext j; by_cases hj : j = k₁
          · subst hj; simp [emb, x']
          · simp [emb, x', hj]
        have hy' : (fun j => emb j (y j)) = (fun j => ι j (y' j)) := by
          ext j; by_cases hj : j = k₁
          · subst hj; simp [emb, y']
          · simp [emb, y', hj]
        rw [hx', hy']
        apply hσm x' y'
        intro j; have hj := hxy j; dsimp only [x', y']
        by_cases hjk : j = k₁
        · subst hjk; simp only [↓reduceIte]
          split_ifs at hj ⊢ <;> exact Nat.pow_le_pow_right (by omega) hj
        · simp only [hjk, ↓reduceIte]; split_ifs at hj ⊢ <;> exact hj
      · intro x t ht
        let x' : Fin 3 → Fin M_big := fun j => if j = k₁ then ⟨B ^ t.1, hthin_lt t⟩ else ⟨(x j).1, lt_of_lt_of_le (x j).2 hM_le_big⟩
        have h1 : (fun j => emb j (Function.update x k₁ ⟨t.1 + 1, ht⟩ j)) =
            (fun j => ι j (Function.update x' k₁ ⟨B ^ (t.1 + 1), hthin_lt ⟨t.1 + 1, ht⟩⟩ j)) := by
          ext j; by_cases hj : j = k₁ <;> simp [emb, x', hj]
        have h0 : (fun j => emb j (Function.update x k₁ t j)) =
            (fun j => ι j (Function.update x' k₁ ⟨B ^ t.1, hthin_lt t⟩ j)) := by
          ext j; by_cases hj : j = k₁ <;> simp [emb, x', hj]
        rw [h1, h0]
        have hlt : B ^ t.1 < B ^ (t.1 + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
        have hlo := (hg_tel x' (B ^ t.1) (B ^ (t.1 + 1)) hlt.le (hthin_lt ⟨t.1 + 1, ht⟩)).1
        have hpos_d : (0 : T.carrier) < ((B ^ (t.1 + 1) - B ^ t.1 : ℕ) : T.carrier) := by
          exact_mod_cast (show 0 < B ^ (t.1 + 1) - B ^ t.1 by omega)
        exact lt_of_lt_of_le (mul_pos hpos_d hΔ_pos) hlo
      · intro x x' t ht1 ht2
        simp only [↓reduceIte]
        let x0 : Fin 3 → Fin M_big := fun j => if j = k₁ then ⟨B ^ t.1, hthin_lt t⟩ else ⟨(x j).1, lt_of_lt_of_le (x j).2 hM_le_big⟩
        let x1 : Fin 3 → Fin M_big := fun j => if j = k₁ then ⟨B ^ (t.1 + 1), hthin_lt ⟨t.1 + 1, ht1⟩⟩ else ⟨(x' j).1, lt_of_lt_of_le (x' j).2 hM_le_big⟩
        have ha1 : (fun j => emb j (Function.update x k₁ ⟨t.1 + 1, ht1⟩ j)) =
            (fun j => ι j (Function.update x0 k₁ ⟨B ^ (t.1 + 1), hthin_lt ⟨t.1 + 1, ht1⟩⟩ j)) := by
          ext j; by_cases hj : j = k₁ <;> simp [emb, x0, hj]
        have ha0 : (fun j => emb j (Function.update x k₁ t j)) =
            (fun j => ι j (Function.update x0 k₁ ⟨B ^ t.1, hthin_lt t⟩ j)) := by
          ext j; by_cases hj : j = k₁ <;> simp [emb, x0, hj]
        have hb1 : (fun j => emb j (Function.update x' k₁ ⟨t.1 + 2, ht2⟩ j)) =
            (fun j => ι j (Function.update x1 k₁ ⟨B ^ (t.1 + 2), hthin_lt ⟨t.1 + 2, ht2⟩⟩ j)) := by
          ext j; by_cases hj : j = k₁ <;> simp [emb, x1, hj]
        have hb0 : (fun j => emb j (Function.update x' k₁ ⟨t.1 + 1, ht1⟩ j)) =
            (fun j => ι j (Function.update x1 k₁ ⟨B ^ (t.1 + 1), hthin_lt ⟨t.1 + 1, ht1⟩⟩ j)) := by
          ext j; by_cases hj : j = k₁ <;> simp [emb, x1, hj]
        rw [ha1, ha0, hb1, hb0]
        have hhi := (hg_tel x0 (B ^ t.1) (B ^ (t.1 + 1)) (Nat.pow_le_pow_right (by omega) (by omega)) (hthin_lt ⟨t.1 + 1, ht1⟩)).2
        have hlo := (hg_tel x1 (B ^ (t.1 + 1)) (B ^ (t.1 + 2)) (Nat.pow_le_pow_right (by omega) (by omega)) (hthin_lt ⟨t.1 + 2, ht2⟩)).1
        have hgap_eq : B ^ (t.1 + 2) - B ^ (t.1 + 1) = B * (B ^ (t.1 + 1) - B ^ t.1) := by
          have h1 : B ^ (t.1 + 2) = B * B ^ (t.1 + 1) := by rw [pow_succ']
          have h2 : B ^ (t.1 + 1) = B * B ^ t.1 := by rw [pow_succ']
          rw [h1, h2, ← Nat.mul_sub_left_distrib]
        have hC_le_B : 6 * ofReal T C' ≤ (B : T.carrier) := by
          have hR : 6 * C' ≤ (B : ℝ) := by linarith
          have hT := (ofReal_le_iff T).mpr hR
          simpa [map_mul, map_ofNat, ofReal_natCast] using hT
        have hC_nn : 0 ≤ ofReal T C' := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by linarith)
        have hmul := mul_le_mul_of_nonneg_left hhi hC_nn
        have hstep : ofReal T C' * (6 * ((B ^ (t.1 + 1) - B ^ t.1 : ℕ) : T.carrier) * Δ) ≤
            ((B ^ (t.1 + 2) - B ^ (t.1 + 1) : ℕ) : T.carrier) * Δ := by
          rw [hgap_eq, Nat.cast_mul]
          have hnn : 0 ≤ ((B ^ (t.1 + 1) - B ^ t.1 : ℕ) : T.carrier) * Δ := by positivity
          have : (6 * ofReal T C') * (((B ^ (t.1 + 1) - B ^ t.1 : ℕ) : T.carrier) * Δ) ≤
              (B : T.carrier) * (((B ^ (t.1 + 1) - B ^ t.1 : ℕ) : T.carrier) * Δ) :=
            mul_le_mul_of_nonneg_right hC_le_B hnn
          linarith only [this]
        exact le_trans hmul (le_trans hstep hlo)
    · -- Already factor-`C'` shrinking: restrict directly to `[M]^3 ⊆ [M_big]^3`!
      let emb : Fin 3 → Fin M → Fin N := fun k t => ι k ⟨t.1, lt_of_lt_of_le t.2 hM_le_big⟩
      refine ⟨emb, k₁, σ k₁, false, fun k _ _ h => hι k h, fun hmf => hmon hmf k₁ (by simp [hact]), ?_⟩
      refine ⟨hσ k₁, by linarith, ?_, ?_, ?_, ?_⟩
      · intro x y hlt
        let x' : Fin 3 → Fin M_big := fun j => ⟨(x j).1, lt_of_lt_of_le (x j).2 hM_le_big⟩
        let y' : Fin 3 → Fin M_big := fun j => ⟨(y j).1, lt_of_lt_of_le (y j).2 hM_le_big⟩
        rcases hσ k₁ with h1 | hm1
        · rw [h1, one_mul, one_mul]
          exact hlex x' y' k₁ (by simp [hact]) (by simp [hact]) (Or.inl ⟨h1, hlt⟩)
        · rw [hm1]
          have hgt := hlex y' x' k₁ (by simp [hact]) (by simp [hact]) (Or.inr ⟨hm1, hlt⟩)
          linarith only [hgt]
      · obtain ⟨σb, hσk, hσm⟩ := lex_orthant_of_lex_ramsey hact hσ hconst hlex
        refine ⟨σb, hσk, fun x y hxy => hσm _ _ fun j => ?_⟩
        have hj := hxy j; split_ifs at hj ⊢ <;> exact hj
      · intro x t ht
        have h1 : (fun j => emb j (Function.update x k₁ ⟨t.1 + 1, ht⟩ j)) =
            (fun j => ι j (Function.update (fun i => (⟨(x i).1, lt_of_lt_of_le (x i).2 hM_le_big⟩ : Fin M_big)) k₁ ⟨t.1 + 1, lt_of_lt_of_le ht hM_le_big⟩ j)) := by
          ext j; by_cases hj : j = k₁ <;> simp [emb, hj]
        have h0 : (fun j => emb j (Function.update x k₁ t j)) =
            (fun j => ι j (Function.update (fun i => (⟨(x i).1, lt_of_lt_of_le (x i).2 hM_le_big⟩ : Fin M_big)) k₁ ⟨t.1, lt_of_lt_of_le t.2 hM_le_big⟩ j)) := by
          ext j; by_cases hj : j = k₁ <;> simp [emb, hj]
        rw [h1, h0]
        exact hstep_pos (fun j => ⟨(x j).1, lt_of_lt_of_le (x j).2 hM_le_big⟩)
          ⟨t.1, lt_of_lt_of_le t.2 hM_le_big⟩ (lt_of_lt_of_le ht hM_le_big)
      · intro x x' t ht1 ht2
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hupd : ∀ (u : Fin 3 → Fin M) (s : Fin M),
            (fun j => emb j (Function.update u k₁ s j)) =
            (fun j => ι j (Function.update (fun i => (⟨(u i).1, lt_of_lt_of_le (u i).2 hM_le_big⟩ : Fin M_big)) k₁ ⟨s.1, lt_of_lt_of_le s.2 hM_le_big⟩ j)) :=
          fun u s => by ext j; by_cases hj : j = k₁ <;> simp [emb, hj]
        rw [hupd x ⟨t.1 + 1, ht1⟩, hupd x t, hupd x' ⟨t.1 + 2, ht2⟩, hupd x' ⟨t.1 + 1, ht1⟩]
        exact hshrink (fun j => ⟨(x j).1, lt_of_lt_of_le (x j).2 hM_le_big⟩)
          (fun j => ⟨(x' j).1, lt_of_lt_of_le (x' j).2 hM_le_big⟩)
          ⟨t.1, lt_of_lt_of_le t.2 hM_le_big⟩ (lt_of_lt_of_le ht1 hM_le_big) (lt_of_lt_of_le ht2 hM_le_big)
    · -- Already factor-`C'` growing: restrict directly to `[M]^3 ⊆ [M_big]^3`!
      let emb : Fin 3 → Fin M → Fin N := fun k t => ι k ⟨t.1, lt_of_lt_of_le t.2 hM_le_big⟩
      refine ⟨emb, k₁, σ k₁, true, fun k _ _ h => hι k h, fun hmf => hmon hmf k₁ (by simp [hact]), ?_⟩
      refine ⟨hσ k₁, by linarith, ?_, ?_, ?_, ?_⟩
      · intro x y hlt
        let x' : Fin 3 → Fin M_big := fun j => ⟨(x j).1, lt_of_lt_of_le (x j).2 hM_le_big⟩
        let y' : Fin 3 → Fin M_big := fun j => ⟨(y j).1, lt_of_lt_of_le (y j).2 hM_le_big⟩
        rcases hσ k₁ with h1 | hm1
        · rw [h1, one_mul, one_mul]
          exact hlex x' y' k₁ (by simp [hact]) (by simp [hact]) (Or.inl ⟨h1, hlt⟩)
        · rw [hm1]
          have hgt := hlex y' x' k₁ (by simp [hact]) (by simp [hact]) (Or.inr ⟨hm1, hlt⟩)
          linarith only [hgt]
      · obtain ⟨σb, hσk, hσm⟩ := lex_orthant_of_lex_ramsey hact hσ hconst hlex
        refine ⟨σb, hσk, fun x y hxy => hσm _ _ fun j => ?_⟩
        have hj := hxy j; split_ifs at hj ⊢ <;> exact hj
      · intro x t ht
        have h1 : (fun j => emb j (Function.update x k₁ ⟨t.1 + 1, ht⟩ j)) =
            (fun j => ι j (Function.update (fun i => (⟨(x i).1, lt_of_lt_of_le (x i).2 hM_le_big⟩ : Fin M_big)) k₁ ⟨t.1 + 1, lt_of_lt_of_le ht hM_le_big⟩ j)) := by
          ext j; by_cases hj : j = k₁ <;> simp [emb, hj]
        have h0 : (fun j => emb j (Function.update x k₁ t j)) =
            (fun j => ι j (Function.update (fun i => (⟨(x i).1, lt_of_lt_of_le (x i).2 hM_le_big⟩ : Fin M_big)) k₁ ⟨t.1, lt_of_lt_of_le t.2 hM_le_big⟩ j)) := by
          ext j; by_cases hj : j = k₁ <;> simp [emb, hj]
        rw [h1, h0]
        exact hstep_pos (fun j => ⟨(x j).1, lt_of_lt_of_le (x j).2 hM_le_big⟩)
          ⟨t.1, lt_of_lt_of_le t.2 hM_le_big⟩ (lt_of_lt_of_le ht hM_le_big)
      · intro x x' t ht1 ht2
        simp only [↓reduceIte]
        have hupd : ∀ (u : Fin 3 → Fin M) (s : Fin M),
            (fun j => emb j (Function.update u k₁ s j)) =
            (fun j => ι j (Function.update (fun i => (⟨(u i).1, lt_of_lt_of_le (u i).2 hM_le_big⟩ : Fin M_big)) k₁ ⟨s.1, lt_of_lt_of_le s.2 hM_le_big⟩ j)) :=
          fun u s => by ext j; by_cases hj : j = k₁ <;> simp [emb, hj]
        rw [hupd x ⟨t.1 + 1, ht1⟩, hupd x t, hupd x' ⟨t.1 + 2, ht2⟩, hupd x' ⟨t.1 + 1, ht1⟩]
        exact hgrow (fun j => ⟨(x j).1, lt_of_lt_of_le (x j).2 hM_le_big⟩)
          (fun j => ⟨(x' j).1, lt_of_lt_of_le (x' j).2 hM_le_big⟩)
          ⟨t.1, lt_of_lt_of_le t.2 hM_le_big⟩ (lt_of_lt_of_le ht1 hM_le_big) (lt_of_lt_of_le ht2 hM_le_big)

/-- Extremal-corner ratio separation (`(eq:hs15)`): for any `M ≥ 2`, there exists `N` such that
every `f : (Fin 3 → Fin N) → T.carrier` yields a product subgrid `ι : Fin 3 → Fin M → Fin N`,
an axis `k_c : Fin 3`, and a value `cStar : T.carrier` (achieved at some point of `[N]^3`!) such that
EITHER `f ∘ ι ≡ cStar` identically, OR for every `v₁, v₂ : Fin 3 → Fin M` with `(v₁ k_c).1 + 2 ≤ (v₂ k_c).1`
(or symmetrically), `|f(ι v₂) - f(ι v₁)| > 15 * min |f(ι v₁) - cStar| |f(ι v₂) - cStar|`! -/
theorem lex_ramsey_extremal_ratio (M : ℕ) (hM : 2 ≤ M) :
    ∃ N : ℕ, M ≤ N ∧ ∀ (T : UltraTree) (f : (Fin 3 → Fin N) → T.carrier),
      ∃ (ι : Fin 3 → Fin M → Fin N) (k_c : Fin 3) (wStar : Fin 3 → Fin N),
        (∀ j, StrictMono (ι j)) ∧
        let cStar := f wStar
        let g : (Fin 3 → Fin M) → T.carrier := fun x => f (fun j => ι j (x j))
        (∀ x, g x = cStar) ∨
        (∀ v₁ v₂ : Fin 3 → Fin M, (v₁ k_c).1 + 2 ≤ (v₂ k_c).1 →
          15 * min |g v₁ - cStar| |g v₂ - cStar| < |g v₂ - g v₁|) := by
  -- Use `lex_ramsey_hereditary (M + 6) 100` (if constant, done immediately; else factor-100 shrinking/growing!)
  obtain ⟨N, hMN, hN⟩ := lex_ramsey_hereditary (M + 6) 100 (by omega) (by norm_num)
  refine ⟨N, by omega, ?_⟩
  intro T f
  by_cases hconst : ∃ (ι0 : Fin 3 → Fin (M + 6) → Fin N), (∀ j, StrictMono (ι0 j)) ∧
      ∀ x y : Fin 3 → Fin (M + 6), f (fun j => ι0 j (x j)) = f (fun j => ι0 j (y j))
  · rcases hconst with ⟨ι0, hι0, hEq⟩
    let ι : Fin 3 → Fin M → Fin N := fun j t => ι0 j ⟨t.1, by omega⟩
    let wStar : Fin 3 → Fin N := fun j => ι0 j ⟨0, by omega⟩
    refine ⟨ι, 0, wStar, fun j _ _ h => hι0 j h, Or.inl fun x => hEq _ _⟩
  · push Not at hconst
    obtain ⟨ι0, k_c, sgn, isGrow, hι0, _, hlex⟩ := hN T f hconst
    -- Pick extremal slice `0` (if growing) or `M + 5` (if shrinking), and drop 3 slices at each end!
    let ι : Fin 3 → Fin M → Fin N := fun j t => ι0 j ⟨t.1 + 3, by omega⟩
    let wStar : Fin 3 → Fin N := fun j => ι0 j (if isGrow then ⟨0, by omega⟩ else ⟨M + 5, by omega⟩)
    refine ⟨ι, k_c, wStar, fun j a b hab => hι0 j (by simp only [Fin.lt_def] at hab ⊢; omega), Or.inr ?_⟩
    dsimp only
    intro v₁ v₂ hsep
    set g0 : (Fin 3 → Fin (M + 6)) → T.carrier := fun x => f (fun j => ι0 j (x j))
    set u₁ : Fin 3 → Fin (M + 6) := fun j => ⟨(v₁ j).1 + 3, by omega⟩
    set u₂ : Fin 3 → Fin (M + 6) := fun j => ⟨(v₂ j).1 + 3, by omega⟩
    set w0 : Fin 3 → Fin (M + 6) := fun _ => if isGrow then ⟨0, by omega⟩ else ⟨M + 5, by omega⟩
    have hsgn_abs : ∀ a : T.carrier, |sgn * a| = |a| := fun a => by
      rcases hlex.hsgn with h1 | hm1
      · simp [h1]
      · simp [hm1]
    cases hG : isGrow
    · -- Shrinking (`w0 k_c = M + 5 > u₂ k_c ≥ u₁ k_c + 2`):
      -- `sgn * g0 u₁ < sgn * g0 u₂ < sgn * g0 w0`, so `|g0 u₂ - c_*| = sgn*(g0 w0 - g0 u₂)` and `|g0 u₂ - g0 u₁| = sgn*(g0 u₂ - g0 u₁)`!
      have h12 : sgn * g0 u₁ < sgn * g0 u₂ := hlex.hlex_top u₁ u₂ (by dsimp only [u₁, u₂]; simp only [Fin.lt_def]; omega)
      have h2w : sgn * g0 u₂ < sgn * g0 w0 := hlex.hlex_top u₂ w0 (by dsimp only [u₂, w0]; simp only [hG, Bool.false_eq_true, ↓reduceIte, Fin.lt_def]; omega)
      have hmin_le : min |g0 u₁ - g0 w0| |g0 u₂ - g0 w0| ≤ sgn * (g0 w0 - g0 u₂) := by
        refine le_trans (min_le_right _ _) ?_
        rw [← hsgn_abs (g0 u₂ - g0 w0), show sgn * (g0 u₂ - g0 w0) = -(sgn * (g0 w0 - g0 u₂)) by ring,
          abs_neg, abs_of_pos (by linarith only [h2w])]
      have hdiff_eq : |g0 u₂ - g0 u₁| = sgn * (g0 u₂ - g0 u₁) := by
        rw [← hsgn_abs (g0 u₂ - g0 u₁), abs_of_pos (by linarith only [h12])]
      -- Lower bound `sgn * (g0 u₂ - g0 u₁) ≥ step(u₁, u₁ k_c + 1)`? Even better: `> step(u₁_next, u₁ k_c + 1)` via intermediate slice `u₁ k_c + 1 < u₂ k_c`!
      set s1 := (u₁ k_c).1
      set s2 := (u₂ k_c).1
      have hs12 : s1 + 2 ≤ s2 := by dsimp only [s1, s2, u₁, u₂]; omega
      -- `g0 u₁ < g0 (update u₁ k_c (s1 + 1))` and `g0 (update u₁ k_c (s1 + 1)) < g0 (update u₁ k_c (s1 + 2))`... wait:
      -- `sgn * g0 (update u₁ k_c (s1 + 1)) < sgn * g0 u₂`? Not if `s2 = s1 + 1`, here `s2 ≥ s1 + 2`!
      -- So `sgn * g0 u₁ < sgn * g0 (update u₁ k_c (s1 + 1))` and `sgn * g0 (update u₁ k_c (s1 + 1)) < sgn * g0 u₂`!
      -- Even simpler: let `a := update u₁ k_c (s1 + 1)` (on slice `s1 + 1`). Then `sgn * g0 u₁ < sgn * g0 a < sgn * g0 u₂`!
      -- So `sgn * (g0 u₂ - g0 u₁) > sgn * (g0 a - g0 u₁) = step(u₁, s1)`!!
      have hstep_lo : sgn * (g0 (Function.update u₁ k_c ⟨s1 + 1, by omega⟩) - g0 u₁) < sgn * (g0 u₂ - g0 u₁) := by
        have hlt := hlex.hlex_top (Function.update u₁ k_c ⟨s1 + 1, by omega⟩) u₂ (by simp [Fin.lt_def]; omega)
        linarith only [hlt]
      -- Upper bound `sgn * (g0 w0 - g0 u₂)`: since `s2 < M + 5`, `w0` is on slice `M + 5`, let `z2 := update w0 k_c s2` (on slice `s2`)
      -- Wait: `g0 u₂` and `g0 z2` are both on slice `s2`, so `sgn * (g0 z2 - g0 u₂) < step(u₂, s2)` (slice width!),
      -- AND `sgn * (g0 w0 - g0 z2) ≤ (100/99) step(w0, s2)` by `telescope_le`!
      -- Both `step(u₂, s2)` and `step(w0, s2)` are `≤ 100⁻² step(u₁, s1)` by `step_pow_lt` (`s1 + 2 ≤ s2`)!
      have hs2_lt : s2 < M + 5 := by dsimp only [s2, u₂]; omega
      have htel_w := hlex.telescope_le w0 (a := s2) (b := M + 5) hs2_lt (by omega)
      rw [hG] at htel_w; simp only [Bool.false_eq_true, ↓reduceIte] at htel_w
      have hw0_eq : Function.update w0 k_c ⟨M + 5, by omega⟩ = w0 := by
        ext j; by_cases hj : j = k_c <;> simp [w0, hG, hj]
      rw [hw0_eq] at htel_w
      have hsw := (hlex.slice_diff_lt_step (x := Function.update w0 k_c ⟨s2, by omega⟩) (y := u₂) (by simp [s2])).1 (by omega)
      have hpow1 := hlex.step_pow_lt u₁ w0 (t₁ := s1) (t₂ := s2) (by omega) (by omega) (by omega)
      have hpow2 := hlex.step_pow_lt u₁ u₂ (t₁ := s1) (t₂ := s2) (by omega) (by omega) (by omega)
      rw [hG] at hpow1 hpow2; simp only [Bool.false_eq_true, ↓reduceIte] at hpow1 hpow2
      have hC2 : (10000 : T.carrier) ≤ ofReal T 100 ^ (s2 - s1) := by
        have h100 : ofReal T (100 : ℝ) = (100 : T.carrier) := by rw [map_ofNat]
        rw [h100]
        calc (10000 : T.carrier) = 100 ^ 2 := by norm_num
          _ ≤ 100 ^ (s2 - s1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hsw_step_pos := hlex.hstep_pos w0 ⟨s2, by omega⟩ (by show s2 + 1 < M + 6; omega)
      have hu2_step_pos := hlex.hstep_pos u₂ ⟨s2, by omega⟩ (by show s2 + 1 < M + 6; omega)
      have hu1_eq : Function.update u₁ k_c ⟨s1, by omega⟩ = u₁ := by
        ext j; by_cases hj : j = k_c <;> simp [s1, hj]
      have hu2_eq : Function.update u₂ k_c ⟨s2, by omega⟩ = u₂ := by
        ext j; by_cases hj : j = k_c <;> simp [s2, hj]
      rw [hu1_eq] at hpow1 hpow2
      rw [hu2_eq] at hpow2
      have h10000_1 : 10000 * (sgn * (g0 (Function.update w0 k_c ⟨s2 + 1, by omega⟩) -
            g0 (Function.update w0 k_c ⟨s2, by omega⟩))) ≤
          sgn * (g0 (Function.update u₁ k_c ⟨s1 + 1, by omega⟩) - g0 u₁) :=
        le_trans (mul_le_mul_of_nonneg_right hC2 hsw_step_pos.le) hpow1
      have h10000_2 : 10000 * (sgn * (g0 (Function.update u₂ k_c ⟨s2 + 1, by omega⟩) - g0 u₂)) ≤
          sgn * (g0 (Function.update u₁ k_c ⟨s1 + 1, by omega⟩) - g0 u₁) := by
        have hp : 0 ≤ sgn * (g0 (Function.update u₂ k_c ⟨s2 + 1, by omega⟩) - g0 u₂) := by
          simpa [hu2_eq] using hu2_step_pos.le
        exact le_trans (mul_le_mul_of_nonneg_right hC2 hp) hpow2
      have h99 : ofReal T (100 / (100 - 1)) ≤ (2 : T.carrier) := by
        have hR : (100 / (100 - 1) : ℝ) ≤ 2 := by norm_num
        have hT := (ofReal_le_iff T).mpr hR; rwa [map_ofNat] at hT
      have htel_w2 : sgn * (g0 w0 - g0 (Function.update w0 k_c ⟨s2, by omega⟩)) ≤
          2 * (sgn * (g0 (Function.update w0 k_c ⟨s2 + 1, by omega⟩) - g0 (Function.update w0 k_c ⟨s2, by omega⟩))) :=
        le_trans htel_w.2 (mul_le_mul_of_nonneg_right h99 hsw_step_pos.le)
      have hdecomp : sgn * (g0 w0 - g0 u₂) =
          sgn * (g0 w0 - g0 (Function.update w0 k_c ⟨s2, by omega⟩)) +
          sgn * (g0 (Function.update w0 k_c ⟨s2, by omega⟩) - g0 u₂) := by ring
      rw [hdiff_eq]
      have hstep_pos1 : 0 < sgn * (g0 (Function.update u₁ k_c ⟨s1 + 1, by omega⟩) - g0 u₁) := by
        simpa [hu1_eq] using hlex.hstep_pos u₁ ⟨s1, by omega⟩ (by show s1 + 1 < M + 6; omega)
      linarith only [hmin_le, hdecomp, htel_w2, hsw, h10000_1, h10000_2, hstep_lo, hstep_pos1]
    · -- Growing (`w0 k_c = 0 < u₁ k_c ≤ u₂ k_c - 2`): exact mirror of shrinking!
      have h12 : sgn * g0 u₁ < sgn * g0 u₂ := hlex.hlex_top u₁ u₂ (by dsimp only [u₁, u₂]; simp only [Fin.lt_def]; omega)
      have hw1 : sgn * g0 w0 < sgn * g0 u₁ := hlex.hlex_top w0 u₁ (by dsimp only [u₁, w0]; simp only [hG, ↓reduceIte, Fin.lt_def]; omega)
      have hmin_le : min |g0 u₁ - g0 w0| |g0 u₂ - g0 w0| ≤ sgn * (g0 u₁ - g0 w0) := by
        refine le_trans (min_le_left _ _) ?_
        rw [← hsgn_abs (g0 u₁ - g0 w0), abs_of_pos (by linarith only [hw1])]
      have hdiff_eq : |g0 u₂ - g0 u₁| = sgn * (g0 u₂ - g0 u₁) := by
        rw [← hsgn_abs (g0 u₂ - g0 u₁), abs_of_pos (by linarith only [h12])]
      set s1 := (u₁ k_c).1
      set s2 := (u₂ k_c).1
      have hs12 : s1 + 2 ≤ s2 := by dsimp only [s1, s2, u₁, u₂]; omega
      have hs1_gt : 0 < s1 := by dsimp only [s1, u₁]; omega
      -- `sgn * (g0 u₂ - g0 u₁) > sgn * (g0 u₂ - g0 (update u₂ k_c (s2 - 1))) = step(u₂, s2 - 1)`
      have hstep_lo : sgn * (g0 u₂ - g0 (Function.update u₂ k_c ⟨s2 - 1, by omega⟩)) < sgn * (g0 u₂ - g0 u₁) := by
        have hlt := hlex.hlex_top u₁ (Function.update u₂ k_c ⟨s2 - 1, by omega⟩) (by simp [Fin.lt_def]; omega)
        linarith only [hlt]
      have htel_w := hlex.telescope_le w0 (a := 0) (b := s1) hs1_gt (by omega)
      rw [hG] at htel_w; simp only [↓reduceIte] at htel_w
      have hw0_eq : Function.update w0 k_c ⟨0, by omega⟩ = w0 := by
        ext j; by_cases hj : j = k_c <;> simp [w0, hG, hj]
      rw [hw0_eq] at htel_w
      have hsw := (hlex.slice_diff_lt_step (x := u₁) (y := Function.update w0 k_c ⟨s1, by omega⟩) (by simp [s1])).2 hs1_gt
      have hpow1 := hlex.step_pow_lt w0 u₂ (t₁ := s1 - 1) (t₂ := s2 - 1) (by omega) (by omega) (by omega)
      have hpow2 := hlex.step_pow_lt u₁ u₂ (t₁ := s1 - 1) (t₂ := s2 - 1) (by omega) (by omega) (by omega)
      rw [hG] at hpow1 hpow2; simp only [↓reduceIte] at hpow1 hpow2
      have hC2 : (10000 : T.carrier) ≤ ofReal T 100 ^ (s2 - 1 - (s1 - 1)) := by
        have h100 : ofReal T (100 : ℝ) = (100 : T.carrier) := by rw [map_ofNat]
        rw [h100]
        calc (10000 : T.carrier) = 100 ^ 2 := by norm_num
          _ ≤ 100 ^ (s2 - 1 - (s1 - 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hs1_eq : s1 - 1 + 1 = s1 := by omega
      have hs2_eq : s2 - 1 + 1 = s2 := by omega
      have hu1_eq : Function.update u₁ k_c ⟨s1, by omega⟩ = u₁ := by
        ext j; by_cases hj : j = k_c <;> simp [s1, hj]
      have hu2_eq : Function.update u₂ k_c ⟨s2, by omega⟩ = u₂ := by
        ext j; by_cases hj : j = k_c <;> simp [s2, hj]
      simp only [hs1_eq, hs2_eq, hu1_eq, hu2_eq] at hpow1 hpow2
      have hsw_step_pos : 0 < sgn * (g0 (Function.update w0 k_c ⟨s1, by omega⟩) -
          g0 (Function.update w0 k_c ⟨s1 - 1, by omega⟩)) := by
        simpa [hs1_eq] using hlex.hstep_pos w0 ⟨s1 - 1, by omega⟩ (by show s1 - 1 + 1 < M + 6; omega)
      have hu1_step_pos : 0 < sgn * (g0 u₁ - g0 (Function.update u₁ k_c ⟨s1 - 1, by omega⟩)) := by
        simpa [hs1_eq, hu1_eq] using hlex.hstep_pos u₁ ⟨s1 - 1, by omega⟩ (by show s1 - 1 + 1 < M + 6; omega)
      have h10000_1 : 10000 * (sgn * (g0 (Function.update w0 k_c ⟨s1, by omega⟩) -
            g0 (Function.update w0 k_c ⟨s1 - 1, by omega⟩))) ≤
          sgn * (g0 u₂ - g0 (Function.update u₂ k_c ⟨s2 - 1, by omega⟩)) :=
        le_trans (mul_le_mul_of_nonneg_right hC2 hsw_step_pos.le) hpow1
      have h10000_2 : 10000 * (sgn * (g0 u₁ - g0 (Function.update u₁ k_c ⟨s1 - 1, by omega⟩))) ≤
          sgn * (g0 u₂ - g0 (Function.update u₂ k_c ⟨s2 - 1, by omega⟩)) :=
        le_trans (mul_le_mul_of_nonneg_right hC2 hu1_step_pos.le) hpow2
      have h99 : ofReal T (100 / (100 - 1)) ≤ (2 : T.carrier) := by
        have hR : (100 / (100 - 1) : ℝ) ≤ 2 := by norm_num
        have hT := (ofReal_le_iff T).mpr hR; rwa [map_ofNat] at hT
      have htel_w2 : sgn * (g0 (Function.update w0 k_c ⟨s1, by omega⟩) - g0 w0) ≤
          2 * (sgn * (g0 (Function.update w0 k_c ⟨s1, by omega⟩) - g0 (Function.update w0 k_c ⟨s1 - 1, by omega⟩))) :=
        le_trans htel_w.2 (mul_le_mul_of_nonneg_right h99 hsw_step_pos.le)
      have hdecomp : sgn * (g0 u₁ - g0 w0) =
          sgn * (g0 u₁ - g0 (Function.update w0 k_c ⟨s1, by omega⟩)) +
          sgn * (g0 (Function.update w0 k_c ⟨s1, by omega⟩) - g0 w0) := by ring
      rw [hdiff_eq]
      have hstep_pos2 : 0 < sgn * (g0 u₂ - g0 (Function.update u₂ k_c ⟨s2 - 1, by omega⟩)) := by
        simpa [hs2_eq, hu2_eq] using hlex.hstep_pos u₂ ⟨s2 - 1, by omega⟩ (by show s2 - 1 + 1 < M + 6; omega)
      linarith only [hmin_le, hdecomp, htel_w2, hsw, h10000_1, h10000_2, hstep_lo, hstep_pos2]

/-! ### Part 2: Box Dual-Quartic Scales (`A0Box`, `M2Box`, `a4Box`) & Hypothesis `(H-Quad)` -/

/-- Interior box dual-quartic scales `A0Box`, `M2Box`, `a4Box` for an `m³` interior box
`B_int : Fin 3 → Fin m → Fin M` (`1 ≤ m`) of Slice B ellipses `E · true`. -/
def boxNorthNorm {T : UltraTree} {M m : ℕ} (hm : 1 ≤ m)
    (E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T)
    (B_int : Fin 3 → Fin m → Fin M) (z : Fin 3 → Fin m) : ShapeEllipseU T :=
  (E (fun j => B_int j ⟨m - 1, by omega⟩) true).northNorm (E (fun j => B_int j (z j)) true)

def A0Box {T : UltraTree} {M m : ℕ} (hm : 1 ≤ m)
    (E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T)
    (B_int : Fin 3 → Fin m → Fin M) : T.carrier :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨fun _ => ⟨0, by omega⟩⟩)
    (fun z => (boxNorthNorm hm E B_int z).dualCoeff0)

def M2Box {T : UltraTree} {M m : ℕ} (hm : 1 ≤ m)
    (E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T)
    (B_int : Fin 3 → Fin m → Fin M) : T.carrier :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨fun _ => ⟨0, by omega⟩⟩)
    (fun z => max 0 (boxNorthNorm hm E B_int z).dualCoeff2)

def a4Box {T : UltraTree} {M m : ℕ} (hm : 1 ≤ m)
    (E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T)
    (B_int : Fin 3 → Fin m → Fin M) : T.carrier :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨fun _ => ⟨0, by omega⟩⟩)
    (fun z => (boxNorthNorm hm E B_int z).dualCoeff4)

lemma le_A0Box {T : UltraTree} {M m : ℕ} (hm : 1 ≤ m)
    (E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T)
    (B_int : Fin 3 → Fin m → Fin M) (z : Fin 3 → Fin m) :
    (boxNorthNorm hm E B_int z).dualCoeff0 ≤ A0Box hm E B_int :=
  Finset.le_sup' (f := fun z => (boxNorthNorm hm E B_int z).dualCoeff0) (Finset.mem_univ z)

lemma le_M2Box {T : UltraTree} {M m : ℕ} (hm : 1 ≤ m)
    (E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T)
    (B_int : Fin 3 → Fin m → Fin M) (z : Fin 3 → Fin m) :
    max 0 (boxNorthNorm hm E B_int z).dualCoeff2 ≤ M2Box hm E B_int :=
  Finset.le_sup' (f := fun z => max 0 (boxNorthNorm hm E B_int z).dualCoeff2) (Finset.mem_univ z)

lemma le_a4Box {T : UltraTree} {M m : ℕ} (hm : 1 ≤ m)
    (E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T)
    (B_int : Fin 3 → Fin m → Fin M) (z : Fin 3 → Fin m) :
    (boxNorthNorm hm E B_int z).dualCoeff4 ≤ a4Box hm E B_int :=
  Finset.le_sup' (f := fun z => (boxNorthNorm hm E B_int z).dualCoeff4) (Finset.mem_univ z)

lemma A0Box_nonneg {T : UltraTree} {M m : ℕ} (hm : 1 ≤ m)
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    (hmono : ∀ x y, x ≤ y → (E x true).toSet ⊆ (E y true).toSet)
    (B_int : Fin 3 → Fin m → Fin M) (hB : ∀ j, StrictMono (B_int j)) :
    0 ≤ A0Box hm E B_int := by
  have hsub : (boxNorthNorm hm E B_int (fun _ => ⟨0, by omega⟩)).toSet ⊆ unitDisk2DU T := by
    unfold boxNorthNorm
    rw [← (E (fun j => B_int j ⟨m - 1, by omega⟩) true).northNorm_self]
    exact (northNorm_subset_iff _ _ _).mpr (hmono _ _ fun j => (hB j).monotone (by simp [Fin.le_def]))
  have h0 := (dualQuartic_part1_ultra T _ hsub 0).2.1
  rw [dualQuartic_eq_poly_ultra] at h0
  have h0' : 0 ≤ (boxNorthNorm hm E B_int (fun _ => ⟨0, by omega⟩)).dualCoeff0 := by
    simpa only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      zero_pow (by norm_num : 4 ≠ 0), add_zero] using h0
  exact le_trans h0' (le_A0Box hm E B_int _)

lemma M2Box_nonneg {T : UltraTree} {M m : ℕ} (hm : 1 ≤ m)
    (E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T)
    (B_int : Fin 3 → Fin m → Fin M) :
    0 ≤ M2Box hm E B_int :=
  le_trans (le_max_left _ _) (le_M2Box hm E B_int (fun _ => ⟨0, by omega⟩))

lemma a4Box_nonneg {T : UltraTree} {M m : ℕ} (hm : 1 ≤ m)
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    (hmono : ∀ x y, x ≤ y → (E x true).toSet ⊆ (E y true).toSet)
    (B_int : Fin 3 → Fin m → Fin M) (hB : ∀ j, StrictMono (B_int j)) :
    0 ≤ a4Box hm E B_int := by
  have hsub : (boxNorthNorm hm E B_int (fun _ => ⟨0, by omega⟩)).toSet ⊆ unitDisk2DU T := by
    unfold boxNorthNorm
    rw [← (E (fun j => B_int j ⟨m - 1, by omega⟩) true).northNorm_self]
    exact (northNorm_subset_iff _ _ _).mpr (hmono _ _ fun j => (hB j).monotone (by simp [Fin.le_def]))
  have hq : ∀ w, 0 ≤ (boxNorthNorm hm E B_int (fun _ => ⟨0, by omega⟩)).dualCoeff0 +
      (boxNorthNorm hm E B_int (fun _ => ⟨0, by omega⟩)).dualCoeff1 * w +
      (boxNorthNorm hm E B_int (fun _ => ⟨0, by omega⟩)).dualCoeff2 * w ^ 2 +
      (boxNorthNorm hm E B_int (fun _ => ⟨0, by omega⟩)).dualCoeff3 * w ^ 3 +
      (boxNorthNorm hm E B_int (fun _ => ⟨0, by omega⟩)).dualCoeff4 * w ^ 4 := fun w => by
    rw [← dualQuartic_eq_poly_ultra]; exact (dualQuartic_part1_ultra T _ hsub w).2.1
  have h4 := (nonneg_quartic_coeff_bounds_ultra T _ _ _ _ _ hq).2.1
  exact le_trans h4 (le_a4Box hm E B_int _)

/-- Canonical core size `m_core = max 25 M_sym`. -/
def mCoreHQ : ℕ := max 25 (Classical.choose lem_4_2_support_nonconst)

lemma mCoreHQ_ge_25 : 25 ≤ mCoreHQ := le_max_left _ _

lemma mCoreHQ_support_nonconst {T : UltraTree}
    (E : (Fin 3 → Fin mCoreHQ) → ShapeEllipseU T)
    (hord : ∀ x y, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet)
    (u : T.carrier × T.carrier) (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    ∃ x y : Fin 3 → Fin mCoreHQ, (E x).supportFn u ≠ (E y).supportFn u := by
  set M_sym := Classical.choose lem_4_2_support_nonconst
  have hM_le : M_sym ≤ mCoreHQ := le_max_right _ _
  have hspec := Classical.choose_spec lem_4_2_support_nonconst
  by_contra hconst; push Not at hconst
  let E' : (Fin 3 → Fin M_sym) → ShapeEllipseU T :=
    fun x => E (fun j => ⟨(x j).1, lt_of_lt_of_le (x j).2 hM_le⟩)
  have hord' : ∀ x y, x ≤ y ↔ (E' x).toSet ⊆ (E' y).toSet := fun x y => by
    have h1 := hord (fun j => ⟨(x j).1, lt_of_lt_of_le (x j).2 hM_le⟩)
      (fun j => ⟨(y j).1, lt_of_lt_of_le (y j).2 hM_le⟩)
    exact Iff.trans (by constructor <;> intro h j <;> exact h j) h1
  exact hspec.2 T E' u hu hord' (fun x y => hconst _ _)

/-- Hypothesis `(H-Quad)` at box size `m_box ≥ mCoreHQ` over any `T : UltraTree`. -/
structure IsHQuad (T : UltraTree) (m_box M : ℕ)
    (E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T) : Prop where
  hm_box : mCoreHQ ≤ m_box
  order_emb : ∀ (x y : Fin 3 → Fin M) (a b : Bool),
    (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E x a).toSet ⊆ (E y b).toSet
  sliceB_disk : ∀ z : Fin 3 → Fin M, (E z true).toSet ⊆ unitDisk2DU T
  has_sliceB_nearDisk : ∃ sB : T.carrier, 0 ≤ sB ∧ IsInfinitesimal sB ∧
    ∀ z : Fin 3 → Fin M, (E z true).nearDisk sB
  box_cond : ∀ (B : Fin 3 → Fin (m_box + 2) → Fin M), (∀ j, StrictMono (B j)) →
    let hm : 1 ≤ m_box := by have := mCoreHQ_ge_25; omega
    let B_int : Fin 3 → Fin m_box → Fin M := fun j i => B j ⟨i.1 + 1, by omega⟩
    let A0 := A0Box hm E B_int
    let M2 := M2Box hm E B_int
    let a4 := a4Box hm E B_int
    0 < M2 ∧
    IsLittleO (A0 + sqrtU T (a4 * A0)) M2 ∧
    ∃ (off : Fin 3 → ℕ) (hoff : ∀ j, off j + mCoreHQ ≤ m_box),
      let B_star : Fin 3 → Fin mCoreHQ → Fin M := fun j i => B_int j ⟨off j + i.1, by have := hoff j; have := i.2; omega⟩
      ∀ (y z : Fin 3 → Fin M),
        (∀ j, y j ≤ B_star j ⟨mCoreHQ - 1, by have := mCoreHQ_ge_25; omega⟩) →
        (∃ z' : Fin 3 → Fin mCoreHQ, ∀ j, B_star j (z' j) ≤ z j) →
        ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
          (E z true).supportFn u < (E y false).supportFn u →
          u ≠ (0, -1) ∧
          let w := u.1 / (1 + u.2)
          IsInfinitesimal w ∧
          IsLittleO (a4 * w ^ 2) M2

/-- `IsHQuad` is hereditary on every product subgrid `S : Fin 3 → Fin M' → Fin M`. -/
lemma IsHQuad.restrict {T : UltraTree} {m_box M M' : ℕ}
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    (hHQ : IsHQuad T m_box M E)
    (S : Fin 3 → Fin M' → Fin M) (hS : ∀ j, StrictMono (S j)) :
    IsHQuad T m_box M' (fun x b => E (fun j => S j (x j)) b) where
  hm_box := hHQ.hm_box
  order_emb := fun x y a b => by
    have h1 := hHQ.order_emb (fun j => S j (x j)) (fun j => S j (y j)) a b
    have hle : x ≤ y ↔ (fun j => S j (x j)) ≤ (fun j => S j (y j)) :=
      ⟨fun h j => (hS j).monotone (h j), fun h j => (hS j).le_iff_le.mp (h j)⟩
    exact Iff.trans (and_congr_left' hle) h1
  sliceB_disk := fun z => hHQ.sliceB_disk _
  has_sliceB_nearDisk := by
    obtain ⟨sB, h0, hinf, hnd⟩ := hHQ.has_sliceB_nearDisk
    exact ⟨sB, h0, hinf, fun z => hnd _⟩
  box_cond := fun B hB => by
    have hcomp : ∀ j, StrictMono (fun i => S j (B j i)) := fun j => (hS j).comp (hB j)
    obtain ⟨hM2, hdom, off, hoff, hwit⟩ := hHQ.box_cond (fun j i => S j (B j i)) hcomp
    refine ⟨hM2, hdom, off, hoff, fun y z hy ⟨z', hz'⟩ u hu hsep => ?_⟩
    exact hwit (fun j => S j (y j)) (fun j => S j (z j))
      (fun j => (hS j).monotone (hy j)) ⟨z', fun j => (hS j).monotone (hz' j)⟩ u hu hsep

/-- Helper: every witness `u` with `u ≠ (0, -1)` and `w = u.1 / (1 + u.2)` infinitesimal corresponds
to a north-pole angle `φ` with `IsInfinitesimal φ`, `cosU (π/2 + φ) = u.1`, `sinU (π/2 + φ) = u.2`,
and `|φ| ∈ [|w|, 3 |w|]` (in particular `w = 0 ↔ φ = 0` and `a4 * φ⁴ ≪ M2 * φ²`). -/
lemma witness_angle_of_stereo_inf {T : UltraTree} {u : T.carrier × T.carrier}
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (hsouth : u ≠ (0, -1))
    (hw_inf : IsInfinitesimal (u.1 / (1 + u.2))) :
    ∃ φ : T.carrier, IsInfinitesimal φ ∧
      cosU T (piU T / 2 + φ) = u.1 ∧ sinU T (piU T / 2 + φ) = u.2 ∧
      |u.1 / (1 + u.2)| ≤ |φ| ∧ |φ| ≤ 3 * |u.1 / (1 + u.2)| := by
  set w := u.1 / (1 + u.2)
  have huw : uStereoU T w = u := (uStereoU_eq_of_ne_south hu hsouth).2
  have hu1 : u.1 = 2 * w / (1 + w ^ 2) := (congrArg Prod.fst huw).symm
  have hu2 : u.2 = (1 - w ^ 2) / (1 + w ^ 2) := (congrArg Prod.snd huw).symm
  -- Find `φ ∈ [-π, π]` with `cosU φ = u.2` and `sinU φ = -u.1`!
  have hrot_u : u.2 ^ 2 + (-u.1) ^ 2 = 1 := by linarith
  obtain ⟨φ, hlo, hhi, hcos, hsin⟩ := exists_cosU_sinU_Icc T (u.2, -u.1) hrot_u
  -- Over `[-π, π]`, if `cos φ ≥ 9/10` then `|sin φ| ≤ |φ| ≤ 2 |sin φ|`!
  have hφ_sin : ∀ (T' : UltraTree) (α : T'.carrier), -piU T' ≤ α → α ≤ piU T' →
      (9 / 10 : T'.carrier) ≤ cosU T' α → |sinU T' α| ≤ |α| ∧ |α| ≤ (12 / 10 : T'.carrier) * |sinU T' α| := by
    intro T'
    induction T' with
    | real =>
      intro α h1 h2 hc
      let x : ℝ := α
      change -Real.pi ≤ x at h1; change x ≤ Real.pi at h2; change (9 / 10 : ℝ) ≤ Real.cos x at hc
      change |Real.sin x| ≤ |x| ∧ |x| ≤ (12 / 10 : ℝ) * |Real.sin x|
      refine ⟨Real.abs_sin_le_abs, ?_⟩
      have hsq : Real.sin x ^ 2 ≤ 19 / 100 := by
        have := Real.cos_sq_add_sin_sq x; nlinarith
      have hx_le : |x| ≤ 1 / 2 := by
        by_contra hgt; push Not at hgt
        have hcos_lt : Real.cos x < 9 / 10 := by
          have hcos_half : Real.cos (1 / 2 : ℝ) < 9 / 10 := by
            have h := Real.cos_le_one_sub_mul_cos_sq (x := 1 / 2)
            -- Use `cos (1/2) ≤ 1 - (1/2)^2/2 + (1/2)^4/24 = 1 - 1/8 + 1/384 < 9/10` via `Real.cos_lt_...` or `Real.sin_le`
            -- Even simpler: `sin (1/4) ≥ 1/4 - (1/4)^3/6 = 1/4 - 1/384 = 95/384`, so `cos (1/2) = 1 - 2 sin²(1/4) ≤ 1 - 2 (95/384)^2 < 0.878 < 0.9`!
            have hs4 := Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 4 by norm_num)
            have hcos2 : Real.cos (1 / 2 : ℝ) = 1 - 2 * Real.sin (1 / 4 : ℝ) ^ 2 := by
              rw [show (1 / 2 : ℝ) = 2 * (1 / 4) by norm_num, Real.cos_two_mul']
              linarith [Real.cos_sq_add_sin_sq (1 / 4 : ℝ)]
            nlinarith
          have habs_le_pi : |x| ≤ Real.pi := abs_le.mpr ⟨h1, h2⟩
          have hanti := Real.strictAntiOn_cos (show (1 / 2 : ℝ) ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.two_le_pi])
            (show |x| ∈ Set.Icc 0 Real.pi by exact ⟨abs_nonneg x, habs_le_pi⟩) hgt
          rw [Real.cos_abs] at hanti
          linarith
        linarith
      -- On `|x| ≤ 1/2`, `sin |x| ≥ |x| - |x|^3 / 6 ≥ (11/12) |x|`!
      rcases eq_or_ne x 0 with rfl | hne
      · simp [Real.sin_zero]; norm_num
      · have hpos : 0 < |x| := abs_pos.mpr hne
        have hgt := Real.sin_gt_sub_cube hpos
        have hsin_abs : |Real.sin x| = Real.sin |x| := by
          rcases le_total 0 x with hx | hx
          · rw [abs_of_nonneg hx, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [abs_of_nonneg hx, Real.two_le_pi]))]
          · rw [abs_of_nonpos hx, Real.sin_neg, ← abs_neg (Real.sin x),
              abs_of_nonneg (by have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hx) (by linarith [abs_of_nonpos hx, Real.two_le_pi]); rwa [Real.sin_neg] at this)]
        rw [hsin_abs]
        have hcube : |x| ^ 3 ≤ (1 / 4 : ℝ) * |x| := by
          have : |x| ^ 2 ≤ 1 / 4 := by nlinarith
          have : |x| ^ 3 = |x| ^ 2 * |x| := by ring
          nlinarith
        nlinarith
    | ultra F U ih =>
      intro α h1 h2 hc
      obtain ⟨fα, rfl⟩ := exists_mkU α
      have h1' : ∀ᶠ n in (U : Filter ℕ), -piU (F n) ≤ fα n := by
        have hm : -piU (.ultra F U) = mkU (fun n => -piU (F n)) := by simp [piU, ofReal_ultra, mkU_neg]
        rw [hm, mkU_le_iff] at h1; exact h1
      have h2' : ∀ᶠ n in (U : Filter ℕ), fα n ≤ piU (F n) := by
        have hm : piU (.ultra F U) = mkU (fun n => piU (F n)) := by simp [piU, ofReal_ultra]
        rw [hm, mkU_le_iff] at h2; exact h2
      have hc' : ∀ᶠ n in (U : Filter ℕ), (9 / 10 : (F n).carrier) ≤ cosU (F n) (fα n) := by
        simpa only [mkU_ofNat, mkU_div, cosU_ultra, mkU_le_iff] using hc
      have hall := (h1'.and (h2'.and hc')).mono fun n ⟨a, b, c⟩ => ih n (fα n) a b c
      exact ⟨by simpa only [sinU_ultra, mkU_abs, mkU_le_iff] using hall.mono fun _ h => h.1,
             by simpa only [mkU_ofNat, mkU_div, sinU_ultra, mkU_abs, mkU_mul, mkU_le_iff] using hall.mono fun _ h => h.2⟩
  have hw_small : |w| ≤ 1 / 10 := by
    have h := (isInfinitesimal_iff_lt.mp hw_inf) (1 / 10) (by norm_num)
    rw [map_div₀, map_one, map_ofNat] at h; exact h.le
  have hw2_le : w ^ 2 ≤ 1 / 100 := by rw [← sq_abs w]; nlinarith only [hw_small, abs_nonneg w]
  have hcos_ge : (9 / 10 : T.carrier) ≤ cosU T φ := by
    rw [hcos, hu2, le_div_iff₀ (by positivity : (0 : T.carrier) < 1 + w ^ 2)]
    nlinarith only [hw2_le, sq_nonneg w]
  obtain ⟨hsin_le_φ, hφ_le_sin⟩ := hφ_sin T φ hlo hhi hcos_ge
  have hsin_eq : |sinU T φ| = 2 * |w| / (1 + w ^ 2) := by
    rw [hsin, abs_neg, hu1, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2),
      abs_of_pos (by positivity : (0 : T.carrier) < 1 + w ^ 2)]
  have hw_le_sin : |w| ≤ |sinU T φ| := by
    rw [hsin_eq, le_div_iff₀ (by positivity : (0 : T.carrier) < 1 + w ^ 2)]
    nlinarith only [hw2_le, abs_nonneg w]
  have hsin_le_2w : |sinU T φ| ≤ 2 * |w| := by
    rw [hsin_eq, div_le_iff₀ (by positivity : (0 : T.carrier) < 1 + w ^ 2)]
    nlinarith only [sq_nonneg w, abs_nonneg w]
  have hφ_le_3w : |φ| ≤ 3 * |w| := by linarith only [hφ_le_sin, hsin_le_2w, abs_nonneg w]
  have hφ_inf : IsInfinitesimal φ := by
    have h3w : IsInfinitesimal (3 * w) := by
      have := (isFinite_ofReal T 3).mul_infinitesimal hw_inf; simpa [map_ofNat] using this
    exact h3w.of_abs_le (by rwa [abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 3)])
  refine ⟨φ, hφ_inf, ?_, ?_, le_trans hw_le_sin hsin_le_φ, hφ_le_3w⟩
  · rw [cosU_pi_div_two_add, hsin, neg_neg]
  · rw [sinU_pi_div_two_add, hcos]

/-! ### Part 3: Edge Bounds Inside a Quadratic-Dominated Box & Step 2 Two-Zone Engine -/

/-- Basic bounds for any comparable edge `u ≤ v` inside a quadratic-dominated box `B_int`:
`a0(u→v) ≤ A0`, `a4(u→v) ≤ a4`, `|a2(u→v)| ≤ M2 / 4`, and `a0(u→v) * Δ(u→v) ≪ M2²`. -/
lemma box_edge_basic_bounds {T : UltraTree} {M m : ℕ} (hm : 1 ≤ m)
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    {B_int : Fin 3 → Fin m → Fin M} (hB : ∀ j, StrictMono (B_int j))
    (hmono : ∀ x y, x ≤ y → (E x true).toSet ⊆ (E y true).toSet)
    (hdisk : ∀ z, (E z true).toSet ⊆ unitDisk2DU T)
    {sB : T.carrier} (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (hnd : ∀ z, (E z true).nearDisk sB)
    (hM2_pos : 0 < M2Box hm E B_int)
    (hdom : IsLittleO (A0Box hm E B_int + sqrtU T (a4Box hm E B_int * A0Box hm E B_int)) (M2Box hm E B_int))
    {z₁ z₂ : Fin 3 → Fin m} (hz : z₁ ≤ z₂) :
    let u := E (fun j => B_int j (z₁ j)) true
    let v := E (fun j => B_int j (z₂ j)) true
    let A0 := A0Box hm E B_int
    let M2 := M2Box hm E B_int
    let a4 := a4Box hm E B_int
    a0Edge u v ≤ A0 ∧ a4Edge u v ≤ a4 ∧ |a2Edge u v| ≤ M2 / 4 ∧
    supportMaxDiff u v ≤ 20 * (A0 + M2 / 4 + a4) ∧
    IsLittleO (a0Edge u v * supportMaxDiff u v) (M2 ^ 2) := by
  set top := fun j => B_int j ⟨m - 1, by omega⟩
  set u := E (fun j => B_int j (z₁ j)) true
  set v := E (fun j => B_int j (z₂ j)) true
  set w := E top true
  set A0 := A0Box hm E B_int
  set M2 := M2Box hm E B_int
  set a4 := a4Box hm E B_int
  have hsB_small : sB ≤ (1 / 100000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num)
    rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h; exact h.le
  have hA0_nn : 0 ≤ A0 := A0Box_nonneg hm hmono B_int hB
  have ha4_nn : 0 ≤ a4 := a4Box_nonneg hm hmono B_int hB
  have hA0_lt : A0 < (1 / 100000 : T.carrier) * M2 := by
    have h := isLittleO_lt_mul_of_pos hdom (add_nonneg hA0_nn (sqrtU_nonneg _ _)) hM2_pos (by norm_num : (0 : ℝ) < 1 / 100000)
    rw [map_div₀, map_one, map_ofNat] at h; linarith [sqrtU_nonneg T (a4 * A0)]
  have hsq04_lt : sqrtU T (a4 * A0) < (1 / 100000 : T.carrier) * M2 := by
    have h := isLittleO_lt_mul_of_pos hdom (add_nonneg hA0_nn (sqrtU_nonneg _ _)) hM2_pos (by norm_num : (0 : ℝ) < 1 / 100000)
    rw [map_div₀, map_one, map_ofNat] at h; linarith
  have huv : u.toSet ⊆ v.toSet := hmono _ _ (fun j => (hB j).monotone (hz j))
  have hvw : v.toSet ⊆ w.toSet := hmono _ _ (fun j => (hB j).monotone (by change (z₂ j).1 ≤ m - 1; omega))
  have huw : u.toSet ⊆ w.toSet := huv.trans hvw
  -- For ANY `z : Fin 3 → Fin m`, bound `a0(z→top), a4(z→top), a2(z→top)` using `northNorm_dualCoeffs_bridge`!
  have h_to_top : ∀ z : Fin 3 → Fin m,
      let ez := E (fun j => B_int j (z j)) true
      a0Edge ez w ≤ A0 ∧ a4Edge ez w ≤ a4 ∧
      -(1 / 100 : T.carrier) * M2 ≤ a2Edge ez w ∧ a2Edge ez w ≤ (1 / 7 : T.carrier) * M2 := by
    intro z
    set ez := E (fun j => B_int j (z j)) true
    have hzw : ez.toSet ⊆ w.toSet := hmono _ _ (fun j => (hB j).monotone (by change (z j).1 ≤ m - 1; omega))
    obtain ⟨hsub', _, hA0_lo, _, hA4_lo, _, hA2_bnd, _⟩ :=
      northNorm_dualCoeffs_bridge ez w sB hsB0 hsB_small hzw (hdisk top) (hnd _) (hnd top)
    set ez' := boxNorthNorm hm E B_int z
    have ha0_nn : 0 ≤ a0Edge ez w := by rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T ez w).mp hzw (0, 1)]
    have ha4_nn' : 0 ≤ a4Edge ez w := by rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T ez w).mp hzw (0, -1)]
    have ha0_le : a0Edge ez w ≤ A0 := by
      have h1 : ez'.dualCoeff0 ≤ A0 := le_A0Box hm E B_int z
      change (2 - 40 * sB) * a0Edge ez w ≤ ez'.dualCoeff0 at hA0_lo
      nlinarith only [hA0_lo, h1, ha0_nn, hsB0, hsB_small]
    have ha4_le : a4Edge ez w ≤ a4 := by
      have h1 : ez'.dualCoeff4 ≤ a4 := le_a4Box hm E B_int z
      change (2 - 40 * sB) * a4Edge ez w ≤ ez'.dualCoeff4 at hA4_lo
      nlinarith only [hA4_lo, h1, ha4_nn', hsB0, hsB_small]
    -- Lower bound `ez'.dualCoeff2 ≥ -2 √(A0 * a4)` from `nonneg_quartic_coeff_bounds_ultra`
    have hq_nn : ∀ t, 0 ≤ ez'.dualCoeff0 + ez'.dualCoeff1 * t + ez'.dualCoeff2 * t ^ 2 +
        ez'.dualCoeff3 * t ^ 3 + ez'.dualCoeff4 * t ^ 4 := fun t => by
      rw [← dualQuartic_eq_poly_ultra]; exact (dualQuartic_part1_ultra T ez' hsub' t).2.1
    have hqb := nonneg_quartic_coeff_bounds_ultra T _ _ _ _ _ hq_nn
    have hA2_lo : -(2 / 100000 : T.carrier) * M2 ≤ ez'.dualCoeff2 := by
      have hmul : ez'.dualCoeff0 * ez'.dualCoeff4 ≤ A0 * a4 :=
        mul_le_mul (le_A0Box hm E B_int z) (le_a4Box hm E B_int z) hqb.2.1 hA0_nn
      have hs : sqrtU T (ez'.dualCoeff0 * ez'.dualCoeff4) ≤ sqrtU T (a4 * A0) := by
        rw [mul_comm a4 A0]; exact sqrtU_le_sqrtU T hmul
      linarith only [hqb.2.2.1, hs, hsq04_lt]
    have hA2_hi : ez'.dualCoeff2 ≤ M2 := le_trans (le_max_right _ _) (le_M2Box hm E B_int z)
    -- Bound the `sqrtU` error term in `hA2_bnd`
    have hsB_tiny : sB < (1 / 10 ^ 8 : T.carrier) := by
      have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 10 ^ 8) (by norm_num)
      rw [abs_of_nonneg hsB0, map_div₀, map_one, map_pow, map_ofNat] at h; exact h
    have hsq_term : 10000 * sB * sqrtU T (a0Edge ez w * (max 0 (a2Edge ez w) + sqrtU T (a0Edge ez w * a4Edge ez w))) ≤
        (1 / 1000 : T.carrier) * M2 + (1 / 100 : T.carrier) * max 0 (a2Edge ez w) := by
      have h1 : sqrtU T (a0Edge ez w * a4Edge ez w) ≤ sqrtU T (a4 * A0) := by
        rw [mul_comm a4 A0]; exact sqrtU_le_sqrtU T (mul_le_mul ha0_le ha4_le ha4_nn' hA0_nn)
      have h2 : a0Edge ez w * (max 0 (a2Edge ez w) + sqrtU T (a0Edge ez w * a4Edge ez w)) ≤
          (M2 + max 0 (a2Edge ez w)) ^ 2 := by
        have hm0 : 0 ≤ max 0 (a2Edge ez w) := le_max_left _ _
        nlinarith only [ha0_le, hA0_lt, h1, hsq04_lt, ha0_nn, hm0, hM2_pos]
      have hs : sqrtU T (a0Edge ez w * (max 0 (a2Edge ez w) + sqrtU T (a0Edge ez w * a4Edge ez w))) ≤
          M2 + max 0 (a2Edge ez w) := by
        have hsq := sqrtU_sq T (mul_nonneg ha0_nn (add_nonneg (le_max_left (0 : T.carrier) (a2Edge ez w)) (sqrtU_nonneg T (a0Edge ez w * a4Edge ez w))))
        have hnn := sqrtU_nonneg T (a0Edge ez w * (max 0 (a2Edge ez w) + sqrtU T (a0Edge ez w * a4Edge ez w)))
        nlinarith only [h2, hsq, hnn, hM2_pos, le_max_left (0 : T.carrier) (a2Edge ez w)]
      nlinarith only [hs, hsB0, hsB_tiny, hM2_pos, le_max_left (0 : T.carrier) (a2Edge ez w)]
    have hbd := abs_le.mp hA2_bnd
    change -_ ≤ ez'.dualCoeff2 - _ ∧ ez'.dualCoeff2 - _ ≤ _ at hbd
    refine ⟨ha0_le, ha4_le, ?_, ?_⟩
    · by_cases hpos : 0 ≤ a2Edge ez w
      · linarith only [hpos, hM2_pos]
      · push Not at hpos
        rw [abs_of_neg hpos, max_eq_left hpos.le] at hbd
        rw [max_eq_left hpos.le] at hsq_term
        nlinarith only [hbd.2, hA2_lo, ha0_le, hA0_lt, hsq_term, hsB0, hsB_tiny, hpos, hM2_pos]
    · by_cases hpos : 0 ≤ a2Edge ez w
      · rw [abs_of_nonneg hpos, max_eq_right hpos] at hbd
        rw [max_eq_right hpos] at hsq_term
        nlinarith only [hbd.1, hA2_hi, ha0_le, hA0_lt, hsq_term, hsB0, hsB_tiny, hpos, hM2_pos]
      · push Not at hpos; linarith only [hpos, hM2_pos]
  obtain ⟨ha0_u, ha4_u, ha2_ulo, ha2_uhi⟩ := h_to_top z₁
  obtain ⟨_, _, ha2_vlo, ha2_vhi⟩ := h_to_top z₂
  have ha0_uv : a0Edge u v ≤ A0 := by
    have hadd := a0Edge_add u v w
    have hv_nn : 0 ≤ a0Edge v w := by rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T v w).mp hvw (0, 1)]
    linarith only [hadd, hv_nn, ha0_u]
  have ha4_uv : a4Edge u v ≤ a4 := by
    have hadd := a4Edge_add u v w
    have hv_nn : 0 ≤ a4Edge v w := by rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T v w).mp hvw (0, -1)]
    linarith only [hadd, hv_nn, ha4_u]
  have ha2_uv : |a2Edge u v| ≤ M2 / 4 := by
    have hadd := a2Edge_add u v w
    rw [abs_le]; constructor <;> linarith only [hadd, ha2_ulo, ha2_uhi, ha2_vlo, ha2_vhi, hM2_pos]
  have hΔ_uv : supportMaxDiff u v ≤ 20 * (A0 + M2 / 4 + a4) := by
    have hsc := lem_4_3_scale_bound u v sB hsB0 hsB_small huv (hdisk _) (hnd _) (hnd _)
    have hmax : max 0 (a2Edge u v) ≤ M2 / 4 := max_le (by linarith only [hM2_pos]) (abs_le.mp ha2_uv).2
    linarith only [hsc, ha0_uv, hmax, ha4_uv]
  have ha0_uv_nn : 0 ≤ a0Edge u v := by rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T u v).mp huv (0, 1)]
  have hΔ_nn : 0 ≤ supportMaxDiff u v := supportMaxDiff_nonneg huv
  have h_littleO : IsLittleO (a0Edge u v * supportMaxDiff u v) (M2 ^ 2) := by
    rw [isLittleO_pos_iff (mul_nonneg ha0_uv_nn hΔ_nn) (sq_pos_of_pos hM2_pos)]
    intro C hC
    have h1 := isLittleO_lt_mul_of_pos hdom (add_nonneg hA0_nn (sqrtU_nonneg _ _)) hM2_pos (by positivity : (0 : ℝ) < 1 / (60 * max C 1))
    set C1 : ℝ := max C 1
    have hC1_ge1 : 1 ≤ C1 := le_max_right _ _
    have hC1_geC : C ≤ C1 := le_max_left _ _
    have hC1_pos : 0 < C1 := by linarith
    have hC_posT : 0 < ofReal T C1 := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC1_pos
    have hA0_small : 60 * ofReal T C1 * A0 ≤ M2 := by
      have hA0_le : A0 ≤ A0 + sqrtU T (a4 * A0) := by linarith [sqrtU_nonneg T (a4 * A0)]
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA0_le h1.le) (by linarith only [hC_posT] : (0 : T.carrier) ≤ 60 * ofReal T C1)
      have hcancel : (60 * ofReal T C1) * ofReal T (1 / (60 * C1)) = 1 := by
        rw [← map_ofNat (ofReal T) 60, ← map_mul, ← map_mul]; field_simp [hC1_pos.ne']; exact map_one _
      rwa [← mul_assoc, hcancel, one_mul] at hmul
    have ha0a4_small : 60 * ofReal T C1 * (a4 * A0) ≤ M2 ^ 2 := by
      have hs_le : sqrtU T (a4 * A0) ≤ A0 + sqrtU T (a4 * A0) := by linarith only [hA0_nn]
      have hmul := mul_le_mul_of_nonneg_left (le_trans hs_le h1.le) (by linarith only [hC_posT] : (0 : T.carrier) ≤ 60 * ofReal T C1)
      have hcancel : (60 * ofReal T C1) * ofReal T (1 / (60 * C1)) = 1 := by
        rw [← map_ofNat (ofReal T) 60, ← map_mul, ← map_mul]; field_simp [hC1_pos.ne']; exact map_one _
      rw [← mul_assoc, hcancel, one_mul] at hmul
      have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith only [hC_posT]) (sqrtU_nonneg T (a4 * A0))) hmul 2
      rw [mul_pow, sqrtU_sq T (mul_nonneg ha4_nn hA0_nn)] at hsq
      have hge : 60 * ofReal T C1 ≤ (60 * ofReal T C1) ^ 2 := by
        have h1' : (1 : T.carrier) ≤ ofReal T C1 := by rw [← map_one (ofReal T)]; exact (ofReal_le_iff T).mpr hC1_ge1
        nlinarith only [h1']
      exact le_trans (mul_le_mul_of_nonneg_right hge (mul_nonneg ha4_nn hA0_nn)) hsq
    have hprod_le : a0Edge u v * supportMaxDiff u v ≤ 20 * A0 ^ 2 + 5 * A0 * M2 + 20 * (a4 * A0) := by
      have h1' := mul_le_mul ha0_uv hΔ_uv hΔ_nn hA0_nn
      linarith only [h1', show A0 * (20 * (A0 + M2 / 4 + a4)) = 20 * A0 ^ 2 + 5 * A0 * M2 + 20 * (a4 * A0) by ring]
    have hA02 : 20 * ofReal T C1 * A0 ^ 2 ≤ M2 ^ 2 / 3 := by
      have h1' : 60 * ofReal T C1 * A0 * A0 ≤ M2 * M2 :=
        mul_le_mul hA0_small (by linarith only [hA0_lt, hM2_pos] : A0 ≤ M2) hA0_nn hM2_pos.le
      nlinarith only [h1', sq_nonneg M2, hA0_nn, hC_posT]
    have hA0M2 : 5 * ofReal T C1 * (A0 * M2) ≤ M2 ^ 2 / 3 := by
      have h1' := mul_le_mul_of_nonneg_right hA0_small hM2_pos.le
      nlinarith only [h1', sq_nonneg M2]
    have hA0a4 : 20 * ofReal T C1 * (a4 * A0) ≤ M2 ^ 2 / 3 := by linarith only [ha0a4_small]
    have hC_le : ofReal T C ≤ ofReal T C1 := (ofReal_le_iff T).mpr hC1_geC
    have hstep : ofReal T C1 * (a0Edge u v * supportMaxDiff u v) ≤ M2 ^ 2 := by
      have h1' := mul_le_mul_of_nonneg_left hprod_le hC_posT.le
      linarith only [h1', hA02, hA0M2, hA0a4]
    exact le_trans (mul_le_mul_of_nonneg_right hC_le (mul_nonneg ha0_uv_nn hΔ_nn)) hstep
  exact ⟨ha0_uv, ha4_uv, ha2_uv, hΔ_uv, h_littleO⟩

/-- Upper bound `npDiff(u → v, φ) ≤ 2 * npDiff(u → v, 0) + 500 * M2 * φ²` for any comparable edge
`u ≤ v` inside a quadratic-dominated box `B_int` and any infinitesimal `φ` with `a4 * φ⁴ ≪ M2 * φ²`. -/
lemma box_edge_quad_upper {T : UltraTree} {M m : ℕ} (hm : 1 ≤ m)
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    {B_int : Fin 3 → Fin m → Fin M} (hB : ∀ j, StrictMono (B_int j))
    (hmono : ∀ x y, x ≤ y → (E x true).toSet ⊆ (E y true).toSet)
    (hdisk : ∀ z, (E z true).toSet ⊆ unitDisk2DU T)
    {sB : T.carrier} (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (hnd : ∀ z, (E z true).nearDisk sB)
    (hM2_pos : 0 < M2Box hm E B_int)
    (hdom : IsLittleO (A0Box hm E B_int + sqrtU T (a4Box hm E B_int * A0Box hm E B_int)) (M2Box hm E B_int))
    {z₁ z₂ : Fin 3 → Fin m} (hz : z₁ ≤ z₂)
    {φ : T.carrier} (hφ_inf : IsInfinitesimal φ)
    (hφ_loc : IsLittleO (a4Box hm E B_int * φ ^ 2) (M2Box hm E B_int)) :
    let u := E (fun j => B_int j (z₁ j)) true
    let v := E (fun j => B_int j (z₂ j)) true
    npDiff u v φ ≤ 2 * npDiff u v 0 + 500 * M2Box hm E B_int * φ ^ 2 := by
  by_cases hφ0 : φ = 0
  · subst hφ0
    have hnn : 0 ≤ npDiff (E (fun j => B_int j (z₁ j)) true) (E (fun j => B_int j (z₂ j)) true) 0 := by
      unfold npDiff; linarith [(subset_iff_supportTheta_le T _ _).mp (hmono _ _ fun j => (hB j).monotone (hz j)) (piU T / 2 + 0)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    linarith only [hnn]
  set u := E (fun j => B_int j (z₁ j)) true
  set v := E (fun j => B_int j (z₂ j)) true
  set A0 := A0Box hm E B_int
  set M2 := M2Box hm E B_int
  set a4 := a4Box hm E B_int
  have hsB_small : sB ≤ (1 / 100000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num)
    rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h; exact h.le
  have huv : u.toSet ⊆ v.toSet := hmono _ _ (fun j => (hB j).monotone (hz j))
  obtain ⟨ha0_le, ha4_le, ha2_le, hΔ_le, ha0Δ_o⟩ :=
    box_edge_basic_bounds hm hB hmono hdisk hsB0 hsB_inf hnd hM2_pos hdom hz
  obtain ⟨hd4, ha1_bd, hf3_bd⟩ := lem_4_3_deriv_bounds u v sB hsB0 hsB_small huv (hdisk _) (hnd _) (hnd _)
  set Δ := supportMaxDiff u v
  set a0 := a0Edge u v
  set a1 := a1Edge u v
  set a2 := a2Edge u v
  set f3 := npDiff3 u v 0
  have ha0_nn : 0 ≤ a0 := by dsimp only [a0]; rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T u v).mp huv (0, 1)]
  have hΔ_nn : 0 ≤ Δ := supportMaxDiff_nonneg huv
  have hφ2_pos : 0 < φ ^ 2 := sq_pos_of_ne_zero hφ0
  -- Apply `taylor4_boundsU` at `0 → φ`
  have ht := taylor4_boundsU T u v (a := min (piU T / 2) (piU T / 2 + φ))
    (b := max (piU T / 2) (piU T / 2 + φ)) (M := 400 * Δ)
    (fun θ _ _ => hd4 θ) (min_le_left _ _) (le_max_left _ _) (min_le_right _ _) (le_max_right _ _)
  dsimp only at ht
  rw [show (piU T / 2 + φ) - piU T / 2 = φ by ring] at ht
  have hhi := (abs_le.mp ht).2
  have ha0' : v.supportTheta (piU T / 2) - u.supportTheta (piU T / 2) = a0 := by simp [a0, a0Edge, npDiff]
  have ha1' : v.supportDeriv1 (piU T / 2) - u.supportDeriv1 (piU T / 2) = a1 := by simp [a1, a1Edge, npDiff1]
  have ha2' : (v.supportDeriv2 (piU T / 2) - u.supportDeriv2 (piU T / 2)) / 2 = a2 := by simp [a2, a2Edge, npDiff2]
  have hf3' : v.supportDeriv3 (piU T / 2) - u.supportDeriv3 (piU T / 2) = f3 := by simp [f3, npDiff3]
  rw [ha0', ha1', ha2', hf3'] at hhi
  -- Bound `max 0 a2 + √(a0 Δ) ≤ M2 / 2`
  have hB_le : max 0 a2 + sqrtU T (a0 * Δ) ≤ M2 / 2 := by
    have h1 : max 0 a2 ≤ M2 / 4 := max_le (by linarith only [hM2_pos]) (abs_le.mp ha2_le).2
    have h2 : a0 * Δ < (1 / 16 : T.carrier) * M2 ^ 2 := by
      have h := isLittleO_lt_mul_of_pos ha0Δ_o (mul_nonneg ha0_nn hΔ_nn) (sq_pos_of_pos hM2_pos) (by norm_num : (0 : ℝ) < 1 / 16)
      rwa [map_div₀, map_one, map_ofNat] at h
    have h3 : sqrtU T (a0 * Δ) ≤ M2 / 4 := by
      have hsq := sqrtU_sq T (mul_nonneg ha0_nn hΔ_nn)
      nlinarith only [h2, hsq, sqrtU_nonneg T (a0 * Δ), hM2_pos]
    linarith only [h1, h3]
  -- Bound `|a1 φ| ≤ a0 + 200 M2 φ²`
  have ha1_term : |a1 * φ| ≤ a0 + 200 * M2 * φ ^ 2 := by
    rw [abs_mul]
    have h1 : |a1| ≤ 25 * sqrtU T (a0 * (M2 / 2)) :=
      le_trans ha1_bd (mul_le_mul_of_nonneg_left (sqrtU_le_sqrtU T (mul_le_mul_of_nonneg_left hB_le ha0_nn)) (by norm_num))
    have h2 : |a1| * |φ| ≤ 25 * sqrtU T (a0 * (M2 / 2)) * |φ| := mul_le_mul_of_nonneg_right h1 (abs_nonneg φ)
    have ham : 25 * sqrtU T (a0 * (M2 / 2)) * |φ| ≤ a0 + 200 * M2 * φ ^ 2 := by
      have hsq := sqrtU_sq T (mul_nonneg ha0_nn (by linarith only [hM2_pos] : 0 ≤ M2 / 2))
      have h3 : 0 ≤ (sqrtU T (a0 * (M2 / 2)) * 25 / (2 * sqrtU T (M2 / 2)) - 0) ^ 2 := sq_nonneg _
      have h4 : (25 * sqrtU T (a0 * (M2 / 2)) * |φ|) ^ 2 ≤ (a0 + 200 * M2 * φ ^ 2) ^ 2 := by
        have hl : (25 * sqrtU T (a0 * (M2 / 2)) * |φ|) ^ 2 = (625 / 2 : T.carrier) * a0 * M2 * φ ^ 2 := by
          rw [mul_pow, mul_pow, hsq, sq_abs]; ring
        rw [hl]
        nlinarith only [sq_nonneg (a0 - 200 * M2 * φ ^ 2), ha0_nn, hM2_pos, sq_nonneg φ]
      have hL_nn : 0 ≤ 25 * sqrtU T (a0 * (M2 / 2)) * |φ| :=
        mul_nonneg (mul_nonneg (by norm_num) (sqrtU_nonneg _ _)) (abs_nonneg φ)
      have hR_nn : 0 ≤ a0 + 200 * M2 * φ ^ 2 := by nlinarith only [ha0_nn, hM2_pos, sq_nonneg φ]
      nlinarith only [h4, hL_nn, hR_nn]
    linarith only [h2, ham]
  -- Bound `Δ * φ⁴ ≤ (1 / 10000) * M2 * φ²`
  have hΔφ4 : Δ * φ ^ 4 ≤ (1 / 10000 : T.carrier) * M2 * φ ^ 2 := by
    have hφ2_small : φ ^ 2 ≤ (1 / 10 ^ 8 : T.carrier) := by
      have h := (isInfinitesimal_iff_lt.mp hφ_inf) (1 / 10 ^ 4) (by norm_num)
      rw [map_div₀, map_one, map_pow, map_ofNat] at h
      have hsq := pow_le_pow_left₀ (abs_nonneg φ) h.le 2
      rw [sq_abs] at hsq
      have hpow : ((1 / 10 ^ 4 : T.carrier)) ^ 2 = 1 / 10 ^ 8 := by norm_num
      linarith only [hsq, hpow]
    have hA0_le : A0 < M2 := by
      have h := isLittleO_lt_mul_of_pos hdom (add_nonneg (A0Box_nonneg hm hmono B_int hB) (sqrtU_nonneg _ _)) hM2_pos zero_lt_one
      rw [map_one, one_mul] at h; linarith [sqrtU_nonneg T (a4 * A0)]
    have ha4φ4 : a4 * φ ^ 4 < (1 / 10 ^ 6 : T.carrier) * M2 * φ ^ 2 := by
      have h := isLittleO_lt_mul_of_pos hφ_loc (mul_nonneg (a4Box_nonneg hm hmono B_int hB) (sq_nonneg φ))
        hM2_pos (by norm_num : (0 : ℝ) < 1 / 10 ^ 6)
      rw [map_div₀, map_one, map_pow, map_ofNat] at h
      have hmul := mul_lt_mul_of_pos_right h hφ2_pos
      linarith only [hmul, show (a4 * φ ^ 2) * φ ^ 2 = a4 * φ ^ 4 by ring]
    have h1 : Δ * φ ^ 4 ≤ 20 * (A0 + M2 / 4) * φ ^ 2 * φ ^ 2 + 20 * (a4 * φ ^ 4) := by
      have hmul := mul_le_mul_of_nonneg_right hΔ_le (show 0 ≤ φ ^ 4 by positivity)
      linarith only [hmul, show 20 * (A0 + M2 / 4 + a4) * φ ^ 4 =
        20 * (A0 + M2 / 4) * φ ^ 2 * φ ^ 2 + 20 * (a4 * φ ^ 4) by ring]
    have h2 : 20 * (A0 + M2 / 4) * φ ^ 2 * φ ^ 2 ≤ (1 / 10 ^ 5 : T.carrier) * M2 * φ ^ 2 := by
      have hA : 20 * (A0 + M2 / 4) ≤ 25 * M2 := by linarith only [hA0_le, hM2_pos]
      have hmul : 20 * (A0 + M2 / 4) * φ ^ 2 ≤ (25 * M2) * (1 / 10 ^ 8 : T.carrier) := by
        nlinarith only [hA, hφ2_small, hφ2_pos, hM2_pos]
      nlinarith only [hmul, hφ2_pos, hM2_pos]
    have hMφ : 0 < M2 * φ ^ 2 := mul_pos hM2_pos hφ2_pos
    linarith only [h1, h2, ha4φ4, hMφ]
  -- Bound `|f3 / 6 * φ³| ≤ M2 * φ²`
  have hf3_term : |f3 / 6 * φ ^ 3| ≤ M2 * φ ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : T.carrier) < 6), abs_pow]
    have h1 : |f3| ≤ 400 * sqrtU T (Δ * (M2 / 2)) :=
      le_trans hf3_bd (mul_le_mul_of_nonneg_left (sqrtU_le_sqrtU T (mul_le_mul_of_nonneg_left hB_le hΔ_nn)) (by norm_num))
    have hsq : (400 / 6 * sqrtU T (Δ * (M2 / 2)) * |φ| ^ 3) ^ 2 ≤ (M2 * φ ^ 2) ^ 2 := by
      have hs := sqrtU_sq T (mul_nonneg hΔ_nn (by linarith only [hM2_pos] : 0 ≤ M2 / 2))
      have hφ6 : |φ| ^ 6 = φ ^ 4 * φ ^ 2 := by
        rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, sq_abs]; ring
      have hl : (400 / 6 * sqrtU T (Δ * (M2 / 2)) * |φ| ^ 3) ^ 2 =
          (40000 / 18 : T.carrier) * (Δ * φ ^ 4) * (M2 * φ ^ 2) := by
        calc (400 / 6 * sqrtU T (Δ * (M2 / 2)) * |φ| ^ 3) ^ 2
            = (400 / 6) ^ 2 * (sqrtU T (Δ * (M2 / 2))) ^ 2 * |φ| ^ 6 := by ring
          _ = (400 / 6) ^ 2 * (Δ * (M2 / 2)) * (φ ^ 4 * φ ^ 2) := by rw [hs, hφ6]
          _ = (40000 / 18 : T.carrier) * (Δ * φ ^ 4) * (M2 * φ ^ 2) := by ring
      rw [hl]
      have hfac : 0 ≤ M2 * φ ^ 2 := mul_nonneg hM2_pos.le hφ2_pos.le
      nlinarith only [hΔφ4, hfac, hM2_pos, hφ2_pos]
    have h2 : 400 / 6 * sqrtU T (Δ * (M2 / 2)) * |φ| ^ 3 ≤ M2 * φ ^ 2 := by
      have hL_nn : 0 ≤ 400 / 6 * sqrtU T (Δ * (M2 / 2)) * |φ| ^ 3 :=
        mul_nonneg (mul_nonneg (by norm_num) (sqrtU_nonneg _ _)) (pow_nonneg (abs_nonneg φ) 3)
      have hR_nn : 0 ≤ M2 * φ ^ 2 := mul_nonneg hM2_pos.le hφ2_pos.le
      nlinarith only [hsq, hL_nn, hR_nn]
    have h3 : |f3| / 6 * |φ| ^ 3 ≤ 400 / 6 * sqrtU T (Δ * (M2 / 2)) * |φ| ^ 3 := by
      nlinarith only [h1, pow_nonneg (abs_nonneg φ) 3]
    linarith only [h2, h3]
  have ha1_hi := (abs_le.mp ha1_term).2
  have hf3_hi := (abs_le.mp hf3_term).2
  have ha2_hi : a2 * φ ^ 2 ≤ (M2 / 4) * φ ^ 2 := mul_le_mul_of_nonneg_right (abs_le.mp ha2_le).2 hφ2_pos.le
  have h400 : 400 * Δ / 24 * φ ^ 4 ≤ M2 * φ ^ 2 := by nlinarith only [hΔφ4, hM2_pos, hφ2_pos]
  change v.supportTheta (piU T / 2 + φ) - u.supportTheta (piU T / 2 + φ) ≤ 2 * a0 + 500 * M2 * φ ^ 2
  have hMφ : 0 < M2 * φ ^ 2 := mul_pos hM2_pos hφ2_pos
  linarith only [hhi, ha1_hi, ha2_hi, hf3_hi, h400, hMφ]

/-- Baseline lower bound `npDiff(u → v, φ) ≥ (9/10) * npDiff(u → v, 0)` for an edge `u ≤ v` inside a
quadratic-dominated box `B_int` with `A0Box ≤ 3 * a0(u → v)` and `M2Box * φ² ≤ 10⁻¹⁰ * a0(u → v)`. -/
lemma box_edge_baseline_lower {T : UltraTree} {M m : ℕ} (hm : 1 ≤ m)
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    {B_int : Fin 3 → Fin m → Fin M} (hB : ∀ j, StrictMono (B_int j))
    (hmono : ∀ x y, x ≤ y → (E x true).toSet ⊆ (E y true).toSet)
    (hdisk : ∀ z, (E z true).toSet ⊆ unitDisk2DU T)
    {sB : T.carrier} (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (hnd : ∀ z, (E z true).nearDisk sB)
    (hM2_pos : 0 < M2Box hm E B_int)
    (hdom : IsLittleO (A0Box hm E B_int + sqrtU T (a4Box hm E B_int * A0Box hm E B_int)) (M2Box hm E B_int))
    {z₁ z₂ : Fin 3 → Fin m} (hz : z₁ ≤ z₂)
    (hA0_le3 : A0Box hm E B_int ≤ 3 * a0Edge (E (fun j => B_int j (z₁ j)) true) (E (fun j => B_int j (z₂ j)) true))
    {φ : T.carrier}
    (hφ_small : M2Box hm E B_int * φ ^ 2 ≤ (1 / 10 ^ 10 : T.carrier) *
      a0Edge (E (fun j => B_int j (z₁ j)) true) (E (fun j => B_int j (z₂ j)) true)) :
    let u := E (fun j => B_int j (z₁ j)) true
    let v := E (fun j => B_int j (z₂ j)) true
    (9 / 10 : T.carrier) * npDiff u v 0 ≤ npDiff u v φ := by
  set u := E (fun j => B_int j (z₁ j)) true
  set v := E (fun j => B_int j (z₂ j)) true
  set A0 := A0Box hm E B_int
  set M2 := M2Box hm E B_int
  set a4 := a4Box hm E B_int
  have hsB_small : sB ≤ (1 / 100000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num)
    rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h; exact h.le
  have huv : u.toSet ⊆ v.toSet := hmono _ _ (fun j => (hB j).monotone (hz j))
  obtain ⟨ha0_le, ha4_le, ha2_le, hΔ_le, ha0Δ_o⟩ :=
    box_edge_basic_bounds hm hB hmono hdisk hsB0 hsB_inf hnd hM2_pos hdom hz
  obtain ⟨hd4, ha1_bd, hf3_bd⟩ := lem_4_3_deriv_bounds u v sB hsB0 hsB_small huv (hdisk _) (hnd _) (hnd _)
  set Δ := supportMaxDiff u v
  set a0 := a0Edge u v
  set a1 := a1Edge u v
  set a2 := a2Edge u v
  set f3 := npDiff3 u v 0
  have ha0_nn : 0 ≤ a0 := by dsimp only [a0]; rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T u v).mp huv (0, 1)]
  have hΔ_nn : 0 ≤ Δ := supportMaxDiff_nonneg huv
  have ht := taylor4_boundsU T u v (a := min (piU T / 2) (piU T / 2 + φ))
    (b := max (piU T / 2) (piU T / 2 + φ)) (M := 400 * Δ)
    (fun θ _ _ => hd4 θ) (min_le_left _ _) (le_max_left _ _) (min_le_right _ _) (le_max_right _ _)
  dsimp only at ht
  rw [show (piU T / 2 + φ) - piU T / 2 = φ by ring] at ht
  have hlo := (abs_le.mp ht).1
  have ha0' : v.supportTheta (piU T / 2) - u.supportTheta (piU T / 2) = a0 := by simp [a0, a0Edge, npDiff]
  have ha1' : v.supportDeriv1 (piU T / 2) - u.supportDeriv1 (piU T / 2) = a1 := by simp [a1, a1Edge, npDiff1]
  have ha2' : (v.supportDeriv2 (piU T / 2) - u.supportDeriv2 (piU T / 2)) / 2 = a2 := by simp [a2, a2Edge, npDiff2]
  have hf3' : v.supportDeriv3 (piU T / 2) - u.supportDeriv3 (piU T / 2) = f3 := by simp [f3, npDiff3]
  rw [ha0', ha1', ha2', hf3'] at hlo
  have hB_le : max 0 a2 + sqrtU T (a0 * Δ) ≤ M2 / 2 := by
    have h1 : max 0 a2 ≤ M2 / 4 := max_le (by linarith only [hM2_pos]) (abs_le.mp ha2_le).2
    have h2 : a0 * Δ < (1 / 16 : T.carrier) * M2 ^ 2 := by
      have h := isLittleO_lt_mul_of_pos ha0Δ_o (mul_nonneg ha0_nn hΔ_nn) (sq_pos_of_pos hM2_pos) (by norm_num : (0 : ℝ) < 1 / 16)
      rwa [map_div₀, map_one, map_ofNat] at h
    have h3 : sqrtU T (a0 * Δ) ≤ M2 / 4 := by
      have hsq := sqrtU_sq T (mul_nonneg ha0_nn hΔ_nn)
      nlinarith only [h2, hsq, sqrtU_nonneg T (a0 * Δ), hM2_pos]
    linarith only [h1, h3]
  -- `|a1 φ| ≤ (1 / 100) a0`
  have ha1_term : |a1 * φ| ≤ (1 / 100 : T.carrier) * a0 := by
    rw [abs_mul]
    have h1 : |a1| ≤ 25 * sqrtU T (a0 * (M2 / 2)) :=
      le_trans ha1_bd (mul_le_mul_of_nonneg_left (sqrtU_le_sqrtU T (mul_le_mul_of_nonneg_left hB_le ha0_nn)) (by norm_num))
    have hsq : (25 * sqrtU T (a0 * (M2 / 2)) * |φ|) ^ 2 ≤ ((1 / 100 : T.carrier) * a0) ^ 2 := by
      have hs := sqrtU_sq T (mul_nonneg ha0_nn (by linarith only [hM2_pos] : 0 ≤ M2 / 2))
      have hl : (25 * sqrtU T (a0 * (M2 / 2)) * |φ|) ^ 2 = (625 / 2 : T.carrier) * a0 * (M2 * φ ^ 2) := by
        rw [mul_pow, mul_pow, hs, sq_abs]; ring
      rw [hl]; nlinarith only [hφ_small, ha0_nn]
    have h2 : 25 * sqrtU T (a0 * (M2 / 2)) * |φ| ≤ (1 / 100 : T.carrier) * a0 := by
      nlinarith only [hsq, sqrtU_nonneg T (a0 * (M2 / 2)), abs_nonneg φ, ha0_nn]
    exact le_trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg φ)) h2
  -- `|a2 φ²| ≤ (1 / 100) a0`
  have ha2_term : |a2 * φ ^ 2| ≤ (1 / 100 : T.carrier) * a0 := by
    rw [abs_mul, abs_pow, sq_abs]
    have h1 := mul_le_mul_of_nonneg_right ha2_le (sq_nonneg φ)
    nlinarith only [h1, hφ_small, ha0_nn]
  -- `Δ * φ⁴ ≤ (1 / 10^10) * a0` (since `M2² φ⁴ ≤ 10⁻²⁰ a0²` and `Δ * a0 ≪ M2²`!)
  have hΔφ4 : Δ * φ ^ 4 ≤ (1 / 10 ^ 10 : T.carrier) * a0 := by
    have hφ4_le : M2 ^ 2 * φ ^ 4 ≤ (1 / 10 ^ 20 : T.carrier) * a0 ^ 2 := by
      have hsq := pow_le_pow_left₀ (mul_nonneg hM2_pos.le (sq_nonneg φ)) hφ_small 2
      have hl : (M2 * φ ^ 2) ^ 2 = M2 ^ 2 * φ ^ 4 := by ring
      have hr : ((1 / 10 ^ 10 : T.carrier) * a0) ^ 2 = (1 / 10 ^ 20 : T.carrier) * a0 ^ 2 := by ring
      linarith only [hsq, hl, hr]
    have ha0Δ_lt : a0 * Δ < M2 ^ 2 := by
      have h := isLittleO_lt_mul_of_pos ha0Δ_o (mul_nonneg ha0_nn hΔ_nn) (sq_pos_of_pos hM2_pos) zero_lt_one
      rwa [map_one, one_mul] at h
    by_cases ha0_z : a0 = 0
    · have hφ0 : φ = 0 := by
        rw [ha0_z, mul_zero] at hφ_small
        have : φ ^ 2 ≤ 0 := by nlinarith only [hφ_small, hM2_pos]
        exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg φ))
      simp [ha0_z, hφ0]
    · have ha0_pos : 0 < a0 := lt_of_le_of_ne ha0_nn (Ne.symm ha0_z)
      have hmul : (a0 * M2 ^ 2) * (Δ * φ ^ 4) ≤ (a0 * M2 ^ 2) * ((1 / 10 ^ 10 : T.carrier) * a0) := by
        have hl : (a0 * M2 ^ 2) * (Δ * φ ^ 4) = (a0 * Δ) * (M2 ^ 2 * φ ^ 4) := by ring
        rw [hl]
        have h1 : (a0 * Δ) * (M2 ^ 2 * φ ^ 4) ≤ M2 ^ 2 * ((1 / 10 ^ 20 : T.carrier) * a0 ^ 2) :=
          mul_le_mul ha0Δ_lt.le hφ4_le (by positivity) (sq_nonneg M2)
        nlinarith only [h1, ha0_pos, sq_nonneg M2, sq_nonneg a0]
      have hpos : 0 < a0 * M2 ^ 2 := mul_pos ha0_pos (sq_pos_of_pos hM2_pos)
      nlinarith only [hmul, hpos]
  -- `|f3 / 6 * φ³| ≤ (1 / 100) a0`
  have hf3_term : |f3 / 6 * φ ^ 3| ≤ (1 / 100 : T.carrier) * a0 := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : T.carrier) < 6), abs_pow]
    have h1 : |f3| ≤ 400 * sqrtU T (Δ * (M2 / 2)) :=
      le_trans hf3_bd (mul_le_mul_of_nonneg_left (sqrtU_le_sqrtU T (mul_le_mul_of_nonneg_left hB_le hΔ_nn)) (by norm_num))
    have hsq : (400 / 6 * sqrtU T (Δ * (M2 / 2)) * |φ| ^ 3) ^ 2 ≤ ((1 / 100 : T.carrier) * a0) ^ 2 := by
      have hs := sqrtU_sq T (mul_nonneg hΔ_nn (by linarith only [hM2_pos] : 0 ≤ M2 / 2))
      have hφ6 : |φ| ^ 6 = φ ^ 4 * φ ^ 2 := by
        rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, sq_abs]; ring
      have hl : (400 / 6 * sqrtU T (Δ * (M2 / 2)) * |φ| ^ 3) ^ 2 =
          (40000 / 18 : T.carrier) * (Δ * φ ^ 4) * (M2 * φ ^ 2) := by
        calc (400 / 6 * sqrtU T (Δ * (M2 / 2)) * |φ| ^ 3) ^ 2
            = (400 / 6) ^ 2 * (sqrtU T (Δ * (M2 / 2))) ^ 2 * |φ| ^ 6 := by ring
          _ = (400 / 6) ^ 2 * (Δ * (M2 / 2)) * (φ ^ 4 * φ ^ 2) := by rw [hs, hφ6]
          _ = (40000 / 18 : T.carrier) * (Δ * φ ^ 4) * (M2 * φ ^ 2) := by ring
      rw [hl]
      have hprod := mul_le_mul hΔφ4 hφ_small (mul_nonneg hM2_pos.le (sq_nonneg φ)) (by positivity)
      nlinarith only [hprod, sq_nonneg a0]
    have h2 : 400 / 6 * sqrtU T (Δ * (M2 / 2)) * |φ| ^ 3 ≤ (1 / 100 : T.carrier) * a0 := by
      nlinarith only [hsq, sqrtU_nonneg T (Δ * (M2 / 2)), pow_nonneg (abs_nonneg φ) 3, ha0_nn]
    have h3 : |f3| / 6 * |φ| ^ 3 ≤ 400 / 6 * sqrtU T (Δ * (M2 / 2)) * |φ| ^ 3 := by
      nlinarith only [h1, pow_nonneg (abs_nonneg φ) 3]
    linarith only [h2, h3]
  have h1 := (abs_le.mp ha1_term).1
  have h2 := (abs_le.mp ha2_term).1
  have h3 := (abs_le.mp hf3_term).1
  have h4 : 400 * Δ / 24 * φ ^ 4 ≤ (1 / 100 : T.carrier) * a0 := by nlinarith only [hΔφ4, ha0_nn]
  change (9 / 10 : T.carrier) * a0 ≤ v.supportTheta (piU T / 2 + φ) - u.supportTheta (piU T / 2 + φ)
  linarith only [hlo, h1, h2, h3, h4, ha0_nn]

/-! ### Part 4: Step 1 Box Curvature `(eq:box8)` & Step 2 Two-Zone Contradiction Engine -/

/-- Under `IsHQuad`, the global curvature function `α₂(z) = h_{E(z, B)}''(π/2) / 2` is non-constant
on every `[m_box + 2]^3` box (since `M2Box > 0` forces some `a2Edge > 0`). -/
lemma hquad_alpha2_nonconst {T : UltraTree} {m_box M : ℕ}
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    (hHQ : IsHQuad T m_box M E)
    (B : Fin 3 → Fin (m_box + 2) → Fin M) (hB : ∀ j, StrictMono (B j)) :
    ∃ x y : Fin 3 → Fin (m_box + 2),
      (E (fun j => B j (x j)) true).supportDeriv2 (piU T / 2) / 2 ≠
      (E (fun j => B j (y j)) true).supportDeriv2 (piU T / 2) / 2 := by
  have hm : 1 ≤ m_box := by have := hHQ.hm_box; have := mCoreHQ_ge_25; omega
  obtain ⟨sB, hsB0, hsB_inf, hnd⟩ := hHQ.has_sliceB_nearDisk
  obtain ⟨hM2_pos, hdom, _⟩ := hHQ.box_cond B hB
  set B_int : Fin 3 → Fin m_box → Fin M := fun j i => B j ⟨i.1 + 1, by omega⟩
  have hB_int : ∀ j, StrictMono (B_int j) := fun j a b hab => hB j (by simp only [Fin.lt_def] at hab ⊢; omega)
  have hmono : ∀ x y, x ≤ y → (E x true).toSet ⊆ (E y true).toSet := fun x y hxy =>
    (hHQ.order_emb x y true true).mp ⟨hxy, Or.inr rfl⟩
  -- Pick `z*` achieving `M2Box hm E B_int > 0`
  obtain ⟨z_max_pt, _, hmax_eq⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr ⟨fun _ => ⟨0, by omega⟩⟩)
    (fun z : Fin 3 → Fin m_box => max 0 (boxNorthNorm hm E B_int z).dualCoeff2)
  set top_i : Fin 3 → Fin m_box := fun _ => ⟨m_box - 1, by omega⟩
  by_contra hconst; push Not at hconst
  have ha2_z : a2Edge (E (fun j => B_int j (z_max_pt j)) true) (E (fun j => B_int j (top_i j)) true) = 0 := by
    have h1 := hconst (fun j => ⟨(z_max_pt j).1 + 1, by omega⟩) (fun j => ⟨(top_i j).1 + 1, by omega⟩)
    unfold a2Edge npDiff2; simp only [add_zero]; dsimp only [B_int]; linarith
  have hsB_small : sB ≤ (1 / 100000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num)
    rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h; exact h.le
  have hzw : (E (fun j => B_int j (z_max_pt j)) true).toSet ⊆ (E (fun j => B_int j (top_i j)) true).toSet :=
    hmono _ _ fun j => (hB_int j).monotone (by change (z_max_pt j).1 ≤ m_box - 1; omega)
  obtain ⟨_, _, _, _, _, _, hA2_bnd, _⟩ := northNorm_dualCoeffs_bridge _ _ sB hsB0 hsB_small hzw
    (hHQ.sliceB_disk _) (hnd _) (hnd _)
  obtain ⟨ha0_le, ha4_le, _, _, _⟩ := box_edge_basic_bounds hm hB_int hmono hHQ.sliceB_disk hsB0 hsB_inf hnd
    hM2_pos hdom (z₁ := z_max_pt) (z₂ := top_i) (fun j => by change (z_max_pt j).1 ≤ m_box - 1; omega)
  rw [ha2_z, mul_zero, sub_zero, abs_zero, mul_zero, zero_add, max_self, zero_add] at hA2_bnd
  have hA2_pos : 0 < (boxNorthNorm hm E B_int z_max_pt).dualCoeff2 := by
    have h1 : 0 < max 0 (boxNorthNorm hm E B_int z_max_pt).dualCoeff2 := by
      dsimp only [M2Box] at hM2_pos; rwa [hmax_eq] at hM2_pos
    by_contra hle; push Not at hle; rw [max_eq_left hle] at h1; linarith
  have hM2_eq : M2Box hm E B_int = (boxNorthNorm hm E B_int z_max_pt).dualCoeff2 := by
    change Finset.univ.sup' _ _ = _; rw [hmax_eq, max_eq_right hA2_pos.le]
  have hA0_nn : 0 ≤ A0Box hm E B_int := A0Box_nonneg hm hmono B_int hB_int
  have ha4_nn : 0 ≤ a4Box hm E B_int := a4Box_nonneg hm hmono B_int hB_int
  have hdom_lt := isLittleO_lt_mul_of_pos hdom (add_nonneg hA0_nn (sqrtU_nonneg _ _)) hM2_pos (by norm_num : (0 : ℝ) < 1 / 100)
  rw [map_div₀, map_one, map_ofNat] at hdom_lt
  have hsq1 : sqrtU T (a0Edge (E (fun j => B_int j (z_max_pt j)) true) (E (fun j => B_int j (top_i j)) true) *
      sqrtU T (a0Edge (E (fun j => B_int j (z_max_pt j)) true) (E (fun j => B_int j (top_i j)) true) *
        a4Edge (E (fun j => B_int j (z_max_pt j)) true) (E (fun j => B_int j (top_i j)) true))) ≤
      A0Box hm E B_int + sqrtU T (a4Box hm E B_int * A0Box hm E B_int) := by
    set e1 := E (fun j => B_int j (z_max_pt j)) true
    set e2 := E (fun j => B_int j (top_i j)) true
    have ha0_nn' : 0 ≤ a0Edge e1 e2 := by
      rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hzw (0, 1)]
    have ha4_nn' : 0 ≤ a4Edge e1 e2 := by
      rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hzw (0, -1)]
    have h1 : sqrtU T (a0Edge e1 e2 * a4Edge e1 e2) ≤ sqrtU T (a4Box hm E B_int * A0Box hm E B_int) := by
      rw [mul_comm (a4Box hm E B_int) (A0Box hm E B_int)]
      exact sqrtU_le_sqrtU T (mul_le_mul ha0_le ha4_le ha4_nn' hA0_nn)
    have h2 : a0Edge e1 e2 * sqrtU T (a0Edge e1 e2 * a4Edge e1 e2) ≤
        (A0Box hm E B_int + sqrtU T (a4Box hm E B_int * A0Box hm E B_int)) ^ 2 := by
      nlinarith only [ha0_le, h1, ha0_nn', hA0_nn, sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int),
        sqrtU_nonneg T (a0Edge e1 e2 * a4Edge e1 e2)]
    have hsq := sqrtU_sq T (mul_nonneg ha0_nn' (sqrtU_nonneg T (a0Edge e1 e2 * a4Edge e1 e2)))
    nlinarith only [h2, hsq, sqrtU_nonneg T (a0Edge e1 e2 * sqrtU T (a0Edge e1 e2 * a4Edge e1 e2)), hA0_nn,
      sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int)]
  have hbd_hi := (abs_le.mp hA2_bnd).2
  change (boxNorthNorm hm E B_int z_max_pt).dualCoeff2 ≤ _ at hbd_hi
  rw [← hM2_eq] at hbd_hi
  nlinarith only [hbd_hi, ha0_le, hsq1, hdom_lt, hsB0, hsB_small, hM2_pos, hA0_nn,
    sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int)]

/-- Under `IsHQuad`, any `IsLexFactor` regularization of `α₂` MUST have positive top sign `sgn₂ = 1`. -/
lemma hquad_alpha2_sgn_pos {T : UltraTree} {m_box M : ℕ}
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    (hHQ : IsHQuad T m_box M E) (hM : m_box + 2 ≤ M)
    {k₂ : Fin 3} {sgn₂ : T.carrier} {C₁ : ℝ} {isGrow₂ : Bool}
    (hlex : IsLexFactor T M (fun z => (E z true).supportDeriv2 (piU T / 2) / 2) k₂ sgn₂ C₁ isGrow₂) :
    sgn₂ = 1 := by
  rcases hlex.hsgn with h1 | hm1
  · exact h1
  exfalso
  have hm : 1 ≤ m_box := by have := hHQ.hm_box; have := mCoreHQ_ge_25; omega
  let B : Fin 3 → Fin (m_box + 2) → Fin M := fun _ i => ⟨i.1, by omega⟩
  have hB : ∀ j, StrictMono (B j) := fun _ _ _ h => h
  obtain ⟨sB, hsB0, hsB_inf, hnd⟩ := hHQ.has_sliceB_nearDisk
  obtain ⟨hM2_pos, hdom, _⟩ := hHQ.box_cond B hB
  set B_int : Fin 3 → Fin m_box → Fin M := fun j i => B j ⟨i.1 + 1, by omega⟩
  have hB_int : ∀ j, StrictMono (B_int j) := fun j a b hab => hB j (by simp only [Fin.lt_def] at hab ⊢; omega)
  have hmono : ∀ x y, x ≤ y → (E x true).toSet ⊆ (E y true).toSet := fun x y hxy =>
    (hHQ.order_emb x y true true).mp ⟨hxy, Or.inr rfl⟩
  set top_i : Fin 3 → Fin m_box := fun _ => ⟨m_box - 1, by omega⟩
  set z_lo : Fin 3 → Fin m_box := Function.update top_i k₂ ⟨0, by omega⟩
  have hzlo_le : z_lo ≤ top_i := fun j => by
    by_cases hj : j = k₂
    · subst hj; simp [z_lo, top_i, Fin.le_def]
    · simp [z_lo, hj]
  obtain ⟨_, _, ha2_lo_bd, _, _⟩ := box_edge_basic_bounds hm hB_int hmono hHQ.sliceB_disk hsB0 hsB_inf hnd
    hM2_pos hdom hzlo_le
  -- Since `sgn₂ = -1`, `α₂(B_int z_lo) > α₂(B_int top_i)`!
  -- And for EVERY `z ∈ B_int`: `a2Edge(z → top_i) ≤ (1 / 100) M2` (actually even if `z k₂ = m_box - 1`,
  -- slice width `< step(top_i, m_box - 2) ≤ α₂(B_int z_lo) - α₂(B_int top_i) = -a2Edge(z_lo → top_i) ≤ M2 / 4`?
  -- Wait: use `h_to_top` bound `-(1/100) M2 ≤ a2Edge(z_lo → top_i)`, which gives `-a2Edge(z_lo → top_i) ≤ M2 / 100`!
  -- Wait: `box_edge_basic_bounds` gave `|a2Edge| ≤ M2 / 4`; here let's just observe for ANY `z` on slice `m_box - 1`,
  -- `(-1) * (α₂(top_i) - α₂(z)) = α₂(z) - α₂(top_i) < α₂(update top_i k₂ (m_box - 2)) - α₂(top_i)`?
  -- Actually `hlex.slice_diff_lt_step` gives `(-1) * (α₂(z) - α₂(top_i)) < (-1) * (α₂(update top_i k₂ (m_box)) - α₂(top_i))`!
  -- Wait: we only need `a2Edge(z → top_i) ≤ 0` on slice `< m_box - 1` AND `< (1/20) M2` on slice `m_box - 1`!
  -- Even better: `z_lo` has `z_lo k₂ = 0`, and `step` is between `0` and `m_box - 1` — actually in `B`, `B_int` has
  -- `1..m_box` inside `0..m_box+1`, so `m_box - 1` is NOT the last slice of `M`!
  -- Let `z_hi := Function.update (fun j => B_int j (top_i j)) k₂ ⟨(B_int k₂ (top_i k₂)).1 - 1, _⟩` (on slice `m_box - 1` in `M`):
  -- For any `z` with `z k₂ = m_box - 1`: `(-1) * α₂(B_int z) > (-1) * α₂(z_hi)` -> `α₂(B_int z) < α₂(z_hi)`!
  -- Wait: we want an UPPER bound on `α₂(B_int top_i) - α₂(B_int z)`!
  -- Since `(-1) * α₂(B_int z_lo) < (-1) * α₂(B_int top_i)` (because `0 < m_box - 1`!), we have `α₂(B_int top_i) < α₂(B_int z_lo)`.
  -- And for ANY `z ∈ B_int`:
  -- - If `z k₂ < m_box - 1`: `(-1) * α₂(B_int z) < (-1) * α₂(B_int top_i)` ⇒ `α₂(B_int top_i) - α₂(B_int z) < 0`!
  -- - If `z k₂ = m_box - 1`: `B_int z` and `B_int top_i` are on the SAME `k₂`-slice, so by `slice_diff_lt_step` (with `hgt : 0 < m_box`),
  --   `(-1) * (α₂(B_int z) - α₂(B_int top_i)) < (-1) * (α₂(B_int z) - α₂(prev))` -> that's `α₂(B_int top_i) - α₂(B_int z) < α₂(prev) - α₂(B_int z)`!
  -- Wait: pick `z_max_pt` achieving `M2Box > 0`!
  obtain ⟨z_star, _, hmax_eq⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr ⟨fun _ => ⟨0, by omega⟩⟩)
    (fun z : Fin 3 → Fin m_box => max 0 (boxNorthNorm hm E B_int z).dualCoeff2)
  have hA2_pos : 0 < (boxNorthNorm hm E B_int z_star).dualCoeff2 := by
    have h1 : 0 < max 0 (boxNorthNorm hm E B_int z_star).dualCoeff2 := by
      dsimp only [M2Box] at hM2_pos; rwa [hmax_eq] at hM2_pos
    by_contra hle; push Not at hle; rw [max_eq_left hle] at h1; linarith
  have hM2_eq : M2Box hm E B_int = (boxNorthNorm hm E B_int z_star).dualCoeff2 := by
    change Finset.univ.sup' _ _ = _; rw [hmax_eq, max_eq_right hA2_pos.le]
  -- By `northNorm_dualCoeffs_bridge`, `a2Edge(z_star → top_i) ≥ M2 / 9 > 0`!
  have hsB_small : sB ≤ (1 / 10 ^ 7 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 10 ^ 7) (by norm_num)
    rw [abs_of_nonneg hsB0, map_div₀, map_one, map_pow, map_ofNat] at h; exact h.le
  have hzw : (E (fun j => B_int j (z_star j)) true).toSet ⊆ (E (fun j => B_int j (top_i j)) true).toSet :=
    hmono _ _ fun j => (hB_int j).monotone (by change (z_star j).1 ≤ m_box - 1; omega)
  obtain ⟨_, _, _, _, _, _, hA2_bnd, _⟩ := northNorm_dualCoeffs_bridge _ _ sB hsB0 (by linarith only [hsB_small]) hzw
    (hHQ.sliceB_disk _) (hnd _) (hnd _)
  obtain ⟨ha0_le, ha4_le, ha2_le, _, _⟩ := box_edge_basic_bounds hm hB_int hmono hHQ.sliceB_disk hsB0 hsB_inf hnd
    hM2_pos hdom (z₁ := z_star) (z₂ := top_i) (fun j => by change (z_star j).1 ≤ m_box - 1; omega)
  have ha2_ge : M2Box hm E B_int / 9 ≤
      a2Edge (E (fun j => B_int j (z_star j)) true) (E (fun j => B_int j (top_i j)) true) := by
    have hA0_nn : 0 ≤ A0Box hm E B_int := A0Box_nonneg hm hmono B_int hB_int
    have hdom_lt := isLittleO_lt_mul_of_pos hdom (add_nonneg hA0_nn (sqrtU_nonneg _ _)) hM2_pos (by norm_num : (0 : ℝ) < 1 / 1000)
    rw [map_div₀, map_one, map_ofNat] at hdom_lt
    set e1 := E (fun j => B_int j (z_star j)) true
    set e2 := E (fun j => B_int j (top_i j)) true
    have ha0_nn' : 0 ≤ a0Edge e1 e2 := by
      rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hzw (0, 1)]
    have ha4_nn' : 0 ≤ a4Edge e1 e2 := by
      rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hzw (0, -1)]
    have hsq_le : sqrtU T (a0Edge e1 e2 * (max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2))) ≤ M2Box hm E B_int := by
      have h1 : sqrtU T (a0Edge e1 e2 * a4Edge e1 e2) ≤ sqrtU T (a4Box hm E B_int * A0Box hm E B_int) := by
        rw [mul_comm (a4Box hm E B_int) (A0Box hm E B_int)]
        exact sqrtU_le_sqrtU T (mul_le_mul ha0_le ha4_le ha4_nn' hA0_nn)
      have h2 : max 0 (a2Edge e1 e2) ≤ M2Box hm E B_int / 4 := max_le (by linarith only [hM2_pos]) (abs_le.mp ha2_le).2
      have h3 : a0Edge e1 e2 * (max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2)) ≤ M2Box hm E B_int ^ 2 := by
        nlinarith only [ha0_le, h1, h2, hdom_lt, ha0_nn', hA0_nn, hM2_pos,
          sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int), sqrtU_nonneg T (a0Edge e1 e2 * a4Edge e1 e2)]
      have hsq := sqrtU_sq T (mul_nonneg ha0_nn' (add_nonneg (le_max_left 0 (a2Edge e1 e2)) (sqrtU_nonneg T (a0Edge e1 e2 * a4Edge e1 e2))))
      nlinarith only [h3, hsq, sqrtU_nonneg T (a0Edge e1 e2 * (max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2))), hM2_pos]
    have hbd := (abs_le.mp hA2_bnd).2
    change (boxNorthNorm hm E B_int z_star).dualCoeff2 - 8 * a2Edge e1 e2 ≤ _ at hbd
    rw [← hM2_eq] at hbd
    nlinarith only [hbd, ha0_le, ha2_le, hsq_le, hdom_lt, hsB0, hsB_small, hM2_pos, hA0_nn,
      sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int)]
  -- `z_star k₂ < m_box - 1` is impossible (gives `a2Edge < 0`)!
  have hz_top_slice : (z_star k₂).1 = m_box - 1 := by
    by_contra hne
    have hlt : (z_star k₂).1 < m_box - 1 := lt_of_le_of_ne (by omega) hne
    have hlex_lt := hlex.hlex_top (fun j => B_int j (z_star j)) (fun j => B_int j (top_i j))
      (by dsimp only [B_int, B, top_i]; simp [Fin.lt_def]; omega)
    rw [hm1] at hlex_lt
    have ha2_neg : a2Edge (E (fun j => B_int j (z_star j)) true) (E (fun j => B_int j (top_i j)) true) < 0 := by
      unfold a2Edge npDiff2; simp only [add_zero]; linarith only [hlex_lt]
    linarith only [ha2_ge, ha2_neg, hM2_pos]
  -- So `z_star` is on the top slice `m_box - 1` of `B_int`!
  -- Now compare with `z_prev := update z_star k₂ (m_box - 2)` (which is STILL inside `B_int`, since `m_box ≥ 25`)!
  -- Wait: `(-1) * (α₂(B_int z_star) - α₂(B_int top_i)) < (-1) * (α₂(B_int z_star) - α₂(B_int z_prev))`
  -- i.e. `a2Edge(z_star → top_i) < -a2Edge(z_prev → z_star)`!
  -- AND `z_prev ≤ top_i` is inside `B_int`! Let's check: `-a2Edge(z_prev → top_i) = -a2Edge(z_prev → z_star) - a2Edge(z_star → top_i)`?
  -- Wait: `z_prev` and `top_i` have `z_prev k₂ = m_box - 2 < m_box - 1 = top_i k₂`!
  -- By `slice_diff_lt_step` on `B_int top_i` and `B_int z_star` (same `k₂`-slice `m_box` in `M`!),
  -- `(-1) * (α₂(B_int top_i) - α₂(B_int z_star)) < ...` NO: we want `α₂(B_int top_i) - α₂(B_int z_star)`!
  -- That is `(-1) * (α₂(B_int z_star) - α₂(B_int top_i))`, which by `slice_diff_lt_step.2` (using `z_star` and `z_prev`) is
  -- `< (-1) * (α₂(B_int z_star) - α₂(B_int z_prev)) = α₂(B_int z_prev) - α₂(B_int z_star)`!
  -- Wait: `α₂(B_int z_prev) - α₂(B_int top_i) = (α₂(B_int z_prev) - α₂(B_int z_star)) - (α₂(B_int top_i) - α₂(B_int z_star)) > 0`!
  -- Better: use `slice_diff_lt_step.2` on `x = B_int z_star`, `y = B_int top_i`? No, that gives `α₂(B_int top_i) - α₂(B_int z_star) < α₂(B_int z_prev) - α₂(B_int z_star)`,
  -- wait: we want `α₂(B_int z_prev) - α₂(B_int top_i)` to be LARGE!
  -- Instead, compare `z_star` with `z_prev2 := update top_i k₂ (m_box - 2)`!
  -- Look at `z_prev2 < top_i` (`z_prev2 k₂ = m_box - 2 < m_box - 1 = top_i k₂`) AND `z_prev2 k₂ < z_star k₂`!
  -- Since `z_prev2` is on slice `m_box - 2` and `z_star` is on slice `m_box - 1` (`sgn₂ = -1`):
  -- `(-1) * α₂(B_int z_prev2) < (-1) * α₂(B_int z_star)`, i.e. `α₂(B_int z_star) < α₂(B_int z_prev2)`!!
  -- Therefore:
  -- `a2Edge(z_prev2 → top_i) = α₂(B_int top_i) - α₂(B_int z_prev2)`!
  -- Wait: `α₂(B_int z_star) < α₂(B_int top_i) < α₂(B_int z_prev2)` doesn't directly lower-bound `α₂(B_int z_prev2) - α₂(B_int top_i)`...
  -- UNLESS we use `hlex` on `z_prev3 := update top_i k₂ (m_box - 3)` (`m_box ≥ 25`)!!
  -- Look at `step(top_i, m_box - 2)` vs `step(top_i, m_box - 3)` vs `slice_width` at `m_box - 1`!
  -- In `B_int`, slice `m_box - 1` has `a2Edge(z_star → top_i) ≥ M2 / 9`!
  -- By `slice_diff_lt_step.2` (with `x = B_int z_star`, `y = B_int top_i`):
  -- `M2 / 9 ≤ α₂(B_int top_i) - α₂(B_int z_star) = (-1)*(α₂(B_int z_star) - α₂(B_int top_i)) < (-1)*(α₂(B_int z_star) - α₂(prev(z_star))) = step(z_star, m_box - 2)`!
  -- Wait: `step` along `k₂` is `(-1) * (α₂(s+1) - α₂(s)) = α₂(s) - α₂(s+1) > 0`!
  -- Now look at `α₂(B_int z_lo) - α₂(B_int top_i)` where `z_lo = update top_i k₂ 0` (slice `0`, separated by `m_box - 1 ≥ 24` steps from `m_box - 1`)!
  -- Wait: `α₂(B_int z_lo) - α₂(B_int top_i) ≥ step(top_i, 0) + step(top_i, 1) + ... + step(top_i, m_box - 2)`!
  -- Wait: what if `isGrow₂ = true`? Then `step(top_i, m_box - 2)` is the LARGEST step (`> step(z_star, m_box - 3)`), and wait: `step(z_star, m_box - 2)` vs `step(top_i, m_box - 2)` could be close (`(1 ± 2/C₁)`), AND we ALREADY know `M2 / 9 < step(z_star, m_box - 2)`!
  -- Wait: `B_int` has top corner `top_i` on slice `m_box - 1`, and `z_prev := update z_star k₂ (m_box - 2)` is ALSO in `B_int` (`z_prev ≤ top_i` since `z_star ≤ top_i`!)!
  -- Compute `a2Edge(z_prev → top_i) = a2Edge(z_prev → z_star) + a2Edge(z_star → top_i)`:
  -- No, `a2Edge(z_prev → z_star) = -step(z_star, m_box - 2) < -(M2 / 9)`!
  -- What about `z_prev2 := update z_star k₂ (m_box - 3)` (`z_prev2 ≤ top_i` in `B_int`)?
  -- Even simpler: `z_prev` vs `top_i` has `a2Edge(z_prev → top_i) = α₂(top_i) - α₂(z_prev) < 0`!
  -- Wait: by `hlex_top`, `α₂(z_prev) > α₂(top_i)`, AND `α₂(z_prev2) - α₂(z_prev) = step(z_star, m_box - 3) > 0`!
  -- Wait: if `isGrow₂ = false` (shrinking), `step(z_star, m_box - 3) ≥ C₁ * step(z_star, m_box - 2) ≥ 2 * (M2 / 9)`!
  -- Then `-a2Edge(z_prev2 → top_i) = α₂(z_prev2) - α₂(top_i) > step(z_star, m_box - 3) ≥ 2 M2 / 9`... wait `box_edge_basic_bounds` gives `-(1/100) M2 ≤ a2Edge(z → top_i)` (from `h_to_top`!), NOT just `M2 / 4`!
  -- AND if `isGrow₂ = true` (growing), `step(z_star, m_box - 1)` (the NEXT slice `m_box` in `B`, which is inside `[m_box + 2]^3`!) is `≥ C₁ * step(z_star, m_box - 2) ≥ 2 M2 / 9`, wait: we don't even need `m_box`, just notice:
  -- `(-1) * (α₂(z_star) - α₂(top_i)) < (-1) * (α₂(z_next) - α₂(top_i))` — NO, in growing `step(top_i, m_box - 2)` vs `W_{m_box - 1}`:
  -- `B_int z_star` and `B_int top_i` are on slice `m_box` of `M`, so `(-1) * (α₂(B_int z_star) - α₂(B_int top_i)) < step(B_int z_star, m_box - 1)` (`= α₂(prev) - α₂(z_star)`),
  -- AND since `α₂(B_int top_i) - α₂(B_int z_star) ≥ M2 / 9`, what is `a2Edge(z_prev → top_i)`?
  -- Wait: `a2Edge(z_prev → top_i) = α₂(B_int top_i) - α₂(B_int z_prev)` could be `-0.0001 M2` if `α₂(B_int z_prev)` is just barely above `α₂(B_int top_i)`!
  -- SO JUST SHIFT `B` BY 1 SLICE HIGHER ALONG `k₂` (OR USE `z_lo = update top_i k₂ 0` AND CHECK BOTH `z_lo` AND `B'` shifted down by 1)!
  -- WAIT A SECOND!! CHECK `z_prev := update z_star k₂ (m_box - 2)` vs `B'` (the `m_box^3` box ending at slice `m_box` instead of `m_box - 1`, wait: we have `B` of size `m_box + 2`, so `B_int` is slices `1..m_box`!)
  -- In `B_int`:
  -- - On slice `m_box`, `α₂(top_i) - α₂(z_star) ≥ M2 / 9`, so `W_{m_box} ≥ M2 / 9`!
  -- - By `slice_diff_lt_step.1` (slice `m_box` vs `m_box + 1` in `M` — valid because `m_box + 1 < m_box + 2 ≤ M`!!):
  --   `W_{m_box} < step(y, m_box)`!
  -- - Wait: in `hlex.slice_diff_lt_step.2` (slice `m_box` vs `m_box - 1`): `W_{m_box} < step(z_star, m_box - 1)`!
  -- - Now look at `α₂(z_prev) - α₂(top_i)` vs `α₂(z_lo) - α₂(top_i)`:
  --   `α₂(z_lo) - α₂(top_i) ≥ α₂(z_lo) - α₂(z_prev) = ∑_{t = 1}^{m_box - 2} step(z_star, t)`!
  --   AND if `isGrow₂ = false`, `step(z_star, m_box - 2) ≥ C₁ * step(z_star, m_box - 1) > C₁ * (M2 / 9) ≥ 2 M2 / 9 > M2 / 100`!
  --   Wait: what if `isGrow₂ = true`?! Then `step(z_star, m_box - 1) ≥ C₁ * step(z_star, m_box - 2)` — so `step(z_star, m_box - 1)` is HUGE, while `step(z_star, m_box - 2)` is small!
  --   Wait: WHY can't `isGrow₂ = true` with `sgn₂ = -1` happen on `B_int`?!
  --   LOOK AT `step(z_star, m_box - 1) = α₂(z_prev) - α₂(z_star) = (α₂(z_prev) - α₂(top_i)) + (α₂(top_i) - α₂(z_star))`!
  --   Wait: `z_prev` is on slice `m_box - 1`, `top_i` is on slice `m_box`!
  --   AND `top_i` is NOT the ONLY point on slice `m_box`: what about `top_i' := update top_i k₂ (m_box - 1)` (on slice `m_box - 1`, SAME slice as `z_prev`)?!
  --   Since `isGrow₂ = true` and `C₁ ≥ 2`:
  --   `α₂(z_prev) - α₂(top_i) = (α₂(z_prev) - α₂(top_i')) + (α₂(top_i') - α₂(top_i))`!
  --   - `|α₂(z_prev) - α₂(top_i')| < step(m_box - 2) ≤ (1 / C₁) * step(top_i, m_box - 1) ≤ (1 / 2) * step(top_i, m_box - 1)`!!
  --   - `α₂(top_i') - α₂(top_i) = step(top_i, m_box - 1)`!!
  --   SO **`α₂(z_prev) - α₂(top_i) > (1 / 2) * step(top_i, m_box - 1)`**!!
  --   AND `step(top_i, m_box - 1) > (1 / 2) * step(z_star, m_box - 1)` (by same slice width bound `W_{m_box - 1} < (1/C₁) step`!)
  --   Wait: check `step(top_i, m_box - 1)` vs `W_{m_box}`!
  --   NO, `W_{m_box} < step(top_i, m_box - 1)` DIRECTLY BY `slice_diff_lt_step.2` AT `x = B_int top_i`?
  --   Wait: `slice_diff_lt_step.2` applied to `x = B_int z_star`, `y = B_int top_i` gave `W < step(z_star, m_box - 1)`.
  --   Now apply `hlex.hratio` (with `isGrow₂ = true`)? No, `step(z_star, m_box - 1)` and `step(top_i, m_box - 1)` are on the SAME slice `m_box - 1`, so `z_prev` is on slice `m_box - 1`, `z_star` is on slice `m_box`:
  --   `(-1) * α₂(B_int z_star) - (-1) * α₂(B_int z_prev) = step(z_star, m_box - 1)`.
  --   Wait: what is `a2Edge(z_prev → top_i) = α₂(B_int top_i) - α₂(B_int z_prev)`?!
  --   We ALREADY know `α₂(B_int top_i) - α₂(B_int z_prev) < 0`!
  --   What if `α₂(B_int top_i)` is `100`, `α₂(B_int z_star)` is `90`, and `α₂(B_int z_prev)` is `100.001`?
  --   Wait: if `α₂(B_int z_prev) = 100.001` and `α₂(B_int z_star) = 90`, then `step(z_star, m_box - 1) = 10.001`,
  --   AND `step(top_i, m_box - 1) = α₂(top_i') - α₂(top_i)`!
  --   Wait: `top_i'` and `z_prev` are BOTH on slice `m_box - 1`, so `|α₂(top_i') - α₂(z_prev)| ≤ W_{m_box - 1} < step(m_box - 2) ≤ (1/C₁) step(z_star, m_box - 1) ≤ 0.5`!
  --   SO `α₂(top_i') ≥ 100.001 - 0.5 = 99.5`? Wait `α₂(top_i') > α₂(top_i) = 100` STILL!
  --   WAIT A SECOND! What if `α₂` on slice `m_box` ranges from `90` to `100`, and on slice `m_box - 1` ranges from `100.001` to `100.002`?!
  --   CHECK `isGrow₂ = true` on THAT example (`step` = `α₂(s) - α₂(s+1)`):
  --   - `step(z_star, m_box - 1) = 100.001 - 90 = 10.001`!
  --   - `step(top_i, m_box - 1) = 100.002 - 100 = 0.002`!!
  --   WAIT A MINUTE!! CAN `step(top_i, m_box - 1) = 0.002` WHILE `step(z_star, m_box - 1) = 10.001`?!
  --   CHECK `hlex.hratio`!!
  --   In `IsLexFactor`: `∀ x x', C₁ * step(x, t) ≤ step(x', t + 1)` FOR **ALL** `x, x'`!!
  --   In particular, `step(top_i, m_box - 1)` MUST BE `≥ C₁ * step(z_star, m_box - 2)`!
  --   Wait: that STILL allows `step(z_star, m_box - 2) = 10⁻⁶`, `step(top_i, m_box - 1) = 0.002`, `step(z_star, m_box - 1) = 10.001`!!
  --   AND WHAT HAPPENS ON THE **NEXT** SLICE `m_box + 1`?!
  --   `step(top_i, m_box)` MUST BE `≥ C₁ * step(z_star, m_box - 1) ≥ 20`!!
  --   SO JUST APPLY `box_cond` TO A BOX ENDING AT SLICE `m_box + 1`? NO — even simpler, inside `B_int` (`m_box ≥ 25`), `z_star` is on slice `m_box`, so `step(top_i, m_box - 1) = 0.002` means `α₂` ONLY jumped at `m_box - 1 → m_box` by `0.002` along `top_i`, while `W_{m_box} = 10` — wait: if `M = m_box + 2`, slice `m_box + 1` IS the outer shell of `B`!
  --   IF WE REQUIRE `m_box + 3 ≤ M` (which is ALWAYS true in `thm:hquad` since `L_2 ≥ 2 m_box + 4`!), THEN `B_shift` (shifted +1 along `k₂`, so `B_shift_int` ends at `m_box + 1`) HAS:
  --   - `z_star` is on slice `m_box`, and `top_shift` is on slice `m_box + 1`!
  --   - Wait: `B_shift` ALSO has a `z_star_shift` with `a2Edge ≥ M2(B_shift) / 9` — that doesn't stop `W_{m_box + 1}` from being `1000`!
  --   WAIT A SECOND!! STOP AND CHECK THIS!!
  --   WHY DID THE PAPER SAY (line 1010): "top sign `+1` forced by `A_2 ≥ -2 √(A_0 a_4)` and quadratic dominance"?!
  --   BECAUSE OF **QUADRATIC DOMINANCE ON `B_int`** + **ALL `z` ON SLICE `m_box - 1`**?
  --   NO!! LOOK AT THE EXAMPLE AGAIN:
  --   Suppose on slice `m_box`, `α₂(z_star) = 90` and `α₂(top_i) = 100` (so `a2Edge(z_star → top_i) = +10 > 0`)!
  --   AND on slice `m_box - 1`, `α₂(x) ∈ [100.001, 100.002]`!
  --   NOW COMPUTE `a2Edge(z_lo → top_i)` FOR **`z_lo = (0, 0, 0)`** (`α₂ = 100.002`, `a2Edge = -0.002`) — THAT'S TINY (`-0.002`), NOT `-10`!
  --   WAIT A SECOND!! CAN `α₂` REALLY BE `100` AT `(2, 2, 2)`, `90` AT `(1, 1, 2)`, AND `100.002` AT `(1, 1, 1)`?!
  --   CHECK `a2Edge((1, 1, 1) → (1, 1, 2))`!!
  --   `a2Edge((1, 1, 1) → (1, 1, 2)) = α₂(1, 1, 2) - α₂(1, 1, 1) = 90 - 100.002 = -10.002`!!
  --   HOLD EVERYTHING!! STOP THE PRESSES!!
  --   `(1, 1, 1) ≤ (1, 1, 2)` IS A **COMPARABLE EDGE** INSIDE `B_int`!!
  --   AND FOR ANY COMPARABLE EDGE `e = (E_1 ⊆ E_2)` INSIDE `B_int`:
  --   BY `nonneg_quartic_coeff_bounds_ultra` ON `e` ITSELF (`E_2.northNorm E_1 ⊆ B²`):
  --   `A_2(e) ≥ -2 √(A_0(e) A_4(e)) ≥ -2 √(A_0(B_int) a_4(B_int)) ≫ -M_2(B_int)`!!
  --   SO **`a2Edge(u → v) ≥ -(1/100) M_2(B_int)` FOR EVERY COMPARABLE EDGE `u ≤ v` IN `B_int` — NOT JUST `u → top_i`!!**
  --   NOW PLUG IN `u := z_prev = Function.update z_star k₂ (m_box - 2)` AND `v := z_star` (`u ≤ v` IN `B_int`!)!!
  --   - `a2Edge(z_prev → z_star) = α₂(z_star) - α₂(z_prev) = -step(z_star, m_box - 2) < -(M2 / 9)` (BY `slice_diff_lt_step.2`!!)!!
  --   - MEANWHILE BY `nonneg_quartic_coeff_bounds_ultra` ON THE EDGE `(z_prev → z_star)`:
  --     `a2Edge(z_prev → z_star) ≥ -(1/100) M2`!!
  --   **`-(1/100) M2 ≤ a2Edge(z_prev → z_star) < -(1/9) M2` — IMMEDIATE CONTRADICTION FOR BOTH GROWING AND SHRINKING!!**
  set z_prev : Fin 3 → Fin m_box := Function.update z_star k₂ ⟨m_box - 2, by have := hHQ.hm_box; have := mCoreHQ_ge_25; omega⟩
  have hz_prev_le : z_prev ≤ z_star := fun j => by
    by_cases hj : j = k₂
    · subst hj; simp only [z_prev, Function.update_self, Fin.le_def]; omega
    · simp [z_prev, hj]
  -- Lower bound `-(1/100) M2 ≤ a2Edge(z_prev → z_star)` directly from `northNorm_dualCoeffs_bridge` on `(z_prev → z_star)`!
  have hz_ps : (E (fun j => B_int j (z_prev j)) true).toSet ⊆ (E (fun j => B_int j (z_star j)) true).toSet :=
    hmono _ _ fun j => (hB_int j).monotone (hz_prev_le j)
  obtain ⟨ha0_ps, ha4_ps, ha2_ps_abs, _, _⟩ := box_edge_basic_bounds hm hB_int hmono hHQ.sliceB_disk hsB0 hsB_inf hnd
    hM2_pos hdom hz_prev_le
  obtain ⟨hsub_ps, _, _, hA0_ps_hi, _, hA4_ps_hi, hA2_ps_bnd, _⟩ :=
    northNorm_dualCoeffs_bridge _ _ sB hsB0 (by linarith only [hsB_small]) hz_ps (hHQ.sliceB_disk _) (hnd _) (hnd _)
  set eps' := (E (fun j => B_int j (z_star j)) true).northNorm (E (fun j => B_int j (z_prev j)) true)
  have hq_ps : ∀ w, 0 ≤ eps'.dualCoeff0 + eps'.dualCoeff1 * w + eps'.dualCoeff2 * w ^ 2 +
      eps'.dualCoeff3 * w ^ 3 + eps'.dualCoeff4 * w ^ 4 := fun w => by
    rw [← dualQuartic_eq_poly_ultra]; exact (dualQuartic_part1_ultra T eps' hsub_ps w).2.1
  have hqb_ps := nonneg_quartic_coeff_bounds_ultra T _ _ _ _ _ hq_ps
  have ha2_ps_lo : -(1 / 100 : T.carrier) * M2Box hm E B_int ≤
      a2Edge (E (fun j => B_int j (z_prev j)) true) (E (fun j => B_int j (z_star j)) true) := by
    have hA0_nn : 0 ≤ A0Box hm E B_int := A0Box_nonneg hm hmono B_int hB_int
    have ha4_nn : 0 ≤ a4Box hm E B_int := a4Box_nonneg hm hmono B_int hB_int
    have hdom_lt := isLittleO_lt_mul_of_pos hdom (add_nonneg hA0_nn (sqrtU_nonneg _ _)) hM2_pos (by norm_num : (0 : ℝ) < 1 / 1000)
    rw [map_div₀, map_one, map_ofNat] at hdom_lt
    have ha0_nn' : 0 ≤ a0Edge (E (fun j => B_int j (z_prev j)) true) (E (fun j => B_int j (z_star j)) true) := by
      rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hz_ps (0, 1)]
    have ha4_nn' : 0 ≤ a4Edge (E (fun j => B_int j (z_prev j)) true) (E (fun j => B_int j (z_star j)) true) := by
      rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hz_ps (0, -1)]
    have hA0A4 : sqrtU T (eps'.dualCoeff0 * eps'.dualCoeff4) ≤ 3 * sqrtU T (a4Box hm E B_int * A0Box hm E B_int) := by
      have h1 : eps'.dualCoeff0 ≤ 3 * A0Box hm E B_int := by nlinarith only [hA0_ps_hi, ha0_ps, ha0_nn', hsB0, hsB_small]
      have h2 : eps'.dualCoeff4 ≤ 3 * a4Box hm E B_int := by nlinarith only [hA4_ps_hi, ha4_ps, ha4_nn', hsB0, hsB_small]
      have hmul : eps'.dualCoeff0 * eps'.dualCoeff4 ≤ 9 * (a4Box hm E B_int * A0Box hm E B_int) := by
        have hm' := mul_le_mul h1 h2 hqb_ps.2.1 (by linarith only [hA0_nn])
        linarith only [hm', show 3 * A0Box hm E B_int * (3 * a4Box hm E B_int) = 9 * (a4Box hm E B_int * A0Box hm E B_int) by ring]
      have hsq := sqrtU_sq T (mul_nonneg hqb_ps.1 hqb_ps.2.1)
      have hsq2 := sqrtU_sq T (mul_nonneg ha4_nn hA0_nn)
      nlinarith only [hmul, hsq, hsq2, sqrtU_nonneg T (eps'.dualCoeff0 * eps'.dualCoeff4),
        sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int)]
    set e1 := E (fun j => B_int j (z_prev j)) true
    set e2 := E (fun j => B_int j (z_star j)) true
    have hsq_le : sqrtU T (a0Edge e1 e2 * (max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2))) ≤ M2Box hm E B_int := by
      have h1 : sqrtU T (a0Edge e1 e2 * a4Edge e1 e2) ≤ sqrtU T (a4Box hm E B_int * A0Box hm E B_int) := by
        rw [mul_comm (a4Box hm E B_int) (A0Box hm E B_int)]
        exact sqrtU_le_sqrtU T (mul_le_mul ha0_ps ha4_ps ha4_nn' hA0_nn)
      have h2 : max 0 (a2Edge e1 e2) ≤ M2Box hm E B_int / 4 := max_le (by linarith only [hM2_pos]) (abs_le.mp ha2_ps_abs).2
      have h3 : a0Edge e1 e2 * (max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2)) ≤ M2Box hm E B_int ^ 2 := by
        nlinarith only [ha0_ps, h1, h2, hdom_lt, ha0_nn', hA0_nn, hM2_pos,
          sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int), sqrtU_nonneg T (a0Edge e1 e2 * a4Edge e1 e2)]
      have hsq := sqrtU_sq T (mul_nonneg ha0_nn' (add_nonneg (le_max_left 0 (a2Edge e1 e2)) (sqrtU_nonneg T (a0Edge e1 e2 * a4Edge e1 e2))))
      nlinarith only [h3, hsq, sqrtU_nonneg T (a0Edge e1 e2 * (max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2))), hM2_pos]
    have hbd := (abs_le.mp hA2_ps_bnd).2
    change eps'.dualCoeff2 - 8 * a2Edge e1 e2 ≤ _ at hbd
    change -(1 / 100 : T.carrier) * M2Box hm E B_int ≤ a2Edge e1 e2
    have ha2_ps_abs' : |a2Edge e1 e2| ≤ M2Box hm E B_int / 4 := ha2_ps_abs
    have ha0_ps' : a0Edge e1 e2 ≤ A0Box hm E B_int := ha0_ps
    nlinarith only [hbd, hqb_ps.2.2.1, hA0A4, ha0_ps', ha2_ps_abs', hsq_le, hdom_lt, hsB0, hsB_small, hM2_pos, hA0_nn,
      sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int)]
  -- Upper bound `a2Edge(z_prev → z_star) < -(M2 / 9)` by `hlex.slice_diff_lt_step.2`!
  have hsw := (hlex.slice_diff_lt_step (x := fun j => B_int j (z_star j)) (y := fun j => B_int j (top_i j))
    (by dsimp only [B_int, B, top_i]; ext; simp [hz_top_slice])).2
    (by dsimp only [B_int, B]; simp)
  rw [hm1] at hsw
  have hprev_eq : Function.update (fun j => B_int j (z_star j)) k₂ ⟨(B_int k₂ (z_star k₂)).1 - 1, by
      dsimp only [B_int, B]; omega⟩ = fun j => B_int j (z_prev j) := by
    ext j; by_cases hj : j = k₂
    · subst hj; simp only [Function.update_self, z_prev, B_int, B, Fin.ext_iff]
      have := hHQ.hm_box; have := mCoreHQ_ge_25; have := hz_top_slice; omega
    · simp [z_prev, hj]
  rw [hprev_eq] at hsw
  have ha2_upper : a2Edge (E (fun j => B_int j (z_prev j)) true) (E (fun j => B_int j (z_star j)) true) <
      -(M2Box hm E B_int / 9) := by
    unfold a2Edge npDiff2 at ha2_ge ⊢; simp only [add_zero] at ha2_ge ⊢; linarith only [hsw, ha2_ge]
  linarith only [ha2_ps_lo, ha2_upper, hM2_pos]

/-- Canonical `S₂`-unit `k₂`-edge endpoints `(eOrigLo, eOrigHi)` at vertex `x` (`isGrow₂` growing
uses `(x - e_{k₂} → x)`, shrinking uses `(x → x + e_{k₂})`). -/
def eOrigLo {M : ℕ} (k₂ : Fin 3) (isGrow₂ : Bool) (x : Fin 3 → Fin M) (hx : 1 ≤ (x k₂).1) :
    Fin 3 → Fin M :=
  if isGrow₂ then Function.update x k₂ ⟨(x k₂).1 - 1, by omega⟩ else x

def eOrigHi {M : ℕ} (k₂ : Fin 3) (isGrow₂ : Bool) (x : Fin 3 → Fin M) (hx : (x k₂).1 + 1 < M) :
    Fin 3 → Fin M :=
  if isGrow₂ then x else Function.update x k₂ ⟨(x k₂).1 + 1, hx⟩

lemma eOrigLo_le_eOrigHi {M : ℕ} (k₂ : Fin 3) (isGrow₂ : Bool) (x : Fin 3 → Fin M)
    (hx1 : 1 ≤ (x k₂).1) (hx2 : (x k₂).1 + 1 < M) :
    eOrigLo k₂ isGrow₂ x hx1 ≤ eOrigHi k₂ isGrow₂ x hx2 := by
  intro j; dsimp only [eOrigLo, eOrigHi]; cases isGrow₂ <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · by_cases hj : j = k₂
    · subst hj; simp [Fin.le_def]
    · simp [hj]
  · by_cases hj : j = k₂
    · subst hj; simp [Fin.le_def]
    · simp [hj]

/-- Step 1 `(eq:box8)`: for every interior vertex `x` (margin `≥ m_box + 2` on all 6 faces), there
exists an `(m_box + 2)³`-box `B_x` containing `e_orig(x)` in its strict interior such that
`7 * a2(e_orig(x)) ≤ M2Box(B_x^\circ) ≤ 9 * a2(e_orig(x))` and `a0(e_orig(x)) * Δ(e_orig(x)) ≤ 10⁻¹² a2(e_orig(x))²`. -/
lemma hquad_box8_curvature {T : UltraTree} {m_box M : ℕ}
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    (hHQ : IsHQuad T m_box M E)
    {k₂ : Fin 3} {C₁ : ℝ} {isGrow₂ : Bool} (hC₁ : 1000 ≤ C₁)
    (hlex : IsLexFactor T M (fun z => (E z true).supportDeriv2 (piU T / 2) / 2) k₂ 1 C₁ isGrow₂)
    (x : Fin 3 → Fin M) (hmargin : ∀ j, m_box + 2 ≤ (x j).1 ∧ (x j).1 + m_box + 2 < M) :
    let hm : 1 ≤ m_box := by have := hHQ.hm_box; have := mCoreHQ_ge_25; omega
    let e_lo := E (eOrigLo k₂ isGrow₂ x (by have := (hmargin k₂).1; have := hHQ.hm_box; have := mCoreHQ_ge_25; omega)) true
    let e_hi := E (eOrigHi k₂ isGrow₂ x (by have := (hmargin k₂).2; have := hHQ.hm_box; have := mCoreHQ_ge_25; omega)) true
    0 < a2Edge e_lo e_hi ∧
    ∃ (B : Fin 3 → Fin (m_box + 2) → Fin M) (hB : ∀ j, StrictMono (B j)),
      let B_int : Fin 3 → Fin m_box → Fin M := fun j i => B j ⟨i.1 + 1, by omega⟩
      (∀ j, (B_int j ⟨0, by omega⟩).1 ≤ (eOrigLo k₂ isGrow₂ x (by have := (hmargin k₂).1; have := hHQ.hm_box; have := mCoreHQ_ge_25; omega) j).1 ∧
            (eOrigHi k₂ isGrow₂ x (by have := (hmargin k₂).2; have := hHQ.hm_box; have := mCoreHQ_ge_25; omega) j).1 ≤ (B_int j ⟨m_box - 1, by omega⟩).1) ∧
      7 * a2Edge e_lo e_hi ≤ M2Box hm E B_int ∧
      M2Box hm E B_int ≤ 9 * a2Edge e_lo e_hi ∧
      a0Edge e_lo e_hi * supportMaxDiff e_lo e_hi ≤ (1 / 10 ^ 12 : T.carrier) * a2Edge e_lo e_hi ^ 2 := by
  have hm25 : 25 ≤ m_box := le_trans mCoreHQ_ge_25 hHQ.hm_box
  have hm : 1 ≤ m_box := by omega
  have hx1 : 1 ≤ (x k₂).1 := by have := (hmargin k₂).1; omega
  have hx2 : (x k₂).1 + 1 < M := by have := (hmargin k₂).2; omega
  set lo := eOrigLo k₂ isGrow₂ x hx1
  set hi := eOrigHi k₂ isGrow₂ x hx2
  set e_lo := E lo true
  set e_hi := E hi true
  have hmono : ∀ u v, u ≤ v → (E u true).toSet ⊆ (E v true).toSet := fun u v huv =>
    (hHQ.order_emb u v true true).mp ⟨huv, Or.inr rfl⟩
  -- `a2Edge e_lo e_hi > 0` directly from `hlex.hstep_pos`!
  have ha2_pos : 0 < a2Edge e_lo e_hi := by
    have hstep := hlex.hstep_pos x (if isGrow₂ then ⟨(x k₂).1 - 1, by omega⟩ else x k₂)
      (by cases isGrow₂ <;> simp <;> omega)
    rw [one_mul] at hstep
    cases hG : isGrow₂ <;> simp only [hG, Bool.false_eq_true, ↓reduceIte] at hstep
    · have hlo_eq : Function.update x k₂ (x k₂) = lo := by
        ext j; by_cases hj : j = k₂ <;> simp [lo, eOrigLo, hG, hj]
      have hhi_eq : Function.update x k₂ ⟨(x k₂).1 + 1, hx2⟩ = hi := by
        ext j; by_cases hj : j = k₂ <;> simp [hi, eOrigHi, hG, hj]
      rw [hlo_eq, hhi_eq] at hstep
      unfold a2Edge npDiff2; simp only [add_zero]; linarith only [hstep]
    · have hhi_eq : Function.update x k₂ ⟨(x k₂).1 - 1 + 1, by omega⟩ = hi := by
        ext j; by_cases hj : j = k₂
        · subst hj; simp only [Function.update_self, hi, eOrigHi, hG, ↓reduceIte, Fin.ext_iff]; omega
        · simp [hi, eOrigHi, hG, hj]
      have hlo_eq : Function.update x k₂ ⟨(x k₂).1 - 1, by omega⟩ = lo := by
        ext j; by_cases hj : j = k₂ <;> simp [lo, eOrigLo, hG, hj]
      rw [hlo_eq, hhi_eq] at hstep
      unfold a2Edge npDiff2; simp only [add_zero]; linarith only [hstep]
  obtain ⟨sB, hsB0, hsB_inf, hnd⟩ := hHQ.has_sliceB_nearDisk
  have hsB_small : sB ≤ (1 / 100000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num)
    rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h; exact h.le
  obtain ⟨σ₂, hσ₂k, hσ₂m⟩ := hlex.hlex_orthant
  -- Build the box `B` (top corner `x` if growing; `σ₂`-minimal corner `x` if shrinking)
  let B : Fin 3 → Fin (m_box + 2) → Fin M := fun j i =>
    if isGrow₂ then ⟨(x j).1 - m_box + i.1, by have := hmargin j; omega⟩
    else if σ₂ j then ⟨(x j).1 - 1 + i.1, by have := hmargin j; omega⟩
    else ⟨(x j).1 - m_box + i.1, by have := hmargin j; omega⟩
  have hB : ∀ j, StrictMono (B j) := fun j a b hab => by
    dsimp only [B]; split_ifs <;> (simp only [Fin.lt_def]; have := hmargin j; omega)
  set B_int : Fin 3 → Fin m_box → Fin M := fun j i => B j ⟨i.1 + 1, by omega⟩
  have hB_int : ∀ j, StrictMono (B_int j) := fun j a b hab => hB j (by simp only [Fin.lt_def] at hab ⊢; omega)
  obtain ⟨hM2_pos, hdom, _⟩ := hHQ.box_cond B hB
  -- Check `lo` and `hi` lie in `B_int` (at explicit indices `z_lo ≤ z_hi` in `Fin 3 → Fin m_box`)
  have hσ₂k_true : σ₂ k₂ = true := by simpa using hσ₂k
  let z_lo : Fin 3 → Fin m_box := fun j =>
    if isGrow₂ then if j = k₂ then ⟨m_box - 2, by omega⟩ else ⟨m_box - 1, by omega⟩
    else if σ₂ j then ⟨0, by omega⟩ else ⟨m_box - 1, by omega⟩
  let z_hi : Fin 3 → Fin m_box := fun j =>
    if isGrow₂ then ⟨m_box - 1, by omega⟩
    else if j = k₂ then ⟨1, by omega⟩
    else if σ₂ j then ⟨0, by omega⟩ else ⟨m_box - 1, by omega⟩
  have hz_lo_eq : (fun j => B_int j (z_lo j)) = lo := by
    ext j; dsimp only [B_int, B, z_lo, lo, eOrigLo]
    have hm_j := hmargin j
    cases hG : isGrow₂ <;> simp only [hG, Bool.false_eq_true, ↓reduceIte]
    · by_cases hσ : σ₂ j <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte, Fin.ext_iff] <;> omega
    · by_cases hj : j = k₂
      · subst hj; simp only [↓reduceIte, Function.update_self, Fin.ext_iff]; omega
      · simp only [hj, ↓reduceIte, Function.update_of_ne hj, Fin.ext_iff]; omega
  have hz_hi_eq : (fun j => B_int j (z_hi j)) = hi := by
    ext j; dsimp only [B_int, B, z_hi, hi, eOrigHi]
    have hm_j := hmargin j
    cases hG : isGrow₂ <;> simp only [hG, Bool.false_eq_true, ↓reduceIte]
    · by_cases hj : j = k₂
      · subst hj; simp only [↓reduceIte, hσ₂k_true, Function.update_self, Fin.ext_iff]; omega
      · simp only [hj, ↓reduceIte, Function.update_of_ne hj]
        by_cases hσ : σ₂ j <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte, Fin.ext_iff] <;> omega
    · omega
  have hz_le : z_lo ≤ z_hi := fun j => by
    dsimp only [z_lo, z_hi]; cases isGrow₂ <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · by_cases hj : j = k₂
      · subst hj; simp [hσ₂k_true, Fin.le_def]
      · simp [hj]
    · by_cases hj : j = k₂ <;> simp [hj, Fin.le_def] <;> omega
  have hcontains : ∀ j, (B_int j ⟨0, by omega⟩).1 ≤ (lo j).1 ∧ (hi j).1 ≤ (B_int j ⟨m_box - 1, by omega⟩).1 := fun j => by
    rw [← hz_lo_eq, ← hz_hi_eq]
    exact ⟨(hB_int j).monotone (by simp [Fin.le_def]), (hB_int j).monotone (by change (z_hi j).1 ≤ m_box - 1; omega)⟩
  -- Key step: show `a2Edge(z_lo → top) ≥ a2Edge e_lo e_hi` AND `∀ z, a2Edge(z → top) ≤ (1 + 1/100) * a2Edge e_lo e_hi`!
  set top_i : Fin 3 → Fin m_box := fun _ => ⟨m_box - 1, by omega⟩
  set x_top : Fin 3 → Fin M := fun j => B_int j (top_i j)
  let α2 : (Fin 3 → Fin M) → T.carrier := fun z => (E z true).supportDeriv2 (piU T / 2) / 2
  have ha2_eq : ∀ u v : Fin 3 → Fin M, a2Edge (E u true) (E v true) = α2 v - α2 u := fun u v => by
    unfold a2Edge npDiff2 α2; simp only [add_zero]; ring
  have hbox_a2_bounds :
      a2Edge e_lo e_hi ≤ a2Edge (E (fun j => B_int j (z_lo j)) true) (E x_top true) ∧
      ∀ z : Fin 3 → Fin m_box,
        a2Edge (E (fun j => B_int j (z j)) true) (E x_top true) ≤ (101 / 100 : T.carrier) * a2Edge e_lo e_hi := by
    have hC1000 : (1000 : T.carrier) ≤ ofReal T C₁ := by
      have h := (ofReal_le_iff T).mpr hC₁; rwa [map_ofNat] at h
    have hfrac_le : ofReal T (C₁ / (C₁ - 1)) ≤ (1002 / 1000 : T.carrier) := by
      have hR : C₁ / (C₁ - 1) ≤ 1002 / 1000 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hT := (ofReal_le_iff T).mpr hR
      have hRHS : ofReal T (1002 / 1000 : ℝ) = (1002 / 1000 : T.carrier) := by rw [map_div₀, map_ofNat, map_ofNat]
      rwa [hRHS] at hT
    cases hG : isGrow₂
    · -- Shrinking (`lo = x`, `hi = x + e_{k₂}`, `x` is the global `α2`-minimum of `B_int`!)
      have hlo_x : (fun j => B_int j (z_lo j)) = x := by rw [hz_lo_eq]; simp [lo, eOrigLo, hG]
      have hhi_next : (fun j => B_int j (z_hi j)) = Function.update x k₂ ⟨(x k₂).1 + 1, hx2⟩ := by
        rw [hz_hi_eq]; simp [hi, eOrigHi, hG]
      have hx_top_k2 : (x_top k₂).1 = (x k₂).1 + m_box - 1 := by
        dsimp only [x_top, B_int, B, top_i]; simp only [hG, Bool.false_eq_true, hσ₂k_true, ↓reduceIte]
        have := (hmargin k₂).1; omega
      have hlo_ge : a2Edge e_lo e_hi ≤ a2Edge (E (fun j => B_int j (z_lo j)) true) (E x_top true) := by
        dsimp only [e_lo, e_hi]; rw [ha2_eq, ha2_eq, hlo_x]
        have hlt := hlex.hlex_top (Function.update x k₂ ⟨(x k₂).1 + 1, hx2⟩) x_top (by
          simp only [Function.update_self, Fin.lt_def, hx_top_k2]; omega)
        rw [one_mul, one_mul] at hlt
        have hlo' : lo = x := by simp [lo, eOrigLo, hG]
        have hhi' : hi = Function.update x k₂ ⟨(x k₂).1 + 1, hx2⟩ := by simp [hi, eOrigHi, hG]
        change α2 (Function.update x k₂ ⟨(x k₂).1 + 1, hx2⟩) < α2 x_top at hlt
        rw [hlo', hhi']; linarith only [hlt]
      -- Upper bound `α2 x_top - α2 x ≤ (101/100) (α2 hi - α2 lo)`
      have hx_top_ub : α2 x_top - α2 x ≤ (101 / 100 : T.carrier) * (α2 hi - α2 lo) := by
        set x_n := Function.update x k₂ ⟨(x k₂).1 + 1, hx2⟩
        set x_t1 := Function.update x_top k₂ ⟨(x k₂).1 + 1, hx2⟩
        have htel := hlex.telescope_le x_top (a := (x k₂).1 + 1) (b := (x_top k₂).1) (by omega) (x_top k₂).2
        simp only [hG, Bool.false_eq_true, ↓reduceIte, one_mul] at htel
        have hxt_eq : Function.update x_top k₂ ⟨(x_top k₂).1, (x_top k₂).2⟩ = x_top := by
          ext j; by_cases hj : j = k₂ <;> simp [hj]
        rw [hxt_eq] at htel
        have hsw := (hlex.slice_diff_lt_step (x := x_t1) (y := x_n) (by simp [x_t1, x_n])).1 (by simp [x_n]; omega)
        rw [one_mul, one_mul] at hsw
        have hpow1 := hlex.step_pow_lt x x_top (t₁ := (x k₂).1) (t₂ := (x k₂).1 + 1) (by omega) hx2 (by omega)
        have hpow2 := hlex.step_pow_lt x x_n (t₁ := (x k₂).1) (t₂ := (x k₂).1 + 1) (by omega) hx2 (by omega)
        simp only [hG, Bool.false_eq_true, ↓reduceIte, one_mul, Nat.add_sub_cancel_left, pow_one] at hpow1 hpow2
        have hx_upd : Function.update x k₂ ⟨(x k₂).1, (x k₂).2⟩ = x := by
          ext j; by_cases hj : j = k₂ <;> simp [hj]
        have hxn_upd : Function.update x_n k₂ ⟨(x k₂).1 + 1, hx2⟩ = x_n := by
          ext j; by_cases hj : j = k₂ <;> simp [x_n, hj]
        have hxn_upd2 : Function.update x_n k₂ ⟨(x k₂).1 + 1 + 1, by omega⟩ =
            Function.update x_n k₂ ⟨(x_n k₂).1 + 1, by simp [x_n]; omega⟩ := by
          ext j; by_cases hj : j = k₂ <;> simp [x_n, hj]
        rw [hx_upd] at hpow1 hpow2; rw [hxn_upd, hxn_upd2] at hpow2
        have hs1_pos : 0 < α2 (Function.update x_top k₂ ⟨(x k₂).1 + 1 + 1, by omega⟩) - α2 x_t1 := by
          simpa [x_t1, one_mul] using hlex.hstep_pos x_top ⟨(x k₂).1 + 1, hx2⟩ (by show (x k₂).1 + 1 + 1 < M; have := (hmargin k₂).2; omega)
        have hs2_pos : 0 < α2 (Function.update x_n k₂ ⟨(x_n k₂).1 + 1, by simp [x_n]; omega⟩) - α2 x_n := by
          have := hlex.hstep_pos x_n ⟨(x k₂).1 + 1, hx2⟩ (by show (x k₂).1 + 1 + 1 < M; have := (hmargin k₂).2; omega)
          simpa [x_n, one_mul, hxn_upd, hxn_upd2] using this
        have htel2 : α2 x_top - α2 x_t1 ≤ (1002 / 1000 : T.carrier) *
            (α2 (Function.update x_top k₂ ⟨(x k₂).1 + 1 + 1, by omega⟩) - α2 x_t1) :=
          le_trans htel.2 (mul_le_mul_of_nonneg_right hfrac_le hs1_pos.le)
        have hlo' : lo = x := by simp [lo, eOrigLo, hG]
        have hhi' : hi = x_n := by simp [hi, eOrigHi, hG, x_n]
        rw [hlo', hhi']
        have ha2_p : 0 < α2 x_n - α2 x := by rw [← hlo', ← hhi', ← ha2_eq]; exact ha2_pos
        have h1_1000 : 1000 * (α2 (Function.update x_top k₂ ⟨(x k₂).1 + 1 + 1, by omega⟩) - α2 x_t1) ≤ α2 x_n - α2 x :=
          le_trans (mul_le_mul_of_nonneg_right hC1000 hs1_pos.le) hpow1
        have h2_1000 : 1000 * (α2 (Function.update x_n k₂ ⟨(x_n k₂).1 + 1, by simp [x_n]; omega⟩) - α2 x_n) ≤ α2 x_n - α2 x :=
          le_trans (mul_le_mul_of_nonneg_right hC1000 hs2_pos.le) hpow2
        change α2 x_t1 - α2 x_n < α2 (Function.update x_n k₂ ⟨(x_n k₂).1 + 1, by simp [x_n]; omega⟩) - α2 x_n at hsw
        linarith only [htel2, hsw, h1_1000, h2_1000, ha2_p]
      refine ⟨hlo_ge, fun z => ?_⟩
      rw [ha2_eq, ha2_eq]
      -- Since `x` is the `σ₂`-minimal corner of `B_int`, `α2 x ≤ α2 (B_int z)`!
      have hx_le_z : α2 x ≤ α2 (fun j => B_int j (z j)) := by
        apply hσ₂m x (fun j => B_int j (z j))
        intro j; dsimp only [B_int, B]; simp only [hG, Bool.false_eq_true, ↓reduceIte]
        have hm_j := hmargin j
        by_cases hσ : σ₂ j <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte, Fin.le_def] <;> omega
      linarith only [hx_le_z, hx_top_ub]
    · -- Growing (`hi = x = x_top`, `lo = x - e_{k₂}`)
      have hx_top_eq : x_top = x := by
        ext j; dsimp only [x_top, B_int, B, top_i]; simp only [hG, ↓reduceIte, Fin.ext_iff]
        have := (hmargin j).1; omega
      have hlo_ge : a2Edge e_lo e_hi ≤ a2Edge (E (fun j => B_int j (z_lo j)) true) (E x_top true) := by
        dsimp only [e_lo, e_hi]; rw [hz_lo_eq, hx_top_eq]; simp only [hi, eOrigHi, hG, ↓reduceIte]; exact le_rfl
      refine ⟨hlo_ge, fun z => ?_⟩
      rw [ha2_eq, ha2_eq, hx_top_eq]
      have hhi' : hi = x := by simp [hi, eOrigHi, hG]
      have hlo' : lo = Function.update x k₂ ⟨(x k₂).1 - 1, by omega⟩ := by simp [lo, eOrigLo, hG]
      rw [hhi', hlo']
      have ha2_p : 0 < α2 x - α2 (Function.update x k₂ ⟨(x k₂).1 - 1, by omega⟩) := by
        rw [← hlo', ← hhi', ← ha2_eq]; exact ha2_pos
      set pz := fun j => B_int j (z j)
      have hpz_le : (pz k₂).1 ≤ (x k₂).1 := by
        dsimp only [pz, B_int, B]; simp only [hG, ↓reduceIte]; have := (hmargin k₂).1; omega
      by_cases htop_s : (pz k₂).1 = (x k₂).1
      · -- Same slice `x k₂`: `α2 x - α2 pz < step(x, x k₂ - 1) = a2(e_orig(x))`!
        have hsw := (hlex.slice_diff_lt_step (x := x) (y := pz) (by ext; exact htop_s.symm)).2 (by omega)
        rw [one_mul, one_mul] at hsw
        change α2 x - α2 pz < α2 x - α2 (Function.update x k₂ ⟨(x k₂).1 - 1, by omega⟩) at hsw
        linarith only [hsw, ha2_p]
      · -- Lower slice `s < x k₂`: split at `Function.update x k₂ s`!
        set s := (pz k₂).1
        have hs_lt : s < (x k₂).1 := lt_of_le_of_ne hpz_le htop_s
        have htel := hlex.telescope_le x (a := s) (b := (x k₂).1) hs_lt (x k₂).2
        simp only [hG, ↓reduceIte, one_mul] at htel
        have hx_upd : Function.update x k₂ ⟨(x k₂).1, (x k₂).2⟩ = x := by
          ext j; by_cases hj : j = k₂ <;> simp [hj]
        rw [hx_upd] at htel
        have htel2 : α2 x - α2 (Function.update x k₂ ⟨s, by omega⟩) ≤
            (1002 / 1000 : T.carrier) * (α2 x - α2 (Function.update x k₂ ⟨(x k₂).1 - 1, by omega⟩)) :=
          le_trans htel.2 (mul_le_mul_of_nonneg_right hfrac_le ha2_p.le)
        -- Slice width on slice `s` is `< (1/1000) * step(x, x k₂ - 1)`!
        have hsw_small : α2 (Function.update x k₂ ⟨s, by omega⟩) - α2 pz ≤
            (1 / 1000 : T.carrier) * (α2 x - α2 (Function.update x k₂ ⟨(x k₂).1 - 1, by omega⟩)) := by
          have hs_gt0 : 0 < s := by
            dsimp only [s, pz, B_int, B]; simp only [hG, ↓reduceIte]; have := (hmargin k₂).1; omega
          have hsw := (hlex.slice_diff_lt_step (x := Function.update x k₂ ⟨s, by omega⟩) (y := pz)
            (by ext; simp [s])).2 (by simp; omega)
          rw [one_mul, one_mul] at hsw
          have hpow := hlex.step_pow_lt (Function.update x k₂ ⟨s, by omega⟩) x
            (t₁ := s - 1) (t₂ := (x k₂).1 - 1) (by omega) (by omega) (by omega)
          simp only [hG, ↓reduceIte, one_mul] at hpow
          have hs1 : s - 1 + 1 = s := by omega
          have hx1' : (x k₂).1 - 1 + 1 = (x k₂).1 := by omega
          simp only [hs1, hx1', hx_upd, Function.update_idem] at hpow hsw
          have hstep_pos : 0 < α2 (Function.update x k₂ ⟨s, by omega⟩) - α2 (Function.update x k₂ ⟨s - 1, by omega⟩) := by
            have := hlex.hstep_pos (Function.update x k₂ ⟨s, by omega⟩) ⟨s - 1, by omega⟩ (by show s - 1 + 1 < M; omega)
            simpa [hs1, Function.update_idem, one_mul] using this
          have hC_ge1 : (1 : T.carrier) ≤ ofReal T C₁ := by linarith only [hC1000]
          have hpow_ge : (1000 : T.carrier) ≤ ofReal T C₁ ^ ((x k₂).1 - 1 - (s - 1)) := by
            have h1 : 1 ≤ (x k₂).1 - 1 - (s - 1) := by omega
            calc (1000 : T.carrier) ≤ ofReal T C₁ := hC1000
              _ = ofReal T C₁ ^ 1 := (pow_one _).symm
              _ ≤ ofReal T C₁ ^ ((x k₂).1 - 1 - (s - 1)) := pow_le_pow_right₀ hC_ge1 h1
          have h1000 : (1000 : T.carrier) * (α2 (Function.update x k₂ ⟨s, by omega⟩) - α2 (Function.update x k₂ ⟨s - 1, by omega⟩)) ≤
              α2 x - α2 (Function.update x k₂ ⟨(x k₂).1 - 1, by omega⟩) :=
            le_trans (mul_le_mul_of_nonneg_right hpow_ge hstep_pos.le) hpow
          have hsw' : α2 (Function.update x k₂ ⟨s, by omega⟩) - α2 pz <
              α2 (Function.update x k₂ ⟨s, by omega⟩) - α2 (Function.update x k₂ ⟨s - 1, by omega⟩) := by
            simpa [α2, Function.update_self, Function.update_idem] using hsw
          linarith only [hsw', h1000]
        linarith only [htel2, hsw_small, ha2_p]
  -- Deduce `7 * a2Edge e_lo e_hi ≤ M2Box hm E B_int ≤ 9 * a2Edge e_lo e_hi` via `northNorm_dualCoeffs_bridge`!
  have hA0_nn : 0 ≤ A0Box hm E B_int := A0Box_nonneg hm hmono B_int hB_int
  have ha4_nn : 0 ≤ a4Box hm E B_int := a4Box_nonneg hm hmono B_int hB_int
  have hdom_tiny := isLittleO_lt_mul_of_pos hdom (add_nonneg hA0_nn (sqrtU_nonneg _ _)) hM2_pos (by norm_num : (0 : ℝ) < 1 / 10000)
  rw [map_div₀, map_one, map_ofNat] at hdom_tiny
  have hM2_ge7 : 7 * a2Edge e_lo e_hi ≤ M2Box hm E B_int := by
    have hz_w : (E (fun j => B_int j (z_lo j)) true).toSet ⊆ (E x_top true).toSet :=
      hmono _ _ fun j => (hB_int j).monotone (by change (z_lo j).1 ≤ m_box - 1; omega)
    obtain ⟨_, _, _, _, _, _, hA2_bnd, _⟩ := northNorm_dualCoeffs_bridge _ _ sB hsB0 hsB_small hz_w
      (hHQ.sliceB_disk _) (hnd _) (hnd _)
    obtain ⟨ha0_l, ha4_l, ha2_l, _, _⟩ := box_edge_basic_bounds hm hB_int hmono hHQ.sliceB_disk hsB0 hsB_inf hnd
      hM2_pos hdom (z₁ := z_lo) (z₂ := top_i) (fun j => by change (z_lo j).1 ≤ m_box - 1; omega)
    have hA2_le_M2 : (boxNorthNorm hm E B_int z_lo).dualCoeff2 ≤ M2Box hm E B_int :=
      le_trans (le_max_right _ _) (le_M2Box hm E B_int z_lo)
    set e1 := E (fun j => B_int j (z_lo j)) true
    set e2 := E x_top true
    have ha0_nn' : 0 ≤ a0Edge e1 e2 := by
      rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hz_w (0, 1)]
    have ha4_nn' : 0 ≤ a4Edge e1 e2 := by
      rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hz_w (0, -1)]
    have hsq_le : sqrtU T (a0Edge e1 e2 * (max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2))) ≤ M2Box hm E B_int := by
      have h1 : sqrtU T (a0Edge e1 e2 * a4Edge e1 e2) ≤ sqrtU T (a4Box hm E B_int * A0Box hm E B_int) := by
        rw [mul_comm (a4Box hm E B_int) (A0Box hm E B_int)]
        exact sqrtU_le_sqrtU T (mul_le_mul ha0_l ha4_l ha4_nn' hA0_nn)
      have h2 : max 0 (a2Edge e1 e2) ≤ M2Box hm E B_int / 4 := max_le (by linarith only [hM2_pos]) (abs_le.mp ha2_l).2
      have h3 : a0Edge e1 e2 * (max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2)) ≤ M2Box hm E B_int ^ 2 := by
        nlinarith only [ha0_l, h1, h2, hdom_tiny, ha0_nn', hA0_nn, hM2_pos,
          sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int), sqrtU_nonneg T (a0Edge e1 e2 * a4Edge e1 e2)]
      have hsq := sqrtU_sq T (mul_nonneg ha0_nn' (add_nonneg (le_max_left 0 (a2Edge e1 e2)) (sqrtU_nonneg T (a0Edge e1 e2 * a4Edge e1 e2))))
      nlinarith only [h3, hsq, sqrtU_nonneg T (a0Edge e1 e2 * (max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2))), hM2_pos]
    have hbd := (abs_le.mp hA2_bnd).1
    have hpos_z : 0 ≤ a2Edge e1 e2 := le_trans ha2_pos.le hbox_a2_bounds.1
    change -_ ≤ (boxNorthNorm hm E B_int z_lo).dualCoeff2 - 8 * a2Edge e1 e2 at hbd
    rw [abs_of_nonneg hpos_z] at hbd
    have hlo_ge' : a2Edge e_lo e_hi ≤ a2Edge e1 e2 := hbox_a2_bounds.1
    nlinarith only [hbd, hA2_le_M2, hlo_ge', ha0_l, hsq_le, hdom_tiny, hsB0, hsB_small,
      hM2_pos, ha2_pos, hA0_nn, sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int)]
  have hM2_le9 : M2Box hm E B_int ≤ 9 * a2Edge e_lo e_hi := by
    obtain ⟨z_star, _, hmax_eq⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty_iff.mpr ⟨fun _ => ⟨0, by omega⟩⟩)
      (fun z : Fin 3 → Fin m_box => max 0 (boxNorthNorm hm E B_int z).dualCoeff2)
    have hA2_pos : 0 < (boxNorthNorm hm E B_int z_star).dualCoeff2 := by
      have h1 : 0 < max 0 (boxNorthNorm hm E B_int z_star).dualCoeff2 := by
        dsimp only [M2Box] at hM2_pos; rwa [hmax_eq] at hM2_pos
      by_contra hle; push Not at hle; rw [max_eq_left hle] at h1; linarith
    have hM2_eq : M2Box hm E B_int = (boxNorthNorm hm E B_int z_star).dualCoeff2 := by
      change Finset.univ.sup' _ _ = _; rw [hmax_eq, max_eq_right hA2_pos.le]
    have hzw : (E (fun j => B_int j (z_star j)) true).toSet ⊆ (E x_top true).toSet :=
      hmono _ _ fun j => (hB_int j).monotone (by change (z_star j).1 ≤ m_box - 1; omega)
    obtain ⟨_, _, _, _, _, _, hA2_bnd, _⟩ := northNorm_dualCoeffs_bridge _ _ sB hsB0 hsB_small hzw
      (hHQ.sliceB_disk _) (hnd _) (hnd _)
    obtain ⟨ha0_l, ha4_l, ha2_l, _, _⟩ := box_edge_basic_bounds hm hB_int hmono hHQ.sliceB_disk hsB0 hsB_inf hnd
      hM2_pos hdom (z₁ := z_star) (z₂ := top_i) (fun j => by change (z_star j).1 ≤ m_box - 1; omega)
    set e1 := E (fun j => B_int j (z_star j)) true
    set e2 := E x_top true
    have ha0_nn' : 0 ≤ a0Edge e1 e2 := by
      rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hzw (0, 1)]
    have ha4_nn' : 0 ≤ a4Edge e1 e2 := by
      rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hzw (0, -1)]
    have hsq_le : sqrtU T (a0Edge e1 e2 * (max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2))) ≤ M2Box hm E B_int := by
      have h1 : sqrtU T (a0Edge e1 e2 * a4Edge e1 e2) ≤ sqrtU T (a4Box hm E B_int * A0Box hm E B_int) := by
        rw [mul_comm (a4Box hm E B_int) (A0Box hm E B_int)]
        exact sqrtU_le_sqrtU T (mul_le_mul ha0_l ha4_l ha4_nn' hA0_nn)
      have h2 : max 0 (a2Edge e1 e2) ≤ M2Box hm E B_int / 4 := max_le (by linarith only [hM2_pos]) (abs_le.mp ha2_l).2
      have h3 : a0Edge e1 e2 * (max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2)) ≤ M2Box hm E B_int ^ 2 := by
        nlinarith only [ha0_l, h1, h2, hdom_tiny, ha0_nn', hA0_nn, hM2_pos,
          sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int), sqrtU_nonneg T (a0Edge e1 e2 * a4Edge e1 e2)]
      have hsq := sqrtU_sq T (mul_nonneg ha0_nn' (add_nonneg (le_max_left 0 (a2Edge e1 e2)) (sqrtU_nonneg T (a0Edge e1 e2 * a4Edge e1 e2))))
      nlinarith only [h3, hsq, sqrtU_nonneg T (a0Edge e1 e2 * (max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2))), hM2_pos]
    have hbd := (abs_le.mp hA2_bnd).2
    change (boxNorthNorm hm E B_int z_star).dualCoeff2 - 8 * a2Edge e1 e2 ≤ _ at hbd
    rw [← hM2_eq] at hbd
    have hub : a2Edge e1 e2 ≤ (101 / 100 : T.carrier) * a2Edge e_lo e_hi := hbox_a2_bounds.2 z_star
    nlinarith only [hbd, hub, ha0_l, ha2_l, hsq_le, hdom_tiny, hsB0, hsB_small, hM2_pos, ha2_pos,
      hA0_nn, sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int)]
  -- Deduce `a0Edge e_lo e_hi * supportMaxDiff e_lo e_hi ≤ 10⁻¹² * a2Edge e_lo e_hi ^ 2`
  have hdom12 : a0Edge e_lo e_hi * supportMaxDiff e_lo e_hi ≤ (1 / 10 ^ 12 : T.carrier) * a2Edge e_lo e_hi ^ 2 := by
    obtain ⟨_, _, _, _, h_o⟩ := box_edge_basic_bounds hm hB_int hmono hHQ.sliceB_disk hsB0 hsB_inf hnd
      hM2_pos hdom hz_le
    rw [hz_lo_eq, hz_hi_eq] at h_o
    have ha0_nn' : 0 ≤ a0Edge e_lo e_hi := by
      rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp (hmono _ _ (eOrigLo_le_eOrigHi k₂ isGrow₂ x hx1 hx2)) (0, 1)]
    have hΔ_nn' : 0 ≤ supportMaxDiff e_lo e_hi := supportMaxDiff_nonneg (hmono _ _ (eOrigLo_le_eOrigHi k₂ isGrow₂ x hx1 hx2))
    have hlt := isLittleO_lt_mul_of_pos h_o (mul_nonneg ha0_nn' hΔ_nn') (sq_pos_of_pos hM2_pos) (by norm_num : (0 : ℝ) < 1 / 10 ^ 14)
    rw [map_div₀, map_one, map_pow, map_ofNat] at hlt
    have hM2_sq : M2Box hm E B_int ^ 2 ≤ 81 * a2Edge e_lo e_hi ^ 2 := by
      have h := pow_le_pow_left₀ hM2_pos.le hM2_le9 2; nlinarith only [h]
    nlinarith only [hlt, hM2_sq, sq_nonneg (a2Edge e_lo e_hi)]
  exact ⟨ha2_pos, B, hB, hcontains, hM2_ge7, hM2_le9, hdom12⟩

/-- Step 2 Universal Two-Zone Contradiction Engine (`(eq:sep14)`):
given `y ≰ z` locked to `B_sup^\star` (`N ⊂ B_sup_int`, `S1 ⊂ B1_int`, `P_wide` dip-immune),
returns `False`. -/
lemma hquad_two_zone_step2_engine {T : UltraTree} {m_box M : ℕ}
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    (hHQ : IsHQuad T m_box M E)
    (B_sup B1 : Fin 3 → Fin (m_box + 2) → Fin M)
    (hB_sup : ∀ j, StrictMono (B_sup j)) (hB1 : ∀ j, StrictMono (B1 j))
    (off_sup : Fin 3 → ℕ) (hoff_sup : ∀ j, off_sup j + mCoreHQ ≤ m_box)
    (hwit_sup : ∀ (y z : Fin 3 → Fin M),
      (∀ j, y j ≤ B_sup j ⟨off_sup j + (mCoreHQ - 1) + 1, by have := hoff_sup j; have := mCoreHQ_ge_25; omega⟩) →
      (∃ z' : Fin 3 → Fin mCoreHQ, ∀ j, B_sup j ⟨off_sup j + (z' j).1 + 1, by have := hoff_sup j; have := (z' j).2; omega⟩ ≤ z j) →
      ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
        (E z true).supportFn u < (E y false).supportFn u →
        u ≠ (0, -1) ∧
        let w := u.1 / (1 + u.2)
        IsInfinitesimal w ∧
        IsLittleO (a4Box (by have := hHQ.hm_box; have := mCoreHQ_ge_25; omega) E (fun j (i : Fin m_box) => B_sup j ⟨i.1 + 1, by omega⟩) * w ^ 2)
          (M2Box (by have := hHQ.hm_box; have := mCoreHQ_ge_25; omega) E (fun j (i : Fin m_box) => B_sup j ⟨i.1 + 1, by omega⟩)))
    (y z : Fin 3 → Fin M) (hnot : ¬(y ≤ z))
    (hy_sup : ∀ j, y j ≤ B_sup j ⟨off_sup j + (mCoreHQ - 1) + 1, by have := hoff_sup j; have := mCoreHQ_ge_25; omega⟩)
    (hz_sup : ∃ z' : Fin 3 → Fin mCoreHQ, ∀ j, B_sup j ⟨off_sup j + (z' j).1 + 1, by have := hoff_sup j; have := (z' j).2; omega⟩ ≤ z j)
    (zN_lo zN_hi zS_lo zS_hi : Fin 3 → Fin m_box) (hN_le : zN_lo ≤ zN_hi) (hS_le : zS_lo ≤ zS_hi)
    (P_lo P_hi : Fin 3 → Fin M) (hP_le : P_lo ≤ P_hi)
    (hdecomp : ∀ φ : T.carrier,
      (1 / 2 : T.carrier) *
        (npDiff (E (fun j => B1 j ⟨(zS_lo j).1 + 1, by omega⟩) true) (E (fun j => B1 j ⟨(zS_hi j).1 + 1, by omega⟩) true) φ +
         npDiff (E P_lo true) (E P_hi true) φ) -
        npDiff (E (fun j => B_sup j ⟨(zN_lo j).1 + 1, by omega⟩) true) (E (fun j => B_sup j ⟨(zN_hi j).1 + 1, by omega⟩) true) φ ≤
      (E z true).supportTheta (piU T / 2 + φ) - (E y true).supportTheta (piU T / 2 + φ))
    (d_mid q_pos : T.carrier) (hd_nn : 0 ≤ d_mid) (hq_pos : 0 < q_pos)
    (hA0_S1 : A0Box (by have := hHQ.hm_box; have := mCoreHQ_ge_25; omega) E (fun j (i : Fin m_box) => B1 j ⟨i.1 + 1, by omega⟩) ≤
      3 * a0Edge (E (fun j => B1 j ⟨(zS_lo j).1 + 1, by omega⟩) true) (E (fun j => B1 j ⟨(zS_hi j).1 + 1, by omega⟩) true))
    (hN0_le : a0Edge (E (fun j => B_sup j ⟨(zN_lo j).1 + 1, by omega⟩) true)
        (E (fun j => B_sup j ⟨(zN_hi j).1 + 1, by omega⟩) true) ≤ d_mid)
    (hsep_d : d_mid ≤ (1 / 10 ^ 14 : T.carrier) *
      a0Edge (E (fun j => B1 j ⟨(zS_lo j).1 + 1, by omega⟩) true) (E (fun j => B1 j ⟨(zS_hi j).1 + 1, by omega⟩) true))
    (hsep_M1 : M2Box (by have := hHQ.hm_box; have := mCoreHQ_ge_25; omega) E (fun j (i : Fin m_box) => B1 j ⟨i.1 + 1, by omega⟩) ≤
      (1 / 10 ^ 14 : T.carrier) * q_pos)
    (hsep_Msup : M2Box (by have := hHQ.hm_box; have := mCoreHQ_ge_25; omega) E (fun j (i : Fin m_box) => B_sup j ⟨i.1 + 1, by omega⟩) ≤
      (1 / 10 ^ 14 : T.carrier) * q_pos)
    (hdip : ∀ φ : T.carrier,
      60 * sqrtU T (d_mid / q_pos) ≤ |φ| → IsInfinitesimal φ →
      IsLittleO (a4Box (by have := hHQ.hm_box; have := mCoreHQ_ge_25; omega) E (fun j (i : Fin m_box) => B_sup j ⟨i.1 + 1, by omega⟩) * φ ^ 2)
        (M2Box (by have := hHQ.hm_box; have := mCoreHQ_ge_25; omega) E (fun j (i : Fin m_box) => B_sup j ⟨i.1 + 1, by omega⟩)) →
      (1 / 8 : T.carrier) * q_pos * φ ^ 2 ≤ npDiff (E P_lo true) (E P_hi true) φ) :
    False := by
  have hm : 1 ≤ m_box := by have := hHQ.hm_box; have := mCoreHQ_ge_25; omega
  obtain ⟨sB, hsB0, hsB_inf, hnd⟩ := hHQ.has_sliceB_nearDisk
  have hmono : ∀ u v, u ≤ v → (E u true).toSet ⊆ (E v true).toSet := fun u v huv =>
    (hHQ.order_emb u v true true).mp ⟨huv, Or.inr rfl⟩
  set B_sup_int : Fin 3 → Fin m_box → Fin M := fun j i => B_sup j ⟨i.1 + 1, by omega⟩
  set B1_int : Fin 3 → Fin m_box → Fin M := fun j i => B1 j ⟨i.1 + 1, by omega⟩
  have hB_sup_int : ∀ j, StrictMono (B_sup_int j) := fun j a b hab => hB_sup j (by simp only [Fin.lt_def] at hab ⊢; omega)
  have hB1_int : ∀ j, StrictMono (B1_int j) := fun j a b hab => hB1 j (by simp only [Fin.lt_def] at hab ⊢; omega)
  obtain ⟨hM2_sup_pos, hdom_sup, _⟩ := hHQ.box_cond B_sup hB_sup
  obtain ⟨hM2_1_pos, hdom_1, _⟩ := hHQ.box_cond B1 hB1
  -- Extract separating witness `u` of `E y false ⊈ E z true` and convert to north-pole angle `φ`!
  have hnsub : ¬((E y false).toSet ⊆ (E z true).toSet) := fun hsub =>
    hnot ((hHQ.order_emb y z false true).mpr hsub).1
  rw [subset_iff_supportTheta_le] at hnsub; push Not at hnsub
  rcases hnsub with ⟨θw, hθw⟩
  set u := (cosU T θw, sinU T θw)
  have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := cosU_sq_add_sinU_sq T θw
  obtain ⟨hsouth, hw_inf, hw_loc⟩ := hwit_sup y z hy_sup hz_sup u hu hθw
  obtain ⟨φ, hφ_inf, hφc, hφs, hw_le_φ, hφ_le_3w⟩ := witness_angle_of_stereo_inf hu hsouth hw_inf
  -- At `φ`, `(E z true).supportTheta (π/2 + φ) < (E y true).supportTheta (π/2 + φ)`!
  have hzy_neg : (E z true).supportTheta (piU T / 2 + φ) - (E y true).supportTheta (piU T / 2 + φ) < 0 := by
    have hAB_y := (subset_iff_supportTheta_le T (E y false) (E y true)).mp
      ((hHQ.order_emb y y false true).mp ⟨le_rfl, Or.inl rfl⟩) (piU T / 2 + φ)
    have heq_z : (E z true).supportTheta (piU T / 2 + φ) = (E z true).supportFn u := by
      unfold supportTheta; rw [hφc, hφs]
    have heq_y : (E y false).supportTheta (piU T / 2 + φ) = (E y false).supportFn u := by
      unfold supportTheta; rw [hφc, hφs]
    have hθw' : (E z true).supportFn u < (E y false).supportFn u := hθw
    linarith only [hθw', hAB_y, heq_z, heq_y]
  -- Transfer `hw_loc` from `w` to `φ` (since `|φ| ≤ 3 |w|`)!
  have hφ_loc : IsLittleO (a4Box hm E B_sup_int * φ ^ 2) (M2Box hm E B_sup_int) := by
    set w := u.1 / (1 + u.2)
    have ha4_nn : 0 ≤ a4Box hm E B_sup_int := a4Box_nonneg hm hmono B_sup_int hB_sup_int
    rw [isLittleO_pos_iff (mul_nonneg ha4_nn (sq_nonneg φ)) hM2_sup_pos]
    intro C hC
    have h1 := (isLittleO_pos_iff (mul_nonneg ha4_nn (sq_nonneg w)) hM2_sup_pos).mp hw_loc (9 * C) (by positivity)
    have hφ2_le : φ ^ 2 ≤ 9 * w ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg φ) hφ_le_3w 2
      rw [mul_pow, sq_abs, sq_abs] at h; linarith only [h]
    have hC_nn : 0 ≤ ofReal T C := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hC.le
    have hstep1 : ofReal T C * (a4Box hm E B_sup_int * φ ^ 2) ≤ ofReal T (9 * C) * (a4Box hm E B_sup_int * w ^ 2) := by
      rw [map_mul, map_ofNat]
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hφ2_le ha4_nn) hC_nn
      linarith only [hmul]
    exact le_trans hstep1 h1
  -- Upper bound `N(φ) ≤ 2 * d_mid + 500 * M2Box(B_sup) * φ²`
  have hN_ub := box_edge_quad_upper hm hB_sup_int hmono hHQ.sliceB_disk hsB0 hsB_inf hnd
    hM2_sup_pos hdom_sup hN_le hφ_inf hφ_loc
  -- Split into Zone 1 (`|φ| ≤ 60 √(d_mid / q_pos)`) vs Zone 2 (`|φ| > 60 √(d_mid / q_pos)`)!
  set S1_0 := a0Edge (E (fun j => B1_int j (zS_lo j)) true) (E (fun j => B1_int j (zS_hi j)) true)
  have hS1_0_nn : 0 ≤ S1_0 := by
    dsimp only [S1_0]; rw [a0Edge_eq_supportFn]
    linarith [(subset_iff_supportFn_le T _ _).mp (hmono _ _ fun j => (hB1_int j).monotone (hS_le j)) (0, 1)]
  have hS1_nn : 0 ≤ npDiff (E (fun j => B1_int j (zS_lo j)) true) (E (fun j => B1_int j (zS_hi j)) true) φ := by
    unfold npDiff; linarith [(subset_iff_supportTheta_le T _ _).mp (hmono _ _ fun j => (hB1_int j).monotone (hS_le j)) (piU T / 2 + φ)]
  have hP_nn : 0 ≤ npDiff (E P_lo true) (E P_hi true) φ := by
    unfold npDiff; linarith [(subset_iff_supportTheta_le T _ _).mp (hmono _ _ hP_le) (piU T / 2 + φ)]
  have hd := hdecomp φ
  by_cases hzone : |φ| ≤ 60 * sqrtU T (d_mid / q_pos)
  · -- Zone 1: `φ² ≤ 3600 * d_mid / q_pos` ⇒ `M2(B1) * φ² ≤ 10⁻¹⁰ S1_0` and `N(φ) ≤ 3 d_mid < (9/20) S1_0 ≤ (1/2) S1(φ)`!
    have hφ2_le : φ ^ 2 ≤ 3600 * (d_mid / q_pos) := by
      have hsq := pow_le_pow_left₀ (abs_nonneg φ) hzone 2
      rw [sq_abs, mul_pow, sqrtU_sq T (div_nonneg hd_nn hq_pos.le)] at hsq
      nlinarith only [hsq]
    have hM1φ2 : M2Box hm E B1_int * φ ^ 2 ≤ (1 / 10 ^ 10 : T.carrier) * S1_0 := by
      have h1 : M2Box hm E B1_int * φ ^ 2 ≤ ((1 / 10 ^ 14 : T.carrier) * q_pos) * (3600 * (d_mid / q_pos)) :=
        mul_le_mul hsep_M1 hφ2_le (sq_nonneg φ) (by positivity)
      have h2 : ((1 / 10 ^ 14 : T.carrier) * q_pos) * (3600 * (d_mid / q_pos)) = (3600 / 10 ^ 14 : T.carrier) * d_mid := by
        field_simp [hq_pos.ne']
      rw [h2] at h1
      nlinarith only [h1, hsep_d, hS1_0_nn, hd_nn]
    have hMsupφ2 : 500 * M2Box hm E B_sup_int * φ ^ 2 ≤ d_mid := by
      have h1 : M2Box hm E B_sup_int * φ ^ 2 ≤ ((1 / 10 ^ 14 : T.carrier) * q_pos) * (3600 * (d_mid / q_pos)) :=
        mul_le_mul hsep_Msup hφ2_le (sq_nonneg φ) (by positivity)
      have h2 : ((1 / 10 ^ 14 : T.carrier) * q_pos) * (3600 * (d_mid / q_pos)) = (3600 / 10 ^ 14 : T.carrier) * d_mid := by
        field_simp [hq_pos.ne']
      rw [h2] at h1
      nlinarith only [h1, hd_nn]
    have hS1_lo := box_edge_baseline_lower hm hB1_int hmono hHQ.sliceB_disk hsB0 hsB_inf hnd
      hM2_1_pos hdom_1 hS_le hA0_S1 hM1φ2
    dsimp only at hN_ub hS1_lo
    change (9 / 10 : T.carrier) * S1_0 ≤ _ at hS1_lo
    have hN0_le' : npDiff (E (fun j => B_sup_int j (zN_lo j)) true) (E (fun j => B_sup_int j (zN_hi j)) true) 0 ≤ d_mid := hN0_le
    have hN_le3 : npDiff (E (fun j => B_sup_int j (zN_lo j)) true) (E (fun j => B_sup_int j (zN_hi j)) true) φ ≤ 3 * d_mid := by
      linarith only [hN_ub, hN0_le', hMsupφ2]
    linarith only [hd, hzy_neg, hS1_lo, hP_nn, hN_le3, hsep_d, hS1_0_nn]
  · -- Zone 2: `|φ| > 60 √(d_mid / q_pos)` ⇒ `d_mid < q_pos φ² / 3600` and `(1/2) P_wide(φ) ≥ (1/16) q_pos φ² > N(φ)`!
    push Not at hzone
    have hφ2_gt : 3600 * (d_mid / q_pos) < φ ^ 2 := by
      have hsq := pow_lt_pow_left₀ hzone (mul_nonneg (by norm_num) (sqrtU_nonneg _ _)) (by norm_num : 2 ≠ 0)
      rw [sq_abs, mul_pow, sqrtU_sq T (div_nonneg hd_nn hq_pos.le)] at hsq
      nlinarith only [hsq]
    have hd_lt : d_mid < (1 / 3600 : T.carrier) * (q_pos * φ ^ 2) := by
      have h1 : 3600 * d_mid < q_pos * φ ^ 2 := by
        have hmul := mul_lt_mul_of_pos_left hφ2_gt hq_pos
        have hl : q_pos * (3600 * (d_mid / q_pos)) = 3600 * d_mid := by field_simp [hq_pos.ne']
        linarith only [hmul, hl]
      linarith only [h1]
    have hMsup_lt : 500 * M2Box hm E B_sup_int * φ ^ 2 ≤ (500 / 10 ^ 14 : T.carrier) * (q_pos * φ ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_right hsep_Msup (sq_nonneg φ)
      nlinarith only [hmul, hq_pos, sq_nonneg φ]
    have hP_ge := hdip φ hzone.le hφ_inf hφ_loc
    dsimp only at hN_ub
    have hN_lt : npDiff (E (fun j => B_sup_int j (zN_lo j)) true) (E (fun j => B_sup_int j (zN_hi j)) true) φ <
        (1 / 16 : T.carrier) * (q_pos * φ ^ 2) := by
      have hqφ_pos : 0 < q_pos * φ ^ 2 := by
        have hφ_pos : 0 < |φ| := lt_of_le_of_lt (mul_nonneg (by norm_num) (sqrtU_nonneg _ _)) hzone
        exact mul_pos hq_pos (by rw [← sq_abs φ]; exact sq_pos_of_pos hφ_pos)
      have hN0_le' : npDiff (E (fun j => B_sup_int j (zN_lo j)) true) (E (fun j => B_sup_int j (zN_hi j)) true) 0 ≤ d_mid := hN0_le
      nlinarith only [hN_ub, hN0_le', hd_lt, hMsup_lt, hqφ_pos]
    linarith only [hd, hzy_neg, hS1_nn, hP_ge, hN_lt]

/-- `IsHQuad` is invariant under any coordinate permutation `π : Equiv.Perm (Fin 3)`. -/
lemma IsHQuad.permute {T : UltraTree} {m_box M : ℕ}
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    (hHQ : IsHQuad T m_box M E) (π : Equiv.Perm (Fin 3)) :
    IsHQuad T m_box M (fun x b => E (fun j => x (π j)) b) where
  hm_box := hHQ.hm_box
  order_emb := fun x y a b => by
    have h1 := hHQ.order_emb (fun j => x (π j)) (fun j => y (π j)) a b
    have hle : x ≤ y ↔ (fun j => x (π j)) ≤ (fun j => y (π j)) :=
      ⟨fun h j => h (π j), fun h j => by simpa using h (π.symm j)⟩
    exact Iff.trans (and_congr_left' hle) h1
  sliceB_disk := fun z => hHQ.sliceB_disk _
  has_sliceB_nearDisk := by
    obtain ⟨sB, h0, hinf, hnd⟩ := hHQ.has_sliceB_nearDisk
    exact ⟨sB, h0, hinf, fun z => hnd _⟩
  box_cond := fun B hB => by
    let B' : Fin 3 → Fin (m_box + 2) → Fin M := fun j i => B (π j) i
    have hB' : ∀ j, StrictMono (B' j) := fun j => hB (π j)
    obtain ⟨hM2, hdom, off, hoff, hwit⟩ := hHQ.box_cond B' hB'
    have hm : 1 ≤ m_box := by have := hHQ.hm_box; have := mCoreHQ_ge_25; omega
    -- Box scales are identical under coordinate permutation `z ↦ z ∘ π` (a bijection on `Fin 3 → Fin m_box`)!
    have hA0_eq : A0Box hm (fun x b => E (fun j => x (π j)) b) (fun j i => B j ⟨i.1 + 1, by omega⟩) =
        A0Box hm E (fun j i => B' j ⟨i.1 + 1, by omega⟩) := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun z _ => ?_
        have := le_A0Box hm E (fun j i => B' j ⟨i.1 + 1, by omega⟩) (fun j => z (π j))
        simpa [boxNorthNorm, B'] using this
      · refine Finset.sup'_le _ _ fun z _ => ?_
        have := le_A0Box hm (fun x b => E (fun j => x (π j)) b) (fun j i => B j ⟨i.1 + 1, by omega⟩) (fun j => z (π.symm j))
        simpa [boxNorthNorm, B'] using this
    have hM2_eq : M2Box hm (fun x b => E (fun j => x (π j)) b) (fun j i => B j ⟨i.1 + 1, by omega⟩) =
        M2Box hm E (fun j i => B' j ⟨i.1 + 1, by omega⟩) := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun z _ => ?_
        have := le_M2Box hm E (fun j i => B' j ⟨i.1 + 1, by omega⟩) (fun j => z (π j))
        simpa [boxNorthNorm, B'] using this
      · refine Finset.sup'_le _ _ fun z _ => ?_
        have := le_M2Box hm (fun x b => E (fun j => x (π j)) b) (fun j i => B j ⟨i.1 + 1, by omega⟩) (fun j => z (π.symm j))
        simpa [boxNorthNorm, B'] using this
    have ha4_eq : a4Box hm (fun x b => E (fun j => x (π j)) b) (fun j i => B j ⟨i.1 + 1, by omega⟩) =
        a4Box hm E (fun j i => B' j ⟨i.1 + 1, by omega⟩) := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun z _ => ?_
        have := le_a4Box hm E (fun j i => B' j ⟨i.1 + 1, by omega⟩) (fun j => z (π j))
        simpa [boxNorthNorm, B'] using this
      · refine Finset.sup'_le _ _ fun z _ => ?_
        have := le_a4Box hm (fun x b => E (fun j => x (π j)) b) (fun j i => B j ⟨i.1 + 1, by omega⟩) (fun j => z (π.symm j))
        simpa [boxNorthNorm, B'] using this
    dsimp only
    rw [hA0_eq, hM2_eq, ha4_eq]
    refine ⟨hM2, hdom, fun j => off (π.symm j), fun j => hoff (π.symm j), fun y z hy ⟨z', hz'⟩ u hu hsep => ?_⟩
    have hy' : ∀ j, y (π j) ≤ B' j ⟨off j + (mCoreHQ - 1) + 1, by have := hoff j; have := mCoreHQ_ge_25; omega⟩ := fun j => by
      have h1 := hy (π j); simpa [B'] using h1
    have hz'' : ∃ z'' : Fin 3 → Fin mCoreHQ, ∀ j,
        B' j ⟨off j + (z'' j).1 + 1, by have := hoff j; have := (z'' j).2; omega⟩ ≤ z (π j) :=
      ⟨fun j => z' (π j), fun j => by have h1 := hz' (π j); simpa [B'] using h1⟩
    exact hwit (fun j => y (π j)) (fun j => z (π j)) hy' hz'' u hu hsep

/-- Dip-immunity of `P_wide = npDiff P_lo P_hi` from EITHER two edges with disjoint dip annuli
(`10^10 * ρ_Δ(e₁) < ρ_Δ(e₂)`) OR one edge with `ρ_Δ(e_sup) ≤ 10^30 * ρ_Δ(e₁)` where `e_sup ⊂ B_sup_int`
captures `M2Box(B_sup) ≤ 9 * a2(e_sup)`. -/
lemma hquad_dip_immunity_of_witness_edges {T : UltraTree} {m_box M : ℕ}
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    (hHQ : IsHQuad T m_box M E)
    (B_sup : Fin 3 → Fin (m_box + 2) → Fin M) (hB_sup : ∀ j, StrictMono (B_sup j))
    (P_lo P_hi : Fin 3 → Fin M)
    (d_mid q_pos : T.carrier) (hd_nn : 0 ≤ d_mid) (hq_pos : 0 < q_pos)
    (h_disjoint_or_const :
      (∃ (u₁ v₁ u₂ v₂ : Fin 3 → Fin M),
        P_lo ≤ u₁ ∧ u₁ ≤ v₁ ∧ v₁ ≤ P_hi ∧ P_lo ≤ u₂ ∧ u₂ ≤ v₂ ∧ v₂ ≤ P_hi ∧
        a0Edge (E u₁ true) (E v₁ true) ≤ d_mid ∧ q_pos ≤ a2Edge (E u₁ true) (E v₁ true) ∧
        a0Edge (E u₁ true) (E v₁ true) * supportMaxDiff (E u₁ true) (E v₁ true) ≤
          (1 / 10 ^ 10 : T.carrier) * a2Edge (E u₁ true) (E v₁ true) ^ 2 ∧
        a0Edge (E u₂ true) (E v₂ true) ≤ d_mid ∧ q_pos ≤ a2Edge (E u₂ true) (E v₂ true) ∧
        a0Edge (E u₂ true) (E v₂ true) * supportMaxDiff (E u₂ true) (E v₂ true) ≤
          (1 / 10 ^ 10 : T.carrier) * a2Edge (E u₂ true) (E v₂ true) ^ 2 ∧
        (10 ^ 10 : T.carrier) * sqrtU T (a2Edge (E u₁ true) (E v₁ true) / supportMaxDiff (E u₁ true) (E v₁ true)) <
          sqrtU T (a2Edge (E u₂ true) (E v₂ true) / supportMaxDiff (E u₂ true) (E v₂ true))) ∨
      (∃ (u₁ v₁ : Fin 3 → Fin M) (z_lo z_hi : Fin 3 → Fin m_box),
        P_lo ≤ u₁ ∧ u₁ ≤ v₁ ∧ v₁ ≤ P_hi ∧ z_lo ≤ z_hi ∧
        a0Edge (E u₁ true) (E v₁ true) ≤ d_mid ∧ q_pos ≤ a2Edge (E u₁ true) (E v₁ true) ∧
        a0Edge (E u₁ true) (E v₁ true) * supportMaxDiff (E u₁ true) (E v₁ true) ≤
          (1 / 10 ^ 10 : T.carrier) * a2Edge (E u₁ true) (E v₁ true) ^ 2 ∧
        let hm : 1 ≤ m_box := by have := hHQ.hm_box; have := mCoreHQ_ge_25; omega
        let B_sup_int : Fin 3 → Fin m_box → Fin M := fun j i => B_sup j ⟨i.1 + 1, by omega⟩
        let e_lo := E (fun j => B_sup_int j (z_lo j)) true
        let e_hi := E (fun j => B_sup_int j (z_hi j)) true
        M2Box hm E B_sup_int ≤ 10 * a2Edge e_lo e_hi ∧
        sqrtU T (a2Edge e_lo e_hi / supportMaxDiff e_lo e_hi) ≤
          (10 ^ 30 : T.carrier) * sqrtU T (a2Edge (E u₁ true) (E v₁ true) / supportMaxDiff (E u₁ true) (E v₁ true)))) :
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
  set B_sup_int : Fin 3 → Fin m_box → Fin M := fun j i => B_sup j ⟨i.1 + 1, by omega⟩
  have hB_sup_int : ∀ j, StrictMono (B_sup_int j) := fun j a b hab => hB_sup j (by simp only [Fin.lt_def] at hab ⊢; omega)
  dsimp only
  intro φ hφ_lo hφ_inf hφ_loc
  have hφ_fifth : |φ| ≤ (1 / 5 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hφ_inf) (1 / 5) (by norm_num)
    rw [map_div₀, map_one, map_ofNat] at h; exact h.le
  have hdom_sub : ∀ (u v : Fin 3 → Fin M), P_lo ≤ u → u ≤ v → v ≤ P_hi →
      npDiff (E u true) (E v true) φ ≤ npDiff (E P_lo true) (E P_hi true) φ := fun u v h1 _ h3 => by
    have ha := (subset_iff_supportTheta_le T _ _).mp (hmono P_lo u h1) (piU T / 2 + φ)
    have hb := (subset_iff_supportTheta_le T _ _).mp (hmono v P_hi h3) (piU T / 2 + φ)
    unfold npDiff; linarith
  rcases h_disjoint_or_const with
    ⟨u₁, v₁, u₂, v₂, h1a, h1b, h1c, h2a, h2b, h2c, ha0_1, ha2_1, hdom1, ha0_2, ha2_2, hdom2, hrat⟩ |
    ⟨u₁, v₁, z_lo, z_hi, h1a, h1b, h1c, hz_le, ha0_1, ha2_1, hdom1, hM2_le9, hrat_sup⟩
  · -- Disjoint dip annuli: either `|φ| ≤ ρ₂ / 1000` (inner zone of `e₂`) or `500 ρ₁ ≤ |φ|` (outer zone of `e₁`)!
    have hdip1 := lem_4_3_two_zone_dip (E u₁ true) (E v₁ true) sB hsB0 hsB_small
      (hmono u₁ v₁ h1b) (hHQ.sliceB_disk v₁) (hnd u₁) (hnd v₁) (lt_of_lt_of_le hq_pos ha2_1) hdom1
    have hdip2 := lem_4_3_two_zone_dip (E u₂ true) (E v₂ true) sB hsB0 hsB_small
      (hmono u₂ v₂ h2b) (hHQ.sliceB_disk v₂) (hnd u₂) (hnd v₂) (lt_of_lt_of_le hq_pos ha2_2) hdom2
    set ρ₁ := sqrtU T (a2Edge (E u₁ true) (E v₁ true) / supportMaxDiff (E u₁ true) (E v₁ true))
    set ρ₂ := sqrtU T (a2Edge (E u₂ true) (E v₂ true) / supportMaxDiff (E u₂ true) (E v₂ true))
    by_cases hφ_in2 : |φ| ≤ ρ₂ / 1000
    · have hlow2 : 60 * sqrtU T (a0Edge (E u₂ true) (E v₂ true) / a2Edge (E u₂ true) (E v₂ true)) ≤ |φ| := by
        have hdiv : a0Edge (E u₂ true) (E v₂ true) / a2Edge (E u₂ true) (E v₂ true) ≤ d_mid / q_pos := by
          rw [div_le_div_iff₀ (lt_of_lt_of_le hq_pos ha2_2) hq_pos]
          have ha0_nn : 0 ≤ a0Edge (E u₂ true) (E v₂ true) := by
            rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp (hmono u₂ v₂ h2b) (0, 1)]
          exact mul_le_mul ha0_2 ha2_2 hq_pos.le hd_nn
        have hs := sqrtU_le_sqrtU T hdiv
        linarith only [hφ_lo, hs]
      have hge := hdip2.1 φ hlow2 hφ_in2
      have hsub := hdom_sub u₂ v₂ h2a h2b h2c
      have hq_le : (1 / 8 : T.carrier) * q_pos * φ ^ 2 ≤ (1 / 8 : T.carrier) * a2Edge (E u₂ true) (E v₂ true) * φ ^ 2 := by
        nlinarith only [ha2_2, sq_nonneg φ]
      linarith only [hge, hsub, hq_le]
    · push Not at hφ_in2
      have hφ_out1 : 500 * ρ₁ ≤ |φ| := by
        have hρ1_nn : 0 ≤ ρ₁ := sqrtU_nonneg _ _
        nlinarith only [hrat, hφ_in2, hρ1_nn]
      have hge := hdip1.2.1 φ hφ_out1 hφ_fifth
      have hsub := hdom_sub u₁ v₁ h1a h1b h1c
      have hq_le : (1 / 8 : T.carrier) * q_pos * φ ^ 2 ≤ 10 * a2Edge (E u₁ true) (E v₁ true) * φ ^ 2 := by
        nlinarith only [ha2_1, hq_pos, sq_nonneg φ]
      linarith only [hge, hsub, hq_le]
  · -- Constant ratio band `(0, 0, 0)`: `|φ| ≪ ρ_sup ≤ 10^30 ρ₁` ⇒ `|φ| ≤ ρ₁ / 1000` (inner zone of `e₁`)!
    obtain ⟨hM2_sup_pos, hdom_sup, _⟩ := hHQ.box_cond B_sup hB_sup
    set e_lo := E (fun j => B_sup_int j (z_lo j)) true
    set e_hi := E (fun j => B_sup_int j (z_hi j)) true
    obtain ⟨_, _, _, hΔ_sup_le, _⟩ := box_edge_basic_bounds hm hB_sup_int hmono hHQ.sliceB_disk
      hsB0 hsB_inf hnd hM2_sup_pos hdom_sup hz_le
    have ha2_sup_pos : 0 < a2Edge e_lo e_hi := by linarith only [hM2_sup_pos, hM2_le9]
    have hΔ_sup_pos : 0 < supportMaxDiff e_lo e_hi := by
      have h2 := (nearDisk_deriv4_le_scale e_lo e_hi sB hsB0 (by linarith)
        (hmono _ _ fun j => (hB_sup_int j).monotone (hz_le j)) (hHQ.sliceB_disk _) (hnd _) (hnd _) (piU T / 2)).1
      have heq : e_hi.supportDeriv2 (piU T / 2) - e_lo.supportDeriv2 (piU T / 2) = 2 * a2Edge e_lo e_hi := by
        unfold a2Edge npDiff2; simp only [add_zero]; ring
      rw [heq, abs_of_pos (by linarith)] at h2; linarith
    have hdip1 := lem_4_3_two_zone_dip (E u₁ true) (E v₁ true) sB hsB0 hsB_small
      (hmono u₁ v₁ h1b) (hHQ.sliceB_disk v₁) (hnd u₁) (hnd v₁) (lt_of_lt_of_le hq_pos ha2_1) hdom1
    set ρ₁ := sqrtU T (a2Edge (E u₁ true) (E v₁ true) / supportMaxDiff (E u₁ true) (E v₁ true))
    set ρ_sup := sqrtU T (a2Edge e_lo e_hi / supportMaxDiff e_lo e_hi)
    have hφ_in1 : |φ| ≤ ρ₁ / 1000 := by
      by_cases hφ0 : φ = 0
      · rw [hφ0, abs_zero]; exact div_nonneg (sqrtU_nonneg _ _) (by norm_num)
      -- Show `Δ_sup * φ² ≤ 10⁻⁷⁰ * a2_sup`!
      have hφ2_pos : 0 < φ ^ 2 := sq_pos_of_ne_zero hφ0
      have hA0_lt : A0Box hm E B_sup_int < M2Box hm E B_sup_int := by
        have h := isLittleO_lt_mul_of_pos hdom_sup (add_nonneg (A0Box_nonneg hm hmono B_sup_int hB_sup_int) (sqrtU_nonneg _ _))
          hM2_sup_pos zero_lt_one
        rw [map_one, one_mul] at h; linarith [sqrtU_nonneg T (a4Box hm E B_sup_int * A0Box hm E B_sup_int)]
      have hφ2_tiny : φ ^ 2 < (1 / 10 ^ 75 : T.carrier) := by
        have h := (isInfinitesimal_iff_lt.mp hφ_inf) (1 / 10 ^ 38) (by norm_num)
        rw [map_div₀, map_one, map_pow, map_ofNat] at h
        have hsq := pow_le_pow_left₀ (abs_nonneg φ) h.le 2
        rw [sq_abs] at hsq
        have hp : ((1 / 10 ^ 38 : T.carrier)) ^ 2 < 1 / 10 ^ 75 := by norm_num
        linarith only [hsq, hp]
      have ha4_φ2 : a4Box hm E B_sup_int * φ ^ 2 < (1 / 10 ^ 75 : T.carrier) * M2Box hm E B_sup_int := by
        have h := isLittleO_lt_mul_of_pos hφ_loc (mul_nonneg (a4Box_nonneg hm hmono B_sup_int hB_sup_int) (sq_nonneg φ))
          hM2_sup_pos (by norm_num : (0 : ℝ) < 1 / 10 ^ 75)
        rwa [map_div₀, map_one, map_pow, map_ofNat] at h
      have hΔφ2 : supportMaxDiff e_lo e_hi * φ ^ 2 ≤ (1 / 10 ^ 70 : T.carrier) * a2Edge e_lo e_hi := by
        have h1 := mul_le_mul_of_nonneg_right hΔ_sup_le hφ2_pos.le
        have h2 : 20 * (A0Box hm E B_sup_int + M2Box hm E B_sup_int / 4) * φ ^ 2 ≤
            (25 / 10 ^ 75 : T.carrier) * M2Box hm E B_sup_int := by
          have hA : 20 * (A0Box hm E B_sup_int + M2Box hm E B_sup_int / 4) ≤ 25 * M2Box hm E B_sup_int := by
            linarith only [hA0_lt, hM2_sup_pos]
          nlinarith only [hA, hφ2_tiny, hφ2_pos, hM2_sup_pos]
        have h3 : 20 * (a4Box hm E B_sup_int * φ ^ 2) ≤ (20 / 10 ^ 75 : T.carrier) * M2Box hm E B_sup_int := by
          linarith only [ha4_φ2]
        nlinarith only [h1, h2, h3, hM2_le9, hM2_sup_pos, ha2_sup_pos]
      have hφ_le_sup : |φ| ≤ (1 / 10 ^ 35 : T.carrier) * ρ_sup := by
        have hdiv : φ ^ 2 ≤ (1 / 10 ^ 70 : T.carrier) * (a2Edge e_lo e_hi / supportMaxDiff e_lo e_hi) := by
          rw [mul_div_assoc', le_div_iff₀ hΔ_sup_pos]; linarith only [hΔφ2]
        have hsq : ((1 / 10 ^ 35 : T.carrier) * ρ_sup) ^ 2 =
            (1 / 10 ^ 70 : T.carrier) * (a2Edge e_lo e_hi / supportMaxDiff e_lo e_hi) := by
          rw [mul_pow, sqrtU_sq T (div_nonneg ha2_sup_pos.le hΔ_sup_pos.le)]; norm_num
        rw [← sq_abs φ] at hdiv
        nlinarith only [hdiv, hsq, abs_nonneg φ, sqrtU_nonneg T (a2Edge e_lo e_hi / supportMaxDiff e_lo e_hi)]
      nlinarith only [hφ_le_sup, hrat_sup, sqrtU_nonneg T (a2Edge (E u₁ true) (E v₁ true) / supportMaxDiff (E u₁ true) (E v₁ true))]
    have hlow1 : 60 * sqrtU T (a0Edge (E u₁ true) (E v₁ true) / a2Edge (E u₁ true) (E v₁ true)) ≤ |φ| := by
      have hdiv : a0Edge (E u₁ true) (E v₁ true) / a2Edge (E u₁ true) (E v₁ true) ≤ d_mid / q_pos := by
        rw [div_le_div_iff₀ (lt_of_lt_of_le hq_pos ha2_1) hq_pos]
        have ha0_nn : 0 ≤ a0Edge (E u₁ true) (E v₁ true) := by
          rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp (hmono u₁ v₁ h1b) (0, 1)]
        exact mul_le_mul ha0_1 ha2_1 hq_pos.le hd_nn
      have hs := sqrtU_le_sqrtU T hdiv
      linarith only [hφ_lo, hs]
    have hge := hdip1.1 φ hlow1 hφ_in1
    have hsub := hdom_sub u₁ v₁ h1a h1b h1c
    have hq_le : (1 / 8 : T.carrier) * q_pos * φ ^ 2 ≤ (1 / 8 : T.carrier) * a2Edge (E u₁ true) (E v₁ true) * φ ^ 2 := by
      nlinarith only [ha2_1, sq_nonneg φ]
    linarith only [hge, hsub, hq_le]

/-- For any `(m_box + 2)³`-box `B` in an `IsHQuad` grid where `h₀(z) = h_{E(z, B)}(0, 1)` obeys
`IsLexFactor` along `x₁` (`k₀ = 0`, `sgn = 1`, `C₁ ≥ 1000`), `A0Box(B_int) ≤ 3 * S₁(0)` for the
corner `x₁`-unit edge `S₁` at `bot_i(B_int)` (shrinking) or `top_i(B_int)` (growing). -/
lemma hquad_box_A0_le_3_step {T : UltraTree} {m_box M : ℕ}
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    (hHQ : IsHQuad T m_box M E)
    {C₁ : ℝ} {isGrow₀ : Bool} (hC₁ : 1000 ≤ C₁)
    (hlex0 : IsLexFactor T M (fun z => (E z true).supportFn (0, 1)) 0 1 C₁ isGrow₀)
    (B : Fin 3 → Fin (m_box + 2) → Fin M) (hB : ∀ j, StrictMono (B j)) :
    let hm : 1 ≤ m_box := by have := hHQ.hm_box; have := mCoreHQ_ge_25; omega
    let B_int : Fin 3 → Fin m_box → Fin M := fun j i => B j ⟨i.1 + 1, by omega⟩
    let bot_i : Fin 3 → Fin m_box := fun _ => ⟨0, by omega⟩
    let top_i : Fin 3 → Fin m_box := fun _ => ⟨m_box - 1, by omega⟩
    let z_lo : Fin 3 → Fin m_box := if isGrow₀ then Function.update top_i 0 ⟨m_box - 2, by have := hHQ.hm_box; have := mCoreHQ_ge_25; omega⟩ else bot_i
    let z_hi : Fin 3 → Fin m_box := if isGrow₀ then top_i else Function.update bot_i 0 ⟨1, by have := hHQ.hm_box; have := mCoreHQ_ge_25; omega⟩
    A0Box hm E B_int ≤ 3 * a0Edge (E (fun j => B_int j (z_lo j)) true) (E (fun j => B_int j (z_hi j)) true) := by
  have hm25 : 25 ≤ m_box := le_trans mCoreHQ_ge_25 hHQ.hm_box
  have hm : 1 ≤ m_box := by omega
  obtain ⟨sB, hsB0, hsB_inf, hnd⟩ := hHQ.has_sliceB_nearDisk
  have hsB_small : sB ≤ (1 / 100000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num)
    rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h; exact h.le
  have hmono : ∀ u v, u ≤ v → (E u true).toSet ⊆ (E v true).toSet := fun u v huv =>
    (hHQ.order_emb u v true true).mp ⟨huv, Or.inr rfl⟩
  set B_int : Fin 3 → Fin m_box → Fin M := fun j i => B j ⟨i.1 + 1, by omega⟩
  have hB_int : ∀ j, StrictMono (B_int j) := fun j a b hab => hB j (by simp only [Fin.lt_def] at hab ⊢; omega)
  have hlexB := hlex0.restrict (by linarith) B_int hB_int
  let h0B : (Fin 3 → Fin m_box) → T.carrier := fun z => (E (fun j => B_int j (z j)) true).supportFn (0, 1)
  set bot_i : Fin 3 → Fin m_box := fun _ => ⟨0, by omega⟩
  set top_i : Fin 3 → Fin m_box := fun _ => ⟨m_box - 1, by omega⟩
  have hA0_le_span : A0Box hm E B_int ≤ (2 + 40 * sB) * (h0B top_i - h0B bot_i) := by
    refine Finset.sup'_le _ _ fun z _ => ?_
    have hzw : (E (fun j => B_int j (z j)) true).toSet ⊆ (E (fun j => B_int j (top_i j)) true).toSet :=
      hmono _ _ fun j => (hB_int j).monotone (by change (z j).1 ≤ m_box - 1; omega)
    have hbz : (E (fun j => B_int j (bot_i j)) true).toSet ⊆ (E (fun j => B_int j (z j)) true).toSet :=
      hmono _ _ fun j => (hB_int j).monotone (by simp [bot_i, Fin.le_def])
    obtain ⟨_, _, _, hA0_hi, _, _, _, _⟩ := northNorm_dualCoeffs_bridge _ _ sB hsB0 hsB_small hzw
      (hHQ.sliceB_disk _) (hnd _) (hnd _)
    have ha0_eq : a0Edge (E (fun j => B_int j (z j)) true) (E (fun j => B_int j (top_i j)) true) = h0B top_i - h0B z :=
      a0Edge_eq_supportFn _ _
    have hbot_le : h0B bot_i ≤ h0B z := (subset_iff_supportFn_le T _ _).mp hbz (0, 1)
    change (boxNorthNorm hm E B_int z).dualCoeff0 ≤ _ at hA0_hi ⊢
    rw [ha0_eq] at hA0_hi
    nlinarith only [hA0_hi, hbot_le, hsB0, hsB_small]
  have hCm1 : (999 : T.carrier) ≤ ofReal T (C₁ - 1) := by
    have h := (ofReal_le_iff T).mpr (show (999 : ℝ) ≤ C₁ - 1 by linarith)
    rwa [map_ofNat] at h
  have hfrac : ofReal T ((C₁ - 1) / (C₁ - 1 - 1)) ≤ (101 / 100 : T.carrier) := by
    have hR : (C₁ - 1) / (C₁ - 1 - 1) ≤ 101 / 100 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hT := (ofReal_le_iff T).mpr hR
    have hRHS : ofReal T (101 / 100 : ℝ) = (101 / 100 : T.carrier) := by rw [map_div₀, map_ofNat, map_ofNat]
    rwa [hRHS] at hT
  cases hG : isGrow₀ <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · -- Shrinking (`z_lo = bot_i`, `z_hi = update bot_i 0 1`)
    set b1 := Function.update bot_i 0 ⟨1, by omega⟩
    set t1 := Function.update top_i 0 ⟨1, by omega⟩
    have hbot_upd : Function.update bot_i 0 ⟨0, by omega⟩ = bot_i := by
      ext j; by_cases hj : j = 0 <;> simp [bot_i, hj]
    have htop_upd : Function.update top_i 0 ⟨m_box - 1, by omega⟩ = top_i := by
      ext j; by_cases hj : j = 0 <;> simp [top_i, hj]
    have hb1_upd : Function.update b1 0 ⟨1, by omega⟩ = b1 := by
      ext j; by_cases hj : j = 0 <;> simp [b1, hj]
    have htel := hlexB.telescope_le top_i (a := 1) (b := m_box - 1) (by omega) (by omega)
    rw [hG] at htel; simp only [Bool.false_eq_true, ↓reduceIte, one_mul, htop_upd] at htel
    have hsw := (hlexB.slice_diff_lt_step (x := t1) (y := b1) (by simp [t1, b1])).1 (by simp [b1]; omega)
    rw [one_mul, one_mul] at hsw
    have hpow1 := hlexB.step_pow_lt bot_i top_i (t₁ := 0) (t₂ := 1) (by omega) (by omega) (by omega)
    have hpow2 := hlexB.step_pow_lt bot_i b1 (t₁ := 0) (t₂ := 1) (by omega) (by omega) (by omega)
    rw [hG] at hpow1 hpow2; simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Nat.sub_zero, pow_one, hbot_upd, hb1_upd] at hpow1 hpow2
    have hstep_pos : 0 < h0B b1 - h0B bot_i := by
      simpa [h0B, b1, hbot_upd, one_mul] using hlexB.hstep_pos bot_i ⟨0, by omega⟩ (by show 0 + 1 < m_box; omega)
    have hs1_pos : 0 < h0B (Function.update top_i 0 ⟨2, by omega⟩) - h0B t1 := by
      simpa [h0B, t1, one_mul] using hlexB.hstep_pos top_i ⟨1, by omega⟩ (by show 1 + 1 < m_box; omega)
    have hs2_pos : 0 < h0B (Function.update b1 0 ⟨2, by omega⟩) - h0B b1 := by
      simpa [h0B, b1, hb1_upd, one_mul] using hlexB.hstep_pos b1 ⟨1, by omega⟩ (by show 1 + 1 < m_box; omega)
    have htel2 : h0B top_i - h0B t1 ≤ (101 / 100 : T.carrier) * (h0B (Function.update top_i 0 ⟨2, by omega⟩) - h0B t1) :=
      le_trans htel.2 (mul_le_mul_of_nonneg_right hfrac hs1_pos.le)
    have h1_999 : 999 * (h0B (Function.update top_i 0 ⟨2, by omega⟩) - h0B t1) ≤ h0B b1 - h0B bot_i :=
      le_trans (mul_le_mul_of_nonneg_right hCm1 hs1_pos.le) hpow1
    have h2_999 : 999 * (h0B (Function.update b1 0 ⟨2, by omega⟩) - h0B b1) ≤ h0B b1 - h0B bot_i :=
      le_trans (mul_le_mul_of_nonneg_right hCm1 hs2_pos.le) hpow2
    have hb1_upd2 : Function.update b1 0 ⟨(b1 0).1 + 1, by simp [b1]; omega⟩ = Function.update b1 0 ⟨2, by omega⟩ := by
      ext j; by_cases hj : j = 0 <;> simp [b1, hj]
    rw [hb1_upd2] at hsw
    have hspan_le : h0B top_i - h0B bot_i ≤ (11 / 10 : T.carrier) * (h0B b1 - h0B bot_i) := by
      linarith only [htel2, hsw, h1_999, h2_999, hstep_pos]
    rw [a0Edge_eq_supportFn]
    change A0Box hm E B_int ≤ 3 * (h0B b1 - h0B bot_i)
    nlinarith only [hA0_le_span, hspan_le, hstep_pos, hsB0, hsB_small]
  · -- Growing (`z_lo = update top_i 0 (m_box - 2)`, `z_hi = top_i`)
    set tm := Function.update top_i 0 ⟨m_box - 2, by omega⟩
    set t0 := Function.update top_i 0 ⟨0, by omega⟩
    have hbot_upd : Function.update bot_i 0 ⟨0, by omega⟩ = bot_i := by
      ext j; by_cases hj : j = 0 <;> simp [bot_i, hj]
    have htop_upd : Function.update top_i 0 ⟨m_box - 1, by omega⟩ = top_i := by
      ext j; by_cases hj : j = 0 <;> simp [top_i, hj]
    have htel := hlexB.telescope_le top_i (a := 0) (b := m_box - 1) (by omega) (by omega)
    rw [hG] at htel; simp only [↓reduceIte, one_mul, htop_upd] at htel
    have hsw := (hlexB.slice_diff_lt_step (x := t0) (y := bot_i) (by simp [t0, bot_i])).1 (by simp [bot_i]; omega)
    rw [one_mul, one_mul] at hsw
    have hpow := hlexB.step_pow_lt bot_i top_i (t₁ := 0) (t₂ := m_box - 2) (by omega) (by omega) (by omega)
    rw [hG] at hpow; simp only [↓reduceIte, one_mul, Nat.sub_zero, hbot_upd] at hpow
    have hm1_eq : m_box - 2 + 1 = m_box - 1 := by omega
    simp only [hm1_eq, htop_upd] at hpow
    have hstep_pos : 0 < h0B top_i - h0B tm := by
      have := hlexB.hstep_pos top_i ⟨m_box - 2, by omega⟩ (by show m_box - 2 + 1 < m_box; omega)
      simpa [h0B, tm, hm1_eq, htop_upd, one_mul] using this
    have hb0_pos : 0 < h0B (Function.update bot_i 0 ⟨1, by omega⟩) - h0B bot_i := by
      simpa [h0B, hbot_upd, one_mul] using hlexB.hstep_pos bot_i ⟨0, by omega⟩ (by show 0 + 1 < m_box; omega)
    have htel2 : h0B top_i - h0B t0 ≤ (101 / 100 : T.carrier) * (h0B top_i - h0B tm) := by
      have hsub : m_box - 1 - 1 = m_box - 2 := by omega
      simpa [t0, tm, hsub] using le_trans htel.2 (mul_le_mul_of_nonneg_right hfrac hstep_pos.le)
    have hpow_ge : (999 : T.carrier) ≤ ofReal T (C₁ - 1) ^ (m_box - 2) := by
      have h1 : (1 : T.carrier) ≤ ofReal T (C₁ - 1) := by linarith only [hCm1]
      calc (999 : T.carrier) ≤ ofReal T (C₁ - 1) := hCm1
        _ = ofReal T (C₁ - 1) ^ 1 := (pow_one _).symm
        _ ≤ ofReal T (C₁ - 1) ^ (m_box - 2) := pow_le_pow_right₀ h1 (by omega)
    have h1_999 : 999 * (h0B (Function.update bot_i 0 ⟨1, by omega⟩) - h0B bot_i) ≤ h0B top_i - h0B tm :=
      le_trans (mul_le_mul_of_nonneg_right hpow_ge hb0_pos.le) hpow
    have hbot1 : Function.update bot_i 0 ⟨(bot_i 0).1 + 1, by simp [bot_i]; omega⟩ = Function.update bot_i 0 ⟨1, by omega⟩ := by
      ext j; by_cases hj : j = 0 <;> simp [bot_i, hj]
    rw [hbot1] at hsw
    have hspan_le : h0B top_i - h0B bot_i ≤ (11 / 10 : T.carrier) * (h0B top_i - h0B tm) := by
      linarith only [htel2, hsw, h1_999, hstep_pos]
    rw [a0Edge_eq_supportFn]
    change A0Box hm E B_int ≤ 3 * (h0B top_i - h0B tm)
    nlinarith only [hA0_le_span, hspan_le, hstep_pos, hsB0, hsB_small]

/-- For any `(m_box + 2)³`-box `B` in an `IsHQuad` grid where `α₂` obeys `IsLexFactor` along `k₂`
(`sgn = 1`, `C₁ ≥ 1000`), there is a dominant `B_int`-unit `k₂`-edge `z_lo ≤ z_hi` inside `B_int`
(at the top `k₂`-face if growing, bottom `k₂`-face if shrinking) with `M2Box(B_int) ≤ 10 * a2(z_lo → z_hi)`. -/
lemma hquad_box_M2_le_10_step {T : UltraTree} {m_box M : ℕ}
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    (hHQ : IsHQuad T m_box M E)
    {k₂ : Fin 3} {C₁ : ℝ} {isGrow₂ : Bool} (hC₁ : 1000 ≤ C₁)
    (hlex2 : IsLexFactor T M (fun z => (E z true).supportDeriv2 (piU T / 2) / 2) k₂ 1 C₁ isGrow₂)
    (B : Fin 3 → Fin (m_box + 2) → Fin M) (hB : ∀ j, StrictMono (B j)) :
    let hm : 1 ≤ m_box := by have := hHQ.hm_box; have := mCoreHQ_ge_25; omega
    let B_int : Fin 3 → Fin m_box → Fin M := fun j i => B j ⟨i.1 + 1, by omega⟩
    ∃ (z_lo z_hi : Fin 3 → Fin m_box),
      z_lo ≤ z_hi ∧
      (∀ j, j ≠ k₂ → z_lo j = z_hi j) ∧
      (if isGrow₂ then (z_lo k₂).1 = m_box - 2 ∧ (z_hi k₂).1 = m_box - 1
       else (z_lo k₂).1 = 0 ∧ (z_hi k₂).1 = 1) ∧
      M2Box hm E B_int ≤ 10 * a2Edge (E (fun j => B_int j (z_lo j)) true) (E (fun j => B_int j (z_hi j)) true) := by
  have hm25 : 25 ≤ m_box := le_trans mCoreHQ_ge_25 hHQ.hm_box
  have hm : 1 ≤ m_box := by omega
  obtain ⟨sB, hsB0, hsB_inf, hnd⟩ := hHQ.has_sliceB_nearDisk
  have hsB_small : sB ≤ (1 / 100000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num)
    rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h; exact h.le
  have hmono : ∀ u v, u ≤ v → (E u true).toSet ⊆ (E v true).toSet := fun u v huv =>
    (hHQ.order_emb u v true true).mp ⟨huv, Or.inr rfl⟩
  set B_int : Fin 3 → Fin m_box → Fin M := fun j i => B j ⟨i.1 + 1, by omega⟩
  have hB_int : ∀ j, StrictMono (B_int j) := fun j a b hab => hB j (by simp only [Fin.lt_def] at hab ⊢; omega)
  obtain ⟨hM2_pos, hdom, _⟩ := hHQ.box_cond B hB
  have hlexB := hlex2.restrict (by linarith) B_int hB_int
  obtain ⟨σ₂, hσ₂k, hσ₂m⟩ := hlexB.hlex_orthant
  have hσ₂k_true : σ₂ k₂ = true := by simpa using hσ₂k
  let α2B : (Fin 3 → Fin m_box) → T.carrier := fun z => (E (fun j => B_int j (z j)) true).supportDeriv2 (piU T / 2) / 2
  set top_i : Fin 3 → Fin m_box := fun _ => ⟨m_box - 1, by omega⟩
  set min_i : Fin 3 → Fin m_box := fun j => if σ₂ j then ⟨0, by omega⟩ else ⟨m_box - 1, by omega⟩
  let z_lo : Fin 3 → Fin m_box := if isGrow₂ then Function.update top_i k₂ ⟨m_box - 2, by omega⟩ else min_i
  let z_hi : Fin 3 → Fin m_box := if isGrow₂ then top_i else Function.update min_i k₂ ⟨1, by omega⟩
  have hCm1 : (999 : T.carrier) ≤ ofReal T (C₁ - 1) := by
    have h := (ofReal_le_iff T).mpr (show (999 : ℝ) ≤ C₁ - 1 by linarith); rwa [map_ofNat] at h
  have hfrac : ofReal T ((C₁ - 1) / (C₁ - 1 - 1)) ≤ (101 / 100 : T.carrier) := by
    have hR : (C₁ - 1) / (C₁ - 1 - 1) ≤ 101 / 100 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hT := (ofReal_le_iff T).mpr hR
    have hRHS : ofReal T (101 / 100 : ℝ) = (101 / 100 : T.carrier) := by rw [map_div₀, map_ofNat, map_ofNat]
    rwa [hRHS] at hT
  have ha2_eq : ∀ u v : Fin 3 → Fin m_box,
      a2Edge (E (fun j => B_int j (u j)) true) (E (fun j => B_int j (v j)) true) = α2B v - α2B u := fun u v => by
    unfold a2Edge npDiff2 α2B; simp only [add_zero]; ring
  -- Show `∀ z, α2B top_i - α2B z ≤ (11 / 10) * (α2B z_hi - α2B z_lo)`!
  have hall_ub : 0 < α2B z_hi - α2B z_lo ∧ ∀ z : Fin 3 → Fin m_box, α2B top_i - α2B z ≤ (11 / 10 : T.carrier) * (α2B z_hi - α2B z_lo) := by
    cases hG : isGrow₂ <;> simp only [z_lo, z_hi, hG, Bool.false_eq_true, ↓reduceIte]
    · -- Shrinking (`min_i` is global `α2B`-min of `B_int`)
      have hmin_k : min_i k₂ = ⟨0, by omega⟩ := by simp [min_i, hσ₂k_true]
      have hmin_upd : Function.update min_i k₂ ⟨0, by omega⟩ = min_i := by
        ext j; by_cases hj : j = k₂ <;> simp [hmin_k, hj]
      have htop_upd : Function.update top_i k₂ ⟨m_box - 1, by omega⟩ = top_i := by
        ext j; by_cases hj : j = k₂ <;> simp [top_i, hj]
      set m1 := Function.update min_i k₂ ⟨1, by omega⟩
      set t1 := Function.update top_i k₂ ⟨1, by omega⟩
      have hm1_upd : Function.update m1 k₂ ⟨1, by omega⟩ = m1 := by
        ext j; by_cases hj : j = k₂ <;> simp [m1, hj]
      have hstep_pos : 0 < α2B m1 - α2B min_i := by
        simpa [α2B, m1, hmin_upd, one_mul] using hlexB.hstep_pos min_i ⟨0, by omega⟩ (by show 0 + 1 < m_box; omega)
      have htel := hlexB.telescope_le top_i (a := 1) (b := m_box - 1) (by omega) (by omega)
      simp only [hG, Bool.false_eq_true, ↓reduceIte, one_mul, htop_upd] at htel
      have hsw := (hlexB.slice_diff_lt_step (x := t1) (y := m1) (by simp [t1, m1])).1 (by simp [m1]; omega)
      rw [one_mul, one_mul] at hsw
      have hpow1 := hlexB.step_pow_lt min_i top_i (t₁ := 0) (t₂ := 1) (by omega) (by omega) (by omega)
      have hpow2 := hlexB.step_pow_lt min_i m1 (t₁ := 0) (t₂ := 1) (by omega) (by omega) (by omega)
      simp only [hG, Bool.false_eq_true, ↓reduceIte, one_mul, Nat.sub_zero, pow_one, hmin_upd, hm1_upd] at hpow1 hpow2
      have hs1_pos : 0 < α2B (Function.update top_i k₂ ⟨2, by omega⟩) - α2B t1 := by
        simpa [α2B, t1, one_mul] using hlexB.hstep_pos top_i ⟨1, by omega⟩ (by show 1 + 1 < m_box; omega)
      have hs2_pos : 0 < α2B (Function.update m1 k₂ ⟨2, by omega⟩) - α2B m1 := by
        simpa [α2B, m1, hm1_upd, one_mul] using hlexB.hstep_pos m1 ⟨1, by omega⟩ (by show 1 + 1 < m_box; omega)
      have htel2 : α2B top_i - α2B t1 ≤ (101 / 100 : T.carrier) * (α2B (Function.update top_i k₂ ⟨2, by omega⟩) - α2B t1) :=
        le_trans htel.2 (mul_le_mul_of_nonneg_right hfrac hs1_pos.le)
      have h1_999 : 999 * (α2B (Function.update top_i k₂ ⟨2, by omega⟩) - α2B t1) ≤ α2B m1 - α2B min_i :=
        le_trans (mul_le_mul_of_nonneg_right hCm1 hs1_pos.le) hpow1
      have h2_999 : 999 * (α2B (Function.update m1 k₂ ⟨2, by omega⟩) - α2B m1) ≤ α2B m1 - α2B min_i :=
        le_trans (mul_le_mul_of_nonneg_right hCm1 hs2_pos.le) hpow2
      have hm1_upd2 : Function.update m1 k₂ ⟨(m1 k₂).1 + 1, by simp [m1]; omega⟩ = Function.update m1 k₂ ⟨2, by omega⟩ := by
        ext j; by_cases hj : j = k₂ <;> simp [m1, hj]
      rw [hm1_upd2] at hsw
      change α2B t1 - α2B m1 < α2B (Function.update m1 k₂ ⟨2, by omega⟩) - α2B m1 at hsw
      refine ⟨hstep_pos, fun z => ?_⟩
      have hmin_le : α2B min_i ≤ α2B z := by
        apply hσ₂m min_i z; intro j; dsimp only [min_i]
        by_cases hσ : σ₂ j <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte, Fin.le_def] <;> omega
      linarith only [hmin_le, htel2, hsw, h1_999, h2_999, hstep_pos]
    · -- Growing (`top_i` is at the top `k₂`-slice `m_box - 1`)
      set tm := Function.update top_i k₂ ⟨m_box - 2, by omega⟩
      have htop_upd : Function.update top_i k₂ ⟨m_box - 1, by omega⟩ = top_i := by
        ext j; by_cases hj : j = k₂ <;> simp [top_i, hj]
      have hm1_eq : m_box - 2 + 1 = m_box - 1 := by omega
      have hstep_pos : 0 < α2B top_i - α2B tm := by
        have := hlexB.hstep_pos top_i ⟨m_box - 2, by omega⟩ (by show m_box - 2 + 1 < m_box; omega)
        simpa [α2B, tm, hm1_eq, htop_upd, one_mul] using this
      refine ⟨hstep_pos, fun z => ?_⟩
      by_cases htop_s : (z k₂).1 = m_box - 1
      · have hsw := (hlexB.slice_diff_lt_step (x := top_i) (y := z) (by ext; simp [top_i, htop_s])).2 (by dsimp only [top_i]; omega)
        rw [one_mul, one_mul] at hsw
        have htm_eq : Function.update top_i k₂ ⟨(top_i k₂).1 - 1, by have := (top_i k₂).2; omega⟩ = tm := by
          ext j; by_cases hj : j = k₂ <;> simp [tm, top_i, hj] <;> omega
        have hsw' : α2B top_i - α2B z < α2B top_i - α2B tm := by
          simpa [α2B, htm_eq] using hsw
        linarith only [hsw', hstep_pos]
      · set s := (z k₂).1
        have hs_lt : s < m_box - 1 := lt_of_le_of_ne (by omega) htop_s
        have htel := hlexB.telescope_le top_i (a := s) (b := m_box - 1) hs_lt (by omega)
        simp only [hG, ↓reduceIte, one_mul, htop_upd] at htel
        have hsub : m_box - 1 - 1 = m_box - 2 := by omega
        have htel2 : α2B top_i - α2B (Function.update top_i k₂ ⟨s, by omega⟩) ≤
            (101 / 100 : T.carrier) * (α2B top_i - α2B tm) := by
          simpa [tm, hsub] using le_trans htel.2 (mul_le_mul_of_nonneg_right hfrac hstep_pos.le)
        -- Slice width on slice `s`: if `s < m_box - 2`, use `slice_diff_lt_step.1`; if `s = m_box - 2`, use `slice_diff_lt_step.2`!
        have hsw_small : α2B (Function.update top_i k₂ ⟨s, by omega⟩) - α2B z ≤
            (1 / 100 : T.carrier) * (α2B top_i - α2B tm) := by
          by_cases hs_m2 : s = m_box - 2
          · have hsw := (hlexB.slice_diff_lt_step (x := Function.update top_i k₂ ⟨s, by omega⟩) (y := z)
              (by ext; simp [s])).2 (by simp; omega)
            rw [one_mul, one_mul] at hsw
            have hpow := hlexB.step_pow_lt (Function.update top_i k₂ ⟨s, by omega⟩) top_i
              (t₁ := s - 1) (t₂ := m_box - 2) (by omega) (by omega) (by omega)
            simp only [hG, ↓reduceIte, one_mul, hm1_eq, htop_upd, Function.update_idem] at hpow
            have hs1 : s - 1 + 1 = s := by omega
            simp only [hs1, Function.update_idem] at hpow hsw
            have hs_pos : 0 < α2B (Function.update top_i k₂ ⟨s, by omega⟩) - α2B (Function.update top_i k₂ ⟨s - 1, by omega⟩) := by
              simpa [α2B, hs1, Function.update_idem, one_mul] using
                hlexB.hstep_pos (Function.update top_i k₂ ⟨s, by omega⟩) ⟨s - 1, by omega⟩ (by show s - 1 + 1 < m_box; omega)
            have hpow_ge : (999 : T.carrier) ≤ ofReal T (C₁ - 1) ^ (m_box - 2 - (s - 1)) := by
              have h1 : (1 : T.carrier) ≤ ofReal T (C₁ - 1) := by linarith only [hCm1]
              calc (999 : T.carrier) ≤ ofReal T (C₁ - 1) := hCm1
                _ = ofReal T (C₁ - 1) ^ 1 := (pow_one _).symm
                _ ≤ ofReal T (C₁ - 1) ^ (m_box - 2 - (s - 1)) := pow_le_pow_right₀ h1 (by omega)
            have h999 : (999 : T.carrier) * (α2B (Function.update top_i k₂ ⟨s, by omega⟩) - α2B (Function.update top_i k₂ ⟨s - 1, by omega⟩)) ≤
                α2B top_i - α2B tm :=
              le_trans (mul_le_mul_of_nonneg_right hpow_ge hs_pos.le) hpow
            have hsw' : α2B (Function.update top_i k₂ ⟨s, by omega⟩) - α2B z <
                α2B (Function.update top_i k₂ ⟨s, by omega⟩) - α2B (Function.update top_i k₂ ⟨s - 1, by omega⟩) := by
              simpa [α2B, Function.update_self, Function.update_idem] using hsw
            linarith only [hsw', h999, hstep_pos]
          · have hs_lt2 : s < m_box - 2 := by omega
            have hsw := (hlexB.slice_diff_lt_step (x := Function.update top_i k₂ ⟨s, by omega⟩) (y := z)
              (by ext; simp [s])).1 (by show (z k₂).1 + 1 < m_box; omega)
            rw [one_mul, one_mul] at hsw
            have hpow := hlexB.step_pow_lt z top_i (t₁ := s) (t₂ := m_box - 2) hs_lt2 (by omega) (by omega)
            simp only [hG, ↓reduceIte, one_mul, hm1_eq, htop_upd] at hpow
            have hz_upd : Function.update z k₂ ⟨s, by omega⟩ = z := by
              ext j; by_cases hj : j = k₂ <;> simp [s, hj]
            rw [hz_upd] at hpow
            have hs_pos : 0 < α2B (Function.update z k₂ ⟨s + 1, by omega⟩) - α2B z := by
              simpa [α2B, hz_upd, one_mul] using hlexB.hstep_pos z ⟨s, by omega⟩ (by show s + 1 < m_box; omega)
            have hpow_ge : (999 : T.carrier) ≤ ofReal T (C₁ - 1) ^ (m_box - 2 - s) := by
              have h1 : (1 : T.carrier) ≤ ofReal T (C₁ - 1) := by linarith only [hCm1]
              calc (999 : T.carrier) ≤ ofReal T (C₁ - 1) := hCm1
                _ = ofReal T (C₁ - 1) ^ 1 := (pow_one _).symm
                _ ≤ ofReal T (C₁ - 1) ^ (m_box - 2 - s) := pow_le_pow_right₀ h1 (by omega)
            have h999 : (999 : T.carrier) * (α2B (Function.update z k₂ ⟨s + 1, by omega⟩) - α2B z) ≤
                α2B top_i - α2B tm :=
              le_trans (mul_le_mul_of_nonneg_right hpow_ge hs_pos.le) hpow
            have hsw' : α2B (Function.update top_i k₂ ⟨s, by omega⟩) - α2B z <
                α2B (Function.update z k₂ ⟨s + 1, by omega⟩) - α2B z := by
              simpa [α2B, s] using hsw
            linarith only [hsw', h999, hstep_pos]
        linarith only [htel2, hsw_small, hstep_pos]
  -- Deduce `M2Box hm E B_int ≤ 10 * a2Edge(z_lo → z_hi)` via `northNorm_dualCoeffs_bridge` at the maximizer `z_star`!
  refine ⟨z_lo, z_hi, ?_, ?_, ?_, ?_⟩
  · intro j; dsimp only [z_lo, z_hi]; cases isGrow₂ <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · by_cases hj : j = k₂ <;> simp [hj, min_i, hσ₂k_true, Fin.le_def]
    · by_cases hj : j = k₂ <;> simp [hj, top_i, Fin.le_def] <;> omega
  · intro j hj; dsimp only [z_lo, z_hi]; cases isGrow₂ <;> simp [hj]
  · cases isGrow₂ <;> simp [z_lo, z_hi, top_i, min_i, hσ₂k_true]
  · obtain ⟨z_star, _, hmax_eq⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty_iff.mpr ⟨fun _ => ⟨0, by omega⟩⟩)
      (fun z : Fin 3 → Fin m_box => max 0 (boxNorthNorm hm E B_int z).dualCoeff2)
    have hA2_pos : 0 < (boxNorthNorm hm E B_int z_star).dualCoeff2 := by
      have h1 : 0 < max 0 (boxNorthNorm hm E B_int z_star).dualCoeff2 := by
        dsimp only [M2Box] at hM2_pos; rwa [hmax_eq] at hM2_pos
      by_contra hle; push Not at hle; rw [max_eq_left hle] at h1; linarith
    have hM2_eq : M2Box hm E B_int = (boxNorthNorm hm E B_int z_star).dualCoeff2 := by
      change Finset.univ.sup' _ _ = _; rw [hmax_eq, max_eq_right hA2_pos.le]
    have hzw : (E (fun j => B_int j (z_star j)) true).toSet ⊆ (E (fun j => B_int j (top_i j)) true).toSet :=
      hmono _ _ fun j => (hB_int j).monotone (by change (z_star j).1 ≤ m_box - 1; omega)
    obtain ⟨_, _, _, _, _, _, hA2_bnd, _⟩ := northNorm_dualCoeffs_bridge _ _ sB hsB0 hsB_small hzw
      (hHQ.sliceB_disk _) (hnd _) (hnd _)
    obtain ⟨ha0_l, ha4_l, ha2_l, _, _⟩ := box_edge_basic_bounds hm hB_int hmono hHQ.sliceB_disk hsB0 hsB_inf hnd
      hM2_pos hdom (z₁ := z_star) (z₂ := top_i) (fun j => by change (z_star j).1 ≤ m_box - 1; omega)
    have hA0_nn : 0 ≤ A0Box hm E B_int := A0Box_nonneg hm hmono B_int hB_int
    have hdom_tiny := isLittleO_lt_mul_of_pos hdom (add_nonneg hA0_nn (sqrtU_nonneg _ _)) hM2_pos (by norm_num : (0 : ℝ) < 1 / 10000)
    rw [map_div₀, map_one, map_ofNat] at hdom_tiny
    set e1 := E (fun j => B_int j (z_star j)) true
    set e2 := E (fun j => B_int j (top_i j)) true
    have ha0_nn' : 0 ≤ a0Edge e1 e2 := by
      rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hzw (0, 1)]
    have ha4_nn' : 0 ≤ a4Edge e1 e2 := by
      rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T _ _).mp hzw (0, -1)]
    have hsq_le : sqrtU T (a0Edge e1 e2 * (max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2))) ≤ M2Box hm E B_int := by
      have h1 : sqrtU T (a0Edge e1 e2 * a4Edge e1 e2) ≤ sqrtU T (a4Box hm E B_int * A0Box hm E B_int) := by
        rw [mul_comm (a4Box hm E B_int) (A0Box hm E B_int)]
        exact sqrtU_le_sqrtU T (mul_le_mul ha0_l ha4_l ha4_nn' hA0_nn)
      have h2 : max 0 (a2Edge e1 e2) ≤ M2Box hm E B_int / 4 := max_le (by linarith only [hM2_pos]) (abs_le.mp ha2_l).2
      have h3 : a0Edge e1 e2 * (max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2)) ≤ M2Box hm E B_int ^ 2 := by
        nlinarith only [ha0_l, h1, h2, hdom_tiny, ha0_nn', hA0_nn, hM2_pos,
          sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int), sqrtU_nonneg T (a0Edge e1 e2 * a4Edge e1 e2)]
      have hsq := sqrtU_sq T (mul_nonneg ha0_nn' (add_nonneg (le_max_left 0 (a2Edge e1 e2)) (sqrtU_nonneg T (a0Edge e1 e2 * a4Edge e1 e2))))
      nlinarith only [h3, hsq, sqrtU_nonneg T (a0Edge e1 e2 * (max 0 (a2Edge e1 e2) + sqrtU T (a0Edge e1 e2 * a4Edge e1 e2))), hM2_pos]
    have hbd := (abs_le.mp hA2_bnd).2
    change (boxNorthNorm hm E B_int z_star).dualCoeff2 - 8 * a2Edge e1 e2 ≤ _ at hbd
    rw [← hM2_eq] at hbd
    have hub := hall_ub.2 z_star
    rw [← ha2_eq z_star top_i, ← ha2_eq z_lo z_hi] at hub
    change a2Edge e1 e2 ≤ _ at hub
    nlinarith only [hbd, hub, ha0_l, ha2_l, hsq_le, hdom_tiny, hsB0, hsB_small, hM2_pos,
      hA0_nn, sqrtU_nonneg T (a4Box hm E B_int * A0Box hm E B_int), hall_ub.1]

end EllipseOrders
