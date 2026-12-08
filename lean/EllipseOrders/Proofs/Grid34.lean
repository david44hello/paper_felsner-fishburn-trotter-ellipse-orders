module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Defs.Core
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Track A.2: Closed-Form Planar Ellipse Embedding of `[3]^4` (`C02`, Proposition 7.1)

Unconditional proof of `prop_7_1_grid_3_4_proved`:
for every `0 < ε ≤ 1/100`, the explicit rank-one quadratic family `grid34Set ε` embeds
`{0, 1, 2}^4` into `(ℰ(ℝ²), ⊆)`, yielding `HasEllipseGridEmbedding 4 3` and
`HasEllipseGridEmbedding 4 2`.
-/

namespace EllipseOrders.Proofs

open EllipseOrders

private lemma grid34_is_ellipse {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ (1 / 100 : ℝ))
    (a : Fin 4 → Fin 3) : IsPlanarEllipse (grid34Set ε a) := by
  have ha0 : (0 : ℝ) ≤ (a 0).1 ∧ ((a 0).1 : ℝ) ≤ 2 := ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.lt_succ_iff.mp (a 0).2⟩
  have ha1 : (0 : ℝ) ≤ (a 1).1 ∧ ((a 1).1 : ℝ) ≤ 2 := ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.lt_succ_iff.mp (a 1).2⟩
  have ha2 : (0 : ℝ) ≤ (a 2).1 ∧ ((a 2).1 : ℝ) ≤ 2 := ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.lt_succ_iff.mp (a 2).2⟩
  have ha3 : (0 : ℝ) ≤ (a 3).1 ∧ ((a 3).1 : ℝ) ≤ 2 := ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.lt_succ_iff.mp (a 3).2⟩
  let Ax : ℝ := 1 - 4 * ε * (((a 0).1 : ℝ) + ((a 2).1 : ℝ))
  let Ay : ℝ := 1 - 4 * ε * (((a 1).1 : ℝ) + ((a 3).1 : ℝ))
  have hAx : 0 < Ax := by dsimp [Ax]; nlinarith
  have hAy : 0 < Ay := by dsimp [Ay]; nlinarith
  let Bx : ℝ := 2 * ε * (((a 0).1 : ℝ) - ((a 2).1 : ℝ))
  let By : ℝ := 2 * ε * (((a 1).1 : ℝ) - ((a 3).1 : ℝ))
  let cx : ℝ := Bx / Ax
  let cy : ℝ := By / Ay
  let R : ℝ := 1 + ε * (((a 0).1 : ℝ) + ((a 1).1 : ℝ) + ((a 2).1 : ℝ) + ((a 3).1 : ℝ)) +
    Ax * cx ^ 2 + Ay * cy ^ 2
  have hR : 0 < R := by
    have : 0 ≤ Ax * cx ^ 2 := by positivity
    have : 0 ≤ Ay * cy ^ 2 := by positivity
    dsimp [R]; nlinarith
  refine ⟨cx, cy, Ax / R, 0, Ay / R, by positivity, ?_, ?_⟩
  · have : 0 < (Ax / R) * (Ay / R) := by positivity
    linarith
  · ext p
    change grid34Quad ε a p ≤ 0 ↔
      (Ax / R) * (p.1 - cx) ^ 2 + 2 * 0 * (p.1 - cx) * (p.2 - cy) + (Ay / R) * (p.2 - cy) ^ 2 ≤ 1
    have hcx : Ax * cx = Bx := mul_div_cancel₀ Bx (ne_of_gt hAx)
    have hcy : Ay * cy = By := mul_div_cancel₀ By (ne_of_gt hAy)
    have hquad_exp : grid34Quad ε a p =
        Ax * p.1 ^ 2 - 2 * Bx * p.1 + Ay * p.2 ^ 2 - 2 * By * p.2 -
          (1 + ε * (((a 0).1 : ℝ) + ((a 1).1 : ℝ) + ((a 2).1 : ℝ) + ((a 3).1 : ℝ))) := by
      dsimp [grid34Quad, Ax, Ay, Bx, By]; ring
    have hident : grid34Quad ε a p = Ax * (p.1 - cx) ^ 2 + Ay * (p.2 - cy) ^ 2 - R := by
      rw [hquad_exp]
      dsimp [R]
      calc Ax * p.1 ^ 2 - 2 * Bx * p.1 + Ay * p.2 ^ 2 - 2 * By * p.2 -
            (1 + ε * (((a 0).1 : ℝ) + ((a 1).1 : ℝ) + ((a 2).1 : ℝ) + ((a 3).1 : ℝ)))
          = Ax * p.1 ^ 2 - 2 * (Ax * cx) * p.1 + Ay * p.2 ^ 2 - 2 * (Ay * cy) * p.2 -
            (1 + ε * (((a 0).1 : ℝ) + ((a 1).1 : ℝ) + ((a 2).1 : ℝ) + ((a 3).1 : ℝ))) := by
              rw [hcx, hcy]
        _ = Ax * (p.1 - cx) ^ 2 + Ay * (p.2 - cy) ^ 2 -
            (1 + ε * (((a 0).1 : ℝ) + ((a 1).1 : ℝ) + ((a 2).1 : ℝ) + ((a 3).1 : ℝ)) +
              Ax * cx ^ 2 + Ay * cy ^ 2) := by ring
    rw [hident]
    have hdiv : (Ax / R) * (p.1 - cx) ^ 2 + 2 * 0 * (p.1 - cx) * (p.2 - cy) +
        (Ay / R) * (p.2 - cy) ^ 2 = (Ax * (p.1 - cx) ^ 2 + Ay * (p.2 - cy) ^ 2) / R := by ring
    rw [hdiv, div_le_one hR]
    constructor <;> intro h <;> linarith

/-- Existence of a positive boundary intercept `r ∈ [1, 1.15]` for a 1D quadratic
`A r² - B r - C = 0` coming from `grid34Quad ε a` along any of the 4 coordinate rays. -/
private lemma ray_intercept_exists {A B C : ℝ}
    (hApos : 0 < A) (hCpos : 0 < C)
    (h1 : A - B - C ≤ 0)
    (h115 : 0 ≤ A * (115 / 100 : ℝ) ^ 2 - B * (115 / 100 : ℝ) - C)
    (_hrhs : 0 ≤ (115 / 100 : ℝ) * (2 * A) - B) :
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ (115 / 100 : ℝ) ∧ A * r ^ 2 - B * r - C = 0 := by
  have hdisc : 0 ≤ B ^ 2 + 4 * A * C := by nlinarith
  let s : ℝ := Real.sqrt (B ^ 2 + 4 * A * C)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = B ^ 2 + 4 * A * C := Real.sq_sqrt hdisc
  let r : ℝ := (B + s) / (2 * A)
  have hroot : A * r ^ 2 - B * r - C = 0 := by
    have h2A : (2 * A) ≠ 0 := ne_of_gt (by linarith)
    have hnum : A * (B + s) ^ 2 - B * (B + s) * (2 * A) - C * (2 * A) ^ 2 = 0 := by
      have hfactor : A * (B + s) ^ 2 - B * (B + s) * (2 * A) - C * (2 * A) ^ 2 =
          A * (s ^ 2 - (B ^ 2 + 4 * A * C)) := by ring
      rw [hfactor, hsq, sub_self, mul_zero]
    have hdiv : A * r ^ 2 - B * r - C =
        (A * (B + s) ^ 2 - B * (B + s) * (2 * A) - C * (2 * A) ^ 2) / (2 * A) ^ 2 := by
      dsimp [r]; field_simp
    rw [hdiv, hnum, zero_div]
  have hge1 : 1 ≤ r := by
    dsimp [r]
    rw [one_le_div (by linarith)]
    have hsq_le : (2 * A - B) ^ 2 ≤ s ^ 2 := by
      have hdiff : B ^ 2 + 4 * A * C - (2 * A - B) ^ 2 = 4 * A * (C + B - A) := by ring
      nlinarith [hsq, hdiff]
    nlinarith
  have hle115 : r ≤ (115 / 100 : ℝ) := by
    dsimp [r]
    rw [div_le_iff₀ (by linarith)]
    have hsq_ge : s ^ 2 ≤ ((115 / 100 : ℝ) * (2 * A) - B) ^ 2 := by
      rw [hsq]
      have : ((115 / 100 : ℝ) * (2 * A) - B) ^ 2 - (B ^ 2 + 4 * A * C) =
          4 * A * (A * (115 / 100 : ℝ) ^ 2 - B * (115 / 100 : ℝ) - C) := by ring
      nlinarith
    nlinarith
  exact ⟨r, hge1, hle115, hroot⟩

private lemma poly_witness_pos {ε r : ℝ} (hε : 0 < ε) (hr1 : 1 ≤ r) (hr2 : r ≤ (115 / 100 : ℝ)) :
    0 < ε * ((2 * r + 1) ^ 2 - 2 * (1 + (1 - 2 * r) ^ 2 + 1)) := by
  have hfact : (2 * r + 1) ^ 2 - 2 * (1 + (1 - 2 * r) ^ 2 + 1) = (2 * r - 1) * (5 - 2 * r) := by ring
  rw [hfact]
  have h1 : 1 ≤ 2 * r - 1 := by linarith
  have h2 : 2 ≤ 5 - 2 * r := by linarith
  have h3 : 0 < (2 * r - 1) * (5 - 2 * r) := by nlinarith
  exact mul_pos hε h3

private lemma sum_diff_lower {d0 d1 d2 d3 r : ℝ}
    (hd0 : 1 ≤ d0) (hd1 : -2 ≤ d1) (hd2 : -2 ≤ d2) (hd3 : -2 ≤ d3) :
    (2 * r + 1) ^ 2 - 2 * (1 + (1 - 2 * r) ^ 2 + 1) ≤
      d0 * (2 * r + 1) ^ 2 + d1 * 1 + d2 * (1 - 2 * r) ^ 2 + d3 * 1 := by
  have hq0 : 0 ≤ (2 * r + 1) ^ 2 := sq_nonneg _
  have hq2 : 0 ≤ (1 - 2 * r) ^ 2 := sq_nonneg _
  nlinarith

private lemma grid34_order {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ (1 / 100 : ℝ))
    (a b : Fin 4 → Fin 3) : a ≤ b ↔ grid34Set ε a ⊆ grid34Set ε b := by
  constructor
  · intro hab p hp
    change grid34Quad ε a p ≤ 0 at hp
    change grid34Quad ε b p ≤ 0
    have h0 : ((a 0).1 : ℝ) ≤ ((b 0).1 : ℝ) := Nat.cast_le.mpr (hab 0)
    have h1 : ((a 1).1 : ℝ) ≤ ((b 1).1 : ℝ) := Nat.cast_le.mpr (hab 1)
    have h2 : ((a 2).1 : ℝ) ≤ ((b 2).1 : ℝ) := Nat.cast_le.mpr (hab 2)
    have h3 : ((a 3).1 : ℝ) ≤ ((b 3).1 : ℝ) := Nat.cast_le.mpr (hab 3)
    have hsum :
        ((a 0).1 : ℝ) * (2 * p.1 + 1) ^ 2 + ((a 1).1 : ℝ) * (2 * p.2 + 1) ^ 2 +
        ((a 2).1 : ℝ) * (-2 * p.1 + 1) ^ 2 + ((a 3).1 : ℝ) * (-2 * p.2 + 1) ^ 2 ≤
        ((b 0).1 : ℝ) * (2 * p.1 + 1) ^ 2 + ((b 1).1 : ℝ) * (2 * p.2 + 1) ^ 2 +
        ((b 2).1 : ℝ) * (-2 * p.1 + 1) ^ 2 + ((b 3).1 : ℝ) * (-2 * p.2 + 1) ^ 2 := by
      have hq0 : 0 ≤ (2 * p.1 + 1) ^ 2 := sq_nonneg _
      have hq1 : 0 ≤ (2 * p.2 + 1) ^ 2 := sq_nonneg _
      have hq2 : 0 ≤ (-2 * p.1 + 1) ^ 2 := sq_nonneg _
      have hq3 : 0 ≤ (-2 * p.2 + 1) ^ 2 := sq_nonneg _
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt hε0)
    dsimp [grid34Quad] at hp ⊢
    linarith
  · intro hsub
    by_contra hnot
    have hex : ∃ k : Fin 4, (b k).1 < (a k).1 := by
      by_contra hall
      push Not at hall
      exact hnot (fun k => hall k)
    rcases hex with ⟨k, hk⟩
    have ha : ∀ i : Fin 4, (0 : ℝ) ≤ (a i).1 ∧ ((a i).1 : ℝ) ≤ 2 :=
      fun i => ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.lt_succ_iff.mp (a i).2⟩
    have hb : ∀ i : Fin 4, (0 : ℝ) ≤ (b i).1 ∧ ((b i).1 : ℝ) ≤ 2 :=
      fun i => ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.lt_succ_iff.mp (b i).2⟩
    have hdiff_k : 1 ≤ ((a k).1 : ℝ) - ((b k).1 : ℝ) := by
      have : (b k).1 + 1 ≤ (a k).1 := hk
      have : ((b k).1 : ℝ) + 1 ≤ ((a k).1 : ℝ) := by exact_mod_cast this
      linarith
    have hdiff_all : ∀ i : Fin 4, -2 ≤ ((a i).1 : ℝ) - ((b i).1 : ℝ) := by
      intro i; linarith [(ha i).1, (hb i).2]
    fin_cases k
    · -- k = 0: witness on +x ray (r, 0)
      dsimp at hdiff_k
      let A := 1 - 4 * ε * (((a 0).1 : ℝ) + ((a 2).1 : ℝ))
      let B := 4 * ε * (((a 0).1 : ℝ) - ((a 2).1 : ℝ))
      let C := 1 + ε * (((a 0).1 : ℝ) + ((a 1).1 : ℝ) + ((a 2).1 : ℝ) + ((a 3).1 : ℝ))
      obtain ⟨r, hr1, hr2, hroot⟩ := ray_intercept_exists (A := A) (B := B) (C := C)
        (by nlinarith [(ha 0).2, (ha 2).2])
        (by nlinarith [(ha 0).1, (ha 1).1, (ha 2).1, (ha 3).1])
        (by have : A - B - C = -ε * (9 * ((a 0).1 : ℝ) + ((a 1).1 : ℝ) + ((a 2).1 : ℝ) + ((a 3).1 : ℝ)) := by dsimp [A, B, C]; ring
            rw [this]; nlinarith [(ha 0).1, (ha 1).1, (ha 2).1, (ha 3).1])
        (by have : A * (115 / 100 : ℝ) ^ 2 - B * (115 / 100 : ℝ) - C =
              3225 / 10000 - ε * (1089 / 100 * ((a 0).1 : ℝ) + ((a 1).1 : ℝ) + 169 / 100 * ((a 2).1 : ℝ) + ((a 3).1 : ℝ)) := by dsimp [A, B, C]; ring
            rw [this]; nlinarith [(ha 0).1, (ha 0).2, (ha 1).1, (ha 1).2, (ha 2).1, (ha 2).2, (ha 3).1, (ha 3).2])
        (by nlinarith [(ha 0).1, (ha 0).2, (ha 2).1, (ha 2).2])
      have hp_a : grid34Quad ε a (r, 0) = 0 := by
        have : grid34Quad ε a (r, 0) = A * r ^ 2 - B * r - C := by dsimp [grid34Quad, A, B, C]; ring
        rw [this, hroot]
      have hp_b : grid34Quad ε b (r, 0) ≤ 0 := hsub (show grid34Quad ε a (r, 0) ≤ 0 by linarith)
      have hstep : grid34Quad ε b (r, 0) - grid34Quad ε a (r, 0) =
          ε * ((((a 0).1 : ℝ) - ((b 0).1 : ℝ)) * (2 * r + 1) ^ 2 +
               (((a 1).1 : ℝ) - ((b 1).1 : ℝ)) * 1 +
               (((a 2).1 : ℝ) - ((b 2).1 : ℝ)) * (1 - 2 * r) ^ 2 +
               (((a 3).1 : ℝ) - ((b 3).1 : ℝ)) * 1) := by
        dsimp [grid34Quad]; ring
      have hlb := mul_le_mul_of_nonneg_left
        (sum_diff_lower (r := r) hdiff_k (hdiff_all 1) (hdiff_all 2) (hdiff_all 3)) (le_of_lt hε0)
      have hpos := poly_witness_pos hε0 hr1 hr2
      linarith
    · -- k = 1: witness on +y ray (0, r)
      dsimp at hdiff_k
      let A := 1 - 4 * ε * (((a 1).1 : ℝ) + ((a 3).1 : ℝ))
      let B := 4 * ε * (((a 1).1 : ℝ) - ((a 3).1 : ℝ))
      let C := 1 + ε * (((a 0).1 : ℝ) + ((a 1).1 : ℝ) + ((a 2).1 : ℝ) + ((a 3).1 : ℝ))
      obtain ⟨r, hr1, hr2, hroot⟩ := ray_intercept_exists (A := A) (B := B) (C := C)
        (by nlinarith [(ha 1).2, (ha 3).2])
        (by nlinarith [(ha 0).1, (ha 1).1, (ha 2).1, (ha 3).1])
        (by have : A - B - C = -ε * (9 * ((a 1).1 : ℝ) + ((a 0).1 : ℝ) + ((a 3).1 : ℝ) + ((a 2).1 : ℝ)) := by dsimp [A, B, C]; ring
            rw [this]; nlinarith [(ha 0).1, (ha 1).1, (ha 2).1, (ha 3).1])
        (by have : A * (115 / 100 : ℝ) ^ 2 - B * (115 / 100 : ℝ) - C =
              3225 / 10000 - ε * (1089 / 100 * ((a 1).1 : ℝ) + ((a 0).1 : ℝ) + 169 / 100 * ((a 3).1 : ℝ) + ((a 2).1 : ℝ)) := by dsimp [A, B, C]; ring
            rw [this]; nlinarith [(ha 0).1, (ha 0).2, (ha 1).1, (ha 1).2, (ha 2).1, (ha 2).2, (ha 3).1, (ha 3).2])
        (by nlinarith [(ha 1).1, (ha 1).2, (ha 3).1, (ha 3).2])
      have hp_a : grid34Quad ε a (0, r) = 0 := by
        have : grid34Quad ε a (0, r) = A * r ^ 2 - B * r - C := by dsimp [grid34Quad, A, B, C]; ring
        rw [this, hroot]
      have hp_b : grid34Quad ε b (0, r) ≤ 0 := hsub (show grid34Quad ε a (0, r) ≤ 0 by linarith)
      have hstep : grid34Quad ε b (0, r) - grid34Quad ε a (0, r) =
          ε * ((((a 1).1 : ℝ) - ((b 1).1 : ℝ)) * (2 * r + 1) ^ 2 +
               (((a 0).1 : ℝ) - ((b 0).1 : ℝ)) * 1 +
               (((a 3).1 : ℝ) - ((b 3).1 : ℝ)) * (1 - 2 * r) ^ 2 +
               (((a 2).1 : ℝ) - ((b 2).1 : ℝ)) * 1) := by
        dsimp [grid34Quad]; ring
      have hlb := mul_le_mul_of_nonneg_left
        (sum_diff_lower (r := r) hdiff_k (hdiff_all 0) (hdiff_all 3) (hdiff_all 2)) (le_of_lt hε0)
      have hpos := poly_witness_pos hε0 hr1 hr2
      linarith
    · -- k = 2: witness on -x ray (-r, 0)
      dsimp at hdiff_k
      let A := 1 - 4 * ε * (((a 0).1 : ℝ) + ((a 2).1 : ℝ))
      let B := 4 * ε * (((a 2).1 : ℝ) - ((a 0).1 : ℝ))
      let C := 1 + ε * (((a 0).1 : ℝ) + ((a 1).1 : ℝ) + ((a 2).1 : ℝ) + ((a 3).1 : ℝ))
      obtain ⟨r, hr1, hr2, hroot⟩ := ray_intercept_exists (A := A) (B := B) (C := C)
        (by nlinarith [(ha 0).2, (ha 2).2])
        (by nlinarith [(ha 0).1, (ha 1).1, (ha 2).1, (ha 3).1])
        (by have : A - B - C = -ε * (9 * ((a 2).1 : ℝ) + ((a 1).1 : ℝ) + ((a 0).1 : ℝ) + ((a 3).1 : ℝ)) := by dsimp [A, B, C]; ring
            rw [this]; nlinarith [(ha 0).1, (ha 1).1, (ha 2).1, (ha 3).1])
        (by have : A * (115 / 100 : ℝ) ^ 2 - B * (115 / 100 : ℝ) - C =
              3225 / 10000 - ε * (1089 / 100 * ((a 2).1 : ℝ) + ((a 1).1 : ℝ) + 169 / 100 * ((a 0).1 : ℝ) + ((a 3).1 : ℝ)) := by dsimp [A, B, C]; ring
            rw [this]; nlinarith [(ha 0).1, (ha 0).2, (ha 1).1, (ha 1).2, (ha 2).1, (ha 2).2, (ha 3).1, (ha 3).2])
        (by nlinarith [(ha 0).1, (ha 0).2, (ha 2).1, (ha 2).2])
      have hp_a : grid34Quad ε a (-r, 0) = 0 := by
        have : grid34Quad ε a (-r, 0) = A * r ^ 2 - B * r - C := by dsimp [grid34Quad, A, B, C]; ring
        rw [this, hroot]
      have hp_b : grid34Quad ε b (-r, 0) ≤ 0 := hsub (show grid34Quad ε a (-r, 0) ≤ 0 by linarith)
      have hstep : grid34Quad ε b (-r, 0) - grid34Quad ε a (-r, 0) =
          ε * ((((a 2).1 : ℝ) - ((b 2).1 : ℝ)) * (2 * r + 1) ^ 2 +
               (((a 1).1 : ℝ) - ((b 1).1 : ℝ)) * 1 +
               (((a 0).1 : ℝ) - ((b 0).1 : ℝ)) * (1 - 2 * r) ^ 2 +
               (((a 3).1 : ℝ) - ((b 3).1 : ℝ)) * 1) := by
        dsimp [grid34Quad]; ring
      have hlb := mul_le_mul_of_nonneg_left
        (sum_diff_lower (r := r) hdiff_k (hdiff_all 1) (hdiff_all 0) (hdiff_all 3)) (le_of_lt hε0)
      have hpos := poly_witness_pos hε0 hr1 hr2
      linarith
    · -- k = 3: witness on -y ray (0, -r)
      dsimp at hdiff_k
      let A := 1 - 4 * ε * (((a 1).1 : ℝ) + ((a 3).1 : ℝ))
      let B := 4 * ε * (((a 3).1 : ℝ) - ((a 1).1 : ℝ))
      let C := 1 + ε * (((a 0).1 : ℝ) + ((a 1).1 : ℝ) + ((a 2).1 : ℝ) + ((a 3).1 : ℝ))
      obtain ⟨r, hr1, hr2, hroot⟩ := ray_intercept_exists (A := A) (B := B) (C := C)
        (by nlinarith [(ha 1).2, (ha 3).2])
        (by nlinarith [(ha 0).1, (ha 1).1, (ha 2).1, (ha 3).1])
        (by have : A - B - C = -ε * (9 * ((a 3).1 : ℝ) + ((a 0).1 : ℝ) + ((a 1).1 : ℝ) + ((a 2).1 : ℝ)) := by dsimp [A, B, C]; ring
            rw [this]; nlinarith [(ha 0).1, (ha 1).1, (ha 2).1, (ha 3).1])
        (by have : A * (115 / 100 : ℝ) ^ 2 - B * (115 / 100 : ℝ) - C =
              3225 / 10000 - ε * (1089 / 100 * ((a 3).1 : ℝ) + ((a 0).1 : ℝ) + 169 / 100 * ((a 1).1 : ℝ) + ((a 2).1 : ℝ)) := by dsimp [A, B, C]; ring
            rw [this]; nlinarith [(ha 0).1, (ha 0).2, (ha 1).1, (ha 1).2, (ha 2).1, (ha 2).2, (ha 3).1, (ha 3).2])
        (by nlinarith [(ha 1).1, (ha 1).2, (ha 3).1, (ha 3).2])
      have hp_a : grid34Quad ε a (0, -r) = 0 := by
        have : grid34Quad ε a (0, -r) = A * r ^ 2 - B * r - C := by dsimp [grid34Quad, A, B, C]; ring
        rw [this, hroot]
      have hp_b : grid34Quad ε b (0, -r) ≤ 0 := hsub (show grid34Quad ε a (0, -r) ≤ 0 by linarith)
      have hstep : grid34Quad ε b (0, -r) - grid34Quad ε a (0, -r) =
          ε * ((((a 3).1 : ℝ) - ((b 3).1 : ℝ)) * (2 * r + 1) ^ 2 +
               (((a 0).1 : ℝ) - ((b 0).1 : ℝ)) * 1 +
               (((a 1).1 : ℝ) - ((b 1).1 : ℝ)) * (1 - 2 * r) ^ 2 +
               (((a 2).1 : ℝ) - ((b 2).1 : ℝ)) * 1) := by
        dsimp [grid34Quad]; ring
      have hlb := mul_le_mul_of_nonneg_left
        (sum_diff_lower (r := r) hdiff_k (hdiff_all 0) (hdiff_all 1) (hdiff_all 2)) (le_of_lt hε0)
      have hpos := poly_witness_pos hε0 hr1 hr2
      linarith

theorem prop_7_1_grid_3_4_proved :
    (∀ ε : ℝ, 0 < ε → ε ≤ (1 / 100 : ℝ) →
      (∀ a : Fin 4 → Fin 3, IsPlanarEllipse (grid34Set ε a)) ∧
      (∀ a b : Fin 4 → Fin 3, a ≤ b ↔ grid34Set ε a ⊆ grid34Set ε b)) ∧
    HasEllipseGridEmbedding 4 3 ∧
    HasEllipseGridEmbedding 4 2 := by
  have hmain : ∀ ε : ℝ, 0 < ε → ε ≤ (1 / 100 : ℝ) →
      (∀ a : Fin 4 → Fin 3, IsPlanarEllipse (grid34Set ε a)) ∧
      (∀ a b : Fin 4 → Fin 3, a ≤ b ↔ grid34Set ε a ⊆ grid34Set ε b) :=
    fun ε hε0 hε => ⟨grid34_is_ellipse hε0 hε, grid34_order hε0 hε⟩
  have h3 : HasEllipseGridEmbedding 4 3 := by
    obtain ⟨hE, hO⟩ := hmain (1 / 100) (by norm_num) (by norm_num)
    exact ⟨grid34Set (1 / 100), hE, hO⟩
  have h2 : HasEllipseGridEmbedding 4 2 := by
    obtain ⟨E, hE, hO⟩ := h3
    let emb : (Fin 4 → Fin 2) → (Fin 4 → Fin 3) := fun x i => Fin.castLE (by omega) (x i)
    refine ⟨fun x => E (emb x), fun x => hE (emb x), fun x y => ?_⟩
    rw [← hO (emb x) (emb y)]
    constructor
    · intro h i; exact h i
    · intro h i; exact h i
  exact ⟨hmain, h3, h2⟩

end EllipseOrders.Proofs
