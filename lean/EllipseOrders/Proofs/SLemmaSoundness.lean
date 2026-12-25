module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Defs.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Track A.3: Exact Integer Sylvester S-Lemma Soundness for `[n]^4` Rational Certificates

Provides:
- `IntEllipse`: 5 integer parameters `(cx, cy, l00, l10, l11)` with shared denominator `d > 0`.
- `Sym3Int`: rescaled pure-`Int` `3 × 3` symmetric matrix `R = d² diag(1, 1, d) Q diag(1, 1, d)`.
- `isPD3Int`: exact pure-`Int` Sylvester test `M1 > 0 ∧ M2 > 0 ∧ M3 > 0`.
- `evalHomInt`: exact pure-`Int` homogeneous evaluation `[U, V, W]ᵀ R [U, V, W]`.
- `slemma_grid4_sound`: proves `HasEllipseGridEmbedding 4 n` directly from:
  1. `∀ x, l00 ≠ 0 ∧ l11 ≠ 0` (non-degenerate filled ellipses),
  2. `∀` covering edges `x ⋖ y`, `∃ lnum > 0`, `isPD3Int (lnum * R_x - lden * R_y) = true`,
  3. `∀` critical pairs `(L_k(t+1), U_k(t))`, `∃` rational witness `(xn/xd, yn/yd)` with
     `evalHomInt R_L < 0 < evalHomInt R_U`.
- `Vec4`, `Vec5`, `Grid44`, `Grid54`: `O(1)` 4-level tuple lookup containers for fast kernel `decide`.
-/

namespace EllipseOrders.Proofs

open EllipseOrders

/-- Exact integer specification of a planar ellipse `(cx/d, cy/d, L/d)` with `A = L Lᵀ`. -/
structure IntEllipse where
  cx : Int
  cy : Int
  l00 : Int
  l10 : Int
  l11 : Int

/-- Symmetric `3 × 3` integer matrix `[[m00, m01, m02], [m01, m11, m12], [m02, m12, m22]]`. -/
structure Sym3Int where
  m00 : Int
  m01 : Int
  m11 : Int
  m02 : Int
  m12 : Int
  m22 : Int

/-- Rescaled pure-`Int` conic matrix `R = d² diag(1, 1, d) Q diag(1, 1, d)` for `IntEllipse`. -/
def buildRInt (d : Int) (e : IntEllipse) : Sym3Int :=
  let r00 := e.l00 * e.l00
  let r01 := e.l00 * e.l10
  let r11 := e.l10 * e.l10 + e.l11 * e.l11
  let ac0 := r00 * e.cx + r01 * e.cy
  let ac1 := r01 * e.cx + r11 * e.cy
  let d2 := d * d
  { m00 := r00
    m01 := r01
    m11 := r11
    m02 := -ac0
    m12 := -ac1
    m22 := e.cx * ac0 + e.cy * ac1 - d2 * d2 }

/-- Pure-`Int` Sylvester positive-definiteness check for `lnum * R_i - lden * R_j`. -/
def checkEdgeInt (lnum lden : Int) (Ri Rj : Sym3Int) : Bool :=
  if lnum ≤ 0 || lden ≤ 0 then false
  else
    let m00 := lnum * Ri.m00 - lden * Rj.m00
    if m00 ≤ 0 then false
    else
      let m01 := lnum * Ri.m01 - lden * Rj.m01
      let m11 := lnum * Ri.m11 - lden * Rj.m11
      let m2 := m00 * m11 - m01 * m01
      if m2 ≤ 0 then false
      else
        let m02 := lnum * Ri.m02 - lden * Rj.m02
        let m12 := lnum * Ri.m12 - lden * Rj.m12
        let m22 := lnum * Ri.m22 - lden * Rj.m22
        let m3 :=
          m00 * (m11 * m22 - m12 * m12) -
          m01 * (m01 * m22 - m12 * m02) +
          m02 * (m01 * m12 - m11 * m02)
        decide (0 < m3)

/-- Exact homogeneous evaluation `[U, V, W]ᵀ R [U, V, W]` in `Int`. -/
def evalHomInt (R : Sym3Int) (U V W : Int) : Int :=
  R.m00 * U * U + 2 * R.m01 * U * V + R.m11 * V * V +
    2 * R.m02 * U * W + 2 * R.m12 * V * W + R.m22 * W * W

/-- Pure-`Int` critical witness check for `p = (xn/xd, yn/yd)` (`xd > 0, yd > 0`). -/
def checkCritInt (d : Int) (Ri Rj : Sym3Int) (xn xd yn yd : Int) : Bool :=
  if xd ≤ 0 || yd ≤ 0 then false
  else
    let U := d * xn * yd
    let V := d * yn * xd
    let W := xd * yd
    decide (evalHomInt Ri U V W < 0) && decide (0 < evalHomInt Rj U V W)

/-- Underlying real planar ellipse set of an `IntEllipse` with denominator `d > 0`. -/
noncomputable def IntEllipse.toRealSet (d : Int) (e : IntEllipse) : Set (ℝ × ℝ) :=
  let dr : ℝ := (d : ℝ)
  let r00 : ℝ := ((e.l00 * e.l00 : Int) : ℝ)
  let r01 : ℝ := ((e.l00 * e.l10 : Int) : ℝ)
  let r11 : ℝ := ((e.l10 * e.l10 + e.l11 * e.l11 : Int) : ℝ)
  ellipseSet ((e.cx : ℝ) / dr) ((e.cy : ℝ) / dr) (r00 / dr ^ 2) (r01 / dr ^ 2) (r11 / dr ^ 2)

/-- Real evaluation `[u, v, w]ᵀ R [u, v, w]` of a `Sym3Int`. -/
def evalHomReal (R : Sym3Int) (u v w : ℝ) : ℝ :=
  (R.m00 : ℝ) * u ^ 2 + 2 * (R.m01 : ℝ) * u * v + (R.m11 : ℝ) * v ^ 2 +
    2 * (R.m02 : ℝ) * u * w + 2 * (R.m12 : ℝ) * v * w + (R.m22 : ℝ) * w ^ 2

lemma intEllipse_isPlanar {d : Int} (hd : 0 < d) (e : IntEllipse)
    (hl00 : e.l00 ≠ 0) (hl11 : e.l11 ≠ 0) :
    IsPlanarEllipse (e.toRealSet d) := by
  have hdr : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  have hl00r : ((e.l00 : ℝ)) ≠ 0 := Int.cast_ne_zero.mpr hl00
  have hl11r : ((e.l11 : ℝ)) ≠ 0 := Int.cast_ne_zero.mpr hl11
  refine ⟨(e.cx : ℝ) / (d : ℝ), (e.cy : ℝ) / (d : ℝ),
    ((e.l00 * e.l00 : Int) : ℝ) / (d : ℝ) ^ 2,
    ((e.l00 * e.l10 : Int) : ℝ) / (d : ℝ) ^ 2,
    ((e.l10 * e.l10 + e.l11 * e.l11 : Int) : ℝ) / (d : ℝ) ^ 2, ?_, ?_, rfl⟩
  · push_cast
    have hsq : 0 < (e.l00 : ℝ) * (e.l00 : ℝ) := by
      rw [← sq]; exact sq_pos_of_ne_zero hl00r
    exact div_pos hsq (sq_pos_of_pos hdr)
  · push_cast
    have hdet :
        ((e.l00 : ℝ) * (e.l00 : ℝ) / (d : ℝ) ^ 2) *
          (((e.l10 : ℝ) * (e.l10 : ℝ) + (e.l11 : ℝ) * (e.l11 : ℝ)) / (d : ℝ) ^ 2) -
        ((e.l00 : ℝ) * (e.l10 : ℝ) / (d : ℝ) ^ 2) ^ 2 =
        ((e.l00 : ℝ) * (e.l11 : ℝ)) ^ 2 / ((d : ℝ) ^ 2) ^ 2 := by
      field_simp; ring
    rw [hdet]
    exact div_pos (sq_pos_of_ne_zero (mul_ne_zero hl00r hl11r)) (sq_pos_of_pos (sq_pos_of_pos hdr))

lemma mem_toRealSet_iff {d : Int} (hd : 0 < d) (e : IntEllipse) (p : ℝ × ℝ) :
    p ∈ e.toRealSet d ↔ evalHomReal (buildRInt d e) ((d : ℝ) * p.1) ((d : ℝ) * p.2) 1 ≤ 0 := by
  have hdr : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  have hd4 : (0 : ℝ) < (d : ℝ) ^ 4 := pow_pos hdr 4
  have hident :
      evalHomReal (buildRInt d e) ((d : ℝ) * p.1) ((d : ℝ) * p.2) 1 =
      (d : ℝ) ^ 4 *
        ((((e.l00 * e.l00 : Int) : ℝ) / (d : ℝ) ^ 2) * (p.1 - (e.cx : ℝ) / (d : ℝ)) ^ 2 +
         2 * (((e.l00 * e.l10 : Int) : ℝ) / (d : ℝ) ^ 2) *
           (p.1 - (e.cx : ℝ) / (d : ℝ)) * (p.2 - (e.cy : ℝ) / (d : ℝ)) +
         (((e.l10 * e.l10 + e.l11 * e.l11 : Int) : ℝ) / (d : ℝ) ^ 2) *
           (p.2 - (e.cy : ℝ) / (d : ℝ)) ^ 2 - 1) := by
    dsimp [evalHomReal, buildRInt]
    push_cast
    have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hdr
    field_simp
    ring
  change (((e.l00 * e.l00 : Int) : ℝ) / (d : ℝ) ^ 2) * (p.1 - (e.cx : ℝ) / (d : ℝ)) ^ 2 +
      2 * (((e.l00 * e.l10 : Int) : ℝ) / (d : ℝ) ^ 2) *
        (p.1 - (e.cx : ℝ) / (d : ℝ)) * (p.2 - (e.cy : ℝ) / (d : ℝ)) +
      (((e.l10 * e.l10 + e.l11 * e.l11 : Int) : ℝ) / (d : ℝ) ^ 2) *
        (p.2 - (e.cy : ℝ) / (d : ℝ)) ^ 2 ≤ 1 ↔ _
  rw [hident]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Core Sylvester 3×3 positive-definiteness identity (completing the square twice). -/
lemma sylvester_pd3_pos {m00 m01 m11 m02 m12 m22 u v : ℝ}
    (h1 : 0 < m00)
    (h2 : 0 < m00 * m11 - m01 ^ 2)
    (h3 : 0 < m00 * (m11 * m22 - m12 ^ 2) - m01 * (m01 * m22 - m12 * m02) +
              m02 * (m01 * m12 - m11 * m02)) :
    0 < m00 * u ^ 2 + 2 * m01 * u * v + m11 * v ^ 2 + 2 * m02 * u + 2 * m12 * v + m22 := by
  let M2 := m00 * m11 - m01 ^ 2
  let M3 := m00 * (m11 * m22 - m12 ^ 2) - m01 * (m01 * m22 - m12 * m02) +
    m02 * (m01 * m12 - m11 * m02)
  have hsq_id :
      m00 * M2 * (m00 * u ^ 2 + 2 * m01 * u * v + m11 * v ^ 2 + 2 * m02 * u + 2 * m12 * v + m22) =
      M2 * (m00 * u + m01 * v + m02) ^ 2 +
      (M2 * v + (m00 * m12 - m01 * m02)) ^ 2 +
      m00 * M3 := by
    dsimp [M2, M3]; ring
  have hpos_rhs : 0 < M2 * (m00 * u + m01 * v + m02) ^ 2 +
      (M2 * v + (m00 * m12 - m01 * m02)) ^ 2 + m00 * M3 := by
    have ha : 0 ≤ M2 * (m00 * u + m01 * v + m02) ^ 2 := by positivity
    have hb : 0 ≤ (M2 * v + (m00 * m12 - m01 * m02)) ^ 2 := sq_nonneg _
    have hc : 0 < m00 * M3 := mul_pos h1 h3
    linarith
  have hmul : 0 < m00 * M2 := mul_pos h1 h2
  nlinarith

lemma checkEdgeInt_sound {d lnum lden : Int} (hd : 0 < d) (ei ej : IntEllipse)
    (hok : checkEdgeInt lnum lden (buildRInt d ei) (buildRInt d ej) = true) :
    ei.toRealSet d ⊆ ej.toRealSet d := by
  dsimp [checkEdgeInt] at hok
  split_ifs at hok with h0 h1 h2
  simp only [decide_eq_true_eq] at hok
  have hlnum_pos : (0 : ℝ) < (lnum : ℝ) := by
    have : ¬(lnum ≤ 0 ∨ lden ≤ 0) := by simpa using h0
    exact Int.cast_pos.mpr (by omega)
  have hlden_pos : (0 : ℝ) < (lden : ℝ) := by
    have : ¬(lnum ≤ 0 ∨ lden ≤ 0) := by simpa using h0
    exact Int.cast_pos.mpr (by omega)
  have hm1 : (0 : ℝ) < ((lnum * (buildRInt d ei).m00 - lden * (buildRInt d ej).m00 : Int) : ℝ) :=
    Int.cast_pos.mpr (by omega)
  let m00 : ℝ := (lnum : ℝ) * ((buildRInt d ei).m00 : ℝ) - (lden : ℝ) * ((buildRInt d ej).m00 : ℝ)
  let m01 : ℝ := (lnum : ℝ) * ((buildRInt d ei).m01 : ℝ) - (lden : ℝ) * ((buildRInt d ej).m01 : ℝ)
  let m11 : ℝ := (lnum : ℝ) * ((buildRInt d ei).m11 : ℝ) - (lden : ℝ) * ((buildRInt d ej).m11 : ℝ)
  let m02 : ℝ := (lnum : ℝ) * ((buildRInt d ei).m02 : ℝ) - (lden : ℝ) * ((buildRInt d ej).m02 : ℝ)
  let m12 : ℝ := (lnum : ℝ) * ((buildRInt d ei).m12 : ℝ) - (lden : ℝ) * ((buildRInt d ej).m12 : ℝ)
  let m22 : ℝ := (lnum : ℝ) * ((buildRInt d ei).m22 : ℝ) - (lden : ℝ) * ((buildRInt d ej).m22 : ℝ)
  have hm1' : 0 < m00 := by push_cast at hm1; exact hm1
  have hm2 : 0 < m00 * m11 - m01 ^ 2 := by
    have h2' : (0 : ℝ) <
        (((lnum * (buildRInt d ei).m00 - lden * (buildRInt d ej).m00) *
          (lnum * (buildRInt d ei).m11 - lden * (buildRInt d ej).m11) -
          (lnum * (buildRInt d ei).m01 - lden * (buildRInt d ej).m01) *
          (lnum * (buildRInt d ei).m01 - lden * (buildRInt d ej).m01) : Int) : ℝ) :=
      Int.cast_pos.mpr (by omega)
    push_cast at h2'
    dsimp [m00, m01, m11]; linarith [sq m01]
  have hm3 : 0 < m00 * (m11 * m22 - m12 ^ 2) - m01 * (m01 * m22 - m12 * m02) +
      m02 * (m01 * m12 - m11 * m02) := by
    have h3' : (0 : ℝ) <
        (((lnum * (buildRInt d ei).m00 - lden * (buildRInt d ej).m00) *
          ((lnum * (buildRInt d ei).m11 - lden * (buildRInt d ej).m11) *
           (lnum * (buildRInt d ei).m22 - lden * (buildRInt d ej).m22) -
           (lnum * (buildRInt d ei).m12 - lden * (buildRInt d ej).m12) *
           (lnum * (buildRInt d ei).m12 - lden * (buildRInt d ej).m12)) -
          (lnum * (buildRInt d ei).m01 - lden * (buildRInt d ej).m01) *
          ((lnum * (buildRInt d ei).m01 - lden * (buildRInt d ej).m01) *
           (lnum * (buildRInt d ei).m22 - lden * (buildRInt d ej).m22) -
           (lnum * (buildRInt d ei).m12 - lden * (buildRInt d ej).m12) *
           (lnum * (buildRInt d ei).m02 - lden * (buildRInt d ej).m02)) +
          (lnum * (buildRInt d ei).m02 - lden * (buildRInt d ej).m02) *
          ((lnum * (buildRInt d ei).m01 - lden * (buildRInt d ej).m01) *
           (lnum * (buildRInt d ei).m12 - lden * (buildRInt d ej).m12) -
           (lnum * (buildRInt d ei).m11 - lden * (buildRInt d ej).m11) *
           (lnum * (buildRInt d ei).m02 - lden * (buildRInt d ej).m02)) : Int) : ℝ) :=
      Int.cast_pos.mpr hok
    push_cast at h3'
    have heq :
        m00 * (m11 * m22 - m12 ^ 2) - m01 * (m01 * m22 - m12 * m02) +
          m02 * (m01 * m12 - m11 * m02) =
        m00 * (m11 * m22 - m12 * m12) - m01 * (m01 * m22 - m12 * m02) +
          m02 * (m01 * m12 - m11 * m02) := by ring
    rw [heq]; exact h3'
  intro p hp
  rw [mem_toRealSet_iff hd ei p] at hp
  rw [mem_toRealSet_iff hd ej p]
  have hpd := sylvester_pd3_pos (u := (d : ℝ) * p.1) (v := (d : ℝ) * p.2) hm1' hm2 hm3
  have hdiff :
      (lnum : ℝ) * evalHomReal (buildRInt d ei) ((d : ℝ) * p.1) ((d : ℝ) * p.2) 1 -
      (lden : ℝ) * evalHomReal (buildRInt d ej) ((d : ℝ) * p.1) ((d : ℝ) * p.2) 1 =
      m00 * ((d : ℝ) * p.1) ^ 2 + 2 * m01 * ((d : ℝ) * p.1) * ((d : ℝ) * p.2) +
      m11 * ((d : ℝ) * p.2) ^ 2 + 2 * m02 * ((d : ℝ) * p.1) +
      2 * m12 * ((d : ℝ) * p.2) + m22 := by
    dsimp [evalHomReal, m00, m01, m11, m02, m12, m22]; ring
  nlinarith

lemma checkCritInt_sound {d : Int} (hd : 0 < d) (ei ej : IntEllipse) (xn xd yn yd : Int)
    (hok : checkCritInt d (buildRInt d ei) (buildRInt d ej) xn xd yn yd = true) :
    ¬ (ei.toRealSet d ⊆ ej.toRealSet d) := by
  dsimp [checkCritInt] at hok
  split_ifs at hok with h0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hxd : (0 : ℝ) < (xd : ℝ) := by
    have : ¬(xd ≤ 0 ∨ yd ≤ 0) := by simpa using h0
    exact Int.cast_pos.mpr (by omega)
  have hyd : (0 : ℝ) < (yd : ℝ) := by
    have : ¬(xd ≤ 0 ∨ yd ≤ 0) := by simpa using h0
    exact Int.cast_pos.mpr (by omega)
  have hi_r : (evalHomInt (buildRInt d ei) (d * xn * yd) (d * yn * xd) (xd * yd) : ℝ) < 0 :=
    Int.cast_lt_zero.mpr hok.1
  have hj_r : 0 < (evalHomInt (buildRInt d ej) (d * xn * yd) (d * yn * xd) (xd * yd) : ℝ) :=
    Int.cast_pos.mpr hok.2
  have hscale : ∀ R : Sym3Int,
      (evalHomInt R (d * xn * yd) (d * yn * xd) (xd * yd) : ℝ) =
      ((xd : ℝ) * (yd : ℝ)) ^ 2 *
        evalHomReal R ((d : ℝ) * ((xn : ℝ) / (xd : ℝ))) ((d : ℝ) * ((yn : ℝ) / (yd : ℝ))) 1 := by
    intro R
    dsimp [evalHomInt, evalHomReal]
    push_cast
    have hxd0 : (xd : ℝ) ≠ 0 := ne_of_gt hxd
    have hyd0 : (yd : ℝ) ≠ 0 := ne_of_gt hyd
    field_simp
  rw [hscale] at hi_r hj_r
  have hsq : 0 < ((xd : ℝ) * (yd : ℝ)) ^ 2 := sq_pos_of_pos (mul_pos hxd hyd)
  have hp_in : ((xn : ℝ) / (xd : ℝ), (yn : ℝ) / (yd : ℝ)) ∈ ei.toRealSet d := by
    rw [mem_toRealSet_iff hd ei]; nlinarith
  have hp_out : ((xn : ℝ) / (xd : ℝ), (yn : ℝ) / (yd : ℝ)) ∉ ej.toRealSet d := by
    rw [mem_toRealSet_iff hd ej]; nlinarith
  intro hsub
  exact hp_out (hsub hp_in)

/-- Transitivity of covering edges on `[n]^4` implies monotonicity for all `x ≤ y`. -/
lemma grid4_monotone_of_covering {n : ℕ} {E : (Fin 4 → Fin n) → Set (ℝ × ℝ)}
    (hcov : ∀ (k : Fin 4) (x : Fin 4 → Fin n) (hx : (x k).1 + 1 < n),
      E x ⊆ E (Function.update x k ⟨(x k).1 + 1, hx⟩)) :
    ∀ x y : Fin 4 → Fin n, x ≤ y → E x ⊆ E y := by
  have hstep1 : ∀ (k : Fin 4) (x : Fin 4 → Fin n) (v : Fin n),
      x k ≤ v → E x ⊆ E (Function.update x k v) := by
    intro k x v hle
    -- Induct on `d = v.1 - (x k).1`
    have hmain : ∀ (m : ℕ) (x : Fin 4 → Fin n) (h : (x k).1 + m < n),
        E x ⊆ E (Function.update x k ⟨(x k).1 + m, h⟩) := by
      intro m
      induction m with
      | zero =>
        intro x h
        have heq : Function.update x k ⟨(x k).1 + 0, h⟩ = x := by
          funext i; by_cases hi : i = k
          · subst hi; simp
          · simp [Function.update_of_ne hi]
        rw [heq]
      | succ m ih =>
        intro x h
        have hm : (x k).1 + m < n := by omega
        let x1 := Function.update x k ⟨(x k).1 + m, hm⟩
        have h1 : E x ⊆ E x1 := ih x hm
        have hx1k : (x1 k).1 + 1 < n := by simp [x1]; omega
        have h2 : E x1 ⊆ E (Function.update x1 k ⟨(x1 k).1 + 1, hx1k⟩) := hcov k x1 hx1k
        have heq : Function.update x1 k ⟨(x1 k).1 + 1, hx1k⟩ =
            Function.update x k ⟨(x k).1 + (m + 1), h⟩ := by
          funext i; by_cases hi : i = k
          · subst hi; simp [x1]; omega
          · simp [x1, Function.update_of_ne hi]
        rw [heq] at h2
        exact Set.Subset.trans h1 h2
    have hlt : (x k).1 + (v.1 - (x k).1) < n := by
      have : (x k).1 ≤ v.1 := hle
      have : v.1 < n := v.2
      omega
    have hres := hmain (v.1 - (x k).1) x hlt
    have hv : (⟨(x k).1 + (v.1 - (x k).1), hlt⟩ : Fin n) = v := by
      apply Fin.ext; have : (x k).1 ≤ v.1 := hle; dsimp; omega
    rwa [hv] at hres
  intro x y hxy
  let x1 := Function.update x 0 (y 0)
  let x2 := Function.update x1 1 (y 1)
  let x3 := Function.update x2 2 (y 2)
  let x4 := Function.update x3 3 (y 3)
  have h01 : E x ⊆ E x1 := hstep1 0 x (y 0) (hxy 0)
  have h12 : E x1 ⊆ E x2 := hstep1 1 x1 (y 1) (by simpa [x1] using hxy 1)
  have h23 : E x2 ⊆ E x3 := hstep1 2 x2 (y 2) (by simpa [x2, x1] using hxy 2)
  have h34 : E x3 ⊆ E x4 := hstep1 3 x3 (y 3) (by simpa [x3, x2, x1] using hxy 3)
  have heq : x4 = y := by
    funext i; fin_cases i <;> simp [x4, x3, x2, x1]
  rw [heq] at h34
  exact Set.Subset.trans h01 (Set.Subset.trans h12 (Set.Subset.trans h23 h34))

/-- Monotonicity plus critical-pair non-inclusion implies full order-embedding on `[n]^4`. -/
lemma grid4_embedding_of_covering_and_crit {n : ℕ} (hn : 0 < n)
    {E : (Fin 4 → Fin n) → Set (ℝ × ℝ)}
    (hplan : ∀ x, IsPlanarEllipse (E x))
    (hcov : ∀ (k : Fin 4) (x : Fin 4 → Fin n) (hx : (x k).1 + 1 < n),
      E x ⊆ E (Function.update x k ⟨(x k).1 + 1, hx⟩))
    (hcrit : ∀ (k : Fin 4) (t : ℕ) (ht : t + 1 < n),
      let L : Fin 4 → Fin n := Function.update (fun _ => ⟨0, hn⟩) k ⟨t + 1, ht⟩
      let U : Fin 4 → Fin n := Function.update (fun _ => ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) k ⟨t, Nat.lt_of_succ_lt ht⟩
      ¬ (E L ⊆ E U)) :
    HasEllipseGridEmbedding 4 n := by
  have hmono : ∀ x y : Fin 4 → Fin n, x ≤ y → E x ⊆ E y :=
    grid4_monotone_of_covering hcov
  refine ⟨E, hplan, fun x y => ⟨hmono x y, ?_⟩⟩
  intro hsub
  by_contra hnot
  have hex : ∃ k : Fin 4, (y k).1 < (x k).1 := by
    by_contra hall
    push Not at hall
    exact hnot (fun k => hall k)
  rcases hex with ⟨k, hk⟩
  let t : ℕ := (y k).1
  have ht : t + 1 < n := by
    have : (x k).1 < n := (x k).2
    omega
  let L : Fin 4 → Fin n := Function.update (fun _ => ⟨0, hn⟩) k ⟨t + 1, ht⟩
  let U : Fin 4 → Fin n := Function.update (fun _ => ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) k ⟨t, Nat.lt_of_succ_lt ht⟩
  have hLx : L ≤ x := by
    intro i; by_cases hi : i = k
    · subst hi; simp [L, t]; exact hk
    · simp [L, Function.update_of_ne hi]; exact Nat.zero_le _
  have hyU : y ≤ U := by
    intro i; by_cases hi : i = k
    · subst hi; simp [U, t]
    · simp [U, Function.update_of_ne hi]; exact Nat.le_sub_one_of_lt (y i).2
  exact hcrit k t ht (Set.Subset.trans (hmono L x hLx) (Set.Subset.trans hsub (hmono y U hyU)))

/-! ### `O(1)` 4-Level Tuple Containers (`Vec4`, `Vec5`) for Fast Kernel `decide` -/

abbrev Vec4 (α : Type) := α × α × α × α
abbrev Vec5 (α : Type) := α × α × α × α × α

def Vec4.get {α : Type} (v : Vec4 α) : Fin 4 → α
  | ⟨0, _⟩ => v.1
  | ⟨1, _⟩ => v.2.1
  | ⟨2, _⟩ => v.2.2.1
  | ⟨3, _⟩ => v.2.2.2

def Vec5.get {α : Type} (v : Vec5 α) : Fin 5 → α
  | ⟨0, _⟩ => v.1
  | ⟨1, _⟩ => v.2.1
  | ⟨2, _⟩ => v.2.2.1
  | ⟨3, _⟩ => v.2.2.2.1
  | ⟨4, _⟩ => v.2.2.2.2

abbrev Grid44 (α : Type) := Vec4 (Vec4 (Vec4 (Vec4 α)))
abbrev Grid54 (α : Type) := Vec5 (Vec5 (Vec5 (Vec5 α)))

def Grid44.get {α : Type} (g : Grid44 α) (x : Fin 4 → Fin 4) : α :=
  Vec4.get (Vec4.get (Vec4.get (Vec4.get g (x 0)) (x 1)) (x 2)) (x 3)

def Grid54.get {α : Type} (g : Grid54 α) (x : Fin 4 → Fin 5) : α :=
  Vec5.get (Vec5.get (Vec5.get (Vec5.get g (x 0)) (x 1)) (x 2)) (x 3)

end EllipseOrders.Proofs
