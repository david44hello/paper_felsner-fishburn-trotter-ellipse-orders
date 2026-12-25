module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Defs.Core
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Track A.1: Collinear-Axis `d = 3` Universality (`C01`, Prop. 1.2) & `Trig_{≤ k}(S¹)` Lower Bound (`C05`, Sec. 8)

Unconditional proofs of:
- `prop_1_2_collinear_3d_proved` (`C01`): every finite poset of order dimension `≤ 3` (and every
  3D grid `[n]^3`) embeds into collinear-axis planar ellipses (`d_max(ℰ(ℝ²)) ≥ 3`).
- `sec_8_trig_k_lower_bound_proved` (`C05`): every finite `(k + 1)`-dimensional poset embeds
  linearly into `(Trig_{≤ k}(S¹), ≤_pt)` for every `k ≥ 1`.
-/

namespace EllipseOrders.Proofs

open EllipseOrders

/-! ### Part 1: Proposition 1.2 (`prop_1_2_collinear_3d_proved`) -/

private lemma collinear_is_planar {E : Set (ℝ × ℝ)} (h : IsCollinearAxisEllipse E) :
    IsPlanarEllipse E := by
  rcases h with ⟨cx, a, b, hb, hba, rfl⟩
  have ha : 0 < a := lt_of_lt_of_le hb hba
  refine ⟨cx, 0, 1 / a ^ 2, 0, 1 / b ^ 2, by positivity, ?_, rfl⟩
  have h1 : 0 < (1 / a ^ 2) * (1 / b ^ 2) := by positivity
  linarith

private lemma collinear_3d_general (α : Type) [Fintype α] [PartialOrder α] (r₁ r₂ r₃ : α → ℕ)
    (h1 : Function.Injective r₁) (h2 : Function.Injective r₂) (h3 : Function.Injective r₃)
    (hord : ∀ x y : α, x ≤ y ↔ r₁ x ≤ r₁ y ∧ r₂ x ≤ r₂ y ∧ r₃ x ≤ r₃ y) :
    ∃ E : α → Set (ℝ × ℝ),
      (∀ x, IsCollinearAxisEllipse (E x)) ∧
      (∀ x, IsPlanarEllipse (E x)) ∧
      (∀ x y, x ≤ y ↔ E x ⊆ E y) := by
  let M : ℝ := ((Finset.univ.sup r₁ : ℕ) : ℝ) + ((Finset.univ.sup r₂ : ℕ) : ℝ) + 2
  have hM_pos : 0 < M := by positivity
  let C : ℝ := 2 * M + 2
  have hC_gt1 : 1 < C := by linarith
  have hC_pos : 0 < C := by linarith
  let R3 : ℕ := Finset.univ.sup r₃
  let η : ℝ := 1 / C ^ (R3 + 1)
  have hη_pos : 0 < η := by positivity
  let s₁ : α → ℝ := fun x => (r₁ x : ℝ) + 1
  let s₂ : α → ℝ := fun x => (r₂ x : ℝ) + 1
  let cx : α → ℝ := fun x => (s₂ x - s₁ x) / 2
  let ax : α → ℝ := fun x => (s₁ x + s₂ x) / 2
  let bx : α → ℝ := fun x => η * C ^ (r₃ x)
  have hax_ge1 : ∀ x, 1 ≤ ax x := by
    intro x
    have : 0 ≤ (r₁ x : ℝ) := Nat.cast_nonneg _
    have : 0 ≤ (r₂ x : ℝ) := Nat.cast_nonneg _
    dsimp [ax, s₁, s₂]; linarith
  have hax_leM : ∀ x, ax x ≤ M := by
    intro x
    have hle1 : r₁ x ≤ Finset.univ.sup r₁ := Finset.le_sup (f := r₁) (Finset.mem_univ x)
    have hle2 : r₂ x ≤ Finset.univ.sup r₂ := Finset.le_sup (f := r₂) (Finset.mem_univ x)
    have h1r : (r₁ x : ℝ) ≤ (Finset.univ.sup r₁ : ℕ) := Nat.cast_le.mpr hle1
    have h2r : (r₂ x : ℝ) ≤ (Finset.univ.sup r₂ : ℕ) := Nat.cast_le.mpr hle2
    have : 0 ≤ ((Finset.univ.sup r₁ : ℕ) : ℝ) := Nat.cast_nonneg _
    have : 0 ≤ ((Finset.univ.sup r₂ : ℕ) : ℝ) := Nat.cast_nonneg _
    dsimp [ax, s₁, s₂, M]; linarith
  have hbx_pos : ∀ x, 0 < bx x := fun x => by dsimp [bx]; positivity
  have hbx_le : ∀ x, bx x ≤ 1 / C := by
    intro x
    have hle3 : r₃ x ≤ R3 := Finset.le_sup (f := r₃) (Finset.mem_univ x)
    have hpow : C ^ (r₃ x) ≤ C ^ R3 := pow_le_pow_right₀ (le_of_lt hC_gt1) hle3
    have hdiv : C ^ R3 / C ^ (R3 + 1) = 1 / C := by
      rw [pow_succ]; field_simp
    dsimp [bx, η]
    calc (1 / C ^ (R3 + 1)) * C ^ (r₃ x)
        ≤ (1 / C ^ (R3 + 1)) * C ^ R3 := by gcongr
      _ = C ^ R3 / C ^ (R3 + 1) := by ring
      _ = 1 / C := hdiv
  have hbx_le_ax : ∀ x, bx x ≤ ax x := by
    intro x
    have h1C : 1 / C ≤ 1 := by
      rw [div_le_one hC_pos]; linarith
    linarith [hbx_le x, hax_ge1 x]
  let E : α → Set (ℝ × ℝ) := fun x => ellipseSet (cx x) 0 (1 / (ax x) ^ 2) 0 (1 / (bx x) ^ 2)
  refine ⟨E, ?_, ?_, ?_⟩
  · intro x; exact ⟨cx x, ax x, bx x, hbx_pos x, hbx_le_ax x, rfl⟩
  · intro x; exact collinear_is_planar ⟨cx x, ax x, bx x, hbx_pos x, hbx_le_ax x, rfl⟩
  · intro x y
    constructor
    · intro hxy
      by_cases heq : x = y
      · subst heq; exact Set.Subset.rfl
      · have hle := (hord x y).mp hxy
        have hlt1 : r₁ x < r₁ y := lt_of_le_of_ne hle.1 (fun h => heq (h1 h))
        have hlt2 : r₂ x < r₂ y := lt_of_le_of_ne hle.2.1 (fun h => heq (h2 h))
        have hlt3 : r₃ x < r₃ y := lt_of_le_of_ne hle.2.2 (fun h => heq (h3 h))
        intro p hp
        change (1 / (ax x) ^ 2) * (p.1 - cx x) ^ 2 + 2 * 0 * (p.1 - cx x) * (p.2 - 0) +
          (1 / (bx x) ^ 2) * (p.2 - 0) ^ 2 ≤ 1 at hp
        change (1 / (ax y) ^ 2) * (p.1 - cx y) ^ 2 + 2 * 0 * (p.1 - cx y) * (p.2 - 0) +
          (1 / (bx y) ^ 2) * (p.2 - 0) ^ 2 ≤ 1
        have hax_pos : 0 < ax x := by linarith [hax_ge1 x]
        have hay_pos : 0 < ax y := by linarith [hax_ge1 y]
        have hbx_p : 0 < bx x := hbx_pos x
        have hby_p : 0 < bx y := hbx_pos y
        have hterm1 : (1 / (ax x) ^ 2) * (p.1 - cx x) ^ 2 ≤ 1 := by
          have : 0 ≤ (1 / (bx x) ^ 2) * (p.2 - 0) ^ 2 := by positivity
          linarith
        have hterm2 : (1 / (bx x) ^ 2) * (p.2 - 0) ^ 2 ≤ 1 := by
          have : 0 ≤ (1 / (ax x) ^ 2) * (p.1 - cx x) ^ 2 := by positivity
          linarith
        have hp1_sq : (p.1 - cx x) ^ 2 ≤ (ax x) ^ 2 := by
          have h1' : (p.1 - cx x) ^ 2 / (ax x) ^ 2 ≤ 1 := by
            have heq : (p.1 - cx x) ^ 2 / (ax x) ^ 2 = (1 / (ax x) ^ 2) * (p.1 - cx x) ^ 2 := by ring
            linarith
          rwa [div_le_one (sq_pos_of_pos hax_pos)] at h1'
        have hp1_abs : |p.1 - cx x| ≤ ax x := by
          rw [← abs_of_pos hax_pos, ← sq_le_sq]; exact hp1_sq
        have hp1_bounds : -(s₁ x) ≤ p.1 ∧ p.1 ≤ s₂ x := by
          have h' := abs_le.mp hp1_abs
          dsimp [cx, ax] at h'
          constructor <;> linarith
        have hs1_lt : s₁ x + 1 ≤ s₁ y := by
          have : (r₁ x : ℝ) + 1 ≤ (r₁ y : ℝ) := by exact_mod_cast hlt1
          dsimp [s₁]; linarith
        have hs2_lt : s₂ x + 1 ≤ s₂ y := by
          have : (r₂ x : ℝ) + 1 ≤ (r₂ y : ℝ) := by exact_mod_cast hlt2
          dsimp [s₂]; linarith
        have hp1_y_abs : |p.1 - cx y| ≤ ax y - 1 := by
          rw [abs_le]
          dsimp [cx, ax]
          constructor <;> linarith
        have hay_ge1 : 1 ≤ ax y := hax_ge1 y
        have hp1_y_sq : (p.1 - cx y) ^ 2 ≤ (ax y - 1) ^ 2 := by
          have hnn : 0 ≤ ax y - 1 := by linarith
          rw [← sq_abs (p.1 - cx y)]
          exact pow_le_pow_left₀ (abs_nonneg _) hp1_y_abs 2
        have hfirst : (1 / (ax y) ^ 2) * (p.1 - cx y) ^ 2 ≤ 1 - 1 / M := by
          have hA : (p.1 - cx y) ^ 2 / (ax y) ^ 2 ≤ (ax y - 1) ^ 2 / (ax y) ^ 2 := by
            gcongr
          have hB : (ax y - 1) ^ 2 / (ax y) ^ 2 ≤ 1 - 1 / ax y := by
            rw [div_le_iff₀ (sq_pos_of_pos hay_pos)]
            have : (1 - 1 / ax y) * (ax y) ^ 2 = (ax y) ^ 2 - ax y := by field_simp
            rw [this]
            nlinarith
          have hC' : 1 - 1 / ax y ≤ 1 - 1 / M := by
            have : 1 / M ≤ 1 / ax y := one_div_le_one_div_of_le hay_pos (hax_leM y)
            linarith
          have heq_f : (1 / (ax y) ^ 2) * (p.1 - cx y) ^ 2 = (p.1 - cx y) ^ 2 / (ax y) ^ 2 := by ring
          linarith
        have hby_ge : C * bx x ≤ bx y := by
          have hpow : C ^ (r₃ x + 1) ≤ C ^ (r₃ y) :=
            pow_le_pow_right₀ (le_of_lt hC_gt1) hlt3
          dsimp [bx]
          calc C * (η * C ^ (r₃ x)) = η * C ^ (r₃ x + 1) := by rw [pow_succ]; ring
            _ ≤ η * C ^ (r₃ y) := by gcongr
        have hp2_sq : p.2 ^ 2 ≤ (bx x) ^ 2 := by
          have h2' : p.2 ^ 2 / (bx x) ^ 2 ≤ 1 := by
            have : (1 / (bx x) ^ 2) * (p.2 - 0) ^ 2 = p.2 ^ 2 / (bx x) ^ 2 := by ring
            linarith
          rwa [div_le_one (sq_pos_of_pos hbx_p)] at h2'
        have hsecond : (1 / (bx y) ^ 2) * (p.2 - 0) ^ 2 ≤ 1 / M := by
          have hsq : C ^ 2 * (bx x) ^ 2 ≤ (bx y) ^ 2 := by
            have h1 : (C * bx x) ^ 2 ≤ (bx y) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hby_ge 2
            linarith
          have hMC : M ≤ C ^ 2 := by dsimp [C]; nlinarith
          have h1 : (1 / (bx y) ^ 2) * (p.2 - 0) ^ 2 = p.2 ^ 2 / (bx y) ^ 2 := by ring
          rw [h1, div_le_div_iff₀ (sq_pos_of_pos hby_p) hM_pos]
          have hmul : p.2 ^ 2 * M ≤ (bx x) ^ 2 * C ^ 2 :=
            mul_le_mul hp2_sq hMC (le_of_lt hM_pos) (sq_nonneg _)
          linarith
        linarith
    · intro hsub
      rw [hord]
      have hax_pos : 0 < ax x := by linarith [hax_ge1 x]
      have hay_pos : 0 < ax y := by linarith [hax_ge1 y]
      have hbx_p : 0 < bx x := hbx_pos x
      have hby_p : 0 < bx y := hbx_pos y
      -- Test left endpoint (-s₁ x, 0)
      have hL_in : (-s₁ x, (0 : ℝ)) ∈ E x := by
        change (1 / (ax x) ^ 2) * (-s₁ x - cx x) ^ 2 + 2 * 0 * _ * _ +
          (1 / (bx x) ^ 2) * (0 - 0) ^ 2 ≤ 1
        have heq : -s₁ x - cx x = -ax x := by dsimp [cx, ax]; ring
        rw [heq]; field_simp; linarith
      have hL_y := hsub hL_in
      change (1 / (ax y) ^ 2) * (-s₁ x - cx y) ^ 2 + 2 * 0 * _ * _ +
        (1 / (bx y) ^ 2) * (0 - 0) ^ 2 ≤ 1 at hL_y
      have hL_sq : (-s₁ x - cx y) ^ 2 ≤ (ax y) ^ 2 := by
        have heq : (-s₁ x - cx y) ^ 2 / (ax y) ^ 2 = (1 / (ax y) ^ 2) * (-s₁ x - cx y) ^ 2 := by ring
        have : (-s₁ x - cx y) ^ 2 / (ax y) ^ 2 ≤ 1 := by linarith
        rwa [div_le_one (sq_pos_of_pos hay_pos)] at this
      have hL_abs : |-s₁ x - cx y| ≤ ax y := by
        rw [← abs_of_pos hay_pos, ← sq_le_sq]; exact hL_sq
      have hr1 : r₁ x ≤ r₁ y := by
        have h' := (abs_le.mp hL_abs).1
        dsimp [cx, ax, s₁] at h'
        exact_mod_cast (show (r₁ x : ℝ) ≤ (r₁ y : ℝ) by linarith)
      -- Test right endpoint (s₂ x, 0)
      have hR_in : (s₂ x, (0 : ℝ)) ∈ E x := by
        change (1 / (ax x) ^ 2) * (s₂ x - cx x) ^ 2 + 2 * 0 * _ * _ +
          (1 / (bx x) ^ 2) * (0 - 0) ^ 2 ≤ 1
        have heq : s₂ x - cx x = ax x := by dsimp [cx, ax]; ring
        rw [heq]; field_simp; linarith
      have hR_y := hsub hR_in
      change (1 / (ax y) ^ 2) * (s₂ x - cx y) ^ 2 + 2 * 0 * _ * _ +
        (1 / (bx y) ^ 2) * (0 - 0) ^ 2 ≤ 1 at hR_y
      have hR_sq : (s₂ x - cx y) ^ 2 ≤ (ax y) ^ 2 := by
        have heq : (s₂ x - cx y) ^ 2 / (ax y) ^ 2 = (1 / (ax y) ^ 2) * (s₂ x - cx y) ^ 2 := by ring
        have : (s₂ x - cx y) ^ 2 / (ax y) ^ 2 ≤ 1 := by linarith
        rwa [div_le_one (sq_pos_of_pos hay_pos)] at this
      have hR_abs : |s₂ x - cx y| ≤ ax y := by
        rw [← abs_of_pos hay_pos, ← sq_le_sq]; exact hR_sq
      have hr2 : r₂ x ≤ r₂ y := by
        have h' := (abs_le.mp hR_abs).2
        dsimp [cx, ax, s₂] at h'
        exact_mod_cast (show (r₂ x : ℝ) ≤ (r₂ y : ℝ) by linarith)
      -- Test top point (cx x, bx x)
      have hT_in : (cx x, bx x) ∈ E x := by
        change (1 / (ax x) ^ 2) * (cx x - cx x) ^ 2 + 2 * 0 * _ * _ +
          (1 / (bx x) ^ 2) * (bx x - 0) ^ 2 ≤ 1
        field_simp; linarith
      have hT_y := hsub hT_in
      change (1 / (ax y) ^ 2) * (cx x - cx y) ^ 2 + 2 * 0 * _ * _ +
        (1 / (bx y) ^ 2) * (bx x - 0) ^ 2 ≤ 1 at hT_y
      have hT_sq : (bx x) ^ 2 ≤ (bx y) ^ 2 := by
        have hnn : 0 ≤ (1 / (ax y) ^ 2) * (cx x - cx y) ^ 2 := by positivity
        have heq : (bx x) ^ 2 / (bx y) ^ 2 = (1 / (bx y) ^ 2) * (bx x - 0) ^ 2 := by ring
        have : (bx x) ^ 2 / (bx y) ^ 2 ≤ 1 := by linarith
        rwa [div_le_one (sq_pos_of_pos hby_p)] at this
      have hbx_le_by : bx x ≤ bx y := by
        nlinarith
      have hpow_le : C ^ (r₃ x) ≤ C ^ (r₃ y) := by
        dsimp [bx] at hbx_le_by
        exact le_of_mul_le_mul_left hbx_le_by hη_pos
      have hr3 : r₃ x ≤ r₃ y := by
        by_contra hlt
        push Not at hlt
        have : C ^ (r₃ y) < C ^ (r₃ x) := pow_lt_pow_right₀ hC_gt1 hlt
        linarith
      exact ⟨hr1, hr2, hr3⟩

theorem prop_1_2_collinear_3d_proved :
    (∀ (α : Type) [Fintype α] [PartialOrder α] (r₁ r₂ r₃ : α → ℕ),
      Function.Injective r₁ → Function.Injective r₂ → Function.Injective r₃ →
      (∀ x y : α, x ≤ y ↔ r₁ x ≤ r₁ y ∧ r₂ x ≤ r₂ y ∧ r₃ x ≤ r₃ y) →
      ∃ E : α → Set (ℝ × ℝ),
        (∀ x, IsCollinearAxisEllipse (E x)) ∧
        (∀ x, IsPlanarEllipse (E x)) ∧
        (∀ x y, x ≤ y ↔ E x ⊆ E y)) ∧
    (∀ n : ℕ, ∃ E : (Fin 3 → Fin n) → Set (ℝ × ℝ),
      (∀ x, IsCollinearAxisEllipse (E x)) ∧
      (∀ x, IsPlanarEllipse (E x)) ∧
      (∀ x y, x ≤ y ↔ E x ⊆ E y)) := by
  refine ⟨fun α _ _ r₁ r₂ r₃ h1 h2 h3 hord => collinear_3d_general α r₁ r₂ r₃ h1 h2 h3 hord, ?_⟩
  intro n
  let r₁ : (Fin 3 → Fin n) → ℕ := fun x => (x 0).1 * n * n + (x 1).1 * n + (x 2).1
  let r₂ : (Fin 3 → Fin n) → ℕ := fun x => (x 1).1 * n * n + (x 2).1 * n + (x 0).1
  let r₃ : (Fin 3 → Fin n) → ℕ := fun x => (x 2).1 * n * n + (x 0).1 * n + (x 1).1
  have hbase : ∀ a b c a' b' c' : Fin n,
      a.1 * n * n + b.1 * n + c.1 = a'.1 * n * n + b'.1 * n + c'.1 →
      a = a' ∧ b = b' ∧ c = c' := by
    intro a b c a' b' c' h
    have hmod : c.1 = c'.1 := by
      have hc : (a.1 * n * n + b.1 * n + c.1) % n = c.1 := by
        have : a.1 * n * n + b.1 * n + c.1 = c.1 + n * (a.1 * n + b.1) := by ring
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2]
      have hc' : (a'.1 * n * n + b'.1 * n + c'.1) % n = c'.1 := by
        have : a'.1 * n * n + b'.1 * n + c'.1 = c'.1 + n * (a'.1 * n + b'.1) := by ring
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c'.2]
      rw [← hc, ← hc', h]
    have hq : a.1 * n + b.1 = a'.1 * n + b'.1 := by
      have hdiv : (a.1 * n * n + b.1 * n + c.1) / n = a.1 * n + b.1 := by
        have : a.1 * n * n + b.1 * n + c.1 = c.1 + n * (a.1 * n + b.1) := by ring
        rw [this, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt c.2), Nat.div_eq_of_lt c.2, zero_add]
      have hdiv' : (a'.1 * n * n + b'.1 * n + c'.1) / n = a'.1 * n + b'.1 := by
        have : a'.1 * n * n + b'.1 * n + c'.1 = c'.1 + n * (a'.1 * n + b'.1) := by ring
        rw [this, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt c'.2), Nat.div_eq_of_lt c'.2, zero_add]
      rw [← hdiv, ← hdiv', h]
    have hb : b.1 = b'.1 := by
      have : (a.1 * n + b.1) % n = b.1 := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
      have this' : (a'.1 * n + b'.1) % n = b'.1 := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b'.2]
      rw [← this, ← this', hq]
    have ha : a.1 = a'.1 := by
      have : (a.1 * n + b.1) / n = a.1 := by
        rw [mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt b.2), Nat.div_eq_of_lt b.2, add_zero]
      have this' : (a'.1 * n + b'.1) / n = a'.1 := by
        rw [mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt b'.2), Nat.div_eq_of_lt b'.2, add_zero]
      rw [← this, ← this', hq]
    exact ⟨Fin.ext ha, Fin.ext hb, Fin.ext hmod⟩
  have hinj1 : Function.Injective r₁ := by
    intro x y h
    obtain ⟨h0, h1, h2⟩ := hbase (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) h
    funext i; fin_cases i <;> assumption
  have hinj2 : Function.Injective r₂ := by
    intro x y h
    obtain ⟨h1, h2, h0⟩ := hbase (x 1) (x 2) (x 0) (y 1) (y 2) (y 0) h
    funext i; fin_cases i <;> assumption
  have hinj3 : Function.Injective r₃ := by
    intro x y h
    obtain ⟨h2, h0, h1⟩ := hbase (x 2) (x 0) (x 1) (y 2) (y 0) (y 1) h
    funext i; fin_cases i <;> assumption
  have hlex : ∀ a b c a' b' c' : Fin n,
      a.1 * n * n + b.1 * n + c.1 ≤ a'.1 * n * n + b'.1 * n + c'.1 → a ≤ a' := by
    intro a b c a' b' c' hle
    by_contra hlt
    have ha : a'.1 + 1 ≤ a.1 := by omega
    have h1 : a'.1 * n * n + b'.1 * n + c'.1 < (a'.1 + 1) * n * n := by
      have hb' : b'.1 + 1 ≤ n := b'.2
      have hc' : c'.1 < n := c'.2
      nlinarith
    have h2 : (a'.1 + 1) * n * n ≤ a.1 * n * n + b.1 * n + c.1 := by
      have hm1 : (a'.1 + 1) * n ≤ a.1 * n := Nat.mul_le_mul_right n ha
      have hm2 : (a'.1 + 1) * n * n ≤ a.1 * n * n := Nat.mul_le_mul_right n hm1
      omega
    omega
  refine collinear_3d_general (Fin 3 → Fin n) r₁ r₂ r₃ hinj1 hinj2 hinj3 ?_
  intro x y
  constructor
  · intro hxy
    have h0 : (x 0).1 ≤ (y 0).1 := hxy 0
    have h1 : (x 1).1 ≤ (y 1).1 := hxy 1
    have h2 : (x 2).1 ≤ (y 2).1 := hxy 2
    dsimp [r₁, r₂, r₃]
    refine ⟨?_, ?_, ?_⟩
    · exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right n (Nat.mul_le_mul_right n h0)) (Nat.mul_le_mul_right n h1)) h2
    · exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right n (Nat.mul_le_mul_right n h1)) (Nat.mul_le_mul_right n h2)) h0
    · exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right n (Nat.mul_le_mul_right n h2)) (Nat.mul_le_mul_right n h0)) h1
  · rintro ⟨h1, h2, h3⟩ i
    fin_cases i
    · exact hlex (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) h1
    · exact hlex (x 1) (x 2) (x 0) (y 1) (y 2) (y 0) h2
    · exact hlex (x 2) (x 0) (x 1) (y 2) (y 0) (y 1) h3

/-! ### Part 2: Section 8 (`sec_8_trig_k_lower_bound_proved`) -/

/-- A trigonometric polynomial of degree `≤ k` is closed under multiplication by `1 - cos(θ - φ)`. -/
private lemma trigK_mul_one_sub_cos (k : ℕ) (a0 : ℝ) (a b : Fin k → ℝ) (φ : ℝ) :
    ∃ (a0' : ℝ) (a' b' : Fin (k + 1) → ℝ),
      ∀ θ : ℝ, trigKEval (k + 1) a0' a' b' θ =
        trigKEval k a0 a b θ * (1 - Real.cos (θ - φ)) := by
  let cφ := Real.cos φ
  let sφ := Real.sin φ
  induction k generalizing a0 with
  | zero =>
    refine ⟨a0, fun _ => -a0 * cφ, fun _ => -a0 * sφ, ?_⟩
    intro θ
    dsimp [trigKEval, cφ, sφ]
    rw [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Real.cos_sub]
    simp only [Fin.val_zero, zero_add, Nat.cast_one, one_mul]
    ring
  | succ m ih =>
    -- Split `trigKEval (m + 1) a0 a b θ` into degree `≤ m` part plus top `(m+1)` mode
    obtain ⟨p0, pa, pb, hp⟩ := ih a0 (fun j => a j.castSucc) (fun j => b j.castSucc)
    let am := a (Fin.last m)
    let bm := b (Fin.last m)
    -- Top term `(am cos((m+1)θ) + bm sin((m+1)θ)) * (1 - cφ cos θ - sφ sin θ)`
    -- = (am cos((m+1)θ) + bm sin((m+1)θ))
    --   - (am*cφ - bm*sφ)/2 * cos((m+2)θ) - (am*sφ + bm*cφ)/2 * sin((m+2)θ)
    --   - (am*cφ + bm*sφ)/2 * cos(mθ)     - (bm*cφ - am*sφ)/2 * sin(mθ)
    let top0 : ℝ := if m = 0 then -(am * cφ + bm * sφ) / 2 else 0
    let topA : Fin (m + 2) → ℝ := fun j =>
      (if j.1 + 1 = m then -(am * cφ + bm * sφ) / 2 else 0) +
      (if j.1 = m then am else 0) +
      (if j.1 = m + 1 then -(am * cφ - bm * sφ) / 2 else 0)
    let topB : Fin (m + 2) → ℝ := fun j =>
      (if j.1 + 1 = m then -(bm * cφ - am * sφ) / 2 else 0) +
      (if j.1 = m then bm else 0) +
      (if j.1 = m + 1 then -(am * sφ + bm * cφ) / 2 else 0)
    let extA : Fin (m + 2) → ℝ := fun j =>
      if h : j.1 < m + 1 then pa ⟨j.1, h⟩ else 0
    let extB : Fin (m + 2) → ℝ := fun j =>
      if h : j.1 < m + 1 then pb ⟨j.1, h⟩ else 0
    refine ⟨p0 + top0, fun j => extA j + topA j, fun j => extB j + topB j, ?_⟩
    intro θ
    have hsplit : trigKEval (m + 1) a0 a b θ =
        trigKEval m a0 (fun j => a j.castSucc) (fun j => b j.castSucc) θ +
        (am * Real.cos (((m + 1 : ℕ) : ℝ) * θ) + bm * Real.sin (((m + 1 : ℕ) : ℝ) * θ)) := by
      dsimp [trigKEval, am, bm]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring
    have hext : trigKEval (m + 2) p0 extA extB θ = trigKEval (m + 1) p0 pa pb θ := by
      dsimp [trigKEval, extA, extB]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul,
        add_zero, Fin.is_lt, Fin.eta]
    have hlin : trigKEval (m + 2) (p0 + top0) (fun j => extA j + topA j)
        (fun j => extB j + topB j) θ =
        trigKEval (m + 2) p0 extA extB θ + trigKEval (m + 2) top0 topA topB θ := by
      dsimp [trigKEval]
      have : ∀ j : Fin (m + 2),
          (extA j + topA j) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * θ) +
            (extB j + topB j) * Real.sin (((j.1 + 1 : ℕ) : ℝ) * θ) =
          (extA j * Real.cos (((j.1 + 1 : ℕ) : ℝ) * θ) +
            extB j * Real.sin (((j.1 + 1 : ℕ) : ℝ) * θ)) +
          (topA j * Real.cos (((j.1 + 1 : ℕ) : ℝ) * θ) +
            topB j * Real.sin (((j.1 + 1 : ℕ) : ℝ) * θ)) := fun j => by ring
      simp_rw [this, Finset.sum_add_distrib]; ring
    have htop_eval : trigKEval (m + 2) top0 topA topB θ =
        (am * Real.cos (((m + 1 : ℕ) : ℝ) * θ) + bm * Real.sin (((m + 1 : ℕ) : ℝ) * θ)) *
          (1 - Real.cos (θ - φ)) := by
      -- Evaluate `trigKEval (m + 2) top0 topA topB θ` explicitly
      have hterm1 : Finset.univ.sum (fun j : Fin (m + 2) =>
          (if j.1 = m then am else 0) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * θ) +
          (if j.1 = m then bm else 0) * Real.sin (((j.1 + 1 : ℕ) : ℝ) * θ)) =
          am * Real.cos (((m + 1 : ℕ) : ℝ) * θ) + bm * Real.sin (((m + 1 : ℕ) : ℝ) * θ) := by
        rw [Finset.sum_eq_single ⟨m, by omega⟩]
        · simp
        · intro j _ hne
          have hne' : j.1 ≠ m := fun h => hne (Fin.ext h)
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hterm2 : Finset.univ.sum (fun j : Fin (m + 2) =>
          (if j.1 = m + 1 then -(am * cφ - bm * sφ) / 2 else 0) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * θ) +
          (if j.1 = m + 1 then -(am * sφ + bm * cφ) / 2 else 0) * Real.sin (((j.1 + 1 : ℕ) : ℝ) * θ)) =
          -(am * cφ - bm * sφ) / 2 * Real.cos (((m + 2 : ℕ) : ℝ) * θ) +
          -(am * sφ + bm * cφ) / 2 * Real.sin (((m + 2 : ℕ) : ℝ) * θ) := by
        rw [Finset.sum_eq_single ⟨m + 1, by omega⟩]
        · simp; ring_nf
        · intro j _ hne
          have hne' : j.1 ≠ m + 1 := fun h => hne (Fin.ext h)
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hterm0 : top0 + Finset.univ.sum (fun j : Fin (m + 2) =>
          (if j.1 + 1 = m then -(am * cφ + bm * sφ) / 2 else 0) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * θ) +
          (if j.1 + 1 = m then -(bm * cφ - am * sφ) / 2 else 0) * Real.sin (((j.1 + 1 : ℕ) : ℝ) * θ)) =
          -(am * cφ + bm * sφ) / 2 * Real.cos ((m : ℝ) * θ) +
          -(bm * cφ - am * sφ) / 2 * Real.sin ((m : ℝ) * θ) := by
        cases m with
        | zero =>
          have hsum0 : Finset.univ.sum (fun j : Fin 2 =>
              (if j.1 + 1 = 0 then -(am * cφ + bm * sφ) / 2 else 0) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * θ) +
              (if j.1 + 1 = 0 then -(bm * cφ - am * sφ) / 2 else 0) * Real.sin (((j.1 + 1 : ℕ) : ℝ) * θ)) = 0 := by
            apply Finset.sum_eq_zero; intro j _; simp
          rw [hsum0]
          dsimp [top0]
          simp
        | succ m' =>
          have ht0 : top0 = 0 := by simp [top0]
          rw [ht0, zero_add]
          rw [Finset.sum_eq_single ⟨m', by omega⟩]
          · simp
          · intro j _ hne
            have hne' : j.1 ≠ m' := fun h => hne (Fin.ext h)
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
      have hsum_top : trigKEval (m + 2) top0 topA topB θ =
          (-(am * cφ + bm * sφ) / 2 * Real.cos ((m : ℝ) * θ) +
            -(bm * cφ - am * sφ) / 2 * Real.sin ((m : ℝ) * θ)) +
          (am * Real.cos (((m + 1 : ℕ) : ℝ) * θ) + bm * Real.sin (((m + 1 : ℕ) : ℝ) * θ)) +
          (-(am * cφ - bm * sφ) / 2 * Real.cos (((m + 2 : ℕ) : ℝ) * θ) +
            -(am * sφ + bm * cφ) / 2 * Real.sin (((m + 2 : ℕ) : ℝ) * θ)) := by
        dsimp [trigKEval, topA, topB]
        have hrew : ∀ j : Fin (m + 2),
            ((if j.1 + 1 = m then -(am * cφ + bm * sφ) / 2 else 0) +
              (if j.1 = m then am else 0) +
              (if j.1 = m + 1 then -(am * cφ - bm * sφ) / 2 else 0)) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * θ) +
            ((if j.1 + 1 = m then -(bm * cφ - am * sφ) / 2 else 0) +
              (if j.1 = m then bm else 0) +
              (if j.1 = m + 1 then -(am * sφ + bm * cφ) / 2 else 0)) * Real.sin (((j.1 + 1 : ℕ) : ℝ) * θ) =
            ((if j.1 + 1 = m then -(am * cφ + bm * sφ) / 2 else 0) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * θ) +
              (if j.1 + 1 = m then -(bm * cφ - am * sφ) / 2 else 0) * Real.sin (((j.1 + 1 : ℕ) : ℝ) * θ)) +
            ((if j.1 = m then am else 0) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * θ) +
              (if j.1 = m then bm else 0) * Real.sin (((j.1 + 1 : ℕ) : ℝ) * θ)) +
            ((if j.1 = m + 1 then -(am * cφ - bm * sφ) / 2 else 0) * Real.cos (((j.1 + 1 : ℕ) : ℝ) * θ) +
              (if j.1 = m + 1 then -(am * sφ + bm * cφ) / 2 else 0) * Real.sin (((j.1 + 1 : ℕ) : ℝ) * θ)) :=
          fun j => by ring
        simp_rw [hrew]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        linarith [hterm0, hterm1, hterm2]
      rw [hsum_top, Real.cos_sub]
      have harg2 : (((m + 2 : ℕ) : ℝ) * θ) = (((m + 1 : ℕ) : ℝ) * θ) + θ := by push_cast; ring
      have harg0 : ((m : ℝ) * θ) = (((m + 1 : ℕ) : ℝ) * θ) - θ := by push_cast; ring
      rw [harg2, harg0, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
      dsimp [cφ, sφ]
      ring
    rw [hlin, hext, hp, htop_eval, hsplit]
    ring

private lemma trigK_prod_one_sub_cos (k : ℕ) (φ : Fin k → ℝ) :
    ∃ (a0 : ℝ) (a b : Fin k → ℝ),
      ∀ θ : ℝ, trigKEval k a0 a b θ =
        Finset.univ.prod (fun j : Fin k => 1 - Real.cos (θ - φ j)) := by
  induction k with
  | zero =>
    refine ⟨1, Fin.elim0, Fin.elim0, ?_⟩
    intro θ
    simp [trigKEval]
  | succ m ih =>
    obtain ⟨a0, a, b, h⟩ := ih (fun j => φ j.castSucc)
    obtain ⟨a0', a', b', h'⟩ := trigK_mul_one_sub_cos m a0 a b (φ (Fin.last m))
    refine ⟨a0', a', b', ?_⟩
    intro θ
    rw [h', h, Fin.prod_univ_castSucc]

private lemma one_sub_cos_pos_of_ne {t : ℝ} (h0 : 0 < |t|) (h2 : |t| < 2 * Real.pi) :
    0 < 1 - Real.cos t := by
  have hle : Real.cos t ≤ 1 := Real.cos_le_one t
  suffices hne : Real.cos t ≠ 1 by
    have hlt : Real.cos t < 1 := lt_of_le_of_ne hle hne
    linarith
  intro heq
  rw [Real.cos_eq_one_iff] at heq
  rcases heq with ⟨n, hn⟩
  have habs : |t| = |(n : ℝ)| * (2 * Real.pi) := by
    rw [← hn, abs_mul, abs_of_pos Real.two_pi_pos]
  have hn0 : n ≠ 0 := by
    intro h0'; subst h0'; simp at habs; rw [habs, abs_zero] at h0; linarith
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
    exact_mod_cast this
  have : 2 * Real.pi ≤ |t| := by
    rw [habs]
    nlinarith [Real.pi_pos]
  linarith

private lemma trig_k_embedding (k : ℕ) (hk : 1 ≤ k)
    (α : Type) [Fintype α] [PartialOrder α] (r : Fin (k + 1) → α → ℕ)
    (hord : ∀ x y : α, x ≤ y ↔ ∀ i, r i x ≤ r i y) :
    ∃ f : α → ℝ × (Fin k → ℝ) × (Fin k → ℝ),
      ∀ x y : α, x ≤ y ↔ trigKLe k (f x) (f y) := by
  let θ_pt : Fin (k + 1) → ℝ := fun i => 2 * Real.pi * (i.1 : ℝ) / ((k + 1 : ℕ) : ℝ)
  -- For each i : Fin (k + 1), build the degree-k basis polynomial p_i(θ) = ∏_{j ≠ i} (1 - cos(θ - θ_j))
  have hbasis : ∀ i : Fin (k + 1),
      ∃ p : ℝ × (Fin k → ℝ) × (Fin k → ℝ),
        ∀ θ : ℝ, trigKEval k p.1 p.2.1 p.2.2 θ =
          Finset.univ.prod (fun j : Fin k => 1 - Real.cos (θ - θ_pt (i.succAbove j))) := by
    intro i
    obtain ⟨a0, a, b, h⟩ := trigK_prod_one_sub_cos k (fun j => θ_pt (i.succAbove j))
    exact ⟨(a0, a, b), h⟩
  choose p hp using hbasis
  let f : α → ℝ × (Fin k → ℝ) × (Fin k → ℝ) := fun x =>
    (Finset.univ.sum (fun i : Fin (k + 1) => (r i x : ℝ) * (p i).1),
     fun j => Finset.univ.sum (fun i : Fin (k + 1) => (r i x : ℝ) * (p i).2.1 j),
     fun j => Finset.univ.sum (fun i : Fin (k + 1) => (r i x : ℝ) * (p i).2.2 j))
  have hf_eval : ∀ x θ, trigKEval k (f x).1 (f x).2.1 (f x).2.2 θ =
      Finset.univ.sum (fun i : Fin (k + 1) =>
        (r i x : ℝ) * Finset.univ.prod (fun j : Fin k => 1 - Real.cos (θ - θ_pt (i.succAbove j)))) := by
    intro x θ
    have hsum : trigKEval k (f x).1 (f x).2.1 (f x).2.2 θ =
        Finset.univ.sum (fun i : Fin (k + 1) => (r i x : ℝ) * trigKEval k (p i).1 (p i).2.1 (p i).2.2 θ) := by
      dsimp [trigKEval, f]
      simp_rw [Finset.sum_mul, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      have hcomm : Finset.univ.sum (fun j : Fin k =>
          Finset.univ.sum (fun i : Fin (k + 1) => (r i x : ℝ) * (p i).2.2 j * Real.sin (((j.1 + 1 : ℕ) : ℝ) * θ))) =
          Finset.univ.sum (fun i : Fin (k + 1) =>
          Finset.univ.sum (fun j : Fin k => (r i x : ℝ) * (p i).2.2 j * Real.sin (((j.1 + 1 : ℕ) : ℝ) * θ))) :=
        Finset.sum_comm
      rw [hcomm]
      have hjoin : Finset.univ.sum (fun i : Fin (k + 1) =>
          Finset.univ.sum (fun j : Fin k => (r i x : ℝ) * (p i).2.1 j * Real.cos (((j.1 + 1 : ℕ) : ℝ) * θ))) +
          Finset.univ.sum (fun i : Fin (k + 1) =>
          Finset.univ.sum (fun j : Fin k => (r i x : ℝ) * (p i).2.2 j * Real.sin (((j.1 + 1 : ℕ) : ℝ) * θ))) =
          Finset.univ.sum (fun i : Fin (k + 1) =>
          Finset.univ.sum (fun j : Fin k =>
            (r i x : ℝ) * ((p i).2.1 j * Real.cos (((j.1 + 1 : ℕ) : ℝ) * θ) +
              (p i).2.2 j * Real.sin (((j.1 + 1 : ℕ) : ℝ) * θ)))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        ring
      rw [hjoin, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum]
    apply Finset.sum_congr rfl; intro i _; rw [hp i θ]
  refine ⟨f, ?_⟩
  intro x y
  constructor
  · intro hxy θ
    rw [hf_eval x θ, hf_eval y θ]
    apply Finset.sum_le_sum; intro i _
    have hri : (r i x : ℝ) ≤ (r i y : ℝ) := Nat.cast_le.mpr ((hord x y).mp hxy i)
    have hprod_nn : 0 ≤ Finset.univ.prod (fun j : Fin k => 1 - Real.cos (θ - θ_pt (i.succAbove j))) := by
      apply Finset.prod_nonneg; intro j _
      linarith [Real.cos_le_one (θ - θ_pt (i.succAbove j))]
    exact mul_le_mul_of_nonneg_right hri hprod_nn
  · intro hle
    rw [hord]
    intro i₀
    have hθ := hle (θ_pt i₀)
    rw [hf_eval x (θ_pt i₀), hf_eval y (θ_pt i₀)] at hθ
    have hzero : ∀ i : Fin (k + 1), i ≠ i₀ →
        Finset.univ.prod (fun j : Fin k => 1 - Real.cos (θ_pt i₀ - θ_pt (i.succAbove j))) = 0 := by
      intro i hne
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne.symm
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [hj, sub_self, Real.cos_zero, sub_self]
    rw [Finset.sum_eq_single i₀ (fun i _ hne => by rw [hzero i hne, mul_zero])
          (fun h => absurd (Finset.mem_univ i₀) h),
        Finset.sum_eq_single i₀ (fun i _ hne => by rw [hzero i hne, mul_zero])
          (fun h => absurd (Finset.mem_univ i₀) h)] at hθ
    have hpos : 0 < Finset.univ.prod (fun j : Fin k => 1 - Real.cos (θ_pt i₀ - θ_pt (i₀.succAbove j))) := by
      apply Finset.prod_pos; intro j _
      have hne : i₀ ≠ i₀.succAbove j := (Fin.succAbove_ne i₀ j).symm
      have hne_val : (i₀.1 : ℝ) ≠ ((i₀.succAbove j).1 : ℝ) := by
        intro h; apply hne; exact Fin.ext (Nat.cast_injective h)
      have hdiff_ne : θ_pt i₀ - θ_pt (i₀.succAbove j) ≠ 0 := by
        dsimp [θ_pt]
        have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        intro heq
        have : 2 * Real.pi * (i₀.1 : ℝ) = 2 * Real.pi * ((i₀.succAbove j).1 : ℝ) := by
          field_simp at heq; linarith
        exact hne_val (mul_left_cancel₀ (ne_of_gt Real.two_pi_pos) this)
      have hlt2pi : |θ_pt i₀ - θ_pt (i₀.succAbove j)| < 2 * Real.pi := by
        dsimp [θ_pt]
        have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hlt1 : (i₀.1 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr i₀.2
        have hlt2 : ((i₀.succAbove j).1 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (i₀.succAbove j).2
        have hnn1 : (0 : ℝ) ≤ (i₀.1 : ℝ) := Nat.cast_nonneg _
        have hnn2 : (0 : ℝ) ≤ ((i₀.succAbove j).1 : ℝ) := Nat.cast_nonneg _
        have habs_num : |(i₀.1 : ℝ) - ((i₀.succAbove j).1 : ℝ)| < ((k + 1 : ℕ) : ℝ) := by
          rw [abs_lt]; constructor <;> linarith
        have hfactor : 2 * Real.pi * (i₀.1 : ℝ) / ((k + 1 : ℕ) : ℝ) -
            2 * Real.pi * ((i₀.succAbove j).1 : ℝ) / ((k + 1 : ℕ) : ℝ) =
            2 * Real.pi * (((i₀.1 : ℝ) - ((i₀.succAbove j).1 : ℝ)) / ((k + 1 : ℕ) : ℝ)) := by ring
        rw [hfactor, abs_mul, abs_of_pos Real.two_pi_pos, abs_div, abs_of_pos hkpos]
        have hdiv_lt : |(i₀.1 : ℝ) - ((i₀.succAbove j).1 : ℝ)| / ((k + 1 : ℕ) : ℝ) < 1 := by
          rw [div_lt_one hkpos]; exact habs_num
        nlinarith [Real.two_pi_pos]
      exact one_sub_cos_pos_of_ne (abs_pos.mpr hdiff_ne) hlt2pi
    have hri : (r i₀ x : ℝ) ≤ (r i₀ y : ℝ) := le_of_mul_le_mul_right hθ hpos
    exact Nat.cast_le.mp hri

theorem sec_8_trig_k_lower_bound_proved :
    (∀ (k : ℕ), 1 ≤ k →
      ∀ (α : Type) [Fintype α] [PartialOrder α] (r : Fin (k + 1) → α → ℕ),
      (∀ x y : α, x ≤ y ↔ ∀ i, r i x ≤ r i y) →
      ∃ f : α → ℝ × (Fin k → ℝ) × (Fin k → ℝ),
        ∀ x y : α, x ≤ y ↔ trigKLe k (f x) (f y)) ∧
    (∀ (α : Type) [Fintype α] [PartialOrder α] (r₁ r₂ r₃ : α → ℕ),
      (∀ x y : α, x ≤ y ↔ r₁ x ≤ r₁ y ∧ r₂ x ≤ r₂ y ∧ r₃ x ≤ r₃ y) →
      ∃ f : α → (ℝ × ℝ × ℝ × ℝ × ℝ), ∀ x y : α, x ≤ y ↔ trig2Le (f x) (f y)) := by
  refine ⟨fun k hk α _ _ r hord => trig_k_embedding k hk α r hord, ?_⟩
  intro α _ _ r₁ r₂ r₃ hord
  let r : Fin 3 → α → ℕ := ![r₁, r₂, r₃]
  have hord' : ∀ x y : α, x ≤ y ↔ ∀ i : Fin 3, r i x ≤ r i y := by
    intro x y; rw [hord]
    constructor
    · rintro ⟨h1, h2, h3⟩ i; fin_cases i <;> assumption
    · intro h; exact ⟨h 0, h 1, h 2⟩
  obtain ⟨f, hf⟩ := trig_k_embedding 2 (by omega) α r hord'
  let g : α → ℝ × ℝ × ℝ × ℝ × ℝ := fun x =>
    ((f x).1, (f x).2.1 0, (f x).2.2 0, (f x).2.1 1, (f x).2.2 1)
  refine ⟨g, ?_⟩
  intro x y
  rw [hf x y]
  have heval : ∀ z θ, trig2Eval (g z) θ = trigKEval 2 (f z).1 (f z).2.1 (f z).2.2 θ := by
    intro z θ
    dsimp [trig2Eval, trigKEval, g]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, zero_add, Nat.cast_one, one_mul, Fin.val_one]
    norm_num
    ring
  constructor
  · intro h θ; rw [heval, heval]; exact h θ
  · intro h θ; rw [← heval, ← heval]; exact h θ

end EllipseOrders.Proofs
