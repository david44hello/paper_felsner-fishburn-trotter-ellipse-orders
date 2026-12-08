module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Defs.Core
public import EllipseOrders.Proofs.ProductRamsey
public import EllipseOrders.Proofs.EllipseHelpers
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Section 5 Multi-Axis Geometric Structural Lemmas (`C15`--`C18`)

Unconditional pure-`ℝ` proofs of:
- `lem_5_3_submult_forcing_proved` (`C15`): box monotonicity, submultiplicativity of `μ_max`,
  and submultiplicative forcing into the Near-1 Maximal-Width Regime.
- `lem_5_8_lambda_boost_proved` (`C16`): `Λ`-iteration boost for centrally symmetric convex sets.
- `lem_5_9_diag_axis_proved` (`C17`): diagonal support-axis equivalence `j₊ = j₋`.
- `lem_5_10_angle_bound_proved` (`C18`): angle-containment bound `a_max(E₁)|sin(θ₂ - θ₁)| ≤ a_min(E₂)`.
-/

namespace EllipseOrders.Proofs

open EllipseOrders

/-! ### C15: Lemma 5.3 — `μ_max` Properties & Submultiplicative Forcing -/

private lemma muMax_set_nonempty (e₁ e₂ : ShapeEllipse) :
    {r : ℝ | ∃ θ : ℝ,
      r = e₁.halfWidth (Real.cos θ, Real.sin θ) / e₂.halfWidth (Real.cos θ, Real.sin θ)}.Nonempty :=
  ⟨e₁.halfWidth (Real.cos 0, Real.sin 0) / e₂.halfWidth (Real.cos 0, Real.sin 0), 0, rfl⟩

private lemma muMax_set_bddAbove (e₁ e₂ : ShapeEllipse) :
    BddAbove {r : ℝ | ∃ θ : ℝ,
      r = e₁.halfWidth (Real.cos θ, Real.sin θ) / e₂.halfWidth (Real.cos θ, Real.sin θ)} := by
  refine ⟨e₁.aMax / e₂.aMin, ?_⟩
  rintro r ⟨θ, rfl⟩
  have hu : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have h1 : e₁.halfWidth (Real.cos θ, Real.sin θ) ≤ e₁.aMax :=
    (e₁.aMin_le_halfWidth_le_aMax hu).2
  have h2 : e₂.aMin ≤ e₂.halfWidth (Real.cos θ, Real.sin θ) :=
    (e₂.aMin_le_halfWidth_le_aMax hu).1
  have h2pos : 0 < e₂.aMin := e₂.aMin_pos
  have h1nn : 0 ≤ e₁.halfWidth (Real.cos θ, Real.sin θ) := Real.sqrt_nonneg _
  exact div_le_div₀ (le_of_lt e₁.aMax_pos) h1 h2pos h2

private lemma halfWidth_div_le_muMax (e₁ e₂ : ShapeEllipse) (θ : ℝ) :
    e₁.halfWidth (Real.cos θ, Real.sin θ) / e₂.halfWidth (Real.cos θ, Real.sin θ) ≤
      muMax e₁ e₂ :=
  le_csSup (muMax_set_bddAbove e₁ e₂) ⟨θ, rfl⟩

private lemma muMax_pos (e₁ e₂ : ShapeEllipse) : 0 < muMax e₁ e₂ := by
  have h0 := halfWidth_div_le_muMax e₁ e₂ 0
  have hu : Real.cos 0 ^ 2 + Real.sin 0 ^ 2 ≠ 0 := by simp
  have hpos : 0 < e₁.halfWidth (Real.cos 0, Real.sin 0) / e₂.halfWidth (Real.cos 0, Real.sin 0) :=
    div_pos (e₁.halfWidth_pos hu) (e₂.halfWidth_pos hu)
  exact lt_of_lt_of_le hpos h0

/-- C15: Lemma 5.3 (Maximal-Width Ratio Properties & Submultiplicative Forcing). -/
theorem lem_5_3_submult_forcing_proved :
    (∀ e₀ e₁ e₂ e₃ : ShapeEllipse,
      e₀.toSet ⊆ e₁.toSet → e₁.toSet ⊆ e₂.toSet → e₂.toSet ⊆ e₃.toSet →
      muMax e₀ e₃ ≤ muMax e₁ e₂) ∧
    (∀ e₁ e₂ e₃ : ShapeEllipse,
      e₁.toSet ⊆ e₂.toSet → e₂.toSet ⊆ e₃.toSet →
      muMax e₁ e₃ ≤ muMax e₁ e₂ * muMax e₂ e₃) ∧
    (∀ n N : ℕ, 1 ≤ n →
      ∃ M : ℕ, ∀ E : (Fin 4 → Fin M) → ShapeEllipse,
        (∀ x y, x ≤ y → (E x).toSet ⊆ (E y).toSet) →
        (∀ x, (E x).toSet ⊆ unitDisk2D) →
        (∀ x, ∀ t : ℝ, 0 ≤ t → t ≤ (1 / 6 : ℝ) → (t, 0) ∈ (E x).toSet) →
        ∃ ι : Fin 4 → Fin N → Fin M,
          (∀ i, StrictMono (ι i)) ∧
          ∀ a b : Fin 4 → Fin N, (∀ i, a i < b i) →
            1 - (1 : ℝ) / (n : ℝ) <
              muMax (E (fun i => ι i (a i))) (E (fun i => ι i (b i)))) := by
  have hbox : ∀ e₀ e₁ e₂ e₃ : ShapeEllipse,
      e₀.toSet ⊆ e₁.toSet → e₁.toSet ⊆ e₂.toSet → e₂.toSet ⊆ e₃.toSet →
      muMax e₀ e₃ ≤ muMax e₁ e₂ := by
    intro e₀ e₁ e₂ e₃ h01 _ h23
    dsimp [muMax]
    refine csSup_le (muMax_set_nonempty e₀ e₃) ?_
    rintro r ⟨θ, rfl⟩
    have hu : Real.cos θ ^ 2 + Real.sin θ ^ 2 ≠ 0 := by
      rw [Real.cos_sq_add_sin_sq]; norm_num
    have hw01 : e₀.halfWidth (Real.cos θ, Real.sin θ) ≤ e₁.halfWidth (Real.cos θ, Real.sin θ) :=
      ShapeEllipse.subset_halfWidth_le h01 _
    have hw23 : e₂.halfWidth (Real.cos θ, Real.sin θ) ≤ e₃.halfWidth (Real.cos θ, Real.sin θ) :=
      ShapeEllipse.subset_halfWidth_le h23 _
    have hdiv : e₀.halfWidth (Real.cos θ, Real.sin θ) / e₃.halfWidth (Real.cos θ, Real.sin θ) ≤
        e₁.halfWidth (Real.cos θ, Real.sin θ) / e₂.halfWidth (Real.cos θ, Real.sin θ) :=
      div_le_div₀ (le_of_lt (e₁.halfWidth_pos hu)) hw01 (e₂.halfWidth_pos hu) hw23
    exact le_trans hdiv (halfWidth_div_le_muMax e₁ e₂ θ)
  have hsubm : ∀ e₁ e₂ e₃ : ShapeEllipse,
      e₁.toSet ⊆ e₂.toSet → e₂.toSet ⊆ e₃.toSet →
      muMax e₁ e₃ ≤ muMax e₁ e₂ * muMax e₂ e₃ := by
    intro e₁ e₂ e₃ _ _
    dsimp [muMax]
    refine csSup_le (muMax_set_nonempty e₁ e₃) ?_
    rintro r ⟨θ, rfl⟩
    have hu : Real.cos θ ^ 2 + Real.sin θ ^ 2 ≠ 0 := by
      rw [Real.cos_sq_add_sin_sq]; norm_num
    have hw2_ne : e₂.halfWidth (Real.cos θ, Real.sin θ) ≠ 0 := ne_of_gt (e₂.halfWidth_pos hu)
    have hfac : e₁.halfWidth (Real.cos θ, Real.sin θ) / e₃.halfWidth (Real.cos θ, Real.sin θ) =
        (e₁.halfWidth (Real.cos θ, Real.sin θ) / e₂.halfWidth (Real.cos θ, Real.sin θ)) *
        (e₂.halfWidth (Real.cos θ, Real.sin θ) / e₃.halfWidth (Real.cos θ, Real.sin θ)) := by
      field_simp
    rw [hfac]
    exact mul_le_mul (halfWidth_div_le_muMax e₁ e₂ θ) (halfWidth_div_le_muMax e₂ e₃ θ)
      (le_of_lt (div_pos (e₂.halfWidth_pos hu) (e₃.halfWidth_pos hu)))
      (le_of_lt (muMax_pos e₁ e₂))
  refine ⟨hbox, hsubm, ?_⟩
  intro n N hn
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨N, fun E _ _ _ => ⟨fun _ => id, fun _ => strictMono_id, fun a b _ => ?_⟩⟩
    have hpos := muMax_pos (E a) (E b)
    norm_num
    exact hpos
  · have hn2 : 2 ≤ n := by omega
    let γ : ℝ := 1 - (1 : ℝ) / (n : ℝ)
    have hγ0 : 0 ≤ γ := by
      dsimp [γ]
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have : (1 : ℝ) / (n : ℝ) ≤ 1 := div_le_one_of_le₀ this (by linarith)
      linarith
    have hγ1 : γ < 1 := by
      dsimp [γ]
      have : (0 : ℝ) < (1 : ℝ) / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
      linarith
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 12 by norm_num) hγ1
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      norm_num at hk
    obtain ⟨M, hM⟩ := product_ramsey_box_proved 4 (max (k + 1) N) 2 (by norm_num)
    refine ⟨M, fun E hmono hsubB hseg => ?_⟩
    let col : (Fin 4 → Fin M × Fin M) → Fin 2 := fun q =>
      if muMax (E (fun i => (q i).1)) (E (fun i => (q i).2)) ≤ γ then 0 else 1
    obtain ⟨ι', cStar, hι', hcol⟩ := hM col
    by_cases hc0 : cStar = 0
    · exfalso
      -- Chain `k` diagonal steps `z_j = (j, j, j, j)` (`0 ≤ j ≤ k`) to get `muMax ≤ γ^k < 1/12`!
      let z : Fin (k + 1) → Fin 4 → Fin M :=
        fun j i => ι' i ⟨j.1, lt_of_lt_of_le j.2 (le_max_left _ _)⟩
      have hz_mono : ∀ a b : Fin (k + 1), a ≤ b → (E (z a)).toSet ⊆ (E (z b)).toSet := by
        intro a b hab
        apply hmono
        intro i
        exact (hι' i).monotone hab
      have hz_step : ∀ j : Fin k, muMax (E (z j.castSucc)) (E (z j.succ)) ≤ γ := by
        intro j
        let a : Fin 4 → Fin (max (k + 1) N) := fun _ => ⟨j.1, lt_of_lt_of_le j.castSucc.2 (le_max_left _ _)⟩
        let b : Fin 4 → Fin (max (k + 1) N) := fun _ => ⟨j.1 + 1, lt_of_lt_of_le j.succ.2 (le_max_left _ _)⟩
        have hab : ∀ i, a i < b i := fun _ => Nat.lt_succ_self j.1
        have hq := hcol a b hab
        rw [hc0] at hq
        dsimp [col] at hq
        have ha_eq : (fun i => ι' i (a i)) = z j.castSucc := rfl
        have hb_eq : (fun i => ι' i (b i)) = z j.succ := rfl
        rw [ha_eq, hb_eq] at hq
        by_contra hgt
        simp [hgt] at hq
      have hchain : ∀ r : ℕ, (hr : r ≤ k) →
          muMax (E (z ⟨0, Nat.zero_lt_succ k⟩)) (E (z ⟨r, Nat.lt_succ_of_le hr⟩)) ≤ γ ^ r := by
        intro r
        induction r with
        | zero =>
          intro _
          rw [pow_zero]
          dsimp [muMax]
          refine csSup_le (muMax_set_nonempty _ _) ?_
          rintro r ⟨θ, rfl⟩
          have hu : Real.cos θ ^ 2 + Real.sin θ ^ 2 ≠ 0 := by
            rw [Real.cos_sq_add_sin_sq]; norm_num
          rw [div_self (ne_of_gt ((E _).halfWidth_pos hu))]
        | succ r ih =>
          intro hr
          have hr' : r ≤ k := Nat.le_of_succ_le hr
          have h1 := ih hr'
          have h2 := hz_step ⟨r, hr⟩
          have h3 := hsubm (E (z ⟨0, Nat.zero_lt_succ k⟩))
            (E (z ⟨r, Nat.lt_succ_of_le hr'⟩)) (E (z ⟨r + 1, Nat.lt_succ_of_le hr⟩))
            (hz_mono _ _ (Nat.zero_le _)) (hz_mono _ _ (Nat.le_succ _))
          have hpow : γ ^ (r + 1) = γ ^ r * γ := by rw [pow_succ]
          rw [hpow]
          exact le_trans h3 (mul_le_mul h1 h2 (le_of_lt (muMax_pos _ _)) (pow_nonneg hγ0 r))
      have hhi := hchain k (le_refl k)
      -- Lower bound `1 / 12 ≤ muMax` from `[0, 1/6] × {0} ⊆ E(z_0)` and `E(z_k) ⊆ B²`:
      have hlo : (1 / 12 : ℝ) ≤
          muMax (E (z ⟨0, Nat.zero_lt_succ k⟩)) (E (z ⟨k, Nat.lt_succ_self k⟩)) := by
        have h0in : ((0 : ℝ), (0 : ℝ)) ∈ (E (z ⟨0, Nat.zero_lt_succ k⟩)).toSet :=
          hseg _ 0 (le_refl 0) (by norm_num)
        have h16in : ((1 / 6 : ℝ), (0 : ℝ)) ∈ (E (z ⟨0, Nat.zero_lt_succ k⟩)).toSet :=
          hseg _ (1 / 6) (by norm_num) (le_refl _)
        have hpos1 : (1 / 6 : ℝ) ≤ (E (z ⟨0, Nat.zero_lt_succ k⟩)).supportFn (1, 0) := by
          have := (E _).dot_le_supportFn h16in (1, 0)
          linarith
        have hpos2 : (0 : ℝ) ≤ (E (z ⟨0, Nat.zero_lt_succ k⟩)).supportFn (-1, 0) := by
          have := (E _).dot_le_supportFn h0in (-1, 0)
          linarith
        have hw1 : (1 / 12 : ℝ) ≤ (E (z ⟨0, Nat.zero_lt_succ k⟩)).halfWidth (1, 0) := by
          rw [ShapeEllipse.halfWidth_eq_avg]
          have : (-(1 : ℝ), -(0 : ℝ)) = (-1, 0) := by norm_num
          rw [this]
          linarith
        have hw2 : (E (z ⟨k, Nat.lt_succ_self k⟩)).halfWidth (1, 0) ≤ 1 := by
          have hB := ShapeEllipse.subset_halfWidth_le (e₁ := E (z ⟨k, Nat.lt_succ_self k⟩))
            (e₂ := unitDiskEllipse) (by rw [unitDiskEllipse_toSet]; exact hsubB _) (1, 0)
          have hu : unitDiskEllipse.halfWidth (1, 0) = 1 := by
            simp [unitDiskEllipse, ShapeEllipse.halfWidth]
          linarith
        have hw2pos : 0 < (E (z ⟨k, Nat.lt_succ_self k⟩)).halfWidth (1, 0) :=
          (E _).halfWidth_pos (by norm_num)
        have hle0 := halfWidth_div_le_muMax (E (z ⟨0, Nat.zero_lt_succ k⟩))
          (E (z ⟨k, Nat.lt_succ_self k⟩)) 0
        simp only [Real.cos_zero, Real.sin_zero] at hle0
        have hdiv : (1 / 12 : ℝ) ≤
            (E (z ⟨0, Nat.zero_lt_succ k⟩)).halfWidth (1, 0) /
            (E (z ⟨k, Nat.lt_succ_self k⟩)).halfWidth (1, 0) := by
          rw [le_div_iff₀ hw2pos]
          nlinarith
        exact le_trans hdiv hle0
      linarith
    · -- `cStar = 1`: every `2^4`-box has `γ < muMax`!
      let ι : Fin 4 → Fin N → Fin M :=
        fun i x => ι' i (Fin.castLE (le_max_right (k + 1) N) x)
      refine ⟨ι, fun i => (hι' i).comp (Fin.castLEOrderEmb (le_max_right (k + 1) N)).strictMono,
        fun a b hab => ?_⟩
      let a' : Fin 4 → Fin (max (k + 1) N) := fun i => Fin.castLE (le_max_right (k + 1) N) (a i)
      let b' : Fin 4 → Fin (max (k + 1) N) := fun i => Fin.castLE (le_max_right (k + 1) N) (b i)
      have hab' : ∀ i, a' i < b' i := fun i => hab i
      have hq := hcol a' b' hab'
      dsimp [col] at hq
      by_contra hle
      push Not at hle
      change muMax (E (fun i => ι' i (a' i))) (E (fun i => ι' i (b' i))) ≤ γ at hle
      simp [hle] at hq
      exact hc0 hq.symm

/-! ### C16: Lemma 5.8 — `Λ`-Iteration Boost -/

/-- C16: Lemma 5.8 (`Λ`-Iteration Boost). -/
theorem lem_5_8_lambda_boost_proved
    (E₀ E₁ E₂ : Set (ℝ × ℝ)) (c₀ c₁ : ℝ × ℝ) (Λ₁ Λ₂ : ℝ)
    (hΛ₁ : 1 < Λ₁) (hΛ₂ : 1 < Λ₂)
    (hconv₁ : Convex ℝ E₁)
    (hsym₀ : ∀ v : ℝ × ℝ, (c₀.1 + v.1, c₀.2 + v.2) ∈ E₀ → (c₀.1 - v.1, c₀.2 - v.2) ∈ E₀)
    (hsym₁ : ∀ v : ℝ × ℝ, (c₁.1 + v.1, c₁.2 + v.2) ∈ E₁ → (c₁.1 - v.1, c₁.2 - v.2) ∈ E₁)
    (h01 : ∀ p ∈ E₀, (c₀.1 + Λ₁ * (p.1 - c₀.1), c₀.2 + Λ₁ * (p.2 - c₀.2)) ∈ E₁)
    (h12 : ∀ p ∈ E₁, (c₁.1 + Λ₂ * (p.1 - c₁.1), c₁.2 + Λ₂ * (p.2 - c₁.2)) ∈ E₂) :
    ∀ p ∈ E₀,
      (c₀.1 + Λ₁ * (Λ₂ - 1) * (p.1 - c₀.1), c₀.2 + Λ₁ * (Λ₂ - 1) * (p.2 - c₀.2)) ∈ E₂ := by
  have _ := hΛ₁
  intro p hp
  let v1 := p.1 - c₀.1
  let v2 := p.2 - c₀.2
  have hp_pos : (c₀.1 + Λ₁ * v1, c₀.2 + Λ₁ * v2) ∈ E₁ := h01 p hp
  have hp_sym0 : (c₀.1 - v1, c₀.2 - v2) ∈ E₀ := by
    apply hsym₀ (v1, v2)
    have : (c₀.1 + v1, c₀.2 + v2) = p := by ext <;> dsimp [v1, v2] <;> ring
    rwa [this]
  have hp_neg : (c₀.1 - Λ₁ * v1, c₀.2 - Λ₁ * v2) ∈ E₁ := by
    have h := h01 _ hp_sym0
    have heq : (c₀.1 + Λ₁ * (c₀.1 - v1 - c₀.1), c₀.2 + Λ₁ * (c₀.2 - v2 - c₀.2)) =
        (c₀.1 - Λ₁ * v1, c₀.2 - Λ₁ * v2) := by ext <;> ring
    rwa [heq] at h
  -- Midpoint of `hp_pos` and `hp_neg` puts `c₀ ∈ E₁`:
  have hc₀_in : c₀ ∈ E₁ := by
    have hmid := hconv₁ hp_pos hp_neg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have heq : (1 / 2 : ℝ) • (c₀.1 + Λ₁ * v1, c₀.2 + Λ₁ * v2) +
        (1 / 2 : ℝ) • (c₀.1 - Λ₁ * v1, c₀.2 - Λ₁ * v2) = c₀ := by
      ext <;> simp <;> ring
    rwa [heq] at hmid
  -- Reflect `hp_neg` across `c₁` to get `2 c₁ - c₀ + Λ₁ v ∈ E₁`, then midpoint with `hp_pos` gives `c₁ + Λ₁ v ∈ E₁`:
  have hp_refl : (2 * c₁.1 - c₀.1 + Λ₁ * v1, 2 * c₁.2 - c₀.2 + Λ₁ * v2) ∈ E₁ := by
    have h := hsym₁ (c₀.1 - Λ₁ * v1 - c₁.1, c₀.2 - Λ₁ * v2 - c₁.2) (by
      have heq : (c₁.1 + (c₀.1 - Λ₁ * v1 - c₁.1), c₁.2 + (c₀.2 - Λ₁ * v2 - c₁.2)) =
          (c₀.1 - Λ₁ * v1, c₀.2 - Λ₁ * v2) := by ext <;> ring
      rwa [heq])
    have heq : (c₁.1 - (c₀.1 - Λ₁ * v1 - c₁.1), c₁.2 - (c₀.2 - Λ₁ * v2 - c₁.2)) =
        (2 * c₁.1 - c₀.1 + Λ₁ * v1, 2 * c₁.2 - c₀.2 + Λ₁ * v2) := by ext <;> ring
    rwa [heq] at h
  have hc₁v_in : (c₁.1 + Λ₁ * v1, c₁.2 + Λ₁ * v2) ∈ E₁ := by
    have hmid := hconv₁ hp_pos hp_refl (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have heq : (1 / 2 : ℝ) • (c₀.1 + Λ₁ * v1, c₀.2 + Λ₁ * v2) +
        (1 / 2 : ℝ) • (2 * c₁.1 - c₀.1 + Λ₁ * v1, 2 * c₁.2 - c₀.2 + Λ₁ * v2) =
        (c₁.1 + Λ₁ * v1, c₁.2 + Λ₁ * v2) := by
      ext <;> simp <;> ring
    rwa [heq] at hmid
  -- Convex combination `(1/Λ₂) c₀ + ((Λ₂ - 1)/Λ₂) (c₁ + Λ₁ v) ∈ E₁`:
  have hΛ₂_pos : 0 < Λ₂ := by linarith
  have hΛ₂_ne : Λ₂ ≠ 0 := ne_of_gt hΛ₂_pos
  have hw1 : 0 ≤ 1 / Λ₂ := le_of_lt (one_div_pos.mpr hΛ₂_pos)
  have hw2 : 0 ≤ (Λ₂ - 1) / Λ₂ := div_nonneg (by linarith) (le_of_lt hΛ₂_pos)
  have hwsum : 1 / Λ₂ + (Λ₂ - 1) / Λ₂ = 1 := by field_simp; ring
  have hq_in := hconv₁ hc₀_in hc₁v_in hw1 hw2 hwsum
  have hfin := h12 _ hq_in
  have heq :
      (c₁.1 + Λ₂ * (((1 / Λ₂ : ℝ) • c₀ + ((Λ₂ - 1) / Λ₂ : ℝ) • (c₁.1 + Λ₁ * v1, c₁.2 + Λ₁ * v2)).1 - c₁.1),
       c₁.2 + Λ₂ * (((1 / Λ₂ : ℝ) • c₀ + ((Λ₂ - 1) / Λ₂ : ℝ) • (c₁.1 + Λ₁ * v1, c₁.2 + Λ₁ * v2)).2 - c₁.2)) =
      (c₀.1 + Λ₁ * (Λ₂ - 1) * v1, c₀.2 + Λ₁ * (Λ₂ - 1) * v2) := by
    ext <;> simp <;> field_simp <;> ring
  rwa [heq] at hfin

/-! ### C17: Lemma 5.9 — Diagonal Support-Axis Equivalence -/

/-- C17: Lemma 5.9 (Diagonal Support-Axis Equivalence). -/
theorem lem_5_9_diag_axis_proved
    (M : ℕ) (hM : 5 ≤ M) (Hpos Hneg : (Fin 4 → Fin M) → ℝ)
    (jPos jNeg : Fin 4) (Λ : ℝ) (hΛ : 3 ≤ Λ)
    (hLexPos : ∀ x y : Fin 4 → Fin M, x jPos < y jPos → Hpos x < Hpos y)
    (hLexNeg : ∀ x y : Fin 4 → Fin M, x jNeg < y jNeg → Hneg x < Hneg y)
    (hStep : ∀ (x : Fin 4 → Fin M) (hx : ∀ i, (x i).1 + 1 < M),
      let x' : Fin 4 → Fin M := fun i => ⟨(x i).1 + 1, hx i⟩
      0 < max (Hpos x) (Hneg x) ∧
      ((Λ - 1) / 2) * max (Hpos x) (Hneg x) ≤ Hpos x' ∧
      ((Λ - 1) / 2) * max (Hpos x) (Hneg x) ≤ Hneg x') :
    jPos = jNeg := by
  by_contra hne
  let x : Fin 4 → Fin M := fun i => if i = jNeg then ⟨2, by omega⟩ else ⟨0, by omega⟩
  have hx_lt : ∀ i, (x i).1 + 1 < M := fun i => by dsimp [x]; split_ifs <;> dsimp <;> omega
  let x' : Fin 4 → Fin M := fun i => ⟨(x i).1 + 1, hx_lt i⟩
  let y : Fin 4 → Fin M := fun i => if i = jPos then ⟨2, by omega⟩ else ⟨0, by omega⟩
  have hy_lt : ∀ i, (y i).1 + 1 < M := fun i => by dsimp [y]; split_ifs <;> dsimp <;> omega
  let z : Fin 4 → Fin M := fun i => ⟨(y i).1 + 1, hy_lt i⟩
  have hstX := hStep x hx_lt
  have hstY := hStep y hy_lt
  have hfac : 1 ≤ (Λ - 1) / 2 := by linarith
  have h1 : Hneg x ≤ Hpos x' := by
    have hm1 : Hneg x ≤ max (Hpos x) (Hneg x) := le_max_right _ _
    have hm2 : max (Hpos x) (Hneg x) ≤ ((Λ - 1) / 2) * max (Hpos x) (Hneg x) := by nlinarith [hstX.1]
    exact le_trans hm1 (le_trans hm2 hstX.2.1)
  have h2 : Hpos x' < Hpos y := by
    apply hLexPos
    dsimp [x', x, y]
    simp [hne]
  have h3 : Hpos y ≤ Hneg z := by
    have hm1 : Hpos y ≤ max (Hpos y) (Hneg y) := le_max_left _ _
    have hm2 : max (Hpos y) (Hneg y) ≤ ((Λ - 1) / 2) * max (Hpos y) (Hneg y) := by nlinarith [hstY.1]
    exact le_trans hm1 (le_trans hm2 hstY.2.2)
  have h4 : Hneg z < Hneg x := by
    apply hLexNeg
    dsimp [z, y, x]
    simp [Ne.symm hne]
  linarith

/-! ### C18: Lemma 5.10 — Angle-Containment Bound -/

/-- C18: Lemma 5.10 (Angle-Containment Bound). -/
theorem lem_5_10_angle_bound_proved
    (e₁ e₂ : ShapeEllipse) (θ₁ θ₂ : ℝ)
    (h12 : e₁.toSet ⊆ e₂.toSet)
    (hmax₁ : e₁.halfWidth (Real.cos θ₁, Real.sin θ₁) = e₁.aMax)
    (hmin₂ : e₂.halfWidth (-Real.sin θ₂, Real.cos θ₂) = e₂.aMin) :
    e₁.aMin ≤ e₂.aMin ∧
    e₁.aMax ≤ e₂.aMax ∧
    e₁.aMax * |Real.sin (θ₂ - θ₁)| ≤ e₂.aMin := by
  refine ⟨ShapeEllipse.subset_aMin_le h12, ShapeEllipse.subset_aMax_le h12, ?_⟩
  -- Express `Σ₁` in the orthonormal basis `v₁ = (cos θ₁, sin θ₁)`, `v₁⊥ = (-sin θ₁, cos θ₁)`:
  let c1 := Real.cos θ₁
  let s1 := Real.sin θ₁
  have hcs1 : c1 ^ 2 + s1 ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₁
  let a := e₁.s11 * c1 ^ 2 + 2 * e₁.s12 * c1 * s1 + e₁.s22 * s1 ^ 2
  let b := e₁.s11 * c1 * (-s1) + e₁.s12 * (c1 ^ 2 - s1 ^ 2) + e₁.s22 * s1 * c1
  let d := e₁.s11 * (-s1) ^ 2 + 2 * e₁.s12 * (-s1) * c1 + e₁.s22 * c1 ^ 2
  have ha : a = e₁.aMax ^ 2 := by
    have hsq := congrArg (· ^ 2) hmax₁
    dsimp [ShapeEllipse.halfWidth] at hsq
    rwa [Real.sq_sqrt (e₁.quadForm_nonneg (Real.cos θ₁, Real.sin θ₁))] at hsq
  have htr_id : a + d = e₁.aMax ^ 2 + e₁.aMin ^ 2 := by
    rw [e₁.aMax_sq, e₁.aMin_sq]
    have h1 : a + d = e₁.trace * (c1 ^ 2 + s1 ^ 2) := by
      dsimp [a, d, ShapeEllipse.trace]; ring
    rw [h1, hcs1]; ring
  have hd : d = e₁.aMin ^ 2 := by linarith
  have hdet_id : a * d - b ^ 2 = e₁.det * (c1 ^ 2 + s1 ^ 2) ^ 2 := by
    dsimp [a, b, d, ShapeEllipse.det]; ring
  have hprod_sq : e₁.aMax ^ 2 * e₁.aMin ^ 2 = e₁.det := by
    have h := congrArg (· ^ 2) e₁.aMin_mul_aMax
    rw [Real.sq_sqrt (le_of_lt e₁.det_pos)] at h
    nlinarith
  have hb : b = 0 := by
    rw [ha, hd, hcs1] at hdet_id
    nlinarith [sq_nonneg b]
  -- Evaluate `u = (-sin θ₂, cos θ₂) = (-sin(θ₂ - θ₁)) v₁ + (cos(θ₂ - θ₁)) v₁⊥`:
  let u : ℝ × ℝ := (-Real.sin θ₂, Real.cos θ₂)
  let α := -Real.sin (θ₂ - θ₁)
  let β := Real.cos (θ₂ - θ₁)
  have hu1 : u.1 = α * c1 + β * (-s1) := by
    dsimp [u, α, β, c1, s1]
    rw [Real.sin_sub, Real.cos_sub]
    have h1 : Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₁
    have h2 : -(Real.sin θ₂ * Real.cos θ₁ - Real.cos θ₂ * Real.sin θ₁) * Real.cos θ₁ +
        (Real.cos θ₂ * Real.cos θ₁ + Real.sin θ₂ * Real.sin θ₁) * -Real.sin θ₁ =
        -Real.sin θ₂ * (Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) := by ring
    rw [h2, h1, mul_one]
  have hu2 : u.2 = α * s1 + β * c1 := by
    dsimp [u, α, β, c1, s1]
    rw [Real.sin_sub, Real.cos_sub]
    have h1 : Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₁
    have h2 : -(Real.sin θ₂ * Real.cos θ₁ - Real.cos θ₂ * Real.sin θ₁) * Real.sin θ₁ +
        (Real.cos θ₂ * Real.cos θ₁ + Real.sin θ₂ * Real.sin θ₁) * Real.cos θ₁ =
        Real.cos θ₂ * (Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) := by ring
    rw [h2, h1, mul_one]
  have hquad : e₁.s11 * u.1 ^ 2 + 2 * e₁.s12 * u.1 * u.2 + e₁.s22 * u.2 ^ 2 =
      a * α ^ 2 + 2 * b * α * β + d * β ^ 2 := by
    rw [hu1, hu2]
    dsimp [a, b, d]
    ring
  have hlb : e₁.aMax * |Real.sin (θ₂ - θ₁)| ≤ e₁.halfWidth u := by
    dsimp [ShapeEllipse.halfWidth]
    rw [hquad, ha, hb, hd]
    have hge : (e₁.aMax * |Real.sin (θ₂ - θ₁)|) ^ 2 ≤
        e₁.aMax ^ 2 * α ^ 2 + 2 * 0 * α * β + e₁.aMin ^ 2 * β ^ 2 := by
      have hα : α ^ 2 = |Real.sin (θ₂ - θ₁)| ^ 2 := by
        dsimp [α]; rw [neg_sq, sq_abs]
      rw [hα]
      nlinarith [sq_nonneg (e₁.aMin * β)]
    exact Real.le_sqrt_of_sq_le hge
  have hub : e₁.halfWidth u ≤ e₂.aMin := by
    rw [← hmin₂]
    exact ShapeEllipse.subset_halfWidth_le h12 u
  exact le_trans hlb hub

end EllipseOrders.Proofs
