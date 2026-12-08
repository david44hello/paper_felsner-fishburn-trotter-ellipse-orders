module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.PolarContract
public import EllipseOrders.Proofs.Case2Refutation

@[expose] public section

noncomputable section

/-!
# Section 5.3: Refutation of Case 1 (`thm:case1`) & Complete Case-II Refutation (`cor:frontB`)

Proves:
- `nearDisk_of_dualCoeffs_bound`: linear `nearDisk (5 * δ)` bound from dual-quartic coefficients;
- `exists_real_grid_of_ultra`: zero-Tarski–Seidenberg `UltraTree` finite-intersection transfer to `ℝ`;
- `branch1A_refute` & `branch1B_refute`: the two branches of Case 1;
- `thm_5_7_case1_of` (`thm:case1`) and `cor_5_12_case_ii_refutation_of` (`cor:frontB` -> `C22`).
-/

namespace EllipseOrders.Proofs

open Filter UltraTree ShapeEllipseU PolarContract

namespace Case1Refutation

/-! ### Part 0: Small Algebraic / Infinitesimal / Rotation Helpers -/

private lemma isFinite_nat (T : UltraTree) (n : ℕ) : IsFinite (n : T.carrier) := by
  have h := isFinite_ofReal T (n : ℝ)
  rwa [ofReal_natCast] at h

private lemma isFinite_ofNat_val (T : UltraTree) (n : ℕ) [n.AtLeastTwo] :
    IsFinite (OfNat.ofNat n : T.carrier) :=
  isFinite_nat T n

private lemma isFinite_neg_ofNat_val (T : UltraTree) (n : ℕ) [n.AtLeastTwo] :
    IsFinite (-(OfNat.ofNat n : T.carrier)) :=
  (isFinite_ofNat_val T n).neg

private lemma isFinite_rat (T : UltraTree) (q : ℚ) : IsFinite (q : T.carrier) := by
  have h := isFinite_ofReal T (q : ℝ)
  rwa [ofReal_ratCast] at h

private lemma isFinite_inv_two (T : UltraTree) : IsFinite ((2 : T.carrier)⁻¹) := by
  have h := isFinite_rat T (1 / 2)
  simpa using h

private lemma isFinite_half (T : UltraTree) : IsFinite ((1 / 2 : T.carrier)) := by
  have h := isFinite_rat T (1 / 2)
  simpa using h

private lemma isFinite_quarter (T : UltraTree) : IsFinite ((1 / 4 : T.carrier)) := by
  have h := isFinite_rat T (1 / 4)
  simpa using h

private lemma isFinite_five_halves (T : UltraTree) : IsFinite ((5 / 2 : T.carrier)) := by
  have h := isFinite_rat T (5 / 2)
  simpa using h

private lemma ofReal_half (T : UltraTree) : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
  rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num

private lemma ofReal_sixth (T : UltraTree) : ofReal T (1 / 6 : ℝ) = (1 / 6 : T.carrier) := by
  rw [show (1 / 6 : ℝ) = ((1 / 6 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num

private lemma ofReal_tenth (T : UltraTree) : ofReal T (1 / 10 : ℝ) = (1 / 10 : T.carrier) := by
  rw [show (1 / 10 : ℝ) = ((1 / 10 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num

private lemma ofReal_hundredth (T : UltraTree) : ofReal T (1 / 100 : ℝ) = (1 / 100 : T.carrier) := by
  rw [show (1 / 100 : ℝ) = ((1 / 100 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num

private lemma isFinite_sq {T : UltraTree} {x : T.carrier} (hx : IsFinite x) : IsFinite (x ^ 2) := by
  rw [sq]; exact hx.mul hx

private lemma isInfinitesimal_mul_left_finite {T : UltraTree} {x y : T.carrier}
    (hx : IsFinite x) (hy : IsInfinitesimal y) : IsInfinitesimal (x * y) := by
  rw [mul_comm]; exact hy.mul_finite hx

private lemma isInfinitesimal_sq {T : UltraTree} {x : T.carrier} (hx : IsInfinitesimal x) :
    IsInfinitesimal (x ^ 2) := by
  rw [sq]; exact hx.mul_finite hx.isFinite

private lemma isInfinitesimal_abs_div {T : UltraTree} {x y : T.carrier} (hy : 0 < y)
    (h : IsInfinitesimal (x / y)) : IsInfinitesimal (|x| / y) :=
  h.of_abs_le (by rw [abs_div, abs_div, abs_abs, abs_of_pos hy])

private lemma inf_of_sq {T : UltraTree} (x : T.carrier) (hx : IsInfinitesimal (x ^ 2)) :
    IsInfinitesimal x := fun δ hδ => by
  have h1 := abs_le.1 (hx (δ ^ 2) (sq_pos_of_pos hδ))
  rw [map_pow] at h1
  have hδ_nn : 0 ≤ ofReal T δ := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).2 hδ.le
  rw [abs_le]; constructor <;> nlinarith only [h1.2, hδ_nn]

private lemma rotate_unitDisk {T : UltraTree} (θ : T.carrier) :
    (unitDisk T).rotate θ = unitDisk T := by
  have hcs := cosU_sq_add_sinU_sq T θ
  apply ShapeEllipseU.ext
  · simp [rotate, unitDisk, affineMap]
  · simp [rotate, unitDisk, affineMap]
  · simp only [rotate, unitDisk, affineMap]; linear_combination hcs
  · simp only [rotate, unitDisk, affineMap]; ring
  · simp only [rotate, unitDisk, affineMap]; linear_combination hcs

private lemma rotate_neg_cancel {T : UltraTree} (e : ShapeEllipseU T) (θ : T.carrier) :
    (e.rotate (-θ)).rotate θ = e := by
  have hcs := cosU_sq_add_sinU_sq T θ
  apply ShapeEllipseU.ext
  · simp only [rotate, affineMap, cosU_neg, sinU_neg]; linear_combination e.cx * hcs
  · simp only [rotate, affineMap, cosU_neg, sinU_neg]; linear_combination e.cy * hcs
  · simp only [rotate, affineMap, cosU_neg, sinU_neg]
    linear_combination e.s11 * (cosU T θ ^ 2 + sinU T θ ^ 2 + 1) * hcs
  · simp only [rotate, affineMap, cosU_neg, sinU_neg]
    linear_combination e.s12 * (cosU T θ ^ 2 + sinU T θ ^ 2 + 1) * hcs
  · simp only [rotate, affineMap, cosU_neg, sinU_neg]
    linear_combination e.s22 * (cosU T θ ^ 2 + sinU T θ ^ 2 + 1) * hcs

private lemma rotate_cancel_neg {T : UltraTree} (e : ShapeEllipseU T) (θ : T.carrier) :
    (e.rotate θ).rotate (-θ) = e := by
  have h := rotate_neg_cancel e (-θ)
  rwa [neg_neg] at h

/-! ### Part 1: Linear `nearDisk` Bound from Dual-Quartic Coefficients & Trig Helpers -/

/-- If `e ⊆ B²_T` and `|e.dualCoeff_k| ≤ δ` for `k = 0..4` with `0 ≤ δ ≤ 1/100`,
then `e.nearDisk (5 * δ)` (linear in `δ`!). -/
lemma nearDisk_of_dualCoeffs_bound {T : UltraTree} {e : ShapeEllipseU T} {δ : T.carrier}
    (heB : e.toSet ⊆ unitDisk2DU T) (hδ0 : 0 ≤ δ) (hδ : δ ≤ (1 / 100 : T.carrier))
    (h0 : |e.dualCoeff0| ≤ δ) (h1 : |e.dualCoeff1| ≤ δ) (h2 : |e.dualCoeff2| ≤ δ)
    (h3 : |e.dualCoeff3| ≤ δ) (h4 : |e.dualCoeff4| ≤ δ) :
    e.nearDisk (5 * δ) := by
  have hsub' : e.toSet ⊆ (unitDisk T).toSet := by rwa [unitDisk_toSet]
  have hsup_le1 : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 → e.supportFn u ≤ 1 := fun u hu => by
    have h := (subset_iff_supportFn_le T e (unitDisk T)).1 hsub' u
    simpa [unitDisk, supportFn, halfWidth, quadForm, hu, sqrtU_one] using h
  -- Product bound `(1 - h_e(u)) * (1 + h_e(-u)) ≤ 5 * δ` for EVERY unit vector `u`!
  have hprod : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
      (1 - e.supportFn u) * (1 + e.supportFn (-u.1, -u.2)) ≤ 5 * δ := by
    intro u hu
    by_cases hsouth : u.2 = -1
    · have hu1 : u.1 = 0 := sq_eq_zero_iff.1 (by nlinarith only [hu, hsouth])
      have hu_eq : u = (0, -1) := Prod.ext hu1 hsouth
      rw [hu_eq]
      have hcalc : (1 - e.supportFn (0, -1)) * (1 + e.supportFn (-(0 : T.carrier), -(-1 : T.carrier))) =
          e.dualCoeff4 := by
        simp only [neg_zero, neg_neg, supportFn, halfWidth, quadForm]
        have hq1 : e.s11 * 0 ^ 2 + 2 * e.s12 * 0 * (-1) + e.s22 * (-1) ^ 2 = e.s22 := by ring
        have hq2 : e.s11 * 0 ^ 2 + 2 * e.s12 * 0 * 1 + e.s22 * 1 ^ 2 = e.s22 := by ring
        rw [hq1, hq2]
        have hsq := sqrtU_sq T e.s22_pos.le
        unfold ShapeEllipseU.dualCoeff4
        linear_combination -hsq
      rw [hcalc]
      linarith only [(abs_le.1 h4).2, hδ0]
    · have h1p : 1 + u.2 ≠ 0 := fun h => hsouth (by linarith)
      set w := u.1 / (1 + u.2)
      have hu_st : uStereoU T w = u := by
        unfold uStereoU
        have hden : 1 + w ^ 2 = 2 / (1 + u.2) := by
          dsimp [w]; field_simp [h1p]
          have : u.1 ^ 2 = 1 - u.2 ^ 2 := by linarith only [hu]
          nlinarith only [this]
        ext
        · dsimp only [w]; rw [hden]; field_simp [h1p]
        · dsimp only
          have hnum : 1 - w ^ 2 = 2 * u.2 / (1 + u.2) := by
            dsimp [w]; field_simp [h1p]
            have : u.1 ^ 2 = 1 - u.2 ^ 2 := by linarith only [hu]
            nlinarith only [this]
          rw [hnum, hden]; field_simp [h1p]
      have hdq := (dualQuartic_part1_ultra T e heB w).1
      rw [hu_st, dualQuartic_eq_poly_ultra] at hdq
      have h1w2_pos : 0 < (1 + w ^ 2) ^ 2 := by positivity
      -- `|A₀ + A₁ w + A₂ w² + A₃ w³ + A₄ w⁴| ≤ 5 * δ * (1 + w²)²`
      have hpoly_le : e.dualCoeff0 + e.dualCoeff1 * w + e.dualCoeff2 * w ^ 2 +
          e.dualCoeff3 * w ^ 3 + e.dualCoeff4 * w ^ 4 ≤ 5 * δ * (1 + w ^ 2) ^ 2 := by
        have hw1 : |w| ≤ (1 + w ^ 2) ^ 2 := by
          have : |w| ≤ 1 + w ^ 2 := by nlinarith only [sq_nonneg (|w| - 1), sq_abs w]
          nlinarith only [this, sq_nonneg w]
        have hw2 : w ^ 2 ≤ (1 + w ^ 2) ^ 2 := by nlinarith only [sq_nonneg w]
        have hw3 : |w ^ 3| ≤ (1 + w ^ 2) ^ 2 := by
          rw [abs_pow]
          have h1' : |w| ^ 3 ≤ |w| ^ 2 * (1 + |w| ^ 2) := by
            have : |w| ≤ 1 + |w| ^ 2 := by nlinarith only [sq_nonneg (|w| - 1)]
            nlinarith only [this, sq_nonneg |w|]
          rw [sq_abs] at h1'
          nlinarith only [h1', sq_nonneg w]
        have hw4 : w ^ 4 ≤ (1 + w ^ 2) ^ 2 := by nlinarith only [sq_nonneg w]
        have ht0 : e.dualCoeff0 ≤ δ * (1 + w ^ 2) ^ 2 := by
          have h1' : 1 ≤ (1 + w ^ 2) ^ 2 := by nlinarith only [sq_nonneg w]
          nlinarith only [(abs_le.1 h0).2, hδ0, h1']
        have ht1 : e.dualCoeff1 * w ≤ δ * (1 + w ^ 2) ^ 2 := by
          have hle := le_abs_self (e.dualCoeff1 * w)
          rw [abs_mul] at hle
          have hm := mul_le_mul h1 hw1 (abs_nonneg w) hδ0
          linarith only [hle, hm]
        have ht2 : e.dualCoeff2 * w ^ 2 ≤ δ * (1 + w ^ 2) ^ 2 := by
          have hle := le_abs_self (e.dualCoeff2 * w ^ 2)
          rw [abs_mul, abs_of_nonneg (sq_nonneg w)] at hle
          have hm := mul_le_mul h2 hw2 (sq_nonneg w) hδ0
          linarith only [hle, hm]
        have ht3 : e.dualCoeff3 * w ^ 3 ≤ δ * (1 + w ^ 2) ^ 2 := by
          have hle := le_abs_self (e.dualCoeff3 * w ^ 3)
          rw [abs_mul] at hle
          have hm := mul_le_mul h3 hw3 (abs_nonneg _) hδ0
          linarith only [hle, hm]
        have ht4 : e.dualCoeff4 * w ^ 4 ≤ δ * (1 + w ^ 2) ^ 2 := by
          have hle := le_abs_self (e.dualCoeff4 * w ^ 4)
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : T.carrier) ≤ w ^ 4)] at hle
          have hm := mul_le_mul h4 hw4 (by positivity) hδ0
          linarith only [hle, hm]
        linarith only [ht0, ht1, ht2, ht3, ht4]
      rw [hdq] at hpoly_le
      nlinarith only [hpoly_le, h1w2_pos]
  -- Bootstrap: first `(1 - h(u))² ≤ 5 δ ≤ 1/20` → `h(u) ≥ 3/4` → `1 + h(-u) ≥ 7/4 ≥ 1` → `1 - h(u) ≤ 5 δ`!
  have hge_34 : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 → (3 / 4 : T.carrier) ≤ e.supportFn u := by
    intro u hu
    have hp := hprod u hu
    have hsum_nn : 0 ≤ e.supportFn u + e.supportFn (-u.1, -u.2) := by
      have havg : e.supportFn u + e.supportFn (-u.1, -u.2) = 2 * e.halfWidth u := by
        simp only [supportFn, halfWidth, quadForm]
        have hq : e.s11 * (-u.1) ^ 2 + 2 * e.s12 * (-u.1) * (-u.2) + e.s22 * (-u.2) ^ 2 =
            e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2 := by ring
        rw [hq]; ring
      rw [havg]; exact mul_nonneg two_pos.le (sqrtU_nonneg T _)
    have h1m_nn : 0 ≤ 1 - e.supportFn u := sub_nonneg.2 (hsup_le1 u hu)
    have hsq : (1 - e.supportFn u) ^ 2 ≤ 5 * δ := by
      have h1 : 1 - e.supportFn u ≤ 1 + e.supportFn (-u.1, -u.2) := by linarith only [hsum_nn]
      nlinarith only [hp, h1, h1m_nn]
    nlinarith only [hsq, hδ, h1m_nn]
  intro θ
  let u : T.carrier × T.carrier := (cosU T θ, sinU T θ)
  have hu1 : u.1 ^ 2 + u.2 ^ 2 = 1 := cosU_sq_add_sinU_sq T θ
  have hu1' : (-u.1) ^ 2 + (-u.2) ^ 2 = 1 := by linarith only [hu1]
  have hle1 : e.supportFn u ≤ 1 := hsup_le1 u hu1
  have hge : (3 / 4 : T.carrier) ≤ e.supportFn (-u.1, -u.2) := hge_34 (-u.1, -u.2) hu1'
  have hp := hprod u hu1
  have h1m_le : 1 - e.supportFn u ≤ 5 * δ := by
    have h1 : (1 : T.carrier) ≤ 1 + e.supportFn (-u.1, -u.2) := by linarith only [hge]
    nlinarith only [hp, h1, sub_nonneg.2 hle1]
  change |e.supportFn u - 1| ≤ 5 * δ
  rw [abs_of_nonpos (sub_nonpos.2 hle1)]
  linarith only [h1m_le]

private lemma one_sub_cos_real (x : ℝ) (hpi : |x| ≤ Real.pi) :
    x ^ 2 / 5 ≤ 1 - Real.cos x := by
  have hhalf : |x| / 2 ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨by positivity, by linarith only [hpi]⟩
  have hsin := Real.mul_le_sin hhalf.1 hhalf.2
  have h2pi : (2 : ℝ) / Real.pi * (|x| / 2) = |x| / Real.pi := by ring
  rw [h2pi] at hsin
  have hsq : (|x| / Real.pi) ^ 2 ≤ Real.sin (|x| / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin 2
  have hcos_id : 1 - Real.cos |x| = 2 * Real.sin (|x| / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (|x| / 2)
    have h2 : 2 * (|x| / 2) = |x| := by ring
    rw [h2] at h1
    have h3 := Real.sin_sq_add_cos_sq (|x| / 2)
    linarith only [h1, h3]
  have hpi2 : Real.pi ^ 2 < 10 := by
    have hpi_lt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
    nlinarith only [hpi_lt, Real.pi_pos]
  rw [← Real.cos_abs x, hcos_id]
  have hdiv : x ^ 2 / 5 ≤ 2 * (|x| / Real.pi) ^ 2 := by
    rw [div_pow, sq_abs]
    have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 5)]
    have h1 : x ^ 2 * Real.pi ^ 2 ≤ x ^ 2 * 10 :=
      mul_le_mul_of_nonneg_left hpi2.le (sq_nonneg x)
    have h2 : 2 * (x ^ 2 / Real.pi ^ 2) * 5 = x ^ 2 * 10 / Real.pi ^ 2 := by ring
    rw [h2, le_div_iff₀ hpi2_pos]
    exact h1
  linarith only [hdiv, hsq]

/-- Elementary real-transferred lower bound `α² / 5 ≤ 1 - cosU T α` on `|α| ≤ piU T`. -/
lemma one_sub_cosU_ge_sq_div_five : (T : UltraTree) → ∀ α : T.carrier,
    |α| ≤ piU T → α ^ 2 / 5 ≤ 1 - cosU T α
  | .real, α, hpi => one_sub_cos_real α hpi
  | .ultra F U, α, hpi => by
      obtain ⟨fα, rfl⟩ := exists_mkU α
      have h1 : ∀ᶠ n in (U : Filter ℕ), |fα n| ≤ piU (F n) := by
        rw [mkU_abs, show piU (.ultra F U) = mkU (U := U) (fun n => piU (F n)) by simp [piU, ofReal_ultra], mkU_le_iff] at hpi
        exact hpi
      have h5u : (5 : (UltraTree.ultra F U).carrier) = mkU (U := U) (fun _ => 5) := mkU_ofNat 5
      have h1u : (1 : (UltraTree.ultra F U).carrier) = mkU (U := U) (fun _ => 1) := mkU_one
      rw [mkU_pow, h5u, mkU_div, cosU_ultra, h1u, mkU_sub, mkU_le_iff]
      exact h1.mono fun n hn => one_sub_cosU_ge_sq_div_five (F n) (fα n) hn

private lemma small_angle_taylor_real (x : ℝ) (h1 : |x| ≤ 1) :
    |1 - Real.cos x - x ^ 2 / 2| ≤ x ^ 4 / 12 ∧ |Real.sin x - x| ≤ |x| ^ 3 / 4 := by
  have hsin : |Real.sin x - x| ≤ |x| ^ 3 / 4 := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      have hup : Real.sin x ≤ x := Real.sin_le hx
      have hlo : x - x ^ 3 / 4 ≤ Real.sin x := by
        rcases eq_or_lt_of_le hx with rfl | hpos
        · simp
        · linarith only [(Real.sin_gt_sub_cube hpos).le, pow_nonneg hx 3]
      rw [abs_le]; constructor <;> linarith only [hup, hlo]
    · have hneg : 0 ≤ -x := neg_nonneg.2 hx
      rw [abs_of_nonpos hx]
      have hup : Real.sin (-x) ≤ -x := Real.sin_le hneg
      have hlo : -x - (-x) ^ 3 / 4 ≤ Real.sin (-x) := by
        rcases eq_or_lt_of_le hneg with h0 | hpos
        · have hx0 : x = 0 := by linarith only [h0]
          subst hx0; simp
        · linarith only [(Real.sin_gt_sub_cube hpos).le, pow_nonneg hneg 3]
      rw [Real.sin_neg] at hup hlo
      rw [abs_le]; constructor <;> linarith only [hup, hlo]
  have hcos : |1 - Real.cos x - x ^ 2 / 2| ≤ x ^ 4 / 12 := by
    have hha : 0 ≤ |x| / 2 := by positivity
    have hha1 : |x| / 2 ≤ 1 := by linarith only [h1]
    have hup : Real.sin (|x| / 2) ≤ |x| / 2 := Real.sin_le hha
    have hlo : |x| / 2 - (|x| / 2) ^ 3 / 4 ≤ Real.sin (|x| / 2) := by
      rcases eq_or_lt_of_le hha with h0 | hpos
      · rw [← h0]; simp
      · linarith only [(Real.sin_gt_sub_cube hpos).le, pow_nonneg hha 3]
    have hlo_nn : 0 ≤ |x| / 2 - (|x| / 2) ^ 3 / 4 := by
      have hsq_le : (|x| / 2) ^ 2 ≤ 1 := by nlinarith only [hha, hha1]
      have hcub_le : (|x| / 2) ^ 3 ≤ |x| / 2 := by nlinarith only [hha, hsq_le]
      linarith only [hha, hcub_le]
    have hsin_sq_up : Real.sin (|x| / 2) ^ 2 ≤ (|x| / 2) ^ 2 :=
      pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hha (by linarith [Real.pi_gt_three])) hup 2
    have hsin_sq_lo : (|x| / 2 - (|x| / 2) ^ 3 / 4) ^ 2 ≤ Real.sin (|x| / 2) ^ 2 :=
      pow_le_pow_left₀ hlo_nn hlo 2
    have hcos_id : 1 - Real.cos x = 2 * Real.sin (|x| / 2) ^ 2 := by
      rw [← Real.cos_abs x]
      have h1' := Real.cos_two_mul (|x| / 2)
      have h2' : 2 * (|x| / 2) = |x| := by ring
      rw [h2'] at h1'
      have h3' := Real.sin_sq_add_cos_sq (|x| / 2)
      linarith only [h1', h3']
    rw [hcos_id, abs_le]
    have hsq_abs : |x| ^ 2 = x ^ 2 := sq_abs x
    have h4_abs : |x| ^ 4 = x ^ 4 := by
      calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
        _ = (x ^ 2) ^ 2 := by rw [hsq_abs]
        _ = x ^ 4 := by ring
    have h6_nn : 0 ≤ |x| ^ 6 := by positivity
    constructor <;> nlinarith only [hsin_sq_up, hsin_sq_lo, hsq_abs, h4_abs, h6_nn]
  exact ⟨hcos, hsin⟩

/-- Transferred small-angle Taylor bounds on `|α| ≤ 1`:
`|1 - cosU T α - α² / 2| ≤ α⁴ / 12` and `|sinU T α - α| ≤ |α|³ / 4`. -/
lemma small_angle_taylor : (T : UltraTree) → ∀ α : T.carrier,
    |α| ≤ 1 →
    |1 - cosU T α - α ^ 2 / 2| ≤ α ^ 4 / 12 ∧ |sinU T α - α| ≤ |α| ^ 3 / 4
  | .real, α, h1 => small_angle_taylor_real α h1
  | .ultra F U, α, h1 => by
      obtain ⟨fα, rfl⟩ := exists_mkU α
      have hev : ∀ᶠ n in (U : Filter ℕ), |fα n| ≤ 1 := by
        simpa [mkU_abs, mkU_one, mkU_le_iff] using h1
      constructor
      · have h1u : (1 : (UltraTree.ultra F U).carrier) = mkU (U := U) (fun _ => 1) := mkU_one
        have h2u : (2 : (UltraTree.ultra F U).carrier) = mkU (U := U) (fun _ => 2) := mkU_ofNat 2
        have h12u : (12 : (UltraTree.ultra F U).carrier) = mkU (U := U) (fun _ => 12) := mkU_ofNat 12
        rw [cosU_ultra, h1u, h2u, h12u, mkU_pow, mkU_pow, mkU_div, mkU_div, mkU_sub, mkU_sub,
          mkU_abs, mkU_le_iff]
        exact hev.mono fun n hn => (small_angle_taylor (F n) (fα n) hn).1
      · have h4u : (4 : (UltraTree.ultra F U).carrier) = mkU (U := U) (fun _ => 4) := mkU_ofNat 4
        rw [sinU_ultra, h4u, mkU_sub, mkU_abs, mkU_abs, mkU_pow, mkU_div, mkU_le_iff]
        exact hev.mono fun n hn => (small_angle_taylor (F n) (fα n) hn).2

/-! ### Part 2: Branch 1A — Zero-Tarski–Seidenberg Transfer & Refutation -/

/-- Finite-intersection Łoś transfer: any finite `[N]^4` grid over `T : UltraTree` with fixed
real parameters `(0, 0), (1/6, 0) ∈ E x ⊆ B²` and `γ₀ * Area(E x) ≤ Area(E (x + 1))`
pulls down to a real `ShapeEllipse` grid over `ℝ`. -/
lemma exists_real_grid_of_ultra : (T : UltraTree) → ∀ (N : ℕ) (γ₀ : ℝ),
    (∃ E : (Fin 4 → Fin N) → ShapeEllipseU T,
      (∀ x y, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet) ∧
      (∀ x, (0, 0) ∈ (E x).toSet ∧ (ofReal T (1 / 6 : ℝ), 0) ∈ (E x).toSet ∧
        (E x).toSet ⊆ unitDisk2DU T) ∧
      (∀ (x : Fin 4 → Fin N) (hx : ∀ i, (x i).1 + 1 < N),
        ofReal T γ₀ * (E x).area ≤ (E (fun i => ⟨(x i).1 + 1, hx i⟩)).area)) →
    ∃ E : (Fin 4 → Fin N) → ShapeEllipse,
      (∀ x, (0, 0) ∈ (E x).toSet ∧ ((1 / 6 : ℝ), 0) ∈ (E x).toSet ∧ (E x).toSet ⊆ unitDisk2D) ∧
      (∀ x y, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet) ∧
      (∀ (x : Fin 4 → Fin N) (hx : ∀ i, (x i).1 + 1 < N),
        γ₀ * (E x).area ≤ (E (fun i => ⟨(x i).1 + 1, hx i⟩)).area)
  | .real, N, γ₀, ⟨E, hord, hgeom, hstep⟩ =>
      ⟨fun x => (E x).toRealEllipse, hgeom, hord, hstep⟩
  | .ultra F U, N, γ₀, ⟨E, hord, hgeom, hstep⟩ => by
      classical
      let seq : (Fin 4 → Fin N) → ∀ n, ShapeEllipseU (F n) :=
        fun x => Classical.choose (exists_mkEllipseU (E x))
      have hseq : ∀ x, mkEllipseU (U := U) (seq x) = E x :=
        fun x => Classical.choose_spec (exists_mkEllipseU (E x))
      -- Collect all finitely many `∀ᶠ n` conditions over `Fin 4 → Fin N`!
      have hev_ord : ∀ x y : Fin 4 → Fin N,
          ∀ᶠ n in (U : Filter ℕ), x ≤ y ↔ (seq x n).toSet ⊆ (seq y n).toSet := fun x y => by
        by_cases hxy : x ≤ y
        · have h := (hord x y).1 hxy
          rw [← hseq x, ← hseq y, toSet_subset_mkEllipseU_iff] at h
          exact h.mono fun n hn => ⟨fun _ => hn, fun _ => hxy⟩
        · have h : ¬ (E x).toSet ⊆ (E y).toSet := fun hs => hxy ((hord x y).2 hs)
          rw [← hseq x, ← hseq y, toSet_subset_mkEllipseU_iff] at h
          have hnot : ∀ᶠ n in (U : Filter ℕ), ¬ (seq x n).toSet ⊆ (seq y n).toSet :=
            (Ultrafilter.eventually_not (f := U)).2 h
          exact hnot.mono fun n hn => ⟨fun hc => absurd hc hxy, fun hc => absurd hc hn⟩
      have hev_geom : ∀ x : Fin 4 → Fin N,
          ∀ᶠ n in (U : Filter ℕ), (0, 0) ∈ (seq x n).toSet ∧
            (ofReal (F n) (1 / 6 : ℝ), 0) ∈ (seq x n).toSet ∧
            (seq x n).toSet ⊆ unitDisk2DU (F n) := fun x => by
        have hg := hgeom x
        have h0 : ∀ᶠ n in (U : Filter ℕ), (0, 0) ∈ (seq x n).toSet := by
          have := hg.1
          rw [← hseq x, mkU_zero (U := U), mem_toSet_mkEllipseU_iff] at this
          exact this
        have h16 : ∀ᶠ n in (U : Filter ℕ), (ofReal (F n) (1 / 6 : ℝ), 0) ∈ (seq x n).toSet := by
          have := hg.2.1
          rw [← hseq x, ofReal_ultra, mkU_zero (U := U), mem_toSet_mkEllipseU_iff] at this
          exact this
        have hB : ∀ᶠ n in (U : Filter ℕ), (seq x n).toSet ⊆ unitDisk2DU (F n) := by
          have := hg.2.2
          rw [← hseq x, toSet_subset_unitDisk_mkEllipseU_iff] at this
          exact this
        exact (h0.and (h16.and hB))
      have hev_step : ∀ x : Fin 4 → Fin N,
          ∀ᶠ n in (U : Filter ℕ), ∀ (hx : ∀ i, (x i).1 + 1 < N),
            ofReal (F n) γ₀ * (seq x n).area ≤ (seq (fun i => ⟨(x i).1 + 1, hx i⟩) n).area := fun x => by
        by_cases hx : ∀ i, (x i).1 + 1 < N
        · have hs := hstep x hx
          rw [← hseq x, ← hseq _, ofReal_ultra, area_mkEllipseU, area_mkEllipseU, mkU_mul, mkU_le_iff] at hs
          exact hs.mono fun n hn _ => hn
        · exact Filter.Eventually.of_forall fun _ hx' => absurd hx' hx
      -- Intersect over the finite index sets!
      have hall_ord : ∀ᶠ n in (U : Filter ℕ), ∀ x y : Fin 4 → Fin N,
          x ≤ y ↔ (seq x n).toSet ⊆ (seq y n).toSet :=
        (Filter.eventually_all.2 fun x => Filter.eventually_all.2 fun y => hev_ord x y)
      have hall_geom : ∀ᶠ n in (U : Filter ℕ), ∀ x : Fin 4 → Fin N,
          (0, 0) ∈ (seq x n).toSet ∧ (ofReal (F n) (1 / 6 : ℝ), 0) ∈ (seq x n).toSet ∧
            (seq x n).toSet ⊆ unitDisk2DU (F n) :=
        Filter.eventually_all.2 hev_geom
      have hall_step : ∀ᶠ n in (U : Filter ℕ), ∀ (x : Fin 4 → Fin N) (hx : ∀ i, (x i).1 + 1 < N),
          ofReal (F n) γ₀ * (seq x n).area ≤ (seq (fun i => ⟨(x i).1 + 1, hx i⟩) n).area :=
        Filter.eventually_all.2 hev_step
      obtain ⟨n₀, hord_n, hgeom_n, hstep_n⟩ := (hall_ord.and (hall_geom.and hall_step)).exists
      exact exists_real_grid_of_ultra (F n₀) N γ₀ ⟨fun x => seq x n₀, hord_n, hgeom_n, hstep_n⟩

/-- **Branch 1A Refutation:** If there exists `γ₀ > 1` such that for every `N ≥ 2` some Case-1 box
`E_M : [M]^4 → ℰ(T²)` (`¬ DilatesBy (E_M 0) (E_M top) 6`) contains a `[N]^4` subgrid with
`¬ HasPolarRatioGt (E_M a) (E_M b) γ₀⁻¹` on all `2^4`-boxes, then `False`. -/
lemma branch1A_refute {T : UltraTree}
    (hSingleAxis : ∀ E' : (Fin 4 → ℕ) → ShapeEllipseU ultraReal,
      IsHierarchicalOrder ultraReal 1 E' → False)
    (γ₀ : ℝ) (hγ₀ : 1 < γ₀)
    (h1A : ∀ N : ℕ, ∃ (M : ℕ) (hM : 2 ≤ M) (E_M : (Fin 4 → Fin M) → ShapeEllipseU T)
      (ι : Fin 4 → Fin N → Fin M),
      (∀ x y, x ≤ y ↔ (E_M x).toSet ⊆ (E_M y).toSet) ∧
      ¬ DilatesBy (E_M (fun _ => ⟨0, by omega⟩)) (E_M (fun _ => ⟨M - 1, by omega⟩)) 6 ∧
      (∀ i, StrictMono (ι i)) ∧
      ∀ a b : Fin 4 → Fin N, (∀ i, a i < b i) →
        ¬ HasPolarRatioGt (E_M (fun i => ι i (a i))) (E_M (fun i => ι i (b i)))
          (ofReal T γ₀⁻¹)) :
    False := by
  have hreal_diag : ∀ N : ℕ, ∃ E : (Fin 4 → Fin N) → ShapeEllipse,
      (∀ x, (0, 0) ∈ (E x).toSet ∧ ((1 / 6 : ℝ), 0) ∈ (E x).toSet ∧ (E x).toSet ⊆ unitDisk2D) ∧
      (∀ x y, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet) ∧
      (∀ (x : Fin 4 → Fin N) (hx : ∀ i, (x i).1 + 1 < N),
        γ₀ * (E x).area ≤ (E (fun i => ⟨(x i).1 + 1, hx i⟩)).area) := by
    intro N
    obtain ⟨M, hM, E_M, ι, hord, hnot6, hι_mono, hnotPol⟩ := h1A N
    have : NeZero M := ⟨by omega⟩
    let botM : Fin 4 → Fin M := fun _ => ⟨0, by omega⟩
    let topM : Fin 4 → Fin M := fun _ => ⟨M - 1, by omega⟩
    -- Normalize `E_M botM ↦ unitDisk T` via `eastNorm`!
    let E₁ : (Fin 4 → Fin M) → ShapeEllipseU T := fun x => (E_M botM).eastNorm (E_M x)
    have hE1_bot : E₁ botM = unitDisk T := BranchM1Closure.eastNorm_self (E_M botM)
    have hE1_not6 : ¬ DilatesBy (unitDisk T) (E₁ topM) 6 := by
      rw [← hE1_bot]
      intro h6
      apply hnot6
      have hcomm : (E_M botM).eastNorm (dilateEllipse (E_M botM) (by norm_num : (0 : T.carrier) < 6)) =
          dilateEllipse (E₁ botM) (by norm_num : (0 : T.carrier) < 6) := by
        apply ShapeEllipseU.ext <;>
          (simp only [ShapeEllipseU.eastNorm, dilateEllipse, affineMap, E₁]; ring)
      rw [dilatesBy_iff_subset_dilate (by norm_num : (0 : T.carrier) < 6)]
      rw [← BranchM1Closure.eastNorm_subset_iff (E_M botM), hcomm]
      exact (dilatesBy_iff_subset_dilate (by norm_num : (0 : T.carrier) < 6)).1 h6
    -- Since `¬ (6 B² ⊆ E₁ topM)`, there exists a unit vector `u₀` with `(E₁ topM).supportFn u₀ < 6`!
    have hex_u0 : ∃ θ₀ : T.carrier, (E₁ topM).supportTheta θ₀ < 6 := by
      by_contra hall; push Not at hall
      apply hE1_not6
      rw [dilatesBy_iff_subset_dilate (by norm_num : (0 : T.carrier) < 6)]
      rw [subset_iff_supportTheta_le T]
      intro θ
      have h6_sup : (dilateEllipse (unitDisk T) (by norm_num : (0 : T.carrier) < 6)).supportTheta θ = 6 := by
        rw [supportTheta, dilateEllipse_supportFn]
        simp [unitDisk, halfWidth, quadForm, cosU_sq_add_sinU_sq, sqrtU_one]
      rw [h6_sup]; exact hall θ
    obtain ⟨θ₀, hθ₀_lt6⟩ := hex_u0
    -- Rotate `E₁` by `-θ₀` so `(E₂ topM).supportFn (1, 0) < 6` and `E₂ botM = unitDisk T`!
    let E₂ : (Fin 4 → Fin M) → ShapeEllipseU T := fun x => (E₁ x).rotate (-θ₀)
    have hE2_bot : E₂ botM = unitDisk T := by
      dsimp only [E₂]; rw [hE1_bot]; exact rotate_unitDisk (-θ₀)
    have hE2_ord : ∀ x y, x ≤ y ↔ (E₂ x).toSet ⊆ (E₂ y).toSet := fun x y => by
      dsimp only [E₂, E₁]; rw [rotate_subset_iff, BranchM1Closure.eastNorm_subset_iff, ← hord]
    have hE2_top_lt6 : (E₂ topM).supportFn (1, 0) < 6 := by
      have h1 : (E₂ topM).supportTheta 0 = (E₁ topM).supportTheta θ₀ := by
        dsimp only [E₂]; rw [rotate_supportTheta]; simp
      have h2 : (E₂ topM).supportTheta 0 = (E₂ topM).supportFn (1, 0) := by
        simp [supportTheta, cosU_zero, sinU_zero]
      linarith only [h1, h2, hθ₀_lt6]
    have hE2_κ : ∀ x : Fin 4 → Fin M, 0 < originKappaU (E₂ x) := fun x =>
      originKappaU_mono ((hE2_ord botM x).1 (fun i => Fin.zero_le _))
        (by rw [hE2_bot, originKappaU_unitDisk]; exact zero_lt_one)
    -- Polar dualize + reverse coordinates on `[N]^4`!
    let rev : (Fin 4 → Fin N) → (Fin 4 → Fin N) := fun x i => ⟨N - 1 - (x i).1, by have := (x i).2; omega⟩
    let E_tilde : (Fin 4 → Fin N) → ShapeEllipseU T := fun x =>
      polarDualU (E₂ (fun i => ι i (rev x i))) (hE2_κ _)
    refine exists_real_grid_of_ultra T N γ₀ ⟨E_tilde, ?_, ?_, ?_⟩
    · intro x y
      dsimp only [E_tilde]
      rw [polarDualU_subset_iff, ← hE2_ord]
      constructor
      · intro hxy i
        exact (hι_mono i).monotone (Fin.le_def.2 (by dsimp [rev]; have := Fin.le_def.1 (hxy i); have := (x i).2; have := (y i).2; omega))
      · intro hxy i
        have h1 := Fin.le_def.1 ((hι_mono i).le_iff_le.1 (hxy i))
        dsimp only [rev] at h1
        exact Fin.le_def.2 (by have := (x i).2; have := (y i).2; omega)
    · intro x
      dsimp only [E_tilde]
      refine ⟨?_, ?_, ?_⟩
      · rw [polarDualU_mem_toSet_iff]
        simp [supportFn, halfWidth, quadForm, sqrtU_zero]
      · rw [polarDualU_mem_toSet_iff]
        have hle_top := (subset_iff_supportFn_le T (E₂ (fun i => ι i (rev x i))) (E₂ topM)).1
          ((hE2_ord (fun i => ι i (rev x i)) topM).1
            (fun i => Fin.le_def.2 (by dsimp [topM]; have := (ι i (rev x i)).2; omega))) (1, 0)
        have h16_eq : ofReal T (1 / 6 : ℝ) = (1 / 6 : T.carrier) := ofReal_sixth T
        have hscale : (E₂ (fun i => ι i (rev x i))).supportFn (ofReal T (1 / 6 : ℝ), 0) =
            (1 / 6 : T.carrier) * (E₂ (fun i => ι i (rev x i))).supportFn (1, 0) := by
          rw [h16_eq]
          have hpt : ((1 / 6 : T.carrier), (0 : T.carrier)) = ((1 / 6 : T.carrier) * 1, (1 / 6 : T.carrier) * 0) := by
            ext <;> ring
          simp only [supportFn]
          rw [hpt, BranchM1Closure.halfWidth_smul (E₂ (fun i => ι i (rev x i))) (by norm_num : (0 : T.carrier) ≤ 1 / 6) (1, 0)]
          ring
        rw [hscale]; linarith only [hle_top, hE2_top_lt6]
      · rw [← unitDisk_toSet, ← polarDualU_unitDisk T (by rw [originKappaU_unitDisk]; exact zero_lt_one)]
        rw [polarDualU_subset_iff, ← hE2_bot, ← hE2_ord]
        intro i; exact Fin.zero_le _
    · intro x hx
      let x' : Fin 4 → Fin N := fun i => ⟨(x i).1 + 1, hx i⟩
      have hrev_lt : ∀ i, rev x' i < rev x i := fun i =>
        Fin.lt_def.2 (by dsimp [rev, x']; have := (x i).2; have := hx i; omega)
      have hγ_inv_nn : (0 : T.carrier) ≤ ofReal T γ₀⁻¹ := by
        rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).2 (inv_nonneg.2 (by linarith only [hγ₀]))
      have hnot2 : ¬ HasPolarRatioGt (E₂ (fun i => ι i (rev x' i))) (E₂ (fun i => ι i (rev x i)))
          (ofReal T γ₀⁻¹) := by
        intro hpol
        apply hnotPol (rev x') (rev x) hrev_lt
        -- Pull back `HasPolarRatioGt` from `E₂` to `E_M` via inverse of `rotate (-θ₀)` and `eastNorm`!
        -- Equivalently, `E₂` is obtained from `E_M` by an invertible affine map, and its inverse is too!
        -- Even simpler: `HasPolarRatioGt` is preserved by `rotate θ₀` and inverse of `eastNorm`!
        have hpol1 : HasPolarRatioGt (E₁ (fun i => ι i (rev x' i))) (E₁ (fun i => ι i (rev x i)))
            (ofReal T γ₀⁻¹) := by
          have hrot : HasPolarRatioGt ((E₂ (fun i => ι i (rev x' i))).rotate θ₀)
              ((E₂ (fun i => ι i (rev x i))).rotate θ₀) (ofReal T γ₀⁻¹) := by
            dsimp only [ShapeEllipseU.rotate]
            exact hasPolarRatioGt_affineMap _ _ _ _ _ _ _ hγ_inv_nn hpol
          dsimp only [E₂] at hrot
          rwa [rotate_neg_cancel, rotate_neg_cancel] at hrot
        -- Invert `eastNorm` via explicit lower-triangular inverse!
        let e0 := E_M botM
        set s11 := sqrtU T e0.s11
        set sd := sqrtU T e0.det
        have hs11_pos : 0 < s11 := sqrtU_pos T e0.hs11
        have hsd_pos : 0 < sd := sqrtU_pos T e0.det_pos
        have hdet_inv : s11 * (sd / s11) - 0 * (e0.s12 / s11) ≠ 0 := by
          have : s11 * (sd / s11) - 0 * (e0.s12 / s11) = sd := by field_simp [hs11_pos.ne']; ring
          rw [this]; exact hsd_pos.ne'
        have hinv_e0 : ∀ e : ShapeEllipseU T,
            (e0.eastNorm e).affineMap s11 0 (e0.s12 / s11) (sd / s11) e0.cx e0.cy hdet_inv = e := fun e => by
          have hmul_sq : sqrtU T (e0.s11 * e0.det) = s11 * sd := sqrtU_mul T e0.hs11.le
          have hdiv_sq : sqrtU T (e0.s11 / e0.det) = s11 / sd :=
            eq_div_of_mul_eq hsd_pos.ne' (by rw [← sqrtU_mul T (div_nonneg e0.hs11.le e0.det_pos.le), div_mul_cancel₀ _ e0.det_pos.ne'])
          have hs11_eq : sqrtU T e0.s11 = s11 := rfl
          apply ShapeEllipseU.ext <;>
            (simp only [ShapeEllipseU.eastNorm, affineMap, hmul_sq, hdiv_sq, hs11_eq];
             field_simp [hs11_pos.ne', hsd_pos.ne']; ring)
        have hpol0 := hasPolarRatioGt_affineMap s11 0 (e0.s12 / s11) (sd / s11) e0.cx e0.cy
          hdet_inv hγ_inv_nn hpol1
        rwa [hinv_e0, hinv_e0] at hpol0
      -- Evaluate `¬ HasPolarRatioGt` at `p₀ = (0, 0)`!
      have htr0 : ∀ e : ShapeEllipseU T, translateU e (-0) (-0) = e := fun e => by
        apply ShapeEllipseU.ext <;> simp [translateU, affineMap]
      have hκ1 : 0 < originKappaU (translateU (E₂ (fun i => ι i (rev x' i))) (-0) (-0)) := by
        rw [htr0]; exact hE2_κ _
      have hκ2 : 0 < originKappaU (translateU (E₂ (fun i => ι i (rev x i))) (-0) (-0)) := by
        rw [htr0]; exact hE2_κ _
      have hle : (polarDualU (translateU (E₂ (fun i => ι i (rev x i))) (-0) (-0)) hκ2).area ≤
          ofReal T γ₀⁻¹ * (polarDualU (translateU (E₂ (fun i => ι i (rev x' i))) (-0) (-0)) hκ1).area := by
        by_contra hlt; push Not at hlt
        exact hnot2 ⟨(0, 0), hκ1, hκ2, hlt⟩
      have hA1 : (polarDualU (translateU (E₂ (fun i => ι i (rev x i))) (-0) (-0)) hκ2).area = (E_tilde x).area := by
        dsimp only [E_tilde]; congr 1
        apply ShapeEllipseU.ext <;> simp only [polarDualU, originKappaU, htr0]
      have hA2 : (polarDualU (translateU (E₂ (fun i => ι i (rev x' i))) (-0) (-0)) hκ1).area = (E_tilde x').area := by
        dsimp only [E_tilde]; congr 1
        apply ShapeEllipseU.ext <;> simp only [polarDualU, originKappaU, htr0]
      rw [hA1, hA2] at hle
      have hγ_pos : (0 : T.carrier) < ofReal T γ₀ := by
        rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by linarith only [hγ₀])
      have hmul := mul_le_mul_of_nonneg_left hle hγ_pos.le
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (by linarith only [hγ₀] : γ₀ ≠ 0), map_one, one_mul] at hmul
      exact hmul
  -- Now apply `thm_5_1_hier_area_general` on `ℝ` with `P e := (0, 0) ∈ e ∧ (1/6, 0) ∈ e ∧ e ⊆ B²`!
  let P : ShapeEllipse → Prop := fun e =>
    (0, 0) ∈ e.toSet ∧ ((1 / 6 : ℝ), 0) ∈ e.toSet ∧ e.toSet ⊆ unitDisk2D
  obtain ⟨r, E_hat, hH, hP_ev⟩ := thm_5_1_hier_area_general (P := P) hγ₀ hreal_diag
  by_cases hr1 : r = 1
  · subst hr1; exact hSingleAxis E_hat hH
  · have hr2 : 2 ≤ r := by have := hH.hr1; omega
    have hE_B : ∀ x, (E_hat x).toSet ⊆ unitDisk2DU ultraReal := fun x => by
      have h := (hP_ev x).mono fun n hn => hn.2.2
      let E' : ShapeEllipseU (.ultra (fun _ => .real) defaultUltra) := E_hat x
      change E'.toSet ⊆ unitDisk2DU (.ultra (fun _ => .real) defaultUltra)
      rw [← mkEllipseU_repEllipseU E', toSet_subset_unitDisk_mkEllipseU_iff]
      exact h
    have hE_0 : ∀ x, (0, 0) ∈ (E_hat x).toSet := fun x => by
      have h := (hP_ev x).mono fun n hn => hn.1
      let E' : ShapeEllipseU (.ultra (fun _ => .real) defaultUltra) := E_hat x
      change ((0 : (UltraTree.ultra (fun _ => .real) defaultUltra).carrier),
        (0 : (UltraTree.ultra (fun _ => .real) defaultUltra).carrier)) ∈ E'.toSet
      rw [← mkEllipseU_repEllipseU E', mkU_zero (U := defaultUltra), mem_toSet_mkEllipseU_iff]
      exact h
    have hE_16 : ∀ x, (ofReal ultraReal (1 / 6 : ℝ), 0) ∈ (E_hat x).toSet := fun x => by
      have h := (hP_ev x).mono fun n hn => hn.2.1
      let E' : ShapeEllipseU (.ultra (fun _ => .real) defaultUltra) := E_hat x
      change (ofReal (.ultra (fun _ => .real) defaultUltra) (1 / 6 : ℝ),
        (0 : (UltraTree.ultra (fun _ => .real) defaultUltra).carrier)) ∈ E'.toSet
      rw [← mkEllipseU_repEllipseU E', ofReal_ultra, mkU_zero (U := defaultUltra),
        mem_toSet_mkEllipseU_iff]
      exact h
    have hNear1 := lem_5_3_submult_ultra E_hat (fun x y hxy => (hH.ord x y).1 hxy) hE_B hE_0 hE_16
    exact thm_5_5_branchM1 E_hat hH hr2 hNear1

/-! ### Part 3: Branch 1B — Osculating Angle Alignment & Boost into `IsMinimalTwoSliceHyp` -/

/-- If `e₀ ⊆ e ⊆ B²_T` where `e₀` is north-pole osculating at scale `a₀` and `e.rotate α`
(`|α| ≤ piU T`) is north-pole osculating at scale `a` with `a₀ ≪ a`, then `|α| ≪ √a` and the
unrotated `e` satisfies all five dual-quartic / boost-denominator estimates! -/
lemma angle_align_of_nested_osculating {T : UltraTree}
    (e₀ e : ShapeEllipseU T) (α : T.carrier) (hα_pi : |α| ≤ piU T)
    (h0_sub : e₀.toSet ⊆ e.toSet) (he_sub : e.toSet ⊆ unitDisk2DU T)
    -- `e₀` north-pole osculating at `a₀ := √e₀.s22`
    (_ha0_inf : IsInfinitesimal (sqrtU T e₀.s22))
    (h0_s12 : IsLittleO e₀.s12 (sqrtU T e₀.s22 * sqrtU T (sqrtU T e₀.s22)))
    (h0_cx : IsLittleO e₀.cx (sqrtU T (sqrtU T e₀.s22)))
    (h0_Δ_nn : 0 ≤ 1 - (e₀.cy + sqrtU T e₀.s22))
    (h0_Δ : IsLittleO (1 - (e₀.cy + sqrtU T e₀.s22)) (sqrtU T e₀.s22))
    -- `er := e.rotate α` north-pole osculating at `a := √er.s22`
    (ha_inf : IsInfinitesimal (sqrtU T (e.rotate α).s22))
    (hr_s11 : IsInfinitesimal ((e.rotate α).s11 / sqrtU T (e.rotate α).s22 - 1))
    (hr_s12 : IsLittleO (e.rotate α).s12 (sqrtU T (e.rotate α).s22 * sqrtU T (sqrtU T (e.rotate α).s22)))
    (hr_cx : IsLittleO (e.rotate α).cx (sqrtU T (sqrtU T (e.rotate α).s22)))
    (hr_Δ_nn : 0 ≤ 1 - ((e.rotate α).cy + sqrtU T (e.rotate α).s22))
    (hr_Δ : IsLittleO (1 - ((e.rotate α).cy + sqrtU T (e.rotate α).s22)) (sqrtU T (e.rotate α).s22))
    -- Scale separation `a₀ ≪ a`
    (ha0_o_a : IsLittleO (sqrtU T e₀.s22) (sqrtU T (e.rotate α).s22)) :
    let a₀ := sqrtU T e₀.s22
    let a := sqrtU T (e.rotate α).s22
    0 ≤ e.dualCoeff0 ∧
    IsLittleO e.dualCoeff0 (a₀ * a) ∧
    IsLittleO e.dualCoeff2 a ∧
    IsLittleO e.dualCoeff3 (sqrtU T a) ∧
    IsInfinitesimal (e.dualCoeff4 - 4) ∧
    IsInfinitesimal ((1 - e.cy ^ 2 + e.s22) / (2 * a) - 1) := by
  dsimp only
  set a₀ := sqrtU T e₀.s22
  set er := e.rotate α
  set a := sqrtU T er.s22
  have ha0_pos : 0 < a₀ := sqrtU_pos T e₀.s22_pos
  have ha_pos : 0 < a := sqrtU_pos T er.s22_pos
  have hsqa_pos : 0 < sqrtU T a := sqrtU_pos T ha_pos
  have hsqa_sq : sqrtU T a ^ 2 = a := sqrtU_sq T ha_pos.le
  have hsqa0_pos : 0 < sqrtU T a₀ := sqrtU_pos T ha0_pos
  have hsqa0_sq : sqrtU T a₀ ^ 2 = a₀ := sqrtU_sq T ha0_pos.le
  -- North supporting point `p₀ := (e₀.cx + e₀.s12 / a₀, e₀.cy + a₀) ∈ e₀ ⊆ e`
  let p₀ : T.carrier × T.carrier := (e₀.cx + e₀.s12 / a₀, e₀.cy + a₀)
  have hp0_mem0 : p₀ ∈ e₀.toSet := by
    rw [BranchM1Closure.mem_toSet_iff_le_det]
    simp only [p₀, det]
    have ha0_sq : a₀ ^ 2 = e₀.s22 := sqrtU_sq T e₀.s22_pos.le
    have ha0_4 : a₀ ^ 4 = e₀.s22 ^ 2 := by linear_combination (a₀ ^ 2 + e₀.s22) * ha0_sq
    have h1 : e₀.s22 * (e₀.s12 / a₀) ^ 2 - 2 * e₀.s12 * (e₀.s12 / a₀) * a₀ + e₀.s11 * a₀ ^ 2 =
        e₀.s11 * e₀.s22 - e₀.s12 ^ 2 := by
      field_simp [ha0_pos.ne']; rw [ha0_sq, ha0_4]; ring
    simp only [add_sub_cancel_left]; linarith only [h1]
  have hp0_mem : p₀ ∈ e.toSet := h0_sub hp0_mem0
  -- Image `p' := rot α p₀ ∈ er.toSet`!
  let p' : T.carrier × T.carrier :=
    (cosU T α * p₀.1 - sinU T α * p₀.2, sinU T α * p₀.1 + cosU T α * p₀.2)
  have hp'_mem : p' ∈ er.toSet := by
    have hdetR : cosU T α * cosU T α - -sinU T α * sinU T α ≠ 0 := by
      have hc := cosU_sq_add_sinU_sq T α
      rw [show cosU T α * cosU T α - -sinU T α * sinU T α = 1 by linear_combination hc]
      exact one_ne_zero
    have h := (BranchM1Closure.affineMap_mem_toSet_iff e (cosU T α) (-sinU T α)
      (sinU T α) (cosU T α) 0 0 hdetR p₀).2 hp0_mem
    have hpt : (cosU T α * p₀.1 + -sinU T α * p₀.2 + 0,
        sinU T α * p₀.1 + cosU T α * p₀.2 + 0) = p' := by dsimp [p']; ext <;> ring
    rwa [hpt] at h
  -- First, `p₀.1 = o(√a₀) = o(√a)` and `1 - p₀.2 = o(a₀) = o(a)`!
  have hp01_o_sqa0 : IsInfinitesimal (p₀.1 / sqrtU T a₀) := by
    have hid : p₀.1 / sqrtU T a₀ = e₀.cx / sqrtU T a₀ + e₀.s12 / (a₀ * sqrtU T a₀) := by
      dsimp [p₀]; field_simp [ha0_pos.ne', hsqa0_pos.ne']
    rw [hid]; exact h0_cx.2.add h0_s12.2
  have hsqa0_o_sqa : IsInfinitesimal (sqrtU T a₀ / sqrtU T a) := by
    apply inf_of_sq
    rw [div_pow, hsqa0_sq, hsqa_sq]; exact ha0_o_a.2
  have hp01_o_sqa : IsInfinitesimal (p₀.1 / sqrtU T a) := by
    have hid : p₀.1 / sqrtU T a = (p₀.1 / sqrtU T a₀) * (sqrtU T a₀ / sqrtU T a) := by
      field_simp [hsqa0_pos.ne', hsqa_pos.ne']
    rw [hid]; exact hp01_o_sqa0.mul_finite hsqa0_o_sqa.isFinite
  -- Step A: `|α| ≤ 6 √a` from vertical strip `p'.2 ∈ [er.cy - a, 1]`!
  have h1mp02_nn : 0 ≤ 1 - p₀.2 := h0_Δ_nn
  have h1mp02_o_a0 : IsInfinitesimal ((1 - p₀.2) / a₀) := h0_Δ.2
  have h1mp02_o_a : IsInfinitesimal ((1 - p₀.2) / a) := by
    have hid : (1 - p₀.2) / a = ((1 - p₀.2) / a₀) * (a₀ / a) := by field_simp [ha0_pos.ne', ha_pos.ne']
    rw [hid]; exact h1mp02_o_a0.mul_finite ha0_o_a.2.isFinite
  have hΔr_o_a : IsInfinitesimal ((1 - (er.cy + a)) / a) := hr_Δ.2
  have hα_bd : |α| ≤ 6 * sqrtU T a := by
    have hp'_lo : er.cy - a ≤ p'.2 := by
      have h := dot_le_supportFn T er hp'_mem (0, -1)
      have hs : er.supportFn (0, -1) = -er.cy + a := by simp [supportFn, halfWidth, quadForm, a]
      rw [hs] at h; simp only [mul_zero, mul_neg, mul_one, zero_add] at h; linarith only [h]
    have hΔr_le : 1 - (er.cy + a) ≤ a := by
      have h := hΔr_o_a 1 one_pos
      rw [map_one, abs_of_nonneg (div_nonneg hr_Δ_nn ha_pos.le), div_le_one ha_pos] at h
      exact h
    have h1mp02_le : 1 - p₀.2 ≤ a := by
      have h := h1mp02_o_a 1 one_pos
      rw [map_one, abs_of_nonneg (div_nonneg h1mp02_nn ha_pos.le), div_le_one ha_pos] at h
      exact h
    have hp01_le : |p₀.1| ≤ (1 / 10 : T.carrier) * sqrtU T a := by
      have h := hp01_o_sqa (1 / 10) (by norm_num)
      rw [ofReal_tenth T, abs_div, abs_of_pos hsqa_pos, div_le_iff₀ hsqa_pos] at h
      exact h
    have hsin_le : |sinU T α| ≤ |α| := abs_sinU_le T α
    have hcs := cosU_sq_add_sinU_sq T α
    have hcos_le1 : |cosU T α| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith only [hcs, sq_nonneg (sinU T α),
        sq_nonneg (cosU T α - 1), sq_nonneg (cosU T α + 1)]
    have hterm1 : sinU T α * p₀.1 ≤ (1 / 20 : T.carrier) * α ^ 2 + (1 / 20 : T.carrier) * a := by
      have h1 : sinU T α * p₀.1 ≤ |α| * ((1 / 10 : T.carrier) * sqrtU T a) := by
        have hle := le_abs_self (sinU T α * p₀.1)
        rw [abs_mul] at hle
        exact hle.trans (mul_le_mul hsin_le hp01_le (abs_nonneg _) (abs_nonneg _))
      have h2 : |α| * sqrtU T a ≤ (α ^ 2 + a) / 2 := by
        nlinarith only [sq_nonneg (|α| - sqrtU T a), sq_abs α, hsqa_sq]
      linarith only [h1, h2]
    have hterm2 : cosU T α * p₀.2 ≤ cosU T α + (1 - p₀.2) := by
      have hid : cosU T α * p₀.2 - cosU T α = -(1 - p₀.2) * cosU T α := by ring
      have h1 : -(1 - p₀.2) * cosU T α ≤ 1 - p₀.2 := by
        nlinarith only [(abs_le.1 hcos_le1).1, h1mp02_nn]
      linarith only [hid, h1]
    have hcos_ge := one_sub_cosU_ge_sq_div_five T α hα_pi
    have hsq_le : α ^ 2 ≤ 36 * a := by
      have hp'_eq : p'.2 = sinU T α * p₀.1 + cosU T α * p₀.2 := rfl
      linarith only [hp'_lo, hΔr_le, h1mp02_le, hterm1, hterm2, hcos_ge, hp'_eq, ha_pos]
    have h36 : (6 * sqrtU T a) ^ 2 = 36 * a := by rw [mul_pow, hsqa_sq]; ring
    nlinarith only [hsq_le, h36, sq_abs α, abs_nonneg α, hsqa_pos]
  -- Step B: `τ := α / √a` is infinitesimal (quadratic form of `er` at `p'` gives `τ⁴ / 4 ≤ o(1)`)!
  set τ := α / sqrtU T a
  have hτ_le6 : |τ| ≤ 6 := by
    dsimp [τ]; rw [abs_div, abs_of_pos hsqa_pos, div_le_iff₀ hsqa_pos]; exact hα_bd
  have hτ_fin : IsFinite τ := ⟨6, by rw [map_ofNat]; exact hτ_le6⟩
  have hα_inf : IsInfinitesimal α := by
    have hsqa_inf : IsInfinitesimal (sqrtU T a) := inf_of_sq (sqrtU T a) (by rwa [hsqa_sq])
    have heq : α = τ * sqrtU T a := by dsimp [τ]; field_simp [hsqa_pos.ne']
    rw [heq]; exact isInfinitesimal_mul_left_finite hτ_fin hsqa_inf
  have hα_le1 : |α| ≤ 1 := by
    have h := hα_inf 1 one_pos; rwa [map_one] at h
  obtain ⟨htay_cos, htay_sin⟩ := small_angle_taylor T α hα_le1
  have hsin_div_inf : IsInfinitesimal (sinU T α / sqrtU T a - τ) := by
    have hsq : IsInfinitesimal (a * (1 / 4 : T.carrier) * |τ| ^ 3) := by
      have hfin : IsFinite ((1 / 4 : T.carrier) * |τ| ^ 3) := ⟨54, by
        rw [map_ofNat, abs_of_nonneg (by positivity)]
        have h3 : |τ| ^ 3 ≤ 6 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hτ_le6 3
        linarith only [h3]⟩
      have heq : a * (1 / 4 : T.carrier) * |τ| ^ 3 = a * ((1 / 4 : T.carrier) * |τ| ^ 3) := by ring
      rw [heq]; exact ha_inf.mul_finite hfin
    refine hsq.of_abs_le ?_
    have hid : |sinU T α / sqrtU T a - τ| = |sinU T α - α| / sqrtU T a := by
      dsimp [τ]; rw [← sub_div, abs_div, abs_of_pos hsqa_pos]
    rw [hid]
    conv_rhs => rw [abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ hsqa_pos]
    have hα3 : |α| ^ 3 = |τ| ^ 3 * (a * sqrtU T a) := by
      have h1 : |α| = |τ| * sqrtU T a := by
        dsimp [τ]; rw [abs_div, abs_of_pos hsqa_pos, div_mul_cancel₀ _ hsqa_pos.ne']
      rw [h1, mul_pow]
      have h2 : sqrtU T a ^ 3 = a * sqrtU T a := by rw [pow_succ, hsqa_sq]
      rw [h2]
    linarith only [htay_sin, hα3]
  have hcos_div_inf : IsInfinitesimal ((1 - cosU T α) / a - τ ^ 2 / 2) := by
    have hsq : IsInfinitesimal (a * (τ ^ 4 / 12)) := by
      have hfin : IsFinite (τ ^ 4 / 12) := ⟨108, by
        rw [map_ofNat, abs_of_nonneg (by positivity)]
        have h4 : |τ| ^ 4 ≤ 6 ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hτ_le6 4
        have h4' : τ ^ 4 = |τ| ^ 4 := by
          calc τ ^ 4 = (τ ^ 2) ^ 2 := by ring
            _ = (|τ| ^ 2) ^ 2 := by rw [sq_abs]
            _ = |τ| ^ 4 := by ring
        linarith only [h4, h4']⟩
      exact ha_inf.mul_finite hfin
    refine hsq.of_abs_le ?_
    have hid : |(1 - cosU T α) / a - τ ^ 2 / 2| = |1 - cosU T α - α ^ 2 / 2| / a := by
      have hτ2 : τ ^ 2 / 2 = (α ^ 2 / 2) / a := by
        dsimp [τ]; rw [div_pow, hsqa_sq]; ring
      rw [hτ2, ← sub_div, abs_div, abs_of_pos ha_pos]
    rw [hid]
    conv_rhs => rw [abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ ha_pos]
    have hα4 : α ^ 4 = τ ^ 4 * a ^ 2 := by
      have h1 : α = τ * sqrtU T a := by dsimp [τ]; field_simp [hsqa_pos.ne']
      rw [h1, mul_pow]
      have h2 : sqrtU T a ^ 4 = a ^ 2 := by
        calc sqrtU T a ^ 4 = (sqrtU T a ^ 2) ^ 2 := by ring
          _ = a ^ 2 := by rw [hsqa_sq]
      rw [h2]
    linarith only [htay_cos, hα4]
  have hτ_inf : IsInfinitesimal τ := by
    -- Expand `er.s22 * (p'.1 - er.cx)² - 2 * er.s12 * (p'.1 - er.cx) * (p'.2 - er.cy) + er.s11 * (p'.2 - er.cy)² ≤ er.det`
    -- divided by `a³`!
    rw [BranchM1Closure.mem_toSet_iff_le_det] at hp'_mem
    have ha_sq : a ^ 2 = er.s22 := sqrtU_sq T er.s22_pos.le
    set X := (p'.1 - er.cx) / sqrtU T a
    set Y := (p'.2 - er.cy) / a
    have hX_inf : IsInfinitesimal (X + τ) := by
      have hcos_fin : IsFinite (cosU T α) := ⟨1, by
        rw [map_one]; have hcs := cosU_sq_add_sinU_sq T α
        rw [abs_le]; constructor <;> nlinarith only [hcs, sq_nonneg (sinU T α), sq_nonneg (cosU T α - 1), sq_nonneg (cosU T α + 1)]⟩
      have hp02_1 : IsInfinitesimal (1 - p₀.2) := by
        have h : 1 - p₀.2 = ((1 - p₀.2) / a) * a := by field_simp [ha_pos.ne']
        rw [h]; exact isInfinitesimal_mul_left_finite h1mp02_o_a.isFinite ha_inf
      have hid : X + τ = cosU T α * (p₀.1 / sqrtU T a) - (sinU T α / sqrtU T a - τ) * p₀.2 +
          τ * (1 - p₀.2) - er.cx / sqrtU T a := by
        dsimp only [X, p']; ring
      rw [hid]
      have hp02_fin : IsFinite p₀.2 := by
        have h := (isFinite_one T).sub hp02_1.isFinite
        simpa using h
      exact (((isInfinitesimal_mul_left_finite hcos_fin hp01_o_sqa).sub
        (hsin_div_inf.mul_finite hp02_fin)).add
        (isInfinitesimal_mul_left_finite hτ_fin hp02_1)).sub hr_cx.2
    have hY_inf : IsInfinitesimal (Y - (1 - τ ^ 2 / 2)) := by
      have hid : Y - (1 - τ ^ 2 / 2) = (sinU T α / sqrtU T a) * (p₀.1 / sqrtU T a) -
          ((1 - cosU T α) / a - τ ^ 2 / 2) - cosU T α * ((1 - p₀.2) / a) +
          (1 - (er.cy + a)) / a := by
        dsimp only [Y, p']; field_simp [ha_pos.ne', hsqa_pos.ne']; rw [hsqa_sq]; ring
      rw [hid]
      have hsin_fin : IsFinite (sinU T α / sqrtU T a) := by
        have h := hsin_div_inf.isFinite.add hτ_fin
        simpa using h
      have hcos_fin : IsFinite (cosU T α) := ⟨1, by
        rw [map_one]; have hcs := cosU_sq_add_sinU_sq T α
        rw [abs_le]; constructor <;> nlinarith only [hcs, sq_nonneg (sinU T α), sq_nonneg (cosU T α - 1), sq_nonneg (cosU T α + 1)]⟩
      exact (((isInfinitesimal_mul_left_finite hsin_fin hp01_o_sqa).sub hcos_div_inf).sub
        (isInfinitesimal_mul_left_finite hcos_fin h1mp02_o_a)).add hΔr_o_a
    have hquad_div : X ^ 2 - 2 * (er.s12 / (a * sqrtU T a)) * X * Y + (er.s11 / a) * Y ^ 2 ≤
        (er.s11 / a) - (er.s12 / (a * sqrtU T a)) ^ 2 := by
      have h1 : (er.s22 * (p'.1 - er.cx) ^ 2 - 2 * er.s12 * (p'.1 - er.cx) * (p'.2 - er.cy) +
          er.s11 * (p'.2 - er.cy) ^ 2) / a ^ 3 =
          X ^ 2 - 2 * (er.s12 / (a * sqrtU T a)) * X * Y + (er.s11 / a) * Y ^ 2 := by
        dsimp only [X, Y]; rw [← ha_sq]; field_simp [ha_pos.ne', hsqa_pos.ne']; rw [hsqa_sq]; ring
      have h2 : er.det / a ^ 3 = (er.s11 / a) - (er.s12 / (a * sqrtU T a)) ^ 2 := by
        unfold ShapeEllipseU.det; rw [← ha_sq]; field_simp [ha_pos.ne', hsqa_pos.ne']; rw [hsqa_sq]; ring
      rw [← h1, ← h2]
      exact div_le_div_of_nonneg_right hp'_mem (pow_nonneg ha_pos.le 3)
    -- Rewrite LHS - RHS as `τ⁴ / 4 + err ≤ 0` where `err` is infinitesimal!
    have hτ2_half_fin : IsFinite (τ ^ 2 / 2) := by
      rw [div_eq_mul_inv]; exact (isFinite_sq hτ_fin).mul (isFinite_inv_two T)
    have h1mτ2_fin : IsFinite (1 - τ ^ 2 / 2) := (isFinite_one T).sub hτ2_half_fin
    have hX_fin : IsFinite X := by
      have h := hX_inf.isFinite.sub hτ_fin; simpa using h
    have hY_fin : IsFinite Y := by
      have h := hY_inf.isFinite.add h1mτ2_fin; simpa using h
    have hX2_inf : IsInfinitesimal (X ^ 2 - τ ^ 2) := by
      have hid : X ^ 2 - τ ^ 2 = (X + τ) * (X - τ) := by ring
      rw [hid]; exact hX_inf.mul_finite (hX_fin.sub hτ_fin)
    have hY2_inf : IsInfinitesimal (Y ^ 2 - (1 - τ ^ 2 / 2) ^ 2) := by
      have hid : Y ^ 2 - (1 - τ ^ 2 / 2) ^ 2 = (Y - (1 - τ ^ 2 / 2)) * (Y + (1 - τ ^ 2 / 2)) := by ring
      rw [hid]; exact hY_inf.mul_finite (hY_fin.add h1mτ2_fin)
    set err := (X ^ 2 - τ ^ 2) - 2 * (er.s12 / (a * sqrtU T a)) * X * Y +
      (er.s11 / a - 1) * (Y ^ 2 - 1) + (Y ^ 2 - (1 - τ ^ 2 / 2) ^ 2) +
      (er.s12 / (a * sqrtU T a)) ^ 2
    have herr_inf : IsInfinitesimal err := by
      dsimp only [err]
      have h2XY : IsFinite (2 * (X * Y)) := (isFinite_ofNat_val T 2).mul (hX_fin.mul hY_fin)
      have hterm2 : IsInfinitesimal (2 * (er.s12 / (a * sqrtU T a)) * X * Y) := by
        have : 2 * (er.s12 / (a * sqrtU T a)) * X * Y = (er.s12 / (a * sqrtU T a)) * (2 * (X * Y)) := by ring
        rw [this]; exact hr_s12.2.mul_finite h2XY
      have hterm3 : IsInfinitesimal ((er.s11 / a - 1) * (Y ^ 2 - 1)) :=
        hr_s11.mul_finite ((isFinite_sq hY_fin).sub (isFinite_one T))
      have hterm5 : IsInfinitesimal ((er.s12 / (a * sqrtU T a)) ^ 2) := isInfinitesimal_sq hr_s12.2
      exact (((hX2_inf.sub hterm2).add hterm3).add hY2_inf).add hterm5
    have hτ4_le : τ ^ 4 / 4 ≤ -err := by
      have hid : τ ^ 4 / 4 + err = (X ^ 2 - 2 * (er.s12 / (a * sqrtU T a)) * X * Y + (er.s11 / a) * Y ^ 2) -
          ((er.s11 / a) - (er.s12 / (a * sqrtU T a)) ^ 2) := by dsimp [err]; ring
      linarith only [hquad_div, hid]
    have hτ4_inf : IsInfinitesimal ((τ ^ 2) ^ 2) := by
      have h4err : IsInfinitesimal (-4 * err) :=
        isInfinitesimal_mul_left_finite (isFinite_neg_ofNat_val T 4) herr_inf
      refine h4err.of_abs_le ?_
      have h1 : (τ ^ 2) ^ 2 ≤ -4 * err := by linarith only [hτ4_le]
      have hnn : 0 ≤ (τ ^ 2) ^ 2 := sq_nonneg _
      rw [abs_of_nonneg hnn, abs_of_nonneg (le_trans hnn h1)]
      exact h1
    exact inf_of_sq τ (inf_of_sq (τ ^ 2) hτ4_inf)
  -- Step C: Unrotate `e = er.rotate (-α)` and compute all 6 target estimates!
  have he_unrot : e = er.rotate (-α) := (rotate_cancel_neg e α).symm
  have hsin_o_sqa : IsInfinitesimal (sinU T α / sqrtU T a) := by
    have h := hsin_div_inf.add hτ_inf; simpa using h
  have h1mcos_o_a : IsInfinitesimal ((1 - cosU T α) / a) := by
    have hτ2 : IsInfinitesimal (τ ^ 2 / 2) := by
      rw [div_eq_mul_inv]; exact (isInfinitesimal_sq hτ_inf).mul_finite (isFinite_inv_two T)
    have h := hcos_div_inf.add hτ2; simpa using h
  have hcos_1_inf : IsInfinitesimal (cosU T α - 1) := by
    have hid : cosU T α - 1 = -((1 - cosU T α) / a) * a := by field_simp [ha_pos.ne']; ring
    rw [hid]; exact h1mcos_o_a.neg.mul_finite ha_inf.isFinite
  have hcos_fin : IsFinite (cosU T α) := by
    have h := hcos_1_inf.isFinite.add (isFinite_one T); simpa using h
  have hsin_inf : IsInfinitesimal (sinU T α) := by
    have hsqa_inf : IsInfinitesimal (sqrtU T a) := inf_of_sq (sqrtU T a) (by rwa [hsqa_sq])
    have hid : sinU T α = (sinU T α / sqrtU T a) * sqrtU T a := by field_simp [hsqa_pos.ne']
    rw [hid]; exact hsin_o_sqa.mul_finite hsqa_inf.isFinite
  have h1mery_div : IsInfinitesimal ((1 - er.cy) / a - 1) := by
    have hid : (1 - er.cy) / a - 1 = (1 - (er.cy + a)) / a := by field_simp [ha_pos.ne']; ring
    rw [hid]; exact hΔr_o_a
  have hery_fin : IsFinite er.cy := by
    have h1 : IsInfinitesimal (1 - er.cy) := by
      have hid : 1 - er.cy = ((1 - er.cy) / a) * a := by field_simp [ha_pos.ne']
      rw [hid]
      have hfin : IsFinite ((1 - er.cy) / a) := by
        have h := h1mery_div.isFinite.add (isFinite_one T); simpa using h
      exact isInfinitesimal_mul_left_finite hfin ha_inf
    have h := (isFinite_one T).sub h1.isFinite; simpa using h
  have ha_sq : a ^ 2 = er.s22 := sqrtU_sq T er.s22_pos.le
  -- Unrotated formulas from `he_unrot`:
  have he_cx : e.cx = cosU T α * er.cx + sinU T α * er.cy := by
    (conv_lhs => rw [he_unrot]); simp only [rotate, affineMap, cosU_neg, sinU_neg]; ring
  have he_cy : e.cy = -sinU T α * er.cx + cosU T α * er.cy := by
    (conv_lhs => rw [he_unrot]); simp only [rotate, affineMap, cosU_neg, sinU_neg]; ring
  have he_s11 : e.s11 = cosU T α ^ 2 * er.s11 + 2 * cosU T α * sinU T α * er.s12 + sinU T α ^ 2 * er.s22 := by
    (conv_lhs => rw [he_unrot]); simp only [rotate, affineMap, cosU_neg, sinU_neg]; ring
  have he_s12 : e.s12 = -sinU T α * cosU T α * er.s11 + (cosU T α ^ 2 - sinU T α ^ 2) * er.s12 +
      sinU T α * cosU T α * er.s22 := by
    (conv_lhs => rw [he_unrot]); simp only [rotate, affineMap, cosU_neg, sinU_neg]; ring
  have he_s22 : e.s22 = sinU T α ^ 2 * er.s11 - 2 * sinU T α * cosU T α * er.s12 + cosU T α ^ 2 * er.s22 := by
    (conv_lhs => rw [he_unrot]); simp only [rotate, affineMap, cosU_neg, sinU_neg]; ring
  -- 5 unrotated scale estimates:
  have he_cx_o : IsInfinitesimal (e.cx / sqrtU T a) := by
    rw [he_cx]
    have hid : (cosU T α * er.cx + sinU T α * er.cy) / sqrtU T a =
        cosU T α * (er.cx / sqrtU T a) + (sinU T α / sqrtU T a) * er.cy := by ring
    rw [hid]
    exact (isInfinitesimal_mul_left_finite hcos_fin hr_cx.2).add (hsin_o_sqa.mul_finite hery_fin)
  have he_1mcy_div : IsInfinitesimal ((1 - e.cy) / a - 1) := by
    rw [he_cy]
    have hid : (1 - (-sinU T α * er.cx + cosU T α * er.cy)) / a - 1 =
        (sinU T α / sqrtU T a) * (er.cx / sqrtU T a) + (1 - cosU T α) / a +
        (cosU T α - 1) * ((1 - er.cy) / a) + ((1 - er.cy) / a - 1) := by
      field_simp [ha_pos.ne', hsqa_pos.ne']; rw [hsqa_sq]; ring
    rw [hid]
    have hfin1 : IsFinite ((1 - er.cy) / a) := by
      have h := h1mery_div.isFinite.add (isFinite_one T); simpa using h
    exact (((hsin_o_sqa.mul_finite hr_cx.2.isFinite).add h1mcos_o_a).add
      (hcos_1_inf.mul_finite hfin1)).add h1mery_div
  have he_1mcy_inf : IsInfinitesimal (1 - e.cy) := by
    have hid : 1 - e.cy = ((1 - e.cy) / a) * a := by field_simp [ha_pos.ne']
    rw [hid]
    have hfin : IsFinite ((1 - e.cy) / a) := by
      have h := he_1mcy_div.isFinite.add (isFinite_one T); simpa using h
    exact isInfinitesimal_mul_left_finite hfin ha_inf
  have he_s11_div : IsInfinitesimal (e.s11 / a - 1) := by
    rw [he_s11]
    have hid : (cosU T α ^ 2 * er.s11 + 2 * cosU T α * sinU T α * er.s12 + sinU T α ^ 2 * er.s22) / a - 1 =
        (cosU T α ^ 2 - 1) * (er.s11 / a) + (er.s11 / a - 1) +
        2 * cosU T α * sinU T α * (er.s12 / (a * sqrtU T a)) * sqrtU T a +
        sinU T α ^ 2 * a := by
      rw [← ha_sq]; field_simp [ha_pos.ne', hsqa_pos.ne']; ring
    rw [hid]
    have hcos2_1 : IsInfinitesimal (cosU T α ^ 2 - 1) := by
      have : cosU T α ^ 2 - 1 = (cosU T α - 1) * (cosU T α + 1) := by ring
      rw [this]; exact hcos_1_inf.mul_finite (hcos_fin.add (isFinite_one T))
    have hs11_fin : IsFinite (er.s11 / a) := by
      have h := hr_s11.isFinite.add (isFinite_one T); simpa using h
    have hsqa_fin : IsFinite (sqrtU T a) := (inf_of_sq (sqrtU T a) (by rwa [hsqa_sq])).isFinite
    have h2cs : IsFinite (2 * cosU T α * sinU T α * sqrtU T a) :=
      (((isFinite_ofNat_val T 2).mul hcos_fin).mul hsin_inf.isFinite).mul hsqa_fin
    have ht3 : IsInfinitesimal (2 * cosU T α * sinU T α * (er.s12 / (a * sqrtU T a)) * sqrtU T a) := by
      have : 2 * cosU T α * sinU T α * (er.s12 / (a * sqrtU T a)) * sqrtU T a =
          (er.s12 / (a * sqrtU T a)) * (2 * cosU T α * sinU T α * sqrtU T a) := by ring
      rw [this]; exact hr_s12.2.mul_finite h2cs
    have ht4 : IsInfinitesimal (sinU T α ^ 2 * a) :=
      (isInfinitesimal_sq hsin_inf).mul_finite ha_inf.isFinite
    exact (((hcos2_1.mul_finite hs11_fin).add hr_s11).add ht3).add ht4
  have he_s12_o : IsInfinitesimal (e.s12 / (a * sqrtU T a)) := by
    rw [he_s12]
    have hid : (-sinU T α * cosU T α * er.s11 + (cosU T α ^ 2 - sinU T α ^ 2) * er.s12 +
        sinU T α * cosU T α * er.s22) / (a * sqrtU T a) =
        -(sinU T α / sqrtU T a) * cosU T α * (er.s11 / a - a) +
        (cosU T α ^ 2 - sinU T α ^ 2) * (er.s12 / (a * sqrtU T a)) := by
      rw [← ha_sq]; field_simp [ha_pos.ne', hsqa_pos.ne']; ring
    rw [hid]
    have hs11_fin : IsFinite (er.s11 / a - a) := by
      have h1 : IsFinite (er.s11 / a) := by
        have h := hr_s11.isFinite.add (isFinite_one T); simpa using h
      exact h1.sub ha_inf.isFinite
    have hcs_fin : IsFinite (cosU T α ^ 2 - sinU T α ^ 2) :=
      (isFinite_sq hcos_fin).sub (isFinite_sq hsin_inf.isFinite)
    have ht1 : IsInfinitesimal (-(sinU T α / sqrtU T a) * cosU T α * (er.s11 / a - a)) := by
      have : -(sinU T α / sqrtU T a) * cosU T α * (er.s11 / a - a) =
          (sinU T α / sqrtU T a) * (-(cosU T α * (er.s11 / a - a))) := by ring
      rw [this]; exact hsin_o_sqa.mul_finite (hcos_fin.mul hs11_fin).neg
    exact ht1.add (isInfinitesimal_mul_left_finite hcs_fin hr_s12.2)
  have he_s22_div : IsInfinitesimal (e.s22 / a ^ 2 - 1) := by
    rw [he_s22]
    have hid : (sinU T α ^ 2 * er.s11 - 2 * sinU T α * cosU T α * er.s12 + cosU T α ^ 2 * er.s22) / a ^ 2 - 1 =
        (sinU T α / sqrtU T a) ^ 2 * (er.s11 / a) -
        2 * (sinU T α / sqrtU T a) * cosU T α * (er.s12 / (a * sqrtU T a)) +
        (cosU T α ^ 2 - 1) := by
      rw [← ha_sq]; field_simp [ha_pos.ne', hsqa_pos.ne']; rw [hsqa_sq]; ring
    rw [hid]
    have hs11_fin : IsFinite (er.s11 / a) := by
      have h := hr_s11.isFinite.add (isFinite_one T); simpa using h
    have hcos2_1 : IsInfinitesimal (cosU T α ^ 2 - 1) := by
      have : cosU T α ^ 2 - 1 = (cosU T α - 1) * (cosU T α + 1) := by ring
      rw [this]; exact hcos_1_inf.mul_finite (hcos_fin.add (isFinite_one T))
    have ht1 : IsInfinitesimal ((sinU T α / sqrtU T a) ^ 2 * (er.s11 / a)) :=
      (isInfinitesimal_sq hsin_o_sqa).mul_finite hs11_fin
    have ht2 : IsInfinitesimal (2 * (sinU T α / sqrtU T a) * cosU T α * (er.s12 / (a * sqrtU T a))) := by
      have : 2 * (sinU T α / sqrtU T a) * cosU T α * (er.s12 / (a * sqrtU T a)) =
          (sinU T α / sqrtU T a) * (2 * cosU T α * (er.s12 / (a * sqrtU T a))) := by ring
      rw [this]
      exact hsin_o_sqa.mul_finite (((isFinite_ofNat_val T 2).mul hcos_fin).mul hr_s12.2.isFinite)
    exact (ht1.sub ht2).add hcos2_1
  -- Assemble the 6 conclusions!
  have hA0_nn : 0 ≤ e.dualCoeff0 := by
    have h := (dualQuartic_part1_ultra T e he_sub 0).2.1
    rw [dualQuartic_eq_poly_ultra] at h
    simpa using h
  have hA0_o : IsLittleO e.dualCoeff0 (a₀ * a) := by
    refine ⟨(mul_pos ha0_pos ha_pos).ne', ?_⟩
    set w_e := sqrtU T e.s22
    have hwe_pos : 0 < w_e := sqrtU_pos T e.s22_pos
    have hwe_sq : w_e ^ 2 = e.s22 := sqrtU_sq T e.s22_pos.le
    set Δ_e := 1 - (e.cy + w_e)
    have hΔe_nn : 0 ≤ Δ_e := by
      have h := (subset_iff_supportFn_le T e (unitDisk T)).1 (by rw [unitDisk_toSet]; exact he_sub) (0, 1)
      have hs : e.supportFn (0, 1) = e.cy + w_e := by simp [supportFn, halfWidth, quadForm, w_e]
      have hu : (unitDisk T).supportFn (0, 1) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
      rw [hs, hu] at h; dsimp [Δ_e]; linarith only [h]
    have hΔe_le : Δ_e ≤ 1 - p₀.2 := by
      have h := dot_le_supportFn T e hp0_mem (0, 1)
      have hs : e.supportFn (0, 1) = e.cy + w_e := by simp [supportFn, halfWidth, quadForm, w_e]
      rw [hs] at h; simp only [mul_zero, mul_one, zero_add] at h; dsimp [Δ_e]; linarith only [h]
    have hA0_eq : e.dualCoeff0 = Δ_e * (Δ_e + 2 * w_e) := by
      unfold ShapeEllipseU.dualCoeff0; dsimp [Δ_e]; rw [← hwe_sq]; ring
    have hwe_le2a : w_e ≤ 2 * a := by
      have h := abs_le.1 (he_s22_div 1 one_pos)
      rw [map_one] at h
      have h1 : e.s22 ≤ 2 * a ^ 2 := by
        have := (div_le_iff₀ (sq_pos_of_pos ha_pos)).1 (by linarith only [h.2] : e.s22 / a ^ 2 ≤ 2)
        linarith only [this]
      nlinarith only [hwe_sq, h1, hwe_pos, ha_pos]
    have hΔe_le_a : Δ_e ≤ a := by
      have h := h1mp02_o_a 1 one_pos
      rw [map_one, abs_of_nonneg (div_nonneg h1mp02_nn ha_pos.le), div_le_one ha_pos] at h
      linarith only [hΔe_le, h]
    have hbound : 0 ≤ e.dualCoeff0 / (a₀ * a) ∧ e.dualCoeff0 / (a₀ * a) ≤ 5 * ((1 - p₀.2) / a₀) := by
      constructor
      · exact div_nonneg hA0_nn (mul_pos ha0_pos ha_pos).le
      · rw [hA0_eq]
        have h1 : Δ_e + 2 * w_e ≤ 5 * a := by linarith only [hΔe_le_a, hwe_le2a]
        have h2 : Δ_e * (Δ_e + 2 * w_e) ≤ (1 - p₀.2) * (5 * a) :=
          mul_le_mul hΔe_le h1 (by positivity) h1mp02_nn
        rw [div_le_iff₀ (mul_pos ha0_pos ha_pos)]
        have h3 : 5 * ((1 - p₀.2) / a₀) * (a₀ * a) = (1 - p₀.2) * (5 * a) := by
          field_simp [ha0_pos.ne']
        linarith only [h2, h3]
    have h5inf : IsInfinitesimal (5 * ((1 - p₀.2) / a₀)) :=
      isInfinitesimal_mul_left_finite (isFinite_ofNat_val T 5) h1mp02_o_a0
    refine h5inf.of_abs_le ?_
    rw [abs_of_nonneg hbound.1, abs_of_nonneg (le_trans hbound.1 hbound.2)]
    exact hbound.2
  have h1mcy2_s22 : IsInfinitesimal ((1 - e.cy ^ 2 + e.s22) / (2 * a) - 1) := by
    have hid : (1 - e.cy ^ 2 + e.s22) / (2 * a) - 1 =
        (((1 - e.cy) / a - 1) * (1 + e.cy) - (1 - e.cy) + (e.s22 / a ^ 2) * a) / 2 := by
      field_simp [ha_pos.ne']; ring
    rw [hid]
    have h1pcy_fin : IsFinite (1 + e.cy) := by
      have h := (isFinite_ofNat_val T 2).sub he_1mcy_inf.isFinite
      have : 2 - (1 - e.cy) = 1 + e.cy := by ring
      rwa [this] at h
    have hs22_fin : IsFinite (e.s22 / a ^ 2) := by
      have h := he_s22_div.isFinite.add (isFinite_one T); simpa using h
    have hnum : IsInfinitesimal (((1 - e.cy) / a - 1) * (1 + e.cy) - (1 - e.cy) + (e.s22 / a ^ 2) * a) :=
      ((he_1mcy_div.mul_finite h1pcy_fin).sub he_1mcy_inf).add
        (isInfinitesimal_mul_left_finite hs22_fin ha_inf)
    rw [div_eq_mul_inv]; exact hnum.mul_finite (isFinite_inv_two T)
  have hA2_o : IsLittleO e.dualCoeff2 a := by
    refine ⟨ha_pos.ne', ?_⟩
    have hid : e.dualCoeff2 / a =
        4 * ((1 - e.cy ^ 2 + e.s22) / (2 * a) - 1) + 4 * (e.cx / sqrtU T a) ^ 2 - 4 * (e.s11 / a - 1) := by
      unfold ShapeEllipseU.dualCoeff2; field_simp [ha_pos.ne', hsqa_pos.ne']; rw [hsqa_sq]; ring
    rw [hid]
    have h4fin : IsFinite (4 : T.carrier) := isFinite_ofNat_val T 4
    have ht1 := isInfinitesimal_mul_left_finite h4fin h1mcy2_s22
    have ht2 := isInfinitesimal_mul_left_finite h4fin (isInfinitesimal_sq he_cx_o)
    have ht3 := isInfinitesimal_mul_left_finite h4fin he_s11_div
    exact (ht1.add ht2).sub ht3
  have hA3_o : IsLittleO e.dualCoeff3 (sqrtU T a) := by
    refine ⟨hsqa_pos.ne', ?_⟩
    have hid : e.dualCoeff3 / sqrtU T a =
        -4 * (e.cx / sqrtU T a) * (1 + e.cy) + 4 * (e.s12 / (a * sqrtU T a)) * a := by
      unfold ShapeEllipseU.dualCoeff3; field_simp [ha_pos.ne', hsqa_pos.ne']
    rw [hid]
    have h1pcy_fin : IsFinite (1 + e.cy) := by
      have h := (isFinite_ofNat_val T 2).sub he_1mcy_inf.isFinite
      have : 2 - (1 - e.cy) = 1 + e.cy := by ring
      rwa [this] at h
    have h4fin : IsFinite (4 : T.carrier) := isFinite_ofNat_val T 4
    have ht1 : IsInfinitesimal (-4 * (e.cx / sqrtU T a) * (1 + e.cy)) := by
      have : -4 * (e.cx / sqrtU T a) * (1 + e.cy) = (e.cx / sqrtU T a) * (-4 * (1 + e.cy)) := by ring
      rw [this]; exact he_cx_o.mul_finite (h4fin.neg.mul h1pcy_fin)
    have ht2 : IsInfinitesimal (4 * (e.s12 / (a * sqrtU T a)) * a) := by
      have : 4 * (e.s12 / (a * sqrtU T a)) * a = (e.s12 / (a * sqrtU T a)) * (4 * a) := by ring
      rw [this]; exact he_s12_o.mul_finite (h4fin.mul ha_inf.isFinite)
    exact ht1.add ht2
  have hA4_4 : IsInfinitesimal (e.dualCoeff4 - 4) := by
    have hid : e.dualCoeff4 - 4 = -(1 - e.cy) * (3 + e.cy) - (e.s22 / a ^ 2) * a ^ 2 := by
      unfold ShapeEllipseU.dualCoeff4; field_simp [ha_pos.ne']; ring
    rw [hid]
    have h3pcy_fin : IsFinite (3 + e.cy) := by
      have h := (isFinite_ofNat_val T 4).sub he_1mcy_inf.isFinite
      have : 4 - (1 - e.cy) = 3 + e.cy := by ring
      rwa [this] at h
    have hs22_fin : IsFinite (e.s22 / a ^ 2) := by
      have h := he_s22_div.isFinite.add (isFinite_one T); simpa using h
    exact (he_1mcy_inf.neg.mul_finite h3pcy_fin).sub
      (isInfinitesimal_mul_left_finite hs22_fin (isInfinitesimal_sq ha_inf))
  exact ⟨hA0_nn, hA0_o, hA2_o, hA3_o, hA4_4, h1mcy2_s22⟩

/-- Final assembly of `IsMinimalTwoSliceHyp` from the boosted `E_A` and `E_B0` coefficient bounds
(separated out to keep elaboration heartbeats well within default limits). -/
private lemma branch1B_build_twoSlice {Tstar : UltraTree} {M_w1 : ℕ}
    (hMw1_ge2 : 2 ≤ M_w1)
    (G : (Fin 3 → Fin M_w1) → Bool → ShapeEllipseU Tstar)
    (E_A E_B0 : ShapeEllipseU Tstar) (sqμ : Tstar.carrier)
    (hsqμ_pos : 0 < sqμ) (hsqμ_inf : IsInfinitesimal sqμ)
    (hG_ord : ∀ (x y : Fin 3 → Fin M_w1) (a b : Bool),
      (x ≤ y ∧ (a = false ∨ b = true)) ↔ (G x a).toSet ⊆ (G y b).toSet)
    (hG_topB : G (fun _ => ⟨M_w1 - 1, by omega⟩) true = unitDisk Tstar)
    (hGA_eq : G (fun _ => ⟨M_w1 - 1, by omega⟩) false = E_A)
    (hEA_B : E_A.toSet ⊆ unitDisk2DU Tstar)
    (hEB_B : E_B0.toSet ⊆ unitDisk2DU Tstar)
    (hEB_le_G : ∀ z : Fin 3 → Fin M_w1, E_B0.toSet ⊆ (G z true).toSet)
    (hG_B : ∀ z : Fin 3 → Fin M_w1, (G z true).toSet ⊆ unitDisk2DU Tstar)
    (hEA4_ge2 : 2 * sqμ ≤ E_A.dualCoeff4)
    (hEA4_pos : 0 < E_A.dualCoeff4)
    (hEA4_le6 : E_A.dualCoeff4 ≤ 6 * sqμ)
    (hEA0_o_sqμ : IsInfinitesimal (E_A.dualCoeff0 / sqμ))
    (hEA1_o_sqμ : IsInfinitesimal (E_A.dualCoeff1 / sqμ))
    (hEA2_o_sqμ : IsInfinitesimal (E_A.dualCoeff2 / sqμ))
    (hEA3_o_sqμ : IsInfinitesimal (E_A.dualCoeff3 / sqμ))
    (hEB0_o_sqμ : IsInfinitesimal (E_B0.dualCoeff0 / sqμ))
    (hEB1_o_sqμ : IsInfinitesimal (E_B0.dualCoeff1 / sqμ))
    (hEB2_o_sqμ : IsInfinitesimal (E_B0.dualCoeff2 / sqμ))
    (hEB3_o_sqμ : IsInfinitesimal (E_B0.dualCoeff3 / sqμ))
    (hEB4_o_sqμ : IsInfinitesimal (E_B0.dualCoeff4 / sqμ)) :
    IsMinimalTwoSliceHyp Tstar M_w1 G := by
  have hdiv_C4 : ∀ x : Tstar.carrier, IsInfinitesimal (x / sqμ) → IsInfinitesimal (x / E_A.dualCoeff4) := by
    intro x hx
    have hfac_fin : IsFinite (sqμ / E_A.dualCoeff4) := ⟨1, by
      rw [map_one, abs_of_pos (div_pos hsqμ_pos hEA4_pos), div_le_one hEA4_pos]
      linarith only [hEA4_ge2, hsqμ_pos]⟩
    have hid : x / E_A.dualCoeff4 = (x / sqμ) * (sqμ / E_A.dualCoeff4) := by
      field_simp [hsqμ_pos.ne', hEA4_pos.ne']
    rw [hid]; exact hx.mul_finite hfac_fin
  refine ⟨hMw1_ge2, hG_ord, hG_topB, ?_, ?_, ?_, ?_, ?_⟩
  · -- `topA_C4_pos`
    rw [hGA_eq]; exact hEA4_pos
  · -- `has_sliceB_scale`
    set δB := max (max (|E_B0.dualCoeff0|) (|E_B0.dualCoeff1|))
      (max (|E_B0.dualCoeff2|) (max (|E_B0.dualCoeff3|) (|E_B0.dualCoeff4|)))
    have hδB_nn : 0 ≤ δB := le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hδB_o_sqμ : IsInfinitesimal (δB / sqμ) := by
      have hsum_nn : 0 ≤ |E_B0.dualCoeff0| + |E_B0.dualCoeff1| + |E_B0.dualCoeff2| +
          |E_B0.dualCoeff3| + |E_B0.dualCoeff4| := by
        linarith only [abs_nonneg E_B0.dualCoeff0, abs_nonneg E_B0.dualCoeff1,
          abs_nonneg E_B0.dualCoeff2, abs_nonneg E_B0.dualCoeff3, abs_nonneg E_B0.dualCoeff4]
      have hsum : IsInfinitesimal ((|E_B0.dualCoeff0| + |E_B0.dualCoeff1| + |E_B0.dualCoeff2| +
          |E_B0.dualCoeff3| + |E_B0.dualCoeff4|) / sqμ) := by
        have hid : (|E_B0.dualCoeff0| + |E_B0.dualCoeff1| + |E_B0.dualCoeff2| +
            |E_B0.dualCoeff3| + |E_B0.dualCoeff4|) / sqμ =
            |E_B0.dualCoeff0 / sqμ| + |E_B0.dualCoeff1 / sqμ| + |E_B0.dualCoeff2 / sqμ| +
            |E_B0.dualCoeff3 / sqμ| + |E_B0.dualCoeff4 / sqμ| := by
          simp only [abs_div, abs_of_pos hsqμ_pos]; ring
        rw [hid]
        exact ((((hEB0_o_sqμ.of_abs_le (by rw [abs_abs])).add (hEB1_o_sqμ.of_abs_le (by rw [abs_abs]))).add
          (hEB2_o_sqμ.of_abs_le (by rw [abs_abs]))).add (hEB3_o_sqμ.of_abs_le (by rw [abs_abs]))).add
          (hEB4_o_sqμ.of_abs_le (by rw [abs_abs]))
      refine hsum.of_abs_le ?_
      rw [abs_of_nonneg (div_nonneg hδB_nn hsqμ_pos.le)]
      conv_rhs => rw [abs_of_nonneg (div_nonneg hsum_nn hsqμ_pos.le)]
      apply div_le_div_of_nonneg_right _ hsqμ_pos.le
      dsimp only [δB]
      refine max_le (max_le ?_ ?_) (max_le ?_ (max_le ?_ ?_)) <;>
        linarith only [abs_nonneg E_B0.dualCoeff0, abs_nonneg E_B0.dualCoeff1,
          abs_nonneg E_B0.dualCoeff2, abs_nonneg E_B0.dualCoeff3, abs_nonneg E_B0.dualCoeff4]
    have hδB_inf : IsInfinitesimal δB := by
      have hid : δB = (δB / sqμ) * sqμ := by field_simp [hsqμ_pos.ne']
      rw [hid]; exact hδB_o_sqμ.mul_finite hsqμ_inf.isFinite
    have hδB_le : δB ≤ (1 / 100 : Tstar.carrier) := by
      have h := abs_le.1 (hδB_inf (1 / 100) (by norm_num))
      rw [ofReal_hundredth Tstar] at h; exact h.2
    have hEB0_nd : E_B0.nearDisk (5 * δB) :=
      nearDisk_of_dualCoeffs_bound hEB_B hδB_nn hδB_le
        (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_right _ _) (le_max_left _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    refine ⟨5 * δB, by linarith only [hδB_nn],
      isInfinitesimal_mul_left_finite (isFinite_ofNat_val Tstar 5) hδB_inf,
      fun z => ?_, ?_⟩
    · have hsub2 : (G z true).toSet ⊆ (unitDisk Tstar).toSet := by
        rw [unitDisk_toSet]; exact hG_B z
      exact BranchM1Closure.nearDisk_of_sandwich (hEB_le_G z) hsub2 hEB0_nd (fun θ => by
        rw [unitDisk_supportTheta, sub_self, abs_zero]; linarith only [hδB_nn])
    · rw [hGA_eq]
      refine ⟨hEA4_pos.ne', ?_⟩
      have h52 : IsInfinitesimal ((5 / 2 : Tstar.carrier) * (δB / sqμ)) :=
        isInfinitesimal_mul_left_finite (isFinite_five_halves Tstar) hδB_o_sqμ
      have h52_nn : (0 : Tstar.carrier) ≤ (5 / 2 : Tstar.carrier) * (δB / sqμ) :=
        mul_nonneg (by norm_num) (div_nonneg hδB_nn hsqμ_pos.le)
      refine h52.of_abs_le ?_
      rw [abs_of_nonneg (div_nonneg (by linarith only [hδB_nn]) hEA4_pos.le)]
      conv_rhs => rw [abs_of_nonneg h52_nn]
      rw [div_le_iff₀ hEA4_pos]
      have h1 : (5 / 2 : Tstar.carrier) * (δB / sqμ) * (2 * sqμ) = 5 * δB := by
        field_simp [hsqμ_pos.ne']
      have h2 := mul_le_mul_of_nonneg_left hEA4_ge2 h52_nn
      linarith only [h1, h2]
  · -- `has_topA_nearDisk`
    rw [hGA_eq]
    set δA := 6 * sqμ
    have hδA_nn : 0 ≤ δA := by dsimp [δA]; linarith only [hsqμ_pos]
    have hδA_inf : IsInfinitesimal δA :=
      isInfinitesimal_mul_left_finite (isFinite_ofNat_val Tstar 6) hsqμ_inf
    have hδA_le : δA ≤ (1 / 100 : Tstar.carrier) := by
      have h := abs_le.1 (hδA_inf (1 / 100) (by norm_num))
      rw [ofReal_hundredth Tstar] at h; exact h.2
    have hle_of_o : ∀ x : Tstar.carrier, IsInfinitesimal (x / sqμ) → |x| ≤ δA := fun x hx => by
      have h := hx 6 (by norm_num)
      rw [map_ofNat, abs_div, abs_of_pos hsqμ_pos, div_le_iff₀ hsqμ_pos] at h
      exact h
    refine ⟨5 * δA, by linarith only [hδA_nn],
      isInfinitesimal_mul_left_finite (isFinite_ofNat_val Tstar 5) hδA_inf,
      nearDisk_of_dualCoeffs_bound hEA_B hδA_nn hδA_le
        (hle_of_o _ hEA0_o_sqμ) (hle_of_o _ hEA1_o_sqμ) (hle_of_o _ hEA2_o_sqμ)
        (hle_of_o _ hEA3_o_sqμ) (by rw [abs_of_pos hEA4_pos]; exact hEA4_le6)⟩
  · -- `centroid_inf`
    dsimp only
    rw [hGA_eq]
    have h3 : IsInfinitesimal (E_A.dualCoeff3 / E_A.dualCoeff4) := hdiv_C4 _ hEA3_o_sqμ
    have hid : -E_A.dualCoeff3 / (4 * E_A.dualCoeff4) = -(E_A.dualCoeff3 / E_A.dualCoeff4) * (1 / 4 : Tstar.carrier) := by ring
    rw [hid]
    exact h3.neg.mul_finite (isFinite_quarter Tstar)
  · -- `shifted_coeffs_inf`
    dsimp only
    rw [hGA_eq]
    have h0 := hdiv_C4 _ hEA0_o_sqμ
    have h1 := hdiv_C4 _ hEA1_o_sqμ
    have h2 := hdiv_C4 _ hEA2_o_sqμ
    have h3 := hdiv_C4 _ hEA3_o_sqμ
    set C4 := E_A.dualCoeff4
    set cA := -E_A.dualCoeff3 / (4 * C4)
    have hcA : IsInfinitesimal cA := by
      have hid : cA = -(E_A.dualCoeff3 / C4) * (1 / 4 : Tstar.carrier) := by dsimp [cA]; ring
      rw [hid]
      exact h3.neg.mul_finite (isFinite_quarter Tstar)
    have hcA2 : IsInfinitesimal (cA ^ 2) := isInfinitesimal_sq hcA
    have hcA3 : IsInfinitesimal (cA ^ 3) := by rw [pow_succ]; exact hcA2.mul_finite hcA.isFinite
    have hcA4 : IsInfinitesimal (cA ^ 4) := by rw [pow_succ]; exact hcA3.mul_finite hcA.isFinite
    refine ⟨?_, ?_, ?_⟩
    · have hid : (E_A.dualCoeff2 + 3 * E_A.dualCoeff3 * cA + 6 * C4 * cA ^ 2) / C4 =
          E_A.dualCoeff2 / C4 + (3 : Tstar.carrier) * ((E_A.dualCoeff3 / C4) * cA) +
          (6 : Tstar.carrier) * cA ^ 2 := by field_simp [hEA4_pos.ne']
      rw [hid]
      exact (h2.add (isInfinitesimal_mul_left_finite (isFinite_ofNat_val Tstar 3) (h3.mul_finite hcA.isFinite))).add
        (isInfinitesimal_mul_left_finite (isFinite_ofNat_val Tstar 6) hcA2)
    · have hid : (E_A.dualCoeff1 + 2 * E_A.dualCoeff2 * cA + 3 * E_A.dualCoeff3 * cA ^ 2 +
          4 * C4 * cA ^ 3) / C4 =
          E_A.dualCoeff1 / C4 + (2 : Tstar.carrier) * ((E_A.dualCoeff2 / C4) * cA) +
          (3 : Tstar.carrier) * ((E_A.dualCoeff3 / C4) * cA ^ 2) +
          (4 : Tstar.carrier) * cA ^ 3 := by field_simp [hEA4_pos.ne']
      rw [hid]
      exact ((h1.add (isInfinitesimal_mul_left_finite (isFinite_ofNat_val Tstar 2) (h2.mul_finite hcA.isFinite))).add
        (isInfinitesimal_mul_left_finite (isFinite_ofNat_val Tstar 3) (h3.mul_finite hcA2.isFinite))).add
        (isInfinitesimal_mul_left_finite (isFinite_ofNat_val Tstar 4) hcA3)
    · have hid : (E_A.dualCoeff0 + E_A.dualCoeff1 * cA + E_A.dualCoeff2 * cA ^ 2 +
          E_A.dualCoeff3 * cA ^ 3 + C4 * cA ^ 4) / C4 =
          E_A.dualCoeff0 / C4 + (E_A.dualCoeff1 / C4) * cA + (E_A.dualCoeff2 / C4) * cA ^ 2 +
          (E_A.dualCoeff3 / C4) * cA ^ 3 + cA ^ 4 := by field_simp [hEA4_pos.ne']
      rw [hid]
      exact (((h0.add (h1.mul_finite hcA.isFinite)).add (h2.mul_finite hcA2.isFinite)).add
        (h3.mul_finite hcA3.isFinite)).add hcA4

private lemma boostShapeEllipseU_unitDisk {T : UltraTree} {ρ : T.carrier} (hρ : 0 < ρ) :
    boostShapeEllipseU (unitDisk T) ρ (by rw [unitDisk_toSet]) hρ = unitDisk T := by
  have hγ1 : boostGammaU ρ (unitDisk T) = 1 := by
    unfold boostGammaU unitDisk ShapeEllipseU.dualCoeff0 ShapeEllipseU.dualCoeff4; norm_num
  apply ShapeEllipseU.ext <;>
    (simp only [boostShapeEllipseU]; rw [hγ1]; simp only [unitDisk]; field_simp [hρ.ne']; try ring)

/-- Boosted dual-quartic coefficient bounds for `E_A = boostShapeEllipseU eA ρ` and
`E_B0 = boostShapeEllipseU eB ρ` (factored out to keep elaboration heartbeats low). -/
private lemma branch1B_boost_dualCoeff_bounds {Tstar : UltraTree}
    (eA eB : ShapeEllipseU Tstar)
    (heA_B : eA.toSet ⊆ unitDisk2DU Tstar) (heB_B : eB.toSet ⊆ unitDisk2DU Tstar)
    (a₀ a₂ a₃ : Tstar.carrier)
    (h0_a_pos : 0 < a₀) (hA_a_pos : 0 < a₂) (hB_a_pos : 0 < a₃)
    (ha0_o_a2 : IsLittleO a₀ a₂) (ha2_o_a3 : IsLittleO a₂ a₃)
    (hA_A0_o : IsLittleO eA.dualCoeff0 (a₀ * a₂))
    (hA_A2_o : IsLittleO eA.dualCoeff2 a₂)
    (hA_A3_o : IsLittleO eA.dualCoeff3 (sqrtU Tstar a₂))
    (hA_A4_4 : IsInfinitesimal (eA.dualCoeff4 - 4))
    (hA_den : IsInfinitesimal ((1 - eA.cy ^ 2 + eA.s22) / (2 * a₂) - 1))
    (hB_A0_o : IsLittleO eB.dualCoeff0 (a₀ * a₃))
    (hB_A2_o : IsLittleO eB.dualCoeff2 a₃)
    (hB_A3_o : IsLittleO eB.dualCoeff3 (sqrtU Tstar a₃))
    (hB_A4_4 : IsInfinitesimal (eB.dualCoeff4 - 4))
    (hB_den : IsInfinitesimal ((1 - eB.cy ^ 2 + eB.s22) / (2 * a₃) - 1)) :
    let μ := |eA.dualCoeff2| / a₂ + |eA.dualCoeff3| / sqrtU Tstar a₂ +
      |eB.dualCoeff2| / a₃ + |eB.dualCoeff3| / sqrtU Tstar a₃ +
      sqrtU Tstar (a₀ / a₂)
    let sqμ := sqrtU Tstar μ
    let ρ := sqrtU Tstar (sqμ * a₂)
    0 < sqμ ∧ IsInfinitesimal sqμ ∧ ∃ (hρ_pos : 0 < ρ),
      let E_A := boostShapeEllipseU eA ρ heA_B hρ_pos
      let E_B0 := boostShapeEllipseU eB ρ heB_B hρ_pos
      2 * sqμ ≤ E_A.dualCoeff4 ∧
      0 < E_A.dualCoeff4 ∧
      E_A.dualCoeff4 ≤ 6 * sqμ ∧
      IsInfinitesimal (E_A.dualCoeff0 / sqμ) ∧
      IsInfinitesimal (E_A.dualCoeff1 / sqμ) ∧
      IsInfinitesimal (E_A.dualCoeff2 / sqμ) ∧
      IsInfinitesimal (E_A.dualCoeff3 / sqμ) ∧
      IsInfinitesimal (E_B0.dualCoeff0 / sqμ) ∧
      IsInfinitesimal (E_B0.dualCoeff1 / sqμ) ∧
      IsInfinitesimal (E_B0.dualCoeff2 / sqμ) ∧
      IsInfinitesimal (E_B0.dualCoeff3 / sqμ) ∧
      IsInfinitesimal (E_B0.dualCoeff4 / sqμ) := by
  dsimp only
  set μ := |eA.dualCoeff2| / a₂ + |eA.dualCoeff3| / sqrtU Tstar a₂ +
    |eB.dualCoeff2| / a₃ + |eB.dualCoeff3| / sqrtU Tstar a₃ +
    sqrtU Tstar (a₀ / a₂)
  have hμ_pos : 0 < μ := by
    have h1 : 0 < sqrtU Tstar (a₀ / a₂) := sqrtU_pos Tstar (div_pos h0_a_pos hA_a_pos)
    have h2 : 0 ≤ |eA.dualCoeff2| / a₂ := div_nonneg (abs_nonneg _) hA_a_pos.le
    have h3 : 0 ≤ |eA.dualCoeff3| / sqrtU Tstar a₂ := div_nonneg (abs_nonneg _) (sqrtU_pos Tstar hA_a_pos).le
    have h4 : 0 ≤ |eB.dualCoeff2| / a₃ := div_nonneg (abs_nonneg _) hB_a_pos.le
    have h5 : 0 ≤ |eB.dualCoeff3| / sqrtU Tstar a₃ := div_nonneg (abs_nonneg _) (sqrtU_pos Tstar hB_a_pos).le
    dsimp only [μ]; linarith only [h1, h2, h3, h4, h5]
  have hμ_inf : IsInfinitesimal μ := by
    have h1 : IsInfinitesimal (|eA.dualCoeff2| / a₂) := isInfinitesimal_abs_div hA_a_pos hA_A2_o.2
    have h2 : IsInfinitesimal (|eA.dualCoeff3| / sqrtU Tstar a₂) :=
      isInfinitesimal_abs_div (sqrtU_pos Tstar hA_a_pos) hA_A3_o.2
    have h3 : IsInfinitesimal (|eB.dualCoeff2| / a₃) := isInfinitesimal_abs_div hB_a_pos hB_A2_o.2
    have h4 : IsInfinitesimal (|eB.dualCoeff3| / sqrtU Tstar a₃) :=
      isInfinitesimal_abs_div (sqrtU_pos Tstar hB_a_pos) hB_A3_o.2
    have h5 : IsInfinitesimal (sqrtU Tstar (a₀ / a₂)) :=
      inf_of_sq _ (by rw [sqrtU_sq Tstar (div_nonneg h0_a_pos.le hA_a_pos.le)]; exact ha0_o_a2.2)
    exact (((h1.add h2).add h3).add h4).add h5
  set sqμ := sqrtU Tstar μ
  have hsqμ_pos : 0 < sqμ := sqrtU_pos Tstar hμ_pos
  have hsqμ_sq : sqμ ^ 2 = μ := sqrtU_sq Tstar hμ_pos.le
  have hsqμ_inf : IsInfinitesimal sqμ := inf_of_sq sqμ (by rwa [hsqμ_sq])
  set ρ := sqrtU Tstar (sqμ * a₂)
  have hρ_pos : 0 < ρ := sqrtU_pos Tstar (mul_pos hsqμ_pos hA_a_pos)
  have hρ_sq : ρ ^ 2 = sqμ * a₂ := sqrtU_sq Tstar (mul_pos hsqμ_pos hA_a_pos).le
  refine ⟨hsqμ_pos, hsqμ_inf, hρ_pos, ?_⟩
  have ha0_le_μ2a2 : a₀ ≤ μ ^ 2 * a₂ := by
    have h1 : sqrtU Tstar (a₀ / a₂) ≤ μ := by
      have h2 : 0 ≤ |eA.dualCoeff2| / a₂ := div_nonneg (abs_nonneg _) hA_a_pos.le
      have h3 : 0 ≤ |eA.dualCoeff3| / sqrtU Tstar a₂ := div_nonneg (abs_nonneg _) (sqrtU_pos Tstar hA_a_pos).le
      have h4 : 0 ≤ |eB.dualCoeff2| / a₃ := div_nonneg (abs_nonneg _) hB_a_pos.le
      have h5 : 0 ≤ |eB.dualCoeff3| / sqrtU Tstar a₃ := div_nonneg (abs_nonneg _) (sqrtU_pos Tstar hB_a_pos).le
      dsimp only [μ]; linarith only [h2, h3, h4, h5]
    have hsq := pow_le_pow_left₀ (sqrtU_nonneg Tstar _) h1 2
    rw [sqrtU_sq Tstar (div_nonneg h0_a_pos.le hA_a_pos.le), div_le_iff₀ hA_a_pos] at hsq
    exact hsq
  have ha0_div_ρ2 : IsInfinitesimal (a₀ / ρ ^ 2) := by
    have hμ32 : IsInfinitesimal (μ * sqμ) := hμ_inf.mul_finite hsqμ_inf.isFinite
    refine hμ32.of_abs_le ?_
    rw [abs_of_pos (div_pos h0_a_pos (sq_pos_of_pos hρ_pos)), abs_of_pos (mul_pos hμ_pos hsqμ_pos)]
    rw [hρ_sq, div_le_iff₀ (mul_pos hsqμ_pos hA_a_pos)]
    have hrew : μ * sqμ * (sqμ * a₂) = μ ^ 2 * a₂ := by linear_combination μ * a₂ * hsqμ_sq
    linarith only [ha0_le_μ2a2, hrew]
  have hγA_inf : IsInfinitesimal (boostGammaU ρ eA / a₂ - 1) := by
    have hid : boostGammaU ρ eA / a₂ - 1 =
        (1 / 4 : Tstar.carrier) * (eA.dualCoeff0 / (a₀ * a₂)) * (a₀ / ρ ^ 2) +
        ((1 - eA.cy ^ 2 + eA.s22) / (2 * a₂) - 1) +
        (1 / 4 : Tstar.carrier) * sqμ * eA.dualCoeff4 := by
      unfold boostGammaU
      rw [inv_pow, hρ_sq]; field_simp [hsqμ_pos.ne', hA_a_pos.ne', h0_a_pos.ne']; ring
    rw [hid]
    have hA4_fin : IsFinite eA.dualCoeff4 := by
      have h := hA_A4_4.isFinite.add (isFinite_ofNat_val Tstar 4); simpa using h
    have h14_fin : IsFinite ((1 / 4 : Tstar.carrier)) := isFinite_quarter Tstar
    have ht1 : IsInfinitesimal ((1 / 4 : Tstar.carrier) * (eA.dualCoeff0 / (a₀ * a₂)) * (a₀ / ρ ^ 2)) := by
      have : (1 / 4 : Tstar.carrier) * (eA.dualCoeff0 / (a₀ * a₂)) * (a₀ / ρ ^ 2) =
          (a₀ / ρ ^ 2) * ((1 / 4 : Tstar.carrier) * (eA.dualCoeff0 / (a₀ * a₂))) := by ring
      rw [this]; exact ha0_div_ρ2.mul_finite (h14_fin.mul hA_A0_o.2.isFinite)
    have ht3 : IsInfinitesimal ((1 / 4 : Tstar.carrier) * sqμ * eA.dualCoeff4) := by
      have : (1 / 4 : Tstar.carrier) * sqμ * eA.dualCoeff4 =
          sqμ * ((1 / 4 : Tstar.carrier) * eA.dualCoeff4) := by ring
      rw [this]; exact hsqμ_inf.mul_finite (h14_fin.mul hA4_fin)
    exact (ht1.add hA_den).add ht3
  have hγB_inf : IsInfinitesimal (boostGammaU ρ eB / a₃ - 1) := by
    have hid : boostGammaU ρ eB / a₃ - 1 =
        (1 / 4 : Tstar.carrier) * (eB.dualCoeff0 / (a₀ * a₃)) * (a₀ / ρ ^ 2) +
        ((1 - eB.cy ^ 2 + eB.s22) / (2 * a₃) - 1) +
        (1 / 4 : Tstar.carrier) * sqμ * (a₂ / a₃) * eB.dualCoeff4 := by
      unfold boostGammaU
      rw [inv_pow, hρ_sq]; field_simp [hsqμ_pos.ne', hA_a_pos.ne', hB_a_pos.ne', h0_a_pos.ne']; ring
    rw [hid]
    have hB4_fin : IsFinite eB.dualCoeff4 := by
      have h := hB_A4_4.isFinite.add (isFinite_ofNat_val Tstar 4); simpa using h
    have h14_fin : IsFinite ((1 / 4 : Tstar.carrier)) := isFinite_quarter Tstar
    have ht1 : IsInfinitesimal ((1 / 4 : Tstar.carrier) * (eB.dualCoeff0 / (a₀ * a₃)) * (a₀ / ρ ^ 2)) := by
      have : (1 / 4 : Tstar.carrier) * (eB.dualCoeff0 / (a₀ * a₃)) * (a₀ / ρ ^ 2) =
          (a₀ / ρ ^ 2) * ((1 / 4 : Tstar.carrier) * (eB.dualCoeff0 / (a₀ * a₃))) := by ring
      rw [this]; exact ha0_div_ρ2.mul_finite (h14_fin.mul hB_A0_o.2.isFinite)
    have ht3 : IsInfinitesimal ((1 / 4 : Tstar.carrier) * sqμ * (a₂ / a₃) * eB.dualCoeff4) := by
      have : (1 / 4 : Tstar.carrier) * sqμ * (a₂ / a₃) * eB.dualCoeff4 =
          sqμ * ((1 / 4 : Tstar.carrier) * (a₂ / a₃) * eB.dualCoeff4) := by ring
      rw [this]; exact hsqμ_inf.mul_finite ((h14_fin.mul ha2_o_a3.2.isFinite).mul hB4_fin)
    exact (ht1.add hB_den).add ht3
  have hinv_fin_of_1 : ∀ x : Tstar.carrier, IsInfinitesimal (x - 1) → (1 / 2 : Tstar.carrier) ≤ x ∧ IsFinite x⁻¹ := by
    intro x hx
    have h := abs_le.1 (hx (1 / 2) (by norm_num))
    rw [ofReal_half Tstar] at h
    have hge : (1 / 2 : Tstar.carrier) ≤ x := by linarith only [h.1]
    have hpos : 0 < x := by linarith only [hge]
    exact ⟨hge, ⟨2, by rw [abs_of_pos (inv_pos.2 hpos), map_ofNat, inv_le_comm₀ hpos (by norm_num), ← one_div]; exact hge⟩⟩
  obtain ⟨_, hγA_inv_fin⟩ := hinv_fin_of_1 (boostGammaU ρ eA / a₂) hγA_inf
  obtain ⟨_, hγB_inv_fin⟩ := hinv_fin_of_1 (boostGammaU ρ eB / a₃) hγB_inf
  set E_A := boostShapeEllipseU eA ρ heA_B hρ_pos
  set E_B0 := boostShapeEllipseU eB ρ heB_B hρ_pos
  obtain ⟨hEA0, hEA1, hEA2, hEA3, hEA4⟩ := boostShapeEllipseU_dualCoeffs Tstar eA ρ heA_B hρ_pos
  obtain ⟨hEB0, hEB1, hEB2, hEB3, hEB4⟩ := boostShapeEllipseU_dualCoeffs Tstar eB ρ heB_B hρ_pos
  have hEA4_div : IsInfinitesimal (E_A.dualCoeff4 / sqμ - 4) := by
    have hγA_pos := boostGammaU_pos Tstar eA ρ heA_B hρ_pos
    have hid : E_A.dualCoeff4 / sqμ - 4 =
        (eA.dualCoeff4 - 4 - 4 * (boostGammaU ρ eA / a₂ - 1)) * (boostGammaU ρ eA / a₂)⁻¹ := by
      rw [hEA4, hρ_sq]; field_simp [hsqμ_pos.ne', hA_a_pos.ne', hγA_pos.ne']; ring
    rw [hid]
    exact (hA_A4_4.sub (isInfinitesimal_mul_left_finite (isFinite_ofNat_val Tstar 4) hγA_inf)).mul_finite hγA_inv_fin
  have hEA4_ge2 : 2 * sqμ ≤ E_A.dualCoeff4 := by
    have h := abs_le.1 (hEA4_div 2 (by norm_num))
    rw [map_ofNat] at h
    exact (le_div_iff₀ hsqμ_pos).1 (by linarith only [h.1])
  have hEA4_pos : 0 < E_A.dualCoeff4 := lt_of_lt_of_le (mul_pos two_pos hsqμ_pos) hEA4_ge2
  have hEA4_le6 : E_A.dualCoeff4 ≤ 6 * sqμ := by
    have h := abs_le.1 (hEA4_div 2 (by norm_num))
    rw [map_ofNat] at h
    exact (div_le_iff₀ hsqμ_pos).1 (by linarith only [h.2])
  have hEA0_o_sqμ : IsInfinitesimal (E_A.dualCoeff0 / sqμ) := by
    have hγA_pos := boostGammaU_pos Tstar eA ρ heA_B hρ_pos
    have hid : E_A.dualCoeff0 / sqμ =
        (eA.dualCoeff0 / (a₀ * a₂)) * (a₀ / (μ * a₂)) * (boostGammaU ρ eA / a₂)⁻¹ := by
      rw [hEA0, inv_pow, hρ_sq]; field_simp [hsqμ_pos.ne', hA_a_pos.ne', h0_a_pos.ne', hμ_pos.ne', hγA_pos.ne']
      rw [hsqμ_sq]; ring
    rw [hid]
    have ha0_le_μ : a₀ / (μ * a₂) ≤ μ := by
      rw [div_le_iff₀ (mul_pos hμ_pos hA_a_pos)]; nlinarith only [ha0_le_μ2a2]
    have ha0_fin : IsFinite (a₀ / (μ * a₂)) := (hμ_inf.of_abs_le (by
      rw [abs_of_pos (div_pos h0_a_pos (mul_pos hμ_pos hA_a_pos)), abs_of_pos hμ_pos]; exact ha0_le_μ)).isFinite
    exact (hA_A0_o.2.mul_finite ha0_fin).mul_finite hγA_inv_fin
  have hEA2_o_sqμ : IsInfinitesimal (E_A.dualCoeff2 / sqμ) := by
    have hγA_pos := boostGammaU_pos Tstar eA ρ heA_B hρ_pos
    have hid : E_A.dualCoeff2 / sqμ =
        (eA.dualCoeff2 / (μ * a₂)) * sqμ * (boostGammaU ρ eA / a₂)⁻¹ := by
      rw [hEA2]; field_simp [hsqμ_pos.ne', hA_a_pos.ne', hμ_pos.ne', hγA_pos.ne']; rw [hsqμ_sq]
    rw [hid]
    have hle1 : |eA.dualCoeff2| / a₂ ≤ μ := by
      have h3 : 0 ≤ |eA.dualCoeff3| / sqrtU Tstar a₂ := div_nonneg (abs_nonneg _) (sqrtU_pos Tstar hA_a_pos).le
      have h4 : 0 ≤ |eB.dualCoeff2| / a₃ := div_nonneg (abs_nonneg _) hB_a_pos.le
      have h5 : 0 ≤ |eB.dualCoeff3| / sqrtU Tstar a₃ := div_nonneg (abs_nonneg _) (sqrtU_pos Tstar hB_a_pos).le
      have h6 : 0 ≤ sqrtU Tstar (a₀ / a₂) := sqrtU_nonneg Tstar _
      dsimp only [μ]; linarith only [h3, h4, h5, h6]
    have hfin1 : IsFinite (eA.dualCoeff2 / (μ * a₂)) := ⟨1, by
      rw [map_one, abs_div, abs_of_pos (mul_pos hμ_pos hA_a_pos), div_le_one (mul_pos hμ_pos hA_a_pos)]
      exact (div_le_iff₀ hA_a_pos).1 hle1⟩
    exact (isInfinitesimal_mul_left_finite hfin1 hsqμ_inf).mul_finite hγA_inv_fin
  have hEA3_o_sqμ : IsInfinitesimal (E_A.dualCoeff3 / sqμ) := by
    have hγA_pos := boostGammaU_pos Tstar eA ρ heA_B hρ_pos
    have hsqa2_pos := sqrtU_pos Tstar hA_a_pos
    have hsqρ_eq : ρ = sqrtU Tstar sqμ * sqrtU Tstar a₂ := sqrtU_mul Tstar hsqμ_pos.le
    have hid : E_A.dualCoeff3 / sqμ =
        (eA.dualCoeff3 / (μ * sqrtU Tstar a₂)) * (sqμ * sqrtU Tstar sqμ) *
          (boostGammaU ρ eA / a₂)⁻¹ := by
      rw [hEA3, hsqρ_eq]; field_simp [hsqμ_pos.ne', hA_a_pos.ne', hμ_pos.ne', hsqa2_pos.ne', hγA_pos.ne']
      rw [hsqμ_sq, sqrtU_sq Tstar hA_a_pos.le]; ring
    rw [hid]
    have hle1 : |eA.dualCoeff3| / sqrtU Tstar a₂ ≤ μ := by
      have h2 : 0 ≤ |eA.dualCoeff2| / a₂ := div_nonneg (abs_nonneg _) hA_a_pos.le
      have h4 : 0 ≤ |eB.dualCoeff2| / a₃ := div_nonneg (abs_nonneg _) hB_a_pos.le
      have h5 : 0 ≤ |eB.dualCoeff3| / sqrtU Tstar a₃ := div_nonneg (abs_nonneg _) (sqrtU_pos Tstar hB_a_pos).le
      have h6 : 0 ≤ sqrtU Tstar (a₀ / a₂) := sqrtU_nonneg Tstar _
      dsimp only [μ]; linarith only [h2, h4, h5, h6]
    have hfin1 : IsFinite (eA.dualCoeff3 / (μ * sqrtU Tstar a₂)) := ⟨1, by
      rw [map_one, abs_div, abs_of_pos (mul_pos hμ_pos hsqa2_pos), div_le_one (mul_pos hμ_pos hsqa2_pos)]
      exact (div_le_iff₀ hsqa2_pos).1 hle1⟩
    have hsqsqμ_fin : IsFinite (sqrtU Tstar sqμ) := (inf_of_sq _ (by rw [sqrtU_sq Tstar hsqμ_pos.le]; exact hsqμ_inf)).isFinite
    exact (isInfinitesimal_mul_left_finite hfin1 (hsqμ_inf.mul_finite hsqsqμ_fin)).mul_finite hγA_inv_fin
  have hEA1_o_sqμ : IsInfinitesimal (E_A.dualCoeff1 / sqμ) := by
    have hEA_B : E_A.toSet ⊆ unitDisk2DU Tstar := boostShapeEllipseU_subset_unitDisk Tstar _ _ _ _
    set t := sqrtU Tstar (sqrtU Tstar sqμ)
    have ht_pos : 0 < t := sqrtU_pos Tstar (sqrtU_pos Tstar hsqμ_pos)
    have ht2_eq : t ^ 2 = sqrtU Tstar sqμ := sqrtU_sq Tstar (sqrtU_pos Tstar hsqμ_pos).le
    have ht4_eq : t ^ 4 = sqμ := by
      calc t ^ 4 = (t ^ 2) ^ 2 := by ring
        _ = sqrtU Tstar sqμ ^ 2 := by rw [ht2_eq]
        _ = sqμ := sqrtU_sq Tstar hsqμ_pos.le
    have ht_inf : IsInfinitesimal t := inf_of_sq t (by rw [ht2_eq]; exact inf_of_sq _ (by rw [sqrtU_sq Tstar hsqμ_pos.le]; exact hsqμ_inf))
    have hq_pos := (dualQuartic_part1_ultra Tstar E_A hEA_B t).2.1
    have hq_neg := (dualQuartic_part1_ultra Tstar E_A hEA_B (-t)).2.1
    rw [dualQuartic_eq_poly_ultra] at hq_pos hq_neg
    have habs_le : |E_A.dualCoeff1| * t ≤ E_A.dualCoeff0 + |E_A.dualCoeff2| * t ^ 2 +
        |E_A.dualCoeff3| * t ^ 3 + E_A.dualCoeff4 * t ^ 4 := by
      have h1 : -(E_A.dualCoeff1 * t + E_A.dualCoeff3 * t ^ 3) ≤
          E_A.dualCoeff0 + E_A.dualCoeff2 * t ^ 2 + E_A.dualCoeff4 * t ^ 4 := by linarith only [hq_pos]
      have h2 : E_A.dualCoeff1 * t + E_A.dualCoeff3 * t ^ 3 ≤
          E_A.dualCoeff0 + E_A.dualCoeff2 * t ^ 2 + E_A.dualCoeff4 * t ^ 4 := by
        have ht2n : (-t) ^ 2 = t ^ 2 := by ring
        have ht3n : (-t) ^ 3 = -(t ^ 3) := by ring
        have ht4n : (-t) ^ 4 = t ^ 4 := by ring
        linarith only [hq_neg, ht2n, ht3n, ht4n]
      have h3 : |E_A.dualCoeff1 * t| ≤ |E_A.dualCoeff1 * t + E_A.dualCoeff3 * t ^ 3| + |E_A.dualCoeff3 * t ^ 3| := by
        have := abs_add_le (E_A.dualCoeff1 * t + E_A.dualCoeff3 * t ^ 3) (-(E_A.dualCoeff3 * t ^ 3))
        simpa using this
      rw [abs_mul, abs_of_pos ht_pos] at h3
      rw [abs_mul, abs_of_pos (pow_pos ht_pos 3)] at h3
      have hle2 : E_A.dualCoeff2 * t ^ 2 ≤ |E_A.dualCoeff2| * t ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg t)
      have hcomb : |E_A.dualCoeff1 * t + E_A.dualCoeff3 * t ^ 3| ≤
          E_A.dualCoeff0 + E_A.dualCoeff2 * t ^ 2 + E_A.dualCoeff4 * t ^ 4 :=
        abs_le.2 ⟨by linarith only [h1], h2⟩
      linarith only [h3, hcomb, hle2]
    have hA0_div_tsqμ : IsInfinitesimal (E_A.dualCoeff0 / (t * sqμ)) := by
      have hγA_pos := boostGammaU_pos Tstar eA ρ heA_B hρ_pos
      have hid : E_A.dualCoeff0 / (t * sqμ) =
          (eA.dualCoeff0 / (a₀ * a₂)) * (a₀ / (μ * a₂ * t)) * (boostGammaU ρ eA / a₂)⁻¹ := by
        rw [hEA0, inv_pow, hρ_sq]; field_simp [ht_pos.ne', hsqμ_pos.ne', hA_a_pos.ne', h0_a_pos.ne', hμ_pos.ne', hγA_pos.ne']
        rw [hsqμ_sq]; ring
      rw [hid]
      have hμ_t8 : μ = t ^ 8 := by
        calc μ = sqμ ^ 2 := hsqμ_sq.symm
          _ = (t ^ 4) ^ 2 := by rw [ht4_eq]
          _ = t ^ 8 := by ring
      have hle_t7 : a₀ / (μ * a₂ * t) ≤ t ^ 7 := by
        rw [div_le_iff₀ (mul_pos (mul_pos hμ_pos hA_a_pos) ht_pos)]
        have hrew : t ^ 7 * (μ * a₂ * t) = μ ^ 2 * a₂ := by rw [hμ_t8]; ring
        linarith only [ha0_le_μ2a2, hrew]
      have ht7_inf : IsInfinitesimal (t ^ 7) := by
        have : t ^ 7 = t * (t ^ 6) := by ring
        rw [this]
        have ht6_fin : IsFinite (t ^ 6) := by
          have : t ^ 6 = ((t ^ 2) * (t ^ 2)) * (t ^ 2) := by ring
          rw [this]
          have h2 : IsFinite (t ^ 2) := isFinite_sq ht_inf.isFinite
          exact (h2.mul h2).mul h2
        exact ht_inf.mul_finite ht6_fin
      have hmid_fin : IsFinite (a₀ / (μ * a₂ * t)) := (ht7_inf.of_abs_le (by
        rw [abs_of_pos (div_pos h0_a_pos (mul_pos (mul_pos hμ_pos hA_a_pos) ht_pos)), abs_of_pos (pow_pos ht_pos 7)]
        exact hle_t7)).isFinite
      exact (hA_A0_o.2.mul_finite hmid_fin).mul_finite hγA_inv_fin
    have hRHS_inf : IsInfinitesimal (E_A.dualCoeff0 / (t * sqμ) + (|E_A.dualCoeff2| / sqμ) * t +
        (|E_A.dualCoeff3| / sqμ) * t ^ 2 + (E_A.dualCoeff4 / sqμ) * t ^ 3) := by
      have h2' : IsInfinitesimal ((|E_A.dualCoeff2| / sqμ) * t) :=
        (isInfinitesimal_abs_div hsqμ_pos hEA2_o_sqμ).mul_finite ht_inf.isFinite
      have h3' : IsInfinitesimal ((|E_A.dualCoeff3| / sqμ) * t ^ 2) :=
        (isInfinitesimal_abs_div hsqμ_pos hEA3_o_sqμ).mul_finite (isFinite_sq ht_inf.isFinite)
      have h4_fin : IsFinite (E_A.dualCoeff4 / sqμ) := by
        have h := hEA4_div.isFinite.add (isFinite_ofNat_val Tstar 4); simpa using h
      have ht3_inf : IsInfinitesimal (t ^ 3) := by
        have : t ^ 3 = t * (t * t) := by ring
        rw [this]; exact ht_inf.mul_finite (ht_inf.isFinite.mul ht_inf.isFinite)
      have h4' : IsInfinitesimal ((E_A.dualCoeff4 / sqμ) * t ^ 3) :=
        isInfinitesimal_mul_left_finite h4_fin ht3_inf
      exact ((hA0_div_tsqμ.add h2').add h3').add h4'
    refine hRHS_inf.of_abs_le ?_
    have hdiv_le : |E_A.dualCoeff1| / sqμ ≤ E_A.dualCoeff0 / (t * sqμ) + (|E_A.dualCoeff2| / sqμ) * t +
        (|E_A.dualCoeff3| / sqμ) * t ^ 2 + (E_A.dualCoeff4 / sqμ) * t ^ 3 := by
      have h1 := div_le_div_of_nonneg_right habs_le (mul_pos ht_pos hsqμ_pos).le
      have hl : |E_A.dualCoeff1| * t / (t * sqμ) = |E_A.dualCoeff1| / sqμ := by
        field_simp [ht_pos.ne', hsqμ_pos.ne']
      have hr : (E_A.dualCoeff0 + |E_A.dualCoeff2| * t ^ 2 + |E_A.dualCoeff3| * t ^ 3 + E_A.dualCoeff4 * t ^ 4) / (t * sqμ) =
          E_A.dualCoeff0 / (t * sqμ) + (|E_A.dualCoeff2| / sqμ) * t +
          (|E_A.dualCoeff3| / sqμ) * t ^ 2 + (E_A.dualCoeff4 / sqμ) * t ^ 3 := by
        field_simp [ht_pos.ne', hsqμ_pos.ne']
      linarith only [h1, hl, hr]
    rw [abs_div, abs_of_pos hsqμ_pos]
    conv_rhs => rw [abs_of_nonneg (le_trans (div_nonneg (abs_nonneg _) hsqμ_pos.le) hdiv_le)]
    exact hdiv_le
  have hEB0_o_sqμ : IsInfinitesimal (E_B0.dualCoeff0 / sqμ) := by
    have hγB_pos := boostGammaU_pos Tstar eB ρ heB_B hρ_pos
    have hid : E_B0.dualCoeff0 / sqμ =
        (eB.dualCoeff0 / (a₀ * a₃)) * (a₀ / (μ * a₂)) * (boostGammaU ρ eB / a₃)⁻¹ := by
      rw [hEB0, inv_pow, hρ_sq]; field_simp [hsqμ_pos.ne', hA_a_pos.ne', hB_a_pos.ne', h0_a_pos.ne', hμ_pos.ne', hγB_pos.ne']
      rw [hsqμ_sq]; ring
    rw [hid]
    have ha0_le_μ : a₀ / (μ * a₂) ≤ μ := by
      rw [div_le_iff₀ (mul_pos hμ_pos hA_a_pos)]; nlinarith only [ha0_le_μ2a2]
    have ha0_fin : IsFinite (a₀ / (μ * a₂)) := (hμ_inf.of_abs_le (by
      rw [abs_of_pos (div_pos h0_a_pos (mul_pos hμ_pos hA_a_pos)), abs_of_pos hμ_pos]; exact ha0_le_μ)).isFinite
    exact (hB_A0_o.2.mul_finite ha0_fin).mul_finite hγB_inv_fin
  have hEB2_o_sqμ : IsInfinitesimal (E_B0.dualCoeff2 / sqμ) := by
    have hγB_pos := boostGammaU_pos Tstar eB ρ heB_B hρ_pos
    have hid : E_B0.dualCoeff2 / sqμ =
        (eB.dualCoeff2 / (μ * a₃)) * sqμ * (boostGammaU ρ eB / a₃)⁻¹ := by
      rw [hEB2]; field_simp [hsqμ_pos.ne', hB_a_pos.ne', hμ_pos.ne', hγB_pos.ne']; rw [hsqμ_sq]
    rw [hid]
    have hle1 : |eB.dualCoeff2| / a₃ ≤ μ := by
      have h2 : 0 ≤ |eA.dualCoeff2| / a₂ := div_nonneg (abs_nonneg _) hA_a_pos.le
      have h3 : 0 ≤ |eA.dualCoeff3| / sqrtU Tstar a₂ := div_nonneg (abs_nonneg _) (sqrtU_pos Tstar hA_a_pos).le
      have h5 : 0 ≤ |eB.dualCoeff3| / sqrtU Tstar a₃ := div_nonneg (abs_nonneg _) (sqrtU_pos Tstar hB_a_pos).le
      have h6 : 0 ≤ sqrtU Tstar (a₀ / a₂) := sqrtU_nonneg Tstar _
      dsimp only [μ]; linarith only [h2, h3, h5, h6]
    have hfin1 : IsFinite (eB.dualCoeff2 / (μ * a₃)) := ⟨1, by
      rw [map_one, abs_div, abs_of_pos (mul_pos hμ_pos hB_a_pos), div_le_one (mul_pos hμ_pos hB_a_pos)]
      exact (div_le_iff₀ hB_a_pos).1 hle1⟩
    exact (isInfinitesimal_mul_left_finite hfin1 hsqμ_inf).mul_finite hγB_inv_fin
  have hEB3_o_sqμ : IsInfinitesimal (E_B0.dualCoeff3 / sqμ) := by
    have hγB_pos := boostGammaU_pos Tstar eB ρ heB_B hρ_pos
    have hsqa3_pos := sqrtU_pos Tstar hB_a_pos
    have hsqρ_eq : ρ = sqrtU Tstar sqμ * sqrtU Tstar a₂ := sqrtU_mul Tstar hsqμ_pos.le
    have hid : E_B0.dualCoeff3 / sqμ =
        (eB.dualCoeff3 / (μ * sqrtU Tstar a₃)) * (sqμ * sqrtU Tstar sqμ) *
          (sqrtU Tstar a₂ / sqrtU Tstar a₃) * (boostGammaU ρ eB / a₃)⁻¹ := by
      rw [hEB3, hsqρ_eq]; field_simp [hsqμ_pos.ne', hB_a_pos.ne', hμ_pos.ne', hsqa3_pos.ne', hγB_pos.ne']
      rw [hsqμ_sq, sqrtU_sq Tstar hB_a_pos.le]
    rw [hid]
    have hle1 : |eB.dualCoeff3| / sqrtU Tstar a₃ ≤ μ := by
      have h2 : 0 ≤ |eA.dualCoeff2| / a₂ := div_nonneg (abs_nonneg _) hA_a_pos.le
      have h3 : 0 ≤ |eA.dualCoeff3| / sqrtU Tstar a₂ := div_nonneg (abs_nonneg _) (sqrtU_pos Tstar hA_a_pos).le
      have h4 : 0 ≤ |eB.dualCoeff2| / a₃ := div_nonneg (abs_nonneg _) hB_a_pos.le
      have h6 : 0 ≤ sqrtU Tstar (a₀ / a₂) := sqrtU_nonneg Tstar _
      dsimp only [μ]; linarith only [h2, h3, h4, h6]
    have hfin1 : IsFinite (eB.dualCoeff3 / (μ * sqrtU Tstar a₃)) := ⟨1, by
      rw [map_one, abs_div, abs_of_pos (mul_pos hμ_pos hsqa3_pos), div_le_one (mul_pos hμ_pos hsqa3_pos)]
      exact (div_le_iff₀ hsqa3_pos).1 hle1⟩
    have hsq23_fin : IsFinite (sqrtU Tstar a₂ / sqrtU Tstar a₃) :=
      (inf_of_sq _ (by rw [div_pow, sqrtU_sq Tstar hA_a_pos.le, sqrtU_sq Tstar hB_a_pos.le]; exact ha2_o_a3.2)).isFinite
    have hsqsqμ_fin : IsFinite (sqrtU Tstar sqμ) := (inf_of_sq _ (by rw [sqrtU_sq Tstar hsqμ_pos.le]; exact hsqμ_inf)).isFinite
    exact ((isInfinitesimal_mul_left_finite hfin1 (hsqμ_inf.mul_finite hsqsqμ_fin)).mul_finite hsq23_fin).mul_finite hγB_inv_fin
  have hEB4_o_sqμ : IsInfinitesimal (E_B0.dualCoeff4 / sqμ) := by
    have hγB_pos := boostGammaU_pos Tstar eB ρ heB_B hρ_pos
    have hid : E_B0.dualCoeff4 / sqμ =
        (a₂ / a₃) * eB.dualCoeff4 * (boostGammaU ρ eB / a₃)⁻¹ := by
      rw [hEB4, hρ_sq]; field_simp [hsqμ_pos.ne', hB_a_pos.ne', hγB_pos.ne']
    rw [hid]
    have hB4_fin : IsFinite eB.dualCoeff4 := by
      have h := hB_A4_4.isFinite.add (isFinite_ofNat_val Tstar 4); simpa using h
    exact (ha2_o_a3.2.mul_finite hB4_fin).mul_finite hγB_inv_fin
  have hEB1_o_sqμ : IsInfinitesimal (E_B0.dualCoeff1 / sqμ) := by
    have hEB_B : E_B0.toSet ⊆ unitDisk2DU Tstar := boostShapeEllipseU_subset_unitDisk Tstar _ _ _ _
    have hq1 := (dualQuartic_part1_ultra Tstar E_B0 hEB_B 1).2.1
    have hqm1 := (dualQuartic_part1_ultra Tstar E_B0 hEB_B (-1)).2.1
    rw [dualQuartic_eq_poly_ultra] at hq1 hqm1
    have habs_le : |E_B0.dualCoeff1| ≤ |E_B0.dualCoeff0| + |E_B0.dualCoeff2| + |E_B0.dualCoeff3| + |E_B0.dualCoeff4| := by
      have h1 : E_B0.dualCoeff1 + E_B0.dualCoeff3 ≤ E_B0.dualCoeff0 + E_B0.dualCoeff2 + E_B0.dualCoeff4 := by
        ring_nf at hqm1; linarith only [hqm1]
      have h2 : -(E_B0.dualCoeff1 + E_B0.dualCoeff3) ≤ E_B0.dualCoeff0 + E_B0.dualCoeff2 + E_B0.dualCoeff4 := by
        ring_nf at hq1; linarith only [hq1]
      have h3 : |E_B0.dualCoeff1| ≤ |E_B0.dualCoeff1 + E_B0.dualCoeff3| + |E_B0.dualCoeff3| := by
        have := abs_add_le (E_B0.dualCoeff1 + E_B0.dualCoeff3) (-E_B0.dualCoeff3); simpa using this
      have h4 : |E_B0.dualCoeff1 + E_B0.dualCoeff3| ≤ E_B0.dualCoeff0 + E_B0.dualCoeff2 + E_B0.dualCoeff4 :=
        abs_le.2 ⟨by linarith only [h2], h1⟩
      linarith only [h3, h4, le_abs_self E_B0.dualCoeff0, le_abs_self E_B0.dualCoeff2, le_abs_self E_B0.dualCoeff4]
    have hsum_inf : IsInfinitesimal ((|E_B0.dualCoeff0| + |E_B0.dualCoeff2| + |E_B0.dualCoeff3| + |E_B0.dualCoeff4|) / sqμ) := by
      have hid : (|E_B0.dualCoeff0| + |E_B0.dualCoeff2| + |E_B0.dualCoeff3| + |E_B0.dualCoeff4|) / sqμ =
          |E_B0.dualCoeff0 / sqμ| + |E_B0.dualCoeff2 / sqμ| + |E_B0.dualCoeff3 / sqμ| + |E_B0.dualCoeff4 / sqμ| := by
        simp only [abs_div, abs_of_pos hsqμ_pos]; ring
      rw [hid]
      exact (((hEB0_o_sqμ.of_abs_le (by rw [abs_abs])).add (hEB2_o_sqμ.of_abs_le (by rw [abs_abs]))).add
        (hEB3_o_sqμ.of_abs_le (by rw [abs_abs]))).add (hEB4_o_sqμ.of_abs_le (by rw [abs_abs]))
    have hnum_nn : 0 ≤ |E_B0.dualCoeff0| + |E_B0.dualCoeff2| + |E_B0.dualCoeff3| + |E_B0.dualCoeff4| := by
      linarith only [abs_nonneg E_B0.dualCoeff0, abs_nonneg E_B0.dualCoeff2,
        abs_nonneg E_B0.dualCoeff3, abs_nonneg E_B0.dualCoeff4]
    refine hsum_inf.of_abs_le ?_
    rw [abs_div, abs_of_pos hsqμ_pos]
    conv_rhs => rw [abs_of_nonneg (div_nonneg hnum_nn hsqμ_pos.le)]
    exact div_le_div_of_nonneg_right habs_le hsqμ_pos.le
  exact ⟨hEA4_ge2, hEA4_pos, hEA4_le6,
    hEA0_o_sqμ, hEA1_o_sqμ, hEA2_o_sqμ, hEA3_o_sqμ,
    hEB0_o_sqμ, hEB1_o_sqμ, hEB2_o_sqμ, hEB3_o_sqμ, hEB4_o_sqμ⟩

/-- Inner core of Branch 1B on an opaque `Tstar : UltraTree` (preventing `UltraProd` unfolding
during ordered-field typeclass search and `linarith`). -/
private lemma branch1B_refute_on_ultra {Tstar : UltraTree} {r M_w1 : ℕ}
    (hr2 : 2 ≤ r) (hMw1_ge2 : 2 ≤ M_w1)
    (hW1 : ∀ (T' : UltraTree) (E' : (Fin 3 → Fin M_w1) → Bool → ShapeEllipseU T'),
      IsMinimalTwoSliceHyp T' M_w1 E' → False)
    (Estar : (Fin 4 → Fin (M_w1 + 4)) → ShapeEllipseU Tstar)
    (εstar : Tstar.carrier)
    (hEstar_ord : ∀ x y, x ≤ y ↔ (Estar x).toSet ⊆ (Estar y).toSet)
    (hEstar_exp : ∀ (j : Fin 4), 4 - r ≤ j.1 → ∀ x y,
      (∀ k : Fin 4, j.1 < k.1 → x k = y k) → x j < y j →
      IsLittleO (Estar x).area (Estar y).area)
    (hεstar_inf : IsInfinitesimal εstar)
    (hpol_u0_top : HasPolarRatioGt
      (Estar (fun _ => ⟨0, by omega⟩))
      (Estar (fun k => if k = 3 then ⟨3, by omega⟩ else ⟨M_w1, by omega⟩))
      (1 - εstar)) :
    False := by
  classical
  let L : ℕ := M_w1 + 4
  have hL_ge6 : 6 ≤ L := by dsimp [L]; omega
  let u₀ : Fin 4 → Fin L := fun _ => ⟨0, by omega⟩
  let u_A : Fin 4 → Fin L := fun k => if k = 3 then ⟨2, by omega⟩ else ⟨M_w1, by omega⟩
  let u_B : Fin 4 → Fin L := fun k => if k = 3 then ⟨3, by omega⟩ else ⟨1, by omega⟩
  let topV : Fin 4 → Fin L := fun k => if k = 3 then ⟨3, by omega⟩ else ⟨M_w1, by omega⟩
  have hu0_lt_top : ∀ i, u₀ i < topV i := fun i =>
    Fin.lt_def.2 (by dsimp only [u₀, topV]; split_ifs <;> dsimp <;> omega)
  -- Step 2: Top-normalize `Estar topV ↦ unitDisk Tstar` via `eastNorm`!
  let F0 : (Fin 4 → Fin L) → ShapeEllipseU Tstar := fun x => (Estar topV).eastNorm (Estar x)
  have hF0_top : F0 topV = unitDisk Tstar := BranchM1Closure.eastNorm_self (Estar topV)
  have hF0_ord : ∀ x y, x ≤ y ↔ (F0 x).toSet ⊆ (F0 y).toSet := fun x y => by
    dsimp only [F0]; rw [BranchM1Closure.eastNorm_subset_iff, ← hEstar_ord]
  have hF0_area_eq : ∀ x, (F0 x).area = piU Tstar * (Estar x).area / (Estar topV).area := fun x =>
    BranchM1Closure.eastNorm_area (Estar topV) (Estar x)
  have h1mε_nn : (0 : Tstar.carrier) ≤ 1 - εstar := by
    have h := abs_le.1 (hεstar_inf (1 / 2) (by norm_num))
    rw [ofReal_half Tstar] at h; linarith only [h.2]
  have hF0_pol_u0 : HasPolarRatioGt (F0 u₀) (unitDisk Tstar) (1 - εstar) := by
    rw [← hF0_top]
    dsimp only [F0, ShapeEllipseU.eastNorm]
    exact hasPolarRatioGt_affineMap _ _ _ _ _ _ _ h1mε_nn hpol_u0_top
  -- Area chain `F0 u₀ ≪ F0 u_A ≪ F0 u_B ≪ F0 topV = B²`!
  have hF0_exp : ∀ (j : Fin 4), 4 - r ≤ j.1 → ∀ x y,
      (∀ k : Fin 4, j.1 < k.1 → x k = y k) → x j < y j →
      IsLittleO (F0 x).area (F0 y).area := fun j hj x y hagree hlt => by
    rw [isLittleO_pos_iff (F0 x).area_pos.le (F0 y).area_pos]
    intro C hC
    rw [hF0_area_eq x, hF0_area_eq y]
    have h := (isLittleO_pos_iff (Estar x).area_pos.le (Estar y).area_pos).1
      (hEstar_exp j hj x y hagree hlt) C hC
    have hfac : 0 < piU Tstar / (Estar topV).area := div_pos (piU_pos Tstar) (Estar topV).area_pos
    have h1 := mul_le_mul_of_nonneg_right h hfac.le
    have hl : ofReal Tstar C * (piU Tstar * (Estar x).area / (Estar topV).area) =
        ofReal Tstar C * (Estar x).area * (piU Tstar / (Estar topV).area) := by ring
    have hr : piU Tstar * (Estar y).area / (Estar topV).area =
        (Estar y).area * (piU Tstar / (Estar topV).area) := by ring
    linarith only [h1, hl, hr]
  have hA_u0_uA : IsLittleO (F0 u₀).area (F0 u_A).area :=
    hF0_exp 3 (by omega) u₀ u_A (fun k hk => by omega) (Fin.lt_def.2 (by simp [u₀, u_A]))
  have hA_uA_uB : IsLittleO (F0 u_A).area (F0 u_B).area :=
    hF0_exp 3 (by omega) u_A u_B (fun k hk => by omega) (Fin.lt_def.2 (by simp [u_A, u_B]))
  have hA_uB_top : IsLittleO (F0 u_B).area (F0 topV).area :=
    hF0_exp 2 (by omega) u_B topV (fun k hk => by
      have hk3 : k = 3 := by omega
      subst hk3; rfl) (Fin.lt_def.2 (show 1 < M_w1 by omega))
  have harea_inf_of_o : ∀ e : ShapeEllipseU Tstar, IsLittleO e.area (F0 topV).area → IsInfinitesimal e.area := by
    intro e ho
    have htop_pi : (F0 topV).area = piU Tstar := by rw [hF0_top]; simp [unitDisk, area, det, sqrtU_one]
    rw [htop_pi] at ho
    have hpi_fin : IsFinite (piU Tstar) := by
      rw [piU]; exact isFinite_ofReal Tstar Real.pi
    have hid : e.area = (e.area / piU Tstar) * piU Tstar := by field_simp [(piU_pos Tstar).ne']
    rw [hid]; exact ho.2.mul_finite hpi_fin
  have hA_uB_inf : IsInfinitesimal (F0 u_B).area := harea_inf_of_o (F0 u_B) hA_uB_top
  have hA_uA_inf : IsInfinitesimal (F0 u_A).area := by
    have h : (F0 u_A).area = ((F0 u_A).area / (F0 u_B).area) * (F0 u_B).area := by
      field_simp [(F0 u_B).area_pos.ne']
    rw [h]; exact hA_uA_uB.2.mul_finite hA_uB_inf.isFinite
  have hA_u0_inf : IsInfinitesimal (F0 u₀).area := by
    have h : (F0 u₀).area = ((F0 u₀).area / (F0 u_A).area) * (F0 u_A).area := by
      field_simp [(F0 u_A).area_pos.ne']
    rw [h]; exact hA_u0_uA.2.mul_finite hA_uA_inf.isFinite
  -- Apply `lem_5_6_proj_contract` to `F0 u₀`, then rotate the ENTIRE family once so `u₀` touches `(0, 1)`!
  have hF0_sub_B : ∀ x, x ≤ topV → (F0 x).toSet ⊆ unitDisk2DU Tstar := fun x hle => by
    rw [← unitDisk_toSet, ← hF0_top, ← hF0_ord]; exact hle
  obtain ⟨θ₀, h0_a_pos, h0_a_inf, h0_a3, h0_s11, h0_s12, h0_cx, h0_Δ_nn, h0_Δ⟩ :=
    lem_5_6_proj_contract (F0 u₀) (hF0_sub_B u₀ (fun i => (hu0_lt_top i).le)) hA_u0_inf hεstar_inf hF0_pol_u0
  let F : (Fin 4 → Fin L) → ShapeEllipseU Tstar := fun x => (F0 x).rotate θ₀
  have hF_top : F topV = unitDisk Tstar := by
    dsimp only [F]; rw [hF0_top]; exact rotate_unitDisk θ₀
  have hF_ord : ∀ x y, x ≤ y ↔ (F x).toSet ⊆ (F y).toSet := fun x y => by
    dsimp only [F]; rw [rotate_subset_iff, ← hF0_ord]
  have hF_area : ∀ x, (F x).area = (F0 x).area := fun x => by
    dsimp only [F, rotate]; rw [affineMap_area]
    have hc := cosU_sq_add_sinU_sq Tstar θ₀
    rw [show cosU Tstar θ₀ * cosU Tstar θ₀ - -sinU Tstar θ₀ * sinU Tstar θ₀ = 1 by linear_combination hc,
      abs_one, one_mul]
  have hF_sub_B : ∀ x, x ≤ topV → (F x).toSet ⊆ unitDisk2DU Tstar := fun x hle => by
    rw [← unitDisk_toSet, ← hF_top, ← hF_ord]; exact hle
  have hF_pol_u0 : HasPolarRatioGt (F u₀) (unitDisk Tstar) (1 - εstar) := by
    rw [← hF_top]; dsimp only [F, rotate]
    exact hasPolarRatioGt_affineMap _ _ _ _ _ _ _ h1mε_nn (by rw [hF0_top]; exact hF0_pol_u0)
  have hu0_le_uA : u₀ ≤ u_A := fun i => Fin.le_def.2 (by dsimp only [u₀, u_A]; split_ifs <;> dsimp <;> omega)
  have hu0_le_uB : u₀ ≤ u_B := fun i => Fin.le_def.2 (by dsimp only [u₀, u_B]; split_ifs <;> dsimp <;> omega)
  have huA_le_top : u_A ≤ topV := fun i => Fin.le_def.2 (by dsimp only [u_A, topV]; split_ifs <;> dsimp <;> omega)
  have huB_le_top : u_B ≤ topV := fun i => Fin.le_def.2 (by
    fin_cases i
    · exact show 1 ≤ M_w1 by omega
    · exact show 1 ≤ M_w1 by omega
    · exact show 1 ≤ M_w1 by omega
    · exact le_rfl)
  have hF_pol_uA : HasPolarRatioGt (F u_A) (unitDisk Tstar) (1 - εstar) :=
    hasPolarRatioGt_mono h1mε_nn ((hF_ord _ _).1 hu0_le_uA)
      (by rw [unitDisk_toSet]; exact hF_sub_B u_A huA_le_top) subset_rfl hF_pol_u0
  have hF_pol_uB : HasPolarRatioGt (F u_B) (unitDisk Tstar) (1 - εstar) :=
    hasPolarRatioGt_mono h1mε_nn ((hF_ord _ _).1 hu0_le_uB)
      (by rw [unitDisk_toSet]; exact hF_sub_B u_B huB_le_top) subset_rfl hF_pol_u0
  -- Apply `lem_5_6_proj_contract` to `F u_A` and `F u_B`, then normalize angles into `[-π, π]`!
  obtain ⟨αA_raw, hA_a_pos, hA_a_inf, hA_a3, hA_s11, hA_s12, hA_cx, hA_Δ_nn, hA_Δ⟩ :=
    lem_5_6_proj_contract (F u_A) (hF_sub_B u_A huA_le_top) (by rw [hF_area]; exact hA_uA_inf) hεstar_inf hF_pol_uA
  obtain ⟨αB_raw, hB_a_pos, hB_a_inf, hB_a3, hB_s11, hB_s12, hB_cx, hB_Δ_nn, hB_Δ⟩ :=
    lem_5_6_proj_contract (F u_B) (hF_sub_B u_B huB_le_top) (by rw [hF_area]; exact hA_uB_inf) hεstar_inf hF_pol_uB
  obtain ⟨αA, hαA_pi, hcosA, hsinA⟩ := BranchM1Closure.exists_angle_of_unit Tstar
    (cosU Tstar αA_raw, sinU Tstar αA_raw) (cosU_sq_add_sinU_sq Tstar αA_raw)
  obtain ⟨αB, hαB_pi, hcosB, hsinB⟩ := BranchM1Closure.exists_angle_of_unit Tstar
    (cosU Tstar αB_raw, sinU Tstar αB_raw) (cosU_sq_add_sinU_sq Tstar αB_raw)
  have hrotA_eq : (F u_A).rotate αA = (F u_A).rotate αA_raw := by
    apply ShapeEllipseU.ext <;> simp [rotate, affineMap, hcosA, hsinA]
  have hrotB_eq : (F u_B).rotate αB = (F u_B).rotate αB_raw := by
    apply ShapeEllipseU.ext <;> simp [rotate, affineMap, hcosB, hsinB]
  rw [← hrotA_eq] at hA_a_pos hA_a_inf hA_a3 hA_s11 hA_s12 hA_cx hA_Δ_nn hA_Δ
  rw [← hrotB_eq] at hB_a_pos hB_a_inf hB_a3 hB_s11 hB_s12 hB_cx hB_Δ_nn hB_Δ
  -- Scale separation `a₀ ≪ a₂ ≪ a₃` from `a³ / (Area / π)² ∈ 1 + m_T`!
  set a₀ := sqrtU Tstar (F u₀).s22
  set a₂ := sqrtU Tstar ((F u_A).rotate αA).s22
  set a₃ := sqrtU Tstar ((F u_B).rotate αB).s22
  have ha_o_of_area : ∀ {x y : Fin 4 → Fin L} {ax ay : Tstar.carrier},
      0 < ax → 0 < ay →
      IsInfinitesimal (ax ^ 3 / ((F x).area / piU Tstar) ^ 2 - 1) →
      IsInfinitesimal (ay ^ 3 / ((F y).area / piU Tstar) ^ 2 - 1) →
      IsLittleO (F x).area (F y).area →
      IsLittleO ax ay := by
    intro x y ax ay hax hay hx3 hy3 hxy
    refine ⟨hay.ne', ?_⟩
    have hcube_inf : IsInfinitesimal ((ax / ay) ^ 3) := by
      have hid : (ax / ay) ^ 3 =
          (ax ^ 3 / ((F x).area / piU Tstar) ^ 2) *
          (ay ^ 3 / ((F y).area / piU Tstar) ^ 2)⁻¹ *
          ((F x).area / (F y).area) ^ 2 := by
        field_simp [hay.ne', (F x).area_pos.ne', (F y).area_pos.ne', (piU_pos Tstar).ne']
      rw [hid]
      have hx_fin : IsFinite (ax ^ 3 / ((F x).area / piU Tstar) ^ 2) := by
        have h := hx3.isFinite.add (isFinite_one Tstar); simpa using h
      have hy_ge : (1 / 2 : Tstar.carrier) ≤ ay ^ 3 / ((F y).area / piU Tstar) ^ 2 := by
        have h := abs_le.1 (hy3 (1 / 2) (by norm_num))
        rw [ofReal_half Tstar] at h; linarith only [h.1]
      have hy_inv_fin : IsFinite (ay ^ 3 / ((F y).area / piU Tstar) ^ 2)⁻¹ := ⟨2, by
        have hpos : 0 < ay ^ 3 / ((F y).area / piU Tstar) ^ 2 := by linarith only [hy_ge]
        rw [abs_of_pos (inv_pos.2 hpos), map_ofNat, inv_le_comm₀ hpos (by norm_num), ← one_div]
        exact hy_ge⟩
      exact isInfinitesimal_mul_left_finite (hx_fin.mul hy_inv_fin) (isInfinitesimal_sq hxy.2)
    intro δ hδ
    have h1 := abs_le.1 (hcube_inf (δ ^ 3) (pow_pos hδ 3))
    rw [map_pow] at h1
    rw [abs_of_pos (div_pos hax hay)]
    by_contra hgt; push Not at hgt
    have hδ_pos : 0 < ofReal Tstar δ := by rw [← map_zero (ofReal Tstar)]; exact ofReal_strictMono Tstar hδ
    have hlt3 : ofReal Tstar δ ^ 3 < (ax / ay) ^ 3 := pow_lt_pow_left₀ hgt hδ_pos.le (by decide)
    linarith only [h1.2, hlt3]
  have ha0_o_a2 : IsLittleO a₀ a₂ :=
    ha_o_of_area h0_a_pos hA_a_pos (by rwa [hF_area]) hA_a3 (by rw [hF_area, hF_area]; exact hA_u0_uA)
  have ha2_o_a3 : IsLittleO a₂ a₃ :=
    ha_o_of_area hA_a_pos hB_a_pos hA_a3 hB_a3 (by rw [hF_area, hF_area]; exact hA_uA_uB)
  have ha0_o_a3 : IsLittleO a₀ a₃ := by
    refine ⟨hB_a_pos.ne', ?_⟩
    have hid : a₀ / a₃ = (a₀ / a₂) * (a₂ / a₃) := by field_simp [hA_a_pos.ne', hB_a_pos.ne']
    rw [hid]; exact ha0_o_a2.2.mul_finite ha2_o_a3.2.isFinite
  -- Apply `angle_align_of_nested_osculating` to BOTH `F u_A` and `F u_B`!
  obtain ⟨hA_A0_nn, hA_A0_o, hA_A2_o, hA_A3_o, hA_A4_4, hA_den⟩ :=
    angle_align_of_nested_osculating (F u₀) (F u_A) αA hαA_pi ((hF_ord _ _).1 hu0_le_uA)
      (hF_sub_B u_A huA_le_top) h0_a_inf h0_s12 h0_cx h0_Δ_nn h0_Δ
      hA_a_inf hA_s11 hA_s12 hA_cx hA_Δ_nn hA_Δ ha0_o_a2
  obtain ⟨hB_A0_nn, hB_A0_o, hB_A2_o, hB_A3_o, hB_A4_4, hB_den⟩ :=
    angle_align_of_nested_osculating (F u₀) (F u_B) αB hαB_pi ((hF_ord _ _).1 hu0_le_uB)
      (hF_sub_B u_B huB_le_top) h0_a_inf h0_s12 h0_cx h0_Δ_nn h0_Δ
      hB_a_inf hB_s11 hB_s12 hB_cx hB_Δ_nn hB_Δ ha0_o_a3
  -- Step 3: Set `μ > 0` (infinitesimal) and `ρ := √(√μ * a₂)`, and boost `[M_w1]³ × {2, 3}`!
  set μ := |(F u_A).dualCoeff2| / a₂ + |(F u_A).dualCoeff3| / sqrtU Tstar a₂ +
    |(F u_B).dualCoeff2| / a₃ + |(F u_B).dualCoeff3| / sqrtU Tstar a₃ +
    sqrtU Tstar (a₀ / a₂)
  set sqμ := sqrtU Tstar μ
  set ρ := sqrtU Tstar (sqμ * a₂)
  obtain ⟨hsqμ_pos, hsqμ_inf, hρ_pos,
    hEA4_ge2, hEA4_pos, hEA4_le6,
    hEA0_o_sqμ, hEA1_o_sqμ, hEA2_o_sqμ, hEA3_o_sqμ,
    hEB0_o_sqμ, hEB1_o_sqμ, hEB2_o_sqμ, hEB3_o_sqμ, hEB4_o_sqμ⟩ :=
    branch1B_boost_dualCoeff_bounds (F u_A) (F u_B)
      (hF_sub_B u_A huA_le_top) (hF_sub_B u_B huB_le_top)
      a₀ a₂ a₃ h0_a_pos hA_a_pos hB_a_pos ha0_o_a2 ha2_o_a3
      hA_A0_o hA_A2_o hA_A3_o hA_A4_4 hA_den
      hB_A0_o hB_A2_o hB_A3_o hB_A4_4 hB_den
  -- Index map for `[M_w1]³ × Bool` into `[L]⁴`: `(z, false) ↦ (z+1, 2)`, `(z, true) ↦ (z+1, 3)`
  let idx2s : (Fin 3 → Fin M_w1) → Bool → (Fin 4 → Fin L) := fun z b k =>
    match k with
    | ⟨0, _⟩ => ⟨(z 0).1 + 1, by have := (z 0).2; dsimp [L]; omega⟩
    | ⟨1, _⟩ => ⟨(z 1).1 + 1, by have := (z 1).2; dsimp [L]; omega⟩
    | ⟨2, _⟩ => ⟨(z 2).1 + 1, by have := (z 2).2; dsimp [L]; omega⟩
    | ⟨3, _⟩ => if b then ⟨3, by dsimp [L]; omega⟩ else ⟨2, by dsimp [L]; omega⟩
  have hidx2s_le_top : ∀ z b, idx2s z b ≤ topV := fun z b k => by
    fin_cases k <;> simp only [idx2s, topV]
    · exact Fin.le_def.2 (by have := (z 0).2; simp)
    · exact Fin.le_def.2 (by have := (z 1).2; simp)
    · exact Fin.le_def.2 (by have := (z 2).2; simp)
    · cases b <;> exact Fin.le_def.2 (by simp)
  have hidx2s_topA : idx2s (fun _ => ⟨M_w1 - 1, by omega⟩) false = u_A := by
    funext k; fin_cases k <;> apply Fin.ext <;> simp [idx2s, u_A] <;> omega
  have hidx2s_topB : idx2s (fun _ => ⟨M_w1 - 1, by omega⟩) true = topV := by
    funext k; fin_cases k <;> apply Fin.ext <;> simp [idx2s, topV] <;> omega
  have hidx2s_botB : ∀ z, u_B ≤ idx2s z true := fun z k => Fin.le_def.2 (by
    fin_cases k
    · exact show 1 ≤ (z 0).1 + 1 by omega
    · exact show 1 ≤ (z 1).1 + 1 by omega
    · exact show 1 ≤ (z 2).1 + 1 by omega
    · exact le_rfl)
  let G : (Fin 3 → Fin M_w1) → Bool → ShapeEllipseU Tstar := fun z b =>
    boostShapeEllipseU (F (idx2s z b)) ρ (hF_sub_B _ (hidx2s_le_top z b)) hρ_pos
  let E_A : ShapeEllipseU Tstar := boostShapeEllipseU (F u_A) ρ (hF_sub_B u_A huA_le_top) hρ_pos
  let E_B0 : ShapeEllipseU Tstar := boostShapeEllipseU (F u_B) ρ (hF_sub_B u_B huB_le_top) hρ_pos
  have hGA_eq : G (fun _ => ⟨M_w1 - 1, by omega⟩) false = E_A := by
    dsimp only [G, E_A]; congr 1; exact congrArg F hidx2s_topA
  have hG_ord : ∀ (x y : Fin 3 → Fin M_w1) (a b : Bool),
      (x ≤ y ∧ (a = false ∨ b = true)) ↔ (G x a).toSet ⊆ (G y b).toSet := by
    intro x y a b
    dsimp only [G]
    rw [← boostShapeEllipseU_subset_iff, ← hF_ord]
    constructor
    · intro ⟨hxy, hab⟩ k
      fin_cases k <;> simp only [idx2s]
      · exact Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 (hxy 0)) 1)
      · exact Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 (hxy 1)) 1)
      · exact Fin.le_def.2 (Nat.add_le_add_right (Fin.le_def.1 (hxy 2)) 1)
      · cases a <;> cases b
        · exact Fin.le_def.2 le_rfl
        · exact Fin.le_def.2 (show 2 ≤ 3 by omega)
        · exact absurd hab (by simp)
        · exact Fin.le_def.2 le_rfl
    · intro hle
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i
        · exact Fin.le_def.2 (Nat.le_of_add_le_add_right (Fin.le_def.1 (hle 0)))
        · exact Fin.le_def.2 (Nat.le_of_add_le_add_right (Fin.le_def.1 (hle 1)))
        · exact Fin.le_def.2 (Nat.le_of_add_le_add_right (Fin.le_def.1 (hle 2)))
      · have h := Fin.le_def.1 (hle 3)
        cases a <;> cases b
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact absurd (show 3 ≤ 2 from h) (by omega)
        · exact Or.inr rfl
  have hG_topB : G (fun _ => ⟨M_w1 - 1, by omega⟩) true = unitDisk Tstar := by
    dsimp only [G]
    have htop : F (idx2s (fun _ => ⟨M_w1 - 1, by omega⟩) true) = unitDisk Tstar := by
      rw [hidx2s_topB, hF_top]
    simpa [htop] using boostShapeEllipseU_unitDisk hρ_pos
  exact hW1 Tstar G (branch1B_build_twoSlice hMw1_ge2 G E_A E_B0 sqμ hsqμ_pos hsqμ_inf
    hG_ord hG_topB hGA_eq
    (boostShapeEllipseU_subset_unitDisk Tstar _ _ _ _)
    (boostShapeEllipseU_subset_unitDisk Tstar _ _ _ _)
    (fun z => (boostShapeEllipseU_subset_iff Tstar _ _ _ _ _ _).1 ((hF_ord _ _).1 (hidx2s_botB z)))
    (fun z => boostShapeEllipseU_subset_unitDisk Tstar _ _ _ _)
    hEA4_ge2 hEA4_pos hEA4_le6
    hEA0_o_sqμ hEA1_o_sqμ hEA2_o_sqμ hEA3_o_sqμ
    hEB0_o_sqμ hEB1_o_sqμ hEB2_o_sqμ hEB3_o_sqμ hEB4_o_sqμ)

/-- **Branch 1B Refutation:** When Branch 1A fails on a hierarchical order `E` (`r ∈ {2, 3, 4}`)
with arbitrarily large Case-1 boxes, the all-osculating ultrapower + hyperbolic boost `g_ρ`
constructs an `IsMinimalTwoSliceHyp`, contradicting Track A's Wall 1 refutation `hWall1`. -/
lemma branch1B_refute {T : UltraTree} {r : ℕ}
    (E : (Fin 4 → ℕ) → ShapeEllipseU T)
    (hH : IsHierarchicalOrder T r E) (hr2 : 2 ≤ r)
    (hWall1 : ∃ M_w1 : ℕ, 2 ≤ M_w1 ∧ ∀ (T' : UltraTree) (E' : (Fin 3 → Fin M_w1) → Bool → ShapeEllipseU T'),
      IsMinimalTwoSliceHyp T' M_w1 E' → False)
    (h1B : ∀ n L : ℕ, 1 ≤ n →
      ∃ ι : Fin 4 → Fin L → ℕ,
        (∀ i, StrictMono (ι i)) ∧
        ∀ a b : Fin 4 → Fin L, (∀ i, a i < b i) →
          HasPolarRatioGt (E (fun i => ι i (a i))) (E (fun i => ι i (b i)))
            (1 - (1 : T.carrier) / (n : T.carrier))) :
    False := by
  classical
  obtain ⟨M_w1, hMw1_ge2, hW1⟩ := hWall1
  let L : ℕ := M_w1 + 4
  let ιn : ℕ → Fin 4 → Fin L → ℕ := fun n => Classical.choose (h1B (n + 1) L (Nat.succ_pos n))
  have hιn_mono : ∀ n i, StrictMono (ιn n i) := fun n =>
    (Classical.choose_spec (h1B (n + 1) L (Nat.succ_pos n))).1
  have hιn_pol : ∀ n (a b : Fin 4 → Fin L), (∀ i, a i < b i) →
      HasPolarRatioGt (E (fun i => ιn n i (a i))) (E (fun i => ιn n i (b i)))
        (1 - (1 : T.carrier) / ((n + 1 : ℕ) : T.carrier)) := fun n =>
    (Classical.choose_spec (h1B (n + 1) L (Nat.succ_pos n))).2
  let Estar : (Fin 4 → Fin L) → ShapeEllipseU (.ultra (fun _ : ℕ => T) defaultUltra) := fun x =>
    mkEllipseU (F := fun _ => T) (U := defaultUltra) (fun n => E (fun i => ιn n i (x i)))
  have hEstar_ord : ∀ x y, x ≤ y ↔ (Estar x).toSet ⊆ (Estar y).toSet := fun x y => by
    dsimp only [Estar]; rw [toSet_subset_mkEllipseU_iff]
    constructor
    · intro hxy; exact Filter.Eventually.of_forall fun n =>
        (hH.ord _ _).1 (fun i => (hιn_mono n i).monotone (hxy i))
    · intro hsub; obtain ⟨n, hn⟩ := hsub.exists
      intro i; exact (hιn_mono n i).le_iff_le.1 ((hH.ord _ _).2 hn i)
  have hEstar_exp : ∀ (j : Fin 4), 4 - r ≤ j.1 → ∀ x y,
      (∀ k : Fin 4, j.1 < k.1 → x k = y k) → x j < y j →
      IsLittleO (Estar x).area (Estar y).area := fun j hj x y hagree hlt => by
    rw [isLittleO_pos_iff (Estar x).area_pos.le (Estar y).area_pos]
    intro C hC
    dsimp only [Estar]
    rw [ofReal_ultra, area_mkEllipseU, area_mkEllipseU, mkU_mul, mkU_le_iff]
    exact Filter.Eventually.of_forall fun n =>
      (isLittleO_pos_iff (E _).area_pos.le (E _).area_pos).1
        (hH.expDom j hj _ _ (fun k hk => by rw [hagree k hk]) (hιn_mono n j hlt)) C hC
  let u₀ : Fin 4 → Fin L := fun _ => ⟨0, by dsimp [L]; omega⟩
  let topV : Fin 4 → Fin L := fun k => if k = 3 then ⟨3, by dsimp [L]; omega⟩ else ⟨M_w1, by dsimp [L]; omega⟩
  have hu0_lt_top : ∀ i, u₀ i < topV i := fun i =>
    Fin.lt_def.2 (by dsimp only [u₀, topV]; split_ifs <;> dsimp <;> omega)
  let p0n : ℕ → T.carrier × T.carrier := fun n =>
    Classical.choose (hιn_pol n u₀ topV hu0_lt_top)
  have hp0n_spec : ∀ n,
      ∃ (hκ₁ : 0 < originKappaU (translateU (E (fun i => ιn n i (u₀ i))) (-(p0n n).1) (-(p0n n).2)))
        (hκ₂ : 0 < originKappaU (translateU (E (fun i => ιn n i (topV i))) (-(p0n n).1) (-(p0n n).2))),
        (1 - (1 : T.carrier) / ((n + 1 : ℕ) : T.carrier)) *
          (polarDualU (translateU (E (fun i => ιn n i (u₀ i))) (-(p0n n).1) (-(p0n n).2)) hκ₁).area <
        (polarDualU (translateU (E (fun i => ιn n i (topV i))) (-(p0n n).1) (-(p0n n).2)) hκ₂).area :=
    fun n => Classical.choose_spec (hιn_pol n u₀ topV hu0_lt_top)
  let εstar : (UltraTree.ultra (fun _ : ℕ => T) defaultUltra).carrier :=
    mkU (F := fun _ => T) (U := defaultUltra) (fun n => (1 : T.carrier) / ((n + 1 : ℕ) : T.carrier))
  have hεstar_inf : IsInfinitesimal εstar := by
    intro δ hδ
    obtain ⟨Mδ, hMδ⟩ := exists_nat_gt δ⁻¹
    dsimp only [εstar]
    rw [mkU_abs, ofReal_ultra, mkU_le_iff]
    refine eventually_defaultUltra_of_forall_ge Mδ fun n hn => ?_
    rw [abs_of_pos (by positivity)]
    have hreal : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ δ := by
      have h1 : δ⁻¹ < ((n + 1 : ℕ) : ℝ) := by
        have : (Mδ : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
        push_cast; linarith
      rw [one_div, inv_le_comm₀ (by positivity) hδ]; exact le_of_lt h1
    simpa [map_div₀, map_one, map_natCast] using (ofReal_le_iff T).2 hreal
  have hpol_u0_top : HasPolarRatioGt (Estar u₀) (Estar topV) (1 - εstar) := by
    let p0s : (UltraTree.ultra (fun _ : ℕ => T) defaultUltra).carrier ×
        (UltraTree.ultra (fun _ : ℕ => T) defaultUltra).carrier :=
      (mkU (F := fun _ => T) (U := defaultUltra) (fun n => (p0n n).1),
       mkU (F := fun _ => T) (U := defaultUltra) (fun n => (p0n n).2))
    have htr_mk : ∀ x : Fin 4 → Fin L,
        translateU (Estar x) (-p0s.1) (-p0s.2) =
        mkEllipseU (F := fun _ => T) (U := defaultUltra)
          (fun n => translateU (E (fun i => ιn n i (x i))) (-(p0n n).1) (-(p0n n).2)) := fun x => by
      apply ShapeEllipseU.ext <;>
        simp [Estar, p0s, translateU, affineMap, mkEllipseU, mkU_zero, mkU_one, mkU_neg, mkU_add, mkU_mul, mkU_pow]
    have hok_mk : ∀ x : Fin 4 → Fin L,
        originKappaU (translateU (Estar x) (-p0s.1) (-p0s.2)) =
        mkU (F := fun _ => T) (U := defaultUltra)
          (fun n => originKappaU (translateU (E (fun i => ιn n i (x i))) (-(p0n n).1) (-(p0n n).2))) := fun x => by
      rw [htr_mk x]
      unfold originKappaU
      rw [det_mkEllipseU]
      simp only [mkEllipseU, mkU_one, mkU_ofNat, mkU_sub, mkU_add, mkU_mul, mkU_div, mkU_pow]
    have hκ1 : 0 < originKappaU (translateU (Estar u₀) (-p0s.1) (-p0s.2)) := by
      rw [hok_mk u₀, mkU_zero (U := defaultUltra), mkU_lt_iff]
      exact Filter.Eventually.of_forall fun n => (hp0n_spec n).choose
    have hκ2 : 0 < originKappaU (translateU (Estar topV) (-p0s.1) (-p0s.2)) := by
      rw [hok_mk topV, mkU_zero (U := defaultUltra), mkU_lt_iff]
      exact Filter.Eventually.of_forall fun n => (hp0n_spec n).choose_spec.choose
    refine ⟨p0s, hκ1, hκ2, ?_⟩
    have hpd_mk : ∀ (x : Fin 4 → Fin L) (hκ : 0 < originKappaU (translateU (Estar x) (-p0s.1) (-p0s.2)))
        (hκn : ∀ n, 0 < originKappaU (translateU (E (fun i => ιn n i (x i))) (-(p0n n).1) (-(p0n n).2))),
        polarDualU (translateU (Estar x) (-p0s.1) (-p0s.2)) hκ =
        mkEllipseU (F := fun _ => T) (U := defaultUltra)
          (fun n => polarDualU (translateU (E (fun i => ιn n i (x i))) (-(p0n n).1) (-(p0n n).2)) (hκn n)) := by
      intro x hκ hκn
      apply ShapeEllipseU.ext <;>
        (simp only [polarDualU]; rw [hok_mk x, htr_mk x, det_mkEllipseU];
         simp only [mkEllipseU, mkU_neg, mkU_sub, mkU_add, mkU_mul, mkU_div, mkU_pow])
    rw [hpd_mk u₀ hκ1 (fun n => (hp0n_spec n).choose),
        hpd_mk topV hκ2 (fun n => (hp0n_spec n).choose_spec.choose)]
    dsimp only [εstar]
    have h1u : (1 : (UltraTree.ultra (fun _ : ℕ => T) defaultUltra).carrier) =
        mkU (U := defaultUltra) (fun _ => 1) := mkU_one
    rw [area_mkEllipseU, area_mkEllipseU, h1u, mkU_sub, mkU_mul, mkU_lt_iff]
    exact Filter.Eventually.of_forall fun n => (hp0n_spec n).choose_spec.choose_spec
  exact branch1B_refute_on_ultra hr2 hMw1_ge2 hW1 Estar εstar hEstar_ord hEstar_exp hεstar_inf hpol_u0_top

end Case1Refutation

/-! ### Part 4: Main Theorems `thm_5_7_case1_of` and `cor_5_12_case_ii_refutation_of` -/

/-- **Theorem 5.7 (`thm:case1`, Complete Refutation of Case 1):**
Parameterized cleanly by Track A's `r = 1` single-axis refutation and Wall 1 refutation.
Any hierarchical 4D ellipse order `E : (Fin 4 → ℕ) → ShapeEllipseU T` (`r ∈ {2, 3, 4}`) with
arbitrarily large `Λ < 6` boxes (`Case 1`) yields `False`. -/
theorem thm_5_7_case1_of {T : UltraTree} {r : ℕ}
    (E : (Fin 4 → ℕ) → ShapeEllipseU T)
    (hH : IsHierarchicalOrder T r E) (hr2 : 2 ≤ r)
    (hCase1 : ∀ M : ℕ, ∃ xM : Fin 4 → ℕ,
      ¬ DilatesBy (E xM) (E (fun i => xM i + M)) 6)
    (hSingleAxis : ∀ E' : (Fin 4 → ℕ) → ShapeEllipseU ultraReal,
      IsHierarchicalOrder ultraReal 1 E' → False)
    (hWall1 : ∃ M_w1 : ℕ, 2 ≤ M_w1 ∧ ∀ (T' : UltraTree) (E' : (Fin 3 → Fin M_w1) → Bool → ShapeEllipseU T'),
      IsMinimalTwoSliceHyp T' M_w1 E' → False) :
    False := by
  classical
  -- Exact logical split: Branch 1A vs Branch 1B!
  by_cases h1A : ∃ (n : ℕ), 1 ≤ n ∧ ∀ N : ℕ,
      ∃ (M : ℕ) (hM : 2 ≤ M) (xM : Fin 4 → ℕ) (ι : Fin 4 → Fin N → Fin M),
        ¬ DilatesBy (E xM) (E (fun i => xM i + (M - 1))) 6 ∧
        (∀ i, StrictMono (ι i)) ∧
        ∀ a b : Fin 4 → Fin N, (∀ i, a i < b i) →
          ¬ PolarContract.HasPolarRatioGt
            (E (fun i => xM i + (ι i (a i)).1))
            (E (fun i => xM i + (ι i (b i)).1))
            (1 - (1 : T.carrier) / ((n + 1 : ℕ) : T.carrier))
  · -- Branch 1A: `γ₀ := (1 - 1/(n+1))⁻¹ > 1`!
    obtain ⟨n, hn1, hbox⟩ := h1A
    let γ₀ : ℝ := (1 - (1 : ℝ) / ((n + 1 : ℕ) : ℝ))⁻¹
    have h1m_pos : (0 : ℝ) < 1 - 1 / ((n + 1 : ℕ) : ℝ) := by
      have h2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + 1 by omega)
      have hle : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) h2
      linarith only [hle]
    have hγ₀_gt1 : 1 < γ₀ := by
      dsimp only [γ₀]
      rw [one_lt_inv₀ h1m_pos]
      have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      linarith only [hpos]
    have hγ₀_inv : ofReal T γ₀⁻¹ = 1 - (1 : T.carrier) / ((n + 1 : ℕ) : T.carrier) := by
      dsimp only [γ₀]; rw [inv_inv, map_sub, map_one, map_div₀, map_one, ofReal_natCast]
    refine Case1Refutation.branch1A_refute (T := T) hSingleAxis γ₀ hγ₀_gt1 fun N => ?_
    obtain ⟨M, hM, xM, ι, hnot6, hι_mono, hnotPol⟩ := hbox N
    let E_M : (Fin 4 → Fin M) → ShapeEllipseU T := fun u => E (fun i => xM i + (u i).1)
    refine ⟨M, hM, E_M, ι, ?_, ?_, hι_mono, ?_⟩
    · intro x y; dsimp only [E_M]; rw [← hH.ord]
      constructor
      · intro hxy i; exact Nat.add_le_add_left (Fin.le_def.1 (hxy i)) (xM i)
      · intro hxy i; exact Fin.le_def.2 (Nat.le_of_add_le_add_left (hxy i))
    · simpa [E_M] using hnot6
    · intro a b hab; rw [hγ₀_inv]; exact hnotPol a b hab
  · -- Branch 1B: 2-color `2^4`-boxes in `B_{M_n}`!
    push Not at h1A
    refine Case1Refutation.branch1B_refute E hH hr2 hWall1 fun n L hn => ?_
    obtain ⟨N_bad, hN_bad⟩ := h1A n hn
    let K := max N_bad L
    obtain ⟨M_R, hMR⟩ := product_ramsey_box_proved 4 K 2 (by decide)
    let M := max M_R 2
    obtain ⟨xM, hnot6⟩ := hCase1 (M - 1)
    -- 2-color `2^4`-boxes in `[M_R]^4 ⊆ [M]^4` by `HasPolarRatioGt ... (1 - 1/(n+1))`!
    let col : (Fin 4 → Fin M_R × Fin M_R) → Fin 2 := fun box =>
      if PolarContract.HasPolarRatioGt
          (E (fun i => xM i + (box i).1.1))
          (E (fun i => xM i + (box i).2.1))
          (1 - (1 : T.carrier) / ((n + 1 : ℕ) : T.carrier))
      then 1 else 0
    obtain ⟨ιR, cStar, hιR_mono, hιR_col⟩ := hMR col
    have hcStar1 : cStar = 1 := by
      by_contra hne
      have hc0 : cStar = 0 := by
        fin_cases cStar
        · rfl
        · exact absurd rfl hne
      -- Color 0 means `¬ HasPolarRatioGt` on `[N_bad]^4`, contradicting `hN_bad`!
      let ι_bad : Fin 4 → Fin N_bad → Fin M := fun i t =>
        ⟨(ιR i ⟨t.1, by have := t.2; dsimp [K]; omega⟩).1, by
          have := (ιR i ⟨t.1, by have := t.2; dsimp [K]; omega⟩).2; dsimp [M]; omega⟩
      have hι_bad_mono : ∀ i, StrictMono (ι_bad i) := fun i a b hab =>
        Fin.lt_def.2 (Fin.lt_def.1 (hιR_mono i (Fin.lt_def.2 (Fin.lt_def.1 hab))))
      obtain ⟨a, b, hab, hpol⟩ := hN_bad M (le_max_right _ _) xM ι_bad hnot6 hι_bad_mono
      have hcol := hιR_col (fun i => ⟨(a i).1, by have := (a i).2; dsimp [K]; omega⟩)
        (fun i => ⟨(b i).1, by have := (b i).2; dsimp [K]; omega⟩)
        (fun i => Fin.lt_def.2 (Fin.lt_def.1 (hab i)))
      rw [hc0] at hcol
      dsimp only [col] at hcol
      split_ifs at hcol with h
      · exact absurd hcol (by decide)
      · exact absurd hpol h
    -- Color 1 gives `HasPolarRatioGt` with `1 - 1/(n+1) ≥ 1 - 1/n` on `[L]^4`!
    let ιL : Fin 4 → Fin L → ℕ := fun i t =>
      xM i + (ιR i ⟨t.1, by have := t.2; dsimp [K]; omega⟩).1
    refine ⟨ιL, fun i a b hab =>
      Nat.add_lt_add_left (Fin.lt_def.1 (hιR_mono i (Fin.lt_def.2 (Fin.lt_def.1 hab)))) (xM i),
      fun a b hab => ?_⟩
    have hcol := hιR_col (fun i => ⟨(a i).1, by have := (a i).2; dsimp [K]; omega⟩)
      (fun i => ⟨(b i).1, by have := (b i).2; dsimp [K]; omega⟩)
      (fun i => Fin.lt_def.2 (Fin.lt_def.1 (hab i)))
    rw [hcStar1] at hcol
    dsimp only [col] at hcol
    have hpol : PolarContract.HasPolarRatioGt
        (E (fun i => ιL i (a i))) (E (fun i => ιL i (b i)))
        (1 - (1 : T.carrier) / ((n + 1 : ℕ) : T.carrier)) := by
      split_ifs at hcol with h
      · exact h
      · exact absurd hcol (by decide)
    obtain ⟨p₀, hκ1, hκ2, harea⟩ := hpol
    refine ⟨p₀, hκ1, hκ2, lt_of_le_of_lt ?_ harea⟩
    have hn_le : (1 : T.carrier) / ((n + 1 : ℕ) : T.carrier) ≤ (1 : T.carrier) / (n : T.carrier) := by
      have hn_pos : (0 : T.carrier) < (n : T.carrier) := Nat.cast_pos.2 (by omega)
      have hle : (n : T.carrier) ≤ ((n + 1 : ℕ) : T.carrier) := by exact_mod_cast Nat.le_succ n
      exact one_div_le_one_div_of_le hn_pos hle
    exact mul_le_mul_of_nonneg_right (by linarith only [hn_le]) (area_pos _).le

/-- **Corollary 5.12 (`cor:frontB` -> `C22`, Complete Case-II Refutation):**
Given Track A's `r = 1` single-axis refutation and Wall 1 refutation, there exists a finite
integer `M_exp ≥ 2` such that `¬ HasExpAreaGridEmbedding M_exp`. -/
theorem cor_5_12_case_ii_refutation_of
    (hSingleAxis : ∀ E' : (Fin 4 → ℕ) → ShapeEllipseU ultraReal,
      IsHierarchicalOrder ultraReal 1 E' → False)
    (hWall1 : ∃ M_w1 : ℕ, 2 ≤ M_w1 ∧ ∀ (T' : UltraTree) (E' : (Fin 3 → Fin M_w1) → Bool → ShapeEllipseU T'),
      IsMinimalTwoSliceHyp T' M_w1 E' → False) :
    ∃ M_exp : ℕ, 2 ≤ M_exp ∧ ¬ HasExpAreaGridEmbedding M_exp := by
  by_contra hAll
  push Not at hAll
  have hExp : ∀ M : ℕ, HasExpAreaGridEmbedding M := fun M => by
    by_cases hM : 2 ≤ M
    · exact hAll M hM
    · obtain ⟨E2, hord2, hstep2⟩ := hAll 2 le_rfl
      refine ⟨fun x => E2 (fun i => ⟨(x i).1, by have := (x i).2; omega⟩), ?_, ?_⟩
      · intro x y; rw [← hord2]
        exact ⟨fun h i => Fin.le_def.2 (Fin.le_def.1 (h i)), fun h i => Fin.le_def.2 (Fin.le_def.1 (h i))⟩
      · intro y t ht; omega
  obtain ⟨r, E, hH⟩ := thm_5_1_hier_area hExp
  by_cases hr1 : r = 1
  · subst hr1; exact hSingleAxis E hH
  · have hr2 : 2 ≤ r := by have := hH.hr1; omega
    by_cases hC2 : ∃ M₁ : ℕ, 1 ≤ M₁ ∧ ∀ x : Fin 4 → ℕ, DilatesBy (E x) (E (fun i => x i + M₁)) 6
    · obtain ⟨M₁, hM₁, hCase2⟩ := hC2
      exact thm_5_11_case2_refutation E hH.ord M₁ hM₁ hCase2
    · push Not at hC2
      have hCase1 : ∀ M : ℕ, ∃ xM : Fin 4 → ℕ, ¬ DilatesBy (E xM) (E (fun i => xM i + M)) 6 := by
        intro M
        by_cases hM0 : M = 0
        · subst hM0
          obtain ⟨xM, hxM⟩ := hC2 1 le_rfl
          refine ⟨xM, fun h0 => hxM ?_⟩
          have hsub : (E xM).toSet ⊆ (E (fun i => xM i + 1)).toSet :=
            (hH.ord _ _).1 (fun i => Nat.le_succ _)
          exact dilatesBy_mono h0 hsub le_rfl
        · exact hC2 M (by omega)
      exact thm_5_7_case1_of E hH hr2 hCase1 hSingleAxis hWall1

end EllipseOrders.Proofs

