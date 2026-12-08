module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Defs.Core
public import EllipseOrders.Defs.Projective
public import EllipseOrders.Proofs.DualQuartic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic

@[expose] public section

/-!
# Proofs of Lemmas 2.3(1) and 2.4 (`C09`, `C10`)

Self-contained proofs over `ℝ` of:
- `lem_2_3_support_linearization_proved` (`C09`): scale-free support linearization
  `|f_e(u) - q_e(u)| ≤ (16/7) η ‖f_e‖_∞` for `E₁ ⊆ E₂ ⊆ B²_ℝ` within `η ≤ 1/20` of `B²_ℝ`;
- `lem_2_4_deriv_val_proved` (`C10`): general `C²` derivative-value inequality
  `|f'(t)| ≤ √(2 M f(t))` and Case-I ellipse specialization `|f''(θ)| ≤ 10 η`,
  `|f'(θ)| ≤ √(20 η f(θ))`.
-/

namespace EllipseOrders.Proofs.Linearization

open EllipseOrders EllipseOrders.Proofs.DualQuartic

/-! ### Lemma 2.3(1): Scale-Free Support Linearization (`C09`) -/

/-- Proved `C09` (`EllipseOrders.Paper.lem_2_3_support_linearization`). -/
theorem lem_2_3_support_linearization_proved
    (e₁ e₂ : ShapeEllipse) (η M : ℝ)
    (hη0 : 0 ≤ η) (_hη : η ≤ (1 / 20 : ℝ))
    (h12 : e₁.toSet ⊆ e₂.toSet) (h2B : e₂.toSet ⊆ unitDisk2D)
    (hn1 : e₁.nearDisk η) (hn2 : e₂.nearDisk η)
    (hM : ∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 → e₂.supportFn u - e₁.supportFn u ≤ M) :
    ∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 →
      |(e₂.supportFn u - e₁.supportFn u) - linSupportDiff e₁ e₂ u| ≤ (16 / 7 : ℝ) * η * M := by
  intro u hu
  have h1B : e₁.toSet ⊆ unitDisk2D := h12.trans h2B
  have hneg : (-u.1) ^ 2 + (-u.2) ^ 2 = 1 := by linarith
  have hw1 := e₁.halfWidth_bounds_of_nearDisk h1B hn1 hu
  have hw2 := e₂.halfWidth_bounds_of_nearDisk h2B hn2 hu
  have hdiff_u_ge : 0 ≤ e₂.supportFn u - e₁.supportFn u := by
    linarith [ShapeEllipse.supportFn_mono h12 u]
  have hdiff_neg_ge : 0 ≤ e₂.supportFn (-u.1, -u.2) - e₁.supportFn (-u.1, -u.2) := by
    linarith [ShapeEllipse.supportFn_mono h12 (-u.1, -u.2)]
  have hdiff_u_le : e₂.supportFn u - e₁.supportFn u ≤ M := hM u hu
  have hdiff_neg_le : e₂.supportFn (-u.1, -u.2) - e₁.supportFn (-u.1, -u.2) ≤ M :=
    hM (-u.1, -u.2) hneg
  have hsum1 : e₁.supportFn u + e₁.supportFn (-u.1, -u.2) = 2 * e₁.halfWidth u := by
    rw [e₁.supportFn_neg]; unfold ShapeEllipse.supportFn; ring
  have hsum2 : e₂.supportFn u + e₂.supportFn (-u.1, -u.2) = 2 * e₂.halfWidth u := by
    rw [e₂.supportFn_neg]; unfold ShapeEllipse.supportFn; ring
  have hdw_ge : 0 ≤ e₂.halfWidth u - e₁.halfWidth u := by linarith
  have hdw_le : e₂.halfWidth u - e₁.halfWidth u ≤ M := by linarith
  have hM_nonneg : 0 ≤ M := by linarith
  have hfac :
      (e₂.supportFn u - e₁.supportFn u) - linSupportDiff e₁ e₂ u =
        (e₂.halfWidth u - e₁.halfWidth u) * (1 - (e₁.halfWidth u + e₂.halfWidth u) / 2) := by
    unfold ShapeEllipse.supportFn linSupportDiff
    have hsq1 := e₁.halfWidth_sq u
    have hsq2 := e₂.halfWidth_sq u
    nlinarith
  rw [hfac]
  have hmid_ge : 0 ≤ 1 - (e₁.halfWidth u + e₂.halfWidth u) / 2 := by linarith
  have hmid_le : 1 - (e₁.halfWidth u + e₂.halfWidth u) / 2 ≤ η := by linarith
  rw [abs_of_nonneg (mul_nonneg hdw_ge hmid_ge)]
  have hprod : (e₂.halfWidth u - e₁.halfWidth u) * (1 - (e₁.halfWidth u + e₂.halfWidth u) / 2) ≤
      M * η := by nlinarith
  nlinarith

/-! ### Eigenvalue / Determinant Bounds & Smooth Support Function Derivatives -/

end EllipseOrders.Proofs.Linearization

namespace EllipseOrders.ShapeEllipse

open EllipseOrders EllipseOrders.Proofs.DualQuartic

lemma det_bounds_of_nearDisk {e : ShapeEllipse} {η : ℝ}
    (hη1 : η ≤ 1) (heB : e.toSet ⊆ unitDisk2D) (hnear : e.nearDisk η) :
    (1 - η) ^ 4 ≤ e.det ∧ e.det ≤ 1 := by
  have h1m : 0 ≤ 1 - η := by linarith
  set D := Real.sqrt ((e.s11 - e.s22) ^ 2 + 4 * e.s12 ^ 2)
  have hD_nonneg : 0 ≤ D := Real.sqrt_nonneg _
  have hD_sq : D ^ 2 = (e.s11 - e.s22) ^ 2 + 4 * e.s12 ^ 2 :=
    Real.sq_sqrt (by positivity)
  by_cases hD0 : D = 0
  · have hsum0 : (e.s11 - e.s22) ^ 2 + 4 * e.s12 ^ 2 = 0 := by rw [← hD_sq, hD0]; norm_num
    have hs12 : e.s12 = 0 := by nlinarith [sq_nonneg (e.s11 - e.s22), sq_nonneg e.s12]
    have hs11 : e.s11 = e.s22 := by nlinarith [sq_nonneg (e.s11 - e.s22), sq_nonneg e.s12]
    have hw := e.halfWidth_bounds_of_nearDisk heB hnear (u := (1, 0)) (by norm_num)
    have hw_sq : (e.halfWidth (1, 0)) ^ 2 = e.s11 := by
      rw [e.halfWidth_sq]; ring
    have hdet_eq : e.det = (e.halfWidth (1, 0)) ^ 4 := by
      unfold ShapeEllipse.det
      rw [← hs11, hs12]
      calc e.s11 * e.s11 - 0 ^ 2 = e.s11 ^ 2 := by ring
        _ = ((e.halfWidth (1, 0)) ^ 2) ^ 2 := by rw [hw_sq]
        _ = (e.halfWidth (1, 0)) ^ 4 := by ring
    rw [hdet_eq]
    constructor
    · exact pow_le_pow_left₀ h1m hw.1 4
    · calc (e.halfWidth (1, 0)) ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ (by linarith) hw.2 4
        _ = 1 := by norm_num
  · have hDp : 0 < D := lt_of_le_of_ne hD_nonneg (Ne.symm hD0)
    have hv_unit : ((e.s11 - e.s22) / D) ^ 2 + (2 * e.s12 / D) ^ 2 = 1 := by
      field_simp [hD0]
      linarith
    obtain ⟨φ, hcosφ, hsinφ⟩ := exists_cos_sin_of_sq_add_sq_eq_one
      (u := ((e.s11 - e.s22) / D, 2 * e.s12 / D)) hv_unit
    set θ := φ / 2
    have h2θ : 2 * θ = φ := by dsimp only [θ]; ring
    have hcos2 : Real.cos (2 * θ) = (e.s11 - e.s22) / D := by rw [h2θ, hcosφ]
    have hsin2 : Real.sin (2 * θ) = 2 * e.s12 / D := by rw [h2θ, hsinφ]
    have hcs1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hcs2 : Real.cos θ ^ 2 - Real.sin θ ^ 2 = Real.cos (2 * θ) := by
      rw [Real.cos_two_mul]; linarith
    have h2cs : 2 * Real.cos θ * Real.sin θ = Real.sin (2 * θ) := by
      rw [Real.sin_two_mul]; ring
    have hq_max :
        e.s11 * Real.cos θ ^ 2 + 2 * e.s12 * Real.cos θ * Real.sin θ + e.s22 * Real.sin θ ^ 2 =
          (e.s11 + e.s22 + D) / 2 := by
      have hid :
          e.s11 * Real.cos θ ^ 2 + 2 * e.s12 * Real.cos θ * Real.sin θ + e.s22 * Real.sin θ ^ 2 =
            (e.s11 + e.s22) / 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
              (e.s11 - e.s22) / 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) +
              e.s12 * (2 * Real.cos θ * Real.sin θ) := by ring
      rw [hid, hcs1, hcs2, h2cs, hcos2, hsin2]
      field_simp [hD0]
      nlinarith [hD_sq]
    have hq_min :
        e.s11 * (-Real.sin θ) ^ 2 + 2 * e.s12 * (-Real.sin θ) * Real.cos θ +
            e.s22 * Real.cos θ ^ 2 =
          (e.s11 + e.s22 - D) / 2 := by
      have hid :
          e.s11 * (-Real.sin θ) ^ 2 + 2 * e.s12 * (-Real.sin θ) * Real.cos θ +
              e.s22 * Real.cos θ ^ 2 =
            (e.s11 + e.s22) / 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) -
              (e.s11 - e.s22) / 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) -
              e.s12 * (2 * Real.cos θ * Real.sin θ) := by ring
      rw [hid, hcs1, hcs2, h2cs, hcos2, hsin2]
      field_simp [hD0]
      nlinarith [hD_sq]
    have hw_max := e.halfWidth_bounds_of_nearDisk heB hnear (u := (Real.cos θ, Real.sin θ)) hcs1
    have hw_min := e.halfWidth_bounds_of_nearDisk heB hnear (u := (-Real.sin θ, Real.cos θ))
      (by linarith [hcs1])
    have hlmax : (e.s11 + e.s22 + D) / 2 = (e.halfWidth (Real.cos θ, Real.sin θ)) ^ 2 := by
      rw [e.halfWidth_sq, hq_max]
    have hlmin : (e.s11 + e.s22 - D) / 2 = (e.halfWidth (-Real.sin θ, Real.cos θ)) ^ 2 := by
      rw [e.halfWidth_sq, hq_min]
    have hdet_prod : e.det = ((e.s11 + e.s22 + D) / 2) * ((e.s11 + e.s22 - D) / 2) := by
      unfold ShapeEllipse.det
      nlinarith [hD_sq]
    rw [hdet_prod, hlmax, hlmin]
    have hsq1_lo : (1 - η) ^ 2 ≤ (e.halfWidth (Real.cos θ, Real.sin θ)) ^ 2 :=
      pow_le_pow_left₀ h1m hw_max.1 2
    have hsq1_hi : (e.halfWidth (Real.cos θ, Real.sin θ)) ^ 2 ≤ 1 := by
      calc (e.halfWidth (Real.cos θ, Real.sin θ)) ^ 2 ≤ 1 ^ 2 :=
            pow_le_pow_left₀ (by linarith [hw_max.1]) hw_max.2 2
        _ = 1 := one_pow 2
    have hsq2_lo : (1 - η) ^ 2 ≤ (e.halfWidth (-Real.sin θ, Real.cos θ)) ^ 2 :=
      pow_le_pow_left₀ h1m hw_min.1 2
    have hsq2_hi : (e.halfWidth (-Real.sin θ, Real.cos θ)) ^ 2 ≤ 1 := by
      calc (e.halfWidth (-Real.sin θ, Real.cos θ)) ^ 2 ≤ 1 ^ 2 :=
            pow_le_pow_left₀ (by linarith [hw_min.1]) hw_min.2 2
        _ = 1 := one_pow 2
    constructor
    · have : (1 - η) ^ 4 = (1 - η) ^ 2 * (1 - η) ^ 2 := by ring
      rw [this]
      exact mul_le_mul hsq1_lo hsq2_lo (sq_nonneg _) (sq_nonneg _)
    · calc (e.halfWidth (Real.cos θ, Real.sin θ)) ^ 2 *
              (e.halfWidth (-Real.sin θ, Real.cos θ)) ^ 2
          ≤ 1 * 1 := mul_le_mul hsq1_hi hsq2_hi (sq_nonneg _) zero_le_one
        _ = 1 := one_mul 1

/-- Quadratic form `q_e(θ) = u(θ)ᵀ Σ u(θ)` along the unit circle. -/
noncomputable def quadTheta (e : ShapeEllipse) (θ : ℝ) : ℝ :=
  e.s11 * Real.cos θ ^ 2 + 2 * e.s12 * Real.cos θ * Real.sin θ + e.s22 * Real.sin θ ^ 2

lemma quadTheta_pos (e : ShapeEllipse) (θ : ℝ) : 0 < e.quadTheta θ := by
  have hu : (Real.cos θ, Real.sin θ).1 ^ 2 + (Real.cos θ, Real.sin θ).2 ^ 2 ≠ 0 := by
    simp only; rw [Real.cos_sq_add_sin_sq]; norm_num
  exact e.quad_pos hu

lemma hasDerivAt_quadTheta (e : ShapeEllipse) (θ : ℝ) :
    HasDerivAt e.quadTheta
      (2 * (e.s22 - e.s11) * Real.cos θ * Real.sin θ +
        2 * e.s12 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) θ := by
  unfold ShapeEllipse.quadTheta
  have hc := Real.hasDerivAt_cos θ
  have hs := Real.hasDerivAt_sin θ
  have h1 : HasDerivAt (fun t => e.s11 * Real.cos t ^ 2)
      (e.s11 * (2 * Real.cos θ ^ 1 * (-Real.sin θ))) θ :=
    (hc.pow 2).const_mul e.s11
  have h2 : HasDerivAt (fun t => 2 * e.s12 * Real.cos t * Real.sin t)
      (2 * e.s12 * (-Real.sin θ) * Real.sin θ + 2 * e.s12 * Real.cos θ * Real.cos θ) θ :=
    ((hc.const_mul (2 * e.s12)).mul hs)
  have h3 : HasDerivAt (fun t => e.s22 * Real.sin t ^ 2)
      (e.s22 * (2 * Real.sin θ ^ 1 * Real.cos θ)) θ :=
    (hs.pow 2).const_mul e.s22
  convert (h1.fun_add h2).fun_add h3 using 1
  ring

lemma hasDerivAt_quadTheta_deriv (e : ShapeEllipse) (θ : ℝ) :
    HasDerivAt
      (fun t => 2 * (e.s22 - e.s11) * Real.cos t * Real.sin t +
        2 * e.s12 * (Real.cos t ^ 2 - Real.sin t ^ 2))
      (2 * (e.s22 - e.s11) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) -
        8 * e.s12 * Real.cos θ * Real.sin θ) θ := by
  have hc := Real.hasDerivAt_cos θ
  have hs := Real.hasDerivAt_sin θ
  have h1 := ((hc.const_mul (2 * (e.s22 - e.s11))).mul hs)
  have h2 := ((hc.pow 2).fun_sub (hs.pow 2)).const_mul (2 * e.s12)
  convert h1.fun_add h2 using 1
  ring

lemma hasDerivAt_supportTheta (e : ShapeEllipse) (θ : ℝ) :
    HasDerivAt (fun t => e.supportFn (Real.cos t, Real.sin t))
      (-e.cx * Real.sin θ + e.cy * Real.cos θ +
        (2 * (e.s22 - e.s11) * Real.cos θ * Real.sin θ +
          2 * e.s12 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) /
          (2 * Real.sqrt (e.quadTheta θ))) θ := by
  have hq := e.hasDerivAt_quadTheta θ
  have hqne : e.quadTheta θ ≠ 0 := ne_of_gt (e.quadTheta_pos θ)
  have hw : HasDerivAt (fun t => Real.sqrt (e.quadTheta t))
      ((2 * (e.s22 - e.s11) * Real.cos θ * Real.sin θ +
        2 * e.s12 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) /
        (2 * Real.sqrt (e.quadTheta θ))) θ :=
    hq.sqrt hqne
  have hcx := (Real.hasDerivAt_cos θ).const_mul e.cx
  have hcy := (Real.hasDerivAt_sin θ).const_mul e.cy
  have hsum : HasDerivAt (fun t => e.cx * Real.cos t + e.cy * Real.sin t + Real.sqrt (e.quadTheta t))
      (e.cx * (-Real.sin θ) + e.cy * Real.cos θ +
        (2 * (e.s22 - e.s11) * Real.cos θ * Real.sin θ +
          2 * e.s12 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) /
          (2 * Real.sqrt (e.quadTheta θ))) θ :=
    (hcx.fun_add hcy).fun_add hw
  have hfun : (fun t => e.supportFn (Real.cos t, Real.sin t)) =
      fun t => e.cx * Real.cos t + e.cy * Real.sin t + Real.sqrt (e.quadTheta t) := rfl
  rw [hfun]
  convert hsum using 1
  ring

lemma deriv_supportTheta (e : ShapeEllipse) (θ : ℝ) :
    deriv (fun t => e.supportFn (Real.cos t, Real.sin t)) θ =
      -e.cx * Real.sin θ + e.cy * Real.cos θ +
        (2 * (e.s22 - e.s11) * Real.cos θ * Real.sin θ +
          2 * e.s12 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) /
          (2 * Real.sqrt (e.quadTheta θ)) :=
  (e.hasDerivAt_supportTheta θ).deriv

lemma deriv2_supportTheta (e : ShapeEllipse) (θ : ℝ) :
    deriv (deriv (fun t => e.supportFn (Real.cos t, Real.sin t))) θ =
      e.det / (e.halfWidth (Real.cos θ, Real.sin θ)) ^ 3 -
        e.supportFn (Real.cos θ, Real.sin θ) := by
  have heq_fn : deriv (fun t => e.supportFn (Real.cos t, Real.sin t)) =
      fun t => -e.cx * Real.sin t + e.cy * Real.cos t +
        (2 * (e.s22 - e.s11) * Real.cos t * Real.sin t +
          2 * e.s12 * (Real.cos t ^ 2 - Real.sin t ^ 2)) /
          (2 * Real.sqrt (e.quadTheta t)) := by
    funext t
    exact e.deriv_supportTheta t
  rw [heq_fn]
  set q := e.quadTheta θ
  set qp := 2 * (e.s22 - e.s11) * Real.cos θ * Real.sin θ +
      2 * e.s12 * (Real.cos θ ^ 2 - Real.sin θ ^ 2)
  set qpp := 2 * (e.s22 - e.s11) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) -
      8 * e.s12 * Real.cos θ * Real.sin θ
  have hq_pos : 0 < q := e.quadTheta_pos θ
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hw_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hw_ne : Real.sqrt q ≠ 0 := ne_of_gt hw_pos
  have hw_sq : Real.sqrt q ^ 2 = q := Real.sq_sqrt (le_of_lt hq_pos)
  have h1 : HasDerivAt (fun t => -e.cx * Real.sin t) (-e.cx * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul (-e.cx)
  have h2 : HasDerivAt (fun t => e.cy * Real.cos t) (e.cy * (-Real.sin θ)) θ :=
    (Real.hasDerivAt_cos θ).const_mul e.cy
  have hnum := e.hasDerivAt_quadTheta_deriv θ
  have hden : HasDerivAt (fun t => 2 * Real.sqrt (e.quadTheta t))
      (2 * (qp / (2 * Real.sqrt q))) θ :=
    ((e.hasDerivAt_quadTheta θ).sqrt hq_ne).const_mul 2
  have hdiv : HasDerivAt
      (fun t => (2 * (e.s22 - e.s11) * Real.cos t * Real.sin t +
        2 * e.s12 * (Real.cos t ^ 2 - Real.sin t ^ 2)) /
        (2 * Real.sqrt (e.quadTheta t)))
      ((qpp * (2 * Real.sqrt q) - qp * (2 * (qp / (2 * Real.sqrt q)))) /
        (2 * Real.sqrt q) ^ 2) θ :=
    hnum.div hden (by positivity)
  have htot := (h1.fun_add h2).fun_add hdiv
  rw [htot.deriv]
  change -e.cx * Real.cos θ + e.cy * (-Real.sin θ) +
      (qpp * (2 * Real.sqrt q) - qp * (2 * (qp / (2 * Real.sqrt q)))) /
        (2 * Real.sqrt q) ^ 2 =
    e.det / (Real.sqrt q) ^ 3 - (e.cx * Real.cos θ + e.cy * Real.sin θ + Real.sqrt q)
  have hcurv : 4 * q ^ 2 + 2 * qpp * q - qp ^ 2 = 4 * e.det := by
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hpoly :
        4 * q ^ 2 + 2 * qpp * q - qp ^ 2 =
          4 * e.det * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 := by
      dsimp only [q, qp, qpp, ShapeEllipse.quadTheta, ShapeEllipse.det]
      ring
    rw [hpoly, hcs, one_pow, mul_one]
  field_simp [hw_ne]
  have hsq3 : Real.sqrt q ^ 3 = q * Real.sqrt q := by
    calc Real.sqrt q ^ 3 = Real.sqrt q ^ 2 * Real.sqrt q := by ring
      _ = q * Real.sqrt q := by rw [hw_sq]
  have hmul_self : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt (le_of_lt hq_pos)
  rw [hsq3, hw_sq]
  linear_combination hcurv + 4 * q * hmul_self

lemma contDiff_supportTheta (e : ShapeEllipse) :
    ContDiff ℝ 2 (fun θ => e.supportFn (Real.cos θ, Real.sin θ)) := by
  have hq : ContDiff ℝ 2 e.quadTheta := by
    unfold ShapeEllipse.quadTheta
    fun_prop
  have hw : ContDiff ℝ 2 (fun θ => Real.sqrt (e.quadTheta θ)) :=
    hq.sqrt (fun θ => ne_of_gt (e.quadTheta_pos θ))
  unfold ShapeEllipse.supportFn ShapeEllipse.halfWidth
  change ContDiff ℝ 2 (fun θ => e.cx * Real.cos θ + e.cy * Real.sin θ + Real.sqrt (e.quadTheta θ))
  exact ((contDiff_const.mul Real.contDiff_cos).add (contDiff_const.mul Real.contDiff_sin)).add hw

end EllipseOrders.ShapeEllipse

namespace EllipseOrders.Proofs.Linearization

/-! ### Lemma 2.4: Derivative–Value Inequality (`C10`) -/

private lemma deriv_val_general (f : ℝ → ℝ) (M : ℝ) (hM : 0 < M)
    (hf : ContDiff ℝ 2 f) (hf0 : ∀ t, 0 ≤ f t) (hf2 : ∀ t, |deriv (deriv f) t| ≤ M) :
    ∀ t, |deriv f t| ≤ Real.sqrt (2 * M * f t) := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h1 : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2
  have hdf_diff : Differentiable ℝ (deriv f) := h1.differentiable (by norm_num)
  intro t
  set g : ℝ → ℝ := fun x => f (t + x) - f t - deriv f t * x - (M / 2) * x ^ 2
  have hg_hasDeriv : ∀ x, HasDerivAt g (deriv f (t + x) - deriv f t - M * x) x := by
    intro x
    have htx : HasDerivAt (fun y : ℝ => t + y) 1 x := (hasDerivAt_id x).const_add t
    have hf_comp : HasDerivAt (fun y => f (t + y)) (deriv f (t + x)) x := by
      have h := (hf_diff (t + x)).hasDerivAt.comp x htx
      simpa [Function.comp_def, mul_one] using h
    have hlin : HasDerivAt (fun y => deriv f t * y) (deriv f t) x := by
      simpa [mul_one] using (hasDerivAt_id x).const_mul (deriv f t)
    have hquad : HasDerivAt (fun y => (M / 2) * y ^ 2) (M * x) x := by
      convert ((hasDerivAt_pow 2 x).const_mul (M / 2)) using 1
      ring
    have htot := ((hf_comp.fun_sub (hasDerivAt_const x (f t))).fun_sub hlin).fun_sub hquad
    convert htot using 1
    ring
  have hg_diff : Differentiable ℝ g := fun x => (hg_hasDeriv x).differentiableAt
  have hg_deriv : ∀ x, deriv g x = deriv f (t + x) - deriv f t - M * x :=
    fun x => (hg_hasDeriv x).deriv
  have hdg_hasDeriv : ∀ x, HasDerivAt (deriv g) (deriv (deriv f) (t + x) - M) x := by
    intro x
    have hfun : deriv g = fun y => deriv f (t + y) - deriv f t - M * y := funext hg_deriv
    rw [hfun]
    have htx : HasDerivAt (fun y : ℝ => t + y) 1 x := (hasDerivAt_id x).const_add t
    have hdf_comp : HasDerivAt (fun y => deriv f (t + y)) (deriv (deriv f) (t + x)) x := by
      have h := (hdf_diff (t + x)).hasDerivAt.comp x htx
      simpa [Function.comp_def, mul_one] using h
    have hlin : HasDerivAt (fun y => M * y) M x := by
      simpa [mul_one] using (hasDerivAt_id x).const_mul M
    have htot := (hdf_comp.fun_sub (hasDerivAt_const x (deriv f t))).fun_sub hlin
    convert htot using 1
    ring
  have hdg_diff : Differentiable ℝ (deriv g) := fun x => (hdg_hasDeriv x).differentiableAt
  have hdg_anti : ∀ a b : ℝ, a ≤ b → deriv g b ≤ deriv g a := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope (deriv g) hlt
        hdg_diff.continuous.continuousOn hdg_diff.differentiableOn
      have hle : deriv (deriv g) c ≤ 0 := by
        rw [(hdg_hasDeriv c).deriv]
        have := (abs_le.mp (hf2 (t + c))).2
        linarith
      have hdiv : (deriv g b - deriv g a) / (b - a) ≤ 0 := by linarith
      have hsub : deriv g b - deriv g a ≤ 0 := by
        have hpos : 0 < b - a := by linarith
        have := mul_nonpos_of_nonpos_of_nonneg hdiv (le_of_lt hpos)
        rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
      linarith
  have hdg0 : deriv g 0 = 0 := by rw [hg_deriv]; simp
  have hg0 : g 0 = 0 := by simp [g]
  have hg_nonpos : ∀ s : ℝ, g s ≤ 0 := by
    intro s
    rcases lt_trichotomy s 0 with hlt | rfl | hgt
    · obtain ⟨c, ⟨_, hc_lt⟩, hc⟩ := exists_deriv_eq_slope g hlt
        hg_diff.continuous.continuousOn hg_diff.differentiableOn
      have hge : 0 ≤ deriv g c := by
        have := hdg_anti c 0 (le_of_lt hc_lt); linarith
      have hdiv : 0 ≤ (g 0 - g s) / (0 - s) := by linarith
      have hpos : 0 < 0 - s := by linarith
      have hmul := mul_nonneg hdiv (le_of_lt hpos)
      rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul
      linarith
    · linarith
    · obtain ⟨c, ⟨hc_gt, _⟩, hc⟩ := exists_deriv_eq_slope g hgt
        hg_diff.continuous.continuousOn hg_diff.differentiableOn
      have hle : deriv g c ≤ 0 := by
        have := hdg_anti 0 c (le_of_lt hc_gt); linarith
      have hdiv : (g s - g 0) / (s - 0) ≤ 0 := by linarith
      have hpos : 0 < s - 0 := by linarith
      have hmul := mul_nonpos_of_nonpos_of_nonneg hdiv (le_of_lt hpos)
      rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul
      linarith
  set s := -deriv f t / M
  have hgs := hg_nonpos s
  have hfs := hf0 (t + s)
  have hMne : M ≠ 0 := ne_of_gt hM
  have hsq : (deriv f t) ^ 2 ≤ 2 * M * f t := by
    dsimp only [g, s] at hgs
    have hid : f t + deriv f t * (-deriv f t / M) + M / 2 * (-deriv f t / M) ^ 2 =
        f t - (deriv f t) ^ 2 / (2 * M) := by
      field_simp [hMne]; ring
    have h1 : (deriv f t) ^ 2 / (2 * M) ≤ f t := by linarith
    have h2 : (deriv f t) ^ 2 ≤ f t * (2 * M) := (div_le_iff₀ (by linarith : 0 < 2 * M)).mp h1
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs] at hsqrt

/-- Proved `C10` (`EllipseOrders.Paper.lem_2_4_deriv_val`). -/
theorem lem_2_4_deriv_val_proved :
    (∀ (f : ℝ → ℝ) (M : ℝ), 0 < M → ContDiff ℝ 2 f → (∀ t, 0 ≤ f t) →
      (∀ t, |deriv (deriv f) t| ≤ M) →
      ∀ t, |deriv f t| ≤ Real.sqrt (2 * M * f t)) ∧
    (∀ (e₁ e₂ : ShapeEllipse) (η : ℝ),
      0 ≤ η → η ≤ (1 / 20 : ℝ) →
      e₁.toSet ⊆ e₂.toSet → e₂.toSet ⊆ unitDisk2D →
      e₁.nearDisk η → e₂.nearDisk η →
      let f : ℝ → ℝ := fun θ =>
        e₂.supportFn (Real.cos θ, Real.sin θ) - e₁.supportFn (Real.cos θ, Real.sin θ)
      ∀ θ : ℝ, |deriv (deriv f) θ| ≤ 10 * η ∧ |deriv f θ| ≤ Real.sqrt (20 * η * f θ)) := by
  refine ⟨deriv_val_general, ?_⟩
  intro e₁ e₂ η hη0 hη h12 h2B hn1 hn2 f
  have h1B : e₁.toSet ⊆ unitDisk2D := h12.trans h2B
  have hR_bound : ∀ (e : ShapeEllipse), e.toSet ⊆ unitDisk2D → e.nearDisk η → ∀ θ : ℝ,
      1 - 4 * η ≤ e.det / (e.halfWidth (Real.cos θ, Real.sin θ)) ^ 3 ∧
        e.det / (e.halfWidth (Real.cos θ, Real.sin θ)) ^ 3 ≤ 1 + 4 * η := by
    intro e heB hne θ
    have hdet := e.det_bounds_of_nearDisk (by linarith) heB hne
    have hw := e.halfWidth_bounds_of_nearDisk heB hne (u := (Real.cos θ, Real.sin θ))
      (Real.cos_sq_add_sin_sq θ)
    have h1m : 0 < 1 - η := by linarith
    have hw_pos : 0 < e.halfWidth (Real.cos θ, Real.sin θ) := by linarith
    have hw3_lo : (1 - η) ^ 3 ≤ (e.halfWidth (Real.cos θ, Real.sin θ)) ^ 3 :=
      pow_le_pow_left₀ (le_of_lt h1m) hw.1 3
    have hw3_hi : (e.halfWidth (Real.cos θ, Real.sin θ)) ^ 3 ≤ 1 := by
      calc (e.halfWidth (Real.cos θ, Real.sin θ)) ^ 3 ≤ 1 ^ 3 :=
            pow_le_pow_left₀ (le_of_lt hw_pos) hw.2 3
        _ = 1 := by norm_num
    constructor
    · have h1 : (1 - η) ^ 4 ≤ e.det / (e.halfWidth (Real.cos θ, Real.sin θ)) ^ 3 := by
        rw [le_div_iff₀ (pow_pos hw_pos 3)]
        nlinarith [hdet.1, hw3_hi, pow_nonneg (le_of_lt h1m) 4]
      have hpoly : 1 - 4 * η ≤ (1 - η) ^ 4 := by
        have : (1 - η) ^ 4 - (1 - 4 * η) = η ^ 2 * (6 - 4 * η + η ^ 2) := by ring
        nlinarith [sq_nonneg η]
      linarith
    · rw [div_le_iff₀ (pow_pos hw_pos 3)]
      have hpoly : 1 ≤ (1 + 4 * η) * (1 - η) ^ 3 := by
        have : (1 + 4 * η) * (1 - η) ^ 3 - 1 = η * (1 - 9 * η + 11 * η ^ 2 - 4 * η ^ 3) := by ring
        have hinner : 0 ≤ 1 - 9 * η + 11 * η ^ 2 - 4 * η ^ 3 := by
          nlinarith [sq_nonneg η]
        nlinarith
      nlinarith [hdet.2, hw3_lo]
  have hf_cont : ContDiff ℝ 2 f :=
    e₂.contDiff_supportTheta.sub e₁.contDiff_supportTheta
  have hf_nonneg : ∀ θ : ℝ, 0 ≤ f θ := fun θ => by
    dsimp only [f]; linarith [ShapeEllipse.supportFn_mono h12 (Real.cos θ, Real.sin θ)]
  have hf_le_η : ∀ θ : ℝ, f θ ≤ η := fun θ => by
    dsimp only [f]
    have h2 := e₂.supportFn_le_one_of_subset_unitDisk h2B (u := (Real.cos θ, Real.sin θ))
      (Real.cos_sq_add_sin_sq θ)
    have h1 := e₁.supportFn_ge_one_sub_of_nearDisk hn1 (u := (Real.cos θ, Real.sin θ))
      (Real.cos_sq_add_sin_sq θ)
    linarith
  have hf_deriv2_eq : ∀ θ : ℝ,
      deriv (deriv f) θ =
        (e₂.det / (e₂.halfWidth (Real.cos θ, Real.sin θ)) ^ 3 -
          e₁.det / (e₁.halfWidth (Real.cos θ, Real.sin θ)) ^ 3) - f θ := by
    intro θ
    have hdf : deriv f =
        fun t => deriv (fun s => e₂.supportFn (Real.cos s, Real.sin s)) t -
          deriv (fun s => e₁.supportFn (Real.cos s, Real.sin s)) t := by
      funext t
      have hsub := (e₂.hasDerivAt_supportTheta t).fun_sub (e₁.hasDerivAt_supportTheta t)
      rw [hsub.deriv, e₂.deriv_supportTheta t, e₁.deriv_supportTheta t]
    rw [hdf]
    have hd2 : DifferentiableAt ℝ (deriv (fun s => e₂.supportFn (Real.cos s, Real.sin s))) θ :=
      (((contDiff_succ_iff_deriv (n := 1)).mp e₂.contDiff_supportTheta).2.2.differentiable
        (by norm_num)) θ
    have hd1 : DifferentiableAt ℝ (deriv (fun s => e₁.supportFn (Real.cos s, Real.sin s))) θ :=
      (((contDiff_succ_iff_deriv (n := 1)).mp e₁.contDiff_supportTheta).2.2.differentiable
        (by norm_num)) θ
    rw [deriv_fun_sub hd2 hd1, e₂.deriv2_supportTheta θ, e₁.deriv2_supportTheta θ]
    dsimp only [f]
    ring
  have hf2_bound : ∀ θ : ℝ, |deriv (deriv f) θ| ≤ 10 * η := by
    intro θ
    rw [hf_deriv2_eq θ]
    have hR1 := hR_bound e₁ h1B hn1 θ
    have hR2 := hR_bound e₂ h2B hn2 θ
    have hft0 := hf_nonneg θ
    have hftη := hf_le_η θ
    rw [abs_le]
    constructor <;> linarith
  intro θ
  refine ⟨hf2_bound θ, ?_⟩
  by_cases hη_zero : η = 0
  · subst hη_zero
    have hf0_eq : f = fun _ => 0 := by
      funext t
      have h1 := hf_nonneg t
      have h2 := hf_le_η t
      linarith
    rw [hf0_eq]
    simp
  · have hη_pos : 0 < η := lt_of_le_of_ne hη0 (Ne.symm hη_zero)
    have hgen := deriv_val_general f (10 * η) (by linarith) hf_cont hf_nonneg hf2_bound θ
    have heq : 2 * (10 * η) * f θ = 20 * η * f θ := by ring
    rwa [heq] at hgen

end EllipseOrders.Proofs.Linearization
