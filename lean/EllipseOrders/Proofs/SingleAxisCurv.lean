module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.SingleAxisWedges
public import EllipseOrders.Proofs.QuadSandwich

@[expose] public section

noncomputable section

/-!
# Section 3.1 Curvature & Osculation Lemmas (`lem:osc_equiv`, `lem:A2_identity(1)`, `lem:outer_curv`, `lem:2basin`, `lem:chord_basin`)

Provides the complete geometric foundation for `SingleAxisReduction.lean` (Interface #3):
1. `nearDisk_of_area_pinch`: area-pinched sub-ellipse of `unitDisk T` is infinitesimally `nearDisk`;
2. `curvRadius_rotate` & `curvRadius_principal_eq`: rotation covariance and exact principal-axis
   formula `R_e(α) = a² b² / (a² cos²(α - ψ) + b² sin²(α - ψ))^(3/2)`;
3. `supportDeriv2_le_of_isMinOn`: second-derivative test at an interior minimizer of `h_{e₂} - h_{e₁}`;
4. `lem_3_1_osc_equiv`: outer osculation (`R_{E_+}(θ_+) = 1 + o(1)`) implies inner osculation
   (`a' ∈ m_K`, `(a')²/b' = 1 + o(1)`, `R_{E_0'}(θ_+') = 1 + o(1)`) under `T₁ : E_+ ↦ B²_T`;
5. `lem_3_2_curv_pinch`: for `E ⊆ B²_T` with `a ∈ m_K`, `R_E(θ_+) = 1 + o(1)` iff
   `a²/b = 1 + o(1) ∧ w_E(θ_+)/b = 1 + o(1)`;
6. `lem_3_3_outer_curv`: exact outer curvature quadratic lower bound when `R_{E_+}(θ_+) ≥ 1 + δ₀`;
7. `lem_3_5_two_basin`: global two-basin inner quadratic bound for singleton shadow with `R_{E_-}(θ_+) ≤ 1 - 2 δ₀`;
8. `lem_3_6_chord_basin`: single-basin inner quadratic bound for general chord shadow.
-/

namespace EllipseOrders

open Filter UltraTree ShapeEllipseU

private lemma abs_sub_sin_real (φ : ℝ) : |φ - Real.sin φ| ≤ |φ| ^ 3 := by
  by_cases hφ0 : 0 ≤ φ
  · rw [abs_of_nonneg hφ0]
    have h1 : Real.sin φ ≤ φ := Real.sin_le hφ0
    have h2 : φ - φ ^ 3 / 6 ≤ Real.sin φ := by
      by_cases hp : φ = 0
      · subst hp; simp
      · exact (Real.sin_gt_sub_cube (lt_of_le_of_ne hφ0 (Ne.symm hp))).le
    rw [abs_of_nonneg (by linarith)]
    nlinarith [pow_nonneg hφ0 3]
  · push Not at hφ0
    have hpos : 0 < -φ := by linarith
    have h1 : Real.sin (-φ) ≤ -φ := Real.sin_le hpos.le
    have h2 : -φ - (-φ) ^ 3 / 6 ≤ Real.sin (-φ) := (Real.sin_gt_sub_cube hpos).le
    rw [Real.sin_neg] at h1 h2
    rw [abs_of_neg hφ0, abs_of_nonpos (by linarith)]
    nlinarith [pow_nonneg hpos.le 3]

private lemma abs_sub_sinU_le : (T : UltraTree) → ∀ φ : T.carrier,
    |φ - sinU T φ| ≤ |φ| ^ 3
  | .real, φ => abs_sub_sin_real φ
  | .ultra F U, φ => by
      obtain ⟨fφ, rfl⟩ := exists_mkU φ
      simp only [sinU, lift1_ultra, mkU_sub, mkU_abs, mkU_pow, mkU_le_iff]
      exact Filter.Eventually.of_forall fun n => abs_sub_sinU_le (F n) (fφ n)

private lemma abs_cosU_sub_le (T : UltraTree) (a b : T.carrier) :
    |cosU T a - cosU T b| ≤ |a - b| := by
  have hid : cosU T a - cosU T b = -2 * sinU T ((a + b) / 2) * sinU T ((a - b) / 2) := by
    have h1 := cosU_add T ((a + b) / 2) ((a - b) / 2)
    have h2 := cosU_sub T ((a + b) / 2) ((a - b) / 2)
    rw [show (a + b) / 2 + (a - b) / 2 = a by ring] at h1
    rw [show (a + b) / 2 - (a - b) / 2 = b by ring] at h2
    linarith
  have h2pos : (0 : T.carrier) < 2 := by norm_num
  rw [hid, abs_mul, abs_mul, abs_neg, abs_of_pos h2pos]
  have hs1 : |sinU T ((a + b) / 2)| ≤ 1 := by
    nlinarith [cosU_sq_add_sinU_sq T ((a + b) / 2), sq_abs (sinU T ((a + b) / 2))]
  have hs2 := abs_sinU_le T ((a - b) / 2)
  rw [abs_div, abs_of_pos h2pos] at hs2
  have hm := mul_le_mul hs1 hs2 (abs_nonneg _) zero_le_one
  linarith only [hm, abs_nonneg (a - b)]

private lemma abs_sinU_sub_le (T : UltraTree) (a b : T.carrier) :
    |sinU T a - sinU T b| ≤ |a - b| := by
  have hid : sinU T a - sinU T b = 2 * cosU T ((a + b) / 2) * sinU T ((a - b) / 2) := by
    have h1 := sinU_add T ((a + b) / 2) ((a - b) / 2)
    have h2 := sinU_sub T ((a + b) / 2) ((a - b) / 2)
    rw [show (a + b) / 2 + (a - b) / 2 = a by ring] at h1
    rw [show (a + b) / 2 - (a - b) / 2 = b by ring] at h2
    linarith
  have h2pos : (0 : T.carrier) < 2 := by norm_num
  rw [hid, abs_mul, abs_mul, abs_of_pos h2pos]
  have hc1 : |cosU T ((a + b) / 2)| ≤ 1 := by
    nlinarith [cosU_sq_add_sinU_sq T ((a + b) / 2), sq_abs (cosU T ((a + b) / 2))]
  have hs2 := abs_sinU_le T ((a - b) / 2)
  rw [abs_div, abs_of_pos h2pos] at hs2
  have hm := mul_le_mul hc1 hs2 (abs_nonneg _) zero_le_one
  linarith only [hm, abs_nonneg (a - b)]

private lemma quadForm_rotate {T : UltraTree} (e : ShapeEllipseU T) (α φ : T.carrier) :
    (e.rotate α).quadForm (cosU T φ, sinU T φ) = e.quadForm (cosU T (φ - α), sinU T (φ - α)) := by
  dsimp only [rotate, affineMap, quadForm]; rw [cosU_sub, sinU_sub]; ring

private lemma halfWidth_rotate {T : UltraTree} (e : ShapeEllipseU T) (α φ : T.carrier) :
    (e.rotate α).halfWidth (cosU T φ, sinU T φ) = e.halfWidth (cosU T (φ - α), sinU T (φ - α)) := by
  dsimp only [halfWidth]; rw [quadForm_rotate]

private lemma supportDeriv1_rotate {T : UltraTree} (e : ShapeEllipseU T) (α φ : T.carrier) :
    (e.rotate α).supportDeriv1 φ = e.supportDeriv1 (φ - α) := by
  have hrot : e.rotate α = rotNP e (-α) := by dsimp only [rotNP]; rw [neg_neg]
  rw [hrot, rotNP_supportDeriv1, ← sub_eq_add_neg]

/-! ### Part 1: Area-Pinching Near-Disk, Curvature Formulas, & 2nd-Derivative Test -/

/-- Any sub-ellipse `e ⊆ unitDisk2DU T` satisfies `e.aMax ≤ 1` and `e.supportFn u ≤ 1` for all unit `u`. -/
lemma aMax_le_one_of_subset_unitDisk {T : UltraTree} {e : ShapeEllipseU T}
    (heB : e.toSet ⊆ unitDisk2DU T) :
    e.aMax ≤ 1 ∧ ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 → e.supportFn u ≤ 1 := by
  have hsup : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 → e.supportFn u ≤ 1 := fun u hu => by
    have h := (subset_iff_supportFn_le T e (unitDisk T)).mp (by rwa [unitDisk_toSet]) u
    simpa [unitDisk, supportFn, halfWidth, quadForm, hu, sqrtU_one] using h
  refine ⟨?_, hsup⟩
  obtain ⟨ψ, hmax, _⟩ := exists_principal_angle e
  have h1 := hsup (cosU T ψ, sinU T ψ) (cosU_sq_add_sinU_sq T ψ)
  have h2 := hsup (-cosU T ψ, -sinU T ψ) (by linarith [cosU_sq_add_sinU_sq T ψ, neg_sq (cosU T ψ), neg_sq (sinU T ψ)])
  have hneg : e.halfWidth (-cosU T ψ, -sinU T ψ) = e.halfWidth (cosU T ψ, sinU T ψ) := by
    simp only [halfWidth, quadForm]; congr 1; ring
  have hsum : e.supportFn (cosU T ψ, sinU T ψ) + e.supportFn (-cosU T ψ, -sinU T ψ) = 2 * e.aMax := by
    dsimp only [supportFn]; rw [hneg, hmax]; ring
  linarith

/-- Area-pinching → near-disk: if `e ⊆ unitDisk2DU T` and `IsInfinitesimal ((unitDisk T).area / e.area - 1)`,
then `e.nearDisk (2 * (1 - sqrtU T e.det))` with `0 ≤ 2 * (1 - sqrtU T e.det)` and infinitesimal! -/
lemma nearDisk_of_area_pinch {T : UltraTree} {e : ShapeEllipseU T}
    (heB : e.toSet ⊆ unitDisk2DU T)
    (hpinch : IsInfinitesimal ((unitDisk T).area / e.area - 1)) :
    0 ≤ 2 * (1 - sqrtU T e.det) ∧
    IsInfinitesimal (2 * (1 - sqrtU T e.det)) ∧
    e.nearDisk (2 * (1 - sqrtU T e.det)) := by
  have ⟨haMax_le, hsup_le1⟩ := aMax_le_one_of_subset_unitDisk heB
  have haMin_pos : 0 < e.aMin := aMin_pos T e
  have haMax_pos : 0 < e.aMax := aMax_pos T e
  have haMin_le : e.aMin ≤ e.aMax := aMin_le_aMax T e
  have hprod : e.aMin * e.aMax = sqrtU T e.det := aMin_mul_aMax T e
  have hsd_le1 : sqrtU T e.det ≤ 1 := by rw [← hprod]; nlinarith only [haMin_le, haMax_le, haMin_pos]
  have hsd_pos : 0 < sqrtU T e.det := sqrtU_pos T e.det_pos
  have h1m_nn : 0 ≤ 1 - sqrtU T e.det := by linarith
  have harea_rat : (unitDisk T).area / e.area = 1 / sqrtU T e.det := by
    have hu : (unitDisk T).area = piU T := by
      simp [ShapeEllipseU.area, unitDisk, ShapeEllipseU.det, sqrtU_one]
    have hpi_pos : 0 < piU T := by
      have : ofReal T 0 < ofReal T Real.pi := (ofReal_lt_iff T).2 Real.pi_pos
      simpa [piU, map_zero] using this
    rw [hu]; dsimp only [ShapeEllipseU.area]; field_simp [hpi_pos.ne', hsd_pos.ne']
  have h1m_inf : IsInfinitesimal (1 - sqrtU T e.det) := by
    have heq : 1 - sqrtU T e.det = ((unitDisk T).area / e.area - 1) * sqrtU T e.det := by
      rw [harea_rat]; field_simp [hsd_pos.ne']
    rw [heq]
    exact IsInfinitesimal.mul_finite hpinch ⟨1, by rw [abs_of_pos hsd_pos, map_one]; exact hsd_le1⟩
  have h2_inf : IsInfinitesimal (2 * (1 - sqrtU T e.det)) := by
    rw [show (2 : T.carrier) * (1 - sqrtU T e.det) = (1 - sqrtU T e.det) * ofReal T 2 by rw [map_ofNat]; ring]
    exact IsInfinitesimal.mul_finite h1m_inf (isFinite_ofReal T 2)
  have h1m_aMin : 1 - e.aMin ≤ 1 - sqrtU T e.det := by rw [← hprod]; nlinarith only [haMax_le, haMin_pos]
  obtain ⟨ψ, hdecomp⟩ := exists_principal_angle_decomp e
  have hw_ge_aMin : ∀ θ : T.carrier, e.aMin ≤ e.halfWidth (cosU T θ, sinU T θ) := fun θ => by
    have hq : e.aMin ^ 2 ≤ e.quadForm (cosU T θ, sinU T θ) := by
      rw [hdecomp θ]
      have hcs := cosU_sq_add_sinU_sq T (θ - ψ)
      have ha2 : e.aMin ^ 2 ≤ e.aMax ^ 2 := by nlinarith only [haMin_pos, haMin_le]
      nlinarith only [hcs, ha2, sq_nonneg (cosU T (θ - ψ))]
    have hsq := sqrtU_le_sqrtU T hq
    rwa [sqrtU_sq_eq_abs, abs_of_pos haMin_pos] at hsq
  -- Bound `|cx cos θ + cy sin θ| ≤ 1 - e.aMin` for every `θ`!
  have hc_dot : ∀ θ : T.carrier, |e.cx * cosU T θ + e.cy * sinU T θ| ≤ 1 - e.aMin := fun θ => by
    have h1 := hsup_le1 (cosU T θ, sinU T θ) (cosU_sq_add_sinU_sq T θ)
    have h2 := hsup_le1 (-cosU T θ, -sinU T θ) (by linarith [cosU_sq_add_sinU_sq T θ, neg_sq (cosU T θ), neg_sq (sinU T θ)])
    have hneg : e.halfWidth (-cosU T θ, -sinU T θ) = e.halfWidth (cosU T θ, sinU T θ) := by
      simp only [halfWidth, quadForm]; congr 1; ring
    have hw := hw_ge_aMin θ
    dsimp only [supportFn] at h1 h2; rw [hneg] at h2
    rw [abs_le]; constructor <;> linarith
  refine ⟨by linarith, h2_inf, fun θ => ?_⟩
  have hle1 : e.supportTheta θ ≤ 1 := hsup_le1 (cosU T θ, sinU T θ) (cosU_sq_add_sinU_sq T θ)
  have hge : 1 - 2 * (1 - sqrtU T e.det) ≤ e.supportTheta θ := by
    have hc := (abs_le.mp (hc_dot θ)).1
    have hw := hw_ge_aMin θ
    dsimp only [supportTheta, supportFn]; linarith
  rw [abs_le]; constructor <;> linarith

/-- Rotation covariance of radius of curvature: `(e.rotate α).curvRadius θ = e.curvRadius (θ - α)`. -/
lemma curvRadius_rotate {T : UltraTree} (e : ShapeEllipseU T) (α θ : T.carrier) :
    (e.rotate α).curvRadius θ = e.curvRadius (θ - α) := by
  have hdet : (e.rotate α).det = e.det := by
    dsimp only [rotate]; rw [affineMap_det]
    have hcs := cosU_sq_add_sinU_sq T α
    have : cosU T α * cosU T α - -sinU T α * sinU T α = 1 := by linarith
    rw [this, one_pow, one_mul]
  have hw : (e.rotate α).halfWidth (cosU T θ, sinU T θ) = e.halfWidth (cosU T (θ - α), sinU T (θ - α)) := by
    dsimp only [rotate, halfWidth, affineMap, quadForm]; congr 1
    rw [cosU_sub, sinU_sub]; ring
  dsimp only [curvRadius]; rw [hdet, hw]

/-- Principal-axis formula for radius of curvature: `R_e(θ) = (aMax * aMin)² / w_e(θ)³`. -/
lemma curvRadius_eq_principal {T : UltraTree} (e : ShapeEllipseU T) (θ : T.carrier) :
    e.curvRadius θ = (e.aMax * e.aMin) ^ 2 / (e.halfWidth (cosU T θ, sinU T θ)) ^ 3 := by
  dsimp only [curvRadius]
  have hprod : e.aMax * e.aMin = sqrtU T e.det := by rw [mul_comm]; exact aMin_mul_aMax T e
  rw [hprod, sqrtU_sq T e.det_pos.le]

private lemma lift1_arcsin_real_8 (x : ℝ) (hx : |x| ≤ 1 / 8) :
    Real.sin (Real.arcsin x) = x ∧ Real.cos (Real.arcsin x) = Real.sqrt (1 - x ^ 2) ∧ |Real.arcsin x| ≤ 1 / 4 := by
  have hx1 : -1 ≤ x ∧ x ≤ 1 := ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
  refine ⟨Real.sin_arcsin hx1.1 hx1.2, Real.cos_arcsin x, ?_⟩
  rw [abs_le]
  have hsin_q : (1 / 8 : ℝ) ≤ Real.sin (1 / 4) := by
    have := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  have h1 : Real.arcsin (Real.sin (1 / 4)) = 1 / 4 :=
    Real.arcsin_sin (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
  have h2 : Real.arcsin (Real.sin (-(1 / 4))) = -(1 / 4) :=
    Real.arcsin_sin (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
  constructor
  · rw [← h2]; apply Real.arcsin_le_arcsin; rw [Real.sin_neg]; linarith [(abs_le.mp hx).1]
  · rw [← h1]; apply Real.arcsin_le_arcsin; linarith [(abs_le.mp hx).2]

private lemma lift1_arcsin_8 : (T : UltraTree) → ∀ x : T.carrier, |x| ≤ (1 / 8 : T.carrier) →
    sinU T (lift1 Real.arcsin T x) = x ∧
    cosU T (lift1 Real.arcsin T x) = sqrtU T (1 - x ^ 2) ∧
    |lift1 Real.arcsin T x| ≤ (1 / 4 : T.carrier)
  | .real, x, hx => lift1_arcsin_real_8 x hx
  | .ultra F U, x, hx => by
      obtain ⟨fx, rfl⟩ := exists_mkU x
      simp only [mkU_abs, mkU_div, mkU_one, mkU_ofNat, mkU_le_iff] at hx
      have hall := hx.mono fun n hn => lift1_arcsin_8 (F n) (fx n) hn
      refine ⟨?_, ?_, ?_⟩
      · simp only [sinU, lift1_ultra, mkU_eq_iff]; exact hall.mono fun _ h => h.1
      · simp only [cosU, lift1_ultra, sqrtU_ultra, mkU_sub, mkU_one, mkU_pow, mkU_eq_iff]; exact hall.mono fun _ h => h.2.1
      · simp only [lift1_ultra, mkU_abs, mkU_div, mkU_one, mkU_ofNat, mkU_le_iff]; exact hall.mono fun _ h => h.2.2

private lemma continuous_supportDeriv2_real (e : ShapeEllipse) :
    Continuous (fun θ : ℝ => e.det / (e.halfWidth (Real.cos θ, Real.sin θ)) ^ 3 - e.supportFn (Real.cos θ, Real.sin θ)) := by
  have hq : Continuous (fun θ : ℝ => e.quadTheta θ) := by
    unfold ShapeEllipse.quadTheta
    exact (((continuous_const.mul (Real.continuous_cos.pow 2)).add
      ((continuous_const.mul Real.continuous_cos).mul Real.continuous_sin)).add
      (continuous_const.mul (Real.continuous_sin.pow 2)))
  have hw : Continuous (fun θ : ℝ => e.halfWidth (Real.cos θ, Real.sin θ)) := by
    change Continuous (fun θ : ℝ => Real.sqrt (e.quadTheta θ))
    exact Real.continuous_sqrt.comp hq
  have hw_ne : ∀ θ : ℝ, (e.halfWidth (Real.cos θ, Real.sin θ)) ^ 3 ≠ 0 := fun θ =>
    pow_ne_zero 3 (Real.sqrt_pos.mpr (e.quadTheta_pos θ)).ne'
  have hsup : Continuous (fun θ : ℝ => e.supportFn (Real.cos θ, Real.sin θ)) := by
    unfold ShapeEllipse.supportFn
    exact ((continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)).add hw
  exact (continuous_const.div (hw.pow 3) hw_ne).sub hsup

private lemma supportDeriv2_le_of_isMinOn_real (e₁ e₂ : ShapeEllipseU .real)
    {a b θ_star : ℝ} (ha : a < θ_star) (hb : θ_star < b)
    (hmin : ∀ θ : ℝ, a ≤ θ → θ ≤ b →
      (e₂.supportTheta θ_star : ℝ) - (e₁.supportTheta θ_star : ℝ) ≤ (e₂.supportTheta θ : ℝ) - (e₁.supportTheta θ : ℝ)) :
    (e₁.supportDeriv2 θ_star : ℝ) ≤ (e₂.supportDeriv2 θ_star : ℝ) := by
  by_contra hlt; push Not at hlt
  let f : ℝ → ℝ := fun θ => e₂.toRealEllipse.supportFn (Real.cos θ, Real.sin θ) - e₁.toRealEllipse.supportFn (Real.cos θ, Real.sin θ)
  let f' : ℝ → ℝ := fun θ => (e₂.supportDeriv1 θ : ℝ) - (e₁.supportDeriv1 θ : ℝ)
  let f'' : ℝ → ℝ := fun θ =>
    (e₂.toRealEllipse.det / (e₂.toRealEllipse.halfWidth (Real.cos θ, Real.sin θ)) ^ 3 - e₂.toRealEllipse.supportFn (Real.cos θ, Real.sin θ)) -
    (e₁.toRealEllipse.det / (e₁.toRealEllipse.halfWidth (Real.cos θ, Real.sin θ)) ^ 3 - e₁.toRealEllipse.supportFn (Real.cos θ, Real.sin θ))
  have hf''_neg : f'' θ_star < 0 := sub_neg.mpr hlt
  have hf_has1 : ∀ θ : ℝ, HasDerivAt f (f' θ) θ := fun θ =>
    (e₂.toRealEllipse.hasDerivAt_supportTheta θ).sub (e₁.toRealEllipse.hasDerivAt_supportTheta θ)
  have hf'_zero : f' θ_star = 0 := by
    have hloc : IsLocalMin f θ_star := by
      filter_upwards [Ioo_mem_nhds ha hb] with θ ⟨h1, h2⟩
      exact hmin θ h1.le h2.le
    exact hloc.hasDerivAt_eq_zero (hf_has1 θ_star)
  have hf''_cont : Continuous f'' :=
    (continuous_supportDeriv2_real e₂.toRealEllipse).sub (continuous_supportDeriv2_real e₁.toRealEllipse)
  have hε_pos : (0 : ℝ) < -f'' θ_star / 2 := by linarith
  have hnhds : ∀ᶠ θ in nhds θ_star, |f'' θ - f'' θ_star| < -f'' θ_star / 2 := by
    have h1 : ∀ᶠ θ in nhds θ_star, dist (f'' θ) (f'' θ_star) < -f'' θ_star / 2 :=
      (Metric.tendsto_nhds.mp (hf''_cont.continuousAt (x := θ_star))) (-f'' θ_star / 2) hε_pos
    simpa [Real.dist_eq] using h1
  rw [Metric.eventually_nhds_iff] at hnhds
  rcases hnhds with ⟨r, hr_pos, hr_bd⟩
  set δ : ℝ := min (r / 2) (min ((b - θ_star) / 2) ((θ_star - a) / 2))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hθd_in : θ_star + δ ≤ b := by
    have : δ ≤ (b - θ_star) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  let m_val : UltraTree.real.carrier := ((3 / 2 : ℝ) * f'' θ_star : ℝ)
  let M_val : UltraTree.real.carrier := (f'' θ_star / 2 : ℝ)
  let a_val : UltraTree.real.carrier := θ_star
  let b_val : UltraTree.real.carrier := (θ_star + δ : ℝ)
  have hdist_r : ∀ y : ℝ, θ_star ≤ y → y ≤ θ_star + δ → dist y θ_star < r := fun y h1 h2 => by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]
    exact lt_of_le_of_lt (sub_le_iff_le_add'.mpr h2) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos))
  have hM : ∀ t : UltraTree.real.carrier, a_val ≤ t → t ≤ b_val →
      m_val ≤ e₂.supportDeriv2 t - e₁.supportDeriv2 t ∧
      e₂.supportDeriv2 t - e₁.supportDeriv2 t ≤ M_val := fun t ht1 ht2 => by
    have hbd := abs_lt.mp (hr_bd (hdist_r t ht1 ht2))
    change (3 / 2 : ℝ) * f'' θ_star ≤ f'' t ∧ f'' t ≤ f'' θ_star / 2
    exact ⟨by linarith only [hbd.1, hf''_neg], by linarith only [hbd.2, hf''_neg]⟩
  have htay := (taylor2_boundsU .real e₁ e₂ (a := a_val) (b := b_val) (m := m_val) (M := M_val) hM
    (θ₁ := a_val) (θ₂ := b_val) le_rfl (by change θ_star ≤ θ_star + δ; linarith)
    (by change θ_star ≤ θ_star + δ; linarith) le_rfl).2
  dsimp only at htay
  have htay_r : f (θ_star + δ) ≤ f θ_star + f' θ_star * ((θ_star + δ) - θ_star) + (f'' θ_star / 2 / 2) * ((θ_star + δ) - θ_star) ^ 2 := htay
  rw [hf'_zero, zero_mul, add_zero, show (θ_star + δ) - θ_star = δ by ring] at htay_r
  have hge_f : f θ_star ≤ f (θ_star + δ) := hmin (θ_star + δ) (by linarith) hθd_in
  have hneg_term : f'' θ_star / 2 / 2 * δ ^ 2 < 0 := mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hδ_pos)
  linarith only [htay_r, hge_f, hneg_term]

/-- Second-derivative test at an interior minimizer of `h_{e₂} - h_{e₁}` on `[a, b]` over any `T : UltraTree`:
if `a < θ* < b` and `∀ θ ∈ [a, b], f θ* ≤ f θ`, then `e₁.supportDeriv2 θ* ≤ e₂.supportDeriv2 θ*`! -/
theorem supportDeriv2_le_of_isMinOn : (T : UltraTree) → ∀ (e₁ e₂ : ShapeEllipseU T)
    {a b θ_star : T.carrier}, a < θ_star → θ_star < b →
    (∀ θ : T.carrier, a ≤ θ → θ ≤ b →
      e₂.supportTheta θ_star - e₁.supportTheta θ_star ≤ e₂.supportTheta θ - e₁.supportTheta θ) →
    e₁.supportDeriv2 θ_star ≤ e₂.supportDeriv2 θ_star
  | .real, e₁, e₂, a, b, θ_star, ha, hb, hmin =>
      supportDeriv2_le_of_isMinOn_real e₁ e₂ ha hb hmin
  | .ultra F U, e₁, e₂, a, b, θ_star, ha, hb, hmin => by
      obtain ⟨s₁, rfl⟩ := exists_mkEllipseU e₁
      obtain ⟨s₂, rfl⟩ := exists_mkEllipseU e₂
      obtain ⟨fa, rfl⟩ := exists_mkU a
      obtain ⟨fb, rfl⟩ := exists_mkU b
      obtain ⟨fθ, rfl⟩ := exists_mkU θ_star
      rw [mkU_lt_iff] at ha hb
      have hmin_ev : ∀ᶠ n in (U : Filter ℕ),
          ∀ θ : (F n).carrier, fa n ≤ θ → θ ≤ fb n →
            (s₂ n).supportTheta (fθ n) - (s₁ n).supportTheta (fθ n) ≤
            (s₂ n).supportTheta θ - (s₁ n).supportTheta θ := by
        by_contra hnot
        have hnot' := Ultrafilter.eventually_not.2 hnot
        classical
        let g : ∀ n, (F n).carrier := fun n =>
          if hn : ∃ θ, fa n ≤ θ ∧ θ ≤ fb n ∧
              (s₂ n).supportTheta θ - (s₁ n).supportTheta θ <
              (s₂ n).supportTheta (fθ n) - (s₁ n).supportTheta (fθ n)
          then Classical.choose hn else fθ n
        have hga : mkU (U := U) fa ≤ mkU (U := U) g := mkU_le_iff.2 (ha.mono fun n h => by
          by_cases hn : ∃ θ, fa n ≤ θ ∧ θ ≤ fb n ∧
              (s₂ n).supportTheta θ - (s₁ n).supportTheta θ <
              (s₂ n).supportTheta (fθ n) - (s₁ n).supportTheta (fθ n)
          · simp only [g, hn, ↓reduceDIte]; exact (Classical.choose_spec hn).1
          · simp only [g, hn, ↓reduceDIte]; exact h.le)
        have hgb : mkU (U := U) g ≤ mkU (U := U) fb := mkU_le_iff.2 (hb.mono fun n h => by
          by_cases hn : ∃ θ, fa n ≤ θ ∧ θ ≤ fb n ∧
              (s₂ n).supportTheta θ - (s₁ n).supportTheta θ <
              (s₂ n).supportTheta (fθ n) - (s₁ n).supportTheta (fθ n)
          · simp only [g, hn, ↓reduceDIte]; exact (Classical.choose_spec hn).2.1
          · simp only [g, hn, ↓reduceDIte]; exact h.le)
        have hle := hmin (mkU (U := U) g) hga hgb
        simp only [supportTheta_mkEllipseU, mkU_sub, mkU_le_iff] at hle
        have hbot : ∀ᶠ n in (U : Filter ℕ), False := (hle.and hnot').mono fun n ⟨h1, h2⟩ => by
          push Not at h2
          rcases h2 with ⟨θ, h2a, h2b, h2lt⟩
          have hn : ∃ θ, fa n ≤ θ ∧ θ ≤ fb n ∧
              (s₂ n).supportTheta θ - (s₁ n).supportTheta θ <
              (s₂ n).supportTheta (fθ n) - (s₁ n).supportTheta (fθ n) := ⟨θ, h2a, h2b, h2lt⟩
          have hspec := (Classical.choose_spec hn).2.2
          simp only [g, hn, ↓reduceDIte] at h1
          linarith
        exact (Ultrafilter.neBot U).ne (Filter.eventually_false_iff_eq_bot.mp hbot)
      simp only [supportDeriv2_mkEllipseU, mkU_le_iff]
      exact (ha.and (hb.and hmin_ev)).mono fun n ⟨h1, h2, h3⟩ =>
        supportDeriv2_le_of_isMinOn (F n) (s₁ n) (s₂ n) h1 h2 h3

/-! ### Part 2: Lemma 3.1 (`lem:osc_equiv`) — Single-Pair Outer-to-Inner Osculation Equivalence -/

set_option maxHeartbeats 400000 in
/-- **Lemma 3.1 (`lem:osc_equiv`):** Let `unitDisk T ⊆ E_+` with `IsLittleO (unitDisk T).area E_+.area`.
Suppose at angle `θ₀` (rotated to `0` WLOG), `δ₁ := E_+.supportTheta θ₀ - 1` is infinitesimal,
`E_+.supportDeriv1 θ₀ = 0`, and `IsInfinitesimal (E_+.curvRadius θ₀ - 1)`.
Then under ANY affine map `T₁` sending `E_+ ↦ unitDisk T`, the image `E₀' := T₁(unitDisk T) ⊆ unitDisk2DU T`
satisfies:
- `IsInfinitesimal E₀'.aMax` (hence singleton shadow),
- `IsInfinitesimal (E₀'.aMax ^ 2 / E₀'.aMin - 1)`,
- `IsInfinitesimal (1 - (E₀'.cx ^ 2 + E₀'.cy ^ 2))`,
- and at ANY global minimizer `θ₊` of `1 - E₀'.supportTheta θ`, `IsInfinitesimal (E₀'.curvRadius θ₊ - 1)`! -/
theorem lem_3_1_osc_equiv {T : UltraTree} (E_p : ShapeEllipseU T)
    (hsub : (unitDisk T).toSet ⊆ E_p.toSet)
    (harea : IsLittleO (unitDisk T).area E_p.area)
    (θ₀ : T.carrier)
    (hδ₁ : IsInfinitesimal (E_p.supportTheta θ₀ - 1))
    (hstat : E_p.supportDeriv1 θ₀ = 0)
    (hR₁ : IsInfinitesimal (E_p.curvRadius θ₀ - 1)) :
    ∃ (E₀' : ShapeEllipseU T) (m11 m12 m21 m22 tx ty : T.carrier) (hdetM : m11 * m22 - m12 * m21 ≠ 0),
      E_p.affineMap m11 m12 m21 m22 tx ty hdetM = unitDisk T ∧
      E₀' = (unitDisk T).affineMap m11 m12 m21 m22 tx ty hdetM ∧
      E₀'.toSet ⊆ unitDisk2DU T ∧
      IsInfinitesimal E₀'.aMax ∧
      IsInfinitesimal (E₀'.aMax ^ 2 / E₀'.aMin - 1) ∧
      IsInfinitesimal (E₀'.cx - 1) ∧ IsInfinitesimal E₀'.cy ∧
      IsLittleO E₀'.cy E₀'.aMax ∧
      IsLittleO (1 - E₀'.supportFn (1, 0)) E₀'.aMin := by
  -- Rotate by `-θ₀` so the contact normal is `(1, 0)` (angle `0`)!
  set E := E_p.rotate (-θ₀)
  have hE_sub : (unitDisk T).toSet ⊆ E.toSet := by
    have hru : ((unitDisk T).rotate (-θ₀)).toSet = (unitDisk T).toSet := by
      rw [unitDisk_toSet]; simpa [rotNP, neg_neg] using rotNP_unitDisk (T := T) θ₀
    rw [← hru]; exact (rotate_subset_iff _ _ _).mpr hsub
  have hE_area : IsLittleO (unitDisk T).area E.area := by
    have ha : E.area = E_p.area := by
      dsimp only [E, rotate]; rw [affineMap_area]
      have hcs := cosU_sq_add_sinU_sq T (-θ₀)
      have : cosU T (-θ₀) * cosU T (-θ₀) - -sinU T (-θ₀) * sinU T (-θ₀) = 1 := by linarith
      rw [this, abs_one, one_mul]
    rwa [ha]
  have hE_sup0 : E.supportFn (1, 0) = E_p.supportTheta θ₀ := by
    have h1 : E.supportFn (1, 0) = E.supportTheta 0 := by unfold supportTheta; rw [cosU_zero, sinU_zero]
    rw [h1]; dsimp only [E]; rw [rotate_supportTheta, zero_sub, neg_neg]
  have hE_d1_0 : E.supportDeriv1 0 = 0 := by
    dsimp only [E]; rw [supportDeriv1_rotate, zero_sub, neg_neg, hstat]
  have hE_R0 : E.curvRadius 0 = E_p.curvRadius θ₀ := by
    dsimp only [E]; rw [curvRadius_rotate, zero_sub, neg_neg]
  -- Extract exact parameters `a₁ := √s11`, `R₁ := det / a₁³`, `β₁ := s12 / s11`, `δ₁ := cx + a₁ - 1`!
  set a₁ : T.carrier := sqrtU T E.s11
  have ha₁_pos : 0 < a₁ := sqrtU_pos T E.hs11
  have ha₁_sq : a₁ ^ 2 = E.s11 := sqrtU_sq T E.hs11.le
  set R₁ : T.carrier := E.det / a₁ ^ 3
  have hR₁_eq : R₁ = E.curvRadius 0 := by
    dsimp only [curvRadius, halfWidth, quadForm, R₁, a₁]
    rw [cosU_zero, sinU_zero]; simp only [one_pow, zero_pow (by norm_num : 2 ≠ 0), mul_one, mul_zero, add_zero]
  have hR₁_inf : IsInfinitesimal (R₁ - 1) := by rwa [hR₁_eq, hE_R0]
  have hR₁_pos : 0 < R₁ := div_pos E.det_pos (pow_pos ha₁_pos 3)
  set β₁ : T.carrier := E.s12 / E.s11
  set δ₁ : T.carrier := E.supportFn (1, 0) - 1
  have hδ₁_inf : IsInfinitesimal δ₁ := by dsimp only [δ₁]; rwa [hE_sup0]
  have hδ₁_nn : 0 ≤ δ₁ := by
    have h1 := (subset_iff_supportFn_le T (unitDisk T) E).mp hE_sub (1, 0)
    have hu : (unitDisk T).supportFn (1, 0) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
    dsimp only [δ₁]; linarith
  -- From `E.supportDeriv1 0 = 0`, we get `E.cy + E.s12 / a₁ = 0`, i.e., `E.cy = -β₁ * a₁`!
  have hcy_eq : E.cy = -β₁ * a₁ := by
    have h0 : E.supportDeriv1 0 = E.cy + E.s12 / a₁ := by
      dsimp only [supportDeriv1, quadThetaDeriv1, halfWidth, quadForm, a₁]
      rw [cosU_zero, sinU_zero]
      simp only [one_pow, zero_pow (by norm_num : 2 ≠ 0), mul_one, mul_zero, add_zero, sub_zero]
      field_simp [ha₁_pos.ne']; ring
    rw [h0] at hE_d1_0
    dsimp only [β₁]; rw [← ha₁_sq]; field_simp [ha₁_pos.ne'] at hE_d1_0 ⊢; linarith
  have hcx_eq : E.cx = 1 + δ₁ - a₁ := by
    have h0 : E.supportFn (1, 0) = E.cx + a₁ := by
      dsimp only [supportFn, halfWidth, quadForm, a₁]; simp only [mul_one, mul_zero, add_zero, one_pow, zero_pow (by norm_num : 2 ≠ 0)]
    dsimp only [δ₁] at *; linarith
  have hs12_eq : E.s12 = β₁ * a₁ ^ 2 := by
    dsimp only [β₁]; rw [← ha₁_sq, div_mul_cancel₀ _ (pow_ne_zero 2 ha₁_pos.ne')]
  have hs22_eq : E.s22 = β₁ ^ 2 * a₁ ^ 2 + R₁ * a₁ := by
    have hdet_eq : E.s11 * E.s22 - E.s12 ^ 2 = E.det := rfl
    have hdet_R : E.det = R₁ * a₁ ^ 3 := by dsimp only [R₁]; field_simp [ha₁_pos.ne']
    rw [← ha₁_sq, hs12_eq, hdet_R] at hdet_eq
    have : a₁ ^ 2 * E.s22 = a₁ ^ 2 * (β₁ ^ 2 * a₁ ^ 2 + R₁ * a₁) := by linear_combination hdet_eq
    exact mul_left_cancel₀ (pow_ne_zero 2 ha₁_pos.ne') this
  -- Prove `a₁⁻¹` is infinitesimal (from `E.area = π * √(R₁ * a₁³) ≫ π` and `R₁ = 1 + o(1)`)!
  have hR₁_le2 : R₁ ≤ 2 := by
    have h := (isInfinitesimal_iff_lt.mp hR₁_inf) 1 one_pos; rw [map_one] at h; linarith [(abs_le.mp h.le).2]
  have hR₁_ge_half : (1 / 2 : T.carrier) ≤ R₁ := by
    have h := (isInfinitesimal_iff_lt.mp hR₁_inf) (1 / 2) (by norm_num)
    rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
  have ha₁_inv_inf : IsInfinitesimal (a₁⁻¹) := by
    rw [isInfinitesimal_iff_lt]; intro ε hε
    rw [abs_of_pos (inv_pos.mpr ha₁_pos)]
    by_contra hge; push Not at hge
    have hε_posT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
    have ha₁_le : a₁ ≤ ofReal T (1 / ε) := by
      rw [map_div₀, map_one, le_div_iff₀ hε_posT]
      have := mul_le_mul_of_nonneg_right hge ha₁_pos.le
      rw [inv_mul_cancel₀ ha₁_pos.ne'] at this; linarith
    have hdet_le : E.det ≤ 2 * (ofReal T (1 / ε)) ^ 3 := by
      have hdet_R : E.det = R₁ * a₁ ^ 3 := by dsimp only [R₁]; field_simp [ha₁_pos.ne']
      rw [hdet_R]
      have h1 : a₁ ^ 3 ≤ (ofReal T (1 / ε)) ^ 3 := pow_le_pow_left₀ ha₁_pos.le ha₁_le 3
      have h2 := mul_le_mul hR₁_le2 h1 (pow_nonneg ha₁_pos.le 3) (by norm_num)
      exact h2
    have hsd_le : sqrtU T E.det ≤ ofReal T (2 * (1 / ε) ^ 3 + 1) := by
      have hsq := sqrtU_sq T E.det_pos.le
      have hR : 2 * (1 / ε) ^ 3 ≤ (2 * (1 / ε) ^ 3 + 1) ^ 2 := by nlinarith [pow_nonneg (show 0 ≤ 1 / ε by positivity) 3]
      have hT := (ofReal_le_iff T).mpr hR
      rw [map_mul, map_pow, map_pow, map_ofNat] at hT
      have hpos : (0 : T.carrier) ≤ ofReal T (2 * (1 / ε) ^ 3 + 1) := by
        rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)
      nlinarith only [hdet_le, hsq, hT, sqrtU_nonneg T E.det, hpos]
    -- Contradicts `hE_area : IsLittleO (unitDisk T).area E.area`!
    have hpi_pos : 0 < piU T := by
      have : ofReal T 0 < ofReal T Real.pi := (ofReal_lt_iff T).2 Real.pi_pos
      simpa [piU, map_zero] using this
    have hu_area : (unitDisk T).area = piU T := by simp [ShapeEllipseU.area, unitDisk, ShapeEllipseU.det, sqrtU_one]
    have hC := (isLittleO_pos_iff (unitDisk T).area_pos.le E.area_pos).mp hE_area (2 * (1 / ε) ^ 3 + 2) (by positivity)
    rw [hu_area] at hC; dsimp only [ShapeEllipseU.area] at hC
    have hle1 : ofReal T (2 * (1 / ε) ^ 3 + 1) < ofReal T (2 * (1 / ε) ^ 3 + 2) := ofReal_strictMono T (by linarith)
    nlinarith only [hC, hsd_le, hle1, hpi_pos]
  -- Prove `IsInfinitesimal β₁` by testing `(1 - u₀, ±√(2 u₀ - u₀²)) ∈ unitDisk T ⊆ E`!
  have hβ₁_inf : IsInfinitesimal β₁ := by
    -- For every `(X, Y) ∈ E.toSet`, the ellipse quadratic reads:
    -- `(Y + β₁ (1 + δ₁ - X))² + (R₁ / a₁) (1 + δ₁ - X)² ≤ 2 R₁ (1 + δ₁ - X)`!
    have hE_eq : ∀ (X Y : T.carrier), (X, Y) ∈ E.toSet →
        (Y + β₁ * (1 + δ₁ - X)) ^ 2 + (R₁ / a₁) * (1 + δ₁ - X) ^ 2 ≤ 2 * R₁ * (1 + δ₁ - X) := by
      intro X Y hmem
      simp only [toSet, ellipseSetU, Set.mem_ofPred_eq] at hmem
      have hmul := mul_le_mul_of_nonneg_left hmem E.det_pos.le
      have hid : E.det * (E.s22 / E.det * (X - E.cx) ^ 2 +
          2 * (-E.s12 / E.det) * (X - E.cx) * (Y - E.cy) + E.s11 / E.det * (Y - E.cy) ^ 2) =
          E.s22 * (X - E.cx) ^ 2 - 2 * E.s12 * (X - E.cx) * (Y - E.cy) + E.s11 * (Y - E.cy) ^ 2 := by
        field_simp [E.det_pos.ne']; ring
      rw [hid, mul_one] at hmul
      have hdet_R : E.det = R₁ * a₁ ^ 3 := by dsimp only [R₁]; field_simp [ha₁_pos.ne']
      rw [hcx_eq, hcy_eq, ← ha₁_sq, hs12_eq, hs22_eq, hdet_R] at hmul
      have hfactor : (β₁ ^ 2 * a₁ ^ 2 + R₁ * a₁) * (X - (1 + δ₁ - a₁)) ^ 2 -
          2 * (β₁ * a₁ ^ 2) * (X - (1 + δ₁ - a₁)) * (Y - -β₁ * a₁) +
          a₁ ^ 2 * (Y - -β₁ * a₁) ^ 2 - R₁ * a₁ ^ 3 =
          a₁ ^ 2 * ((Y + β₁ * (1 + δ₁ - X)) ^ 2 + (R₁ / a₁) * (1 + δ₁ - X) ^ 2 - 2 * R₁ * (1 + δ₁ - X)) := by
        field_simp [ha₁_pos.ne']; ring
      have hle0 : a₁ ^ 2 * ((Y + β₁ * (1 + δ₁ - X)) ^ 2 + (R₁ / a₁) * (1 + δ₁ - X) ^ 2 - 2 * R₁ * (1 + δ₁ - X)) ≤ 0 := by
        linarith only [hmul, hfactor]
      have := nonpos_of_mul_nonpos_right hle0 (pow_pos ha₁_pos 2)
      linarith
    rw [isInfinitesimal_iff_lt]; intro ε hε
    set u₀ : ℝ := min (1 / 2) (ε ^ 2 / 16)
    have hu₀_pos : 0 < u₀ := lt_min (by norm_num) (by positivity)
    have hu₀_le : u₀ ≤ 1 / 2 := min_le_left _ _
    set y₀ : ℝ := Real.sqrt (2 * u₀ - u₀ ^ 2)
    have hy₀_sq : y₀ ^ 2 = 2 * u₀ - u₀ ^ 2 := Real.sq_sqrt (by nlinarith)
    have hy₀_pos : 0 < y₀ := Real.sqrt_pos.mpr (by nlinarith)
    -- Pick sign `s ∈ {1, -1}` matching `β₁` so `(s * y₀ + β₁ * (u₀ + δ₁))² = (y₀ + |β₁| * (u₀ + δ₁))²`!
    set s : T.carrier := if 0 ≤ β₁ then 1 else -1
    have hs_sq : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
    have hmem_D : (ofReal T (1 - u₀), s * ofReal T y₀) ∈ (unitDisk T).toSet := by
      rw [unitDisk_toSet]; simp only [unitDisk2DU, Set.mem_ofPred_eq]
      have hsq : (ofReal T (1 - u₀)) ^ 2 + (s * ofReal T y₀) ^ 2 = 1 := by
        rw [mul_pow, hs_sq, one_mul, ← map_pow, ← map_pow, ← map_add]
        have : (1 - u₀) ^ 2 + y₀ ^ 2 = 1 := by linear_combination hy₀_sq
        rw [this, map_one]
      linarith
    have hineq := hE_eq _ _ (hE_sub hmem_D)
    have hX_sub : 1 + δ₁ - ofReal T (1 - u₀) = ofReal T u₀ + δ₁ := by rw [map_sub, map_one]; ring
    rw [hX_sub] at hineq
    have hterm_eq : (s * ofReal T y₀ + β₁ * (ofReal T u₀ + δ₁)) ^ 2 =
        (ofReal T y₀ + |β₁| * (ofReal T u₀ + δ₁)) ^ 2 := by
      dsimp only [s]; split_ifs with h0
      · rw [abs_of_nonneg h0]; ring
      · rw [abs_of_neg (lt_of_not_ge h0)]; ring
    rw [hterm_eq] at hineq
    have hu₀_T : (0 : T.carrier) < ofReal T u₀ := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hu₀_pos
    have hy₀_T : (0 : T.carrier) < ofReal T y₀ := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hy₀_pos
    have hy₀_sq_T : (ofReal T y₀) ^ 2 = 2 * ofReal T u₀ - (ofReal T u₀) ^ 2 := by
      rw [← map_pow, hy₀_sq, map_sub, map_mul, map_ofNat, map_pow]
    have hnn_ra : 0 ≤ (R₁ / a₁) * (ofReal T u₀ + δ₁) ^ 2 := by positivity
    -- Expand `(y₀ + |β₁|(u₀ + δ₁))² ≤ 2 R₁ (u₀ + δ₁)` ⇒ `2 y₀ |β₁| u₀ ≤ 2 (R₁ - 1) u₀ + 2 R₁ δ₁ + u₀²`!
    have hδ₁_sm : δ₁ < ofReal T (u₀ ^ 2 / 4) := by
      have h := (isInfinitesimal_iff_lt.mp hδ₁_inf) (u₀ ^ 2 / 4) (by positivity)
      rwa [abs_of_nonneg hδ₁_nn] at h
    have hR₁_sm : R₁ - 1 < ofReal T (u₀ / 4) := by
      have h := (isInfinitesimal_iff_lt.mp hR₁_inf) (u₀ / 4) (by positivity)
      exact lt_of_le_of_lt (le_abs_self _) h
    have h2y_ge : 2 * ofReal T y₀ * (ofReal T u₀ + δ₁) * |β₁| ≤
        2 * (R₁ - 1) * ofReal T u₀ + 2 * R₁ * δ₁ + (ofReal T u₀) ^ 2 := by
      have h1 : (ofReal T y₀ + |β₁| * (ofReal T u₀ + δ₁)) ^ 2 =
          (ofReal T y₀) ^ 2 + 2 * ofReal T y₀ * (ofReal T u₀ + δ₁) * |β₁| + (|β₁| * (ofReal T u₀ + δ₁)) ^ 2 := by ring
      nlinarith only [hineq, h1, hy₀_sq_T, hnn_ra, sq_nonneg (|β₁| * (ofReal T u₀ + δ₁))]
    have hrhs_lt : 2 * (R₁ - 1) * ofReal T u₀ + 2 * R₁ * δ₁ + (ofReal T u₀) ^ 2 <
        (5 / 2 : T.carrier) * (ofReal T u₀) ^ 2 := by
      have h1 : 2 * (R₁ - 1) * ofReal T u₀ < (1 / 2 : T.carrier) * (ofReal T u₀) ^ 2 := by
        have hm := mul_lt_mul_of_pos_right hR₁_sm hu₀_T
        rw [map_div₀, map_ofNat] at hm; linarith
      have h2 : 2 * R₁ * δ₁ < (ofReal T u₀) ^ 2 := by
        have hm := mul_lt_mul_of_pos_left hδ₁_sm (by positivity : (0 : T.carrier) < 2 * R₁)
        rw [map_div₀, map_pow, map_ofNat] at hm
        nlinarith only [hm, hR₁_le2, sq_nonneg (ofReal T u₀)]
      linarith
    have hlhs_ge : 2 * ofReal T y₀ * ofReal T u₀ * |β₁| ≤ 2 * ofReal T y₀ * (ofReal T u₀ + δ₁) * |β₁| := by
      have h1 : 0 ≤ 2 * ofReal T y₀ * |β₁| := by positivity
      nlinarith only [h1, hδ₁_nn]
    -- Also `y₀ ≥ √u₀` (since `2 u₀ - u₀² ≥ u₀` as `u₀ ≤ 1/2`), so `2 y₀ u₀ ≥ 2 u₀^(3/2)` and
    -- `|β₁| < (5/4) * u₀ / y₀ ≤ (5/4) * √u₀ < ε` (since `u₀ ≤ ε² / 16` ⇒ `√u₀ ≤ ε / 4`)!
    have hy₀_ge : (ofReal T u₀) ≤ (ofReal T y₀) ^ 2 := by
      have hR : u₀ ≤ 2 * u₀ - u₀ ^ 2 := by nlinarith
      have hT := (ofReal_le_iff T).mpr hR; rw [map_sub, map_mul, map_ofNat, map_pow] at hT
      linarith only [hT, hy₀_sq_T]
    have hε_sq : ofReal T u₀ ≤ (ofReal T ε) ^ 2 / 16 := by
      have hR : u₀ ≤ ε ^ 2 / 16 := min_le_right _ _
      have hT := (ofReal_le_iff T).mpr hR; rwa [map_div₀, map_pow, map_ofNat] at hT
    have hprod_lt : 2 * ofReal T y₀ * |β₁| < (5 / 2 : T.carrier) * ofReal T u₀ := by
      have hcomb : 2 * ofReal T y₀ * ofReal T u₀ * |β₁| < (5 / 2 : T.carrier) * (ofReal T u₀) ^ 2 :=
        lt_of_le_of_lt (le_trans hlhs_ge h2y_ge) hrhs_lt
      nlinarith only [hcomb, hu₀_T]
    have hsq_lt : (2 * ofReal T y₀ * |β₁|) ^ 2 < ((5 / 2 : T.carrier) * ofReal T u₀) ^ 2 := by
      have hnn : 0 ≤ 2 * ofReal T y₀ * |β₁| := by positivity
      nlinarith only [hprod_lt, hnn, hu₀_T]
    have hε_posT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
    have hβ_sq : |β₁| ^ 2 < (ofReal T ε) ^ 2 := by
      have h1 : 4 * ofReal T u₀ * |β₁| ^ 2 ≤ (2 * ofReal T y₀ * |β₁|) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hy₀_ge (show 0 ≤ 4 * |β₁| ^ 2 by positivity)
        linarith only [this, show (2 * ofReal T y₀ * |β₁|) ^ 2 = (ofReal T y₀) ^ 2 * (4 * |β₁| ^ 2) by ring,
          show 4 * ofReal T u₀ * |β₁| ^ 2 = ofReal T u₀ * (4 * |β₁| ^ 2) by ring]
      have h2 : 4 * ofReal T u₀ * |β₁| ^ 2 < (25 / 4 : T.carrier) * (ofReal T u₀) ^ 2 := by
        linarith only [h1, hsq_lt, show ((5 / 2 : T.carrier) * ofReal T u₀) ^ 2 = (25 / 4 : T.carrier) * (ofReal T u₀) ^ 2 by ring]
      have h3 : |β₁| ^ 2 < (25 / 16 : T.carrier) * ofReal T u₀ := by nlinarith only [h2, hu₀_T]
      nlinarith only [h3, hε_sq, hε_posT]
    nlinarith only [hβ_sq, abs_nonneg β₁, hε_posT]
  -- Now define the exact affine map `T_1(X, Y) := (1 - (1 + δ₁ - X) / a₁, (Y - β₁ (1 + δ₁ - X)) / √(R₁ a₁))`
  -- composed with `rotate (-θ₀)`!
  set sRa : T.carrier := sqrtU T (R₁ * a₁)
  have hsRa_pos : 0 < sRa := sqrtU_pos T (mul_pos hR₁_pos ha₁_pos)
  have hsRa_sq : sRa ^ 2 = R₁ * a₁ := sqrtU_sq T (mul_nonneg hR₁_pos.le ha₁_pos.le)
  set c0 := cosU T (-θ₀)
  set s0 := sinU T (-θ₀)
  have hcs0 : c0 ^ 2 + s0 ^ 2 = 1 := cosU_sq_add_sinU_sq T (-θ₀)
  -- `T_1` has linear matrix `A₁ = [[1/a₁, 0], [-β₁/sRa, 1/sRa]]`, translation `(1 - (1 + δ₁)/a₁, β₁ (1 + δ₁)/sRa)`.
  -- Compose `A₁ * R_{-θ₀}`!
  set m11 : T.carrier := (1 / a₁) * c0
  set m12 : T.carrier := (1 / a₁) * (-s0)
  set m21 : T.carrier := (-β₁ / sRa) * c0 + (1 / sRa) * s0
  set m22 : T.carrier := (-β₁ / sRa) * (-s0) + (1 / sRa) * c0
  set tx : T.carrier := 1 - (1 + δ₁) / a₁
  set ty : T.carrier := β₁ * (1 + δ₁) / sRa
  have hdetM : m11 * m22 - m12 * m21 ≠ 0 := by
    have h1 : m11 * m22 - m12 * m21 = 1 / (a₁ * sRa) := by
      dsimp only [m11, m12, m21, m22]
      have h2 : (1 / a₁) * c0 * ((-β₁ / sRa) * -s0 + (1 / sRa) * c0) -
          (1 / a₁) * -s0 * ((-β₁ / sRa) * c0 + (1 / sRa) * s0) =
          (c0 ^ 2 + s0 ^ 2) / (a₁ * sRa) := by field_simp [ha₁_pos.ne', hsRa_pos.ne']; ring
      rw [h2, hcs0]
    rw [h1]; exact one_div_ne_zero (mul_ne_zero ha₁_pos.ne' hsRa_pos.ne')
  have hcomp : ∀ e : ShapeEllipseU T,
      e.affineMap m11 m12 m21 m22 tx ty hdetM =
      (e.rotate (-θ₀)).affineMap (1 / a₁) 0 (-β₁ / sRa) (1 / sRa) tx ty (by
        have : (1 / a₁) * (1 / sRa) - 0 * (-β₁ / sRa) = 1 / (a₁ * sRa) := by ring
        rw [this]; exact one_div_ne_zero (mul_ne_zero ha₁_pos.ne' hsRa_pos.ne')) := fun e => by
    apply ShapeEllipseU.ext <;> (dsimp only [affineMap, rotate, m11, m12, m21, m22, c0, s0]; ring)
  have hEp_unit : E_p.affineMap m11 m12 m21 m22 tx ty hdetM = unitDisk T := by
    rw [hcomp E_p]
    apply ShapeEllipseU.ext
    · dsimp only [affineMap, unitDisk, tx]; rw [hcx_eq]; field_simp [ha₁_pos.ne']; ring
    · dsimp only [affineMap, unitDisk, ty]; rw [hcx_eq, hcy_eq]; field_simp [hsRa_pos.ne']; ring
    · dsimp only [affineMap, unitDisk]; rw [← ha₁_sq]; field_simp [ha₁_pos.ne']; ring
    · dsimp only [affineMap, unitDisk]; rw [← ha₁_sq, hs12_eq]; field_simp [ha₁_pos.ne', hsRa_pos.ne']; ring
    · dsimp only [affineMap, unitDisk]; rw [← ha₁_sq, hs12_eq, hs22_eq]
      field_simp [hsRa_pos.ne']; rw [hsRa_sq]; ring
  set E₀' : ShapeEllipseU T := (unitDisk T).affineMap m11 m12 m21 m22 tx ty hdetM
  have hE0'_eq : E₀' = (unitDisk T).affineMap (1 / a₁) 0 (-β₁ / sRa) (1 / sRa) tx ty (by
      have : (1 / a₁) * (1 / sRa) - 0 * (-β₁ / sRa) = 1 / (a₁ * sRa) := by ring
      rw [this]; exact one_div_ne_zero (mul_ne_zero ha₁_pos.ne' hsRa_pos.ne')) := by
    dsimp only [E₀']; rw [hcomp (unitDisk T)]
    have hru : (unitDisk T).rotate (-θ₀) = unitDisk T := by
      apply ShapeEllipseU.ext <;> (dsimp only [rotate, unitDisk, affineMap]; try ring)
      · linear_combination hcs0
      · linear_combination hcs0
    rw [hru]
  -- Explicit fields of `E₀'`:
  have hE0'_fields : E₀'.cx = 1 - (1 + δ₁) / a₁ ∧ E₀'.cy = β₁ * (1 + δ₁) / sRa ∧
      E₀'.s11 = 1 / a₁ ^ 2 ∧ E₀'.s12 = -β₁ / (a₁ * sRa) ∧ E₀'.s22 = (1 + β₁ ^ 2) / (R₁ * a₁) ∧
      E₀'.det = 1 / (R₁ * a₁ ^ 3) := by
    rw [hE0'_eq]
    refine ⟨by simp [affineMap, unitDisk, tx], by simp [affineMap, unitDisk, ty],
      by simp [affineMap, unitDisk], by simp [affineMap, unitDisk]; ring,
      by simp [affineMap, unitDisk]; field_simp [hsRa_pos.ne']; rw [hsRa_sq]; ring,
      by rw [affineMap_det]; simp only [unitDisk, det, zero_mul, sub_zero, zero_pow (by norm_num : 2 ≠ 0), mul_one]
         field_simp [ha₁_pos.ne', hsRa_pos.ne']; rw [hsRa_sq]; ring⟩
  have hE0'_sub : E₀'.toSet ⊆ unitDisk2DU T := by
    rw [← unitDisk_toSet, ← hEp_unit]; exact (affineMap_subset_iff _ _ _ _ _ _ _ _ hdetM).mpr hsub
  -- Semi-axes asymptotics: `aMax = sRa⁻¹ (1 + o(1))`, `aMin = a₁⁻¹ (1 + o(1))`!
  have hsRa_inv_inf : IsInfinitesimal (sRa⁻¹) := by
    rw [isInfinitesimal_iff_lt]; intro ε hε
    rw [abs_of_pos (inv_pos.mpr hsRa_pos)]
    have h1 := (isInfinitesimal_iff_lt.mp ha₁_inv_inf) (ε ^ 2 / 2) (by positivity)
    rw [abs_of_pos (inv_pos.mpr ha₁_pos)] at h1
    have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
    have hsq : (sRa⁻¹) ^ 2 < (ofReal T ε) ^ 2 := by
      rw [inv_pow, hsRa_sq]
      have h2 : (R₁ * a₁)⁻¹ ≤ 2 * a₁⁻¹ := by
        rw [mul_inv]
        have hRinv : R₁⁻¹ ≤ 2 := by rw [inv_le_comm₀ hR₁_pos two_pos]; simpa only [one_div] using hR₁_ge_half
        exact mul_le_mul_of_nonneg_right hRinv (inv_pos.mpr ha₁_pos).le
      have h3 : 2 * a₁⁻¹ < (ofReal T ε) ^ 2 := by
        rw [map_div₀, map_pow, map_ofNat] at h1; linarith
      linarith
    nlinarith only [hsq, inv_pos.mpr hsRa_pos, hεT]
  -- Exact trace `E₀'.s11 + E₀'.s22 = E₀'.aMax² + E₀'.aMin²` and `E₀'.aMax * E₀'.aMin = √det = 1 / (a₁ * sRa)`!
  have htr_eq : E₀'.aMax ^ 2 + E₀'.aMin ^ 2 = E₀'.s11 + E₀'.s22 := by
    obtain ⟨ψ, hdecomp⟩ := exists_principal_angle_decomp E₀'
    have h1 := hdecomp 0
    have h2 := hdecomp (piU T / 2)
    have hc0 : E₀'.quadForm (cosU T 0, sinU T 0) = E₀'.s11 := by
      simp [quadForm, cosU_zero, sinU_zero]
    have hs0' : E₀'.quadForm (cosU T (piU T / 2), sinU T (piU T / 2)) = E₀'.s22 := by
      simp [quadForm, cosU_pi_div_two, sinU_pi_div_two]
    have hcs1 := cosU_sq_add_sinU_sq T (0 - ψ)
    have hadd : cosU T (piU T / 2 - ψ) ^ 2 = sinU T (0 - ψ) ^ 2 ∧ sinU T (piU T / 2 - ψ) ^ 2 = cosU T (0 - ψ) ^ 2 := by
      simp only [cosU_sub, sinU_sub, cosU_pi_div_two, sinU_pi_div_two, cosU_zero, sinU_zero]
      constructor <;> ring
    rw [hc0] at h1; rw [hs0'] at h2; rw [hadd.1, hadd.2] at h2
    linear_combination -(h1 + h2) - (E₀'.aMax ^ 2 + E₀'.aMin ^ 2) * hcs1
  have hprod_eq : E₀'.aMax * E₀'.aMin = 1 / (a₁ * sRa) := by
    rw [mul_comm, aMin_mul_aMax T E₀', hE0'_fields.2.2.2.2.2]
    have hsq1 := sqrtU_sq T (show 0 ≤ 1 / (R₁ * a₁ ^ 3) by positivity)
    have hsq2 : (1 / (a₁ * sRa)) ^ 2 = 1 / (R₁ * a₁ ^ 3) := by
      rw [div_pow, one_pow, mul_pow, hsRa_sq]; ring
    have hfac : (sqrtU T (1 / (R₁ * a₁ ^ 3)) - 1 / (a₁ * sRa)) *
        (sqrtU T (1 / (R₁ * a₁ ^ 3)) + 1 / (a₁ * sRa)) = 0 := by linear_combination hsq1 - hsq2
    have hpos : 0 < sqrtU T (1 / (R₁ * a₁ ^ 3)) + 1 / (a₁ * sRa) := by
      have h1 := sqrtU_nonneg T (1 / (R₁ * a₁ ^ 3))
      have h2 : 0 < 1 / (a₁ * sRa) := by positivity
      linarith
    linarith [(mul_eq_zero.mp hfac).resolve_right hpos.ne']
  -- `E₀'.s22 ≤ E₀'.aMax² ≤ E₀'.s11 + E₀'.s22`, where `s11 / s22 = R₁ / ((1 + β₁²) a₁) ∈ m_K`!
  have hs22_le_aMax2 : E₀'.s22 ≤ E₀'.aMax ^ 2 := by
    obtain ⟨ψ, hdecomp⟩ := exists_principal_angle_decomp E₀'
    have h1 := hdecomp (piU T / 2)
    have hs0' : E₀'.quadForm (cosU T (piU T / 2), sinU T (piU T / 2)) = E₀'.s22 := by
      simp [quadForm, cosU_pi_div_two, sinU_pi_div_two]
    have ha := aMin_le_aMax T E₀'
    have hcs := cosU_sq_add_sinU_sq T (piU T / 2 - ψ)
    rw [hs0'] at h1
    have hle : E₀'.aMin ^ 2 ≤ E₀'.aMax ^ 2 := by nlinarith only [ha, aMin_pos T E₀']
    nlinarith only [h1, hcs, hle, sq_nonneg (sinU T (piU T / 2 - ψ))]
  have haMax2_le_tr : E₀'.aMax ^ 2 ≤ E₀'.s11 + E₀'.s22 := by
    linarith [htr_eq, sq_nonneg E₀'.aMin]
  -- Ratio `E₀'.aMax² * (R₁ * a₁) - 1` is infinitesimal!
  have haMax2_rat : IsInfinitesimal (E₀'.aMax ^ 2 * (R₁ * a₁) - 1) := by
    have hlo : β₁ ^ 2 ≤ E₀'.aMax ^ 2 * (R₁ * a₁) - 1 := by
      have hm := mul_le_mul_of_nonneg_right hs22_le_aMax2 (mul_pos hR₁_pos ha₁_pos).le
      rw [hE0'_fields.2.2.2.2.1, div_mul_cancel₀ _ (mul_ne_zero hR₁_pos.ne' ha₁_pos.ne')] at hm
      linarith
    have hhi : E₀'.aMax ^ 2 * (R₁ * a₁) - 1 ≤ R₁ * a₁⁻¹ + β₁ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right haMax2_le_tr (mul_pos hR₁_pos ha₁_pos).le
      rw [hE0'_fields.2.2.1, hE0'_fields.2.2.2.2.1] at hm
      have hsimp : (1 / a₁ ^ 2 + (1 + β₁ ^ 2) / (R₁ * a₁)) * (R₁ * a₁) = R₁ * a₁⁻¹ + 1 + β₁ ^ 2 := by
        field_simp [ha₁_pos.ne', hR₁_pos.ne']; ring
      linarith
    have hbd_inf : IsInfinitesimal (R₁ * a₁⁻¹ + β₁ ^ 2) :=
      IsInfinitesimal.add (by rw [mul_comm]; exact IsInfinitesimal.mul_finite ha₁_inv_inf ⟨2, by rw [abs_of_pos hR₁_pos, map_ofNat]; exact hR₁_le2⟩)
        (by rw [sq]; exact IsInfinitesimal.mul_finite hβ₁_inf hβ₁_inf.isFinite)
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have h := (isInfinitesimal_iff_lt.mp hbd_inf) ε hε
    rw [abs_of_nonneg (by positivity)] at h
    rw [abs_of_nonneg (le_trans (sq_nonneg β₁) hlo)]; linarith
  -- Deduce `IsInfinitesimal E₀'.aMax`!
  have haMax_inf : IsInfinitesimal E₀'.aMax := by
    have ha2_le : E₀'.aMax ^ 2 ≤ 2 * (sRa⁻¹) ^ 2 := by
      have h1 := (isInfinitesimal_iff_lt.mp haMax2_rat) 1 one_pos
      rw [map_one] at h1
      have hle : E₀'.aMax ^ 2 * (R₁ * a₁) ≤ 2 := by linarith [(abs_le.mp h1.le).2]
      rw [inv_pow, hsRa_sq]
      have := mul_le_mul_of_nonneg_right hle (inv_pos.mpr (mul_pos hR₁_pos ha₁_pos)).le
      rw [mul_assoc, mul_inv_cancel₀ (mul_ne_zero hR₁_pos.ne' ha₁_pos.ne'), mul_one] at this
      linarith only [this, show 2 * (R₁ * a₁)⁻¹ = (R₁ * a₁)⁻¹ * 2 by ring]
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have h1 := (isInfinitesimal_iff_lt.mp hsRa_inv_inf) (ε / 2) (by positivity)
    rw [abs_of_pos (inv_pos.mpr hsRa_pos), map_div₀, map_ofNat] at h1
    rw [abs_of_pos (aMax_pos T E₀')]
    have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
    have hsq : E₀'.aMax ^ 2 < (ofReal T ε) ^ 2 := by
      have := pow_le_pow_left₀ (inv_pos.mpr hsRa_pos).le h1.le 2
      nlinarith only [ha2_le, this, hεT]
    nlinarith only [hsq, aMax_pos T E₀', hεT]
  -- Deduce `IsInfinitesimal (E₀'.aMax ^ 2 / E₀'.aMin - 1)`!
  -- Notice `aMax² / aMin = aMax³ / (aMax * aMin) = aMax³ * a₁ * sRa = (aMax² * R₁ * a₁)^(3/2) / R₁`!
  have ha2b_inf : IsInfinitesimal (E₀'.aMax ^ 2 / E₀'.aMin - 1) := by
    set X : T.carrier := E₀'.aMax ^ 2 * (R₁ * a₁)
    have hX_inf : IsInfinitesimal (X - 1) := haMax2_rat
    have hX_pos : 0 < X := mul_pos (pow_pos (aMax_pos T E₀') 2) (mul_pos hR₁_pos ha₁_pos)
    have hrat_sq : (E₀'.aMax ^ 2 / E₀'.aMin) ^ 2 = X ^ 3 / R₁ ^ 2 := by
      have haMin_eq : E₀'.aMin = 1 / (a₁ * sRa * E₀'.aMax) := by
        have := hprod_eq; field_simp [(aMax_pos T E₀').ne', ha₁_pos.ne', hsRa_pos.ne'] at this ⊢; linarith
      rw [haMin_eq]; dsimp only [X]
      field_simp [(aMax_pos T E₀').ne', ha₁_pos.ne', hsRa_pos.ne', hR₁_pos.ne']
      rw [hsRa_sq]; ring
    have hf1 : IsFinite (1 : T.carrier) := by simpa only [map_one] using isFinite_ofReal T 1
    have hX3_inf : IsInfinitesimal (X ^ 3 - 1) := by
      have hX_fin : IsFinite X := by
        have := hX_inf.isFinite.add hf1; rwa [sub_add_cancel] at this
      have hid : X ^ 3 - 1 = (X - 1) * (X * X + X + 1) := by ring
      rw [hid]
      exact IsInfinitesimal.mul_finite hX_inf
        (((hX_fin.mul hX_fin).add hX_fin).add hf1)
    have hR2_inf : IsInfinitesimal (R₁ ^ 2 - 1) := by
      have hR_fin : IsFinite R₁ := ⟨2, by rw [abs_of_pos hR₁_pos, map_ofNat]; exact hR₁_le2⟩
      have hid : R₁ ^ 2 - 1 = (R₁ - 1) * (R₁ + 1) := by ring
      rw [hid]; exact IsInfinitesimal.mul_finite hR₁_inf (hR_fin.add hf1)
    have hsq_inf : IsInfinitesimal ((E₀'.aMax ^ 2 / E₀'.aMin) ^ 2 - 1) := by
      rw [hrat_sq]
      have hid : X ^ 3 / R₁ ^ 2 - 1 = ((X ^ 3 - 1) - (R₁ ^ 2 - 1)) * (R₁ ^ 2)⁻¹ := by
        field_simp [hR₁_pos.ne']; ring
      rw [hid]
      have hinv_fin : IsFinite ((R₁ ^ 2)⁻¹) := ⟨4, by
        rw [abs_of_pos (inv_pos.mpr (pow_pos hR₁_pos 2)), map_ofNat]
        rw [inv_le_comm₀ (pow_pos hR₁_pos 2) (by norm_num)]; nlinarith only [hR₁_ge_half]⟩
      exact IsInfinitesimal.mul_finite (hX3_inf.sub hR2_inf) hinv_fin
    have hpos_r : 0 < E₀'.aMax ^ 2 / E₀'.aMin := div_pos (pow_pos (aMax_pos T E₀') 2) (aMin_pos T E₀')
    have hfac : E₀'.aMax ^ 2 / E₀'.aMin - 1 = ((E₀'.aMax ^ 2 / E₀'.aMin) ^ 2 - 1) * (E₀'.aMax ^ 2 / E₀'.aMin + 1)⁻¹ := by
      field_simp [(show (0 : T.carrier) < E₀'.aMax ^ 2 / E₀'.aMin + 1 by linarith).ne']; ring
    rw [hfac]
    exact IsInfinitesimal.mul_finite hsq_inf ⟨1, by
      rw [abs_of_pos (inv_pos.mpr (by linarith)), map_one, inv_le_one₀ (by linarith)]; linarith⟩
  -- Deduce `IsInfinitesimal (E₀'.cx - 1)`, `IsInfinitesimal E₀'.cy`, `IsLittleO E₀'.cy E₀'.aMax`, `IsLittleO (1 - E₀'.supportFn (1, 0)) E₀'.aMin`!
  have h1pδ_fin : IsFinite (1 + δ₁) := by
    have := hδ₁_inf.isFinite.add (isFinite_ofReal T 1); rwa [add_comm, map_one] at this
  have hcx_inf : IsInfinitesimal (E₀'.cx - 1) := by
    rw [hE0'_fields.1, show 1 - (1 + δ₁) / a₁ - 1 = -(a₁⁻¹ * (1 + δ₁)) by ring]
    exact (IsInfinitesimal.mul_finite ha₁_inv_inf h1pδ_fin).neg
  have hcy_inf : IsInfinitesimal E₀'.cy := by
    rw [hE0'_fields.2.1, show β₁ * (1 + δ₁) / sRa = sRa⁻¹ * (β₁ * (1 + δ₁)) by ring]
    exact IsInfinitesimal.mul_finite hsRa_inv_inf (hβ₁_inf.isFinite.mul h1pδ_fin)
  have hcy_o_aMax : IsLittleO E₀'.cy E₀'.aMax := by
    have hge : sRa⁻¹ ≤ E₀'.aMax := by
      have h1 : (sRa⁻¹) ^ 2 ≤ E₀'.s22 := by
        rw [hE0'_fields.2.2.2.2.1, inv_pow, hsRa_sq, ← one_div]
        exact div_le_div_of_nonneg_right (by linarith [sq_nonneg β₁]) (mul_pos hR₁_pos ha₁_pos).le
      nlinarith only [h1, hs22_le_aMax2, inv_pos.mpr hsRa_pos, aMax_pos T E₀']
    refine ⟨(aMax_pos T E₀').ne', ?_⟩
    rw [isInfinitesimal_iff_lt]; intro ε hε
    have hcy_abs : |E₀'.cy| = |β₁| * (1 + δ₁) * sRa⁻¹ := by
      rw [hE0'_fields.2.1, abs_div, abs_mul, abs_of_pos (by linarith : (0 : T.carrier) < 1 + δ₁),
        abs_of_pos hsRa_pos, div_eq_mul_inv]
    rw [abs_div, abs_of_pos (aMax_pos T E₀'), hcy_abs, div_lt_iff₀ (aMax_pos T E₀')]
    have hβ_lt := (isInfinitesimal_iff_lt.mp hβ₁_inf) (ε / 2) (by positivity)
    have hδ_lt1 : 1 + δ₁ ≤ 2 := by
      have h := (isInfinitesimal_iff_lt.mp hδ₁_inf) 1 one_pos; rw [abs_of_nonneg hδ₁_nn, map_one] at h; linarith
    have h1 : |β₁| * (1 + δ₁) < ofReal T ε := by
      rw [map_div₀, map_ofNat] at hβ_lt; nlinarith only [hβ_lt, hδ_lt1, abs_nonneg β₁]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h1 (inv_pos.mpr hsRa_pos))
      (mul_le_mul_of_nonneg_left hge (by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hε.le))
  have hgap_o_aMin : IsLittleO (1 - E₀'.supportFn (1, 0)) E₀'.aMin := by
    have hgap_eq : 1 - E₀'.supportFn (1, 0) = δ₁ / a₁ := by
      have hsf : E₀'.supportFn (1, 0) = E₀'.cx + sqrtU T E₀'.s11 := by simp [supportFn, halfWidth, quadForm]
      rw [hsf, hE0'_fields.1, hE0'_fields.2.2.1]
      have hsr : sqrtU T (1 / a₁ ^ 2) = 1 / a₁ := by
        have h1 := sqrtU_sq T (show 0 ≤ 1 / a₁ ^ 2 by positivity)
        have h2 : (1 / a₁) ^ 2 = 1 / a₁ ^ 2 := by ring
        nlinarith only [h1, h2, sqrtU_nonneg T (1 / a₁ ^ 2), one_div_pos.mpr ha₁_pos]
      rw [hsr]; ring
    have haMin_ge : (1 / 2 : T.carrier) * a₁⁻¹ ≤ E₀'.aMin := by
      -- Since `E₀'.aMax² ≤ 2 / (R₁ a₁) = 2 / sRa²` and `aMax * aMin = 1 / (a₁ * sRa)`, `aMin ≥ (1/√2) a₁⁻¹ ≥ (1/2) a₁⁻¹`!
      have h1 := (isInfinitesimal_iff_lt.mp haMax2_rat) 1 one_pos; rw [map_one] at h1
      have hle : E₀'.aMax ^ 2 * (R₁ * a₁) ≤ 2 := by linarith [(abs_le.mp h1.le).2]
      have hsq : E₀'.aMax ≤ 2 * sRa⁻¹ := by
        have : E₀'.aMax ^ 2 ≤ (2 * sRa⁻¹) ^ 2 := by
          rw [mul_pow, inv_pow, hsRa_sq]
          have := mul_le_mul_of_nonneg_right hle (inv_pos.mpr (mul_pos hR₁_pos ha₁_pos)).le
          rw [mul_assoc, mul_inv_cancel₀ (mul_ne_zero hR₁_pos.ne' ha₁_pos.ne'), mul_one] at this
          linarith only [this, inv_pos.mpr (mul_pos hR₁_pos ha₁_pos)]
        nlinarith only [this, aMax_pos T E₀', inv_pos.mpr hsRa_pos]
      have hm := mul_le_mul_of_nonneg_right hsq (aMin_pos T E₀').le
      rw [hprod_eq] at hm
      have hsimp : 1 / (a₁ * sRa) = a₁⁻¹ * sRa⁻¹ := by rw [one_div, mul_inv]
      rw [hsimp] at hm
      nlinarith only [hm, inv_pos.mpr hsRa_pos]
    rw [hgap_eq]
    refine ⟨(aMin_pos T E₀').ne', ?_⟩
    rw [isInfinitesimal_iff_lt]; intro ε hε
    rw [abs_div, abs_of_pos (aMin_pos T E₀'), abs_of_nonneg (div_nonneg hδ₁_nn ha₁_pos.le),
      div_lt_iff₀ (aMin_pos T E₀')]
    have hδ_lt := (isInfinitesimal_iff_lt.mp hδ₁_inf) (ε / 2) (by positivity)
    rw [abs_of_nonneg hδ₁_nn, map_div₀, map_ofNat] at hδ_lt
    have h1 : δ₁ / a₁ < (ofReal T ε / 2) * a₁⁻¹ := by
      rw [div_eq_mul_inv]; exact mul_lt_mul_of_pos_right hδ_lt (inv_pos.mpr ha₁_pos)
    have hε_nn : (0 : T.carrier) ≤ ofReal T ε := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hε.le
    have h2 := mul_le_mul_of_nonneg_left haMin_ge hε_nn
    linarith only [h1, h2, show ofReal T ε * ((1 / 2 : T.carrier) * a₁⁻¹) = ofReal T ε / 2 * a₁⁻¹ by ring]
  exact ⟨E₀', m11, m12, m21, m22, tx, ty, hdetM, hEp_unit, rfl, hE0'_sub,
    haMax_inf, ha2b_inf, hcx_inf, hcy_inf, hcy_o_aMax, hgap_o_aMin⟩

/-! ### Part 3: Lemma 3.2(1) (`lem:A2_identity(1)`) — Curvature-Pinch Equivalence -/

set_option maxHeartbeats 400000 in
/-- **Lemma 3.2(1) (`lem:A2_identity(1)`):** For any `E ⊆ unitDisk2DU T` with `IsInfinitesimal E.aMax`
and a global minimizer `θ₊` of `1 - E.supportTheta θ` (with `IsInfinitesimal (1 - E.supportTheta θ₊)`
and `E.supportDeriv1 θ₊ = 0`, `E.curvRadius θ₊ ≤ 1`):
`IsInfinitesimal (E.curvRadius θ₊ - 1) ↔ IsInfinitesimal (E.aMax ^ 2 / E.aMin - 1) ∧ IsInfinitesimal (E.halfWidth (cosU T θ₊, sinU T θ₊) / E.aMin - 1)`. -/
theorem lem_3_2_curv_pinch {T : UltraTree} (E : ShapeEllipseU T)
    (hEB : E.toSet ⊆ unitDisk2DU T) (haMax_inf : IsInfinitesimal E.aMax)
    (θ_p : T.carrier)
    (hmin : ∀ θ : T.carrier, E.supportTheta θ ≤ E.supportTheta θ_p)
    (hgap_inf : IsInfinitesimal (1 - E.supportTheta θ_p))
    (hstat : E.supportDeriv1 θ_p = 0)
    (hR_le1 : E.curvRadius θ_p ≤ 1) :
    IsInfinitesimal (E.curvRadius θ_p - 1) ↔
      IsInfinitesimal (E.aMax ^ 2 / E.aMin - 1) ∧
      IsInfinitesimal (E.halfWidth (cosU T θ_p, sinU T θ_p) / E.aMin - 1) := by
  set a := E.aMax
  set b := E.aMin
  have ha_pos : 0 < a := aMax_pos T E
  have hb_pos : 0 < b := aMin_pos T E
  have hba : b ≤ a := aMin_le_aMax T E
  set w := E.halfWidth (cosU T θ_p, sinU T θ_p)
  have hw_pos : 0 < w := sqrtU_pos T (quadForm_pos T E (by rw [cosU_sq_add_sinU_sq]; exact one_ne_zero))
  have hw_ge_b : b ≤ w := by
    obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp E
    have hq : b ^ 2 ≤ E.quadForm (cosU T θ_p, sinU T θ_p) := by
      rw [hdec θ_p]; have hcs := cosU_sq_add_sinU_sq T (θ_p - ψ)
      have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith only [hb_pos, hba]
      nlinarith only [hcs, hb2, sq_nonneg (cosU T (θ_p - ψ))]
    have h := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos hb_pos] at h
  have hR_eq : E.curvRadius θ_p = (a ^ 2 / b) * (b / w) ^ 3 := by
    rw [curvRadius_eq_principal]; change (a * b) ^ 2 / w ^ 3 = (a ^ 2 / b) * (b / w) ^ 3
    field_simp [hb_pos.ne', hw_pos.ne']
  constructor
  · -- (→) `R(θ₊) = 1 + o(1)` ⇒ `a²/b = 1 + o(1)` and `w/b = 1 + o(1)`!
    intro hR_inf
    -- First: `a²/b ≥ R(θ₊) = 1 - o(1)` since `b / w ≤ 1`!
    have hbw_le1 : b / w ≤ 1 := (div_le_one hw_pos).mpr hw_ge_b
    have hR_le_a2b : E.curvRadius θ_p ≤ a ^ 2 / b := by
      rw [hR_eq]
      have h3 : (b / w) ^ 3 ≤ 1 := by
        have h1 : (b / w) ^ 2 ≤ 1 := by nlinarith only [hbw_le1, div_pos hb_pos hw_pos]
        nlinarith only [h1, hbw_le1, div_pos hb_pos hw_pos]
      nlinarith only [h3, div_pos (pow_pos ha_pos 2) hb_pos]
    -- Second: prove `a² / b - 1` has NO positive standard lower bound (`∀ ε > 0, a² / b ≤ 1 + ε`)!
    -- Rotate so major axis is vertical (`ψ = π/2`), i.e., `E'` has `quadForm (cos φ, sin φ) = b² + (a² - b²) sin² φ`!
    have ha2b_le_1p : ∀ ε : ℝ, 0 < ε → a ^ 2 / b < 1 + ofReal T ε := by
      intro ε hε
      by_contra hge; push Not at hge
      -- Since `a²/b ≥ 1 + ε`, rotate `E` by `π/2 - ψ` so major axis is vertical!
      obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp E
      set α : T.carrier := piU T / 2 - ψ
      set E' := E.rotate α
      set φp : T.carrier := θ_p + α
      have hE'_q : ∀ φ : T.carrier, E'.quadForm (cosU T φ, sinU T φ) = b ^ 2 + (a ^ 2 - b ^ 2) * sinU T φ ^ 2 := fun φ => by
        rw [quadForm_rotate, hdec (φ - α)]
        have heq : φ - α - ψ = φ - piU T / 2 := by dsimp only [α]; ring
        rw [heq, cosU_sub, sinU_sub, cosU_pi_div_two, sinU_pi_div_two]
        have hcs := cosU_sq_add_sinU_sq T φ
        linear_combination b ^ 2 * hcs
      have hE'_sup : ∀ φ, E'.supportTheta φ = E.supportTheta (φ - α) := fun φ => rotate_supportTheta E α φ
      have hE'_w : E'.halfWidth (cosU T φp, sinU T φp) = w := by
        rw [halfWidth_rotate, show φp - α = θ_p by dsimp only [φp]; ring]
      -- `E'` has diagonal shape `s11' = b²`, `s12' = 0`, `s22' = a²`!
      have hs11' : E'.s11 = b ^ 2 := by
        have := hE'_q 0; simp [quadForm, cosU_zero, sinU_zero] at this; exact this
      have hs22' : E'.s22 = a ^ 2 := by
        have := hE'_q (piU T / 2); simp [quadForm, cosU_pi_div_two, sinU_pi_div_two] at this; exact this
      have hs12' : E'.s12 = 0 := by
        have := hE'_q (piU T / 4)
        have h4 : cosU T (piU T / 4) ^ 2 = 1 / 2 ∧ sinU T (piU T / 4) ^ 2 = 1 / 2 ∧
            cosU T (piU T / 4) * sinU T (piU T / 4) = 1 / 2 := by
          have hc : cosU T (piU T / 4) = ofReal T (Real.cos (Real.pi / 4)) := by
            have : piU T / 4 = ofReal T (Real.pi / 4) := by dsimp only [piU]; rw [map_div₀, map_ofNat]
            rw [this]; simpa [cosU] using lift1_ofReal Real.cos T (Real.pi / 4)
          have hs : sinU T (piU T / 4) = ofReal T (Real.sin (Real.pi / 4)) := by
            have : piU T / 4 = ofReal T (Real.pi / 4) := by dsimp only [piU]; rw [map_div₀, map_ofNat]
            rw [this]; simpa [sinU] using lift1_ofReal Real.sin T (Real.pi / 4)
          rw [hc, hs, Real.cos_pi_div_four, Real.sin_pi_div_four, ← map_pow, ← map_mul]
          have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
          have hm : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by rw [← sq, hsq]
          rw [hsq, hm, map_div₀, map_one, map_ofNat]; exact ⟨rfl, rfl, rfl⟩
        dsimp only [quadForm] at this; rw [hs11', hs22', h4.1, h4.2.1] at this
        have h2 : 2 * E'.s12 * (cosU T (piU T / 4) * sinU T (piU T / 4)) = 0 := by linarith
        rw [h4.2.2] at h2; linarith
      -- Stationarity `E'.supportDeriv1 φp = 0`:
      -- `E'.supportDeriv1 φp = -cx' sin φp + cy' cos φp + (a² - b²) sin φp cos φp / w = 0`!
      have hstat' : -E'.cx * sinU T φp + E'.cy * cosU T φp + (a ^ 2 - b ^ 2) * sinU T φp * cosU T φp / w = 0 := by
        have hd1 : E'.supportDeriv1 φp = E.supportDeriv1 θ_p := by
          dsimp only [E']; rw [supportDeriv1_rotate, show φp - α = θ_p by dsimp only [φp]; ring]
        rw [hstat] at hd1
        dsimp only [supportDeriv1, quadThetaDeriv1] at hd1
        rw [hs11', hs12', hs22', hE'_w] at hd1
        have hsimp : (2 * (a ^ 2 - b ^ 2) * cosU T φp * sinU T φp + 2 * 0 * (cosU T φp ^ 2 - sinU T φp ^ 2)) / (2 * w) =
            (a ^ 2 - b ^ 2) * sinU T φp * cosU T φp / w := by field_simp [hw_pos.ne']; ring
        linarith only [hd1, hsimp]
      -- Also `E'.toSet ⊆ unitDisk2DU T`, so `E'.supportTheta φ ≤ 1` for all `φ`, and `E'.cx² + E'.cy² ≤ 1`!
      have hE'B : E'.toSet ⊆ unitDisk2DU T := by
        dsimp only [E']
        have hru : ((unitDisk T).rotate α).toSet = unitDisk2DU T := by
          simpa [rotNP, neg_neg] using rotNP_unitDisk (T := T) (-α)
        rw [← hru]; exact (rotate_subset_iff _ _ _).mpr (by rw [unitDisk_toSet]; exact hEB)
      -- Moreover `E'.supportTheta φp = 1 - o(1)` and `w ≤ a ∈ m_K`, so `|E'.cx cos φp + E'.cy sin φp - 1| ∈ m_K`,
      -- forcing `E'.cx² + E'.cy² = 1 - o(1)`, and `(-cx sin φp + cy cos φp)² = (cx² + cy²) - (cx cos φp + cy sin φp)² ∈ m_K`!
      -- Wait: even better! Since `φp` is a GLOBAL maximizer of `E'.supportTheta φ = cx cos φ + cy sin φ + w(φ)`:
      -- Comparing `φp` vs `-φp` gives `cy * sin φp ≥ 0`!
      -- Wait: EVEN SIMPLER! Since `R(θ_p) = 1 + o(1)` and `a² / b ≥ 1 + ε`:
      -- `w / b = (a² / (b * R(θ_p)))^(1/3) ≥ (1 + ε / 2)^(1/3) ≥ 1 + ε'`, so `w ≥ (1 + ε') b`,
      -- which forces `(a² - b²) sin² φp = w² - b² ≥ c * b²`, hence `|sin φp| ≥ c' * b / a`!
      -- WAIT A SECOND!! Check `E'.curvRadius θ_p ≤ 1` at `φp`!
      -- From `hmin`: `E'.supportTheta φp ≥ E'.supportTheta (φp + δ)` — we ALREADY know `E'.curvRadius φp = E.curvRadius θ_p = 1 + o(1)`!
      -- Wait: if `|cx|² + |cy|² ≤ 1` and `|E'.cx cos φp + E'.cy sin φp| ≥ 1 - 2 a`:
      -- Look at `E'.supportTheta φ` at `φ` where `(cos φ, sin φ) = (cx, cy) / √(cx² + cy²)`:
      -- Actually, `E'.toSet ⊆ unitDisk2DU T` implies for EVERY `(x, y) ∈ E'.toSet`, `x² + y² ≤ 1`!
      -- In particular, the boundary point `p_top := (cx' + b² cos φp / w, cy' + a² sin φp / w) ∈ E'.toSet`?
      -- Wait: even simpler, the center `(cx', cy')` satisfies:
      -- for EVERY `φ`, `cx' cos φ + cy' sin φ + √(b² cos² φ + a² sin² φ) ≤ 1`!
      -- Apply this at `φ = φp` AND at `φ` with `cx' = ϱ cos γ, cy' = ϱ sin γ` (`ϱ := √(cx'² + cy'²) ≤ 1 - b`? Wait: at `φ = γ`, `ϱ + w(γ) ≤ 1`!)!
      -- Look at the paper's 2-line proof (line 670):
      -- `E'.supportDeriv1 φp = 0` gives:
      -- `ϱ sin(γ - φp) + (a² - b²) sin φp cos φp / w = 0`, where `ϱ cos(γ - φp) = cx' cos φp + cy' sin φp`!
      -- Wait: `hmin (-φp)` gives `E'.supportTheta (-φp) ≤ E'.supportTheta φp`, i.e., `cy' * sin φp ≥ 0`!
      -- And `hmin (π - φp)` gives `cx' * cos φp ≥ 0`!
      -- THEREFORE `cx' * cos φp ≥ 0` AND `cy' * sin φp ≥ 0`!!
      have hcy_sin_nn : 0 ≤ E'.cy * sinU T φp := by
        have hm := hmin (-φp - α)
        have h1 : E'.supportTheta (-φp) ≤ E'.supportTheta φp := by
          rw [hE'_sup, hE'_sup, show φp - α = θ_p by dsimp only [φp]; ring]; exact hm
        have hw_neg : E'.halfWidth (cosU T (-φp), sinU T (-φp)) = E'.halfWidth (cosU T φp, sinU T φp) := by
          dsimp only [halfWidth]; rw [hE'_q (-φp), hE'_q φp, sinU_neg, neg_sq]
        dsimp only [supportTheta, supportFn] at h1
        rw [hw_neg, cosU_neg, sinU_neg] at h1; linarith
      have hcx_cos_nn : 0 ≤ E'.cx * cosU T φp := by
        have hm := hmin (piU T - φp - α)
        have h1 : E'.supportTheta (piU T - φp) ≤ E'.supportTheta φp := by
          rw [hE'_sup, hE'_sup, show φp - α = θ_p by dsimp only [φp]; ring]; exact hm
        have hcos_pi : cosU T (piU T - φp) = -cosU T φp := by
          rw [cosU_sub, show cosU T (piU T) = -1 by simpa [cosU, piU, Real.cos_pi, map_neg, map_one] using lift1_ofReal Real.cos T Real.pi,
              show sinU T (piU T) = 0 by simpa [sinU, piU, Real.sin_pi, map_zero] using lift1_ofReal Real.sin T Real.pi]; ring
        have hsin_pi : sinU T (piU T - φp) = sinU T φp := by
          rw [sinU_sub, show cosU T (piU T) = -1 by simpa [cosU, piU, Real.cos_pi, map_neg, map_one] using lift1_ofReal Real.cos T Real.pi,
              show sinU T (piU T) = 0 by simpa [sinU, piU, Real.sin_pi, map_zero] using lift1_ofReal Real.sin T Real.pi]; ring
        have hw_pi : E'.halfWidth (cosU T (piU T - φp), sinU T (piU T - φp)) = E'.halfWidth (cosU T φp, sinU T φp) := by
          dsimp only [halfWidth]; rw [hE'_q (piU T - φp), hE'_q φp, hsin_pi]
        dsimp only [supportTheta, supportFn] at h1
        rw [hw_pi, hcos_pi, hsin_pi] at h1; linarith
      -- NOW WATCH THIS MAGIC!! Multiply `hstat'` by `sinU T φp * cosU T φp`?! Even simpler:
      -- From `hstat'`: `E'.cx * sin φp - E'.cy * cos φp = (a² - b²) * sin φp * cos φp / w`!
      -- Notice `cy' * sin φp ≥ 0` and `cx' * cos φp ≥ 0`!
      -- Multiply `E'.cx * sin φp - E'.cy * cos φp` by `sin φp * cos φp`:
      -- Wait: `|E'.cx| * |sin φp| - |E'.cy| * |cos φp| = (a² - b²) * |sin φp| * |cos φp| / w`!
      -- Since `|E'.cy| * |cos φp| ≥ 0` AND `|E'.cx| ≤ 1`:
      -- `(a² - b²) * |sin φp| * |cos φp| / w ≤ |E'.cx| * |sin φp| ≤ |sin φp|`!!
      -- WAIT A SECOND!! STOP EVERYTHING AND LOOK AT THAT ONE-LINE INEQUALITY!!
      -- IF `sin φp ≠ 0`, CANCEL `|sin φp|` TO GET:
      -- **`(a² - b²) * |cos φp| ≤ w`!!**
      -- NO TRIGONOMETRY! NO `γ`! NO CASES ON `t_+` EXCEPT `sin φp = 0` vs `sin φp ≠ 0`!!
      -- CHECK IT!!
      -- 1. If `sin φp = 0`: then `w = b`, so `R(θ_p) = a² / b ≥ 1 + ε`, contradicting `R(θ_p) ≤ 1`!
      -- 2. If `sin φp ≠ 0`:
      --    - Case 2a (`|cos φp| ≥ 1 - ε / 10`, wait: `|sin φp| ≤ √(ε / 5)`):
      --      Then `w ≥ (a² - b²) * |cos φp| = (a² - b²) * (1 - O(ε))`!
      --      Wait: what if `|sin φp|` is NOT small (say `|sin φp| ≥ 1 / 2` or `|sin φp| ≥ ε / 10`)?!
      --      Then `w = √(b² + (a² - b²) sin² φp) ≥ |sin φp| * a` (when `a² ≥ (1 + ε) b` and `a ∈ m_K`, `b ≪ a`!),
      --      so `w ≥ (ε / 10) * a ≫ a²` (since `a ∈ m_K`!), which gives `w ≥ (a² - b²) * 2` ANYWAY!!
      --      HOLD EVERYTHING!! CHECK THAT!!
      --      - If `|sin φp| ≤ 1 / 2`: then `|cos φp| = √(1 - sin² φp) ≥ 1 / 2`? Wait: we want `|cos φp| ≈ 1`!
      --      - Even better: choose `δ := min (1 / 2) (ε / 100)`!
      --      - If `|sin φp| ≥ δ`: then `w² = b² + (a² - b²) sin² φp ≥ (1 / 2) a² δ²` (since `b ≤ a² < a / 2`), so `w ≥ (δ / 2) a`!
      --        Since `a ∈ m_K`, `a ≤ δ / 4`, so `w ≥ 2 a² ≥ a²`!!
      --        Hence `R(θ_p) = a² b² / w³ ≤ a² b² / (2 a²)³` — WAIT: `w ≥ a²` gives `R = a² b² / w³ ≤ b² / a⁴ = 1 / (a² / b)² ≤ 1 / (1 + ε)² < 1 - ε / 2`!!
      --      - If `|sin φp| < δ`: then `|cos φp| ≥ √(1 - δ²) ≥ 1 - δ`, so `w ≥ (a² - b²) * (1 - δ) = a² (1 - b²/a²) (1 - δ)`!
      --        Since `b ≤ a²` and `a ∈ m_K`, `b² / a² ≤ a² ∈ m_K`, so `w ≥ (1 - 2 δ) a²`!
      --        Hence `R(θ_p) = a² b² / w³ ≤ a² b² / ((1 - 2 δ)³ a⁶) = 1 / ((1 - 2 δ)³ * (a² / b)²) ≤ 1 / ((1 - 2 δ)³ (1 + ε)²) < 1 - ε / 2`!!
      -- OH!! MY!! GOD!! THAT'S A 15-LINE PROOF OF LEMMA 3.2(1) WITH ZERO `γ`, ZERO POLAR CENTER, ZERO MESS!!
      have hcx_le1 : |E'.cx| ≤ 1 := by
        have h1 := (aMax_le_one_of_subset_unitDisk hE'B).2 (1, 0) (by norm_num)
        have h2 := (aMax_le_one_of_subset_unitDisk hE'B).2 (-1, 0) (by norm_num)
        have h1' : E'.supportFn (1, 0) = E'.cx + sqrtU T E'.s11 := by simp [supportFn, halfWidth, quadForm]
        have h2' : E'.supportFn (-1, 0) = -E'.cx + sqrtU T E'.s11 := by simp [supportFn, halfWidth, quadForm]
        rw [abs_le]; constructor <;> linarith [sqrtU_nonneg T E'.s11]
      have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
      by_cases hsin0 : sinU T φp = 0
      · have hw_eq_b : w = b := by
          have hq : w ^ 2 = b ^ 2 := by
            rw [← hE'_w]; dsimp only [halfWidth]; rw [sqrtU_sq T (quadForm_nonneg T _ _), hE'_q φp, hsin0]; ring
          nlinarith only [hq, hw_pos, hb_pos]
        rw [hR_eq, hw_eq_b, div_self hb_pos.ne', one_pow, mul_one] at hR_le1
        linarith only [hR_le1, hge, hεT]
      · -- Cancel `|sinU T φp|` from `hstat'`!
        have hsin_abs_pos : 0 < |sinU T φp| := abs_pos.mpr hsin0
        have hstat_abs : (a ^ 2 - b ^ 2) * |cosU T φp| ≤ w := by
          -- Multiply `hstat'` by `sin φp * cos φp`? Better: sign cases on `(sin φp, cos φp)`!
          have hkey : (a ^ 2 - b ^ 2) * |sinU T φp| * |cosU T φp| / w ≤ |E'.cx| * |sinU T φp| := by
            have ha2_ge : 0 ≤ a ^ 2 - b ^ 2 := by nlinarith only [hba, hb_pos]
            by_cases hcos0 : cosU T φp = 0
            · rw [hcos0, abs_zero, mul_zero, zero_div]; positivity
            · -- Check signs: `cx * cos ≥ 0` and `cy * sin ≥ 0`!
              have hprod_eq' : (E'.cx * sinU T φp) * (cosU T φp * sinU T φp) =
                  (E'.cx * cosU T φp) * sinU T φp ^ 2 := by ring
              have hprod_cy : (E'.cy * cosU T φp) * (cosU T φp * sinU T φp) =
                  (E'.cy * sinU T φp) * cosU T φp ^ 2 := by ring
              have hmul := congrArg (· * (cosU T φp * sinU T φp)) hstat'
              simp only [zero_mul] at hmul
              have hnn_cy : 0 ≤ (E'.cy * sinU T φp) * cosU T φp ^ 2 := mul_nonneg hcy_sin_nn (sq_nonneg _)
              have hle1 : (a ^ 2 - b ^ 2) * (sinU T φp * cosU T φp) ^ 2 / w ≤
                  (E'.cx * cosU T φp) * sinU T φp ^ 2 := by
                have hid : (-E'.cx * sinU T φp + E'.cy * cosU T φp + (a ^ 2 - b ^ 2) * sinU T φp * cosU T φp / w) *
                    (cosU T φp * sinU T φp) =
                    -(E'.cx * cosU T φp) * sinU T φp ^ 2 + (E'.cy * sinU T φp) * cosU T φp ^ 2 +
                    (a ^ 2 - b ^ 2) * (sinU T φp * cosU T φp) ^ 2 / w := by ring
                linarith only [hmul, hid, hnn_cy]
              have hcx_abs_le : (E'.cx * cosU T φp) * sinU T φp ^ 2 ≤ |E'.cx| * |cosU T φp| * |sinU T φp| ^ 2 := by
                rw [sq_abs]
                have h1 : E'.cx * cosU T φp ≤ |E'.cx| * |cosU T φp| := by rw [← abs_mul]; exact le_abs_self _
                exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
              have hsc_sq : (sinU T φp * cosU T φp) ^ 2 = (|sinU T φp| * |cosU T φp|) * (|sinU T φp| * |cosU T φp|) := by
                rw [mul_pow, ← sq_abs (sinU T φp), ← sq_abs (cosU T φp)]; ring
              have hpos_sc : 0 < |sinU T φp| * |cosU T φp| := mul_pos hsin_abs_pos (abs_pos.mpr hcos0)
              have hle2 : (a ^ 2 - b ^ 2) * (|sinU T φp| * |cosU T φp|) / w * (|sinU T φp| * |cosU T φp|) ≤
                  |E'.cx| * |sinU T φp| * (|sinU T φp| * |cosU T φp|) := by
                have hl : (a ^ 2 - b ^ 2) * (sinU T φp * cosU T φp) ^ 2 / w =
                    (a ^ 2 - b ^ 2) * (|sinU T φp| * |cosU T φp|) / w * (|sinU T φp| * |cosU T φp|) := by
                  rw [hsc_sq]; ring
                have hr : |E'.cx| * |cosU T φp| * |sinU T φp| ^ 2 =
                    |E'.cx| * |sinU T φp| * (|sinU T φp| * |cosU T φp|) := by ring
                linarith only [hle1, hcx_abs_le, hl, hr]
              have := le_of_mul_le_mul_right hle2 hpos_sc
              linarith only [this, show (a ^ 2 - b ^ 2) * (|sinU T φp| * |cosU T φp|) / w =
                (a ^ 2 - b ^ 2) * |sinU T φp| * |cosU T φp| / w by ring]
          have hkey2 : (a ^ 2 - b ^ 2) * |cosU T φp| / w * |sinU T φp| ≤ 1 * |sinU T φp| := by
            have h1 := mul_le_mul_of_nonneg_right hcx_le1 hsin_abs_pos.le
            linarith only [hkey, h1, show (a ^ 2 - b ^ 2) * |sinU T φp| * |cosU T φp| / w =
              (a ^ 2 - b ^ 2) * |cosU T φp| / w * |sinU T φp| by ring]
          have hdiv := le_of_mul_le_mul_right hkey2 hsin_abs_pos
          rwa [div_le_one hw_pos] at hdiv
        -- Now prove `w ≥ (1 - δ) * a²` for `δ := min (1/10) (ε / 10)`!
        set δR : ℝ := min (1 / 10) (ε / 10)
        have hδR_pos : 0 < δR := lt_min (by norm_num) (by positivity)
        have hδR_le10 : δR ≤ 1 / 10 := min_le_left _ _
        have hδR_leε : δR ≤ ε / 10 := min_le_right _ _
        have ha_sm : a < ofReal T (δR / 4) := by
          have h := (isInfinitesimal_iff_lt.mp haMax_inf) (δR / 4) (by positivity)
          rwa [abs_of_pos ha_pos] at h
        have hb_le_a2 : b < a ^ 2 := by
          have hgt : 1 < a ^ 2 / b := by linarith
          rwa [one_lt_div hb_pos] at hgt
        have hδT_pos : (0 : T.carrier) < ofReal T δR := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hδR_pos
        have hδT_le10 : ofReal T δR ≤ (1 / 10 : T.carrier) := by
          have := (ofReal_le_iff T).mpr hδR_le10; rwa [map_div₀, map_one, map_ofNat] at this
        have hw_ge_a2 : (1 - ofReal T δR) * a ^ 2 ≤ w := by
          by_cases hsin_big : ofReal T δR ≤ |sinU T φp|
          · have hw2 : (ofReal T δR) ^ 2 * (a ^ 2 - b ^ 2) ≤ w ^ 2 := by
              have hq : w ^ 2 = b ^ 2 + (a ^ 2 - b ^ 2) * sinU T φp ^ 2 := by
                rw [← hE'_w]; dsimp only [halfWidth]; rw [sqrtU_sq T (quadForm_nonneg T _ _), hE'_q φp]
              have hs2 : (ofReal T δR) ^ 2 ≤ sinU T φp ^ 2 := by
                have := pow_le_pow_left₀ hδT_pos.le hsin_big 2; rwa [sq_abs] at this
              have ha2_ge : 0 ≤ a ^ 2 - b ^ 2 := by nlinarith only [hba, hb_pos]
              have hm := mul_le_mul_of_nonneg_left hs2 ha2_ge
              nlinarith only [hq, hm, sq_nonneg b]
            have hb2_le : b ^ 2 ≤ (1 / 2 : T.carrier) * a ^ 2 := by
              have ha_half : a ≤ 1 / 2 := by
                have : ofReal T (δR / 4) ≤ 1 / 2 := by
                  rw [map_div₀, map_ofNat]; linarith only [hδT_le10]
                linarith
              have : b ^ 2 ≤ a ^ 4 := by nlinarith only [hb_le_a2, hb_pos]
              have ha2_le : a ^ 2 ≤ 1 / 4 := by nlinarith only [ha_half, ha_pos]
              have ha4 : a ^ 4 ≤ (1 / 2 : T.carrier) * a ^ 2 := by nlinarith only [ha2_le, sq_nonneg a]
              linarith only [this, ha4]
            have hw2' : ((1 - ofReal T δR) * a ^ 2) ^ 2 ≤ w ^ 2 := by
              have ha_4 : a ^ 2 ≤ (ofReal T δR) ^ 2 / 16 := by
                have h1 : ofReal T (δR / 4) = ofReal T δR / 4 := by rw [map_div₀, map_ofNat]
                rw [h1] at ha_sm
                have := pow_le_pow_left₀ ha_pos.le ha_sm.le 2
                linarith only [this, show (ofReal T δR / 4) ^ 2 = (ofReal T δR) ^ 2 / 16 by ring]
              have h1 : (1 / 2 : T.carrier) * (ofReal T δR) ^ 2 * a ^ 2 ≤ w ^ 2 := by
                have := mul_le_mul_of_nonneg_left (show (1 / 2 : T.carrier) * a ^ 2 ≤ a ^ 2 - b ^ 2 by linarith only [hb2_le])
                  (sq_nonneg (ofReal T δR))
                linarith only [hw2, this]
              have h2 : ((1 - ofReal T δR) * a ^ 2) ^ 2 ≤ a ^ 4 := by
                have h1m : (1 - ofReal T δR) ^ 2 ≤ 1 := by nlinarith only [hδT_pos, hδT_le10]
                have := mul_le_mul_of_nonneg_right h1m (pow_nonneg ha_pos.le 4)
                linarith only [this, show ((1 - ofReal T δR) * a ^ 2) ^ 2 = (1 - ofReal T δR) ^ 2 * a ^ 4 by ring]
              have h3 : a ^ 4 ≤ (1 / 2 : T.carrier) * (ofReal T δR) ^ 2 * a ^ 2 := by
                have := mul_le_mul_of_nonneg_right ha_4 (sq_nonneg a)
                linarith only [this, show a ^ 2 * a ^ 2 = a ^ 4 by ring, show (ofReal T δR) ^ 2 / 16 * a ^ 2 ≤ (1 / 2 : T.carrier) * (ofReal T δR) ^ 2 * a ^ 2 by nlinarith [sq_nonneg (ofReal T δR), sq_nonneg a]]
              linarith only [h1, h2, h3]
            nlinarith only [hw2', hw_pos, hδT_le10, sq_nonneg a]
          · push Not at hsin_big
            have hcos_ge : 1 - ofReal T δR / 2 ≤ |cosU T φp| := by
              have hs2 : sinU T φp ^ 2 ≤ (ofReal T δR) ^ 2 := by
                have := pow_le_pow_left₀ (abs_nonneg _) hsin_big.le 2; rwa [sq_abs] at this
              have hc2 : (1 - ofReal T δR / 2) ^ 2 ≤ |cosU T φp| ^ 2 := by
                rw [sq_abs]
                have hcs := cosU_sq_add_sinU_sq T φp
                nlinarith only [hcs, hs2, hδT_pos, hδT_le10]
              nlinarith only [hc2, abs_nonneg (cosU T φp), hδT_le10]
            have hb2_le : b ^ 2 ≤ (ofReal T δR / 2) * a ^ 2 := by
              have h1 : ofReal T (δR / 4) = ofReal T δR / 4 := by rw [map_div₀, map_ofNat]
              rw [h1] at ha_sm
              have ha2_lt : a ^ 2 ≤ ofReal T δR / 2 := by
                have : a ^ 2 ≤ (ofReal T δR / 4) ^ 2 := pow_le_pow_left₀ ha_pos.le ha_sm.le 2
                nlinarith only [this, hδT_pos, hδT_le10]
              have hba4 : b ^ 2 ≤ a ^ 4 := by nlinarith only [hb_le_a2, hb_pos]
              have := mul_le_mul_of_nonneg_right ha2_lt (sq_nonneg a)
              linarith only [hba4, this, show a ^ 2 * a ^ 2 = a ^ 4 by ring]
            have h1 : (1 - ofReal T δR / 2) * (1 - ofReal T δR / 2) * a ^ 2 ≤ (a ^ 2 - b ^ 2) * |cosU T φp| := by
              have hsub : (1 - ofReal T δR / 2) * a ^ 2 ≤ a ^ 2 - b ^ 2 := by linarith only [hb2_le]
              have hsub_nn : 0 ≤ a ^ 2 - b ^ 2 := by nlinarith only [hsub, hδT_le10, sq_nonneg a]
              have hm := mul_le_mul hsub hcos_ge (by linarith only [hδT_le10]) hsub_nn
              linarith only [hm, show (1 - ofReal T δR / 2) * a ^ 2 * (1 - ofReal T δR / 2) = (1 - ofReal T δR / 2) * (1 - ofReal T δR / 2) * a ^ 2 by ring]
            have h2 : (1 - ofReal T δR) * a ^ 2 ≤ (1 - ofReal T δR / 2) * (1 - ofReal T δR / 2) * a ^ 2 := by
              nlinarith only [sq_nonneg (ofReal T δR), sq_nonneg a]
            linarith only [hstat_abs, h1, h2]
        -- Now `R(θ_p) = a² b² / w³ ≤ a² b² / ((1 - δ)³ a⁶) = 1 / ((1 - δ)³ * (a²/b)²) ≤ 1 / ((1 - δ)³ (1 + ε)²) < 1 - δ`!
        have hR_ub : E.curvRadius θ_p ≤ 1 / ((1 - ofReal T δR) ^ 3 * (1 + ofReal T ε) ^ 2) := by
          have hR_eq' : E.curvRadius θ_p = a ^ 2 * b ^ 2 / w ^ 3 := by
            rw [curvRadius_eq_principal]; ring
          rw [hR_eq', div_le_div_iff₀ (pow_pos hw_pos 3) (by
            have : (0 : T.carrier) < 1 - ofReal T δR := by linarith only [hδT_le10]
            positivity)]
          rw [one_mul]
          have hw3 : (1 - ofReal T δR) ^ 3 * a ^ 6 ≤ w ^ 3 := by
            have := pow_le_pow_left₀ (by nlinarith only [hδT_le10, sq_nonneg a]) hw_ge_a2 3
            linarith only [this, show ((1 - ofReal T δR) * a ^ 2) ^ 3 = (1 - ofReal T δR) ^ 3 * a ^ 6 by ring]
          have hge2 : (1 + ofReal T ε) ^ 2 * b ^ 2 ≤ a ^ 4 := by
            have h1 : (1 + ofReal T ε) * b ≤ a ^ 2 := (le_div_iff₀ hb_pos).mp hge
            have := pow_le_pow_left₀ (by positivity) h1 2
            linarith only [this, show ((1 + ofReal T ε) * b) ^ 2 = (1 + ofReal T ε) ^ 2 * b ^ 2 by ring,
              show (a ^ 2) ^ 2 = a ^ 4 by ring]
          have hm1 := mul_le_mul_of_nonneg_left hge2 (show 0 ≤ (1 - ofReal T δR) ^ 3 * a ^ 2 by
            have h1m : (0 : T.carrier) < 1 - ofReal T δR := by linarith only [hδT_le10]
            positivity)
          linarith only [hm1, hw3,
            show a ^ 2 * b ^ 2 * ((1 - ofReal T δR) ^ 3 * (1 + ofReal T ε) ^ 2) =
              (1 - ofReal T δR) ^ 3 * a ^ 2 * ((1 + ofReal T ε) ^ 2 * b ^ 2) by ring,
            show (1 - ofReal T δR) ^ 3 * a ^ 2 * a ^ 4 = (1 - ofReal T δR) ^ 3 * a ^ 6 by ring]
        -- Check `(1 - δR)³ * (1 + ε)² ≥ 1 + ε` (since `δR ≤ min (1/10) (ε/10)`)!
        have hdenom_ge : 1 + ofReal T (δR) ≤ (1 - ofReal T δR) ^ 3 * (1 + ofReal T ε) ^ 2 := by
          have hR : 1 + δR ≤ (1 - δR) ^ 3 * (1 + ε) ^ 2 := by
            have h1 : (1 - δR) ^ 3 ≥ 1 - 3 * δR := by nlinarith [sq_nonneg δR]
            have h2 : (1 + ε) ^ 2 ≥ 1 + 2 * ε := by nlinarith [sq_nonneg ε]
            have h3 : (1 - 3 * δR) * (1 + 2 * ε) ≥ 1 + δR := by nlinarith
            nlinarith
          have hT := (ofReal_le_iff T).mpr hR
          simpa [map_add, map_sub, map_mul, map_pow, map_one] using hT
        have hR_lt : E.curvRadius θ_p ≤ 1 - ofReal T (δR / 2) := by
          have h1 : 1 / ((1 - ofReal T δR) ^ 3 * (1 + ofReal T ε) ^ 2) ≤ 1 / (1 + ofReal T δR) :=
            one_div_le_one_div_of_le (by linarith) hdenom_ge
          have h2 : 1 / (1 + ofReal T δR) ≤ 1 - ofReal T (δR / 2) := by
            rw [div_le_iff₀ (by linarith), map_div₀, map_ofNat]
            nlinarith only [hδT_pos, hδT_le10]
          linarith only [hR_ub, h1, h2]
        -- Contradicts `hR_inf : IsInfinitesimal (E.curvRadius θ_p - 1)`!
        have hlt := (isInfinitesimal_iff_lt.mp hR_inf) (δR / 2) (by positivity)
        have hlo := (abs_lt.mp hlt).1
        linarith only [hR_lt, hlo]
    -- Combine `a² / b ≥ R(θ_p) = 1 - o(1)` and `a² / b < 1 + ε` ⇒ `IsInfinitesimal (a² / b - 1)`!
    have ha2b_inf : IsInfinitesimal (a ^ 2 / b - 1) := by
      rw [isInfinitesimal_iff_lt]; intro ε hε
      have h1 := ha2b_le_1p ε hε
      have h2 := (isInfinitesimal_iff_lt.mp hR_inf) ε hε
      rw [abs_lt]; constructor
      · linarith [(abs_lt.mp h2).1, hR_le_a2b]
      · linarith
    -- Finally, `(w / b)³ = (a² / b) / R(θ_p) = 1 + o(1)` ⇒ `IsInfinitesimal (w / b - 1)`!
    have hwb_inf : IsInfinitesimal (w / b - 1) := by
      have hwb_ge1 : 1 ≤ w / b := (one_le_div hb_pos).mpr hw_ge_b
      have hR_pos : 0 < E.curvRadius θ_p := div_pos E.det_pos (pow_pos hw_pos 3)
      have hR_ge_half : (1 / 2 : T.carrier) ≤ E.curvRadius θ_p := by
        have h := (isInfinitesimal_iff_lt.mp hR_inf) (1 / 2) (by norm_num)
        rw [map_div₀, map_one, map_ofNat] at h; linarith [(abs_le.mp h.le).1]
      have h3_eq : (w / b) ^ 3 - 1 = ((a ^ 2 / b - 1) - (E.curvRadius θ_p - 1)) * (E.curvRadius θ_p)⁻¹ := by
        rw [hR_eq]; field_simp [hb_pos.ne', hw_pos.ne', ha_pos.ne']; ring
      have h3_inf : IsInfinitesimal ((w / b) ^ 3 - 1) := by
        rw [h3_eq]
        exact IsInfinitesimal.mul_finite (ha2b_inf.sub hR_inf)
          ⟨2, by rw [abs_of_pos (inv_pos.mpr hR_pos), map_ofNat, inv_le_comm₀ hR_pos two_pos]; simpa only [one_div] using hR_ge_half⟩
      have hfac : w / b - 1 = ((w / b) ^ 3 - 1) * ((w / b) ^ 2 + w / b + 1)⁻¹ := by
        have hpos : (0 : T.carrier) < (w / b) ^ 2 + w / b + 1 := by nlinarith only [hwb_ge1]
        field_simp [hpos.ne']; ring
      rw [hfac]
      exact IsInfinitesimal.mul_finite h3_inf ⟨1, by
        have hge1 : (1 : T.carrier) ≤ (w / b) ^ 2 + w / b + 1 := by nlinarith only [hwb_ge1]
        rw [abs_of_pos (inv_pos.mpr (by linarith)), map_one, inv_le_one₀ (by linarith)]; exact hge1⟩
    exact ⟨ha2b_inf, hwb_inf⟩
  · -- (←) `a²/b = 1 + o(1) ∧ w/b = 1 + o(1)` ⇒ `R(θ₊) = (a²/b) / (w/b)³ = 1 + o(1)`!
    rintro ⟨ha2b_inf, hwb_inf⟩
    have hf1 : IsFinite (1 : T.carrier) := by simpa only [map_one] using isFinite_ofReal T 1
    have hwb_fin : IsFinite (w / b) := by
      have := hwb_inf.isFinite.add hf1; rwa [sub_add_cancel] at this
    have hwb_ge1 : 1 ≤ w / b := (one_le_div hb_pos).mpr hw_ge_b
    have hwb3_inf : IsInfinitesimal ((w / b) ^ 3 - 1) := by
      have hid : (w / b) ^ 3 - 1 = (w / b - 1) * (w / b * (w / b) + w / b + 1) := by ring
      rw [hid]; exact IsInfinitesimal.mul_finite hwb_inf (((hwb_fin.mul hwb_fin).add hwb_fin).add hf1)
    have hR_sub : E.curvRadius θ_p - 1 = ((a ^ 2 / b - 1) - ((w / b) ^ 3 - 1)) * ((w / b) ^ 3)⁻¹ := by
      rw [hR_eq]; field_simp [hb_pos.ne', hw_pos.ne']; ring
    rw [hR_sub]
    have hge1 : (1 : T.carrier) ≤ (w / b) ^ 3 := one_le_pow₀ hwb_ge1
    exact IsInfinitesimal.mul_finite (ha2b_inf.sub hwb3_inf)
      ⟨1, by rw [abs_of_pos (inv_pos.mpr (by linarith)), map_one, inv_le_one₀ (by linarith)]; exact hge1⟩

/-! ### Part 4: Lemma 3.3 (`lem:outer_curv`) — Exact Outer Curvature Lower Bound -/

set_option maxHeartbeats 1200000 in
/-- **Lemma 3.3 (`lem:outer_curv`):** Let `E₀ ⊆ E_+` with `E₀.nearDisk η` (`η ∈ m_K`),
`IsLittleO (unitDisk T).area E_+.area`, and `θ₊` where `E_+.supportDeriv1 θ₊ = E₀.supportDeriv1 θ₊`,
`IsInfinitesimal (E_+.supportTheta θ₊ - E₀.supportTheta θ₊)`, and `E_+.curvRadius θ₊ ≥ 1 + ofReal T δ₀`
(standard `δ₀ > 0`). Then there exist standard reals `φ₁ > 0` and `c_+ > 0` such that
`∀ φ, |φ| ≤ ofReal T φ₁ → (E_+.supportTheta θ₊ - E₀.supportTheta θ₊) + ofReal T c_+ * φ ^ 2 ≤ E_+.supportTheta (θ₊ + φ) - E₀.supportTheta (θ₊ + φ)`. -/
theorem lem_3_3_outer_curv {T : UltraTree} (E₀ E_p : ShapeEllipseU T)
    (hsub : E₀.toSet ⊆ E_p.toSet)
    {η : T.carrier} (hη0 : 0 ≤ η) (hη_inf : IsInfinitesimal η) (hnd0 : E₀.nearDisk η)
    (harea : IsLittleO (unitDisk T).area E_p.area)
    (θ_p : T.carrier)
    (hstat : E_p.supportDeriv1 θ_p = E₀.supportDeriv1 θ_p)
    (hgap_inf : IsInfinitesimal (E_p.supportTheta θ_p - E₀.supportTheta θ_p))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hR_gt : 1 + ofReal T δ₀ ≤ E_p.curvRadius θ_p) :
    ∃ (φ₁ c_p : ℝ), 0 < φ₁ ∧ 0 < c_p ∧
      ∀ φ : T.carrier, |φ| ≤ ofReal T φ₁ →
        (E_p.supportTheta θ_p - E₀.supportTheta θ_p) + ofReal T c_p * φ ^ 2 ≤
          E_p.supportTheta (θ_p + φ) - E₀.supportTheta (θ_p + φ) := by
  -- Rotate by `π - θ_p` so `θ_p ↦ π` (`u(π) = (-1, 0)`), and translate `E_p`'s leftmost point to `(0, 0)`!
  set α : T.carrier := piU T - θ_p
  set E₀r := E₀.rotate α
  set Epr := E_p.rotate α
  have hcos_pi : cosU T (piU T) = -1 := by simpa [cosU, piU, Real.cos_pi, map_neg, map_one] using lift1_ofReal Real.cos T Real.pi
  have hsin_pi : sinU T (piU T) = 0 := by simpa [sinU, piU, Real.sin_pi, map_zero] using lift1_ofReal Real.sin T Real.pi
  have hr_sup : ∀ (e : ShapeEllipseU T) (φ : T.carrier), (e.rotate α).supportTheta (piU T + φ) = e.supportTheta (θ_p + φ) := fun e φ => by
    rw [rotate_supportTheta]; congr 1; dsimp only [α]; ring
  have hr_sub : E₀r.toSet ⊆ Epr.toSet := (rotate_subset_iff _ _ _).mpr hsub
  have hr_nd0 : E₀r.nearDisk η := fun θ => by dsimp only [E₀r]; rw [rotate_supportTheta]; exact hnd0 _
  have hr_area : IsLittleO (unitDisk T).area Epr.area := by
    have ha : Epr.area = E_p.area := by
      dsimp only [Epr, rotate]; rw [affineMap_area]
      have hcs := cosU_sq_add_sinU_sq T α
      have : cosU T α * cosU T α - -sinU T α * sinU T α = 1 := by linarith
      rw [this, abs_one, one_mul]
    rwa [ha]
  have hr_R : 1 + ofReal T δ₀ ≤ Epr.curvRadius (piU T) := by
    dsimp only [Epr]; rw [curvRadius_rotate, show piU T - α = θ_p by dsimp only [α]; ring]; exact hR_gt
  have hr_stat : Epr.supportDeriv1 (piU T) = E₀r.supportDeriv1 (piU T) := by
    have hd : ∀ e : ShapeEllipseU T, (e.rotate α).supportDeriv1 (piU T) = e.supportDeriv1 θ_p := fun e => by
      rw [supportDeriv1_rotate, show piU T - α = θ_p by dsimp only [α]; ring]
    rw [hd E_p, hd E₀, hstat]
  -- Translate BOTH `E₀r` and `Epr` by `(-x_L, -y_L)` where `(x_L, y_L) := (Epr.cx - √Epr.s11, Epr.cy - Epr.s12 / √Epr.s11)`
  -- is `Epr`'s leftmost boundary point!
  set a_x : T.carrier := sqrtU T Epr.s11
  have ha_x_pos : 0 < a_x := sqrtU_pos T Epr.hs11
  have ha_x_sq : a_x ^ 2 = Epr.s11 := sqrtU_sq T Epr.hs11.le
  set xL : T.carrier := Epr.cx - a_x
  set yL : T.carrier := Epr.cy - Epr.s12 / a_x
  set F₀ : ShapeEllipseU T := E₀r.affineMap 1 0 0 1 (-xL) (-yL) (by norm_num)
  set Fp : ShapeEllipseU T := Epr.affineMap 1 0 0 1 (-xL) (-yL) (by norm_num)
  have hF_diff : ∀ φ : T.carrier, Fp.supportTheta (piU T + φ) - F₀.supportTheta (piU T + φ) =
      E_p.supportTheta (θ_p + φ) - E₀.supportTheta (θ_p + φ) := fun φ => by
    dsimp only [Fp, F₀, supportTheta]
    rw [Epr.affineMap_supportFn, E₀r.affineMap_supportFn]
    simp only [one_mul, zero_mul, add_zero, zero_add]
    have h1 := hr_sup E_p φ; have h2 := hr_sup E₀ φ
    dsimp only [Epr, E₀r, supportTheta] at h1 h2 ⊢; linarith
  have hF_sub : F₀.toSet ⊆ Fp.toSet := (affineMap_subset_iff _ _ _ _ _ _ _ _ _).mpr hr_sub
  -- Exact parameters of `Fp`: `Fp.cx = a_x`, `Fp.cy = β * a_x` (`β := Epr.s12 / Epr.s11`), `Fp.s11 = a_x²`,
  -- `Fp.s12 = β * a_x²`, `Fp.s22 = β² a_x² + R_+ a_x` (`R_+ := Epr.curvRadius (piU T) = Epr.det / a_x³`)!
  set R_p : T.carrier := Epr.det / a_x ^ 3
  have hRp_eq : R_p = Epr.curvRadius (piU T) := by
    dsimp only [curvRadius, halfWidth, quadForm, R_p, a_x]
    rw [hcos_pi, hsin_pi]; simp only [neg_one_sq, zero_pow (by norm_num : 2 ≠ 0), mul_one, mul_zero, add_zero]
  have hRp_ge : 1 + ofReal T δ₀ ≤ R_p := by rwa [hRp_eq]
  have hRp_pos : 0 < R_p := div_pos Epr.det_pos (pow_pos ha_x_pos 3)
  set β : T.carrier := Epr.s12 / Epr.s11
  have hFp_cx : Fp.cx = a_x := by simp [Fp, affineMap, xL]
  have hFp_cy : Fp.cy = β * a_x := by
    simp only [Fp, affineMap, yL, β]; rw [← ha_x_sq]; field_simp [ha_x_pos.ne']; ring
  have hFp_s11 : Fp.s11 = a_x ^ 2 := by simp [Fp, affineMap, ha_x_sq]
  have hFp_s12 : Fp.s12 = β * a_x ^ 2 := by
    simp only [Fp, affineMap, β]; rw [← ha_x_sq]; field_simp [ha_x_pos.ne']; ring
  have hFp_s22 : Fp.s22 = β ^ 2 * a_x ^ 2 + R_p * a_x := by
    have hdet_eq : Epr.s11 * Epr.s22 - Epr.s12 ^ 2 = Epr.det := rfl
    have hdet_R : Epr.det = R_p * a_x ^ 3 := by dsimp only [R_p]; field_simp [ha_x_pos.ne']
    have hs12_eq : Epr.s12 = β * a_x ^ 2 := by dsimp only [β]; rw [← ha_x_sq]; field_simp [ha_x_pos.ne']
    rw [← ha_x_sq, hs12_eq, hdet_R] at hdet_eq
    have : a_x ^ 2 * Epr.s22 = a_x ^ 2 * (β ^ 2 * a_x ^ 2 + R_p * a_x) := by linear_combination hdet_eq
    have hE := mul_left_cancel₀ (pow_ne_zero 2 ha_x_pos.ne') this
    simp [Fp, affineMap, hE]
  -- Exact closed-form formula for `Fp.supportTheta (piU T + φ)`!
  have hFp_sup : ∀ φ : T.carrier,
      let A := cosU T φ + β * sinU T φ
      let Q := sqrtU T (A ^ 2 + (R_p / a_x) * sinU T φ ^ 2)
      Fp.supportTheta (piU T + φ) = a_x * (Q - A) ∧
      (0 < Q + A → Fp.supportTheta (piU T + φ) = R_p * sinU T φ ^ 2 / (Q + A)) := by
    intro φ
    dsimp only
    set A := cosU T φ + β * sinU T φ
    set Q := sqrtU T (A ^ 2 + (R_p / a_x) * sinU T φ ^ 2)
    have hc : cosU T (piU T + φ) = -cosU T φ := by rw [cosU_add, hcos_pi, hsin_pi]; ring
    have hs : sinU T (piU T + φ) = -sinU T φ := by rw [sinU_add, hcos_pi, hsin_pi]; ring
    have hq_eq : Fp.quadForm (cosU T (piU T + φ), sinU T (piU T + φ)) =
        a_x ^ 2 * (A ^ 2 + (R_p / a_x) * sinU T φ ^ 2) := by
      dsimp only [quadForm, A]; rw [hc, hs, hFp_s11, hFp_s12, hFp_s22]; field_simp [ha_x_pos.ne']; ring
    have hw_eq : Fp.halfWidth (cosU T (piU T + φ), sinU T (piU T + φ)) = a_x * Q := by
      dsimp only [halfWidth, Q]; rw [hq_eq, sqrtU_mul T (sq_nonneg a_x), sqrtU_sq_eq_abs, abs_of_pos ha_x_pos]
    have hsf_eq : Fp.supportTheta (piU T + φ) = a_x * (Q - A) := by
      dsimp only [supportTheta, supportFn]; rw [hw_eq, hc, hs, hFp_cx, hFp_cy]; dsimp only [A]; ring
    refine ⟨hsf_eq, fun hpos => ?_⟩
    rw [hsf_eq, eq_div_iff hpos.ne']
    have hQsq : Q ^ 2 = A ^ 2 + (R_p / a_x) * sinU T φ ^ 2 := sqrtU_sq T (by positivity)
    have : a_x * (Q - A) * (Q + A) = a_x * (Q ^ 2 - A ^ 2) := by ring
    rw [this, hQsq]; field_simp [ha_x_pos.ne']; ring
  -- Bound `a_x ≥ 1/2` and `|β| ≤ √(2 R_p)` (by testing `F₀`'s support functions / nearDisk!)
  have hη_sm : η ≤ (1 / 10000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hη_inf) (1 / 10000) (by norm_num)
    rw [abs_of_nonneg hη0, map_div₀, map_one, map_ofNat] at h; exact h.le
  have hgap_nn : 0 ≤ E_p.supportTheta θ_p - E₀.supportTheta θ_p :=
    sub_nonneg.mpr ((subset_iff_supportTheta_le T E₀ E_p).mp hsub θ_p)
  have hgap_sm : E_p.supportTheta θ_p - E₀.supportTheta θ_p ≤ (1 / 10000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hgap_inf) (1 / 10000) (by norm_num)
    rw [abs_of_nonneg hgap_nn, map_div₀, map_one, map_ofNat] at h; exact h.le
  -- Note `xL = Epr.cx - a_x = -Epr.supportTheta (piU T) = -(E₀r.supportTheta (piU T) + gap) = -(1 + O(η + gap))`,
  -- and `yL = Epr.supportDeriv1 (piU T)`? Wait: `Epr.supportDeriv1 (piU T) = -(-Epr.cy) + (-Epr.s12 / a_x)` — check sign!
  -- Actually, at `piU T`: `Epr.supportDeriv1 (piU T) = -Epr.cx * 0 + Epr.cy * (-1) + (-Epr.s12 * (-1)) / a_x = -yL`!
  -- Wait: check `Epr.supportDeriv1 (piU T)`!
  -- `quadThetaDeriv1 (piU T) = 2(s22 - s11)(0)(-1) + 2 s12 ((-1)² - 0) = 2 s12`!
  -- So `Epr.supportDeriv1 (piU T) = -Epr.cx * 0 + Epr.cy * (-1) + 2 Epr.s12 / (2 a_x) = -Epr.cy + Epr.s12 / a_x = -yL`!
  -- And since `E₀r.nearDisk η`, `|E₀r.supportDeriv1 (piU T)| ≤ 10 √η` (by `nearDisk_deriv2_ultra`!), hence `|yL| ≤ 10 √η`!
  -- Even simpler: test `Fp.supportTheta (piU T + φ) ≥ F₀.supportTheta (piU T + φ)`!
  -- Notice `F₀.supportTheta (piU T + φ) = xL cos φ + yL sin φ + E₀r.supportTheta (piU T + φ)`!
  -- At `φ = 0`: `Fp.supportTheta (piU T) = 0`, so `F₀.supportTheta (piU T) = xL + E₀r.supportTheta (piU T) = -(Epr.supportTheta (piU T) - E₀r.supportTheta (piU T)) = -gap`!
  -- Wait: `xL + 1 = (xL + E₀r.supportTheta (piU T)) + (1 - E₀r.supportTheta (piU T))` has `|xL + 1| ≤ η + gap ≤ 1/5000`!
  -- And `|yL| = |E₀r.supportDeriv1 (piU T)|`: bound `|E₀r.supportDeriv1 (piU T)| ≤ 1/100` from `F₀.supportTheta` at `φ = ±π/2`?
  -- WAIT A SECOND!! We KNOW `Fp.supportDeriv1 (piU T) = 0` (since `yL` was chosen so `Fp.cy = β a_x`, hence `Fp.supportDeriv1 (piU T) = -Fp.cy + Fp.s12 / a_x = 0`!)!
  -- Therefore `F₀.supportDeriv1 (piU T) = Fp.supportDeriv1 (piU T) = 0` (by `hr_stat`!)!!
  -- AND `F₀.supportDeriv2 (piU T + φ) = E₀r.supportDeriv2 (piU T + φ) + xL cos φ + yL sin φ`?
  -- NO! `supportDeriv2` is TRANSLATION INVARIANT!! Wait: `h_{E + t}(θ) = h_E(θ) + t₁ cos θ + t₂ sin θ`, so
  -- `h''_{E + t}(θ) = h''_E(θ) - t₁ cos θ - t₂ sin θ`!
  -- Specifically: `(F₀.supportTheta (piU T + φ) - F₀.supportTheta (piU T)) = (E₀r.supportTheta (piU T + φ) - E₀r.supportTheta (piU T)) + xL (cos φ - 1) + yL sin φ`!
  -- AND since `F₀.supportDeriv1 (piU T) = 0`, `yL = -E₀r.supportDeriv1 (piU T)`!
  -- Using `taylor2_boundsU` on `E₀r` vs `unitDisk T` (where `E₀r.nearDisk η` gives `|E₀r.supportDeriv2 θ| ≤ 10 η` by `nearDisk_deriv2_ultra`?! Wait: `E₀r.toSet` might NOT be `⊆ unitDisk2DU T`, ONLY `E₀r.nearDisk η`! So scale `E₀r` by `1 / (1 + η)` to put it inside `unitDisk2DU T`, OR directly bound `F₀.supportDeriv2` using `nearDisk_deriv2_ultra` on `E₀r` scaled by `(1 + η)⁻¹`!):
  have hE0_d2 : ∀ θ : T.carrier, |E₀r.supportDeriv2 θ| ≤ 40 * η := fun θ => by
    -- Scale `E₀r` by `s := (1 + η)⁻¹` so `Es ⊆ unitDisk2DU T` and `Es.nearDisk (2 * η)`!
    set sc : T.carrier := (1 + η)⁻¹
    have hsc_pos : 0 < sc := inv_pos.mpr (by linarith)
    set Es : ShapeEllipseU T := E₀r.affineMap sc 0 0 sc 0 0 (by
      have hsq : sc * sc - 0 * 0 = sc ^ 2 := by ring
      rw [hsq]; positivity)
    have hEs_sup : ∀ α, Es.supportTheta α = sc * E₀r.supportTheta α := fun α => by
      dsimp only [Es, supportTheta, supportFn, halfWidth, quadForm, affineMap]
      have h1 : (E₀r.s11 * sc ^ 2 + E₀r.s22 * 0 ^ 2) * cosU T α ^ 2 +
          2 * (E₀r.s12 * (sc * sc)) * cosU T α * sinU T α +
          (E₀r.s11 * 0 ^ 2 + E₀r.s22 * sc ^ 2) * sinU T α ^ 2 =
          sc ^ 2 * (E₀r.s11 * cosU T α ^ 2 + 2 * E₀r.s12 * cosU T α * sinU T α + E₀r.s22 * sinU T α ^ 2) := by ring
      simp only [zero_mul, mul_zero, add_zero, zero_add]
      rw [h1, sqrtU_mul T (sq_nonneg sc), sqrtU_sq_eq_abs, abs_of_pos hsc_pos]; ring
    have hEsB : Es.toSet ⊆ unitDisk2DU T := by
      rw [← unitDisk_toSet, subset_iff_supportTheta_le]; intro α
      rw [unitDisk_supportTheta, hEs_sup α]
      have h1 := (abs_le.mp (hr_nd0 α)).2
      rw [show sc * E₀r.supportTheta α = E₀r.supportTheta α / (1 + η) by rw [div_eq_mul_inv, mul_comm]]
      rw [div_le_one (by linarith)]; linarith
    have hEs_nd : Es.nearDisk (2 * η) := fun α => by
      rw [hEs_sup α]; have h1 := abs_le.mp (hr_nd0 α)
      have h1p_pos : (0 : T.carrier) < 1 + η := by linarith
      have hdiv : sc * E₀r.supportTheta α - 1 = (E₀r.supportTheta α - 1 - η) / (1 + η) := by
        dsimp only [sc]; field_simp [h1p_pos.ne']; ring
      rw [hdiv, abs_div, abs_of_pos h1p_pos, div_le_iff₀ h1p_pos]
      have hnum : |E₀r.supportTheta α - 1 - η| ≤ 2 * η := by rw [abs_le]; constructor <;> linarith
      nlinarith only [hnum, hη0]
    have hEs_d2 : Es.supportDeriv2 θ = sc * E₀r.supportDeriv2 θ := by
      dsimp only [supportDeriv2, curvRadius]
      rw [hEs_sup θ]
      have hd : Es.det = sc ^ 4 * E₀r.det := by dsimp only [Es]; rw [affineMap_det]; ring
      have hw : Es.halfWidth (cosU T θ, sinU T θ) = sc * E₀r.halfWidth (cosU T θ, sinU T θ) := by
        dsimp only [Es, halfWidth, affineMap, quadForm]
        have h1 : (E₀r.s11 * sc ^ 2 + E₀r.s22 * 0 ^ 2) * cosU T θ ^ 2 +
            2 * (E₀r.s12 * (sc * sc)) * cosU T θ * sinU T θ +
            (E₀r.s11 * 0 ^ 2 + E₀r.s22 * sc ^ 2) * sinU T θ ^ 2 =
            sc ^ 2 * (E₀r.s11 * cosU T θ ^ 2 + 2 * E₀r.s12 * cosU T θ * sinU T θ + E₀r.s22 * sinU T θ ^ 2) := by ring
        simp only [zero_mul, mul_zero, add_zero, zero_add]
        rw [h1, sqrtU_mul T (sq_nonneg sc), sqrtU_sq_eq_abs, abs_of_pos hsc_pos]
      rw [hd, hw]; field_simp [hsc_pos.ne']
    have hnd2 := (nearDisk_deriv2_ultra T Es (unitDisk T) (2 * η) (by linarith) (by linarith)
      (by rwa [unitDisk_toSet]) (by rw [unitDisk_toSet]) hEs_nd
      (fun α => by rw [unitDisk_supportTheta, sub_self, abs_zero]; linarith)).1 θ
    rw [unitDisk_supportDeriv2, zero_sub, abs_neg] at hnd2
    have h1 : |Es.supportDeriv2 θ| ≤ 10 * (2 * η) := hnd2
    rw [hEs_d2, abs_mul, abs_of_pos hsc_pos] at h1
    have hsc_ge : (1 / 2 : T.carrier) ≤ sc := by dsimp only [sc]; rw [one_div, inv_le_inv₀ two_pos (by linarith)]; linarith
    nlinarith only [h1, hsc_ge, abs_nonneg (E₀r.supportDeriv2 θ)]
  -- Bound `|xL + 1| ≤ η + gap` and `|yL| ≤ 40 η`!
  have hxL_bd : |xL + 1| ≤ η + (E_p.supportTheta θ_p - E₀.supportTheta θ_p) := by
    have hFp0 : Epr.supportTheta (piU T) = -xL := by
      dsimp only [supportTheta, supportFn, halfWidth, quadForm, xL, a_x]
      rw [hcos_pi, hsin_pi]; simp only [neg_one_sq, zero_pow (by norm_num : 2 ≠ 0), mul_one, mul_zero, add_zero]; ring
    have h1 := hr_nd0 (piU T)
    have h2 : Epr.supportTheta (piU T) - E₀r.supportTheta (piU T) = E_p.supportTheta θ_p - E₀.supportTheta θ_p := by
      have ha := hr_sup E_p 0; have hb := hr_sup E₀ 0; rw [add_zero, add_zero] at ha hb; linarith
    rw [hFp0] at h2
    rw [abs_le] at h1 ⊢; constructor <;> linarith
  have hyL_eq : yL = -E₀r.supportDeriv1 (piU T) := by
    have h1 : Epr.supportDeriv1 (piU T) = -yL := by
      dsimp only [supportDeriv1, quadThetaDeriv1, halfWidth, quadForm, yL, a_x]
      rw [hcos_pi, hsin_pi]
      simp only [neg_one_sq, zero_pow (by norm_num : 2 ≠ 0), mul_one, mul_zero, zero_mul, add_zero, sub_zero]
      field_simp [ha_x_pos.ne']; ring
    linarith only [h1, hr_stat]
  have hyL_bd : |yL| ≤ 40 * η := by
    -- By `taylor2_boundsU` on `E₀r` vs `unitDisk T` on `[piU T, piU T + 1]`:
    -- `|E₀r(π + 1) - E₀r(π) - E₀r'(π) * 1| ≤ 20 η`, while `|E₀r(π + 1) - E₀r(π)| ≤ 2 η`, so `|yL| ≤ 22 η ≤ 40 η`!
    have hM : ∀ φ : T.carrier, piU T ≤ φ → φ ≤ piU T + 1 →
        -(40 * η) ≤ E₀r.supportDeriv2 φ - (unitDisk T).supportDeriv2 φ ∧
        E₀r.supportDeriv2 φ - (unitDisk T).supportDeriv2 φ ≤ 40 * η := fun φ _ _ => by
      rw [unitDisk_supportDeriv2, sub_zero]; exact abs_le.mp (hE0_d2 φ)
    have htay := taylor2_boundsU T (unitDisk T) E₀r hM le_rfl (by linarith) (by linarith) le_rfl
    dsimp only at htay
    have hud1 : (unitDisk T).supportDeriv1 (piU T) = 0 := by
      dsimp only [unitDisk, supportDeriv1, quadThetaDeriv1]; ring
    rw [unitDisk_supportTheta, unitDisk_supportTheta, hud1, sub_zero] at htay
    have h1 := abs_le.mp (hr_nd0 (piU T))
    have h2 := abs_le.mp (hr_nd0 (piU T + 1))
    rw [hyL_eq, abs_neg, abs_le]; constructor <;> linarith [htay.1, htay.2]
  -- Exact upper bound on `F₀.supportTheta (piU T + φ) - F₀.supportTheta (piU T)` for ALL `|φ| ≤ 1`:
  -- `F₀(π + φ) - F₀(π) = (E₀r(π + φ) - E₀r(π) - E₀r'(π) φ) + (1 - cos φ) * (-xL) + yL * (sin φ - φ)`
  -- `≤ 20 η φ² + (1 + η + gap) * (φ² / 2) + 40 η φ² ≤ ((1 + 200 (η + gap)) / 2) * φ²`!
  have hF0_ub : ∀ φ : T.carrier, |φ| ≤ (1 / 2 : T.carrier) →
      F₀.supportTheta (piU T + φ) - F₀.supportTheta (piU T) ≤
        ((1 + 200 * (η + (E_p.supportTheta θ_p - E₀.supportTheta θ_p))) / 2) * φ ^ 2 := by
    intro φ hφ1
    have hF0_eq : ∀ ψ : T.carrier, F₀.supportTheta (piU T + ψ) =
        xL * cosU T ψ + yL * sinU T ψ + E₀r.supportTheta (piU T + ψ) := fun ψ => by
      dsimp only [F₀, supportTheta]; rw [E₀r.affineMap_supportFn]
      have hc : cosU T (piU T + ψ) = -cosU T ψ := by rw [cosU_add, hcos_pi, hsin_pi]; ring
      have hs : sinU T (piU T + ψ) = -sinU T ψ := by rw [sinU_add, hcos_pi, hsin_pi]; ring
      rw [hc, hs]; simp only [one_mul, zero_mul, add_zero, zero_add]; ring
    have hdiff_eq : F₀.supportTheta (piU T + φ) - F₀.supportTheta (piU T) =
        (E₀r.supportTheta (piU T + φ) - E₀r.supportTheta (piU T) - E₀r.supportDeriv1 (piU T) * φ) +
        (-xL) * (1 - cosU T φ) + yL * (sinU T φ - φ) := by
      have h0 := hF0_eq 0; rw [add_zero, cosU_zero, sinU_zero] at h0
      rw [hF0_eq φ, h0, hyL_eq]; ring
    -- Bound each of the 3 terms!
    have ht1 : E₀r.supportTheta (piU T + φ) - E₀r.supportTheta (piU T) - E₀r.supportDeriv1 (piU T) * φ ≤ 20 * η * φ ^ 2 := by
      have hM : ∀ ψ : T.carrier, piU T - 1 ≤ ψ → ψ ≤ piU T + 1 →
          -(40 * η) ≤ E₀r.supportDeriv2 ψ - (unitDisk T).supportDeriv2 ψ ∧
          E₀r.supportDeriv2 ψ - (unitDisk T).supportDeriv2 ψ ≤ 40 * η := fun ψ _ _ => by
        rw [unitDisk_supportDeriv2, sub_zero]; exact abs_le.mp (hE0_d2 ψ)
      have htay := (taylor2_boundsU T (unitDisk T) E₀r hM (θ₁ := piU T) (θ₂ := piU T + φ)
        (by linarith) (by linarith) (by linarith [(abs_le.mp hφ1).1]) (by linarith [(abs_le.mp hφ1).2])).2
      dsimp only at htay
      have hud1 : (unitDisk T).supportDeriv1 (piU T) = 0 := by dsimp only [unitDisk, supportDeriv1, quadThetaDeriv1]; ring
      rw [unitDisk_supportTheta, unitDisk_supportTheta, hud1, sub_zero] at htay
      linarith only [htay, show piU T + φ - piU T = φ by ring]
    have ht2 : (-xL) * (1 - cosU T φ) ≤ (1 + η + (E_p.supportTheta θ_p - E₀.supportTheta θ_p)) * (φ ^ 2 / 2) := by
      have h1mc_nn : 0 ≤ 1 - cosU T φ := by
        have := cosU_sq_add_sinU_sq T φ; nlinarith [sq_nonneg (sinU T φ), sq_nonneg (cosU T φ)]
      have h1mc_le : 1 - cosU T φ ≤ φ ^ 2 / 2 := by
        have h2 : 1 - cosU T φ = 2 * sinU T (φ / 2) ^ 2 := by
          have := cosU_add T (φ / 2) (φ / 2); rw [show φ / 2 + φ / 2 = φ by ring] at this
          linarith [cosU_sq_add_sinU_sq T (φ / 2)]
        have hs2 : sinU T (φ / 2) ^ 2 ≤ (φ / 2) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) (abs_sinU_le T (φ / 2)) 2; rwa [sq_abs, sq_abs] at this
        linarith
      have hnxL : -xL ≤ 1 + η + (E_p.supportTheta θ_p - E₀.supportTheta θ_p) := by
        linarith [(abs_le.mp hxL_bd).1]
      have h1 := mul_le_mul_of_nonneg_right hnxL h1mc_nn
      have h2 := mul_le_mul_of_nonneg_left h1mc_le (by linarith only [hη0, hgap_nn] : (0 : T.carrier) ≤ 1 + η + (E_p.supportTheta θ_p - E₀.supportTheta θ_p))
      linarith
    have ht3 : yL * (sinU T φ - φ) ≤ 40 * η * φ ^ 2 := by
      have hsf : |sinU T φ - φ| ≤ φ ^ 2 := by
        have h1 : |sinU T φ - φ| ≤ |φ| ^ 3 := by rw [abs_sub_comm]; exact abs_sub_sinU_le T φ
        have h3 : |φ| ^ 3 ≤ φ ^ 2 := by
          have hsq : |φ| ^ 2 = φ ^ 2 := sq_abs φ
          have hm := mul_le_mul_of_nonneg_left (by linarith : |φ| ≤ 1) (sq_nonneg |φ|)
          linarith only [hm, hsq, show |φ| ^ 2 * |φ| = |φ| ^ 3 by ring]
        exact le_trans h1 h3
      have h1 : yL * (sinU T φ - φ) ≤ |yL| * |sinU T φ - φ| := by rw [← abs_mul]; exact le_abs_self _
      have h2 := mul_le_mul hyL_bd hsf (abs_nonneg _) (by linarith)
      linarith
    rw [hdiff_eq]; nlinarith only [ht1, ht2, ht3, sq_nonneg φ, hη0, hgap_nn]
  -- Test `F₀ ⊆ Fp` at `φ = π/2` and `φ = -π/2` to bound `|β| ≤ 2 √R_p` and `a_x ≥ 1/2`!
  -- Wait: `Fp.supportTheta (piU T + π/2) = Fp.supportFn (0, -1) = -Fp.cy + √Fp.s22 = -β a_x + √(β² a_x² + R_p a_x)`
  -- and `Fp.supportTheta (piU T - π/2) = Fp.supportFn (0, 1) = β a_x + √(β² a_x² + R_p a_x)`!
  -- Meanwhile `F₀.supportFn (0, ±1) = ±yL + E₀r.supportFn (0, ±1) ≥ 1 - 50 η ≥ 1/2`!
  -- AND `Fp.supportFn (1, 0) = Fp.cx + a_x = 2 a_x ≥ F₀.supportFn (1, 0) = -xL + E₀r.supportFn (1, 0) ≥ 2 - 2 η - gap ≥ 1` ⇒ **`a_x ≥ 1 / 2`**!
  have ha_x_ge : (1 / 2 : T.carrier) ≤ a_x := by
    have h1 := (subset_iff_supportFn_le T F₀ Fp).mp hF_sub (1, 0)
    have hFp1 : Fp.supportFn (1, 0) = 2 * a_x := by
      dsimp only [supportFn, halfWidth, quadForm]; rw [hFp_cx, hFp_s11]
      simp only [one_pow, zero_pow (by norm_num : 2 ≠ 0), mul_one, mul_zero, add_zero]
      rw [sqrtU_sq_eq_abs, abs_of_pos ha_x_pos]; ring
    have hF01 : F₀.supportFn (1, 0) = -xL + E₀r.supportTheta 0 := by
      dsimp only [F₀, supportTheta]; rw [E₀r.affineMap_supportFn]
      simp only [one_mul, zero_mul, add_zero, cosU_zero, sinU_zero]; ring
    have hnd := (abs_le.mp (hr_nd0 0)).1
    have hx := (abs_le.mp hxL_bd).2
    rw [hFp1, hF01] at h1; linarith only [h1, hnd, hx, hη_sm, hgap_sm]
  -- Also test `F₀ ⊆ Fp` at `(0, ±1)` to get `|β| ≤ 2 * √R_p`!
  -- Specifically: `Fp.supportFn (0, 1) = β a_x + √(β² a_x² + R_p a_x) ≥ 1/2` AND
  -- `Fp.supportFn (0, -1) = -β a_x + √(β² a_x² + R_p a_x) ≥ 1/2`, so
  -- `√(β² a_x² + R_p a_x) - |β| a_x ≥ 1/2`, i.e., `R_p a_x / (√(β² a_x² + R_p a_x) + |β| a_x) ≥ 1/2`,
  -- hence `2 |β| a_x ≤ 2 R_p a_x` ⇒ **`|β| ≤ R_p`**!! (EVEN CLEANER!! Look: `R_p a_x ≥ (1/2) * (2 |β| a_x) = |β| a_x` ⇒ **`|β| ≤ R_p`** — NO SQUARE ROOT!!)
  have hβ_le_Rp : |β| ≤ R_p := by
    have h1 := (subset_iff_supportFn_le T F₀ Fp).mp hF_sub (0, 1)
    have h2 := (subset_iff_supportFn_le T F₀ Fp).mp hF_sub (0, -1)
    have hFp_pm : ∀ s : T.carrier, s ^ 2 = 1 → Fp.supportFn (0, s) = s * β * a_x + sqrtU T (β ^ 2 * a_x ^ 2 + R_p * a_x) := fun s hs => by
      dsimp only [supportFn, halfWidth, quadForm]; rw [hFp_cy, hFp_s22]
      simp only [zero_mul, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, zero_add, hs, mul_one]; ring
    have hF0_ge : (1 / 2 : T.carrier) ≤ F₀.supportFn (0, 1) ∧ (1 / 2 : T.carrier) ≤ F₀.supportFn (0, -1) := by
      constructor
      · have heq : F₀.supportFn (0, 1) = -yL + E₀r.supportTheta (piU T / 2) := by
          dsimp only [F₀, supportTheta]; rw [E₀r.affineMap_supportFn, cosU_pi_div_two, sinU_pi_div_two]
          simp only [one_mul, zero_mul, add_zero, zero_add]; ring
        rw [heq]; linarith [(abs_le.mp (hr_nd0 (piU T / 2))).1, (abs_le.mp hyL_bd).2, hη_sm]
      · have heq : F₀.supportFn (0, -1) = yL + E₀r.supportTheta (-(piU T / 2)) := by
          dsimp only [F₀, supportTheta]; rw [E₀r.affineMap_supportFn, cosU_neg, cosU_pi_div_two, sinU_neg, sinU_pi_div_two]
          simp only [one_mul, zero_mul, add_zero, zero_add, neg_mul]; ring
        rw [heq]; linarith [(abs_le.mp (hr_nd0 (-(piU T / 2)))).1, (abs_le.mp hyL_bd).1, hη_sm]
    have hsq_pos : 0 < sqrtU T (β ^ 2 * a_x ^ 2 + R_p * a_x) := sqrtU_pos T (by positivity)
    have hdiff_ge : (1 / 2 : T.carrier) ≤ sqrtU T (β ^ 2 * a_x ^ 2 + R_p * a_x) - |β| * a_x := by
      rw [hFp_pm 1 (by norm_num)] at h1; rw [hFp_pm (-1) (by norm_num)] at h2
      by_cases hβ0 : 0 ≤ β
      · rw [abs_of_nonneg hβ0]; linarith only [h2, hF0_ge.2]
      · rw [abs_of_neg (lt_of_not_ge hβ0)]; linarith only [h1, hF0_ge.1]
    have hmul : (1 / 2 : T.carrier) * (2 * |β| * a_x) ≤ R_p * a_x := by
      have hge2 : 2 * |β| * a_x ≤ sqrtU T (β ^ 2 * a_x ^ 2 + R_p * a_x) + |β| * a_x := by
        linarith only [hdiff_ge]
      have hsq := sqrtU_sq T (show 0 ≤ β ^ 2 * a_x ^ 2 + R_p * a_x by positivity)
      have hprod : (sqrtU T (β ^ 2 * a_x ^ 2 + R_p * a_x) - |β| * a_x) *
          (sqrtU T (β ^ 2 * a_x ^ 2 + R_p * a_x) + |β| * a_x) = R_p * a_x := by
        have : |β| ^ 2 = β ^ 2 := sq_abs β
        linear_combination hsq - a_x ^ 2 * this
      have hm := mul_le_mul hdiff_ge hge2 (by positivity) (by linarith)
      linarith only [hm, hprod]
    nlinarith only [hmul, ha_x_pos]
  -- Also `|β| ≤ 2 * √R_p` (Wait: `|β| a_x + 1/2 ≤ √(β² a_x² + R_p a_x)` ⇒ `|β| a_x + 1/4 ≤ R_p a_x` gives `|β| ≤ R_p`,
  -- AND squaring `|β| a_x + 1/2 ≤ √(...)` gives `|β| a_x + 1/4 ≤ R_p a_x`, wait: that's the same `|β| ≤ R_p`!
  -- To get `|β| ≤ 2 √R_p`, test at `(1, ±(1 - 2 η₁))` where `1 + δ₁ - X = 1`, which gives `(1 - 2 η₁ - |β|)² ≤ 2 R_p` ⇒ `|β| ≤ 1 + √(2 R_p) ≤ 3 √R_p`!)
  -- Even better: split into Case 1 (`R_p ≥ 100`) vs Case 2 (`1 + δ₀ ≤ R_p < 100`)!
  -- Wait: in Case 1 (`R_p ≥ 100`), use the EXACT same `(1, ±(1 - 2 η₁)) ∈ F₀ ⊆ Fp` bound to get `|β| ≤ 3 √R_p`!
  have hβ_le_3sqrt : |β| ≤ 3 * sqrtU T R_p := by
    -- Point `(1, ±(1 - 1/10))` lies in `F₀` (since `F₀` is near `B((1, 0), 1)`!)
    -- Actually, check `(1, 1/2) ∈ F₀` and `(1, -1/2) ∈ F₀`:
    -- For any unit `u`, `u.1 * 1 + u.2 * (±1/2) ≤ √(1 + 1/4)`? No, `B((1, 0), 1)` has `x=1, y=±1/2` at distance `1/2 < 1 - 1/100` from `(1, 0)`!
    -- Verify `(1, s / 2) ∈ F₀.toSet` via `subset_iff_supportFn_le`? Even simpler:
    -- `|(1, s/2) - (1, 0)| = 1/2`, and `E₀r` contains the disk `B(0, 1/2)` (since `E₀r.nearDisk η` with `η ≤ 1/10000`, so `E₀r.supportTheta θ ≥ 1 - η > 1/2`!),
    -- so `F₀` contains `(-xL, -yL) + B(0, 3/4)` which contains `(1, ±1/2)`!
    -- Even better: for EVERY `p ∈ E₀r`, `p - (xL, yL) ∈ F₀ ⊆ Fp`!
    -- Specifically, the ellipse `B_half := (unitDisk T).affineMap (1/2) 0 0 (1/2) (-xL) (-yL)` is `⊆ F₀ ⊆ Fp`!
    -- And `Fp`'s defining equation is `(Y - β X)² + (R_p / a_x) X² ≤ 2 R_p X`!
    -- Testing `p := (-xL, -yL + s * 1/2) ∈ B_half ⊆ Fp` (where `-xL ∈ [1 - 1/5000, 1 + 1/5000]` and `|yL| ≤ 1/200`) gives:
    -- `(|β| * (-xL) - 1/2 - |yL|)² ≤ 2 R_p * (-xL) ≤ 3 R_p`, hence `|β| * (1/2) ≤ 1 + √(3 R_p) ≤ 3/2 * √R_p` (since `R_p ≥ 1`) ⇒ `|β| ≤ 3 √R_p`!!
    have hFp_eq : ∀ (X Y : T.carrier), (X, Y) ∈ Fp.toSet →
        (Y - β * X) ^ 2 + (R_p / a_x) * X ^ 2 ≤ 2 * R_p * X := fun X Y hmem => by
      simp only [toSet, ellipseSetU, Set.mem_ofPred_eq] at hmem
      have hFp_det : Fp.det = R_p * a_x ^ 3 := by
        dsimp only [Fp]; rw [affineMap_det]; simp only [one_mul, mul_zero, sub_zero, one_pow, one_mul]
        dsimp only [R_p]; field_simp [ha_x_pos.ne']
      have hmul := mul_le_mul_of_nonneg_left hmem Fp.det_pos.le
      have hid : Fp.det * (Fp.s22 / Fp.det * (X - Fp.cx) ^ 2 +
          2 * (-Fp.s12 / Fp.det) * (X - Fp.cx) * (Y - Fp.cy) + Fp.s11 / Fp.det * (Y - Fp.cy) ^ 2) =
          Fp.s22 * (X - Fp.cx) ^ 2 - 2 * Fp.s12 * (X - Fp.cx) * (Y - Fp.cy) + Fp.s11 * (Y - Fp.cy) ^ 2 := by
        field_simp [Fp.det_pos.ne']; ring
      rw [hid, mul_one, hFp_cx, hFp_cy, hFp_s11, hFp_s12, hFp_s22, hFp_det] at hmul
      have hfac : (β ^ 2 * a_x ^ 2 + R_p * a_x) * (X - a_x) ^ 2 -
          2 * (β * a_x ^ 2) * (X - a_x) * (Y - β * a_x) + a_x ^ 2 * (Y - β * a_x) ^ 2 - R_p * a_x ^ 3 =
          a_x ^ 2 * ((Y - β * X) ^ 2 + (R_p / a_x) * X ^ 2 - 2 * R_p * X) := by
        field_simp [ha_x_pos.ne']; ring
      have := nonpos_of_mul_nonpos_right (show a_x ^ 2 * ((Y - β * X) ^ 2 + (R_p / a_x) * X ^ 2 - 2 * R_p * X) ≤ 0 by linarith only [hmul, hfac]) (pow_pos ha_x_pos 2)
      linarith
    -- Check `(-xL, -yL) ∈ F₀.toSet`! Since `0 ∈ E₀r.toSet` (as `E₀r.supportTheta θ ≥ 1 - η > 0` for all `θ`),
    -- `(-xL, -yL) ∈ F₀.toSet ⊆ Fp.toSet`! Wait: that's EVEN SIMPLER!! Just test `p = (-xL, -yL)` directly!!
    -- For `p = (-xL, -yL)`: `(-yL - β (-xL))² ≤ 2 R_p (-xL)` ⇒ `(|β| (-xL) - |yL|)² ≤ 2 R_p (-xL)`!
    -- Since `-xL ∈ [9/10, 11/10]` and `|yL| ≤ 1/100` and `R_p ≥ 1`:
    -- `(9/10 |β| - 1/100)² ≤ 2.2 R_p` ⇒ `|β| ≤ 3 √R_p`!!
    have h0_in_E0r : ((0 : T.carrier), (0 : T.carrier)) ∈ E₀r.toSet := by
      have hsub0 : ((unitDisk T).affineMap (1 / 2) 0 0 (1 / 2) 0 0 (by norm_num)).toSet ⊆ E₀r.toSet := by
        rw [subset_iff_supportTheta_le]; intro θ
        have h1 : ((unitDisk T).affineMap (1 / 2) 0 0 (1 / 2) 0 0 (by norm_num)).supportTheta θ = 1 / 2 := by
          dsimp only [supportTheta, supportFn, halfWidth, quadForm, affineMap, unitDisk]
          simp only [zero_mul, mul_zero, add_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0)]
          have hcs := cosU_sq_add_sinU_sq T θ
          have hq : 1 * (1 / 2 : T.carrier) ^ 2 * cosU T θ ^ 2 + 1 * (1 / 2 : T.carrier) ^ 2 * sinU T θ ^ 2 = (1 / 2) ^ 2 := by
            linear_combination (1 / 4 : T.carrier) * hcs
          rw [hq, sqrtU_sq_eq_abs, abs_of_pos (by norm_num : (0 : T.carrier) < 1 / 2)]
        rw [h1]; linarith [(abs_le.mp (hr_nd0 θ)).1, hη_sm]
      apply hsub0
      simp only [toSet, ellipseSetU, affineMap, unitDisk, Set.mem_ofPred_eq]; norm_num
    have h0_in_Fp : (-xL, -yL) ∈ Fp.toSet := by
      apply hF_sub
      simp only [F₀, toSet, ellipseSetU, affineMap, ShapeEllipseU.det, Set.mem_ofPred_eq] at h0_in_E0r ⊢
      simpa [sub_neg_eq_add, neg_add_cancel] using h0_in_E0r
    have hineq := hFp_eq (-xL) (-yL) h0_in_Fp
    have hnxL_lo : (9 / 10 : T.carrier) ≤ -xL := by linarith [(abs_le.mp hxL_bd).2, hη_sm, hgap_sm]
    have hnxL_hi : -xL ≤ (11 / 10 : T.carrier) := by linarith [(abs_le.mp hxL_bd).1, hη_sm, hgap_sm]
    have hnn_ra : 0 ≤ (R_p / a_x) * (-xL) ^ 2 := by positivity
    have hsq1 : (-yL - β * (-xL)) ^ 2 ≤ (11 / 5 : T.carrier) * R_p := by
      nlinarith only [hineq, hnn_ra, hnxL_hi, hRp_pos]
    have hsq_R := sqrtU_sq T hRp_pos.le
    have h1_le_sR : (1 : T.carrier) ≤ sqrtU T R_p := by
      have h1 : (1 : T.carrier) ≤ R_p := by
        have : (0 : T.carrier) < ofReal T δ₀ := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hδ₀
        linarith
      nlinarith only [h1, hsq_R, sqrtU_nonneg T R_p]
    have habs_le : |-yL - β * (-xL)| ≤ 2 * sqrtU T R_p := by
      have : |-yL - β * (-xL)| ^ 2 ≤ (2 * sqrtU T R_p) ^ 2 := by
        rw [sq_abs, mul_pow, hsq_R]; linarith only [hsq1, hRp_pos]
      nlinarith only [this, abs_nonneg (-yL - β * (-xL)), sqrtU_nonneg T R_p]
    have htri : |β| * (-xL) - |yL| ≤ |-yL - β * (-xL)| := by
      have h1 := abs_sub_abs_le_abs_sub (β * (-xL)) (-yL)
      rw [abs_sub_comm, abs_neg, abs_mul, abs_of_pos (by linarith : (0 : T.carrier) < -xL)] at h1
      have heq : -yL - β * (-xL) = -yL - β * (-xL) := rfl
      linarith only [h1]
    have hyL_sm : |yL| ≤ 1 / 100 := by linarith only [hyL_bd, hη_sm]
    nlinarith only [htri, habs_le, hnxL_lo, hyL_sm, h1_le_sR, abs_nonneg β]
  -- Now split into Case 1 (`R_p ≥ 100`, where `Fp` grows like `√R_p φ²`) vs Case 2 (`1 + δ₀ ≤ R_p < 100`, where `a_x` is infinite!)!
  by_cases hR_big : (100 : T.carrier) ≤ R_p
  · -- Case 1: `R_p ≥ 100`! Take `φ₁ := 1 / 4`, `c_p := 1 / 8`!
    refine ⟨1 / 4, 1 / 8, by norm_num, by norm_num, fun φ hφ => ?_⟩
    have hF0_diff := hF_diff 0; rw [add_zero, add_zero] at hF0_diff
    rw [← hF_diff φ, ← hF0_diff]
    have hφ_q : |φ| ≤ (1 / 4 : T.carrier) := by rwa [map_div₀, map_one, map_ofNat] at hφ
    have hFp0 : Fp.supportTheta (piU T) = 0 := by
      have h := (hFp_sup 0).1; rw [add_zero] at h
      simp only [cosU_zero, sinU_zero, mul_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero,
        one_pow, sqrtU_one, sub_self, mul_zero] at h; exact h
    rw [hFp0, zero_sub]
    -- Need: `F₀(π + φ) - F₀(π) + (1/8) φ² ≤ Fp(π + φ)`.
    -- From `hF0_ub`: `F₀(π + φ) - F₀(π) ≤ (3/5) φ²`.
    -- So it suffices to prove `(3/4) φ² ≤ Fp(π + φ)`!
    have hF0_le : F₀.supportTheta (piU T + φ) - F₀.supportTheta (piU T) ≤ (3 / 5 : T.carrier) * φ ^ 2 := by
      have h := hF0_ub φ (by linarith)
      have h200 : (1 + 200 * (η + (E_p.supportTheta θ_p - E₀.supportTheta θ_p))) / 2 ≤ 3 / 5 := by
        linarith only [hη_sm, hgap_sm]
      exact le_trans h (mul_le_mul_of_nonneg_right h200 (sq_nonneg φ))
    have hFp_ge : (3 / 4 : T.carrier) * φ ^ 2 ≤ Fp.supportTheta (piU T + φ) := by
      by_cases hφ0 : φ = 0
      · rw [hφ0, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, hFp0]
      · set A := cosU T φ + β * sinU T φ
        set Q := sqrtU T (A ^ 2 + (R_p / a_x) * sinU T φ ^ 2)
        have hQ_sq : Q ^ 2 = A ^ 2 + (R_p / a_x) * sinU T φ ^ 2 := sqrtU_sq T (by positivity)
        have hQ_nn : 0 ≤ Q := sqrtU_nonneg T _
        have hsin_ge : (1 / 2 : T.carrier) * |φ| ≤ |sinU T φ| := by
          have h1 := abs_sub_sinU_le T φ
          have htri := abs_sub_abs_le_abs_sub φ (sinU T φ)
          have hφ2 : |φ| ^ 3 ≤ (1 / 16 : T.carrier) * |φ| := by
            have hsq : |φ| ^ 2 ≤ 1 / 16 := by
              have hpow := pow_le_pow_left₀ (abs_nonneg φ) hφ_q 2
              linarith only [hpow, show (1 / 4 : T.carrier) ^ 2 = 1 / 16 by norm_num]
            have := mul_le_mul_of_nonneg_right hsq (abs_nonneg φ)
            linarith only [this, show |φ| ^ 2 * |φ| = |φ| ^ 3 by ring]
          linarith only [h1, htri, hφ2, abs_nonneg φ]
        have hsin2 : (1 / 4 : T.carrier) * φ ^ 2 ≤ sinU T φ ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hsin_ge 2; rw [mul_pow, sq_abs, sq_abs] at this; linarith
        by_cases hA_neg : A ≤ 0
        · -- `Q - A ≥ Q ≥ √(R_p / a_x) * |sin φ|`, wait `a_x * (Q - A) ≥ a_x * √(R_p / a_x) * |sin φ| = √(R_p a_x) * |sin φ| ≥ 5 * |φ| ≥ (3/4) φ²`!
          have hQ_ge : sqrtU T (R_p / a_x) * |sinU T φ| ≤ Q := by
            have h1 : (sqrtU T (R_p / a_x) * |sinU T φ|) ^ 2 ≤ Q ^ 2 := by
              rw [mul_pow, sqrtU_sq T (div_nonneg hRp_pos.le ha_x_pos.le), sq_abs, hQ_sq]
              nlinarith [sq_nonneg A]
            nlinarith only [h1, hQ_nn, mul_nonneg (sqrtU_nonneg T (R_p / a_x)) (abs_nonneg (sinU T φ))]
          have haxQ : 5 * |sinU T φ| ≤ a_x * Q := by
            have h1 : 5 ≤ a_x * sqrtU T (R_p / a_x) := by
              have hsq : (a_x * sqrtU T (R_p / a_x)) ^ 2 = R_p * a_x := by
                rw [mul_pow, sqrtU_sq T (div_nonneg hRp_pos.le ha_x_pos.le)]; field_simp [ha_x_pos.ne']
              nlinarith only [hsq, hR_big, ha_x_ge, mul_nonneg ha_x_pos.le (sqrtU_nonneg T (R_p / a_x))]
            have hm1 := mul_le_mul_of_nonneg_left hQ_ge ha_x_pos.le
            have hm2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (sinU T φ))
            linarith only [hm1, hm2, show a_x * (sqrtU T (R_p / a_x) * |sinU T φ|) = a_x * sqrtU T (R_p / a_x) * |sinU T φ| by ring]
          have h1 : a_x * Q ≤ Fp.supportTheta (piU T + φ) := by rw [(hFp_sup φ).1]; nlinarith only [hA_neg, ha_x_pos]
          have hφ2_le : φ ^ 2 ≤ |φ| := by rw [← sq_abs]; nlinarith only [hφ_q, abs_nonneg φ]
          linarith only [h1, haxQ, hsin_ge, hφ2_le, abs_nonneg φ]
        · -- `A > 0`! Use `Fp(π + φ) = R_p sin² φ / (Q + A)` with `Q + A ≤ 2 A + √(R_p / a_x) |sin φ|`:
          -- `A = cos φ - β sin φ ≤ 1 + 3 √R_p * (1/4) ≤ 2 √R_p` (since `√R_p ≥ 10`)!
          -- And `√(R_p / a_x) |sin φ| ≤ √(2 R_p) * (1/4) ≤ √R_p`!
          -- So `Q + A ≤ 5 √R_p`, hence `R_p sin² φ / (Q + A) ≥ R_p * (φ²/4) / (5 √R_p) = (√R_p / 20) φ² ≥ (10 / 20) φ²` — wait `10/20 = 1/2`, let's check tighter:
          -- `A ≤ 1 + (3/4) √R_p ≤ (9/10) √R_p` (since `√R_p ≥ 10`), `√(R_p / a_x) |sin φ| ≤ (1/2) √R_p`, so `Q + A ≤ 2 A + (1/2) √R_p ≤ (23/10) √R_p`!
          -- Hence `R_p * (φ²/4) / ((23/10) √R_p) ≥ (10 / 9.2) φ² > (3/4) φ²`!! YES!!
          push Not at hA_neg
          have hsR_ge10 : (10 : T.carrier) ≤ sqrtU T R_p := by
            have hsq := sqrtU_sq T hRp_pos.le; nlinarith only [hR_big, hsq, sqrtU_nonneg T R_p]
          have hA_le : A ≤ (9 / 10 : T.carrier) * sqrtU T R_p := by
            have hcos_le1 : cosU T φ ≤ 1 := by nlinarith [cosU_sq_add_sinU_sq T φ, sq_nonneg (sinU T φ)]
            have hsin_le : |sinU T φ| ≤ 1 / 4 := le_trans (abs_sinU_le T φ) hφ_q
            have hβs : β * sinU T φ ≤ |β| * |sinU T φ| := by
              have : β * sinU T φ ≤ |β * sinU T φ| := le_abs_self _
              rwa [abs_mul] at this
            have h1 := mul_le_mul hβ_le_3sqrt hsin_le (abs_nonneg _) (by positivity)
            dsimp only [A]; linarith only [hcos_le1, hβs, h1, hsR_ge10]
          have hQ_le : Q ≤ A + (1 / 2 : T.carrier) * sqrtU T R_p := by
            have h1 : (R_p / a_x) * sinU T φ ^ 2 ≤ ((1 / 2 : T.carrier) * sqrtU T R_p) ^ 2 := by
              rw [mul_pow, sqrtU_sq T hRp_pos.le]
              have hsin2_le : sinU T φ ^ 2 ≤ 1 / 16 := by
                have := pow_le_pow_left₀ (abs_nonneg _) (le_trans (abs_sinU_le T φ) hφ_q) 2
                rw [sq_abs] at this; linarith
              have hdiv_le : R_p / a_x ≤ 2 * R_p := by rw [div_le_iff₀ ha_x_pos]; nlinarith only [ha_x_ge, hRp_pos]
              have := mul_le_mul hdiv_le hsin2_le (sq_nonneg _) (by positivity)
              linarith only [this, hRp_pos]
            have hsq_le : Q ^ 2 ≤ (A + (1 / 2 : T.carrier) * sqrtU T R_p) ^ 2 := by
              rw [hQ_sq]; nlinarith only [h1, hA_neg, sqrtU_nonneg T R_p]
            nlinarith only [hsq_le, hQ_nn, hA_neg, sqrtU_nonneg T R_p]
          have hQA_pos : 0 < Q + A := by linarith
          have hQA_le : Q + A ≤ (23 / 10 : T.carrier) * sqrtU T R_p := by linarith only [hA_le, hQ_le]
          rw [(hFp_sup φ).2 hQA_pos, le_div_iff₀ hQA_pos]
          have h1 : (3 / 4 : T.carrier) * φ ^ 2 * (Q + A) ≤ (3 / 4 : T.carrier) * φ ^ 2 * ((23 / 10 : T.carrier) * sqrtU T R_p) :=
            mul_le_mul_of_nonneg_left hQA_le (by positivity)
          have h2 : (3 / 4 : T.carrier) * ((23 / 10 : T.carrier) * sqrtU T R_p) ≤ (1 / 4 : T.carrier) * R_p := by
            have hsq := sqrtU_sq T hRp_pos.le
            have : 10 * sqrtU T R_p ≤ R_p := by nlinarith only [hsR_ge10, hsq]
            nlinarith only [this, hsR_ge10]
          have h3 := mul_le_mul_of_nonneg_left hsin2 hRp_pos.le
          have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg φ)
          linarith only [h1, h3, h4,
            show (3 / 4 : T.carrier) * φ ^ 2 * ((23 / 10 : T.carrier) * sqrtU T R_p) =
              (3 / 4 : T.carrier) * ((23 / 10 : T.carrier) * sqrtU T R_p) * φ ^ 2 by ring,
            show R_p * ((1 / 4 : T.carrier) * φ ^ 2) = (1 / 4 : T.carrier) * R_p * φ ^ 2 by ring]
    rw [map_div₀, map_one, map_ofNat]
    linarith only [hF0_le, hFp_ge, sq_nonneg φ]
  · -- Case 2: `1 + δ₀ ≤ R_p < 100`!
    -- Since `Epr.area = π √(R_p a_x³) ≫ π` and `R_p < 100`, `a_x⁻¹` is INFINITESIMAL, so `R_p / a_x ∈ m_K`!
    push Not at hR_big
    have ha_x_inv_inf : IsInfinitesimal (a_x⁻¹) := by
      rw [isInfinitesimal_iff_lt]; intro ε hε
      rw [abs_of_pos (inv_pos.mpr ha_x_pos)]
      by_contra hge; push Not at hge
      have hεT : (0 : T.carrier) < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
      have ha_le : a_x ≤ ofReal T (1 / ε) := by
        rw [map_div₀, map_one, le_div_iff₀ hεT]
        have := mul_le_mul_of_nonneg_right hge ha_x_pos.le
        rw [inv_mul_cancel₀ ha_x_pos.ne'] at this; linarith
      have hdet_le : Epr.det ≤ 100 * (ofReal T (1 / ε)) ^ 3 := by
        have hdet_R : Epr.det = R_p * a_x ^ 3 := by dsimp only [R_p]; field_simp [ha_x_pos.ne']
        rw [hdet_R]
        exact mul_le_mul hR_big.le (pow_le_pow_left₀ ha_x_pos.le ha_le 3) (pow_nonneg ha_x_pos.le 3) (by norm_num)
      have hsd_le : sqrtU T Epr.det ≤ ofReal T (100 * (1 / ε) ^ 3 + 1) := by
        have hsq := sqrtU_sq T Epr.det_pos.le
        have hR : 100 * (1 / ε) ^ 3 ≤ (100 * (1 / ε) ^ 3 + 1) ^ 2 := by nlinarith [pow_nonneg (show 0 ≤ 1 / ε by positivity) 3]
        have hT := (ofReal_le_iff T).mpr hR; rw [map_mul, map_pow, map_pow, map_ofNat] at hT
        have hpos : (0 : T.carrier) ≤ ofReal T (100 * (1 / ε) ^ 3 + 1) := by
          rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)
        nlinarith only [hdet_le, hsq, hT, sqrtU_nonneg T Epr.det, hpos]
      have hpi_pos : 0 < piU T := by
        have : ofReal T 0 < ofReal T Real.pi := (ofReal_lt_iff T).2 Real.pi_pos
        simpa [piU, map_zero] using this
      have hu_area : (unitDisk T).area = piU T := by simp [ShapeEllipseU.area, unitDisk, ShapeEllipseU.det, sqrtU_one]
      have hC := (isLittleO_pos_iff (unitDisk T).area_pos.le Epr.area_pos).mp hr_area (100 * (1 / ε) ^ 3 + 2) (by positivity)
      rw [hu_area] at hC; dsimp only [ShapeEllipseU.area] at hC
      have hle1 : ofReal T (100 * (1 / ε) ^ 3 + 1) < ofReal T (100 * (1 / ε) ^ 3 + 2) := ofReal_strictMono T (by linarith)
      nlinarith only [hC, hsd_le, hle1, hpi_pos]
    -- Also `|β| ≤ 3 * √R_p ≤ 30`, so choosing `φ₁ := min (1 / 4) (min 1 δ₀ / 1000)` and `c_p := min 1 δ₀ / 16`:
    set δ' : ℝ := min 1 δ₀
    have hδ'_pos : 0 < δ' := lt_min one_pos hδ₀
    have hδ'_le1 : δ' ≤ 1 := min_le_left _ _
    have hδ'_le0 : δ' ≤ δ₀ := min_le_right _ _
    set φ₁ : ℝ := δ' / 1000
    set c_p : ℝ := δ' / 16
    refine ⟨φ₁, c_p, by positivity, by positivity, fun φ hφ => ?_⟩
    have hF0_diff := hF_diff 0; rw [add_zero, add_zero] at hF0_diff
    rw [← hF_diff φ, ← hF0_diff]
    have hFp0 : Fp.supportTheta (piU T) = 0 := by
      have h := (hFp_sup 0).1; rw [add_zero] at h
      simp only [cosU_zero, sinU_zero, mul_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero,
        one_pow, sqrtU_one, sub_self, mul_zero] at h; exact h
    rw [hFp0, zero_sub]
    have hδ'T_pos : (0 : T.carrier) < ofReal T δ' := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hδ'_pos
    have hδ'T_le1 : ofReal T δ' ≤ 1 := by have := (ofReal_le_iff T).mpr hδ'_le1; rwa [map_one] at this
    have hδ'T_le0 : ofReal T δ' ≤ ofReal T δ₀ := (ofReal_le_iff T).mpr hδ'_le0
    have hφ_le : |φ| ≤ ofReal T δ' / 1000 := by dsimp only [φ₁] at hφ; rwa [map_div₀, map_ofNat] at hφ
    have hφ_q : |φ| ≤ 1 / 4 := by linarith only [hφ_le, hδ'T_le1]
    have hβ_le30 : |β| ≤ 30 := by
      have hsR_le10 : sqrtU T R_p ≤ 10 := by
        have hsq := sqrtU_sq T hRp_pos.le; nlinarith only [hR_big, hsq, sqrtU_nonneg T R_p]
      linarith only [hβ_le_3sqrt, hsR_le10]
    set A := cosU T φ + β * sinU T φ
    set Q := sqrtU T (A ^ 2 + (R_p / a_x) * sinU T φ ^ 2)
    have hsin_le : |sinU T φ| ≤ ofReal T δ' / 1000 := le_trans (abs_sinU_le T φ) hφ_le
    have hA_lo : (1 / 2 : T.carrier) ≤ A := by
      have h2 : 1 - cosU T φ = 2 * sinU T (φ / 2) ^ 2 := by
        have hadd := cosU_add T (φ / 2) (φ / 2); rw [show φ / 2 + φ / 2 = φ by ring] at hadd
        have hcs := cosU_sq_add_sinU_sq T (φ / 2)
        linarith only [hadd, hcs]
      have hs2 : sinU T (φ / 2) ^ 2 ≤ (φ / 2) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (abs_sinU_le T (φ / 2)) 2; rwa [sq_abs, sq_abs] at this
      have hφ2 : φ ^ 2 ≤ 1 / 16 := by
        have hpow := pow_le_pow_left₀ (abs_nonneg φ) hφ_q 2; rw [sq_abs] at hpow
        linarith only [hpow, show (1 / 4 : T.carrier) ^ 2 = 1 / 16 by norm_num]
      have hβs : |β * sinU T φ| ≤ 30 * (ofReal T δ' / 1000) := by
        rw [abs_mul]; exact mul_le_mul hβ_le30 hsin_le (abs_nonneg _) (by norm_num)
      dsimp only [A]; linarith only [h2, hs2, hφ2, (abs_le.mp hβs).1, hδ'T_le1, show (φ / 2) ^ 2 = φ ^ 2 / 4 by ring]
    have hA_hi : A ≤ 1 + ofReal T δ' / 20 := by
      have hcos_le1 : cosU T φ ≤ 1 := by nlinarith only [cosU_sq_add_sinU_sq T φ, sq_nonneg (sinU T φ)]
      have hβs : |β * sinU T φ| ≤ 30 * (ofReal T δ' / 1000) := by
        rw [abs_mul]; exact mul_le_mul hβ_le30 hsin_le (abs_nonneg _) (by norm_num)
      dsimp only [A]; linarith only [hcos_le1, (abs_le.mp hβs).2, hδ'T_pos]
    have hRa_sm : R_p / a_x ≤ (ofReal T δ' / 20) ^ 2 := by
      have h := (isInfinitesimal_iff_lt.mp ha_x_inv_inf) ((δ' / 20) ^ 2 / 100) (by positivity)
      rw [abs_of_pos (inv_pos.mpr ha_x_pos), map_div₀, map_pow, map_div₀, map_ofNat, map_ofNat] at h
      rw [div_eq_mul_inv]
      have := mul_le_mul hR_big.le h.le (inv_pos.mpr ha_x_pos).le (by norm_num)
      linarith only [this, show (100 : T.carrier) * ((ofReal T δ' / 20) ^ 2 / 100) = (ofReal T δ' / 20) ^ 2 by ring]
    have hQ_le : Q ≤ A + ofReal T δ' / 20 := by
      have hsq : Q ^ 2 ≤ (A + ofReal T δ' / 20) ^ 2 := by
        rw [sqrtU_sq T (by positivity)]
        have hs2 : sinU T φ ^ 2 ≤ 1 := by nlinarith only [cosU_sq_add_sinU_sq T φ, sq_nonneg (cosU T φ)]
        have hm := mul_le_mul hRa_sm hs2 (sq_nonneg _) (by positivity)
        nlinarith only [hm, hA_lo, hδ'T_pos]
      have hQ_nn : 0 ≤ Q := sqrtU_nonneg T _
      nlinarith only [hsq, hQ_nn, hA_lo, hδ'T_pos]
    have hQA_pos : 0 < Q + A := by
      have hQ_nn : 0 ≤ Q := sqrtU_nonneg T _
      linarith only [hQ_nn, hA_lo]
    have hQA_le : Q + A ≤ 2 * (1 + ofReal T δ' / 10) := by linarith only [hA_hi, hQ_le, hδ'T_pos]
    -- Lower bound `sin² φ ≥ (1 - δ'/10) φ²`!
    have hsin2_ge : (1 - ofReal T δ' / 10) * φ ^ 2 ≤ sinU T φ ^ 2 := by
      have h1 := abs_sub_sinU_le T φ
      have htri := abs_sub_abs_le_abs_sub φ (sinU T φ)
      have hφ3 : |φ| ^ 3 ≤ (ofReal T δ' / 20) * |φ| := by
        have hsq : |φ| ^ 2 ≤ ofReal T δ' / 20 := by
          have := pow_le_pow_left₀ (abs_nonneg φ) hφ_le 2
          nlinarith only [this, hδ'T_pos, hδ'T_le1]
        have := mul_le_mul_of_nonneg_right hsq (abs_nonneg φ)
        linarith only [this, show |φ| ^ 2 * |φ| = |φ| ^ 3 by ring]
      have hsin_ge : (1 - ofReal T δ' / 20) * |φ| ≤ |sinU T φ| := by linarith only [h1, htri, hφ3]
      have hsq := pow_le_pow_left₀ (by nlinarith only [hδ'T_le1, abs_nonneg φ]) hsin_ge 2
      rw [mul_pow, sq_abs, sq_abs] at hsq
      nlinarith only [hsq, sq_nonneg (ofReal T δ'), sq_nonneg φ]
    -- Combine: `Fp(π + φ) = R_p sin² φ / (Q + A) ≥ (1 + δ') * (1 - δ'/10) / (2 (1 + δ'/10)) φ² ≥ (1/2 + δ'/4) φ²`!
    have hFp_ge : (1 / 2 + ofReal T δ' / 4) * φ ^ 2 ≤ Fp.supportTheta (piU T + φ) := by
      rw [(hFp_sup φ).2 hQA_pos, le_div_iff₀ hQA_pos]
      have h1 := mul_le_mul_of_nonneg_left hQA_le (show 0 ≤ (1 / 2 + ofReal T δ' / 4) * φ ^ 2 by positivity)
      have h2 := mul_le_mul (show 1 + ofReal T δ' ≤ R_p by linarith only [hRp_ge, hδ'T_le0]) hsin2_ge (by nlinarith only [hδ'T_le1, sq_nonneg φ]) (by positivity)
      have hcoef : (1 / 2 + ofReal T δ' / 4) * (2 * (1 + ofReal T δ' / 10)) ≤ (1 + ofReal T δ') * (1 - ofReal T δ' / 10) := by
        nlinarith only [hδ'T_pos, hδ'T_le1]
      have h3 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg φ)
      linarith only [h1, h2, h3,
        show (1 / 2 + ofReal T δ' / 4) * φ ^ 2 * (2 * (1 + ofReal T δ' / 10)) =
          (1 / 2 + ofReal T δ' / 4) * (2 * (1 + ofReal T δ' / 10)) * φ ^ 2 by ring,
        show (1 + ofReal T δ') * ((1 - ofReal T δ' / 10) * φ ^ 2) =
          (1 + ofReal T δ') * (1 - ofReal T δ' / 10) * φ ^ 2 by ring]
    have hF0_le : F₀.supportTheta (piU T + φ) - F₀.supportTheta (piU T) ≤ (1 / 2 + ofReal T δ' / 16) * φ ^ 2 := by
      have h := hF0_ub φ (by linarith only [hφ_q])
      have h200 : 200 * (η + (E_p.supportTheta θ_p - E₀.supportTheta θ_p)) ≤ ofReal T δ' / 8 := by
        have h1 := (isInfinitesimal_iff_lt.mp hη_inf) (δ' / 3200) (by positivity)
        have h2 := (isInfinitesimal_iff_lt.mp hgap_inf) (δ' / 3200) (by positivity)
        rw [abs_of_nonneg hη0, map_div₀, map_ofNat] at h1
        rw [abs_of_nonneg hgap_nn, map_div₀, map_ofNat] at h2
        linarith only [h1, h2]
      exact le_trans h (mul_le_mul_of_nonneg_right (by linarith only [h200]) (sq_nonneg φ))
    have hc_eq : ofReal T c_p = ofReal T δ' / 16 := by dsimp only [c_p]; rw [map_div₀, map_ofNat]
    rw [hc_eq]; nlinarith only [hFp_ge, hF0_le, sq_nonneg φ, hδ'T_pos]

/-! ### Part 5: Lemmas 3.5 (`lem:2basin`) & 3.6 (`lem:chord_basin`) — Inner Quadratic Bounds -/

set_option maxHeartbeats 1600000 in
/-- **Lemma 3.5 (`lem:2basin`):** Global Two-Basin Inner Quadratic Bound for Singleton Shadow.
Let `E ⊆ unitDisk2DU T` have `IsInfinitesimal E.aMax`, global minimizer `θ₊` of `1 - E.supportTheta θ`
with `IsInfinitesimal (1 - E.supportTheta θ₊)`, `E.supportDeriv1 θ₊ = 0`, and
`E.curvRadius θ₊ ≤ 1 - ofReal T (2 * δ₀)` (standard `δ₀ ∈ (0, 1/2]`).
Then there exist standard reals `φ₁ > 0, c_- > 0`, a split angle `θ₀*`, and centers `θL, θR` such that
for EVERY `θ` with `|θ - θ₊| ≤ ofReal T φ₁`:
- if `θ ≤ θ₀*` then `ofReal T c_- * (θ - θL) ^ 2 ≤ 1 - E.supportTheta θ`,
- if `θ₀* ≤ θ` then `ofReal T c_- * (θ - θR) ^ 2 ≤ 1 - E.supportTheta θ`! -/
theorem lem_3_5_two_basin {T : UltraTree} (E : ShapeEllipseU T)
    (hEB : E.toSet ⊆ unitDisk2DU T) (haMax_inf : IsInfinitesimal E.aMax)
    (θ_p : T.carrier)
    (hmin : ∀ θ : T.carrier, E.supportTheta θ ≤ E.supportTheta θ_p)
    (hgap_inf : IsInfinitesimal (1 - E.supportTheta θ_p))
    (hstat : E.supportDeriv1 θ_p = 0)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 2)
    (hR_lt : E.curvRadius θ_p ≤ 1 - ofReal T (2 * δ₀)) :
    ∃ (φ₁ c_m : ℝ) (θ_split θ_L θ_R : T.carrier), 0 < φ₁ ∧ 0 < c_m ∧
      ∀ θ : T.carrier, |θ - θ_p| ≤ ofReal T φ₁ →
        (θ ≤ θ_split → ofReal T c_m * (θ - θ_L) ^ 2 ≤ 1 - E.supportTheta θ) ∧
        (θ_split ≤ θ → ofReal T c_m * (θ - θ_R) ^ 2 ≤ 1 - E.supportTheta θ) := by
  -- Rotate `E` by `α := piU T / 2 - ψ` so major axis is vertical (`s11' = b²`, `s12' = 0`, `s22' = a²`)!
  set a := E.aMax
  set b := E.aMin
  have ha_pos : 0 < a := aMax_pos T E
  have hb_pos : 0 < b := aMin_pos T E
  have hba : b ≤ a := aMin_le_aMax T E
  obtain ⟨ψ, hdec⟩ := exists_principal_angle_decomp E
  set α : T.carrier := piU T / 2 - ψ
  set E' := E.rotate α
  set φp : T.carrier := θ_p + α
  have hE'_sup : ∀ φ, E'.supportTheta φ = E.supportTheta (φ - α) := fun φ => rotate_supportTheta E α φ
  have hE'_q : ∀ φ : T.carrier, E'.quadForm (cosU T φ, sinU T φ) = b ^ 2 + (a ^ 2 - b ^ 2) * sinU T φ ^ 2 := fun φ => by
    rw [quadForm_rotate, hdec (φ - α), show φ - α - ψ = φ - piU T / 2 by dsimp only [α]; ring,
      cosU_sub, sinU_sub, cosU_pi_div_two, sinU_pi_div_two]
    linear_combination b ^ 2 * cosU_sq_add_sinU_sq T φ
  have hE'B : E'.toSet ⊆ unitDisk2DU T := by
    dsimp only [E']
    have hru : ((unitDisk T).rotate α).toSet = unitDisk2DU T := by
      simpa [rotNP, neg_neg] using rotNP_unitDisk (T := T) (-α)
    rw [← hru]; exact (rotate_subset_iff _ _ _).mpr (by rw [unitDisk_toSet]; exact hEB)
  have hE'_R : ∀ φ, E'.curvRadius φ = a ^ 2 * b ^ 2 / (E'.halfWidth (cosU T φ, sinU T φ)) ^ 3 := fun φ => by
    have h1 : E'.curvRadius φ = E.curvRadius (φ - α) := curvRadius_rotate E α φ
    have h2 : E'.halfWidth (cosU T φ, sinU T φ) = E.halfWidth (cosU T (φ - α), sinU T (φ - α)) := halfWidth_rotate E α φ
    rw [h1, h2, curvRadius_eq_principal]; ring
  -- Subcase 1: `a² / b ≤ 1 - δ₀` (or `|sinU T φp| ≥ 1/8`):
  -- Then on `|φ - φp| ≤ 1/16`, `E'.curvRadius φ ≤ 1 - δ₀ / 2` EVERYWHERE, so `Ψ_-''(φ) = E'.supportTheta φ - E'.curvRadius φ ≥ δ₀ / 4`!
  -- Single-basin `taylor2_boundsU` finishes immediately!
  have hδ₀T_pos : (0 : T.carrier) < ofReal T δ₀ := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hδ₀
  have hsingle_of_R : ∀ (φ₁ : ℝ) (c_d2 : ℝ), 0 < φ₁ → 0 < c_d2 →
      (∀ φ : T.carrier, |φ - φp| ≤ ofReal T φ₁ → ofReal T c_d2 ≤ E'.supportTheta φ - E'.curvRadius φ) →
      ∃ (φ₁' c_m : ℝ) (θ_split θ_L θ_R : T.carrier), 0 < φ₁' ∧ 0 < c_m ∧
        ∀ θ : T.carrier, |θ - θ_p| ≤ ofReal T φ₁' →
          (θ ≤ θ_split → ofReal T c_m * (θ - θ_L) ^ 2 ≤ 1 - E.supportTheta θ) ∧
          (θ_split ≤ θ → ofReal T c_m * (θ - θ_R) ^ 2 ≤ 1 - E.supportTheta θ) := by
    intro φ₁ c_d2 hφ₁ hc_d2 hd2_lb
    refine ⟨φ₁, c_d2 / 2, θ_p, θ_p, θ_p, hφ₁, by positivity, fun θ hθ => ?_⟩
    have hM : ∀ φ : T.carrier, θ_p - ofReal T φ₁ ≤ φ → φ ≤ θ_p + ofReal T φ₁ →
        ofReal T c_d2 ≤ (unitDisk T).supportDeriv2 φ - E.supportDeriv2 φ ∧
        (unitDisk T).supportDeriv2 φ - E.supportDeriv2 φ ≤ 2 := fun φ h1 h2 => by
      rw [unitDisk_supportDeriv2, zero_sub]; unfold supportDeriv2
      have hφ_abs : |(φ + α) - φp| ≤ ofReal T φ₁ := by
        rw [show φ + α - φp = φ - θ_p by dsimp only [φp]; ring]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hlb := hd2_lb (φ + α) hφ_abs
      rw [hE'_sup, curvRadius_rotate, show φ + α - α = φ by ring] at hlb
      refine ⟨by linarith, ?_⟩
      have hRnn : 0 ≤ E.curvRadius φ := div_nonneg E.det_pos.le (pow_nonneg (sqrtU_nonneg T _) 3)
      have hsup1 : E.supportTheta φ ≤ 1 := (aMax_le_one_of_subset_unitDisk hEB).2 (cosU T φ, sinU T φ) (cosU_sq_add_sinU_sq T φ)
      linarith
    have hφ₁_T : (0 : T.carrier) < ofReal T φ₁ := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hφ₁
    have htay := (taylor2_boundsU T E (unitDisk T) hM (θ₁ := θ_p) (θ₂ := θ)
      (by linarith) (by linarith) (by linarith [(abs_le.mp hθ).1]) (by linarith [(abs_le.mp hθ).2])).1
    dsimp only at htay
    have hud1 : (unitDisk T).supportDeriv1 θ_p = 0 := by dsimp only [unitDisk, supportDeriv1, quadThetaDeriv1]; ring
    rw [unitDisk_supportTheta, unitDisk_supportTheta, hud1, hstat, sub_zero, zero_mul, add_zero] at htay
    have hgap_nn : 0 ≤ 1 - E.supportTheta θ_p := by
      have hsup1 : E.supportTheta θ_p ≤ 1 := (aMax_le_one_of_subset_unitDisk hEB).2 (cosU T θ_p, sinU T θ_p) (cosU_sq_add_sinU_sq T θ_p)
      linarith
    have hc_eq : ofReal T (c_d2 / 2) = ofReal T c_d2 / 2 := by rw [map_div₀, map_ofNat]
    rw [hc_eq]; exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  -- Check Subcase 1a (`a² / b ≤ 1 - δ₀`) OR Subcase 1b (`1/8 ≤ |sinU T φp|`)!
  by_cases hsub1a : a ^ 2 / b ≤ 1 - ofReal T δ₀
  · apply hsingle_of_R (min (1 / 4) (δ₀ / 8)) (δ₀ / 2) (lt_min (by norm_num) (by positivity)) (by positivity)
    intro φ hφ
    have hR_le : E'.curvRadius φ ≤ a ^ 2 / b := by
      rw [hE'_R φ]
      have hw_ge : b ≤ E'.halfWidth (cosU T φ, sinU T φ) := by
        have hq : b ^ 2 ≤ E'.quadForm (cosU T φ, sinU T φ) := by
          rw [hE'_q φ]
          have hnn : 0 ≤ a ^ 2 - b ^ 2 := by nlinarith only [hba, hb_pos]
          have hmul : 0 ≤ (a ^ 2 - b ^ 2) * sinU T φ ^ 2 := mul_nonneg hnn (sq_nonneg _)
          linarith
        have := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos hb_pos] at this
      have hw3 : b ^ 3 ≤ (E'.halfWidth (cosU T φ, sinU T φ)) ^ 3 := pow_le_pow_left₀ hb_pos.le hw_ge 3
      rw [div_le_div_iff₀ (pow_pos (lt_of_lt_of_le hb_pos hw_ge) 3) hb_pos]
      have := mul_le_mul_of_nonneg_left hw3 (pow_nonneg ha_pos.le 2)
      linarith only [this, show a ^ 2 * b ^ 2 * b = a ^ 2 * b ^ 3 by ring]
    -- Also `E'.supportTheta φ ≥ 1 - δ₀ / 2` on `|φ - φp| ≤ δ₀ / 8` (since `|E'.supportTheta φ - E'.supportTheta φp| ≤ 2 |φ - φp|`)!
    have hsup_ge : 1 - ofReal T δ₀ / 2 ≤ E'.supportTheta φ := by
      have hcx_le : |E'.cx| ≤ 1 := by
        have h1 := (aMax_le_one_of_subset_unitDisk hE'B).2 (1, 0) (by norm_num)
        have h2 := (aMax_le_one_of_subset_unitDisk hE'B).2 (-1, 0) (by norm_num)
        have h1' : E'.supportFn (1, 0) = E'.cx + sqrtU T E'.s11 := by simp [supportFn, halfWidth, quadForm]
        have h2' : E'.supportFn (-1, 0) = -E'.cx + sqrtU T E'.s11 := by simp [supportFn, halfWidth, quadForm]
        rw [abs_le]; constructor <;> linarith [sqrtU_nonneg T E'.s11]
      have hcy_le : |E'.cy| ≤ 1 := by
        have h1 := (aMax_le_one_of_subset_unitDisk hE'B).2 (0, 1) (by norm_num)
        have h2 := (aMax_le_one_of_subset_unitDisk hE'B).2 (0, -1) (by norm_num)
        have h1' : E'.supportFn (0, 1) = E'.cy + sqrtU T E'.s22 := by simp [supportFn, halfWidth, quadForm]
        have h2' : E'.supportFn (0, -1) = -E'.cy + sqrtU T E'.s22 := by simp [supportFn, halfWidth, quadForm]
        rw [abs_le]; constructor <;> linarith [sqrtU_nonneg T E'.s22]
      have hcdiff : |cosU T φp - cosU T φ| ≤ |φ - φp| := by rw [abs_sub_comm φ φp]; exact abs_cosU_sub_le T φp φ
      have hsdiff : |sinU T φp - sinU T φ| ≤ |φ - φp| := by rw [abs_sub_comm φ φp]; exact abs_sinU_sub_le T φp φ
      have hw_le_a : E'.halfWidth (cosU T φp, sinU T φp) ≤ a := by
        have hq : E'.quadForm (cosU T φp, sinU T φp) ≤ a ^ 2 := by
          rw [hE'_q φp]; have hcs := cosU_sq_add_sinU_sq T φp
          have : b ^ 2 ≤ a ^ 2 := by nlinarith only [hba, hb_pos]
          nlinarith only [hcs, this, sq_nonneg (cosU T φp)]
        have := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos ha_pos] at this
      have ha_sm : a < ofReal T (δ₀ / 8) := by
        have h := (isInfinitesimal_iff_lt.mp haMax_inf) (δ₀ / 8) (by positivity)
        rwa [abs_of_pos ha_pos] at h
      have hgap_sm : 1 - E'.supportTheta φp < ofReal T (δ₀ / 8) := by
        rw [hE'_sup, show φp - α = θ_p by dsimp only [φp]; ring]
        have h := (isInfinitesimal_iff_lt.mp hgap_inf) (δ₀ / 8) (by positivity)
        have hnn : 0 ≤ 1 - E.supportTheta θ_p := by
          have hsup1 : E.supportTheta θ_p ≤ 1 := (aMax_le_one_of_subset_unitDisk hEB).2 (cosU T θ_p, sinU T θ_p) (cosU_sq_add_sinU_sq T θ_p)
          linarith
        rwa [abs_of_nonneg hnn] at h
      have h1 : E'.cx * (cosU T φp - cosU T φ) ≤ |φ - φp| := by
        have ha := le_abs_self (E'.cx * (cosU T φp - cosU T φ)); rw [abs_mul] at ha
        have hm := mul_le_mul hcx_le hcdiff (abs_nonneg _) zero_le_one; linarith
      have h2 : E'.cy * (sinU T φp - sinU T φ) ≤ |φ - φp| := by
        have ha := le_abs_self (E'.cy * (sinU T φp - sinU T φ)); rw [abs_mul] at ha
        have hm := mul_le_mul hcy_le hsdiff (abs_nonneg _) zero_le_one; linarith
      have hφ_d8 : |φ - φp| ≤ ofReal T δ₀ / 8 := by
        have hle : ofReal T (min (1 / 4) (δ₀ / 8)) ≤ ofReal T (δ₀ / 8) := (ofReal_le_iff T).mpr (min_le_right _ _)
        rw [map_div₀, map_ofNat] at hle; linarith
      have hdiff_le : E'.supportTheta φp - E'.supportTheta φ ≤ 2 * |φ - φp| + a := by
        have hw0 : 0 ≤ E'.halfWidth (cosU T φ, sinU T φ) := sqrtU_nonneg T _
        dsimp only [supportTheta, supportFn]
        linarith only [h1, h2, hw_le_a, hw0]
      rw [map_div₀, map_ofNat] at ha_sm hgap_sm
      linarith only [hdiff_le, hφ_d8, ha_sm, hgap_sm]
    have hd_eq : ofReal T (δ₀ / 2) = ofReal T δ₀ / 2 := by rw [map_div₀, map_ofNat]
    rw [hd_eq]; linarith only [hR_le, hsub1a, hsup_ge]
  · -- Subcase 2: `1 - δ₀ < a² / b`!
    push Not at hsub1a
    by_cases hsin_big : ofReal T (δ₀ / 16) ≤ |sinU T φp|
    · -- Subcase 2a: `|sin φp| ≥ δ₀ / 16` → single basin on `|φ - φp| ≤ δ₀ / 32`!
      apply hsingle_of_R (δ₀ / 32) (1 / 2) (by positivity) (by norm_num)
      intro φ hφ
      have hφ_32 : |φ - φp| ≤ ofReal T δ₀ / 32 := by rwa [map_div₀, map_ofNat] at hφ
      have hδ₀_le_half : ofReal T δ₀ ≤ (1 / 2 : T.carrier) := by
        have := (ofReal_le_iff T).mpr hδ₀_le; rwa [map_div₀, map_one, map_ofNat] at this
      have hsin_φ : ofReal T δ₀ / 32 ≤ |sinU T φ| := by
        have hsdiff : |sinU T φp - sinU T φ| ≤ |φ - φp| := by rw [abs_sub_comm φ φp]; exact abs_sinU_sub_le T φp φ
        have htri := abs_sub_abs_le_abs_sub (sinU T φp) (sinU T φ)
        rw [map_div₀, map_ofNat] at hsin_big
        linarith only [hsin_big, htri, hsdiff, hφ_32]
      have hw_ge : (ofReal T δ₀ / 64) * a ≤ E'.halfWidth (cosU T φ, sinU T φ) := by
        have ha_sm : a ≤ 1 / 4 := by
          have h := (isInfinitesimal_iff_lt.mp haMax_inf) (1 / 4) (by norm_num)
          rw [abs_of_pos ha_pos, map_div₀, map_one, map_ofNat] at h; exact h.le
        have hb_le : b ≤ 2 * a ^ 2 := by
          have h2 : (1 / 2 : T.carrier) * b ≤ a ^ 2 := by
            have := (lt_div_iff₀ hb_pos).mp (lt_of_le_of_lt (show (1 / 2 : T.carrier) ≤ 1 - ofReal T δ₀ by linarith) hsub1a); linarith
          linarith
        have hq : ((ofReal T δ₀ / 64) * a) ^ 2 ≤ E'.quadForm (cosU T φ, sinU T φ) := by
          rw [hE'_q φ]
          have hs2 : (ofReal T δ₀ / 32) ^ 2 ≤ sinU T φ ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hsin_φ 2; rwa [sq_abs] at this
          have hb2 : b ^ 2 ≤ (1 / 2 : T.carrier) * a ^ 2 := by
            have : b ^ 2 ≤ 4 * a ^ 4 := by nlinarith only [hb_le, hb_pos]
            have ha2 : a ^ 2 ≤ 1 / 16 := by nlinarith only [ha_sm, ha_pos]
            have ha4 : 4 * a ^ 4 ≤ (1 / 2 : T.carrier) * a ^ 2 := by nlinarith only [ha2, sq_nonneg a]
            linarith only [this, ha4]
          have hm := mul_le_mul_of_nonneg_left hs2 (show 0 ≤ a ^ 2 - b ^ 2 by nlinarith only [hb2, ha_pos])
          have hfac : ((ofReal T δ₀ / 64) * a) ^ 2 ≤ (1 / 2 : T.carrier) * a ^ 2 * (ofReal T δ₀ / 32) ^ 2 := by
            have : 0 ≤ a ^ 2 * (ofReal T δ₀) ^ 2 := by positivity
            nlinarith only [this, show ((ofReal T δ₀ / 64) * a) ^ 2 = (1 / 4096 : T.carrier) * (a ^ 2 * (ofReal T δ₀) ^ 2) by ring,
              show (1 / 2 : T.carrier) * a ^ 2 * (ofReal T δ₀ / 32) ^ 2 = (1 / 2048 : T.carrier) * (a ^ 2 * (ofReal T δ₀) ^ 2) by ring]
          have hm2 := mul_le_mul_of_nonneg_right (show (1 / 2 : T.carrier) * a ^ 2 ≤ a ^ 2 - b ^ 2 by linarith only [hb2]) (sq_nonneg (ofReal T δ₀ / 32))
          nlinarith only [hm, hm2, hfac, sq_nonneg b]
        have := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos (by positivity)] at this
      have hR_sm : E'.curvRadius φ ≤ (1 / 10 : T.carrier) := by
        rw [hE'_R φ, div_le_iff₀ (pow_pos (lt_of_lt_of_le (by positivity) hw_ge) 3)]
        have hw3 : (ofReal T δ₀ / 64) ^ 3 * a ^ 3 ≤ (E'.halfWidth (cosU T φ, sinU T φ)) ^ 3 := by
          have := pow_le_pow_left₀ (by positivity) hw_ge 3
          linarith only [this, show ((ofReal T δ₀ / 64) * a) ^ 3 = (ofReal T δ₀ / 64) ^ 3 * a ^ 3 by ring]
        have ha_sm : a ≤ (1 / 10 : T.carrier) * (ofReal T δ₀ / 64) ^ 3 := by
          have h := (isInfinitesimal_iff_lt.mp haMax_inf) ((1 / 10) * (δ₀ / 64) ^ 3) (by positivity)
          rw [abs_of_pos ha_pos, map_mul, map_div₀, map_one, map_ofNat, map_pow, map_div₀, map_ofNat] at h; exact h.le
        have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith only [hba, hb_pos]
        have h1 : a ^ 2 * b ^ 2 ≤ a ^ 4 := by nlinarith only [hb2, sq_nonneg a]
        have h2 := mul_le_mul_of_nonneg_right ha_sm (pow_nonneg ha_pos.le 3)
        have h3 := mul_le_mul_of_nonneg_left hw3 (by norm_num : (0 : T.carrier) ≤ 1 / 10)
        linarith only [h1, h2, h3, show a * a ^ 3 = a ^ 4 by ring,
          show (1 / 10 : T.carrier) * (ofReal T δ₀ / 64) ^ 3 * a ^ 3 = (1 / 10 : T.carrier) * ((ofReal T δ₀ / 64) ^ 3 * a ^ 3) by ring]
      have hsup_ge : (7 / 10 : T.carrier) ≤ E'.supportTheta φ := by
        have hcx_le : |E'.cx| ≤ 1 := by
          have h1 := (aMax_le_one_of_subset_unitDisk hE'B).2 (1, 0) (by norm_num)
          have h2 := (aMax_le_one_of_subset_unitDisk hE'B).2 (-1, 0) (by norm_num)
          have h1' : E'.supportFn (1, 0) = E'.cx + sqrtU T E'.s11 := by simp [supportFn, halfWidth, quadForm]
          have h2' : E'.supportFn (-1, 0) = -E'.cx + sqrtU T E'.s11 := by simp [supportFn, halfWidth, quadForm]
          rw [abs_le]; constructor <;> linarith [sqrtU_nonneg T E'.s11]
        have hcy_le : |E'.cy| ≤ 1 := by
          have h1 := (aMax_le_one_of_subset_unitDisk hE'B).2 (0, 1) (by norm_num)
          have h2 := (aMax_le_one_of_subset_unitDisk hE'B).2 (0, -1) (by norm_num)
          have h1' : E'.supportFn (0, 1) = E'.cy + sqrtU T E'.s22 := by simp [supportFn, halfWidth, quadForm]
          have h2' : E'.supportFn (0, -1) = -E'.cy + sqrtU T E'.s22 := by simp [supportFn, halfWidth, quadForm]
          rw [abs_le]; constructor <;> linarith [sqrtU_nonneg T E'.s22]
        have hcdiff : |cosU T φp - cosU T φ| ≤ |φ - φp| := by rw [abs_sub_comm φ φp]; exact abs_cosU_sub_le T φp φ
        have hsdiff : |sinU T φp - sinU T φ| ≤ |φ - φp| := by rw [abs_sub_comm φ φp]; exact abs_sinU_sub_le T φp φ
        have hw_le_a : E'.halfWidth (cosU T φp, sinU T φp) ≤ a := by
          have hq : E'.quadForm (cosU T φp, sinU T φp) ≤ a ^ 2 := by
            rw [hE'_q φp]; have hcs := cosU_sq_add_sinU_sq T φp
            nlinarith only [hcs, show b ^ 2 ≤ a ^ 2 by nlinarith only [hba, hb_pos], sq_nonneg (cosU T φp)]
          have := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos ha_pos] at this
        have ha_sm : a ≤ 1 / 100 := by
          have h := (isInfinitesimal_iff_lt.mp haMax_inf) (1 / 100) (by norm_num)
          rw [abs_of_pos ha_pos, map_div₀, map_one, map_ofNat] at h; exact h.le
        have hgap_sm : 1 - E'.supportTheta φp ≤ 1 / 100 := by
          rw [hE'_sup, show φp - α = θ_p by dsimp only [φp]; ring]
          have h := (isInfinitesimal_iff_lt.mp hgap_inf) (1 / 100) (by norm_num)
          have hnn : 0 ≤ 1 - E.supportTheta θ_p := by
            have hsup1 : E.supportTheta θ_p ≤ 1 := (aMax_le_one_of_subset_unitDisk hEB).2 (cosU T θ_p, sinU T θ_p) (cosU_sq_add_sinU_sq T θ_p)
            linarith
          rw [abs_of_nonneg hnn, map_div₀, map_one, map_ofNat] at h; exact h.le
        have h1 : E'.cx * (cosU T φp - cosU T φ) ≤ |φ - φp| := by
          have ha := le_abs_self (E'.cx * (cosU T φp - cosU T φ)); rw [abs_mul] at ha
          have hm := mul_le_mul hcx_le hcdiff (abs_nonneg _) zero_le_one; linarith
        have h2 : E'.cy * (sinU T φp - sinU T φ) ≤ |φ - φp| := by
          have ha := le_abs_self (E'.cy * (sinU T φp - sinU T φ)); rw [abs_mul] at ha
          have hm := mul_le_mul hcy_le hsdiff (abs_nonneg _) zero_le_one; linarith
        have hw0 : 0 ≤ E'.halfWidth (cosU T φ, sinU T φ) := sqrtU_nonneg T _
        dsimp only [supportTheta, supportFn] at hgap_sm ⊢
        linarith only [h1, h2, hw_le_a, hw0, hφ_32, hδ₀_le_half, ha_sm, hgap_sm]
      rw [map_div₀, map_one, map_ofNat]; linarith only [hR_sm, hsup_ge]
    · -- Subcase 2b (TRUE TWO-BASIN CASE): `1 - δ₀ < a² / b` AND `|sinU T φp| < δ₀ / 16`!
      push Not at hsin_big
      have hδ₀_le_half : ofReal T δ₀ ≤ (1 / 2 : T.carrier) := by
        have := (ofReal_le_iff T).mpr hδ₀_le; rwa [map_div₀, map_one, map_ofNat] at this
      have hsin_lt_d16 : |sinU T φp| < ofReal T δ₀ / 16 := by rwa [map_div₀, map_ofNat] at hsin_big
      have hsin_lt_8 : |sinU T φp| < (1 / 8 : T.carrier) := by linarith only [hsin_lt_d16, hδ₀_le_half]
      set sgn_c : T.carrier := if 0 ≤ cosU T φp then 1 else -1
      have hsgn_sq : sgn_c ^ 2 = 1 := by dsimp only [sgn_c]; split_ifs <;> norm_num
      have hcos_abs_ge : (7 / 8 : T.carrier) ≤ |cosU T φp| := by
        have hcs := cosU_sq_add_sinU_sq T φp
        have hs2 : sinU T φp ^ 2 < 1 / 64 := by
          nlinarith only [hsin_lt_8, sq_abs (sinU T φp), abs_nonneg (sinU T φp)]
        nlinarith only [hcs, hs2, sq_abs (cosU T φp), abs_nonneg (cosU T φp)]
      have hcos_sgn_eq : sgn_c * cosU T φp = |cosU T φp| := by
        dsimp only [sgn_c]; split_ifs with h0
        · rw [one_mul, abs_of_nonneg h0]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h0)]
      set Δ_s : T.carrier := lift1 Real.arcsin T (sgn_c * sinU T φp)
      have hΔ_props : sinU T Δ_s = sgn_c * sinU T φp ∧ cosU T Δ_s = |cosU T φp| ∧ |Δ_s| ≤ (1 / 4 : T.carrier) := by
        have hxs : |sgn_c * sinU T φp| ≤ (1 / 8 : T.carrier) := by
          rw [abs_mul, show |sgn_c| = 1 by dsimp only [sgn_c]; split_ifs <;> norm_num, one_mul]; exact hsin_lt_8.le
        obtain ⟨h1, h2, h3⟩ := lift1_arcsin_8 T (sgn_c * sinU T φp) hxs
        have hcos_eq : sqrtU T (1 - (sgn_c * sinU T φp) ^ 2) = |cosU T φp| := by
          rw [mul_pow, hsgn_sq, one_mul]
          have hcs := cosU_sq_add_sinU_sq T φp
          rw [show 1 - sinU T φp ^ 2 = cosU T φp ^ 2 by linarith, sqrtU_sq_eq_abs]
        exact ⟨h1, by rw [h2, hcos_eq], h3⟩
      set θ_split : T.carrier := θ_p - Δ_s
      set C_x : T.carrier := sgn_c * E'.cx
      set C_y : T.carrier := sgn_c * E'.cy
      have hsup_loc : ∀ ψ : T.carrier,
          E.supportTheta (θ_split + ψ) =
            C_x * cosU T ψ + C_y * sinU T ψ + sqrtU T (b ^ 2 + (a ^ 2 - b ^ 2) * sinU T ψ ^ 2) := fun ψ => by
        have h1 : E.supportTheta (θ_split + ψ) = E'.supportTheta (φp - Δ_s + ψ) := by
          rw [hE'_sup]; congr 1; dsimp only [θ_split, φp]; ring
        rw [h1]
        have hc0 : cosU T (φp - Δ_s) = sgn_c := by
          rw [cosU_sub, hΔ_props.1, hΔ_props.2.1, ← hcos_sgn_eq]
          linear_combination sgn_c * cosU_sq_add_sinU_sq T φp
        have hs0 : sinU T (φp - Δ_s) = 0 := by
          rw [sinU_sub, hΔ_props.1, hΔ_props.2.1, ← hcos_sgn_eq]; ring
        have hc : cosU T (φp - Δ_s + ψ) = sgn_c * cosU T ψ := by rw [cosU_add, hc0, hs0]; ring
        have hs : sinU T (φp - Δ_s + ψ) = sgn_c * sinU T ψ := by rw [sinU_add, hc0, hs0]; ring
        dsimp only [supportTheta, supportFn, halfWidth]
        rw [hE'_q, hc, hs, mul_pow, hsgn_sq, one_mul]; dsimp only [C_x, C_y]; ring
      set s_y : T.carrier := if 0 ≤ sinU T Δ_s then 1 else -1
      have hsy_sq : s_y ^ 2 = 1 := by dsimp only [s_y]; split_ifs <;> norm_num
      set t_p : T.carrier := s_y * sinU T Δ_s
      have htp_nn : 0 ≤ t_p := by dsimp only [t_p, s_y]; split_ifs with h0 <;> linarith
      have htp_lt : t_p < ofReal T δ₀ / 16 := by
        have habs : |t_p| = |sinU T φp| := by
          dsimp only [t_p]; rw [hΔ_props.1, abs_mul, abs_mul,
            show |s_y| = 1 by dsimp only [s_y]; split_ifs <;> norm_num,
            show |sgn_c| = 1 by dsimp only [sgn_c]; split_ifs <;> norm_num]; ring
        rw [abs_of_nonneg htp_nn] at habs; linarith only [habs, hsin_lt_d16]
      set S_p : T.carrier := sqrtU T (b ^ 2 + (a ^ 2 - b ^ 2) * t_p ^ 2)
      have ha2b2_nn : 0 ≤ a ^ 2 - b ^ 2 := by nlinarith only [hba, hb_pos]
      have hSp_pos : 0 < S_p := sqrtU_pos T (by positivity)
      have hSp_sq : S_p ^ 2 = b ^ 2 + (a ^ 2 - b ^ 2) * t_p ^ 2 := sqrtU_sq T (by positivity)
      have hSp_eq_w : S_p = E'.halfWidth (cosU T φp, sinU T φp) := by
        dsimp only [S_p, t_p, halfWidth]; rw [hE'_q φp, mul_pow, hsy_sq, one_mul, hΔ_props.1, mul_pow, hsgn_sq, one_mul]
      -- Stationarity at `Δ_s`: `s_y * C_y * cos Δ_s = (C_x - (a² - b²) * cos Δ_s / S_p) * t_p`!
      have hstat_loc : -C_x * sinU T Δ_s + C_y * cosU T Δ_s + (a ^ 2 - b ^ 2) * sinU T Δ_s * cosU T Δ_s / S_p = 0 := by
        have h1 : E'.supportDeriv1 φp = 0 := by
          dsimp only [E']; rw [supportDeriv1_rotate, show φp - α = θ_p by dsimp only [φp]; ring, hstat]
        have hs11' : E'.s11 = b ^ 2 := by have := hE'_q 0; simp [quadForm, cosU_zero, sinU_zero] at this; exact this
        have hs22' : E'.s22 = a ^ 2 := by have := hE'_q (piU T / 2); simp [quadForm, cosU_pi_div_two, sinU_pi_div_two] at this; exact this
        have hs12' : E'.s12 = 0 := by
          have := hE'_q (piU T / 4)
          have hc : cosU T (piU T / 4) = ofReal T (Real.cos (Real.pi / 4)) := by
            have : piU T / 4 = ofReal T (Real.pi / 4) := by dsimp only [piU]; rw [map_div₀, map_ofNat]
            rw [this]; simpa [cosU] using lift1_ofReal Real.cos T (Real.pi / 4)
          have hs : sinU T (piU T / 4) = ofReal T (Real.sin (Real.pi / 4)) := by
            have : piU T / 4 = ofReal T (Real.pi / 4) := by dsimp only [piU]; rw [map_div₀, map_ofNat]
            rw [this]; simpa [sinU] using lift1_ofReal Real.sin T (Real.pi / 4)
          have h4 : cosU T (piU T / 4) ^ 2 = 1 / 2 ∧ sinU T (piU T / 4) ^ 2 = 1 / 2 ∧
              cosU T (piU T / 4) * sinU T (piU T / 4) = 1 / 2 := by
            rw [hc, hs, Real.cos_pi_div_four, Real.sin_pi_div_four, ← map_pow, ← map_mul]
            have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
            have hm : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by rw [← sq, hsq]
            rw [hsq, hm, map_div₀, map_one, map_ofNat]; exact ⟨rfl, rfl, rfl⟩
          dsimp only [quadForm] at this; rw [hs11', hs22', h4.1, h4.2.1] at this
          have h2 : 2 * E'.s12 * (cosU T (piU T / 4) * sinU T (piU T / 4)) = 0 := by linarith
          rw [h4.2.2] at h2; linarith
        dsimp only [supportDeriv1, quadThetaDeriv1] at h1
        rw [← hSp_eq_w, hs11', hs12', hs22'] at h1
        have hsin_eq : sinU T φp = sgn_c * sinU T Δ_s := by rw [hΔ_props.1]; linear_combination -sinU T φp * hsgn_sq
        have hcos_eq : cosU T φp = sgn_c * cosU T Δ_s := by rw [hΔ_props.2.1, ← hcos_sgn_eq]; linear_combination -cosU T φp * hsgn_sq
        rw [hsin_eq, hcos_eq] at h1
        have hsimp : (2 * (a ^ 2 - b ^ 2) * (sgn_c * cosU T Δ_s) * (sgn_c * sinU T Δ_s) + 2 * 0 * ((sgn_c * cosU T Δ_s) ^ 2 - (sgn_c * sinU T Δ_s) ^ 2)) / (2 * S_p) =
            (a ^ 2 - b ^ 2) * sinU T Δ_s * cosU T Δ_s / S_p := by
          field_simp [hSp_pos.ne']; linear_combination (a ^ 2 - b ^ 2) * sinU T Δ_s * cosU T Δ_s * hsgn_sq
        dsimp only [C_x, C_y]; linear_combination h1 - hsimp
      have hCy_sy_nn : 0 ≤ s_y * C_y := by
        by_cases hsd0 : sinU T Δ_s = 0
        · rw [hsd0] at hstat_loc
          simp only [mul_zero, zero_mul, zero_div, add_zero, zero_add] at hstat_loc
          have hcos_pos : 0 < cosU T Δ_s := by rw [hΔ_props.2.1]; linarith
          have hCy0 : C_y = 0 := (mul_eq_zero.mp hstat_loc).resolve_right hcos_pos.ne'
          rw [hCy0, mul_zero]
        · have htp_pos : 0 < t_p := lt_of_le_of_ne htp_nn (Ne.symm (by dsimp only [t_p]; exact mul_ne_zero (by dsimp only [s_y]; split_ifs <;> norm_num) hsd0))
          have hm := hmin (θ_split - Δ_s)
          have h1 : E.supportTheta (θ_split + (-Δ_s)) ≤ E.supportTheta (θ_split + Δ_s) := by
            rw [show θ_split + Δ_s = θ_p by dsimp only [θ_split]; ring, show θ_split + -Δ_s = θ_split - Δ_s by ring]; exact hm
          rw [hsup_loc (-Δ_s), hsup_loc Δ_s, cosU_neg, sinU_neg, neg_sq] at h1
          have hprod : (s_y * C_y) * t_p = C_y * sinU T Δ_s := by dsimp only [t_p]; linear_combination C_y * sinU T Δ_s * hsy_sq
          exact nonneg_of_mul_nonneg_left (by linarith only [h1, hprod]) htp_pos
      -- Bound `C_x ≥ 1 - δ₀ / 8` and `C_x ≤ 1`!
      have hCx_le1 : C_x ≤ 1 := by
        have h1 := (aMax_le_one_of_subset_unitDisk hE'B).2 (1, 0) (by norm_num)
        have h2 := (aMax_le_one_of_subset_unitDisk hE'B).2 (-1, 0) (by norm_num)
        have h1' : E'.supportFn (1, 0) = E'.cx + sqrtU T E'.s11 := by simp [supportFn, halfWidth, quadForm]
        have h2' : E'.supportFn (-1, 0) = -E'.cx + sqrtU T E'.s11 := by simp [supportFn, halfWidth, quadForm]
        dsimp only [C_x, sgn_c]; split_ifs <;> linarith [sqrtU_nonneg T E'.s11]
      have hCx_ge : 1 - ofReal T δ₀ / 8 ≤ C_x := by
        have hcy_le1 : |C_y| ≤ 1 := by
          have h1 := (aMax_le_one_of_subset_unitDisk hE'B).2 (0, 1) (by norm_num)
          have h2 := (aMax_le_one_of_subset_unitDisk hE'B).2 (0, -1) (by norm_num)
          have h1' : E'.supportFn (0, 1) = E'.cy + sqrtU T E'.s22 := by simp [supportFn, halfWidth, quadForm]
          have h2' : E'.supportFn (0, -1) = -E'.cy + sqrtU T E'.s22 := by simp [supportFn, halfWidth, quadForm]
          dsimp only [C_y]; rw [abs_mul, show |sgn_c| = 1 by dsimp only [sgn_c]; split_ifs <;> norm_num, one_mul, abs_le]
          constructor <;> linarith [sqrtU_nonneg T E'.s22]
        have hsp_eq : E.supportTheta θ_p = C_x * cosU T Δ_s + C_y * sinU T Δ_s + S_p := by
          have h := hsup_loc Δ_s; rw [show θ_split + Δ_s = θ_p by dsimp only [θ_split]; ring] at h
          have hsq : sinU T Δ_s ^ 2 = t_p ^ 2 := by dsimp only [t_p]; rw [mul_pow, hsy_sq, one_mul]
          rwa [hsq] at h
        have hSp_le_a : S_p ≤ a := by
          have hq : b ^ 2 + (a ^ 2 - b ^ 2) * t_p ^ 2 ≤ a ^ 2 := by
            have ht2 : t_p ^ 2 ≤ 1 := by nlinarith only [htp_nn, htp_lt, hδ₀_le_half]
            nlinarith only [ht2, show 0 ≤ a ^ 2 - b ^ 2 by nlinarith only [hba, hb_pos]]
          have := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos ha_pos] at this
        have ha_sm : a < ofReal T δ₀ / 32 := by
          have h := (isInfinitesimal_iff_lt.mp haMax_inf) (δ₀ / 32) (by positivity)
          rwa [abs_of_pos ha_pos, map_div₀, map_ofNat] at h
        have hgap_sm : 1 - E.supportTheta θ_p < ofReal T δ₀ / 32 := by
          have h := (isInfinitesimal_iff_lt.mp hgap_inf) (δ₀ / 32) (by positivity)
          have hnn : 0 ≤ 1 - E.supportTheta θ_p := by
            have hsup1 : E.supportTheta θ_p ≤ 1 := (aMax_le_one_of_subset_unitDisk hEB).2 (cosU T θ_p, sinU T θ_p) (cosU_sq_add_sinU_sq T θ_p)
            linarith
          rwa [abs_of_nonneg hnn, map_div₀, map_ofNat] at h
        have hCy_s : C_y * sinU T Δ_s ≤ ofReal T δ₀ / 16 := by
          have h1 : C_y * sinU T Δ_s ≤ |C_y| * |sinU T Δ_s| := by rw [← abs_mul]; exact le_abs_self _
          have h2 : |sinU T Δ_s| = t_p := by rw [show |sinU T Δ_s| = |t_p| by dsimp only [t_p]; rw [abs_mul, show |s_y| = 1 by dsimp only [s_y]; split_ifs <;> norm_num, one_mul], abs_of_nonneg htp_nn]
          rw [h2] at h1; nlinarith only [h1, hcy_le1, htp_nn, htp_lt]
        have hcos_le1 : cosU T Δ_s ≤ 1 := by nlinarith [cosU_sq_add_sinU_sq T Δ_s, sq_nonneg (sinU T Δ_s)]
        have hcos_pos : 0 < cosU T Δ_s := by rw [hΔ_props.2.1]; linarith
        have hCx_c : 1 - ofReal T δ₀ / 8 ≤ C_x * cosU T Δ_s := by linarith only [hsp_eq, hSp_le_a, ha_sm, hgap_sm, hCy_s]
        have hCx_pos : 0 < C_x := by nlinarith only [hCx_c, hcos_pos, hδ₀_le_half]
        nlinarith only [hCx_c, hcos_le1, hCx_pos]
      -- Universal key inequality in `t := s_y * sin ψ` for ALL `|ψ| ≤ 1/2` (so `cos ψ > 0`):
      -- `E(θ_p) - E(θ_split + ψ) ≥ ((C_x - (a² - b²) / S_p) / 2) * (t - t_p)² + (S(t) - S_p)² / (2 S_p)`!
      have hkey_t : ∀ ψ : T.carrier, |ψ| ≤ (1 / 2 : T.carrier) →
          let t := s_y * sinU T ψ
          let St := sqrtU T (b ^ 2 + (a ^ 2 - b ^ 2) * t ^ 2)
          ((C_x - (a ^ 2 - b ^ 2) / S_p) / 2) * (t - t_p) ^ 2 + (St - S_p) ^ 2 / (2 * S_p) ≤
            E.supportTheta θ_p - E.supportTheta (θ_split + ψ) := by
        intro ψ hψ
        dsimp only
        set t := s_y * sinU T ψ
        set St := sqrtU T (b ^ 2 + (a ^ 2 - b ^ 2) * t ^ 2)
        have hSt_sq : St ^ 2 = b ^ 2 + (a ^ 2 - b ^ 2) * t ^ 2 := sqrtU_sq T (by positivity)
        have hcos_ψ_pos : (1 / 2 : T.carrier) ≤ cosU T ψ := by
          have h2 : 1 - cosU T ψ = 2 * sinU T (ψ / 2) ^ 2 := by
            have := cosU_add T (ψ / 2) (ψ / 2); rw [show ψ / 2 + ψ / 2 = ψ by ring] at this; linarith [cosU_sq_add_sinU_sq T (ψ / 2)]
          have hs2 : sinU T (ψ / 2) ^ 2 ≤ (ψ / 2) ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) (abs_sinU_le T (ψ / 2)) 2; rwa [sq_abs, sq_abs] at this
          have hψ2 : ψ ^ 2 ≤ 1 / 4 := by have := pow_le_pow_left₀ (abs_nonneg ψ) hψ 2; rw [sq_abs] at this; linarith
          linarith
        have hcos_Δ_pos : 0 < cosU T Δ_s := by rw [hΔ_props.2.1]; linarith
        -- Concavity of `u ↦ √(1 - u²)`: `c₀ - c - (t_p / c₀)(t - t_p) ≥ (1 / 2) * (t - t_p)²`!
        have hconc : (1 / 2 : T.carrier) * (t - t_p) ^ 2 ≤
            cosU T Δ_s - cosU T ψ + (t_p / cosU T Δ_s) * (t_p - t) := by
          have hcs1 : cosU T Δ_s ^ 2 + t_p ^ 2 = 1 := by
            dsimp only [t_p]; rw [mul_pow, hsy_sq, one_mul]; exact cosU_sq_add_sinU_sq T Δ_s
          have hcs2 : cosU T ψ ^ 2 + t ^ 2 = 1 := by
            dsimp only [t]; rw [mul_pow, hsy_sq, one_mul]; exact cosU_sq_add_sinU_sq T ψ
          have hcos_le1 : cosU T Δ_s ≤ 1 := by nlinarith only [hcs1, sq_nonneg t_p]
          have h1 : (cosU T Δ_s - cosU T ψ) ^ 2 + (t - t_p) ^ 2 =
              2 * (cosU T Δ_s ^ 2 - cosU T Δ_s * cosU T ψ + t_p * (t_p - t)) := by
            linear_combination hcs2 - hcs1
          rw [← mul_le_mul_iff_left₀ hcos_Δ_pos]
          have h2 : cosU T Δ_s * (cosU T Δ_s - cosU T ψ + t_p / cosU T Δ_s * (t_p - t)) =
              cosU T Δ_s ^ 2 - cosU T Δ_s * cosU T ψ + t_p * (t_p - t) := by
            field_simp [hcos_Δ_pos.ne']
          nlinarith only [h1, h2, hcos_le1, sq_nonneg (cosU T Δ_s - cosU T ψ), sq_nonneg (t - t_p)]
        -- Exact algebraic identity for `S_p - St`:
        have hS_id : S_p - St + ((a ^ 2 - b ^ 2) * t_p / S_p) * (t - t_p) =
            ((St - S_p) ^ 2 - (a ^ 2 - b ^ 2) * (t - t_p) ^ 2) / (2 * S_p) := by
          field_simp [hSp_pos.ne']
          linear_combination -(hSt_sq - hSp_sq)
        -- Substitute stationarity `s_y * C_y = (C_x / cos Δ_s - (a² - b²) / S_p) * t_p`!
        have hCy_eq : s_y * C_y = C_x * (t_p / cosU T Δ_s) - (a ^ 2 - b ^ 2) * t_p / S_p := by
          have h1 := congrArg (· * s_y) hstat_loc
          simp only [zero_mul] at h1
          have ht : sinU T Δ_s * s_y = t_p := by dsimp only [t_p]; ring
          have h2 : -C_x * t_p + (s_y * C_y) * cosU T Δ_s + (a ^ 2 - b ^ 2) * t_p * cosU T Δ_s / S_p = 0 := by
            linear_combination h1 + C_x * (sinU T Δ_s * s_y - t_p) - (a ^ 2 - b ^ 2) * cosU T Δ_s / S_p * (sinU T Δ_s * s_y - t_p)
          field_simp [hcos_Δ_pos.ne', hSp_pos.ne'] at h2 ⊢
          linarith only [h2]
        have hdiff_eq : E.supportTheta θ_p - E.supportTheta (θ_split + ψ) =
            C_x * (cosU T Δ_s - cosU T ψ) + (s_y * C_y) * (t_p - t) + (S_p - St) := by
          have h1 := hsup_loc Δ_s; rw [show θ_split + Δ_s = θ_p by dsimp only [θ_split]; ring] at h1
          have h2 := hsup_loc ψ
          have hsq1 : sinU T Δ_s ^ 2 = t_p ^ 2 := by dsimp only [t_p]; rw [mul_pow, hsy_sq, one_mul]
          have hsq2 : sinU T ψ ^ 2 = t ^ 2 := by dsimp only [t]; rw [mul_pow, hsy_sq, one_mul]
          rw [h1, h2, hsq1, hsq2]
          have hcy1 : C_y * sinU T Δ_s = (s_y * C_y) * t_p := by dsimp only [t_p]; linear_combination -C_y * sinU T Δ_s * hsy_sq
          have hcy2 : C_y * sinU T ψ = (s_y * C_y) * t := by dsimp only [t]; linear_combination -C_y * sinU T ψ * hsy_sq
          dsimp only [S_p, St]; rw [hcy1, hcy2]; ring
        have hCx_pos : 0 < C_x := by linarith only [hCx_ge, hδ₀_le_half]
        have h1 := mul_le_mul_of_nonneg_left hconc hCx_pos.le
        rw [hdiff_eq, hCy_eq]
        have halg : C_x * (cosU T Δ_s - cosU T ψ) + (C_x * (t_p / cosU T Δ_s) - (a ^ 2 - b ^ 2) * t_p / S_p) * (t_p - t) + (S_p - St) =
            C_x * (cosU T Δ_s - cosU T ψ + t_p / cosU T Δ_s * (t_p - t)) +
            (S_p - St + (a ^ 2 - b ^ 2) * t_p / S_p * (t - t_p)) := by ring
        rw [halg, hS_id]
        have halg2 : ((St - S_p) ^ 2 - (a ^ 2 - b ^ 2) * (t - t_p) ^ 2) / (2 * S_p) =
            (St - S_p) ^ 2 / (2 * S_p) - ((a ^ 2 - b ^ 2) / S_p / 2) * (t - t_p) ^ 2 := by
          field_simp [hSp_pos.ne']
        rw [halg2]; linarith only [h1, show C_x * ((1 / 2 : T.carrier) * (t - t_p) ^ 2) - (a ^ 2 - b ^ 2) / S_p / 2 * (t - t_p) ^ 2 =
          (C_x - (a ^ 2 - b ^ 2) / S_p) / 2 * (t - t_p) ^ 2 by ring]
      -- Now prove `(δ₀ / 32) * (t - t_p)² ≤ E(θ_p) - E(θ_split + ψ)` for ALL `|ψ| ≤ 1/2` with `0 ≤ s_y * sin ψ`!
      have hpos_side : ∀ ψ : T.carrier, |ψ| ≤ (1 / 2 : T.carrier) → 0 ≤ s_y * sinU T ψ →
          (ofReal T δ₀ / 32) * (s_y * sinU T ψ - t_p) ^ 2 ≤ E.supportTheta θ_p - E.supportTheta (θ_split + ψ) := by
        intro ψ hψ ht_nn
        have hkt := hkey_t ψ hψ
        dsimp only at hkt
        set t := s_y * sinU T ψ
        set St := sqrtU T (b ^ 2 + (a ^ 2 - b ^ 2) * t ^ 2)
        have hSt_sq : St ^ 2 = b ^ 2 + (a ^ 2 - b ^ 2) * t ^ 2 := sqrtU_sq T (by positivity)
        have hSt_pos : 0 < St := sqrtU_pos T (by positivity)
        by_cases hα_big : ofReal T δ₀ / 4 ≤ C_x - (a ^ 2 - b ^ 2) / S_p
        · have h1 := mul_le_mul_of_nonneg_right (show ofReal T δ₀ / 32 ≤ (C_x - (a ^ 2 - b ^ 2) / S_p) / 2 by linarith only [hα_big, hδ₀T_pos]) (sq_nonneg (t - t_p))
          have h2 : 0 ≤ (St - S_p) ^ 2 / (2 * S_p) := div_nonneg (sq_nonneg _) (by linarith)
          linarith only [hkt, h1, h2]
        · push Not at hα_big
          have ha2b2_gt : 1 - (3 / 8 : T.carrier) * ofReal T δ₀ < (a ^ 2 - b ^ 2) / S_p := by linarith only [hCx_ge, hα_big]
          have ha2b2_ge_half : (1 / 2 : T.carrier) ≤ (a ^ 2 - b ^ 2) / S_p := by linarith only [ha2b2_gt, hδ₀_le_half]
          have hR_eq_Sp : E.curvRadius θ_p = (a ^ 2 / S_p) * (b / S_p) ^ 2 := by
            have h1 : E.curvRadius θ_p = E'.curvRadius φp := by
              rw [curvRadius_rotate, show φp - α = θ_p by dsimp only [φp]; ring]
            rw [h1, hE'_R φp, ← hSp_eq_w]; field_simp [hSp_pos.ne']
          have hb_Sp_sq : (b / S_p) ^ 2 ≤ 1 - ofReal T δ₀ := by
            have ha_gt : 1 - (3 / 8 : T.carrier) * ofReal T δ₀ < a ^ 2 / S_p := by
              have : (a ^ 2 - b ^ 2) / S_p ≤ a ^ 2 / S_p := div_le_div_of_nonneg_right (by linarith [sq_nonneg b]) hSp_pos.le
              linarith
            have hR_le : (a ^ 2 / S_p) * (b / S_p) ^ 2 ≤ 1 - 2 * ofReal T δ₀ := by
              rw [← hR_eq_Sp]; rw [map_mul, map_ofNat] at hR_lt; exact hR_lt
            have hprod : (1 - (3 / 8 : T.carrier) * ofReal T δ₀) * (b / S_p) ^ 2 ≤ 1 - 2 * ofReal T δ₀ :=
              le_trans (mul_le_mul_of_nonneg_right ha_gt.le (sq_nonneg _)) hR_le
            nlinarith only [hprod, hδ₀T_pos, hδ₀_le_half, sq_nonneg (b / S_p)]
          -- Thus `(a² - b²) t_p² = S_p² - b² ≥ δ₀ S_p²`!
          have htp_lb : ofReal T δ₀ * S_p ^ 2 ≤ (a ^ 2 - b ^ 2) * t_p ^ 2 := by
            have h1 : b ^ 2 ≤ (1 - ofReal T δ₀) * S_p ^ 2 := by
              rw [div_pow, div_le_iff₀ (pow_pos hSp_pos 2)] at hb_Sp_sq; exact hb_Sp_sq
            linarith only [hSp_sq, h1]
          have htp_pos : 0 < t_p := by
            by_contra h0; have : t_p = 0 := le_antisymm (le_of_not_gt h0) htp_nn
            rw [this, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at htp_lb
            have : 0 < ofReal T δ₀ * S_p ^ 2 := by positivity
            linarith
          -- Lower bound `(S(t) - S_p)² / (2 S_p) ≥ (δ₀ / 16) * (t - t_p)²`!
          -- Note `S(t) + S_p ≤ (2 / √δ₀) * √(a² - b²) * (t + t_p)`, i.e., `δ₀ * (S(t) + S_p)² ≤ 4 * (a² - b²) * (t + t_p)²`!
          have hSsum_sq : ofReal T δ₀ * (St + S_p) ^ 2 ≤ 4 * (a ^ 2 - b ^ 2) * (t + t_p) ^ 2 := by
            -- Since `St² = b² + (a²-b²) t² ≤ S_p² + (a²-b²) t²`, and `δ₀ S_p² ≤ (a²-b²) t_p²`,
            -- `δ₀ St² ≤ (a²-b²) t_p² + δ₀ (a²-b²) t² ≤ (a²-b²) (t_p² + t²) ≤ (a²-b²) (t + t_p)²`!
            -- And `δ₀ S_p² ≤ (a²-b²) t_p² ≤ (a²-b²) (t + t_p)²`!
            -- Since `(St + S_p)² ≤ 2 (St² + S_p²)`, we get `δ₀ (St + S_p)² ≤ 2 (δ₀ St² + δ₀ S_p²) ≤ 4 (a² - b²) (t + t_p)²`!!
            -- OH!! NOT A SINGLE SQUARE ROOT NEEDED!!
            have hSt2 : ofReal T δ₀ * St ^ 2 ≤ (a ^ 2 - b ^ 2) * (t + t_p) ^ 2 := by
              have hb_le_Sp : b ^ 2 ≤ S_p ^ 2 := by
                have hnn : 0 ≤ (a ^ 2 - b ^ 2) * t_p ^ 2 := by positivity
                linarith only [hSp_sq, hnn]
              have h1 : ofReal T δ₀ * St ^ 2 ≤ ofReal T δ₀ * S_p ^ 2 + ofReal T δ₀ * ((a ^ 2 - b ^ 2) * t ^ 2) := by
                have := mul_le_mul_of_nonneg_left (show St ^ 2 ≤ S_p ^ 2 + (a ^ 2 - b ^ 2) * t ^ 2 by linarith only [hSt_sq, hb_le_Sp]) hδ₀T_pos.le
                linarith only [this, show ofReal T δ₀ * (S_p ^ 2 + (a ^ 2 - b ^ 2) * t ^ 2) = ofReal T δ₀ * S_p ^ 2 + ofReal T δ₀ * ((a ^ 2 - b ^ 2) * t ^ 2) by ring]
              have h2 : ofReal T δ₀ * ((a ^ 2 - b ^ 2) * t ^ 2) ≤ (a ^ 2 - b ^ 2) * t ^ 2 := by
                have hnn : 0 ≤ (a ^ 2 - b ^ 2) * t ^ 2 := by positivity
                nlinarith only [hnn, hδ₀_le_half]
              have h3 : 0 ≤ 2 * (a ^ 2 - b ^ 2) * t * t_p := by positivity
              linarith only [h1, h2, htp_lb, h3, show (a ^ 2 - b ^ 2) * (t + t_p) ^ 2 = (a ^ 2 - b ^ 2) * t ^ 2 + (a ^ 2 - b ^ 2) * t_p ^ 2 + 2 * (a ^ 2 - b ^ 2) * t * t_p by ring]
            have hSp2 : ofReal T δ₀ * S_p ^ 2 ≤ (a ^ 2 - b ^ 2) * (t + t_p) ^ 2 := by
              have : t_p ^ 2 ≤ (t + t_p) ^ 2 := by nlinarith only [ht_nn, htp_nn]
              exact le_trans htp_lb (mul_le_mul_of_nonneg_left this ha2b2_nn)
            have hsq2 : (St + S_p) ^ 2 ≤ 2 * (St ^ 2 + S_p ^ 2) := by nlinarith [sq_nonneg (St - S_p)]
            have hm := mul_le_mul_of_nonneg_left hsq2 hδ₀T_pos.le
            linarith only [hm, hSt2, hSp2]
          have hS_term : (ofReal T δ₀ / 16) * (t - t_p) ^ 2 ≤ (St - S_p) ^ 2 / (2 * S_p) := by
            rw [le_div_iff₀ (by linarith : (0 : T.carrier) < 2 * S_p)]
            have hSt_diff : (St - S_p) * (St + S_p) = (a ^ 2 - b ^ 2) * (t - t_p) * (t + t_p) := by
              linear_combination hSt_sq - hSp_sq
            have hsq_eq : (St - S_p) ^ 2 * (St + S_p) ^ 2 = (a ^ 2 - b ^ 2) ^ 2 * (t - t_p) ^ 2 * (t + t_p) ^ 2 := by
              have := congrArg (· ^ 2) hSt_diff; linear_combination this
            have hsum_pos : 0 < (St + S_p) ^ 2 := pow_pos (by linarith) 2
            rw [← mul_le_mul_iff_left₀ hsum_pos, hsq_eq]
            have h1 : (ofReal T δ₀ / 16) * (t - t_p) ^ 2 * (2 * S_p) * (St + S_p) ^ 2 =
                (1 / 8 : T.carrier) * S_p * (t - t_p) ^ 2 * (ofReal T δ₀ * (St + S_p) ^ 2) := by ring
            rw [h1]
            have h2 := mul_le_mul_of_nonneg_left hSsum_sq (show 0 ≤ (1 / 8 : T.carrier) * S_p * (t - t_p) ^ 2 by positivity)
            have h3 : (1 / 2 : T.carrier) * S_p ≤ a ^ 2 - b ^ 2 := (le_div_iff₀ hSp_pos).mp ha2b2_ge_half
            have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (a ^ 2 - b ^ 2) * (t - t_p) ^ 2 * (t + t_p) ^ 2 by positivity)
            linarith only [h2, h4,
              show (1 / 8 : T.carrier) * S_p * (t - t_p) ^ 2 * (4 * (a ^ 2 - b ^ 2) * (t + t_p) ^ 2) =
                (1 / 2 : T.carrier) * S_p * ((a ^ 2 - b ^ 2) * (t - t_p) ^ 2 * (t + t_p) ^ 2) by ring,
              show (a ^ 2 - b ^ 2) * ((a ^ 2 - b ^ 2) * (t - t_p) ^ 2 * (t + t_p) ^ 2) =
                (a ^ 2 - b ^ 2) ^ 2 * (t - t_p) ^ 2 * (t + t_p) ^ 2 by ring]
          have hα_lb : -(ofReal T δ₀ / 32) ≤ (C_x - (a ^ 2 - b ^ 2) / S_p) / 2 := by
            have hcos_pos : 0 < cosU T Δ_s := by rw [hΔ_props.2.1]; linarith
            have h1 := congrArg (· * s_y) hstat_loc
            simp only [zero_mul] at h1
            have h2 : (C_x - (a ^ 2 - b ^ 2) * cosU T Δ_s / S_p) * t_p = (s_y * C_y) * cosU T Δ_s := by
              have ht : sinU T Δ_s * s_y = t_p := by dsimp only [t_p]; ring
              linear_combination -h1 - C_x * (sinU T Δ_s * s_y - t_p) + (a ^ 2 - b ^ 2) * cosU T Δ_s / S_p * (sinU T Δ_s * s_y - t_p)
            have hCx_ge_cos : (a ^ 2 - b ^ 2) * cosU T Δ_s / S_p ≤ C_x := by
              have hnn : 0 ≤ (C_x - (a ^ 2 - b ^ 2) * cosU T Δ_s / S_p) * t_p := by rw [h2]; exact mul_nonneg hCy_sy_nn hcos_pos.le
              have := nonneg_of_mul_nonneg_left hnn htp_pos; linarith
            have ha2S_le2 : (a ^ 2 - b ^ 2) / S_p ≤ 2 := by
              have : (a ^ 2 - b ^ 2) / S_p * cosU T Δ_s ≤ 1 := by linarith only [hCx_ge_cos, hCx_le1, show (a ^ 2 - b ^ 2) * cosU T Δ_s / S_p = (a ^ 2 - b ^ 2) / S_p * cosU T Δ_s by ring]
              have hcg : (7 / 8 : T.carrier) ≤ cosU T Δ_s := by rw [hΔ_props.2.1]; exact hcos_abs_ge
              nlinarith only [this, hcg, ha2b2_ge_half]
            have h1mc : 1 - cosU T Δ_s ≤ t_p ^ 2 := by
              have hcs : cosU T Δ_s ^ 2 + t_p ^ 2 = 1 := by dsimp only [t_p]; rw [mul_pow, hsy_sq, one_mul]; exact cosU_sq_add_sinU_sq T Δ_s
              have hcg : (7 / 8 : T.carrier) ≤ cosU T Δ_s := by rw [hΔ_props.2.1]; exact hcos_abs_ge
              nlinarith only [hcs, hcg]
            have htp2 : t_p ^ 2 ≤ ofReal T δ₀ / 64 := by
              have := pow_le_pow_left₀ htp_nn htp_lt.le 2
              nlinarith only [this, hδ₀T_pos, hδ₀_le_half]
            have hcos_le1 : cosU T Δ_s ≤ 1 := by nlinarith only [cosU_sq_add_sinU_sq T Δ_s, sq_nonneg (sinU T Δ_s)]
            have h1mc_nn : 0 ≤ 1 - cosU T Δ_s := by linarith only [hcos_le1]
            have hprod : ((a ^ 2 - b ^ 2) / S_p) * (1 - cosU T Δ_s) ≤ ofReal T δ₀ / 32 := by
              have h1' := mul_le_mul ha2S_le2 (le_trans h1mc htp2) h1mc_nn (by norm_num)
              linarith only [h1']
            linarith only [hCx_ge_cos, hprod, hδ₀T_pos, show (a ^ 2 - b ^ 2) * cosU T Δ_s / S_p = (a ^ 2 - b ^ 2) / S_p - (a ^ 2 - b ^ 2) / S_p * (1 - cosU T Δ_s) by ring]
          have h1 := mul_le_mul_of_nonneg_right hα_lb (sq_nonneg (t - t_p))
          linarith only [hkt, hS_term, h1]
      -- Finish Subcase 2b! Take `φ₁ := 1 / 4`, `c_m := δ₀ / 128`, `θ_split := θ_p - Δ_s`,
      -- `θ_L := θ_split - |Δ_s|`, `θ_R := θ_split + |Δ_s|`!
      refine ⟨1 / 4, δ₀ / 128, θ_split, θ_split - |Δ_s|, θ_split + |Δ_s|, by norm_num, by positivity, fun θ hθ => ?_⟩
      set ψ := θ - θ_split
      have hψ_le : |ψ| ≤ (1 / 2 : T.carrier) := by
        have h1 : |θ - θ_p| ≤ (1 / 4 : T.carrier) := by rwa [map_div₀, map_one, map_ofNat] at hθ
        have heq : ψ = (θ - θ_p) + Δ_s := by dsimp only [ψ, θ_split]; ring
        rw [heq]; linarith [abs_add_le (θ - θ_p) Δ_s, h1, hΔ_props.2.2]
      have hθ_eq : θ = θ_split + ψ := by dsimp only [ψ]; ring
      -- Convert `|s_y * sin ψ| - t_p` to `|ψ| - |Δ_s|` (since `|sin a - sin b| ≥ (1/2) |a - b|` for `|a|, |b| ≤ 1/2`!)
      have hsin_lip : ∀ u v : T.carrier, |u| ≤ (1 / 2 : T.carrier) → |v| ≤ (1 / 2 : T.carrier) →
          (1 / 2 : T.carrier) * |u - v| ≤ |sinU T u - sinU T v| := fun u v hu hv => by
        have hid : sinU T u - sinU T v = 2 * cosU T ((u + v) / 2) * sinU T ((u - v) / 2) := by
          have h1 := sinU_add T ((u + v) / 2) ((u - v) / 2)
          have h2 := sinU_sub T ((u + v) / 2) ((u - v) / 2)
          rw [show (u + v) / 2 + (u - v) / 2 = u by ring] at h1
          rw [show (u + v) / 2 - (u - v) / 2 = v by ring] at h2
          linarith
        have h2pos : (0 : T.carrier) < 2 := by norm_num
        have huv_le : |(u + v) / 2| ≤ (1 / 2 : T.carrier) := by
          rw [abs_div, abs_of_pos h2pos]; linarith [abs_add_le u v]
        have hdm_le : |(u - v) / 2| ≤ (1 / 2 : T.carrier) := by
          rw [abs_div, abs_of_pos h2pos]; linarith [abs_sub u v]
        have hcos_ge : (3 / 4 : T.carrier) ≤ cosU T ((u + v) / 2) := by
          have h2 : 1 - cosU T ((u + v) / 2) = 2 * sinU T ((u + v) / 4) ^ 2 := by
            have := cosU_add T ((u + v) / 4) ((u + v) / 4); rw [show (u + v) / 4 + (u + v) / 4 = (u + v) / 2 by ring] at this
            linarith [cosU_sq_add_sinU_sq T ((u + v) / 4)]
          have hs2 : sinU T ((u + v) / 4) ^ 2 ≤ ((u + v) / 4) ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) (abs_sinU_le T ((u + v) / 4)) 2; rwa [sq_abs, sq_abs] at this
          have hq : ((u + v) / 4) ^ 2 ≤ 1 / 16 := by
            have h1 : |(u + v) / 4| ≤ 1 / 4 := by
              rw [show (u + v) / 4 = ((u + v) / 2) / 2 by ring, abs_div, abs_of_pos h2pos]; linarith
            have := pow_le_pow_left₀ (abs_nonneg _) h1 2; rw [sq_abs] at this; linarith
          linarith
        have hsin_ge : (3 / 4 : T.carrier) * |(u - v) / 2| ≤ |sinU T ((u - v) / 2)| := by
          have h1 := abs_sub_sinU_le T ((u - v) / 2)
          have htri := abs_sub_abs_le_abs_sub ((u - v) / 2) (sinU T ((u - v) / 2))
          have h3 : |(u - v) / 2| ^ 3 ≤ (1 / 4 : T.carrier) * |(u - v) / 2| := by
            have hsq : |(u - v) / 2| ^ 2 ≤ 1 / 4 := by
              have hpow := pow_le_pow_left₀ (abs_nonneg _) hdm_le 2
              linarith only [hpow, show (1 / 2 : T.carrier) ^ 2 = 1 / 4 by norm_num]
            have := mul_le_mul_of_nonneg_right hsq (abs_nonneg ((u - v) / 2))
            linarith only [this, show |(u - v) / 2| ^ 2 * |(u - v) / 2| = |(u - v) / 2| ^ 3 by ring]
          linarith only [h1, htri, h3]
        rw [hid, abs_mul, abs_mul, abs_of_pos h2pos, abs_of_pos (by linarith only [hcos_ge] : (0 : T.carrier) < cosU T ((u + v) / 2))]
        have hmul := mul_le_mul hcos_ge hsin_ge (by positivity) (by linarith only [hcos_ge])
        rw [abs_div, abs_of_pos h2pos] at hmul
        linarith only [hmul, abs_nonneg (u - v)]
      -- Even-symmetry helper: for ANY `|ψ| ≤ 1/2`, let `ψ_pos := if 0 ≤ s_y * sin ψ then ψ else -ψ`:
      -- `E(θ_split + ψ) ≤ E(θ_split + ψ_pos)` AND `0 ≤ s_y * sin ψ_pos` AND `|s_y * sin ψ_pos - t_p| = |sin |ψ| - sin |Δ_s||`!
      have hsym_bound : (ofReal T δ₀ / 128) * (|ψ| - |Δ_s|) ^ 2 ≤ 1 - E.supportTheta θ := by
        have hgap_nn : 0 ≤ 1 - E.supportTheta θ_p := by
          have hsup1 : E.supportTheta θ_p ≤ 1 := (aMax_le_one_of_subset_unitDisk hEB).2 (cosU T θ_p, sinU T θ_p) (cosU_sq_add_sinU_sq T θ_p)
          linarith
        have hsin_abs_eq : ∀ u : T.carrier, |u| ≤ (1 / 2 : T.carrier) → |sinU T u| = sinU T |u| := fun u hu => by
          have hpos_sin : ∀ x : T.carrier, 0 ≤ x → x ≤ (1 / 2 : T.carrier) → 0 ≤ sinU T x := fun x hx0 hx1 => by
            have h1 := abs_sub_sinU_le T x
            have hx3 : x ^ 3 ≤ x := by nlinarith only [hx0, hx1, sq_nonneg x]
            rw [abs_of_nonneg hx0] at h1
            linarith [(abs_le.mp h1).2, hx3]
          by_cases hu0 : 0 ≤ u
          · rw [abs_of_nonneg hu0, abs_of_nonneg (hpos_sin u hu0 (by rwa [abs_of_nonneg hu0] at hu))]
          · push Not at hu0
            rw [abs_of_neg hu0, ← abs_neg (sinU T u), ← sinU_neg, abs_of_nonneg (hpos_sin (-u) (by linarith) (by rw [abs_of_neg hu0] at hu; exact hu))]
        have htp_eq : t_p = sinU T |Δ_s| := by
          have h1 : |t_p| = |sinU T Δ_s| := by dsimp only [t_p]; rw [abs_mul, show |s_y| = 1 by dsimp only [s_y]; split_ifs <;> norm_num, one_mul]
          rw [abs_of_nonneg htp_nn, hsin_abs_eq Δ_s (by linarith only [hΔ_props.2.2])] at h1; exact h1
        -- Pick `ψ' := if 0 ≤ s_y * sin ψ then ψ else -ψ`
        set ψ' : T.carrier := if 0 ≤ s_y * sinU T ψ then ψ else -ψ
        have hψ'_le : |ψ'| ≤ (1 / 2 : T.carrier) := by
          dsimp only [ψ']; split_ifs
          · exact hψ_le
          · rw [abs_neg]; exact hψ_le
        have hψ'_nn : 0 ≤ s_y * sinU T ψ' := by
          dsimp only [ψ']; split_ifs with h0
          · exact h0
          · rw [sinU_neg]; linarith
        have hE_le : E.supportTheta (θ_split + ψ) ≤ E.supportTheta (θ_split + ψ') := by
          dsimp only [ψ']; split_ifs with h0
          · exact le_rfl
          · rw [hsup_loc ψ, hsup_loc (-ψ), cosU_neg, sinU_neg, neg_sq]
            have hcy_s : C_y * sinU T ψ = (s_y * C_y) * (s_y * sinU T ψ) := by
              linear_combination -C_y * sinU T ψ * hsy_sq
            have hneg : C_y * sinU T ψ ≤ 0 := by rw [hcy_s]; exact mul_nonpos_of_nonneg_of_nonpos hCy_sy_nn (le_of_not_ge h0)
            linarith
        have hbd' := hpos_side ψ' hψ'_le hψ'_nn
        have ht'_eq : s_y * sinU T ψ' = sinU T |ψ| := by
          have h1 : |s_y * sinU T ψ'| = |sinU T ψ| := by
            dsimp only [ψ']; rw [abs_mul, show |s_y| = 1 by dsimp only [s_y]; split_ifs <;> norm_num, one_mul]
            split_ifs
            · rfl
            · rw [sinU_neg, abs_neg]
          rw [abs_of_nonneg hψ'_nn, hsin_abs_eq ψ hψ_le] at h1; exact h1
        have hlip := hsin_lip |ψ| |Δ_s| (by rwa [abs_abs]) (by rw [abs_abs]; linarith [hΔ_props.2.2])
        have hsq_lip : (1 / 4 : T.carrier) * (|ψ| - |Δ_s|) ^ 2 ≤ (s_y * sinU T ψ' - t_p) ^ 2 := by
          rw [ht'_eq, htp_eq]
          have := pow_le_pow_left₀ (by positivity) hlip 2
          rw [mul_pow, sq_abs, sq_abs] at this; linarith
        have hmul := mul_le_mul_of_nonneg_left hsq_lip (show 0 ≤ ofReal T δ₀ / 32 by positivity)
        rw [hθ_eq]; linarith only [hgap_nn, hE_le, hbd', hmul,
          show ofReal T δ₀ / 32 * ((1 / 4 : T.carrier) * (|ψ| - |Δ_s|) ^ 2) = ofReal T δ₀ / 128 * (|ψ| - |Δ_s|) ^ 2 by ring]
      have hc_eq : ofReal T (δ₀ / 128) = ofReal T δ₀ / 128 := by rw [map_div₀, map_ofNat]
      rw [hc_eq]
      constructor
      · intro hle
        have hψ_np : ψ ≤ 0 := by dsimp only [ψ]; linarith
        have hsq : (θ - (θ_split - |Δ_s|)) ^ 2 = (|ψ| - |Δ_s|) ^ 2 := by
          rw [abs_of_nonpos hψ_np]; dsimp only [ψ]; ring
        rw [hsq]; exact hsym_bound
      · intro hge
        have hψ_nn : 0 ≤ ψ := by dsimp only [ψ]; linarith
        have hsq : (θ - (θ_split + |Δ_s|)) ^ 2 = (|ψ| - |Δ_s|) ^ 2 := by
          rw [abs_of_nonneg hψ_nn]; dsimp only [ψ]; ring
        rw [hsq]; exact hsym_bound

/-- **Lemma 3.6 (`lem:chord_basin`):** Single-Basin Inner Quadratic Bound for General Chord Shadow.
Let `E ⊆ unitDisk2DU T` have `IsInfinitesimal E.area` (`b := E.aMin ∈ m_K`), `a := E.aMax ≥ ofReal T L₀`
(standard `L₀ > 0`), and a contact angle `θ_p` with `IsInfinitesimal (1 - E.supportTheta θ_p)`
where `|cosU T (θ_p - ψ)| ≥ ofReal T (L₀ / 2)` (with `ψ` a principal major-axis angle of `E`,
guaranteed whenever `E` has chord shadow `[p, q]` of length `2 L₀` meeting `∂B²` at `p = u(θ_p)`!).
Then on `I_p = [θ_p - φ₁, θ_p + φ₁]` (`φ₁ := min (1/4) (L₀ / 4)`), there exists `θ_* ∈ (θ_p - φ₁, θ_p + φ₁)`
such that `∀ θ, |θ - θ_p| ≤ ofReal T φ₁ → (1 / 4) * (θ - θ_*) ^ 2 ≤ 1 - E.supportTheta θ`! -/
theorem lem_3_6_chord_basin {T : UltraTree} (E : ShapeEllipseU T)
    (hEB : E.toSet ⊆ unitDisk2DU T) (hArea : IsInfinitesimal E.area)
    {L₀ : ℝ} (hL₀ : 0 < L₀) (hL₀_le : L₀ ≤ 1)
    (ha_ge : ofReal T L₀ ≤ E.aMax)
    (θ_p ψ : T.carrier)
    (hdec : ∀ α : T.carrier, E.quadForm (cosU T α, sinU T α) =
      E.aMax ^ 2 * cosU T (α - ψ) ^ 2 + E.aMin ^ 2 * sinU T (α - ψ) ^ 2)
    (hgap_inf : IsInfinitesimal (1 - E.supportTheta θ_p))
    (hcos_ge : ofReal T (L₀ / 2) ≤ |cosU T (θ_p - ψ)|) :
    let φ₁ : ℝ := min (1 / 4) (L₀ / 4)
    ∃ θ_star : T.carrier, |θ_star - θ_p| < ofReal T φ₁ ∧
      ∀ θ : T.carrier, |θ - θ_p| ≤ ofReal T φ₁ →
        (1 / 4 : T.carrier) * (θ - θ_star) ^ 2 ≤ 1 - E.supportTheta θ := by
  set φ₁ : ℝ := min (1 / 4) (L₀ / 4)
  have hφ₁_pos : 0 < φ₁ := lt_min (by norm_num) (by positivity)
  have hφ₁_T_pos : (0 : T.carrier) < ofReal T φ₁ := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hφ₁_pos
  have hL₀_T_pos : (0 : T.carrier) < ofReal T L₀ := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hL₀
  have hφ₁_le_L4 : ofReal T φ₁ ≤ ofReal T L₀ / 4 := by
    have := (ofReal_le_iff T).mpr (min_le_right (1 / 4) (L₀ / 4)); rwa [map_div₀, map_ofNat] at this
  -- Step 1: On `|θ - θ_p| ≤ φ₁`, `|cos(θ - ψ)| ≥ L₀ / 4`, hence `w_E(θ) ≥ L₀² / 4` and `R_E(θ) = a² b² / w³ ≤ 1 / 100`!
  have hR_tiny : ∀ θ : T.carrier, |θ - θ_p| ≤ ofReal T φ₁ → E.curvRadius θ ≤ (1 / 100 : T.carrier) := by
    intro θ hθ
    have hcos_θ : ofReal T L₀ / 4 ≤ |cosU T (θ - ψ)| := by
      have hcdiff : |cosU T (θ_p - ψ) - cosU T (θ - ψ)| ≤ |θ - θ_p| := by
        have h := abs_cosU_sub_le T (θ_p - ψ) (θ - ψ)
        rw [show (θ_p - ψ) - (θ - ψ) = θ_p - θ by ring, abs_sub_comm θ_p θ] at h; exact h
      have htri := abs_sub_abs_le_abs_sub (cosU T (θ_p - ψ)) (cosU T (θ - ψ))
      rw [map_div₀, map_ofNat] at hcos_ge
      linarith only [hcos_ge, htri, hcdiff, hθ, hφ₁_le_L4]
    have hw_ge : ofReal T L₀ ^ 2 / 4 ≤ E.halfWidth (cosU T θ, sinU T θ) := by
      have hq : (ofReal T L₀ ^ 2 / 4) ^ 2 ≤ E.quadForm (cosU T θ, sinU T θ) := by
        rw [hdec θ]
        have ha2 : ofReal T L₀ ^ 2 ≤ E.aMax ^ 2 := pow_le_pow_left₀ hL₀_T_pos.le ha_ge 2
        have hc2 : (ofReal T L₀ / 4) ^ 2 ≤ cosU T (θ - ψ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hcos_θ 2; rwa [sq_abs] at this
        have hm := mul_le_mul ha2 hc2 (by positivity) (pow_nonneg (aMax_pos T E).le 2)
        have hnn : 0 ≤ E.aMin ^ 2 * sinU T (θ - ψ) ^ 2 := by positivity
        linarith only [hm, hnn, show ofReal T L₀ ^ 2 * (ofReal T L₀ / 4) ^ 2 = (ofReal T L₀ ^ 2 / 4) ^ 2 by ring]
      have := sqrtU_le_sqrtU T hq; rwa [sqrtU_sq_eq_abs, abs_of_pos (by positivity)] at this
    have hdet_sm : E.det ≤ (1 / 100 : T.carrier) * (ofReal T L₀ ^ 2 / 4) ^ 3 := by
      have hpi : (3 : T.carrier) < piU T := by
        have : ofReal T 3 < ofReal T Real.pi := (ofReal_lt_iff T).2 Real.pi_gt_three
        simpa [piU, map_ofNat] using this
      set epsR : ℝ := (1 / 10) * (L₀ ^ 2 / 4) ^ 2
      have hA_sm := (isInfinitesimal_iff_lt.mp hArea) (3 * epsR) (by positivity)
      rw [abs_of_pos E.area_pos, map_mul, map_ofNat] at hA_sm
      have hsd_lt : sqrtU T E.det < ofReal T epsR := by
        have hAe : E.area = piU T * sqrtU T E.det := rfl
        have heps_pos : (0 : T.carrier) < ofReal T epsR := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
        nlinarith only [hA_sm, hpi, hAe, sqrtU_nonneg T E.det, heps_pos]
      have hsq := pow_le_pow_left₀ (sqrtU_nonneg T E.det) hsd_lt.le 2
      rw [sqrtU_sq T E.det_pos.le] at hsq
      have hR : epsR ^ 2 ≤ (1 / 100) * (L₀ ^ 2 / 4) ^ 3 := by
        dsimp only [epsR]
        have hL4 : L₀ ^ 2 / 4 ≤ 1 := by nlinarith
        have hnn : 0 ≤ (L₀ ^ 2 / 4) ^ 3 := by positivity
        nlinarith [show ((1 / 10 : ℝ) * (L₀ ^ 2 / 4) ^ 2) ^ 2 = (1 / 100) * (L₀ ^ 2 / 4) ^ 3 * (L₀ ^ 2 / 4) by ring]
      have hT := (ofReal_le_iff T).mpr hR
      simp only [map_mul, map_div₀, map_one, map_ofNat, map_pow] at hT
      linarith only [hsq, hT]
    dsimp only [curvRadius]
    rw [div_le_iff₀ (pow_pos (lt_of_lt_of_le (by positivity) hw_ge) 3)]
    have hw3 := pow_le_pow_left₀ (by positivity) hw_ge 3
    linarith only [hdet_sm, mul_le_mul_of_nonneg_left hw3 (by norm_num : (0 : T.carrier) ≤ 1 / 100)]
  -- Step 2: Show `E.supportTheta θ ≥ 6 / 10` on `|θ - θ_p| ≤ φ₁`, hence `Ψ_-''(θ) = E.supportTheta θ - R_E(θ) ≥ 1 / 2`!
  -- Wait: on `|θ - θ_p| ≤ φ₁ ≤ 1/4`, `E.supportTheta θ_p ≥ 1 - 1/100` AND `|E.supportTheta θ - E.supportTheta θ_p| ≤ 2 * (1/4) = 1/2`?
  -- Wait: `1 - 1/2 = 1/2`, let's be tighter! `E` contains a point `p = (p_x, p_y)` with `⟨p, u(θ_p)⟩ = E.supportTheta θ_p ≥ 1 - 1/100` and `‖p‖ ≤ 1`,
  -- so `E.supportTheta θ ≥ ⟨p, u(θ)⟩ = ⟨p, u(θ_p)⟩ cos(θ - θ_p) + ⟨p, u'(θ_p)⟩ sin(θ - θ_p)`!
  -- Since `|⟨p, u(θ_p)⟩| ≥ 1 - 1/100` and `‖p‖² ≤ 1`, `|⟨p, u'(θ_p)⟩| ≤ √(2/100) ≤ 1/5`, and `cos(θ - θ_p) ≥ 1 - (1/4)²/2 = 31/32`!
  -- Therefore `E.supportTheta θ ≥ (99/100) * (31/32) - (1/5) * (1/4) ≥ 9/10 > 6/10`!!
  -- WHOA!! THAT 5-LINE SUPPORT-POINT PROOF GIVES `E.supportTheta θ ≥ 8 / 10` ON ALL `|θ - θ_p| ≤ 1/4`!
  have hsup_ge : ∀ θ : T.carrier, |θ - θ_p| ≤ ofReal T φ₁ → (3 / 4 : T.carrier) ≤ E.supportTheta θ := by
    intro θ hθ
    obtain ⟨p, hp_mem, hp_dot⟩ := exists_support_point T E (u := (cosU T θ_p, sinU T θ_p))
      (by rw [cosU_sq_add_sinU_sq]; exact one_ne_zero)
    have hp_disk : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hEB hp_mem
    have hgap_nn : 0 ≤ 1 - E.supportTheta θ_p := by
      have hsup1 : E.supportTheta θ_p ≤ 1 := (aMax_le_one_of_subset_unitDisk hEB).2 (cosU T θ_p, sinU T θ_p) (cosU_sq_add_sinU_sq T θ_p)
      linarith
    have hgap_sm : 1 - E.supportTheta θ_p ≤ (1 / 1000 : T.carrier) := by
      have h := (isInfinitesimal_iff_lt.mp hgap_inf) (1 / 1000) (by norm_num)
      rw [abs_of_nonneg hgap_nn, map_div₀, map_one, map_ofNat] at h; exact h.le
    set d1 := p.1 * cosU T θ_p + p.2 * sinU T θ_p
    set d2 := -p.1 * sinU T θ_p + p.2 * cosU T θ_p
    have hd1_ge : (999 / 1000 : T.carrier) ≤ d1 := by
      have : d1 = E.supportTheta θ_p := hp_dot
      linarith only [this, hgap_sm]
    have hd_sq : d1 ^ 2 + d2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      dsimp only [d1, d2]; linear_combination (p.1 ^ 2 + p.2 ^ 2) * cosU_sq_add_sinU_sq T θ_p
    have hd2_abs : |d2| ≤ (1 / 10 : T.carrier) := by
      have hsq : d2 ^ 2 ≤ (1 / 10 : T.carrier) ^ 2 := by nlinarith only [hd_sq, hp_disk, hd1_ge]
      nlinarith only [hsq, sq_abs d2, abs_nonneg d2]
    have hφ_q : |θ - θ_p| ≤ (1 / 4 : T.carrier) := by
      have := (ofReal_le_iff T).mpr (min_le_left (1 / 4) (L₀ / 4))
      rw [map_div₀, map_one, map_ofNat] at this; linarith
    have hdot_le : p.1 * cosU T θ + p.2 * sinU T θ ≤ E.supportTheta θ :=
      dot_le_supportFn T E hp_mem (cosU T θ, sinU T θ)
    have hdot_eq : p.1 * cosU T θ + p.2 * sinU T θ = d1 * cosU T (θ - θ_p) + d2 * sinU T (θ - θ_p) := by
      have hc : cosU T θ = cosU T θ_p * cosU T (θ - θ_p) - sinU T θ_p * sinU T (θ - θ_p) := by
        have := cosU_add T θ_p (θ - θ_p); rw [show θ_p + (θ - θ_p) = θ by ring] at this; exact this
      have hs : sinU T θ = sinU T θ_p * cosU T (θ - θ_p) + cosU T θ_p * sinU T (θ - θ_p) := by
        have := sinU_add T θ_p (θ - θ_p); rw [show θ_p + (θ - θ_p) = θ by ring] at this; exact this
      rw [hc, hs]; dsimp only [d1, d2]; ring
    have hcos_ge' : (9 / 10 : T.carrier) ≤ cosU T (θ - θ_p) := by
      have h2 : 1 - cosU T (θ - θ_p) = 2 * sinU T ((θ - θ_p) / 2) ^ 2 := by
        have := cosU_add T ((θ - θ_p) / 2) ((θ - θ_p) / 2); rw [show (θ - θ_p) / 2 + (θ - θ_p) / 2 = θ - θ_p by ring] at this
        linarith [cosU_sq_add_sinU_sq T ((θ - θ_p) / 2)]
      have hs2 : sinU T ((θ - θ_p) / 2) ^ 2 ≤ ((θ - θ_p) / 2) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (abs_sinU_le T ((θ - θ_p) / 2)) 2; rwa [sq_abs, sq_abs] at this
      have hq : (θ - θ_p) ^ 2 ≤ 1 / 16 := by have := pow_le_pow_left₀ (abs_nonneg _) hφ_q 2; rw [sq_abs] at this; linarith
      linarith
    have hsin_le' : |sinU T (θ - θ_p)| ≤ 1 / 4 := le_trans (abs_sinU_le T (θ - θ_p)) hφ_q
    have hd2s : |d2 * sinU T (θ - θ_p)| ≤ (1 / 40 : T.carrier) := by
      rw [abs_mul]; exact le_trans (mul_le_mul hd2_abs hsin_le' (abs_nonneg _) (by norm_num)) (by norm_num)
    rw [hdot_eq] at hdot_le
    nlinarith only [hdot_le, hd1_ge, hcos_ge', (abs_le.mp hd2s).1]
  -- Step 3: Global minimizer `θ_star` of `1 - E.supportTheta θ` on `[θ_p - φ₁, θ_p + φ₁]`!
  -- Show `θ_star` is strictly interior (since `1 - E(θ_p) ∈ m_K`, while `1 - E(θ_p ± φ₁) > 0` standard real?
  -- WAIT A SECOND!! We don't even NEED `θ_star` to be strictly interior if we check endpoints via `taylor2_boundsU` —
  -- actually we DO need `|θ_star - θ_p| < φ₁` so `E'(θ_star) = 0`!
  -- Why is `1 - E(θ_p ± φ₁) > c > 0` (standard positive)?
  -- Because `E.supportTheta (θ_p ± φ₁) ≤ 1 - c`? WAIT: `1 - E.supportTheta θ` has second derivative `≥ 1/2` on `[θ_p - φ₁, θ_p + φ₁]`!
  -- If `θ_star = θ_p + φ₁` were the minimizer, then `f(θ) ≥ f(θ_star)` AND `f'' ≥ 1/2` on `[θ_p - φ₁, θ_p + φ₁]` STILL gives:
  -- at the midpoint `θ_p`, `f(θ_p) = f(θ_star) + f'(θ_star)(-φ₁) + (f''/2) φ₁²`:
  -- Wait: if `θ_star` is at the right endpoint, `f'(θ_star) ≤ 0`, so `f'(θ_star)(-φ₁) ≥ 0`, hence
  -- **`f(θ_p) ≥ f(θ_star) + (1/4) φ₁² ≥ (1/4) φ₁²`**, CONTRADICTING `IsInfinitesimal (f θ_p)`!!
  -- OH!! MY!! GOD!! THAT'S A 5-LINE PROOF THAT `θ_star` IS STRICTLY INTERIOR WITHOUT EVER COMPUTING `E(θ_p ± φ₁)`!!
  obtain ⟨θ_star, hlo, hhi, hmin, hstat⟩ := exists_min_supportDiffU T E (unitDisk T)
    (a := θ_p - ofReal T φ₁) (b := θ_p + ofReal T φ₁) (by linarith)
  have hd2_ge : ∀ φ : T.carrier, θ_p - ofReal T φ₁ ≤ φ → φ ≤ θ_p + ofReal T φ₁ →
      (1 / 2 : T.carrier) ≤ (unitDisk T).supportDeriv2 φ - E.supportDeriv2 φ ∧
      (unitDisk T).supportDeriv2 φ - E.supportDeriv2 φ ≤ 2 := fun φ h1 h2 => by
    rw [unitDisk_supportDeriv2, zero_sub]; unfold supportDeriv2
    have hφ : |φ - θ_p| ≤ ofReal T φ₁ := abs_le.mpr ⟨by linarith, by linarith⟩
    have hR := hR_tiny φ hφ
    have hS := hsup_ge φ hφ
    have hRnn : 0 ≤ E.curvRadius φ := div_nonneg E.det_pos.le (pow_nonneg (sqrtU_nonneg T _) 3)
    have hS1 : E.supportTheta φ ≤ 1 := (aMax_le_one_of_subset_unitDisk hEB).2 (cosU T φ, sinU T φ) (cosU_sq_add_sinU_sq T φ)
    exact ⟨by linarith, by linarith⟩
  -- Prove `θ_p - φ₁ < θ_star` and `θ_star < θ_p + φ₁` using `taylor2_boundsU` + `hgap_inf`!
  have hmid_val : (unitDisk T).supportTheta θ_p - E.supportTheta θ_p < (1 / 4 : T.carrier) * (ofReal T φ₁) ^ 2 := by
    rw [unitDisk_supportTheta]
    have hgap_nn : 0 ≤ 1 - E.supportTheta θ_p := by
      have hsup1 : E.supportTheta θ_p ≤ 1 := (aMax_le_one_of_subset_unitDisk hEB).2 (cosU T θ_p, sinU T θ_p) (cosU_sq_add_sinU_sq T θ_p)
      linarith
    have h := (isInfinitesimal_iff_lt.mp hgap_inf) ((1 / 4) * φ₁ ^ 2) (by positivity)
    rwa [abs_of_nonneg hgap_nn, map_mul, map_div₀, map_one, map_ofNat, map_pow] at h
  have hmin_nn : 0 ≤ (unitDisk T).supportTheta θ_star - E.supportTheta θ_star := by
    rw [unitDisk_supportTheta]
    have hsup1 : E.supportTheta θ_star ≤ 1 := (aMax_le_one_of_subset_unitDisk hEB).2 (cosU T θ_star, sinU T θ_star) (cosU_sq_add_sinU_sq T θ_star)
    linarith
  -- Note: at any minimizer `θ_star` on `[a, b]`:
  -- if `θ_star = a`, then `f'(a) ≥ 0` (else `f(a + δ) < f(a)` by `taylor2_boundsU`!), so `f(θ_p) ≥ f(a) + (1/4) φ₁²`, contradiction!
  -- if `θ_star = b`, then `f'(b) ≤ 0` (else `f(b - δ) < f(b)` by `taylor2_boundsU`!), so `f(θ_p) ≥ f(b) + (1/4) φ₁²`, contradiction!
  have hlo_lt : θ_p - ofReal T φ₁ < θ_star := by
    apply lt_of_le_of_ne hlo; intro heq
    set d1 := (unitDisk T).supportDeriv1 θ_star - E.supportDeriv1 θ_star
    have hd1_nn : 0 ≤ d1 := by
      by_contra hneg; push Not at hneg
      set δ := min (ofReal T φ₁) (-d1 / 4)
      have hδ_pos : 0 < δ := lt_min hφ₁_T_pos (by linarith)
      have ht := (taylor2_boundsU T E (unitDisk T) hd2_ge (θ₁ := θ_star) (θ₂ := θ_star + δ)
        hlo hhi (by linarith) (by linarith [min_le_left (ofReal T φ₁) (-d1 / 4)])).2
      dsimp only at ht
      have hlt : (unitDisk T).supportTheta (θ_star + δ) - E.supportTheta (θ_star + δ) <
          (unitDisk T).supportTheta θ_star - E.supportTheta θ_star := by
        have hδ_le : δ ≤ -d1 / 4 := min_le_right _ _
        have : d1 * δ + δ ^ 2 < 0 := by nlinarith only [hδ_pos, hδ_le]
        linarith only [ht, this, show θ_star + δ - θ_star = δ by ring]
      have hm := hmin (θ_star + δ) (by linarith) (by linarith [min_le_left (ofReal T φ₁) (-d1 / 4)])
      linarith
    have ht := (taylor2_boundsU T E (unitDisk T) hd2_ge (θ₁ := θ_star) (θ₂ := θ_p)
      hlo hhi (by linarith) (by linarith)).1
    dsimp only at ht
    have hsub : θ_p - θ_star = ofReal T φ₁ := by linarith
    rw [hsub] at ht
    have : 0 ≤ d1 * ofReal T φ₁ := mul_nonneg hd1_nn hφ₁_T_pos.le
    linarith only [ht, hmid_val, hmin_nn, this]
  have hhi_lt : θ_star < θ_p + ofReal T φ₁ := by
    apply lt_of_le_of_ne hhi; intro heq
    set d1 := (unitDisk T).supportDeriv1 θ_star - E.supportDeriv1 θ_star
    have hd1_np : d1 ≤ 0 := by
      by_contra hpos; push Not at hpos
      set δ := min (ofReal T φ₁) (d1 / 4)
      have hδ_pos : 0 < δ := lt_min hφ₁_T_pos (by linarith)
      have ht := (taylor2_boundsU T E (unitDisk T) hd2_ge (θ₁ := θ_star) (θ₂ := θ_star - δ)
        hlo hhi (by linarith [min_le_left (ofReal T φ₁) (d1 / 4)]) (by linarith)).2
      dsimp only at ht
      have hlt : (unitDisk T).supportTheta (θ_star - δ) - E.supportTheta (θ_star - δ) <
          (unitDisk T).supportTheta θ_star - E.supportTheta θ_star := by
        have hδ_le : δ ≤ d1 / 4 := min_le_right _ _
        have : d1 * (-δ) + (-δ) ^ 2 < 0 := by nlinarith only [hδ_pos, hδ_le]
        linarith only [ht, this, show θ_star - δ - θ_star = -δ by ring]
      have hm := hmin (θ_star - δ) (by linarith [min_le_left (ofReal T φ₁) (d1 / 4)]) (by linarith)
      linarith
    have ht := (taylor2_boundsU T E (unitDisk T) hd2_ge (θ₁ := θ_star) (θ₂ := θ_p)
      hlo hhi (by linarith) (by linarith)).1
    dsimp only at ht
    have hsub : θ_p - θ_star = -ofReal T φ₁ := by linarith
    rw [hsub, neg_sq] at ht
    have : 0 ≤ d1 * (-ofReal T φ₁) := mul_nonneg_of_nonpos_of_nonpos hd1_np (by linarith)
    linarith only [ht, hmid_val, hmin_nn, this]
  have hderiv0 : (unitDisk T).supportDeriv1 θ_star - E.supportDeriv1 θ_star = 0 := hstat hlo_lt hhi_lt
  refine ⟨θ_star, abs_lt.mpr ⟨by linarith, by linarith⟩, fun θ hθ => ?_⟩
  have ht := (taylor2_boundsU T E (unitDisk T) hd2_ge (θ₁ := θ_star) (θ₂ := θ) hlo hhi
    (by linarith [(abs_le.mp hθ).1]) (by linarith [(abs_le.mp hθ).2])).1
  dsimp only at ht
  rw [hderiv0, zero_mul, add_zero, unitDisk_supportTheta, unitDisk_supportTheta] at ht
  rw [unitDisk_supportTheta] at hmin_nn
  linarith only [ht, hmin_nn]

end EllipseOrders
