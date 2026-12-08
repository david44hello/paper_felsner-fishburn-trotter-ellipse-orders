module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.MultiAxisPrelim
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section

/-!
# Section 5.2: Closure of the Full-Diameter Regime (`thm:w2a` & `thm:branchM1`)

Proves the complete Section 5.2 closure over arbitrary `T : UltraTree`:
- **Part 1 (Algebraic Support-Quadratic Toolkit)**: Exact zero-calculus Taylor identity for
  `g_e(s) = h_e(1, -s)`, convexity, asymptotic quadratic expansion `g_e(s₂) - g_e(s₁) - g'_e(s₁)(s₂ - s₁)
  = (s₂ - s₁)² / (4 κ(e)) * (1 + O(m_T))`, `UltraTree`-induction IVT for `g'_{e₂} - g'_{e₁}`,
  exact exit-slice `exitL`/`exitU`/`exitSlope`, vertical reflection `reflectY`, and unit-Jacobian
  shear `shearX`.
- **Part 2 (`thm_5_4_w2a`)**: Complete closure of the 3D full-diameter regime via Step 1
  (4-point nuclear kill of constant, comparable, and factor-10 shrinking `V`), Step 2
  (quantitative slope-lock, elimination of `j_V ∈ {0, 1}`, and two-pass self-bootstrap), and
  Step 3 (basepoint-free local slope `τ(x)`, factor-10 lex Ramsey, unit-Jacobian shear, and
  final local master shear contradiction).
- **Part 3 (`thm_5_5_branchM1_of`)**: Complete closure of the Near-1 Maximal-Width regime for
  all `r ∈ {2, 3, 4}`, wired to the Track A interface `thm_3_6_nonosc_full_diam`.
-/

namespace EllipseOrders.Proofs

open Filter UltraTree ShapeEllipseU

/-! ### Part 1: Exact Algebraic Support-Quadratic Toolkit -/

/-- Quadratic form `Q_e(s) = e.quadForm (1, -s) = s11 - 2 s12 s + s22 s^2`. -/
def suppQ {T : UltraTree} (e : ShapeEllipseU T) (s : T.carrier) : T.carrier :=
  e.s11 - 2 * e.s12 * s + e.s22 * s ^ 2

/-- Right-side support function `g_e(s) = h_e(1, -s) = cx - cy * s + sqrt(Q_e(s))`. -/
def suppG {T : UltraTree} (e : ShapeEllipseU T) (s : T.carrier) : T.carrier :=
  e.cx - e.cy * s + sqrtU T (suppQ e s)

/-- Exact algebraic first derivative `g'_e(s) = -cy + (s22 s - s12) / sqrt(Q_e(s))`. -/
def suppG' {T : UltraTree} (e : ShapeEllipseU T) (s : T.carrier) : T.carrier :=
  -e.cy + (e.s22 * s - e.s12) / sqrtU T (suppQ e s)

/-- Rightmost horizontal coordinate `V(e) = g_e(0) = cx + sqrt(s11)`. -/
def rightV {T : UltraTree} (e : ShapeEllipseU T) : T.carrier :=
  e.cx + sqrtU T e.s11

/-- Vertical coordinate of the rightmost boundary point `Y_*(e) = -g'_e(0) = cy + s12 / sqrt(s11)`. -/
def rightY {T : UltraTree} (e : ShapeEllipseU T) : T.carrier :=
  e.cy + e.s12 / sqrtU T e.s11

/-- Tip curvature parameter `κ(e) = 1 / (2 R(e)) = s11^(3/2) / (2 det(e))`. -/
def kappaU {T : UltraTree} (e : ShapeEllipseU T) : T.carrier :=
  (sqrtU T e.s11) ^ 3 / (2 * e.det)

lemma suppQ_eq_quadForm {T : UltraTree} (e : ShapeEllipseU T) (s : T.carrier) :
    suppQ e s = e.quadForm (1, -s) := by
  simp only [suppQ, quadForm]; ring

lemma suppQ_pos {T : UltraTree} (e : ShapeEllipseU T) (s : T.carrier) :
    0 < suppQ e s := by
  rw [suppQ_eq_quadForm]
  exact quadForm_pos T e (by
    have h1 : (0 : T.carrier) < 1 ^ 2 + (-s) ^ 2 := by positivity
    exact ne_of_gt h1)

lemma suppG_eq_supportFn {T : UltraTree} (e : ShapeEllipseU T) (s : T.carrier) :
    suppG e s = e.supportFn (1, -s) := by
  simp only [suppG, supportFn, halfWidth, suppQ_eq_quadForm]; ring

lemma suppG_zero {T : UltraTree} (e : ShapeEllipseU T) :
    suppG e 0 = rightV e := by
  simp [suppG, suppQ, rightV]

lemma suppG'_zero {T : UltraTree} (e : ShapeEllipseU T) :
    suppG' e 0 = -rightY e := by
  simp only [suppG', suppQ, rightY]
  have h : e.s11 - 2 * e.s12 * 0 + e.s22 * 0 ^ 2 = e.s11 := by ring
  rw [h]
  have h1 : e.s22 * 0 - e.s12 = -e.s12 := by ring
  rw [h1, neg_div]; ring

lemma kappaU_pos {T : UltraTree} (e : ShapeEllipseU T) : 0 < kappaU e :=
  div_pos (pow_pos (sqrtU_pos T e.hs11) 3) (mul_pos two_pos e.det_pos)

lemma suppG_mono {T : UltraTree} {e₁ e₂ : ShapeEllipseU T}
    (h : e₁.toSet ⊆ e₂.toSet) (s : T.carrier) :
    suppG e₁ s ≤ suppG e₂ s := by
  rw [suppG_eq_supportFn, suppG_eq_supportFn]
  exact (subset_iff_supportFn_le T e₁ e₂).1 h (1, -s)

lemma rightV_mono {T : UltraTree} {e₁ e₂ : ShapeEllipseU T}
    (h : e₁.toSet ⊆ e₂.toSet) : rightV e₁ ≤ rightV e₂ := by
  simpa [suppG_zero] using suppG_mono h 0

/-- Exact zero-calculus Taylor denominator `u₁ * u₂ + (Q(s₁) + q'(s₁)(s₂ - s₁))` is strictly positive. -/
lemma suppG_taylor_denom_pos {T : UltraTree} (e : ShapeEllipseU T) (s₁ s₂ : T.carrier) :
    0 < sqrtU T (suppQ e s₁) * sqrtU T (suppQ e s₂) +
      (suppQ e s₁ + (e.s22 * s₁ - e.s12) * (s₂ - s₁)) := by
  set u₁ := sqrtU T (suppQ e s₁)
  set u₂ := sqrtU T (suppQ e s₂)
  set A := suppQ e s₁ + (e.s22 * s₁ - e.s12) * (s₂ - s₁)
  have hu₁ : 0 < u₁ := sqrtU_pos T (suppQ_pos e s₁)
  have hu₂ : 0 < u₂ := sqrtU_pos T (suppQ_pos e s₂)
  have hsq₁ : u₁ ^ 2 = suppQ e s₁ := sqrtU_sq T (le_of_lt (suppQ_pos e s₁))
  have hsq₂ : u₂ ^ 2 = suppQ e s₂ := sqrtU_sq T (le_of_lt (suppQ_pos e s₂))
  have hid : (u₁ * u₂) ^ 2 - A ^ 2 = e.det * (s₂ - s₁) ^ 2 := by
    have h1 : (u₁ * u₂) ^ 2 = suppQ e s₁ * suppQ e s₂ := by
      rw [mul_pow, hsq₁, hsq₂]
    rw [h1]
    simp only [A, suppQ, det]; ring
  by_cases hA : 0 ≤ A
  · positivity
  · push Not at hA
    have hne : s₂ - s₁ ≠ 0 := by
      intro hz
      have : A = suppQ e s₁ := by simp [A, hz]
      linarith [suppQ_pos e s₁]
    have hlt : A ^ 2 < (u₁ * u₂) ^ 2 := by
      have hpos : 0 < e.det * (s₂ - s₁) ^ 2 := mul_pos e.det_pos (sq_pos_of_ne_zero hne)
      linarith
    have hlt' : (-A) ^ 2 < (u₁ * u₂) ^ 2 := by rwa [neg_sq]
    have hneg_lt : -A < u₁ * u₂ := by nlinarith [mul_pos hu₁ hu₂]
    linarith

/-- **Exact Zero-Calculus Taylor Identity** for `g_e(s) = h_e(1, -s)`:
`g_e(s₂) - g_e(s₁) - g'_e(s₁)(s₂ - s₁) = det(e) * (s₂ - s₁)^2 / (u₁ * (u₁ u₂ + Q(s₁) + q'(s₁)(s₂ - s₁)))`. -/
lemma suppG_taylor_exact {T : UltraTree} (e : ShapeEllipseU T) (s₁ s₂ : T.carrier) :
    suppG e s₂ - suppG e s₁ - suppG' e s₁ * (s₂ - s₁) =
      e.det * (s₂ - s₁) ^ 2 /
        (sqrtU T (suppQ e s₁) *
          (sqrtU T (suppQ e s₁) * sqrtU T (suppQ e s₂) +
            (suppQ e s₁ + (e.s22 * s₁ - e.s12) * (s₂ - s₁)))) := by
  set u₁ := sqrtU T (suppQ e s₁)
  set u₂ := sqrtU T (suppQ e s₂)
  set A := suppQ e s₁ + (e.s22 * s₁ - e.s12) * (s₂ - s₁)
  have hu₁ : 0 < u₁ := sqrtU_pos T (suppQ_pos e s₁)
  have hD : 0 < u₁ * u₂ + A := suppG_taylor_denom_pos e s₁ s₂
  have hsq₁ : u₁ ^ 2 = suppQ e s₁ := sqrtU_sq T (le_of_lt (suppQ_pos e s₁))
  have hsq₂ : u₂ ^ 2 = suppQ e s₂ := sqrtU_sq T (le_of_lt (suppQ_pos e s₂))
  have hlhs : suppG e s₂ - suppG e s₁ - suppG' e s₁ * (s₂ - s₁) = (u₁ * u₂ - A) / u₁ := by
    have h1 : suppG e s₂ - suppG e s₁ - suppG' e s₁ * (s₂ - s₁) =
        u₂ - u₁ - ((e.s22 * s₁ - e.s12) / u₁) * (s₂ - s₁) := by
      simp only [suppG, suppG', u₁, u₂]; ring
    rw [h1]
    field_simp [ne_of_gt hu₁]
    simp only [A]
    rw [← hsq₁]; ring
  rw [hlhs]
  have hid : (u₁ * u₂ - A) * (u₁ * u₂ + A) = e.det * (s₂ - s₁) ^ 2 := by
    have h1 : (u₁ * u₂ - A) * (u₁ * u₂ + A) = u₁ ^ 2 * u₂ ^ 2 - A ^ 2 := by ring
    rw [h1, hsq₁, hsq₂]
    simp only [A, suppQ, det]; ring
  field_simp [ne_of_gt hu₁, ne_of_gt hD]
  linarith

/-- Global convexity of `g_e(s)` on all of `T.carrier`. -/
lemma suppG_convex {T : UltraTree} (e : ShapeEllipseU T) (s₁ s₂ : T.carrier) :
    suppG e s₁ + suppG' e s₁ * (s₂ - s₁) ≤ suppG e s₂ := by
  have h := suppG_taylor_exact e s₁ s₂
  have hnn : 0 ≤ e.det * (s₂ - s₁) ^ 2 /
      (sqrtU T (suppQ e s₁) *
        (sqrtU T (suppQ e s₁) * sqrtU T (suppQ e s₂) +
          (suppQ e s₁ + (e.s22 * s₁ - e.s12) * (s₂ - s₁)))) :=
    div_nonneg (mul_nonneg (le_of_lt e.det_pos) (sq_nonneg _))
      (mul_nonneg (le_of_lt (sqrtU_pos T (suppQ_pos e s₁))) (le_of_lt (suppG_taylor_denom_pos e s₁ s₂)))
  linarith

/-- Strict convexity of `g_e(s)` for `s₁ ≠ s₂`. -/
lemma suppG_strictConvex {T : UltraTree} (e : ShapeEllipseU T) {s₁ s₂ : T.carrier} (hne : s₁ ≠ s₂) :
    suppG e s₁ + suppG' e s₁ * (s₂ - s₁) < suppG e s₂ := by
  have h := suppG_taylor_exact e s₁ s₂
  have hpos : 0 < e.det * (s₂ - s₁) ^ 2 /
      (sqrtU T (suppQ e s₁) *
        (sqrtU T (suppQ e s₁) * sqrtU T (suppQ e s₂) +
          (suppQ e s₁ + (e.s22 * s₁ - e.s12) * (s₂ - s₁)))) :=
    div_pos (mul_pos e.det_pos (sq_pos_of_ne_zero (sub_ne_zero.2 hne.symm)))
      (mul_pos (sqrtU_pos T (suppQ_pos e s₁)) (suppG_taylor_denom_pos e s₁ s₂))
  linarith

/-! #### Infinitesimal/Finite Helpers for Support-Quadratic Asymptotics -/

lemma isInfinitesimal_of_div_sub_one_mul {T : UltraTree} {a : T.carrier}
    (ha : IsInfinitesimal (a - 1)) : IsFinite a := by
  have := ha.isFinite.add (isFinite_one T)
  simpa using this

lemma isInfinitesimal_sqrtU_sub_one {T : UltraTree} {a : T.carrier}
    (ha_nn : 0 ≤ a) (ha : IsInfinitesimal (a - 1)) :
    IsInfinitesimal (sqrtU T a - 1) := by
  have h1 : sqrtU T a - 1 = (a - 1) / (sqrtU T a + 1) := by
    have hpos : 0 < sqrtU T a + 1 := by linarith [sqrtU_nonneg T a]
    field_simp [ne_of_gt hpos]
    have hsq := sqrtU_sq T ha_nn
    nlinarith
  rw [h1, div_eq_mul_inv]
  have hinv_fin : IsFinite ((sqrtU T a + 1)⁻¹) := ⟨1, by
    have hge : (1 : T.carrier) ≤ sqrtU T a + 1 := by linarith [sqrtU_nonneg T a]
    rw [map_one, abs_of_pos (inv_pos.2 (by linarith)), inv_le_one₀ (by linarith)]
    exact hge⟩
  exact ha.mul_finite hinv_fin

lemma isInfinitesimal_inv_sub_one {T : UltraTree} {a : T.carrier}
    (ha : IsInfinitesimal (a - 1)) :
    IsInfinitesimal (a⁻¹ - 1) := by
  have hhalf : (1 / 2 : T.carrier) ≤ a := by
    have h := ha (1 / 2) (by norm_num)
    rw [abs_le] at h
    have h2 : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
      rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h2] at h; linarith
  have hapos : 0 < a := by linarith
  have h1 : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by field_simp [ne_of_gt hapos]; ring
  rw [h1]
  have hinv_fin : IsFinite a⁻¹ := ⟨2, by
    rw [map_ofNat, abs_of_pos (inv_pos.2 hapos), inv_le_comm₀ hapos two_pos]; linarith⟩
  exact ha.neg.mul_finite hinv_fin

lemma isInfinitesimal_mul_sub_one {T : UltraTree} {a b : T.carrier}
    (ha : IsInfinitesimal (a - 1)) (hb : IsInfinitesimal (b - 1)) :
    IsInfinitesimal (a * b - 1) := by
  have h1 : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  rw [h1]
  exact (ha.mul_finite (isInfinitesimal_of_div_sub_one_mul hb)).add hb

lemma isInfinitesimal_div_sub_one {T : UltraTree} {a b : T.carrier}
    (ha : IsInfinitesimal (a - 1)) (hb : IsInfinitesimal (b - 1)) :
    IsInfinitesimal (a / b - 1) := by
  rw [div_eq_mul_inv]
  exact isInfinitesimal_mul_sub_one ha (isInfinitesimal_inv_sub_one hb)

lemma isLittleO_iff_div_isInfinitesimal {T : UltraTree} {a b : T.carrier} (hb : b ≠ 0) :
    IsLittleO a b ↔ IsInfinitesimal (a / b) :=
  ⟨fun h => h.2, fun h => ⟨hb, h⟩⟩

lemma isInfinitesimal_abs_lt_ofReal {T : UltraTree} {x : T.carrier}
    (hx : IsInfinitesimal x) {ε : ℝ} (hε : 0 < ε) :
    |x| < ofReal T ε := by
  have h := hx (ε / 2) (half_pos hε)
  have hlt : ofReal T (ε / 2) < ofReal T ε := (ofReal_lt_iff T).2 (half_lt_self hε)
  linarith

lemma suppQ_ratio_sub_one_inf {T : UltraTree} (e : ShapeEllipseU T)
    (hs11 : IsInfinitesimal (e.s11 - 1))
    (hbeta : IsFinite (e.s12 / e.s11 * sqrtU T (kappaU e)))
    {s : T.carrier} (hs : IsLittleO s (sqrtU T (kappaU e))) :
    IsInfinitesimal (suppQ e s / e.s11 - 1) := by
  set β := e.s12 / e.s11
  set r := s / sqrtU T (kappaU e)
  have hκpos : 0 < kappaU e := kappaU_pos e
  have hsqκ : 0 < sqrtU T (kappaU e) := sqrtU_pos T hκpos
  have hr_inf : IsInfinitesimal r := hs.2
  have hβs_inf : IsInfinitesimal (β * s) := by
    have heq : β * s = (β * sqrtU T (kappaU e)) * r := by
      simp only [r]; field_simp [ne_of_gt hsqκ]
    rw [heq]; exact hbeta.mul_infinitesimal hr_inf
  have hs11_sq : (sqrtU T e.s11) ^ 2 = e.s11 := sqrtU_sq T (le_of_lt e.hs11)
  have hdecomp : suppQ e s / e.s11 - 1 =
      (-2 * (β * s) + (β * s) ^ 2) + r ^ 2 / (2 * sqrtU T e.s11) := by
    have hdet : e.s22 = e.s12 ^ 2 / e.s11 + e.det / e.s11 := by
      simp only [det]; field_simp [ne_of_gt e.hs11]; ring
    have hκsq : (sqrtU T (kappaU e)) ^ 2 = kappaU e := sqrtU_sq T (le_of_lt hκpos)
    have hterm : e.det / e.s11 ^ 2 * s ^ 2 = r ^ 2 / (2 * sqrtU T e.s11) := by
      set a := sqrtU T e.s11
      have ha_sq : a ^ 2 = e.s11 := hs11_sq
      have hκ_eq : kappaU e = a ^ 3 / (2 * e.det) := rfl
      have hne1 : a ≠ 0 := ne_of_gt (sqrtU_pos T e.hs11)
      have hne2 : e.det ≠ 0 := ne_of_gt e.det_pos
      have hne3 : e.s11 ≠ 0 := ne_of_gt e.hs11
      have hr_sq : r ^ 2 = s ^ 2 / kappaU e := by
        simp only [r, div_pow, hκsq]
      rw [hr_sq, hκ_eq, ← ha_sq]
      field_simp [hne1, hne2]
    have hmain : suppQ e s / e.s11 - 1 =
        (-2 * (β * s) + (β * s) ^ 2) + e.det / e.s11 ^ 2 * s ^ 2 := by
      simp only [suppQ, β]
      rw [hdet]
      field_simp [ne_of_gt e.hs11]; ring
    rw [hmain, hterm]
  rw [hdecomp]
  have h2fin : IsFinite (-2 : T.carrier) := ⟨2, by rw [map_ofNat, abs_neg, abs_of_pos two_pos]⟩
  have ht1 : IsInfinitesimal (-2 * (β * s)) := h2fin.mul_infinitesimal hβs_inf
  have ht2 : IsInfinitesimal ((β * s) ^ 2) := by
    simpa [sq] using hβs_inf.isFinite.mul_infinitesimal hβs_inf
  have hr2 : IsInfinitesimal (r ^ 2) := by
    simpa [sq] using hr_inf.isFinite.mul_infinitesimal hr_inf
  have hsq11_inf : IsInfinitesimal (sqrtU T e.s11 - 1) :=
    isInfinitesimal_sqrtU_sub_one (le_of_lt e.hs11) hs11
  have hinv_fin : IsFinite ((2 * sqrtU T e.s11)⁻¹) := by
    have hhalf : (1 / 2 : T.carrier) ≤ sqrtU T e.s11 := by
      have h := hsq11_inf (1 / 2) (by norm_num)
      rw [abs_le] at h
      have h2 : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
        rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
      rw [h2] at h; linarith
    refine ⟨1, ?_⟩
    rw [map_one, abs_of_pos (inv_pos.2 (by linarith)), inv_le_one₀ (by linarith)]
    linarith
  exact (ht1.add ht2).add (by simpa [div_eq_mul_inv] using hr2.mul_finite hinv_fin)

/-- **Asymptotic Quadratic Taylor Expansion** for `g_e`:
Whenever `s11 ∈ 1 + m_T`, `β * sqrt(κ)` is finite, and `|s₁|, |s₂| ≪ sqrt(κ)`, the exact
second-order remainder equals `(s₂ - s₁)² / (4 κ(e)) * (1 + O(m_T))`. -/
lemma suppG_taylor_coeff_inf {T : UltraTree} (e : ShapeEllipseU T)
    (hs11 : IsInfinitesimal (e.s11 - 1))
    (hbeta : IsFinite (e.s12 / e.s11 * sqrtU T (kappaU e)))
    {s₁ s₂ : T.carrier}
    (hs₁ : IsLittleO s₁ (sqrtU T (kappaU e)))
    (hs₂ : IsLittleO s₂ (sqrtU T (kappaU e))) :
    IsInfinitesimal (4 * kappaU e *
      (e.det / (sqrtU T (suppQ e s₁) *
        (sqrtU T (suppQ e s₁) * sqrtU T (suppQ e s₂) +
          (suppQ e s₁ + (e.s22 * s₁ - e.s12) * (s₂ - s₁))))) - 1) := by
  set u₁ := sqrtU T (suppQ e s₁)
  set u₂ := sqrtU T (suppQ e s₂)
  set a := sqrtU T e.s11
  set D := u₁ * (u₁ * u₂ + (suppQ e s₁ + (e.s22 * s₁ - e.s12) * (s₂ - s₁)))
  have ha_pos : 0 < a := sqrtU_pos T e.hs11
  have ha_sq : a ^ 2 = e.s11 := sqrtU_sq T (le_of_lt e.hs11)
  have hQ₁_inf : IsInfinitesimal (suppQ e s₁ / e.s11 - 1) := suppQ_ratio_sub_one_inf e hs11 hbeta hs₁
  have hQ₂_inf : IsInfinitesimal (suppQ e s₂ / e.s11 - 1) := suppQ_ratio_sub_one_inf e hs11 hbeta hs₂
  have hu₁_inf : IsInfinitesimal (u₁ / a - 1) := by
    have heq : u₁ / a = sqrtU T (suppQ e s₁ / e.s11) := by
      rw [sqrtU_div T (le_of_lt (suppQ_pos e s₁))]
    rw [heq]
    exact isInfinitesimal_sqrtU_sub_one (div_nonneg (le_of_lt (suppQ_pos e s₁)) (le_of_lt e.hs11)) hQ₁_inf
  have hu₂_inf : IsInfinitesimal (u₂ / a - 1) := by
    have heq : u₂ / a = sqrtU T (suppQ e s₂ / e.s11) := by
      rw [sqrtU_div T (le_of_lt (suppQ_pos e s₂))]
    rw [heq]
    exact isInfinitesimal_sqrtU_sub_one (div_nonneg (le_of_lt (suppQ_pos e s₂)) (le_of_lt e.hs11)) hQ₂_inf
  -- Show `(e.s22 * s₁ - e.s12) * (s₂ - s₁) / e.s11` is infinitesimal
  have hcross_inf : IsInfinitesimal ((e.s22 * s₁ - e.s12) * (s₂ - s₁) / e.s11) := by
    set β := e.s12 / e.s11
    set r₁ := s₁ / sqrtU T (kappaU e)
    set r₂ := s₂ / sqrtU T (kappaU e)
    have hκpos : 0 < kappaU e := kappaU_pos e
    have hsqκ : 0 < sqrtU T (kappaU e) := sqrtU_pos T hκpos
    have hκsq : (sqrtU T (kappaU e)) ^ 2 = kappaU e := sqrtU_sq T (le_of_lt hκpos)
    have hr₁ : IsInfinitesimal r₁ := hs₁.2
    have hr₂ : IsInfinitesimal r₂ := hs₂.2
    have hβs₁ : IsInfinitesimal (β * s₁) := by
      have : β * s₁ = (β * sqrtU T (kappaU e)) * r₁ := by simp only [r₁]; field_simp [ne_of_gt hsqκ]
      rw [this]; exact hbeta.mul_infinitesimal hr₁
    have hβΔ : IsInfinitesimal (β * (s₂ - s₁)) := by
      have : β * (s₂ - s₁) = (β * sqrtU T (kappaU e)) * (r₂ - r₁) := by
        simp only [r₁, r₂]; field_simp [ne_of_gt hsqκ]
      rw [this]; exact hbeta.mul_infinitesimal (hr₂.sub hr₁)
    have hdet : e.s22 = e.s12 ^ 2 / e.s11 + e.det / e.s11 := by
      simp only [det]; field_simp [ne_of_gt e.hs11]; ring
    have heq : (e.s22 * s₁ - e.s12) * (s₂ - s₁) / e.s11 =
        (β * s₁ - 1) * (β * (s₂ - s₁)) + r₁ * (r₂ - r₁) / (2 * a) := by
      have hterm : e.det / e.s11 ^ 2 * s₁ * (s₂ - s₁) = r₁ * (r₂ - r₁) / (2 * a) := by
        have hr12 : r₁ * (r₂ - r₁) = s₁ * (s₂ - s₁) / kappaU e := by
          simp only [r₁, r₂]
          rw [← sub_div, div_mul_div_comm, ← sq, hκsq]
        have hκ_eq : kappaU e = a ^ 3 / (2 * e.det) := rfl
        rw [hr12, hκ_eq, ← ha_sq]
        have hne1 : a ≠ 0 := ne_of_gt ha_pos
        have hne2 : e.det ≠ 0 := ne_of_gt e.det_pos
        field_simp [hne1, hne2]
      rw [← hterm, hdet]
      simp only [β]
      field_simp [ne_of_gt e.hs11]; ring
    rw [heq]
    have hpart1 : IsInfinitesimal ((β * s₁ - 1) * (β * (s₂ - s₁))) :=
      (hβs₁.isFinite.sub (isFinite_one T)).mul_infinitesimal hβΔ
    have ha_inf : IsInfinitesimal (a - 1) := isInfinitesimal_sqrtU_sub_one (le_of_lt e.hs11) hs11
    have hinv_fin : IsFinite ((2 * a)⁻¹) := by
      have hhalf : (1 / 2 : T.carrier) ≤ a := by
        have h := ha_inf (1 / 2) (by norm_num)
        rw [abs_le] at h
        have h2 : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
          rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
        rw [h2] at h; linarith
      exact ⟨1, by rw [map_one, abs_of_pos (inv_pos.2 (by linarith)), inv_le_one₀ (by linarith)]; linarith⟩
    have hpart2 : IsInfinitesimal (r₁ * (r₂ - r₁) / (2 * a)) := by
      rw [div_eq_mul_inv]
      exact (hr₁.isFinite.mul_infinitesimal (hr₂.sub hr₁)).mul_finite hinv_fin
    exact hpart1.add hpart2
  -- Now show `D / (2 * a^3) - 1` is infinitesimal
  have hD_ratio : IsInfinitesimal (D / (2 * a ^ 3) - 1) := by
    have hinner : IsInfinitesimal
        (((u₁ * u₂ + (suppQ e s₁ + (e.s22 * s₁ - e.s12) * (s₂ - s₁))) / (2 * e.s11)) - 1) := by
      have heq : (u₁ * u₂ + (suppQ e s₁ + (e.s22 * s₁ - e.s12) * (s₂ - s₁))) / (2 * e.s11) - 1 =
          ((u₁ / a) * (u₂ / a) - 1) / 2 + (suppQ e s₁ / e.s11 - 1) / 2 +
            ((e.s22 * s₁ - e.s12) * (s₂ - s₁) / e.s11) / 2 := by
        have hne1 : a ≠ 0 := ne_of_gt ha_pos
        have hne2 : e.s11 ≠ 0 := ne_of_gt e.hs11
        field_simp [hne1, hne2]
        rw [← ha_sq]; ring
      rw [heq]
      have hhalf_fin : IsFinite ((2 : T.carrier)⁻¹) := ⟨1, by rw [map_one, abs_of_pos (by norm_num)]; norm_num⟩
      have h1 := (isInfinitesimal_mul_sub_one hu₁_inf hu₂_inf).mul_finite hhalf_fin
      have h2 := hQ₁_inf.mul_finite hhalf_fin
      have h3 := hcross_inf.mul_finite hhalf_fin
      simpa [div_eq_mul_inv] using (h1.add h2).add h3
    have hprod : D / (2 * a ^ 3) =
        (u₁ / a) * ((u₁ * u₂ + (suppQ e s₁ + (e.s22 * s₁ - e.s12) * (s₂ - s₁))) / (2 * e.s11)) := by
      simp only [D]
      have hne1 : a ≠ 0 := ne_of_gt ha_pos
      have hne2 : e.s11 ≠ 0 := ne_of_gt e.hs11
      field_simp [hne1, hne2]
      rw [← ha_sq]
    rw [hprod]
    exact isInfinitesimal_mul_sub_one hu₁_inf hinner
  have heq_final : 4 * kappaU e * (e.det / D) = (D / (2 * a ^ 3))⁻¹ := by
    have hDpos : 0 < D := mul_pos (sqrtU_pos T (suppQ_pos e s₁)) (suppG_taylor_denom_pos e s₁ s₂)
    simp only [kappaU, a]
    field_simp [ne_of_gt e.det_pos, ne_of_gt hDpos, ne_of_gt ha_pos]
    ring
  rw [heq_final]
  exact isInfinitesimal_inv_sub_one hD_ratio

/-- Concrete `ε`-bounds for the quadratic Taylor expansion of `g_e`. -/
lemma suppG_taylor_bounds {T : UltraTree} (e : ShapeEllipseU T)
    (hs11 : IsInfinitesimal (e.s11 - 1))
    (hbeta : IsFinite (e.s12 / e.s11 * sqrtU T (kappaU e)))
    {s₁ s₂ : T.carrier}
    (hs₁ : IsLittleO s₁ (sqrtU T (kappaU e)))
    (hs₂ : IsLittleO s₂ (sqrtU T (kappaU e)))
    {ε : ℝ} (hε : 0 < ε) :
    (1 - ofReal T ε) * (s₂ - s₁) ^ 2 / (4 * kappaU e) ≤
      suppG e s₂ - suppG e s₁ - suppG' e s₁ * (s₂ - s₁) ∧
    suppG e s₂ - suppG e s₁ - suppG' e s₁ * (s₂ - s₁) ≤
      (1 + ofReal T ε) * (s₂ - s₁) ^ 2 / (4 * kappaU e) := by
  have hc := suppG_taylor_coeff_inf e hs11 hbeta hs₁ hs₂ ε hε
  rw [abs_le] at hc
  rw [suppG_taylor_exact e s₁ s₂]
  set C := 4 * kappaU e *
      (e.det / (sqrtU T (suppQ e s₁) *
        (sqrtU T (suppQ e s₁) * sqrtU T (suppQ e s₂) +
          (suppQ e s₁ + (e.s22 * s₁ - e.s12) * (s₂ - s₁)))))
  have hκpos : 0 < kappaU e := kappaU_pos e
  have hrew : e.det * (s₂ - s₁) ^ 2 /
      (sqrtU T (suppQ e s₁) *
        (sqrtU T (suppQ e s₁) * sqrtU T (suppQ e s₂) +
          (suppQ e s₁ + (e.s22 * s₁ - e.s12) * (s₂ - s₁)))) =
      C * ((s₂ - s₁) ^ 2 / (4 * kappaU e)) := by
    simp only [C]; field_simp [ne_of_gt hκpos]
  rw [hrew]
  have hnn : 0 ≤ (s₂ - s₁) ^ 2 / (4 * kappaU e) := div_nonneg (sq_nonneg _) (by positivity)
  constructor
  · have h1 : (1 - ofReal T ε) * ((s₂ - s₁) ^ 2 / (4 * kappaU e)) ≤ C * ((s₂ - s₁) ^ 2 / (4 * kappaU e)) :=
      mul_le_mul_of_nonneg_right (by linarith) hnn
    simpa [mul_div_assoc] using h1
  · have h2 : C * ((s₂ - s₁) ^ 2 / (4 * kappaU e)) ≤ (1 + ofReal T ε) * ((s₂ - s₁) ^ 2 / (4 * kappaU e)) :=
      mul_le_mul_of_nonneg_right (by linarith) hnn
    simpa [mul_div_assoc] using h2

/-- Concrete `ε`-bounds for `g'_e(s₂) - g'_e(s₁)` obtained by summing the two Taylor expansions. -/
lemma suppG'_diff_bounds {T : UltraTree} (e : ShapeEllipseU T)
    (hs11 : IsInfinitesimal (e.s11 - 1))
    (hbeta : IsFinite (e.s12 / e.s11 * sqrtU T (kappaU e)))
    {s₁ s₂ : T.carrier}
    (hs₁ : IsLittleO s₁ (sqrtU T (kappaU e)))
    (hs₂ : IsLittleO s₂ (sqrtU T (kappaU e)))
    (hle : s₁ ≤ s₂) {ε : ℝ} (hε : 0 < ε) :
    (1 - ofReal T ε) * (s₂ - s₁) / (2 * kappaU e) ≤ suppG' e s₂ - suppG' e s₁ ∧
    suppG' e s₂ - suppG' e s₁ ≤ (1 + ofReal T ε) * (s₂ - s₁) / (2 * kappaU e) := by
  by_cases heq : s₁ = s₂
  · subst heq; simp
  have hlt : 0 < s₂ - s₁ := sub_pos.2 (lt_of_le_of_ne hle heq)
  have h12 := suppG_taylor_bounds e hs11 hbeta hs₁ hs₂ hε
  have h21 := suppG_taylor_bounds e hs11 hbeta hs₂ hs₁ hε
  have hsum : (suppG e s₂ - suppG e s₁ - suppG' e s₁ * (s₂ - s₁)) +
      (suppG e s₁ - suppG e s₂ - suppG' e s₂ * (s₁ - s₂)) =
      (suppG' e s₂ - suppG' e s₁) * (s₂ - s₁) := by ring
  have hsq_eq : (s₁ - s₂) ^ 2 = (s₂ - s₁) ^ 2 := by ring
  rw [hsq_eq] at h21
  have hlo : (1 - ofReal T ε) * (s₂ - s₁) ^ 2 / (2 * kappaU e) ≤
      (suppG' e s₂ - suppG' e s₁) * (s₂ - s₁) := by
    have : (1 - ofReal T ε) * (s₂ - s₁) ^ 2 / (4 * kappaU e) +
        (1 - ofReal T ε) * (s₂ - s₁) ^ 2 / (4 * kappaU e) =
        (1 - ofReal T ε) * (s₂ - s₁) ^ 2 / (2 * kappaU e) := by ring
    linarith [h12.1, h21.1, hsum]
  have hhi : (suppG' e s₂ - suppG' e s₁) * (s₂ - s₁) ≤
      (1 + ofReal T ε) * (s₂ - s₁) ^ 2 / (2 * kappaU e) := by
    have : (1 + ofReal T ε) * (s₂ - s₁) ^ 2 / (4 * kappaU e) +
        (1 + ofReal T ε) * (s₂ - s₁) ^ 2 / (4 * kappaU e) =
        (1 + ofReal T ε) * (s₂ - s₁) ^ 2 / (2 * kappaU e) := by ring
    linarith [h12.2, h21.2, hsum]
  have hrew_lo : (1 - ofReal T ε) * (s₂ - s₁) ^ 2 / (2 * kappaU e) =
      ((1 - ofReal T ε) * (s₂ - s₁) / (2 * kappaU e)) * (s₂ - s₁) := by ring
  have hrew_hi : (1 + ofReal T ε) * (s₂ - s₁) ^ 2 / (2 * kappaU e) =
      ((1 + ofReal T ε) * (s₂ - s₁) / (2 * kappaU e)) * (s₂ - s₁) := by ring
  rw [hrew_lo] at hlo
  rw [hrew_hi] at hhi
  exact ⟨le_of_mul_le_mul_right hlo hlt, le_of_mul_le_mul_right hhi hlt⟩

/-! #### Intermediate Value Theorem for `suppG' e₂ - suppG' e₁` by `UltraTree` Induction -/

lemma suppG'_mkEllipseU {F : ℕ → UltraTree} {U : Ultrafilter ℕ}
    (seq : ∀ n, ShapeEllipseU (F n)) (s : ∀ n, (F n).carrier) :
    suppG' (mkEllipseU (U := U) seq) (mkU (U := U) s) =
      mkU (U := U) (fun n => suppG' (seq n) (s n)) := by
  simp only [suppG', suppQ, mkEllipseU]
  simp only [mkU_ofNat, mkU_pow, mkU_mul, mkU_sub, mkU_add, sqrtU_ultra, mkU_div, mkU_neg]

private lemma exists_root_quad_deriv_real
    (cy₁ s11₁ s12₁ s22₁ cy₂ s11₂ s12₂ s22₂ a b : ℝ)
    (hQ₁ : ∀ s : ℝ, 0 < s11₁ - 2 * s12₁ * s + s22₁ * s ^ 2)
    (hQ₂ : ∀ s : ℝ, 0 < s11₂ - 2 * s12₂ * s + s22₂ * s ^ 2)
    (hab : a ≤ b)
    (ha : (-cy₂ + (s22₂ * a - s12₂) / Real.sqrt (s11₂ - 2 * s12₂ * a + s22₂ * a ^ 2)) -
          (-cy₁ + (s22₁ * a - s12₁) / Real.sqrt (s11₁ - 2 * s12₁ * a + s22₁ * a ^ 2)) ≤ 0)
    (hb : 0 ≤ (-cy₂ + (s22₂ * b - s12₂) / Real.sqrt (s11₂ - 2 * s12₂ * b + s22₂ * b ^ 2)) -
              (-cy₁ + (s22₁ * b - s12₁) / Real.sqrt (s11₁ - 2 * s12₁ * b + s22₁ * b ^ 2))) :
    ∃ s : ℝ, a ≤ s ∧ s ≤ b ∧
      -cy₂ + (s22₂ * s - s12₂) / Real.sqrt (s11₂ - 2 * s12₂ * s + s22₂ * s ^ 2) =
      -cy₁ + (s22₁ * s - s12₁) / Real.sqrt (s11₁ - 2 * s12₁ * s + s22₁ * s ^ 2) := by
  let g₁ : ℝ → ℝ := fun s => -cy₁ + (s22₁ * s - s12₁) / Real.sqrt (s11₁ - 2 * s12₁ * s + s22₁ * s ^ 2)
  let g₂ : ℝ → ℝ := fun s => -cy₂ + (s22₂ * s - s12₂) / Real.sqrt (s11₂ - 2 * s12₂ * s + s22₂ * s ^ 2)
  have hc₁ : Continuous g₁ := by
    have h1 : Continuous (fun s : ℝ => s22₁ * s - s12₁) := by fun_prop
    have h2 : Continuous (fun s : ℝ => s11₁ - 2 * s12₁ * s + s22₁ * s ^ 2) := by fun_prop
    exact continuous_const.add (h1.div (Real.continuous_sqrt.comp h2) fun s => ne_of_gt (Real.sqrt_pos.2 (hQ₁ s)))
  have hc₂ : Continuous g₂ := by
    have h1 : Continuous (fun s : ℝ => s22₂ * s - s12₂) := by fun_prop
    have h2 : Continuous (fun s : ℝ => s11₂ - 2 * s12₂ * s + s22₂ * s ^ 2) := by fun_prop
    exact continuous_const.add (h1.div (Real.continuous_sqrt.comp h2) fun s => ne_of_gt (Real.sqrt_pos.2 (hQ₂ s)))
  obtain ⟨s, ⟨hsa, hsb⟩, hfs⟩ := intermediate_value_Icc hab (hc₂.sub hc₁).continuousOn ⟨ha, hb⟩
  exact ⟨s, hsa, hsb, sub_eq_zero.1 hfs⟩

private lemma exists_root_suppG'_diff_real (e₁ e₂ : ShapeEllipseU .real)
    (a b : ℝ) (hab : a ≤ b)
    (ha : suppG' e₂ a - suppG' e₁ a ≤ 0)
    (hb : 0 ≤ suppG' e₂ b - suppG' e₁ b) :
    ∃ s : ℝ, a ≤ s ∧ s ≤ b ∧ suppG' e₂ s = suppG' e₁ s :=
  exists_root_quad_deriv_real e₁.cy e₁.s11 e₁.s12 e₁.s22 e₂.cy e₂.s11 e₂.s12 e₂.s22 a b
    (fun s => suppQ_pos e₁ s) (fun s => suppQ_pos e₂ s) hab ha hb

/-- Exact IVT for `s ↦ g'_{e₂}(s) - g'_{e₁}(s)` over EVERY `T : UltraTree`. -/
theorem exists_root_suppG'_diff : (T : UltraTree) → ∀ (e₁ e₂ : ShapeEllipseU T)
    (a b : T.carrier), a ≤ b →
    suppG' e₂ a - suppG' e₁ a ≤ 0 →
    0 ≤ suppG' e₂ b - suppG' e₁ b →
    ∃ s : T.carrier, a ≤ s ∧ s ≤ b ∧ suppG' e₂ s = suppG' e₁ s
  | .real => fun e₁ e₂ a b hab ha hb => exists_root_suppG'_diff_real e₁ e₂ a b hab ha hb
  | .ultra F U => fun e₁ e₂ a b hab ha hb => by
    obtain ⟨s₁, rfl⟩ := exists_mkEllipseU e₁
    obtain ⟨s₂, rfl⟩ := exists_mkEllipseU e₂
    obtain ⟨an, rfl⟩ := exists_mkU a
    obtain ⟨bn, rfl⟩ := exists_mkU b
    have h1 : ∀ᶠ n in (U : Filter ℕ), an n ≤ bn n := mkU_le_iff.1 hab
    have h2 : ∀ᶠ n in (U : Filter ℕ), suppG' (s₂ n) (an n) - suppG' (s₁ n) (an n) ≤ 0 := by
      rw [suppG'_mkEllipseU, suppG'_mkEllipseU, mkU_sub, mkU_zero, mkU_le_iff] at ha
      exact ha
    have h3 : ∀ᶠ n in (U : Filter ℕ), 0 ≤ suppG' (s₂ n) (bn n) - suppG' (s₁ n) (bn n) := by
      rw [suppG'_mkEllipseU, suppG'_mkEllipseU, mkU_sub, mkU_zero, mkU_le_iff] at hb
      exact hb
    have hex : ∀ᶠ n in (U : Filter ℕ),
        ∃ s : (F n).carrier, an n ≤ s ∧ s ≤ bn n ∧ suppG' (s₂ n) s = suppG' (s₁ n) s :=
      (h1.and (h2.and h3)).mono fun n ⟨habn, han, hbn⟩ =>
        exists_root_suppG'_diff (F n) (s₁ n) (s₂ n) (an n) (bn n) habn han hbn
    classical
    let sn : ∀ n, (F n).carrier := fun n =>
      if h : ∃ s : (F n).carrier, an n ≤ s ∧ s ≤ bn n ∧ suppG' (s₂ n) s = suppG' (s₁ n) s
      then Classical.choose h else an n
    refine ⟨mkU (U := U) sn, ?_, ?_, ?_⟩
    · exact mkU_le_iff.2 (hex.mono fun n hn => by
        simp only [sn, hn, ↓reduceDIte]; exact (Classical.choose_spec hn).1)
    · exact mkU_le_iff.2 (hex.mono fun n hn => by
        simp only [sn, hn, ↓reduceDIte]; exact (Classical.choose_spec hn).2.1)
    · rw [suppG'_mkEllipseU, suppG'_mkEllipseU, mkU_eq_iff]
      exact hex.mono fun n hn => by
        simp only [sn, hn, ↓reduceDIte]; exact (Classical.choose_spec hn).2.2

/-! #### Exact Vertical Exit Slice (`exitL`, `exitU`, `exitSlope`), Reflection `reflectY`, & Shear `shearX` -/

/-- Lower exit boundary `L_ex(e; V₀) = min {Y : (V₀, Y) ∈ e}`. -/
def exitL {T : UltraTree} (e : ShapeEllipseU T) (V₀ : T.carrier) : T.carrier :=
  e.cy + (e.s12 / e.s11) * (V₀ - e.cx) -
    sqrtU T ((e.det / e.s11) * (1 - (V₀ - e.cx) ^ 2 / e.s11))

/-- Upper exit boundary `U_ex(e; V₀) = max {Y : (V₀, Y) ∈ e}`. -/
def exitU {T : UltraTree} (e : ShapeEllipseU T) (V₀ : T.carrier) : T.carrier :=
  e.cy + (e.s12 / e.s11) * (V₀ - e.cx) +
    sqrtU T ((e.det / e.s11) * (1 - (V₀ - e.cx) ^ 2 / e.s11))

/-- Exact lower-exit outward normal slope `s_x = -n_y / n_x` at `(V₀, exitL e V₀)`. -/
def exitSlope {T : UltraTree} (e : ShapeEllipseU T) (V₀ : T.carrier) : T.carrier :=
  -(-e.s12 * (V₀ - e.cx) + e.s11 * (exitL e V₀ - e.cy)) /
    (e.s22 * (V₀ - e.cx) - e.s12 * (exitL e V₀ - e.cy))

lemma mem_toSet_vertical_iff {T : UltraTree} (e : ShapeEllipseU T) {V₀ : T.carrier}
    (hlo : e.cx - sqrtU T e.s11 ≤ V₀) (hhi : V₀ ≤ rightV e) (y : T.carrier) :
    (V₀, y) ∈ e.toSet ↔ exitL e V₀ ≤ y ∧ y ≤ exitU e V₀ := by
  have ha : (sqrtU T e.s11) ^ 2 = e.s11 := sqrtU_sq T (le_of_lt e.hs11)
  have h1 : (V₀ - e.cx) ^ 2 ≤ e.s11 := by
    rw [← ha]; simp only [rightV] at hhi
    nlinarith [sqrtU_nonneg T e.s11]
  have hrad_nn : 0 ≤ (e.det / e.s11) * (1 - (V₀ - e.cx) ^ 2 / e.s11) := by
    apply mul_nonneg (div_nonneg (le_of_lt e.det_pos) (le_of_lt e.hs11))
    rw [sub_nonneg, div_le_one e.hs11]; exact h1
  set rad := sqrtU T ((e.det / e.s11) * (1 - (V₀ - e.cx) ^ 2 / e.s11))
  set mid := e.cy + (e.s12 / e.s11) * (V₀ - e.cx)
  have hrad_sq : rad ^ 2 = (e.det / e.s11) * (1 - (V₀ - e.cx) ^ 2 / e.s11) := sqrtU_sq T hrad_nn
  have hrad_nn' : 0 ≤ rad := sqrtU_nonneg T _
  rw [mem_toSet_iff_vertical_slice e (V₀, y)]
  simp only [exitL, exitU]
  have hiff : (V₀ - e.cx) ^ 2 / e.s11 + (e.s11 / e.det) * (y - mid) ^ 2 ≤ 1 ↔ (y - mid) ^ 2 ≤ rad ^ 2 := by
    rw [hrad_sq]
    have hpos : 0 < e.det / e.s11 := div_pos e.det_pos e.hs11
    constructor
    · intro h
      have h' : (e.s11 / e.det) * (y - mid) ^ 2 ≤ 1 - (V₀ - e.cx) ^ 2 / e.s11 := by linarith
      have hm := mul_le_mul_of_nonneg_left h' (le_of_lt hpos)
      have hcancel : (e.det / e.s11) * ((e.s11 / e.det) * (y - mid) ^ 2) = (y - mid) ^ 2 := by
        field_simp [ne_of_gt e.hs11, ne_of_gt e.det_pos]
      linarith
    · intro h
      have hpos' : 0 < e.s11 / e.det := div_pos e.hs11 e.det_pos
      have hm := mul_le_mul_of_nonneg_left h (le_of_lt hpos')
      have hcancel : (e.s11 / e.det) * ((e.det / e.s11) * (1 - (V₀ - e.cx) ^ 2 / e.s11)) =
          1 - (V₀ - e.cx) ^ 2 / e.s11 := by
        field_simp [ne_of_gt e.hs11, ne_of_gt e.det_pos]
      linarith
  change (V₀ - e.cx) ^ 2 / e.s11 + (e.s11 / e.det) * (y - mid) ^ 2 ≤ 1 ↔ mid - rad ≤ y ∧ y ≤ mid + rad
  rw [hiff]
  constructor
  · intro h
    constructor <;> nlinarith
  · intro ⟨hl, hr⟩
    nlinarith

lemma exitL_mem_toSet {T : UltraTree} (e : ShapeEllipseU T) {V₀ : T.carrier}
    (hlo : e.cx - sqrtU T e.s11 ≤ V₀) (hhi : V₀ ≤ rightV e) :
    (V₀, exitL e V₀) ∈ e.toSet := by
  rw [mem_toSet_vertical_iff e hlo hhi]
  refine ⟨le_rfl, ?_⟩
  simp only [exitL, exitU]
  linarith [sqrtU_nonneg T ((e.det / e.s11) * (1 - (V₀ - e.cx) ^ 2 / e.s11))]

lemma exitU_mem_toSet {T : UltraTree} (e : ShapeEllipseU T) {V₀ : T.carrier}
    (hlo : e.cx - sqrtU T e.s11 ≤ V₀) (hhi : V₀ ≤ rightV e) :
    (V₀, exitU e V₀) ∈ e.toSet := by
  rw [mem_toSet_vertical_iff e hlo hhi]
  refine ⟨?_, le_rfl⟩
  simp only [exitL, exitU]
  linarith [sqrtU_nonneg T ((e.det / e.s11) * (1 - (V₀ - e.cx) ^ 2 / e.s11))]

lemma exitL_anti {T : UltraTree} {e₁ e₂ : ShapeEllipseU T} (hsub : e₁.toSet ⊆ e₂.toSet)
    {V₀ : T.carrier}
    (hlo₁ : e₁.cx - sqrtU T e₁.s11 ≤ V₀) (hhi₁ : V₀ ≤ rightV e₁)
    (hlo₂ : e₂.cx - sqrtU T e₂.s11 ≤ V₀) (hhi₂ : V₀ ≤ rightV e₂) :
    exitL e₂ V₀ ≤ exitL e₁ V₀ :=
  ((mem_toSet_vertical_iff e₂ hlo₂ hhi₂ (exitL e₁ V₀)).1
    (hsub (exitL_mem_toSet e₁ hlo₁ hhi₁))).1

private lemma exitSlope_nx_ratio_inf {T : UltraTree} (e : ShapeEllipseU T) {V₀ : T.carrier}
    (hs11 : IsInfinitesimal (e.s11 - 1))
    (hbeta : IsFinite (e.s12 / e.s11 * sqrtU T (kappaU e)))
    (hu_pos : 0 < rightV e - V₀)
    (hu_inf : IsInfinitesimal (rightV e - V₀)) :
    let a := sqrtU T e.s11
    let x₀ := V₀ - e.cx
    let y₀ := exitL e V₀ - e.cy
    let nx := e.s22 * x₀ - e.s12 * y₀
    IsInfinitesimal (nx / (e.det / a) - 1) ∧ 0 < nx := by
  set a := sqrtU T e.s11
  set u := rightV e - V₀
  have ha_pos : 0 < a := sqrtU_pos T e.hs11
  have ha_sq : a ^ 2 = e.s11 := sqrtU_sq T (le_of_lt e.hs11)
  have ha_inf : IsInfinitesimal (a - 1) := isInfinitesimal_sqrtU_sub_one (le_of_lt e.hs11) hs11
  have ha_ge : (1 / 2 : T.carrier) ≤ a := by
    have h := ha_inf (1 / 2) (by norm_num)
    rw [abs_le] at h
    have h2 : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
      rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h2] at h; linarith
  have hu_lt_a : u < a / 2 := by
    have h := hu_inf (1 / 8) (by norm_num)
    rw [abs_of_pos hu_pos] at h
    have h8 : ofReal T (1 / 8 : ℝ) = (1 / 8 : T.carrier) := by
      rw [show (1 / 8 : ℝ) = ((1 / 8 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h8] at h; linarith
  set x₀ := V₀ - e.cx
  have hx₀_eq : x₀ = a - u := by simp only [x₀, u, rightV, a]; ring
  have h1sub : 1 - x₀ ^ 2 / e.s11 = u * (2 * a - u) / e.s11 := by
    rw [hx₀_eq, ← ha_sq]; field_simp [ne_of_gt ha_pos]; ring
  have h1sub_pos : 0 < 1 - x₀ ^ 2 / e.s11 := by
    rw [h1sub]; exact div_pos (mul_pos hu_pos (by linarith)) e.hs11
  set rad := sqrtU T ((e.det / e.s11) * (1 - x₀ ^ 2 / e.s11))
  have hrad_pos : 0 < rad := sqrtU_pos T (mul_pos (div_pos e.det_pos e.hs11) h1sub_pos)
  have hrad_sq : rad ^ 2 = (e.det / e.s11) * (1 - x₀ ^ 2 / e.s11) :=
    sqrtU_sq T (le_of_lt (mul_pos (div_pos e.det_pos e.hs11) h1sub_pos))
  set y₀ := exitL e V₀ - e.cy
  have hy₀_eq : y₀ = (e.s12 / e.s11) * x₀ - rad := by
    simp only [y₀, exitL, x₀, rad]; ring
  set nx := e.s22 * x₀ - e.s12 * y₀
  have hnx_eq : nx = (e.det / e.s11) * x₀ + e.s12 * rad := by
    have hdet : e.s22 = e.s12 ^ 2 / e.s11 + e.det / e.s11 := by
      simp only [det]; field_simp [ne_of_gt e.hs11]; ring
    simp only [nx, hy₀_eq]; rw [hdet]; field_simp [ne_of_gt e.hs11]; ring
  have hnx_ratio_inf : IsInfinitesimal (nx / (e.det / a) - 1) := by
    have h1 : nx / (e.det / a) - 1 = (-u / a) + (e.s12 / e.s11 * sqrtU T (kappaU e)) *
        sqrtU T (2 * u * (2 - u / a)) := by
      rw [hnx_eq]
      have hterm1 : (e.det / e.s11) * x₀ / (e.det / a) = 1 - u / a := by
        rw [hx₀_eq, ← ha_sq]; field_simp [ne_of_gt e.det_pos, ne_of_gt ha_pos]
      have hrad_rew : rad * a / e.det =
          sqrtU T (kappaU e) / e.s11 * sqrtU T (2 * u * (2 - u / a)) := by
        have hpos_L : 0 < rad * a / e.det := div_pos (mul_pos hrad_pos ha_pos) e.det_pos
        have h2u : 0 < 2 - u / a := by
          have : u / a < 1 / 2 := (div_lt_iff₀ ha_pos).2 (by linarith)
          linarith
        have hpos_R : 0 < sqrtU T (kappaU e) / e.s11 * sqrtU T (2 * u * (2 - u / a)) :=
          mul_pos (div_pos (sqrtU_pos T (kappaU_pos e)) e.hs11)
            (sqrtU_pos T (mul_pos (mul_pos two_pos hu_pos) h2u))
        have hsq_eq : (rad * a / e.det) ^ 2 =
            (sqrtU T (kappaU e) / e.s11 * sqrtU T (2 * u * (2 - u / a))) ^ 2 := by
          have h2u_nn : 0 ≤ 2 * u * (2 - u / a) := le_of_lt (mul_pos (mul_pos two_pos hu_pos) h2u)
          have hκ_eq : kappaU e = a ^ 3 / (2 * e.det) := rfl
          rw [mul_pow, div_pow, div_pow, mul_pow, hrad_sq, h1sub,
              sqrtU_sq T (le_of_lt (kappaU_pos e)), sqrtU_sq T h2u_nn, hκ_eq, ← ha_sq]
          have hne1 : a ≠ 0 := ne_of_gt ha_pos
          have hne2 : e.det ≠ 0 := ne_of_gt e.det_pos
          field_simp [hne1, hne2]
        nlinarith
      have hterm2 : e.s12 * rad / (e.det / a) =
          (e.s12 / e.s11 * sqrtU T (kappaU e)) * sqrtU T (2 * u * (2 - u / a)) := by
        have : e.s12 * rad / (e.det / a) = e.s12 * (rad * a / e.det) := by
          field_simp [ne_of_gt e.det_pos, ne_of_gt ha_pos]
        rw [this, hrad_rew]; ring
      rw [add_div, hterm1, hterm2]; ring
    rw [h1]
    have hinv_a : IsFinite a⁻¹ := ⟨2, by rw [map_ofNat, abs_of_pos (inv_pos.2 ha_pos), inv_le_comm₀ ha_pos two_pos]; linarith⟩
    have ht1 : IsInfinitesimal (-u / a) := by
      rw [div_eq_mul_inv]; exact hu_inf.neg.mul_finite hinv_a
    have harg_inf : IsInfinitesimal (2 * u * (2 - u / a)) := by
      have h2fin : IsFinite (2 : T.carrier) := ⟨2, by rw [map_ofNat, abs_of_pos two_pos]⟩
      have h2u_fin : IsFinite (2 - u / a) :=
        ⟨2, by rw [map_ofNat, abs_of_pos (by have : u / a < 1 / 2 := (div_lt_iff₀ ha_pos).2 (by linarith); linarith)]; linarith [div_pos hu_pos ha_pos]⟩
      exact (h2fin.mul_infinitesimal hu_inf).mul_finite h2u_fin
    have hsq_inf : IsInfinitesimal (sqrtU T (2 * u * (2 - u / a))) := by
      intro ε hε
      have hε2 := harg_inf (ε ^ 2) (sq_pos_of_pos hε)
      have harg_nn : 0 ≤ 2 * u * (2 - u / a) := by
        have : u / a < 1 / 2 := (div_lt_iff₀ ha_pos).2 (by linarith)
        exact mul_nonneg (mul_nonneg two_pos.le (le_of_lt hu_pos)) (by linarith)
      rw [abs_of_nonneg harg_nn] at hε2
      have hsq : (sqrtU T (2 * u * (2 - u / a))) ^ 2 ≤ (ofReal T ε) ^ 2 := by
        rw [sqrtU_sq T harg_nn, ← map_pow]; exact hε2
      have hrt := sqrtU_le_sqrtU T hsq
      have hεpos : 0 < ofReal T ε := by simpa [map_zero] using (ofReal_lt_iff T).2 hε
      rwa [sqrtU_sq_eq_abs, sqrtU_sq_eq_abs, abs_of_pos hεpos] at hrt
    exact ht1.add (hbeta.mul_infinitesimal hsq_inf)
  have hnx_pos : 0 < nx := by
    have h := hnx_ratio_inf (1 / 2) (by norm_num)
    rw [abs_le] at h
    have h2 : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
      rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h2] at h
    have hge : (1 / 2 : T.carrier) ≤ nx / (e.det / a) := by linarith
    have hda : 0 < e.det / a := div_pos e.det_pos ha_pos
    have := (le_div_iff₀ hda).1 hge
    linarith
  exact ⟨hnx_ratio_inf, hnx_pos⟩

/-- Exact algebraic support-function identities at `exitSlope e V₀`, plus asymptotic formula
`exitSlope e V₀ = 2 sqrt((rightV e - V₀) κ(e)) * (1 + O(m_T))`. -/
lemma exitSlope_props {T : UltraTree} (e : ShapeEllipseU T) {V₀ : T.carrier}
    (hs11 : IsInfinitesimal (e.s11 - 1))
    (hbeta : IsFinite (e.s12 / e.s11 * sqrtU T (kappaU e)))
    (hu_pos : 0 < rightV e - V₀)
    (hu_inf : IsInfinitesimal (rightV e - V₀)) :
    0 < exitSlope e V₀ ∧
    suppG e (exitSlope e V₀) = V₀ - exitSlope e V₀ * exitL e V₀ ∧
    suppG' e (exitSlope e V₀) = -exitL e V₀ ∧
    IsInfinitesimal (exitSlope e V₀ / (2 * sqrtU T ((rightV e - V₀) * kappaU e)) - 1) ∧
    IsLittleO (exitSlope e V₀) (sqrtU T (kappaU e)) := by
  set a := sqrtU T e.s11
  set u := rightV e - V₀
  have ha_pos : 0 < a := sqrtU_pos T e.hs11
  have ha_sq : a ^ 2 = e.s11 := sqrtU_sq T (le_of_lt e.hs11)
  have ha_inf : IsInfinitesimal (a - 1) := isInfinitesimal_sqrtU_sub_one (le_of_lt e.hs11) hs11
  have ha_ge : (1 / 2 : T.carrier) ≤ a := by
    have h := ha_inf (1 / 2) (by norm_num)
    rw [abs_le] at h
    have h2 : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
      rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h2] at h; linarith
  have hu_lt_a : u < a / 2 := by
    have h := hu_inf (1 / 8) (by norm_num)
    rw [abs_of_pos hu_pos] at h
    have h8 : ofReal T (1 / 8 : ℝ) = (1 / 8 : T.carrier) := by
      rw [show (1 / 8 : ℝ) = ((1 / 8 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h8] at h; linarith
  set x₀ := V₀ - e.cx
  have hx₀_eq : x₀ = a - u := by simp only [x₀, u, rightV, a]; ring
  have h1sub : 1 - x₀ ^ 2 / e.s11 = u * (2 * a - u) / e.s11 := by
    rw [hx₀_eq, ← ha_sq]; field_simp [ne_of_gt ha_pos]; ring
  have h1sub_pos : 0 < 1 - x₀ ^ 2 / e.s11 := by
    rw [h1sub]; exact div_pos (mul_pos hu_pos (by linarith)) e.hs11
  set rad := sqrtU T ((e.det / e.s11) * (1 - x₀ ^ 2 / e.s11))
  have hrad_pos : 0 < rad := sqrtU_pos T (mul_pos (div_pos e.det_pos e.hs11) h1sub_pos)
  have hrad_sq : rad ^ 2 = (e.det / e.s11) * (1 - x₀ ^ 2 / e.s11) :=
    sqrtU_sq T (le_of_lt (mul_pos (div_pos e.det_pos e.hs11) h1sub_pos))
  set y₀ := exitL e V₀ - e.cy
  have hy₀_eq : y₀ = (e.s12 / e.s11) * x₀ - rad := by
    simp only [y₀, exitL, x₀, rad]; ring
  set nx := e.s22 * x₀ - e.s12 * y₀
  set ny := -e.s12 * x₀ + e.s11 * y₀
  have hny_eq : -ny = e.s11 * rad := by
    simp only [ny, hy₀_eq]; field_simp [ne_of_gt e.hs11]; ring
  have hny_neg : 0 < -ny := by rw [hny_eq]; exact mul_pos e.hs11 hrad_pos
  obtain ⟨hnx_ratio_inf, hnx_pos0⟩ := exitSlope_nx_ratio_inf e hs11 hbeta hu_pos hu_inf
  have hnx_pos : 0 < nx := hnx_pos0
  have hslope_def : exitSlope e V₀ = -ny / nx := rfl
  have hs_pos : 0 < exitSlope e V₀ := by rw [hslope_def]; exact div_pos hny_neg hnx_pos
  have hbd : e.s22 * x₀ ^ 2 - 2 * e.s12 * x₀ * y₀ + e.s11 * y₀ ^ 2 = e.det := by
    have hdet : e.s22 = e.s12 ^ 2 / e.s11 + e.det / e.s11 := by
      simp only [det]; field_simp [ne_of_gt e.hs11]; ring
    rw [hy₀_eq, hdet]
    have hexp : (e.s12 ^ 2 / e.s11 + e.det / e.s11) * x₀ ^ 2 -
        2 * e.s12 * x₀ * (e.s12 / e.s11 * x₀ - rad) +
        e.s11 * (e.s12 / e.s11 * x₀ - rad) ^ 2 =
        (e.det / e.s11) * x₀ ^ 2 + e.s11 * rad ^ 2 := by
      field_simp [ne_of_gt e.hs11]; ring
    rw [hexp, hrad_sq]
    field_simp [ne_of_gt e.hs11]; ring
  have hQ_eq : suppQ e (exitSlope e V₀) = (e.det / nx) ^ 2 := by
    rw [hslope_def]
    simp only [suppQ]
    field_simp [ne_of_gt hnx_pos]
    have hid : e.s11 * nx ^ 2 + 2 * e.s12 * nx * ny + e.s22 * ny ^ 2 =
        e.det * (e.s22 * x₀ ^ 2 - 2 * e.s12 * x₀ * y₀ + e.s11 * y₀ ^ 2) := by
      simp only [nx, ny, det]; ring
    rw [hbd] at hid
    have hsq : e.det * e.det = e.det ^ 2 := by ring
    linarith [hid, hsq]
  have hsqQ : sqrtU T (suppQ e (exitSlope e V₀)) = e.det / nx := by
    rw [hQ_eq, sqrtU_sq_eq_abs, abs_of_pos (div_pos e.det_pos hnx_pos)]
  have hG_eq : suppG e (exitSlope e V₀) = V₀ - exitSlope e V₀ * exitL e V₀ := by
    rw [suppG, hsqQ, hslope_def]
    have hdot : x₀ * nx + y₀ * ny = e.det := by
      have : x₀ * nx + y₀ * ny = e.s22 * x₀ ^ 2 - 2 * e.s12 * x₀ * y₀ + e.s11 * y₀ ^ 2 := by
        simp only [nx, ny]; ring
      linarith
    have hxV : V₀ = e.cx + x₀ := by simp only [x₀]; ring
    have hyL : exitL e V₀ = e.cy + y₀ := by simp only [y₀]; ring
    rw [hyL, hxV]
    field_simp [ne_of_gt hnx_pos]
    linarith
  have hG'_eq : suppG' e (exitSlope e V₀) = -exitL e V₀ := by
    rw [suppG', hsqQ, hslope_def]
    have hid : -e.s22 * ny - e.s12 * nx = -e.det * y₀ := by
      simp only [nx, ny, det]; ring
    have hyL : exitL e V₀ = e.cy + y₀ := by simp only [y₀]; ring
    rw [hyL]
    field_simp [ne_of_gt hnx_pos, ne_of_gt e.det_pos]
    linarith
  -- Asymptotic ratio `exitSlope e V₀ / (2 * sqrt(u * κ)) - 1 ∈ m_T`
  have hnum_ratio : IsInfinitesimal ((-ny) / ((e.det / a) * (2 * sqrtU T (u * kappaU e))) - 1) := by
    have hpos_L : 0 < (-ny) / ((e.det / a) * (2 * sqrtU T (u * kappaU e))) :=
      div_pos hny_neg (mul_pos (div_pos e.det_pos ha_pos) (mul_pos two_pos (sqrtU_pos T (mul_pos hu_pos (kappaU_pos e)))))
    have hsq_eq : ((-ny) / ((e.det / a) * (2 * sqrtU T (u * kappaU e)))) ^ 2 = 1 - u / (2 * a) := by
      have hκ_eq : kappaU e = a ^ 3 / (2 * e.det) := rfl
      rw [hny_eq, div_pow, mul_pow, mul_pow, mul_pow, hrad_sq, h1sub,
          sqrtU_sq T (le_of_lt (mul_pos hu_pos (kappaU_pos e))), hκ_eq, ← ha_sq]
      have hne1 : a ≠ 0 := ne_of_gt ha_pos
      have hne2 : e.det ≠ 0 := ne_of_gt e.det_pos
      have hne4 : u ≠ 0 := ne_of_gt hu_pos
      field_simp [hne1, hne2, hne4]
    have heq_rt : (-ny) / ((e.det / a) * (2 * sqrtU T (u * kappaU e))) = sqrtU T (1 - u / (2 * a)) := by
      rw [← hsq_eq, sqrtU_sq_eq_abs, abs_of_pos hpos_L]
    rw [heq_rt]
    have h2ainv : IsFinite ((2 * a)⁻¹) := ⟨1, by rw [map_one, abs_of_pos (inv_pos.2 (by linarith)), inv_le_one₀ (by linarith)]; linarith⟩
    have hsub_inf : IsInfinitesimal ((1 - u / (2 * a)) - 1) := by
      have : (1 - u / (2 * a)) - 1 = -(u * (2 * a)⁻¹) := by ring
      rw [this]; exact (hu_inf.mul_finite h2ainv).neg
    have hnn : 0 ≤ 1 - u / (2 * a) := by
      have : u / (2 * a) < 1 / 4 := (div_lt_iff₀ (by linarith)).2 (by linarith)
      linarith
    exact isInfinitesimal_sqrtU_sub_one hnn hsub_inf
  have hslope_ratio : IsInfinitesimal (exitSlope e V₀ / (2 * sqrtU T (u * kappaU e)) - 1) := by
    have heq : exitSlope e V₀ / (2 * sqrtU T (u * kappaU e)) =
        ((-ny) / ((e.det / a) * (2 * sqrtU T (u * kappaU e)))) / (nx / (e.det / a)) := by
      rw [hslope_def]
      have hne_s : 2 * sqrtU T (u * kappaU e) ≠ 0 :=
        ne_of_gt (mul_pos two_pos (sqrtU_pos T (mul_pos hu_pos (kappaU_pos e))))
      field_simp [ne_of_gt hnx_pos, ne_of_gt e.det_pos, ne_of_gt ha_pos, hne_s]
    rw [heq]
    exact isInfinitesimal_div_sub_one hnum_ratio hnx_ratio_inf
  have hslope_lo : IsLittleO (exitSlope e V₀) (sqrtU T (kappaU e)) := by
    refine ⟨ne_of_gt (sqrtU_pos T (kappaU_pos e)), ?_⟩
    have hrew : exitSlope e V₀ / sqrtU T (kappaU e) =
        (exitSlope e V₀ / (2 * sqrtU T (u * kappaU e))) * (2 * sqrtU T u) := by
      rw [sqrtU_mul T (le_of_lt hu_pos)]
      have h1 : sqrtU T u ≠ 0 := ne_of_gt (sqrtU_pos T hu_pos)
      have h2 : sqrtU T (kappaU e) ≠ 0 := ne_of_gt (sqrtU_pos T (kappaU_pos e))
      field_simp [h1, h2]
    rw [hrew]
    have hfin1 : IsFinite (exitSlope e V₀ / (2 * sqrtU T (u * kappaU e))) :=
      isInfinitesimal_of_div_sub_one_mul hslope_ratio
    have h2fin : IsFinite (2 : T.carrier) := ⟨2, by rw [map_ofNat, abs_of_pos two_pos]⟩
    have hsqu_inf : IsInfinitesimal (sqrtU T u) := by
      intro ε hε
      have hε2 := hu_inf (ε ^ 2) (sq_pos_of_pos hε)
      rw [abs_of_pos hu_pos] at hε2
      have hsq : (sqrtU T u) ^ 2 ≤ (ofReal T ε) ^ 2 := by
        rw [sqrtU_sq T (le_of_lt hu_pos), ← map_pow]; exact hε2
      have hrt := sqrtU_le_sqrtU T hsq
      have hεpos : 0 < ofReal T ε := by simpa [map_zero] using (ofReal_lt_iff T).2 hε
      rwa [sqrtU_sq_eq_abs, sqrtU_sq_eq_abs, abs_of_pos hεpos] at hrt
    exact hfin1.mul_infinitesimal (h2fin.mul_infinitesimal hsqu_inf)
  exact ⟨hs_pos, hG_eq, hG'_eq, hslope_ratio, hslope_lo⟩

/-- Vertical reflection `(X, Y) ↦ (X, -Y)`. -/
def reflectY {T : UltraTree} (e : ShapeEllipseU T) : ShapeEllipseU T :=
  e.affineMap 1 0 0 (-1) 0 0 (by norm_num)

lemma reflectY_fields {T : UltraTree} (e : ShapeEllipseU T) :
    (reflectY e).cx = e.cx ∧ (reflectY e).cy = -e.cy ∧
    (reflectY e).s11 = e.s11 ∧ (reflectY e).s12 = -e.s12 ∧ (reflectY e).s22 = e.s22 ∧
    (reflectY e).det = e.det ∧ (reflectY e).area = e.area := by
  have hd : (reflectY e).det = e.det := by
    rw [reflectY, affineMap_det]; ring
  have ha : (reflectY e).area = e.area := by
    simp only [area, hd]
  refine ⟨?_, ?_, ?_, ?_, ?_, hd, ha⟩ <;> simp only [reflectY, affineMap] <;> ring

lemma reflectY_suppG {T : UltraTree} (e : ShapeEllipseU T) (s : T.carrier) :
    suppG (reflectY e) s = suppG e (-s) := by
  obtain ⟨hcx, hcy, hs11, hs12, hs22, _, _⟩ := reflectY_fields e
  simp only [suppG, suppQ, hcx, hcy, hs11, hs12, hs22]
  have h1 : e.s11 - 2 * -e.s12 * s + e.s22 * s ^ 2 = e.s11 - 2 * e.s12 * -s + e.s22 * (-s) ^ 2 := by ring
  rw [h1]; ring

lemma reflectY_rightV {T : UltraTree} (e : ShapeEllipseU T) :
    rightV (reflectY e) = rightV e := by
  obtain ⟨hcx, _, hs11, _, _, _, _⟩ := reflectY_fields e
  simp [rightV, hcx, hs11]

lemma reflectY_kappaU {T : UltraTree} (e : ShapeEllipseU T) :
    kappaU (reflectY e) = kappaU e := by
  obtain ⟨_, _, hs11, _, _, hd, _⟩ := reflectY_fields e
  simp [kappaU, hs11, hd]

lemma reflectY_subset_iff {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) :
    (reflectY e₁).toSet ⊆ (reflectY e₂).toSet ↔ e₁.toSet ⊆ e₂.toSet :=
  affineMap_subset_iff e₁ e₂ 1 0 0 (-1) 0 0 (by norm_num)

/-- Unit-Jacobian horizontal shear `(X, Y) ↦ (X - m Y, Y)`. -/
def shearX {T : UltraTree} (e : ShapeEllipseU T) (m : T.carrier) : ShapeEllipseU T :=
  e.affineMap 1 (-m) 0 1 0 0 (by norm_num)

lemma shearX_fields {T : UltraTree} (e : ShapeEllipseU T) (m : T.carrier) :
    (shearX e m).cx = e.cx - m * e.cy ∧ (shearX e m).cy = e.cy ∧
    (shearX e m).s11 = suppQ e m ∧ (shearX e m).s12 = e.s12 - m * e.s22 ∧
    (shearX e m).s22 = e.s22 ∧ (shearX e m).det = e.det ∧ (shearX e m).area = e.area := by
  have hd : (shearX e m).det = e.det := by
    rw [shearX, affineMap_det]; ring
  have ha : (shearX e m).area = e.area := by
    simp only [area, hd]
  refine ⟨?_, ?_, ?_, ?_, ?_, hd, ha⟩ <;> simp only [shearX, affineMap, suppQ] <;> ring

lemma shearX_suppQ {T : UltraTree} (e : ShapeEllipseU T) (m s : T.carrier) :
    suppQ (shearX e m) s = suppQ e (s + m) := by
  obtain ⟨_, _, hs11, hs12, hs22, _, _⟩ := shearX_fields e m
  simp only [suppQ, hs11, hs12, hs22]; ring

lemma shearX_suppG {T : UltraTree} (e : ShapeEllipseU T) (m s : T.carrier) :
    suppG (shearX e m) s = suppG e (s + m) := by
  obtain ⟨hcx, hcy, _, _, _, _, _⟩ := shearX_fields e m
  simp only [suppG, shearX_suppQ, hcx, hcy]; ring

lemma shearX_suppG' {T : UltraTree} (e : ShapeEllipseU T) (m s : T.carrier) :
    suppG' (shearX e m) s = suppG' e (s + m) := by
  obtain ⟨_, hcy, _, hs12, hs22, _, _⟩ := shearX_fields e m
  simp only [suppG', shearX_suppQ, hcy, hs12, hs22]
  have h1 : e.s22 * s - (e.s12 - m * e.s22) = e.s22 * (s + m) - e.s12 := by ring
  rw [h1]

lemma shearX_subset_iff {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (m : T.carrier) :
    (shearX e₁ m).toSet ⊆ (shearX e₂ m).toSet ↔ e₁.toSet ⊆ e₂.toSet :=
  affineMap_subset_iff e₁ e₂ 1 (-m) 0 1 0 0 (by norm_num)

/-! ### Part 2: `FullDiamFamily` Abstraction & Support-Quadratic Bounds `(eq:w2_up)` / `(eq:w2_lo)` -/

/-- Abstract 3D full-diameter family preserved by both vertical reflection `reflectY` and
unit-Jacobian shear `shearX` (eliminating all duplication between Steps 1–2 and Step 3). -/
structure FullDiamFamily (T : UltraTree) (M : ℕ) (E : (Fin 3 → Fin M) → ShapeEllipseU T) : Prop where
  hord : ∀ x y : Fin 3 → Fin M, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet
  hArea_inf : ∀ x, IsInfinitesimal (E x).area
  hArea_x3 : ∀ x y, x 2 < y 2 → IsLittleO (E x).area (E y).area
  hArea_x2 : ∀ x y, x 2 = y 2 → x 1 < y 1 → IsLittleO (E x).area (E y).area
  hS11 : ∀ x, IsInfinitesimal ((E x).s11 - 1)
  hBeta : ∀ x, IsFinite ((E x).s12 / (E x).s11 * sqrtU T (kappaU (E x)))
  hV_inf : ∀ x y, IsInfinitesimal (rightV (E y) - rightV (E x))
  hSep : ∀ p v : Fin 3 → Fin M, p 2 < v 2 →
    ((v 0 < p 0 ∧ p 1 ≤ v 1) ∨ (v 1 < p 1 ∧ p 0 ≤ v 0)) →
    rightV (E p) ≤ rightV (E v) →
    ∃ s : T.carrier, IsLittleO s (sqrtU T (kappaU (E v))) ∧ suppG (E v) s < suppG (E p) s

namespace FullDiamFamily

lemma restrict {T : UltraTree} {M N : ℕ} {E : (Fin 3 → Fin M) → ShapeEllipseU T}
    (hF : FullDiamFamily T M E) (ι : Fin 3 → Fin N → Fin M)
    (hι : ∀ i, StrictMono (ι i)) :
    FullDiamFamily T N (fun x => E (fun i => ι i (x i))) where
  hord := fun x y => by
    rw [← hF.hord]
    constructor
    · intro h i; exact (hι i).monotone (h i)
    · intro h i; exact (hι i).le_iff_le.1 (h i)
  hArea_inf := fun x => hF.hArea_inf _
  hArea_x3 := fun x y h => hF.hArea_x3 _ _ (hι 2 h)
  hArea_x2 := fun x y h2 h1 => hF.hArea_x2 _ _ (by simp [h2]) (hι 1 h1)
  hS11 := fun x => hF.hS11 _
  hBeta := fun x => hF.hBeta _
  hV_inf := fun x y => hF.hV_inf _ _
  hSep := fun p v h2 hlow hV => hF.hSep _ _ (hι 2 h2)
    (hlow.imp (fun h => ⟨hι 0 h.1, (hι 1).monotone h.2⟩)
      (fun h => ⟨hι 1 h.1, (hι 0).monotone h.2⟩)) hV

lemma reflect {T : UltraTree} {M : ℕ} {E : (Fin 3 → Fin M) → ShapeEllipseU T}
    (hF : FullDiamFamily T M E) :
    FullDiamFamily T M (fun x => reflectY (E x)) where
  hord := fun x y => by rw [reflectY_subset_iff]; exact hF.hord x y
  hArea_inf := fun x => by rw [(reflectY_fields (E x)).2.2.2.2.2.2]; exact hF.hArea_inf x
  hArea_x3 := fun x y h => by
    rw [(reflectY_fields (E x)).2.2.2.2.2.2, (reflectY_fields (E y)).2.2.2.2.2.2]
    exact hF.hArea_x3 x y h
  hArea_x2 := fun x y h2 h1 => by
    rw [(reflectY_fields (E x)).2.2.2.2.2.2, (reflectY_fields (E y)).2.2.2.2.2.2]
    exact hF.hArea_x2 x y h2 h1
  hS11 := fun x => by rw [(reflectY_fields (E x)).2.2.1]; exact hF.hS11 x
  hBeta := fun x => by
    obtain ⟨_, _, hs11, hs12, _, _, _⟩ := reflectY_fields (E x)
    rw [hs11, hs12, reflectY_kappaU, neg_div, neg_mul]
    exact (hF.hBeta x).neg
  hV_inf := fun x y => by rw [reflectY_rightV, reflectY_rightV]; exact hF.hV_inf x y
  hSep := fun p v h2 hlow hV => by
    rw [reflectY_rightV, reflectY_rightV] at hV
    obtain ⟨s, hs, hlt⟩ := hF.hSep p v h2 hlow hV
    refine ⟨-s, ?_, ?_⟩
    · rw [reflectY_kappaU]
      exact ⟨hs.1, by rw [neg_div]; exact hs.2.neg⟩
    · simpa [reflectY_suppG] using hlt

/-- `kappaU (E y) ≪ kappaU (E x)` whenever `Area(E x) ≪ Area(E y)`. -/
lemma kappa_littleO_of_area {T : UltraTree} {M : ℕ} {E : (Fin 3 → Fin M) → ShapeEllipseU T}
    (hF : FullDiamFamily T M E) {x y : Fin 3 → Fin M}
    (hA : IsLittleO (E x).area (E y).area) :
    IsLittleO (kappaU (E y)) (kappaU (E x)) := by
  refine ⟨ne_of_gt (kappaU_pos (E x)), ?_⟩
  have hpi : 0 < piU T := piU_pos T
  have hdet_eq : ∀ e : ShapeEllipseU T, e.det = (e.area / piU T) ^ 2 := fun e => by
    rw [area, mul_div_cancel_left₀ _ (ne_of_gt hpi), sqrtU_sq T (le_of_lt e.det_pos)]
  have hratio : kappaU (E y) / kappaU (E x) =
      (sqrtU T (E y).s11 / sqrtU T (E x).s11) ^ 3 * ((E x).area / (E y).area) ^ 2 := by
    simp only [kappaU, hdet_eq]
    have hne1 : sqrtU T (E x).s11 ≠ 0 := ne_of_gt (sqrtU_pos T (E x).hs11)
    have hne2 : (E x).area ≠ 0 := ne_of_gt (E x).area_pos
    have hne3 : (E y).area ≠ 0 := ne_of_gt (E y).area_pos
    field_simp [hne1, hne2, hne3, ne_of_gt hpi]
  rw [hratio]
  have h1 : IsFinite (sqrtU T (E y).s11 / sqrtU T (E x).s11) :=
    isInfinitesimal_of_div_sub_one_mul
      (isInfinitesimal_div_sub_one
        (isInfinitesimal_sqrtU_sub_one (le_of_lt (E y).hs11) (hF.hS11 y))
        (isInfinitesimal_sqrtU_sub_one (le_of_lt (E x).hs11) (hF.hS11 x)))
  have hcub : IsFinite ((sqrtU T (E y).s11 / sqrtU T (E x).s11) ^ 3) := by
    simpa [pow_succ, pow_zero] using (h1.mul h1).mul h1
  have hsq : IsInfinitesimal (((E x).area / (E y).area) ^ 2) := by
    simpa [sq] using hA.2.isFinite.mul_infinitesimal hA.2
  exact hcub.mul_infinitesimal hsq

lemma kappa_x3 {T : UltraTree} {M : ℕ} {E : (Fin 3 → Fin M) → ShapeEllipseU T}
    (hF : FullDiamFamily T M E) {x y : Fin 3 → Fin M} (h : x 2 < y 2) :
    IsLittleO (kappaU (E y)) (kappaU (E x)) :=
  hF.kappa_littleO_of_area (hF.hArea_x3 x y h)

lemma kappa_x2 {T : UltraTree} {M : ℕ} {E : (Fin 3 → Fin M) → ShapeEllipseU T}
    (hF : FullDiamFamily T M E) {x y : Fin 3 → Fin M} (h2 : x 2 = y 2) (h1 : x 1 < y 1) :
    IsLittleO (kappaU (E y)) (kappaU (E x)) :=
  hF.kappa_littleO_of_area (hF.hArea_x2 x y h2 h1)

lemma kappa_ge_half_of_le {T : UltraTree} {M : ℕ} {E : (Fin 3 → Fin M) → ShapeEllipseU T}
    (hF : FullDiamFamily T M E) {x y : Fin 3 → Fin M} (hxy : x ≤ y) :
    (1 / 2 : T.carrier) * kappaU (E y) ≤ kappaU (E x) := by
  have hsub : (E x).toSet ⊆ (E y).toSet := (hF.hord x y).1 hxy
  have hAle : (E x).area ≤ (E y).area := subset_area_le hsub
  have hdet : (E x).det ≤ (E y).det := by
    have hpi : 0 < piU T := piU_pos T
    have hsq1 := sqrtU_sq T (le_of_lt (E x).det_pos)
    have hsq2 := sqrtU_sq T (le_of_lt (E y).det_pos)
    have hrt : sqrtU T (E x).det ≤ sqrtU T (E y).det := by
      simp only [area] at hAle; exact le_of_mul_le_mul_left hAle hpi
    nlinarith [sqrtU_nonneg T (E x).det, sqrtU_nonneg T (E y).det]
  have hratio_inf : IsInfinitesimal ((sqrtU T (E y).s11 / sqrtU T (E x).s11) ^ 3 - 1) := by
    have h1 := isInfinitesimal_div_sub_one
      (isInfinitesimal_sqrtU_sub_one (le_of_lt (E y).hs11) (hF.hS11 y))
      (isInfinitesimal_sqrtU_sub_one (le_of_lt (E x).hs11) (hF.hS11 x))
    have h2 := isInfinitesimal_mul_sub_one h1 h1
    have h3 := isInfinitesimal_mul_sub_one h2 h1
    simpa [pow_succ, pow_zero] using h3
  have hle2 : (sqrtU T (E y).s11 / sqrtU T (E x).s11) ^ 3 ≤ 2 := by
    have h := hratio_inf 1 one_pos
    rw [abs_le, map_one] at h; linarith
  have hne : 0 < (sqrtU T (E x).s11) ^ 3 := pow_pos (sqrtU_pos T (E x).hs11) 3
  have hcub : (sqrtU T (E y).s11) ^ 3 ≤ 2 * (sqrtU T (E x).s11) ^ 3 := by
    rw [div_pow, div_le_iff₀ hne] at hle2; exact hle2
  simp only [kappaU]
  have h1 : (sqrtU T (E y).s11) ^ 3 / (2 * (E y).det) ≤ (sqrtU T (E y).s11) ^ 3 / (2 * (E x).det) :=
    div_le_div_of_nonneg_left (le_of_lt (pow_pos (sqrtU_pos T (E y).hs11) 3))
      (mul_pos two_pos (E x).det_pos) (by linarith)
  have h2 : (1 / 2 : T.carrier) * ((sqrtU T (E y).s11) ^ 3 / (2 * (E x).det)) ≤
      (sqrtU T (E x).s11) ^ 3 / (2 * (E x).det) := by
    have : (1 / 2 : T.carrier) * ((sqrtU T (E y).s11) ^ 3 / (2 * (E x).det)) =
        ((1 / 2 : T.carrier) * (sqrtU T (E y).s11) ^ 3) / (2 * (E x).det) := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt (mul_pos two_pos (E x).det_pos))
  linarith

lemma kappa_littleO_of_le_right {T : UltraTree} {M : ℕ} {E : (Fin 3 → Fin M) → ShapeEllipseU T}
    (hF : FullDiamFamily T M E) {x r s : Fin 3 → Fin M}
    (hxr : x ≤ r) (hrs : IsLittleO (kappaU (E s)) (kappaU (E r))) :
    IsLittleO (kappaU (E s)) (kappaU (E x)) := by
  have hhalf := hF.kappa_ge_half_of_le hxr
  refine ⟨ne_of_gt (kappaU_pos (E x)), ?_⟩
  have hle : |kappaU (E s) / kappaU (E x)| ≤ 2 * |kappaU (E s) / kappaU (E r)| := by
    rw [abs_of_pos (div_pos (kappaU_pos _) (kappaU_pos _)),
        abs_of_pos (div_pos (kappaU_pos _) (kappaU_pos _))]
    rw [div_le_iff₀ (kappaU_pos (E x))]
    have : 2 * (kappaU (E s) / kappaU (E r)) * kappaU (E x) =
        kappaU (E s) * (2 * kappaU (E x) / kappaU (E r)) := by ring
    rw [this]
    have hge1 : (1 : T.carrier) ≤ 2 * kappaU (E x) / kappaU (E r) := by
      rw [one_le_div (kappaU_pos (E r))]; linarith
    have := mul_le_mul_of_nonneg_left hge1 (le_of_lt (kappaU_pos (E s)))
    linarith
  have h2fin : IsFinite (2 : T.carrier) := ⟨2, by rw [map_ofNat, abs_of_pos two_pos]⟩
  have h2inf := h2fin.mul_infinitesimal hrs.2
  have habs_eq : |2 * (kappaU (E s) / kappaU (E r))| = 2 * |kappaU (E s) / kappaU (E r)| := by
    rw [abs_mul, abs_of_pos two_pos]
  exact IsInfinitesimal.of_abs_le (by rw [habs_eq]; exact hle) h2inf

/-- **Support-Quadratic Upper Bound `(eq:w2_up)`**: for `x ≤ y` and any real `ε > 0`,
`|Y_*(y) - Y_*(x)| ≤ (1 + ε) sqrt((V(y) - V(x)) / κ(y))`. -/
lemma w2_upper_bound {T : UltraTree} {M : ℕ} {E : (Fin 3 → Fin M) → ShapeEllipseU T}
    (hF : FullDiamFamily T M E) {x y : Fin 3 → Fin M} (hxy : x ≤ y)
    {ε : ℝ} (hε : 0 < ε) :
    |rightY (E y) - rightY (E x)| ≤
      (1 + ofReal T ε) * sqrtU T ((rightV (E y) - rightV (E x)) / kappaU (E y)) := by
  set dV := rightV (E y) - rightV (E x)
  set dY := rightY (E y) - rightY (E x)
  have hsub : (E x).toSet ⊆ (E y).toSet := (hF.hord x y).1 hxy
  have hdV_nn : 0 ≤ dV := sub_nonneg.2 (rightV_mono hsub)
  have hκy : 0 < kappaU (E y) := kappaU_pos (E y)
  have hκx : 0 < kappaU (E x) := kappaU_pos (E x)
  by_cases hdV0 : dV = 0
  · -- When `V(y) = V(x)`, `g_x(s) ≤ g_y(s)` near `0` forces `Y_*(y) = Y_*(x)`!
    have hVeq : rightV (E y) = rightV (E x) := sub_eq_zero.1 hdV0
    have hdY0 : dY = 0 := by
      by_contra hne
      have hmin_pos : 0 < min (1 : T.carrier) (kappaU (E y) * |dY| / 2) :=
        lt_min one_pos (div_pos (mul_pos hκy (abs_pos.2 hne)) two_pos)
      set t := min (1 : T.carrier) (kappaU (E y) * |dY| / 2)
      set s := if 0 < dY then t else -t
      have hs_abs : |s| = t := by
        simp only [s]; split_ifs
        · exact abs_of_pos hmin_pos
        · rw [abs_neg, abs_of_pos hmin_pos]
      have hdYs : dY * s = |dY| * t := by
        simp only [s]; split_ifs with h
        · rw [abs_of_pos h]
        · push Not at h
          have hlt : dY < 0 := lt_of_le_of_ne h hne
          rw [abs_of_neg hlt]; ring
      have hκ_inf : IsInfinite (kappaU (E y)) := by
        intro R
        have hpi : 0 < piU T := piU_pos T
        have ha_ge : (1 / 2 : T.carrier) ≤ sqrtU T (E y).s11 := by
          have h := isInfinitesimal_sqrtU_sub_one (le_of_lt (E y).hs11) (hF.hS11 y) (1 / 2) (by norm_num)
          rw [abs_le] at h
          have h2 : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
            rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
          rw [h2] at h; linarith
        have hdet_eq : (E y).det = ((E y).area / piU T) ^ 2 := by
          rw [area, mul_div_cancel_left₀ _ (ne_of_gt hpi), sqrtU_sq T (le_of_lt (E y).det_pos)]
        have hA := hF.hArea_inf y
        set M₀ := max R 1
        have hM₀ : 0 < M₀ := lt_of_lt_of_le one_pos (le_max_right R 1)
        have hδ : 0 < Real.pi / Real.sqrt (32 * M₀) := by positivity
        have hAb := hA (Real.pi / Real.sqrt (32 * M₀)) hδ
        rw [abs_of_pos (E y).area_pos] at hAb
        have hAb_sq : ((E y).area) ^ 2 ≤ (ofReal T (Real.pi / Real.sqrt (32 * M₀))) ^ 2 := by
          nlinarith [(E y).area_pos]
        have hrhs : (ofReal T (Real.pi / Real.sqrt (32 * M₀))) ^ 2 = (piU T) ^ 2 / (32 * ofReal T M₀) := by
          rw [← map_pow, div_pow, Real.sq_sqrt (by positivity), map_div₀, map_pow, map_mul, map_ofNat]
          rfl
        rw [hrhs] at hAb_sq
        have hdet_le : (E y).det ≤ 1 / (32 * ofReal T M₀) := by
          rw [hdet_eq, div_pow]
          have hM₀T : 0 < ofReal T M₀ := by simpa [map_zero] using (ofReal_lt_iff T).2 hM₀
          rw [div_le_div_iff₀ (pow_pos hpi 2) (by positivity)]
          have hm := mul_le_mul_of_nonneg_left hAb_sq (by positivity : (0 : T.carrier) ≤ 32 * ofReal T M₀)
          have hcancel : 32 * ofReal T M₀ * ((piU T) ^ 2 / (32 * ofReal T M₀)) = (piU T) ^ 2 := by
            field_simp [ne_of_gt hM₀T]
          linarith
        have hκ_ge : 2 * ofReal T M₀ ≤ kappaU (E y) := by
          simp only [kappaU]
          have hM₀T : 0 < ofReal T M₀ := by simpa [map_zero] using (ofReal_lt_iff T).2 hM₀
          have hcub : (1 / 8 : T.carrier) ≤ (sqrtU T (E y).s11) ^ 3 := by
            have : (1 / 2 : T.carrier) ^ 3 ≤ (sqrtU T (E y).s11) ^ 3 := pow_le_pow_left₀ (by norm_num) ha_ge 3
            linarith [show (1 / 2 : T.carrier) ^ 3 = 1 / 8 by norm_num]
          rw [le_div_iff₀ (mul_pos two_pos (E y).det_pos)]
          have h1 : 2 * ofReal T M₀ * (2 * (E y).det) ≤ 2 * ofReal T M₀ * (2 * (1 / (32 * ofReal T M₀))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdet_le two_pos.le) (by positivity)
          have h2 : 2 * ofReal T M₀ * (2 * (1 / (32 * ofReal T M₀))) = 1 / 8 := by
            field_simp [ne_of_gt hM₀T]; ring
          linarith
        rw [abs_of_pos hκy]
        have hR : ofReal T R ≤ ofReal T M₀ := (ofReal_le_iff T).2 (le_max_left R 1)
        have hM₀T : 0 < ofReal T M₀ := by simpa [map_zero] using (ofReal_lt_iff T).2 hM₀
        linarith
      have hs_lo : IsLittleO s (sqrtU T (kappaU (E y))) := by
        refine ⟨ne_of_gt (sqrtU_pos T hκy), ?_⟩
        intro ε' hε'
        have hbig := hκ_inf (1 / ε' ^ 2)
        rw [abs_of_pos hκy] at hbig
        have ht1 : t ≤ 1 := min_le_left _ _
        rw [abs_div, hs_abs, abs_of_pos (sqrtU_pos T hκy), div_le_iff₀ (sqrtU_pos T hκy)]
        have hsq : (1 : T.carrier) ^ 2 ≤ (ofReal T ε' * sqrtU T (kappaU (E y))) ^ 2 := by
          rw [mul_pow, sqrtU_sq T (le_of_lt hκy), one_pow]
          have hεT : 0 < ofReal T ε' := by simpa [map_zero] using (ofReal_lt_iff T).2 hε'
          have hdiv : (ofReal T ε') ^ 2 * ofReal T (1 / ε' ^ 2) = 1 := by
            rw [← map_pow, ← map_mul, mul_one_div_cancel (ne_of_gt (sq_pos_of_pos hε')), map_one]
          nlinarith [sq_pos_of_pos hεT]
        have h1le : (1 : T.carrier) ≤ ofReal T ε' * sqrtU T (kappaU (E y)) := by
          have hεT : 0 < ofReal T ε' := by simpa [map_zero] using (ofReal_lt_iff T).2 hε'
          nlinarith [mul_pos hεT (sqrtU_pos T hκy)]
        linarith
      have h0_lo : IsLittleO (0 : T.carrier) (sqrtU T (kappaU (E y))) :=
        ⟨ne_of_gt (sqrtU_pos T hκy), by simp [isInfinitesimal_zero]⟩
      have hty := (suppG_taylor_bounds (E y) (hF.hS11 y) (hF.hBeta y) h0_lo hs_lo (ε := 1) one_pos).2
      have hcx := suppG_convex (E x) 0 s
      have hle := suppG_mono hsub s
      rw [suppG_zero, suppG'_zero, sub_zero] at hty hcx
      rw [map_one] at hty
      have hsub_ineq : dY * s ≤ (1 + 1) * s ^ 2 / (4 * kappaU (E y)) := by
        simp only [dY]; linarith
      have hs_sq : s ^ 2 = t ^ 2 := by rw [← sq_abs, hs_abs]
      rw [hdYs, hs_sq] at hsub_ineq
      have ht2 : t ≤ kappaU (E y) * |dY| / 2 := min_le_right _ _
      have hbound : (1 + 1) * t ^ 2 / (4 * kappaU (E y)) ≤ |dY| * t / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 + 1) * t ^ 2 * 4 = 8 * t * t := by ring
        rw [this]
        have hm := mul_le_mul_of_nonneg_left ht2 (by positivity : (0 : T.carrier) ≤ 8 * t)
        linarith
      have hpos_dYt : 0 < |dY| * t := mul_pos (abs_pos.2 hne) hmin_pos
      linarith
    rw [hdV0, zero_div, sqrtU_zero, mul_zero, hdY0, abs_zero]
  -- Now `0 < dV`
  have hdV_pos : 0 < dV := lt_of_le_of_ne hdV_nn (Ne.symm hdV0)
  have hdV_inf : IsInfinitesimal dV := hF.hV_inf x y
  set t := 2 * sqrtU T (dV * kappaU (E y))
  have ht_pos : 0 < t := mul_pos two_pos (sqrtU_pos T (mul_pos hdV_pos hκy))
  set s := if 0 ≤ dY then t else -t
  have hs_sq : s ^ 2 = 4 * dV * kappaU (E y) := by
    have h1 : s ^ 2 = t ^ 2 := by simp only [s]; split_ifs <;> ring
    rw [h1]; simp only [t, mul_pow, sqrtU_sq T (le_of_lt (mul_pos hdV_pos hκy))]; ring
  have hdYs : dY * s = |dY| * t := by
    simp only [s]; split_ifs with h
    · rw [abs_of_nonneg h]
    · push Not at h; rw [abs_of_neg h]; ring
  have hs_lo : IsLittleO s (sqrtU T (kappaU (E y))) := by
    refine ⟨ne_of_gt (sqrtU_pos T hκy), ?_⟩
    have h2 : |s / sqrtU T (kappaU (E y))| = 2 * sqrtU T dV := by
      have habs : |s| = t := by
        simp only [s]; split_ifs
        · exact abs_of_pos ht_pos
        · rw [abs_neg, abs_of_pos ht_pos]
      rw [abs_div, habs, abs_of_pos (sqrtU_pos T hκy)]
      simp only [t, sqrtU_mul T (le_of_lt hdV_pos)]
      field_simp [ne_of_gt (sqrtU_pos T hκy)]
    have hsqdV : IsInfinitesimal (sqrtU T dV) := by
      intro ε' hε'
      have hε2 := hdV_inf (ε' ^ 2) (sq_pos_of_pos hε')
      rw [abs_of_pos hdV_pos] at hε2
      have hsq : (sqrtU T dV) ^ 2 ≤ (ofReal T ε') ^ 2 := by
        rw [sqrtU_sq T (le_of_lt hdV_pos), ← map_pow]; exact hε2
      have hrt := sqrtU_le_sqrtU T hsq
      have hεT : 0 < ofReal T ε' := by simpa [map_zero] using (ofReal_lt_iff T).2 hε'
      rwa [sqrtU_sq_eq_abs, sqrtU_sq_eq_abs, abs_of_pos hεT] at hrt
    have h2fin : IsFinite (2 : T.carrier) := ⟨2, by rw [map_ofNat, abs_of_pos two_pos]⟩
    exact IsInfinitesimal.of_abs_le
      (by rw [h2, abs_of_pos (mul_pos two_pos (sqrtU_pos T hdV_pos))])
      (h2fin.mul_infinitesimal hsqdV)
  have h0_lo : IsLittleO (0 : T.carrier) (sqrtU T (kappaU (E y))) :=
    ⟨ne_of_gt (sqrtU_pos T hκy), by simp [isInfinitesimal_zero]⟩
  have hty := (suppG_taylor_bounds (E y) (hF.hS11 y) (hF.hBeta y) h0_lo hs_lo (ε := 2 * ε) (by positivity)).2
  have hcx := suppG_convex (E x) 0 s
  have hle := suppG_mono hsub s
  rw [suppG_zero, suppG'_zero, sub_zero] at hty hcx
  have hcomb : |dY| * t ≤ dV + (1 + ofReal T (2 * ε)) * s ^ 2 / (4 * kappaU (E y)) := by
    rw [← hdYs]; simp only [dV, dY]; linarith
  rw [hs_sq] at hcomb
  have hsimp : (1 + ofReal T (2 * ε)) * (4 * dV * kappaU (E y)) / (4 * kappaU (E y)) =
      (1 + 2 * ofReal T ε) * dV := by
    rw [map_mul, map_ofNat]
    field_simp [ne_of_gt hκy]
  rw [hsimp] at hcomb
  have hfinal : |dY| * t ≤ (1 + ofReal T ε) * (2 * dV) := by linarith
  have hrhs_eq : (1 + ofReal T ε) * sqrtU T (dV / kappaU (E y)) * t = (1 + ofReal T ε) * (2 * dV) := by
    simp only [t]
    have hmul : sqrtU T (dV / kappaU (E y)) * sqrtU T (dV * kappaU (E y)) = dV := by
      rw [← sqrtU_mul T (div_nonneg (le_of_lt hdV_pos) (le_of_lt hκy))]
      have : dV / kappaU (E y) * (dV * kappaU (E y)) = dV ^ 2 := by
        field_simp [ne_of_gt hκy]
      rw [this, sqrtU_sq_eq_abs, abs_of_pos hdV_pos]
    calc (1 + ofReal T ε) * sqrtU T (dV / kappaU (E y)) * (2 * sqrtU T (dV * kappaU (E y)))
        = (1 + ofReal T ε) * (2 * (sqrtU T (dV / kappaU (E y)) * sqrtU T (dV * kappaU (E y)))) := by ring
      _ = (1 + ofReal T ε) * (2 * dV) := by rw [hmul]
  rw [← hrhs_eq] at hfinal
  exact le_of_mul_le_mul_right hfinal ht_pos

/-- **Support-Quadratic Lower Bound `(eq:w2_lo)`**: from a separating slope `s_*` with
`|s_*| ≪ sqrt(κ(v))`, `g_v(s_*) < g_p(s_*)`, `κ(v) ≪ κ(p)`, and `V(p) < V(v)`:
for any real `ε ∈ (0, 1)`, `(1 - ε) sqrt((V(v) - V(p)) / κ(v)) < |Y_*(v) - Y_*(p)|`. -/
lemma w2_lower_bound {T : UltraTree} {M : ℕ} {E : (Fin 3 → Fin M) → ShapeEllipseU T}
    (hF : FullDiamFamily T M E) {p v : Fin 3 → Fin M}
    (hκ : IsLittleO (kappaU (E v)) (kappaU (E p)))
    (hVlt : rightV (E p) < rightV (E v))
    {sStar : T.carrier} (hsStar : IsLittleO sStar (sqrtU T (kappaU (E v))))
    (hsep : suppG (E v) sStar < suppG (E p) sStar)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 - ofReal T ε) * sqrtU T ((rightV (E v) - rightV (E p)) / kappaU (E v)) <
      |rightY (E v) - rightY (E p)| := by
  have hκv : 0 < kappaU (E v) := kappaU_pos (E v)
  have hκp : 0 < kappaU (E p) := kappaU_pos (E p)
  have hdV : 0 < rightV (E v) - rightV (E p) := sub_pos.2 hVlt
  -- `sStar ≪ sqrt(κ(p))` since `κ(v) ≪ κ(p)`
  have hs_p : IsLittleO sStar (sqrtU T (kappaU (E p))) := by
    refine ⟨ne_of_gt (sqrtU_pos T hκp), ?_⟩
    have hrew : sStar / sqrtU T (kappaU (E p)) =
        (sStar / sqrtU T (kappaU (E v))) * sqrtU T (kappaU (E v) / kappaU (E p)) := by
      rw [sqrtU_div T (le_of_lt hκv)]
      field_simp [ne_of_gt (sqrtU_pos T hκv), ne_of_gt (sqrtU_pos T hκp)]
    rw [hrew]
    have hrt_fin : IsFinite (sqrtU T (kappaU (E v) / kappaU (E p))) := by
      have hle1 : kappaU (E v) / kappaU (E p) ≤ 1 := by
        have h := hκ.2 1 one_pos
        rw [abs_of_pos (div_pos hκv hκp), map_one] at h; exact h
      exact ⟨1, by
        rw [map_one, abs_of_pos (sqrtU_pos T (div_pos hκv hκp))]
        have := sqrtU_le_sqrtU T hle1; rwa [sqrtU_one] at this⟩
    exact hsStar.2.mul_finite hrt_fin
  have h0v : IsLittleO (0 : T.carrier) (sqrtU T (kappaU (E v))) :=
    ⟨ne_of_gt (sqrtU_pos T hκv), by simp [isInfinitesimal_zero]⟩
  have h0p : IsLittleO (0 : T.carrier) (sqrtU T (kappaU (E p))) :=
    ⟨ne_of_gt (sqrtU_pos T hκp), by simp [isInfinitesimal_zero]⟩
  set δ : ℝ := ε / 2
  have hδ0 : 0 < δ := half_pos hε0
  have htv := (suppG_taylor_bounds (E v) (hF.hS11 v) (hF.hBeta v) h0v hsStar hδ0).1
  have htp := (suppG_taylor_bounds (E p) (hF.hS11 p) (hF.hBeta p) h0p hs_p (ε := 1) one_pos).2
  rw [suppG_zero, suppG'_zero, sub_zero] at htv htp
  rw [map_one] at htp
  -- Compare `2 * sStar^2 / (4 κ(p))` vs `δ * sStar^2 / (4 κ(v))`
  have hrat : kappaU (E v) / kappaU (E p) ≤ ofReal T (δ / 2) := by
    have h := hκ.2 (δ / 2) (half_pos hδ0)
    rwa [abs_of_pos (div_pos hκv hκp)] at h
  have hp_small : (1 + 1) * sStar ^ 2 / (4 * kappaU (E p)) ≤
      ofReal T δ * sStar ^ 2 / (4 * kappaU (E v)) := by
    have h1 : (2 : T.carrier) * (kappaU (E v) / kappaU (E p)) ≤ ofReal T δ := by
      have h2 : ofReal T δ = 2 * ofReal T (δ / 2) := by
        rw [← map_ofNat (ofReal T) 2, ← map_mul]; congr 1; ring
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg (sq_nonneg sStar) (by positivity : (0 : T.carrier) ≤ 4 * kappaU (E v)))
    have hL : (2 : T.carrier) * (kappaU (E v) / kappaU (E p)) * (sStar ^ 2 / (4 * kappaU (E v))) =
        (1 + 1) * sStar ^ 2 / (4 * kappaU (E p)) := by
      field_simp [ne_of_gt hκv, ne_of_gt hκp]; ring
    have hR : ofReal T δ * (sStar ^ 2 / (4 * kappaU (E v))) = ofReal T δ * sStar ^ 2 / (4 * kappaU (E v)) := by ring
    linarith
  have hquad : (rightV (E v) - rightV (E p)) +
      (1 - ofReal T ε) * sStar ^ 2 / (4 * kappaU (E v)) <
      |rightY (E v) - rightY (E p)| * |sStar| := by
    have h2δ : ofReal T ε = ofReal T δ + ofReal T δ := by
      rw [← map_add]; congr 1; simp only [δ]; ring
    have hprod : (rightY (E v) - rightY (E p)) * sStar ≤ |rightY (E v) - rightY (E p)| * |sStar| := by
      rw [← abs_mul]; exact le_abs_self _
    have hcombine : (rightV (E v) - rightV (E p)) - (rightY (E v) - rightY (E p)) * sStar +
        (1 - ofReal T δ) * sStar ^ 2 / (4 * kappaU (E v)) -
        ofReal T δ * sStar ^ 2 / (4 * kappaU (E v)) < 0 := by linarith
    have hrew : (1 - ofReal T δ) * sStar ^ 2 / (4 * kappaU (E v)) -
        ofReal T δ * sStar ^ 2 / (4 * kappaU (E v)) =
        (1 - ofReal T ε) * sStar ^ 2 / (4 * kappaU (E v)) := by
      rw [h2δ]; ring
    linarith
  -- By AM-GM: `A + B * x^2 ≥ 2 sqrt(A B) x`
  set A := rightV (E v) - rightV (E p)
  set B := (1 - ofReal T ε) / (4 * kappaU (E v))
  have h1ε_pos : 0 < 1 - ofReal T ε := by
    have : ofReal T ε < 1 := by simpa [map_one] using (ofReal_lt_iff T).2 hε1
    linarith
  have hB_pos : 0 < B := div_pos h1ε_pos (by positivity)
  have hamgm : 2 * sqrtU T (A * B) * |sStar| ≤ A + B * sStar ^ 2 := by
    have hsq : 0 ≤ (sqrtU T A - sqrtU T B * |sStar|) ^ 2 := sq_nonneg _
    have hA_sq : (sqrtU T A) ^ 2 = A := sqrtU_sq T (le_of_lt hdV)
    have hB_sq : (sqrtU T B) ^ 2 = B := sqrtU_sq T (le_of_lt hB_pos)
    have hs_sq : |sStar| ^ 2 = sStar ^ 2 := sq_abs sStar
    have hmul : sqrtU T A * sqrtU T B = sqrtU T (A * B) := (sqrtU_mul T (le_of_lt hdV)).symm
    have hprod_eq : sqrtU T A * (sqrtU T B * |sStar|) = sqrtU T (A * B) * |sStar| := by
      rw [← mul_assoc, hmul]
    nlinarith
  have hs_ne : |sStar| ≠ 0 := by
    intro h0
    have hs0 : sStar = 0 := abs_eq_zero.1 h0
    rw [hs0, suppG_zero, suppG_zero] at hsep
    linarith
  have hs_pos : 0 < |sStar| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hs_ne)
  have hstrict : 2 * sqrtU T (A * B) * |sStar| < |rightY (E v) - rightY (E p)| * |sStar| := by
    have hrew : B * sStar ^ 2 = (1 - ofReal T ε) * sStar ^ 2 / (4 * kappaU (E v)) := by simp only [B]; ring
    linarith
  have hdiv : 2 * sqrtU T (A * B) < |rightY (E v) - rightY (E p)| :=
    lt_of_mul_lt_mul_right hstrict (le_of_lt hs_pos)
  -- Since `1 - ε ≤ sqrt(1 - ε)` for `ε ∈ (0, 1)`, `2 sqrt(A B) = sqrt(1 - ε) * sqrt(A / κ(v)) ≥ (1 - ε) * sqrt(A / κ(v))`
  have hlhs_le : (1 - ofReal T ε) * sqrtU T (A / kappaU (E v)) ≤ 2 * sqrtU T (A * B) := by
    have hsq_le : ((1 - ofReal T ε) * sqrtU T (A / kappaU (E v))) ^ 2 ≤ (2 * sqrtU T (A * B)) ^ 2 := by
      rw [mul_pow, mul_pow, sqrtU_sq T (div_nonneg (le_of_lt hdV) (le_of_lt hκv)),
          sqrtU_sq T (le_of_lt (mul_pos hdV hB_pos))]
      simp only [B]
      have h1 : (1 - ofReal T ε) ^ 2 ≤ 1 - ofReal T ε := by
        have hεT : 0 < ofReal T ε := by simpa [map_zero] using (ofReal_lt_iff T).2 hε0
        nlinarith
      have h2 : (2 : T.carrier) ^ 2 * (A * ((1 - ofReal T ε) / (4 * kappaU (E v)))) =
          (1 - ofReal T ε) * (A / kappaU (E v)) := by field_simp [ne_of_gt hκv]; ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (div_nonneg (le_of_lt hdV) (le_of_lt hκv))
    nlinarith [mul_nonneg (le_of_lt h1ε_pos) (sqrtU_nonneg T (A / kappaU (E v))),
               mul_nonneg two_pos.le (sqrtU_nonneg T (A * B))]
  linarith

/-! ### Part 3: Step 1 — 4-Point Nuclear Kill of Constant, Comparable, and Shrinking `V` -/

/-- Factor-10 growing predicate along top active axis `jV` on `[M]^3`. -/
def IsFactor10Growing (T : UltraTree) (M : ℕ) (f : (Fin 3 → Fin M) → T.carrier) (jV : Fin 3) : Prop :=
  (∀ x y : Fin 3 → Fin M, x jV < y jV → f x < f y) ∧
  (∀ (x x' : Fin 3 → Fin M) (t : Fin M) (ht1 : t.1 + 1 < M) (ht2 : t.1 + 2 < M),
    10 * (f (Function.update x jV ⟨t.1 + 1, ht1⟩) - f (Function.update x jV t)) ≤
      f (Function.update x' jV ⟨t.1 + 2, ht2⟩) - f (Function.update x' jV ⟨t.1 + 1, ht1⟩))

/-- Helper: `x ≤ y` in `Fin 3 → Fin M` from checking the 3 coordinates `0, 1, 2`. -/
lemma fin3_le_of_coords {M : ℕ} {x y : Fin 3 → Fin M}
    (h0 : x 0 ≤ y 0) (h1 : x 1 ≤ y 1) (h2 : x 2 ≤ y 2) : x ≤ y := by
  intro i; fin_cases i <;> assumption

/-- 4-point nuclear kill from `(eq:w2_up)` and `(eq:w2_lo)`. -/
lemma four_point_kill {T : UltraTree} {M : ℕ} {E : (Fin 3 → Fin M) → ShapeEllipseU T}
    (hF : FullDiamFamily T M E) {p q r v : Fin 3 → Fin M}
    (hpr : p ≤ r) (hqr : q ≤ r) (hqv : q ≤ v)
    (hκ : IsLittleO (kappaU (E v)) (kappaU (E r)))
    (hpv2 : p 2 < v 2)
    (hpv_low : (v 0 < p 0 ∧ p 1 ≤ v 1) ∨ (v 1 < p 1 ∧ p 0 ≤ v 0))
    (hVpos : 0 < rightV (E v) - rightV (E p))
    (hVq : rightV (E v) - rightV (E q) ≤ (1 / 10 : T.carrier) * (rightV (E v) - rightV (E p)))
    (hRq : rightV (E r) - rightV (E q) ≤ (1 / 10 : T.carrier) * (rightV (E v) - rightV (E p)))
    (hRp : rightV (E r) - rightV (E p) ≤ 2 * (rightV (E v) - rightV (E p))) :
    False := by
  have hκv : 0 < kappaU (E v) := kappaU_pos (E v)
  have hκr : 0 < kappaU (E r) := kappaU_pos (E r)
  have hκp : IsLittleO (kappaU (E v)) (kappaU (E p)) := hF.kappa_littleO_of_le_right hpr hκ
  obtain ⟨sStar, hsStar, hsep⟩ := hF.hSep p v hpv2 hpv_low (le_of_lt (sub_pos.1 hVpos))
  have hlo := hF.w2_lower_bound hκp (sub_pos.1 hVpos) hsStar hsep (ε := 1 / 10) (by norm_num) (by norm_num)
  have hup_vq := hF.w2_upper_bound hqv (ε := 1 / 10) (by norm_num)
  have hup_rp := hF.w2_upper_bound hpr (ε := 1 / 10) (by norm_num)
  have hup_rq := hF.w2_upper_bound hqr (ε := 1 / 10) (by norm_num)
  have htri : |rightY (E v) - rightY (E p)| ≤
      |rightY (E v) - rightY (E q)| + |rightY (E r) - rightY (E p)| + |rightY (E r) - rightY (E q)| := by
    have h1 : rightY (E v) - rightY (E p) =
        (rightY (E v) - rightY (E q)) + ((rightY (E r) - rightY (E p)) - (rightY (E r) - rightY (E q))) := by ring
    rw [h1]
    have h2 := abs_add_le (rightY (E v) - rightY (E q)) ((rightY (E r) - rightY (E p)) - (rightY (E r) - rightY (E q)))
    have h3 := abs_sub (rightY (E r) - rightY (E p)) (rightY (E r) - rightY (E q))
    linarith
  set S := sqrtU T ((rightV (E v) - rightV (E p)) / kappaU (E v))
  have hS_pos : 0 < S := sqrtU_pos T (div_pos hVpos hκv)
  have h10 : ofReal T (1 / 10 : ℝ) = (1 / 10 : T.carrier) := by
    rw [show (1 / 10 : ℝ) = ((1 / 10 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
  rw [h10] at hlo hup_vq hup_rp hup_rq
  have ht1 : sqrtU T ((rightV (E v) - rightV (E q)) / kappaU (E v)) ≤ (1 / 3 : T.carrier) * S := by
    have hsq : (rightV (E v) - rightV (E q)) / kappaU (E v) ≤ ((1 / 3 : T.carrier) * S) ^ 2 := by
      rw [mul_pow, sqrtU_sq T (div_nonneg (le_of_lt hVpos) (le_of_lt hκv)), div_le_iff₀ hκv]
      have hrew : (1 / 3 : T.carrier) ^ 2 * ((rightV (E v) - rightV (E p)) / kappaU (E v)) * kappaU (E v) =
          (1 / 9 : T.carrier) * (rightV (E v) - rightV (E p)) := by
        field_simp [ne_of_gt hκv]; ring
      rw [hrew]; linarith
    have hrt := sqrtU_le_sqrtU T hsq
    rwa [sqrtU_sq_eq_abs, abs_of_pos (mul_pos (by norm_num) hS_pos)] at hrt
  have hκrat : kappaU (E v) / kappaU (E r) ≤ (1 / 10000 : T.carrier) := by
    have h := hκ.2 (1 / 10000) (by norm_num)
    rw [abs_of_pos (div_pos hκv hκr)] at h
    have h4 : ofReal T (1 / 10000 : ℝ) = (1 / 10000 : T.carrier) := by
      rw [show (1 / 10000 : ℝ) = ((1 / 10000 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rwa [h4] at h
  have hbound_r : ∀ d : T.carrier, d ≤ 2 * (rightV (E v) - rightV (E p)) →
      sqrtU T (d / kappaU (E r)) ≤ (1 / 50 : T.carrier) * S := fun d hd => by
    have hsq : d / kappaU (E r) ≤ ((1 / 50 : T.carrier) * S) ^ 2 := by
      rw [mul_pow, sqrtU_sq T (div_nonneg (le_of_lt hVpos) (le_of_lt hκv))]
      have h1 : d / kappaU (E r) = (d / kappaU (E v)) * (kappaU (E v) / kappaU (E r)) := by
        field_simp [ne_of_gt hκv, ne_of_gt hκr]
      rw [h1]
      have h2 : d / kappaU (E v) ≤ 2 * ((rightV (E v) - rightV (E p)) / kappaU (E v)) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hd (le_of_lt hκv)
      have h3 : d / kappaU (E v) * (kappaU (E v) / kappaU (E r)) ≤
          (2 * ((rightV (E v) - rightV (E p)) / kappaU (E v))) * (1 / 10000 : T.carrier) := by
        by_cases hd0 : 0 ≤ d
        · exact mul_le_mul h2 hκrat (le_of_lt (div_pos hκv hκr)) (by positivity)
        · push Not at hd0
          have hneg : d / kappaU (E v) * (kappaU (E v) / kappaU (E r)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (le_of_lt hd0) (le_of_lt hκv))
              (le_of_lt (div_pos hκv hκr))
          have hpos' : 0 ≤ (2 * ((rightV (E v) - rightV (E p)) / kappaU (E v))) * (1 / 10000 : T.carrier) :=
            mul_nonneg (mul_nonneg two_pos.le (div_nonneg (le_of_lt hVpos) (le_of_lt hκv))) (by norm_num)
          linarith
      have hpos' : 0 < (rightV (E v) - rightV (E p)) / kappaU (E v) := div_pos hVpos hκv
      nlinarith
    have hrt := sqrtU_le_sqrtU T hsq
    rwa [sqrtU_sq_eq_abs, abs_of_pos (mul_pos (by norm_num) hS_pos)] at hrt
  have ht2 := hbound_r (rightV (E r) - rightV (E p)) hRp
  have ht3 := hbound_r (rightV (E r) - rightV (E q)) (by linarith)
  nlinarith

/-- Helper: kill constant `rightV` on `[M₂]^3` (`M₂ ≥ 2`). -/
lemma kill_const_rightV {T : UltraTree} {M₂ : ℕ} (hM₂ : 2 ≤ M₂)
    {E : (Fin 3 → Fin M₂) → ShapeEllipseU T} (hF : FullDiamFamily T M₂ E)
    (hconst : ∀ x y : Fin 3 → Fin M₂, rightV (E x) = rightV (E y)) : False := by
  let m₀ : Fin 3 → Fin M₂ := ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
  let p : Fin 3 → Fin M₂ := ![⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
  let v : Fin 3 → Fin M₂ := ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩]
  have hmp : m₀ ≤ p := fin3_le_of_coords (by simp [m₀, p]) (by simp [m₀, p]) (by simp [m₀, p])
  have hmv : m₀ ≤ v := fin3_le_of_coords (by simp [m₀, v]) (by simp [m₀, v]) (by simp [m₀, v])
  have hYp : rightY (E p) = rightY (E m₀) := by
    have h := hF.w2_upper_bound hmp one_pos
    rw [hconst p m₀, sub_self, zero_div, sqrtU_zero, mul_zero] at h
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
  have hYv : rightY (E v) = rightY (E m₀) := by
    have h := hF.w2_upper_bound hmv one_pos
    rw [hconst v m₀, sub_self, zero_div, sqrtU_zero, mul_zero] at h
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
  have hpv2 : p 2 < v 2 := by simp [p, v]
  have hpv_low : (v 0 < p 0 ∧ p 1 ≤ v 1) ∨ (v 1 < p 1 ∧ p 0 ≤ v 0) :=
    Or.inl ⟨by simp [p, v], by simp [p, v]⟩
  obtain ⟨sStar, hsStar, hsep⟩ := hF.hSep p v hpv2 hpv_low (le_of_eq (hconst p v))
  have hκ : IsLittleO (kappaU (E v)) (kappaU (E p)) := hF.kappa_x3 hpv2
  have hκv : 0 < kappaU (E v) := kappaU_pos (E v)
  have hκp : 0 < kappaU (E p) := kappaU_pos (E p)
  have hs_p : IsLittleO sStar (sqrtU T (kappaU (E p))) := by
    refine ⟨ne_of_gt (sqrtU_pos T hκp), ?_⟩
    have hrew : sStar / sqrtU T (kappaU (E p)) =
        (sStar / sqrtU T (kappaU (E v))) * sqrtU T (kappaU (E v) / kappaU (E p)) := by
      rw [sqrtU_div T (le_of_lt hκv)]
      field_simp [ne_of_gt (sqrtU_pos T hκv), ne_of_gt (sqrtU_pos T hκp)]
    rw [hrew]
    have hle1 : kappaU (E v) / kappaU (E p) ≤ 1 := by
      have h := hκ.2 1 one_pos; rwa [abs_of_pos (div_pos hκv hκp), map_one] at h
    have hrt_fin : IsFinite (sqrtU T (kappaU (E v) / kappaU (E p))) :=
      ⟨1, by rw [map_one, abs_of_pos (sqrtU_pos T (div_pos hκv hκp))]; simpa [sqrtU_one] using sqrtU_le_sqrtU T hle1⟩
    exact hsStar.2.mul_finite hrt_fin
  have h0v : IsLittleO (0 : T.carrier) (sqrtU T (kappaU (E v))) :=
    ⟨ne_of_gt (sqrtU_pos T hκv), by simp [isInfinitesimal_zero]⟩
  have h0p : IsLittleO (0 : T.carrier) (sqrtU T (kappaU (E p))) :=
    ⟨ne_of_gt (sqrtU_pos T hκp), by simp [isInfinitesimal_zero]⟩
  have htv := (suppG_taylor_bounds (E v) (hF.hS11 v) (hF.hBeta v) h0v hsStar (ε := 1 / 2) (by norm_num)).1
  have htp := (suppG_taylor_bounds (E p) (hF.hS11 p) (hF.hBeta p) h0p hs_p (ε := 1) one_pos).2
  rw [suppG_zero, suppG'_zero, sub_zero] at htv htp
  have hhalf : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
    rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
  rw [hhalf] at htv; rw [map_one] at htp
  rw [hconst v p, hYv, ← hYp] at htv
  have hκ8 : kappaU (E v) / kappaU (E p) ≤ (1 / 8 : T.carrier) := by
    have h := hκ.2 (1 / 8) (by norm_num)
    rw [abs_of_pos (div_pos hκv hκp)] at h
    have h8 : ofReal T (1 / 8 : ℝ) = (1 / 8 : T.carrier) := by
      rw [show (1 / 8 : ℝ) = ((1 / 8 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rwa [h8] at h
  have hlt : (1 / 2 : T.carrier) * sStar ^ 2 / (4 * kappaU (E v)) <
      (1 + 1) * sStar ^ 2 / (4 * kappaU (E p)) := by linarith
  have hle : (1 + 1) * sStar ^ 2 / (4 * kappaU (E p)) ≤
      (1 / 4 : T.carrier) * sStar ^ 2 / (4 * kappaU (E v)) := by
    have hrew : (1 + 1) * sStar ^ 2 / (4 * kappaU (E p)) =
        (2 * (kappaU (E v) / kappaU (E p))) * (sStar ^ 2 / (4 * kappaU (E v))) := by
      field_simp [ne_of_gt hκv, ne_of_gt hκp]; ring
    rw [hrew]
    have hnn : 0 ≤ sStar ^ 2 / (4 * kappaU (E v)) := div_nonneg (sq_nonneg _) (by positivity)
    have h1 := mul_le_mul_of_nonneg_right (show 2 * (kappaU (E v) / kappaU (E p)) ≤ 1 / 4 by linarith) hnn
    linarith [show (1 / 4 : T.carrier) * (sStar ^ 2 / (4 * kappaU (E v))) = (1 / 4 : T.carrier) * sStar ^ 2 / (4 * kappaU (E v)) by ring]
  have hnn : 0 ≤ sStar ^ 2 / (4 * kappaU (E v)) := div_nonneg (sq_nonneg _) (by positivity)
  linarith [show (1 / 2 : T.carrier) * sStar ^ 2 / (4 * kappaU (E v)) = (1 / 2 : T.carrier) * (sStar ^ 2 / (4 * kappaU (E v))) by ring,
            show (1 / 4 : T.carrier) * sStar ^ 2 / (4 * kappaU (E v)) = (1 / 4 : T.carrier) * (sStar ^ 2 / (4 * kappaU (E v))) by ring]

/-- **Step 1 of Theorem 5.4**: Given `M₂ ≥ 63`, there is a finite `M ≥ M₂` such that every
`FullDiamFamily` on `[M]^3` contains a subgrid `[M₂]^3` where `rightV` is factor-10 growing
along some top axis `jV : Fin 3`. -/
theorem step1_force_growing (M₂ : ℕ) (hM₂ : 63 ≤ M₂) :
    ∃ M : ℕ, ∀ (T : UltraTree) (E : (Fin 3 → Fin M) → ShapeEllipseU T),
      FullDiamFamily T M E →
      ∃ (ι : Fin 3 → Fin M₂ → Fin M) (jV : Fin 3),
        (∀ i, StrictMono (ι i)) ∧
        IsFactor10Growing T M₂ (fun x => rightV (E (fun i => ι i (x i)))) jV := by
  obtain ⟨M, hRam⟩ := lem_2_6_lex_ramsey_ultra 3 M₂ 10 (by omega) (by omega) (by norm_num)
  refine ⟨M, fun T E hF => ?_⟩
  have hmon : Monotone (fun x : Fin 3 → Fin M => rightV (E x)) := fun x y hxy =>
    rightV_mono ((hF.hord x y).1 hxy)
  obtain ⟨ι, active, σ, hι, _hnd, _hσ, hσ_pos, hdep, hlex, hstep⟩ := hRam T (fun x => rightV (E x))
  let E₁ : (Fin 3 → Fin M₂) → ShapeEllipseU T := fun x => E (fun i => ι i (x i))
  have hF₁ : FullDiamFamily T M₂ E₁ := hF.restrict ι hι
  cases hact : active with
  | nil =>
    exfalso
    refine kill_const_rightV (by omega) hF₁ fun x y => ?_
    exact hdep x y (by simp [hact])
  | cons jV rest =>
    have hjV_mem : jV ∈ active := by simp [hact]
    have hσ1 : σ jV = 1 := hσ_pos hmon jV hjV_mem
    have hlex_top : ∀ x y : Fin 3 → Fin M₂, x jV < y jV → rightV (E₁ x) < rightV (E₁ y) := by
      intro x y hlt
      exact hlex x y jV hjV_mem (by simp [hact]) (Or.inl ⟨hσ1, hlt⟩)
    obtain ⟨hstep_pos, hbr⟩ := hstep jV rest hact
    have hstep_eq : ∀ (x : Fin 3 → Fin M₂) (t : Fin M₂) (ht : t.1 + 1 < M₂),
        σ jV * (rightV (E₁ (Function.update x jV ⟨t.1 + 1, ht⟩)) - rightV (E₁ (Function.update x jV t))) =
          rightV (E₁ (Function.update x jV ⟨t.1 + 1, ht⟩)) - rightV (E₁ (Function.update x jV t)) := by
      intro x t ht; rw [hσ1, one_mul]
    -- Helper that chooses `(p, q, r, v)` at slice `0` vs `L` (`2 ≤ L`, `L + 1 < M₂`) and applies `four_point_kill`
    have hkill_at : ∀ (L : ℕ) (hL2 : 2 ≤ L) (hLM : L + 1 < M₂)
        (hbd : ∀ (p q : Fin 3 → Fin M₂), p jV = ⟨0, by omega⟩ → q jV = ⟨L, by omega⟩ →
          10 * (rightV (E₁ (Function.update q jV ⟨L + 1, hLM⟩)) - rightV (E₁ q)) ≤
            rightV (E₁ (Function.update p jV ⟨L - 1, by omega⟩)) - rightV (E₁ p)), False := by
      intro L hL2 hLM hbd
      -- Pick `(p, q, r, v)` by `fin_cases jV`
      have hmain : ∀ (p q r v : Fin 3 → Fin M₂),
          p ≤ r → q ≤ r → q ≤ v →
          IsLittleO (kappaU (E₁ v)) (kappaU (E₁ r)) →
          p 2 < v 2 →
          ((v 0 < p 0 ∧ p 1 ≤ v 1) ∨ (v 1 < p 1 ∧ p 0 ≤ v 0)) →
          p jV = ⟨0, by omega⟩ → q jV = ⟨L, by omega⟩ → r jV = ⟨L, by omega⟩ → v jV = ⟨L, by omega⟩ →
          False := fun p q r v hpr hqr hqv hκ hpv2 hpv_low hpj hqj hrj hvj => by
        let p' := Function.update p jV ⟨L - 1, by omega⟩
        let q' := Function.update q jV ⟨L + 1, hLM⟩
        have hVp'v : rightV (E₁ p') < rightV (E₁ v) := hlex_top p' v (by
          simp only [p', Function.update_self, hvj]; exact Fin.lt_def.2 (by dsimp; omega))
        have hVpp' : rightV (E₁ p) < rightV (E₁ p') := hlex_top p p' (by
          simp only [p', Function.update_self, hpj]; exact Fin.lt_def.2 (by dsimp; omega))
        have hVpos : 0 < rightV (E₁ v) - rightV (E₁ p) := by linarith
        have hVrq' : rightV (E₁ r) < rightV (E₁ q') := hlex_top r q' (by
          simp only [q', Function.update_self, hrj]; exact Fin.lt_def.2 (by dsimp; omega))
        have hVvq' : rightV (E₁ v) < rightV (E₁ q') := hlex_top v q' (by
          simp only [q', Function.update_self, hvj]; exact Fin.lt_def.2 (by dsimp; omega))
        have h10 := hbd p q hpj hqj
        have hVq : rightV (E₁ v) - rightV (E₁ q) ≤ (1 / 10 : T.carrier) * (rightV (E₁ v) - rightV (E₁ p)) := by
          have : rightV (E₁ q') - rightV (E₁ q) ≤ (1 / 10 : T.carrier) * (rightV (E₁ p') - rightV (E₁ p)) := by linarith
          linarith
        have hRq : rightV (E₁ r) - rightV (E₁ q) ≤ (1 / 10 : T.carrier) * (rightV (E₁ v) - rightV (E₁ p)) := by
          have : rightV (E₁ q') - rightV (E₁ q) ≤ (1 / 10 : T.carrier) * (rightV (E₁ p') - rightV (E₁ p)) := by linarith
          linarith
        have hVqv : rightV (E₁ q) ≤ rightV (E₁ v) := rightV_mono ((hF₁.hord q v).1 hqv)
        have hRp : rightV (E₁ r) - rightV (E₁ p) ≤ 2 * (rightV (E₁ v) - rightV (E₁ p)) := by linarith
        exact four_point_kill hF₁ hpr hqr hqv hκ hpv2 hpv_low hVpos hVq hRq hRp
      fin_cases jV
      · exact hmain
          ![⟨0, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩]
          ![⟨L, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩]
          ![⟨L, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩]
          ![⟨L, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩]
          (fin3_le_of_coords (Fin.le_def.2 (by dsimp; omega)) (by simp) (by simp))
          (fin3_le_of_coords (by simp) (Fin.le_def.2 (by dsimp; omega)) (by simp))
          (fin3_le_of_coords (by simp) (by simp) (Fin.le_def.2 (by dsimp; omega)))
          (hF₁.kappa_x3 (by simp))
          (by simp) (Or.inr ⟨by simp, Fin.le_def.2 (by dsimp; omega)⟩)
          (by simp) (by simp) (by simp) (by simp)
      · exact hmain
          ![⟨2, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
          ![⟨1, by omega⟩, ⟨L, by omega⟩, ⟨0, by omega⟩]
          ![⟨2, by omega⟩, ⟨L, by omega⟩, ⟨0, by omega⟩]
          ![⟨1, by omega⟩, ⟨L, by omega⟩, ⟨1, by omega⟩]
          (fin3_le_of_coords (by simp) (Fin.le_def.2 (by dsimp; omega)) (by simp))
          (fin3_le_of_coords (Fin.le_def.2 (by dsimp; omega)) (by simp) (by simp))
          (fin3_le_of_coords (by simp) (by simp) (Fin.le_def.2 (by dsimp; omega)))
          (hF₁.kappa_x3 (by simp))
          (by simp) (Or.inl ⟨by simp, Fin.le_def.2 (by dsimp; omega)⟩)
          (by simp) (by simp) (by simp) (by simp)
      · exact hmain
          ![⟨2, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
          ![⟨1, by omega⟩, ⟨0, by omega⟩, ⟨L, by omega⟩]
          ![⟨2, by omega⟩, ⟨0, by omega⟩, ⟨L, by omega⟩]
          ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨L, by omega⟩]
          (fin3_le_of_coords (by simp) (by simp) (Fin.le_def.2 (by dsimp; omega)))
          (fin3_le_of_coords (Fin.le_def.2 (by dsimp; omega)) (by simp) (by simp))
          (fin3_le_of_coords (by simp) (Fin.le_def.2 (by dsimp; omega)) (by simp))
          (hF₁.kappa_x2 (by simp) (by simp))
          (Fin.lt_def.2 (by dsimp; omega)) (Or.inl ⟨by simp, by simp⟩)
          (by simp) (by simp) (by simp) (by simp)
    rcases hbr with ⟨Δ, hΔpos, hΔ⟩ | hshrink | hgrow
    · -- Comparable `[1, 6]`: use `L = 61` (`60` steps `≥ 60 Δ ≥ 10 * (6 Δ)`)
      exfalso
      refine hkill_at 61 (by omega) (by omega) fun p q hpj hqj => ?_
      have hq_up : rightV (E₁ (Function.update q jV ⟨62, by omega⟩)) - rightV (E₁ q) ≤ 6 * Δ := by
        have hq' : Function.update q jV ⟨61, by omega⟩ = q := by
          ext i
          by_cases hi : i = jV
          · subst hi; simp [hqj]
          · simp [hi]
        have h1 := (hΔ q ⟨61, by omega⟩ (by dsimp; omega)).2
        dsimp only at h1; change σ jV * (rightV (E₁ (Function.update q jV ⟨62, by omega⟩)) - rightV (E₁ (Function.update q jV ⟨61, by omega⟩))) ≤ 6 * Δ at h1
        rw [hσ1, one_mul, hq'] at h1; exact h1
      have htele : ∀ k : ℕ, (hk : k ≤ 60) →
          (k : T.carrier) * Δ ≤ rightV (E₁ (Function.update p jV ⟨k, by omega⟩)) - rightV (E₁ p) := by
        intro k hk
        induction k with
        | zero =>
          have hp0 : Function.update p jV ⟨0, by omega⟩ = p := by
            ext i
            by_cases hi : i = jV
            · subst hi; simp [hpj]
            · simp [hi]
          rw [hp0, sub_self, Nat.cast_zero, zero_mul]
        | succ k ihk =>
          have h1 := ihk (by omega)
          have hst := (hΔ p ⟨k, by omega⟩ (by dsimp; omega)).1
          dsimp only at hst
          change Δ ≤ σ jV * (rightV (E₁ (Function.update p jV ⟨k + 1, by omega⟩)) - rightV (E₁ (Function.update p jV ⟨k, by omega⟩))) at hst
          rw [hσ1, one_mul] at hst
          push_cast; linarith
      have h60 := htele 60 le_rfl
      norm_num at h60
      linarith
    · -- Factor-10 shrinking: use `L = 2` (`100 * step(q, 2) ≤ step(p, 0)`)
      exfalso
      refine hkill_at 2 (by omega) (by omega) fun p q hpj hqj => ?_
      have h10 : ofReal T (10 : ℝ) = (10 : T.carrier) := by
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num
      have hs1 := hshrink p p ⟨0, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have hs2 := hshrink p q ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      dsimp only at hs1 hs2
      change ofReal T 10 * (σ jV * (rightV (E₁ (Function.update p jV ⟨2, by omega⟩)) - rightV (E₁ (Function.update p jV ⟨1, by omega⟩)))) ≤
        σ jV * (rightV (E₁ (Function.update p jV ⟨1, by omega⟩)) - rightV (E₁ (Function.update p jV ⟨0, by omega⟩))) at hs1
      change ofReal T 10 * (σ jV * (rightV (E₁ (Function.update q jV ⟨3, by omega⟩)) - rightV (E₁ (Function.update q jV ⟨2, by omega⟩)))) ≤
        σ jV * (rightV (E₁ (Function.update p jV ⟨2, by omega⟩)) - rightV (E₁ (Function.update p jV ⟨1, by omega⟩))) at hs2
      rw [hσ1, one_mul, one_mul, h10] at hs1 hs2
      have hp0 : Function.update p jV ⟨0, by omega⟩ = p := by
        ext i
        by_cases hi : i = jV
        · subst hi; simp [hpj]
        · simp [hi]
      have hq2 : Function.update q jV ⟨2, by omega⟩ = q := by
        ext i
        by_cases hi : i = jV
        · subst hi; simp [hqj]
        · simp [hi]
      rw [hp0] at hs1; rw [hq2] at hs2
      have hpos_q : 0 < rightV (E₁ (Function.update q jV ⟨3, by omega⟩)) - rightV (E₁ q) := by
        have h := hstep_pos q ⟨2, by omega⟩ (by dsimp; omega)
        dsimp only at h
        change 0 < σ jV * (rightV (E₁ (Function.update q jV ⟨3, by omega⟩)) - rightV (E₁ (Function.update q jV ⟨2, by omega⟩))) at h
        rwa [hσ1, one_mul, hq2] at h
      linarith
    · -- Factor-10 growing!
      have h10 : ofReal T (10 : ℝ) = (10 : T.carrier) := by
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num
      refine ⟨ι, jV, hι, hlex_top, fun x x' t ht1 ht2 => ?_⟩
      have h := hgrow x x' t ht1 ht2
      dsimp only at h
      change ofReal T 10 * (σ jV * (rightV (E₁ (Function.update x jV ⟨t.1 + 1, ht1⟩)) - rightV (E₁ (Function.update x jV t)))) ≤
        σ jV * (rightV (E₁ (Function.update x' jV ⟨t.1 + 2, ht2⟩)) - rightV (E₁ (Function.update x' jV ⟨t.1 + 1, ht1⟩))) at h
      rwa [hσ1, one_mul, one_mul, h10] at h

/-! ### Part 4: Step 2 — Quantitative Slope-Lock, Elimination of `jV ∈ {0, 1}`, & 2-Pass Bootstrap -/

/-- Helper: `e.cx - sqrt(e.s11) ≤ V₀` when `e.s11 ∈ 1 + m_T` and `rightV e - V₀ ∈ m_T`. -/
lemma cx_sub_sqrt_le_of_rightV_sub_inf {T : UltraTree} (e : ShapeEllipseU T) {V₀ : T.carrier}
    (hs11 : IsInfinitesimal (e.s11 - 1)) (hinf : IsInfinitesimal (rightV e - V₀)) :
    e.cx - sqrtU T e.s11 ≤ V₀ := by
  have ha_ge : (1 / 2 : T.carrier) ≤ sqrtU T e.s11 := by
    have h := isInfinitesimal_sqrtU_sub_one (le_of_lt e.hs11) hs11 (1 / 2) (by norm_num)
    rw [abs_le] at h
    have h2 : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
      rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h2] at h; linarith
  have h1 := hinf (1 / 2) (by norm_num)
  rw [abs_le] at h1
  have h2 : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
    rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
  rw [h2] at h1
  simp only [rightV] at h1
  linarith

/-- Helper: `(1/2) * exitSlope (E w) V₀ ≤ sStar ≤ 2 * exitSlope (E w) V₀` for positive
separating slope `sStar > 0`. -/
lemma slope_lock_sStar_band {T : UltraTree} {M : ℕ} {E : (Fin 3 → Fin M) → ShapeEllipseU T}
    (hF : FullDiamFamily T M E) {m₀ p' w : Fin 3 → Fin M}
    (hm₀p' : m₀ ≤ p') (hm₀w : m₀ ≤ w)
    (hVw : rightV (E m₀) < rightV (E w))
    (hκ : IsLittleO (kappaU (E w)) (kappaU (E p')))
    {ε₀ : T.carrier} (hε₀_hi : ε₀ ≤ (1 / 1000000 : T.carrier))
    (hVp' : rightV (E p') - rightV (E m₀) ≤ ε₀ * (rightV (E w) - rightV (E m₀)))
    {sStar : T.carrier} (hsStar_pos : 0 < sStar)
    (hsStar_lo : IsLittleO sStar (sqrtU T (kappaU (E w))))
    (hsep : suppG (E w) sStar < suppG (E p') sStar) :
    (1 / 2 : T.carrier) * exitSlope (E w) (rightV (E m₀)) ≤ sStar ∧
    sStar ≤ 2 * exitSlope (E w) (rightV (E m₀)) := by
  set V₀ := rightV (E m₀)
  set dVw := rightV (E w) - V₀
  have hdVw_pos : 0 < dVw := sub_pos.2 hVw
  have hκw : 0 < kappaU (E w) := kappaU_pos (E w)
  have hκp' : 0 < kappaU (E p') := kappaU_pos (E p')
  have hs_p' : IsLittleO sStar (sqrtU T (kappaU (E p'))) := by
    refine ⟨ne_of_gt (sqrtU_pos T hκp'), ?_⟩
    have hrew : sStar / sqrtU T (kappaU (E p')) =
        (sStar / sqrtU T (kappaU (E w))) * sqrtU T (kappaU (E w) / kappaU (E p')) := by
      rw [sqrtU_div T (le_of_lt hκw)]
      field_simp [ne_of_gt (sqrtU_pos T hκw), ne_of_gt (sqrtU_pos T hκp')]
    rw [hrew]
    have hle1 : kappaU (E w) / kappaU (E p') ≤ 1 := by
      have h := hκ.2 1 one_pos; rwa [abs_of_pos (div_pos hκw hκp'), map_one] at h
    have hrt_fin : IsFinite (sqrtU T (kappaU (E w) / kappaU (E p'))) :=
      ⟨1, by rw [map_one, abs_of_pos (sqrtU_pos T (div_pos hκw hκp'))]; simpa [sqrtU_one] using sqrtU_le_sqrtU T hle1⟩
    exact hsStar_lo.2.mul_finite hrt_fin
  have h0w : IsLittleO (0 : T.carrier) (sqrtU T (kappaU (E w))) :=
    ⟨ne_of_gt (sqrtU_pos T hκw), by simp [isInfinitesimal_zero]⟩
  have h0p' : IsLittleO (0 : T.carrier) (sqrtU T (kappaU (E p'))) :=
    ⟨ne_of_gt (sqrtU_pos T hκp'), by simp [isInfinitesimal_zero]⟩
  have htw := (suppG_taylor_bounds (E w) (hF.hS11 w) (hF.hBeta w) h0w hsStar_lo (ε := 1 / 100) (by norm_num)).1
  have htp' := (suppG_taylor_bounds (E p') (hF.hS11 p') (hF.hBeta p') h0p' hs_p' (ε := 1) one_pos).2
  rw [suppG_zero, suppG'_zero, sub_zero] at htw htp'
  have h100 : ofReal T (1 / 100 : ℝ) = (1 / 100 : T.carrier) := by
    rw [show (1 / 100 : ℝ) = ((1 / 100 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
  rw [h100] at htw; rw [map_one] at htp'
  -- Bound `|Y_*(w) - Y_*(p')|` via `w2_upper_bound` on `m₀ ≤ w` and `m₀ ≤ p'`
  have hYw := hF.w2_upper_bound hm₀w (ε := 1 / 1000) (by norm_num)
  have hYp' := hF.w2_upper_bound hm₀p' (ε := 1) one_pos
  have h1000 : ofReal T (1 / 1000 : ℝ) = (1 / 1000 : T.carrier) := by
    rw [show (1 / 1000 : ℝ) = ((1 / 1000 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
  rw [h1000] at hYw; rw [map_one] at hYp'
  have hκrat : kappaU (E w) / kappaU (E p') ≤ (1 / 100000000 : T.carrier) := by
    have h := hκ.2 (1 / 100000000) (by norm_num)
    rw [abs_of_pos (div_pos hκw hκp')] at h
    have h8 : ofReal T (1 / 100000000 : ℝ) = (1 / 100000000 : T.carrier) := by
      rw [show (1 / 100000000 : ℝ) = ((1 / 100000000 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rwa [h8] at h
  have hYp'_sm : |rightY (E p') - rightY (E m₀)| ≤ (1 / 1000 : T.carrier) * sqrtU T (dVw / kappaU (E w)) := by
    have hsq : (rightV (E p') - V₀) / kappaU (E p') ≤
        ((1 / 2000 : T.carrier) * sqrtU T (dVw / kappaU (E w))) ^ 2 := by
      rw [mul_pow, sqrtU_sq T (div_nonneg (le_of_lt hdVw_pos) (le_of_lt hκw))]
      have h1 : (rightV (E p') - V₀) / kappaU (E p') =
          ((rightV (E p') - V₀) / kappaU (E w)) * (kappaU (E w) / kappaU (E p')) := by
        field_simp [ne_of_gt hκw, ne_of_gt hκp']
      rw [h1]
      have hVp'_le : rightV (E p') - V₀ ≤ dVw := by nlinarith
      have h2 : (rightV (E p') - V₀) / kappaU (E w) ≤ dVw / kappaU (E w) :=
        div_le_div_of_nonneg_right hVp'_le (le_of_lt hκw)
      have hnn_p' : 0 ≤ rightV (E p') - V₀ := sub_nonneg.2 (rightV_mono ((hF.hord m₀ p').1 hm₀p'))
      have h3 := mul_le_mul h2 hκrat (le_of_lt (div_pos hκw hκp')) (div_nonneg (le_of_lt hdVw_pos) (le_of_lt hκw))
      have hpos' : 0 < dVw / kappaU (E w) := div_pos hdVw_pos hκw
      nlinarith
    have hrt := sqrtU_le_sqrtU T hsq
    rw [sqrtU_sq_eq_abs, abs_of_pos (mul_pos (by norm_num) (sqrtU_pos T (div_pos hdVw_pos hκw)))] at hrt
    linarith
  have hYdiff : |rightY (E w) - rightY (E p')| ≤ (1002 / 1000 : T.carrier) * sqrtU T (dVw / kappaU (E w)) := by
    have htri : |rightY (E w) - rightY (E p')| ≤
        |rightY (E w) - rightY (E m₀)| + |rightY (E p') - rightY (E m₀)| := by
      have : rightY (E w) - rightY (E p') =
          (rightY (E w) - rightY (E m₀)) - (rightY (E p') - rightY (E m₀)) := by ring
      rw [this]; exact abs_sub _ _
    linarith
  -- Compare `2 * sStar^2 / (4 κ(p'))` vs `(1/100) * sStar^2 / (4 κ(w))`
  have hp'_quad : (1 + 1) * sStar ^ 2 / (4 * kappaU (E p')) ≤
      (1 / 100 : T.carrier) * sStar ^ 2 / (4 * kappaU (E w)) := by
    have hrew : (1 + 1) * sStar ^ 2 / (4 * kappaU (E p')) =
        (2 * (kappaU (E w) / kappaU (E p'))) * (sStar ^ 2 / (4 * kappaU (E w))) := by
      field_simp [ne_of_gt hκw, ne_of_gt hκp']; ring
    rw [hrew]
    have hnn : 0 ≤ sStar ^ 2 / (4 * kappaU (E w)) := div_nonneg (sq_nonneg _) (by positivity)
    have h1 := mul_le_mul_of_nonneg_right (show 2 * (kappaU (E w) / kappaU (E p')) ≤ 1 / 100 by linarith) hnn
    linarith [show (1 / 100 : T.carrier) * (sStar ^ 2 / (4 * kappaU (E w))) = (1 / 100 : T.carrier) * sStar ^ 2 / (4 * kappaU (E w)) by ring]
  -- Put into quadratic in `t := sStar / Sw` where `Sw := 2 * sqrt(dVw * κ(w))`
  set Sw := 2 * sqrtU T (dVw * kappaU (E w))
  have hSw_pos : 0 < Sw := mul_pos two_pos (sqrtU_pos T (mul_pos hdVw_pos hκw))
  set t := sStar / Sw
  have ht_pos : 0 < t := div_pos hsStar_pos hSw_pos
  have hs_eq : sStar = t * Sw := (div_mul_cancel₀ sStar (ne_of_gt hSw_pos)).symm
  have hs_sq_div : sStar ^ 2 / (4 * kappaU (E w)) = t ^ 2 * dVw := by
    rw [hs_eq, mul_pow]
    simp only [Sw, mul_pow, sqrtU_sq T (le_of_lt (mul_pos hdVw_pos hκw))]
    field_simp [ne_of_gt hκw]; ring
  have hY_mul : sqrtU T (dVw / kappaU (E w)) * sStar = 2 * t * dVw := by
    rw [hs_eq]
    have hmul : sqrtU T (dVw / kappaU (E w)) * sqrtU T (dVw * kappaU (E w)) = dVw := by
      rw [← sqrtU_mul T (div_nonneg (le_of_lt hdVw_pos) (le_of_lt hκw))]
      have : dVw / kappaU (E w) * (dVw * kappaU (E w)) = dVw ^ 2 := by field_simp [ne_of_gt hκw]
      rw [this, sqrtU_sq_eq_abs, abs_of_pos hdVw_pos]
    calc sqrtU T (dVw / kappaU (E w)) * (t * (2 * sqrtU T (dVw * kappaU (E w))))
        = 2 * t * (sqrtU T (dVw / kappaU (E w)) * sqrtU T (dVw * kappaU (E w))) := by ring
      _ = 2 * t * dVw := by rw [hmul]
  have hmain : (99 / 100 : T.carrier) * dVw + (98 / 100 : T.carrier) * (t ^ 2 * dVw) <
      (1002 / 1000 : T.carrier) * (2 * t * dVw) := by
    have hVw_p' : (99 / 100 : T.carrier) * dVw ≤ rightV (E w) - rightV (E p') := by
      have : rightV (E w) - rightV (E p') = dVw - (rightV (E p') - V₀) := by simp only [dVw]; ring
      nlinarith
    have hprod : (rightY (E w) - rightY (E p')) * sStar ≤ |rightY (E w) - rightY (E p')| * sStar :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (le_of_lt hsStar_pos)
    have hYprod : |rightY (E w) - rightY (E p')| * sStar ≤ (1002 / 1000 : T.carrier) * (2 * t * dVw) := by
      rw [← hY_mul]
      calc |rightY (E w) - rightY (E p')| * sStar
          ≤ ((1002 / 1000 : T.carrier) * sqrtU T (dVw / kappaU (E w))) * sStar :=
            mul_le_mul_of_nonneg_right hYdiff (le_of_lt hsStar_pos)
        _ = (1002 / 1000 : T.carrier) * (sqrtU T (dVw / kappaU (E w)) * sStar) := by ring
    have hq_rew : (98 / 100 : T.carrier) * (t ^ 2 * dVw) =
        (1 - 1 / 100 : T.carrier) * sStar ^ 2 / (4 * kappaU (E w)) -
          (1 / 100 : T.carrier) * sStar ^ 2 / (4 * kappaU (E w)) := by
      rw [← hs_sq_div]; ring
    linarith
  have ht_band : (2 / 3 : T.carrier) < t ∧ t < (4 / 3 : T.carrier) := by
    have hq_div : (99 / 100 : T.carrier) + (98 / 100 : T.carrier) * t ^ 2 < (2004 / 1000 : T.carrier) * t := by
      have h1 : ((99 / 100 : T.carrier) + (98 / 100 : T.carrier) * t ^ 2) * dVw <
          ((2004 / 1000 : T.carrier) * t) * dVw := by
        have hL : ((99 / 100 : T.carrier) + (98 / 100 : T.carrier) * t ^ 2) * dVw =
            (99 / 100 : T.carrier) * dVw + (98 / 100 : T.carrier) * (t ^ 2 * dVw) := by ring
        have hR : ((2004 / 1000 : T.carrier) * t) * dVw =
            (1002 / 1000 : T.carrier) * (2 * t * dVw) := by ring
        linarith only [hmain, hL, hR]
      exact lt_of_mul_lt_mul_right h1 (le_of_lt hdVw_pos)
    constructor
    · by_contra hle; push Not at hle
      have hsq : 0 ≤ (98 / 100 : T.carrier) * (t - 2 / 3) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      have hlin : 0 ≤ (2 / 3 - t) * (2004 / 1000 - (98 / 100) * (4 / 3)) :=
        mul_nonneg (by linarith only [hle]) (by norm_num)
      have hid : (99 / 100 : T.carrier) + (98 / 100) * t ^ 2 - (2004 / 1000) * t =
          (98 / 100) * (t - 2 / 3) ^ 2 + (2 / 3 - t) * (2004 / 1000 - (98 / 100) * (4 / 3)) +
          ((99 / 100) + (98 / 100) * (4 / 9) - (2004 / 1000) * (2 / 3)) := by ring
      have hc : (0 : T.carrier) < (99 / 100) + (98 / 100) * (4 / 9) - (2004 / 1000) * (2 / 3) := by norm_num
      linarith only [hq_div, hsq, hlin, hid, hc]
    · by_contra hle; push Not at hle
      have hsq : 0 ≤ (98 / 100 : T.carrier) * (t - 4 / 3) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      have hlin : 0 ≤ (t - 4 / 3) * ((98 / 100) * (8 / 3) - 2004 / 1000) :=
        mul_nonneg (by linarith only [hle]) (by norm_num)
      have hid : (99 / 100 : T.carrier) + (98 / 100) * t ^ 2 - (2004 / 1000) * t =
          (98 / 100) * (t - 4 / 3) ^ 2 + (t - 4 / 3) * ((98 / 100) * (8 / 3) - 2004 / 1000) +
          ((99 / 100) + (98 / 100) * (16 / 9) - (2004 / 1000) * (4 / 3)) := by ring
      have hc : (0 : T.carrier) < (99 / 100) + (98 / 100) * (16 / 9) - (2004 / 1000) * (4 / 3) := by norm_num
      linarith only [hq_div, hsq, hlin, hid, hc]
  -- Compare `Sw` with `exitSlope (E w) V₀`
  obtain ⟨_, _, _, hsw_ratio, _⟩ := exitSlope_props (E w) (hF.hS11 w) (hF.hBeta w) hdVw_pos (hF.hV_inf m₀ w)
  have hrat_bd := hsw_ratio (1 / 10) (by norm_num)
  rw [abs_le] at hrat_bd
  have h10 : ofReal T (1 / 10 : ℝ) = (1 / 10 : T.carrier) := by
    rw [show (1 / 10 : ℝ) = ((1 / 10 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
  rw [h10] at hrat_bd
  have hsw_lo : (9 / 10 : T.carrier) * Sw ≤ exitSlope (E w) V₀ :=
    (le_div_iff₀ hSw_pos).1 (by linarith only [hrat_bd.1])
  have hsw_hi : exitSlope (E w) V₀ ≤ (11 / 10 : T.carrier) * Sw :=
    (div_le_iff₀ hSw_pos).1 (by linarith only [hrat_bd.2])
  constructor
  · have h0 : (1 / 2 : T.carrier) * exitSlope (E w) V₀ ≤ (1 / 2 : T.carrier) * ((11 / 10 : T.carrier) * Sw) :=
      mul_le_mul_of_nonneg_left hsw_hi (by norm_num)
    have h1 : (1 / 2 : T.carrier) * ((11 / 10 : T.carrier) * Sw) ≤ (2 / 3 : T.carrier) * Sw := by
      linarith only [hSw_pos]
    have h2 : (2 / 3 : T.carrier) * Sw < t * Sw := mul_lt_mul_of_pos_right ht_band.1 hSw_pos
    linarith only [h0, h1, h2, hs_eq]
  · have h0 : 2 * ((9 / 10 : T.carrier) * Sw) ≤ 2 * exitSlope (E w) V₀ :=
      mul_le_mul_of_nonneg_left hsw_lo (by norm_num)
    have h1 : t * Sw < (4 / 3 : T.carrier) * Sw := mul_lt_mul_of_pos_right ht_band.2 hSw_pos
    have h2 : (4 / 3 : T.carrier) * Sw ≤ 2 * ((9 / 10 : T.carrier) * Sw) := by
      linarith only [hSw_pos]
    linarith only [h0, h1, h2, hs_eq]

/-- Shared helper: `|Y_*(q) - Y_*(m₀)| ≪ su / κ(u)` whenever `m₀ ≤ q`, `V(q) - V₀ ≤ V(u) - V₀`,
and `κ(u) ≪ κ(q)`. -/
lemma rightY_diff_littleO_su {T : UltraTree} {M : ℕ} {E : (Fin 3 → Fin M) → ShapeEllipseU T}
    (hF : FullDiamFamily T M E) {m₀ q u : Fin 3 → Fin M}
    (hmq : m₀ ≤ q) (hVu : rightV (E m₀) < rightV (E u))
    (hVq : rightV (E q) - rightV (E m₀) ≤ rightV (E u) - rightV (E m₀))
    (hκq : IsLittleO (kappaU (E u)) (kappaU (E q))) :
    IsLittleO (rightY (E q) - rightY (E m₀)) (exitSlope (E u) (rightV (E m₀)) / kappaU (E u)) := by
  set V₀ := rightV (E m₀)
  set su := exitSlope (E u) V₀
  have hκu : 0 < kappaU (E u) := kappaU_pos (E u)
  have hκq_pos : 0 < kappaU (E q) := kappaU_pos (E q)
  have hdVu_pos : 0 < rightV (E u) - V₀ := sub_pos.2 hVu
  obtain ⟨hsu_pos, _, _, hsu_rat, _⟩ := exitSlope_props (E u) (hF.hS11 u) (hF.hBeta u) hdVu_pos (hF.hV_inf m₀ u)
  have hsu_sq_ge : 2 * (rightV (E u) - V₀) * kappaU (E u) ≤ su ^ 2 := by
    have h := hsu_rat (1 / 10) (by norm_num)
    rw [abs_le] at h
    have h10 : ofReal T (1 / 10 : ℝ) = (1 / 10 : T.carrier) := by
      rw [show (1 / 10 : ℝ) = ((1 / 10 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h10] at h
    set Su := 2 * sqrtU T ((rightV (E u) - V₀) * kappaU (E u))
    have hSu_pos : 0 < Su := mul_pos two_pos (sqrtU_pos T (mul_pos hdVu_pos hκu))
    have hge : (9 / 10 : T.carrier) * Su ≤ su := (le_div_iff₀ hSu_pos).1 (by linarith only [h.1])
    have hSu_sq : Su ^ 2 = 4 * (rightV (E u) - V₀) * kappaU (E u) := by
      simp only [Su, mul_pow, sqrtU_sq T (le_of_lt (mul_pos hdVu_pos hκu))]; ring
    have hsq1 : ((9 / 10 : T.carrier) * Su) ^ 2 ≤ su ^ 2 :=
      pow_le_pow_left₀ (by positivity) hge 2
    have hsq2 : 2 * (rightV (E u) - V₀) * kappaU (E u) ≤ ((9 / 10 : T.carrier) * Su) ^ 2 := by
      rw [mul_pow, hSu_sq]
      have hpos' : 0 < (rightV (E u) - V₀) * kappaU (E u) := mul_pos hdVu_pos hκu
      nlinarith only [hpos']
    exact le_trans hsq2 hsq1
  refine ⟨ne_of_gt (div_pos hsu_pos hκu), ?_⟩
  intro δ hδ
  have hYq := hF.w2_upper_bound hmq (ε := 1) one_pos
  rw [map_one] at hYq
  have hδT : 0 < ofReal T δ := by simpa [map_zero] using (ofReal_lt_iff T).2 hδ
  have hrat := hκq.2 (δ ^ 2 / 8) (by positivity)
  rw [abs_of_pos (div_pos hκu hκq_pos)] at hrat
  have hsq : (2 * sqrtU T ((rightV (E q) - V₀) / kappaU (E q))) ^ 2 ≤
      (ofReal T δ * (su / kappaU (E u))) ^ 2 := by
    have hnn_q : 0 ≤ (rightV (E q) - V₀) / kappaU (E q) :=
      div_nonneg (sub_nonneg.2 (rightV_mono ((hF.hord m₀ q).1 hmq))) (le_of_lt hκq_pos)
    rw [mul_pow, sqrtU_sq T hnn_q, mul_pow, div_pow]
    have h22 : (2 : T.carrier) ^ 2 = 4 := by norm_num
    rw [h22]
    have h1 : 4 * ((rightV (E q) - V₀) / kappaU (E q)) =
        4 * ((rightV (E q) - V₀) / kappaU (E u)) * (kappaU (E u) / kappaU (E q)) := by
      field_simp [ne_of_gt hκu, ne_of_gt hκq_pos]
    rw [h1]
    have h2 : (rightV (E q) - V₀) / kappaU (E u) ≤ (rightV (E u) - V₀) / kappaU (E u) :=
      div_le_div_of_nonneg_right hVq (le_of_lt hκu)
    have h3 : 4 * ((rightV (E q) - V₀) / kappaU (E u)) * (kappaU (E u) / kappaU (E q)) ≤
        4 * ((rightV (E u) - V₀) / kappaU (E u)) * ofReal T (δ ^ 2 / 8) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) hrat
        (le_of_lt (div_pos hκu hκq_pos)) (by positivity)
    have h4 : ofReal T (δ ^ 2 / 8) = (ofReal T δ) ^ 2 / 8 := by
      rw [map_div₀, map_pow, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num
    rw [h4] at h3
    have h5 : 4 * ((rightV (E u) - V₀) / kappaU (E u)) * ((ofReal T δ) ^ 2 / 8) ≤
        (ofReal T δ) ^ 2 * (su ^ 2 / kappaU (E u) ^ 2) := by
      have hrew1 : 4 * ((rightV (E u) - V₀) / kappaU (E u)) * ((ofReal T δ) ^ 2 / 8) =
          ((ofReal T δ) ^ 2 / (4 * kappaU (E u) ^ 2)) * (2 * (rightV (E u) - V₀) * kappaU (E u)) := by
        field_simp [ne_of_gt hκu]; ring
      have hrew2 : (ofReal T δ) ^ 2 * (su ^ 2 / kappaU (E u) ^ 2) =
          ((ofReal T δ) ^ 2 / (4 * kappaU (E u) ^ 2)) * (4 * su ^ 2) := by
        field_simp [ne_of_gt hκu]
      rw [hrew1, hrew2]
      have hpos_f : 0 ≤ (ofReal T δ) ^ 2 / (4 * kappaU (E u) ^ 2) := div_nonneg (sq_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith only [hsu_sq_ge, sq_nonneg su]) hpos_f
    exact le_trans h3 h5
  have hle : 2 * sqrtU T ((rightV (E q) - V₀) / kappaU (E q)) ≤ ofReal T δ * (su / kappaU (E u)) := by
    have hrt := sqrtU_le_sqrtU T hsq
    rwa [sqrtU_sq_eq_abs, sqrtU_sq_eq_abs,
        abs_of_nonneg (mul_nonneg two_pos.le (sqrtU_nonneg T _)),
        abs_of_pos (mul_pos hδT (div_pos hsu_pos hκu))] at hrt
  rw [abs_div, abs_of_pos (div_pos hsu_pos hκu), div_le_iff₀ (div_pos hsu_pos hκu)]
  linarith only [hYq, hle]

/-- **Quantitative Slope-Lock (Oriented, `sStar > 0`)**: establishes both
`(s_w - s_u)^2 ≤ (8 ε₀ + δ) * (max s_u s_w)^2` and the exit-height bounds for `exitL`. -/
lemma slope_lock_oriented {T : UltraTree} {M : ℕ} {E : (Fin 3 → Fin M) → ShapeEllipseU T}
    (hF : FullDiamFamily T M E) {m₀ p p' u w : Fin 3 → Fin M}
    (hm₀p : m₀ ≤ p) (hm₀p' : m₀ ≤ p') (hpu : p ≤ u) (huw : u ≤ w)
    (hVu : rightV (E m₀) < rightV (E u))
    (hκ_pu : IsLittleO (kappaU (E u)) (kappaU (E p)))
    (hκ_p'u : IsLittleO (kappaU (E u)) (kappaU (E p')))
    (hκ_uw : IsLittleO (kappaU (E w)) (kappaU (E u)))
    {ε₀ : T.carrier} (hε₀_nn : 0 ≤ ε₀) (hε₀_hi : ε₀ ≤ (1 / 1000000 : T.carrier))
    (hVp : rightV (E p) - rightV (E m₀) ≤ ε₀ * (rightV (E u) - rightV (E m₀)))
    (hVp' : rightV (E p') - rightV (E m₀) ≤ ε₀ * (rightV (E u) - rightV (E m₀)))
    {sStar : T.carrier} (hsStar_pos : 0 < sStar)
    (hsStar_lo : IsLittleO sStar (sqrtU T (kappaU (E w))))
    (hsep : suppG (E w) sStar < suppG (E p') sStar) :
    let V₀ := rightV (E m₀)
    let su := exitSlope (E u) V₀
    let sw := exitSlope (E w) V₀
    (∀ δ : ℝ, 0 < δ → (sw - su) ^ 2 ≤ (8 * ε₀ + ofReal T δ) * (max su sw) ^ 2) ∧
    exitL (E u) V₀ ≤ rightY (E p) ∧
    (∀ δ : ℝ, 0 < δ → rightY (E p') - (4 * ε₀ + ofReal T δ) * (su / kappaU (E u)) < exitL (E w) V₀) := by
  set V₀ := rightV (E m₀)
  set su := exitSlope (E u) V₀
  set sw := exitSlope (E w) V₀
  set Lu := exitL (E u) V₀
  set Lw := exitL (E w) V₀
  have hκu : 0 < kappaU (E u) := kappaU_pos (E u)
  have hκw : 0 < kappaU (E w) := kappaU_pos (E w)
  have hκp : 0 < kappaU (E p) := kappaU_pos (E p)
  have hκp' : 0 < kappaU (E p') := kappaU_pos (E p')
  have hVu_le_w : rightV (E u) ≤ rightV (E w) := rightV_mono ((hF.hord u w).1 huw)
  have hVw : V₀ < rightV (E w) := lt_of_lt_of_le hVu hVu_le_w
  have hdVu_pos : 0 < rightV (E u) - V₀ := sub_pos.2 hVu
  have hdVw_pos : 0 < rightV (E w) - V₀ := sub_pos.2 hVw
  have hm₀w : m₀ ≤ w := le_trans (le_trans hm₀p hpu) huw
  have hκ_p'w : IsLittleO (kappaU (E w)) (kappaU (E p')) := by
    refine ⟨ne_of_gt hκp', ?_⟩
    have : kappaU (E w) / kappaU (E p') = (kappaU (E w) / kappaU (E u)) * (kappaU (E u) / kappaU (E p')) := by
      field_simp [ne_of_gt hκu, ne_of_gt hκp']
    rw [this]; exact hκ_uw.2.isFinite.mul_infinitesimal hκ_p'u.2
  have hVp'_w : rightV (E p') - V₀ ≤ ε₀ * (rightV (E w) - V₀) := by nlinarith
  obtain ⟨hsStar_lo_bd, hsStar_hi_bd⟩ :=
    slope_lock_sStar_band hF hm₀p' hm₀w hVw hκ_p'w hε₀_hi hVp'_w hsStar_pos hsStar_lo hsep
  obtain ⟨hsu_pos, hGu, hG'u, hsu_rat, hsu_lo⟩ :=
    exitSlope_props (E u) (hF.hS11 u) (hF.hBeta u) hdVu_pos (hF.hV_inf m₀ u)
  obtain ⟨hsw_pos, hGw, hG'w, hsw_rat, hsw_lo⟩ :=
    exitSlope_props (E w) (hF.hS11 w) (hF.hBeta w) hdVw_pos (hF.hV_inf m₀ w)
  -- `sw ≪ sqrt(κ(u))` since `sw ≪ sqrt(κ(w))` and `κ(w) ≪ κ(u)`
  have hsw_lo_u : IsLittleO sw (sqrtU T (kappaU (E u))) := by
    refine ⟨ne_of_gt (sqrtU_pos T hκu), ?_⟩
    have : sw / sqrtU T (kappaU (E u)) = (sw / sqrtU T (kappaU (E w))) * sqrtU T (kappaU (E w) / kappaU (E u)) := by
      rw [sqrtU_div T (le_of_lt hκw)]
      field_simp [ne_of_gt (sqrtU_pos T hκw), ne_of_gt (sqrtU_pos T hκu)]
    rw [this]
    have hle1 : kappaU (E w) / kappaU (E u) ≤ 1 := by
      have h := hκ_uw.2 1 one_pos; rwa [abs_of_pos (div_pos hκw hκu), map_one] at h
    have hrt_fin : IsFinite (sqrtU T (kappaU (E w) / kappaU (E u))) :=
      ⟨1, by rw [map_one, abs_of_pos (sqrtU_pos T (div_pos hκw hκu))]; simpa [sqrtU_one] using sqrtU_le_sqrtU T hle1⟩
    exact hsw_lo.2.mul_finite hrt_fin
  have hsStar_lo_p' : IsLittleO sStar (sqrtU T (kappaU (E p'))) := by
    refine ⟨ne_of_gt (sqrtU_pos T hκp'), ?_⟩
    have : sStar / sqrtU T (kappaU (E p')) = (sStar / sqrtU T (kappaU (E w))) * sqrtU T (kappaU (E w) / kappaU (E p')) := by
      rw [sqrtU_div T (le_of_lt hκw)]
      field_simp [ne_of_gt (sqrtU_pos T hκw), ne_of_gt (sqrtU_pos T hκp')]
    rw [this]
    have hle1 : kappaU (E w) / kappaU (E p') ≤ 1 := by
      have h := hκ_p'w.2 1 one_pos; rwa [abs_of_pos (div_pos hκw hκp'), map_one] at h
    have hrt_fin : IsFinite (sqrtU T (kappaU (E w) / kappaU (E p'))) :=
      ⟨1, by rw [map_one, abs_of_pos (sqrtU_pos T (div_pos hκw hκp'))]; simpa [sqrtU_one] using sqrtU_le_sqrtU T hle1⟩
    exact hsStar_lo.2.mul_finite hrt_fin
  -- Item (i): `sw * (Lu - Lw) ≥ (1/8) * (sw - su)^2 / κ(u)`
  have hitem1 : (1 / 8 : T.carrier) * (sw - su) ^ 2 / kappaU (E u) ≤ sw * (Lu - Lw) := by
    have htu := (suppG_taylor_bounds (E u) (hF.hS11 u) (hF.hBeta u) hsu_lo hsw_lo_u (ε := 1 / 2) (by norm_num)).1
    have hmono := suppG_mono ((hF.hord u w).1 huw) sw
    have hhalf : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
      rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [hhalf] at htu
    have hGu' : suppG (E u) su = V₀ - su * Lu := hGu
    have hG'u' : suppG' (E u) su = -Lu := hG'u
    have hGw' : suppG (E w) sw = V₀ - sw * Lw := hGw
    rw [hGu', hG'u'] at htu
    have hrew : (1 - 1 / 2 : T.carrier) * (sw - su) ^ 2 / (4 * kappaU (E u)) =
        (1 / 8 : T.carrier) * (sw - su) ^ 2 / kappaU (E u) := by ring
    linarith
  -- Item (ii): `Lu ≤ rightY (E p)`
  have hitem2 : Lu ≤ rightY (E p) := by
    have hmono := suppG_mono ((hF.hord p u).1 hpu) su
    have hcvx := suppG_convex (E p) 0 su
    rw [suppG_zero, suppG'_zero, sub_zero] at hcvx
    have hVp_ge : V₀ ≤ rightV (E p) := rightV_mono ((hF.hord m₀ p).1 hm₀p)
    have hGu' : suppG (E u) su = V₀ - su * Lu := hGu
    have hmul : su * Lu ≤ su * rightY (E p) := by linarith
    exact le_of_mul_le_mul_left hmul hsu_pos
  -- Item (iii): `Lw > Y_*(p') - (V(p') - V₀) / sStar - sStar / (2 κ(p'))`
  have hitem3 : rightY (E p') - (rightV (E p') - V₀) / sStar - sStar / (2 * kappaU (E p')) < Lw := by
    have hcvx := suppG_convex (E w) sw sStar
    have hGw' : suppG (E w) sw = V₀ - sw * Lw := hGw
    have hG'w' : suppG' (E w) sw = -Lw := hG'w
    rw [hGw', hG'w'] at hcvx
    have h0p' : IsLittleO (0 : T.carrier) (sqrtU T (kappaU (E p'))) :=
      ⟨ne_of_gt (sqrtU_pos T hκp'), by simp [isInfinitesimal_zero]⟩
    have htp' := (suppG_taylor_bounds (E p') (hF.hS11 p') (hF.hBeta p') h0p' hsStar_lo_p' (ε := 1) one_pos).2
    rw [suppG_zero, suppG'_zero, sub_zero, map_one] at htp'
    have hineq : sStar * rightY (E p') - (rightV (E p') - V₀) - (1 + 1) * sStar ^ 2 / (4 * kappaU (E p')) <
        sStar * Lw := by linarith
    have hrew : sStar * (rightY (E p') - (rightV (E p') - V₀) / sStar - sStar / (2 * kappaU (E p'))) =
        sStar * rightY (E p') - (rightV (E p') - V₀) - (1 + 1) * sStar ^ 2 / (4 * kappaU (E p')) := by
      field_simp [ne_of_gt hsStar_pos, ne_of_gt hκp']; ring
    rw [← hrew] at hineq
    exact lt_of_mul_lt_mul_left hineq (le_of_lt hsStar_pos)
  -- Helper: `2 * (rightV (E u) - V₀) * κ(u) ≤ su ^ 2` (from `su / (2 sqrt(dVu κ(u))) ∈ 1 + m_T`)
  have hsu_sq_ge : 2 * (rightV (E u) - V₀) * kappaU (E u) ≤ su ^ 2 := by
    have h := hsu_rat (1 / 10) (by norm_num)
    rw [abs_le] at h
    have h10 : ofReal T (1 / 10 : ℝ) = (1 / 10 : T.carrier) := by
      rw [show (1 / 10 : ℝ) = ((1 / 10 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h10] at h
    set Su := 2 * sqrtU T ((rightV (E u) - V₀) * kappaU (E u))
    have hSu_pos : 0 < Su := mul_pos two_pos (sqrtU_pos T (mul_pos hdVu_pos hκu))
    have hge : (9 / 10 : T.carrier) * Su ≤ su := (le_div_iff₀ hSu_pos).1 (by linarith only [h.1])
    have hSu_sq : Su ^ 2 = 4 * (rightV (E u) - V₀) * kappaU (E u) := by
      simp only [Su, mul_pow, sqrtU_sq T (le_of_lt (mul_pos hdVu_pos hκu))]; ring
    have hsq1 : ((9 / 10 : T.carrier) * Su) ^ 2 ≤ su ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
    have hsq2 : 2 * (rightV (E u) - V₀) * kappaU (E u) ≤ ((9 / 10 : T.carrier) * Su) ^ 2 := by
      rw [mul_pow, hSu_sq]; nlinarith only [mul_pos hdVu_pos hκu]
    exact le_trans hsq2 hsq1
  -- Helper: `|Y_*(p) - Y_*(p')| ≪ su / κ(u)` via `rightY_diff_littleO_su`
  have hYpp'_lo : IsLittleO (rightY (E p) - rightY (E p')) (su / kappaU (E u)) := by
    have hp_lo := rightY_diff_littleO_su hF hm₀p hVu (by nlinarith only [hVp, hε₀_hi, hdVu_pos]) hκ_pu
    have hp'_lo := rightY_diff_littleO_su hF hm₀p' hVu (by nlinarith only [hVp', hε₀_hi, hdVu_pos]) hκ_p'u
    refine ⟨ne_of_gt (div_pos hsu_pos hκu), ?_⟩
    have hrew : (rightY (E p) - rightY (E p')) / (su / kappaU (E u)) =
        (rightY (E p) - rightY (E m₀)) / (su / kappaU (E u)) -
        (rightY (E p') - rightY (E m₀)) / (su / kappaU (E u)) := by ring
    rw [hrew]; exact hp_lo.2.sub hp'_lo.2
  -- Main slope-lock inequality: `∀ δ > 0, (sw - su)^2 ≤ (8 * ε₀ + δ) * (max su sw)^2`
  have hlock : ∀ δ : ℝ, 0 < δ → (sw - su) ^ 2 ≤ (8 * ε₀ + ofReal T δ) * (max su sw) ^ 2 := by
    intro δ hδ
    set M := max su sw
    have hM_pos : 0 < M := lt_of_lt_of_le hsu_pos (le_max_left su sw)
    have hsu_le_M : su ≤ M := le_max_left su sw
    have hsw_le_M : sw ≤ M := le_max_right su sw
    have hcomb : (1 / 8 : T.carrier) * (sw - su) ^ 2 / kappaU (E u) <
        sw * |rightY (E p) - rightY (E p')| +
        sw * ((rightV (E p') - V₀) / sStar) +
        sw * (sStar / (2 * kappaU (E p'))) := by
      have hdiff : Lu - Lw < |rightY (E p) - rightY (E p')| +
          (rightV (E p') - V₀) / sStar + sStar / (2 * kappaU (E p')) := by
        have h1 : rightY (E p) - rightY (E p') ≤ |rightY (E p) - rightY (E p')| := le_abs_self _
        linarith
      have hmul := mul_lt_mul_of_pos_left hdiff hsw_pos
      linarith
    have hδ16 : 0 < δ / 16 := by positivity
    have hY_bd : |rightY (E p) - rightY (E p')| ≤ ofReal T (δ / 16) * (su / kappaU (E u)) := by
      have h := hYpp'_lo.2 (δ / 16) hδ16
      rwa [abs_div, abs_of_pos (div_pos hsu_pos hκu), div_le_iff₀ (div_pos hsu_pos hκu)] at h
    have hκ_bd : kappaU (E u) / kappaU (E p') ≤ ofReal T (δ / 16) := by
      have h := hκ_p'u.2 (δ / 16) hδ16
      rwa [abs_of_pos (div_pos hκu hκp')] at h
    -- Multiply `hcomb` by `8 * κ(u)`
    have hmul8 := mul_lt_mul_of_pos_left hcomb (mul_pos (by norm_num : (0 : T.carrier) < 8) hκu)
    have hL : 8 * kappaU (E u) * ((1 / 8 : T.carrier) * (sw - su) ^ 2 / kappaU (E u)) = (sw - su) ^ 2 := by
      field_simp [ne_of_gt hκu]
    have hT1 : 8 * kappaU (E u) * (sw * |rightY (E p) - rightY (E p')|) ≤
        8 * ofReal T (δ / 16) * M ^ 2 := by
      have h1 : 8 * kappaU (E u) * (sw * |rightY (E p) - rightY (E p')|) ≤
          8 * kappaU (E u) * (sw * (ofReal T (δ / 16) * (su / kappaU (E u)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY_bd (le_of_lt hsw_pos)) (by positivity)
      have h2 : 8 * kappaU (E u) * (sw * (ofReal T (δ / 16) * (su / kappaU (E u)))) =
          8 * ofReal T (δ / 16) * (sw * su) := by field_simp [ne_of_gt hκu]
      have h3 : sw * su ≤ M ^ 2 := by rw [sq]; exact mul_le_mul hsw_le_M hsu_le_M (le_of_lt hsu_pos) (le_of_lt hM_pos)
      have hδT : 0 ≤ ofReal T (δ / 16) := by simpa [map_zero] using (ofReal_le_iff T).2 (le_of_lt hδ16)
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num : (0 : T.carrier) ≤ 8) hδT)
      linarith only [h1, h2, h4]
    have hT2 : 8 * kappaU (E u) * (sw * ((rightV (E p') - V₀) / sStar)) ≤ 8 * ε₀ * M ^ 2 := by
      have hrat_le : sw / sStar ≤ 2 := (div_le_iff₀ hsStar_pos).2 (by linarith only [hsStar_lo_bd])
      have h1 : 8 * kappaU (E u) * (sw * ((rightV (E p') - V₀) / sStar)) =
          8 * (sw / sStar) * ((rightV (E p') - V₀) * kappaU (E u)) := by ring
      rw [h1]
      have h2 : (rightV (E p') - V₀) * kappaU (E u) ≤ ε₀ * ((rightV (E u) - V₀) * kappaU (E u)) := by
        have hm := mul_le_mul_of_nonneg_right hVp' (le_of_lt hκu)
        linarith only [hm, show ε₀ * (rightV (E u) - V₀) * kappaU (E u) = ε₀ * ((rightV (E u) - V₀) * kappaU (E u)) by ring]
      have hnn : 0 ≤ (rightV (E p') - V₀) * kappaU (E u) :=
        mul_nonneg (sub_nonneg.2 (rightV_mono ((hF.hord m₀ p').1 hm₀p'))) (le_of_lt hκu)
      have h3a : 8 * (sw / sStar) * ((rightV (E p') - V₀) * kappaU (E u)) ≤
          16 * ((rightV (E p') - V₀) * kappaU (E u)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hrat_le]) hnn
      have h3b : 16 * ((rightV (E p') - V₀) * kappaU (E u)) ≤
          16 * (ε₀ * ((rightV (E u) - V₀) * kappaU (E u))) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
      have h4 : 16 * (ε₀ * ((rightV (E u) - V₀) * kappaU (E u))) ≤ 8 * ε₀ * su ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hsu_sq_ge (mul_nonneg (by norm_num : (0 : T.carrier) ≤ 8) hε₀_nn)
        linarith only [hm, show 8 * ε₀ * (2 * (rightV (E u) - V₀) * kappaU (E u)) =
          16 * (ε₀ * ((rightV (E u) - V₀) * kappaU (E u))) by ring]
      have h5 : 8 * ε₀ * su ^ 2 ≤ 8 * ε₀ * M ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hsu_pos) hsu_le_M 2) (mul_nonneg (by norm_num) hε₀_nn)
      linarith only [h3a, h3b, h4, h5]
    have hT3 : 8 * kappaU (E u) * (sw * (sStar / (2 * kappaU (E p')))) ≤
        8 * ofReal T (δ / 16) * M ^ 2 := by
      have h1 : 8 * kappaU (E u) * (sw * (sStar / (2 * kappaU (E p')))) =
          4 * (kappaU (E u) / kappaU (E p')) * (sw * sStar) := by
        field_simp [ne_of_gt hκp']; ring
      rw [h1]
      have h2 : sw * sStar ≤ 2 * sw ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hsStar_hi_bd (le_of_lt hsw_pos)
        linarith only [hm, show sw * (2 * sw) = 2 * sw ^ 2 by ring]
      have hδT : 0 ≤ ofReal T (δ / 16) := by simpa [map_zero] using (ofReal_le_iff T).2 (le_of_lt hδ16)
      have h3a : 4 * (kappaU (E u) / kappaU (E p')) * (sw * sStar) ≤
          4 * ofReal T (δ / 16) * (sw * sStar) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ_bd (by norm_num)) (le_of_lt (mul_pos hsw_pos hsStar_pos))
      have h3b : 4 * ofReal T (δ / 16) * (sw * sStar) ≤ 8 * ofReal T (δ / 16) * sw ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0 : T.carrier) ≤ 4) hδT)
        linarith only [hm, show 4 * ofReal T (δ / 16) * (2 * sw ^ 2) = 8 * ofReal T (δ / 16) * sw ^ 2 by ring]
      have h4 : 8 * ofReal T (δ / 16) * sw ^ 2 ≤ 8 * ofReal T (δ / 16) * M ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hsw_pos) hsw_le_M 2) (mul_nonneg (by norm_num) hδT)
      linarith only [h3a, h3b, h4]
    have hδ_sum : 8 * ofReal T (δ / 16) + 8 * ofReal T (δ / 16) = ofReal T δ := by
      have : (8 : T.carrier) = ofReal T 8 := by rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num
      rw [this, ← map_mul, ← map_add]; congr 1; ring
    have hsum : (sw - su) ^ 2 < (8 * ε₀ + ofReal T δ) * M ^ 2 := by
      rw [hL, mul_add, mul_add] at hmul8
      have hrew : 8 * ofReal T (δ / 16) * M ^ 2 + 8 * ε₀ * M ^ 2 + 8 * ofReal T (δ / 16) * M ^ 2 =
          (8 * ε₀ + (8 * ofReal T (δ / 16) + 8 * ofReal T (δ / 16))) * M ^ 2 := by ring
      rw [hδ_sum] at hrew
      linarith only [hmul8, hT1, hT2, hT3, hrew]
    exact le_of_lt hsum
  refine ⟨hlock, hitem2, ?_⟩
  -- Deduce `(1/2) * su ≤ sw ≤ 2 * su` from `hlock` at `δ = 1/100`, then refine Item (iii)
  have hband_uw : (1 / 2 : T.carrier) * su ≤ sw ∧ sw ≤ 2 * su := by
    have h := hlock (1 / 100) (by norm_num)
    have h100 : ofReal T (1 / 100 : ℝ) = (1 / 100 : T.carrier) := by
      rw [show (1 / 100 : ℝ) = ((1 / 100 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h100] at h
    have hcoef : 8 * ε₀ + 1 / 100 ≤ (1 / 4 : T.carrier) := by linarith only [hε₀_hi]
    have hsq : (sw - su) ^ 2 ≤ (1 / 4 : T.carrier) * (max su sw) ^ 2 :=
      le_trans h (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
    rcases le_total su sw with hle | hle
    · rw [max_eq_right hle] at hsq
      have hpos_m : 0 < sw := hsw_pos
      have habs : sw - su ≤ (1 / 2 : T.carrier) * sw := by
        have hrt := sqrtU_le_sqrtU T (show (sw - su) ^ 2 ≤ ((1 / 2 : T.carrier) * sw) ^ 2 by
          rw [mul_pow]; linarith only [hsq, show (1 / 2 : T.carrier) ^ 2 = 1 / 4 by norm_num])
        rwa [sqrtU_sq_eq_abs, sqrtU_sq_eq_abs, abs_of_nonneg (sub_nonneg.2 hle),
            abs_of_pos (mul_pos (by norm_num) hpos_m)] at hrt
      constructor <;> linarith only [hle, habs, hsu_pos]
    · rw [max_eq_left hle] at hsq
      have habs : su - sw ≤ (1 / 2 : T.carrier) * su := by
        have hrt := sqrtU_le_sqrtU T (show (su - sw) ^ 2 ≤ ((1 / 2 : T.carrier) * su) ^ 2 by
          rw [mul_pow]; linarith only [hsq, show (su - sw) ^ 2 = (sw - su) ^ 2 by ring,
            show (1 / 2 : T.carrier) ^ 2 = 1 / 4 by norm_num])
        rwa [sqrtU_sq_eq_abs, sqrtU_sq_eq_abs, abs_of_nonneg (sub_nonneg.2 hle),
            abs_of_pos (mul_pos (by norm_num) hsu_pos)] at hrt
      constructor <;> linarith only [hle, habs, hsu_pos]
  intro δ hδ
  have h1 : (rightV (E p') - V₀) / sStar ≤ 4 * ε₀ * (su / kappaU (E u)) := by
    have hsu4 : (1 / 4 : T.carrier) * su ≤ sStar := by linarith only [hsStar_lo_bd, hband_uw.1]
    have h1' : (rightV (E p') - V₀) / sStar ≤ (rightV (E p') - V₀) / ((1 / 4 : T.carrier) * su) :=
      div_le_div_of_nonneg_left (sub_nonneg.2 (rightV_mono ((hF.hord m₀ p').1 hm₀p')))
        (mul_pos (by norm_num) hsu_pos) hsu4
    have h2' : (rightV (E p') - V₀) / ((1 / 4 : T.carrier) * su) ≤ 4 * ε₀ * (su / kappaU (E u)) := by
      rw [div_le_iff₀ (mul_pos (by norm_num) hsu_pos)]
      have hrew : 4 * ε₀ * (su / kappaU (E u)) * ((1 / 4 : T.carrier) * su) =
          ε₀ * (su ^ 2 / kappaU (E u)) := by ring
      rw [hrew]
      have h3' : rightV (E u) - V₀ ≤ su ^ 2 / (2 * kappaU (E u)) :=
        (le_div_iff₀ (mul_pos two_pos hκu)).2 (by linarith only [hsu_sq_ge])
      have h4' : ε₀ * (rightV (E u) - V₀) ≤ ε₀ * (su ^ 2 / (2 * kappaU (E u))) :=
        mul_le_mul_of_nonneg_left h3' hε₀_nn
      have h5' : su ^ 2 / (2 * kappaU (E u)) ≤ su ^ 2 / kappaU (E u) := by
        have hnn : 0 ≤ su ^ 2 / kappaU (E u) := div_nonneg (sq_nonneg _) (le_of_lt hκu)
        linarith only [hnn, show su ^ 2 / (2 * kappaU (E u)) = (1 / 2 : T.carrier) * (su ^ 2 / kappaU (E u)) by ring]
      have h6' := mul_le_mul_of_nonneg_left h5' hε₀_nn
      linarith only [hVp', h4', h6']
    exact le_trans h1' h2'
  have h2 : sStar / (2 * kappaU (E p')) ≤ ofReal T δ * (su / kappaU (E u)) := by
    have hrat := hκ_p'u.2 (δ / 2) (half_pos hδ)
    rw [abs_of_pos (div_pos hκu hκp')] at hrat
    have hsu_ne : su ≠ 0 := ne_of_gt hsu_pos
    have hrew : sStar / (2 * kappaU (E p')) = (sStar / (2 * su)) * (kappaU (E u) / kappaU (E p')) * (su / kappaU (E u)) := by
      field_simp [hsu_ne, ne_of_gt hκu, ne_of_gt hκp']
    rw [hrew]
    have hle2 : sStar / (2 * su) ≤ 2 := (div_le_iff₀ (mul_pos two_pos hsu_pos)).2 (by linarith only [hsStar_hi_bd, hband_uw.2])
    have hδ2 : 2 * ofReal T (δ / 2) = ofReal T δ := by
      rw [show (2 : T.carrier) = ofReal T 2 by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num,
          ← map_mul]; congr 1; ring
    have hprod : (sStar / (2 * su)) * (kappaU (E u) / kappaU (E p')) ≤ ofReal T δ := by
      have hm1 := mul_le_mul_of_nonneg_right hle2 (le_of_lt (div_pos hκu hκp'))
      have hm2 := mul_le_mul_of_nonneg_left hrat (by norm_num : (0 : T.carrier) ≤ 2)
      linarith only [hm1, hm2, hδ2]
    exact mul_le_mul_of_nonneg_right hprod (le_of_lt (div_pos hsu_pos hκu))
  linarith only [hitem3, h1, h2, show (4 * ε₀ + ofReal T δ) * (su / kappaU (E u)) =
    4 * ε₀ * (su / kappaU (E u)) + ofReal T δ * (su / kappaU (E u)) by ring]

/-- Algebraic transfer of `(sw - su)^2 ≤ (8 ε₀ + δ) (max su sw)^2` across `1 + m_T` ratios. -/
lemma slope_lock_quad_transfer {T : UltraTree} {su sw Su Sw ε₀ : T.carrier}
    (hSu_pos : 0 < Su) (hSw_pos : 0 < Sw) (hε₀_nn : 0 ≤ ε₀)
    (hru : IsInfinitesimal (su / Su - 1)) (hrw : IsInfinitesimal (sw / Sw - 1))
    (hlock : ∀ δ : ℝ, 0 < δ → (sw - su) ^ 2 ≤ (8 * ε₀ + ofReal T δ) * (max su sw) ^ 2) :
    ∀ δ : ℝ, 0 < δ → (Sw - Su) ^ 2 ≤ (16 * ε₀ + ofReal T δ) * (max Su Sw) ^ 2 := by
  intro δ hδ
  set M := max Su Sw
  have hM_pos : 0 < M := lt_of_lt_of_le hSu_pos (le_max_left Su Sw)
  set η : ℝ := min (1 / 100) (δ / 32)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le1 : η ≤ 1 / 100 := min_le_left _ _
  have hη_le2 : η ≤ δ / 32 := min_le_right _ _
  have hru_bd := abs_le.1 (hru η hη_pos)
  have hrw_bd := abs_le.1 (hrw η hη_pos)
  have hηT_nn : 0 ≤ ofReal T η := by simpa [map_zero] using (ofReal_le_iff T).2 (le_of_lt hη_pos)
  have hdu : |su - Su| ≤ ofReal T η * M := by
    have h1 : |su / Su - 1| ≤ ofReal T η := abs_le.2 hru_bd
    have h2 : |su - Su| = |su / Su - 1| * Su := by
      calc |su - Su| = |(su / Su - 1) * Su| := by congr 1; field_simp [ne_of_gt hSu_pos]
        _ = |su / Su - 1| * |Su| := abs_mul _ _
        _ = |su / Su - 1| * Su := by rw [abs_of_pos hSu_pos]
    rw [h2]
    exact mul_le_mul h1 (le_max_left Su Sw) (le_of_lt hSu_pos) hηT_nn
  have hdw : |sw - Sw| ≤ ofReal T η * M := by
    have h1 : |sw / Sw - 1| ≤ ofReal T η := abs_le.2 hrw_bd
    have h2 : |sw - Sw| = |sw / Sw - 1| * Sw := by
      calc |sw - Sw| = |(sw / Sw - 1) * Sw| := by congr 1; field_simp [ne_of_gt hSw_pos]
        _ = |sw / Sw - 1| * |Sw| := abs_mul _ _
        _ = |sw / Sw - 1| * Sw := by rw [abs_of_pos hSw_pos]
    rw [h2]
    exact mul_le_mul h1 (le_max_right Su Sw) (le_of_lt hSw_pos) hηT_nn
  have hmax_le : max su sw ≤ (1 + ofReal T η) * M := by
    apply max_le
    · linarith only [le_abs_self (su - Su), hdu, le_max_left Su Sw]
    · linarith only [le_abs_self (sw - Sw), hdw, le_max_right Su Sw]
  have h1η_pos : (0 : T.carrier) < 1 - ofReal T η := by
    have : ofReal T η < 1 := by
      rw [← map_one (ofReal T)]
      exact (ofReal_lt_iff T).2 (lt_of_le_of_lt hη_le1 (by norm_num))
    linarith only [this]
  have hsu_nn : 0 ≤ su := by
    have hge : 1 - ofReal T η ≤ su / Su := by linarith only [hru_bd.1]
    have hmul := (le_div_iff₀ hSu_pos).1 hge
    linarith only [hmul, mul_pos h1η_pos hSu_pos]
  have hhl := hlock (δ / 4) (by positivity)
  have htri : |Sw - Su| ≤ |sw - su| + 2 * ofReal T η * M := by
    have h1 : Sw - Su = (sw - su) + ((Sw - sw) + (su - Su)) := by ring
    rw [h1]
    have h2 := abs_add_le (sw - su) ((Sw - sw) + (su - Su))
    have h3 := abs_add_le (Sw - sw) (su - Su)
    rw [abs_sub_comm Sw sw] at h3
    linarith only [h2, h3, hdu, hdw]
  have hsq_tri : (Sw - Su) ^ 2 ≤ (3 / 2 : T.carrier) * (sw - su) ^ 2 + 12 * (ofReal T η * M) ^ 2 := by
    rw [← sq_abs (Sw - Su), ← sq_abs (sw - su)]
    have hcs : (|sw - su| + 2 * ofReal T η * M) ^ 2 ≤
        (3 / 2 : T.carrier) * |sw - su| ^ 2 + 12 * (ofReal T η * M) ^ 2 := by
      have hnn := sq_nonneg (|sw - su| - 4 * ofReal T η * M)
      linarith only [hnn, show (3 / 2 : T.carrier) * |sw - su| ^ 2 + 12 * (ofReal T η * M) ^ 2 -
        (|sw - su| + 2 * ofReal T η * M) ^ 2 = (1 / 2 : T.carrier) * (|sw - su| - 4 * ofReal T η * M) ^ 2 by ring]
    exact le_trans (pow_le_pow_left₀ (abs_nonneg _) htri 2) hcs
  have hmax_sq : (max su sw) ^ 2 ≤ (1 + ofReal T η) ^ 2 * M ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (le_trans hsu_nn (le_max_left su sw)) hmax_le 2
  have hηT_le1 : ofReal T η ≤ (1 / 100 : T.carrier) := by
    have h := (ofReal_le_iff T).2 hη_le1
    have h100 : ofReal T (1 / 100 : ℝ) = (1 / 100 : T.carrier) := by
      rw [show (1 / 100 : ℝ) = ((1 / 100 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rwa [h100] at h
  have hηT_le2 : ofReal T η ≤ ofReal T δ / 32 := by
    have h := (ofReal_le_iff T).2 hη_le2
    have h32 : ofReal T (δ / 32) = ofReal T δ / 32 := by
      rw [map_div₀, show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num
    rwa [h32] at h
  have hδ4 : ofReal T (δ / 4) = ofReal T δ / 4 := by
    rw [map_div₀, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num
  rw [hδ4] at hhl
  have hδT_nn : 0 ≤ ofReal T δ := by simpa [map_zero] using (ofReal_le_iff T).2 (le_of_lt hδ)
  have h1η_sq : (1 + ofReal T η) ^ 2 ≤ (11 / 10 : T.carrier) := by
    have h1 := mul_le_mul hηT_le1 hηT_le1 hηT_nn (by norm_num)
    linarith only [h1, hηT_le1, show (1 + ofReal T η) ^ 2 = 1 + 2 * ofReal T η + ofReal T η * ofReal T η by ring]
  have hstep1 : (sw - su) ^ 2 ≤ (8 * ε₀ + ofReal T δ / 4) * ((11 / 10 : T.carrier) * M ^ 2) := by
    have hcoef_nn : 0 ≤ 8 * ε₀ + ofReal T δ / 4 := by linarith only [hε₀_nn, hδT_nn]
    exact le_trans hhl (mul_le_mul_of_nonneg_left (le_trans hmax_sq (mul_le_mul_of_nonneg_right h1η_sq (sq_nonneg M))) hcoef_nn)
  have hstep2 : 12 * (ofReal T η * M) ^ 2 ≤ (ofReal T δ / 4) * M ^ 2 := by
    rw [mul_pow, ← mul_assoc]
    have h1 : ofReal T η ^ 2 ≤ (1 / 100 : T.carrier) * (ofReal T δ / 32) := by
      rw [sq]; exact mul_le_mul hηT_le1 hηT_le2 hηT_nn (by norm_num)
    have h2 : 12 * ofReal T η ^ 2 ≤ ofReal T δ / 4 := by linarith only [h1, hδT_nn]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg M)
  have hstep1' : (3 / 2 : T.carrier) * (sw - su) ^ 2 ≤
      (16 * ε₀ + (3 / 4 : T.carrier) * ofReal T δ) * M ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hstep1 (by norm_num : (0 : T.carrier) ≤ 3 / 2)
    have h2 : (3 / 2 : T.carrier) * (8 * ε₀ + ofReal T δ / 4) * (11 / 10 : T.carrier) ≤
        16 * ε₀ + (3 / 4 : T.carrier) * ofReal T δ := by linarith only [hε₀_nn, hδT_nn]
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg M)
    linarith only [h1, h3, show (3 / 2 : T.carrier) * ((8 * ε₀ + ofReal T δ / 4) * ((11 / 10 : T.carrier) * M ^ 2)) =
      (3 / 2 : T.carrier) * (8 * ε₀ + ofReal T δ / 4) * (11 / 10 : T.carrier) * M ^ 2 by ring]
  linarith only [hsq_tri, hstep1', hstep2,
    show (16 * ε₀ + (3 / 4 : T.carrier) * ofReal T δ) * M ^ 2 + ofReal T δ / 4 * M ^ 2 =
      (16 * ε₀ + ofReal T δ) * M ^ 2 by ring]

/-- **Quantitative Slope-Lock (Unoriented)**: works for separating slope `sStar` of either sign,
yielding `(S_w - S_u)^2 ≤ (16 ε₀ + δ) * (max S_u S_w)^2` where `S_x = 2 sqrt((V(x) - V₀) κ(x))`. -/
lemma slope_lock_unoriented {T : UltraTree} {M : ℕ} {E : (Fin 3 → Fin M) → ShapeEllipseU T}
    (hF : FullDiamFamily T M E) {m₀ p p' u w : Fin 3 → Fin M}
    (hm₀p : m₀ ≤ p) (hm₀p' : m₀ ≤ p') (hpu : p ≤ u) (huw : u ≤ w)
    (hVu : rightV (E m₀) < rightV (E u))
    (hκ_pu : IsLittleO (kappaU (E u)) (kappaU (E p)))
    (hκ_p'u : IsLittleO (kappaU (E u)) (kappaU (E p')))
    (hκ_uw : IsLittleO (kappaU (E w)) (kappaU (E u)))
    {ε₀ : T.carrier} (hε₀_nn : 0 ≤ ε₀) (hε₀_hi : ε₀ ≤ (1 / 1000000 : T.carrier))
    (hVp : rightV (E p) - rightV (E m₀) ≤ ε₀ * (rightV (E u) - rightV (E m₀)))
    (hVp' : rightV (E p') - rightV (E m₀) ≤ ε₀ * (rightV (E u) - rightV (E m₀)))
    {sStar : T.carrier} (hsStar_lo : IsLittleO sStar (sqrtU T (kappaU (E w))))
    (hsep : suppG (E w) sStar < suppG (E p') sStar) :
    let V₀ := rightV (E m₀)
    let Su := 2 * sqrtU T ((rightV (E u) - V₀) * kappaU (E u))
    let Sw := 2 * sqrtU T ((rightV (E w) - V₀) * kappaU (E w))
    ∀ δ : ℝ, 0 < δ → (Sw - Su) ^ 2 ≤ (16 * ε₀ + ofReal T δ) * (max Su Sw) ^ 2 := by
  set V₀ := rightV (E m₀)
  set Su := 2 * sqrtU T ((rightV (E u) - V₀) * kappaU (E u))
  set Sw := 2 * sqrtU T ((rightV (E w) - V₀) * kappaU (E w))
  have hdVu_pos : 0 < rightV (E u) - V₀ := sub_pos.2 hVu
  have hVw : V₀ < rightV (E w) := lt_of_lt_of_le hVu (rightV_mono ((hF.hord u w).1 huw))
  have hdVw_pos : 0 < rightV (E w) - V₀ := sub_pos.2 hVw
  have hSu_pos : 0 < Su := mul_pos two_pos (sqrtU_pos T (mul_pos hdVu_pos (kappaU_pos (E u))))
  have hSw_pos : 0 < Sw := mul_pos two_pos (sqrtU_pos T (mul_pos hdVw_pos (kappaU_pos (E w))))
  -- Show `sStar ≠ 0`
  have hVu_le_w : rightV (E u) ≤ rightV (E w) := rightV_mono ((hF.hord u w).1 huw)
  have hs_ne : sStar ≠ 0 := by
    intro h0; subst h0; rw [suppG_zero, suppG_zero] at hsep
    have h1 : rightV (E p') - V₀ ≤ ε₀ * (rightV (E w) - V₀) :=
      le_trans hVp' (mul_le_mul_of_nonneg_left (by linarith only [hVu_le_w]) hε₀_nn)
    have h2 : ε₀ * (rightV (E w) - V₀) < rightV (E w) - V₀ := by
      have : ε₀ < 1 := by linarith only [hε₀_hi]
      nlinarith only [this, hdVw_pos]
    linarith only [h1, h2, hsep]
  -- Transfer `slope_lock_oriented` from `E` (if `sStar > 0`) or `reflectY ∘ E` (if `sStar < 0`)
  have hex : ∃ (su sw : T.carrier),
      IsInfinitesimal (su / Su - 1) ∧ IsInfinitesimal (sw / Sw - 1) ∧
      ∀ δ : ℝ, 0 < δ → (sw - su) ^ 2 ≤ (8 * ε₀ + ofReal T δ) * (max su sw) ^ 2 := by
    rcases lt_or_gt_of_ne hs_ne with hneg | hpos
    · have hF' := hF.reflect
      have hsep' : suppG (reflectY (E w)) (-sStar) < suppG (reflectY (E p')) (-sStar) := by
        simpa [reflectY_suppG] using hsep
      have hlo' : IsLittleO (-sStar) (sqrtU T (kappaU (reflectY (E w)))) := by
        rw [reflectY_kappaU]; exact ⟨hsStar_lo.1, by rw [neg_div]; exact hsStar_lo.2.neg⟩
      have hor := slope_lock_oriented hF' hm₀p hm₀p' hpu huw
        (by simpa [reflectY_rightV] using hVu)
        (by simpa [reflectY_kappaU] using hκ_pu)
        (by simpa [reflectY_kappaU] using hκ_p'u)
        (by simpa [reflectY_kappaU] using hκ_uw)
        hε₀_nn hε₀_hi
        (by simpa [reflectY_rightV] using hVp)
        (by simpa [reflectY_rightV] using hVp')
        (neg_pos.2 hneg) hlo' hsep'
      obtain ⟨_, _, _, hru, _⟩ := exitSlope_props (reflectY (E u)) (hF'.hS11 u) (hF'.hBeta u)
        (by simpa [reflectY_rightV] using hdVu_pos) (by simpa [reflectY_rightV] using hF.hV_inf m₀ u)
      obtain ⟨_, _, _, hrw, _⟩ := exitSlope_props (reflectY (E w)) (hF'.hS11 w) (hF'.hBeta w)
        (by simpa [reflectY_rightV] using hdVw_pos) (by simpa [reflectY_rightV] using hF.hV_inf m₀ w)
      rw [reflectY_rightV, reflectY_kappaU] at hru hrw
      exact ⟨exitSlope (reflectY (E u)) V₀, exitSlope (reflectY (E w)) V₀, hru, hrw,
        by simpa [reflectY_rightV] using hor.1⟩
    · have hor := slope_lock_oriented hF hm₀p hm₀p' hpu huw hVu hκ_pu hκ_p'u hκ_uw
        hε₀_nn hε₀_hi hVp hVp' hpos hsStar_lo hsep
      obtain ⟨_, _, _, hru, _⟩ := exitSlope_props (E u) (hF.hS11 u) (hF.hBeta u) hdVu_pos (hF.hV_inf m₀ u)
      obtain ⟨_, _, _, hrw, _⟩ := exitSlope_props (E w) (hF.hS11 w) (hF.hBeta w) hdVw_pos (hF.hV_inf m₀ w)
      exact ⟨exitSlope (E u) V₀, exitSlope (E w) V₀, hru, hrw, hor.1⟩
  obtain ⟨su, sw, hru, hrw, hlock⟩ := hex
  exact slope_lock_quad_transfer hSu_pos hSw_pos hε₀_nn hru hrw hlock

/-- Factor-10 growth across `k + 1` steps (`k ≥ 0`):
`10^(k + 1) * step(x, t) ≤ step(x', t + k + 1)` for ANY `x, x'`. -/
lemma factor10_step_iter_succ {T : UltraTree} {M : ℕ} {f : (Fin 3 → Fin M) → T.carrier} {jV : Fin 3}
    (hg : IsFactor10Growing T M f jV) :
    ∀ (k : ℕ) (x x' : Fin 3 → Fin M) (t : ℕ) (ht1 : t + 1 < M) (htk : t + k + 2 < M),
      (10 : T.carrier) ^ (k + 1) *
        (f (Function.update x jV ⟨t + 1, ht1⟩) - f (Function.update x jV ⟨t, by omega⟩)) ≤
      f (Function.update x' jV ⟨t + k + 2, htk⟩) - f (Function.update x' jV ⟨t + k + 1, by omega⟩) := by
  intro k
  induction k with
  | zero =>
    intro x x' t ht1 htk
    simpa [pow_one] using hg.2 x x' ⟨t, by omega⟩ ht1 htk
  | succ k ihk =>
    intro x x' t ht1 htk
    have h1 := ihk x x' t ht1 (by omega)
    have h2 := hg.2 x' x' ⟨t + k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h10 : (10 : T.carrier) ^ (k + 1 + 1) = 10 * (10 : T.carrier) ^ (k + 1) := by ring
    rw [h10, mul_assoc]
    have h1' := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : T.carrier) ≤ 10)
    have h2' : f (Function.update x' jV ⟨t + (k + 1) + 2, htk⟩) -
        f (Function.update x' jV ⟨t + (k + 1) + 1, by omega⟩) =
        f (Function.update x' jV ⟨(⟨t + k + 1, by omega⟩ : Fin M).1 + 2, by dsimp; omega⟩) -
        f (Function.update x' jV ⟨(⟨t + k + 1, by omega⟩ : Fin M).1 + 1, by dsimp; omega⟩) := by rfl
    have h1'' : f (Function.update x' jV ⟨t + k + 2, by omega⟩) -
        f (Function.update x' jV ⟨t + k + 1, by omega⟩) =
        f (Function.update x' jV ⟨(⟨t + k + 1, by omega⟩ : Fin M).1 + 1, by dsimp; omega⟩) -
        f (Function.update x' jV ⟨t + k + 1, by omega⟩) := by rfl
    linarith only [h1', h2, h2', h1'']

/-- **Step 2(a)**: If `rightV` is factor-10 growing along `jV` on `[M₂]^3` (`M₂ ≥ 16`), then `jV = 2`. -/
lemma step2_force_jV_eq_two {T : UltraTree} {M₂ : ℕ} (hM₂ : 16 ≤ M₂)
    {E : (Fin 3 → Fin M₂) → ShapeEllipseU T}
    (hF : FullDiamFamily T M₂ E) {jV : Fin 3}
    (hg : IsFactor10Growing T M₂ (fun x => rightV (E x)) jV) :
    jV = 2 := by
  by_contra hne
  -- Symmetric construction for `jV = 0` (`b = 1`) and `jV = 1` (`b = 0`)
  let b : Fin 3 := if jV = 0 then 1 else 0
  have hbj : b ≠ jV := by fin_cases jV <;> simp [b]
  have hb2 : b ≠ 2 := by fin_cases jV <;> simp [b]
  have hj2 : jV ≠ 2 := hne
  let mkPt : Fin M₂ → Fin M₂ → Fin M₂ → (Fin 3 → Fin M₂) := fun aj ab a2 i =>
    if i = jV then aj else if i = b then ab else a2
  have hmk_j : ∀ aj ab a2, mkPt aj ab a2 jV = aj := fun aj ab a2 => by simp [mkPt]
  have hmk_b : ∀ aj ab a2, mkPt aj ab a2 b = ab := fun aj ab a2 => by simp [mkPt, hbj]
  have hmk_2 : ∀ aj ab a2, mkPt aj ab a2 2 = a2 := fun aj ab a2 => by simp [mkPt, hj2.symm, hb2.symm]
  have hmk_le : ∀ {aj₁ ab₁ a2₁ aj₂ ab₂ a2₂ : Fin M₂},
      aj₁ ≤ aj₂ → ab₁ ≤ ab₂ → a2₁ ≤ a2₂ → mkPt aj₁ ab₁ a2₁ ≤ mkPt aj₂ ab₂ a2₂ := by
    intro aj₁ ab₁ a2₁ aj₂ ab₂ a2₂ h1 h2 h3 i
    simp only [mkPt]; split_ifs <;> assumption
  let m₀ := mkPt ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩
  let p' := mkPt ⟨1, by omega⟩ ⟨M₂ - 1, by omega⟩ ⟨0, by omega⟩
  let u  := mkPt ⟨11, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩
  let w₁ := mkPt ⟨12, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
  let w₂ := mkPt ⟨13, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩
  -- `ε₀ = 1 / 10^8` bound: `V(p') - V(m₀) ≤ 10⁻⁸ * (V(u) - V(m₀))`
  have hV_eps : rightV (E p') - rightV (E m₀) ≤ (1 / 100000000 : T.carrier) * (rightV (E u) - rightV (E m₀)) := by
    have hst := factor10_step_iter_succ hg 7 m₀ u 1 (by omega) (by omega)
    have hm₀_1 : Function.update m₀ jV ⟨1, by omega⟩ = m₀ := by
      ext i
      by_cases hi : i = jV
      · subst hi; simp [m₀, hmk_j]
      · simp [hi]
    have h1 : rightV (E p') < rightV (E (Function.update m₀ jV ⟨2, by omega⟩)) :=
      hg.1 p' _ (by simp [p', hmk_j])
    have h2 : rightV (E m₀) < rightV (E (Function.update u jV ⟨9, by omega⟩)) :=
      hg.1 m₀ _ (by simp [m₀, hmk_j])
    have h3 : rightV (E (Function.update u jV ⟨10, by omega⟩)) < rightV (E u) :=
      hg.1 _ u (by simp [u, hmk_j])
    rw [hm₀_1] at hst
    have hpow : (10 : T.carrier) ^ (7 + 1) = 100000000 := by norm_num
    rw [hpow] at hst
    have hstep_le : rightV (E (Function.update u jV ⟨10, by omega⟩)) -
        rightV (E (Function.update u jV ⟨9, by omega⟩)) ≤ rightV (E u) - rightV (E m₀) := by linarith
    have hpos : rightV (E p') - rightV (E m₀) ≤ rightV (E (Function.update m₀ jV ⟨2, by omega⟩)) - rightV (E m₀) := by linarith
    linarith
  have hVu : rightV (E m₀) < rightV (E u) := hg.1 m₀ u (by simp [m₀, u, hmk_j])
  have hband_w : ∀ (w : Fin 3 → Fin M₂), u ≤ w → w b = ⟨2, by omega⟩ → (1 : ℕ) < (w 2).1 →
      (1 / 4 : T.carrier) * ((rightV (E u) - rightV (E m₀)) * kappaU (E u)) ≤
        (rightV (E w) - rightV (E m₀)) * kappaU (E w) ∧
      (rightV (E w) - rightV (E m₀)) * kappaU (E w) ≤
        4 * ((rightV (E u) - rightV (E m₀)) * kappaU (E u)) := by
    intro w huw hwb hw2
    have hp'w2 : p' 2 < w 2 := by dsimp only [p']; rw [hmk_2]; exact Fin.lt_def.2 (by dsimp; omega)
    have hm₀u_le : m₀ ≤ u := hmk_le (Fin.le_def.2 (by dsimp; omega)) (Fin.le_def.2 (by dsimp; omega)) (Fin.le_def.2 (by dsimp; omega))
    have hm₀p'_le : m₀ ≤ p' := hmk_le le_rfl (Fin.le_def.2 (by dsimp; omega)) le_rfl
    have hp'w_low : (w 0 < p' 0 ∧ p' 1 ≤ w 1) ∨ (w 1 < p' 1 ∧ p' 0 ≤ w 0) := by
      fin_cases jV
      · right
        have h0 : m₀ 0 ≤ w 0 := le_trans hm₀u_le huw 0
        have hp'0 : p' 0 = m₀ 0 := by simp [p', m₀, mkPt]
        have hw1 : w 1 = ⟨2, by omega⟩ := hwb
        have hp'1 : p' 1 = ⟨M₂ - 1, by omega⟩ := by simp [p', mkPt, b]
        exact ⟨by rw [hw1, hp'1]; exact Fin.lt_def.2 (by dsimp; omega), by rw [hp'0]; exact h0⟩
      · left
        have h1 : m₀ 1 ≤ w 1 := le_trans hm₀u_le huw 1
        have hp'1 : p' 1 = m₀ 1 := by simp [p', m₀, mkPt]
        have hw0 : w 0 = ⟨2, by omega⟩ := hwb
        have hp'0 : p' 0 = ⟨M₂ - 1, by omega⟩ := by simp [p', mkPt, b]
        exact ⟨by rw [hw0, hp'0]; exact Fin.lt_def.2 (by dsimp; omega), by rw [hp'1]; exact h1⟩
      · exact absurd rfl hne
    have hVp'w : rightV (E p') ≤ rightV (E w) :=
      le_trans (le_of_lt (hg.1 p' u (by simp [p', u, hmk_j]))) (rightV_mono ((hF.hord u w).1 huw))
    obtain ⟨sStar, hsStar, hsep⟩ := hF.hSep p' w hp'w2 hp'w_low hVp'w
    have hlock := slope_lock_unoriented hF le_rfl hm₀p'_le hm₀u_le huw hVu
      (hF.kappa_x3 (by dsimp only [m₀, u]; rw [hmk_2, hmk_2]; exact Fin.lt_def.2 (by dsimp; omega)))
      (hF.kappa_x3 (by dsimp only [p', u]; rw [hmk_2, hmk_2]; exact Fin.lt_def.2 (by dsimp; omega)))
      (hF.kappa_x3 (by dsimp only [u]; rw [hmk_2]; exact Fin.lt_def.2 hw2))
      (by norm_num : (0 : T.carrier) ≤ 1 / 100000000) (by norm_num)
      (by rw [sub_self]; positivity) hV_eps hsStar hsep (1 / 100) (by norm_num)
    have h100 : ofReal T (1 / 100 : ℝ) = (1 / 100 : T.carrier) := by
      rw [show (1 / 100 : ℝ) = ((1 / 100 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h100] at hlock
    set Su := 2 * sqrtU T ((rightV (E u) - rightV (E m₀)) * kappaU (E u))
    set Sw := 2 * sqrtU T ((rightV (E w) - rightV (E m₀)) * kappaU (E w))
    have hSu_pos : 0 < Su := mul_pos two_pos (sqrtU_pos T (mul_pos (sub_pos.2 hVu) (kappaU_pos (E u))))
    have hVw : rightV (E m₀) < rightV (E w) := lt_of_lt_of_le hVu (rightV_mono ((hF.hord u w).1 huw))
    have hSw_pos : 0 < Sw := mul_pos two_pos (sqrtU_pos T (mul_pos (sub_pos.2 hVw) (kappaU_pos (E w))))
    have hcoef : 16 * (1 / 100000000 : T.carrier) + 1 / 100 ≤ 1 / 4 := by norm_num
    have hsq : (Sw - Su) ^ 2 ≤ (1 / 4 : T.carrier) * (max Su Sw) ^ 2 :=
      le_trans hlock (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
    have hband : (1 / 2 : T.carrier) * Su ≤ Sw ∧ Sw ≤ 2 * Su := by
      rcases le_total Su Sw with hle | hle
      · rw [max_eq_right hle] at hsq; constructor <;> nlinarith
      · rw [max_eq_left hle] at hsq; constructor <;> nlinarith
    have hSu_sq : Su ^ 2 = 4 * ((rightV (E u) - rightV (E m₀)) * kappaU (E u)) := by
      simp only [Su, mul_pow, sqrtU_sq T (le_of_lt (mul_pos (sub_pos.2 hVu) (kappaU_pos (E u))))]; ring
    have hSw_sq : Sw ^ 2 = 4 * ((rightV (E w) - rightV (E m₀)) * kappaU (E w)) := by
      simp only [Sw, mul_pow, sqrtU_sq T (le_of_lt (mul_pos (sub_pos.2 hVw) (kappaU_pos (E w))))]; ring
    constructor <;> nlinarith
  have hw1 := (hband_w w₁ (hmk_le (Fin.le_def.2 (by dsimp; omega)) (Fin.le_def.2 (by dsimp; omega)) (Fin.le_def.2 (by dsimp; omega)))
    (hmk_b _ _ _) (by dsimp only [w₁]; rw [hmk_2]; dsimp; omega)).1
  have hw2 := (hband_w w₂ (hmk_le (Fin.le_def.2 (by dsimp; omega)) (Fin.le_def.2 (by dsimp; omega)) (Fin.le_def.2 (by dsimp; omega)))
    (hmk_b _ _ _) (by dsimp only [w₂]; rw [hmk_2]; dsimp; omega)).2
  have hκ12 : IsLittleO (kappaU (E w₁)) (kappaU (E w₂)) := hF.kappa_x3 (by simp [w₁, w₂, hmk_2])
  have hrat : kappaU (E w₁) / kappaU (E w₂) ≤ (1 / 32 : T.carrier) := by
    have h := hκ12.2 (1 / 32) (by norm_num)
    rw [abs_of_pos (div_pos (kappaU_pos _) (kappaU_pos _))] at h
    have h32 : ofReal T (1 / 32 : ℝ) = (1 / 32 : T.carrier) := by
      rw [show (1 / 32 : ℝ) = ((1 / 32 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rwa [h32] at h
  have hκ_ineq : 32 * kappaU (E w₁) ≤ kappaU (E w₂) := by
    have := (div_le_iff₀ (kappaU_pos (E w₂))).1 hrat; linarith
  have hV_gt : rightV (E w₂) < rightV (E w₁) := by
    have hVw₂ : 0 < rightV (E w₂) - rightV (E m₀) := sub_pos.2 (hg.1 m₀ w₂ (by simp [m₀, w₂, hmk_j]))
    have h1 : (rightV (E w₂) - rightV (E m₀)) * kappaU (E w₂) ≤
        16 * ((rightV (E w₁) - rightV (E m₀)) * kappaU (E w₁)) := by linarith
    have h2 : (rightV (E w₂) - rightV (E m₀)) * (32 * kappaU (E w₁)) ≤
        (rightV (E w₂) - rightV (E m₀)) * kappaU (E w₂) :=
      mul_le_mul_of_nonneg_left hκ_ineq (le_of_lt hVw₂)
    have h3 : 2 * (rightV (E w₂) - rightV (E m₀)) * kappaU (E w₁) ≤
        (rightV (E w₁) - rightV (E m₀)) * kappaU (E w₁) := by linarith
    have h4 := le_of_mul_le_mul_right h3 (kappaU_pos (E w₁))
    linarith
  have hV_lt : rightV (E w₁) < rightV (E w₂) := hg.1 w₁ w₂ (by simp [w₁, w₂, hmk_j])
  linarith

/-- Helper: `exitU e V₀ - exitL e V₀ ≥ (1 / 2) * (exitSlope e V₀ / kappaU e)` under full-diameter
asymptotics. -/
lemma exitU_sub_exitL_ge {T : UltraTree} (e : ShapeEllipseU T) {V₀ : T.carrier}
    (hs11 : IsInfinitesimal (e.s11 - 1))
    (hbeta : IsFinite (e.s12 / e.s11 * sqrtU T (kappaU e)))
    (hu_pos : 0 < rightV e - V₀) (hu_inf : IsInfinitesimal (rightV e - V₀)) :
    (1 / 2 : T.carrier) * (exitSlope e V₀ / kappaU e) ≤ exitU e V₀ - exitL e V₀ := by
  set a := sqrtU T e.s11
  set u := rightV e - V₀
  have ha_pos : 0 < a := sqrtU_pos T e.hs11
  have ha_sq : a ^ 2 = e.s11 := sqrtU_sq T (le_of_lt e.hs11)
  have ha_inf : IsInfinitesimal (a - 1) := isInfinitesimal_sqrtU_sub_one (le_of_lt e.hs11) hs11
  have ha_ge : (1 / 2 : T.carrier) ≤ a := by
    have h := ha_inf (1 / 2) (by norm_num)
    rw [abs_le] at h
    have h2 : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
      rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h2] at h; linarith
  have hu_lt : u < a / 2 := by
    have h := hu_inf (1 / 8) (by norm_num)
    rw [abs_of_pos hu_pos] at h
    have h8 : ofReal T (1 / 8 : ℝ) = (1 / 8 : T.carrier) := by
      rw [show (1 / 8 : ℝ) = ((1 / 8 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h8] at h; linarith
  have hdiff : exitU e V₀ - exitL e V₀ = 2 * sqrtU T ((e.det / e.s11) * (1 - (V₀ - e.cx) ^ 2 / e.s11)) := by
    simp only [exitU, exitL]; ring
  rw [hdiff]
  obtain ⟨hsp_pos, _, _, hrat, _⟩ := exitSlope_props e hs11 hbeta hu_pos hu_inf
  have hrat_bd := hrat (1 / 10) (by norm_num)
  rw [abs_le] at hrat_bd
  have h10 : ofReal T (1 / 10 : ℝ) = (1 / 10 : T.carrier) := by
    rw [show (1 / 10 : ℝ) = ((1 / 10 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
  rw [h10] at hrat_bd
  have hSw_pos : 0 < 2 * sqrtU T (u * kappaU e) := mul_pos two_pos (sqrtU_pos T (mul_pos hu_pos (kappaU_pos e)))
  have hsp_le : exitSlope e V₀ ≤ (11 / 10 : T.carrier) * (2 * sqrtU T (u * kappaU e)) :=
    (div_le_iff₀ hSw_pos).1 (by linarith)
  have hsq_le : ((1 / 2 : T.carrier) * (exitSlope e V₀ / kappaU e)) ^ 2 ≤
      (2 * sqrtU T ((e.det / e.s11) * (1 - (V₀ - e.cx) ^ 2 / e.s11))) ^ 2 := by
    have hx₀ : V₀ - e.cx = a - u := by simp only [u, rightV, a]; ring
    have h1sub : 1 - (V₀ - e.cx) ^ 2 / e.s11 = u * (2 * a - u) / e.s11 := by
      rw [hx₀, ← ha_sq]; field_simp [ne_of_gt ha_pos]; ring
    have hnn : 0 ≤ (e.det / e.s11) * (1 - (V₀ - e.cx) ^ 2 / e.s11) := by
      rw [h1sub]; exact mul_nonneg (div_nonneg (le_of_lt e.det_pos) (le_of_lt e.hs11))
        (div_nonneg (mul_nonneg (le_of_lt hu_pos) (by linarith)) (le_of_lt e.hs11))
    have hL : ((1 / 2 : T.carrier) * (exitSlope e V₀ / kappaU e)) ^ 2 ≤
        (11 / 10 : T.carrier) ^ 2 * (u / kappaU e) := by
      have h1 : (1 / 2 : T.carrier) * (exitSlope e V₀ / kappaU e) ≤
          (11 / 10 : T.carrier) * (sqrtU T (u * kappaU e) / kappaU e) := by
        have hdiv := div_le_div_of_nonneg_right hsp_le (le_of_lt (kappaU_pos e))
        have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : T.carrier) ≤ 1 / 2)
        have hrew : (1 / 2 : T.carrier) * ((11 / 10 : T.carrier) * (2 * sqrtU T (u * kappaU e)) / kappaU e) =
            (11 / 10 : T.carrier) * (sqrtU T (u * kappaU e) / kappaU e) := by ring
        linarith only [hmul, hrew]
      have h2 := pow_le_pow_left₀ (mul_nonneg (by norm_num) (le_of_lt (div_pos hsp_pos (kappaU_pos e)))) h1 2
      have h3 : ((11 / 10 : T.carrier) * (sqrtU T (u * kappaU e) / kappaU e)) ^ 2 =
          (11 / 10 : T.carrier) ^ 2 * (u / kappaU e) := by
        rw [mul_pow]
        congr 1
        rw [div_pow, sqrtU_sq T (le_of_lt (mul_pos hu_pos (kappaU_pos e)))]
        field_simp [ne_of_gt (kappaU_pos e)]
      linarith only [h2, h3]
    have hR : (2 * sqrtU T ((e.det / e.s11) * (1 - (V₀ - e.cx) ^ 2 / e.s11))) ^ 2 =
        (2 - u / a) * (2 * u / kappaU e) := by
      rw [mul_pow, sqrtU_sq T hnn, h1sub]
      have hκ_eq : kappaU e = a ^ 3 / (2 * e.det) := rfl
      rw [hκ_eq, ← ha_sq]
      field_simp [ne_of_gt ha_pos, ne_of_gt e.det_pos]
    rw [hR]
    have h2u : (3 / 2 : T.carrier) ≤ 2 - u / a := by
      have : u / a < 1 / 2 := (div_lt_iff₀ ha_pos).2 (by linarith only [hu_lt])
      linarith only [this]
    have huk_pos : 0 < u / kappaU e := div_pos hu_pos (kappaU_pos e)
    have hfin : (11 / 10 : T.carrier) ^ 2 * (u / kappaU e) ≤ (2 - u / a) * (2 * u / kappaU e) := by
      have h1 : (11 / 10 : T.carrier) ^ 2 ≤ (2 - u / a) * 2 := by linarith only [h2u]
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt huk_pos)
      linarith only [h2, show (2 - u / a) * 2 * (u / kappaU e) = (2 - u / a) * (2 * u / kappaU e) by ring]
    exact le_trans hL hfin
  nlinarith [div_pos hsp_pos (kappaU_pos e), sqrtU_nonneg T ((e.det / e.s11) * (1 - (V₀ - e.cx) ^ 2 / e.s11))]

/-- Helper: Pass 1 finite-ratio bootstrap proving that `ε₀ = (V(p') - V(m₀)) / (V(u) - V(m₀))`
at `m₀ = (0, 0, 10), p' = (M₂ - 2, 0, 10), u = (1, 1, 11)` is infinitesimal. -/
lemma step2_pass1_eps_inf {T : UltraTree} {M₂ : ℕ} (hM₂ : 20 ≤ M₂)
    {E : (Fin 3 → Fin M₂) → ShapeEllipseU T}
    (hF : FullDiamFamily T M₂ E)
    (hg : IsFactor10Growing T M₂ (fun x => rightV (E x)) 2) :
    let m₀ : Fin 3 → Fin M₂ := ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩]
    let p' : Fin 3 → Fin M₂ := ![⟨M₂ - 2, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩]
    let u  : Fin 3 → Fin M₂ := ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨11, by omega⟩]
    IsInfinitesimal ((rightV (E p') - rightV (E m₀)) / (rightV (E u) - rightV (E m₀))) := by
  let m0 : Fin 3 → Fin M₂ := ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
  let p'0 : Fin 3 → Fin M₂ := ![⟨M₂ - 1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
  let u0 : Fin 3 → Fin M₂ := ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨9, by omega⟩]
  have hVu0 : rightV (E m0) < rightV (E u0) := hg.1 m0 u0 (Fin.lt_def.2 (by dsimp [m0, u0]; omega))
  have hVp'0 : rightV (E p'0) - rightV (E m0) ≤ (1 / 100000000 : T.carrier) * (rightV (E u0) - rightV (E m0)) := by
    have hst := factor10_step_iter_succ hg 7 m0 u0 0 (by omega) (by omega)
    have hm0_0 : Function.update m0 2 ⟨0, by omega⟩ = m0 := by
      ext i; fin_cases i <;> simp [m0]
    have h1 : rightV (E p'0) < rightV (E (Function.update m0 2 ⟨1, by omega⟩)) :=
      hg.1 p'0 _ (Fin.lt_def.2 (by simp [p'0]))
    have h2 : rightV (E m0) < rightV (E (Function.update u0 2 ⟨8, by omega⟩)) :=
      hg.1 m0 _ (Fin.lt_def.2 (by simp [m0]))
    have h3 : rightV (E (Function.update u0 2 ⟨9, by omega⟩)) = rightV (E u0) := by
      congr 2; ext i; fin_cases i <;> simp [u0]
    rw [hm0_0] at hst
    have hpow : (10 : T.carrier) ^ (7 + 1) = 100000000 := by norm_num
    rw [hpow, h3] at hst
    linarith only [hst, h1, h2]
  have hpass1 : ∀ z : Fin 3 → Fin M₂, (z 0).1 ≤ M₂ - 2 → 10 ≤ (z 2).1 →
      (1 / 4 : T.carrier) * ((rightV (E u0) - rightV (E m0)) * kappaU (E u0)) ≤
        (rightV (E z) - rightV (E m0)) * kappaU (E z) ∧
      (rightV (E z) - rightV (E m0)) * kappaU (E z) ≤
        4 * ((rightV (E u0) - rightV (E m0)) * kappaU (E u0)) := by
    intro z hz0 hz2
    have hu0z : u0 ≤ z := fin3_le_of_coords (Fin.le_def.2 (by dsimp [u0]; omega)) (Fin.le_def.2 (by dsimp [u0]; omega)) (Fin.le_def.2 (by dsimp [u0]; omega))
    have hp'0z2 : p'0 2 < z 2 := Fin.lt_def.2 (by dsimp [p'0]; omega)
    have hp'0z_low : (z 0 < p'0 0 ∧ p'0 1 ≤ z 1) ∨ (z 1 < p'0 1 ∧ p'0 0 ≤ z 0) :=
      Or.inl ⟨Fin.lt_def.2 (by dsimp [p'0]; omega), Fin.le_def.2 (by dsimp [p'0]; omega)⟩
    have hVz : rightV (E p'0) ≤ rightV (E z) := le_of_lt (hg.1 p'0 z hp'0z2)
    obtain ⟨sStar, hsStar, hsep⟩ := hF.hSep p'0 z hp'0z2 hp'0z_low hVz
    have hm0p'0 : m0 ≤ p'0 := fin3_le_of_coords (Fin.le_def.2 (by dsimp [m0, p'0]; omega)) (Fin.le_def.2 (by dsimp [m0, p'0]; omega)) (Fin.le_def.2 (by dsimp [m0, p'0]; omega))
    have hm0u0 : m0 ≤ u0 := fin3_le_of_coords (Fin.le_def.2 (by dsimp [m0, u0]; omega)) (Fin.le_def.2 (by dsimp [m0, u0]; omega)) (Fin.le_def.2 (by dsimp [m0, u0]; omega))
    have hlock := slope_lock_unoriented hF le_rfl hm0p'0 hm0u0 hu0z hVu0
      (hF.kappa_x3 (Fin.lt_def.2 (by dsimp [m0, u0]; omega)))
      (hF.kappa_x3 (Fin.lt_def.2 (by dsimp [p'0, u0]; omega)))
      (hF.kappa_x3 (Fin.lt_def.2 (by dsimp [u0]; omega)))
      (by norm_num : (0 : T.carrier) ≤ 1 / 100000000) (by norm_num)
      (by rw [sub_self]; positivity) hVp'0 hsStar hsep (1 / 100) (by norm_num)
    have h100 : ofReal T (1 / 100 : ℝ) = (1 / 100 : T.carrier) := by
      rw [show (1 / 100 : ℝ) = ((1 / 100 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h100] at hlock
    set Su := 2 * sqrtU T ((rightV (E u0) - rightV (E m0)) * kappaU (E u0))
    set Sz := 2 * sqrtU T ((rightV (E z) - rightV (E m0)) * kappaU (E z))
    have hSu_pos : 0 < Su := mul_pos two_pos (sqrtU_pos T (mul_pos (sub_pos.2 hVu0) (kappaU_pos (E u0))))
    have hVz0 : rightV (E m0) < rightV (E z) := lt_of_lt_of_le hVu0 (rightV_mono ((hF.hord u0 z).1 hu0z))
    have hSz_pos : 0 < Sz := mul_pos two_pos (sqrtU_pos T (mul_pos (sub_pos.2 hVz0) (kappaU_pos (E z))))
    have hsq : (Sz - Su) ^ 2 ≤ (1 / 4 : T.carrier) * (max Su Sz) ^ 2 :=
      le_trans hlock (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
    have hband : (1 / 2 : T.carrier) * Su ≤ Sz ∧ Sz ≤ 2 * Su := by
      rcases le_total Su Sz with hle | hle
      · rw [max_eq_right hle] at hsq
        have hrt := sqrtU_le_sqrtU T (show (Sz - Su) ^ 2 ≤ ((1 / 2 : T.carrier) * Sz) ^ 2 by
          rw [mul_pow]; linarith only [hsq, show (1 / 2 : T.carrier) ^ 2 = 1 / 4 by norm_num])
        rw [sqrtU_sq_eq_abs, sqrtU_sq_eq_abs, abs_of_nonneg (sub_nonneg.2 hle),
            abs_of_pos (mul_pos (by norm_num) hSz_pos)] at hrt
        constructor <;> linarith only [hle, hrt, hSu_pos]
      · rw [max_eq_left hle] at hsq
        have hrt := sqrtU_le_sqrtU T (show (Su - Sz) ^ 2 ≤ ((1 / 2 : T.carrier) * Su) ^ 2 by
          rw [mul_pow]; linarith only [hsq, show (Su - Sz) ^ 2 = (Sz - Su) ^ 2 by ring,
            show (1 / 2 : T.carrier) ^ 2 = 1 / 4 by norm_num])
        rw [sqrtU_sq_eq_abs, sqrtU_sq_eq_abs, abs_of_nonneg (sub_nonneg.2 hle),
            abs_of_pos (mul_pos (by norm_num) hSu_pos)] at hrt
        constructor <;> linarith only [hle, hrt, hSu_pos]
    have hSu_sq : Su ^ 2 = 4 * ((rightV (E u0) - rightV (E m0)) * kappaU (E u0)) := by
      simp only [Su, mul_pow, sqrtU_sq T (le_of_lt (mul_pos (sub_pos.2 hVu0) (kappaU_pos (E u0))))]; ring
    have hSz_sq : Sz ^ 2 = 4 * ((rightV (E z) - rightV (E m0)) * kappaU (E z)) := by
      simp only [Sz, mul_pow, sqrtU_sq T (le_of_lt (mul_pos (sub_pos.2 hVz0) (kappaU_pos (E z))))]; ring
    have hsq1 := pow_le_pow_left₀ (by positivity) hband.1 2
    have hsq2 := pow_le_pow_left₀ (le_of_lt hSz_pos) hband.2 2
    rw [mul_pow, hSu_sq, hSz_sq] at hsq1
    rw [hSz_sq, mul_pow, hSu_sq] at hsq2
    constructor <;> linarith only [hsq1, hsq2]
  dsimp only
  let m₀ : Fin 3 → Fin M₂ := ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩]
  let p' : Fin 3 → Fin M₂ := ![⟨M₂ - 2, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩]
  let u  : Fin 3 → Fin M₂ := ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨11, by omega⟩]
  have hVu : rightV (E m₀) < rightV (E u) := hg.1 m₀ u (Fin.lt_def.2 (by dsimp [m₀, u]; omega))
  set ε₀ := (rightV (E p') - rightV (E m₀)) / (rightV (E u) - rightV (E m₀))
  have hε₀_nn : 0 ≤ ε₀ := div_nonneg (sub_nonneg.2 (rightV_mono ((hF.hord m₀ p').1
    (fin3_le_of_coords (Fin.le_def.2 (by dsimp [m₀, p']; omega)) (Fin.le_def.2 (by dsimp [m₀, p']; omega)) le_rfl))))
    (le_of_lt (sub_pos.2 hVu))
  have hp1_p' := (hpass1 p' (by simp [p']) (by simp [p'])).2
  have hp1_m₀ := (hpass1 m₀ (by simp [m₀]) (by simp [m₀])).2
  have hp1_u  := (hpass1 u  (by dsimp [u]; omega) (by simp [u])).1
  have hκ_um : IsLittleO (kappaU (E u)) (kappaU (E m₀)) := hF.kappa_x3 (by simp [m₀, u])
  have hκ_up' : IsLittleO (kappaU (E u)) (kappaU (E p')) := hF.kappa_x3 (by simp [p', u])
  have hVm₀_sm : rightV (E m₀) - rightV (E m0) ≤ (1 / 2 : T.carrier) * (rightV (E u) - rightV (E m0)) := by
    have hrat := hκ_um.2 (1 / 32) (by norm_num)
    rw [abs_of_pos (div_pos (kappaU_pos _) (kappaU_pos _))] at hrat
    have h32 : ofReal T (1 / 32 : ℝ) = (1 / 32 : T.carrier) := by
      rw [show (1 / 32 : ℝ) = ((1 / 32 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h32] at hrat
    have hκle : 32 * kappaU (E u) ≤ kappaU (E m₀) := by
      have := (div_le_iff₀ (kappaU_pos (E m₀))).1 hrat; linarith only [this]
    have hpos : 0 < rightV (E m₀) - rightV (E m0) := sub_pos.2 (hg.1 m0 m₀ (Fin.lt_def.2 (by dsimp [m0, m₀]; omega)))
    have h1 : (rightV (E m₀) - rightV (E m0)) * (32 * kappaU (E u)) ≤
        16 * ((rightV (E u) - rightV (E m0)) * kappaU (E u)) := by
      have hm := mul_le_mul_of_nonneg_left hκle (le_of_lt hpos)
      linarith only [hm, hp1_m₀, hp1_u]
    have h2 := le_of_mul_le_mul_right (show 2 * (rightV (E m₀) - rightV (E m0)) * kappaU (E u) ≤
      (rightV (E u) - rightV (E m0)) * kappaU (E u) by linarith only [h1]) (kappaU_pos (E u))
    linarith only [h2]
  have hε₀_le : ε₀ ≤ 32 * (kappaU (E u) / kappaU (E p')) := by
    have hnum : rightV (E p') - rightV (E m₀) ≤ rightV (E p') - rightV (E m0) := by
      have : rightV (E m0) ≤ rightV (E m₀) := le_of_lt (hg.1 m0 m₀ (Fin.lt_def.2 (by dsimp [m0, m₀]; omega)))
      linarith only [this]
    have hden : (1 / 2 : T.carrier) * (rightV (E u) - rightV (E m0)) ≤ rightV (E u) - rightV (E m₀) := by
      linarith only [hVm₀_sm]
    have h1 : (rightV (E p') - rightV (E m₀)) * kappaU (E p') ≤
        16 * ((rightV (E u) - rightV (E m0)) * kappaU (E u)) := by
      have hm := mul_le_mul_of_nonneg_right hnum (le_of_lt (kappaU_pos (E p')))
      linarith only [hm, hp1_p', hp1_u]
    have h2 : (rightV (E p') - rightV (E m₀)) * kappaU (E p') ≤
        32 * ((rightV (E u) - rightV (E m₀)) * kappaU (E u)) := by
      have hm := mul_le_mul_of_nonneg_right hden (le_of_lt (kappaU_pos (E u)))
      linarith only [h1, hm]
    rw [show ε₀ = (rightV (E p') - rightV (E m₀)) / (rightV (E u) - rightV (E m₀)) from rfl,
        div_le_iff₀ (sub_pos.2 hVu)]
    have h3 := (le_div_iff₀ (kappaU_pos (E p'))).2 (by linarith only [h2] : (rightV (E p') - rightV (E m₀)) * kappaU (E p') ≤
      32 * (rightV (E u) - rightV (E m₀)) * kappaU (E u))
    have h4 : 32 * (rightV (E u) - rightV (E m₀)) * kappaU (E u) / kappaU (E p') =
        32 * (kappaU (E u) / kappaU (E p')) * (rightV (E u) - rightV (E m₀)) := by ring
    linarith only [h3, h4]
  have h32fin : IsFinite (32 : T.carrier) := ⟨32, by
    have h32 : ofReal T (32 : ℝ) = (32 : T.carrier) := by
      rw [show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num
    rw [h32, abs_of_pos (by norm_num)]⟩
  exact IsInfinitesimal.of_abs_le
    (by rw [abs_of_nonneg hε₀_nn, abs_of_pos (mul_pos (by norm_num) (div_pos (kappaU_pos _) (kappaU_pos _)))]; exact hε₀_le)
    (h32fin.mul_infinitesimal hκ_up'.2)

/-- Helper: extract `IsInfinitesimal (sw / su - 1)` from `(sw - su)^2 ≤ (c * ε₀ + δ) (max su sw)^2`
whenever `ε₀` is infinitesimal and `0 < su`. -/
lemma isInfinitesimal_ratio_of_quad_lock {T : UltraTree} {su sw ε₀ : T.carrier} {c : ℝ}
    (hsu_pos : 0 < su) (hc : 0 < c) (hε₀_nn : 0 ≤ ε₀) (hε₀_inf : IsInfinitesimal ε₀)
    (hlock : ∀ δ : ℝ, 0 < δ → (sw - su) ^ 2 ≤ (ofReal T c * ε₀ + ofReal T δ) * (max su sw) ^ 2) :
    IsInfinitesimal (sw / su - 1) := by
  intro δ hδ
  set η := min (1 / 2) δ
  have hη_pos : 0 < η := lt_min (by norm_num) hδ
  have hη2 := hlock (η ^ 2 / 8) (by positivity)
  have hcT : 0 < ofReal T c := by simpa [map_zero] using (ofReal_lt_iff T).2 hc
  have hε_sm : ofReal T c * ε₀ ≤ ofReal T (η ^ 2 / 8) := by
    have h := hε₀_inf (η ^ 2 / (8 * c)) (by positivity)
    rw [abs_of_nonneg hε₀_nn] at h
    have hm := mul_le_mul_of_nonneg_left h (le_of_lt hcT)
    have hrew : ofReal T c * ofReal T (η ^ 2 / (8 * c)) = ofReal T (η ^ 2 / 8) := by
      rw [← map_mul]; congr 1; field_simp [ne_of_gt hc]
    linarith only [hm, hrew]
  have hsq : (sw - su) ^ 2 ≤ (ofReal T η / 2) ^ 2 * (max su sw) ^ 2 := by
    have hrew : ofReal T (η ^ 2 / 8) + ofReal T (η ^ 2 / 8) = (ofReal T η / 2) ^ 2 := by
      rw [div_pow, ← map_pow, ← map_add, show (2 : T.carrier) ^ 2 = ofReal T 4 by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num, ← map_div₀]
      congr 1; ring
    have hsum : ofReal T c * ε₀ + ofReal T (η ^ 2 / 8) ≤ (ofReal T η / 2) ^ 2 := by linarith only [hε_sm, hrew]
    exact le_trans hη2 (mul_le_mul_of_nonneg_right hsum (sq_nonneg _))
  have hη_le : ofReal T η ≤ (1 / 2 : T.carrier) := by
    have h := (ofReal_le_iff T).2 (min_le_left (1 / 2 : ℝ) δ)
    have h2 : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
      rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rwa [h2] at h
  have hηT_pos : 0 < ofReal T η := by simpa [map_zero] using (ofReal_lt_iff T).2 hη_pos
  have hmax_le : max su sw ≤ 2 * su := by
    apply max_le (by linarith only [hsu_pos])
    rcases le_total su sw with hle | hle
    · rw [max_eq_right hle] at hsq
      have hsw_pos : 0 < sw := lt_of_lt_of_le hsu_pos hle
      have hrt := sqrtU_le_sqrtU T (show (sw - su) ^ 2 ≤ ((1 / 2 : T.carrier) * sw) ^ 2 by
        have hq : (ofReal T η / 2) ^ 2 ≤ (1 / 2 : T.carrier) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith only [hη_le]) 2
        rw [mul_pow]
        exact le_trans hsq (mul_le_mul_of_nonneg_right hq (sq_nonneg _)))
      rw [sqrtU_sq_eq_abs, sqrtU_sq_eq_abs, abs_of_nonneg (sub_nonneg.2 hle),
          abs_of_pos (mul_pos (by norm_num) hsw_pos)] at hrt
      linarith only [hrt]
    · linarith only [hle, hsu_pos]
  have habs : |sw - su| ≤ ofReal T η * su := by
    have h1 : (sw - su) ^ 2 ≤ (ofReal T η * su) ^ 2 := by
      have h2 : (max su sw) ^ 2 ≤ (2 * su) ^ 2 :=
        pow_le_pow_left₀ (le_trans (le_of_lt hsu_pos) (le_max_left _ _)) hmax_le 2
      have h3 := le_trans hsq (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
      have h4 : (ofReal T η / 2) ^ 2 * (2 * su) ^ 2 = (ofReal T η * su) ^ 2 := by ring
      linarith only [h3, h4]
    have hrt := sqrtU_le_sqrtU T h1
    rwa [sqrtU_sq_eq_abs, sqrtU_sq_eq_abs, abs_of_pos (mul_pos hηT_pos hsu_pos)] at hrt
  have hdiv_le : |sw / su - 1| ≤ ofReal T η := by
    have : |sw / su - 1| = |sw - su| / su := by
      calc |sw / su - 1| = |(sw - su) / su| := by congr 1; field_simp [ne_of_gt hsu_pos]
        _ = |sw - su| / |su| := abs_div _ _
        _ = |sw - su| / su := by rw [abs_of_pos hsu_pos]
    rw [this, div_le_iff₀ hsu_pos]; exact habs
  exact le_trans hdiv_le ((ofReal_le_iff T).2 (min_le_right _ _))

/-- Helper: rules out negative separating slope `sw_sep < 0` on `w ≤ wmax` once `wmax` is
oriented on the positive branch. -/
lemma step2_rule_out_neg_branch {T : UltraTree} {M₂ : ℕ}
    {E' : (Fin 3 → Fin M₂) → ShapeEllipseU T} (hF' : FullDiamFamily T M₂ E')
    {m₀ p' u w wmax : Fin 3 → Fin M₂}
    (hm₀p' : m₀ ≤ p') (hm₀u : m₀ ≤ u) (huw : u ≤ w) (hwwm : w ≤ wmax)
    (hVu' : rightV (E' m₀) < rightV (E' u))
    (hκ_mu : IsLittleO (kappaU (E' u)) (kappaU (E' m₀)))
    (hκ_p'u : IsLittleO (kappaU (E' u)) (kappaU (E' p')))
    (hκ_uw : IsLittleO (kappaU (E' w)) (kappaU (E' u)))
    {ε₀ : T.carrier} (hε₀_nn : 0 ≤ ε₀) (hε₀_hi : ε₀ ≤ (1 / 1000000 : T.carrier))
    (hVp'eq : rightV (E' p') - rightV (E' m₀) ≤ ε₀ * (rightV (E' u) - rightV (E' m₀)))
    (hLmax_lo : rightY (E' p') - (4 * ε₀ + (1 / 2 : T.carrier)) * (exitSlope (E' u) (rightV (E' m₀)) / kappaU (E' u)) <
      exitL (E' wmax) (rightV (E' m₀)))
    {sw_sep : T.carrier} (hneg : sw_sep < 0)
    (hsw_sep_lo : IsLittleO sw_sep (sqrtU T (kappaU (E' w))))
    (hsw_sep : suppG (E' w) sw_sep < suppG (E' p') sw_sep) : False := by
  set V₀ := rightV (E' m₀)
  set su := exitSlope (E' u) V₀
  have hVw' : V₀ < rightV (E' w) := lt_of_lt_of_le hVu' (rightV_mono ((hF'.hord u w).1 huw))
  obtain ⟨hsu_pos, _, _, hru, _⟩ := exitSlope_props (E' u) (hF'.hS11 u) (hF'.hBeta u) (sub_pos.2 hVu') (hF'.hV_inf m₀ u)
  obtain ⟨hsw_pos, _, _, hrw, _⟩ := exitSlope_props (E' w) (hF'.hS11 w) (hF'.hBeta w) (sub_pos.2 hVw') (hF'.hV_inf m₀ w)
  have hF'' := hF'.reflect
  have hor_neg := slope_lock_oriented hF'' le_rfl hm₀p' hm₀u huw
    (by simpa [reflectY_rightV] using hVu')
    (by simpa [reflectY_kappaU] using hκ_mu)
    (by simpa [reflectY_kappaU] using hκ_p'u)
    (by simpa [reflectY_kappaU] using hκ_uw)
    hε₀_nn hε₀_hi (by rw [sub_self]; exact mul_nonneg hε₀_nn (sub_nonneg.2 (by simpa [reflectY_rightV] using le_of_lt hVu')))
    (by simpa [reflectY_rightV] using hVp'eq)
    (neg_pos.2 hneg)
    (by rw [reflectY_kappaU]; exact ⟨hsw_sep_lo.1, by rw [neg_div]; exact hsw_sep_lo.2.neg⟩)
    (by simpa [reflectY_suppG] using hsw_sep)
  have hL_ref_w : exitL (reflectY (E' w)) V₀ = -exitU (E' w) V₀ := by
    obtain ⟨hcx, hcy, hs11, hs12, _, hd, _⟩ := reflectY_fields (E' w)
    simp only [exitL, exitU, hcx, hcy, hs11, hs12, hd]; ring
  have hY_ref_p' : rightY (reflectY (E' p')) = -rightY (E' p') := by
    obtain ⟨_, hcy, hs11, hs12, _, _, _⟩ := reflectY_fields (E' p')
    simp only [rightY, hcy, hs11, hs12]; ring
  have hsu_ref_bd : exitSlope (reflectY (E' u)) V₀ ≤ 2 * su := by
    obtain ⟨_, _, _, hr2, _⟩ := exitSlope_props (reflectY (E' u)) (hF''.hS11 u) (hF''.hBeta u)
      (by simpa [reflectY_rightV] using sub_pos.2 hVu') (by simpa [reflectY_rightV] using hF'.hV_inf m₀ u)
    rw [reflectY_rightV, reflectY_kappaU] at hr2
    set Su := 2 * sqrtU T ((rightV (E' u) - V₀) * kappaU (E' u))
    have hSu_pos : 0 < Su := mul_pos two_pos (sqrtU_pos T (mul_pos (sub_pos.2 hVu') (kappaU_pos (E' u))))
    have h1 := abs_le.1 (hru (1 / 4) (by norm_num))
    have h2 := abs_le.1 (hr2 (1 / 4) (by norm_num))
    have h4 : ofReal T (1 / 4 : ℝ) = (1 / 4 : T.carrier) := by
      rw [show (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h4] at h1 h2
    have hb1 : (3 / 4 : T.carrier) * Su ≤ su := (le_div_iff₀ hSu_pos).1 (by linarith only [h1.1])
    have hb2 : exitSlope (reflectY (E' u)) V₀ ≤ (5 / 4 : T.carrier) * Su := (div_le_iff₀ hSu_pos).1 (by linarith only [h2.2])
    linarith only [hb1, hb2, hSu_pos]
  have hU_hi : exitU (E' w) V₀ < rightY (E' p') + 2 * (su / kappaU (E' u)) := by
    have h3 := hor_neg.2.2 (1 / 2) (by norm_num)
    rw [reflectY_rightV, reflectY_kappaU, hL_ref_w, hY_ref_p'] at h3
    have h2 : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
      rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h2] at h3
    have hdiv : exitSlope (reflectY (E' u)) V₀ / kappaU (E' u) ≤ 2 * (su / kappaU (E' u)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hsu_ref_bd (le_of_lt (kappaU_pos (E' u)))
    have hpos' : 0 ≤ exitSlope (reflectY (E' u)) V₀ / kappaU (E' u) := by
      obtain ⟨hp, _, _, _, _⟩ := exitSlope_props (reflectY (E' u)) (hF''.hS11 u) (hF''.hBeta u)
        (by simpa [reflectY_rightV] using sub_pos.2 hVu') (by simpa [reflectY_rightV] using hF'.hV_inf m₀ u)
      exact le_of_lt (div_pos hp (kappaU_pos (E' u)))
    have hcoef : (4 * ε₀ + 1 / 2) * (exitSlope (reflectY (E' u)) V₀ / kappaU (E' u)) ≤
        2 * (su / kappaU (E' u)) := by
      have hm1 := mul_le_mul_of_nonneg_right (show 4 * ε₀ + 1 / 2 ≤ (1 : T.carrier) by linarith only [hε₀_hi]) hpos'
      linarith only [hm1, hdiv]
    linarith only [h3, hcoef]
  have hgap := exitU_sub_exitL_ge (E' w) (hF'.hS11 w) (hF'.hBeta w) (sub_pos.2 hVw') (hF'.hV_inf m₀ w)
  have hsw_ge_su : (1 / 2 : T.carrier) * su ≤ exitSlope (E' w) V₀ := by
    have h := slope_lock_unoriented hF' le_rfl hm₀p' hm₀u huw hVu' hκ_mu hκ_p'u hκ_uw
      hε₀_nn hε₀_hi (by rw [sub_self]; positivity) hVp'eq hsw_sep_lo hsw_sep (1 / 100) (by norm_num)
    have h100 : ofReal T (1 / 100 : ℝ) = (1 / 100 : T.carrier) := by
      rw [show (1 / 100 : ℝ) = ((1 / 100 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h100] at h
    set Su := 2 * sqrtU T ((rightV (E' u) - V₀) * kappaU (E' u))
    set Sw := 2 * sqrtU T ((rightV (E' w) - V₀) * kappaU (E' w))
    have hSu_pos : 0 < Su := mul_pos two_pos (sqrtU_pos T (mul_pos (sub_pos.2 hVu') (kappaU_pos (E' u))))
    have hSw_pos : 0 < Sw := mul_pos two_pos (sqrtU_pos T (mul_pos (sub_pos.2 hVw') (kappaU_pos (E' w))))
    have hsq : (Sw - Su) ^ 2 ≤ (1 / 16 : T.carrier) * (max Su Sw) ^ 2 :=
      le_trans h (mul_le_mul_of_nonneg_right (by linarith only [hε₀_hi]) (sq_nonneg _))
    have hSw_ge : (3 / 4 : T.carrier) * Su ≤ Sw := by
      rcases le_total Su Sw with hle | hle
      · linarith only [hle, hSu_pos]
      · rw [max_eq_left hle] at hsq
        have hrt := sqrtU_le_sqrtU T (show (Su - Sw) ^ 2 ≤ ((1 / 4 : T.carrier) * Su) ^ 2 by
          rw [mul_pow]; linarith only [hsq, show (Su - Sw) ^ 2 = (Sw - Su) ^ 2 by ring,
            show (1 / 4 : T.carrier) ^ 2 = 1 / 16 by norm_num])
        rw [sqrtU_sq_eq_abs, sqrtU_sq_eq_abs, abs_of_nonneg (sub_nonneg.2 hle),
            abs_of_pos (mul_pos (by norm_num) hSu_pos)] at hrt
        linarith only [hrt]
    have h1 := abs_le.1 (hru (1 / 10) (by norm_num))
    have h2 := abs_le.1 (hrw (1 / 10) (by norm_num))
    have h10 : ofReal T (1 / 10 : ℝ) = (1 / 10 : T.carrier) := by
      rw [show (1 / 10 : ℝ) = ((1 / 10 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h10] at h1 h2
    have hsu_hi : su ≤ (11 / 10 : T.carrier) * Su := (div_le_iff₀ hSu_pos).1 (by linarith only [h1.2])
    have hsw_lo : (9 / 10 : T.carrier) * Sw ≤ exitSlope (E' w) V₀ := (le_div_iff₀ hSw_pos).1 (by linarith only [h2.1])
    linarith only [hSw_ge, hsu_hi, hsw_lo, hSu_pos]
  have hκ16 : 16 * kappaU (E' w) ≤ kappaU (E' u) := by
    have h := hκ_uw.2 (1 / 16) (by norm_num)
    rw [abs_of_pos (div_pos (kappaU_pos _) (kappaU_pos _))] at h
    have h16 : ofReal T (1 / 16 : ℝ) = (1 / 16 : T.carrier) := by
      rw [show (1 / 16 : ℝ) = ((1 / 16 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h16] at h
    have := (div_le_iff₀ (kappaU_pos (E' u))).1 h; linarith only [this]
  have hgap_big : 4 * (su / kappaU (E' u)) ≤ exitU (E' w) V₀ - exitL (E' w) V₀ := by
    have h1 : 4 * (su / kappaU (E' u)) ≤ (1 / 2 : T.carrier) * (exitSlope (E' w) V₀ / kappaU (E' w)) := by
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (kappaU_pos (E' u)) (kappaU_pos (E' w))]
      have hm1 := mul_le_mul_of_nonneg_left hκ16 (by positivity : (0 : T.carrier) ≤ (1 / 4) * su)
      have hm2 := mul_le_mul_of_nonneg_right hsw_ge_su (le_of_lt (kappaU_pos (E' u)))
      linarith only [hm1, hm2,
        show (1 / 4 : T.carrier) * su * (16 * kappaU (E' w)) = 4 * su * kappaU (E' w) by ring,
        show (1 / 2 : T.carrier) * su * kappaU (E' u) = (1 / 2 : T.carrier) * (su * kappaU (E' u)) by ring]
    linarith only [h1, hgap]
  have hL_mono : exitL (E' wmax) V₀ ≤ exitL (E' w) V₀ :=
    exitL_anti ((hF'.hord w wmax).1 hwwm)
      (cx_sub_sqrt_le_of_rightV_sub_inf (E' w) (hF'.hS11 w) (hF'.hV_inf m₀ w)) (le_of_lt hVw')
      (cx_sub_sqrt_le_of_rightV_sub_inf (E' wmax) (hF'.hS11 wmax) (hF'.hV_inf m₀ wmax))
      (le_of_lt (lt_of_lt_of_le hVw' (rightV_mono ((hF'.hord w wmax).1 hwwm))))
  have hpos_su : 0 < su / kappaU (E' u) := div_pos hsu_pos (kappaU_pos (E' u))
  have hcoef2 : (4 * ε₀ + 1 / 2 : T.carrier) * (su / kappaU (E' u)) ≤ su / kappaU (E' u) := by
    have h1 := mul_le_mul_of_nonneg_right (show 4 * ε₀ + 1 / 2 ≤ (1 : T.carrier) by linarith only [hε₀_hi]) (le_of_lt hpos_su)
    linarith only [h1]
  linarith only [hU_hi, hgap_big, hL_mono, hLmax_lo, hcoef2, hpos_su]

/-- **Step 2(b) (Two-Pass Self-Bootstrap)**: Given `M₂ ≥ 20` and `IsFactor10Growing` along axis `2`,
after at most one vertical reflection `reflectY`, there are basepoints `m₀, p', u` such that for
EVERY `w` in the interior box `G' = {1..M₂-3}^2 × {12..M₂-3}`:
1. `exitSlope (E' w) V₀ / exitSlope (E' u) V₀ - 1 ∈ m_T`,
2. `exitL (E' w) V₀ ≤ rightY (E' m₀)`,
3. `∀ δ > 0, rightY (E' p') - ofReal T δ * (exitSlope (E' u) V₀ / kappaU (E' u)) < exitL (E' w) V₀`,
4. `IsLittleO (rightY (E' m₀) - rightY (E' p')) (exitSlope (E' u) V₀ / kappaU (E' u))`. -/
lemma step2_two_pass_bootstrap {T : UltraTree} {M₂ : ℕ} (hM₂ : 20 ≤ M₂)
    {E : (Fin 3 → Fin M₂) → ShapeEllipseU T}
    (hF : FullDiamFamily T M₂ E)
    (hg : IsFactor10Growing T M₂ (fun x => rightV (E x)) 2) :
    ∃ (flip : Bool),
      let E' : (Fin 3 → Fin M₂) → ShapeEllipseU T := fun x => if flip then reflectY (E x) else E x
      let m₀ : Fin 3 → Fin M₂ := ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩]
      let p' : Fin 3 → Fin M₂ := ![⟨M₂ - 2, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩]
      let u  : Fin 3 → Fin M₂ := ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨11, by omega⟩]
      let V₀ := rightV (E' m₀)
      let su := exitSlope (E' u) V₀
      FullDiamFamily T M₂ E' ∧
      IsFactor10Growing T M₂ (fun x => rightV (E' x)) 2 ∧
      0 < su ∧
      V₀ < rightV (E' u) ∧
      IsLittleO (rightY (E' m₀) - rightY (E' p')) (su / kappaU (E' u)) ∧
      ∀ w : Fin 3 → Fin M₂,
        1 ≤ (w 0).1 → (w 0).1 ≤ M₂ - 3 →
        1 ≤ (w 1).1 → (w 1).1 ≤ M₂ - 3 →
        12 ≤ (w 2).1 → (w 2).1 ≤ M₂ - 3 →
        IsInfinitesimal (exitSlope (E' w) V₀ / su - 1) ∧
        exitL (E' w) V₀ ≤ rightY (E' m₀) ∧
        (∀ δ : ℝ, 0 < δ → rightY (E' p') - ofReal T δ * (su / kappaU (E' u)) < exitL (E' w) V₀) := by
  let m₀ : Fin 3 → Fin M₂ := ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩]
  let p' : Fin 3 → Fin M₂ := ![⟨M₂ - 2, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩]
  let u  : Fin 3 → Fin M₂ := ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨11, by omega⟩]
  let wmax : Fin 3 → Fin M₂ := ![⟨M₂ - 3, by omega⟩, ⟨M₂ - 3, by omega⟩, ⟨M₂ - 2, by omega⟩]
  have hVu : rightV (E m₀) < rightV (E u) := hg.1 m₀ u (Fin.lt_def.2 (by dsimp [m₀, u]; omega))
  set ε₀ := (rightV (E p') - rightV (E m₀)) / (rightV (E u) - rightV (E m₀))
  have hε₀_nn : 0 ≤ ε₀ := div_nonneg (sub_nonneg.2 (rightV_mono ((hF.hord m₀ p').1
    (fin3_le_of_coords (Fin.le_def.2 (by dsimp [m₀, p']; omega)) (Fin.le_def.2 (by dsimp [m₀, p']; omega)) le_rfl))))
    (le_of_lt (sub_pos.2 hVu))
  have hε₀_inf : IsInfinitesimal ε₀ := step2_pass1_eps_inf hM₂ hF hg
  have hε₀_hi : ε₀ ≤ (1 / 1000000 : T.carrier) := by
    have h := hε₀_inf (1 / 1000000) (by norm_num)
    rw [abs_of_nonneg hε₀_nn] at h
    have h6 : ofReal T (1 / 1000000 : ℝ) = (1 / 1000000 : T.carrier) := by
      rw [show (1 / 1000000 : ℝ) = ((1 / 1000000 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rwa [h6] at h
  have hp'wm2 : p' 2 < wmax 2 := Fin.lt_def.2 (by dsimp [p', wmax]; omega)
  have hp'wm_low : (wmax 0 < p' 0 ∧ p' 1 ≤ wmax 1) ∨ (wmax 1 < p' 1 ∧ p' 0 ≤ wmax 0) :=
    Or.inl ⟨Fin.lt_def.2 (by dsimp [p', wmax]; omega), Fin.le_def.2 (by dsimp [p', wmax]; omega)⟩
  obtain ⟨smax0, hsmax0_lo, hsmax0_sep⟩ := hF.hSep p' wmax hp'wm2 hp'wm_low (le_of_lt (hg.1 p' wmax hp'wm2))
  have hsmax0_ne : smax0 ≠ 0 := by
    intro h0; subst h0; rw [suppG_zero, suppG_zero] at hsmax0_sep
    exact absurd (hg.1 p' wmax hp'wm2) (not_lt.2 (le_of_lt hsmax0_sep))
  let flip : Bool := decide (smax0 < 0)
  let E' : (Fin 3 → Fin M₂) → ShapeEllipseU T := fun x => if flip then reflectY (E x) else E x
  have hF' : FullDiamFamily T M₂ E' := by
    cases hfl : flip
    · simpa [E', hfl] using hF
    · simpa [E', hfl] using hF.reflect
  have hV_eq : ∀ x, rightV (E' x) = rightV (E x) := fun x => by
    cases hfl : flip <;> simp [E', hfl, reflectY_rightV]
  have hκ_eq : ∀ x, kappaU (E' x) = kappaU (E x) := fun x => by
    cases hfl : flip <;> simp [E', hfl, reflectY_kappaU]
  have hg' : IsFactor10Growing T M₂ (fun x => rightV (E' x)) 2 := by simpa [hV_eq] using hg
  have hsmax_pos_ex : ∃ smax : T.carrier, 0 < smax ∧
      IsLittleO smax (sqrtU T (kappaU (E' wmax))) ∧ suppG (E' wmax) smax < suppG (E' p') smax := by
    cases hfl : flip
    · have hnn : 0 ≤ smax0 := not_lt.1 (by simpa [flip] using hfl)
      exact ⟨smax0, lt_of_le_of_ne hnn (Ne.symm hsmax0_ne), by simpa [E', hfl] using hsmax0_lo, by simpa [E', hfl] using hsmax0_sep⟩
    · have hneg : smax0 < 0 := by simpa [flip] using hfl
      refine ⟨-smax0, neg_pos.2 hneg, ?_, ?_⟩
      · rw [hκ_eq]; exact ⟨hsmax0_lo.1, by rw [neg_div]; exact hsmax0_lo.2.neg⟩
      · simpa [E', hfl, reflectY_suppG] using hsmax0_sep
  obtain ⟨smax, hsmax_pos, hsmax_lo, hsmax_sep⟩ := hsmax_pos_ex
  set V₀ := rightV (E' m₀)
  set su := exitSlope (E' u) V₀
  have hVu' : V₀ < rightV (E' u) := by simpa [V₀, hV_eq] using hVu
  have hVp'eq : rightV (E' p') - V₀ ≤ ε₀ * (rightV (E' u) - V₀) := by
    rw [show V₀ = rightV (E m₀) from hV_eq m₀, hV_eq p', hV_eq u]
    simp only [ε₀]; rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.2 hVu))]
  obtain ⟨hsu_pos, _, _, _, _⟩ := exitSlope_props (E' u) (hF'.hS11 u) (hF'.hBeta u) (sub_pos.2 hVu') (hF'.hV_inf m₀ u)
  have hm₀p' : m₀ ≤ p' := fin3_le_of_coords (Fin.le_def.2 (by dsimp [m₀, p']; omega)) (Fin.le_def.2 (by dsimp [m₀, p']; omega)) le_rfl
  have hm₀u : m₀ ≤ u := fin3_le_of_coords (Fin.le_def.2 (by dsimp [m₀, u]; omega)) (Fin.le_def.2 (by dsimp [m₀, u]; omega)) (Fin.le_def.2 (by dsimp [m₀, u]; omega))
  have huwm : u ≤ wmax := fin3_le_of_coords (Fin.le_def.2 (by dsimp [u, wmax]; omega))
    (Fin.le_def.2 (by dsimp [u, wmax]; omega)) (Fin.le_def.2 (by dsimp [u, wmax]; omega))
  have hor_max := slope_lock_oriented hF' le_rfl hm₀p' hm₀u huwm hVu'
    (hF'.kappa_x3 (by simp [m₀, u])) (hF'.kappa_x3 (by simp [p', u]))
    (hF'.kappa_x3 (Fin.lt_def.2 (by dsimp [u, wmax]; omega)))
    hε₀_nn hε₀_hi (by rw [sub_self]; positivity) hVp'eq hsmax_pos hsmax_lo hsmax_sep
  have hYmp'_lo : IsLittleO (rightY (E' m₀) - rightY (E' p')) (su / kappaU (E' u)) := by
    have h := rightY_diff_littleO_su hF' hm₀p' hVu'
      (le_trans hVp'eq (by nlinarith only [hε₀_hi, sub_pos.2 hVu'])) (hF'.kappa_x3 (by simp [p', u]))
    refine ⟨h.1, ?_⟩
    have : (rightY (E' m₀) - rightY (E' p')) / (su / kappaU (E' u)) =
        -((rightY (E' p') - rightY (E' m₀)) / (su / kappaU (E' u))) := by ring
    rw [this]; exact h.2.neg
  refine ⟨flip, hF', hg', hsu_pos, hVu', hYmp'_lo, fun w hw0l hw0h hw1l hw1h hw2l hw2h => ?_⟩
  have huw : u ≤ w := fin3_le_of_coords (Fin.le_def.2 (by dsimp [u]; omega))
    (Fin.le_def.2 (by dsimp [u]; omega)) (Fin.le_def.2 (by dsimp [u]; omega))
  have hwwm : w ≤ wmax := fin3_le_of_coords (Fin.le_def.2 (by dsimp [wmax]; omega))
    (Fin.le_def.2 (by dsimp [wmax]; omega)) (Fin.le_def.2 (by dsimp [wmax]; omega))
  have hp'w2 : p' 2 < w 2 := Fin.lt_def.2 (by dsimp [p']; omega)
  have hp'w_low : (w 0 < p' 0 ∧ p' 1 ≤ w 1) ∨ (w 1 < p' 1 ∧ p' 0 ≤ w 0) :=
    Or.inl ⟨Fin.lt_def.2 (by dsimp [p']; omega), Fin.le_def.2 (by dsimp [p']; omega)⟩
  obtain ⟨sw_sep, hsw_sep_lo, hsw_sep⟩ := hF'.hSep p' w hp'w2 hp'w_low (le_of_lt (hg'.1 p' w hp'w2))
  have hsw_sep_pos : 0 < sw_sep := by
    by_contra hnot; push Not at hnot
    have hne : sw_sep ≠ 0 := by
      intro h0; subst h0; rw [suppG_zero, suppG_zero] at hsw_sep
      exact absurd (hg'.1 p' w hp'w2) (not_lt.2 (le_of_lt hsw_sep))
    have hLmax_lo := hor_max.2.2 (1 / 2) (by norm_num)
    have h2 : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
      rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h2] at hLmax_lo
    exact step2_rule_out_neg_branch hF' hm₀p' hm₀u huw hwwm hVu'
      (hF'.kappa_x3 (by simp [m₀, u])) (hF'.kappa_x3 (by simp [p', u]))
      (hF'.kappa_x3 (Fin.lt_def.2 (by dsimp [u]; omega)))
      hε₀_nn hε₀_hi hVp'eq hLmax_lo (lt_of_le_of_ne hnot hne) hsw_sep_lo hsw_sep
  have hor_w := slope_lock_oriented hF' le_rfl hm₀p' hm₀u huw hVu'
    (hF'.kappa_x3 (by simp [m₀, u])) (hF'.kappa_x3 (by simp [p', u]))
    (hF'.kappa_x3 (Fin.lt_def.2 (by dsimp [u]; omega)))
    hε₀_nn hε₀_hi (by rw [sub_self]; positivity) hVp'eq hsw_sep_pos hsw_sep_lo hsw_sep
  refine ⟨?_, ?_, ?_⟩
  · refine isInfinitesimal_ratio_of_quad_lock hsu_pos (c := 8) (by norm_num) hε₀_nn hε₀_inf fun δ hδ => ?_
    have h8 : ofReal T (8 : ℝ) = (8 : T.carrier) := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num
    rw [h8]; exact hor_w.1 δ hδ
  · have hVw' : V₀ < rightV (E' w) := lt_of_lt_of_le hVu' (rightV_mono ((hF'.hord u w).1 huw))
    have hanti := exitL_anti ((hF'.hord u w).1 huw)
      (cx_sub_sqrt_le_of_rightV_sub_inf (E' u) (hF'.hS11 u) (hF'.hV_inf m₀ u)) (le_of_lt hVu')
      (cx_sub_sqrt_le_of_rightV_sub_inf (E' w) (hF'.hS11 w) (hF'.hV_inf m₀ w)) (le_of_lt hVw')
    exact le_trans hanti hor_w.2.1
  · intro δ hδ
    have h3 := hor_w.2.2 (δ / 2) (half_pos hδ)
    have h4ε : 4 * ε₀ ≤ ofReal T (δ / 2) := by
      have h := hε₀_inf (δ / 8) (by positivity)
      rw [abs_of_nonneg hε₀_nn] at h
      have h4 : 4 * ofReal T (δ / 8) = ofReal T (δ / 2) := by
        rw [show (4 : T.carrier) = ofReal T 4 by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num,
            ← map_mul]; congr 1; ring
      linarith only [mul_le_mul_of_nonneg_left h (by norm_num : (0 : T.carrier) ≤ 4), h4]
    have hsum : 4 * ε₀ + ofReal T (δ / 2) ≤ ofReal T δ := by
      have : ofReal T (δ / 2) + ofReal T (δ / 2) = ofReal T δ := by rw [← map_add]; congr 1; ring
      linarith only [h4ε, this]
    have hm := mul_le_mul_of_nonneg_right hsum (le_of_lt (div_pos hsu_pos (kappaU_pos (E' u))))
    linarith only [h3, hm]

/-! ### Part 5: Step 3 — Local Slope `τ`, Factor-10 Ramsey, Unit-Jacobian Shear, & `thm_5_4_w2a` -/

/-- Helper: given Step-2 bootstrap bounds on `x < x'` (`x 2 < x' 2`), there exists a root `τ`
of `g'_{x'}(τ) = g'_x(τ)` satisfying `τ / su - 1 ∈ m_T`. -/
lemma exists_tau_on_edge {T : UltraTree} {M₂ : ℕ} {E' : (Fin 3 → Fin M₂) → ShapeEllipseU T}
    (hF' : FullDiamFamily T M₂ E') {m₀ p' u x x' : Fin 3 → Fin M₂}
    (hux : u ≤ x) (hxx' : x ≤ x') (hx2 : u 2 < x 2) (hxx'2 : x 2 < x' 2)
    (hVu' : rightV (E' m₀) < rightV (E' u))
    (hYmp'_lo : IsLittleO (rightY (E' m₀) - rightY (E' p')) (exitSlope (E' u) (rightV (E' m₀)) / kappaU (E' u)))
    (hsx_rat : IsInfinitesimal (exitSlope (E' x) (rightV (E' m₀)) / exitSlope (E' u) (rightV (E' m₀)) - 1))
    (hsx'_rat : IsInfinitesimal (exitSlope (E' x') (rightV (E' m₀)) / exitSlope (E' u) (rightV (E' m₀)) - 1))
    (hLx_hi : exitL (E' x) (rightV (E' m₀)) ≤ rightY (E' m₀))
    (hLx'_hi : exitL (E' x') (rightV (E' m₀)) ≤ rightY (E' m₀))
    (hLx_lo : ∀ δ : ℝ, 0 < δ → rightY (E' p') - ofReal T δ * (exitSlope (E' u) (rightV (E' m₀)) / kappaU (E' u)) < exitL (E' x) (rightV (E' m₀)))
    (hLx'_lo : ∀ δ : ℝ, 0 < δ → rightY (E' p') - ofReal T δ * (exitSlope (E' u) (rightV (E' m₀)) / kappaU (E' u)) < exitL (E' x') (rightV (E' m₀))) :
    ∃ τ : T.carrier,
      suppG' (E' x') τ = suppG' (E' x) τ ∧
      IsInfinitesimal (τ / exitSlope (E' u) (rightV (E' m₀)) - 1) := by
  set V₀ := rightV (E' m₀)
  set su := exitSlope (E' u) V₀
  set sx := exitSlope (E' x) V₀
  set sx' := exitSlope (E' x') V₀
  have hVx : V₀ < rightV (E' x) := lt_of_lt_of_le hVu' (rightV_mono ((hF'.hord u x).1 hux))
  have hVx' : V₀ < rightV (E' x') := lt_of_lt_of_le hVx (rightV_mono ((hF'.hord x x').1 hxx'))
  obtain ⟨hsu_pos, _, _, _, _⟩ := exitSlope_props (E' u) (hF'.hS11 u) (hF'.hBeta u) (sub_pos.2 hVu') (hF'.hV_inf m₀ u)
  obtain ⟨hsx_pos, _, hG'x, _, hsx_lo⟩ := exitSlope_props (E' x) (hF'.hS11 x) (hF'.hBeta x) (sub_pos.2 hVx) (hF'.hV_inf m₀ x)
  obtain ⟨hsx'_pos, _, hG'x', _, hsx'_lo⟩ := exitSlope_props (E' x') (hF'.hS11 x') (hF'.hBeta x') (sub_pos.2 hVx') (hF'.hV_inf m₀ x')
  have hκu : 0 < kappaU (E' u) := kappaU_pos (E' u)
  have hκx : 0 < kappaU (E' x) := kappaU_pos (E' x)
  have hκx' : 0 < kappaU (E' x') := kappaU_pos (E' x')
  have hκ_ux : IsLittleO (kappaU (E' x)) (kappaU (E' u)) := hF'.kappa_x3 hx2
  have hκ_xx' : IsLittleO (kappaU (E' x')) (kappaU (E' x)) := hF'.kappa_x3 hxx'2
  -- Show `|exitL x - exitL x'| ≪ su / κ(u)` (hence `≪ su / κ(x')`)
  have hLdiff_lo : IsLittleO (exitL (E' x) V₀ - exitL (E' x') V₀) (su / kappaU (E' x')) := by
    refine ⟨ne_of_gt (div_pos hsu_pos hκx'), ?_⟩
    intro δ hδ
    have hδ2 : 0 < δ / 2 := half_pos hδ
    have hY := hYmp'_lo.2 (δ / 2) hδ2
    rw [abs_div, abs_of_pos (div_pos hsu_pos hκu), div_le_iff₀ (div_pos hsu_pos hκu)] at hY
    have h1 := hLx_lo (δ / 2) hδ2
    have h2 := hLx'_lo (δ / 2) hδ2
    have hL_le : |exitL (E' x) V₀ - exitL (E' x') V₀| ≤ ofReal T δ * (su / kappaU (E' u)) := by
      have hδsum : ofReal T (δ / 2) + ofReal T (δ / 2) = ofReal T δ := by rw [← map_add]; congr 1; ring
      have habs : |exitL (E' x) V₀ - exitL (E' x') V₀| ≤
          |rightY (E' m₀) - rightY (E' p')| + ofReal T (δ / 2) * (su / kappaU (E' u)) := by
        rw [abs_le]
        have hY' := le_abs_self (rightY (E' m₀) - rightY (E' p'))
        have hY'' := neg_le_abs (rightY (E' m₀) - rightY (E' p'))
        constructor <;> linarith only [hLx_hi, hLx'_hi, h1, h2, hY', hY'']
      have hrew : ofReal T (δ / 2) * (su / kappaU (E' u)) + ofReal T (δ / 2) * (su / kappaU (E' u)) =
          ofReal T δ * (su / kappaU (E' u)) := by rw [← add_mul, hδsum]
      linarith only [habs, hY, hrew]
    have hκ_le : kappaU (E' x') ≤ kappaU (E' u) := by
      have h1' := hκ_ux.2 1 one_pos; rw [abs_of_pos (div_pos hκx hκu), map_one] at h1'
      have h2' := hκ_xx'.2 1 one_pos; rw [abs_of_pos (div_pos hκx' hκx), map_one] at h2'
      exact le_trans ((div_le_iff₀ hκx).1 h2' |>.trans (by linarith only [hκx])) ((div_le_iff₀ hκu).1 h1' |>.trans (by linarith only [hκu]))
    have hdiv_le : su / kappaU (E' u) ≤ su / kappaU (E' x') :=
      div_le_div_of_nonneg_left (le_of_lt hsu_pos) hκx' hκ_le
    have hδT : 0 ≤ ofReal T δ := by simpa [map_zero] using (ofReal_le_iff T).2 (le_of_lt hδ)
    rw [abs_div, abs_of_pos (div_pos hsu_pos hκx'), div_le_iff₀ (div_pos hsu_pos hκx')]
    exact le_trans hL_le (mul_le_mul_of_nonneg_left hdiv_le hδT)
  -- Helper: any `s` with `|s| ≤ 2 * su` is `≪ sqrt(κ(x'))` and `≪ sqrt(κ(x))`
  have hsx'_ne : sx' ≠ 0 := ne_of_gt hsx'_pos
  have hsx_ne : sx ≠ 0 := ne_of_gt hsx_pos
  have hsu_ne : su ≠ 0 := ne_of_gt hsu_pos
  have hsu_lo_x' : IsLittleO su (sqrtU T (kappaU (E' x'))) := by
    refine ⟨ne_of_gt (sqrtU_pos T hκx'), ?_⟩
    have hrew : su / sqrtU T (kappaU (E' x')) = (su / sx') * (sx' / sqrtU T (kappaU (E' x'))) := by
      field_simp [hsx'_ne]
    rw [hrew]
    have hfin : IsFinite (su / sx') := by
      have hinv := isInfinitesimal_inv_sub_one hsx'_rat
      have : (sx' / su)⁻¹ = su / sx' := inv_div sx' su
      rw [← this]; exact isInfinitesimal_of_div_sub_one_mul hinv
    exact hfin.mul_infinitesimal hsx'_lo.2
  have hsu_lo_x : IsLittleO su (sqrtU T (kappaU (E' x))) := by
    refine ⟨ne_of_gt (sqrtU_pos T hκx), ?_⟩
    have hrew : su / sqrtU T (kappaU (E' x)) = (su / sx) * (sx / sqrtU T (kappaU (E' x))) := by
      field_simp [hsx_ne]
    rw [hrew]
    have hinv := isInfinitesimal_inv_sub_one hsx_rat
    have : (sx / su)⁻¹ = su / sx := inv_div sx su
    exact (isInfinitesimal_of_div_sub_one_mul (by rwa [this] at hinv)).mul_infinitesimal hsx_lo.2
  have hband_lo : ∀ {s : T.carrier}, |s| ≤ 2 * su →
      IsLittleO s (sqrtU T (kappaU (E' x'))) ∧ IsLittleO s (sqrtU T (kappaU (E' x))) := by
    intro s hs
    have h2 : IsFinite (2 : T.carrier) := ⟨2, by rw [map_ofNat, abs_of_pos two_pos]⟩
    constructor
    · refine ⟨ne_of_gt (sqrtU_pos T hκx'), IsInfinitesimal.of_abs_le ?_ (h2.mul_infinitesimal hsu_lo_x'.2)⟩
      calc |s / sqrtU T (kappaU (E' x'))|
          = |s| / sqrtU T (kappaU (E' x')) := by rw [abs_div, abs_of_pos (sqrtU_pos T hκx')]
        _ ≤ (2 * su) / sqrtU T (kappaU (E' x')) := div_le_div_of_nonneg_right hs (le_of_lt (sqrtU_pos T hκx'))
        _ = |2 * (su / sqrtU T (kappaU (E' x')))| := by
            rw [abs_of_pos (mul_pos two_pos (div_pos hsu_pos (sqrtU_pos T hκx'))), mul_div_assoc]
    · refine ⟨ne_of_gt (sqrtU_pos T hκx), IsInfinitesimal.of_abs_le ?_ (h2.mul_infinitesimal hsu_lo_x.2)⟩
      calc |s / sqrtU T (kappaU (E' x))|
          = |s| / sqrtU T (kappaU (E' x)) := by rw [abs_div, abs_of_pos (sqrtU_pos T hκx)]
        _ ≤ (2 * su) / sqrtU T (kappaU (E' x)) := div_le_div_of_nonneg_right hs (le_of_lt (sqrtU_pos T hκx))
        _ = |2 * (su / sqrtU T (kappaU (E' x)))| := by
            rw [abs_of_pos (mul_pos two_pos (div_pos hsu_pos (sqrtU_pos T hκx))), mul_div_assoc]
  -- Check signs at `a := (1/2) * su` and `b := 2 * su`
  let a : T.carrier := (1 / 2 : T.carrier) * su
  let b : T.carrier := 2 * su
  have hsx_band : (9 / 10 : T.carrier) * su ≤ sx ∧ sx ≤ (11 / 10 : T.carrier) * su := by
    have h := abs_le.1 (hsx_rat (1 / 10) (by norm_num))
    have h10 : ofReal T (1 / 10 : ℝ) = (1 / 10 : T.carrier) := by
      rw [show (1 / 10 : ℝ) = ((1 / 10 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h10] at h
    exact ⟨(le_div_iff₀ hsu_pos).1 (by linarith only [h.1]), (div_le_iff₀ hsu_pos).1 (by linarith only [h.2])⟩
  have hsx'_band : (9 / 10 : T.carrier) * su ≤ sx' ∧ sx' ≤ (11 / 10 : T.carrier) * su := by
    have h := abs_le.1 (hsx'_rat (1 / 10) (by norm_num))
    have h10 : ofReal T (1 / 10 : ℝ) = (1 / 10 : T.carrier) := by
      rw [show (1 / 10 : ℝ) = ((1 / 10 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h10] at h
    exact ⟨(le_div_iff₀ hsu_pos).1 (by linarith only [h.1]), (div_le_iff₀ hsu_pos).1 (by linarith only [h.2])⟩
  have ha_lo := hband_lo (s := a) (by dsimp only [a]; rw [abs_of_pos (mul_pos (by norm_num) hsu_pos)]; linarith only [hsu_pos])
  have hb_lo := hband_lo (s := b) (by dsimp only [b]; rw [abs_of_pos (mul_pos two_pos hsu_pos)])
  have hLsm : |exitL (E' x) V₀ - exitL (E' x') V₀| ≤ (1 / 100 : T.carrier) * (su / kappaU (E' x')) := by
    have h := hLdiff_lo.2 (1 / 100) (by norm_num)
    have h100 : ofReal T (1 / 100 : ℝ) = (1 / 100 : T.carrier) := by
      rw [show (1 / 100 : ℝ) = ((1 / 100 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h100, abs_div, abs_of_pos (div_pos hsu_pos hκx'), div_le_iff₀ (div_pos hsu_pos hκx')] at h
    exact h
  have hκ100 : 100 * kappaU (E' x') ≤ kappaU (E' x) := by
    have h := hκ_xx'.2 (1 / 100) (by norm_num)
    have h100 : ofReal T (1 / 100 : ℝ) = (1 / 100 : T.carrier) := by
      rw [show (1 / 100 : ℝ) = ((1 / 100 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h100, abs_of_pos (div_pos hκx' hκx), div_le_iff₀ hκx] at h
    linarith only [h]
  have hfa : suppG' (E' x') a - suppG' (E' x) a ≤ 0 := by
    have h1 := (suppG'_diff_bounds (E' x') (hF'.hS11 x') (hF'.hBeta x') ha_lo.1 hsx'_lo (by dsimp only [a]; linarith only [hsx'_band.1, hsu_pos]) (ε := 1 / 2) (by norm_num)).1
    have h2 := (suppG'_diff_bounds (E' x) (hF'.hS11 x) (hF'.hBeta x) ha_lo.2 hsx_lo (by dsimp only [a]; linarith only [hsx_band.1, hsu_pos]) (ε := 1) one_pos).2
    have hhalf : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
      rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [hhalf, hG'x'] at h1; rw [map_one, hG'x] at h2
    have h1' : (1 / 10 : T.carrier) * (su / kappaU (E' x')) ≤ (1 - 1 / 2) * (sx' - a) / (2 * kappaU (E' x')) := by
      have hL : (1 / 10 : T.carrier) * (su / kappaU (E' x')) = (1 - 1 / 2 : T.carrier) * ((2 / 5 : T.carrier) * su) / (2 * kappaU (E' x')) := by ring
      have hR : (1 - 1 / 2 : T.carrier) * ((2 / 5 : T.carrier) * su) / (2 * kappaU (E' x')) ≤
          (1 - 1 / 2 : T.carrier) * (sx' - a) / (2 * kappaU (E' x')) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by dsimp only [a]; linarith only [hsx'_band.1]) (by norm_num)) (by positivity)
      linarith only [hL, hR]
    have h2' : (1 + 1) * (sx - a) / (2 * kappaU (E' x)) ≤ (1 / 100 : T.carrier) * (su / kappaU (E' x')) := by
      have ha_le : sx - a ≤ su := by dsimp only [a]; linarith only [hsx_band.2, hsu_pos]
      have hdiv1 : (1 + 1) * (sx - a) / (2 * kappaU (E' x)) ≤ su / kappaU (E' x) := by
        rw [show (1 + 1 : T.carrier) * (sx - a) / (2 * kappaU (E' x)) = (sx - a) / kappaU (E' x) by ring]
        exact div_le_div_of_nonneg_right ha_le (le_of_lt hκx)
      have hdiv2 : su / kappaU (E' x) ≤ (1 / 100 : T.carrier) * (su / kappaU (E' x')) := by
        rw [← mul_div_assoc, div_le_div_iff₀ hκx hκx']
        have hm := mul_le_mul_of_nonneg_left hκ100 (le_of_lt hsu_pos)
        linarith only [hm]
      exact le_trans hdiv1 hdiv2
    have hLabs := (abs_le.1 hLsm).2
    linarith only [h1, h2, h1', h2', hLabs, div_pos hsu_pos hκx']
  have hfb : 0 ≤ suppG' (E' x') b - suppG' (E' x) b := by
    have h1 := (suppG'_diff_bounds (E' x') (hF'.hS11 x') (hF'.hBeta x') hsx'_lo hb_lo.1 (by dsimp only [b]; linarith only [hsx'_band.2, hsu_pos]) (ε := 1 / 2) (by norm_num)).1
    have h2 := (suppG'_diff_bounds (E' x) (hF'.hS11 x) (hF'.hBeta x) hsx_lo hb_lo.2 (by dsimp only [b]; linarith only [hsx_band.2, hsu_pos]) (ε := 1) one_pos).2
    have hhalf : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
      rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [hhalf, hG'x'] at h1; rw [map_one, hG'x] at h2
    have h1' : (1 / 10 : T.carrier) * (su / kappaU (E' x')) ≤ (1 - 1 / 2) * (b - sx') / (2 * kappaU (E' x')) := by
      have hL : (1 / 10 : T.carrier) * (su / kappaU (E' x')) = (1 - 1 / 2 : T.carrier) * ((2 / 5 : T.carrier) * su) / (2 * kappaU (E' x')) := by ring
      have hR : (1 - 1 / 2 : T.carrier) * ((2 / 5 : T.carrier) * su) / (2 * kappaU (E' x')) ≤
          (1 - 1 / 2 : T.carrier) * (b - sx') / (2 * kappaU (E' x')) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by dsimp only [b]; linarith only [hsx'_band.2, hsu_pos]) (by norm_num)) (by positivity)
      linarith only [hL, hR]
    have h2' : (1 + 1) * (b - sx) / (2 * kappaU (E' x)) ≤ (2 / 100 : T.carrier) * (su / kappaU (E' x')) := by
      have hb_le : b - sx ≤ 2 * su := by dsimp only [b]; linarith only [hsx_band.1, hsu_pos]
      have hdiv1 : (1 + 1) * (b - sx) / (2 * kappaU (E' x)) ≤ 2 * su / kappaU (E' x) := by
        rw [show (1 + 1 : T.carrier) * (b - sx) / (2 * kappaU (E' x)) = (b - sx) / kappaU (E' x) by ring]
        exact div_le_div_of_nonneg_right hb_le (le_of_lt hκx)
      have hdiv2 : 2 * su / kappaU (E' x) ≤ (2 / 100 : T.carrier) * (su / kappaU (E' x')) := by
        rw [← mul_div_assoc, div_le_div_iff₀ hκx hκx']
        have hm := mul_le_mul_of_nonneg_left hκ100 (mul_nonneg two_pos.le (le_of_lt hsu_pos))
        linarith only [hm]
      exact le_trans hdiv1 hdiv2
    have hLabs := (abs_le.1 hLsm).1
    linarith only [h1, h2, h1', h2', hLabs, div_pos hsu_pos hκx']
  obtain ⟨τ, haτ, hτb, hroot⟩ := exists_root_suppG'_diff T (E' x) (E' x') a b (by dsimp only [a, b]; linarith only [hsu_pos]) hfa hfb
  have hτ_lo := hband_lo (s := τ) (by rw [abs_of_pos (by dsimp only [a] at haτ; linarith only [haτ, hsu_pos])]; exact hτb)
  refine ⟨τ, hroot, ?_⟩
  -- Deduce `IsInfinitesimal (τ / su - 1)` from `hroot` and `suppG'_diff_bounds`
  have hτ_diff_inf : IsInfinitesimal ((τ - sx') / su) := by
    intro δ hδ
    have hdiff_x' : |τ - sx'| / (4 * kappaU (E' x')) ≤ |suppG' (E' x') τ - (-exitL (E' x') V₀)| := by
      rcases le_total sx' τ with hle | hle
      · have hb := (suppG'_diff_bounds (E' x') (hF'.hS11 x') (hF'.hBeta x') hsx'_lo hτ_lo.1 hle (ε := 1 / 2) (by norm_num)).1
        have hhalf : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
          rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
        rw [hhalf, hG'x'] at hb
        rw [abs_of_nonneg (sub_nonneg.2 hle)]
        have h1 : (1 - 1 / 2 : T.carrier) * (τ - sx') / (2 * kappaU (E' x')) = (τ - sx') / (4 * kappaU (E' x')) := by ring
        have h2 := le_abs_self (suppG' (E' x') τ - (-exitL (E' x') V₀))
        linarith only [hb, h1, h2]
      · have hb := (suppG'_diff_bounds (E' x') (hF'.hS11 x') (hF'.hBeta x') hτ_lo.1 hsx'_lo hle (ε := 1 / 2) (by norm_num)).1
        have hhalf : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
          rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
        rw [hhalf, hG'x'] at hb
        rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub]
        have h1 : (1 - 1 / 2 : T.carrier) * (sx' - τ) / (2 * kappaU (E' x')) = (sx' - τ) / (4 * kappaU (E' x')) := by ring
        have h2 := neg_le_abs (suppG' (E' x') τ - (-exitL (E' x') V₀))
        linarith only [hb, h1, h2]
    have hdiff_x : |suppG' (E' x) τ - (-exitL (E' x) V₀)| ≤ |τ - sx| / kappaU (E' x) := by
      rcases le_total sx τ with hle | hle
      · have hb := (suppG'_diff_bounds (E' x) (hF'.hS11 x) (hF'.hBeta x) hsx_lo hτ_lo.2 hle (ε := 1) one_pos)
        rw [map_one, hG'x] at hb
        have hnn : 0 ≤ suppG' (E' x) τ - (-exitL (E' x) V₀) := by
          have : (1 - 1 : T.carrier) * (τ - sx) / (2 * kappaU (E' x)) = 0 := by ring
          linarith only [hb.1, this]
        rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.2 hle)]
        linarith only [hb.2, show (1 + 1 : T.carrier) * (τ - sx) / (2 * kappaU (E' x)) = (τ - sx) / kappaU (E' x) by ring]
      · have hb := (suppG'_diff_bounds (E' x) (hF'.hS11 x) (hF'.hBeta x) hτ_lo.2 hsx_lo hle (ε := 1) one_pos)
        rw [map_one, hG'x] at hb
        have hnp : suppG' (E' x) τ - (-exitL (E' x) V₀) ≤ 0 := by
          have : (1 - 1 : T.carrier) * (sx - τ) / (2 * kappaU (E' x)) = 0 := by ring
          linarith only [hb.1, this]
        rw [abs_of_nonpos hnp, abs_of_nonpos (sub_nonpos.2 hle), neg_sub]
        linarith only [hb.2,
          show (1 + 1 : T.carrier) * (sx - τ) / (2 * kappaU (E' x)) = (sx - τ) / kappaU (E' x) by ring,
          show -(τ - sx) / kappaU (E' x) = (sx - τ) / kappaU (E' x) by ring]
    have htri : |suppG' (E' x') τ - (-exitL (E' x') V₀)| ≤
        |exitL (E' x') V₀ - exitL (E' x) V₀| + |suppG' (E' x) τ - (-exitL (E' x) V₀)| := by
      have : suppG' (E' x') τ - (-exitL (E' x') V₀) =
          (exitL (E' x') V₀ - exitL (E' x) V₀) + (suppG' (E' x) τ - (-exitL (E' x) V₀)) := by rw [hroot]; ring
      rw [this]; exact abs_add_le _ _
    have hL8 := hLdiff_lo.2 (δ / 8) (by positivity)
    rw [abs_div, abs_of_pos (div_pos hsu_pos hκx'), div_le_iff₀ (div_pos hsu_pos hκx'), abs_sub_comm] at hL8
    have hκ16 := hκ_xx'.2 (δ / 16) (by positivity)
    rw [abs_of_pos (div_pos hκx' hκx)] at hκ16
    have hτsx_le : |τ - sx| ≤ 2 * su := by
      rw [abs_le]; dsimp only [a, b] at haτ hτb; constructor <;> linarith only [haτ, hτb, hsx_band.1, hsx_band.2, hsu_pos]
    have hterm2 : |τ - sx| / kappaU (E' x) ≤ ofReal T (δ / 8) * (su / kappaU (E' x')) := by
      have h1 : |τ - sx| / kappaU (E' x) = (|τ - sx| * (kappaU (E' x') / kappaU (E' x))) / kappaU (E' x') := by
        field_simp [ne_of_gt hκx, ne_of_gt hκx']
      rw [h1]; conv_rhs => rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hκx')
      have h2 := mul_le_mul hτsx_le hκ16 (le_of_lt (div_pos hκx' hκx)) (by positivity)
      have h3 : 2 * su * ofReal T (δ / 16) = ofReal T (δ / 8) * su := by
        have h2' : (2 : T.carrier) * ofReal T (δ / 16) = ofReal T (δ / 8) := by
          rw [show (2 : T.carrier) = ofReal T 2 by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num,
              ← map_mul]; congr 1; ring
        have hmul' : (2 : T.carrier) * ofReal T (δ / 16) * su = ofReal T (δ / 8) * su := by rw [h2']
        linarith only [hmul', show 2 * su * ofReal T (δ / 16) = (2 * ofReal T (δ / 16)) * su by ring]
      linarith only [h2, h3]
    have htot : |τ - sx'| / (4 * kappaU (E' x')) ≤ (ofReal T (δ / 8) + ofReal T (δ / 8)) * (su / kappaU (E' x')) := by
      linarith only [hdiff_x', hdiff_x, htri, hL8, hterm2]
    have hsum : (ofReal T (δ / 8) + ofReal T (δ / 8)) * 4 = ofReal T δ := by
      rw [← map_add, show (4 : T.carrier) = ofReal T 4 by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num,
          ← map_mul]; congr 1; ring
    rw [abs_div, abs_of_pos hsu_pos, div_le_iff₀ hsu_pos]
    have hmul := (div_le_iff₀ (mul_pos (by norm_num : (0 : T.carrier) < 4) hκx')).1 htot
    have hrew : (ofReal T (δ / 8) + ofReal T (δ / 8)) * (su / kappaU (E' x')) * (4 * kappaU (E' x')) =
        ((ofReal T (δ / 8) + ofReal T (δ / 8)) * 4) * su := by field_simp [ne_of_gt hκx']
    rw [hrew, hsum] at hmul; exact hmul
  have hrew : τ / su - 1 = (τ - sx') / su + (sx' / su - 1) := by field_simp [hsu_ne]; ring
  rw [hrew]; exact hτ_diff_inf.add hsx'_rat

/-- Helper: under the Step-2 bootstrap, shearing by `mStar` with `mStar / su - 1 ∈ m_T`
preserves `FullDiamFamily` on the interior box `G' = {1..M₂-3}^2 × {12..M₂-3}`! -/
lemma shear_preserves_fullDiamFamily {T : UltraTree} {M₂ K : ℕ} (hM₂ : 20 ≤ M₂) (hK : K + 14 ≤ M₂)
    {E' : (Fin 3 → Fin M₂) → ShapeEllipseU T}
    (hF' : FullDiamFamily T M₂ E')
    (hg' : IsFactor10Growing T M₂ (fun x => rightV (E' x)) 2)
    {mStar : T.carrier}
    (hYmp'_lo : IsLittleO
      (rightY (E' ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩]) -
       rightY (E' ![⟨M₂ - 2, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩]))
      (exitSlope (E' ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨11, by omega⟩])
        (rightV (E' ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩])) /
       kappaU (E' ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨11, by omega⟩])))
    (hboot : ∀ w : Fin 3 → Fin M₂,
      1 ≤ (w 0).1 → (w 0).1 ≤ M₂ - 3 →
      1 ≤ (w 1).1 → (w 1).1 ≤ M₂ - 3 →
      12 ≤ (w 2).1 → (w 2).1 ≤ M₂ - 3 →
      let m₀ : Fin 3 → Fin M₂ := ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩]
      let p' : Fin 3 → Fin M₂ := ![⟨M₂ - 2, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩]
      let u  : Fin 3 → Fin M₂ := ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨11, by omega⟩]
      let V₀ := rightV (E' m₀)
      let su := exitSlope (E' u) V₀
      IsInfinitesimal (exitSlope (E' w) V₀ / su - 1) ∧
      exitL (E' w) V₀ ≤ rightY (E' m₀) ∧
      (∀ δ : ℝ, 0 < δ → rightY (E' p') - ofReal T δ * (su / kappaU (E' u)) < exitL (E' w) V₀))
    (hmStar : IsInfinitesimal (mStar /
      exitSlope (E' ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨11, by omega⟩])
        (rightV (E' ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩])) - 1)) :
    let idx : Fin 3 → Fin K → Fin M₂ := fun i t =>
      if i = 2 then ⟨t.1 + 12, by omega⟩ else ⟨t.1 + 1, by omega⟩
    FullDiamFamily T K (fun x => shearX (E' (fun i => idx i (x i))) mStar) := by
  let m₀ : Fin 3 → Fin M₂ := ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩]
  let p' : Fin 3 → Fin M₂ := ![⟨M₂ - 2, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩]
  let u  : Fin 3 → Fin M₂ := ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨11, by omega⟩]
  set V₀ := rightV (E' m₀)
  set su := exitSlope (E' u) V₀
  have hVu : V₀ < rightV (E' u) := hg'.1 m₀ u (Fin.lt_def.2 (by dsimp [m₀, u]; omega))
  obtain ⟨hsu_pos, _, _, hsu_rat, _⟩ := exitSlope_props (E' u) (hF'.hS11 u) (hF'.hBeta u) (sub_pos.2 hVu) (hF'.hV_inf m₀ u)
  let idx : Fin 3 → Fin K → Fin M₂ := fun i t =>
    if i = 2 then ⟨t.1 + 12, by omega⟩ else ⟨t.1 + 1, by omega⟩
  have hidx_mono : ∀ i, StrictMono (idx i) := fun i a b hab => by
    simp only [idx]; split_ifs <;> exact Fin.lt_def.2 (by dsimp; exact Nat.add_lt_add_right hab _)
  have hG'_mem : ∀ x : Fin 3 → Fin K,
      let w := fun i => idx i (x i)
      1 ≤ (w 0).1 ∧ (w 0).1 ≤ M₂ - 3 ∧ 1 ≤ (w 1).1 ∧ (w 1).1 ≤ M₂ - 3 ∧ 12 ≤ (w 2).1 ∧ (w 2).1 ≤ M₂ - 3 := by
    intro x
    simp only [idx, Fin.isValue, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  let E_G : (Fin 3 → Fin K) → ShapeEllipseU T := fun x => E' (fun i => idx i (x i))
  have hF_G : FullDiamFamily T K E_G := hF'.restrict idx hidx_mono
  have hsu_ne : su ≠ 0 := ne_of_gt hsu_pos
  -- Helper: `mStar ≪ sqrt(κ(E_G x))` for every `x`
  have hmStar_lo : ∀ x : Fin 3 → Fin K, IsLittleO mStar (sqrtU T (kappaU (E_G x))) := fun x => by
    have hm := hG'_mem x
    have hbx := hboot (fun i => idx i (x i)) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2
    have hVx : V₀ < rightV (E_G x) := hg'.1 m₀ _ (Fin.lt_def.2 (by dsimp [m₀, idx]; omega))
    obtain ⟨hsx_pos, _, _, _, hsx_lo⟩ := exitSlope_props (E_G x) (hF_G.hS11 x) (hF_G.hBeta x) (sub_pos.2 hVx) (hF'.hV_inf m₀ _)
    refine ⟨ne_of_gt (sqrtU_pos T (kappaU_pos (E_G x))), ?_⟩
    have hrew : mStar / sqrtU T (kappaU (E_G x)) =
        ((mStar / su) / (exitSlope (E_G x) V₀ / su)) * (exitSlope (E_G x) V₀ / sqrtU T (kappaU (E_G x))) := by
      field_simp [hsu_ne, ne_of_gt hsx_pos]
    rw [hrew]
    have hfin : IsFinite ((mStar / su) / (exitSlope (E_G x) V₀ / su)) :=
      isInfinitesimal_of_div_sub_one_mul (isInfinitesimal_div_sub_one hmStar hbx.1)
    exact hfin.mul_infinitesimal hsx_lo.2
  -- Helper: `|exitL x - exitL y| ≪ su / κ(u)` for all `x, y`
  have hLdiff_u : ∀ x y : Fin 3 → Fin K,
      IsLittleO (exitL (E_G x) V₀ - exitL (E_G y) V₀) (su / kappaU (E' u)) := fun x y => by
    have hmx := hG'_mem x; have hmy := hG'_mem y
    have hbx := hboot (fun i => idx i (x i)) hmx.1 hmx.2.1 hmx.2.2.1 hmx.2.2.2.1 hmx.2.2.2.2.1 hmx.2.2.2.2.2
    have hby := hboot (fun i => idx i (y i)) hmy.1 hmy.2.1 hmy.2.2.1 hmy.2.2.2.1 hmy.2.2.2.2.1 hmy.2.2.2.2.2
    refine ⟨ne_of_gt (div_pos hsu_pos (kappaU_pos (E' u))), ?_⟩
    intro δ hδ
    have hδ2 : 0 < δ / 2 := half_pos hδ
    have hY := hYmp'_lo.2 (δ / 2) hδ2
    rw [abs_div, abs_of_pos (div_pos hsu_pos (kappaU_pos (E' u))), div_le_iff₀ (div_pos hsu_pos (kappaU_pos (E' u)))] at hY
    have h1 := hbx.2.2 (δ / 2) hδ2; have h2 := hby.2.2 (δ / 2) hδ2
    rw [abs_div, abs_of_pos (div_pos hsu_pos (kappaU_pos (E' u))), div_le_iff₀ (div_pos hsu_pos (kappaU_pos (E' u)))]
    have hδsum : ofReal T (δ / 2) + ofReal T (δ / 2) = ofReal T δ := by rw [← map_add]; congr 1; ring
    have habs : |exitL (E_G x) V₀ - exitL (E_G y) V₀| ≤
        |rightY (E' m₀) - rightY (E' p')| + ofReal T (δ / 2) * (su / kappaU (E' u)) := by
      rw [abs_le]
      have hY' := le_abs_self (rightY (E' m₀) - rightY (E' p'))
      have hY'' := neg_le_abs (rightY (E' m₀) - rightY (E' p'))
      constructor <;> linarith only [hbx.2.1, hby.2.1, h1, h2, hY', hY'']
    linarith only [habs, hY, show ofReal T (δ / 2) * (su / kappaU (E' u)) + ofReal T (δ / 2) * (su / kappaU (E' u)) =
      ofReal T δ * (su / kappaU (E' u)) by rw [← add_mul, hδsum]]
  -- Helper: `s11` and `kappaU` ratio for `shearX (E_G x) mStar`
  have hs11_sh : ∀ x : Fin 3 → Fin K, IsInfinitesimal ((shearX (E_G x) mStar).s11 - 1) := fun x => by
    rw [(shearX_fields (E_G x) mStar).2.2.1]
    have hq := suppQ_ratio_sub_one_inf (E_G x) (hF_G.hS11 x) (hF_G.hBeta x) (hmStar_lo x)
    have h1 : suppQ (E_G x) mStar - 1 = (suppQ (E_G x) mStar / (E_G x).s11) * (E_G x).s11 - 1 := by
      field_simp [ne_of_gt (E_G x).hs11]
    rw [h1]
    exact isInfinitesimal_mul_sub_one hq (hF_G.hS11 x)
  have hκ_sh_rat : ∀ x : Fin 3 → Fin K, IsInfinitesimal (kappaU (shearX (E_G x) mStar) / kappaU (E_G x) - 1) := fun x => by
    have hdet : (shearX (E_G x) mStar).det = (E_G x).det := (shearX_fields (E_G x) mStar).2.2.2.2.2.1
    have hrew : kappaU (shearX (E_G x) mStar) / kappaU (E_G x) =
        (sqrtU T (shearX (E_G x) mStar).s11 / sqrtU T (E_G x).s11) ^ 3 := by
      simp only [kappaU, hdet]
      field_simp [ne_of_gt (E_G x).det_pos, ne_of_gt (sqrtU_pos T (E_G x).hs11)]
    rw [hrew]
    have h1 := isInfinitesimal_div_sub_one
      (isInfinitesimal_sqrtU_sub_one (le_of_lt (shearX (E_G x) mStar).hs11) (hs11_sh x))
      (isInfinitesimal_sqrtU_sub_one (le_of_lt (E_G x).hs11) (hF_G.hS11 x))
    have h2 := isInfinitesimal_mul_sub_one h1 h1
    simpa [pow_succ, pow_zero] using isInfinitesimal_mul_sub_one h2 h1
  refine
    { hord := fun x y => by rw [shearX_subset_iff]; exact hF_G.hord x y
      hArea_inf := fun x => by rw [(shearX_fields _ _).2.2.2.2.2.2]; exact hF_G.hArea_inf x
      hArea_x3 := fun x y h => by
        rw [(shearX_fields _ _).2.2.2.2.2.2, (shearX_fields _ _).2.2.2.2.2.2]; exact hF_G.hArea_x3 x y h
      hArea_x2 := fun x y h2 h1 => by
        rw [(shearX_fields _ _).2.2.2.2.2.2, (shearX_fields _ _).2.2.2.2.2.2]; exact hF_G.hArea_x2 x y h2 h1
      hS11 := hs11_sh
      hBeta := fun x => ?_
      hV_inf := fun x y => ?_
      hSep := fun q₁ q₂ hq2 hlow _ => ?_ }
  · -- `hBeta` for `shearX (E_G x) mStar`
    set e := E_G x
    set e' := shearX e mStar
    have hdet : e.s22 = e.s12 ^ 2 / e.s11 + e.det / e.s11 := by
      simp only [det]; field_simp [ne_of_gt e.hs11]; ring
    have hs12' : e'.s12 = e.s12 * (1 - (e.s12 / e.s11) * mStar) - (e.det / e.s11) * mStar := by
      rw [(shearX_fields e mStar).2.2.2.1, hdet]; field_simp [ne_of_gt e.hs11]; ring
    have hrew : e'.s12 / e'.s11 * sqrtU T (kappaU e') =
        (e.s11 / e'.s11) * sqrtU T (kappaU e' / kappaU e) *
        ((e.s12 / e.s11 * sqrtU T (kappaU e)) * (1 - (e.s12 / e.s11 * sqrtU T (kappaU e)) * (mStar / sqrtU T (kappaU e))) -
          (mStar / sqrtU T (kappaU e)) / (2 * sqrtU T e.s11)) := by
      rw [hs12', sqrtU_div T (le_of_lt (kappaU_pos e'))]
      have hκsq : (sqrtU T (kappaU e)) ^ 2 = kappaU e := sqrtU_sq T (le_of_lt (kappaU_pos e))
      have ha_sq : (sqrtU T e.s11) ^ 2 = e.s11 := sqrtU_sq T (le_of_lt e.hs11)
      have hterm : e.det / e.s11 * mStar / e.s11 * sqrtU T (kappaU e) =
          (mStar / sqrtU T (kappaU e)) / (2 * sqrtU T e.s11) := by
        set a := sqrtU T e.s11
        set sk := sqrtU T (kappaU e)
        have hκ_eq : kappaU e = a ^ 3 / (2 * e.det) := rfl
        have hne1 : a ≠ 0 := ne_of_gt (sqrtU_pos T e.hs11)
        have hne2 : e.det ≠ 0 := ne_of_gt e.det_pos
        have hne3 : sk ≠ 0 := ne_of_gt (sqrtU_pos T (kappaU_pos e))
        have h1 : (mStar / sk) / (2 * a) = mStar * sk / (2 * a * kappaU e) := by
          have hsq' : kappaU e = sk ^ 2 := hκsq.symm
          rw [hsq']; field_simp [hne1, hne3]
        change e.det / e.s11 * mStar / e.s11 * sk = (mStar / sk) / (2 * a)
        rw [h1, hκ_eq, ← ha_sq]; field_simp [hne1, hne2]
      have hne1 : e.s11 ≠ 0 := ne_of_gt e.hs11
      have hne2 : e'.s11 ≠ 0 := ne_of_gt e'.hs11
      have hne3 : sqrtU T (kappaU e) ≠ 0 := ne_of_gt (sqrtU_pos T (kappaU_pos e))
      have hne4 : sqrtU T (kappaU e') ≠ 0 := ne_of_gt (sqrtU_pos T (kappaU_pos e'))
      rw [← hterm]
      field_simp [hne1, hne2, hne3, hne4]
    rw [hrew]
    have hf1 : IsFinite (e.s11 / e'.s11) :=
      isInfinitesimal_of_div_sub_one_mul (isInfinitesimal_div_sub_one (hF_G.hS11 x) (hs11_sh x))
    have hf2 : IsFinite (sqrtU T (kappaU e' / kappaU e)) :=
      isInfinitesimal_of_div_sub_one_mul (isInfinitesimal_sqrtU_sub_one (le_of_lt (div_pos (kappaU_pos e') (kappaU_pos e))) (hκ_sh_rat x))
    have hfβ : IsFinite (e.s12 / e.s11 * sqrtU T (kappaU e)) := hF_G.hBeta x
    have hfm : IsInfinitesimal (mStar / sqrtU T (kappaU e)) := (hmStar_lo x).2
    have hfa_inv : IsFinite ((2 * sqrtU T e.s11)⁻¹) := by
      have ha := isInfinitesimal_sqrtU_sub_one (le_of_lt e.hs11) (hF_G.hS11 x)
      have hinv := isInfinitesimal_inv_sub_one ha
      have h2inv : IsFinite ((2 : T.carrier)⁻¹) := ⟨1, by rw [map_one, abs_of_pos (by norm_num)]; norm_num⟩
      simpa [mul_inv] using (isInfinitesimal_of_div_sub_one_mul hinv).mul h2inv
    exact (hf1.mul hf2).mul ((hfβ.mul ((isFinite_one T).sub (hfβ.mul hfm.isFinite))).sub (by rw [div_eq_mul_inv]; exact hfm.isFinite.mul hfa_inv))
  · -- `hV_inf`: `rightV (shearX (E_G y) mStar) - rightV (shearX (E_G x) mStar) ∈ m_T`
    have hterm_inf : ∀ z : Fin 3 → Fin K,
        IsInfinitesimal (suppG (E_G z) mStar - (V₀ - mStar * exitL (E_G z) V₀)) := fun z => by
      have hm := hG'_mem z
      have hbz := hboot (fun i => idx i (z i)) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2
      have hVz : V₀ < rightV (E_G z) := hg'.1 m₀ _ (Fin.lt_def.2 (by dsimp [m₀, idx]; omega))
      obtain ⟨hsz_pos, hGz, hG'z, hsz_rat, hsz_lo⟩ := exitSlope_props (E_G z) (hF_G.hS11 z) (hF_G.hBeta z) (sub_pos.2 hVz) (hF'.hV_inf m₀ _)
      have htz := suppG_taylor_bounds (E_G z) (hF_G.hS11 z) (hF_G.hBeta z) hsz_lo (hmStar_lo z) (ε := 1) one_pos
      rw [hGz, hG'z, map_one] at htz
      have hrew : suppG (E_G z) mStar - (V₀ - mStar * exitL (E_G z) V₀) =
          suppG (E_G z) mStar - (V₀ - exitSlope (E_G z) V₀ * exitL (E_G z) V₀) -
            (-exitL (E_G z) V₀) * (mStar - exitSlope (E_G z) V₀) := by ring
      rw [hrew]
      have hnn : 0 ≤ suppG (E_G z) mStar - (V₀ - exitSlope (E_G z) V₀ * exitL (E_G z) V₀) -
          (-exitL (E_G z) V₀) * (mStar - exitSlope (E_G z) V₀) := by
        have h0 : (1 - 1 : T.carrier) * (mStar - exitSlope (E_G z) V₀) ^ 2 / (4 * kappaU (E_G z)) = 0 := by ring
        linarith only [htz.1, h0]
      -- `(mStar - sz)^2 / (2 κ(z)) ≤ 2 * (V(z) - V₀) ∈ m_T`
      have hmsz_inf : IsInfinitesimal ((mStar - exitSlope (E_G z) V₀) / su) := by
        have : (mStar - exitSlope (E_G z) V₀) / su = (mStar / su - 1) - (exitSlope (E_G z) V₀ / su - 1) := by
          field_simp [hsu_ne]; ring
        rw [this]; exact hmStar.sub hbz.1
      have hsq_le : (1 + 1) * (mStar - exitSlope (E_G z) V₀) ^ 2 / (4 * kappaU (E_G z)) ≤
          4 * (rightV (E_G z) - V₀) := by
        have h1 : |mStar - exitSlope (E_G z) V₀| ≤ exitSlope (E_G z) V₀ := by
          have ha := hmsz_inf (1 / 2) (by norm_num)
          have hb := hbz.1 (1 / 2) (by norm_num)
          have h2 : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
            rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
          rw [h2, abs_div, abs_of_pos hsu_pos, div_le_iff₀ hsu_pos] at ha
          rw [h2, abs_le] at hb
          have hsz_ge : (1 / 2 : T.carrier) * su ≤ exitSlope (E_G z) V₀ := (le_div_iff₀ hsu_pos).1 (by linarith only [hb.1])
          linarith only [ha, hsz_ge]
        have h2 : exitSlope (E_G z) V₀ ^ 2 ≤ 8 * (rightV (E_G z) - V₀) * kappaU (E_G z) := by
          have hr := abs_le.1 (hsz_rat (1 / 4) (by norm_num))
          have h4 : ofReal T (1 / 4 : ℝ) = (1 / 4 : T.carrier) := by
            rw [show (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
          rw [h4] at hr
          set Sz := 2 * sqrtU T ((rightV (E_G z) - V₀) * kappaU (E_G z))
          have hSz_pos : 0 < Sz := mul_pos two_pos (sqrtU_pos T (mul_pos (sub_pos.2 hVz) (kappaU_pos (E_G z))))
          have hle : exitSlope (E_G z) V₀ ≤ (1 + 1 / 4) * Sz :=
            (div_le_iff₀ hSz_pos).1 (by linarith only [hr.2])
          have hsq := pow_le_pow_left₀ (le_of_lt hsz_pos) hle 2
          rw [mul_pow] at hsq
          have hSz_sq : Sz ^ 2 = 4 * (rightV (E_G z) - V₀) * kappaU (E_G z) := by
            simp only [Sz, mul_pow, sqrtU_sq T (le_of_lt (mul_pos (sub_pos.2 hVz) (kappaU_pos (E_G z))))]; ring
          rw [hSz_sq] at hsq
          have hpos' : 0 < (rightV (E_G z) - V₀) * kappaU (E_G z) := mul_pos (sub_pos.2 hVz) (kappaU_pos (E_G z))
          have h25 : (25 / 4 : T.carrier) * ((rightV (E_G z) - V₀) * kappaU (E_G z)) ≤
              8 * ((rightV (E_G z) - V₀) * kappaU (E_G z)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt hpos')
          linarith only [hsq, h25,
            show (1 + 1 / 4 : T.carrier) ^ 2 * (4 * (rightV (E_G z) - V₀) * kappaU (E_G z)) =
              (25 / 4 : T.carrier) * ((rightV (E_G z) - V₀) * kappaU (E_G z)) by ring,
            show 8 * (rightV (E_G z) - V₀) * kappaU (E_G z) = 8 * ((rightV (E_G z) - V₀) * kappaU (E_G z)) by ring]
        have hsq1 : (mStar - exitSlope (E_G z) V₀) ^ 2 ≤ exitSlope (E_G z) V₀ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [div_le_iff₀ (mul_pos (by norm_num : (0 : T.carrier) < 4) (kappaU_pos (E_G z)))]
        have hm2 := mul_le_mul_of_nonneg_left (le_trans hsq1 h2) (by norm_num : (0 : T.carrier) ≤ 2)
        linarith only [hm2,
          show (1 + 1 : T.carrier) * (mStar - exitSlope (E_G z) V₀) ^ 2 = 2 * (mStar - exitSlope (E_G z) V₀) ^ 2 by ring,
          show 4 * (rightV (E_G z) - V₀) * (4 * kappaU (E_G z)) = 2 * (8 * (rightV (E_G z) - V₀) * kappaU (E_G z)) by ring]
      have h4fin : IsFinite (4 : T.carrier) := ⟨4, by
        have h4 : ofReal T (4 : ℝ) = (4 : T.carrier) := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num
        rw [h4, abs_of_pos (by norm_num)]⟩
      refine (h4fin.mul_infinitesimal (hF'.hV_inf m₀ (fun i => idx i (z i)))).of_abs_le ?_
      rw [abs_of_nonneg hnn, abs_of_pos (mul_pos (by norm_num : (0 : T.carrier) < 4) (sub_pos.2 hVz))]
      exact le_trans htz.2 hsq_le
    have hV_eq : ∀ z : Fin 3 → Fin K, rightV (shearX (E_G z) mStar) = suppG (E_G z) mStar := fun z => by
      rw [← suppG_zero, shearX_suppG, zero_add]
    rw [hV_eq y, hV_eq x]
    have hdecomp : suppG (E_G y) mStar - suppG (E_G x) mStar =
        (suppG (E_G y) mStar - (V₀ - mStar * exitL (E_G y) V₀)) -
        (suppG (E_G x) mStar - (V₀ - mStar * exitL (E_G x) V₀)) +
        mStar * (exitL (E_G x) V₀ - exitL (E_G y) V₀) := by ring
    rw [hdecomp]
    have hmid : IsInfinitesimal (mStar * (exitL (E_G x) V₀ - exitL (E_G y) V₀)) := by
      have hrew : mStar * (exitL (E_G x) V₀ - exitL (E_G y) V₀) =
          (mStar / su) * ((exitL (E_G x) V₀ - exitL (E_G y) V₀) / (su / kappaU (E' u))) * (su ^ 2 / kappaU (E' u)) := by
        field_simp [hsu_ne, ne_of_gt (kappaU_pos (E' u))]
      rw [hrew]
      have hsu2_inf : IsInfinitesimal (su ^ 2 / kappaU (E' u)) := by
        have hr := abs_le.1 (hsu_rat (1 / 4) (by norm_num))
        have h4 : ofReal T (1 / 4 : ℝ) = (1 / 4 : T.carrier) := by
          rw [show (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
        rw [h4] at hr
        set Su := 2 * sqrtU T ((rightV (E' u) - V₀) * kappaU (E' u))
        have hSu_pos : 0 < Su := mul_pos two_pos (sqrtU_pos T (mul_pos (sub_pos.2 hVu) (kappaU_pos (E' u))))
        have hle : su ≤ (1 + 1 / 4 : T.carrier) * Su := (div_le_iff₀ hSu_pos).1 (by linarith only [hr.2])
        have hsq := pow_le_pow_left₀ (le_of_lt hsu_pos) hle 2
        rw [mul_pow] at hsq
        have hSu_sq : Su ^ 2 = 4 * (rightV (E' u) - V₀) * kappaU (E' u) := by
          simp only [Su, mul_pow, sqrtU_sq T (le_of_lt (mul_pos (sub_pos.2 hVu) (kappaU_pos (E' u))))]; ring
        rw [hSu_sq] at hsq
        have hbd : su ^ 2 / kappaU (E' u) ≤ 8 * (rightV (E' u) - V₀) := by
          rw [div_le_iff₀ (kappaU_pos (E' u))]
          have hpos' : 0 < (rightV (E' u) - V₀) * kappaU (E' u) := mul_pos (sub_pos.2 hVu) (kappaU_pos (E' u))
          linarith only [hsq, hpos', show (1 + 1 / 4 : T.carrier) ^ 2 * (4 * (rightV (E' u) - V₀) * kappaU (E' u)) =
            (25 / 4 : T.carrier) * ((rightV (E' u) - V₀) * kappaU (E' u)) by ring,
            show 8 * (rightV (E' u) - V₀) * kappaU (E' u) = 8 * ((rightV (E' u) - V₀) * kappaU (E' u)) by ring]
        have h8fin : IsFinite (8 : T.carrier) := ⟨8, by
          have h8 : ofReal T (8 : ℝ) = (8 : T.carrier) := by
            rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num
          rw [h8, abs_of_pos (by norm_num)]⟩
        exact IsInfinitesimal.of_abs_le
          (by rw [abs_of_pos (div_pos (sq_pos_of_ne_zero hsu_ne) (kappaU_pos (E' u))),
                  abs_of_pos (mul_pos (by norm_num : (0 : T.carrier) < 8) (sub_pos.2 hVu))]; exact hbd)
          (h8fin.mul_infinitesimal (hF'.hV_inf m₀ u))
      exact ((isInfinitesimal_of_div_sub_one_mul hmStar).mul (hLdiff_u x y).2.isFinite).mul_infinitesimal hsu2_inf
    exact ((hterm_inf y).sub (hterm_inf x)).add hmid
  · -- `hSep`: Taylor expansion around `s_{q₂}` and `s_{q₁}` forces `|sStar - mStar| ≪ su ≪ sqrt(κ(q₂))`!
    have hVq12 : rightV (E_G q₁) < rightV (E_G q₂) :=
      hg'.1 (fun i => idx i (q₁ i)) (fun i => idx i (q₂ i)) (hidx_mono 2 hq2)
    obtain ⟨sStar, hsStar_lo, hsep⟩ := hF_G.hSep q₁ q₂ hq2 hlow (le_of_lt hVq12)
    have hmq1 := hG'_mem q₁; have hmq2 := hG'_mem q₂
    have hbq1 := hboot (fun i => idx i (q₁ i)) hmq1.1 hmq1.2.1 hmq1.2.2.1 hmq1.2.2.2.1 hmq1.2.2.2.2.1 hmq1.2.2.2.2.2
    have hbq2 := hboot (fun i => idx i (q₂ i)) hmq2.1 hmq2.2.1 hmq2.2.2.1 hmq2.2.2.2.1 hmq2.2.2.2.2.1 hmq2.2.2.2.2.2
    have hVq1 : V₀ < rightV (E_G q₁) := hg'.1 m₀ _ (Fin.lt_def.2 (by dsimp [m₀, idx]; omega))
    have hVq2 : V₀ < rightV (E_G q₂) := lt_trans hVq1 hVq12
    obtain ⟨hs1_pos, hG1, hG'1, _, hs1_lo⟩ := exitSlope_props (E_G q₁) (hF_G.hS11 q₁) (hF_G.hBeta q₁) (sub_pos.2 hVq1) (hF'.hV_inf m₀ _)
    obtain ⟨hs2_pos, hG2, hG'2, _, hs2_lo⟩ := exitSlope_props (E_G q₂) (hF_G.hS11 q₂) (hF_G.hBeta q₂) (sub_pos.2 hVq2) (hF'.hV_inf m₀ _)
    set s1 := exitSlope (E_G q₁) V₀
    set s2 := exitSlope (E_G q₂) V₀
    have hκ1 : 0 < kappaU (E_G q₁) := kappaU_pos (E_G q₁)
    have hκ2 : 0 < kappaU (E_G q₂) := kappaU_pos (E_G q₂)
    have hκ12 : IsLittleO (kappaU (E_G q₂)) (kappaU (E_G q₁)) := hF_G.kappa_x3 hq2
    have hκu2 : IsLittleO (kappaU (E_G q₂)) (kappaU (E' u)) :=
      hF'.kappa_x3 (Fin.lt_def.2 (by dsimp [u, idx]; omega))
    have hsStar_lo_1 : IsLittleO sStar (sqrtU T (kappaU (E_G q₁))) := by
      refine ⟨ne_of_gt (sqrtU_pos T hκ1), ?_⟩
      have hrew : sStar / sqrtU T (kappaU (E_G q₁)) =
          (sStar / sqrtU T (kappaU (E_G q₂))) * sqrtU T (kappaU (E_G q₂) / kappaU (E_G q₁)) := by
        rw [sqrtU_div T (le_of_lt hκ2)]
        field_simp [ne_of_gt (sqrtU_pos T hκ2), ne_of_gt (sqrtU_pos T hκ1)]
      rw [hrew]
      have hle1 : kappaU (E_G q₂) / kappaU (E_G q₁) ≤ 1 := by
        have h := hκ12.2 1 one_pos; rwa [abs_of_pos (div_pos hκ2 hκ1), map_one] at h
      have hf : IsFinite (sqrtU T (kappaU (E_G q₂) / kappaU (E_G q₁))) :=
        ⟨1, by rw [map_one, abs_of_pos (sqrtU_pos T (div_pos hκ2 hκ1))]; simpa [sqrtU_one] using sqrtU_le_sqrtU T hle1⟩
      exact hsStar_lo.2.mul_finite hf
    -- Prove `IsInfinitesimal ((sStar - s2) / su)` via Taylor expansion around `s2` and `s1`!
    have hδ_inf : IsInfinitesimal ((sStar - s2) / su) := by
      set d := sStar - s2
      have ht2 := (suppG_taylor_bounds (E_G q₂) (hF_G.hS11 q₂) (hF_G.hBeta q₂) hs2_lo hsStar_lo (ε := 1 / 2) (by norm_num)).1
      have ht1 := (suppG_taylor_bounds (E_G q₁) (hF_G.hS11 q₁) (hF_G.hBeta q₁) hs1_lo hsStar_lo_1 (ε := 1) one_pos).2
      have hhalf : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
        rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
      rw [hhalf, hG2, hG'2] at ht2; rw [map_one, hG1, hG'1] at ht1
      have hineq : d ^ 2 / (8 * kappaU (E_G q₂)) <
          sStar * (exitL (E_G q₂) V₀ - exitL (E_G q₁) V₀) + (sStar - s1) ^ 2 / (2 * kappaU (E_G q₁)) := by
        have hrew2 : (1 - 1 / 2 : T.carrier) * d ^ 2 / (4 * kappaU (E_G q₂)) = d ^ 2 / (8 * kappaU (E_G q₂)) := by ring
        have hrew1 : (1 + 1 : T.carrier) * (sStar - s1) ^ 2 / (4 * kappaU (E_G q₁)) = (sStar - s1) ^ 2 / (2 * kappaU (E_G q₁)) := by ring
        linarith only [ht2, ht1, hsep, hrew2, hrew1,
          show V₀ - s2 * exitL (E_G q₂) V₀ + (-exitL (E_G q₂) V₀) * (sStar - s2) = V₀ - sStar * exitL (E_G q₂) V₀ by ring,
          show V₀ - s1 * exitL (E_G q₁) V₀ + (-exitL (E_G q₁) V₀) * (sStar - s1) = V₀ - sStar * exitL (E_G q₁) V₀ by ring]
      intro ε hε
      set η := min 1 ε
      have hη_pos : 0 < η := lt_min one_pos hε
      -- Multiply `hineq` by `kappaU (E_G q₂)`
      have hmul := mul_lt_mul_of_pos_right hineq hκ2
      have hL : d ^ 2 / (8 * kappaU (E_G q₂)) * kappaU (E_G q₂) = d ^ 2 / 8 := by field_simp [ne_of_gt hκ2]
      rw [hL, add_mul] at hmul
      -- Bound `(sStar - s1)^2 / (2 κ1) * κ2 ≤ d^2 / 32 + (η^2 / 32) * su^2`
      have hκ_sm : kappaU (E_G q₂) / kappaU (E_G q₁) ≤ ofReal T (min (1 / 32) (η ^ 2 / 64)) := by
        have h := hκ12.2 (min (1 / 32) (η ^ 2 / 64)) (lt_min (by norm_num) (by positivity))
        rwa [abs_of_pos (div_pos hκ2 hκ1)] at h
      have hs21_sm : |s2 - s1| ≤ su := by
        have h1 := abs_le.1 (hbq1.1 (1 / 4) (by norm_num))
        have h2 := abs_le.1 (hbq2.1 (1 / 4) (by norm_num))
        have h4 : ofReal T (1 / 4 : ℝ) = (1 / 4 : T.carrier) := by
          rw [show (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
        rw [h4] at h1 h2
        have hsub : |(s2 - s1) / su| ≤ 1 / 2 := by
          rw [show (s2 - s1) / su = (s2 / su - 1) - (s1 / su - 1) by field_simp [hsu_ne]; ring, abs_le]
          constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
        rw [abs_div, abs_of_pos hsu_pos, div_le_iff₀ hsu_pos] at hsub
        linarith only [hsub, hsu_pos]
      have hterm1 : (sStar - s1) ^ 2 / (2 * kappaU (E_G q₁)) * kappaU (E_G q₂) ≤
          d ^ 2 / 32 + ofReal T (η ^ 2 / 64) * su ^ 2 := by
        have hrew : (sStar - s1) ^ 2 / (2 * kappaU (E_G q₁)) * kappaU (E_G q₂) =
            (sStar - s1) ^ 2 / 2 * (kappaU (E_G q₂) / kappaU (E_G q₁)) := by field_simp [ne_of_gt hκ1]
        rw [hrew]
        have hsq_s1 : (sStar - s1) ^ 2 ≤ 2 * d ^ 2 + 2 * (s2 - s1) ^ 2 := by
          have hnn := sq_nonneg (d - (s2 - s1))
          linarith only [hnn, show 2 * d ^ 2 + 2 * (s2 - s1) ^ 2 - (sStar - s1) ^ 2 = (d - (s2 - s1)) ^ 2 by simp only [d]; ring]
        have hsq_21 : (s2 - s1) ^ 2 ≤ su ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs21_sm 2
        have hm1 : kappaU (E_G q₂) / kappaU (E_G q₁) ≤ (1 / 32 : T.carrier) := by
          have h := le_trans hκ_sm ((ofReal_le_iff T).2 (min_le_left _ _))
          have h32 : ofReal T (1 / 32 : ℝ) = (1 / 32 : T.carrier) := by
            rw [show (1 / 32 : ℝ) = ((1 / 32 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
          rwa [h32] at h
        have hm2 : kappaU (E_G q₂) / kappaU (E_G q₁) ≤ ofReal T (η ^ 2 / 64) :=
          le_trans hκ_sm ((ofReal_le_iff T).2 (min_le_right _ _))
        have h1 := mul_le_mul_of_nonneg_right (show (sStar - s1) ^ 2 / 2 ≤ d ^ 2 + su ^ 2 by linarith only [hsq_s1, hsq_21]) (le_of_lt (div_pos hκ2 hκ1))
        have h2 := mul_le_mul_of_nonneg_left hm1 (sq_nonneg d)
        have h3 := mul_le_mul_of_nonneg_left hm2 (sq_nonneg su)
        linarith only [h1, h2, h3, show (d ^ 2 + su ^ 2) * (kappaU (E_G q₂) / kappaU (E_G q₁)) =
          d ^ 2 * (kappaU (E_G q₂) / kappaU (E_G q₁)) + su ^ 2 * (kappaU (E_G q₂) / kappaU (E_G q₁)) by ring]
      -- Bound `sStar * (L2 - L1) * κ2 ≤ d^2 / 32 + (η^2 / 64) * su^2`
      have hterm2 : sStar * (exitL (E_G q₂) V₀ - exitL (E_G q₁) V₀) * kappaU (E_G q₂) ≤
          d ^ 2 / 32 + ofReal T (η ^ 2 / 64) * su ^ 2 := by
        have hL_bd : |exitL (E_G q₂) V₀ - exitL (E_G q₁) V₀| * kappaU (E_G q₂) ≤
            ofReal T (η ^ 2 / 256) * su := by
          have hL1 := (hLdiff_u q₂ q₁).2 1 one_pos
          rw [map_one, abs_div, abs_of_pos (div_pos hsu_pos (kappaU_pos (E' u))), div_le_iff₀ (div_pos hsu_pos (kappaU_pos (E' u)))] at hL1
          have hκ' := hκu2.2 (η ^ 2 / 256) (by positivity)
          rw [abs_of_pos (div_pos hκ2 (kappaU_pos (E' u)))] at hκ'
          have h1 := mul_le_mul_of_nonneg_right hL1 (le_of_lt hκ2)
          have h2 : 1 * (su / kappaU (E' u)) * kappaU (E_G q₂) = (kappaU (E_G q₂) / kappaU (E' u)) * su := by
            field_simp [ne_of_gt (kappaU_pos (E' u))]
          have h3 := mul_le_mul_of_nonneg_right hκ' (le_of_lt hsu_pos)
          linarith only [h1, h2, h3]
        have hs2_le : s2 ≤ 2 * su := by
          have h := abs_le.1 (hbq2.1 (1 / 2) (by norm_num))
          have h2 : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
            rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
          rw [h2] at h
          have hs2_div : s2 / su ≤ 1 + 1 / 2 := by change exitSlope (E_G q₂) V₀ / su ≤ _; linarith only [h.2]
          have hmul := (div_le_iff₀ hsu_pos).1 hs2_div
          linarith only [hmul, hsu_pos]
        have hsStar_abs : |sStar| ≤ |d| + 2 * su := by
          have : sStar = d + s2 := by simp only [d]; ring
          rw [this]; linarith only [abs_add_le d s2, abs_of_pos hs2_pos, hs2_le]
        have hmul_abs : sStar * (exitL (E_G q₂) V₀ - exitL (E_G q₁) V₀) * kappaU (E_G q₂) ≤
            (|d| + 2 * su) * (ofReal T (η ^ 2 / 256) * su) := by
          have h1 : sStar * (exitL (E_G q₂) V₀ - exitL (E_G q₁) V₀) * kappaU (E_G q₂) ≤
              |sStar| * (|exitL (E_G q₂) V₀ - exitL (E_G q₁) V₀| * kappaU (E_G q₂)) := by
            have := le_abs_self (sStar * (exitL (E_G q₂) V₀ - exitL (E_G q₁) V₀) * kappaU (E_G q₂))
            conv_rhs at this => rw [abs_mul, abs_mul, abs_of_pos hκ2, mul_assoc]
            exact this
          exact le_trans h1 (mul_le_mul hsStar_abs hL_bd
            (mul_nonneg (abs_nonneg _) (le_of_lt hκ2)) (by linarith only [abs_nonneg d, hsu_pos]))
        have hη_sq_le : ofReal T (η ^ 2 / 256) ≤ 1 / 256 := by
          have h := (ofReal_le_iff T).2 (show η ^ 2 / 256 ≤ 1 / 256 by nlinarith [min_le_left (1 : ℝ) ε])
          have h256 : ofReal T (1 / 256 : ℝ) = (1 / 256 : T.carrier) := by
            rw [show (1 / 256 : ℝ) = ((1 / 256 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
          rwa [h256] at h
        have hηT_nn : 0 ≤ ofReal T (η ^ 2 / 256) := by
          simpa [map_zero] using (ofReal_le_iff T).2 (by positivity : (0 : ℝ) ≤ η ^ 2 / 256)
        have hamgm : |d| * (ofReal T (η ^ 2 / 256) * su) ≤
            d ^ 2 / 32 + 8 * (ofReal T (η ^ 2 / 256) * su) ^ 2 := by
          have hnn := sq_nonneg (|d| / 4 - 4 * (ofReal T (η ^ 2 / 256) * su))
          have hsqd : |d| ^ 2 = d ^ 2 := sq_abs d
          linarith only [hnn, hsqd, show d ^ 2 / 32 + 8 * (ofReal T (η ^ 2 / 256) * su) ^ 2 -
            |d| * (ofReal T (η ^ 2 / 256) * su) = (1 / 2 : T.carrier) * (|d| / 4 - 4 * (ofReal T (η ^ 2 / 256) * su)) ^ 2 + (d ^ 2 - |d| ^ 2) / 32 by ring]
        have h8sq : 8 * (ofReal T (η ^ 2 / 256) * su) ^ 2 ≤ ofReal T (η ^ 2 / 256) * su ^ 2 := by
          rw [mul_pow, ← mul_assoc]
          have h1 : 8 * ofReal T (η ^ 2 / 256) ^ 2 ≤ ofReal T (η ^ 2 / 256) := by
            have := mul_le_mul_of_nonneg_left hη_sq_le hηT_nn
            linarith only [this, sq (ofReal T (η ^ 2 / 256)), hηT_nn]
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg su)
        have h3to64 : 3 * ofReal T (η ^ 2 / 256) ≤ ofReal T (η ^ 2 / 64) := by
          have h3 : (3 : T.carrier) * ofReal T (η ^ 2 / 256) = ofReal T (3 * (η ^ 2 / 256)) := by
            rw [show (3 : T.carrier) = ofReal T 3 by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num,
                ← map_mul]
          rw [h3]; exact (ofReal_le_iff T).2 (by nlinarith)
        have hfinal := mul_le_mul_of_nonneg_right h3to64 (sq_nonneg su)
        linarith only [hmul_abs, hamgm, h8sq, hfinal,
          show (|d| + 2 * su) * (ofReal T (η ^ 2 / 256) * su) =
            |d| * (ofReal T (η ^ 2 / 256) * su) + 2 * ofReal T (η ^ 2 / 256) * su ^ 2 by ring]
      have hd_sq : d ^ 2 ≤ (ofReal T η * su) ^ 2 := by
        have h1 : d ^ 2 / 16 < 2 * ofReal T (η ^ 2 / 64) * su ^ 2 := by linarith only [hmul, hterm1, hterm2]
        have h2 : 16 * (2 * ofReal T (η ^ 2 / 64)) = (ofReal T η) ^ 2 / 2 := by
          rw [show (16 : T.carrier) = ofReal T 16 by rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num,
              show (2 : T.carrier) = ofReal T 2 by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num,
              ← map_mul, ← map_mul, ← map_pow, ← map_div₀]
          congr 1; ring
        have h3 : d ^ 2 ≤ (ofReal T η) ^ 2 / 2 * su ^ 2 := by
          have hmul16 : 16 * (2 * ofReal T (η ^ 2 / 64) * su ^ 2) = (ofReal T η) ^ 2 / 2 * su ^ 2 := by
            rw [← mul_assoc, h2]
          linarith only [h1, hmul16]
        rw [mul_pow]
        have hnn : 0 ≤ (ofReal T η) ^ 2 * su ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
        linarith only [h3, hnn, show (ofReal T η) ^ 2 / 2 * su ^ 2 = (1 / 2 : T.carrier) * ((ofReal T η) ^ 2 * su ^ 2) by ring]
      have hrt := sqrtU_le_sqrtU T hd_sq
      have hηT_pos : 0 < ofReal T η := by simpa [map_zero] using (ofReal_lt_iff T).2 hη_pos
      rw [sqrtU_sq_eq_abs, sqrtU_sq_eq_abs, abs_of_pos (mul_pos hηT_pos hsu_pos)] at hrt
      rw [abs_div, abs_of_pos hsu_pos, div_le_iff₀ hsu_pos]
      exact le_trans hrt (mul_le_mul_of_nonneg_right ((ofReal_le_iff T).2 (min_le_right _ _)) (le_of_lt hsu_pos))
    -- Now `s̃ := sStar - mStar` satisfies `IsLittleO s̃ (sqrt(κ(Ẽ q₂)))` and separates!
    refine ⟨sStar - mStar, ?_, ?_⟩
    · refine ⟨ne_of_gt (sqrtU_pos T (kappaU_pos (shearX (E_G q₂) mStar))), ?_⟩
      have hsm_inf : IsInfinitesimal ((sStar - mStar) / su) := by
        have hrew : (sStar - mStar) / su = (sStar - s2) / su + (s2 / su - 1) - (mStar / su - 1) := by
          field_simp [hsu_ne]; ring
        rw [hrew]; exact (hδ_inf.add hbq2.1).sub hmStar
      have hrew : (sStar - mStar) / sqrtU T (kappaU (shearX (E_G q₂) mStar)) =
          ((sStar - mStar) / su) * ((su / s2) * (s2 / sqrtU T (kappaU (E_G q₂))) /
            sqrtU T (kappaU (shearX (E_G q₂) mStar) / kappaU (E_G q₂))) := by
        have hs2_ne : s2 ≠ 0 := ne_of_gt hs2_pos
        rw [sqrtU_div T (le_of_lt (kappaU_pos (shearX (E_G q₂) mStar)))]
        field_simp [hsu_ne, hs2_ne, ne_of_gt (sqrtU_pos T hκ2),
          ne_of_gt (sqrtU_pos T (kappaU_pos (shearX (E_G q₂) mStar)))]
      rw [hrew]
      have hf1 : IsFinite (su / s2) := by
        have hinv := isInfinitesimal_inv_sub_one hbq2.1
        have : (s2 / su)⁻¹ = su / s2 := inv_div s2 su
        rw [← this]; exact isInfinitesimal_of_div_sub_one_mul hinv
      have hf2 : IsFinite (sqrtU T (kappaU (shearX (E_G q₂) mStar) / kappaU (E_G q₂)))⁻¹ :=
        isInfinitesimal_of_div_sub_one_mul (isInfinitesimal_inv_sub_one
          (isInfinitesimal_sqrtU_sub_one (le_of_lt (div_pos (kappaU_pos _) hκ2)) (hκ_sh_rat q₂)))
      have hprod_fin : IsFinite ((su / s2) * (s2 / sqrtU T (kappaU (E_G q₂))) /
          sqrtU T (kappaU (shearX (E_G q₂) mStar) / kappaU (E_G q₂))) := by
        rw [div_eq_mul_inv]; exact (hf1.mul hs2_lo.2.isFinite).mul hf2
      exact hsm_inf.mul_finite hprod_fin
    · simpa [shearX_suppG] using hsep

/-- **Step 3(a) (Factor-10 Ramsey Separation on `τ`)**: For any `M_G0 ≥ 2`, there is a finite `M_G'`
such that every `τ : (Fin 3 → Fin M_G') → T.carrier` contains a subgrid `[M_G0]^3` and a value
`mStar = τ wStar` such that either `τ ≡ mStar` on `[M_G0]^3`, OR there is a fixed real `c > 0`
such that ANY `w4, w5` separated by `≥ 2` in every coordinate satisfy
`|τ(w5) - mStar| / |τ(w4) - mStar| ∉ [1 - c, 1 + c]`. -/
lemma tau_ramsey_separation (M_G0 : ℕ) (hM : 2 ≤ M_G0) :
    ∃ M_G' : ℕ, 2 ≤ M_G' ∧ ∀ (T : UltraTree) (τ : (Fin 3 → Fin M_G') → T.carrier),
      ∃ (ι : Fin 3 → Fin M_G0 → Fin M_G') (wStar : Fin 3 → Fin M_G'),
        (∀ i, StrictMono (ι i)) ∧
        ((∀ x : Fin 3 → Fin M_G0, τ (fun i => ι i (x i)) = τ wStar) ∨
         (∃ c : ℝ, 0 < c ∧ ∀ (w4 w5 : Fin 3 → Fin M_G0), (∀ i, (w4 i).1 + 2 ≤ (w5 i).1) →
           τ (fun i => ι i (w4 i)) ≠ τ wStar ∧ τ (fun i => ι i (w5 i)) ≠ τ wStar ∧
           (|τ (fun i => ι i (w5 i)) - τ wStar| / |τ (fun i => ι i (w4 i)) - τ wStar| < ofReal T (1 - c) ∨
            ofReal T (1 + c) < |τ (fun i => ι i (w5 i)) - τ wStar| / |τ (fun i => ι i (w4 i)) - τ wStar|))) := by
  set M₁ := M_G0 + 4
  obtain ⟨M_G', hRam⟩ := lem_2_6_lex_ramsey_ultra 3 M₁ 10 (by omega) (by omega) (by norm_num)
  have hM_ge : 2 ≤ M_G' := by
    obtain ⟨ι, _, _, hι, _⟩ := hRam .real (fun _ => 0)
    have h01 : (ι 0 ⟨0, by omega⟩).1 < (ι 0 ⟨1, by omega⟩).1 :=
      Fin.lt_def.1 (hι 0 (Fin.lt_def.2 Nat.zero_lt_one))
    have hlt := (ι 0 ⟨1, by omega⟩).2
    omega
  refine ⟨M_G', hM_ge, fun T τ => ?_⟩
  obtain ⟨ι₁, active, σ, hι₁, _hnd, hσ, _hmon, hdep, hlex, hstep⟩ := hRam T τ
  let τ₁ : (Fin 3 → Fin M₁) → T.carrier := fun x => τ (fun i => ι₁ i (x i))
  let shift : Fin 3 → Fin M_G0 → Fin M₁ := fun _ t => ⟨t.1 + 2, by omega⟩
  let ι : Fin 3 → Fin M_G0 → Fin M_G' := fun i t => ι₁ i (shift i t)
  have hι : ∀ i, StrictMono (ι i) := fun i a b hab =>
    hι₁ i (Fin.lt_def.2 (by dsimp [shift]; exact Nat.add_lt_add_right hab 2))
  cases hact : active with
  | nil =>
    refine ⟨ι, fun i => ι₁ i ⟨0, by omega⟩, hι, Or.inl fun x => ?_⟩
    exact hdep (fun i => shift i (x i)) (fun _ => ⟨0, by omega⟩) (by simp [hact])
  | cons kτ rest =>
    have hk_mem : kτ ∈ active := by simp [hact]
    obtain ⟨hstep_pos, hbr⟩ := hstep kτ rest hact
    -- Work with signed function `g(x) := σ kτ * τ₁(x)` (preserves `|g(x) - g(y)| = |τ₁(x) - τ₁(y)|`!)
    set sgn := σ kτ
    have hsgn_sq : sgn * sgn = 1 := by rcases hσ kτ with h | h <;> simp [sgn, h]
    have hsgn_abs : |sgn| = 1 := by rcases hσ kτ with h | h <;> simp [sgn, h]
    let g : (Fin 3 → Fin M₁) → T.carrier := fun x => sgn * τ₁ x
    have hg_abs : ∀ x y, |g x - g y| = |τ₁ x - τ₁ y| := fun x y => by
      simp only [g, ← mul_sub, abs_mul, hsgn_abs, one_mul]
    have hg_lex : ∀ x y : Fin 3 → Fin M₁, x kτ < y kτ → g x < g y := fun x y hlt => by
      rcases hσ kτ with h1 | h1
      · have h := hlex x y kτ hk_mem (by simp [hact]) (Or.inl ⟨h1, hlt⟩)
        simpa [g, sgn, h1] using h
      · have h := hlex y x kτ hk_mem (by simp [hact]) (Or.inr ⟨h1, hlt⟩)
        simpa [g, sgn, h1] using h
    have hg_step : ∀ (x : Fin 3 → Fin M₁) (t : Fin M₁) (ht : t.1 + 1 < M₁),
        g (Function.update x kτ ⟨t.1 + 1, ht⟩) - g (Function.update x kτ t) =
          sgn * (τ₁ (Function.update x kτ ⟨t.1 + 1, ht⟩) - τ₁ (Function.update x kτ t)) := fun x t ht => by
      simp only [g]; ring
    have hg_step_pos : ∀ (x : Fin 3 → Fin M₁) (n : ℕ) (hn : n + 1 < M₁),
        0 < g (Function.update x kτ ⟨n + 1, hn⟩) - g (Function.update x kτ ⟨n, by omega⟩) := by
      intro x n hn
      have h := hstep_pos x ⟨n, by omega⟩ (by dsimp; omega)
      dsimp only at h
      have heq := hg_step x ⟨n, by omega⟩ (by dsimp; omega)
      linarith only [h, heq]
    have h10 : ofReal T (10 : ℝ) = (10 : T.carrier) := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num
    rcases hbr with ⟨Δ, hΔpos, hΔ⟩ | hshrink | hgrow
    · -- Comparable `[1, 6]`: pick `wStar` on slice `1` along `kτ`!
      let w0 : Fin 3 → Fin M₁ := fun _ => ⟨1, by omega⟩
      refine ⟨ι, fun i => ι₁ i (w0 i), hι, Or.inr ⟨1 / (6 * (M₁ : ℝ)), by positivity, fun w4 w5 hsep => ?_⟩⟩
      let x4 : Fin 3 → Fin M₁ := fun i => shift i (w4 i)
      let x5 : Fin 3 → Fin M₁ := fun i => shift i (w5 i)
      have ht4_ge : 2 ≤ (x4 kτ).1 := by simp [x4, shift]
      have ht5_ge : (x4 kτ).1 + 2 ≤ (x5 kτ).1 := by
        have := hsep kτ; simp only [x4, x5, shift]; omega
      have hpos4 : 0 < g x4 - g w0 := sub_pos.2 (hg_lex w0 x4 (Fin.lt_def.2 (by simp [w0, x4, shift])))
      have hpos5 : 0 < g x5 - g w0 := sub_pos.2 (hg_lex w0 x5 (Fin.lt_def.2 (by simp [w0, x5, shift])))
      have hne4 : τ₁ x4 ≠ τ₁ w0 := fun h => by
        have : g x4 = g w0 := by simp [g, h]
        linarith only [hpos4, this]
      have hne5 : τ₁ x5 ≠ τ₁ w0 := fun h => by
        have : g x5 = g w0 := by simp [g, h]
        linarith only [hpos5, this]
      refine ⟨hne4, hne5, Or.inr ?_⟩
      -- `g x5 - g x4 > step(x4, t4) ≥ Δ`, while `g x4 - g w0 < g x4 - g(update x4 kτ 0) ≤ 6 * M₁ * Δ`
      have hgap : Δ < g x5 - g x4 := by
        have ht4_lt : (x4 kτ).1 + 1 < M₁ := by omega
        have hstep4 := (hΔ x4 (x4 kτ) ht4_lt).1
        dsimp only at hstep4
        have hstep4' : Δ ≤ g (Function.update x4 kτ ⟨(x4 kτ).1 + 1, ht4_lt⟩) - g x4 := by
          have heq := hg_step x4 (x4 kτ) ht4_lt
          have hupd : g (Function.update x4 kτ (x4 kτ)) = g x4 := by rw [Function.update_eq_self]
          linarith only [hstep4, heq, hupd]
        have hlt := hg_lex (Function.update x4 kτ ⟨(x4 kτ).1 + 1, ht4_lt⟩) x5
          (Fin.lt_def.2 (by simp; omega))
        linarith only [hstep4', hlt]
      have htele : ∀ k : ℕ, (hk : k < M₁) →
          g (Function.update x4 kτ ⟨k, hk⟩) - g (Function.update x4 kτ ⟨0, by omega⟩) ≤ (k : T.carrier) * (6 * Δ) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
          have h1 := ihk (by omega)
          have hst := (hΔ x4 ⟨k, by omega⟩ hk).2
          dsimp only at hst
          have heq := hg_step x4 ⟨k, by omega⟩ hk
          push_cast; linarith only [h1, hst, heq]
      have hup4 : g x4 - g w0 < (M₁ : T.carrier) * (6 * Δ) := by
        have h0lt : g (Function.update x4 kτ ⟨0, by omega⟩) < g w0 :=
          hg_lex _ w0 (Fin.lt_def.2 (by simp [w0]))
        have htk := htele (x4 kτ).1 (x4 kτ).2
        have hx4_eq : Function.update x4 kτ ⟨(x4 kτ).1, (x4 kτ).2⟩ = x4 := Function.update_eq_self _ _
        rw [hx4_eq] at htk
        have hklt : ((x4 kτ).1 : T.carrier) ≤ (M₁ : T.carrier) := Nat.cast_le.2 (le_of_lt (x4 kτ).2)
        have hmul := mul_le_mul_of_nonneg_right hklt (mul_nonneg (by norm_num : (0 : T.carrier) ≤ 6) (le_of_lt hΔpos))
        linarith only [h0lt, htk, hmul]
      change ofReal T (1 + 1 / (6 * (M₁ : ℝ))) < |τ₁ x5 - τ₁ w0| / |τ₁ x4 - τ₁ w0|
      rw [← hg_abs x5 w0, ← hg_abs x4 w0, abs_of_pos hpos5, abs_of_pos hpos4]
      rw [lt_div_iff₀ hpos4]
      have hrew : ofReal T (1 + 1 / (6 * (M₁ : ℝ))) = 1 + 1 / (6 * (M₁ : T.carrier)) := by
        simp only [map_add, map_one, map_div₀, map_mul, map_ofNat, ofReal_natCast]
      rw [hrew, add_mul, one_mul]
      have h1 : 1 / (6 * (M₁ : T.carrier)) * (g x4 - g w0) < Δ := by
        have hposM : (0 : T.carrier) < 6 * (M₁ : T.carrier) := by positivity
        rw [one_div, inv_mul_lt_iff₀ hposM]
        linarith only [hup4, show (6 * (M₁ : T.carrier)) * Δ = (M₁ : T.carrier) * (6 * Δ) by ring]
      linarith only [hgap, h1]
    · -- Factor-10 shrinking: pick `wStar` on slice `M₁ - 2` along `kτ`!
      let w0 : Fin 3 → Fin M₁ := fun _ => ⟨M₁ - 2, by omega⟩
      refine ⟨ι, fun i => ι₁ i (w0 i), hι, Or.inr ⟨1 / 2, by norm_num, fun w4 w5 hsep => ?_⟩⟩
      let x4 : Fin 3 → Fin M₁ := fun i => shift i (w4 i)
      let x5 : Fin 3 → Fin M₁ := fun i => shift i (w5 i)
      have ht5_le : (x5 kτ).1 ≤ M₁ - 3 := by dsimp [x5, shift]; omega
      have ht5_ge : (x4 kτ).1 + 2 ≤ (x5 kτ).1 := by
        have := hsep kτ; simp only [x4, x5, shift]; omega
      have hpos4 : 0 < g w0 - g x4 := sub_pos.2 (hg_lex x4 w0 (Fin.lt_def.2 (by dsimp [w0]; omega)))
      have hpos5 : 0 < g w0 - g x5 := sub_pos.2 (hg_lex x5 w0 (Fin.lt_def.2 (by dsimp [w0]; omega)))
      have hne4 : τ₁ x4 ≠ τ₁ w0 := fun h => by
        have : g x4 = g w0 := by simp [g, h]
        linarith only [hpos4, this]
      have hne5 : τ₁ x5 ≠ τ₁ w0 := fun h => by
        have : g x5 = g w0 := by simp [g, h]
        linarith only [hpos5, this]
      refine ⟨hne4, hne5, Or.inl ?_⟩
      have hsh_step : ∀ (y₁ y₂ : Fin 3 → Fin M₁) (n : ℕ) (hn1 : n + 1 < M₁) (hn2 : n + 2 < M₁),
          10 * (g (Function.update y₂ kτ ⟨n + 2, hn2⟩) - g (Function.update y₂ kτ ⟨n + 1, hn1⟩)) ≤
            g (Function.update y₁ kτ ⟨n + 1, hn1⟩) - g (Function.update y₁ kτ ⟨n, by omega⟩) := by
        intro y₁ y₂ n hn1 hn2
        have hs := hshrink y₁ y₂ ⟨n, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        dsimp only at hs; rw [h10] at hs
        have he1 := hg_step y₁ ⟨n, by omega⟩ (by dsimp; omega)
        have he2 := hg_step y₂ ⟨n + 1, hn1⟩ (by dsimp; omega)
        linarith only [hs, he1, he2]
      set st5 := g (Function.update x5 kτ ⟨(x5 kτ).1 + 1, by omega⟩) - g x5
      have hst5_pos : 0 < st5 := by
        have h := hg_step_pos x5 (x5 kτ).1 (by omega)
        have hx5_eq : Function.update x5 kτ ⟨(x5 kτ).1, (x5 kτ).2⟩ = x5 := Function.update_eq_self _ _
        rw [hx5_eq] at h; exact h
      have hshr_iter : ∀ (k : ℕ) (hk : (x5 kτ).1 + k + 1 < M₁),
          g (Function.update x5 kτ ⟨(x5 kτ).1 + k + 1, hk⟩) - g x5 ≤
            2 * st5 - (g (Function.update x5 kτ ⟨(x5 kτ).1 + k + 1, hk⟩) - g (Function.update x5 kτ ⟨(x5 kτ).1 + k, by omega⟩)) := by
        intro k hk
        induction k with
        | zero =>
          have hupd : Function.update x5 kτ ⟨(x5 kτ).1 + 0, by omega⟩ = x5 := by
            have : (⟨(x5 kτ).1 + 0, by omega⟩ : Fin M₁) = x5 kτ := Fin.ext (by dsimp)
            rw [this, Function.update_eq_self]
          have hupd1 : Function.update x5 kτ ⟨(x5 kτ).1 + 0 + 1, hk⟩ = Function.update x5 kτ ⟨(x5 kτ).1 + 1, by omega⟩ := by
            congr 1
          rw [hupd, hupd1]; dsimp only [st5]; linarith only []
        | succ k ihk =>
          have h1 := ihk (by omega)
          have hs := hsh_step x5 x5 ((x5 kτ).1 + k) (by omega) (by omega)
          have hpos_st := hg_step_pos x5 ((x5 kτ).1 + k + 1) (by omega)
          have hidx1 : (⟨(x5 kτ).1 + (k + 1) + 1, hk⟩ : Fin M₁) = ⟨(x5 kτ).1 + k + 2, by omega⟩ := Fin.ext (by dsimp; omega)
          have hidx2 : (⟨(x5 kτ).1 + (k + 1), by omega⟩ : Fin M₁) = ⟨(x5 kτ).1 + k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx1, hidx2]
          linarith only [h1, hs, hpos_st]
      have hup5 : g w0 - g x5 < 2 * st5 := by
        have hk : (x5 kτ).1 + (M₁ - 2 - (x5 kτ).1) + 1 < M₁ := by omega
        have h1 := hshr_iter (M₁ - 2 - (x5 kτ).1) hk
        have hlast := hg_step_pos x5 ((x5 kτ).1 + (M₁ - 2 - (x5 kτ).1)) hk
        have hlt : g w0 < g (Function.update x5 kτ ⟨(x5 kτ).1 + (M₁ - 2 - (x5 kτ).1) + 1, hk⟩) :=
          hg_lex w0 _ (Fin.lt_def.2 (by simp [w0]; omega))
        linarith only [h1, hlast, hlt]
      have h100 : 100 * st5 < g w0 - g x4 := by
        have hstep_dec : ∀ (d : ℕ) (hd : (x4 kτ).1 + (d + 1) + 1 < M₁) (y : Fin 3 → Fin M₁),
            10 ^ (d + 1) * (g (Function.update y kτ ⟨(x4 kτ).1 + (d + 1) + 1, hd⟩) - g (Function.update y kτ ⟨(x4 kτ).1 + (d + 1), by omega⟩)) ≤
              g (Function.update x4 kτ ⟨(x4 kτ).1 + 1, by omega⟩) - g x4 := by
          intro d
          induction d with
          | zero =>
            intro hd y
            have hs := hsh_step x4 y (x4 kτ).1 (by omega) (by omega)
            have hx4_eq : Function.update x4 kτ ⟨(x4 kτ).1, (x4 kτ).2⟩ = x4 := Function.update_eq_self _ _
            rw [hx4_eq] at hs
            have hi1 : (⟨(x4 kτ).1 + (0 + 1) + 1, hd⟩ : Fin M₁) = ⟨(x4 kτ).1 + 2, by omega⟩ := Fin.ext (by dsimp)
            have hi2 : (⟨(x4 kτ).1 + (0 + 1), by omega⟩ : Fin M₁) = ⟨(x4 kτ).1 + 1, by omega⟩ := Fin.ext (by dsimp)
            rw [hi1, hi2]; simpa [pow_one] using hs
          | succ d ihd =>
            intro hd y
            have hprev := ihd (by omega) x4
            have hs := hsh_step x4 y ((x4 kτ).1 + (d + 1)) (by omega) (by omega)
            have hi1 : (⟨(x4 kτ).1 + (d + 1 + 1) + 1, hd⟩ : Fin M₁) = ⟨(x4 kτ).1 + (d + 1) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
            have hi2 : (⟨(x4 kτ).1 + (d + 1 + 1), by omega⟩ : Fin M₁) = ⟨(x4 kτ).1 + (d + 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hi1, hi2]
            have hmul := mul_le_mul_of_nonneg_left hs (pow_nonneg (by norm_num : (0 : T.carrier) ≤ 10) (d + 1))
            have hpow : (10 : T.carrier) ^ (d + 1 + 1) = (10 : T.carrier) ^ (d + 1) * 10 := by ring
            have hpow_mul : (10 : T.carrier) ^ (d + 1 + 1) * (g (Function.update y kτ ⟨(x4 kτ).1 + (d + 1) + 2, by omega⟩) -
                g (Function.update y kτ ⟨(x4 kτ).1 + (d + 1) + 1, by omega⟩)) =
                (10 : T.carrier) ^ (d + 1) * (10 * (g (Function.update y kτ ⟨(x4 kτ).1 + (d + 1) + 2, by omega⟩) -
                g (Function.update y kτ ⟨(x4 kτ).1 + (d + 1) + 1, by omega⟩))) := by rw [hpow]; ring
            linarith only [hprev, hmul, hpow_mul]
        set d := (x5 kτ).1 - (x4 kτ).1 - 1
        have hd1 : 1 ≤ d := by omega
        have hhd := hstep_dec d (by omega) x5
        have hxeq1 : Function.update x5 kτ ⟨(x4 kτ).1 + (d + 1) + 1, by omega⟩ = Function.update x5 kτ ⟨(x5 kτ).1 + 1, by omega⟩ := by
          congr 1; exact Fin.ext (by dsimp; omega)
        have hxeq2 : Function.update x5 kτ ⟨(x4 kτ).1 + (d + 1), by omega⟩ = x5 := by
          have : (⟨(x4 kτ).1 + (d + 1), by omega⟩ : Fin M₁) = x5 kτ := Fin.ext (by dsimp; omega)
          rw [this, Function.update_eq_self]
        rw [hxeq1, hxeq2] at hhd
        have h100le : (100 : T.carrier) ≤ (10 : T.carrier) ^ (d + 1) := by
          have : (10 : T.carrier) ^ 2 ≤ (10 : T.carrier) ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith only [this, show (10 : T.carrier) ^ 2 = 100 by norm_num]
        have hmul := mul_le_mul_of_nonneg_right h100le (le_of_lt hst5_pos)
        have hlt := hg_lex (Function.update x4 kτ ⟨(x4 kτ).1 + 1, by omega⟩) w0 (Fin.lt_def.2 (by simp [w0]; omega))
        linarith only [hhd, hmul, hlt]
      change |τ₁ x5 - τ₁ w0| / |τ₁ x4 - τ₁ w0| < ofReal T (1 - 1 / 2)
      rw [← hg_abs x5 w0, ← hg_abs x4 w0, abs_sub_comm (g x5), abs_sub_comm (g x4),
          abs_of_pos hpos5, abs_of_pos hpos4, div_lt_iff₀ hpos4]
      have hhalf : ofReal T (1 - 1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
        rw [show (1 - 1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
      rw [hhalf]; linarith only [hup5, h100, hst5_pos]
    · -- Factor-10 growing: pick `wStar` on slice `1` along `kτ`!
      let w0 : Fin 3 → Fin M₁ := fun _ => ⟨1, by omega⟩
      refine ⟨ι, fun i => ι₁ i (w0 i), hι, Or.inr ⟨1, one_pos, fun w4 w5 hsep => ?_⟩⟩
      let x4 : Fin 3 → Fin M₁ := fun i => shift i (w4 i)
      let x5 : Fin 3 → Fin M₁ := fun i => shift i (w5 i)
      have ht4_ge : 2 ≤ (x4 kτ).1 := by simp [x4, shift]
      have ht5_ge : (x4 kτ).1 + 2 ≤ (x5 kτ).1 := by
        have := hsep kτ; simp only [x4, x5, shift]; omega
      have hpos4 : 0 < g x4 - g w0 := sub_pos.2 (hg_lex w0 x4 (Fin.lt_def.2 (by simp [w0, x4, shift])))
      have hpos5 : 0 < g x5 - g w0 := sub_pos.2 (hg_lex w0 x5 (Fin.lt_def.2 (by simp [w0, x5, shift])))
      have hne4 : τ₁ x4 ≠ τ₁ w0 := fun h => by
        have : g x4 = g w0 := by simp [g, h]
        linarith only [hpos4, this]
      have hne5 : τ₁ x5 ≠ τ₁ w0 := fun h => by
        have : g x5 = g w0 := by simp [g, h]
        linarith only [hpos5, this]
      refine ⟨hne4, hne5, Or.inr ?_⟩
      have hgr_step : ∀ (y₁ y₂ : Fin 3 → Fin M₁) (n : ℕ) (hn1 : n + 1 < M₁) (hn2 : n + 2 < M₁),
          10 * (g (Function.update y₁ kτ ⟨n + 1, hn1⟩) - g (Function.update y₁ kτ ⟨n, by omega⟩)) ≤
            g (Function.update y₂ kτ ⟨n + 2, hn2⟩) - g (Function.update y₂ kτ ⟨n + 1, hn1⟩) := by
        intro y₁ y₂ n hn1 hn2
        have hs := hgrow y₁ y₂ ⟨n, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        dsimp only at hs; rw [h10] at hs
        have he1 := hg_step y₁ ⟨n, by omega⟩ (by dsimp; omega)
        have he2 := hg_step y₂ ⟨n + 1, hn1⟩ (by dsimp; omega)
        linarith only [hs, he1, he2]
      have hgr_iter : ∀ (k : ℕ) (hk : k + 1 < M₁),
          g (Function.update x4 kτ ⟨k + 1, hk⟩) - g (Function.update x4 kτ ⟨0, by omega⟩) ≤
            2 * (g (Function.update x4 kτ ⟨k + 1, hk⟩) - g (Function.update x4 kτ ⟨k, by omega⟩)) := by
        intro k hk
        induction k with
        | zero =>
          have hpos := hg_step_pos x4 0 hk
          linarith only [hpos]
        | succ k ihk =>
          have h1 := ihk (by omega)
          have hs := hgr_step x4 x4 k (by omega) hk
          have hpos_st := hg_step_pos x4 k (by omega)
          linarith only [h1, hs, hpos_st]
      set st4 := g x4 - g (Function.update x4 kτ ⟨(x4 kτ).1 - 1, by omega⟩)
      have hst4_pos : 0 < st4 := by
        have h := hg_step_pos x4 ((x4 kτ).1 - 1) (by omega)
        have hxeq : Function.update x4 kτ ⟨(x4 kτ).1 - 1 + 1, by omega⟩ = x4 := by
          have : (⟨(x4 kτ).1 - 1 + 1, by omega⟩ : Fin M₁) = x4 kτ := Fin.ext (by dsimp; omega)
          rw [this, Function.update_eq_self]
        rw [hxeq] at h; exact h
      have hup4 : g x4 - g w0 < 2 * st4 := by
        have h1 := hgr_iter ((x4 kτ).1 - 1) (by omega)
        have hxeq : Function.update x4 kτ ⟨(x4 kτ).1 - 1 + 1, by omega⟩ = x4 := by
          have : (⟨(x4 kτ).1 - 1 + 1, by omega⟩ : Fin M₁) = x4 kτ := Fin.ext (by dsimp; omega)
          rw [this, Function.update_eq_self]
        rw [hxeq] at h1
        have h0lt : g (Function.update x4 kτ ⟨0, by omega⟩) < g w0 := hg_lex _ w0 (Fin.lt_def.2 (by simp [w0]))
        linarith only [h1, h0lt]
      have h100 : 100 * st4 < g x5 - g w0 := by
        have hgr_succ : ∀ (d : ℕ) (hd : (x4 kτ).1 - 1 + (d + 1) + 1 < M₁) (y : Fin 3 → Fin M₁),
            10 ^ (d + 1) * st4 ≤
              g (Function.update y kτ ⟨(x4 kτ).1 - 1 + (d + 1) + 1, hd⟩) -
              g (Function.update y kτ ⟨(x4 kτ).1 - 1 + (d + 1), by omega⟩) := by
          intro d
          induction d with
          | zero =>
            intro hd y
            have hs := hgr_step x4 y ((x4 kτ).1 - 1) (by omega) (by omega)
            have hxeq : Function.update x4 kτ ⟨(x4 kτ).1 - 1 + 1, by omega⟩ = x4 := by
              have : (⟨(x4 kτ).1 - 1 + 1, by omega⟩ : Fin M₁) = x4 kτ := Fin.ext (by dsimp; omega)
              rw [this, Function.update_eq_self]
            rw [hxeq] at hs
            have hi1 : (⟨(x4 kτ).1 - 1 + (0 + 1) + 1, hd⟩ : Fin M₁) = ⟨(x4 kτ).1 - 1 + 2, by omega⟩ := Fin.ext (by dsimp)
            have hi2 : (⟨(x4 kτ).1 - 1 + (0 + 1), by omega⟩ : Fin M₁) = ⟨(x4 kτ).1 - 1 + 1, by omega⟩ := Fin.ext (by dsimp)
            rw [hi1, hi2]; simpa [pow_one] using hs
          | succ d ihd =>
            intro hd y
            have hprev := ihd (by omega) x4
            have hs := hgr_step x4 y ((x4 kτ).1 - 1 + (d + 1)) (by omega) (by omega)
            have hi1 : (⟨(x4 kτ).1 - 1 + (d + 1 + 1) + 1, hd⟩ : Fin M₁) = ⟨(x4 kτ).1 - 1 + (d + 1) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
            have hi2 : (⟨(x4 kτ).1 - 1 + (d + 1 + 1), by omega⟩ : Fin M₁) = ⟨(x4 kτ).1 - 1 + (d + 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hi1, hi2]
            have hmul := mul_le_mul_of_nonneg_left hprev (by norm_num : (0 : T.carrier) ≤ 10)
            have hpow : (10 : T.carrier) ^ (d + 1 + 1) = 10 * (10 : T.carrier) ^ (d + 1) := by ring
            have hpow_mul : (10 : T.carrier) ^ (d + 1 + 1) * st4 = 10 * ((10 : T.carrier) ^ (d + 1) * st4) := by rw [hpow]; ring
            linarith only [hs, hmul, hpow_mul]
        set d := (x5 kτ).1 - (x4 kτ).1 - 1
        have hd1 : 1 ≤ d := by omega
        have hhd := hgr_succ d (by omega) x5
        have hxeq1 : Function.update x5 kτ ⟨(x4 kτ).1 - 1 + (d + 1) + 1, by omega⟩ = x5 := by
          have : (⟨(x4 kτ).1 - 1 + (d + 1) + 1, by omega⟩ : Fin M₁) = x5 kτ := Fin.ext (by dsimp; omega)
          rw [this, Function.update_eq_self]
        have hxeq2 : Function.update x5 kτ ⟨(x4 kτ).1 - 1 + (d + 1), by omega⟩ = Function.update x5 kτ ⟨(x5 kτ).1 - 1, by omega⟩ := by
          congr 1; exact Fin.ext (by dsimp; omega)
        rw [hxeq1, hxeq2] at hhd
        have h100le : (100 : T.carrier) ≤ (10 : T.carrier) ^ (d + 1) := by
          have : (10 : T.carrier) ^ 2 ≤ (10 : T.carrier) ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith only [this, show (10 : T.carrier) ^ 2 = 100 by norm_num]
        have hmul := mul_le_mul_of_nonneg_right h100le (le_of_lt hst4_pos)
        have hlt := hg_lex w0 (Function.update x5 kτ ⟨(x5 kτ).1 - 1, by omega⟩) (Fin.lt_def.2 (by simp [w0]; omega))
        linarith only [hhd, hmul, hlt]
      change ofReal T (1 + 1) < |τ₁ x5 - τ₁ w0| / |τ₁ x4 - τ₁ w0|
      rw [← hg_abs x5 w0, ← hg_abs x4 w0, abs_of_pos hpos5, abs_of_pos hpos4, lt_div_iff₀ hpos4]
      have h2 : ofReal T (1 + 1 : ℝ) = (2 : T.carrier) := by
        rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num
      rw [h2]; linarith only [hup4, h100, hst4_pos]

/-- Helper for Step 3(b): given `2 * sqrt((V(z) - V(mH)) * κ(z)) / C_H ∈ 1 + m_T`, `mH ≤ z`,
and `p'H ≰ z` (with `κ(z) ≪ κ(p'H)` and `(V(p'H) - V(mH)) / (V(z) - V(mH)) ∈ m_T`),
we get `2 * κ(z) * |Y_*(z) - Y_*(mH)| / C_H ∈ 1 + m_T`! -/
lemma step3_Y_lock {T : UltraTree} {K : ℕ} {E : (Fin 3 → Fin K) → ShapeEllipseU T}
    (hF : FullDiamFamily T K E) {mH p'H z : Fin 3 → Fin K} {C_H : T.carrier}
    (hCH_pos : 0 < C_H) (hmz : mH ≤ z) (hmp' : mH ≤ p'H)
    (hVz : rightV (E mH) < rightV (E z))
    (hp'z2 : p'H 2 < z 2)
    (hp'z_low : (z 0 < p'H 0 ∧ p'H 1 ≤ z 1) ∨ (z 1 < p'H 1 ∧ p'H 0 ≤ z 0))
    (hV_eps : IsInfinitesimal ((rightV (E p'H) - rightV (E mH)) / (rightV (E z) - rightV (E mH))))
    (hS_rat : IsInfinitesimal (2 * sqrtU T ((rightV (E z) - rightV (E mH)) * kappaU (E z)) / C_H - 1)) :
    IsInfinitesimal (2 * kappaU (E z) * |rightY (E z) - rightY (E mH)| / C_H - 1) := by
  set dV := rightV (E z) - rightV (E mH)
  set Sz := 2 * sqrtU T (dV * kappaU (E z))
  have hdV_pos : 0 < dV := sub_pos.2 hVz
  have hκz : 0 < kappaU (E z) := kappaU_pos (E z)
  have hκp' : 0 < kappaU (E p'H) := kappaU_pos (E p'H)
  have hκ_p'z : IsLittleO (kappaU (E z)) (kappaU (E p'H)) := hF.kappa_x3 hp'z2
  have hSz_pos : 0 < Sz := mul_pos two_pos (sqrtU_pos T (mul_pos hdV_pos hκz))
  have hSz_eq : 2 * kappaU (E z) * sqrtU T (dV / kappaU (E z)) = Sz := by
    have hsq : (2 * kappaU (E z) * sqrtU T (dV / kappaU (E z))) ^ 2 = Sz ^ 2 := by
      simp only [Sz, mul_pow, sqrtU_sq T (div_nonneg (le_of_lt hdV_pos) (le_of_lt hκz)),
        sqrtU_sq T (le_of_lt (mul_pos hdV_pos hκz))]
      field_simp [ne_of_gt hκz]
    nlinarith only [hsq, mul_pos (mul_pos two_pos hκz) (sqrtU_pos T (div_pos hdV_pos hκz)), hSz_pos]
  -- Show `2 * κ(z) * |Y_*(z) - Y_*(mH)| / Sz - 1 ∈ m_T`, then multiply by `Sz / C_H ∈ 1 + m_T`!
  have hY_Sz : IsInfinitesimal (2 * kappaU (E z) * |rightY (E z) - rightY (E mH)| / Sz - 1) := by
    intro δ hδ
    set η := min (1 / 4) (δ / 4)
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    -- Upper bound: `|Y(z) - Y(mH)| ≤ (1 + η) * sqrt(dV / κ(z))`
    have hup : |rightY (E z) - rightY (E mH)| ≤ (1 + ofReal T η) * sqrtU T (dV / kappaU (E z)) :=
      hF.w2_upper_bound hmz hη_pos
    have hhi : 2 * kappaU (E z) * |rightY (E z) - rightY (E mH)| ≤ (1 + ofReal T η) * Sz := by
      have hm := mul_le_mul_of_nonneg_left hup (mul_nonneg two_pos.le (le_of_lt hκz))
      rw [show 2 * kappaU (E z) * ((1 + ofReal T η) * sqrtU T (dV / kappaU (E z))) =
          (1 + ofReal T η) * (2 * kappaU (E z) * sqrtU T (dV / kappaU (E z))) by ring, hSz_eq] at hm
      exact hm
    -- Lower bound from `p'H ≰ z` and `|Y(p'H) - Y(mH)| ≪ sqrt(dV / κ(z))`
    have hVp'z : rightV (E p'H) < rightV (E z) := by
      have h := abs_le.1 (hV_eps (1 / 2) (by norm_num))
      have h2 : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
        rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
      rw [h2] at h
      have hle := (div_le_iff₀ hdV_pos).1 h.2
      have hdV_def : dV = rightV (E z) - rightV (E mH) := rfl
      linarith only [hle, hdV_pos, hdV_def]
    obtain ⟨sStar, hsStar_lo, hsep⟩ := hF.hSep p'H z hp'z2 hp'z_low (le_of_lt hVp'z)
    have hlo_p' := hF.w2_lower_bound hκ_p'z hVp'z hsStar_lo hsep hη_pos (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
    have hVp'_sm : rightV (E p'H) - rightV (E mH) ≤ ofReal T η * dV := by
      have h := hV_eps η hη_pos
      have hnn : 0 ≤ rightV (E p'H) - rightV (E mH) := sub_nonneg.2 (rightV_mono ((hF.hord mH p'H).1 hmp'))
      rw [abs_of_nonneg (div_nonneg hnn (le_of_lt hdV_pos)), div_le_iff₀ hdV_pos] at h; exact h
    have hsqrt_lo : (1 - ofReal T η) * sqrtU T (dV / kappaU (E z)) ≤
        sqrtU T ((rightV (E z) - rightV (E p'H)) / kappaU (E z)) := by
      have hsq : ((1 - ofReal T η) * sqrtU T (dV / kappaU (E z))) ^ 2 ≤
          (rightV (E z) - rightV (E p'H)) / kappaU (E z) := by
        rw [mul_pow, sqrtU_sq T (div_nonneg (le_of_lt hdV_pos) (le_of_lt hκz))]
        have h1 : (1 - ofReal T η) ^ 2 ≤ 1 - ofReal T η := by
          have hηT : 0 < ofReal T η := by simpa [map_zero] using (ofReal_lt_iff T).2 hη_pos
          have hη1 : ofReal T η ≤ 1 / 4 := by
            have := (ofReal_le_iff T).2 (min_le_left (1 / 4 : ℝ) (δ / 4))
            have h4 : ofReal T (1 / 4 : ℝ) = (1 / 4 : T.carrier) := by
              rw [show (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
            rwa [h4] at this
          nlinarith only [hηT, hη1]
        have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg (le_of_lt hdV_pos) (le_of_lt hκz))
        have h3 : (1 - ofReal T η) * dV ≤ rightV (E z) - rightV (E p'H) := by linarith only [hVp'_sm]
        have h4 := div_le_div_of_nonneg_right h3 (le_of_lt hκz)
        linarith only [h2, h4, show (1 - ofReal T η) * (dV / kappaU (E z)) = (1 - ofReal T η) * dV / kappaU (E z) by ring]
      have hrt := sqrtU_le_sqrtU T hsq
      have h1η : 0 < 1 - ofReal T η := by
        have : ofReal T η < 1 := by
          rw [← map_one (ofReal T)]; exact (ofReal_lt_iff T).2 (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
        linarith only [this]
      rwa [sqrtU_sq_eq_abs, abs_of_pos (mul_pos h1η (sqrtU_pos T (div_pos hdV_pos hκz)))] at hrt
    have hYp'_sm : |rightY (E p'H) - rightY (E mH)| ≤ ofReal T η * sqrtU T (dV / kappaU (E z)) := by
      have hup' := hF.w2_upper_bound hmp' (ε := 1) one_pos; rw [map_one] at hup'
      have hrat := hκ_p'z.2 (η ^ 2 / 4) (by positivity)
      rw [abs_of_pos (div_pos hκz hκp')] at hrat
      have hsq : (2 * sqrtU T ((rightV (E p'H) - rightV (E mH)) / kappaU (E p'H))) ^ 2 ≤
          (ofReal T η * sqrtU T (dV / kappaU (E z))) ^ 2 := by
        have hnn : 0 ≤ (rightV (E p'H) - rightV (E mH)) / kappaU (E p'H) :=
          div_nonneg (sub_nonneg.2 (rightV_mono ((hF.hord mH p'H).1 hmp'))) (le_of_lt hκp')
        rw [mul_pow, sqrtU_sq T hnn, mul_pow, sqrtU_sq T (div_nonneg (le_of_lt hdV_pos) (le_of_lt hκz))]
        have h22 : (2 : T.carrier) ^ 2 = 4 := by norm_num
        rw [h22]
        have hrew : 4 * ((rightV (E p'H) - rightV (E mH)) / kappaU (E p'H)) =
            4 * ((rightV (E p'H) - rightV (E mH)) / kappaU (E z)) * (kappaU (E z) / kappaU (E p'H)) := by
          field_simp [ne_of_gt hκz, ne_of_gt hκp']
        rw [hrew]
        have h1 : (rightV (E p'H) - rightV (E mH)) / kappaU (E z) ≤ dV / kappaU (E z) :=
          div_le_div_of_nonneg_right (by dsimp only [dV]; linarith only [hVp'z]) (le_of_lt hκz)
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : T.carrier) ≤ 4)) hrat
          (le_of_lt (div_pos hκz hκp')) (by positivity)
        have h4 : 4 * ofReal T (η ^ 2 / 4) = (ofReal T η) ^ 2 := by
          rw [show (4 : T.carrier) = ofReal T 4 by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num,
              ← map_mul, ← map_pow]; congr 1; ring
        have h2' : 4 * (dV / kappaU (E z)) * ofReal T (η ^ 2 / 4) = (ofReal T η) ^ 2 * (dV / kappaU (E z)) := by
          rw [show 4 * (dV / kappaU (E z)) * ofReal T (η ^ 2 / 4) = (4 * ofReal T (η ^ 2 / 4)) * (dV / kappaU (E z)) by ring, h4]
        linarith only [h2, h2']
      have hrt := sqrtU_le_sqrtU T hsq
      have hηT : 0 < ofReal T η := by simpa [map_zero] using (ofReal_lt_iff T).2 hη_pos
      rw [sqrtU_sq_eq_abs, sqrtU_sq_eq_abs, abs_of_nonneg (mul_nonneg two_pos.le (sqrtU_nonneg T _)),
          abs_of_pos (mul_pos hηT (sqrtU_pos T (div_pos hdV_pos hκz)))] at hrt
      exact le_trans (by linarith only [hup']) hrt
    have htri : |rightY (E z) - rightY (E p'H)| ≤ |rightY (E z) - rightY (E mH)| + |rightY (E p'H) - rightY (E mH)| := by
      have : rightY (E z) - rightY (E p'H) = (rightY (E z) - rightY (E mH)) - (rightY (E p'H) - rightY (E mH)) := by ring
      rw [this]; exact abs_sub _ _
    have h1η_nn : 0 ≤ 1 - ofReal T η := by
      have : ofReal T η ≤ 1 := by
        rw [← map_one (ofReal T)]; exact (ofReal_le_iff T).2 (le_trans (min_le_left _ _) (by norm_num))
      linarith only [this]
    have hlo_sq : (1 - 3 * ofReal T η) * sqrtU T (dV / kappaU (E z)) ≤ |rightY (E z) - rightY (E mH)| := by
      have h1 := mul_le_mul_of_nonneg_left hsqrt_lo h1η_nn
      have h2 : (1 - 2 * ofReal T η) * sqrtU T (dV / kappaU (E z)) ≤ (1 - ofReal T η) ^ 2 * sqrtU T (dV / kappaU (E z)) := by
        exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (ofReal T η), show (1 - ofReal T η) ^ 2 = 1 - 2 * ofReal T η + (ofReal T η) ^ 2 by ring]) (sqrtU_nonneg T _)
      have hlo_sq_rew : (1 - ofReal T η) * ((1 - ofReal T η) * sqrtU T (dV / kappaU (E z))) =
          (1 - ofReal T η) ^ 2 * sqrtU T (dV / kappaU (E z)) := by ring
      have hcomb : (1 - 2 * ofReal T η) * sqrtU T (dV / kappaU (E z)) ≤ |rightY (E z) - rightY (E p'H)| :=
        le_trans h2 (le_trans (le_of_eq hlo_sq_rew.symm) (le_trans h1 (le_of_lt hlo_p')))
      linarith only [hcomb, hYp'_sm, htri]
    have hlo_Sz : (1 - 3 * ofReal T η) * Sz ≤ 2 * kappaU (E z) * |rightY (E z) - rightY (E mH)| := by
      have hm := mul_le_mul_of_nonneg_left hlo_sq (mul_nonneg two_pos.le (le_of_lt hκz))
      rw [show 2 * kappaU (E z) * ((1 - 3 * ofReal T η) * sqrtU T (dV / kappaU (E z))) =
          (1 - 3 * ofReal T η) * (2 * kappaU (E z) * sqrtU T (dV / kappaU (E z))) by ring, hSz_eq] at hm
      exact hm
    have h3η : 3 * ofReal T η ≤ ofReal T δ := by
      have h1 : 3 * ofReal T η = ofReal T (3 * η) := by
        rw [show (3 : T.carrier) = ofReal T 3 by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num,
            ← map_mul]
      rw [h1]; exact (ofReal_le_iff T).2 (by linarith [min_le_right (1 / 4 : ℝ) (δ / 4), hδ])
    have hη_le_δ : ofReal T η ≤ ofReal T δ := (ofReal_le_iff T).2 (by linarith [min_le_right (1 / 4 : ℝ) (δ / 4), hδ])
    rw [abs_le]
    constructor
    · have : 1 - ofReal T δ ≤ 2 * kappaU (E z) * |rightY (E z) - rightY (E mH)| / Sz := by
        rw [le_div_iff₀ hSz_pos]
        have hm := mul_le_mul_of_nonneg_right (show 1 - ofReal T δ ≤ 1 - 3 * ofReal T η by linarith only [h3η]) (le_of_lt hSz_pos)
        exact le_trans hm hlo_Sz
      linarith only [this]
    · have : 2 * kappaU (E z) * |rightY (E z) - rightY (E mH)| / Sz ≤ 1 + ofReal T δ := by
        rw [div_le_iff₀ hSz_pos]
        have hm := mul_le_mul_of_nonneg_right (show 1 + ofReal T η ≤ 1 + ofReal T δ by linarith only [hη_le_δ]) (le_of_lt hSz_pos)
        exact le_trans hhi hm
      linarith only [this]
  have hprod : 2 * kappaU (E z) * |rightY (E z) - rightY (E mH)| / C_H =
      (2 * kappaU (E z) * |rightY (E z) - rightY (E mH)| / Sz) * (Sz / C_H) := by
    field_simp [ne_of_gt hSz_pos, ne_of_gt hCH_pos]
  rw [hprod]
  exact isInfinitesimal_mul_sub_one hY_Sz hS_rat

/-- Helper for Step 3(c): from `suppG' (E w') s0 = suppG' (E w) s0`, `s0 ≪ sqrt(κ(w'))`,
`κ(w') ≪ κ(w)`, and `2 κ(z) |Y_*(z) - Y_*(mH)| / C_H ∈ 1 + m_T` for `z ∈ {w, w'}`,
deduce `|s0| / C_H - 1 ∈ m_T`! -/
lemma step3_local_master_shear_id {T : UltraTree} {K : ℕ} {E : (Fin 3 → Fin K) → ShapeEllipseU T}
    (hF : FullDiamFamily T K E) {mH w w' : Fin 3 → Fin K} {C_H s0 : T.carrier}
    (hCH_pos : 0 < C_H) (hww'2 : w 2 < w' 2)
    (hs0_lo : IsLittleO s0 (sqrtU T (kappaU (E w'))))
    (hroot : suppG' (E w') s0 = suppG' (E w) s0)
    (hYw : IsInfinitesimal (2 * kappaU (E w) * |rightY (E w) - rightY (E mH)| / C_H - 1))
    (hYw' : IsInfinitesimal (2 * kappaU (E w') * |rightY (E w') - rightY (E mH)| / C_H - 1)) :
    IsInfinitesimal (|s0| / C_H - 1) := by
  have hκw : 0 < kappaU (E w) := kappaU_pos (E w)
  have hκw' : 0 < kappaU (E w') := kappaU_pos (E w')
  have hκ_ww' : IsLittleO (kappaU (E w')) (kappaU (E w)) := hF.kappa_x3 hww'2
  -- Step 1: `2 * κ(w') * |Y_*(w') - Y_*(w)| / C_H - 1 ∈ m_T`
  have hYdiff_CH : IsInfinitesimal (2 * kappaU (E w') * |rightY (E w') - rightY (E w)| / C_H - 1) := by
    have hsm : IsInfinitesimal (2 * kappaU (E w') * |rightY (E w) - rightY (E mH)| / C_H) := by
      have hrew : 2 * kappaU (E w') * |rightY (E w) - rightY (E mH)| / C_H =
          (kappaU (E w') / kappaU (E w)) * (2 * kappaU (E w) * |rightY (E w) - rightY (E mH)| / C_H) := by
        field_simp [ne_of_gt hκw, ne_of_gt hCH_pos]
      rw [hrew]; exact hκ_ww'.2.mul_finite (isInfinitesimal_of_div_sub_one_mul hYw)
    have htri : |2 * kappaU (E w') * |rightY (E w') - rightY (E w)| / C_H -
        2 * kappaU (E w') * |rightY (E w') - rightY (E mH)| / C_H| ≤
        2 * kappaU (E w') * |rightY (E w) - rightY (E mH)| / C_H := by
      have h1 : |rightY (E w') - rightY (E w)| - |rightY (E w') - rightY (E mH)| ≤ |rightY (E w) - rightY (E mH)| := by
        have : rightY (E w') - rightY (E w) = (rightY (E w') - rightY (E mH)) - (rightY (E w) - rightY (E mH)) := by ring
        rw [this]; linarith only [abs_sub (rightY (E w') - rightY (E mH)) (rightY (E w) - rightY (E mH))]
      have h2 : |rightY (E w') - rightY (E mH)| - |rightY (E w') - rightY (E w)| ≤ |rightY (E w) - rightY (E mH)| := by
        have : rightY (E w') - rightY (E mH) = (rightY (E w') - rightY (E w)) + (rightY (E w) - rightY (E mH)) := by ring
        rw [this]; linarith only [abs_add_le (rightY (E w') - rightY (E w)) (rightY (E w) - rightY (E mH))]
      have hf : 0 < 2 * kappaU (E w') / C_H := div_pos (mul_pos two_pos hκw') hCH_pos
      have hrew : 2 * kappaU (E w') * |rightY (E w') - rightY (E w)| / C_H -
          2 * kappaU (E w') * |rightY (E w') - rightY (E mH)| / C_H =
          (2 * kappaU (E w') / C_H) * (|rightY (E w') - rightY (E w)| - |rightY (E w') - rightY (E mH)|) := by ring
      rw [hrew, abs_mul, abs_of_pos hf]
      have habs : |(|rightY (E w') - rightY (E w)| - |rightY (E w') - rightY (E mH)|)| ≤ |rightY (E w) - rightY (E mH)| :=
        abs_le.2 ⟨by linarith only [h2], h1⟩
      have hm := mul_le_mul_of_nonneg_left habs (le_of_lt hf)
      linarith only [hm, show (2 * kappaU (E w') / C_H) * |rightY (E w) - rightY (E mH)| =
        2 * kappaU (E w') * |rightY (E w) - rightY (E mH)| / C_H by ring]
    have hdiff_inf : IsInfinitesimal (2 * kappaU (E w') * |rightY (E w') - rightY (E w)| / C_H -
        2 * kappaU (E w') * |rightY (E w') - rightY (E mH)| / C_H) :=
      IsInfinitesimal.of_abs_le (by rw [abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg two_pos.le (le_of_lt hκw')) (abs_nonneg _)) (le_of_lt hCH_pos))]; exact htri) hsm
    have hrew : 2 * kappaU (E w') * |rightY (E w') - rightY (E w)| / C_H - 1 =
        (2 * kappaU (E w') * |rightY (E w') - rightY (E w)| / C_H - 2 * kappaU (E w') * |rightY (E w') - rightY (E mH)| / C_H) +
        (2 * kappaU (E w') * |rightY (E w') - rightY (E mH)| / C_H - 1) := by ring
    rw [hrew]; exact hdiff_inf.add hYw'
  -- Step 2: from `hroot` and `suppG'_diff_bounds`, `|s0| / (2 κ(w') |Y(w') - Y(w)|) - 1 ∈ m_T`
  have hs0_lo_w : IsLittleO s0 (sqrtU T (kappaU (E w))) := by
    refine ⟨ne_of_gt (sqrtU_pos T hκw), ?_⟩
    have hrew : s0 / sqrtU T (kappaU (E w)) = (s0 / sqrtU T (kappaU (E w'))) * sqrtU T (kappaU (E w') / kappaU (E w)) := by
      rw [sqrtU_div T (le_of_lt hκw')]
      field_simp [ne_of_gt (sqrtU_pos T hκw'), ne_of_gt (sqrtU_pos T hκw)]
    rw [hrew]
    have hle1 : kappaU (E w') / kappaU (E w) ≤ 1 := by
      have h := hκ_ww'.2 1 one_pos; rwa [abs_of_pos (div_pos hκw' hκw), map_one] at h
    have hf : IsFinite (sqrtU T (kappaU (E w') / kappaU (E w))) :=
      ⟨1, by rw [map_one, abs_of_pos (sqrtU_pos T (div_pos hκw' hκw))]; simpa [sqrtU_one] using sqrtU_le_sqrtU T hle1⟩
    exact hs0_lo.2.mul_finite hf
  have h0w' : IsLittleO (0 : T.carrier) (sqrtU T (kappaU (E w'))) :=
    ⟨ne_of_gt (sqrtU_pos T hκw'), by simp [isInfinitesimal_zero]⟩
  have h0w : IsLittleO (0 : T.carrier) (sqrtU T (kappaU (E w))) :=
    ⟨ne_of_gt (sqrtU_pos T hκw), by simp [isInfinitesimal_zero]⟩
  have hYdiff_pos : 0 < 2 * kappaU (E w') * |rightY (E w') - rightY (E w)| := by
    have h := abs_le.1 (hYdiff_CH (1 / 2) (by norm_num))
    have h2 : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
      rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h2] at h
    have hge : (1 / 2 : T.carrier) * C_H ≤ 2 * kappaU (E w') * |rightY (E w') - rightY (E w)| :=
      (le_div_iff₀ hCH_pos).1 (by linarith only [h.1])
    linarith only [hge, mul_pos (by norm_num : (0 : T.carrier) < 1 / 2) hCH_pos]
  have hs0_Y : IsInfinitesimal (|s0| / (2 * kappaU (E w') * |rightY (E w') - rightY (E w)|) - 1) := by
    intro δ hδ
    set η := min (1 / 4) (δ / 8)
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hκ_η := hκ_ww'.2 (η / 4) (by positivity)
    rw [abs_of_pos (div_pos hκw' hκw)] at hκ_η
    have hbound : (1 - ofReal T η) * (|s0| / (2 * kappaU (E w'))) - ofReal T (η / 2) * (|s0| / (2 * kappaU (E w'))) ≤
        |rightY (E w') - rightY (E w)| ∧
        |rightY (E w') - rightY (E w)| ≤
        (1 + ofReal T η) * (|s0| / (2 * kappaU (E w'))) + ofReal T (η / 2) * (|s0| / (2 * kappaU (E w'))) := by
      -- `Y(w') - Y(w) = (g'_{w'}(s0) - g'_{w'}(0)) - (g'_w(s0) - g'_w(0))`
      have hid : rightY (E w') - rightY (E w) =
          (suppG' (E w') s0 - suppG' (E w') 0) - (suppG' (E w) s0 - suppG' (E w) 0) := by
        rw [suppG'_zero, suppG'_zero, hroot]; ring
      have hκ_term : 2 * |s0| / (2 * kappaU (E w)) ≤ ofReal T (η / 2) * (|s0| / (2 * kappaU (E w'))) := by
        have hrew : 2 * |s0| / (2 * kappaU (E w)) = (2 * (kappaU (E w') / kappaU (E w))) * (|s0| / (2 * kappaU (E w'))) := by
          field_simp [ne_of_gt hκw, ne_of_gt hκw']
        rw [hrew]
        have h2 : 2 * ofReal T (η / 4) = ofReal T (η / 2) := by
          rw [show (2 : T.carrier) = ofReal T 2 by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num,
              ← map_mul]; congr 1; ring
        have hm := mul_le_mul_of_nonneg_left hκ_η (by norm_num : (0 : T.carrier) ≤ 2)
        exact mul_le_mul_of_nonneg_right (by linarith only [hm, h2]) (div_nonneg (abs_nonneg _) (by positivity))
      rcases le_total 0 s0 with h0s | hs0
      · have hw' := suppG'_diff_bounds (E w') (hF.hS11 w') (hF.hBeta w') h0w' hs0_lo h0s hη_pos
        have hw  := suppG'_diff_bounds (E w)  (hF.hS11 w)  (hF.hBeta w)  h0w  hs0_lo_w h0s (ε := 1) one_pos
        rw [sub_zero] at hw' hw; rw [map_one] at hw
        rw [abs_of_nonneg h0s] at hκ_term ⊢
        have h1 : (1 - ofReal T η) * (s0 / (2 * kappaU (E w'))) - ofReal T (η / 2) * (s0 / (2 * kappaU (E w'))) ≤
            rightY (E w') - rightY (E w) := by
          rw [hid]; linarith only [hw'.1, hw.2, hκ_term,
            show (1 - ofReal T η) * s0 / (2 * kappaU (E w')) = (1 - ofReal T η) * (s0 / (2 * kappaU (E w'))) by ring,
            show (1 + 1 : T.carrier) * s0 / (2 * kappaU (E w)) = 2 * s0 / (2 * kappaU (E w)) by ring]
        have h2 : rightY (E w') - rightY (E w) ≤
            (1 + ofReal T η) * (s0 / (2 * kappaU (E w'))) + ofReal T (η / 2) * (s0 / (2 * kappaU (E w'))) := by
          rw [hid]
          have hnn : 0 ≤ ofReal T (η / 2) * (s0 / (2 * kappaU (E w'))) :=
            mul_nonneg (by simpa [map_zero] using (ofReal_le_iff T).2 (le_of_lt (half_pos hη_pos))) (div_nonneg h0s (by positivity))
          have h0w_eq : (1 - 1 : T.carrier) * s0 / (2 * kappaU (E w)) = 0 := by ring
          linarith only [hw'.2, hw.1, hnn, h0w_eq,
            show (1 + ofReal T η) * s0 / (2 * kappaU (E w')) = (1 + ofReal T η) * (s0 / (2 * kappaU (E w'))) by ring]
        have hnn_lhs : 0 ≤ rightY (E w') - rightY (E w) := by
          have hη1 : ofReal T η + ofReal T (η / 2) ≤ 1 := by
            rw [← map_add, ← map_one (ofReal T)]; exact (ofReal_le_iff T).2 (by linarith [min_le_left (1 / 4 : ℝ) (δ / 8)])
          have h3 := mul_le_mul_of_nonneg_right (show 0 ≤ 1 - ofReal T η - ofReal T (η / 2) by linarith only [hη1])
            (div_nonneg h0s (mul_nonneg two_pos.le (le_of_lt hκw')))
          rw [zero_mul, show (1 - ofReal T η - ofReal T (η / 2)) * (s0 / (2 * kappaU (E w'))) =
            (1 - ofReal T η) * (s0 / (2 * kappaU (E w'))) - ofReal T (η / 2) * (s0 / (2 * kappaU (E w'))) by ring] at h3
          exact le_trans h3 h1
        rw [abs_of_nonneg hnn_lhs]; exact ⟨h1, h2⟩
      · have hw' := suppG'_diff_bounds (E w') (hF.hS11 w') (hF.hBeta w') hs0_lo h0w' hs0 hη_pos
        have hw  := suppG'_diff_bounds (E w)  (hF.hS11 w)  (hF.hBeta w)  hs0_lo_w h0w  hs0 (ε := 1) one_pos
        rw [zero_sub] at hw' hw; rw [map_one] at hw
        rw [abs_of_nonpos hs0] at hκ_term ⊢
        have h1 : (1 - ofReal T η) * (-s0 / (2 * kappaU (E w'))) - ofReal T (η / 2) * (-s0 / (2 * kappaU (E w'))) ≤
            -(rightY (E w') - rightY (E w)) := by
          rw [hid]; linarith only [hw'.1, hw.2, hκ_term,
            show (1 - ofReal T η) * (-s0) / (2 * kappaU (E w')) = (1 - ofReal T η) * (-s0 / (2 * kappaU (E w'))) by ring,
            show (1 + 1 : T.carrier) * (-s0) / (2 * kappaU (E w)) = 2 * (-s0) / (2 * kappaU (E w)) by ring]
        have h2 : -(rightY (E w') - rightY (E w)) ≤
            (1 + ofReal T η) * (-s0 / (2 * kappaU (E w'))) + ofReal T (η / 2) * (-s0 / (2 * kappaU (E w'))) := by
          rw [hid]
          have hnn : 0 ≤ ofReal T (η / 2) * (-s0 / (2 * kappaU (E w'))) :=
            mul_nonneg (by simpa [map_zero] using (ofReal_le_iff T).2 (le_of_lt (half_pos hη_pos))) (div_nonneg (neg_nonneg.2 hs0) (by positivity))
          have h0w_eq : (1 - 1 : T.carrier) * (-s0) / (2 * kappaU (E w)) = 0 := by ring
          linarith only [hw'.2, hw.1, hnn, h0w_eq,
            show (1 + ofReal T η) * (-s0) / (2 * kappaU (E w')) = (1 + ofReal T η) * (-s0 / (2 * kappaU (E w'))) by ring]
        have hnn_lhs : 0 ≤ -(rightY (E w') - rightY (E w)) := by
          have hη1 : ofReal T η + ofReal T (η / 2) ≤ 1 := by
            rw [← map_add, ← map_one (ofReal T)]; exact (ofReal_le_iff T).2 (by linarith [min_le_left (1 / 4 : ℝ) (δ / 8)])
          have h3 := mul_le_mul_of_nonneg_right (show 0 ≤ 1 - ofReal T η - ofReal T (η / 2) by linarith only [hη1])
            (div_nonneg (neg_nonneg.2 hs0) (mul_nonneg two_pos.le (le_of_lt hκw')))
          rw [zero_mul, show (1 - ofReal T η - ofReal T (η / 2)) * (-s0 / (2 * kappaU (E w'))) =
            (1 - ofReal T η) * (-s0 / (2 * kappaU (E w'))) - ofReal T (η / 2) * (-s0 / (2 * kappaU (E w'))) by ring] at h3
          exact le_trans h3 h1
        rw [← abs_neg, abs_of_nonneg hnn_lhs]; exact ⟨h1, h2⟩
    -- Multiply `hbound` by `2 * κ(w')` and invert `(1 ± 3/2 η)`
    have hmul_lo := mul_le_mul_of_nonneg_left hbound.1 (mul_nonneg two_pos.le (le_of_lt hκw'))
    have hmul_hi := mul_le_mul_of_nonneg_left hbound.2 (mul_nonneg two_pos.le (le_of_lt hκw'))
    have hsimp1 : 2 * kappaU (E w') * ((1 - ofReal T η) * (|s0| / (2 * kappaU (E w'))) -
        ofReal T (η / 2) * (|s0| / (2 * kappaU (E w')))) = (1 - ofReal T (3 * η / 2)) * |s0| := by
      have h32 : ofReal T (3 * η / 2) = ofReal T η + ofReal T (η / 2) := by rw [← map_add]; congr 1; ring
      rw [h32]; field_simp [ne_of_gt hκw']; ring
    have hsimp2 : 2 * kappaU (E w') * ((1 + ofReal T η) * (|s0| / (2 * kappaU (E w'))) +
        ofReal T (η / 2) * (|s0| / (2 * kappaU (E w')))) = (1 + ofReal T (3 * η / 2)) * |s0| := by
      have h32 : ofReal T (3 * η / 2) = ofReal T η + ofReal T (η / 2) := by rw [← map_add]; congr 1; ring
      rw [h32]; field_simp [ne_of_gt hκw']; ring
    rw [hsimp1] at hmul_lo; rw [hsimp2] at hmul_hi
    set Y := 2 * kappaU (E w') * |rightY (E w') - rightY (E w)|
    have h32_le : ofReal T (3 * η / 2) ≤ 3 / 8 := by
      have h := (ofReal_le_iff T).2 (show 3 * η / 2 ≤ 3 / 8 by linarith [min_le_left (1 / 4 : ℝ) (δ / 8)])
      have h38 : ofReal T (3 / 8 : ℝ) = (3 / 8 : T.carrier) := by
        rw [show (3 / 8 : ℝ) = ((3 / 8 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
      rwa [h38] at h
    have h32_δ : 3 * ofReal T (3 * η / 2) ≤ ofReal T δ := by
      have h1 : 3 * ofReal T (3 * η / 2) = ofReal T (9 * η / 2) := by
        rw [show (3 : T.carrier) = ofReal T 3 by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num,
            ← map_mul]; congr 1; ring
      rw [h1]; exact (ofReal_le_iff T).2 (by linarith [min_le_right (1 / 4 : ℝ) (δ / 8), hδ])
    have hlo_inv : (1 - ofReal T δ) * Y ≤ |s0| := by
      by_cases hδ1 : ofReal T δ ≤ 1
      · have h1 : (1 - ofReal T δ) * (1 + ofReal T (3 * η / 2)) ≤ 1 := by
          have hnn : 0 ≤ ofReal T (3 * η / 2) := by simpa [map_zero] using (ofReal_le_iff T).2 (by positivity : (0 : ℝ) ≤ 3 * η / 2)
          have hδnn : 0 ≤ ofReal T δ := by simpa [map_zero] using (ofReal_le_iff T).2 (le_of_lt hδ)
          nlinarith only [h32_δ, hnn, hδnn]
        have hm1 := mul_le_mul_of_nonneg_left hmul_hi (sub_nonneg.2 hδ1)
        have hm2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg s0)
        linarith only [hm1, hm2, show (1 - ofReal T δ) * ((1 + ofReal T (3 * η / 2)) * |s0|) =
          (1 - ofReal T δ) * (1 + ofReal T (3 * η / 2)) * |s0| by ring]
      · push Not at hδ1
        have hneg : (1 - ofReal T δ) * Y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [hδ1]) (le_of_lt hYdiff_pos)
        linarith only [hneg, abs_nonneg s0]
    have hhi_inv : |s0| ≤ (1 + ofReal T δ) * Y := by
      have h1 : 1 ≤ (1 + ofReal T δ) * (1 - ofReal T (3 * η / 2)) := by
        have hnn : 0 ≤ ofReal T (3 * η / 2) := by simpa [map_zero] using (ofReal_le_iff T).2 (by positivity : (0 : ℝ) ≤ 3 * η / 2)
        nlinarith only [h32_δ, h32_le, hnn]
      have h1δ_nn : 0 ≤ 1 + ofReal T δ := by
        have : 0 ≤ ofReal T δ := by simpa [map_zero] using (ofReal_le_iff T).2 (le_of_lt hδ)
        linarith only [this]
      have hm1 := mul_le_mul_of_nonneg_left hmul_lo h1δ_nn
      have hm2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg s0)
      linarith only [hm1, hm2, show (1 + ofReal T δ) * ((1 - ofReal T (3 * η / 2)) * |s0|) =
        (1 + ofReal T δ) * (1 - ofReal T (3 * η / 2)) * |s0| by ring]
    rw [abs_le]
    exact ⟨by have := (le_div_iff₀ hYdiff_pos).2 hlo_inv; linarith only [this],
           by have := (div_le_iff₀ hYdiff_pos).2 hhi_inv; linarith only [this]⟩
  have hprod : |s0| / C_H =
      (|s0| / (2 * kappaU (E w') * |rightY (E w') - rightY (E w)|)) *
      (2 * kappaU (E w') * |rightY (E w') - rightY (E w)| / C_H) := by
    have hYne : |rightY (E w') - rightY (E w)| ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hYdiff_pos; exact lt_irrefl 0 hYdiff_pos
    field_simp [hYne, ne_of_gt hκw', ne_of_gt hCH_pos]
  rw [hprod]
  exact isInfinitesimal_mul_sub_one hs0_Y hYdiff_CH

/-- **Master `FullDiamFamily` Contradiction**: There exists a finite `M ≥ 2` such that NO
3D family `E : (Fin 3 → Fin M) → ShapeEllipseU T` satisfies `FullDiamFamily T M E`. -/
theorem fullDiamFamily_contradiction :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ (T : UltraTree) (E : (Fin 3 → Fin M) → ShapeEllipseU T),
      FullDiamFamily T M E → False := by
  obtain ⟨M_G0_raw, hStep1_H_raw⟩ := step1_force_growing 63 (by omega)
  set M_G0 := max M_G0_raw 2
  have hMG0_2 : 2 ≤ M_G0 := le_max_right _ _
  have hStep1_H : ∀ (T : UltraTree) (E : (Fin 3 → Fin M_G0) → ShapeEllipseU T),
      FullDiamFamily T M_G0 E →
      ∃ (ι : Fin 3 → Fin 63 → Fin M_G0) (jV : Fin 3),
        (∀ i, StrictMono (ι i)) ∧
        IsFactor10Growing T 63 (fun x => rightV (E (fun i => ι i (x i)))) jV := by
    intro T E hF
    let inc : Fin 3 → Fin M_G0_raw → Fin M_G0 := fun _ t => ⟨t.1, lt_of_lt_of_le t.2 (le_max_left _ _)⟩
    have hinc : ∀ i, StrictMono (inc i) := fun _ _ _ hab => Fin.lt_def.2 hab
    obtain ⟨ι, jV, hι, hg⟩ := hStep1_H_raw T (fun x => E (fun i => inc i (x i))) (hF.restrict inc hinc)
    exact ⟨fun i t => inc i (ι i t), jV, fun i a b hab => hinc i (hι i hab), hg⟩
  obtain ⟨M_G', hMG'_2, hTauRam⟩ := tau_ramsey_separation M_G0 hMG0_2
  set M₂ := max 63 (M_G' + 16)
  have hM₂_63 : 63 ≤ M₂ := le_max_left _ _
  have hM₂_20 : 20 ≤ M₂ := by omega
  obtain ⟨M_raw, hStep1_raw⟩ := step1_force_growing M₂ hM₂_63
  set M := max M_raw 2
  refine ⟨M, le_max_right _ _, fun T E hF0 => ?_⟩
  let inc0 : Fin 3 → Fin M_raw → Fin M := fun _ t => ⟨t.1, lt_of_lt_of_le t.2 (le_max_left _ _)⟩
  have hinc0 : ∀ i, StrictMono (inc0 i) := fun _ _ _ hab => Fin.lt_def.2 hab
  -- Step 1 + Step 2 on `E`: extract `S_V ≅ [M₂]^3`, force `jV = 2`, run 2-pass bootstrap
  obtain ⟨ι₁, jV₁, hι₁, hg₁⟩ := hStep1_raw T (fun x => E (fun i => inc0 i (x i))) (hF0.restrict inc0 hinc0)
  let E₁ : (Fin 3 → Fin M₂) → ShapeEllipseU T := fun x => E (fun i => inc0 i (ι₁ i (x i)))
  have hF₁ : FullDiamFamily T M₂ E₁ := (hF0.restrict inc0 hinc0).restrict ι₁ hι₁
  have hjV₁ : jV₁ = 2 := step2_force_jV_eq_two (by omega) hF₁ hg₁
  subst hjV₁
  obtain ⟨flip, hF', hg', hsu_pos, hVu', hYmp'_lo, hboot⟩ := step2_two_pass_bootstrap hM₂_20 hF₁ hg₁
  let E' : (Fin 3 → Fin M₂) → ShapeEllipseU T := fun x => if flip then reflectY (E₁ x) else E₁ x
  let m₀ : Fin 3 → Fin M₂ := ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩]
  let p' : Fin 3 → Fin M₂ := ![⟨M₂ - 2, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩]
  let u  : Fin 3 → Fin M₂ := ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨11, by omega⟩]
  set V₀ := rightV (E' m₀)
  set su := exitSlope (E' u) V₀
  -- Index `G' ≅ [K]^3` (`K := M_G' + 1`, so `K + 14 ≤ M₂`) and `G'_- ≅ [M_G']^3`
  set K := M_G' + 1
  have hK : K + 14 ≤ M₂ := by omega
  let idx : Fin 3 → Fin K → Fin M₂ := fun i t =>
    if i = 2 then ⟨t.1 + 12, by omega⟩ else ⟨t.1 + 1, by omega⟩
  have hG'_mem : ∀ x : Fin 3 → Fin K,
      let w := fun i => idx i (x i)
      1 ≤ (w 0).1 ∧ (w 0).1 ≤ M₂ - 3 ∧ 1 ≤ (w 1).1 ∧ (w 1).1 ≤ M₂ - 3 ∧ 12 ≤ (w 2).1 ∧ (w 2).1 ≤ M₂ - 3 := by
    intro x
    simp only [idx, Fin.isValue, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  let emb : (Fin 3 → Fin M_G') → (Fin 3 → Fin K) := fun x i => ⟨(x i).1, by omega⟩
  let succ3 : (Fin 3 → Fin M_G') → (Fin 3 → Fin K) := fun x =>
    Function.update (emb x) 2 ⟨(x 2).1 + 1, by omega⟩
  -- Construct local basepoint-free slope `τ : (Fin 3 → Fin M_G') → T.carrier`
  have hτ_ex : ∀ x : Fin 3 → Fin M_G',
      ∃ t : T.carrier,
        suppG' (E' (fun i => idx i (succ3 x i))) t = suppG' (E' (fun i => idx i (emb x i))) t ∧
        IsInfinitesimal (t / su - 1) := by
    intro x
    let gx := fun i => idx i (emb x i)
    let gx' := fun i => idx i (succ3 x i)
    have hmx := hG'_mem (emb x); have hmx' := hG'_mem (succ3 x)
    have hbx := hboot gx hmx.1 hmx.2.1 hmx.2.2.1 hmx.2.2.2.1 hmx.2.2.2.2.1 hmx.2.2.2.2.2
    have hbx' := hboot gx' hmx'.1 hmx'.2.1 hmx'.2.2.1 hmx'.2.2.2.1 hmx'.2.2.2.2.1 hmx'.2.2.2.2.2
    have hugx : u ≤ gx := fin3_le_of_coords
      (Fin.le_def.2 (by simp [u, gx, idx, emb]))
      (Fin.le_def.2 (by simp [u, gx, idx, emb]))
      (Fin.le_def.2 (by simp [u, gx, idx, emb]))
    have hgx_le : gx ≤ gx' := fin3_le_of_coords
      (Fin.le_def.2 (by simp [gx, gx', idx, succ3, emb]))
      (Fin.le_def.2 (by simp [gx, gx', idx, succ3, emb]))
      (Fin.le_def.2 (by simp [gx, gx', idx, succ3, emb]))
    exact exists_tau_on_edge hF' hugx hgx_le
      (Fin.lt_def.2 (by simp [u, idx, emb]))
      (Fin.lt_def.2 (by simp [idx, succ3, emb]))
      hVu' hYmp'_lo hbx.1 hbx'.1 hbx.2.1 hbx'.2.1 hbx.2.2 hbx'.2.2
  classical
  let τ : (Fin 3 → Fin M_G') → T.carrier := fun x => Classical.choose (hτ_ex x)
  have hτ_root : ∀ x, suppG' (E' (fun i => idx i (succ3 x i))) (τ x) = suppG' (E' (fun i => idx i (emb x i))) (τ x) :=
    fun x => (Classical.choose_spec (hτ_ex x)).1
  have hτ_inf : ∀ x, IsInfinitesimal (τ x / su - 1) := fun x => (Classical.choose_spec (hτ_ex x)).2
  -- Step 3(a): Ramsey separation on `τ` -> extract `G^\circ ≅ [M_G0]^3` and shear slope `mStar := τ wStar`
  obtain ⟨ι_G0, wStar, hι_G0, hτ_sep⟩ := hTauRam T τ
  set mStar := τ wStar
  -- Apply unit-Jacobian shear `shearX _ mStar` on ALL of `G' ≅ [K]^3`
  let E_sh : (Fin 3 → Fin K) → ShapeEllipseU T := fun x => shearX (E' (fun i => idx i (x i))) mStar
  have hF_sh : FullDiamFamily T K E_sh :=
    shear_preserves_fullDiamFamily hM₂_20 hK hF' hg' hYmp'_lo hboot (hτ_inf wStar)
  -- Restrict `E_sh` to `G^\circ ≅ [M_G0]^3`, apply Step 1 + Step 2(a) to get `H' ≅ [63]^3` factor-10 growing along `2`!
  let ι_G0K : Fin 3 → Fin M_G0 → Fin K := fun i t => ⟨(ι_G0 i t).1, by omega⟩
  have hι_G0K : ∀ i, StrictMono (ι_G0K i) := fun i a b hab => Fin.lt_def.2 (hι_G0 i hab)
  obtain ⟨ι_H, jVH, hι_H, hg_H⟩ := hStep1_H T (fun x => E_sh (fun i => ι_G0K i (x i))) (hF_sh.restrict ι_G0K hι_G0K)
  let ι_HK : Fin 3 → Fin 63 → Fin K := fun i t => ι_G0K i (ι_H i t)
  have hι_HK : ∀ i, StrictMono (ι_HK i) := fun i a b hab => hι_G0K i (hι_H i hab)
  let E_H : (Fin 3 → Fin 63) → ShapeEllipseU T := fun x => E_sh (fun i => ι_HK i (x i))
  have hF_H : FullDiamFamily T 63 E_H := hF_sh.restrict ι_HK hι_HK
  have hjVH : jVH = 2 := step2_force_jV_eq_two (by omega) hF_H hg_H
  subst hjVH
  -- Pass 1 inside `H' ≅ [63]^3` -> `ε_H := (Ṽ(p'_H) - Ṽ(m_H)) / (Ṽ(u_H) - Ṽ(m_H)) ∈ m_T`!
  have hεH_inf := step2_pass1_eps_inf (by omega : 20 ≤ 63) hF_H hg_H
  let mH_h : Fin 3 → Fin 63 := ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩]
  let p'H_h : Fin 3 → Fin 63 := ![⟨61, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩]
  let uH_h : Fin 3 → Fin 63 := ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨11, by omega⟩]
  let w4_h : Fin 3 → Fin 63 := ![⟨3, by omega⟩, ⟨3, by omega⟩, ⟨12, by omega⟩]
  let w5_h : Fin 3 → Fin 63 := ![⟨5, by omega⟩, ⟨5, by omega⟩, ⟨14, by omega⟩]
  let mapH : (Fin 3 → Fin 63) → (Fin 3 → Fin K) := fun x i => ι_HK i (x i)
  let mH := mapH mH_h; let p'H := mapH p'H_h; let uH := mapH uH_h
  have hVuH : rightV (E_sh mH) < rightV (E_sh uH) := hg_H.1 mH_h uH_h (Fin.lt_def.2 (by dsimp [mH_h, uH_h]; omega))
  set εH := (rightV (E_sh p'H) - rightV (E_sh mH)) / (rightV (E_sh uH) - rightV (E_sh mH))
  have hεH_nn : 0 ≤ εH := div_nonneg (sub_nonneg.2 (rightV_mono ((hF_H.hord mH_h p'H_h).1
    (fin3_le_of_coords (Fin.le_def.2 (by dsimp [mH_h, p'H_h]; omega)) (Fin.le_def.2 (by dsimp [mH_h, p'H_h]; omega)) le_rfl))))
    (le_of_lt (sub_pos.2 hVuH))
  have hεH_hi : εH ≤ (1 / 1000000 : T.carrier) := by
    have h := hεH_inf (1 / 1000000) (by norm_num)
    rw [abs_of_nonneg hεH_nn] at h
    have h6 : ofReal T (1 / 1000000 : ℝ) = (1 / 1000000 : T.carrier) := by
      rw [show (1 / 1000000 : ℝ) = ((1 / 1000000 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rwa [h6] at h
  set C_H := 2 * sqrtU T ((rightV (E_sh uH) - rightV (E_sh mH)) * kappaU (E_sh uH))
  have hCH_pos : 0 < C_H := mul_pos two_pos (sqrtU_pos T (mul_pos (sub_pos.2 hVuH) (kappaU_pos (E_sh uH))))
  have hmp'H : mH ≤ p'H := fun i => (hι_HK i).monotone (by fin_cases i <;> simp [mH_h, p'H_h])
  have hmuH : mH ≤ uH := fun i => (hι_HK i).monotone (by fin_cases i <;> simp [mH_h, uH_h])
  -- Helper: any `z : Fin 3 → Fin K` with `uH ≤ z`, `uH 2 < z 2`, `z 0 < p'H 0`, `p'H 1 ≤ z 1`
  -- satisfies `2 * κ(E_sh z) * |Ỹ(z) - Ỹ(mH)| / C_H - 1 ∈ m_T`!
  have hY_lock_z : ∀ z : Fin 3 → Fin K, uH ≤ z → uH 2 < z 2 → z 0 < p'H 0 → p'H 1 ≤ z 1 →
      IsInfinitesimal (2 * kappaU (E_sh z) * |rightY (E_sh z) - rightY (E_sh mH)| / C_H - 1) := by
    intro z huz huz2 hz0 hz1
    have hmz : mH ≤ z := le_trans hmuH huz
    have hVz : rightV (E_sh mH) < rightV (E_sh z) := lt_of_lt_of_le hVuH (rightV_mono ((hF_sh.hord uH z).1 huz))
    have hp'z2 : p'H 2 < z 2 := lt_trans (hι_HK 2 (Fin.lt_def.2 (by dsimp [p'H_h, uH_h]; omega))) huz2
    have hVp'_u : rightV (E_sh p'H) - rightV (E_sh mH) ≤ εH * (rightV (E_sh uH) - rightV (E_sh mH)) := by
      simp only [εH]; rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.2 hVuH))]
    have hVp'z : rightV (E_sh p'H) ≤ rightV (E_sh z) := by
      have : rightV (E_sh p'H) - rightV (E_sh mH) ≤ rightV (E_sh uH) - rightV (E_sh mH) := by
        nlinarith only [hVp'_u, hεH_hi, sub_pos.2 hVuH]
      have : rightV (E_sh uH) ≤ rightV (E_sh z) := rightV_mono ((hF_sh.hord uH z).1 huz)
      linarith only [this, ‹rightV (E_sh p'H) - rightV (E_sh mH) ≤ rightV (E_sh uH) - rightV (E_sh mH)›]
    obtain ⟨sStar, hsStar_lo, hsep⟩ := hF_sh.hSep p'H z hp'z2 (Or.inl ⟨hz0, hz1⟩) hVp'z
    have hlock := slope_lock_unoriented hF_sh le_rfl hmp'H hmuH huz hVuH
      (hF_sh.kappa_x3 (hι_HK 2 (Fin.lt_def.2 (by dsimp [mH_h, uH_h]; omega))))
      (hF_sh.kappa_x3 (hι_HK 2 (Fin.lt_def.2 (by dsimp [p'H_h, uH_h]; omega))))
      (hF_sh.kappa_x3 huz2) hεH_nn hεH_hi (by rw [sub_self]; exact mul_nonneg hεH_nn (le_of_lt (sub_pos.2 hVuH)))
      hVp'_u hsStar_lo hsep
    have hS_rat : IsInfinitesimal (2 * sqrtU T ((rightV (E_sh z) - rightV (E_sh mH)) * kappaU (E_sh z)) / C_H - 1) := by
      refine isInfinitesimal_ratio_of_quad_lock hCH_pos (c := 16) (by norm_num) hεH_nn hεH_inf fun δ hδ => ?_
      have h16 : ofReal T (16 : ℝ) = (16 : T.carrier) := by
        rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num
      rw [h16]; exact hlock δ hδ
    have hV_eps_z : IsInfinitesimal ((rightV (E_sh p'H) - rightV (E_sh mH)) / (rightV (E_sh z) - rightV (E_sh mH))) := by
      have hle : (rightV (E_sh p'H) - rightV (E_sh mH)) / (rightV (E_sh z) - rightV (E_sh mH)) ≤ εH :=
        div_le_div_of_nonneg_left (sub_nonneg.2 (rightV_mono ((hF_sh.hord mH p'H).1 hmp'H)))
          (sub_pos.2 hVuH) (by linarith only [rightV_mono ((hF_sh.hord uH z).1 huz)])
      have hnn : 0 ≤ (rightV (E_sh p'H) - rightV (E_sh mH)) / (rightV (E_sh z) - rightV (E_sh mH)) :=
        div_nonneg (sub_nonneg.2 (rightV_mono ((hF_sh.hord mH p'H).1 hmp'H))) (le_of_lt (sub_pos.2 hVz))
      exact IsInfinitesimal.of_abs_le (by rw [abs_of_nonneg hnn, abs_of_nonneg hεH_nn]; exact hle) hεH_inf
    exact step3_Y_lock hF_sh hCH_pos hmz hmp'H hVz hp'z2 (Or.inl ⟨hz0, hz1⟩) hV_eps_z hS_rat
  -- Apply `step3_local_master_shear_id` at BOTH `w4_h` and `w5_h`!
  have hmaster : ∀ wh : Fin 3 → Fin 63,
      uH_h ≤ wh → uH_h 2 < wh 2 → wh 0 < p'H_h 0 → p'H_h 1 ≤ wh 1 →
      IsInfinitesimal (|τ (fun i => ι_G0 i (ι_H i (wh i))) - mStar| / C_H - 1) := by
    intro wh huhw huhw2 hwh0 hwh1
    let x_g : Fin 3 → Fin M_G' := fun i => ι_G0 i (ι_H i (wh i))
    have hemb_eq : emb x_g = mapH wh := by ext i; rfl
    let w := emb x_g
    let w' := succ3 x_g
    have hww' : w ≤ w' := fun i => by
      by_cases hi : i = 2
      · subst hi; simp [w, w', succ3, emb]
      · simp [w, w', succ3, hi]
    have hww'2 : w 2 < w' 2 := Fin.lt_def.2 (by simp [w, w', succ3, emb])
    have huw : uH ≤ w := by dsimp only [w]; rw [hemb_eq]; exact fun i => (hι_HK i).monotone (huhw i)
    have huw2 : uH 2 < w 2 := by dsimp only [w]; rw [hemb_eq]; exact hι_HK 2 huhw2
    have hw0 : w 0 < p'H 0 := by dsimp only [w]; rw [hemb_eq]; exact hι_HK 0 hwh0
    have hw1 : p'H 1 ≤ w 1 := by dsimp only [w]; rw [hemb_eq]; exact (hι_HK 1).monotone hwh1
    have hYw := hY_lock_z w huw huw2 hw0 hw1
    have hYw' := hY_lock_z w' (le_trans huw hww') (lt_trans huw2 hww'2)
      (by simpa [w, w', succ3] using hw0) (by simpa [w, w', succ3] using hw1)
    have hroot : suppG' (E_sh w') (τ x_g - mStar) = suppG' (E_sh w) (τ x_g - mStar) := by
      simp only [E_sh, shearX_suppG', sub_add_cancel]; exact hτ_root x_g
    -- `τ x_g - mStar ≪ su ≪ sqrt(κ(E_sh w'))`
    have hs0_lo : IsLittleO (τ x_g - mStar) (sqrtU T (kappaU (E_sh w'))) := by
      have hm := hG'_mem w'
      have hbw' := hboot (fun i => idx i (w' i)) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2
      have hVw' : V₀ < rightV (E' (fun i => idx i (w' i))) := hg'.1 m₀ _ (Fin.lt_def.2 (by dsimp [m₀, idx]; omega))
      obtain ⟨hsw'_pos, _, _, _, hsw'_lo⟩ := exitSlope_props (E' (fun i => idx i (w' i)))
        (hF'.hS11 _) (hF'.hBeta _) (sub_pos.2 hVw') (hF'.hV_inf m₀ _)
      have hsu_ne : su ≠ 0 := ne_of_gt hsu_pos
      have hdiff_su : IsInfinitesimal ((τ x_g - mStar) / su) := by
        have : (τ x_g - mStar) / su = (τ x_g / su - 1) - (mStar / su - 1) := by field_simp [hsu_ne]; ring
        rw [this]; exact (hτ_inf x_g).sub (hτ_inf wStar)
      have hκ_rat_w' : IsInfinitesimal (kappaU (E_sh w') / kappaU (E' (fun i => idx i (w' i))) - 1) := by
        have hdet : (E_sh w').det = (E' (fun i => idx i (w' i))).det := (shearX_fields _ _).2.2.2.2.2.1
        have hrew : kappaU (E_sh w') / kappaU (E' (fun i => idx i (w' i))) =
            (sqrtU T (E_sh w').s11 / sqrtU T (E' (fun i => idx i (w' i))).s11) ^ 3 := by
          simp only [kappaU, hdet]
          field_simp [ne_of_gt (E' (fun i => idx i (w' i))).det_pos, ne_of_gt (sqrtU_pos T (E' (fun i => idx i (w' i))).hs11)]
        rw [hrew]
        have h1 := isInfinitesimal_div_sub_one
          (isInfinitesimal_sqrtU_sub_one (le_of_lt (E_sh w').hs11) (hF_sh.hS11 w'))
          (isInfinitesimal_sqrtU_sub_one (le_of_lt (E' (fun i => idx i (w' i))).hs11) (hF'.hS11 _))
        have h2 := isInfinitesimal_mul_sub_one h1 h1
        simpa [pow_succ, pow_zero] using isInfinitesimal_mul_sub_one h2 h1
      refine ⟨ne_of_gt (sqrtU_pos T (kappaU_pos (E_sh w'))), ?_⟩
      have hrew : (τ x_g - mStar) / sqrtU T (kappaU (E_sh w')) =
          ((τ x_g - mStar) / su) * ((su / exitSlope (E' (fun i => idx i (w' i))) V₀) *
            (exitSlope (E' (fun i => idx i (w' i))) V₀ / sqrtU T (kappaU (E' (fun i => idx i (w' i))))) /
            sqrtU T (kappaU (E_sh w') / kappaU (E' (fun i => idx i (w' i))))) := by
        rw [sqrtU_div T (le_of_lt (kappaU_pos (E_sh w')))]
        field_simp [hsu_ne, ne_of_gt hsw'_pos, ne_of_gt (sqrtU_pos T (kappaU_pos (E' (fun i => idx i (w' i))))),
          ne_of_gt (sqrtU_pos T (kappaU_pos (E_sh w')))]
      rw [hrew]
      have hf1 : IsFinite (su / exitSlope (E' (fun i => idx i (w' i))) V₀) := by
        have hinv := isInfinitesimal_inv_sub_one hbw'.1
        have : (exitSlope (E' (fun i => idx i (w' i))) V₀ / su)⁻¹ = su / exitSlope (E' (fun i => idx i (w' i))) V₀ := inv_div _ _
        rw [← this]; exact isInfinitesimal_of_div_sub_one_mul hinv
      have hf2 : IsFinite (sqrtU T (kappaU (E_sh w') / kappaU (E' (fun i => idx i (w' i)))))⁻¹ :=
        isInfinitesimal_of_div_sub_one_mul (isInfinitesimal_inv_sub_one
          (isInfinitesimal_sqrtU_sub_one (le_of_lt (div_pos (kappaU_pos _) (kappaU_pos _))) hκ_rat_w'))
      have hpf : IsFinite ((su / exitSlope (E' (fun i => idx i (w' i))) V₀) *
          (exitSlope (E' (fun i => idx i (w' i))) V₀ / sqrtU T (kappaU (E' (fun i => idx i (w' i))))) /
          sqrtU T (kappaU (E_sh w') / kappaU (E' (fun i => idx i (w' i))))) := by
        rw [div_eq_mul_inv]; exact (hf1.mul hsw'_lo.2.isFinite).mul hf2
      exact hdiff_su.mul_finite hpf
    exact step3_local_master_shear_id hF_sh hCH_pos hww'2 hs0_lo hroot hYw hYw'
  have hm4 := hmaster w4_h
    (fin3_le_of_coords (Fin.le_def.2 (by dsimp [uH_h, w4_h]; omega)) (Fin.le_def.2 (by dsimp [uH_h, w4_h]; omega)) (Fin.le_def.2 (by dsimp [uH_h, w4_h]; omega)))
    (Fin.lt_def.2 (by dsimp [uH_h, w4_h]; omega))
    (Fin.lt_def.2 (by dsimp [w4_h, p'H_h]; omega))
    (Fin.le_def.2 (by dsimp [p'H_h, w4_h]; omega))
  have hm5 := hmaster w5_h
    (fin3_le_of_coords (Fin.le_def.2 (by dsimp [uH_h, w5_h]; omega)) (Fin.le_def.2 (by dsimp [uH_h, w5_h]; omega)) (Fin.le_def.2 (by dsimp [uH_h, w5_h]; omega)))
    (Fin.lt_def.2 (by dsimp [uH_h, w5_h]; omega))
    (Fin.lt_def.2 (by dsimp [w5_h, p'H_h]; omega))
    (Fin.le_def.2 (by dsimp [p'H_h, w5_h]; omega))
  -- Contradict `hτ_sep`!
  rcases hτ_sep with hconst | ⟨c, hc_pos, hsep⟩
  · have h0 := hconst (fun i => ι_H i (w4_h i))
    rw [h0, sub_self, abs_zero, zero_div, zero_sub] at hm4
    have h1 := hm4 (1 / 2) (by norm_num)
    rw [abs_neg, abs_one] at h1
    have h2 : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
      rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h2] at h1; linarith only [h1]
  · have hstep2 : ∀ i : Fin 3, (ι_H i (w4_h i)).1 + 2 ≤ (ι_H i (w5_h i)).1 := by
      intro i
      have hmid : (w4_h i).1 + 1 < (w5_h i).1 := by fin_cases i <;> simp [w4_h, w5_h]
      let m : Fin 63 := ⟨(w4_h i).1 + 1, by fin_cases i <;> simp [w4_h]⟩
      have h1 : ι_H i (w4_h i) < ι_H i m := hι_H i (Fin.lt_def.2 (by simp [m]))
      have h2 : ι_H i m < ι_H i (w5_h i) := hι_H i (Fin.lt_def.2 (by simp [m]; omega))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.succ_le_of_lt h1) h2)
    obtain ⟨hne4, _, hratio_out⟩ := hsep (fun i => ι_H i (w4_h i)) (fun i => ι_H i (w5_h i)) hstep2
    have hrat_inf : IsInfinitesimal
        (|τ (fun i => ι_G0 i (ι_H i (w5_h i))) - mStar| / |τ (fun i => ι_G0 i (ι_H i (w4_h i))) - mStar| - 1) := by
      have hrew : |τ (fun i => ι_G0 i (ι_H i (w5_h i))) - mStar| / |τ (fun i => ι_G0 i (ι_H i (w4_h i))) - mStar| =
          (|τ (fun i => ι_G0 i (ι_H i (w5_h i))) - mStar| / C_H) /
          (|τ (fun i => ι_G0 i (ι_H i (w4_h i))) - mStar| / C_H) := by
        field_simp [ne_of_gt hCH_pos, abs_ne_zero.2 (sub_ne_zero.2 hne4)]
      rw [hrew]
      exact isInfinitesimal_div_sub_one hm5 hm4
    have hbd := abs_le.1 (hrat_inf (c / 2) (half_pos hc_pos))
    have hc_lt : ofReal T (c / 2) < ofReal T c := (ofReal_lt_iff T).2 (half_lt_self hc_pos)
    rcases hratio_out with hlt | hgt
    · rw [map_sub, map_one] at hlt; linarith only [hbd.1, hc_lt, hlt]
    · rw [map_add, map_one] at hgt; linarith only [hbd.2, hc_lt, hgt]

/-- **Theorem 5.4 (`thm:w2a`, Closure of the 3D Full-Diameter Regime)**:
There exists a finite integer `M_w2a ≥ 2` such that over EVERY `T : UltraTree`, no 3D
ellipse order `E : (Fin 3 → Fin M_w2a) → ShapeEllipseU T` satisfies:
1. `Area(E x)` infinitesimal, `x 2 < y 2 → Area(E x) ≪ Area(E y)`, `x 2 = y 2 ∧ x 1 < y 1 → Area(E x) ≪ Area(E y)`;
2. Full-diameter shadow `(-a₀, 0), (a₀, 0) ∈ E x` (`1 - a₀ ∈ m_T`) and `h_{E x}(±1, 0) ≤ 1 + η` (`η ∈ m_T`);
3. Every single-lower-axis-vs-`x₃` non-inclusion has a spatial witness `z ∈ E u \ E v` with `st(z) = (+1, 0)`. -/
theorem thm_5_4_w2a :
    ∃ M_w2a : ℕ, 2 ≤ M_w2a ∧ ∀ (T : UltraTree) (E : (Fin 3 → Fin M_w2a) → ShapeEllipseU T),
      (∀ x y : Fin 3 → Fin M_w2a, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet) →
      (∀ x, IsInfinitesimal (E x).area) →
      (∀ x y, x 2 < y 2 → IsLittleO (E x).area (E y).area) →
      (∀ x y, x 2 = y 2 → x 1 < y 1 → IsLittleO (E x).area (E y).area) →
      (∃ a₀ η : T.carrier, 0 < a₀ ∧ IsInfinitesimal (1 - a₀) ∧ 0 ≤ η ∧ IsInfinitesimal η ∧
        ∀ x, (-a₀, 0) ∈ (E x).toSet ∧ (a₀, 0) ∈ (E x).toSet ∧
          (E x).supportFn (1, 0) ≤ 1 + η ∧ (E x).supportFn (-1, 0) ≤ 1 + η) →
      (∀ u v : Fin 3 → Fin M_w2a, u 2 < v 2 →
        ((v 0 < u 0 ∧ u 1 ≤ v 1) ∨ (v 1 < u 1 ∧ u 0 ≤ v 0)) →
        ∃ z : T.carrier × T.carrier, z ∈ (E u).toSet ∧ z ∉ (E v).toSet ∧
          st T z.1 = 1 ∧ st T z.2 = 0) →
      False := by
  obtain ⟨M, hM2, hcontra⟩ := fullDiamFamily_contradiction
  refine ⟨M, hM2, fun T E hord hA_inf hA_x3 hA_x2 hDiam hWit => hcontra T E ?_⟩
  obtain ⟨a₀, η, ha0_pos, ha0_inf, hη_nn, hη_inf, hDiam_x⟩ := hDiam
  -- Step 0(a): `s11 ∈ 1 + m_T`, `rightV (E x) ∈ 1 + m_T`, `cx ∈ m_T`, `a₀ ≥ 3/4`
  have ha0_ge : (3 / 4 : T.carrier) ≤ a₀ := by
    have h := abs_le.1 (ha0_inf (1 / 4) (by norm_num))
    have h4 : ofReal T (1 / 4 : ℝ) = (1 / 4 : T.carrier) := by
      rw [show (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h4] at h; linarith only [h.2]
  have hS11_all : ∀ x, IsInfinitesimal ((E x).s11 - 1) ∧ IsInfinitesimal (rightV (E x) - 1) ∧
      a₀ ≤ sqrtU T (E x).s11 ∧ sqrtU T (E x).s11 ≤ 1 + η := fun x => by
    obtain ⟨hneg, hpos, hhi1, hhi2⟩ := hDiam_x x
    have h1 := dot_le_supportFn T (E x) hpos (1, 0)
    have h2 := dot_le_supportFn T (E x) hneg (-1, 0)
    have hs1 : (E x).supportFn (1, 0) = (E x).cx + sqrtU T (E x).s11 := by
      simp only [supportFn, halfWidth, quadForm]
      have h : (E x).s11 * 1 ^ 2 + 2 * (E x).s12 * 1 * 0 + (E x).s22 * 0 ^ 2 = (E x).s11 := by ring
      rw [h]; ring
    have hs2 : (E x).supportFn (-1, 0) = -(E x).cx + sqrtU T (E x).s11 := by
      simp only [supportFn, halfWidth, quadForm]
      have h : (E x).s11 * (-1) ^ 2 + 2 * (E x).s12 * (-1) * 0 + (E x).s22 * 0 ^ 2 = (E x).s11 := by ring
      rw [h]; ring
    rw [hs1] at h1 hhi1; rw [hs2] at h2 hhi2
    have hw_lo : a₀ ≤ sqrtU T (E x).s11 := by linarith only [h1, h2]
    have hw_hi : sqrtU T (E x).s11 ≤ 1 + η := by linarith only [hhi1, hhi2]
    have hw_inf : IsInfinitesimal (sqrtU T (E x).s11 - 1) := by
      intro ε hε
      have ha1 := abs_le.1 (ha0_inf (ε / 2) (half_pos hε))
      have hη1 := abs_le.1 (hη_inf (ε / 2) (half_pos hε))
      have hsum : ofReal T (ε / 2) + ofReal T (ε / 2) = ofReal T ε := by rw [← map_add]; congr 1; ring
      rw [abs_le]; constructor <;> linarith only [ha1.1, ha1.2, hη1.1, hη1.2, hsum, hw_lo, hw_hi, hη_nn]
    have hs11_inf : IsInfinitesimal ((E x).s11 - 1) := by
      rw [← sqrtU_sq T (le_of_lt (E x).hs11), sq]
      exact isInfinitesimal_mul_sub_one hw_inf hw_inf
    have hV_inf : IsInfinitesimal (rightV (E x) - 1) := by
      intro ε hε
      have ha1 := abs_le.1 (ha0_inf (ε / 2) (half_pos hε))
      have hη1 := abs_le.1 (hη_inf (ε / 2) (half_pos hε))
      have hsum : ofReal T (ε / 2) + ofReal T (ε / 2) = ofReal T ε := by rw [← map_add]; congr 1; ring
      have hVlo : a₀ ≤ rightV (E x) := by simp only [rightV]; linarith only [h1]
      have hVhi : rightV (E x) ≤ 1 + η := by simp only [rightV]; linarith only [hhi1]
      rw [abs_le]; constructor <;> linarith only [ha1.1, ha1.2, hη1.1, hη1.2, hsum, hVlo, hVhi, hη_nn]
    exact ⟨hs11_inf, hV_inf, hw_lo, hw_hi⟩
  -- Step 0(b): `hBeta`: testing `(a₀, 0)` and `(-a₀, 0)` in `mem_toSet_iff_vertical_slice` bounds `|s12/s11| * sqrt(κ)`!
  have hBeta_all : ∀ x, IsFinite ((E x).s12 / (E x).s11 * sqrtU T (kappaU (E x))) := fun x => by
    obtain ⟨hneg, hpos, _, _⟩ := hDiam_x x
    set e := E x
    set b := sqrtU T (e.det / e.s11)
    have hb_pos : 0 < b := sqrtU_pos T (div_pos e.det_pos e.hs11)
    have hb_sq : b ^ 2 = e.det / e.s11 := sqrtU_sq T (le_of_lt (div_pos e.det_pos e.hs11))
    have hslice : ∀ t : T.carrier, (t, 0) ∈ e.toSet → |e.cy + (e.s12 / e.s11) * (t - e.cx)| ≤ b := fun t ht => by
      have h := (mem_toSet_iff_vertical_slice e (t, 0)).1 ht
      have hnn : 0 ≤ (t - e.cx) ^ 2 / e.s11 := div_nonneg (sq_nonneg _) (le_of_lt e.hs11)
      have h1 : (e.s11 / e.det) * (e.cy + (e.s12 / e.s11) * (t - e.cx)) ^ 2 ≤ 1 := by
        have : (0 - (e.cy + (e.s12 / e.s11) * (t - e.cx))) ^ 2 = (e.cy + (e.s12 / e.s11) * (t - e.cx)) ^ 2 := by ring
        linarith only [h, hnn, this]
      have hsq : (e.cy + (e.s12 / e.s11) * (t - e.cx)) ^ 2 ≤ b ^ 2 := by
        rw [hb_sq]
        have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt (div_pos e.det_pos e.hs11))
        have hc : (e.det / e.s11) * ((e.s11 / e.det) * (e.cy + (e.s12 / e.s11) * (t - e.cx)) ^ 2) =
            (e.cy + (e.s12 / e.s11) * (t - e.cx)) ^ 2 := by field_simp [ne_of_gt e.hs11, ne_of_gt e.det_pos]
        linarith only [hm, hc]
      have hrt := sqrtU_le_sqrtU T hsq
      rwa [sqrtU_sq_eq_abs, sqrtU_sq_eq_abs, abs_of_pos hb_pos] at hrt
    have hp := hslice a₀ hpos; have hn := hslice (-a₀) hneg
    have hβ_le : |e.s12 / e.s11| ≤ b / a₀ := by
      have hsub : 2 * a₀ * |e.s12 / e.s11| ≤ 2 * b := by
        have heq : (e.cy + (e.s12 / e.s11) * (a₀ - e.cx)) - (e.cy + (e.s12 / e.s11) * (-a₀ - e.cx)) =
            (2 * a₀) * (e.s12 / e.s11) := by ring
        have habs : |(2 * a₀) * (e.s12 / e.s11)| ≤ 2 * b := by
          rw [← heq]; exact le_trans (abs_sub _ _) (by linarith only [hp, hn])
        rwa [abs_mul, abs_of_pos (mul_pos two_pos ha0_pos)] at habs
      rw [le_div_iff₀ ha0_pos]; linarith only [hsub]
    -- `b * sqrt(κ) = sqrt(sqrt(s11) / 2)` ≤ 2, and `a₀ ≥ 3/4`, so `|s12/s11 * sqrt(κ)| ≤ 4`!
    have ha_le2 : sqrtU T e.s11 ≤ 2 := by
      have h1 := (hS11_all x).2.2.2
      have h2 := hη_inf 1 one_pos; rw [abs_of_nonneg hη_nn, map_one] at h2
      linarith only [h1, h2]
    have hbκ_le : b * sqrtU T (kappaU e) ≤ 2 := by
      have hsq : (b * sqrtU T (kappaU e)) ^ 2 ≤ 2 ^ 2 := by
        rw [mul_pow, hb_sq, sqrtU_sq T (le_of_lt (kappaU_pos e))]
        set a := sqrtU T e.s11
        have ha_sq : a ^ 2 = e.s11 := sqrtU_sq T (le_of_lt e.hs11)
        have hκ_eq : kappaU e = a ^ 3 / (2 * e.det) := rfl
        have hrew : e.det / e.s11 * kappaU e = a / 2 := by
          rw [hκ_eq, ← ha_sq]; field_simp [ne_of_gt (sqrtU_pos T e.hs11), ne_of_gt e.det_pos]
        rw [hrew]; linarith only [ha_le2]
      nlinarith only [hsq, mul_pos hb_pos (sqrtU_pos T (kappaU_pos e))]
    refine ⟨4, ?_⟩
    rw [abs_mul, abs_of_pos (sqrtU_pos T (kappaU_pos e))]
    have hm := mul_le_mul_of_nonneg_right hβ_le (le_of_lt (sqrtU_pos T (kappaU_pos e)))
    have hrew : b / a₀ * sqrtU T (kappaU e) = (b * sqrtU T (kappaU e)) / a₀ := by ring
    rw [hrew] at hm
    have h4 : ofReal T (4 : ℝ) = (4 : T.carrier) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ofReal_natCast]; norm_num
    rw [h4]
    exact le_trans hm ((div_le_iff₀ ha0_pos).2 (by linarith only [hbκ_le, ha0_ge]))
  -- Assemble `FullDiamFamily T M E`!
  refine
    { hord := hord
      hArea_inf := hA_inf
      hArea_x3 := hA_x3
      hArea_x2 := hA_x2
      hS11 := fun x => (hS11_all x).1
      hBeta := hBeta_all
      hV_inf := fun x y => by
        have : rightV (E y) - rightV (E x) = (rightV (E y) - 1) - (rightV (E x) - 1) := by ring
        rw [this]; exact (hS11_all y).2.1.sub (hS11_all x).2.1
      hSep := fun p v hpv2 hpv_low hVle => ?_ }
  -- Step 0(c): construct separating slope `sStar ≪ sqrt(κ(v))` from spatial witness `z ∈ E p \ E v` (`st(z) = (1, 0)`)!
  obtain ⟨z, hz_p, hz_v, hst1, hst2⟩ := hWit p v hpv2 hpv_low
  have hz1_le_p : z.1 ≤ rightV (E p) := by
    have h := dot_le_supportFn T (E p) hz_p (1, 0)
    have hs1 : (E p).supportFn (1, 0) = rightV (E p) := by
      simp only [supportFn, halfWidth, quadForm, rightV]
      have h : (E p).s11 * 1 ^ 2 + 2 * (E p).s12 * 1 * 0 + (E p).s22 * 0 ^ 2 = (E p).s11 := by ring
      rw [h]; ring
    rw [hs1] at h; linarith only [h]
  have hz1_le_v : z.1 ≤ rightV (E v) := le_trans hz1_le_p hVle
  -- `z.1 - 1 ∈ m_T` from `st T z.1 = 1`
  have hz1_fin : IsFinite z.1 := by
    have h1 := dot_le_supportFn T (E p) hz_p (-1, 0)
    have hs2 : (E p).supportFn (-1, 0) ≤ 1 + η := (hDiam_x p).2.2.2
    have hη1 : η ≤ 1 := by have h := hη_inf 1 one_pos; rwa [abs_of_nonneg hη_nn, map_one] at h
    have hV2 : rightV (E p) ≤ 2 := by
      have h := abs_le.1 ((hS11_all p).2.1 1 one_pos); rw [map_one] at h; linarith only [h.2]
    refine ⟨2, ?_⟩
    rw [map_ofNat, abs_le]; constructor <;> linarith only [h1, hs2, hη1, hz1_le_p, hV2]
  have hz1_inf : IsInfinitesimal (z.1 - 1) := by
    have h := hz1_fin.isInfinitesimal_sub_st; rwa [hst1, map_one] at h
  have hu_inf : IsInfinitesimal (rightV (E v) - z.1) := by
    have : rightV (E v) - z.1 = (rightV (E v) - 1) - (z.1 - 1) := by ring
    rw [this]; exact (hS11_all v).2.1.sub hz1_inf
  rcases lt_or_eq_of_le hz1_le_v with hz1_lt | hz1_eq
  · -- Case `z.1 < rightV (E v)`: exit slice at `X = z.1` separates `z ∉ E v` via `exitSlope`!
    have hlo_v : (E v).cx - sqrtU T (E v).s11 ≤ z.1 :=
      cx_sub_sqrt_le_of_rightV_sub_inf (E v) (hS11_all v).1 hu_inf
    have hnot_Icc : ¬ (exitL (E v) z.1 ≤ z.2 ∧ z.2 ≤ exitU (E v) z.1) := by
      rwa [← mem_toSet_vertical_iff (E v) hlo_v (le_of_lt hz1_lt) z.2]
    by_cases hlt_L : z.2 < exitL (E v) z.1
    · obtain ⟨hs_pos, hG_eq, _, _, hs_lo⟩ := exitSlope_props (E v) (hS11_all v).1 (hBeta_all v) (sub_pos.2 hz1_lt) hu_inf
      refine ⟨exitSlope (E v) z.1, hs_lo, ?_⟩
      have hdot := dot_le_supportFn T (E p) hz_p (1, -exitSlope (E v) z.1)
      rw [← suppG_eq_supportFn] at hdot
      rw [hG_eq]
      have hm := mul_lt_mul_of_pos_left hlt_L hs_pos
      linarith only [hdot, hm]
    · push Not at hlt_L
      have hgt_U : exitU (E v) z.1 < z.2 := lt_of_not_ge fun hle => hnot_Icc ⟨hlt_L, hle⟩
      -- Reflect in `Y`: `exitL (reflectY (E v)) z.1 = -exitU (E v) z.1`
      let ev' := reflectY (E v)
      have hs11' : IsInfinitesimal (ev'.s11 - 1) := by rw [(reflectY_fields (E v)).2.2.1]; exact (hS11_all v).1
      have hbeta' : IsFinite (ev'.s12 / ev'.s11 * sqrtU T (kappaU ev')) := by
        obtain ⟨_, _, hs11, hs12, _, _, _⟩ := reflectY_fields (E v)
        rw [hs11, hs12, reflectY_kappaU, neg_div, neg_mul]; exact (hBeta_all v).neg
      have hu_pos' : 0 < rightV ev' - z.1 := by rw [reflectY_rightV]; exact sub_pos.2 hz1_lt
      have hu_inf' : IsInfinitesimal (rightV ev' - z.1) := by rw [reflectY_rightV]; exact hu_inf
      obtain ⟨hs_pos, hG_eq, _, _, hs_lo⟩ := exitSlope_props ev' hs11' hbeta' hu_pos' hu_inf'
      refine ⟨-exitSlope ev' z.1, ?_, ?_⟩
      · rw [reflectY_kappaU] at hs_lo
        exact ⟨hs_lo.1, by rw [neg_div]; exact hs_lo.2.neg⟩
      · have hdot := dot_le_supportFn T (E p) hz_p (1, -(-exitSlope ev' z.1))
        rw [← suppG_eq_supportFn] at hdot
        have hL_ref : exitL ev' z.1 = -exitU (E v) z.1 := by
          obtain ⟨hcx, hcy, hs11, hs12, _, hd, _⟩ := reflectY_fields (E v)
          dsimp only [ev']; simp only [exitL, exitU, hcx, hcy, hs11, hs12, hd]; ring
        have hG_ev : suppG (E v) (-exitSlope ev' z.1) = z.1 + exitSlope ev' z.1 * exitU (E v) z.1 := by
          have : suppG (E v) (-exitSlope ev' z.1) = suppG ev' (exitSlope ev' z.1) := (reflectY_suppG (E v) _).symm
          rw [this, hG_eq, hL_ref]; ring
        rw [hG_ev]
        have hm := mul_lt_mul_of_pos_left hgt_U hs_pos
        linarith only [hdot, hm]
  · -- Case `z.1 = rightV (E v)`: then `V(p) = V(v)` and `z.2 = Y_*(p) ≠ Y_*(v)`, so tiny slope separates!
    have hVeq : rightV (E p) = rightV (E v) := le_antisymm hVle (by linarith only [hz1_le_p, hz1_eq])
    have hz2_eq_p : z.2 = rightY (E p) := by
      have h := (mem_toSet_iff_vertical_slice (E p) z).1 hz_p
      have hx_eq : (z.1 - (E p).cx) ^ 2 / (E p).s11 = 1 := by
        have : z.1 - (E p).cx = sqrtU T (E p).s11 := by simp only [rightV] at hVeq hz1_eq; linarith only [hVeq, hz1_eq]
        rw [this, sqrtU_sq T (le_of_lt (E p).hs11), div_self (ne_of_gt (E p).hs11)]
      rw [hx_eq] at h
      have hsq0 : (z.2 - ((E p).cy + (E p).s12 / (E p).s11 * (z.1 - (E p).cx))) ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right (by linarith only [h]) (div_pos (E p).hs11 (E p).det_pos)
      have h0 : z.2 - ((E p).cy + (E p).s12 / (E p).s11 * (z.1 - (E p).cx)) = 0 :=
        sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))
      have hrew : (E p).s12 / (E p).s11 * (z.1 - (E p).cx) = (E p).s12 / sqrtU T (E p).s11 := by
        set ap := sqrtU T (E p).s11
        have hap_sq : ap ^ 2 = (E p).s11 := sqrtU_sq T (le_of_lt (E p).hs11)
        have hzx : z.1 - (E p).cx = ap := by simp only [rightV] at hVeq hz1_eq; dsimp only [ap]; linarith only [hVeq, hz1_eq]
        rw [hzx, ← hap_sq]; field_simp [ne_of_gt (sqrtU_pos T (E p).hs11)]
      simp only [rightY]; linarith only [h0, hrew]
    have hY_ne : rightY (E v) ≠ rightY (E p) := by
      intro heq; apply hz_v
      rw [mem_toSet_iff_vertical_slice (E v) z]
      have hx_eq : z.1 - (E v).cx = sqrtU T (E v).s11 := by simp only [rightV] at hz1_eq; linarith only [hz1_eq]
      have h1 : (z.1 - (E v).cx) ^ 2 / (E v).s11 = 1 := by
        rw [hx_eq, sqrtU_sq T (le_of_lt (E v).hs11), div_self (ne_of_gt (E v).hs11)]
      have h2 : z.2 - ((E v).cy + (E v).s12 / (E v).s11 * (z.1 - (E v).cx)) = 0 := by
        have hrew : (E v).s12 / (E v).s11 * (z.1 - (E v).cx) = (E v).s12 / sqrtU T (E v).s11 := by
          set av := sqrtU T (E v).s11
          have hav_sq : av ^ 2 = (E v).s11 := sqrtU_sq T (le_of_lt (E v).hs11)
          rw [hx_eq]; change (E v).s12 / (E v).s11 * av = (E v).s12 / av
          rw [← hav_sq]; field_simp [ne_of_gt (sqrtU_pos T (E v).hs11)]
        rw [hz2_eq_p, ← heq, hrew]; simp only [rightY]; ring
      rw [h1, h2]; norm_num
    set dY := rightY (E v) - rightY (E p)
    have hdY_ne : dY ≠ 0 := sub_ne_zero.2 hY_ne
    have hκv : 0 < kappaU (E v) := kappaU_pos (E v)
    set t := min (1 : T.carrier) (kappaU (E v) * |dY| / 2)
    have ht_pos : 0 < t := lt_min one_pos (div_pos (mul_pos hκv (abs_pos.2 hdY_ne)) two_pos)
    set s := if 0 < dY then t else -t
    have hs_abs : |s| = t := by simp only [s]; split_ifs; exact abs_of_pos ht_pos; rw [abs_neg, abs_of_pos ht_pos]
    have hdYs : dY * s = |dY| * t := by
      simp only [s]; split_ifs with h
      · rw [abs_of_pos h]
      · push Not at h; rw [abs_of_neg (lt_of_le_of_ne h hdY_ne)]; ring
    -- `s ≪ sqrt(κ(v))` since `|s| ≤ 1` and `κ(v)` is infinite (because `Area(E v) ∈ m_T`!)
    have hs_lo : IsLittleO s (sqrtU T (kappaU (E v))) := by
      refine ⟨ne_of_gt (sqrtU_pos T hκv), ?_⟩
      intro ε hε
      have hpi : 0 < piU T := piU_pos T
      have hdet_eq : (E v).det = ((E v).area / piU T) ^ 2 := by
        rw [area, mul_div_cancel_left₀ _ (ne_of_gt hpi), sqrtU_sq T (le_of_lt (E v).det_pos)]
      have hAb := hA_inf v (Real.pi * ε / 8) (by positivity)
      rw [abs_of_pos (E v).area_pos] at hAb
      have hAb_sq : ((E v).area) ^ 2 ≤ (ofReal T (Real.pi * ε / 8)) ^ 2 := by nlinarith [(E v).area_pos]
      have hrhs : (ofReal T (Real.pi * ε / 8)) ^ 2 = (piU T) ^ 2 * (ofReal T ε) ^ 2 / 64 := by
        rw [← map_pow, div_pow, mul_pow, map_div₀, map_mul, map_pow, map_pow,
            show (8 : ℝ) ^ 2 = ((64 : ℕ) : ℝ) by norm_num, ofReal_natCast]; rfl
      rw [hrhs] at hAb_sq
      have hdet_le : (E v).det ≤ (ofReal T ε) ^ 2 / 64 := by
        rw [hdet_eq, div_pow, div_le_iff₀ (pow_pos hpi 2)]
        have : (ofReal T ε) ^ 2 / 64 * (piU T) ^ 2 = (piU T) ^ 2 * (ofReal T ε) ^ 2 / 64 := by ring
        linarith only [hAb_sq, this]
      have ha_ge : (1 / 2 : T.carrier) ≤ sqrtU T (E v).s11 := le_trans (by linarith only [ha0_ge]) (hS11_all v).2.2.1
      have hcub : (1 / 8 : T.carrier) ≤ (sqrtU T (E v).s11) ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : T.carrier) ≤ 1 / 2) ha_ge 3
        linarith only [this, show (1 / 2 : T.carrier) ^ 3 = 1 / 8 by norm_num]
      have hsq_le : (1 : T.carrier) ^ 2 ≤ (ofReal T ε * sqrtU T (kappaU (E v))) ^ 2 := by
        rw [mul_pow, sqrtU_sq T (le_of_lt hκv), one_pow]
        simp only [kappaU]
        rw [← mul_div_assoc, one_le_div (mul_pos two_pos (E v).det_pos)]
        have h1 : 2 * (E v).det ≤ (ofReal T ε) ^ 2 / 32 := by linarith only [hdet_le]
        have h2 : (ofReal T ε) ^ 2 * (1 / 8 : T.carrier) ≤ (ofReal T ε) ^ 2 * (sqrtU T (E v).s11) ^ 3 :=
          mul_le_mul_of_nonneg_left hcub (sq_nonneg _)
        linarith only [h1, h2, sq_nonneg (ofReal T ε)]
      have hεT : 0 < ofReal T ε := by simpa [map_zero] using (ofReal_lt_iff T).2 hε
      have h1le : (1 : T.carrier) ≤ ofReal T ε * sqrtU T (kappaU (E v)) := by
        have hrt := sqrtU_le_sqrtU T hsq_le
        rwa [sqrtU_sq_eq_abs, sqrtU_sq_eq_abs, abs_one, abs_of_pos (mul_pos hεT (sqrtU_pos T hκv))] at hrt
      rw [abs_div, hs_abs, abs_of_pos (sqrtU_pos T hκv), div_le_iff₀ (sqrtU_pos T hκv)]
      exact le_trans (min_le_left _ _) h1le
    refine ⟨s, hs_lo, ?_⟩
    have h0v : IsLittleO (0 : T.carrier) (sqrtU T (kappaU (E v))) :=
      ⟨ne_of_gt (sqrtU_pos T hκv), by simp [isInfinitesimal_zero]⟩
    have htv := (suppG_taylor_bounds (E v) (hS11_all v).1 (hBeta_all v) h0v hs_lo (ε := 1) one_pos).2
    have hcp := suppG_convex (E p) 0 s
    rw [suppG_zero, suppG'_zero, sub_zero] at htv hcp; rw [map_one] at htv
    have hs_sq : s ^ 2 = t ^ 2 := by rw [← sq_abs, hs_abs]
    have hbound : (1 + 1 : T.carrier) * t ^ 2 / (4 * kappaU (E v)) ≤ |dY| * t / 4 := by
      rw [div_le_div_iff₀ (mul_pos (by norm_num : (0 : T.carrier) < 4) hκv) (by norm_num)]
      have hm := mul_le_mul_of_nonneg_left (min_le_right (1 : T.carrier) (kappaU (E v) * |dY| / 2))
        (mul_nonneg (by norm_num : (0 : T.carrier) ≤ 8) (le_of_lt ht_pos))
      linarith only [hm, show (1 + 1 : T.carrier) * t ^ 2 * 4 = 8 * t * t by ring,
        show 8 * t * (kappaU (E v) * |dY| / 2) = |dY| * t * (4 * kappaU (E v)) by ring]
    have hpos_dYt : 0 < |dY| * t := mul_pos (abs_pos.2 hdY_ne) ht_pos
    have hdiff : suppG (E v) s - suppG (E p) s ≤ -(|dY| * t) + (1 + 1) * t ^ 2 / (4 * kappaU (E v)) := by
      rw [← hdYs, ← hs_sq]; simp only [dY]; linarith only [htv, hcp, hVeq]
    linarith only [hdiff, hbound, hpos_dYt]

end FullDiamFamily

end EllipseOrders.Proofs
