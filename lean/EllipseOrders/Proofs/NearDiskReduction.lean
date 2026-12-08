module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Defs.Core
public import EllipseOrders.Defs.Projective
public import EllipseOrders.Proofs.ProductRamsey
public import EllipseOrders.Proofs.EllipseHelpers
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Section 6 Real-Field Near-Disk Reduction, `Trig_{≤ 2}(S¹)` Perturbation, & Main Assembly (`C20`, `C21`, `C23`)

Unconditional pure-`ℝ` proofs of:
- `thm_1_1_trig2_to_neardisk_proved` (`C21`): perturbation reduction from arbitrary
  `[N₀]^4 ↪ (Trig_{≤ 2}(S¹), ≤_pt)` to near-disk planar ellipses `d_H ≤ η`.
- `thm_6_3_near_disk_reduction_of` (`C20`, parameterized on `C19` `lem_6_1_boost_area`):
  real-field refutation of Case I (`d_H ≤ 10⁻⁴`) from any finite Case-II threshold `M_exp ≥ 2`.
- `thm_1_1_main_of` (`C23` assembly): combines `C04`, `C14`, `C20`, `C21`, `C22` to prove
  the full Main Theorem 1.1(1)--(3) over `ℝ`.
-/

namespace EllipseOrders.Proofs

open EllipseOrders

private lemma uStereo_unit (w : ℝ) : (uStereo w).1 ^ 2 + (uStereo w).2 ^ 2 = 1 := by
  dsimp [uStereo]
  have hne : 1 + w ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma boostPoint_injOn_unitDisk (ρ : ℝ) (hρ : 0 < ρ) :
    Set.InjOn (boostPoint ρ) unitDisk2D := by
  intro p hp q hq heq
  let a := (ρ⁻¹ + ρ) / 2
  let b := (ρ⁻¹ - ρ) / 2
  have hden_p : 0 < a - b * p.2 := by
    have hp2 : -1 ≤ p.2 ∧ p.2 ≤ 1 := by
      have hmem : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp
      constructor <;> nlinarith [sq_nonneg p.1]
    have hid : a - b * p.2 = ((1 - p.2) / 2) * ρ⁻¹ + ((1 + p.2) / 2) * ρ := by
      dsimp [a, b]; ring
    have hρinv : 0 < ρ⁻¹ := inv_pos.mpr hρ
    rw [hid]
    by_cases h1 : p.2 = 1
    · rw [h1]; linarith
    · have hlt : 0 < (1 - p.2) / 2 := by have : p.2 < 1 := lt_of_le_of_ne hp2.2 h1; linarith
      nlinarith
  have hden_q : 0 < a - b * q.2 := by
    have hq2 : -1 ≤ q.2 ∧ q.2 ≤ 1 := by
      have hmem : q.1 ^ 2 + q.2 ^ 2 ≤ 1 := hq
      constructor <;> nlinarith [sq_nonneg q.1]
    have hid : a - b * q.2 = ((1 - q.2) / 2) * ρ⁻¹ + ((1 + q.2) / 2) * ρ := by
      dsimp [a, b]; ring
    have hρinv : 0 < ρ⁻¹ := inv_pos.mpr hρ
    rw [hid]
    by_cases h1 : q.2 = 1
    · rw [h1]; linarith
    · have hlt : 0 < (1 - q.2) / 2 := by have : q.2 < 1 := lt_of_le_of_ne hq2.2 h1; linarith
      nlinarith
  have h1 : p.1 / (a - b * p.2) = q.1 / (a - b * q.2) := congrArg Prod.fst heq
  have h2 : (a * p.2 - b) / (a - b * p.2) = (a * q.2 - b) / (a - b * q.2) := congrArg Prod.snd heq
  have ha2b2 : a ^ 2 - b ^ 2 = 1 := by
    dsimp [a, b]; have hρne : ρ ≠ 0 := ne_of_gt hρ; field_simp; ring
  have h2' := (div_eq_div_iff (ne_of_gt hden_p) (ne_of_gt hden_q)).mp h2
  have hpq2 : p.2 = q.2 := by nlinarith
  rw [hpq2] at h1
  have hpq1 : p.1 = q.1 := by
    have := (div_eq_div_iff (ne_of_gt hden_q) (ne_of_gt hden_q)).mp h1
    nlinarith
  exact Prod.ext hpq1 hpq2

/-- Bottom-normalization distortion bound: if `eBot ⊆ e ⊆ B²_ℝ` and `eBot` is `nearDisk (1/10000)`,
then `(eBot.northNorm e).supportFn (cos α, sin α) ≤ 1 + 1/2000`. -/
private lemma northNorm_bot_support_ub {eBot e : ShapeEllipse}
    (hsub : eBot.toSet ⊆ e.toSet) (heB : e.toSet ⊆ unitDisk2D)
    (hnearBot : eBot.nearDisk (1 / 10000)) (α : ℝ) :
    (eBot.northNorm e).supportFn (Real.cos α, Real.sin α) ≤ 1 + 1 / 2000 := by
  let m11 := Real.sqrt (eBot.s22 / eBot.det)
  let m12 := -eBot.s12 / Real.sqrt (eBot.s22 * eBot.det)
  let m22 := 1 / Real.sqrt eBot.s22
  let u : ℝ × ℝ := (Real.cos α, Real.sin α)
  let v : ℝ × ℝ := (m11 * u.1, m12 * u.1 + m22 * u.2)
  have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  have hwBot_v : eBot.halfWidth v = 1 := by
    have h1 : (eBot.northNorm eBot).halfWidth u = 1 := by
      have hs1 : (eBot.northNorm eBot).toSet ⊆ unitDiskEllipse.toSet := by
        rw [eBot.northNorm_self, unitDiskEllipse_toSet]
      have hs2 : unitDiskEllipse.toSet ⊆ (eBot.northNorm eBot).toSet := by
        rw [eBot.northNorm_self, unitDiskEllipse_toSet]
      have hle := ShapeEllipse.subset_halfWidth_le hs1 u
      have hge := ShapeEllipse.subset_halfWidth_le hs2 u
      have huw : unitDiskEllipse.halfWidth u = 1 := by
        simp [unitDiskEllipse, ShapeEllipse.halfWidth, hu]
      linarith
    have h2 : (eBot.northNorm eBot).halfWidth u = eBot.halfWidth v := by
      rw [ShapeEllipse.halfWidth_eq_avg, ShapeEllipse.halfWidth_eq_avg]
      dsimp [ShapeEllipse.northNorm]
      rw [ShapeEllipse.affineMap_supportFn, ShapeEllipse.affineMap_supportFn]
      have harg1 : (m11 * u.1 + 0 * u.2, m12 * u.1 + m22 * u.2) = v := by ext <;> simp [v]
      have harg2 : (m11 * -u.1 + 0 * -u.2, m12 * -u.1 + m22 * -u.2) = (-v.1, -v.2) := by
        ext <;> dsimp [v] <;> ring
      rw [harg1, harg2]; ring
    linarith
  have haMinBot : 1 - (1 / 10000 : ℝ) ≤ eBot.aMin := by
    obtain ⟨w, hw, _, hmin⟩ := eBot.exists_principal_axes
    let β := if 0 ≤ w.1 then Real.arccos (-w.2) else -Real.arccos (-w.2)
    have hx' : -1 ≤ -w.2 ∧ -w.2 ≤ 1 := by constructor <;> nlinarith [sq_nonneg w.1]
    have hcos : Real.cos β = -w.2 := by
      dsimp [β]; split_ifs
      · exact Real.cos_arccos hx'.1 hx'.2
      · rw [Real.cos_neg]; exact Real.cos_arccos hx'.1 hx'.2
    have hsin : Real.sin β = w.1 := by
      dsimp [β]; split_ifs with h1
      · rw [Real.sin_arccos]; have : 1 - (-w.2) ^ 2 = w.1 ^ 2 := by nlinarith
        rw [this, Real.sqrt_sq h1]
      · rw [Real.sin_neg, Real.sin_arccos]; have h1' : 0 ≤ -w.1 := by linarith
        have : 1 - (-w.2) ^ 2 = (-w.1) ^ 2 := by nlinarith
        rw [this, Real.sqrt_sq h1']; ring
    have hn1 := abs_le.mp (hnearBot β)
    have hn2 := hnearBot (β + Real.pi)
    rw [Real.cos_add_pi, Real.sin_add_pi, abs_le] at hn2
    rw [← hmin, ← hcos, ← hsin, ShapeEllipse.halfWidth_eq_avg]
    linarith
  have hv_ne : v.1 ^ 2 + v.2 ^ 2 ≠ 0 := by
    intro h0
    have hv1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have hv2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have : eBot.halfWidth v = 0 := by simp [ShapeEllipse.halfWidth, hv1, hv2]
    linarith
  let r := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hv_ne))
  have hr_sq : r ^ 2 = v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hunit_v : (v.1 / r) ^ 2 + (v.2 / r) ^ 2 = 1 := by
    have hrne : r ≠ 0 := ne_of_gt hr_pos
    have h1 : (v.1 / r) ^ 2 + (v.2 / r) ^ 2 = (v.1 ^ 2 + v.2 ^ 2) / r ^ 2 := by ring
    rw [h1, ← hr_sq, div_self (pow_ne_zero 2 hrne)]
  have hr_le : r ≤ 2 := by
    have h1 : eBot.aMin ≤ eBot.halfWidth (v.1 / r, v.2 / r) :=
      (eBot.aMin_le_halfWidth_le_aMax hunit_v).1
    have h2 : eBot.halfWidth v = r * eBot.halfWidth (v.1 / r, v.2 / r) := by
      have hv_eq : v = (r * (v.1 / r), r * (v.2 / r)) := by
        have hrne : r ≠ 0 := ne_of_gt hr_pos; ext <;> dsimp <;> field_simp
      conv_lhs => rw [hv_eq]
      exact eBot.halfWidth_smul (le_of_lt hr_pos) (v.1 / r, v.2 / r)
    nlinarith
  have hdiff : (eBot.northNorm e).supportFn u - 1 =
      r * (e.supportFn (v.1 / r, v.2 / r) - eBot.supportFn (v.1 / r, v.2 / r)) := by
    have hbot1 : (eBot.northNorm eBot).supportFn u = 1 := by
      have hs1 : (eBot.northNorm eBot).toSet ⊆ unitDiskEllipse.toSet := by
        rw [eBot.northNorm_self, unitDiskEllipse_toSet]
      have hs2 : unitDiskEllipse.toSet ⊆ (eBot.northNorm eBot).toSet := by
        rw [eBot.northNorm_self, unitDiskEllipse_toSet]
      have h1 := (ShapeEllipse.subset_iff_supportFn_le _ _).mp hs1 u
      have h2 := (ShapeEllipse.subset_iff_supportFn_le _ _).mp hs2 u
      rw [unitDiskEllipse_supportFn u hu] at h1 h2; linarith
    have hd1 : (eBot.northNorm e).supportFn u - (eBot.northNorm eBot).supportFn u =
        e.supportFn v - eBot.supportFn v := by
      dsimp [ShapeEllipse.northNorm]
      rw [ShapeEllipse.affineMap_supportFn, ShapeEllipse.affineMap_supportFn]
      have harg : (m11 * u.1 + 0 * u.2, m12 * u.1 + m22 * u.2) = v := by ext <;> simp [v]
      rw [harg]; ring
    have hv_eq : v = (r * (v.1 / r), r * (v.2 / r)) := by
      have hrne : r ≠ 0 := ne_of_gt hr_pos; ext <;> dsimp <;> field_simp
    rw [← hbot1, hd1]
    conv_lhs => rw [hv_eq]
    rw [e.supportFn_smul (le_of_lt hr_pos) (v.1 / r, v.2 / r),
      eBot.supportFn_smul (le_of_lt hr_pos) (v.1 / r, v.2 / r)]
    ring
  have hvr : e.supportFn (v.1 / r, v.2 / r) - eBot.supportFn (v.1 / r, v.2 / r) ≤ 1 / 10000 := by
    let γ := if 0 ≤ v.2 / r then Real.arccos (v.1 / r) else -Real.arccos (v.1 / r)
    have hx' : -1 ≤ v.1 / r ∧ v.1 / r ≤ 1 := by constructor <;> nlinarith [sq_nonneg (v.2 / r)]
    have hcos : Real.cos γ = v.1 / r := by
      dsimp [γ]; split_ifs
      · exact Real.cos_arccos hx'.1 hx'.2
      · rw [Real.cos_neg]; exact Real.cos_arccos hx'.1 hx'.2
    have hsin : Real.sin γ = v.2 / r := by
      dsimp [γ]; split_ifs with h1
      · rw [Real.sin_arccos]; have : 1 - (v.1 / r) ^ 2 = (v.2 / r) ^ 2 := by nlinarith
        rw [this, Real.sqrt_sq h1]
      · rw [Real.sin_neg, Real.sin_arccos]; have h1' : 0 ≤ -(v.2 / r) := by linarith
        have : 1 - (v.1 / r) ^ 2 = (-(v.2 / r)) ^ 2 := by nlinarith
        rw [this, Real.sqrt_sq h1']; ring
    have h1 : e.supportFn (Real.cos γ, Real.sin γ) ≤ 1 :=
      (ShapeEllipse.subset_unitDisk_iff e).mp heB γ
    have h2 := (abs_le.mp (hnearBot γ)).1
    rw [← hcos, ← hsin]; linarith
  have hnn : 0 ≤ e.supportFn (v.1 / r, v.2 / r) - eBot.supportFn (v.1 / r, v.2 / r) := by
    have := (ShapeEllipse.subset_iff_supportFn_le eBot e).mp hsub (v.1 / r, v.2 / r)
    linarith
  nlinarith

/-! ### C21: Theorem 1.1(2) Perturbation Reduction (`Trig_{≤ 2}(S¹)` → Near-Disk Ellipses) -/

private lemma sqrt_one_add_approx {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.sqrt (1 + t) - (1 + t / 2)| ≤ t ^ 2 := by
  have h1 : 1 / 2 ≤ 1 + t := by rw [abs_le] at ht; linarith
  have h2 : 0 ≤ 1 + t := by linarith
  have h3 : 0 ≤ 1 + t / 2 := by rw [abs_le] at ht; linarith
  have hsq : Real.sqrt (1 + t) ^ 2 = 1 + t := Real.sq_sqrt h2
  have hpos : 1 ≤ Real.sqrt (1 + t) + (1 + t / 2) := by
    have hlo : (1 / 2 : ℝ) ≤ Real.sqrt (1 + t) := by
      have : (1 / 2 : ℝ) ^ 2 ≤ 1 + t := by nlinarith
      exact Real.le_sqrt_of_sq_le this
    rw [abs_le] at ht
    linarith
  have hprod : (Real.sqrt (1 + t) - (1 + t / 2)) * (Real.sqrt (1 + t) + (1 + t / 2)) =
      -(t ^ 2 / 4) := by
    nlinarith [hsq]
  have habs_eq : |Real.sqrt (1 + t) - (1 + t / 2)| * (Real.sqrt (1 + t) + (1 + t / 2)) =
      t ^ 2 / 4 := by
    have hnn : 0 ≤ Real.sqrt (1 + t) + (1 + t / 2) := by linarith
    calc |Real.sqrt (1 + t) - (1 + t / 2)| * (Real.sqrt (1 + t) + (1 + t / 2))
        = |Real.sqrt (1 + t) - (1 + t / 2)| * |Real.sqrt (1 + t) + (1 + t / 2)| := by
            rw [abs_of_nonneg hnn]
      _ = |(Real.sqrt (1 + t) - (1 + t / 2)) * (Real.sqrt (1 + t) + (1 + t / 2))| := by
            rw [← abs_mul]
      _ = |-(t ^ 2 / 4)| := by rw [hprod]
      _ = t ^ 2 / 4 := by rw [abs_neg, abs_of_nonneg (by positivity)]
  nlinarith [abs_nonneg (Real.sqrt (1 + t) - (1 + t / 2)), sq_nonneg t]

/-- Normalization distortion bound: if `e ⊆ eTop ⊆ B²_ℝ` and both are `nearDisk η` (`η ≤ 1/4`),
then `eTop.northNorm e ⊆ B²_ℝ` and `(eTop.northNorm e).nearDisk (2 * η / (1 - η))`. -/
private lemma northNorm_nearDisk_of_nearDisk {eTop e : ShapeEllipse} {η : ℝ}
    (_hη0 : 0 ≤ η) (hη : η ≤ 1 / 4)
    (hsub : e.toSet ⊆ eTop.toSet) (htopB : eTop.toSet ⊆ unitDisk2D)
    (hnearTop : eTop.nearDisk η) (hnearE : e.nearDisk η) :
    (eTop.northNorm e).toSet ⊆ unitDisk2D ∧
    (eTop.northNorm e).nearDisk (η / (1 - η)) := by
  have hsubB : (eTop.northNorm e).toSet ⊆ unitDisk2D := by
    rw [← eTop.northNorm_self]
    exact (ShapeEllipse.northNorm_subset_iff eTop e eTop).mpr hsub
  refine ⟨hsubB, fun θ => ?_⟩
  have hup : (eTop.northNorm e).supportFn (Real.cos θ, Real.sin θ) ≤ 1 :=
    (ShapeEllipse.subset_unitDisk_iff _).mp hsubB θ
  -- Pull back `1 - h_{northNorm e}(u) = (h_{eTop}(v) - h_e(v))` where `v = Mᵀ u`
  -- Since `1 = h_{northNorm eTop}(u) = ⟨t, u⟩ + h_{eTop}(v)`, we have
  -- `1 - h_{northNorm e}(u) = h_{eTop}(v) - h_e(v) = ‖v‖ * (h_{eTop}(v/‖v‖) - h_e(v/‖v‖))`.
  -- Moreover, `‖v‖ ≤ 1 / eTop.aMin ≤ 1 / (1 - η)` because `vᵀ Σ_top v = uᵀ (M Σ_top Mᵀ) u = ‖u‖² = 1`!
  let m11 := Real.sqrt (eTop.s22 / eTop.det)
  let m12 := -eTop.s12 / Real.sqrt (eTop.s22 * eTop.det)
  let m22 := 1 / Real.sqrt eTop.s22
  let u : ℝ × ℝ := (Real.cos θ, Real.sin θ)
  let v : ℝ × ℝ := (m11 * u.1, m12 * u.1 + m22 * u.2)
  have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  -- Compute `eTop.halfWidth v = (eTop.northNorm eTop).halfWidth u = 1`:
  have hwTop_v : eTop.halfWidth v = 1 := by
    have h1 := eTop.northNorm_self
    have h2 : (eTop.northNorm eTop).halfWidth u = 1 := by
      have hsub1 : (eTop.northNorm eTop).toSet ⊆ unitDiskEllipse.toSet := by
        rw [h1, unitDiskEllipse_toSet]
      have hsub2 : unitDiskEllipse.toSet ⊆ (eTop.northNorm eTop).toSet := by
        rw [h1, unitDiskEllipse_toSet]
      have hle := ShapeEllipse.subset_halfWidth_le hsub1 u
      have hge := ShapeEllipse.subset_halfWidth_le hsub2 u
      have huw : unitDiskEllipse.halfWidth u = 1 := by
        simp [unitDiskEllipse, ShapeEllipse.halfWidth, hu]
      linarith
    have h3 : (eTop.northNorm eTop).halfWidth u = eTop.halfWidth v := by
      rw [ShapeEllipse.halfWidth_eq_avg, ShapeEllipse.halfWidth_eq_avg]
      dsimp [ShapeEllipse.northNorm]
      rw [ShapeEllipse.affineMap_supportFn, ShapeEllipse.affineMap_supportFn]
      have harg1 : (m11 * u.1 + 0 * u.2, m12 * u.1 + m22 * u.2) = v := by ext <;> simp [v]
      have harg2 : (m11 * -u.1 + 0 * -u.2, m12 * -u.1 + m22 * -u.2) = (-v.1, -v.2) := by
        ext <;> dsimp [v] <;> ring
      rw [harg1, harg2]
      ring
    linarith
  -- Since `eTop.aMin * ‖v‖ ≤ eTop.halfWidth v = 1` and `1 - η ≤ eTop.aMin`, we get `‖v‖ ≤ 1 / (1 - η)`!
  have haMinTop : 1 - η ≤ eTop.aMin := by
    obtain ⟨w, hw, _, hmin⟩ := eTop.exists_principal_axes
    have hwperp : (-w.2) ^ 2 + w.1 ^ 2 = 1 := by nlinarith
    -- Pick angle `α` for `(-w.2, w.1)` (actually `hnearTop` gives `1 - η ≤ h_{eTop}(u)` on `S¹`!)
    let α := if 0 ≤ w.1 then Real.arccos (-w.2) else -Real.arccos (-w.2)
    have hcos : Real.cos α = -w.2 := by
      have hx : -1 ≤ -w.2 ∧ -w.2 ≤ 1 := by constructor <;> nlinarith [sq_nonneg w.1]
      dsimp [α]; split_ifs
      · exact Real.cos_arccos hx.1 hx.2
      · rw [Real.cos_neg]; exact Real.cos_arccos hx.1 hx.2
    have hsin : Real.sin α = w.1 := by
      have hx : -1 ≤ -w.2 ∧ -w.2 ≤ 1 := by constructor <;> nlinarith [sq_nonneg w.1]
      dsimp [α]; split_ifs with h1
      · rw [Real.sin_arccos]
        have : 1 - (-w.2) ^ 2 = w.1 ^ 2 := by nlinarith
        rw [this, Real.sqrt_sq h1]
      · rw [Real.sin_neg, Real.sin_arccos]
        have h1' : 0 ≤ -w.1 := by linarith
        have : 1 - (-w.2) ^ 2 = (-w.1) ^ 2 := by nlinarith
        rw [this, Real.sqrt_sq h1']; ring
    have hn1 := hnearTop α
    have hn2 := hnearTop (α + Real.pi)
    rw [Real.cos_add_pi, Real.sin_add_pi] at hn2
    rw [abs_le] at hn1 hn2
    rw [← hmin, ← hcos, ← hsin, ShapeEllipse.halfWidth_eq_avg]
    linarith
  have hv_ne : v.1 ^ 2 + v.2 ^ 2 ≠ 0 := by
    intro h0
    have hv1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have hv2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have : eTop.halfWidth v = 0 := by simp [ShapeEllipse.halfWidth, hv1, hv2]
    linarith
  let r := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hv_ne))
  have hr_sq : r ^ 2 = v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hunit_v : (v.1 / r) ^ 2 + (v.2 / r) ^ 2 = 1 := by
    have hrne : r ≠ 0 := ne_of_gt hr_pos
    field_simp; linarith
  have hr_le : r ≤ 1 / (1 - η) := by
    have h1 : eTop.aMin ≤ eTop.halfWidth (v.1 / r, v.2 / r) :=
      (eTop.aMin_le_halfWidth_le_aMax hunit_v).1
    have h2 : eTop.halfWidth v = r * eTop.halfWidth (v.1 / r, v.2 / r) := by
      have hv_eq : v = (r * (v.1 / r), r * (v.2 / r)) := by
        have hrne : r ≠ 0 := ne_of_gt hr_pos
        ext <;> dsimp <;> field_simp
      conv_lhs => rw [hv_eq]
      exact eTop.halfWidth_smul (le_of_lt hr_pos) (v.1 / r, v.2 / r)
    have h1η : 0 < 1 - η := by linarith
    rw [le_div_iff₀ h1η]
    nlinarith
  -- Compute `1 - (eTop.northNorm e).supportFn u = r * (eTop.supportFn (v/r) - e.supportFn (v/r))`:
  have hdiff_eq : 1 - (eTop.northNorm e).supportFn u =
      r * (eTop.supportFn (v.1 / r, v.2 / r) - e.supportFn (v.1 / r, v.2 / r)) := by
    have htop1 : (eTop.northNorm eTop).supportFn u = 1 := by
      have hsub1 : (eTop.northNorm eTop).toSet ⊆ unitDiskEllipse.toSet := by
        rw [eTop.northNorm_self, unitDiskEllipse_toSet]
      have hsub2 : unitDiskEllipse.toSet ⊆ (eTop.northNorm eTop).toSet := by
        rw [eTop.northNorm_self, unitDiskEllipse_toSet]
      have h1 := (ShapeEllipse.subset_iff_supportFn_le _ _).mp hsub1 u
      have h2 := (ShapeEllipse.subset_iff_supportFn_le _ _).mp hsub2 u
      rw [unitDiskEllipse_supportFn u hu] at h1 h2
      linarith
    have hdiff1 : (eTop.northNorm eTop).supportFn u - (eTop.northNorm e).supportFn u =
        eTop.supportFn v - e.supportFn v := by
      dsimp [ShapeEllipse.northNorm]
      rw [ShapeEllipse.affineMap_supportFn, ShapeEllipse.affineMap_supportFn]
      have harg : (m11 * u.1 + 0 * u.2, m12 * u.1 + m22 * u.2) = v := by ext <;> simp [v]
      rw [harg]
      ring
    have hv_eq : v = (r * (v.1 / r), r * (v.2 / r)) := by
      have hrne : r ≠ 0 := ne_of_gt hr_pos
      ext <;> dsimp <;> field_simp
    rw [← htop1, hdiff1]
    conv_lhs => rw [hv_eq]
    rw [eTop.supportFn_smul (le_of_lt hr_pos) (v.1 / r, v.2 / r),
      e.supportFn_smul (le_of_lt hr_pos) (v.1 / r, v.2 / r)]
    ring
  -- Show `eTop.supportFn (v/r) - e.supportFn (v/r) ≤ η` (since `eTop ⊆ B²` gives `h_{eTop} ≤ 1`, and `hnearE` gives `1 - η ≤ h_e`):
  have hvr_diff : eTop.supportFn (v.1 / r, v.2 / r) - e.supportFn (v.1 / r, v.2 / r) ≤ η := by
    let α := if 0 ≤ v.2 / r then Real.arccos (v.1 / r) else -Real.arccos (v.1 / r)
    have hx : -1 ≤ v.1 / r ∧ v.1 / r ≤ 1 := by constructor <;> nlinarith [sq_nonneg (v.2 / r)]
    have hcos : Real.cos α = v.1 / r := by
      dsimp [α]; split_ifs
      · exact Real.cos_arccos hx.1 hx.2
      · rw [Real.cos_neg]; exact Real.cos_arccos hx.1 hx.2
    have hsin : Real.sin α = v.2 / r := by
      dsimp [α]; split_ifs with h1
      · rw [Real.sin_arccos]
        have : 1 - (v.1 / r) ^ 2 = (v.2 / r) ^ 2 := by nlinarith
        rw [this, Real.sqrt_sq h1]
      · rw [Real.sin_neg, Real.sin_arccos]
        have h1' : 0 ≤ -(v.2 / r) := by linarith
        have : 1 - (v.1 / r) ^ 2 = (-(v.2 / r)) ^ 2 := by nlinarith
        rw [this, Real.sqrt_sq h1']; ring
    have h1 : eTop.supportFn (Real.cos α, Real.sin α) ≤ 1 :=
      (ShapeEllipse.subset_unitDisk_iff eTop).mp htopB α
    have h2 := (abs_le.mp (hnearE α)).1
    rw [← hcos, ← hsin]
    linarith
  have h1η : 0 < 1 - η := by linarith
  have hbound : 1 - (eTop.northNorm e).supportFn u ≤ η / (1 - η) := by
    rw [hdiff_eq]
    have hnn : 0 ≤ eTop.supportFn (v.1 / r, v.2 / r) - e.supportFn (v.1 / r, v.2 / r) := by
      have := (ShapeEllipse.subset_iff_supportFn_le e eTop).mp hsub (v.1 / r, v.2 / r)
      linarith
    calc r * (eTop.supportFn (v.1 / r, v.2 / r) - e.supportFn (v.1 / r, v.2 / r))
        ≤ (1 / (1 - η)) * η := mul_le_mul hr_le hvr_diff hnn (le_of_lt (one_div_pos.mpr h1η))
      _ = η / (1 - η) := by ring
  rw [abs_le]
  constructor <;> linarith

/-- C21: Theorem 1.1(2) Perturbation Reduction (`Trig_{≤ 2}(S¹)` to Near-Disk Planar Ellipses). -/
theorem thm_1_1_trig2_to_neardisk_proved (N₀ : ℕ) (η : ℝ) (hN : 0 < N₀) (hη : 0 < η)
    (hTrig : HasTrig2GridEmbedding N₀) :
    HasNearDiskGridEmbedding N₀ η := by
  by_cases hN1 : N₀ = 1
  · subst hN1
    refine ⟨fun _ => unitDiskEllipse,
      fun _ => ⟨by rw [unitDiskEllipse_toSet], unitDiskEllipse_nearDisk η (le_of_lt hη)⟩,
      fun x y => ?_⟩
    have hxy : x = y := funext fun i => Subsingleton.elim _ _
    simp [hxy]
  · have hN2 : 2 ≤ N₀ := by omega
    obtain ⟨f, hf⟩ := hTrig
    -- Collect incomparable pairs in `[N₀]^4`:
    let Inc : Finset ((Fin 4 → Fin N₀) × (Fin 4 → Fin N₀)) :=
      Finset.univ.filter (fun p => ¬ p.1 ≤ p.2)
    have hInc_ne : Inc.Nonempty := by
      let x₀ : Fin 4 → Fin N₀ := fun _ => ⟨0, hN⟩
      let x₁ : Fin 4 → Fin N₀ := fun _ => ⟨1, by omega⟩
      refine ⟨(x₁, x₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hle => ?_⟩⟩
      have := hle 0
      change 1 ≤ 0 at this
      omega
    have hgap_ex : ∀ p : (Fin 4 → Fin N₀) × (Fin 4 → Fin N₀),
        ¬ p.1 ≤ p.2 → ∃ θ : ℝ, trig2Eval (f p.2) θ < trig2Eval (f p.1) θ := by
      intro p hp
      have hnot : ¬ trig2Le (f p.1) (f p.2) := fun h => hp ((hf p.1 p.2).mpr h)
      unfold trig2Le at hnot
      push Not at hnot
      exact hnot
    classical
    let θwit (p : (Fin 4 → Fin N₀) × (Fin 4 → Fin N₀)) : ℝ :=
      if h : ¬ p.1 ≤ p.2 then Classical.choose (hgap_ex p h) else 0
    have hθwit_pos : ∀ p ∈ Inc, 0 < trig2Eval (f p.1) (θwit p) - trig2Eval (f p.2) (θwit p) := by
      intro p hp
      have hnot : ¬ p.1 ≤ p.2 := (Finset.mem_filter.mp hp).2
      dsimp [θwit]
      simp only [hnot]
      exact sub_pos.mpr (Classical.choose_spec (hgap_ex p hnot))
    let γ₀ : ℝ := Inc.inf' hInc_ne (fun p => trig2Eval (f p.1) (θwit p) - trig2Eval (f p.2) (θwit p))
    have hγ₀_pos : 0 < γ₀ := by
      dsimp [γ₀]
      rw [Finset.lt_inf'_iff]
      exact hθwit_pos
    let δ₀ : ℝ := γ₀ / (16 * (N₀ : ℝ))
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN
    have hδ₀_pos : 0 < δ₀ := div_pos hγ₀_pos (by positivity)
    -- Strictly-gapped shift `fShift(x) = f(x) + δ₀ (x₀ + x₁ + x₂ + x₃)`:
    let rk (x : Fin 4 → Fin N₀) : ℝ :=
      ((x 0).1 : ℝ) + ((x 1).1 : ℝ) + ((x 2).1 : ℝ) + ((x 3).1 : ℝ)
    let fShift (x : Fin 4 → Fin N₀) : ℝ × ℝ × ℝ × ℝ × ℝ :=
      ((f x).1 + δ₀ * rk x, (f x).2.1, (f x).2.2.1, (f x).2.2.2.1, (f x).2.2.2.2)
    have hfShift_eval : ∀ x θ, trig2Eval (fShift x) θ = trig2Eval (f x) θ + δ₀ * rk x := by
      intro x θ; dsimp [fShift, trig2Eval]; ring
    have hfShift_lt : ∀ x y : Fin 4 → Fin N₀, x ≤ y → x ≠ y →
        ∀ θ, δ₀ ≤ trig2Eval (fShift y) θ - trig2Eval (fShift x) θ := by
      intro x y hle hne θ
      rw [hfShift_eval, hfShift_eval]
      have h1 : trig2Eval (f x) θ ≤ trig2Eval (f y) θ := (hf x y).mp hle θ
      have hrk : 1 ≤ rk y - rk x := by
        have hne_i : ∃ i : Fin 4, x i ≠ y i := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨i, hi⟩ := hne_i
        have hlt_i : (x i).1 + 1 ≤ (y i).1 := by
          have hlei : (x i).1 ≤ (y i).1 := hle i
          have hnei : (x i).1 ≠ (y i).1 := fun h => hi (Fin.ext h)
          omega
        have h0 : ((x 0).1 : ℝ) ≤ ((y 0).1 : ℝ) := Nat.cast_le.mpr (hle 0)
        have h1' : ((x 1).1 : ℝ) ≤ ((y 1).1 : ℝ) := Nat.cast_le.mpr (hle 1)
        have h2 : ((x 2).1 : ℝ) ≤ ((y 2).1 : ℝ) := Nat.cast_le.mpr (hle 2)
        have h3 : ((x 3).1 : ℝ) ≤ ((y 3).1 : ℝ) := Nat.cast_le.mpr (hle 3)
        have hlt_r : ((x i).1 : ℝ) + 1 ≤ ((y i).1 : ℝ) := by exact_mod_cast hlt_i
        dsimp [rk]
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue] at hlt_r; linarith
        · simp only [Fin.mk_one, Fin.isValue] at hlt_r; linarith
        · change ((x 2).1 : ℝ) + 1 ≤ ((y 2).1 : ℝ) at hlt_r; linarith
        · change ((x 3).1 : ℝ) + 1 ≤ ((y 3).1 : ℝ) at hlt_r; linarith
      nlinarith
    have hfShift_inc : ∀ x y : Fin 4 → Fin N₀, ¬ x ≤ y →
        γ₀ / 2 ≤ trig2Eval (fShift x) (θwit (x, y)) - trig2Eval (fShift y) (θwit (x, y)) := by
      intro x y hnot
      have hmem : (x, y) ∈ Inc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      have hγ_le : γ₀ ≤ trig2Eval (f x) (θwit (x, y)) - trig2Eval (f y) (θwit (x, y)) :=
        Finset.inf'_le (fun p => trig2Eval (f p.1) (θwit p) - trig2Eval (f p.2) (θwit p)) hmem
      have hrk_x : 0 ≤ rk x := by dsimp [rk]; positivity
      have hrk_y : rk y ≤ 4 * (N₀ : ℝ) := by
        dsimp [rk]
        have h0 : ((y 0).1 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr (le_of_lt (y 0).2)
        have h1 : ((y 1).1 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr (le_of_lt (y 1).2)
        have h2 : ((y 2).1 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr (le_of_lt (y 2).2)
        have h3 : ((y 3).1 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr (le_of_lt (y 3).2)
        linarith
      have hδrk : δ₀ * rk y ≤ γ₀ / 4 := by
        dsimp [δ₀]
        have hne : (N₀ : ℝ) ≠ 0 := ne_of_gt hN₀_pos
        calc γ₀ / (16 * (N₀ : ℝ)) * rk y
            ≤ γ₀ / (16 * (N₀ : ℝ)) * (4 * (N₀ : ℝ)) :=
              mul_le_mul_of_nonneg_left hrk_y (le_of_lt hδ₀_pos)
          _ = γ₀ / 4 := by field_simp; ring
      rw [hfShift_eval, hfShift_eval]
      nlinarith
    -- Build centers `c(x)` and symmetric perturbations `S(x)` matching `trig2Eval (fShift x)`:
    let cx (x : Fin 4 → Fin N₀) : ℝ := (fShift x).2.1
    let cy (x : Fin 4 → Fin N₀) : ℝ := (fShift x).2.2.1
    let S11 (x : Fin 4 → Fin N₀) : ℝ := 2 * ((fShift x).1 + (fShift x).2.2.2.1)
    let S12 (x : Fin 4 → Fin N₀) : ℝ := 2 * (fShift x).2.2.2.2
    let S22 (x : Fin 4 → Fin N₀) : ℝ := 2 * ((fShift x).1 - (fShift x).2.2.2.1)
    have htrig_id : ∀ x θ,
        cx x * Real.cos θ + cy x * Real.sin θ +
          (1 / 2 : ℝ) * (S11 x * Real.cos θ ^ 2 + 2 * S12 x * Real.cos θ * Real.sin θ +
            S22 x * Real.sin θ ^ 2) = trig2Eval (fShift x) θ := by
      intro x θ
      dsimp [cx, cy, S11, S12, S22, trig2Eval]
      rw [Real.cos_two_mul, Real.sin_two_mul]
      have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have h2 :
          (fShift x).2.1 * Real.cos θ + (fShift x).2.2.1 * Real.sin θ +
            1 / 2 * (2 * ((fShift x).1 + (fShift x).2.2.2.1) * Real.cos θ ^ 2 +
              2 * (2 * (fShift x).2.2.2.2) * Real.cos θ * Real.sin θ +
              2 * ((fShift x).1 - (fShift x).2.2.2.1) * Real.sin θ ^ 2) =
          (fShift x).1 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
            (fShift x).2.1 * Real.cos θ + (fShift x).2.2.1 * Real.sin θ +
            (fShift x).2.2.2.1 * (2 * Real.cos θ ^ 2 - (Real.cos θ ^ 2 + Real.sin θ ^ 2)) +
            (fShift x).2.2.2.2 * (2 * Real.sin θ * Real.cos θ) := by ring
      rw [h2, h1]; ring
    -- Uniform coefficient bound `B ≥ 1`:
    let normX (x : Fin 4 → Fin N₀) : ℝ :=
      |cx x| + |cy x| + |S11 x| + |S12 x| + |S22 x|
    have huniv_ne : (Finset.univ : Finset (Fin 4 → Fin N₀)).Nonempty := ⟨fun _ => ⟨0, hN⟩, Finset.mem_univ _⟩
    let B : ℝ := 1 + Finset.univ.sup' huniv_ne normX
    have hB_ge1 : 1 ≤ B := by
      have h0 : 0 ≤ normX (fun _ => ⟨0, hN⟩) := by dsimp [normX]; positivity
      have hle : normX (fun _ => ⟨0, hN⟩) ≤ Finset.univ.sup' huniv_ne normX :=
        Finset.le_sup' normX (Finset.mem_univ _)
      dsimp [B]; linarith
    have hB_pos : 0 < B := by linarith
    have hnorm_le : ∀ x, normX x ≤ B := fun x => by
      have hle : normX x ≤ Finset.univ.sup' huniv_ne normX := Finset.le_sup' normX (Finset.mem_univ _)
      dsimp [B]; linarith
    -- Pick small `ε > 0`:
    let η' : ℝ := min η (1 / 4)
    have hη'_pos : 0 < η' := lt_min hη (by norm_num)
    let ε : ℝ := min (1 / (16 * B)) (min (η' / (16 * B)) (min (δ₀ / (128 * B ^ 2)) (γ₀ / (256 * B ^ 2))))
    have hε_pos : 0 < ε := by
      dsimp [ε]
      exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    have hεB : ε * B ≤ 1 / 16 := by
      have h1 : ε ≤ 1 / (16 * B) := min_le_left _ _
      have h2 : ε * (16 * B) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
      linarith
    -- Construct the perturbed family `E_ε(x)`:
    let Eε (x : Fin 4 → Fin N₀) : ShapeEllipse := {
      cx := ε * cx x
      cy := ε * cy x
      s11 := 1 + ε * S11 x
      s12 := ε * S12 x
      s22 := 1 + ε * S22 x
      hs11 := by
        have h1 : |S11 x| ≤ B := by have := hnorm_le x; dsimp [normX] at this; linarith [abs_nonneg (cx x), abs_nonneg (cy x), abs_nonneg (S12 x), abs_nonneg (S22 x)]
        have h2 : |ε * S11 x| ≤ 1 / 16 := by
          rw [abs_mul, abs_of_pos hε_pos]; nlinarith
        rw [abs_le] at h2; linarith
      hdet := by
        have h11 : |S11 x| ≤ B := by have := hnorm_le x; dsimp [normX] at this; linarith [abs_nonneg (cx x), abs_nonneg (cy x), abs_nonneg (S12 x), abs_nonneg (S22 x)]
        have h12 : |S12 x| ≤ B := by have := hnorm_le x; dsimp [normX] at this; linarith [abs_nonneg (cx x), abs_nonneg (cy x), abs_nonneg (S11 x), abs_nonneg (S22 x)]
        have h22 : |S22 x| ≤ B := by have := hnorm_le x; dsimp [normX] at this; linarith [abs_nonneg (cx x), abs_nonneg (cy x), abs_nonneg (S11 x), abs_nonneg (S12 x)]
        have a1 : |ε * S11 x| ≤ 1 / 16 := by rw [abs_mul, abs_of_pos hε_pos]; nlinarith
        have a2 : |ε * S12 x| ≤ 1 / 16 := by rw [abs_mul, abs_of_pos hε_pos]; nlinarith
        have a3 : |ε * S22 x| ≤ 1 / 16 := by rw [abs_mul, abs_of_pos hε_pos]; nlinarith
        rw [abs_le] at a1 a2 a3
        nlinarith
    }
    -- Quantitative support approximation `|h_{Eε x}(cos θ, sin θ) - (1 + ε trig2Eval (fShift x) θ)| ≤ 16 B² ε²`:
    have happrox : ∀ x θ,
        |(Eε x).supportFn (Real.cos θ, Real.sin θ) - (1 + ε * trig2Eval (fShift x) θ)| ≤
          16 * B ^ 2 * ε ^ 2 := by
      intro x θ
      let t := ε * (S11 x * Real.cos θ ^ 2 + 2 * S12 x * Real.cos θ * Real.sin θ +
        S22 x * Real.sin θ ^ 2)
      have hquad_eq :
          (Eε x).s11 * Real.cos θ ^ 2 + 2 * (Eε x).s12 * Real.cos θ * Real.sin θ +
          (Eε x).s22 * Real.sin θ ^ 2 = 1 + t := by
        dsimp [Eε, t]
        have := Real.cos_sq_add_sin_sq θ
        nlinarith
      have ht_abs : |t| ≤ 4 * B * ε := by
        have hc : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
        have hs : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
        have hcs : |Real.cos θ * Real.sin θ| ≤ 1 := by
          rw [abs_mul]
          calc |Real.cos θ| * |Real.sin θ| ≤ 1 * 1 := mul_le_mul hc hs (abs_nonneg _) (by norm_num)
            _ = 1 := one_mul 1
        have hc2 : Real.cos θ ^ 2 ≤ 1 := by
          have := Real.cos_sq_add_sin_sq θ; linarith [sq_nonneg (Real.sin θ)]
        have hs2 : Real.sin θ ^ 2 ≤ 1 := by
          have := Real.cos_sq_add_sin_sq θ; linarith [sq_nonneg (Real.cos θ)]
        have hsum : |S11 x * Real.cos θ ^ 2 + 2 * S12 x * Real.cos θ * Real.sin θ +
            S22 x * Real.sin θ ^ 2| ≤ 4 * B := by
          have htri1 := abs_add_le (S11 x * Real.cos θ ^ 2 + 2 * S12 x * Real.cos θ * Real.sin θ)
            (S22 x * Real.sin θ ^ 2)
          have htri2 := abs_add_le (S11 x * Real.cos θ ^ 2) (2 * S12 x * Real.cos θ * Real.sin θ)
          have h1 : |S11 x * Real.cos θ ^ 2| ≤ |S11 x| := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.cos θ))]
            exact mul_le_of_le_one_right (abs_nonneg _) hc2
          have h2 : |2 * S12 x * Real.cos θ * Real.sin θ| ≤ 2 * |S12 x| := by
            have : 2 * S12 x * Real.cos θ * Real.sin θ = 2 * S12 x * (Real.cos θ * Real.sin θ) := by ring
            rw [this, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact mul_le_of_le_one_right (by positivity) hcs
          have h3 : |S22 x * Real.sin θ ^ 2| ≤ |S22 x| := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sin θ))]
            exact mul_le_of_le_one_right (abs_nonneg _) hs2
          have hB' := hnorm_le x
          dsimp [normX] at hB'
          linarith [abs_nonneg (cx x), abs_nonneg (cy x), abs_nonneg (S11 x), abs_nonneg (S12 x), abs_nonneg (S22 x)]
        dsimp [t]
        rw [abs_mul, abs_of_pos hε_pos]
        have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt hε_pos)
        linarith
      have ht_half : |t| ≤ 1 / 2 := by linarith
      have hsq_app := sqrt_one_add_approx ht_half
      have hsub_eq : (Eε x).supportFn (Real.cos θ, Real.sin θ) - (1 + ε * trig2Eval (fShift x) θ) =
          Real.sqrt (1 + t) - (1 + t / 2) := by
        dsimp [ShapeEllipse.supportFn, ShapeEllipse.halfWidth]
        rw [hquad_eq, ← htrig_id x θ]
        dsimp [Eε, t]
        ring
      rw [hsub_eq]
      have ht2 : t ^ 2 ≤ 16 * B ^ 2 * ε ^ 2 := by
        have h1 : |t| ^ 2 ≤ (4 * B * ε) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
        rw [sq_abs] at h1
        calc t ^ 2 ≤ (4 * B * ε) ^ 2 := h1
          _ = 16 * B ^ 2 * ε ^ 2 := by ring
      exact le_trans hsq_app ht2
    -- Verify `Eε` is an order-embedding!
    have hEε_ord : ∀ x y : Fin 4 → Fin N₀, x ≤ y ↔ (Eε x).toSet ⊆ (Eε y).toSet := by
      intro x y
      rw [ShapeEllipse.subset_iff_supportFn_angle]
      constructor
      · intro hle θ
        by_cases hxy : x = y
        · subst hxy; exact le_refl _
        · have hgap := hfShift_lt x y hle hxy θ
          have ha1 := (abs_le.mp (happrox x θ)).2
          have ha2 := (abs_le.mp (happrox y θ)).1
          have hεδ : 32 * B ^ 2 * ε ^ 2 < ε * δ₀ := by
            have h1 : ε ≤ δ₀ / (128 * B ^ 2) :=
              le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
            have h2 : ε * (128 * B ^ 2) ≤ δ₀ := (le_div_iff₀ (by positivity)).mp h1
            nlinarith
          nlinarith
      · intro hsub
        by_contra hnot
        have hgap := hfShift_inc x y hnot
        let θ := θwit (x, y)
        have ha1 := (abs_le.mp (happrox x θ)).1
        have ha2 := (abs_le.mp (happrox y θ)).2
        have hsubθ := hsub θ
        have hεγ : 32 * B ^ 2 * ε ^ 2 < ε * (γ₀ / 2) := by
          have h1 : ε ≤ γ₀ / (256 * B ^ 2) :=
            le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
          have h2 : ε * (256 * B ^ 2) ≤ γ₀ := (le_div_iff₀ (by positivity)).mp h1
          nlinarith
        nlinarith
    -- Scale `Eε x` uniformly by `sc = 1 / (1 + 5 B ε)` so all `Esc x ⊆ B²_ℝ` with `d_H ≤ η`:
    let sc : ℝ := 1 / (1 + 5 * B * ε)
    have hsc_pos : 0 < sc := one_div_pos.mpr (by positivity)
    let Esc (x : Fin 4 → Fin N₀) : ShapeEllipse :=
      (Eε x).affineMap sc 0 0 sc 0 0 (by nlinarith)
    have hEsc_sup : ∀ x θ,
        (Esc x).supportFn (Real.cos θ, Real.sin θ) = sc * (Eε x).supportFn (Real.cos θ, Real.sin θ) := by
      intro x θ
      dsimp [Esc]
      rw [ShapeEllipse.affineMap_supportFn]
      have harg : (sc * Real.cos θ + 0 * Real.sin θ, 0 * Real.cos θ + sc * Real.sin θ) =
          (sc * Real.cos θ, sc * Real.sin θ) := by ext <;> ring
      rw [harg, (Eε x).supportFn_smul (le_of_lt hsc_pos) (Real.cos θ, Real.sin θ)]
      ring
    have hEε_bound : ∀ x θ, |(Eε x).supportFn (Real.cos θ, Real.sin θ) - 1| ≤ 5 * B * ε := by
      intro x θ
      have ha := happrox x θ
      have htrig_bnd : |trig2Eval (fShift x) θ| ≤ 4 * B := by
        rw [← htrig_id x θ]
        have hc : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
        have hs : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
        have hcs : |Real.cos θ * Real.sin θ| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ)]
        have hc2 : Real.cos θ ^ 2 ≤ 1 := by nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.sin θ)]
        have hs2 : Real.sin θ ^ 2 ≤ 1 := by nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ)]
        have hB' := hnorm_le x
        dsimp [normX] at hB'
        have h1 : |cx x * Real.cos θ| ≤ |cx x| := by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hc
        have h2 : |cy x * Real.sin θ| ≤ |cy x| := by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hs
        have h3 : |S11 x * Real.cos θ ^ 2| ≤ |S11 x| := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.cos θ))]
          exact mul_le_of_le_one_right (abs_nonneg _) hc2
        have h4 : |2 * S12 x * Real.cos θ * Real.sin θ| ≤ 2 * |S12 x| := by
          have : 2 * S12 x * Real.cos θ * Real.sin θ = 2 * S12 x * (Real.cos θ * Real.sin θ) := by ring
          rw [this, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact mul_le_of_le_one_right (by positivity) hcs
        have h5 : |S22 x * Real.sin θ ^ 2| ≤ |S22 x| := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sin θ))]
          exact mul_le_of_le_one_right (abs_nonneg _) hs2
        have htri := abs_add_le (cx x * Real.cos θ + cy x * Real.sin θ)
          ((1 / 2 : ℝ) * (S11 x * Real.cos θ ^ 2 + 2 * S12 x * Real.cos θ * Real.sin θ + S22 x * Real.sin θ ^ 2))
        have htri1 := abs_add_le (cx x * Real.cos θ) (cy x * Real.sin θ)
        have htri2 := abs_add_le (S11 x * Real.cos θ ^ 2 + 2 * S12 x * Real.cos θ * Real.sin θ) (S22 x * Real.sin θ ^ 2)
        have htri3 := abs_add_le (S11 x * Real.cos θ ^ 2) (2 * S12 x * Real.cos θ * Real.sin θ)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
        linarith [abs_nonneg (cx x), abs_nonneg (cy x), abs_nonneg (S11 x), abs_nonneg (S12 x), abs_nonneg (S22 x)]
      have h1 : |ε * trig2Eval (fShift x) θ| ≤ 4 * B * ε := by
        rw [abs_mul, abs_of_pos hε_pos]
        exact (mul_le_mul_of_nonneg_left htrig_bnd (le_of_lt hε_pos)).trans (by linarith)
      have h2 : 16 * B ^ 2 * ε ^ 2 ≤ B * ε := by
        have : 16 * (ε * B) ≤ 1 := by linarith
        nlinarith [mul_pos hε_pos hB_pos]
      rw [abs_le] at ha h1 ⊢
      constructor <;> linarith
    refine ⟨Esc, fun x => ⟨?_, ?_⟩, fun x y => ?_⟩
    · rw [ShapeEllipse.subset_unitDisk_iff]
      intro θ
      rw [hEsc_sup]
      have h1 := (abs_le.mp (hEε_bound x θ)).2
      dsimp [sc]
      rw [one_div_mul_eq_div, div_le_one (by positivity)]
      linarith
    · intro θ
      rw [hEsc_sup]
      have h1 := abs_le.mp (hEε_bound x θ)
      have hεη : 10 * B * ε ≤ η := by
        have h2 : ε ≤ η' / (16 * B) := le_trans (min_le_right _ _) (min_le_left _ _)
        have h3 : ε * (16 * B) ≤ η' := (le_div_iff₀ (by positivity)).mp h2
        have h4 : η' ≤ η := min_le_left _ _
        linarith
      have hup : sc * (Eε x).supportFn (Real.cos θ, Real.sin θ) ≤ 1 := by
        dsimp [sc]
        rw [one_div_mul_eq_div, div_le_one (by positivity)]
        linarith
      have hlo : 1 - η ≤ sc * (Eε x).supportFn (Real.cos θ, Real.sin θ) := by
        dsimp [sc]
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
        have hηB : 5 * B * ε * η ≥ 0 := by positivity
        linarith
      rw [abs_le]
      constructor <;> linarith
    · dsimp [Esc]
      rw [ShapeEllipse.affineMap_subset_iff, hEε_ord]

/-! ### C20: Lemma 6.2 & Theorem 6.3 (Real-Field Near-Disk Reduction from Case II) -/

/-- Polar dual of a `ShapeEllipse` containing `B²_ℝ` (`B²_ℝ ⊆ e.toSet`), returned explicitly as a
`ShapeEllipse` whose `toSet` equals `e.polarDualSet` and whose own polar dual recovers `e.toSet`. -/
private lemma exists_polarDual_of_unitDisk_subset {e : ShapeEllipse}
    (hB : unitDisk2D ⊆ e.toSet) :
    ∃ f : ShapeEllipse,
      f.toSet = e.polarDualSet ∧
      f.toSet ⊆ unitDisk2D := by
  -- From `B² ⊆ e`, `e.toSet` is `{z : (z - c)ᵀ A (z - c) ≤ 1}` with `0 ∈ intr(e)`,
  -- i.e. `cᵀ A c < 1` (in fact `B² ⊆ e` gives `0` strictly inside!).
  -- More directly: for any `e` with `B² ⊆ e`, let `Q = e.s22 c_x² - 2 e.s12 c_x c_y + e.s11 c_y²`.
  -- Check `Q < e.det`! Wait: `(-c) / ‖c‖ ∈ B² ⊆ e`, and `0 ∈ B² ⊆ e`:
  have hQ_lt : e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2 < e.det := by
    by_cases hc0 : e.cx ^ 2 + e.cy ^ 2 = 0
    · have h1 : e.cx = 0 := by nlinarith [sq_nonneg e.cx, sq_nonneg e.cy]
      have h2 : e.cy = 0 := by nlinarith [sq_nonneg e.cx, sq_nonneg e.cy]
      simp only [h1, h2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_self, add_zero]
      exact e.det_pos
    · let r := Real.sqrt (e.cx ^ 2 + e.cy ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hc0))
      have hr_sq : r ^ 2 = e.cx ^ 2 + e.cy ^ 2 := Real.sq_sqrt (by positivity)
      let p : ℝ × ℝ := (-e.cx / r, -e.cy / r)
      have hp_in : p ∈ unitDisk2D := by
        dsimp [unitDisk2D, p]
        have hrne : r ≠ 0 := ne_of_gt hr_pos
        have : (-e.cx / r) ^ 2 + (-e.cy / r) ^ 2 = (e.cx ^ 2 + e.cy ^ 2) / r ^ 2 := by ring
        rw [this, ← hr_sq, div_self (pow_ne_zero 2 hrne)]
      have hpe : p ∈ e.toSet := hB hp_in
      have hpmem : e.s22 * (p.1 - e.cx) ^ 2 - 2 * e.s12 * (p.1 - e.cx) * (p.2 - e.cy) +
          e.s11 * (p.2 - e.cy) ^ 2 ≤ e.det := by
        have hmem : (e.s22 / e.det) * (p.1 - e.cx) ^ 2 +
            2 * (-e.s12 / e.det) * (p.1 - e.cx) * (p.2 - e.cy) +
            (e.s11 / e.det) * (p.2 - e.cy) ^ 2 ≤ 1 := hpe
        have hdet_ne : e.det ≠ 0 := ne_of_gt e.det_pos
        have hmul : ((e.s22 / e.det) * (p.1 - e.cx) ^ 2 +
            2 * (-e.s12 / e.det) * (p.1 - e.cx) * (p.2 - e.cy) +
            (e.s11 / e.det) * (p.2 - e.cy) ^ 2) * e.det ≤ 1 * e.det :=
          mul_le_mul_of_nonneg_right hmem (le_of_lt e.det_pos)
        have hlhs : ((e.s22 / e.det) * (p.1 - e.cx) ^ 2 +
            2 * (-e.s12 / e.det) * (p.1 - e.cx) * (p.2 - e.cy) +
            (e.s11 / e.det) * (p.2 - e.cy) ^ 2) * e.det =
            e.s22 * (p.1 - e.cx) ^ 2 - 2 * e.s12 * (p.1 - e.cx) * (p.2 - e.cy) +
            e.s11 * (p.2 - e.cy) ^ 2 := by field_simp; ring
        linarith
      have hscale : p.1 - e.cx = -(1 + 1 / r) * e.cx ∧ p.2 - e.cy = -(1 + 1 / r) * e.cy := by
        dsimp [p]; constructor <;> ring
      rw [hscale.1, hscale.2] at hpmem
      have hfac : e.s22 * (-(1 + 1 / r) * e.cx) ^ 2 -
          2 * e.s12 * (-(1 + 1 / r) * e.cx) * (-(1 + 1 / r) * e.cy) +
          e.s11 * (-(1 + 1 / r) * e.cy) ^ 2 =
          (1 + 1 / r) ^ 2 * (e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2) := by
        ring
      rw [hfac] at hpmem
      have h1r : 1 < (1 + 1 / r) ^ 2 := by
        have : 0 < 1 / r := one_div_pos.mpr hr_pos
        nlinarith
      have hQpos : 0 < e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2 := by
        have hid : e.s22 * (e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2) =
            (e.s22 * e.cx - e.s12 * e.cy) ^ 2 + e.det * e.cy ^ 2 := by
          dsimp [ShapeEllipse.det]; ring
        by_cases hcy : e.cy = 0
        · have hcx : e.cx ≠ 0 := by intro h; apply hc0; simp [h, hcy]
          rw [hcy]; nlinarith [e.s22_pos, sq_pos_of_ne_zero hcx]
        · nlinarith [e.s22_pos, e.hdet, sq_pos_of_ne_zero hcy, sq_nonneg (e.s22 * e.cx - e.s12 * e.cy)]
      nlinarith
  -- Now `p ∈ e.polarDualSet ↔ e.supportFn p ≤ 1 ↔ √(pᵀ Σ p) ≤ 1 - ⟨c, p⟩`
  -- Since `B² ⊆ e`, `e.supportFn p ≥ ‖p‖`, so `e.supportFn p ≤ 1` automatically implies `‖p‖ ≤ 1`,
  -- AND `1 - ⟨c, p⟩ ≥ √(pᵀ Σ p) ≥ 0`!
  -- Squaring `√(pᵀ Σ p) ≤ 1 - ⟨c, p⟩` gives `pᵀ (Σ - c cᵀ) p + 2 ⟨c, p⟩ ≤ 1`!
  -- Let `M := Σ - c cᵀ`: notice `det M = det Σ - Q > 0` and `M₁₁ = s11 - cx² > 0`!
  -- Completing the square gives `(p - c_f)ᵀ (M / (1 + cᵀ M⁻¹ c)) (p - c_f) ≤ 1`!
  -- Even cleaner: write `f`'s shape matrix `Σ_f` and center `c_f` directly:
  let D := e.det - (e.s22 * e.cx ^ 2 - 2 * e.s12 * e.cx * e.cy + e.s11 * e.cy ^ 2)
  have hD_pos : 0 < D := by dsimp [D]; linarith
  -- Notice `M = Σ - c cᵀ` has `M₁₁ = s11 - cx²`, `M₁₂ = s12 - cx cy`, `M₂₂ = s22 - cy²`,
  -- `det M = D > 0`, and `M₁₁ * s22 = (s11 - cx²) s22 = det + s12² - s22 cx² = D + (s12 - cx cy)...` wait:
  -- Check `M₁₁ > 0` directly from `(e.s22 - e.cy^2) * ...`? Easy: `(1, 0) ∈ B² ⊆ e`? Wait:
  -- `e.supportFn (1, 0) = cx + √s11 ≥ 1` and `e.supportFn (-1, 0) = -cx + √s11 ≥ 1`, so `|cx| + 1 ≤ √s11`,
  -- wait: NO, `e.supportFn (1, 0) ≥ 1` and `e.supportFn (-1, 0) ≥ 1` gives `√s11 ≥ 1 + |cx| > |cx|`,
  -- so **`s11 > cx ^ 2` IMMEDIATELY**!!
  have hM11_pos : 0 < e.s11 - e.cx ^ 2 := by
    have h1 : (1 : ℝ) ≤ e.supportFn (1, 0) := by
      have := (ShapeEllipse.subset_iff_supportFn_le unitDiskEllipse e).mp
        (by rwa [unitDiskEllipse_toSet]) (1, 0)
      rwa [unitDiskEllipse_supportFn (1, 0) (by norm_num)] at this
    have h2 : (1 : ℝ) ≤ e.supportFn (-1, 0) := by
      have := (ShapeEllipse.subset_iff_supportFn_le unitDiskEllipse e).mp
        (by rwa [unitDiskEllipse_toSet]) (-1, 0)
      rwa [unitDiskEllipse_supportFn (-1, 0) (by norm_num)] at this
    have hw : e.halfWidth (1, 0) = Real.sqrt e.s11 := by simp [ShapeEllipse.halfWidth]
    have hw' : e.halfWidth (-1, 0) = Real.sqrt e.s11 := by simp [ShapeEllipse.halfWidth]
    dsimp [ShapeEllipse.supportFn] at h1 h2
    rw [hw] at h1; rw [hw'] at h2
    have hsq : Real.sqrt e.s11 ^ 2 = e.s11 := Real.sq_sqrt (le_of_lt e.hs11)
    nlinarith
  have hdetM : (e.s11 - e.cx ^ 2) * (e.s22 - e.cy ^ 2) - (e.s12 - e.cx * e.cy) ^ 2 = D := by
    dsimp [D, ShapeEllipse.det]; ring
  -- Center of polar dual: `c_f = -M⁻¹ c = (-( (s22 - cy²) cx - (s12 - cx cy) cy ) / D, ...) = (-(s22 cx - s12 cy)/D, -(-s12 cx + s11 cy)/D)`!
  -- And `1 + cᵀ M⁻¹ c = e.det / D`!
  -- So `Σ_f = (e.det / D) * M⁻¹`:
  let a11 := (e.s11 - e.cx ^ 2) * D / e.det
  let a12 := (e.s12 - e.cx * e.cy) * D / e.det
  let a22 := (e.s22 - e.cy ^ 2) * D / e.det
  let cf1 := -(e.s22 * e.cx - e.s12 * e.cy) / D
  let cf2 := -(-e.s12 * e.cx + e.s11 * e.cy) / D
  let f : ShapeEllipse := {
    cx := cf1
    cy := cf2
    s11 := e.det * (e.s22 - e.cy ^ 2) / D ^ 2
    s12 := -e.det * (e.s12 - e.cx * e.cy) / D ^ 2
    s22 := e.det * (e.s11 - e.cx ^ 2) / D ^ 2
    hs11 := by
      have hM22 : 0 < e.s22 - e.cy ^ 2 := by nlinarith [hM11_pos, hdetM, sq_nonneg (e.s12 - e.cx * e.cy)]
      exact div_pos (mul_pos e.hdet hM22) (sq_pos_of_pos hD_pos)
    hdet := by
      have hDne : D ≠ 0 := ne_of_gt hD_pos
      have hid : (e.det * (e.s22 - e.cy ^ 2) / D ^ 2) * (e.det * (e.s11 - e.cx ^ 2) / D ^ 2) -
          (-e.det * (e.s12 - e.cx * e.cy) / D ^ 2) ^ 2 = e.det ^ 2 / D ^ 3 := by
        have : ((e.s11 - e.cx ^ 2) * (e.s22 - e.cy ^ 2) - (e.s12 - e.cx * e.cy) ^ 2) = D := hdetM
        field_simp
        nlinarith
      rw [hid]
      exact div_pos (sq_pos_of_pos e.hdet) (pow_pos hD_pos 3)
  }
  have hf_det : f.det = e.det ^ 2 / D ^ 3 := by
    dsimp [f, ShapeEllipse.det]
    have hDne : D ≠ 0 := ne_of_gt hD_pos
    field_simp
    nlinarith [hdetM]
  -- Exact algebraic equivalence `p ∈ f.toSet ↔ pᵀ M p + 2 ⟨c, p⟩ ≤ 1`:
  have hf_mem_iff : ∀ p : ℝ × ℝ, p ∈ f.toSet ↔
      (e.s11 - e.cx ^ 2) * p.1 ^ 2 + 2 * (e.s12 - e.cx * e.cy) * p.1 * p.2 +
        (e.s22 - e.cy ^ 2) * p.2 ^ 2 + 2 * (e.cx * p.1 + e.cy * p.2) ≤ 1 := by
    intro p
    change (f.s22 / f.det) * (p.1 - f.cx) ^ 2 +
      2 * (-f.s12 / f.det) * (p.1 - f.cx) * (p.2 - f.cy) +
      (f.s11 / f.det) * (p.2 - f.cy) ^ 2 ≤ 1 ↔ _
    have hdet_ne : e.det ≠ 0 := ne_of_gt e.det_pos
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    have hf22 : f.s22 / f.det = D * (e.s11 - e.cx ^ 2) / e.det := by
      rw [hf_det]; dsimp [f]; field_simp
    have hf12 : -f.s12 / f.det = D * (e.s12 - e.cx * e.cy) / e.det := by
      rw [hf_det]; dsimp [f]; field_simp
    have hf11 : f.s11 / f.det = D * (e.s22 - e.cy ^ 2) / e.det := by
      rw [hf_det]; dsimp [f]; field_simp
    have hlin1 : (e.s11 - e.cx ^ 2) * cf1 + (e.s12 - e.cx * e.cy) * cf2 = -e.cx := by
      dsimp [cf1, cf2]
      rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hD_ne]
      dsimp [D, ShapeEllipse.det]
      ring
    have hlin2 : (e.s12 - e.cx * e.cy) * cf1 + (e.s22 - e.cy ^ 2) * cf2 = -e.cy := by
      dsimp [cf1, cf2]
      rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hD_ne]
      dsimp [D, ShapeEllipse.det]
      ring
    have hconst : (e.s11 - e.cx ^ 2) * cf1 ^ 2 + 2 * (e.s12 - e.cx * e.cy) * cf1 * cf2 +
        (e.s22 - e.cy ^ 2) * cf2 ^ 2 = (e.det - D) / D := by
      calc (e.s11 - e.cx ^ 2) * cf1 ^ 2 + 2 * (e.s12 - e.cx * e.cy) * cf1 * cf2 +
            (e.s22 - e.cy ^ 2) * cf2 ^ 2
          = ((e.s11 - e.cx ^ 2) * cf1 + (e.s12 - e.cx * e.cy) * cf2) * cf1 +
            ((e.s12 - e.cx * e.cy) * cf1 + (e.s22 - e.cy ^ 2) * cf2) * cf2 := by ring
        _ = (-e.cx) * cf1 + (-e.cy) * cf2 := by rw [hlin1, hlin2]
        _ = (e.det - D) / D := by
            dsimp [cf1, cf2]
            rw [mul_div_assoc', mul_div_assoc', ← add_div]
            congr 1
            dsimp [D, ShapeEllipse.det]
            ring
    have hid :
        (f.s22 / f.det) * (p.1 - f.cx) ^ 2 +
        2 * (-f.s12 / f.det) * (p.1 - f.cx) * (p.2 - f.cy) +
        (f.s11 / f.det) * (p.2 - f.cy) ^ 2 - 1 =
        (D / e.det) * ((e.s11 - e.cx ^ 2) * p.1 ^ 2 + 2 * (e.s12 - e.cx * e.cy) * p.1 * p.2 +
          (e.s22 - e.cy ^ 2) * p.2 ^ 2 + 2 * (e.cx * p.1 + e.cy * p.2) - 1) := by
      rw [hf22, hf12, hf11]
      change (D * (e.s11 - e.cx ^ 2) / e.det) * (p.1 - cf1) ^ 2 +
        2 * (D * (e.s12 - e.cx * e.cy) / e.det) * (p.1 - cf1) * (p.2 - cf2) +
        (D * (e.s22 - e.cy ^ 2) / e.det) * (p.2 - cf2) ^ 2 - 1 = _
      have hexp :
          (e.s11 - e.cx ^ 2) * (p.1 - cf1) ^ 2 +
          2 * (e.s12 - e.cx * e.cy) * (p.1 - cf1) * (p.2 - cf2) +
          (e.s22 - e.cy ^ 2) * (p.2 - cf2) ^ 2 =
          ((e.s11 - e.cx ^ 2) * p.1 ^ 2 + 2 * (e.s12 - e.cx * e.cy) * p.1 * p.2 +
            (e.s22 - e.cy ^ 2) * p.2 ^ 2) -
          2 * (((e.s11 - e.cx ^ 2) * cf1 + (e.s12 - e.cx * e.cy) * cf2) * p.1 +
               ((e.s12 - e.cx * e.cy) * cf1 + (e.s22 - e.cy ^ 2) * cf2) * p.2) +
          ((e.s11 - e.cx ^ 2) * cf1 ^ 2 + 2 * (e.s12 - e.cx * e.cy) * cf1 * cf2 +
            (e.s22 - e.cy ^ 2) * cf2 ^ 2) := by ring
      have hfac :
          (D * (e.s11 - e.cx ^ 2) / e.det) * (p.1 - cf1) ^ 2 +
          2 * (D * (e.s12 - e.cx * e.cy) / e.det) * (p.1 - cf1) * (p.2 - cf2) +
          (D * (e.s22 - e.cy ^ 2) / e.det) * (p.2 - cf2) ^ 2 =
          (D / e.det) * ((e.s11 - e.cx ^ 2) * (p.1 - cf1) ^ 2 +
            2 * (e.s12 - e.cx * e.cy) * (p.1 - cf1) * (p.2 - cf2) +
            (e.s22 - e.cy ^ 2) * (p.2 - cf2) ^ 2) := by ring
      have hquad_rhs :
          (D / e.det) * ((e.s11 - e.cx ^ 2) * p.1 ^ 2 + 2 * (e.s12 - e.cx * e.cy) * p.1 * p.2 +
            (e.s22 - e.cy ^ 2) * p.2 ^ 2 - 2 * (-e.cx * p.1 + -e.cy * p.2) + (e.det - D) / D) - 1 =
          (D / e.det) * ((e.s11 - e.cx ^ 2) * p.1 ^ 2 + 2 * (e.s12 - e.cx * e.cy) * p.1 * p.2 +
            (e.s22 - e.cy ^ 2) * p.2 ^ 2 + 2 * (e.cx * p.1 + e.cy * p.2) - 1) := by
        have h1 : (D / e.det) * ((e.det - D) / D) - 1 = -(D / e.det) := by
          field_simp; ring
        linarith
      rw [hfac, hexp, hlin1, hlin2, hconst]
      exact hquad_rhs
    have hpos : 0 < D / e.det := div_pos hD_pos e.hdet
    constructor
    · intro h
      have hsub : (D / e.det) * ((e.s11 - e.cx ^ 2) * p.1 ^ 2 + 2 * (e.s12 - e.cx * e.cy) * p.1 * p.2 +
          (e.s22 - e.cy ^ 2) * p.2 ^ 2 + 2 * (e.cx * p.1 + e.cy * p.2) - 1) ≤ 0 := by
        rw [← hid]; exact sub_nonpos.mpr h
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hsub hpos)
    · intro h
      have hsub : (f.s22 / f.det) * (p.1 - f.cx) ^ 2 +
          2 * (-f.s12 / f.det) * (p.1 - f.cx) * (p.2 - f.cy) +
          (f.s11 / f.det) * (p.2 - f.cy) ^ 2 - 1 ≤ 0 := by
        rw [hid]
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) (sub_nonpos.mpr h)
      exact sub_nonpos.mp hsub
  -- Show `f.toSet = e.polarDualSet`:
  have hf_eq : f.toSet = e.polarDualSet := by
    ext p
    have hpol : p ∈ e.polarDualSet ↔ e.supportFn p ≤ 1 := by
      constructor
      · intro hp
        by_cases hp0 : p.1 ^ 2 + p.2 ^ 2 = 0
        · have h1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
          have h2 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
          simp [ShapeEllipse.supportFn, ShapeEllipse.halfWidth, h1, h2]
        · obtain ⟨z, hz, hzeq⟩ := e.exists_support_point hp0
          have := hp z hz
          linarith
      · intro hsup z hz
        have := e.dot_le_supportFn hz p
        linarith
    rw [hf_mem_iff, hpol]
    dsimp [ShapeEllipse.supportFn, ShapeEllipse.halfWidth]
    have hq_nn : 0 ≤ e.s11 * p.1 ^ 2 + 2 * e.s12 * p.1 * p.2 + e.s22 * p.2 ^ 2 := e.quadForm_nonneg p
    constructor
    · intro hquad
      -- First prove `e.cx * p.1 + e.cy * p.2 ≤ 1`:
      -- From `pᵀ M p + 2 ⟨c, p⟩ ≤ 1` and `pᵀ M p ≥ 0` (since `M ≻ 0`), wait: `2 ⟨c, p⟩ ≤ 1` ALREADY gives `⟨c, p⟩ ≤ 1/2 < 1`!!
      have hM_nn : 0 ≤ (e.s11 - e.cx ^ 2) * p.1 ^ 2 + 2 * (e.s12 - e.cx * e.cy) * p.1 * p.2 +
          (e.s22 - e.cy ^ 2) * p.2 ^ 2 := by
        have hid : (e.s11 - e.cx ^ 2) * ((e.s11 - e.cx ^ 2) * p.1 ^ 2 +
            2 * (e.s12 - e.cx * e.cy) * p.1 * p.2 + (e.s22 - e.cy ^ 2) * p.2 ^ 2) =
            ((e.s11 - e.cx ^ 2) * p.1 + (e.s12 - e.cx * e.cy) * p.2) ^ 2 + D * p.2 ^ 2 := by
          dsimp [D, ShapeEllipse.det]; ring
        nlinarith [sq_nonneg ((e.s11 - e.cx ^ 2) * p.1 + (e.s12 - e.cx * e.cy) * p.2), sq_nonneg p.2]
      have h1cp : 0 ≤ 1 - (e.cx * p.1 + e.cy * p.2) := by linarith
      have hsq : e.s11 * p.1 ^ 2 + 2 * e.s12 * p.1 * p.2 + e.s22 * p.2 ^ 2 ≤
          (1 - (e.cx * p.1 + e.cy * p.2)) ^ 2 := by nlinarith
      have hrt : Real.sqrt (e.s11 * p.1 ^ 2 + 2 * e.s12 * p.1 * p.2 + e.s22 * p.2 ^ 2) ≤
          1 - (e.cx * p.1 + e.cy * p.2) := by
        rw [← Real.sqrt_sq h1cp]
        exact Real.sqrt_le_sqrt hsq
      linarith
    · intro hle
      have h1cp : 0 ≤ 1 - (e.cx * p.1 + e.cy * p.2) := by
        have : 0 ≤ Real.sqrt (e.s11 * p.1 ^ 2 + 2 * e.s12 * p.1 * p.2 + e.s22 * p.2 ^ 2) :=
          Real.sqrt_nonneg _
        linarith
      have hsq : e.s11 * p.1 ^ 2 + 2 * e.s12 * p.1 * p.2 + e.s22 * p.2 ^ 2 ≤
          (1 - (e.cx * p.1 + e.cy * p.2)) ^ 2 := by
        have hrt_le : Real.sqrt (e.s11 * p.1 ^ 2 + 2 * e.s12 * p.1 * p.2 + e.s22 * p.2 ^ 2) ≤
            1 - (e.cx * p.1 + e.cy * p.2) := by linarith
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_le 2
        rwa [Real.sq_sqrt hq_nn] at this
      nlinarith
  have hf_subB : f.toSet ⊆ unitDisk2D := by
    rw [hf_eq]
    intro p hp
    by_cases hp0 : p.1 ^ 2 + p.2 ^ 2 = 0
    · dsimp [unitDisk2D]; linarith
    · let r := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hp0))
      have hr_sq : r ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
      let z : ℝ × ℝ := (p.1 / r, p.2 / r)
      have hzB : z ∈ unitDisk2D := by
        dsimp [unitDisk2D, z]
        have hrne : r ≠ 0 := ne_of_gt hr_pos
        have : (p.1 / r) ^ 2 + (p.2 / r) ^ 2 = (p.1 ^ 2 + p.2 ^ 2) / r ^ 2 := by ring
        rw [this, ← hr_sq, div_self (pow_ne_zero 2 hrne)]
      have hdot := hp z (hB hzB)
      have heq : p.1 * z.1 + p.2 * z.2 = r := by
        dsimp [z]; have hrne : r ≠ 0 := ne_of_gt hr_pos; field_simp; linarith
      dsimp [unitDisk2D]
      nlinarith
  exact ⟨f, hf_eq, hf_subB⟩

/-- Bipolar property for a `ShapeEllipse` containing `B²_ℝ`: if `f.toSet = e.polarDualSet`,
then `f.polarDualSet = e.toSet`. -/
private lemma polarDual_bipolar {e f : ShapeEllipse}
    (hB : unitDisk2D ⊆ e.toSet) (hf_eq : f.toSet = e.polarDualSet) :
    f.polarDualSet = e.toSet := by
  ext z
  constructor
  · intro hz
    by_contra hze
    let v1 := z.1 - e.cx
    let v2 := z.2 - e.cy
    have hgt : 1 < (e.s22 / e.det) * v1 ^ 2 + 2 * (-e.s12 / e.det) * v1 * v2 +
        (e.s11 / e.det) * v2 ^ 2 := lt_of_not_ge hze
    let q := e.s22 * v1 ^ 2 - 2 * e.s12 * v1 * v2 + e.s11 * v2 ^ 2
    have hdet_ne : e.det ≠ 0 := ne_of_gt e.det_pos
    have hq_gt : e.det < q := by
      have hmul : 1 * e.det < ((e.s22 / e.det) * v1 ^ 2 + 2 * (-e.s12 / e.det) * v1 * v2 +
          (e.s11 / e.det) * v2 ^ 2) * e.det := mul_lt_mul_of_pos_right hgt e.det_pos
      have hlhs : ((e.s22 / e.det) * v1 ^ 2 + 2 * (-e.s12 / e.det) * v1 * v2 +
          (e.s11 / e.det) * v2 ^ 2) * e.det = q := by dsimp [q]; field_simp; ring
      linarith
    have hq_pos : 0 < q := lt_trans e.det_pos hq_gt
    let u : ℝ × ℝ := (e.s22 * v1 - e.s12 * v2, -e.s12 * v1 + e.s11 * v2)
    have hu_dot : u.1 * v1 + u.2 * v2 = q := by dsimp [u, q]; ring
    have hu_quad : e.s11 * u.1 ^ 2 + 2 * e.s12 * u.1 * u.2 + e.s22 * u.2 ^ 2 = e.det * q := by
      dsimp [u, q, ShapeEllipse.det]; ring
    have hw_lt : e.halfWidth u < q := by
      dsimp [ShapeEllipse.halfWidth]; rw [hu_quad]
      exact (Real.sqrt_lt' hq_pos).mpr (by nlinarith)
    have hsup_lt : e.supportFn u < u.1 * z.1 + u.2 * z.2 := by
      have hdot : u.1 * z.1 + u.2 * z.2 = e.cx * u.1 + e.cy * u.2 + q := by
        rw [← hu_dot]; dsimp [v1, v2]; ring
      dsimp [ShapeEllipse.supportFn]; linarith
    have hu_ne : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := by
      intro h0
      have h1 : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      have h2 : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
      rw [h1, h2] at hu_quad
      have : e.det * q = 0 := by linarith
      nlinarith [mul_pos e.det_pos hq_pos]
    have hsup_pos : 0 < e.supportFn u := by
      have h1 := (ShapeEllipse.subset_iff_supportFn_le unitDiskEllipse e).mp
        (by rwa [unitDiskEllipse_toSet]) u
      have h2 : 0 < unitDiskEllipse.supportFn u := by
        simp only [unitDiskEllipse, ShapeEllipse.supportFn, ShapeEllipse.halfWidth, zero_mul,
          mul_zero, add_zero, zero_add, one_mul]
        exact Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hu_ne))
      linarith
    let p : ℝ × ℝ := (u.1 / e.supportFn u, u.2 / e.supportFn u)
    have hp_f : p ∈ f.toSet := by
      rw [hf_eq]
      intro w hw
      have hdw := e.dot_le_supportFn hw u
      dsimp [p]
      have : u.1 / e.supportFn u * w.1 + u.2 / e.supportFn u * w.2 =
          (u.1 * w.1 + u.2 * w.2) / e.supportFn u := by ring
      rw [this, div_le_one hsup_pos]
      exact hdw
    have hzp := hz p hp_f
    dsimp [p] at hzp
    have : z.1 * (u.1 / e.supportFn u) + z.2 * (u.2 / e.supportFn u) =
        (u.1 * z.1 + u.2 * z.2) / e.supportFn u := by ring
    rw [this, div_le_one hsup_pos] at hzp
    linarith
  · intro hz p hp
    rw [hf_eq] at hp
    have := hp z hz
    linarith

/-- For any two ellipses `e₁ ⊂neq e₂`, only finitely many `w ∈ ℝ` satisfy
`e₁.supportFn (uStereo w) = e₂.supportFn (uStereo w)`. -/
private lemma finite_tangency_stereo (e₁ e₂ : ShapeEllipse)
    (h12 : e₁.toSet ⊆ e₂.toSet) (hneq : ¬ e₂.toSet ⊆ e₁.toSet) :
    {w : ℝ | e₁.supportFn (uStereo w) = e₂.supportFn (uStereo w)}.Finite := by
  -- Use the direct degree-`≤ 8` polynomial `R(w)` obtained by squaring `(w₂ - w₁) = ⟨c₁ - c₂, u⟩` twice,
  -- OR better: normalize `e₂ ↦ B²` via `e' := e₂.northNorm e₁` and show `{v ∈ S¹ | e'.supportFn v = 1}`
  -- is finite via `dualQuartic e'`, then pull back along the injective map `w ↦ Mᵀ u(w) / ‖Mᵀ u(w)‖`!
  -- Let's do the `e' := e₂.northNorm e₁` proof:
  let e' := e₂.northNorm e₁
  have he'B : e'.toSet ⊆ unitDisk2D := by
    rw [← e₂.northNorm_self]; exact (ShapeEllipse.northNorm_subset_iff e₂ e₁ e₂).mpr h12
  have he'neq : ¬ unitDisk2D ⊆ e'.toSet := by
    intro h; apply hneq
    rw [← ShapeEllipse.northNorm_subset_iff e₂ e₂ e₁, e₂.northNorm_self]
    exact h
  -- Define the degree-`≤ 4` polynomial `P = A₀ + A₁ X + A₂ X² + A₃ X³ + A₄ X⁴`:
  let P : Polynomial ℝ :=
    Polynomial.C (dualCoeff0 e') + Polynomial.C (dualCoeff1 e') * Polynomial.X +
    Polynomial.C (dualCoeff2 e') * Polynomial.X ^ 2 +
    Polynomial.C (dualCoeff3 e') * Polynomial.X ^ 3 +
    Polynomial.C (dualCoeff4 e') * Polynomial.X ^ 4
  have hPeval : ∀ w : ℝ, P.eval w = dualQuartic e' w := by
    intro w
    dsimp [P, dualQuartic, dualCoeff0, dualCoeff1, dualCoeff2, dualCoeff3, dualCoeff4, uStereo]
    have hne : 1 + w ^ 2 ≠ 0 := by positivity
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
    field_simp
    ring
  have hP_ne0 : P ≠ 0 := by
    intro hP0
    apply he'neq
    rw [← unitDiskEllipse_toSet, ShapeEllipse.subset_iff_supportFn_angle]
    intro θ
    rw [unitDiskEllipse_supportFn _ (Real.cos_sq_add_sin_sq θ)]
    by_cases hsouth : Real.sin θ = -1
    · have hcos : Real.cos θ = 0 := by nlinarith [Real.cos_sq_add_sin_sq θ]
      rw [hcos, hsouth]
      -- From `P = 0`, `dualCoeff4 e' = 0`, i.e., `(1 + e'.cy)^2 = e'.s22`:
      have hA4 : dualCoeff4 e' = 0 := by
        have hc := congrArg (fun q => Polynomial.coeff q 4) hP0
        simp [P] at hc
        exact hc
      have hcy_ge : -1 ≤ e'.cy := by
        have h1 := (ShapeEllipse.subset_unitDisk_iff e').mp he'B (Real.pi / 2)
        have h2 := (ShapeEllipse.subset_unitDisk_iff e').mp he'B (-(Real.pi / 2))
        rw [Real.cos_neg, Real.sin_neg] at h2
        simp only [Real.cos_pi_div_two, Real.sin_pi_div_two,
          ShapeEllipse.supportFn, ShapeEllipse.halfWidth] at h1 h2
        have hrt : 0 ≤ Real.sqrt (e'.s11 * 0 ^ 2 + 2 * e'.s12 * 0 * -1 + e'.s22 * (-1) ^ 2) :=
          Real.sqrt_nonneg _
        linarith
      have h1cy : 0 ≤ 1 + e'.cy := by linarith
      have hs22 : e'.s22 = (1 + e'.cy) ^ 2 := by dsimp [dualCoeff4] at hA4; linarith
      simp only [ShapeEllipse.supportFn, ShapeEllipse.halfWidth, mul_zero, zero_add, mul_neg,
        mul_one, sq, neg_neg]
      have hrt : Real.sqrt (-(0 : ℝ) + e'.s22) = 1 + e'.cy := by
        rw [neg_zero, zero_add, hs22, Real.sqrt_sq h1cy]
      linarith
    · -- Stereographic preimage `w = cos θ / (1 + sin θ)`:
      have hden : 1 + Real.sin θ ≠ 0 := by
        intro h; apply hsouth; linarith
      let w := Real.cos θ / (1 + Real.sin θ)
      have huw : uStereo w = (Real.cos θ, Real.sin θ) := by
        dsimp [uStereo, w]
        have hcs := Real.cos_sq_add_sin_sq θ
        have h1 : 1 + (Real.cos θ / (1 + Real.sin θ)) ^ 2 = 2 / (1 + Real.sin θ) := by
          field_simp; nlinarith
        rw [h1]
        ext
        · dsimp; field_simp
        · dsimp; field_simp; nlinarith
      have hQ0 : dualQuartic e' w = 0 := by rw [← hPeval, hP0, Polynomial.eval_zero]
      -- From `dualQuartic e' w = 0`: `(1 - h(u)) * (1 + h(-u)) = 0`, and `1 + h(-u) > 0`!
      have hfac : dualQuartic e' w =
          (1 + w ^ 2) ^ 2 * (1 - e'.supportFn (uStereo w)) *
            (1 + e'.supportFn (-(uStereo w).1, -(uStereo w).2)) := by
        dsimp [dualQuartic, ShapeEllipse.supportFn, ShapeEllipse.halfWidth]
        have hsq := Real.sq_sqrt (e'.quadForm_nonneg (uStereo w))
        have hneg : e'.s11 * (-(uStereo w).1) ^ 2 + 2 * e'.s12 * (-(uStereo w).1) * (-(uStereo w).2) +
            e'.s22 * (-(uStereo w).2) ^ 2 =
            e'.s11 * (uStereo w).1 ^ 2 + 2 * e'.s12 * (uStereo w).1 * (uStereo w).2 +
            e'.s22 * (uStereo w).2 ^ 2 := by ring
        rw [hneg]
        nlinarith
      rw [hfac, huw] at hQ0
      have hpos1 : 0 < (1 + w ^ 2) ^ 2 := by positivity
      have hpos2 : 0 < 1 + e'.supportFn (-Real.cos θ, -Real.sin θ) := by
        have hle1 : e'.supportFn (Real.cos θ, Real.sin θ) ≤ 1 :=
          (ShapeEllipse.subset_unitDisk_iff e').mp he'B θ
        have hwpos : 0 < e'.halfWidth (Real.cos θ, Real.sin θ) :=
          e'.halfWidth_pos (by rw [Real.cos_sq_add_sin_sq]; norm_num)
        have havg := e'.halfWidth_eq_avg (Real.cos θ, Real.sin θ)
        linarith
      have h1h : 1 - e'.supportFn (Real.cos θ, Real.sin θ) = 0 := by
        have hpos12 : 0 < (1 + w ^ 2) ^ 2 * (1 + e'.supportFn (-Real.cos θ, -Real.sin θ)) :=
          mul_pos hpos1 hpos2
        have hQ0' : (1 + w ^ 2) ^ 2 * (1 + e'.supportFn (-Real.cos θ, -Real.sin θ)) *
            (1 - e'.supportFn (Real.cos θ, Real.sin θ)) = 0 := by
          dsimp at hQ0; linarith
        exact (mul_eq_zero.mp hQ0').resolve_left (ne_of_gt hpos12)
      linarith
  -- Now map `w ↦ v(w) = M⁻ᵀ uStereo(w) / ‖M⁻ᵀ uStereo(w)‖` (injective on `w`!):
  -- Specifically, `e₁.supportFn (uStereo w) = e₂.supportFn (uStereo w)` implies
  -- `e'.supportFn (v_unit w) = 1` where `Mᵀ (v_raw w) = uStereo w`!
  let m11 := Real.sqrt (e₂.s22 / e₂.det)
  let m12 := -e₂.s12 / Real.sqrt (e₂.s22 * e₂.det)
  let m22 := 1 / Real.sqrt e₂.s22
  have hm11_pos : 0 < m11 := Real.sqrt_pos.mpr (div_pos e₂.s22_pos e₂.hdet)
  have hm22_pos : 0 < m22 := one_div_pos.mpr (Real.sqrt_pos.mpr e₂.s22_pos)
  let vRaw (w : ℝ) : ℝ × ℝ :=
    let u := uStereo w
    (u.1 / m11, (u.2 - m12 * (u.1 / m11)) / m22)
  have hvRaw_ne : ∀ w, (vRaw w).1 ^ 2 + (vRaw w).2 ^ 2 ≠ 0 := by
    intro w h0
    have h1 : (vRaw w).1 = 0 := by nlinarith [sq_nonneg (vRaw w).1, sq_nonneg (vRaw w).2]
    have h2 : (vRaw w).2 = 0 := by nlinarith [sq_nonneg (vRaw w).1, sq_nonneg (vRaw w).2]
    have hu1 : (uStereo w).1 = 0 := by
      dsimp [vRaw] at h1; exact (div_eq_zero_iff.mp h1).resolve_right (ne_of_gt hm11_pos)
    have hu2 : (uStereo w).2 = 0 := by
      dsimp [vRaw] at h2
      rw [hu1, zero_div, mul_zero, sub_zero] at h2
      exact (div_eq_zero_iff.mp h2).resolve_right (ne_of_gt hm22_pos)
    have hunit : (uStereo w).1 ^ 2 + (uStereo w).2 ^ 2 = 1 := by
      dsimp [uStereo]
      have hne : 1 + w ^ 2 ≠ 0 := by positivity
      field_simp; ring
    rw [hu1, hu2] at hunit; norm_num at hunit
  let vUnit (w : ℝ) : ℝ × ℝ :=
    let r := Real.sqrt ((vRaw w).1 ^ 2 + (vRaw w).2 ^ 2)
    ((vRaw w).1 / r, (vRaw w).2 / r)
  have hvUnit_inj : Function.Injective vUnit := by
    intro w₁ w₂ heq
    let r₁ := Real.sqrt ((vRaw w₁).1 ^ 2 + (vRaw w₁).2 ^ 2)
    let r₂ := Real.sqrt ((vRaw w₂).1 ^ 2 + (vRaw w₂).2 ^ 2)
    have hr₁ : 0 < r₁ := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm (hvRaw_ne w₁)))
    have hr₂ : 0 < r₂ := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm (hvRaw_ne w₂)))
    have h1 : (vRaw w₁).1 / r₁ = (vRaw w₂).1 / r₂ := congrArg Prod.fst heq
    have h2 : (vRaw w₁).2 / r₁ = (vRaw w₂).2 / r₂ := congrArg Prod.snd heq
    -- Recover `uStereo w₁ = (r₁ / r₂) • uStereo w₂`, and since both have unit norm and `r₁/r₂ > 0`, `uStereo w₁ = uStereo w₂`!
    let lam := r₁ / r₂
    have hlam : 0 < lam := div_pos hr₁ hr₂
    have hv1 : (vRaw w₁).1 = lam * (vRaw w₂).1 := by
      dsimp [lam]; have := ne_of_gt hr₁; have := ne_of_gt hr₂; field_simp at h1 ⊢; linarith
    have hv2 : (vRaw w₁).2 = lam * (vRaw w₂).2 := by
      dsimp [lam]; have := ne_of_gt hr₁; have := ne_of_gt hr₂; field_simp at h2 ⊢; linarith
    have hu1 : (uStereo w₁).1 = lam * (uStereo w₂).1 := by
      have hm11 : m11 ≠ 0 := ne_of_gt hm11_pos
      dsimp [vRaw] at hv1
      calc (uStereo w₁).1 = m11 * ((uStereo w₁).1 / m11) := by field_simp
        _ = m11 * (lam * ((uStereo w₂).1 / m11)) := by rw [hv1]
        _ = lam * (uStereo w₂).1 := by field_simp
    have hu2 : (uStereo w₁).2 = lam * (uStereo w₂).2 := by
      have hm22 : m22 ≠ 0 := ne_of_gt hm22_pos
      dsimp [vRaw] at hv2
      have hsub : (uStereo w₁).2 - m12 * ((uStereo w₁).1 / m11) =
          lam * ((uStereo w₂).2 - m12 * ((uStereo w₂).1 / m11)) := by
        calc (uStereo w₁).2 - m12 * ((uStereo w₁).1 / m11)
            = m22 * (((uStereo w₁).2 - m12 * ((uStereo w₁).1 / m11)) / m22) := by field_simp
          _ = m22 * (lam * (((uStereo w₂).2 - m12 * ((uStereo w₂).1 / m11)) / m22)) := by rw [hv2]
          _ = lam * ((uStereo w₂).2 - m12 * ((uStereo w₂).1 / m11)) := by field_simp
      rw [hu1] at hsub
      have hcancel : m12 * (lam * (uStereo w₂).1 / m11) = lam * (m12 * ((uStereo w₂).1 / m11)) := by ring
      linarith
    have hn1 : (uStereo w₁).1 ^ 2 + (uStereo w₁).2 ^ 2 = 1 := uStereo_unit w₁
    have hn2 : (uStereo w₂).1 ^ 2 + (uStereo w₂).2 ^ 2 = 1 := uStereo_unit w₂
    rw [hu1, hu2] at hn1
    have hlam_sq : lam ^ 2 = 1 := by
      have hfac : (lam * (uStereo w₂).1) ^ 2 + (lam * (uStereo w₂).2) ^ 2 =
          lam ^ 2 * ((uStereo w₂).1 ^ 2 + (uStereo w₂).2 ^ 2) := by ring
      rw [hfac, hn2, mul_one] at hn1
      exact hn1
    have hlam1 : lam = 1 := by nlinarith
    rw [hlam1, one_mul] at hu1 hu2
    -- From `uStereo w₁ = uStereo w₂`: `2w₁/(1+w₁²) = 2w₂/(1+w₂²)` and `(1-w₁²)/(1+w₁²) = (1-w₂²)/(1+w₂²)` -> `w₁ = w₂`!
    dsimp [uStereo] at hu1 hu2
    have hd1 : 1 + w₁ ^ 2 ≠ 0 := by positivity
    have hd2 : 1 + w₂ ^ 2 ≠ 0 := by positivity
    have hsq_eq : w₁ ^ 2 = w₂ ^ 2 := by
      have := (div_eq_div_iff hd1 hd2).mp hu2
      nlinarith
    have := (div_eq_div_iff hd1 hd2).mp hu1
    rw [hsq_eq] at this
    nlinarith [sq_nonneg w₂]
  -- Show `{v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 = 1 ∧ e'.supportFn v = 1}` is finite:
  have hfin_v : {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 = 1 ∧ e'.supportFn v = 1}.Finite := by
    have hsub_fin : {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 = 1 ∧ e'.supportFn v = 1} ⊆
        insert ((0 : ℝ), (-1 : ℝ)) (uStereo '' {w : ℝ | P.eval w = 0}) := by
      intro v ⟨hv1, hv2⟩
      by_cases hvs : v.2 = -1
      · left
        have hvx : v.1 = 0 := by nlinarith
        exact Prod.ext hvx hvs
      · right
        have hden : 1 + v.2 ≠ 0 := by intro h; apply hvs; linarith
        let w := v.1 / (1 + v.2)
        have huw : uStereo w = v := by
          dsimp [uStereo, w]
          have h1 : 1 + (v.1 / (1 + v.2)) ^ 2 = 2 / (1 + v.2) := by field_simp; nlinarith
          rw [h1]
          ext
          · dsimp; field_simp
          · dsimp; field_simp; nlinarith
        refine ⟨w, ?_, huw⟩
        change P.eval w = 0
        rw [hPeval]
        dsimp [dualQuartic]
        have hfac : (1 + w ^ 2) ^ 2 * ((1 - (e'.cx * (uStereo w).1 + e'.cy * (uStereo w).2)) ^ 2 -
            (e'.s11 * (uStereo w).1 ^ 2 + 2 * e'.s12 * (uStereo w).1 * (uStereo w).2 +
              e'.s22 * (uStereo w).2 ^ 2)) =
            (1 + w ^ 2) ^ 2 * (1 - e'.supportFn (uStereo w)) *
              (1 + e'.supportFn (-(uStereo w).1, -(uStereo w).2)) := by
          dsimp [ShapeEllipse.supportFn, ShapeEllipse.halfWidth]
          have hsq := Real.sq_sqrt (e'.quadForm_nonneg (uStereo w))
          have hneg : e'.s11 * (-(uStereo w).1) ^ 2 + 2 * e'.s12 * (-(uStereo w).1) * (-(uStereo w).2) +
              e'.s22 * (-(uStereo w).2) ^ 2 =
              e'.s11 * (uStereo w).1 ^ 2 + 2 * e'.s12 * (uStereo w).1 * (uStereo w).2 +
              e'.s22 * (uStereo w).2 ^ 2 := by ring
          rw [hneg]; nlinarith
        rw [hfac, huw, hv2]; ring
    have hroots : {w : ℝ | P.eval w = 0}.Finite := by
      have hsub : {w : ℝ | P.eval w = 0} ⊆ (P.roots.toFinset : Set ℝ) := by
        intro w hw
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0]
        exact hw
      exact (P.roots.toFinset.finite_toSet).subset hsub
    exact ((hroots.image uStereo).insert (0, -1)).subset hsub_fin
  -- Finally show every `w` with `e₁.supportFn (uStereo w) = e₂.supportFn (uStereo w)` maps via `vUnit`
  -- into `{v | v.1^2 + v.2^2 = 1 ∧ e'.supportFn v = 1}`!
  refine (hfin_v.preimage (hvUnit_inj.injOn)).subset ?_
  intro w hw
  change (vUnit w).1 ^ 2 + (vUnit w).2 ^ 2 = 1 ∧ e'.supportFn (vUnit w) = 1
  let r := Real.sqrt ((vRaw w).1 ^ 2 + (vRaw w).2 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm (hvRaw_ne w)))
  have hr_sq : r ^ 2 = (vRaw w).1 ^ 2 + (vRaw w).2 ^ 2 := Real.sq_sqrt (by positivity)
  have hunit_v : (vUnit w).1 ^ 2 + (vUnit w).2 ^ 2 = 1 := by
    dsimp [vUnit]
    have hrne : r ≠ 0 := ne_of_gt hr_pos
    have h1 : ((vRaw w).1 / r) ^ 2 + ((vRaw w).2 / r) ^ 2 = ((vRaw w).1 ^ 2 + (vRaw w).2 ^ 2) / r ^ 2 := by ring
    change ((vRaw w).1 / r) ^ 2 + ((vRaw w).2 / r) ^ 2 = 1
    rw [h1, ← hr_sq, div_self (pow_ne_zero 2 hrne)]
  refine ⟨hunit_v, ?_⟩
  have htop1 : (e₂.northNorm e₂).supportFn (vUnit w) = 1 := by
    have hsub1 : (e₂.northNorm e₂).toSet ⊆ unitDiskEllipse.toSet := by
      rw [e₂.northNorm_self, unitDiskEllipse_toSet]
    have hsub2 : unitDiskEllipse.toSet ⊆ (e₂.northNorm e₂).toSet := by
      rw [e₂.northNorm_self, unitDiskEllipse_toSet]
    have h1 := (ShapeEllipse.subset_iff_supportFn_le _ _).mp hsub1 (vUnit w)
    have h2 := (ShapeEllipse.subset_iff_supportFn_le _ _).mp hsub2 (vUnit w)
    rw [unitDiskEllipse_supportFn _ hunit_v] at h1 h2
    linarith
  have hMt : (m11 * (vRaw w).1 + 0 * (vRaw w).2, m12 * (vRaw w).1 + m22 * (vRaw w).2) = uStereo w := by
    dsimp [vRaw]
    have hm11 : m11 ≠ 0 := ne_of_gt hm11_pos
    have hm22 : m22 ≠ 0 := ne_of_gt hm22_pos
    ext <;> dsimp <;> field_simp <;> ring
  have hdiff : (e₂.northNorm e₂).supportFn (vUnit w) - e'.supportFn (vUnit w) =
      (e₂.supportFn (uStereo w) - e₁.supportFn (uStereo w)) / r := by
    dsimp [e', ShapeEllipse.northNorm]
    rw [ShapeEllipse.affineMap_supportFn, ShapeEllipse.affineMap_supportFn]
    have harg : (m11 * (vUnit w).1 + 0 * (vUnit w).2, m12 * (vUnit w).1 + m22 * (vUnit w).2) =
        ((1 / r) * (uStereo w).1, (1 / r) * (uStereo w).2) := by
      have h1 : m11 * (vRaw w).1 + 0 * (vRaw w).2 = (uStereo w).1 := congrArg Prod.fst hMt
      have h2 : m12 * (vRaw w).1 + m22 * (vRaw w).2 = (uStereo w).2 := congrArg Prod.snd hMt
      have hv1 : (vUnit w).1 = (vRaw w).1 / r := rfl
      have hv2 : (vUnit w).2 = (vRaw w).2 / r := rfl
      rw [hv1, hv2]
      ext <;> dsimp
      · rw [← h1]; ring
      · rw [← h2]; ring
    rw [harg, e₂.supportFn_smul (le_of_lt (one_div_pos.mpr hr_pos)) (uStereo w),
      e₁.supportFn_smul (le_of_lt (one_div_pos.mpr hr_pos)) (uStereo w)]
    ring
  rw [htop1, hw, sub_self, zero_div] at hdiff
  linarith

private lemma lem_6_2_boost_kill
    (hLem61 :
      ∀ (e : ShapeEllipse) (η : ℝ),
        0 ≤ η → η ≤ (1 / 1000 : ℝ) →
        e.toSet ⊆ unitDisk2D → e.nearDisk η →
        let δ := 1 - e.supportFn (0, 1)
        0 ≤ δ ∧
        (∃ eDual : ShapeEllipse,
          eDual.toSet = e.polarDualSet ∧
          δ ≤ eDual.supportFn (0, 1) - 1 ∧
          eDual.supportFn (0, 1) - 1 ≤ (1 + 20 * η) * δ) ∧
        (∀ ρ : ℝ, 0 < ρ → ρ ≤ Real.sqrt (2 * η) →
          ∃ e' : ShapeEllipse,
            e'.toSet = boostPoint ρ '' e.toSet ∧
            e'.toSet ⊆ unitDisk2D ∧
            e'.area = e.area / (boostGamma ρ e) ^ ((3 : ℝ) / 2) ∧
            (95 / 100 : ℝ) * (Real.pi / (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ) ^ ((3 : ℝ) / 2)) ≤ e'.area ∧
            e'.area ≤
              (105 / 100 : ℝ) * (Real.pi / (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ) ^ ((3 : ℝ) / 2))))
    (M_exp : ℕ) (hM : 2 ≤ M_exp) (hNoExp : ¬ HasExpAreaGridEmbedding M_exp)
    (G : (Fin 4 → Fin M_exp) → ShapeEllipse)
    (hGB : ∀ x, (G x).toSet ⊆ unitDisk2D ∧ (G x).nearDisk (1 / 1000))
    (hGord : ∀ x y, x ≤ y ↔ (G x).toSet ⊆ (G y).toSet)
    (hδpos : ∀ x, 0 < 1 - (G x).supportFn (0, 1))
    (hδratio : ∀ (y : Fin 3 → Fin M_exp) (t : Fin M_exp) (ht : t.1 + 1 < M_exp),
      90 * (1 - (G (Fin.snoc y ⟨t.1 + 1, ht⟩)).supportFn (0, 1)) ≤
        1 - (G (Fin.snoc y t)).supportFn (0, 1)) :
    False := by
  have _ := hM
  have h3ne : (Finset.univ : Finset (Fin 3 → Fin M_exp)).Nonempty :=
    ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩
  let tLast : Fin M_exp := ⟨M_exp - 1, by omega⟩
  let δmin : ℝ := Finset.univ.inf' h3ne (fun y => 1 - (G (Fin.snoc y tLast)).supportFn (0, 1))
  have hδmin_pos : 0 < δmin := by
    dsimp [δmin]; rw [Finset.lt_inf'_iff]; intro y _; exact hδpos _
  have hδmin_le : ∀ x : Fin 4 → Fin M_exp, δmin ≤ 1 - (G x).supportFn (0, 1) := by
    intro x
    let y : Fin 3 → Fin M_exp := fun i => x i.castSucc
    have hle : x ≤ Fin.snoc y tLast := by
      intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [Fin.snoc_last]; change (x 3).1 ≤ M_exp - 1; omega
      · simp [y]
    have hsub := (hGord x (Fin.snoc y tLast)).mp hle
    have hsup := (ShapeEllipse.subset_iff_supportFn_le _ _).mp hsub (0, 1)
    have hinf : δmin ≤ 1 - (G (Fin.snoc y tLast)).supportFn (0, 1) :=
      Finset.inf'_le _ (Finset.mem_univ y)
    linarith
  have hδmin_ub : δmin ≤ 2 * (1 / 1000 : ℝ) := by
    let y0 : Fin 3 → Fin M_exp := fun _ => ⟨0, by omega⟩
    have hinf : δmin ≤ 1 - (G (Fin.snoc y0 tLast)).supportFn (0, 1) :=
      Finset.inf'_le _ (Finset.mem_univ y0)
    have hnear := (abs_le.mp ((hGB (Fin.snoc y0 tLast)).2 (Real.pi / 2))).1
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two] at hnear
    linarith
  let ρ := Real.sqrt δmin
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hδmin_pos
  have hρ_ub : ρ ≤ Real.sqrt (2 * (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hδmin_ub
  have hρ_sq : ρ ^ 2 = δmin := Real.sq_sqrt (le_of_lt hδmin_pos)
  have hGboost : ∀ x, ∃ e' : ShapeEllipse,
      e'.toSet = boostPoint ρ '' (G x).toSet ∧
      e'.toSet ⊆ unitDisk2D ∧
      e'.area = (G x).area / (boostGamma ρ (G x)) ^ ((3 : ℝ) / 2) ∧
      (95 / 100 : ℝ) * (Real.pi / (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * (1 - (G x).supportFn (0, 1))) ^ ((3 : ℝ) / 2)) ≤ e'.area ∧
      e'.area ≤
        (105 / 100 : ℝ) * (Real.pi / (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * (1 - (G x).supportFn (0, 1))) ^ ((3 : ℝ) / 2)) :=
    fun x => (hLem61 (G x) (1 / 1000) (by norm_num) (le_refl _) (hGB x).1 (hGB x).2).2.2 ρ hρ_pos hρ_ub
  let Gb : (Fin 4 → Fin M_exp) → ShapeEllipse := fun x => Classical.choose (hGboost x)
  have hGb_spec := fun x => Classical.choose_spec (hGboost x)
  apply hNoExp
  refine ⟨Gb, ?_, ?_⟩
  · intro x y
    rw [hGord, (hGb_spec x).1, (hGb_spec y).1]
    constructor
    · exact Set.image_mono
    · intro hsub p hp
      have him : boostPoint ρ p ∈ boostPoint ρ '' (G y).toSet := hsub ⟨p, hp, rfl⟩
      obtain ⟨q, hq, hqp⟩ := him
      have hpeq : q = p := boostPoint_injOn_unitDisk ρ hρ_pos ((hGB y).1 hq) ((hGB x).1 hp) hqp
      rwa [← hpeq]
  · intro y t ht
    let x₁ : Fin 4 → Fin M_exp := Fin.snoc y t
    let x₂ : Fin 4 → Fin M_exp := Fin.snoc y ⟨t.1 + 1, ht⟩
    let δ₁ := 1 - (G x₁).supportFn (0, 1)
    let δ₂ := 1 - (G x₂).supportFn (0, 1)
    have h1 := (hGb_spec x₁).2.2.2.2
    have h2 := (hGb_spec x₂).2.2.2.1
    have hδ₂_ge : δmin ≤ δ₂ := hδmin_le x₂
    have hrat := hδratio y t ht
    have hρinv2 : ρ⁻¹ ^ 2 = δmin⁻¹ := by rw [inv_pow, hρ_sq]
    have hA2_ge : 1 / 2 ≤ (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ₂ := by
      rw [hρinv2]
      have : 1 ≤ δmin⁻¹ * δ₂ := by rw [inv_mul_eq_div, one_le_div hδmin_pos]; exact hδ₂_ge
      linarith
    have hdom : 30 * (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ₂) ≤ 1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ₁ := by
      have hpos : 0 < ρ⁻¹ ^ 2 := by positivity
      have h90 : 90 * ((1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ₂) ≤ (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ₁ := by
        nlinarith
      linarith
    have hB2_pos : 0 < 1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ₂ := by linarith
    have hB1_pos : 0 < 1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ₁ := by linarith
    have h30_pow : (3 : ℝ) ≤ (30 : ℝ) ^ ((3 : ℝ) / 2) := by
      have hsq : ((30 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 27000 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 30) ((3 : ℝ) / 2)]
    have hpow_le : (3 : ℝ) * (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ₂) ^ ((3 : ℝ) / 2) ≤
        (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ₁) ^ ((3 : ℝ) / 2) := by
      calc (3 : ℝ) * (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ₂) ^ ((3 : ℝ) / 2)
          ≤ (30 : ℝ) ^ ((3 : ℝ) / 2) * (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ₂) ^ ((3 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right h30_pow (Real.rpow_nonneg (le_of_lt hB2_pos) _)
        _ = (30 * (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ₂)) ^ ((3 : ℝ) / 2) := by
            rw [Real.mul_rpow (by norm_num) (le_of_lt hB2_pos)]
        _ ≤ (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ₁) ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hdom (by norm_num)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hp1 : 0 < (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ₁) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hB1_pos _
    have hp2 : 0 < (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ₂) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hB2_pos _
    have hdiv_le : 3 * (Real.pi / (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ₁) ^ ((3 : ℝ) / 2)) ≤
        Real.pi / (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ₂) ^ ((3 : ℝ) / 2) := by
      rw [mul_div_assoc', div_le_div_iff₀ hp1 hp2]
      nlinarith
    have hq1_pos : 0 < Real.pi / (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ₁) ^ ((3 : ℝ) / 2) :=
      div_pos hpi hp1
    have h1' : (Gb x₁).area ≤
        (105 / 100 : ℝ) * (Real.pi / (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ₁) ^ ((3 : ℝ) / 2)) := h1
    have h2' : (95 / 100 : ℝ) * (Real.pi / (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ₂) ^ ((3 : ℝ) / 2)) ≤
        (Gb x₂).area := h2
    change 2 * (Gb x₁).area ≤ (Gb x₂).area
    linarith

private lemma lem_6_2_shrinking
    (hLem61 :
      ∀ (e : ShapeEllipse) (η : ℝ),
        0 ≤ η → η ≤ (1 / 1000 : ℝ) →
        e.toSet ⊆ unitDisk2D → e.nearDisk η →
        let δ := 1 - e.supportFn (0, 1)
        0 ≤ δ ∧
        (∃ eDual : ShapeEllipse,
          eDual.toSet = e.polarDualSet ∧
          δ ≤ eDual.supportFn (0, 1) - 1 ∧
          eDual.supportFn (0, 1) - 1 ≤ (1 + 20 * η) * δ) ∧
        (∀ ρ : ℝ, 0 < ρ → ρ ≤ Real.sqrt (2 * η) →
          ∃ e' : ShapeEllipse,
            e'.toSet = boostPoint ρ '' e.toSet ∧
            e'.toSet ⊆ unitDisk2D ∧
            e'.area = e.area / (boostGamma ρ e) ^ ((3 : ℝ) / 2) ∧
            (95 / 100 : ℝ) * (Real.pi / (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ) ^ ((3 : ℝ) / 2)) ≤ e'.area ∧
            e'.area ≤
              (105 / 100 : ℝ) * (Real.pi / (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ) ^ ((3 : ℝ) / 2))))
    (M_exp : ℕ) (hM : 2 ≤ M_exp) (hNoExp : ¬ HasExpAreaGridEmbedding M_exp)
    (E4 : (Fin 4 → Fin (M_exp + 3)) → ShapeEllipse)
    (hE4B : ∀ x, (E4 x).toSet ⊆ unitDisk2D ∧ (E4 x).nearDisk (1 / 10000))
    (hE4ord : ∀ x y, x ≤ y ↔ (E4 x).toSet ⊆ (E4 y).toSet)
    (hE4lex : ∀ x y : Fin 4 → Fin (M_exp + 3), x 3 < y 3 → (E4 x).supportFn (0, 1) < (E4 y).supportFn (0, 1))
    (hd_pos : ∀ (y : Fin 3 → Fin (M_exp + 3)) (t : Fin (M_exp + 3)) (ht : t.1 + 1 < M_exp + 3),
      0 < (E4 (Fin.snoc y ⟨t.1 + 1, ht⟩)).supportFn (0, 1) - (E4 (Fin.snoc y t)).supportFn (0, 1))
    (hShr : ∀ (y y' : Fin 3 → Fin (M_exp + 3)) (t : Fin (M_exp + 3))
      (ht1 : t.1 + 1 < M_exp + 3) (ht2 : t.1 + 2 < M_exp + 3),
      100 * ((E4 (Fin.snoc y' ⟨t.1 + 2, ht2⟩)).supportFn (0, 1) - (E4 (Fin.snoc y' ⟨t.1 + 1, ht1⟩)).supportFn (0, 1)) ≤
        (E4 (Fin.snoc y ⟨t.1 + 1, ht1⟩)).supportFn (0, 1) - (E4 (Fin.snoc y t)).supportFn (0, 1)) :
    False := by
  let M_A4 := M_exp + 3
  let topIdx : Fin 4 → Fin M_A4 := Fin.snoc (fun _ => ⟨M_A4 - 1, by omega⟩) ⟨M_A4 - 2, by omega⟩
  have htopIdx3 : topIdx 3 = ⟨M_A4 - 2, by omega⟩ := Fin.snoc_last (α := fun _ => Fin M_A4) _ _
  let eTop := E4 topIdx
  let embM (x : Fin 4 → Fin M_exp) : Fin 4 → Fin M_A4 := fun i => ⟨(x i).1, by omega⟩
  let G (x : Fin 4 → Fin M_exp) : ShapeEllipse := eTop.northNorm (E4 (embM x))
  have hG_sub : ∀ x, (E4 (embM x)).toSet ⊆ eTop.toSet := by
    intro x
    rw [← hE4ord]
    intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [topIdx, Fin.snoc_last, embM]; change (x 3).1 ≤ M_A4 - 2; omega
    · simp only [topIdx, Fin.snoc_castSucc, embM]; change (x i'.castSucc).1 ≤ M_A4 - 1; omega
  have htail : ∀ (y : Fin 3 → Fin M_A4) (t : Fin M_A4) (ht : t.1 + 1 < M_A4),
      t.1 + 1 ≤ M_A4 - 2 →
      (E4 (Fin.snoc y ⟨t.1 + 1, ht⟩)).supportFn (0, 1) - (E4 (Fin.snoc y t)).supportFn (0, 1) ≤
        eTop.supportFn (0, 1) - (E4 (Fin.snoc y t)).supportFn (0, 1) ∧
      eTop.supportFn (0, 1) - (E4 (Fin.snoc y t)).supportFn (0, 1) ≤
        (103 / 100 : ℝ) *
          ((E4 (Fin.snoc y ⟨t.1 + 1, ht⟩)).supportFn (0, 1) - (E4 (Fin.snoc y t)).supportFn (0, 1)) := by
    intro y t ht htle
    have hlo : (E4 (Fin.snoc y ⟨t.1 + 1, ht⟩)).supportFn (0, 1) ≤ eTop.supportFn (0, 1) := by
      have hle : Fin.snoc y ⟨t.1 + 1, ht⟩ ≤ topIdx := by
        intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [topIdx, Fin.snoc_last]; exact htle
        · simp only [topIdx, Fin.snoc_castSucc]; change (y i').1 ≤ M_A4 - 1; omega
      exact (ShapeEllipse.subset_iff_supportFn_le _ _).mp ((hE4ord _ _).mp hle) (0, 1)
    have htop_lt : eTop.supportFn (0, 1) < (E4 (Fin.snoc y ⟨M_A4 - 1, by omega⟩)).supportFn (0, 1) := by
      apply hE4lex
      rw [htopIdx3]
      have hlast : Fin.snoc (α := fun _ => Fin M_A4) y ⟨M_A4 - 1, by omega⟩ 3 = ⟨M_A4 - 1, by omega⟩ :=
        Fin.snoc_last (α := fun _ => Fin M_A4) _ _
      rw [hlast]
      change M_A4 - 2 < M_A4 - 1
      omega
    have hgeom : ∀ (m : ℕ) (hm : m < M_A4) (htm : t.1 + 1 ≤ m),
        (E4 (Fin.snoc y ⟨m, hm⟩)).supportFn (0, 1) - (E4 (Fin.snoc y t)).supportFn (0, 1) ≤
          (100 / 99 : ℝ) *
            ((E4 (Fin.snoc y ⟨t.1 + 1, ht⟩)).supportFn (0, 1) - (E4 (Fin.snoc y t)).supportFn (0, 1)) := by
      suffices hgen : ∀ (len : ℕ) (k : Fin M_A4) (hk : k.1 + 1 < M_A4) (hm : k.1 + len < M_A4),
          (E4 (Fin.snoc y ⟨k.1 + len, hm⟩)).supportFn (0, 1) - (E4 (Fin.snoc y k)).supportFn (0, 1) ≤
            (100 / 99 : ℝ) *
              ((E4 (Fin.snoc y ⟨k.1 + 1, hk⟩)).supportFn (0, 1) - (E4 (Fin.snoc y k)).supportFn (0, 1)) by
        intro m hm htm
        have h := hgen (m - t.1) t ht (by omega)
        have heq : t.1 + (m - t.1) = m := by omega
        simpa [heq] using h
      intro len
      induction len with
      | zero =>
        intro k hk _
        have hpos := hd_pos y k hk
        simp; linarith
      | succ len ih =>
        intro k hk hm
        cases len with
        | zero =>
          have hpos := hd_pos y k hk
          simp; linarith
        | succ len' =>
          have hk2 : k.1 + 2 < M_A4 := by omega
          have hprev := ih ⟨k.1 + 1, hk⟩ hk2 (by simp; omega)
          have hratio := hShr y y k hk hk2
          have heq : (k.1 + 1) + (len' + 1) = k.1 + (len' + 2) := by omega
          simp only [heq] at hprev
          linarith
    have hhi := hgeom (M_A4 - 1) (by omega) (by omega)
    constructor <;> linarith
  apply lem_6_2_boost_kill hLem61 M_exp hM hNoExp G
  · intro x
    have hnn := northNorm_nearDisk_of_nearDisk (by norm_num) (by norm_num)
      (hG_sub x) (hE4B topIdx).1 (hE4B topIdx).2 (hE4B (embM x)).2
    refine ⟨hnn.1, fun θ => le_trans (hnn.2 θ) (by norm_num)⟩
  · intro x y
    dsimp [G]
    rw [ShapeEllipse.northNorm_subset_iff, ← hE4ord]
    constructor <;> intro h i <;> exact h i
  · intro x
    dsimp [G]
    have hnp := ShapeEllipse.northNorm_supportFn_north eTop (E4 (embM x))
    have hs22 : 0 < Real.sqrt eTop.s22 := Real.sqrt_pos.mpr eTop.s22_pos
    have hlt : (E4 (embM x)).supportFn (0, 1) < eTop.supportFn (0, 1) := by
      apply hE4lex
      rw [htopIdx3]
      change (x 3).1 < M_A4 - 2
      omega
    have hpos : 0 < (eTop.supportFn (0, 1) - (E4 (embM x)).supportFn (0, 1)) / Real.sqrt eTop.s22 :=
      div_pos (sub_pos.mpr hlt) hs22
    have hneg : -(((E4 (embM x)).supportFn (0, 1) - eTop.supportFn (0, 1)) / Real.sqrt eTop.s22) =
        (eTop.supportFn (0, 1) - (E4 (embM x)).supportFn (0, 1)) / Real.sqrt eTop.s22 := by ring
    linarith
  · intro y t ht
    let y4 : Fin 3 → Fin M_A4 := fun i => ⟨(y i).1, by omega⟩
    have hsnoc1 : embM (Fin.snoc y t) = Fin.snoc y4 ⟨t.1, by omega⟩ := by
      funext i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [embM, Fin.snoc_last]
      · simp only [embM, y4, Fin.snoc_castSucc]
    have hsnoc2 : embM (Fin.snoc y ⟨t.1 + 1, ht⟩) = Fin.snoc y4 ⟨t.1 + 1, by omega⟩ := by
      funext i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [embM, Fin.snoc_last]
      · simp only [embM, y4, Fin.snoc_castSucc]
    dsimp [G]
    rw [hsnoc1, hsnoc2]
    have hnp1 := ShapeEllipse.northNorm_supportFn_north eTop (E4 (Fin.snoc y4 ⟨t.1, by omega⟩))
    have hnp2 := ShapeEllipse.northNorm_supportFn_north eTop (E4 (Fin.snoc y4 ⟨t.1 + 1, by omega⟩))
    have hs22 : 0 < Real.sqrt eTop.s22 := Real.sqrt_pos.mpr eTop.s22_pos
    have ht1 := htail y4 ⟨t.1, by omega⟩ (by simp; omega) (by simp; omega)
    have ht2 := htail y4 ⟨t.1 + 1, by omega⟩ (by simp; omega) (by simp; omega)
    have hrat := hShr y4 y4 ⟨t.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hstep_pos := hd_pos y4 ⟨t.1 + 1, by omega⟩ (by dsimp; omega)
    have hnum : 90 * (eTop.supportFn (0, 1) - (E4 (Fin.snoc y4 ⟨t.1 + 1, by omega⟩)).supportFn (0, 1)) ≤
        eTop.supportFn (0, 1) - (E4 (Fin.snoc y4 ⟨t.1, by omega⟩)).supportFn (0, 1) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hs22)
    have hneg1 : -(((E4 (Fin.snoc y4 ⟨t.1, by omega⟩)).supportFn (0, 1) - eTop.supportFn (0, 1)) /
        Real.sqrt eTop.s22) =
        (eTop.supportFn (0, 1) - (E4 (Fin.snoc y4 ⟨t.1, by omega⟩)).supportFn (0, 1)) /
          Real.sqrt eTop.s22 := by ring
    have hneg2 : -(((E4 (Fin.snoc y4 ⟨t.1 + 1, by omega⟩)).supportFn (0, 1) - eTop.supportFn (0, 1)) /
        Real.sqrt eTop.s22) =
        (eTop.supportFn (0, 1) - (E4 (Fin.snoc y4 ⟨t.1 + 1, by omega⟩)).supportFn (0, 1)) /
          Real.sqrt eTop.s22 := by ring
    have h1 : 1 - (eTop.northNorm (E4 (Fin.snoc y4 ⟨t.1, by omega⟩))).supportFn (0, 1) =
        (eTop.supportFn (0, 1) - (E4 (Fin.snoc y4 ⟨t.1, by omega⟩)).supportFn (0, 1)) /
          Real.sqrt eTop.s22 := by linarith
    have h2 : 1 - (eTop.northNorm (E4 (Fin.snoc y4 ⟨t.1 + 1, by omega⟩))).supportFn (0, 1) =
        (eTop.supportFn (0, 1) - (E4 (Fin.snoc y4 ⟨t.1 + 1, by omega⟩)).supportFn (0, 1)) /
          Real.sqrt eTop.s22 := by linarith
    rw [h1, h2]
    have : 90 * ((eTop.supportFn (0, 1) - (E4 (Fin.snoc y4 ⟨t.1 + 1, by omega⟩)).supportFn (0, 1)) /
        Real.sqrt eTop.s22) =
        (90 * (eTop.supportFn (0, 1) - (E4 (Fin.snoc y4 ⟨t.1 + 1, by omega⟩)).supportFn (0, 1))) /
          Real.sqrt eTop.s22 := by ring
    linarith

private lemma lem_6_2_growing
    (hLem61 :
      ∀ (e : ShapeEllipse) (η : ℝ),
        0 ≤ η → η ≤ (1 / 1000 : ℝ) →
        e.toSet ⊆ unitDisk2D → e.nearDisk η →
        let δ := 1 - e.supportFn (0, 1)
        0 ≤ δ ∧
        (∃ eDual : ShapeEllipse,
          eDual.toSet = e.polarDualSet ∧
          δ ≤ eDual.supportFn (0, 1) - 1 ∧
          eDual.supportFn (0, 1) - 1 ≤ (1 + 20 * η) * δ) ∧
        (∀ ρ : ℝ, 0 < ρ → ρ ≤ Real.sqrt (2 * η) →
          ∃ e' : ShapeEllipse,
            e'.toSet = boostPoint ρ '' e.toSet ∧
            e'.toSet ⊆ unitDisk2D ∧
            e'.area = e.area / (boostGamma ρ e) ^ ((3 : ℝ) / 2) ∧
            (95 / 100 : ℝ) * (Real.pi / (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ) ^ ((3 : ℝ) / 2)) ≤ e'.area ∧
            e'.area ≤
              (105 / 100 : ℝ) * (Real.pi / (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ) ^ ((3 : ℝ) / 2))))
    (M_exp : ℕ) (hM : 2 ≤ M_exp) (hNoExp : ¬ HasExpAreaGridEmbedding M_exp)
    (E4 : (Fin 4 → Fin (M_exp + 3)) → ShapeEllipse)
    (hE4B : ∀ x, (E4 x).toSet ⊆ unitDisk2D ∧ (E4 x).nearDisk (1 / 10000))
    (hE4ord : ∀ x y, x ≤ y ↔ (E4 x).toSet ⊆ (E4 y).toSet)
    (hE4lex : ∀ x y : Fin 4 → Fin (M_exp + 3), x 3 < y 3 → (E4 x).supportFn (0, 1) < (E4 y).supportFn (0, 1))
    (hd_pos : ∀ (y : Fin 3 → Fin (M_exp + 3)) (t : Fin (M_exp + 3)) (ht : t.1 + 1 < M_exp + 3),
      0 < (E4 (Fin.snoc y ⟨t.1 + 1, ht⟩)).supportFn (0, 1) - (E4 (Fin.snoc y t)).supportFn (0, 1))
    (hGro : ∀ (y y' : Fin 3 → Fin (M_exp + 3)) (t : Fin (M_exp + 3))
      (ht1 : t.1 + 1 < M_exp + 3) (ht2 : t.1 + 2 < M_exp + 3),
      100 * ((E4 (Fin.snoc y ⟨t.1 + 1, ht1⟩)).supportFn (0, 1) - (E4 (Fin.snoc y t)).supportFn (0, 1)) ≤
        (E4 (Fin.snoc y' ⟨t.1 + 2, ht2⟩)).supportFn (0, 1) - (E4 (Fin.snoc y' ⟨t.1 + 1, ht1⟩)).supportFn (0, 1)) :
    False := by
  let M_A4 := M_exp + 3
  let botIdx : Fin 4 → Fin M_A4 := fun _ => ⟨0, by omega⟩
  let eBot := E4 botIdx
  let H (x : Fin 4 → Fin M_A4) : ShapeEllipse := eBot.northNorm (E4 x)
  have hH_B : ∀ x, unitDisk2D ⊆ (H x).toSet := by
    intro x
    rw [← eBot.northNorm_self]
    exact (ShapeEllipse.northNorm_subset_iff eBot _ _).mpr ((hE4ord _ _).mp (fun i => Fin.zero_le _))
  have hH_pol : ∀ x, ∃ f : ShapeEllipse,
      f.toSet = (H x).polarDualSet ∧ f.toSet ⊆ unitDisk2D :=
    fun x => exists_polarDual_of_unitDisk_subset (hH_B x)
  let F (x : Fin 4 → Fin M_A4) : ShapeEllipse := Classical.choose (hH_pol x)
  have hF_spec := fun x => Classical.choose_spec (hH_pol x)
  have hF_bipol : ∀ x, (F x).polarDualSet = (H x).toSet :=
    fun x => polarDual_bipolar (hH_B x) (hF_spec x).1
  have hF_ord : ∀ x y, y ≤ x ↔ (F x).toSet ⊆ (F y).toSet := by
    intro x y
    rw [(hF_spec x).1, (hF_spec y).1]
    constructor
    · intro hyx p hp z hz
      exact hp z ((ShapeEllipse.northNorm_subset_iff eBot _ _).mpr ((hE4ord y x).mp hyx) hz)
    · intro hsub
      rw [hE4ord, ← ShapeEllipse.northNorm_subset_iff eBot, ← hF_bipol y, ← hF_bipol x]
      intro z hz p hp
      exact hz p (by rw [(hF_spec y).1]; exact hsub (by rw [← (hF_spec x).1]; exact hp))
  have hF_near : ∀ x, (F x).nearDisk (1 / 1000) := by
    intro x θ
    have hup : (F x).supportFn (Real.cos θ, Real.sin θ) ≤ 1 :=
      (ShapeEllipse.subset_unitDisk_iff _).mp (hF_spec x).2 θ
    have hHx_ub : (H x).supportFn (Real.cos θ, Real.sin θ) ≤ 1 + 1 / 2000 :=
      northNorm_bot_support_ub ((hE4ord _ _).mp (fun i => Fin.zero_le _)) (hE4B x).1 (hE4B botIdx).2 θ
    let p0 : ℝ × ℝ := ((1 + 1 / 2000 : ℝ)⁻¹ * Real.cos θ, (1 + 1 / 2000 : ℝ)⁻¹ * Real.sin θ)
    have hp0_in : p0 ∈ (F x).toSet := by
      rw [(hF_spec x).1]
      intro z hz
      have hdz := (H x).dot_le_supportFn hz (Real.cos θ, Real.sin θ)
      dsimp [p0]
      have : (1 + 1 / 2000 : ℝ)⁻¹ * Real.cos θ * z.1 + (1 + 1 / 2000 : ℝ)⁻¹ * Real.sin θ * z.2 =
          (1 + 1 / 2000 : ℝ)⁻¹ * (Real.cos θ * z.1 + Real.sin θ * z.2) := by ring
      rw [this]
      have hpos : 0 < (1 + 1 / 2000 : ℝ) := by norm_num
      calc (1 + 1 / 2000 : ℝ)⁻¹ * (Real.cos θ * z.1 + Real.sin θ * z.2)
          ≤ (1 + 1 / 2000 : ℝ)⁻¹ * (1 + 1 / 2000 : ℝ) :=
            mul_le_mul_of_nonneg_left (le_trans hdz hHx_ub) (le_of_lt (inv_pos.mpr hpos))
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hpos)
    have hdot := (F x).dot_le_supportFn hp0_in (Real.cos θ, Real.sin θ)
    have hval : Real.cos θ * p0.1 + Real.sin θ * p0.2 = (1 + 1 / 2000 : ℝ)⁻¹ := by
      dsimp [p0]
      have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have h2 : Real.cos θ * ((1 + 1 / 2000 : ℝ)⁻¹ * Real.cos θ) +
          Real.sin θ * ((1 + 1 / 2000 : ℝ)⁻¹ * Real.sin θ) =
          (1 + 1 / 2000 : ℝ)⁻¹ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      rw [h2, h1, mul_one]
    rw [abs_le]
    constructor <;> linarith [show (1 - 1 / 1000 : ℝ) ≤ (1 + 1 / 2000 : ℝ)⁻¹ by norm_num]
  -- Polarity transfer from `hLem61` applied to `F(x)` (whose dual is `H(x)`!):
  have hpol_tr : ∀ x,
      1 - (F x).supportFn (0, 1) ≤ (H x).supportFn (0, 1) - 1 ∧
      (H x).supportFn (0, 1) - 1 ≤ (1 + 20 * (1 / 1000 : ℝ)) * (1 - (F x).supportFn (0, 1)) := by
    intro x
    obtain ⟨_, ⟨eDual, heDual_eq, hlo, hhi⟩, _⟩ :=
      hLem61 (F x) (1 / 1000) (by norm_num) (le_refl _) (hF_spec x).2 (hF_near x)
    have hsup_eq : eDual.supportFn (0, 1) = (H x).supportFn (0, 1) := by
      have hset : eDual.toSet = (H x).toSet := heDual_eq.trans (hF_bipol x)
      have h1 := (ShapeEllipse.subset_iff_supportFn_le eDual (H x)).mp (by rw [hset]) (0, 1)
      have h2 := (ShapeEllipse.subset_iff_supportFn_le (H x) eDual).mp (by rw [hset]) (0, 1)
      linarith
    rw [hsup_eq] at hlo hhi
    exact ⟨hlo, hhi⟩
  -- Reverse coordinates on `{2, ..., M_exp + 1}` along `x_4` and `{0, ..., M_exp - 1}` along `x_1..x_3`:
  let revIdx (x : Fin 4 → Fin M_exp) : Fin 4 → Fin M_A4 :=
    Fin.snoc (fun i : Fin 3 => ⟨M_exp - 1 - (x i.castSucc).1, by omega⟩)
             ⟨M_exp + 1 - (x 3).1, by omega⟩
  let G (x : Fin 4 → Fin M_exp) : ShapeEllipse := F (revIdx x)
  -- Geometric prefix bound in growing case: for `2 ≤ k < M_A4`, `f(y, k) - f(botIdx)` is in `[d(y, k-1), (103/100) d(y, k-1)]`!
  have hpref : ∀ (y : Fin 3 → Fin M_A4) (k : ℕ) (hk2 : 2 ≤ k) (hk : k < M_A4),
      (E4 (Fin.snoc y ⟨k, hk⟩)).supportFn (0, 1) - (E4 (Fin.snoc y ⟨k - 1, by omega⟩)).supportFn (0, 1) ≤
        (E4 (Fin.snoc y ⟨k, hk⟩)).supportFn (0, 1) - eBot.supportFn (0, 1) ∧
      (E4 (Fin.snoc y ⟨k, hk⟩)).supportFn (0, 1) - eBot.supportFn (0, 1) ≤
        (103 / 100 : ℝ) *
          ((E4 (Fin.snoc y ⟨k, hk⟩)).supportFn (0, 1) - (E4 (Fin.snoc y ⟨k - 1, by omega⟩)).supportFn (0, 1)) := by
    intro y k hk2 hk
    have hlo : eBot.supportFn (0, 1) ≤ (E4 (Fin.snoc y ⟨k - 1, by omega⟩)).supportFn (0, 1) :=
      (ShapeEllipse.subset_iff_supportFn_le _ _).mp ((hE4ord _ _).mp (fun i => Fin.zero_le _)) (0, 1)
    have hbot_lt : (E4 (Fin.snoc y ⟨0, by omega⟩)).supportFn (0, 1) ≥ eBot.supportFn (0, 1) :=
      (ShapeEllipse.subset_iff_supportFn_le _ _).mp ((hE4ord _ _).mp (fun i => Fin.zero_le _)) (0, 1)
    -- Notice `f(y, k) - f(botIdx) = (f(y, k) - f(y, 1)) + (f(y, 1) - f(botIdx))`,
    -- where `f(y, 1) < f(y, 2)` and `f(y, 1) - f(botIdx) < f(0, 2) - f(0, 1)` (Wait: `f(y, 1) < f(0, 2)` by `hE4lex`,
    -- so `f(y, 1) - f(0, 0) < f(0, 2) - f(0, 0) = d(0, 0) + d(0, 1) ≤ (101/100) d(0, 1)`!).
    -- Actually even cleaner: `(0, 0) ≤ (y, 0)`, wait `f(y, 0) < f(0, 1)` by `hE4lex`!
    -- So `f(y, 0) - f(0, 0) < f(0, 1) - f(0, 0) = d(0, 0) ≤ (1/100) d(y, 1)`!!
    -- And `f(y, k) - f(y, 0) = ∑_{s=0}^{k-1} d(y, s) ≤ (100/99) d(y, k-1)`!
    have hgeom : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm : m < M_A4),
        (E4 (Fin.snoc y ⟨m, hm⟩)).supportFn (0, 1) - (E4 (Fin.snoc y ⟨0, by omega⟩)).supportFn (0, 1) ≤
          (100 / 99 : ℝ) *
            ((E4 (Fin.snoc y ⟨m, hm⟩)).supportFn (0, 1) - (E4 (Fin.snoc y ⟨m - 1, by omega⟩)).supportFn (0, 1)) := by
      intro m
      induction m with
      | zero => intro hm1; omega
      | succ m ih =>
        intro _ hm
        cases m with
        | zero =>
          have hpos := hd_pos y ⟨0, by omega⟩ hm
          dsimp only at hpos
          have h10 : (1 : ℕ) - 1 = 0 := rfl
          change (E4 (Fin.snoc y ⟨1, hm⟩)).supportFn (0, 1) -
              (E4 (Fin.snoc y ⟨0, by omega⟩)).supportFn (0, 1) ≤
            100 / 99 * ((E4 (Fin.snoc y ⟨1, hm⟩)).supportFn (0, 1) -
              (E4 (Fin.snoc y ⟨0, by omega⟩)).supportFn (0, 1))
          linarith
        | succ m' =>
          have hprev := ih (by omega) (by omega)
          have hrat := hGro y y ⟨m', by omega⟩ (by simp; omega) (by simp; omega)
          dsimp only at hrat
          simp only [Nat.add_sub_cancel] at hprev ⊢
          linarith
    have h0_lt : (E4 (Fin.snoc y ⟨0, by omega⟩)).supportFn (0, 1) <
        (E4 (Fin.snoc (fun _ => ⟨0, by omega⟩) ⟨1, by omega⟩)).supportFn (0, 1) := by
      apply hE4lex
      have h1 : Fin.snoc (α := fun _ => Fin M_A4) y ⟨0, by omega⟩ 3 = ⟨0, by omega⟩ :=
        Fin.snoc_last (α := fun _ => Fin M_A4) ⟨0, by omega⟩ y
      have h2 : Fin.snoc (α := fun _ => Fin M_A4) (fun _ : Fin 3 => (⟨0, by omega⟩ : Fin M_A4))
          ⟨1, by omega⟩ 3 = ⟨1, by omega⟩ :=
        Fin.snoc_last (α := fun _ => Fin M_A4) ⟨1, by omega⟩ (fun _ => ⟨0, by omega⟩)
      rw [h1, h2]
      exact Nat.zero_lt_one
    have hbot_eq : botIdx = Fin.snoc (fun _ => ⟨0, by omega⟩) ⟨0, by omega⟩ := by
      funext i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [botIdx, Fin.snoc_last]
      · simp only [botIdx, Fin.snoc_castSucc]
    have hd0_le : (E4 (Fin.snoc (fun _ => ⟨0, by omega⟩) ⟨1, by omega⟩)).supportFn (0, 1) - eBot.supportFn (0, 1) ≤
        (1 / 100 : ℝ) *
          ((E4 (Fin.snoc y ⟨k, hk⟩)).supportFn (0, 1) - (E4 (Fin.snoc y ⟨k - 1, by omega⟩)).supportFn (0, 1)) := by
      have h01 := hGro (fun _ => ⟨0, by omega⟩) y ⟨0, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      dsimp only at h01
      have h01' : 100 * ((E4 (Fin.snoc (fun _ => ⟨0, by omega⟩) ⟨1, by omega⟩)).supportFn (0, 1) -
          (E4 (Fin.snoc (fun _ => ⟨0, by omega⟩) ⟨0, by omega⟩)).supportFn (0, 1)) ≤
          (E4 (Fin.snoc y ⟨2, by omega⟩)).supportFn (0, 1) -
          (E4 (Fin.snoc y ⟨1, by omega⟩)).supportFn (0, 1) := h01
      have h1k : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hj : j + 1 < M_A4),
          (E4 (Fin.snoc y ⟨2, by omega⟩)).supportFn (0, 1) - (E4 (Fin.snoc y ⟨1, by omega⟩)).supportFn (0, 1) ≤
          (E4 (Fin.snoc y ⟨j + 1, hj⟩)).supportFn (0, 1) - (E4 (Fin.snoc y ⟨j, by omega⟩)).supportFn (0, 1) := by
        intro j
        induction j with
        | zero => intro hj1; omega
        | succ j ih =>
          intro _ hj
          cases j with
          | zero => exact le_refl _
          | succ j' =>
            have hprev := ih (by omega) (by omega)
            have hr := hGro y y ⟨j' + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            have hpos := hd_pos y ⟨j' + 1, by omega⟩ (by dsimp; omega)
            dsimp only at hr hpos
            linarith
      have h2k := h1k (k - 1) (by omega) (by omega)
      have heq : k - 1 + 1 = k := by omega
      simp only [heq] at h2k
      have hbot_sup : eBot.supportFn (0, 1) =
          (E4 (Fin.snoc (α := fun _ => Fin M_A4) (fun _ => ⟨0, by omega⟩) ⟨0, by omega⟩)).supportFn (0, 1) :=
        congrArg (fun e => e.supportFn (0, 1)) (congrArg E4 hbot_eq)
      rw [hbot_sup]
      linarith
    have hg := hgeom k (by omega) hk
    constructor <;> linarith
  apply lem_6_2_boost_kill hLem61 M_exp hM hNoExp G
  · intro x; exact ⟨(hF_spec (revIdx x)).2, hF_near (revIdx x)⟩
  · intro x y
    dsimp [G]
    rw [← hF_ord]
    constructor
    · intro hle i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [revIdx, Fin.snoc_last]
        have h3 : (x 3).1 ≤ (y 3).1 := hle 3
        change M_exp + 1 - (y 3).1 ≤ M_exp + 1 - (x 3).1; omega
      · simp only [revIdx, Fin.snoc_castSucc]
        have hi : (x i'.castSucc).1 ≤ (y i'.castSucc).1 := hle i'.castSucc
        change M_exp - 1 - (y i'.castSucc).1 ≤ M_exp - 1 - (x i'.castSucc).1; omega
    · intro hle i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · have h3 : (revIdx y (Fin.last 3)).1 ≤ (revIdx x (Fin.last 3)).1 := hle (Fin.last 3)
        simp only [revIdx, Fin.snoc_last] at h3
        change (x 3).1 ≤ (y 3).1; omega
      · have hi : (revIdx y i'.castSucc).1 ≤ (revIdx x i'.castSucc).1 := hle i'.castSucc
        simp only [revIdx, Fin.snoc_castSucc] at hi
        change (x i'.castSucc).1 ≤ (y i'.castSucc).1; omega
  · intro x
    dsimp [G]
    have htr := (hpol_tr (revIdx x)).2
    have hnp := ShapeEllipse.northNorm_supportFn_north eBot (E4 (revIdx x))
    have hs22 : 0 < Real.sqrt eBot.s22 := Real.sqrt_pos.mpr eBot.s22_pos
    have hlt : eBot.supportFn (0, 1) < (E4 (revIdx x)).supportFn (0, 1) := by
      apply hE4lex
      have hlast : revIdx x 3 = ⟨M_exp + 1 - (x 3).1, by omega⟩ :=
        Fin.snoc_last (α := fun _ => Fin M_A4) _ _
      rw [hlast]
      change 0 < M_exp + 1 - (x 3).1
      omega
    have hpos : 0 < (H (revIdx x)).supportFn (0, 1) - 1 := by
      dsimp [H]; rw [hnp]; exact div_pos (sub_pos.mpr hlt) hs22
    linarith
  · intro y t ht
    let y4 : Fin 3 → Fin M_A4 := fun i => ⟨M_exp - 1 - (y i).1, by omega⟩
    let k1 := M_exp + 1 - t.1
    let k2 := M_exp + 1 - (t.1 + 1)
    have hk1_eq : k2 + 1 = k1 := by dsimp [k1, k2]; omega
    have hr1 : revIdx (Fin.snoc y t) = Fin.snoc y4 ⟨k1, by dsimp [k1, M_A4]; omega⟩ := by
      funext i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [revIdx, Fin.snoc_last, k1]
        have h3 : (Fin.snoc (α := fun _ => Fin M_exp) y t) 3 = t :=
          Fin.snoc_last (α := fun _ => Fin M_exp) _ _
        simp [h3]
      · simp only [revIdx, y4, Fin.snoc_castSucc]
    have hr2 : revIdx (Fin.snoc y ⟨t.1 + 1, ht⟩) = Fin.snoc y4 ⟨k2, by dsimp [k2, M_A4]; omega⟩ := by
      funext i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [revIdx, Fin.snoc_last, k2]
        have h3 : (Fin.snoc (α := fun _ => Fin M_exp) y ⟨t.1 + 1, ht⟩) 3 = ⟨t.1 + 1, ht⟩ :=
          Fin.snoc_last (α := fun _ => Fin M_exp) _ _
        simp [h3]
      · simp only [revIdx, y4, Fin.snoc_castSucc]
    dsimp [G]
    rw [hr1, hr2]
    have htr1 := (hpol_tr (Fin.snoc y4 ⟨k1, by dsimp [k1, M_A4]; omega⟩)).2
    have htr2 := (hpol_tr (Fin.snoc y4 ⟨k2, by dsimp [k2, M_A4]; omega⟩)).1
    have hnp1 := ShapeEllipse.northNorm_supportFn_north eBot (E4 (Fin.snoc y4 ⟨k1, by dsimp [k1, M_A4]; omega⟩))
    have hnp2 := ShapeEllipse.northNorm_supportFn_north eBot (E4 (Fin.snoc y4 ⟨k2, by dsimp [k2, M_A4]; omega⟩))
    have hs22 : 0 < Real.sqrt eBot.s22 := Real.sqrt_pos.mpr eBot.s22_pos
    have hp1 := hpref y4 k1 (by dsimp [k1]; omega) (by dsimp [k1, M_A4]; omega)
    have hp2 := hpref y4 k2 (by dsimp [k2]; omega) (by dsimp [k2, M_A4]; omega)
    have hrat := hGro y4 y4 ⟨k2 - 1, by dsimp [k2, M_A4]; omega⟩
      (by dsimp [k2, M_A4]; omega) (by dsimp [k2, M_A4]; omega)
    have hsub_k1 : k1 - 1 = k2 := by omega
    have hadd1 : k2 - 1 + 1 = k2 := by dsimp [k2]; omega
    have hadd2 : k2 - 1 + 2 = k1 := by dsimp [k1, k2]; omega
    dsimp only at hrat
    simp only [hsub_k1] at hp1
    simp only [hadd1, hadd2] at hrat
    have hpos_d2 := hd_pos y4 ⟨k2 - 1, by dsimp [k2, M_A4]; omega⟩ (by dsimp [k2, M_A4]; omega)
    dsimp only at hpos_d2
    simp only [hadd1] at hpos_d2
    have hnum : (90 * (1 + 20 * (1 / 1000 : ℝ))) *
        ((E4 (Fin.snoc y4 ⟨k2, by dsimp [k2, M_A4]; omega⟩)).supportFn (0, 1) - eBot.supportFn (0, 1)) ≤
        (E4 (Fin.snoc y4 ⟨k1, by dsimp [k1, M_A4]; omega⟩)).supportFn (0, 1) - eBot.supportFn (0, 1) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hs22)
    have hH1 : (H (Fin.snoc y4 ⟨k1, by dsimp [k1, M_A4]; omega⟩)).supportFn (0, 1) - 1 =
        ((E4 (Fin.snoc y4 ⟨k1, by dsimp [k1, M_A4]; omega⟩)).supportFn (0, 1) - eBot.supportFn (0, 1)) /
          Real.sqrt eBot.s22 := hnp1
    have hH2 : (H (Fin.snoc y4 ⟨k2, by dsimp [k2, M_A4]; omega⟩)).supportFn (0, 1) - 1 =
        ((E4 (Fin.snoc y4 ⟨k2, by dsimp [k2, M_A4]; omega⟩)).supportFn (0, 1) - eBot.supportFn (0, 1)) /
          Real.sqrt eBot.s22 := hnp2
    have hmul_div :
        ((90 * (1 + 20 * (1 / 1000 : ℝ))) *
          ((E4 (Fin.snoc y4 ⟨k2, by dsimp [k2, M_A4]; omega⟩)).supportFn (0, 1) - eBot.supportFn (0, 1))) /
          Real.sqrt eBot.s22 =
        (90 * (1 + 20 * (1 / 1000 : ℝ))) *
          (((E4 (Fin.snoc y4 ⟨k2, by dsimp [k2, M_A4]; omega⟩)).supportFn (0, 1) - eBot.supportFn (0, 1)) /
            Real.sqrt eBot.s22) := mul_div_assoc _ _ _
    have hstep1 : (90 * (1 + 20 * (1 / 1000 : ℝ))) *
        (1 - (F (Fin.snoc y4 ⟨k2, by dsimp [k2, M_A4]; omega⟩)).supportFn (0, 1)) ≤
        (1 + 20 * (1 / 1000 : ℝ)) *
        (1 - (F (Fin.snoc y4 ⟨k1, by dsimp [k1, M_A4]; omega⟩)).supportFn (0, 1)) := by
      have hc1 : (0 : ℝ) ≤ 90 * (1 + 20 * (1 / 1000 : ℝ)) := by norm_num
      have htr2' : (90 * (1 + 20 * (1 / 1000 : ℝ))) *
          (1 - (F (Fin.snoc y4 ⟨k2, by dsimp [k2, M_A4]; omega⟩)).supportFn (0, 1)) ≤
          (90 * (1 + 20 * (1 / 1000 : ℝ))) *
          ((H (Fin.snoc y4 ⟨k2, by dsimp [k2, M_A4]; omega⟩)).supportFn (0, 1) - 1) :=
        mul_le_mul_of_nonneg_left htr2 hc1
      rw [hH2, ← hmul_div] at htr2'
      exact le_trans htr2' (le_trans hdiv (hH1 ▸ htr1))
    have hpos_c : (0 : ℝ) < 1 + 20 * (1 / 1000 : ℝ) := by norm_num
    have hstep2 : (1 + 20 * (1 / 1000 : ℝ)) *
        (90 * (1 - (F (Fin.snoc y4 ⟨k2, by dsimp [k2, M_A4]; omega⟩)).supportFn (0, 1))) ≤
        (1 + 20 * (1 / 1000 : ℝ)) *
        (1 - (F (Fin.snoc y4 ⟨k1, by dsimp [k1, M_A4]; omega⟩)).supportFn (0, 1)) := by
      linarith
    exact le_of_mul_le_mul_left hstep2 hpos_c


/-- C20: Lemma 6.2 & Theorem 6.3 (Real-Field Refutation of Near-Disk Regime from Case II),
parameterized cleanly on `C19` (`lem_6_1_boost_area`). -/
theorem thm_6_3_near_disk_reduction_of
    (hLem61 :
      ∀ (e : ShapeEllipse) (η : ℝ),
        0 ≤ η → η ≤ (1 / 1000 : ℝ) →
        e.toSet ⊆ unitDisk2D → e.nearDisk η →
        let δ := 1 - e.supportFn (0, 1)
        0 ≤ δ ∧
        (∃ eDual : ShapeEllipse,
          eDual.toSet = e.polarDualSet ∧
          δ ≤ eDual.supportFn (0, 1) - 1 ∧
          eDual.supportFn (0, 1) - 1 ≤ (1 + 20 * η) * δ) ∧
        (∀ ρ : ℝ, 0 < ρ → ρ ≤ Real.sqrt (2 * η) →
          ∃ e' : ShapeEllipse,
            e'.toSet = boostPoint ρ '' e.toSet ∧
            e'.toSet ⊆ unitDisk2D ∧
            e'.area = e.area / (boostGamma ρ e) ^ ((3 : ℝ) / 2) ∧
            (95 / 100 : ℝ) * (Real.pi / (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ) ^ ((3 : ℝ) / 2)) ≤ e'.area ∧
            e'.area ≤
              (105 / 100 : ℝ) * (Real.pi / (1 + (1 / 2 : ℝ) * ρ⁻¹ ^ 2 * δ) ^ ((3 : ℝ) / 2))))
    (M_exp : ℕ) (hM : 2 ≤ M_exp)
    (hNoExp : ¬ HasExpAreaGridEmbedding M_exp) :
    ∃ N_A : ℕ, 0 < N_A ∧ ¬ HasNearDiskGridEmbedding N_A (1 / 10000 : ℝ) := by
  let M_A4 := M_exp + 3
  let M_fin := 1000 ^ M_A4 + 2
  have hMfin_ge2 : 2 ≤ M_fin := Nat.le_add_left 2 (1000 ^ M_A4)
  obtain ⟨N_A, hLex⟩ := lem_2_6_lex_ramsey_proved 4 M_fin 100 (by norm_num) hMfin_ge2 (by norm_num)
  have hNA_pos : 0 < N_A := by
    by_contra h0
    have hNA0 : N_A = 0 := by omega
    subst hNA0
    obtain ⟨ι, _, _, hι, _⟩ := hLex (fun x => Fin.elim0 (x 0))
    exact Fin.elim0 (ι 0 ⟨0, by omega⟩)
  refine ⟨N_A, hNA_pos, fun hND => ?_⟩
  obtain ⟨E, hEB, hEord⟩ := hND
  -- Step 1: Pick a generic direction `uStereo w₀` avoiding all tangencies of pairs `x < y`!
  let Pairs : Finset ((Fin 4 → Fin N_A) × (Fin 4 → Fin N_A)) :=
    Finset.univ.filter (fun p => p.1 ≤ p.2 ∧ p.1 ≠ p.2)
  have hBadFin : (⋃ p ∈ (Pairs : Set ((Fin 4 → Fin N_A) × (Fin 4 → Fin N_A))),
      {w : ℝ | (E p.1).supportFn (uStereo w) = (E p.2).supportFn (uStereo w)}).Finite := by
    refine Pairs.finite_toSet.biUnion fun p hp => ?_
    have hps := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have h12 : (E p.1).toSet ⊆ (E p.2).toSet := (hEord p.1 p.2).mp hps.1
    have hneq : ¬ (E p.2).toSet ⊆ (E p.1).toSet := fun h21 =>
      hps.2 (le_antisymm hps.1 ((hEord p.2 p.1).mpr h21))
    exact finite_tangency_stereo (E p.1) (E p.2) h12 hneq
  obtain ⟨w₀, hw₀⟩ := hBadFin.infinite_compl.nonempty
  -- Rotate `uStereo w₀` to `(0, 1)`: find `α₀` with `(cos α₀, sin α₀) = uStereo w₀`, rotate by `π/2 - α₀`!
  let u₀ := uStereo w₀
  have hu₀ : u₀.1 ^ 2 + u₀.2 ^ 2 = 1 := uStereo_unit w₀
  let α₀ : ℝ := if 0 ≤ u₀.2 then Real.arccos u₀.1 else -Real.arccos u₀.1
  have hcosα₀ : Real.cos α₀ = u₀.1 := by
    have hx : -1 ≤ u₀.1 ∧ u₀.1 ≤ 1 := by constructor <;> nlinarith [sq_nonneg u₀.2]
    dsimp [α₀]; split_ifs
    · exact Real.cos_arccos hx.1 hx.2
    · rw [Real.cos_neg]; exact Real.cos_arccos hx.1 hx.2
  have hsinα₀ : Real.sin α₀ = u₀.2 := by
    have hx : -1 ≤ u₀.1 ∧ u₀.1 ≤ 1 := by constructor <;> nlinarith [sq_nonneg u₀.2]
    dsimp [α₀]; split_ifs with h1
    · rw [Real.sin_arccos]
      have : 1 - u₀.1 ^ 2 = u₀.2 ^ 2 := by nlinarith
      rw [this, Real.sqrt_sq h1]
    · rw [Real.sin_neg, Real.sin_arccos]
      have h1' : 0 ≤ -u₀.2 := by linarith
      have : 1 - u₀.1 ^ 2 = (-u₀.2) ^ 2 := by nlinarith
      rw [this, Real.sqrt_sq h1']; ring
  let θrot : ℝ := Real.pi / 2 - α₀
  let Erot (x : Fin 4 → Fin N_A) : ShapeEllipse := (E x).rotate θrot
  have hErot_B : ∀ x, (Erot x).toSet ⊆ unitDisk2D ∧ (Erot x).nearDisk (1 / 10000) := fun x =>
    ⟨(E x).rotate_unitDisk θrot (hEB x).1, (E x).rotate_nearDisk θrot _ (hEB x).2⟩
  have hErot_ord : ∀ x y, x ≤ y ↔ (Erot x).toSet ⊆ (Erot y).toSet := fun x y => by
    dsimp [Erot]; rw [ShapeEllipse.rotate_subset_iff, hEord]
  have hErot_north : ∀ x, (Erot x).supportFn (0, 1) = (E x).supportFn u₀ := by
    intro x
    have h1 : (0, 1) = (Real.cos (Real.pi / 2), Real.sin (Real.pi / 2)) := by
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [h1]
    dsimp [Erot]
    rw [ShapeEllipse.rotate_supportFn]
    have h2 : Real.pi / 2 - θrot = α₀ := by dsimp [θrot]; ring
    rw [h2, hcosα₀, hsinα₀]
  let f : (Fin 4 → Fin N_A) → ℝ := fun x => (Erot x).supportFn (0, 1)
  have hf_strict : ∀ x y : Fin 4 → Fin N_A, x ≤ y → x ≠ y → f x < f y := by
    intro x y hle hne
    have hsub := (hErot_ord x y).mp hle
    have hle_f : f x ≤ f y := (ShapeEllipse.subset_iff_supportFn_le _ _).mp hsub (0, 1)
    refine lt_of_le_of_ne hle_f fun heq => hw₀ ?_
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe]
    refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle, hne⟩, ?_⟩
    simpa [f, hErot_north] using heq
  have hf_mono : Monotone f := by
    intro x y hle
    by_cases hxy : x = y
    · subst hxy; exact le_refl _
    · exact le_of_lt (hf_strict x y hle hxy)
  -- Step 2: Apply Lemma 2.6 (`C' = 100`) to `f` on `[N_A]^4` -> extract `[M_fin]^4`!
  obtain ⟨ι, active, σ, hι, hnd, hσ, hσ_mono, hdep, hlex, hdich⟩ := hLex f
  have hall_act : ∀ k : Fin 4, k ∈ active := by
    intro k
    by_contra hnk
    let x0 : Fin 4 → Fin M_fin := fun _ => ⟨0, by omega⟩
    let x1 : Fin 4 → Fin M_fin := Function.update x0 k ⟨1, by omega⟩
    have hagree : ∀ q ∈ active, x0 q = x1 q := fun q hq => by
      have hqk : q ≠ k := fun h => hnk (h ▸ hq)
      simp [x1, hqk]
    have heq := hdep x0 x1 hagree
    have hlt : f (fun i => ι i (x0 i)) < f (fun i => ι i (x1 i)) := by
      apply hf_strict
      · intro i
        by_cases hik : i = k
        · subst hik; exact le_of_lt (hι i (by simp [x0, x1]))
        · simp [x1, hik]
      · intro hfeq
        have hk := congrFun hfeq k
        have hlt1 : ι k (x0 k) < ι k (x1 k) := hι k (by simp [x0, x1])
        exact ne_of_lt hlt1 hk
    linarith
  cases hact_eq : active with
  | nil => exact absurd (hall_act 0) (by simp [hact_eq])
  | cons k₁ rest =>
    have hσk₁ : σ k₁ = 1 := hσ_mono hf_mono k₁ (by simp [hact_eq])
    obtain ⟨hstep_pos, hstep_dich⟩ := hdich k₁ rest hact_eq
    -- Extract a `[M_A4]^4` grid `E_A4` whose north-pole support function `f4` is strictly lex-increasing
    -- with top axis `3 : Fin 4` and factor-100 shrinking OR factor-100 growing!
    let perm : Equiv.Perm (Fin 4) := Equiv.swap k₁ 3
    have hA4_grid : ∃ (E4 : (Fin 4 → Fin M_A4) → ShapeEllipse),
        (∀ x, (E4 x).toSet ⊆ unitDisk2D ∧ (E4 x).nearDisk (1 / 10000)) ∧
        (∀ x y, x ≤ y ↔ (E4 x).toSet ⊆ (E4 y).toSet) ∧
        (∀ x y : Fin 4 → Fin M_A4, x 3 < y 3 → (E4 x).supportFn (0, 1) < (E4 y).supportFn (0, 1)) ∧
        let d (y : Fin 3 → Fin M_A4) (t : Fin M_A4) (ht : t.1 + 1 < M_A4) : ℝ :=
          (E4 (Fin.snoc y ⟨t.1 + 1, ht⟩)).supportFn (0, 1) - (E4 (Fin.snoc y t)).supportFn (0, 1)
        (∀ y t ht, 0 < d y t ht) ∧
        ((∀ y y' t (ht1 : t.1 + 1 < M_A4) (ht2 : t.1 + 2 < M_A4),
            100 * d y' ⟨t.1 + 1, ht1⟩ ht2 ≤ d y t ht1) ∨
         (∀ y y' t (ht1 : t.1 + 1 < M_A4) (ht2 : t.1 + 2 < M_A4),
            100 * d y t ht1 ≤ d y' ⟨t.1 + 1, ht1⟩ ht2)) := by
      have hM_le_fin : M_A4 ≤ M_fin := by
        have : M_A4 ≤ 1000 ^ M_A4 := by
          calc M_A4 ≤ 2 ^ M_A4 := le_of_lt Nat.lt_two_pow_self
            _ ≤ 1000 ^ M_A4 := Nat.pow_le_pow_left (by norm_num) _
        dsimp [M_fin]; omega
      -- Helper: for any strict-mono `u : Fin M_A4 → Fin M_fin` along `k₁`, construct `E4`:
      let mkE4 (u : Fin M_A4 → Fin M_fin) (x : Fin 4 → Fin M_A4) : ShapeEllipse :=
        Erot (fun i => ι i (if i = k₁ then u (x 3) else Fin.castLE hM_le_fin (x (perm i))))
      have hmk_core : ∀ (u : Fin M_A4 → Fin M_fin), StrictMono u →
          (∀ x, (mkE4 u x).toSet ⊆ unitDisk2D ∧ (mkE4 u x).nearDisk (1 / 10000)) ∧
          (∀ x y, x ≤ y ↔ (mkE4 u x).toSet ⊆ (mkE4 u y).toSet) ∧
          (∀ x y : Fin 4 → Fin M_A4, x 3 < y 3 →
            (mkE4 u x).supportFn (0, 1) < (mkE4 u y).supportFn (0, 1)) := by
        intro u hu
        refine ⟨fun x => hErot_B _, fun x y => ?_, fun x y hxy => ?_⟩
        · dsimp [mkE4]
          rw [← hErot_ord]
          constructor
          · intro hle i
            apply (hι i).monotone
            split_ifs
            · exact hu.monotone (hle 3)
            · exact hle (perm i)
          · intro hle j
            let i := perm j
            have hi := (hι i).le_iff_le.mp (hle i)
            by_cases hj3 : j = 3
            · subst hj3
              have hik : i = k₁ := by simp [i, perm]
              rw [hik] at hi
              simp only [↓reduceIte] at hi
              exact hu.le_iff_le.mp hi
            · have hik : i ≠ k₁ := by
                intro h; apply hj3
                have := congrArg perm h; simpa [i, perm] using this
              simp only [hik, ↓reduceIte] at hi
              simpa [i, perm] using hi
        · have hk1_mem : k₁ ∈ active := by simp [hact_eq]
          have htw : active.takeWhile (· ≠ k₁) = [] := by simp [hact_eq]
          exact hlex _ _ k₁ hk1_mem (fun q hq => by rw [htw] at hq; simp at hq)
            (Or.inl ⟨hσk₁, by simp only [↓reduceIte]; exact hu hxy⟩)
      rcases hstep_dich with ⟨Δ, hΔ, hcomp⟩ | hshrink | hgrow
      · -- Comparable: thin along `k₁` by `u j := 1000 ^ j - 1` (gives factor `1000 / 6 > 100` growing!)
        have hu_lt : ∀ j : Fin M_A4, 1000 ^ j.1 - 1 < M_fin := by
          intro j
          have h1 : 1000 ^ j.1 ≤ 1000 ^ M_A4 := Nat.pow_le_pow_right (by norm_num) (le_of_lt j.2)
          dsimp [M_fin]; omega
        let u : Fin M_A4 → Fin M_fin := fun j => ⟨1000 ^ j.1 - 1, hu_lt j⟩
        have hu_mono : StrictMono u := by
          intro a b hab
          change 1000 ^ a.1 - 1 < 1000 ^ b.1 - 1
          have h1 : 1 ≤ 1000 ^ a.1 := Nat.one_le_pow _ _ (by norm_num)
          have h2 : 1000 ^ a.1 < 1000 ^ b.1 := Nat.pow_lt_pow_right (by norm_num) hab
          omega
        obtain ⟨h1, h2, h3⟩ := hmk_core u hu_mono
        refine ⟨mkE4 u, h1, h2, h3, ?_, Or.inr ?_⟩
        · intro y t ht
          have hlt3 : (Fin.snoc (α := fun _ => Fin M_A4) y t) 3 <
              (Fin.snoc (α := fun _ => Fin M_A4) y ⟨t.1 + 1, ht⟩) 3 := by
            change (Fin.snoc (α := fun _ => Fin M_A4) y t) (Fin.last 3) <
              (Fin.snoc (α := fun _ => Fin M_A4) y ⟨t.1 + 1, ht⟩) (Fin.last 3)
            simp only [Fin.snoc_last]
            exact Nat.lt_succ_self t.1
          have := h3 (Fin.snoc y t) (Fin.snoc y ⟨t.1 + 1, ht⟩) hlt3
          linarith
        · -- Telescope each retained step `u(t) → u(t+1)` (`999 * 1000^t` unit steps, each in `[Δ, 6Δ]`):
          have htel : ∀ (z : Fin 4 → Fin M_fin) (a b : ℕ) (ha : a ≤ b) (hb : b < M_fin),
              ((b - a : ℕ) : ℝ) * Δ ≤
                f (fun i => ι i (Function.update z k₁ ⟨b, hb⟩ i)) -
                f (fun i => ι i (Function.update z k₁ ⟨a, lt_of_le_of_lt ha hb⟩ i)) ∧
              f (fun i => ι i (Function.update z k₁ ⟨b, hb⟩ i)) -
                f (fun i => ι i (Function.update z k₁ ⟨a, lt_of_le_of_lt ha hb⟩ i)) ≤
                ((b - a : ℕ) : ℝ) * (6 * Δ) := by
            intro z a b ha
            induction b with
            | zero =>
              intro hb
              have ha0 : a = 0 := by omega
              subst ha0; simp
            | succ b ih =>
              intro hb
              by_cases hab : a = b + 1
              · subst hab; simp
              · have ha' : a ≤ b := by omega
                have hb' : b < M_fin := by omega
                have hprev := ih ha' hb'
                have hst := hcomp z ⟨b, hb'⟩ hb
                dsimp only at hst
                rw [hσk₁, one_mul] at hst
                have hcast : ((b + 1 - a : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) + 1 := by
                  have : b + 1 - a = (b - a) + 1 := by omega
                  rw [this]; push_cast; ring
                rw [hcast]
                constructor <;> linarith
          intro y y' t ht1 ht2
          let zy : Fin 4 → Fin M_fin := fun i =>
            if i = k₁ then u t
            else Fin.castLE hM_le_fin (Fin.snoc (α := fun _ => Fin M_A4) y t (perm i))
          let zy' : Fin 4 → Fin M_fin := fun i =>
            if i = k₁ then u ⟨t.1 + 1, ht1⟩
            else Fin.castLE hM_le_fin (Fin.snoc (α := fun _ => Fin M_A4) y' ⟨t.1 + 1, ht1⟩ (perm i))
          have hstep_eq : ∀ (w : Fin 3 → Fin M_A4) (s : Fin M_A4) (hs : s.1 + 1 < M_A4)
              (zw : Fin 4 → Fin M_fin),
              (∀ i, i ≠ k₁ → zw i = Fin.castLE hM_le_fin (Fin.snoc (α := fun _ => Fin M_A4) w s (perm i))) →
              (mkE4 u (Fin.snoc w ⟨s.1 + 1, hs⟩)).supportFn (0, 1) -
                (mkE4 u (Fin.snoc w s)).supportFn (0, 1) =
              f (fun i => ι i (Function.update zw k₁ (u ⟨s.1 + 1, hs⟩) i)) -
                f (fun i => ι i (Function.update zw k₁ (u s) i)) := by
            intro w s hs zw hzw
            have heq1 : (fun i => ι i (if i = k₁ then u (Fin.snoc (α := fun _ => Fin M_A4) w ⟨s.1 + 1, hs⟩ 3)
                else Fin.castLE hM_le_fin (Fin.snoc (α := fun _ => Fin M_A4) w ⟨s.1 + 1, hs⟩ (perm i)))) =
                (fun i => ι i (Function.update zw k₁ (u ⟨s.1 + 1, hs⟩) i)) := by
              funext i
              by_cases hik : i = k₁
              · subst hik
                have hlast : Fin.snoc (α := fun _ => Fin M_A4) w ⟨s.1 + 1, hs⟩ 3 = ⟨s.1 + 1, hs⟩ :=
                  Fin.snoc_last (α := fun _ => Fin M_A4) _ _
                simp [hlast]
              · have hp3 : perm i ≠ 3 := fun h => hik (by have := congrArg perm h; simpa [perm] using this)
                obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hp3
                simp only [hik, ↓reduceIte, Function.update_of_ne hik, hzw i hik]
                congr 2
                rw [← hj]
                simp only [Fin.snoc_castSucc]
            have heq2 : (fun i => ι i (if i = k₁ then u (Fin.snoc (α := fun _ => Fin M_A4) w s 3)
                else Fin.castLE hM_le_fin (Fin.snoc (α := fun _ => Fin M_A4) w s (perm i)))) =
                (fun i => ι i (Function.update zw k₁ (u s) i)) := by
              funext i
              by_cases hik : i = k₁
              · subst hik
                have hlast : Fin.snoc (α := fun _ => Fin M_A4) w s 3 = s :=
                  Fin.snoc_last (α := fun _ => Fin M_A4) _ _
                simp [hlast]
              · simp only [hik, ↓reduceIte, Function.update_of_ne hik, hzw i hik]
            change f _ - f _ = _
            rw [heq1, heq2]
          have h1 := htel zy (u t).1 (u ⟨t.1 + 1, ht1⟩).1
            (le_of_lt (hu_mono (show t < ⟨t.1 + 1, ht1⟩ by exact Nat.lt_succ_self t.1)))
            (u ⟨t.1 + 1, ht1⟩).2
          have h2 := htel zy' (u ⟨t.1 + 1, ht1⟩).1 (u ⟨t.1 + 2, ht2⟩).1
            (le_of_lt (hu_mono (show (⟨t.1 + 1, ht1⟩ : Fin M_A4) < ⟨t.1 + 2, ht2⟩ by exact Nat.lt_succ_self _)))
            (u ⟨t.1 + 2, ht2⟩).2
          have heq_y := hstep_eq y t ht1 zy (fun i hi => by simp [zy, hi])
          have heq_y' := hstep_eq y' ⟨t.1 + 1, ht1⟩ ht2 zy' (fun i hi => by simp [zy', hi])
          have hsub1 : (u ⟨t.1 + 1, ht1⟩).1 - (u t).1 = 999 * 1000 ^ t.1 := by
            dsimp [u]
            have h1p : 1 ≤ 1000 ^ t.1 := Nat.one_le_pow _ _ (by norm_num)
            have : 1000 ^ (t.1 + 1) = 1000 * 1000 ^ t.1 := by rw [pow_succ']
            omega
          have hsub2 : (u ⟨t.1 + 2, ht2⟩).1 - (u ⟨t.1 + 1, ht1⟩).1 = 1000 * (999 * 1000 ^ t.1) := by
            dsimp [u]
            have h1p : 1 ≤ 1000 ^ (t.1 + 1) := Nat.one_le_pow _ _ (by norm_num)
            have : 1000 ^ (t.1 + 1) = 1000 * 1000 ^ t.1 := by rw [pow_succ']
            have : 1000 ^ (t.1 + 2) = 1000 * 1000 ^ (t.1 + 1) := by rw [pow_succ']
            omega
          rw [hsub1] at h1
          rw [hsub2] at h2
          push_cast at h1 h2
          dsimp only
          rw [heq_y, heq_y']
          have hpow_pos : (0 : ℝ) < (1000 : ℝ) ^ t.1 := by positivity
          nlinarith
      · -- Factor-100 shrinking directly via `u := Fin.castLE hM_le_fin`:
        let u : Fin M_A4 → Fin M_fin := Fin.castLE hM_le_fin
        obtain ⟨h1, h2, h3⟩ := hmk_core u (Fin.castLEOrderEmb hM_le_fin).strictMono
        refine ⟨mkE4 u, h1, h2, h3, ?_, Or.inl ?_⟩
        · intro y t ht
          have hlt3 : (Fin.snoc (α := fun _ => Fin M_A4) y t) 3 <
              (Fin.snoc (α := fun _ => Fin M_A4) y ⟨t.1 + 1, ht⟩) 3 := by
            change (Fin.snoc (α := fun _ => Fin M_A4) y t) (Fin.last 3) <
              (Fin.snoc (α := fun _ => Fin M_A4) y ⟨t.1 + 1, ht⟩) (Fin.last 3)
            simp only [Fin.snoc_last]
            exact Nat.lt_succ_self t.1
          have := h3 (Fin.snoc y t) (Fin.snoc y ⟨t.1 + 1, ht⟩) hlt3
          linarith
        · intro y y' t ht1 ht2
          let zy : Fin 4 → Fin M_fin := fun i =>
            if i = k₁ then u t
            else Fin.castLE hM_le_fin (Fin.snoc (α := fun _ => Fin M_A4) y t (perm i))
          let zy' : Fin 4 → Fin M_fin := fun i =>
            if i = k₁ then u ⟨t.1 + 1, ht1⟩
            else Fin.castLE hM_le_fin (Fin.snoc (α := fun _ => Fin M_A4) y' ⟨t.1 + 1, ht1⟩ (perm i))
          have hsh := hshrink zy zy' ⟨t.1, lt_of_lt_of_le t.2 hM_le_fin⟩
            (lt_of_lt_of_le ht1 hM_le_fin) (lt_of_lt_of_le ht2 hM_le_fin)
          dsimp only at hsh
          rw [hσk₁, one_mul, one_mul] at hsh
          have heq1 : (mkE4 u (Fin.snoc y ⟨t.1 + 1, ht1⟩)).supportFn (0, 1) -
              (mkE4 u (Fin.snoc y t)).supportFn (0, 1) =
              f (fun i => ι i (Function.update zy k₁ ⟨t.1 + 1, lt_of_lt_of_le ht1 hM_le_fin⟩ i)) -
              f (fun i => ι i (Function.update zy k₁ ⟨t.1, lt_of_lt_of_le t.2 hM_le_fin⟩ i)) := by
            have ha1 : (fun i => ι i (if i = k₁ then u (Fin.snoc (α := fun _ => Fin M_A4) y ⟨t.1 + 1, ht1⟩ 3)
                else Fin.castLE hM_le_fin (Fin.snoc (α := fun _ => Fin M_A4) y ⟨t.1 + 1, ht1⟩ (perm i)))) =
                (fun i => ι i (Function.update zy k₁ ⟨t.1 + 1, lt_of_lt_of_le ht1 hM_le_fin⟩ i)) := by
              funext i
              by_cases hik : i = k₁
              · subst hik
                have hlast : Fin.snoc (α := fun _ => Fin M_A4) y ⟨t.1 + 1, ht1⟩ 3 = ⟨t.1 + 1, ht1⟩ :=
                  Fin.snoc_last (α := fun _ => Fin M_A4) _ _
                simp [u, hlast]
              · have hp3 : perm i ≠ 3 := fun h => hik (by have := congrArg perm h; simpa [perm] using this)
                obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hp3
                simp only [zy, hik, ↓reduceIte, Function.update_of_ne hik]
                exact congrArg (ι i) (congrArg (Fin.castLE hM_le_fin) (by rw [← hj]; simp only [Fin.snoc_castSucc]))
            have ha2 : (fun i => ι i (if i = k₁ then u (Fin.snoc (α := fun _ => Fin M_A4) y t 3)
                else Fin.castLE hM_le_fin (Fin.snoc (α := fun _ => Fin M_A4) y t (perm i)))) =
                (fun i => ι i (Function.update zy k₁ ⟨t.1, lt_of_lt_of_le t.2 hM_le_fin⟩ i)) := by
              funext i
              by_cases hik : i = k₁
              · subst hik
                have hlast : Fin.snoc (α := fun _ => Fin M_A4) y t 3 = t :=
                  Fin.snoc_last (α := fun _ => Fin M_A4) _ _
                simp only [↓reduceIte, Function.update_self, hlast]
                rfl
              · simp [zy, hik]
            change f _ - f _ = _
            rw [ha1, ha2]
          have heq2 : (mkE4 u (Fin.snoc y' ⟨t.1 + 2, ht2⟩)).supportFn (0, 1) -
              (mkE4 u (Fin.snoc y' ⟨t.1 + 1, ht1⟩)).supportFn (0, 1) =
              f (fun i => ι i (Function.update zy' k₁ ⟨t.1 + 2, lt_of_lt_of_le ht2 hM_le_fin⟩ i)) -
              f (fun i => ι i (Function.update zy' k₁ ⟨t.1 + 1, lt_of_lt_of_le ht1 hM_le_fin⟩ i)) := by
            have hb1 : (fun i => ι i (if i = k₁ then u (Fin.snoc (α := fun _ => Fin M_A4) y' ⟨t.1 + 2, ht2⟩ 3)
                else Fin.castLE hM_le_fin (Fin.snoc (α := fun _ => Fin M_A4) y' ⟨t.1 + 2, ht2⟩ (perm i)))) =
                (fun i => ι i (Function.update zy' k₁ ⟨t.1 + 2, lt_of_lt_of_le ht2 hM_le_fin⟩ i)) := by
              funext i
              by_cases hik : i = k₁
              · subst hik
                have hlast : Fin.snoc (α := fun _ => Fin M_A4) y' ⟨t.1 + 2, ht2⟩ 3 = ⟨t.1 + 2, ht2⟩ :=
                  Fin.snoc_last (α := fun _ => Fin M_A4) _ _
                simp [u, hlast]
              · have hp3 : perm i ≠ 3 := fun h => hik (by have := congrArg perm h; simpa [perm] using this)
                obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hp3
                simp only [zy', hik, ↓reduceIte, Function.update_of_ne hik]
                exact congrArg (ι i) (congrArg (Fin.castLE hM_le_fin) (by rw [← hj]; simp only [Fin.snoc_castSucc]))
            have hb2 : (fun i => ι i (if i = k₁ then u (Fin.snoc (α := fun _ => Fin M_A4) y' ⟨t.1 + 1, ht1⟩ 3)
                else Fin.castLE hM_le_fin (Fin.snoc (α := fun _ => Fin M_A4) y' ⟨t.1 + 1, ht1⟩ (perm i)))) =
                (fun i => ι i (Function.update zy' k₁ ⟨t.1 + 1, lt_of_lt_of_le ht1 hM_le_fin⟩ i)) := by
              funext i
              by_cases hik : i = k₁
              · subst hik
                have hlast : Fin.snoc (α := fun _ => Fin M_A4) y' ⟨t.1 + 1, ht1⟩ 3 = ⟨t.1 + 1, ht1⟩ :=
                  Fin.snoc_last (α := fun _ => Fin M_A4) _ _
                simp [u, hlast]
              · simp [zy', hik]
            change f _ - f _ = _
            rw [hb1, hb2]
          dsimp only
          rw [heq1, heq2]; exact hsh
      · -- Factor-100 growing directly via `u := Fin.castLE hM_le_fin`:
        let u : Fin M_A4 → Fin M_fin := Fin.castLE hM_le_fin
        obtain ⟨h1, h2, h3⟩ := hmk_core u (Fin.castLEOrderEmb hM_le_fin).strictMono
        refine ⟨mkE4 u, h1, h2, h3, ?_, Or.inr ?_⟩
        · intro y t ht
          have hlt3 : (Fin.snoc (α := fun _ => Fin M_A4) y t) 3 <
              (Fin.snoc (α := fun _ => Fin M_A4) y ⟨t.1 + 1, ht⟩) 3 := by
            change (Fin.snoc (α := fun _ => Fin M_A4) y t) (Fin.last 3) <
              (Fin.snoc (α := fun _ => Fin M_A4) y ⟨t.1 + 1, ht⟩) (Fin.last 3)
            simp only [Fin.snoc_last]
            exact Nat.lt_succ_self t.1
          have := h3 (Fin.snoc y t) (Fin.snoc y ⟨t.1 + 1, ht⟩) hlt3
          linarith
        · intro y y' t ht1 ht2
          let zy : Fin 4 → Fin M_fin := fun i =>
            if i = k₁ then u t
            else Fin.castLE hM_le_fin (Fin.snoc (α := fun _ => Fin M_A4) y t (perm i))
          let zy' : Fin 4 → Fin M_fin := fun i =>
            if i = k₁ then u ⟨t.1 + 1, ht1⟩
            else Fin.castLE hM_le_fin (Fin.snoc (α := fun _ => Fin M_A4) y' ⟨t.1 + 1, ht1⟩ (perm i))
          have hgr := hgrow zy zy' ⟨t.1, lt_of_lt_of_le t.2 hM_le_fin⟩
            (lt_of_lt_of_le ht1 hM_le_fin) (lt_of_lt_of_le ht2 hM_le_fin)
          dsimp only at hgr
          rw [hσk₁, one_mul, one_mul] at hgr
          have heq1 : (mkE4 u (Fin.snoc y ⟨t.1 + 1, ht1⟩)).supportFn (0, 1) -
              (mkE4 u (Fin.snoc y t)).supportFn (0, 1) =
              f (fun i => ι i (Function.update zy k₁ ⟨t.1 + 1, lt_of_lt_of_le ht1 hM_le_fin⟩ i)) -
              f (fun i => ι i (Function.update zy k₁ ⟨t.1, lt_of_lt_of_le t.2 hM_le_fin⟩ i)) := by
            have ha1 : (fun i => ι i (if i = k₁ then u (Fin.snoc (α := fun _ => Fin M_A4) y ⟨t.1 + 1, ht1⟩ 3)
                else Fin.castLE hM_le_fin (Fin.snoc (α := fun _ => Fin M_A4) y ⟨t.1 + 1, ht1⟩ (perm i)))) =
                (fun i => ι i (Function.update zy k₁ ⟨t.1 + 1, lt_of_lt_of_le ht1 hM_le_fin⟩ i)) := by
              funext i
              by_cases hik : i = k₁
              · subst hik
                have hlast : Fin.snoc (α := fun _ => Fin M_A4) y ⟨t.1 + 1, ht1⟩ 3 = ⟨t.1 + 1, ht1⟩ :=
                  Fin.snoc_last (α := fun _ => Fin M_A4) _ _
                simp [u, hlast]
              · have hp3 : perm i ≠ 3 := fun h => hik (by have := congrArg perm h; simpa [perm] using this)
                obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hp3
                simp only [zy, hik, ↓reduceIte, Function.update_of_ne hik]
                exact congrArg (ι i) (congrArg (Fin.castLE hM_le_fin) (by rw [← hj]; simp only [Fin.snoc_castSucc]))
            have ha2 : (fun i => ι i (if i = k₁ then u (Fin.snoc (α := fun _ => Fin M_A4) y t 3)
                else Fin.castLE hM_le_fin (Fin.snoc (α := fun _ => Fin M_A4) y t (perm i)))) =
                (fun i => ι i (Function.update zy k₁ ⟨t.1, lt_of_lt_of_le t.2 hM_le_fin⟩ i)) := by
              funext i
              by_cases hik : i = k₁
              · subst hik
                have hlast : Fin.snoc (α := fun _ => Fin M_A4) y t 3 = t :=
                  Fin.snoc_last (α := fun _ => Fin M_A4) _ _
                simp only [↓reduceIte, Function.update_self, hlast]
                rfl
              · simp [zy, hik]
            change f _ - f _ = _
            rw [ha1, ha2]
          have heq2 : (mkE4 u (Fin.snoc y' ⟨t.1 + 2, ht2⟩)).supportFn (0, 1) -
              (mkE4 u (Fin.snoc y' ⟨t.1 + 1, ht1⟩)).supportFn (0, 1) =
              f (fun i => ι i (Function.update zy' k₁ ⟨t.1 + 2, lt_of_lt_of_le ht2 hM_le_fin⟩ i)) -
              f (fun i => ι i (Function.update zy' k₁ ⟨t.1 + 1, lt_of_lt_of_le ht1 hM_le_fin⟩ i)) := by
            have hb1 : (fun i => ι i (if i = k₁ then u (Fin.snoc (α := fun _ => Fin M_A4) y' ⟨t.1 + 2, ht2⟩ 3)
                else Fin.castLE hM_le_fin (Fin.snoc (α := fun _ => Fin M_A4) y' ⟨t.1 + 2, ht2⟩ (perm i)))) =
                (fun i => ι i (Function.update zy' k₁ ⟨t.1 + 2, lt_of_lt_of_le ht2 hM_le_fin⟩ i)) := by
              funext i
              by_cases hik : i = k₁
              · subst hik
                have hlast : Fin.snoc (α := fun _ => Fin M_A4) y' ⟨t.1 + 2, ht2⟩ 3 = ⟨t.1 + 2, ht2⟩ :=
                  Fin.snoc_last (α := fun _ => Fin M_A4) _ _
                simp [u, hlast]
              · have hp3 : perm i ≠ 3 := fun h => hik (by have := congrArg perm h; simpa [perm] using this)
                obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hp3
                simp only [zy', hik, ↓reduceIte, Function.update_of_ne hik]
                exact congrArg (ι i) (congrArg (Fin.castLE hM_le_fin) (by rw [← hj]; simp only [Fin.snoc_castSucc]))
            have hb2 : (fun i => ι i (if i = k₁ then u (Fin.snoc (α := fun _ => Fin M_A4) y' ⟨t.1 + 1, ht1⟩ 3)
                else Fin.castLE hM_le_fin (Fin.snoc (α := fun _ => Fin M_A4) y' ⟨t.1 + 1, ht1⟩ (perm i)))) =
                (fun i => ι i (Function.update zy' k₁ ⟨t.1 + 1, lt_of_lt_of_le ht1 hM_le_fin⟩ i)) := by
              funext i
              by_cases hik : i = k₁
              · subst hik
                have hlast : Fin.snoc (α := fun _ => Fin M_A4) y' ⟨t.1 + 1, ht1⟩ 3 = ⟨t.1 + 1, ht1⟩ :=
                  Fin.snoc_last (α := fun _ => Fin M_A4) _ _
                simp [u, hlast]
              · simp [zy', hik]
            change f _ - f _ = _
            rw [hb1, hb2]
          dsimp only
          rw [heq1, heq2]; exact hgr
    -- Step 3 (Lemma 6.2): Refute both factor-100 shrinking and factor-100 growing via `hLem61`!
    obtain ⟨E4, hE4B, hE4ord, hE4lex, hd_pos, hE4dich⟩ := hA4_grid
    rcases hE4dich with hShr | hGro
    · exact lem_6_2_shrinking hLem61 M_exp hM hNoExp E4 hE4B hE4ord hE4lex hd_pos hShr
    · exact lem_6_2_growing hLem61 M_exp hM hNoExp E4 hE4B hE4ord hE4lex hd_pos hGro

/-! ### C23 Assembly: Theorem 1.1(1)--(3) from `C04`, `C14`, `C20`, `C21`, `C22` -/

/-- Assembly of Main Theorem 1.1(1)--(3) (`C23`) from `C04`, `C14`, `C20`, `C21`, and `C22`. -/
theorem thm_1_1_main_of
    (hC04 : ∀ m : ℕ, m ≤ 5 → HasEllipseGridEmbedding 4 m)
    (hC14 : (∀ N : ℕ, HasEllipseGridEmbedding 4 N) →
      (∀ (N : ℕ) (ε : ℝ), 0 < ε → HasNearDiskGridEmbedding N ε) ∨
      (∀ M : ℕ, HasExpAreaGridEmbedding M))
    (hC20 : ∀ M_exp : ℕ, 2 ≤ M_exp → ¬ HasExpAreaGridEmbedding M_exp →
      ∃ N_A : ℕ, 0 < N_A ∧ ¬ HasNearDiskGridEmbedding N_A (1 / 10000 : ℝ))
    (hC22 : ∃ M_exp : ℕ, 2 ≤ M_exp ∧ ¬ HasExpAreaGridEmbedding M_exp) :
    (∃ M₀ : ℕ, 6 ≤ M₀ ∧ ¬ HasEllipseGridEmbedding 4 M₀) ∧
    (∀ m : ℕ, m ≤ 5 → HasEllipseGridEmbedding 4 m) ∧
    (∃ N₀ : ℕ, 0 < N₀ ∧ ¬ HasTrig2GridEmbedding N₀) := by
  obtain ⟨M_exp, hMexp2, hNoExp⟩ := hC22
  obtain ⟨N_A, hNA_pos, hNoND⟩ := hC20 M_exp hMexp2 hNoExp
  have hNotAll : ¬ ∀ N : ℕ, HasEllipseGridEmbedding 4 N := by
    intro hAll
    rcases hC14 hAll with hCaseI | hCaseII
    · exact hNoND (hCaseI N_A (1 / 10000) (by norm_num))
    · exact hNoExp (hCaseII M_exp)
  push Not at hNotAll
  obtain ⟨M₀, hNoM₀⟩ := hNotAll
  have hM₀_ge6 : 6 ≤ M₀ := by
    by_contra hlt
    exact hNoM₀ (hC04 M₀ (by omega))
  refine ⟨⟨M₀, hM₀_ge6, hNoM₀⟩, hC04, ⟨N_A, hNA_pos, fun hTrig => ?_⟩⟩
  exact hNoND (thm_1_1_trig2_to_neardisk_proved N_A (1 / 10000) hNA_pos (by norm_num) hTrig)

end EllipseOrders.Proofs
