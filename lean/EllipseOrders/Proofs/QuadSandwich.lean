module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.UltraDualQuartic

@[expose] public section

noncomputable section

/-!
# Minimal Two-Slice Foundations, Exact Quadratic-Basin Sandwich, and Boost-Scale Floor

Formalizes Sections 4.1 and 4.3 foundations over every `T : UltraTree`:
- North-pole support-difference notation (`npDiff`, `a0Edge`, `a1Edge`, `a2Edge`, `a4Edge`,
  `supportMaxDiff`, `rotNP`) and exact additivity;
- Definition 4.1 (`IsMinimalTwoSliceConfig`) and Lemma 4.1 (`lem_4_1_w1_loc`);
- Separating-line boost pullback/pushforward identities `(eq:bpull)` and `(eq:fpush)`;
- Exact 4th-order derivative bound `|f_e^{(4)}| ≤ 120 Δ_e ≤ 400 Δ_e` and 4th-order Taylor
  theorems (`taylor2_deriv2_boundsU`, `taylor4_boundsU`) over every `T : UltraTree`;
- Lemma 4.3 (`lem_4_3_scale_bound`, `lem_4_3_deriv_bounds`, `lem_4_3_quad_basin`,
  `lem_4_3_two_zone_dip`, including exact `(eq:NP2)` under `northNorm`);
- Lemma 4.6 (`lem_4_6_boost_floor`): Universal Boost-Scale Floor.
-/

namespace EllipseOrders

open Filter UltraTree ShapeEllipseU

/-! ### Part 1: Trigonometric & North-Pole Support-Difference Primitives -/

lemma IsLittleO.lt_mul_of_pos {T : UltraTree} {x y : T.carrier}
    (h : IsLittleO x y) (hx : 0 ≤ x) (hy : 0 < y) {ε : ℝ} (hε : 0 < ε) :
    x < ofReal T ε * y := by
  have h1 := (isLittleO_pos_iff hx hy).1 h (2 / ε) (by positivity)
  have hεT : 0 < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
  have h2 : ofReal T ε * ofReal T (2 / ε) = 2 := by
    rw [← map_mul]; field_simp [hε.ne']; exact map_ofNat (ofReal T) 2
  have hmul := mul_le_mul_of_nonneg_left h1 hεT.le
  rw [← mul_assoc, h2] at hmul
  have hpos : 0 < ofReal T ε * y := mul_pos hεT hy
  linarith only [hmul, hx, hpos]

private lemma cosU_zero' : (T : UltraTree) → cosU T 0 = 1
  | .real => Real.cos_zero
  | .ultra F U => by
      change cosU (.ultra F U) (mkU (fun _ => 0)) = mkU (fun _ => 1)
      rw [cosU_ultra, mkU_eq_iff]
      exact Filter.Eventually.of_forall fun n => cosU_zero' (F n)

private lemma sinU_zero' : (T : UltraTree) → sinU T 0 = 0
  | .real => Real.sin_zero
  | .ultra F U => by
      change sinU (.ultra F U) (mkU (fun _ => 0)) = mkU (fun _ => 0)
      rw [sinU_ultra, mkU_eq_iff]
      exact Filter.Eventually.of_forall fun n => sinU_zero' (F n)

private lemma sinU_cosU_small_bounds : (T : UltraTree) → ∀ φ : T.carrier, |φ| ≤ (1 / 5 : T.carrier) →
    (9 / 10 : T.carrier) * |φ| ≤ |sinU T φ| ∧ (9 / 10 : T.carrier) ≤ cosU T φ
  | .real, φ, hφ => by
      let x : ℝ := φ
      change |x| ≤ 1 / 5 at hφ
      change (9 / 10 : ℝ) * |x| ≤ |Real.sin x| ∧ (9 / 10 : ℝ) ≤ Real.cos x
      have hcos : (9 / 10 : ℝ) ≤ Real.cos x := by
        have h := Real.one_sub_sq_div_two_le_cos (x := x)
        have hsq : x ^ 2 ≤ 1 / 25 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
        linarith
      have hsin : (9 / 10 : ℝ) * |x| ≤ |Real.sin x| := by
        have hsub : |x - Real.sin x| ≤ |x| ^ 3 / 4 := by
          rcases le_total 0 x with h0 | h0
          · by_cases hz : x = 0
            · simp [hz]
            · have hpos : 0 < x := lt_of_le_of_ne h0 (Ne.symm hz)
              have hgt := Real.sin_gt_sub_cube hpos
              have hle_s := Real.sin_le h0
              rw [abs_of_nonneg (by linarith), abs_of_pos hpos]
              nlinarith [pow_nonneg h0 3]
          · by_cases hz : x = 0
            · simp [hz]
            · have hneg : x < 0 := lt_of_le_of_ne h0 hz
              have hpos : 0 < -x := by linarith
              have hgt := Real.sin_gt_sub_cube hpos
              have hle_s := Real.sin_le hpos.le
              rw [Real.sin_neg] at hgt hle_s
              rw [abs_of_nonpos (by linarith), abs_of_neg hneg]
              nlinarith [pow_nonneg hpos.le 3]
        have htri : |x| - |Real.sin x| ≤ |x - Real.sin x| := abs_sub_abs_le_abs_sub x (Real.sin x)
        have hcube : |x| ^ 3 / 4 ≤ (1 / 10 : ℝ) * |x| := by
          have hsq : |x| ^ 2 ≤ 1 / 25 := by nlinarith [abs_nonneg x]
          have : |x| ^ 3 = |x| ^ 2 * |x| := by ring
          nlinarith [abs_nonneg x]
        linarith
      exact ⟨hsin, hcos⟩
  | .ultra F U, φ, hφ => by
      obtain ⟨fφ, rfl⟩ := exists_mkU φ
      have hφ' : ∀ᶠ n in (U : Filter ℕ), |fφ n| ≤ (1 / 5 : (F n).carrier) := by
        simpa only [mkU_abs, mkU_one, mkU_ofNat, mkU_div, mkU_le_iff] using hφ
      have hall := hφ'.mono fun n hn => sinU_cosU_small_bounds (F n) (fφ n) hn
      constructor
      · simpa only [mkU_ofNat, mkU_div, mkU_abs, mkU_mul, sinU_ultra, mkU_le_iff] using
          hall.mono fun _ h => h.1
      · simpa only [mkU_ofNat, mkU_div, cosU_ultra, mkU_le_iff] using
          hall.mono fun _ h => h.2

lemma cosU_pi_div_two : (T : UltraTree) → cosU T (piU T / 2) = 0
  | .real => Real.cos_pi_div_two
  | .ultra F U => by
      have hpi : piU (.ultra F U) / 2 = mkU (fun n => piU (F n) / 2) := by
        simp [piU, ofReal_ultra, mkU_div, mkU_ofNat]
      rw [hpi, cosU_ultra]
      change mkU (fun n => cosU (F n) (piU (F n) / 2)) = mkU (fun _ => 0)
      rw [mkU_eq_iff]
      exact Filter.Eventually.of_forall fun n => cosU_pi_div_two (F n)

lemma sinU_pi_div_two : (T : UltraTree) → sinU T (piU T / 2) = 1
  | .real => Real.sin_pi_div_two
  | .ultra F U => by
      have hpi : piU (.ultra F U) / 2 = mkU (fun n => piU (F n) / 2) := by
        simp [piU, ofReal_ultra, mkU_div, mkU_ofNat]
      rw [hpi, sinU_ultra]
      change mkU (fun n => sinU (F n) (piU (F n) / 2)) = mkU (fun _ => 1)
      rw [mkU_eq_iff]
      exact Filter.Eventually.of_forall fun n => sinU_pi_div_two (F n)

lemma cosU_pi : (T : UltraTree) → cosU T (piU T) = -1
  | .real => Real.cos_pi
  | .ultra F U => by
      have hpi : piU (.ultra F U) = mkU (fun n => piU (F n)) := by
        simp [piU, ofReal_ultra]
      rw [hpi, cosU_ultra]
      have hm1 : (-1 : (UltraTree.ultra F U).carrier) = mkU (fun _ => (-1 : _)) := by
        rw [← mkU_neg, mkU_one]
      rw [hm1, mkU_eq_iff]
      exact Filter.Eventually.of_forall fun n => cosU_pi (F n)

lemma sinU_pi : (T : UltraTree) → sinU T (piU T) = 0
  | .real => Real.sin_pi
  | .ultra F U => by
      have hpi : piU (.ultra F U) = mkU (fun n => piU (F n)) := by
        simp [piU, ofReal_ultra]
      rw [hpi, sinU_ultra]
      change mkU (fun n => sinU (F n) (piU (F n))) = mkU (fun _ => 0)
      rw [mkU_eq_iff]
      exact Filter.Eventually.of_forall fun n => sinU_pi (F n)

lemma cosU_pi_div_two_add (T : UltraTree) (φ : T.carrier) :
    cosU T (piU T / 2 + φ) = -sinU T φ := by
  rw [cosU_add, cosU_pi_div_two, sinU_pi_div_two]; ring

lemma sinU_pi_div_two_add (T : UltraTree) (φ : T.carrier) :
    sinU T (piU T / 2 + φ) = cosU T φ := by
  rw [sinU_add, sinU_pi_div_two, cosU_pi_div_two]; ring

lemma exists_cosU_sinU_Icc : (T : UltraTree) → ∀ u : T.carrier × T.carrier,
    u.1 ^ 2 + u.2 ^ 2 = 1 →
    ∃ θ : T.carrier, -piU T ≤ θ ∧ θ ≤ piU T ∧ cosU T θ = u.1 ∧ sinU T θ = u.2
  | .real, u, hu => by
      let z : ℂ := ⟨u.1, u.2⟩
      have hu' : (u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2 = 1 := hu
      have hnorm : ‖z‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_apply]
        have h1 : z.re * z.re + z.im * z.im = 1 := by
          change (u.1 : ℝ) * u.1 + (u.2 : ℝ) * u.2 = 1; nlinarith
        rw [h1, Real.sqrt_one]
      have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hnorm
      refine ⟨Complex.arg z, le_of_lt (Complex.neg_pi_lt_arg z), Complex.arg_le_pi z, ?_, ?_⟩
      · have h := Complex.cos_arg hz0; rwa [hnorm, div_one] at h
      · have h := Complex.sin_arg z; rwa [hnorm, div_one] at h
  | .ultra F U, u, hu => by
      rcases u with ⟨u1, u2⟩
      obtain ⟨f1, rfl⟩ := exists_mkU u1
      obtain ⟨f2, rfl⟩ := exists_mkU u2
      have hsq : ∀ᶠ n in (U : Filter ℕ), (f1 n) ^ 2 + (f2 n) ^ 2 = 1 := by
        simpa only [mkU_pow, mkU_add, mkU_one, mkU_eq_iff] using hu
      classical
      let θn : ∀ n, (F n).carrier := fun n =>
        if hn : (f1 n) ^ 2 + (f2 n) ^ 2 = 1 then
          Classical.choose (exists_cosU_sinU_Icc (F n) (f1 n, f2 n) hn)
        else 0
      refine ⟨mkU θn, ?_, ?_, ?_, ?_⟩
      · change mkU (fun n => -piU (F n)) ≤ mkU θn
        rw [mkU_le_iff]
        exact hsq.mono fun n hn => by
          simp only [θn, hn, ↓reduceDIte]
          exact (Classical.choose_spec (exists_cosU_sinU_Icc (F n) (f1 n, f2 n) hn)).1
      · change mkU θn ≤ mkU (fun n => piU (F n))
        rw [mkU_le_iff]
        exact hsq.mono fun n hn => by
          simp only [θn, hn, ↓reduceDIte]
          exact (Classical.choose_spec (exists_cosU_sinU_Icc (F n) (f1 n, f2 n) hn)).2.1
      · rw [cosU_ultra, mkU_eq_iff]
        exact hsq.mono fun n hn => by
          simp only [θn, hn, ↓reduceDIte]
          exact (Classical.choose_spec (exists_cosU_sinU_Icc (F n) (f1 n, f2 n) hn)).2.2.1
      · rw [sinU_ultra, mkU_eq_iff]
        exact hsq.mono fun n hn => by
          simp only [θn, hn, ↓reduceDIte]
          exact (Classical.choose_spec (exists_cosU_sinU_Icc (F n) (f1 n, f2 n) hn)).2.2.2

/-- Exact global maximum `Δ_e = max_{θ ∈ [-π, π]} (h_{e₂}(θ) - h_{e₁}(θ))` over any `T : UltraTree`. -/
def supportMaxDiff {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) : T.carrier :=
  let θ := Classical.choose (exists_min_supportDiffU T e₂ e₁
    (a := -piU T) (b := piU T) (by linarith [piU_pos T]))
  e₂.supportTheta θ - e₁.supportTheta θ

lemma exists_eq_supportMaxDiff {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) :
    ∃ θ : T.carrier, e₂.supportTheta θ - e₁.supportTheta θ = supportMaxDiff e₁ e₂ :=
  ⟨_, rfl⟩

lemma le_supportMaxDiff_unit {T : UltraTree} (e₁ e₂ : ShapeEllipseU T)
    {u : T.carrier × T.carrier} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    e₂.supportFn u - e₁.supportFn u ≤ supportMaxDiff e₁ e₂ := by
  obtain ⟨θ, hlo, hhi, hc, hs⟩ := exists_cosU_sinU_Icc T u hu
  have hspec := Classical.choose_spec (exists_min_supportDiffU T e₂ e₁
    (a := -piU T) (b := piU T) (by linarith [piU_pos T]))
  have hmin := hspec.2.2.1 θ hlo hhi
  have hu_eq : (cosU T θ, sinU T θ) = u := Prod.ext hc hs
  change e₁.supportTheta _ - e₂.supportTheta _ ≤ e₁.supportTheta θ - e₂.supportTheta θ at hmin
  have h1 : e₁.supportTheta θ = e₁.supportFn u := by rw [supportTheta, hu_eq]
  have h2 : e₂.supportTheta θ = e₂.supportFn u := by rw [supportTheta, hu_eq]
  rw [h1, h2] at hmin
  unfold supportMaxDiff
  linarith

lemma le_supportMaxDiff {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (θ : T.carrier) :
    e₂.supportTheta θ - e₁.supportTheta θ ≤ supportMaxDiff e₁ e₂ :=
  le_supportMaxDiff_unit e₁ e₂ (cosU_sq_add_sinU_sq T θ)

lemma supportMaxDiff_nonneg {T : UltraTree} {e₁ e₂ : ShapeEllipseU T}
    (h12 : e₁.toSet ⊆ e₂.toSet) : 0 ≤ supportMaxDiff e₁ e₂ := by
  have h0 := (subset_iff_supportTheta_le T e₁ e₂).mp h12 0
  linarith [le_supportMaxDiff e₁ e₂ 0]

lemma supportMaxDiff_rotate {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (c : T.carrier) :
    supportMaxDiff (e₁.rotate c) (e₂.rotate c) = supportMaxDiff e₁ e₂ := by
  apply le_antisymm
  · obtain ⟨θ, hθ⟩ := exists_eq_supportMaxDiff (e₁.rotate c) (e₂.rotate c)
    rw [← hθ, rotate_supportTheta, rotate_supportTheta]
    exact le_supportMaxDiff e₁ e₂ (θ - c)
  · obtain ⟨θ, hθ⟩ := exists_eq_supportMaxDiff e₁ e₂
    rw [← hθ]
    have h := le_supportMaxDiff (e₁.rotate c) (e₂.rotate c) (θ + c)
    rw [rotate_supportTheta, rotate_supportTheta, add_sub_cancel_right] at h
    exact h

/-- North-pole-centered rotation `R_c(e)` satisfying `h_{R_c(e)}(π/2 + φ) = h_e(π/2 + φ + c)`. -/
def rotNP {T : UltraTree} (e : ShapeEllipseU T) (c : T.carrier) : ShapeEllipseU T :=
  e.rotate (-c)

lemma rotNP_subset_iff {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (c : T.carrier) :
    (rotNP e₁ c).toSet ⊆ (rotNP e₂ c).toSet ↔ e₁.toSet ⊆ e₂.toSet :=
  rotate_subset_iff e₁ e₂ (-c)

lemma rotNP_supportTheta {T : UltraTree} (e : ShapeEllipseU T) (c α : T.carrier) :
    (rotNP e c).supportTheta α = e.supportTheta (α + c) := by
  rw [rotNP, rotate_supportTheta, sub_neg_eq_add]

lemma supportMaxDiff_rotNP {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (c : T.carrier) :
    supportMaxDiff (rotNP e₁ c) (rotNP e₂ c) = supportMaxDiff e₁ e₂ :=
  supportMaxDiff_rotate e₁ e₂ (-c)

/-- North-pole support difference `f_e(φ) = h_{e₂}(π/2 + φ) - h_{e₁}(π/2 + φ)` and derivatives. -/
def npDiff {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (φ : T.carrier) : T.carrier :=
  e₂.supportTheta (piU T / 2 + φ) - e₁.supportTheta (piU T / 2 + φ)

def npDiff1 {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (φ : T.carrier) : T.carrier :=
  e₂.supportDeriv1 (piU T / 2 + φ) - e₁.supportDeriv1 (piU T / 2 + φ)

def npDiff2 {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (φ : T.carrier) : T.carrier :=
  e₂.supportDeriv2 (piU T / 2 + φ) - e₁.supportDeriv2 (piU T / 2 + φ)

def npDiff3 {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (φ : T.carrier) : T.carrier :=
  e₂.supportDeriv3 (piU T / 2 + φ) - e₁.supportDeriv3 (piU T / 2 + φ)

def npDiff4 {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (φ : T.carrier) : T.carrier :=
  e₂.supportDeriv4 (piU T / 2 + φ) - e₁.supportDeriv4 (piU T / 2 + φ)

def a0Edge {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) : T.carrier := npDiff e₁ e₂ 0
def a1Edge {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) : T.carrier := npDiff1 e₁ e₂ 0
def a2Edge {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) : T.carrier := npDiff2 e₁ e₂ 0 / 2
def a4Edge {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) : T.carrier := npDiff e₁ e₂ (piU T)

lemma a0Edge_eq_supportFn {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) :
    a0Edge e₁ e₂ = e₂.supportFn (0, 1) - e₁.supportFn (0, 1) := by
  simp only [a0Edge, npDiff, add_zero, supportTheta, cosU_pi_div_two, sinU_pi_div_two]

lemma a4Edge_eq_supportFn {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) :
    a4Edge e₁ e₂ = e₂.supportFn (0, -1) - e₁.supportFn (0, -1) := by
  simp only [a4Edge, npDiff, supportTheta, cosU_pi_div_two_add, sinU_pi_div_two_add,
    sinU_pi, cosU_pi, neg_zero]

lemma a0Edge_add {T : UltraTree} (e₁ e₂ e₃ : ShapeEllipseU T) :
    a0Edge e₁ e₃ = a0Edge e₁ e₂ + a0Edge e₂ e₃ := by unfold a0Edge npDiff; ring

lemma a1Edge_add {T : UltraTree} (e₁ e₂ e₃ : ShapeEllipseU T) :
    a1Edge e₁ e₃ = a1Edge e₁ e₂ + a1Edge e₂ e₃ := by unfold a1Edge npDiff1; ring

lemma a2Edge_add {T : UltraTree} (e₁ e₂ e₃ : ShapeEllipseU T) :
    a2Edge e₁ e₃ = a2Edge e₁ e₂ + a2Edge e₂ e₃ := by unfold a2Edge npDiff2; ring

lemma a4Edge_add {T : UltraTree} (e₁ e₂ e₃ : ShapeEllipseU T) :
    a4Edge e₁ e₃ = a4Edge e₁ e₂ + a4Edge e₂ e₃ := by unfold a4Edge npDiff; ring

lemma rotNP_supportDeriv1 {T : UltraTree} (e : ShapeEllipseU T) (c α : T.carrier) :
    (rotNP e c).supportDeriv1 α = e.supportDeriv1 (α + c) := by
  unfold rotNP rotate affineMap supportDeriv1 quadThetaDeriv1 halfWidth quadForm
  have hc := cosU_add T α c
  have hs := sinU_add T α c
  have hc_neg := cosU_neg T c
  have hs_neg := sinU_neg T c
  have hcs := cosU_sq_add_sinU_sq T c
  have h1 :
      (e.s11 * cosU T (-c) ^ 2 + 2 * e.s12 * cosU T (-c) * (-sinU T (-c)) +
          e.s22 * (-sinU T (-c)) ^ 2) * cosU T α ^ 2 +
        2 * (e.s11 * cosU T (-c) * sinU T (-c) +
          e.s12 * (cosU T (-c) * cosU T (-c) + -sinU T (-c) * sinU T (-c)) +
          e.s22 * (-sinU T (-c)) * cosU T (-c)) * cosU T α * sinU T α +
        (e.s11 * sinU T (-c) ^ 2 + 2 * e.s12 * sinU T (-c) * cosU T (-c) +
          e.s22 * cosU T (-c) ^ 2) * sinU T α ^ 2 =
      e.s11 * cosU T (α + c) ^ 2 + 2 * e.s12 * cosU T (α + c) * sinU T (α + c) +
        e.s22 * sinU T (α + c) ^ 2 := by
    rw [hc, hs, hc_neg, hs_neg]; ring
  have h2 :
      2 * ((e.s11 * sinU T (-c) ^ 2 + 2 * e.s12 * sinU T (-c) * cosU T (-c) +
            e.s22 * cosU T (-c) ^ 2) -
          (e.s11 * cosU T (-c) ^ 2 + 2 * e.s12 * cosU T (-c) * (-sinU T (-c)) +
            e.s22 * (-sinU T (-c)) ^ 2)) * cosU T α * sinU T α +
        2 * (e.s11 * cosU T (-c) * sinU T (-c) +
          e.s12 * (cosU T (-c) * cosU T (-c) + -sinU T (-c) * sinU T (-c)) +
          e.s22 * (-sinU T (-c)) * cosU T (-c)) * (cosU T α ^ 2 - sinU T α ^ 2) =
      2 * (e.s22 - e.s11) * cosU T (α + c) * sinU T (α + c) +
        2 * e.s12 * (cosU T (α + c) ^ 2 - sinU T (α + c) ^ 2) := by
    rw [hc, hs, hc_neg, hs_neg]; ring
  have h3 :
      -(cosU T (-c) * e.cx + -sinU T (-c) * e.cy + 0) * sinU T α +
        (sinU T (-c) * e.cx + cosU T (-c) * e.cy + 0) * cosU T α =
      -e.cx * sinU T (α + c) + e.cy * cosU T (α + c) := by
    rw [hc, hs, hc_neg, hs_neg]; ring
  dsimp only
  rw [h1, h2, h3]

lemma rotNP_supportDeriv2 {T : UltraTree} (e : ShapeEllipseU T) (c α : T.carrier) :
    (rotNP e c).supportDeriv2 α = e.supportDeriv2 (α + c) := by
  unfold supportDeriv2 curvRadius
  rw [rotNP_supportTheta]
  congr 1
  have hdet : (rotNP e c).det = e.det := by
    rw [rotNP, rotate, affineMap_det]
    have hcs := cosU_sq_add_sinU_sq T (-c)
    have h1 : cosU T (-c) * cosU T (-c) - -sinU T (-c) * sinU T (-c) = 1 := by
      have : cosU T (-c) ^ 2 + sinU T (-c) ^ 2 = 1 := hcs; linarith
    rw [h1, one_pow, one_mul]
  have hw : (rotNP e c).halfWidth (cosU T α, sinU T α) =
      e.halfWidth (cosU T (α + c), sinU T (α + c)) := by
    unfold rotNP rotate affineMap halfWidth quadForm
    dsimp only
    congr 1
    rw [cosU_add, sinU_add, cosU_neg, sinU_neg]; ring
  rw [hdet, hw]

lemma npDiff_rotNP {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (c φ : T.carrier) :
    npDiff (rotNP e₁ c) (rotNP e₂ c) φ = npDiff e₁ e₂ (φ + c) := by
  unfold npDiff; rw [rotNP_supportTheta, rotNP_supportTheta, add_assoc]

lemma npDiff1_rotNP {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (c φ : T.carrier) :
    npDiff1 (rotNP e₁ c) (rotNP e₂ c) φ = npDiff1 e₁ e₂ (φ + c) := by
  unfold npDiff1; rw [rotNP_supportDeriv1, rotNP_supportDeriv1, add_assoc]

lemma npDiff2_rotNP {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (c φ : T.carrier) :
    npDiff2 (rotNP e₁ c) (rotNP e₂ c) φ = npDiff2 e₁ e₂ (φ + c) := by
  unfold npDiff2; rw [rotNP_supportDeriv2, rotNP_supportDeriv2, add_assoc]

lemma rotNP_nearDisk {T : UltraTree} {e : ShapeEllipseU T} {η : T.carrier}
    (hn : e.nearDisk η) (c : T.carrier) : (rotNP e c).nearDisk η := by
  intro θ
  rw [rotNP_supportTheta]
  exact hn (θ + c)

lemma rotNP_unitDisk {T : UltraTree} (c : T.carrier) :
    (rotNP (unitDisk T) c).toSet = unitDisk2DU T := by
  ext ⟨x, y⟩
  have hsub : (rotNP (unitDisk T) c).toSet ⊆ (unitDisk T).toSet ∧
      (unitDisk T).toSet ⊆ (rotNP (unitDisk T) c).toSet := by
    rw [subset_iff_supportTheta_le, subset_iff_supportTheta_le]
    constructor <;> intro θ
    · rw [rotNP_supportTheta]
      simp [supportTheta, unitDisk, supportFn, halfWidth, quadForm,
        cosU_sq_add_sinU_sq, sqrtU_one]
    · rw [rotNP_supportTheta]
      simp [supportTheta, unitDisk, supportFn, halfWidth, quadForm,
        cosU_sq_add_sinU_sq, sqrtU_one]
  rw [← unitDisk_toSet]
  exact ⟨fun h => hsub.1 h, fun h => hsub.2 h⟩

/-! ### Part 2: Definition 4.1 (`IsMinimalTwoSliceConfig`) & Lemma 4.1 (`lem_4_1_w1_loc`) -/

/-- Definition 4.1 (Minimal Two-Slice Configuration) over any `T : UltraTree`.
`false` denotes Slice `A`, `true` denotes Slice `B` (`false < true`). -/
structure IsMinimalTwoSliceConfig (T : UltraTree) (M : ℕ)
    (E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T) : Prop where
  hM : 2 ≤ M
  order_emb : ∀ (x y : Fin 3 → Fin M) (a b : Bool),
    (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E x a).toSet ⊆ (E y b).toSet
  top_B_unit : E (fun _ => ⟨M - 1, by omega⟩) true = ShapeEllipseU.unitDisk T
  topA_C4_pos : 0 < (E (fun _ => ⟨M - 1, by omega⟩) false).dualCoeff4
  has_sliceB_scale :
    ∃ sB : T.carrier, 0 ≤ sB ∧ IsInfinitesimal sB ∧
      (∀ z : Fin 3 → Fin M, (E z true).nearDisk sB) ∧
      IsLittleO sB (E (fun _ => ⟨M - 1, by omega⟩) false).dualCoeff4
  has_topA_nearDisk :
    ∃ ηA : T.carrier, 0 ≤ ηA ∧ IsInfinitesimal ηA ∧
      (E (fun _ => ⟨M - 1, by omega⟩) false).nearDisk ηA
  centroid_inf :
    let E_A := E (fun _ => ⟨M - 1, by omega⟩) false
    IsInfinitesimal (-E_A.dualCoeff3 / (4 * E_A.dualCoeff4))
  shifted_coeffs_inf :
    let E_A := E (fun _ => ⟨M - 1, by omega⟩) false
    let C4 := E_A.dualCoeff4
    let cA := -E_A.dualCoeff3 / (4 * C4)
    let α2 := (E_A.dualCoeff2 + 3 * E_A.dualCoeff3 * cA + 6 * C4 * cA ^ 2) / C4
    let α1 := (E_A.dualCoeff1 + 2 * E_A.dualCoeff2 * cA +
      3 * E_A.dualCoeff3 * cA ^ 2 + 4 * C4 * cA ^ 3) / C4
    let α0 := (E_A.dualCoeff0 + E_A.dualCoeff1 * cA + E_A.dualCoeff2 * cA ^ 2 +
      E_A.dualCoeff3 * cA ^ 3 + C4 * cA ^ 4) / C4
    IsInfinitesimal α2 ∧ IsInfinitesimal α1 ∧ IsInfinitesimal α0

/-- Helper: every unit vector `u ≠ (0, -1)` equals `uStereoU T (u.1 / (1 + u.2))`. -/
lemma uStereoU_eq_of_ne_south {T : UltraTree} {u : T.carrier × T.carrier}
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (hsouth : u ≠ (0, -1)) :
    u.2 ≠ -1 ∧ uStereoU T (u.1 / (1 + u.2)) = u := by
  have hu2 : u.2 ≠ -1 := by
    intro h2
    have h1sq : u.1 ^ 2 = 0 := by nlinarith only [hu, h2]
    have h1 : u.1 = 0 := sq_eq_zero_iff.mp h1sq
    exact hsouth (Prod.ext h1 h2)
  have h1p : 1 + u.2 ≠ 0 := by intro h; apply hu2; linarith
  refine ⟨hu2, ?_⟩
  unfold uStereoU
  ext
  · dsimp only
    have hden : 1 + (u.1 / (1 + u.2)) ^ 2 = 2 / (1 + u.2) := by
      field_simp [h1p]
      have : u.1 ^ 2 = 1 - u.2 ^ 2 := by linarith
      nlinarith only [this]
    rw [hden]; field_simp [h1p]
  · dsimp only
    have hden : 1 + (u.1 / (1 + u.2)) ^ 2 = 2 / (1 + u.2) := by
      field_simp [h1p]
      have : u.1 ^ 2 = 1 - u.2 ^ 2 := by linarith
      nlinarith only [this]
    have hnum : 1 - (u.1 / (1 + u.2)) ^ 2 = 2 * u.2 / (1 + u.2) := by
      field_simp [h1p]
      have : u.1 ^ 2 = 1 - u.2 ^ 2 := by linarith
      nlinarith only [this]
    rw [hnum, hden]; field_simp [h1p]

/-- Lemma 4.1 (`lem:w1_loc`): in any Minimal Two-Slice Configuration, every separating unit
normal `u` of `E(y, A) ⊈ E(z, B)` avoids the south pole `(0, -1)` and has infinitesimal
stereographic parameter `w_* = u.1 / (1 + u.2) ∈ m_T`. -/
theorem lem_4_1_w1_loc {T : UltraTree} {M : ℕ}
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    (hcfg : IsMinimalTwoSliceConfig T M E)
    {y z : Fin 3 → Fin M} {u : T.carrier × T.carrier}
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hwit : (E z true).supportFn u < (E y false).supportFn u) :
    u ≠ (0, -1) ∧ IsInfinitesimal (u.1 / (1 + u.2)) := by
  have hM := hcfg.hM
  obtain ⟨sB, hsB_nonneg, _hsB_inf, hsliceB_nearDisk, hsB_littleO_C4⟩ := hcfg.has_sliceB_scale
  set top : Fin 3 → Fin M := fun _ => ⟨M - 1, by omega⟩
  set E_A := E top false
  have htop_ge : ∀ x : Fin 3 → Fin M, x ≤ top := fun x i => by
    change (x i).1 ≤ M - 1; omega
  have hyA : (E y false).toSet ⊆ E_A.toSet :=
    (hcfg.order_emb y top false false).mp ⟨htop_ge y, Or.inl rfl⟩
  have hAB : E_A.toSet ⊆ unitDisk2DU T := by
    rw [← unitDisk_toSet, ← hcfg.top_B_unit]
    exact (hcfg.order_emb top top false true).mp ⟨le_rfl, Or.inl rfl⟩
  have hEA_gt : (E z true).supportFn u < E_A.supportFn u := by
    have hmono := (subset_iff_supportFn_le T (E y false) E_A).mp hyA u
    linarith
  have hz_ge : 1 - sB ≤ (E z true).supportFn u := by
    obtain ⟨θ, hc, hs⟩ := exists_cosU_sinU T u hu
    have hnd := hsliceB_nearDisk z θ
    have heq : (E z true).supportFn u = (E z true).supportTheta θ := by
      rw [supportTheta, hc, hs]
    rw [heq]; linarith [(abs_le.mp hnd).1]
  have hgap : 1 - E_A.supportFn u < sB := by linarith
  have hC4_pos : 0 < E_A.dualCoeff4 := hcfg.topA_C4_pos
  have hC4_ne : E_A.dualCoeff4 ≠ 0 := hC4_pos.ne'
  have hne_south : u ≠ (0, -1) := by
    intro hs
    rw [hs] at hgap
    have hsup1 : E_A.supportFn (0, 1) ≤ 1 := by
      have hle := (subset_iff_supportFn_le T E_A (unitDisk T)).mp
        (by rwa [unitDisk_toSet]) (0, 1)
      simpa [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one] using hle
    have hfac4 : E_A.dualCoeff4 = (1 - E_A.supportFn (0, -1)) * (1 + E_A.supportFn (0, 1)) := by
      have hw : E_A.halfWidth (0, 1) = sqrtU T E_A.s22 := by
        simp [halfWidth, quadForm]
      have hw2 : E_A.halfWidth (0, -1) = sqrtU T E_A.s22 := by
        simp [halfWidth, quadForm]
      have hsq : sqrtU T E_A.s22 ^ 2 = E_A.s22 := sqrtU_sq T E_A.s22_pos.le
      dsimp only [ShapeEllipseU.dualCoeff4, supportFn]; rw [hw, hw2]
      nlinarith only [hsq]
    have h4le : E_A.dualCoeff4 ≤ 2 * (1 - E_A.supportFn (0, -1)) := by
      rw [hfac4]
      have hnn : 0 ≤ 1 - E_A.supportFn (0, -1) := by
        have hle := (subset_iff_supportFn_le T E_A (unitDisk T)).mp
          (by rwa [unitDisk_toSet]) (0, -1)
        have : E_A.supportFn (0, -1) ≤ 1 := by
          simpa [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one] using hle
        linarith
      nlinarith only [hnn, hsup1]
    have hsB_lt : sB < (1 / 2 : T.carrier) * E_A.dualCoeff4 := by
      have hlo := IsLittleO.lt_mul_of_pos hsB_littleO_C4 hsB_nonneg hC4_pos (by norm_num : (0 : ℝ) < 1 / 2)
      simpa [map_div₀, map_one, map_ofNat] using hlo
    linarith
  refine ⟨hne_south, ?_⟩
  set w := u.1 / (1 + u.2)
  have huw : uStereoU T w = u := (uStereoU_eq_of_ne_south hu hne_south).2
  have hQ_le : E_A.dualQuartic w / (2 * (1 + w ^ 2) ^ 2) < sB := by
    have h4 := (dualQuartic_part1_ultra T E_A hAB w).2.2.2
    rw [huw] at h4
    linarith
  have hQ_lt : E_A.dualQuartic w < 2 * sB * (1 + w ^ 2) ^ 2 := by
    have hpos : (0 : T.carrier) < 2 * (1 + w ^ 2) ^ 2 := by positivity
    have hmul := (div_lt_iff₀ hpos).mp hQ_le
    linarith
  -- Show `w` is infinitesimal by contradiction
  rw [isInfinitesimal_iff_lt]
  intro ε hε
  by_contra hnot
  push Not at hnot
  set c : ℝ := min ε 1
  have hc_pos : 0 < c := lt_min hε zero_lt_one
  have hc_le1 : c ≤ 1 := min_le_right _ _
  have hw_ge : ofReal T c ≤ |w| := le_trans ((ofReal_le_iff T).mpr (min_le_left _ _)) hnot
  set C4 := E_A.dualCoeff4
  set cA := -E_A.dualCoeff3 / (4 * C4)
  set α2 := (E_A.dualCoeff2 + 3 * E_A.dualCoeff3 * cA + 6 * C4 * cA ^ 2) / C4
  set α1 := (E_A.dualCoeff1 + 2 * E_A.dualCoeff2 * cA +
    3 * E_A.dualCoeff3 * cA ^ 2 + 4 * C4 * cA ^ 3) / C4
  set α0 := (E_A.dualCoeff0 + E_A.dualCoeff1 * cA + E_A.dualCoeff2 * cA ^ 2 +
    E_A.dualCoeff3 * cA ^ 3 + C4 * cA ^ 4) / C4
  have hshift : E_A.dualQuartic w =
      C4 * ((w - cA) ^ 4 + α2 * (w - cA) ^ 2 + α1 * (w - cA) + α0) := by
    rw [dualQuartic_eq_poly_ultra]
    dsimp only [α2, α1, α0, cA]
    field_simp [hC4_ne]; ring
  set t := w - cA
  have hcA_lt : |cA| < ofReal T (c / 2) :=
    (isInfinitesimal_iff_lt.mp hcfg.centroid_inf) (c / 2) (by linarith)
  have ht_ge_half : |w| / 2 ≤ |t| := by
    have htri : |w| - |cA| ≤ |t| := by
      have := abs_sub_abs_le_abs_sub w cA; linarith
    have hhalf : |cA| ≤ |w| / 2 := by
      have hc2 : ofReal T (c / 2) = ofReal T c / 2 := by
        rw [map_div₀, map_ofNat]
      linarith
    linarith
  have ht_ge_c : ofReal T (c / 2) ≤ |t| := by
    have hc2 : ofReal T (c / 2) = ofReal T c / 2 := by rw [map_div₀, map_ofNat]
    linarith
  have ht_pos : 0 < |t| := lt_of_lt_of_le (by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by linarith)) ht_ge_c
  obtain ⟨hα2, hα1, hα0⟩ := hcfg.shifted_coeffs_inf
  have hα2_lt : |α2| < ofReal T ((c / 2) ^ 2 / 6) :=
    (isInfinitesimal_iff_lt.mp hα2) _ (by positivity)
  have hα1_lt : |α1| < ofReal T ((c / 2) ^ 3 / 6) :=
    (isInfinitesimal_iff_lt.mp hα1) _ (by positivity)
  have hα0_lt : |α0| < ofReal T ((c / 2) ^ 4 / 6) :=
    (isInfinitesimal_iff_lt.mp hα0) _ (by positivity)
  have hpow2 : ofReal T ((c / 2) ^ 2) ≤ t ^ 2 := by
    rw [map_pow, ← sq_abs t]
    exact pow_le_pow_left₀ (by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by linarith)) ht_ge_c 2
  have hpow3 : ofReal T ((c / 2) ^ 3) ≤ |t| ^ 3 := by
    rw [map_pow]; exact pow_le_pow_left₀ (by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by linarith)) ht_ge_c 3
  have hpow4 : ofReal T ((c / 2) ^ 4) ≤ t ^ 4 := by
    have h1 : (ofReal T (c / 2)) ^ 4 ≤ |t| ^ 4 :=
      pow_le_pow_left₀ (by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by linarith)) ht_ge_c 4
    have h4eq : |t| ^ 4 = t ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    rw [map_pow, ← h4eq]; exact h1
  have ht4_eq : t ^ 4 = t ^ 2 * t ^ 2 := by ring
  have hterm2 : |α2 * t ^ 2| ≤ t ^ 4 / 6 := by
    rw [abs_mul, abs_pow, sq_abs]
    have h1 : |α2| ≤ t ^ 2 / 6 := by
      have : ofReal T ((c / 2) ^ 2 / 6) = ofReal T ((c / 2) ^ 2) / 6 := by rw [map_div₀, map_ofNat]
      linarith
    nlinarith only [h1, sq_nonneg t, ht4_eq]
  have hterm1 : |α1 * t| ≤ t ^ 4 / 6 := by
    rw [abs_mul]
    have h1 : |α1| ≤ |t| ^ 3 / 6 := by
      have : ofReal T ((c / 2) ^ 3 / 6) = ofReal T ((c / 2) ^ 3) / 6 := by rw [map_div₀, map_ofNat]
      linarith
    have h4 : |t| ^ 3 * |t| = t ^ 4 := by
      calc |t| ^ 3 * |t| = (|t| ^ 2) ^ 2 := by ring
        _ = (t ^ 2) ^ 2 := by rw [sq_abs]
        _ = t ^ 4 := by ring
    nlinarith only [h1, abs_nonneg t, h4]
  have hterm0 : |α0| ≤ t ^ 4 / 6 := by
    have : ofReal T ((c / 2) ^ 4 / 6) = ofReal T ((c / 2) ^ 4) / 6 := by rw [map_div₀, map_ofNat]
    linarith
  have hQ_ge : (1 / 2 : T.carrier) * C4 * t ^ 4 ≤ E_A.dualQuartic w := by
    rw [hshift]
    have hbr : (1 / 2 : T.carrier) * t ^ 4 ≤ t ^ 4 + α2 * t ^ 2 + α1 * t + α0 := by
      have h2 := neg_abs_le (α2 * t ^ 2)
      have h1 := neg_abs_le (α1 * t)
      have h0 := neg_abs_le α0
      linarith
    nlinarith only [hC4_pos, hbr]
  -- Lower bound `t^4 / (1 + w^2)^2 ≥ c^4 / 64`
  have hrat : ofReal T (c ^ 4 / 64) * (1 + w ^ 2) ^ 2 ≤ t ^ 4 := by
    have h1 : ofReal T (c ^ 4 / 64) = (ofReal T c) ^ 4 / 64 := by
      rw [map_div₀, map_pow, map_ofNat]
    rw [h1]
    have hc1T : ofReal T c ≤ 1 := by
      rw [← map_one (ofReal T)]; exact (ofReal_le_iff T).mpr hc_le1
    have hc0T : 0 ≤ ofReal T c := by
      rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hc_pos.le
    have ht4_w : (|w| / 2) ^ 4 ≤ t ^ 4 := by
      have : t ^ 4 = |t| ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      rw [this]; exact pow_le_pow_left₀ (by positivity) ht_ge_half 4
    have hw4_eq : |w| ^ 4 = w ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    by_cases hw1 : |w| ≤ 1
    · have hw2_le : w ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith only [hw1, abs_nonneg w]
      have hden : (1 + w ^ 2) ^ 2 ≤ 4 := by nlinarith only [hw2_le, sq_nonneg w]
      have hc4_le : (ofReal T c) ^ 4 ≤ w ^ 4 := by
        rw [← hw4_eq]; exact pow_le_pow_left₀ hc0T hw_ge 4
      have ht4_ge : w ^ 4 / 16 ≤ t ^ 4 := by
        have : (|w| / 2) ^ 4 = w ^ 4 / 16 := by rw [div_pow, hw4_eq]; norm_num
        linarith
      have hstep : (ofReal T c) ^ 4 / 64 * (1 + w ^ 2) ^ 2 ≤ (ofReal T c) ^ 4 / 16 := by
        nlinarith only [hden, pow_nonneg hc0T 4]
      linarith
    · push Not at hw1
      have hw2_ge : 1 ≤ w ^ 2 := by
        rw [← sq_abs]; nlinarith only [hw1]
      have hden : (1 + w ^ 2) ^ 2 ≤ 4 * w ^ 4 := by
        nlinarith only [hw2_ge, sq_nonneg (w ^ 2 - 1)]
      have hc4_le1 : (ofReal T c) ^ 4 ≤ 1 := by
        calc (ofReal T c) ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ hc0T hc1T 4
          _ = 1 := one_pow 4
      have ht4_ge : w ^ 4 / 16 ≤ t ^ 4 := by
        have : (|w| / 2) ^ 4 = w ^ 4 / 16 := by rw [div_pow, hw4_eq]; norm_num
        linarith
      have hstep : (ofReal T c) ^ 4 / 64 * (1 + w ^ 2) ^ 2 ≤ 1 / 64 * (4 * w ^ 4) := by
        have hnn1 : 0 ≤ (1 + w ^ 2) ^ 2 := sq_nonneg _
        have hnn2 : 0 ≤ (ofReal T c) ^ 4 := pow_nonneg hc0T 4
        nlinarith only [hc4_le1, hden, hnn1, hnn2]
      linarith
  have hsB_lt := IsLittleO.lt_mul_of_pos hsB_littleO_C4 hsB_nonneg hC4_pos (by positivity : (0 : ℝ) < c ^ 4 / 256)
  have h1w2_pos : (0 : T.carrier) < (1 + w ^ 2) ^ 2 := by positivity
  have h256 : ofReal T (c ^ 4 / 64) = 4 * ofReal T (c ^ 4 / 256) := by
    have : (c ^ 4 / 64 : ℝ) = 4 * (c ^ 4 / 256) := by ring
    rw [this, map_mul, map_ofNat]
  have hcontra : 2 * sB * (1 + w ^ 2) ^ 2 < (1 / 2 : T.carrier) * C4 * t ^ 4 := by
    have hstep1 : 2 * sB * (1 + w ^ 2) ^ 2 <
        2 * (ofReal T (c ^ 4 / 256) * C4) * (1 + w ^ 2) ^ 2 := by
      nlinarith only [hsB_lt, h1w2_pos]
    have hstep2 : 2 * (ofReal T (c ^ 4 / 256) * C4) * (1 + w ^ 2) ^ 2 =
        (1 / 2 : T.carrier) * C4 * (ofReal T (c ^ 4 / 64) * (1 + w ^ 2) ^ 2) := by
      rw [h256]; ring
    have hstep3 : (1 / 2 : T.carrier) * C4 * (ofReal T (c ^ 4 / 64) * (1 + w ^ 2) ^ 2) ≤
        (1 / 2 : T.carrier) * C4 * t ^ 4 := by
      nlinarith only [hC4_pos, hrat]
    linarith
  linarith

/-! ### Part 3: Separating-Line Boost Pullback & Pushforward (`(eq:bpull)`, `(eq:fpush)`) -/

private lemma boost_sep_pullback_real (e₁ e₂ : ShapeEllipse) (ρ : ℝ)
    (h1B : e₁.toSet ⊆ unitDisk2D) (h2B : e₂.toSet ⊆ unitDisk2D) (hρ : 0 < ρ)
    (u' : ℝ × ℝ) (hu' : u'.1 ^ 2 + u'.2 ^ 2 = 1)
    (hsep : (EllipseOrders.Proofs.DualQuartic.boostShapeEllipse e₂ ρ h2B hρ).supportFn u' <
            (EllipseOrders.Proofs.DualQuartic.boostShapeEllipse e₁ ρ h1B hρ).supportFn u') :
    let e₂' := EllipseOrders.Proofs.DualQuartic.boostShapeEllipse e₂ ρ h2B hρ
    let α := (ρ⁻¹ + ρ) / 2
    let β := (ρ⁻¹ - ρ) / 2
    let k := e₂'.supportFn u'
    let n := (u'.1, α * u'.2 + β * k)
    let r := Real.sqrt (n.1 ^ 2 + n.2 ^ 2)
    0 < r ∧ e₂.supportFn (n.1 / r, n.2 / r) < e₁.supportFn (n.1 / r, n.2 / r) := by
  set e₁' := EllipseOrders.Proofs.DualQuartic.boostShapeEllipse e₁ ρ h1B hρ
  set e₂' := EllipseOrders.Proofs.DualQuartic.boostShapeEllipse e₂ ρ h2B hρ
  set α := (ρ⁻¹ + ρ) / 2
  set β := (ρ⁻¹ - ρ) / 2
  set k := e₂'.supportFn u'
  set n := (u'.1, α * u'.2 + β * k)
  have h1set := EllipseOrders.Proofs.DualQuartic.boostShapeEllipse_toSet e₁ ρ h1B hρ
  have h2set := EllipseOrders.Proofs.DualQuartic.boostShapeEllipse_toSet e₂ ρ h2B hρ
  have hu'ne : u'.1 ^ 2 + u'.2 ^ 2 ≠ 0 := by rw [hu']; norm_num
  obtain ⟨p₁', hp₁'_mem, hp₁'_dot⟩ := e₁'.exists_support_point hu'ne
  rw [h1set] at hp₁'_mem
  rcases hp₁'_mem with ⟨p₁, hp₁_mem, rfl⟩
  have hden_pos : ∀ p : ℝ × ℝ, p ∈ unitDisk2D → 0 < α - β * p.2 := fun p hp => by
    have hp2 : -1 ≤ p.2 ∧ p.2 ≤ 1 := by
      have : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp
      constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg (p.2 + 1), sq_nonneg (p.2 - 1)]
    have hρinv : 0 < ρ⁻¹ := inv_pos.mpr hρ
    have hid : α - β * p.2 = (ρ⁻¹ * (1 - p.2) + ρ * (1 + p.2)) / 2 := by dsimp [α, β]; ring
    rw [hid]
    by_cases h1 : p.2 = 1
    · rw [h1]; linarith
    · have : 0 < 1 - p.2 := lt_of_le_of_ne (by linarith) (by intro h; apply h1; linarith)
      nlinarith
  have hid_dot : ∀ p : ℝ × ℝ, p ∈ unitDisk2D →
      n.1 * p.1 + n.2 * p.2 - (α * k + β * u'.2) =
        (α - β * p.2) * (u'.1 * (boostPoint ρ p).1 + u'.2 * (boostPoint ρ p).2 - k) := fun p hp => by
    have hd : (ρ⁻¹ + ρ) / 2 - (ρ⁻¹ - ρ) / 2 * p.2 ≠ 0 := (hden_pos p hp).ne'
    have h1 : (boostPoint ρ p).1 = p.1 / ((ρ⁻¹ + ρ) / 2 - (ρ⁻¹ - ρ) / 2 * p.2) := rfl
    have h2 : (boostPoint ρ p).2 = (((ρ⁻¹ + ρ) / 2) * p.2 - (ρ⁻¹ - ρ) / 2) / ((ρ⁻¹ + ρ) / 2 - (ρ⁻¹ - ρ) / 2 * p.2) := rfl
    rw [h1, h2]
    dsimp only [n, α, β]
    set D := (ρ⁻¹ + ρ) / 2 - (ρ⁻¹ - ρ) / 2 * p.2
    have hD : D ≠ 0 := hd
    change u'.1 * p.1 + ((ρ⁻¹ + ρ) / 2 * u'.2 + (ρ⁻¹ - ρ) / 2 * k) * p.2 -
        ((ρ⁻¹ + ρ) / 2 * k + (ρ⁻¹ - ρ) / 2 * u'.2) =
      D * (u'.1 * (p.1 / D) + u'.2 * (((ρ⁻¹ + ρ) / 2 * p.2 - (ρ⁻¹ - ρ) / 2) / D) - k)
    field_simp [hD]; dsimp only [D]; field_simp [hρ.ne']; ring
  have h2le : ∀ p : ℝ × ℝ, p ∈ e₂.toSet → n.1 * p.1 + n.2 * p.2 ≤ α * k + β * u'.2 := fun p hp => by
    have hp' : boostPoint ρ p ∈ e₂'.toSet := by rw [h2set]; exact ⟨p, hp, rfl⟩
    have hdot := e₂'.dot_le_supportFn hp' u'
    have hd := hden_pos p (h2B hp)
    have hid := hid_dot p (h2B hp)
    nlinarith
  have h1gt : α * k + β * u'.2 < n.1 * p₁.1 + n.2 * p₁.2 := by
    have hd := hden_pos p₁ (h1B hp₁_mem)
    have hid := hid_dot p₁ (h1B hp₁_mem)
    nlinarith
  have hn_ne : n.1 ^ 2 + n.2 ^ 2 ≠ 0 := by
    intro h0
    have hn1 : n.1 = 0 := by nlinarith [sq_nonneg n.1, sq_nonneg n.2]
    have hn2 : n.2 = 0 := by nlinarith [sq_nonneg n.1, sq_nonneg n.2]
    have hc := h2le (e₂.cx, e₂.cy) e₂.center_mem_toSet
    rw [hn1, hn2] at hc h1gt
    linarith
  have hr_pos : 0 < Real.sqrt (n.1 ^ 2 + n.2 ^ 2) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hn_ne))
  refine ⟨hr_pos, ?_⟩
  set r := Real.sqrt (n.1 ^ 2 + n.2 ^ 2)
  have hunit_ne : (n.1 / r) ^ 2 + (n.2 / r) ^ 2 ≠ 0 := by
    have hsq : r ^ 2 = n.1 ^ 2 + n.2 ^ 2 := Real.sq_sqrt (by positivity)
    have : (n.1 / r) ^ 2 + (n.2 / r) ^ 2 = 1 := by
      field_simp [hr_pos.ne']; linarith
    rw [this]; norm_num
  obtain ⟨q₂, hq₂_mem, hq₂_dot⟩ := e₂.exists_support_point (u := (n.1 / r, n.2 / r)) hunit_ne
  have hq₂_le : e₂.supportFn (n.1 / r, n.2 / r) ≤ (α * k + β * u'.2) / r := by
    rw [← hq₂_dot, le_div_iff₀ hr_pos]
    have hmul : (n.1 / r * q₂.1 + n.2 / r * q₂.2) * r = n.1 * q₂.1 + n.2 * q₂.2 := by
      field_simp [hr_pos.ne']
    rw [hmul]; exact h2le q₂ hq₂_mem
  have hp₁_gt : (α * k + β * u'.2) / r < e₁.supportFn (n.1 / r, n.2 / r) := by
    have hdot := e₁.dot_le_supportFn hp₁_mem (n.1 / r, n.2 / r)
    have hmul : (n.1 / r * p₁.1 + n.2 / r * p₁.2) * r = n.1 * p₁.1 + n.2 * p₁.2 := by
      field_simp [hr_pos.ne']
    rw [div_lt_iff₀ hr_pos]
    nlinarith
  linarith

/-- Separating-line boost pullback over every `T : UltraTree` (`(eq:bpull)`). -/
theorem boost_sep_pullback : (T : UltraTree) → ∀ (e₁ e₂ : ShapeEllipseU T) (ρ : T.carrier)
    (h1B : e₁.toSet ⊆ unitDisk2DU T) (h2B : e₂.toSet ⊆ unitDisk2DU T) (hρ : 0 < ρ)
    (u' : T.carrier × T.carrier), u'.1 ^ 2 + u'.2 ^ 2 = 1 →
    (boostShapeEllipseU e₂ ρ h2B hρ).supportFn u' <
      (boostShapeEllipseU e₁ ρ h1B hρ).supportFn u' →
    let e₂' := boostShapeEllipseU e₂ ρ h2B hρ
    let α := (ρ⁻¹ + ρ) / 2
    let β := (ρ⁻¹ - ρ) / 2
    let k := e₂'.supportFn u'
    let n := (u'.1, α * u'.2 + β * k)
    let r := sqrtU T (n.1 ^ 2 + n.2 ^ 2)
    0 < r ∧ e₂.supportFn (n.1 / r, n.2 / r) < e₁.supportFn (n.1 / r, n.2 / r)
  | .real, e₁, e₂, ρ, h1B, h2B, hρ, u', hu', hsep =>
      boost_sep_pullback_real e₁.toRealEllipse e₂.toRealEllipse ρ h1B h2B hρ u' hu' hsep
  | .ultra F U, e₁, e₂, ρ, h1B, h2B, hρ, u', hu', hsep => by
      obtain ⟨s₁, rfl⟩ := exists_mkEllipseU e₁
      obtain ⟨s₂, rfl⟩ := exists_mkEllipseU e₂
      obtain ⟨fρ, rfl⟩ := exists_mkU ρ
      rcases u' with ⟨u1, u2⟩
      obtain ⟨fu1, rfl⟩ := exists_mkU u1
      obtain ⟨fu2, rfl⟩ := exists_mkU u2
      obtain ⟨s₁', hs₁', hev₁⟩ := boostShapeEllipseU_eq_mkEllipseU s₁ fρ h1B hρ
      obtain ⟨s₂', hs₂', hev₂⟩ := boostShapeEllipseU_eq_mkEllipseU s₂ fρ h2B hρ
      have hu'_ev : ∀ᶠ n in (U : Filter ℕ), (fu1 n) ^ 2 + (fu2 n) ^ 2 = 1 := by
        simpa only [mkU_pow, mkU_add, mkU_one, mkU_eq_iff] using hu'
      rw [hs₁', hs₂'] at hsep
      have hsep_ev : ∀ᶠ n in (U : Filter ℕ),
          (s₂' n).supportFn (fu1 n, fu2 n) < (s₁' n).supportFn (fu1 n, fu2 n) := by
        simpa only [supportFn_mkEllipseU, mkU_lt_iff] using hsep
      have hall := (hev₁.and (hev₂.and (hu'_ev.and hsep_ev))).mono
        fun n ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, hu_n, hs_n⟩ => by
          rw [a3, b3] at hs_n
          have hres := boost_sep_pullback (F n) (s₁ n) (s₂ n) (fρ n) a1 b1 a2
            (fu1 n, fu2 n) hu_n hs_n
          rwa [← b3] at hres
      dsimp only
      rw [hs₂']
      simp only [supportFn_mkEllipseU, mkU_inv, mkU_ofNat, mkU_add, mkU_sub, mkU_div,
        mkU_mul, mkU_pow, sqrtU_ultra, mkU_zero, mkU_lt_iff]
      exact ⟨hall.mono fun _ h => h.1, hall.mono fun _ h => h.2⟩

/-- Exact stereographic coordinate identity `(eq:bpull)` for separating-line pullback. -/
lemma boost_bpull_stereo_eq {T : UltraTree} {ρ w k : T.carrier} (hρ : ρ ≠ 0) :
    let u' := uStereoU T w
    let α := (ρ⁻¹ + ρ) / 2
    let β := (ρ⁻¹ - ρ) / 2
    let n := (u'.1, α * u'.2 + β * k)
    ρ * (1 + w ^ 2) * n.1 = 2 * ρ * w ∧
    ρ * (1 + w ^ 2) * n.2 =
      1 - ρ ^ 2 * w ^ 2 - ((1 - ρ ^ 2) / 2) * (1 + w ^ 2) * (1 - k) := by
  have h1w : (1 + w ^ 2 : T.carrier) ≠ 0 := by positivity
  dsimp only [uStereoU]
  constructor <;> (field_simp [hρ, h1w]; try ring)

/-- Separating-line boost pushforward over every `T : UltraTree` (`(eq:fpush)`). -/
lemma boost_sep_pushforward (T : UltraTree) (e₁ e₂ : ShapeEllipseU T) (ρ : T.carrier)
    (h1B : e₁.toSet ⊆ unitDisk2DU T) (h2B : e₂.toSet ⊆ unitDisk2DU T) (hρ : 0 < ρ)
    (u : T.carrier × T.carrier) (hu : u.1 ^ 2 + u.2 ^ 2 = 1)
    (hsep : e₂.supportFn u < e₁.supportFn u) :
    let e₁' := boostShapeEllipseU e₁ ρ h1B hρ
    let e₂' := boostShapeEllipseU e₂ ρ h2B hρ
    let α := (ρ⁻¹ + ρ) / 2
    let β := (ρ⁻¹ - ρ) / 2
    let k₀ := e₂.supportFn u
    let n := (u.1, α * u.2 - β * k₀)
    let r := sqrtU T (n.1 ^ 2 + n.2 ^ 2)
    0 < r ∧ e₂'.supportFn (n.1 / r, n.2 / r) < e₁'.supportFn (n.1 / r, n.2 / r) := by
  have h1B' := boostShapeEllipseU_subset_unitDisk T e₁ ρ h1B hρ
  have h2B' := boostShapeEllipseU_subset_unitDisk T e₂ ρ h2B hρ
  have hρinv : 0 < ρ⁻¹ := inv_pos.mpr hρ
  -- `boostShapeEllipseU (boostShapeEllipseU e ρ) ρ⁻¹ = e` via supportFn / dualQuartic or directly from `ℝ`
  have hinv_eq : ∀ (T' : UltraTree) (e : ShapeEllipseU T') (r : T'.carrier)
      (heB : e.toSet ⊆ unitDisk2DU T') (hr : 0 < r),
      boostShapeEllipseU (boostShapeEllipseU e r heB hr) r⁻¹
        (boostShapeEllipseU_subset_unitDisk T' e r heB hr) (inv_pos.mpr hr) = e := by
    intro T'
    induction T' with
    | real =>
      intro e r heB hr
      let rR : ℝ := r
      have hrR : 0 < rR := hr
      have hsub0 : e.toRealEllipse.toSet ⊆ unitDisk2D := heB
      have hsub1 : (EllipseOrders.Proofs.DualQuartic.boostShapeEllipse e.toRealEllipse rR hsub0 hrR).toSet ⊆ unitDisk2D :=
        boostShapeEllipseU_subset_unitDisk .real e r heB hr
      have hset : (boostShapeEllipseU (boostShapeEllipseU e r heB hr) r⁻¹
          (boostShapeEllipseU_subset_unitDisk .real e r heB hr) (inv_pos.mpr hr)).toSet = e.toSet := by
        change (EllipseOrders.Proofs.DualQuartic.boostShapeEllipse
            (EllipseOrders.Proofs.DualQuartic.boostShapeEllipse e.toRealEllipse rR hsub0 hrR) rR⁻¹
            hsub1 (inv_pos.mpr hrR)).toSet = e.toRealEllipse.toSet
        rw [EllipseOrders.Proofs.DualQuartic.boostShapeEllipse_toSet,
          EllipseOrders.Proofs.DualQuartic.boostShapeEllipse_toSet]
        ext p
        constructor
        · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
          rwa [EllipseOrders.Proofs.DualQuartic.boostPoint_inv_cancel hrR (hsub0 hq)]
        · intro hp
          exact ⟨boostPoint rR p, ⟨p, hp, rfl⟩, EllipseOrders.Proofs.DualQuartic.boostPoint_inv_cancel hrR (hsub0 hp)⟩
      set e' := boostShapeEllipseU (boostShapeEllipseU e r heB hr) r⁻¹
        (boostShapeEllipseU_subset_unitDisk .real e r heB hr) (inv_pos.mpr hr)
      have hsf : ∀ v : ℝ × ℝ, e'.toRealEllipse.supportFn v = e.toRealEllipse.supportFn v := fun v =>
        le_antisymm ((subset_iff_supportFn_le .real e' e).mp (le_of_eq hset) v)
          ((subset_iff_supportFn_le .real e e').mp (le_of_eq hset.symm) v)
      have hcx : e'.cx = e.cx := by
        have h1 := hsf (1, 0); have h2 := hsf (-1, 0)
        simp only [ShapeEllipse.supportFn, ShapeEllipse.halfWidth] at h1 h2
        norm_num at h1 h2; change e'.toRealEllipse.cx = e.toRealEllipse.cx; linarith
      have hcy : e'.cy = e.cy := by
        have h1 := hsf (0, 1); have h2 := hsf (0, -1)
        simp only [ShapeEllipse.supportFn, ShapeEllipse.halfWidth] at h1 h2
        norm_num at h1 h2; change e'.toRealEllipse.cy = e.toRealEllipse.cy; linarith
      have hq : ∀ v : ℝ × ℝ,
          e'.toRealEllipse.s11 * v.1 ^ 2 + 2 * e'.toRealEllipse.s12 * v.1 * v.2 + e'.toRealEllipse.s22 * v.2 ^ 2 =
          e.toRealEllipse.s11 * v.1 ^ 2 + 2 * e.toRealEllipse.s12 * v.1 * v.2 + e.toRealEllipse.s22 * v.2 ^ 2 := fun v => by
        have h1 := hsf v
        have hcx' : e'.toRealEllipse.cx = e.toRealEllipse.cx := hcx
        have hcy' : e'.toRealEllipse.cy = e.toRealEllipse.cy := hcy
        simp only [ShapeEllipse.supportFn, hcx', hcy'] at h1
        have hw : e'.toRealEllipse.halfWidth v = e.toRealEllipse.halfWidth v := by linarith
        have := congrArg (· ^ 2) hw
        rwa [e'.toRealEllipse.halfWidth_sq v, e.toRealEllipse.halfWidth_sq v] at this
      have hs11 : e'.s11 = e.s11 := by
        have h := hq (1, 0); change e'.toRealEllipse.s11 = e.toRealEllipse.s11; linarith
      have hs22 : e'.s22 = e.s22 := by
        have h := hq (0, 1); change e'.toRealEllipse.s22 = e.toRealEllipse.s22; linarith
      have hs12 : e'.s12 = e.s12 := by
        have h := hq (1, 1)
        have h11 : e'.toRealEllipse.s11 = e.toRealEllipse.s11 := hs11
        have h22 : e'.toRealEllipse.s22 = e.toRealEllipse.s22 := hs22
        change e'.toRealEllipse.s12 = e.toRealEllipse.s12; linarith
      apply ShapeEllipseU.ext <;> assumption
    | ultra F U ih =>
      intro e r heB hr
      obtain ⟨s, rfl⟩ := exists_mkEllipseU e
      obtain ⟨fr, rfl⟩ := exists_mkU r
      obtain ⟨s', hs', hev'⟩ := boostShapeEllipseU_eq_mkEllipseU s fr heB hr
      have hinv_fr : (mkU (U := U) fr)⁻¹ = mkU (fun n => (fr n)⁻¹) := by rw [mkU_inv]
      have hs'_sub : (mkEllipseU (U := U) s').toSet ⊆ unitDisk2DU (.ultra F U) := by
        rw [← hs']; exact boostShapeEllipseU_subset_unitDisk _ _ _ heB hr
      have hpos_inv : 0 < mkU (U := U) (fun n => (fr n)⁻¹) := by
        rw [← hinv_fr]; exact inv_pos.mpr hr
      have hgoal : boostShapeEllipseU (mkEllipseU (U := U) s') (mkU (fun n => (fr n)⁻¹))
          hs'_sub hpos_inv = mkEllipseU s := by
        obtain ⟨s'', hs'', hev''⟩ := boostShapeEllipseU_eq_mkEllipseU s' (fun n => (fr n)⁻¹)
          hs'_sub hpos_inv
        rw [hs'']
        have heq_ev : ∀ᶠ n in (U : Filter ℕ), s'' n = s n :=
          (hev'.and hev'').mono fun n ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ => by
            rw [b3]; simp only [a3]; exact ih n (s n) (fr n) a1 a2
        apply ShapeEllipseU.ext <;>
          (simp only [mkEllipseU, mkU_eq_iff]; exact heq_ev.mono fun n hn => by rw [hn])
      have harg_eq : boostShapeEllipseU (boostShapeEllipseU (mkEllipseU (U := U) s) (mkU fr) heB hr)
          (mkU fr)⁻¹ (boostShapeEllipseU_subset_unitDisk _ _ _ heB hr) (inv_pos.mpr hr) =
          boostShapeEllipseU (mkEllipseU (U := U) s') (mkU (fun n => (fr n)⁻¹)) hs'_sub hpos_inv := by
        congr 1
      rw [harg_eq, hgoal]
  have hpull := boost_sep_pullback T
    (boostShapeEllipseU e₁ ρ h1B hρ) (boostShapeEllipseU e₂ ρ h2B hρ) ρ⁻¹ h1B' h2B' hρinv u hu
  rw [hinv_eq T e₁ ρ h1B hρ, hinv_eq T e₂ ρ h2B hρ] at hpull
  have hres := hpull hsep
  have hα : (ρ⁻¹⁻¹ + ρ⁻¹) / 2 = (ρ⁻¹ + ρ) / 2 := by rw [inv_inv]; ring
  have hβ : (ρ⁻¹⁻¹ - ρ⁻¹) / 2 = -((ρ⁻¹ - ρ) / 2) := by rw [inv_inv]; ring
  dsimp only at hres ⊢
  rw [hα, hβ] at hres
  have hsign : (ρ⁻¹ + ρ) / 2 * u.2 + -((ρ⁻¹ - ρ) / 2) * e₂.supportFn u =
      (ρ⁻¹ + ρ) / 2 * u.2 - (ρ⁻¹ - ρ) / 2 * e₂.supportFn u := by ring
  rwa [hsign] at hres

/-- Exact stereographic coordinate identity `(eq:fpush)` for separating-line pushforward. -/
lemma boost_fpush_stereo_eq {T : UltraTree} {ρ w eps' : T.carrier} (hρ : ρ ≠ 0) :
    let u := uStereoU T w
    let α := (ρ⁻¹ + ρ) / 2
    let β := (ρ⁻¹ - ρ) / 2
    let n := (u.1, α * u.2 - β * (1 - eps'))
    ρ⁻¹ * (1 + w ^ 2) * n.1 = 2 * ρ⁻¹ * w ∧
    ρ⁻¹ * (1 + w ^ 2) * n.2 =
      1 - ρ⁻¹ ^ 2 * w ^ 2 + ((ρ⁻¹ ^ 2 - 1) / 2) * (1 + w ^ 2) * eps' := by
  have h1w : (1 + w ^ 2 : T.carrier) ≠ 0 := by positivity
  dsimp only [uStereoU]
  constructor <;> (field_simp [hρ, h1w]; try ring)

/-! ### Part 4: Exact 4th-Order Derivative Bound & 4th-Order Taylor Theorems -/

set_option maxHeartbeats 800000 in
/-- Pure algebraic parameter-difference bounds for Case-I ellipses `e₁ ⊆ e₂ ⊆ B²_T`
with `e₁.nearDisk η`, `e₂.nearDisk η` (`η ≤ 1/100`) and `Δ_e = supportMaxDiff e₁ e₂`. -/
lemma nearDisk_deriv4_le_scale {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (η : T.carrier)
    (_hη0 : 0 ≤ η) (hη : η ≤ (1 / 100 : T.carrier))
    (h12 : e₁.toSet ⊆ e₂.toSet) (h2B : e₂.toSet ⊆ unitDisk2DU T)
    (hn1 : e₁.nearDisk η) (hn2 : e₂.nearDisk η) :
    ∀ θ : T.carrier,
      |e₂.supportDeriv2 θ - e₁.supportDeriv2 θ| ≤ 15 * supportMaxDiff e₁ e₂ ∧
      |e₂.supportDeriv4 θ - e₁.supportDeriv4 θ| ≤ 120 * supportMaxDiff e₁ e₂ := by
  set Δ := supportMaxDiff e₁ e₂
  have hΔ0 : 0 ≤ Δ := supportMaxDiff_nonneg h12
  have h1B : e₁.toSet ⊆ unitDisk2DU T := h12.trans h2B
  -- Helper: `1 - η ≤ e.halfWidth u ≤ 1` for unit `u`
  have hw_bnd : ∀ (e : ShapeEllipseU T), e.toSet ⊆ unitDisk2DU T → e.nearDisk η →
      ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
        1 - η ≤ e.halfWidth u ∧ e.halfWidth u ≤ 1 := fun e heB hne u hu => by
    have hneg : (-u.1) ^ 2 + (-u.2) ^ 2 = 1 := by linarith
    obtain ⟨θ1, hc1, hs1⟩ := exists_cosU_sinU T u hu
    obtain ⟨θ2, hc2, hs2⟩ := exists_cosU_sinU T (-u.1, -u.2) hneg
    have hlo1 : 1 - η ≤ e.supportFn u := by
      have := (abs_le.mp (hne θ1)).1
      have heq : e.supportFn u = e.supportTheta θ1 := by rw [supportTheta, hc1, hs1]
      linarith
    have hlo2 : 1 - η ≤ e.supportFn (-u.1, -u.2) := by
      have := (abs_le.mp (hne θ2)).1
      have heq : e.supportFn (-u.1, -u.2) = e.supportTheta θ2 := by rw [supportTheta, hc2, hs2]
      linarith
    have hhi1 : e.supportFn u ≤ 1 := by
      have hle := (subset_iff_supportFn_le T e (unitDisk T)).mp (by rwa [unitDisk_toSet]) u
      have hu1 : (unitDisk T).supportFn u = 1 := by
        simp [unitDisk, supportFn, halfWidth, quadForm, hu, sqrtU_one]
      linarith
    have hhi2 : e.supportFn (-u.1, -u.2) ≤ 1 := by
      have hle := (subset_iff_supportFn_le T e (unitDisk T)).mp (by rwa [unitDisk_toSet]) (-u.1, -u.2)
      have hu2 : (unitDisk T).supportFn (-u.1, -u.2) = 1 := by
        simp [unitDisk, supportFn, halfWidth, quadForm, hu, sqrtU_one]
      linarith
    have hsum : e.supportFn u + e.supportFn (-u.1, -u.2) = 2 * e.halfWidth u := by
      have hqn : e.quadForm (-u.1, -u.2) = e.quadForm u := by simp [quadForm]
      simp only [supportFn, halfWidth, hqn]; ring
    constructor <;> linarith
  have hdw_bnd : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
      0 ≤ e₂.halfWidth u - e₁.halfWidth u ∧ e₂.halfWidth u - e₁.halfWidth u ≤ Δ := fun u hu => by
    have hneg : (-u.1) ^ 2 + (-u.2) ^ 2 = 1 := by linarith
    have hsum1 : e₁.supportFn u + e₁.supportFn (-u.1, -u.2) = 2 * e₁.halfWidth u := by
      have hqn : e₁.quadForm (-u.1, -u.2) = e₁.quadForm u := by simp [quadForm]
      simp only [supportFn, halfWidth, hqn]; ring
    have hsum2 : e₂.supportFn u + e₂.supportFn (-u.1, -u.2) = 2 * e₂.halfWidth u := by
      have hqn : e₂.quadForm (-u.1, -u.2) = e₂.quadForm u := by simp [quadForm]
      simp only [supportFn, halfWidth, hqn]; ring
    have h0a := (subset_iff_supportFn_le T e₁ e₂).mp h12 u
    have h0b := (subset_iff_supportFn_le T e₁ e₂).mp h12 (-u.1, -u.2)
    have h1a := le_supportMaxDiff_unit e₁ e₂ hu
    have h1b := le_supportMaxDiff_unit e₁ e₂ (u := (-u.1, -u.2)) hneg
    constructor <;> linarith
  have hdq_bnd : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
      0 ≤ e₂.quadForm u - e₁.quadForm u ∧ e₂.quadForm u - e₁.quadForm u ≤ 2 * Δ := fun u hu => by
    have hw1 := hw_bnd e₁ h1B hn1 u hu
    have hw2 := hw_bnd e₂ h2B hn2 u hu
    have hdw := hdw_bnd u hu
    have hsq1 := e₁.halfWidth_sq u
    have hsq2 := e₂.halfWidth_sq u
    have hfac : e₂.quadForm u - e₁.quadForm u =
        (e₂.halfWidth u - e₁.halfWidth u) * (e₂.halfWidth u + e₁.halfWidth u) := by
      nlinarith only [hsq1, hsq2]
    rw [hfac]
    constructor <;> nlinarith only [hw1.1, hw1.2, hw2.1, hw2.2, hdw.1, hdw.2, hη]
  -- Parameter bounds for `s11, s22, s12`
  have hq_range : ∀ (e : ShapeEllipseU T), e.toSet ⊆ unitDisk2DU T → e.nearDisk η →
      (98 / 100 : T.carrier) ≤ e.s11 ∧ e.s11 ≤ 1 ∧
      (98 / 100 : T.carrier) ≤ e.s22 ∧ e.s22 ≤ 1 ∧
      |e.s12| ≤ (2 / 100 : T.carrier) ∧
      (95 / 100 : T.carrier) ≤ e.det ∧ e.det ≤ 1 := fun e heB hne => by
    have h10 := hw_bnd e heB hne (1, 0) (by norm_num)
    have h01 := hw_bnd e heB hne (0, 1) (by norm_num)
    have hs11_eq : e.s11 = (e.halfWidth (1, 0)) ^ 2 := by rw [e.halfWidth_sq]; simp [quadForm]
    have hs22_eq : e.s22 = (e.halfWidth (0, 1)) ^ 2 := by rw [e.halfWidth_sq]; simp [quadForm]
    have hs11_lo : (98 / 100 : T.carrier) ≤ e.s11 := by nlinarith only [hs11_eq, h10.1, hη]
    have hs11_hi : e.s11 ≤ 1 := by nlinarith only [hs11_eq, h10.1, h10.2, hη]
    have hs22_lo : (98 / 100 : T.carrier) ≤ e.s22 := by nlinarith only [hs22_eq, h01.1, hη]
    have hs22_hi : e.s22 ≤ 1 := by nlinarith only [hs22_eq, h01.1, h01.2, hη]
    set s2 := sqrtU T (1 / 2 : T.carrier)
    have hs2_sq : s2 ^ 2 = (1 / 2 : T.carrier) := sqrtU_sq T (by norm_num)
    have hp := hw_bnd e heB hne (s2, s2) (by nlinarith only [hs2_sq])
    have hm := hw_bnd e heB hne (s2, -s2) (by nlinarith only [hs2_sq])
    have hqp : e.quadForm (s2, s2) = (e.s11 + e.s22) / 2 + e.s12 := by
      simp only [quadForm]
      have h2 : 2 * e.s12 * s2 * s2 = 2 * e.s12 * s2 ^ 2 := by ring
      rw [h2, hs2_sq]; ring
    have hqm : e.quadForm (s2, -s2) = (e.s11 + e.s22) / 2 - e.s12 := by
      simp only [quadForm]
      have h2 : 2 * e.s12 * s2 * -s2 = -(2 * e.s12 * s2 ^ 2) := by ring
      have h3 : (-s2) ^ 2 = s2 ^ 2 := by ring
      rw [h2, h3, hs2_sq]; ring
    have hqp_sq := e.halfWidth_sq (s2, s2)
    have hqm_sq := e.halfWidth_sq (s2, -s2)
    have hqp_hi : e.quadForm (s2, s2) ≤ 1 := by nlinarith only [hqp_sq, hp.1, hp.2, hη]
    have hqm_hi : e.quadForm (s2, -s2) ≤ 1 := by nlinarith only [hqm_sq, hm.1, hm.2, hη]
    have hs12_abs : |e.s12| ≤ (2 / 100 : T.carrier) := by
      rw [abs_le]; constructor <;> linarith only [hqp, hqm, hqp_hi, hqm_hi, hs11_lo, hs22_lo]
    have hs12_sq : e.s12 ^ 2 ≤ (4 / 10000 : T.carrier) := by
      have := abs_le.mp hs12_abs; nlinarith only [this.1, this.2]
    have hdet_eq : e.det = e.s11 * e.s22 - e.s12 ^ 2 := rfl
    refine ⟨hs11_lo, hs11_hi, hs22_lo, hs22_hi, hs12_abs, ?_, ?_⟩
    · nlinarith only [hdet_eq, hs11_lo, hs22_lo, hs12_sq]
    · nlinarith only [hdet_eq, hs11_lo, hs11_hi, hs22_lo, hs22_hi, sq_nonneg e.s12]
  obtain ⟨hs11_1lo, hs11_1hi, hs22_1lo, hs22_1hi, hs12_1, hdet_1lo, hdet_1hi⟩ := hq_range e₁ h1B hn1
  obtain ⟨hs11_2lo, hs11_2hi, hs22_2lo, hs22_2hi, hs12_2, hdet_2lo, hdet_2hi⟩ := hq_range e₂ h2B hn2
  -- Parameter differences
  have hds11 : 0 ≤ e₂.s11 - e₁.s11 ∧ e₂.s11 - e₁.s11 ≤ 2 * Δ := by
    simpa [quadForm] using hdq_bnd (1, 0) (by norm_num)
  have hds22 : 0 ≤ e₂.s22 - e₁.s22 ∧ e₂.s22 - e₁.s22 ≤ 2 * Δ := by
    simpa [quadForm] using hdq_bnd (0, 1) (by norm_num)
  have hds12 : |e₂.s12 - e₁.s12| ≤ 2 * Δ := by
    set s2 := sqrtU T (1 / 2 : T.carrier)
    have hs2_sq : s2 ^ 2 = (1 / 2 : T.carrier) := sqrtU_sq T (by norm_num)
    have hp := hdq_bnd (s2, s2) (by nlinarith only [hs2_sq])
    have hm := hdq_bnd (s2, -s2) (by nlinarith only [hs2_sq])
    have hdiff_p : e₂.quadForm (s2, s2) - e₁.quadForm (s2, s2) =
        ((e₂.s11 - e₁.s11) + (e₂.s22 - e₁.s22)) / 2 + (e₂.s12 - e₁.s12) := by
      simp only [quadForm]
      have h1 : 2 * e₂.s12 * s2 * s2 = 2 * e₂.s12 * s2 ^ 2 := by ring
      have h2 : 2 * e₁.s12 * s2 * s2 = 2 * e₁.s12 * s2 ^ 2 := by ring
      rw [h1, h2, hs2_sq]; ring
    have hdiff_m : e₂.quadForm (s2, -s2) - e₁.quadForm (s2, -s2) =
        ((e₂.s11 - e₁.s11) + (e₂.s22 - e₁.s22)) / 2 - (e₂.s12 - e₁.s12) := by
      simp only [quadForm]
      have h1 : 2 * e₂.s12 * s2 * -s2 = -(2 * e₂.s12 * s2 ^ 2) := by ring
      have h2 : 2 * e₁.s12 * s2 * -s2 = -(2 * e₁.s12 * s2 ^ 2) := by ring
      have h3 : (-s2) ^ 2 = s2 ^ 2 := by ring
      rw [h1, h2, h3, hs2_sq]; ring
    rw [abs_le]; constructor <;> linarith only [hp.1, hp.2, hm.1, hm.2, hdiff_p, hdiff_m]
  have hddet : |e₂.det - e₁.det| ≤ 5 * Δ := by
    have hid : e₂.det - e₁.det =
        (e₂.s11 - e₁.s11) * e₂.s22 + e₁.s11 * (e₂.s22 - e₁.s22) -
          (e₂.s12 - e₁.s12) * (e₂.s12 + e₁.s12) := by unfold det; ring
    have h1 := abs_le.mp hs12_1
    have h2 := abs_le.mp hs12_2
    have h3 := abs_le.mp hds12
    rw [hid, abs_le]
    constructor <;> nlinarith only [hds11.1, hds11.2, hds22.1, hds22.2,
      hs11_1lo, hs11_1hi, hs22_2lo, hs22_2hi, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hΔ0]
  -- Now bound `|f''(θ)| ≤ 15 Δ` and `|f''''(θ)| ≤ 120 Δ` pointwise at every `θ`
  intro θ
  set c := cosU T θ
  set s := sinU T θ
  have hcs : c ^ 2 + s ^ 2 = 1 := cosU_sq_add_sinU_sq T θ
  have hcs_abs : |c * s| ≤ (1 / 2 : T.carrier) := by
    rw [abs_le]; constructor <;> nlinarith only [hcs, sq_nonneg (c - s), sq_nonneg (c + s)]
  have hc2s2_abs : |c ^ 2 - s ^ 2| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith only [hcs, sq_nonneg c, sq_nonneg s]
  set w1 := e₁.halfWidth (c, s)
  set w2 := e₂.halfWidth (c, s)
  set q1 := e₁.quadTheta θ
  set q2 := e₂.quadTheta θ
  set qp1 := e₁.quadThetaDeriv1 θ
  set qp2 := e₂.quadThetaDeriv1 θ
  set qpp1 := e₁.quadThetaDeriv2 θ
  set qpp2 := e₂.quadThetaDeriv2 θ
  have hw1_b := hw_bnd e₁ h1B hn1 (c, s) hcs
  have hw2_b := hw_bnd e₂ h2B hn2 (c, s) hcs
  have hw1_lo : (99 / 100 : T.carrier) ≤ w1 := by linarith only [hw1_b.1, hη]
  have hw2_lo : (99 / 100 : T.carrier) ≤ w2 := by linarith only [hw2_b.1, hη]
  have hw1_hi : w1 ≤ 1 := hw1_b.2
  have hw2_hi : w2 ≤ 1 := hw2_b.2
  have hdw := hdw_bnd (c, s) hcs
  have hdq := hdq_bnd (c, s) hcs
  have hq1_eq : q1 = w1 ^ 2 := (e₁.halfWidth_sq (c, s)).symm
  have hq2_eq : q2 = w2 ^ 2 := (e₂.halfWidth_sq (c, s)).symm
  have hq1_hi : q1 ≤ 1 := by nlinarith only [hq1_eq, hw1_lo, hw1_hi]
  have hq2_hi : q2 ≤ 1 := by nlinarith only [hq2_eq, hw2_lo, hw2_hi]
  -- `|f''(θ)| ≤ 15 Δ`
  have hf_abs : |e₂.supportTheta θ - e₁.supportTheta θ| ≤ Δ := by
    have h0 := (subset_iff_supportTheta_le T e₁ e₂).mp h12 θ
    have h1 := le_supportMaxDiff e₁ e₂ θ
    rw [abs_of_nonneg (by linarith)]; exact h1
  have hcurv_diff : |e₂.curvRadius θ - e₁.curvRadius θ| ≤ 10 * Δ := by
    have hw1_pos : 0 < w1 := by linarith
    have hw2_pos : 0 < w2 := by linarith
    have hden_pos : 0 < w1 ^ 3 * w2 ^ 3 := by positivity
    have hden_lo : (9 / 10 : T.carrier) ≤ w1 ^ 3 * w2 ^ 3 := by
      have h1_sq : (98 / 100 : T.carrier) ≤ w1 ^ 2 := by nlinarith only [hw1_lo, hw1_hi]
      have h1 : (97 / 100 : T.carrier) ≤ w1 ^ 3 := by nlinarith only [h1_sq, hw1_lo, hw1_hi]
      have h2_sq : (98 / 100 : T.carrier) ≤ w2 ^ 2 := by nlinarith only [hw2_lo, hw2_hi]
      have h2 : (97 / 100 : T.carrier) ≤ w2 ^ 3 := by nlinarith only [h2_sq, hw2_lo, hw2_hi]
      nlinarith only [h1, h2]
    have hnum_eq : e₂.curvRadius θ - e₁.curvRadius θ =
        ((e₂.det - e₁.det) * w1 ^ 3 - e₁.det * (w2 - w1) * (w2 ^ 2 + w2 * w1 + w1 ^ 2)) /
          (w1 ^ 3 * w2 ^ 3) := by
      have hw1_eq : e₁.halfWidth (cosU T θ, sinU T θ) = w1 := rfl
      have hw2_eq : e₂.halfWidth (cosU T θ, sinU T θ) = w2 := rfl
      unfold curvRadius; rw [hw1_eq, hw2_eq]; field_simp [hw1_pos.ne', hw2_pos.ne']; ring
    rw [hnum_eq, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have hdd := abs_le.mp hddet
    have hw1_3 : 0 ≤ w1 ^ 3 ∧ w1 ^ 3 ≤ 1 := ⟨by positivity, pow_le_one₀ hw1_pos.le hw1_hi⟩
    have hsum_w : 0 ≤ w2 ^ 2 + w2 * w1 + w1 ^ 2 ∧ w2 ^ 2 + w2 * w1 + w1 ^ 2 ≤ 3 :=
      ⟨by positivity, by nlinarith only [hw1_lo, hw1_hi, hw2_lo, hw2_hi]⟩
    have hnum_abs : |(e₂.det - e₁.det) * w1 ^ 3 -
        e₁.det * (w2 - w1) * (w2 ^ 2 + w2 * w1 + w1 ^ 2)| ≤ 8 * Δ := by
      have h1 : |(e₂.det - e₁.det) * w1 ^ 3| ≤ 5 * Δ := by
        rw [abs_mul, abs_of_nonneg hw1_3.1]; nlinarith only [hddet, hw1_3.1, hw1_3.2, hΔ0]
      have h2 : |e₁.det * (w2 - w1) * (w2 ^ 2 + w2 * w1 + w1 ^ 2)| ≤ 3 * Δ := by
        have hnn : 0 ≤ e₁.det * (w2 - w1) * (w2 ^ 2 + w2 * w1 + w1 ^ 2) :=
          mul_nonneg (mul_nonneg (by linarith only [hdet_1lo]) hdw.1) hsum_w.1
        rw [abs_of_nonneg hnn]
        have hdw_le : e₁.det * (w2 - w1) ≤ Δ := by nlinarith only [hdet_1lo, hdet_1hi, hdw.1, hdw.2]
        nlinarith only [hdw_le, hsum_w.1, hsum_w.2, hΔ0, hdet_1lo, hdw.1]
      have htri := abs_sub ((e₂.det - e₁.det) * w1 ^ 3) (e₁.det * (w2 - w1) * (w2 ^ 2 + w2 * w1 + w1 ^ 2))
      linarith only [htri, h1, h2]
    nlinarith only [hnum_abs, hden_lo, hΔ0]
  have hd2_abs : |e₂.supportDeriv2 θ - e₁.supportDeriv2 θ| ≤ 15 * Δ := by
    have hsub : e₂.supportDeriv2 θ - e₁.supportDeriv2 θ =
        (e₂.curvRadius θ - e₁.curvRadius θ) - (e₂.supportTheta θ - e₁.supportTheta θ) := by
      unfold supportDeriv2; ring
    rw [hsub]
    have htri := abs_sub (e₂.curvRadius θ - e₁.curvRadius θ) (e₂.supportTheta θ - e₁.supportTheta θ)
    linarith
  -- Bounds on `qp1, qp2, qpp1, qpp2` and their differences
  have hqp1_abs : |qp1| ≤ (1 / 10 : T.carrier) := by
    have h1 := abs_le.mp hcs_abs; have h2 := abs_le.mp hc2s2_abs; have h3 := abs_le.mp hs12_1
    have hdiff : -(2 / 100 : T.carrier) ≤ e₁.s22 - e₁.s11 ∧ e₁.s22 - e₁.s11 ≤ (2 / 100 : T.carrier) := by
      constructor <;> linarith only [hs11_1lo, hs11_1hi, hs22_1lo, hs22_1hi]
    change |2 * (e₁.s22 - e₁.s11) * c * s + 2 * e₁.s12 * (c ^ 2 - s ^ 2)| ≤ 1 / 10
    have hrw : 2 * (e₁.s22 - e₁.s11) * c * s = 2 * (e₁.s22 - e₁.s11) * (c * s) := by ring
    rw [hrw, abs_le]; constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hdiff.1, hdiff.2]
  have hqp2_abs : |qp2| ≤ (1 / 10 : T.carrier) := by
    have h1 := abs_le.mp hcs_abs; have h2 := abs_le.mp hc2s2_abs; have h3 := abs_le.mp hs12_2
    have hdiff : -(2 / 100 : T.carrier) ≤ e₂.s22 - e₂.s11 ∧ e₂.s22 - e₂.s11 ≤ (2 / 100 : T.carrier) := by
      constructor <;> linarith only [hs11_2lo, hs11_2hi, hs22_2lo, hs22_2hi]
    change |2 * (e₂.s22 - e₂.s11) * c * s + 2 * e₂.s12 * (c ^ 2 - s ^ 2)| ≤ 1 / 10
    have hrw : 2 * (e₂.s22 - e₂.s11) * c * s = 2 * (e₂.s22 - e₂.s11) * (c * s) := by ring
    rw [hrw, abs_le]; constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hdiff.1, hdiff.2]
  have hqpp1_abs : |qpp1| ≤ (1 / 5 : T.carrier) := by
    have h1 := abs_le.mp hcs_abs; have h2 := abs_le.mp hc2s2_abs; have h3 := abs_le.mp hs12_1
    have hdiff : -(2 / 100 : T.carrier) ≤ e₁.s22 - e₁.s11 ∧ e₁.s22 - e₁.s11 ≤ (2 / 100 : T.carrier) := by
      constructor <;> linarith only [hs11_1lo, hs11_1hi, hs22_1lo, hs22_1hi]
    change |2 * (e₁.s22 - e₁.s11) * (c ^ 2 - s ^ 2) - 8 * e₁.s12 * c * s| ≤ 1 / 5
    have hrw : 8 * e₁.s12 * c * s = 8 * e₁.s12 * (c * s) := by ring
    rw [hrw, abs_le]; constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hdiff.1, hdiff.2]
  have hdqp : |qp2 - qp1| ≤ 6 * Δ := by
    have h1 := abs_le.mp hcs_abs; have h2 := abs_le.mp hc2s2_abs; have h3 := abs_le.mp hds12
    have hdiff : -2 * Δ ≤ (e₂.s22 - e₁.s22) - (e₂.s11 - e₁.s11) ∧
        (e₂.s22 - e₁.s22) - (e₂.s11 - e₁.s11) ≤ 2 * Δ := by
      constructor <;> linarith only [hds11.1, hds11.2, hds22.1, hds22.2]
    have hid : qp2 - qp1 =
        2 * ((e₂.s22 - e₁.s22) - (e₂.s11 - e₁.s11)) * (c * s) +
          2 * (e₂.s12 - e₁.s12) * (c ^ 2 - s ^ 2) := by
      dsimp only [qp1, qp2, quadThetaDeriv1, c, s]; ring
    rw [hid, abs_le]; constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hdiff.1, hdiff.2, hΔ0]
  have hdqpp : |qpp2 - qpp1| ≤ 12 * Δ := by
    have h1 := abs_le.mp hcs_abs; have h2 := abs_le.mp hc2s2_abs; have h3 := abs_le.mp hds12
    have hdiff : -2 * Δ ≤ (e₂.s22 - e₁.s22) - (e₂.s11 - e₁.s11) ∧
        (e₂.s22 - e₁.s22) - (e₂.s11 - e₁.s11) ≤ 2 * Δ := by
      constructor <;> linarith only [hds11.1, hds11.2, hds22.1, hds22.2]
    have hid : qpp2 - qpp1 =
        2 * ((e₂.s22 - e₁.s22) - (e₂.s11 - e₁.s11)) * (c ^ 2 - s ^ 2) -
          8 * (e₂.s12 - e₁.s12) * (c * s) := by
      dsimp only [qpp1, qpp2, quadThetaDeriv2, c, s]; ring
    rw [hid, abs_le]; constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hdiff.1, hdiff.2, hΔ0]
  set B1 := 2 * qpp1 * q1 - 5 * qp1 ^ 2
  set B2 := 2 * qpp2 * q2 - 5 * qp2 ^ 2
  have hB1_abs : |B1| ≤ (1 / 2 : T.carrier) := by
    have h1 := abs_le.mp hqpp1_abs; have h2 := abs_le.mp hqp1_abs
    have hq1_lo : 0 ≤ q1 := by nlinarith only [hq1_eq, sq_nonneg w1]
    dsimp only [B1]; rw [abs_le]
    constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, hq1_lo, hq1_hi]
  have hdB : |B2 - B1| ≤ 32 * Δ := by
    have hid : B2 - B1 = 2 * (qpp2 - qpp1) * q2 + 2 * qpp1 * (q2 - q1) - 5 * (qp2 - qp1) * (qp2 + qp1) := by
      dsimp only [B1, B2]; ring
    have hq2_lo : 0 ≤ q2 := by nlinarith only [hq2_eq, sq_nonneg w2]
    have ht1 : |2 * (qpp2 - qpp1) * q2| ≤ 24 * Δ := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2), abs_of_nonneg hq2_lo]
      nlinarith only [hdqpp, hq2_lo, hq2_hi, hΔ0]
    have ht2 : |2 * qpp1 * (q2 - q1)| ≤ Δ := by
      have hq21_nn : 0 ≤ q2 - q1 := hdq.1
      have hq21_hi : q2 - q1 ≤ 2 * Δ := hdq.2
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2), abs_of_nonneg hq21_nn]
      nlinarith only [hqpp1_abs, hq21_nn, hq21_hi, hΔ0]
    have ht3 : |5 * (qp2 - qp1) * (qp2 + qp1)| ≤ 6 * Δ := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 5)]
      have hsum : |qp2 + qp1| ≤ 1 / 5 := by
        have := abs_add_le qp2 qp1; linarith only [this, hqp1_abs, hqp2_abs]
      nlinarith only [hdqp, hsum, abs_nonneg (qp2 - qp1), abs_nonneg (qp2 + qp1), hΔ0]
    rw [hid]
    have ha := abs_sub (2 * (qpp2 - qpp1) * q2 + 2 * qpp1 * (q2 - q1)) (5 * (qp2 - qp1) * (qp2 + qp1))
    have hb := abs_add_le (2 * (qpp2 - qpp1) * q2) (2 * qpp1 * (q2 - q1))
    linarith only [ha, hb, ht1, ht2, ht3, hΔ0]
  set N1 := -3 * e₁.det * B1
  set N2 := -3 * e₂.det * B2
  have hN1_abs : |N1| ≤ 2 := by
    have h1 := abs_le.mp hB1_abs
    dsimp only [N1]; rw [abs_le]
    constructor <;> nlinarith only [h1.1, h1.2, hdet_1lo, hdet_1hi]
  have hdN : |N2 - N1| ≤ 105 * Δ := by
    have hid : N2 - N1 = -3 * (e₂.det - e₁.det) * B1 - 3 * e₂.det * (B2 - B1) := by
      dsimp only [N1, N2]; ring
    have h1 := abs_le.mp hddet; have h2 := abs_le.mp hB1_abs; have h3 := abs_le.mp hdB
    rw [hid, abs_le]
    constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hdet_2lo, hdet_2hi, hΔ0]
  have hfrac_diff : |N2 / (4 * w2 ^ 7) - N1 / (4 * w1 ^ 7)| ≤ 50 * Δ := by
    have hw1_pos : 0 < w1 := by linarith
    have hw2_pos : 0 < w2 := by linarith
    have hden_pos : 0 < 4 * w1 ^ 7 * w2 ^ 7 := by positivity
    have hw1_7 : (9 / 10 : T.carrier) ≤ w1 ^ 7 ∧ w1 ^ 7 ≤ 1 := by
      have h2 : (98 / 100 : T.carrier) ≤ w1 ^ 2 := by nlinarith only [hw1_lo, hw1_hi]
      have h4 : (96 / 100 : T.carrier) ≤ w1 ^ 4 := by nlinarith only [h2]
      have h3 : (97 / 100 : T.carrier) ≤ w1 ^ 3 := by nlinarith only [h2, hw1_lo, hw1_hi]
      have h7 : w1 ^ 7 = w1 ^ 4 * w1 ^ 3 := by ring
      exact ⟨by rw [h7]; nlinarith only [h4, h3], pow_le_one₀ hw1_pos.le hw1_hi⟩
    have hw2_7 : (9 / 10 : T.carrier) ≤ w2 ^ 7 ∧ w2 ^ 7 ≤ 1 := by
      have h2 : (98 / 100 : T.carrier) ≤ w2 ^ 2 := by nlinarith only [hw2_lo, hw2_hi]
      have h4 : (96 / 100 : T.carrier) ≤ w2 ^ 4 := by nlinarith only [h2]
      have h3 : (97 / 100 : T.carrier) ≤ w2 ^ 3 := by nlinarith only [h2, hw2_lo, hw2_hi]
      have h7 : w2 ^ 7 = w2 ^ 4 * w2 ^ 3 := by ring
      exact ⟨by rw [h7]; nlinarith only [h4, h3], pow_le_one₀ hw2_pos.le hw2_hi⟩
    have hw_diff7 : 0 ≤ w2 ^ 7 - w1 ^ 7 ∧ w2 ^ 7 - w1 ^ 7 ≤ 7 * Δ := by
      have hid : w2 ^ 7 - w1 ^ 7 =
          (w2 - w1) * (w2 ^ 6 + w2 ^ 5 * w1 + w2 ^ 4 * w1 ^ 2 + w2 ^ 3 * w1 ^ 3 +
            w2 ^ 2 * w1 ^ 4 + w2 * w1 ^ 5 + w1 ^ 6) := by ring
      have hp : ∀ k : ℕ, 0 ≤ w2 ^ k ∧ w2 ^ k ≤ 1 := fun k =>
        ⟨pow_nonneg hw2_pos.le k, pow_le_one₀ hw2_pos.le hw2_hi⟩
      have hq' : ∀ k : ℕ, 0 ≤ w1 ^ k ∧ w1 ^ k ≤ 1 := fun k =>
        ⟨pow_nonneg hw1_pos.le k, pow_le_one₀ hw1_pos.le hw1_hi⟩
      have hsum : 0 ≤ w2 ^ 6 + w2 ^ 5 * w1 + w2 ^ 4 * w1 ^ 2 + w2 ^ 3 * w1 ^ 3 +
            w2 ^ 2 * w1 ^ 4 + w2 * w1 ^ 5 + w1 ^ 6 ∧
          w2 ^ 6 + w2 ^ 5 * w1 + w2 ^ 4 * w1 ^ 2 + w2 ^ 3 * w1 ^ 3 +
            w2 ^ 2 * w1 ^ 4 + w2 * w1 ^ 5 + w1 ^ 6 ≤ 7 := by
        constructor
        · positivity
        · nlinarith only [(hp 6).2, (hp 5).1, (hp 5).2, (hp 4).1, (hp 4).2, (hp 3).1, (hp 3).2,
            (hp 2).1, (hp 2).2, hw2_pos, hw2_hi, (hq' 6).2, (hq' 5).1, (hq' 5).2,
            (hq' 4).1, (hq' 4).2, (hq' 3).1, (hq' 3).2, (hq' 2).1, (hq' 2).2, hw1_pos, hw1_hi]
      rw [hid]; constructor <;> nlinarith only [hdw.1, hdw.2, hsum.1, hsum.2]
    have hnum_eq : N2 / (4 * w2 ^ 7) - N1 / (4 * w1 ^ 7) =
        ((N2 - N1) * w1 ^ 7 - N1 * (w2 ^ 7 - w1 ^ 7)) / (4 * w1 ^ 7 * w2 ^ 7) := by
      field_simp [hw1_pos.ne', hw2_pos.ne']; ring
    rw [hnum_eq, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have h1 := abs_le.mp hdN; have h2 := abs_le.mp hN1_abs
    have hnum_abs : |(N2 - N1) * w1 ^ 7 - N1 * (w2 ^ 7 - w1 ^ 7)| ≤ 119 * Δ := by
      rw [abs_le]
      constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, hw1_7.1, hw1_7.2,
        hw_diff7.1, hw_diff7.2, hΔ0]
    have hden_lo : 3 ≤ 4 * w1 ^ 7 * w2 ^ 7 := by nlinarith only [hw1_7.1, hw2_7.1]
    nlinarith only [hnum_abs, hden_lo, hΔ0]
  have hd4_abs : |e₂.supportDeriv4 θ - e₁.supportDeriv4 θ| ≤ 120 * Δ := by
    have hsub : e₂.supportDeriv4 θ - e₁.supportDeriv4 θ =
        (N2 / (4 * w2 ^ 7) - N1 / (4 * w1 ^ 7)) - (e₂.supportDeriv2 θ - e₁.supportDeriv2 θ) := by
      unfold supportDeriv4; dsimp only [N1, N2, B1, B2, q1, q2, qp1, qp2, qpp1, qpp2, w1, w2]; ring
    rw [hsub]
    have htri := abs_sub (N2 / (4 * w2 ^ 7) - N1 / (4 * w1 ^ 7))
      (e₂.supportDeriv2 θ - e₁.supportDeriv2 θ)
    linarith
  exact ⟨hd2_abs, hd4_abs⟩

/-! #### Smooth 3rd & 4th Derivatives Over `ℝ` and Transferred 4th-Order Taylor Bounds -/

private lemma hasDerivAt_supportDeriv2_real (e : ShapeEllipseU .real) (θ : ℝ) :
    let f2 : ℝ → ℝ := fun t => e.supportDeriv2 t
    let d3 : ℝ := e.supportDeriv3 θ
    HasDerivAt f2 d3 θ := by
  let er : ShapeEllipse := e.toRealEllipse
  let qp : ℝ → ℝ := fun t => 2 * (er.s22 - er.s11) * Real.cos t * Real.sin t +
    2 * er.s12 * (Real.cos t ^ 2 - Real.sin t ^ 2)
  have h1 := er.hasDerivAt_supportTheta θ
  have hq : HasDerivAt er.quadTheta (qp θ) θ := er.hasDerivAt_quadTheta θ
  have hqpos : 0 < er.quadTheta θ := er.quadTheta_pos θ
  have hw_pos : 0 < Real.sqrt (er.quadTheta θ) := Real.sqrt_pos.mpr hqpos
  have hw : HasDerivAt (fun t => Real.sqrt (er.quadTheta t))
      (qp θ / (2 * Real.sqrt (er.quadTheta θ))) θ := hq.sqrt hqpos.ne'
  have hw3 : HasDerivAt (fun t => (Real.sqrt (er.quadTheta t)) ^ 3)
      (3 * (Real.sqrt (er.quadTheta θ)) ^ 2 * (qp θ / (2 * Real.sqrt (er.quadTheta θ)))) θ := hw.pow 3
  have hcurv : HasDerivAt (fun t => er.det / (Real.sqrt (er.quadTheta t)) ^ 3)
      (-3 * er.det * qp θ / (2 * (Real.sqrt (er.quadTheta θ)) ^ 5)) θ := by
    have hd := (hasDerivAt_const θ er.det).div hw3 (by positivity)
    convert hd using 1
    field_simp [hw_pos.ne']; ring
  exact hcurv.fun_sub h1

private lemma hasDerivAt_supportDeriv3_real (e : ShapeEllipseU .real) (θ : ℝ) :
    let f3 : ℝ → ℝ := fun t => e.supportDeriv3 t
    let d4 : ℝ := e.supportDeriv4 θ
    HasDerivAt f3 d4 θ := by
  let er : ShapeEllipse := e.toRealEllipse
  let qp : ℝ → ℝ := fun t => 2 * (er.s22 - er.s11) * Real.cos t * Real.sin t +
    2 * er.s12 * (Real.cos t ^ 2 - Real.sin t ^ 2)
  let qpp : ℝ → ℝ := fun t => 2 * (er.s22 - er.s11) * (Real.cos t ^ 2 - Real.sin t ^ 2) -
    8 * er.s12 * Real.cos t * Real.sin t
  let f1 : ℝ → ℝ := fun t => e.supportDeriv1 t
  let d2 : ℝ := e.supportDeriv2 θ
  have h2 : HasDerivAt f1 d2 θ := by
    have hcd := er.contDiff_supportTheta
    have hdiff : DifferentiableAt ℝ (deriv (fun t => er.supportFn (Real.cos t, Real.sin t))) θ :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hcd).2.2.differentiable one_ne_zero θ
    have hd := hdiff.hasDerivAt
    have heq_fn : deriv (fun t => er.supportFn (Real.cos t, Real.sin t)) = f1 := funext fun t => by
      rw [er.deriv_supportTheta t]; rfl
    have heq_d2 : deriv (deriv (fun t => er.supportFn (Real.cos t, Real.sin t))) θ = d2 := by
      rw [er.deriv2_supportTheta θ]; rfl
    rwa [heq_d2, heq_fn] at hd
  have hq : HasDerivAt er.quadTheta (qp θ) θ := er.hasDerivAt_quadTheta θ
  have hqp : HasDerivAt qp (qpp θ) θ := er.hasDerivAt_quadTheta_deriv θ
  have hqpos : 0 < er.quadTheta θ := er.quadTheta_pos θ
  have hw_pos : 0 < Real.sqrt (er.quadTheta θ) := Real.sqrt_pos.mpr hqpos
  have hw_sq : Real.sqrt (er.quadTheta θ) ^ 2 = er.quadTheta θ := Real.sq_sqrt hqpos.le
  have hw : HasDerivAt (fun t => Real.sqrt (er.quadTheta t))
      (qp θ / (2 * Real.sqrt (er.quadTheta θ))) θ := hq.sqrt hqpos.ne'
  have hnum : HasDerivAt (fun t => -3 * er.det * qp t) (-3 * er.det * qpp θ) θ :=
    hqp.const_mul (-3 * er.det)
  have hden : HasDerivAt (fun t => 2 * (Real.sqrt (er.quadTheta t)) ^ 5)
      (2 * (5 * (Real.sqrt (er.quadTheta θ)) ^ 4 * (qp θ / (2 * Real.sqrt (er.quadTheta θ))))) θ :=
    (hw.pow 5).const_mul 2
  have hdiv : HasDerivAt (fun t => -3 * er.det * qp t / (2 * (Real.sqrt (er.quadTheta t)) ^ 5))
      (-3 * er.det * (2 * qpp θ * er.quadTheta θ - 5 * (qp θ) ^ 2) /
        (4 * (Real.sqrt (er.quadTheta θ)) ^ 7)) θ := by
    have hd := hnum.div hden (by positivity)
    convert hd using 1
    set w := Real.sqrt (er.quadTheta θ)
    have hw_sq' : er.quadTheta θ = w ^ 2 := hw_sq.symm
    rw [hw_sq']; field_simp [hw_pos.ne']; ring
  exact hdiv.fun_sub h2

private lemma taylor2_of_abs_d2_real {g g' g'' : ℝ → ℝ} {a b M : ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : ∀ t, HasDerivAt g' (g'' t) t)
    (hbd : ∀ t ∈ Set.Icc a b, |g'' t| ≤ M) :
    ∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc a b → t₂ ∈ Set.Icc a b →
      |g t₂ - (g t₁ + g' t₁ * (t₂ - t₁))| ≤ (M / 2) * (t₂ - t₁) ^ 2 := by
  have hmon : ∀ {φ φ' : ℝ → ℝ} {c d : ℝ},
      (∀ t, HasDerivAt φ (φ' t) t) →
      (∀ t ∈ Set.Icc c d, 0 ≤ φ' t) → c ≤ d → φ c ≤ φ d := by
    intro φ φ' c d hφ hnn hcd
    have hm : MonotoneOn φ (Set.Icc c d) := monotoneOn_of_deriv_nonneg (convex_Icc c d)
      (fun t _ => (hφ t).continuousAt.continuousWithinAt)
      (fun t _ => (hφ t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hφ t).deriv]; exact hnn t (interior_subset ht))
    exact hm ⟨le_rfl, hcd⟩ ⟨hcd, le_rfl⟩ hcd
  have hge : ∀ {f f' f'' : ℝ → ℝ} {c d : ℝ},
      (∀ t, HasDerivAt f (f' t) t) → (∀ t, HasDerivAt f' (f'' t) t) →
      (∀ t ∈ Set.Icc c d, -M ≤ f'' t ∧ f'' t ≤ M) → c ≤ d →
      |f d - (f c + f' c * (d - c))| ≤ (M / 2) * (d - c) ^ 2 := by
    intro f f' f'' c d hf hf' hbd' hcd
    rw [abs_le]
    constructor
    · -- `f d ≥ f c + f' c (d - c) - (M/2)(d - c)^2`
      let q := fun t => f t - (f c + f' c * (t - c) - (M / 2) * (t - c) ^ 2)
      let q' := fun t => f' t - f' c + M * (t - c)
      let q'' := fun t => f'' t + M
      have hq : ∀ t, HasDerivAt q (q' t) t := fun t => by
        have h1 := ((hasDerivAt_id t).sub_const c).const_mul (f' c)
        have h2 := (((hasDerivAt_id t).sub_const c).pow 2).const_mul (M / 2)
        convert (hf t).fun_sub (((hasDerivAt_const t (f c)).fun_add h1).fun_sub h2) using 1
        · ext y; simp only [q, id_eq, Pi.pow_apply]
        · dsimp only [q', id_eq]; ring
      have hq' : ∀ t, HasDerivAt q' (q'' t) t := fun t => by
        have h1 := ((hasDerivAt_id t).sub_const c).const_mul M
        convert ((hf' t).sub_const (f' c)).fun_add h1 using 1; dsimp only [q'', id_eq]; ring
      have hq'_nn : ∀ t ∈ Set.Icc c d, 0 ≤ q' t := fun t ht => by
        have h0 := hmon hq' (fun s hs => by
          have := (hbd' s ⟨hs.1, le_trans hs.2 ht.2⟩).1; dsimp [q'']; linarith) ht.1
        dsimp [q'] at h0; linarith
      have hqd := hmon hq hq'_nn hcd
      dsimp [q] at hqd; ring_nf at hqd ⊢; linarith
    · -- `f d ≤ f c + f' c (d - c) + (M/2)(d - c)^2`
      let q := fun t => (f c + f' c * (t - c) + (M / 2) * (t - c) ^ 2) - f t
      let q' := fun t => f' c + M * (t - c) - f' t
      let q'' := fun t => M - f'' t
      have hq : ∀ t, HasDerivAt q (q' t) t := fun t => by
        have h1 := ((hasDerivAt_id t).sub_const c).const_mul (f' c)
        have h2 := (((hasDerivAt_id t).sub_const c).pow 2).const_mul (M / 2)
        convert (((hasDerivAt_const t (f c)).fun_add h1).fun_add h2).fun_sub (hf t) using 1
        · ext y; simp only [q, id_eq, Pi.pow_apply]
        · dsimp only [q', id_eq]; ring
      have hq' : ∀ t, HasDerivAt q' (q'' t) t := fun t => by
        have h1 := ((hasDerivAt_id t).sub_const c).const_mul M
        convert ((hasDerivAt_const t (f' c)).fun_add h1).fun_sub (hf' t) using 1; dsimp only [q'', id_eq]; ring
      have hq'_nn : ∀ t ∈ Set.Icc c d, 0 ≤ q' t := fun t ht => by
        have h0 := hmon hq' (fun s hs => by
          have := (hbd' s ⟨hs.1, le_trans hs.2 ht.2⟩).2; dsimp [q'']; linarith) ht.1
        dsimp [q'] at h0; linarith
      have hqd := hmon hq hq'_nn hcd
      dsimp [q] at hqd; ring_nf at hqd ⊢; linarith
  intro t₁ t₂ ht₁ ht₂
  rcases le_total t₁ t₂ with hle | hle
  · exact hge hg hg' (fun t ht => abs_le.mp (hbd t ⟨le_trans ht₁.1 ht.1, le_trans ht.2 ht₂.2⟩)) hle
  · -- Reflect `s ↦ g(-s)` on `[-t₁, -t₂]`
    have h1 : ∀ s, HasDerivAt (fun x => g (-x)) (-g' (-s)) s := fun s => by
      have := (hg (-s)).comp s (hasDerivAt_id s).neg
      convert this using 1
      · rfl
      · ring
    have h2 : ∀ s, HasDerivAt (fun x => -g' (-x)) (g'' (-s)) s := fun s => by
      have := ((hg' (-s)).comp s (hasDerivAt_id s).neg).fun_neg
      convert this using 1
      · rfl
      · ring
    have hres := hge (c := -t₁) (d := -t₂) h1 h2
      (fun s hs => abs_le.mp (hbd (-s) ⟨by linarith [ht₂.1, hs.2], by linarith [ht₁.2, hs.1]⟩))
      (by linarith)
    have hrw : g (- -t₂) - (g (- -t₁) + -g' (- -t₁) * (-t₂ - -t₁)) =
        g t₂ - (g t₁ + g' t₁ * (t₂ - t₁)) := by simp only [neg_neg]; ring
    have hrw2 : (-t₂ - -t₁) ^ 2 = (t₂ - t₁) ^ 2 := by ring
    rwa [hrw, hrw2] at hres

private lemma taylor4_real {f f' f'' f''' f'''' : ℝ → ℝ} {a b M : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hf'' : ∀ t, HasDerivAt f'' (f''' t) t) (hf''' : ∀ t, HasDerivAt f''' (f'''' t) t)
    (hbd : ∀ t ∈ Set.Icc a b, |f'''' t| ≤ M) :
    ∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc a b → t₂ ∈ Set.Icc a b →
      |f t₂ - (f t₁ + f' t₁ * (t₂ - t₁) + f'' t₁ / 2 * (t₂ - t₁) ^ 2 +
          f''' t₁ / 6 * (t₂ - t₁) ^ 3)| ≤ (M / 24) * (t₂ - t₁) ^ 4 := by
  have hmon : ∀ {φ φ' : ℝ → ℝ} {c d : ℝ},
      (∀ t, HasDerivAt φ (φ' t) t) →
      (∀ t ∈ Set.Icc c d, 0 ≤ φ' t) → c ≤ d → φ c ≤ φ d := by
    intro φ φ' c d hφ hnn hcd
    exact (monotoneOn_of_deriv_nonneg (convex_Icc c d)
      (fun t _ => (hφ t).continuousAt.continuousWithinAt)
      (fun t _ => (hφ t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hφ t).deriv]; exact hnn t (interior_subset ht)))
      ⟨le_rfl, hcd⟩ ⟨hcd, le_rfl⟩ hcd
  have hge : ∀ {g g' g'' g''' g'''' : ℝ → ℝ} {c d : ℝ},
      (∀ t, HasDerivAt g (g' t) t) → (∀ t, HasDerivAt g' (g'' t) t) →
      (∀ t, HasDerivAt g'' (g''' t) t) → (∀ t, HasDerivAt g''' (g'''' t) t) →
      (∀ t ∈ Set.Icc c d, |g'''' t| ≤ M) → c ≤ d →
      |g d - (g c + g' c * (d - c) + g'' c / 2 * (d - c) ^ 2 +
          g''' c / 6 * (d - c) ^ 3)| ≤ (M / 24) * (d - c) ^ 4 := by
    intro g g' g'' g''' g'''' c d hg hg' hg'' hg''' hbd' hcd
    have hstep2 : ∀ t ∈ Set.Icc c d,
        |g'' t - (g'' c + g''' c * (t - c))| ≤ (M / 2) * (t - c) ^ 2 := fun t ht =>
      taylor2_of_abs_d2_real hg'' hg''' hbd' ⟨le_rfl, hcd⟩ ht
    rw [abs_le]
    constructor
    · let q := fun t => g t - (g c + g' c * (t - c) + g'' c / 2 * (t - c) ^ 2 +
          g''' c / 6 * (t - c) ^ 3 - (M / 24) * (t - c) ^ 4)
      let q' := fun t => g' t - (g' c + g'' c * (t - c) + g''' c / 2 * (t - c) ^ 2 -
          (M / 6) * (t - c) ^ 3)
      let q'' := fun t => g'' t - (g'' c + g''' c * (t - c)) + (M / 2) * (t - c) ^ 2
      have hq : ∀ t, HasDerivAt q (q' t) t := fun t => by
        have hi := (hasDerivAt_id t).sub_const c
        have h1 := hi.const_mul (g' c)
        have h2 := (hi.pow 2).const_mul (g'' c / 2)
        have h3 := (hi.pow 3).const_mul (g''' c / 6)
        have h4 := (hi.pow 4).const_mul (M / 24)
        convert (hg t).fun_sub (((((hasDerivAt_const t (g c)).fun_add h1).fun_add h2).fun_add h3).fun_sub h4) using 1
        · ext y; simp only [q, id_eq, Pi.pow_apply]
        · dsimp only [q', id_eq]; ring
      have hq' : ∀ t, HasDerivAt q' (q'' t) t := fun t => by
        have hi := (hasDerivAt_id t).sub_const c
        have h1 := hi.const_mul (g'' c)
        have h2 := (hi.pow 2).const_mul (g''' c / 2)
        have h3 := (hi.pow 3).const_mul (M / 6)
        convert (hg' t).fun_sub ((((hasDerivAt_const t (g' c)).fun_add h1).fun_add h2).fun_sub h3) using 1
        · ext y; simp only [q', id_eq, Pi.pow_apply]
        · dsimp only [q'', id_eq]; ring
      have hq'_nn : ∀ t ∈ Set.Icc c d, 0 ≤ q' t := fun t ht => by
        have h0 := hmon hq' (fun s hs => by
          have := (abs_le.mp (hstep2 s ⟨hs.1, le_trans hs.2 ht.2⟩)).1; dsimp [q'']; linarith) ht.1
        dsimp [q'] at h0 ⊢; ring_nf at h0 ⊢; linarith
      have hqd := hmon hq hq'_nn hcd
      dsimp [q] at hqd; ring_nf at hqd ⊢; linarith
    · let q := fun t => (g c + g' c * (t - c) + g'' c / 2 * (t - c) ^ 2 +
          g''' c / 6 * (t - c) ^ 3 + (M / 24) * (t - c) ^ 4) - g t
      let q' := fun t => (g' c + g'' c * (t - c) + g''' c / 2 * (t - c) ^ 2 +
          (M / 6) * (t - c) ^ 3) - g' t
      let q'' := fun t => (M / 2) * (t - c) ^ 2 - (g'' t - (g'' c + g''' c * (t - c)))
      have hq : ∀ t, HasDerivAt q (q' t) t := fun t => by
        have hi := (hasDerivAt_id t).sub_const c
        have h1 := hi.const_mul (g' c)
        have h2 := (hi.pow 2).const_mul (g'' c / 2)
        have h3 := (hi.pow 3).const_mul (g''' c / 6)
        have h4 := (hi.pow 4).const_mul (M / 24)
        convert (((((hasDerivAt_const t (g c)).fun_add h1).fun_add h2).fun_add h3).fun_add h4).fun_sub (hg t) using 1
        · ext y; simp only [q, id_eq, Pi.pow_apply]
        · dsimp only [q', id_eq]; ring
      have hq' : ∀ t, HasDerivAt q' (q'' t) t := fun t => by
        have hi := (hasDerivAt_id t).sub_const c
        have h1 := hi.const_mul (g'' c)
        have h2 := (hi.pow 2).const_mul (g''' c / 2)
        have h3 := (hi.pow 3).const_mul (M / 6)
        convert ((((hasDerivAt_const t (g' c)).fun_add h1).fun_add h2).fun_add h3).fun_sub (hg' t) using 1
        · ext y; simp only [q', id_eq, Pi.pow_apply]
        · dsimp only [q'', id_eq]; ring
      have hq'_nn : ∀ t ∈ Set.Icc c d, 0 ≤ q' t := fun t ht => by
        have h0 := hmon hq' (fun s hs => by
          have := (abs_le.mp (hstep2 s ⟨hs.1, le_trans hs.2 ht.2⟩)).2; dsimp [q'']; linarith) ht.1
        dsimp [q'] at h0 ⊢; ring_nf at h0 ⊢; linarith
      have hqd := hmon hq hq'_nn hcd
      dsimp [q] at hqd; ring_nf at hqd ⊢; linarith
  intro t₁ t₂ ht₁ ht₂
  rcases le_total t₁ t₂ with hle | hle
  · exact hge hf hf' hf'' hf''' (fun t ht => hbd t ⟨le_trans ht₁.1 ht.1, le_trans ht.2 ht₂.2⟩) hle
  · have h1 : ∀ s, HasDerivAt (fun x => f (-x)) (-f' (-s)) s := fun s => by
      have := (hf (-s)).comp s (hasDerivAt_id s).neg
      convert this using 1
      · rfl
      · ring
    have h2 : ∀ s, HasDerivAt (fun x => -f' (-x)) (f'' (-s)) s := fun s => by
      have := ((hf' (-s)).comp s (hasDerivAt_id s).neg).fun_neg
      convert this using 1
      · rfl
      · ring
    have h3 : ∀ s, HasDerivAt (fun x => f'' (-x)) (-f''' (-s)) s := fun s => by
      have := (hf'' (-s)).comp s (hasDerivAt_id s).neg
      convert this using 1
      · rfl
      · ring
    have h4 : ∀ s, HasDerivAt (fun x => -f''' (-x)) (f'''' (-s)) s := fun s => by
      have := ((hf''' (-s)).comp s (hasDerivAt_id s).neg).fun_neg
      convert this using 1
      · rfl
      · ring
    have hres := hge (c := -t₁) (d := -t₂) h1 h2 h3 h4
      (fun s hs => hbd (-s) ⟨by linarith [ht₂.1, hs.2], by linarith [ht₁.2, hs.1]⟩)
      (by linarith)
    have hrw : f (- -t₂) - (f (- -t₁) + -f' (- -t₁) * (-t₂ - -t₁) +
        f'' (- -t₁) / 2 * (-t₂ - -t₁) ^ 2 + -f''' (- -t₁) / 6 * (-t₂ - -t₁) ^ 3) =
        f t₂ - (f t₁ + f' t₁ * (t₂ - t₁) + f'' t₁ / 2 * (t₂ - t₁) ^ 2 +
          f''' t₁ / 6 * (t₂ - t₁) ^ 3) := by simp only [neg_neg]; ring
    have hrw2 : (-t₂ - -t₁) ^ 4 = (t₂ - t₁) ^ 4 := by ring
    rwa [hrw, hrw2] at hres

/-- Transferred 2nd-order Taylor bound on `f''` from `|f''''| ≤ M` over any `T : UltraTree`. -/
theorem taylor2_deriv2_boundsU : (T : UltraTree) → ∀ (e₁ e₂ : ShapeEllipseU T)
    {a b M : T.carrier},
    (∀ θ : T.carrier, a ≤ θ → θ ≤ b → |e₂.supportDeriv4 θ - e₁.supportDeriv4 θ| ≤ M) →
    ∀ {θ₁ θ₂ : T.carrier}, a ≤ θ₁ → θ₁ ≤ b → a ≤ θ₂ → θ₂ ≤ b →
      let f2 := fun θ => e₂.supportDeriv2 θ - e₁.supportDeriv2 θ
      let f3 := fun θ => e₂.supportDeriv3 θ - e₁.supportDeriv3 θ
      |f2 θ₂ - (f2 θ₁ + f3 θ₁ * (θ₂ - θ₁))| ≤ (M / 2) * (θ₂ - θ₁) ^ 2
  | .real, e₁, e₂, _, _, _, hbd, _, _, h1a, h1b, h2a, h2b =>
      taylor2_of_abs_d2_real
        (fun t => (hasDerivAt_supportDeriv2_real e₂ t).sub (hasDerivAt_supportDeriv2_real e₁ t))
        (fun t => (hasDerivAt_supportDeriv3_real e₂ t).sub (hasDerivAt_supportDeriv3_real e₁ t))
        (fun t ⟨h1, h2⟩ => hbd t h1 h2)
        ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
  | .ultra F U, e₁, e₂, a, b, M, hbd, θ₁, θ₂, h1a, h1b, h2a, h2b => by
      obtain ⟨s₁, rfl⟩ := exists_mkEllipseU e₁
      obtain ⟨s₂, rfl⟩ := exists_mkEllipseU e₂
      obtain ⟨fa, rfl⟩ := exists_mkU a
      obtain ⟨fb, rfl⟩ := exists_mkU b
      obtain ⟨fM, rfl⟩ := exists_mkU M
      obtain ⟨f1, rfl⟩ := exists_mkU θ₁
      obtain ⟨f2, rfl⟩ := exists_mkU θ₂
      rw [mkU_le_iff] at h1a h1b h2a h2b
      have hbd_ev : ∀ᶠ n in (U : Filter ℕ),
          ∀ θ : (F n).carrier, fa n ≤ θ → θ ≤ fb n →
            |(s₂ n).supportDeriv4 θ - (s₁ n).supportDeriv4 θ| ≤ fM n := by
        by_contra hnot
        have hnot' := Ultrafilter.eventually_not.2 hnot
        classical
        let θn : ∀ n, (F n).carrier := fun n =>
          if hn : ∃ θ, fa n ≤ θ ∧ θ ≤ fb n ∧
              fM n < |(s₂ n).supportDeriv4 θ - (s₁ n).supportDeriv4 θ|
          then Classical.choose hn else fa n
        have haθ : mkU (U := U) fa ≤ mkU (U := U) θn := mkU_le_iff.2 (Filter.Eventually.of_forall fun n => by
          by_cases hn : ∃ θ, fa n ≤ θ ∧ θ ≤ fb n ∧ fM n < |(s₂ n).supportDeriv4 θ - (s₁ n).supportDeriv4 θ|
          · simp only [θn, hn, ↓reduceDIte]; exact (Classical.choose_spec hn).1
          · simp only [θn, hn, ↓reduceDIte]; exact le_rfl)
        have hθb : mkU (U := U) θn ≤ mkU (U := U) fb := mkU_le_iff.2 ((h1a.and h1b).mono fun n ⟨h1, h2⟩ => by
          by_cases hn : ∃ θ, fa n ≤ θ ∧ θ ≤ fb n ∧ fM n < |(s₂ n).supportDeriv4 θ - (s₁ n).supportDeriv4 θ|
          · simp only [θn, hn, ↓reduceDIte]; exact (Classical.choose_spec hn).2.1
          · simp only [θn, hn, ↓reduceDIte]; exact le_trans h1 h2)
        have hθ := hbd (mkU θn) haθ hθb
        simp only [supportDeriv4_mkEllipseU, mkU_sub, mkU_abs, mkU_le_iff] at hθ
        have hfalse : ∀ᶠ _n in (U : Filter ℕ), False :=
          (hnot'.and hθ).mono fun n ⟨hn, hle⟩ => by
            have hex : ∃ θ, fa n ≤ θ ∧ θ ≤ fb n ∧
                fM n < |(s₂ n).supportDeriv4 θ - (s₁ n).supportDeriv4 θ| := by
              push Not at hn; exact hn
            simp only [θn, hex, ↓reduceDIte] at hle
            exact not_le_of_gt (Classical.choose_spec hex).2.2 hle
        exact U.neBot.ne (Filter.eventually_false_iff_eq_bot.1 hfalse)
      have hall := (hbd_ev.and ((h1a.and h1b).and (h2a.and h2b))).mono fun n ⟨hb, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ =>
        taylor2_deriv2_boundsU (F n) (s₁ n) (s₂ n) hb a1 b1 a2 b2
      dsimp only
      simp only [supportDeriv2_mkEllipseU, supportDeriv3_mkEllipseU, mkU_ofNat,
        mkU_sub, mkU_div, mkU_pow, mkU_mul, mkU_add, mkU_abs, mkU_le_iff]
      exact hall

set_option maxHeartbeats 800000 in
/-- Transferred 4th-order Taylor bound on `f = h_{e₂} - h_{e₁}` from `|f''''| ≤ M` over any `T : UltraTree`. -/
theorem taylor4_boundsU : (T : UltraTree) → ∀ (e₁ e₂ : ShapeEllipseU T)
    {a b M : T.carrier},
    (∀ θ : T.carrier, a ≤ θ → θ ≤ b → |e₂.supportDeriv4 θ - e₁.supportDeriv4 θ| ≤ M) →
    ∀ {θ₁ θ₂ : T.carrier}, a ≤ θ₁ → θ₁ ≤ b → a ≤ θ₂ → θ₂ ≤ b →
      let f := fun θ => e₂.supportTheta θ - e₁.supportTheta θ
      let f1 := fun θ => e₂.supportDeriv1 θ - e₁.supportDeriv1 θ
      let f2 := fun θ => e₂.supportDeriv2 θ - e₁.supportDeriv2 θ
      let f3 := fun θ => e₂.supportDeriv3 θ - e₁.supportDeriv3 θ
      |f θ₂ - (f θ₁ + f1 θ₁ * (θ₂ - θ₁) + f2 θ₁ / 2 * (θ₂ - θ₁) ^ 2 +
          f3 θ₁ / 6 * (θ₂ - θ₁) ^ 3)| ≤ (M / 24) * (θ₂ - θ₁) ^ 4
  | .real, e₁, e₂, _, _, _, hbd, _, _, h1a, h1b, h2a, h2b => by
      have hf1 : ∀ (e : ShapeEllipseU .real) (t : ℝ),
          let f0 : ℝ → ℝ := fun x => e.supportTheta x
          let d1 : ℝ := e.supportDeriv1 t
          HasDerivAt f0 d1 t := fun e t => e.toRealEllipse.hasDerivAt_supportTheta t
      have hf2 : ∀ (e : ShapeEllipseU .real) (t : ℝ),
          let f1 : ℝ → ℝ := fun x => e.supportDeriv1 x
          let d2 : ℝ := e.supportDeriv2 t
          HasDerivAt f1 d2 t := fun e t => by
        have hcd := e.toRealEllipse.contDiff_supportTheta
        have hd := (((contDiff_succ_iff_deriv (n := 1)).mp hcd).2.2.differentiable one_ne_zero t).hasDerivAt
        let f1 : ℝ → ℝ := fun x => e.supportDeriv1 x
        let d2 : ℝ := e.supportDeriv2 t
        have heq_fn : deriv (fun x => e.toRealEllipse.supportFn (Real.cos x, Real.sin x)) = f1 := funext fun x => by
          rw [e.toRealEllipse.deriv_supportTheta x]; rfl
        have heq_d2 : deriv (deriv (fun x => e.toRealEllipse.supportFn (Real.cos x, Real.sin x))) t = d2 := by
          rw [e.toRealEllipse.deriv2_supportTheta t]; rfl
        rwa [heq_d2, heq_fn] at hd
      exact taylor4_real
        (fun t => (hf1 e₂ t).fun_sub (hf1 e₁ t))
        (fun t => (hf2 e₂ t).fun_sub (hf2 e₁ t))
        (fun t => (hasDerivAt_supportDeriv2_real e₂ t).fun_sub (hasDerivAt_supportDeriv2_real e₁ t))
        (fun t => (hasDerivAt_supportDeriv3_real e₂ t).fun_sub (hasDerivAt_supportDeriv3_real e₁ t))
        (fun t ⟨h1, h2⟩ => hbd t h1 h2)
        ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
  | .ultra F U, e₁, e₂, a, b, M, hbd, θ₁, θ₂, h1a, h1b, h2a, h2b => by
      obtain ⟨s₁, rfl⟩ := exists_mkEllipseU e₁
      obtain ⟨s₂, rfl⟩ := exists_mkEllipseU e₂
      obtain ⟨fa, rfl⟩ := exists_mkU a
      obtain ⟨fb, rfl⟩ := exists_mkU b
      obtain ⟨fM, rfl⟩ := exists_mkU M
      obtain ⟨f1, rfl⟩ := exists_mkU θ₁
      obtain ⟨f2, rfl⟩ := exists_mkU θ₂
      rw [mkU_le_iff] at h1a h1b h2a h2b
      have hbd_ev : ∀ᶠ n in (U : Filter ℕ),
          ∀ θ : (F n).carrier, fa n ≤ θ → θ ≤ fb n →
            |(s₂ n).supportDeriv4 θ - (s₁ n).supportDeriv4 θ| ≤ fM n := by
        by_contra hnot
        have hnot' := Ultrafilter.eventually_not.2 hnot
        classical
        let θn : ∀ n, (F n).carrier := fun n =>
          if hn : ∃ θ, fa n ≤ θ ∧ θ ≤ fb n ∧
              fM n < |(s₂ n).supportDeriv4 θ - (s₁ n).supportDeriv4 θ|
          then Classical.choose hn else fa n
        have haθ : mkU (U := U) fa ≤ mkU (U := U) θn := mkU_le_iff.2 (Filter.Eventually.of_forall fun n => by
          by_cases hn : ∃ θ, fa n ≤ θ ∧ θ ≤ fb n ∧ fM n < |(s₂ n).supportDeriv4 θ - (s₁ n).supportDeriv4 θ|
          · simp only [θn, hn, ↓reduceDIte]; exact (Classical.choose_spec hn).1
          · simp only [θn, hn, ↓reduceDIte]; exact le_rfl)
        have hθb : mkU (U := U) θn ≤ mkU (U := U) fb := mkU_le_iff.2 ((h1a.and h1b).mono fun n ⟨h1, h2⟩ => by
          by_cases hn : ∃ θ, fa n ≤ θ ∧ θ ≤ fb n ∧ fM n < |(s₂ n).supportDeriv4 θ - (s₁ n).supportDeriv4 θ|
          · simp only [θn, hn, ↓reduceDIte]; exact (Classical.choose_spec hn).2.1
          · simp only [θn, hn, ↓reduceDIte]; exact le_trans h1 h2)
        have hθ := hbd (mkU θn) haθ hθb
        simp only [supportDeriv4_mkEllipseU, mkU_sub, mkU_abs, mkU_le_iff] at hθ
        have hfalse : ∀ᶠ _n in (U : Filter ℕ), False :=
          (hnot'.and hθ).mono fun n ⟨hn, hle⟩ => by
            have hex : ∃ θ, fa n ≤ θ ∧ θ ≤ fb n ∧
                fM n < |(s₂ n).supportDeriv4 θ - (s₁ n).supportDeriv4 θ| := by
              push Not at hn; exact hn
            simp only [θn, hex, ↓reduceDIte] at hle
            exact not_le_of_gt (Classical.choose_spec hex).2.2 hle
        exact U.neBot.ne (Filter.eventually_false_iff_eq_bot.1 hfalse)
      have hall := (hbd_ev.and ((h1a.and h1b).and (h2a.and h2b))).mono fun n ⟨hb, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ =>
        taylor4_boundsU (F n) (s₁ n) (s₂ n) hb a1 b1 a2 b2
      dsimp only
      simp only [supportTheta_mkEllipseU, supportDeriv1_mkEllipseU, supportDeriv2_mkEllipseU,
        supportDeriv3_mkEllipseU, mkU_ofNat, mkU_sub, mkU_div, mkU_pow, mkU_mul, mkU_add,
        mkU_abs, mkU_le_iff]
      exact hall

/-! ### Part 5: Lemma 4.3 (`lem:quad_sandwich`) — Scale Bound, `(eq:NP2)`, `c_quad`, Two-Zone Dip -/

set_option maxHeartbeats 800000 in
/-- Exact north-pole dual-quartic coefficient bridge under `T_np = e₂.northNorm` (`(eq:NP2)`). -/
lemma northNorm_dualCoeffs_bridge {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (sB : T.carrier)
    (hsB0 : 0 ≤ sB) (hsB : sB ≤ (1 / 100000 : T.carrier))
    (h12 : e₁.toSet ⊆ e₂.toSet) (h2B : e₂.toSet ⊆ unitDisk2DU T)
    (hn1 : e₁.nearDisk sB) (hn2 : e₂.nearDisk sB) :
    let e₁' := e₂.northNorm e₁
    let a0 := a0Edge e₁ e₂
    let a2 := a2Edge e₁ e₂
    let a4 := a4Edge e₁ e₂
    e₁'.toSet ⊆ unitDisk2DU T ∧
    e₁'.nearDisk (20 * sB) ∧
    (2 - 40 * sB) * a0 ≤ e₁'.dualCoeff0 ∧ e₁'.dualCoeff0 ≤ (2 + 40 * sB) * a0 ∧
    (2 - 40 * sB) * a4 ≤ e₁'.dualCoeff4 ∧ e₁'.dualCoeff4 ≤ (2 + 40 * sB) * a4 ∧
    |e₁'.dualCoeff2 - 8 * a2| ≤
      200 * sB * |a2| + 10 * a0 + 10000 * sB * sqrtU T (a0 * (max 0 a2 + sqrtU T (a0 * a4))) ∧
    (∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
      e₂.supportFn u - e₁.supportFn u ≤
        (1 + 20 * sB) * supportMaxDiff e₁' (unitDisk T)) := by
  have h1B : e₁.toSet ⊆ unitDisk2DU T := h12.trans h2B
  set e₁' := e₂.northNorm e₁
  set m11 := sqrtU T (e₂.s22 / e₂.det)
  set m12 := -e₂.s12 / sqrtU T (e₂.s22 * e₂.det)
  set m22 := 1 / sqrtU T e₂.s22
  set tx := -(m11 * e₂.cx + m12 * e₂.cy)
  set ty := -(m22 * e₂.cy)
  have he₁'_sub : e₁'.toSet ⊆ unitDisk2DU T := by
    rw [← e₂.northNorm_self]
    exact (northNorm_subset_iff e₂ e₁ e₂).mpr h12
  -- Parameter bounds on `e₂` and `e₁` from `nearDisk sB`
  have hw_bnd : ∀ (e : ShapeEllipseU T), e.toSet ⊆ unitDisk2DU T → e.nearDisk sB →
      ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
        1 - sB ≤ e.halfWidth u ∧ e.halfWidth u ≤ 1 ∧ |e.cx| ≤ sB ∧ |e.cy| ≤ sB := fun e heB hne u hu => by
    have hneg : (-u.1) ^ 2 + (-u.2) ^ 2 = 1 := by linarith
    have hsup : ∀ v : T.carrier × T.carrier, v.1 ^ 2 + v.2 ^ 2 = 1 →
        1 - sB ≤ e.supportFn v ∧ e.supportFn v ≤ 1 := fun v hv => by
      obtain ⟨θ, hc, hs⟩ := exists_cosU_sinU T v hv
      have h1 := (abs_le.mp (hne θ)).1
      have heq : e.supportFn v = e.supportTheta θ := by rw [supportTheta, hc, hs]
      have hle := (subset_iff_supportFn_le T e (unitDisk T)).mp (by rwa [unitDisk_toSet]) v
      have hu1 : (unitDisk T).supportFn v = 1 := by
        simp [unitDisk, supportFn, halfWidth, quadForm, hv, sqrtU_one]
      exact ⟨by linarith, by linarith⟩
    have h1 := hsup u hu; have h2 := hsup (-u.1, -u.2) hneg
    have hsum : e.supportFn u + e.supportFn (-u.1, -u.2) = 2 * e.halfWidth u := by
      have hqn : e.quadForm (-u.1, -u.2) = e.quadForm u := by simp [quadForm]
      simp only [supportFn, halfWidth, hqn]; ring
    have hx1 := hsup (1, 0) (by norm_num); have hx2 := hsup (-1, 0) (by norm_num)
    have hy1 := hsup (0, 1) (by norm_num); have hy2 := hsup (0, -1) (by norm_num)
    have hcx_eq : e.supportFn (1, 0) - e.supportFn (-1, 0) = 2 * e.cx := by
      have hqn : e.quadForm (-1, 0) = e.quadForm (1, 0) := by simp [quadForm]
      simp only [supportFn, halfWidth, hqn]; ring
    have hcy_eq : e.supportFn (0, 1) - e.supportFn (0, -1) = 2 * e.cy := by
      have hqn : e.quadForm (0, -1) = e.quadForm (0, 1) := by simp [quadForm]
      simp only [supportFn, halfWidth, hqn]; ring
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
  have hw2_10 := hw_bnd e₂ h2B hn2 (1, 0) (by norm_num)
  have hw2_01 := hw_bnd e₂ h2B hn2 (0, 1) (by norm_num)
  have hs11_2 : (1 - sB) ^ 2 ≤ e₂.s11 ∧ e₂.s11 ≤ 1 := by
    have hsq : e₂.s11 = (e₂.halfWidth (1, 0)) ^ 2 := by rw [e₂.halfWidth_sq]; simp [quadForm]
    constructor <;> nlinarith only [hsq, hw2_10.1, hw2_10.2.1, hsB0, hsB]
  have hs22_2 : (1 - sB) ^ 2 ≤ e₂.s22 ∧ e₂.s22 ≤ 1 := by
    have hsq : e₂.s22 = (e₂.halfWidth (0, 1)) ^ 2 := by rw [e₂.halfWidth_sq]; simp [quadForm]
    constructor <;> nlinarith only [hsq, hw2_01.1, hw2_01.2.1, hsB0, hsB]
  have hs12_2 : |e₂.s12| ≤ 2 * sB := by
    set s2 := sqrtU T (1 / 2 : T.carrier)
    have hs2_sq : s2 ^ 2 = (1 / 2 : T.carrier) := sqrtU_sq T (by norm_num)
    have hp := hw_bnd e₂ h2B hn2 (s2, s2) (by nlinarith only [hs2_sq])
    have hm := hw_bnd e₂ h2B hn2 (s2, -s2) (by nlinarith only [hs2_sq])
    have hqp : e₂.quadForm (s2, s2) = (e₂.s11 + e₂.s22) / 2 + e₂.s12 := by
      simp only [quadForm]
      have h2 : 2 * e₂.s12 * s2 * s2 = 2 * e₂.s12 * s2 ^ 2 := by ring
      rw [h2, hs2_sq]; ring
    have hqm : e₂.quadForm (s2, -s2) = (e₂.s11 + e₂.s22) / 2 - e₂.s12 := by
      simp only [quadForm]
      have h2 : 2 * e₂.s12 * s2 * -s2 = -(2 * e₂.s12 * s2 ^ 2) := by ring
      have h3 : (-s2) ^ 2 = s2 ^ 2 := by ring
      rw [h2, h3, hs2_sq]; ring
    have hqp_hi : e₂.quadForm (s2, s2) ≤ 1 := by
      rw [← e₂.halfWidth_sq]; nlinarith only [hp.1, hp.2.1, hsB0, hsB]
    have hqm_hi : e₂.quadForm (s2, -s2) ≤ 1 := by
      rw [← e₂.halfWidth_sq]; nlinarith only [hm.1, hm.2.1, hsB0, hsB]
    rw [abs_le]; constructor <;> nlinarith only [hqp, hqm, hqp_hi, hqm_hi, hs11_2.1, hs22_2.1, hsB0, hsB]
  have hdet_2 : 1 - 5 * sB ≤ e₂.det ∧ e₂.det ≤ 1 := by
    have h1 := abs_le.mp hs12_2
    have hsq : e₂.s12 ^ 2 ≤ 4 * sB ^ 2 := by nlinarith only [h1.1, h1.2]
    have hdeq : e₂.det = e₂.s11 * e₂.s22 - e₂.s12 ^ 2 := rfl
    constructor <;> nlinarith only [hdeq, hs11_2.1, hs11_2.2, hs22_2.1, hs22_2.2, hsq, sq_nonneg e₂.s12, hsB0, hsB]
  -- Bounds on `m11, m12, m22`
  have hw2_s22_pos : 0 < sqrtU T e₂.s22 := sqrtU_pos T e₂.s22_pos
  have hw2_s22_b : 1 - sB ≤ sqrtU T e₂.s22 ∧ sqrtU T e₂.s22 ≤ 1 := by
    have hsq := sqrtU_sq T e₂.s22_pos.le
    constructor <;> nlinarith only [hsq, hs22_2.1, hs22_2.2, hw2_s22_pos, hsB0, hsB]
  have hm22_b : 1 ≤ m22 ∧ m22 ≤ 1 + 2 * sB := by
    dsimp only [m22]
    constructor
    · rw [one_le_div hw2_s22_pos]; exact hw2_s22_b.2
    · rw [div_le_iff₀ hw2_s22_pos]; nlinarith only [hw2_s22_b.1, hsB0, hsB]
  have hm11_pos : 0 < m11 := sqrtU_pos T (div_pos e₂.s22_pos e₂.det_pos)
  have hm11_b : 1 - 3 * sB ≤ m11 ∧ m11 ≤ 1 + 4 * sB := by
    have hsq : m11 ^ 2 = e₂.s22 / e₂.det := sqrtU_sq T (div_nonneg e₂.s22_pos.le e₂.det_pos.le)
    have hlo : (1 - 3 * sB) ^ 2 ≤ e₂.s22 / e₂.det := by
      rw [le_div_iff₀ e₂.det_pos]; nlinarith only [hs22_2.1, hdet_2.2, hsB0, hsB]
    have hhi : e₂.s22 / e₂.det ≤ (1 + 4 * sB) ^ 2 := by
      rw [div_le_iff₀ e₂.det_pos]
      have h1 : 1 + 6 * sB ≤ (1 + 4 * sB) ^ 2 := by nlinarith only [hsB0, hsB]
      nlinarith only [h1, hs22_2.2, hdet_2.1, hsB0, hsB]
    constructor <;> nlinarith only [hsq, hlo, hhi, hm11_pos, hsB0, hsB]
  have hm12_b : |m12| ≤ 3 * sB := by
    have hden_pos : 0 < sqrtU T (e₂.s22 * e₂.det) := sqrtU_pos T (mul_pos e₂.s22_pos e₂.det_pos)
    have hden_lo : (9 / 10 : T.carrier) ≤ sqrtU T (e₂.s22 * e₂.det) := by
      have hsq := sqrtU_sq T (mul_nonneg e₂.s22_pos.le e₂.det_pos.le)
      nlinarith only [hsq, hs22_2.1, hdet_2.1, hden_pos, hsB0, hsB]
    dsimp only [m12]
    rw [abs_div, abs_neg, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    nlinarith only [hs12_2, hden_lo, hsB0]
  -- Pullback bound: for unit `u`, `e₂.supportFn u - e₁.supportFn u ≤ (1 + 20 sB) Δ(e₁', B²)`
  have hpull_u : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
      e₂.supportFn u - e₁.supportFn u ≤ (1 + 20 * sB) * supportMaxDiff e₁' (unitDisk T) := by
    intro u hu
    -- `Aᵀ v = u` has `v₁ = u₁ / m11`, `v₂ = (u₂ - m12 * v₁) / m22`
    set v1 := u.1 / m11
    set v2 := (u.2 - m12 * v1) / m22
    have hm11_ne : m11 ≠ 0 := hm11_pos.ne'
    have hm22_pos : 0 < m22 := by linarith only [hm22_b.1]
    have hm22_ne : m22 ≠ 0 := hm22_pos.ne'
    have hAT : (m11 * v1 + 0 * v2, m12 * v1 + m22 * v2) = u := by
      ext <;> dsimp only [v1, v2] <;> field_simp [hm11_ne, hm22_ne] <;> ring
    have hdiff_v : (e₂.northNorm e₂).supportFn (v1, v2) - e₁'.supportFn (v1, v2) =
        e₂.supportFn u - e₁.supportFn u := by
      dsimp only [e₁', northNorm]
      rw [e₂.affineMap_supportFn, e₁.affineMap_supportFn]
      have hAT' : (sqrtU T (e₂.s22 / e₂.det) * v1 + 0 * v2,
          -e₂.s12 / sqrtU T (e₂.s22 * e₂.det) * v1 + 1 / sqrtU T e₂.s22 * v2) = u := hAT
      rw [hAT']; ring
    have hnorm_v_pos : 0 < sqrtU T (v1 ^ 2 + v2 ^ 2) := by
      apply sqrtU_pos
      have hv_ne : v1 ^ 2 + v2 ^ 2 ≠ 0 := by
        intro h0
        have hv1 : v1 = 0 := by nlinarith only [h0, sq_nonneg v1, sq_nonneg v2]
        have hv2 : v2 = 0 := by nlinarith only [h0, sq_nonneg v1, sq_nonneg v2]
        rw [hv1, hv2] at hAT
        have hu1 : u.1 = 0 := by have := congrArg Prod.fst hAT; linarith
        have hu2 : u.2 = 0 := by have := congrArg Prod.snd hAT; linarith
        nlinarith only [hu, hu1, hu2]
      exact lt_of_le_of_ne (by positivity) (Ne.symm hv_ne)
    set r := sqrtU T (v1 ^ 2 + v2 ^ 2)
    have hr_sq : r ^ 2 = v1 ^ 2 + v2 ^ 2 := sqrtU_sq T (by positivity)
    have hu_abs1 : |u.1| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith only [hu, sq_nonneg u.2]
    have hu_abs2 : |u.2| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith only [hu, sq_nonneg u.1]
    have hr_le : r ≤ 1 + 20 * sB := by
      have hv1_b : |v1| ≤ 1 + 4 * sB := by
        dsimp only [v1]; rw [abs_div, abs_of_pos hm11_pos, div_le_iff₀ hm11_pos]
        nlinarith only [hu_abs1, hm11_b.1, hsB0, hsB]
      have hv1_sq : v1 ^ 2 ≤ (1 + 8 * sB) * u.1 ^ 2 := by
        dsimp only [v1]; rw [div_pow, div_le_iff₀ (sq_pos_of_pos hm11_pos)]
        have hm11_sq : 1 - 6 * sB ≤ m11 ^ 2 := by nlinarith only [hm11_b.1, hsB0, hsB]
        have : 1 ≤ (1 + 8 * sB) * m11 ^ 2 := by nlinarith only [hm11_sq, hsB0, hsB]
        nlinarith only [this, sq_nonneg u.1]
      have hv2_sq : v2 ^ 2 ≤ u.2 ^ 2 + 12 * sB := by
        dsimp only [v2]; rw [div_pow, div_le_iff₀ (sq_pos_of_pos hm22_pos)]
        have hm12v1 : |m12 * v1| ≤ 4 * sB := by
          rw [abs_mul]; nlinarith only [hm12_b, hv1_b, abs_nonneg m12, abs_nonneg v1, hsB0, hsB]
        have hmv := abs_le.mp hm12v1; have hu2 := abs_le.mp hu_abs2
        have hnum : (u.2 - m12 * v1) ^ 2 ≤ u.2 ^ 2 + 12 * sB := by
          nlinarith only [hmv.1, hmv.2, hu2.1, hu2.2, hsB0, hsB]
        have hm22_ge1 : 1 ≤ m22 ^ 2 := by nlinarith only [hm22_b.1]
        nlinarith only [hnum, hm22_ge1, sq_nonneg u.2, hsB0]
      nlinarith only [hr_sq, hv1_sq, hv2_sq, hu, sq_nonneg u.1, hnorm_v_pos, hsB0, hsB]
    have hhom : ∀ (e : ShapeEllipseU T), e.supportFn (v1, v2) = r * e.supportFn (v1 / r, v2 / r) := fun e => by
      have hq : e.quadForm (v1, v2) = r ^ 2 * e.quadForm (v1 / r, v2 / r) := by
        simp only [quadForm]; field_simp [hnorm_v_pos.ne']
      have hw : e.halfWidth (v1, v2) = r * e.halfWidth (v1 / r, v2 / r) := by
        simp only [halfWidth, hq, sqrtU_mul T (sq_nonneg r), sqrtU_sq_eq_abs, abs_of_pos hnorm_v_pos]
      simp only [supportFn, hw]; field_simp [hnorm_v_pos.ne']
    have hv_unit : (v1 / r) ^ 2 + (v2 / r) ^ 2 = 1 := by
      field_simp [hnorm_v_pos.ne']; linarith
    have he2'_unit : (e₂.northNorm e₂).supportFn (v1 / r, v2 / r) =
        (unitDisk T).supportFn (v1 / r, v2 / r) :=
      le_antisymm
        ((subset_iff_supportFn_le T _ _).mp (by rw [e₂.northNorm_self, unitDisk_toSet]) _)
        ((subset_iff_supportFn_le T _ _).mp (by rw [e₂.northNorm_self, unitDisk_toSet]) _)
    have hmax := le_supportMaxDiff_unit e₁' (unitDisk T) (u := (v1 / r, v2 / r)) hv_unit
    have hmax_nn : 0 ≤ supportMaxDiff e₁' (unitDisk T) :=
      supportMaxDiff_nonneg (by rwa [unitDisk_toSet])
    rw [← hdiff_v, hhom (e₂.northNorm e₂), hhom e₁', he2'_unit]
    have hfac : r * (unitDisk T).supportFn (v1 / r, v2 / r) - r * e₁'.supportFn (v1 / r, v2 / r) =
        r * ((unitDisk T).supportFn (v1 / r, v2 / r) - e₁'.supportFn (v1 / r, v2 / r)) := by ring
    rw [hfac]
    nlinarith only [hmax, hmax_nn, hnorm_v_pos, hr_le]
  -- `e₁'.nearDisk (20 * sB)`
  have he₁'_near : e₁'.nearDisk (20 * sB) := by
    intro θ
    set u' := (cosU T θ, sinU T θ)
    have hu' : u'.1 ^ 2 + u'.2 ^ 2 = 1 := cosU_sq_add_sinU_sq T θ
    have hle1 : e₁'.supportTheta θ ≤ 1 := by
      have h := (subset_iff_supportFn_le T e₁' (unitDisk T)).mp (by rwa [unitDisk_toSet]) u'
      have hu1 : (unitDisk T).supportFn u' = 1 := by
        simp [unitDisk, supportFn, halfWidth, quadForm, hu', sqrtU_one]
      change e₁'.supportFn u' ≤ 1; linarith
    -- `1 - e₁'.supportTheta θ = (e₂.northNorm e₂).supportFn u' - (e₂.northNorm e₁).supportFn u'`
    have he2'_1 : (e₂.northNorm e₂).supportFn u' = 1 := by
      have h1 := (subset_iff_supportFn_le T (e₂.northNorm e₂) (unitDisk T)).mp
        (by rw [e₂.northNorm_self, unitDisk_toSet]) u'
      have h2 := (subset_iff_supportFn_le T (unitDisk T) (e₂.northNorm e₂)).mp
        (by rw [e₂.northNorm_self, unitDisk_toSet]) u'
      have hu1 : (unitDisk T).supportFn u' = 1 := by
        simp [unitDisk, supportFn, halfWidth, quadForm, hu', sqrtU_one]
      linarith
    have hgap_eq : 1 - e₁'.supportTheta θ =
        e₂.supportFn (m11 * u'.1, m12 * u'.1 + m22 * u'.2) -
          e₁.supportFn (m11 * u'.1, m12 * u'.1 + m22 * u'.2) := by
      rw [← he2'_1]
      change (e₂.northNorm e₂).supportFn u' - (e₂.northNorm e₁).supportFn u' = _
      dsimp only [northNorm]
      rw [e₂.affineMap_supportFn, e₁.affineMap_supportFn]
      simp only [zero_mul, add_zero]; ring
    set v := (m11 * u'.1, m12 * u'.1 + m22 * u'.2)
    have hv_sq_pos : 0 < v.1 ^ 2 + v.2 ^ 2 := by
      have h1 : v.1 ^ 2 + v.2 ^ 2 ≠ 0 := by
        intro h0
        have hv1 : v.1 = 0 := by nlinarith only [h0, sq_nonneg v.1, sq_nonneg v.2]
        have hv2 : v.2 = 0 := by nlinarith only [h0, sq_nonneg v.1, sq_nonneg v.2]
        have hu1 : u'.1 = 0 := (mul_eq_zero.mp hv1).resolve_left hm11_pos.ne'
        have hm22_ne : m22 ≠ 0 := by linarith only [hm22_b.1]
        have hu2 : u'.2 = 0 := by
          have : m22 * u'.2 = 0 := by dsimp only [v] at hv2; rw [hu1, mul_zero, zero_add] at hv2; exact hv2
          exact (mul_eq_zero.mp this).resolve_left hm22_ne
        nlinarith only [hu', hu1, hu2]
      exact lt_of_le_of_ne (by positivity) (Ne.symm h1)
    set r := sqrtU T (v.1 ^ 2 + v.2 ^ 2)
    have hr_pos : 0 < r := sqrtU_pos T hv_sq_pos
    have hr_sq : r ^ 2 = v.1 ^ 2 + v.2 ^ 2 := sqrtU_sq T hv_sq_pos.le
    have hr_le : r ≤ 2 := by
      have hu1 := abs_le.mp (show |u'.1| ≤ 1 by rw [abs_le]; constructor <;> nlinarith only [hu', sq_nonneg u'.2])
      have hu2 := abs_le.mp (show |u'.2| ≤ 1 by rw [abs_le]; constructor <;> nlinarith only [hu', sq_nonneg u'.1])
      have hm12' := abs_le.mp hm12_b
      have hv1_le : |v.1| ≤ 11 / 10 := by
        dsimp only [v]; rw [abs_le]; constructor <;> nlinarith only [hu1.1, hu1.2, hm11_b.1, hm11_b.2, hsB0, hsB]
      have hv2_le : |v.2| ≤ 12 / 10 := by
        dsimp only [v]; rw [abs_le]
        constructor <;> nlinarith only [hu1.1, hu1.2, hu2.1, hu2.2, hm12'.1, hm12'.2, hm22_b.1, hm22_b.2, hsB0, hsB]
      have h1 := abs_le.mp hv1_le; have h2 := abs_le.mp hv2_le
      nlinarith only [hr_sq, h1.1, h1.2, h2.1, h2.2, hr_pos]
    have hunit : (v.1 / r) ^ 2 + (v.2 / r) ^ 2 = 1 := by field_simp [hr_pos.ne']; linarith
    have hhom : ∀ (e : ShapeEllipseU T), e.supportFn v = r * e.supportFn (v.1 / r, v.2 / r) := fun e => by
      have hq : e.quadForm v = r ^ 2 * e.quadForm (v.1 / r, v.2 / r) := by
        simp only [quadForm]; field_simp [hr_pos.ne']
      have hw : e.halfWidth v = r * e.halfWidth (v.1 / r, v.2 / r) := by
        simp only [halfWidth, hq, sqrtU_mul T (sq_nonneg r), sqrtU_sq_eq_abs, abs_of_pos hr_pos]
      simp only [supportFn, hw]; field_simp [hr_pos.ne']
    have hgap_unit : e₂.supportFn (v.1 / r, v.2 / r) - e₁.supportFn (v.1 / r, v.2 / r) ≤ sB := by
      obtain ⟨α, hc, hs⟩ := exists_cosU_sinU T (v.1 / r, v.2 / r) hunit
      have h1 : 1 - sB ≤ e₁.supportFn (v.1 / r, v.2 / r) := by
        have := (abs_le.mp (hn1 α)).1
        have heq : e₁.supportFn (v.1 / r, v.2 / r) = e₁.supportTheta α := by rw [supportTheta, hc, hs]
        linarith
      have h2 : e₂.supportFn (v.1 / r, v.2 / r) ≤ 1 := by
        have hle := (subset_iff_supportFn_le T e₂ (unitDisk T)).mp (by rwa [unitDisk_toSet]) (v.1 / r, v.2 / r)
        have hu1 : (unitDisk T).supportFn (v.1 / r, v.2 / r) = 1 := by
          simp [unitDisk, supportFn, halfWidth, quadForm, hunit, sqrtU_one]
        linarith
      linarith
    rw [abs_le]
    constructor
    · have hgap_le : 1 - e₁'.supportTheta θ ≤ 2 * sB := by
        have hgap_v : 1 - e₁'.supportTheta θ = e₂.supportFn v - e₁.supportFn v := hgap_eq
        rw [hgap_v, hhom e₂, hhom e₁]
        have hnn : 0 ≤ e₂.supportFn (v.1 / r, v.2 / r) - e₁.supportFn (v.1 / r, v.2 / r) := by
          linarith [(subset_iff_supportFn_le T e₁ e₂).mp h12 (v.1 / r, v.2 / r)]
        nlinarith only [hgap_unit, hnn, hr_pos, hr_le]
      linarith only [hgap_le, hsB0]
    · linarith only [hle1, hsB0]
  -- Exact formulas for `1 - h_{e₁'}(0, 1)` and `1 - h_{e₁'}(0, -1)`
  have hm22_pos : 0 < m22 := by linarith only [hm22_b.1]
  have hsup_hom : ∀ (e : ShapeEllipseU T) (c u1 u2 : T.carrier),
      0 ≤ c → e.supportFn (c * u1, c * u2) = c * e.supportFn (u1, u2) := fun e c u1 u2 hc => by
    have hq : e.quadForm (c * u1, c * u2) = c ^ 2 * e.quadForm (u1, u2) := by simp [quadForm]; ring
    have hw : e.halfWidth (c * u1, c * u2) = c * e.halfWidth (u1, u2) := by
      simp only [halfWidth, hq, sqrtU_mul T (sq_nonneg c), sqrtU_sq_eq_abs, abs_of_nonneg hc]
    simp only [supportFn, hw]; ring
  have he2'_np : (e₂.northNorm e₂).supportFn (0, 1) = 1 := by
    have h1 := (subset_iff_supportFn_le T (e₂.northNorm e₂) (unitDisk T)).mp
      (by rw [e₂.northNorm_self, unitDisk_toSet]) (0, 1)
    have h2 := (subset_iff_supportFn_le T (unitDisk T) (e₂.northNorm e₂)).mp
      (by rw [e₂.northNorm_self, unitDisk_toSet]) (0, 1)
    have hu1 : (unitDisk T).supportFn (0, 1) = 1 := by
      simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
    linarith
  have he2'_sp : (e₂.northNorm e₂).supportFn (0, -1) = 1 := by
    have h1 := (subset_iff_supportFn_le T (e₂.northNorm e₂) (unitDisk T)).mp
      (by rw [e₂.northNorm_self, unitDisk_toSet]) (0, -1)
    have h2 := (subset_iff_supportFn_le T (unitDisk T) (e₂.northNorm e₂)).mp
      (by rw [e₂.northNorm_self, unitDisk_toSet]) (0, -1)
    have hu1 : (unitDisk T).supportFn (0, -1) = 1 := by
      simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
    linarith
  have hΔ0_eq : 1 - e₁'.supportFn (0, 1) = m22 * a0Edge e₁ e₂ := by
    rw [a0Edge_eq_supportFn]
    calc 1 - e₁'.supportFn (0, 1)
        = (e₂.northNorm e₂).supportFn (0, 1) - e₁'.supportFn (0, 1) := by rw [he2'_np]
      _ = m22 * (e₂.supportFn (0, 1) - e₁.supportFn (0, 1)) := by
          dsimp only [e₁', northNorm]
          rw [e₂.affineMap_supportFn, e₁.affineMap_supportFn]
          dsimp only
          have h1 : (sqrtU T (e₂.s22 / e₂.det) * 0 + 0 * 1,
              -e₂.s12 / sqrtU T (e₂.s22 * e₂.det) * 0 + 1 / sqrtU T e₂.s22 * 1) =
              (m22 * 0, m22 * 1) := by ext <;> simp [m22]
          rw [h1, hsup_hom e₂ m22 0 1 hm22_pos.le, hsup_hom e₁ m22 0 1 hm22_pos.le]; ring
  have hΔ4_eq : 1 - e₁'.supportFn (0, -1) = m22 * a4Edge e₁ e₂ := by
    rw [a4Edge_eq_supportFn]
    calc 1 - e₁'.supportFn (0, -1)
        = (e₂.northNorm e₂).supportFn (0, -1) - e₁'.supportFn (0, -1) := by rw [he2'_sp]
      _ = m22 * (e₂.supportFn (0, -1) - e₁.supportFn (0, -1)) := by
          dsimp only [e₁', northNorm]
          rw [e₂.affineMap_supportFn, e₁.affineMap_supportFn]
          dsimp only
          have h1 : (sqrtU T (e₂.s22 / e₂.det) * 0 + 0 * (-1),
              -e₂.s12 / sqrtU T (e₂.s22 * e₂.det) * 0 + 1 / sqrtU T e₂.s22 * (-1)) =
              (m22 * 0, m22 * (-1)) := by ext <;> simp [m22]
          rw [h1, hsup_hom e₂ m22 0 (-1) hm22_pos.le, hsup_hom e₁ m22 0 (-1) hm22_pos.le]; ring
  have ha0_nn : 0 ≤ a0Edge e₁ e₂ := by
    rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T e₁ e₂).mp h12 (0, 1)]
  have ha4_nn : 0 ≤ a4Edge e₁ e₂ := by
    rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T e₁ e₂).mp h12 (0, -1)]
  have he1'_sup_b : 1 - 20 * sB ≤ e₁'.supportFn (0, 1) ∧ e₁'.supportFn (0, 1) ≤ 1 ∧
      1 - 20 * sB ≤ e₁'.supportFn (0, -1) ∧ e₁'.supportFn (0, -1) ≤ 1 := by
    have hnp := he₁'_near (piU T / 2)
    have hsp := he₁'_near (piU T / 2 + piU T)
    have hnp_eq : e₁'.supportTheta (piU T / 2) = e₁'.supportFn (0, 1) := by
      simp [supportTheta, cosU_pi_div_two, sinU_pi_div_two]
    have hsp_eq : e₁'.supportTheta (piU T / 2 + piU T) = e₁'.supportFn (0, -1) := by
      simp [supportTheta, cosU_pi_div_two_add, sinU_pi_div_two_add, sinU_pi, cosU_pi]
    rw [hnp_eq] at hnp; rw [hsp_eq] at hsp
    have h1 := (subset_iff_supportFn_le T e₁' (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, 1)
    have h2 := (subset_iff_supportFn_le T e₁' (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, -1)
    have hu1 : (unitDisk T).supportFn (0, 1) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
    have hu2 : (unitDisk T).supportFn (0, -1) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
    exact ⟨by linarith [(abs_le.mp hnp).1], by linarith, by linarith [(abs_le.mp hsp).1], by linarith⟩
  have hA0_fac : e₁'.dualCoeff0 = (1 - e₁'.supportFn (0, 1)) * (1 + e₁'.supportFn (0, -1)) := by
    have hw1 : e₁'.halfWidth (0, 1) = sqrtU T e₁'.s22 := by simp [halfWidth, quadForm]
    have hw2 : e₁'.halfWidth (0, -1) = sqrtU T e₁'.s22 := by simp [halfWidth, quadForm]
    have hsq := sqrtU_sq T e₁'.s22_pos.le
    dsimp only [ShapeEllipseU.dualCoeff0, supportFn]; rw [hw1, hw2]; nlinarith only [hsq]
  have hA4_fac : e₁'.dualCoeff4 = (1 - e₁'.supportFn (0, -1)) * (1 + e₁'.supportFn (0, 1)) := by
    have hw1 : e₁'.halfWidth (0, 1) = sqrtU T e₁'.s22 := by simp [halfWidth, quadForm]
    have hw2 : e₁'.halfWidth (0, -1) = sqrtU T e₁'.s22 := by simp [halfWidth, quadForm]
    have hsq := sqrtU_sq T e₁'.s22_pos.le
    dsimp only [ShapeEllipseU.dualCoeff4, supportFn]; rw [hw1, hw2]; nlinarith only [hsq]
  have hA0_lo : (2 - 40 * sB) * a0Edge e₁ e₂ ≤ e₁'.dualCoeff0 := by
    rw [hA0_fac, hΔ0_eq]
    have hp : 2 - 40 * sB ≤ m22 * (1 + e₁'.supportFn (0, -1)) := by
      nlinarith only [hm22_b.1, he1'_sup_b.2.2.1, hsB0, hsB]
    nlinarith only [hp, ha0_nn]
  have hA0_hi : e₁'.dualCoeff0 ≤ (2 + 40 * sB) * a0Edge e₁ e₂ := by
    rw [hA0_fac, hΔ0_eq]
    have hp : m22 * (1 + e₁'.supportFn (0, -1)) ≤ 2 + 40 * sB := by
      nlinarith only [hm22_b.1, hm22_b.2, he1'_sup_b.2.2.1, he1'_sup_b.2.2.2, hsB0, hsB]
    nlinarith only [hp, ha0_nn]
  have hA4_lo : (2 - 40 * sB) * a4Edge e₁ e₂ ≤ e₁'.dualCoeff4 := by
    rw [hA4_fac, hΔ4_eq]
    have hp : 2 - 40 * sB ≤ m22 * (1 + e₁'.supportFn (0, 1)) := by
      nlinarith only [hm22_b.1, he1'_sup_b.1, hsB0, hsB]
    nlinarith only [hp, ha4_nn]
  have hA4_hi : e₁'.dualCoeff4 ≤ (2 + 40 * sB) * a4Edge e₁ e₂ := by
    rw [hA4_fac, hΔ4_eq]
    have hp : m22 * (1 + e₁'.supportFn (0, 1)) ≤ 2 + 40 * sB := by
      nlinarith only [hm22_b.1, hm22_b.2, he1'_sup_b.1, he1'_sup_b.2.1, hsB0, hsB]
    nlinarith only [hp, ha4_nn]
  -- Exact `(eq:NP2)` bound for `e₁'.dualCoeff2`
  have hA2_bnd : |e₁'.dualCoeff2 - 8 * a2Edge e₁ e₂| ≤
      200 * sB * |a2Edge e₁ e₂| + 10 * a0Edge e₁ e₂ +
        10000 * sB * sqrtU T (a0Edge e₁ e₂ * (max 0 (a2Edge e₁ e₂) + sqrtU T (a0Edge e₁ e₂ * a4Edge e₁ e₂))) := by
    -- Exact curvature radius transformation `R_{e₁'}(0, 1) = (m11^2 / m22) * R_{e₁}(0, 1)`
    have hR_trans : ∀ e : ShapeEllipseU T,
        (e₂.northNorm e).curvRadius (piU T / 2) = (m11 ^ 2 / m22) * e.curvRadius (piU T / 2) := fun e => by
      have hdet : (e₂.northNorm e).det = (m11 * m22) ^ 2 * e.det := by
        dsimp only [northNorm]; rw [affineMap_det]; dsimp only [m11, m22]; ring
      have hs22 : (e₂.northNorm e).s22 = m22 ^ 2 * e.s22 := by
        dsimp only [northNorm, affineMap, m22]; ring
      have hw : (e₂.northNorm e).halfWidth (cosU T (piU T / 2), sinU T (piU T / 2)) =
          m22 * e.halfWidth (cosU T (piU T / 2), sinU T (piU T / 2)) := by
        simp only [halfWidth, quadForm, cosU_pi_div_two, sinU_pi_div_two, hs22]
        have hrw : (e₂.northNorm e).s11 * 0 ^ 2 + 2 * (e₂.northNorm e).s12 * 0 * 1 +
            m22 ^ 2 * e.s22 * 1 ^ 2 = m22 ^ 2 * (e.s11 * 0 ^ 2 + 2 * e.s12 * 0 * 1 + e.s22 * 1 ^ 2) := by ring
        rw [hrw, sqrtU_mul T (sq_nonneg m22), sqrtU_sq_eq_abs, abs_of_pos hm22_pos]
      unfold curvRadius
      rw [hdet, hw]
      have hw_pos : 0 < e.halfWidth (cosU T (piU T / 2), sinU T (piU T / 2)) :=
        e.halfWidth_pos (by rw [cosU_pi_div_two, sinU_pi_div_two]; norm_num)
      field_simp [hm22_pos.ne', hw_pos.ne']
    have hR2_eq : (e₂.northNorm e₂).curvRadius (piU T / 2) = 1 := by
      have he2'_eq : e₂.northNorm e₂ = unitDisk T := by
        have hsub1 : (e₂.northNorm e₂).toSet ⊆ (unitDisk T).toSet := by rw [e₂.northNorm_self, unitDisk_toSet]
        have hsub2 : (unitDisk T).toSet ⊆ (e₂.northNorm e₂).toSet := by rw [e₂.northNorm_self, unitDisk_toSet]
        have hsf : ∀ v, (e₂.northNorm e₂).supportFn v = (unitDisk T).supportFn v := fun v =>
          le_antisymm ((subset_iff_supportFn_le T _ _).mp hsub1 v) ((subset_iff_supportFn_le T _ _).mp hsub2 v)
        have hcx : (e₂.northNorm e₂).cx = 0 := by
          have h1 := hsf (1, 0); have h2 := hsf (-1, 0)
          simp only [supportFn, halfWidth, quadForm, unitDisk] at h1 h2
          norm_num at h1 h2; linarith
        have hcy : (e₂.northNorm e₂).cy = 0 := by
          have h1 := hsf (0, 1); have h2 := hsf (0, -1)
          simp only [supportFn, halfWidth, quadForm, unitDisk] at h1 h2
          norm_num at h1 h2; linarith
        have hq : ∀ v, (e₂.northNorm e₂).quadForm v = (unitDisk T).quadForm v := fun v => by
          have h1 := hsf v; simp only [supportFn, hcx, hcy, unitDisk, zero_mul, zero_add] at h1
          have hw : (e₂.northNorm e₂).halfWidth v = (unitDisk T).halfWidth v := h1
          have := congrArg (· ^ 2) hw
          rwa [(e₂.northNorm e₂).halfWidth_sq v, (unitDisk T).halfWidth_sq v] at this
        have hs11 : (e₂.northNorm e₂).s11 = 1 := by simpa [quadForm, unitDisk] using hq (1, 0)
        have hs22 : (e₂.northNorm e₂).s22 = 1 := by simpa [quadForm, unitDisk] using hq (0, 1)
        have hs12 : (e₂.northNorm e₂).s12 = 0 := by
          have h := hq (1, 1); simp only [quadForm, unitDisk, hs11, hs22] at h; norm_num at h; linarith
        apply ShapeEllipseU.ext <;> assumption
      rw [he2'_eq]
      simp [curvRadius, unitDisk, det, halfWidth, quadForm, cosU_pi_div_two, sinU_pi_div_two, sqrtU_one]
    have h1mR1 : 1 - e₁'.curvRadius (piU T / 2) =
        (m11 ^ 2 / m22) * (2 * a2Edge e₁ e₂ + a0Edge e₁ e₂) := by
      have h1 := hR_trans e₁; have h2 := hR_trans e₂
      rw [hR2_eq] at h2
      have ha2_def : 2 * a2Edge e₁ e₂ + a0Edge e₁ e₂ =
          e₂.curvRadius (piU T / 2) - e₁.curvRadius (piU T / 2) := by
        unfold a2Edge a0Edge npDiff2 npDiff supportDeriv2; simp only [add_zero]; ring
      rw [ha2_def]; change 1 - (e₂.northNorm e₁).curvRadius (piU T / 2) = _; rw [h1]; linarith
    -- Exact identity `A₂(e₁') = 4 w₀ (1 - R₁) + 4 Δ₀ (1 - w₀) - 2 Δ₀² + 4 x_*² - 8 x_* (s12 / w₀)`
    set w0 := sqrtU T e₁'.s22
    set Δ0 := 1 - e₁'.supportFn (0, 1)
    set xst := e₁'.cx + e₁'.s12 / w0
    have hw0_pos : 0 < w0 := sqrtU_pos T e₁'.s22_pos
    have hw0_sq : w0 ^ 2 = e₁'.s22 := sqrtU_sq T e₁'.s22_pos.le
    have hcy_eq : e₁'.cy = 1 - Δ0 - w0 := by
      have : e₁'.supportFn (0, 1) = e₁'.cy + w0 := by simp [supportFn, halfWidth, quadForm, w0]
      linarith
    have hR1_eq : e₁'.curvRadius (piU T / 2) = (e₁'.s11 * e₁'.s22 - e₁'.s12 ^ 2) / w0 ^ 3 := by
      unfold curvRadius det
      have : e₁'.halfWidth (cosU T (piU T / 2), sinU T (piU T / 2)) = w0 := by
        simp [halfWidth, quadForm, cosU_pi_div_two, sinU_pi_div_two, w0]
      rw [this]
    have hA2_exact : e₁'.dualCoeff2 =
        4 * w0 * (1 - e₁'.curvRadius (piU T / 2)) + 4 * Δ0 * (1 - w0) - 2 * Δ0 ^ 2 +
          4 * xst ^ 2 - 8 * xst * (e₁'.s12 / w0) := by
      dsimp only [ShapeEllipseU.dualCoeff2]
      rw [hcy_eq, hR1_eq, ← hw0_sq]
      dsimp only [xst]
      field_simp [hw0_pos.ne']
      ring
    -- Also `e₁'.dualCoeff1 = -4 * w0 * xst - 4 * e₁'.cx * Δ0`
    have hA1_exact : e₁'.dualCoeff1 = -4 * w0 * xst - 4 * e₁'.cx * Δ0 := by
      dsimp only [ShapeEllipseU.dualCoeff1]; rw [hcy_eq]; dsimp only [xst]
      field_simp [hw0_pos.ne']; ring
    -- Bounds on `w0`, `e₁'.cx`, `e₁'.s12`, `Δ0`, `|xst|`
    have hw0_b : 1 - 20 * sB ≤ w0 ∧ w0 ≤ 1 := by
      have hsum : e₁'.supportFn (0, 1) + e₁'.supportFn (0, -1) = 2 * w0 := by
        have hw1 : e₁'.halfWidth (0, 1) = w0 := by simp [halfWidth, quadForm, w0]
        have hw2 : e₁'.halfWidth (0, -1) = w0 := by simp [halfWidth, quadForm, w0]
        simp only [supportFn, hw1, hw2]; ring
      constructor <;> linarith only [hsum, he1'_sup_b.1, he1'_sup_b.2.1, he1'_sup_b.2.2.1, he1'_sup_b.2.2.2]
    have hcx1'_b : |e₁'.cx| ≤ 20 * sB := by
      have h1 := he₁'_near 0; have h2 := he₁'_near (piU T)
      have heq1 : e₁'.supportTheta 0 = e₁'.supportFn (1, 0) := by
        simp [supportTheta, cosU_zero', sinU_zero']
      have heq2 : e₁'.supportTheta (piU T) = e₁'.supportFn (-1, 0) := by
        simp [supportTheta, cosU_pi, sinU_pi]
      rw [heq1] at h1; rw [heq2] at h2
      have hdiff : e₁'.supportFn (1, 0) - e₁'.supportFn (-1, 0) = 2 * e₁'.cx := by
        have hqn : e₁'.quadForm (-1, 0) = e₁'.quadForm (1, 0) := by simp [quadForm]
        simp only [supportFn, halfWidth, hqn]; ring
      have hb1 := abs_le.mp h1; have hb2 := abs_le.mp h2
      rw [abs_le]; constructor <;> linarith
    have hs12_1'_b : |e₁'.s12| ≤ 40 * sB := by
      set s2 := sqrtU T (1 / 2 : T.carrier)
      have hs2_sq : s2 ^ 2 = (1 / 2 : T.carrier) := sqrtU_sq T (by norm_num)
      have hsup : ∀ v : T.carrier × T.carrier, v.1 ^ 2 + v.2 ^ 2 = 1 →
          1 - 20 * sB ≤ e₁'.halfWidth v ∧ e₁'.halfWidth v ≤ 1 := fun v hv => by
        have hneg : (-v.1) ^ 2 + (-v.2) ^ 2 = 1 := by linarith
        obtain ⟨α1, hc1, hs1⟩ := exists_cosU_sinU T v hv
        obtain ⟨α2, hc2, hs2⟩ := exists_cosU_sinU T (-v.1, -v.2) hneg
        have hl1 := (abs_le.mp (he₁'_near α1)).1; have hl2 := (abs_le.mp (he₁'_near α2)).1
        have he1 : e₁'.supportFn v = e₁'.supportTheta α1 := by rw [supportTheta, hc1, hs1]
        have he2 : e₁'.supportFn (-v.1, -v.2) = e₁'.supportTheta α2 := by rw [supportTheta, hc2, hs2]
        have hh1 := (subset_iff_supportFn_le T e₁' (unitDisk T)).mp (by rwa [unitDisk_toSet]) v
        have hh2 := (subset_iff_supportFn_le T e₁' (unitDisk T)).mp (by rwa [unitDisk_toSet]) (-v.1, -v.2)
        have hu1 : (unitDisk T).supportFn v = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, hv, sqrtU_one]
        have hu2 : (unitDisk T).supportFn (-v.1, -v.2) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, hv, sqrtU_one]
        have hsum : e₁'.supportFn v + e₁'.supportFn (-v.1, -v.2) = 2 * e₁'.halfWidth v := by
          have hqn : e₁'.quadForm (-v.1, -v.2) = e₁'.quadForm v := by simp [quadForm]
          simp only [supportFn, halfWidth, hqn]; ring
        constructor <;> linarith
      have h10 := hsup (1, 0) (by norm_num); have h01 := hsup (0, 1) (by norm_num)
      have hp := hsup (s2, s2) (by nlinarith only [hs2_sq])
      have hm := hsup (s2, -s2) (by nlinarith only [hs2_sq])
      have hs11_lo : (1 - 20 * sB) ^ 2 ≤ e₁'.s11 := by
        have hsq : e₁'.s11 = (e₁'.halfWidth (1, 0)) ^ 2 := by rw [e₁'.halfWidth_sq]; simp [quadForm]
        nlinarith only [hsq, h10.1, hsB0, hsB]
      have hs22_lo : (1 - 20 * sB) ^ 2 ≤ e₁'.s22 := by
        have hsq : e₁'.s22 = (e₁'.halfWidth (0, 1)) ^ 2 := by rw [e₁'.halfWidth_sq]; simp [quadForm]
        nlinarith only [hsq, h01.1, hsB0, hsB]
      have hqp : e₁'.quadForm (s2, s2) = (e₁'.s11 + e₁'.s22) / 2 + e₁'.s12 := by
        simp only [quadForm]
        have h2 : 2 * e₁'.s12 * s2 * s2 = 2 * e₁'.s12 * s2 ^ 2 := by ring
        rw [h2, hs2_sq]; ring
      have hqm : e₁'.quadForm (s2, -s2) = (e₁'.s11 + e₁'.s22) / 2 - e₁'.s12 := by
        simp only [quadForm]
        have h2 : 2 * e₁'.s12 * s2 * -s2 = -(2 * e₁'.s12 * s2 ^ 2) := by ring
        have h3 : (-s2) ^ 2 = s2 ^ 2 := by ring
        rw [h2, h3, hs2_sq]; ring
      have hqp_hi : e₁'.quadForm (s2, s2) ≤ 1 := by
        rw [← e₁'.halfWidth_sq]; nlinarith only [hp.1, hp.2, hsB0, hsB]
      have hqm_hi : e₁'.quadForm (s2, -s2) ≤ 1 := by
        rw [← e₁'.halfWidth_sq]; nlinarith only [hm.1, hm.2, hsB0, hsB]
      rw [abs_le]; constructor <;> nlinarith only [hqp, hqm, hqp_hi, hqm_hi, hs11_lo, hs22_lo, hsB0, hsB]
    have hΔ0_b : 0 ≤ Δ0 ∧ Δ0 ≤ 2 * a0Edge e₁ e₂ ∧ Δ0 ≤ 20 * sB := by
      refine ⟨by linarith only [he1'_sup_b.2.1], ?_, by linarith only [he1'_sup_b.1]⟩
      rw [hΔ0_eq]; nlinarith only [hm22_b.2, ha0_nn, hsB0, hsB]
    -- `xst = -e₁'.supportDeriv1 (π/2)`, so by `nearDisk_deriv2_ultra` on `e₁' ⊆ unitDisk T`:
    -- `xst^2 ≤ 20 * (20 * sB) * Δ0 = 400 * sB * Δ0`!
    have hxst_sq : xst ^ 2 ≤ 400 * sB * Δ0 := by
      have hd1_eq : (unitDisk T).supportDeriv1 (piU T / 2) - e₁'.supportDeriv1 (piU T / 2) = xst := by
        have h1 : (unitDisk T).supportDeriv1 (piU T / 2) = 0 := by
          simp [supportDeriv1, quadThetaDeriv1, unitDisk]
        have h2 : e₁'.supportDeriv1 (piU T / 2) = -xst := by
          have hw : e₁'.halfWidth (cosU T (piU T / 2), sinU T (piU T / 2)) = w0 := by
            simp [halfWidth, quadForm, cosU_pi_div_two, sinU_pi_div_two, w0]
          unfold supportDeriv1 quadThetaDeriv1
          rw [hw, cosU_pi_div_two, sinU_pi_div_two]
          dsimp only [xst]; field_simp [hw0_pos.ne']; ring
        linarith
      have hnd_disk : (unitDisk T).nearDisk (20 * sB) := fun θ => by
        have : (unitDisk T).supportTheta θ = 1 := by
          simp [supportTheta, unitDisk, supportFn, halfWidth, quadForm, cosU_sq_add_sinU_sq, sqrtU_one]
        rw [this, sub_self, abs_zero]; linarith
      have hlip := (nearDisk_deriv2_ultra T e₁' (unitDisk T) (20 * sB)
        (by linarith) (by linarith) (by rwa [unitDisk_toSet]) (by rw [unitDisk_toSet])
        he₁'_near hnd_disk).2.1 (piU T / 2)
      rw [hd1_eq] at hlip
      have hf_eq : (unitDisk T).supportTheta (piU T / 2) - e₁'.supportTheta (piU T / 2) = Δ0 := by
        have h1 : (unitDisk T).supportTheta (piU T / 2) = 1 := by
          simp [supportTheta, unitDisk, supportFn, halfWidth, quadForm, cosU_pi_div_two, sinU_pi_div_two, sqrtU_one]
        have h2 : e₁'.supportTheta (piU T / 2) = e₁'.supportFn (0, 1) := by
          simp [supportTheta, cosU_pi_div_two, sinU_pi_div_two]
        dsimp only [Δ0]; linarith
      rw [hf_eq] at hlip
      have hsq := pow_le_pow_left₀ (abs_nonneg xst) hlip 2
      rw [sq_abs, sqrtU_sq T (by nlinarith only [hsB0, hΔ0_b.1])] at hsq
      linarith
    -- Also from `nonneg_quartic_coeff_bounds_ultra`, `|A1| ≤ 7 √(A0 Γ')`
    have hq_nn : ∀ w : T.carrier,
        0 ≤ e₁'.dualCoeff0 + e₁'.dualCoeff1 * w + e₁'.dualCoeff2 * w ^ 2 +
          e₁'.dualCoeff3 * w ^ 3 + e₁'.dualCoeff4 * w ^ 4 := fun w => by
      rw [← dualQuartic_eq_poly_ultra]
      exact (dualQuartic_part1_ultra T e₁' he₁'_sub w).2.1
    have hqb := nonneg_quartic_coeff_bounds_ultra T
      e₁'.dualCoeff0 e₁'.dualCoeff1 e₁'.dualCoeff2 e₁'.dualCoeff3 e₁'.dualCoeff4 hq_nn
    set Γ' := max 0 e₁'.dualCoeff2 + 2 * sqrtU T (e₁'.dualCoeff0 * e₁'.dualCoeff4)
    have hA1_bd : |e₁'.dualCoeff1| ≤ 7 * sqrtU T (e₁'.dualCoeff0 * Γ') := hqb.2.2.2.1
    -- Express `w0 * (m11^2 / m22)` close to `1`
    have hfac_b : |w0 * (m11 ^ 2 / m22) - 1| ≤ 30 * sB := by
      have hm11_sq_lo : 1 - 6 * sB ≤ m11 ^ 2 := by nlinarith only [hm11_b.1, hsB0, hsB]
      have hm11_sq_hi : m11 ^ 2 ≤ 1 + 9 * sB := by nlinarith only [hm11_b.2, hm11_pos, hsB0, hsB]
      have hdiv_lo : 1 - 9 * sB ≤ m11 ^ 2 / m22 := by
        rw [le_div_iff₀ hm22_pos]; nlinarith only [hm11_sq_lo, hm22_b.2, hsB0, hsB]
      have hdiv_hi : m11 ^ 2 / m22 ≤ 1 + 9 * sB := by
        rw [div_le_iff₀ hm22_pos]; nlinarith only [hm11_sq_hi, hm22_b.1, hsB0, hsB]
      rw [abs_le]; constructor <;> nlinarith only [hw0_b.1, hw0_b.2, hdiv_lo, hdiv_hi, hsB0, hsB]
    -- Wait: tighten `hfac_b` to `25 * sB` using exact `1 - 2 * sB ≤ w0`? Even cleaner: `m11^2 = s22 / det`!
    have hfac_b25 : |w0 * (m11 ^ 2 / m22) - 1| ≤ 25 * sB := by
      have hm11_sq : m11 ^ 2 = e₂.s22 / e₂.det := sqrtU_sq T (div_nonneg e₂.s22_pos.le e₂.det_pos.le)
      have hm11_sq_lo : 1 - 2 * sB ≤ m11 ^ 2 := by
        rw [hm11_sq, le_div_iff₀ e₂.det_pos]; nlinarith only [hs22_2.1, hdet_2.2, hsB0, hsB]
      have hm11_sq_hi : m11 ^ 2 ≤ 1 + 6 * sB := by
        rw [hm11_sq, div_le_iff₀ e₂.det_pos]; nlinarith only [hs22_2.2, hdet_2.1, hsB0, hsB]
      have hdiv_lo : 1 - 4 * sB ≤ m11 ^ 2 / m22 := by
        rw [le_div_iff₀ hm22_pos]; nlinarith only [hm11_sq_lo, hm22_b.2, hsB0, hsB]
      have hdiv_hi : m11 ^ 2 / m22 ≤ 1 + 6 * sB := by
        rw [div_le_iff₀ hm22_pos]; nlinarith only [hm11_sq_hi, hm22_b.1, hsB0, hsB]
      rw [abs_le]; constructor <;> nlinarith only [hw0_b.1, hw0_b.2, hdiv_lo, hdiv_hi, hsB0, hsB]
    -- Bound `|e₁'.dualCoeff2 - 8 a2|` first in terms of `|xst|`
    have hA2_xst : |e₁'.dualCoeff2 - 8 * a2Edge e₁ e₂| ≤
        200 * sB * |a2Edge e₁ e₂| + 9 * a0Edge e₁ e₂ + 400 * sB * |xst| := by
      have hmain : e₁'.dualCoeff2 - 8 * a2Edge e₁ e₂ =
          8 * (w0 * (m11 ^ 2 / m22) - 1) * a2Edge e₁ e₂ +
          4 * w0 * (m11 ^ 2 / m22) * a0Edge e₁ e₂ +
          4 * Δ0 * (1 - w0) - 2 * Δ0 ^ 2 + 4 * xst ^ 2 - 8 * xst * (e₁'.s12 / w0) := by
        rw [hA2_exact, h1mR1]; ring
      have hf := abs_le.mp hfac_b25
      have hs12_div : |e₁'.s12 / w0| ≤ 45 * sB := by
        rw [abs_div, abs_of_pos hw0_pos, div_le_iff₀ hw0_pos]
        nlinarith only [hs12_1'_b, hw0_b.1, hsB0, hsB]
      have hs12d := abs_le.mp hs12_div
      have h4xst : 4 * xst ^ 2 ≤ 1600 * sB * Δ0 := by linarith only [hxst_sq]
      have h1600 : 1600 * sB * Δ0 ≤ a0Edge e₁ e₂ := by
        nlinarith only [hΔ0_b.1, hΔ0_b.2.1, hsB0, hsB]
      have hΔ0_sq : 2 * Δ0 ^ 2 ≤ a0Edge e₁ e₂ := by
        nlinarith only [hΔ0_b.1, hΔ0_b.2.1, hΔ0_b.2.2, hsB0, hsB]
      have h4Δw : 4 * Δ0 * (1 - w0) ≤ a0Edge e₁ e₂ := by
        nlinarith only [hΔ0_b.1, hΔ0_b.2.1, hw0_b.1, hw0_b.2, hsB0, hsB]
      have hmul_a0 : 4 * w0 * (m11 ^ 2 / m22) * a0Edge e₁ e₂ ≤ 5 * a0Edge e₁ e₂ := by
        nlinarith only [hf.2, ha0_nn, hsB0, hsB]
      have hmul_a0_lo : 0 ≤ 4 * w0 * (m11 ^ 2 / m22) * a0Edge e₁ e₂ := by
        nlinarith only [hf.1, ha0_nn, hsB0, hsB]
      have hterm_a2 : |8 * (w0 * (m11 ^ 2 / m22) - 1) * a2Edge e₁ e₂| ≤ 200 * sB * |a2Edge e₁ e₂| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 8)]
        nlinarith only [hfac_b25, abs_nonneg (a2Edge e₁ e₂)]
      have hterm_xst : |8 * xst * (e₁'.s12 / w0)| ≤ 360 * sB * |xst| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 8)]
        nlinarith only [hs12_div, abs_nonneg xst]
      have hta2 := abs_le.mp hterm_a2; have htx := abs_le.mp hterm_xst
      rw [hmain, abs_le]
      constructor <;> nlinarith only [hta2.1, hta2.2, htx.1, htx.2, hmul_a0, hmul_a0_lo,
        h4Δw, hΔ0_sq, h4xst, h1600, hΔ0_b.1, hw0_b.2, sq_nonneg xst, sq_nonneg Δ0, ha0_nn, hsB0, abs_nonneg xst]
    -- Now bound `400 sB |xst|` using `|A1| ≤ 7 √(A0 Γ')` and `hA2_xst`!
    -- From `hA1_exact`: `4 w0 |xst| ≤ |A1| + 4 |cx| Δ0 ≤ 7 √(A0 Γ') + 160 sB a0`
    have hxst_le : |xst| ≤ 2 * sqrtU T (e₁'.dualCoeff0 * Γ') + a0Edge e₁ e₂ := by
      have h1 : 4 * w0 * |xst| ≤ |e₁'.dualCoeff1| + 4 * |e₁'.cx| * Δ0 := by
        have heq : 4 * w0 * xst = -e₁'.dualCoeff1 - 4 * e₁'.cx * Δ0 := by linarith only [hA1_exact]
        have htri := abs_sub (-e₁'.dualCoeff1) (4 * e₁'.cx * Δ0)
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 4),
          abs_of_nonneg hΔ0_b.1] at htri
        have hlhs : |4 * w0 * xst| = 4 * w0 * |xst| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 4), abs_of_pos hw0_pos]
        linarith [heq ▸ htri]
      have hcxΔ : 4 * |e₁'.cx| * Δ0 ≤ a0Edge e₁ e₂ := by
        nlinarith only [hcx1'_b, hΔ0_b.1, hΔ0_b.2.1, hsB0, hsB]
      nlinarith only [h1, hA1_bd, hcxΔ, hw0_b.1, hsB0, hsB, abs_nonneg xst,
        sqrtU_nonneg T (e₁'.dualCoeff0 * Γ'), ha0_nn]
    -- Also `e₁'.dualCoeff2 ≤ 9 max 0 a2 + 10 a0 + 400 sB |xst|` (from `hA2_xst`!)
    -- Notice `400 sB |xst| ≤ 400 sB (2 √(A0 Γ') + a0) ≤ 800 sB √(A0 Γ') + a0`
    -- Since `800 sB √(A0 Γ') ≤ (1/2) Γ' + 320000 sB^2 A0 ≤ (1/2) Γ' + a0`, we get `Γ' ≤ 20 (max 0 a2 + √(a0 a4) + a0)`!
    have hΓ'_le : Γ' ≤ 30 * (max 0 (a2Edge e₁ e₂) + sqrtU T (a0Edge e₁ e₂ * a4Edge e₁ e₂) + a0Edge e₁ e₂) := by
      have hA2_pos_le : max 0 e₁'.dualCoeff2 ≤
          9 * max 0 (a2Edge e₁ e₂) + 9 * a0Edge e₁ e₂ + 400 * sB * |xst| := by
        apply max_le
        · have : 0 ≤ max 0 (a2Edge e₁ e₂) := le_max_left _ _
          nlinarith only [this, ha0_nn, hsB0, abs_nonneg xst]
        · have h := (abs_le.mp hA2_xst).2
          by_cases ha2 : 0 ≤ a2Edge e₁ e₂
          · rw [abs_of_nonneg ha2] at h
            rw [max_eq_right ha2]; nlinarith only [h, ha2, hsB0, hsB]
          · push Not at ha2
            rw [abs_of_neg ha2] at h
            rw [max_eq_left ha2.le]; nlinarith only [h, ha2, hsB0, hsB]
      have hA0A4_le : sqrtU T (e₁'.dualCoeff0 * e₁'.dualCoeff4) ≤
          3 * sqrtU T (a0Edge e₁ e₂ * a4Edge e₁ e₂) := by
        have hmul : e₁'.dualCoeff0 * e₁'.dualCoeff4 ≤ 9 * (a0Edge e₁ e₂ * a4Edge e₁ e₂) := by
          have h1 : e₁'.dualCoeff0 ≤ 3 * a0Edge e₁ e₂ := by nlinarith only [hA0_hi, ha0_nn, hsB0, hsB]
          have h2 : e₁'.dualCoeff4 ≤ 3 * a4Edge e₁ e₂ := by nlinarith only [hA4_hi, ha4_nn, hsB0, hsB]
          have hm := mul_le_mul h1 h2 hqb.2.1 (by linarith only [ha0_nn])
          linarith only [hm]
        calc sqrtU T (e₁'.dualCoeff0 * e₁'.dualCoeff4)
            ≤ sqrtU T (9 * (a0Edge e₁ e₂ * a4Edge e₁ e₂)) := sqrtU_le_sqrtU T hmul
          _ = sqrtU T 9 * sqrtU T (a0Edge e₁ e₂ * a4Edge e₁ e₂) := sqrtU_mul T (by norm_num)
          _ = 3 * sqrtU T (a0Edge e₁ e₂ * a4Edge e₁ e₂) := by
              have h9 : sqrtU T (9 : T.carrier) = 3 := by
                have := sqrtU_sq_eq_abs T (3 : T.carrier)
                rw [abs_of_pos (by norm_num : (0 : T.carrier) < 3)] at this
                have h32 : (3 : T.carrier) ^ 2 = 9 := by norm_num
                rwa [h32] at this
              rw [h9]
      have hΓ'_nn : 0 ≤ Γ' := by
        have h1 : 0 ≤ max 0 e₁'.dualCoeff2 := le_max_left _ _
        have h2 : 0 ≤ sqrtU T (e₁'.dualCoeff0 * e₁'.dualCoeff4) := sqrtU_nonneg _ _
        dsimp only [Γ']; linarith
      have h400_le : 400 * sB * |xst| ≤ Γ' / 2 + a0Edge e₁ e₂ := by
        have h1 : 400 * sB * |xst| ≤ 800 * sB * sqrtU T (e₁'.dualCoeff0 * Γ') + 400 * sB * a0Edge e₁ e₂ := by
          nlinarith only [hxst_le, hsB0]
        have ham' : 800 * sB * sqrtU T (e₁'.dualCoeff0 * Γ') ≤
            Γ' / 2 + 320000 * sB ^ 2 * e₁'.dualCoeff0 := by
          have h1' : 0 ≤ (sqrtU T Γ' - 800 * sB * sqrtU T e₁'.dualCoeff0) ^ 2 := sq_nonneg _
          have hmul_s : sqrtU T (e₁'.dualCoeff0 * Γ') = sqrtU T e₁'.dualCoeff0 * sqrtU T Γ' :=
            sqrtU_mul T hqb.1
          have hs1 := sqrtU_sq T hΓ'_nn; have hs2 := sqrtU_sq T hqb.1
          have hexp : (sqrtU T Γ' - 800 * sB * sqrtU T e₁'.dualCoeff0) ^ 2 =
              Γ' - 1600 * sB * sqrtU T (e₁'.dualCoeff0 * Γ') + 640000 * sB ^ 2 * e₁'.dualCoeff0 := by
            calc (sqrtU T Γ' - 800 * sB * sqrtU T e₁'.dualCoeff0) ^ 2
                = sqrtU T Γ' ^ 2 - 1600 * sB * (sqrtU T e₁'.dualCoeff0 * sqrtU T Γ') +
                    640000 * sB ^ 2 * sqrtU T e₁'.dualCoeff0 ^ 2 := by ring
              _ = Γ' - 1600 * sB * sqrtU T (e₁'.dualCoeff0 * Γ') + 640000 * sB ^ 2 * e₁'.dualCoeff0 := by
                    rw [hs1, hs2, ← hmul_s]
          linarith only [h1', hexp]
        have hsmall : 320000 * sB ^ 2 * e₁'.dualCoeff0 + 400 * sB * a0Edge e₁ e₂ ≤ a0Edge e₁ e₂ := by
          have hA0_le3 : e₁'.dualCoeff0 ≤ 3 * a0Edge e₁ e₂ := by nlinarith only [hA0_hi, ha0_nn, hsB0, hsB]
          have hs2 : 320000 * sB ^ 2 ≤ 1 / 10 := by nlinarith only [hsB0, hsB]
          have hterm : 320000 * sB ^ 2 * e₁'.dualCoeff0 ≤ (3 / 10 : T.carrier) * a0Edge e₁ e₂ := by
            nlinarith only [hs2, hA0_le3, hqb.1, ha0_nn]
          nlinarith only [hterm, ha0_nn, hsB0, hsB]
        linarith
      dsimp only [Γ'] at h400_le ⊢
      linarith only [hA2_pos_le, hA0A4_le, h400_le, le_max_left (0 : T.carrier) (a2Edge e₁ e₂),
        sqrtU_nonneg T (a0Edge e₁ e₂ * a4Edge e₁ e₂), ha0_nn]
    have h400_final : 400 * sB * |xst| ≤
        a0Edge e₁ e₂ +
          10000 * sB * sqrtU T (a0Edge e₁ e₂ * (max 0 (a2Edge e₁ e₂) + sqrtU T (a0Edge e₁ e₂ * a4Edge e₁ e₂))) := by
      set M := max 0 (a2Edge e₁ e₂) + sqrtU T (a0Edge e₁ e₂ * a4Edge e₁ e₂)
      have hM_nn : 0 ≤ M := add_nonneg (le_max_left _ _) (sqrtU_nonneg _ _)
      have hA0_le3 : e₁'.dualCoeff0 ≤ 3 * a0Edge e₁ e₂ := by nlinarith only [hA0_hi, ha0_nn, hsB0, hsB]
      have hΓ'_nn : 0 ≤ Γ' := add_nonneg (le_max_left _ _) (mul_nonneg (by norm_num) (sqrtU_nonneg _ _))
      have hprod : e₁'.dualCoeff0 * Γ' ≤ 100 * (a0Edge e₁ e₂ * M + a0Edge e₁ e₂ ^ 2) := by
        have h1 : e₁'.dualCoeff0 * Γ' ≤ (3 * a0Edge e₁ e₂) * (30 * (M + a0Edge e₁ e₂)) :=
          mul_le_mul hA0_le3 hΓ'_le hΓ'_nn (by linarith)
        nlinarith only [h1, ha0_nn, hM_nn, sq_nonneg (a0Edge e₁ e₂)]
      have hsqrt_le : sqrtU T (e₁'.dualCoeff0 * Γ') ≤ 10 * (sqrtU T (a0Edge e₁ e₂ * M) + a0Edge e₁ e₂) := by
        have hsq : 100 * (a0Edge e₁ e₂ * M + a0Edge e₁ e₂ ^ 2) ≤
            (10 * (sqrtU T (a0Edge e₁ e₂ * M) + a0Edge e₁ e₂)) ^ 2 := by
          have hs := sqrtU_sq T (mul_nonneg ha0_nn hM_nn)
          have hnn := sqrtU_nonneg T (a0Edge e₁ e₂ * M)
          nlinarith only [hs, hnn, ha0_nn]
        have hlhs : 0 ≤ sqrtU T (e₁'.dualCoeff0 * Γ') := sqrtU_nonneg _ _
        have hrhs : 0 ≤ 10 * (sqrtU T (a0Edge e₁ e₂ * M) + a0Edge e₁ e₂) :=
          mul_nonneg (by norm_num) (add_nonneg (sqrtU_nonneg _ _) ha0_nn)
        have hsq2 : sqrtU T (e₁'.dualCoeff0 * Γ') ^ 2 = e₁'.dualCoeff0 * Γ' :=
          sqrtU_sq T (mul_nonneg hqb.1 hΓ'_nn)
        nlinarith only [hprod, hsq, hlhs, hrhs, hsq2]
      have hxst2 : |xst| ≤ 20 * sqrtU T (a0Edge e₁ e₂ * M) + 21 * a0Edge e₁ e₂ := by
        linarith only [hxst_le, hsqrt_le]
      have hsmall : 400 * sB * (21 * a0Edge e₁ e₂) ≤ a0Edge e₁ e₂ := by
        nlinarith only [hsB0, hsB, ha0_nn]
      nlinarith only [hxst2, hsmall, hsB0, sqrtU_nonneg T (a0Edge e₁ e₂ * M)]
    linarith only [hA2_xst, h400_final]
  exact ⟨he₁'_sub, he₁'_near, hA0_lo, hA0_hi, hA4_lo, hA4_hi, hA2_bnd, hpull_u⟩

set_option maxHeartbeats 800000 in
/-- Lemma 4.3(1): Exact scale bound `Δ_e ≤ 20 (a₀(e) + a₂⁺(e) + a₄(e))`. -/
theorem lem_4_3_scale_bound {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (sB : T.carrier)
    (hsB0 : 0 ≤ sB) (hsB : sB ≤ (1 / 100000 : T.carrier))
    (h12 : e₁.toSet ⊆ e₂.toSet) (h2B : e₂.toSet ⊆ unitDisk2DU T)
    (hn1 : e₁.nearDisk sB) (hn2 : e₂.nearDisk sB) :
    supportMaxDiff e₁ e₂ ≤ 20 * (a0Edge e₁ e₂ + max 0 (a2Edge e₁ e₂) + a4Edge e₁ e₂) := by
  obtain ⟨he₁'_sub, he₁'_near, _, hA0_hi, _, hA4_hi, hA2_bnd, hpull_u⟩ :=
    northNorm_dualCoeffs_bridge e₁ e₂ sB hsB0 hsB h12 h2B hn1 hn2
  set e₁' := e₂.northNorm e₁
  set a0 := a0Edge e₁ e₂
  set a2 := a2Edge e₁ e₂
  set a4 := a4Edge e₁ e₂
  have ha0_nn : 0 ≤ a0 := by dsimp only [a0]; rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T e₁ e₂).mp h12 (0, 1)]
  have ha4_nn : 0 ≤ a4 := by dsimp only [a4]; rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T e₁ e₂).mp h12 (0, -1)]
  have ha2p_nn : 0 ≤ max 0 a2 := le_max_left _ _
  have hq_nn : ∀ w : T.carrier,
      0 ≤ e₁'.dualCoeff0 + e₁'.dualCoeff1 * w + e₁'.dualCoeff2 * w ^ 2 +
        e₁'.dualCoeff3 * w ^ 3 + e₁'.dualCoeff4 * w ^ 4 := fun w => by
    rw [← dualQuartic_eq_poly_ultra]
    exact (dualQuartic_part1_ultra T e₁' he₁'_sub w).2.1
  have hqb := nonneg_quartic_coeff_bounds_ultra T
    e₁'.dualCoeff0 e₁'.dualCoeff1 e₁'.dualCoeff2 e₁'.dualCoeff3 e₁'.dualCoeff4 hq_nn
  set A0 := e₁'.dualCoeff0
  set A1 := e₁'.dualCoeff1
  set A2 := e₁'.dualCoeff2
  set A3 := e₁'.dualCoeff3
  set A4 := e₁'.dualCoeff4
  set Γ := max 0 A2 + 2 * sqrtU T (A0 * A4)
  have hA0_nn : 0 ≤ A0 := hqb.1
  have hA4_nn : 0 ≤ A4 := hqb.2.1
  have hA2p_nn : 0 ≤ max 0 A2 := le_max_left _ _
  have hΓ_nn : 0 ≤ Γ := add_nonneg hA2p_nn (mul_nonneg (by norm_num) (sqrtU_nonneg _ _))
  have hQ_bound : ∀ w : T.carrier,
      e₁'.dualQuartic w ≤ (5 * A0 + 5 * A4 + 2 * max 0 A2) * (1 + w ^ 2) ^ 2 := by
    intro w
    rw [dualQuartic_eq_poly_ultra]
    have h3w : 3 * |w| ≤ (1 + w ^ 2) ^ 2 := by
      have hid : (1 + |w| ^ 2) ^ 2 - 3 * |w| =
          (|w| ^ 2 - 1 / 3) ^ 2 + (8 / 3) * (|w| - 9 / 16) ^ 2 + 13 / 288 := by ring
      have hsq : w ^ 2 = |w| ^ 2 := (sq_abs w).symm
      rw [hsq]
      nlinarith only [hid, sq_nonneg (|w| ^ 2 - 1 / 3), sq_nonneg (|w| - 9 / 16)]
    have h3w3 : 3 * |w| ^ 3 ≤ (1 + w ^ 2) ^ 2 := by
      by_cases hw : w = 0
      · simp [hw]
      · have hw_pos : 0 < |w| := abs_pos.mpr hw
        have hid : (1 + (|w|⁻¹) ^ 2) ^ 2 - 3 * |w|⁻¹ =
            ((|w|⁻¹) ^ 2 - 1 / 3) ^ 2 + (8 / 3) * (|w|⁻¹ - 9 / 16) ^ 2 + 13 / 288 := by ring
        have h1 : 3 * |w|⁻¹ ≤ (1 + (|w|⁻¹) ^ 2) ^ 2 := by
          nlinarith only [hid, sq_nonneg ((|w|⁻¹) ^ 2 - 1 / 3), sq_nonneg (|w|⁻¹ - 9 / 16)]
        have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg hw_pos.le 4)
        have hl : |w| ^ 4 * (3 * |w|⁻¹) = 3 * |w| ^ 3 := by field_simp [hw_pos.ne']
        have hr : |w| ^ 4 * (1 + (|w|⁻¹) ^ 2) ^ 2 = (1 + w ^ 2) ^ 2 := by
          rw [← sq_abs w]; field_simp [hw_pos.ne']; ring
        linarith
    have h4w2 : 4 * w ^ 2 ≤ (1 + w ^ 2) ^ 2 := by nlinarith only [sq_nonneg (w ^ 2 - 1)]
    have h1le : 1 ≤ (1 + w ^ 2) ^ 2 := by nlinarith only [sq_nonneg w]
    have hw4le : w ^ 4 ≤ (1 + w ^ 2) ^ 2 := by nlinarith only [sq_nonneg w]
    have hΓ_le : Γ ≤ max 0 A2 + A0 + A4 := by
      have hsq : sqrtU T (A0 * A4) ^ 2 = A0 * A4 := sqrtU_sq T (mul_nonneg hA0_nn hA4_nn)
      have ham : 2 * sqrtU T (A0 * A4) ≤ A0 + A4 := by
        nlinarith only [hsq, sq_nonneg (A0 - A4), hA0_nn, hA4_nn, sqrtU_nonneg T (A0 * A4)]
      dsimp only [Γ]; linarith
    have hA1w : A1 * w ≤ ((7 / 3 : T.carrier) * (A0 + Γ / 4)) * (1 + w ^ 2) ^ 2 := by
      have h1 : A1 * w ≤ |A1| * |w| := by rw [← abs_mul]; exact le_abs_self _
      have h2 : |A1| ≤ 7 * (A0 + Γ / 4) := by
        have hsq : sqrtU T (A0 * Γ) ^ 2 = A0 * Γ := sqrtU_sq T (mul_nonneg hA0_nn hΓ_nn)
        have ham : sqrtU T (A0 * Γ) ≤ A0 + Γ / 4 := by
          nlinarith only [hsq, sq_nonneg (A0 - Γ / 4), hA0_nn, hΓ_nn, sqrtU_nonneg T (A0 * Γ)]
        linarith only [hqb.2.2.2.1, ham]
      nlinarith only [h1, h2, h3w, abs_nonneg w, hA0_nn, hΓ_nn]
    have hA3w : A3 * w ^ 3 ≤ ((8 / 3 : T.carrier) * (A4 + Γ / 4)) * (1 + w ^ 2) ^ 2 := by
      have h1 : A3 * w ^ 3 ≤ |A3| * |w| ^ 3 := by
        calc A3 * w ^ 3 ≤ |A3 * w ^ 3| := le_abs_self _
          _ = |A3| * |w| ^ 3 := by rw [abs_mul, abs_pow]
      have h2 : |A3| ≤ 8 * (A4 + Γ / 4) := by
        have hsq : sqrtU T (A4 * Γ) ^ 2 = A4 * Γ := sqrtU_sq T (mul_nonneg hA4_nn hΓ_nn)
        have ham : sqrtU T (A4 * Γ) ≤ A4 + Γ / 4 := by
          nlinarith only [hsq, sq_nonneg (A4 - Γ / 4), hA4_nn, hΓ_nn, sqrtU_nonneg T (A4 * Γ)]
        linarith only [hqb.2.2.2.2, ham]
      nlinarith only [h1, h2, h3w3, pow_nonneg (abs_nonneg w) 3, hA4_nn, hΓ_nn]
    have hA2w : A2 * w ^ 2 ≤ ((1 / 4 : T.carrier) * max 0 A2) * (1 + w ^ 2) ^ 2 := by
      have h1 : A2 * w ^ 2 ≤ max 0 A2 * w ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg w)
      nlinarith only [h1, h4w2, hA2p_nn]
    have hA0w : A0 ≤ A0 * (1 + w ^ 2) ^ 2 := by nlinarith only [h1le, hA0_nn]
    have hA4w : A4 * w ^ 4 ≤ A4 * (1 + w ^ 2) ^ 2 := by nlinarith only [hw4le, hA4_nn]
    have hsum : A0 + A1 * w + A2 * w ^ 2 + A3 * w ^ 3 + A4 * w ^ 4 ≤
        (A0 + (7 / 3) * (A0 + Γ / 4) + (1 / 4) * max 0 A2 + (8 / 3) * (A4 + Γ / 4) + A4) *
          (1 + w ^ 2) ^ 2 := by
      linarith only [hA0w, hA1w, hA2w, hA3w, hA4w]
    have hcoeff : A0 + (7 / 3) * (A0 + Γ / 4) + (1 / 4) * max 0 A2 + (8 / 3) * (A4 + Γ / 4) + A4 ≤
        5 * A0 + 5 * A4 + 2 * max 0 A2 := by
      linarith only [hΓ_le, hA0_nn, hA4_nn, hA2p_nn]
    have hpos : 0 ≤ (1 + w ^ 2) ^ 2 := sq_nonneg _
    nlinarith only [hsum, hcoeff, hpos]
  have hmax'_le : supportMaxDiff e₁' (unitDisk T) ≤ 3 * A0 + 3 * A4 + (11 / 10 : T.carrier) * max 0 A2 := by
    obtain ⟨θ, hθ⟩ := exists_eq_supportMaxDiff e₁' (unitDisk T)
    rw [← hθ]
    set u := (cosU T θ, sinU T θ)
    have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := cosU_sq_add_sinU_sq T θ
    have hu1 : (unitDisk T).supportTheta θ = 1 := by
      simp [supportTheta, unitDisk, supportFn, halfWidth, quadForm, cosU_sq_add_sinU_sq, sqrtU_one]
    rw [hu1]
    change 1 - e₁'.supportFn u ≤ _
    by_cases hsouth : u = (0, -1)
    · rw [hsouth]
      have hA4_fac : A4 = (1 - e₁'.supportFn (0, -1)) * (1 + e₁'.supportFn (0, 1)) := by
        have hw1 : e₁'.halfWidth (0, 1) = sqrtU T e₁'.s22 := by simp [halfWidth, quadForm]
        have hw2 : e₁'.halfWidth (0, -1) = sqrtU T e₁'.s22 := by simp [halfWidth, quadForm]
        have hsq := sqrtU_sq T e₁'.s22_pos.le
        dsimp only [A4, ShapeEllipseU.dualCoeff4, supportFn]; rw [hw1, hw2]; nlinarith only [hsq]
      have hnp : 1 - 20 * sB ≤ e₁'.supportFn (0, 1) := by
        have h := (abs_le.mp (he₁'_near (piU T / 2))).1
        have heq : e₁'.supportTheta (piU T / 2) = e₁'.supportFn (0, 1) := by
          simp [supportTheta, cosU_pi_div_two, sinU_pi_div_two]
        linarith
      have hnn : 0 ≤ 1 - e₁'.supportFn (0, -1) := by
        have hle := (subset_iff_supportFn_le T e₁' (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, -1)
        have h1 : (unitDisk T).supportFn (0, -1) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
        linarith
      nlinarith only [hA4_fac, hnp, hnn, hsB0, hsB, hA0_nn, hA2p_nn]
    · set w := u.1 / (1 + u.2)
      have huw : uStereoU T w = u := (uStereoU_eq_of_ne_south hu hsouth).2
      have hfac := (dualQuartic_part1_ultra T e₁' he₁'_sub w).1
      rw [huw] at hfac
      have hneg_u : (-u.1) ^ 2 + (-u.2) ^ 2 = 1 := by linarith
      obtain ⟨α, hc, hs⟩ := exists_cosU_sinU T (-u.1, -u.2) hneg_u
      have hD_lo : (19 / 10 : T.carrier) ≤ 1 + e₁'.supportFn (-u.1, -u.2) := by
        have h := (abs_le.mp (he₁'_near α)).1
        have heq : e₁'.supportFn (-u.1, -u.2) = e₁'.supportTheta α := by rw [supportTheta, hc, hs]
        linarith only [h, heq, hsB0, hsB]
      have hgap_nn : 0 ≤ 1 - e₁'.supportFn u := by
        have hle := (subset_iff_supportFn_le T e₁' (unitDisk T)).mp (by rwa [unitDisk_toSet]) u
        have h1 : (unitDisk T).supportFn u = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, hu, sqrtU_one]
        linarith
      have hQ := hQ_bound w
      rw [hfac] at hQ
      have h1w2_pos : (0 : T.carrier) < (1 + w ^ 2) ^ 2 := by positivity
      have hstep : (19 / 10 : T.carrier) * (1 - e₁'.supportFn u) ≤ 5 * A0 + 5 * A4 + 2 * max 0 A2 := by
        have h1 : (1 + w ^ 2) ^ 2 * ((19 / 10) * (1 - e₁'.supportFn u)) ≤
            (1 + w ^ 2) ^ 2 * (1 - e₁'.supportFn u) * (1 + e₁'.supportFn (-u.1, -u.2)) := by
          have hmul := mul_le_mul_of_nonneg_left hD_lo (mul_nonneg h1w2_pos.le hgap_nn)
          linarith only [hmul]
        nlinarith only [h1, hQ, h1w2_pos]
      linarith only [hstep, hA0_nn, hA4_nn, hA2p_nn]
  have hA2p_le : max 0 A2 ≤ (82 / 10 : T.carrier) * max 0 a2 + 11 * a0 + (1 / 10 : T.carrier) * a4 := by
    apply max_le
    · linarith only [ha0_nn, ha2p_nn, ha4_nn]
    · have h := (abs_le.mp hA2_bnd).2
      have hsqrt_am : sqrtU T (a0 * (max 0 a2 + sqrtU T (a0 * a4))) ≤
          a0 + max 0 a2 + a4 := by
        have h1 : sqrtU T (a0 * a4) ≤ a0 + a4 := by
          have hs := sqrtU_sq T (mul_nonneg ha0_nn ha4_nn)
          nlinarith only [hs, sq_nonneg (a0 - a4), ha0_nn, ha4_nn, sqrtU_nonneg T (a0 * a4)]
        have h2 : a0 * (max 0 a2 + sqrtU T (a0 * a4)) ≤ (a0 + max 0 a2 + a4) ^ 2 := by
          nlinarith only [h1, ha0_nn, ha2p_nn, ha4_nn]
        have hs2 := sqrtU_sq T (mul_nonneg ha0_nn (add_nonneg ha2p_nn (sqrtU_nonneg T (a0 * a4))))
        have hnn2 := sqrtU_nonneg T (a0 * (max 0 a2 + sqrtU T (a0 * a4)))
        nlinarith only [h2, hs2, hnn2, ha0_nn, ha2p_nn, ha4_nn]
      have h10000 : 10000 * sB * sqrtU T (a0 * (max 0 a2 + sqrtU T (a0 * a4))) ≤
          (1 / 10 : T.carrier) * (a0 + max 0 a2 + a4) := by
        nlinarith only [hsqrt_am, hsB0, hsB, sqrtU_nonneg T (a0 * (max 0 a2 + sqrtU T (a0 * a4)))]
      by_cases ha2 : 0 ≤ a2
      · rw [abs_of_nonneg ha2, max_eq_right ha2] at h; rw [max_eq_right ha2] at h10000 ⊢
        change A2 - 8 * a2 ≤ _ at h
        nlinarith only [h, h10000, ha2, hsB0, hsB, ha0_nn, ha4_nn]
      · push Not at ha2
        rw [abs_of_neg ha2, max_eq_left ha2.le] at h; rw [max_eq_left ha2.le] at h10000 ⊢
        change A2 - 8 * a2 ≤ _ at h
        nlinarith only [h, h10000, ha2, hsB0, hsB, ha0_nn, ha4_nn]
  obtain ⟨θ, hθ⟩ := exists_eq_supportMaxDiff e₁ e₂
  rw [← hθ]
  have h1 := hpull_u (cosU T θ, sinU T θ) (cosU_sq_add_sinU_sq T θ)
  have hmax'_nn : 0 ≤ supportMaxDiff e₁' (unitDisk T) :=
    supportMaxDiff_nonneg (by rwa [unitDisk_toSet])
  have hcomb : supportMaxDiff e₁' (unitDisk T) ≤ 19 * (a0 + max 0 a2 + a4) := by
    have hA0_le : A0 ≤ (21 / 10 : T.carrier) * a0 := by nlinarith only [hA0_hi, ha0_nn, hsB0, hsB]
    have hA4_le : A4 ≤ (21 / 10 : T.carrier) * a4 := by nlinarith only [hA4_hi, ha4_nn, hsB0, hsB]
    linarith only [hmax'_le, hA0_le, hA4_le, hA2p_le, ha0_nn, ha2p_nn, ha4_nn]
  change e₂.supportFn (cosU T θ, sinU T θ) - e₁.supportFn (cosU T θ, sinU T θ) ≤ _
  nlinarith only [h1, hcomb, hmax'_nn, hsB0, hsB, ha0_nn, ha2p_nn, ha4_nn]

/-- Lemma 4.3(2): Exact `Δ_e`-scaled derivative bounds over every `T : UltraTree`. -/
theorem lem_4_3_deriv_bounds {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (sB : T.carrier)
    (hsB0 : 0 ≤ sB) (hsB : sB ≤ (1 / 100000 : T.carrier))
    (h12 : e₁.toSet ⊆ e₂.toSet) (h2B : e₂.toSet ⊆ unitDisk2DU T)
    (hn1 : e₁.nearDisk sB) (hn2 : e₂.nearDisk sB) :
    let Δ := supportMaxDiff e₁ e₂
    let a0 := a0Edge e₁ e₂
    let a1 := a1Edge e₁ e₂
    let a2 := a2Edge e₁ e₂
    (∀ θ : T.carrier, |e₂.supportDeriv4 θ - e₁.supportDeriv4 θ| ≤ 400 * Δ) ∧
    |a1| ≤ 25 * sqrtU T (a0 * (max 0 a2 + sqrtU T (a0 * Δ))) ∧
    |npDiff3 e₁ e₂ 0| ≤ 400 * sqrtU T (Δ * (max 0 a2 + sqrtU T (a0 * Δ))) := by
  set Δ := supportMaxDiff e₁ e₂
  set a0 := a0Edge e₁ e₂
  set a1 := a1Edge e₁ e₂
  set a2 := a2Edge e₁ e₂
  set f3 := npDiff3 e₁ e₂ 0
  have hΔ0 : 0 ≤ Δ := supportMaxDiff_nonneg h12
  have ha0_nn : 0 ≤ a0 := by dsimp only [a0]; rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T e₁ e₂).mp h12 (0, 1)]
  have hd4_120 : ∀ θ : T.carrier, |e₂.supportDeriv4 θ - e₁.supportDeriv4 θ| ≤ 120 * Δ := fun θ =>
    (nearDisk_deriv4_le_scale e₁ e₂ sB hsB0 (by linarith) h12 h2B hn1 hn2 θ).2
  have hd4_400 : ∀ θ : T.carrier, |e₂.supportDeriv4 θ - e₁.supportDeriv4 θ| ≤ 400 * Δ := fun θ => by
    linarith [hd4_120 θ, hΔ0]
  have hpoly_nn : ∀ R : T.carrier,
      0 ≤ a0 + a1 * R + a2 * R ^ 2 + (f3 / 6) * R ^ 3 + (5 * Δ) * R ^ 4 := by
    intro R
    set a := min (piU T / 2) (piU T / 2 + R)
    set b := max (piU T / 2) (piU T / 2 + R)
    have ht := taylor4_boundsU T e₁ e₂ (a := a) (b := b) (M := 120 * Δ)
      (fun θ _ _ => hd4_120 θ) (min_le_left _ _) (le_max_left _ _) (min_le_right _ _) (le_max_right _ _)
    have hnn : 0 ≤ e₂.supportTheta (piU T / 2 + R) - e₁.supportTheta (piU T / 2 + R) := by
      linarith [(subset_iff_supportTheta_le T e₁ e₂).mp h12 (piU T / 2 + R)]
    have hdiff : (piU T / 2 + R) - piU T / 2 = R := by ring
    dsimp only at ht
    rw [hdiff] at ht
    have hhi := (abs_le.mp ht).2
    have h5 : 120 * Δ / 24 = 5 * Δ := by ring
    rw [h5] at hhi
    have ha0' : e₂.supportTheta (piU T / 2) - e₁.supportTheta (piU T / 2) = a0 := by
      simp [a0, a0Edge, npDiff]
    have ha1' : e₂.supportDeriv1 (piU T / 2) - e₁.supportDeriv1 (piU T / 2) = a1 := by
      simp [a1, a1Edge, npDiff1]
    have ha2' : (e₂.supportDeriv2 (piU T / 2) - e₁.supportDeriv2 (piU T / 2)) / 2 = a2 := by
      simp [a2, a2Edge, npDiff2]
    have hf3' : e₂.supportDeriv3 (piU T / 2) - e₁.supportDeriv3 (piU T / 2) = f3 := by
      simp [f3, npDiff3]
    rw [ha0', ha1', ha2', hf3'] at hhi
    linarith
  have hqb := nonneg_quartic_coeff_bounds_ultra T a0 a1 a2 (f3 / 6) (5 * Δ) hpoly_nn
  set Γ := max 0 a2 + 2 * sqrtU T (a0 * (5 * Δ))
  set B := max 0 a2 + sqrtU T (a0 * Δ)
  have hB_nn : 0 ≤ B := add_nonneg (le_max_left _ _) (sqrtU_nonneg _ _)
  have hsqrt5 : sqrtU T (5 : T.carrier) ≤ 5 / 2 := by
    have hsq := sqrtU_sq T (by norm_num : (0 : T.carrier) ≤ 5)
    nlinarith only [hsq, sqrtU_nonneg T (5 : T.carrier)]
  have hΓ_le : Γ ≤ 5 * B := by
    have h5 : sqrtU T (a0 * (5 * Δ)) ≤ (5 / 2 : T.carrier) * sqrtU T (a0 * Δ) := by
      have hmul : a0 * (5 * Δ) = 5 * (a0 * Δ) := by ring
      rw [hmul, sqrtU_mul T (by norm_num : (0 : T.carrier) ≤ 5)]
      nlinarith only [hsqrt5, sqrtU_nonneg T (a0 * Δ)]
    dsimp only [Γ, B]; linarith only [h5, le_max_left (0 : T.carrier) a2]
  have ha1_bd : |a1| ≤ 25 * sqrtU T (a0 * B) := by
    have h1 := hqb.2.2.2.1
    have h2 : sqrtU T (a0 * Γ) ≤ sqrtU T (5 * (a0 * B)) := by
      apply sqrtU_le_sqrtU; nlinarith only [hΓ_le, ha0_nn]
    rw [sqrtU_mul T (by norm_num : (0 : T.carrier) ≤ 5)] at h2
    nlinarith only [h1, h2, hsqrt5, sqrtU_nonneg T (a0 * B)]
  have hf3_bd : |f3| ≤ 400 * sqrtU T (Δ * B) := by
    have h1 := hqb.2.2.2.2
    rw [abs_div, abs_of_pos (by norm_num : (0 : T.carrier) < 6)] at h1
    have h2 : sqrtU T ((5 * Δ) * Γ) ≤ sqrtU T (25 * (Δ * B)) := by
      apply sqrtU_le_sqrtU; nlinarith only [hΓ_le, hΔ0]
    rw [sqrtU_mul T (by norm_num : (0 : T.carrier) ≤ 25)] at h2
    have hs25 : sqrtU T (25 : T.carrier) = 5 := by
      have := sqrtU_sq_eq_abs T (5 : T.carrier)
      rw [abs_of_pos (by norm_num : (0 : T.carrier) < 5)] at this
      have h52 : (5 : T.carrier) ^ 2 = 25 := by norm_num
      rwa [h52] at this
    rw [hs25] at h2
    nlinarith only [h1, h2, sqrtU_nonneg T (Δ * B)]
  exact ⟨hd4_400, ha1_bd, hf3_bd⟩

set_option maxHeartbeats 800000 in
/-- Lemma 4.3(3a)--(3b): Quadratic-basin convexity and unique minimizer `c_quad(e)`. -/
theorem lem_4_3_quad_basin {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (sB : T.carrier)
    (hsB0 : 0 ≤ sB) (hsB : sB ≤ (1 / 100000 : T.carrier))
    (h12 : e₁.toSet ⊆ e₂.toSet) (h2B : e₂.toSet ⊆ unitDisk2DU T)
    (hn1 : e₁.nearDisk sB) (hn2 : e₂.nearDisk sB)
    (ha2_pos : 0 < a2Edge e₁ e₂)
    (hdom : a0Edge e₁ e₂ * supportMaxDiff e₁ e₂ ≤ (1 / 10 ^ 10 : T.carrier) * a2Edge e₁ e₂ ^ 2) :
    let Δ := supportMaxDiff e₁ e₂
    let a0 := a0Edge e₁ e₂
    let a1 := a1Edge e₁ e₂
    let a2 := a2Edge e₁ e₂
    let ρΔ := sqrtU T (a2 / Δ)
    let r_e := ρΔ / 1000
    0 < Δ ∧ 0 < ρΔ ∧
    (∀ φ : T.carrier, -r_e ≤ φ → φ ≤ r_e → a2 < npDiff2 e₁ e₂ φ ∧ npDiff2 e₁ e₂ φ < 3 * a2) ∧
    |a1| ≤ 6 * sqrtU T (a0 * a2) ∧
    ∃ c_q : T.carrier,
      -r_e < c_q ∧ c_q < r_e ∧
      npDiff1 e₁ e₂ c_q = 0 ∧
      |c_q| ≤ 6 * sqrtU T (a0 / a2) ∧
      |c_q| ≤ (6 / 100 : T.carrier) * r_e ∧
      (∀ c' : T.carrier, -r_e ≤ c' → c' ≤ r_e → npDiff1 e₁ e₂ c' = 0 → c' = c_q) ∧
      (∀ φ : T.carrier, -r_e ≤ φ → φ ≤ r_e →
        npDiff e₁ e₂ c_q + (a2 / 2) * (φ - c_q) ^ 2 ≤ npDiff e₁ e₂ φ ∧
        npDiff e₁ e₂ φ ≤ npDiff e₁ e₂ c_q + (3 / 2 : T.carrier) * a2 * (φ - c_q) ^ 2) := by
  set Δ := supportMaxDiff e₁ e₂
  set a0 := a0Edge e₁ e₂
  set a1 := a1Edge e₁ e₂
  set a2 := a2Edge e₁ e₂
  have ha0_nn : 0 ≤ a0 := by dsimp only [a0]; rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T e₁ e₂).mp h12 (0, 1)]
  have hΔ_pos : 0 < Δ := by
    have h2 := (nearDisk_deriv4_le_scale e₁ e₂ sB hsB0 (by linarith) h12 h2B hn1 hn2 (piU T / 2)).1
    have h2a2 : npDiff2 e₁ e₂ 0 = 2 * a2 := by unfold a2 a2Edge; ring
    have heq : e₂.supportDeriv2 (piU T / 2) - e₁.supportDeriv2 (piU T / 2) = 2 * a2 := by
      simpa [npDiff2] using h2a2
    rw [heq, abs_of_pos (by linarith)] at h2
    linarith
  set ρΔ := sqrtU T (a2 / Δ)
  set r_e := ρΔ / 1000
  have hρΔ_pos : 0 < ρΔ := sqrtU_pos T (div_pos ha2_pos hΔ_pos)
  have hr_pos : 0 < r_e := div_pos hρΔ_pos (by norm_num)
  have hρΔ_sq : ρΔ ^ 2 = a2 / Δ := sqrtU_sq T (div_nonneg ha2_pos.le hΔ_pos.le)
  have hderiv := lem_4_3_deriv_bounds e₁ e₂ sB hsB0 hsB h12 h2B hn1 hn2
  have hsqrt_dom : sqrtU T (a0 * Δ) ≤ (1 / 10 ^ 5 : T.carrier) * a2 := by
    have hsq := sqrtU_sq T (mul_nonneg ha0_nn hΔ_pos.le)
    have hnn := sqrtU_nonneg T (a0 * Δ)
    nlinarith only [hdom, hsq, hnn, ha2_pos]
  have hf3_bd : |npDiff3 e₁ e₂ 0| ≤ 401 * sqrtU T (Δ * a2) := by
    have h1 := hderiv.2.2
    rw [max_eq_right ha2_pos.le] at h1
    have h2 : Δ * (a2 + sqrtU T (a0 * Δ)) ≤ (401 / 400 : T.carrier) ^ 2 * (Δ * a2) := by
      nlinarith only [hsqrt_dom, hΔ_pos, ha2_pos]
    have h3 : sqrtU T (Δ * (a2 + sqrtU T (a0 * Δ))) ≤ (401 / 400 : T.carrier) * sqrtU T (Δ * a2) := by
      calc sqrtU T (Δ * (a2 + sqrtU T (a0 * Δ)))
          ≤ sqrtU T ((401 / 400 : T.carrier) ^ 2 * (Δ * a2)) := sqrtU_le_sqrtU T h2
        _ = sqrtU T ((401 / 400 : T.carrier) ^ 2) * sqrtU T (Δ * a2) := sqrtU_mul T (by positivity)
        _ = (401 / 400 : T.carrier) * sqrtU T (Δ * a2) := by
            rw [sqrtU_sq_eq_abs, abs_of_pos (by norm_num : (0 : T.carrier) < 401 / 400)]
    nlinarith only [h1, h3]
  have h3a : ∀ φ : T.carrier, -r_e ≤ φ → φ ≤ r_e → a2 < npDiff2 e₁ e₂ φ ∧ npDiff2 e₁ e₂ φ < 3 * a2 := by
    intro φ hlo hhi
    have ht := taylor2_deriv2_boundsU T e₁ e₂ (a := piU T / 2 - r_e) (b := piU T / 2 + r_e)
      (M := 400 * Δ) (fun θ _ _ => hderiv.1 θ) (θ₁ := piU T / 2) (θ₂ := piU T / 2 + φ)
      (by linarith) (by linarith) (by linarith) (by linarith)
    dsimp only at ht
    rw [show (piU T / 2 + φ) - piU T / 2 = φ by ring] at ht
    have h20 : e₂.supportDeriv2 (piU T / 2) - e₁.supportDeriv2 (piU T / 2) = 2 * a2 := by
      unfold a2 a2Edge npDiff2; simp; ring
    have h30 : e₂.supportDeriv3 (piU T / 2) - e₁.supportDeriv3 (piU T / 2) = npDiff3 e₁ e₂ 0 := by
      simp [npDiff3]
    rw [h20, h30] at ht
    have hφ_abs : |φ| ≤ r_e := abs_le.mpr ⟨hlo, hhi⟩
    have hprod_sr : sqrtU T (Δ * a2) * ρΔ = a2 := by
      rw [← sqrtU_mul T (mul_nonneg hΔ_pos.le ha2_pos.le)]
      have hmul : Δ * a2 * (a2 / Δ) = a2 ^ 2 := by field_simp [hΔ_pos.ne']
      rw [hmul, sqrtU_sq_eq_abs, abs_of_pos ha2_pos]
    have hterm1 : |npDiff3 e₁ e₂ 0 * φ| ≤ (401 / 1000 : T.carrier) * a2 := by
      rw [abs_mul]
      have h1 : |npDiff3 e₁ e₂ 0| * |φ| ≤ (401 * sqrtU T (Δ * a2)) * r_e :=
        mul_le_mul hf3_bd hφ_abs (abs_nonneg φ) (mul_nonneg (by norm_num) (sqrtU_nonneg _ _))
      have h2 : (401 * sqrtU T (Δ * a2)) * r_e = (401 / 1000 : T.carrier) * (sqrtU T (Δ * a2) * ρΔ) := by
        dsimp only [r_e]; ring
      rw [h2, hprod_sr] at h1; exact h1
    have hterm2 : 400 * Δ / 2 * φ ^ 2 ≤ (2 / 10000 : T.carrier) * a2 := by
      have hsq : φ ^ 2 ≤ r_e ^ 2 := by rw [← sq_abs φ]; exact pow_le_pow_left₀ (abs_nonneg φ) hφ_abs 2
      have hr2 : 200 * Δ * r_e ^ 2 = (2 / 10000 : T.carrier) * a2 := by
        dsimp only [r_e]; rw [div_pow, hρΔ_sq]; field_simp [hΔ_pos.ne']; ring
      nlinarith only [hsq, hr2, hΔ_pos]
    have htri := abs_le.mp ht
    have ht1 := abs_le.mp hterm1
    change a2 < e₂.supportDeriv2 (piU T / 2 + φ) - e₁.supportDeriv2 (piU T / 2 + φ) ∧
      e₂.supportDeriv2 (piU T / 2 + φ) - e₁.supportDeriv2 (piU T / 2 + φ) < 3 * a2
    constructor <;> linarith only [htri.1, htri.2, ht1.1, ht1.2, hterm2, ha2_pos]
  have ht2 : ∀ {φ₁ φ₂ : T.carrier}, -r_e ≤ φ₁ → φ₁ ≤ r_e → -r_e ≤ φ₂ → φ₂ ≤ r_e →
      npDiff e₁ e₂ φ₁ + npDiff1 e₁ e₂ φ₁ * (φ₂ - φ₁) + (a2 / 2) * (φ₂ - φ₁) ^ 2 ≤ npDiff e₁ e₂ φ₂ ∧
      npDiff e₁ e₂ φ₂ ≤ npDiff e₁ e₂ φ₁ + npDiff1 e₁ e₂ φ₁ * (φ₂ - φ₁) + (3 * a2 / 2) * (φ₂ - φ₁) ^ 2 := by
    intro φ₁ φ₂ h1l h1h h2l h2h
    have h := taylor2_boundsU T e₁ e₂ (a := piU T / 2 - r_e) (b := piU T / 2 + r_e)
      (m := a2) (M := 3 * a2) (fun θ hlo hhi => by
        have h' := h3a (θ - piU T / 2) (by linarith) (by linarith)
        have hrw : piU T / 2 + (θ - piU T / 2) = θ := by ring
        unfold npDiff2 at h'; rw [hrw] at h'
        exact ⟨h'.1.le, h'.2.le⟩)
      (θ₁ := piU T / 2 + φ₁) (θ₂ := piU T / 2 + φ₂)
      (by linarith) (by linarith) (by linarith) (by linarith)
    dsimp only at h
    rw [show (piU T / 2 + φ₂) - (piU T / 2 + φ₁) = φ₂ - φ₁ by ring] at h
    exact h
  have hsqrt_a0a2 : sqrtU T (a0 / a2) ≤ (1 / 100 : T.carrier) * r_e := by
    have h1 : a0 / a2 ≤ (1 / 10 ^ 10 : T.carrier) * (a2 / Δ) := by
      rw [div_le_iff₀ ha2_pos]
      have h3 : (1 / 10 ^ 10 : T.carrier) * (a2 / Δ) * a2 = (1 / 10 ^ 10 : T.carrier) * a2 ^ 2 / Δ := by
        field_simp [hΔ_pos.ne']
      rw [h3, le_div_iff₀ hΔ_pos]; exact hdom
    have h2 : sqrtU T (a0 / a2) ≤ (1 / 10 ^ 5 : T.carrier) * ρΔ := by
      calc sqrtU T (a0 / a2) ≤ sqrtU T ((1 / 10 ^ 10 : T.carrier) * (a2 / Δ)) := sqrtU_le_sqrtU T h1
        _ = sqrtU T (1 / 10 ^ 10 : T.carrier) * ρΔ := sqrtU_mul T (by positivity)
        _ = (1 / 10 ^ 5 : T.carrier) * ρΔ := by
            have h10 : (1 / 10 ^ 10 : T.carrier) = (1 / 10 ^ 5 : T.carrier) ^ 2 := by norm_num
            rw [h10, sqrtU_sq_eq_abs, abs_of_pos (by norm_num : (0 : T.carrier) < 1 / 10 ^ 5)]
    dsimp only [r_e]; linarith only [h2, hρΔ_pos]
  have ha1_le : |a1| ≤ 6 * sqrtU T (a0 * a2) := by
    by_cases ha0_z : a0 = 0
    · rw [ha0_z, zero_mul, sqrtU_zero, mul_zero]
      by_contra hne
      have ha1_pos : 0 < |a1| := lt_of_not_ge hne
      set t := min r_e (|a1| / (3 * a2))
      have ht_pos : 0 < t := lt_min hr_pos (div_pos ha1_pos (by linarith))
      have ht_le_r : t ≤ r_e := min_le_left _ _
      have ht_le_a : t ≤ |a1| / (3 * a2) := min_le_right _ _
      set s := if 0 ≤ a1 then -t else t
      have hs_lo : -r_e ≤ s := by dsimp only [s]; split_ifs <;> linarith
      have hs_hi : s ≤ r_e := by dsimp only [s]; split_ifs <;> linarith
      have hup := (ht2 (φ₁ := 0) (φ₂ := s) (by linarith) (by linarith) hs_lo hs_hi).2
      have hnn : 0 ≤ npDiff e₁ e₂ s := by
        unfold npDiff; linarith [(subset_iff_supportTheta_le T e₁ e₂).mp h12 (piU T / 2 + s)]
      have hs_prod : a1 * s = -(|a1| * t) := by
        dsimp only [s]; split_ifs with h
        · rw [abs_of_nonneg h]; ring
        · push Not at h; rw [abs_of_neg h]; ring
      have hs_sq : s ^ 2 = t ^ 2 := by dsimp only [s]; split_ifs <;> ring
      have h3t : (3 * a2 / 2) * t ^ 2 ≤ (1 / 2 : T.carrier) * |a1| * t := by
        have hmul : t * (3 * a2) ≤ |a1| := (le_div_iff₀ (by linarith)).mp ht_le_a
        nlinarith only [hmul, ht_pos]
      have hup' : npDiff e₁ e₂ s ≤ a0 + a1 * (s - 0) + (3 * a2 / 2) * (s - 0) ^ 2 := hup
      rw [sub_zero, ha0_z, zero_add, hs_prod, hs_sq] at hup'
      nlinarith only [hnn, hup', h3t, ha1_pos, ht_pos]
    · have ha0_pos : 0 < a0 := lt_of_le_of_ne ha0_nn (Ne.symm ha0_z)
      set t := sqrtU T (2 * a0 / (3 * a2))
      have ht_pos : 0 < t := sqrtU_pos T (div_pos (by linarith) (by linarith))
      have ht_sq : t ^ 2 = 2 * a0 / (3 * a2) := sqrtU_sq T (div_nonneg (by linarith) (by linarith))
      have ht_le_r : t ≤ r_e := by
        have h1 : 2 * a0 / (3 * a2) ≤ a0 / a2 := by
          rw [div_le_div_iff₀ (by linarith) ha2_pos]; nlinarith only [ha0_pos, ha2_pos]
        exact le_trans (sqrtU_le_sqrtU T h1) (by linarith only [hsqrt_a0a2, hr_pos])
      set s := if 0 ≤ a1 then -t else t
      have hs_lo : -r_e ≤ s := by dsimp only [s]; split_ifs <;> linarith
      have hs_hi : s ≤ r_e := by dsimp only [s]; split_ifs <;> linarith
      have hup := (ht2 (φ₁ := 0) (φ₂ := s) (by linarith) (by linarith) hs_lo hs_hi).2
      have hnn : 0 ≤ npDiff e₁ e₂ s := by
        unfold npDiff; linarith [(subset_iff_supportTheta_le T e₁ e₂).mp h12 (piU T / 2 + s)]
      have hs_prod : a1 * s = -(|a1| * t) := by
        dsimp only [s]; split_ifs with h
        · rw [abs_of_nonneg h]; ring
        · push Not at h; rw [abs_of_neg h]; ring
      have hs_sq : s ^ 2 = t ^ 2 := by dsimp only [s]; split_ifs <;> ring
      have hup' : npDiff e₁ e₂ s ≤ a0 + a1 * (s - 0) + (3 * a2 / 2) * (s - 0) ^ 2 := hup
      rw [sub_zero, hs_prod, hs_sq, ht_sq] at hup'
      have hsimp : (3 * a2 / 2) * (2 * a0 / (3 * a2)) = a0 := by field_simp [ha2_pos.ne']
      rw [hsimp] at hup'
      have hle_2a0 : |a1| * t ≤ 2 * a0 := by linarith only [hnn, hup']
      have hsq_le : |a1| ^ 2 * t ^ 2 ≤ (2 * a0) ^ 2 := by
        have : (|a1| * t) ^ 2 ≤ (2 * a0) ^ 2 := pow_le_pow_left₀ (by positivity) hle_2a0 2
        linarith
      rw [ht_sq] at hsq_le
      have ha1_sq : |a1| ^ 2 ≤ 6 * (a0 * a2) := by
        have hmul := mul_le_mul_of_nonneg_right hsq_le (by linarith : (0 : T.carrier) ≤ 3 * a2)
        have hl : |a1| ^ 2 * (2 * a0 / (3 * a2)) * (3 * a2) = (2 * a0) * |a1| ^ 2 := by
          field_simp [ha2_pos.ne']
        have hr : (2 * a0) ^ 2 * (3 * a2) = (2 * a0) * (6 * (a0 * a2)) := by ring
        rw [hl, hr] at hmul
        nlinarith only [hmul, ha0_pos]
      have h6sq : (6 * sqrtU T (a0 * a2)) ^ 2 = 36 * (a0 * a2) := by
        rw [mul_pow, sqrtU_sq T (mul_nonneg ha0_pos.le ha2_pos.le)]; ring
      nlinarith only [ha1_sq, h6sq, abs_nonneg a1, sqrtU_nonneg T (a0 * a2), ha0_pos, ha2_pos]
  obtain ⟨θ₀, hθ_lo, hθ_hi, hθ_min, hθ_fermat⟩ :=
    exists_min_supportDiffU T e₁ e₂ (a := piU T / 2 - r_e) (b := piU T / 2 + r_e) (by linarith)
  set c_q := θ₀ - piU T / 2
  have hc_lo : -r_e ≤ c_q := by dsimp only [c_q]; linarith
  have hc_hi : c_q ≤ r_e := by dsimp only [c_q]; linarith
  have hθ_eq : piU T / 2 + c_q = θ₀ := by dsimp only [c_q]; ring
  have hc_min : ∀ φ : T.carrier, -r_e ≤ φ → φ ≤ r_e → npDiff e₁ e₂ c_q ≤ npDiff e₁ e₂ φ := fun φ h1 h2 => by
    unfold npDiff; rw [hθ_eq]; exact hθ_min (piU T / 2 + φ) (by linarith) (by linarith)
  have ha1_r : |a1| ≤ (6 / 100 : T.carrier) * a2 * r_e := by
    have hmul : sqrtU T (a0 * a2) = sqrtU T (a0 / a2) * a2 := by
      rw [sqrtU_div T ha0_nn, div_mul_eq_mul_div]
      have hs : sqrtU T a2 ≠ 0 := (sqrtU_pos T ha2_pos).ne'
      rw [sqrtU_mul T ha0_nn]
      field_simp [hs]
      rw [sqrtU_sq T ha2_pos.le]
    rw [hmul] at ha1_le
    nlinarith only [ha1_le, hsqrt_a0a2, ha2_pos]
  have hstrict_lo : -r_e < c_q := by
    by_contra hnot
    have heq : c_q = -r_e := le_antisymm (le_of_not_gt hnot) hc_lo
    have hlow : a0 + a1 * (c_q - 0) + (a2 / 2) * (c_q - 0) ^ 2 ≤ npDiff e₁ e₂ c_q :=
      (ht2 (φ₁ := 0) (φ₂ := c_q) (by linarith) (by linarith) hc_lo hc_hi).1
    have hmin0 : npDiff e₁ e₂ c_q ≤ a0 := hc_min 0 (by linarith) (by linarith)
    rw [heq, sub_zero] at hlow; rw [heq] at hmin0
    have h1 := abs_le.mp ha1_r
    have h1r : -(6 / 100 : T.carrier) * a2 * r_e ^ 2 ≤ a1 * (-r_e) := by nlinarith only [h1.2, hr_pos]
    have ha2r2 : 0 < a2 * r_e ^ 2 := by positivity
    ring_nf at hlow h1r ha2r2; linarith only [hlow, hmin0, h1r, ha2r2]
  have hstrict_hi : c_q < r_e := by
    by_contra hnot
    have heq : c_q = r_e := le_antisymm hc_hi (le_of_not_gt hnot)
    have hlow : a0 + a1 * (c_q - 0) + (a2 / 2) * (c_q - 0) ^ 2 ≤ npDiff e₁ e₂ c_q :=
      (ht2 (φ₁ := 0) (φ₂ := c_q) (by linarith) (by linarith) hc_lo hc_hi).1
    have hmin0 : npDiff e₁ e₂ c_q ≤ a0 := hc_min 0 (by linarith) (by linarith)
    rw [heq, sub_zero] at hlow; rw [heq] at hmin0
    have h1 := abs_le.mp ha1_r
    have h1r : -(6 / 100 : T.carrier) * a2 * r_e ^ 2 ≤ a1 * r_e := by nlinarith only [h1.1, hr_pos]
    have ha2r2 : 0 < a2 * r_e ^ 2 := by positivity
    ring_nf at hlow h1r ha2r2; linarith only [hlow, hmin0, h1r, ha2r2]
  have hc_crit : npDiff1 e₁ e₂ c_q = 0 := by
    unfold npDiff1; rw [hθ_eq]; exact hθ_fermat (by linarith) (by linarith)
  have hquad_sand : ∀ φ : T.carrier, -r_e ≤ φ → φ ≤ r_e →
      npDiff e₁ e₂ c_q + (a2 / 2) * (φ - c_q) ^ 2 ≤ npDiff e₁ e₂ φ ∧
      npDiff e₁ e₂ φ ≤ npDiff e₁ e₂ c_q + (3 / 2 : T.carrier) * a2 * (φ - c_q) ^ 2 := by
    intro φ h1 h2
    have h := ht2 hc_lo hc_hi h1 h2
    rw [hc_crit, zero_mul, add_zero] at h
    exact ⟨h.1, by linarith only [h.2]⟩
  have hc_uniq : ∀ c' : T.carrier, -r_e ≤ c' → c' ≤ r_e → npDiff1 e₁ e₂ c' = 0 → c' = c_q := by
    intro c' h1 h2 h0
    have hlo1 := (ht2 h1 h2 hc_lo hc_hi).1
    rw [h0, zero_mul, add_zero] at hlo1
    have hlo2 := (hquad_sand c' h1 h2).1
    have hsq : (c' - c_q) ^ 2 ≤ 0 := by nlinarith only [hlo1, hlo2, ha2_pos]
    have hzero : c' - c_q = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    linarith
  have hc_abs : |c_q| ≤ 6 * sqrtU T (a0 / a2) := by
    have hlo := (hquad_sand 0 (by linarith) (by linarith)).1
    have hnn : 0 ≤ npDiff e₁ e₂ c_q := by
      unfold npDiff; linarith [(subset_iff_supportTheta_le T e₁ e₂).mp h12 (piU T / 2 + c_q)]
    have hsq : (a2 / 2) * c_q ^ 2 ≤ a0 := by
      change npDiff e₁ e₂ c_q + (a2 / 2) * (0 - c_q) ^ 2 ≤ a0 at hlo
      nlinarith only [hlo, hnn]
    have hdiv : c_q ^ 2 ≤ 2 * (a0 / a2) := by
      rw [show 2 * (a0 / a2) = 2 * a0 / a2 by ring, le_div_iff₀ ha2_pos]
      nlinarith only [hsq]
    have h6sq : (6 * sqrtU T (a0 / a2)) ^ 2 = 36 * (a0 / a2) := by
      rw [mul_pow, sqrtU_sq T (div_nonneg ha0_nn ha2_pos.le)]; ring
    have hcsq : |c_q| ^ 2 = c_q ^ 2 := sq_abs c_q
    nlinarith only [hdiv, h6sq, hcsq, abs_nonneg c_q, sqrtU_nonneg T (a0 / a2),
      div_nonneg ha0_nn ha2_pos.le]
  have hc_r : |c_q| ≤ (6 / 100 : T.carrier) * r_e := by
    nlinarith only [hc_abs, hsqrt_a0a2]
  exact ⟨hΔ_pos, hρΔ_pos, h3a, ha1_le, c_q, hstrict_lo, hstrict_hi, hc_crit,
    hc_abs, hc_r, hc_uniq, hquad_sand⟩

/-- Lemma 4.3(3c): Rotation covariance of `a2`, `ρΔ`, and `c_quad` under `rotNP e cStar`
when `a₀ Δ_e ≤ 10⁻¹² a₂²` and `|cStar| ≤ 10⁻⁶ ρ_Δ`. -/
theorem lem_4_3_rot_covariance {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (sB cStar : T.carrier)
    (hsB0 : 0 ≤ sB) (hsB : sB ≤ (1 / 100000 : T.carrier))
    (h12 : e₁.toSet ⊆ e₂.toSet) (h2B : e₂.toSet ⊆ unitDisk2DU T)
    (hn1 : e₁.nearDisk sB) (hn2 : e₂.nearDisk sB)
    (ha2_pos : 0 < a2Edge e₁ e₂)
    (hdom12 : a0Edge e₁ e₂ * supportMaxDiff e₁ e₂ ≤ (1 / 10 ^ 12 : T.carrier) * a2Edge e₁ e₂ ^ 2)
    (hc_small : |cStar| ≤ (1 / 10 ^ 6 : T.carrier) * sqrtU T (a2Edge e₁ e₂ / supportMaxDiff e₁ e₂))
    {c_q : T.carrier}
    (hc_q_r : |c_q| ≤ (6 / 100 : T.carrier) * (sqrtU T (a2Edge e₁ e₂ / supportMaxDiff e₁ e₂) / 1000))
    (hc_q_crit : npDiff1 e₁ e₂ c_q = 0) :
    let e₁r := rotNP e₁ cStar
    let e₂r := rotNP e₂ cStar
    let a2 := a2Edge e₁ e₂
    let Δ := supportMaxDiff e₁ e₂
    let ρΔ := sqrtU T (a2 / Δ)
    let a2r := a2Edge e₁r e₂r
    let ρΔr := sqrtU T (a2r / supportMaxDiff e₁r e₂r)
    (999 / 1000 : T.carrier) * a2 < a2r ∧ a2r < (1001 / 1000 : T.carrier) * a2 ∧
    (999 / 1000 : T.carrier) * ρΔ < ρΔr ∧ ρΔr < (1001 / 1000 : T.carrier) * ρΔ ∧
    a0Edge e₁r e₂r * supportMaxDiff e₁r e₂r < (1 / 10 ^ 10 : T.carrier) * a2r ^ 2 ∧
    npDiff1 e₁r e₂r (c_q - cStar) = 0 ∧
    |c_q - cStar| < ρΔr / 1000 := by
  set a0 := a0Edge e₁ e₂
  set a2 := a2Edge e₁ e₂
  set Δ := supportMaxDiff e₁ e₂
  set ρΔ := sqrtU T (a2 / Δ)
  set r_e := ρΔ / 1000
  have hdom10 : a0 * Δ ≤ (1 / 10 ^ 10 : T.carrier) * a2 ^ 2 := by
    nlinarith only [hdom12, sq_nonneg a2]
  obtain ⟨hΔ_pos', hρΔ_pos', h3a, ha1_le, _, _, _, _, _, _, _, _⟩ :=
    lem_4_3_quad_basin e₁ e₂ sB hsB0 hsB h12 h2B hn1 hn2 ha2_pos hdom10
  have hΔ_pos : 0 < Δ := hΔ_pos'
  have hρΔ_pos : 0 < ρΔ := hρΔ_pos'
  change 0 < a2 at ha2_pos
  have hderiv := lem_4_3_deriv_bounds e₁ e₂ sB hsB0 hsB h12 h2B hn1 hn2
  have ha0_nn : 0 ≤ a0 := by dsimp only [a0]; rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T e₁ e₂).mp h12 (0, 1)]
  have hρΔ_sq : ρΔ ^ 2 = a2 / Δ := sqrtU_sq T (div_nonneg ha2_pos.le hΔ_pos.le)
  have hΔr : supportMaxDiff (rotNP e₁ cStar) (rotNP e₂ cStar) = Δ := supportMaxDiff_rotNP e₁ e₂ cStar
  have ha2r_eq : a2Edge (rotNP e₁ cStar) (rotNP e₂ cStar) = npDiff2 e₁ e₂ cStar / 2 := by
    unfold a2Edge; rw [npDiff2_rotNP, zero_add]
  have ha0r_eq : a0Edge (rotNP e₁ cStar) (rotNP e₂ cStar) = npDiff e₁ e₂ cStar := by
    unfold a0Edge; rw [npDiff_rotNP, zero_add]
  have hsqrt_dom : sqrtU T (a0 * Δ) ≤ (1 / 10 ^ 6 : T.carrier) * a2 := by
    have hsq := sqrtU_sq T (mul_nonneg ha0_nn hΔ_pos.le)
    nlinarith only [hdom12, hsq, sqrtU_nonneg T (a0 * Δ), ha2_pos]
  have hf3_bd : |npDiff3 e₁ e₂ 0| ≤ 401 * sqrtU T (Δ * a2) := by
    have h1 := hderiv.2.2
    rw [max_eq_right ha2_pos.le] at h1
    have h2 : Δ * (a2 + sqrtU T (a0 * Δ)) ≤ (401 / 400 : T.carrier) ^ 2 * (Δ * a2) := by
      nlinarith only [hsqrt_dom, hΔ_pos, ha2_pos]
    have h3 : sqrtU T (Δ * (a2 + sqrtU T (a0 * Δ))) ≤ (401 / 400 : T.carrier) * sqrtU T (Δ * a2) := by
      calc sqrtU T (Δ * (a2 + sqrtU T (a0 * Δ)))
          ≤ sqrtU T ((401 / 400 : T.carrier) ^ 2 * (Δ * a2)) := sqrtU_le_sqrtU T h2
        _ = sqrtU T ((401 / 400 : T.carrier) ^ 2) * sqrtU T (Δ * a2) := sqrtU_mul T (by positivity)
        _ = (401 / 400 : T.carrier) * sqrtU T (Δ * a2) := by
            rw [sqrtU_sq_eq_abs, abs_of_pos (by norm_num : (0 : T.carrier) < 401 / 400)]
    nlinarith only [h1, h3]
  have hprod_sr : sqrtU T (Δ * a2) * ρΔ = a2 := by
    rw [← sqrtU_mul T (mul_nonneg hΔ_pos.le ha2_pos.le)]
    have hmul : Δ * a2 * (a2 / Δ) = a2 ^ 2 := by field_simp [hΔ_pos.ne']
    rw [hmul, sqrtU_sq_eq_abs, abs_of_pos ha2_pos]
  have hc_in : -r_e ≤ cStar ∧ cStar ≤ r_e := abs_le.mp (le_trans hc_small (by dsimp only [r_e]; linarith))
  have ht2 := taylor2_deriv2_boundsU T e₁ e₂ (a := piU T / 2 - r_e) (b := piU T / 2 + r_e)
    (M := 400 * Δ) (fun θ _ _ => hderiv.1 θ) (θ₁ := piU T / 2) (θ₂ := piU T / 2 + cStar)
    (by linarith [hρΔ_pos]) (by linarith [hρΔ_pos]) (by linarith [hc_in.1]) (by linarith [hc_in.2])
  dsimp only at ht2
  rw [show (piU T / 2 + cStar) - piU T / 2 = cStar by ring] at ht2
  have h20 : e₂.supportDeriv2 (piU T / 2) - e₁.supportDeriv2 (piU T / 2) = 2 * a2 := by
    unfold a2 a2Edge npDiff2; simp; ring
  have h30 : e₂.supportDeriv3 (piU T / 2) - e₁.supportDeriv3 (piU T / 2) = npDiff3 e₁ e₂ 0 := by
    simp [npDiff3]
  rw [h20, h30] at ht2
  have hterm1 : |npDiff3 e₁ e₂ 0 * cStar| ≤ (401 / 10 ^ 6 : T.carrier) * a2 := by
    rw [abs_mul]
    have h1 : |npDiff3 e₁ e₂ 0| * |cStar| ≤ (401 * sqrtU T (Δ * a2)) * ((1 / 10 ^ 6 : T.carrier) * ρΔ) :=
      mul_le_mul hf3_bd hc_small (abs_nonneg cStar) (mul_nonneg (by norm_num) (sqrtU_nonneg _ _))
    have h2 : (401 * sqrtU T (Δ * a2)) * ((1 / 10 ^ 6 : T.carrier) * ρΔ) =
        (401 / 10 ^ 6 : T.carrier) * (sqrtU T (Δ * a2) * ρΔ) := by ring
    rw [h2, hprod_sr] at h1; exact h1
  have hterm2 : 400 * Δ / 2 * cStar ^ 2 ≤ (200 / 10 ^ 12 : T.carrier) * a2 := by
    have hsq : cStar ^ 2 ≤ ((1 / 10 ^ 6 : T.carrier) * ρΔ) ^ 2 := by
      rw [← sq_abs cStar]; exact pow_le_pow_left₀ (abs_nonneg cStar) hc_small 2
    have hr2 : 200 * Δ * ((1 / 10 ^ 6 : T.carrier) * ρΔ) ^ 2 = (200 / 10 ^ 12 : T.carrier) * a2 := by
      rw [mul_pow, hρΔ_sq]; field_simp [hΔ_pos.ne']
    nlinarith only [hsq, hr2, hΔ_pos]
  have htri := abs_le.mp ht2; have ht1 := abs_le.mp hterm1
  have ha2r_lo : (999 / 1000 : T.carrier) * a2 < a2Edge (rotNP e₁ cStar) (rotNP e₂ cStar) := by
    rw [ha2r_eq]; change _ < (e₂.supportDeriv2 (piU T / 2 + cStar) - e₁.supportDeriv2 (piU T / 2 + cStar)) / 2
    linarith only [htri.1, ht1.1, hterm2, ha2_pos]
  have ha2r_hi : a2Edge (rotNP e₁ cStar) (rotNP e₂ cStar) < (1001 / 1000 : T.carrier) * a2 := by
    rw [ha2r_eq]; change (e₂.supportDeriv2 (piU T / 2 + cStar) - e₁.supportDeriv2 (piU T / 2 + cStar)) / 2 < _
    linarith only [htri.2, ht1.2, hterm2, ha2_pos]
  set a2r := a2Edge (rotNP e₁ cStar) (rotNP e₂ cStar)
  set ρΔr := sqrtU T (a2r / supportMaxDiff (rotNP e₁ cStar) (rotNP e₂ cStar))
  have ha2r_pos : 0 < a2r := by linarith only [ha2r_lo, ha2_pos]
  have hρΔr_sq : ρΔr ^ 2 = a2r / Δ := by dsimp only [ρΔr]; rw [hΔr]; exact sqrtU_sq T (div_nonneg ha2r_pos.le hΔ_pos.le)
  have hρΔr_pos : 0 < ρΔr := by dsimp only [ρΔr]; rw [hΔr]; exact sqrtU_pos T (div_pos ha2r_pos hΔ_pos)
  have hρΔr_lo : (999 / 1000 : T.carrier) * ρΔ < ρΔr := by
    have h1 : (999 / 1000 : T.carrier) ^ 2 * (a2 / Δ) < a2r / Δ := by
      rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hΔ_pos]; nlinarith only [ha2r_lo, ha2_pos]
    nlinarith only [h1, hρΔ_sq, hρΔr_sq, hρΔ_pos, hρΔr_pos]
  have hρΔr_hi : ρΔr < (1001 / 1000 : T.carrier) * ρΔ := by
    have h1 : a2r / Δ < (1001 / 1000 : T.carrier) ^ 2 * (a2 / Δ) := by
      rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hΔ_pos]; nlinarith only [ha2r_hi, ha2_pos]
    nlinarith only [h1, hρΔ_sq, hρΔr_sq, hρΔ_pos, hρΔr_pos]
  have ha0r_le : a0Edge (rotNP e₁ cStar) (rotNP e₂ cStar) * Δ < (1 / 10 ^ 10 : T.carrier) * a2r ^ 2 := by
    have hup := (taylor2_boundsU T e₁ e₂ (a := piU T / 2 - r_e) (b := piU T / 2 + r_e)
      (m := a2) (M := 3 * a2) (fun θ hlo hhi => by
        dsimp only [r_e, ρΔ, a2, Δ] at hlo hhi
        have h' := h3a (θ - piU T / 2) (by linarith) (by linarith)
        have hrw : piU T / 2 + (θ - piU T / 2) = θ := by ring
        unfold npDiff2 at h'; rw [hrw] at h'; exact ⟨h'.1.le, h'.2.le⟩)
      (θ₁ := piU T / 2) (θ₂ := piU T / 2 + cStar)
      (by linarith [hρΔ_pos]) (by linarith [hρΔ_pos]) (by linarith [hc_in.1]) (by linarith [hc_in.2])).2
    dsimp only at hup
    rw [show (piU T / 2 + cStar) - piU T / 2 = cStar by ring] at hup
    have ha0' : e₂.supportTheta (piU T / 2) - e₁.supportTheta (piU T / 2) = a0 := by simp [a0, a0Edge, npDiff]
    have ha1' : e₂.supportDeriv1 (piU T / 2) - e₁.supportDeriv1 (piU T / 2) = a1Edge e₁ e₂ := by
      simp [a1Edge, npDiff1]
    rw [ha0', ha1'] at hup
    have hc_sq : cStar ^ 2 * Δ ≤ (1 / 10 ^ 12 : T.carrier) * a2 := by
      have hsq : cStar ^ 2 ≤ ((1 / 10 ^ 6 : T.carrier) * ρΔ) ^ 2 := by
        rw [← sq_abs cStar]; exact pow_le_pow_left₀ (abs_nonneg cStar) hc_small 2
      have heq : ((1 / 10 ^ 6 : T.carrier) * ρΔ) ^ 2 * Δ = (1 / 10 ^ 12 : T.carrier) * a2 := by
        rw [mul_pow, hρΔ_sq]; field_simp [hΔ_pos.ne']
      nlinarith only [hsq, heq, hΔ_pos]
    have ha1c : |a1Edge e₁ e₂ * cStar| * Δ ≤ (6 / 10 ^ 12 : T.carrier) * a2 ^ 2 := by
      rw [abs_mul]
      have h1 : |a1Edge e₁ e₂| * |cStar| * Δ ≤ (6 * sqrtU T (a0 * a2)) * ((1 / 10 ^ 6 : T.carrier) * ρΔ) * Δ := by
        have h := mul_le_mul ha1_le hc_small (abs_nonneg cStar) (mul_nonneg (by norm_num) (sqrtU_nonneg _ _))
        nlinarith only [h, hΔ_pos]
      have h2 : sqrtU T (a0 * a2) * ρΔ * Δ = sqrtU T (a0 * Δ) * a2 := by
        have hr : ρΔ * Δ = sqrtU T (a2 * Δ) := by
          have hsq1 : (ρΔ * Δ) ^ 2 = a2 * Δ := by rw [mul_pow, hρΔ_sq]; field_simp [hΔ_pos.ne']
          have hsq2 : sqrtU T (a2 * Δ) ^ 2 = a2 * Δ := sqrtU_sq T (mul_nonneg ha2_pos.le hΔ_pos.le)
          have hnn : 0 ≤ ρΔ * Δ := mul_nonneg hρΔ_pos.le hΔ_pos.le
          nlinarith only [hsq1, hsq2, hnn, sqrtU_nonneg T (a2 * Δ)]
        rw [mul_assoc, hr, ← sqrtU_mul T (mul_nonneg ha0_nn ha2_pos.le)]
        have heq : a0 * a2 * (a2 * Δ) = (a0 * Δ) * a2 ^ 2 := by ring
        rw [heq, sqrtU_mul T (mul_nonneg ha0_nn hΔ_pos.le), sqrtU_sq_eq_abs, abs_of_pos ha2_pos]
      have h3 : (6 * sqrtU T (a0 * a2)) * ((1 / 10 ^ 6 : T.carrier) * ρΔ) * Δ =
          (6 / 10 ^ 6 : T.carrier) * (sqrtU T (a0 * Δ) * a2) := by rw [← h2]; ring
      rw [h3] at h1
      nlinarith only [h1, hsqrt_dom, ha2_pos]
    have hmul := mul_le_mul_of_nonneg_right hup hΔ_pos.le
    have hle1 : npDiff e₁ e₂ cStar * Δ ≤ (10 / 10 ^ 12 : T.carrier) * a2 ^ 2 := by
      have hstep1 : a1Edge e₁ e₂ * cStar * Δ ≤ |a1Edge e₁ e₂ * cStar| * Δ := by
        nlinarith only [le_abs_self (a1Edge e₁ e₂ * cStar), hΔ_pos]
      change (e₂.supportTheta (piU T / 2 + cStar) - e₁.supportTheta (piU T / 2 + cStar)) * Δ ≤ _
      nlinarith only [hmul, hdom12, hstep1, ha1c, hc_sq, ha2_pos]
    rw [ha0r_eq]
    have ha2r_sq : (99 / 100 : T.carrier) * a2 ^ 2 < a2r ^ 2 := by
      nlinarith only [ha2r_lo, ha2_pos]
    nlinarith only [hle1, ha2r_sq, ha2_pos]
  have hcrit_r : npDiff1 (rotNP e₁ cStar) (rotNP e₂ cStar) (c_q - cStar) = 0 := by
    rw [npDiff1_rotNP, sub_add_cancel]; exact hc_q_crit
  have hdiff_lt : |c_q - cStar| < ρΔr / 1000 := by
    have htri : |c_q - cStar| ≤ |c_q| + |cStar| := abs_sub c_q cStar
    change |c_q| ≤ (6 / 100 : T.carrier) * (ρΔ / 1000) at hc_q_r
    change |cStar| ≤ (1 / 10 ^ 6 : T.carrier) * ρΔ at hc_small
    nlinarith only [htri, hc_q_r, hc_small, hρΔr_lo, hρΔ_pos]
  refine ⟨ha2r_lo, ha2r_hi, hρΔr_lo, hρΔr_hi, ?_, hcrit_r, hdiff_lt⟩
  rwa [hΔr]

set_option maxHeartbeats 800000 in
/-- Lemma 4.3(4): Exact Two-Zone Dip Bound on `|φ| ≤ 1/5` (inner quadratic zone, outer
quartic zone, and small-angle baseline) over every `T : UltraTree`. -/
theorem lem_4_3_two_zone_dip {T : UltraTree} (e₁ e₂ : ShapeEllipseU T) (sB : T.carrier)
    (hsB0 : 0 ≤ sB) (hsB : sB ≤ (1 / 100000 : T.carrier))
    (h12 : e₁.toSet ⊆ e₂.toSet) (h2B : e₂.toSet ⊆ unitDisk2DU T)
    (hn1 : e₁.nearDisk sB) (hn2 : e₂.nearDisk sB)
    (ha2_pos : 0 < a2Edge e₁ e₂)
    (hdom : a0Edge e₁ e₂ * supportMaxDiff e₁ e₂ ≤ (1 / 10 ^ 10 : T.carrier) * a2Edge e₁ e₂ ^ 2) :
    let Δ := supportMaxDiff e₁ e₂
    let a0 := a0Edge e₁ e₂
    let a2 := a2Edge e₁ e₂
    let ρΔ := sqrtU T (a2 / Δ)
    (∀ φ : T.carrier, 60 * sqrtU T (a0 / a2) ≤ |φ| → |φ| ≤ ρΔ / 1000 →
      (1 / 8 : T.carrier) * a2 * φ ^ 2 ≤ npDiff e₁ e₂ φ) ∧
    (∀ φ : T.carrier, 500 * ρΔ ≤ |φ| → |φ| ≤ (1 / 5 : T.carrier) →
      10 * a2 * φ ^ 2 ≤ npDiff e₁ e₂ φ) ∧
    (∀ φ : T.carrier, |φ| ≤ (1 / 100 : T.carrier) * sqrtU T (a0 / a2) →
      (1 / 2 : T.carrier) * a0 ≤ npDiff e₁ e₂ φ) := by
  set Δ := supportMaxDiff e₁ e₂
  set a0 := a0Edge e₁ e₂
  set a2 := a2Edge e₁ e₂
  set ρΔ := sqrtU T (a2 / Δ)
  set r_e := ρΔ / 1000
  have ha0_nn : 0 ≤ a0 := by dsimp only [a0]; rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T e₁ e₂).mp h12 (0, 1)]
  obtain ⟨hΔ_pos', hρΔ_pos', h3a, ha1_le, c_q, _, _, _, hc_abs, _, _, hsand⟩ :=
    lem_4_3_quad_basin e₁ e₂ sB hsB0 hsB h12 h2B hn1 hn2 ha2_pos hdom
  have hΔ_pos : 0 < Δ := hΔ_pos'
  have hρΔ_pos : 0 < ρΔ := hρΔ_pos'
  change 0 < a2 at ha2_pos
  refine ⟨?_, ?_, ?_⟩
  · intro φ hlo hhi
    have hφ_in := abs_le.mp hhi
    have hq := (hsand φ hφ_in.1 hφ_in.2).1
    have hc_nn : 0 ≤ npDiff e₁ e₂ c_q := by
      unfold npDiff; linarith [(subset_iff_supportTheta_le T e₁ e₂).mp h12 (piU T / 2 + c_q)]
    have hdist : (9 / 10 : T.carrier) * |φ| ≤ |φ - c_q| := by
      have htri := abs_sub_abs_le_abs_sub φ c_q
      linarith only [htri, hc_abs, hlo]
    have hsq : (81 / 100 : T.carrier) * φ ^ 2 ≤ (φ - c_q) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hdist 2
      rw [mul_pow, sq_abs, sq_abs] at h; nlinarith only [h]
    nlinarith only [hq, hc_nn, hsq, ha2_pos]
  · intro φ hlo hhi
    have hρΔ_sq : ρΔ ^ 2 = a2 / Δ := sqrtU_sq T (div_nonneg ha2_pos.le hΔ_pos.le)
    have hρΔ_le : ρΔ ≤ 1 / 2500 := by linarith only [hlo, hhi]
    have hΔ_ge : 6250000 * a2 ≤ Δ := by
      have hsq := pow_le_pow_left₀ hρΔ_pos.le hρΔ_le 2
      rw [hρΔ_sq, div_le_iff₀ hΔ_pos] at hsq
      nlinarith only [hsq]
    have ha0_le_a2 : a0 ≤ (1 / 10 ^ 16 : T.carrier) * a2 := by
      nlinarith only [hdom, hΔ_ge, ha0_nn, ha2_pos]
    have hscale := lem_4_3_scale_bound e₁ e₂ sB hsB0 hsB h12 h2B hn1 hn2
    rw [max_eq_right ha2_pos.le] at hscale
    have ha4_ge : Δ / 21 ≤ a4Edge e₁ e₂ := by
      nlinarith only [hscale, hΔ_ge, ha0_le_a2, ha2_pos]
    have ha4_le : a4Edge e₁ e₂ ≤ Δ := le_supportMaxDiff e₁ e₂ (piU T / 2 + piU T)
    obtain ⟨he₁'_sub, _, _, hA0_hi, hA4_lo, hA4_hi, hA2_bnd, _⟩ :=
      northNorm_dualCoeffs_bridge e₁ e₂ sB hsB0 hsB h12 h2B hn1 hn2
    set e₁' := e₂.northNorm e₁
    set A0 := e₁'.dualCoeff0
    set A1 := e₁'.dualCoeff1
    set A2 := e₁'.dualCoeff2
    set A3 := e₁'.dualCoeff3
    set A4 := e₁'.dualCoeff4
    have hq_nn : ∀ w : T.carrier, 0 ≤ A0 + A1 * w + A2 * w ^ 2 + A3 * w ^ 3 + A4 * w ^ 4 := fun w => by
      rw [← dualQuartic_eq_poly_ultra]
      exact (dualQuartic_part1_ultra T e₁' he₁'_sub w).2.1
    have hqb := nonneg_quartic_coeff_bounds_ultra T A0 A1 A2 A3 A4 hq_nn
    have hA4_ge : (9 / 100 : T.carrier) * Δ ≤ A4 := by
      nlinarith only [hA4_lo, ha4_ge, hsB0, hsB, hΔ_pos]
    have hA0_le : A0 ≤ 3 * a0 := by nlinarith only [hA0_hi, ha0_nn, hsB0, hsB]
    have hA4_le : A4 ≤ 3 * Δ := by nlinarith only [hA4_hi, ha4_le, hsB0, hsB, hΔ_pos]
    have hA2_range : 7 * a2 ≤ A2 ∧ A2 ≤ 9 * a2 := by
      rw [max_eq_right ha2_pos.le, abs_of_pos ha2_pos] at hA2_bnd
      have hsqrt1 : sqrtU T (a0 * a4Edge e₁ e₂) ≤ (1 / 10 ^ 5 : T.carrier) * a2 := by
        have h1 : a0 * a4Edge e₁ e₂ ≤ (1 / 10 ^ 10 : T.carrier) * a2 ^ 2 := by
          nlinarith only [hdom, ha4_le, ha0_nn]
        have hsq := sqrtU_sq T (mul_nonneg ha0_nn (by linarith : 0 ≤ a4Edge e₁ e₂))
        nlinarith only [h1, hsq, sqrtU_nonneg T (a0 * a4Edge e₁ e₂), ha2_pos]
      have hsqrt2 : sqrtU T (a0 * (a2 + sqrtU T (a0 * a4Edge e₁ e₂))) ≤ (1 / 10 ^ 7 : T.carrier) * a2 := by
        have h1 : a0 * (a2 + sqrtU T (a0 * a4Edge e₁ e₂)) ≤ (1 / 10 ^ 14 : T.carrier) * a2 ^ 2 := by
          nlinarith only [ha0_le_a2, hsqrt1, ha0_nn, ha2_pos]
        have hsq : sqrtU T (a0 * (a2 + sqrtU T (a0 * a4Edge e₁ e₂))) ^ 2 =
            a0 * (a2 + sqrtU T (a0 * a4Edge e₁ e₂)) :=
          sqrtU_sq T (mul_nonneg ha0_nn (add_nonneg ha2_pos.le (sqrtU_nonneg T (a0 * a4Edge e₁ e₂))))
        have hpow : ((1 / 10 ^ 7 : T.carrier) * a2) ^ 2 = (1 / 10 ^ 14 : T.carrier) * a2 ^ 2 := by ring
        nlinarith only [h1, hsq, hpow, sqrtU_nonneg T (a0 * (a2 + sqrtU T (a0 * a4Edge e₁ e₂))), ha2_pos]
      have h1 := abs_le.mp hA2_bnd
      constructor <;> nlinarith only [h1.1, h1.2, hsqrt2, ha0_le_a2, hsB0, hsB, ha2_pos]
    set u := (-sinU T φ, cosU T φ)
    obtain ⟨hsin_lo, hcos_lo⟩ := sinU_cosU_small_bounds T φ hhi
    have hsin_hi : |sinU T φ| ≤ |φ| := abs_sinU_le T φ
    set m11 := sqrtU T (e₂.s22 / e₂.det)
    set m12 := -e₂.s12 / sqrtU T (e₂.s22 * e₂.det)
    set m22 := 1 / sqrtU T e₂.s22
    have hpar : (99 / 100 : T.carrier) ≤ m11 ∧ m11 ≤ (101 / 100 : T.carrier) ∧
        |m12| ≤ (1 / 100 : T.carrier) ∧ (1 : T.carrier) ≤ m22 ∧ m22 ≤ (101 / 100 : T.carrier) := by
      have hsup2 : ∀ v : T.carrier × T.carrier, v.1 ^ 2 + v.2 ^ 2 = 1 →
          1 - sB ≤ e₂.halfWidth v ∧ e₂.halfWidth v ≤ 1 := fun v hv => by
        have hneg : (-v.1) ^ 2 + (-v.2) ^ 2 = 1 := by linarith
        obtain ⟨α1, hc1, hs1⟩ := exists_cosU_sinU T v hv
        obtain ⟨α2, hc2, hs2⟩ := exists_cosU_sinU T (-v.1, -v.2) hneg
        have hl1 := (abs_le.mp (hn2 α1)).1; have hl2 := (abs_le.mp (hn2 α2)).1
        have he1 : e₂.supportFn v = e₂.supportTheta α1 := by rw [supportTheta, hc1, hs1]
        have he2 : e₂.supportFn (-v.1, -v.2) = e₂.supportTheta α2 := by rw [supportTheta, hc2, hs2]
        have hh1 := (subset_iff_supportFn_le T e₂ (unitDisk T)).mp (by rwa [unitDisk_toSet]) v
        have hh2 := (subset_iff_supportFn_le T e₂ (unitDisk T)).mp (by rwa [unitDisk_toSet]) (-v.1, -v.2)
        have hu1 : (unitDisk T).supportFn v = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, hv, sqrtU_one]
        have hu2 : (unitDisk T).supportFn (-v.1, -v.2) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, hv, sqrtU_one]
        have hsum : e₂.supportFn v + e₂.supportFn (-v.1, -v.2) = 2 * e₂.halfWidth v := by
          have hqn : e₂.quadForm (-v.1, -v.2) = e₂.quadForm v := by simp [quadForm]
          simp only [supportFn, halfWidth, hqn]; ring
        constructor <;> linarith
      have h10 := hsup2 (1, 0) (by norm_num); have h01 := hsup2 (0, 1) (by norm_num)
      have hs11 : (1 - sB) ^ 2 ≤ e₂.s11 ∧ e₂.s11 ≤ 1 := by
        have hsq : e₂.s11 = (e₂.halfWidth (1, 0)) ^ 2 := by rw [e₂.halfWidth_sq]; simp [quadForm]
        constructor <;> nlinarith only [hsq, h10.1, h10.2, hsB0, hsB]
      have hs22 : (1 - sB) ^ 2 ≤ e₂.s22 ∧ e₂.s22 ≤ 1 := by
        have hsq : e₂.s22 = (e₂.halfWidth (0, 1)) ^ 2 := by rw [e₂.halfWidth_sq]; simp [quadForm]
        constructor <;> nlinarith only [hsq, h01.1, h01.2, hsB0, hsB]
      have hs12 : |e₂.s12| ≤ 2 * sB := by
        set s2 := sqrtU T (1 / 2 : T.carrier)
        have hs2_sq : s2 ^ 2 = (1 / 2 : T.carrier) := sqrtU_sq T (by norm_num)
        have hp := hsup2 (s2, s2) (by nlinarith only [hs2_sq])
        have hm := hsup2 (s2, -s2) (by nlinarith only [hs2_sq])
        have hqp : e₂.quadForm (s2, s2) = (e₂.s11 + e₂.s22) / 2 + e₂.s12 := by
          simp only [quadForm]
          have h2 : 2 * e₂.s12 * s2 * s2 = 2 * e₂.s12 * s2 ^ 2 := by ring
          rw [h2, hs2_sq]; ring
        have hqm : e₂.quadForm (s2, -s2) = (e₂.s11 + e₂.s22) / 2 - e₂.s12 := by
          simp only [quadForm]
          have h2 : 2 * e₂.s12 * s2 * -s2 = -(2 * e₂.s12 * s2 ^ 2) := by ring
          have h3 : (-s2) ^ 2 = s2 ^ 2 := by ring
          rw [h2, h3, hs2_sq]; ring
        have hqp_hi : e₂.quadForm (s2, s2) ≤ 1 := by rw [← e₂.halfWidth_sq]; nlinarith only [hp.1, hp.2, hsB0, hsB]
        have hqm_hi : e₂.quadForm (s2, -s2) ≤ 1 := by rw [← e₂.halfWidth_sq]; nlinarith only [hm.1, hm.2, hsB0, hsB]
        rw [abs_le]; constructor <;> nlinarith only [hqp, hqm, hqp_hi, hqm_hi, hs11.1, hs22.1, hsB0, hsB]
      have hdet : 1 - 5 * sB ≤ e₂.det ∧ e₂.det ≤ 1 := by
        have h1 := abs_le.mp hs12
        have hsq : e₂.s12 ^ 2 ≤ 4 * sB ^ 2 := by nlinarith only [h1.1, h1.2]
        have hdeq : e₂.det = e₂.s11 * e₂.s22 - e₂.s12 ^ 2 := rfl
        constructor <;> nlinarith only [hdeq, hs11.1, hs11.2, hs22.1, hs22.2, hsq, sq_nonneg e₂.s12, hsB0, hsB]
      have hw_pos : 0 < sqrtU T e₂.s22 := sqrtU_pos T e₂.s22_pos
      have hw_b : 1 - sB ≤ sqrtU T e₂.s22 ∧ sqrtU T e₂.s22 ≤ 1 := by
        have hsq := sqrtU_sq T e₂.s22_pos.le
        constructor <;> nlinarith only [hsq, hs22.1, hs22.2, hw_pos, hsB0, hsB]
      have hm11_pos : 0 < m11 := sqrtU_pos T (div_pos e₂.s22_pos e₂.det_pos)
      have hm11_sq : m11 ^ 2 = e₂.s22 / e₂.det := sqrtU_sq T (div_nonneg e₂.s22_pos.le e₂.det_pos.le)
      have hden_pos : 0 < sqrtU T (e₂.s22 * e₂.det) := sqrtU_pos T (mul_pos e₂.s22_pos e₂.det_pos)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have : (99 / 100 : T.carrier) ^ 2 ≤ e₂.s22 / e₂.det := by
          rw [le_div_iff₀ e₂.det_pos]; nlinarith only [hs22.1, hdet.2, hsB0, hsB]
        nlinarith only [hm11_sq, this, hm11_pos]
      · have : e₂.s22 / e₂.det ≤ (101 / 100 : T.carrier) ^ 2 := by
          rw [div_le_iff₀ e₂.det_pos]; nlinarith only [hs22.2, hdet.1, hsB0, hsB]
        nlinarith only [hm11_sq, this, hm11_pos]
      · have hden_lo : (9 / 10 : T.carrier) ≤ sqrtU T (e₂.s22 * e₂.det) := by
          have hsq := sqrtU_sq T (mul_nonneg e₂.s22_pos.le e₂.det_pos.le)
          nlinarith only [hsq, hs22.1, hdet.1, hden_pos, hsB0, hsB]
        dsimp only [m12]; rw [abs_div, abs_neg, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
        nlinarith only [hs12, hden_lo, hsB0, hsB]
      · dsimp only [m22]; rw [one_le_div hw_pos]; exact hw_b.2
      · dsimp only [m22]; rw [div_le_iff₀ hw_pos]; nlinarith only [hw_b.1, hsB0, hsB]
    have hm11_pos : 0 < m11 := by linarith only [hpar.1]
    have hm22_pos : 0 < m22 := by linarith only [hpar.2.2.2.1]
    set v1 := u.1 / m11
    set v2 := (u.2 - m12 * v1) / m22
    have hAT : (m11 * v1 + 0 * v2, m12 * v1 + m22 * v2) = u := by
      ext <;> dsimp only [v1, v2] <;> field_simp [hm11_pos.ne', hm22_pos.ne'] <;> ring
    have hv1_b : (8 / 10 : T.carrier) * |φ| ≤ |v1| ∧ |v1| ≤ (11 / 10 : T.carrier) * |φ| := by
      dsimp only [v1, u]; rw [abs_div, abs_neg, abs_of_pos hm11_pos, le_div_iff₀ hm11_pos, div_le_iff₀ hm11_pos]
      constructor <;> nlinarith only [hsin_lo, hsin_hi, hpar.1, hpar.2.1, abs_nonneg φ]
    have hv2_b : (85 / 100 : T.carrier) ≤ v2 ∧ v2 ≤ (105 / 100 : T.carrier) := by
      have hcos_hi : cosU T φ ≤ 1 := by
        have := cosU_sq_add_sinU_sq T φ; nlinarith only [this, sq_nonneg (sinU T φ), sq_nonneg (cosU T φ - 1)]
      have hm12v1 : |m12 * v1| ≤ (1 / 100 : T.carrier) := by
        rw [abs_mul]; have h1 := hpar.2.2.1; have h2 : |v1| ≤ 1 := by linarith only [hv1_b.2, hhi]
        nlinarith only [h1, h2, abs_nonneg v1]
      have hm := abs_le.mp hm12v1
      dsimp only [v2, u]; rw [le_div_iff₀ hm22_pos, div_le_iff₀ hm22_pos]
      constructor <;> nlinarith only [hcos_lo, hcos_hi, hm.1, hm.2, hpar.2.2.2.1, hpar.2.2.2.2]
    set r := sqrtU T (v1 ^ 2 + v2 ^ 2)
    have hr_pos : 0 < r := sqrtU_pos T (by nlinarith only [hv2_b.1, sq_nonneg v1])
    have hr_sq : r ^ 2 = v1 ^ 2 + v2 ^ 2 := sqrtU_sq T (by positivity)
    have hr_b : (85 / 100 : T.carrier) ≤ r ∧ r ≤ (11 / 10 : T.carrier) := by
      have hv1_sq : v1 ^ 2 ≤ (5 / 100 : T.carrier) := by
        rw [← sq_abs v1]; have : |v1| ≤ (22 / 100 : T.carrier) := by linarith only [hv1_b.2, hhi]
        nlinarith only [this, abs_nonneg v1]
      constructor <;> nlinarith only [hr_sq, hv2_b.1, hv2_b.2, hv1_sq, sq_nonneg v1, hr_pos]
    set v_unit := (v1 / r, v2 / r)
    have hv_unit : v_unit.1 ^ 2 + v_unit.2 ^ 2 = 1 := by
      dsimp only [v_unit]; field_simp [hr_pos.ne']; linarith
    have hv_ne_south : v_unit ≠ (0, -1) := by
      intro h; have h2 : v2 / r = -1 := congrArg Prod.snd h
      have : v2 = -r := by field_simp [hr_pos.ne'] at h2; linarith
      linarith only [this, hv2_b.1, hr_pos]
    set w_np := v_unit.1 / (1 + v_unit.2)
    have huw : uStereoU T w_np = v_unit := (uStereoU_eq_of_ne_south hv_unit hv_ne_south).2
    have hw_eq : w_np = v1 / (r + v2) := by
      dsimp only [w_np, v_unit]; field_simp [hr_pos.ne']
    have hrpv2_pos : 0 < r + v2 := by linarith only [hr_b.1, hv2_b.1]
    have hw_b : (1 / 3 : T.carrier) * |φ| ≤ |w_np| ∧ |w_np| ≤ (7 / 10 : T.carrier) * |φ| := by
      rw [hw_eq, abs_div, abs_of_pos hrpv2_pos, le_div_iff₀ hrpv2_pos, div_le_iff₀ hrpv2_pos]
      constructor <;> nlinarith only [hv1_b.1, hv1_b.2, hr_b.1, hr_b.2, hv2_b.1, hv2_b.2, abs_nonneg φ]
    have hA4w2 : 2400 * a2 ≤ A4 * w_np ^ 2 := by
      have hw_lo : 166 * ρΔ ≤ |w_np| := by linarith only [hw_b.1, hlo, hρΔ_pos]
      have hw_sq : 27556 * (a2 / Δ) ≤ w_np ^ 2 := by
        have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) hρΔ_pos.le) hw_lo 2
        rw [mul_pow, hρΔ_sq, sq_abs] at h; nlinarith only [h]
      have h1 : (9 / 100 : T.carrier) * Δ * (27556 * (a2 / Δ)) ≤ A4 * w_np ^ 2 :=
        mul_le_mul hA4_ge hw_sq (by positivity) (by linarith only [hA4_ge, hΔ_pos])
      have h2 : (9 / 100 : T.carrier) * Δ * (27556 * (a2 / Δ)) = (248004 / 100 : T.carrier) * a2 := by
        field_simp [hΔ_pos.ne']; norm_num
      rw [h2] at h1; linarith only [h1, ha2_pos]
    set Γ' := max 0 A2 + 2 * sqrtU T (A0 * A4)
    have hA0A4 : A0 * A4 ≤ (9 / 10 ^ 10 : T.carrier) * a2 ^ 2 := by
      have hmul : A0 * A4 ≤ (3 * a0) * (3 * Δ) := mul_le_mul hA0_le hA4_le hqb.2.1 (by linarith)
      nlinarith only [hmul, hdom]
    have hΓ'_le : Γ' ≤ 10 * a2 := by
      have hs : sqrtU T (A0 * A4) ≤ (3 / 10 ^ 5 : T.carrier) * a2 := by
        have hsq := sqrtU_sq T (mul_nonneg hqb.1 hqb.2.1)
        nlinarith only [hA0A4, hsq, sqrtU_nonneg T (A0 * A4), ha2_pos]
      have hmax : max 0 A2 = A2 := max_eq_right (by linarith only [hA2_range.1, ha2_pos])
      dsimp only [Γ']; rw [hmax]; linarith only [hA2_range.2, hs, ha2_pos]
    have hA4_pos : 0 < A4 := by linarith only [hA4_ge, hΔ_pos]
    have hw_pos : 0 < |w_np| := by linarith only [hw_b.1, hlo, hρΔ_pos]
    have hA3_term : |A3 * w_np ^ 3| ≤ (52 / 100 : T.carrier) * (A4 * w_np ^ 4) := by
      rw [abs_mul, abs_pow]
      have h1 : |A3| ≤ 8 * sqrtU T (A4 * (10 * a2)) :=
        le_trans hqb.2.2.2.2 (mul_le_mul_of_nonneg_left
          (sqrtU_le_sqrtU T (mul_le_mul_of_nonneg_left hΓ'_le hA4_pos.le)) (by norm_num))
      have hsq : (8 * sqrtU T (A4 * (10 * a2)) * |w_np| ^ 3) ^ 2 ≤
          ((52 / 100 : T.carrier) * (A4 * w_np ^ 4)) ^ 2 := by
        have hs : sqrtU T (A4 * (10 * a2)) ^ 2 = A4 * (10 * a2) :=
          sqrtU_sq T (mul_nonneg hA4_pos.le (by linarith only [ha2_pos]))
        have hw6 : |w_np| ^ 6 = w_np ^ 6 := by
          rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, pow_mul, sq_abs]
        have hl : (8 * sqrtU T (A4 * (10 * a2)) * |w_np| ^ 3) ^ 2 =
            640 * A4 * a2 * w_np ^ 6 := by
          calc (8 * sqrtU T (A4 * (10 * a2)) * |w_np| ^ 3) ^ 2
              = 64 * (sqrtU T (A4 * (10 * a2))) ^ 2 * |w_np| ^ 6 := by ring
            _ = 64 * (A4 * (10 * a2)) * w_np ^ 6 := by rw [hs, hw6]
            _ = 640 * A4 * a2 * w_np ^ 6 := by ring
        have hr : ((52 / 100 : T.carrier) * (A4 * w_np ^ 4)) ^ 2 =
            (2704 / 10000 : T.carrier) * A4 * (A4 * w_np ^ 2) * w_np ^ 6 := by ring
        rw [hl, hr]
        have hstep : 640 * a2 ≤ (2704 / 10000 : T.carrier) * (A4 * w_np ^ 2) := by
          nlinarith only [hA4w2, ha2_pos]
        have hfac : 0 ≤ A4 * w_np ^ 6 := by positivity
        nlinarith only [hstep, hfac]
      have h2 : 8 * sqrtU T (A4 * (10 * a2)) * |w_np| ^ 3 ≤ (52 / 100 : T.carrier) * (A4 * w_np ^ 4) := by
        have hl_nn : 0 ≤ 8 * sqrtU T (A4 * (10 * a2)) * |w_np| ^ 3 :=
          mul_nonneg (mul_nonneg (by norm_num) (sqrtU_nonneg _ _)) (pow_nonneg hw_pos.le 3)
        have hr_nn : 0 ≤ (52 / 100 : T.carrier) * (A4 * w_np ^ 4) := by positivity
        nlinarith only [hsq, hl_nn, hr_nn]
      exact le_trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg hw_pos.le 3)) h2
    have hA1_term : |A1 * w_np| ≤ (1 / 100 : T.carrier) * (A4 * w_np ^ 4) := by
      rw [abs_mul]
      have h1 : |A1| ≤ 7 * sqrtU T (A0 * (10 * a2)) :=
        le_trans hqb.2.2.2.1 (mul_le_mul_of_nonneg_left
          (sqrtU_le_sqrtU T (mul_le_mul_of_nonneg_left hΓ'_le hqb.1)) (by norm_num))
      have hsq : (|A1| * |w_np|) ^ 2 ≤ ((1 / 100 : T.carrier) * (A4 * w_np ^ 4)) ^ 2 := by
        have h1sq : |A1| ^ 2 ≤ 490 * A0 * a2 := by
          have hs := pow_le_pow_left₀ (abs_nonneg A1) h1 2
          rw [mul_pow, sqrtU_sq T (mul_nonneg hqb.1 (by linarith only [ha2_pos]))] at hs
          linarith
        have hmul_A4 : (|A1| * |w_np|) ^ 2 * A4 ≤ 490 * (A0 * A4) * a2 * w_np ^ 2 := by
          have hl : (|A1| * |w_np|) ^ 2 * A4 = |A1| ^ 2 * (A4 * w_np ^ 2) := by
            rw [mul_pow, sq_abs w_np]; ring
          have hr : 490 * (A0 * A4) * a2 * w_np ^ 2 = (490 * A0 * a2) * (A4 * w_np ^ 2) := by ring
          rw [hl, hr]
          exact mul_le_mul_of_nonneg_right h1sq (by positivity)
        have hrhs_A4 : ((1 / 100 : T.carrier) * (A4 * w_np ^ 4)) ^ 2 * A4 =
            (1 / 10000 : T.carrier) * (A4 * w_np ^ 2) ^ 3 * w_np ^ 2 := by ring
        have hcube : (2400 * a2) ^ 3 ≤ (A4 * w_np ^ 2) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hA4w2 3
        have hstep : 490 * ((9 / 10 ^ 10 : T.carrier) * a2 ^ 2) * a2 ≤
            (1 / 10000 : T.carrier) * (2400 * a2) ^ 3 := by
          have ha3 : 0 ≤ a2 ^ 3 := pow_nonneg ha2_pos.le 3
          nlinarith only [ha3]
        have hcomb : (|A1| * |w_np|) ^ 2 * A4 ≤ ((1 / 100 : T.carrier) * (A4 * w_np ^ 4)) ^ 2 * A4 := by
          rw [hrhs_A4]
          have hstep1 : 490 * (A0 * A4) * a2 * w_np ^ 2 ≤
              490 * ((9 / 10 ^ 10 : T.carrier) * a2 ^ 2) * a2 * w_np ^ 2 := by
            have hfac : 0 ≤ 490 * a2 * w_np ^ 2 := by positivity
            nlinarith only [hA0A4, hfac]
          have hstep2 : 490 * ((9 / 10 ^ 10 : T.carrier) * a2 ^ 2) * a2 * w_np ^ 2 ≤
              (1 / 10000 : T.carrier) * (A4 * w_np ^ 2) ^ 3 * w_np ^ 2 := by
            nlinarith only [hstep, hcube, sq_nonneg w_np]
          linarith only [hmul_A4, hstep1, hstep2]
        nlinarith only [hcomb, hA4_pos]
      have hl_nn : 0 ≤ |A1| * |w_np| := mul_nonneg (abs_nonneg A1) hw_pos.le
      have hr_nn : 0 ≤ (1 / 100 : T.carrier) * (A4 * w_np ^ 4) := by positivity
      nlinarith only [hsq, hl_nn, hr_nn]
    have hQ_ge : (4 / 10 : T.carrier) * (A4 * w_np ^ 4) ≤ e₁'.dualQuartic w_np := by
      rw [dualQuartic_eq_poly_ultra]
      change (4 / 10 : T.carrier) * (A4 * w_np ^ 4) ≤ A0 + A1 * w_np + A2 * w_np ^ 2 + A3 * w_np ^ 3 + A4 * w_np ^ 4
      have h1 := (abs_le.mp hA1_term).1
      have h3 := (abs_le.mp hA3_term).1
      have hA2_nn : 0 ≤ A2 * w_np ^ 2 := mul_nonneg (by linarith only [hA2_range.1, ha2_pos]) (sq_nonneg w_np)
      have hA4w4_nn : 0 ≤ A4 * w_np ^ 4 := by positivity
      linarith only [hqb.1, h1, hA2_nn, h3, hA4w4_nn]
    have hgap'_ge : (1 / 6 : T.carrier) * (A4 * w_np ^ 4) ≤ 1 - e₁'.supportFn v_unit := by
      have h4 := (dualQuartic_part1_ultra T e₁' he₁'_sub w_np).2.2.2
      rw [huw] at h4
      have hw_le_fifth : |w_np| ≤ 1 / 5 := by linarith only [hw_b.2, hhi]
      have hden_le : 2 * (1 + w_np ^ 2) ^ 2 ≤ 22 / 10 := by
        have hsq : w_np ^ 2 ≤ 1 / 25 := by rw [← sq_abs w_np]; nlinarith only [hw_le_fifth, abs_nonneg w_np]
        nlinarith only [hsq, sq_nonneg w_np]
      have hden_pos : (0 : T.carrier) < 2 * (1 + w_np ^ 2) ^ 2 := by positivity
      have hstep : (1 / 6 : T.carrier) * (A4 * w_np ^ 4) ≤ e₁'.dualQuartic w_np / (2 * (1 + w_np ^ 2) ^ 2) := by
        rw [le_div_iff₀ hden_pos]
        have hnn : 0 ≤ A4 * w_np ^ 4 := by positivity
        nlinarith only [hQ_ge, hden_le, hnn]
      linarith only [hstep, h4]
    have hdiff_eq : npDiff e₁ e₂ φ = r * (1 - e₁'.supportFn v_unit) := by
      have hnp : npDiff e₁ e₂ φ = e₂.supportFn u - e₁.supportFn u := by
        unfold npDiff supportTheta; rw [cosU_pi_div_two_add, sinU_pi_div_two_add]
      rw [hnp]
      have hdiff_v : (e₂.northNorm e₂).supportFn (v1, v2) - e₁'.supportFn (v1, v2) =
          e₂.supportFn u - e₁.supportFn u := by
        dsimp only [e₁', northNorm]
        rw [e₂.affineMap_supportFn, e₁.affineMap_supportFn]
        dsimp only
        change (_ + e₂.supportFn (m11 * v1 + 0 * v2, m12 * v1 + m22 * v2)) -
          (_ + e₁.supportFn (m11 * v1 + 0 * v2, m12 * v1 + m22 * v2)) = _
        rw [hAT]; ring
      have hhom : ∀ (e : ShapeEllipseU T), e.supportFn (v1, v2) = r * e.supportFn v_unit := fun e => by
        have hq : e.quadForm (v1, v2) = r ^ 2 * e.quadForm v_unit := by
          simp only [quadForm, v_unit]; field_simp [hr_pos.ne']
        have hw : e.halfWidth (v1, v2) = r * e.halfWidth v_unit := by
          simp only [halfWidth, hq, sqrtU_mul T (sq_nonneg r), sqrtU_sq_eq_abs, abs_of_pos hr_pos]
        simp only [supportFn, hw, v_unit]; field_simp [hr_pos.ne']
      have he2'_1 : (e₂.northNorm e₂).supportFn v_unit = 1 := by
        have h1 := (subset_iff_supportFn_le T (e₂.northNorm e₂) (unitDisk T)).mp
          (by rw [e₂.northNorm_self, unitDisk_toSet]) v_unit
        have h2 := (subset_iff_supportFn_le T (unitDisk T) (e₂.northNorm e₂)).mp
          (by rw [e₂.northNorm_self, unitDisk_toSet]) v_unit
        have hu1 : (unitDisk T).supportFn v_unit = 1 := by
          simp [unitDisk, supportFn, halfWidth, quadForm, hv_unit, sqrtU_one]
        linarith
      rw [← hdiff_v, hhom (e₂.northNorm e₂), hhom e₁', he2'_1]; ring
    rw [hdiff_eq]
    have hw_sq_ge : (1 / 9 : T.carrier) * φ ^ 2 ≤ w_np ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hw_b.1 2
      rw [mul_pow, sq_abs, sq_abs] at h; nlinarith only [h]
    have hA4w4_ge : 2400 * a2 * ((1 / 9 : T.carrier) * φ ^ 2) ≤ A4 * w_np ^ 4 := by
      have h1 : A4 * w_np ^ 4 = (A4 * w_np ^ 2) * w_np ^ 2 := by ring
      rw [h1]; exact mul_le_mul hA4w2 hw_sq_ge (by positivity) (by positivity)
    have h40 : 40 * a2 * φ ^ 2 ≤ 1 - e₁'.supportFn v_unit := by
      nlinarith only [hgap'_ge, hA4w4_ge, ha2_pos, sq_nonneg φ]
    have h40_nn : 0 ≤ 40 * a2 * φ ^ 2 := by positivity
    nlinarith only [h40, h40_nn, hr_b.1]
  · intro φ hφ
    have hsqrt_le : sqrtU T (a0 / a2) ≤ (1 / 100 : T.carrier) * r_e := by
      have h1 : a0 / a2 ≤ (1 / 10 ^ 10 : T.carrier) * (a2 / Δ) := by
        rw [div_le_iff₀ ha2_pos]
        have h3 : (1 / 10 ^ 10 : T.carrier) * (a2 / Δ) * a2 = (1 / 10 ^ 10 : T.carrier) * a2 ^ 2 / Δ := by
          field_simp [hΔ_pos.ne']
        rw [h3, le_div_iff₀ hΔ_pos]; exact hdom
      have h2 : sqrtU T (a0 / a2) ≤ (1 / 10 ^ 5 : T.carrier) * ρΔ := by
        calc sqrtU T (a0 / a2) ≤ sqrtU T ((1 / 10 ^ 10 : T.carrier) * (a2 / Δ)) := sqrtU_le_sqrtU T h1
          _ = sqrtU T (1 / 10 ^ 10 : T.carrier) * ρΔ := sqrtU_mul T (by positivity)
          _ = (1 / 10 ^ 5 : T.carrier) * ρΔ := by
              have h10 : (1 / 10 ^ 10 : T.carrier) = (1 / 10 ^ 5 : T.carrier) ^ 2 := by norm_num
              rw [h10, sqrtU_sq_eq_abs, abs_of_pos (by norm_num : (0 : T.carrier) < 1 / 10 ^ 5)]
      dsimp only [r_e]; linarith only [h2, hρΔ_pos]
    have hφ_r : |φ| ≤ r_e := le_trans hφ (by nlinarith only [hsqrt_le, sqrtU_nonneg T (a0 / a2)])
    have hφ_in := abs_le.mp hφ_r
    have hlo := (taylor2_boundsU T e₁ e₂ (a := piU T / 2 - r_e) (b := piU T / 2 + r_e)
      (m := a2) (M := 3 * a2) (fun θ h1 h2 => by
        dsimp only [r_e, ρΔ, a2, Δ] at h1 h2
        have h' := h3a (θ - piU T / 2) (by linarith) (by linarith)
        have hrw : piU T / 2 + (θ - piU T / 2) = θ := by ring
        unfold npDiff2 at h'; rw [hrw] at h'; exact ⟨h'.1.le, h'.2.le⟩)
      (θ₁ := piU T / 2) (θ₂ := piU T / 2 + φ)
      (by linarith [hρΔ_pos]) (by linarith [hρΔ_pos]) (by linarith [hφ_in.1]) (by linarith [hφ_in.2])).1
    dsimp only at hlo
    rw [show (piU T / 2 + φ) - piU T / 2 = φ by ring] at hlo
    have ha0' : e₂.supportTheta (piU T / 2) - e₁.supportTheta (piU T / 2) = a0 := by simp [a0, a0Edge, npDiff]
    have ha1' : e₂.supportDeriv1 (piU T / 2) - e₁.supportDeriv1 (piU T / 2) = a1Edge e₁ e₂ := by
      simp [a1Edge, npDiff1]
    rw [ha0', ha1'] at hlo
    have ha1φ : |a1Edge e₁ e₂ * φ| ≤ (6 / 100 : T.carrier) * a0 := by
      rw [abs_mul]
      have h1 : |a1Edge e₁ e₂| * |φ| ≤ (6 * sqrtU T (a0 * a2)) * ((1 / 100 : T.carrier) * sqrtU T (a0 / a2)) :=
        mul_le_mul ha1_le hφ (abs_nonneg φ) (mul_nonneg (by norm_num) (sqrtU_nonneg _ _))
      have hmul : sqrtU T (a0 * a2) * sqrtU T (a0 / a2) = a0 := by
        rw [← sqrtU_mul T (mul_nonneg ha0_nn ha2_pos.le)]
        have heq : a0 * a2 * (a0 / a2) = a0 ^ 2 := by field_simp [ha2_pos.ne']
        rw [heq, sqrtU_sq_eq_abs, abs_of_nonneg ha0_nn]
      have h2 : (6 * sqrtU T (a0 * a2)) * ((1 / 100 : T.carrier) * sqrtU T (a0 / a2)) =
          (6 / 100 : T.carrier) * a0 := by
        calc (6 * sqrtU T (a0 * a2)) * ((1 / 100 : T.carrier) * sqrtU T (a0 / a2))
            = (6 / 100 : T.carrier) * (sqrtU T (a0 * a2) * sqrtU T (a0 / a2)) := by ring
          _ = (6 / 100 : T.carrier) * a0 := by rw [hmul]
      linarith only [h1, h2]
    have hneg := (abs_le.mp ha1φ).1
    have hsq_nn : 0 ≤ a2 / 2 * φ ^ 2 := by positivity
    change (1 / 2 : T.carrier) * a0 ≤ e₂.supportTheta (piU T / 2 + φ) - e₁.supportTheta (piU T / 2 + φ)
    linarith only [hlo, hneg, hsq_nn, ha0_nn]

/-! ### Part 6: Lemma 4.6 (`lem:boost_floor`) — Universal Boost-Scale Floor -/

/-- Dual-quartic scale `Λ(F) = max_{0 ≤ k ≤ 4} |A_k(F)|`. -/
def dualScale {T : UltraTree} (F : ShapeEllipseU T) : T.carrier :=
  max (max |F.dualCoeff0| |F.dualCoeff1|)
    (max (max |F.dualCoeff2| |F.dualCoeff3|) |F.dualCoeff4|)

lemma dualScale_nonneg {T : UltraTree} (F : ShapeEllipseU T) : 0 ≤ dualScale F :=
  le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))

lemma dualScale_le_20_main {T : UltraTree} (F : ShapeEllipseU T) (hFB : F.toSet ⊆ unitDisk2DU T) :
    dualScale F ≤ 20 * max (max F.dualCoeff0 (max 0 F.dualCoeff2)) F.dualCoeff4 := by
  have hq_nn : ∀ w : T.carrier,
      0 ≤ F.dualCoeff0 + F.dualCoeff1 * w + F.dualCoeff2 * w ^ 2 +
        F.dualCoeff3 * w ^ 3 + F.dualCoeff4 * w ^ 4 := fun w => by
    rw [← dualQuartic_eq_poly_ultra]
    exact (dualQuartic_part1_ultra T F hFB w).2.1
  have hqb := nonneg_quartic_coeff_bounds_ultra T
    F.dualCoeff0 F.dualCoeff1 F.dualCoeff2 F.dualCoeff3 F.dualCoeff4 hq_nn
  set M := max (max F.dualCoeff0 (max 0 F.dualCoeff2)) F.dualCoeff4
  have hA0 : F.dualCoeff0 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hA2p : max 0 F.dualCoeff2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hA4 : F.dualCoeff4 ≤ M := le_max_right _ _
  have hM_nn : 0 ≤ M := le_trans hqb.1 hA0
  have hsqrt04 : sqrtU T (F.dualCoeff0 * F.dualCoeff4) ≤ M := by
    have hmul : F.dualCoeff0 * F.dualCoeff4 ≤ M ^ 2 := by
      rw [sq]; exact mul_le_mul hA0 hA4 hqb.2.1 hM_nn
    have hsq := sqrtU_sq T (mul_nonneg hqb.1 hqb.2.1)
    nlinarith only [hmul, hsq, sqrtU_nonneg T (F.dualCoeff0 * F.dualCoeff4), hM_nn]
  have hΓ : max 0 F.dualCoeff2 + 2 * sqrtU T (F.dualCoeff0 * F.dualCoeff4) ≤ 3 * M := by
    linarith only [hA2p, hsqrt04]
  have hΓ_nn : 0 ≤ max 0 F.dualCoeff2 + 2 * sqrtU T (F.dualCoeff0 * F.dualCoeff4) :=
    add_nonneg (le_max_left _ _) (mul_nonneg (by norm_num) (sqrtU_nonneg _ _))
  have hA1 : |F.dualCoeff1| ≤ 20 * M := by
    have h1 := hqb.2.2.2.1
    have hmul : F.dualCoeff0 * (max 0 F.dualCoeff2 + 2 * sqrtU T (F.dualCoeff0 * F.dualCoeff4)) ≤ 4 * M ^ 2 := by
      have : F.dualCoeff0 * (max 0 F.dualCoeff2 + 2 * sqrtU T (F.dualCoeff0 * F.dualCoeff4)) ≤ M * (3 * M) :=
        mul_le_mul hA0 hΓ hΓ_nn hM_nn
      nlinarith only [this, sq_nonneg M]
    have hsq := sqrtU_sq T (mul_nonneg hqb.1 hΓ_nn)
    have h2 : sqrtU T (F.dualCoeff0 * (max 0 F.dualCoeff2 + 2 * sqrtU T (F.dualCoeff0 * F.dualCoeff4))) ≤ 2 * M := by
      nlinarith only [hmul, hsq, sqrtU_nonneg T (F.dualCoeff0 * (max 0 F.dualCoeff2 + 2 * sqrtU T (F.dualCoeff0 * F.dualCoeff4))), hM_nn]
    linarith only [h1, h2, hM_nn]
  have hA3 : |F.dualCoeff3| ≤ 20 * M := by
    have h1 := hqb.2.2.2.2
    have hmul : F.dualCoeff4 * (max 0 F.dualCoeff2 + 2 * sqrtU T (F.dualCoeff0 * F.dualCoeff4)) ≤ 4 * M ^ 2 := by
      have : F.dualCoeff4 * (max 0 F.dualCoeff2 + 2 * sqrtU T (F.dualCoeff0 * F.dualCoeff4)) ≤ M * (3 * M) :=
        mul_le_mul hA4 hΓ hΓ_nn hM_nn
      nlinarith only [this, sq_nonneg M]
    have hsq := sqrtU_sq T (mul_nonneg hqb.2.1 hΓ_nn)
    have h2 : sqrtU T (F.dualCoeff4 * (max 0 F.dualCoeff2 + 2 * sqrtU T (F.dualCoeff0 * F.dualCoeff4))) ≤ 2 * M := by
      nlinarith only [hmul, hsq, sqrtU_nonneg T (F.dualCoeff4 * (max 0 F.dualCoeff2 + 2 * sqrtU T (F.dualCoeff0 * F.dualCoeff4))), hM_nn]
    linarith only [h1, h2, hM_nn]
  have hA2_abs : |F.dualCoeff2| ≤ 20 * M := by
    rw [abs_le]
    constructor
    · linarith only [hqb.2.2.1, hsqrt04, hM_nn]
    · linarith only [le_max_right (0 : T.carrier) F.dualCoeff2, hA2p, hM_nn]
  unfold dualScale
  exact max_le (max_le (by rw [abs_of_nonneg hqb.1]; linarith) hA1)
    (max_le (max_le hA2_abs hA3) (by rw [abs_of_nonneg hqb.2.1]; linarith))

/-- Lemma 4.6 (`lem:boost_floor`): Universal Boost-Scale Floor. -/
theorem lem_4_6_boost_floor {T : UltraTree} (F : ShapeEllipseU T)
    (hFB : F.toSet ⊆ unitDisk2DU T) (ηTilde a4_box ρ Λ_B : T.carrier)
    (hη0 : 0 ≤ ηTilde) (hη_inf : IsInfinitesimal ηTilde)
    (hΛ_F : IsLittleO ηTilde (dualScale F))
    (ha4_pos : 0 < a4_box) (ha4_le : a4_box ≤ 5 * ηTilde)
    (hρ_pos : 0 < ρ) (hρ_inf : IsInfinitesimal ρ)
    (hΛ_B_eq : Λ_B = ρ ^ 2 * a4_box) :
    IsLittleO Λ_B (dualScale (boostShapeEllipseU F ρ hFB hρ_pos)) := by
  set F' := boostShapeEllipseU F ρ hFB hρ_pos
  set γ := boostGammaU ρ F
  have hγ_pos : 0 < γ := boostGammaU_pos T F ρ hFB hρ_pos
  have hΛ_B_pos : 0 < Λ_B := by rw [hΛ_B_eq]; positivity
  have hΛ_B_inf : IsInfinitesimal Λ_B := by
    rw [hΛ_B_eq]
    have hρ2 : IsInfinitesimal (ρ ^ 2) := by
      rw [sq]; exact IsInfinitesimal.mul_finite hρ_inf (IsInfinitesimal.isFinite hρ_inf)
    have ha4_fin : IsFinite a4_box := by
      refine ⟨1, ?_⟩
      rw [abs_of_pos ha4_pos, map_one]
      have h1 := (isInfinitesimal_iff_lt.mp hη_inf) (1 / 5) (by norm_num)
      rw [abs_of_nonneg hη0] at h1
      have : ofReal T (1 / 5) = (1 / 5 : T.carrier) := by rw [map_div₀, map_one, map_ofNat]
      rw [this] at h1; linarith
    exact IsInfinitesimal.mul_finite hρ2 ha4_fin
  have hcoeffs := boostShapeEllipseU_dualCoeffs T F ρ hFB hρ_pos
  dsimp only at hcoeffs
  have hF_cy : -1 ≤ F.cy ∧ F.cy ≤ 1 ∧ F.s22 ≤ 1 := by
    have h1 := (subset_iff_supportFn_le T F (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, 1)
    have h2 := (subset_iff_supportFn_le T F (unitDisk T)).mp (by rwa [unitDisk_toSet]) (0, -1)
    have hu1 : (unitDisk T).supportFn (0, 1) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
    have hu2 : (unitDisk T).supportFn (0, -1) = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, sqrtU_one]
    have hw : F.halfWidth (0, 1) = sqrtU T F.s22 := by simp [halfWidth, quadForm]
    have hw2 : F.halfWidth (0, -1) = sqrtU T F.s22 := by simp [halfWidth, quadForm]
    rw [hu1] at h1; rw [hu2] at h2
    simp only [supportFn, hw, hw2] at h1 h2
    have hw_nn : 0 ≤ sqrtU T F.s22 := sqrtU_nonneg _ _
    have hw_le1 : sqrtU T F.s22 ≤ 1 := by linarith
    have hs22_le : F.s22 ≤ 1 := by
      have hsq := sqrtU_sq T F.s22_pos.le
      nlinarith only [hsq, hw_nn, hw_le1]
    exact ⟨by linarith, by linarith, hs22_le⟩
  have hA4_le4 : F.dualCoeff4 ≤ 4 := by
    unfold ShapeEllipseU.dualCoeff4; nlinarith only [hF_cy.1, hF_cy.2.1, F.s22_pos]
  have hρ_le1 : ρ ≤ 1 := by
    have h := (isInfinitesimal_iff_lt.mp hρ_inf) 1 zero_lt_one
    rw [abs_of_pos hρ_pos, map_one] at h; exact h.le
  have hγ_le : γ ≤ (1 / 4 : T.carrier) * ρ⁻¹ ^ 2 * F.dualCoeff0 + 1 + ρ ^ 2 := by
    unfold γ boostGammaU
    nlinarith only [hF_cy.2.2, sq_nonneg F.cy, hA4_le4, sq_nonneg ρ]
  have hF'_A0 : |F'.dualCoeff0| ≤ dualScale F' := le_trans (le_max_left _ _) (le_max_left _ _)
  have hF'_A2 : |F'.dualCoeff2| ≤ dualScale F' :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hF'_A4 : |F'.dualCoeff4| ≤ dualScale F' := le_trans (le_max_right _ _) (le_max_right _ _)
  have hF'_nn : 0 ≤ F'.dualCoeff0 ∧ 0 ≤ F'.dualCoeff4 := by
    have hsub := boostShapeEllipseU_subset_unitDisk T F ρ hFB hρ_pos
    have hq_nn : ∀ w, 0 ≤ F'.dualCoeff0 + F'.dualCoeff1 * w + F'.dualCoeff2 * w ^ 2 +
        F'.dualCoeff3 * w ^ 3 + F'.dualCoeff4 * w ^ 4 := fun w => by
      rw [← dualQuartic_eq_poly_ultra]; exact (dualQuartic_part1_ultra T F' hsub w).2.1
    have hqb := nonneg_quartic_coeff_bounds_ultra T
      F'.dualCoeff0 F'.dualCoeff1 F'.dualCoeff2 F'.dualCoeff3 F'.dualCoeff4 hq_nn
    exact ⟨hqb.1, hqb.2.1⟩
  by_cases hcase : (1 : T.carrier) ≤ ρ⁻¹ ^ 2 * F.dualCoeff0
  · have hγ_le' : γ ≤ (9 / 4 : T.carrier) * (ρ⁻¹ ^ 2 * F.dualCoeff0) := by
      have hρ2_le1 : ρ ^ 2 ≤ 1 := by nlinarith only [hρ_pos, hρ_le1]
      nlinarith only [hγ_le, hcase, hρ2_le1]
    have hA0'_ge : (4 / 9 : T.carrier) ≤ F'.dualCoeff0 := by
      rw [hcoeffs.1, le_div_iff₀ hγ_pos]
      nlinarith only [hγ_le', hcase]
    have hscale_ge : (4 / 9 : T.carrier) ≤ dualScale F' := by
      rw [abs_of_nonneg hF'_nn.1] at hF'_A0; linarith
    have hscale_pos : 0 < dualScale F' := by linarith
    rw [isLittleO_pos_iff hΛ_B_pos.le hscale_pos]
    intro C hC
    have h := (isInfinitesimal_iff_lt.mp hΛ_B_inf) (4 / (9 * C)) (by positivity)
    rw [abs_of_pos hΛ_B_pos] at h
    have hC_pos : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
    have hmap : ofReal T C * ofReal T (4 / (9 * C)) = (4 / 9 : T.carrier) := by
      rw [← map_mul]
      have hR : C * (4 / (9 * C)) = 4 / 9 := by field_simp [hC.ne']
      rw [hR, map_div₀, map_ofNat, map_ofNat]
    have hmul := mul_lt_mul_of_pos_left h hC_pos
    rw [hmap] at hmul
    linarith only [hmul, hscale_ge]
  · push Not at hcase
    have hρ2_le : ρ ^ 2 ≤ 1 / 2 := by
      have h := (isInfinitesimal_iff_lt.mp hρ_inf) (1 / 2) (by norm_num)
      rw [abs_of_pos hρ_pos, map_div₀, map_one, map_ofNat] at h
      nlinarith only [h, hρ_pos]
    have hγ_le2 : γ ≤ 2 := by linarith only [hγ_le, hcase, hρ2_le]
    have hmain := dualScale_le_20_main F hFB
    have hscaleF_pos : 0 < dualScale F := lt_of_le_of_ne (dualScale_nonneg F) (Ne.symm hΛ_F.1)
    have hη_le_F : ∀ C : ℝ, 0 < C → ofReal T C * ηTilde ≤ dualScale F := fun C hC =>
      (isLittleO_pos_iff hη0 hscaleF_pos).mp hΛ_F C hC
    have hmax_ge : dualScale F / 20 ≤ max (max F.dualCoeff0 (max 0 F.dualCoeff2)) F.dualCoeff4 := by
      linarith only [hmain]
    rcases le_max_iff.mp hmax_ge with h02 | h4
    · rcases le_max_iff.mp h02 with h0 | h2
      · have hA0' : ρ⁻¹ ^ 2 * (dualScale F / 20) / 2 ≤ dualScale F' := by
          have h1 : ρ⁻¹ ^ 2 * F.dualCoeff0 / 2 ≤ F'.dualCoeff0 := by
            rw [hcoeffs.1]
            exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (by linarith only [h0, hscaleF_pos])) hγ_pos hγ_le2
          rw [abs_of_nonneg hF'_nn.1] at hF'_A0
          have h2 : ρ⁻¹ ^ 2 * (dualScale F / 20) ≤ ρ⁻¹ ^ 2 * F.dualCoeff0 :=
            mul_le_mul_of_nonneg_left h0 (sq_nonneg _)
          linarith only [h1, h2, hF'_A0]
        have hscaleF'_pos : 0 < dualScale F' := lt_of_lt_of_le (by positivity) hA0'
        rw [isLittleO_pos_iff hΛ_B_pos.le hscaleF'_pos]
        intro C hC
        have hle := hη_le_F (200 * C) (by positivity)
        have hΛB_le : Λ_B ≤ 5 * ηTilde := by rw [hΛ_B_eq]; nlinarith only [ha4_le, ha4_pos, hρ2_le]
        have hρinv_ge : (1 : T.carrier) ≤ ρ⁻¹ ^ 2 := by
          rw [inv_pow, one_le_inv₀ (sq_pos_of_pos hρ_pos)]; linarith only [hρ2_le]
        have hstep : dualScale F / 40 ≤ dualScale F' := by
          have : 1 * (dualScale F / 20) ≤ ρ⁻¹ ^ 2 * (dualScale F / 20) :=
            mul_le_mul_of_nonneg_right hρinv_ge (by linarith only [hscaleF_pos])
          linarith only [this, hA0']
        have hC_pos : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
        have hmap : ofReal T (200 * C) = 200 * ofReal T C := by rw [map_mul, map_ofNat]
        rw [hmap] at hle
        nlinarith only [hΛB_le, hle, hstep, hC_pos]
      · have hA2_pos : 0 < F.dualCoeff2 := by
          have : 0 < max 0 F.dualCoeff2 := by linarith only [h2, hscaleF_pos]
          by_contra hle; push Not at hle; rw [max_eq_left hle] at this; linarith
        rw [max_eq_right hA2_pos.le] at h2
        have hA2' : dualScale F / 40 ≤ dualScale F' := by
          have h1 : F.dualCoeff2 / 2 ≤ F'.dualCoeff2 := by
            rw [hcoeffs.2.2.1]; exact div_le_div_of_nonneg_left hA2_pos.le hγ_pos hγ_le2
          have h2' : F'.dualCoeff2 ≤ dualScale F' := le_trans (le_abs_self _) hF'_A2
          linarith only [h1, h2', h2]
        have hscaleF'_pos : 0 < dualScale F' := by linarith only [hA2', hscaleF_pos]
        rw [isLittleO_pos_iff hΛ_B_pos.le hscaleF'_pos]
        intro C hC
        have hle := hη_le_F (200 * C) (by positivity)
        have hΛB_le : Λ_B ≤ 5 * ηTilde := by rw [hΛ_B_eq]; nlinarith only [ha4_le, ha4_pos, hρ2_le]
        have hC_pos : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
        have hmap : ofReal T (200 * C) = 200 * ofReal T C := by rw [map_mul, map_ofNat]
        rw [hmap] at hle
        nlinarith only [hΛB_le, hle, hA2', hC_pos]
    · have hA4_pos : 0 < F.dualCoeff4 := by linarith only [h4, hscaleF_pos]
      have hA4' : ρ ^ 2 * (dualScale F / 40) ≤ dualScale F' := by
        have h1 : ρ ^ 2 * F.dualCoeff4 / 2 ≤ F'.dualCoeff4 := by
          rw [hcoeffs.2.2.2.2]
          exact div_le_div_of_nonneg_left (by positivity) hγ_pos hγ_le2
        rw [abs_of_nonneg hF'_nn.2] at hF'_A4
        have h2 : ρ ^ 2 * (dualScale F / 20) ≤ ρ ^ 2 * F.dualCoeff4 :=
          mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
        linarith only [h1, h2, hF'_A4]
      have hscaleF'_pos : 0 < dualScale F' := lt_of_lt_of_le (by positivity) hA4'
      rw [isLittleO_pos_iff hΛ_B_pos.le hscaleF'_pos]
      intro C hC
      have hle := hη_le_F (200 * C) (by positivity)
      have hmap : ofReal T (200 * C) = 200 * ofReal T C := by rw [map_mul, map_ofNat]
      rw [hmap] at hle
      have hC_pos : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
      rw [hΛ_B_eq]
      have hstep : ofReal T C * a4_box ≤ dualScale F / 40 := by nlinarith only [ha4_le, hle, hC_pos]
      have hmul := mul_le_mul_of_nonneg_left hstep (sq_nonneg ρ)
      have heq : ρ ^ 2 * (ofReal T C * a4_box) = ofReal T C * (ρ ^ 2 * a4_box) := by ring
      linarith only [hmul, heq, hA4']

end EllipseOrders
