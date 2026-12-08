module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.QuadSandwich
public import EllipseOrders.Proofs.ProductRamsey
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section

/-!
# Contiguous 7-Vertex Antipodal-Witness Lemma (`lem:7vertex`)

Formalizes Lemma 4.5 (`lem:7vertex`) of the paper over every `T : UltraTree`:
- Standard `SO^+(2,1)` antipodal map (`rotate ∘ boostShapeEllipseU ∘ rotate`) carrying any two
  distinct standard unit vectors `p₁, p₂ ∈ S¹_ℝ` to `(0, +1)` and `(0, -1)` while preserving
  `nearDisk` (up to a standard constant factor) and the ceiling dual-quartic lower bound at `(±1, 0)`;
- Strict curvature lower bound `g_x'' ≥ 2 L = (c₀ / 4) Λ` for ellipses squeezed against a ceiling
  with antipodal contact near `(0, ±1)`;
- Inclusion proximity `(P1)`, Meet/Join locks `(P2)`, Transfer `(P3)`, and the 7-vertex `[3]^2`
  contradiction `D₂ ≪ D₂' ≪ D₂`;
- Full `lem_4_5_seven_vertex` via two 3D Product Ramsey passes (`8` colors then `2` colors).
-/

namespace EllipseOrders

open Filter UltraTree ShapeEllipseU

private lemma isLittleO_lt_mul_of_pos {T : UltraTree} {x y : T.carrier}
    (h : IsLittleO x y) (hx : 0 ≤ x) (hy : 0 < y) {c : ℝ} (hc : 0 < c) :
    x < ofReal T c * y := by
  have h2 := (isLittleO_pos_iff hx hy).mp h (2 / c) (div_pos two_pos hc)
  have hcp : 0 < ofReal T c := by simpa [map_zero] using (ofReal_lt_iff T).2 hc
  have hmul : ofReal T c * (ofReal T (2 / c) * x) ≤ ofReal T c * y :=
    mul_le_mul_of_nonneg_left h2 hcp.le
  have hsimp : ofReal T c * (ofReal T (2 / c) * x) = 2 * x := by
    rw [← mul_assoc, ← map_mul, mul_div_cancel₀ 2 hc.ne', map_ofNat]
  rw [hsimp] at hmul
  have hpos : 0 < ofReal T c * y := mul_pos hcp hy
  linarith

/-! ### Part 1: Core `[3]^2` Seven-Vertex Antipodal Contradiction -/

set_option maxHeartbeats 800000 in
/-- Strict convexity of `g = h_B - h_A` on `[-1/4, 1/4]` around the north pole `(0, +1)`
for any `A ⊆ B ⊆ B²_T` with `B.nearDisk η`, `A ⊆ F` (`1 - h_F(±1, 0) ≥ c₀ Λ`),
`η ≪ Λ`, and antipodal near-unit contacts `h_A(π/2 + θ₁), h_A(-π/2 + θ₂) ≥ 1 - η`. -/
lemma antipodal_contact_strict_convex {T : UltraTree}
    (A B F : ShapeEllipseU T) (η Λ : T.carrier) (c₀ : ℝ)
    (hc₀ : 0 < c₀) (hη0 : 0 ≤ η) (hη_inf : IsInfinitesimal η)
    (hΛ_pos : 0 < Λ) (hη_o_Λ : IsLittleO η Λ)
    (hAB : A.toSet ⊆ B.toSet) (hBB : B.toSet ⊆ unitDisk2DU T)
    (hAF : A.toSet ⊆ F.toSet) (hFB : F.toSet ⊆ unitDisk2DU T)
    (hB_near : B.nearDisk η)
    (hF_east : ofReal T c₀ * Λ ≤ 1 - F.supportFn (1, 0))
    (hF_west : ofReal T c₀ * Λ ≤ 1 - F.supportFn (-1, 0))
    {θ₁ θ₂ : T.carrier} (hθ₁ : IsInfinitesimal θ₁) (hθ₂ : IsInfinitesimal θ₂)
    (hA_np : 1 - η ≤ A.supportTheta (piU T / 2 + θ₁))
    (hA_sp : 1 - η ≤ A.supportTheta (-(piU T / 2) + θ₂)) :
    let L := ofReal T (c₀ / 8) * Λ
    (∀ φ : T.carrier, |φ| ≤ (1 / 4 : T.carrier) → 2 * L ≤ npDiff2 A B φ) ∧
    ∃ θx : T.carrier, IsInfinitesimal θx ∧ |θx| < (1 / 4 : T.carrier) ∧
      npDiff1 A B θx = 0 ∧
      ∀ φ : T.carrier, |φ| ≤ (1 / 4 : T.carrier) →
        npDiff A B θx + L * (φ - θx) ^ 2 ≤ npDiff A B φ := by
  have hA_disk : A.toSet ⊆ unitDisk2DU T := hAB.trans hBB
  -- Basic bounds on `A` from `A ⊆ B²_T`
  have hA_sup_le1 : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 → A.supportFn u ≤ 1 := fun u hu => by
    have h := (subset_iff_supportFn_le T A (unitDisk T)).mp (by rwa [unitDisk_toSet]) u
    have hu1 : (unitDisk T).supportFn u = 1 := by simp [unitDisk, supportFn, halfWidth, quadForm, hu, sqrtU_one]
    linarith
  have hA_hw_le1 : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 → A.halfWidth u ≤ 1 := fun u hu => by
    have h1 := hA_sup_le1 u hu
    have h2 := hA_sup_le1 (-u.1, -u.2) (by linarith)
    have hsum : A.supportFn u + A.supportFn (-u.1, -u.2) = 2 * A.halfWidth u := by
      have hqn : A.quadForm (-u.1, -u.2) = A.quadForm u := by simp [quadForm]
      simp only [supportFn, halfWidth, hqn]; ring
    linarith
  have hA_q_le1 : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 → A.quadForm u ≤ 1 := fun u hu => by
    have hw := hA_hw_le1 u hu
    have hwnn : 0 ≤ A.halfWidth u := sqrtU_nonneg _ _
    rw [← A.halfWidth_sq u]; nlinarith only [hw, hwnn]
  have hs11_le1 : A.s11 ≤ 1 := by simpa [quadForm] using hA_q_le1 (1, 0) (by norm_num)
  have hs22_le1 : A.s22 ≤ 1 := by simpa [quadForm] using hA_q_le1 (0, 1) (by norm_num)
  -- `I₂ - Σ_A ⪰ 0` gives `s12² ≤ (1 - s11) * (1 - s22)`
  have hs12_psd : A.s12 ^ 2 ≤ (1 - A.s11) * (1 - A.s22) := by
    have hall : ∀ x y : T.carrier, 0 ≤ (1 - A.s11) * x ^ 2 - 2 * A.s12 * x * y + (1 - A.s22) * y ^ 2 := by
      intro x y
      by_cases h0 : x ^ 2 + y ^ 2 = 0
      · have hx : x = 0 := by nlinarith only [h0, sq_nonneg x, sq_nonneg y]
        have hy : y = 0 := by nlinarith only [h0, sq_nonneg x, sq_nonneg y]
        simp [hx, hy]
      · have hr_pos : 0 < sqrtU T (x ^ 2 + y ^ 2) :=
          sqrtU_pos T (lt_of_le_of_ne (by positivity) (Ne.symm h0))
        set r := sqrtU T (x ^ 2 + y ^ 2)
        have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := sqrtU_sq T (by positivity)
        have hunit : (x / r) ^ 2 + (y / r) ^ 2 = 1 := by field_simp [hr_pos.ne']; linarith
        have hq := hA_q_le1 (x / r, y / r) hunit
        have hmul := mul_le_mul_of_nonneg_left hq (sq_nonneg r)
        have hid : r ^ 2 * A.quadForm (x / r, y / r) = A.s11 * x ^ 2 + 2 * A.s12 * x * y + A.s22 * y ^ 2 := by
          simp only [quadForm]; field_simp [hr_pos.ne']
        rw [hid] at hmul
        nlinarith only [hmul, hr_sq]
    by_cases h1 : 1 - A.s11 = 0
    · rw [h1, zero_mul]
      by_contra hpos; push Not at hpos
      have hne : A.s12 ≠ 0 := fun hz => by rw [hz] at hpos; norm_num at hpos
      have hval := hall ((1 - A.s22 + 1) / (2 * A.s12)) 1
      rw [h1] at hval
      have hsimp : 0 * ((1 - A.s22 + 1) / (2 * A.s12)) ^ 2 -
          2 * A.s12 * ((1 - A.s22 + 1) / (2 * A.s12)) * 1 + (1 - A.s22) * 1 ^ 2 = -1 := by
        field_simp [hne]; ring
      linarith
    · have h1p : 0 < 1 - A.s11 := lt_of_le_of_ne (by linarith) (Ne.symm h1)
      have hval := hall A.s12 (1 - A.s11)
      have hfac : (1 - A.s11) * A.s12 ^ 2 - 2 * A.s12 * A.s12 * (1 - A.s11) +
          (1 - A.s22) * (1 - A.s11) ^ 2 =
          (1 - A.s11) * ((1 - A.s11) * (1 - A.s22) - A.s12 ^ 2) := by ring
      rw [hfac] at hval
      nlinarith only [hval, h1p]
  -- Ceiling gap at `(±1, 0)` forces `Δ := 1 - A.s11 ≥ c₀ Λ + |A.cx|`
  set Δ := 1 - A.s11
  have hΔ_ge : ofReal T c₀ * Λ + |A.cx| ≤ Δ := by
    have he := (subset_iff_supportFn_le T A F).mp hAF (1, 0)
    have hw := (subset_iff_supportFn_le T A F).mp hAF (-1, 0)
    have h1 : A.supportFn (1, 0) = A.cx + sqrtU T A.s11 := by simp [supportFn, halfWidth, quadForm]
    have h2 : A.supportFn (-1, 0) = -A.cx + sqrtU T A.s11 := by simp [supportFn, halfWidth, quadForm]
    have hwx : sqrtU T A.s11 + |A.cx| ≤ 1 - ofReal T c₀ * Λ := by
      rcases le_total 0 A.cx with hcx | hcx
      · rw [abs_of_nonneg hcx]; linarith only [h1, he, hF_east]
      · rw [abs_of_nonpos hcx]; linarith only [h2, hw, hF_west]
    have hs11_lo : 0 ≤ sqrtU T A.s11 := sqrtU_nonneg _ _
    have hs11_sq : sqrtU T A.s11 ^ 2 = A.s11 := sqrtU_sq T A.hs11.le
    have hs11_le_1 : sqrtU T A.s11 ≤ 1 := by nlinarith only [hs11_sq, hs11_le1, hs11_lo]
    have h1ms : 1 - sqrtU T A.s11 ≤ 1 - A.s11 := by nlinarith only [hs11_sq, hs11_lo, hs11_le_1]
    dsimp only [Δ]; linarith only [hwx, h1ms]
  have hc₀_posT : 0 < ofReal T c₀ := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hc₀
  have hΔ_pos : 0 < Δ := by
    have : 0 < ofReal T c₀ * Λ := mul_pos hc₀_posT hΛ_pos
    linarith only [hΔ_ge, this, abs_nonneg A.cx]
  have hcx_le_Δ : |A.cx| ≤ Δ := by
    have : 0 < ofReal T c₀ * Λ := mul_pos hc₀_posT hΛ_pos
    linarith only [hΔ_ge, this]
  have hcy_le : |A.cy| ≤ 1 - A.s22 := by
    have h1 := hA_sup_le1 (0, 1) (by norm_num)
    have h2 := hA_sup_le1 (0, -1) (by norm_num)
    have hs1 : A.supportFn (0, 1) = A.cy + sqrtU T A.s22 := by simp [supportFn, halfWidth, quadForm]
    have hs2 : A.supportFn (0, -1) = -A.cy + sqrtU T A.s22 := by simp [supportFn, halfWidth, quadForm]
    have hwnn : 0 ≤ sqrtU T A.s22 := sqrtU_nonneg _ _
    have hwsq : sqrtU T A.s22 ^ 2 = A.s22 := sqrtU_sq T A.s22_pos.le
    have hwle1 : sqrtU T A.s22 ≤ 1 := by nlinarith only [hwsq, hs22_le1, hwnn]
    have h1m : 1 - sqrtU T A.s22 ≤ 1 - A.s22 := by nlinarith only [hwsq, hwnn, hwle1]
    rw [abs_le]; constructor <;> linarith only [h1, h2, hs1, hs2, h1m]
  -- Show `1 - A.s22` is `o(Δ)` from antipodal contacts `hA_np, hA_sp`!
  have hs22_o_Δ : IsLittleO (1 - A.s22) Δ := by
    rw [isLittleO_pos_iff (by linarith only [hs22_le1]) hΔ_pos]
    intro C hC
    by_contra hnot; push Not at hnot
    set δ : ℝ := min (1 / C) 1
    have hδ_pos : 0 < δ := lt_min (by positivity) zero_lt_one
    have hδ_le : ofReal T δ * Δ ≤ 1 - A.s22 := by
      have h1 : ofReal T δ ≤ ofReal T (1 / C) := (ofReal_le_iff T).mpr (min_le_left _ _)
      have hC_posT : 0 < ofReal T C := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hC
      have h2 : ofReal T (1 / C) * Δ < 1 - A.s22 := by
        have hm := mul_lt_mul_of_pos_left hnot (by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity : (0 : ℝ) < 1 / C))
        have hinv : ofReal T (1 / C) * ofReal T C = 1 := by
          rw [← map_mul]; field_simp [hC.ne']; exact map_one _
        rw [← mul_assoc, hinv, one_mul] at hm; exact hm
      nlinarith only [h1, h2, hΔ_pos]
    have hδT_pos : 0 < ofReal T δ := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hδ_pos
    have hθ1_lt : |θ₁| < ofReal T (δ / 100) := (isInfinitesimal_iff_lt.mp hθ₁) (δ / 100) (by linarith)
    have hθ2_lt : |θ₂| < ofReal T (δ / 100) := (isInfinitesimal_iff_lt.mp hθ₂) (δ / 100) (by linarith)
    have hδ100 : ofReal T (δ / 100) = ofReal T δ / 100 := by rw [map_div₀, map_ofNat]
    rw [hδ100] at hθ1_lt hθ2_lt
    have hδ_le1 : ofReal T δ ≤ 1 := by rw [← map_one (ofReal T)]; exact (ofReal_le_iff T).mpr (min_le_right _ _)
    have hsin1 : |sinU T θ₁| ≤ ofReal T δ / 100 := le_trans (abs_sinU_le T θ₁) hθ1_lt.le
    have hsin2 : |sinU T θ₂| ≤ ofReal T δ / 100 := le_trans (abs_sinU_le T θ₂) hθ2_lt.le
    have hcos_ge_of_small : ∀ (T' : UltraTree) (α : T'.carrier), |α| ≤ (1 / 5 : T'.carrier) →
        (9 / 10 : T'.carrier) ≤ cosU T' α := by
      intro T'
      induction T' with
      | real =>
        intro α hα; let x : ℝ := α; change |x| ≤ 1 / 5 at hα; change (9 / 10 : ℝ) ≤ Real.cos x
        have h := Real.one_sub_sq_div_two_le_cos (x := x)
        have hsq : x ^ 2 ≤ 1 / 25 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
        linarith
      | ultra F U ih =>
        intro α hα; obtain ⟨fα, rfl⟩ := exists_mkU α
        have hα' : ∀ᶠ n in (U : Filter ℕ), |fα n| ≤ (1 / 5 : (F n).carrier) := by
          simpa only [mkU_abs, mkU_one, mkU_ofNat, mkU_div, mkU_le_iff] using hα
        simpa only [mkU_ofNat, mkU_div, cosU_ultra, mkU_le_iff] using hα'.mono fun n hn => ih n (fα n) hn
    have hcos1 : (99 / 100 : T.carrier) ≤ cosU T θ₁ ∧ cosU T θ₁ ≤ 1 := by
      have h1 : |θ₁| ≤ 1 / 5 := by linarith only [hθ1_lt, hδ_le1]
      have hlo := hcos_ge_of_small T θ₁ h1
      have hsq := cosU_sq_add_sinU_sq T θ₁
      have hs : sinU T θ₁ ^ 2 ≤ (1 / 100 : T.carrier) ^ 2 := by
        rw [← sq_abs]; have : |sinU T θ₁| ≤ 1 / 100 := by linarith only [hsin1, hδ_le1]
        nlinarith only [this, abs_nonneg (sinU T θ₁)]
      constructor <;> nlinarith only [hlo, hsq, hs]
    have hcos2 : (99 / 100 : T.carrier) ≤ cosU T θ₂ ∧ cosU T θ₂ ≤ 1 := by
      have h1 : |θ₂| ≤ 1 / 5 := by linarith only [hθ2_lt, hδ_le1]
      have hlo := hcos_ge_of_small T θ₂ h1
      have hsq := cosU_sq_add_sinU_sq T θ₂
      have hs : sinU T θ₂ ^ 2 ≤ (1 / 100 : T.carrier) ^ 2 := by
        rw [← sq_abs]; have : |sinU T θ₂| ≤ 1 / 100 := by linarith only [hsin2, hδ_le1]
        nlinarith only [this, abs_nonneg (sinU T θ₂)]
      constructor <;> nlinarith only [hlo, hsq, hs]
    have hcos_diff : |cosU T θ₁ - cosU T θ₂| ≤ ofReal T δ / 100 := by
      have hsq1 := cosU_sq_add_sinU_sq T θ₁
      have hsq2 := cosU_sq_add_sinU_sq T θ₂
      have hs1 : sinU T θ₁ ^ 2 ≤ ofReal T δ / 1000 := by
        rw [← sq_abs]; nlinarith only [hsin1, abs_nonneg (sinU T θ₁), hδ_le1, hδT_pos]
      have hs2 : sinU T θ₂ ^ 2 ≤ ofReal T δ / 1000 := by
        rw [← sq_abs]; nlinarith only [hsin2, abs_nonneg (sinU T θ₂), hδ_le1, hδT_pos]
      have hc1 : 1 - cosU T θ₁ ≤ ofReal T δ / 1000 := by nlinarith only [hsq1, hs1, hcos1.1, hcos1.2]
      have hc2 : 1 - cosU T θ₂ ≤ ofReal T δ / 1000 := by nlinarith only [hsq2, hs2, hcos2.1, hcos2.2]
      rw [abs_le]; constructor <;> linarith only [hc1, hc2, hcos1.2, hcos2.2, hδT_pos]
    -- Upper bound `A.halfWidth` at `π/2 + θ₁` and `-π/2 + θ₂`
    have hhw_up : ∀ θ : T.carrier, |sinU T θ| ≤ ofReal T δ / 100 → (99 / 100 : T.carrier) ≤ cosU T θ →
        A.halfWidth (-sinU T θ, cosU T θ) ≤ 1 - (1 / 4 : T.carrier) * (1 - A.s22) ∧
        A.halfWidth (sinU T θ, -cosU T θ) ≤ 1 - (1 / 4 : T.carrier) * (1 - A.s22) := by
      intro θ hst hct
      have hcs := cosU_sq_add_sinU_sq T θ
      have hq_id : ∀ sgn : T.carrier, sgn ^ 2 = 1 →
          A.quadForm (-sgn * sinU T θ, sgn * cosU T θ) =
            1 - Δ * sinU T θ ^ 2 - (1 - A.s22) * cosU T θ ^ 2 - 2 * A.s12 * sinU T θ * cosU T θ := by
        intro sgn hsgn
        simp only [quadForm]
        have h1 : (-sgn * sinU T θ) ^ 2 = sinU T θ ^ 2 := by nlinarith only [hsgn]
        have h2 : (sgn * cosU T θ) ^ 2 = cosU T θ ^ 2 := by nlinarith only [hsgn]
        have h3 : (-sgn * sinU T θ) * (sgn * cosU T θ) = -sinU T θ * cosU T θ := by
          calc (-sgn * sinU T θ) * (sgn * cosU T θ)
              = -(sgn ^ 2) * (sinU T θ * cosU T θ) := by ring
            _ = -sinU T θ * cosU T θ := by rw [hsgn]; ring
        rw [h1, h2, show 2 * A.s12 * (-sgn * sinU T θ) * (sgn * cosU T θ) =
          2 * A.s12 * ((-sgn * sinU T θ) * (sgn * cosU T θ)) by ring, h3]
        dsimp only [Δ]; nlinarith only [hcs]
      have hcross : |2 * A.s12 * sinU T θ * cosU T θ| ≤ (1 / 4 : T.carrier) * (1 - A.s22) := by
        have hct1 : |cosU T θ| ≤ 1 := by
          rw [abs_le]; constructor <;> nlinarith only [hcs, sq_nonneg (sinU T θ)]
        have hs12_am : 2 * |A.s12| * |sinU T θ| ≤ (1 / 4 : T.carrier) * (1 - A.s22) := by
          have hsq1 : (2 * |A.s12| * |sinU T θ|) ^ 2 ≤ ((1 / 4 : T.carrier) * (1 - A.s22)) ^ 2 := by
            have h1 : 4 * A.s12 ^ 2 * sinU T θ ^ 2 ≤ 4 * (Δ * (1 - A.s22)) * (ofReal T δ / 100) ^ 2 := by
              have hsin_sq : sinU T θ ^ 2 ≤ (ofReal T δ / 100) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hst 2
              have hnn : 0 ≤ Δ * (1 - A.s22) := mul_nonneg hΔ_pos.le (by linarith only [hs22_le1])
              have h4 : 4 * A.s12 ^ 2 ≤ 4 * (Δ * (1 - A.s22)) := by dsimp only [Δ]; linarith only [hs12_psd]
              exact mul_le_mul h4 hsin_sq (sq_nonneg _) (by linarith only [hnn])
            have h2 : 4 * (Δ * (1 - A.s22)) * (ofReal T δ / 100) ^ 2 ≤ ((1 / 4 : T.carrier) * (1 - A.s22)) ^ 2 := by
              have hstep : 4 * (ofReal T δ / 100) ^ 2 * Δ ≤ (1 / 16 : T.carrier) * (1 - A.s22) := by
                have hsqd : (ofReal T δ / 100) ^ 2 ≤ ofReal T δ / 10000 := by nlinarith only [hδ_le1, hδT_pos]
                nlinarith only [hsqd, hδ_le, hΔ_pos]
              have h1ms : 0 ≤ 1 - A.s22 := by linarith only [hs22_le1]
              nlinarith only [hstep, h1ms]
            have hl : (2 * |A.s12| * |sinU T θ|) ^ 2 = 4 * A.s12 ^ 2 * sinU T θ ^ 2 := by
              rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
            linarith only [h1, h2, hl]
          nlinarith only [hsq1, abs_nonneg A.s12, abs_nonneg (sinU T θ), hs22_le1]
        have heq : |2 * A.s12 * sinU T θ * cosU T θ| = (2 * |A.s12| * |sinU T θ|) * |cosU T θ| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2)]
        rw [heq]
        have hnn : 0 ≤ 2 * |A.s12| * |sinU T θ| := by positivity
        nlinarith only [hs12_am, hct1, hnn, abs_nonneg (cosU T θ)]
      have hbd_q : ∀ sgn : T.carrier, sgn ^ 2 = 1 →
          A.halfWidth (-sgn * sinU T θ, sgn * cosU T θ) ≤ 1 - (1 / 4 : T.carrier) * (1 - A.s22) := by
        intro sgn hsgn
        have hq := hq_id sgn hsgn
        have hc_sq : (9 / 10 : T.carrier) ≤ cosU T θ ^ 2 := by nlinarith only [hct]
        have hcr := (abs_le.mp hcross).1
        have h1ms : 0 ≤ 1 - A.s22 := by linarith only [hs22_le1]
        have hq_le : A.quadForm (-sgn * sinU T θ, sgn * cosU T θ) ≤ 1 - (6 / 10 : T.carrier) * (1 - A.s22) := by
          nlinarith only [hq, hc_sq, hcr, hΔ_pos, sq_nonneg (sinU T θ), h1ms]
        have hrhs : (1 - (1 / 4 : T.carrier) * (1 - A.s22)) ^ 2 ≥ 1 - (6 / 10 : T.carrier) * (1 - A.s22) := by
          have : 0 ≤ (1 - A.s22) ^ 2 := sq_nonneg _
          nlinarith only [this, h1ms]
        have hsq := A.halfWidth_sq (-sgn * sinU T θ, sgn * cosU T θ)
        have hnn : 0 ≤ A.halfWidth (-sgn * sinU T θ, sgn * cosU T θ) := sqrtU_nonneg _ _
        have hrhs_nn : 0 ≤ 1 - (1 / 4 : T.carrier) * (1 - A.s22) := by
          have : 1 - A.s22 ≤ 1 := by linarith only [A.s22_pos]
          linarith
        nlinarith only [hq_le, hrhs, hsq, hnn, hrhs_nn]
      exact ⟨by simpa using hbd_q 1 (by norm_num), by simpa using hbd_q (-1) (by norm_num)⟩
    have hw1 := (hhw_up θ₁ hsin1 hcos1.1).1
    have hw2 := (hhw_up θ₂ hsin2 hcos2.1).2
    have hsp_cs : cosU T (-(piU T / 2) + θ₂) = sinU T θ₂ ∧ sinU T (-(piU T / 2) + θ₂) = -cosU T θ₂ := by
      rw [cosU_add, sinU_add, cosU_neg, sinU_neg, cosU_pi_div_two, sinU_pi_div_two]
      exact ⟨by ring, by ring⟩
    have hA1_eq : A.supportTheta (piU T / 2 + θ₁) =
        -A.cx * sinU T θ₁ + A.cy * cosU T θ₁ + A.halfWidth (-sinU T θ₁, cosU T θ₁) := by
      simp [supportTheta, supportFn, cosU_pi_div_two_add, sinU_pi_div_two_add]
    have hA2_eq : A.supportTheta (-(piU T / 2) + θ₂) =
        A.cx * sinU T θ₂ - A.cy * cosU T θ₂ + A.halfWidth (sinU T θ₂, -cosU T θ₂) := by
      simp only [supportTheta, supportFn, hsp_cs.1, hsp_cs.2]; ring
    have hsum_ge : 2 - 2 * η ≤
        A.cx * (sinU T θ₂ - sinU T θ₁) + A.cy * (cosU T θ₁ - cosU T θ₂) +
          A.halfWidth (-sinU T θ₁, cosU T θ₁) + A.halfWidth (sinU T θ₂, -cosU T θ₂) := by
      linarith only [hA_np, hA_sp, hA1_eq, hA2_eq]
    have hcx_term : |A.cx * (sinU T θ₂ - sinU T θ₁)| ≤ (1 / 50 : T.carrier) * (1 - A.s22) := by
      rw [abs_mul]
      have h1 : |sinU T θ₂ - sinU T θ₁| ≤ ofReal T δ / 50 := by
        have := abs_sub (sinU T θ₂) (sinU T θ₁); linarith only [this, hsin1, hsin2]
      have h2 : |A.cx| * |sinU T θ₂ - sinU T θ₁| ≤ Δ * (ofReal T δ / 50) :=
        mul_le_mul hcx_le_Δ h1 (abs_nonneg _) hΔ_pos.le
      nlinarith only [h2, hδ_le]
    have hcy_term : |A.cy * (cosU T θ₁ - cosU T θ₂)| ≤ (1 / 100 : T.carrier) * (1 - A.s22) := by
      rw [abs_mul]
      have h1 : |A.cy| * |cosU T θ₁ - cosU T θ₂| ≤ (1 - A.s22) * (ofReal T δ / 100) :=
        mul_le_mul hcy_le hcos_diff (abs_nonneg _) (by linarith only [hs22_le1])
      nlinarith only [h1, hδ_le1, hs22_le1]
    have hη_lt : η < (1 / 20 : T.carrier) * (1 - A.s22) := by
      have h1 := isLittleO_lt_mul_of_pos hη_o_Λ hη0 hΛ_pos (by positivity : (0 : ℝ) < (δ * c₀) / 20)
      have hmap : ofReal T (δ * c₀ / 20) = ofReal T δ * ofReal T c₀ / 20 := by
        rw [map_div₀, map_mul, map_ofNat]
      rw [hmap] at h1
      have hstep : ofReal T δ * ofReal T c₀ * Λ ≤ 1 - A.s22 := by
        have hle : ofReal T c₀ * Λ ≤ Δ := by linarith only [hΔ_ge, abs_nonneg A.cx]
        nlinarith only [hle, hδ_le, hδT_pos]
      linarith only [h1, hstep]
    have hcx_u := (abs_le.mp hcx_term).2
    have hcy_u := (abs_le.mp hcy_term).2
    have h1ms_pos : 0 < 1 - A.s22 := lt_of_lt_of_le (mul_pos hδT_pos hΔ_pos) hδ_le
    linarith only [hsum_ge, hw1, hw2, hcx_u, hcy_u, hη_lt, h1ms_pos]
  -- Deduce `|A.cy|` and `|A.s12|` are `o(Δ)`, hence `npDiff2 A B φ ≥ 2 L` on `|φ| ≤ 1/4`
  have hs22_small : 1 - A.s22 < (1 / 1000 : T.carrier) * Δ := by
    have h := isLittleO_lt_mul_of_pos hs22_o_Δ (by linarith only [hs22_le1]) hΔ_pos (by norm_num : (0 : ℝ) < 1 / 1000)
    rwa [map_div₀, map_one, map_ofNat] at h
  have hs12_small : |A.s12| < (1 / 30 : T.carrier) * Δ := by
    have h1 : A.s12 ^ 2 < (1 / 1000 : T.carrier) * Δ ^ 2 := by
      have : A.s12 ^ 2 ≤ Δ * (1 - A.s22) := hs12_psd
      nlinarith only [this, hs22_small, hΔ_pos]
    have hsq : |A.s12| ^ 2 = A.s12 ^ 2 := sq_abs A.s12
    nlinarith only [h1, hsq, abs_nonneg A.s12, hΔ_pos]
  have hη_le20 : η ≤ 1 / 20 := by
    have h := (isInfinitesimal_iff_lt.mp hη_inf) (1 / 20) (by norm_num)
    rw [abs_of_nonneg hη0, map_div₀, map_one, map_ofNat] at h; exact h.le
  have hη_small : 10 * η < ofReal T (c₀ / 4) * Λ := by
    have h := isLittleO_lt_mul_of_pos hη_o_Λ hη0 hΛ_pos (by linarith : (0 : ℝ) < c₀ / 40)
    have hm1 : ofReal T (c₀ / 40) = ofReal T c₀ / 40 := by rw [map_div₀, map_ofNat]
    have hm2 : ofReal T (c₀ / 4) = ofReal T c₀ / 4 := by rw [map_div₀, map_ofNat]
    rw [hm1] at h; rw [hm2]; linarith only [h]
  -- `|B.supportDeriv2 θ| ≤ 10 * η` (since `B ⊆ unitDisk T`)
  have hB_d2 : ∀ θ : T.carrier, |B.supportDeriv2 θ| ≤ 10 * η := fun θ => by
    have hnd_disk : (unitDisk T).nearDisk η := fun α => by
      have : (unitDisk T).supportTheta α = 1 := by
        simp [supportTheta, unitDisk, supportFn, halfWidth, quadForm, cosU_sq_add_sinU_sq, sqrtU_one]
      rw [this, sub_self, abs_zero]; exact hη0
    have h := (nearDisk_deriv2_ultra T B (unitDisk T) η hη0 hη_le20
      (by rwa [unitDisk_toSet]) (by rw [unitDisk_toSet]) hB_near hnd_disk).1 θ
    have hu0 : (unitDisk T).supportDeriv2 θ = 0 := by
      simp [supportDeriv2, curvRadius, unitDisk, det, supportTheta, supportFn,
        halfWidth, quadForm, cosU_sq_add_sinU_sq, sqrtU_one]
    rw [hu0, zero_sub, abs_neg] at h; exact h
  set L := ofReal T (c₀ / 8) * Λ
  have hL_pos : 0 < L := mul_pos (by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by linarith)) hΛ_pos
  have hconv : ∀ φ : T.carrier, |φ| ≤ (1 / 4 : T.carrier) → 2 * L ≤ npDiff2 A B φ := by
    intro φ hφ
    have hsin_le : |sinU T φ| ≤ 1 / 4 := le_trans (abs_sinU_le T φ) hφ
    have hsin_sq : sinU T φ ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith only [hsin_le, abs_nonneg (sinU T φ)]
    have hcos_abs : |cosU T φ| ≤ 1 := by
      have := cosU_sq_add_sinU_sq T φ; rw [abs_le]; constructor <;> nlinarith only [this, sq_nonneg (sinU T φ)]
    set w := A.halfWidth (-sinU T φ, cosU T φ)
    have hw_sq : w ^ 2 = A.quadForm (-sinU T φ, cosU T φ) := A.halfWidth_sq _
    have hw_pos : 0 < w := A.halfWidth_pos (by
      have := sinU_sq_add_cosU_sq T φ; nlinarith only [this])
    have hw_le1 : w ≤ 1 := hA_hw_le1 (-sinU T φ, cosU T φ) (by
      have := sinU_sq_add_cosU_sq T φ; linarith)
    have hq_id : A.quadForm (-sinU T φ, cosU T φ) =
        1 - Δ * sinU T φ ^ 2 - (1 - A.s22) * cosU T φ ^ 2 - 2 * A.s12 * sinU T φ * cosU T φ := by
      simp only [quadForm, Δ]; have := cosU_sq_add_sinU_sq T φ; nlinarith only [this]
    have hcross : |2 * A.s12 * sinU T φ * cosU T φ| ≤ (1 / 60 : T.carrier) * Δ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2)]
      have h1 : 2 * |A.s12| * |sinU T φ| ≤ 2 * ((1 / 30 : T.carrier) * Δ) * (1 / 4) := by
        have h := mul_le_mul hs12_small.le hsin_le (abs_nonneg _) (by linarith only [hΔ_pos])
        nlinarith only [h]
      have hnn : 0 ≤ 2 * |A.s12| * |sinU T φ| := by positivity
      nlinarith only [h1, hcos_abs, hnn, abs_nonneg (cosU T φ)]
    have hcr := (abs_le.mp hcross).2
    have hcos_sq : cosU T φ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [hcos_abs, abs_nonneg (cosU T φ)]
    have hw_sq_ge : 1 - (1 / 10 : T.carrier) * Δ ≤ w ^ 2 := by
      rw [hw_sq, hq_id]
      have h1 : Δ * sinU T φ ^ 2 ≤ (1 / 16 : T.carrier) * Δ := by nlinarith only [hsin_sq, hΔ_pos]
      have h2 : (1 - A.s22) * cosU T φ ^ 2 ≤ (1 / 1000 : T.carrier) * Δ := by
        have : 0 ≤ 1 - A.s22 := by linarith only [hs22_le1]
        nlinarith only [hs22_small, hcos_sq, this]
      linarith only [h1, h2, hcr, hΔ_pos]
    have hw4_ge : 1 - (2 / 10 : T.carrier) * Δ ≤ w ^ 4 := by
      have h1 : (1 - (1 / 10 : T.carrier) * Δ) ^ 2 ≤ (w ^ 2) ^ 2 := by
        have hlo : 0 ≤ 1 - (1 / 10 : T.carrier) * Δ := by
          have : Δ ≤ 1 := by dsimp only [Δ]; linarith only [A.hs11]
          linarith
        exact pow_le_pow_left₀ hlo hw_sq_ge 2
      have : w ^ 4 = (w ^ 2) ^ 2 := by ring
      nlinarith only [h1, this, sq_nonneg Δ]
    have hdet_le : A.det ≤ 1 - Δ := by
      unfold det; dsimp only [Δ]
      nlinarith only [A.hs11, hs22_le1, sq_nonneg A.s12]
    have hcurv_sub : A.curvRadius (piU T / 2 + φ) - w ≤ -(8 / 10 : T.carrier) * Δ := by
      have heq : A.curvRadius (piU T / 2 + φ) - w = (A.det - w ^ 4) / w ^ 3 := by
        unfold curvRadius; rw [cosU_pi_div_two_add, sinU_pi_div_two_add]
        change A.det / w ^ 3 - w = _; field_simp [hw_pos.ne']
      rw [heq, div_le_iff₀ (pow_pos hw_pos 3)]
      have hw3_le1 : w ^ 3 ≤ 1 := pow_le_one₀ hw_pos.le hw_le1
      nlinarith only [hdet_le, hw4_ge, hw3_le1, hΔ_pos]
    have hAd2_le : A.supportDeriv2 (piU T / 2 + φ) ≤ -(1 / 2 : T.carrier) * Δ := by
      have heq : A.supportDeriv2 (piU T / 2 + φ) =
          (A.curvRadius (piU T / 2 + φ) - w) + A.cx * sinU T φ - A.cy * cosU T φ := by
        unfold supportDeriv2 supportTheta supportFn
        rw [cosU_pi_div_two_add, sinU_pi_div_two_add]
        change _ - (A.cx * (-sinU T φ) + A.cy * cosU T φ + w) = _; ring
      have hcx_s : |A.cx * sinU T φ| ≤ (1 / 4 : T.carrier) * Δ := by
        rw [abs_mul]; exact le_trans (mul_le_mul hcx_le_Δ hsin_le (abs_nonneg _) hΔ_pos.le) (by linarith)
      have hcy_c : |A.cy * cosU T φ| ≤ (1 / 1000 : T.carrier) * Δ := by
        rw [abs_mul]
        exact le_trans (mul_le_mul (le_trans hcy_le hs22_small.le) hcos_abs (abs_nonneg _) (by linarith only [hΔ_pos]))
          (by linarith)
      have h1 := (abs_le.mp hcx_s).2
      have h2 := (abs_le.mp hcy_c).1
      linarith only [heq, hcurv_sub, h1, h2, hΔ_pos]
    have hB_lo := (abs_le.mp (hB_d2 (piU T / 2 + φ))).1
    have hΔ_c0 : ofReal T c₀ * Λ ≤ Δ := by linarith only [hΔ_ge, abs_nonneg A.cx]
    have h2L : 2 * L = ofReal T (c₀ / 4) * Λ := by
      dsimp only [L]
      have : ofReal T (c₀ / 4) = 2 * ofReal T (c₀ / 8) := by
        rw [show (c₀ / 4 : ℝ) = 2 * (c₀ / 8) by ring, map_mul, map_ofNat]
      rw [this]; ring
    have hhalf_c0 : (1 / 2 : T.carrier) * (ofReal T c₀ * Λ) = 2 * ofReal T (c₀ / 4) * Λ := by
      have : ofReal T (c₀ / 4) = ofReal T c₀ / 4 := by rw [map_div₀, map_ofNat]
      rw [this]; ring
    unfold npDiff2
    linarith only [hAd2_le, hB_lo, hΔ_c0, hη_small, h2L, hhalf_c0]
  -- Now extract minimizer `θx` of `npDiff A B` on `[-1/4, 1/4]`
  obtain ⟨α₀, hα_lo, hα_hi, hα_min, hα_fermat⟩ :=
    exists_min_supportDiffU T A B (a := piU T / 2 - 1 / 4) (b := piU T / 2 + 1 / 4) (by linarith)
  set θx := α₀ - piU T / 2
  have hθx_abs : |θx| ≤ 1 / 4 := abs_le.mpr ⟨by dsimp only [θx]; linarith, by dsimp only [θx]; linarith⟩
  have hα_eq : piU T / 2 + θx = α₀ := by dsimp only [θx]; ring
  -- `npDiff A B θ₁ ≤ 1 - (1 - η) = η` (since `B ⊆ B²`)
  have hθ1_in : |θ₁| ≤ 1 / 8 := by
    have h := (isInfinitesimal_iff_lt.mp hθ₁) (1 / 8) (by norm_num)
    rw [map_div₀, map_one, map_ofNat] at h; exact h.le
  have hmin_le_η : npDiff A B θx ≤ η := by
    have h1 : npDiff A B θx ≤ npDiff A B θ₁ := by
      unfold npDiff; rw [hα_eq]
      exact hα_min (piU T / 2 + θ₁) (by linarith [(abs_le.mp hθ1_in).1]) (by linarith [(abs_le.mp hθ1_in).2])
    have hB1 : B.supportTheta (piU T / 2 + θ₁) ≤ 1 :=
      hA_sup_le1 (cosU T (piU T / 2 + θ₁), sinU T (piU T / 2 + θ₁)) (cosU_sq_add_sinU_sq T _) |>
        fun _ => by
          have h := (subset_iff_supportTheta_le T B (unitDisk T)).mp (by rwa [unitDisk_toSet]) (piU T / 2 + θ₁)
          simpa [supportTheta, unitDisk, supportFn, halfWidth, quadForm, cosU_sq_add_sinU_sq, sqrtU_one] using h
    unfold npDiff at h1 ⊢
    linarith only [h1, hB1, hA_np]
  -- Show `|θx - θ₁|` is infinitesimal (in fact `L (θx - θ₁)² ≤ η`, wait — first show `θx ∈ (-1/4, 1/4)`!)
  have hmid : ∀ {φ₁ φ₂ : T.carrier}, |φ₁| ≤ 1 / 4 → |φ₂| ≤ 1 / 4 →
      npDiff A B ((φ₁ + φ₂) / 2) ≤ (npDiff A B φ₁ + npDiff A B φ₂) / 2 - (L / 4) * (φ₁ - φ₂) ^ 2 := by
    intro φ₁ φ₂ h1 h2
    set m := (φ₁ + φ₂) / 2
    have hm : |m| ≤ 1 / 4 := by
      have h1' := abs_le.mp h1; have h2' := abs_le.mp h2
      rw [abs_le]; constructor <;> (dsimp only [m]; linarith)
    have hM_ex : ∃ M : T.carrier, ∀ θ : T.carrier, piU T / 2 - 1 / 4 ≤ θ → θ ≤ piU T / 2 + 1 / 4 →
        2 * L ≤ B.supportDeriv2 θ - A.supportDeriv2 θ ∧ B.supportDeriv2 θ - A.supportDeriv2 θ ≤ M := by
      -- Crude upper bound on `B.supportDeriv2 θ - A.supportDeriv2 θ` is just `10 * η + 100` (since `A.supportDeriv2 ≤ 0` on `|φ| ≤ 1/4`!)
      refine ⟨10 * η + 100, fun θ hlo hhi => ?_⟩
      have hφ : |θ - piU T / 2| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hc := hconv (θ - piU T / 2) hφ
      have hrw : piU T / 2 + (θ - piU T / 2) = θ := by ring
      unfold npDiff2 at hc; rw [hrw] at hc
      have hBhi := (abs_le.mp (hB_d2 θ)).2
      -- Actually `A.supportDeriv2 θ = curvRadius - supportTheta ≥ -1` (since `curvRadius ≥ 0` and `supportTheta ≤ 1`)!
      have hAlo : -1 ≤ A.supportDeriv2 θ := by
        unfold supportDeriv2 curvRadius
        have hcr : 0 ≤ A.det / A.halfWidth (cosU T θ, sinU T θ) ^ 3 :=
          div_nonneg A.hdet.le (pow_nonneg (sqrtU_nonneg _ _) 3)
        have hst : A.supportTheta θ ≤ 1 := hA_sup_le1 (cosU T θ, sinU T θ) (cosU_sq_add_sinU_sq T θ)
        linarith
      exact ⟨hc, by linarith⟩
    obtain ⟨M, hM⟩ := hM_ex
    have ht1 := (taylor2_boundsU T A B (a := piU T / 2 - 1 / 4) (b := piU T / 2 + 1 / 4)
      (m := 2 * L) (M := M) hM (θ₁ := piU T / 2 + m) (θ₂ := piU T / 2 + φ₁)
      (by linarith [(abs_le.mp hm).1]) (by linarith [(abs_le.mp hm).2])
      (by linarith [(abs_le.mp h1).1]) (by linarith [(abs_le.mp h1).2])).1
    have ht2 := (taylor2_boundsU T A B (a := piU T / 2 - 1 / 4) (b := piU T / 2 + 1 / 4)
      (m := 2 * L) (M := M) hM (θ₁ := piU T / 2 + m) (θ₂ := piU T / 2 + φ₂)
      (by linarith [(abs_le.mp hm).1]) (by linarith [(abs_le.mp hm).2])
      (by linarith [(abs_le.mp h2).1]) (by linarith [(abs_le.mp h2).2])).1
    dsimp only at ht1 ht2
    have hd1 : (piU T / 2 + φ₁) - (piU T / 2 + m) = (φ₁ - φ₂) / 2 := by dsimp only [m]; ring
    have hd2 : (piU T / 2 + φ₂) - (piU T / 2 + m) = -(φ₁ - φ₂) / 2 := by dsimp only [m]; ring
    rw [hd1] at ht1; rw [hd2] at ht2
    unfold npDiff
    nlinarith only [ht1, ht2]
  have hθx_close : (L / 4) * (θx - θ₁) ^ 2 ≤ η := by
    have hm := hmid hθx_abs (le_trans hθ1_in (by norm_num))
    have hmin_m : npDiff A B θx ≤ npDiff A B ((θx + θ₁) / 2) := by
      unfold npDiff; rw [hα_eq]
      have h1 := abs_le.mp hθx_abs; have h2 := abs_le.mp hθ1_in
      exact hα_min (piU T / 2 + (θx + θ₁) / 2) (by linarith) (by linarith)
    have hB1 : B.supportTheta (piU T / 2 + θ₁) ≤ 1 := by
      have h := (subset_iff_supportTheta_le T B (unitDisk T)).mp (by rwa [unitDisk_toSet]) (piU T / 2 + θ₁)
      simpa [supportTheta, unitDisk, supportFn, halfWidth, quadForm, cosU_sq_add_sinU_sq, sqrtU_one] using h
    have hf1 : npDiff A B θ₁ ≤ η := by unfold npDiff; linarith only [hB1, hA_np]
    have hnn : 0 ≤ npDiff A B θx := by
      unfold npDiff; linarith [(subset_iff_supportTheta_le T A B).mp hAB (piU T / 2 + θx)]
    linarith only [hm, hmin_m, hf1, hmin_le_η, hnn]
  have hθx_inf : IsInfinitesimal θx := by
    have hdiff_inf : IsInfinitesimal (θx - θ₁) := by
      rw [isInfinitesimal_iff_lt]
      intro ε hε
      have h1 := isLittleO_lt_mul_of_pos hη_o_Λ hη0 hΛ_pos (by positivity : (0 : ℝ) < (c₀ / 32) * ε ^ 2)
      have hmap : ofReal T (c₀ / 32 * ε ^ 2) * Λ = (L / 4) * (ofReal T ε) ^ 2 := by
        dsimp only [L]
        have : (c₀ / 32 * ε ^ 2 : ℝ) = (c₀ / 8) / 4 * ε ^ 2 := by ring
        rw [this, map_mul, map_div₀, map_pow, map_ofNat]; ring
      rw [hmap] at h1
      have hsq : (θx - θ₁) ^ 2 < (ofReal T ε) ^ 2 := by nlinarith only [hθx_close, h1, hL_pos]
      have hε_pos : 0 < ofReal T ε := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hε
      rw [← sq_abs (θx - θ₁)] at hsq
      nlinarith only [hsq, abs_nonneg (θx - θ₁), hε_pos]
    have heq : θx = (θx - θ₁) + θ₁ := by ring
    rw [heq]; exact hdiff_inf.add hθ₁
  have hθx_strict : |θx| < 1 / 4 := by
    have h := (isInfinitesimal_iff_lt.mp hθx_inf) (1 / 4) (by norm_num)
    rw [map_div₀, map_one, map_ofNat] at h; exact h
  have hθx_crit : npDiff1 A B θx = 0 := by
    unfold npDiff1; rw [hα_eq]
    have h := abs_lt.mp hθx_strict
    exact hα_fermat (by linarith) (by linarith)
  have hquad : ∀ φ : T.carrier, |φ| ≤ 1 / 4 → npDiff A B θx + L * (φ - θx) ^ 2 ≤ npDiff A B φ := by
    intro φ hφ
    have hM : ∀ θ : T.carrier, piU T / 2 - 1 / 4 ≤ θ → θ ≤ piU T / 2 + 1 / 4 →
        2 * L ≤ B.supportDeriv2 θ - A.supportDeriv2 θ ∧
        B.supportDeriv2 θ - A.supportDeriv2 θ ≤ 10 * η + 100 := fun θ hlo hhi => by
      have hc := hconv (θ - piU T / 2) (abs_le.mpr ⟨by linarith, by linarith⟩)
      have hrw : piU T / 2 + (θ - piU T / 2) = θ := by ring
      unfold npDiff2 at hc; rw [hrw] at hc
      have hBhi := (abs_le.mp (hB_d2 θ)).2
      have hAlo : -1 ≤ A.supportDeriv2 θ := by
        unfold supportDeriv2 curvRadius
        have hcr : 0 ≤ A.det / A.halfWidth (cosU T θ, sinU T θ) ^ 3 :=
          div_nonneg A.hdet.le (pow_nonneg (sqrtU_nonneg _ _) 3)
        have hst : A.supportTheta θ ≤ 1 := hA_sup_le1 (cosU T θ, sinU T θ) (cosU_sq_add_sinU_sq T θ)
        linarith
      exact ⟨hc, by linarith⟩
    have ht := (taylor2_boundsU T A B (a := piU T / 2 - 1 / 4) (b := piU T / 2 + 1 / 4)
      (m := 2 * L) (M := 10 * η + 100) hM (θ₁ := piU T / 2 + θx) (θ₂ := piU T / 2 + φ)
      (by linarith [(abs_le.mp hθx_abs).1]) (by linarith [(abs_le.mp hθx_abs).2])
      (by linarith [(abs_le.mp hφ).1]) (by linarith [(abs_le.mp hφ).2])).1
    dsimp only at ht
    rw [show (piU T / 2 + φ) - (piU T / 2 + θx) = φ - θx by ring] at ht
    change npDiff A B θx + npDiff1 A B θx * (φ - θx) + 2 * L / 2 * (φ - θx) ^ 2 ≤ npDiff A B φ at ht
    rw [hθx_crit, zero_mul, add_zero] at ht
    linarith only [ht]
  exact ⟨hconv, θx, hθx_inf, hθx_strict, hθx_crit, hquad⟩

set_option maxHeartbeats 600000 in
/-- Core 7-vertex `[3]^2` contradiction once antipodal contacts have been normalized to `(0, ±1)`. -/
theorem seven_vertex_grid33_contradiction {T : UltraTree}
    (A B : Fin 3 → Fin 3 → ShapeEllipseU T) (η L : T.carrier)
    (hη0 : 0 ≤ η) (hη_inf : IsInfinitesimal η)
    (hL_pos : 0 < L) (hη_o_L : IsLittleO η L)
    (hmonoA : ∀ i₁ j₁ i₂ j₂, i₁ ≤ i₂ → j₁ ≤ j₂ → (A i₁ j₁).toSet ⊆ (A i₂ j₂).toSet)
    (hmonoB : ∀ i₁ j₁ i₂ j₂, i₁ ≤ i₂ → j₁ ≤ j₂ → (B i₁ j₁).toSet ⊆ (B i₂ j₂).toSet)
    (hAB : ∀ i j, (A i j).toSet ⊆ (B i j).toSet)
    (hBB : ∀ i j, (B i j).toSet ⊆ unitDisk2DU T)
    (hB_near : ∀ i j, (B i j).nearDisk η)
    (θ : Fin 3 → Fin 3 → T.carrier)
    (hθ_inf : ∀ i j, IsInfinitesimal (θ i j))
    (hquad : ∀ i j φ, |φ| ≤ (1 / 4 : T.carrier) →
      npDiff (A i j) (B i j) (θ i j) + L * (φ - θ i j) ^ 2 ≤ npDiff (A i j) (B i j) φ)
    (hwit : ∀ i₁ j₁ i₂ j₂, ¬(i₁ ≤ i₂ ∧ j₁ ≤ j₂) →
      ∃ α : T.carrier, IsInfinitesimal α ∧
        (B i₂ j₂).supportTheta (piU T / 2 + α) < (A i₁ j₁).supportTheta (piU T / 2 + α)) :
    False := by
  have hη_le20 : η ≤ 1 / 20 := by
    have h := (isInfinitesimal_iff_lt.mp hη_inf) (1 / 20) (by norm_num)
    rw [abs_of_nonneg hη0, map_div₀, map_one, map_ofNat] at h; exact h.le
  -- Shorthand notation
  let g : Fin 3 → Fin 3 → T.carrier → T.carrier := fun i j φ => npDiff (A i j) (B i j) φ
  let h : Fin 3 → Fin 3 → T.carrier → T.carrier := fun i j φ => (B i j).supportTheta (piU T / 2 + φ)
  have hg_nn : ∀ i j φ, 0 ≤ g i j φ := fun i j φ => by
    dsimp only [g, npDiff]; linarith [(subset_iff_supportTheta_le T (A i j) (B i j)).mp (hAB i j) (piU T / 2 + φ)]
  have hF_nn : ∀ {i₁ j₁ i₂ j₂}, i₁ ≤ i₂ → j₁ ≤ j₂ → ∀ φ, 0 ≤ h i₂ j₂ φ - h i₁ j₁ φ := by
    intro i₁ j₁ i₂ j₂ hi hj φ
    dsimp only [h]; linarith [(subset_iff_supportTheta_le T (B i₁ j₁) (B i₂ j₂)).mp (hmonoB _ _ _ _ hi hj) (piU T / 2 + φ)]
  have hlip : ∀ {i₁ j₁ i₂ j₂}, i₁ ≤ i₂ → j₁ ≤ j₂ → ∀ φ₁ φ₂,
      |sqrtU T (h i₂ j₂ φ₂ - h i₁ j₁ φ₂) - sqrtU T (h i₂ j₂ φ₁ - h i₁ j₁ φ₁)| ≤
        sqrtU T (5 * η) * |φ₂ - φ₁| := by
    intro i₁ j₁ i₂ j₂ hi hj φ₁ φ₂
    have h1 := (nearDisk_deriv2_ultra T (B i₁ j₁) (B i₂ j₂) η hη0 hη_le20
      (hmonoB _ _ _ _ hi hj) (hBB i₂ j₂) (hB_near i₁ j₁) (hB_near i₂ j₂)).2.2
      (piU T / 2 + φ₁) (piU T / 2 + φ₂)
    rwa [show (piU T / 2 + φ₂) - (piU T / 2 + φ₁) = φ₂ - φ₁ by ring] at h1
  -- (P1) Inclusion proximity: `x ≤ u → L (θ_x - θ_u)² ≤ (h_u - h_x)(θ_x) + g_x(θ_x)`
  have hP1 : ∀ {i₁ j₁ i₂ j₂}, i₁ ≤ i₂ → j₁ ≤ j₂ →
      L * (θ i₁ j₁ - θ i₂ j₂) ^ 2 ≤ (h i₂ j₂ (θ i₁ j₁) - h i₁ j₁ (θ i₁ j₁)) + g i₁ j₁ (θ i₁ j₁) := by
    intro i₁ j₁ i₂ j₂ hi hj
    have hθ1_4 : |θ i₁ j₁| ≤ 1 / 4 := by
      have h1 := (isInfinitesimal_iff_lt.mp (hθ_inf i₁ j₁)) (1 / 4) (by norm_num)
      rw [map_div₀, map_one, map_ofNat] at h1; exact h1.le
    have hq := hquad i₂ j₂ (θ i₁ j₁) hθ1_4
    have hA_le := (subset_iff_supportTheta_le T (A i₁ j₁) (A i₂ j₂)).mp (hmonoA _ _ _ _ hi hj) (piU T / 2 + θ i₁ j₁)
    have hg_le : g i₂ j₂ (θ i₁ j₁) ≤ (h i₂ j₂ (θ i₁ j₁) - h i₁ j₁ (θ i₁ j₁)) + g i₁ j₁ (θ i₁ j₁) := by
      dsimp only [g, h, npDiff]; linarith
    have hnn := hg_nn i₂ j₂ (θ i₂ j₂)
    linarith only [hq, hg_le, hnn]
  -- (P3) Transfer: for ANY standard `δ > 0`, `C > 0`, if `L (φ₁ - φ₂)² ≤ C M` then `|F(φ₂) - F(φ₁)| ≤ δ (F(φ₁) + M)`
  have hTr : ∀ {i₁ j₁ i₂ j₂}, i₁ ≤ i₂ → j₁ ≤ j₂ → ∀ {φ₁ φ₂ M : T.carrier} (C δ : ℝ),
      0 < C → 0 < δ → 0 ≤ M → L * (φ₁ - φ₂) ^ 2 ≤ ofReal T C * M →
      |(h i₂ j₂ φ₂ - h i₁ j₁ φ₂) - (h i₂ j₂ φ₁ - h i₁ j₁ φ₁)| ≤
        ofReal T δ * ((h i₂ j₂ φ₁ - h i₁ j₁ φ₁) + M) := by
    intro i₁ j₁ i₂ j₂ hi hj φ₁ φ₂ M C δ hC hδ hM hdist
    set F1 := h i₂ j₂ φ₁ - h i₁ j₁ φ₁
    set F2 := h i₂ j₂ φ₂ - h i₁ j₁ φ₂
    have hF1_nn : 0 ≤ F1 := hF_nn hi hj φ₁
    have hF2_nn : 0 ≤ F2 := hF_nn hi hj φ₂
    have hδ1 : ofReal T (min δ 1) ≤ ofReal T δ := (ofReal_le_iff T).mpr (min_le_left _ _)
    set d : ℝ := min δ 1
    have hd_pos : 0 < d := lt_min hδ zero_lt_one
    have hη_lt := isLittleO_lt_mul_of_pos hη_o_L hη0 hL_pos (by positivity : (0 : ℝ) < d ^ 2 / (20 * C))
    have h5η : 5 * η * (φ₂ - φ₁) ^ 2 ≤ (ofReal T (d / 2)) ^ 2 * M := by
      have hsq : (φ₂ - φ₁) ^ 2 = (φ₁ - φ₂) ^ 2 := by ring
      rw [hsq]
      have h1 : 5 * η * (φ₁ - φ₂) ^ 2 ≤ 5 * (ofReal T (d ^ 2 / (20 * C)) * L) * (φ₁ - φ₂) ^ 2 := by
        nlinarith only [hη_lt, sq_nonneg (φ₁ - φ₂)]
      have h2 : 5 * (ofReal T (d ^ 2 / (20 * C)) * L) * (φ₁ - φ₂) ^ 2 =
          ofReal T (d ^ 2 / (4 * C)) * (L * (φ₁ - φ₂) ^ 2) := by
        have hm : (5 : T.carrier) * ofReal T (d ^ 2 / (20 * C)) = ofReal T (d ^ 2 / (4 * C)) := by
          rw [← map_ofNat (ofReal T) 5, ← map_mul]; congr 1; ring
        rw [← hm]; ring
      have h3 : ofReal T (d ^ 2 / (4 * C)) * (L * (φ₁ - φ₂) ^ 2) ≤
          ofReal T (d ^ 2 / (4 * C)) * (ofReal T C * M) := by
        have hpos : 0 ≤ ofReal T (d ^ 2 / (4 * C)) := by
          rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)
        nlinarith only [hdist, hpos]
      have h4 : ofReal T (d ^ 2 / (4 * C)) * (ofReal T C * M) = (ofReal T (d / 2)) ^ 2 * M := by
        rw [← mul_assoc, ← map_mul, ← map_pow]; congr 2; field_simp [hC.ne']; ring
      linarith only [h1, h2, h3, h4]
    have hl := hlip hi hj φ₁ φ₂
    set s1 := sqrtU T F1
    set s2 := sqrtU T F2
    have hs1_nn : 0 ≤ s1 := sqrtU_nonneg _ _
    have hs2_nn : 0 ≤ s2 := sqrtU_nonneg _ _
    have hs1_sq : s1 ^ 2 = F1 := sqrtU_sq T hF1_nn
    have hs2_sq : s2 ^ 2 = F2 := sqrtU_sq T hF2_nn
    set q := sqrtU T (5 * η) * |φ₂ - φ₁|
    have hq_nn : 0 ≤ q := mul_nonneg (sqrtU_nonneg _ _) (abs_nonneg _)
    have hq_sq : q ^ 2 ≤ (ofReal T (d / 2)) ^ 2 * M := by
      dsimp only [q]; rw [mul_pow, sqrtU_sq T (by linarith), sq_abs]; exact h5η
    have hdiff_fac : |F2 - F1| = |s2 - s1| * (s2 + s1) := by
      have : F2 - F1 = (s2 - s1) * (s2 + s1) := by nlinarith only [hs1_sq, hs2_sq]
      rw [this, abs_mul, abs_of_nonneg (add_nonneg hs2_nn hs1_nn)]
    have hs2_le : s2 ≤ s1 + q := by have := (abs_le.mp hl).2; linarith
    have hstep1 : |F2 - F1| ≤ q * (2 * s1 + q) := by
      rw [hdiff_fac]
      exact mul_le_mul hl (by linarith only [hs2_le]) (add_nonneg hs2_nn hs1_nn) hq_nn
    have hd_posT : 0 < ofReal T d := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hd_pos
    have hd_le1T : ofReal T d ≤ 1 := by rw [← map_one (ofReal T)]; exact (ofReal_le_iff T).mpr (min_le_right _ _)
    have hq_le : q ≤ ofReal T (d / 2) * sqrtU T M := by
      have hsq : (ofReal T (d / 2) * sqrtU T M) ^ 2 = (ofReal T (d / 2)) ^ 2 * M := by
        rw [mul_pow, sqrtU_sq T hM]
      have hrhs_nn : 0 ≤ ofReal T (d / 2) * sqrtU T M :=
        mul_nonneg (by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by linarith)) (sqrtU_nonneg _ _)
      nlinarith only [hq_sq, hsq, hq_nn, hrhs_nn]
    have h2qs1 : 2 * q * s1 ≤ ofReal T d * (F1 + M / 4) := by
      have h1 : 2 * q * s1 ≤ ofReal T d * (sqrtU T M * s1) := by
        have hmap : 2 * ofReal T (d / 2) = ofReal T d := by rw [map_div₀, map_ofNat]; ring
        have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq_le hs1_nn) (by norm_num : (0 : T.carrier) ≤ 2)
        calc 2 * q * s1 = 2 * (q * s1) := by ring
          _ ≤ 2 * (ofReal T (d / 2) * sqrtU T M * s1) := hmul
          _ = (2 * ofReal T (d / 2)) * (sqrtU T M * s1) := by ring
          _ = ofReal T d * (sqrtU T M * s1) := by rw [hmap]
      have ham : sqrtU T M * s1 ≤ F1 + M / 4 := by
        have hsqM := sqrtU_sq T hM
        nlinarith only [hsqM, hs1_sq, sq_nonneg (s1 - sqrtU T M / 2)]
      nlinarith only [h1, ham, hd_posT]
    have hq2_le : q ^ 2 ≤ ofReal T d * (M / 4) := by
      have hmap : (ofReal T (d / 2)) ^ 2 = (ofReal T d) ^ 2 / 4 := by rw [map_div₀, map_ofNat]; ring
      rw [hmap] at hq_sq
      nlinarith only [hq_sq, hd_posT, hd_le1T, hM]
    have hcomb : |F2 - F1| ≤ ofReal T d * (F1 + M) := by
      nlinarith only [hstep1, h2qs1, hq2_le, hd_posT, hM]
    nlinarith only [hcomb, hδ1, hF1_nn, hM]
  -- (P2) Meet lock (M): `y ≰ z`, `m ≤ y, z` ⇒ for any standard `δ > 0`, `g_y(θ_y) + (h_z - h_m)(θ_y) ≤ (1 + δ) (h_y - h_m)(θ_y)`
  have hM_lock : ∀ {iy jy iz jz im jm}, ¬(iy ≤ iz ∧ jy ≤ jz) →
      im ≤ iy → jm ≤ jy → im ≤ iz → jm ≤ jz → ∀ (δ : ℝ), 0 < δ →
      g iy jy (θ iy jy) + (h iz jz (θ iy jy) - h im jm (θ iy jy)) ≤
        ofReal T (1 + δ) * (h iy jy (θ iy jy) - h im jm (θ iy jy)) := by
    intro iy jy iz jz im jm hnot himy hjmy himz hjmz δ hδ
    obtain ⟨α, hα_inf, hα_sep⟩ := hwit iy jy iz jz hnot
    have hα_4 : |α| ≤ 1 / 4 := by
      have h1 := (isInfinitesimal_iff_lt.mp hα_inf) (1 / 4) (by norm_num)
      rw [map_div₀, map_one, map_ofNat] at h1; exact h1.le
    have hq := hquad iy jy α hα_4
    set Fy := fun φ => h iy jy φ - h im jm φ
    set Fz := fun φ => h iz jz φ - h im jm φ
    have hsep_eq : g iy jy α + Fz α < Fy α := by dsimp only [g, h, Fy, Fz, npDiff]; linarith only [hα_sep]
    have hdist : L * (α - θ iy jy) ^ 2 ≤ Fy α := by
      have h1 := hg_nn iy jy (θ iy jy); have h2 := hF_nn himz hjmz α
      linarith only [hq, hsep_eq, h1, h2]
    -- Apply transfer from `α` to `θ iy jy` on BOTH `Fy` and `Fz` with `M = Fy α`!
    set ε' : ℝ := min (δ / 10) (1 / 10)
    have hε'_pos : 0 < ε' := lt_min (by linarith) (by norm_num)
    have hFy_α_nn : 0 ≤ Fy α := hF_nn himy hjmy α
    have htr_y := hTr himy hjmy (φ₁ := α) (φ₂ := θ iy jy) (M := Fy α) 1 ε' zero_lt_one hε'_pos hFy_α_nn
      (by simpa [map_one, one_mul] using hdist)
    have htr_z := hTr himz hjmz (φ₁ := α) (φ₂ := θ iy jy) (M := Fy α) 1 ε' zero_lt_one hε'_pos hFy_α_nn
      (by simpa [map_one, one_mul] using hdist)
    have hy_lo : (1 - 2 * ofReal T ε') * Fy α ≤ Fy (θ iy jy) := by
      have h1 := (abs_le.mp htr_y).1; dsimp only [Fy] at h1 ⊢; linarith
    have hz_hi : Fz (θ iy jy) ≤ Fz α + ofReal T ε' * (Fz α + Fy α) := by
      have h1 := (abs_le.mp htr_z).2; dsimp only [Fz] at h1 ⊢; linarith
    have hFz_le_Fy : Fz α ≤ Fy α := by linarith only [hsep_eq, hg_nn iy jy α]
    have hε'_le10 : ofReal T ε' ≤ 1 / 10 := by
      have : ofReal T ε' ≤ ofReal T (1 / 10) := (ofReal_le_iff T).mpr (min_le_right _ _)
      rwa [map_div₀, map_one, map_ofNat] at this
    have hε'_leδ : ofReal T ε' ≤ ofReal T δ / 10 := by
      have : ofReal T ε' ≤ ofReal T (δ / 10) := (ofReal_le_iff T).mpr (min_le_left _ _)
      rwa [map_div₀, map_ofNat] at this
    have hε'_nn : 0 ≤ ofReal T ε' := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hε'_pos.le
    have hsum_α : g iy jy (θ iy jy) + Fz (θ iy jy) ≤ (1 + 2 * ofReal T ε') * Fy α := by
      have h1 : g iy jy (θ iy jy) ≤ g iy jy α := by nlinarith only [hq, hL_pos, sq_nonneg (α - θ iy jy)]
      nlinarith only [h1, hsep_eq, hz_hi, hFz_le_Fy, hε'_nn]
    have hratio : 1 + 2 * ofReal T ε' ≤ ofReal T (1 + δ) * (1 - 2 * ofReal T ε') := by
      rw [map_add, map_one]
      nlinarith only [hε'_le10, hε'_leδ, hε'_nn]
    have h1 : (1 + 2 * ofReal T ε') * Fy α ≤ ofReal T (1 + δ) * ((1 - 2 * ofReal T ε') * Fy α) := by
      have := mul_le_mul_of_nonneg_right hratio hFy_α_nn; linarith only [this]
    have hpos : 0 ≤ ofReal T (1 + δ) := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by linarith)
    nlinarith only [hsum_α, h1, hy_lo, hpos]
  -- (P2) Join lock (T): `y ≰ z`, `u ≥ y, z` ⇒ for any standard `δ > 0`, `(h_u - h_y)(θ_u) ≤ (1 + δ) (h_u - h_z)(θ_u)`
  have hT_lock : ∀ {iy jy iz jz iu ju}, ¬(iy ≤ iz ∧ jy ≤ jz) →
      iy ≤ iu → jy ≤ ju → iz ≤ iu → jz ≤ ju → ∀ (δ : ℝ), 0 < δ →
      h iu ju (θ iu ju) - h iy jy (θ iu ju) ≤
        ofReal T (1 + δ) * (h iu ju (θ iu ju) - h iz jz (θ iu ju)) := by
    intro iy jy iz jz iu ju hnot hiyu hjyu hizu hjzu δ hδ
    obtain ⟨α, hα_inf, hα_sep⟩ := hwit iy jy iz jz hnot
    have hα_4 : |α| ≤ 1 / 4 := by
      have h1 := (isInfinitesimal_iff_lt.mp hα_inf) (1 / 4) (by norm_num)
      rw [map_div₀, map_one, map_ofNat] at h1; exact h1.le
    have hq := hquad iu ju α hα_4
    have hA_le := (subset_iff_supportTheta_le T (A iy jy) (A iu ju)).mp (hmonoA _ _ _ _ hiyu hjyu) (piU T / 2 + α)
    have hB_le := (subset_iff_supportTheta_le T (A iy jy) (B iy jy)).mp (hAB iy jy) (piU T / 2 + α)
    set Fy := fun φ => h iu ju φ - h iy jy φ
    set Fz := fun φ => h iu ju φ - h iz jz φ
    have hdist : L * (α - θ iu ju) ^ 2 ≤ Fz α := by
      have h1 : g iu ju α < Fz α := by dsimp only [g, h, Fz, npDiff]; linarith only [hα_sep, hA_le]
      have h2 := hg_nn iu ju (θ iu ju)
      linarith only [hq, h1, h2]
    have hFy_lt_Fz : Fy α < Fz α := by dsimp only [h, Fy, Fz]; linarith only [hα_sep, hB_le]
    set ε' : ℝ := min (δ / 10) (1 / 10)
    have hε'_pos : 0 < ε' := lt_min (by linarith) (by norm_num)
    have hFz_α_nn : 0 ≤ Fz α := hF_nn hizu hjzu α
    have htr_y := hTr hiyu hjyu (φ₁ := α) (φ₂ := θ iu ju) (M := Fz α) 1 ε' zero_lt_one hε'_pos hFz_α_nn
      (by simpa [map_one, one_mul] using hdist)
    have htr_z := hTr hizu hjzu (φ₁ := α) (φ₂ := θ iu ju) (M := Fz α) 1 ε' zero_lt_one hε'_pos hFz_α_nn
      (by simpa [map_one, one_mul] using hdist)
    have hz_lo : (1 - 2 * ofReal T ε') * Fz α ≤ Fz (θ iu ju) := by
      have h1 := (abs_le.mp htr_z).1; dsimp only [Fz] at h1 ⊢; linarith
    have hy_hi : Fy (θ iu ju) ≤ (1 + 2 * ofReal T ε') * Fz α := by
      have h1 := (abs_le.mp htr_y).2; dsimp only [Fy] at h1 ⊢
      have hε'_nn : 0 ≤ ofReal T ε' := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hε'_pos.le
      nlinarith only [h1, hFy_lt_Fz, hε'_nn]
    have hε'_le10 : ofReal T ε' ≤ 1 / 10 := by
      have : ofReal T ε' ≤ ofReal T (1 / 10) := (ofReal_le_iff T).mpr (min_le_right _ _)
      rwa [map_div₀, map_one, map_ofNat] at this
    have hε'_leδ : ofReal T ε' ≤ ofReal T δ / 10 := by
      have : ofReal T ε' ≤ ofReal T (δ / 10) := (ofReal_le_iff T).mpr (min_le_left _ _)
      rwa [map_div₀, map_ofNat] at this
    have hε'_nn : 0 ≤ ofReal T ε' := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hε'_pos.le
    have hratio : 1 + 2 * ofReal T ε' ≤ ofReal T (1 + δ) * (1 - 2 * ofReal T ε') := by
      rw [map_add, map_one]; nlinarith only [hε'_le10, hε'_leδ, hε'_nn]
    have h1 : (1 + 2 * ofReal T ε') * Fz α ≤ ofReal T (1 + δ) * ((1 - 2 * ofReal T ε') * Fz α) := by
      have := mul_le_mul_of_nonneg_right hratio hFz_α_nn; linarith only [this]
    have hpos : 0 ≤ ofReal T (1 + δ) := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by linarith)
    nlinarith only [hy_hi, h1, hz_lo, hpos]
  -- Core asymmetric 7-vertex lemma: proves `D₂ ≪ D₂'` for any orientation of `(Fin 3 × Fin 3)`
  -- Vertices (0-indexed): a=(0,1), b=(1,0), c=(0,2), d=(1,1), e=(2,0), q=(2,1), r=(1,2)
  have hD2_lt : ∀ (sw : Bool),
      let idx : Fin 3 → Fin 3 → Fin 3 × Fin 3 := fun i j => if sw then (j, i) else (i, j)
      let θ' : Fin 3 → Fin 3 → T.carrier := fun i j => θ (idx i j).1 (idx i j).2
      let h' : Fin 3 → Fin 3 → T.carrier → T.carrier := fun i j φ => h (idx i j).1 (idx i j).2 φ
      let D2 := h' 2 1 (θ' 2 1) - h' 0 1 (θ' 2 1)
      let D2' := h' 1 2 (θ' 1 2) - h' 1 0 (θ' 1 2)
      0 < D2 ∧ 0 < D2' ∧ D2 ≤ (1 / 2 : T.carrier) * D2' := by
    intro sw
    -- Helper to lift all order & lock inequalities through `sw` (swapping coords when `sw = true`)
    let p : Fin 3 → Fin 3 → Fin 3 × Fin 3 := fun i j => if sw then (j, i) else (i, j)
    have hp_le : ∀ {i₁ j₁ i₂ j₂}, i₁ ≤ i₂ → j₁ ≤ j₂ →
        (p i₁ j₁).1 ≤ (p i₂ j₂).1 ∧ (p i₁ j₁).2 ≤ (p i₂ j₂).2 := by
      intro i₁ j₁ i₂ j₂ hi hj; cases sw <;> simp [p, hi, hj]
    have hp_not : ∀ {i₁ j₁ i₂ j₂}, ¬(i₁ ≤ i₂ ∧ j₁ ≤ j₂) →
        ¬((p i₁ j₁).1 ≤ (p i₂ j₂).1 ∧ (p i₁ j₁).2 ≤ (p i₂ j₂).2) := by
      intro i₁ j₁ i₂ j₂ hn h
      cases sw <;> simp only [p, Bool.false_eq_true, ↓reduceIte] at h
      · exact hn h
      · exact hn ⟨h.2, h.1⟩
    let θ' : Fin 3 → Fin 3 → T.carrier := fun i j => θ (p i j).1 (p i j).2
    let h' : Fin 3 → Fin 3 → T.carrier → T.carrier := fun i j φ => h (p i j).1 (p i j).2 φ
    let g' : Fin 3 → Fin 3 → T.carrier → T.carrier := fun i j φ => g (p i j).1 (p i j).2 φ
    -- Shorthand for P1, Tr, M, T in `p`-coordinates
    have P1' : ∀ {i₁ j₁ i₂ j₂}, i₁ ≤ i₂ → j₁ ≤ j₂ →
        L * (θ' i₁ j₁ - θ' i₂ j₂) ^ 2 ≤ (h' i₂ j₂ (θ' i₁ j₁) - h' i₁ j₁ (θ' i₁ j₁)) + g' i₁ j₁ (θ' i₁ j₁) :=
      fun hi hj => hP1 (hp_le hi hj).1 (hp_le hi hj).2
    have Tr' : ∀ {i₁ j₁ i₂ j₂}, i₁ ≤ i₂ → j₁ ≤ j₂ → ∀ {φ₁ φ₂ M : T.carrier} (C δ : ℝ),
        0 < C → 0 < δ → 0 ≤ M → L * (φ₁ - φ₂) ^ 2 ≤ ofReal T C * M →
        |(h' i₂ j₂ φ₂ - h' i₁ j₁ φ₂) - (h' i₂ j₂ φ₁ - h' i₁ j₁ φ₁)| ≤
          ofReal T δ * ((h' i₂ j₂ φ₁ - h' i₁ j₁ φ₁) + M) :=
      fun {_ _ _ _} hi hj {φ₁ φ₂ M} C δ hC hδ hM hd =>
        hTr (hp_le hi hj).1 (hp_le hi hj).2 (φ₁ := φ₁) (φ₂ := φ₂) (M := M) C δ hC hδ hM hd
    have M' : ∀ {iy jy iz jz im jm}, ¬(iy ≤ iz ∧ jy ≤ jz) →
        im ≤ iy → jm ≤ jy → im ≤ iz → jm ≤ jz → ∀ (δ : ℝ), 0 < δ →
        g' iy jy (θ' iy jy) + (h' iz jz (θ' iy jy) - h' im jm (θ' iy jy)) ≤
          ofReal T (1 + δ) * (h' iy jy (θ' iy jy) - h' im jm (θ' iy jy)) :=
      fun hn h1 h2 h3 h4 δ hδ => hM_lock (hp_not hn) (hp_le h1 h2).1 (hp_le h1 h2).2
        (hp_le h3 h4).1 (hp_le h3 h4).2 δ hδ
    have T' : ∀ {iy jy iz jz iu ju}, ¬(iy ≤ iz ∧ jy ≤ jz) →
        iy ≤ iu → jy ≤ ju → iz ≤ iu → jz ≤ ju → ∀ (δ : ℝ), 0 < δ →
        h' iu ju (θ' iu ju) - h' iy jy (θ' iu ju) ≤
          ofReal T (1 + δ) * (h' iu ju (θ' iu ju) - h' iz jz (θ' iu ju)) :=
      fun hn h1 h2 h3 h4 δ hδ => hT_lock (hp_not hn) (hp_le h1 h2).1 (hp_le h1 h2).2
        (hp_le h3 h4).1 (hp_le h3 h4).2 δ hδ
    have Fnn' : ∀ {i₁ j₁ i₂ j₂}, i₁ ≤ i₂ → j₁ ≤ j₂ → ∀ φ, 0 ≤ h' i₂ j₂ φ - h' i₁ j₁ φ :=
      fun hi hj φ => hF_nn (hp_le hi hj).1 (hp_le hi hj).2 φ
    have gnn' : ∀ i j φ, 0 ≤ g' i j φ := fun i j φ => hg_nn (p i j).1 (p i j).2 φ
    -- Strict positivity of `h' u (θ' u) - h' y (θ' u)` whenever `y ≰ z` and `y, z ≤ u`
    have hpos_join : ∀ {iy jy iz jz iu ju}, ¬(iy ≤ iz ∧ jy ≤ jz) →
        iy ≤ iu → jy ≤ ju → iz ≤ iu → jz ≤ ju →
        0 < h' iu ju (θ' iu ju) - h' iz jz (θ' iu ju) := by
      intro iy jy iz jz iu ju hn h1 h2 h3 h4
      by_contra h0
      have hz0 : h' iu ju (θ' iu ju) - h' iz jz (θ' iu ju) = 0 :=
        le_antisymm (le_of_not_gt h0) (Fnn' h3 h4 _)
      obtain ⟨α, hα_inf, hα_sep⟩ := hwit (p iy jy).1 (p iy jy).2 (p iz jz).1 (p iz jz).2 (hp_not hn)
      have hα_4 : |α| ≤ 1 / 4 := by
        have h1' := (isInfinitesimal_iff_lt.mp hα_inf) (1 / 4) (by norm_num)
        rw [map_div₀, map_one, map_ofNat] at h1'; exact h1'.le
      have hq := hquad (p iu ju).1 (p iu ju).2 α hα_4
      have hA_le := (subset_iff_supportTheta_le T _ _).mp
        (hmonoA _ _ _ _ (hp_le h1 h2).1 (hp_le h1 h2).2) (piU T / 2 + α)
      have hFz_pos : 0 < h' iu ju α - h' iz jz α := by
        have h1' : g' iu ju α < h' iu ju α - h' iz jz α := by
          dsimp only [g', h', g, h, npDiff]; linarith only [hα_sep, hA_le]
        linarith only [h1', gnn' iu ju α]
      have hdist : L * (α - θ' iu ju) ^ 2 ≤ h' iu ju α - h' iz jz α := by
        have h1' : g' iu ju α < h' iu ju α - h' iz jz α := by
          dsimp only [g', h', g, h, npDiff]; linarith only [hα_sep, hA_le]
        linarith only [hq, h1', gnn' iu ju (θ' iu ju)]
      have htr := Tr' h3 h4 (φ₁ := α) (φ₂ := θ' iu ju) (M := h' iu ju α - h' iz jz α) 1 (1 / 4)
        zero_lt_one (by norm_num) hFz_pos.le (by simpa [map_one, one_mul] using hdist)
      have hm : ofReal T (1 / 4) = (1 / 4 : T.carrier) := by rw [map_div₀, map_one, map_ofNat]
      rw [hm, hz0] at htr
      have h1' := (abs_le.mp htr).1
      linarith only [h1', hFz_pos]
    set D1 := h' 1 1 (θ' 1 1) - h' 0 1 (θ' 1 1) -- h_d - h_a at θ_d
    set D2 := h' 2 1 (θ' 2 1) - h' 0 1 (θ' 2 1) -- h_q - h_a at θ_q
    set D2' := h' 1 2 (θ' 1 2) - h' 1 0 (θ' 1 2) -- h_r - h_b at θ_r
    have hD1_pos : 0 < D1 := hpos_join (iy := 1) (jy := 0) (iz := 0) (jz := 1) (iu := 1) (ju := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hD2_pos : 0 < D2 := hpos_join (iy := 2) (jy := 0) (iz := 0) (jz := 1) (iu := 2) (ju := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hD2'_pos : 0 < D2' := hpos_join (iy := 0) (jy := 2) (iz := 1) (jz := 0) (iu := 1) (ju := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    -- (i) Angle lock: `L (θ'_e - θ'_d)² ≤ 20 D2` (and `L (θ'_c - θ'_d)² ≤ 20 D2'`)
    have h_angle_lock : ∀ (sw2 : Bool),
        let q_ : Fin 3 → Fin 3 → Fin 3 × Fin 3 := fun i j => if sw2 then (j, i) else (i, j)
        let θ'' : Fin 3 → Fin 3 → T.carrier := fun i j => θ' (q_ i j).1 (q_ i j).2
        let h'' : Fin 3 → Fin 3 → T.carrier → T.carrier := fun i j φ => h' (q_ i j).1 (q_ i j).2 φ
        let D2_loc := h'' 2 1 (θ'' 2 1) - h'' 0 1 (θ'' 2 1)
        L * (θ'' 2 0 - θ'' 1 1) ^ 2 ≤ 20 * D2_loc ∧
        (∀ δ : ℝ, 0 < δ → h'' 1 1 (θ'' 1 1) - h'' 0 1 (θ'' 1 1) ≤ ofReal T δ * D2_loc) ∧
        (9 / 10 : T.carrier) * D2_loc ≤ h'' 2 1 (θ'' 1 1) - h'' 0 1 (θ'' 1 1) ∧
        h'' 2 1 (θ'' 1 1) - h'' 0 1 (θ'' 1 1) ≤ (11 / 10 : T.carrier) * D2_loc := by
      intro sw2
      -- Notice `sw2 = false` gives `(a,b,d,e,q)` and `sw2 = true` gives `(b,a,d,c,r)`!
      let q_ : Fin 3 → Fin 3 → Fin 3 × Fin 3 := fun i j => if sw2 then (j, i) else (i, j)
      have hq_le : ∀ {i₁ j₁ i₂ j₂}, i₁ ≤ i₂ → j₁ ≤ j₂ →
          (q_ i₁ j₁).1 ≤ (q_ i₂ j₂).1 ∧ (q_ i₁ j₁).2 ≤ (q_ i₂ j₂).2 := by
        intro i₁ j₁ i₂ j₂ hi hj; cases sw2 <;> simp [q_, hi, hj]
      have hq_not : ∀ {i₁ j₁ i₂ j₂}, ¬(i₁ ≤ i₂ ∧ j₁ ≤ j₂) →
          ¬((q_ i₁ j₁).1 ≤ (q_ i₂ j₂).1 ∧ (q_ i₁ j₁).2 ≤ (q_ i₂ j₂).2) := by
        intro i₁ j₁ i₂ j₂ hn h
        cases sw2 <;> simp only [q_, Bool.false_eq_true, ↓reduceIte] at h
        · exact hn h
        · exact hn ⟨h.2, h.1⟩
      let θ'' : Fin 3 → Fin 3 → T.carrier := fun i j => θ' (q_ i j).1 (q_ i j).2
      let h'' : Fin 3 → Fin 3 → T.carrier → T.carrier := fun i j φ => h' (q_ i j).1 (q_ i j).2 φ
      let g'' : Fin 3 → Fin 3 → T.carrier → T.carrier := fun i j φ => g' (q_ i j).1 (q_ i j).2 φ
      have P1'' : ∀ {i₁ j₁ i₂ j₂}, i₁ ≤ i₂ → j₁ ≤ j₂ →
          L * (θ'' i₁ j₁ - θ'' i₂ j₂) ^ 2 ≤ (h'' i₂ j₂ (θ'' i₁ j₁) - h'' i₁ j₁ (θ'' i₁ j₁)) + g'' i₁ j₁ (θ'' i₁ j₁) :=
        fun hi hj => P1' (hq_le hi hj).1 (hq_le hi hj).2
      have Tr'' : ∀ {i₁ j₁ i₂ j₂}, i₁ ≤ i₂ → j₁ ≤ j₂ → ∀ {φ₁ φ₂ M : T.carrier} (C δ : ℝ),
          0 < C → 0 < δ → 0 ≤ M → L * (φ₁ - φ₂) ^ 2 ≤ ofReal T C * M →
          |(h'' i₂ j₂ φ₂ - h'' i₁ j₁ φ₂) - (h'' i₂ j₂ φ₁ - h'' i₁ j₁ φ₁)| ≤
            ofReal T δ * ((h'' i₂ j₂ φ₁ - h'' i₁ j₁ φ₁) + M) :=
        fun {_ _ _ _} hi hj {φ₁ φ₂ M} C δ hC hδ hM hd =>
          Tr' (hq_le hi hj).1 (hq_le hi hj).2 (φ₁ := φ₁) (φ₂ := φ₂) (M := M) C δ hC hδ hM hd
      have M'' : ∀ {iy jy iz jz im jm}, ¬(iy ≤ iz ∧ jy ≤ jz) →
          im ≤ iy → jm ≤ jy → im ≤ iz → jm ≤ jz → ∀ (δ : ℝ), 0 < δ →
          g'' iy jy (θ'' iy jy) + (h'' iz jz (θ'' iy jy) - h'' im jm (θ'' iy jy)) ≤
            ofReal T (1 + δ) * (h'' iy jy (θ'' iy jy) - h'' im jm (θ'' iy jy)) :=
        fun hn h1 h2 h3 h4 δ hδ => M' (hq_not hn) (hq_le h1 h2).1 (hq_le h1 h2).2
          (hq_le h3 h4).1 (hq_le h3 h4).2 δ hδ
      have T'' : ∀ {iy jy iz jz iu ju}, ¬(iy ≤ iz ∧ jy ≤ jz) →
          iy ≤ iu → jy ≤ ju → iz ≤ iu → jz ≤ ju → ∀ (δ : ℝ), 0 < δ →
          h'' iu ju (θ'' iu ju) - h'' iy jy (θ'' iu ju) ≤
            ofReal T (1 + δ) * (h'' iu ju (θ'' iu ju) - h'' iz jz (θ'' iu ju)) :=
        fun hn h1 h2 h3 h4 δ hδ => T' (hq_not hn) (hq_le h1 h2).1 (hq_le h1 h2).2
          (hq_le h3 h4).1 (hq_le h3 h4).2 δ hδ
      have Fnn'' : ∀ {i₁ j₁ i₂ j₂}, i₁ ≤ i₂ → j₁ ≤ j₂ → ∀ φ, 0 ≤ h'' i₂ j₂ φ - h'' i₁ j₁ φ :=
        fun hi hj φ => Fnn' (hq_le hi hj).1 (hq_le hi hj).2 φ
      have gnn'' : ∀ i j φ, 0 ≤ g'' i j φ := fun i j φ => gnn' (q_ i j).1 (q_ i j).2 φ
      set d1 := h'' 1 1 (θ'' 1 1) - h'' 0 1 (θ'' 1 1)
      set d2 := h'' 2 1 (θ'' 2 1) - h'' 0 1 (θ'' 2 1)
      have hd1_nn : 0 ≤ d1 := Fnn'' (by decide) (by decide) _
      have hd2_nn : 0 ≤ d2 := Fnn'' (by decide) (by decide) _
      -- (T) at d=(1,1) for a=(0,1) || b=(1,0)
      have hdb_le : h'' 1 1 (θ'' 1 1) - h'' 1 0 (θ'' 1 1) ≤ (11 / 10 : T.carrier) * d1 := by
        have h1 := T'' (iy := 1) (jy := 0) (iz := 0) (jz := 1) (iu := 1) (ju := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (1 / 10) (by norm_num)
        have hm : ofReal T (1 + 1 / 10) = (11 / 10 : T.carrier) := by
          rw [show (1 + 1 / 10 : ℝ) = 11 / 10 by norm_num, map_div₀, map_ofNat, map_ofNat]
        rwa [hm] at h1
      -- (M) on d=(1,1) ≰ e=(2,0) (meet b=(1,0)): g_d(θ_d) ≤ 1.1 (h_d - h_b)(θ_d) ≤ 1.5 d1
      have hgd_le : g'' 1 1 (θ'' 1 1) ≤ (3 / 2 : T.carrier) * d1 := by
        have h1 := M'' (iy := 1) (jy := 1) (iz := 2) (jz := 0) (im := 1) (jm := 0)
          (by decide) (by decide) (by decide) (by decide) (by decide) (1 / 10) (by norm_num)
        have hm : ofReal T (1 + 1 / 10) = (11 / 10 : T.carrier) := by
          rw [show (1 + 1 / 10 : ℝ) = 11 / 10 by norm_num, map_div₀, map_ofNat, map_ofNat]
        rw [hm] at h1
        have h2 := Fnn'' (i₁ := 1) (j₁ := 0) (i₂ := 2) (j₂ := 0) (by decide) (by decide) (θ'' 1 1)
        nlinarith only [h1, h2, hdb_le, hd1_nn]
      -- (P1) on d ≤ q=(2,1): L (θ_d - θ_q)² ≤ (h_q - h_d)(θ_d) + g_d(θ_d) ≤ 3 (h_q - h_a)(θ_d)
      set Fqa_d := h'' 2 1 (θ'' 1 1) - h'' 0 1 (θ'' 1 1)
      have hFqa_d_nn : 0 ≤ Fqa_d := Fnn'' (by decide) (by decide) _
      have hd1_le_Fqa : d1 ≤ Fqa_d := by
        have := Fnn'' (i₁ := 1) (j₁ := 1) (i₂ := 2) (j₂ := 1) (by decide) (by decide) (θ'' 1 1)
        dsimp only [d1, Fqa_d]; linarith
      have hdist_dq_d : L * (θ'' 1 1 - θ'' 2 1) ^ 2 ≤ 3 * Fqa_d := by
        have h1 := P1'' (i₁ := 1) (j₁ := 1) (i₂ := 2) (j₂ := 1) (by decide) (by decide)
        have h2 : h'' 2 1 (θ'' 1 1) - h'' 1 1 (θ'' 1 1) ≤ Fqa_d := by
          dsimp only [Fqa_d]; linarith only [hd1_nn]
        linarith only [h1, h2, hgd_le, hd1_le_Fqa, hd1_nn]
      -- Transfer Fqa between θ_d and θ_q gives `Fqa_d ∈ [0.9, 1.1] d2` and `L (θ_d - θ_q)² ≤ 4 d2`
      have htr_dq := Tr'' (i₁ := 0) (j₁ := 1) (i₂ := 2) (j₂ := 1) (by decide) (by decide)
        (φ₁ := θ'' 1 1) (φ₂ := θ'' 2 1) (M := Fqa_d) 3 (1 / 40) (by norm_num) (by norm_num) hFqa_d_nn
        (by simpa [map_ofNat] using hdist_dq_d)
      have hm40 : ofReal T (1 / 40) = (1 / 40 : T.carrier) := by rw [map_div₀, map_one, map_ofNat]
      rw [hm40] at htr_dq
      have hFqa_d_lo : (9 / 10 : T.carrier) * d2 ≤ Fqa_d := by
        have h := (abs_le.mp htr_dq).2; dsimp only [Fqa_d, d2] at h ⊢; linarith
      have hFqa_d_hi : Fqa_d ≤ (11 / 10 : T.carrier) * d2 := by
        have h := (abs_le.mp htr_dq).1; dsimp only [Fqa_d, d2] at h ⊢; linarith
      have hdist_dq : L * (θ'' 1 1 - θ'' 2 1) ^ 2 ≤ 4 * d2 := by nlinarith only [hdist_dq_d, hFqa_d_hi, hd2_nn]
      -- `(h_q - h_b)(θ_q) = (1 ± δ) d2`
      have hFqb_q_le : ∀ δ : ℝ, 0 < δ → h'' 2 1 (θ'' 2 1) - h'' 1 0 (θ'' 2 1) ≤ ofReal T (1 + δ) * d2 := by
        intro δ hδ
        have h1 := T'' (iy := 0) (jy := 1) (iz := 1) (jz := 0) (iu := 1) (ju := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (δ / 10) (by linarith)
        -- At `θ_d`: `(h_q - h_b)(θ_d) = (h_q - h_d)(θ_d) + (h_d - h_b)(θ_d) ≤ Fqa_d + (δ/10) d1`
        have h2 := T'' (iy := 1) (jy := 0) (iz := 0) (jz := 1) (iu := 1) (ju := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (δ / 10) (by linarith)
        have hqb_d : h'' 2 1 (θ'' 1 1) - h'' 1 0 (θ'' 1 1) ≤ Fqa_d + ofReal T (δ / 10) * d1 := by
          rw [map_add, map_one] at h2; dsimp only [Fqa_d, d1] at *; linarith
        have htr1 := Tr'' (i₁ := 0) (j₁ := 1) (i₂ := 2) (j₂ := 1) (by decide) (by decide)
          (φ₁ := θ'' 2 1) (φ₂ := θ'' 1 1) (M := d2) 4 (min (δ / 10) (1 / 10)) (by norm_num)
          (lt_min (by linarith) (by norm_num)) hd2_nn (by
            have : (θ'' 2 1 - θ'' 1 1) ^ 2 = (θ'' 1 1 - θ'' 2 1) ^ 2 := by ring
            simpa [map_ofNat, this] using hdist_dq)
        have htr2 := Tr'' (i₁ := 1) (j₁ := 0) (i₂ := 2) (j₂ := 1) (by decide) (by decide)
          (φ₁ := θ'' 1 1) (φ₂ := θ'' 2 1) (M := d2) 4 (min (δ / 10) (1 / 10)) (by norm_num)
          (lt_min (by linarith) (by norm_num)) hd2_nn (by simpa [map_ofNat] using hdist_dq)
        have hm1 : ofReal T (min (δ / 10) (1 / 10)) ≤ ofReal T (δ / 10) := (ofReal_le_iff T).mpr (min_le_left _ _)
        have hm2 : ofReal T (min (δ / 10) (1 / 10)) ≤ 1 / 10 := by
          have := (ofReal_le_iff T).mpr (min_le_right (δ / 10) (1 / 10))
          rwa [map_div₀, map_one, map_ofNat] at this
        have hFqa_d_tight : Fqa_d ≤ d2 + 2 * ofReal T (δ / 10) * d2 := by
          have := (abs_le.mp htr1).2; dsimp only [Fqa_d, d2] at *; nlinarith only [this, hm1, hd2_nn]
        have hqb_d_le : h'' 2 1 (θ'' 1 1) - h'' 1 0 (θ'' 1 1) ≤ (1 + 4 * ofReal T (δ / 10)) * d2 := by
          have hδ10_nn : 0 ≤ ofReal T (δ / 10) := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by linarith)
          have hd1_le2 : d1 ≤ 2 * d2 := by linarith only [hd1_le_Fqa, hFqa_d_hi, hd2_nn]
          nlinarith only [hqb_d, hFqa_d_tight, hd1_le2, hδ10_nn]
        have hqb_q : h'' 2 1 (θ'' 2 1) - h'' 1 0 (θ'' 2 1) ≤
            (h'' 2 1 (θ'' 1 1) - h'' 1 0 (θ'' 1 1)) +
              ofReal T (min (δ / 10) (1 / 10)) * ((h'' 2 1 (θ'' 1 1) - h'' 1 0 (θ'' 1 1)) + d2) :=
          by have := (abs_le.mp htr2).2; linarith only [this]
        have h1m := ofReal_le_iff T |>.mpr (min_le_left (δ / 10) (1 / 10))
        have hmap : ofReal T (1 + δ) = 1 + 10 * ofReal T (δ / 10) := by
          rw [map_add, map_one, map_div₀, map_ofNat]; ring
        rw [hmap]
        have hδ10_nn : 0 ≤ ofReal T (δ / 10) := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by linarith)
        have hqb_d_nn := Fnn'' (i₁ := 1) (j₁ := 0) (i₂ := 2) (j₂ := 1) (by decide) (by decide) (θ'' 1 1)
        have h1m_nn : 0 ≤ ofReal T (min (δ / 10) (1 / 10)) := by
          rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (lt_min (by linarith) (by norm_num)).le
        have h4m : ofReal T (min (δ / 10) (1 / 10)) * (4 * ofReal T (δ / 10)) ≤ ofReal T (δ / 10) := by
          nlinarith only [hm2, hδ10_nn]
        have hstep : ofReal T (min (δ / 10) (1 / 10)) * ((h'' 2 1 (θ'' 1 1) - h'' 1 0 (θ'' 1 1)) + d2) ≤
            (3 * ofReal T (δ / 10)) * d2 := by
          have h1 : (h'' 2 1 (θ'' 1 1) - h'' 1 0 (θ'' 1 1)) + d2 ≤ (2 + 4 * ofReal T (δ / 10)) * d2 := by
            nlinarith only [hqb_d_le, hd2_nn]
          have h2 : ofReal T (min (δ / 10) (1 / 10)) * ((2 + 4 * ofReal T (δ / 10)) * d2) =
              (2 * ofReal T (min (δ / 10) (1 / 10)) + ofReal T (min (δ / 10) (1 / 10)) * (4 * ofReal T (δ / 10))) * d2 := by ring
          have h3 := mul_le_mul_of_nonneg_left h1 h1m_nn
          rw [h2] at h3
          nlinarith only [h3, h1m, h4m, hd2_nn]
        nlinarith only [hqb_q, hqb_d_le, hstep, hδ10_nn, hd2_nn]
      -- (M) on e=(2,0) ≰ d=(1,1) (meet b=(1,0)): g_e(θ_e) ≤ 1.1 (h_e - h_b)(θ_e)
      have hge_le : g'' 2 0 (θ'' 2 0) ≤ (11 / 10 : T.carrier) * (h'' 2 0 (θ'' 2 0) - h'' 1 0 (θ'' 2 0)) := by
        have h1 := M'' (iy := 2) (jy := 0) (iz := 1) (jz := 1) (im := 1) (jm := 0)
          (by decide) (by decide) (by decide) (by decide) (by decide) (1 / 10) (by norm_num)
        have hm : ofReal T (1 + 1 / 10) = (11 / 10 : T.carrier) := by
          rw [show (1 + 1 / 10 : ℝ) = 11 / 10 by norm_num, map_div₀, map_ofNat, map_ofNat]
        rw [hm] at h1
        have h2 := Fnn'' (i₁ := 1) (j₁ := 0) (i₂ := 1) (j₂ := 1) (by decide) (by decide) (θ'' 2 0)
        linarith only [h1, h2]
      -- (P1) on e ≤ q: L (θ_e - θ_q)² ≤ (h_q - h_e)(θ_e) + g_e(θ_e) ≤ 2 (h_q - h_b)(θ_e)
      set Fqb_e := h'' 2 1 (θ'' 2 0) - h'' 1 0 (θ'' 2 0)
      have hFqb_e_nn : 0 ≤ Fqb_e := Fnn'' (by decide) (by decide) _
      have hdist_eq_e : L * (θ'' 2 0 - θ'' 2 1) ^ 2 ≤ 2 * Fqb_e := by
        have h1 := P1'' (i₁ := 2) (j₁ := 0) (i₂ := 2) (j₂ := 1) (by decide) (by decide)
        have h2 := Fnn'' (i₁ := 1) (j₁ := 0) (i₂ := 2) (j₂ := 0) (by decide) (by decide) (θ'' 2 0)
        have h3 := Fnn'' (i₁ := 2) (j₁ := 0) (i₂ := 2) (j₂ := 1) (by decide) (by decide) (θ'' 2 0)
        dsimp only [Fqb_e] at *; nlinarith only [h1, hge_le, h2, h3]
      have htr_eq := Tr'' (i₁ := 1) (j₁ := 0) (i₂ := 2) (j₂ := 1) (by decide) (by decide)
        (φ₁ := θ'' 2 0) (φ₂ := θ'' 2 1) (M := Fqb_e) 2 (1 / 40) (by norm_num) (by norm_num) hFqb_e_nn
        (by simpa [map_ofNat] using hdist_eq_e)
      rw [hm40] at htr_eq
      have hFqb_q_11 : h'' 2 1 (θ'' 2 1) - h'' 1 0 (θ'' 2 1) ≤ (11 / 10 : T.carrier) * d2 := by
        have h := hFqb_q_le (1 / 10) (by norm_num)
        have hm : ofReal T (1 + 1 / 10) = (11 / 10 : T.carrier) := by
          rw [show (1 + 1 / 10 : ℝ) = 11 / 10 by norm_num, map_div₀, map_ofNat, map_ofNat]
        rwa [hm] at h
      have hFqb_e_le : Fqb_e ≤ (3 / 2 : T.carrier) * d2 := by
        have h := (abs_le.mp htr_eq).1; dsimp only [Fqb_e] at h ⊢; linarith only [h, hFqb_q_11, hd2_nn]
      have hdist_eq : L * (θ'' 2 0 - θ'' 2 1) ^ 2 ≤ 3 * d2 := by nlinarith only [hdist_eq_e, hFqb_e_le]
      -- Triangle inequality: `L (θ_e - θ_d)² ≤ 2 (L (θ_e - θ_q)² + L (θ_q - θ_d)²) ≤ 14 d2 ≤ 20 d2`!
      have hdist_ed : L * (θ'' 2 0 - θ'' 1 1) ^ 2 ≤ 20 * d2 := by
        have htri : (θ'' 2 0 - θ'' 1 1) ^ 2 ≤ 2 * (θ'' 2 0 - θ'' 2 1) ^ 2 + 2 * (θ'' 1 1 - θ'' 2 1) ^ 2 := by
          nlinarith only [sq_nonneg ((θ'' 2 0 - θ'' 2 1) + (θ'' 1 1 - θ'' 2 1))]
        nlinarith only [htri, hdist_eq, hdist_dq, hL_pos, hd2_nn]
      -- (ii) Scale separation: `d1 = o(d2)`
      have hd1_o_d2 : ∀ δ : ℝ, 0 < δ → d1 ≤ ofReal T δ * d2 := by
        intro δ hδ
        set ε' : ℝ := min (δ / 30) (1 / 30)
        have hε'_pos : 0 < ε' := lt_min (by linarith) (by norm_num)
        have hε'_nn : 0 ≤ ofReal T ε' := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hε'_pos.le
        -- (T) at q=(2,1) for a=(0,1) || e=(2,0): `(h_q - h_e)(θ_q) ≥ (1 - ε') d2`
        have hT_qe := T'' (iy := 0) (jy := 1) (iz := 2) (jz := 0) (iu := 2) (ju := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) ε' hε'_pos
        have hqb_q_hi := hFqb_q_le ε' hε'_pos
        -- `(h_e - h_b)(θ_q) = (h_q - h_b)(θ_q) - (h_q - h_e)(θ_q) ≤ 3 ε' d2`
        have heb_q : h'' 2 0 (θ'' 2 1) - h'' 1 0 (θ'' 2 1) ≤ 3 * ofReal T ε' * d2 := by
          rw [map_add, map_one] at hT_qe hqb_q_hi
          have h1 : d2 ≤ (1 + ofReal T ε') * (h'' 2 1 (θ'' 2 1) - h'' 2 0 (θ'' 2 1)) := hT_qe
          have hqe_nn := Fnn'' (i₁ := 2) (j₁ := 0) (i₂ := 2) (j₂ := 1) (by decide) (by decide) (θ'' 2 1)
          have hqe_lo : (1 - ofReal T ε') * d2 ≤ h'' 2 1 (θ'' 2 1) - h'' 2 0 (θ'' 2 1) := by
            have h1' : (1 - ofReal T ε') * ((1 + ofReal T ε') * (h'' 2 1 (θ'' 2 1) - h'' 2 0 (θ'' 2 1))) ≤
                h'' 2 1 (θ'' 2 1) - h'' 2 0 (θ'' 2 1) := by nlinarith only [hqe_nn, sq_nonneg (ofReal T ε')]
            have hε'_le1 : ofReal T ε' ≤ 1 := by
              have := (ofReal_le_iff T).mpr (le_trans (min_le_right (δ / 30) (1 / 30)) (by norm_num : (1 / 30 : ℝ) ≤ 1))
              rwa [map_one] at this
            nlinarith only [h1, h1', hε'_le1]
          nlinarith only [hqb_q_hi, hqe_lo, hε'_nn, hd2_nn]
        -- Transfer `(h_e - h_b)` from `θ_q` to `θ_e`
        have htr_eb := Tr'' (i₁ := 1) (j₁ := 0) (i₂ := 2) (j₂ := 0) (by decide) (by decide)
          (φ₁ := θ'' 2 1) (φ₂ := θ'' 2 0) (M := d2) 3 ε' (by norm_num) hε'_pos hd2_nn
          (by
            have : (θ'' 2 1 - θ'' 2 0) ^ 2 = (θ'' 2 0 - θ'' 2 1) ^ 2 := by ring
            simpa [map_ofNat, this] using hdist_eq)
        have heb_e : h'' 2 0 (θ'' 2 0) - h'' 1 0 (θ'' 2 0) ≤ 5 * ofReal T ε' * d2 := by
          have h1 := (abs_le.mp htr_eb).2
          have hε'_le1 : ofReal T ε' ≤ 1 / 30 := by
            have := (ofReal_le_iff T).mpr (min_le_right (δ / 30) (1 / 30))
            rwa [map_div₀, map_one, map_ofNat] at this
          have h3ε2 : ofReal T ε' * (3 * ofReal T ε') ≤ ofReal T ε' := by nlinarith only [hε'_nn, hε'_le1]
          have hmul : ofReal T ε' * (h'' 2 0 (θ'' 2 1) - h'' 1 0 (θ'' 2 1) + d2) ≤ 2 * ofReal T ε' * d2 := by
            have h2 := mul_le_mul_of_nonneg_left (show h'' 2 0 (θ'' 2 1) - h'' 1 0 (θ'' 2 1) + d2 ≤ (3 * ofReal T ε' + 1) * d2 by
              nlinarith only [heb_q, hd2_nn]) hε'_nn
            have h3 : ofReal T ε' * ((3 * ofReal T ε' + 1) * d2) = (ofReal T ε' * (3 * ofReal T ε') + ofReal T ε') * d2 := by ring
            rw [h3] at h2; nlinarith only [h2, h3ε2, hd2_nn]
          linarith only [h1, heb_q, hmul]
        -- (M) on e ≰ d (meet b): `(h_d - h_b)(θ_e) ≤ 1.1 (h_e - h_b)(θ_e) ≤ 6 ε' d2`
        have hdb_e : h'' 1 1 (θ'' 2 0) - h'' 1 0 (θ'' 2 0) ≤ 6 * ofReal T ε' * d2 := by
          have h1 := M'' (iy := 2) (jy := 0) (iz := 1) (jz := 1) (im := 1) (jm := 0)
            (by decide) (by decide) (by decide) (by decide) (by decide) (1 / 10) (by norm_num)
          have hm : ofReal T (1 + 1 / 10) = (11 / 10 : T.carrier) := by
            rw [show (1 + 1 / 10 : ℝ) = 11 / 10 by norm_num, map_div₀, map_ofNat, map_ofNat]
          rw [hm] at h1
          have h2 := gnn'' 2 0 (θ'' 2 0)
          nlinarith only [h1, h2, heb_e, hε'_nn, hd2_nn]
        -- Transfer `(h_d - h_b)` from `θ_e` to `θ_d`
        have htr_db := Tr'' (i₁ := 1) (j₁ := 0) (i₂ := 1) (j₂ := 1) (by decide) (by decide)
          (φ₁ := θ'' 2 0) (φ₂ := θ'' 1 1) (M := d2) 20 ε' (by norm_num) hε'_pos hd2_nn
          (by simpa [map_ofNat] using hdist_ed)
        have hdb_d : h'' 1 1 (θ'' 1 1) - h'' 1 0 (θ'' 1 1) ≤ 8 * ofReal T ε' * d2 := by
          have h1 := (abs_le.mp htr_db).2
          have hε'_le1 : ofReal T ε' ≤ 1 / 30 := by
            have := (ofReal_le_iff T).mpr (min_le_right (δ / 30) (1 / 30))
            rwa [map_div₀, map_one, map_ofNat] at this
          have h6ε2 : ofReal T ε' * (6 * ofReal T ε') ≤ ofReal T ε' := by nlinarith only [hε'_nn, hε'_le1]
          have hmul : ofReal T ε' * (h'' 1 1 (θ'' 2 0) - h'' 1 0 (θ'' 2 0) + d2) ≤ 2 * ofReal T ε' * d2 := by
            have h2 := mul_le_mul_of_nonneg_left (show h'' 1 1 (θ'' 2 0) - h'' 1 0 (θ'' 2 0) + d2 ≤ (6 * ofReal T ε' + 1) * d2 by
              nlinarith only [hdb_e, hd2_nn]) hε'_nn
            have h3 : ofReal T ε' * ((6 * ofReal T ε' + 1) * d2) = (ofReal T ε' * (6 * ofReal T ε') + ofReal T ε') * d2 := by ring
            rw [h3] at h2; nlinarith only [h2, h6ε2, hd2_nn]
          linarith only [h1, hdb_e, hmul]
        -- (T) at d for a || b gives `d1 ≤ 1.1 (h_d - h_b)(θ_d) ≤ 10 ε' d2 ≤ δ d2`!
        have hT_ab := T'' (iy := 0) (jy := 1) (iz := 1) (jz := 0) (iu := 1) (ju := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (1 / 10) (by norm_num)
        have hm : ofReal T (1 + 1 / 10) = (11 / 10 : T.carrier) := by
          rw [show (1 + 1 / 10 : ℝ) = 11 / 10 by norm_num, map_div₀, map_ofNat, map_ofNat]
        rw [hm] at hT_ab
        have hε'_leδ : ofReal T ε' ≤ ofReal T δ / 30 := by
          have := (ofReal_le_iff T).mpr (min_le_left (δ / 30) (1 / 30))
          rwa [map_div₀, map_ofNat] at this
        change d1 ≤ _ at hT_ab
        nlinarith only [hT_ab, hdb_d, hε'_leδ, hε'_nn, hd2_nn]
      exact ⟨hdist_ed, hd1_o_d2, hFqa_d_lo, hFqa_d_hi⟩
    -- Apply `h_angle_lock false` (for D2) and `h_angle_lock true` (for D2' -> angle lock on `θ'_c - θ'_d`)!
    obtain ⟨_, hD1_o_D2, hFq_d_lo, _⟩ := h_angle_lock false
    obtain ⟨hdist_cd, _, _, _⟩ := h_angle_lock true
    -- (iii) Forced angle separation: `|θ'_c - θ'_d| ≥ (1 / 20) √(D2 / η)` (or simply `400 * η * (θ'_c - θ'_d)² ≥ D2`!)
    -- Actually, we can compare `5 * η * (θ'_c - θ'_d)²` directly with `D2` using `hlip`!!
    have hsep_cd : (1 / 40 : T.carrier) * D2 ≤ 5 * η * (θ' 0 2 - θ' 1 1) ^ 2 := by
      set Fc := fun φ => h' 0 2 φ - h' 0 1 φ -- h_c - h_a
      set Fq := fun φ => h' 2 1 φ - h' 0 1 φ -- h_q - h_a
      have hD1_tiny : D1 ≤ (1 / 100 : T.carrier) * D2 := by
        have h := hD1_o_D2 (1 / 100) (by norm_num)
        rwa [map_div₀, map_one, map_ofNat] at h
      -- (M) on d=(1,1) ≰ c=(0,2) (meet a=(0,1)): `Fc(θ'_d) ≤ 1.1 D1 ≤ (2 / 100) D2`
      have hFc_d : Fc (θ' 1 1) ≤ (2 / 100 : T.carrier) * D2 := by
        have h1 := M' (iy := 1) (jy := 1) (iz := 0) (jz := 2) (im := 0) (jm := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (1 / 10) (by norm_num)
        have hm : ofReal T (1 + 1 / 10) = (11 / 10 : T.carrier) := by
          rw [show (1 + 1 / 10 : ℝ) = 11 / 10 by norm_num, map_div₀, map_ofNat, map_ofNat]
        rw [hm] at h1
        have h2 := gnn' 1 1 (θ' 1 1)
        dsimp only [Fc, D1] at *; linarith only [h1, h2, hD1_tiny, hD2_pos]
      -- (M) on c=(0,2) ≰ q=(2,1) (meet a=(0,1)): `Fq(θ'_c) ≤ (11 / 10) Fc(θ'_c)`
      have hFq_c : Fq (θ' 0 2) ≤ (11 / 10 : T.carrier) * Fc (θ' 0 2) := by
        have h1 := M' (iy := 0) (jy := 2) (iz := 2) (jz := 1) (im := 0) (jm := 1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (1 / 10) (by norm_num)
        have hm : ofReal T (1 + 1 / 10) = (11 / 10 : T.carrier) := by
          rw [show (1 + 1 / 10 : ℝ) = 11 / 10 by norm_num, map_div₀, map_ofNat, map_ofNat]
        rw [hm] at h1
        have h2 := gnn' 0 2 (θ' 0 2)
        dsimp only [Fq, Fc] at *; linarith only [h1, h2]
      by_cases hcase : Fc (θ' 0 2) ≤ (1 / 4 : T.carrier) * D2
      · -- `Fq(θ'_c) ≤ (11/40) D2` while `Fq(θ'_d) ≥ (9/10) D2`!
        have hFq_c_le : Fq (θ' 0 2) ≤ (3 / 10 : T.carrier) * D2 := by nlinarith only [hFq_c, hcase, hD2_pos]
        have hl := hlip (hp_le (i₁ := 0) (j₁ := 1) (i₂ := 2) (j₂ := 1) (by decide) (by decide)).1
          (hp_le (i₁ := 0) (j₁ := 1) (i₂ := 2) (j₂ := 1) (by decide) (by decide)).2 (θ' 1 1) (θ' 0 2)
        have hs_d : (9 / 10 : T.carrier) * sqrtU T D2 ≤ sqrtU T (Fq (θ' 1 1)) := by
          have hFq_d_lo' : (9 / 10 : T.carrier) * D2 ≤ Fq (θ' 1 1) := hFq_d_lo
          have h1 : ((9 / 10 : T.carrier) * sqrtU T D2) ^ 2 ≤ Fq (θ' 1 1) := by
            rw [mul_pow, sqrtU_sq T hD2_pos.le]; nlinarith only [hFq_d_lo', hD2_pos]
          have hsq := sqrtU_sq T (Fnn' (i₁ := 0) (j₁ := 1) (i₂ := 2) (j₂ := 1) (by decide) (by decide) (θ' 1 1))
          nlinarith only [h1, hsq, sqrtU_nonneg T (Fq (θ' 1 1)), sqrtU_nonneg T D2]
        have hs_c : sqrtU T (Fq (θ' 0 2)) ≤ (6 / 10 : T.carrier) * sqrtU T D2 := by
          have h1 : Fq (θ' 0 2) ≤ ((6 / 10 : T.carrier) * sqrtU T D2) ^ 2 := by
            rw [mul_pow, sqrtU_sq T hD2_pos.le]; nlinarith only [hFq_c_le, hD2_pos]
          have hsq := sqrtU_sq T (Fnn' (i₁ := 0) (j₁ := 1) (i₂ := 2) (j₂ := 1) (by decide) (by decide) (θ' 0 2))
          nlinarith only [h1, hsq, sqrtU_nonneg T (Fq (θ' 0 2)), sqrtU_nonneg T D2]
        have hgap : (3 / 10 : T.carrier) * sqrtU T D2 ≤ sqrtU T (5 * η) * |θ' 0 2 - θ' 1 1| := by
          have := (abs_le.mp hl).1; change -(sqrtU T (5 * η) * |θ' 0 2 - θ' 1 1|) ≤ sqrtU T (Fq (θ' 0 2)) - sqrtU T (Fq (θ' 1 1)) at this
          linarith only [this, hs_d, hs_c]
        have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (sqrtU_nonneg T D2)) hgap 2
        rw [mul_pow, mul_pow, sqrtU_sq T hD2_pos.le, sqrtU_sq T (by linarith only [hη0]), sq_abs] at hsq
        nlinarith only [hsq, hD2_pos]
      · -- `Fc(θ'_c) > (1/4) D2` while `Fc(θ'_d) ≤ (2/100) D2`!
        push Not at hcase
        have hl := hlip (hp_le (i₁ := 0) (j₁ := 1) (i₂ := 0) (j₂ := 2) (by decide) (by decide)).1
          (hp_le (i₁ := 0) (j₁ := 1) (i₂ := 0) (j₂ := 2) (by decide) (by decide)).2 (θ' 1 1) (θ' 0 2)
        have hs_c : (5 / 10 : T.carrier) * sqrtU T D2 ≤ sqrtU T (Fc (θ' 0 2)) := by
          have h1 : ((5 / 10 : T.carrier) * sqrtU T D2) ^ 2 ≤ Fc (θ' 0 2) := by
            rw [mul_pow, sqrtU_sq T hD2_pos.le]; linarith only [hcase]
          have hsq := sqrtU_sq T (Fnn' (i₁ := 0) (j₁ := 1) (i₂ := 0) (j₂ := 2) (by decide) (by decide) (θ' 0 2))
          nlinarith only [h1, hsq, sqrtU_nonneg T (Fc (θ' 0 2)), sqrtU_nonneg T D2]
        have hs_d : sqrtU T (Fc (θ' 1 1)) ≤ (2 / 10 : T.carrier) * sqrtU T D2 := by
          have h1 : Fc (θ' 1 1) ≤ ((2 / 10 : T.carrier) * sqrtU T D2) ^ 2 := by
            rw [mul_pow, sqrtU_sq T hD2_pos.le]; nlinarith only [hFc_d, hD2_pos]
          have hsq := sqrtU_sq T (Fnn' (i₁ := 0) (j₁ := 1) (i₂ := 0) (j₂ := 2) (by decide) (by decide) (θ' 1 1))
          nlinarith only [h1, hsq, sqrtU_nonneg T (Fc (θ' 1 1)), sqrtU_nonneg T D2]
        have hgap : (3 / 10 : T.carrier) * sqrtU T D2 ≤ sqrtU T (5 * η) * |θ' 0 2 - θ' 1 1| := by
          have := (abs_le.mp hl).2; change sqrtU T (Fc (θ' 0 2)) - sqrtU T (Fc (θ' 1 1)) ≤ _ at this
          linarith only [this, hs_d, hs_c]
        have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (sqrtU_nonneg T D2)) hgap 2
        rw [mul_pow, mul_pow, sqrtU_sq T hD2_pos.le, sqrtU_sq T (by linarith only [hη0]), sq_abs] at hsq
        nlinarith only [hsq, hD2_pos]
    -- Combine `hsep_cd` with `hdist_cd` (`L (θ'_c - θ'_d)² ≤ 20 D2'`) and `η ≪ L`!
    have hη_tiny := isLittleO_lt_mul_of_pos hη_o_L hη0 hL_pos (by norm_num : (0 : ℝ) < 1 / 10000)
    rw [map_div₀, map_one, map_ofNat] at hη_tiny
    have hD2_le : D2 ≤ (1 / 2 : T.carrier) * D2' := by
      have h1 : 5 * η * (θ' 0 2 - θ' 1 1) ^ 2 ≤ (5 / 10000 : T.carrier) * (L * (θ' 0 2 - θ' 1 1) ^ 2) := by
        nlinarith only [hη_tiny, sq_nonneg (θ' 0 2 - θ' 1 1)]
      have h2 : L * (θ' 0 2 - θ' 1 1) ^ 2 ≤ 20 * D2' := hdist_cd
      linarith only [hsep_cd, h1, h2, hD2'_pos]
    exact ⟨hD2_pos, hD2'_pos, hD2_le⟩
  obtain ⟨h1_pos, h2_pos, h12⟩ := hD2_lt false
  obtain ⟨_, _, h21⟩ := hD2_lt true
  -- Notice `hD2_lt true` swaps `D2` and `D2'`!
  simp only [Bool.false_eq_true, ↓reduceIte] at h1_pos h2_pos h12 h21
  linarith only [h1_pos, h2_pos, h12, h21]

/-! ### Part 2: Standard `SO^+(2,1)` Antipodal Map + Full Lemma 4.5 (`lem_4_5_seven_vertex`) -/

/-- Exact north/south support-gap preservation under `boostShapeEllipseU` for any `F ⊆ B²_T`. -/
lemma boostShapeEllipseU_np_sp_gap : (T : UltraTree) → ∀ (F : ShapeEllipseU T) (ρ : T.carrier)
    (hFB : F.toSet ⊆ unitDisk2DU T) (hρ : 0 < ρ),
    let F' := boostShapeEllipseU F ρ hFB hρ
    let M := max ρ ρ⁻¹
    (1 / M ^ 2) * (1 - F.supportFn (0, 1)) ≤ 1 - F'.supportFn (0, 1) ∧
    (1 / M ^ 2) * (1 - F.supportFn (0, -1)) ≤ 1 - F'.supportFn (0, -1)
  | .real, F, ρ, hFB, hρ => by
      let ρR : ℝ := ρ
      have hρR : 0 < ρR := hρ
      have hFB' : F.toRealEllipse.toSet ⊆ unitDisk2D := hFB
      set F' := boostShapeEllipseU F ρ hFB hρ
      set α : ℝ := (ρR⁻¹ + ρR) / 2
      set β : ℝ := (ρR⁻¹ - ρR) / 2
      set M : ℝ := max ρR ρR⁻¹
      have hM_ge1 : 1 ≤ M := by
        rcases le_total 1 ρR with h1 | h1
        · exact le_trans h1 (le_max_left _ _)
        · exact le_trans ((one_le_inv₀ hρR).mpr h1) (le_max_right _ _)
      have hM_pos : 0 < M := by linarith
      have hαpβ : α + β = ρR⁻¹ := by dsimp only [α, β]; ring
      have hαmβ : α - β = ρR := by dsimp only [α, β]; ring
      have hset : F'.toRealEllipse.toSet = boostPoint ρR '' F.toRealEllipse.toSet :=
        EllipseOrders.Proofs.DualQuartic.boostShapeEllipse_toSet F.toRealEllipse ρR hFB' hρR
      have hden_le : ∀ y : ℝ, -1 ≤ y → y ≤ 1 → 0 < α - β * y ∧ α - β * y ≤ M := fun y hlo hhi => by
        have hid : α - β * y = (ρR⁻¹ * (1 - y) + ρR * (1 + y)) / 2 := by dsimp only [α, β]; ring
        have hρinv : 0 < ρR⁻¹ := inv_pos.mpr hρR
        constructor
        · rw [hid]
          by_cases hy : y = 1
          · rw [hy]; nlinarith only [hρR]
          · have h1my : 0 < 1 - y := lt_of_le_of_ne (by linarith) (by intro h; apply hy; linarith)
            have ht1 : 0 < ρR⁻¹ * (1 - y) := mul_pos hρinv h1my
            have ht2 : 0 ≤ ρR * (1 + y) := mul_nonneg hρR.le (by linarith)
            linarith
        · rw [hid]
          have h1 : ρR⁻¹ ≤ M := le_max_right _ _
          have h2 : ρR ≤ M := le_max_left _ _
          nlinarith
      suffices hgoal : (1 / M ^ 2) * (1 - F.toRealEllipse.supportFn (0, 1)) ≤ 1 - F'.toRealEllipse.supportFn (0, 1) ∧
        (1 / M ^ 2) * (1 - F.toRealEllipse.supportFn (0, -1)) ≤ 1 - F'.toRealEllipse.supportFn (0, -1) by
        exact hgoal
      constructor
      · obtain ⟨p', hp', hdot'⟩ := F'.toRealEllipse.exists_support_point (u := (0, 1)) (by norm_num)
        rw [hset] at hp'
        rcases hp' with ⟨p, hp, rfl⟩
        have hp_disk : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hFB' hp
        have hp2_b : -1 ≤ p.2 ∧ p.2 ≤ 1 := by
          constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg (p.2 + 1), sq_nonneg (p.2 - 1)]
        have hden := hden_le p.2 hp2_b.1 hp2_b.2
        have hp2_le : p.2 ≤ F.toRealEllipse.supportFn (0, 1) := by
          have := F.toRealEllipse.dot_le_supportFn hp (0, 1); linarith
        have hsup_eq : F'.toRealEllipse.supportFn (0, 1) = (α * p.2 - β) / (α - β * p.2) := by
          rw [← hdot']; simp [boostPoint, α, β]
        have hgap : 1 - F'.toRealEllipse.supportFn (0, 1) = (α + β) * (1 - p.2) / (α - β * p.2) := by
          have hdne : α - β * p.2 ≠ 0 := hden.1.ne'
          rw [hsup_eq, one_sub_div hdne]; congr 1; ring
        rw [hgap, hαpβ]
        have h1mp : 1 - F.toRealEllipse.supportFn (0, 1) ≤ 1 - p.2 := by linarith
        have h1mp_nn : 0 ≤ 1 - F.toRealEllipse.supportFn (0, 1) := by
          have hsub := (ShapeEllipse.subset_iff_supportFn_le F.toRealEllipse unitDiskEllipse).mp (by rwa [unitDiskEllipse_toSet]) (0, 1)
          have hu1 : unitDiskEllipse.supportFn (0, 1) = 1 := by simp [unitDiskEllipse, ShapeEllipse.supportFn, ShapeEllipse.halfWidth]
          linarith
        have hρinv_ge : 1 / M ≤ ρR⁻¹ := by
          rw [div_le_iff₀ hM_pos]
          have : ρR ≤ M := le_max_left _ _
          calc (1 : ℝ) = ρR * ρR⁻¹ := (mul_inv_cancel₀ hρR.ne').symm
            _ ≤ M * ρR⁻¹ := mul_le_mul_of_nonneg_right this (inv_pos.mpr hρR).le
            _ = ρR⁻¹ * M := mul_comm _ _
        have hstep : (1 / M ^ 2) * (1 - F.toRealEllipse.supportFn (0, 1)) ≤ ρR⁻¹ * (1 - p.2) / M := by
          rw [le_div_iff₀ hM_pos]
          have h1 : (1 / M ^ 2) * (1 - F.toRealEllipse.supportFn (0, 1)) * M = (1 / M) * (1 - F.toRealEllipse.supportFn (0, 1)) := by
            field_simp [hM_pos.ne']
          rw [h1]
          exact mul_le_mul hρinv_ge h1mp h1mp_nn (inv_pos.mpr hρR).le
        exact le_trans hstep (div_le_div_of_nonneg_left (mul_nonneg (inv_pos.mpr hρR).le (by linarith)) hden.1 hden.2)
      · obtain ⟨p', hp', hdot'⟩ := F'.toRealEllipse.exists_support_point (u := (0, -1)) (by norm_num)
        rw [hset] at hp'
        rcases hp' with ⟨p, hp, rfl⟩
        have hp_disk : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hFB' hp
        have hp2_b : -1 ≤ p.2 ∧ p.2 ≤ 1 := by
          constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg (p.2 + 1), sq_nonneg (p.2 - 1)]
        have hden := hden_le p.2 hp2_b.1 hp2_b.2
        have hp2_le : -p.2 ≤ F.toRealEllipse.supportFn (0, -1) := by
          have := F.toRealEllipse.dot_le_supportFn hp (0, -1); linarith
        have hsup_eq : F'.toRealEllipse.supportFn (0, -1) = -((α * p.2 - β) / (α - β * p.2)) := by
          rw [← hdot']; simp [boostPoint, α, β]
        have hgap : 1 - F'.toRealEllipse.supportFn (0, -1) = (α - β) * (1 + p.2) / (α - β * p.2) := by
          have hdne : α - β * p.2 ≠ 0 := hden.1.ne'
          rw [hsup_eq, sub_neg_eq_add, one_add_div hdne]; congr 1; ring
        rw [hgap, hαmβ]
        have h1pp : 1 - F.toRealEllipse.supportFn (0, -1) ≤ 1 + p.2 := by linarith
        have h1pp_nn : 0 ≤ 1 - F.toRealEllipse.supportFn (0, -1) := by
          have hsub := (ShapeEllipse.subset_iff_supportFn_le F.toRealEllipse unitDiskEllipse).mp (by rwa [unitDiskEllipse_toSet]) (0, -1)
          have hu1 : unitDiskEllipse.supportFn (0, -1) = 1 := by simp [unitDiskEllipse, ShapeEllipse.supportFn, ShapeEllipse.halfWidth]
          linarith
        have hρ_ge : 1 / M ≤ ρR := by
          rw [div_le_iff₀ hM_pos]
          have : ρR⁻¹ ≤ M := le_max_right _ _
          calc (1 : ℝ) = ρR * ρR⁻¹ := (mul_inv_cancel₀ hρR.ne').symm
            _ ≤ ρR * M := mul_le_mul_of_nonneg_left this hρR.le
        have hstep : (1 / M ^ 2) * (1 - F.toRealEllipse.supportFn (0, -1)) ≤ ρR * (1 + p.2) / M := by
          rw [le_div_iff₀ hM_pos]
          have h1 : (1 / M ^ 2) * (1 - F.toRealEllipse.supportFn (0, -1)) * M = (1 / M) * (1 - F.toRealEllipse.supportFn (0, -1)) := by
            field_simp [hM_pos.ne']
          rw [h1]
          exact mul_le_mul hρ_ge h1pp h1pp_nn hρR.le
        exact le_trans hstep (div_le_div_of_nonneg_left (mul_nonneg hρR.le (by linarith)) hden.1 hden.2)
  | .ultra F U, e, ρ, heB, hρ => by
      obtain ⟨s, rfl⟩ := exists_mkEllipseU e
      obtain ⟨fρ, rfl⟩ := exists_mkU ρ
      obtain ⟨s', hs', hev⟩ := boostShapeEllipseU_eq_mkEllipseU s fρ heB hρ
      dsimp only
      rw [hs']
      have hmax_mk : max (mkU (U := U) fρ) (mkU (U := U) fρ)⁻¹ = mkU (fun n => max (fρ n) (fρ n)⁻¹) := by
        rw [mkU_inv]
        rcases le_total (mkU (U := U) fρ) (mkU (U := U) fun n => (fρ n)⁻¹) with hle | hle
        · have heq : max (mkU (U := U) fρ) (mkU (U := U) fun n => (fρ n)⁻¹) = mkU (fun n => (fρ n)⁻¹) := max_eq_right hle
          rw [heq, mkU_eq_iff]
          rw [mkU_le_iff] at hle
          exact hle.mono fun n hn => (max_eq_right hn).symm
        · have heq : max (mkU (U := U) fρ) (mkU (U := U) fun n => (fρ n)⁻¹) = mkU fρ := max_eq_left hle
          rw [heq, mkU_eq_iff]
          rw [mkU_le_iff] at hle
          exact hle.mono fun n hn => (max_eq_left hn).symm
      rw [hmax_mk]
      simp only [supportFn_mkEllipseU, mkU_zero, mkU_one, mkU_neg, mkU_pow, mkU_div, mkU_sub, mkU_mul, mkU_le_iff]
      exact ⟨hev.mono fun n ⟨h1, h2, h3⟩ => by rw [h3]; exact (boostShapeEllipseU_np_sp_gap (F n) (s n) (fρ n) h1 h2).1,
             hev.mono fun n ⟨h1, h2, h3⟩ => by rw [h3]; exact (boostShapeEllipseU_np_sp_gap (F n) (s n) (fρ n) h1 h2).2⟩

set_option maxHeartbeats 800000 in
/-- Exact `nearDisk` preservation under `boostShapeEllipseU` for any `ρ > 0` (`1 - h_{g_ρ(e)}(u) ≤ 4 (max ρ ρ⁻¹)² η`). -/
lemma boostShapeEllipseU_nearDisk : (T : UltraTree) → ∀ (e : ShapeEllipseU T) (ρ η : T.carrier)
    (heB : e.toSet ⊆ unitDisk2DU T) (hρ : 0 < ρ) (hη0 : 0 ≤ η) (hη : η ≤ (1 / 2 : T.carrier))
    (hn : e.nearDisk η),
    (boostShapeEllipseU e ρ heB hρ).nearDisk (4 * (max ρ ρ⁻¹) ^ 2 * η)
  | .real, e, ρ, η, heB, hρ, hη0, hη, hn => by
      let ρR : ℝ := ρ; let ηR : ℝ := η
      have hρR : 0 < ρR := hρ; have hη0R : 0 ≤ ηR := hη0; have hηR : ηR ≤ 1 / 2 := hη
      have heB' : e.toRealEllipse.toSet ⊆ unitDisk2D := heB
      set e' := boostShapeEllipseU e ρ heB hρ
      set M : ℝ := max ρR ρR⁻¹
      have hM_ge1 : 1 ≤ M := by
        rcases le_total 1 ρR with h1 | h1
        · exact le_trans h1 (le_max_left _ _)
        · exact le_trans ((one_le_inv₀ hρR).mpr h1) (le_max_right _ _)
      have hM_pos : 0 < M := by linarith
      have hset : e'.toRealEllipse.toSet = boostPoint ρR '' e.toRealEllipse.toSet :=
        EllipseOrders.Proofs.DualQuartic.boostShapeEllipse_toSet e.toRealEllipse ρR heB' hρR
      have he'B : e'.toRealEllipse.toSet ⊆ unitDisk2D := boostShapeEllipseU_subset_unitDisk .real e ρ heB hρ
      intro θ
      let θR : ℝ := θ
      set u : ℝ × ℝ := (Real.cos θR, Real.sin θR)
      have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq θR
      have hle1 : e'.toRealEllipse.supportFn u ≤ 1 := by
        have h := (ShapeEllipse.subset_iff_supportFn_le e'.toRealEllipse unitDiskEllipse).mp (by rwa [unitDiskEllipse_toSet]) u
        have hu1 : unitDiskEllipse.supportFn u = 1 := by
          simp only [unitDiskEllipse, ShapeEllipse.supportFn, ShapeEllipse.halfWidth]
          have : 1 * u.1 ^ 2 + 2 * 0 * u.1 * u.2 + 1 * u.2 ^ 2 = 1 := by linarith
          rw [this]; norm_num
        linarith
      -- Preimage unit vector `v := boostPoint ρR⁻¹ u` on `S¹`
      set α : ℝ := (ρR⁻¹ + ρR) / 2
      set β : ℝ := (ρR⁻¹ - ρR) / 2
      have hab : α ^ 2 - β ^ 2 = 1 := by dsimp only [α, β]; field_simp [hρR.ne']; ring
      have hu2_b : -1 ≤ u.2 ∧ u.2 ≤ 1 := by
        constructor <;> nlinarith [hu, sq_nonneg u.1, sq_nonneg (u.2 + 1), sq_nonneg (u.2 - 1)]
      have hden_u_pos : 0 < α + β * u.2 := by
        have hid : α + β * u.2 = (ρR⁻¹ * (1 + u.2) + ρR * (1 - u.2)) / 2 := by dsimp only [α, β]; ring
        have hρinv : 0 < ρR⁻¹ := inv_pos.mpr hρR
        rw [hid]
        by_cases h : u.2 = -1
        · rw [h]; nlinarith only [hρR]
        · have h1pu : 0 < 1 + u.2 := lt_of_le_of_ne (by linarith) (by intro hh; apply h; linarith)
          have ht1 : 0 < ρR⁻¹ * (1 + u.2) := mul_pos hρinv h1pu
          have ht2 : 0 ≤ ρR * (1 - u.2) := mul_nonneg hρR.le (by linarith)
          linarith
      set v : ℝ × ℝ := (u.1 / (α + β * u.2), (α * u.2 + β) / (α + β * u.2))
      have hv_unit : v.1 ^ 2 + v.2 ^ 2 = 1 := by
        dsimp only [v]; field_simp [hden_u_pos.ne']
        nlinarith [hu, hab]
      have hv2_b : -1 ≤ v.2 ∧ v.2 ≤ 1 := by
        constructor <;> nlinarith [hv_unit, sq_nonneg v.1, sq_nonneg (v.2 + 1), sq_nonneg (v.2 - 1)]
      -- Point `p := ((1 - ηR) v.1, (1 - ηR) v.2) ∈ e.toRealEllipse.toSet` because `B(0, 1 - ηR) ⊆ e`
      have hp_mem : ((1 - ηR) * v.1, (1 - ηR) * v.2) ∈ e.toRealEllipse.toSet := by
        set r : ℝ := 1 - ηR
        have hr_pos : 0 < r := by dsimp only [r]; linarith only [hηR]
        let D : ShapeEllipse := {
          cx := 0, cy := 0, s11 := r ^ 2, s12 := 0, s22 := r ^ 2,
          hs11 := sq_pos_of_pos hr_pos, hdet := by have := pow_pos hr_pos 4; nlinarith }
        have hDe : D.toSet ⊆ e.toRealEllipse.toSet := by
          rw [ShapeEllipse.subset_iff_supportFn_le]
          intro w
          by_cases hw0 : w.1 ^ 2 + w.2 ^ 2 = 0
          · have hw1 : w.1 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
            have hw2 : w.2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
            have hwe : w = (0, 0) := Prod.ext hw1 hw2
            rw [hwe]; simp [ShapeEllipse.supportFn, ShapeEllipse.halfWidth]
          · have hw_pos : 0 < w.1 ^ 2 + w.2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hw0)
            set rn := Real.sqrt (w.1 ^ 2 + w.2 ^ 2)
            have hrn_pos : 0 < rn := Real.sqrt_pos.mpr hw_pos
            have hrn_sq : rn ^ 2 = w.1 ^ 2 + w.2 ^ 2 := Real.sq_sqrt hw_pos.le
            have hwu : (w.1 / rn) ^ 2 + (w.2 / rn) ^ 2 = 1 := by field_simp [hrn_pos.ne']; linarith
            obtain ⟨tR, hct, hst⟩ := exists_cos_sin_of_sq_add_sq_eq_one (u := (w.1 / rn, w.2 / rn)) hwu
            have hD_val : D.supportFn (w.1 / rn, w.2 / rn) = r := by
              simp only [D, ShapeEllipse.supportFn, ShapeEllipse.halfWidth]
              have h1 : r ^ 2 * (w.1 / rn) ^ 2 + 2 * 0 * (w.1 / rn) * (w.2 / rn) + r ^ 2 * (w.2 / rn) ^ 2 = r ^ 2 := by
                linear_combination r ^ 2 * hwu
              rw [h1, Real.sqrt_sq hr_pos.le]; ring
            have hnt := (abs_le.mp (hn tR)).1
            change -ηR ≤ e.toRealEllipse.supportFn (Real.cos tR, Real.sin tR) - 1 at hnt
            rw [hct, hst] at hnt
            have hunit_le : D.supportFn (w.1 / rn, w.2 / rn) ≤ e.toRealEllipse.supportFn (w.1 / rn, w.2 / rn) := by
              rw [hD_val]; dsimp only [r]; linarith
            have hhom : ∀ E' : ShapeEllipse, E'.supportFn w = rn * E'.supportFn (w.1 / rn, w.2 / rn) := fun E' => by
              simp only [ShapeEllipse.supportFn, ShapeEllipse.halfWidth]
              have hq : E'.s11 * w.1 ^ 2 + 2 * E'.s12 * w.1 * w.2 + E'.s22 * w.2 ^ 2 =
                  rn ^ 2 * (E'.s11 * (w.1 / rn) ^ 2 + 2 * E'.s12 * (w.1 / rn) * (w.2 / rn) + E'.s22 * (w.2 / rn) ^ 2) := by
                field_simp [hrn_pos.ne']
              rw [hq, Real.sqrt_mul (sq_nonneg rn), Real.sqrt_sq hrn_pos.le]; field_simp [hrn_pos.ne']
            rw [hhom D, hhom e.toRealEllipse]
            exact mul_le_mul_of_nonneg_left hunit_le hrn_pos.le
        have hpD : (r * v.1, r * v.2) ∈ D.toSet := by
          simp only [D, ShapeEllipse.toSet, ellipseSet, ShapeEllipse.det, Set.mem_setOf_eq]
          have hden : r ^ 2 * r ^ 2 - 0 ^ 2 = r ^ 4 := by ring
          rw [hden]
          have hnum : r ^ 2 / r ^ 4 * (r * v.1 - 0) ^ 2 + 2 * (-0 / r ^ 4) * (r * v.1 - 0) * (r * v.2 - 0) +
              r ^ 2 / r ^ 4 * (r * v.2 - 0) ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by field_simp [hr_pos.ne']; ring
          rw [hnum, hv_unit]
        exact hDe hpD
      set q : ℝ × ℝ := boostPoint ρR ((1 - ηR) * v.1, (1 - ηR) * v.2)
      have hq_mem : q ∈ e'.toRealEllipse.toSet := by rw [hset]; exact ⟨_, hp_mem, rfl⟩
      have hdot_le : u.1 * q.1 + u.2 * q.2 ≤ e'.toRealEllipse.supportFn u :=
        e'.toRealEllipse.dot_le_supportFn hq_mem u
      have hD1_ge : 1 / M ≤ α - β * v.2 := by
        have hid : α - β * v.2 = (ρR⁻¹ * (1 - v.2) + ρR * (1 + v.2)) / 2 := by dsimp only [α, β]; ring
        have h1 : 1 / M ≤ ρR := by
          rw [div_le_iff₀ hM_pos]; calc (1 : ℝ) = ρR * ρR⁻¹ := (mul_inv_cancel₀ hρR.ne').symm
            _ ≤ ρR * M := mul_le_mul_of_nonneg_left (le_max_right _ _) hρR.le
        have h2 : 1 / M ≤ ρR⁻¹ := by
          rw [div_le_iff₀ hM_pos]; calc (1 : ℝ) = ρR * ρR⁻¹ := (mul_inv_cancel₀ hρR.ne').symm
            _ ≤ M * ρR⁻¹ := mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_pos.mpr hρR).le
            _ = ρR⁻¹ * M := mul_comm _ _
        rw [hid]; nlinarith only [hv2_b.1, hv2_b.2, h1, h2]
      have hD2_ge : 1 / (2 * M) ≤ α - β * ((1 - ηR) * v.2) := by
        have h1 : -1 ≤ (1 - ηR) * v.2 ∧ (1 - ηR) * v.2 ≤ 1 := by
          have h1m : 0 ≤ 1 - ηR ∧ 1 - ηR ≤ 1 := ⟨by linarith only [hηR], by linarith only [hη0R]⟩
          constructor <;> nlinarith only [hv2_b.1, hv2_b.2, h1m.1, h1m.2]
        have hid : α - β * ((1 - ηR) * v.2) = (ρR⁻¹ * (1 - (1 - ηR) * v.2) + ρR * (1 + (1 - ηR) * v.2)) / 2 := by
          dsimp only [α, β]; ring
        have h1' : 1 / M ≤ ρR := by
          rw [div_le_iff₀ hM_pos]; calc (1 : ℝ) = ρR * ρR⁻¹ := (mul_inv_cancel₀ hρR.ne').symm
            _ ≤ ρR * M := mul_le_mul_of_nonneg_left (le_max_right _ _) hρR.le
        have h2' : 1 / M ≤ ρR⁻¹ := by
          rw [div_le_iff₀ hM_pos]; calc (1 : ℝ) = ρR * ρR⁻¹ := (mul_inv_cancel₀ hρR.ne').symm
            _ ≤ M * ρR⁻¹ := mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_pos.mpr hρR).le
            _ = ρR⁻¹ * M := mul_comm _ _
        have hge : 1 / M ≤ (ρR⁻¹ * (1 - (1 - ηR) * v.2) + ρR * (1 + (1 - ηR) * v.2)) / 2 := by
          nlinarith only [h1.1, h1.2, h1', h2']
        have hhalf : 1 / (2 * M) ≤ 1 / M := by
          rw [div_le_div_iff₀ (by positivity) hM_pos]; linarith
        rw [hid]; linarith
      have hD1_pos : 0 < α - β * v.2 := lt_of_lt_of_le (by positivity) hD1_ge
      have hD2_pos : 0 < α - β * ((1 - ηR) * v.2) := lt_of_lt_of_le (by positivity) hD2_ge
      have hu_eq_v : u.1 = v.1 / (α - β * v.2) ∧ u.2 = (α * v.2 - β) / (α - β * v.2) := by
        have halg : ∀ (a b y : ℝ), a ^ 2 - b ^ 2 = 1 → a + b * y ≠ 0 →
            a - b * ((a * y + b) / (a + b * y)) = 1 / (a + b * y) ∧
            a * ((a * y + b) / (a + b * y)) - b = y / (a + b * y) := fun a b y h1 h2 => by
          constructor
          · rw [eq_div_iff h2, sub_mul, mul_div_assoc', div_mul_cancel₀ _ h2]; linear_combination h1
          · rw [eq_div_iff h2, sub_mul, mul_div_assoc', div_mul_cancel₀ _ h2]; linear_combination y * h1
        obtain ⟨hden_eq, hnum_eq⟩ := halg α β u.2 hab hden_u_pos.ne'
        have hv1 : v.1 = u.1 / (α + β * u.2) := rfl
        have hv2 : v.2 = (α * u.2 + β) / (α + β * u.2) := rfl
        rw [hv1, hv2, hden_eq, hnum_eq]
        exact ⟨by rw [div_div_eq_mul_div, div_mul_cancel₀ _ hden_u_pos.ne', div_one],
               by rw [div_div_eq_mul_div, div_mul_cancel₀ _ hden_u_pos.ne', div_one]⟩
      have h1m_dot : 1 - (u.1 * q.1 + u.2 * q.2) = ηR / ((α - β * v.2) * (α - β * ((1 - ηR) * v.2))) := by
        have hq1 : q.1 = ((1 - ηR) * v.1) / (α - β * ((1 - ηR) * v.2)) := rfl
        have hq2 : q.2 = (α * ((1 - ηR) * v.2) - β) / (α - β * ((1 - ηR) * v.2)) := rfl
        rw [hu_eq_v.1, hu_eq_v.2, hq1, hq2]
        have halg : ∀ (a b x y t : ℝ), a ^ 2 - b ^ 2 = 1 → x ^ 2 + y ^ 2 = 1 →
            a - b * y ≠ 0 → a - b * ((1 - t) * y) ≠ 0 →
            1 - (x / (a - b * y) * (((1 - t) * x) / (a - b * ((1 - t) * y))) +
                 (a * y - b) / (a - b * y) * ((a * ((1 - t) * y) - b) / (a - b * ((1 - t) * y)))) =
              t / ((a - b * y) * (a - b * ((1 - t) * y))) := fun a b x y t h1 h2 hd1 hd2 => by
          rw [div_mul_div_comm, div_mul_div_comm, ← add_div, one_sub_div (mul_ne_zero hd1 hd2)]
          congr 1
          linear_combination (1 - (1 - t) * y ^ 2) * h1 - (1 - t) * h2
        exact halg α β v.1 v.2 ηR hab hv_unit hD1_pos.ne' hD2_pos.ne'
      have hgap_le : 1 - (u.1 * q.1 + u.2 * q.2) ≤ 4 * M ^ 2 * ηR := by
        rw [h1m_dot, div_le_iff₀ (mul_pos hD1_pos hD2_pos)]
        have hprod : 1 / (2 * M ^ 2) ≤ (α - β * v.2) * (α - β * ((1 - ηR) * v.2)) := by
          have := mul_le_mul hD1_ge hD2_ge (by positivity) (by positivity)
          have hl : 1 / M * (1 / (2 * M)) = 1 / (2 * M ^ 2) := by field_simp [hM_pos.ne']
          linarith only [this, hl]
        have hmul : 4 * M ^ 2 * (1 / (2 * M ^ 2)) = 2 := by field_simp [hM_pos.ne']; ring
        have hstep : 2 * ηR ≤ 4 * M ^ 2 * ηR * ((α - β * v.2) * (α - β * ((1 - ηR) * v.2))) := by
          have h1 := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 4 * M ^ 2 * ηR by positivity)
          have h2 : 4 * M ^ 2 * ηR * (1 / (2 * M ^ 2)) = 2 * ηR := by
            calc 4 * M ^ 2 * ηR * (1 / (2 * M ^ 2)) = (4 * M ^ 2 * (1 / (2 * M ^ 2))) * ηR := by ring
              _ = 2 * ηR := by rw [hmul]
          linarith only [h1, h2]
        linarith only [hstep, hη0R]
      suffices hgoal : |e'.toRealEllipse.supportFn u - 1| ≤ 4 * M ^ 2 * ηR by exact hgoal
      rw [abs_le]; constructor <;> nlinarith only [hle1, hdot_le, hgap_le, hM_pos, hη0R]
  | .ultra F U, e, ρ, η, heB, hρ, hη0, hη, hn => by
      obtain ⟨s, rfl⟩ := exists_mkEllipseU e
      obtain ⟨fρ, rfl⟩ := exists_mkU ρ
      obtain ⟨fη, rfl⟩ := exists_mkU η
      obtain ⟨s', hs', hev⟩ := boostShapeEllipseU_eq_mkEllipseU s fρ heB hρ
      have hη0' : ∀ᶠ n in (U : Filter ℕ), 0 ≤ fη n := by simpa only [mkU_zero, mkU_le_iff] using hη0
      have hη' : ∀ᶠ n in (U : Filter ℕ), fη n ≤ (1 / 2 : (F n).carrier) := by
        simpa only [mkU_one, mkU_ofNat, mkU_div, mkU_le_iff] using hη
      rw [nearDisk_mkEllipseU_iff] at hn
      rw [hs']
      have hmax_mk : 4 * max (mkU (U := U) fρ) (mkU (U := U) fρ)⁻¹ ^ 2 * mkU (U := U) fη =
          mkU (fun n => 4 * max (fρ n) (fρ n)⁻¹ ^ 2 * fη n) := by
        have hm : max (mkU (U := U) fρ) (mkU (U := U) fρ)⁻¹ = mkU (fun n => max (fρ n) (fρ n)⁻¹) := by
          rw [mkU_inv]
          rcases le_total (mkU (U := U) fρ) (mkU (U := U) fun n => (fρ n)⁻¹) with hle | hle
          · have heq : max (mkU (U := U) fρ) (mkU (U := U) fun n => (fρ n)⁻¹) = mkU (fun n => (fρ n)⁻¹) := max_eq_right hle
            rw [heq, mkU_eq_iff]; rw [mkU_le_iff] at hle; exact hle.mono fun n hn => (max_eq_right hn).symm
          · have heq : max (mkU (U := U) fρ) (mkU (U := U) fun n => (fρ n)⁻¹) = mkU fρ := max_eq_left hle
            rw [heq, mkU_eq_iff]; rw [mkU_le_iff] at hle; exact hle.mono fun n hn => (max_eq_left hn).symm
        rw [hm]; simp only [mkU_ofNat, mkU_pow, mkU_mul]
      rw [hmax_mk, nearDisk_mkEllipseU_iff]
      exact (hev.and (hη0'.and (hη'.and hn))).mono fun n ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ => by
        rw [h3]; exact boostShapeEllipseU_nearDisk (F n) (s n) (fρ n) (fη n) h1 h2 h4 h5 h6

/-- Helper: if `cos θ = c, sin θ = s` (`c, s` in `T.carrier`) and `c - 1` & `s` are infinitesimal,
then there is an infinitesimal `φ` with `cosU T φ = c` and `sinU T φ = s`. -/
lemma exists_infinitesimal_angle_of_near_one {T : UltraTree} {c s : T.carrier}
    (hcs : c ^ 2 + s ^ 2 = 1) (hc : IsInfinitesimal (c - 1)) (hs : IsInfinitesimal s) :
    ∃ φ : T.carrier, IsInfinitesimal φ ∧ cosU T φ = c ∧ sinU T φ = s := by
  obtain ⟨φ, hlo, hhi, hcos, hsin⟩ := exists_cosU_sinU_Icc T (c, s) hcs
  refine ⟨φ, ?_, hcos, hsin⟩
  -- Over `[-π, π]`, if `cos φ ≥ 1/2` then `|φ| ≤ 2 |sin φ|`!
  have h_le : ∀ (T' : UltraTree) (α : T'.carrier), -piU T' ≤ α → α ≤ piU T' →
      (1 / 2 : T'.carrier) ≤ cosU T' α → |α| ≤ 2 * |sinU T' α| := by
    intro T'
    induction T' with
    | real =>
      intro α h1 h2 hc2
      let x : ℝ := α
      change -Real.pi ≤ x at h1
      change x ≤ Real.pi at h2
      change (1 / 2 : ℝ) ≤ Real.cos x at hc2
      change |x| ≤ 2 * |Real.sin x|
      have habs : |x| ≤ Real.pi / 2 := by
        by_contra hgt; push Not at hgt
        have hcos_neg : Real.cos x < 0 := by
          rcases le_total 0 x with hx | hx
          · rw [abs_of_nonneg hx] at hgt
            exact Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [Real.pi_pos])
          · rw [abs_of_nonpos hx] at hgt
            rw [← Real.cos_neg]
            exact Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [Real.pi_pos])
        linarith
      have hmul := Real.mul_le_sin (abs_nonneg x) habs
      have h2pi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
        have := Real.pi_lt_four
        rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
      have hEq : Real.sin |x| = |Real.sin x| := by
        rcases le_total 0 x with hx | hx
        · rw [abs_of_nonneg hx, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [abs_of_nonneg hx]))]
        · rw [abs_of_nonpos hx, Real.sin_neg, ← abs_neg (Real.sin x),
            abs_of_nonneg (by have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hx) (by linarith [abs_of_nonpos hx]); rwa [Real.sin_neg] at this)]
      rw [hEq] at hmul
      nlinarith [hmul, h2pi, abs_nonneg x]
    | ultra F U ih =>
      intro α h1 h2 hc2
      obtain ⟨fα, rfl⟩ := exists_mkU α
      have h1' : ∀ᶠ n in (U : Filter ℕ), -piU (F n) ≤ fα n := by
        have hm : -piU (.ultra F U) = mkU (fun n => -piU (F n)) := by simp [piU, ofReal_ultra, mkU_neg]
        rw [hm, mkU_le_iff] at h1; exact h1
      have h2' : ∀ᶠ n in (U : Filter ℕ), fα n ≤ piU (F n) := by
        have hm : piU (.ultra F U) = mkU (fun n => piU (F n)) := by simp [piU, ofReal_ultra]
        rw [hm, mkU_le_iff] at h2; exact h2
      have hc2' : ∀ᶠ n in (U : Filter ℕ), (1 / 2 : (F n).carrier) ≤ cosU (F n) (fα n) := by
        simpa only [mkU_one, mkU_ofNat, mkU_div, cosU_ultra, mkU_le_iff] using hc2
      simp only [mkU_abs, mkU_ofNat, sinU_ultra, mkU_mul, mkU_le_iff]
      exact (h1'.and (h2'.and hc2')).mono fun n ⟨a, b, c⟩ => ih n (fα n) a b c
  have hc_ge : (1 / 2 : T.carrier) ≤ cosU T φ := by
    rw [hcos]
    have h := (isInfinitesimal_iff_lt.mp hc) (1 / 2) (by norm_num)
    rw [map_div₀, map_one, map_ofNat] at h
    linarith [(abs_lt.mp h).1]
  have hle := h_le T φ hlo hhi hc_ge
  rw [hsin] at hle
  have h2s : IsInfinitesimal (2 * s) := (isFinite_ofReal T 2).mul_infinitesimal hs |> fun h => by
    simpa [map_ofNat] using h
  exact h2s.of_abs_le (by rwa [abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2)])

set_option maxHeartbeats 800000 in
/-- Standard `SO^+(2,1)` antipodal map sending any two distinct standard unit vectors `p₁, p₂ ∈ S¹_ℝ`
to `(0, +1)` and `(0, -1)`. -/
lemma exists_standard_antipodal_map (T : UltraTree)
    (p₁ p₂ : ℝ × ℝ) (hp₁ : p₁.1 ^ 2 + p₁.2 ^ 2 = 1) (hp₂ : p₂.1 ^ 2 + p₂.2 ^ 2 = 1)
    (hne : p₁ ≠ p₂) :
    ∃ (θ_pre ρ C_nd : ℝ) (hρ : 0 < ρ) (hC_pos : 0 < C_nd),
      let mapE : ∀ (e : ShapeEllipseU T), e.toSet ⊆ unitDisk2DU T → ShapeEllipseU T :=
        fun e heB =>
          (boostShapeEllipseU (e.rotate (ofReal T θ_pre)) (ofReal T ρ)
            (by
              have hru : ((unitDisk T).rotate (ofReal T θ_pre)).toSet = unitDisk2DU T := by
                simpa [rotNP, neg_neg] using rotNP_unitDisk (T := T) (-ofReal T θ_pre)
              rw [← hru, rotate_subset_iff, unitDisk_toSet]; exact heB)
            (by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hρ)).rotate (piU T / 2)
      (∀ (e₁ e₂ : ShapeEllipseU T) (h1 : e₁.toSet ⊆ unitDisk2DU T) (h2 : e₂.toSet ⊆ unitDisk2DU T),
        e₁.toSet ⊆ e₂.toSet ↔ (mapE e₁ h1).toSet ⊆ (mapE e₂ h2).toSet) ∧
      (∀ (e : ShapeEllipseU T) (he : e.toSet ⊆ unitDisk2DU T),
        (mapE e he).toSet ⊆ unitDisk2DU T) ∧
      (∀ (e : ShapeEllipseU T) (he : e.toSet ⊆ unitDisk2DU T) (η : T.carrier),
        0 ≤ η → IsInfinitesimal η → e.nearDisk η →
        (mapE e he).nearDisk (ofReal T C_nd * η)) ∧
      (∀ (e₁ e₂ : ShapeEllipseU T) (h1 : e₁.toSet ⊆ unitDisk2DU T) (h2 : e₂.toSet ⊆ unitDisk2DU T)
        (η : T.carrier), 0 ≤ η → IsInfinitesimal η → e₂.nearDisk η →
        ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
        e₂.supportFn u < e₁.supportFn u →
        (IsInfinitesimal (u.1 - ofReal T p₁.1) ∧ IsInfinitesimal (u.2 - ofReal T p₁.2) →
          ∃ φ : T.carrier, IsInfinitesimal φ ∧
            (mapE e₂ h2).supportTheta (piU T / 2 + φ) < (mapE e₁ h1).supportTheta (piU T / 2 + φ)) ∧
        (IsInfinitesimal (u.1 - ofReal T p₂.1) ∧ IsInfinitesimal (u.2 - ofReal T p₂.2) →
          ∃ φ : T.carrier, IsInfinitesimal φ ∧
            (mapE e₂ h2).supportTheta (-(piU T / 2) + φ) < (mapE e₁ h1).supportTheta (-(piU T / 2) + φ))) ∧
      ∃ (q_p q_m : ℝ × ℝ),
        q_p.1 ^ 2 + q_p.2 ^ 2 = 1 ∧ q_m.1 ^ 2 + q_m.2 ^ 2 = 1 ∧
        q_p ≠ p₁ ∧ q_p ≠ p₂ ∧ q_m ≠ p₁ ∧ q_m ≠ p₂ ∧
        ∃ c_gap : ℝ, 0 < c_gap ∧
          ∀ (F : ShapeEllipseU T) (hFB : F.toSet ⊆ unitDisk2DU T),
            ofReal T c_gap * (1 - F.supportFn (ofReal T q_p.1, ofReal T q_p.2)) ≤
              1 - (mapE F hFB).supportFn (-1, 0) ∧
            ofReal T c_gap * (1 - F.supportFn (ofReal T q_m.1, ofReal T q_m.2)) ≤
              1 - (mapE F hFB).supportFn (1, 0) := by
  set d := (p₁.1 - p₂.1, p₁.2 - p₂.2)
  have hd_pos : 0 < d.1 ^ 2 + d.2 ^ 2 := by
    by_contra h0
    have h1 : d.1 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
    have h2 : d.2 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
    exact hne (Prod.ext (by linarith) (by linarith))
  set L : ℝ := Real.sqrt (d.1 ^ 2 + d.2 ^ 2) / 2
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hL_sq : (2 * L) ^ 2 = d.1 ^ 2 + d.2 ^ 2 := by
    dsimp only [L]; rw [show 2 * (Real.sqrt (d.1 ^ 2 + d.2 ^ 2) / 2) = Real.sqrt (d.1 ^ 2 + d.2 ^ 2) by ring]
    exact Real.sq_sqrt hd_pos.le
  set e1 : ℝ × ℝ := (d.1 / (2 * L), d.2 / (2 * L))
  have he1_unit : e1.1 ^ 2 + e1.2 ^ 2 = 1 := by dsimp only [e1]; field_simp [hL_pos.ne']; linarith
  have hrot_unit : (e1.1, -e1.2).1 ^ 2 + (e1.1, -e1.2).2 ^ 2 = 1 := by dsimp; linarith
  obtain ⟨θ_pre, hcos_pre, hsin_pre⟩ := exists_cos_sin_of_sq_add_sq_eq_one hrot_unit
  set c : ℝ := -e1.2 * p₁.1 + e1.1 * p₁.2
  have hdot_d : e1.1 * p₁.1 + e1.2 * p₁.2 = L ∧ e1.1 * p₂.1 + e1.2 * p₂.2 = -L := by
    have h1 : d.1 * (p₁.1 + p₂.1) + d.2 * (p₁.2 + p₂.2) = 0 := by dsimp only [d]; linarith
    have h2 : d.1 * (p₁.1 - p₂.1) + d.2 * (p₁.2 - p₂.2) = (2 * L) ^ 2 := by dsimp only [d]; linarith
    dsimp only [e1]; constructor <;> (field_simp [hL_pos.ne']; linarith)
  have hdot_perp : -e1.2 * p₁.1 + e1.1 * p₁.2 = c ∧ -e1.2 * p₂.1 + e1.1 * p₂.2 = c := by
    have hdiff : -e1.2 * (p₁.1 - p₂.1) + e1.1 * (p₁.2 - p₂.2) = 0 := by dsimp only [e1, d]; ring
    exact ⟨rfl, by dsimp only [c]; linarith⟩
  have hLc_sq : L ^ 2 + c ^ 2 = 1 := by
    have h1 : (Real.cos θ_pre * p₁.1 - Real.sin θ_pre * p₁.2) ^ 2 +
        (Real.sin θ_pre * p₁.1 + Real.cos θ_pre * p₁.2) ^ 2 = 1 := by
      have hcs := Real.cos_sq_add_sin_sq θ_pre; nlinarith [hp₁, hcs]
    have hx : Real.cos θ_pre * p₁.1 - Real.sin θ_pre * p₁.2 = L := by rw [hcos_pre, hsin_pre]; linarith [hdot_d.1]
    have hy : Real.sin θ_pre * p₁.1 + Real.cos θ_pre * p₁.2 = c := by rw [hcos_pre, hsin_pre]
    rwa [hx, hy] at h1
  have hc_lt1 : c < 1 := by nlinarith [hLc_sq, hL_pos]
  set ρ : ℝ := (1 - c) / L
  have hρ : 0 < ρ := div_pos (by linarith) hL_pos
  have hρinv : ρ⁻¹ = (1 + c) / L := by
    dsimp only [ρ]; rw [inv_div]; field_simp [hL_pos.ne', (show 1 - c ≠ 0 by linarith)]
    nlinarith [hLc_sq]
  have hα_eq : (ρ⁻¹ + ρ) / 2 = 1 / L := by rw [hρinv]; dsimp only [ρ]; field_simp [hL_pos.ne']; ring
  have hβ_eq : (ρ⁻¹ - ρ) / 2 = c / L := by rw [hρinv]; dsimp only [ρ]; field_simp [hL_pos.ne']; ring
  set M_ρ : ℝ := max ρ ρ⁻¹
  have hM_pos : 0 < M_ρ := lt_of_lt_of_le hρ (le_max_left _ _)
  set C_nd : ℝ := 4 * M_ρ ^ 2
  have hC_pos : 0 < C_nd := by positivity
  refine ⟨θ_pre, ρ, C_nd, hρ, hC_pos, ?_, ?_, ?_, ?_, ?_⟩
  · -- Order-preserving
    intro e₁ e₂ h1 h2
    dsimp only
    rw [rotate_subset_iff, ← boostShapeEllipseU_subset_iff, rotate_subset_iff]
  · -- Subset of `unitDisk2DU`
    intro e he
    dsimp only
    have hru : ((unitDisk T).rotate (piU T / 2)).toSet = unitDisk2DU T := by
      simpa [rotNP, neg_neg] using rotNP_unitDisk (T := T) (-(piU T / 2))
    rw [← hru, rotate_subset_iff, unitDisk_toSet]
    exact boostShapeEllipseU_subset_unitDisk T _ _ _ _
  · -- Preserves `nearDisk` up to `C_nd`
    intro e he η hη0 hη_inf hne_nd
    dsimp only
    have hη2 : η ≤ 1 / 2 := by
      have h := (isInfinitesimal_iff_lt.mp hη_inf) (1 / 2) (by norm_num)
      rw [abs_of_nonneg hη0, map_div₀, map_one, map_ofNat] at h; exact h.le
    have hr_nd : (e.rotate (ofReal T θ_pre)).nearDisk η := by
      intro α; rw [rotate_supportTheta]; exact hne_nd (α - ofReal T θ_pre)
    have hb_nd := boostShapeEllipseU_nearDisk T (e.rotate (ofReal T θ_pre)) (ofReal T ρ) η
      (by
        have hru : ((unitDisk T).rotate (ofReal T θ_pre)).toSet = unitDisk2DU T := by
          simpa [rotNP, neg_neg] using rotNP_unitDisk (T := T) (-ofReal T θ_pre)
        rw [← hru]; exact (rotate_subset_iff _ _ _).mpr (by rwa [unitDisk_toSet]))
      (by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hρ) hη0 hη2 hr_nd
    have hC_eq : ofReal T C_nd * η = 4 * max (ofReal T ρ) (ofReal T ρ)⁻¹ ^ 2 * η := by
      dsimp only [C_nd, M_ρ]
      have hmax : ofReal T (max ρ ρ⁻¹) = max (ofReal T ρ) (ofReal T ρ)⁻¹ := by
        rw [← map_inv₀ (ofReal T)]
        rcases le_total ρ ρ⁻¹ with h | h
        · rw [max_eq_right h, max_eq_right ((ofReal_le_iff T).mpr h)]
        · rw [max_eq_left h, max_eq_left ((ofReal_le_iff T).mpr h)]
      rw [map_mul, map_ofNat, map_pow, hmax]
    rw [hC_eq]
    intro α; rw [rotate_supportTheta]; exact hb_nd (α - piU T / 2)
  · -- Separating normals near `p₁` -> near `(0, +1)` and near `p₂` -> near `(0, -1)`
    intro e₁ e₂ h1 h2 η hη0 hη_inf hne2 u hu hsep
    dsimp only
    set e₁r := e₁.rotate (ofReal T θ_pre)
    set e₂r := e₂.rotate (ofReal T θ_pre)
    have h1r : e₁r.toSet ⊆ unitDisk2DU T := by
      have hru : ((unitDisk T).rotate (ofReal T θ_pre)).toSet = unitDisk2DU T := by
        simpa [rotNP, neg_neg] using rotNP_unitDisk (T := T) (-ofReal T θ_pre)
      rw [← hru]; exact (rotate_subset_iff _ _ _).mpr (by rwa [unitDisk_toSet])
    have h2r : e₂r.toSet ⊆ unitDisk2DU T := by
      have hru : ((unitDisk T).rotate (ofReal T θ_pre)).toSet = unitDisk2DU T := by
        simpa [rotNP, neg_neg] using rotNP_unitDisk (T := T) (-ofReal T θ_pre)
      rw [← hru]; exact (rotate_subset_iff _ _ _).mpr (by rwa [unitDisk_toSet])
    have hρT : 0 < ofReal T ρ := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hρ
    -- Rotated normal `ur = (cos θ_pre * u.1 - sin θ_pre * u.2, sin θ_pre * u.1 + cos θ_pre * u.2)`
    have hc_eq : cosU T (ofReal T θ_pre) = ofReal T (Real.cos θ_pre) := lift1_ofReal Real.cos T θ_pre
    have hs_eq : sinU T (ofReal T θ_pre) = ofReal T (Real.sin θ_pre) := lift1_ofReal Real.sin T θ_pre
    set ur : T.carrier × T.carrier :=
      (cosU T (ofReal T θ_pre) * u.1 - sinU T (ofReal T θ_pre) * u.2,
       sinU T (ofReal T θ_pre) * u.1 + cosU T (ofReal T θ_pre) * u.2)
    have hur_unit : ur.1 ^ 2 + ur.2 ^ 2 = 1 := by
      have hcs := cosU_sq_add_sinU_sq T (ofReal T θ_pre)
      dsimp only [ur]; nlinarith only [hu, hcs]
    have hsep_r : e₂r.supportFn ur < e₁r.supportFn ur := by
      have hsf : ∀ e : ShapeEllipseU T, (e.rotate (ofReal T θ_pre)).supportFn ur = e.supportFn u := fun e => by
        dsimp only [rotate]; rw [e.affineMap_supportFn]; simp only [zero_mul, add_zero, zero_add]
        congr 1; ext <;> dsimp only [ur]
        · have hcs := cosU_sq_add_sinU_sq T (ofReal T θ_pre); linear_combination u.1 * hcs
        · have hcs := cosU_sq_add_sinU_sq T (ofReal T θ_pre); linear_combination u.2 * hcs
      rw [hsf e₁, hsf e₂]; exact hsep
    have hpush := boost_sep_pushforward T e₁r e₂r (ofReal T ρ) h1r h2r hρT ur hur_unit hsep_r
    dsimp only at hpush
    set αT := ((ofReal T ρ)⁻¹ + ofReal T ρ) / 2
    set βT := ((ofReal T ρ)⁻¹ - ofReal T ρ) / 2
    set k0 := e₂r.supportFn ur
    set n := (ur.1, αT * ur.2 - βT * k0)
    set r := sqrtU T (n.1 ^ 2 + n.2 ^ 2)
    have hr_pos : 0 < r := hpush.1
    have hunit_n : (n.1 / r) ^ 2 + (n.2 / r) ^ 2 = 1 := by
      have hsq : r ^ 2 = n.1 ^ 2 + n.2 ^ 2 := sqrtU_sq T (by positivity)
      field_simp [hr_pos.ne']; linarith
    have hk0_inf : IsInfinitesimal (k0 - 1) := by
      obtain ⟨α, hcα, hsα⟩ := exists_cosU_sinU T ur hur_unit
      have heq : k0 = e₂r.supportTheta α := by dsimp only [k0]; rw [supportTheta, hcα, hsα]
      have hnd : |e₂r.supportTheta α - 1| ≤ η := by
        rw [rotate_supportTheta]; exact hne2 (α - ofReal T θ_pre)
      rw [heq]; exact hη_inf.of_abs_le (by rwa [abs_of_nonneg hη0])
    have hαT_eq : αT = ofReal T (1 / L) := by
      have h1 : αT = ofReal T ((ρ⁻¹ + ρ) / 2) := by
        dsimp only [αT]; rw [← map_inv₀ (ofReal T), ← map_add (ofReal T), ← map_ofNat (ofReal T) 2, ← map_div₀ (ofReal T)]
      rw [h1, hα_eq]
    have hβT_eq : βT = ofReal T (c / L) := by
      have h1 : βT = ofReal T ((ρ⁻¹ - ρ) / 2) := by
        dsimp only [βT]; rw [← map_inv₀ (ofReal T), ← map_sub (ofReal T), ← map_ofNat (ofReal T) 2, ← map_div₀ (ofReal T)]
      rw [h1, hβ_eq]
    -- Helper: push `n / r` near `(sgn, 0)` through `rotate (π/2)`!
    have h_push_sgn : ∀ (sgn : ℝ), sgn ^ 2 = 1 →
        IsInfinitesimal (ur.1 - ofReal T (sgn * L)) → IsInfinitesimal (ur.2 - ofReal T c) →
        ∃ φ : T.carrier, IsInfinitesimal φ ∧
          cosU T φ = ofReal T sgn * (n.1 / r) ∧ sinU T φ = ofReal T sgn * (n.2 / r) := by
      intro sgn hsgn hur1 hur2
      -- `n.1 - sgn * L` is infinitesimal, `n.2` is infinitesimal!
      have hn1_inf : IsInfinitesimal (n.1 - ofReal T (sgn * L)) := hur1
      have hn2_inf : IsInfinitesimal n.2 := by
        have hid : n.2 = ofReal T (1 / L) * (ur.2 - ofReal T c) - ofReal T (c / L) * (k0 - 1) := by
          dsimp only [n]; rw [hαT_eq, hβT_eq]
          have hcancel : ofReal T (1 / L) * ofReal T c = ofReal T (c / L) := by
            rw [← map_mul]; congr 1; ring
          linarith only [hcancel]
        rw [hid]
        exact ((isFinite_ofReal T _).mul_infinitesimal hur2).sub ((isFinite_ofReal T _).mul_infinitesimal hk0_inf)
      have hr_inf : IsInfinitesimal (r - ofReal T L) := by
        have hsq : r ^ 2 = n.1 ^ 2 + n.2 ^ 2 := sqrtU_sq T (by positivity)
        have hdiff_sq : r ^ 2 - (ofReal T L) ^ 2 =
            (n.1 - ofReal T (sgn * L)) * (n.1 + ofReal T (sgn * L)) + n.2 ^ 2 := by
          have hs2 : (ofReal T (sgn * L)) ^ 2 = (ofReal T L) ^ 2 := by
            rw [← map_pow, ← map_pow]; congr 1; nlinarith [hsgn]
          nlinarith only [hsq, hs2]
        have hn1_fin : IsFinite (n.1 + ofReal T (sgn * L)) := by
          have heq : n.1 + ofReal T (sgn * L) = (n.1 - ofReal T (sgn * L)) + ofReal T (2 * sgn * L) := by
            rw [show (2 * sgn * L : ℝ) = sgn * L + sgn * L by ring, map_add]; ring
          rw [heq]; exact hn1_inf.isFinite.add (isFinite_ofReal T _)
        have hdsq_inf : IsInfinitesimal (r ^ 2 - (ofReal T L) ^ 2) := by
          rw [hdiff_sq, sq]; exact (hn1_inf.mul_finite hn1_fin).add (hn2_inf.mul_finite hn2_inf.isFinite)
        have hL_posT : 0 < ofReal T L := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hL_pos
        have hden : ofReal T L ≤ r + ofReal T L := by linarith only [hr_pos]
        have hfac : |r - ofReal T L| ≤ ofReal T L⁻¹ * |r ^ 2 - (ofReal T L) ^ 2| := by
          have h1 : |r ^ 2 - (ofReal T L) ^ 2| = |r - ofReal T L| * (r + ofReal T L) := by
            have : r ^ 2 - (ofReal T L) ^ 2 = (r - ofReal T L) * (r + ofReal T L) := by ring
            rw [this, abs_mul, abs_of_pos (show 0 < r + ofReal T L by linarith only [hr_pos, hL_posT])]
          rw [h1, map_inv₀]
          have h2 : ofReal T L * |r - ofReal T L| ≤ |r - ofReal T L| * (r + ofReal T L) := by
            nlinarith only [hden, abs_nonneg (r - ofReal T L)]
          have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hL_posT).le
          rwa [← mul_assoc, inv_mul_cancel₀ hL_posT.ne', one_mul] at h3
        exact ((isFinite_ofReal T L⁻¹).mul_infinitesimal hdsq_inf).of_abs_le (by
          rw [abs_mul, abs_of_pos (show 0 < ofReal T L⁻¹ by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (inv_pos.mpr hL_pos))]
          exact hfac)
      -- Deduce `sgn * (n.1 / r) - 1` and `sgn * (n.2 / r)` are infinitesimal!
      have hL_posT : 0 < ofReal T L := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hL_pos
      have hr_ge : ofReal T (L / 2) ≤ r := by
        have h := (isInfinitesimal_iff_lt.mp hr_inf) (L / 2) (by linarith)
        have hL2 : ofReal T (L / 2) = ofReal T L / 2 := by rw [map_div₀, map_ofNat]
        rw [hL2] at h ⊢; linarith [(abs_lt.mp h).1]
      have hinv_r_fin : IsFinite r⁻¹ := by
        refine ⟨2 / L, ?_⟩
        rw [abs_of_pos (inv_pos.mpr hr_pos), inv_le_iff_one_le_mul₀ hr_pos]
        have hmap : ofReal T (2 / L) * ofReal T (L / 2) = 1 := by
          rw [← map_mul]; field_simp [hL_pos.ne']; exact map_one _
        have h2L_pos : 0 < ofReal T (2 / L) := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by positivity)
        nlinarith only [hr_ge, hmap, h2L_pos]
      have hc_inf : IsInfinitesimal (ofReal T sgn * (n.1 / r) - 1) := by
        have hid : ofReal T sgn * (n.1 / r) - 1 =
            (ofReal T sgn * (n.1 - ofReal T (sgn * L)) - (r - ofReal T L)) * r⁻¹ := by
          have hs2 : ofReal T sgn * ofReal T (sgn * L) = ofReal T L := by
            rw [← map_mul]; congr 1; nlinarith [hsgn]
          field_simp [hr_pos.ne']; linarith only [hs2]
        rw [hid]
        exact (((isFinite_ofReal T sgn).mul_infinitesimal hn1_inf).sub hr_inf).mul_finite hinv_r_fin
      have hs_inf : IsInfinitesimal (ofReal T sgn * (n.2 / r)) := by
        have hid : ofReal T sgn * (n.2 / r) = (ofReal T sgn * n.2) * r⁻¹ := by ring
        rw [hid]
        exact ((isFinite_ofReal T sgn).mul_infinitesimal hn2_inf).mul_finite hinv_r_fin
      have hcs_sgn : (ofReal T sgn * (n.1 / r)) ^ 2 + (ofReal T sgn * (n.2 / r)) ^ 2 = 1 := by
        have hs2 : (ofReal T sgn) ^ 2 = 1 := by rw [← map_pow, hsgn, map_one]
        nlinarith only [hunit_n, hs2]
      obtain ⟨φ, hφ_inf, hφc, hφs⟩ := exists_infinitesimal_angle_of_near_one hcs_sgn hc_inf hs_inf
      exact ⟨φ, hφ_inf, hφc, hφs⟩
    constructor
    · -- Near `p₁` -> `piU T / 2 + φ`
      rintro ⟨hu1, hu2⟩
      have hur1 : IsInfinitesimal (ur.1 - ofReal T (1 * L)) := by
        have hid : ur.1 - ofReal T (1 * L) =
            ofReal T (Real.cos θ_pre) * (u.1 - ofReal T p₁.1) -
            ofReal T (Real.sin θ_pre) * (u.2 - ofReal T p₁.2) := by
          dsimp only [ur]; rw [hc_eq, hs_eq]
          have hx : ofReal T (Real.cos θ_pre) * ofReal T p₁.1 - ofReal T (Real.sin θ_pre) * ofReal T p₁.2 =
              ofReal T (1 * L) := by
            rw [← map_mul, ← map_mul, ← map_sub]; congr 1
            rw [hcos_pre, hsin_pre]; linarith [hdot_d.1]
          linarith only [hx]
        rw [hid]; exact ((isFinite_ofReal T _).mul_infinitesimal hu1).sub ((isFinite_ofReal T _).mul_infinitesimal hu2)
      have hur2 : IsInfinitesimal (ur.2 - ofReal T c) := by
        have hid : ur.2 - ofReal T c =
            ofReal T (Real.sin θ_pre) * (u.1 - ofReal T p₁.1) +
            ofReal T (Real.cos θ_pre) * (u.2 - ofReal T p₁.2) := by
          dsimp only [ur]; rw [hc_eq, hs_eq]
          have hy : ofReal T (Real.sin θ_pre) * ofReal T p₁.1 + ofReal T (Real.cos θ_pre) * ofReal T p₁.2 =
              ofReal T c := by
            rw [← map_mul, ← map_mul, ← map_add]; congr 1
            rw [hcos_pre, hsin_pre]
          linarith only [hy]
        rw [hid]; exact ((isFinite_ofReal T _).mul_infinitesimal hu1).add ((isFinite_ofReal T _).mul_infinitesimal hu2)
      obtain ⟨φ, hφ_inf, hφc, hφs⟩ := h_push_sgn 1 (by norm_num) hur1 hur2
      simp only [map_one, one_mul] at hφc hφs
      refine ⟨φ, hφ_inf, ?_⟩
      rw [rotate_supportTheta, rotate_supportTheta, add_sub_cancel_left]
      unfold supportTheta; rw [hφc, hφs]; exact hpush.2
    · -- Near `p₂` -> `-(piU T / 2) + φ`
      rintro ⟨hu1, hu2⟩
      have hur1 : IsInfinitesimal (ur.1 - ofReal T ((-1) * L)) := by
        have hid : ur.1 - ofReal T ((-1) * L) =
            ofReal T (Real.cos θ_pre) * (u.1 - ofReal T p₂.1) -
            ofReal T (Real.sin θ_pre) * (u.2 - ofReal T p₂.2) := by
          dsimp only [ur]; rw [hc_eq, hs_eq]
          have hx : ofReal T (Real.cos θ_pre) * ofReal T p₂.1 - ofReal T (Real.sin θ_pre) * ofReal T p₂.2 =
              ofReal T ((-1) * L) := by
            rw [← map_mul, ← map_mul, ← map_sub]; congr 1
            rw [hcos_pre, hsin_pre]; linarith [hdot_d.2]
          linarith only [hx]
        rw [hid]; exact ((isFinite_ofReal T _).mul_infinitesimal hu1).sub ((isFinite_ofReal T _).mul_infinitesimal hu2)
      have hur2 : IsInfinitesimal (ur.2 - ofReal T c) := by
        have hid : ur.2 - ofReal T c =
            ofReal T (Real.sin θ_pre) * (u.1 - ofReal T p₂.1) +
            ofReal T (Real.cos θ_pre) * (u.2 - ofReal T p₂.2) := by
          dsimp only [ur]; rw [hc_eq, hs_eq]
          have hy : ofReal T (Real.sin θ_pre) * ofReal T p₂.1 + ofReal T (Real.cos θ_pre) * ofReal T p₂.2 =
              ofReal T c := by
            rw [← map_mul, ← map_mul, ← map_add]; congr 1
            rw [hcos_pre, hsin_pre]; linarith [hdot_perp.2]
          linarith only [hy]
        rw [hid]; exact ((isFinite_ofReal T _).mul_infinitesimal hu1).add ((isFinite_ofReal T _).mul_infinitesimal hu2)
      obtain ⟨φ, hφ_inf, hφc, hφs⟩ := h_push_sgn (-1) (by norm_num) hur1 hur2
      simp only [map_neg, map_one, neg_mul, one_mul] at hφc hφs
      refine ⟨φ, hφ_inf, ?_⟩
      rw [rotate_supportTheta, rotate_supportTheta]
      have harg : -(piU T / 2) + φ - piU T / 2 = φ - piU T := by ring
      rw [harg]
      have hc_sub : cosU T (φ - piU T) = n.1 / r := by
        rw [cosU_sub, cosU_pi, sinU_pi, hφc]; ring
      have hs_sub : sinU T (φ - piU T) = n.2 / r := by
        rw [sinU_sub, cosU_pi, sinU_pi, hφs]; ring
      unfold supportTheta; rw [hc_sub, hs_sub]; exact hpush.2
  · -- Arc midpoints `q_p = R(-θ_pre) (0, 1)` and `q_m = R(-θ_pre) (0, -1)`
    set q_p : ℝ × ℝ := (Real.sin θ_pre, Real.cos θ_pre)
    set q_m : ℝ × ℝ := (-Real.sin θ_pre, -Real.cos θ_pre)
    have hqp_u : q_p.1 ^ 2 + q_p.2 ^ 2 = 1 := by dsimp only [q_p]; exact Real.sin_sq_add_cos_sq θ_pre
    have hqm_u : q_m.1 ^ 2 + q_m.2 ^ 2 = 1 := by dsimp only [q_m]; nlinarith [Real.sin_sq_add_cos_sq θ_pre]
    have hqp_ne1 : q_p ≠ p₁ := by
      intro h
      have hx : Real.cos θ_pre * q_p.1 - Real.sin θ_pre * q_p.2 = 0 := by dsimp only [q_p]; ring
      rw [h, hcos_pre, hsin_pre] at hx; linarith [hdot_d.1]
    have hqp_ne2 : q_p ≠ p₂ := by
      intro h
      have hx : Real.cos θ_pre * q_p.1 - Real.sin θ_pre * q_p.2 = 0 := by dsimp only [q_p]; ring
      rw [h, hcos_pre, hsin_pre] at hx; linarith [hdot_d.2]
    have hqm_ne1 : q_m ≠ p₁ := by
      intro h
      have hx : Real.cos θ_pre * q_m.1 - Real.sin θ_pre * q_m.2 = 0 := by dsimp only [q_m]; ring
      rw [h, hcos_pre, hsin_pre] at hx; linarith [hdot_d.1]
    have hqm_ne2 : q_m ≠ p₂ := by
      intro h
      have hx : Real.cos θ_pre * q_m.1 - Real.sin θ_pre * q_m.2 = 0 := by dsimp only [q_m]; ring
      rw [h, hcos_pre, hsin_pre] at hx; linarith [hdot_d.2]
    refine ⟨q_p, q_m, hqp_u, hqm_u, hqp_ne1, hqp_ne2, hqm_ne1, hqm_ne2, 1 / M_ρ ^ 2, by positivity, ?_⟩
    intro F hFB
    dsimp only
    have hgap := boostShapeEllipseU_np_sp_gap T (F.rotate (ofReal T θ_pre)) (ofReal T ρ)
      (by
        have hru : ((unitDisk T).rotate (ofReal T θ_pre)).toSet = unitDisk2DU T := by
          simpa [rotNP, neg_neg] using rotNP_unitDisk (T := T) (-ofReal T θ_pre)
        rw [← hru]; exact (rotate_subset_iff _ _ _).mpr (by rwa [unitDisk_toSet]))
      (by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hρ)
    dsimp only at hgap
    have hM_eq : ofReal T (1 / M_ρ ^ 2) = 1 / max (ofReal T ρ) (ofReal T ρ)⁻¹ ^ 2 := by
      dsimp only [M_ρ]
      have hmax : ofReal T (max ρ ρ⁻¹) = max (ofReal T ρ) (ofReal T ρ)⁻¹ := by
        rw [← map_inv₀ (ofReal T)]
        rcases le_total ρ ρ⁻¹ with h | h
        · rw [max_eq_right h, max_eq_right ((ofReal_le_iff T).mpr h)]
        · rw [max_eq_left h, max_eq_left ((ofReal_le_iff T).mpr h)]
      rw [map_div₀, map_one, map_pow, hmax]
    rw [hM_eq]
    have hrot_pre : ∀ sgn : T.carrier,
        (F.rotate (ofReal T θ_pre)).supportFn (0, sgn) =
          F.supportFn (sgn * ofReal T (Real.sin θ_pre), sgn * ofReal T (Real.cos θ_pre)) := fun sgn => by
      dsimp only [rotate]; rw [F.affineMap_supportFn]
      have hc_eq : cosU T (ofReal T θ_pre) = ofReal T (Real.cos θ_pre) := lift1_ofReal Real.cos T θ_pre
      have hs_eq : sinU T (ofReal T θ_pre) = ofReal T (Real.sin θ_pre) := lift1_ofReal Real.sin T θ_pre
      rw [hc_eq, hs_eq]; simp only [zero_mul, add_zero, zero_add]
      congr 1; ext <;> ring
    have hrot_post : ∀ (G : ShapeEllipseU T),
        (G.rotate (piU T / 2)).supportFn (-1, 0) = G.supportFn (0, 1) ∧
        (G.rotate (piU T / 2)).supportFn (1, 0) = G.supportFn (0, -1) := fun G => by
      dsimp only [rotate]
      constructor <;> (rw [G.affineMap_supportFn, cosU_pi_div_two, sinU_pi_div_two]; simp)
    have h1 := hrot_pre 1
    have h2 := hrot_pre (-1)
    simp only [one_mul, neg_mul] at h1 h2
    have hp := hrot_post (boostShapeEllipseU (F.rotate (ofReal T θ_pre)) (ofReal T ρ)
      (by
        have hru : ((unitDisk T).rotate (ofReal T θ_pre)).toSet = unitDisk2DU T := by
          simpa [rotNP, neg_neg] using rotNP_unitDisk (T := T) (-ofReal T θ_pre)
        rw [← hru]; exact (rotate_subset_iff _ _ _).mpr (by rwa [unitDisk_toSet]))
      (by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hρ))
    rw [hp.1, hp.2]
    have hqp_T : (ofReal T q_p.1, ofReal T q_p.2) =
        (ofReal T (Real.sin θ_pre), ofReal T (Real.cos θ_pre)) := rfl
    have hqm_T : (ofReal T q_m.1, ofReal T q_m.2) =
        (-ofReal T (Real.sin θ_pre), -ofReal T (Real.cos θ_pre)) := by
      dsimp only [q_m]; rw [map_neg, map_neg]
    rw [hqp_T, hqm_T, ← h1, ← h2]
    exact hgap

set_option maxHeartbeats 800000 in
/-- Full Lemma 4.5 (`lem:7vertex`): Contiguous 7-Vertex Antipodal-Witness Lemma over every
`T : UltraTree`. Given a two-slice grid `E : (Fin 3 → Fin M') → Bool → ShapeEllipseU T`
(`M' ≥ M_antip(m_core)`) whose witnesses all concentrate near two distinct standard points
`{p₁, p₂} ⊂ S¹_ℝ` and whose ceiling `F` has positive gap `≥ c_u Λ` (`η̃ ≪ Λ`) at every standard
unit vector `u ∉ {p₁, p₂}`, there exists a contiguous interior sub-box `H^\star ≅ [m_core]^3`
on which ALL witnesses concentrate at a single point `p* ∈ {p₁, p₂}` (swapping `p₁ ↔ p₂` if needed). -/
theorem lem_4_5_seven_vertex (m_core : ℕ) (hm : 3 ≤ m_core) :
    ∃ (M_antip : ℕ) (_hM : m_core + 2 ≤ M_antip),
      ∀ (T : UltraTree) (E : (Fin 3 → Fin M_antip) → Bool → ShapeEllipseU T)
        (ηTilde Λ : T.carrier) (p₁ p₂ : ℝ × ℝ),
        p₁.1 ^ 2 + p₁.2 ^ 2 = 1 → p₂.1 ^ 2 + p₂.2 ^ 2 = 1 → p₁ ≠ p₂ →
        0 ≤ ηTilde → IsInfinitesimal ηTilde → 0 < Λ → IsLittleO ηTilde Λ →
        (∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E x a).toSet ⊆ (E y b).toSet) →
        (∀ z, (E z true).toSet ⊆ unitDisk2DU T) →
        (∀ z, (E z true).nearDisk ηTilde) →
        -- Ceiling `F := E top false` has standard-positive gap at every standard unit vector `∉ {p₁, p₂}`
        (∀ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 = 1 → q ≠ p₁ → q ≠ p₂ →
          ∃ c_q : ℝ, 0 < c_q ∧
            ofReal T c_q * Λ ≤ 1 - (E (fun _ => ⟨M_antip - 1, by omega⟩) false).supportFn (ofReal T q.1, ofReal T q.2)) →
        -- Every witness of `E(y, A) ⊈ E(z, B)` concentrates at `p₁` or `p₂`
        (∀ y z u, u.1 ^ 2 + u.2 ^ 2 = 1 → (E z true).supportFn u < (E y false).supportFn u →
          (IsInfinitesimal (u.1 - ofReal T p₁.1) ∧ IsInfinitesimal (u.2 - ofReal T p₁.2)) ∨
          (IsInfinitesimal (u.1 - ofReal T p₂.1) ∧ IsInfinitesimal (u.2 - ofReal T p₂.2))) →
        ∃ (p_keep : ℝ × ℝ) (off : Fin 3 → ℕ),
          (p_keep = p₁ ∨ p_keep = p₂) ∧
          (∀ j : Fin 3, off j + m_core ≤ M_antip) ∧
          ∀ (y z : Fin 3 → Fin M_antip),
            (∀ j : Fin 3, (y j).1 < off j + m_core) →
            (∀ j : Fin 3, off j ≤ (z j).1) →
            ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
              (E z true).supportFn u < (E y false).supportFn u →
              IsInfinitesimal (u.1 - ofReal T p_keep.1) ∧ IsInfinitesimal (u.2 - ofReal T p_keep.2) := by
  classical
  -- Two-pass 3D Product Ramsey threshold
  obtain ⟨N2, hN2_ramsey⟩ := EllipseOrders.Proofs.product_ramsey_box_proved 3 (max 5 (m_core + 2)) 2 (by norm_num)
  obtain ⟨N1, hN1_ramsey⟩ := EllipseOrders.Proofs.product_ramsey_box_proved 3 (max 5 N2) 8 (by norm_num)
  set M_antip := max (m_core + 2) N1
  refine ⟨M_antip, le_max_left _ _, ?_⟩
  intro T E ηTilde Λ p₁ p₂ hp₁ hp₂ hne hη0 hη_inf hΛ_pos hη_o_Λ hom hB_disk hB_near hF_gap hW_dich
  have hN1_le : N1 ≤ M_antip := le_max_right _ _
  -- Helper: witness exists for any `¬(y ≤ z)`
  have hex_wit : ∀ y z : Fin 3 → Fin M_antip, ¬(y ≤ z) →
      ∃ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 ∧ (E z true).supportFn u < (E y false).supportFn u := by
    intro y z hnot
    have hnsub : ¬((E y false).toSet ⊆ (E z true).toSet) := fun hsub =>
      hnot ((hom y z false true).mpr hsub).1
    rw [subset_iff_supportTheta_le] at hnsub
    push Not at hnsub
    rcases hnsub with ⟨θ, hlt⟩
    exact ⟨(cosU T θ, sinU T θ), cosU_sq_add_sinU_sq T θ, hlt⟩
  -- Helper: does `E y false ⊈ E z true` have a witness near `p`?
  let hasWitNear (p : ℝ × ℝ) (y z : Fin 3 → Fin M_antip) : Prop :=
    ∃ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 ∧
      (E z true).supportFn u < (E y false).supportFn u ∧
      IsInfinitesimal (u.1 - ofReal T p.1) ∧ IsInfinitesimal (u.2 - ofReal T p.2)
  -- Helper: `hasWitNear` cannot hold for BOTH `p₁` and `p₂` at the SAME `u`!
  have hp_disj : ∀ u : T.carrier × T.carrier,
      ¬((IsInfinitesimal (u.1 - ofReal T p₁.1) ∧ IsInfinitesimal (u.2 - ofReal T p₁.2)) ∧
        (IsInfinitesimal (u.1 - ofReal T p₂.1) ∧ IsInfinitesimal (u.2 - ofReal T p₂.2))) := by
    rintro u ⟨⟨h1x, h1y⟩, ⟨h2x, h2y⟩⟩
    have hdx : IsInfinitesimal (ofReal T (p₁.1 - p₂.1)) := by
      have : ofReal T (p₁.1 - p₂.1) = (u.1 - ofReal T p₂.1) - (u.1 - ofReal T p₁.1) := by rw [map_sub]; ring
      rw [this]; exact h2x.sub h1x
    have hdy : IsInfinitesimal (ofReal T (p₁.2 - p₂.2)) := by
      have : ofReal T (p₁.2 - p₂.2) = (u.2 - ofReal T p₂.2) - (u.2 - ofReal T p₁.2) := by rw [map_sub]; ring
      rw [this]; exact h2y.sub h1y
    have hx0 : p₁.1 = p₂.1 := by
      by_contra hne'; have hpos : 0 < |p₁.1 - p₂.1| := abs_pos.mpr (sub_ne_zero.mpr hne')
      have hlt := (isInfinitesimal_iff_lt.mp hdx) |p₁.1 - p₂.1| hpos
      rw [ofReal_abs] at hlt; exact lt_irrefl _ hlt
    have hy0 : p₁.2 = p₂.2 := by
      by_contra hne'; have hpos : 0 < |p₁.2 - p₂.2| := abs_pos.mpr (sub_ne_zero.mpr hne')
      have hlt := (isInfinitesimal_iff_lt.mp hdy) |p₁.2 - p₂.2| hpos
      rw [ofReal_abs] at hlt; exact lt_irrefl _ hlt
    exact hne (Prod.ext hx0 hy0)
  -- Helper: given a `[3]^2` slice `G : Fin 3 → Fin 3 → Fin 3 → Fin M_antip` (`G i j` monotone in `i, j`),
  -- if every `G i j` has a witness near `p_a` (`a ∈ {1,2}`) above some `z_a`, a witness near `p_b` (`b ≠ a`) above some `z_b`,
  -- AND every incomparable pair `(i1,j1) ≰ (i2,j2)` witnesses near `p_a`, we get `False`!
  have h_refute_grid33 : ∀ (pa pb : ℝ × ℝ),
      pa.1 ^ 2 + pa.2 ^ 2 = 1 → pb.1 ^ 2 + pb.2 ^ 2 = 1 → pa ≠ pb →
      (∀ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 = 1 → q ≠ pa → q ≠ pb →
        ∃ c_q : ℝ, 0 < c_q ∧
          ofReal T c_q * Λ ≤ 1 - (E (fun _ => ⟨M_antip - 1, by omega⟩) false).supportFn (ofReal T q.1, ofReal T q.2)) →
      ∀ (G : Fin 3 → Fin 3 → (Fin 3 → Fin M_antip)),
        (∀ i1 j1 i2 j2, i1 ≤ i2 → j1 ≤ j2 → G i1 j1 ≤ G i2 j2) →
        (∀ i j, ∃ za, hasWitNear pa (G i j) za) →
        (∀ i j, ∃ zb, hasWitNear pb (G i j) zb) →
        (∀ i1 j1 i2 j2, ¬(i1 ≤ i2 ∧ j1 ≤ j2) → hasWitNear pa (G i1 j1) (G i2 j2)) →
        False := by
    intro pa pb hpa hpb hne_ab hF_ab G hG_mono hGa hGb hG_incomp
    obtain ⟨θ_pre, ρ, C_nd, hρ, hC_pos, hord_m, hdisk_m, hnd_m, hsep_m,
      q_p, q_m, hqp_u, hqm_u, hqp_1, hqp_2, hqm_1, hqm_2, c_gap, hc_gap, hgap_m⟩ :=
      exists_standard_antipodal_map T pa pb hpa hpb hne_ab
    set top : Fin 3 → Fin M_antip := fun _ => ⟨M_antip - 1, by omega⟩
    have hle_top : ∀ x : Fin 3 → Fin M_antip, x ≤ top := fun x j => by change (x j).1 ≤ M_antip - 1; omega
    have hA_disk : ∀ x : Fin 3 → Fin M_antip, (E x false).toSet ⊆ unitDisk2DU T := fun x =>
      ((hom x x false true).mp ⟨le_rfl, Or.inl rfl⟩).trans (hB_disk x)
    let mapE : ∀ (e : ShapeEllipseU T), e.toSet ⊆ unitDisk2DU T → ShapeEllipseU T := fun e he =>
      (boostShapeEllipseU (e.rotate (ofReal T θ_pre)) (ofReal T ρ)
        (by
          have hru : ((unitDisk T).rotate (ofReal T θ_pre)).toSet = unitDisk2DU T := by
            simpa [rotNP, neg_neg] using rotNP_unitDisk (T := T) (-ofReal T θ_pre)
          rw [← hru]; exact (rotate_subset_iff _ _ _).mpr (by rwa [unitDisk_toSet]))
        (by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T hρ)).rotate (piU T / 2)
    let A' : Fin 3 → Fin 3 → ShapeEllipseU T := fun i j => mapE (E (G i j) false) (hA_disk (G i j))
    let B' : Fin 3 → Fin 3 → ShapeEllipseU T := fun i j => mapE (E (G i j) true) (hB_disk (G i j))
    let F' : ShapeEllipseU T := mapE (E top false) (hA_disk top)
    set η' := ofReal T C_nd * ηTilde
    have hη'0 : 0 ≤ η' := mul_nonneg (by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hC_pos.le) hη0
    have hη'_inf : IsInfinitesimal η' := by
      dsimp only [η']; rw [mul_comm]; exact IsInfinitesimal.mul_finite hη_inf (isFinite_ofReal T C_nd)
    have hη'_o_Λ : IsLittleO η' Λ := by
      rw [isLittleO_pos_iff hη'0 hΛ_pos]
      intro C hC
      have h := (isLittleO_pos_iff hη0 hΛ_pos).mp hη_o_Λ (C * C_nd) (mul_pos hC hC_pos)
      dsimp only [η']; rwa [map_mul, mul_assoc] at h
    obtain ⟨c_qp, hc_qp, hF_qp⟩ := hF_ab q_p hqp_u hqp_1 hqp_2
    obtain ⟨c_qm, hc_qm, hF_qm⟩ := hF_ab q_m hqm_u hqm_1 hqm_2
    set c₀ : ℝ := c_gap * min c_qp c_qm
    have hc₀ : 0 < c₀ := mul_pos hc_gap (lt_min hc_qp hc_qm)
    have hF'_west : ofReal T c₀ * Λ ≤ 1 - F'.supportFn (-1, 0) := by
      have h1 := (hgap_m (E top false) (hA_disk top)).1
      have hle : ofReal T c₀ * Λ ≤ ofReal T c_gap * (ofReal T c_qp * Λ) := by
        have hmin : ofReal T (min c_qp c_qm) ≤ ofReal T c_qp := (ofReal_le_iff T).mpr (min_le_left _ _)
        have hcg : 0 ≤ ofReal T c_gap := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hc_gap.le
        dsimp only [c₀]; rw [map_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmin hΛ_pos.le) hcg
      have hcg : 0 ≤ ofReal T c_gap := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hc_gap.le
      exact le_trans hle (le_trans (mul_le_mul_of_nonneg_left hF_qp hcg) h1)
    have hF'_east : ofReal T c₀ * Λ ≤ 1 - F'.supportFn (1, 0) := by
      have h1 := (hgap_m (E top false) (hA_disk top)).2
      have hle : ofReal T c₀ * Λ ≤ ofReal T c_gap * (ofReal T c_qm * Λ) := by
        have hmin : ofReal T (min c_qp c_qm) ≤ ofReal T c_qm := (ofReal_le_iff T).mpr (min_le_right _ _)
        have hcg : 0 ≤ ofReal T c_gap := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hc_gap.le
        dsimp only [c₀]; rw [map_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmin hΛ_pos.le) hcg
      have hcg : 0 ≤ ofReal T c_gap := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr hc_gap.le
      exact le_trans hle (le_trans (mul_le_mul_of_nonneg_left hF_qm hcg) h1)
    set L := ofReal T (c₀ / 8) * Λ
    have hL_pos : 0 < L := mul_pos (by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by linarith)) hΛ_pos
    have hη'_o_L : IsLittleO η' L := by
      rw [isLittleO_pos_iff hη'0 hL_pos]
      intro C hC
      have h := (isLittleO_pos_iff hη'0 hΛ_pos).mp hη'_o_Λ (C / (c₀ / 8)) (div_pos hC (by linarith))
      have hm : ofReal T (c₀ / 8) * ofReal T (C / (c₀ / 8)) = ofReal T C := by
        rw [← map_mul]; field_simp [(show c₀ / 8 ≠ 0 by linarith)]
      have hpos : 0 < ofReal T (c₀ / 8) := by rw [← map_zero (ofReal T)]; exact ofReal_strictMono T (by linarith)
      have hmul := mul_le_mul_of_nonneg_left h hpos.le
      dsimp only [L]; rwa [← mul_assoc, hm] at hmul
    -- For each `(i, j)`, get `θ_x` and quadratic lower bound from `antipodal_contact_strict_convex`
    have h_convex_ij : ∀ i j : Fin 3,
        ∃ θx : T.carrier, IsInfinitesimal θx ∧
          ∀ φ : T.carrier, |φ| ≤ (1 / 4 : T.carrier) →
            npDiff (A' i j) (B' i j) θx + L * (φ - θx) ^ 2 ≤ npDiff (A' i j) (B' i j) φ := by
      intro i j
      obtain ⟨za, ua, hua, hsepa, hna1, hna2⟩ := hGa i j
      obtain ⟨zb, ub, hub, hsepb, hnb1, hnb2⟩ := hGb i j
      obtain ⟨φ1, hφ1_inf, hφ1_lt⟩ := (hsep_m (E (G i j) false) (E za true) (hA_disk _) (hB_disk _)
        ηTilde hη0 hη_inf (hB_near za) ua hua hsepa).1 ⟨hna1, hna2⟩
      obtain ⟨φ2, hφ2_inf, hφ2_lt⟩ := (hsep_m (E (G i j) false) (E zb true) (hA_disk _) (hB_disk _)
        ηTilde hη0 hη_inf (hB_near zb) ub hub hsepb).2 ⟨hnb1, hnb2⟩
      have hA_np : 1 - η' ≤ (A' i j).supportTheta (piU T / 2 + φ1) := by
        have hnd_za := hnd_m (E za true) (hB_disk za) ηTilde hη0 hη_inf (hB_near za) (piU T / 2 + φ1)
        have h1 := (abs_le.mp hnd_za).1
        change (mapE (E za true) (hB_disk za)).supportTheta (piU T / 2 + φ1) < (A' i j).supportTheta (piU T / 2 + φ1) at hφ1_lt
        linarith
      have hA_sp : 1 - η' ≤ (A' i j).supportTheta (-(piU T / 2) + φ2) := by
        have hnd_zb := hnd_m (E zb true) (hB_disk zb) ηTilde hη0 hη_inf (hB_near zb) (-(piU T / 2) + φ2)
        have h1 := (abs_le.mp hnd_zb).1
        change (mapE (E zb true) (hB_disk zb)).supportTheta (-(piU T / 2) + φ2) < (A' i j).supportTheta (-(piU T / 2) + φ2) at hφ2_lt
        linarith
      have hres := antipodal_contact_strict_convex (A' i j) (B' i j) F' η' Λ c₀ hc₀ hη'0 hη'_inf
        hΛ_pos hη'_o_Λ
        ((hord_m (E (G i j) false) (E (G i j) true) (hA_disk (G i j)) (hB_disk (G i j))).mp
          ((hom (G i j) (G i j) false true).mp ⟨le_rfl, Or.inl rfl⟩))
        (hdisk_m (E (G i j) true) (hB_disk (G i j)))
        ((hord_m (E (G i j) false) (E top false) (hA_disk (G i j)) (hA_disk top)).mp
          ((hom (G i j) top false false).mp ⟨hle_top _, Or.inl rfl⟩))
        (hdisk_m (E top false) (hA_disk top))
        (hnd_m (E (G i j) true) (hB_disk _) ηTilde hη0 hη_inf (hB_near _))
        hF'_east hF'_west hφ1_inf hφ2_inf hA_np hA_sp
      rcases hres.2 with ⟨θx, hθx_inf, _, _, hq⟩
      exact ⟨θx, hθx_inf, hq⟩
    choose θx hθx_inf hθx_quad using h_convex_ij
    exact seven_vertex_grid33_contradiction A' B' η' L hη'0 hη'_inf hL_pos hη'_o_L
      (fun i1 j1 i2 j2 hi hj => (hord_m (E (G i1 j1) false) (E (G i2 j2) false) (hA_disk _) (hA_disk _)).mp ((hom _ _ false false).mp ⟨hG_mono i1 j1 i2 j2 hi hj, Or.inl rfl⟩))
      (fun i1 j1 i2 j2 hi hj => (hord_m (E (G i1 j1) true) (E (G i2 j2) true) (hB_disk _) (hB_disk _)).mp ((hom _ _ true true).mp ⟨hG_mono i1 j1 i2 j2 hi hj, Or.inr rfl⟩))
      (fun i j => (hord_m (E (G i j) false) (E (G i j) true) (hA_disk _) (hB_disk _)).mp ((hom _ _ false true).mp ⟨le_rfl, Or.inl rfl⟩))
      (fun i j => hdisk_m (E (G i j) true) (hB_disk _))
      (fun i j => hnd_m (E (G i j) true) (hB_disk _) ηTilde hη0 hη_inf (hB_near _))
      θx hθx_inf hθx_quad
      (fun i1 j1 i2 j2 hnot => by
        obtain ⟨u, hu, hsep, h1, h2⟩ := hG_incomp i1 j1 i2 j2 hnot
        exact (hsep_m _ _ (hA_disk _) (hB_disk _) ηTilde hη0 hη_inf (hB_near _) u hu hsep).1 ⟨h1, h2⟩)
  -- Pass 1: 8-color 2³-boxes in `Fin N1` by `(χ₀, χ₁, χ₂) ∈ Bool³` recording whether crossed-facet `j` witnesses near `p₁`
  let liftPt : (Fin 3 → Fin N1) → (Fin 3 → Fin M_antip) := fun x j => ⟨(x j).1, lt_of_lt_of_le (x j).2 hN1_le⟩
  let col1 : (Fin 3 → Fin N1 × Fin N1) → Fin 8 := fun box =>
    let b0 : ℕ := if hasWitNear p₁ (liftPt fun j => if j = 0 then (box 0).2 else (box j).1)
                                   (liftPt fun j => if j = 0 then (box 0).1 else (box j).2) then 0 else 1
    let b1 : ℕ := if hasWitNear p₁ (liftPt fun j => if j = 1 then (box 1).2 else (box j).1)
                                   (liftPt fun j => if j = 1 then (box 1).1 else (box j).2) then 0 else 1
    let b2 : ℕ := if hasWitNear p₁ (liftPt fun j => if j = 2 then (box 2).2 else (box j).1)
                                   (liftPt fun j => if j = 2 then (box 2).1 else (box j).2) then 0 else 1
    ⟨b0 + 2 * b1 + 4 * b2, by
      have h0 : b0 ≤ 1 := by dsimp only [b0]; split_ifs <;> omega
      have h1 : b1 ≤ 1 := by dsimp only [b1]; split_ifs <;> omega
      have h2 : b2 ≤ 1 := by dsimp only [b2]; split_ifs <;> omega
      omega⟩
  obtain ⟨S1, c1, hS1_mono, hS1_col⟩ := hN1_ramsey col1
  -- Decode the 3 bits `(bit0, bit1, bit2) ∈ {0, 1}³` of `c1`
  let bit : Fin 3 → ℕ := fun j =>
    match j with
    | ⟨0, _⟩ => c1.1 % 2
    | ⟨1, _⟩ => (c1.1 / 2) % 2
    | ⟨2, _⟩ => c1.1 / 4
  have hS1_wit : ∀ (box : Fin 3 → Fin 2 → Fin (max 5 N2)),
      (∀ j, box j 0 < box j 1) →
      ∀ j0 : Fin 3,
        hasWitNear (if bit j0 = 0 then p₁ else p₂)
          (liftPt fun j => S1 j (if j = j0 then box j0 1 else box j 0))
          (liftPt fun j => S1 j (if j = j0 then box j0 0 else box j 1)) := by
    intro box hbox j0
    have hc := hS1_col (fun j => box j 0) (fun j => box j 1) hbox
    set y_pt := liftPt fun j => S1 j (if j = j0 then box j0 1 else box j 0)
    set z_pt := liftPt fun j => S1 j (if j = j0 then box j0 0 else box j 1)
    have hnot_le : ¬(y_pt ≤ z_pt) := by
      intro hle
      have hlt : S1 j0 (box j0 0) < S1 j0 (box j0 1) := hS1_mono j0 (hbox j0)
      have h0 : (y_pt j0).1 ≤ (z_pt j0).1 := hle j0
      simp only [y_pt, z_pt, liftPt, ↓reduceIte] at h0
      exact not_le_of_gt hlt h0
    have hbit_eq : (if hasWitNear p₁ y_pt z_pt then 0 else 1) = bit j0 := by
      have hval : (col1 (fun j => (S1 j (box j 0), S1 j (box j 1)))).1 = c1.1 := congrArg Fin.val hc
      dsimp only [col1] at hval
      have hc1_lt : c1.1 < 8 := c1.2
      have hpt_eq : ∀ k : Fin 3,
          (liftPt fun j => if j = k then S1 k (box k 1) else S1 j (box j 0)) =
            (liftPt fun j => S1 j (if j = k then box k 1 else box j 0)) ∧
          (liftPt fun j => if j = k then S1 k (box k 0) else S1 j (box j 1)) =
            (liftPt fun j => S1 j (if j = k then box k 0 else box j 1)) := fun k => by
        constructor <;> (ext j; by_cases hj : j = k <;> simp [hj, liftPt])
      rw [(hpt_eq 0).1, (hpt_eq 0).2, (hpt_eq 1).1, (hpt_eq 1).2, (hpt_eq 2).1, (hpt_eq 2).2] at hval
      have hj0_cases : j0 = 0 ∨ j0 = 1 ∨ j0 = 2 := by fin_cases j0 <;> simp
      rcases hj0_cases with rfl | rfl | rfl <;> (dsimp only [bit, y_pt, z_pt] at *; split_ifs at hval ⊢ <;> omega)
    by_cases hb : bit j0 = 0
    · simp only [hb, ↓reduceIte]
      by_contra hn; simp only [hn, ↓reduceIte] at hbit_eq; omega
    · simp only [hb, ↓reduceIte]
      obtain ⟨u, hu, hsep⟩ := hex_wit y_pt z_pt hnot_le
      rcases hW_dich y_pt z_pt u hu hsep with h1 | h2
      · exfalso
        have hw1 : hasWitNear p₁ y_pt z_pt := ⟨u, hu, hsep, h1.1, h1.2⟩
        simp only [hw1, ↓reduceIte] at hbit_eq; exact hb hbit_eq.symm
      · exact ⟨u, hu, hsep, h2.1, h2.2⟩
  -- By Pigeonhole on 3 axes in `{0, 1}`, at least two axes share the same bit `maj ∈ {0, 1}`!
  have hpig : ∃ (maj : ℕ) (a0 a1 a2 : Fin 3),
      a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 ∧ bit a0 = maj ∧ bit a1 = maj ∧ (maj = 0 ∨ maj = 1) := by
    have hb0 : bit 0 = 0 ∨ bit 0 = 1 := by dsimp [bit]; omega
    have hb1 : bit 1 = 0 ∨ bit 1 = 1 := by dsimp [bit]; omega
    have hb2 : bit 2 = 0 ∨ bit 2 = 1 := by dsimp [bit]; omega
    rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2
    · exact ⟨0, 0, 1, 2, by decide, by decide, by decide, h0, h1, Or.inl rfl⟩
    · exact ⟨0, 0, 1, 2, by decide, by decide, by decide, h0, h1, Or.inl rfl⟩
    · exact ⟨0, 0, 2, 1, by decide, by decide, by decide, h0, h2, Or.inl rfl⟩
    · exact ⟨1, 1, 2, 0, by decide, by decide, by decide, h1, h2, Or.inr rfl⟩
    · exact ⟨0, 1, 2, 0, by decide, by decide, by decide, h1, h2, Or.inl rfl⟩
    · exact ⟨1, 0, 2, 1, by decide, by decide, by decide, h0, h2, Or.inr rfl⟩
    · exact ⟨1, 0, 1, 2, by decide, by decide, by decide, h0, h1, Or.inr rfl⟩
    · exact ⟨1, 0, 1, 2, by decide, by decide, by decide, h0, h1, Or.inr rfl⟩
  obtain ⟨maj, a0, a1, a2, ha01, ha02, ha12, hba0, hba1, hmaj_01⟩ := hpig
  set pa := if maj = 0 then p₁ else p₂
  set pb := if maj = 0 then p₂ else p₁
  have hpa_u : pa.1 ^ 2 + pa.2 ^ 2 = 1 := by dsimp only [pa]; split_ifs <;> assumption
  have hpb_u : pb.1 ^ 2 + pb.2 ^ 2 = 1 := by dsimp only [pb]; split_ifs <;> assumption
  have hne_ab : pa ≠ pb := by dsimp only [pa, pb]; split_ifs; exact hne; exact hne.symm
  have hF_ab : ∀ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 = 1 → q ≠ pa → q ≠ pb →
      ∃ c_q : ℝ, 0 < c_q ∧
        ofReal T c_q * Λ ≤ 1 - (E (fun _ => ⟨M_antip - 1, by omega⟩) false).supportFn (ofReal T q.1, ofReal T q.2) := by
    intro q hq hq1 hq2; dsimp only [pa, pb] at hq1 hq2; split_ifs at hq1 hq2
    · exact hF_gap q hq hq1 hq2
    · exact hF_gap q hq hq2 hq1
  -- Helper: monotone propagation of `hasWitNear`: if `y₀ ≤ y`, `z ≤ z₀`, and `hasWitNear p y₀ z₀`, then `hasWitNear p y z`!
  have hW_mono : ∀ {p y₀ y z z₀}, y₀ ≤ y → z ≤ z₀ → hasWitNear p y₀ z₀ → hasWitNear p y z := by
    rintro p y₀ y z z₀ hy hz ⟨u, hu, hsep, h1, h2⟩
    have hly := (subset_iff_supportFn_le T _ _).mp ((hom y₀ y false false).mp ⟨hy, Or.inl rfl⟩) u
    have hlz := (subset_iff_supportFn_le T _ _).mp ((hom z z₀ true true).mp ⟨hz, Or.inr rfl⟩) u
    exact ⟨u, hu, by linarith, h1, h2⟩
  have hfin3_third : ∀ (x y z k : Fin 3), x ≠ y → x ≠ z → y ≠ z → k ≠ x → k ≠ y → k = z := by
    intro x y z k h1 h2 h3 h4 h5
    have hx : x.1 < 3 := x.2; have hy : y.1 < 3 := y.2; have hz : z.1 < 3 := z.2; have hk : k.1 < 3 := k.2
    apply Fin.ext
    have n1 : x.1 ≠ y.1 := fun h => h1 (Fin.ext h)
    have n2 : x.1 ≠ z.1 := fun h => h2 (Fin.ext h)
    have n3 : y.1 ≠ z.1 := fun h => h3 (Fin.ext h)
    have n4 : k.1 ≠ x.1 := fun h => h4 (Fin.ext h)
    have n5 : k.1 ≠ y.1 := fun h => h5 (Fin.ext h)
    omega
  -- Helper: given a strict-mono map `idx : Fin 3 → Fin 5 → Fin (max 5 N2)`, build the `[3]^2` slice `G` on axes `(a0, a1)` at `a2 = idx a2 1`
  have h_build_incomp : ∀ (idx : Fin 3 → Fin 5 → Fin (max 5 N2)),
      (∀ j, StrictMono (idx j)) →
      let G : Fin 3 → Fin 3 → (Fin 3 → Fin M_antip) := fun i j k =>
        liftPt (fun k => S1 k (idx k (if k = a0 then ⟨i.1 + 1, by omega⟩ else if k = a1 then ⟨j.1 + 1, by omega⟩ else ⟨1, by omega⟩))) k
      (∀ i1 j1 i2 j2, i1 ≤ i2 → j1 ≤ j2 → G i1 j1 ≤ G i2 j2) ∧
      (∀ i j, ∃ za, hasWitNear pa (G i j) za) ∧
      (∀ i1 j1 i2 j2, ¬(i1 ≤ i2 ∧ j1 ≤ j2) → hasWitNear pa (G i1 j1) (G i2 j2)) := by
    intro idx hidx
    dsimp only
    let G : Fin 3 → Fin 3 → (Fin 3 → Fin M_antip) := fun i j k =>
      liftPt (fun k => S1 k (idx k (if k = a0 then ⟨i.1 + 1, by omega⟩ else if k = a1 then ⟨j.1 + 1, by omega⟩ else ⟨1, by omega⟩))) k
    have hmono : ∀ i1 j1 i2 j2, i1 ≤ i2 → j1 ≤ j2 → G i1 j1 ≤ G i2 j2 := fun i1 j1 i2 j2 hi hj k => by
      dsimp only [G, liftPt]
      have hle : (if k = a0 then (⟨i1.1 + 1, by omega⟩ : Fin 5) else if k = a1 then ⟨j1.1 + 1, by omega⟩ else ⟨1, by omega⟩) ≤
          (if k = a0 then ⟨i2.1 + 1, by omega⟩ else if k = a1 then ⟨j2.1 + 1, by omega⟩ else ⟨1, by omega⟩) := by
        split_ifs <;> simp only [Fin.le_def] <;> omega
      exact (hS1_mono k).monotone ((hidx k).monotone hle)
    have h04 : (⟨0, by omega⟩ : Fin 5) < ⟨4, by omega⟩ := by simp [Fin.lt_def]
    have h_axis0 : ∀ (i1 j1 i2 j2 : Fin 3), i2 < i1 → hasWitNear pa (G i1 j1) (G i2 j2) := by
      intro i1 j1 i2 j2 hlt
      let box : Fin 3 → Fin 2 → Fin (max 5 N2) := fun k b =>
        if k = a0 then idx a0 (if b.1 = 0 then ⟨i2.1 + 1, by omega⟩ else ⟨i1.1 + 1, by omega⟩)
        else if k = a1 then idx a1 (if b.1 = 0 then ⟨0, by omega⟩ else ⟨4, by omega⟩)
        else idx a2 (if b.1 = 0 then ⟨0, by omega⟩ else ⟨4, by omega⟩)
      have hbox : ∀ k, box k 0 < box k 1 := fun k => by
        dsimp only [box]
        by_cases hk0 : k = a0
        · rw [if_pos hk0, if_pos hk0]; simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
          exact hidx a0 (by simp only [Fin.lt_def] at hlt ⊢; omega)
        · by_cases hk1 : k = a1
          · rw [if_neg hk0, if_neg hk0, if_pos hk1, if_pos hk1]; simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
            exact hidx a1 h04
          · rw [if_neg hk0, if_neg hk0, if_neg hk1, if_neg hk1]; simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
            exact hidx a2 h04
      have hw := hS1_wit box hbox a0
      rw [hba0] at hw
      refine hW_mono ?_ ?_ hw
      · intro k; dsimp only [G, liftPt, box]
        by_cases hka0 : k = a0
        · subst hka0; simp
        · by_cases hka1 : k = a1
          · subst hka1; simp only [hka0, ↓reduceIte, Fin.val_zero]
            exact (hS1_mono k).monotone ((hidx k).monotone (by simp [Fin.le_def]))
          · have hka2 : k = a2 := hfin3_third a0 a1 a2 k ha01 ha02 ha12 hka0 hka1
            subst hka2; simp only [hka0, hka1, ↓reduceIte, Fin.val_zero]
            exact (hS1_mono k).monotone ((hidx k).monotone (by simp [Fin.le_def]))
      · intro k; dsimp only [G, liftPt, box]
        by_cases hka0 : k = a0
        · subst hka0; simp
        · by_cases hka1 : k = a1
          · subst hka1; simp only [hka0, ↓reduceIte, Fin.val_one, Nat.one_ne_zero]
            exact (hS1_mono k).monotone ((hidx k).monotone (by simp [Fin.le_def]; omega))
          · have hka2 : k = a2 := hfin3_third a0 a1 a2 k ha01 ha02 ha12 hka0 hka1
            subst hka2; simp only [hka0, hka1, ↓reduceIte, Fin.val_one, Nat.one_ne_zero]
            exact (hS1_mono k).monotone ((hidx k).monotone (by simp [Fin.le_def]))
    have h_axis1 : ∀ (i1 j1 i2 j2 : Fin 3), j2 < j1 → hasWitNear pa (G i1 j1) (G i2 j2) := by
      intro i1 j1 i2 j2 hlt
      let box : Fin 3 → Fin 2 → Fin (max 5 N2) := fun k b =>
        if k = a1 then idx a1 (if b.1 = 0 then ⟨j2.1 + 1, by omega⟩ else ⟨j1.1 + 1, by omega⟩)
        else if k = a0 then idx a0 (if b.1 = 0 then ⟨0, by omega⟩ else ⟨4, by omega⟩)
        else idx a2 (if b.1 = 0 then ⟨0, by omega⟩ else ⟨4, by omega⟩)
      have hbox : ∀ k, box k 0 < box k 1 := fun k => by
        dsimp only [box]
        by_cases hk1 : k = a1
        · rw [if_pos hk1, if_pos hk1]; simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
          exact hidx a1 (by simp only [Fin.lt_def] at hlt ⊢; omega)
        · by_cases hk0 : k = a0
          · rw [if_neg hk1, if_neg hk1, if_pos hk0, if_pos hk0]; simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
            exact hidx a0 h04
          · rw [if_neg hk1, if_neg hk1, if_neg hk0, if_neg hk0]; simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
            exact hidx a2 h04
      have hw := hS1_wit box hbox a1
      rw [hba1] at hw
      refine hW_mono ?_ ?_ hw
      · intro k; dsimp only [G, liftPt, box]
        by_cases hka1 : k = a1
        · subst hka1; simp [ha01.symm]
        · by_cases hka0 : k = a0
          · subst hka0; simp only [hka1, ↓reduceIte, Fin.val_zero]
            exact (hS1_mono k).monotone ((hidx k).monotone (by simp [Fin.le_def]))
          · have hka2 : k = a2 := hfin3_third a0 a1 a2 k ha01 ha02 ha12 hka0 hka1
            subst hka2; simp only [hka0, hka1, ↓reduceIte, Fin.val_zero]
            exact (hS1_mono k).monotone ((hidx k).monotone (by simp [Fin.le_def]))
      · intro k; dsimp only [G, liftPt, box]
        by_cases hka1 : k = a1
        · subst hka1; simp [ha01.symm]
        · by_cases hka0 : k = a0
          · subst hka0; simp only [hka1, ↓reduceIte, Fin.val_one, Nat.one_ne_zero]
            exact (hS1_mono k).monotone ((hidx k).monotone (by simp [Fin.le_def]; omega))
          · have hka2 : k = a2 := hfin3_third a0 a1 a2 k ha01 ha02 ha12 hka0 hka1
            subst hka2; simp only [hka0, hka1, ↓reduceIte, Fin.val_one, Nat.one_ne_zero]
            exact (hS1_mono k).monotone ((hidx k).monotone (by simp [Fin.le_def]))
    refine ⟨hmono, fun i j => ?_, fun i1 j1 i2 j2 hnot => ?_⟩
    · -- Witness near `pa` for every `G i j` using box `[0, i+1] × [0, 4] × [0, 4]` along `a0`!
      let box : Fin 3 → Fin 2 → Fin (max 5 N2) := fun k b =>
        if k = a0 then idx a0 (if b.1 = 0 then ⟨0, by omega⟩ else ⟨i.1 + 1, by omega⟩)
        else if k = a1 then idx a1 (if b.1 = 0 then ⟨0, by omega⟩ else ⟨4, by omega⟩)
        else idx a2 (if b.1 = 0 then ⟨0, by omega⟩ else ⟨4, by omega⟩)
      have hbox : ∀ k, box k 0 < box k 1 := fun k => by
        dsimp only [box]
        by_cases hk0 : k = a0
        · rw [if_pos hk0, if_pos hk0]; simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
          exact hidx a0 (by simp only [Fin.lt_def]; omega)
        · by_cases hk1 : k = a1
          · rw [if_neg hk0, if_neg hk0, if_pos hk1, if_pos hk1]; simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
            exact hidx a1 h04
          · rw [if_neg hk0, if_neg hk0, if_neg hk1, if_neg hk1]; simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
            exact hidx a2 h04
      have hw := hS1_wit box hbox a0
      rw [hba0] at hw
      refine ⟨_, hW_mono ?_ le_rfl hw⟩
      intro k; dsimp only [G, liftPt, box]
      by_cases hka0 : k = a0
      · subst hka0; simp
      · by_cases hka1 : k = a1
        · subst hka1; simp only [hka0, ↓reduceIte, Fin.val_zero]
          exact (hS1_mono k).monotone ((hidx k).monotone (by simp [Fin.le_def]))
        · have hka2 : k = a2 := hfin3_third a0 a1 a2 k ha01 ha02 ha12 hka0 hka1
          subst hka2; simp only [hka0, hka1, ↓reduceIte, Fin.val_zero]
          exact (hS1_mono k).monotone ((hidx k).monotone (by simp [Fin.le_def]))
    · by_cases hi : i2 < i1
      · exact h_axis0 i1 j1 i2 j2 hi
      · have hj : j2 < j1 := by
          push Not at hi; by_contra hj'; push Not at hj'; exact hnot ⟨hi, hj'⟩
        exact h_axis1 i1 j1 i2 j2 hj
  -- Case 1: `bit a2 ≠ maj` -> immediate 7-vertex contradiction on `idx k t = ⟨t.1, _⟩`!
  by_cases hba2 : bit a2 ≠ maj
  · exfalso
    let idx : Fin 3 → Fin 5 → Fin (max 5 N2) := fun _ t => ⟨t.1, lt_of_lt_of_le t.2 (le_max_left 5 N2)⟩
    have hidx : ∀ j, StrictMono (idx j) := fun _ _ _ h => h
    obtain ⟨hmono, hGa, hG_incomp⟩ := h_build_incomp idx hidx
    refine h_refute_grid33 pa pb hpa_u hpb_u hne_ab hF_ab _ hmono hGa (fun i j => ?_) hG_incomp
    -- Use `a2`-crossed facet box `[0, 4] × [0, 4] × [0, 1]` to get witness near `pb`!
    let box : Fin 3 → Fin 2 → Fin (max 5 N2) := fun k b =>
      if k = a2 then idx a2 (if b.1 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩)
      else idx k (if b.1 = 0 then ⟨0, by omega⟩ else ⟨4, by omega⟩)
    have h01 : (⟨0, by omega⟩ : Fin 5) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
    have h04' : (⟨0, by omega⟩ : Fin 5) < ⟨4, by omega⟩ := by simp [Fin.lt_def]
    have hbox : ∀ k, box k 0 < box k 1 := fun k => by
      dsimp only [box]
      by_cases hk2 : k = a2
      · rw [if_pos hk2, if_pos hk2]; simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]; exact hidx a2 h01
      · rw [if_neg hk2, if_neg hk2]; simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]; exact hidx k h04'
    have hw := hS1_wit box hbox a2
    have hpb_eq : (if bit a2 = 0 then p₁ else p₂) = pb := by
      have hb2 : bit a2 = 0 ∨ bit a2 = 1 := by fin_cases a2 <;> (dsimp [bit]; omega)
      dsimp only [pb]
      rcases hmaj_01 with hmaj | hmaj <;> rcases hb2 with h | h <;>
        (rw [hmaj, h] at hba2 ⊢; try exact absurd rfl hba2) <;>
        simp only [↓reduceIte, Nat.one_ne_zero, Nat.zero_ne_one]
    rw [hpb_eq] at hw
    refine ⟨_, hW_mono ?_ le_rfl hw⟩
    intro k; dsimp only [liftPt, box]
    by_cases hka2 : k = a2
    · subst hka2; simp [ha02.symm, ha12.symm]
    · simp only [hka2, ↓reduceIte, Fin.val_zero]
      exact (hS1_mono k).monotone ((hidx k).monotone (by split_ifs <;> simp [Fin.le_def]))
  · -- Case 2: `bit a2 = maj` -> Run Pass 2 (2-color `2³`-boxes in `Fin N2` by main-diagonal witness near `pb`)!
    push Not at hba2
    let emb2 : Fin N2 → Fin (max 5 N2) := fun t => ⟨t.1, lt_of_lt_of_le t.2 (le_max_right 5 N2)⟩
    let col2 : (Fin 3 → Fin N2 × Fin N2) → Fin 2 := fun box =>
      if hasWitNear pb (liftPt fun j => S1 j (emb2 (box j).2))
                       (liftPt fun j => S1 j (emb2 (box j).1)) then 1 else 0
    obtain ⟨S2, c2, hS2_mono, hS2_col⟩ := hN2_ramsey col2
    by_cases hc2 : c2.1 = 1
    · -- Antipodal-witnessing monochromatic `H2` -> 7-vertex contradiction on first 5 indices of `S2`!
      exfalso
      let idx : Fin 3 → Fin 5 → Fin (max 5 N2) := fun k t =>
        emb2 (S2 k ⟨t.1, lt_of_lt_of_le t.2 (le_max_left 5 (m_core + 2))⟩)
      have hidx : ∀ k, StrictMono (idx k) := fun k _ _ h => hS2_mono k h
      obtain ⟨hmono, hGa, hG_incomp⟩ := h_build_incomp idx hidx
      refine h_refute_grid33 pa pb hpa_u hpb_u hne_ab hF_ab _ hmono hGa (fun i j => ?_) hG_incomp
      -- Main diagonal box `[0, i+1] × [0, j+1] × [0, 1]` witnesses near `pb`!
      let box : Fin 3 → Fin 2 → Fin (max 5 (m_core + 2)) := fun k b =>
        if b.1 = 0 then ⟨0, by omega⟩
        else if k = a0 then ⟨i.1 + 1, by omega⟩
        else if k = a1 then ⟨j.1 + 1, by omega⟩
        else ⟨1, by omega⟩
      have hbox : ∀ k, box k 0 < box k 1 := fun k => by
        dsimp only [box]; simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
        split_ifs <;> simp only [Fin.lt_def] <;> omega
      have hcol := hS2_col (fun k => box k 0) (fun k => box k 1) hbox
      have hval : (col2 (fun k => (S2 k (box k 0), S2 k (box k 1)))).1 = 1 := by rw [hcol, hc2]
      dsimp only [col2] at hval
      have hwb : hasWitNear pb (liftPt fun k => S1 k (emb2 (S2 k (box k 1))))
                               (liftPt fun k => S1 k (emb2 (S2 k (box k 0)))) := by
        by_contra hn; simp only [hn, ↓reduceIte] at hval; omega
      refine ⟨_, hW_mono ?_ le_rfl hwb⟩
      intro k; dsimp only [liftPt, idx, box]
      simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
      split_ifs <;> exact le_rfl
    · -- Antipodal-free monochromatic `H2`! Extract contiguous `H^\star` of side `m_core` strictly inside `S2`!
      have hc2_0 : c2.1 = 0 := by omega
      let a_lo : Fin 3 → Fin (max 5 (m_core + 2)) := fun _ => ⟨0, by omega⟩
      let b_hi : Fin 3 → Fin (max 5 (m_core + 2)) := fun _ => ⟨m_core + 1, by omega⟩
      have hab : ∀ k, a_lo k < b_hi k := fun _ => by simp only [a_lo, b_hi, Fin.lt_def]; omega
      have hcol := hS2_col a_lo b_hi hab
      have hval : (col2 (fun k => (S2 k (a_lo k), S2 k (b_hi k)))).1 = 0 := by rw [hcol, hc2_0]
      dsimp only [col2] at hval
      have hno_pb : ¬hasWitNear pb (liftPt fun k => S1 k (emb2 (S2 k (b_hi k))))
                                   (liftPt fun k => S1 k (emb2 (S2 k (a_lo k)))) := by
        intro hw; simp only [hw, ↓reduceIte] at hval; omega
      -- Since `S1 k ∘ emb2 ∘ S2 k` is strictly monotone on `0..m_core+1`, `S1 k (emb2 (S2 k 0)) + m_core + 1 ≤ S1 k (emb2 (S2 k (m_core+1)))`!
      have hgap_idx : ∀ k : Fin 3,
          (S1 k (emb2 (S2 k (a_lo k)))).1 + 1 + m_core ≤ (S1 k (emb2 (S2 k (b_hi k)))).1 := by
        intro k
        have hstrict : StrictMono (fun t : Fin (m_core + 2) =>
            (S1 k (emb2 (S2 k ⟨t.1, lt_of_lt_of_le t.2 (le_max_right 5 (m_core + 2))⟩))).1) := by
          intro x y hxy
          exact hS1_mono k (hS2_mono k (by show x.1 < y.1; exact hxy))
        have hstep : ∀ n : ℕ, (hn : n < m_core + 2) →
            (S1 k (emb2 (S2 k (a_lo k)))).1 + n ≤
              (S1 k (emb2 (S2 k ⟨n, lt_of_lt_of_le hn (le_max_right 5 (m_core + 2))⟩))).1 := by
          intro n
          induction n with
          | zero => intro _; simp [a_lo]
          | succ n ih =>
            intro hn
            have h1 := ih (by omega)
            have h2 := hstrict (a := ⟨n, by omega⟩) (b := ⟨n + 1, hn⟩) (by show n < n + 1; omega)
            dsimp only at h2; omega
        have := hstep (m_core + 1) (by omega)
        dsimp only [b_hi] at *; omega
      let off : Fin 3 → ℕ := fun k => (S1 k (emb2 (S2 k (a_lo k)))).1 + 1
      refine ⟨pa, off, ?_, fun k => ?_, ?_⟩
      · dsimp only [pa]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
      · have h1 := hgap_idx k
        have h2 := (S1 k (emb2 (S2 k (b_hi k)))).2
        dsimp only [off]; omega
      · intro y z hy hz u hu hsep
        have hy_le : y ≤ liftPt (fun k => S1 k (emb2 (S2 k (b_hi k)))) := fun k => by
          have h1 := hy k; have h2 := hgap_idx k; dsimp only [off, liftPt] at *; simp only [Fin.le_def]; omega
        have hz_ge : liftPt (fun k => S1 k (emb2 (S2 k (a_lo k)))) ≤ z := fun k => by
          have h1 := hz k; dsimp only [off, liftPt] at *; simp only [Fin.le_def]; omega
        rcases hW_dich y z u hu hsep with h1 | h2
        · dsimp only [pa, pb] at hno_pb ⊢
          by_cases hm0 : maj = 0
          · rw [if_pos hm0]; exact h1
          · exfalso; rw [if_neg hm0] at hno_pb
            exact hno_pb (hW_mono hy_le hz_ge ⟨u, hu, hsep, h1.1, h1.2⟩)
        · dsimp only [pa, pb] at hno_pb ⊢
          by_cases hm0 : maj = 0
          · exfalso; rw [if_pos hm0] at hno_pb
            exact hno_pb (hW_mono hy_le hz_ge ⟨u, hu, hsep, h2.1, h2.2⟩)
          · rw [if_neg hm0]; exact h2

end EllipseOrders
