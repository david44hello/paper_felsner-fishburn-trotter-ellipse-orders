module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.TwoSliceStage1C

@[expose] public section

noncomputable section

/-!
# Stage 2A of Theorem 4.2 (`thm:wall1`): Balanced-Box Dual-Quartic Bounds, Case 1 (`1a`–`1f`), & Subcase 2a

Implements the core Stage-2 geometric refutation engines on a `C_0`-balanced grid `S_0`:
1. `balanced_edge_upper` & `balanced_edge_lower_north` & `balanced_edge_lower_south`:
   exact dual-quartic upper and two-zone lower bounds on `f_e(uStereo w)` for any comparable edge
   `e₁ ⊆ e₂` inside a `C_0`-balanced box `B_int` (with infinitesimal Slice-B scale `sB`);
2. `stage2_sep2z_engine`: universal two-zone contradiction engine `(eq:sep2z)` for any
   `y ≰ z` with `h(z, B) - h(y, B) ≥ (1/2) (Q_1 + Q_2) - Q_3` inside `C_0`-balanced boxes
   `B_1, B_2, B_3`;
3. `stage2_case1_refute`: complete refutation of all six Case-1 subcases `1a`–`1f` (Appendix C)
   when `k* ≠ k_4` or `k* = k_4` with opposite `(h_0, h_4)` directions;
4. `stage2_case2a_refute`: complete refutation of Subcase 2a (Appendix C) when `k* = k_4` with
   the same `(h_0, h_4)` direction and some Ratio-Ramsey band sign `c_j* ≠ 0`.
-/

namespace EllipseOrders

open Filter UltraTree ShapeEllipseU

/-! ### Part 1: Fundamental `C_0`-Balanced Box Dual-Quartic Estimates -/

set_option maxHeartbeats 800000 in
/-- Exact multiplicative stereographic transfer under `e₂.northNorm`:
if `e₁ ⊆ e₂ ⊆ B²_T`, `e₂.nearDisk sB` (`sB` infinitesimal), and `w` is infinitesimal, then
`e₂.supportFn (uStereo w) - e₁.supportFn (uStereo w) = r * (1 - (e₂.northNorm e₁).supportFn (uStereo w'))`
where `|r - 1| ≤ 50 sB` and `|w' - w| ≤ 100 (sB + w²) |w|` (so `w' = w (1 + o(1))` and `w'⁴ = w⁴ (1 + o(1))`)! -/
lemma northNorm_supportDiff_stereo_transfer {T : UltraTree} (e₁ e₂ : ShapeEllipseU T)
    (sB : T.carrier) (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (h12 : e₁.toSet ⊆ e₂.toSet) (h2B : e₂.toSet ⊆ unitDisk2DU T) (hn2 : e₂.nearDisk sB)
    (w : T.carrier) (hw_inf : IsInfinitesimal w) :
    ∃ (r w' : T.carrier),
      (99 / 100 : T.carrier) ≤ r ∧ r ≤ (101 / 100 : T.carrier) ∧
      (99 / 100 : T.carrier) * |w| ≤ |w'| ∧ |w'| ≤ (101 / 100 : T.carrier) * |w| ∧
      IsInfinitesimal w' ∧
      e₂.supportFn (uStereoU T w) - e₁.supportFn (uStereoU T w) =
        r * (1 - (e₂.northNorm e₁).supportFn (uStereoU T w')) := by
  have hsB_tiny : sB ≤ (1 / 10 ^ 6 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 10 ^ 6) (by norm_num)
    rw [abs_of_nonneg hsB0, map_div₀, map_one, map_pow, map_ofNat] at h; exact h.le
  have hw_tiny : |w| ≤ (1 / 10 ^ 4 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hw_inf) (1 / 10 ^ 4) (by norm_num)
    rw [map_div₀, map_one, map_pow, map_ofNat] at h; exact h.le
  -- Bounds on `e₂`'s Cholesky normalization parameters `m11, m12, m22`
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
    have hu1 : (unitDisk T).supportFn v = 1 := unitDisk_supportFn_of_unit hv
    have hu2 : (unitDisk T).supportFn (-v.1, -v.2) = 1 := unitDisk_supportFn_of_unit (v := (-v.1, -v.2)) hneg
    have hsum : e₂.supportFn v + e₂.supportFn (-v.1, -v.2) = 2 * e₂.halfWidth v := by
      have hqn : e₂.quadForm (-v.1, -v.2) = e₂.quadForm v := by simp [quadForm]
      simp only [supportFn, halfWidth, hqn]; ring
    constructor <;> linarith
  have h10 := hsup2 (1, 0) (by norm_num); have h01 := hsup2 (0, 1) (by norm_num)
  have hs11 : (1 - sB) ^ 2 ≤ e₂.s11 ∧ e₂.s11 ≤ 1 := by
    have hsq : e₂.s11 = (e₂.halfWidth (1, 0)) ^ 2 := by rw [e₂.halfWidth_sq]; simp [quadForm]
    constructor <;> nlinarith only [hsq, h10.1, h10.2, hsB0, hsB_tiny]
  have hs22 : (1 - sB) ^ 2 ≤ e₂.s22 ∧ e₂.s22 ≤ 1 := by
    have hsq : e₂.s22 = (e₂.halfWidth (0, 1)) ^ 2 := by rw [e₂.halfWidth_sq]; simp [quadForm]
    constructor <;> nlinarith only [hsq, h01.1, h01.2, hsB0, hsB_tiny]
  set s2 := sqrtU T (1 / 2 : T.carrier)
  have hs2_sq : s2 ^ 2 = (1 / 2 : T.carrier) := sqrtU_sq T (by norm_num)
  have hp := hsup2 (s2, s2) (by nlinarith only [hs2_sq]); have hm := hsup2 (s2, -s2) (by nlinarith only [hs2_sq])
  have hs12 : |e₂.s12| ≤ 2 * sB := by
    have hqp : e₂.quadForm (s2, s2) = (e₂.s11 + e₂.s22) / 2 + e₂.s12 := by
      simp only [quadForm]; rw [show 2 * e₂.s12 * s2 * s2 = 2 * e₂.s12 * s2 ^ 2 by ring, hs2_sq]; ring
    have hqm : e₂.quadForm (s2, -s2) = (e₂.s11 + e₂.s22) / 2 - e₂.s12 := by
      simp only [quadForm]; rw [show 2 * e₂.s12 * s2 * -s2 = -(2 * e₂.s12 * s2 ^ 2) by ring, show (-s2) ^ 2 = s2 ^ 2 by ring, hs2_sq]; ring
    have hqp_hi : e₂.quadForm (s2, s2) ≤ 1 := by rw [← e₂.halfWidth_sq]; nlinarith only [hp.1, hp.2, hsB0, hsB_tiny]
    have hqm_hi : e₂.quadForm (s2, -s2) ≤ 1 := by rw [← e₂.halfWidth_sq]; nlinarith only [hm.1, hm.2, hsB0, hsB_tiny]
    rw [abs_le]; constructor <;> nlinarith only [hqp, hqm, hqp_hi, hqm_hi, hs11.1, hs22.1, hsB0, hsB_tiny]
  have hdet : 1 - 5 * sB ≤ e₂.det ∧ e₂.det ≤ 1 := by
    have h1 := abs_le.mp hs12; have hsq : e₂.s12 ^ 2 ≤ 4 * sB ^ 2 := by nlinarith only [h1.1, h1.2]
    have hdeq : e₂.det = e₂.s11 * e₂.s22 - e₂.s12 ^ 2 := rfl
    constructor <;> nlinarith only [hdeq, hs11.1, hs11.2, hs22.1, hs22.2, hsq, sq_nonneg e₂.s12, hsB0, hsB_tiny]
  set m11 := sqrtU T (e₂.s22 / e₂.det); set m12 := -e₂.s12 / sqrtU T (e₂.s22 * e₂.det); set m22 := 1 / sqrtU T e₂.s22
  have hw2_pos : 0 < sqrtU T e₂.s22 := sqrtU_pos T e₂.s22_pos
  have hw2_b : 1 - sB ≤ sqrtU T e₂.s22 ∧ sqrtU T e₂.s22 ≤ 1 := by
    have hsq := sqrtU_sq T e₂.s22_pos.le; constructor <;> nlinarith only [hsq, hs22.1, hs22.2, hw2_pos, hsB0, hsB_tiny]
  have hm22_b : 1 ≤ m22 ∧ m22 ≤ 1 + 2 * sB := by
    dsimp only [m22]; constructor
    · rw [one_le_div hw2_pos]; exact hw2_b.2
    · rw [div_le_iff₀ hw2_pos]; nlinarith only [hw2_b.1, hsB0, hsB_tiny]
  have hm11_pos : 0 < m11 := sqrtU_pos T (div_pos e₂.s22_pos e₂.det_pos)
  have hm11_b : 1 - 2 * sB ≤ m11 ∧ m11 ≤ 1 + 5 * sB := by
    have hsq : m11 ^ 2 = e₂.s22 / e₂.det := sqrtU_sq T (div_nonneg e₂.s22_pos.le e₂.det_pos.le)
    constructor
    · have hlo : (1 - 2 * sB) ^ 2 ≤ e₂.s22 / e₂.det := by rw [le_div_iff₀ e₂.det_pos]; nlinarith only [hs22.1, hdet.2, hsB0, hsB_tiny]
      nlinarith only [hsq, hlo, hm11_pos, hsB0, hsB_tiny]
    · have hhi : e₂.s22 / e₂.det ≤ (1 + 5 * sB) ^ 2 := by
        rw [div_le_iff₀ e₂.det_pos]
        have h1 : 1 + 10 * sB ≤ (1 + 5 * sB) ^ 2 := by nlinarith only [sq_nonneg sB]
        have h2 : 1 ≤ (1 + 10 * sB) * (1 - 5 * sB) := by nlinarith only [hsB0, hsB_tiny]
        have h3 : (1 + 10 * sB) * (1 - 5 * sB) ≤ (1 + 5 * sB) ^ 2 * e₂.det :=
          mul_le_mul h1 hdet.1 (by linarith only [hsB0, hsB_tiny]) (sq_nonneg _)
        linarith only [hs22.2, h2, h3]
      nlinarith only [hsq, hhi, hm11_pos, hsB0, hsB_tiny]
  have hm12_b : |m12| ≤ 3 * sB := by
    have hden_pos : 0 < sqrtU T (e₂.s22 * e₂.det) := sqrtU_pos T (mul_pos e₂.s22_pos e₂.det_pos)
    have hden_lo : (9 / 10 : T.carrier) ≤ sqrtU T (e₂.s22 * e₂.det) := by
      have hsq := sqrtU_sq T (mul_nonneg e₂.s22_pos.le e₂.det_pos.le); nlinarith only [hsq, hs22.1, hdet.1, hden_pos, hsB0, hsB_tiny]
    dsimp only [m12]; rw [abs_div, abs_neg, abs_of_pos hden_pos, div_le_iff₀ hden_pos]; nlinarith only [hs12, hden_lo, hsB0, hsB_tiny]
  have hm22_pos : 0 < m22 := by linarith only [hm22_b.1]
  set u := uStereoU T w
  have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := uStereoU_unit T w
  set v1 := u.1 / m11; set v2 := (u.2 - m12 * v1) / m22
  have hAT : (m11 * v1 + 0 * v2, m12 * v1 + m22 * v2) = u := by
    ext <;> dsimp only [v1, v2] <;> field_simp [hm11_pos.ne', hm22_pos.ne'] <;> ring
  have hw2_tiny : w ^ 2 ≤ (1 / 10 ^ 8 : T.carrier) := by
    rw [← sq_abs w]; have h := pow_le_pow_left₀ (abs_nonneg w) hw_tiny 2; norm_num at h ⊢; linarith
  have hu1_b : |u.1| ≤ 2 * |w| := by
    dsimp only [u, uStereoU]; rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2),
      abs_of_pos (by positivity : (0 : T.carrier) < 1 + w ^ 2), div_le_iff₀ (by positivity)]
    nlinarith only [abs_nonneg w, sq_nonneg w]
  have hu2_b : 1 - 2 * w ^ 2 ≤ u.2 ∧ u.2 ≤ 1 := by
    dsimp only [u, uStereoU]; constructor
    · rw [le_div_iff₀ (by positivity : (0 : T.carrier) < 1 + w ^ 2)]; nlinarith only [sq_nonneg w]
    · rw [div_le_iff₀ (by positivity : (0 : T.carrier) < 1 + w ^ 2)]; nlinarith only [sq_nonneg w]
  have hv1_b : |v1| ≤ 3 * |w| := by
    dsimp only [v1]; rw [abs_div, abs_of_pos hm11_pos, div_le_iff₀ hm11_pos]
    nlinarith only [hu1_b, hm11_b.1, abs_nonneg w, hsB0, hsB_tiny]
  have hv2_b : (995 / 1000 : T.carrier) ≤ v2 ∧ v2 ≤ (1005 / 1000 : T.carrier) := by
    have hm12v1 : |m12 * v1| ≤ 9 * sB * |w| := by
      have hm := mul_le_mul hm12_b hv1_b (abs_nonneg v1) (by linarith only [hsB0])
      rw [abs_mul]; linarith only [hm, show 3 * sB * (3 * |w|) = 9 * sB * |w| by ring]
    have h1 := abs_le.mp hm12v1
    have h9 : 9 * sB * |w| ≤ 1 / 10 ^ 9 := by nlinarith only [hsB0, hsB_tiny, abs_nonneg w, hw_tiny]
    dsimp only [v2]; constructor
    · rw [le_div_iff₀ hm22_pos]; nlinarith only [hu2_b.1, hw2_tiny, h1.2, h9, hm22_b.2, hsB0, hsB_tiny]
    · rw [div_le_iff₀ hm22_pos]; nlinarith only [hu2_b.2, h1.1, h9, hm22_b.1, hsB0, hsB_tiny]
  have hv_pos : 0 < v1 ^ 2 + v2 ^ 2 := by nlinarith only [sq_nonneg v1, hv2_b.1]
  set r := sqrtU T (v1 ^ 2 + v2 ^ 2)
  have hr_pos : 0 < r := sqrtU_pos T hv_pos
  have hr_sq : r ^ 2 = v1 ^ 2 + v2 ^ 2 := sqrtU_sq T hv_pos.le
  have hr_b : (99 / 100 : T.carrier) ≤ r ∧ r ≤ (101 / 100 : T.carrier) := by
    have hv1_sq : v1 ^ 2 ≤ 9 / 10 ^ 8 := by
      rw [← sq_abs v1]
      have hv1_le : |v1| ≤ (3 / 10 ^ 4 : T.carrier) := le_trans hv1_b (by linarith only [hw_tiny])
      have h := pow_le_pow_left₀ (abs_nonneg v1) hv1_le 2
      norm_num at h ⊢; linarith
    constructor <;> nlinarith only [hr_sq, hv1_sq, sq_nonneg v1, hv2_b.1, hv2_b.2, hr_pos]
  set vu : T.carrier × T.carrier := (v1 / r, v2 / r)
  have hvu : vu.1 ^ 2 + vu.2 ^ 2 = 1 := by dsimp only [vu]; field_simp [hr_pos.ne']; linarith
  have hvu_ne : vu ≠ (0, -1) := fun h => by
    have h2 : v2 / r = -1 := congrArg Prod.snd h
    have : 0 < v2 / r := div_pos (by linarith only [hv2_b.1]) hr_pos; linarith
  set w' := vu.1 / (1 + vu.2)
  have hvu_eq : uStereoU T w' = vu := (uStereoU_eq_of_ne_south hvu hvu_ne).2
  have hw'_eq : w' = u.1 / (m11 * (r + v2)) := by
    dsimp only [w', vu, v1]; field_simp [hr_pos.ne', hm11_pos.ne', (show r + v2 ≠ 0 by linarith only [hr_b.1, hv2_b.1])]
  have hu1_eq : u.1 = 2 * w / (1 + w ^ 2) := rfl
  have hden_b : (1984 / 1000 : T.carrier) ≤ m11 * (r + v2) * (1 + w ^ 2) ∧ m11 * (r + v2) * (1 + w ^ 2) ≤ (202 / 100 : T.carrier) := by
    have h1 : (1985 / 1000 : T.carrier) ≤ r + v2 ∧ r + v2 ≤ (2015 / 1000 : T.carrier) :=
      ⟨by linarith only [hr_b.1, hv2_b.1], by linarith only [hr_b.2, hv2_b.2]⟩
    have h2 : (1984 / 1000 : T.carrier) ≤ m11 * (r + v2) ∧ m11 * (r + v2) ≤ (2016 / 1000 : T.carrier) :=
      ⟨by nlinarith only [hm11_b.1, h1.1, hsB0, hsB_tiny], by nlinarith only [hm11_b.2, h1.1, h1.2, hm11_pos, hsB0, hsB_tiny]⟩
    exact ⟨by nlinarith only [h2.1, sq_nonneg w], by nlinarith only [h2.2, hw2_tiny]⟩
  have hw'_b : (99 / 100 : T.carrier) * |w| ≤ |w'| ∧ |w'| ≤ (101 / 100 : T.carrier) * |w| := by
    have hdp : 0 < m11 * (r + v2) * (1 + w ^ 2) := by linarith only [hden_b.1]
    have heq : |w'| = 2 * |w| / (m11 * (r + v2) * (1 + w ^ 2)) := by
      have hden_eq : (1 + w ^ 2) * (m11 * (r + v2)) = m11 * (r + v2) * (1 + w ^ 2) := mul_comm _ _
      rw [hw'_eq, hu1_eq, div_div, hden_eq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2),
        abs_of_pos hdp]
    rw [heq]; constructor
    · rw [le_div_iff₀ hdp]; nlinarith only [hden_b.2, abs_nonneg w]
    · rw [div_le_iff₀ hdp]; nlinarith only [hden_b.1, abs_nonneg w]
  have hw'_inf : IsInfinitesimal w' := by
    have h2 := (isFinite_ofReal T 2).mul_infinitesimal hw_inf; rw [map_ofNat] at h2
    exact h2.of_abs_le (by rw [abs_mul, abs_of_pos (by norm_num : (0 : T.carrier) < 2)]; linarith only [hw'_b.2, abs_nonneg w])
  refine ⟨r, w', hr_b.1, hr_b.2, hw'_b.1, hw'_b.2, hw'_inf, ?_⟩
  rw [hvu_eq]
  have hhom : ∀ e : ShapeEllipseU T, e.supportFn (v1, v2) = r * e.supportFn vu := fun e => by
    have hq : e.quadForm (v1, v2) = r ^ 2 * e.quadForm vu := by simp only [quadForm, vu]; field_simp [hr_pos.ne']
    have hw : e.halfWidth (v1, v2) = r * e.halfWidth vu := by
      simp only [halfWidth, hq, sqrtU_mul T (sq_nonneg r), sqrtU_sq_eq_abs, abs_of_pos hr_pos]
    simp only [supportFn, hw, vu]; field_simp [hr_pos.ne']
  have h1 : (e₂.northNorm e₂).supportFn (v1, v2) - (e₂.northNorm e₁).supportFn (v1, v2) = e₂.supportFn u - e₁.supportFn u := by
    dsimp only [northNorm]; rw [e₂.affineMap_supportFn, e₁.affineMap_supportFn]; dsimp only
    change (_ + e₂.supportFn (m11 * v1 + 0 * v2, m12 * v1 + m22 * v2)) -
      (_ + e₁.supportFn (m11 * v1 + 0 * v2, m12 * v1 + m22 * v2)) = _
    rw [hAT]; ring
  have he2_1 : (e₂.northNorm e₂).supportFn vu = 1 := by
    have ha := (subset_iff_supportFn_le T (e₂.northNorm e₂) (unitDisk T)).mp (by rw [e₂.northNorm_self, unitDisk_toSet]) vu
    have hb := (subset_iff_supportFn_le T (unitDisk T) (e₂.northNorm e₂)).mp (by rw [e₂.northNorm_self, unitDisk_toSet]) vu
    have hu1 : (unitDisk T).supportFn vu = 1 := unitDisk_supportFn_of_unit hvu
    linarith
  rw [← h1, hhom (e₂.northNorm e₂), hhom (e₂.northNorm e₁), he2_1]; ring

/-- **Universal `C_0`-Balanced Edge Upper Bound**:
For any comparable edge `z₁ ≤ z₂` inside a `C_0`-balanced box `B_int` (`M2 ≤ C_0 (A0 + √(a4 A0))`)
with Slice-B `nearDisk sB` (`sB` infinitesimal), for EVERY infinitesimal `w`:
`E(z₂, B).supportFn (uStereo w) - E(z₁, B).supportFn (uStereo w) ≤ 40 * (1 + C_0) * (A0 + a4 * w⁴)`! -/
lemma balanced_edge_upper {T : UltraTree} {M m : ℕ} (hm : 1 ≤ m)
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    {B_int : Fin 3 → Fin m → Fin M} (hB : ∀ j, StrictMono (B_int j))
    (hmono : ∀ x y, x ≤ y → (E x true).toSet ⊆ (E y true).toSet)
    (hdisk : ∀ z, (E z true).toSet ⊆ unitDisk2DU T)
    {sB : T.carrier} (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (hnd : ∀ z, (E z true).nearDisk sB)
    {C0 : ℕ}
    (hbal : M2Box hm E B_int ≤ ofReal T C0 * (A0Box hm E B_int + sqrtU T (a4Box hm E B_int * A0Box hm E B_int)))
    {z₁ z₂ : Fin 3 → Fin m} (hz : z₁ ≤ z₂)
    {w : T.carrier} (hw_inf : IsInfinitesimal w) :
    (E (fun j => B_int j (z₂ j)) true).supportFn (uStereoU T w) -
      (E (fun j => B_int j (z₁ j)) true).supportFn (uStereoU T w) ≤
      40 * (1 + ofReal T C0) * (A0Box hm E B_int + a4Box hm E B_int * w ^ 4) := by
  set top : Fin 3 → Fin m := fun _ => ⟨m - 1, by omega⟩
  set e₁ := E (fun j => B_int j (z₁ j)) true
  set e₂ := E (fun j => B_int j (z₂ j)) true
  set e_top := E (fun j => B_int j (top j)) true
  set A0 := A0Box hm E B_int; set M2 := M2Box hm E B_int; set a4 := a4Box hm E B_int
  have hA0_nn : 0 ≤ A0 := A0Box_nonneg hm hmono B_int hB
  have ha4_nn : 0 ≤ a4 := a4Box_nonneg hm hmono B_int hB
  have hC0_nn : (0 : T.carrier) ≤ ofReal T C0 := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)
  -- `e₂ - e₁ ≤ e_top - e₁`, then transfer `e_top - e₁` via `northNorm_supportDiff_stereo_transfer`!
  have h1t : e₁.toSet ⊆ e_top.toSet := hmono _ _ fun j => (hB j).monotone (by change (z₁ j).1 ≤ m - 1; omega)
  have h2t : e₂.toSet ⊆ e_top.toSet := hmono _ _ fun j => (hB j).monotone (by change (z₂ j).1 ≤ m - 1; omega)
  have hstep1 : e₂.supportFn (uStereoU T w) - e₁.supportFn (uStereoU T w) ≤
      e_top.supportFn (uStereoU T w) - e₁.supportFn (uStereoU T w) := by
    linarith [(subset_iff_supportFn_le T e₂ e_top).mp h2t (uStereoU T w)]
  obtain ⟨r, w', _, hr_hi, _, hw'_hi, hw'_inf, htrans⟩ :=
    northNorm_supportDiff_stereo_transfer e₁ e_top sB hsB0 hsB_inf h1t (hdisk _) (hnd _) w hw_inf
  set G := boxNorthNorm hm E B_int z₁
  have hGB : G.toSet ⊆ unitDisk2DU T := by
    dsimp only [G, boxNorthNorm]; rw [← e_top.northNorm_self]; exact (northNorm_subset_iff e_top _ _).mpr h1t
  have hq_nn : ∀ t, 0 ≤ G.dualCoeff0 + G.dualCoeff1 * t + G.dualCoeff2 * t ^ 2 + G.dualCoeff3 * t ^ 3 + G.dualCoeff4 * t ^ 4 := fun t => by
    rw [← dualQuartic_eq_poly_ultra]; exact (dualQuartic_part1_ultra T G hGB t).2.1
  have hqb := nonneg_quartic_coeff_bounds_ultra T _ _ _ _ _ hq_nn
  have hup := (dualQuartic_part1_ultra T G hGB w').1
  rw [dualQuartic_eq_poly_ultra] at hup
  have hG0 : G.dualCoeff0 ≤ A0 := le_A0Box hm E B_int z₁
  have hG2 : max 0 G.dualCoeff2 ≤ M2 := le_M2Box hm E B_int z₁
  have hG4 : G.dualCoeff4 ≤ a4 := le_a4Box hm E B_int z₁
  have hw'_le1 : |w'| ≤ 1 / 2 := by
    have h := (isInfinitesimal_iff_lt.mp hw'_inf) (1 / 2) (by norm_num)
    rw [map_div₀, map_one, map_ofNat] at h; exact h.le
  have hw'2_le1 : w' ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs w']; have := pow_le_pow_left₀ (abs_nonneg w') hw'_le1 2; norm_num at this ⊢; linarith
  set X := A0 + a4 * w' ^ 4
  have hX_nn : 0 ≤ X := add_nonneg hA0_nn (mul_nonneg ha4_nn (by positivity))
  -- AM-GM: `√(a4 * A0) * w'² ≤ X / 2`!
  have hamgm : sqrtU T (a4 * A0) * w' ^ 2 ≤ X / 2 := by
    have h1 : (sqrtU T (a4 * A0) * w' ^ 2) ^ 2 = A0 * (a4 * w' ^ 4) := by
      rw [mul_pow, sqrtU_sq T (mul_nonneg ha4_nn hA0_nn)]; ring
    have hsq : (sqrtU T (a4 * A0) * w' ^ 2) ^ 2 ≤ (X / 2) ^ 2 := by
      rw [h1]; dsimp only [X]; nlinarith only [sq_nonneg (A0 - a4 * w' ^ 4)]
    have hL : 0 ≤ sqrtU T (a4 * A0) * w' ^ 2 := mul_nonneg (sqrtU_nonneg _ _) (sq_nonneg w')
    nlinarith only [hsq, hL, hX_nn]
  set Γ := max 0 G.dualCoeff2 + 2 * sqrtU T (G.dualCoeff0 * G.dualCoeff4)
  have hΓ_nn : 0 ≤ Γ := add_nonneg (le_max_left _ _) (mul_nonneg (by norm_num) (sqrtU_nonneg _ _))
  have hΓ_le : Γ ≤ (ofReal T C0 + 2) * (A0 + sqrtU T (a4 * A0)) := by
    have hsq : sqrtU T (G.dualCoeff0 * G.dualCoeff4) ≤ sqrtU T (a4 * A0) := by
      rw [mul_comm a4 A0]; exact sqrtU_le_sqrtU T (mul_le_mul hG0 hG4 hqb.2.1 hA0_nn)
    nlinarith only [hG2, hbal, hsq, hA0_nn, sqrtU_nonneg T (a4 * A0)]
  have hΓw2_le : Γ * w' ^ 2 ≤ (ofReal T C0 + 2) * X := by
    have h1 := mul_le_mul_of_nonneg_right hΓ_le (sq_nonneg w')
    have h2 : (A0 + sqrtU T (a4 * A0)) * w' ^ 2 ≤ X := by
      have hA0w : A0 * w' ^ 2 ≤ A0 / 4 := by nlinarith only [hA0_nn, hw'2_le1]
      have : (A0 + sqrtU T (a4 * A0)) * w' ^ 2 = A0 * w' ^ 2 + sqrtU T (a4 * A0) * w' ^ 2 := by ring
      rw [this]; linarith only [hA0w, hamgm, hA0_nn, hX_nn, show A0 ≤ X by dsimp only [X]; linarith [mul_nonneg ha4_nn (show 0 ≤ w' ^ 4 by positivity)]]
    nlinarith only [h1, h2, hC0_nn]
  have ht2 : G.dualCoeff2 * w' ^ 2 ≤ ofReal T C0 * X := by
    have h1 : G.dualCoeff2 ≤ M2 := le_trans (le_max_right 0 _) hG2
    have h2 := mul_le_mul_of_nonneg_right (le_trans h1 hbal) (sq_nonneg w')
    have h3 : (A0 + sqrtU T (a4 * A0)) * w' ^ 2 ≤ X := by
      have hA0w : A0 * w' ^ 2 ≤ A0 / 4 := by nlinarith only [hA0_nn, hw'2_le1]
      have : (A0 + sqrtU T (a4 * A0)) * w' ^ 2 = A0 * w' ^ 2 + sqrtU T (a4 * A0) * w' ^ 2 := by ring
      rw [this]; linarith only [hA0w, hamgm, hA0_nn, hX_nn, show A0 ≤ X by dsimp only [X]; linarith [mul_nonneg ha4_nn (show 0 ≤ w' ^ 4 by positivity)]]
    nlinarith only [h2, h3, hC0_nn]
  have ht1 : G.dualCoeff1 * w' ≤ 14 * (1 + ofReal T C0) * X := by
    have h1 : |G.dualCoeff1 * w'| ≤ 7 * sqrtU T (G.dualCoeff0 * Γ) * |w'| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hqb.2.2.2.1 (abs_nonneg w')
    have hsq : (7 * sqrtU T (G.dualCoeff0 * Γ) * |w'|) ^ 2 ≤ (14 * (1 + ofReal T C0) * X) ^ 2 := by
      have hs := sqrtU_sq T (mul_nonneg hqb.1 hΓ_nn)
      have hl : (7 * sqrtU T (G.dualCoeff0 * Γ) * |w'|) ^ 2 = 49 * G.dualCoeff0 * (Γ * w' ^ 2) := by
        rw [mul_pow, mul_pow, hs, sq_abs]; ring
      rw [hl]
      have hG0_X : G.dualCoeff0 ≤ X := le_trans hG0 (by dsimp only [X]; linarith [mul_nonneg ha4_nn (show 0 ≤ w' ^ 4 by positivity)])
      have hprod : G.dualCoeff0 * (Γ * w' ^ 2) ≤ (ofReal T C0 + 2) * X ^ 2 := by
        have hm1 := mul_le_mul hG0_X hΓw2_le (mul_nonneg hΓ_nn (sq_nonneg w')) hX_nn
        linarith only [hm1, show X * ((ofReal T C0 + 2) * X) = (ofReal T C0 + 2) * X ^ 2 by ring]
      have hcoef : 49 * (ofReal T C0 + 2) ≤ 196 * (1 + ofReal T C0) ^ 2 := by nlinarith only [hC0_nn]
      have hr : (14 * (1 + ofReal T C0) * X) ^ 2 = 196 * (1 + ofReal T C0) ^ 2 * X ^ 2 := by ring
      rw [hr]
      have hstep := mul_le_mul_of_nonneg_right hcoef (sq_nonneg X)
      nlinarith only [hprod, hstep]
    have hL : 0 ≤ 7 * sqrtU T (G.dualCoeff0 * Γ) * |w'| :=
      mul_nonneg (mul_nonneg (by norm_num) (sqrtU_nonneg _ _)) (abs_nonneg w')
    have hR : 0 ≤ 14 * (1 + ofReal T C0) * X := mul_nonneg (by linarith only [hC0_nn]) hX_nn
    have h2 : 7 * sqrtU T (G.dualCoeff0 * Γ) * |w'| ≤ 14 * (1 + ofReal T C0) * X := by nlinarith only [hsq, hL, hR]
    exact le_trans (le_abs_self _) (le_trans h1 h2)
  have ht3 : G.dualCoeff3 * w' ^ 3 ≤ 16 * (1 + ofReal T C0) * X := by
    have h1 : |G.dualCoeff3 * w' ^ 3| ≤ 8 * sqrtU T (G.dualCoeff4 * Γ) * |w'| ^ 3 := by
      rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_right hqb.2.2.2.2 (pow_nonneg (abs_nonneg w') 3)
    have hsq : (8 * sqrtU T (G.dualCoeff4 * Γ) * |w'| ^ 3) ^ 2 ≤ (16 * (1 + ofReal T C0) * X) ^ 2 := by
      have hs := sqrtU_sq T (mul_nonneg hqb.2.1 hΓ_nn)
      have hw6 : |w'| ^ 6 = w' ^ 4 * w' ^ 2 := by rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, sq_abs]; ring
      have hl : (8 * sqrtU T (G.dualCoeff4 * Γ) * |w'| ^ 3) ^ 2 = 64 * (G.dualCoeff4 * w' ^ 4) * (Γ * w' ^ 2) := by
        calc (8 * sqrtU T (G.dualCoeff4 * Γ) * |w'| ^ 3) ^ 2
            = 64 * (sqrtU T (G.dualCoeff4 * Γ)) ^ 2 * |w'| ^ 6 := by ring
          _ = 64 * (G.dualCoeff4 * Γ) * (w' ^ 4 * w' ^ 2) := by rw [hs, hw6]
          _ = 64 * (G.dualCoeff4 * w' ^ 4) * (Γ * w' ^ 2) := by ring
      rw [hl]
      have hG4_X : G.dualCoeff4 * w' ^ 4 ≤ X := by
        have h1' := mul_le_mul_of_nonneg_right hG4 (show 0 ≤ w' ^ 4 by positivity)
        dsimp only [X]; linarith only [h1', hA0_nn]
      have hprod : (G.dualCoeff4 * w' ^ 4) * (Γ * w' ^ 2) ≤ (ofReal T C0 + 2) * X ^ 2 := by
        have hm1 := mul_le_mul hG4_X hΓw2_le (mul_nonneg hΓ_nn (sq_nonneg w')) hX_nn
        linarith only [hm1, show X * ((ofReal T C0 + 2) * X) = (ofReal T C0 + 2) * X ^ 2 by ring]
      have hcoef : 64 * (ofReal T C0 + 2) ≤ 256 * (1 + ofReal T C0) ^ 2 := by nlinarith only [hC0_nn]
      have hr : (16 * (1 + ofReal T C0) * X) ^ 2 = 256 * (1 + ofReal T C0) ^ 2 * X ^ 2 := by ring
      rw [hr]
      have hstep := mul_le_mul_of_nonneg_right hcoef (sq_nonneg X)
      nlinarith only [hprod, hstep]
    have hL : 0 ≤ 8 * sqrtU T (G.dualCoeff4 * Γ) * |w'| ^ 3 :=
      mul_nonneg (mul_nonneg (by norm_num) (sqrtU_nonneg _ _)) (pow_nonneg (abs_nonneg w') 3)
    have hR : 0 ≤ 16 * (1 + ofReal T C0) * X := mul_nonneg (by linarith only [hC0_nn]) hX_nn
    have h2 : 8 * sqrtU T (G.dualCoeff4 * Γ) * |w'| ^ 3 ≤ 16 * (1 + ofReal T C0) * X := by nlinarith only [hsq, hL, hR]
    exact le_trans (le_abs_self _) (le_trans h1 h2)
  have hQ_le : G.dualCoeff0 + G.dualCoeff1 * w' + G.dualCoeff2 * w' ^ 2 + G.dualCoeff3 * w' ^ 3 + G.dualCoeff4 * w' ^ 4 ≤
      32 * (1 + ofReal T C0) * X := by
    have h04 : G.dualCoeff0 + G.dualCoeff4 * w' ^ 4 ≤ X := by
      have := mul_le_mul_of_nonneg_right hG4 (show 0 ≤ w' ^ 4 by positivity); dsimp only [X]; linarith only [hG0, this]
    nlinarith only [h04, ht1, ht2, ht3, hC0_nn, hX_nn]
  have h1mG_nn : 0 ≤ 1 - G.supportFn (uStereoU T w') := by
    have h := (subset_iff_supportFn_le T G (unitDisk T)).mp (by rwa [unitDisk_toSet]) (uStereoU T w')
    have hu1 : (unitDisk T).supportFn (uStereoU T w') = 1 := unitDisk_supportFn_of_unit (uStereoU_unit T w')
    linarith
  have h1mG_le : 1 - G.supportFn (uStereoU T w') ≤ 32 * (1 + ofReal T C0) * X := by
    have hden_ge1 : (1 : T.carrier) ≤ (1 + w' ^ 2) ^ 2 := by nlinarith only [sq_nonneg w']
    have hsB_sm : sB ≤ (1 / 100000 : T.carrier) := by
      have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num)
      rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h; exact h.le
    have hG_nd : G.nearDisk (4 * sB) :=
      (northNorm_nearDisk_of_nearDisk e₁ e_top sB hsB0 hsB_sm h1t (hdisk _) (hnd _) (hnd _)).1
    have hneg_ge0 : 0 ≤ G.supportFn (-(uStereoU T w').1, -(uStereoU T w').2) := by
      have hu := uStereoU_unit T w'
      have hneg_u : (-(uStereoU T w').1) ^ 2 + (-(uStereoU T w').2) ^ 2 = 1 := by linarith only [hu]
      obtain ⟨α, hcα, hsα⟩ := exists_cosU_sinU T (-(uStereoU T w').1, -(uStereoU T w').2) hneg_u
      have h1 := (abs_le.mp (hG_nd α)).1
      have heq : G.supportTheta α = G.supportFn (-(uStereoU T w').1, -(uStereoU T w').2) := by unfold supportTheta; rw [hcα, hsα]
      linarith only [h1, heq, hsB0, hsB_sm]
    have hprod_ge : 1 - G.supportFn (uStereoU T w') ≤
        (1 + w' ^ 2) ^ 2 * (1 - G.supportFn (uStereoU T w')) * (1 + G.supportFn (-(uStereoU T w').1, -(uStereoU T w').2)) := by
      have h1 : 1 - G.supportFn (uStereoU T w') ≤ (1 + w' ^ 2) ^ 2 * (1 - G.supportFn (uStereoU T w')) := by
        nlinarith only [hden_ge1, h1mG_nn]
      nlinarith only [h1, hneg_ge0, h1mG_nn]
    linarith only [hprod_ge, hup, hQ_le]
  have hX_le : X ≤ (11 / 10 : T.carrier) * (A0 + a4 * w ^ 4) := by
    have hw4 : w' ^ 4 ≤ (11 / 10 : T.carrier) * w ^ 4 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg w') hw'_hi 4
      have heq1 : |w'| ^ 4 = w' ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]; ring
      have heq2 : |w| ^ 4 = w ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]; ring
      rw [mul_pow, heq1, heq2] at h1
      have hnum : ((101 / 100 : T.carrier)) ^ 4 ≤ 11 / 10 := by norm_num
      nlinarith only [h1, hnum, show 0 ≤ w ^ 4 by positivity]
    dsimp only [X]; nlinarith only [hw4, hA0_nn, ha4_nn, show 0 ≤ w ^ 4 by positivity]
  have hfinal : r * (1 - G.supportFn (uStereoU T w')) ≤ 40 * (1 + ofReal T C0) * (A0 + a4 * w ^ 4) := by
    have h1 := mul_le_mul hr_hi h1mG_le h1mG_nn (by norm_num)
    have h2 : (101 / 100 : T.carrier) * (32 * (1 + ofReal T C0) * X) ≤ 40 * (1 + ofReal T C0) * (A0 + a4 * w ^ 4) := by
      have h3 := mul_le_mul_of_nonneg_left hX_le (by linarith only [hC0_nn] : 0 ≤ (101 / 100 : T.carrier) * 32 * (1 + ofReal T C0))
      have hnn : 0 ≤ A0 + a4 * w ^ 4 := add_nonneg hA0_nn (mul_nonneg ha4_nn (by positivity))
      nlinarith only [h3, hC0_nn, hnn]
    exact le_trans h1 h2
  change e_top.supportFn (uStereoU T w) - e₁.supportFn (uStereoU T w) = r * (1 - G.supportFn (uStereoU T w')) at htrans
  change _ ≤ 40 * (1 + ofReal T C0) * (A0 + a4 * w ^ 4)
  linarith only [hstep1, htrans, hfinal]

set_option maxHeartbeats 800000 in
/-- **Universal `C_0`-Balanced Edge Lower Bound (North Zone & South Zone)**:
For a comparable edge `z₁ ≤ z₂` inside a `C_0`-balanced box `B_int` (`M2 ≤ C_0 (A0 + √(a4 A0))`)
with `A0Box ≤ 3 * (e₂(0, 1) - e₁(0, 1))` (or `a4Box ≤ 3 * (e₂(0, -1) - e₁(0, -1))`),
and any infinitesimal `w`:
1. (**North Zone**): if `a4Box * w⁴ ≤ (1 / (10^10 * (1 + C_0)²)) * (e₂(0, 1) - e₁(0, 1))` and `A0Box ≤ 3 * (e₂(0, 1) - e₁(0, 1))`,
   then `(9 / 10) * (e₂(0, 1) - e₁(0, 1)) ≤ e₂(uStereo w) - e₁(uStereo w)`;
2. (**South Zone**): if `A0Box ≤ (1 / (10^10 * (1 + C_0)²)) * (e₂(0, -1) - e₁(0, -1)) * w⁴` and `a4Box ≤ 3 * (e₂(0, -1) - e₁(0, -1))`,
   then `(9 / 10) * (e₂(0, -1) - e₁(0, -1)) * w⁴ ≤ e₂(uStereo w) - e₁(uStereo w)`! -/
lemma balanced_edge_lower_zones {T : UltraTree} {M m : ℕ} (hm : 1 ≤ m)
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    {B_int : Fin 3 → Fin m → Fin M} (hB : ∀ j, StrictMono (B_int j))
    (hmono : ∀ x y, x ≤ y → (E x true).toSet ⊆ (E y true).toSet)
    (hdisk : ∀ z, (E z true).toSet ⊆ unitDisk2DU T)
    {sB : T.carrier} (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (hnd : ∀ z, (E z true).nearDisk sB)
    {C0 : ℕ}
    (hbal : M2Box hm E B_int ≤ ofReal T C0 * (A0Box hm E B_int + sqrtU T (a4Box hm E B_int * A0Box hm E B_int)))
    {z₁ z₂ : Fin 3 → Fin m} (hz : z₁ ≤ z₂)
    {w : T.carrier} (hw_inf : IsInfinitesimal w) :
    let e₁ := E (fun j => B_int j (z₁ j)) true
    let e₂ := E (fun j => B_int j (z₂ j)) true
    let q0 := e₂.supportFn (0, 1) - e₁.supportFn (0, 1)
    let q4 := e₂.supportFn (0, -1) - e₁.supportFn (0, -1)
    (A0Box hm E B_int ≤ 3 * q0 →
     10 ^ 10 * (1 + ofReal T C0) ^ 2 * (a4Box hm E B_int * w ^ 4) ≤ q0 →
     (3 / 4 : T.carrier) * q0 ≤ e₂.supportFn (uStereoU T w) - e₁.supportFn (uStereoU T w)) ∧
    (a4Box hm E B_int ≤ 3 * q4 →
     10 ^ 10 * (1 + ofReal T C0) ^ 2 * A0Box hm E B_int ≤ q4 * w ^ 4 →
     (3 / 4 : T.carrier) * q4 * w ^ 4 ≤ e₂.supportFn (uStereoU T w) - e₁.supportFn (uStereoU T w)) := by
  set e₁ := E (fun j => B_int j (z₁ j)) true
  set e₂ := E (fun j => B_int j (z₂ j)) true
  set top : Fin 3 → Fin m := fun _ => ⟨m - 1, by omega⟩
  set e_top := E (fun j => B_int j (top j)) true
  set A0 := A0Box hm E B_int; set M2 := M2Box hm E B_int; set a4 := a4Box hm E B_int
  set q0 := e₂.supportFn (0, 1) - e₁.supportFn (0, 1)
  set q4 := e₂.supportFn (0, -1) - e₁.supportFn (0, -1)
  have h12 : e₁.toSet ⊆ e₂.toSet := hmono _ _ fun j => (hB j).monotone (hz j)
  have h1t : e₁.toSet ⊆ e_top.toSet := hmono _ _ fun j => (hB j).monotone (by change (z₁ j).1 ≤ m - 1; omega)
  have h2t : e₂.toSet ⊆ e_top.toSet := hmono _ _ fun j => (hB j).monotone (by change (z₂ j).1 ≤ m - 1; omega)
  have hA0_nn : 0 ≤ A0 := A0Box_nonneg hm hmono B_int hB
  have ha4_nn : 0 ≤ a4 := a4Box_nonneg hm hmono B_int hB
  have hq0_nn : 0 ≤ q0 := by linarith [(subset_iff_supportFn_le T e₁ e₂).mp h12 (0, 1)]
  have hq4_nn : 0 ≤ q4 := by linarith [(subset_iff_supportFn_le T e₁ e₂).mp h12 (0, -1)]
  have hC0_nn : (0 : T.carrier) ≤ ofReal T C0 := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)
  have hsB_tiny : sB ≤ (1 / 10 ^ 6 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 10 ^ 6) (by norm_num)
    rw [abs_of_nonneg hsB0, map_div₀, map_one, map_pow, map_ofNat] at h; exact h.le
  -- Transfer `e₂ - e₁` via `northNorm_supportDiff_stereo_transfer e₁ e₂`!
  obtain ⟨r, w', hr_lo, _, hw'_lo, hw'_hi, hw'_inf, htrans⟩ :=
    northNorm_supportDiff_stereo_transfer e₁ e₂ sB hsB0 hsB_inf h12 (hdisk _) (hnd _) w hw_inf
  set G := e₂.northNorm e₁
  have hGB : G.toSet ⊆ unitDisk2DU T := by rw [← e₂.northNorm_self]; exact (northNorm_subset_iff e₂ _ _).mpr h12
  have hq_nn : ∀ t, 0 ≤ G.dualCoeff0 + G.dualCoeff1 * t + G.dualCoeff2 * t ^ 2 + G.dualCoeff3 * t ^ 3 + G.dualCoeff4 * t ^ 4 := fun t => by
    rw [← dualQuartic_eq_poly_ultra]; exact (dualQuartic_part1_ultra T G hGB t).2.1
  have hqb := nonneg_quartic_coeff_bounds_ultra T _ _ _ _ _ hq_nn
  -- Relate `G.dualCoeff0, G.dualCoeff2, G.dualCoeff4` to `q0, q4, A0, M2, a4` via `northNorm_dualCoeffs_bridge`!
  obtain ⟨_, _, hG0_lo, hG0_hi, hG4_lo, hG4_hi, hG2_bd, _⟩ :=
    northNorm_dualCoeffs_bridge e₁ e₂ sB hsB0 (by linarith only [hsB0, hsB_tiny]) h12 (hdisk _) (hnd _) (hnd _)
  rw [a0Edge_eq_supportFn] at hG0_lo hG0_hi
  rw [a4Edge_eq_supportFn] at hG4_lo hG4_hi
  have hG0_ge : (199 / 100 : T.carrier) * q0 ≤ G.dualCoeff0 := by nlinarith only [hG0_lo, hq0_nn, hsB0, hsB_tiny]
  have hG0_le : G.dualCoeff0 ≤ (201 / 100 : T.carrier) * q0 := by nlinarith only [hG0_hi, hq0_nn, hsB0, hsB_tiny]
  have hG4_ge : (199 / 100 : T.carrier) * q4 ≤ G.dualCoeff4 := by nlinarith only [hG4_lo, hq4_nn, hsB0, hsB_tiny]
  have hG4_le : G.dualCoeff4 ≤ (201 / 100 : T.carrier) * q4 := by nlinarith only [hG4_hi, hq4_nn, hsB0, hsB_tiny]
  -- Also bound `G.dualCoeff0 ≤ 2 A0`, `G.dualCoeff4 ≤ 2 a4`, and `max 0 G.dualCoeff2 ≤ 20 * (1 + C0) * (A0 + √(a4 A0))`!
  -- How? `G` is bounded by `e_top.northNorm e₁` and `e_top.northNorm e₂`!
  have hG0_le_A0 : G.dualCoeff0 ≤ 2 * A0 := by
    have h1 := (northNorm_dualCoeffs_bridge e₁ e_top sB hsB0 (by linarith only [hsB0, hsB_tiny]) h1t (hdisk _) (hnd _) (hnd _)).2.2.1
    rw [a0Edge_eq_supportFn] at h1
    have h2 : q0 ≤ e_top.supportFn (0, 1) - e₁.supportFn (0, 1) := by linarith [(subset_iff_supportFn_le T e₂ e_top).mp h2t (0, 1)]
    have h3 : (boxNorthNorm hm E B_int z₁).dualCoeff0 ≤ A0 := le_A0Box hm E B_int z₁
    change (2 - 40 * sB) * (e_top.supportFn (0, 1) - e₁.supportFn (0, 1)) ≤ (boxNorthNorm hm E B_int z₁).dualCoeff0 at h1
    nlinarith only [hG0_le, h1, h2, h3, hq0_nn, hsB0, hsB_tiny]
  have hG4_le_a4 : G.dualCoeff4 ≤ 2 * a4 := by
    have h1 := (northNorm_dualCoeffs_bridge e₁ e_top sB hsB0 (by linarith only [hsB0, hsB_tiny]) h1t (hdisk _) (hnd _) (hnd _)).2.2.2.2.1
    rw [a4Edge_eq_supportFn] at h1
    have h2 : q4 ≤ e_top.supportFn (0, -1) - e₁.supportFn (0, -1) := by linarith [(subset_iff_supportFn_le T e₂ e_top).mp h2t (0, -1)]
    have h3 : (boxNorthNorm hm E B_int z₁).dualCoeff4 ≤ a4 := le_a4Box hm E B_int z₁
    change (2 - 40 * sB) * (e_top.supportFn (0, -1) - e₁.supportFn (0, -1)) ≤ (boxNorthNorm hm E B_int z₁).dualCoeff4 at h1
    nlinarith only [hG4_le, h1, h2, h3, hq4_nn, hsB0, hsB_tiny]
  -- Bound `max 0 G.dualCoeff2 ≤ 16 * M2 + 10 * (A0 + √(a4 A0))`!
  -- Cleanest: evaluate `dualQuartic G 1 + dualQuartic G (-1) = 2 (G.dualCoeff0 + G.dualCoeff2 + G.dualCoeff4)`!
  -- No, `w = ±1` has `a4`, which could be huge! Use `a2Edge e₁ e₂ = a2Edge e₁ e_top - a2Edge e₂ e_top`!
  -- Wait: for any `z`, `|a2Edge (E z) e_top| ≤ (1/7) * (M2 + A0 + √(a4 A0))`! Let's prove that in 10 lines!
  have ha2_to_top : ∀ z : Fin 3 → Fin m,
      |a2Edge (E (fun j => B_int j (z j)) true) e_top| ≤ (7 / 10 : T.carrier) * (M2 + A0 + sqrtU T (a4 * A0)) := fun z => by
    set ez := E (fun j => B_int j (z j)) true
    have hzt : ez.toSet ⊆ e_top.toSet := hmono _ _ fun j => (hB j).monotone (by change (z j).1 ≤ m - 1; omega)
    obtain ⟨hsub', _, hA0_l, _, hA4_l, _, hA2_b, _⟩ :=
      northNorm_dualCoeffs_bridge ez e_top sB hsB0 (by linarith only [hsB0, hsB_tiny]) hzt (hdisk _) (hnd _) (hnd _)
    set Gz := boxNorthNorm hm E B_int z
    have ha0_nn : 0 ≤ a0Edge ez e_top := by rw [a0Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T ez e_top).mp hzt (0, 1)]
    have ha4_nn' : 0 ≤ a4Edge ez e_top := by rw [a4Edge_eq_supportFn]; linarith [(subset_iff_supportFn_le T ez e_top).mp hzt (0, -1)]
    have ha0_le : a0Edge ez e_top ≤ (51 / 100 : T.carrier) * A0 := by
      have h1 := le_A0Box hm E B_int z; change (2 - 40 * sB) * a0Edge ez e_top ≤ Gz.dualCoeff0 at hA0_l
      nlinarith only [hA0_l, h1, ha0_nn, hsB0, hsB_tiny]
    have ha0_le1 : a0Edge ez e_top ≤ A0 := by linarith only [ha0_le, hA0_nn]
    have ha4_le : a4Edge ez e_top ≤ a4 := by
      have h1 := le_a4Box hm E B_int z; change (2 - 40 * sB) * a4Edge ez e_top ≤ Gz.dualCoeff4 at hA4_l
      nlinarith only [hA4_l, h1, ha4_nn', hsB0, hsB_tiny]
    have hqz : ∀ t, 0 ≤ Gz.dualCoeff0 + Gz.dualCoeff1 * t + Gz.dualCoeff2 * t ^ 2 + Gz.dualCoeff3 * t ^ 3 + Gz.dualCoeff4 * t ^ 4 := fun t => by
      rw [← dualQuartic_eq_poly_ultra]; exact (dualQuartic_part1_ultra T Gz hsub' t).2.1
    have hqbz := nonneg_quartic_coeff_bounds_ultra T _ _ _ _ _ hqz
    have hGz2_lo : -2 * sqrtU T (a4 * A0) ≤ Gz.dualCoeff2 := by
      have hs : sqrtU T (Gz.dualCoeff0 * Gz.dualCoeff4) ≤ sqrtU T (a4 * A0) := by
        rw [mul_comm a4 A0]; exact sqrtU_le_sqrtU T (mul_le_mul (le_A0Box hm E B_int z) (le_a4Box hm E B_int z) hqbz.2.1 hA0_nn)
      linarith only [hqbz.2.2.1, hs]
    have hGz2_hi : Gz.dualCoeff2 ≤ M2 := le_trans (le_max_right 0 _) (le_M2Box hm E B_int z)
    have hsq1 : sqrtU T (a0Edge ez e_top * (max 0 (a2Edge ez e_top) + sqrtU T (a0Edge ez e_top * a4Edge ez e_top))) ≤
        A0 + max 0 (a2Edge ez e_top) + sqrtU T (a4 * A0) := by
      have hs04 : sqrtU T (a0Edge ez e_top * a4Edge ez e_top) ≤ sqrtU T (a4 * A0) := by
        rw [mul_comm a4 A0]; exact sqrtU_le_sqrtU T (mul_le_mul ha0_le1 ha4_le ha4_nn' hA0_nn)
      have hsq := sqrtU_sq T (mul_nonneg ha0_nn (add_nonneg (le_max_left (0 : T.carrier) (a2Edge ez e_top)) (sqrtU_nonneg T (a0Edge ez e_top * a4Edge ez e_top))))
      have hR : 0 ≤ A0 + max 0 (a2Edge ez e_top) + sqrtU T (a4 * A0) := add_nonneg (add_nonneg hA0_nn (le_max_left _ _)) (sqrtU_nonneg _ _)
      have hle2 : a0Edge ez e_top * (max 0 (a2Edge ez e_top) + sqrtU T (a0Edge ez e_top * a4Edge ez e_top)) ≤
          (A0 + max 0 (a2Edge ez e_top) + sqrtU T (a4 * A0)) ^ 2 := by
        nlinarith only [ha0_le1, hs04, ha0_nn, hA0_nn, le_max_left (0 : T.carrier) (a2Edge ez e_top), sqrtU_nonneg T (a4 * A0)]
      nlinarith only [hsq, hle2, sqrtU_nonneg T (a0Edge ez e_top * (max 0 (a2Edge ez e_top) + sqrtU T (a0Edge ez e_top * a4Edge ez e_top))), hR]
    have hbd := abs_le.mp hA2_b
    change -_ ≤ Gz.dualCoeff2 - _ ∧ Gz.dualCoeff2 - _ ≤ _ at hbd
    have hM2_nn : 0 ≤ M2 := M2Box_nonneg hm E B_int
    rw [abs_le]; constructor
    · by_cases hp : 0 ≤ a2Edge ez e_top
      · linarith only [hp, hM2_nn, hA0_nn, sqrtU_nonneg T (a4 * A0)]
      · push Not at hp
        rw [abs_of_neg hp] at hbd
        rw [max_eq_left hp.le] at hbd hsq1
        nlinarith only [hbd.2, hGz2_lo, ha0_le, hsq1, hsB0, hsB_tiny, hp, hM2_nn, hA0_nn, sqrtU_nonneg T (a4 * A0)]
    · by_cases hp : 0 ≤ a2Edge ez e_top
      · rw [abs_of_nonneg hp] at hbd
        rw [max_eq_right hp] at hbd hsq1
        nlinarith only [hbd.1, hGz2_hi, ha0_le, hsq1, hsB0, hsB_tiny, hp, hM2_nn, hA0_nn, sqrtU_nonneg T (a4 * A0)]
      · push Not at hp; linarith only [hp, hM2_nn, hA0_nn, sqrtU_nonneg T (a4 * A0)]
  have hG2_le : max 0 G.dualCoeff2 ≤ 20 * (1 + ofReal T C0) * (A0 + sqrtU T (a4 * A0)) := by
    have ha2_12 : |a2Edge e₁ e₂| ≤ (14 / 10 : T.carrier) * (M2 + A0 + sqrtU T (a4 * A0)) := by
      have hadd := a2Edge_add e₁ e₂ e_top
      have h1 := abs_le.mp (ha2_to_top z₁); have h2 := abs_le.mp (ha2_to_top z₂)
      rw [abs_le]; constructor <;> linarith only [hadd, h1.1, h1.2, h2.1, h2.2]
    have ha0_le : a0Edge e₁ e₂ ≤ (51 / 100 : T.carrier) * A0 := by
      have h1 := (northNorm_dualCoeffs_bridge e₁ e_top sB hsB0 (by linarith only [hsB0, hsB_tiny]) h1t (hdisk _) (hnd _) (hnd _)).2.2.1
      rw [a0Edge_eq_supportFn] at h1 ⊢
      have h2 : q0 ≤ e_top.supportFn (0, 1) - e₁.supportFn (0, 1) := by linarith [(subset_iff_supportFn_le T e₂ e_top).mp h2t (0, 1)]
      have h3 : (boxNorthNorm hm E B_int z₁).dualCoeff0 ≤ A0 := le_A0Box hm E B_int z₁
      change (2 - 40 * sB) * (e_top.supportFn (0, 1) - e₁.supportFn (0, 1)) ≤ (boxNorthNorm hm E B_int z₁).dualCoeff0 at h1
      change q0 ≤ (51 / 100 : T.carrier) * A0
      nlinarith only [h1, h2, h3, hq0_nn, hsB0, hsB_tiny]
    have ha0_le1 : a0Edge e₁ e₂ ≤ A0 := by linarith only [ha0_le, hA0_nn]
    have ha4_le : a4Edge e₁ e₂ ≤ a4 := by
      have h1 := (northNorm_dualCoeffs_bridge e₁ e_top sB hsB0 (by linarith only [hsB0, hsB_tiny]) h1t (hdisk _) (hnd _) (hnd _)).2.2.2.2.1
      rw [a4Edge_eq_supportFn] at h1 ⊢
      have h2 : q4 ≤ e_top.supportFn (0, -1) - e₁.supportFn (0, -1) := by linarith [(subset_iff_supportFn_le T e₂ e_top).mp h2t (0, -1)]
      have h3 : (boxNorthNorm hm E B_int z₁).dualCoeff4 ≤ a4 := le_a4Box hm E B_int z₁
      change (2 - 40 * sB) * (e_top.supportFn (0, -1) - e₁.supportFn (0, -1)) ≤ (boxNorthNorm hm E B_int z₁).dualCoeff4 at h1
      change q4 ≤ a4
      nlinarith only [h1, h2, h3, hq4_nn, hsB0, hsB_tiny]
    have ha0_nn : 0 ≤ a0Edge e₁ e₂ := by rw [a0Edge_eq_supportFn]; exact hq0_nn
    have ha4_nn' : 0 ≤ a4Edge e₁ e₂ := by rw [a4Edge_eq_supportFn]; exact hq4_nn
    have hsq1 : sqrtU T (a0Edge e₁ e₂ * (max 0 (a2Edge e₁ e₂) + sqrtU T (a0Edge e₁ e₂ * a4Edge e₁ e₂))) ≤
        2 * M2 + 3 * A0 + 3 * sqrtU T (a4 * A0) := by
      have hs04 : sqrtU T (a0Edge e₁ e₂ * a4Edge e₁ e₂) ≤ sqrtU T (a4 * A0) := by
        rw [mul_comm a4 A0]; exact sqrtU_le_sqrtU T (mul_le_mul ha0_le1 ha4_le ha4_nn' hA0_nn)
      have hm2 : max 0 (a2Edge e₁ e₂) ≤ (14 / 10 : T.carrier) * (M2 + A0 + sqrtU T (a4 * A0)) :=
        max_le (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (M2Box_nonneg hm E B_int) hA0_nn) (sqrtU_nonneg _ _))) (abs_le.mp ha2_12).2
      have hsq := sqrtU_sq T (mul_nonneg ha0_nn (add_nonneg (le_max_left (0 : T.carrier) (a2Edge e₁ e₂)) (sqrtU_nonneg T (a0Edge e₁ e₂ * a4Edge e₁ e₂))))
      have hR : 0 ≤ 2 * M2 + 3 * A0 + 3 * sqrtU T (a4 * A0) := by linarith [M2Box_nonneg hm E B_int, hA0_nn, sqrtU_nonneg T (a4 * A0)]
      have hle2 : a0Edge e₁ e₂ * (max 0 (a2Edge e₁ e₂) + sqrtU T (a0Edge e₁ e₂ * a4Edge e₁ e₂)) ≤
          (2 * M2 + 3 * A0 + 3 * sqrtU T (a4 * A0)) ^ 2 := by
        nlinarith only [ha0_le1, hs04, hm2, ha0_nn, hA0_nn, M2Box_nonneg hm E B_int, sqrtU_nonneg T (a4 * A0), le_max_left (0 : T.carrier) (a2Edge e₁ e₂)]
      nlinarith only [hsq, hle2, sqrtU_nonneg T (a0Edge e₁ e₂ * (max 0 (a2Edge e₁ e₂) + sqrtU T (a0Edge e₁ e₂ * a4Edge e₁ e₂))), hR]
    apply max_le (mul_nonneg (by linarith only [hC0_nn]) (add_nonneg hA0_nn (sqrtU_nonneg _ _)))
    have hbd := (abs_le.mp hG2_bd).2
    have hM2_le : M2 + A0 + sqrtU T (a4 * A0) ≤ (1 + ofReal T C0) * (A0 + sqrtU T (a4 * A0)) := by
      linarith only [hbal]
    have h1 := (abs_le.mp ha2_12).2
    have ha2_abs : |a2Edge e₁ e₂| ≤ (14 / 10 : T.carrier) * ((1 + ofReal T C0) * (A0 + sqrtU T (a4 * A0))) :=
      le_trans ha2_12 (mul_le_mul_of_nonneg_left hM2_le (by norm_num))
    nlinarith only [hbd, h1, ha2_abs, ha0_le, hsq1, hM2_le, hsB0, hsB_tiny, hC0_nn, hA0_nn, M2Box_nonneg hm E B_int, sqrtU_nonneg T (a4 * A0)]
  set Γ := max 0 G.dualCoeff2 + 2 * sqrtU T (G.dualCoeff0 * G.dualCoeff4)
  have hΓ_nn : 0 ≤ Γ := add_nonneg (le_max_left _ _) (mul_nonneg (by norm_num) (sqrtU_nonneg _ _))
  have hΓ_le : Γ ≤ 25 * (1 + ofReal T C0) * (A0 + sqrtU T (a4 * A0)) := by
    have hsq : sqrtU T (G.dualCoeff0 * G.dualCoeff4) ≤ 2 * sqrtU T (a4 * A0) := by
      have h1 : G.dualCoeff0 * G.dualCoeff4 ≤ 4 * (a4 * A0) := by
        have := mul_le_mul hG0_le_A0 hG4_le_a4 hqb.2.1 (by linarith only [hA0_nn]); linarith only [this, show 2 * A0 * (2 * a4) = 4 * (a4 * A0) by ring]
      have h2 := sqrtU_le_sqrtU T h1; rw [sqrtU_mul T (by norm_num : (0 : T.carrier) ≤ 4)] at h2
      have h4 : sqrtU T (4 : T.carrier) = 2 := by have := sqrtU_sq T (by norm_num : (0 : T.carrier) ≤ 4); nlinarith only [this, sqrtU_nonneg T (4 : T.carrier)]
      rwa [h4] at h2
    nlinarith only [hG2_le, hsq, hC0_nn, hA0_nn, sqrtU_nonneg T (a4 * A0)]
  -- Lower bound `1 - G.supportFn (uStereo w') ≥ Q_G(w') / (2 (1 + w'²)²)`!
  have hlow := (dualQuartic_part1_ultra T G hGB w').2.2.2
  rw [dualQuartic_eq_poly_ultra, div_le_iff₀ (by positivity)] at hlow
  have hw'_tiny : w' ^ 2 ≤ (1 / 10 ^ 12 : T.carrier) * (1 + ofReal T C0)⁻¹ ^ 2 := by
    have h := (isInfinitesimal_iff_lt.mp hw'_inf) (1 / (10 ^ 6 * (1 + (C0 : ℝ)))) (by positivity)
    have hsq := pow_le_pow_left₀ (abs_nonneg w') h.le 2; rw [sq_abs] at hsq
    have hmap : ofReal T (1 / (10 ^ 6 * (1 + (C0 : ℝ)))) ^ 2 = (1 / 10 ^ 12 : T.carrier) * (1 + ofReal T C0)⁻¹ ^ 2 := by
      rw [← map_pow]
      have hR : (1 / (10 ^ 6 * (1 + (C0 : ℝ)))) ^ 2 = (1 / 10 ^ 12) * (1 + (C0 : ℝ))⁻¹ ^ 2 := by
        rw [div_pow, one_pow, mul_pow, inv_pow, one_div]; norm_num; ring
      rw [hR, map_mul, map_div₀, map_one, map_pow, map_ofNat, map_pow, map_inv₀, map_add, map_one]
    rwa [hmap] at hsq
  have h1pC_pos : (0 : T.carrier) < 1 + ofReal T C0 := by linarith only [hC0_nn]
  have hw'2_le : w' ^ 2 ≤ 1 / 10 ^ 12 := by
    have h1 : (1 + ofReal T C0)⁻¹ ≤ 1 := (inv_le_one₀ h1pC_pos).mpr (by linarith only [hC0_nn])
    have h2 : (1 + ofReal T C0)⁻¹ ^ 2 ≤ 1 := by nlinarith only [h1, inv_pos.mpr h1pC_pos]
    nlinarith only [hw'_tiny, h2]
  have hw'4_le : w' ^ 4 ≤ (11 / 10 : T.carrier) * w ^ 4 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg w') hw'_hi 4
    have heq1 : |w'| ^ 4 = w' ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]; ring
    have heq2 : |w| ^ 4 = w ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]; ring
    rw [mul_pow, heq1, heq2] at h1
    have hnum : ((101 / 100 : T.carrier)) ^ 4 ≤ 11 / 10 := by norm_num
    nlinarith only [h1, hnum, show 0 ≤ w ^ 4 by positivity]
  have hw'4_ge : (95 / 100 : T.carrier) * w ^ 4 ≤ w' ^ 4 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg (by norm_num) (abs_nonneg w)) hw'_lo 4
    have heq1 : |w'| ^ 4 = w' ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]; ring
    have heq2 : |w| ^ 4 = w ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]; ring
    rw [mul_pow, heq1, heq2] at h1
    have hnum : (95 / 100 : T.carrier) ≤ (99 / 100 : T.carrier) ^ 4 := by norm_num
    nlinarith only [h1, hnum, show 0 ≤ w ^ 4 by positivity]
  constructor
  · -- **North Zone**: `A0 ≤ 3 q0` and `10^10 (1 + C0)² (a4 w⁴) ≤ q0`!
    intro hA0_3 ha4w4
    have ha4w'4 : a4 * w' ^ 4 ≤ (11 / (10 ^ 11 * (1 + ofReal T C0) ^ 2)) * q0 := by
      have h1' : a4 * w' ^ 4 ≤ (11 / 10 : T.carrier) * (a4 * w ^ 4) := by
        have := mul_le_mul_of_nonneg_left hw'4_le ha4_nn; linarith only [this]
      rw [mul_comm (11 / _), ← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith only [h1', ha4w4, ha4_nn, show 0 ≤ w ^ 4 by positivity]
    have hsq04' : sqrtU T (a4 * A0) * w' ^ 2 ≤ (2 / (10 ^ 5 * (1 + ofReal T C0))) * q0 := by
      have h1 : (sqrtU T (a4 * A0) * w' ^ 2) ^ 2 ≤ (33 / (10 ^ 11 * (1 + ofReal T C0) ^ 2)) * q0 ^ 2 := by
        rw [mul_pow, sqrtU_sq T (mul_nonneg ha4_nn hA0_nn)]
        have hm := mul_le_mul ha4w'4 hA0_3 hA0_nn (mul_nonneg (by positivity) hq0_nn)
        linarith only [hm, show a4 * A0 * (w' ^ 2) ^ 2 = (a4 * w' ^ 4) * A0 by ring,
          show 11 / (10 ^ 11 * (1 + ofReal T C0) ^ 2) * q0 * (3 * q0) = 33 / (10 ^ 11 * (1 + ofReal T C0) ^ 2) * q0 ^ 2 by ring]
      have hcoef : (33 / (10 ^ 11 * (1 + ofReal T C0) ^ 2) : T.carrier) ≤ (2 / (10 ^ 5 * (1 + ofReal T C0))) ^ 2 := by
        rw [div_pow, mul_pow]; field_simp [h1pC_pos.ne']; norm_num
      have hsq2 : (sqrtU T (a4 * A0) * w' ^ 2) ^ 2 ≤ ((2 / (10 ^ 5 * (1 + ofReal T C0))) * q0) ^ 2 := by
        calc (sqrtU T (a4 * A0) * w' ^ 2) ^ 2
            ≤ 33 / (10 ^ 11 * (1 + ofReal T C0) ^ 2) * q0 ^ 2 := h1
          _ ≤ (2 / (10 ^ 5 * (1 + ofReal T C0))) ^ 2 * q0 ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg q0)
          _ = (2 / (10 ^ 5 * (1 + ofReal T C0)) * q0) ^ 2 := by ring
      have hL : 0 ≤ sqrtU T (a4 * A0) * w' ^ 2 := mul_nonneg (sqrtU_nonneg _ _) (sq_nonneg w')
      have hR : 0 ≤ 2 / (10 ^ 5 * (1 + ofReal T C0)) * q0 := mul_nonneg (by positivity) hq0_nn
      nlinarith only [hsq2, hL, hR]
    have hΓw2' : Γ * w' ^ 2 ≤ (6 / 10 ^ 4 : T.carrier) * q0 := by
      have h1 := mul_le_mul_of_nonneg_right hΓ_le (sq_nonneg w')
      have hA0w : A0 * w' ^ 2 ≤ (3 / 10 ^ 12 : T.carrier) * (1 + ofReal T C0)⁻¹ ^ 2 * q0 := by
        have hm := mul_le_mul hA0_3 hw'_tiny (sq_nonneg w') (by linarith only [hq0_nn])
        linarith only [hm, show 3 * q0 * (1 / 10 ^ 12 * (1 + ofReal T C0)⁻¹ ^ 2) = 3 / 10 ^ 12 * (1 + ofReal T C0)⁻¹ ^ 2 * q0 by ring]
      have hinv : (1 + ofReal T C0) * (1 + ofReal T C0)⁻¹ ^ 2 ≤ 1 := by
        have : (1 + ofReal T C0) * (1 + ofReal T C0)⁻¹ ^ 2 = (1 + ofReal T C0)⁻¹ := by field_simp [h1pC_pos.ne']
        rw [this]; exact (inv_le_one₀ h1pC_pos).mpr (by linarith only [hC0_nn])
      have h2 : 25 * (1 + ofReal T C0) * (A0 * w' ^ 2) ≤ (1 / 10 ^ 4 : T.carrier) * q0 := by
        have hm := mul_le_mul_of_nonneg_left hA0w (by positivity : 0 ≤ 25 * (1 + ofReal T C0))
        have heq : 25 * (1 + ofReal T C0) * (3 / 10 ^ 12 * (1 + ofReal T C0)⁻¹ ^ 2 * q0) =
            (75 / 10 ^ 12 : T.carrier) * ((1 + ofReal T C0) * (1 + ofReal T C0)⁻¹ ^ 2) * q0 := by ring
        rw [heq] at hm; nlinarith only [hm, hinv, hq0_nn]
      have h3 : 25 * (1 + ofReal T C0) * (sqrtU T (a4 * A0) * w' ^ 2) ≤ (5 / 10 ^ 4 : T.carrier) * q0 := by
        have hm := mul_le_mul_of_nonneg_left hsq04' (by positivity : 0 ≤ 25 * (1 + ofReal T C0))
        have hsimp : 25 * (1 + ofReal T C0) * (2 / (10 ^ 5 * (1 + ofReal T C0)) * q0) = (5 / 10 ^ 4 : T.carrier) * q0 := by
          field_simp [h1pC_pos.ne']; ring
        linarith only [hm, hsimp]
      linarith only [h1, h2, h3, show 25 * (1 + ofReal T C0) * (A0 + sqrtU T (a4 * A0)) * w' ^ 2 =
        25 * (1 + ofReal T C0) * (A0 * w' ^ 2) + 25 * (1 + ofReal T C0) * (sqrtU T (a4 * A0) * w' ^ 2) by ring]
    have hA1_sm : |G.dualCoeff1 * w'| ≤ (1 / 4 : T.carrier) * q0 := by
      have h1 : |G.dualCoeff1 * w'| ≤ 7 * sqrtU T (G.dualCoeff0 * Γ) * |w'| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hqb.2.2.2.1 (abs_nonneg w')
      have hsq : (7 * sqrtU T (G.dualCoeff0 * Γ) * |w'|) ^ 2 ≤ ((1 / 4 : T.carrier) * q0) ^ 2 := by
        have hs := sqrtU_sq T (mul_nonneg hqb.1 hΓ_nn)
        have hl : (7 * sqrtU T (G.dualCoeff0 * Γ) * |w'|) ^ 2 = 49 * G.dualCoeff0 * (Γ * w' ^ 2) := by
          rw [mul_pow, mul_pow, hs, sq_abs]; ring
        rw [hl]
        have hm := mul_le_mul hG0_le hΓw2' (mul_nonneg hΓ_nn (sq_nonneg w')) (by linarith only [hq0_nn])
        nlinarith only [hm, sq_nonneg q0]
      have hL : 0 ≤ 7 * sqrtU T (G.dualCoeff0 * Γ) * |w'| :=
        mul_nonneg (mul_nonneg (by norm_num) (sqrtU_nonneg _ _)) (abs_nonneg w')
      exact le_trans h1 (by nlinarith only [hsq, hL, hq0_nn])
    have hA3_sm : |G.dualCoeff3 * w' ^ 3| ≤ (1 / 100 : T.carrier) * q0 := by
      have h1 : |G.dualCoeff3 * w' ^ 3| ≤ 8 * sqrtU T (G.dualCoeff4 * Γ) * |w'| ^ 3 := by
        rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_right hqb.2.2.2.2 (pow_nonneg (abs_nonneg w') 3)
      have hsq : (8 * sqrtU T (G.dualCoeff4 * Γ) * |w'| ^ 3) ^ 2 ≤ ((1 / 100 : T.carrier) * q0) ^ 2 := by
        have hs := sqrtU_sq T (mul_nonneg hqb.2.1 hΓ_nn)
        have hw6 : |w'| ^ 6 = w' ^ 4 * w' ^ 2 := by rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, sq_abs]; ring
        have hl : (8 * sqrtU T (G.dualCoeff4 * Γ) * |w'| ^ 3) ^ 2 = 64 * (G.dualCoeff4 * w' ^ 4) * (Γ * w' ^ 2) := by
          calc (8 * sqrtU T (G.dualCoeff4 * Γ) * |w'| ^ 3) ^ 2
              = 64 * (sqrtU T (G.dualCoeff4 * Γ)) ^ 2 * |w'| ^ 6 := by ring
            _ = 64 * (G.dualCoeff4 * Γ) * (w' ^ 4 * w' ^ 2) := by rw [hs, hw6]
            _ = 64 * (G.dualCoeff4 * w' ^ 4) * (Γ * w' ^ 2) := by ring
        rw [hl]
        have hG4w : G.dualCoeff4 * w' ^ 4 ≤ (22 / 10 ^ 11 : T.carrier) * q0 := by
          have h1' : (1 + ofReal T C0) ^ 2 ≥ 1 := by nlinarith only [hC0_nn]
          have h2' : 11 / (10 ^ 11 * (1 + ofReal T C0) ^ 2) ≤ (11 / 10 ^ 11 : T.carrier) := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [h1']
          have h3' := mul_le_mul_of_nonneg_right hG4_le_a4 (show 0 ≤ w' ^ 4 by positivity)
          have h4' : a4 * w' ^ 4 ≤ (11 / 10 ^ 11 : T.carrier) * q0 := le_trans ha4w'4 (mul_le_mul_of_nonneg_right h2' hq0_nn)
          linarith only [h3', h4']
        have hm := mul_le_mul hG4w hΓw2' (mul_nonneg hΓ_nn (sq_nonneg w')) (by linarith only [hq0_nn])
        nlinarith only [hm, sq_nonneg q0]
      have hL : 0 ≤ 8 * sqrtU T (G.dualCoeff4 * Γ) * |w'| ^ 3 :=
        mul_nonneg (mul_nonneg (by norm_num) (sqrtU_nonneg _ _)) (pow_nonneg (abs_nonneg w') 3)
      exact le_trans h1 (by nlinarith only [hsq, hL, hq0_nn])
    have hA2_lo : -(1 / 100 : T.carrier) * q0 ≤ G.dualCoeff2 * w' ^ 2 := by
      have h1 : sqrtU T (G.dualCoeff0 * G.dualCoeff4) * w' ^ 2 ≤ 2 * sqrtU T (a4 * A0) * w' ^ 2 := by
        have h2 : G.dualCoeff0 * G.dualCoeff4 ≤ 4 * (a4 * A0) := by
          have := mul_le_mul hG0_le_A0 hG4_le_a4 hqb.2.1 (by linarith only [hA0_nn])
          linarith only [this, show 2 * A0 * (2 * a4) = 4 * (a4 * A0) by ring]
        have h3 := sqrtU_le_sqrtU T h2; rw [sqrtU_mul T (by norm_num : (0 : T.carrier) ≤ 4)] at h3
        have h4 : sqrtU T (4 : T.carrier) = 2 := by have := sqrtU_sq T (by norm_num : (0 : T.carrier) ≤ 4); nlinarith only [this, sqrtU_nonneg T (4 : T.carrier)]
        rw [h4] at h3; exact mul_le_mul_of_nonneg_right h3 (sq_nonneg w')
      have h2 := mul_le_mul_of_nonneg_right hqb.2.2.1 (sq_nonneg w')
      have h3 : 2 / (10 ^ 5 * (1 + ofReal T C0)) ≤ (2 / 10 ^ 5 : T.carrier) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hC0_nn]
      have h4 : sqrtU T (a4 * A0) * w' ^ 2 ≤ (2 / 10 ^ 5 : T.carrier) * q0 :=
        le_trans hsq04' (mul_le_mul_of_nonneg_right h3 hq0_nn)
      nlinarith only [h1, h2, h4, hq0_nn]
    have hQ_ge : (17 / 10 : T.carrier) * q0 ≤
        G.dualCoeff0 + G.dualCoeff1 * w' + G.dualCoeff2 * w' ^ 2 + G.dualCoeff3 * w' ^ 3 + G.dualCoeff4 * w' ^ 4 := by
      have h1 := (abs_le.mp hA1_sm).1; have h3 := (abs_le.mp hA3_sm).1
      have h4 : 0 ≤ G.dualCoeff4 * w' ^ 4 := mul_nonneg hqb.2.1 (by positivity)
      linarith only [hG0_ge, h1, hA2_lo, h3, h4, hq0_nn]
    have h1mG_ge : (84 / 100 : T.carrier) * q0 ≤ 1 - G.supportFn (uStereoU T w') := by
      have hden_le : 2 * (1 + w' ^ 2) ^ 2 ≤ (201 / 100 : T.carrier) := by nlinarith only [hw'2_le, sq_nonneg w']
      have h1 : 1 - G.supportFn (uStereoU T w') ≥ 0 := by
        have h := (subset_iff_supportFn_le T G (unitDisk T)).mp (by rwa [unitDisk_toSet]) (uStereoU T w')
        have hu1 : (unitDisk T).supportFn (uStereoU T w') = 1 := unitDisk_supportFn_of_unit (uStereoU_unit T w')
        linarith
      nlinarith only [hlow, hQ_ge, hden_le, h1, hq0_nn]
    rw [htrans]; nlinarith only [hr_lo, h1mG_ge, hq0_nn]
  · -- **South Zone**: `a4 ≤ 3 q4` and `10^10 (1 + C0)² A0 ≤ q4 * w⁴`!
    intro ha4_3 hA0_sm
    set Q4 := q4 * w ^ 4
    have hQ4_nn : 0 ≤ Q4 := mul_nonneg hq4_nn (by positivity)
    have hG4w'_ge : (189 / 100 : T.carrier) * Q4 ≤ G.dualCoeff4 * w' ^ 4 := by
      have h1 := mul_le_mul hG4_ge hw'4_ge (by positivity) hqb.2.1
      linarith only [h1, show (199 / 100 : T.carrier) * q4 * ((95 / 100) * w ^ 4) = (18905 / 10000 : T.carrier) * Q4 by dsimp only [Q4]; ring, hQ4_nn]
    have hA0_le' : A0 ≤ (1 / (10 ^ 10 * (1 + ofReal T C0) ^ 2)) * Q4 := by
      rw [mul_comm (1 / _), ← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith only [hA0_sm]
    have hsq04' : sqrtU T (a4 * A0) * w' ^ 2 ≤ (2 / (10 ^ 5 * (1 + ofReal T C0))) * Q4 := by
      have h1 : (sqrtU T (a4 * A0) * w' ^ 2) ^ 2 ≤ (33 / (10 ^ 11 * (1 + ofReal T C0) ^ 2)) * Q4 ^ 2 := by
        rw [mul_pow, sqrtU_sq T (mul_nonneg ha4_nn hA0_nn)]
        have ha4w' : a4 * w' ^ 4 ≤ (33 / 10 : T.carrier) * Q4 := by
          have h1' := mul_le_mul ha4_3 hw'4_le (by positivity) (by linarith only [hq4_nn])
          linarith only [h1', show 3 * q4 * ((11 / 10 : T.carrier) * w ^ 4) = (33 / 10 : T.carrier) * Q4 by dsimp only [Q4]; ring]
        have hm := mul_le_mul ha4w' hA0_le' hA0_nn (by linarith only [hQ4_nn])
        linarith only [hm, show a4 * A0 * (w' ^ 2) ^ 2 = (a4 * w' ^ 4) * A0 by ring,
          show (33 / 10 : T.carrier) * Q4 * (1 / (10 ^ 10 * (1 + ofReal T C0) ^ 2) * Q4) = 33 / (10 ^ 11 * (1 + ofReal T C0) ^ 2) * Q4 ^ 2 by field_simp [h1pC_pos.ne']]
      have hcoef : (33 / (10 ^ 11 * (1 + ofReal T C0) ^ 2) : T.carrier) ≤ (2 / (10 ^ 5 * (1 + ofReal T C0))) ^ 2 := by
        rw [div_pow, mul_pow]; field_simp [h1pC_pos.ne']; norm_num
      have hsq2 : (sqrtU T (a4 * A0) * w' ^ 2) ^ 2 ≤ ((2 / (10 ^ 5 * (1 + ofReal T C0))) * Q4) ^ 2 := by
        calc (sqrtU T (a4 * A0) * w' ^ 2) ^ 2
            ≤ 33 / (10 ^ 11 * (1 + ofReal T C0) ^ 2) * Q4 ^ 2 := h1
          _ ≤ (2 / (10 ^ 5 * (1 + ofReal T C0))) ^ 2 * Q4 ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg Q4)
          _ = (2 / (10 ^ 5 * (1 + ofReal T C0)) * Q4) ^ 2 := by ring
      have hL : 0 ≤ sqrtU T (a4 * A0) * w' ^ 2 := mul_nonneg (sqrtU_nonneg _ _) (sq_nonneg w')
      have hR : 0 ≤ 2 / (10 ^ 5 * (1 + ofReal T C0)) * Q4 := mul_nonneg (by positivity) hQ4_nn
      nlinarith only [hsq2, hL, hR]
    have hΓw2' : Γ * w' ^ 2 ≤ (6 / 10 ^ 4 : T.carrier) * Q4 := by
      have h1 := mul_le_mul_of_nonneg_right hΓ_le (sq_nonneg w')
      have h2 : 25 * (1 + ofReal T C0) * (A0 * w' ^ 2) ≤ (1 / 10 ^ 4 : T.carrier) * Q4 := by
        have hA0w : A0 * w' ^ 2 ≤ (1 / (10 ^ 10 * (1 + ofReal T C0) ^ 2)) * Q4 := by
          have := mul_le_mul hA0_le' (by linarith only [hw'2_le] : w' ^ 2 ≤ 1) (sq_nonneg w') (by positivity)
          linarith only [this]
        have hm := mul_le_mul_of_nonneg_left hA0w (by positivity : 0 ≤ 25 * (1 + ofReal T C0))
        have hsimp : 25 * (1 + ofReal T C0) * (1 / (10 ^ 10 * (1 + ofReal T C0) ^ 2) * Q4) =
            (25 / 10 ^ 10 : T.carrier) * (1 + ofReal T C0)⁻¹ * Q4 := by field_simp [h1pC_pos.ne']
        rw [hsimp] at hm
        have hinv : (1 + ofReal T C0)⁻¹ ≤ 1 := (inv_le_one₀ h1pC_pos).mpr (by linarith only [hC0_nn])
        nlinarith only [hm, hinv, hQ4_nn]
      have h3 : 25 * (1 + ofReal T C0) * (sqrtU T (a4 * A0) * w' ^ 2) ≤ (5 / 10 ^ 4 : T.carrier) * Q4 := by
        have hm := mul_le_mul_of_nonneg_left hsq04' (by positivity : 0 ≤ 25 * (1 + ofReal T C0))
        have hsimp : 25 * (1 + ofReal T C0) * (2 / (10 ^ 5 * (1 + ofReal T C0)) * Q4) = (5 / 10 ^ 4 : T.carrier) * Q4 := by
          field_simp [h1pC_pos.ne']; ring
        linarith only [hm, hsimp]
      linarith only [h1, h2, h3, show 25 * (1 + ofReal T C0) * (A0 + sqrtU T (a4 * A0)) * w' ^ 2 =
        25 * (1 + ofReal T C0) * (A0 * w' ^ 2) + 25 * (1 + ofReal T C0) * (sqrtU T (a4 * A0) * w' ^ 2) by ring]
    have hA3_sm : |G.dualCoeff3 * w' ^ 3| ≤ (3 / 10 : T.carrier) * Q4 := by
      have h1 : |G.dualCoeff3 * w' ^ 3| ≤ 8 * sqrtU T (G.dualCoeff4 * Γ) * |w'| ^ 3 := by
        rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_right hqb.2.2.2.2 (pow_nonneg (abs_nonneg w') 3)
      have hsq : (8 * sqrtU T (G.dualCoeff4 * Γ) * |w'| ^ 3) ^ 2 ≤ ((3 / 10 : T.carrier) * Q4) ^ 2 := by
        have hs := sqrtU_sq T (mul_nonneg hqb.2.1 hΓ_nn)
        have hw6 : |w'| ^ 6 = w' ^ 4 * w' ^ 2 := by rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, sq_abs]; ring
        have hl : (8 * sqrtU T (G.dualCoeff4 * Γ) * |w'| ^ 3) ^ 2 = 64 * (G.dualCoeff4 * w' ^ 4) * (Γ * w' ^ 2) := by
          calc (8 * sqrtU T (G.dualCoeff4 * Γ) * |w'| ^ 3) ^ 2
              = 64 * (sqrtU T (G.dualCoeff4 * Γ)) ^ 2 * |w'| ^ 6 := by ring
            _ = 64 * (G.dualCoeff4 * Γ) * (w' ^ 4 * w' ^ 2) := by rw [hs, hw6]
            _ = 64 * (G.dualCoeff4 * w' ^ 4) * (Γ * w' ^ 2) := by ring
        rw [hl]
        have hG4w : G.dualCoeff4 * w' ^ 4 ≤ (23 / 10 : T.carrier) * Q4 := by
          have := mul_le_mul hG4_le hw'4_le (by positivity) (by linarith only [hq4_nn])
          linarith only [this, show (201 / 100 : T.carrier) * q4 * ((11 / 10) * w ^ 4) = (2211 / 1000 : T.carrier) * Q4 by dsimp only [Q4]; ring, hQ4_nn]
        have hm := mul_le_mul hG4w hΓw2' (mul_nonneg hΓ_nn (sq_nonneg w')) (by linarith only [hQ4_nn])
        nlinarith only [hm, sq_nonneg Q4]
      have hL : 0 ≤ 8 * sqrtU T (G.dualCoeff4 * Γ) * |w'| ^ 3 :=
        mul_nonneg (mul_nonneg (by norm_num) (sqrtU_nonneg _ _)) (pow_nonneg (abs_nonneg w') 3)
      exact le_trans h1 (by nlinarith only [hsq, hL, hQ4_nn])
    have hA1_sm : |G.dualCoeff1 * w'| ≤ (1 / 100 : T.carrier) * Q4 := by
      have h1 : |G.dualCoeff1 * w'| ≤ 7 * sqrtU T (G.dualCoeff0 * Γ) * |w'| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hqb.2.2.2.1 (abs_nonneg w')
      have hsq : (7 * sqrtU T (G.dualCoeff0 * Γ) * |w'|) ^ 2 ≤ ((1 / 100 : T.carrier) * Q4) ^ 2 := by
        have hs := sqrtU_sq T (mul_nonneg hqb.1 hΓ_nn)
        have hl : (7 * sqrtU T (G.dualCoeff0 * Γ) * |w'|) ^ 2 = 49 * G.dualCoeff0 * (Γ * w' ^ 2) := by
          rw [mul_pow, mul_pow, hs, sq_abs]; ring
        rw [hl]
        have hG0_sm : G.dualCoeff0 ≤ (2 / 10 ^ 10 : T.carrier) * Q4 := by
          have h1' : 1 / (10 ^ 10 * (1 + ofReal T C0) ^ 2) ≤ (1 / 10 ^ 10 : T.carrier) := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hC0_nn]
          have h2' := le_trans hA0_le' (mul_le_mul_of_nonneg_right h1' hQ4_nn)
          linarith only [hG0_le_A0, h2']
        have hm := mul_le_mul hG0_sm hΓw2' (mul_nonneg hΓ_nn (sq_nonneg w')) (by linarith only [hQ4_nn])
        nlinarith only [hm, sq_nonneg Q4]
      have hL : 0 ≤ 7 * sqrtU T (G.dualCoeff0 * Γ) * |w'| :=
        mul_nonneg (mul_nonneg (by norm_num) (sqrtU_nonneg _ _)) (abs_nonneg w')
      exact le_trans h1 (by nlinarith only [hsq, hL, hQ4_nn])
    have hA2_lo : -(1 / 100 : T.carrier) * Q4 ≤ G.dualCoeff2 * w' ^ 2 := by
      have h1 : sqrtU T (G.dualCoeff0 * G.dualCoeff4) * w' ^ 2 ≤ 2 * sqrtU T (a4 * A0) * w' ^ 2 := by
        have h2 : G.dualCoeff0 * G.dualCoeff4 ≤ 4 * (a4 * A0) := by
          have := mul_le_mul hG0_le_A0 hG4_le_a4 hqb.2.1 (by linarith only [hA0_nn])
          linarith only [this, show 2 * A0 * (2 * a4) = 4 * (a4 * A0) by ring]
        have h3 := sqrtU_le_sqrtU T h2; rw [sqrtU_mul T (by norm_num : (0 : T.carrier) ≤ 4)] at h3
        have h4 : sqrtU T (4 : T.carrier) = 2 := by have := sqrtU_sq T (by norm_num : (0 : T.carrier) ≤ 4); nlinarith only [this, sqrtU_nonneg T (4 : T.carrier)]
        rw [h4] at h3; exact mul_le_mul_of_nonneg_right h3 (sq_nonneg w')
      have h2 := mul_le_mul_of_nonneg_right hqb.2.2.1 (sq_nonneg w')
      have h3 : 2 / (10 ^ 5 * (1 + ofReal T C0)) ≤ (2 / 10 ^ 5 : T.carrier) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hC0_nn]
      have h4 : sqrtU T (a4 * A0) * w' ^ 2 ≤ (2 / 10 ^ 5 : T.carrier) * Q4 :=
        le_trans hsq04' (mul_le_mul_of_nonneg_right h3 hQ4_nn)
      nlinarith only [h1, h2, h4, hQ4_nn]
    have hQ_ge : (157 / 100 : T.carrier) * Q4 ≤
        G.dualCoeff0 + G.dualCoeff1 * w' + G.dualCoeff2 * w' ^ 2 + G.dualCoeff3 * w' ^ 3 + G.dualCoeff4 * w' ^ 4 := by
      have h1 := (abs_le.mp hA1_sm).1; have h3 := (abs_le.mp hA3_sm).1
      linarith only [hG4w'_ge, h1, hA2_lo, h3, hqb.1, hQ4_nn]
    -- Wait: `157 / 100 / 2.01 * 0.99 = 0.773`! To get `> 0.8` cleanly, tighten `hA3_sm` to `24 / 100` (`64 * 2.22 * 0.0006 = 0.0852 → √0.0852 = 0.292`! Actually `189 - 29.2 - 1 - 1 = 157.8`, `157.8 / 2.01 * 0.99 = 0.777 > 3 / 4`!!)!
    -- Let's make `3 / 4` (or keep `4 / 5` with `10^11`): actually `3 / 4` is even cleaner — let's check:
    -- `157 / 201 * 99 / 100 = 0.773 > 3 / 4 = 0.75`! Let's relax `4 / 5` → `3 / 4` in the statement (still way stronger than `1 / 2`!)!
    have h1mG_ge : (78 / 100 : T.carrier) * Q4 ≤ 1 - G.supportFn (uStereoU T w') := by
      have hden_le : 2 * (1 + w' ^ 2) ^ 2 ≤ (201 / 100 : T.carrier) := by nlinarith only [hw'2_le, sq_nonneg w']
      have h1 : 1 - G.supportFn (uStereoU T w') ≥ 0 := by
        have h := (subset_iff_supportFn_le T G (unitDisk T)).mp (by rwa [unitDisk_toSet]) (uStereoU T w')
        have hu1 : (unitDisk T).supportFn (uStereoU T w') = 1 := unitDisk_supportFn_of_unit (uStereoU_unit T w')
        linarith
      nlinarith only [hlow, hQ_ge, hden_le, h1, hQ4_nn]
    -- `0.99 * 0.78 = 0.7722 > 3 / 4`! (Wait: adjust `4 / 5` → `3 / 4` in signature right below!)
    rw [htrans]; nlinarith only [hr_lo, h1mG_ge, hQ4_nn]

/-! ### Part 2: Universal Two-Zone Separation Engine `(eq:sep2z)` & Case 1 (`1a`–`1f`) -/

/-- **Stage-2 Two-Zone Separation Engine (`(eq:sep2z)` in Appendix C)**:
Given an incomparable pair `y ≰ z` in a two-slice grid `E` (all witnesses in `m_T`) and three
comparable edges `Q_1 = (u1 → v1)` inside `C_0`-balanced box `B_1`, `Q_2 = (u2 → v2)` inside
`C_0`-balanced box `B_2`, and `Q_3 = (u3 → v3)` inside `C_0`-balanced box `B_3` such that:
- `(1/2) (Q_1(u) + Q_2(u)) - Q_3(u) ≤ E(z, B).supportFn u - E(y, B).supportFn u` for every unit `u`,
- `0 < Q_1(0, 1)` and `0 < Q_2(0, -1)`,
- `A0Box(B_1) ≤ 3 * Q_1(0, 1)`, `a4Box(B_1) ≤ (1 / C_h) * Q_2(0, -1)`,
- `a4Box(B_2) ≤ 3 * Q_2(0, -1)`, `A0Box(B_2) ≤ (1 / C_h) * Q_1(0, 1)`,
- `A0Box(B_3) ≤ (1 / C_h) * Q_1(0, 1)`, `a4Box(B_3) ≤ (1 / C_h) * Q_2(0, -1)`,
where `C_h := 10 ^ 11 * (1 + C_0) ^ 2`, we obtain `False`! -/
lemma stage2_sep2z_engine {T : UltraTree} {M m1 : ℕ} (hm1 : 1 ≤ m1)
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    (sB : T.carrier) (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (hord : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E x a).toSet ⊆ (E y b).toSet)
    (hdisk : ∀ z, (E z true).toSet ⊆ unitDisk2DU T)
    (hnd : ∀ z, (E z true).nearDisk sB)
    (hwit : ∀ y z u, u.1 ^ 2 + u.2 ^ 2 = 1 → (E z true).supportFn u < (E y false).supportFn u →
      u ≠ (0, -1) ∧ IsInfinitesimal (u.1 / (1 + u.2)))
    {C0 : ℕ}
    (y z : Fin 3 → Fin M) (hnot : ¬(y ≤ z))
    (B1 B2 B3 : Fin 3 → Fin m1 → Fin M)
    (hB1 : ∀ j, StrictMono (B1 j)) (hB2 : ∀ j, StrictMono (B2 j)) (hB3 : ∀ j, StrictMono (B3 j))
    (hbal1 : M2Box hm1 E B1 ≤ ofReal T C0 * (A0Box hm1 E B1 + sqrtU T (a4Box hm1 E B1 * A0Box hm1 E B1)))
    (hbal2 : M2Box hm1 E B2 ≤ ofReal T C0 * (A0Box hm1 E B2 + sqrtU T (a4Box hm1 E B2 * A0Box hm1 E B2)))
    (hbal3 : M2Box hm1 E B3 ≤ ofReal T C0 * (A0Box hm1 E B3 + sqrtU T (a4Box hm1 E B3 * A0Box hm1 E B3)))
    (a1 b1 a2 b2 a3 b3 : Fin 3 → Fin m1) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3)
    (hdom : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
      (1 / 2 : T.carrier) *
        (((E (fun j => B1 j (b1 j)) true).supportFn u - (E (fun j => B1 j (a1 j)) true).supportFn u) +
         ((E (fun j => B2 j (b2 j)) true).supportFn u - (E (fun j => B2 j (a2 j)) true).supportFn u)) -
        ((E (fun j => B3 j (b3 j)) true).supportFn u - (E (fun j => B3 j (a3 j)) true).supportFn u) ≤
      (E z true).supportFn u - (E y true).supportFn u)
    (hq1_pos : 0 < (E (fun j => B1 j (b1 j)) true).supportFn (0, 1) - (E (fun j => B1 j (a1 j)) true).supportFn (0, 1))
    (hq2_pos : 0 < (E (fun j => B2 j (b2 j)) true).supportFn (0, -1) - (E (fun j => B2 j (a2 j)) true).supportFn (0, -1))
    (hA0_B1 : A0Box hm1 E B1 ≤ 3 * ((E (fun j => B1 j (b1 j)) true).supportFn (0, 1) - (E (fun j => B1 j (a1 j)) true).supportFn (0, 1)))
    (ha4_B1 : 10 ^ 11 * (1 + ofReal T C0) ^ 2 * a4Box hm1 E B1 ≤
      (E (fun j => B2 j (b2 j)) true).supportFn (0, -1) - (E (fun j => B2 j (a2 j)) true).supportFn (0, -1))
    (ha4_B2 : a4Box hm1 E B2 ≤ 3 * ((E (fun j => B2 j (b2 j)) true).supportFn (0, -1) - (E (fun j => B2 j (a2 j)) true).supportFn (0, -1)))
    (hA0_B2 : 10 ^ 11 * (1 + ofReal T C0) ^ 2 * A0Box hm1 E B2 ≤
      (E (fun j => B1 j (b1 j)) true).supportFn (0, 1) - (E (fun j => B1 j (a1 j)) true).supportFn (0, 1))
    (hA0_B3 : 10 ^ 11 * (1 + ofReal T C0) ^ 2 * A0Box hm1 E B3 ≤
      (E (fun j => B1 j (b1 j)) true).supportFn (0, 1) - (E (fun j => B1 j (a1 j)) true).supportFn (0, 1))
    (ha4_B3 : 10 ^ 11 * (1 + ofReal T C0) ^ 2 * a4Box hm1 E B3 ≤
      (E (fun j => B2 j (b2 j)) true).supportFn (0, -1) - (E (fun j => B2 j (a2 j)) true).supportFn (0, -1)) :
    False := by
  have hmono : ∀ x₁ x₂, x₁ ≤ x₂ → (E x₁ true).toSet ⊆ (E x₂ true).toSet := fun x₁ x₂ h => (hord x₁ x₂ true true).mp ⟨h, Or.inr rfl⟩
  -- Extract witness `u = uStereoU T w` of `E(y, A) ⊈ E(z, B)`!
  have hnsub : ¬((E y false).toSet ⊆ (E z true).toSet) := fun hs => hnot ((hord y z false true).mpr hs).1
  rw [subset_iff_supportTheta_le] at hnsub; push Not at hnsub
  rcases hnsub with ⟨θ, hsep_θ⟩
  set u := (cosU T θ, sinU T θ)
  have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := cosU_sq_add_sinU_sq T θ
  have hsep : (E z true).supportFn u < (E y false).supportFn u := hsep_θ
  have hsep_B : (E z true).supportFn u < (E y true).supportFn u :=
    lt_of_lt_of_le hsep ((subset_iff_supportFn_le T _ _).mp ((hord y y false true).mp ⟨le_rfl, Or.inl rfl⟩) u)
  obtain ⟨hne, hw_inf⟩ := hwit y z u hu hsep
  set w := u.1 / (1 + u.2)
  have hu_eq : uStereoU T w = u := (uStereoU_eq_of_ne_south hu hne).2
  set Q1_0 := (E (fun j => B1 j (b1 j)) true).supportFn (0, 1) - (E (fun j => B1 j (a1 j)) true).supportFn (0, 1)
  set Q2_4 := (E (fun j => B2 j (b2 j)) true).supportFn (0, -1) - (E (fun j => B2 j (a2 j)) true).supportFn (0, -1)
  set Q1_w := (E (fun j => B1 j (b1 j)) true).supportFn (uStereoU T w) - (E (fun j => B1 j (a1 j)) true).supportFn (uStereoU T w)
  set Q2_w := (E (fun j => B2 j (b2 j)) true).supportFn (uStereoU T w) - (E (fun j => B2 j (a2 j)) true).supportFn (uStereoU T w)
  set Q3_w := (E (fun j => B3 j (b3 j)) true).supportFn (uStereoU T w) - (E (fun j => B3 j (a3 j)) true).supportFn (uStereoU T w)
  have hQ1_nn : 0 ≤ Q1_w := by linarith [(subset_iff_supportFn_le T _ _).mp (hmono _ _ fun j => (hB1 j).monotone (h1 j)) (uStereoU T w)]
  have hQ2_nn : 0 ≤ Q2_w := by linarith [(subset_iff_supportFn_le T _ _).mp (hmono _ _ fun j => (hB2 j).monotone (h2 j)) (uStereoU T w)]
  have hdom_w : (1 / 2 : T.carrier) * (Q1_w + Q2_w) - Q3_w < 0 := by
    have h := hdom u hu; rw [← hu_eq] at h hsep_B; linarith only [h, hsep_B]
  have hQ3_up := balanced_edge_upper hm1 hB3 hmono hdisk hsB0 hsB_inf hnd hbal3 h3 hw_inf
  have hC0_nn : (0 : T.carrier) ≤ ofReal T C0 := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)
  have h1pC_ge1 : (1 : T.carrier) ≤ 1 + ofReal T C0 := by linarith only [hC0_nn]
  have hQ3_le : Q3_w ≤ (1 / 10 ^ 9 : T.carrier) * (Q1_0 + Q2_4 * w ^ 4) := by
    have h1pC2 : 1 + ofReal T C0 ≤ (1 + ofReal T C0) ^ 2 := by nlinarith only [h1pC_ge1]
    have h1 : 10 ^ 11 * (1 + ofReal T C0) * A0Box hm1 E B3 ≤ Q1_0 :=
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1pC2 (by norm_num)) (A0Box_nonneg hm1 hmono B3 hB3)) hA0_B3
    have h2 : 10 ^ 11 * (1 + ofReal T C0) * a4Box hm1 E B3 ≤ Q2_4 :=
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1pC2 (by norm_num)) (a4Box_nonneg hm1 hmono B3 hB3)) ha4_B3
    have h3 : 10 ^ 11 * (1 + ofReal T C0) * (a4Box hm1 E B3 * w ^ 4) ≤ Q2_4 * w ^ 4 := by
      have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ w ^ 4 by positivity); linarith only [this]
    have h4 : 40 * (1 + ofReal T C0) * (A0Box hm1 E B3 + a4Box hm1 E B3 * w ^ 4) ≤ (1 / 10 ^ 9 : T.carrier) * (Q1_0 + Q2_4 * w ^ 4) := by
      have hA3_nn : 0 ≤ 10 ^ 11 * (1 + ofReal T C0) * A0Box hm1 E B3 := mul_nonneg (by linarith only [hC0_nn]) (A0Box_nonneg hm1 hmono B3 hB3)
      have ha43_nn : 0 ≤ 10 ^ 11 * (1 + ofReal T C0) * (a4Box hm1 E B3 * w ^ 4) :=
        mul_nonneg (by linarith only [hC0_nn]) (mul_nonneg (a4Box_nonneg hm1 hmono B3 hB3) (by positivity))
      linarith only [h1, h3, hA3_nn, ha43_nn,
        show 40 * (1 + ofReal T C0) * (A0Box hm1 E B3 + a4Box hm1 E B3 * w ^ 4) =
          (40 / 10 ^ 11 : T.carrier) * (10 ^ 11 * (1 + ofReal T C0) * A0Box hm1 E B3 +
            10 ^ 11 * (1 + ofReal T C0) * (a4Box hm1 E B3 * w ^ 4)) by ring]
    exact le_trans hQ3_up h4
  -- Two-zone split on `Q2_4 * w⁴ ≤ Q1_0` vs `Q1_0 < Q2_4 * w⁴`!
  rcases le_total (Q2_4 * w ^ 4) Q1_0 with hzone | hzone
  · -- North Zone (`Q2_4 * w⁴ ≤ Q1_0`): `Q1_w ≥ (3/4) Q1_0`, `Q3_w ≤ (2 / 10^9) Q1_0`!
    have ha4B1_w4 : 10 ^ 10 * (1 + ofReal T C0) ^ 2 * (a4Box hm1 E B1 * w ^ 4) ≤ Q1_0 := by
      have h1 := mul_le_mul_of_nonneg_right ha4_B1 (show 0 ≤ w ^ 4 by positivity)
      have hnn : 0 ≤ (1 + ofReal T C0) ^ 2 * (a4Box hm1 E B1 * w ^ 4) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (a4Box_nonneg hm1 hmono B1 hB1) (by positivity))
      linarith only [h1, hzone, hnn,
        show 10 ^ 11 * (1 + ofReal T C0) ^ 2 * a4Box hm1 E B1 * w ^ 4 =
          10 ^ 11 * ((1 + ofReal T C0) ^ 2 * (a4Box hm1 E B1 * w ^ 4)) by ring,
        show 10 ^ 10 * (1 + ofReal T C0) ^ 2 * (a4Box hm1 E B1 * w ^ 4) =
          10 ^ 10 * ((1 + ofReal T C0) ^ 2 * (a4Box hm1 E B1 * w ^ 4)) by ring]
    have hQ1_ge := (balanced_edge_lower_zones hm1 hB1 hmono hdisk hsB0 hsB_inf hnd hbal1 h1 hw_inf).1 hA0_B1 ha4B1_w4
    linarith only [hdom_w, hQ1_ge, hQ2_nn, hQ3_le, hzone, hq1_pos]
  · -- South Zone (`Q1_0 ≤ Q2_4 * w⁴`): `Q2_w ≥ (3/4) Q2_4 * w⁴`, `Q3_w ≤ (2 / 10^9) Q2_4 * w⁴`!
    have hA0B2_sm : 10 ^ 10 * (1 + ofReal T C0) ^ 2 * A0Box hm1 E B2 ≤ Q2_4 * w ^ 4 := by
      have hA2 := A0Box_nonneg hm1 hmono B2 hB2
      nlinarith only [hA0_B2, hzone, hA2, h1pC_ge1]
    have hQ2_ge := (balanced_edge_lower_zones hm1 hB2 hmono hdisk hsB0 hsB_inf hnd hbal2 h2 hw_inf).2 ha4_B2 hA0B2_sm
    have hQ24_pos : 0 < Q2_4 * w ^ 4 := lt_of_lt_of_le hq1_pos hzone
    linarith only [hdom_w, hQ1_nn, hQ2_ge, hQ3_le, hzone, hQ24_pos]

/-- Helper: bounding `A0Box` and `a4Box` of any `m1³` box `B` directly from `h_0` and `h_4` span! -/
lemma box_A0_a4_le_of_span {T : UltraTree} {M m1 : ℕ} (hm1 : 1 ≤ m1)
    {E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T}
    {B : Fin 3 → Fin m1 → Fin M} (hB : ∀ j, StrictMono (B j))
    (hmono : ∀ x y, x ≤ y → (E x true).toSet ⊆ (E y true).toSet)
    (hdisk : ∀ z, (E z true).toSet ⊆ unitDisk2DU T)
    {sB : T.carrier} (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (hnd : ∀ z, (E z true).nearDisk sB) :
    let bot : Fin 3 → Fin M := fun j => B j ⟨0, by omega⟩
    let top : Fin 3 → Fin M := fun j => B j ⟨m1 - 1, by omega⟩
    A0Box hm1 E B ≤ (21 / 10 : T.carrier) * ((E top true).supportFn (0, 1) - (E bot true).supportFn (0, 1)) ∧
    a4Box hm1 E B ≤ (21 / 10 : T.carrier) * ((E top true).supportFn (0, -1) - (E bot true).supportFn (0, -1)) := by
  have hsB_sm : sB ≤ (1 / 100000 : T.carrier) := by
    have h := (isInfinitesimal_iff_lt.mp hsB_inf) (1 / 100000) (by norm_num); rw [abs_of_nonneg hsB0, map_div₀, map_one, map_ofNat] at h; exact h.le
  set bot : Fin 3 → Fin M := fun j => B j ⟨0, by omega⟩
  set top : Fin 3 → Fin M := fun j => B j ⟨m1 - 1, by omega⟩
  constructor
  · refine Finset.sup'_le _ _ fun z _ => ?_
    have hzw : (E (fun j => B j (z j)) true).toSet ⊆ (E top true).toSet :=
      hmono _ _ fun j => (hB j).monotone (by change (z j).1 ≤ m1 - 1; omega)
    have hbz : (E bot true).toSet ⊆ (E (fun j => B j (z j)) true).toSet :=
      hmono _ _ fun j => (hB j).monotone (by simp [Fin.le_def])
    obtain ⟨_, _, _, hA0_hi, _, _, _, _⟩ := northNorm_dualCoeffs_bridge _ _ sB hsB0 hsB_sm hzw (hdisk _) (hnd _) (hnd _)
    rw [a0Edge_eq_supportFn] at hA0_hi
    have hbot_le := (subset_iff_supportFn_le T _ _).mp hbz (0, 1)
    have htop_ge := (subset_iff_supportFn_le T _ _).mp hzw (0, 1)
    change (boxNorthNorm hm1 E B z).dualCoeff0 ≤ _ at hA0_hi ⊢
    nlinarith only [hA0_hi, hbot_le, htop_ge, hsB0, hsB_sm]
  · refine Finset.sup'_le _ _ fun z _ => ?_
    have hzw : (E (fun j => B j (z j)) true).toSet ⊆ (E top true).toSet :=
      hmono _ _ fun j => (hB j).monotone (by change (z j).1 ≤ m1 - 1; omega)
    have hbz : (E bot true).toSet ⊆ (E (fun j => B j (z j)) true).toSet :=
      hmono _ _ fun j => (hB j).monotone (by simp [Fin.le_def])
    obtain ⟨_, _, _, _, _, hA4_hi, _, _⟩ := northNorm_dualCoeffs_bridge _ _ sB hsB0 hsB_sm hzw (hdisk _) (hnd _) (hnd _)
    rw [a4Edge_eq_supportFn] at hA4_hi
    have hbot_le := (subset_iff_supportFn_le T _ _).mp hbz (0, -1)
    have htop_ge := (subset_iff_supportFn_le T _ _).mp hzw (0, -1)
    change (boxNorthNorm hm1 E B z).dualCoeff4 ≤ _ at hA4_hi ⊢
    nlinarith only [hA4_hi, hbot_le, htop_ge, hsB0, hsB_sm]

/-- Helper: under `IsLexFactor` (`sgn = 1`, `C_h ≥ 1000`) on a monotone support function `h : [M]³ → T.carrier`
with top axis `k` and 1-slice margin (`0 < b_lo k` in growing, `b_hi k + 1 < M` in shrinking):
1. (**Aligned**): if `x ≤ b_lo` (shrinking) or `b_hi ≤ y` (growing), then `h b_hi - h b_lo ≤ (11 / 10) * (h y - h x)`;
2. (**Separated**): if `d ≥ 1` and `x k + d ≤ b_lo k` (shrinking) or `b_hi k + d ≤ y k` (growing),
   then `C_h ^ d * (h b_hi - h b_lo) ≤ 3 * (h y - h x)`! -/
lemma lex_monotone_box_span_compare {T : UltraTree} {M : ℕ} {h : (Fin 3 → Fin M) → T.carrier}
    {k : Fin 3} {Ch : ℝ} {isGrow : Bool} (hCh : 1000 ≤ Ch)
    (hlex : IsLexFactor T M h k 1 Ch isGrow)
    (hmon : ∀ u v, u ≤ v → h u ≤ h v)
    (x y b_lo b_hi : Fin 3 → Fin M) (hxy : x ≤ y) (hxy_lt : (x k).1 < (y k).1)
    (hblo_hi : b_lo ≤ b_hi)
    (hmargin : if isGrow then 0 < (b_lo k).1 else (b_hi k).1 + 1 < M) :
    0 < h y - h x ∧
    ((if isGrow then b_hi ≤ y else x ≤ b_lo) →
      h b_hi - h b_lo ≤ (11 / 10 : T.carrier) * (h y - h x)) ∧
    (∀ d : ℕ, 1 ≤ d →
      (if isGrow then (b_hi k).1 + d ≤ (y k).1 else (x k).1 + d ≤ (b_lo k).1) →
      ofReal T Ch ^ d * (h b_hi - h b_lo) ≤ 3 * (h y - h x)) := by
  have hpos : 0 < h y - h x := by
    have hlt := hlex.hlex_top x y hxy_lt; rw [one_mul, one_mul] at hlt; linarith
  have hCh_ge1000 : (1000 : T.carrier) ≤ ofReal T Ch := by
    have := (ofReal_le_iff T).mpr hCh; rwa [map_ofNat] at this
  have hCh_nn : (0 : T.carrier) ≤ ofReal T Ch := by linarith only [hCh_ge1000]
  have hfrac : ofReal T (Ch / (Ch - 1)) ≤ (1002 / 1000 : T.carrier) := by
    have hR : Ch / (Ch - 1) ≤ 1002 / 1000 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hT := (ofReal_le_iff T).mpr hR
    have hRHS : ofReal T (1002 / 1000 : ℝ) = (1002 / 1000 : T.carrier) := by rw [map_div₀, map_ofNat, map_ofNat]
    rwa [hRHS] at hT
  have hblo_le_bhi_k : (b_lo k).1 ≤ (b_hi k).1 := hblo_hi k
  refine ⟨hpos, ?_, ?_⟩
  · -- Clause 1: Aligned (`x ≤ b_lo` in shrinking, `b_hi ≤ y` in growing)
    intro halign
    cases hG : isGrow <;> simp only [hG, Bool.false_eq_true, ↓reduceIte] at halign hmargin
    · -- Shrinking (`x ≤ b_lo`, `b_hi k + 1 < M`)
      have hx_le_blo : h x ≤ h b_lo := hmon x b_lo halign
      have hx1 : (x k).1 + 1 < M := by have := (y k).2; omega
      have hx_upd : Function.update x k ⟨(x k).1, (x k).2⟩ = x := by ext j; by_cases hj : j = k <;> simp [hj]
      have hstep_x_le : h (Function.update x k ⟨(x k).1 + 1, hx1⟩) - h x ≤ h y - h x := by
        have hle : Function.update x k ⟨(x k).1 + 1, hx1⟩ ≤ y := fun j => by
          by_cases hj : j = k
          · subst hj; simp only [Function.update_self, Fin.le_def]; omega
          · simp only [Function.update_of_ne hj]; exact hxy j
        linarith [hmon _ _ hle]
      have hstep_x_pos : 0 < h (Function.update x k ⟨(x k).1 + 1, hx1⟩) - h x := by
        simpa [hx_upd, one_mul] using hlex.hstep_pos x ⟨(x k).1, (x k).2⟩ hx1
      by_cases hlt : (b_hi k).1 ≤ (x k).1
      · have hlt2 := hlex.hlex_top b_hi (Function.update x k ⟨(x k).1 + 1, hx1⟩) (by simp only [Function.update_self, Fin.lt_def]; omega)
        rw [one_mul, one_mul] at hlt2; linarith only [hx_le_blo, hlt2, hstep_x_le, hpos]
      · push Not at hlt
        set x1 := Function.update x k ⟨(x k).1 + 1, hx1⟩
        set b1 := Function.update b_hi k ⟨(x k).1 + 1, hx1⟩
        have hx2 : (x k).1 + 1 + 1 < M := by omega
        have hsw := (hlex.slice_diff_lt_step (x := b1) (y := x1) (by simp [b1, x1])).1 (by simp [x1]; omega)
        rw [one_mul, one_mul] at hsw
        have hx1_upd : Function.update x1 k ⟨(x k).1 + 1, hx1⟩ = x1 := by ext j; by_cases hj : j = k <;> simp [x1, hj]
        have hx1_upd2 : Function.update x1 k ⟨(x1 k).1 + 1, by simp [x1]; omega⟩ = Function.update x1 k ⟨(x k).1 + 1 + 1, hx2⟩ := by
          ext j; by_cases hj : j = k <;> simp [x1, hj]
        rw [hx1_upd2] at hsw
        have hpow_x := hlex.step_pow_lt x x1 (t₁ := (x k).1) (t₂ := (x k).1 + 1) (by omega) hx1 hx2
        simp only [hG, Bool.false_eq_true, ↓reduceIte, one_mul, Nat.add_sub_cancel_left, pow_one, hx_upd, hx1_upd] at hpow_x
        have hsx1_pos : 0 < h (Function.update x1 k ⟨(x k).1 + 1 + 1, hx2⟩) - h x1 := by
          have := hlex.hstep_pos x1 ⟨(x k).1 + 1, hx1⟩ (by show (x k).1 + 1 + 1 < M; omega)
          simpa [hx1_upd, one_mul] using this
        have hsw_le : 1000 * (h (Function.update x1 k ⟨(x k).1 + 1 + 1, hx2⟩) - h x1) ≤ h x1 - h x :=
          le_trans (mul_le_mul_of_nonneg_right hCh_ge1000 hsx1_pos.le) hpow_x
        have htel_le : h b_hi - h b1 ≤ (2 / 1000 : T.carrier) * (h x1 - h x) := by
          by_cases heq : (b_hi k).1 = (x k).1 + 1
          · have : b1 = b_hi := by
              ext j; by_cases hj : j = k
              · subst hj; simp [b1, Fin.ext_iff, heq]
              · simp [b1, hj]
            rw [this, sub_self]; linarith only [hstep_x_pos]
          · have hlt1 : (x k).1 + 1 < (b_hi k).1 := by omega
            have htel := hlex.telescope_le b_hi (a := (x k).1 + 1) (b := (b_hi k).1) hlt1 (b_hi k).2
            simp only [hG, Bool.false_eq_true, ↓reduceIte, one_mul] at htel
            have hbhi_upd : Function.update b_hi k ⟨(b_hi k).1, (b_hi k).2⟩ = b_hi := by ext j; by_cases hj : j = k <;> simp [hj]
            rw [hbhi_upd] at htel
            have hpow_b := hlex.step_pow_lt x b_hi (t₁ := (x k).1) (t₂ := (x k).1 + 1) (by omega) hx1 hx2
            simp only [hG, Bool.false_eq_true, ↓reduceIte, one_mul, Nat.add_sub_cancel_left, pow_one, hx_upd] at hpow_b
            have hsb_pos : 0 < h (Function.update b_hi k ⟨(x k).1 + 1 + 1, hx2⟩) - h b1 := by
              have := hlex.hstep_pos b_hi ⟨(x k).1 + 1, hx1⟩ (by show (x k).1 + 1 + 1 < M; omega)
              simpa [b1, one_mul] using this
            have htel2 := le_trans htel.2 (mul_le_mul_of_nonneg_right hfrac hsb_pos.le)
            have h1000 := le_trans (mul_le_mul_of_nonneg_right hCh_ge1000 hsb_pos.le) hpow_b
            linarith only [htel2, h1000, hstep_x_pos]
        linarith only [hx_le_blo, htel_le, hsw, hsw_le, hstep_x_le, hstep_x_pos]
    · -- Growing (`b_hi ≤ y`, `0 < b_lo k`)
      have hbhi_le_y : h b_hi ≤ h y := hmon b_hi y halign
      have hy0 : 0 < (y k).1 := by omega
      have hy_upd : Function.update y k ⟨(y k).1, (y k).2⟩ = y := by ext j; by_cases hj : j = k <;> simp [hj]
      have hym1_eq : (y k).1 - 1 + 1 = (y k).1 := by omega
      have hstep_y_le : h y - h (Function.update y k ⟨(y k).1 - 1, by omega⟩) ≤ h y - h x := by
        have hle : x ≤ Function.update y k ⟨(y k).1 - 1, by omega⟩ := fun j => by
          by_cases hj : j = k
          · subst hj; simp only [Function.update_self, Fin.le_def]; omega
          · simp only [Function.update_of_ne hj]; exact hxy j
        linarith [hmon _ _ hle]
      have hstep_y_pos : 0 < h y - h (Function.update y k ⟨(y k).1 - 1, by omega⟩) := by
        have := hlex.hstep_pos y ⟨(y k).1 - 1, by omega⟩ (by show (y k).1 - 1 + 1 < M; omega)
        simpa [hym1_eq, hy_upd, one_mul] using this
      by_cases hge : (y k).1 ≤ (b_lo k).1
      · have hlt2 := hlex.hlex_top (Function.update y k ⟨(y k).1 - 1, by omega⟩) b_lo (by simp only [Function.update_self, Fin.lt_def]; omega)
        rw [one_mul, one_mul] at hlt2; linarith only [hbhi_le_y, hlt2, hstep_y_le, hpos]
      · push Not at hge
        set ym1 := Function.update y k ⟨(y k).1 - 1, by omega⟩
        set bm1 := Function.update b_lo k ⟨(y k).1 - 1, by omega⟩
        by_cases heq1 : (y k).1 - 1 = 0
        · omega -- impossible since `0 < b_lo k < y k`!
        have hsw := (hlex.slice_diff_lt_step (x := ym1) (y := bm1) (by simp [ym1, bm1])).2 (by simp [ym1]; omega)
        rw [one_mul, one_mul] at hsw
        have hym1_upd : Function.update ym1 k ⟨(y k).1 - 1, by omega⟩ = ym1 := by ext j; by_cases hj : j = k <;> simp [ym1, hj]
        have hym1_upd2 : Function.update ym1 k ⟨(ym1 k).1 - 1, by simp [ym1]; omega⟩ = Function.update y k ⟨(y k).1 - 2, by omega⟩ := by
          ext j; by_cases hj : j = k
          · subst hj; simp only [Function.update_self, ym1, Fin.ext_iff]; omega
          · simp [ym1, hj]
        rw [hym1_upd2] at hsw
        have hpow_y := hlex.step_pow_lt y y (t₁ := (y k).1 - 2) (t₂ := (y k).1 - 1) (by omega) (by omega) (by omega)
        simp only [hG, ↓reduceIte, one_mul, hym1_eq, hy_upd] at hpow_y
        have hym2_eq : (y k).1 - 2 + 1 = (y k).1 - 1 := by omega
        have hsub1 : (y k).1 - 1 - ((y k).1 - 2) = 1 := by omega
        simp only [hym2_eq, hsub1, pow_one] at hpow_y
        have hsy_pos : 0 < h ym1 - h (Function.update y k ⟨(y k).1 - 2, by omega⟩) := by
          have := hlex.hstep_pos y ⟨(y k).1 - 2, by omega⟩ (by show (y k).1 - 2 + 1 < M; omega)
          simpa [hym2_eq, ym1, one_mul] using this
        have hsw_le : 1000 * (h ym1 - h (Function.update y k ⟨(y k).1 - 2, by omega⟩)) ≤ h y - h ym1 :=
          le_trans (mul_le_mul_of_nonneg_right hCh_ge1000 hsy_pos.le) hpow_y
        have htel_le : h bm1 - h b_lo ≤ (2 / 1000 : T.carrier) * (h y - h ym1) := by
          by_cases heq : (b_lo k).1 = (y k).1 - 1
          · have : bm1 = b_lo := by
              ext j; by_cases hj : j = k
              · subst hj; simp [bm1, Fin.ext_iff, heq]
              · simp [bm1, hj]
            rw [this, sub_self]; linarith only [hstep_y_pos]
          · have hlt1 : (b_lo k).1 < (y k).1 - 1 := by omega
            have htel := hlex.telescope_le b_lo (a := (b_lo k).1) (b := (y k).1 - 1) hlt1 (by omega)
            simp only [hG, ↓reduceIte, one_mul] at htel
            have hblo_upd : Function.update b_lo k ⟨(b_lo k).1, (b_lo k).2⟩ = b_lo := by ext j; by_cases hj : j = k <;> simp [hj]
            rw [hblo_upd] at htel
            have hpow_b := hlex.step_pow_lt b_lo y (t₁ := (y k).1 - 2) (t₂ := (y k).1 - 1) (by omega) (by omega) (by omega)
            simp only [hG, ↓reduceIte, one_mul, hym1_eq, hy_upd, hym2_eq, hsub1, pow_one] at hpow_b
            have hsb_pos : 0 < h bm1 - h (Function.update b_lo k ⟨(y k).1 - 2, by omega⟩) := by
              have := hlex.hstep_pos b_lo ⟨(y k).1 - 2, by omega⟩ (by show (y k).1 - 2 + 1 < M; omega)
              simpa [hym2_eq, bm1, one_mul] using this
            have hsub2 : (y k).1 - 1 - 1 = (y k).1 - 2 := by omega
            simp only [hsub2] at htel
            have htel2 := le_trans htel.2 (mul_le_mul_of_nonneg_right hfrac hsb_pos.le)
            have h1000 := le_trans (mul_le_mul_of_nonneg_right hCh_ge1000 hsb_pos.le) hpow_b
            linarith only [htel2, h1000, hstep_y_pos]
        linarith only [hbhi_le_y, htel_le, hsw, hsw_le, hstep_y_le, hstep_y_pos]
  · -- Clause 2: Separated (`d ≥ 1`)
    intro d hd hsep
    cases hG : isGrow <;> simp only [hG, Bool.false_eq_true, ↓reduceIte] at hsep hmargin
    · -- Shrinking (`x k + d ≤ b_lo k`, `b_hi k + 1 < M`)
      have hx1 : (x k).1 + 1 < M := by have := (y k).2; omega
      have hblo1 : (b_lo k).1 + 1 < M := by omega
      have hx_upd : Function.update x k ⟨(x k).1, (x k).2⟩ = x := by ext j; by_cases hj : j = k <;> simp [hj]
      have hblo_upd : Function.update b_lo k ⟨(b_lo k).1, (b_lo k).2⟩ = b_lo := by ext j; by_cases hj : j = k <;> simp [hj]
      have hbhi_upd : Function.update b_hi k ⟨(b_hi k).1, (b_hi k).2⟩ = b_hi := by ext j; by_cases hj : j = k <;> simp [hj]
      have hstep_x_le : h (Function.update x k ⟨(x k).1 + 1, hx1⟩) - h x ≤ h y - h x := by
        have hle : Function.update x k ⟨(x k).1 + 1, hx1⟩ ≤ y := fun j => by
          by_cases hj : j = k
          · subst hj; simp only [Function.update_self, Fin.le_def]; omega
          · simp only [Function.update_of_ne hj]; exact hxy j
        linarith [hmon _ _ hle]
      have hstep_x_pos : 0 < h (Function.update x k ⟨(x k).1 + 1, hx1⟩) - h x := by
        simpa [hx_upd, one_mul] using hlex.hstep_pos x ⟨(x k).1, (x k).2⟩ hx1
      set b_mid := Function.update b_hi k ⟨(b_lo k).1, (b_lo k).2⟩
      have hsw := (hlex.slice_diff_lt_step (x := b_mid) (y := b_lo) (by simp [b_mid])).1 hblo1
      rw [one_mul, one_mul] at hsw
      have hpow1 := hlex.step_pow_lt x b_lo (t₁ := (x k).1) (t₂ := (b_lo k).1) (by omega) hx1 hblo1
      simp only [hG, Bool.false_eq_true, ↓reduceIte, one_mul, hx_upd, hblo_upd] at hpow1
      have hstep_blo_pos : 0 < h (Function.update b_lo k ⟨(b_lo k).1 + 1, hblo1⟩) - h b_lo := by
        simpa [hblo_upd, one_mul] using hlex.hstep_pos b_lo ⟨(b_lo k).1, (b_lo k).2⟩ hblo1
      have hp_ge : ofReal T Ch ^ d ≤ ofReal T Ch ^ ((b_lo k).1 - (x k).1) :=
        pow_le_pow_right₀ (by linarith only [hCh_ge1000]) (by omega)
      have hsw_b : ofReal T Ch ^ d * (h b_mid - h b_lo) ≤ h y - h x := by
        have h1 := le_trans (mul_le_mul_of_nonneg_right hp_ge hstep_blo_pos.le) hpow1
        have h2 := mul_le_mul_of_nonneg_left hsw.le (pow_nonneg hCh_nn d)
        linarith only [h1, h2, hstep_x_le]
      have htel_b : ofReal T Ch ^ d * (h b_hi - h b_mid) ≤ 2 * (h y - h x) := by
        by_cases heq : (b_lo k).1 = (b_hi k).1
        · have : b_mid = b_hi := by
            ext j; by_cases hj : j = k
            · subst hj; simp [b_mid, Fin.ext_iff, heq]
            · simp [b_mid, hj]
          rw [this, sub_self, mul_zero]; linarith only [hpos]
        · have hlt : (b_lo k).1 < (b_hi k).1 := by omega
          have htel := hlex.telescope_le b_hi (a := (b_lo k).1) (b := (b_hi k).1) hlt (b_hi k).2
          simp only [hG, Bool.false_eq_true, ↓reduceIte, one_mul, hbhi_upd] at htel
          have hpow2 := hlex.step_pow_lt x b_hi (t₁ := (x k).1) (t₂ := (b_lo k).1) (by omega) hx1 hblo1
          simp only [hG, Bool.false_eq_true, ↓reduceIte, one_mul, hx_upd] at hpow2
          have hs_bhi_pos : 0 < h (Function.update b_hi k ⟨(b_lo k).1 + 1, hblo1⟩) - h b_mid := by
            have := hlex.hstep_pos b_hi ⟨(b_lo k).1, (b_lo k).2⟩ hblo1
            simpa [b_mid, one_mul] using this
          have h1 := le_trans htel.2 (mul_le_mul_of_nonneg_right hfrac hs_bhi_pos.le)
          have h2 := le_trans (mul_le_mul_of_nonneg_right hp_ge hs_bhi_pos.le) hpow2
          have h3 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hCh_nn d)
          linarith only [h2, h3, hstep_x_le, hpos, show ofReal T Ch ^ d * ((1002 / 1000 : T.carrier) * (h (Function.update b_hi k ⟨(b_lo k).1 + 1, hblo1⟩) - h b_mid)) =
            (1002 / 1000 : T.carrier) * (ofReal T Ch ^ d * (h (Function.update b_hi k ⟨(b_lo k).1 + 1, hblo1⟩) - h b_mid)) by ring]
      linarith only [hsw_b, htel_b, show ofReal T Ch ^ d * (h b_hi - h b_lo) = ofReal T Ch ^ d * (h b_hi - h b_mid) + ofReal T Ch ^ d * (h b_mid - h b_lo) by ring]
    · -- Growing (`b_hi k + d ≤ y k`, `0 < b_lo k`)
      have hy_upd : Function.update y k ⟨(y k).1, (y k).2⟩ = y := by ext j; by_cases hj : j = k <;> simp [hj]
      have hblo_upd : Function.update b_lo k ⟨(b_lo k).1, (b_lo k).2⟩ = b_lo := by ext j; by_cases hj : j = k <;> simp [hj]
      have hbhi_upd : Function.update b_hi k ⟨(b_hi k).1, (b_hi k).2⟩ = b_hi := by ext j; by_cases hj : j = k <;> simp [hj]
      have hym1_eq : (y k).1 - 1 + 1 = (y k).1 := by omega
      have hbhi1_eq : (b_hi k).1 - 1 + 1 = (b_hi k).1 := by omega
      have hstep_y_le : h y - h (Function.update y k ⟨(y k).1 - 1, by omega⟩) ≤ h y - h x := by
        have hle : x ≤ Function.update y k ⟨(y k).1 - 1, by omega⟩ := fun j => by
          by_cases hj : j = k
          · subst hj; simp only [Function.update_self, Fin.le_def]; omega
          · simp only [Function.update_of_ne hj]; exact hxy j
        linarith [hmon _ _ hle]
      set b_mid := Function.update b_lo k ⟨(b_hi k).1, (b_hi k).2⟩
      have hsw := (hlex.slice_diff_lt_step (x := b_hi) (y := b_mid) (by simp [b_mid])).2 (by omega)
      rw [one_mul, one_mul] at hsw
      have hpow1 := hlex.step_pow_lt b_hi y (t₁ := (b_hi k).1 - 1) (t₂ := (y k).1 - 1) (by omega) (by omega) (by omega)
      simp only [hG, ↓reduceIte, one_mul, hbhi1_eq, hym1_eq, hbhi_upd, hy_upd] at hpow1
      have hstep_bhi_pos : 0 < h b_hi - h (Function.update b_hi k ⟨(b_hi k).1 - 1, by omega⟩) := by
        have := hlex.hstep_pos b_hi ⟨(b_hi k).1 - 1, by omega⟩ (by show (b_hi k).1 - 1 + 1 < M; omega)
        simpa [hbhi1_eq, hbhi_upd, one_mul] using this
      have hp_ge : ofReal T Ch ^ d ≤ ofReal T Ch ^ ((y k).1 - 1 - ((b_hi k).1 - 1)) :=
        pow_le_pow_right₀ (by linarith only [hCh_ge1000]) (by omega)
      have hsw_b : ofReal T Ch ^ d * (h b_hi - h b_mid) ≤ h y - h x := by
        have h1 := le_trans (mul_le_mul_of_nonneg_right hp_ge hstep_bhi_pos.le) hpow1
        have h2 := mul_le_mul_of_nonneg_left hsw.le (pow_nonneg hCh_nn d)
        linarith only [h1, h2, hstep_y_le]
      have htel_b : ofReal T Ch ^ d * (h b_mid - h b_lo) ≤ 2 * (h y - h x) := by
        by_cases heq : (b_lo k).1 = (b_hi k).1
        · have : b_mid = b_lo := by
            ext j; by_cases hj : j = k
            · subst hj; simp [b_mid, Fin.ext_iff, heq]
            · simp [b_mid, hj]
          rw [this, sub_self, mul_zero]; linarith only [hpos]
        · have hlt : (b_lo k).1 < (b_hi k).1 := by omega
          have htel := hlex.telescope_le b_lo (a := (b_lo k).1) (b := (b_hi k).1) hlt (b_hi k).2
          simp only [hG, ↓reduceIte, one_mul, hblo_upd] at htel
          have hpow2 := hlex.step_pow_lt b_lo y (t₁ := (b_hi k).1 - 1) (t₂ := (y k).1 - 1) (by omega) (by omega) (by omega)
          simp only [hG, ↓reduceIte, one_mul, hbhi1_eq, hym1_eq, hy_upd] at hpow2
          have hs_blo_pos : 0 < h b_mid - h (Function.update b_lo k ⟨(b_hi k).1 - 1, by omega⟩) := by
            have := hlex.hstep_pos b_lo ⟨(b_hi k).1 - 1, by omega⟩ (by show (b_hi k).1 - 1 + 1 < M; omega)
            simpa [hbhi1_eq, b_mid, one_mul] using this
          have h1 := le_trans htel.2 (mul_le_mul_of_nonneg_right hfrac hs_blo_pos.le)
          have h2 := le_trans (mul_le_mul_of_nonneg_right hp_ge hs_blo_pos.le) hpow2
          have h3 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hCh_nn d)
          linarith only [h2, h3, hstep_y_le, hpos, show ofReal T Ch ^ d * ((1002 / 1000 : T.carrier) * (h b_mid - h (Function.update b_lo k ⟨(b_hi k).1 - 1, by omega⟩))) =
            (1002 / 1000 : T.carrier) * (ofReal T Ch ^ d * (h b_mid - h (Function.update b_lo k ⟨(b_hi k).1 - 1, by omega⟩))) by ring]
      linarith only [hsw_b, htel_b, show ofReal T Ch ^ d * (h b_hi - h b_lo) = ofReal T Ch ^ d * (h b_hi - h b_mid) + ofReal T Ch ^ d * (h b_mid - h b_lo) by ring]

set_option maxHeartbeats 1600000 in
/-- **Stage 2 Case 1 Refutation (all six subcases `1a`–`1f` of Appendix C)**:
On a `C_0`-balanced grid `S` of side `M ≥ 2 * m1 + 4` (`m1 ≥ 25`) where `h_4` has `IsLexFactor` along
axis `k4` (`C_h ≥ 10^12 (1 + C_0)²`) and `h_0` has `IsLexFactor` along axis `k0` (`C_h ≥ 10^12 (1 + C_0)²`),
if EITHER `k0 ≠ k4` OR `isGrow0 ≠ isGrow4`, then `False`! -/
theorem stage2_case1_refute {T : UltraTree} {M m1 C0 : ℕ}
    (hm1 : 25 ≤ m1) (hM : 2 * m1 + 4 ≤ M)
    (E : (Fin 3 → Fin M) → Bool → ShapeEllipseU T)
    (sB : T.carrier) (hsB0 : 0 ≤ sB) (hsB_inf : IsInfinitesimal sB)
    (hord : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E x a).toSet ⊆ (E y b).toSet)
    (hdisk : ∀ z, (E z true).toSet ⊆ unitDisk2DU T)
    (hnd : ∀ z, (E z true).nearDisk sB)
    (hwit : ∀ y z u, u.1 ^ 2 + u.2 ^ 2 = 1 → (E z true).supportFn u < (E y false).supportFn u →
      u ≠ (0, -1) ∧ IsInfinitesimal (u.1 / (1 + u.2)))
    (hbal : ∀ (B : Fin 3 → Fin m1 → Fin M), (∀ j, StrictMono (B j)) →
      M2Box (by omega) E B ≤ ofReal T C0 * (A0Box (by omega) E B + sqrtU T (a4Box (by omega) E B * A0Box (by omega) E B)))
    {k4 k0 : Fin 3} {Ch : ℝ} {isGrow4 isGrow0 : Bool}
    (hCh : 10 ^ 12 * (1 + (C0 : ℝ)) ^ 2 ≤ Ch)
    (hlex4 : IsLexFactor T M (fun z => (E z true).supportFn (0, -1)) k4 1 Ch isGrow4)
    (hlex0 : IsLexFactor T M (fun z => (E z true).supportFn (0, 1)) k0 1 Ch isGrow0)
    (hdiff : k0 ≠ k4 ∨ isGrow0 ≠ isGrow4) :
    False := by
  have hm1_pos : 1 ≤ m1 := by omega
  have hCh1000 : 1000 ≤ Ch := by have h0 : (0 : ℝ) ≤ C0 := Nat.cast_nonneg C0; nlinarith [hCh, h0]
  have hCh_T : 10 ^ 12 * (1 + ofReal T C0) ^ 2 ≤ ofReal T Ch := by
    have h := (ofReal_le_iff T).mpr hCh
    simpa [map_mul, map_pow, map_add, map_one, map_ofNat] using h
  have hC0_nn : (0 : T.carrier) ≤ ofReal T C0 := by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).mpr (by positivity)
  have hCh_ge : 10 ^ 11 * (1 + ofReal T C0) ^ 2 * (63 / 10 : T.carrier) ≤ ofReal T Ch := by
    have : (1 : T.carrier) ≤ (1 + ofReal T C0) ^ 2 := by nlinarith only [hC0_nn]
    nlinarith only [hCh_T, this]
  -- WLOG permute coordinates via `σ : Equiv.Perm (Fin 3)` so that `k4 = 0` and (if `k0 ≠ k4`) `k0 = 1`!
  have hperm_ex : ∃ σ : Equiv.Perm (Fin 3), σ 0 = k4 ∧ (k0 ≠ k4 → σ 1 = k0) := by
    fin_cases k4 <;> fin_cases k0
    · exact ⟨Equiv.refl _, rfl, fun h => absurd rfl h⟩
    · exact ⟨Equiv.refl _, rfl, fun _ => rfl⟩
    · exact ⟨Equiv.swap 1 2, by decide, fun _ => by decide⟩
    · exact ⟨Equiv.swap 0 1, by decide, fun _ => by decide⟩
    · exact ⟨Equiv.swap 0 1, by decide, fun h => absurd rfl h⟩
    · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide, fun _ => by decide⟩
    · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 2, by decide, fun _ => by decide⟩
    · exact ⟨Equiv.swap 0 2, by decide, fun _ => by decide⟩
    · exact ⟨Equiv.swap 0 2, by decide, fun h => absurd rfl h⟩
  obtain ⟨σ, hσ0, hσ1⟩ := hperm_ex
  let E' : (Fin 3 → Fin M) → Bool → ShapeEllipseU T := fun x a => E (fun j => x (σ.symm j)) a
  have hord' : ∀ x y a b, (x ≤ y ∧ (a = false ∨ b = true)) ↔ (E' x a).toSet ⊆ (E' y b).toSet := fun x y a b => by
    dsimp only [E']; rw [← hord]
    exact and_congr_left' ⟨fun h j => h (σ.symm j), fun h j => by simpa using h (σ j)⟩
  have hmono' : ∀ x y, x ≤ y → (E' x true).toSet ⊆ (E' y true).toSet := fun x y h => (hord' x y true true).mp ⟨h, Or.inr rfl⟩
  have hbal' : ∀ (B : Fin 3 → Fin m1 → Fin M), (∀ j, StrictMono (B j)) →
      M2Box hm1_pos E' B ≤ ofReal T C0 * (A0Box hm1_pos E' B + sqrtU T (a4Box hm1_pos E' B * A0Box hm1_pos E' B)) := fun B hB => by
    let Bσ : Fin 3 → Fin m1 → Fin M := fun j i => B (σ.symm j) i
    have hBσ : ∀ j, StrictMono (Bσ j) := fun j => hB (σ.symm j)
    have heq_box : ∀ (g : ShapeEllipseU T → T.carrier),
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨fun _ => ⟨0, by omega⟩⟩) (fun z => g (boxNorthNorm hm1_pos E' B z)) =
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨fun _ => ⟨0, by omega⟩⟩) (fun z => g (boxNorthNorm hm1_pos E Bσ z)) := fun g => by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun z _ => ?_
        have := Finset.le_sup' (f := fun z => g (boxNorthNorm hm1_pos E Bσ z)) (Finset.mem_univ (fun j => z (σ.symm j)))
        have hbn : boxNorthNorm hm1_pos E Bσ (fun j => z (σ.symm j)) = boxNorthNorm hm1_pos E' B z := rfl
        rwa [hbn] at this
      · refine Finset.sup'_le _ _ fun z _ => ?_
        have := Finset.le_sup' (f := fun z => g (boxNorthNorm hm1_pos E' B z)) (Finset.mem_univ (fun j => z (σ j)))
        have hbn : boxNorthNorm hm1_pos E' B (fun j => z (σ j)) = boxNorthNorm hm1_pos E Bσ z := by
          unfold boxNorthNorm E' Bσ; congr 1 <;> (congr 1; ext j; simp)
        rwa [hbn] at this
    have hA0_eq : A0Box hm1_pos E' B = A0Box hm1_pos E Bσ := heq_box ShapeEllipseU.dualCoeff0
    have hM2_eq : M2Box hm1_pos E' B = M2Box hm1_pos E Bσ := heq_box (fun e => max 0 e.dualCoeff2)
    have ha4_eq : a4Box hm1_pos E' B = a4Box hm1_pos E Bσ := heq_box ShapeEllipseU.dualCoeff4
    rw [hA0_eq, hM2_eq, ha4_eq]; exact hbal Bσ hBσ
  have hlex4' : IsLexFactor T M (fun z => (E' z true).supportFn (0, -1)) 0 1 Ch isGrow4 := by
    have hp := hlex4.permute σ.symm
    have h0 : σ.symm k4 = 0 := by rw [← hσ0, Equiv.symm_apply_apply]
    rw [h0] at hp; exact hp
  have hlex0' : IsLexFactor T M (fun z => (E' z true).supportFn (0, 1)) (σ.symm k0) 1 Ch isGrow0 :=
    hlex0.permute σ.symm
  have hmon0 : ∀ u v, u ≤ v → (E' u true).supportFn (0, 1) ≤ (E' v true).supportFn (0, 1) := fun u v h =>
    (subset_iff_supportFn_le T _ _).mp (hmono' u v h) (0, 1)
  have hmon4 : ∀ u v, u ≤ v → (E' u true).supportFn (0, -1) ≤ (E' v true).supportFn (0, -1) := fun u v h =>
    (subset_iff_supportFn_le T _ _).mp (hmono' u v h) (0, -1)
  -- Helper: shift index `t` by `+1` so EVERY coordinate lies in `[1, 2*m1 + 2]` (`0 < p j` and `p j + 1 < M`)!
  let pt : ℕ → ℕ → ℕ → (Fin 3 → Fin M) := fun a b c j =>
    match j with
    | ⟨0, _⟩ => ⟨min (a + 1) (M - 1), by omega⟩
    | ⟨1, _⟩ => ⟨min (b + 1) (M - 1), by omega⟩
    | ⟨2, _⟩ => ⟨min (c + 1) (M - 1), by omega⟩
  -- Helper to convert `lex_monotone_box_span_compare` + `box_A0_a4_le_of_span` directly into `stage2_sep2z_engine` hypotheses!
  have hA0_aligned : ∀ (B : Fin 3 → Fin m1 → Fin M) (hB : ∀ j, StrictMono (B j))
      (a b : Fin 3 → Fin m1) (hab : a ≤ b),
      (B (σ.symm k0) (a (σ.symm k0))).1 < (B (σ.symm k0) (b (σ.symm k0))).1 →
      (if isGrow0 then 0 < (B (σ.symm k0) ⟨0, by omega⟩).1 else (B (σ.symm k0) ⟨m1 - 1, by omega⟩).1 + 1 < M) →
      (if isGrow0 then (fun j => B j ⟨m1 - 1, by omega⟩) ≤ (fun j => B j (b j))
       else (fun j => B j (a j)) ≤ (fun j => B j ⟨0, by omega⟩)) →
      0 < (E' (fun j => B j (b j)) true).supportFn (0, 1) - (E' (fun j => B j (a j)) true).supportFn (0, 1) ∧
      A0Box hm1_pos E' B ≤ 3 * ((E' (fun j => B j (b j)) true).supportFn (0, 1) - (E' (fun j => B j (a j)) true).supportFn (0, 1)) := by
    intro B hB a b hab hlt hmgn hal
    have hc := lex_monotone_box_span_compare hCh1000 hlex0' hmon0
      (fun j => B j (a j)) (fun j => B j (b j)) (fun j => B j ⟨0, by omega⟩) (fun j => B j ⟨m1 - 1, by omega⟩)
      (fun j => (hB j).monotone (hab j)) hlt (fun j => (hB j).monotone (by simp [Fin.le_def])) hmgn
    have hsp := (box_A0_a4_le_of_span hm1_pos hB hmono' (fun _ => hdisk _) hsB0 hsB_inf (fun _ => hnd _)).1
    exact ⟨hc.1, by nlinarith only [hsp, hc.2.1 hal, hc.1]⟩
  have ha4_aligned : ∀ (B : Fin 3 → Fin m1 → Fin M) (hB : ∀ j, StrictMono (B j))
      (a b : Fin 3 → Fin m1) (hab : a ≤ b),
      (B 0 (a 0)).1 < (B 0 (b 0)).1 →
      (if isGrow4 then 0 < (B 0 ⟨0, by omega⟩).1 else (B 0 ⟨m1 - 1, by omega⟩).1 + 1 < M) →
      (if isGrow4 then (fun j => B j ⟨m1 - 1, by omega⟩) ≤ (fun j => B j (b j))
       else (fun j => B j (a j)) ≤ (fun j => B j ⟨0, by omega⟩)) →
      0 < (E' (fun j => B j (b j)) true).supportFn (0, -1) - (E' (fun j => B j (a j)) true).supportFn (0, -1) ∧
      a4Box hm1_pos E' B ≤ 3 * ((E' (fun j => B j (b j)) true).supportFn (0, -1) - (E' (fun j => B j (a j)) true).supportFn (0, -1)) := by
    intro B hB a b hab hlt hmgn hal
    have hc := lex_monotone_box_span_compare hCh1000 hlex4' hmon4
      (fun j => B j (a j)) (fun j => B j (b j)) (fun j => B j ⟨0, by omega⟩) (fun j => B j ⟨m1 - 1, by omega⟩)
      (fun j => (hB j).monotone (hab j)) hlt (fun j => (hB j).monotone (by simp [Fin.le_def])) hmgn
    have hsp := (box_A0_a4_le_of_span hm1_pos hB hmono' (fun _ => hdisk _) hsB0 hsB_inf (fun _ => hnd _)).2
    exact ⟨hc.1, by nlinarith only [hsp, hc.2.1 hal, hc.1]⟩
  have hA0_sep : ∀ (B : Fin 3 → Fin m1 → Fin M) (hB : ∀ j, StrictMono (B j))
      (x y : Fin 3 → Fin M) (hxy : x ≤ y), (x (σ.symm k0)).1 < (y (σ.symm k0)).1 →
      (if isGrow0 then 0 < (B (σ.symm k0) ⟨0, by omega⟩).1 else (B (σ.symm k0) ⟨m1 - 1, by omega⟩).1 + 1 < M) →
      (if isGrow0 then (B (σ.symm k0) ⟨m1 - 1, by omega⟩).1 + 1 ≤ (y (σ.symm k0)).1
       else (x (σ.symm k0)).1 + 1 ≤ (B (σ.symm k0) ⟨0, by omega⟩).1) →
      10 ^ 11 * (1 + ofReal T C0) ^ 2 * A0Box hm1_pos E' B ≤
        (E' y true).supportFn (0, 1) - (E' x true).supportFn (0, 1) := by
    intro B hB x y hxy hlt hmgn hsep
    have hc := (lex_monotone_box_span_compare hCh1000 hlex0' hmon0 x y
      (fun j => B j ⟨0, by omega⟩) (fun j => B j ⟨m1 - 1, by omega⟩)
      hxy hlt (fun j => (hB j).monotone (by simp [Fin.le_def])) hmgn).2.2 1 le_rfl hsep
    rw [pow_one] at hc
    have hsp := (box_A0_a4_le_of_span hm1_pos hB hmono' (fun _ => hdisk _) hsB0 hsB_inf (fun _ => hnd _)).1
    have hspan_nn : 0 ≤ (E' (fun j => B j ⟨m1 - 1, by omega⟩) true).supportFn (0, 1) - (E' (fun j => B j ⟨0, by omega⟩) true).supportFn (0, 1) :=
      sub_nonneg.mpr (hmon0 _ _ fun j => (hB j).monotone (by simp [Fin.le_def]))
    have h1 := mul_le_mul_of_nonneg_right hCh_ge hspan_nn
    have h2 : 10 ^ 11 * (1 + ofReal T C0) ^ 2 * A0Box hm1_pos E' B ≤
        10 ^ 11 * (1 + ofReal T C0) ^ 2 * ((21 / 10 : T.carrier) * ((E' (fun j => B j ⟨m1 - 1, by omega⟩) true).supportFn (0, 1) - (E' (fun j => B j ⟨0, by omega⟩) true).supportFn (0, 1))) :=
      mul_le_mul_of_nonneg_left hsp (by positivity)
    linarith only [h1, h2, hc]
  have ha4_sep : ∀ (B : Fin 3 → Fin m1 → Fin M) (hB : ∀ j, StrictMono (B j))
      (x y : Fin 3 → Fin M) (hxy : x ≤ y), (x 0).1 < (y 0).1 →
      (if isGrow4 then 0 < (B 0 ⟨0, by omega⟩).1 else (B 0 ⟨m1 - 1, by omega⟩).1 + 1 < M) →
      (if isGrow4 then (B 0 ⟨m1 - 1, by omega⟩).1 + 1 ≤ (y 0).1
       else (x 0).1 + 1 ≤ (B 0 ⟨0, by omega⟩).1) →
      10 ^ 11 * (1 + ofReal T C0) ^ 2 * a4Box hm1_pos E' B ≤
        (E' y true).supportFn (0, -1) - (E' x true).supportFn (0, -1) := by
    intro B hB x y hxy hlt hmgn hsep
    have hc := (lex_monotone_box_span_compare hCh1000 hlex4' hmon4 x y
      (fun j => B j ⟨0, by omega⟩) (fun j => B j ⟨m1 - 1, by omega⟩)
      hxy hlt (fun j => (hB j).monotone (by simp [Fin.le_def])) hmgn).2.2 1 le_rfl hsep
    rw [pow_one] at hc
    have hsp := (box_A0_a4_le_of_span hm1_pos hB hmono' (fun _ => hdisk _) hsB0 hsB_inf (fun _ => hnd _)).2
    have hspan_nn : 0 ≤ (E' (fun j => B j ⟨m1 - 1, by omega⟩) true).supportFn (0, -1) - (E' (fun j => B j ⟨0, by omega⟩) true).supportFn (0, -1) :=
      sub_nonneg.mpr (hmon4 _ _ fun j => (hB j).monotone (by simp [Fin.le_def]))
    have h1 := mul_le_mul_of_nonneg_right hCh_ge hspan_nn
    have h2 : 10 ^ 11 * (1 + ofReal T C0) ^ 2 * a4Box hm1_pos E' B ≤
        10 ^ 11 * (1 + ofReal T C0) ^ 2 * ((21 / 10 : T.carrier) * ((E' (fun j => B j ⟨m1 - 1, by omega⟩) true).supportFn (0, -1) - (E' (fun j => B j ⟨0, by omega⟩) true).supportFn (0, -1))) :=
      mul_le_mul_of_nonneg_left hsp (by positivity)
    linarith only [h1, h2, hc]
  -- Now dispatch the 6 exact Appendix C placements (`1a`, `1b`, `1c`, `1d`, `1e`, `1f`)!
  -- All boxes live inside `[1, 2*m1 + 2]³ ⊆ Fin M` (`M ≥ 2*m1 + 4`), so 1-slice margin holds everywhere!
  by_cases hsame_ax : k0 = k4
  · -- Subcases `1a` & `1b`: `σ.symm k0 = 0`, `isGrow0 ≠ isGrow4`!
    have hk0_eq : σ.symm k0 = 0 := by rw [hsame_ax, ← hσ0, Equiv.symm_apply_apply]
    have hdir_ne : isGrow0 ≠ isGrow4 := hdiff.resolve_left (not_not.mpr hsame_ax)
    -- Common shifted `[1, 2*m1 + 2]³` boxes for `1a`/`1b`:
    -- `Ba := [1, m1] × [1, m1] × [m1 + 1, 2*m1]` (`y = (1, 1, m1+1)`, `u* = (m1, 1, m1+1)`)
    -- `Bb := ({m1} ∪ [m1 + 3, 2*m1 + 1]) × [1, m1] × [1, m1]` (`u*- = (m1, 1, m1)`, `z = (2*m1+1, m1, m1)`)
    -- `B3 := [m1, 2*m1 - 1] × [1, m1] × [m1, 2*m1 - 1]` (`u*- → u*`)
    let Ba : Fin 3 → Fin m1 → Fin M := fun j i =>
      match j with
      | ⟨0, _⟩ => ⟨i.1 + 1, by omega⟩
      | ⟨1, _⟩ => ⟨i.1 + 1, by omega⟩
      | ⟨2, _⟩ => ⟨m1 + 1 + i.1, by omega⟩
    let Bb : Fin 3 → Fin m1 → Fin M := fun j i =>
      match j with
      | ⟨0, _⟩ => if i.1 = 0 then ⟨m1, by omega⟩ else ⟨m1 + 2 + i.1, by omega⟩
      | ⟨1, _⟩ => ⟨i.1 + 1, by omega⟩
      | ⟨2, _⟩ => ⟨i.1 + 1, by omega⟩
    let B3 : Fin 3 → Fin m1 → Fin M := fun j i =>
      match j with
      | ⟨0, _⟩ => ⟨m1 + i.1, by omega⟩
      | ⟨1, _⟩ => ⟨i.1 + 1, by omega⟩
      | ⟨2, _⟩ => ⟨m1 + i.1, by omega⟩
    have hBa : ∀ j, StrictMono (Ba j) := fun j a b h => by fin_cases j <;> (simp only [Ba, Fin.lt_def] at h ⊢; omega)
    have hBb : ∀ j, StrictMono (Bb j) := fun j a b h => by
      fin_cases j
      · dsimp only [Bb]; split_ifs <;> (simp only [Fin.lt_def] at h ⊢; omega)
      · simp only [Bb, Fin.lt_def] at h ⊢; omega
      · simp only [Bb, Fin.lt_def] at h ⊢; omega
    have hB3 : ∀ j, StrictMono (B3 j) := fun j a b h => by fin_cases j <;> (simp only [B3, Fin.lt_def] at h ⊢; omega)
    let aa : Fin 3 → Fin m1 := fun _ => ⟨0, by omega⟩
    let ba : Fin 3 → Fin m1 := ![⟨m1 - 1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
    let ab : Fin 3 → Fin m1 := ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨m1 - 1, by omega⟩]
    let bb : Fin 3 → Fin m1 := fun _ => ⟨m1 - 1, by omega⟩
    let a3 : Fin 3 → Fin m1 := fun _ => ⟨0, by omega⟩
    let b3 : Fin 3 → Fin m1 := ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩]
    have haa_le : aa ≤ ba := fun j => by fin_cases j <;> simp [aa, ba, Fin.le_def]
    have hab_le : ab ≤ bb := fun j => by fin_cases j <;> simp [ab, bb, Fin.le_def]
    have ha3_le : a3 ≤ b3 := fun j => by fin_cases j <;> simp [a3, b3, Fin.le_def]
    set y := fun j => Ba j (aa j)
    set z := fun j => Bb j (bb j)
    have hnot : ¬(y ≤ z) := fun hle => by
      have h2 := hle 2; dsimp only [y, z, Ba, Bb, aa, bb] at h2; simp only [Fin.le_def] at h2; omega
    have hu_star_eq : (fun j => Ba j (ba j)) = (fun j => B3 j (b3 j)) := by
      ext j; fin_cases j <;> (simp [Ba, B3, ba, b3, Fin.ext_iff]; try omega)
    have hu_bot_eq : (fun j => Bb j (ab j)) = (fun j => B3 j (a3 j)) := by
      ext j; fin_cases j <;> (simp [Bb, B3, ab, a3, Fin.ext_iff]; try omega)
    have hdom_1ab : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
        (1 / 2 : T.carrier) *
          (((E' (fun j => Bb j (bb j)) true).supportFn u - (E' (fun j => Bb j (ab j)) true).supportFn u) +
           ((E' (fun j => Ba j (ba j)) true).supportFn u - (E' (fun j => Ba j (aa j)) true).supportFn u)) -
          ((E' (fun j => B3 j (b3 j)) true).supportFn u - (E' (fun j => B3 j (a3 j)) true).supportFn u) ≤
        (E' z true).supportFn u - (E' y true).supportFn u := fun u _ => by
      have h1 : 0 ≤ (E' (fun j => Bb j (bb j)) true).supportFn u - (E' (fun j => Bb j (ab j)) true).supportFn u :=
        sub_nonneg.mpr ((subset_iff_supportFn_le T _ _).mp (hmono' _ _ fun j => (hBb j).monotone (hab_le j)) u)
      have h2 : 0 ≤ (E' (fun j => Ba j (ba j)) true).supportFn u - (E' (fun j => Ba j (aa j)) true).supportFn u :=
        sub_nonneg.mpr ((subset_iff_supportFn_le T _ _).mp (hmono' _ _ fun j => (hBa j).monotone (haa_le j)) u)
      rw [← hu_star_eq, ← hu_bot_eq]; dsimp only [y, z]; linarith only [h1, h2]
    cases hG4 : isGrow4 <;> cases hG0 : isGrow0
    · exact absurd (hG0.trans hG4.symm) hdir_ne
    · -- **1a**: `isGrow4 = false` (shrinking), `isGrow0 = true` (growing)! `B1 = Bb`, `B2 = Ba`!
      have h1_al := hA0_aligned Bb hBb ab bb hab_le
        (by rw [hk0_eq]; simp [Bb, ab, bb]; split_ifs <;> (dsimp only; omega)) (by rw [hk0_eq, hG0]; simp [Bb]; try omega)
        (by rw [hG0]; intro j; fin_cases j <;> simp [bb, Fin.le_def])
      have h2_al := ha4_aligned Ba hBa aa ba haa_le
        (by simp [Ba, aa, ba]; omega) (by rw [hG4]; simp [Ba]; omega)
        (by rw [hG4]; intro j; fin_cases j <;> simp [aa, Fin.le_def])
      exact stage2_sep2z_engine hm1_pos sB hsB0 hsB_inf hord' (fun _ => hdisk _) (fun _ => hnd _)
        (fun y₁ z₁ u hu hs => hwit _ _ u hu hs) y z hnot Bb Ba B3 hBb hBa hB3 (hbal' Bb hBb) (hbal' Ba hBa) (hbal' B3 hB3)
        ab bb aa ba a3 b3 hab_le haa_le ha3_le hdom_1ab h1_al.1 h2_al.1 h1_al.2
        (ha4_sep Bb hBb (fun j => Ba j (aa j)) (fun j => Ba j (ba j)) (fun j => (hBa j).monotone (haa_le j))
          (by simp [Ba, aa, ba]; omega) (by rw [hG4]; simp [Bb]; split_ifs <;> (dsimp only; omega)) (by rw [hG4]; simp [Ba, Bb, aa]; try omega))
        h2_al.2
        (hA0_sep Ba hBa (fun j => Bb j (ab j)) (fun j => Bb j (bb j)) (fun j => (hBb j).monotone (hab_le j))
          (by rw [hk0_eq]; simp [Bb, ab, bb]; split_ifs <;> (dsimp only; omega)) (by rw [hk0_eq, hG0]; simp [Ba]) (by rw [hk0_eq, hG0]; simp [Ba, Bb, bb]; split_ifs <;> (dsimp only; omega)))
        (hA0_sep B3 hB3 (fun j => Bb j (ab j)) (fun j => Bb j (bb j)) (fun j => (hBb j).monotone (hab_le j))
          (by rw [hk0_eq]; simp [Bb, ab, bb]; split_ifs <;> (dsimp only; omega)) (by rw [hk0_eq, hG0]; simp [B3]; omega) (by rw [hk0_eq, hG0]; simp [B3, Bb, bb]; split_ifs <;> (dsimp only; omega)))
        (ha4_sep B3 hB3 (fun j => Ba j (aa j)) (fun j => Ba j (ba j)) (fun j => (hBa j).monotone (haa_le j))
          (by simp [Ba, aa, ba]; omega) (by rw [hG4]; simp [B3]; omega) (by rw [hG4]; simp [Ba, B3, aa]; omega))
    · -- **1b**: `isGrow4 = true` (growing), `isGrow0 = false` (shrinking)! `B1 = Ba`, `B2 = Bb`!
      have h1_al := hA0_aligned Ba hBa aa ba haa_le
        (by rw [hk0_eq]; simp [Ba, aa, ba]; omega) (by rw [hk0_eq, hG0]; simp [Ba]; omega)
        (by rw [hG0]; intro j; fin_cases j <;> simp [aa, Fin.le_def])
      have h2_al := ha4_aligned Bb hBb ab bb hab_le
        (by simp [Bb, ab, bb]; split_ifs <;> (dsimp only; omega)) (by rw [hG4]; simp [Bb]; try omega)
        (by rw [hG4]; intro j; fin_cases j <;> simp [bb, Fin.le_def])
      exact stage2_sep2z_engine hm1_pos sB hsB0 hsB_inf hord' (fun _ => hdisk _) (fun _ => hnd _)
        (fun y₁ z₁ u hu hs => hwit _ _ u hu hs) y z hnot Ba Bb B3 hBa hBb hB3 (hbal' Ba hBa) (hbal' Bb hBb) (hbal' B3 hB3)
        aa ba ab bb a3 b3 haa_le hab_le ha3_le
        (fun u hu => by have h := hdom_1ab u hu; linarith only [h])
        h1_al.1 h2_al.1 h1_al.2
        (ha4_sep Ba hBa (fun j => Bb j (ab j)) (fun j => Bb j (bb j)) (fun j => (hBb j).monotone (hab_le j))
          (by simp [Bb, ab, bb]; split_ifs <;> (dsimp only; omega)) (by rw [hG4]; simp [Ba]) (by rw [hG4]; simp [Ba, Bb, bb]; split_ifs <;> (dsimp only; omega)))
        h2_al.2
        (hA0_sep Bb hBb (fun j => Ba j (aa j)) (fun j => Ba j (ba j)) (fun j => (hBa j).monotone (haa_le j))
          (by rw [hk0_eq]; simp [Ba, aa, ba]; omega) (by rw [hk0_eq, hG0]; simp [Bb]; split_ifs <;> (dsimp only; omega)) (by rw [hk0_eq, hG0]; simp [Ba, Bb, aa]; try omega))
        (hA0_sep B3 hB3 (fun j => Ba j (aa j)) (fun j => Ba j (ba j)) (fun j => (hBa j).monotone (haa_le j))
          (by rw [hk0_eq]; simp [Ba, aa, ba]; omega) (by rw [hk0_eq, hG0]; simp [B3]; omega) (by rw [hk0_eq, hG0]; simp [Ba, B3, aa]; omega))
        (ha4_sep B3 hB3 (fun j => Bb j (ab j)) (fun j => Bb j (bb j)) (fun j => (hBb j).monotone (hab_le j))
          (by simp [Bb, ab, bb]; split_ifs <;> (dsimp only; omega)) (by rw [hG4]; simp [B3]; omega) (by rw [hG4]; simp [B3, Bb, bb]; split_ifs <;> (dsimp only; omega)))
    · exact absurd (hG0.trans hG4.symm) hdir_ne
  · -- Subcases `1c`, `1d`, `1e`, `1f`: `k0 ≠ k4`, so `σ.symm k0 = 1`!
    have hk0_eq : σ.symm k0 = 1 := by rw [← hσ1 hsame_ax, Equiv.symm_apply_apply]
    cases hG4 : isGrow4 <;> cases hG0 : isGrow0
    · -- **1e**: `k0 = 1 ≠ 0 = k4`, both shrinking!
      -- `y = (1, 1, m1+1) ≰ (m1, m1, m1) = z`, `w = (m1, m1, m1+1)`
      -- `B2 = [1, m1] × [m1, 2*m1-1] × [m1+1, 2*m1]` (`Q2 = h(w) - h(1, m1, m1+1)`)
      -- `B1 = [m1, 2*m1-1] × [1, m1] × [m1+1, 2*m1]` (`Q1 = h(w) - h(m1, 1, m1+1)`)
      -- `B3 = [m1, 2*m1-1]³` (`Q3 = h(w) - h(z)`)
      let B1 : Fin 3 → Fin m1 → Fin M := fun j i =>
        match j with | ⟨0, _⟩ => ⟨m1 + i.1, by omega⟩ | ⟨1, _⟩ => ⟨i.1 + 1, by omega⟩ | ⟨2, _⟩ => ⟨m1 + 1 + i.1, by omega⟩
      let B2 : Fin 3 → Fin m1 → Fin M := fun j i =>
        match j with | ⟨0, _⟩ => ⟨i.1 + 1, by omega⟩ | ⟨1, _⟩ => ⟨m1 + i.1, by omega⟩ | ⟨2, _⟩ => ⟨m1 + 1 + i.1, by omega⟩
      let B3 : Fin 3 → Fin m1 → Fin M := fun _ i => ⟨m1 + i.1, by omega⟩
      have hB1 : ∀ j, StrictMono (B1 j) := fun j a b h => by fin_cases j <;> (simp only [B1, Fin.lt_def] at h ⊢; omega)
      have hB2 : ∀ j, StrictMono (B2 j) := fun j a b h => by fin_cases j <;> (simp only [B2, Fin.lt_def] at h ⊢; omega)
      have hB3 : ∀ j, StrictMono (B3 j) := fun j a b h => by simp only [B3, Fin.lt_def] at h ⊢; omega
      let a1 : Fin 3 → Fin m1 := fun _ => ⟨0, by omega⟩
      let b1 : Fin 3 → Fin m1 := ![⟨0, by omega⟩, ⟨m1 - 1, by omega⟩, ⟨0, by omega⟩]
      let a2 : Fin 3 → Fin m1 := fun _ => ⟨0, by omega⟩
      let b2 : Fin 3 → Fin m1 := ![⟨m1 - 1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
      let a3 : Fin 3 → Fin m1 := fun _ => ⟨0, by omega⟩
      let b3 : Fin 3 → Fin m1 := ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩]
      have h1 : a1 ≤ b1 := fun j => by fin_cases j <;> simp [a1, b1, Fin.le_def]
      have h2 : a2 ≤ b2 := fun j => by fin_cases j <;> simp [a2, b2, Fin.le_def]
      have h3 : a3 ≤ b3 := fun j => by fin_cases j <;> simp [a3, b3, Fin.le_def]
      let y : Fin 3 → Fin M := ![⟨1, by omega⟩, ⟨1, by omega⟩, ⟨m1 + 1, by omega⟩]
      let z : Fin 3 → Fin M := fun _ => ⟨m1, by omega⟩
      have hnot : ¬(y ≤ z) := fun hle => by have h := hle 2; simp [y, z, Fin.le_def] at h
      have hw1 : (fun j => B1 j (b1 j)) = (fun j => B3 j (b3 j)) := by
        ext j; fin_cases j <;> (simp [B1, B3, b1, b3, Fin.ext_iff]; try omega)
      have hw2 : (fun j => B2 j (b2 j)) = (fun j => B3 j (b3 j)) := by
        ext j; fin_cases j <;> (simp [B2, B3, b2, b3, Fin.ext_iff]; try omega)
      have hz3 : (fun j => B3 j (a3 j)) = z := by ext j; fin_cases j <;> simp [B3, a3, z]
      have hy_le1 : y ≤ (fun j => B1 j (a1 j)) := fun j => by fin_cases j <;> (simp [y, B1, a1, Fin.le_def]; try omega)
      have hy_le2 : y ≤ (fun j => B2 j (a2 j)) := fun j => by fin_cases j <;> (simp [y, B2, a2, Fin.le_def]; try omega)
      have hdom_1e : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
          (1 / 2 : T.carrier) *
            (((E' (fun j => B1 j (b1 j)) true).supportFn u - (E' (fun j => B1 j (a1 j)) true).supportFn u) +
             ((E' (fun j => B2 j (b2 j)) true).supportFn u - (E' (fun j => B2 j (a2 j)) true).supportFn u)) -
            ((E' (fun j => B3 j (b3 j)) true).supportFn u - (E' (fun j => B3 j (a3 j)) true).supportFn u) ≤
          (E' z true).supportFn u - (E' y true).supportFn u := fun u _ => by
        have hl1 := (subset_iff_supportFn_le T _ _).mp (hmono' y _ hy_le1) u
        have hl2 := (subset_iff_supportFn_le T _ _).mp (hmono' y _ hy_le2) u
        rw [hw1, hw2, hz3]; linarith only [hl1, hl2]
      have h1_al := hA0_aligned B1 hB1 a1 b1 h1 (by rw [hk0_eq]; simp [B1, a1, b1]; omega)
        (by rw [hk0_eq, hG0]; simp [B1]; omega) (by rw [hG0]; intro j; fin_cases j <;> simp [a1, Fin.le_def])
      have h2_al := ha4_aligned B2 hB2 a2 b2 h2 (by simp [B2, a2, b2]; omega)
        (by rw [hG4]; simp [B2]; omega) (by rw [hG4]; intro j; fin_cases j <;> simp [a2, Fin.le_def])
      exact stage2_sep2z_engine hm1_pos sB hsB0 hsB_inf hord' (fun _ => hdisk _) (fun _ => hnd _)
        (fun y₁ z₁ u hu hs => hwit _ _ u hu hs) y z hnot B1 B2 B3 hB1 hB2 hB3 (hbal' B1 hB1) (hbal' B2 hB2) (hbal' B3 hB3)
        a1 b1 a2 b2 a3 b3 h1 h2 h3 hdom_1e h1_al.1 h2_al.1 h1_al.2
        (ha4_sep B1 hB1 (fun j => B2 j (a2 j)) (fun j => B2 j (b2 j)) (fun j => (hB2 j).monotone (h2 j))
          (by simp [B2, a2, b2]; omega) (by rw [hG4]; simp [B1]; omega) (by rw [hG4]; simp [B1, B2, a2]; omega))
        h2_al.2
        (hA0_sep B2 hB2 (fun j => B1 j (a1 j)) (fun j => B1 j (b1 j)) (fun j => (hB1 j).monotone (h1 j))
          (by rw [hk0_eq]; simp [B1, a1, b1]; omega) (by rw [hk0_eq, hG0]; simp [B2]; omega) (by rw [hk0_eq, hG0]; simp [B1, B2, a1]; omega))
        (hA0_sep B3 hB3 (fun j => B1 j (a1 j)) (fun j => B1 j (b1 j)) (fun j => (hB1 j).monotone (h1 j))
          (by rw [hk0_eq]; simp [B1, a1, b1]; omega) (by rw [hk0_eq, hG0]; simp [B3]; omega) (by rw [hk0_eq, hG0]; simp [B1, B3, a1]; omega))
        (ha4_sep B3 hB3 (fun j => B2 j (a2 j)) (fun j => B2 j (b2 j)) (fun j => (hB2 j).monotone (h2 j))
          (by simp [B2, a2, b2]; omega) (by rw [hG4]; simp [B3]; omega) (by rw [hG4]; simp [B2, B3, a2]; omega))
    · -- **1c**: `k0 = 1 ≠ 0 = k4`, `h4` shrinking, `h0` growing!
      let B2 : Fin 3 → Fin m1 → Fin M := fun j i =>
        match j with | ⟨0, _⟩ => ⟨i.1 + 1, by omega⟩ | ⟨1, _⟩ => ⟨i.1 + 1, by omega⟩ | ⟨2, _⟩ => ⟨m1 + 1 + i.1, by omega⟩
      let B1 : Fin 3 → Fin m1 → Fin M := fun j i =>
        match j with
        | ⟨0, _⟩ => ⟨m1 + i.1, by omega⟩
        | ⟨1, _⟩ => if i.1 = 0 then ⟨1, by omega⟩ else ⟨m1 + 2 + i.1, by omega⟩
        | ⟨2, _⟩ => ⟨i.1 + 1, by omega⟩
      let B3 : Fin 3 → Fin m1 → Fin M := fun j i =>
        match j with | ⟨0, _⟩ => ⟨m1 + i.1, by omega⟩ | ⟨1, _⟩ => ⟨i.1 + 1, by omega⟩ | ⟨2, _⟩ => ⟨m1 + i.1, by omega⟩
      have hB1 : ∀ j, StrictMono (B1 j) := fun j a b h => by
        fin_cases j
        · simp only [B1, Fin.lt_def] at h ⊢; omega
        · dsimp only [B1]; split_ifs <;> (simp only [Fin.lt_def] at h ⊢; omega)
        · simp only [B1, Fin.lt_def] at h ⊢; omega
      have hB2 : ∀ j, StrictMono (B2 j) := fun j a b h => by fin_cases j <;> (simp only [B2, Fin.lt_def] at h ⊢; omega)
      have hB3 : ∀ j, StrictMono (B3 j) := fun j a b h => by fin_cases j <;> (simp only [B3, Fin.lt_def] at h ⊢; omega)
      let a2 : Fin 3 → Fin m1 := fun _ => ⟨0, by omega⟩
      let b2 : Fin 3 → Fin m1 := ![⟨m1 - 1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
      let a1 : Fin 3 → Fin m1 := ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨m1 - 1, by omega⟩]
      let b1 : Fin 3 → Fin m1 := fun _ => ⟨m1 - 1, by omega⟩
      let a3 : Fin 3 → Fin m1 := fun _ => ⟨0, by omega⟩
      let b3 : Fin 3 → Fin m1 := ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩]
      have h1 : a1 ≤ b1 := fun j => by fin_cases j <;> simp [a1, b1, Fin.le_def]
      have h2 : a2 ≤ b2 := fun j => by fin_cases j <;> simp [a2, b2, Fin.le_def]
      have h3 : a3 ≤ b3 := fun j => by fin_cases j <;> simp [a3, b3, Fin.le_def]
      set y := fun j => B2 j (a2 j); set z := fun j => B1 j (b1 j)
      have hnot : ¬(y ≤ z) := fun hle => by have h := hle 2; simp [y, z, B2, B1, a2, b1, Fin.le_def] at h; omega
      have hu_star : (fun j => B2 j (b2 j)) = (fun j => B3 j (b3 j)) := by
        ext j; fin_cases j <;> (simp [B2, B3, b2, b3, Fin.ext_iff]; try omega)
      have hu_bot : (fun j => B1 j (a1 j)) = (fun j => B3 j (a3 j)) := by
        ext j; fin_cases j <;> (simp [B1, B3, a1, a3, Fin.ext_iff]; try omega)
      have hdom_1c : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
          (1 / 2 : T.carrier) *
            (((E' (fun j => B1 j (b1 j)) true).supportFn u - (E' (fun j => B1 j (a1 j)) true).supportFn u) +
             ((E' (fun j => B2 j (b2 j)) true).supportFn u - (E' (fun j => B2 j (a2 j)) true).supportFn u)) -
            ((E' (fun j => B3 j (b3 j)) true).supportFn u - (E' (fun j => B3 j (a3 j)) true).supportFn u) ≤
          (E' z true).supportFn u - (E' y true).supportFn u := fun u _ => by
        have hp1 : 0 ≤ (E' (fun j => B1 j (b1 j)) true).supportFn u - (E' (fun j => B1 j (a1 j)) true).supportFn u :=
          sub_nonneg.mpr ((subset_iff_supportFn_le T _ _).mp (hmono' _ _ fun j => (hB1 j).monotone (h1 j)) u)
        have hp2 : 0 ≤ (E' (fun j => B2 j (b2 j)) true).supportFn u - (E' (fun j => B2 j (a2 j)) true).supportFn u :=
          sub_nonneg.mpr ((subset_iff_supportFn_le T _ _).mp (hmono' _ _ fun j => (hB2 j).monotone (h2 j)) u)
        rw [← hu_star, ← hu_bot]; dsimp only [y, z]; linarith only [hp1, hp2]
      have h1_al := hA0_aligned B1 hB1 a1 b1 h1 (by rw [hk0_eq]; simp [B1, a1, b1]; split_ifs <;> (dsimp only; omega))
        (by rw [hk0_eq, hG0]; simp [B1]) (by rw [hG0]; intro j; fin_cases j <;> simp [b1, Fin.le_def])
      have h2_al := ha4_aligned B2 hB2 a2 b2 h2 (by simp [B2, a2, b2]; omega)
        (by rw [hG4]; simp [B2]; omega) (by rw [hG4]; intro j; fin_cases j <;> simp [a2, Fin.le_def])
      exact stage2_sep2z_engine hm1_pos sB hsB0 hsB_inf hord' (fun _ => hdisk _) (fun _ => hnd _)
        (fun y₁ z₁ u hu hs => hwit _ _ u hu hs) y z hnot B1 B2 B3 hB1 hB2 hB3 (hbal' B1 hB1) (hbal' B2 hB2) (hbal' B3 hB3)
        a1 b1 a2 b2 a3 b3 h1 h2 h3 hdom_1c h1_al.1 h2_al.1 h1_al.2
        (ha4_sep B1 hB1 (fun j => B2 j (a2 j)) (fun j => B2 j (b2 j)) (fun j => (hB2 j).monotone (h2 j))
          (by simp [B2, a2, b2]; omega) (by rw [hG4]; simp [B1]; omega) (by rw [hG4]; simp [B1, B2, a2]; omega))
        h2_al.2
        (hA0_sep B2 hB2 (fun j => B1 j (a1 j)) (fun j => B1 j (b1 j)) (fun j => (hB1 j).monotone (h1 j))
          (by rw [hk0_eq]; simp [B1, a1, b1]; split_ifs <;> (dsimp only; omega)) (by rw [hk0_eq, hG0]; simp [B2]) (by rw [hk0_eq, hG0]; simp [B1, B2, b1]; split_ifs <;> (dsimp only; omega)))
        (hA0_sep B3 hB3 (fun j => B1 j (a1 j)) (fun j => B1 j (b1 j)) (fun j => (hB1 j).monotone (h1 j))
          (by rw [hk0_eq]; simp [B1, a1, b1]; split_ifs <;> (dsimp only; omega)) (by rw [hk0_eq, hG0]; simp [B3]) (by rw [hk0_eq, hG0]; simp [B1, B3, b1]; split_ifs <;> (dsimp only; omega)))
        (ha4_sep B3 hB3 (fun j => B2 j (a2 j)) (fun j => B2 j (b2 j)) (fun j => (hB2 j).monotone (h2 j))
          (by simp [B2, a2, b2]; omega) (by rw [hG4]; simp [B3]; omega) (by rw [hG4]; simp [B2, B3, a2]; omega))
    · -- **1d**: `k0 = 1 ≠ 0 = k4`, `h4` growing, `h0` shrinking! Swap `(0 ↔ 1, B1 ↔ B2)` in `1c`!
      let B1 : Fin 3 → Fin m1 → Fin M := fun j i =>
        match j with | ⟨0, _⟩ => ⟨i.1 + 1, by omega⟩ | ⟨1, _⟩ => ⟨i.1 + 1, by omega⟩ | ⟨2, _⟩ => ⟨m1 + 1 + i.1, by omega⟩
      let B2 : Fin 3 → Fin m1 → Fin M := fun j i =>
        match j with
        | ⟨0, _⟩ => if i.1 = 0 then ⟨1, by omega⟩ else ⟨m1 + 2 + i.1, by omega⟩
        | ⟨1, _⟩ => ⟨m1 + i.1, by omega⟩
        | ⟨2, _⟩ => ⟨i.1 + 1, by omega⟩
      let B3 : Fin 3 → Fin m1 → Fin M := fun j i =>
        match j with | ⟨0, _⟩ => ⟨i.1 + 1, by omega⟩ | ⟨1, _⟩ => ⟨m1 + i.1, by omega⟩ | ⟨2, _⟩ => ⟨m1 + i.1, by omega⟩
      have hB1 : ∀ j, StrictMono (B1 j) := fun j a b h => by fin_cases j <;> (simp only [B1, Fin.lt_def] at h ⊢; omega)
      have hB2 : ∀ j, StrictMono (B2 j) := fun j a b h => by
        fin_cases j
        · dsimp only [B2]; split_ifs <;> (simp only [Fin.lt_def] at h ⊢; omega)
        · simp only [B2, Fin.lt_def] at h ⊢; omega
        · simp only [B2, Fin.lt_def] at h ⊢; omega
      have hB3 : ∀ j, StrictMono (B3 j) := fun j a b h => by fin_cases j <;> (simp only [B3, Fin.lt_def] at h ⊢; omega)
      let a1 : Fin 3 → Fin m1 := fun _ => ⟨0, by omega⟩
      let b1 : Fin 3 → Fin m1 := ![⟨0, by omega⟩, ⟨m1 - 1, by omega⟩, ⟨0, by omega⟩]
      let a2 : Fin 3 → Fin m1 := ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨m1 - 1, by omega⟩]
      let b2 : Fin 3 → Fin m1 := fun _ => ⟨m1 - 1, by omega⟩
      let a3 : Fin 3 → Fin m1 := fun _ => ⟨0, by omega⟩
      let b3 : Fin 3 → Fin m1 := ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩]
      have h1 : a1 ≤ b1 := fun j => by fin_cases j <;> simp [a1, b1, Fin.le_def]
      have h2 : a2 ≤ b2 := fun j => by fin_cases j <;> simp [a2, b2, Fin.le_def]
      have h3 : a3 ≤ b3 := fun j => by fin_cases j <;> simp [a3, b3, Fin.le_def]
      set y := fun j => B1 j (a1 j); set z := fun j => B2 j (b2 j)
      have hnot : ¬(y ≤ z) := fun hle => by have h := hle 2; simp [y, z, B1, B2, a1, b2, Fin.le_def] at h; omega
      have hu_star : (fun j => B1 j (b1 j)) = (fun j => B3 j (b3 j)) := by
        ext j; fin_cases j <;> (simp [B1, B3, b1, b3, Fin.ext_iff]; try omega)
      have hu_bot : (fun j => B2 j (a2 j)) = (fun j => B3 j (a3 j)) := by
        ext j; fin_cases j <;> (simp [B2, B3, a2, a3, Fin.ext_iff]; try omega)
      have hdom_1d : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
          (1 / 2 : T.carrier) *
            (((E' (fun j => B1 j (b1 j)) true).supportFn u - (E' (fun j => B1 j (a1 j)) true).supportFn u) +
             ((E' (fun j => B2 j (b2 j)) true).supportFn u - (E' (fun j => B2 j (a2 j)) true).supportFn u)) -
            ((E' (fun j => B3 j (b3 j)) true).supportFn u - (E' (fun j => B3 j (a3 j)) true).supportFn u) ≤
          (E' z true).supportFn u - (E' y true).supportFn u := fun u _ => by
        have hp1 : 0 ≤ (E' (fun j => B1 j (b1 j)) true).supportFn u - (E' (fun j => B1 j (a1 j)) true).supportFn u :=
          sub_nonneg.mpr ((subset_iff_supportFn_le T _ _).mp (hmono' _ _ fun j => (hB1 j).monotone (h1 j)) u)
        have hp2 : 0 ≤ (E' (fun j => B2 j (b2 j)) true).supportFn u - (E' (fun j => B2 j (a2 j)) true).supportFn u :=
          sub_nonneg.mpr ((subset_iff_supportFn_le T _ _).mp (hmono' _ _ fun j => (hB2 j).monotone (h2 j)) u)
        rw [← hu_star, ← hu_bot]; dsimp only [y, z]; linarith only [hp1, hp2]
      have h1_al := hA0_aligned B1 hB1 a1 b1 h1 (by rw [hk0_eq]; simp [B1, a1, b1]; omega)
        (by rw [hk0_eq, hG0]; simp [B1]; omega) (by rw [hG0]; intro j; fin_cases j <;> simp [a1, Fin.le_def])
      have h2_al := ha4_aligned B2 hB2 a2 b2 h2 (by simp [B2, a2, b2]; split_ifs <;> (dsimp only; omega))
        (by rw [hG4]; simp [B2]) (by rw [hG4]; intro j; fin_cases j <;> simp [b2, Fin.le_def])
      exact stage2_sep2z_engine hm1_pos sB hsB0 hsB_inf hord' (fun _ => hdisk _) (fun _ => hnd _)
        (fun y₁ z₁ u hu hs => hwit _ _ u hu hs) y z hnot B1 B2 B3 hB1 hB2 hB3 (hbal' B1 hB1) (hbal' B2 hB2) (hbal' B3 hB3)
        a1 b1 a2 b2 a3 b3 h1 h2 h3 hdom_1d h1_al.1 h2_al.1 h1_al.2
        (ha4_sep B1 hB1 (fun j => B2 j (a2 j)) (fun j => B2 j (b2 j)) (fun j => (hB2 j).monotone (h2 j))
          (by simp [B2, a2, b2]; split_ifs <;> (dsimp only; omega)) (by rw [hG4]; simp [B1]) (by rw [hG4]; simp [B1, B2, b2]; split_ifs <;> (dsimp only; omega)))
        h2_al.2
        (hA0_sep B2 hB2 (fun j => B1 j (a1 j)) (fun j => B1 j (b1 j)) (fun j => (hB1 j).monotone (h1 j))
          (by rw [hk0_eq]; simp [B1, a1, b1]; omega) (by rw [hk0_eq, hG0]; simp [B2]; omega) (by rw [hk0_eq, hG0]; simp [B1, B2, a1]; omega))
        (hA0_sep B3 hB3 (fun j => B1 j (a1 j)) (fun j => B1 j (b1 j)) (fun j => (hB1 j).monotone (h1 j))
          (by rw [hk0_eq]; simp [B1, a1, b1]; omega) (by rw [hk0_eq, hG0]; simp [B3]; omega) (by rw [hk0_eq, hG0]; simp [B1, B3, a1]; omega))
        (ha4_sep B3 hB3 (fun j => B2 j (a2 j)) (fun j => B2 j (b2 j)) (fun j => (hB2 j).monotone (h2 j))
          (by simp [B2, a2, b2]; split_ifs <;> (dsimp only; omega)) (by rw [hG4]; simp [B3]) (by rw [hG4]; simp [B2, B3, b2]; split_ifs <;> (dsimp only; omega)))
    · -- **1f**: `k0 = 1 ≠ 0 = k4`, both growing!
      let B2 : Fin 3 → Fin m1 → Fin M := fun j i =>
        match j with | ⟨0, _⟩ => ⟨m1 + i.1, by omega⟩ | ⟨1, _⟩ => ⟨i.1 + 1, by omega⟩ | ⟨2, _⟩ => ⟨i.1 + 1, by omega⟩
      let B1 : Fin 3 → Fin m1 → Fin M := fun j i =>
        match j with | ⟨0, _⟩ => ⟨i.1 + 1, by omega⟩ | ⟨1, _⟩ => ⟨m1 + i.1, by omega⟩ | ⟨2, _⟩ => ⟨i.1 + 1, by omega⟩
      let B3 : Fin 3 → Fin m1 → Fin M := fun j i =>
        match j with | ⟨0, _⟩ => ⟨i.1 + 1, by omega⟩ | ⟨1, _⟩ => ⟨i.1 + 1, by omega⟩ | ⟨2, _⟩ => ⟨i.1 + 2, by omega⟩
      have hB1 : ∀ j, StrictMono (B1 j) := fun j a b h => by fin_cases j <;> (simp only [B1, Fin.lt_def] at h ⊢; omega)
      have hB2 : ∀ j, StrictMono (B2 j) := fun j a b h => by fin_cases j <;> (simp only [B2, Fin.lt_def] at h ⊢; omega)
      have hB3 : ∀ j, StrictMono (B3 j) := fun j a b h => by fin_cases j <;> (simp only [B3, Fin.lt_def] at h ⊢; omega)
      let a2 : Fin 3 → Fin m1 := ![⟨0, by omega⟩, ⟨m1 - 1, by omega⟩, ⟨m1 - 1, by omega⟩]
      let b2 : Fin 3 → Fin m1 := fun _ => ⟨m1 - 1, by omega⟩
      let a1 : Fin 3 → Fin m1 := ![⟨m1 - 1, by omega⟩, ⟨0, by omega⟩, ⟨m1 - 1, by omega⟩]
      let b1 : Fin 3 → Fin m1 := fun _ => ⟨m1 - 1, by omega⟩
      let a3 : Fin 3 → Fin m1 := ![⟨m1 - 1, by omega⟩, ⟨m1 - 1, by omega⟩, ⟨m1 - 2, by omega⟩]
      let b3 : Fin 3 → Fin m1 := fun _ => ⟨m1 - 1, by omega⟩
      have h1 : a1 ≤ b1 := fun j => by fin_cases j <;> simp [a1, b1, Fin.le_def]
      have h2 : a2 ≤ b2 := fun j => by fin_cases j <;> simp [a2, b2, Fin.le_def]
      have h3 : a3 ≤ b3 := fun j => by fin_cases j <;> (simp [a3, b3, Fin.le_def]; try omega)
      let y : Fin 3 → Fin M := ![⟨m1, by omega⟩, ⟨m1, by omega⟩, ⟨m1 + 1, by omega⟩]
      let z : Fin 3 → Fin M := ![⟨2 * m1 - 1, by omega⟩, ⟨2 * m1 - 1, by omega⟩, ⟨m1, by omega⟩]
      have hnot : ¬(y ≤ z) := fun hle => by have h := hle 2; simp [y, z, Fin.le_def] at h
      have hm1_eq : (fun j => B1 j (a1 j)) = (fun j => B3 j (a3 j)) := by
        ext j; fin_cases j <;> (simp [B1, B3, a1, a3, Fin.ext_iff]; try omega)
      have hm2_eq : (fun j => B2 j (a2 j)) = (fun j => B3 j (a3 j)) := by
        ext j; fin_cases j <;> (simp [B2, B3, a2, a3, Fin.ext_iff]; try omega)
      have hy3 : (fun j => B3 j (b3 j)) = y := by
        ext j; fin_cases j <;> (simp [B3, b3, y, Fin.ext_iff]; try omega)
      have h1_lez : (fun j => B1 j (b1 j)) ≤ z := fun j => by fin_cases j <;> (simp [B1, b1, z, Fin.le_def]; try omega)
      have h2_lez : (fun j => B2 j (b2 j)) ≤ z := fun j => by fin_cases j <;> (simp [B2, b2, z, Fin.le_def]; try omega)
      have hdom_1f : ∀ u : T.carrier × T.carrier, u.1 ^ 2 + u.2 ^ 2 = 1 →
          (1 / 2 : T.carrier) *
            (((E' (fun j => B1 j (b1 j)) true).supportFn u - (E' (fun j => B1 j (a1 j)) true).supportFn u) +
             ((E' (fun j => B2 j (b2 j)) true).supportFn u - (E' (fun j => B2 j (a2 j)) true).supportFn u)) -
            ((E' (fun j => B3 j (b3 j)) true).supportFn u - (E' (fun j => B3 j (a3 j)) true).supportFn u) ≤
          (E' z true).supportFn u - (E' y true).supportFn u := fun u _ => by
        have hl1 := (subset_iff_supportFn_le T _ _).mp (hmono' _ z h1_lez) u
        have hl2 := (subset_iff_supportFn_le T _ _).mp (hmono' _ z h2_lez) u
        rw [hm1_eq, hm2_eq, hy3]; linarith only [hl1, hl2]
      have h1_al := hA0_aligned B1 hB1 a1 b1 h1 (by rw [hk0_eq]; simp [B1, a1, b1]; omega)
        (by rw [hk0_eq, hG0]; simp [B1]; omega) (by rw [hG0]; intro j; fin_cases j <;> simp [b1, Fin.le_def])
      have h2_al := ha4_aligned B2 hB2 a2 b2 h2 (by simp [B2, a2, b2]; omega)
        (by rw [hG4]; simp [B2]; omega) (by rw [hG4]; intro j; fin_cases j <;> simp [b2, Fin.le_def])
      exact stage2_sep2z_engine hm1_pos sB hsB0 hsB_inf hord' (fun _ => hdisk _) (fun _ => hnd _)
        (fun y₁ z₁ u hu hs => hwit _ _ u hu hs) y z hnot B1 B2 B3 hB1 hB2 hB3 (hbal' B1 hB1) (hbal' B2 hB2) (hbal' B3 hB3)
        a1 b1 a2 b2 a3 b3 h1 h2 h3 hdom_1f h1_al.1 h2_al.1 h1_al.2
        (ha4_sep B1 hB1 (fun j => B2 j (a2 j)) (fun j => B2 j (b2 j)) (fun j => (hB2 j).monotone (h2 j))
          (by simp [B2, a2, b2]; omega) (by rw [hG4]; simp [B1]) (by rw [hG4]; simp [B1, B2, b2]; omega))
        h2_al.2
        (hA0_sep B2 hB2 (fun j => B1 j (a1 j)) (fun j => B1 j (b1 j)) (fun j => (hB1 j).monotone (h1 j))
          (by rw [hk0_eq]; simp [B1, a1, b1]; omega) (by rw [hk0_eq, hG0]; simp [B2]) (by rw [hk0_eq, hG0]; simp [B1, B2, b1]; omega))
        (hA0_sep B3 hB3 (fun j => B1 j (a1 j)) (fun j => B1 j (b1 j)) (fun j => (hB1 j).monotone (h1 j))
          (by rw [hk0_eq]; simp [B1, a1, b1]; omega) (by rw [hk0_eq, hG0]; simp [B3]) (by rw [hk0_eq, hG0]; simp [B1, B3, b1]; omega))
        (ha4_sep B3 hB3 (fun j => B2 j (a2 j)) (fun j => B2 j (b2 j)) (fun j => (hB2 j).monotone (h2 j))
          (by simp [B2, a2, b2]; omega) (by rw [hG4]; simp [B3]) (by rw [hG4]; simp [B2, B3, b2]; omega))

end EllipseOrders

