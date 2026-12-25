module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.UltraEllipse
public import EllipseOrders.Proofs.Sym2Obstruction
public import EllipseOrders.Proofs.DualQuartic
public import EllipseOrders.Proofs.Linearization

@[expose] public section

noncomputable section

/-!
# Transferred Dual Quartics, `SO^+(2,1)` Boost Maps, Higher Derivatives, and `Sym₂` Support Nonconstancy

Bridges Phase 1 (`DualQuartic.lean`, `Linearization.lean`) and `Sym2Obstruction.lean` to
`ShapeEllipseU T` over every `T : UltraTree`, providing all shared tools needed by Phase 2
Track A (`SingleAxisWedges.lean`, `QuadSandwich.lean`, `HQuadClosure.lean`, `TwoSliceWall.lean`).
-/

namespace EllipseOrders

open Filter UltraTree ShapeEllipseU

/-! ### Part 1: `mkEllipseU` and `.real` Compatibility Lemmas for `dualQuartic` & `dualCoeff` -/

namespace ShapeEllipseU

@[simp] lemma uStereoU_real (w : ℝ) : uStereoU .real w = uStereo w := rfl

@[simp] lemma dualQuartic_toRealEllipse (e : ShapeEllipseU .real) (w : ℝ) :
    EllipseOrders.dualQuartic e.toRealEllipse w = e.dualQuartic w := rfl

@[simp] lemma dualCoeff0_toRealEllipse (e : ShapeEllipseU .real) :
    EllipseOrders.dualCoeff0 e.toRealEllipse = e.dualCoeff0 := rfl

@[simp] lemma dualCoeff1_toRealEllipse (e : ShapeEllipseU .real) :
    EllipseOrders.dualCoeff1 e.toRealEllipse = e.dualCoeff1 := rfl

@[simp] lemma dualCoeff2_toRealEllipse (e : ShapeEllipseU .real) :
    EllipseOrders.dualCoeff2 e.toRealEllipse = e.dualCoeff2 := rfl

@[simp] lemma dualCoeff3_toRealEllipse (e : ShapeEllipseU .real) :
    EllipseOrders.dualCoeff3 e.toRealEllipse = e.dualCoeff3 := rfl

@[simp] lemma dualCoeff4_toRealEllipse (e : ShapeEllipseU .real) :
    EllipseOrders.dualCoeff4 e.toRealEllipse = e.dualCoeff4 := rfl

@[simp] lemma uStereoU_mkU {F : ℕ → UltraTree} {U : Ultrafilter ℕ} (w : ∀ n, (F n).carrier) :
    uStereoU (.ultra F U) (mkU w) =
      (mkU (fun n => (uStereoU (F n) (w n)).1), mkU (fun n => (uStereoU (F n) (w n)).2)) := by
  simp only [uStereoU, mkU_ofNat, mkU_one, mkU_pow, mkU_mul, mkU_add, mkU_sub, mkU_div]

@[simp] lemma dualQuartic_mkEllipseU {F : ℕ → UltraTree} {U : Ultrafilter ℕ}
    (seq : ∀ n, ShapeEllipseU (F n)) (w : ∀ n, (F n).carrier) :
    (mkEllipseU (U := U) seq).dualQuartic (mkU w) =
      mkU (fun n => (seq n).dualQuartic (w n)) := by
  rw [dualQuartic, uStereoU_mkU, quadForm_mkEllipseU]
  simp only [mkEllipseU, mkU_one, mkU_pow, mkU_mul, mkU_add, mkU_sub]
  rfl

@[simp] lemma dualCoeff0_mkEllipseU {F : ℕ → UltraTree} {U : Ultrafilter ℕ}
    (seq : ∀ n, ShapeEllipseU (F n)) :
    (mkEllipseU (U := U) seq).dualCoeff0 = mkU (fun n => (seq n).dualCoeff0) := by
  simp only [dualCoeff0, mkEllipseU, mkU_one, mkU_sub, mkU_pow]

@[simp] lemma dualCoeff1_mkEllipseU {F : ℕ → UltraTree} {U : Ultrafilter ℕ}
    (seq : ∀ n, ShapeEllipseU (F n)) :
    (mkEllipseU (U := U) seq).dualCoeff1 = mkU (fun n => (seq n).dualCoeff1) := by
  simp only [dualCoeff1, mkEllipseU, mkU_ofNat, mkU_one, mkU_neg, mkU_mul, mkU_sub]

@[simp] lemma dualCoeff2_mkEllipseU {F : ℕ → UltraTree} {U : Ultrafilter ℕ}
    (seq : ∀ n, ShapeEllipseU (F n)) :
    (mkEllipseU (U := U) seq).dualCoeff2 = mkU (fun n => (seq n).dualCoeff2) := by
  simp only [dualCoeff2, mkEllipseU, mkU_ofNat, mkU_one, mkU_pow, mkU_mul, mkU_add, mkU_sub]

@[simp] lemma dualCoeff3_mkEllipseU {F : ℕ → UltraTree} {U : Ultrafilter ℕ}
    (seq : ∀ n, ShapeEllipseU (F n)) :
    (mkEllipseU (U := U) seq).dualCoeff3 = mkU (fun n => (seq n).dualCoeff3) := by
  simp only [dualCoeff3, mkEllipseU, mkU_ofNat, mkU_one, mkU_neg, mkU_mul, mkU_add]

@[simp] lemma dualCoeff4_mkEllipseU {F : ℕ → UltraTree} {U : Ultrafilter ℕ}
    (seq : ∀ n, ShapeEllipseU (F n)) :
    (mkEllipseU (U := U) seq).dualCoeff4 = mkU (fun n => (seq n).dualCoeff4) := by
  simp only [dualCoeff4, mkEllipseU, mkU_one, mkU_add, mkU_sub, mkU_pow]

@[simp] lemma supportDeriv3_mkEllipseU {F : ℕ → UltraTree} {U : Ultrafilter ℕ}
    (seq : ∀ n, ShapeEllipseU (F n)) (θ : ∀ n, (F n).carrier) :
    (mkEllipseU (U := U) seq).supportDeriv3 (mkU θ) =
      mkU (fun n => (seq n).supportDeriv3 (θ n)) := by
  rw [supportDeriv3, quadThetaDeriv1, cosU_ultra, sinU_ultra, det_mkEllipseU,
    halfWidth_mkEllipseU, supportDeriv1_mkEllipseU]
  simp only [mkEllipseU, mkU_ofNat, mkU_neg, mkU_mul, mkU_sub, mkU_pow, mkU_add, mkU_div]
  rfl

@[simp] lemma supportDeriv4_mkEllipseU {F : ℕ → UltraTree} {U : Ultrafilter ℕ}
    (seq : ∀ n, ShapeEllipseU (F n)) (θ : ∀ n, (F n).carrier) :
    (mkEllipseU (U := U) seq).supportDeriv4 (mkU θ) =
      mkU (fun n => (seq n).supportDeriv4 (θ n)) := by
  rw [supportDeriv4, quadThetaDeriv2, quadThetaDeriv1, quadTheta, quadForm,
    cosU_ultra, sinU_ultra, det_mkEllipseU, halfWidth_mkEllipseU, supportDeriv2_mkEllipseU]
  simp only [mkEllipseU, mkU_ofNat, mkU_neg, mkU_mul, mkU_sub, mkU_pow, mkU_add, mkU_div]
  rfl

lemma uStereoU_unit (T : UltraTree) (w : T.carrier) :
    (uStereoU T w).1 ^ 2 + (uStereoU T w).2 ^ 2 = 1 := by
  unfold uStereoU
  have hpos : (0 : T.carrier) < 1 + w ^ 2 := by positivity
  field_simp [hpos.ne']
  ring

/-! ### Part 2: Transferred Lemma 2.1(1)--(3) Over Every `T : UltraTree` -/

/-- Exact polynomial expansion `Q_E(w) = ∑_{k=0}^4 A_k(E) w^k` over every `T : UltraTree`. -/
lemma dualQuartic_eq_poly_ultra (T : UltraTree) (e : ShapeEllipseU T) (w : T.carrier) :
    e.dualQuartic w =
      e.dualCoeff0 + e.dualCoeff1 * w + e.dualCoeff2 * w ^ 2 +
        e.dualCoeff3 * w ^ 3 + e.dualCoeff4 * w ^ 4 := by
  unfold dualQuartic quadForm uStereoU dualCoeff0 dualCoeff1 dualCoeff2 dualCoeff3 dualCoeff4
  have hpos : (0 : T.carrier) < 1 + w ^ 2 := by positivity
  dsimp only
  field_simp [hpos.ne']
  ring

/-- Transferred Lemma 2.1(1): exact factorization, nonnegativity, zero characterization,
and support-gap lower bound for `e ⊆ B²_T` over every `T : UltraTree`. -/
theorem dualQuartic_part1_ultra : (T : UltraTree) → ∀ (e : ShapeEllipseU T),
    e.toSet ⊆ unitDisk2DU T → ∀ w : T.carrier,
      e.dualQuartic w =
        (1 + w ^ 2) ^ 2 * (1 - e.supportFn (uStereoU T w)) *
          (1 + e.supportFn (-(uStereoU T w).1, -(uStereoU T w).2)) ∧
      0 ≤ e.dualQuartic w ∧
      (e.dualQuartic w = 0 ↔ 1 - e.supportFn (uStereoU T w) = 0) ∧
      e.dualQuartic w / (2 * (1 + w ^ 2) ^ 2) ≤ 1 - e.supportFn (uStereoU T w)
  | .real, e, heB, w => by
      have h := EllipseOrders.Proofs.DualQuartic.lem_2_1_dual_quartic_core_proved.1
        e.toRealEllipse heB w
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  | .ultra F U, e, heB, w => by
      obtain ⟨s, rfl⟩ := exists_mkEllipseU e
      obtain ⟨fw, rfl⟩ := exists_mkU w
      rw [toSet_subset_unitDisk_mkEllipseU_iff] at heB
      have hall := heB.mono fun n hn => dualQuartic_part1_ultra (F n) (s n) hn (fw n)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [dualQuartic_mkEllipseU, uStereoU_mkU, supportFn_mkEllipseU, mkU_neg,
          mkU_one, mkU_pow, mkU_add, mkU_sub, mkU_mul, mkU_eq_iff]
        exact hall.mono fun _ h => h.1
      · simp only [dualQuartic_mkEllipseU, mkU_zero, mkU_le_iff]
        exact hall.mono fun _ h => h.2.1
      · simp only [dualQuartic_mkEllipseU, supportFn_mkEllipseU, uStereoU_mkU,
          mkU_one, mkU_zero, mkU_sub, mkU_eq_iff]
        constructor
        · intro hev; exact (hall.and hev).mono fun _ ⟨h, hz⟩ => h.2.2.1.mp hz
        · intro hev; exact (hall.and hev).mono fun _ ⟨h, hz⟩ => h.2.2.1.mpr hz
      · simp only [dualQuartic_mkEllipseU, uStereoU_mkU, supportFn_mkEllipseU,
          mkU_ofNat, mkU_one, mkU_pow, mkU_add, mkU_sub, mkU_mul, mkU_div, mkU_le_iff]
        exact hall.mono fun _ h => h.2.2.2

/-- Transferred Lemma 2.1(2): Case-I multiplicative equivalence `(1 - 3 η) Q_{e₂}(w) ≤ Q_{e₁}(w)`. -/
theorem dualQuartic_nearDisk_mono_ultra : (T : UltraTree) → ∀ (e₁ e₂ : ShapeEllipseU T)
    (η : T.carrier), 0 ≤ η → η ≤ (1 / 20 : T.carrier) →
    e₁.toSet ⊆ e₂.toSet → e₂.toSet ⊆ unitDisk2DU T →
    e₁.nearDisk η → e₂.nearDisk η →
    ∀ w : T.carrier, (1 - 3 * η) * e₂.dualQuartic w ≤ e₁.dualQuartic w
  | .real, e₁, e₂, η, hη0, hη, h12, h2B, hn1, hn2, w =>
      (EllipseOrders.Proofs.DualQuartic.lem_2_1_dual_quartic_core_proved.2.1
        e₁.toRealEllipse e₂.toRealEllipse η hη0 hη (h12.trans h2B) h2B hn1 hn2).2 h12 w
  | .ultra F U, e₁, e₂, η, hη0, hη, h12, h2B, hn1, hn2, w => by
      obtain ⟨s₁, rfl⟩ := exists_mkEllipseU e₁
      obtain ⟨s₂, rfl⟩ := exists_mkEllipseU e₂
      obtain ⟨fη, rfl⟩ := exists_mkU η
      obtain ⟨fw, rfl⟩ := exists_mkU w
      have h0 : ∀ᶠ n in (U : Filter ℕ), 0 ≤ fη n := by
        simpa only [mkU_zero, mkU_le_iff] using hη0
      have h20 : ∀ᶠ n in (U : Filter ℕ), fη n ≤ (1 / 20 : (F n).carrier) := by
        simpa only [mkU_one, mkU_ofNat, mkU_div, mkU_le_iff] using hη
      rw [toSet_subset_mkEllipseU_iff] at h12
      rw [toSet_subset_unitDisk_mkEllipseU_iff] at h2B
      rw [nearDisk_mkEllipseU_iff] at hn1 hn2
      simp only [dualQuartic_mkEllipseU, mkU_one, mkU_ofNat, mkU_mul, mkU_sub, mkU_le_iff]
      exact (h0.and (h20.and (h12.and (h2B.and (hn1.and hn2))))).mono
        fun n ⟨a, b, c, d, e, f⟩ =>
          dualQuartic_nearDisk_mono_ultra (F n) (s₁ n) (s₂ n) (fη n) a b c d e f (fw n)

/-- Transferred Lemma 2.1(3): universal nonnegative quartic coefficient bounds over every `T : UltraTree`. -/
theorem nonneg_quartic_coeff_bounds_ultra : (T : UltraTree) → ∀ (A0 A1 A2 A3 A4 : T.carrier),
    (∀ w : T.carrier, 0 ≤ A0 + A1 * w + A2 * w ^ 2 + A3 * w ^ 3 + A4 * w ^ 4) →
    let Γ := max 0 A2 + 2 * sqrtU T (A0 * A4)
    0 ≤ A0 ∧ 0 ≤ A4 ∧
    -2 * sqrtU T (A0 * A4) ≤ A2 ∧
    |A1| ≤ 7 * sqrtU T (A0 * Γ) ∧
    |A3| ≤ 8 * sqrtU T (A4 * Γ)
  | .real, A0, A1, A2, A3, A4, hnn =>
      EllipseOrders.Proofs.DualQuartic.lem_2_1_dual_quartic_core_proved.2.2.1 A0 A1 A2 A3 A4 hnn
  | .ultra F U, A0, A1, A2, A3, A4, hnn => by
      obtain ⟨f0, rfl⟩ := exists_mkU A0
      obtain ⟨f1, rfl⟩ := exists_mkU A1
      obtain ⟨f2, rfl⟩ := exists_mkU A2
      obtain ⟨f3, rfl⟩ := exists_mkU A3
      obtain ⟨f4, rfl⟩ := exists_mkU A4
      have hnn_ev : ∀ᶠ n in (U : Filter ℕ),
          ∀ w : (F n).carrier, 0 ≤ f0 n + f1 n * w + f2 n * w ^ 2 + f3 n * w ^ 3 + f4 n * w ^ 4 := by
        by_contra hnot
        have hnot' := Ultrafilter.eventually_not.2 hnot
        classical
        let wn : ∀ n, (F n).carrier := fun n =>
          if hn : ∃ w : (F n).carrier,
              f0 n + f1 n * w + f2 n * w ^ 2 + f3 n * w ^ 3 + f4 n * w ^ 4 < 0
          then Classical.choose hn else 0
        have hw := hnn (mkU wn)
        have hw' : ∀ᶠ n in (U : Filter ℕ),
            0 ≤ f0 n + f1 n * wn n + f2 n * wn n ^ 2 + f3 n * wn n ^ 3 + f4 n * wn n ^ 4 := by
          simpa only [mkU_zero, mkU_pow, mkU_mul, mkU_add, mkU_le_iff] using hw
        have hfalse : ∀ᶠ _n in (U : Filter ℕ), False :=
          (hnot'.and hw').mono fun n ⟨hn, hle⟩ => by
            have hex : ∃ w : (F n).carrier,
                f0 n + f1 n * w + f2 n * w ^ 2 + f3 n * w ^ 3 + f4 n * w ^ 4 < 0 := by
              push Not at hn; exact hn
            simp only [wn, hex, ↓reduceDIte] at hle
            exact not_le_of_gt (Classical.choose_spec hex) hle
        exact U.neBot.ne (Filter.eventually_false_iff_eq_bot.1 hfalse)
      have hall := hnn_ev.mono fun n hn =>
        nonneg_quartic_coeff_bounds_ultra (F n) (f0 n) (f1 n) (f2 n) (f3 n) (f4 n) hn
      have hmax : max (0 : (UltraTree.ultra F U).carrier) (mkU f2) =
          mkU (fun n => max 0 (f2 n)) := by
        have hle : mkU (U := U) (fun n => max (0 : (F n).carrier) (f2 n)) =
            max (mkU (F := F) (U := U) (fun _ => 0)) (mkU (U := U) f2) := by
          apply le_antisymm
          · by_cases h02 : (0 : (UltraTree.ultra F U).carrier) ≤ mkU (U := U) f2
            · have h02' : mkU (F := F) (U := U) (fun _ => 0) ≤ mkU (U := U) f2 := by
                rwa [← mkU_zero]
              have hev : ∀ᶠ n in (U : Filter ℕ), 0 ≤ f2 n := mkU_le_iff.1 h02'
              exact le_trans (mkU_le_iff.2 (hev.mono fun n hn => by rw [max_eq_right hn]))
                (le_max_right _ _)
            · have h20' : mkU (U := U) f2 ≤ mkU (F := F) (U := U) (fun _ => 0) := by
                rw [← mkU_zero]; exact le_of_not_ge h02
              have hev : ∀ᶠ n in (U : Filter ℕ), f2 n ≤ 0 := mkU_le_iff.1 h20'
              exact le_trans (mkU_le_iff.2 (hev.mono fun n hn => by rw [max_eq_left hn]))
                (le_max_left _ _)
          · exact max_le (mkU_le_iff.2 (Filter.Eventually.of_forall fun n => le_max_left _ _))
              (mkU_le_iff.2 (Filter.Eventually.of_forall fun n => le_max_right _ _))
        simpa [mkU_zero] using hle.symm
      dsimp only
      rw [hmax]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa only [mkU_zero, mkU_le_iff] using hall.mono fun _ h => h.1
      · simpa only [mkU_zero, mkU_le_iff] using hall.mono fun _ h => h.2.1
      · simpa only [mkU_ofNat, mkU_neg, mkU_mul, sqrtU_ultra, mkU_le_iff] using
          hall.mono fun _ h => h.2.2.1
      · simpa only [mkU_ofNat, mkU_mul, mkU_add, mkU_abs, sqrtU_ultra, mkU_le_iff] using
          hall.mono fun _ h => h.2.2.2.1
      · simpa only [mkU_ofNat, mkU_mul, mkU_add, mkU_abs, sqrtU_ultra, mkU_le_iff] using
          hall.mono fun _ h => h.2.2.2.2

/-! ### Part 3: North-Pole Hyperbolic Boost `boostShapeEllipseU` Over Every `T : UltraTree` -/

/-- Exact positive boost normalization denominator `γ_ρ(E)` over any `T : UltraTree`. -/
def boostGammaU {T : UltraTree} (ρ : T.carrier) (e : ShapeEllipseU T) : T.carrier :=
  (1 / 4 : T.carrier) * ρ⁻¹ ^ 2 * e.dualCoeff0 +
    (1 / 2 : T.carrier) * (1 - e.cy ^ 2 + e.s22) +
    (1 / 4 : T.carrier) * ρ ^ 2 * e.dualCoeff4

/-- Projective Klein-disk point action `g_ρ(p)` over any `T : UltraTree`. -/
def boostPointU {T : UltraTree} (ρ : T.carrier) (p : T.carrier × T.carrier) :
    T.carrier × T.carrier :=
  let a := (ρ⁻¹ + ρ) / 2
  let b := (ρ⁻¹ - ρ) / 2
  (p.1 / (a - b * p.2), (a * p.2 - b) / (a - b * p.2))

@[simp] lemma boostGammaU_real (ρ : ℝ) (e : ShapeEllipseU .real) :
    boostGammaU (T := .real) ρ e = boostGamma ρ e.toRealEllipse := rfl

@[simp] lemma boostGammaU_mkEllipseU {F : ℕ → UltraTree} {U : Ultrafilter ℕ}
    (ρ : ∀ n, (F n).carrier) (seq : ∀ n, ShapeEllipseU (F n)) :
    boostGammaU (T := .ultra F U) (mkU ρ) (mkEllipseU seq) =
      mkU (fun n => boostGammaU (ρ n) (seq n)) := by
  rw [boostGammaU, dualCoeff0_mkEllipseU, dualCoeff4_mkEllipseU]
  simp only [mkEllipseU, mkU_ofNat, mkU_one, mkU_div, mkU_inv, mkU_pow, mkU_mul, mkU_sub, mkU_add]
  rfl

lemma boostGammaU_eq_ab {T : UltraTree} (e : ShapeEllipseU T) {ρ : T.carrier} (hρ : ρ ≠ 0) :
    let a := (ρ⁻¹ + ρ) / 2
    let b := (ρ⁻¹ - ρ) / 2
    boostGammaU ρ e = (a - b * e.cy) ^ 2 - b ^ 2 * e.s22 := by
  dsimp only [boostGammaU, dualCoeff0, dualCoeff4]
  field_simp [hρ]; ring

lemma boostGammaU_pos : (T : UltraTree) → ∀ (e : ShapeEllipseU T) (ρ : T.carrier),
    e.toSet ⊆ unitDisk2DU T → 0 < ρ → 0 < boostGammaU ρ e
  | .real, e, ρ, heB, hρ =>
      EllipseOrders.Proofs.DualQuartic.boostGamma_pos e.toRealEllipse ρ heB hρ
  | .ultra F U, e, ρ, heB, hρ => by
      obtain ⟨s, rfl⟩ := exists_mkEllipseU e
      obtain ⟨fρ, rfl⟩ := exists_mkU ρ
      rw [toSet_subset_unitDisk_mkEllipseU_iff] at heB
      have hρ' : ∀ᶠ n in (U : Filter ℕ), 0 < fρ n := by
        simpa only [mkU_zero, mkU_lt_iff] using hρ
      simp only [boostGammaU_mkEllipseU, mkU_zero, mkU_lt_iff]
      exact (heB.and hρ').mono fun n ⟨h1, h2⟩ => boostGammaU_pos (F n) (s n) (fρ n) h1 h2

/-- Explicit closed-form boosted ellipse `g_ρ(E)` over any `T : UltraTree`. -/
def boostShapeEllipseU {T : UltraTree} (e : ShapeEllipseU T) (ρ : T.carrier)
    (heB : e.toSet ⊆ unitDisk2DU T) (hρ : 0 < ρ) : ShapeEllipseU T :=
  let a := (ρ⁻¹ + ρ) / 2
  let b := (ρ⁻¹ - ρ) / 2
  let γ := boostGammaU ρ e
  let N00 := e.s11 - e.cx ^ 2
  let N01 := a * (e.s12 - e.cx * e.cy) + b * e.cx
  let N02 := -b * (e.s12 - e.cx * e.cy) - a * e.cx
  let N11 := a ^ 2 * (e.s22 - e.cy ^ 2) + 2 * a * b * e.cy - b ^ 2
  let N12 := -a * b * (e.s22 - e.cy ^ 2) - (a ^ 2 + b ^ 2) * e.cy + a * b
  let cx' := -(N02 / γ)
  let cy' := -(N12 / γ)
  let s11' := N00 / γ + cx' ^ 2
  let s12' := N01 / γ + cx' * cy'
  let s22' := N11 / γ + cy' ^ 2
  have hγ : 0 < γ := boostGammaU_pos T e ρ heB hρ
  have hγne : γ ≠ 0 := ne_of_gt hγ
  have hρne : ρ ≠ 0 := ne_of_gt hρ
  have hab : a ^ 2 - b ^ 2 = 1 := by dsimp only [a, b]; field_simp [hρne]; ring
  have hγ_eq : γ = (a - b * e.cy) ^ 2 - b ^ 2 * e.s22 := boostGammaU_eq_ab e hρne
  have hs22_eq : s22' = e.s22 / γ ^ 2 := by
    dsimp only [s22', cy', N11, N12]
    field_simp [hγne]
    rw [hγ_eq]
    have hpoly : (a ^ 2 * (e.s22 - e.cy ^ 2) + 2 * a * b * e.cy - b ^ 2) *
          ((a - b * e.cy) ^ 2 - b ^ 2 * e.s22) +
        (-a * b * (e.s22 - e.cy ^ 2) - (a ^ 2 + b ^ 2) * e.cy + a * b) ^ 2 =
        (a ^ 2 - b ^ 2) ^ 2 * e.s22 := by ring
    rw [hab, one_pow, one_mul] at hpoly
    linarith
  have hdet_eq : s11' * s22' - s12' ^ 2 = e.det / γ ^ 3 := by
    dsimp only [s11', s12', s22', cx', cy']
    have hstep1 :
        (N00 / γ + (-(N02 / γ)) ^ 2) * (N11 / γ + (-(N12 / γ)) ^ 2) -
          (N01 / γ + -(N02 / γ) * -(N12 / γ)) ^ 2 =
        (N00 * N11 * γ + N00 * N12 ^ 2 + N02 ^ 2 * N11 - N01 ^ 2 * γ - 2 * N01 * N02 * N12) /
          γ ^ 3 := by
      field_simp [hγne]; ring
    rw [hstep1]
    congr 1
    dsimp only [N00, N01, N02, N11, N12, ShapeEllipseU.det]
    rw [hγ_eq]
    have hpoly : (e.s11 - e.cx ^ 2) * (a ^ 2 * (e.s22 - e.cy ^ 2) + 2 * a * b * e.cy - b ^ 2) *
          ((a - b * e.cy) ^ 2 - b ^ 2 * e.s22) +
        (e.s11 - e.cx ^ 2) * (-a * b * (e.s22 - e.cy ^ 2) - (a ^ 2 + b ^ 2) * e.cy + a * b) ^ 2 +
        (-b * (e.s12 - e.cx * e.cy) - a * e.cx) ^ 2 *
          (a ^ 2 * (e.s22 - e.cy ^ 2) + 2 * a * b * e.cy - b ^ 2) -
        (a * (e.s12 - e.cx * e.cy) + b * e.cx) ^ 2 * ((a - b * e.cy) ^ 2 - b ^ 2 * e.s22) -
        2 * (a * (e.s12 - e.cx * e.cy) + b * e.cx) * (-b * (e.s12 - e.cx * e.cy) - a * e.cx) *
          (-a * b * (e.s22 - e.cy ^ 2) - (a ^ 2 + b ^ 2) * e.cy + a * b) =
        (a ^ 2 - b ^ 2) ^ 2 * (e.s11 * e.s22 - e.s12 ^ 2) := by ring
    rwa [hab, one_pow, one_mul] at hpoly
  have hs22_pos' : 0 < s22' := by rw [hs22_eq]; exact div_pos e.s22_pos (sq_pos_of_pos hγ)
  have hdet_pos' : 0 < s11' * s22' - s12' ^ 2 := by
    rw [hdet_eq]; exact div_pos e.det_pos (pow_pos hγ 3)
  have hs11_pos' : 0 < s11' := by nlinarith only [hs22_pos', hdet_pos', sq_nonneg s12']
  { cx := cx'
    cy := cy'
    s11 := s11'
    s12 := s12'
    s22 := s22'
    hs11 := hs11_pos'
    hdet := hdet_pos' }

lemma boostShapeEllipseU_eq_mkEllipseU {F : ℕ → UltraTree} {U : Ultrafilter ℕ}
    (seq : ∀ n, ShapeEllipseU (F n)) (fρ : ∀ n, (F n).carrier)
    (heB : (mkEllipseU (U := U) seq).toSet ⊆ unitDisk2DU (.ultra F U))
    (hρ : 0 < mkU (U := U) fρ) :
    ∃ seq' : ∀ n, ShapeEllipseU (F n),
      boostShapeEllipseU (mkEllipseU seq) (mkU fρ) heB hρ = mkEllipseU seq' ∧
      ∀ᶠ n in (U : Filter ℕ), ∃ (h1 : (seq n).toSet ⊆ unitDisk2DU (F n)) (h2 : 0 < fρ n),
        seq' n = boostShapeEllipseU (seq n) (fρ n) h1 h2 := by
  classical
  have heB' := (toSet_subset_unitDisk_mkEllipseU_iff seq).1 heB
  have hρ' : ∀ᶠ n in (U : Filter ℕ), 0 < fρ n := by
    simpa only [mkU_zero, mkU_lt_iff] using hρ
  let seq' : ∀ n, ShapeEllipseU (F n) := fun n =>
    if h : (seq n).toSet ⊆ unitDisk2DU (F n) ∧ 0 < fρ n then
      boostShapeEllipseU (seq n) (fρ n) h.1 h.2
    else unitDisk (F n)
  refine ⟨seq', ?_, (heB'.and hρ').mono fun n ⟨h1, h2⟩ => ⟨h1, h2, by simp [seq', h1, h2]⟩⟩
  have hgood := heB'.and hρ'
  cases h : boostShapeEllipseU (mkEllipseU seq) (mkU fρ) heB hρ
  cases h' : mkEllipseU seq'
  have hcx : (boostShapeEllipseU (mkEllipseU seq) (mkU fρ) heB hρ).cx = (mkEllipseU seq').cx := by
    dsimp only [boostShapeEllipseU]
    rw [boostGammaU_mkEllipseU]
    dsimp only [mkEllipseU]
    simp only [mkU_ofNat, mkU_inv, mkU_add, mkU_sub, mkU_div, mkU_neg, mkU_mul, mkU_eq_iff]
    exact hgood.mono fun n ⟨h1, h2⟩ => by simp [seq', h1, h2, boostShapeEllipseU]
  have hcy : (boostShapeEllipseU (mkEllipseU seq) (mkU fρ) heB hρ).cy = (mkEllipseU seq').cy := by
    dsimp only [boostShapeEllipseU]
    rw [boostGammaU_mkEllipseU]
    dsimp only [mkEllipseU]
    simp only [mkU_ofNat, mkU_inv, mkU_add, mkU_sub, mkU_div, mkU_neg, mkU_mul, mkU_pow, mkU_eq_iff]
    exact hgood.mono fun n ⟨h1, h2⟩ => by simp [seq', h1, h2, boostShapeEllipseU]
  have hs11 : (boostShapeEllipseU (mkEllipseU seq) (mkU fρ) heB hρ).s11 = (mkEllipseU seq').s11 := by
    dsimp only [boostShapeEllipseU]
    rw [boostGammaU_mkEllipseU]
    dsimp only [mkEllipseU]
    simp only [mkU_ofNat, mkU_inv, mkU_add, mkU_sub, mkU_div, mkU_neg, mkU_mul, mkU_pow, mkU_eq_iff]
    exact hgood.mono fun n ⟨h1, h2⟩ => by simp [seq', h1, h2, boostShapeEllipseU]
  have hs12 : (boostShapeEllipseU (mkEllipseU seq) (mkU fρ) heB hρ).s12 = (mkEllipseU seq').s12 := by
    dsimp only [boostShapeEllipseU]
    rw [boostGammaU_mkEllipseU]
    dsimp only [mkEllipseU]
    simp only [mkU_ofNat, mkU_inv, mkU_add, mkU_sub, mkU_div, mkU_neg, mkU_mul, mkU_pow, mkU_eq_iff]
    exact hgood.mono fun n ⟨h1, h2⟩ => by simp [seq', h1, h2, boostShapeEllipseU]
  have hs22 : (boostShapeEllipseU (mkEllipseU seq) (mkU fρ) heB hρ).s22 = (mkEllipseU seq').s22 := by
    dsimp only [boostShapeEllipseU]
    rw [boostGammaU_mkEllipseU]
    dsimp only [mkEllipseU]
    simp only [mkU_ofNat, mkU_inv, mkU_add, mkU_sub, mkU_div, mkU_neg, mkU_mul, mkU_pow, mkU_eq_iff]
    exact hgood.mono fun n ⟨h1, h2⟩ => by simp [seq', h1, h2, boostShapeEllipseU]
  rw [h, h'] at hcx hcy hs11 hs12 hs22
  simp only at hcx hcy hs11 hs12 hs22
  congr

/-- Exact dual-quartic covariance `Q_{g_ρ(E)}(w) = ρ⁻² Q_E(ρ w) / γ_ρ(E)` over every `T : UltraTree`. -/
theorem boostShapeEllipseU_dualQuartic : (T : UltraTree) → ∀ (e : ShapeEllipseU T) (ρ : T.carrier)
    (heB : e.toSet ⊆ unitDisk2DU T) (hρ : 0 < ρ) (w : T.carrier),
    (boostShapeEllipseU e ρ heB hρ).dualQuartic w =
      ρ⁻¹ ^ 2 * e.dualQuartic (ρ * w) / boostGammaU ρ e
  | .real, e, ρ, heB, hρ, w =>
      EllipseOrders.Proofs.DualQuartic.boostShapeEllipse_dualQuartic e.toRealEllipse ρ heB hρ w
  | .ultra F U, e, ρ, heB, hρ, w => by
      obtain ⟨s, rfl⟩ := exists_mkEllipseU e
      obtain ⟨fρ, rfl⟩ := exists_mkU ρ
      obtain ⟨fw, rfl⟩ := exists_mkU w
      obtain ⟨s', hs', hev⟩ := boostShapeEllipseU_eq_mkEllipseU s fρ heB hρ
      rw [hs']
      simp only [dualQuartic_mkEllipseU, boostGammaU_mkEllipseU,
        mkU_inv, mkU_pow, mkU_mul, mkU_div, mkU_eq_iff]
      exact hev.mono fun n ⟨h1, h2, h3⟩ => by
        rw [h3]; exact boostShapeEllipseU_dualQuartic (F n) (s n) (fρ n) h1 h2 (fw n)

/-- Exact coefficient rescaling `A_k(g_ρ(E)) = ρ^(k-2) A_k(E) / γ_ρ(E)` over every `T : UltraTree`. -/
lemma boostShapeEllipseU_dualCoeffs (T : UltraTree) (e : ShapeEllipseU T) (ρ : T.carrier)
    (heB : e.toSet ⊆ unitDisk2DU T) (hρ : 0 < ρ) :
    let e' := boostShapeEllipseU e ρ heB hρ
    let γ := boostGammaU ρ e
    e'.dualCoeff0 = ρ⁻¹ ^ 2 * e.dualCoeff0 / γ ∧
    e'.dualCoeff1 = ρ⁻¹ * e.dualCoeff1 / γ ∧
    e'.dualCoeff2 = e.dualCoeff2 / γ ∧
    e'.dualCoeff3 = ρ * e.dualCoeff3 / γ ∧
    e'.dualCoeff4 = ρ ^ 2 * e.dualCoeff4 / γ := by
  dsimp only
  set e' := boostShapeEllipseU e ρ heB hρ
  set γ := boostGammaU ρ e
  have hγ : γ ≠ 0 := (boostGammaU_pos T e ρ heB hρ).ne'
  have hρne : ρ ≠ 0 := hρ.ne'
  have hpoly : ∀ w : T.carrier,
      e'.dualCoeff0 + e'.dualCoeff1 * w + e'.dualCoeff2 * w ^ 2 +
        e'.dualCoeff3 * w ^ 3 + e'.dualCoeff4 * w ^ 4 =
      (ρ⁻¹ ^ 2 * e.dualCoeff0 / γ) + (ρ⁻¹ * e.dualCoeff1 / γ) * w +
        (e.dualCoeff2 / γ) * w ^ 2 + (ρ * e.dualCoeff3 / γ) * w ^ 3 +
        (ρ ^ 2 * e.dualCoeff4 / γ) * w ^ 4 := fun w => by
    have hdq : e'.dualQuartic w = ρ⁻¹ ^ 2 * e.dualQuartic (ρ * w) / γ :=
      boostShapeEllipseU_dualQuartic T e ρ heB hρ w
    rw [← dualQuartic_eq_poly_ultra T e' w, hdq, dualQuartic_eq_poly_ultra T e (ρ * w)]
    field_simp [hγ, hρne]
  have h0 := hpoly 0
  have h1 := hpoly 1
  have hm1 := hpoly (-1)
  have h2 := hpoly 2
  have hm2 := hpoly (-2)
  have h0' : e'.dualCoeff0 = ρ⁻¹ ^ 2 * e.dualCoeff0 / γ := by
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      zero_pow (by norm_num : 4 ≠ 0), add_zero] at h0
    exact h0
  have h1' : e'.dualCoeff0 + e'.dualCoeff1 + e'.dualCoeff2 + e'.dualCoeff3 + e'.dualCoeff4 =
      ρ⁻¹ ^ 2 * e.dualCoeff0 / γ + ρ⁻¹ * e.dualCoeff1 / γ + e.dualCoeff2 / γ +
      ρ * e.dualCoeff3 / γ + ρ ^ 2 * e.dualCoeff4 / γ := by
    simpa only [mul_one, one_pow] using h1
  have hm1' : e'.dualCoeff0 - e'.dualCoeff1 + e'.dualCoeff2 - e'.dualCoeff3 + e'.dualCoeff4 =
      ρ⁻¹ ^ 2 * e.dualCoeff0 / γ - ρ⁻¹ * e.dualCoeff1 / γ + e.dualCoeff2 / γ -
      ρ * e.dualCoeff3 / γ + ρ ^ 2 * e.dualCoeff4 / γ := by
    linear_combination hm1
  have h2' : e'.dualCoeff0 + 2 * e'.dualCoeff1 + 4 * e'.dualCoeff2 + 8 * e'.dualCoeff3 +
      16 * e'.dualCoeff4 =
      ρ⁻¹ ^ 2 * e.dualCoeff0 / γ + 2 * (ρ⁻¹ * e.dualCoeff1 / γ) + 4 * (e.dualCoeff2 / γ) +
      8 * (ρ * e.dualCoeff3 / γ) + 16 * (ρ ^ 2 * e.dualCoeff4 / γ) := by
    linear_combination h2
  have hm2' : e'.dualCoeff0 - 2 * e'.dualCoeff1 + 4 * e'.dualCoeff2 - 8 * e'.dualCoeff3 +
      16 * e'.dualCoeff4 =
      ρ⁻¹ ^ 2 * e.dualCoeff0 / γ - 2 * (ρ⁻¹ * e.dualCoeff1 / γ) + 4 * (e.dualCoeff2 / γ) -
      8 * (ρ * e.dualCoeff3 / γ) + 16 * (ρ ^ 2 * e.dualCoeff4 / γ) := by
    linear_combination hm2
  refine ⟨h0', by linarith, by linarith, by linarith, by linarith⟩

/-- `g_ρ(E) ⊆ B²_T` for every `E ⊆ B²_T` and `ρ > 0`. -/
theorem boostShapeEllipseU_subset_unitDisk : (T : UltraTree) → ∀ (e : ShapeEllipseU T)
    (ρ : T.carrier) (heB : e.toSet ⊆ unitDisk2DU T) (hρ : 0 < ρ),
    (boostShapeEllipseU e ρ heB hρ).toSet ⊆ unitDisk2DU T
  | .real, e, ρ, heB, hρ => by
      have h := EllipseOrders.Proofs.DualQuartic.boostShapeEllipse_toSet e.toRealEllipse ρ heB hρ
      change (EllipseOrders.Proofs.DualQuartic.boostShapeEllipse e.toRealEllipse ρ heB hρ).toSet ⊆ _
      rw [h]; rintro _ ⟨p, hp, rfl⟩
      exact EllipseOrders.Proofs.DualQuartic.boostPoint_unitDisk hρ (heB hp)
  | .ultra F U, e, ρ, heB, hρ => by
      obtain ⟨s, rfl⟩ := exists_mkEllipseU e
      obtain ⟨fρ, rfl⟩ := exists_mkU ρ
      obtain ⟨s', hs', hev⟩ := boostShapeEllipseU_eq_mkEllipseU s fρ heB hρ
      rw [hs', toSet_subset_unitDisk_mkEllipseU_iff]
      exact hev.mono fun n ⟨h1, h2, h3⟩ => by
        rw [h3]; exact boostShapeEllipseU_subset_unitDisk (F n) (s n) (fρ n) h1 h2

/-- `g_ρ` preserves and reflects ellipse inclusion `E₁ ⊆ E₂ ↔ g_ρ(E₁) ⊆ g_ρ(E₂)`. -/
theorem boostShapeEllipseU_subset_iff : (T : UltraTree) → ∀ (e₁ e₂ : ShapeEllipseU T)
    (ρ : T.carrier) (h1B : e₁.toSet ⊆ unitDisk2DU T) (h2B : e₂.toSet ⊆ unitDisk2DU T) (hρ : 0 < ρ),
    e₁.toSet ⊆ e₂.toSet ↔
      (boostShapeEllipseU e₁ ρ h1B hρ).toSet ⊆ (boostShapeEllipseU e₂ ρ h2B hρ).toSet
  | .real, e₁, e₂, ρ, h1B, h2B, hρ => by
      have h1 := EllipseOrders.Proofs.DualQuartic.boostShapeEllipse_toSet e₁.toRealEllipse ρ h1B hρ
      have h2 := EllipseOrders.Proofs.DualQuartic.boostShapeEllipse_toSet e₂.toRealEllipse ρ h2B hρ
      change e₁.toRealEllipse.toSet ⊆ e₂.toRealEllipse.toSet ↔
        (EllipseOrders.Proofs.DualQuartic.boostShapeEllipse e₁.toRealEllipse ρ h1B hρ).toSet ⊆
        (EllipseOrders.Proofs.DualQuartic.boostShapeEllipse e₂.toRealEllipse ρ h2B hρ).toSet
      rw [h1, h2]
      constructor
      · exact Set.image_mono
      · intro himg p hp
        have hmem : boostPoint ρ p ∈ boostPoint ρ '' e₂.toRealEllipse.toSet := himg ⟨p, hp, rfl⟩
        rcases hmem with ⟨q, hq, hqp⟩
        have hpq : p = q := by
          have := congrArg (boostPoint ρ⁻¹) hqp
          rw [EllipseOrders.Proofs.DualQuartic.boostPoint_inv_cancel hρ (h1B hp),
            EllipseOrders.Proofs.DualQuartic.boostPoint_inv_cancel hρ (h2B hq)] at this
          exact this.symm
        rwa [hpq]
  | .ultra F U, e₁, e₂, ρ, h1B, h2B, hρ => by
      obtain ⟨s₁, rfl⟩ := exists_mkEllipseU e₁
      obtain ⟨s₂, rfl⟩ := exists_mkEllipseU e₂
      obtain ⟨fρ, rfl⟩ := exists_mkU ρ
      obtain ⟨s₁', hs₁', hev₁⟩ := boostShapeEllipseU_eq_mkEllipseU s₁ fρ h1B hρ
      obtain ⟨s₂', hs₂', hev₂⟩ := boostShapeEllipseU_eq_mkEllipseU s₂ fρ h2B hρ
      rw [hs₁', hs₂', toSet_subset_mkEllipseU_iff, toSet_subset_mkEllipseU_iff]
      constructor
      · intro hsub
        exact (hsub.and (hev₁.and hev₂)).mono fun n ⟨hs, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ => by
          rw [a3, b3]
          exact (boostShapeEllipseU_subset_iff (F n) (s₁ n) (s₂ n) (fρ n) a1 b1 a2).mp hs
      · intro hsub
        exact (hsub.and (hev₁.and hev₂)).mono fun n ⟨hs, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ => by
          rw [a3, b3] at hs
          exact (boostShapeEllipseU_subset_iff (F n) (s₁ n) (s₂ n) (fρ n) a1 b1 a2).mpr hs

/-- `g_ρ(B²_T) = B²_T`. -/
lemma boostShapeEllipseU_unitDisk (T : UltraTree) (ρ : T.carrier) (hρ : 0 < ρ) :
    boostShapeEllipseU (unitDisk T) ρ (by rw [unitDisk_toSet]) hρ = unitDisk T := by
  have hρne : ρ ≠ 0 := hρ.ne'
  have hγ : boostGammaU ρ (unitDisk T) = 1 := by
    simp only [boostGammaU, unitDisk, dualCoeff0, dualCoeff4]
    field_simp [hρne]; ring
  cases h : boostShapeEllipseU (unitDisk T) ρ (by rw [unitDisk_toSet]) hρ
  have hcx : (boostShapeEllipseU (unitDisk T) ρ (by rw [unitDisk_toSet]) hρ).cx = 0 := by
    dsimp only [boostShapeEllipseU]; rw [hγ]; dsimp only [unitDisk]; ring
  have hcy : (boostShapeEllipseU (unitDisk T) ρ (by rw [unitDisk_toSet]) hρ).cy = 0 := by
    dsimp only [boostShapeEllipseU]; rw [hγ]; dsimp only [unitDisk]; field_simp [hρne]; ring
  have hs11 : (boostShapeEllipseU (unitDisk T) ρ (by rw [unitDisk_toSet]) hρ).s11 = 1 := by
    dsimp only [boostShapeEllipseU]; rw [hγ]; dsimp only [unitDisk]; ring
  have hs12 : (boostShapeEllipseU (unitDisk T) ρ (by rw [unitDisk_toSet]) hρ).s12 = 0 := by
    dsimp only [boostShapeEllipseU]; rw [hγ]; dsimp only [unitDisk]; field_simp [hρne]; ring
  have hs22 : (boostShapeEllipseU (unitDisk T) ρ (by rw [unitDisk_toSet]) hρ).s22 = 1 := by
    dsimp only [boostShapeEllipseU]; rw [hγ]; dsimp only [unitDisk]; field_simp [hρne]; ring
  rw [h] at hcx hcy hs11 hs12 hs22
  simp only at hcx hcy hs11 hs12 hs22
  simp only [unitDisk]
  congr

/-! ### Part 4: Transferred Lemma 2.4 (`nearDisk` Derivative Bounds) -/

/-- Transferred Lemma 2.4: for `e₁ ⊆ e₂ ⊆ B²_T` in Case I (`η ≤ 1/20`), `|f''| ≤ 10 η`,
`|f'| ≤ √(20 η f)`, and `|√f(θ₂) - √f(θ₁)| ≤ √(5 η) |θ₂ - θ₁|`. -/
theorem nearDisk_deriv2_ultra (T : UltraTree) (e₁ e₂ : ShapeEllipseU T) (η : T.carrier)
    (hη0 : 0 ≤ η) (hη : η ≤ (1 / 20 : T.carrier))
    (h12 : e₁.toSet ⊆ e₂.toSet) (h2B : e₂.toSet ⊆ unitDisk2DU T)
    (hn1 : e₁.nearDisk η) (hn2 : e₂.nearDisk η) :
    (∀ θ : T.carrier, |e₂.supportDeriv2 θ - e₁.supportDeriv2 θ| ≤ 10 * η) ∧
    (∀ θ : T.carrier, |e₂.supportDeriv1 θ - e₁.supportDeriv1 θ| ≤
      sqrtU T (20 * η * (e₂.supportTheta θ - e₁.supportTheta θ))) ∧
    (∀ θ₁ θ₂ : T.carrier,
      |sqrtU T (e₂.supportTheta θ₂ - e₁.supportTheta θ₂) -
        sqrtU T (e₂.supportTheta θ₁ - e₁.supportTheta θ₁)| ≤
      sqrtU T (5 * η) * |θ₂ - θ₁|) := by
  have h2 : ∀ (T' : UltraTree) (a₁ a₂ : ShapeEllipseU T') (η' : T'.carrier),
      0 ≤ η' → η' ≤ (1 / 20 : T'.carrier) →
      a₁.toSet ⊆ a₂.toSet → a₂.toSet ⊆ unitDisk2DU T' →
      a₁.nearDisk η' → a₂.nearDisk η' →
      ∀ θ : T'.carrier, |a₂.supportDeriv2 θ - a₁.supportDeriv2 θ| ≤ 10 * η' := by
    intro T'
    induction T' with
    | real =>
      intro a₁ a₂ η' h0 h20 hsub hB hna hnb θ
      have h := EllipseOrders.Proofs.Linearization.lem_2_4_deriv_val_proved.2
        a₁.toRealEllipse a₂.toRealEllipse η' h0 h20 hsub hB hna hnb θ
      have hd2_1 : deriv (deriv (fun t => a₁.toRealEllipse.supportFn (Real.cos t, Real.sin t))) θ =
          a₁.supportDeriv2 θ := by
        rw [a₁.toRealEllipse.deriv2_supportTheta θ]; rfl
      have hd2_2 : deriv (deriv (fun t => a₂.toRealEllipse.supportFn (Real.cos t, Real.sin t))) θ =
          a₂.supportDeriv2 θ := by
        rw [a₂.toRealEllipse.deriv2_supportTheta θ]; rfl
      have hsub_d2 :
          deriv (deriv (fun t =>
            a₂.toRealEllipse.supportFn (Real.cos t, Real.sin t) -
            a₁.toRealEllipse.supportFn (Real.cos t, Real.sin t))) θ =
          a₂.supportDeriv2 θ - a₁.supportDeriv2 θ := by
        have hcd1 := a₁.toRealEllipse.contDiff_supportTheta
        have hcd2 := a₂.toRealEllipse.contDiff_supportTheta
        have hf1 : ∀ t, deriv (fun s =>
            a₂.toRealEllipse.supportFn (Real.cos s, Real.sin s) -
            a₁.toRealEllipse.supportFn (Real.cos s, Real.sin s)) t =
            deriv (fun s => a₂.toRealEllipse.supportFn (Real.cos s, Real.sin s)) t -
            deriv (fun s => a₁.toRealEllipse.supportFn (Real.cos s, Real.sin s)) t := fun t =>
          deriv_fun_sub (hcd2.differentiable (by norm_num) t) (hcd1.differentiable (by norm_num) t)
        have hfun : deriv (fun s =>
            a₂.toRealEllipse.supportFn (Real.cos s, Real.sin s) -
            a₁.toRealEllipse.supportFn (Real.cos s, Real.sin s)) =
            fun t => deriv (fun s => a₂.toRealEllipse.supportFn (Real.cos s, Real.sin s)) t -
            deriv (fun s => a₁.toRealEllipse.supportFn (Real.cos s, Real.sin s)) t :=
          funext hf1
        have hdiff1 : Differentiable ℝ
            (deriv fun s => a₁.toRealEllipse.supportFn (Real.cos s, Real.sin s)) :=
          ((contDiff_succ_iff_deriv (n := 1)).mp hcd1).2.2.differentiable one_ne_zero
        have hdiff2 : Differentiable ℝ
            (deriv fun s => a₂.toRealEllipse.supportFn (Real.cos s, Real.sin s)) :=
          ((contDiff_succ_iff_deriv (n := 1)).mp hcd2).2.2.differentiable one_ne_zero
        rw [hfun, deriv_fun_sub (hdiff2 θ) (hdiff1 θ), hd2_1, hd2_2]
        rfl
      rw [← hsub_d2]
      exact h.1
    | ultra F U ih =>
      intro a₁ a₂ η' h0 h20 hsub hB hna hnb θ
      obtain ⟨s₁, rfl⟩ := exists_mkEllipseU a₁
      obtain ⟨s₂, rfl⟩ := exists_mkEllipseU a₂
      obtain ⟨fη, rfl⟩ := exists_mkU η'
      obtain ⟨fθ, rfl⟩ := exists_mkU θ
      have h0' : ∀ᶠ n in (U : Filter ℕ), 0 ≤ fη n := by
        simpa only [mkU_zero, mkU_le_iff] using h0
      have h20' : ∀ᶠ n in (U : Filter ℕ), fη n ≤ (1 / 20 : (F n).carrier) := by
        simpa only [mkU_one, mkU_ofNat, mkU_div, mkU_le_iff] using h20
      rw [toSet_subset_mkEllipseU_iff] at hsub
      rw [toSet_subset_unitDisk_mkEllipseU_iff] at hB
      rw [nearDisk_mkEllipseU_iff] at hna hnb
      simp only [supportDeriv2_mkEllipseU, mkU_sub, mkU_abs, mkU_ofNat, mkU_mul, mkU_le_iff]
      exact (h0'.and (h20'.and (hsub.and (hB.and (hna.and hnb))))).mono
        fun n ⟨p0, p1, p2, p3, p4, p5⟩ => ih n (s₁ n) (s₂ n) (fη n) p0 p1 p2 p3 p4 p5 (fθ n)
  have hd2 := h2 T e₁ e₂ η hη0 hη h12 h2B hn1 hn2
  have hzero_eq : η = 0 → ∀ t, e₁.supportTheta t = 1 ∧ e₂.supportTheta t = 1 := fun hηz t => by
    subst hηz
    have h1le : e₁.supportTheta t ≤ 1 := by
      have hsub1 : e₁.toSet ⊆ (unitDisk T).toSet := by rw [unitDisk_toSet]; exact h12.trans h2B
      have := (subset_iff_supportTheta_le T e₁ (unitDisk T)).mp hsub1 t
      simpa [supportTheta, unitDisk, supportFn, halfWidth, quadForm,
        cosU_sq_add_sinU_sq, sqrtU_one] using this
    have h1ge : 1 ≤ e₁.supportTheta t := by
      have hnd := hn1 t
      have := (abs_sub_le_iff.mp hnd).2; linarith
    have h2le : e₂.supportTheta t ≤ 1 := by
      have hsub2 : e₂.toSet ⊆ (unitDisk T).toSet := by rw [unitDisk_toSet]; exact h2B
      have := (subset_iff_supportTheta_le T e₂ (unitDisk T)).mp hsub2 t
      simpa [supportTheta, unitDisk, supportFn, halfWidth, quadForm,
        cosU_sq_add_sinU_sq, sqrtU_one] using this
    have h2ge : 1 ≤ e₂.supportTheta t := by
      have hnd := hn2 t
      have := (abs_sub_le_iff.mp hnd).2; linarith
    exact ⟨by linarith, by linarith⟩
  refine ⟨hd2, ?_, ?_⟩
  · intro θ
    by_cases hη_zero : η = 0
    · have hlip := (deriv_and_sqrt_lipschitzU T e₁ e₂ (M := 1) one_pos h12
        (fun t => by have := hd2 t; rw [hη_zero, mul_zero] at this; linarith)).1 θ
      obtain ⟨h1, h2'⟩ := hzero_eq hη_zero θ
      rw [h1, h2', sub_self, mul_zero, sqrtU_zero] at hlip
      simpa [hη_zero, sqrtU_zero] using hlip
    · have hη_pos : 0 < η := lt_of_le_of_ne hη0 (Ne.symm hη_zero)
      have hlip := (deriv_and_sqrt_lipschitzU T e₁ e₂ (M := 10 * η) (by linarith) h12 hd2).1 θ
      have h20 : 2 * (10 * η) = 20 * η := by ring
      rwa [h20] at hlip
  · intro θ₁ θ₂
    by_cases hη_zero : η = 0
    · obtain ⟨h1a, h2a⟩ := hzero_eq hη_zero θ₁
      obtain ⟨h1b, h2b⟩ := hzero_eq hη_zero θ₂
      simp [h1a, h2a, h1b, h2b, hη_zero, sqrtU_zero]
    · have hη_pos : 0 < η := lt_of_le_of_ne hη0 (Ne.symm hη_zero)
      have hlip := (deriv_and_sqrt_lipschitzU T e₁ e₂ (M := 10 * η) (by linarith) h12 hd2).2 θ₁ θ₂
      have h5 : (10 * η) / 2 = 5 * η := by ring
      rwa [h5] at hlip

/-! ### Part 5: Lemma 4.2(2) — Unconditional Support Nonconstancy (`lem:sym2(2)`) -/

/-- Exact stereographic epigraph reduction for an ellipse `e ⊆ B²_T` tangent to `y = 1` at `(0, 1)`. -/
private def tangentSym2 {T : UltraTree} (e : ShapeEllipseU T) : Sym2 T :=
  let d := 1 - e.cy
  ⟨d ^ 3 / e.det, -(e.cx * d ^ 2) / e.det, e.s11 * d / e.det⟩

private lemma tangent_relations {T : UltraTree} (e : ShapeEllipseU T)
    (heB : e.toSet ⊆ unitDisk2DU T) (h1 : e.supportFn (0, 1) = 1) :
    0 < 1 - e.cy ∧ e.s22 = (1 - e.cy) ^ 2 ∧ e.s12 = -e.cx * (1 - e.cy) := by
  have hw_pos : 0 < sqrtU T e.s22 := sqrtU_pos T e.s22_pos
  have hsup : e.supportFn (0, 1) = e.cy + sqrtU T e.s22 := by
    simp [supportFn, halfWidth, quadForm]
  have hd_eq : 1 - e.cy = sqrtU T e.s22 := by linarith
  have hd_pos : 0 < 1 - e.cy := by rwa [hd_eq]
  have hs22_eq : e.s22 = (1 - e.cy) ^ 2 := by
    rw [hd_eq, sqrtU_sq T e.s22_pos.le]
  obtain ⟨p, hp_mem, hp_dot⟩ := exists_support_point T e (u := (0, 1)) (by norm_num)
  have hpy : p.2 = 1 := by
    have : p.1 * 0 + p.2 * 1 = 1 := by rw [hp_dot, h1]
    linarith
  have hp_disk := heB hp_mem
  simp only [unitDisk2DU, Set.mem_ofPred_eq, hpy] at hp_disk
  have hpx : p.1 = 0 := by
    have hsq : p.1 ^ 2 ≤ 0 := by linarith
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  have hmem01 : ((0 : T.carrier), (1 : T.carrier)) ∈ e.toSet := by
    rwa [← hpx, ← hpy]
  simp only [toSet, ellipseSetU, Set.mem_ofPred_eq] at hmem01
  have hmem01' : e.s22 * (0 - e.cx) ^ 2 - 2 * e.s12 * (0 - e.cx) * (1 - e.cy) +
      e.s11 * (1 - e.cy) ^ 2 ≤ e.det := by
    have hmul := mul_le_mul_of_nonneg_left hmem01 e.det_pos.le
    have hid : e.det * (e.s22 / e.det * (0 - e.cx) ^ 2 + 2 * (-e.s12 / e.det) * (0 - e.cx) * (1 - e.cy) +
        e.s11 / e.det * (1 - e.cy) ^ 2) =
        e.s22 * (0 - e.cx) ^ 2 - 2 * e.s12 * (0 - e.cx) * (1 - e.cy) + e.s11 * (1 - e.cy) ^ 2 := by
      field_simp [e.det_pos.ne']; ring
    linarith
  have hsq_le : (e.s12 + e.cx * (1 - e.cy)) ^ 2 ≤ 0 := by
    have hdet_eq : e.det = e.s11 * (1 - e.cy) ^ 2 - e.s12 ^ 2 := by simp only [det, hs22_eq]
    rw [hs22_eq, hdet_eq] at hmem01'
    have hid : (e.s12 + e.cx * (1 - e.cy)) ^ 2 =
        ((1 - e.cy) ^ 2 * (0 - e.cx) ^ 2 - 2 * e.s12 * (0 - e.cx) * (1 - e.cy) +
          e.s11 * (1 - e.cy) ^ 2) - (e.s11 * (1 - e.cy) ^ 2 - e.s12 ^ 2) := by ring
    linarith
  have hs12 : e.s12 + e.cx * (1 - e.cy) = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
  exact ⟨hd_pos, hs22_eq, by linarith⟩

private lemma tangent_subset_iff_sym2 {T : UltraTree} (e₁ e₂ : ShapeEllipseU T)
    (h1B : e₁.toSet ⊆ unitDisk2DU T) (h2B : e₂.toSet ⊆ unitDisk2DU T)
    (h1 : e₁.supportFn (0, 1) = 1) (h2 : e₂.supportFn (0, 1) = 1) :
    e₁.toSet ⊆ e₂.toSet ↔ (tangentSym2 e₁).neg.le (tangentSym2 e₂).neg := by
  obtain ⟨hd1, hs22_1, hs12_1⟩ := tangent_relations e₁ h1B h1
  obtain ⟨hd2, hs22_2, hs12_2⟩ := tangent_relations e₂ h2B h2
  have hchar : ∀ (e : ShapeEllipseU T),
      0 < 1 - e.cy → e.s22 = (1 - e.cy) ^ 2 → e.s12 = -e.cx * (1 - e.cy) →
      (∀ X : T.carrier, 0 < (tangentSym2 e).eval X) ∧
      (∀ (X S : T.carrier), 0 < S →
        ((2 * X / S, (S - 2) / S) ∈ e.toSet ↔ (tangentSym2 e).eval X ≤ S)) := by
    intro e hd hs22 hs12
    set d := 1 - e.cy
    have hdet : 0 < e.det := e.det_pos
    have hpos_eval : ∀ X : T.carrier, 0 < (tangentSym2 e).eval X := fun X => by
      simp only [tangentSym2, Sym2.eval]
      have hid : d ^ 3 / e.det * X ^ 2 + 2 * (-(e.cx * d ^ 2) / e.det) * X + e.s11 * d / e.det =
          (d / e.det) * (d * X - e.cx) ^ 2 + 1 / d := by
        have hdet_eq : e.det = e.s11 * d ^ 2 - e.cx ^ 2 * d ^ 2 := by
          simp only [det, hs22, hs12]; ring
        field_simp [hdet.ne', hd.ne']
        rw [hdet_eq]; ring
      rw [hid]
      have h1' : 0 ≤ (d / e.det) * (d * X - e.cx) ^ 2 := by positivity
      have h2' : 0 < 1 / d := div_pos one_pos hd
      linarith
    refine ⟨hpos_eval, fun X S hS => ?_⟩
    simp only [toSet, ellipseSetU, Set.mem_ofPred_eq, tangentSym2, Sym2.eval]
    have hmul_iff : e.s22 / e.det * (2 * X / S - e.cx) ^ 2 +
        2 * (-e.s12 / e.det) * (2 * X / S - e.cx) * ((S - 2) / S - e.cy) +
        e.s11 / e.det * ((S - 2) / S - e.cy) ^ 2 ≤ 1 ↔
        S ^ 2 * (e.s22 * (2 * X / S - e.cx) ^ 2 -
        2 * e.s12 * (2 * X / S - e.cx) * ((S - 2) / S - e.cy) +
        e.s11 * ((S - 2) / S - e.cy) ^ 2) ≤ S ^ 2 * e.det := by
      have hS2d : 0 < S ^ 2 * e.det := mul_pos (sq_pos_of_pos hS) hdet
      have hid : (S ^ 2 * e.det) * (e.s22 / e.det * (2 * X / S - e.cx) ^ 2 +
          2 * (-e.s12 / e.det) * (2 * X / S - e.cx) * ((S - 2) / S - e.cy) +
          e.s11 / e.det * ((S - 2) / S - e.cy) ^ 2) =
          S ^ 2 * (e.s22 * (2 * X / S - e.cx) ^ 2 -
          2 * e.s12 * (2 * X / S - e.cx) * ((S - 2) / S - e.cy) +
          e.s11 * ((S - 2) / S - e.cy) ^ 2) := by
        field_simp [hdet.ne']; ring
      constructor
      · intro h
        have hm := mul_le_mul_of_nonneg_left h hS2d.le
        linarith
      · intro h
        apply le_of_mul_le_mul_left _ hS2d
        linarith
    rw [hmul_iff]
    have hpoly : S ^ 2 * (e.s22 * (2 * X / S - e.cx) ^ 2 -
        2 * e.s12 * (2 * X / S - e.cx) * ((S - 2) / S - e.cy) +
        e.s11 * ((S - 2) / S - e.cy) ^ 2) - S ^ 2 * e.det =
        (4 * e.det / d) *
          ((d ^ 3 / e.det * X ^ 2 + 2 * (-(e.cx * d ^ 2) / e.det) * X + e.s11 * d / e.det) - S) := by
      have hdet_eq : e.det = e.s11 * d ^ 2 - e.cx ^ 2 * d ^ 2 := by
        simp only [det, hs22, hs12]; ring
      field_simp [hS.ne', hd.ne', hdet.ne']
      rw [hs22, hs12, hdet_eq]
      dsimp only [d]; ring
    have hfac_pos : 0 < 4 * e.det / d := by positivity
    constructor
    · intro h
      have hle0 : (4 * e.det / d) *
          ((d ^ 3 / e.det * X ^ 2 + 2 * (-(e.cx * d ^ 2) / e.det) * X + e.s11 * d / e.det) - S) ≤ 0 := by
        linarith
      have hsub : (d ^ 3 / e.det * X ^ 2 + 2 * (-(e.cx * d ^ 2) / e.det) * X + e.s11 * d / e.det) - S ≤ 0 := by
        by_contra hgt; push Not at hgt
        exact not_lt_of_ge hle0 (mul_pos hfac_pos hgt)
      linarith
    · intro h
      have hle0 : (4 * e.det / d) *
          ((d ^ 3 / e.det * X ^ 2 + 2 * (-(e.cx * d ^ 2) / e.det) * X + e.s11 * d / e.det) - S) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hfac_pos.le (by linarith)
      linarith
  obtain ⟨hpos1, hiff1⟩ := hchar e₁ hd1 hs22_1 hs12_1
  obtain ⟨hpos2, hiff2⟩ := hchar e₂ hd2 hs22_2 hs12_2
  rw [Sym2.neg_le_neg_iff, Sym2.le_iff_eval_le]
  constructor
  · intro hsub X
    have hSpos : 0 < (tangentSym2 e₁).eval X := hpos1 X
    have hmem1 : (2 * X / (tangentSym2 e₁).eval X,
        ((tangentSym2 e₁).eval X - 2) / (tangentSym2 e₁).eval X) ∈ e₁.toSet :=
      (hiff1 X _ hSpos).mpr le_rfl
    exact (hiff2 X _ hSpos).mp (hsub hmem1)
  · intro hq p hp
    have hp_disk := h1B hp
    simp only [unitDisk2DU, Set.mem_ofPred_eq] at hp_disk
    by_cases hy1 : p.2 = 1
    · have hx0 : p.1 = 0 := by
        have : p.1 ^ 2 ≤ 0 := by rw [hy1] at hp_disk; linarith
        exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
      have hp01 : p = (0, 1) := Prod.ext hx0 hy1
      rw [hp01]
      simp only [toSet, ellipseSetU, Set.mem_ofPred_eq]
      have hdet_eq : e₂.det = e₂.s11 * (1 - e₂.cy) ^ 2 - (-e₂.cx * (1 - e₂.cy)) ^ 2 := by
        simp only [det, hs22_2, hs12_2]
      have hval : e₂.s22 / e₂.det * (0 - e₂.cx) ^ 2 +
          2 * (-e₂.s12 / e₂.det) * (0 - e₂.cx) * (1 - e₂.cy) +
          e₂.s11 / e₂.det * (1 - e₂.cy) ^ 2 = 1 := by
        have hne := e₂.det_pos.ne'
        field_simp [hne]
        rw [hs22_2, hs12_2, hdet_eq]; ring
      exact le_of_eq hval
    · have hy_lt : p.2 < 1 := by
        have hle : p.2 ≤ 1 := by nlinarith only [hp_disk, sq_nonneg p.1]
        exact lt_of_le_of_ne hle hy1
      have h1my : 0 < 1 - p.2 := sub_pos.mpr hy_lt
      let S : T.carrier := 2 / (1 - p.2)
      let X : T.carrier := p.1 / (1 - p.2)
      have hSpos : 0 < S := div_pos two_pos h1my
      have hp_eq : p = (2 * X / S, (S - 2) / S) := by
        apply Prod.ext
        · simp only [X, S]; field_simp [h1my.ne']
        · simp only [S]; field_simp [h1my.ne']; ring
      rw [hp_eq] at hp ⊢
      exact (hiff2 X S hSpos).mpr (le_trans (hq X) ((hiff1 X S hSpos).mp hp))

/-- **Lemma 4.2(2) (`lem:sym2(2)`):** Unconditional support nonconstancy on `[M_sym]^3` for every
`T : UltraTree`, every 3D ellipse order, and every unit direction `u₀`. -/
theorem lem_4_2_support_nonconst :
    ∃ M_sym : ℕ, 2 ≤ M_sym ∧ ∀ (T : UltraTree)
      (E : (Fin 3 → Fin M_sym) → ShapeEllipseU T) (u₀ : T.carrier × T.carrier),
      u₀.1 ^ 2 + u₀.2 ^ 2 = 1 →
      (∀ x y : Fin 3 → Fin M_sym, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet) →
      ¬ (∀ x y : Fin 3 → Fin M_sym, (E x).supportFn u₀ = (E y).supportFn u₀) := by
  obtain ⟨M_sym, hM, hObs⟩ := lem_4_2_sym2_obstruction
  refine ⟨M_sym, hM, fun T E u₀ hu₀ hord hconst => ?_⟩
  have hdet_rot : u₀.2 * u₀.2 - (-u₀.1) * u₀.1 ≠ 0 := by
    have : u₀.2 * u₀.2 - (-u₀.1) * u₀.1 = u₀.1 ^ 2 + u₀.2 ^ 2 := by ring
    rw [this, hu₀]; exact one_ne_zero
  let E₁ : (Fin 3 → Fin M_sym) → ShapeEllipseU T := fun z =>
    (E z).affineMap u₀.2 (-u₀.1) u₀.1 u₀.2 0 0 hdet_rot
  have hord₁ : ∀ x y, x ≤ y ↔ (E₁ x).toSet ⊆ (E₁ y).toSet := fun x y => by
    rw [hord x y, affineMap_subset_iff]
  have hsup₁ : ∀ z, (E₁ z).supportFn (0, 1) = (E z).supportFn u₀ := fun z => by
    rw [affineMap_supportFn]
    have harg : (u₀.2 * 0 + u₀.1 * 1, -u₀.1 * 0 + u₀.2 * 1) = u₀ := by
      apply Prod.ext <;> ring
    rw [harg]; ring
  let top : Fin 3 → Fin M_sym := fun _ => ⟨M_sym - 1, by omega⟩
  let E₂ : (Fin 3 → Fin M_sym) → ShapeEllipseU T := fun z => northNorm (E₁ top) (E₁ z)
  have hord₂ : ∀ x y, x ≤ y ↔ (E₂ x).toSet ⊆ (E₂ y).toSet := fun x y => by
    rw [hord₁ x y, northNorm_subset_iff]
  have hsubB : ∀ z, (E₂ z).toSet ⊆ unitDisk2DU T := fun z => by
    have htop : (E₂ top).toSet = unitDisk2DU T := by
      show (northNorm (E₁ top) (E₁ top)).toSet = unitDisk2DU T
      rw [northNorm_self]
    rw [← htop]
    exact (hord₂ z top).mp (fun i => Fin.le_def.mpr (by dsimp [top]; have := (z i).2; omega))
  have hsup₂ : ∀ z, (E₂ z).supportFn (0, 1) = 1 := fun z => by
    have hconst₁ : (E₁ z).supportFn (0, 1) = (E₁ top).supportFn (0, 1) := by
      rw [hsup₁ z, hsup₁ top, hconst z top]
    unfold E₂ northNorm
    rw [affineMap_supportFn]
    dsimp only
    set e₀ := E₁ top
    have hw_pos : 0 < sqrtU T e₀.s22 := sqrtU_pos T e₀.s22_pos
    have h1 : (E₁ z).supportFn (0, 1 / sqrtU T e₀.s22) =
        (1 / sqrtU T e₀.s22) * (E₁ z).supportFn (0, 1) := by
      simp only [supportFn, halfWidth, quadForm]
      have hpos : 0 ≤ 1 / sqrtU T e₀.s22 := by positivity
      have hsq1 : (E₁ z).s11 * 0 ^ 2 + 2 * (E₁ z).s12 * 0 * (1 / sqrtU T e₀.s22) +
          (E₁ z).s22 * (1 / sqrtU T e₀.s22) ^ 2 = (E₁ z).s22 * (1 / sqrtU T e₀.s22) ^ 2 := by ring
      have hsq2 : (E₁ z).s11 * 0 ^ 2 + 2 * (E₁ z).s12 * 0 * 1 + (E₁ z).s22 * 1 ^ 2 =
          (E₁ z).s22 := by ring
      rw [hsq1, hsq2, sqrtU_mul T (E₁ z).s22_pos.le, sqrtU_sq_eq_abs, abs_of_nonneg hpos]
      ring
    have he0_sup : e₀.supportFn (0, 1) = e₀.cy + sqrtU T e₀.s22 := by
      simp [supportFn, halfWidth, quadForm]
    have hpair : (sqrtU T (e₀.s22 / e₀.det) * 0 + 0 * 1,
        -e₀.s12 / sqrtU T (e₀.s22 * e₀.det) * 0 + 1 / sqrtU T e₀.s22 * 1) =
        (0, 1 / sqrtU T e₀.s22) := by
      apply Prod.ext <;> ring
    rw [hpair, h1, hconst₁, he0_sup]
    field_simp [hw_pos.ne']
    ring
  apply hObs T
  refine ⟨fun z => (tangentSym2 (E₂ z)).neg, fun x y => ?_⟩
  rw [hord₂ x y, tangent_subset_iff_sym2 (E₂ x) (E₂ y) (hsubB x) (hsubB y) (hsup₂ x) (hsup₂ y)]

end ShapeEllipseU

end EllipseOrders
