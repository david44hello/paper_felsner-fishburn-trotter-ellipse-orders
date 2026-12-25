module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.UltraField

@[expose] public section

/-!
# Unconditional `Sym₂(K)` Loewner-Order Obstruction (Lemma 4.2(1))

Proves `lem_4_2_sym2_obstruction`: there exists a finite integer `M_sym ≥ 2` such that
over every `T : UltraTree` (including `ℝ`, `K = ℝ^ℕ/𝒰`, `K* = K^ℕ/𝒰`, and all iterated
ultraproducts), there is no order-embedding `A : [M_sym]^3 → (Sym₂(T), ⪯)` into the
Loewner positive semidefinite order on symmetric `2 × 2` matrices (equivalently, into
quadratic polynomials `q(X) = a X² + 2 b X + c` ordered pointwise).
-/

namespace EllipseOrders

open Filter UltraTree

/-! ### Part 1: `Sym2 T`, Loewner Order, Quadratic Evaluation, and Automorphisms -/

/-- A quadratic polynomial `q(X) = a X² + 2 b X + c` over `T.carrier`, representing the
symmetric `2 × 2` matrix `[[a, b], [b, c]] ∈ Sym₂(T)`. -/
structure Sym2 (T : UltraTree) where
  a : T.carrier
  b : T.carrier
  c : T.carrier

namespace Sym2

/-- Pointwise evaluation `q(X) = a X² + 2 b X + c`. -/
noncomputable def eval {T : UltraTree} (q : Sym2 T) (X : T.carrier) : T.carrier :=
  q.a * X ^ 2 + 2 * q.b * X + q.c

/-- Loewner positive semidefinite order `A ⪯ B` (`B - A ⪰ 0`). -/
def le {T : UltraTree} (A B : Sym2 T) : Prop :=
  A.a ≤ B.a ∧ A.c ≤ B.c ∧ (B.b - A.b) ^ 2 ≤ (B.a - A.a) * (B.c - A.c)

lemma eval_sub {T : UltraTree} (A B : Sym2 T) (X : T.carrier) :
    B.eval X - A.eval X = (B.a - A.a) * X ^ 2 + 2 * (B.b - A.b) * X + (B.c - A.c) := by
  simp only [eval]; ring

/-- Loewner order `A ⪯ B` is equivalent to pointwise quadratic order `∀ X, q_A(X) ≤ q_B(X)`. -/
lemma le_iff_eval_le {T : UltraTree} (A B : Sym2 T) :
    A.le B ↔ ∀ X : T.carrier, A.eval X ≤ B.eval X := by
  constructor
  · rintro ⟨ha, hc, hdisc⟩ X
    have hdiff : 0 ≤ B.eval X - A.eval X := by
      rw [eval_sub]
      by_cases hda : B.a - A.a = 0
      · have hdb : B.b - A.b = 0 := by
          have hsq : (B.b - A.b) ^ 2 ≤ 0 := by simpa [hda] using hdisc
          have hsq0 : 0 ≤ (B.b - A.b) ^ 2 := sq_nonneg _
          exact sq_eq_zero_iff.mp (le_antisymm hsq hsq0)
        rw [hda, hdb]; linarith
      · have hda_pos : 0 < B.a - A.a := lt_of_le_of_ne (sub_nonneg.mpr ha) (Ne.symm hda)
        have hmul : 0 ≤ (B.a - A.a) *
            ((B.a - A.a) * X ^ 2 + 2 * (B.b - A.b) * X + (B.c - A.c)) := by
          have hid : (B.a - A.a) *
              ((B.a - A.a) * X ^ 2 + 2 * (B.b - A.b) * X + (B.c - A.c)) =
              ((B.a - A.a) * X + (B.b - A.b)) ^ 2 +
              ((B.a - A.a) * (B.c - A.c) - (B.b - A.b) ^ 2) := by ring
          rw [hid]
          nlinarith [sq_nonneg ((B.a - A.a) * X + (B.b - A.b))]
        exact nonneg_of_mul_nonneg_right hmul hda_pos
    linarith
  · intro hev
    have hdiff : ∀ X : T.carrier,
        0 ≤ (B.a - A.a) * X ^ 2 + 2 * (B.b - A.b) * X + (B.c - A.c) := fun X => by
      have := sub_nonneg.mpr (hev X)
      rwa [eval_sub] at this
    have hc : A.c ≤ B.c := by
      have h0 := hdiff 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
        zero_add] at h0
      linarith
    have ha : A.a ≤ B.a := by
      by_contra hlt
      push Not at hlt
      set d : T.carrier := A.a - B.a
      have hd : 0 < d := sub_pos.mpr hlt
      set X : T.carrier := (2 * |B.b - A.b| + |B.c - A.c| + 1) / d + 1
      have hX1 : 1 ≤ X := by
        have hnum : 0 ≤ 2 * |B.b - A.b| + |B.c - A.c| + 1 := by positivity
        have hdiv : 0 ≤ (2 * |B.b - A.b| + |B.c - A.c| + 1) / d := div_nonneg hnum hd.le
        linarith
      have hdX : 2 * |B.b - A.b| + |B.c - A.c| + 1 < d * X := by
        have h1 : d * X = (2 * |B.b - A.b| + |B.c - A.c| + 1) + d := by
          simp only [X]; field_simp [hd.ne']
        linarith
      have hXsq : X ≤ X ^ 2 := by nlinarith
      have h1 : 2 * (B.b - A.b) * X ≤ 2 * |B.b - A.b| * X := by
        have hb : B.b - A.b ≤ |B.b - A.b| := le_abs_self _
        nlinarith
      have h2 : B.c - A.c ≤ |B.c - A.c| * X := by
        have hc' : B.c - A.c ≤ |B.c - A.c| := le_abs_self _
        have habs : 0 ≤ |B.c - A.c| := abs_nonneg _
        nlinarith
      have hval := hdiff X
      have hba : B.a - A.a = -d := by simp [d]
      rw [hba] at hval
      nlinarith
    refine ⟨ha, hc, ?_⟩
    by_cases hda : B.a - A.a = 0
    · have hdb : B.b - A.b = 0 := by
        by_contra hne
        set X : T.carrier := -((B.c - A.c) + 1) / (2 * (B.b - A.b))
        have h2b : 2 * (B.b - A.b) ≠ 0 := mul_ne_zero two_ne_zero hne
        have hval := hdiff X
        rw [hda] at hval
        have hmul : 2 * (B.b - A.b) * X = -((B.c - A.c) + 1) := by
          simp only [X]; exact mul_div_cancel₀ _ h2b
        linarith
      rw [hda, hdb]; simp
    · have hda_pos : 0 < B.a - A.a := lt_of_le_of_ne (sub_nonneg.mpr ha) (Ne.symm hda)
      have hval := hdiff (-(B.b - A.b) / (B.a - A.a))
      have hmul : 0 ≤ (B.a - A.a) *
          ((B.a - A.a) * (-(B.b - A.b) / (B.a - A.a)) ^ 2 +
            2 * (B.b - A.b) * (-(B.b - A.b) / (B.a - A.a)) + (B.c - A.c)) :=
        mul_nonneg hda_pos.le hval
      have hid : (B.a - A.a) *
          ((B.a - A.a) * (-(B.b - A.b) / (B.a - A.a)) ^ 2 +
            2 * (B.b - A.b) * (-(B.b - A.b) / (B.a - A.a)) + (B.c - A.c)) =
          (B.a - A.a) * (B.c - A.c) - (B.b - A.b) ^ 2 := by
        field_simp [hda_pos.ne']; ring
      linarith

/-- Horizontal shift `q'(X) = q(X + X₀)`. -/
noncomputable def shift {T : UltraTree} (X₀ : T.carrier) (q : Sym2 T) : Sym2 T where
  a := q.a
  b := q.a * X₀ + q.b
  c := q.eval X₀

lemma eval_shift {T : UltraTree} (X₀ : T.carrier) (q : Sym2 T) (X : T.carrier) :
    (q.shift X₀).eval X = q.eval (X + X₀) := by
  simp only [shift, eval]; ring

lemma shift_le_iff {T : UltraTree} (X₀ : T.carrier) (A B : Sym2 T) :
    (A.shift X₀).le (B.shift X₀) ↔ A.le B := by
  rw [le_iff_eval_le, le_iff_eval_le]
  constructor
  · intro h X
    simpa [eval_shift] using h (X - X₀)
  · intro h X
    simpa [eval_shift] using h (X + X₀)

/-- Negation `-A` reversing the Loewner order. -/
noncomputable def neg {T : UltraTree} (q : Sym2 T) : Sym2 T where
  a := -q.a
  b := -q.b
  c := -q.c

lemma neg_le_neg_iff {T : UltraTree} (A B : Sym2 T) :
    B.neg.le A.neg ↔ A.le B := by
  simp only [le, neg]
  constructor
  · rintro ⟨ha, hc, hdisc⟩
    refine ⟨by linarith, by linarith, ?_⟩
    have h1 : (-A.b - -B.b) ^ 2 = (B.b - A.b) ^ 2 := by ring
    have h2 : (-A.a - -B.a) * (-A.c - -B.c) = (B.a - A.a) * (B.c - A.c) := by ring
    linarith
  · rintro ⟨ha, hc, hdisc⟩
    refine ⟨by linarith, by linarith, ?_⟩
    have h1 : (-A.b - -B.b) ^ 2 = (B.b - A.b) ^ 2 := by ring
    have h2 : (-A.a - -B.a) * (-A.c - -B.c) = (B.a - A.a) * (B.c - A.c) := by ring
    linarith

/-- Completing the square for a comparable edge with `B.a > A.a`. -/
lemma eval_sub_ge_min_sq {T : UltraTree} {A B : Sym2 T} (hle : A.le B)
    (hda : 0 < B.a - A.a) (X : T.carrier) :
    (B.a - A.a) * (X - (-(B.b - A.b) / (B.a - A.a))) ^ 2 ≤ B.eval X - A.eval X := by
  rw [eval_sub]
  have hdisc := hle.2.2
  have hid : (B.a - A.a) *
      (((B.a - A.a) * X ^ 2 + 2 * (B.b - A.b) * X + (B.c - A.c)) -
        (B.a - A.a) * (X - (-(B.b - A.b) / (B.a - A.a))) ^ 2) =
      (B.a - A.a) * (B.c - A.c) - (B.b - A.b) ^ 2 := by
    field_simp [hda.ne']; ring
  have hnn : 0 ≤ ((B.a - A.a) * X ^ 2 + 2 * (B.b - A.b) * X + (B.c - A.c)) -
      (B.a - A.a) * (X - (-(B.b - A.b) / (B.a - A.a))) ^ 2 := by
    apply nonneg_of_mul_nonneg_right _ hda
    linarith
  linarith

/-- Upper bound `q_B(X) - q_A(X) ≤ 2 (Δa X² + Δc)` for every comparable edge `A ⪯ B`. -/
lemma eval_sub_le_two_mul {T : UltraTree} {A B : Sym2 T} (hle : A.le B) (X : T.carrier) :
    B.eval X - A.eval X ≤ 2 * ((B.a - A.a) * X ^ 2 + (B.c - A.c)) := by
  rw [eval_sub]
  have hda : 0 ≤ B.a - A.a := sub_nonneg.mpr hle.1
  have hdc : 0 ≤ B.c - A.c := sub_nonneg.mpr hle.2.1
  have hdisc := hle.2.2
  have h2b : 2 * (B.b - A.b) * X ≤ (B.a - A.a) * X ^ 2 + (B.c - A.c) := by
    have hsq : ((B.b - A.b) * X) ^ 2 ≤ ((B.a - A.a) * X ^ 2) * (B.c - A.c) := by
      have : ((B.b - A.b) * X) ^ 2 = (B.b - A.b) ^ 2 * X ^ 2 := by ring
      rw [this]
      have hX2 : 0 ≤ X ^ 2 := sq_nonneg X
      calc (B.b - A.b) ^ 2 * X ^ 2
          ≤ ((B.a - A.a) * (B.c - A.c)) * X ^ 2 := mul_le_mul_of_nonneg_right hdisc hX2
        _ = ((B.a - A.a) * X ^ 2) * (B.c - A.c) := by ring
    have hsum_nn : 0 ≤ (B.a - A.a) * X ^ 2 + (B.c - A.c) := by positivity
    nlinarith [sq_nonneg ((B.a - A.a) * X ^ 2 - (B.c - A.c)),
      sq_nonneg (2 * (B.b - A.b) * X - ((B.a - A.a) * X ^ 2 + (B.c - A.c)))]
  linarith

end Sym2

/-- An order-embedding of `[M]^3` into `(Sym₂(T), ⪯)`. -/
def IsSym2OrderEmbedding {T : UltraTree} {M : ℕ} (A : (Fin 3 → Fin M) → Sym2 T) : Prop :=
  ∀ x y : Fin 3 → Fin M, x ≤ y ↔ (A x).le (A y)

namespace IsSym2OrderEmbedding

lemma monotone_a {T : UltraTree} {M : ℕ} {A : (Fin 3 → Fin M) → Sym2 T}
    (hA : IsSym2OrderEmbedding A) : Monotone (fun x => (A x).a) :=
  fun _ _ hxy => ((hA _ _).mp hxy).1

lemma monotone_c {T : UltraTree} {M : ℕ} {A : (Fin 3 → Fin M) → Sym2 T}
    (hA : IsSym2OrderEmbedding A) : Monotone (fun x => (A x).c) :=
  fun _ _ hxy => ((hA _ _).mp hxy).2.1

lemma perm {T : UltraTree} {M : ℕ} {A : (Fin 3 → Fin M) → Sym2 T}
    (hA : IsSym2OrderEmbedding A) (σ : Equiv.Perm (Fin 3)) :
    IsSym2OrderEmbedding (fun x => A (fun i => x (σ i))) := by
  intro x y
  rw [← hA]
  constructor
  · intro h i; exact h (σ i)
  · intro h i
    have := h (σ.symm i)
    simpa using this

lemma restrict {T : UltraTree} {M M' : ℕ} {A : (Fin 3 → Fin M) → Sym2 T}
    (hA : IsSym2OrderEmbedding A) (ι : Fin 3 → Fin M' → Fin M) (hι : ∀ i, StrictMono (ι i)) :
    IsSym2OrderEmbedding (fun x => A (fun i => ι i (x i))) := by
  intro x y
  rw [← hA]
  constructor
  · intro h i; exact (hι i).monotone (h i)
  · intro h i; exact (hι i).le_iff_le.mp (h i)

lemma shift {T : UltraTree} {M : ℕ} {A : (Fin 3 → Fin M) → Sym2 T}
    (hA : IsSym2OrderEmbedding A) (X₀ : T.carrier) :
    IsSym2OrderEmbedding (fun x => (A x).shift X₀) := by
  intro x y
  rw [Sym2.shift_le_iff, hA]

/-- Coordinatewise order-reversing involution on `Fin M`. -/
def revFin {M : ℕ} (i : Fin M) : Fin M :=
  ⟨M - 1 - i.1, by omega⟩

lemma revFin_le_iff {M : ℕ} (i j : Fin M) :
    revFin i ≤ revFin j ↔ j ≤ i := by
  simp only [revFin, Fin.le_def]
  omega

/-- Exact order-dual embedding `A^op(x) = -A(rev x)` on `[M]^3`. -/
lemma op {T : UltraTree} {M : ℕ} {A : (Fin 3 → Fin M) → Sym2 T}
    (hA : IsSym2OrderEmbedding A) :
    IsSym2OrderEmbedding (fun x => (A (fun i => revFin (x i))).neg) := by
  intro x y
  rw [Sym2.neg_le_neg_iff, ← hA]
  constructor
  · intro h i; exact (revFin_le_iff _ _).mpr (h i)
  · intro h i; exact (revFin_le_iff _ _).mp (h i)

/-- On any `[M]^3` with `M ≥ 2`, `a` cannot be constant. -/
lemma not_const_a {T : UltraTree} {M : ℕ} (hM : 2 ≤ M) {A : (Fin 3 → Fin M) → Sym2 T}
    (hA : IsSym2OrderEmbedding A) : ¬ (∀ x y, (A x).a = (A y).a) := by
  intro hconst
  let z0 : Fin 3 → Fin M := fun _ => ⟨0, by omega⟩
  let p : Fin 3 → Fin M := fun i => if i = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let q : Fin 3 → Fin M := fun i => if i = 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hb_eq : ∀ x, (A x).b = (A z0).b := fun x => by
    have hz : z0 ≤ x := fun i => Fin.le_def.mpr (Nat.zero_le (x i).1)
    have hle := (hA z0 x).mp hz
    have hdisc := hle.2.2
    rw [hconst x z0, sub_self, zero_mul] at hdisc
    have h0 : (A x).b - (A z0).b = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hdisc (sq_nonneg _))
    linarith
  have hle_pq : (A p).c ≤ (A q).c → p ≤ q := fun hc => by
    apply (hA p q).mpr
    refine ⟨le_of_eq (hconst p q), hc, ?_⟩
    rw [hb_eq p, hb_eq q, sub_self, hconst q p, sub_self]; simp
  have hle_qp : (A q).c ≤ (A p).c → q ≤ p := fun hc => by
    apply (hA q p).mpr
    refine ⟨le_of_eq (hconst q p), hc, ?_⟩
    rw [hb_eq p, hb_eq q, sub_self, hconst p q, sub_self]; simp
  rcases le_total (A p).c (A q).c with h | h
  · have h0 := Fin.le_def.mp (hle_pq h 0)
    simp [p, q] at h0
  · have h1 := Fin.le_def.mp (hle_qp h 1)
    simp [p, q] at h1

/-- On any `[M]^3` with `M ≥ 2`, `c` cannot be constant. -/
lemma not_const_c {T : UltraTree} {M : ℕ} (hM : 2 ≤ M) {A : (Fin 3 → Fin M) → Sym2 T}
    (hA : IsSym2OrderEmbedding A) : ¬ (∀ x y, (A x).c = (A y).c) := by
  intro hconst
  let z0 : Fin 3 → Fin M := fun _ => ⟨0, by omega⟩
  let p : Fin 3 → Fin M := fun i => if i = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let q : Fin 3 → Fin M := fun i => if i = 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hb_eq : ∀ x, (A x).b = (A z0).b := fun x => by
    have hz : z0 ≤ x := fun i => Fin.le_def.mpr (Nat.zero_le (x i).1)
    have hle := (hA z0 x).mp hz
    have hdisc := hle.2.2
    rw [hconst x z0, sub_self, mul_zero] at hdisc
    have h0 : (A x).b - (A z0).b = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hdisc (sq_nonneg _))
    linarith
  have hle_pq : (A p).a ≤ (A q).a → p ≤ q := fun ha => by
    apply (hA p q).mpr
    refine ⟨ha, le_of_eq (hconst p q), ?_⟩
    rw [hb_eq p, hb_eq q, sub_self, hconst q p, sub_self]; simp
  have hle_qp : (A q).a ≤ (A p).a → q ≤ p := fun ha => by
    apply (hA q p).mpr
    refine ⟨ha, le_of_eq (hconst q p), ?_⟩
    rw [hb_eq p, hb_eq q, sub_self, hconst p q, sub_self]; simp
  rcases le_total (A p).a (A q).a with h | h
  · have h0 := Fin.le_def.mp (hle_pq h 0)
    simp [p, q] at h0
  · have h1 := Fin.le_def.mp (hle_qp h 1)
    simp [p, q] at h1

end IsSym2OrderEmbedding

/-! ### Part 2: Axis-0 Steps, Telescoping, and Step 1 (Infinitesimally Growing `a`) -/

/-- Unit step of a function along axis `k` at natural index `t` (`t + 1 < M`). -/
noncomputable def axisStep {T : UltraTree} {M : ℕ} (f : (Fin 3 → Fin M) → T.carrier) (k : Fin 3)
    (x : Fin 3 → Fin M) (t : ℕ) (ht : t + 1 < M) : T.carrier :=
  f (Function.update x k ⟨t + 1, ht⟩) - f (Function.update x k ⟨t, by omega⟩)

/-- Telescoping sum along a single axis `k` from `r` to `s` (`r ≤ s < M`). -/
lemma telescope_axis {T : UltraTree} {M : ℕ} (f : (Fin 3 → Fin M) → T.carrier) (k : Fin 3)
    (x : Fin 3 → Fin M) :
    ∀ (r s : ℕ) (hrs : r ≤ s) (hs : s < M),
      f (Function.update x k ⟨s, hs⟩) - f (Function.update x k ⟨r, by omega⟩) =
        ∑ j ∈ Finset.Ico r s,
          if hj : j + 1 < M then axisStep f k x j hj else 0 := by
  intro r s hrs hs
  induction s with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    simp
  | succ s ih =>
    by_cases hrs' : r ≤ s
    · rw [Finset.sum_Ico_succ_top hrs']
      have hs' : s < M := by omega
      have hih := ih hrs' hs'
      have hstep : (if hj : s + 1 < M then axisStep f k x s hj else 0) =
          f (Function.update x k ⟨s + 1, hs⟩) - f (Function.update x k ⟨s, hs'⟩) := by
        simp [axisStep, hs]
      rw [hstep, ← hih]
      ring
    · have hr : r = s + 1 := by omega
      subst hr
      simp

/-- An `a`-function on `[M]^3` with strict lex top axis `0` and infinitesimally growing
axis-`0` steps. -/
structure IsInfGrowingA {T : UltraTree} {M : ℕ} (a : (Fin 3 → Fin M) → T.carrier) : Prop where
  mono : Monotone a
  strict0 : ∀ x y : Fin 3 → Fin M, x 0 < y 0 → a x < a y
  littleO : ∀ (x x' : Fin 3 → Fin M) (t : ℕ) (ht1 : t + 1 < M) (ht2 : t + 2 < M),
    IsLittleO (axisStep a 0 x t ht1) (axisStep a 0 x' (t + 1) ht2)

lemma axisStep_pos_of_strict0 {T : UltraTree} {M : ℕ} {a : (Fin 3 → Fin M) → T.carrier}
    (hstrict : ∀ x y : Fin 3 → Fin M, x 0 < y 0 → a x < a y)
    (x : Fin 3 → Fin M) (t : ℕ) (ht : t + 1 < M) :
    0 < axisStep a 0 x t ht := by
  unfold axisStep
  apply sub_pos.mpr
  apply hstrict
  rw [Fin.lt_def]
  simp

lemma IsInfGrowingA.step_littleO_of_lt {T : UltraTree} {M : ℕ}
    {a : (Fin 3 → Fin M) → T.carrier} (ha : IsInfGrowingA a)
    (x x' : Fin 3 → Fin M) :
    ∀ (t₁ t₂ : ℕ) (h12 : t₁ < t₂) (ht2 : t₂ + 1 < M),
      IsLittleO (axisStep a 0 x t₁ (by omega)) (axisStep a 0 x' t₂ ht2) := by
  intro t₁ t₂ h12 ht2
  induction t₂ generalizing x' with
  | zero => omega
  | succ t₂ ih =>
    by_cases heq : t₁ = t₂
    · subst heq
      exact ha.littleO x x' t₁ (by omega) ht2
    · have h1 : IsLittleO (axisStep a 0 x t₁ (by omega)) (axisStep a 0 x' t₂ (by omega)) :=
        ih x' (by omega) (by omega)
      have h2 : IsLittleO (axisStep a 0 x' t₂ (by omega)) (axisStep a 0 x' (t₂ + 1) ht2) :=
        ha.littleO x' x' t₂ (by omega) ht2
      have hpos1 : 0 < axisStep a 0 x t₁ (by omega) := axisStep_pos_of_strict0 ha.strict0 _ _ _
      have hpos2 : 0 < axisStep a 0 x' t₂ (by omega) := axisStep_pos_of_strict0 ha.strict0 _ _ _
      have hpos3 : 0 < axisStep a 0 x' (t₂ + 1) ht2 := axisStep_pos_of_strict0 ha.strict0 _ _ _
      rw [isLittleO_pos_iff hpos1.le hpos3]
      intro C hC
      have hb1 := (isLittleO_pos_iff hpos1.le hpos2).mp h1 C hC
      have hb2 := (isLittleO_pos_iff hpos2.le hpos3).mp h2 1 one_pos
      have h1' : ofReal T 1 * axisStep a 0 x' t₂ (by omega) =
          axisStep a 0 x' t₂ (by omega) := by simp
      rw [h1'] at hb2
      exact le_trans hb1 hb2

/-- Restriction of an `IsInfGrowingA` function to any product subgrid stays `IsInfGrowingA`. -/
lemma IsInfGrowingA.restrict {T : UltraTree} {M M' : ℕ}
    {a : (Fin 3 → Fin M) → T.carrier} (ha : IsInfGrowingA a)
    (ι : Fin 3 → Fin M' → Fin M) (hι : ∀ i, StrictMono (ι i)) :
    IsInfGrowingA (fun x => a (fun i => ι i (x i))) where
  mono := fun x y hxy => ha.mono (fun i => (hι i).monotone (hxy i))
  strict0 := fun x y h0 => ha.strict0 (fun i => ι i (x i)) (fun i => ι i (y i)) (hι 0 h0)
  littleO := by
    intro x x' t ht1 ht2
    let f : (Fin 3 → Fin M') → T.carrier := fun z => a (fun i => ι i (z i))
    have hstrict_f : ∀ u v : Fin 3 → Fin M', u 0 < v 0 → f u < f v :=
      fun u v huv => ha.strict0 (fun i => ι i (u i)) (fun i => ι i (v i)) (hι 0 huv)
    have hpos_l : 0 < axisStep f 0 x t ht1 := axisStep_pos_of_strict0 hstrict_f x t ht1
    have hpos_r : 0 < axisStep f 0 x' (t + 1) ht2 := axisStep_pos_of_strict0 hstrict_f x' (t + 1) ht2
    rw [isLittleO_pos_iff hpos_l.le hpos_r]
    intro C hC
    let r0 : ℕ := (ι 0 ⟨t, by omega⟩).1
    let r1 : ℕ := (ι 0 ⟨t + 1, ht1⟩).1
    let r2 : ℕ := (ι 0 ⟨t + 2, ht2⟩).1
    have hr01 : r0 < r1 := Fin.lt_def.mp (hι 0 (Fin.lt_def.mpr (Nat.lt_succ_self t)))
    have hr12 : r1 < r2 := Fin.lt_def.mp (hι 0 (Fin.lt_def.mpr (Nat.lt_succ_self (t + 1))))
    have hr2M : r2 < M := (ι 0 ⟨t + 2, ht2⟩).2
    let x_img : Fin 3 → Fin M := fun i => ι i (x i)
    let x'_img : Fin 3 → Fin M := fun i => ι i (x' i)
    have hstep_l : axisStep f 0 x t ht1 =
        ∑ j ∈ Finset.Ico r0 r1,
          if hj : j + 1 < M then axisStep a 0 x_img j hj else 0 := by
      have harg1 : (fun i => ι i (Function.update x 0 ⟨t + 1, ht1⟩ i)) =
          Function.update x_img 0 ⟨r1, by omega⟩ := by
        ext i; fin_cases i <;> simp [x_img, r1]
      have harg0 : (fun i => ι i (Function.update x 0 ⟨t, by omega⟩ i)) =
          Function.update x_img 0 ⟨r0, by omega⟩ := by
        ext i; fin_cases i <;> simp [x_img, r0]
      have heq : axisStep f 0 x t ht1 =
          a (Function.update x_img 0 ⟨r1, by omega⟩) -
          a (Function.update x_img 0 ⟨r0, by omega⟩) := by
        unfold axisStep f; rw [harg1, harg0]
      rw [heq, telescope_axis a 0 x_img r0 r1 hr01.le (by omega)]
    have hstep_r_lb : axisStep a 0 x'_img r1 (by omega) ≤
        axisStep f 0 x' (t + 1) ht2 := by
      unfold axisStep f
      have hupd1 : (fun i => ι i (Function.update x' 0 ⟨t + 1, ht1⟩ i)) =
          Function.update x'_img 0 ⟨r1, by omega⟩ := by
        ext i; fin_cases i <;> simp [x'_img, r1]
      have hupd2 : Function.update x'_img 0 ⟨r1 + 1, by omega⟩ ≤
          (fun i => ι i (Function.update x' 0 ⟨t + 2, ht2⟩ i)) := by
        intro i; fin_cases i
        · rw [Fin.le_def]; dsimp; exact Nat.succ_le_of_lt hr12
        · simp [x'_img]
        · simp [x'_img]
      have hmon := ha.mono hupd2
      rw [hupd1]
      linarith
    have hcard : (Finset.Ico r0 r1).card = r1 - r0 := Nat.card_Ico r0 r1
    have hNpos : (0 : ℝ) < (r1 - r0 : ℕ) := by exact_mod_cast (Nat.sub_pos_of_lt hr01)
    have hterm : ∀ j ∈ Finset.Ico r0 r1,
        ofReal T (C * (r1 - r0 : ℕ)) *
          (if hj : j + 1 < M then axisStep a 0 x_img j hj else 0) ≤
          axisStep a 0 x'_img r1 (by omega) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hjM : j + 1 < M := by omega
      simp only [hjM, dite_true]
      have hlo := ha.step_littleO_of_lt x_img x'_img j r1 hj.2 (by omega)
      have hposj := axisStep_pos_of_strict0 ha.strict0 x_img j hjM
      have hposr1 := axisStep_pos_of_strict0 ha.strict0 x'_img r1 (by omega)
      exact (isLittleO_pos_iff hposj.le hposr1).mp hlo (C * (r1 - r0 : ℕ)) (mul_pos hC hNpos)
    have hsum : ofReal T (C * (r1 - r0 : ℕ)) * axisStep f 0 x t ht1 ≤
        ((Finset.Ico r0 r1).card : T.carrier) * axisStep a 0 x'_img r1 (by omega) := by
      rw [hstep_l, Finset.mul_sum]
      calc ∑ j ∈ Finset.Ico r0 r1,
            ofReal T (C * (r1 - r0 : ℕ)) *
              (if hj : j + 1 < M then axisStep a 0 x_img j hj else 0)
          ≤ ∑ _j ∈ Finset.Ico r0 r1, axisStep a 0 x'_img r1 (by omega) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.Ico r0 r1).card : T.carrier) * axisStep a 0 x'_img r1 (by omega) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hcard, map_mul, ofReal_natCast] at hsum
    have hNposT : (0 : T.carrier) < ((r1 - r0 : ℕ) : T.carrier) := by
      rw [← ofReal_natCast, ← map_zero (ofReal T), ofReal_lt_iff]
      exact hNpos
    have hcancel : ofReal T C * axisStep f 0 x t ht1 ≤
        axisStep a 0 x'_img r1 (by omega) := by
      have hmul : ((r1 - r0 : ℕ) : T.carrier) * (ofReal T C * axisStep f 0 x t ht1) ≤
          ((r1 - r0 : ℕ) : T.carrier) * axisStep a 0 x'_img r1 (by omega) := by
        linarith
      exact le_of_mul_le_mul_left hmul hNposT
    exact le_trans hcancel hstep_r_lb

/-- Lower bound on `a v - a u` by `axisStep a 0 u ((v 0).1 - 1)` when `u ≤ v` and `u 0 < v 0`. -/
lemma IsInfGrowingA.edge_ge_step {T : UltraTree} {M : ℕ}
    {a : (Fin 3 → Fin M) → T.carrier} (ha : IsInfGrowingA a)
    {u v : Fin 3 → Fin M} (huv : u ≤ v) (h0 : u 0 < v 0) :
    axisStep a 0 u ((v 0).1 - 1) (by omega) ≤ a v - a u := by
  unfold axisStep
  have hv0 : 1 ≤ (v 0).1 := by
    have := Fin.lt_def.mp h0; omega
  have h1 : u ≤ Function.update u 0 ⟨(v 0).1 - 1, by omega⟩ := by
    intro i; fin_cases i
    · change (u 0).1 ≤ (Function.update u 0 ⟨(v 0).1 - 1, by omega⟩ 0).1
      rw [Function.update_self]; dsimp
      have := Fin.lt_def.mp h0; omega
    · simp
    · simp
  have h2 : Function.update u 0 ⟨(v 0).1 - 1 + 1, by omega⟩ ≤ v := by
    intro i; fin_cases i
    · change (Function.update u 0 ⟨(v 0).1 - 1 + 1, by omega⟩ 0).1 ≤ (v 0).1
      rw [Function.update_self]; dsimp; omega
    · simpa using huv 1
    · simpa using huv 2
  have hm1 := ha.mono h1
  have hm2 := ha.mono h2
  linarith

/-- Master `IsLittleO` comparison for `a`-edges: whenever `x ≤ y`, `u ≤ v`, `u 0 < v 0`, and
either `y 0 + 1 < v 0` or (`1 ≤ y 0` and `y 0 < v 0`), we have `a y - a x = o(a v - a u)`. -/
lemma IsInfGrowingA.edge_littleO {T : UltraTree} {M : ℕ}
    {a : (Fin 3 → Fin M) → T.carrier} (ha : IsInfGrowingA a)
    {x y u v : Fin 3 → Fin M} (hxy : x ≤ y) (huv : u ≤ v) (hu0 : u 0 < v 0)
    (hgap : (y 0).1 + 1 < (v 0).1 ∨ (1 ≤ (y 0).1 ∧ (y 0).1 < (v 0).1)) :
    IsLittleO (a y - a x) (a v - a u) := by
  have hv0_pos : 1 ≤ (v 0).1 := by have := Fin.lt_def.mp hu0; omega
  have hv0_lt : (v 0).1 < M := (v 0).2
  have hdiff_nn : 0 ≤ a y - a x := sub_nonneg.mpr (ha.mono hxy)
  have hstep_pos : 0 < axisStep a 0 u ((v 0).1 - 1) (by omega) :=
    axisStep_pos_of_strict0 ha.strict0 _ _ _
  have hstep_le : axisStep a 0 u ((v 0).1 - 1) (by omega) ≤ a v - a u :=
    ha.edge_ge_step huv hu0
  have hv_pos : 0 < a v - a u := lt_of_lt_of_le hstep_pos hstep_le
  rw [isLittleO_pos_iff hdiff_nn hv_pos]
  intro C hC
  let z0 : Fin 3 → Fin M := fun _ => ⟨0, by omega⟩
  let zMax : Fin 3 → Fin M := fun _ => ⟨M - 1, by omega⟩
  rcases hgap with hgap1 | ⟨hy1, hy_lt⟩
  · -- Case `y 0 + 1 < v 0`: bound `a y - a x < a (y 0 + 1, 0, 0) - a (0, 0, 0)`
    have hlt_top : a y < a (Function.update z0 0 ⟨(y 0).1 + 1, by omega⟩) := by
      apply ha.strict0; rw [Fin.lt_def]; simp
    have hge_bot : a z0 ≤ a x := ha.mono (fun i => Fin.le_def.mpr (Nat.zero_le (x i).1))
    have htele := telescope_axis a 0 z0 0 ((y 0).1 + 1) (Nat.zero_le _) (by omega)
    have hupd0 : Function.update z0 0 ⟨0, by omega⟩ = z0 := by
      ext i; fin_cases i <;> simp [z0]
    rw [hupd0] at htele
    have hsum_ub : a y - a x ≤ ∑ j ∈ Finset.Ico 0 ((y 0).1 + 1),
        if hj : j + 1 < M then axisStep a 0 z0 j hj else 0 := by
      linarith
    set K : ℕ := (y 0).1 + 1
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    have hterm : ∀ j ∈ Finset.Ico 0 K,
        ofReal T (C * K) *
          (if hj : j + 1 < M then axisStep a 0 z0 j hj else 0) ≤
          axisStep a 0 u ((v 0).1 - 1) (by omega) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hjM : j + 1 < M := by omega
      simp only [hjM, dite_true]
      have hlo := ha.step_littleO_of_lt z0 u j ((v 0).1 - 1) (by omega) (by omega)
      have hpj := axisStep_pos_of_strict0 ha.strict0 z0 j hjM
      exact (isLittleO_pos_iff hpj.le hstep_pos).mp hlo (C * K) (mul_pos hC hKpos)
    have hsum : ofReal T (C * K) * (a y - a x) ≤
        (K : T.carrier) * axisStep a 0 u ((v 0).1 - 1) (by omega) := by
      have hC_nn : 0 ≤ ofReal T (C * K) := by
        rw [← map_zero (ofReal T), ofReal_le_iff]; positivity
      calc ofReal T (C * K) * (a y - a x)
          ≤ ofReal T (C * K) * ∑ j ∈ Finset.Ico 0 K,
              (if hj : j + 1 < M then axisStep a 0 z0 j hj else 0) :=
            mul_le_mul_of_nonneg_left hsum_ub hC_nn
        _ = ∑ j ∈ Finset.Ico 0 K,
              ofReal T (C * K) *
                (if hj : j + 1 < M then axisStep a 0 z0 j hj else 0) := by
            rw [Finset.mul_sum]
        _ ≤ ∑ _j ∈ Finset.Ico 0 K, axisStep a 0 u ((v 0).1 - 1) (by omega) :=
            Finset.sum_le_sum hterm
        _ = (K : T.carrier) * axisStep a 0 u ((v 0).1 - 1) (by omega) := by
            rw [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
    rw [map_mul, ofReal_natCast] at hsum
    have hKT : (0 : T.carrier) < (K : T.carrier) := by
      rw [← ofReal_natCast, ← map_zero (ofReal T), ofReal_lt_iff]; exact hKpos
    have hcancel : ofReal T C * (a y - a x) ≤
        axisStep a 0 u ((v 0).1 - 1) (by omega) := by
      apply le_of_mul_le_mul_left _ hKT
      linarith
    exact le_trans hcancel hstep_le
  · -- Case `1 ≤ y 0` and `y 0 < v 0`: split at `(y 0, 0, 0)`
    have hle_max : a y ≤ a (Function.update zMax 0 (y 0)) := by
      apply ha.mono
      intro i; fin_cases i
      · simp
      · change (y 1).1 ≤ (Function.update zMax 0 (y 0) 1).1
        rw [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]
        dsimp [zMax]; have := (y 1).2; omega
      · change (y 2).1 ≤ (Function.update zMax 0 (y 0) 2).1
        rw [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
        dsimp [zMax]; have := (y 2).2; omega
    have hge_bot : a z0 ≤ a x := ha.mono (fun i => Fin.le_def.mpr (Nat.zero_le (x i).1))
    have hslice_lt : a (Function.update zMax 0 (y 0)) - a (Function.update z0 0 (y 0)) <
        axisStep a 0 zMax ((y 0).1 - 1) (by omega) := by
      unfold axisStep
      have hupd : Function.update zMax 0 ⟨(y 0).1 - 1 + 1, by omega⟩ =
          Function.update zMax 0 (y 0) := by
        congr 1; apply Fin.ext; dsimp; omega
      rw [hupd]
      have hprev : a (Function.update zMax 0 ⟨(y 0).1 - 1, by omega⟩) <
          a (Function.update z0 0 (y 0)) := by
        apply ha.strict0; rw [Fin.lt_def]; simp; omega
      linarith
    have htele := telescope_axis a 0 z0 0 (y 0).1 (Nat.zero_le _) (y 0).2
    have hupd0 : Function.update z0 0 ⟨0, by omega⟩ = z0 := by
      ext i; fin_cases i <;> simp [z0]
    rw [hupd0] at htele
    have hsum_ub : a y - a x ≤
        axisStep a 0 zMax ((y 0).1 - 1) (by omega) +
        ∑ j ∈ Finset.Ico 0 (y 0).1,
          if hj : j + 1 < M then axisStep a 0 z0 j hj else 0 := by
      linarith
    set K : ℕ := (y 0).1 + 1
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    have hslice_lo : ofReal T (C * K) *
        axisStep a 0 zMax ((y 0).1 - 1) (by omega) ≤
        axisStep a 0 u ((v 0).1 - 1) (by omega) := by
      have hlo := ha.step_littleO_of_lt zMax u ((y 0).1 - 1) ((v 0).1 - 1) (by omega) (by omega)
      have hpm := axisStep_pos_of_strict0 ha.strict0 zMax ((y 0).1 - 1) (by omega)
      exact (isLittleO_pos_iff hpm.le hstep_pos).mp hlo (C * K) (mul_pos hC hKpos)
    have hterm : ∀ j ∈ Finset.Ico 0 (y 0).1,
        ofReal T (C * K) *
          (if hj : j + 1 < M then axisStep a 0 z0 j hj else 0) ≤
          axisStep a 0 u ((v 0).1 - 1) (by omega) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hjM : j + 1 < M := by omega
      simp only [hjM, dite_true]
      have hlo := ha.step_littleO_of_lt z0 u j ((v 0).1 - 1) (by omega) (by omega)
      have hpj := axisStep_pos_of_strict0 ha.strict0 z0 j hjM
      exact (isLittleO_pos_iff hpj.le hstep_pos).mp hlo (C * K) (mul_pos hC hKpos)
    have hC_nn : 0 ≤ ofReal T (C * K) := by
      rw [← map_zero (ofReal T), ofReal_le_iff]; positivity
    have hsum : ofReal T (C * K) * (a y - a x) ≤
        (K : T.carrier) * axisStep a 0 u ((v 0).1 - 1) (by omega) := by
      have h1 : ofReal T (C * K) * (a y - a x) ≤
          ofReal T (C * K) * axisStep a 0 zMax ((y 0).1 - 1) (by omega) +
          ∑ j ∈ Finset.Ico 0 (y 0).1,
            ofReal T (C * K) *
              (if hj : j + 1 < M then axisStep a 0 z0 j hj else 0) := by
        rw [← Finset.mul_sum, ← mul_add]
        exact mul_le_mul_of_nonneg_left hsum_ub hC_nn
      have h2 : ∑ j ∈ Finset.Ico 0 (y 0).1,
            ofReal T (C * K) *
              (if hj : j + 1 < M then axisStep a 0 z0 j hj else 0) ≤
          ((y 0).1 : T.carrier) * axisStep a 0 u ((v 0).1 - 1) (by omega) := by
        calc ∑ j ∈ Finset.Ico 0 (y 0).1,
              ofReal T (C * K) *
                (if hj : j + 1 < M then axisStep a 0 z0 j hj else 0)
            ≤ ∑ _j ∈ Finset.Ico 0 (y 0).1, axisStep a 0 u ((v 0).1 - 1) (by omega) :=
              Finset.sum_le_sum hterm
          _ = ((y 0).1 : T.carrier) * axisStep a 0 u ((v 0).1 - 1) (by omega) := by
              rw [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
      have hKcast : (K : T.carrier) = 1 + ((y 0).1 : T.carrier) := by
        simp only [K]; push_cast; ring
      rw [hKcast]
      linarith
    rw [map_mul, ofReal_natCast] at hsum
    have hKT : (0 : T.carrier) < (K : T.carrier) := by
      rw [← ofReal_natCast, ← map_zero (ofReal T), ofReal_lt_iff]; exact hKpos
    have hcancel : ofReal T C * (a y - a x) ≤
        axisStep a 0 u ((v 0).1 - 1) (by omega) := by
      apply le_of_mul_le_mul_left _ hKT
      linarith
    exact le_trans hcancel hstep_le

/-- Step 1 (finite stage over `T = .real`): from arbitrary-size `.real`-embeddings, extract
for every `L ≥ 2` and `n ≥ 2` a `[L]^3` embedding whose `a` has strict lex top axis `0` and
factor-`n` growing axis-`0` steps. -/
private lemma step1_real_stage (hAll : ∀ N : ℕ, ∃ A : (Fin 3 → Fin N) → Sym2 .real,
    IsSym2OrderEmbedding A) (L : ℕ) (hL : 2 ≤ L) (n : ℕ) (hn : 2 ≤ n) :
    ∃ A : (Fin 3 → Fin L) → Sym2 .real,
      IsSym2OrderEmbedding A ∧
      (∀ x y : Fin 3 → Fin L, x 0 < y 0 → (A x).a < (A y).a) ∧
      (∀ (x x' : Fin 3 → Fin L) (t : ℕ) (ht1 : t + 1 < L) (ht2 : t + 2 < L),
        ofReal .real (n : ℝ) * axisStep (fun z => (A z).a) 0 x t ht1 ≤
          axisStep (fun z => (A z).a) 0 x' (t + 1) ht2) := by
  let B : ℕ := 10 * n
  have hB : 20 ≤ B := by omega
  let M : ℕ := B ^ L + 1
  have hML : L ≤ M := by
    have h1 : L ≤ 2 ^ L := Nat.le_of_lt Nat.lt_two_pow_self
    have h2 : 2 ^ L ≤ B ^ L := Nat.pow_le_pow_left (by omega) L
    omega
  have hM2 : 2 ≤ M := by omega
  obtain ⟨N, hN⟩ := lem_2_6_lex_ramsey_ultra 3 M (n : ℝ) (by omega) hM2 (by exact_mod_cast hn)
  obtain ⟨A₀, hA₀⟩ := hAll N
  obtain ⟨ι, active, σ, hι, _hnd, _hσ, hmon, hdep, hlex, hstep⟩ :=
    hN .real (fun x => (A₀ x).a)
  let A₁ : (Fin 3 → Fin M) → Sym2 .real := fun x => A₀ (fun i => ι i (x i))
  have hA₁ : IsSym2OrderEmbedding A₁ := hA₀.restrict ι hι
  have hact_ne : active ≠ [] := by
    intro hemp
    apply hA₁.not_const_a hM2
    intro x y
    exact hdep x y (by simp [hemp])
  rcases List.exists_cons_of_ne_nil hact_ne with ⟨k₁, rest, hact⟩
  have hσ_pos : σ k₁ = 1 := by
    apply hmon hA₀.monotone_a
    rw [hact]; exact List.mem_cons_self
  let perm0 : Equiv.Perm (Fin 3) := Equiv.swap 0 k₁
  let A₂ : (Fin 3 → Fin M) → Sym2 .real := fun x => A₁ (fun i => x (perm0 i))
  have hA₂ : IsSym2OrderEmbedding A₂ := hA₁.perm perm0
  have hstrict0 : ∀ x y : Fin 3 → Fin M, x 0 < y 0 → (A₂ x).a < (A₂ y).a := by
    intro x y h0
    apply hlex (fun i => x (perm0 i)) (fun i => y (perm0 i)) k₁
    · rw [hact]; exact List.mem_cons_self
    · rw [hact]; simp
    · left
      refine ⟨hσ_pos, ?_⟩
      simpa [perm0, Equiv.swap_apply_right] using h0
  obtain ⟨_hpos_raw, hbr⟩ := hstep k₁ rest hact
  have hstep_eq : ∀ (x : Fin 3 → Fin M) (t : ℕ) (ht : t + 1 < M),
      axisStep (fun z => (A₂ z).a) 0 x t ht =
      σ k₁ * ((A₁ (Function.update (fun i => x (perm0 i)) k₁ ⟨t + 1, ht⟩)).a -
              (A₁ (Function.update (fun i => x (perm0 i)) k₁ ⟨t, by omega⟩)).a) := by
    intro x t ht
    rw [hσ_pos, one_mul]
    unfold axisStep A₂; dsimp only
    have harg : ∀ v : Fin M, (fun i => Function.update x 0 v (perm0 i)) =
        Function.update (fun i => x (perm0 i)) k₁ v := fun v => by
      ext i
      by_cases hi : i = k₁
      · subst hi; simp [perm0, Equiv.swap_apply_right]
      · have hne : perm0 i ≠ 0 := by
          intro h0; apply hi
          have := congrArg perm0 h0
          simpa [perm0] using this
        simp [Function.update_of_ne hi, Function.update_of_ne hne]
    rw [harg ⟨t + 1, ht⟩, harg ⟨t, by omega⟩]
  rcases hbr with ⟨Δ, hΔpos, hcomp⟩ | hshrink | hgrow
  · -- Comparable `[1, 6]`: thin axis `0` via `j ↦ B ^ j`
    have hpow_lt : ∀ j : Fin L, B ^ j.1 < M := fun j => by
      have : B ^ j.1 < B ^ L := Nat.pow_lt_pow_right (by omega) j.2
      omega
    let thin : Fin 3 → Fin L → Fin M := fun i j =>
      if i = 0 then ⟨B ^ j.1, hpow_lt j⟩ else ⟨j.1, by omega⟩
    have hthin_mono : ∀ i, StrictMono (thin i) := by
      intro i j₁ j₂ h12
      by_cases hi : i = 0
      · subst hi
        rw [Fin.lt_def]; simp only [thin, ite_true]
        exact Nat.pow_lt_pow_right (by omega) (Fin.lt_def.mp h12)
      · rw [Fin.lt_def]; simp only [thin, hi, ite_false]
        exact Fin.lt_def.mp h12
    let A₃ : (Fin 3 → Fin L) → Sym2 .real := fun x => A₂ (fun i => thin i (x i))
    refine ⟨A₃, hA₂.restrict thin hthin_mono, ?_, ?_⟩
    · intro x y h0
      exact hstrict0 (fun i => thin i (x i)) (fun i => thin i (y i)) (hthin_mono 0 h0)
    · intro x x' t ht1 ht2
      let x_img : Fin 3 → Fin M := fun i => thin i (x i)
      let x'_img : Fin 3 → Fin M := fun i => thin i (x' i)
      have harg_x : ∀ (k : ℕ) (hk : k < L),
          (fun i => thin i (Function.update x 0 ⟨k, hk⟩ i)) =
          Function.update x_img 0 ⟨B ^ k, hpow_lt ⟨k, hk⟩⟩ := fun k hk => by
        ext i; fin_cases i <;> simp [x_img, thin]
      have harg_x' : ∀ (k : ℕ) (hk : k < L),
          (fun i => thin i (Function.update x' 0 ⟨k, hk⟩ i)) =
          Function.update x'_img 0 ⟨B ^ k, hpow_lt ⟨k, hk⟩⟩ := fun k hk => by
        ext i; fin_cases i <;> simp [x'_img, thin]
      have hstep_t : axisStep (fun z => (A₃ z).a) 0 x t ht1 =
          ∑ j ∈ Finset.Ico (B ^ t) (B ^ (t + 1)),
            if hj : j + 1 < M then axisStep (fun z => (A₂ z).a) 0 x_img j hj else 0 := by
        have heq : axisStep (fun z => (A₃ z).a) 0 x t ht1 =
            (A₂ (Function.update x_img 0 ⟨B ^ (t + 1), hpow_lt ⟨t + 1, ht1⟩⟩)).a -
            (A₂ (Function.update x_img 0 ⟨B ^ t, hpow_lt ⟨t, by omega⟩⟩)).a := by
          unfold axisStep A₃; dsimp only; rw [harg_x (t + 1) ht1, harg_x t (by omega)]
        rw [heq, telescope_axis (fun z => (A₂ z).a) 0 x_img (B ^ t) (B ^ (t + 1))
          (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)) (hpow_lt ⟨t + 1, ht1⟩)]
      have hstep_t1 : axisStep (fun z => (A₃ z).a) 0 x' (t + 1) ht2 =
          ∑ j ∈ Finset.Ico (B ^ (t + 1)) (B ^ (t + 2)),
            if hj : j + 1 < M then axisStep (fun z => (A₂ z).a) 0 x'_img j hj else 0 := by
        have heq : axisStep (fun z => (A₃ z).a) 0 x' (t + 1) ht2 =
            (A₂ (Function.update x'_img 0 ⟨B ^ (t + 2), hpow_lt ⟨t + 2, ht2⟩⟩)).a -
            (A₂ (Function.update x'_img 0 ⟨B ^ (t + 1), hpow_lt ⟨t + 1, ht1⟩⟩)).a := by
          unfold axisStep A₃; dsimp only; rw [harg_x' (t + 2) ht2, harg_x' (t + 1) ht1]
        rw [heq, telescope_axis (fun z => (A₂ z).a) 0 x'_img (B ^ (t + 1)) (B ^ (t + 2))
          (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)) (hpow_lt ⟨t + 2, ht2⟩)]
      have hub : axisStep (fun z => (A₃ z).a) 0 x t ht1 ≤
          ((B ^ (t + 1) - B ^ t : ℕ) : UltraTree.real.carrier) * (6 * Δ) := by
        rw [hstep_t]
        calc ∑ j ∈ Finset.Ico (B ^ t) (B ^ (t + 1)),
              (if hj : j + 1 < M then axisStep (fun z => (A₂ z).a) 0 x_img j hj else 0)
            ≤ ∑ _j ∈ Finset.Ico (B ^ t) (B ^ (t + 1)), (6 * Δ) := by
              apply Finset.sum_le_sum; intro j hj
              rw [Finset.mem_Ico] at hj
              have hBt1 : B ^ (t + 1) < M := hpow_lt ⟨t + 1, ht1⟩
              have hjM : j + 1 < M := by omega
              simp only [hjM, dite_true, hstep_eq]
              exact (hcomp (fun i => x_img (perm0 i)) ⟨j, by omega⟩ hjM).2
          _ = ((B ^ (t + 1) - B ^ t : ℕ) : UltraTree.real.carrier) * (6 * Δ) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hlb : ((B ^ (t + 2) - B ^ (t + 1) : ℕ) : UltraTree.real.carrier) * Δ ≤
          axisStep (fun z => (A₃ z).a) 0 x' (t + 1) ht2 := by
        rw [hstep_t1]
        calc ((B ^ (t + 2) - B ^ (t + 1) : ℕ) : UltraTree.real.carrier) * Δ
            = ∑ _j ∈ Finset.Ico (B ^ (t + 1)) (B ^ (t + 2)), Δ := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.Ico (B ^ (t + 1)) (B ^ (t + 2)),
              (if hj : j + 1 < M then axisStep (fun z => (A₂ z).a) 0 x'_img j hj else 0) := by
              apply Finset.sum_le_sum; intro j hj
              rw [Finset.mem_Ico] at hj
              have hBt2 : B ^ (t + 2) < M := hpow_lt ⟨t + 2, ht2⟩
              have hjM : j + 1 < M := by omega
              simp only [hjM, dite_true, hstep_eq]
              exact (hcomp (fun i => x'_img (perm0 i)) ⟨j, by omega⟩ hjM).1
      have hdiff_mul : B ^ (t + 2) - B ^ (t + 1) = B * (B ^ (t + 1) - B ^ t) := by
        have h1 : B ^ (t + 2) = B * B ^ (t + 1) := by ring
        have h2 : B ^ (t + 1) = B * B ^ t := by ring
        rw [h1, h2, ← Nat.mul_sub]
      have hdiff_cast : ((B ^ (t + 2) - B ^ (t + 1) : ℕ) : UltraTree.real.carrier) =
          (B : UltraTree.real.carrier) * ((B ^ (t + 1) - B ^ t : ℕ) : UltraTree.real.carrier) := by
        rw [hdiff_mul, Nat.cast_mul]
      have hBcast : (B : UltraTree.real.carrier) = 10 * (n : UltraTree.real.carrier) := by
        simp [B]
      have hncast : ofReal .real (n : ℝ) = (n : UltraTree.real.carrier) := ofReal_natCast .real n
      have hnn : (0 : UltraTree.real.carrier) ≤ ((B ^ (t + 1) - B ^ t : ℕ) : UltraTree.real.carrier) := by
        positivity
      have hn_nn : (0 : UltraTree.real.carrier) ≤ (n : UltraTree.real.carrier) := by positivity
      rw [hncast]
      calc (n : UltraTree.real.carrier) * axisStep (fun z => (A₃ z).a) 0 x t ht1
          ≤ (n : UltraTree.real.carrier) *
              (((B ^ (t + 1) - B ^ t : ℕ) : UltraTree.real.carrier) * (6 * Δ)) :=
            mul_le_mul_of_nonneg_left hub hn_nn
        _ ≤ (10 * (n : UltraTree.real.carrier)) *
              (((B ^ (t + 1) - B ^ t : ℕ) : UltraTree.real.carrier) * Δ) := by
            have hprod : (0 : UltraTree.real.carrier) ≤
                (n : UltraTree.real.carrier) *
                  (((B ^ (t + 1) - B ^ t : ℕ) : UltraTree.real.carrier) * Δ) :=
              mul_nonneg hn_nn (mul_nonneg hnn hΔpos.le)
            linarith only [hprod]
        _ = ((B ^ (t + 2) - B ^ (t + 1) : ℕ) : UltraTree.real.carrier) * Δ := by
            rw [hdiff_cast, hBcast]; ring
        _ ≤ axisStep (fun z => (A₃ z).a) 0 x' (t + 1) ht2 := hlb
  · -- Factor-`n` shrinking: restrict to `Fin L`, then apply exact order-dual `A ↦ A^op`!
    let emb : Fin 3 → Fin L → Fin M := fun _ j => ⟨j.1, by omega⟩
    have hemb : ∀ i, StrictMono (emb i) := fun _ _ _ h => h
    let A₃ : (Fin 3 → Fin L) → Sym2 .real := fun x => A₂ (fun i => emb i (x i))
    have hA₃ : IsSym2OrderEmbedding A₃ := hA₂.restrict emb hemb
    let A₄ : (Fin 3 → Fin L) → Sym2 .real :=
      fun x => (A₃ (fun i => IsSym2OrderEmbedding.revFin (x i))).neg
    refine ⟨A₄, hA₃.op, ?_, ?_⟩
    · intro x y h0
      simp only [A₄, Sym2.neg]
      have hrev : emb 0 (IsSym2OrderEmbedding.revFin (y 0)) <
          emb 0 (IsSym2OrderEmbedding.revFin (x 0)) := by
        rw [Fin.lt_def]; simp only [emb, IsSym2OrderEmbedding.revFin]
        have := Fin.lt_def.mp h0; omega
      have hlt : (A₂ (fun i => emb i (IsSym2OrderEmbedding.revFin (y i)))).a <
          (A₂ (fun i => emb i (IsSym2OrderEmbedding.revFin (x i)))).a :=
        hstrict0 (fun i => emb i (IsSym2OrderEmbedding.revFin (y i)))
          (fun i => emb i (IsSym2OrderEmbedding.revFin (x i))) hrev
      linarith
    · intro x x' t ht1 ht2
      let rx : Fin 3 → Fin M := fun i => emb i (IsSym2OrderEmbedding.revFin (x i))
      let rx' : Fin 3 → Fin M := fun i => emb i (IsSym2OrderEmbedding.revFin (x' i))
      have harg_rev : ∀ (z : Fin 3 → Fin L) (k : ℕ) (hk : k < L),
          (fun i => emb i (IsSym2OrderEmbedding.revFin (Function.update z 0 ⟨k, hk⟩ i))) =
          Function.update (fun i => emb i (IsSym2OrderEmbedding.revFin (z i))) 0
            ⟨L - 1 - k, by omega⟩ := fun z k hk => by
        ext i; fin_cases i
        · simp [emb, IsSym2OrderEmbedding.revFin]
        · simp
        · simp
      have hst1 : axisStep (fun z => (A₄ z).a) 0 x t ht1 =
          axisStep (fun z => (A₂ z).a) 0 rx (L - 2 - t) (by omega) := by
        unfold axisStep A₄ A₃ Sym2.neg; dsimp only
        rw [harg_rev x (t + 1) ht1, harg_rev x t (by omega)]
        have hf1 : (⟨L - 1 - (t + 1), by omega⟩ : Fin M) = ⟨L - 2 - t, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        have hf2 : (⟨L - 1 - t, by omega⟩ : Fin M) = ⟨L - 2 - t + 1, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hf1, hf2]; ring
      have hst2 : axisStep (fun z => (A₄ z).a) 0 x' (t + 1) ht2 =
          axisStep (fun z => (A₂ z).a) 0 rx' (L - 3 - t) (by omega) := by
        unfold axisStep A₄ A₃ Sym2.neg; dsimp only
        rw [harg_rev x' (t + 2) ht2, harg_rev x' (t + 1) ht1]
        have hf1 : (⟨L - 1 - (t + 2), by omega⟩ : Fin M) = ⟨L - 3 - t, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        have hf2 : (⟨L - 1 - (t + 1), by omega⟩ : Fin M) = ⟨L - 3 - t + 1, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hf1, hf2]; ring
      rw [hst1, hst2, hstep_eq, hstep_eq]
      have hsh := hshrink (fun i => rx' (perm0 i)) (fun i => rx (perm0 i))
        ⟨L - 3 - t, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have hf3 : (⟨L - 3 - t + 1, by omega⟩ : Fin M) = ⟨L - 2 - t, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      have hf4 : (⟨L - 3 - t + 1 + 1, by omega⟩ : Fin M) = ⟨L - 2 - t + 1, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      simpa only [hf3, hf4] using hsh
  · -- Factor-`n` growing: restrict directly to `Fin L`
    let emb : Fin 3 → Fin L → Fin M := fun _ j => ⟨j.1, by omega⟩
    have hemb : ∀ i, StrictMono (emb i) := fun _ _ _ h => h
    let A₃ : (Fin 3 → Fin L) → Sym2 .real := fun x => A₂ (fun i => emb i (x i))
    refine ⟨A₃, hA₂.restrict emb hemb, ?_, ?_⟩
    · intro x y h0
      exact hstrict0 (fun i => emb i (x i)) (fun i => emb i (y i)) (hemb 0 h0)
    · intro x x' t ht1 ht2
      let ex : Fin 3 → Fin M := fun i => emb i (x i)
      let ex' : Fin 3 → Fin M := fun i => emb i (x' i)
      have harg_emb : ∀ (z : Fin 3 → Fin L) (k : ℕ) (hk : k < L),
          (fun i => emb i (Function.update z 0 ⟨k, hk⟩ i)) =
          Function.update (fun i => emb i (z i)) 0 ⟨k, by omega⟩ := fun z k hk => by
        ext i; fin_cases i <;> simp [emb]
      have hst1 : axisStep (fun z => (A₃ z).a) 0 x t ht1 =
          axisStep (fun z => (A₂ z).a) 0 ex t (by omega) := by
        unfold axisStep A₃; dsimp only; rw [harg_emb x (t + 1) ht1, harg_emb x t (by omega)]
      have hst2 : axisStep (fun z => (A₃ z).a) 0 x' (t + 1) ht2 =
          axisStep (fun z => (A₂ z).a) 0 ex' (t + 1) (by omega) := by
        unfold axisStep A₃; dsimp only; rw [harg_emb x' (t + 2) ht2, harg_emb x' (t + 1) ht1]
      rw [hst1, hst2, hstep_eq, hstep_eq]
      exact hgrow (fun i => ex (perm0 i)) (fun i => ex' (perm0 i))
        ⟨t, by omega⟩ (by dsimp; omega) (by dsimp; omega)

/-- Step 1 (ultrapower lift): from arbitrary-size `ℝ`-embeddings, obtain an embedding on
`[L]^3` over `UltraTree.ultraReal` with `IsInfGrowingA`. -/
private lemma step1_ultraReal (hAll : ∀ N : ℕ, ∃ A : (Fin 3 → Fin N) → Sym2 .real,
    IsSym2OrderEmbedding A) (L : ℕ) (hL : 2 ≤ L) :
    ∃ A : (Fin 3 → Fin L) → Sym2 UltraTree.ultraReal,
      IsSym2OrderEmbedding A ∧ IsInfGrowingA (fun x => (A x).a) := by
  have hseq : ∀ n : ℕ, ∃ A : (Fin 3 → Fin L) → Sym2 .real,
      2 ≤ n →
        IsSym2OrderEmbedding A ∧
        (∀ x y : Fin 3 → Fin L, x 0 < y 0 → (A x).a < (A y).a) ∧
        (∀ (x x' : Fin 3 → Fin L) (t : ℕ) (ht1 : t + 1 < L) (ht2 : t + 2 < L),
          ofReal .real (n : ℝ) * axisStep (fun z => (A z).a) 0 x t ht1 ≤
            axisStep (fun z => (A z).a) 0 x' (t + 1) ht2) := by
    intro n
    by_cases hn : 2 ≤ n
    · obtain ⟨A, h1, h2, h3⟩ := step1_real_stage hAll L hL n hn
      exact ⟨A, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨fun _ => ⟨0, 0, 0⟩, fun h => absurd h hn⟩
  choose A_seq hA_seq using hseq
  let A_u : (Fin 3 → Fin L) → Sym2 UltraTree.ultraReal := fun x =>
    ⟨mkU (F := fun _ => .real) (U := defaultUltra) (fun n => (A_seq n x).a),
     mkU (F := fun _ => .real) (U := defaultUltra) (fun n => (A_seq n x).b),
     mkU (F := fun _ => .real) (U := defaultUltra) (fun n => (A_seq n x).c)⟩
  have hge2 : ∀ᶠ n in (defaultUltra : Filter ℕ), 2 ≤ n :=
    eventually_defaultUltra_of_forall_ge 2 (fun _ h => h)
  have hEmb : IsSym2OrderEmbedding A_u := by
    intro x y
    constructor
    · intro hxy
      refine ⟨?_, ?_, ?_⟩
      · exact mkU_le_iff.2 (hge2.mono fun n hn => ((hA_seq n hn).1 x y).mp hxy |>.1)
      · exact mkU_le_iff.2 (hge2.mono fun n hn => ((hA_seq n hn).1 x y).mp hxy |>.2.1)
      · exact mkU_le_iff.2 (hge2.mono fun n hn => ((hA_seq n hn).1 x y).mp hxy |>.2.2)
    · rintro ⟨ha, hc, hdisc⟩
      have ha' := mkU_le_iff.1 ha
      have hc' := mkU_le_iff.1 hc
      have hd' := mkU_le_iff.1 hdisc
      obtain ⟨n, hn, h1, h2, h3⟩ := (hge2.and (ha'.and (hc'.and hd'))).exists
      exact ((hA_seq n hn).1 x y).mpr ⟨h1, h2, h3⟩
  have hstrict0 : ∀ x y : Fin 3 → Fin L, x 0 < y 0 → (A_u x).a < (A_u y).a := by
    intro x y h0
    exact mkU_lt_iff.2 (hge2.mono fun n hn => (hA_seq n hn).2.1 x y h0)
  have hlo : ∀ (x x' : Fin 3 → Fin L) (t : ℕ) (ht1 : t + 1 < L) (ht2 : t + 2 < L),
      IsLittleO (axisStep (fun z => (A_u z).a) 0 x t ht1)
        (axisStep (fun z => (A_u z).a) 0 x' (t + 1) ht2) := by
    intro x x' t ht1 ht2
    have hp1 := axisStep_pos_of_strict0 hstrict0 x t ht1
    have hp2 := axisStep_pos_of_strict0 hstrict0 x' (t + 1) ht2
    rw [isLittleO_pos_iff hp1.le hp2]
    intro C hC
    let N₀ : ℕ := max 2 (Nat.ceil C)
    have hgeN : ∀ᶠ n in (defaultUltra : Filter ℕ), N₀ ≤ n :=
      eventually_defaultUltra_of_forall_ge N₀ (fun _ h => h)
    exact mkU_le_iff.2 (hgeN.mono fun n hn => by
      have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
      have hCn : ofReal .real C ≤ ofReal .real (n : ℝ) := by
        rw [ofReal_le_iff]
        exact le_trans (Nat.le_ceil C) (by exact_mod_cast le_trans (le_max_right _ _) hn)
      have hpos_n : 0 ≤ axisStep (fun z => (A_seq n z).a) 0 x t ht1 :=
        (axisStep_pos_of_strict0 (hA_seq n hn2).2.1 x t ht1).le
      have hgrow_n := (hA_seq n hn2).2.2 x x' t ht1 ht2
      exact le_trans (mul_le_mul_of_nonneg_right hCn hpos_n) hgrow_n)
  exact ⟨A_u, hEmb, ⟨hEmb.monotone_a, hstrict0, hlo⟩⟩

/-! ### Part 3: Step 2 — Ratio Separation Lemma for `X_min` on `S₃°` -/

private lemma geom10_pow_le {T : UltraTree} :
    ∀ k : ℕ, (10 : T.carrier) ^ k * (1 / 10 : T.carrier) ^ k = 1 := fun k => by
  rw [← mul_pow]; norm_num

private lemma lex_ratio_pos_sign {T : UltraTree} {M₃ : ℕ} (hM₃ : 5 ≤ M₃)
    (g : (Fin 3 → Fin M₃) → T.carrier) (kX : Fin 3)
    (hstrict : ∀ x y : Fin 3 → Fin M₃, x kX < y kX → g x < g y)
    (hbr :
      (∃ Δ : T.carrier, 0 < Δ ∧ ∀ (x : Fin 3 → Fin M₃) (t : ℕ) (ht : t + 1 < M₃),
        Δ ≤ axisStep g kX x t ht ∧ axisStep g kX x t ht ≤ 6 * Δ) ∨
      (∀ (x x' : Fin 3 → Fin M₃) (t : ℕ) (ht1 : t + 1 < M₃) (ht2 : t + 2 < M₃),
        ofReal T 10 * axisStep g kX x' (t + 1) ht2 ≤ axisStep g kX x t ht1) ∨
      (∀ (x x' : Fin 3 → Fin M₃) (t : ℕ) (ht1 : t + 1 < M₃) (ht2 : t + 2 < M₃),
        ofReal T 10 * axisStep g kX x t ht1 ≤ axisStep g kX x' (t + 1) ht2)) :
    ∃ X₀ : T.carrier, ∀ (w₁ w₂ : Fin 3 → Fin M₃),
      1 ≤ (w₁ kX).1 → (w₁ kX).1 + 2 ≤ (w₂ kX).1 → (w₂ kX).1 ≤ M₃ - 3 →
        0 < |g w₁ - X₀| ∧ 0 < |g w₂ - X₀| ∧
        (ofReal T (1 + 1 / (6 * (M₃ : ℝ))) * |g w₁ - X₀| < |g w₂ - X₀| ∨
         ofReal T (1 + 1 / (6 * (M₃ : ℝ))) * |g w₂ - X₀| < |g w₁ - X₀|) := by
  have h10 : ofReal T (10 : ℝ) = (10 : T.carrier) := by
    simpa using ofReal_natCast T 10
  have hrat_lt : ofReal T (1 + 1 / (6 * (M₃ : ℝ))) < (10 : T.carrier) := by
    have hMge : (5 : ℝ) ≤ (M₃ : ℝ) := by exact_mod_cast hM₃
    have hreal : (1 : ℝ) + 1 / (6 * (M₃ : ℝ)) < 10 := by
      have : 1 / (6 * (M₃ : ℝ)) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith
    have h10' : (10 : T.carrier) = ofReal T 10 := h10.symm
    rw [h10', ofReal_lt_iff]
    exact hreal
  rcases hbr with ⟨Δ, hΔpos, hcomp⟩ | hshrink | hgrow
  · -- Comparable `[1, 6]`: choose `w_* = (0, 0, 0)`
    let wstar : Fin 3 → Fin M₃ := fun _ => ⟨0, by omega⟩
    refine ⟨g wstar, fun w₁ w₂ hw₁ hgap hw₂ => ?_⟩
    have hlt01 : g wstar < g w₁ := hstrict wstar w₁ (Fin.lt_def.mpr (by dsimp [wstar]; omega))
    have hlt12 : g w₁ < g w₂ := hstrict w₁ w₂ (Fin.lt_def.mpr (by omega))
    have hd1 : 0 < g w₁ - g wstar := sub_pos.mpr hlt01
    have hd2 : 0 < g w₂ - g wstar := sub_pos.mpr (lt_trans hlt01 hlt12)
    rw [abs_of_pos hd1, abs_of_pos hd2]
    refine ⟨hd1, hd2, Or.inl ?_⟩
    have hu_lt : g (Function.update w₁ kX ⟨(w₁ kX).1 + 1, by omega⟩) < g w₂ := by
      apply hstrict; rw [Fin.lt_def]; simp; omega
    have hupd_w1 : Function.update w₁ kX ⟨(w₁ kX).1, by omega⟩ = w₁ := by
      exact Function.update_eq_self kX w₁
    have hgap_lb : Δ < g w₂ - g w₁ := by
      have hs := (hcomp w₁ (w₁ kX).1 (by omega)).1
      unfold axisStep at hs
      rw [hupd_w1] at hs
      linarith
    have hv_gt : g w₁ < g (Function.update wstar kX ⟨(w₁ kX).1 + 1, by omega⟩) := by
      apply hstrict; rw [Fin.lt_def]; simp
    have htele := telescope_axis g kX wstar 0 ((w₁ kX).1 + 1) (Nat.zero_le _) (by omega)
    have hupd0 : Function.update wstar kX ⟨0, by omega⟩ = wstar := by
      ext i; by_cases hi : i = kX <;> simp [wstar, hi]
    rw [hupd0] at htele
    have hsum_ub : g w₁ - g wstar < (6 * (M₃ : T.carrier)) * Δ := by
      have h1 : g (Function.update wstar kX ⟨(w₁ kX).1 + 1, by omega⟩) - g wstar ≤
          (((w₁ kX).1 + 1 : ℕ) : T.carrier) * (6 * Δ) := by
        rw [htele]
        calc ∑ j ∈ Finset.Ico 0 ((w₁ kX).1 + 1),
              (if hj : j + 1 < M₃ then axisStep g kX wstar j hj else 0)
            ≤ ∑ _j ∈ Finset.Ico 0 ((w₁ kX).1 + 1), (6 * Δ) := by
              apply Finset.sum_le_sum; intro j hj
              rw [Finset.mem_Ico] at hj
              have hjM : j + 1 < M₃ := by omega
              simp only [hjM, dite_true]
              exact (hcomp wstar j hjM).2
          _ = (((w₁ kX).1 + 1 : ℕ) : T.carrier) * (6 * Δ) := by
              rw [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
      have hleM : (((w₁ kX).1 + 1 : ℕ) : T.carrier) ≤ (M₃ : T.carrier) :=
        Nat.cast_le.mpr (by omega)
      nlinarith only [hv_gt, h1, hleM, hΔpos]
    have hMposT : (0 : T.carrier) < 6 * (M₃ : T.carrier) := by
      have h1 : (0 : ℝ) < 6 * (M₃ : ℝ) := by positivity
      have h2 : (6 * (M₃ : T.carrier)) = ofReal T (6 * (M₃ : ℝ)) := by
        rw [map_mul, ofReal_natCast, map_ofNat]
      rw [h2, ← map_zero (ofReal T), ofReal_lt_iff]
      exact h1
    have hratio : ofReal T (1 + 1 / (6 * (M₃ : ℝ))) = 1 + 1 / (6 * (M₃ : T.carrier)) := by
      rw [map_add, map_one, map_div₀, map_one, map_mul, map_ofNat, ofReal_natCast]
    rw [hratio]
    have hdiv_lt : (1 / (6 * (M₃ : T.carrier))) * (g w₁ - g wstar) < Δ := by
      have hm : (6 * (M₃ : T.carrier)) * ((1 / (6 * (M₃ : T.carrier))) * (g w₁ - g wstar)) <
          (6 * (M₃ : T.carrier)) * Δ := by
        have hid : (6 * (M₃ : T.carrier)) * ((1 / (6 * (M₃ : T.carrier))) * (g w₁ - g wstar)) =
            g w₁ - g wstar := by field_simp [hMposT.ne']
        linarith
      exact lt_of_mul_lt_mul_left hm hMposT.le
    linarith
  · -- Factor-`10` shrinking: choose `w_* = (M₃ - 1, M₃ - 1, M₃ - 1)`
    let wstar : Fin 3 → Fin M₃ := fun _ => ⟨M₃ - 1, by omega⟩
    refine ⟨g wstar, fun w₁ w₂ hw₁ hgap hw₂ => ?_⟩
    have hlt12 : g w₁ < g w₂ := hstrict w₁ w₂ (Fin.lt_def.mpr (by omega))
    have hlt2s : g w₂ < g wstar := hstrict w₂ wstar (Fin.lt_def.mpr (by dsimp [wstar]; omega))
    have hd1 : 0 < g wstar - g w₁ := sub_pos.mpr (lt_trans hlt12 hlt2s)
    have hd2 : 0 < g wstar - g w₂ := sub_pos.mpr hlt2s
    have habs1 : |g w₁ - g wstar| = g wstar - g w₁ := by
      rw [abs_of_neg (by linarith)]; ring
    have habs2 : |g w₂ - g wstar| = g wstar - g w₂ := by
      rw [abs_of_neg (by linarith)]; ring
    rw [habs1, habs2]
    refine ⟨hd1, hd2, Or.inr ?_⟩
    have hstep_lt : axisStep g kX w₁ (w₁ kX).1 (by omega) < g w₂ - g w₁ := by
      unfold axisStep
      have hupd : Function.update w₁ kX ⟨(w₁ kX).1, by omega⟩ = w₁ :=
        Function.update_eq_self kX w₁
      rw [hupd]
      have := hstrict (Function.update w₁ kX ⟨(w₁ kX).1 + 1, by omega⟩) w₂
        (Fin.lt_def.mpr (by simp; omega))
      linarith
    have hv_lt : g (Function.update wstar kX ⟨(w₂ kX).1 - 1, by omega⟩) < g w₂ := by
      apply hstrict; rw [Fin.lt_def]; simp; omega
    have htele := telescope_axis g kX wstar ((w₂ kX).1 - 1) (M₃ - 1) (by omega) (by omega)
    have hupd_top : Function.update wstar kX ⟨M₃ - 1, by omega⟩ = wstar := by
      ext i; by_cases hi : i = kX <;> simp [wstar, hi]
    rw [hupd_top] at htele
    have hpow_step : ∀ (k : ℕ) (hk : 1 ≤ k) (hM' : (w₁ kX).1 + k + 1 < M₃),
        (10 : T.carrier) ^ k * axisStep g kX wstar ((w₁ kX).1 + k) hM' ≤
          axisStep g kX w₁ (w₁ kX).1 (by omega) := by
      intro k hk hM'
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0
          have hsh := hshrink w₁ wstar (w₁ kX).1 (by omega) hM'
          rw [h10] at hsh
          simpa using hsh
        · have hk1 : 1 ≤ k := by omega
          have hsh := hshrink wstar wstar ((w₁ kX).1 + k) (by omega) (by omega)
          rw [h10] at hsh
          have hih := ih hk1 (by omega)
          have h10nn : (0 : T.carrier) ≤ (10 : T.carrier) ^ k := by positivity
          have hmul := mul_le_mul_of_nonneg_left hsh h10nn
          have hpow_eq : (10 : T.carrier) ^ (k + 1) = (10 : T.carrier) ^ k * 10 := by ring
          rw [hpow_eq, mul_assoc]
          exact le_trans hmul hih
    have hsum_tail : ∀ (m : ℕ) (hm : (w₁ kX).1 + 1 + m ≤ M₃ - 1),
        9 * (∑ j ∈ Finset.Ico ((w₁ kX).1 + 1) ((w₁ kX).1 + 1 + m),
          if hj : j + 1 < M₃ then axisStep g kX wstar j hj else 0) ≤
          (1 - (1 / 10 : T.carrier) ^ m) * axisStep g kX w₁ (w₁ kX).1 (by omega) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show (w₁ kX).1 + 1 + (m + 1) = ((w₁ kX).1 + 1 + m) + 1 by omega]
        rw [Finset.sum_Ico_succ_top (by omega)]
        have hih := ih (by omega)
        have hjM : ((w₁ kX).1 + 1 + m) + 1 < M₃ := by omega
        simp only [hjM, dite_true]
        have hstep_m := hpow_step (m + 1) (by omega) (by omega)
        have hidx : (w₁ kX).1 + (m + 1) = (w₁ kX).1 + 1 + m := by omega
        have hstep_m' : (10 : T.carrier) ^ (m + 1) * axisStep g kX wstar ((w₁ kX).1 + 1 + m) hjM ≤
            axisStep g kX w₁ (w₁ kX).1 (by omega) := by
          simpa only [hidx] using hstep_m
        have hinv : axisStep g kX wstar ((w₁ kX).1 + 1 + m) hjM ≤
            (1 / 10 : T.carrier) ^ (m + 1) * axisStep g kX w₁ (w₁ kX).1 (by omega) := by
          have h10p : (0 : T.carrier) < (10 : T.carrier) ^ (m + 1) := by positivity
          apply le_of_mul_le_mul_left _ h10p
          have hid : (10 : T.carrier) ^ (m + 1) *
              ((1 / 10 : T.carrier) ^ (m + 1) * axisStep g kX w₁ (w₁ kX).1 (by omega)) =
              axisStep g kX w₁ (w₁ kX).1 (by omega) := by
            rw [← mul_assoc, geom10_pow_le, one_mul]
          linarith
        have hgeom : (1 - (1 / 10 : T.carrier) ^ m) * axisStep g kX w₁ (w₁ kX).1 (by omega) +
            9 * ((1 / 10 : T.carrier) ^ (m + 1) * axisStep g kX w₁ (w₁ kX).1 (by omega)) =
            (1 - (1 / 10 : T.carrier) ^ (m + 1)) * axisStep g kX w₁ (w₁ kX).1 (by omega) := by ring
        linarith only [hih, hinv, hgeom]
    have hsub_le : ∑ j ∈ Finset.Ico ((w₂ kX).1 - 1) (M₃ - 1),
          (if hj : j + 1 < M₃ then axisStep g kX wstar j hj else 0) ≤
        ∑ j ∈ Finset.Ico ((w₁ kX).1 + 1) (M₃ - 1),
          (if hj : j + 1 < M₃ then axisStep g kX wstar j hj else 0) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro j hj _
        rw [Finset.mem_Ico] at hj
        have hjM : j + 1 < M₃ := by omega
        simp only [hjM, dite_true]
        unfold axisStep
        exact sub_nonneg.mpr (hstrict _ _ (Fin.lt_def.mpr (by simp))).le
    set m := (M₃ - 1) - ((w₁ kX).1 + 1)
    have hm_eq : (w₁ kX).1 + 1 + m = M₃ - 1 := by omega
    have htail := hsum_tail m (by omega)
    rw [hm_eq] at htail
    have hstep_pos : 0 < axisStep g kX w₁ (w₁ kX).1 (by omega) := by
      unfold axisStep; exact sub_pos.mpr (hstrict _ _ (Fin.lt_def.mpr (by simp)))
    have hpow_nn : (0 : T.carrier) ≤ (1 / 10 : T.carrier) ^ m := by positivity
    have h9 : 9 * (g wstar - g w₂) < axisStep g kX w₁ (w₁ kX).1 (by omega) := by
      nlinarith only [hv_lt, htele, hsub_le, htail, hstep_pos, hpow_nn]
    have h10_lt : 10 * (g wstar - g w₂) < g wstar - g w₁ := by linarith only [h9, hstep_lt]
    nlinarith only [hrat_lt, h10_lt, hd2]
  · -- Factor-`10` growing: choose `w_* = (0, 0, 0)`
    let wstar : Fin 3 → Fin M₃ := fun _ => ⟨0, by omega⟩
    refine ⟨g wstar, fun w₁ w₂ hw₁ hgap hw₂ => ?_⟩
    have hlt01 : g wstar < g w₁ := hstrict wstar w₁ (Fin.lt_def.mpr (by dsimp [wstar]; omega))
    have hlt12 : g w₁ < g w₂ := hstrict w₁ w₂ (Fin.lt_def.mpr (by omega))
    have hd1 : 0 < g w₁ - g wstar := sub_pos.mpr hlt01
    have hd2 : 0 < g w₂ - g wstar := sub_pos.mpr (lt_trans hlt01 hlt12)
    rw [abs_of_pos hd1, abs_of_pos hd2]
    refine ⟨hd1, hd2, Or.inl ?_⟩
    have hstep_lt : axisStep g kX w₂ ((w₂ kX).1 - 1) (by omega) < g w₂ - g w₁ := by
      unfold axisStep
      have hupd2 : Function.update w₂ kX ⟨(w₂ kX).1 - 1 + 1, by omega⟩ = w₂ := by
        have hfin : (⟨(w₂ kX).1 - 1 + 1, by omega⟩ : Fin M₃) = w₂ kX := by
          apply Fin.ext; dsimp; omega
        rw [hfin, Function.update_eq_self]
      rw [hupd2]
      have := hstrict w₁ (Function.update w₂ kX ⟨(w₂ kX).1 - 1, by omega⟩)
        (Fin.lt_def.mpr (by simp; omega))
      linarith
    have hv_gt : g w₁ < g (Function.update wstar kX ⟨(w₁ kX).1 + 1, by omega⟩) := by
      apply hstrict; rw [Fin.lt_def]; simp
    have htele := telescope_axis g kX wstar 0 ((w₁ kX).1 + 1) (Nat.zero_le _) (by omega)
    have hupd0 : Function.update wstar kX ⟨0, by omega⟩ = wstar := by
      ext i; by_cases hi : i = kX <;> simp [wstar, hi]
    rw [hupd0] at htele
    set topIdx : ℕ := (w₂ kX).1 - 1
    have hpow_step : ∀ (k : ℕ) (hk : 1 ≤ k) (hkle : k ≤ topIdx),
        (10 : T.carrier) ^ k * axisStep g kX wstar (topIdx - k) (by omega) ≤
          axisStep g kX w₂ topIdx (by omega) := by
      intro k hk hkle
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0
          have hgr := hgrow wstar w₂ (topIdx - 1) (by omega) (by omega)
          rw [h10] at hgr
          have hidx : topIdx - 1 + 1 = topIdx := by omega
          simpa [hidx] using hgr
        · have hk1 : 1 ≤ k := by omega
          have hgr := hgrow wstar wstar (topIdx - (k + 1)) (by omega) (by omega)
          rw [h10] at hgr
          have hih := ih hk1 (by omega)
          have h10nn : (0 : T.carrier) ≤ (10 : T.carrier) ^ k := by positivity
          have hmul := mul_le_mul_of_nonneg_left hgr h10nn
          have hpow_eq : (10 : T.carrier) ^ (k + 1) = (10 : T.carrier) ^ k * 10 := by ring
          have hidx : topIdx - (k + 1) + 1 = topIdx - k := by omega
          rw [hpow_eq, mul_assoc]
          exact le_trans (by simpa only [hidx] using hmul) hih
    have hsum_head : ∀ (m : ℕ) (hm : m ≤ topIdx),
        9 * (∑ j ∈ Finset.Ico (topIdx - m) topIdx,
          if hj : j + 1 < M₃ then axisStep g kX wstar j hj else 0) ≤
          (1 - (1 / 10 : T.carrier) ^ m) * axisStep g kX w₂ topIdx (by omega) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hih := ih (by omega)
        have hsplit : Finset.Ico (topIdx - (m + 1)) topIdx =
            insert (topIdx - (m + 1)) (Finset.Ico (topIdx - m) topIdx) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnotmem : topIdx - (m + 1) ∉ Finset.Ico (topIdx - m) topIdx := by
          simp only [Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert hnotmem]
        have hjM : topIdx - (m + 1) + 1 < M₃ := by omega
        simp only [hjM, dite_true]
        have hstep_m := hpow_step (m + 1) (by omega) hm
        have hinv : axisStep g kX wstar (topIdx - (m + 1)) hjM ≤
            (1 / 10 : T.carrier) ^ (m + 1) * axisStep g kX w₂ topIdx (by omega) := by
          have h10p : (0 : T.carrier) < (10 : T.carrier) ^ (m + 1) := by positivity
          apply le_of_mul_le_mul_left _ h10p
          have hid : (10 : T.carrier) ^ (m + 1) *
              ((1 / 10 : T.carrier) ^ (m + 1) * axisStep g kX w₂ topIdx (by omega)) =
              axisStep g kX w₂ topIdx (by omega) := by
            rw [← mul_assoc, geom10_pow_le, one_mul]
          linarith
        have hgeom : (1 - (1 / 10 : T.carrier) ^ m) * axisStep g kX w₂ topIdx (by omega) +
            9 * ((1 / 10 : T.carrier) ^ (m + 1) * axisStep g kX w₂ topIdx (by omega)) =
            (1 - (1 / 10 : T.carrier) ^ (m + 1)) * axisStep g kX w₂ topIdx (by omega) := by ring
        linarith only [hih, hinv, hgeom]
    have hsub_le : ∑ j ∈ Finset.Ico 0 ((w₁ kX).1 + 1),
          (if hj : j + 1 < M₃ then axisStep g kX wstar j hj else 0) ≤
        ∑ j ∈ Finset.Ico 0 topIdx,
          (if hj : j + 1 < M₃ then axisStep g kX wstar j hj else 0) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro j hj _
        rw [Finset.mem_Ico] at hj
        have hjM : j + 1 < M₃ := by omega
        simp only [hjM, dite_true]
        unfold axisStep
        exact sub_nonneg.mpr (hstrict _ _ (Fin.lt_def.mpr (by simp))).le
    have hhead := hsum_head topIdx (le_refl _)
    simp only [Nat.sub_self] at hhead
    have hstep_pos : 0 < axisStep g kX w₂ topIdx (by omega) := by
      unfold axisStep; exact sub_pos.mpr (hstrict _ _ (Fin.lt_def.mpr (by simp)))
    have hpow_nn : (0 : T.carrier) ≤ (1 / 10 : T.carrier) ^ topIdx := by positivity
    have h9 : 9 * (g w₁ - g wstar) < axisStep g kX w₂ topIdx (by omega) := by
      nlinarith only [hv_gt, htele, hsub_le, hhead, hstep_pos, hpow_nn]
    have h10_lt : 10 * (g w₁ - g wstar) < g w₂ - g wstar := by linarith only [h9, hstep_lt]
    nlinarith only [hrat_lt, h10_lt, hd1]

/-- Full Step 2 ratio lemma for an arbitrary `g` returned by `lem_2_6_lex_ramsey_ultra`
with `C' = 10`. -/
private lemma lex_ratio_general {T : UltraTree} {M₃ : ℕ} (hM₃ : 5 ≤ M₃)
    (g : (Fin 3 → Fin M₃) → T.carrier) (active : List (Fin 3)) (σ : Fin 3 → T.carrier)
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1)
    (hdep : ∀ x y : Fin 3 → Fin M₃, (∀ k ∈ active, x k = y k) → g x = g y)
    (hlex : ∀ x y : Fin 3 → Fin M₃, ∀ p : Fin 3, p ∈ active →
      (∀ q ∈ active.takeWhile (· ≠ p), x q = y q) →
      ((σ p = 1 ∧ x p < y p) ∨ (σ p = -1 ∧ y p < x p)) → g x < g y)
    (hstep : ∀ k₁ rest, active = k₁ :: rest →
      let step (x : Fin 3 → Fin M₃) (t : Fin M₃) (ht : t.1 + 1 < M₃) : T.carrier :=
        σ k₁ * (g (Function.update x k₁ ⟨t.1 + 1, ht⟩) - g (Function.update x k₁ t))
      (∀ x t ht, 0 < step x t ht) ∧
      ((∃ Δ : T.carrier, 0 < Δ ∧ ∀ x t ht, Δ ≤ step x t ht ∧ step x t ht ≤ 6 * Δ) ∨
       (∀ x x' t (ht1 : t.1 + 1 < M₃) (ht2 : t.1 + 2 < M₃),
         ofReal T 10 * step x' ⟨t.1 + 1, ht1⟩ ht2 ≤ step x t ht1) ∨
       (∀ x x' t (ht1 : t.1 + 1 < M₃) (ht2 : t.1 + 2 < M₃),
         ofReal T 10 * step x t ht1 ≤ step x' ⟨t.1 + 1, ht1⟩ ht2))) :
    ∃ X₀ : T.carrier,
      (∀ w : Fin 3 → Fin M₃, g w = X₀) ∨
      (∃ kX : Fin 3, ∀ (w₁ w₂ : Fin 3 → Fin M₃),
        1 ≤ (w₁ kX).1 → (w₁ kX).1 + 2 ≤ (w₂ kX).1 → (w₂ kX).1 ≤ M₃ - 3 →
          0 < |g w₁ - X₀| ∧ 0 < |g w₂ - X₀| ∧
          (ofReal T (1 + 1 / (6 * (M₃ : ℝ))) * |g w₁ - X₀| < |g w₂ - X₀| ∨
           ofReal T (1 + 1 / (6 * (M₃ : ℝ))) * |g w₂ - X₀| < |g w₁ - X₀|)) := by
  cases active with
  | nil =>
    let z0 : Fin 3 → Fin M₃ := fun _ => ⟨0, by omega⟩
    exact ⟨g z0, Or.inl (fun w => hdep w z0 (by simp))⟩
  | cons kX rest =>
    obtain ⟨_, hbr⟩ := hstep kX rest rfl
    rcases hσ kX with hpos | hneg
    · have hstrict : ∀ x y : Fin 3 → Fin M₃, x kX < y kX → g x < g y := fun x y hlt =>
        hlex x y kX (List.mem_cons_self) (by simp) (Or.inl ⟨hpos, hlt⟩)
      have hbr' :
          (∃ Δ : T.carrier, 0 < Δ ∧ ∀ (x : Fin 3 → Fin M₃) (t : ℕ) (ht : t + 1 < M₃),
            Δ ≤ axisStep g kX x t ht ∧ axisStep g kX x t ht ≤ 6 * Δ) ∨
          (∀ (x x' : Fin 3 → Fin M₃) (t : ℕ) (ht1 : t + 1 < M₃) (ht2 : t + 2 < M₃),
            ofReal T 10 * axisStep g kX x' (t + 1) ht2 ≤ axisStep g kX x t ht1) ∨
          (∀ (x x' : Fin 3 → Fin M₃) (t : ℕ) (ht1 : t + 1 < M₃) (ht2 : t + 2 < M₃),
            ofReal T 10 * axisStep g kX x t ht1 ≤ axisStep g kX x' (t + 1) ht2) := by
        rcases hbr with ⟨Δ, hΔ, hc⟩ | hsh | hgr
        · left; refine ⟨Δ, hΔ, fun x t ht => ?_⟩
          simpa [axisStep, hpos] using hc x ⟨t, by omega⟩ ht
        · right; left; intro x x' t ht1 ht2
          simpa [axisStep, hpos] using hsh x x' ⟨t, by omega⟩ ht1 ht2
        · right; right; intro x x' t ht1 ht2
          simpa [axisStep, hpos] using hgr x x' ⟨t, by omega⟩ ht1 ht2
      obtain ⟨X₀, hX₀⟩ := lex_ratio_pos_sign hM₃ g kX hstrict hbr'
      exact ⟨X₀, Or.inr ⟨kX, hX₀⟩⟩
    · let ng : (Fin 3 → Fin M₃) → T.carrier := fun x => -g x
      have hstrict : ∀ x y : Fin 3 → Fin M₃, x kX < y kX → ng x < ng y := fun x y hlt => by
        have := hlex y x kX (List.mem_cons_self) (by simp) (Or.inr ⟨hneg, hlt⟩)
        simp only [ng]; linarith
      have hst_eq : ∀ (x : Fin 3 → Fin M₃) (t : ℕ) (ht : t + 1 < M₃),
          σ kX * (g (Function.update x kX ⟨t + 1, ht⟩) - g (Function.update x kX ⟨t, by omega⟩)) =
          axisStep ng kX x t ht := fun x t ht => by
        simp only [axisStep, ng, hneg]; ring
      have hbr' :
          (∃ Δ : T.carrier, 0 < Δ ∧ ∀ (x : Fin 3 → Fin M₃) (t : ℕ) (ht : t + 1 < M₃),
            Δ ≤ axisStep ng kX x t ht ∧ axisStep ng kX x t ht ≤ 6 * Δ) ∨
          (∀ (x x' : Fin 3 → Fin M₃) (t : ℕ) (ht1 : t + 1 < M₃) (ht2 : t + 2 < M₃),
            ofReal T 10 * axisStep ng kX x' (t + 1) ht2 ≤ axisStep ng kX x t ht1) ∨
          (∀ (x x' : Fin 3 → Fin M₃) (t : ℕ) (ht1 : t + 1 < M₃) (ht2 : t + 2 < M₃),
            ofReal T 10 * axisStep ng kX x t ht1 ≤ axisStep ng kX x' (t + 1) ht2) := by
        rcases hbr with ⟨Δ, hΔ, hc⟩ | hsh | hgr
        · left; refine ⟨Δ, hΔ, fun x t ht => ?_⟩
          rw [← hst_eq x t ht]; exact hc x ⟨t, by omega⟩ ht
        · right; left; intro x x' t ht1 ht2
          rw [← hst_eq x' (t + 1) ht2, ← hst_eq x t ht1]
          exact hsh x x' ⟨t, by omega⟩ ht1 ht2
        · right; right; intro x x' t ht1 ht2
          rw [← hst_eq x' (t + 1) ht2, ← hst_eq x t ht1]
          exact hgr x x' ⟨t, by omega⟩ ht1 ht2
      obtain ⟨Y₀, hY₀⟩ := lex_ratio_pos_sign hM₃ ng kX hstrict hbr'
      refine ⟨-Y₀, Or.inr ⟨kX, fun w₁ w₂ h1 h2 h3 => ?_⟩⟩
      have hres := hY₀ w₁ w₂ h1 h2 h3
      have heq1 : |g w₁ - -Y₀| = |ng w₁ - Y₀| := by
        have : g w₁ - -Y₀ = -(ng w₁ - Y₀) := by simp [ng]; ring
        rw [this, abs_neg]
      have heq2 : |g w₂ - -Y₀| = |ng w₂ - Y₀| := by
        have : g w₂ - -Y₀ = -(ng w₂ - Y₀) := by simp [ng]; ring
        rw [this, abs_neg]
      simpa only [heq1, heq2] using hres

/-! ### Part 4: Step 3 — Case I Refutation on `S₄ ≅ [605]^3` -/

private lemma cauchy3_sq_le {T : UltraTree} (x y z : T.carrier) :
    (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

private lemma witness_pin_bounds {T : UltraTree} {a₁ b₁ c₁ a_p c_p X : T.carrier}
    (ha₁ : 0 < a₁) (hc₁ : 0 < c₁) (hdisc : b₁ ^ 2 ≤ a₁ * c₁)
    (hap : a_p ≤ (1 / 1000 : T.carrier) * a₁)
    (hcp : c_p ≤ (1 / 1000 : T.carrier) * c₁)
    (hless : a₁ * X ^ 2 + 2 * b₁ * X + c₁ < 2 * (a_p * X ^ 2 + c_p)) :
    (1 / 3 : T.carrier) * c₁ < a₁ * X ^ 2 ∧ a₁ * X ^ 2 < 3 * c₁ := by
  set U : T.carrier := a₁ * X ^ 2
  set V : T.carrier := c₁
  have hU : 0 ≤ U := by positivity
  have hV : 0 < V := hc₁
  have h2ap : 2 * (a_p * X ^ 2 + c_p) ≤ (2 / 1000 : T.carrier) * (U + V) := by
    have hX2 : 0 ≤ X ^ 2 := sq_nonneg X
    nlinarith
  have hbound : (998 / 1000 : T.carrier) * (U + V) < -2 * b₁ * X := by linarith
  have hlhs_nn : 0 ≤ (998 / 1000 : T.carrier) * (U + V) := by positivity
  have hsq : ((998 / 1000 : T.carrier) * (U + V)) ^ 2 < (-2 * b₁ * X) ^ 2 := by nlinarith
  have hrhs : (-2 * b₁ * X) ^ 2 ≤ 4 * U * V := by
    have hX2 : 0 ≤ X ^ 2 := sq_nonneg X
    have h1 : (-2 * b₁ * X) ^ 2 = 4 * b₁ ^ 2 * X ^ 2 := by ring
    rw [h1]
    calc 4 * b₁ ^ 2 * X ^ 2
        ≤ 4 * (a₁ * c₁) * X ^ 2 := by nlinarith
      _ = 4 * U * V := by simp [U, V]; ring
  have hquad : (996 / 1000 : T.carrier) * (U + V) ^ 2 < 4 * U * V := by
    have hcoeff : (996 / 1000 : T.carrier) < (998 / 1000 : T.carrier) ^ 2 := by norm_num
    have hUV2 : 0 < (U + V) ^ 2 := by positivity
    nlinarith
  have hprod : (3 * U - V) * (U - 3 * V) < 0 := by
    nlinarith [sq_nonneg U, sq_nonneg V, mul_nonneg hU hV.le]
  constructor
  · by_contra hle; push Not at hle
    have h1 : 3 * U - V ≤ 0 := by linarith
    have h2 : U - 3 * V ≤ 0 := by linarith
    nlinarith
  · by_contra hge; push Not at hge
    have h1 : 0 ≤ 3 * U - V := by linarith
    have h2 : 0 ≤ U - 3 * V := by linarith
    nlinarith

/-- Subcase I.1: `k_c = 1`, `c̃` comparable `[1, 6]` or factor-`100` growing. -/
private lemma refute_I1 {T : UltraTree}
    (A : (Fin 3 → Fin 605) → Sym2 T) (hA : IsSym2OrderEmbedding A)
    (ha : IsInfGrowingA (fun x => (A x).a))
    (hc_strict : ∀ x y : Fin 3 → Fin 605, x 1 < y 1 → (A x).c < (A y).c)
    (hc_br :
      (∃ Δ : T.carrier, 0 < Δ ∧ ∀ (x : Fin 3 → Fin 605) (t : ℕ) (ht : t + 1 < 605),
        Δ ≤ axisStep (fun z => (A z).c) 1 x t ht ∧
        axisStep (fun z => (A z).c) 1 x t ht ≤ 6 * Δ) ∨
      (∀ (x x' : Fin 3 → Fin 605) (t : ℕ) (ht1 : t + 1 < 605) (ht2 : t + 2 < 605),
        ofReal T 100 * axisStep (fun z => (A z).c) 1 x t ht1 ≤
          axisStep (fun z => (A z).c) 1 x' (t + 1) ht2)) :
    False := by
  let m : Fin 3 → Fin 605 := ![0, 0, 0]
  let p : Fin 3 → Fin 605 := ![0, 0, 1]
  let u : Fin 3 → Fin 605 := ![2, 0, 0]
  let v : Fin 3 → Fin 605 := ![0, 601, 0]
  let s : Fin 3 → Fin 605 := ![2, 601, 0]
  have hmu : m ≤ u := by intro i; fin_cases i <;> decide
  have hmv : m ≤ v := by intro i; fin_cases i <;> decide
  have hmp : m ≤ p := by intro i; fin_cases i <;> decide
  have hus : u ≤ s := by intro i; fin_cases i <;> decide
  have hvs : v ≤ s := by intro i; fin_cases i <;> decide
  have hnotps : ¬ p ≤ s := by intro h; have h2 := h 2; simp [p, s] at h2
  have he_u := (hA m u).mp hmu
  have he_v := (hA m v).mp hmv
  have he_p := (hA m p).mp hmp
  set A₀ : T.carrier := (A u).a - (A m).a
  set C₀ : T.carrier := (A v).c - (A m).c
  set a_v : T.carrier := (A v).a - (A m).a
  set a_p : T.carrier := (A p).a - (A m).a
  set c_u : T.carrier := (A u).c - (A m).c
  set c_p : T.carrier := (A p).c - (A m).c
  have hA₀ : 0 < A₀ := sub_pos.mpr (ha.strict0 m u (by decide))
  have hC₀ : 0 < C₀ := sub_pos.mpr (hc_strict m v (by decide))
  have hav_lo : IsLittleO a_v A₀ := ha.edge_littleO hmv hmu (by decide) (Or.inl (by decide))
  have hap_lo : IsLittleO a_p A₀ := ha.edge_littleO hmp hmu (by decide) (Or.inl (by decide))
  have h100 : ofReal T 100 = (100 : T.carrier) := by simpa using ofReal_natCast T 100
  have hav_le : a_v ≤ (1 / 100 : T.carrier) * A₀ := by
    have h := (isLittleO_pos_iff (sub_nonneg.mpr he_v.1) hA₀).mp hav_lo 100 (by norm_num)
    rw [h100] at h; linarith
  have hap_le : a_p ≤ (1 / 100 : T.carrier) * A₀ := by
    have h := (isLittleO_pos_iff (sub_nonneg.mpr he_p.1) hA₀).mp hap_lo 100 (by norm_num)
    rw [h100] at h; linarith
  have hupd0 : Function.update m 1 ⟨0, by decide⟩ = m := by ext i; fin_cases i <;> rfl
  have hstep0_gt_u : c_u < axisStep (fun z => (A z).c) 1 m 0 (by decide) := by
    unfold axisStep; rw [hupd0]
    have hlt : (A u).c < (A (Function.update m 1 ⟨1, by decide⟩)).c := hc_strict u _ (by decide)
    linarith
  have hstep0_gt_p : c_p < axisStep (fun z => (A z).c) 1 m 0 (by decide) := by
    unfold axisStep; rw [hupd0]
    have hlt : (A p).c < (A (Function.update m 1 ⟨1, by decide⟩)).c := hc_strict p _ (by decide)
    linarith
  have hstep0_le : 100 * axisStep (fun z => (A z).c) 1 m 0 (by decide) ≤ C₀ := by
    have htele := telescope_axis (fun z => (A z).c) 1 m 0 601 (Nat.zero_le _) (by decide)
    have hupd601 : Function.update m 1 ⟨601, by decide⟩ = v := by ext i; fin_cases i <;> rfl
    rw [hupd0, hupd601] at htele
    rcases hc_br with ⟨Δ, hΔ, hcomp⟩ | hgrow
    · have hs0 : axisStep (fun z => (A z).c) 1 m 0 (by decide) ≤ 6 * Δ :=
        (hcomp m 0 (by decide)).2
      have hC_lb : (601 : T.carrier) * Δ ≤ C₀ := by
        change (601 : T.carrier) * Δ ≤ (A v).c - (A m).c
        rw [htele]
        calc (601 : T.carrier) * Δ
            = ∑ _j ∈ Finset.Ico 0 601, Δ := by
              rw [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]; norm_num
          _ ≤ ∑ j ∈ Finset.Ico 0 601,
              (if hj : j + 1 < 605 then axisStep (fun z => (A z).c) 1 m j hj else 0) := by
              apply Finset.sum_le_sum; intro j hj
              rw [Finset.mem_Ico] at hj
              have hjM : j + 1 < 605 := by omega
              simp only [hjM, dite_true]
              exact (hcomp m j hjM).1
      linarith only [hs0, hC_lb, hΔ]
    · have h1 : 100 * axisStep (fun z => (A z).c) 1 m 0 (by decide) ≤
          axisStep (fun z => (A z).c) 1 m 1 (by decide) := by
        simpa [h100] using hgrow m m 0 (by decide) (by decide)
      have h2 : axisStep (fun z => (A z).c) 1 m 1 (by decide) ≤ C₀ := by
        unfold axisStep
        have hle1 : m ≤ Function.update m 1 ⟨1, by decide⟩ := by intro i; fin_cases i <;> decide
        have hle2 : Function.update m 1 ⟨2, by decide⟩ ≤ v := by intro i; fin_cases i <;> decide
        have hm1 := hA.monotone_c hle1
        have hm2 := hA.monotone_c hle2
        linarith
      linarith
  have hcu_le : c_u ≤ (1 / 100 : T.carrier) * C₀ := by linarith
  have hcp_le : c_p ≤ (1 / 100 : T.carrier) * C₀ := by linarith
  apply hnotps
  apply (hA p s).mpr
  rw [Sym2.le_iff_eval_le]
  intro X
  have hsu : (A u).eval X ≤ (A s).eval X := (Sym2.le_iff_eval_le _ _).mp ((hA u s).mp hus) X
  have hsv : (A v).eval X ≤ (A s).eval X := (Sym2.le_iff_eval_le _ _).mp ((hA v s).mp hvs) X
  let AQ : T.carrier := (1 / 2) * A₀ + (1 / 2) * a_v - a_p
  let BQ : T.carrier := (1 / 2) * ((A u).b - (A m).b) + (1 / 2) * ((A v).b - (A m).b) -
      ((A p).b - (A m).b)
  let CQ : T.carrier := (1 / 2) * c_u + (1 / 2) * C₀ - c_p
  have hAQ : (49 / 100 : T.carrier) * A₀ ≤ AQ := by
    have := sub_nonneg.mpr he_v.1; simp only [AQ]; linarith
  have hCQ : (49 / 100 : T.carrier) * C₀ ≤ CQ := by
    have := sub_nonneg.mpr he_u.2.1; simp only [CQ]; linarith
  have hBQ_sq : BQ ^ 2 ≤ AQ * CQ := by
    have hcs := cauchy3_sq_le ((1 / 2) * ((A u).b - (A m).b))
      ((1 / 2) * ((A v).b - (A m).b)) (-((A p).b - (A m).b))
    have hBQeq : BQ = (1 / 2) * ((A u).b - (A m).b) + (1 / 2) * ((A v).b - (A m).b) +
        (-((A p).b - (A m).b)) := by simp [BQ]; ring
    rw [hBQeq]
    have hbu : ((A u).b - (A m).b) ^ 2 ≤ A₀ * c_u := he_u.2.2
    have hbv : ((A v).b - (A m).b) ^ 2 ≤ a_v * C₀ := he_v.2.2
    have hbp : ((A p).b - (A m).b) ^ 2 ≤ a_p * c_p := he_p.2.2
    have hbu' : ((1 / 2) * ((A u).b - (A m).b)) ^ 2 ≤ (1 / 400 : T.carrier) * (A₀ * C₀) := by
      have : ((1 / 2) * ((A u).b - (A m).b)) ^ 2 = (1 / 4) * ((A u).b - (A m).b) ^ 2 := by ring
      rw [this]; nlinarith only [hbu, hcu_le, hA₀]
    have hbv' : ((1 / 2) * ((A v).b - (A m).b)) ^ 2 ≤ (1 / 400 : T.carrier) * (A₀ * C₀) := by
      have : ((1 / 2) * ((A v).b - (A m).b)) ^ 2 = (1 / 4) * ((A v).b - (A m).b) ^ 2 := by ring
      rw [this]; nlinarith only [hbv, hav_le, hC₀]
    have hbp' : (-((A p).b - (A m).b)) ^ 2 ≤ (1 / 10000 : T.carrier) * (A₀ * C₀) := by
      have h1 : (-((A p).b - (A m).b)) ^ 2 = ((A p).b - (A m).b) ^ 2 := by ring
      rw [h1]
      have hap_nn : 0 ≤ a_p := sub_nonneg.mpr he_p.1
      have hcp_nn : 0 ≤ c_p := sub_nonneg.mpr he_p.2.1
      nlinarith only [hbp, hap_le, hcp_le, hap_nn, hcp_nn, hA₀, hC₀]
    have hAQCQ : (49 / 100 : T.carrier) * A₀ * ((49 / 100 : T.carrier) * C₀) ≤ AQ * CQ := by
      nlinarith only [hAQ, hCQ, hA₀, hC₀]
    nlinarith only [hcs, hbu', hbv', hbp', hAQCQ, hA₀, hC₀]
  have hQ_nn : 0 ≤ AQ * X ^ 2 + 2 * BQ * X + CQ := by
    have hAQ_pos : 0 < AQ := by linarith only [hAQ, hA₀]
    have hid : AQ * (AQ * X ^ 2 + 2 * BQ * X + CQ) = (AQ * X + BQ) ^ 2 + (AQ * CQ - BQ ^ 2) := by
      ring
    apply nonneg_of_mul_nonneg_right _ hAQ_pos
    rw [hid]
    linarith only [hBQ_sq, sq_nonneg (AQ * X + BQ)]
  have hcomb : AQ * X ^ 2 + 2 * BQ * X + CQ =
      (1 / 2) * ((A u).eval X - (A m).eval X) + (1 / 2) * ((A v).eval X - (A m).eval X) -
      ((A p).eval X - (A m).eval X) := by
    simp only [AQ, BQ, CQ, A₀, C₀, a_v, a_p, c_u, c_p, Sym2.eval]; ring
  linarith

/-- Shared 4-point bridge closure for Subcases I.2 and I.3. -/
private lemma bridge_contradiction {T : UltraTree}
    (A : (Fin 3 → Fin 605) → Sym2 T) (hA : IsSym2OrderEmbedding A)
    {p u q s : Fin 3 → Fin 605}
    (hpu : p ≤ u) (hqu : q ≤ u) (hqs : q ≤ s) (hnotps : ¬ p ≤ s)
    (hA₀ : 0 < (A s).a - (A q).a) (hC₀ : 0 < (A u).c - (A p).c)
    (ha_up : (A u).a - (A p).a ≤ (1 / 100 : T.carrier) * ((A s).a - (A q).a))
    (ha_uq : (A u).a - (A q).a ≤ (1 / 100 : T.carrier) * ((A s).a - (A q).a))
    (hc_uq : (A u).c - (A q).c ≤ (1 / 100 : T.carrier) * ((A u).c - (A p).c))
    (hc_sq : (A s).c - (A q).c ≤ (2 / 100 : T.carrier) * ((A u).c - (A p).c)) :
    False := by
  have he_sq := (hA q s).mp hqs
  have he_up := (hA p u).mp hpu
  have he_uq := (hA q u).mp hqu
  set A₀ : T.carrier := (A s).a - (A q).a
  set C₀ : T.carrier := (A u).c - (A p).c
  apply hnotps
  apply (hA p s).mpr
  rw [Sym2.le_iff_eval_le]
  intro X
  let AQ : T.carrier := A₀ + ((A u).a - (A p).a) - ((A u).a - (A q).a)
  let BQ : T.carrier := ((A s).b - (A q).b) + ((A u).b - (A p).b) - ((A u).b - (A q).b)
  let CQ : T.carrier := ((A s).c - (A q).c) + C₀ - ((A u).c - (A q).c)
  have hAQ : (99 / 100 : T.carrier) * A₀ ≤ AQ := by
    have := sub_nonneg.mpr he_up.1; simp only [AQ]; linarith
  have hCQ : (99 / 100 : T.carrier) * C₀ ≤ CQ := by
    have := sub_nonneg.mpr he_sq.2.1; simp only [CQ]; linarith
  have hBQ_sq : BQ ^ 2 ≤ AQ * CQ := by
    have hcs := cauchy3_sq_le ((A s).b - (A q).b) ((A u).b - (A p).b) (-((A u).b - (A q).b))
    have hBQeq : BQ = ((A s).b - (A q).b) + ((A u).b - (A p).b) + (-((A u).b - (A q).b)) := by
      simp [BQ]; ring
    rw [hBQeq]
    have hb1 : ((A s).b - (A q).b) ^ 2 ≤ (2 / 100 : T.carrier) * (A₀ * C₀) := by
      have hd := he_sq.2.2; nlinarith only [hd, hc_sq, hA₀]
    have hb2 : ((A u).b - (A p).b) ^ 2 ≤ (1 / 100 : T.carrier) * (A₀ * C₀) := by
      have hd := he_up.2.2; nlinarith only [hd, ha_up, hC₀]
    have hb3 : (-((A u).b - (A q).b)) ^ 2 ≤ (1 / 10000 : T.carrier) * (A₀ * C₀) := by
      have h1 : (-((A u).b - (A q).b)) ^ 2 = ((A u).b - (A q).b) ^ 2 := by ring
      rw [h1]
      have hd := he_uq.2.2
      have hnn1 : 0 ≤ (A u).a - (A q).a := sub_nonneg.mpr he_uq.1
      have hnn2 : 0 ≤ (A u).c - (A q).c := sub_nonneg.mpr he_uq.2.1
      nlinarith only [hd, ha_uq, hc_uq, hnn1, hnn2, hA₀, hC₀]
    have hAQCQ : (99 / 100 : T.carrier) * A₀ * ((99 / 100 : T.carrier) * C₀) ≤ AQ * CQ := by
      nlinarith only [hAQ, hCQ, hA₀, hC₀]
    nlinarith only [hcs, hb1, hb2, hb3, hAQCQ, hA₀, hC₀]
  have hQ_nn : 0 ≤ AQ * X ^ 2 + 2 * BQ * X + CQ := by
    have hAQ_pos : 0 < AQ := by linarith only [hAQ, hA₀]
    have hid : AQ * (AQ * X ^ 2 + 2 * BQ * X + CQ) = (AQ * X + BQ) ^ 2 + (AQ * CQ - BQ ^ 2) := by
      ring
    apply nonneg_of_mul_nonneg_right _ hAQ_pos
    rw [hid]
    linarith only [hBQ_sq, sq_nonneg (AQ * X + BQ)]
  have hcomb : AQ * X ^ 2 + 2 * BQ * X + CQ = (A s).eval X - (A p).eval X := by
    simp only [AQ, BQ, CQ, A₀, C₀, Sym2.eval]; ring
  linarith

/-- Subcase I.2: `k_c = 1`, `c̃` factor-`100` shrinking. -/
private lemma refute_I2 {T : UltraTree}
    (A : (Fin 3 → Fin 605) → Sym2 T) (hA : IsSym2OrderEmbedding A)
    (ha : IsInfGrowingA (fun x => (A x).a))
    (hc_strict : ∀ x y : Fin 3 → Fin 605, x 1 < y 1 → (A x).c < (A y).c)
    (hc_shrink : ∀ (x x' : Fin 3 → Fin 605) (t : ℕ) (ht1 : t + 1 < 605) (ht2 : t + 2 < 605),
      ofReal T 100 * axisStep (fun z => (A z).c) 1 x' (t + 1) ht2 ≤
        axisStep (fun z => (A z).c) 1 x t ht1) :
    False := by
  let p : Fin 3 → Fin 605 := ![0, 0, 1]
  let u : Fin 3 → Fin 605 := ![0, 3, 1]
  let q : Fin 3 → Fin 605 := ![0, 3, 0]
  let s : Fin 3 → Fin 605 := ![2, 3, 0]
  have hpu : p ≤ u := by intro i; fin_cases i <;> decide
  have hqu : q ≤ u := by intro i; fin_cases i <;> decide
  have hqs : q ≤ s := by intro i; fin_cases i <;> decide
  have hnotps : ¬ p ≤ s := by intro h; have h2 := h 2; simp [p, s] at h2
  have hA₀ : 0 < (A s).a - (A q).a := sub_pos.mpr (ha.strict0 q s (by decide))
  have hC₀ : 0 < (A u).c - (A p).c := sub_pos.mpr (hc_strict p u (by decide))
  have h100 : ofReal T 100 = (100 : T.carrier) := by simpa using ofReal_natCast T 100
  have ha_up : (A u).a - (A p).a ≤ (1 / 100 : T.carrier) * ((A s).a - (A q).a) := by
    have hlo := ha.edge_littleO hpu hqs (by decide) (Or.inl (by decide))
    have h := (isLittleO_pos_iff (sub_nonneg.mpr (hA.monotone_a hpu)) hA₀).mp hlo 100 (by norm_num)
    rw [h100] at h; linarith
  have ha_uq : (A u).a - (A q).a ≤ (1 / 100 : T.carrier) * ((A s).a - (A q).a) := by
    have hlo := ha.edge_littleO hqu hqs (by decide) (Or.inl (by decide))
    have h := (isLittleO_pos_iff (sub_nonneg.mpr (hA.monotone_a hqu)) hA₀).mp hlo 100 (by norm_num)
    rw [h100] at h; linarith
  have hc_step0 : axisStep (fun z => (A z).c) 1 p 0 (by decide) ≤ (A u).c - (A p).c := by
    unfold axisStep
    have hupd0 : Function.update p 1 ⟨0, by decide⟩ = p := by ext i; fin_cases i <;> rfl
    have hle : Function.update p 1 ⟨1, by decide⟩ ≤ u := by intro i; fin_cases i <;> decide
    rw [hupd0]; linarith [hA.monotone_c hle]
  have hsh01 : 100 * axisStep (fun z => (A z).c) 1 q 1 (by decide) ≤
      axisStep (fun z => (A z).c) 1 p 0 (by decide) := by
    simpa [h100] using hc_shrink p q 0 (by decide) (by decide)
  have hsh12 : 100 * axisStep (fun z => (A z).c) 1 q 2 (by decide) ≤
      axisStep (fun z => (A z).c) 1 q 1 (by decide) := by
    simpa [h100] using hc_shrink q q 1 (by decide) (by decide)
  have hsh23 : 100 * axisStep (fun z => (A z).c) 1 q 3 (by decide) ≤
      axisStep (fun z => (A z).c) 1 q 2 (by decide) := by
    simpa [h100] using hc_shrink q q 2 (by decide) (by decide)
  have hstep3_ub : 100 * axisStep (fun z => (A z).c) 1 q 3 (by decide) ≤ (A u).c - (A p).c := by
    have hp1 : 0 < axisStep (fun z => (A z).c) 1 q 3 (by decide) := by
      unfold axisStep; exact sub_pos.mpr (hc_strict _ _ (by decide))
    linarith only [hc_step0, hsh01, hsh12, hsh23, hp1]
  have hupd3 : Function.update q 1 ⟨3, by decide⟩ = q := by ext i; fin_cases i <;> rfl
  have hcuq_lt : (A u).c - (A q).c < axisStep (fun z => (A z).c) 1 q 3 (by decide) := by
    unfold axisStep; rw [hupd3]
    linarith [hc_strict u (Function.update q 1 ⟨4, by decide⟩) (by decide)]
  have hcsq_lt : (A s).c - (A q).c < axisStep (fun z => (A z).c) 1 q 3 (by decide) := by
    unfold axisStep; rw [hupd3]
    linarith [hc_strict s (Function.update q 1 ⟨4, by decide⟩) (by decide)]
  exact bridge_contradiction A hA hpu hqu hqs hnotps hA₀ hC₀ ha_up ha_uq
    (by linarith) (by linarith)

/-- Subcase I.3: `k_c = 0`, `c̃` factor-`100` shrinking (`L = 3`) or comparable (`L = 601`). -/
private lemma refute_I3 {T : UltraTree}
    (A : (Fin 3 → Fin 605) → Sym2 T) (hA : IsSym2OrderEmbedding A)
    (ha : IsInfGrowingA (fun x => (A x).a))
    (hc_strict : ∀ x y : Fin 3 → Fin 605, x 0 < y 0 → (A x).c < (A y).c)
    (hc_br :
      (∃ Δ : T.carrier, 0 < Δ ∧ ∀ (x : Fin 3 → Fin 605) (t : ℕ) (ht : t + 1 < 605),
        Δ ≤ axisStep (fun z => (A z).c) 0 x t ht ∧
        axisStep (fun z => (A z).c) 0 x t ht ≤ 6 * Δ) ∨
      (∀ (x x' : Fin 3 → Fin 605) (t : ℕ) (ht1 : t + 1 < 605) (ht2 : t + 2 < 605),
        ofReal T 100 * axisStep (fun z => (A z).c) 0 x' (t + 1) ht2 ≤
          axisStep (fun z => (A z).c) 0 x t ht1)) :
    False := by
  have h100 : ofReal T 100 = (100 : T.carrier) := by simpa using ofReal_natCast T 100
  rcases hc_br with ⟨Δ, hΔ, hcomp⟩ | hc_shrink
  · let p : Fin 3 → Fin 605 := ![0, 0, 1]
    let u : Fin 3 → Fin 605 := ![600, 0, 1]
    let q : Fin 3 → Fin 605 := ![600, 0, 0]
    let s : Fin 3 → Fin 605 := ![602, 0, 0]
    have hpu : p ≤ u := by intro i; fin_cases i <;> decide
    have hqu : q ≤ u := by intro i; fin_cases i <;> decide
    have hqs : q ≤ s := by intro i; fin_cases i <;> decide
    have hnotps : ¬ p ≤ s := by intro h; have h2 := h 2; simp [p, s] at h2
    have hA₀ : 0 < (A s).a - (A q).a := sub_pos.mpr (ha.strict0 q s (by decide))
    have hC₀ : 0 < (A u).c - (A p).c := sub_pos.mpr (hc_strict p u (by decide))
    have ha_up : (A u).a - (A p).a ≤ (1 / 100 : T.carrier) * ((A s).a - (A q).a) := by
      have hlo := ha.edge_littleO hpu hqs (by decide) (Or.inl (by decide))
      have h := (isLittleO_pos_iff (sub_nonneg.mpr (hA.monotone_a hpu)) hA₀).mp hlo 100 (by norm_num)
      rw [h100] at h; linarith
    have ha_uq : (A u).a - (A q).a ≤ (1 / 100 : T.carrier) * ((A s).a - (A q).a) := by
      have hlo := ha.edge_littleO hqu hqs (by decide) (Or.inl (by decide))
      have h := (isLittleO_pos_iff (sub_nonneg.mpr (hA.monotone_a hqu)) hA₀).mp hlo 100 (by norm_num)
      rw [h100] at h; linarith
    have hC_lb : (600 : T.carrier) * Δ ≤ (A u).c - (A p).c := by
      have htele := telescope_axis (fun z => (A z).c) 0 p 0 600 (Nat.zero_le _) (by decide)
      have hupd0 : Function.update p 0 ⟨0, by decide⟩ = p := by ext i; fin_cases i <;> rfl
      have hupd600 : Function.update p 0 ⟨600, by decide⟩ = u := by ext i; fin_cases i <;> rfl
      rw [hupd0, hupd600] at htele
      rw [htele]
      calc (600 : T.carrier) * Δ
          = ∑ _j ∈ Finset.Ico 0 600, Δ := by
            rw [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]; norm_num
        _ ≤ ∑ j ∈ Finset.Ico 0 600,
            (if hj : j + 1 < 605 then axisStep (fun z => (A z).c) 0 p j hj else 0) := by
            apply Finset.sum_le_sum; intro j hj
            rw [Finset.mem_Ico] at hj
            have hjM : j + 1 < 605 := by omega
            simp only [hjM, dite_true]
            exact (hcomp p j hjM).1
    have hupd600 : Function.update q 0 ⟨600, by decide⟩ = q := by ext i; fin_cases i <;> rfl
    have hupd602 : Function.update q 0 ⟨602, by decide⟩ = s := by ext i; fin_cases i <;> rfl
    have hcuq_ub : (A u).c - (A q).c ≤ 6 * Δ := by
      have hlt : (A u).c < (A (Function.update q 0 ⟨601, by decide⟩)).c := hc_strict u _ (by decide)
      have hs := (hcomp q 600 (by decide)).2
      unfold axisStep at hs; rw [hupd600] at hs
      linarith
    have hcsq_ub : (A s).c - (A q).c ≤ 12 * Δ := by
      have hs1 := (hcomp q 600 (by decide)).2
      have hs2 := (hcomp q 601 (by decide)).2
      unfold axisStep at hs1 hs2
      rw [hupd600] at hs1; rw [hupd602] at hs2
      linarith
    exact bridge_contradiction A hA hpu hqu hqs hnotps hA₀ hC₀ ha_up ha_uq
      (by linarith) (by linarith)
  · let p : Fin 3 → Fin 605 := ![0, 0, 1]
    let u : Fin 3 → Fin 605 := ![2, 0, 1]
    let q : Fin 3 → Fin 605 := ![2, 0, 0]
    let s : Fin 3 → Fin 605 := ![4, 0, 0]
    have hpu : p ≤ u := by intro i; fin_cases i <;> decide
    have hqu : q ≤ u := by intro i; fin_cases i <;> decide
    have hqs : q ≤ s := by intro i; fin_cases i <;> decide
    have hnotps : ¬ p ≤ s := by intro h; have h2 := h 2; simp [p, s] at h2
    have hA₀ : 0 < (A s).a - (A q).a := sub_pos.mpr (ha.strict0 q s (by decide))
    have hC₀ : 0 < (A u).c - (A p).c := sub_pos.mpr (hc_strict p u (by decide))
    have ha_up : (A u).a - (A p).a ≤ (1 / 100 : T.carrier) * ((A s).a - (A q).a) := by
      have hlo := ha.edge_littleO hpu hqs (by decide) (Or.inl (by decide))
      have h := (isLittleO_pos_iff (sub_nonneg.mpr (hA.monotone_a hpu)) hA₀).mp hlo 100 (by norm_num)
      rw [h100] at h; linarith
    have ha_uq : (A u).a - (A q).a ≤ (1 / 100 : T.carrier) * ((A s).a - (A q).a) := by
      have hlo := ha.edge_littleO hqu hqs (by decide) (Or.inl (by decide))
      have h := (isLittleO_pos_iff (sub_nonneg.mpr (hA.monotone_a hqu)) hA₀).mp hlo 100 (by norm_num)
      rw [h100] at h; linarith
    have hc_step0 : axisStep (fun z => (A z).c) 0 p 0 (by decide) ≤ (A u).c - (A p).c := by
      unfold axisStep
      have hupd0 : Function.update p 0 ⟨0, by decide⟩ = p := by ext i; fin_cases i <;> rfl
      have hle : Function.update p 0 ⟨1, by decide⟩ ≤ u := by intro i; fin_cases i <;> decide
      rw [hupd0]; linarith [hA.monotone_c hle]
    have hsh01 : 100 * axisStep (fun z => (A z).c) 0 q 1 (by decide) ≤
        axisStep (fun z => (A z).c) 0 p 0 (by decide) := by
      simpa [h100] using hc_shrink p q 0 (by decide) (by decide)
    have hsh12 : 100 * axisStep (fun z => (A z).c) 0 q 2 (by decide) ≤
        axisStep (fun z => (A z).c) 0 q 1 (by decide) := by
      simpa [h100] using hc_shrink q q 1 (by decide) (by decide)
    have hsh23 : 100 * axisStep (fun z => (A z).c) 0 q 3 (by decide) ≤
        axisStep (fun z => (A z).c) 0 q 2 (by decide) := by
      simpa [h100] using hc_shrink q q 2 (by decide) (by decide)
    have hp2 : 0 < axisStep (fun z => (A z).c) 0 q 2 (by decide) := by
      unfold axisStep; exact sub_pos.mpr (hc_strict _ _ (by decide))
    have hp3 : 0 < axisStep (fun z => (A z).c) 0 q 3 (by decide) := by
      unfold axisStep; exact sub_pos.mpr (hc_strict _ _ (by decide))
    have hupd2 : Function.update q 0 ⟨2, by decide⟩ = q := by ext i; fin_cases i <;> rfl
    have hupd4 : Function.update q 0 ⟨4, by decide⟩ = s := by ext i; fin_cases i <;> rfl
    have hcuq_lt : (A u).c - (A q).c < axisStep (fun z => (A z).c) 0 q 2 (by decide) := by
      unfold axisStep; rw [hupd2]
      linarith [hc_strict u (Function.update q 0 ⟨3, by decide⟩) (by decide)]
    have hcsq_eq : (A s).c - (A q).c =
        axisStep (fun z => (A z).c) 0 q 2 (by decide) +
        axisStep (fun z => (A z).c) 0 q 3 (by decide) := by
      unfold axisStep; rw [hupd2, hupd4]; ring
    exact bridge_contradiction A hA hpu hqu hqs hnotps hA₀ hC₀ ha_up ha_uq
      (by linarith only [hc_step0, hsh01, hsh12, hcuq_lt, hp2])
      (by linarith only [hc_step0, hsh01, hsh12, hsh23, hcsq_eq, hp2, hp3])

/-- Subcase I.4: `k_c = 0`, `c̃` factor-`100` growing (Pass 1 + Pass 2). -/
private lemma refute_I4 {T : UltraTree} {M₃ : ℕ} (hM₃ : 5 ≤ M₃)
    (A : (Fin 3 → Fin 605) → Sym2 T) (hA : IsSym2OrderEmbedding A)
    (ha : IsInfGrowingA (fun x => (A x).a))
    (hc_strict : ∀ x y : Fin 3 → Fin 605, x 0 < y 0 → (A x).c < (A y).c)
    (hc_grow : ∀ (x x' : Fin 3 → Fin 605) (t : ℕ) (ht1 : t + 1 < 605) (ht2 : t + 2 < 605),
      ofReal T 100 * axisStep (fun z => (A z).c) 0 x t ht1 ≤
        axisStep (fun z => (A z).c) 0 x' (t + 1) ht2)
    (Xmin_shift : (Fin 3 → Fin 605) → T.carrier)
    (h_edge_lb : ∀ (v w : Fin 3 → Fin 605),
      v 0 < w 0 → v 1 = w 1 → v 2 = w 2 →
      ∀ X : T.carrier,
        ((1 / 2 : T.carrier) * ((A w).a - (A v).a)) * (X - Xmin_shift w) ^ 2 ≤
          (A w).eval X - (A v).eval X)
    (hXsep :
      (∀ w : Fin 3 → Fin 605, Xmin_shift w = 0) ∨
      (∃ kX : Fin 3, (kX = 0 ∨ kX = 1) ∧ ∀ w₁ w₂ : Fin 3 → Fin 605,
        (w₁ kX).1 + 2 ≤ (w₂ kX).1 →
          0 < |Xmin_shift w₁| ∧ 0 < |Xmin_shift w₂| ∧
          (ofReal T (1 + 1 / (6 * (M₃ : ℝ))) * |Xmin_shift w₁| < |Xmin_shift w₂| ∨
           ofReal T (1 + 1 / (6 * (M₃ : ℝ))) * |Xmin_shift w₂| < |Xmin_shift w₁|))) :
    False := by
  have h100 : ofReal T 100 = (100 : T.carrier) := by simpa using ofReal_natCast T 100
  have h1000 : ofReal T 1000 = (1000 : T.carrier) := by simpa using ofReal_natCast T 1000
  -- **Pass 1**
  let m0 : Fin 3 → Fin 605 := ![0, 0, 0]
  let p0 : Fin 3 → Fin 605 := ![0, 0, 1]
  let s1 : Fin 3 → Fin 605 := ![4, 0, 0]
  let s2 : Fin 3 → Fin 605 := ![5, 0, 0]
  have hm0s1 : m0 ≤ s1 := by intro i; fin_cases i <;> decide
  have hs1s2 : s1 ≤ s2 := by intro i; fin_cases i <;> decide
  have hm0p0 : m0 ≤ p0 := by intro i; fin_cases i <;> decide
  have hnotp0s2 : ¬ p0 ≤ s2 := by intro h; have h2 := h 2; simp [p0, s2] at h2
  have hnotle0 : ¬ (A p0).le (A s2) := fun h => hnotp0s2 ((hA p0 s2).mpr h)
  rw [Sym2.le_iff_eval_le] at hnotle0
  push Not at hnotle0
  obtain ⟨X0, hX0⟩ := hnotle0
  set a1 : T.carrier := (A s1).a - (A m0).a
  set a2 : T.carrier := (A s2).a - (A s1).a
  set ap : T.carrier := (A p0).a - (A m0).a
  set c1 : T.carrier := (A s1).c - (A m0).c
  set c2 : T.carrier := (A s2).c - (A s1).c
  set cp : T.carrier := (A p0).c - (A m0).c
  have ha1_pos : 0 < a1 := sub_pos.mpr (ha.strict0 m0 s1 (by decide))
  have ha2_pos : 0 < a2 := sub_pos.mpr (ha.strict0 s1 s2 (by decide))
  have hc1_pos : 0 < c1 := sub_pos.mpr (hc_strict m0 s1 (by decide))
  have hc2_pos : 0 < c2 := sub_pos.mpr (hc_strict s1 s2 (by decide))
  have ha12_lo : IsLittleO a1 a2 := ha.edge_littleO hm0s1 hs1s2 (by decide) (Or.inr ⟨by decide, by decide⟩)
  have hap1_lo : IsLittleO ap a1 := ha.edge_littleO hm0p0 hm0s1 (by decide) (Or.inl (by decide))
  have hap2_lo : IsLittleO ap a2 := ha.edge_littleO hm0p0 hs1s2 (by decide) (Or.inl (by decide))
  have hap1 : ap ≤ (1 / 1000 : T.carrier) * a1 := by
    have h := (isLittleO_pos_iff (sub_nonneg.mpr (hA.monotone_a hm0p0)) ha1_pos).mp hap1_lo 1000 (by norm_num)
    rw [h1000] at h; linarith
  have hap2 : ap ≤ (1 / 1000 : T.carrier) * a2 := by
    have h := (isLittleO_pos_iff (sub_nonneg.mpr (hA.monotone_a hm0p0)) ha2_pos).mp hap2_lo 1000 (by norm_num)
    rw [h1000] at h; linarith
  have hcp_lt_st0 : cp < axisStep (fun z => (A z).c) 0 m0 0 (by decide) := by
    unfold axisStep
    have hupd0 : Function.update m0 0 ⟨0, by decide⟩ = m0 := by ext i; fin_cases i <;> rfl
    rw [hupd0]; linarith [hc_strict p0 (Function.update m0 0 ⟨1, by decide⟩) (by decide)]
  have hcg01 : 100 * axisStep (fun z => (A z).c) 0 m0 0 (by decide) ≤
      axisStep (fun z => (A z).c) 0 m0 1 (by decide) := by
    simpa [h100] using hc_grow m0 m0 0 (by decide) (by decide)
  have hcg12 : 100 * axisStep (fun z => (A z).c) 0 m0 1 (by decide) ≤
      axisStep (fun z => (A z).c) 0 m0 2 (by decide) := by
    simpa [h100] using hc_grow m0 m0 1 (by decide) (by decide)
  have hcg23 : 100 * axisStep (fun z => (A z).c) 0 m0 2 (by decide) ≤
      axisStep (fun z => (A z).c) 0 m0 3 (by decide) := by
    simpa [h100] using hc_grow m0 m0 2 (by decide) (by decide)
  have hcg34 : 100 * axisStep (fun z => (A z).c) 0 m0 3 (by decide) ≤
      axisStep (fun z => (A z).c) 0 m0 4 (by decide) := by
    simpa [h100] using hc_grow m0 m0 3 (by decide) (by decide)
  have hst3_le_c1 : axisStep (fun z => (A z).c) 0 m0 3 (by decide) ≤ c1 := by
    unfold axisStep
    have hupd4 : Function.update m0 0 ⟨4, by decide⟩ = s1 := by ext i; fin_cases i <;> rfl
    have hle : m0 ≤ Function.update m0 0 ⟨3, by decide⟩ := by intro i; fin_cases i <;> decide
    rw [hupd4]; linarith [hA.monotone_c hle]
  have hst4_eq_c2 : axisStep (fun z => (A z).c) 0 m0 4 (by decide) = c2 := by
    unfold axisStep
    have hupd4 : Function.update m0 0 ⟨4, by decide⟩ = s1 := by ext i; fin_cases i <;> rfl
    have hupd5 : Function.update m0 0 ⟨5, by decide⟩ = s2 := by ext i; fin_cases i <;> rfl
    rw [hupd4, hupd5]
  have hst0_pos : 0 < axisStep (fun z => (A z).c) 0 m0 0 (by decide) := by
    unfold axisStep; exact sub_pos.mpr (hc_strict _ _ (by decide))
  have hcp1 : cp ≤ (1 / 1000 : T.carrier) * c1 := by
    linarith only [hcp_lt_st0, hcg01, hcg12, hcg23, hst3_le_c1, hst0_pos]
  have hcp2 : cp ≤ (1 / 1000 : T.carrier) * c2 := by
    linarith only [hcp_lt_st0, hcg01, hcg12, hcg23, hcg34, hst4_eq_c2, hst0_pos]
  have he_a := (hA m0 s1).mp hm0s1
  have he_b := (hA s1 s2).mp hs1s2
  have he_p0 := (hA m0 p0).mp hm0p0
  have hqp0_ub : (A p0).eval X0 - (A m0).eval X0 ≤ 2 * (ap * X0 ^ 2 + cp) :=
    Sym2.eval_sub_le_two_mul he_p0 X0
  have hqa_nn : 0 ≤ (A s1).eval X0 - (A m0).eval X0 :=
    sub_nonneg.mpr ((Sym2.le_iff_eval_le _ _).mp he_a X0)
  have hqb_nn : 0 ≤ (A s2).eval X0 - (A s1).eval X0 :=
    sub_nonneg.mpr ((Sym2.le_iff_eval_le _ _).mp he_b X0)
  have hqa_lt : a1 * X0 ^ 2 + 2 * ((A s1).b - (A m0).b) * X0 + c1 < 2 * (ap * X0 ^ 2 + cp) := by
    rw [← Sym2.eval_sub]; linarith
  have hqb_lt : a2 * X0 ^ 2 + 2 * ((A s2).b - (A s1).b) * X0 + c2 < 2 * (ap * X0 ^ 2 + cp) := by
    rw [← Sym2.eval_sub]; linarith
  have hpin1 := witness_pin_bounds ha1_pos hc1_pos he_a.2.2 hap1 hcp1 hqa_lt
  have hpin2 := witness_pin_bounds ha2_pos hc2_pos he_b.2.2 hap2 hcp2 hqb_lt
  have hc12_lo : IsLittleO c1 c2 := by
    rw [isLittleO_pos_iff hc1_pos.le hc2_pos]
    intro C hC
    have h9C : ofReal T (9 * C) * a1 ≤ a2 :=
      (isLittleO_pos_iff ha1_pos.le ha2_pos).mp ha12_lo (9 * C) (by linarith)
    have hmul : a2 * c1 < 9 * a1 * c2 := by
      have h1 : a2 * c1 < 3 * a2 * (a1 * X0 ^ 2) := by nlinarith only [hpin1.1, ha2_pos]
      have h2 : 3 * a2 * (a1 * X0 ^ 2) = 3 * a1 * (a2 * X0 ^ 2) := by ring
      have h3 : 3 * a1 * (a2 * X0 ^ 2) < 9 * a1 * c2 := by nlinarith only [hpin2.2, ha1_pos]
      linarith only [h1, h2, h3]
    have h9C' : ofReal T (9 * C) = 9 * ofReal T C := by
      rw [map_mul, map_ofNat]
    rw [h9C'] at h9C
    have hcomb : (9 * a1) * (ofReal T C * c1) < (9 * a1) * c2 := by
      nlinarith only [h9C, hmul, hc1_pos]
    exact le_of_lt (lt_of_mul_lt_mul_left hcomb (by positivity))
  -- **Pass 2**
  let m1 : Fin 3 → Fin 605 := ![3, 0, 0]
  let p1 : Fin 3 → Fin 605 := ![3, 0, 1]
  let v1 : Fin 3 → Fin 605 := ![4, 0, 0]
  let w1 : Fin 3 → Fin 605 := ![5, 0, 0]
  let v2 : Fin 3 → Fin 605 := ![6, 2, 0]
  let w2 : Fin 3 → Fin 605 := ![7, 2, 0]
  have hm1v1 : m1 ≤ v1 := by intro i; fin_cases i <;> decide
  have hv1w1 : v1 ≤ w1 := by intro i; fin_cases i <;> decide
  have hw1v2 : w1 ≤ v2 := by intro i; fin_cases i <;> decide
  have hv2w2 : v2 ≤ w2 := by intro i; fin_cases i <;> decide
  have hm1p1 : m1 ≤ p1 := by intro i; fin_cases i <;> decide
  have hnotp1w2 : ¬ p1 ≤ w2 := by intro h; have h2 := h 2; simp [p1, w2] at h2
  have hnotle1 : ¬ (A p1).le (A w2) := fun h => hnotp1w2 ((hA p1 w2).mpr h)
  rw [Sym2.le_iff_eval_le] at hnotle1
  push Not at hnotle1
  obtain ⟨X1, hX1⟩ := hnotle1
  have hX1_ne : X1 ≠ 0 := by
    intro h0; subst h0
    have hev : (A w2).eval 0 - (A p1).eval 0 = (A w2).c - (A p1).c := by simp [Sym2.eval]
    have hlt : (A p1).c < (A w2).c := hc_strict p1 w2 (by decide)
    linarith
  have hX1_abs_pos : 0 < |X1| := abs_pos.mpr hX1_ne
  set ap' : T.carrier := (A p1).a - (A m1).a
  set cp' : T.carrier := (A p1).c - (A m1).c
  set a1' : T.carrier := (A w1).a - (A v1).a
  set c1' : T.carrier := (A w1).c - (A v1).c
  set a2' : T.carrier := (A w2).a - (A v2).a
  set c2' : T.carrier := (A w2).c - (A v2).c
  have ha1'_pos : 0 < a1' := sub_pos.mpr (ha.strict0 v1 w1 (by decide))
  have ha2'_pos : 0 < a2' := sub_pos.mpr (ha.strict0 v2 w2 (by decide))
  have hc1'_pos : 0 < c1' := sub_pos.mpr (hc_strict v1 w1 (by decide))
  have hc2'_pos : 0 < c2' := sub_pos.mpr (hc_strict v2 w2 (by decide))
  have hap1'_lo : IsLittleO ap' a1' := ha.edge_littleO hm1p1 hv1w1 (by decide) (Or.inl (by decide))
  have hap2'_lo : IsLittleO ap' a2' := ha.edge_littleO hm1p1 hv2w2 (by decide) (Or.inl (by decide))
  have hcp'_lt_c1 : cp' < c1 := by
    have h1 : (A p1).c < (A s1).c := hc_strict p1 s1 (by decide)
    have h2 : (A m0).c ≤ (A m1).c := hA.monotone_c (by intro i; fin_cases i <;> decide)
    linarith
  have hc1'_eq : c1' = c2 := rfl
  have hc1'_le_c2' : c1' ≤ c2' := by
    have h45 : 100 * axisStep (fun z => (A z).c) 0 v1 4 (by decide) ≤
        axisStep (fun z => (A z).c) 0 v2 5 (by decide) := by
      simpa [h100] using hc_grow v1 v2 4 (by decide) (by decide)
    have h56 : 100 * axisStep (fun z => (A z).c) 0 v2 5 (by decide) ≤
        axisStep (fun z => (A z).c) 0 v2 6 (by decide) := by
      simpa [h100] using hc_grow v2 v2 5 (by decide) (by decide)
    have hs4 : axisStep (fun z => (A z).c) 0 v1 4 (by decide) = c1' := by
      unfold axisStep
      have h1 : Function.update v1 0 ⟨4, by decide⟩ = v1 := by ext i; fin_cases i <;> rfl
      have h2 : Function.update v1 0 ⟨5, by decide⟩ = w1 := by ext i; fin_cases i <;> rfl
      rw [h1, h2]
    have hs6 : axisStep (fun z => (A z).c) 0 v2 6 (by decide) = c2' := by
      unfold axisStep
      have h1 : Function.update v2 0 ⟨6, by decide⟩ = v2 := by ext i; fin_cases i <;> rfl
      have h2 : Function.update v2 0 ⟨7, by decide⟩ = w2 := by ext i; fin_cases i <;> rfl
      rw [h1, h2]
    rw [hs4] at h45; rw [hs6] at h56
    linarith only [h45, h56, hc1'_pos]
  have hcp1'_lo : IsLittleO cp' c1' := by
    rw [isLittleO_pos_iff (sub_nonneg.mpr (hA.monotone_c hm1p1)) hc1'_pos]
    intro C hC
    have h := (isLittleO_pos_iff hc1_pos.le hc2_pos).mp hc12_lo C hC
    have hC_nn : 0 ≤ ofReal T C := by rw [← map_zero (ofReal T), ofReal_le_iff]; exact hC.le
    rw [hc1'_eq]; nlinarith only [h, hcp'_lt_c1, hC_nn]
  have hcp2'_lo : IsLittleO cp' c2' := by
    rw [isLittleO_pos_iff (sub_nonneg.mpr (hA.monotone_c hm1p1)) hc2'_pos]
    intro C hC
    have h := (isLittleO_pos_iff (sub_nonneg.mpr (hA.monotone_c hm1p1)) hc1'_pos).mp hcp1'_lo C hC
    linarith
  have he_m1p1 := (hA m1 p1).mp hm1p1
  have hq_e1_lt : (A w1).eval X1 - (A v1).eval X1 < 2 * (ap' * X1 ^ 2 + cp') := by
    have h1 : (A m1).eval X1 ≤ (A v1).eval X1 := (Sym2.le_iff_eval_le _ _).mp ((hA m1 v1).mp hm1v1) X1
    have h2 : (A w1).eval X1 ≤ (A w2).eval X1 :=
      (Sym2.le_iff_eval_le _ _).mp ((hA w1 w2).mp (le_trans hw1v2 hv2w2)) X1
    have h3 := Sym2.eval_sub_le_two_mul he_m1p1 X1
    linarith
  have hq_e2_lt : (A w2).eval X1 - (A v2).eval X1 < 2 * (ap' * X1 ^ 2 + cp') := by
    have h1 : (A m1).eval X1 ≤ (A v2).eval X1 :=
      (Sym2.le_iff_eval_le _ _).mp ((hA m1 v2).mp (le_trans (le_trans hm1v1 hv1w1) hw1v2)) X1
    have h3 := Sym2.eval_sub_le_two_mul he_m1p1 X1
    linarith
  have hsqueeze : ∀ (v w : Fin 3 → Fin 605),
      v 0 < w 0 → v 1 = w 1 → v 2 = w 2 →
      IsLittleO ap' ((A w).a - (A v).a) → IsLittleO cp' ((A w).c - (A v).c) →
      (A w).eval X1 - (A v).eval X1 < 2 * (ap' * X1 ^ 2 + cp') →
      ∀ ε : ℝ, 0 < ε → |X1 - Xmin_shift w| < ofReal T ε * |X1| := by
    intro v w h0 h1 h2 hap_lo hcp_lo hqlt ε hε
    have hvle : v ≤ w := by
      intro i; fin_cases i
      · exact h0.le
      · exact le_of_eq h1
      · exact le_of_eq h2
    have he := (hA v w).mp hvle
    have hav_pos : 0 < (A w).a - (A v).a := sub_pos.mpr (ha.strict0 v w h0)
    have hcv_pos : 0 < (A w).c - (A v).c := sub_pos.mpr (hc_strict v w h0)
    have hap1000 : ap' ≤ (1 / 1000 : T.carrier) * ((A w).a - (A v).a) := by
      have h := (isLittleO_pos_iff (sub_nonneg.mpr (hA.monotone_a hm1p1)) hav_pos).mp hap_lo 1000 (by norm_num)
      rw [h1000] at h; linarith
    have hcp1000 : cp' ≤ (1 / 1000 : T.carrier) * ((A w).c - (A v).c) := by
      have h := (isLittleO_pos_iff (sub_nonneg.mpr (hA.monotone_c hm1p1)) hcv_pos).mp hcp_lo 1000 (by norm_num)
      rw [h1000] at h; linarith
    have hqlt' : ((A w).a - (A v).a) * X1 ^ 2 + 2 * ((A w).b - (A v).b) * X1 +
        ((A w).c - (A v).c) < 2 * (ap' * X1 ^ 2 + cp') := by
      rw [← Sym2.eval_sub]; exact hqlt
    have hpin := witness_pin_bounds hav_pos hcv_pos he.2.2 hap1000 hcp1000 hqlt'
    have hK_pos : (0 : ℝ) < 16 / ε ^ 2 := by positivity
    have hap_eps := (isLittleO_pos_iff (sub_nonneg.mpr (hA.monotone_a hm1p1)) hav_pos).mp
      hap_lo (16 / ε ^ 2) hK_pos
    have hcp_eps := (isLittleO_pos_iff (sub_nonneg.mpr (hA.monotone_c hm1p1)) hcv_pos).mp
      hcp_lo (16 / ε ^ 2) hK_pos
    have hεT_pos : 0 < ofReal T ε := by
      rw [← map_zero (ofReal T), ofReal_lt_iff]; exact hε
    have hKeq : ofReal T (16 / ε ^ 2) = (16 : T.carrier) / (ofReal T ε) ^ 2 := by
      rw [map_div₀, map_ofNat, map_pow]
    rw [hKeq] at hap_eps hcp_eps
    have hε2_pos : 0 < (ofReal T ε) ^ 2 := by positivity
    have hap_ub : 16 * ap' ≤ (ofReal T ε) ^ 2 * ((A w).a - (A v).a) := by
      have hm := mul_le_mul_of_nonneg_left hap_eps hε2_pos.le
      have hid : (ofReal T ε) ^ 2 * ((16 : T.carrier) / (ofReal T ε) ^ 2 * ap') = 16 * ap' := by
        field_simp [hε2_pos.ne']
      linarith
    have hcp_ub : 16 * cp' ≤ (ofReal T ε) ^ 2 * ((A w).c - (A v).c) := by
      have hm := mul_le_mul_of_nonneg_left hcp_eps hε2_pos.le
      have hid : (ofReal T ε) ^ 2 * ((16 : T.carrier) / (ofReal T ε) ^ 2 * cp') = 16 * cp' := by
        field_simp [hε2_pos.ne']
      linarith
    have hlb_edge := h_edge_lb v w h0 h1 h2 X1
    have hX1sq : 0 ≤ X1 ^ 2 := sq_nonneg X1
    have hsq_lt : (X1 - Xmin_shift w) ^ 2 < (ofReal T ε) ^ 2 * X1 ^ 2 := by
      have h1' : 8 * ((A w).a - (A v).a) * (X1 - Xmin_shift w) ^ 2 <
          16 * (2 * (ap' * X1 ^ 2 + cp')) := by linarith
      have h2' : 16 * (ap' * X1 ^ 2 + cp') <
          4 * (ofReal T ε) ^ 2 * ((A w).a - (A v).a) * X1 ^ 2 := by
        have hm1 : 16 * ap' * X1 ^ 2 ≤ (ofReal T ε) ^ 2 * ((A w).a - (A v).a) * X1 ^ 2 := by
          nlinarith only [hap_ub, hX1sq]
        have hm2 : 16 * cp' < 3 * (ofReal T ε) ^ 2 * ((A w).a - (A v).a) * X1 ^ 2 := by
          nlinarith only [hcp_ub, hpin.1, hε2_pos]
        linarith only [hm1, hm2]
      have h3' : 8 * ((A w).a - (A v).a) * (X1 - Xmin_shift w) ^ 2 <
          8 * ((A w).a - (A v).a) * ((ofReal T ε) ^ 2 * X1 ^ 2) := by linarith only [h1', h2']
      exact lt_of_mul_lt_mul_left h3' (by positivity)
    have habs_sq : |X1 - Xmin_shift w| ^ 2 < (ofReal T ε * |X1|) ^ 2 := by
      rw [sq_abs, mul_pow, sq_abs]; exact hsq_lt
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hεT_pos.le hX1_abs_pos.le) habs_sq
  have hsq1 := hsqueeze v1 w1 (by decide) rfl rfl hap1'_lo hcp1'_lo hq_e1_lt
  have hsq2 := hsqueeze v2 w2 (by decide) rfl rfl hap2'_lo hcp2'_lo hq_e2_lt
  rcases hXsep with hconst | ⟨kX, hkX, hsep⟩
  · have h := hsq1 (1 / 2) (by norm_num)
    rw [hconst w1, sub_zero] at h
    have hhalf : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
      rw [map_div₀, map_one, map_ofNat]
    rw [hhalf] at h
    linarith
  · have hgap : (w1 kX).1 + 2 ≤ (w2 kX).1 := by rcases hkX with rfl | rfl <;> decide
    obtain ⟨_, _, hrat⟩ := hsep w1 w2 hgap
    let ε : ℝ := 1 / (20 * (M₃ : ℝ))
    have hε : 0 < ε := by positivity
    have hb1 := hsq1 ε hε
    have hb2 := hsq2 ε hε
    have hεT : ofReal T ε = 1 / (20 * (M₃ : T.carrier)) := by
      simp only [ε]; rw [map_div₀, map_one, map_mul, map_ofNat, ofReal_natCast]
    have hR : ofReal T (1 + 1 / (6 * (M₃ : ℝ))) = 1 + 1 / (6 * (M₃ : T.carrier)) := by
      rw [map_add, map_one, map_div₀, map_one, map_mul, map_ofNat, ofReal_natCast]
    rw [hεT] at hb1 hb2
    rw [hR] at hrat
    have hlo1 : (1 - 1 / (20 * (M₃ : T.carrier))) * |X1| < |Xmin_shift w1| := by
      have := abs_sub_abs_le_abs_sub X1 (Xmin_shift w1); linarith
    have hhi1 : |Xmin_shift w1| < (1 + 1 / (20 * (M₃ : T.carrier))) * |X1| := by
      have := abs_sub_abs_le_abs_sub (Xmin_shift w1) X1
      rw [abs_sub_comm] at this; linarith
    have hlo2 : (1 - 1 / (20 * (M₃ : T.carrier))) * |X1| < |Xmin_shift w2| := by
      have := abs_sub_abs_le_abs_sub X1 (Xmin_shift w2); linarith
    have hhi2 : |Xmin_shift w2| < (1 + 1 / (20 * (M₃ : T.carrier))) * |X1| := by
      have := abs_sub_abs_le_abs_sub (Xmin_shift w2) X1
      rw [abs_sub_comm] at this; linarith
    have hM3_ge : (5 : T.carrier) ≤ (M₃ : T.carrier) := by exact_mod_cast hM₃
    have hM3_pos : (0 : T.carrier) < (M₃ : T.carrier) := by linarith
    have hcoeff : 1 + 1 / (20 * (M₃ : T.carrier)) ≤
        (1 + 1 / (6 * (M₃ : T.carrier))) * (1 - 1 / (20 * (M₃ : T.carrier))) := by
      have hden : (0 : T.carrier) < 120 * (M₃ : T.carrier) ^ 2 := by positivity
      apply le_of_mul_le_mul_left _ hden
      have hid1 : 120 * (M₃ : T.carrier) ^ 2 * (1 + 1 / (20 * (M₃ : T.carrier))) =
          120 * (M₃ : T.carrier) ^ 2 + 6 * (M₃ : T.carrier) := by
        field_simp [hM3_pos.ne']; ring
      have hid2 : 120 * (M₃ : T.carrier) ^ 2 *
          ((1 + 1 / (6 * (M₃ : T.carrier))) * (1 - 1 / (20 * (M₃ : T.carrier)))) =
          120 * (M₃ : T.carrier) ^ 2 + 14 * (M₃ : T.carrier) - 1 := by
        field_simp [hM3_pos.ne']; ring
      rw [hid1, hid2]; linarith
    have h1p_pos : (0 : T.carrier) < 1 + 1 / (6 * (M₃ : T.carrier)) := by positivity
    rcases hrat with h12 | h21
    · have h1 : (1 + 1 / (20 * (M₃ : T.carrier))) * |X1| < |Xmin_shift w2| := by
        nlinarith only [hcoeff, hlo1, h12, h1p_pos, hX1_abs_pos]
      linarith only [h1, hhi2]
    · have h2 : (1 + 1 / (20 * (M₃ : T.carrier))) * |X1| < |Xmin_shift w1| := by
        nlinarith only [hcoeff, hlo2, h21, h1p_pos, hX1_abs_pos]
      linarith only [h2, hhi1]

/-- Full Steps 2 + 3 refutation of any `IsInfGrowingA` embedding on `[L]^3`. -/
private lemma refute_infGrowingA :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ (T : UltraTree) (A : (Fin 3 → Fin L) → Sym2 T),
      IsSym2OrderEmbedding A → IsInfGrowingA (fun x => (A x).a) → False := by
  obtain ⟨N_c, hNc⟩ := lem_2_6_lex_ramsey_ultra 3 605 100 (by omega) (by omega) (by norm_num)
  let M₃ : ℕ := max N_c 5 + 3
  have hM₃_ge5 : 5 ≤ M₃ := by omega
  have hNc_le : N_c ≤ M₃ - 3 := by omega
  obtain ⟨N_X, hNX⟩ := lem_2_6_lex_ramsey_ultra 3 M₃ 10 (by omega) (by omega) (by norm_num)
  let L : ℕ := N_X + 1
  have hL2 : 2 ≤ L := by
    by_cases h0 : N_X = 0
    · exfalso
      obtain ⟨ι, _, _, _, _⟩ := hNX .real (fun _ => 0)
      have := (ι 0 ⟨0, by omega⟩).2
      omega
    · omega
  refine ⟨L, hL2, fun T A hA ha => ?_⟩
  let shift0 : (Fin 3 → Fin N_X) → (Fin 3 → Fin L) := fun x i =>
    if i = 0 then ⟨(x 0).1 + 1, by omega⟩ else ⟨(x i).1, by omega⟩
  let prev0 : (Fin 3 → Fin N_X) → (Fin 3 → Fin L) := fun x i =>
    ⟨(x i).1, by omega⟩
  have hprev_lt : ∀ x : Fin 3 → Fin N_X, prev0 x ≤ shift0 x ∧ (prev0 x) 0 < (shift0 x) 0 := by
    intro x
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i = 0
      · subst hi; rw [Fin.le_def]; simp [prev0, shift0]
      · rw [Fin.le_def]; simp [prev0, shift0, hi]
    · rw [Fin.lt_def]; simp [prev0, shift0]
  let Xmin : (Fin 3 → Fin N_X) → T.carrier := fun x =>
    -((A (shift0 x)).b - (A (prev0 x)).b) / ((A (shift0 x)).a - (A (prev0 x)).a)
  obtain ⟨ι_X, active_X, σ_X, hι_X, _hnd_X, hσ_X, _hmon_X, hdep_X, hlex_X, hstep_X⟩ :=
    hNX T Xmin
  let g_X : (Fin 3 → Fin M₃) → T.carrier := fun y => Xmin (fun i => ι_X i (y i))
  obtain ⟨X₀, hX₀⟩ := lex_ratio_general hM₃_ge5 g_X active_X σ_X hσ_X hdep_X hlex_X hstep_X
  let intEmb : Fin 3 → Fin N_c → Fin M₃ := fun _ j => ⟨j.1 + 1, by omega⟩
  have hint_mono : ∀ i, StrictMono (intEmb i) := fun _ _ _ h =>
    Fin.lt_def.mpr (Nat.succ_lt_succ (Fin.lt_def.mp h))
  let ι_S3 : Fin 3 → Fin N_c → Fin L := fun i j =>
    if i = 0 then ⟨(ι_X 0 (intEmb 0 j)).1 + 1, by omega⟩
    else ⟨(ι_X i (intEmb i j)).1, by omega⟩
  have hι_S3_mono : ∀ i, StrictMono (ι_S3 i) := by
    intro i j₁ j₂ h12
    by_cases hi : i = 0
    · subst hi
      rw [Fin.lt_def]; simp only [ι_S3, ite_true]
      exact Nat.succ_lt_succ (Fin.lt_def.mp (hι_X 0 (hint_mono 0 h12)))
    · rw [Fin.lt_def]; simp only [ι_S3, hi, ite_false]
      exact Fin.lt_def.mp (hι_X i (hint_mono i h12))
  let A_S3 : (Fin 3 → Fin N_c) → Sym2 T := fun z =>
    (A (fun i => ι_S3 i (z i))).shift X₀
  have hA_S3 : IsSym2OrderEmbedding A_S3 := (hA.restrict ι_S3 hι_S3_mono).shift X₀
  have ha_S3 : IsInfGrowingA (fun z => (A_S3 z).a) := ha.restrict ι_S3 hι_S3_mono
  obtain ⟨ι_c, active_c, σ_c, hι_c, _hnd_c, _hσ_c, hmon_c, hdep_c, hlex_c, hstep_c⟩ :=
    hNc T (fun z => (A_S3 z).c)
  let A_S4 : (Fin 3 → Fin 605) → Sym2 T := fun w => A_S3 (fun i => ι_c i (w i))
  have hA_S4 : IsSym2OrderEmbedding A_S4 := hA_S3.restrict ι_c hι_c
  have ha_S4 : IsInfGrowingA (fun w => (A_S4 w).a) := ha_S3.restrict ι_c hι_c
  have hact_c_ne : active_c ≠ [] := by
    intro hemp
    apply hA_S4.not_const_c (by omega)
    intro x y
    exact hdep_c x y (by simp [hemp])
  rcases List.exists_cons_of_ne_nil hact_c_ne with ⟨k_c, rest_c, hact_c⟩
  have hσ_c_pos : σ_c k_c = 1 := by
    apply hmon_c hA_S3.monotone_c
    rw [hact_c]; exact List.mem_cons_self
  obtain ⟨_, hbr_c⟩ := hstep_c k_c rest_c hact_c
  let swap12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hswap12_0 : swap12 0 = 0 := by decide
  have hswap12_1 : swap12 1 = 2 := by decide
  have hswap12_2 : swap12 2 = 1 := by decide
  have hupd_swap12_0 : ∀ (x : Fin 3 → Fin 605) (v : Fin 605),
      (fun i => Function.update x 0 v (swap12 i)) =
      Function.update (fun i => x (swap12 i)) 0 v := fun x v => by
    funext i; fin_cases i
    · change Function.update x 0 v (swap12 0) = Function.update (fun i => x (swap12 i)) 0 v 0
      simp [hswap12_0]
    · change Function.update x 0 v (swap12 1) = Function.update (fun i => x (swap12 i)) 0 v 1
      simp [hswap12_1]
    · change Function.update x 0 v (swap12 2) = Function.update (fun i => x (swap12 i)) 0 v 2
      simp [hswap12_2]
  have hupd_swap12_1 : ∀ (x : Fin 3 → Fin 605) (v : Fin 605),
      (fun i => Function.update x 1 v (swap12 i)) =
      Function.update (fun i => x (swap12 i)) 2 v := fun x v => by
    funext i; fin_cases i
    · change Function.update x 1 v (swap12 0) = Function.update (fun i => x (swap12 i)) 2 v 0
      simp [hswap12_0]
    · change Function.update x 1 v (swap12 1) = Function.update (fun i => x (swap12 i)) 2 v 1
      simp [hswap12_1]
    · change Function.update x 1 v (swap12 2) = Function.update (fun i => x (swap12 i)) 2 v 2
      simp [hswap12_2]
  fin_cases k_c
  · -- `k_c = 0`
    have hσ0 : σ_c 0 = 1 := hσ_c_pos
    have hc_strict0 : ∀ x y : Fin 3 → Fin 605, x 0 < y 0 → (A_S4 x).c < (A_S4 y).c :=
      fun x y h0 => hlex_c x y 0 (by rw [hact_c]; exact List.mem_cons_self)
        (by rw [hact_c]; simp) (Or.inl ⟨hσ0, h0⟩)
    rcases hbr_c with ⟨Δ, hΔ, hcomp⟩ | hshrink | hgrow
    · refine refute_I3 A_S4 hA_S4 ha_S4 hc_strict0 (Or.inl ⟨Δ, hΔ, fun x t ht => ?_⟩)
      have h := hcomp x ⟨t, by omega⟩ ht
      simpa [axisStep, hσ0, A_S4] using h
    · refine refute_I3 A_S4 hA_S4 ha_S4 hc_strict0 (Or.inr (fun x x' t ht1 ht2 => ?_))
      have h := hshrink x x' ⟨t, by omega⟩ ht1 ht2
      simpa [axisStep, hσ0, A_S4] using h
    · have hgrow' : ∀ (x x' : Fin 3 → Fin 605) (t : ℕ) (ht1 : t + 1 < 605) (ht2 : t + 2 < 605),
          ofReal T 100 * axisStep (fun z => (A_S4 z).c) 0 x t ht1 ≤
            axisStep (fun z => (A_S4 z).c) 0 x' (t + 1) ht2 := fun x x' t ht1 ht2 => by
        have h := hgrow x x' ⟨t, by omega⟩ ht1 ht2
        simpa [axisStep, hσ0, A_S4] using h
      let toS3 : (Fin 3 → Fin 605) → (Fin 3 → Fin M₃) := fun w i => intEmb i (ι_c i (w i))
      let toNX : (Fin 3 → Fin 605) → (Fin 3 → Fin N_X) := fun w i => ι_X i (toS3 w i)
      have hshift_eq : ∀ w : Fin 3 → Fin 605,
          shift0 (toNX w) = (fun i => ι_S3 i (ι_c i (w i))) := by
        intro w; ext i; by_cases hi : i = 0 <;> simp [shift0, toNX, toS3, ι_S3, hi]
      have h_edge_lb_S4 : ∀ (v w : Fin 3 → Fin 605),
          v 0 < w 0 → v 1 = w 1 → v 2 = w 2 →
          ∀ X : T.carrier,
            ((1 / 2 : T.carrier) * ((A_S4 w).a - (A_S4 v).a)) * (X - (g_X (toS3 w) - X₀)) ^ 2 ≤
              (A_S4 w).eval X - (A_S4 v).eval X := by
        intro v w h0 h1 h2 X
        have hv_le_prev : shift0 (toNX v) ≤ prev0 (toNX w) := by
          intro i; fin_cases i
          · rw [Fin.le_def]; simp only [shift0, prev0, toNX, toS3]
            exact Nat.succ_le_of_lt (Fin.lt_def.mp (hι_X 0 (hint_mono 0 (hι_c 0 h0))))
          · rw [Fin.le_def]; simp [shift0, prev0, toNX, toS3, h1]
          · rw [Fin.le_def]; simp [shift0, prev0, toNX, toS3, h2]
        have hprev_le_w := (hprev_lt (toNX w)).1
        have hprev_lt_w := (hprev_lt (toNX w)).2
        have hda_e_pos : 0 < (A (shift0 (toNX w))).a - (A (prev0 (toNX w))).a :=
          sub_pos.mpr (ha.strict0 _ _ hprev_lt_w)
        have hda_diff_le : (A (prev0 (toNX w))).a - (A (shift0 (toNX v))).a ≤
            (A (shift0 (toNX w))).a - (A (prev0 (toNX w))).a := by
          have h1ge : 1 ≤ (prev0 (toNX w) 0).1 := by
            have h1' : 1 ≤ (toS3 w 0).1 := by simp [toS3, intEmb]
            have h2' : (toS3 w 0).1 ≤ (ι_X 0 (toS3 w 0)).1 := by
              have hmono_nat : ∀ k : ℕ, (hk : k < M₃) → k ≤ (ι_X 0 ⟨k, hk⟩).1 := by
                intro k; induction k with
                | zero => intro _; exact Nat.zero_le _
                | succ k ih =>
                  intro hk
                  have hlt := Fin.lt_def.mp
                    (hι_X 0 (show (⟨k, by omega⟩ : Fin M₃) < ⟨k + 1, hk⟩ from
                      Fin.lt_def.mpr (Nat.lt_succ_self k)))
                  have := ih (by omega)
                  omega
              exact hmono_nat (toS3 w 0).1 (toS3 w 0).2
            change 1 ≤ (ι_X 0 (toS3 w 0)).1
            omega
          have hlo := ha.edge_littleO hv_le_prev hprev_le_w hprev_lt_w
            (Or.inr ⟨h1ge, Fin.lt_def.mp hprev_lt_w⟩)
          have h := (isLittleO_pos_iff (sub_nonneg.mpr (ha.mono hv_le_prev)) hda_e_pos).mp hlo 1 one_pos
          simpa using h
        have hda_half : (1 / 2 : T.carrier) * ((A_S4 w).a - (A_S4 v).a) ≤
            (A (shift0 (toNX w))).a - (A (prev0 (toNX w))).a := by
          have heqw : (A_S4 w).a = (A (shift0 (toNX w))).a := by
            simp only [A_S4, A_S3, Sym2.shift, hshift_eq]
          have heqv : (A_S4 v).a = (A (shift0 (toNX v))).a := by
            simp only [A_S4, A_S3, Sym2.shift, hshift_eq]
          linarith
        have heval_ge : (A (shift0 (toNX w))).eval (X + X₀) - (A (prev0 (toNX w))).eval (X + X₀) ≤
            (A_S4 w).eval X - (A_S4 v).eval X := by
          have hw_eq : (A_S4 w).eval X = (A (shift0 (toNX w))).eval (X + X₀) := by
            simp only [A_S4, A_S3, Sym2.eval_shift, hshift_eq]
          have hv_eq : (A_S4 v).eval X = (A (shift0 (toNX v))).eval (X + X₀) := by
            simp only [A_S4, A_S3, Sym2.eval_shift, hshift_eq]
          have hle_ev := (Sym2.le_iff_eval_le _ _).mp ((hA _ _).mp hv_le_prev) (X + X₀)
          linarith
        have hsq_lb := Sym2.eval_sub_ge_min_sq ((hA _ _).mp hprev_le_w) hda_e_pos (X + X₀)
        have hmin_eq : (X + X₀) - (-((A (shift0 (toNX w))).b - (A (prev0 (toNX w))).b) /
            ((A (shift0 (toNX w))).a - (A (prev0 (toNX w))).a)) = X - (g_X (toS3 w) - X₀) := by
          simp only [g_X, Xmin, toNX]; ring
        rw [hmin_eq] at hsq_lb
        have hsq_nn : 0 ≤ (X - (g_X (toS3 w) - X₀)) ^ 2 := sq_nonneg _
        nlinarith only [hda_half, heval_ge, hsq_lb, hsq_nn]
      rcases hX₀ with hconst | ⟨kX, hsep⟩
      · exact refute_I4 hM₃_ge5 A_S4 hA_S4 ha_S4 hc_strict0 hgrow'
          (fun w => g_X (toS3 w) - X₀) h_edge_lb_S4
          (Or.inl (fun w => by rw [hconst (toS3 w), sub_self]))
      · have hsep_S4 : ∀ w₁ w₂ : Fin 3 → Fin 605, (w₁ kX).1 + 2 ≤ (w₂ kX).1 →
            0 < |g_X (toS3 w₁) - X₀| ∧ 0 < |g_X (toS3 w₂) - X₀| ∧
            (ofReal T (1 + 1 / (6 * (M₃ : ℝ))) * |g_X (toS3 w₁) - X₀| < |g_X (toS3 w₂) - X₀| ∨
             ofReal T (1 + 1 / (6 * (M₃ : ℝ))) * |g_X (toS3 w₂) - X₀| < |g_X (toS3 w₁) - X₀|) := by
          intro w₁ w₂ hgap
          have hmono_k : StrictMono (fun j : Fin 605 => intEmb kX (ι_c kX j)) :=
            (hint_mono kX).comp (hι_c kX)
          have h1 : 1 ≤ (toS3 w₁ kX).1 := by simp [toS3, intEmb]
          have h3 : (toS3 w₂ kX).1 ≤ M₃ - 3 := by
            have := (ι_c kX (w₂ kX)).2; simp [toS3, intEmb]; omega
          have h2 : (toS3 w₁ kX).1 + 2 ≤ (toS3 w₂ kX).1 := by
            have hmid : (w₁ kX).1 + 1 < 605 := by omega
            have hs1 : toS3 w₁ kX < intEmb kX (ι_c kX ⟨(w₁ kX).1 + 1, hmid⟩) :=
              hmono_k (Fin.lt_def.mpr (Nat.lt_succ_self _))
            have hs2 : intEmb kX (ι_c kX ⟨(w₁ kX).1 + 1, hmid⟩) < toS3 w₂ kX :=
              hmono_k (Fin.lt_def.mpr (by dsimp; omega))
            have hs1' := Fin.lt_def.mp hs1
            have hs2' := Fin.lt_def.mp hs2
            omega
          exact hsep (toS3 w₁) (toS3 w₂) h1 h2 h3
        fin_cases kX
        · exact refute_I4 hM₃_ge5 A_S4 hA_S4 ha_S4 hc_strict0 hgrow'
            (fun w => g_X (toS3 w) - X₀) h_edge_lb_S4 (Or.inr ⟨0, Or.inl rfl, hsep_S4⟩)
        · exact refute_I4 hM₃_ge5 A_S4 hA_S4 ha_S4 hc_strict0 hgrow'
            (fun w => g_X (toS3 w) - X₀) h_edge_lb_S4 (Or.inr ⟨1, Or.inr rfl, hsep_S4⟩)
        · let A_sw : (Fin 3 → Fin 605) → Sym2 T := fun w => A_S4 (fun i => w (swap12 i))
          have hA_sw : IsSym2OrderEmbedding A_sw := hA_S4.perm swap12
          have ha_sw : IsInfGrowingA (fun w => (A_sw w).a) :=
            { mono := hA_sw.monotone_a
              strict0 := fun x y h0 => ha_S4.strict0 _ _ (by simpa [hswap12_0] using h0)
              littleO := fun x x' t ht1 ht2 => by
                have h1 : axisStep (fun z => (A_sw z).a) 0 x t ht1 =
                    axisStep (fun z => (A_S4 z).a) 0 (fun i => x (swap12 i)) t ht1 := by
                  unfold axisStep A_sw; dsimp only; rw [hupd_swap12_0, hupd_swap12_0]
                have h2 : axisStep (fun z => (A_sw z).a) 0 x' (t + 1) ht2 =
                    axisStep (fun z => (A_S4 z).a) 0 (fun i => x' (swap12 i)) (t + 1) ht2 := by
                  unfold axisStep A_sw; dsimp only; rw [hupd_swap12_0, hupd_swap12_0]
                rw [h1, h2]; exact ha_S4.littleO _ _ t ht1 ht2 }
          have hc_sw : ∀ x y : Fin 3 → Fin 605, x 0 < y 0 → (A_sw x).c < (A_sw y).c :=
            fun x y h0 => hc_strict0 _ _ (by simpa [hswap12_0] using h0)
          have hgrow_sw : ∀ (x x' : Fin 3 → Fin 605) (t : ℕ)
              (ht1 : t + 1 < 605) (ht2 : t + 2 < 605),
              ofReal T 100 * axisStep (fun z => (A_sw z).c) 0 x t ht1 ≤
                axisStep (fun z => (A_sw z).c) 0 x' (t + 1) ht2 := by
            intro x x' t ht1 ht2
            have h1 : axisStep (fun z => (A_sw z).c) 0 x t ht1 =
                axisStep (fun z => (A_S4 z).c) 0 (fun i => x (swap12 i)) t ht1 := by
              unfold axisStep A_sw; dsimp only; rw [hupd_swap12_0, hupd_swap12_0]
            have h2 : axisStep (fun z => (A_sw z).c) 0 x' (t + 1) ht2 =
                axisStep (fun z => (A_S4 z).c) 0 (fun i => x' (swap12 i)) (t + 1) ht2 := by
              unfold axisStep A_sw; dsimp only; rw [hupd_swap12_0, hupd_swap12_0]
            rw [h1, h2]; exact hgrow' _ _ t ht1 ht2
          have hlb_sw : ∀ (v w : Fin 3 → Fin 605),
              v 0 < w 0 → v 1 = w 1 → v 2 = w 2 →
              ∀ X : T.carrier,
                ((1 / 2 : T.carrier) * ((A_sw w).a - (A_sw v).a)) *
                  (X - (g_X (toS3 (fun i => w (swap12 i))) - X₀)) ^ 2 ≤
                  (A_sw w).eval X - (A_sw v).eval X := fun v w h0 h1 h2 X =>
            h_edge_lb_S4 (fun i => v (swap12 i)) (fun i => w (swap12 i))
              (by simpa [hswap12_0] using h0) (by simpa [hswap12_1] using h2)
              (by simpa [hswap12_2] using h1) X
          refine refute_I4 hM₃_ge5 A_sw hA_sw ha_sw hc_sw hgrow_sw
            (fun w => g_X (toS3 (fun i => w (swap12 i))) - X₀) hlb_sw
            (Or.inr ⟨1, Or.inr rfl, fun w₁ w₂ hgap => ?_⟩)
          exact hsep_S4 (fun i => w₁ (swap12 i)) (fun i => w₂ (swap12 i))
            (by simpa [hswap12_2] using hgap)
  · -- `k_c = 1`
    have hσ1 : σ_c 1 = 1 := hσ_c_pos
    have hc_strict1 : ∀ x y : Fin 3 → Fin 605, x 1 < y 1 → (A_S4 x).c < (A_S4 y).c :=
      fun x y h1 => hlex_c x y 1 (by rw [hact_c]; exact List.mem_cons_self)
        (by rw [hact_c]; simp) (Or.inl ⟨hσ1, h1⟩)
    rcases hbr_c with ⟨Δ, hΔ, hcomp⟩ | hshrink | hgrow
    · refine refute_I1 A_S4 hA_S4 ha_S4 hc_strict1 (Or.inl ⟨Δ, hΔ, fun x t ht => ?_⟩)
      have h := hcomp x ⟨t, by omega⟩ ht
      simpa [axisStep, hσ1, A_S4] using h
    · refine refute_I2 A_S4 hA_S4 ha_S4 hc_strict1 (fun x x' t ht1 ht2 => ?_)
      have h := hshrink x x' ⟨t, by omega⟩ ht1 ht2
      simpa [axisStep, hσ1, A_S4] using h
    · refine refute_I1 A_S4 hA_S4 ha_S4 hc_strict1 (Or.inr (fun x x' t ht1 ht2 => ?_))
      have h := hgrow x x' ⟨t, by omega⟩ ht1 ht2
      simpa [axisStep, hσ1, A_S4] using h
  · -- `k_c = 2`: swap axes `1` and `2`
    have hσ2 : σ_c 2 = 1 := hσ_c_pos
    let A_sw : (Fin 3 → Fin 605) → Sym2 T := fun w => A_S4 (fun i => w (swap12 i))
    have hA_sw : IsSym2OrderEmbedding A_sw := hA_S4.perm swap12
    have ha_sw : IsInfGrowingA (fun w => (A_sw w).a) :=
      { mono := hA_sw.monotone_a
        strict0 := fun x y h0 => ha_S4.strict0 _ _ (by simpa [hswap12_0] using h0)
        littleO := fun x x' t ht1 ht2 => by
          have h1 : axisStep (fun z => (A_sw z).a) 0 x t ht1 =
              axisStep (fun z => (A_S4 z).a) 0 (fun i => x (swap12 i)) t ht1 := by
            unfold axisStep A_sw; dsimp only; rw [hupd_swap12_0, hupd_swap12_0]
          have h2 : axisStep (fun z => (A_sw z).a) 0 x' (t + 1) ht2 =
              axisStep (fun z => (A_S4 z).a) 0 (fun i => x' (swap12 i)) (t + 1) ht2 := by
            unfold axisStep A_sw; dsimp only; rw [hupd_swap12_0, hupd_swap12_0]
          rw [h1, h2]; exact ha_S4.littleO _ _ t ht1 ht2 }
    have hc_strict1 : ∀ x y : Fin 3 → Fin 605, x 1 < y 1 → (A_sw x).c < (A_sw y).c :=
      fun x y h1 => hlex_c (fun i => x (swap12 i)) (fun i => y (swap12 i)) 2
        (by rw [hact_c]; exact List.mem_cons_self)
        (by rw [hact_c]; simp) (Or.inl ⟨hσ2, by simpa [hswap12_2] using h1⟩)
    have hst_sw : ∀ (x : Fin 3 → Fin 605) (t : ℕ) (ht : t + 1 < 605),
        axisStep (fun z => (A_sw z).c) 1 x t ht =
        σ_c 2 * ((A_S4 (Function.update (fun i => x (swap12 i)) 2 ⟨t + 1, ht⟩)).c -
                 (A_S4 (Function.update (fun i => x (swap12 i)) 2 ⟨t, by omega⟩)).c) := by
      intro x t ht
      rw [hσ2, one_mul]
      unfold axisStep A_sw; dsimp only
      rw [hupd_swap12_1, hupd_swap12_1]
    rcases hbr_c with ⟨Δ, hΔ, hcomp⟩ | hshrink | hgrow
    · refine refute_I1 A_sw hA_sw ha_sw hc_strict1 (Or.inl ⟨Δ, hΔ, fun x t ht => ?_⟩)
      rw [hst_sw]; exact hcomp (fun i => x (swap12 i)) ⟨t, by omega⟩ ht
    · refine refute_I2 A_sw hA_sw ha_sw hc_strict1 (fun x x' t ht1 ht2 => ?_)
      rw [hst_sw, hst_sw]; exact hshrink (fun i => x (swap12 i)) (fun i => x' (swap12 i))
        ⟨t, by omega⟩ ht1 ht2
    · refine refute_I1 A_sw hA_sw ha_sw hc_strict1 (Or.inr (fun x x' t ht1 ht2 => ?_))
      rw [hst_sw, hst_sw]; exact hgrow (fun i => x (swap12 i)) (fun i => x' (swap12 i))
        ⟨t, by omega⟩ ht1 ht2

/-! ### Part 5: Master `Sym₂` Obstruction Theorem over Every `UltraTree` -/

/-- `Sym₂(ℝ)` obstruction: there is a finite `M_sym ≥ 2` with no order-embedding
`[M_sym]^3 → (Sym₂(ℝ), ⪯)`. -/
private lemma lem_4_2_sym2_obstruction_real :
    ∃ M_sym : ℕ, 2 ≤ M_sym ∧
      ¬ ∃ A : (Fin 3 → Fin M_sym) → Sym2 .real, IsSym2OrderEmbedding A := by
  by_contra h
  push Not at h
  have hAll : ∀ N : ℕ, ∃ A : (Fin 3 → Fin N) → Sym2 .real, IsSym2OrderEmbedding A := by
    intro N
    by_cases hN : 2 ≤ N
    · exact h N hN
    · obtain ⟨A₂, hA₂⟩ := h 2 (le_refl 2)
      let emb : Fin 3 → Fin N → Fin 2 := fun _ j => ⟨j.1, by omega⟩
      exact ⟨fun x => A₂ (fun i => emb i (x i)), hA₂.restrict emb (fun _ _ _ hlt => hlt)⟩
  obtain ⟨L, hL, hrefute⟩ := refute_infGrowingA
  obtain ⟨A_u, hEmb, hInf⟩ := step1_ultraReal hAll L hL
  exact hrefute UltraTree.ultraReal A_u hEmb hInf

/-- **Lemma 4.2(1) (`lem:sym2`):** There exists a finite integer `M_sym ≥ 2` such that over
every `T : UltraTree`, there is no order-embedding `A : [M_sym]^3 → (Sym₂(T), ⪯)`. -/
theorem lem_4_2_sym2_obstruction :
    ∃ M_sym : ℕ, 2 ≤ M_sym ∧ ∀ (T : UltraTree),
      ¬ ∃ A : (Fin 3 → Fin M_sym) → Sym2 T, IsSym2OrderEmbedding A := by
  obtain ⟨M_sym, hM, hReal⟩ := lem_4_2_sym2_obstruction_real
  refine ⟨M_sym, hM, fun T => ?_⟩
  induction T with
  | real => exact hReal
  | ultra F U ih =>
    rintro ⟨A, hA⟩
    let An : ∀ n, (Fin 3 → Fin M_sym) → Sym2 (F n) := fun n x =>
      ⟨repU (A x).a n, repU (A x).b n, repU (A x).c n⟩
    have hpair : ∀ p : (Fin 3 → Fin M_sym) × (Fin 3 → Fin M_sym),
        ∀ᶠ n in (U : Filter ℕ), p.1 ≤ p.2 ↔ (An n p.1).le (An n p.2) := by
      rintro ⟨x, y⟩
      by_cases hxy : x ≤ y
      · have hle := (hA x y).mp hxy
        have ha : ∀ᶠ n in (U : Filter ℕ), repU (A x).a n ≤ repU (A y).a n := by
          have h1 := hle.1
          rw [← mkU_repU (A x).a, ← mkU_repU (A y).a, mkU_le_iff] at h1
          exact h1
        have hc : ∀ᶠ n in (U : Filter ℕ), repU (A x).c n ≤ repU (A y).c n := by
          have h1 := hle.2.1
          rw [← mkU_repU (A x).c, ← mkU_repU (A y).c, mkU_le_iff] at h1
          exact h1
        have hd : ∀ᶠ n in (U : Filter ℕ),
            (repU (A y).b n - repU (A x).b n) ^ 2 ≤
              (repU (A y).a n - repU (A x).a n) * (repU (A y).c n - repU (A x).c n) := by
          have h1 := hle.2.2
          rw [← mkU_repU (A y).b, ← mkU_repU (A x).b, ← mkU_repU (A y).a, ← mkU_repU (A x).a,
            ← mkU_repU (A y).c, ← mkU_repU (A x).c] at h1
          simpa only [mkU_sub, mkU_pow, mkU_mul, mkU_le_iff] using h1
        exact (ha.and (hc.and hd)).mono fun n ⟨h1, h2, h3⟩ =>
          ⟨fun _ => ⟨h1, h2, h3⟩, fun _ => hxy⟩
      · have hnot : ¬ (A x).le (A y) := fun h => hxy ((hA x y).mpr h)
        have hor : (A y).a < (A x).a ∨ (A y).c < (A x).c ∨
            ((A y).a - (A x).a) * ((A y).c - (A x).c) < ((A y).b - (A x).b) ^ 2 := by
          unfold Sym2.le at hnot
          by_contra hno; push Not at hno
          exact hnot ⟨hno.1, hno.2.1, hno.2.2⟩
        rcases hor with ha | hc | hd
        · have ha' : ∀ᶠ n in (U : Filter ℕ), repU (A y).a n < repU (A x).a n := by
            rw [← mkU_repU (A y).a, ← mkU_repU (A x).a, mkU_lt_iff] at ha
            exact ha
          exact ha'.mono fun n hn =>
            ⟨fun h => absurd h hxy, fun hle => absurd hle.1 (not_le_of_gt hn)⟩
        · have hc' : ∀ᶠ n in (U : Filter ℕ), repU (A y).c n < repU (A x).c n := by
            rw [← mkU_repU (A y).c, ← mkU_repU (A x).c, mkU_lt_iff] at hc
            exact hc
          exact hc'.mono fun n hn =>
            ⟨fun h => absurd h hxy, fun hle => absurd hle.2.1 (not_le_of_gt hn)⟩
        · have hd' : ∀ᶠ n in (U : Filter ℕ),
              (repU (A y).a n - repU (A x).a n) * (repU (A y).c n - repU (A x).c n) <
                (repU (A y).b n - repU (A x).b n) ^ 2 := by
            rw [← mkU_repU (A y).b, ← mkU_repU (A x).b, ← mkU_repU (A y).a, ← mkU_repU (A x).a,
              ← mkU_repU (A y).c, ← mkU_repU (A x).c] at hd
            simpa only [mkU_sub, mkU_pow, mkU_mul, mkU_lt_iff] using hd
          exact hd'.mono fun n hn =>
            ⟨fun h => absurd h hxy, fun hle => absurd hle.2.2 (not_le_of_gt hn)⟩
    obtain ⟨n, hn⟩ := (eventually_forall_fintype hpair).exists
    exact ih n ⟨An n, fun x y => hn (x, y)⟩

end EllipseOrders
