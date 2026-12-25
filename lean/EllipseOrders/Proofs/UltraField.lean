module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.ProductRamsey
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Iterated Real Ultraproducts (`UltraTree`), Standard Part, and Transferred Combinatorics

Universe-free (`Type 0`) infrastructure for iterated real ultraproducts covering:
- `ℝ` (depth 0),
- `K = ℝ^ℕ / 𝒰` (`ultraReal`, depth 1),
- `K* = K^ℕ / 𝒰` (`ultraHyper`, depth 2), and
- heterogeneous countable ultraproducts `(∏_n K_n) / 𝒰` (used in Stage 1 of Theorem 4.2).

Zero custom axioms (`[propext, Classical.choice, Quot.sound]` only) and zero Tarski--Seidenberg
dependency: every quantitative `ℝ`-theorem lifts coordinatewise by structural induction on
`UltraTree`, and finite-grid statements pull back to `ℝ` via `Filter.Eventually`.
-/

namespace EllipseOrders

open Filter

/-! ### Part 1: Ultrafilter Helpers and `defaultUltra` -/

/-- A fixed nonprincipal ultrafilter on `ℕ` extending `Filter.atTop`. -/
noncomputable def defaultUltra : Ultrafilter ℕ :=
  Classical.choose (Ultrafilter.exists_le (Filter.atTop : Filter ℕ))

lemma defaultUltra_le_atTop : (defaultUltra : Filter ℕ) ≤ Filter.atTop :=
  Classical.choose_spec (Ultrafilter.exists_le (Filter.atTop : Filter ℕ))

lemma eventually_defaultUltra_of_forall_ge {P : ℕ → Prop} (N : ℕ) (h : ∀ n ≥ N, P n) :
    ∀ᶠ n in (defaultUltra : Filter ℕ), P n :=
  defaultUltra_le_atTop (Filter.eventually_atTop.2 ⟨N, h⟩)

/-- Finite pigeonhole for ultrafilters: if `∀ᶠ n in U, ∃ i ∈ s, P n i` for a `Finset s`,
then some single `i ∈ s` works for `∀ᶠ n in U`. -/
lemma eventually_exists_finset {ι : Type*} {U : Ultrafilter ℕ} {P : ℕ → ι → Prop}
    (s : Finset ι) (h : ∀ᶠ n in (U : Filter ℕ), ∃ i ∈ s, P n i) :
    ∃ i ∈ s, ∀ᶠ n in (U : Filter ℕ), P n i := by
  classical
  induction s using Finset.induction with
  | empty =>
    exfalso
    have hfalse : ∀ᶠ _n in (U : Filter ℕ), False :=
      h.mono fun _ ⟨_, hi, _⟩ => Finset.notMem_empty _ hi
    exact (Filter.eventually_false_iff_eq_bot.1 hfalse |> U.neBot.ne)
  | insert a s ha ih =>
    have hor : ∀ᶠ n in (U : Filter ℕ), P n a ∨ ∃ i ∈ s, P n i :=
      h.mono fun n ⟨i, hi, hp⟩ => by
        rcases Finset.mem_insert.1 hi with rfl | his
        · exact Or.inl hp
        · exact Or.inr ⟨i, his, hp⟩
    rcases (Ultrafilter.eventually_or.1 hor) with ha' | hs'
    · exact ⟨a, Finset.mem_insert_self a s, ha'⟩
    · rcases ih hs' with ⟨i, his, hi⟩
      exact ⟨i, Finset.mem_insert_of_mem his, hi⟩

/-- Finite choice for ultrafilters over any `Fintype`. -/
lemma eventually_exists_fintype {ι : Type*} [Fintype ι] {U : Ultrafilter ℕ} {P : ℕ → ι → Prop}
    (h : ∀ᶠ n in (U : Filter ℕ), ∃ i : ι, P n i) :
    ∃ i : ι, ∀ᶠ n in (U : Filter ℕ), P n i := by
  have h' : ∀ᶠ n in (U : Filter ℕ), ∃ i ∈ (Finset.univ : Finset ι), P n i :=
    h.mono fun n ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩
  rcases eventually_exists_finset Finset.univ h' with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

/-- Finite intersection of `Eventually` predicates over any `Fintype`. -/
lemma eventually_forall_fintype {ι : Type*} [Fintype ι] {U : Ultrafilter ℕ} {P : ℕ → ι → Prop}
    (h : ∀ i : ι, ∀ᶠ n in (U : Filter ℕ), P n i) :
    ∀ᶠ n in (U : Filter ℕ), ∀ i : ι, P n i :=
  Filter.eventually_all.2 h

/-! ### Part 2: Generic Ultraproduct `UltraProd α U` of Ordered Fields -/

/-- Coordinatewise `U`-equality setoid on `∀ n : ℕ, α n`. -/
def ultraSetoid (α : ℕ → Type) (U : Ultrafilter ℕ) : Setoid (∀ n, α n) where
  r f g := ∀ᶠ n in (U : Filter ℕ), f n = g n
  iseqv :=
    { refl := fun _ => Filter.Eventually.of_forall fun _ => rfl
      symm := fun h => h.mono fun _ hn => hn.symm
      trans := fun h1 h2 => (h1.and h2).mono fun _ ⟨e1, e2⟩ => e1.trans e2 }

/-- Dependent ultraproduct `(∏_n α n) / U` living in `Type 0`. -/
def UltraProd (α : ℕ → Type) (U : Ultrafilter ℕ) : Type :=
  Quotient (ultraSetoid α U)

namespace UltraProd

variable {α : ℕ → Type} {U : Ultrafilter ℕ}

/-- Quotient constructor for `UltraProd`. -/
def mk (f : ∀ n, α n) : UltraProd α U :=
  Quotient.mk (ultraSetoid α U) f

/-- Canonical representative of an element of `UltraProd`. -/
noncomputable def rep (x : UltraProd α U) : ∀ n, α n :=
  Quotient.out x

@[simp] lemma mk_rep (x : UltraProd α U) : mk (U := U) x.rep = x :=
  Quotient.out_eq x

lemma exists_mk (x : UltraProd α U) : ∃ f : ∀ n, α n, mk (U := U) f = x :=
  ⟨x.rep, mk_rep x⟩

lemma mk_eq_mk_iff {f g : ∀ n, α n} :
    (mk (U := U) f = mk (U := U) g) ↔ ∀ᶠ n in (U : Filter ℕ), f n = g n :=
  Quotient.eq (r := ultraSetoid α U)

lemma rep_mk (f : ∀ n, α n) :
    ∀ᶠ n in (U : Filter ℕ), (mk (U := U) f).rep n = f n :=
  mk_eq_mk_iff.1 (mk_rep (mk f))

/-- Lift a coordinatewise unary map `∀ n, α n → β n` to `UltraProd`. -/
def map {β : ℕ → Type} (F : ∀ n, α n → β n) : UltraProd α U → UltraProd β U :=
  Quotient.lift (fun f => mk (fun n => F n (f n))) fun _ _ h =>
    mk_eq_mk_iff.2 (h.mono fun n hn => by rw [hn])

@[simp] lemma map_mk {β : ℕ → Type} (F : ∀ n, α n → β n) (f : ∀ n, α n) :
    map (U := U) F (mk f) = mk (fun n => F n (f n)) := rfl

/-- Lift a coordinatewise binary map `∀ n, α n → β n → γ n` to `UltraProd`. -/
def map₂ {β γ : ℕ → Type} (F : ∀ n, α n → β n → γ n) :
    UltraProd α U → UltraProd β U → UltraProd γ U :=
  Quotient.lift₂ (fun f g => mk (fun n => F n (f n) (g n))) fun _ _ _ _ h1 h2 =>
    mk_eq_mk_iff.2 ((h1.and h2).mono fun n ⟨e1, e2⟩ => by rw [e1, e2])

@[simp] lemma map₂_mk {β γ : ℕ → Type} (F : ∀ n, α n → β n → γ n)
    (f : ∀ n, α n) (g : ∀ n, β n) :
    map₂ (U := U) F (mk f) (mk g) = mk (fun n => F n (f n) (g n)) := rfl

/-- Lift a coordinatewise binary relation to `UltraProd`. -/
def rel₂ {β : ℕ → Type} (R : ∀ n, α n → β n → Prop) :
    UltraProd α U → UltraProd β U → Prop :=
  Quotient.lift₂ (fun f g => ∀ᶠ n in (U : Filter ℕ), R n (f n) (g n)) fun _ _ _ _ h1 h2 =>
    propext ⟨fun hr => (hr.and (h1.and h2)).mono fun n ⟨h, e1, e2⟩ => by rwa [← e1, ← e2],
             fun hr => (hr.and (h1.and h2)).mono fun n ⟨h, e1, e2⟩ => by rwa [e1, e2]⟩

@[simp] lemma rel₂_mk {β : ℕ → Type} (R : ∀ n, α n → β n → Prop)
    (f : ∀ n, α n) (g : ∀ n, β n) :
    rel₂ (U := U) R (mk f) (mk g) ↔ ∀ᶠ n in (U : Filter ℕ), R n (f n) (g n) := Iff.rfl

section FieldInstances

variable [∀ n, Field (α n)]

instance instZero : Zero (UltraProd α U) := ⟨mk (fun _ => 0)⟩
instance instOne : One (UltraProd α U) := ⟨mk (fun _ => 1)⟩
instance instAdd : Add (UltraProd α U) := ⟨map₂ (fun _ a b => a + b)⟩
instance instSub : Sub (UltraProd α U) := ⟨map₂ (fun _ a b => a - b)⟩
instance instNeg : Neg (UltraProd α U) := ⟨map (fun _ a => -a)⟩
instance instMul : Mul (UltraProd α U) := ⟨map₂ (fun _ a b => a * b)⟩
instance instInv : Inv (UltraProd α U) := ⟨map (fun _ a => a⁻¹)⟩
instance instDiv : Div (UltraProd α U) := ⟨map₂ (fun _ a b => a / b)⟩

@[simp] lemma zero_def : (0 : UltraProd α U) = mk (fun _ => 0) := rfl
@[simp] lemma one_def : (1 : UltraProd α U) = mk (fun _ => 1) := rfl
@[simp] lemma mk_add (f g : ∀ n, α n) : mk (U := U) f + mk g = mk (fun n => f n + g n) := rfl
@[simp] lemma mk_sub (f g : ∀ n, α n) : mk (U := U) f - mk g = mk (fun n => f n - g n) := rfl
@[simp] lemma mk_neg (f : ∀ n, α n) : -(mk (U := U) f) = mk (fun n => -f n) := rfl
@[simp] lemma mk_mul (f g : ∀ n, α n) : mk (U := U) f * mk g = mk (fun n => f n * g n) := rfl
@[simp] lemma mk_inv (f : ∀ n, α n) : (mk (U := U) f)⁻¹ = mk (fun n => (f n)⁻¹) := rfl
@[simp] lemma mk_div (f g : ∀ n, α n) : mk (U := U) f / mk g = mk (fun n => f n / g n) := rfl

noncomputable instance instCommRing : CommRing (UltraProd α U) where
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun f g h => mk_eq_mk_iff.2 ?_
    exact Filter.Eventually.of_forall fun n => add_assoc (f n) (g n) (h n)
  zero_add a := by
    refine Quotient.inductionOn a fun f => mk_eq_mk_iff.2 ?_
    exact Filter.Eventually.of_forall fun n => zero_add (f n)
  add_zero a := by
    refine Quotient.inductionOn a fun f => mk_eq_mk_iff.2 ?_
    exact Filter.Eventually.of_forall fun n => add_zero (f n)
  add_comm a b := by
    refine Quotient.inductionOn₂ a b fun f g => mk_eq_mk_iff.2 ?_
    exact Filter.Eventually.of_forall fun n => add_comm (f n) (g n)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    refine Quotient.inductionOn a fun f => mk_eq_mk_iff.2 ?_
    exact Filter.Eventually.of_forall fun n => neg_add_cancel (f n)
  sub_eq_add_neg a b := by
    refine Quotient.inductionOn₂ a b fun f g => mk_eq_mk_iff.2 ?_
    exact Filter.Eventually.of_forall fun n => sub_eq_add_neg (f n) (g n)
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun f g h => mk_eq_mk_iff.2 ?_
    exact Filter.Eventually.of_forall fun n => mul_assoc (f n) (g n) (h n)
  zero_mul a := by
    refine Quotient.inductionOn a fun f => mk_eq_mk_iff.2 ?_
    exact Filter.Eventually.of_forall fun n => zero_mul (f n)
  mul_zero a := by
    refine Quotient.inductionOn a fun f => mk_eq_mk_iff.2 ?_
    exact Filter.Eventually.of_forall fun n => mul_zero (f n)
  one_mul a := by
    refine Quotient.inductionOn a fun f => mk_eq_mk_iff.2 ?_
    exact Filter.Eventually.of_forall fun n => one_mul (f n)
  mul_one a := by
    refine Quotient.inductionOn a fun f => mk_eq_mk_iff.2 ?_
    exact Filter.Eventually.of_forall fun n => mul_one (f n)
  left_distrib a b c := by
    refine Quotient.inductionOn₃ a b c fun f g h => mk_eq_mk_iff.2 ?_
    exact Filter.Eventually.of_forall fun n => left_distrib (f n) (g n) (h n)
  right_distrib a b c := by
    refine Quotient.inductionOn₃ a b c fun f g h => mk_eq_mk_iff.2 ?_
    exact Filter.Eventually.of_forall fun n => right_distrib (f n) (g n) (h n)
  mul_comm a b := by
    refine Quotient.inductionOn₂ a b fun f g => mk_eq_mk_iff.2 ?_
    exact Filter.Eventually.of_forall fun n => mul_comm (f n) (g n)

@[simp] lemma mk_natCast (k : ℕ) : (k : UltraProd α U) = mk (fun n => (k : α n)) := by
  induction k with
  | zero => simp [zero_def]
  | succ k ih =>
    simp only [Nat.cast_succ, ih, one_def, mk_add]

@[simp] lemma mk_intCast (k : ℤ) : (k : UltraProd α U) = mk (fun n => (k : α n)) := by
  cases k with
  | ofNat m => simp [mk_natCast]
  | negSucc m =>
    simp only [Int.cast_negSucc, mk_natCast, mk_neg]

@[simp] lemma mk_pow (f : ∀ n, α n) (k : ℕ) :
    (mk (U := U) f) ^ k = mk (fun n => (f n) ^ k) := by
  induction k with
  | zero => simp [one_def]
  | succ k ih =>
    simp only [pow_succ, ih, mk_mul]

noncomputable instance instField : Field (UltraProd α U) where
  exists_pair_ne := ⟨0, 1, fun h => by
    have h01 : ∀ᶠ n in (U : Filter ℕ), (0 : α n) = 1 := mk_eq_mk_iff.1 h
    have hfalse : ∀ᶠ _n in (U : Filter ℕ), False := h01.mono fun n hn => zero_ne_one hn
    exact U.neBot.ne (Filter.eventually_false_iff_eq_bot.1 hfalse)⟩
  div_eq_mul_inv a b := by
    refine Quotient.inductionOn₂ a b fun f g => mk_eq_mk_iff.2 ?_
    exact Filter.Eventually.of_forall fun n => div_eq_mul_inv (f n) (g n)
  mul_inv_cancel a ha := by
    refine Quotient.inductionOn a (fun f hf => ?_) ha
    have hne : ∀ᶠ n in (U : Filter ℕ), f n ≠ 0 :=
      Ultrafilter.eventually_not.2 fun heq => hf (mk_eq_mk_iff.2 heq)
    exact mk_eq_mk_iff.2 (hne.mono fun n hn => mul_inv_cancel₀ hn)
  inv_zero := mk_eq_mk_iff.2 (Filter.Eventually.of_forall fun _ => inv_zero)
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

@[simp] lemma mk_ratCast (q : ℚ) : (q : UltraProd α U) = mk (fun n => (q : α n)) := by
  rw [Rat.cast_def, mk_intCast, mk_natCast, mk_div]
  exact mk_eq_mk_iff.2 (Filter.Eventually.of_forall fun n => (Rat.cast_def q).symm)

end FieldInstances

section LinearOrderInstances

variable [∀ n, LinearOrder (α n)]

instance instLE : LE (UltraProd α U) := ⟨rel₂ (fun _ a b => a ≤ b)⟩
instance instLT : LT (UltraProd α U) := ⟨rel₂ (fun _ a b => a < b)⟩

@[simp] lemma mk_le_mk_iff {f g : ∀ n, α n} :
    (mk (U := U) f ≤ mk (U := U) g) ↔ ∀ᶠ n in (U : Filter ℕ), f n ≤ g n := Iff.rfl

@[simp] lemma mk_lt_mk_iff {f g : ∀ n, α n} :
    (mk (U := U) f < mk (U := U) g) ↔ ∀ᶠ n in (U : Filter ℕ), f n < g n := Iff.rfl

noncomputable instance instLinearOrder : LinearOrder (UltraProd α U) where
  le_refl a := Quotient.inductionOn a fun f => Filter.Eventually.of_forall fun n => le_refl (f n)
  le_trans a b c := Quotient.inductionOn₃ a b c fun f g h h1 h2 =>
    (h1.and h2).mono fun n ⟨e1, e2⟩ => le_trans e1 e2
  le_antisymm a b := Quotient.inductionOn₂ a b fun f g h1 h2 =>
    mk_eq_mk_iff.2 ((h1.and h2).mono fun n ⟨e1, e2⟩ => le_antisymm e1 e2)
  lt_iff_le_not_ge a b := Quotient.inductionOn₂ a b fun f g => by
    change (∀ᶠ n in (U : Filter ℕ), f n < g n) ↔
      (∀ᶠ n in (U : Filter ℕ), f n ≤ g n) ∧ ¬ (∀ᶠ n in (U : Filter ℕ), g n ≤ f n)
    rw [← Ultrafilter.eventually_not, ← Filter.eventually_and]
    exact ⟨fun h => h.mono fun n hn => lt_iff_le_not_ge.1 hn,
           fun h => h.mono fun n hn => lt_iff_le_not_ge.2 hn⟩
  le_total a b := Quotient.inductionOn₂ a b fun f g =>
    Ultrafilter.eventually_or.1 (Filter.Eventually.of_forall fun n => le_total (f n) (g n))
  toDecidableLE := Classical.decRel _
  toDecidableEq := Classical.decEq _
  toDecidableLT := Classical.decRel _

@[simp] lemma mk_max (f g : ∀ n, α n) :
    max (mk (U := U) f) (mk (U := U) g) = mk (fun n => max (f n) (g n)) := by
  by_cases h : mk (U := U) f ≤ mk g
  · rw [max_eq_right h]
    exact mk_eq_mk_iff.2 (h.mono fun n hn => (max_eq_right hn).symm)
  · have h' : mk (U := U) g ≤ mk f := le_of_not_ge h
    rw [max_eq_left h']
    exact mk_eq_mk_iff.2 (h'.mono fun n hn => (max_eq_left hn).symm)

@[simp] lemma mk_min (f g : ∀ n, α n) :
    min (mk (U := U) f) (mk (U := U) g) = mk (fun n => min (f n) (g n)) := by
  by_cases h : mk (U := U) f ≤ mk g
  · rw [min_eq_left h]
    exact mk_eq_mk_iff.2 (h.mono fun n hn => (min_eq_left hn).symm)
  · have h' : mk (U := U) g ≤ mk f := le_of_not_ge h
    rw [min_eq_right h']
    exact mk_eq_mk_iff.2 (h'.mono fun n hn => (min_eq_right hn).symm)

end LinearOrderInstances

section OrderedRingInstances

variable [∀ n, Field (α n)] [∀ n, LinearOrder (α n)] [∀ n, IsStrictOrderedRing (α n)]

noncomputable instance instIsStrictOrderedRing : IsStrictOrderedRing (UltraProd α U) where
  add_le_add_left a b hab c := by
    refine Quotient.inductionOn₃ a b c (fun f g h hfg => ?_) hab
    exact hfg.mono fun n hn => add_le_add_left hn (h n)
  le_of_add_le_add_left a b c hab := by
    refine Quotient.inductionOn₃ a b c (fun f g h hfg => ?_) hab
    exact hfg.mono fun n hn => le_of_add_le_add_left hn
  zero_le_one := Filter.Eventually.of_forall fun _ => zero_le_one
  mul_lt_mul_of_pos_left a ha b c hbc := by
    refine Quotient.inductionOn₃ a b c (fun f g h hf hgh => ?_) ha hbc
    exact (hf.and hgh).mono fun n ⟨hn1, hn2⟩ => mul_lt_mul_of_pos_left hn2 hn1
  mul_lt_mul_of_pos_right a ha b c hbc := by
    refine Quotient.inductionOn₃ a b c (fun f g h hf hgh => ?_) ha hbc
    exact (hf.and hgh).mono fun n ⟨hn1, hn2⟩ => mul_lt_mul_of_pos_right hn2 hn1

@[simp] lemma mk_abs (f : ∀ n, α n) :
    |(mk (U := U) f)| = mk (fun n => |f n|) := by
  by_cases h : (0 : UltraProd α U) ≤ mk f
  · rw [abs_of_nonneg h]
    exact mk_eq_mk_iff.2 (h.mono fun n hn => (abs_of_nonneg hn).symm)
  · have hlt : mk (U := U) f ≤ 0 := le_of_not_ge h
    rw [abs_of_nonpos hlt]
    exact mk_eq_mk_iff.2 (hlt.mono fun n hn => (abs_of_nonpos hn).symm)

end OrderedRingInstances

end UltraProd

/-! ### Part 3: `UltraTree` Hierarchy (`ℝ`, `K = ℝ^ℕ/𝒰`, `K* = K^ℕ/𝒰`, Heterogeneous `∏_n K_n/𝒰`) -/

/-- Universe-`0` tree of iterated real ultraproducts. -/
inductive UltraTree : Type where
  | real : UltraTree
  | ultra : (ℕ → UltraTree) → Ultrafilter ℕ → UltraTree

namespace UltraTree

/-- Underlying `Type 0` carrier field of an `UltraTree`. -/
def carrier : UltraTree → Type
  | .real => ℝ
  | .ultra F U => UltraProd (fun n => (F n).carrier) U

/-- Canonical depth-1 real ultrapower `K = ℝ^ℕ / 𝒰`. -/
noncomputable def ultraReal : UltraTree :=
  .ultra (fun _ => .real) defaultUltra

/-- Canonical depth-2 iterated real ultrapower `K* = K^ℕ / 𝒰`. -/
noncomputable def ultraHyper : UltraTree :=
  .ultra (fun _ => ultraReal) defaultUltra

/-- Homogeneous ultrapower `T^ℕ / 𝒰` of any `UltraTree`. -/
noncomputable def ultrapower (T : UltraTree) : UltraTree :=
  .ultra (fun _ => T) defaultUltra

noncomputable instance instField : (T : UltraTree) → Field T.carrier
  | .real => inferInstanceAs (Field ℝ)
  | .ultra F U =>
      letI : ∀ n, Field (F n).carrier := fun n => instField (F n)
      UltraProd.instField (U := U)

noncomputable instance instLinearOrder : (T : UltraTree) → LinearOrder T.carrier
  | .real => inferInstanceAs (LinearOrder ℝ)
  | .ultra F U =>
      letI : ∀ n, LinearOrder (F n).carrier := fun n => instLinearOrder (F n)
      UltraProd.instLinearOrder (U := U)

noncomputable instance instIsStrictOrderedRing : (T : UltraTree) → IsStrictOrderedRing T.carrier
  | .real => inferInstanceAs (IsStrictOrderedRing ℝ)
  | .ultra F U =>
      letI : ∀ n, Field (F n).carrier := fun n => instField (F n)
      letI : ∀ n, LinearOrder (F n).carrier := fun n => instLinearOrder (F n)
      letI : ∀ n, IsStrictOrderedRing (F n).carrier := fun n => instIsStrictOrderedRing (F n)
      UltraProd.instIsStrictOrderedRing (U := U)

/-- Typed constructor into `(UltraTree.ultra F U).carrier` avoiding `UltraProd` unfolding friction. -/
def mkU {F : ℕ → UltraTree} {U : Ultrafilter ℕ} (f : ∀ n, (F n).carrier) :
    (UltraTree.ultra F U).carrier :=
  UltraProd.mk (U := U) f

/-- Typed representative of an element of `(UltraTree.ultra F U).carrier`. -/
noncomputable def repU {F : ℕ → UltraTree} {U : Ultrafilter ℕ}
    (x : (UltraTree.ultra F U).carrier) : ∀ n, (F n).carrier :=
  UltraProd.rep x

@[simp] lemma mkU_repU {F : ℕ → UltraTree} {U : Ultrafilter ℕ}
    (x : (UltraTree.ultra F U).carrier) : mkU (repU x) = x :=
  UltraProd.mk_rep x

lemma exists_mkU {F : ℕ → UltraTree} {U : Ultrafilter ℕ}
    (x : (UltraTree.ultra F U).carrier) :
    ∃ f : ∀ n, (F n).carrier, mkU (U := U) f = x :=
  ⟨repU x, mkU_repU x⟩

@[simp] lemma mkU_eq_iff {F : ℕ → UltraTree} {U : Ultrafilter ℕ}
    {f g : ∀ n, (F n).carrier} :
    mkU (U := U) f = mkU (U := U) g ↔ ∀ᶠ n in (U : Filter ℕ), f n = g n :=
  UltraProd.mk_eq_mk_iff

@[simp] lemma mkU_le_iff {F : ℕ → UltraTree} {U : Ultrafilter ℕ}
    {f g : ∀ n, (F n).carrier} :
    mkU (U := U) f ≤ mkU (U := U) g ↔ ∀ᶠ n in (U : Filter ℕ), f n ≤ g n :=
  UltraProd.mk_le_mk_iff

@[simp] lemma mkU_lt_iff {F : ℕ → UltraTree} {U : Ultrafilter ℕ}
    {f g : ∀ n, (F n).carrier} :
    mkU (U := U) f < mkU (U := U) g ↔ ∀ᶠ n in (U : Filter ℕ), f n < g n :=
  UltraProd.mk_lt_mk_iff

@[simp] lemma mkU_zero {F : ℕ → UltraTree} {U : Ultrafilter ℕ} :
    (0 : (UltraTree.ultra F U).carrier) = mkU (U := U) (fun _ => 0) := rfl

@[simp] lemma mkU_one {F : ℕ → UltraTree} {U : Ultrafilter ℕ} :
    (1 : (UltraTree.ultra F U).carrier) = mkU (U := U) (fun _ => 1) := rfl

@[simp] lemma mkU_add {F : ℕ → UltraTree} {U : Ultrafilter ℕ} (f g : ∀ n, (F n).carrier) :
    mkU (U := U) f + mkU (U := U) g = mkU (fun n => f n + g n) := rfl

@[simp] lemma mkU_sub {F : ℕ → UltraTree} {U : Ultrafilter ℕ} (f g : ∀ n, (F n).carrier) :
    mkU (U := U) f - mkU (U := U) g = mkU (fun n => f n - g n) := rfl

@[simp] lemma mkU_neg {F : ℕ → UltraTree} {U : Ultrafilter ℕ} (f : ∀ n, (F n).carrier) :
    -(mkU (U := U) f) = mkU (fun n => -f n) := rfl

@[simp] lemma mkU_mul {F : ℕ → UltraTree} {U : Ultrafilter ℕ} (f g : ∀ n, (F n).carrier) :
    mkU (U := U) f * mkU (U := U) g = mkU (fun n => f n * g n) := rfl

@[simp] lemma mkU_inv {F : ℕ → UltraTree} {U : Ultrafilter ℕ} (f : ∀ n, (F n).carrier) :
    (mkU (U := U) f)⁻¹ = mkU (fun n => (f n)⁻¹) := rfl

@[simp] lemma mkU_div {F : ℕ → UltraTree} {U : Ultrafilter ℕ} (f g : ∀ n, (F n).carrier) :
    mkU (U := U) f / mkU (U := U) g = mkU (fun n => f n / g n) := rfl

@[simp] lemma mkU_pow {F : ℕ → UltraTree} {U : Ultrafilter ℕ} (f : ∀ n, (F n).carrier) (k : ℕ) :
    (mkU (U := U) f) ^ k = mkU (fun n => (f n) ^ k) :=
  UltraProd.mk_pow f k

@[simp] lemma mkU_abs {F : ℕ → UltraTree} {U : Ultrafilter ℕ} (f : ∀ n, (F n).carrier) :
    |mkU (U := U) f| = mkU (fun n => |f n|) :=
  UltraProd.mk_abs f

@[simp] lemma mkU_natCast {F : ℕ → UltraTree} {U : Ultrafilter ℕ} (k : ℕ) :
    (k : (UltraTree.ultra F U).carrier) = mkU (U := U) (fun n => (k : (F n).carrier)) :=
  UltraProd.mk_natCast k

/-- Canonical ordered-field embedding `ℝ →+* T.carrier`. -/
noncomputable def ofReal : (T : UltraTree) → ℝ →+* T.carrier
  | .real => RingHom.id ℝ
  | .ultra F U =>
      { toFun := fun r => mkU (U := U) (fun n => ofReal (F n) r)
        map_one' := mkU_eq_iff.2 (Filter.Eventually.of_forall fun n => map_one (ofReal (F n)))
        map_mul' := fun x y => mkU_eq_iff.2
          (Filter.Eventually.of_forall fun n => map_mul (ofReal (F n)) x y)
        map_zero' := mkU_eq_iff.2 (Filter.Eventually.of_forall fun n => map_zero (ofReal (F n)))
        map_add' := fun x y => mkU_eq_iff.2
          (Filter.Eventually.of_forall fun n => map_add (ofReal (F n)) x y) }

@[simp] lemma ofReal_real (r : ℝ) : ofReal .real r = r := rfl

@[simp] lemma ofReal_ultra (F : ℕ → UltraTree) (U : Ultrafilter ℕ) (r : ℝ) :
    ofReal (.ultra F U) r = mkU (U := U) (fun n => ofReal (F n) r) := rfl

lemma ofReal_strictMono : (T : UltraTree) → StrictMono (ofReal T)
  | .real => fun _ _ h => h
  | .ultra F _U => fun _ _ h =>
      mkU_lt_iff.2 (Filter.Eventually.of_forall fun n => ofReal_strictMono (F n) h)

lemma ofReal_le_iff (T : UltraTree) {r s : ℝ} :
    ofReal T r ≤ ofReal T s ↔ r ≤ s :=
  (ofReal_strictMono T).le_iff_le

lemma ofReal_lt_iff (T : UltraTree) {r s : ℝ} :
    ofReal T r < ofReal T s ↔ r < s :=
  (ofReal_strictMono T).lt_iff_lt

lemma ofReal_inj (T : UltraTree) {r s : ℝ} :
    ofReal T r = ofReal T s ↔ r = s :=
  (ofReal_strictMono T).injective.eq_iff

lemma ofReal_abs (T : UltraTree) (r : ℝ) :
    ofReal T |r| = |ofReal T r| := by
  by_cases hr : 0 ≤ r
  · have h0 : 0 ≤ ofReal T r := by
      simpa [map_zero] using (ofReal_le_iff T).2 hr
    rw [abs_of_nonneg hr, abs_of_nonneg h0]
  · have hlt : r ≤ 0 := le_of_not_ge hr
    have h0 : ofReal T r ≤ 0 := by
      simpa [map_zero] using (ofReal_le_iff T).2 hlt
    rw [abs_of_nonpos hlt, map_neg, abs_of_nonpos h0]

@[simp] lemma ofReal_natCast (T : UltraTree) (k : ℕ) : ofReal T (k : ℝ) = (k : T.carrier) :=
  map_natCast (ofReal T) k

@[simp] lemma ofReal_intCast (T : UltraTree) (k : ℤ) : ofReal T (k : ℝ) = (k : T.carrier) :=
  map_intCast (ofReal T) k

@[simp] lemma ofReal_ratCast (T : UltraTree) (q : ℚ) : ofReal T (q : ℝ) = (q : T.carrier) :=
  map_ratCast (ofReal T) q

/-! ### Part 4: Coordinatewise Function Lifting (`sqrtU`, `sinU`, `cosU`, `arctanU`, `piU`) -/

/-- Lift any unary function `f : ℝ → ℝ` coordinatewise to every `T : UltraTree`. -/
noncomputable def lift1 (f : ℝ → ℝ) : (T : UltraTree) → T.carrier → T.carrier
  | .real, x => f x
  | .ultra F U, x => UltraProd.map (U := U) (fun n => lift1 f (F n)) x

@[simp] lemma lift1_real (f : ℝ → ℝ) (x : ℝ) : lift1 f .real x = f x := rfl

@[simp] lemma lift1_ultra (f : ℝ → ℝ) (F : ℕ → UltraTree) (U : Ultrafilter ℕ)
    (g : ∀ n, (F n).carrier) :
    lift1 f (.ultra F U) (mkU (U := U) g) = mkU (U := U) (fun n => lift1 f (F n) (g n)) := rfl

lemma lift1_ofReal (f : ℝ → ℝ) : (T : UltraTree) → ∀ r : ℝ,
    lift1 f T (ofReal T r) = ofReal T (f r)
  | .real, _ => rfl
  | .ultra F U, r => by
      simp only [ofReal_ultra, lift1_ultra, mkU_eq_iff]
      exact Filter.Eventually.of_forall fun n => lift1_ofReal f (F n) r

/-- Lift any binary function `f : ℝ → ℝ → ℝ` coordinatewise to every `T : UltraTree`. -/
noncomputable def lift2 (f : ℝ → ℝ → ℝ) : (T : UltraTree) → T.carrier → T.carrier → T.carrier
  | .real, x, y => f x y
  | .ultra F U, x, y => UltraProd.map₂ (U := U) (fun n => lift2 f (F n)) x y

@[simp] lemma lift2_real (f : ℝ → ℝ → ℝ) (x y : ℝ) : lift2 f .real x y = f x y := rfl

@[simp] lemma lift2_ultra (f : ℝ → ℝ → ℝ) (F : ℕ → UltraTree) (U : Ultrafilter ℕ)
    (g h : ∀ n, (F n).carrier) :
    lift2 f (.ultra F U) (mkU (U := U) g) (mkU (U := U) h) =
      mkU (U := U) (fun n => lift2 f (F n) (g n) (h n)) := rfl

/-- Lifted square root on `T.carrier`. -/
noncomputable def sqrtU (T : UltraTree) : T.carrier → T.carrier := lift1 Real.sqrt T

/-- Lifted sine on `T.carrier`. -/
noncomputable def sinU (T : UltraTree) : T.carrier → T.carrier := lift1 Real.sin T

/-- Lifted cosine on `T.carrier`. -/
noncomputable def cosU (T : UltraTree) : T.carrier → T.carrier := lift1 Real.cos T

/-- Lifted arctangent on `T.carrier`. -/
noncomputable def arctanU (T : UltraTree) : T.carrier → T.carrier := lift1 Real.arctan T

/-- Lifted `π` in `T.carrier`. -/
noncomputable def piU (T : UltraTree) : T.carrier := ofReal T Real.pi

@[simp] lemma sqrtU_ultra (F : ℕ → UltraTree) (U : Ultrafilter ℕ) (g : ∀ n, (F n).carrier) :
    sqrtU (.ultra F U) (mkU (U := U) g) = mkU (U := U) (fun n => sqrtU (F n) (g n)) := rfl

@[simp] lemma sinU_ultra (F : ℕ → UltraTree) (U : Ultrafilter ℕ) (g : ∀ n, (F n).carrier) :
    sinU (.ultra F U) (mkU (U := U) g) = mkU (U := U) (fun n => sinU (F n) (g n)) := rfl

@[simp] lemma cosU_ultra (F : ℕ → UltraTree) (U : Ultrafilter ℕ) (g : ∀ n, (F n).carrier) :
    cosU (.ultra F U) (mkU (U := U) g) = mkU (U := U) (fun n => cosU (F n) (g n)) := rfl

@[simp] lemma arctanU_ultra (F : ℕ → UltraTree) (U : Ultrafilter ℕ) (g : ∀ n, (F n).carrier) :
    arctanU (.ultra F U) (mkU (U := U) g) = mkU (U := U) (fun n => arctanU (F n) (g n)) := rfl

lemma sqrtU_nonneg : (T : UltraTree) → ∀ x : T.carrier, 0 ≤ sqrtU T x
  | .real, x => Real.sqrt_nonneg x
  | .ultra F U, x => by
      obtain ⟨f, rfl⟩ := exists_mkU x
      rw [mkU_zero, sqrtU_ultra, mkU_le_iff]
      exact Filter.Eventually.of_forall fun n => sqrtU_nonneg (F n) (f n)

lemma sqrtU_sq : (T : UltraTree) → ∀ {x : T.carrier}, 0 ≤ x → (sqrtU T x) ^ 2 = x
  | .real, _, hx => Real.sq_sqrt hx
  | .ultra F U, x, hx => by
      obtain ⟨f, rfl⟩ := exists_mkU x
      rw [mkU_zero, mkU_le_iff] at hx
      rw [sqrtU_ultra, mkU_pow, mkU_eq_iff]
      exact hx.mono fun n hn => sqrtU_sq (F n) hn

lemma sqrtU_mul_self (T : UltraTree) {x : T.carrier} (hx : 0 ≤ x) :
    sqrtU T x * sqrtU T x = x := by
  rw [← sq, sqrtU_sq T hx]

lemma sqrtU_sq_eq_abs : (T : UltraTree) → ∀ x : T.carrier, sqrtU T (x ^ 2) = |x|
  | .real, x => Real.sqrt_sq_eq_abs x
  | .ultra F U, x => by
      obtain ⟨f, rfl⟩ := exists_mkU x
      rw [mkU_pow, sqrtU_ultra, mkU_abs, mkU_eq_iff]
      exact Filter.Eventually.of_forall fun n => sqrtU_sq_eq_abs (F n) (f n)

lemma sqrtU_pos : (T : UltraTree) → ∀ {x : T.carrier}, 0 < x → 0 < sqrtU T x
  | .real, _, hx => Real.sqrt_pos.2 hx
  | .ultra F U, x, hx => by
      obtain ⟨f, rfl⟩ := exists_mkU x
      rw [mkU_zero, mkU_lt_iff] at hx
      rw [mkU_zero, sqrtU_ultra, mkU_lt_iff]
      exact hx.mono fun n hn => sqrtU_pos (F n) hn

lemma sqrtU_le_sqrtU : (T : UltraTree) → ∀ {x y : T.carrier}, x ≤ y → sqrtU T x ≤ sqrtU T y
  | .real, _, _, h => Real.sqrt_le_sqrt h
  | .ultra F U, x, y, h => by
      obtain ⟨f, rfl⟩ := exists_mkU x
      obtain ⟨g, rfl⟩ := exists_mkU y
      rw [mkU_le_iff] at h
      rw [sqrtU_ultra, sqrtU_ultra, mkU_le_iff]
      exact h.mono fun n hn => sqrtU_le_sqrtU (F n) hn

lemma sqrtU_mul : (T : UltraTree) → ∀ {x y : T.carrier}, 0 ≤ x →
    sqrtU T (x * y) = sqrtU T x * sqrtU T y
  | .real, _, _, hx => Real.sqrt_mul hx _
  | .ultra F U, x, y, hx => by
      obtain ⟨f, rfl⟩ := exists_mkU x
      obtain ⟨g, rfl⟩ := exists_mkU y
      rw [mkU_zero, mkU_le_iff] at hx
      rw [mkU_mul, sqrtU_ultra, sqrtU_ultra, sqrtU_ultra, mkU_mul, mkU_eq_iff]
      exact hx.mono fun n hn => sqrtU_mul (F n) hn

lemma sqrtU_div : (T : UltraTree) → ∀ {x y : T.carrier}, 0 ≤ x →
    sqrtU T (x / y) = sqrtU T x / sqrtU T y
  | .real, _, _, hx => Real.sqrt_div hx _
  | .ultra F U, x, y, hx => by
      obtain ⟨f, rfl⟩ := exists_mkU x
      obtain ⟨g, rfl⟩ := exists_mkU y
      rw [mkU_zero, mkU_le_iff] at hx
      rw [mkU_div, sqrtU_ultra, sqrtU_ultra, sqrtU_ultra, mkU_div, mkU_eq_iff]
      exact hx.mono fun n hn => sqrtU_div (F n) hn

lemma sqrtU_zero (T : UltraTree) : sqrtU T 0 = 0 := by
  simpa [sqrtU, Real.sqrt_zero, map_zero] using lift1_ofReal Real.sqrt T 0

lemma sqrtU_one (T : UltraTree) : sqrtU T 1 = 1 := by
  simpa [sqrtU, Real.sqrt_one, map_one] using lift1_ofReal Real.sqrt T 1

lemma piU_pos (T : UltraTree) : 0 < piU T := by
  simpa [piU, map_zero] using (ofReal_lt_iff T).2 Real.pi_pos

lemma sinU_sq_add_cosU_sq : (T : UltraTree) → ∀ θ : T.carrier,
    sinU T θ ^ 2 + cosU T θ ^ 2 = 1
  | .real, θ => Real.sin_sq_add_cos_sq θ
  | .ultra F U, θ => by
      obtain ⟨f, rfl⟩ := exists_mkU θ
      simp only [sinU_ultra, cosU_ultra, mkU_pow, mkU_add, mkU_one, mkU_eq_iff]
      exact Filter.Eventually.of_forall fun n => sinU_sq_add_cosU_sq (F n) (f n)

lemma cosU_sq_add_sinU_sq (T : UltraTree) (θ : T.carrier) :
    cosU T θ ^ 2 + sinU T θ ^ 2 = 1 := by
  rw [add_comm]; exact sinU_sq_add_cosU_sq T θ

lemma sinU_add : (T : UltraTree) → ∀ a b : T.carrier,
    sinU T (a + b) = sinU T a * cosU T b + cosU T a * sinU T b
  | .real, a, b => Real.sin_add a b
  | .ultra F U, a, b => by
      obtain ⟨f, rfl⟩ := exists_mkU a
      obtain ⟨g, rfl⟩ := exists_mkU b
      simp only [mkU_add, sinU_ultra, cosU_ultra, mkU_mul, mkU_eq_iff]
      exact Filter.Eventually.of_forall fun n => sinU_add (F n) (f n) (g n)

lemma cosU_add : (T : UltraTree) → ∀ a b : T.carrier,
    cosU T (a + b) = cosU T a * cosU T b - sinU T a * sinU T b
  | .real, a, b => Real.cos_add a b
  | .ultra F U, a, b => by
      obtain ⟨f, rfl⟩ := exists_mkU a
      obtain ⟨g, rfl⟩ := exists_mkU b
      simp only [mkU_add, sinU_ultra, cosU_ultra, mkU_mul, mkU_sub, mkU_eq_iff]
      exact Filter.Eventually.of_forall fun n => cosU_add (F n) (f n) (g n)

lemma sinU_neg : (T : UltraTree) → ∀ a : T.carrier, sinU T (-a) = -sinU T a
  | .real, a => Real.sin_neg a
  | .ultra F U, a => by
      obtain ⟨f, rfl⟩ := exists_mkU a
      simp only [mkU_neg, sinU_ultra, mkU_eq_iff]
      exact Filter.Eventually.of_forall fun n => sinU_neg (F n) (f n)

lemma cosU_neg : (T : UltraTree) → ∀ a : T.carrier, cosU T (-a) = cosU T a
  | .real, a => Real.cos_neg a
  | .ultra F U, a => by
      obtain ⟨f, rfl⟩ := exists_mkU a
      simp only [mkU_neg, cosU_ultra, mkU_eq_iff]
      exact Filter.Eventually.of_forall fun n => cosU_neg (F n) (f n)

lemma sinU_sub (T : UltraTree) (a b : T.carrier) :
    sinU T (a - b) = sinU T a * cosU T b - cosU T a * sinU T b := by
  rw [sub_eq_add_neg, sinU_add, cosU_neg, sinU_neg]; ring

lemma cosU_sub (T : UltraTree) (a b : T.carrier) :
    cosU T (a - b) = cosU T a * cosU T b + sinU T a * sinU T b := by
  rw [sub_eq_add_neg, cosU_add, cosU_neg, sinU_neg]; ring

lemma abs_sinU_le : (T : UltraTree) → ∀ a : T.carrier, |sinU T a| ≤ |a|
  | .real, a => Real.abs_sin_le_abs
  | .ultra F U, a => by
      obtain ⟨f, rfl⟩ := exists_mkU a
      simp only [sinU_ultra, mkU_abs, mkU_le_iff]
      exact Filter.Eventually.of_forall fun n => abs_sinU_le (F n) (f n)

lemma exists_cosU_sinU : (T : UltraTree) → ∀ u : T.carrier × T.carrier,
    u.1 ^ 2 + u.2 ^ 2 = 1 → ∃ θ : T.carrier, cosU T θ = u.1 ∧ sinU T θ = u.2
  | .real, u, hu => by
      let z : ℂ := ⟨u.1, u.2⟩
      have hu' : (u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2 = 1 := hu
      have hnorm : ‖z‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_apply]
        have h1 : z.re * z.re + z.im * z.im = 1 := by
          change (u.1 : ℝ) * u.1 + (u.2 : ℝ) * u.2 = 1
          nlinarith
        rw [h1, Real.sqrt_one]
      have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hnorm
      refine ⟨Complex.arg z, ?_, ?_⟩
      · have h := Complex.cos_arg hz0
        rw [hnorm, div_one] at h
        exact h
      · have h := Complex.sin_arg z
        rw [hnorm, div_one] at h
        exact h
  | .ultra F U, u, hu => by
      rcases u with ⟨u1, u2⟩
      obtain ⟨f1, rfl⟩ := exists_mkU u1
      obtain ⟨f2, rfl⟩ := exists_mkU u2
      have hsq : ∀ᶠ n in (U : Filter ℕ), (f1 n) ^ 2 + (f2 n) ^ 2 = 1 := by
        simpa only [mkU_pow, mkU_add, mkU_one, mkU_eq_iff] using hu
      classical
      let θn : ∀ n, (F n).carrier := fun n =>
        if hn : (f1 n) ^ 2 + (f2 n) ^ 2 = 1 then
          Classical.choose (exists_cosU_sinU (F n) (f1 n, f2 n) hn)
        else 0
      refine ⟨mkU θn, ?_, ?_⟩
      · rw [cosU_ultra, mkU_eq_iff]
        exact hsq.mono fun n hn => by
          simp only [θn, hn, ↓reduceDIte]
          exact (Classical.choose_spec (exists_cosU_sinU (F n) (f1 n, f2 n) hn)).1
      · rw [sinU_ultra, mkU_eq_iff]
        exact hsq.mono fun n hn => by
          simp only [θn, hn, ↓reduceDIte]
          exact (Classical.choose_spec (exists_cosU_sinU (F n) (f1 n, f2 n) hn)).2

/-! ### Part 5: Valuation Ring `IsFinite`, Maximal Ideal `IsInfinitesimal`, and Standard Part `st` -/

/-- `x ∈ O_T` (finite / bounded by a standard real). -/
def IsFinite {T : UltraTree} (x : T.carrier) : Prop :=
  ∃ M : ℝ, |x| ≤ ofReal T M

/-- `x ∈ m_T` (infinitesimal: smaller than every positive standard real). -/
def IsInfinitesimal {T : UltraTree} (x : T.carrier) : Prop :=
  ∀ ε : ℝ, 0 < ε → |x| ≤ ofReal T ε

/-- `x ∈ T \ O_T` (infinite: larger than every standard real). -/
def IsInfinite {T : UltraTree} (x : T.carrier) : Prop :=
  ∀ M : ℝ, ofReal T M < |x|

/-- `x ≪ y` (`y ≠ 0` and `x / y ∈ m_T`, equivalently `∀ C > 0, C * |x| ≤ |y|` and `y ≠ 0`). -/
def IsLittleO {T : UltraTree} (x y : T.carrier) : Prop :=
  y ≠ 0 ∧ IsInfinitesimal (x / y)

/-- `x ≲ y` (`∃ C > 0, |x| ≤ C * |y|`). -/
def IsBigO {T : UltraTree} (x y : T.carrier) : Prop :=
  ∃ C : ℝ, 0 < C ∧ |x| ≤ ofReal T C * |y|

/-- Standard part `st : T.carrier → ℝ` defined as `sSup {r : ℝ | ofReal T r ≤ x}`. -/
noncomputable def st (T : UltraTree) (x : T.carrier) : ℝ :=
  sSup {r : ℝ | ofReal T r ≤ x}

lemma isFinite_ofReal (T : UltraTree) (r : ℝ) : IsFinite (ofReal T r) :=
  ⟨|r|, by rw [← ofReal_abs]⟩

lemma isFinite_zero (T : UltraTree) : IsFinite (0 : T.carrier) :=
  ⟨0, by simp⟩

lemma isFinite_one (T : UltraTree) : IsFinite (1 : T.carrier) :=
  ⟨1, by simp⟩

lemma isInfinitesimal_zero (T : UltraTree) : IsInfinitesimal (0 : T.carrier) :=
  fun ε hε => by
    rw [abs_zero]
    exact le_of_lt (by simpa [map_zero] using (ofReal_lt_iff T).2 hε)

lemma IsInfinitesimal.isFinite {T : UltraTree} {x : T.carrier} (hx : IsInfinitesimal x) :
    IsFinite x :=
  ⟨1, hx 1 zero_lt_one⟩

lemma isInfinitesimal_iff_lt {T : UltraTree} {x : T.carrier} :
    IsInfinitesimal x ↔ ∀ ε : ℝ, 0 < ε → |x| < ofReal T ε := by
  constructor
  · intro h ε hε
    have h2 := h (ε / 2) (half_pos hε)
    have hlt : ofReal T (ε / 2) < ofReal T ε := (ofReal_lt_iff T).2 (half_lt_self hε)
    exact lt_of_le_of_lt h2 hlt
  · intro h ε hε
    exact le_of_lt (h ε hε)

lemma IsFinite.neg {T : UltraTree} {x : T.carrier} (hx : IsFinite x) : IsFinite (-x) := by
  rcases hx with ⟨M, hM⟩; exact ⟨M, by rwa [abs_neg]⟩

lemma IsFinite.add {T : UltraTree} {x y : T.carrier} (hx : IsFinite x) (hy : IsFinite y) :
    IsFinite (x + y) := by
  rcases hx with ⟨M1, h1⟩; rcases hy with ⟨M2, h2⟩
  refine ⟨M1 + M2, ?_⟩
  rw [map_add]
  exact (abs_add_le x y).trans (add_le_add h1 h2)

lemma IsFinite.sub {T : UltraTree} {x y : T.carrier} (hx : IsFinite x) (hy : IsFinite y) :
    IsFinite (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma IsFinite.mul {T : UltraTree} {x y : T.carrier} (hx : IsFinite x) (hy : IsFinite y) :
    IsFinite (x * y) := by
  rcases hx with ⟨M1, h1⟩; rcases hy with ⟨M2, h2⟩
  have h1' : 0 ≤ ofReal T M1 := (abs_nonneg x).trans h1
  refine ⟨M1 * M2, ?_⟩
  rw [abs_mul, map_mul]
  exact mul_le_mul h1 h2 (abs_nonneg y) h1'

lemma IsInfinitesimal.neg {T : UltraTree} {x : T.carrier} (hx : IsInfinitesimal x) :
    IsInfinitesimal (-x) :=
  fun ε hε => by rw [abs_neg]; exact hx ε hε

lemma IsInfinitesimal.add {T : UltraTree} {x y : T.carrier}
    (hx : IsInfinitesimal x) (hy : IsInfinitesimal y) : IsInfinitesimal (x + y) := by
  intro ε hε
  have h1 := hx (ε / 2) (half_pos hε)
  have h2 := hy (ε / 2) (half_pos hε)
  calc |x + y| ≤ |x| + |y| := abs_add_le x y
    _ ≤ ofReal T (ε / 2) + ofReal T (ε / 2) := add_le_add h1 h2
    _ = ofReal T ε := by rw [← map_add]; congr 1; ring

lemma IsInfinitesimal.sub {T : UltraTree} {x y : T.carrier}
    (hx : IsInfinitesimal x) (hy : IsInfinitesimal y) : IsInfinitesimal (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma IsInfinitesimal.mul_finite {T : UltraTree} {x y : T.carrier}
    (hx : IsInfinitesimal x) (hy : IsFinite y) : IsInfinitesimal (x * y) := by
  rcases hy with ⟨M, hM⟩
  have hM0 : 0 ≤ M := by
    have : ofReal T 0 ≤ ofReal T M := by
      rw [map_zero]; exact (abs_nonneg y).trans hM
    exact (ofReal_le_iff T).1 this
  intro ε hε
  have hM1 : 0 < M + 1 := by linarith
  have h1 := hx (ε / (M + 1)) (div_pos hε hM1)
  have hMle : ofReal T M ≤ ofReal T (M + 1) := (ofReal_le_iff T).2 (by linarith)
  rw [abs_mul]
  calc |x| * |y| ≤ ofReal T (ε / (M + 1)) * ofReal T (M + 1) :=
        mul_le_mul h1 (hM.trans hMle) (abs_nonneg y)
          (by rw [← map_zero (ofReal T)]; exact (ofReal_le_iff T).2 (le_of_lt (div_pos hε hM1)))
    _ = ofReal T ε := by rw [← map_mul, div_mul_cancel₀ _ (ne_of_gt hM1)]

lemma IsFinite.mul_infinitesimal {T : UltraTree} {x y : T.carrier}
    (hx : IsFinite x) (hy : IsInfinitesimal y) : IsInfinitesimal (x * y) := by
  rw [mul_comm]; exact hy.mul_finite hx

lemma IsInfinitesimal.of_abs_le {T : UltraTree} {x y : T.carrier}
    (hxy : |x| ≤ |y|) (hy : IsInfinitesimal y) : IsInfinitesimal x :=
  fun ε hε => hxy.trans (hy ε hε)

lemma isInfinite_iff_not_isFinite {T : UltraTree} {x : T.carrier} :
    IsInfinite x ↔ ¬ IsFinite x := by
  constructor
  · rintro h ⟨M, hM⟩
    exact not_lt_of_ge hM (h M)
  · intro h M
    by_contra hle
    exact h ⟨M, le_of_not_gt hle⟩

lemma isLittleO_iff_forall {T : UltraTree} {x y : T.carrier} (hy : y ≠ 0) :
    IsLittleO x y ↔ ∀ C : ℝ, 0 < C → ofReal T C * |x| ≤ |y| := by
  constructor
  · rintro ⟨_, hinf⟩ C hC
    have h1 := hinf C⁻¹ (inv_pos.2 hC)
    rw [abs_div, div_le_iff₀ (abs_pos.2 hy)] at h1
    have hCpos : 0 < ofReal T C := by simpa [map_zero] using (ofReal_lt_iff T).2 hC
    calc ofReal T C * |x|
        ≤ ofReal T C * (ofReal T C⁻¹ * |y|) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hCpos)
      _ = (ofReal T C * ofReal T C⁻¹) * |y| := by ring
      _ = |y| := by rw [← map_mul, mul_inv_cancel₀ (ne_of_gt hC), map_one, one_mul]
  · intro h
    refine ⟨hy, fun ε hε => ?_⟩
    rw [abs_div, div_le_iff₀ (abs_pos.2 hy)]
    have h1 := h ε⁻¹ (inv_pos.2 hε)
    have hεpos : 0 < ofReal T ε := by simpa [map_zero] using (ofReal_lt_iff T).2 hε
    calc |x| = ofReal T ε * (ofReal T ε⁻¹ * |x|) := by
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (ne_of_gt hε), map_one, one_mul]
      _ ≤ ofReal T ε * |y| := mul_le_mul_of_nonneg_left h1 (le_of_lt hεpos)

lemma isLittleO_pos_iff {T : UltraTree} {x y : T.carrier} (hx : 0 ≤ x) (hy : 0 < y) :
    IsLittleO x y ↔ ∀ C : ℝ, 0 < C → ofReal T C * x ≤ y := by
  rw [isLittleO_iff_forall (ne_of_gt hy), abs_of_nonneg hx, abs_of_pos hy]

lemma IsLittleO.lt_of_pos {T : UltraTree} {x y : T.carrier}
    (h : IsLittleO x y) (hx : 0 ≤ x) (hy : 0 < y) : x < y := by
  have h2 := (isLittleO_pos_iff hx hy).1 h 2 two_pos
  have h2' : (2 : T.carrier) * x ≤ y := by simpa [map_ofNat] using h2
  linarith

lemma IsFinite.bddAbove_lowerCut {T : UltraTree} {x : T.carrier} (hx : IsFinite x) :
    BddAbove {r : ℝ | ofReal T r ≤ x} := by
  rcases hx with ⟨M, hM⟩
  refine ⟨M, fun r hr => ?_⟩
  have h1 : ofReal T r ≤ ofReal T M := hr.trans ((le_abs_self x).trans hM)
  exact (ofReal_le_iff T).1 h1

lemma IsFinite.nonempty_lowerCut {T : UltraTree} {x : T.carrier} (hx : IsFinite x) :
    {r : ℝ | ofReal T r ≤ x}.Nonempty := by
  rcases hx with ⟨M, hM⟩
  refine ⟨-M, ?_⟩
  change ofReal T (-M) ≤ x
  rw [map_neg]
  exact neg_le_of_abs_le hM

lemma IsFinite.isInfinitesimal_sub_st {T : UltraTree} {x : T.carrier} (hx : IsFinite x) :
    IsInfinitesimal (x - ofReal T (st T x)) := by
  intro ε hε
  set s := st T x
  have hne := hx.nonempty_lowerCut
  have hbdd := hx.bddAbove_lowerCut
  have hlow : ofReal T (s - ε) ≤ x := by
    obtain ⟨r, hr, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self s hε)
    exact ((ofReal_le_iff T).2 (le_of_lt hlt)).trans hr
  have hhigh : x ≤ ofReal T (s + ε) := by
    by_contra hlt
    have hle : ofReal T (s + ε) ≤ x := le_of_not_ge hlt
    have hmem : s + ε ≤ s := le_csSup hbdd hle
    linarith
  rw [abs_le]
  constructor
  · have : ofReal T s - ofReal T ε ≤ x := by simpa [map_sub] using hlow
    linarith
  · have : x ≤ ofReal T s + ofReal T ε := by simpa [map_add] using hhigh
    linarith

lemma st_eq_of_isInfinitesimal_sub {T : UltraTree} {x : T.carrier} {r : ℝ}
    (h : IsInfinitesimal (x - ofReal T r)) : st T x = r := by
  have hx : IsFinite x := by
    have : x = (x - ofReal T r) + ofReal T r := by ring
    rw [this]; exact h.isFinite.add (isFinite_ofReal T r)
  have hdiff : IsInfinitesimal (ofReal T (st T x - r)) := by
    have heq : ofReal T (st T x - r) = (x - ofReal T r) - (x - ofReal T (st T x)) := by
      rw [map_sub]; ring
    rw [heq]; exact h.sub hx.isInfinitesimal_sub_st
  by_contra hne
  have hpos : 0 < |st T x - r| := abs_pos.2 (sub_ne_zero.2 hne)
  have hle := hdiff (|st T x - r| / 2) (half_pos hpos)
  rw [← ofReal_abs, ofReal_le_iff] at hle
  linarith

lemma st_ofReal (T : UltraTree) (r : ℝ) : st T (ofReal T r) = r :=
  st_eq_of_isInfinitesimal_sub (by simpa using isInfinitesimal_zero T)

lemma st_zero (T : UltraTree) : st T 0 = 0 := by
  simpa [map_zero] using st_ofReal T 0

lemma st_one (T : UltraTree) : st T 1 = 1 := by
  simpa [map_one] using st_ofReal T 1

lemma st_eq_zero_of_isInfinitesimal {T : UltraTree} {x : T.carrier} (hx : IsInfinitesimal x) :
    st T x = 0 :=
  st_eq_of_isInfinitesimal_sub (by simpa [map_zero] using hx)

lemma isInfinitesimal_iff_isFinite_and_st_eq_zero {T : UltraTree} {x : T.carrier} :
    IsInfinitesimal x ↔ IsFinite x ∧ st T x = 0 := by
  constructor
  · intro h; exact ⟨h.isFinite, st_eq_zero_of_isInfinitesimal h⟩
  · rintro ⟨hf, hs⟩
    simpa [hs, map_zero] using hf.isInfinitesimal_sub_st

lemma st_add {T : UltraTree} {x y : T.carrier} (hx : IsFinite x) (hy : IsFinite y) :
    st T (x + y) = st T x + st T y := by
  apply st_eq_of_isInfinitesimal_sub
  rw [map_add]
  have : x + y - (ofReal T (st T x) + ofReal T (st T y)) =
      (x - ofReal T (st T x)) + (y - ofReal T (st T y)) := by ring
  rw [this]
  exact hx.isInfinitesimal_sub_st.add hy.isInfinitesimal_sub_st

lemma st_neg {T : UltraTree} {x : T.carrier} (hx : IsFinite x) :
    st T (-x) = -st T x := by
  apply st_eq_of_isInfinitesimal_sub
  rw [map_neg]
  have : -x - -ofReal T (st T x) = -(x - ofReal T (st T x)) := by ring
  rw [this]
  exact hx.isInfinitesimal_sub_st.neg

lemma st_sub {T : UltraTree} {x y : T.carrier} (hx : IsFinite x) (hy : IsFinite y) :
    st T (x - y) = st T x - st T y := by
  rw [sub_eq_add_neg, st_add hx hy.neg, st_neg hy, ← sub_eq_add_neg]

lemma st_mul {T : UltraTree} {x y : T.carrier} (hx : IsFinite x) (hy : IsFinite y) :
    st T (x * y) = st T x * st T y := by
  apply st_eq_of_isInfinitesimal_sub
  rw [map_mul]
  have : x * y - ofReal T (st T x) * ofReal T (st T y) =
      (x - ofReal T (st T x)) * y + ofReal T (st T x) * (y - ofReal T (st T y)) := by ring
  rw [this]
  exact (hx.isInfinitesimal_sub_st.mul_finite hy).add
    ((isFinite_ofReal T (st T x)).mul_infinitesimal hy.isInfinitesimal_sub_st)

lemma st_mono {T : UltraTree} {x y : T.carrier} (hx : IsFinite x) (hy : IsFinite y)
    (hxy : x ≤ y) : st T x ≤ st T y := by
  by_contra hlt
  have hpos : 0 < st T x - st T y := by linarith
  have h1 := hx.isInfinitesimal_sub_st ((st T x - st T y) / 3) (by linarith)
  have h2 := hy.isInfinitesimal_sub_st ((st T x - st T y) / 3) (by linarith)
  rw [abs_le] at h1 h2
  have hlt' : ofReal T (st T y + (st T x - st T y) / 3) <
      ofReal T (st T x - (st T x - st T y) / 3) := (ofReal_lt_iff T).2 (by linarith)
  rw [map_add, map_sub] at hlt'
  linarith

lemma st_abs {T : UltraTree} {x : T.carrier} (hx : IsFinite x) :
    st T |x| = |st T x| := by
  by_cases h : 0 ≤ x
  · have hs : 0 ≤ st T x := by
      simpa [st_zero] using st_mono (isFinite_zero T) hx h
    rw [abs_of_nonneg h, abs_of_nonneg hs]
  · have hle : x ≤ 0 := le_of_not_ge h
    have hs : st T x ≤ 0 := by
      simpa [st_zero] using st_mono hx (isFinite_zero T) hle
    rw [abs_of_nonpos hle, abs_of_nonpos hs, st_neg hx]

lemma lift1_in_ball_of_real {f : ℝ → ℝ} {r δ ε : ℝ}
    (hcont : ∀ y : ℝ, |y - r| ≤ δ → |f y - f r| ≤ ε) :
    (T : UltraTree) → ∀ x : T.carrier,
      |x - ofReal T r| ≤ ofReal T δ → |lift1 f T x - ofReal T (f r)| ≤ ofReal T ε
  | .real, x, hx => hcont x hx
  | .ultra F U, x, hx => by
      obtain ⟨g, rfl⟩ := exists_mkU x
      simp only [ofReal_ultra, lift1_ultra, mkU_sub, mkU_abs, mkU_le_iff] at hx ⊢
      exact hx.mono fun n hn => lift1_in_ball_of_real hcont (F n) (g n) hn

/-- Standard part commutes with every lifted continuous real function `f : ℝ → ℝ`. -/
lemma st_lift1_of_continuousAt {f : ℝ → ℝ} {T : UltraTree} {x : T.carrier}
    (hx : IsFinite x) (hf : ContinuousAt f (st T x)) :
    st T (lift1 f T x) = f (st T x) := by
  apply st_eq_of_isInfinitesimal_sub
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hf ε hε
  have hball' : ∀ y : ℝ, |y - st T x| ≤ δ / 2 → |f y - f (st T x)| ≤ ε := fun y hy =>
    le_of_lt (hball (by rw [Real.dist_eq]; linarith))
  exact lift1_in_ball_of_real hball' T x (hx.isInfinitesimal_sub_st (δ / 2) (half_pos hδ))

lemma st_sqrtU {T : UltraTree} {x : T.carrier} (hx : IsFinite x) :
    st T (sqrtU T x) = Real.sqrt (st T x) :=
  st_lift1_of_continuousAt hx Real.continuous_sqrt.continuousAt

lemma st_sinU {T : UltraTree} {x : T.carrier} (hx : IsFinite x) :
    st T (sinU T x) = Real.sin (st T x) :=
  st_lift1_of_continuousAt hx Real.continuous_sin.continuousAt

lemma st_cosU {T : UltraTree} {x : T.carrier} (hx : IsFinite x) :
    st T (cosU T x) = Real.cos (st T x) :=
  st_lift1_of_continuousAt hx Real.continuous_cos.continuousAt

/-! ### Part 6: Non-Archimedean Infinitesimals in `ultrapower` and `ultraReal` -/

/-- Canonical positive infinitesimal `1 / (n + 1)` in any `T.ultrapower` (and `ultraReal`). -/
noncomputable def epsUltra (T : UltraTree) : (ultrapower T).carrier :=
  mkU (F := fun _ => T) (U := defaultUltra) (fun n => ((n + 1 : ℕ) : T.carrier)⁻¹)

lemma epsUltra_pos (T : UltraTree) : 0 < epsUltra T := by
  change (0 : (UltraTree.ultra (fun _ => T) defaultUltra).carrier) <
    mkU (F := fun _ => T) (U := defaultUltra) (fun n => ((n + 1 : ℕ) : T.carrier)⁻¹)
  rw [mkU_zero, mkU_lt_iff]
  exact Filter.Eventually.of_forall fun n => by positivity

lemma epsUltra_isInfinitesimal (T : UltraTree) : IsInfinitesimal (epsUltra T) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  rw [abs_of_pos (epsUltra_pos T)]
  change mkU (F := fun _ => T) (U := defaultUltra) (fun n => ((n + 1 : ℕ) : T.carrier)⁻¹) ≤
    ofReal (.ultra (fun _ => T) defaultUltra) ε
  rw [ofReal_ultra, mkU_le_iff]
  refine eventually_defaultUltra_of_forall_ge N fun n hn => ?_
  have h1 : ε⁻¹ < (n + 1 : ℝ) := by
    have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
    linarith
  have h2 : ((n + 1 : ℝ))⁻¹ ≤ ε := by
    rw [inv_le_comm₀ (by positivity) hε]
    exact le_of_lt h1
  have h3 := (ofReal_le_iff T).2 h2
  simpa [map_inv₀, map_add, map_natCast, map_one] using h3

/-- If `∀ᶠ n in U, ofReal (F n) M < |f n|` for every real `M`, then `mkU f` is infinite. -/
lemma isInfinite_of_eventually_gt_real {F : ℕ → UltraTree} {U : Ultrafilter ℕ}
    {f : ∀ n, (F n).carrier}
    (hf : ∀ M : ℝ, ∀ᶠ n in (U : Filter ℕ), ofReal (F n) M < |f n|) :
    IsInfinite (T := .ultra F U) (mkU (U := U) f) := by
  intro M
  rw [mkU_abs, ofReal_ultra, mkU_lt_iff]
  exact hf M

/-! ### Part 7: Transferred Ratio Ramsey (`C12`) & Lexicographic Ramsey (`C13`) over Any `UltraTree` -/

/-- Multiplicative ratio band `band_{K₀}(r) ∈ {-1, 0, +1}` over any `T : UltraTree`. -/
noncomputable def ratioBandU (T : UltraTree) (K₀ r : T.carrier) : Int :=
  if r < K₀⁻¹ then -1 else if r ≤ K₀ then 0 else 1

@[simp] lemma ratioBandU_real (K₀ r : ℝ) : ratioBandU .real K₀ r = ratioBand K₀ r := rfl

/-- Universal `2^3`-Box Multiplicative Ratio Ramsey (Lemma 2.5) transferred to every `UltraTree`. -/
theorem lem_2_5_ratio_ramsey_ultra (K₀ : ℝ) (hK₀ : 1 < K₀) (M : ℕ) :
    ∃ N : ℕ, ∀ (T : UltraTree) (ρ : (Fin 3 → Fin N) → T.carrier), (∀ x, 0 < ρ x) →
      ∃ (ι : Fin 3 → Fin M → Fin N) (cStar : Fin 3 → Int),
        (∀ i, StrictMono (ι i)) ∧
        (∀ j, cStar j = -1 ∨ cStar j = 0 ∨ cStar j = 1) ∧
        (∀ (j : Fin 3) (x y : Fin 3 → Fin M),
          (∀ i, i ≠ j → x i = y i) → x j < y j →
          ratioBandU T (ofReal T K₀) (ρ (fun i => ι i (y i)) / ρ (fun i => ι i (x i))) =
            cStar j) ∧
        ((∀ j, cStar j = 0) → ∀ x y : Fin 3 → Fin M,
          ofReal T (K₀ ^ (-3 : ℤ)) ≤ ρ (fun i => ι i (y i)) / ρ (fun i => ι i (x i)) ∧
          ρ (fun i => ι i (y i)) / ρ (fun i => ι i (x i)) ≤ ofReal T (K₀ ^ (3 : ℤ))) := by
  obtain ⟨N, hN⟩ := EllipseOrders.Proofs.lem_2_5_ratio_ramsey_proved K₀ hK₀ M
  refine ⟨N, ?_⟩
  intro T
  induction T with
  | real =>
    intro ρ hρ
    exact hN ρ hρ
  | ultra F U ih =>
    intro ρ hρ
    classical
    have hpos_all : ∀ᶠ n in (U : Filter ℕ), ∀ x : Fin 3 → Fin N, 0 < repU (ρ x) n :=
      eventually_forall_fintype fun x => by
        have hx := hρ x
        rw [← mkU_repU (ρ x), mkU_zero, mkU_lt_iff] at hx
        exact hx
    let decodeC : Fin 3 → Int := fun k => match k.1 with | 0 => -1 | 1 => 0 | _ => 1
    have hex : ∀ᶠ n in (U : Filter ℕ),
        ∃ p : (Fin 3 → Fin M → Fin N) × (Fin 3 → Fin 3),
          (∀ i, StrictMono (p.1 i)) ∧
          (∀ (j : Fin 3) (x y : Fin 3 → Fin M),
            (∀ i, i ≠ j → x i = y i) → x j < y j →
            ratioBandU (F n) (ofReal (F n) K₀)
              (repU (ρ (fun i => p.1 i (y i))) n / repU (ρ (fun i => p.1 i (x i))) n) =
              decodeC (p.2 j)) ∧
          ((∀ j, decodeC (p.2 j) = 0) → ∀ x y : Fin 3 → Fin M,
            ofReal (F n) (K₀ ^ (-3 : ℤ)) ≤
              repU (ρ (fun i => p.1 i (y i))) n / repU (ρ (fun i => p.1 i (x i))) n ∧
            repU (ρ (fun i => p.1 i (y i))) n / repU (ρ (fun i => p.1 i (x i))) n ≤
              ofReal (F n) (K₀ ^ (3 : ℤ))) := by
      refine hpos_all.mono fun n hpn => ?_
      obtain ⟨ι, cStar, hmono, hvals, hband, hzero⟩ := ih n (fun x => repU (ρ x) n) hpn
      let cFin : Fin 3 → Fin 3 := fun j =>
        if cStar j = -1 then 0 else if cStar j = 0 then 1 else 2
      have hcEq : ∀ j, decodeC (cFin j) = cStar j := fun j => by
        rcases hvals j with h | h | h <;> simp [cFin, decodeC, h]
      refine ⟨(ι, cFin), hmono, ?_, ?_⟩
      · intro j x y hxy hlt
        rw [hcEq j]; exact hband j x y hxy hlt
      · intro hz x y
        exact hzero (fun j => by rw [← hcEq j]; exact hz j) x y
    obtain ⟨⟨ι, cFin⟩, hp⟩ := eventually_exists_fintype hex
    obtain ⟨n₀, hn₀⟩ := hp.exists
    refine ⟨ι, fun j => decodeC (cFin j), hn₀.1, ?_, ?_, ?_⟩
    · intro j
      have hlt3 := (cFin j).2
      rcases hc : (cFin j).1 with _ | _ | _ | m
      · left; simp [decodeC, hc]
      · right; left; simp [decodeC, hc]
      · right; right; simp [decodeC, hc]
      · omega
    · intro j x y hxy hlt
      have hbn : ∀ᶠ n in (U : Filter ℕ),
          ratioBandU (F n) (ofReal (F n) K₀)
            (repU (ρ (fun i => ι i (y i))) n / repU (ρ (fun i => ι i (x i))) n) =
            decodeC (cFin j) := hp.mono fun n hn => hn.2.1 j x y hxy hlt
      have hq : ρ (fun i => ι i (y i)) / ρ (fun i => ι i (x i)) =
          mkU (U := U) (fun n =>
            repU (ρ (fun i => ι i (y i))) n / repU (ρ (fun i => ι i (x i))) n) := by
        calc ρ (fun i => ι i (y i)) / ρ (fun i => ι i (x i))
            = mkU (U := U) (repU (ρ (fun i => ι i (y i)))) /
                mkU (U := U) (repU (ρ (fun i => ι i (x i)))) := by rw [mkU_repU, mkU_repU]
          _ = mkU (U := U) (fun n =>
                repU (ρ (fun i => ι i (y i))) n / repU (ρ (fun i => ι i (x i))) n) := rfl
      rw [hq, ratioBandU]
      have hKinv : (ofReal (.ultra F U) K₀)⁻¹ =
          mkU (U := U) (fun n => (ofReal (F n) K₀)⁻¹) := by
        rw [ofReal_ultra, mkU_inv]
      have hlt3 := (cFin j).2
      dsimp only
      rcases hcj : (cFin j).1 with _ | _ | _ | m
      · have hdec : decodeC (cFin j) = -1 := by simp [decodeC, hcj]
        rw [hdec] at hbn ⊢
        have hlt_ev : ∀ᶠ n in (U : Filter ℕ),
            repU (ρ (fun i => ι i (y i))) n / repU (ρ (fun i => ι i (x i))) n <
              (ofReal (F n) K₀)⁻¹ := hbn.mono fun n hn => by
          simp only [ratioBandU] at hn
          by_contra hge
          simp only [hge, ↓reduceIte] at hn
          split_ifs at hn
        have hltU : mkU (U := U) (fun n =>
            repU (ρ (fun i => ι i (y i))) n / repU (ρ (fun i => ι i (x i))) n) <
            (ofReal (.ultra F U) K₀)⁻¹ := by
          rw [hKinv]; exact mkU_lt_iff.2 hlt_ev
        simp only [hltU, ↓reduceIte]
      · have hdec : decodeC (cFin j) = 0 := by simp [decodeC, hcj]
        rw [hdec] at hbn ⊢
        have hmid_ev : ∀ᶠ n in (U : Filter ℕ),
            ¬ (repU (ρ (fun i => ι i (y i))) n / repU (ρ (fun i => ι i (x i))) n <
                (ofReal (F n) K₀)⁻¹) ∧
            repU (ρ (fun i => ι i (y i))) n / repU (ρ (fun i => ι i (x i))) n ≤
              ofReal (F n) K₀ := hbn.mono fun n hn => by
          simp only [ratioBandU] at hn
          by_cases h1 : repU (ρ (fun i => ι i (y i))) n / repU (ρ (fun i => ι i (x i))) n <
              (ofReal (F n) K₀)⁻¹
          · simp only [h1, ↓reduceIte] at hn; omega
          · simp only [h1, ↓reduceIte] at hn
            by_cases h2 : repU (ρ (fun i => ι i (y i))) n / repU (ρ (fun i => ι i (x i))) n ≤
                ofReal (F n) K₀
            · exact ⟨h1, h2⟩
            · simp only [h2, ↓reduceIte] at hn; omega
        have hnotlt : ¬ (mkU (U := U) (fun n =>
            repU (ρ (fun i => ι i (y i))) n / repU (ρ (fun i => ι i (x i))) n) <
            (ofReal (.ultra F U) K₀)⁻¹) := by
          rw [hKinv, mkU_lt_iff]
          exact fun hlt' => U.neBot.ne (Filter.eventually_false_iff_eq_bot.1
            ((hlt'.and hmid_ev).mono fun _ ⟨h1, h2, _⟩ => h2 h1))
        have hle' : mkU (U := U) (fun n =>
            repU (ρ (fun i => ι i (y i))) n / repU (ρ (fun i => ι i (x i))) n) ≤
            ofReal (.ultra F U) K₀ :=
          mkU_le_iff.2 (hmid_ev.mono fun _ h => h.2)
        simp only [hnotlt, hle', ↓reduceIte]
      · have hdec : decodeC (cFin j) = 1 := by simp [decodeC, hcj]
        rw [hdec] at hbn ⊢
        have hgt_ev : ∀ᶠ n in (U : Filter ℕ),
            ¬ (repU (ρ (fun i => ι i (y i))) n / repU (ρ (fun i => ι i (x i))) n <
                (ofReal (F n) K₀)⁻¹) ∧
            ¬ (repU (ρ (fun i => ι i (y i))) n / repU (ρ (fun i => ι i (x i))) n ≤
                ofReal (F n) K₀) := hbn.mono fun n hn => by
          simp only [ratioBandU] at hn
          by_cases h1 : repU (ρ (fun i => ι i (y i))) n / repU (ρ (fun i => ι i (x i))) n <
              (ofReal (F n) K₀)⁻¹
          · simp only [h1, ↓reduceIte] at hn; omega
          · simp only [h1, ↓reduceIte] at hn
            by_cases h2 : repU (ρ (fun i => ι i (y i))) n / repU (ρ (fun i => ι i (x i))) n ≤
                ofReal (F n) K₀
            · simp only [h2, ↓reduceIte] at hn; omega
            · exact ⟨h1, h2⟩
        have hnotlt : ¬ (mkU (U := U) (fun n =>
            repU (ρ (fun i => ι i (y i))) n / repU (ρ (fun i => ι i (x i))) n) <
            (ofReal (.ultra F U) K₀)⁻¹) := by
          rw [hKinv, mkU_lt_iff]
          exact fun hlt' => U.neBot.ne (Filter.eventually_false_iff_eq_bot.1
            ((hlt'.and hgt_ev).mono fun _ ⟨h1, h2, _⟩ => h2 h1))
        have hnotle : ¬ (mkU (U := U) (fun n =>
            repU (ρ (fun i => ι i (y i))) n / repU (ρ (fun i => ι i (x i))) n) ≤
            ofReal (.ultra F U) K₀) := by
          rw [ofReal_ultra, mkU_le_iff]
          exact fun hle' => U.neBot.ne (Filter.eventually_false_iff_eq_bot.1
            ((hle'.and hgt_ev).mono fun _ ⟨h1, _, h2⟩ => h2 h1))
        simp only [hnotlt, hnotle, ↓reduceIte]
      · omega
    · intro hz x y
      have hq : ρ (fun i => ι i (y i)) / ρ (fun i => ι i (x i)) =
          mkU (U := U) (fun n =>
            repU (ρ (fun i => ι i (y i))) n / repU (ρ (fun i => ι i (x i))) n) := by
        calc ρ (fun i => ι i (y i)) / ρ (fun i => ι i (x i))
            = mkU (U := U) (repU (ρ (fun i => ι i (y i)))) /
                mkU (U := U) (repU (ρ (fun i => ι i (x i)))) := by rw [mkU_repU, mkU_repU]
          _ = mkU (U := U) (fun n =>
                repU (ρ (fun i => ι i (y i))) n / repU (ρ (fun i => ι i (x i))) n) := rfl
      rw [hq, ofReal_ultra, ofReal_ultra]
      exact ⟨mkU_le_iff.2 (hp.mono fun n hn => (hn.2.2 hz x y).1),
             mkU_le_iff.2 (hp.mono fun n hn => (hn.2.2 hz x y).2)⟩

/-- Helper encoding nodup lists of `Fin d` into a finite type `Σ k : Fin (d + 1), Fin k → Fin d`. -/
private def decodeActive {d : ℕ} (p : Σ k : Fin (d + 1), Fin k.1 → Fin d) : List (Fin d) :=
  List.ofFn p.2

private lemma exists_encodeActive {d : ℕ} (l : List (Fin d)) (hl : l.Nodup) :
    ∃ p : Σ k : Fin (d + 1), Fin k.1 → Fin d, decodeActive p = l := by
  have hlen : l.length < d + 1 := Nat.lt_succ_of_le (by
    simpa [Fintype.card_fin] using hl.length_le_card)
  refine ⟨⟨⟨l.length, hlen⟩, fun i => l.get ⟨i.1, i.2⟩⟩, ?_⟩
  simp [decodeActive]

/-- Lexicographic Ramsey and 1D Heavy/Light Block Dichotomy (Lemma 2.6) transferred to
every `UltraTree`. -/
theorem lem_2_6_lex_ramsey_ultra (d M : ℕ) (C' : ℝ) (hd : 1 ≤ d) (hM : 2 ≤ M) (hC' : 2 ≤ C') :
    ∃ N : ℕ, ∀ (T : UltraTree) (f : (Fin d → Fin N) → T.carrier),
      ∃ (ι : Fin d → Fin M → Fin N) (active : List (Fin d)) (σ : Fin d → T.carrier),
        (∀ i, StrictMono (ι i)) ∧
        active.Nodup ∧
        (∀ k, σ k = 1 ∨ σ k = -1) ∧
        (Monotone f → ∀ k ∈ active, σ k = 1) ∧
        (let g : (Fin d → Fin M) → T.carrier := fun x => f (fun i => ι i (x i))
         (∀ x y : Fin d → Fin M, (∀ k ∈ active, x k = y k) → g x = g y) ∧
         (∀ x y : Fin d → Fin M, ∀ p : Fin d, p ∈ active →
           (∀ q ∈ active.takeWhile (· ≠ p), x q = y q) →
           ((σ p = 1 ∧ x p < y p) ∨ (σ p = -1 ∧ y p < x p)) →
           g x < g y) ∧
         (∀ k₁ rest, active = k₁ :: rest →
           let step (x : Fin d → Fin M) (t : Fin M) (ht : t.1 + 1 < M) : T.carrier :=
             σ k₁ * (g (Function.update x k₁ ⟨t.1 + 1, ht⟩) - g (Function.update x k₁ t))
           (∀ x t ht, 0 < step x t ht) ∧
           ((∃ Δ : T.carrier, 0 < Δ ∧ ∀ x t ht, Δ ≤ step x t ht ∧ step x t ht ≤ 6 * Δ) ∨
            (∀ x x' t (ht1 : t.1 + 1 < M) (ht2 : t.1 + 2 < M),
              ofReal T C' * step x' ⟨t.1 + 1, ht1⟩ ht2 ≤ step x t ht1) ∨
            (∀ x x' t (ht1 : t.1 + 1 < M) (ht2 : t.1 + 2 < M),
              ofReal T C' * step x t ht1 ≤ step x' ⟨t.1 + 1, ht1⟩ ht2)))) := by
  obtain ⟨N, hN⟩ := EllipseOrders.Proofs.lem_2_6_lex_ramsey_proved d M C' hd hM hC'
  refine ⟨N, ?_⟩
  intro T
  induction T with
  | real =>
    intro f
    exact hN f
  | ultra F U ih =>
    intro f
    classical
    let Wit := (Fin d → Fin M → Fin N) × (Σ k : Fin (d + 1), Fin k.1 → Fin d) ×
      (Fin d → Bool) × Fin 3
    let signOf : (T' : UltraTree) → Bool → T'.carrier := fun _ b => if b then 1 else -1
    have hmon_ev : Monotone f →
        ∀ᶠ n in (U : Filter ℕ), Monotone (fun x : Fin d → Fin N => repU (f x) n) := fun hmf => by
      have hall : ∀ (p : (Fin d → Fin N) × (Fin d → Fin N)),
          ∀ᶠ n in (U : Filter ℕ), p.1 ≤ p.2 → repU (f p.1) n ≤ repU (f p.2) n := fun ⟨x, y⟩ => by
        by_cases hxy : x ≤ y
        · have hle := hmf hxy
          rw [← mkU_repU (f x), ← mkU_repU (f y), mkU_le_iff] at hle
          exact hle.mono fun _ h _ => h
        · exact Filter.Eventually.of_forall fun _ h => absurd h hxy
      exact (eventually_forall_fintype hall).mono fun n hn x y hxy => hn (x, y) hxy
    have hex : ∀ᶠ n in (U : Filter ℕ),
        ∃ w : Wit,
          let ι := w.1
          let active := decodeActive w.2.1
          let σb := w.2.2.1
          let br := w.2.2.2
          let fn := fun x : Fin d → Fin N => repU (f x) n
          let gn := fun x : Fin d → Fin M => fn (fun i => ι i (x i))
          (∀ i, StrictMono (ι i)) ∧
          active.Nodup ∧
          (Monotone fn → ∀ k ∈ active, σb k = true) ∧
          (∀ x y : Fin d → Fin M, (∀ k ∈ active, x k = y k) → gn x = gn y) ∧
          (∀ x y : Fin d → Fin M, ∀ p : Fin d, p ∈ active →
            (∀ q ∈ active.takeWhile (· ≠ p), x q = y q) →
            ((σb p = true ∧ x p < y p) ∨ (σb p = false ∧ y p < x p)) →
            gn x < gn y) ∧
          (∀ k₁ rest, active = k₁ :: rest →
            let stepn (x : Fin d → Fin M) (t : Fin M) (ht : t.1 + 1 < M) : (F n).carrier :=
              signOf (F n) (σb k₁) *
                (gn (Function.update x k₁ ⟨t.1 + 1, ht⟩) - gn (Function.update x k₁ t))
            (∀ x t ht, 0 < stepn x t ht) ∧
            (br = 0 → ∃ Δ : (F n).carrier, 0 < Δ ∧
              ∀ x t ht, Δ ≤ stepn x t ht ∧ stepn x t ht ≤ 6 * Δ) ∧
            (br = 1 → ∀ x x' t (ht1 : t.1 + 1 < M) (ht2 : t.1 + 2 < M),
              ofReal (F n) C' * stepn x' ⟨t.1 + 1, ht1⟩ ht2 ≤ stepn x t ht1) ∧
            (br = 2 → ∀ x x' t (ht1 : t.1 + 1 < M) (ht2 : t.1 + 2 < M),
              ofReal (F n) C' * stepn x t ht1 ≤ stepn x' ⟨t.1 + 1, ht1⟩ ht2)) := by
      refine Filter.Eventually.of_forall fun n => ?_
      obtain ⟨ι, active, σ, hmono, hnd, hσ, hmon, hdep, hlex, hstep⟩ :=
        ih n (fun x => repU (f x) n)
      obtain ⟨enc, henc⟩ := exists_encodeActive active hnd
      let σb : Fin d → Bool := fun k => decide (σ k = 1)
      have hσ_eq : ∀ k, signOf (F n) (σb k) = σ k := fun k => by
        rcases hσ k with h | h
        · simp [σb, signOf, h]
        · have hne : (-1 : (F n).carrier) ≠ 1 := by
            intro h1
            have : (0 : (F n).carrier) < 2 := two_pos
            linarith
          simp [σb, signOf, h, hne]
      have hcommon : ∀ br : Fin 3,
          (∀ k₁ rest, active = k₁ :: rest →
            let stepn (x : Fin d → Fin M) (t : Fin M) (ht : t.1 + 1 < M) : (F n).carrier :=
              signOf (F n) (σb k₁) *
                (repU (f (fun i => ι i (Function.update x k₁ ⟨t.1 + 1, ht⟩ i))) n -
                 repU (f (fun i => ι i (Function.update x k₁ t i))) n)
            (∀ x t ht, 0 < stepn x t ht) ∧
            (br = 0 → ∃ Δ : (F n).carrier, 0 < Δ ∧
              ∀ x t ht, Δ ≤ stepn x t ht ∧ stepn x t ht ≤ 6 * Δ) ∧
            (br = 1 → ∀ x x' t (ht1 : t.1 + 1 < M) (ht2 : t.1 + 2 < M),
              ofReal (F n) C' * stepn x' ⟨t.1 + 1, ht1⟩ ht2 ≤ stepn x t ht1) ∧
            (br = 2 → ∀ x x' t (ht1 : t.1 + 1 < M) (ht2 : t.1 + 2 < M),
              ofReal (F n) C' * stepn x t ht1 ≤ stepn x' ⟨t.1 + 1, ht1⟩ ht2)) →
          ∃ w : Wit,
            let ι := w.1
            let active := decodeActive w.2.1
            let σb := w.2.2.1
            let br := w.2.2.2
            let fn := fun x : Fin d → Fin N => repU (f x) n
            let gn := fun x : Fin d → Fin M => fn (fun i => ι i (x i))
            (∀ i, StrictMono (ι i)) ∧
            active.Nodup ∧
            (Monotone fn → ∀ k ∈ active, σb k = true) ∧
            (∀ x y : Fin d → Fin M, (∀ k ∈ active, x k = y k) → gn x = gn y) ∧
            (∀ x y : Fin d → Fin M, ∀ p : Fin d, p ∈ active →
              (∀ q ∈ active.takeWhile (· ≠ p), x q = y q) →
              ((σb p = true ∧ x p < y p) ∨ (σb p = false ∧ y p < x p)) →
              gn x < gn y) ∧
            (∀ k₁ rest, active = k₁ :: rest →
              let stepn (x : Fin d → Fin M) (t : Fin M) (ht : t.1 + 1 < M) : (F n).carrier :=
                signOf (F n) (σb k₁) *
                  (gn (Function.update x k₁ ⟨t.1 + 1, ht⟩) - gn (Function.update x k₁ t))
              (∀ x t ht, 0 < stepn x t ht) ∧
              (br = 0 → ∃ Δ : (F n).carrier, 0 < Δ ∧
                ∀ x t ht, Δ ≤ stepn x t ht ∧ stepn x t ht ≤ 6 * Δ) ∧
              (br = 1 → ∀ x x' t (ht1 : t.1 + 1 < M) (ht2 : t.1 + 2 < M),
                ofReal (F n) C' * stepn x' ⟨t.1 + 1, ht1⟩ ht2 ≤ stepn x t ht1) ∧
              (br = 2 → ∀ x x' t (ht1 : t.1 + 1 < M) (ht2 : t.1 + 2 < M),
                ofReal (F n) C' * stepn x t ht1 ≤ stepn x' ⟨t.1 + 1, ht1⟩ ht2)) := by
        intro br hbr
        refine ⟨(ι, enc, σb, br), hmono, by rwa [henc], ?_, ?_, ?_, ?_⟩
        · intro hmf k hk; rw [henc] at hk; simp [σb, hmon hmf k hk]
        · intro x y hxy; exact hdep x y (by simpa [henc] using hxy)
        · intro x y p hp htw hord
          rw [henc] at hp htw
          refine hlex x y p hp htw ?_
          rcases hord with ⟨hb, hlt⟩ | ⟨hb, hlt⟩
          · left; refine ⟨?_, hlt⟩; simpa [σb] using hb
          · right; refine ⟨?_, hlt⟩
            rcases hσ p with h1 | h2
            · simp [σb, h1] at hb
            · exact h2
        · intro k₁ rest hact; rw [henc] at hact; exact hbr k₁ rest hact
      cases hact0 : active with
      | nil =>
        exact hcommon 0 (fun _ _ h => by simp [hact0] at h)
      | cons k₁₀ rest₀ =>
        obtain ⟨hpos₀, hdisj₀⟩ := hstep k₁₀ rest₀ hact0
        rcases hdisj₀ with h0 | h1 | h2
        · refine hcommon 0 fun k₁ rest hact => ?_
          rw [hact0] at hact; cases hact
          refine ⟨fun x t ht => by dsimp only; rw [hσ_eq k₁₀]; exact hpos₀ x t ht,
            fun _ => ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
          rcases h0 with ⟨Δ, hΔpos, hΔ⟩
          exact ⟨Δ, hΔpos, fun x t ht => by dsimp only; rw [hσ_eq k₁₀]; exact hΔ x t ht⟩
        · refine hcommon 1 fun k₁ rest hact => ?_
          rw [hact0] at hact; cases hact
          refine ⟨fun x t ht => by dsimp only; rw [hσ_eq k₁₀]; exact hpos₀ x t ht,
            fun h => absurd h (by decide),
            fun _ x x' t ht1 ht2 => by dsimp only; rw [hσ_eq k₁₀]; exact h1 x x' t ht1 ht2,
            fun h => absurd h (by decide)⟩
        · refine hcommon 2 fun k₁ rest hact => ?_
          rw [hact0] at hact; cases hact
          refine ⟨fun x t ht => by dsimp only; rw [hσ_eq k₁₀]; exact hpos₀ x t ht,
            fun h => absurd h (by decide),
            fun h => absurd h (by decide),
            fun _ x x' t ht1 ht2 => by dsimp only; rw [hσ_eq k₁₀]; exact h2 x x' t ht1 ht2⟩
    obtain ⟨⟨ι, enc, σb, br⟩, hw⟩ := eventually_exists_fintype hex
    obtain ⟨n₀, hn₀⟩ := hw.exists
    set active := decodeActive enc
    let σ : Fin d → (UltraTree.ultra F U).carrier := fun k => if σb k then 1 else -1
    have hσ_mk : ∀ k, σ k = mkU (U := U) (fun n => signOf (F n) (σb k)) := fun k => by
      cases hbk : σb k
      · simp only [σ, signOf, hbk, Bool.false_eq_true, ↓reduceIte]
        rw [mkU_one, mkU_neg]
      · simp only [σ, signOf, hbk, ↓reduceIte, mkU_one]
    have hg_mk : ∀ x : Fin d → Fin M,
        f (fun i => ι i (x i)) = mkU (U := U) (fun n => repU (f (fun i => ι i (x i))) n) :=
      fun x => (mkU_repU _).symm
    refine ⟨ι, active, σ, hn₀.1, hn₀.2.1,
      fun k => by cases hbk : σb k <;> simp [σ, hbk], ?_, ?_, ?_, ?_⟩
    · intro hmf k hk
      have hev := ((hmon_ev hmf).and hw).mono fun n ⟨hm, hwn⟩ => hwn.2.2.1 hm k hk
      obtain ⟨_, htrue⟩ := hev.exists
      dsimp only at htrue
      change (if σb k = true then (1 : (UltraTree.ultra F U).carrier) else -1) = 1
      rw [htrue]
      rfl
    · intro x y hxy
      dsimp only
      rw [hg_mk x, hg_mk y, mkU_eq_iff]
      exact hw.mono fun n hwn => hwn.2.2.2.1 x y hxy
    · intro x y p hp htw hord
      dsimp only
      rw [hg_mk x, hg_mk y, mkU_lt_iff]
      have hord' : (σb p = true ∧ x p < y p) ∨ (σb p = false ∧ y p < x p) := by
        rcases hord with ⟨h1, hlt⟩ | ⟨h2, hlt⟩
        · left; refine ⟨?_, hlt⟩
          cases hbp : σb p
          · simp only [σ, hbp, Bool.false_eq_true, ↓reduceIte] at h1
            have h01 : (0 : (UltraTree.ultra F U).carrier) < 1 := zero_lt_one
            have hneg : (-1 : (UltraTree.ultra F U).carrier) < 0 := neg_lt_zero.2 h01
            rw [← h1] at h01
            exact absurd (lt_trans h01 hneg) (lt_irrefl _)
          · rfl
        · right; refine ⟨?_, hlt⟩
          cases hbp : σb p
          · rfl
          · simp only [σ, hbp, ↓reduceIte] at h2
            have h01 : (0 : (UltraTree.ultra F U).carrier) < 1 := zero_lt_one
            have hneg : (-1 : (UltraTree.ultra F U).carrier) < 0 := neg_lt_zero.2 h01
            rw [h2] at h01
            exact absurd (lt_trans h01 hneg) (lt_irrefl _)
      exact hw.mono fun n hwn => hwn.2.2.2.2.1 x y p hp htw hord'
    · intro k₁ rest hact
      have hstep_mk : ∀ x t ht,
          σ k₁ * (f (fun i => ι i (Function.update x k₁ ⟨t.1 + 1, ht⟩ i)) -
            f (fun i => ι i (Function.update x k₁ t i))) =
          mkU (U := U) (fun n =>
            signOf (F n) (σb k₁) * (repU (f (fun i => ι i (Function.update x k₁ ⟨t.1 + 1, ht⟩ i))) n -
              repU (f (fun i => ι i (Function.update x k₁ t i))) n)) := fun x t ht => by
        conv_lhs =>
          rw [hσ_mk k₁, hg_mk (Function.update x k₁ ⟨t.1 + 1, ht⟩), hg_mk (Function.update x k₁ t)]
        rw [mkU_sub, mkU_mul]
      refine ⟨fun x t ht => ?_, ?_⟩
      · dsimp only
        rw [hstep_mk, mkU_zero, mkU_lt_iff]
        exact hw.mono fun n hwn => (hwn.2.2.2.2.2 k₁ rest hact).1 x t ht
      · fin_cases br
        · left
          have hΔ : ∀ᶠ n in (U : Filter ℕ),
              ∃ Δ : (F n).carrier, 0 < Δ ∧ ∀ x t ht,
                Δ ≤ signOf (F n) (σb k₁) *
                  (repU (f (fun i => ι i (Function.update x k₁ ⟨t.1 + 1, ht⟩ i))) n -
                   repU (f (fun i => ι i (Function.update x k₁ t i))) n) ∧
                signOf (F n) (σb k₁) *
                  (repU (f (fun i => ι i (Function.update x k₁ ⟨t.1 + 1, ht⟩ i))) n -
                   repU (f (fun i => ι i (Function.update x k₁ t i))) n) ≤ 6 * Δ :=
            hw.mono fun n hwn => (hwn.2.2.2.2.2 k₁ rest hact).2.1 rfl
          let Δn : ∀ n, (F n).carrier := fun n =>
            if hn : ∃ Δ : (F n).carrier, 0 < Δ ∧ ∀ x t ht,
                Δ ≤ signOf (F n) (σb k₁) *
                  (repU (f (fun i => ι i (Function.update x k₁ ⟨t.1 + 1, ht⟩ i))) n -
                   repU (f (fun i => ι i (Function.update x k₁ t i))) n) ∧
                signOf (F n) (σb k₁) *
                  (repU (f (fun i => ι i (Function.update x k₁ ⟨t.1 + 1, ht⟩ i))) n -
                   repU (f (fun i => ι i (Function.update x k₁ t i))) n) ≤ 6 * Δ
            then Classical.choose hn else 1
          refine ⟨mkU Δn, ?_, fun x t ht => ?_⟩
          · rw [mkU_zero, mkU_lt_iff]
            exact hΔ.mono fun n hn => by
              simp only [Δn, hn, ↓reduceDIte]; exact (Classical.choose_spec hn).1
          · dsimp only
            rw [hstep_mk]
            have h6 : (6 : (UltraTree.ultra F U).carrier) * mkU Δn =
                mkU (U := U) (fun n => 6 * Δn n) := by
              rw [show (6 : (UltraTree.ultra F U).carrier) = ((6 : ℕ) : (UltraTree.ultra F U).carrier) by norm_num,
                  mkU_natCast, mkU_mul]
              exact mkU_eq_iff.2 (Filter.Eventually.of_forall fun _ => by norm_num)
            rw [h6]
            exact ⟨mkU_le_iff.2 (hΔ.mono fun n hn => by
                     simp only [Δn, hn, ↓reduceDIte]; exact ((Classical.choose_spec hn).2 x t ht).1),
                   mkU_le_iff.2 (hΔ.mono fun n hn => by
                     simp only [Δn, hn, ↓reduceDIte]; exact ((Classical.choose_spec hn).2 x t ht).2)⟩
        · right; left
          intro x x' t ht1 ht2
          dsimp only
          rw [hstep_mk x' ⟨t.1 + 1, ht1⟩ ht2, hstep_mk x t ht1, ofReal_ultra, mkU_mul, mkU_le_iff]
          exact hw.mono fun n hwn => (hwn.2.2.2.2.2 k₁ rest hact).2.2.1 rfl x x' t ht1 ht2
        · right; right
          intro x x' t ht1 ht2
          dsimp only
          rw [hstep_mk x t ht1, hstep_mk x' ⟨t.1 + 1, ht1⟩ ht2, ofReal_ultra, mkU_mul, mkU_le_iff]
          exact hw.mono fun n hwn => (hwn.2.2.2.2.2 k₁ rest hact).2.2.2 rfl x x' t ht1 ht2

end UltraTree

end EllipseOrders
