module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Proofs.UltraEllipse

@[expose] public section

noncomputable section

/-!
# Section 5.1 Preliminaries: Hierarchical Area Dominance, Strict Interior Clearance, and Near-1 Width Forcing

Proves the three foundational results of Section 5.1 over `UltraTree`:
1. **Theorem 5.1 (`thm_5_1_hier_area_general`, `thm_5_1_hier_area`)**: From arbitrarily large
   uniform diagonal/axis exponential-area real ellipse grids (preserving any single-ellipse
   predicate `P`), passes to `K = ℝ^ℕ / 𝒰` (`ultraReal`) to obtain an exact `K`-ellipse order
   `E : (Fin 4 → ℕ) → ShapeEllipseU ultraReal` with maximal exponential-axis count
   `r ∈ {1, 2, 3, 4}` satisfying strict hierarchical area dominance along `{4 - r, ..., 3}`
   and area-pinching along `{0, ..., 3 - r}`.
2. **Lemma 5.2 (`lem_5_2_clearance`)**: Strict interior clearance for common-diameter ellipses
   over any `T : UltraTree` (purely algebraic via completing the square in the vertical slice).
3. **Lemma 5.3 (`lem_5_3_submult_ultra`)**: Submultiplicative forcing into the Near-1
   Maximal-Width Property over any `T : UltraTree`.
-/

namespace EllipseOrders.Proofs

open Filter UltraTree ShapeEllipseU

/-! ### Small Algebraic & List Helpers -/

private lemma one_add_mul_le_pow_real {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ m : ℕ, 1 + (m : ℝ) * δ ≤ (1 + δ) ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := one_add_mul_le_pow_real hδ m
      have h1 : (1 + (m : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ m * (1 + δ) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      rw [pow_succ]
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg m) hδ]

private lemma takeWhile_ne_eq_take_idxOf {α : Type*} [DecidableEq α] :
    ∀ (l : List α) (a : α), a ∈ l → l.takeWhile (· ≠ a) = l.take (l.idxOf a)
  | [], _, ha => by simp at ha
  | x :: t, a, ha => by
      by_cases hxa : x = a
      · subst hxa; simp
      · have hax : a ≠ x := Ne.symm hxa
        have hat : a ∈ t := (List.mem_cons.1 ha).resolve_left hax
        rw [List.idxOf_cons_ne t hxa, List.take_succ_cons]
        simp only [List.takeWhile_cons, decide_eq_true_eq, ne_eq, hxa, not_false_eq_true, ↓reduceIte]
        rw [takeWhile_ne_eq_take_idxOf t a hat]

private lemma idxOf_getElem_of_nodup {α : Type*} [DecidableEq α]
    {l : List α} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    l.idxOf (l[i]'hi) = i := by
  have hmem : l[i]'hi ∈ l := List.getElem_mem hi
  have hlt : l.idxOf (l[i]'hi) < l.length := List.idxOf_lt_length_of_mem hmem
  have hget : l[l.idxOf (l[i]'hi)]'hlt = l[i]'hi := List.getElem_idxOf hlt
  exact (List.Nodup.getElem_inj_iff hnd).1 hget

/-! ### Part 1: Hierarchical Area Dominance (`thm:hier_area`) -/

/-- A 4D ellipse order `E : (Fin 4 → ℕ) → ShapeEllipseU T` is a *hierarchical order* with
`r ∈ {1, 2, 3, 4}` exponential axes `{4 - r, ..., 3}` if:
1. `x ≤ y ↔ E x ⊆ E y` (exact order embedding);
2. For each exponential axis `j` (`4 - r ≤ j.1`), if `x, y` agree on all coordinates `k > j`
   and `x j < y j`, then `Area(E x) ≪ Area(E y)`;
3. On the remaining `4 - r` coordinates, whenever `x, y` agree on all exponential axes
   (`k ≥ 4 - r`), `Area(E y) / Area(E x) - 1` is infinitesimal (area-pinched). -/
structure IsHierarchicalOrder (T : UltraTree) (r : ℕ)
    (E : (Fin 4 → ℕ) → ShapeEllipseU T) : Prop where
  hr1 : 1 ≤ r
  hr4 : r ≤ 4
  ord : ∀ x y : Fin 4 → ℕ, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet
  expDom : ∀ (j : Fin 4), 4 - r ≤ j.1 →
    ∀ x y : Fin 4 → ℕ, (∀ k : Fin 4, j.1 < k.1 → x k = y k) → x j < y j →
      IsLittleO (E x).area (E y).area
  pinched : ∀ x y : Fin 4 → ℕ, (∀ k : Fin 4, 4 - r ≤ k.1 → x k = y k) →
    IsInfinitesimal ((E y).area / (E x).area - 1)

/-- Finite real grid with `r` simultaneous `≥ 2×` exponential-area axes `{4 - r, ..., 3}` and
pointwise predicate `P` on every ellipse. -/
def HasRExpAxes (P : ShapeEllipse → Prop) (r M : ℕ) : Prop :=
  ∃ E : (Fin 4 → Fin M) → ShapeEllipse,
    (∀ x, P (E x)) ∧
    (∀ x y, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet) ∧
    (∀ (j : Fin 4), 4 - r ≤ j.1 →
      ∀ (x : Fin 4 → Fin M) (hx : (x j).1 + 1 < M),
        2 * (E x).area ≤ (E (Function.update x j ⟨(x j).1 + 1, hx⟩)).area)

/-- Coordinate permutation helper for `HasRExpAxes`. -/
private lemma hasRExpAxes_of_perm {P : ShapeEllipse → Prop} {r M : ℕ}
    (E : (Fin 4 → Fin M) → ShapeEllipse) (σ : Equiv.Perm (Fin 4))
    (hP : ∀ x, P (E x))
    (hord : ∀ x y, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet)
    (hexp : ∀ (j : Fin 4), 4 - r ≤ j.1 →
      ∀ (x : Fin 4 → Fin M) (hx : (x (σ j)).1 + 1 < M),
        2 * (E x).area ≤ (E (Function.update x (σ j) ⟨(x (σ j)).1 + 1, hx⟩)).area) :
    HasRExpAxes P r M := by
  let E' : (Fin 4 → Fin M) → ShapeEllipse := fun x => E (fun i => x (σ.symm i))
  refine ⟨E', fun x => hP _, fun x y => ?_, fun j hj x hx => ?_⟩
  · constructor
    · intro hxy; exact (hord _ _).1 (fun i => hxy (σ.symm i))
    · intro hsub i
      have hle := (hord _ _).2 hsub (σ i)
      simpa using hle
  · have hupd : (fun i => Function.update x j ⟨(x j).1 + 1, hx⟩ (σ.symm i)) =
        Function.update (fun i => x (σ.symm i)) (σ j) ⟨(x j).1 + 1, hx⟩ := by
      funext i
      by_cases hi : i = σ j
      · subst hi; simp
      · have hne : σ.symm i ≠ j := fun h => hi (by rw [← h, Equiv.apply_symm_apply])
        simp [hi, hne]
    have hstep := hexp j hj (fun i => x (σ.symm i)) (by simpa using hx)
    simpa [E', hupd] using hstep

/-- Along any single exponential axis `j`, taking `s` steps multiplies area by at least `2^s`. -/
private lemma area_step_pow_two {M : ℕ} {E : (Fin 4 → Fin M) → ShapeEllipse}
    (hord : ∀ x y, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet)
    {j : Fin 4}
    (hstep : ∀ (x : Fin 4 → Fin M) (hx : (x j).1 + 1 < M),
      2 * (E x).area ≤ (E (Function.update x j ⟨(x j).1 + 1, hx⟩)).area)
    (x y : Fin 4 → Fin M) (hle : ∀ i, i ≠ j → x i ≤ y i)
    (s : ℕ) (hs : (x j).1 + s ≤ (y j).1) :
    (2 : ℝ) ^ s * (E x).area ≤ (E y).area := by
  induction s generalizing x with
  | zero =>
    have hxy : x ≤ y := fun i => by
      by_cases hi : i = j
      · subst hi; exact Fin.le_def.2 (by simpa using hs)
      · exact hle i hi
    simpa using ShapeEllipse.subset_area_le ((hord x y).1 hxy)
  | succ s ih =>
    have hx1 : (x j).1 + 1 < M := lt_of_le_of_lt (by omega : (x j).1 + 1 ≤ (y j).1) (y j).2
    let x' := Function.update x j ⟨(x j).1 + 1, hx1⟩
    have h1 : 2 * (E x).area ≤ (E x').area := hstep x hx1
    have hle' : ∀ i, i ≠ j → x' i ≤ y i := fun i hi => by
      simp [x', hi]; exact hle i hi
    have hs' : (x' j).1 + s ≤ (y j).1 := by simp [x']; omega
    have h2 := ih x' hle' hs'
    calc (2 : ℝ) ^ (s + 1) * (E x).area
        = (2 : ℝ) ^ s * (2 * (E x).area) := by ring
      _ ≤ (2 : ℝ) ^ s * (E x').area := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (E y).area := h2

/-- Core Product-Ramsey dichotomy on a single non-exponential axis `j` (`j.1 < 4 - r`):
either upgrades `r` to `r + 1` exponential axes on `[M_bad]^4`, OR extracts a subgrid `[M_next]^4`
preserving `P`, order-embedding, and all existing `r` exponential axes `{4 - r, ..., 3}` on
which EVERY `j`-jump multiplies area by at most `1 + δ`. -/
private lemma pinch_or_upgrade_axis {P : ShapeEllipse → Prop} {r : ℕ} (hr : r ≤ 3)
    (j : Fin 4) (hj : j.1 < 4 - r) (δ : ℝ) (hδ : 0 < δ) (M_bad M_next : ℕ) :
    ∃ N : ℕ, ∀ E : (Fin 4 → Fin N) → ShapeEllipse,
      (∀ x, P (E x)) →
      (∀ x y, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet) →
      (∀ (k : Fin 4), 4 - r ≤ k.1 →
        ∀ (x : Fin 4 → Fin N) (hx : (x k).1 + 1 < N),
          2 * (E x).area ≤ (E (Function.update x k ⟨(x k).1 + 1, hx⟩)).area) →
      HasRExpAxes P (r + 1) M_bad ∨
      ∃ ι : Fin 4 → Fin M_next → Fin N,
        (∀ i, StrictMono (ι i)) ∧
        (∀ (x : Fin 4 → Fin M_next) (t1 t2 : Fin M_next), t1 < t2 →
          (E (fun i => ι i (Function.update x j t2 i))).area ≤
            (1 + δ) * (E (fun i => ι i (Function.update x j t1 i))).area) := by
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℕ, 1 ≤ s ∧ (2 : ℝ) ≤ (1 + δ) ^ s := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    refine ⟨n + 1, Nat.succ_pos n, ?_⟩
    have hpow := one_add_mul_le_pow_real (le_of_lt hδ) (n + 1)
    have hmul : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) * δ := by
      have h1 : 1 / δ < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      rwa [div_lt_iff₀ hδ] at h1
    linarith
  let L : ℕ := max (s * M_bad + 1) (M_next + 1)
  obtain ⟨N, hN⟩ := product_ramsey_box_proved 4 L 2 two_pos
  refine ⟨N, fun E hP hord hexp => ?_⟩
  classical
  let col : (Fin 4 → Fin N × Fin N) → Fin 2 := fun box =>
    let x0 : Fin 4 → Fin N := fun i => (box i).1
    let x1 : Fin 4 → Fin N := Function.update x0 j (box j).2
    if (E x1).area ≤ (1 + δ) * (E x0).area then 0 else 1
  obtain ⟨ι, cStar, hmono, hcol⟩ := hN col
  fin_cases cStar
  · right
    let ι' : Fin 4 → Fin M_next → Fin N := fun i t =>
      ι i ⟨t.1, lt_of_lt_of_le (Nat.lt_succ_of_lt t.2) (le_max_right _ _)⟩
    refine ⟨ι', fun i a b hab => hmono i hab, fun x t1 t2 ht => ?_⟩
    let a : Fin 4 → Fin L := fun i =>
      ⟨(Function.update x j t1 i).1,
        lt_of_lt_of_le (Nat.lt_succ_of_lt (Function.update x j t1 i).2) (le_max_right _ _)⟩
    let b : Fin 4 → Fin L := fun i =>
      if i = j then ⟨t2.1, lt_of_lt_of_le (Nat.lt_succ_of_lt t2.2) (le_max_right _ _)⟩
      else ⟨M_next, lt_of_lt_of_le (Nat.lt_succ_self M_next) (le_max_right _ _)⟩
    have hab : ∀ i, a i < b i := fun i => by
      apply Fin.lt_def.2
      by_cases hi : i = j
      · subst hi; simp only [a, b, Function.update_self, ↓reduceIte]; exact Fin.lt_def.1 ht
      · simp only [a, b, hi, ↓reduceIte, Function.update_of_ne hi]; exact (x i).2
    have hc := hcol a b hab
    dsimp only [col] at hc
    split_ifs at hc with hle
    · have h1 : Function.update (fun i => ι i (a i)) j (ι j (b j)) =
          fun i => ι' i (Function.update x j t2 i) := by
        funext i
        by_cases hi : i = j
        · subst hi; simp [ι', b]
        · simp [ι', a, hi]
      have h0 : (fun i => ι i (a i)) = fun i => ι' i (Function.update x j t1 i) := by
        funext i; simp [ι', a]
      rwa [h1, h0] at hle
    · exact absurd hc (by decide)
  · left
    let ι' : Fin 4 → Fin M_bad → Fin N := fun i t =>
      if i = j then
        ι i ⟨s * t.1, by
          have : s * t.1 < s * M_bad + 1 := by
            have := Nat.mul_lt_mul_of_pos_left t.2 hs1; omega
          exact lt_of_lt_of_le this (le_max_left _ _)⟩
      else
        ι i ⟨t.1, by
          have : t.1 < s * M_bad + 1 := by
            have := t.2; nlinarith
          exact lt_of_lt_of_le this (le_max_left _ _)⟩
    have hmono' : ∀ i, StrictMono (ι' i) := fun i a b hab => by
      by_cases hi : i = j
      · subst hi
        simp only [ι', ↓reduceIte]
        apply hmono i
        exact Fin.lt_def.2 (Nat.mul_lt_mul_of_pos_left (Fin.lt_def.1 hab) hs1)
      · simp only [ι', hi, ↓reduceIte]
        exact hmono i hab
    let Esub : (Fin 4 → Fin M_bad) → ShapeEllipse := fun x => E (fun i => ι' i (x i))
    have hord_sub : ∀ x y, x ≤ y ↔ (Esub x).toSet ⊆ (Esub y).toSet := fun x y => by
      rw [← hord]
      exact ⟨fun h i => (hmono' i).monotone (h i), fun h i => (hmono' i).le_iff_le.1 (h i)⟩
    let j0 : Fin 4 := ⟨4 - (r + 1), by omega⟩
    refine hasRExpAxes_of_perm Esub (Equiv.swap j j0) (fun _ => hP _) hord_sub ?_
    intro k hk x hx
    by_cases hkj : k = j0
    · subst hkj
      simp only [Equiv.swap_apply_right] at hx ⊢
      have hstep_unit : ∀ (u : Fin 4 → Fin L) (hu : ∀ i, (u i).1 + 1 < L),
          (1 + δ) * (E (fun i => ι i (u i))).area ≤
            (E (fun i => ι i (Function.update u j ⟨(u j).1 + 1, hu j⟩ i))).area := by
        intro u hu
        let b : Fin 4 → Fin L := fun i => ⟨(u i).1 + 1, hu i⟩
        have hc := hcol u b (fun i => Fin.lt_def.2 (Nat.lt_succ_self _))
        dsimp only [col] at hc
        split_ifs at hc with hle
        · exact absurd hc (by decide)
        · have heq : Function.update (fun i => ι i (u i)) j (ι j (b j)) =
              fun i => ι i (Function.update u j ⟨(u j).1 + 1, hu j⟩ i) := by
            funext i
            by_cases hi : i = j
            · subst hi; simp [b]
            · simp [hi]
          rw [heq] at hle
          exact le_of_not_ge hle
      let u0 : Fin 4 → Fin L := fun i =>
        if i = j then ⟨s * (x i).1, by
          have : s * (x i).1 < s * M_bad + 1 := by
            have := Nat.mul_lt_mul_of_pos_left (x i).2 hs1; omega
          exact lt_of_lt_of_le this (le_max_left _ _)⟩
        else ⟨(x i).1, by
          have := (x i).2; exact lt_of_lt_of_le (by nlinarith : (x i).1 < s * M_bad + 1) (le_max_left _ _)⟩
      have hpow_step : ∀ m : ℕ, m ≤ s → (hb : (u0 j).1 + m < L) →
          (1 + δ) ^ m * (E (fun i => ι i (u0 i))).area ≤
            (E (fun i => ι i (Function.update u0 j ⟨(u0 j).1 + m, hb⟩ i))).area := by
        intro m hm hb
        induction m with
        | zero => simp
        | succ m ihm =>
          have hb1 : (u0 j).1 + m < L := by omega
          have h1 := ihm (by omega) hb1
          let um := Function.update u0 j ⟨(u0 j).1 + m, hb1⟩
          have hum : ∀ i, (um i).1 + 1 < L := fun i => by
            by_cases hi : i = j
            · subst hi; simp [um]; omega
            · simp only [um, Function.update_of_ne hi, u0, hi, ↓reduceIte]
              have := (x i).2
              exact lt_of_lt_of_le (by nlinarith : (x i).1 + 1 < s * M_bad + 1) (le_max_left _ _)
          have h2 := hstep_unit um hum
          have hupd_eq : Function.update um j ⟨(um j).1 + 1, hum j⟩ =
              Function.update u0 j ⟨(u0 j).1 + (m + 1), hb⟩ := by
            funext i
            by_cases hi : i = j
            · subst hi; simp [um, add_assoc]
            · simp [um, hi]
          rw [hupd_eq] at h2
          calc (1 + δ) ^ (m + 1) * (E (fun i => ι i (u0 i))).area
              = (1 + δ) * ((1 + δ) ^ m * (E (fun i => ι i (u0 i))).area) := by ring
            _ ≤ (1 + δ) * (E (fun i => ι i (um i))).area :=
                mul_le_mul_of_nonneg_left h1 (by linarith)
            _ ≤ _ := h2
      have hb_s : (u0 j).1 + s < L := by
        have h1 : (u0 j).1 = s * (x j).1 := by simp [u0]
        rw [h1]
        have hlt : s * ((x j).1 + 1) < s * M_bad + 1 := by nlinarith
        exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hfin := hpow_step s le_rfl hb_s
      have hstart : (fun i => ι' i (x i)) = (fun i => ι i (u0 i)) := by
        funext i; by_cases hi : i = j <;> simp [ι', u0, hi]
      have hend : (fun i => ι' i (Function.update x j ⟨(x j).1 + 1, hx⟩ i)) =
          (fun i => ι i (Function.update u0 j ⟨(u0 j).1 + s, hb_s⟩ i)) := by
        funext i
        by_cases hi : i = j
        · subst hi; simp only [ι', u0, Function.update_self, ↓reduceIte]; rfl
        · simp [ι', u0, hi]
      dsimp only [Esub]; rw [hstart, hend]
      calc 2 * (E (fun i => ι i (u0 i))).area
          ≤ (1 + δ) ^ s * (E (fun i => ι i (u0 i))).area :=
            mul_le_mul_of_nonneg_right hs2 (le_of_lt (E _).area_pos)
        _ ≤ _ := hfin
    · have hk_ge : 4 - r ≤ k.1 := by
        have hne : k.1 ≠ 4 - (r + 1) := fun h => hkj (Fin.ext h)
        omega
      have hkj1 : k ≠ j := fun h => by rw [h] at hk_ge; omega
      have hswap : Equiv.swap j j0 k = k := Equiv.swap_apply_of_ne_of_ne hkj1 hkj
      have hx' : (x k).1 + 1 < M_bad := by simpa [hswap] using hx
      have hstep_k := area_step_pow_two hord (hexp k hk_ge)
        (fun i => ι' i (x i))
        (fun i => ι' i (Function.update x k ⟨(x k).1 + 1, hx'⟩ i))
        (fun i hi => by simp [hi])
        1
        (by
          simp only [Function.update_self]
          exact Nat.succ_le_of_lt (hmono' k (Fin.lt_def.2 (Nat.lt_succ_self _))))
      have hupd_swap : Function.update x (Equiv.swap j j0 k) ⟨(x (Equiv.swap j j0 k)).1 + 1, hx⟩ =
          Function.update x k ⟨(x k).1 + 1, hx'⟩ := by
        funext i; by_cases hi : i = k
        · subst hi; simp [hswap]
        · have hne : i ≠ Equiv.swap j j0 k := by rwa [hswap]
          simp [hi, hne]
      rw [hupd_swap]
      simpa [Esub] using hstep_k

/-- From arbitrarily large real grids with uniform diagonal `γ₀`-growth (`γ₀ > 1`),
`HasRExpAxes P 1 M` holds for every `M`. -/
lemma hasRExpAxes_one_of_diag_growth {P : ShapeEllipse → Prop} {γ₀ : ℝ} (hγ : 1 < γ₀)
    (hdiag : ∀ M : ℕ, ∃ E : (Fin 4 → Fin M) → ShapeEllipse,
      (∀ x, P (E x)) ∧
      (∀ x y, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet) ∧
      (∀ (x : Fin 4 → Fin M) (hx : ∀ i, (x i).1 + 1 < M),
        γ₀ * (E x).area ≤ (E (fun i => ⟨(x i).1 + 1, hx i⟩)).area)) :
    ∀ M : ℕ, HasRExpAxes P 1 M := by
  intro M
  set δ : ℝ := min 1 ((γ₀ - 1) / 20)
  have hδ : 0 < δ := lt_min zero_lt_one (by linarith)
  have hδ4 : (1 + δ) ^ 4 < γ₀ := by
    have h1 : δ ≤ 1 := min_le_left _ _
    have h2 : δ ≤ (γ₀ - 1) / 20 := min_le_right _ _
    have hsq : δ ^ 2 ≤ δ := by nlinarith
    have hcb : δ ^ 3 ≤ δ := by nlinarith
    have hqt : δ ^ 4 ≤ δ := by nlinarith
    linarith [show (1 + δ) ^ 4 = 1 + 4 * δ + 6 * δ ^ 2 + 4 * δ ^ 3 + δ ^ 4 by ring]
  obtain ⟨N3, hN3⟩ := pinch_or_upgrade_axis (P := P) (r := 0) (by omega) 3 (by decide) δ hδ M 2
  obtain ⟨N2, hN2⟩ := pinch_or_upgrade_axis (P := P) (r := 0) (by omega) 2 (by decide) δ hδ M N3
  obtain ⟨N1, hN1⟩ := pinch_or_upgrade_axis (P := P) (r := 0) (by omega) 1 (by decide) δ hδ M N2
  obtain ⟨N0, hN0⟩ := pinch_or_upgrade_axis (P := P) (r := 0) (by omega) 0 (by decide) δ hδ M N1
  obtain ⟨E, hP, hord, hstep⟩ := hdiag N0
  have hvac : ∀ {N' : ℕ} (E' : (Fin 4 → Fin N') → ShapeEllipse),
      ∀ (k : Fin 4), 4 - 0 ≤ k.1 →
        ∀ (x : Fin 4 → Fin N') (hx : (x k).1 + 1 < N'),
          2 * (E' x).area ≤ (E' (Function.update x k ⟨(x k).1 + 1, hx⟩)).area :=
    fun _ k hk => absurd hk (by omega)
  rcases hN0 E hP hord (hvac E) with hwin | ⟨ι0, hmono0, hbd0⟩
  · exact hwin
  let E1 : (Fin 4 → Fin N1) → ShapeEllipse := fun x => E (fun i => ι0 i (x i))
  have hord1 : ∀ x y, x ≤ y ↔ (E1 x).toSet ⊆ (E1 y).toSet := fun x y => by
    rw [← hord]; exact ⟨fun h i => (hmono0 i).monotone (h i), fun h i => (hmono0 i).le_iff_le.1 (h i)⟩
  rcases hN1 E1 (fun _ => hP _) hord1 (hvac E1) with hwin | ⟨ι1, hmono1, hbd1⟩
  · exact hwin
  let E2 : (Fin 4 → Fin N2) → ShapeEllipse := fun x => E1 (fun i => ι1 i (x i))
  have hord2 : ∀ x y, x ≤ y ↔ (E2 x).toSet ⊆ (E2 y).toSet := fun x y => by
    rw [← hord1]; exact ⟨fun h i => (hmono1 i).monotone (h i), fun h i => (hmono1 i).le_iff_le.1 (h i)⟩
  rcases hN2 E2 (fun _ => hP _) hord2 (hvac E2) with hwin | ⟨ι2, hmono2, hbd2⟩
  · exact hwin
  let E3 : (Fin 4 → Fin N3) → ShapeEllipse := fun x => E2 (fun i => ι2 i (x i))
  have hord3 : ∀ x y, x ≤ y ↔ (E3 x).toSet ⊆ (E3 y).toSet := fun x y => by
    rw [← hord2]; exact ⟨fun h i => (hmono2 i).monotone (h i), fun h i => (hmono2 i).le_iff_le.1 (h i)⟩
  rcases hN3 E3 (fun _ => hP _) hord3 (hvac E3) with hwin | ⟨ι3, hmono3, hbd3⟩
  · exact hwin
  exfalso
  let ιAll : Fin 4 → Fin 2 → Fin N0 := fun i t => ι0 i (ι1 i (ι2 i (ι3 i t)))
  have hmonoAll : ∀ i, StrictMono (ιAll i) := fun i =>
    (hmono0 i).comp ((hmono1 i).comp ((hmono2 i).comp (hmono3 i)))
  let v0 : Fin 4 → Fin 2 := fun _ => 0
  let v1 : Fin 4 → Fin 2 := Function.update v0 0 1
  let v2 : Fin 4 → Fin 2 := Function.update v1 1 1
  let v3 : Fin 4 → Fin 2 := Function.update v2 2 1
  let v4 : Fin 4 → Fin 2 := Function.update v3 3 1
  have h01 : (E (fun i => ιAll i (v1 i))).area ≤ (1 + δ) * (E (fun i => ιAll i (v0 i))).area := by
    have hb := hbd0 (fun i => ι1 i (ι2 i (ι3 i (v0 i))))
      (ι1 0 (ι2 0 (ι3 0 0))) (ι1 0 (ι2 0 (ι3 0 1)))
      ((hmono1 0) ((hmono2 0) ((hmono3 0) (by decide : (0 : Fin 2) < 1))))
    have ha : (fun i => ι0 i (Function.update (fun j => ι1 j (ι2 j (ι3 j (v0 j)))) 0 (ι1 0 (ι2 0 (ι3 0 1))) i)) =
        fun i => ιAll i (v1 i) := by funext i; fin_cases i <;> rfl
    have hb0 : (fun i => ι0 i (Function.update (fun j => ι1 j (ι2 j (ι3 j (v0 j)))) 0 (ι1 0 (ι2 0 (ι3 0 0))) i)) =
        fun i => ιAll i (v0 i) := by funext i; fin_cases i <;> rfl
    rwa [ha, hb0] at hb
  have h12 : (E (fun i => ιAll i (v2 i))).area ≤ (1 + δ) * (E (fun i => ιAll i (v1 i))).area := by
    have hb := hbd1 (fun i => ι2 i (ι3 i (v1 i)))
      (ι2 1 (ι3 1 0)) (ι2 1 (ι3 1 1))
      ((hmono2 1) ((hmono3 1) (by decide : (0 : Fin 2) < 1)))
    have ha : (fun i => ι0 i (ι1 i (Function.update (fun j => ι2 j (ι3 j (v1 j))) 1 (ι2 1 (ι3 1 1)) i))) =
        fun i => ιAll i (v2 i) := by funext i; fin_cases i <;> rfl
    have hb0 : (fun i => ι0 i (ι1 i (Function.update (fun j => ι2 j (ι3 j (v1 j))) 1 (ι2 1 (ι3 1 0)) i))) =
        fun i => ιAll i (v1 i) := by funext i; fin_cases i <;> rfl
    dsimp only [E1] at hb; rwa [ha, hb0] at hb
  have h23 : (E (fun i => ιAll i (v3 i))).area ≤ (1 + δ) * (E (fun i => ιAll i (v2 i))).area := by
    have hb := hbd2 (fun i => ι3 i (v2 i)) (ι3 2 0) (ι3 2 1) ((hmono3 2) (by decide : (0 : Fin 2) < 1))
    have ha : (fun i => ι0 i (ι1 i (ι2 i (Function.update (fun j => ι3 j (v2 j)) 2 (ι3 2 1) i)))) =
        fun i => ιAll i (v3 i) := by funext i; fin_cases i <;> rfl
    have hb0 : (fun i => ι0 i (ι1 i (ι2 i (Function.update (fun j => ι3 j (v2 j)) 2 (ι3 2 0) i)))) =
        fun i => ιAll i (v2 i) := by funext i; fin_cases i <;> rfl
    dsimp only [E2, E1] at hb; rwa [ha, hb0] at hb
  have h34 : (E (fun i => ιAll i (v4 i))).area ≤ (1 + δ) * (E (fun i => ιAll i (v3 i))).area := by
    have hb := hbd3 v3 0 1 (by decide : (0 : Fin 2) < 1)
    have ha : (fun i => ι0 i (ι1 i (ι2 i (ι3 i (Function.update v3 3 1 i))))) =
        fun i => ιAll i (v4 i) := by funext i; fin_cases i <;> rfl
    have hb0 : (fun i => ι0 i (ι1 i (ι2 i (ι3 i (Function.update v3 3 0 i))))) =
        fun i => ιAll i (v3 i) := by funext i; fin_cases i <;> rfl
    dsimp only [E3, E2, E1] at hb; rwa [ha, hb0] at hb
  have h1p : (0 : ℝ) ≤ 1 + δ := by linarith
  have hchain : (E (fun i => ιAll i (v4 i))).area ≤
      (1 + δ) ^ 4 * (E (fun i => ιAll i (v0 i))).area := by
    calc (E (fun i => ιAll i (v4 i))).area
        ≤ (1 + δ) * (E (fun i => ιAll i (v3 i))).area := h34
      _ ≤ (1 + δ) * ((1 + δ) * (E (fun i => ιAll i (v2 i))).area) := mul_le_mul_of_nonneg_left h23 h1p
      _ ≤ (1 + δ) * ((1 + δ) * ((1 + δ) * (E (fun i => ιAll i (v1 i))).area)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h12 h1p) h1p
      _ ≤ (1 + δ) * ((1 + δ) * ((1 + δ) * ((1 + δ) * (E (fun i => ιAll i (v0 i))).area))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h01 h1p) h1p) h1p
      _ = (1 + δ) ^ 4 * (E (fun i => ιAll i (v0 i))).area := by ring
  have hdiag_step : γ₀ * (E (fun i => ιAll i (v0 i))).area ≤ (E (fun i => ιAll i (v4 i))).area := by
    have hx : ∀ i, (ιAll i 0).1 + 1 < N0 := fun i =>
      lt_of_le_of_lt (Nat.succ_le_of_lt (hmonoAll i (by decide : (0 : Fin 2) < 1))) (ιAll i 1).2
    have h1 := hstep (fun i => ιAll i 0) hx
    have hle : (fun i => (⟨(ιAll i 0).1 + 1, hx i⟩ : Fin N0)) ≤ (fun i => ιAll i (v4 i)) := fun i => by
      have hv4 : v4 i = 1 := by fin_cases i <;> rfl
      dsimp only
      rw [hv4]
      exact Fin.le_def.2 (Nat.succ_le_of_lt (hmonoAll i (by decide : (0 : Fin 2) < 1)))
    exact h1.trans (ShapeEllipse.subset_area_le ((hord _ _).1 hle))
  have hpos := (E (fun i => ιAll i (v0 i))).area_pos
  nlinarith

/-- Stage-`n` real grid for `thm_5_1_hier_area_general`. -/
private lemma hier_stage_real {P : ShapeEllipse → Prop} {r : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4)
    (hAll : ∀ M : ℕ, HasRExpAxes P r M)
    (hMax : r < 4 → ∃ M_bad : ℕ, ¬ HasRExpAxes P (r + 1) M_bad)
    (n : ℕ) :
    ∃ E : (Fin 4 → Fin (n + 2)) → ShapeEllipse,
      (∀ x, P (E x)) ∧
      (∀ x y, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet) ∧
      (∀ x y : Fin 4 → Fin (n + 2), (∀ k : Fin 4, 4 - r ≤ k.1 → x k = y k) →
        (E y).area ≤ (1 + 1 / ((n + 1 : ℕ) : ℝ)) * (E x).area) ∧
      (∀ (j : Fin 4), 4 - r ≤ j.1 →
        ∀ x y : Fin 4 → Fin (n + 2), (∀ k : Fin 4, j.1 < k.1 → x k = y k) → x j < y j →
          ((n + 2 : ℕ) : ℝ) * (E x).area ≤ (E y).area) := by
  have h2pow : ((n + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    have hnat : n + 2 ≤ 2 ^ (n + 1) := by
      induction n with
      | zero => decide
      | succ k ih => rw [pow_succ]; omega
    exact_mod_cast hnat
  let M_lex : ℕ := (n + 2) * (n + 2) + 1
  have hM_lex_ge : 2 ≤ M_lex := by dsimp [M_lex]; nlinarith
  obtain ⟨N_lex, hN_lex⟩ := lem_2_6_lex_ramsey_proved 4 M_lex 2 (by decide) hM_lex_ge le_rfl
  set ε : ℝ := min (1 / 2 : ℝ) (1 / ((n + 1 : ℕ) : ℝ))
  have hεpos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_n : ε ≤ 1 / ((n + 1 : ℕ) : ℝ) := min_le_right _ _
  set δ : ℝ := ε / 20
  have hδpos : 0 < δ := by positivity
  have hδ4 : (1 + δ) ^ 4 ≤ 1 + ε := by
    have h1 : δ ≤ 1 := by dsimp [δ]; linarith [hε_le_half]
    have h2 : δ ^ 2 ≤ δ := by nlinarith
    have h3 : δ ^ 3 ≤ δ := by nlinarith
    have h4 : δ ^ 4 ≤ δ := by nlinarith
    have hdef : δ = ε / 20 := rfl
    linarith [show (1 + δ) ^ 4 = 1 + 4 * δ + 6 * δ ^ 2 + 4 * δ ^ 3 + δ ^ 4 by ring]
  have hstep1 : ∃ E1 : (Fin 4 → Fin N_lex) → ShapeEllipse,
      (∀ x, P (E1 x)) ∧
      (∀ x y, x ≤ y ↔ (E1 x).toSet ⊆ (E1 y).toSet) ∧
      (∀ (j : Fin 4), 4 - r ≤ j.1 →
        ∀ (x : Fin 4 → Fin N_lex) (hx : (x j).1 + 1 < N_lex),
          2 * (E1 x).area ≤ (E1 (Function.update x j ⟨(x j).1 + 1, hx⟩)).area) ∧
      (∀ x y : Fin 4 → Fin N_lex, (∀ k : Fin 4, 4 - r ≤ k.1 → x k = y k) →
        (E1 y).area ≤ (1 + ε) * (E1 x).area) := by
    have hiter : ∀ (m : ℕ), m ≤ 4 - r → ∀ M_out : ℕ,
        ∃ E_m : (Fin 4 → Fin M_out) → ShapeEllipse,
          (∀ x, P (E_m x)) ∧
          (∀ x y, x ≤ y ↔ (E_m x).toSet ⊆ (E_m y).toSet) ∧
          (∀ (j : Fin 4), 4 - r ≤ j.1 →
            ∀ (x : Fin 4 → Fin M_out) (hx : (x j).1 + 1 < M_out),
              2 * (E_m x).area ≤ (E_m (Function.update x j ⟨(x j).1 + 1, hx⟩)).area) ∧
          (∀ (j : Fin 4), j.1 < m →
            ∀ (x : Fin 4 → Fin M_out) (t1 t2 : Fin M_out), t1 < t2 →
              (E_m (Function.update x j t2)).area ≤
                (1 + δ) * (E_m (Function.update x j t1)).area) := by
      intro m hm
      induction m with
      | zero =>
        intro M_out
        obtain ⟨E0, hP0, hord0, hexp0⟩ := hAll M_out
        exact ⟨E0, hP0, hord0, hexp0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      | succ m ihm =>
        intro M_out
        have hrlt : r < 4 := by omega
        obtain ⟨M_bad, hno⟩ := hMax hrlt
        let jm : Fin 4 := ⟨m, by omega⟩
        obtain ⟨N_in, hN_in⟩ := pinch_or_upgrade_axis (P := P) (r := r) (by omega) jm (by simp [jm]; omega) δ hδpos M_bad M_out
        obtain ⟨E_in, hPin, hordin, hexpin, hpinch_prev⟩ := ihm (by omega) N_in
        rcases hN_in E_in hPin hordin hexpin with hbad | ⟨ι, hmono, hbd_m⟩
        · exact absurd hbad hno
        · let E_out : (Fin 4 → Fin M_out) → ShapeEllipse := fun x => E_in (fun i => ι i (x i))
          refine ⟨E_out, fun _ => hPin _, fun x y => ?_, fun j hj x hx => ?_, fun j hj x t1 t2 ht => ?_⟩
          · rw [← hordin]
            exact ⟨fun h i => (hmono i).monotone (h i), fun h i => (hmono i).le_iff_le.1 (h i)⟩
          · have hstep_j := area_step_pow_two hordin (hexpin j hj)
              (fun i => ι i (x i))
              (fun i => ι i (Function.update x j ⟨(x j).1 + 1, hx⟩ i))
              (fun i hi => by simp [hi])
              1
              (by
                simp only [Function.update_self]
                exact Nat.succ_le_of_lt (hmono j (Fin.lt_def.2 (Nat.lt_succ_self _))))
            simpa [E_out] using hstep_j
          · by_cases hjm : j.1 = m
            · have hj_eq : j = jm := Fin.ext hjm
              subst hj_eq; exact hbd_m x t1 t2 ht
            · have hjlt : j.1 < m := by omega
              have hlt' : ι j t1 < ι j t2 := hmono j ht
              have hb := hpinch_prev j hjlt (fun i => ι i (x i)) (ι j t1) (ι j t2) hlt'
              have h2 : Function.update (fun i => ι i (x i)) j (ι j t2) =
                  fun i => ι i (Function.update x j t2 i) := by
                funext i; by_cases hi : i = j <;> simp [hi]
              have h1 : Function.update (fun i => ι i (x i)) j (ι j t1) =
                  fun i => ι i (Function.update x j t1 i) := by
                funext i; by_cases hi : i = j <;> simp [hi]
              dsimp only [E_out]; rwa [h2, h1] at hb
    obtain ⟨E1, hP1, hord1, hexp1, hpinch1⟩ := hiter (4 - r) le_rfl N_lex
    refine ⟨E1, hP1, hord1, hexp1, fun x y hagree => ?_⟩
    let z : Fin 4 → Fin N_lex := fun i => max (x i) (y i)
    have hyz : (E1 y).area ≤ (E1 z).area :=
      ShapeEllipse.subset_area_le ((hord1 y z).1 (fun i => le_max_right _ _))
    let u : ℕ → (Fin 4 → Fin N_lex) := fun k i => if i.1 < k then z i else x i
    have hu0 : u 0 = x := by funext i; simp [u]
    have hu4 : u 4 = z := by funext i; simp [u, i.2]
    have hstep_u : ∀ k : Fin 4, (E1 (u (k.1 + 1))).area ≤ (1 + δ) * (E1 (u k.1)).area := fun k => by
      by_cases hk : k.1 < 4 - r
      · by_cases heq : x k = z k
        · have hsame : u (k.1 + 1) = u k.1 := by
            funext i
            by_cases hi : i.1 < k.1
            · simp [u, hi, show i.1 < k.1 + 1 by omega]
            · by_cases hik : i = k
              · subst hik; simp [u, heq]
              · have h1 : ¬ (i.1 < k.1 + 1) := by
                  have hne : i.1 ≠ k.1 := fun h => hik (Fin.ext h); omega
                simp [u, hi, h1]
          rw [hsame]; nlinarith [(E1 (u k.1)).area_pos]
        · have hlt : x k < z k := lt_of_le_of_ne (le_max_left _ _) heq
          have hupd1 : u (k.1 + 1) = Function.update (u k.1) k (z k) := by
            funext i
            by_cases hik : i = k
            · subst hik; simp [u]
            · have hiff : i.1 < k.1 + 1 ↔ i.1 < k.1 := by
                have hne : i.1 ≠ k.1 := fun h => hik (Fin.ext h); omega
              simp [u, hik, hiff]
          have hupd0 : u k.1 = Function.update (u k.1) k (x k) := by
            funext i
            by_cases hik : i = k
            · subst hik; simp [u]
            · simp [hik]
          rw [hupd1]
          conv_rhs => rw [hupd0]
          exact hpinch1 k hk (u k.1) (x k) (z k) hlt
      · have hagree_k : x k = z k := by
          have hk' : 4 - r ≤ k.1 := by omega
          simp [z, hagree k hk']
        have hsame : u (k.1 + 1) = u k.1 := by
          funext i
          by_cases hi : i.1 < k.1
          · simp [u, hi, show i.1 < k.1 + 1 by omega]
          · by_cases hik : i = k
            · subst hik; simp [u, hagree_k]
            · have h1 : ¬ (i.1 < k.1 + 1) := by
                have hne : i.1 ≠ k.1 := fun h => hik (Fin.ext h); omega
              simp [u, hi, h1]
        rw [hsame]; nlinarith [(E1 (u k.1)).area_pos]
    have h01 : (E1 (u 1)).area ≤ (1 + δ) * (E1 x).area := by simpa [hu0] using hstep_u 0
    have h12 : (E1 (u 2)).area ≤ (1 + δ) * (E1 (u 1)).area := hstep_u 1
    have h23 : (E1 (u 3)).area ≤ (1 + δ) * (E1 (u 2)).area := hstep_u 2
    have h34 : (E1 z).area ≤ (1 + δ) * (E1 (u 3)).area := by simpa [hu4] using hstep_u 3
    have h1p : (0 : ℝ) ≤ 1 + δ := by linarith
    have hxz : (E1 z).area ≤ (1 + δ) ^ 4 * (E1 x).area := by
      calc (E1 z).area ≤ (1 + δ) * (E1 (u 3)).area := h34
        _ ≤ (1 + δ) * ((1 + δ) * (E1 (u 2)).area) := mul_le_mul_of_nonneg_left h23 h1p
        _ ≤ (1 + δ) * ((1 + δ) * ((1 + δ) * (E1 (u 1)).area)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h12 h1p) h1p
        _ ≤ (1 + δ) * ((1 + δ) * ((1 + δ) * ((1 + δ) * (E1 x).area))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h01 h1p) h1p) h1p
        _ = (1 + δ) ^ 4 * (E1 x).area := by ring
    calc (E1 y).area ≤ (E1 z).area := hyz
      _ ≤ (1 + δ) ^ 4 * (E1 x).area := hxz
      _ ≤ (1 + ε) * (E1 x).area := mul_le_mul_of_nonneg_right hδ4 (le_of_lt (E1 x).area_pos)
  obtain ⟨E1, hP1, hord1, hexp1, hpinch1⟩ := hstep1
  have hmono_area : Monotone (fun x => (E1 x).area) := fun x y hxy =>
    ShapeEllipse.subset_area_le ((hord1 x y).1 hxy)
  obtain ⟨ι, active, σ, hmono, hnd, _hσ, hσpos, hdep, hlex, _⟩ := hN_lex (fun x => (E1 x).area)
  let E2 : (Fin 4 → Fin M_lex) → ShapeEllipse := fun x => E1 (fun i => ι i (x i))
  have hord2 : ∀ x y, x ≤ y ↔ (E2 x).toSet ⊆ (E2 y).toSet := fun x y => by
    rw [← hord1]
    exact ⟨fun h i => (hmono i).monotone (h i), fun h i => (hmono i).le_iff_le.1 (h i)⟩
  have hexp2 : ∀ (j : Fin 4), 4 - r ≤ j.1 →
      ∀ (x : Fin 4 → Fin M_lex) (hx : (x j).1 + 1 < M_lex),
        2 * (E2 x).area ≤ (E2 (Function.update x j ⟨(x j).1 + 1, hx⟩)).area := fun j hj x hx => by
    have h := area_step_pow_two hord1 (hexp1 j hj)
      (fun i => ι i (x i))
      (fun i => ι i (Function.update x j ⟨(x j).1 + 1, hx⟩ i))
      (fun i hi => by simp [hi])
      1
      (by simp only [Function.update_self]; exact Nat.succ_le_of_lt (hmono j (Fin.lt_def.2 (Nat.lt_succ_self _))))
    simpa [E2] using h
  have hpinch2 : ∀ x y : Fin 4 → Fin M_lex, (∀ k : Fin 4, 4 - r ≤ k.1 → x k = y k) →
      (E2 y).area ≤ (1 + ε) * (E2 x).area := fun x y hagree =>
    hpinch1 (fun i => ι i (x i)) (fun i => ι i (y i)) (fun k hk => by rw [hagree k hk])
  have h0_lt : 0 < M_lex := by omega
  have h1_lt : 1 < M_lex := by omega
  have hexp_mem : ∀ j : Fin 4, 4 - r ≤ j.1 → j ∈ active := by
    intro j hj
    by_contra hnot
    let x0 : Fin 4 → Fin M_lex := fun _ => ⟨0, h0_lt⟩
    let x1 : Fin 4 → Fin M_lex := Function.update x0 j ⟨1, h1_lt⟩
    have heq : (E2 x0).area = (E2 x1).area := hdep x0 x1 (fun k hk => by
      have hne : k ≠ j := fun h => hnot (h ▸ hk)
      simp [x1, hne])
    have h2 := hexp2 j hj x0 h1_lt
    have hx1_eq : Function.update x0 j ⟨(x0 j).1 + 1, h1_lt⟩ = x1 := by
      funext i; by_cases hi : i = j <;> simp [x0, x1, hi]
    rw [hx1_eq, ← heq] at h2
    linarith [(E2 x0).area_pos]
  have hno_pinch_before_exp : ∀ (i j : Fin 4), i.1 < 4 - r → 4 - r ≤ j.1 →
      i ∉ active.takeWhile (· ≠ j) := by
    intro i j hi hj hmem
    rw [takeWhile_ne_eq_take_idxOf active j (hexp_mem j hj)] at hmem
    have hi_act : i ∈ active := List.mem_of_mem_take hmem
    have hidx_lt : active.idxOf i < active.idxOf j := by
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨idx, hidx_lt, heq⟩ := hmem
      rw [List.length_take] at hidx_lt
      have hidx_j : idx < active.idxOf j := lt_of_le_of_lt (le_rfl) (lt_of_lt_of_le hidx_lt (min_le_left _ _))
      have hidx_len : idx < active.length := lt_of_lt_of_le hidx_lt (min_le_right _ _)
      have hget : active[idx]'hidx_len = i := by simpa [List.getElem_take] using heq
      rw [← hget, idxOf_getElem_of_nodup hnd hidx_len]
      exact hidx_j
    have htw_ne : ∀ q ∈ active.takeWhile (· ≠ i), q ≠ i ∧ q ≠ j := by
      intro q hq
      rw [takeWhile_ne_eq_take_idxOf active i hi_act, List.mem_iff_getElem] at hq
      obtain ⟨idx, hidx_lt, heq⟩ := hq
      rw [List.length_take] at hidx_lt
      have hidx_i : idx < active.idxOf i := lt_of_lt_of_le hidx_lt (min_le_left _ _)
      have hidx_len : idx < active.length := lt_of_lt_of_le hidx_lt (min_le_right _ _)
      have hget : active[idx]'hidx_len = q := by simpa [List.getElem_take] using heq
      have hqidx : active.idxOf q = idx := by rw [← hget, idxOf_getElem_of_nodup hnd hidx_len]
      exact ⟨fun h => by rw [h] at hqidx; omega, fun h => by rw [h] at hqidx; omega⟩
    let x0 : Fin 4 → Fin M_lex := fun _ => ⟨0, h0_lt⟩
    let xj : Fin 4 → Fin M_lex := Function.update x0 j ⟨1, h1_lt⟩
    let xi : Fin 4 → Fin M_lex := Function.update x0 i ⟨1, h1_lt⟩
    have hlt_lex : (E2 xj).area < (E2 xi).area := by
      refine hlex xj xi i hi_act (fun q hq => ?_) (Or.inl ⟨hσpos hmono_area i hi_act, ?_⟩)
      · obtain ⟨hqi, hqj⟩ := htw_ne q hq
        simp [xj, xi, hqi, hqj]
      · have hij : i ≠ j := fun h => by rw [h] at hi; omega
        apply Fin.lt_def.2
        simp only [xj, xi, Function.update_of_ne hij, Function.update_self, x0]
        decide
    have hbig : 2 * (E2 x0).area ≤ (E2 xj).area := by
      have h := hexp2 j hj x0 h1_lt
      have heq : Function.update x0 j ⟨(x0 j).1 + 1, h1_lt⟩ = xj := by
        funext a; by_cases ha : a = j <;> simp [x0, xj, ha]
      rwa [heq] at h
    have hsmall : (E2 xi).area ≤ (1 + ε) * (E2 x0).area :=
      hpinch2 x0 xi (fun k hk => by
        have hki : k ≠ i := fun h => by rw [h] at hk; omega
        simp [xi, hki])
    nlinarith [(E2 x0).area_pos, hε_le_half]
  have hlen_r : r ≤ active.length := by
    let S : Finset (Fin 4) := Finset.univ.filter (fun j : Fin 4 => 4 - r ≤ j.1)
    have hsub : S ⊆ active.toFinset := fun j hj => by
      rw [List.mem_toFinset]
      exact hexp_mem j (Finset.mem_filter.1 hj).2
    have hcardS : S.card = r := by
      have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    have hle := Finset.card_le_card hsub
    rw [hcardS] at hle
    exact hle.trans (List.toFinset_card_le active)
  have hfirst_exp : ∀ idx : ℕ, (hidx : idx < r) → 4 - r ≤ (active[idx]'(by omega)).1 := by
    intro idx hidx
    by_contra hlt
    have hpi : (active[idx]'(by omega)).1 < 4 - r := by omega
    have hex_j : ∃ j : Fin 4, 4 - r ≤ j.1 ∧ idx < active.idxOf j := by
      by_contra hall
      push Not at hall
      let S : Finset (Fin 4) := Finset.univ.filter (fun j : Fin 4 => 4 - r ≤ j.1)
      have hcardS : S.card = r := by
        have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
      have hsub : S ⊆ (active.take idx).toFinset := fun j hj => by
        rw [List.mem_toFinset]
        have hj4 : 4 - r ≤ j.1 := (Finset.mem_filter.1 hj).2
        have hle := hall j hj4
        have hne : active.idxOf j ≠ idx := fun h => by
          have hget := List.getElem_idxOf (h := List.idxOf_lt_length_of_mem (hexp_mem j hj4))
          have h1 : active[idx]'(by omega) = j := by simpa [h] using hget
          rw [h1] at hpi; omega
        have hlt_idx : active.idxOf j < idx := lt_of_le_of_ne hle hne
        have hmem_take : active[active.idxOf j]'(List.idxOf_lt_length_of_mem (hexp_mem j hj4)) ∈
            active.take idx := by
          rw [List.mem_iff_getElem]
          refine ⟨active.idxOf j, by simp; omega, by simp⟩
        simpa [List.getElem_idxOf] using hmem_take
      have hle := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
      rw [hcardS, List.length_take] at hle
      omega
    obtain ⟨j, hj4, hjidx⟩ := hex_j
    have hmem_tw : active[idx]'(by omega) ∈ active.takeWhile (· ≠ j) := by
      rw [takeWhile_ne_eq_take_idxOf active j (hexp_mem j hj4), List.mem_iff_getElem]
      refine ⟨idx, by simp; omega, by simp⟩
    exact hno_pinch_before_exp (active[idx]'(by omega)) j hpi hj4 hmem_tw
  let f_perm : Fin 4 → Fin 4 := fun k =>
    if hk : 4 - r ≤ k.1 then active[3 - k.1]'(by omega) else k
  have hf_inj : Function.Injective f_perm := by
    intro a b hab
    by_cases ha : 4 - r ≤ a.1 <;> by_cases hb : 4 - r ≤ b.1
    · simp only [f_perm, ha, hb, ↓reduceDIte] at hab
      have hidx_eq := (List.Nodup.getElem_inj_iff hnd).1 hab
      ext; omega
    · simp only [f_perm, ha, hb, ↓reduceDIte] at hab
      have hge := hfirst_exp (3 - a.1) (by omega)
      rw [hab] at hge; omega
    · simp only [f_perm, ha, hb, ↓reduceDIte] at hab
      have hge := hfirst_exp (3 - b.1) (by omega)
      rw [← hab] at hge; omega
    · simp only [f_perm, ha, hb, ↓reduceDIte] at hab; exact hab
  let σ_perm : Equiv.Perm (Fin 4) := Equiv.ofBijective f_perm (Finite.injective_iff_bijective.1 hf_inj)
  let s : ℕ := n + 2
  let embed : (Fin 4 → Fin (n + 2)) → (Fin 4 → Fin M_lex) := fun x i =>
    let k := σ_perm.symm i
    if 4 - r ≤ k.1 then ⟨s * (x k).1, by
      have := (x k).2; dsimp [s, M_lex]; nlinarith⟩
    else ⟨(x k).1, by
      have := (x k).2; dsimp [M_lex]; nlinarith⟩
  let E_fin : (Fin 4 → Fin (n + 2)) → ShapeEllipse := fun x => E2 (embed x)
  refine ⟨E_fin, fun _ => hP1 _, fun x y => ?_, fun x y hagree => ?_, fun j hj x y hagree hlt => ?_⟩
  · rw [← hord2]
    constructor
    · intro hxy i
      dsimp only [embed]
      split_ifs
      · exact Fin.le_def.2 (Nat.mul_le_mul_left s (Fin.le_def.1 (hxy (σ_perm.symm i))))
      · exact Fin.le_def.2 (Fin.le_def.1 (hxy (σ_perm.symm i)))
    · intro hsub k
      have hk := hsub (σ_perm k)
      dsimp only [embed] at hk
      rw [Equiv.symm_apply_apply] at hk
      split_ifs at hk
      · exact Fin.le_def.2 (Nat.le_of_mul_le_mul_left (Fin.le_def.1 hk) (by dsimp [s]; omega))
      · exact Fin.le_def.2 (Fin.le_def.1 hk)
  · have hp := hpinch2 (embed x) (embed y) fun i hi => by
      have hk_ge : 4 - r ≤ (σ_perm.symm i).1 := by
        by_contra hlt'
        have h1 : σ_perm (σ_perm.symm i) = σ_perm.symm i := by
          have hf : σ_perm (σ_perm.symm i) = f_perm (σ_perm.symm i) := rfl
          rw [hf]; simp only [f_perm, hlt', ↓reduceDIte]
        rw [Equiv.apply_symm_apply] at h1
        rw [h1] at hi; omega
      dsimp only [embed]
      rw [hagree (σ_perm.symm i) hk_ge]
    have hpos := (E2 (embed x)).area_pos
    calc (E_fin y).area ≤ (1 + ε) * (E_fin x).area := hp
      _ ≤ (1 + 1 / ((n + 1 : ℕ) : ℝ)) * (E_fin x).area :=
          mul_le_mul_of_nonneg_right (by linarith [hε_le_n]) (le_of_lt hpos)
  · let p_j : Fin 4 := σ_perm j
    have hpj_eq : p_j = active[3 - j.1]'(by omega) := by
      have hf : σ_perm j = f_perm j := rfl
      dsimp only [p_j]; rw [hf]; simp only [f_perm, hj, ↓reduceDIte]
    have hpj_mem : p_j ∈ active := by rw [hpj_eq]; exact List.getElem_mem _
    have htw_eq : active.takeWhile (· ≠ p_j) = active.take (3 - j.1) := by
      rw [takeWhile_ne_eq_take_idxOf active p_j hpj_mem, hpj_eq, idxOf_getElem_of_nodup hnd]
    let z0 : Fin 4 → Fin M_lex := fun i =>
      if i = p_j then ⟨s * (x j).1 + 1, by
        have := (x j).2; dsimp [s, M_lex]; nlinarith⟩
      else if j.1 < (σ_perm.symm i).1 then embed y i
      else ⟨0, h0_lt⟩
    have hlex_step : (E2 (embed x)).area < (E2 z0).area := by
      refine hlex (embed x) z0 p_j hpj_mem (fun q hq => ?_) (Or.inl ⟨hσpos hmono_area p_j hpj_mem, ?_⟩)
      · rw [htw_eq, List.mem_iff_getElem] at hq
        obtain ⟨idx, hidx_lt, hq_eq⟩ := hq
        rw [List.length_take] at hidx_lt
        have hidx_lt' : idx < 3 - j.1 := lt_of_lt_of_le hidx_lt (min_le_left _ _)
        let k_q : Fin 4 := ⟨3 - idx, by omega⟩
        have hkq_gt : j.1 < k_q.1 := by simp [k_q]; omega
        have hkq_ge : 4 - r ≤ k_q.1 := by omega
        have hfkq : σ_perm k_q = q := by
          have hf : σ_perm k_q = f_perm k_q := rfl
          rw [hf]
          simp only [f_perm, hkq_ge, ↓reduceDIte, k_q]
          have hsub : 3 - (3 - idx) = idx := by omega
          simpa [hsub] using hq_eq
        have hsymm : σ_perm.symm q = k_q := by rw [← hfkq, Equiv.symm_apply_apply]
        have hqp : q ≠ p_j := fun h => by
          have hjk : k_q = j := σ_perm.injective (hfkq.trans h)
          rw [hjk] at hkq_gt; omega
        dsimp only [z0]
        simp only [hqp, ↓reduceIte, hsymm, hkq_gt]
        dsimp only [embed]
        rw [hsymm, hagree k_q hkq_gt]
      · apply Fin.lt_def.2
        dsimp only [z0, embed]
        have hsymm : σ_perm.symm p_j = j := Equiv.symm_apply_apply σ_perm j
        simp only [↓reduceIte, hsymm, hj]
        omega
    have hpow_step : (2 : ℝ) ^ (n + 1) * (E2 z0).area ≤ (E2 (embed y)).area := by
      have hpj_ge : 4 - r ≤ p_j.1 := by
        rw [hpj_eq]; exact hfirst_exp (3 - j.1) (by omega)
      refine area_step_pow_two hord2 (hexp2 p_j hpj_ge) z0 (embed y) (fun i hi => ?_) (n + 1) ?_
      · dsimp only [z0]
        simp only [hi, ↓reduceIte]
        split_ifs
        · exact le_rfl
        · exact Fin.zero_le _
      · dsimp only [z0, embed]
        have hsymm : σ_perm.symm p_j = j := Equiv.symm_apply_apply σ_perm j
        simp only [↓reduceIte, hsymm, hj]
        have hxy : (x j).1 + 1 ≤ (y j).1 := Nat.succ_le_of_lt (Fin.lt_def.1 hlt)
        dsimp [s]; nlinarith
    have hpos_x := (E2 (embed x)).area_pos
    calc ((n + 2 : ℕ) : ℝ) * (E_fin x).area
        ≤ (2 : ℝ) ^ (n + 1) * (E2 (embed x)).area :=
          mul_le_mul_of_nonneg_right h2pow (le_of_lt hpos_x)
      _ ≤ (2 : ℝ) ^ (n + 1) * (E2 z0).area :=
          mul_le_mul_of_nonneg_left (le_of_lt hlex_step) (by positivity)
      _ ≤ (E_fin y).area := hpow_step

/-- **Theorem 5.1 (Hierarchical Area Dominance, Generalized with Pointwise Predicate `P`)**:
From arbitrarily large uniform diagonal `γ₀`-growth real ellipse grids satisfying `P`, passes
to `K = ultraReal` to produce an exact hierarchical `K`-ellipse order
`E : (Fin 4 → ℕ) → ShapeEllipseU ultraReal` with maximal exponential-axis count `r ∈ {1, 2, 3, 4}`
whose coordinates satisfy `P` at every stage. -/
theorem thm_5_1_hier_area_general {P : ShapeEllipse → Prop} {γ₀ : ℝ} (hγ : 1 < γ₀)
    (hdiag : ∀ M : ℕ, ∃ E : (Fin 4 → Fin M) → ShapeEllipse,
      (∀ x, P (E x)) ∧
      (∀ x y, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet) ∧
      (∀ (x : Fin 4 → Fin M) (hx : ∀ i, (x i).1 + 1 < M),
        γ₀ * (E x).area ≤ (E (fun i => ⟨(x i).1 + 1, hx i⟩)).area)) :
    ∃ (r : ℕ) (E : (Fin 4 → ℕ) → ShapeEllipseU ultraReal),
      IsHierarchicalOrder ultraReal r E ∧
      (∀ x : Fin 4 → ℕ, ∀ᶠ n in (defaultUltra : Filter ℕ),
        P (repEllipseU (E x) n).toRealEllipse) := by
  classical
  have h1 : ∀ M, HasRExpAxes P 1 M := hasRExpAxes_one_of_diag_growth hγ hdiag
  obtain ⟨r, hr1, hr4, hAll, hMax⟩ :
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ 4 ∧ (∀ M, HasRExpAxes P r M) ∧
        (r < 4 → ∃ M_bad, ¬ HasRExpAxes P (r + 1) M_bad) := by
    by_cases h4 : ∀ M, HasRExpAxes P 4 M
    · exact ⟨4, by decide, le_rfl, h4, fun h => absurd h (by omega)⟩
    · by_cases h3 : ∀ M, HasRExpAxes P 3 M
      · exact ⟨3, by decide, by decide, h3, fun _ => by push Not at h4; exact h4⟩
      · by_cases h2 : ∀ M, HasRExpAxes P 2 M
        · exact ⟨2, by decide, by decide, h2, fun _ => by push Not at h3; exact h3⟩
        · exact ⟨1, le_rfl, by decide, h1, fun _ => by push Not at h2; exact h2⟩
  let stage := fun n => Classical.choose (hier_stage_real hr1 hr4 hAll hMax n)
  have hstage := fun n => Classical.choose_spec (hier_stage_real hr1 hr4 hAll hMax n)
  let seq : (Fin 4 → ℕ) → ℕ → ShapeEllipseU .real := fun x n =>
    if hx : ∀ i, x i < n + 2 then ofRealEllipse (stage n (fun i => ⟨x i, hx i⟩))
    else unitDisk .real
  let E : (Fin 4 → ℕ) → ShapeEllipseU ultraReal := fun x =>
    mkEllipseU (F := fun _ => .real) (U := defaultUltra) (seq x)
  have hbound : ∀ x : Fin 4 → ℕ, ∀ᶠ n in (defaultUltra : Filter ℕ), ∀ i : Fin 4, x i < n + 2 := fun x => by
    let N₀ := max (max (x 0) (x 1)) (max (x 2) (x 3))
    refine eventually_defaultUltra_of_forall_ge N₀ fun n hn i => ?_
    have hle : x i ≤ N₀ := by
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    omega
  refine ⟨r, E, ⟨hr1, hr4, ?_, ?_, ?_⟩, ?_⟩
  · intro x y
    change x ≤ y ↔ (mkEllipseU (F := fun _ => .real) (U := defaultUltra) (seq x)).toSet ⊆
      (mkEllipseU (F := fun _ => .real) (U := defaultUltra) (seq y)).toSet
    rw [toSet_subset_mkEllipseU_iff]
    constructor
    · intro hxy
      refine ((hbound x).and (hbound y)).mono fun n ⟨hx, hy⟩ => ?_
      simp only [seq, hx, hy]
      exact ((hstage n).2.1 _ _).1 (fun i => Fin.le_def.2 (hxy i))
    · intro hsub
      obtain ⟨n, hx, hy, hsub_n⟩ := ((hbound x).and ((hbound y).and hsub)).exists
      simp only [seq, hx, hy] at hsub_n
      intro i
      exact Fin.le_def.1 (((hstage n).2.1 _ _).2 hsub_n i)
  · intro j hj x y hagree hlt
    rw [isLittleO_pos_iff (le_of_lt (E x).area_pos) (E y).area_pos]
    intro C hC
    obtain ⟨N_C, hNC⟩ := exists_nat_gt C
    change ofReal (.ultra (fun _ => .real) defaultUltra) C *
        (mkEllipseU (F := fun _ => .real) (U := defaultUltra) (seq x)).area ≤
      (mkEllipseU (F := fun _ => .real) (U := defaultUltra) (seq y)).area
    rw [ofReal_ultra, area_mkEllipseU, area_mkEllipseU, mkU_mul, mkU_le_iff]
    refine ((hbound x).and ((hbound y).and (eventually_defaultUltra_of_forall_ge N_C fun _ h => h))).mono
      fun n ⟨hx, hy, hnC⟩ => ?_
    simp only [seq, hx, hy]
    have hC_le : C ≤ ((n + 2 : ℕ) : ℝ) := by
      have : (N_C : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hnC
      push_cast; linarith
    have hdom := (hstage n).2.2.2 j hj (fun i => ⟨x i, hx i⟩) (fun i => ⟨y i, hy i⟩)
      (fun k hk => Fin.ext (hagree k hk)) (Fin.lt_def.2 hlt)
    have hpos := (stage n (fun i => ⟨x i, hx i⟩)).area_pos
    change C * (stage n _).area ≤ (stage n _).area
    exact (mul_le_mul_of_nonneg_right hC_le (le_of_lt hpos)).trans hdom
  · intro x y hagree ε hε
    obtain ⟨N_ε, hNε⟩ := exists_nat_gt ε⁻¹
    change |(mkEllipseU (F := fun _ => .real) (U := defaultUltra) (seq y)).area /
        (mkEllipseU (F := fun _ => .real) (U := defaultUltra) (seq x)).area - 1| ≤
      ofReal (.ultra (fun _ => .real) defaultUltra) ε
    rw [area_mkEllipseU, area_mkEllipseU, mkU_div, mkU_one, mkU_sub, mkU_abs, ofReal_ultra, mkU_le_iff]
    refine ((hbound x).and ((hbound y).and (eventually_defaultUltra_of_forall_ge N_ε fun _ h => h))).mono
      fun n ⟨hx, hy, hnε⟩ => ?_
    simp only [seq, hx, hy]
    have hinv : 1 / ((n + 1 : ℕ) : ℝ) ≤ ε := by
      have h1 : ε⁻¹ < ((n + 1 : ℕ) : ℝ) := by
        have : (N_ε : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hnε
        push_cast; linarith
      rw [one_div, inv_le_comm₀ (by positivity) hε]
      exact le_of_lt h1
    have h1 := (hstage n).2.2.1 (fun i => ⟨x i, hx i⟩) (fun i => ⟨y i, hy i⟩)
      (fun k hk => Fin.ext (hagree k hk))
    have h2 := (hstage n).2.2.1 (fun i => ⟨y i, hy i⟩) (fun i => ⟨x i, hx i⟩)
      (fun k hk => Fin.ext (hagree k hk).symm)
    have hpx := (stage n (fun i => ⟨x i, hx i⟩)).area_pos
    have hpy := (stage n (fun i => ⟨y i, hy i⟩)).area_pos
    change |(stage n _).area / (stage n _).area - 1| ≤ ε
    rw [abs_le]
    constructor
    · have hlow : 1 / (1 + 1 / ((n + 1 : ℕ) : ℝ)) ≤
          (stage n (fun i => ⟨y i, hy i⟩)).area / (stage n (fun i => ⟨x i, hx i⟩)).area := by
        rw [div_le_div_iff₀ (by positivity) hpx]; linarith
      have hstep : 1 - 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / (1 + 1 / ((n + 1 : ℕ) : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have : 0 ≤ (1 / ((n + 1 : ℕ) : ℝ)) ^ 2 := sq_nonneg _
        nlinarith
      linarith
    · have hhi : (stage n (fun i => ⟨y i, hy i⟩)).area / (stage n (fun i => ⟨x i, hx i⟩)).area ≤
          1 + 1 / ((n + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hpx]; linarith
      linarith
  · intro x
    have hrep : ∀ᶠ n in (defaultUltra : Filter ℕ), repEllipseU (E x) n = seq x n := by
      have heq := mkEllipseU_repEllipseU (E x)
      have hcx := congrArg ShapeEllipseU.cx heq
      have hcy := congrArg ShapeEllipseU.cy heq
      have hs11 := congrArg ShapeEllipseU.s11 heq
      have hs12 := congrArg ShapeEllipseU.s12 heq
      have hs22 := congrArg ShapeEllipseU.s22 heq
      change mkU (fun n => (repEllipseU (E x) n).cx) = mkU (fun n => (seq x n).cx) at hcx
      change mkU (fun n => (repEllipseU (E x) n).cy) = mkU (fun n => (seq x n).cy) at hcy
      change mkU (fun n => (repEllipseU (E x) n).s11) = mkU (fun n => (seq x n).s11) at hs11
      change mkU (fun n => (repEllipseU (E x) n).s12) = mkU (fun n => (seq x n).s12) at hs12
      change mkU (fun n => (repEllipseU (E x) n).s22) = mkU (fun n => (seq x n).s22) at hs22
      rw [mkU_eq_iff] at hcx hcy hs11 hs12 hs22
      exact (hcx.and (hcy.and (hs11.and (hs12.and hs22)))).mono fun n ⟨a, b, c, d, e⟩ =>
        ShapeEllipseU.ext a b c d e
    refine ((hbound x).and hrep).mono fun n ⟨hx, hr⟩ => ?_
    rw [hr]
    simp only [seq, hx]
    exact (hstage n).1 _

/-- **Theorem 5.1 (Standard Form)**: From `∀ M, HasExpAreaGridEmbedding M`, passes to `K = ultraReal`
to yield a hierarchical `K`-ellipse order with `r ∈ {1, 2, 3, 4}`. -/
theorem thm_5_1_hier_area (hExp : ∀ M : ℕ, HasExpAreaGridEmbedding M) :
    ∃ (r : ℕ) (E : (Fin 4 → ℕ) → ShapeEllipseU ultraReal),
      IsHierarchicalOrder ultraReal r E := by
  have hdiag : ∀ M : ℕ, ∃ E : (Fin 4 → Fin M) → ShapeEllipse,
      (∀ _ : Fin 4 → Fin M, True) ∧
      (∀ x y, x ≤ y ↔ (E x).toSet ⊆ (E y).toSet) ∧
      (∀ (x : Fin 4 → Fin M) (hx : ∀ i, (x i).1 + 1 < M),
        2 * (E x).area ≤ (E (fun i => ⟨(x i).1 + 1, hx i⟩)).area) := by
    intro M
    obtain ⟨E, hord, hstep⟩ := hExp M
    refine ⟨E, fun _ => trivial, hord, fun x hx => ?_⟩
    let y : Fin 3 → Fin M := fun i => x i.castSucc
    have hsnoc : Fin.snoc (α := fun _ => Fin M) y (x 3) = x := by
      funext i; fin_cases i <;> rfl
    have h1 := hstep y (x 3) (hx 3)
    rw [hsnoc] at h1
    have hle : Fin.snoc (α := fun _ => Fin M) y ⟨(x 3).1 + 1, hx 3⟩ ≤
        (fun i => ⟨(x i).1 + 1, hx i⟩) := fun i => by
      fin_cases i
      · exact Fin.le_def.2 (Nat.le_succ _)
      · exact Fin.le_def.2 (Nat.le_succ _)
      · exact Fin.le_def.2 (Nat.le_succ _)
      · exact le_rfl
    exact h1.trans (ShapeEllipse.subset_area_le ((hord _ _).1 hle))
  obtain ⟨r, E, hH, _⟩ := thm_5_1_hier_area_general (P := fun _ => True) one_lt_two hdiag
  exact ⟨r, E, hH⟩

/-! ### Part 2: Strict Interior Clearance for Common-Diameter Ellipses (`lem:clearance`) -/

/-- Exact vertical-slice completion of the square for any `ShapeEllipseU T`. -/
lemma mem_toSet_iff_vertical_slice {T : UltraTree} (e : ShapeEllipseU T) (p : T.carrier × T.carrier) :
    p ∈ e.toSet ↔
      (p.1 - e.cx) ^ 2 / e.s11 +
        (e.s11 / e.det) * (p.2 - (e.cy + (e.s12 / e.s11) * (p.1 - e.cx))) ^ 2 ≤ 1 := by
  have hs11 : e.s11 ≠ 0 := ne_of_gt e.hs11
  have hdet : e.det ≠ 0 := ne_of_gt e.det_pos
  have hid : e.s22 / e.det * (p.1 - e.cx) ^ 2 +
      2 * (-e.s12 / e.det) * (p.1 - e.cx) * (p.2 - e.cy) +
      e.s11 / e.det * (p.2 - e.cy) ^ 2 =
      (p.1 - e.cx) ^ 2 / e.s11 +
        (e.s11 / e.det) * (p.2 - (e.cy + (e.s12 / e.s11) * (p.1 - e.cx))) ^ 2 := by
    have hd : e.det = e.s11 * e.s22 - e.s12 ^ 2 := rfl
    field_simp [hs11, hdet]
    rw [hd]; ring
  change e.s22 / e.det * (p.1 - e.cx) ^ 2 +
      2 * (-e.s12 / e.det) * (p.1 - e.cx) * (p.2 - e.cy) +
      e.s11 / e.det * (p.2 - e.cy) ^ 2 ≤ 1 ↔ _
  rw [hid]

private lemma unitDisk_supportFn_e1 (T : UltraTree) :
    (unitDisk T).supportFn (1, 0) = 1 ∧ (unitDisk T).supportFn (-1, 0) = 1 := by
  constructor
  · simp only [supportFn, halfWidth, quadForm, unitDisk]
    have h : (1 : T.carrier) * 1 ^ 2 + 2 * 0 * 1 * 0 + 1 * 0 ^ 2 = 1 := by ring
    rw [h, sqrtU_one]; ring
  · simp only [supportFn, halfWidth, quadForm, unitDisk]
    have h : (1 : T.carrier) * (-1) ^ 2 + 2 * 0 * (-1) * 0 + 1 * 0 ^ 2 = 1 := by ring
    rw [h, sqrtU_one]; ring

private lemma supportFn_e1_eq {T : UltraTree} (E : ShapeEllipseU T) :
    E.supportFn (1, 0) = E.cx + sqrtU T E.s11 ∧
    E.supportFn (-1, 0) = -E.cx + sqrtU T E.s11 := by
  constructor
  · simp only [supportFn, halfWidth, quadForm]
    have h : E.s11 * 1 ^ 2 + 2 * E.s12 * 1 * 0 + E.s22 * 0 ^ 2 = E.s11 := by ring
    rw [h]; ring
  · simp only [supportFn, halfWidth, quadForm]
    have h : E.s11 * (-1) ^ 2 + 2 * E.s12 * (-1) * 0 + E.s22 * 0 ^ 2 = E.s11 := by ring
    rw [h]; ring

private lemma clearance_ell_params {T : UltraTree} {E : ShapeEllipseU T} {a₀ : T.carrier}
    (ha0_pos : 0 < a₀) (ha0_le : a₀ ≤ 1) (ha0_inf : IsInfinitesimal (1 - a₀))
    (hB : E.toSet ⊆ unitDisk2DU T) (hneg : (-a₀, 0) ∈ E.toSet) (hpos : (a₀, 0) ∈ E.toSet) :
    IsInfinitesimal E.cx ∧ IsInfinitesimal (E.s11 - 1) ∧ a₀ ≤ sqrtU T E.s11 ∧ sqrtU T E.s11 ≤ 1 := by
  have h1 := (subset_iff_supportFn_le T E (unitDisk T)).1 (by rwa [unitDisk_toSet]) (1, 0)
  have h2 := (subset_iff_supportFn_le T E (unitDisk T)).1 (by rwa [unitDisk_toSet]) (-1, 0)
  rw [(supportFn_e1_eq E).1, (unitDisk_supportFn_e1 T).1] at h1
  rw [(supportFn_e1_eq E).2, (unitDisk_supportFn_e1 T).2] at h2
  have hlo1 : a₀ ≤ E.cx + sqrtU T E.s11 := by
    have h := dot_le_supportFn T E hpos (1, 0)
    rw [(supportFn_e1_eq E).1] at h; linarith
  have hlo2 : a₀ ≤ -E.cx + sqrtU T E.s11 := by
    have h := dot_le_supportFn T E hneg (-1, 0)
    rw [(supportFn_e1_eq E).2] at h; linarith
  have hw_lo : a₀ ≤ sqrtU T E.s11 := by linarith
  have hw_hi : sqrtU T E.s11 ≤ 1 := by linarith
  have hcx_inf : IsInfinitesimal E.cx :=
    IsInfinitesimal.of_abs_le (by rw [abs_le, abs_of_nonneg (by linarith)]; constructor <;> linarith) ha0_inf
  have hs11_sq : (sqrtU T E.s11) ^ 2 = E.s11 := sqrtU_sq T (le_of_lt E.hs11)
  have hs11_lo : a₀ ^ 2 ≤ E.s11 := by rw [← hs11_sq]; nlinarith
  have hs11_hi : E.s11 ≤ 1 := by rw [← hs11_sq]; nlinarith [sqrtU_nonneg T E.s11]
  have hs11_inf : IsInfinitesimal (E.s11 - 1) := by
    have h2inf : IsInfinitesimal ((1 - a₀) * (1 + a₀)) :=
      ha0_inf.mul_finite ((isFinite_one T).add ⟨1, by rw [abs_of_pos ha0_pos]; simpa using ha0_le⟩)
    refine IsInfinitesimal.of_abs_le ?_ h2inf
    rw [abs_le, abs_of_nonneg (by nlinarith)]
    constructor <;> nlinarith
  exact ⟨hcx_inf, hs11_inf, hw_lo, hw_hi⟩

private lemma clearance_y_bound {T : UltraTree} {U : ShapeEllipseU T} {a₀ : T.carrier}
    (ha0_pos : 0 < a₀) (ha0_half : (1 / 2 : T.carrier) ≤ a₀)
    (hB : U.toSet ⊆ unitDisk2DU T) (hneg : (-a₀, 0) ∈ U.toSet) (hpos : (a₀, 0) ∈ U.toSet) :
    ∀ z ∈ U.toSet, |z.2| ≤ 4 * sqrtU T (U.det / U.s11) := by
  set bU := sqrtU T (U.det / U.s11)
  have hbU_pos : 0 < bU := sqrtU_pos T (div_pos U.det_pos U.hs11)
  have hbU_sq : bU ^ 2 = U.det / U.s11 := sqrtU_sq T (le_of_lt (div_pos U.det_pos U.hs11))
  let LU : T.carrier → T.carrier := fun x => U.cy + (U.s12 / U.s11) * (x - U.cx)
  have slice_le : ∀ p ∈ U.toSet, |p.2 - LU p.1| ≤ bU := fun p hp => by
    have h := (mem_toSet_iff_vertical_slice U p).1 hp
    have h1 : 0 ≤ (p.1 - U.cx) ^ 2 / U.s11 := div_nonneg (sq_nonneg _) (le_of_lt U.hs11)
    have h2 : (U.s11 / U.det) * (p.2 - LU p.1) ^ 2 ≤ 1 := by dsimp [LU]; linarith
    have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt (div_pos U.det_pos U.hs11))
    have hcancel : (U.det / U.s11) * ((U.s11 / U.det) * (p.2 - LU p.1) ^ 2) = (p.2 - LU p.1) ^ 2 := by
      field_simp [ne_of_gt U.hs11, ne_of_gt U.det_pos]
    have hsq : (p.2 - LU p.1) ^ 2 ≤ bU ^ 2 := by rw [hbU_sq]; linarith
    have hrt := sqrtU_le_sqrtU T hsq
    rwa [sqrtU_sq_eq_abs, sqrtU_sq_eq_abs, abs_of_pos hbU_pos] at hrt
  have hLU_pos : |LU a₀| ≤ bU := by simpa using slice_le (a₀, 0) hpos
  have hLU_neg : |LU (-a₀)| ≤ bU := by simpa using slice_le (-a₀, 0) hneg
  intro z hz
  have hBz := hB hz
  change z.1 ^ 2 + z.2 ^ 2 ≤ 1 at hBz
  have hz1 : |z.1| ≤ 1 := by
    have : z.1 ^ 2 ≤ 1 := by linarith [sq_nonneg z.2]
    rw [abs_le]; constructor <;> nlinarith
  have hdiff : |z.2 - LU z.1| ≤ bU := slice_le z hz
  have hLU_lin : LU z.1 = (LU a₀ + LU (-a₀)) / 2 + (z.1 / a₀) * ((LU a₀ - LU (-a₀)) / 2) := by
    dsimp [LU]; field_simp [ne_of_gt ha0_pos]; ring
  have hLU_bd : |LU z.1| ≤ 3 * bU := by
    rw [hLU_lin]
    have hmid1 : |(LU a₀ + LU (-a₀)) / 2| ≤ bU := by
      rw [abs_le] at hLU_pos hLU_neg ⊢; constructor <;> linarith
    have hmid2 : |(LU a₀ - LU (-a₀)) / 2| ≤ bU := by
      rw [abs_le] at hLU_pos hLU_neg ⊢; constructor <;> linarith
    have hdiv : |z.1 / a₀| ≤ 2 := by
      rw [abs_div, abs_of_pos ha0_pos, div_le_iff₀ ha0_pos]; linarith [hz1, ha0_half]
    calc |(LU a₀ + LU (-a₀)) / 2 + (z.1 / a₀) * ((LU a₀ - LU (-a₀)) / 2)|
        ≤ |(LU a₀ + LU (-a₀)) / 2| + |z.1 / a₀| * |(LU a₀ - LU (-a₀)) / 2| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ bU + 2 * bU := by nlinarith [abs_nonneg (z.1 / a₀), abs_nonneg ((LU a₀ - LU (-a₀)) / 2)]
      _ = 3 * bU := by ring
  have htri : |z.2| ≤ |z.2 - LU z.1| + |LU z.1| := by
    have : z.2 = (z.2 - LU z.1) + LU z.1 := by ring
    conv_lhs => rw [this]
    exact abs_add_le _ _
  linarith

private lemma clearance_centerline_inf {T : UltraTree} {V : ShapeEllipseU T} {a₀ : T.carrier}
    (ha0_pos : 0 < a₀) (ha0_half : (1 / 2 : T.carrier) ≤ a₀) (ha0_le : a₀ ≤ 1)
    (ha0_inf : IsInfinitesimal (1 - a₀))
    (hV_cx : IsInfinitesimal V.cx) (hV_s11 : IsInfinitesimal (V.s11 - 1))
    (hV_wlo : a₀ ≤ sqrtU T V.s11)
    (hV_neg : (-a₀, 0) ∈ V.toSet) (hV_pos : (a₀, 0) ∈ V.toSet)
    {s : T.carrier} (hs : s = a₀ ∨ s = -a₀) :
    IsInfinitesimal ((V.cy + (V.s12 / V.s11) * (s - V.cx)) / sqrtU T (V.det / V.s11)) := by
  set bV := sqrtU T (V.det / V.s11)
  have hbV_pos : 0 < bV := sqrtU_pos T (div_pos V.det_pos V.hs11)
  have hbV_sq : bV ^ 2 = V.det / V.s11 := sqrtU_sq T (le_of_lt (div_pos V.det_pos V.hs11))
  set LVs := V.cy + (V.s12 / V.s11) * (s - V.cx)
  have hmem : (s, 0) ∈ V.toSet := by rcases hs with rfl | rfl; exact hV_pos; exact hV_neg
  have hslice := (mem_toSet_iff_vertical_slice V (s, 0)).1 hmem
  have hsq_le : (LVs / bV) ^ 2 ≤ 1 - (s - V.cx) ^ 2 / V.s11 := by
    have h0 : (0 - LVs) ^ 2 = LVs ^ 2 := by ring
    have heq : (LVs / bV) ^ 2 = (V.s11 / V.det) * LVs ^ 2 := by
      rw [div_pow, hbV_sq]; field_simp [ne_of_gt V.hs11, ne_of_gt V.det_pos]
    rw [heq]; dsimp only [LVs] at h0 ⊢; linarith
  have hs_abs_le : |s| ≤ 1 := by
    rcases hs with rfl | rfl
    · rw [abs_of_pos ha0_pos]; exact ha0_le
    · rw [abs_neg, abs_of_pos ha0_pos]; exact ha0_le
  have hs_fin : IsFinite s := ⟨1, by simpa using hs_abs_le⟩
  have hs2_inf : IsInfinitesimal (s ^ 2 - 1) := by
    have hs_sq_eq : s ^ 2 - 1 = -(1 - a₀) * (1 + a₀) := by
      rcases hs with rfl | rfl <;> ring
    rw [hs_sq_eq]
    exact ha0_inf.neg.mul_finite ((isFinite_one T).add ⟨1, by rw [abs_of_pos ha0_pos]; simpa using ha0_le⟩)
  have hnum_inf : IsInfinitesimal (V.s11 - (s - V.cx) ^ 2) := by
    have h1 : V.s11 - (s - V.cx) ^ 2 = (V.s11 - 1) - (s ^ 2 - 1) + 2 * s * V.cx - V.cx ^ 2 := by ring
    rw [h1]
    have h2 : IsFinite (2 : T.carrier) := ⟨2, by rw [map_ofNat, abs_of_pos two_pos]⟩
    have h2fin : IsFinite (2 * s) := h2.mul hs_fin
    have hcx2 : IsInfinitesimal (V.cx ^ 2) := by
      simpa [sq] using hV_cx.isFinite.mul_infinitesimal hV_cx
    exact ((hV_s11.sub hs2_inf).add (h2fin.mul_infinitesimal hV_cx)).sub hcx2
  have hV_s11_ge : (1 / 4 : T.carrier) ≤ V.s11 := by
    have h1 := sqrtU_sq T (le_of_lt V.hs11); nlinarith [ha0_half, hV_wlo]
  have hrhs_inf : IsInfinitesimal (1 - (s - V.cx) ^ 2 / V.s11) := by
    have hrewrite : 1 - (s - V.cx) ^ 2 / V.s11 = (V.s11 - (s - V.cx) ^ 2) / V.s11 := by
      field_simp [ne_of_gt V.hs11]
    rw [hrewrite, div_eq_mul_inv]
    have hinv_fin : IsFinite (V.s11⁻¹) := ⟨4, by
      rw [abs_of_pos (inv_pos.2 V.hs11), map_ofNat, inv_le_comm₀ V.hs11 (by norm_num)]
      linarith⟩
    exact hnum_inf.mul_finite hinv_fin
  intro ε hε
  have hε2 := hrhs_inf (ε ^ 2) (sq_pos_of_pos hε)
  have hle_sq : (LVs / bV) ^ 2 ≤ (ofReal T ε) ^ 2 := by
    calc (LVs / bV) ^ 2 ≤ 1 - (s - V.cx) ^ 2 / V.s11 := hsq_le
      _ ≤ |1 - (s - V.cx) ^ 2 / V.s11| := le_abs_self _
      _ ≤ ofReal T (ε ^ 2) := hε2
      _ = (ofReal T ε) ^ 2 := by rw [map_pow]
  have hεT : 0 < ofReal T ε := by simpa [map_zero] using (ofReal_lt_iff T).2 hε
  have hrt := sqrtU_le_sqrtU T hle_sq
  rw [sqrtU_sq_eq_abs, sqrtU_sq_eq_abs, abs_of_pos hεT] at hrt
  exact hrt

/-- **Lemma 5.2 (Strict Interior Clearance for Common-Diameter Ellipses)**:
If `(-a₀, 0), (a₀, 0) ∈ U, V ⊆ B²_T` with `1 - a₀ ∈ m_T` and `Area(U) ≪ Area(V) ∈ m_T`,
then every spatial witness `z ∈ U \ V` obeys `st_T(z) ∈ {(-1, 0), (+1, 0)}`. -/
theorem lem_5_2_clearance {T : UltraTree} {U V : ShapeEllipseU T} {a₀ : T.carrier}
    (ha0_pos : 0 < a₀) (ha0_inf : IsInfinitesimal (1 - a₀))
    (hU_sub : U.toSet ⊆ unitDisk2DU T) (hV_sub : V.toSet ⊆ unitDisk2DU T)
    (hU_neg : (-a₀, 0) ∈ U.toSet) (hU_pos : (a₀, 0) ∈ U.toSet)
    (hV_neg : (-a₀, 0) ∈ V.toSet) (hV_pos : (a₀, 0) ∈ V.toSet)
    (hV_inf : IsInfinitesimal V.area)
    (hUV_dom : IsLittleO U.area V.area) :
    ∀ z : T.carrier × T.carrier, z ∈ U.toSet → z ∉ V.toSet →
      (st T z.1 = 1 ∨ st T z.1 = -1) ∧ st T z.2 = 0 := by
  have ha0_half : (1 / 2 : T.carrier) ≤ a₀ := by
    have h := ha0_inf (1 / 2) (by norm_num)
    rw [abs_le] at h
    have h2 : ofReal T (1 / 2 : ℝ) = (1 / 2 : T.carrier) := by
      rw [show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by norm_num, ofReal_ratCast]; norm_num
    rw [h2] at h; linarith
  have ha0_le : a₀ ≤ 1 := by
    have h2 := hU_sub hU_pos
    change a₀ ^ 2 + 0 ^ 2 ≤ 1 at h2
    nlinarith [sq_nonneg (a₀ - 1)]
  obtain ⟨_, _, hU_wlo, _⟩ := clearance_ell_params ha0_pos ha0_le ha0_inf hU_sub hU_neg hU_pos
  obtain ⟨hV_cx, hV_s11, hV_wlo, hV_whi⟩ := clearance_ell_params ha0_pos ha0_le ha0_inf hV_sub hV_neg hV_pos
  set bU := sqrtU T (U.det / U.s11)
  set bV := sqrtU T (V.det / V.s11)
  have hbU_pos : 0 < bU := sqrtU_pos T (div_pos U.det_pos U.hs11)
  have hbV_pos : 0 < bV := sqrtU_pos T (div_pos V.det_pos V.hs11)
  have hbV_sq : bV ^ 2 = V.det / V.s11 := sqrtU_sq T (le_of_lt (div_pos V.det_pos V.hs11))
  have harea_b : ∀ E : ShapeEllipseU T, E.area = piU T * sqrtU T E.s11 * sqrtU T (E.det / E.s11) := fun E => by
    rw [area, mul_assoc, ← sqrtU_mul T (le_of_lt E.hs11), mul_div_cancel₀ _ (ne_of_gt E.hs11)]
  have hbV_inf : IsInfinitesimal bV := by
    have hpi : 0 < piU T := piU_pos T
    have h2le : piU T * bV ≤ 2 * V.area := by
      have hvw : (1 / 2 : T.carrier) ≤ sqrtU T V.s11 := le_trans ha0_half hV_wlo
      rw [harea_b V]
      have h1 : piU T * (1 / 2) ≤ piU T * sqrtU T V.s11 :=
        mul_le_mul_of_nonneg_left hvw (le_of_lt hpi)
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hbV_pos)
      linarith
    have h1 : bV ≤ (2 / piU T) * V.area := by
      calc bV = (piU T * bV) / piU T := by field_simp [ne_of_gt hpi]
        _ ≤ (2 * V.area) / piU T := div_le_div_of_nonneg_right h2le (le_of_lt hpi)
        _ = (2 / piU T) * V.area := by ring
    have hfin : IsFinite (2 / piU T) := ⟨2 / Real.pi, by
      have heq : ofReal T (2 / Real.pi) = 2 / piU T := by rw [map_div₀, map_ofNat]; rfl
      rw [heq, abs_of_pos (div_pos two_pos hpi)]⟩
    exact IsInfinitesimal.of_abs_le
      (by rw [abs_of_pos hbV_pos, abs_of_pos (mul_pos (div_pos two_pos hpi) V.area_pos)]; exact h1)
      (hfin.mul_infinitesimal hV_inf)
  have hb_dom : IsLittleO bU bV := by
    rw [isLittleO_pos_iff (le_of_lt hbU_pos) hbV_pos]
    intro C hC
    have h2C := (isLittleO_pos_iff (le_of_lt U.area_pos) V.area_pos).1 hUV_dom (2 * C) (by positivity)
    rw [harea_b U, harea_b V, map_mul, map_ofNat] at h2C
    have hpi : 0 < piU T := piU_pos T
    have huw : (1 / 2 : T.carrier) ≤ sqrtU T U.s11 := le_trans ha0_half hU_wlo
    have hCpos : 0 < ofReal T C := by simpa [map_zero] using (ofReal_lt_iff T).2 hC
    have hlo : piU T * (ofReal T C * bU) ≤ 2 * ofReal T C * (piU T * sqrtU T U.s11 * bU) := by
      have h1 : (1 : T.carrier) ≤ 2 * sqrtU T U.s11 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (mul_pos hpi (mul_pos hCpos hbU_pos)))
      linarith
    have hhi : piU T * sqrtU T V.s11 * bV ≤ piU T * bV := by
      have h1 := mul_le_mul_of_nonneg_left hV_whi (le_of_lt hpi)
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hbV_pos)
      linarith
    exact le_of_mul_le_mul_left (le_trans (le_trans hlo h2C) hhi) hpi
  have hY_bound := clearance_y_bound ha0_pos ha0_half hU_sub hU_neg hU_pos
  have hLV_pos_inf := clearance_centerline_inf ha0_pos ha0_half ha0_le ha0_inf hV_cx hV_s11 hV_wlo hV_neg hV_pos (Or.inl rfl)
  have hLV_neg_inf := clearance_centerline_inf ha0_pos ha0_half ha0_le ha0_inf hV_cx hV_s11 hV_wlo hV_neg hV_pos (Or.inr rfl)
  intro z hzU hzV
  have hB := hU_sub hzU
  change z.1 ^ 2 + z.2 ^ 2 ≤ 1 at hB
  have hz1_bd : |z.1| ≤ 1 := by
    have : z.1 ^ 2 ≤ 1 := by linarith [sq_nonneg z.2]
    rw [abs_le]; constructor <;> nlinarith
  have hz1_fin : IsFinite z.1 := ⟨1, by simpa using hz1_bd⟩
  have hz2_inf : IsInfinitesimal z.2 := by
    have hbU_inf : IsInfinitesimal bU :=
      IsInfinitesimal.of_abs_le
        (by rw [abs_of_pos hbU_pos, abs_of_pos hbV_pos]; exact le_of_lt (hb_dom.lt_of_pos (le_of_lt hbU_pos) hbV_pos))
        hbV_inf
    have h4fin : IsFinite (4 : T.carrier) := ⟨4, by rw [map_ofNat, abs_of_pos (by norm_num)]⟩
    have h4bU : IsInfinitesimal (4 * bU) := h4fin.mul_infinitesimal hbU_inf
    have h4pos : 0 < (4 : T.carrier) * bU := mul_pos (by norm_num) hbU_pos
    exact IsInfinitesimal.of_abs_le (by rw [abs_of_pos h4pos]; exact hY_bound z hzU) h4bU
  refine ⟨?_, st_eq_zero_of_isInfinitesimal hz2_inf⟩
  have hst_le : |st T z.1| ≤ 1 := by
    rw [← st_abs hz1_fin]
    simpa [st_one] using st_mono ⟨1, by rw [abs_abs]; simpa using hz1_bd⟩ (isFinite_one T) hz1_bd
  by_contra hnot
  have hst_lt : |st T z.1| < 1 := lt_of_le_of_ne hst_le fun heq => by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 heq with h1 | h2
    · exact hnot (Or.inl h1)
    · exact hnot (Or.inr h2)
  apply hzV
  rw [mem_toSet_iff_vertical_slice V z]
  set δ : ℝ := (1 - (st T z.1) ^ 2) / 2
  have hδpos : 0 < δ := by
    have hsq : (st T z.1) ^ 2 < 1 := by
      have := mul_self_lt_mul_self (abs_nonneg _) hst_lt
      simpa [sq, sq_abs] using this
    dsimp [δ]; linarith
  have hterm1 : (z.1 - V.cx) ^ 2 / V.s11 ≤ 1 - ofReal T δ := by
    have hf1 : IsFinite V.s11 := ⟨1, by
      rw [map_one, abs_of_pos V.hs11]
      have := sqrtU_sq T (le_of_lt V.hs11); nlinarith [sqrtU_nonneg T V.s11]⟩
    have hf2 : IsFinite (1 - ofReal T δ) := (isFinite_one T).sub (isFinite_ofReal T δ)
    have hf3 : IsFinite ((z.1 - V.cx) ^ 2) := by
      have h := hz1_fin.sub hV_cx.isFinite; simpa [sq] using h.mul h
    have hst_num : st T ((z.1 - V.cx) ^ 2) = (st T z.1) ^ 2 := by
      have h := hz1_fin.sub hV_cx.isFinite
      rw [sq, st_mul h h, st_sub hz1_fin hV_cx.isFinite, st_eq_zero_of_isInfinitesimal hV_cx,
          sub_zero, ← sq]
    have hst_s11 : st T V.s11 = 1 :=
      st_eq_of_isInfinitesimal_sub (by simpa [map_one] using hV_s11)
    have hdiff_st : st T (V.s11 * (1 - ofReal T δ) - (z.1 - V.cx) ^ 2) = δ := by
      rw [st_sub (hf1.mul hf2) hf3, st_mul hf1 hf2, hst_s11,
          st_sub (isFinite_one T) (isFinite_ofReal T δ), st_one, st_ofReal, hst_num]
      dsimp [δ]; ring
    have hinf := ((hf1.mul hf2).sub hf3).isInfinitesimal_sub_st (δ / 2) (half_pos hδpos)
    rw [hdiff_st, abs_le] at hinf
    have hhalf : ofReal T (δ / 2) < ofReal T δ := (ofReal_lt_iff T).2 (half_lt_self hδpos)
    have hnum_lt : (z.1 - V.cx) ^ 2 ≤ V.s11 * (1 - ofReal T δ) := by linarith
    rwa [div_le_iff₀ V.hs11, mul_comm]
  let LV : T.carrier → T.carrier := fun x => V.cy + (V.s12 / V.s11) * (x - V.cx)
  have hLVz_inf : IsInfinitesimal (LV z.1 / bV) := by
    have hlin : LV z.1 / bV =
        ((LV a₀ / bV) + (LV (-a₀) / bV)) / 2 +
          (z.1 / a₀) * (((LV a₀ / bV) - (LV (-a₀) / bV)) / 2) := by
      dsimp [LV]; field_simp [ne_of_gt ha0_pos, ne_of_gt hbV_pos]; ring
    rw [hlin]
    have hhalf_fin : IsFinite ((2 : T.carrier)⁻¹) := ⟨1, by rw [abs_of_pos (by norm_num)]; norm_num⟩
    have hdiv_fin : IsFinite (z.1 / a₀) := ⟨2, by
      rw [abs_div, abs_of_pos ha0_pos, map_ofNat, div_le_iff₀ ha0_pos]; linarith [hz1_bd, ha0_half]⟩
    have hpos' : IsInfinitesimal (LV a₀ / bV) := hLV_pos_inf
    have hneg' : IsInfinitesimal (LV (-a₀) / bV) := hLV_neg_inf
    have ha := (hpos'.add hneg').mul_finite hhalf_fin
    have hb := hdiv_fin.mul_infinitesimal ((hpos'.sub hneg').mul_finite hhalf_fin)
    simpa [div_eq_mul_inv] using ha.add hb
  have hz2_div_inf : IsInfinitesimal (z.2 / bV) := by
    have h1 : |z.2 / bV| ≤ 4 * (bU / bV) := by
      rw [abs_div, abs_of_pos hbV_pos, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hY_bound z hzU) (le_of_lt hbV_pos)
    have h4fin : IsFinite (4 : T.carrier) := ⟨4, by rw [map_ofNat, abs_of_pos (by norm_num)]⟩
    have h4pos : 0 < (4 : T.carrier) * (bU / bV) := mul_pos (by norm_num) (div_pos hbU_pos hbV_pos)
    exact IsInfinitesimal.of_abs_le (by rw [abs_of_pos h4pos]; exact h1)
      (h4fin.mul_infinitesimal hb_dom.2)
  have hratio_inf : IsInfinitesimal ((z.2 - LV z.1) / bV) := by
    rw [sub_div]; exact hz2_div_inf.sub hLVz_inf
  have hterm2 : (V.s11 / V.det) * (z.2 - LV z.1) ^ 2 ≤ ofReal T δ := by
    have heq : (V.s11 / V.det) * (z.2 - LV z.1) ^ 2 = ((z.2 - LV z.1) / bV) ^ 2 := by
      rw [div_pow, hbV_sq]; field_simp [ne_of_gt V.hs11, ne_of_gt V.det_pos]
    rw [heq]
    have hsq_inf : IsInfinitesimal (((z.2 - LV z.1) / bV) ^ 2) := by
      simpa [sq] using hratio_inf.isFinite.mul_infinitesimal hratio_inf
    exact (le_abs_self _).trans (hsq_inf δ hδpos)
  linarith

/-! ### Part 3: Submultiplicative Forcing into Near-1 Maximal Width (`lem:submult` over `UltraTree`) -/

/-- **Lemma 5.3 over any `T : UltraTree`**: If `E : (Fin 4 → ℕ) → ShapeEllipseU T` is a
monotone 4D ellipse family inside `B²_T` containing `(0, 0)` and `(1/6, 0)` at every vertex,
then for every `n ≥ 1` and `N ∈ ℕ`, there is a product subgrid `[N]^4` on which every
`2^4`-box has `μ_max(E(a) ⊂ E(b)) > 1 - 1 / n`. -/
theorem lem_5_3_submult_ultra {T : UltraTree} (E : (Fin 4 → ℕ) → ShapeEllipseU T)
    (_hmono : ∀ x y : Fin 4 → ℕ, x ≤ y → (E x).toSet ⊆ (E y).toSet)
    (hB : ∀ x : Fin 4 → ℕ, (E x).toSet ⊆ unitDisk2DU T)
    (h0 : ∀ x : Fin 4 → ℕ, (0, 0) ∈ (E x).toSet)
    (h16 : ∀ x : Fin 4 → ℕ, (ofReal T (1 / 6 : ℝ), 0) ∈ (E x).toSet)
    (n N : ℕ) (hn : 1 ≤ n) :
    ∃ ι : Fin 4 → Fin N → ℕ,
      (∀ i, StrictMono (ι i)) ∧
      ∀ a b : Fin 4 → Fin N, (∀ i, a i < b i) →
        1 - (1 : T.carrier) / (n : T.carrier) <
          (E (fun i => ι i (a i))).muMax (E (fun i => ι i (b i))) := by
  have hlo : ∀ x y : Fin 4 → ℕ, ofReal T (1 / 12 : ℝ) ≤ (E x).muMax (E y) := fun x y => by
    have h1 := dot_le_supportFn T (E x) (h16 x) (1, 0)
    have h2 := dot_le_supportFn T (E x) (h0 x) (-1, 0)
    rw [(supportFn_e1_eq (E x)).1] at h1
    rw [(supportFn_e1_eq (E x)).2] at h2
    have hw_eq : ∀ e : ShapeEllipseU T, e.halfWidth (1, 0) = sqrtU T e.s11 := fun e => by
      simp only [halfWidth, quadForm]
      congr 1; ring
    have hw_lo : ofReal T (1 / 12 : ℝ) ≤ (E x).halfWidth (1, 0) := by
      rw [hw_eq]
      have h12 : ofReal T (1 / 6 : ℝ) = 2 * ofReal T (1 / 12 : ℝ) := by
        rw [← map_ofNat (ofReal T) 2, ← map_mul]; congr 1; norm_num
      linarith
    have hw_hi : (E y).halfWidth (1, 0) ≤ 1 := by
      have hu1 := (subset_iff_supportFn_le T (E y) (unitDisk T)).1
        (by rw [unitDisk_toSet]; exact hB y) (1, 0)
      have hu2 := (subset_iff_supportFn_le T (E y) (unitDisk T)).1
        (by rw [unitDisk_toSet]; exact hB y) (-1, 0)
      rw [(supportFn_e1_eq (E y)).1, (unitDisk_supportFn_e1 T).1] at hu1
      rw [(supportFn_e1_eq (E y)).2, (unitDisk_supportFn_e1 T).2] at hu2
      rw [hw_eq]; linarith
    have hdiv : ofReal T (1 / 12 : ℝ) ≤ (E x).halfWidth (1, 0) / (E y).halfWidth (1, 0) := by
      rw [le_div_iff₀ (halfWidth_pos (E y) (by norm_num))]
      have h12pos : 0 ≤ ofReal T (1 / 12 : ℝ) := by
        simpa [map_zero] using (ofReal_le_iff T).2 (by norm_num : (0 : ℝ) ≤ 1 / 12)
      calc ofReal T (1 / 12 : ℝ) * (E y).halfWidth (1, 0)
          ≤ ofReal T (1 / 12 : ℝ) * 1 := mul_le_mul_of_nonneg_left hw_hi h12pos
        _ ≤ (E x).halfWidth (1, 0) := by linarith
    exact hdiv.trans (halfWidth_div_le_muMax T (E x) (E y) (by norm_num))
  set γR : ℝ := 1 - 1 / (n : ℝ)
  have hγ_nn : 0 ≤ γR := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
    have : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ this (by positivity)
    linarith
  have hγ_lt : γR < 1 := by
    have : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, γR ^ k < (1 / 12 : ℝ) := by
    have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hγ_nn hγ_lt
    have hev := (Metric.tendsto_atTop.1 htend) (1 / 12) (by norm_num)
    obtain ⟨k, hk'⟩ := hev
    refine ⟨k, ?_⟩
    have h1 := hk' k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hγ_nn k)] at h1
    exact h1
  set γ : T.carrier := 1 - (1 : T.carrier) / (n : T.carrier)
  have hγ_eq : ofReal T γR = γ := by
    simp only [γR, γ, map_sub, map_one, map_div₀, ofReal_natCast]
  obtain ⟨M, hM⟩ := product_ramsey_box_proved 4 (max (k + 1) N) 2 two_pos
  classical
  let col : (Fin 4 → Fin M × Fin M) → Fin 2 := fun box =>
    if (E (fun i => (box i).1.1)).muMax (E (fun i => (box i).2.1)) ≤ γ then 0 else 1
  obtain ⟨ι, cStar, hmono_ι, hcol⟩ := hM col
  fin_cases cStar
  · exfalso
    have hdiag_le : ∀ m : ℕ, (hm : m ≤ k) →
        (E (fun i => (ι i ⟨0, by omega⟩).1)).muMax
          (E (fun i => (ι i ⟨m, lt_of_le_of_lt hm (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _))⟩).1)) ≤
          γ ^ m := by
      intro m hm
      induction m with
      | zero =>
        rw [pow_zero]
        exact muMax_le_one_of_subset Set.Subset.rfl
      | succ m ihm =>
        have h1 := ihm (by omega)
        have hm_lt : m < max (k + 1) N := lt_of_lt_of_le (by omega : m < k + 1) (le_max_left _ _)
        have hm1_lt : m + 1 < max (k + 1) N := lt_of_le_of_lt hm (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _))
        let a : Fin 4 → Fin (max (k + 1) N) := fun _ => ⟨m, hm_lt⟩
        let b : Fin 4 → Fin (max (k + 1) N) := fun _ => ⟨m + 1, hm1_lt⟩
        have hc := hcol a b (fun _ => Fin.lt_def.2 (Nat.lt_succ_self m))
        dsimp only [col] at hc
        split_ifs at hc with hstep
        · have hsub := muMax_submult (e₁ := E (fun i => (ι i ⟨0, by omega⟩).1))
            (e₂ := E (fun i => (ι i ⟨m, hm_lt⟩).1))
            (e₃ := E (fun i => (ι i ⟨m + 1, hm1_lt⟩).1))
          have hγ_nn' : 0 ≤ γ := by rw [← hγ_eq, ← map_zero (ofReal T)]; exact (ofReal_le_iff T).2 hγ_nn
          have hstep' : (E (fun i => (ι i ⟨m, hm_lt⟩).1)).muMax
              (E (fun i => (ι i ⟨m + 1, hm1_lt⟩).1)) ≤ γ := hstep
          have hpos_m : 0 ≤ (E (fun i => (ι i ⟨m, hm_lt⟩).1)).muMax
              (E (fun i => (ι i ⟨m + 1, hm1_lt⟩).1)) :=
            le_trans (by simpa [map_zero] using (ofReal_le_iff T).2 (by norm_num : (0 : ℝ) ≤ 1 / 12))
              (hlo _ _)
          calc _ ≤ _ := hsub
            _ ≤ γ ^ m * γ := mul_le_mul h1 hstep' hpos_m (pow_nonneg hγ_nn' m)
            _ = γ ^ (m + 1) := by ring
        · exact absurd hc (by decide)
    have htop := hdiag_le k le_rfl
    have hbot := hlo (fun i => (ι i ⟨0, by omega⟩).1)
      (fun i => (ι i ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _)⟩).1)
    have hlt : γ ^ k < ofReal T (1 / 12 : ℝ) := by
      rw [← hγ_eq, ← map_pow]; exact (ofReal_lt_iff T).2 hk
    linarith
  · refine ⟨fun i t => (ι i ⟨t.1, lt_of_lt_of_le t.2 (le_max_right _ _)⟩).1,
      fun i a b hab => Fin.lt_def.1 (hmono_ι i (Fin.lt_def.2 hab)),
      fun a b hab => ?_⟩
    let a' : Fin 4 → Fin (max (k + 1) N) := fun i => ⟨(a i).1, lt_of_lt_of_le (a i).2 (le_max_right _ _)⟩
    let b' : Fin 4 → Fin (max (k + 1) N) := fun i => ⟨(b i).1, lt_of_lt_of_le (b i).2 (le_max_right _ _)⟩
    have hc := hcol a' b' (fun i => Fin.lt_def.2 (hab i))
    dsimp only [col] at hc
    split_ifs at hc with hle
    · exact absurd hc (by decide)
    · exact lt_of_not_ge hle

end EllipseOrders.Proofs
