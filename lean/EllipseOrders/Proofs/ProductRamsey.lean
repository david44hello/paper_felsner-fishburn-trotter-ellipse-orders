module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import EllipseOrders.Defs.Core
public import EllipseOrders.Defs.Projective
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Order
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Nodup
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite Hypergraph Ramsey, Product Ramsey, Multiplicative Ratio Ramsey, and Lexicographic Ramsey

Self-contained unconditional proofs in Lean 4 of:
- `hypergraph_ramsey`: 1D finite hypergraph Ramsey `R^{(1)}(m; k, c)`.
- `product_ramsey_kbox`: general `d`-D `k^d`-box Product Ramsey `R_{c-col}^{(d)}(m; k)`.
- `product_ramsey_box_proved` (`C11`): `2^d`-box Product Ramsey `R_Prod^{(d)}(m; c)`.
- `lem_2_5_ratio_ramsey_proved` (`C12`): universal `2^3`-box Multiplicative Ratio Ramsey.
- `lem_2_6_lex_ramsey_proved` (`C13`): `d`-D Lexicographic Ramsey and 1D Heavy/Light Block Dichotomy.
-/

namespace EllipseOrders.Proofs

open EllipseOrders

/-! ### 1. Finite 1D Hypergraph Ramsey and `d`-D `k^d`-Box Product Ramsey -/

private lemma strictMono_tail_of_zero {k r : ℕ} {t : Fin (k + 1) → Fin (r + 1)}
    (ht : StrictMono t) (h0 : t 0 = 0) :
    ∃ s : Fin k → Fin r, StrictMono s ∧ ∀ j : Fin k, t j.succ = (s j).succ := by
  have hpos : ∀ j : Fin k, 0 < (t j.succ).1 := by
    intro j
    have hlt : t 0 < t j.succ := ht (Fin.succ_pos j)
    rw [h0] at hlt
    exact hlt
  refine ⟨fun j => ⟨(t j.succ).1 - 1, by have := hpos j; omega⟩, ?_, ?_⟩
  · intro a b hab
    have hlt : t a.succ < t b.succ := ht (Fin.succ_lt_succ_iff.mpr hab)
    have ha := hpos a
    have hb := hpos b
    change (t a.succ).1 - 1 < (t b.succ).1 - 1
    omega
  · intro j
    have hj := hpos j
    apply Fin.ext
    simp only [Fin.val_succ]
    omega

private lemma strictMono_shift_of_pos {k r : ℕ} {t : Fin (k + 1) → Fin (r + 1)}
    (ht : StrictMono t) (hpos0 : 0 < (t 0).1) :
    ∃ u : Fin (k + 1) → Fin r, StrictMono u ∧ ∀ j : Fin (k + 1), t j = (u j).succ := by
  have hpos : ∀ j : Fin (k + 1), 0 < (t j).1 := by
    intro j
    by_cases hj : j = 0
    · subst hj; exact hpos0
    · have h0j : (0 : Fin (k + 1)) < j := Fin.pos_of_ne_zero hj
      have hlt : t 0 < t j := ht h0j
      exact lt_trans hpos0 hlt
  refine ⟨fun j => ⟨(t j).1 - 1, by omega⟩, ?_, ?_⟩
  · intro a b hab
    have hlt : t a < t b := ht hab
    have ha := hpos a
    have hb := hpos b
    change (t a).1 - 1 < (t b).1 - 1
    omega
  · intro j
    have hj := hpos j
    apply Fin.ext
    simp only [Fin.val_succ]
    omega

private lemma hypergraph_ramsey_step (k' c : ℕ)
    (ih : ∀ m : ℕ, ∃ N : ℕ, ∀ col : (Fin k' → Fin N) → Fin c,
      ∃ (ι : Fin m → Fin N) (cStar : Fin c),
        StrictMono ι ∧ ∀ t : Fin k' → Fin m, StrictMono t → col (fun j => ι (t j)) = cStar) :
    ∀ r : ℕ, ∃ N : ℕ, ∀ col : (Fin (k' + 1) → Fin N) → Fin c,
      ∃ (seq : Fin r → Fin N) (colors : Fin r → Fin c),
        StrictMono seq ∧
        ∀ t : Fin (k' + 1) → Fin r, StrictMono t →
          col (fun j => seq (t j)) = colors (t 0) := by
  intro r
  induction r with
  | zero =>
    refine ⟨0, fun _ => ⟨Fin.elim0, Fin.elim0, ?_, ?_⟩⟩
    · intro a; exact Fin.elim0 a
    · intro t; exact Fin.elim0 (t 0)
  | succ r ihr =>
    obtain ⟨Nr, hNr⟩ := ihr
    obtain ⟨Ntail, hNtail⟩ := ih Nr
    refine ⟨Ntail + 1, fun col => ?_⟩
    let col' : (Fin k' → Fin Ntail) → Fin c :=
      fun s => col (Fin.cons 0 (fun j => (s j).succ))
    obtain ⟨ι₁, c₀, hι₁, hcol₁⟩ := hNtail col'
    let col₂ : (Fin (k' + 1) → Fin Nr) → Fin c :=
      fun t => col (fun j => (ι₁ (t j)).succ)
    obtain ⟨seq', colors', hseq', hcol₂⟩ := hNr col₂
    let seq : Fin (r + 1) → Fin (Ntail + 1) :=
      Fin.cons 0 (fun i => (ι₁ (seq' i)).succ)
    let colors : Fin (r + 1) → Fin c :=
      Fin.cons c₀ colors'
    refine ⟨seq, colors, ?_, ?_⟩
    · intro a b hab
      revert hab
      refine Fin.cases ?_ (fun a' => ?_) a
      · refine Fin.cases ?_ (fun b' => ?_) b
        · intro hab; exact (lt_irrefl _ hab).elim
        · intro _; exact Fin.succ_pos _
      · refine Fin.cases ?_ (fun b' => ?_) b
        · intro hab; exact (Nat.not_lt_zero _ hab).elim
        · intro hab
          have hab' : a' < b' := Fin.succ_lt_succ_iff.mp hab
          simpa [seq] using Fin.succ_lt_succ_iff.mpr (hι₁ (hseq' hab'))
    · intro t ht
      by_cases h0 : t 0 = 0
      · obtain ⟨s, hs, hts⟩ := strictMono_tail_of_zero ht h0
        have hcomp : StrictMono (fun j => seq' (s j)) := hseq'.comp hs
        have hspec := hcol₁ (fun j => seq' (s j)) hcomp
        have heq : (fun j : Fin (k' + 1) => seq (t j)) =
            Fin.cons 0 (fun j : Fin k' => (ι₁ (seq' (s j))).succ) := by
          funext j
          refine Fin.cases ?_ (fun j' => ?_) j
          · simp [seq, h0]
          · simp [seq, hts j']
        rw [heq]
        simpa [col', colors, h0] using hspec
      · have hpos0 : 0 < (t 0).1 := Fin.pos_of_ne_zero h0
        obtain ⟨u, hu, htu⟩ := strictMono_shift_of_pos ht hpos0
        have hspec := hcol₂ u hu
        have heq : (fun j : Fin (k' + 1) => seq (t j)) =
            (fun j : Fin (k' + 1) => (ι₁ (seq' (u j))).succ) := by
          funext j
          simp [seq, htu j]
        rw [heq, htu 0]
        simpa [col₂, colors] using hspec

/-- Finite 1D hypergraph Ramsey theorem `R^{(1)}(m; k, c)`. -/
theorem hypergraph_ramsey (k c m : ℕ) (_hc : 0 < c) :
    ∃ N : ℕ, ∀ col : (Fin k → Fin N) → Fin c,
      ∃ (ι : Fin m → Fin N) (cStar : Fin c),
        StrictMono ι ∧
        ∀ t : Fin k → Fin m, StrictMono t → col (fun j => ι (t j)) = cStar := by
  induction k generalizing m with
  | zero =>
    refine ⟨m, fun col => ⟨id, col Fin.elim0, strictMono_id, fun t _ => ?_⟩⟩
    congr 1
    funext j
    exact Fin.elim0 j
  | succ k' ih =>
    obtain ⟨N, hN⟩ := hypergraph_ramsey_step k' c ih (c * m + 1)
    refine ⟨N, fun col => ?_⟩
    obtain ⟨seq, colors, hseq, hcol⟩ := hN col
    have hcard : (Finset.univ : Finset (Fin c)).card * m <
        (Finset.univ : Finset (Fin (c * m + 1))).card := by
      simp
    obtain ⟨cStar, _, hfib⟩ :=
      Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
        (f := colors) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _) hcard
    let S : Finset (Fin (c * m + 1)) := Finset.univ.filter (fun i => colors i = cStar)
    have hSm : m ≤ S.card := Nat.le_of_lt_succ (Nat.lt_succ_of_lt hfib)
    let emb : Fin m ↪o Fin (c * m + 1) :=
      (Fin.castLEOrderEmb hSm).trans (S.orderEmbOfFin rfl)
    refine ⟨fun i => seq (emb i), cStar, hseq.comp emb.strictMono, fun t ht => ?_⟩
    have ht' : StrictMono (fun j => emb (t j)) := emb.strictMono.comp ht
    have h1 := hcol (fun j => emb (t j)) ht'
    have hmem : emb (t 0) ∈ S := S.orderEmbOfFin_mem rfl _
    have hc0 : colors (emb (t 0)) = cStar := (Finset.mem_filter.mp hmem).2
    simpa [hc0] using h1

/-- General finite `d`-D `k^d`-box Product Ramsey Theorem `R_{c-col}^{(d)}(m; k)`. -/
theorem product_ramsey_kbox (d k c m : ℕ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ col : (Fin d → Fin k → Fin N) → Fin c,
      ∃ (ι : Fin d → Fin m → Fin N) (cStar : Fin c),
        (∀ i, StrictMono (ι i)) ∧
        ∀ t : Fin d → Fin k → Fin m, (∀ i, StrictMono (t i)) →
          col (fun i j => ι i (t i j)) = cStar := by
  induction d with
  | zero =>
    refine ⟨m, fun col => ⟨Fin.elim0, col Fin.elim0, fun i => Fin.elim0 i, fun t _ => ?_⟩⟩
    congr 1
    funext i
    exact Fin.elim0 i
  | succ d ih =>
    obtain ⟨Nd, hNd⟩ := ih
    let BigCol := (Fin d → Fin k → Fin Nd) → Fin c
    have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
    have : Nonempty BigCol := ⟨fun _ => ⟨0, hc⟩⟩
    have hCpos : 0 < Fintype.card BigCol := Fintype.card_pos
    let e : BigCol ≃ Fin (Fintype.card BigCol) := Fintype.equivFin BigCol
    obtain ⟨Nlast, hNlast⟩ := hypergraph_ramsey k (Fintype.card BigCol) m hCpos
    let N := max Nd Nlast
    refine ⟨N, fun col => ?_⟩
    let colLast : (Fin k → Fin Nlast) → Fin (Fintype.card BigCol) :=
      fun s => e (fun B =>
        col (Fin.snoc (fun i j => Fin.castLE (le_max_left Nd Nlast) (B i j))
                      (fun j => Fin.castLE (le_max_right Nd Nlast) (s j))))
    obtain ⟨ιLast, bigStar, hιLast, hcolLast⟩ := hNlast colLast
    obtain ⟨ιd, cStar, hιd, hcold⟩ := hNd (e.symm bigStar)
    let ι : Fin (d + 1) → Fin m → Fin N :=
      Fin.snoc (fun i j => Fin.castLE (le_max_left Nd Nlast) (ιd i j))
               (fun j => Fin.castLE (le_max_right Nd Nlast) (ιLast j))
    refine ⟨ι, cStar, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [ι, Fin.snoc_last]
        exact (Fin.castLEOrderEmb (le_max_right Nd Nlast)).strictMono.comp hιLast
      · simp only [ι, Fin.snoc_castSucc]
        exact (Fin.castLEOrderEmb (le_max_left Nd Nlast)).strictMono.comp (hιd i')
    · intro t ht
      have hlast := hcolLast (t (Fin.last d)) (ht (Fin.last d))
      have hd_eq := hcold (fun i => t i.castSucc) (fun i => ht i.castSucc)
      have h1 : (e.symm (colLast (fun j => ιLast (t (Fin.last d) j))))
          (fun i j => ιd i (t i.castSucc j)) =
          (e.symm bigStar) (fun i j => ιd i (t i.castSucc j)) := by
        rw [hlast]
      rw [Equiv.symm_apply_apply] at h1
      have hbox : (fun i j => ι i (t i j)) =
          Fin.snoc (fun i j => Fin.castLE (le_max_left Nd Nlast) (ιd i (t i.castSucc j)))
                   (fun j => Fin.castLE (le_max_right Nd Nlast) (ιLast (t (Fin.last d) j))) := by
        funext i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp [ι]
        · simp [ι]
      rw [hbox]
      exact h1.trans hd_eq

/-- C11: Finite `d`-dimensional `2^d`-box Product Ramsey Theorem (`product_ramsey_box`). -/
theorem product_ramsey_box_proved (d m c : ℕ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ col : (Fin d → Fin N × Fin N) → Fin c,
      ∃ (ι : Fin d → Fin m → Fin N) (cStar : Fin c),
        (∀ i, StrictMono (ι i)) ∧
        ∀ (a b : Fin d → Fin m), (∀ i, a i < b i) →
          col (fun i => (ι i (a i), ι i (b i))) = cStar := by
  obtain ⟨N, hN⟩ := product_ramsey_kbox d 2 c m hc
  refine ⟨N, fun col => ?_⟩
  let col2 : (Fin d → Fin 2 → Fin N) → Fin c := fun t => col (fun i => (t i 0, t i 1))
  obtain ⟨ι, cStar, hι, hcol⟩ := hN col2
  refine ⟨ι, cStar, hι, fun a b hab => ?_⟩
  let t : Fin d → Fin 2 → Fin m := fun i j => if j = 0 then a i else b i
  have ht : ∀ i, StrictMono (t i) := by
    intro i x y hxy
    fin_cases x <;> fin_cases y
    · exact (lt_irrefl _ hxy).elim
    · exact hab i
    · exact (Nat.not_lt_zero _ hxy).elim
    · exact (lt_irrefl _ hxy).elim
  simpa [col2, t] using hcol t ht

/-! ### 2. Lemma 2.5 — Universal `2^3`-Box Multiplicative Ratio Ramsey (`C12`) -/

private def bandToFin3 (b : Int) : Fin 3 :=
  if b = -1 then 0 else if b = 0 then 1 else 2

private def fin3ToBand (x : Fin 3) : Int :=
  match x with
  | 0 => -1
  | 1 => 0
  | 2 => 1

private lemma fin3ToBand_bandToFin3 {K₀ r : ℝ} :
    fin3ToBand (bandToFin3 (ratioBand K₀ r)) = ratioBand K₀ r := by
  unfold ratioBand
  split_ifs <;> rfl

/-- C12: Lemma 2.5 (Universal `2^3`-Box Multiplicative Ratio Ramsey). -/
theorem lem_2_5_ratio_ramsey_proved (K₀ : ℝ) (hK₀ : 1 < K₀) (M : ℕ) :
    ∃ N : ℕ, ∀ ρ : (Fin 3 → Fin N) → ℝ, (∀ x, 0 < ρ x) →
      ∃ (ι : Fin 3 → Fin M → Fin N) (cStar : Fin 3 → Int),
        (∀ i, StrictMono (ι i)) ∧
        (∀ j, cStar j = -1 ∨ cStar j = 0 ∨ cStar j = 1) ∧
        (∀ (j : Fin 3) (x y : Fin 3 → Fin M),
          (∀ i, i ≠ j → x i = y i) → x j < y j →
          ratioBand K₀ (ρ (fun i => ι i (y i)) / ρ (fun i => ι i (x i))) = cStar j) ∧
        ((∀ j, cStar j = 0) → ∀ x y : Fin 3 → Fin M,
          K₀ ^ (-3 : ℤ) ≤ ρ (fun i => ι i (y i)) / ρ (fun i => ι i (x i)) ∧
          ρ (fun i => ι i (y i)) / ρ (fun i => ι i (x i)) ≤ K₀ ^ (3 : ℤ)) := by
  let e : (Fin 3 → Fin 3) ≃ Fin (Fintype.card (Fin 3 → Fin 3)) := Fintype.equivFin _
  have hCpos : 0 < Fintype.card (Fin 3 → Fin 3) := Fintype.card_pos
  obtain ⟨N, hN⟩ := product_ramsey_box_proved 3 (M + 1) (Fintype.card (Fin 3 → Fin 3)) hCpos
  refine ⟨N, fun ρ hρ => ?_⟩
  let col : (Fin 3 → Fin N × Fin N) → Fin (Fintype.card (Fin 3 → Fin 3)) :=
    fun q => e (fun j =>
      bandToFin3 (ratioBand K₀
        (ρ (Function.update (fun i => (q i).1) j (q j).2) / ρ (fun i => (q i).1))))
  obtain ⟨ι', cStarFin, hι', hcol⟩ := hN col
  let ι : Fin 3 → Fin M → Fin N := fun i x => ι' i x.castSucc
  let cStar : Fin 3 → Int := fun j => fin3ToBand (e.symm cStarFin j)
  have hι : ∀ i, StrictMono (ι i) := fun i a b hab => hι' i (Fin.castSucc_lt_castSucc_iff.mpr hab)
  have hband : ∀ (j : Fin 3) (x y : Fin 3 → Fin M),
      (∀ i, i ≠ j → x i = y i) → x j < y j →
      ratioBand K₀ (ρ (fun i => ι i (y i)) / ρ (fun i => ι i (x i))) = cStar j := by
    intro j x y hxy hlt
    let a : Fin 3 → Fin (M + 1) := fun i => (x i).castSucc
    let b : Fin 3 → Fin (M + 1) := fun i => if i = j then (y j).castSucc else Fin.last M
    have hab : ∀ i, a i < b i := by
      intro i
      by_cases hij : i = j
      · subst hij; simpa [a, b] using Fin.castSucc_lt_castSucc_iff.mpr hlt
      · simp [a, b, hij, Fin.castSucc_lt_last]
    have hq := congrArg (fun z => fin3ToBand (e.symm z j)) (hcol a b hab)
    simp only [col, Equiv.symm_apply_apply] at hq
    have hupd : Function.update (fun i => ι' i (a i)) j (ι' j (b j)) = (fun i => ι i (y i)) := by
      funext i
      by_cases hij : i = j
      · subst hij; simp [b, ι]
      · simp [Function.update, hij, a, ι, hxy i hij]
    have hlo : (fun i => ι' i (a i)) = (fun i => ι i (x i)) := rfl
    rw [hupd, hlo, fin3ToBand_bandToFin3] at hq
    exact hq
  refine ⟨ι, cStar, hι, ?_, hband, ?_⟩
  · intro j
    have hval : e.symm cStarFin j = 0 ∨ e.symm cStarFin j = 1 ∨ e.symm cStarFin j = 2 := by
      have := (e.symm cStarFin j).2
      omega
    rcases hval with h0 | h1 | h2
    · left; simp [cStar, fin3ToBand, h0]
    · right; left; simp [cStar, fin3ToBand, h1]
    · right; right; simp [cStar, fin3ToBand, h2]
  · intro hzero x y
    have hK₀pos : 0 < K₀ := by linarith
    have hstep : ∀ (j : Fin 3) (u v : Fin 3 → Fin M),
        (∀ i, i ≠ j → u i = v i) →
        K₀⁻¹ ≤ ρ (fun i => ι i (v i)) / ρ (fun i => ι i (u i)) ∧
        ρ (fun i => ι i (v i)) / ρ (fun i => ι i (u i)) ≤ K₀ := by
      intro j u v huv
      rcases lt_trichotomy (u j) (v j) with hlt | heq | hgt
      · have hb := hband j u v huv hlt
        rw [hzero j] at hb
        unfold ratioBand at hb
        by_cases h1 : ρ (fun i => ι i (v i)) / ρ (fun i => ι i (u i)) < K₀⁻¹
        · simp [h1] at hb
        · simp only [h1, ↓reduceIte] at hb
          by_cases h2 : ρ (fun i => ι i (v i)) / ρ (fun i => ι i (u i)) ≤ K₀
          · exact ⟨not_lt.mp h1, h2⟩
          · simp [h2] at hb
      · have hveq : v = u := by
          funext i
          by_cases hij : i = j
          · subst hij; exact heq.symm
          · exact (huv i hij).symm
        rw [hveq, div_self (ne_of_gt (hρ _))]
        exact ⟨inv_le_one_of_one_le₀ (le_of_lt hK₀), le_of_lt hK₀⟩
      · have hb := hband j v u (fun i hi => (huv i hi).symm) hgt
        rw [hzero j] at hb
        unfold ratioBand at hb
        by_cases h1 : ρ (fun i => ι i (u i)) / ρ (fun i => ι i (v i)) < K₀⁻¹
        · simp [h1] at hb
        · simp only [h1, ↓reduceIte] at hb
          by_cases h2 : ρ (fun i => ι i (u i)) / ρ (fun i => ι i (v i)) ≤ K₀
          · have hle1 : K₀⁻¹ ≤ ρ (fun i => ι i (u i)) / ρ (fun i => ι i (v i)) := not_lt.mp h1
            have hposU : 0 < ρ (fun i => ι i (u i)) := hρ _
            have hposV : 0 < ρ (fun i => ι i (v i)) := hρ _
            have hrat : (ρ (fun i => ι i (v i)) / ρ (fun i => ι i (u i))) =
                (ρ (fun i => ι i (u i)) / ρ (fun i => ι i (v i)))⁻¹ := by
              rw [inv_div]
            rw [hrat]
            constructor
            · exact (inv_le_inv₀ hK₀pos (div_pos hposU hposV)).mpr h2
            · have := (inv_le_inv₀ (div_pos hposU hposV) (inv_pos.mpr hK₀pos)).mpr hle1
              simpa using this
          · simp [h2] at hb
    let p0 : Fin 3 → Fin M := x
    let p1 : Fin 3 → Fin M := Function.update p0 0 (y 0)
    let p2 : Fin 3 → Fin M := Function.update p1 1 (y 1)
    let p3 : Fin 3 → Fin M := Function.update p2 2 (y 2)
    have hp3 : p3 = y := by
      funext i
      fin_cases i <;> simp [p3, p2, p1, p0]
    have hs0 := hstep 0 p0 p1 (fun i hi => by simp [p1, hi])
    have hs1 := hstep 1 p1 p2 (fun i hi => by simp [p2, hi])
    have hs2 := hstep 2 p2 p3 (fun i hi => by simp [p3, hi])
    have hprod : ρ (fun i => ι i (y i)) / ρ (fun i => ι i (x i)) =
        (ρ (fun i => ι i (p1 i)) / ρ (fun i => ι i (p0 i))) *
        (ρ (fun i => ι i (p2 i)) / ρ (fun i => ι i (p1 i))) *
        (ρ (fun i => ι i (p3 i)) / ρ (fun i => ι i (p2 i))) := by
      have hp0 : p0 = x := rfl
      rw [hp3, hp0]
      have h1 : ρ (fun i => ι i (p1 i)) ≠ 0 := ne_of_gt (hρ _)
      have h2 : ρ (fun i => ι i (p2 i)) ≠ 0 := ne_of_gt (hρ _)
      field_simp
    have hinv_pos : 0 ≤ K₀⁻¹ := le_of_lt (inv_pos.mpr hK₀pos)
    have hpos1 : 0 ≤ ρ (fun i => ι i (p1 i)) / ρ (fun i => ι i (p0 i)) :=
      le_of_lt (div_pos (hρ _) (hρ _))
    have hpos2 : 0 ≤ ρ (fun i => ι i (p2 i)) / ρ (fun i => ι i (p1 i)) :=
      le_of_lt (div_pos (hρ _) (hρ _))
    have hpos3 : 0 ≤ ρ (fun i => ι i (p3 i)) / ρ (fun i => ι i (p2 i)) :=
      le_of_lt (div_pos (hρ _) (hρ _))
    rw [hprod]
    constructor
    · have hlo12 : K₀⁻¹ * K₀⁻¹ ≤
          (ρ (fun i => ι i (p1 i)) / ρ (fun i => ι i (p0 i))) *
          (ρ (fun i => ι i (p2 i)) / ρ (fun i => ι i (p1 i))) :=
        mul_le_mul hs0.1 hs1.1 hinv_pos hpos1
      have hlo123 : K₀⁻¹ * K₀⁻¹ * K₀⁻¹ ≤
          (ρ (fun i => ι i (p1 i)) / ρ (fun i => ι i (p0 i))) *
          (ρ (fun i => ι i (p2 i)) / ρ (fun i => ι i (p1 i))) *
          (ρ (fun i => ι i (p3 i)) / ρ (fun i => ι i (p2 i))) :=
        mul_le_mul hlo12 hs2.1 hinv_pos (mul_nonneg hpos1 hpos2)
      have hpow : K₀ ^ (-3 : ℤ) = K₀⁻¹ * K₀⁻¹ * K₀⁻¹ := by
        rw [zpow_neg, zpow_ofNat, pow_three, mul_inv, mul_inv, mul_assoc]
      linarith
    · have hhi12 :
          (ρ (fun i => ι i (p1 i)) / ρ (fun i => ι i (p0 i))) *
          (ρ (fun i => ι i (p2 i)) / ρ (fun i => ι i (p1 i))) ≤ K₀ * K₀ :=
        mul_le_mul hs0.2 hs1.2 hpos2 (le_of_lt hK₀pos)
      have hhi123 :
          (ρ (fun i => ι i (p1 i)) / ρ (fun i => ι i (p0 i))) *
          (ρ (fun i => ι i (p2 i)) / ρ (fun i => ι i (p1 i))) *
          (ρ (fun i => ι i (p3 i)) / ρ (fun i => ι i (p2 i))) ≤ K₀ * K₀ * K₀ :=
        mul_le_mul hhi12 hs2.2 hpos3 (mul_nonneg (le_of_lt hK₀pos) (le_of_lt hK₀pos))
      have hpow : K₀ ^ (3 : ℤ) = K₀ * K₀ * K₀ := by
        rw [zpow_ofNat, pow_three, ← mul_assoc]
      rw [hpow]
      exact hhi123

/-! ### 3. Lemma 2.6 — Lexicographic Ramsey & 1D Heavy/Light Block Dichotomy (`C13`) -/

private lemma exists_long_light_run (J K L : ℕ) (_hK : 0 < K) (hJ : J = 4 * L * K)
    (isLight : Fin J → Prop) [DecidablePred isLight]
    (hheavy : (Finset.univ.filter (fun j : Fin J => ¬ isLight j)).card < K) :
    ∃ a b : ℕ, a + 4 * L ≤ b ∧ b ≤ J ∧
      ∀ j : Fin J, a ≤ j.1 → j.1 < b → isLight j := by
  by_cases hL : L = 0
  · subst hL
    exact ⟨0, 0, by omega, by omega, fun j ha hb => by omega⟩
  · -- Partition `[0, J)` into runs separated by heavy indices; by induction on the number of heavy
    -- indices, or simpler: take the sorted list of heavy indices + sentinel endpoints.
    -- Actually even simpler: prove by induction on `n` (number of heavy indices in `[0, m)`):
    suffices hgen : ∀ (m : ℕ) (H : Finset ℕ),
        (∀ h ∈ H, h < m) →
        ∀ q : ℕ, (H.card + 1) * q ≤ m →
        ∃ a b : ℕ, a + q ≤ b ∧ b ≤ m ∧ ∀ x, a ≤ x → x < b → x ∉ H by
      let H : Finset ℕ := (Finset.univ.filter (fun j : Fin J => ¬ isLight j)).map
        ⟨Fin.val, Fin.val_injective⟩
      have hHcard : H.card < K := by
        rw [Finset.card_map]
        exact hheavy
      have hHlt : ∀ h ∈ H, h < J := by
        intro h hh
        rw [Finset.mem_map] at hh
        obtain ⟨j, _, rfl⟩ := hh
        exact j.2
      have hbound : (H.card + 1) * (4 * L) ≤ J := by
        have h1 : H.card + 1 ≤ K := hHcard
        have h2 : (H.card + 1) * (4 * L) ≤ K * (4 * L) := Nat.mul_le_mul_right (4 * L) h1
        rw [hJ]
        linarith
      obtain ⟨a, b, hab, hbJ, hrun⟩ := hgen J H hHlt (4 * L) hbound
      refine ⟨a, b, hab, hbJ, fun j hja hjb => ?_⟩
      by_contra hnl
      have hmem : j.1 ∈ H := by
        rw [Finset.mem_map]
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnl⟩, rfl⟩
      exact hrun j.1 hja hjb hmem
    intro m H
    induction hcard : H.card generalizing m H with
    | zero =>
      intro _ q hq
      have hHempty : H = ∅ := Finset.card_eq_zero.mp hcard
      subst hHempty
      refine ⟨0, m, by simpa using hq, le_refl m, fun x _ _ hx => by simp at hx⟩
    | succ c ih =>
      intro hHlt q hq
      have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
      let hmax := H.max' hHne
      have hhmax_mem : hmax ∈ H := Finset.max'_mem H hHne
      have hhmax_lt : hmax < m := hHlt hmax hhmax_mem
      by_cases hright : hmax + 1 + q ≤ m
      · refine ⟨hmax + 1, m, hright, le_refl m, fun x hx1 hx2 hxH => ?_⟩
        have hle := Finset.le_max' H x hxH
        omega
      · let H' := H.erase hmax
        have hH'card : H'.card = c := by
          rw [Finset.card_erase_of_mem hhmax_mem, hcard]
          omega
        have hH'lt : ∀ h ∈ H', h < hmax := by
          intro h hh
          have hmem : h ∈ H := Finset.mem_of_mem_erase hh
          have hne : h ≠ hmax := Finset.ne_of_mem_erase hh
          exact lt_of_le_of_ne (Finset.le_max' H h hmem) hne
        have hq' : (H'.card + 1) * q ≤ hmax := by
          rw [hH'card]
          have h1 : (c + 1 + 1) * q ≤ m := by simpa [hcard] using hq
          have h2 : m ≤ hmax + q := by omega
          have h3 : (c + 1) * q + q = (c + 1 + 1) * q := by ring
          omega
        obtain ⟨a, b, hab, hbh, hrun⟩ := ih hmax H' hH'card hH'lt q (by simpa [hH'card] using hq')
        refine ⟨a, b, hab, le_trans hbh (le_of_lt hhmax_lt), fun x hx1 hx2 hxH => ?_⟩
        have hxne : x ≠ hmax := by omega
        exact hrun x hx1 hx2 (Finset.mem_erase.mpr ⟨hxne, hxH⟩)

private lemma greedy_grouping_1d {F : ℕ → ℝ} (_hF : StrictMono F)
    {a b step : ℕ} {Δ₀ : ℝ} (hΔ₀ : 0 < Δ₀) (hstep : 0 < step)
    (m : ℕ) (hba : b = a + m * step)
    (hsmall : ∀ j < m, F (a + (j + 1) * step) - F (a + j * step) ≤ Δ₀)
    (L : ℕ) (hspan : ((2 * L + 1 : ℕ) : ℝ) * Δ₀ ≤ F b - F a) :
    ∃ t : Fin (L + 1) → ℕ,
      StrictMono t ∧
      (∀ i, a ≤ t i ∧ t i ≤ b) ∧
      (∀ i : Fin L, Δ₀ ≤ F (t i.succ) - F (t i.castSucc) ∧
                    F (t i.succ) - F (t i.castSucc) ≤ 2 * Δ₀) := by
  -- Build by induction on `k ≤ L`: index `idx k ≤ m` with `t k = a + idx k * step`
  -- and `F (a + idx k * step) - F a ≤ 2 * k * Δ₀`.
  suffices hbuild : ∀ k : ℕ, k ≤ L →
      ∃ idx : Fin (k + 1) → ℕ,
        StrictMono idx ∧
        (∀ i, idx i ≤ m) ∧
        idx 0 = 0 ∧
        F (a + idx (Fin.last k) * step) - F a ≤ (2 * k : ℝ) * Δ₀ ∧
        (∀ i : Fin k,
          Δ₀ ≤ F (a + idx i.succ * step) - F (a + idx i.castSucc * step) ∧
          F (a + idx i.succ * step) - F (a + idx i.castSucc * step) ≤ 2 * Δ₀) by
    obtain ⟨idx, hidx, hle, _, _, hgap⟩ := hbuild L (le_refl L)
    refine ⟨fun i => a + idx i * step, ?_, ?_, hgap⟩
    · intro i j hij
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (hidx hij) hstep) a
    · intro i
      exact ⟨Nat.le_add_right a _, by rw [hba]; exact Nat.add_le_add_left (Nat.mul_le_mul_right step (hle i)) a⟩
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => 0, ?_, fun _ => Nat.zero_le m, rfl, ?_, fun i => Fin.elim0 i⟩
    · intro i j hij; fin_cases i; fin_cases j; exact (lt_irrefl _ hij).elim
    · simp
  | succ k ih =>
    intro hkL
    obtain ⟨idx, hidx, hle, h0, hlast, hgap⟩ := ih (Nat.le_of_succ_le hkL)
    let cur := idx (Fin.last k)
    have hcur_le : cur ≤ m := hle (Fin.last k)
    have hrem : Δ₀ ≤ F (a + m * step) - F (a + cur * step) := by
      have h1 : ((2 * L + 1 : ℕ) : ℝ) * Δ₀ ≤ F (a + m * step) - F a := by
        rw [← hba]; exact hspan
      have hk_le : (2 * k + 1 : ℝ) ≤ ((2 * L + 1 : ℕ) : ℝ) := by
        push_cast
        have : (k : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (Nat.le_of_succ_le hkL)
        linarith
      have h2 : (2 * k + 1 : ℝ) * Δ₀ ≤ ((2 * L + 1 : ℕ) : ℝ) * Δ₀ :=
        mul_le_mul_of_nonneg_right hk_le (le_of_lt hΔ₀)
      linarith
    have hEx : ∃ j : ℕ, cur < j ∧ j ≤ m ∧ Δ₀ ≤ F (a + j * step) - F (a + cur * step) := by
      refine ⟨m, ?_, le_refl m, hrem⟩
      by_contra hnm
      have heq : cur = m := by omega
      rw [heq, sub_self] at hrem
      linarith
    let jNext := Nat.find hEx
    have hjNext_spec : cur < jNext ∧ jNext ≤ m ∧
        Δ₀ ≤ F (a + jNext * step) - F (a + cur * step) := Nat.find_spec hEx
    have hjNext_ub : F (a + jNext * step) - F (a + cur * step) ≤ 2 * Δ₀ := by
      let prev := jNext - 1
      have hjpos : 0 < jNext := by omega
      have hprev_eq : prev + 1 = jNext := by omega
      have hprev_lt : prev < m := by omega
      have hstep_prev : F (a + jNext * step) - F (a + prev * step) ≤ Δ₀ := by
        have := hsmall prev hprev_lt
        simpa [hprev_eq] using this
      have hprev_diff : F (a + prev * step) - F (a + cur * step) ≤ Δ₀ := by
        by_cases hpeq : prev = cur
        · rw [hpeq, sub_self]; exact le_of_lt hΔ₀
        · have hlt : cur < prev := by omega
          have hnot := Nat.find_min hEx (show prev < jNext by omega)
          push Not at hnot
          exact le_of_lt (hnot hlt (le_of_lt hprev_lt))
      linarith
    let idx' : Fin (k + 2) → ℕ := Fin.snoc idx jNext
    refine ⟨idx', ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      revert hxy
      refine Fin.lastCases ?_ (fun x' => ?_) x
      · intro hxy'
        exact (not_lt_of_ge (Fin.le_last y) hxy').elim
      · refine Fin.lastCases ?_ (fun y' => ?_) y
        · intro _
          simp only [idx', Fin.snoc_castSucc, Fin.snoc_last]
          exact lt_of_le_of_lt (hidx.monotone (Fin.le_last x')) hjNext_spec.1
        · intro hxy'
          simp only [idx', Fin.snoc_castSucc]
          exact hidx (Fin.castSucc_lt_castSucc_iff.mp hxy')
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simpa [idx'] using hjNext_spec.2.1
      · simpa [idx'] using hle i'
    · simpa [idx', Fin.snoc_castSucc] using h0
    · simp only [idx', Fin.snoc_last]
      push_cast
      linarith
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · have hcast : (Fin.last k).castSucc = (Fin.last k).castSucc := rfl
        have hsucc : (Fin.last k).succ = Fin.last (k + 1) := rfl
        rw [hsucc]
        simp only [idx', Fin.snoc_last, Fin.snoc_castSucc]
        exact ⟨hjNext_spec.2.2, hjNext_ub⟩
      · have hsucc : i'.castSucc.succ = i'.succ.castSucc := rfl
        rw [hsucc]
        simp only [idx', Fin.snoc_castSucc]
        exact hgap i'

private lemma heavy_light_1d_rec (L C : ℕ) (hL : 1 ≤ L) (hC : 2 ≤ C) :
    let K := (2 * L + 1) * (2 * C + 1)
    let J := 4 * L * K
    ∀ r : ℕ, ∀ (F : ℕ → ℝ), StrictMono F →
      ∀ a b : ℕ, J ^ r ≤ b - a →
      (∃ t : Fin (L + 1) → ℕ, ∃ Δ₀ : ℝ,
        0 < Δ₀ ∧ StrictMono t ∧ (∀ i, a ≤ t i ∧ t i ≤ b) ∧
        ∀ i : Fin L, Δ₀ ≤ F (t i.succ) - F (t i.castSucc) ∧
                      F (t i.succ) - F (t i.castSucc) ≤ 2 * Δ₀) ∨
      (∃ (left right : List ℕ),
        left.length + right.length = r ∧
        left.Pairwise (· < ·) ∧
        right.Pairwise (· > ·) ∧
        (∀ x ∈ left, a ≤ x ∧ x ≤ b) ∧
        (∀ y ∈ right, a ≤ y ∧ y ≤ b) ∧
        (∀ i j k : ℕ, (hi : i < left.length) → (hj : j < left.length) → (hk : k < left.length) →
          i < j → j ≤ k →
          (C : ℝ) * (F left[k] - F left[j]) ≤ F left[j] - F left[i]) ∧
        (∀ i j k : ℕ, (hi : i < right.length) → (hj : j < right.length) → (hk : k < right.length) →
          i < j → j ≤ k →
          (C : ℝ) * (F right[j] - F right[k]) ≤ F right[i] - F right[j])) := by
  intro K J r
  have hKpos : 0 < K := by positivity
  have hJpos : 0 < J := by positivity
  induction r with
  | zero =>
    intro F _ a b _
    right
    refine ⟨[], [], rfl, List.Pairwise.nil, List.Pairwise.nil, by simp, by simp, ?_, ?_⟩
    · intro i _ _ hi; simp at hi
    · intro i _ _ hi; simp at hi
  | succ r ih =>
    intro F hF a b hba
    let step := J ^ r
    have hstep_pos : 0 < step := Nat.pow_pos hJpos
    have hJs : J * step ≤ b - a := by
      have hpow : J ^ (r + 1) = J * J ^ r := by rw [pow_succ']
      dsimp [step]
      omega
    have hab : a < b := by
      have : 0 < J * step := Nat.mul_pos hJpos hstep_pos
      omega
    have hspan_pos : 0 < F b - F a := sub_pos.mpr (hF hab)
    let thresh : ℝ := (F b - F a) / (K : ℝ)
    let isLight : Fin J → Prop :=
      fun j => F (a + (j.1 + 1) * step) - F (a + j.1 * step) ≤ thresh
    classical
    have hheavy : (Finset.univ.filter (fun j : Fin J => ¬ isLight j)).card < K := by
      by_contra hge
      push Not at hge
      let H := Finset.univ.filter (fun j : Fin J => ¬ isLight j)
      have hsum_ge : (H.card : ℝ) * thresh <
          H.sum (fun j : Fin J => F (a + (j.1 + 1) * step) - F (a + j.1 * step)) := by
        have hHne : H.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hKpos hge)
        calc (H.card : ℝ) * thresh
            = H.sum (fun _ => thresh) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < H.sum (fun j => F (a + (j.1 + 1) * step) - F (a + j.1 * step)) := by
              refine Finset.sum_lt_sum_of_nonempty hHne fun j hj => ?_
              exact lt_of_not_ge (Finset.mem_filter.mp hj).2
      have hsum_le : H.sum (fun j : Fin J => F (a + (j.1 + 1) * step) - F (a + j.1 * step)) ≤
          Finset.univ.sum (fun j : Fin J => F (a + (j.1 + 1) * step) - F (a + j.1 * step)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => ?_
        have hlt : a + j.1 * step < a + (j.1 + 1) * step :=
          Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hstep_pos) a
        exact le_of_lt (sub_pos.mpr (hF hlt))
      have htelesc :
          Finset.univ.sum (fun j : Fin J => F (a + (j.1 + 1) * step) - F (a + j.1 * step)) =
          F (a + J * step) - F a := by
        have hrange :
            Finset.univ.sum (fun j : Fin J => F (a + (j.1 + 1) * step) - F (a + j.1 * step)) =
            (Finset.range J).sum (fun j => F (a + (j + 1) * step) - F (a + j * step)) := by
          exact Fin.sum_univ_eq_sum_range (fun j => F (a + (j + 1) * step) - F (a + j * step)) J
        rw [hrange, Finset.sum_range_sub (fun j => F (a + j * step))]
        simp
      have hle_b : F (a + J * step) ≤ F b := hF.monotone (by omega)
      have hK_ge : (F b - F a) ≤ (H.card : ℝ) * thresh := by
        have hKcast : (K : ℝ) ≤ (H.card : ℝ) := Nat.cast_le.mpr hge
        have hKreal : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
        calc F b - F a = (K : ℝ) * thresh := by
              dsimp [thresh]; field_simp
          _ ≤ (H.card : ℝ) * thresh :=
              mul_le_mul_of_nonneg_right hKcast (le_of_lt (div_pos hspan_pos hKreal))
      linarith
    obtain ⟨j₁, j₂, hjlen, hj₂J, hlight⟩ := exists_long_light_run J K L hKpos rfl isLight hheavy
    let a' := a + j₁ * step
    let b' := a + j₂ * step
    have hb'le : b' ≤ b := by
      have : j₂ * step ≤ J * step := Nat.mul_le_mul_right step hj₂J
      omega
    have ha'b' : J ^ r ≤ b' - a' := by
      have : 1 ≤ j₂ - j₁ := by omega
      have hmul : step ≤ (j₂ - j₁) * step := Nat.le_mul_of_pos_left step this
      have hsub : b' - a' = (j₂ - j₁) * step := by
        dsimp [a', b']
        rw [Nat.sub_mul]
        omega
      omega
    by_cases hcomp : (F b - F a) / ((2 * C + 1 : ℕ) : ℝ) ≤ F b' - F a'
    · left
      let Δ₀ : ℝ := (F b' - F a') / ((2 * L + 1 : ℕ) : ℝ)
      have h2L1_pos : (0 : ℝ) < ((2 * L + 1 : ℕ) : ℝ) := by positivity
      have h2C1_pos : (0 : ℝ) < ((2 * C + 1 : ℕ) : ℝ) := by positivity
      have hΔ₀_pos : 0 < Δ₀ :=
        div_pos (lt_of_lt_of_le (div_pos hspan_pos h2C1_pos) hcomp) h2L1_pos
      have hthresh_le : thresh ≤ Δ₀ := by
        dsimp [thresh, Δ₀, K]
        rw [Nat.cast_mul, mul_comm ((2 * L + 1 : ℕ) : ℝ) ((2 * C + 1 : ℕ) : ℝ), ← div_div]
        exact div_le_div_of_nonneg_right hcomp (le_of_lt h2L1_pos)
      have hb'eq : b' = a' + (j₂ - j₁) * step := by
        dsimp [a', b']
        have h1 : j₁ ≤ j₂ := by omega
        have h2 : j₁ * step + (j₂ - j₁) * step = j₂ * step := by
          rw [← Nat.add_mul, Nat.add_sub_of_le h1]
        omega
      have hsmall : ∀ j < j₂ - j₁, F (a' + (j + 1) * step) - F (a' + j * step) ≤ Δ₀ := by
        intro j hj
        have hltJ : j₁ + j < J := by omega
        have hlj := hlight ⟨j₁ + j, hltJ⟩ (Nat.le_add_right _ _) (by dsimp; omega)
        have heq1 : a' + (j + 1) * step = a + (j₁ + j + 1) * step := by
          dsimp [a']; ring
        have heq2 : a' + j * step = a + (j₁ + j) * step := by
          dsimp [a']; ring
        rw [heq1, heq2]
        exact le_trans hlj hthresh_le
      have hspan' : ((2 * L + 1 : ℕ) : ℝ) * Δ₀ ≤ F b' - F a' := by
        dsimp [Δ₀]
        have hne : ((2 * L + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt h2L1_pos
        rw [mul_div_cancel₀ _ hne]
      obtain ⟨t, ht, htb, hgap⟩ :=
        greedy_grouping_1d hF hΔ₀_pos hstep_pos (j₂ - j₁) hb'eq hsmall L hspan'
      refine ⟨t, Δ₀, hΔ₀_pos, ht, fun i => ⟨le_trans (Nat.le_add_right a _) (htb i).1,
        le_trans (htb i).2 hb'le⟩, hgap⟩
    · push Not at hcomp
      have h2C1_pos : (0 : ℝ) < ((2 * C + 1 : ℕ) : ℝ) := by positivity
      have hext : (2 * (C : ℝ)) * (F b' - F a') < (F a' - F a) + (F b - F b') := by
        have h1 : (F b' - F a') * ((2 * C + 1 : ℕ) : ℝ) < F b - F a :=
          (lt_div_iff₀ h2C1_pos).mp hcomp
        push_cast at h1
        linarith
      rcases ih F hF a' b' ha'b' with ⟨t, Δ₀, hΔ₀, ht, htb, hgap⟩ |
          ⟨left, right, hlen, hpl, hpr, hl_bnd, hr_bnd, hlgap, hrgap⟩
      · left
        exact ⟨t, Δ₀, hΔ₀, ht, fun i => ⟨le_trans (Nat.le_add_right a _) (htb i).1,
          le_trans (htb i).2 hb'le⟩, hgap⟩
      · right
        have hFb'a'_pos : 0 < F b' - F a' := by
          have : a' < b' := by omega
          exact sub_pos.mpr (hF this)
        have hCnonneg : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
        by_cases hleft_big : (C : ℝ) * (F b' - F a') < F a' - F a
        · have ha_lt_a' : a < a' := by
            by_contra hna
            have heq : a' = a := by omega
            rw [heq, sub_self] at hleft_big
            have hnn : (0 : ℝ) ≤ (C : ℝ) * (F b' - F a') := mul_nonneg hCnonneg (le_of_lt hFb'a'_pos)
            rw [heq] at hnn
            linarith
          refine ⟨a :: left, right, by simp; omega, ?_, hpr, ?_, ?_, ?_, hrgap⟩
          · exact List.pairwise_cons.mpr ⟨fun x hx => lt_of_lt_of_le ha_lt_a' (hl_bnd x hx).1, hpl⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨le_refl _, le_of_lt hab⟩
            · exact ⟨le_trans (Nat.le_add_right a _) (hl_bnd x hx').1, le_trans (hl_bnd x hx').2 hb'le⟩
          · intro y hy
            exact ⟨le_trans (Nat.le_add_right a _) (hr_bnd y hy).1, le_trans (hr_bnd y hy).2 hb'le⟩
          · intro i j k hi hj hk hij hjk
            cases i with
            | zero =>
              cases j with
              | zero => exact (lt_irrefl _ hij).elim
              | succ j' =>
                cases k with
                | zero => exact (Nat.not_succ_le_zero _ hjk).elim
                | succ k' =>
                  have hj' : j' < left.length := Nat.lt_of_succ_lt_succ hj
                  have hk' : k' < left.length := Nat.lt_of_succ_lt_succ hk
                  have hlj : a' ≤ left[j'] := (hl_bnd _ (List.getElem_mem hj')).1
                  have hlk : left[k'] ≤ b' := (hl_bnd _ (List.getElem_mem hk')).2
                  have h1 : F left[k'] - F left[j'] ≤ F b' - F a' := by
                    have := hF.monotone hlj
                    have := hF.monotone hlk
                    linarith
                  have h2 : (C : ℝ) * (F left[k'] - F left[j']) ≤ (C : ℝ) * (F b' - F a') :=
                    mul_le_mul_of_nonneg_left h1 hCnonneg
                  have h3 : F a' ≤ F left[j'] := hF.monotone hlj
                  change (C : ℝ) * (F left[k'] - F left[j']) ≤ F left[j'] - F a
                  linarith
            | succ i' =>
              cases j with
              | zero => exact (Nat.not_lt_zero _ hij).elim
              | succ j' =>
                cases k with
                | zero => exact (Nat.not_succ_le_zero _ hjk).elim
                | succ k' =>
                  exact hlgap i' j' k' (Nat.lt_of_succ_lt_succ hi)
                    (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hk)
                    (Nat.lt_of_succ_lt_succ hij) (Nat.le_of_succ_le_succ hjk)
        · have hright_big : (C : ℝ) * (F b' - F a') < F b - F b' := by linarith
          have hb'_lt_b : b' < b := by
            by_contra hnb
            have heq : b' = b := by omega
            rw [heq, sub_self] at hright_big
            have : (0 : ℝ) ≤ (C : ℝ) * (F b - F a') := mul_nonneg hCnonneg (by rw [← heq]; exact le_of_lt hFb'a'_pos)
            linarith
          refine ⟨left, b :: right, by simp; omega, hpl, ?_, ?_, ?_, hlgap, ?_⟩
          · exact List.pairwise_cons.mpr ⟨fun y hy => lt_of_le_of_lt (hr_bnd y hy).2 hb'_lt_b, hpr⟩
          · intro x hx
            exact ⟨le_trans (Nat.le_add_right a _) (hl_bnd x hx).1, le_trans (hl_bnd x hx).2 hb'le⟩
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact ⟨le_of_lt hab, le_refl _⟩
            · exact ⟨le_trans (Nat.le_add_right a _) (hr_bnd y hy').1, le_trans (hr_bnd y hy').2 hb'le⟩
          · intro i j k hi hj hk hij hjk
            cases i with
            | zero =>
              cases j with
              | zero => exact (lt_irrefl _ hij).elim
              | succ j' =>
                cases k with
                | zero => exact (Nat.not_succ_le_zero _ hjk).elim
                | succ k' =>
                  have hj' : j' < right.length := Nat.lt_of_succ_lt_succ hj
                  have hk' : k' < right.length := Nat.lt_of_succ_lt_succ hk
                  have hrj : right[j'] ≤ b' := (hr_bnd _ (List.getElem_mem hj')).2
                  have hrk : a' ≤ right[k'] := (hr_bnd _ (List.getElem_mem hk')).1
                  have h1 : F right[j'] - F right[k'] ≤ F b' - F a' := by
                    have := hF.monotone hrj
                    have := hF.monotone hrk
                    linarith
                  have h2 : (C : ℝ) * (F right[j'] - F right[k']) ≤ (C : ℝ) * (F b' - F a') :=
                    mul_le_mul_of_nonneg_left h1 hCnonneg
                  have h3 : F right[j'] ≤ F b' := hF.monotone hrj
                  change (C : ℝ) * (F right[j'] - F right[k']) ≤ F b - F right[j']
                  linarith
            | succ i' =>
              cases j with
              | zero => exact (Nat.not_lt_zero _ hij).elim
              | succ j' =>
                cases k with
                | zero => exact (Nat.not_succ_le_zero _ hjk).elim
                | succ k' =>
                  exact hrgap i' j' k' (Nat.lt_of_succ_lt_succ hi)
                    (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hk)
                    (Nat.lt_of_succ_lt_succ hij) (Nat.le_of_succ_le_succ hjk)

/-- 1D Heavy/Light Block Dichotomy on a strictly increasing function `F : Fin N₁ → ℝ` sandwiching
a `d`-D function `h` on `[N₁]^d`: extracts `M` indices `u : Fin M → Fin N₁` (all `< N₁ - 1` so
`u t + 1 < N₁`) with `[Δ, 6Δ]`-comparable steps, uniform factor-`C'` shrinking steps, or uniform
factor-`C'` growing steps. -/
private lemma heavy_light_1d_extract (M : ℕ) (C' : ℝ) (hM : 2 ≤ M) (hC' : 2 ≤ C') :
    let L := 3 * M + 1
    let C := Nat.ceil C'
    let K := (2 * L + 1) * (2 * C + 1)
    let J := 4 * L * K
    let N₁ := J ^ (2 * L) + 1
    ∀ (F : Fin N₁ → ℝ), StrictMono F →
      ∃ (u : Fin M → Fin N₁) (hu_lt : ∀ t, (u t).1 + 1 < N₁), StrictMono u ∧
        ((∃ Δ : ℝ, 0 < Δ ∧ ∀ t : Fin M, ∀ ht : t.1 + 1 < M,
            ∀ y1 y2 : ℝ,
              F (u t) ≤ y1 → y1 < F ⟨(u t).1 + 1, hu_lt t⟩ →
              F (u ⟨t.1 + 1, ht⟩) ≤ y2 → y2 < F ⟨(u ⟨t.1 + 1, ht⟩).1 + 1, hu_lt _⟩ →
              Δ ≤ y2 - y1 ∧ y2 - y1 ≤ 6 * Δ) ∨
         (∀ t : Fin M, ∀ (ht1 : t.1 + 1 < M) (ht2 : t.1 + 2 < M),
            ∀ y0 y1 y1' y2 : ℝ,
              F (u t) ≤ y0 → y0 < F ⟨(u t).1 + 1, hu_lt t⟩ →
              F (u ⟨t.1 + 1, ht1⟩) ≤ y1 → y1 < F ⟨(u ⟨t.1 + 1, ht1⟩).1 + 1, hu_lt _⟩ →
              F (u ⟨t.1 + 1, ht1⟩) ≤ y1' → y1' < F ⟨(u ⟨t.1 + 1, ht1⟩).1 + 1, hu_lt _⟩ →
              F (u ⟨t.1 + 2, ht2⟩) ≤ y2 → y2 < F ⟨(u ⟨t.1 + 2, ht2⟩).1 + 1, hu_lt _⟩ →
              C' * (y2 - y1') ≤ y1 - y0) ∨
         (∀ t : Fin M, ∀ (ht1 : t.1 + 1 < M) (ht2 : t.1 + 2 < M),
            ∀ y0 y1 y1' y2 : ℝ,
              F (u t) ≤ y0 → y0 < F ⟨(u t).1 + 1, hu_lt t⟩ →
              F (u ⟨t.1 + 1, ht1⟩) ≤ y1 → y1 < F ⟨(u ⟨t.1 + 1, ht1⟩).1 + 1, hu_lt _⟩ →
              F (u ⟨t.1 + 1, ht1⟩) ≤ y1' → y1' < F ⟨(u ⟨t.1 + 1, ht1⟩).1 + 1, hu_lt _⟩ →
              F (u ⟨t.1 + 2, ht2⟩) ≤ y2 → y2 < F ⟨(u ⟨t.1 + 2, ht2⟩).1 + 1, hu_lt _⟩ →
              C' * (y1 - y0) ≤ y2 - y1')) := by
  intro L C K J N₁ F hF
  have hL1 : 1 ≤ L := by omega
  have hC2 : 2 ≤ C := by
    have h1 : ((2 : ℕ) : ℝ) ≤ (C : ℝ) := by
      calc ((2 : ℕ) : ℝ) = 2 := by norm_num
        _ ≤ C' := hC'
        _ ≤ (C : ℝ) := Nat.le_ceil C'
    exact Nat.cast_le.mp h1
  have hC'_le : C' ≤ (C : ℝ) := Nat.le_ceil C'
  have hN₁_pos : 0 < N₁ := by dsimp [N₁]; positivity
  let Fnat : ℕ → ℝ := fun n =>
    if h : n < N₁ then F ⟨n, h⟩ else F ⟨N₁ - 1, by omega⟩ + ((n - (N₁ - 1) : ℕ) : ℝ)
  have hFnat : StrictMono Fnat := by
    intro a b hab
    dsimp [Fnat]
    split_ifs with ha hb hb
    · exact hF hab
    · have ha_le : a ≤ N₁ - 1 := by omega
      have h1 : F ⟨a, ha⟩ ≤ F ⟨N₁ - 1, by omega⟩ := hF.monotone ha_le
      have h2 : (0 : ℝ) < ((b - (N₁ - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
    · omega
    · have : ((a - (N₁ - 1) : ℕ) : ℝ) < ((b - (N₁ - 1) : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
      linarith
  have hFnat_eq : ∀ (n : ℕ) (hn : n < N₁), Fnat n = F ⟨n, hn⟩ := fun n hn => by simp [Fnat, hn]
  have hsub : J ^ (2 * L) ≤ (N₁ - 1) - 0 := by dsimp [N₁]; omega
  rcases heavy_light_1d_rec L C hL1 hC2 (2 * L) Fnat hFnat 0 (N₁ - 1) hsub with
      ⟨t, Δ₀, hΔ₀, ht, htb, hgap⟩ |
      ⟨left, right, hlen, hpl, hpr, hl_bnd, hr_bnd, hlgap, hrgap⟩
  · -- Comparable case: take `u r := t (3 * r)`
    have hu_lt_nat : ∀ r : Fin M, t ⟨3 * r.1, by omega⟩ + 1 < N₁ := by
      intro r
      have h1 : t ⟨3 * r.1, by omega⟩ < t ⟨3 * r.1 + 1, by omega⟩ :=
        ht (show (⟨3 * r.1, by omega⟩ : Fin (L + 1)) < ⟨3 * r.1 + 1, by omega⟩ by simp)
      have h2 : t ⟨3 * r.1 + 1, by omega⟩ ≤ N₁ - 1 := (htb _).2
      omega
    let u : Fin M → Fin N₁ := fun r => ⟨t ⟨3 * r.1, by omega⟩, by have := hu_lt_nat r; omega⟩
    refine ⟨u, hu_lt_nat, ?_, Or.inl ⟨2 * Δ₀, by linarith, ?_⟩⟩
    · intro a b hab
      exact ht (show (⟨3 * a.1, by omega⟩ : Fin (L + 1)) < ⟨3 * b.1, by omega⟩ by simp; omega)
    · intro r hr y1 y2 hy1_lo hy1_hi hy2_lo hy2_hi
      have h3r1 : (u r).1 + 1 ≤ t ⟨3 * r.1 + 1, by omega⟩ := by
        have := ht (show (⟨3 * r.1, by omega⟩ : Fin (L + 1)) < ⟨3 * r.1 + 1, by omega⟩ by simp)
        dsimp [u]; omega
      have h3r4 : (u ⟨r.1 + 1, hr⟩).1 + 1 ≤ t ⟨3 * r.1 + 4, by omega⟩ := by
        have := ht (show (⟨3 * (r.1 + 1), by omega⟩ : Fin (L + 1)) < ⟨3 * r.1 + 4, by omega⟩ by simp; omega)
        dsimp [u]; omega
      have hF_le : ∀ a b, a ≤ b → b < N₁ → Fnat a ≤ Fnat b := fun a b hab _ => hFnat.monotone hab
      have hy1_lo' : Fnat (t ⟨3 * r.1, by omega⟩) ≤ y1 := by
        rw [hFnat_eq]; exact hy1_lo
      have hy1_hi' : y1 < Fnat (t ⟨3 * r.1 + 1, by omega⟩) := by
        have h1 : y1 < Fnat ((u r).1 + 1) := by rw [hFnat_eq]; exact hy1_hi
        exact lt_of_lt_of_le h1 (hFnat.monotone h3r1)
      have hy2_lo' : Fnat (t ⟨3 * r.1 + 3, by omega⟩) ≤ y2 := by
        have heq : 3 * (r.1 + 1) = 3 * r.1 + 3 := by omega
        have h1 : Fnat (t ⟨3 * (r.1 + 1), by omega⟩) ≤ y2 := by rw [hFnat_eq]; exact hy2_lo
        simpa [heq] using h1
      have hy2_hi' : y2 < Fnat (t ⟨3 * r.1 + 4, by omega⟩) := by
        have h1 : y2 < Fnat ((u ⟨r.1 + 1, hr⟩).1 + 1) := by rw [hFnat_eq]; exact hy2_hi
        exact lt_of_lt_of_le h1 (hFnat.monotone h3r4)
      have hg0 := hgap ⟨3 * r.1, by omega⟩
      have hg1 := hgap ⟨3 * r.1 + 1, by omega⟩
      have hg2 := hgap ⟨3 * r.1 + 2, by omega⟩
      have hg3 := hgap ⟨3 * r.1 + 3, by omega⟩
      simp only [Fin.succ_mk, Fin.castSucc_mk] at hg0 hg1 hg2 hg3
      constructor <;> linarith
  · -- Exterior-dominated: either `L ≤ left.length` (shrinking) or `L ≤ right.length` (growing)
    by_cases hLleft : L ≤ left.length
    · -- Shrinking case: `left` is strictly increasing; take `u r := left[3 * r]`
      have hleft_mono : ∀ i j : ℕ, (hi : i < left.length) → (hj : j < left.length) →
          i < j → left[i] < left[j] := fun i j hi hj hij =>
        List.pairwise_iff_getElem.mp hpl i j hi hj hij
      have hu_lt_nat : ∀ r : Fin M, left[3 * r.1]'(by omega) + 1 < N₁ := by
        intro r
        have h1 : left[3 * r.1]'(by omega) < left[3 * r.1 + 1]'(by omega) :=
          hleft_mono _ _ _ _ (by omega)
        have h2 : left[3 * r.1 + 1]'(by omega) ≤ N₁ - 1 := (hl_bnd _ (List.getElem_mem _)).2
        omega
      let u : Fin M → Fin N₁ := fun r => ⟨left[3 * r.1]'(by omega), by have := hu_lt_nat r; omega⟩
      refine ⟨u, hu_lt_nat, ?_, Or.inr (Or.inl ?_)⟩
      · intro a b hab
        exact hleft_mono _ _ _ _ (by omega)
      · intro r hr1 hr2 y0 y1 y1' y2 hy0_lo hy0_hi hy1_lo hy1_hi hy1'_lo hy1'_hi hy2_lo hy2_hi
        have h01 : (u r).1 + 1 ≤ left[3 * r.1 + 1]'(by omega) := by
          have := hleft_mono (3 * r.1) (3 * r.1 + 1) (by omega) (by omega) (by omega)
          dsimp [u]; omega
        have h23 : (u ⟨r.1 + 2, hr2⟩).1 + 1 ≤ left[3 * r.1 + 7]'(by omega) := by
          have := hleft_mono (3 * (r.1 + 2)) (3 * r.1 + 7) (by omega) (by omega) (by omega)
          dsimp [u]; omega
        have hy0_hi' : y0 < Fnat (left[3 * r.1 + 1]'(by omega)) := by
          have h1 : y0 < Fnat ((u r).1 + 1) := by rw [hFnat_eq]; exact hy0_hi
          exact lt_of_lt_of_le h1 (hFnat.monotone h01)
        have hy1_lo' : Fnat (left[3 * r.1 + 3]'(by omega)) ≤ y1 := by
          have h1 : Fnat (left[3 * (r.1 + 1)]'(by omega)) ≤ y1 := by rw [hFnat_eq]; exact hy1_lo
          have heq : 3 * (r.1 + 1) = 3 * r.1 + 3 := by omega
          simpa [heq] using h1
        have hy1'_lo' : Fnat (left[3 * r.1 + 3]'(by omega)) ≤ y1' := by
          have h1 : Fnat (left[3 * (r.1 + 1)]'(by omega)) ≤ y1' := by rw [hFnat_eq]; exact hy1'_lo
          have heq : 3 * (r.1 + 1) = 3 * r.1 + 3 := by omega
          simpa [heq] using h1
        have hy2_hi' : y2 < Fnat (left[3 * r.1 + 7]'(by omega)) := by
          have h1 : y2 < Fnat ((u ⟨r.1 + 2, hr2⟩).1 + 1) := by rw [hFnat_eq]; exact hy2_hi
          exact lt_of_lt_of_le h1 (hFnat.monotone h23)
        have hgap_l := hlgap (3 * r.1 + 1) (3 * r.1 + 3) (3 * r.1 + 7)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        have hdiff_nonneg : 0 ≤ y2 - y1' := by
          have h2 : F ⟨(u ⟨r.1 + 1, hr1⟩).1 + 1, hu_lt_nat _⟩ ≤ F (u ⟨r.1 + 2, hr2⟩) := by
            apply hF.monotone
            have hlt := hleft_mono (3 * (r.1 + 1)) (3 * (r.1 + 2)) (by omega) (by omega) (by omega)
            change left[3 * (r.1 + 1)]'(by omega) + 1 ≤ left[3 * (r.1 + 2)]'(by omega)
            omega
          linarith
        have hC_step : C' * (y2 - y1') ≤ (C : ℝ) * (y2 - y1') :=
          mul_le_mul_of_nonneg_right hC'_le hdiff_nonneg
        have hC_pos : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
        have h1 : (C : ℝ) * (y2 - y1') ≤
            (C : ℝ) * (Fnat (left[3 * r.1 + 7]'(by omega)) - Fnat (left[3 * r.1 + 3]'(by omega))) :=
          mul_le_mul_of_nonneg_left (by linarith) hC_pos
        linarith
    · -- Growing case: `L ≤ right.length`, `right` is strictly decreasing, so `w := right.reverse`
      -- is strictly increasing! Take `u r := w[3 * r]`
      have hLright : L ≤ right.length := by omega
      let w := right.reverse
      have hwlen : w.length = right.length := List.length_reverse
      have hw_mono : ∀ i j : ℕ, (hi : i < w.length) → (hj : j < w.length) →
          i < j → w[i] < w[j] := by
        intro i j hi hj hij
        have hrev_i : w[i] = right[right.length - 1 - i]'(by omega) := List.getElem_reverse hi
        have hrev_j : w[j] = right[right.length - 1 - j]'(by omega) := List.getElem_reverse hj
        rw [hrev_i, hrev_j]
        exact List.pairwise_iff_getElem.mp hpr
          (right.length - 1 - j) (right.length - 1 - i) (by omega) (by omega) (by omega)
      have hw_bnd : ∀ i : ℕ, (hi : i < w.length) → w[i] ≤ N₁ - 1 := by
        intro i hi
        have hmem : w[i] ∈ right := List.mem_reverse.mp (List.getElem_mem hi)
        exact (hr_bnd _ hmem).2
      have hu_lt_nat : ∀ r : Fin M, w[3 * r.1]'(by omega) + 1 < N₁ := by
        intro r
        have h1 : w[3 * r.1]'(by omega) < w[3 * r.1 + 1]'(by omega) :=
          hw_mono _ _ _ _ (by omega)
        have h2 : w[3 * r.1 + 1]'(by omega) ≤ N₁ - 1 := hw_bnd _ _
        omega
      let u : Fin M → Fin N₁ := fun r => ⟨w[3 * r.1]'(by omega), by have := hu_lt_nat r; omega⟩
      refine ⟨u, hu_lt_nat, ?_, Or.inr (Or.inr ?_)⟩
      · intro a b hab
        exact hw_mono _ _ _ _ (by omega)
      · intro r hr1 hr2 y0 y1 y1' y2 hy0_lo hy0_hi hy1_lo hy1_hi hy1'_lo hy1'_hi hy2_lo hy2_hi
        have h11 : (u ⟨r.1 + 1, hr1⟩).1 + 1 ≤ w[3 * r.1 + 4]'(by omega) := by
          have := hw_mono (3 * (r.1 + 1)) (3 * r.1 + 4) (by omega) (by omega) (by omega)
          dsimp [u]; omega
        have hy0_lo' : Fnat (w[3 * r.1]'(by omega)) ≤ y0 := by
          rw [hFnat_eq]; exact hy0_lo
        have hy1_hi' : y1 < Fnat (w[3 * r.1 + 4]'(by omega)) := by
          have h1 : y1 < Fnat ((u ⟨r.1 + 1, hr1⟩).1 + 1) := by rw [hFnat_eq]; exact hy1_hi
          exact lt_of_lt_of_le h1 (hFnat.monotone h11)
        have hy1'_hi' : y1' < Fnat (w[3 * r.1 + 4]'(by omega)) := by
          have h1 : y1' < Fnat ((u ⟨r.1 + 1, hr1⟩).1 + 1) := by rw [hFnat_eq]; exact hy1'_hi
          exact lt_of_lt_of_le h1 (hFnat.monotone h11)
        have hy2_lo' : Fnat (w[3 * r.1 + 6]'(by omega)) ≤ y2 := by
          have h1 : Fnat (w[3 * (r.1 + 2)]'(by omega)) ≤ y2 := by rw [hFnat_eq]; exact hy2_lo
          have heq : 3 * (r.1 + 2) = 3 * r.1 + 6 := by omega
          simpa [heq] using h1
        -- Translate `w[3r], w[3r+4], w[3r+6]` back to `right` indices `k > j > i`:
        let ri := right.length - 1 - (3 * r.1 + 6)
        let rj := right.length - 1 - (3 * r.1 + 4)
        let rk := right.length - 1 - (3 * r.1)
        have hgap_r := hrgap ri rj rk (by omega) (by omega) (by omega) (by omega) (by omega)
        have hwi : w[3 * r.1 + 6]'(by omega) = right[ri]'(by omega) := by
          simp [w, ri]
        have hwj : w[3 * r.1 + 4]'(by omega) = right[rj]'(by omega) := by
          simp [w, rj]
        have hwk : w[3 * r.1]'(by omega) = right[rk]'(by omega) := by
          simp [w, rk]
        rw [← hwi, ← hwj, ← hwk] at hgap_r
        have hdiff_nonneg : 0 ≤ y1 - y0 := by
          have h2 : F ⟨(u r).1 + 1, hu_lt_nat r⟩ ≤ F (u ⟨r.1 + 1, hr1⟩) := by
            apply hF.monotone
            have hlt := hw_mono (3 * r.1) (3 * (r.1 + 1)) (by omega) (by omega) (by omega)
            change w[3 * r.1]'(by omega) + 1 ≤ w[3 * (r.1 + 1)]'(by omega)
            omega
          linarith
        have hC_step : C' * (y1 - y0) ≤ (C : ℝ) * (y1 - y0) :=
          mul_le_mul_of_nonneg_right hC'_le hdiff_nonneg
        have hC_pos : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
        have h1 : (C : ℝ) * (y1 - y0) ≤
            (C : ℝ) * (Fnat (w[3 * r.1 + 4]'(by omega)) - Fnat (w[3 * r.1]'(by omega))) :=
          mul_le_mul_of_nonneg_left (by linarith) hC_pos
        linarith

/-- Part 1 of Lemma 2.6: `2^d`-box Product Ramsey extracts a subgrid `[M]^d` on which `g` depends
only on a `Nodup` list `active` of coordinates and is strictly increasing in the signed
lexicographic order `(active, σ)`. -/
private lemma lex_ramsey_order (d M : ℕ) (hd : 1 ≤ d) (hM : 2 ≤ M) :
    ∃ N : ℕ, ∀ f : (Fin d → Fin N) → ℝ,
      ∃ (ι : Fin d → Fin M → Fin N) (active : List (Fin d)) (σ : Fin d → ℝ),
        (∀ i, StrictMono (ι i)) ∧
        active.Nodup ∧
        (∀ k, σ k = 1 ∨ σ k = -1) ∧
        (Monotone f → ∀ k ∈ active, σ k = 1) ∧
        (let g : (Fin d → Fin M) → ℝ := fun x => f (fun i => ι i (x i))
         (∀ x y : Fin d → Fin M, (∀ k ∈ active, x k = y k) → g x = g y) ∧
         (∀ x y : Fin d → Fin M, ∀ p : Fin d, p ∈ active →
           (∀ q ∈ active.takeWhile (· ≠ p), x q = y q) →
           ((σ p = 1 ∧ x p < y p) ∨ (σ p = -1 ∧ y p < x p)) →
           g x < g y)) := by
  let M' := max M (d + 2)
  have hM'M : M ≤ M' := le_max_left _ _
  have hM'd : d + 2 ≤ M' := le_max_right _ _
  let ColType := (Fin d → Bool) → (Fin d → Bool) → Ordering
  have : Nonempty ColType := ⟨fun _ _ => Ordering.eq⟩
  let e : ColType ≃ Fin (Fintype.card ColType) := Fintype.equivFin ColType
  obtain ⟨N, hN⟩ := product_ramsey_box_proved d (M' + 1) (Fintype.card ColType) Fintype.card_pos
  refine ⟨N, fun f => ?_⟩
  let corner (q : Fin d → Fin N × Fin N) (u : Fin d → Bool) : Fin d → Fin N :=
    fun i => if u i then (q i).2 else (q i).1
  let col : (Fin d → Fin N × Fin N) → Fin (Fintype.card ColType) :=
    fun q => e (fun u v => compare (f (corner q u)) (f (corner q v)))
  obtain ⟨ι', cStarFin, hι', hcol⟩ := hN col
  let tbl : ColType := e.symm cStarFin
  let g' : (Fin d → Fin M') → ℝ := fun x => f (fun i => ι' i (x i).castSucc)
  -- Key property: `compare (g' x) (g' y)` depends ONLY on coordinatewise comparison!
  have hcmp : ∀ x y : Fin d → Fin M',
      compare (g' x) (g' y) = tbl (fun i => decide (y i < x i)) (fun i => decide (x i < y i)) := by
    intro x y
    let a : Fin d → Fin (M' + 1) := fun i =>
      if x i < y i then (x i).castSucc else if y i < x i then (y i).castSucc else (x i).castSucc
    let b : Fin d → Fin (M' + 1) := fun i =>
      if x i < y i then (y i).castSucc else if y i < x i then (x i).castSucc else Fin.last M'
    have hab : ∀ i, a i < b i := by
      intro i
      dsimp [a, b]
      split_ifs with h1 h2
      · exact Fin.castSucc_lt_castSucc_iff.mpr h1
      · exact Fin.castSucc_lt_castSucc_iff.mpr h2
      · exact Fin.castSucc_lt_last _
    have hq := congrArg (fun z => e.symm z (fun i => decide (y i < x i))
                                           (fun i => decide (x i < y i))) (hcol a b hab)
    simp only [col, Equiv.symm_apply_apply] at hq
    have hx_eq : corner (fun i => (ι' i (a i), ι' i (b i))) (fun i => decide (y i < x i)) =
        (fun i => ι' i (x i).castSucc) := by
      funext i
      dsimp [corner, a, b]
      rcases lt_trichotomy (x i) (y i) with hlt | heq | hgt
      · have hny : ¬ y i < x i := not_lt.mpr (le_of_lt hlt)
        simp [hlt, hny]
      · simp [heq]
      · have hnx : ¬ x i < y i := not_lt.mpr (le_of_lt hgt)
        simp [hgt, hnx]
    have hy_eq : corner (fun i => (ι' i (a i), ι' i (b i))) (fun i => decide (x i < y i)) =
        (fun i => ι' i (y i).castSucc) := by
      funext i
      dsimp [corner, a, b]
      rcases lt_trichotomy (x i) (y i) with hlt | heq | hgt
      · simp [hlt]
      · simp [heq]
      · have hnx : ¬ x i < y i := not_lt.mpr (le_of_lt hgt)
        simp [hgt, hnx]
    rw [hx_eq, hy_eq] at hq
    exact hq
  -- Classify each coordinate `k` via single-step comparison `(0 -> 1)` along `k`:
  let zeroPt : Fin d → Fin M' := fun _ => ⟨0, by omega⟩
  let stepPt (k : Fin d) : Fin d → Fin M' := Function.update zeroPt k ⟨1, by omega⟩
  let isAct (k : Fin d) : Bool := decide (g' zeroPt ≠ g' (stepPt k))
  let σ : Fin d → ℝ := fun k => if g' (stepPt k) < g' zeroPt then -1 else 1
  have hσ : ∀ k, σ k = 1 ∨ σ k = -1 := fun k => by dsimp [σ]; split_ifs <;> simp
  -- Signed coordinate flip on `Fin M'` so active coordinates become strictly increasing:
  let revFin (t : Fin M') : Fin M' := ⟨M' - 1 - t.1, by omega⟩
  have hrev_lt : ∀ a b : Fin M', a < b ↔ revFin b < revFin a := by
    intro a b; dsimp [revFin]; change a.1 < b.1 ↔ M' - 1 - b.1 < M' - 1 - a.1; omega
  have hrev_inv : ∀ a : Fin M', revFin (revFin a) = a := by
    intro a; apply Fin.ext; dsimp [revFin]; omega
  let flip (x : Fin d → Fin M') : Fin d → Fin M' :=
    fun i => if σ i = 1 then x i else revFin (x i)
  have hflip_inv : ∀ x, flip (flip x) = x := by
    intro x; funext i; dsimp [flip]; split_ifs <;> simp [hrev_inv]
  let h : (Fin d → Fin M') → ℝ := fun x => g' (flip x)
  -- `compare (h x) (h y)` ALSO depends only on `(decide (y i < x i), decide (x i < y i))`!
  have hh_cmp : ∀ x₁ y₁ x₂ y₂ : Fin d → Fin M',
      (∀ i, (x₁ i < y₁ i ↔ x₂ i < y₂ i) ∧ (y₁ i < x₁ i ↔ y₂ i < x₂ i)) →
      compare (h x₁) (h y₁) = compare (h x₂) (h y₂) := by
    intro x₁ y₁ x₂ y₂ hrel
    change compare (g' (flip x₁)) (g' (flip y₁)) = compare (g' (flip x₂)) (g' (flip y₂))
    rw [hcmp, hcmp]
    congr 1 <;> funext i <;> simp only [flip, decide_eq_decide]
    · split_ifs
      · exact (hrel i).2
      · rw [← hrev_lt, ← hrev_lt]; exact (hrel i).1
    · split_ifs
      · exact (hrel i).1
      · rw [← hrev_lt, ← hrev_lt]; exact (hrel i).2
  -- Behavior along a single coordinate `k`:
  have hsingle_inact : ∀ (k : Fin d) (x y : Fin d → Fin M'),
      isAct k = false → (∀ i, i ≠ k → x i = y i) → h x = h y := by
    intro k x y hinact hxy
    have hneq : g' zeroPt = g' (stepPt k) := by
      simpa [isAct] using hinact
    rcases lt_trichotomy (x k) (y k) with hlt | heq | hgt
    · have hcmp1 : compare (h x) (h y) = compare (g' zeroPt) (g' (stepPt k)) := by
        have hσk : σ k = 1 := by simp [σ, hneq]
        change compare (g' (flip x)) (g' (flip y)) = _
        rw [hcmp, hcmp]
        congr 1 <;> funext i <;> by_cases hik : i = k
        · subst hik
          have h1 : ¬ flip y i < flip x i := by
            simp only [flip, hσk, ↓reduceIte]; exact not_lt.mpr (le_of_lt hlt)
          have h2 : ¬ stepPt i i < zeroPt i := by simp [stepPt, zeroPt]
          simp [h1, h2]
        · have hfeq : flip x i = flip y i := by simp [flip, hxy i hik]
          simp [hfeq, stepPt, zeroPt, hik]
        · subst hik
          have h1 : flip x i < flip y i := by simp only [flip, hσk, ↓reduceIte]; exact hlt
          have h2 : zeroPt i < stepPt i i := by simp [stepPt, zeroPt]
          simp [h1, h2]
        · have hfeq : flip x i = flip y i := by simp [flip, hxy i hik]
          simp [hfeq, stepPt, zeroPt, hik]
      rw [hneq, compare_eq_iff_eq.mpr rfl] at hcmp1
      exact compare_eq_iff_eq.mp hcmp1
    · congr 1
      funext i
      by_cases hik : i = k
      · subst hik; exact heq
      · exact hxy i hik
    · symm
      have hcmp1 : compare (h y) (h x) = compare (g' zeroPt) (g' (stepPt k)) := by
        have hσk : σ k = 1 := by simp [σ, hneq]
        change compare (g' (flip y)) (g' (flip x)) = _
        rw [hcmp, hcmp]
        congr 1 <;> funext i <;> by_cases hik : i = k
        · subst hik
          have h1 : ¬ flip x i < flip y i := by
            simp only [flip, hσk, ↓reduceIte]; exact not_lt.mpr (le_of_lt hgt)
          have h2 : ¬ stepPt i i < zeroPt i := by simp [stepPt, zeroPt]
          simp [h1, h2]
        · have hfeq : flip y i = flip x i := by simp [flip, (hxy i hik).symm]
          simp [hfeq, stepPt, zeroPt, hik]
        · subst hik
          have h1 : flip y i < flip x i := by simp only [flip, hσk, ↓reduceIte]; exact hgt
          have h2 : zeroPt i < stepPt i i := by simp [stepPt, zeroPt]
          simp [h1, h2]
        · have hfeq : flip y i = flip x i := by simp [flip, (hxy i hik).symm]
          simp [hfeq, stepPt, zeroPt, hik]
      rw [hneq, compare_eq_iff_eq.mpr rfl] at hcmp1
      exact compare_eq_iff_eq.mp hcmp1
  have hsingle_act : ∀ (k : Fin d) (x y : Fin d → Fin M'),
      isAct k = true → (∀ i, i ≠ k → x i = y i) → x k < y k → h x < h y := by
    intro k x y hact hxy hlt
    have hneq : g' zeroPt ≠ g' (stepPt k) := by simpa [isAct] using hact
    by_cases hneg : g' (stepPt k) < g' zeroPt
    · have hσk : σ k = -1 := by simp [σ, hneg]
      have hcmp1 : compare (g' (flip x)) (g' (flip y)) = compare (g' (stepPt k)) (g' zeroPt) := by
        rw [hcmp, hcmp]
        congr 1 <;> funext i <;> by_cases hik : i = k
        · subst hik
          have h1 : flip y i < flip x i := by
            simp only [flip, hσk]; norm_num; exact (hrev_lt _ _).mp hlt
          have h2 : zeroPt i < stepPt i i := by simp [stepPt, zeroPt]
          simp [h1, h2]
        · have hfeq : flip x i = flip y i := by simp [flip, hxy i hik]
          simp [hfeq, stepPt, zeroPt, hik]
        · subst hik
          have h1 : ¬ flip x i < flip y i := by
            have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
            simp only [flip, hσk, hne1, ↓reduceIte]
            exact not_lt.mpr (le_of_lt ((hrev_lt _ _).mp hlt))
          have h2 : ¬ stepPt i i < zeroPt i := by simp [stepPt, zeroPt]
          simp [h1, h2]
        · have hfeq : flip x i = flip y i := by simp [flip, hxy i hik]
          simp [hfeq, stepPt, zeroPt, hik]
      have hlt_ord : compare (g' (stepPt k)) (g' zeroPt) = Ordering.lt :=
        compare_lt_iff_lt.mpr hneg
      rw [hlt_ord] at hcmp1
      exact compare_lt_iff_lt.mp hcmp1
    · have hpos : g' zeroPt < g' (stepPt k) := lt_of_le_of_ne (not_lt.mp hneg) hneq
      have hσk : σ k = 1 := by simp [σ, hneg]
      have hcmp1 : compare (g' (flip x)) (g' (flip y)) = compare (g' zeroPt) (g' (stepPt k)) := by
        rw [hcmp, hcmp]
        congr 1 <;> funext i <;> by_cases hik : i = k
        · subst hik
          have h1 : ¬ flip y i < flip x i := by
            simp only [flip, hσk, ↓reduceIte]; exact not_lt.mpr (le_of_lt hlt)
          have h2 : ¬ stepPt i i < zeroPt i := by simp [stepPt, zeroPt]
          simp [h1, h2]
        · have hfeq : flip x i = flip y i := by simp [flip, hxy i hik]
          simp [hfeq, stepPt, zeroPt, hik]
        · subst hik
          have h1 : flip x i < flip y i := by simp only [flip, hσk, ↓reduceIte]; exact hlt
          have h2 : zeroPt i < stepPt i i := by simp [stepPt, zeroPt]
          simp [h1, h2]
        · have hfeq : flip x i = flip y i := by simp [flip, hxy i hik]
          simp [hfeq, stepPt, zeroPt, hik]
      have hlt_ord : compare (g' zeroPt) (g' (stepPt k)) = Ordering.lt :=
        compare_lt_iff_lt.mpr hpos
      rw [hlt_ord] at hcmp1
      exact compare_lt_iff_lt.mp hcmp1
  -- Pairwise dominance `p ≻ q` on active coordinates: `h (stepPt q) < h (stepPt p)`!
  -- Show `h (stepPt p) ≠ h (stepPt q)` for distinct active `p, q`:
  have hdom_ne : ∀ p q : Fin d, isAct p = true → isAct q = true → p ≠ q →
      h (stepPt p) ≠ h (stepPt q) := by
    intro p q hp _ hpq heq
    let step2p : Fin d → Fin M' := Function.update zeroPt p ⟨2, by omega⟩
    have hrel : ∀ i, (stepPt q i < stepPt p i ↔ stepPt q i < step2p i) ∧
                     (stepPt p i < stepPt q i ↔ step2p i < stepPt q i) := by
      intro i
      by_cases hip : i = p
      · subst hip
        simp [stepPt, step2p, zeroPt, Function.update_of_ne hpq, Fin.lt_def]
      · by_cases hiq : i = q
        · subst hiq
          simp [stepPt, step2p, zeroPt, Function.update_of_ne hip, Fin.lt_def]
        · simp [stepPt, step2p, zeroPt, hip, hiq]
    have hcmp2 := hh_cmp (stepPt q) (stepPt p) (stepPt q) step2p hrel
    rw [heq, compare_eq_iff_eq.mpr rfl] at hcmp2
    have h2eq : h (stepPt q) = h step2p := compare_eq_iff_eq.mp hcmp2.symm
    have hlt : h (stepPt p) < h step2p :=
      hsingle_act p (stepPt p) step2p hp (fun i hi => by simp [stepPt, step2p, hi])
        (by simp [stepPt, step2p, Fin.lt_def])
    linarith
  -- Sort active coordinates by descending `h (stepPt k)` using `List.mergeSort`!
  let actFinset : Finset (Fin d) := Finset.univ.filter (fun k => isAct k = true)
  let leAct : Fin d → Fin d → Bool := fun p q => decide (h (stepPt q) ≤ h (stepPt p))
  let active : List (Fin d) := actFinset.toList.mergeSort leAct
  have hactive_mem : ∀ k, k ∈ active ↔ isAct k = true := by
    intro k
    dsimp [active]
    rw [List.mem_mergeSort, Finset.mem_toList]
    simp [actFinset]
  have hactive_nodup : active.Nodup :=
    (List.mergeSort_perm actFinset.toList leAct).nodup_iff.mpr (Finset.nodup_toList actFinset)
  have hactive_pw : active.Pairwise (fun p q => h (stepPt q) < h (stepPt p)) := by
    have hpw : active.Pairwise (fun p q => leAct p q = true) :=
      List.pairwise_mergeSort (le := leAct)
        (fun a b c hab hbc => by
          simp only [leAct, decide_eq_true_eq] at hab hbc ⊢; linarith)
        (fun a b => by
          simp only [leAct, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
        actFinset.toList
    have hnd := hactive_nodup
    rw [List.pairwise_iff_getElem] at hpw ⊢
    rw [List.nodup_iff_injective_getElem] at hnd
    intro i j hi hj hij
    have hle : h (stepPt active[j]) ≤ h (stepPt active[i]) := by
      have := hpw i j hi hj hij
      simpa [leAct] using this
    have hne : active[i] ≠ active[j] := fun heq => by
      have hinj := hnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
      have : i = j := congrArg Fin.val hinj
      omega
    have hact_i : isAct active[i] = true := (hactive_mem _).mp (List.getElem_mem hi)
    have hact_j : isAct active[j] = true := (hactive_mem _).mp (List.getElem_mem hj)
    exact lt_of_le_of_ne hle (Ne.symm (hdom_ne _ _ hact_i hact_j hne))
  -- Dependence only on active coordinates (walking over Finset of disagreeing inactive coords):
  have hdep : ∀ x y : Fin d → Fin M', (∀ k, isAct k = true → x k = y k) → h x = h y := by
    intro x y hagree
    suffices hwalk : ∀ (S : Finset (Fin d)) (u v : Fin d → Fin M'),
        (∀ k, k ∉ S → u k = v k) → (∀ k ∈ S, isAct k = false) → h u = h v by
      apply hwalk (Finset.univ.filter (fun k => isAct k = false)) x y
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false] at hk
        exact hagree k hk
      · intro k hk
        exact (Finset.mem_filter.mp hk).2
    intro S
    induction S using Finset.induction with
    | empty =>
      intro u v huv _
      congr 1; funext k; exact huv k (by simp)
    | @insert a s has ih =>
      intro u v huv hinact
      let u' := Function.update u a (v a)
      have h1 : h u = h u' := hsingle_inact a u u' (hinact a (Finset.mem_insert_self a s))
        (fun i hi => by simp [u', hi])
      have h2 : h u' = h v := ih u' v
        (fun k hk => by
          by_cases hka : k = a
          · subst hka; simp [u']
          · simp [u', hka, huv k (by simp [hka, hk])])
        (fun k hk => hinact k (Finset.mem_insert_of_mem hk))
      exact h1.trans h2
  -- Monotonicity of `h` in all coordinates (active strictly increasing, inactive constant):
  have hh_mono : ∀ x y : Fin d → Fin M', (∀ i, x i ≤ y i) → h x ≤ h y := by
    intro x y hle
    suffices hwalk : ∀ (S : Finset (Fin d)) (u v : Fin d → Fin M'),
        (∀ i, u i ≤ v i) → (∀ i, i ∉ S → u i = v i) → h u ≤ h v by
      exact hwalk Finset.univ x y hle (fun i hi => (hi (Finset.mem_univ i)).elim)
    intro S
    induction S using Finset.induction with
    | empty =>
      intro u v _ huv
      have : u = v := funext fun i => huv i (by simp)
      rw [this]
    | @insert a s has ih =>
      intro u v hle huv
      let u' := Function.update u a (v a)
      have h1 : h u ≤ h u' := by
        rcases eq_or_lt_of_le (hle a) with heq | hlt
        · have : u = u' := by
            funext i
            by_cases hia : i = a
            · subst hia; simp [u', heq]
            · simp [u', hia]
          rw [this]
        · cases hact : isAct a
          · exact le_of_eq (hsingle_inact a u u' hact (fun i hi => by simp [u', hi]))
          · exact le_of_lt (hsingle_act a u u' hact (fun i hi => by simp [u', hi]) (by simpa [u'] using hlt))
      have h2 : h u' ≤ h v := ih u' v
        (fun i => by
          by_cases hia : i = a
          · subst hia; simp [u']
          · simp [u', hia, hle i])
        (fun i hi => by
          by_cases hia : i = a
          · subst hia; simp [u']
          · simp [u', hia, huv i (by simp [hia, hi])])
      exact le_trans h1 h2
  -- Single swap `p ≻ q`: raising `p` by 1 and lowering `q` by 1 strictly increases `h`:
  have hswap : ∀ (p q : Fin d) (u v : Fin d → Fin M'),
      h (stepPt q) < h (stepPt p) →
      (∀ i, i ≠ p → i ≠ q → u i = v i) →
      u p < v p → v q < u q → h u < h v := by
    intro p q u v hpq huv hup hvq
    have hrel : ∀ i, (u i < v i ↔ stepPt q i < stepPt p i) ∧
                     (v i < u i ↔ stepPt p i < stepPt q i) := by
      intro i
      by_cases hip : i = p
      · have hne : p ≠ q := fun heq => by subst heq; exact lt_irrefl _ hpq
        have hnu : ¬ v p < u p := not_lt.mpr (le_of_lt hup)
        rw [hip]
        simp [stepPt, zeroPt, Function.update_of_ne hne, hup, hnu, Fin.lt_def]
      · by_cases hiq : i = q
        · have hnv : ¬ u q < v q := not_lt.mpr (le_of_lt hvq)
          rw [hiq]
          have hqp : q ≠ p := fun h => hip (hiq.trans h)
          simp [stepPt, zeroPt, Function.update_of_ne hqp, hvq, hnv, Fin.lt_def]
        · simp [stepPt, zeroPt, hip, hiq, huv i hip hiq]
    have hcmp1 := hh_cmp u v (stepPt q) (stepPt p) hrel
    rw [compare_lt_iff_lt.mpr hpq] at hcmp1
    exact compare_lt_iff_lt.mp hcmp1
  -- Full lexicographic dominance for `h`:
  have hlex_h : ∀ (x y : Fin d → Fin M') (p : Fin d), p ∈ active →
      (∀ q ∈ active.takeWhile (· ≠ p), x q = y q) → x p < y p → h x < h y := by
    intro x y p hp hpre hxp
    -- Collect the active coordinates strictly after `p` where `y q < x q`:
    let S : Finset (Fin d) :=
      Finset.univ.filter (fun q => isAct q = true ∧ q ≠ p ∧ h (stepPt q) < h (stepPt p) ∧ y q < x q)
    -- Every active coordinate `q ≠ p` not in `takeWhile (· ≠ p)` satisfies `h (stepPt q) < h (stepPt p)`:
    have hafter : ∀ q : Fin d, isAct q = true → q ≠ p →
        q ∉ active.takeWhile (· ≠ p) → h (stepPt q) < h (stepPt p) := by
      intro q hq hqp hntw
      have hqm : q ∈ active := (hactive_mem q).mpr hq
      obtain ⟨ip, hip, hpi⟩ := List.mem_iff_getElem.mp hp
      obtain ⟨iq, hiq, hqi⟩ := List.mem_iff_getElem.mp hqm
      have hne_idx : ip ≠ iq := fun heq => by subst heq; exact hqp (hqi.symm.trans hpi)
      by_cases hlt_idx : iq < ip
      · exfalso
        apply hntw
        have hnd := List.nodup_iff_injective_getElem.mp hactive_nodup
        have hpre_ne : ∀ j : ℕ, (hj : j < ip) → active[j]'(lt_trans hj hip) ≠ p := fun j hj heq => by
          have hinj := hnd (a₁ := ⟨j, lt_trans hj hip⟩) (a₂ := ⟨ip, hip⟩) (heq.trans hpi.symm)
          have : j = ip := congrArg Fin.val hinj
          omega
        suffices hgen : ∀ (l : List (Fin d)) (ip iq : ℕ) (hip : ip < l.length) (hiq : iq < l.length),
            iq < ip → (∀ j : ℕ, (hj : j < ip) → l[j]'(lt_trans hj hip) ≠ p) →
            l[iq]'hiq ∈ l.takeWhile (· ≠ p) by
          simpa [hqi] using hgen active ip iq hip hiq hlt_idx hpre_ne
        intro l
        induction l with
        | nil => intro _ _ hip; simp at hip
        | cons a t ih =>
          intro ip iq hip hiq hlt hne
          have ha_ne : a ≠ p := hne 0 (by omega)
          have htw_eq : (a :: t).takeWhile (· ≠ p) = a :: t.takeWhile (· ≠ p) := by
            simp [ha_ne]
          rw [htw_eq]
          cases iq with
          | zero => exact List.mem_cons_self
          | succ iq' =>
            cases ip with
            | zero => omega
            | succ ip' =>
              exact List.mem_cons_of_mem a (ih ip' iq' (by simpa using hip) (by simpa using hiq)
                (by omega) (fun j hj => hne (j + 1) (by omega)))
      · have hgt_idx : ip < iq := by omega
        have := List.pairwise_iff_getElem.mp hactive_pw ip iq hip hiq hgt_idx
        simpa [hpi, hqi] using this
    --Wait: let's clean up that `hafter` proof right away without the unused `hlt_tw`!
    -- Build the witness chain of length `S.card ≤ d` inside `Fin M'` (since `d + 2 ≤ M'`):
    -- Define `x₀` matching `y` on all coords except `p` (`0`) and `S` (`1`), and `y₀` matching `y`
    -- except `p` (`S.card + 1`) and `S` (`0`).
    have hS_le : S.card + 1 < M' := by
      have h1 : S.card ≤ Fintype.card (Fin d) := Finset.card_le_univ S
      rw [Fintype.card_fin] at h1
      omega
    -- Step-by-step induction proving `h (zero_on_p, one_on_T) < h ((T.card + 1)_on_p, zero_on_T)`
    -- for any `T ⊆ S`:
    have hchain : ∀ (T : Finset (Fin d)) (hTS : T ⊆ S),
        ∀ (base : Fin d → Fin M'),
          let uT : Fin d → Fin M' := fun i =>
            if i = p then ⟨0, by omega⟩ else if i ∈ T then ⟨1, by omega⟩ else base i
          let vT : Fin d → Fin M' := fun i =>
            if i = p then ⟨T.card + 1, by
              have h1 := Finset.card_le_card hTS
              omega⟩ else if i ∈ T then ⟨0, by omega⟩ else base i
          h uT < h vT := by
      intro T
      induction T using Finset.induction with
      | empty =>
        intro _ base
        apply hsingle_act p _ _ ((hactive_mem p).mp hp)
        · intro i hip; simp [hip]
        · simp
      | @insert q t hqt ih =>
        intro hTS base
        have hqS : q ∈ S := hTS (Finset.mem_insert_self q t)
        have hq_spec := (Finset.mem_filter.mp hqS).2
        have htS : t ⊆ S := Finset.Subset.trans (Finset.subset_insert q t) hTS
        have htc : t.card + 2 < M' := by
          have h1 : t.card + 1 = (insert q t).card := (Finset.card_insert_of_notMem hqt).symm
          have h2 : (insert q t).card ≤ S.card := Finset.card_le_card hTS
          omega
        let base1 : Fin d → Fin M' := Function.update base q ⟨1, by omega⟩
        let mid : Fin d → Fin M' := fun i =>
          if i = p then ⟨t.card + 1, by omega⟩
          else if i ∈ t then ⟨0, by omega⟩
          else base1 i
        have h1 : h (fun i => if i = p then ⟨0, by omega⟩
            else if i ∈ insert q t then ⟨1, by omega⟩ else base i) < h mid := by
          have heq : (fun i => if i = p then ⟨0, by omega⟩
              else if i ∈ insert q t then ⟨1, by omega⟩ else base i) =
              (fun i => if i = p then ⟨0, by omega⟩
                else if i ∈ t then ⟨1, by omega⟩ else base1 i) := by
            funext i
            by_cases hip : i = p
            · simp [hip]
            · by_cases hiq : i = q
              · subst hiq; simp [hip, hqt, base1]
              · simp [hip, hiq, base1]
          rw [heq]
          exact ih htS base1
        have h2 : h mid < h (fun i => if i = p then ⟨(insert q t).card + 1, by
              have := Finset.card_le_card hTS; omega⟩
            else if i ∈ insert q t then ⟨0, by omega⟩ else base i) := by
          apply hswap p q _ _ hq_spec.2.2.1
          · intro i hip hiq
            by_cases hit : i ∈ t
            · simp [mid, hip, hiq, hit]
            · simp [mid, hip, hiq, hit, base1]
          · simp only [mid, ↓reduceIte]
            change t.card + 1 < (insert q t).card + 1
            rw [Finset.card_insert_of_notMem hqt]
            omega
          · have hqp : q ≠ p := hq_spec.2.1
            simp only [mid, hqp, ↓reduceIte, hqt, Finset.mem_insert_self, base1, Function.update_self]
            exact Nat.zero_lt_one
        exact lt_trans h1 h2
    -- Now compare `(x, y)` via intermediate `x₁` (raising `x` to `y` on coords outside `S ∪ {p}`)!
    let x₁ : Fin d → Fin M' := fun i =>
      if isAct i = true then (if i = p ∨ i ∈ S then x i else y i) else y i
    have hx_le_x₁ : h x ≤ h x₁ := by
      -- First equate inactive coords to `y`, then raise active coords `i ∉ {p} ∪ S` where `x i ≤ y i`!
      let x₀ : Fin d → Fin M' := fun i => if isAct i = true then x i else y i
      have hx_eq_x₀ : h x = h x₀ := hdep x x₀ (fun k hk => by simp [x₀, hk])
      rw [hx_eq_x₀]
      apply hh_mono
      intro i
      dsimp [x₀, x₁]
      by_cases hact : isAct i = true
      · simp only [hact, ↓reduceIte]
        by_cases hpi : i = p ∨ i ∈ S
        · simp [hpi]
        · simp only [hpi, ↓reduceIte]
          push Not at hpi
          by_cases htw : i ∈ active.takeWhile (· ≠ p)
          · exact le_of_eq (hpre i htw)
          · have hdom := hafter i hact hpi.1 htw
            by_contra hlt
            push Not at hlt
            exact hpi.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hact, hpi.1, hdom, hlt⟩)
      · simp [hact]
    have hx₁_lt_y : h x₁ < h y := by
      have hrel : ∀ i,
          (x₁ i < y i ↔
            (if i = p then (⟨0, by omega⟩ : Fin M') else if i ∈ S then ⟨1, by omega⟩ else y i) <
            (if i = p then ⟨S.card + 1, hS_le⟩ else if i ∈ S then ⟨0, by omega⟩ else y i)) ∧
          (y i < x₁ i ↔
            (if i = p then (⟨S.card + 1, hS_le⟩ : Fin M') else if i ∈ S then ⟨0, by omega⟩ else y i) <
            (if i = p then ⟨0, by omega⟩ else if i ∈ S then ⟨1, by omega⟩ else y i)) := by
        intro i
        by_cases hip : i = p
        · rw [hip]
          have hactp : isAct p = true := (hactive_mem p).mp hp
          simp only [x₁, hactp, ↓reduceIte, true_or]
          have h0lt : (⟨0, by omega⟩ : Fin M') < ⟨S.card + 1, hS_le⟩ := Nat.zero_lt_succ _
          have hnot : ¬ (⟨S.card + 1, hS_le⟩ : Fin M') < ⟨0, by omega⟩ := Nat.not_lt_zero _
          exact ⟨⟨fun _ => h0lt, fun _ => hxp⟩,
            ⟨fun h => (not_lt_of_gt hxp h).elim, fun h => (hnot h).elim⟩⟩
        · by_cases hiS : i ∈ S
          · have hspec := (Finset.mem_filter.mp hiS).2
            simp only [x₁, hspec.1, ↓reduceIte, hip, hiS, or_true]
            have h10 : (⟨0, by omega⟩ : Fin M') < ⟨1, by omega⟩ := Nat.zero_lt_one
            have h01 : ¬ (⟨1, by omega⟩ : Fin M') < ⟨0, by omega⟩ := Nat.not_lt_zero _
            exact ⟨⟨fun h => (not_lt_of_gt hspec.2.2.2 h).elim, fun h => (h01 h).elim⟩,
              ⟨fun _ => h10, fun _ => hspec.2.2.2⟩⟩
          · have h1 : x₁ i = y i := by
              dsimp [x₁]; split_ifs with ha hb
              · exfalso
                rcases hb with rfl | hmem
                · exact hip rfl
                · exact hiS hmem
              · rfl
              · rfl
            simp [h1, hip, hiS]
      have hcmp1 := hh_cmp x₁ y
        (fun i => if i = p then ⟨0, by omega⟩ else if i ∈ S then ⟨1, by omega⟩ else y i)
        (fun i => if i = p then ⟨S.card + 1, hS_le⟩ else if i ∈ S then ⟨0, by omega⟩ else y i)
        hrel
      have hlt_c := hchain S (Finset.Subset.refl S) y
      rw [compare_lt_iff_lt.mpr hlt_c] at hcmp1
      exact compare_lt_iff_lt.mp hcmp1
    exact lt_of_le_of_lt hx_le_x₁ hx₁_lt_y
  -- Restrict from `Fin M'` to `Fin M` via `Fin.castLE hM'M`:
  let ι : Fin d → Fin M → Fin N := fun i x => ι' i (Fin.castLE hM'M x).castSucc
  refine ⟨ι, active, σ, ?_, hactive_nodup, hσ, ?_, ?_, ?_⟩
  · intro i a b hab
    exact hι' i (Fin.castSucc_lt_castSucc_iff.mpr ((Fin.castLEOrderEmb hM'M).strictMono hab))
  · intro hmono k hk
    have hle : g' zeroPt ≤ g' (stepPt k) := by
      apply hmono
      intro i
      by_cases hik : i = k
      · subst hik
        exact le_of_lt (hι' i (Fin.castSucc_lt_castSucc_iff.mpr (by simp [stepPt, zeroPt])))
      · simp [stepPt, zeroPt, hik]
    simp [σ, not_lt.mpr hle]
  · intro x y hagree
    let x' : Fin d → Fin M' := fun i => Fin.castLE hM'M (x i)
    let y' : Fin d → Fin M' := fun i => Fin.castLE hM'M (y i)
    have hx_eq : f (fun i => ι i (x i)) = h (flip x') := by simp [h, g', hflip_inv, ι, x']
    have hy_eq : f (fun i => ι i (y i)) = h (flip y') := by simp [h, g', hflip_inv, ι, y']
    change f (fun i => ι i (x i)) = f (fun i => ι i (y i))
    rw [hx_eq, hy_eq]
    apply hdep
    intro k hk
    have hkm : k ∈ active := (hactive_mem k).mpr hk
    simp [flip, x', y', hagree k hkm]
  · intro x y p hp hpre hdir
    let x' : Fin d → Fin M' := fun i => Fin.castLE hM'M (x i)
    let y' : Fin d → Fin M' := fun i => Fin.castLE hM'M (y i)
    have hx_eq : f (fun i => ι i (x i)) = h (flip x') := by simp [h, g', hflip_inv, ι, x']
    have hy_eq : f (fun i => ι i (y i)) = h (flip y') := by simp [h, g', hflip_inv, ι, y']
    change f (fun i => ι i (x i)) < f (fun i => ι i (y i))
    rw [hx_eq, hy_eq]
    apply hlex_h (flip x') (flip y') p hp
    · intro q hq
      simp [flip, x', y', hpre q hq]
    · rcases hdir with ⟨hσp, hlt⟩ | ⟨hσp, hlt⟩
      · simp only [flip, hσp, ↓reduceIte]
        exact (Fin.castLEOrderEmb hM'M).strictMono hlt
      · have hne : σ p ≠ 1 := by linarith
        simp only [flip, hne, ↓reduceIte]
        exact (hrev_lt _ _).mp ((Fin.castLEOrderEmb hM'M).strictMono hlt)

/-- C13: Lemma 2.6 (Lexicographic Ramsey and 1D Heavy/Light Block Dichotomy). -/
theorem lem_2_6_lex_ramsey_proved (d M : ℕ) (C' : ℝ) (hd : 1 ≤ d) (hM : 2 ≤ M) (hC' : 2 ≤ C') :
    ∃ N : ℕ, ∀ f : (Fin d → Fin N) → ℝ,
      ∃ (ι : Fin d → Fin M → Fin N) (active : List (Fin d)) (σ : Fin d → ℝ),
        (∀ i, StrictMono (ι i)) ∧
        active.Nodup ∧
        (∀ k, σ k = 1 ∨ σ k = -1) ∧
        (Monotone f → ∀ k ∈ active, σ k = 1) ∧
        (let g : (Fin d → Fin M) → ℝ := fun x => f (fun i => ι i (x i))
         (∀ x y : Fin d → Fin M, (∀ k ∈ active, x k = y k) → g x = g y) ∧
         (∀ x y : Fin d → Fin M, ∀ p : Fin d, p ∈ active →
           (∀ q ∈ active.takeWhile (· ≠ p), x q = y q) →
           ((σ p = 1 ∧ x p < y p) ∨ (σ p = -1 ∧ y p < x p)) →
           g x < g y) ∧
         (∀ k₁ rest, active = k₁ :: rest →
           let step (x : Fin d → Fin M) (t : Fin M) (ht : t.1 + 1 < M) : ℝ :=
             σ k₁ * (g (Function.update x k₁ ⟨t.1 + 1, ht⟩) - g (Function.update x k₁ t))
           (∀ x t ht, 0 < step x t ht) ∧
           ((∃ Δ : ℝ, 0 < Δ ∧ ∀ x t ht, Δ ≤ step x t ht ∧ step x t ht ≤ 6 * Δ) ∨
            (∀ x x' t (ht1 : t.1 + 1 < M) (ht2 : t.1 + 2 < M),
              C' * step x' ⟨t.1 + 1, ht1⟩ ht2 ≤ step x t ht1) ∨
            (∀ x x' t (ht1 : t.1 + 1 < M) (ht2 : t.1 + 2 < M),
              C' * step x t ht1 ≤ step x' ⟨t.1 + 1, ht1⟩ ht2)))) := by
  let L := 3 * M + 1
  let C := Nat.ceil C'
  let K := (2 * L + 1) * (2 * C + 1)
  let J := 4 * L * K
  let N₁ := J ^ (2 * L) + 1
  have hM_le_N₁ : M ≤ N₁ := by
    have hL1 : 1 ≤ L := by omega
    have hC2 : 2 ≤ C := by
      have h1 : ((2 : ℕ) : ℝ) ≤ (C : ℝ) := by
        calc ((2 : ℕ) : ℝ) = 2 := by norm_num
          _ ≤ C' := hC'
          _ ≤ (C : ℝ) := Nat.le_ceil C'
      exact Nat.cast_le.mp h1
    have hK : 1 ≤ K := by dsimp [K]; nlinarith
    have hJ : 2 ≤ J := by dsimp [J]; nlinarith
    have hpow : 2 * L ≤ J ^ (2 * L) := by
      calc 2 * L ≤ 2 ^ (2 * L) := le_of_lt Nat.lt_two_pow_self
        _ ≤ J ^ (2 * L) := Nat.pow_le_pow_left hJ _
    dsimp [N₁, L] at *
    omega
  have hN₁_ge2 : 2 ≤ N₁ := le_trans hM hM_le_N₁
  obtain ⟨N, hN⟩ := lex_ramsey_order d N₁ hd hN₁_ge2
  refine ⟨N, fun f => ?_⟩
  obtain ⟨ι₁, active, σ, hι₁, hnd, hσ, hmono, hdep, hlex⟩ := hN f
  let g₁ : (Fin d → Fin N₁) → ℝ := fun x => f (fun i => ι₁ i (x i))
  cases hact_eq : active with
  | nil =>
    let ι : Fin d → Fin M → Fin N := fun i x => ι₁ i (Fin.castLE hM_le_N₁ x)
    refine ⟨ι, [], σ, fun i => (hι₁ i).comp (Fin.castLEOrderEmb hM_le_N₁).strictMono,
      List.nodup_nil, hσ, fun _ _ hk => by simp at hk, ?_, ?_, ?_⟩
    · intro x y _
      exact hdep (fun i => Fin.castLE hM_le_N₁ (x i)) (fun i => Fin.castLE hM_le_N₁ (y i))
        (by simp [hact_eq])
    · intro _ _ _ hp; simp at hp
    · intro _ _ h; cases h
  | cons k₁ rest =>
    -- Define the slice-minimum corner `yLo` for `h₁ x := σ k₁ * g₁ x`:
    let yLo : Fin d → Fin N₁ := fun i =>
      if σ k₁ * σ i = 1 then ⟨0, by omega⟩ else ⟨N₁ - 1, by omega⟩
    let F : Fin N₁ → ℝ := fun t => σ k₁ * g₁ (Function.update yLo k₁ t)
    have hlex_top : ∀ x y : Fin d → Fin N₁, x k₁ < y k₁ → σ k₁ * g₁ x < σ k₁ * g₁ y := by
      intro x y hxy
      have hk₁_mem : k₁ ∈ active := by simp [hact_eq]
      have htw : active.takeWhile (· ≠ k₁) = [] := by simp [hact_eq]
      rcases hσ k₁ with h1 | hm1
      · rw [h1, one_mul, one_mul]
        exact hlex x y k₁ hk₁_mem (fun q hq => by rw [htw] at hq; simp at hq) (Or.inl ⟨h1, hxy⟩)
      · rw [hm1]
        have hlt := hlex y x k₁ hk₁_mem (fun q hq => by rw [htw] at hq; simp at hq) (Or.inr ⟨hm1, hxy⟩)
        linarith
    have hF_mono : StrictMono F := by
      intro a b hab
      apply hlex_top
      simpa using hab
    have hslice_lo : ∀ (x : Fin d → Fin N₁) (t : Fin N₁),
        F t ≤ σ k₁ * g₁ (Function.update x k₁ t) := by
      intro x t
      let x' := Function.update x k₁ t
      let y' := Function.update yLo k₁ t
      change σ k₁ * g₁ y' ≤ σ k₁ * g₁ x'
      by_cases hall : ∀ q ∈ active, y' q = x' q
      · exact le_of_eq (congrArg (σ k₁ * ·) (hdep y' x' hall))
      · push Not at hall
        -- Find the FIRST element `p ∈ active` with `y' p ≠ x' p`:
        have hex : ∃ idx : ℕ, ∃ hidx : idx < active.length, y' active[idx] ≠ x' active[idx] := by
          obtain ⟨q, hq, hne⟩ := hall
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hq
          exact ⟨idx, hidx, hne⟩
        let idx := Nat.find hex
        have hidx_spec := Nat.find_spec hex
        obtain ⟨hidx, hne⟩ := hidx_spec
        let p := active[idx]
        have hp_mem : p ∈ active := List.getElem_mem hidx
        have hpre_eq : ∀ q ∈ active.takeWhile (· ≠ p), y' q = x' q := by
          intro q hq
          -- Every element of `active.takeWhile (· ≠ p)` appears strictly before `idx`
          have hq_idx : ∃ j : ℕ, ∃ hj : j < idx, active[j] = q := by
            suffices hgen : ∀ (l : List (Fin d)) (i : ℕ) (hi : i < l.length),
                ∀ q ∈ l.takeWhile (· ≠ l[i]), ∃ j : ℕ, ∃ hj : j < i, l[j] = q from
              hgen active idx hidx q hq
            intro l
            induction l with
            | nil => intro _ hi; simp at hi
            | cons a t ih =>
              intro i hi q hq
              cases i with
              | zero => simp at hq
              | succ i' =>
                simp only [List.getElem_cons_succ, List.takeWhile_cons] at hq
                split_ifs at hq with ha
                · rcases List.mem_cons.mp hq with rfl | hqt
                  · exact ⟨0, Nat.succ_pos i', rfl⟩
                  · obtain ⟨j, hj, rfl⟩ := ih i' (by simpa using hi) q hqt
                    exact ⟨j + 1, Nat.succ_lt_succ hj, rfl⟩
                · simp at hq
          obtain ⟨j, hj, rfl⟩ := hq_idx
          have hnot := Nat.find_min hex hj
          push Not at hnot
          exact hnot (lt_trans hj hidx)
        have hpk₁ : p ≠ k₁ := by
          intro heq
          apply hne
          change y' p = x' p
          rw [heq]
          simp [x', y']
        have hyp : y' p = yLo p := by simp [y', hpk₁]
        have hxp : x' p = x p := by simp [x', hpk₁]
        rcases hσ k₁ with h1 | hm1 <;> rcases hσ p with hp1 | hpm1
        · have hy0 : y' p = ⟨0, by omega⟩ := by simp [hyp, yLo, h1, hp1]
          have hlt : y' p < x' p := lt_of_le_of_ne (by rw [hy0]; exact Fin.zero_le _) hne
          rw [h1, one_mul, one_mul]
          exact le_of_lt (hlex y' x' p hp_mem hpre_eq (Or.inl ⟨hp1, hlt⟩))
        · have hylast : y' p = ⟨N₁ - 1, by omega⟩ := by
            have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
            simp [hyp, yLo, h1, hpm1, hne1]
          have hlt : x' p < y' p := lt_of_le_of_ne
            (by rw [hylast]; change (x' p).1 ≤ N₁ - 1; omega) hne.symm
          rw [h1, one_mul, one_mul]
          exact le_of_lt (hlex y' x' p hp_mem hpre_eq (Or.inr ⟨hpm1, hlt⟩))
        · have hylast : y' p = ⟨N₁ - 1, by omega⟩ := by
            have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
            simp [hyp, yLo, hm1, hp1, hne1]
          have hlt : x' p < y' p := lt_of_le_of_ne
            (by rw [hylast]; change (x' p).1 ≤ N₁ - 1; omega) hne.symm
          rw [hm1]
          have := hlex x' y' p hp_mem (fun q hq => (hpre_eq q hq).symm) (Or.inl ⟨hp1, hlt⟩)
          linarith
        · have hy0 : y' p = ⟨0, by omega⟩ := by
            simp [hyp, yLo, hm1, hpm1]
          have hlt : y' p < x' p := lt_of_le_of_ne (by rw [hy0]; exact Fin.zero_le _) hne
          rw [hm1]
          have := hlex x' y' p hp_mem (fun q hq => (hpre_eq q hq).symm) (Or.inr ⟨hpm1, hlt⟩)
          linarith
    have hslice_hi : ∀ (x : Fin d → Fin N₁) (t : Fin N₁) (ht : t.1 + 1 < N₁),
        σ k₁ * g₁ (Function.update x k₁ t) < F ⟨t.1 + 1, ht⟩ := by
      intro x t ht
      apply hlex_top
      simp only [Function.update_self]
      exact Nat.lt_succ_self t.1
    obtain ⟨u, hu_lt, hu_mono, hdich⟩ := heavy_light_1d_extract M C' hM hC' F hF_mono
    -- Build final embedding `ι`: use `u` on axis `k₁` and `Fin.castLE hM_le_N₁` on all other axes!
    let emb : Fin d → Fin M → Fin N₁ := fun i t =>
      if i = k₁ then u t else Fin.castLE hM_le_N₁ t
    have hemb_mono : ∀ i, StrictMono (emb i) := by
      intro i
      dsimp [emb]
      split_ifs
      · exact hu_mono
      · exact (Fin.castLEOrderEmb hM_le_N₁).strictMono
    let ι : Fin d → Fin M → Fin N := fun i t => ι₁ i (emb i t)
    refine ⟨ι, k₁ :: rest, σ, fun i => (hι₁ i).comp (hemb_mono i),
      by simpa [hact_eq] using hnd, hσ, by simpa [hact_eq] using hmono, ?_, ?_, ?_⟩
    · intro x y hagree
      exact hdep (fun i => emb i (x i)) (fun i => emb i (y i)) (fun k hk => by
        rw [hact_eq] at hk
        simp [hagree k hk])
    · intro x y p hp hpre hdir
      rw [← hact_eq] at hp hpre
      apply hlex (fun i => emb i (x i)) (fun i => emb i (y i)) p hp
      · intro q hq; simp [hpre q hq]
      · rcases hdir with ⟨h1, hlt⟩ | ⟨hm1, hlt⟩
        · exact Or.inl ⟨h1, hemb_mono p hlt⟩
        · exact Or.inr ⟨hm1, hemb_mono p hlt⟩
    · intro k₁' rest' heq
      injection heq with hk₁_eq hrest_eq
      subst hk₁_eq
      have hupd_eq : ∀ (x : Fin d → Fin M) (t : Fin M),
          f (fun i => ι i (Function.update x k₁ t i)) =
          g₁ (Function.update (fun i => emb i (x i)) k₁ (u t)) := by
        intro x t
        dsimp [g₁, ι]
        congr 1
        funext i
        by_cases hik : i = k₁
        · subst hik; simp [emb]
        · simp [hik]
      constructor
      · intro x t ht
        change 0 < σ k₁ * (f (fun i => ι i (Function.update x k₁ ⟨t.1 + 1, ht⟩ i)) -
                           f (fun i => ι i (Function.update x k₁ t i)))
        rw [hupd_eq, hupd_eq, mul_sub]
        have h1 : σ k₁ * g₁ (Function.update (fun i => emb i (x i)) k₁ (u t)) <
            σ k₁ * g₁ (Function.update (fun i => emb i (x i)) k₁ (u ⟨t.1 + 1, ht⟩)) := by
          apply hlex_top
          simp only [Function.update_self]
          exact hu_mono (show t < ⟨t.1 + 1, ht⟩ by exact Nat.lt_succ_self t.1)
        linarith
      · rcases hdich with ⟨Δ, hΔ, hcomp⟩ | hshrink | hgrow
        · left
          refine ⟨Δ, hΔ, fun x t ht => ?_⟩
          have hres := hcomp t ht
            (σ k₁ * g₁ (Function.update (fun i => emb i (x i)) k₁ (u t)))
            (σ k₁ * g₁ (Function.update (fun i => emb i (x i)) k₁ (u ⟨t.1 + 1, ht⟩)))
            (hslice_lo _ _) (hslice_hi _ _ _)
            (hslice_lo _ _) (hslice_hi _ _ _)
          have heq : σ k₁ * (f (fun i => ι i (Function.update x k₁ ⟨t.1 + 1, ht⟩ i)) -
                             f (fun i => ι i (Function.update x k₁ t i))) =
              σ k₁ * g₁ (Function.update (fun i => emb i (x i)) k₁ (u ⟨t.1 + 1, ht⟩)) -
              σ k₁ * g₁ (Function.update (fun i => emb i (x i)) k₁ (u t)) := by
            rw [hupd_eq, hupd_eq, mul_sub]
          change Δ ≤ σ k₁ * (f (fun i => ι i (Function.update x k₁ ⟨t.1 + 1, ht⟩ i)) -
                             f (fun i => ι i (Function.update x k₁ t i))) ∧
                 σ k₁ * (f (fun i => ι i (Function.update x k₁ ⟨t.1 + 1, ht⟩ i)) -
                         f (fun i => ι i (Function.update x k₁ t i))) ≤ 6 * Δ
          rw [heq]
          exact hres
        · right; left
          intro x x' t ht1 ht2
          have hres := hshrink t ht1 ht2
            (σ k₁ * g₁ (Function.update (fun i => emb i (x i)) k₁ (u t)))
            (σ k₁ * g₁ (Function.update (fun i => emb i (x i)) k₁ (u ⟨t.1 + 1, ht1⟩)))
            (σ k₁ * g₁ (Function.update (fun i => emb i (x' i)) k₁ (u ⟨t.1 + 1, ht1⟩)))
            (σ k₁ * g₁ (Function.update (fun i => emb i (x' i)) k₁ (u ⟨t.1 + 2, ht2⟩)))
            (hslice_lo _ _) (hslice_hi _ _ _)
            (hslice_lo _ _) (hslice_hi _ _ _)
            (hslice_lo _ _) (hslice_hi _ _ _)
            (hslice_lo _ _) (hslice_hi _ _ _)
          have heq1 : σ k₁ * (f (fun i => ι i (Function.update x' k₁ ⟨t.1 + 2, ht2⟩ i)) -
                              f (fun i => ι i (Function.update x' k₁ ⟨t.1 + 1, ht1⟩ i))) =
              σ k₁ * g₁ (Function.update (fun i => emb i (x' i)) k₁ (u ⟨t.1 + 2, ht2⟩)) -
              σ k₁ * g₁ (Function.update (fun i => emb i (x' i)) k₁ (u ⟨t.1 + 1, ht1⟩)) := by
            rw [hupd_eq, hupd_eq, mul_sub]
          have heq2 : σ k₁ * (f (fun i => ι i (Function.update x k₁ ⟨t.1 + 1, ht1⟩ i)) -
                              f (fun i => ι i (Function.update x k₁ t i))) =
              σ k₁ * g₁ (Function.update (fun i => emb i (x i)) k₁ (u ⟨t.1 + 1, ht1⟩)) -
              σ k₁ * g₁ (Function.update (fun i => emb i (x i)) k₁ (u t)) := by
            rw [hupd_eq, hupd_eq, mul_sub]
          change C' * (σ k₁ * (f (fun i => ι i (Function.update x' k₁ ⟨t.1 + 2, ht2⟩ i)) -
                               f (fun i => ι i (Function.update x' k₁ ⟨t.1 + 1, ht1⟩ i)))) ≤
                σ k₁ * (f (fun i => ι i (Function.update x k₁ ⟨t.1 + 1, ht1⟩ i)) -
                        f (fun i => ι i (Function.update x k₁ t i)))
          rw [heq1, heq2]
          exact hres
        · right; right
          intro x x' t ht1 ht2
          have hres := hgrow t ht1 ht2
            (σ k₁ * g₁ (Function.update (fun i => emb i (x i)) k₁ (u t)))
            (σ k₁ * g₁ (Function.update (fun i => emb i (x i)) k₁ (u ⟨t.1 + 1, ht1⟩)))
            (σ k₁ * g₁ (Function.update (fun i => emb i (x' i)) k₁ (u ⟨t.1 + 1, ht1⟩)))
            (σ k₁ * g₁ (Function.update (fun i => emb i (x' i)) k₁ (u ⟨t.1 + 2, ht2⟩)))
            (hslice_lo _ _) (hslice_hi _ _ _)
            (hslice_lo _ _) (hslice_hi _ _ _)
            (hslice_lo _ _) (hslice_hi _ _ _)
            (hslice_lo _ _) (hslice_hi _ _ _)
          have heq1 : σ k₁ * (f (fun i => ι i (Function.update x k₁ ⟨t.1 + 1, ht1⟩ i)) -
                              f (fun i => ι i (Function.update x k₁ t i))) =
              σ k₁ * g₁ (Function.update (fun i => emb i (x i)) k₁ (u ⟨t.1 + 1, ht1⟩)) -
              σ k₁ * g₁ (Function.update (fun i => emb i (x i)) k₁ (u t)) := by
            rw [hupd_eq, hupd_eq, mul_sub]
          have heq2 : σ k₁ * (f (fun i => ι i (Function.update x' k₁ ⟨t.1 + 2, ht2⟩ i)) -
                              f (fun i => ι i (Function.update x' k₁ ⟨t.1 + 1, ht1⟩ i))) =
              σ k₁ * g₁ (Function.update (fun i => emb i (x' i)) k₁ (u ⟨t.1 + 2, ht2⟩)) -
              σ k₁ * g₁ (Function.update (fun i => emb i (x' i)) k₁ (u ⟨t.1 + 1, ht1⟩)) := by
            rw [hupd_eq, hupd_eq, mul_sub]
          change C' * (σ k₁ * (f (fun i => ι i (Function.update x k₁ ⟨t.1 + 1, ht1⟩ i)) -
                               f (fun i => ι i (Function.update x k₁ t i)))) ≤
                σ k₁ * (f (fun i => ι i (Function.update x' k₁ ⟨t.1 + 2, ht2⟩ i)) -
                        f (fun i => ι i (Function.update x' k₁ ⟨t.1 + 1, ht1⟩ i)))
          rw [heq1, heq2]
          exact hres

end EllipseOrders.Proofs
