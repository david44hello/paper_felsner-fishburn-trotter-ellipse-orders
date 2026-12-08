# Reading Guide (`WHAT_TO_READ.md`)

Formalization of *The Felsner–Fishburn–Trotter (1999) Conjecture Is True: Not All 4-Dimensional Posets Are Planar Ellipse Orders* (`v1.01`, Zenodo concept DOI [`10.5281/zenodo.24910679`](https://doi.org/10.5281/zenodo.24910679), version DOI [`10.5281/zenodo.24910680`](https://doi.org/10.5281/zenodo.24910680)) in Lean 4 (`v4.35.0`).

## 1. Where to Start (Trust Surface)

Every theorem statement lives purely over `ℝ` — zero ultrapower, nonstandard, or certificate-table definitions enter the statement files:

1. **`RegistryChallenge.lean`** (`263` lines, `13.1` KiB, standalone Mathlib-only Palomar challenge, `module` mode, pure term-mode definitions, zero tactic proof blocks, `9` deliberate `sorry` placeholders as statement-side Comparator scaffolding): defines planar ellipses `IsPlanarEllipse`, collinear-axis ellipses `IsCollinearAxisEllipse`, `ShapeEllipse` (`toSet`, `area`, `supportFn`, `nearDisk`), trigonometric polynomials (`trig2Le`, `trigKLe`), finite grid embeddings (`HasEllipseGridEmbedding`, `HasNearDiskGridEmbedding`, `HasExpAreaGridEmbedding`, `HasTrig2GridEmbedding`), and `grid34Set`, and states the **9 flagship 100%-unconditional main theorems** (`thm_1_1_main`, `prop_1_2_collinear_3d`, `cor_5_12_case_ii_refutation`, `thm_6_3_near_disk_reduction`, `thm_1_1_trig2_to_neardisk`, `prop_7_1_grid_3_4`, `thm_7_2_grid_4_4`, `thm_7_2_grid_5_4`, `sec_8_trig_k_lower_bound`).
2. **`RegistrySolution.lean`**: proves all 9 flagship theorems in `namespace EllipseOrdersRegistry` directly from `EllipseOrders.Paper.Statements` with zero `sorry` and only Lean's three standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).
3. **`EllipseOrders/Defs/Core.lean`** and **`EllipseOrders/Defs/Projective.lean`**: full trust-surface definitions for all 23 mapped claims (`C01`–`C23`), including dual quartics (`dualQuartic`, `dualCoeff0`–`dualCoeff4`), `SO^+(2,1)` boosts & shears (`boostMat`, `shearMat`, `boostPoint`), null-basis curvature-inversion matrices (`nullQ`, `nullQInv`, `nullUpper`, `poleBoostMat`), linearized support differences (`linSupportDiff`), and ratio bands (`ratioBand`).
4. **`EllipseOrders/Paper/Statements.lean`** (matched by `comparator/Challenge.lean`): states and proves all **23/23** mapped claims (`C01`–`C23`) unconditionally over `ℝ`, with zero custom axioms, zero external `Prop` hypotheses, zero `native_decide`, and zero `sorry`.

## 2. Proof Architecture (48 Proof Modules under `EllipseOrders/Proofs/`)

- **Section 1 & Sections 7–8 (`C01`–`C05`):**
  - `Collinear3D.lean`: `prop_1_2_collinear_3d` (`d = 3` collinear-axis universality) and `sec_8_trig_k_lower_bound` (pointwise order-embedding `(k + 1)`-D universality in `Trig_{≤ k}(S¹)`, proved via a map linear in the rank coordinates).
  - `Grid34.lean`: closed-form `[3]^4` and `[2]^4` embeddings for all `0 < ε ≤ 1/100` (`prop_7_1_grid_3_4`).
  - `Cert44.lean` & `Cert54.lean`: exact rational certificates for `[4]^4` (256 ellipses, 768 covering edges, 12 critical witnesses, denominator `10^7`) and `[5]^4` (625 ellipses, 2,000 covering edges, 16 critical witnesses, denominator `10^8`): covering-edge containment is certified via congruent pure-`Int` `3×3` Sylvester S-lemma matrices, and noncontainment / order reflection is certified by evaluating both conics exactly at each rational witness and verifying opposite signs — both checked 100% inside Lean's kernel via `decide` (zero `native_decide`, zero floating-point arithmetic).
- **Section 2 (`C06`–`C14`):**
  - `DualQuartic.lean`: exact nonnegative dual quartic factorization, universal odd-coefficient bounds, `SO^+(2,1)` boost/shear covariance, two-way projective support-difference transfer, and null-basis `3×3` curvature inversion (`C06`–`C08`).
  - `Linearization.lean`: scale-free support linearization (`|f_e - q_e| ≤ (16/7) η ‖f_e‖_∞`) and derivative-value inequality (`C09`–`C10`).
  - `ProductRamsey.lean`: self-contained proof of finite `d`-D `2^d`-box Product Ramsey (Graham–Rothschild 1971), multiplicative ratio Ramsey, and lexicographic Ramsey with heavy/light block dichotomy (`C11`–`C13`).
  - `RootDichotomy.lean`: area-pinching vs uniform `≥ 2×` area growth and Root Area-Growth Dichotomy (`C14`).
- **Sections 5–6 Real-Field Preliminaries & Case-I Reduction (`C15`–`C21`, `C23`):**
  - `MultiAxisLemmas.lean`: `μ_max` submultiplicative forcing (Lemma 5.3, Sec. 5.1) and `Λ`-iteration boost, diagonal support-axis equivalence, and angle-containment bound (Lemmas 5.8–5.10, Sec. 5.3) (`C15`–`C18`).
  - `BoostArea.lean`: real-field polarity transfer and `[0.95, 1.05]` boost area formula (Lemma 6.1, `C19`).
  - `NearDiskReduction.lean`: Case-II ⇒ Case-I real-field reduction (Lemma 6.2 & Theorem 6.3, `C20`), `Trig_{≤ 2}(S¹)` ⇒ near-disk perturbation reduction (Theorem 1.1(2), `C21`), and final assembly of Main Theorem 1.1(1)–(3) (`C23`).
- **Sections 3–5 Case-II Refutation via Iterated Real Ultrapowers (`C22`):**
  - **Ultrapower Foundation (Sec. 2.1 & 4.1):** `UltraField.lean` (iterated real ultrapowers `K = ℝ^ℕ/𝒰` and `K* = K^ℕ/𝒰` built via the project's own dependent quotient by eventual equality `UltraProd` and `UltraTree`, with `defaultUltra` chosen using Mathlib's `Ultrafilter.exists_le` applied to `Filter.atTop`, and standard part `st : 𝒪_K → ℝ` via `sSup`), `UltraEllipse.lean`, `UltraDualQuartic.lean`, and `QuadSandwich.lean` (Lemma 4.5).
  - **Multi-Axis Refutation (Sec. 5.1–5.3):** `FullDiameterClosure.lean` and `BranchM1Closure.lean` (Sec. 5.2, Theorems 5.4–5.5), `PolarContract.lean`, `MultiAxisPrelim.lean`, `Case1Refutation.lean`, `Case2Refutation.lean`, and `TrackBAdapter.lean` (`cor_5_12_case_ii_refutation_of_trackA`).
  - **Hyperbolic-Quadratic Closure & Two-Slice Wall (Sec. 4.1–4.3):** `Sym2Obstruction.lean` (Lemma 4.4), `SevenVertex.lean` (Lemma 4.7), `HQuadClosure.lean`, `HQuadStep2A.lean`, `HQuadStep2.lean`, `HQuadStep3A.lean`, `HQuadStep3.lean` (Theorem 4.6, `thm_4_4_hquad`), `TwoSliceStage1.lean`, `TwoSliceStage1B.lean`, `TwoSliceStage1C.lean`, `TwoSliceStage2A.lean`, `TwoSliceStage2B1.lean`, `TwoSliceStage2B2.lean`, `TwoSliceStage2B.lean`, `TwoSliceStage2C.lean`, `TwoSliceStage2D.lean`, and `TwoSliceWall.lean` (Sec. 4.3, Theorem 4.9, `thm_4_2_wall1`).
  - **Single-Axis Non-Osculation & Reduction (Sec. 3.1–3.2):** `SingleAxisWedges.lean`, `SingleAxisCurv.lean`, `SingleAxisNonOsc.lean` (Theorem 3.7), `SingleAxisReduction1.lean`, `SingleAxisReduction2A.lean`, `SingleAxisReduction2.lean`, and `SingleAxisReduction.lean` (Theorem 3.8, `thm_single_axis_refutation`).

## 3. Mathlib Credits & Honesty Notes

- **Imported Mathlib results:** standard real analysis, trigonometry, square roots, `Matrix` algebra, `Fintype`/`Finset` combinatorics, `Ultrafilter.exists_le` applied to `Filter.atTop` (used to choose `defaultUltra` for the project's own dependent-quotient ultraproduct infrastructure `UltraProd` and `UltraTree` in `UltraField.lean`), and `Real.exists_isLUB` / `sSup` (for the standard-part homomorphism and `muMax`). All geometric containment theorems, dual quartics, Product/Ratio/Lexicographic Ramsey theorems, S-lemma rational certificate verifications, and Sections 3–6 refutation arguments are proved from first principles in `EllipseOrders/Proofs/`.
- **Kernel-checked finite certificate verification (`Cert44.lean`, `Cert54.lean`):** covering-edge containment for `[4]^4` and `[5]^4` is verified by Lean's kernel via `decide` using Sylvester's criterion on exact integer `3×3` matrices, while noncontainment / order reflection at every critical witness is verified by Lean's kernel via `decide` by evaluating the two conics exactly at each rational witness and checking opposite signs (no `native_decide`, no floats).
- **Explicitly out of scope (`CLAIM_MAP.tsv`):**
  - `NF01`: parenthetical transfer of Theorem 1.1(1) from `ℝ` to arbitrary real closed fields `K` via Tarski–Seidenberg quantifier elimination (not in Mathlib `v4.35.0`; all iterated ultrapowers of `ℝ` used in the proof are formalized unconditionally).
  - `NC01`: Open Problems 8.1–8.4 in Section 8.

## 4. How the Release Was Checked

1. **Full cold build, source scan, and mapped axiom audit (`bash scripts/check.sh`):** runs `python3 -B scripts/audit.py --scan`, full `lake --no-cache build` of `EllipseOrders` and `RegistrySolution`, and byte-exact verification of `AUDIT.md` confirming that all 23 declarations in `EllipseOrders.Paper.Statements` (plus all 9 declarations in `RegistrySolution.lean`) depend strictly on `[propext, Classical.choice, Quot.sound]`.
2. **Whole-library multi-kernel export replay (`bash scripts/kernel_replay.sh`):** replays the full exported library independently through five further checkers — `leanchecker` (`--from-export` and paranoid), `lean4lean`, `nanoda` (`0.4.32`), `con-leche`, and `con-ron`.
3. **Sandboxed `lake comparator` verification (`comparator/README.md`):** verifies definitional and type equality with zero forbidden axioms on both `lean/comparator.json` (9 flagship unconditional targets in `RegistryChallenge.lean` vs. `RegistrySolution.lean`, including a mutated-definition negative control) and `comparator/comparator.json` (all 23 mapped claims in `comparator/Challenge.lean` vs. `EllipseOrders`), using both the standard Lean kernel and independent external checkers (`nanoda 0.4.32` and `--paranoid`).
