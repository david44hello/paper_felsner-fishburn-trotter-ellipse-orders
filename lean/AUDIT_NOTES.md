# Audit Notes (`AUDIT_NOTES.md`)

- **Paper:** *The Felsner–Fishburn–Trotter (1999) Conjecture Is True: Not All 4-Dimensional Posets Are Planar Ellipse Orders* (`v1.01`, 36 pp., Zenodo concept DOI `10.5281/zenodo.24910679`, version DOI `10.5281/zenodo.24910680`, Hexagon `2612.00626v1`).
- **Toolchain:** Lean `v4.35.0` (`lean-toolchain`), Mathlib `v4.35.0` (`lake-manifest.json`), `module` mode on 100% of `.lean` files, `autoImplicit = false`, `relaxedAutoImplicit = false`.
- **Trust Surface & Zero-Drift Statement Freeze:**
  - `EllipseOrders/Defs/Core.lean` and `EllipseOrders/Defs/Projective.lean` define all objects purely over `ℝ` (`0` ultrapower or nonstandard definitions in `Defs/` or `Paper/Statements.lean`, `0` `@[ext]` attributes, `0` `private` declarations, `0` tactic proof terms in theorem signatures).
  - `EllipseOrders/Paper/Statements.lean` maps all `23/23` claims (`C01`–`C23`) unconditionally over `ℝ` (matched by `comparator/Challenge.lean` and `comparator/comparator.json`), with `0` custom axioms, `0` external `Prop` hypotheses, `0` `native_decide`, and `0` `sorry`.
  - `RegistryChallenge.lean` is self-contained Mathlib-only Comparator scaffolding (`module` mode, pure term-mode definitions, `0` tactic proof blocks, `9` deliberate `sorry` placeholders) comparing 9 flagship unconditional main theorems against `RegistrySolution.lean` (`lean/comparator.json`).
- **Kernel Axiom Audit:**
  - All `23` declarations in `EllipseOrders.Paper.Statements` (recorded in `AUDIT.md`) and all `9` declarations in `EllipseOrdersRegistry` (`RegistrySolution.lean`) depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Scope Exclusions (explicitly recorded in `CLAIM_MAP.tsv`):**
  - `NF01`: parenthetical transfer from `ℝ` to arbitrary real closed fields `K` via Tarski–Seidenberg quantifier elimination.
  - `NC01`: Open Problems 8.1–8.4 in Section 8.
- **Verification Scripts:**
  - `bash scripts/check.sh` runs `scripts/audit.py --scan`, full `lake --no-cache build`, and byte-exact `AUDIT.md` verification.
  - `bash scripts/kernel_replay.sh` runs whole-library independent kernel export replay (`leanchecker`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`).
