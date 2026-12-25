<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-10-000024](https://palomar-registry.org/entry?id=PALOMAR-2026-12-10-000024&version=1).**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 10, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_felsner-fishburn-trotter-ellipse-orders/
<!-- LIVE-LINKS-END -->

# The Felsner–Fishburn–Trotter (1999) Conjecture Is True: Not All 4-Dimensional Posets Are Planar Ellipse Orders

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_felsner-fishburn-trotter-ellipse-orders).

This directory provides a Lean 4 formalization of all 23 mapped claims (`C01`–`C23`) of the paper over `ℝ` (`EllipseOrders.Paper.Statements`), **all 23/23 proved 100% unconditionally** with zero external hypotheses, zero custom Lean axioms, zero `native_decide`, and zero `sorry` placeholders anywhere in `EllipseOrders/` or `RegistrySolution.lean`. Every mapped declaration depends solely on Lean's three standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).

- `RegistryChallenge.lean` is statement-side Comparator scaffolding (self-contained Mathlib-only, `263` lines, pure term-mode definitions, zero tactic proof blocks, `9` deliberate `sorry` placeholders) comparing 9 flagship 100%-unconditional main theorems (`thm_1_1_main`, `prop_1_2_collinear_3d`, `cor_5_12_case_ii_refutation`, `thm_6_3_near_disk_reduction`, `thm_1_1_trig2_to_neardisk`, `prop_7_1_grid_3_4`, `thm_7_2_grid_4_4`, `thm_7_2_grid_5_4`, `sec_8_trig_k_lower_bound`) against `RegistrySolution.lean`.
- Explicitly out of scope in Lean: (`NF01`) the parenthetical Tarski–Seidenberg transfer to arbitrary real closed fields `K` in Theorem 1.1(1) (all iterated ultrapowers of `ℝ` used in Sections 3–5 are proved unconditionally inside `EllipseOrders/Proofs/`); and (`NC01`) Open Problems 8.1–8.4 in Section 8.

The [guide](WHAT_TO_READ.md) documents every proved result, proof architecture, Mathlib credits, and how the release was checked.

## How to verify

Install elan, Git, Bash and Python 3. From this directory run

```sh
bash scripts/check.sh
```

On success the last line reads

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
