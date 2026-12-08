# Comparator Verification for All 23 Mapped Declarations

This directory holds `Challenge.lean` (all 23 mapped theorem statements of `EllipseOrders.Paper.Statements` with their proofs left open), `comparator.json`, and `lakefile.toml` for whole-library verification against `EllipseOrders` using `lake comparator`.

To run standard or paranoid comparator verification on a fresh tree (copying `comparator/Challenge.lean`, `comparator/comparator.json`, and `comparator/lakefile.toml` alongside `lean/EllipseOrders/`, `lean/EllipseOrders.lean`, `lean/lean-toolchain`, and `lean/lake-manifest.json`):

```sh
lake comparator --config=comparator.json
lake comparator --config=comparator.json --paranoid
```

To run with an external `nanoda` binary (such as `nanoda 0.4.32`), add to a copy of `comparator.json`:

```json
"external_kernels": {
  "nanoda": ["/path/to/nanoda_bin"]
}
```

For the self-contained Mathlib-only 9-theorem flagship unconditional challenge (`RegistryChallenge.lean` vs `RegistrySolution.lean`), run `lake comparator --config=comparator.json` directly inside `lean/`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0; see LICENSE.
