# The Felsner–Fishburn–Trotter (1999) Conjecture Is True: Not All 4-Dimensional Posets Are Planar Ellipse Orders

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Version:** v5
**Permanent record:** https://mathpreprints.org/QSCJE.GGLYB
**Zenodo DOI (v5):** https://doi.org/10.5281/zenodo.25553790
**Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.24910679
**Hexagon preprint:** https://hexagonmath.org/2612.00626
**Timestamp proofs:** https://github.com/david44hello/paper_felsner-fishburn-trotter-ellipse-orders/tree/main/timestamps

[Read the v5 paper](Goel_Felsner_Fishburn_Trotter_4D_Planar_Ellipse_Orders_v5.pdf) · [v5 LaTeX source](tex/Goel_Felsner_Fishburn_Trotter_4D_Planar_Ellipse_Orders_v5.tex)

## Abstract

We prove the Felsner-Fishburn-Trotter conjecture: not all finite 4-dimensional partially ordered sets are planar ellipse containment orders. Equivalently, there exists a positive integer M_0 such that the 4-dimensional grid [M_0]^4 admits no inclusion representation by filled ellipses in R^2 (or in K^2 over any real closed field K). Since every finite 3-dimensional poset is a planar ellipse order, this fixes the universality threshold dimension of planar ellipse containment orders at 3, two dimensions below the five-parameter Alon-Scheinerman bound of 5. We also establish a 4-dimensional finite-grid obstruction for arbitrary (even nonlinear or discontinuous) order-embeddings into the five-dimensional space of trigonometric polynomials of degree at most two on the circle ordered pointwise, and prove M_0 >= 6 via a closed-form embedding of [3]^4 together with exact rational S-lemma certificates for [4]^4 and [5]^4, respectively.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_felsner-fishburn-trotter-ellipse-orders/tree/v2.02/lean (checked with `lake comparator` using `nanoda` 0.4.32; registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-10-000024&version=1 ). All 9 checked statements (Theorem 1.1, Proposition 1.2, Corollary 5.12, the near-disk reduction in Theorem 6.3 and the trigonometric-to-near-disk reduction, the finite-grid embeddings of Proposition 7.1 and Theorem 7.2 for [3]^4, [4]^4, and [5]^4, and the Section 8 order-embedding existence result, over the real plane R^2) are proved unconditionally using only Lean's three standard axioms (all 23 mapped declarations on tag `v2.02` were also checked with `lake comparator` in standard and bundled paranoid modes). The parenthetical transfer to arbitrary real closed fields K (invoking Tarski-Seidenberg) and open problems are not formalized in Lean.

## License

- **Manuscript and LaTeX source:** All rights reserved.
- **Lean 4 formalization (`lean/` on tag `v2.02`):** Licensed under the Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (80 files: PDF, source archive, lean/, comparator/, supplemental files) | RFC 3161 (DigiCert): `2026-12-20 19:34:39 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980974** (`2026-12-20 19:40:23 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 15:42:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981189** (`2026-12-22 15:48:42 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:46:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 05:54:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981282** (`2026-12-23 07:00:14 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
