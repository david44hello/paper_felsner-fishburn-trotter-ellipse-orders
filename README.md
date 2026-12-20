# The Felsner–Fishburn–Trotter (1999) Conjecture Is True: Not All 4-Dimensional Posets Are Planar Ellipse Orders

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Current Version:** v2 (December 20, 2026; mathematics and companion certificates unchanged from v1.01)  
**First Version:** v1.01 (December 6, 2026 ET / December 7, 2026, 00:40 UTC)  
**Preprint (Zenodo, latest version):** [https://doi.org/10.5281/zenodo.24910679](https://doi.org/10.5281/zenodo.24910679)  
**Preprint (Zenodo, v2):** [https://doi.org/10.5281/zenodo.25460808](https://doi.org/10.5281/zenodo.25460808)  
**Preprint (Zenodo, v1.01):** [https://doi.org/10.5281/zenodo.24910680](https://doi.org/10.5281/zenodo.24910680)  
**Preprint (Hexagon Math):** [https://hexagonmath.org/2612.00626](https://hexagonmath.org/2612.00626)  
**Lean 4 Formalization (tag `v2.02`):** [https://github.com/david44hello/paper_felsner-fishburn-trotter-ellipse-orders/tree/v2.02/lean](https://github.com/david44hello/paper_felsner-fishburn-trotter-ellipse-orders/tree/v2.02/lean)  
**Palomar Registration (9 selected statements on `v2.02`):** [https://palomar-registry.org/entry?id=PALOMAR-2026-12-10-000024&version=1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-10-000024&version=1)  
**Cryptographic Timestamps:** [https://github.com/david44hello/paper_felsner-fishburn-trotter-ellipse-orders/tree/main/timestamps](https://github.com/david44hello/paper_felsner-fishburn-trotter-ellipse-orders/tree/main/timestamps)

## Summary

Immediately after proving in 1998/1999 that large finite 3-dimensional grids are not circle or sphere containment orders in any Euclidean dimension, Felsner, Fishburn, and Trotter noted that planar ellipses capture all finite 3-dimensional posets (even with collinear major axes) and conjectured — recorded on W. T. Trotter's *Selected Research Problems* list (`https://trotter.math.gatech.edu/rprob.html#geometry`) — that not all finite 4-dimensional posets are planar ellipse containment orders.

This paper proves the Felsner–Fishburn–Trotter conjecture and establishes two companion results:

1. **Resolution of the Felsner–Fishburn–Trotter conjecture:** There exists a positive integer M_0 such that the 4-dimensional grid [M_0]^4 admits no inclusion representation by filled ellipses in R^2 (or in K^2 over any real closed field K). Together with the elementary d = 3 collinear-axis construction, this fixes the exact universality threshold dimension of planar ellipse containment orders at 3, two dimensions below the five-parameter Alon–Scheinerman bound of 5.
2. **Nonlinear degree-2 trigonometric polynomial obstruction:** There exists a positive integer N_0 such that no arbitrary (even nonlinear or discontinuous) order-embedding from [N_0]^4 into the 5-dimensional space of trigonometric polynomials of degree at most 2 on the circle (ordered pointwise) exists, pinning down the maximum embeddable grid dimension at 3.
3. **Sharpness M_0 >= 6:** The grids [3]^4 (and hence [2]^4), [4]^4 (256 ellipses), and [5]^4 (625 ellipses) all embed into the planar ellipse containment order, via a closed-form rank-one family for [3]^4 and exact rational S-lemma certificates for [4]^4 and [5]^4.

## Lean 4 Formalization

The main results are verified in Lean 4 using only Lean's three standard axioms, checked with `lake comparator` using `nanoda 0.4.32`, and registered on Palomar at [PALOMAR-2026-12-10-000024 (v1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-10-000024&version=1) (both the standalone `nanoda 0.4.32` check and the Palomar registration cover the 9 selected statements on tag `v2.02`).

- **Lean source (tag `v2.02`):** [tree/v2.02/lean](https://github.com/david44hello/paper_felsner-fishburn-trotter-ellipse-orders/tree/v2.02/lean)
- **Scope details:** Over the real plane R^2, all 23 mapped declarations on tag `v2.02` are proved unconditionally from Lean's three standard axioms with zero custom axioms and were checked with `lake comparator` in standard and bundled paranoid modes. The 9 selected statements checked with standalone `nanoda 0.4.32` and registered on Palomar are Theorem 1.1, Proposition 1.2, Corollary 5.12, both near-disk reductions (Theorem 6.3 and the trigonometric-to-near-disk reduction), the finite-grid embeddings of Proposition 7.1 and Theorem 7.2 ([3]^4, [4]^4, and [5]^4), and the Section 8 order-embedding existence result. The parenthetical transfer to arbitrary real closed fields K (invoking Tarski–Seidenberg) and open problems lie outside the Lean formalization.

## Contents

- `Goel_Felsner_Fishburn_Trotter_4D_Planar_Ellipse_Orders_v2.pdf` — Complete manuscript (v2, 37 pages, 4 figures; mathematics unchanged from v1.01).
- `tex/ellipse_orders.tex` — Self-contained single-file LaTeX source (compiles with standard `pdflatex` and `tikz`, no external figure files).
- `code/` — Companion exact rational S-lemma certificates and pure-stdlib Python verifier (unchanged from v1.01):
  - `code/verify_rational_cert.py` (`SHA-256: b2e8ec1ec63a613a95c6e28c9c04bfe928cdef40457b4dcac03b7440ddd34fcf`)
  - `code/rational_cert_44.json` (`SHA-256: 76deb28a9d7e1b079316e09e68d46aa874ce8a2d509960cf0131fa006c6e75d7`)
  - `code/rational_cert_54.json` (`SHA-256: b58d6d3b7ebf4515a16cc9c6dc9288acb989deb6e5cbca7d5cf92b090d86e807`)
- `SHA256SUMS` — SHA-256 checksums of all release files on this commit.

## How to Verify the Rational Certificates

The companion rational certificates for [4]^4 and [5]^4 use only Python 3's standard library (`json` and `fractions.Fraction`, with zero floating-point operations):

```bash
cd code
python3 verify_rational_cert.py rational_cert_44.json rational_cert_54.json
```

## Rights

Copyright (C) Dave Goel 2026. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (80 files: PDF, source archive, lean/, comparator/, supplemental files) | RFC 3161 (DigiCert): `2026-12-20 19:34:39 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980974** (`2026-12-20 19:40:23 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
