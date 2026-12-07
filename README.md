# The Felsner–Fishburn–Trotter (1999) Conjecture Is True: Not All 4-Dimensional Posets Are Planar Ellipse Orders

Author: Dave Goel

## Paper (Version 1.01)

- **Manuscript (36 pages, 4 figures):** [`short_1.01_4723a702.pdf`](short_1.01_4723a702.pdf)
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24910679
  - Zenodo (Version 1.01): https://doi.org/10.5281/zenodo.24910680
  - Hexagon: https://hexagonmath.org/2612.00626
- **Single-source LaTeX:** [`tex/ellipse_orders.tex`](tex/ellipse_orders.tex) (self-contained; compiles with standard `pdflatex` + `tikz`, no external figure files)
- **Companion exact rational S-lemma certificates:** [`code/`](code/)

## Summary

Immediately after proving in 1998/1999 that large finite $3$-dimensional grids are not circle or sphere containment orders in any Euclidean dimension, Felsner, Fishburn, and Trotter noted that planar ellipses capture all finite $3$-dimensional posets (even with collinear major axes) and conjectured—recorded in W. T. Trotter's *Selected Research Problems* list (`https://trotter.math.gatech.edu/rprob.html#geometry`)—that not all finite $4$-dimensional posets are planar ellipse containment orders.

This paper proves the Felsner–Fishburn–Trotter conjecture and establishes two companion results:

1. **Resolution of the Felsner–Fishburn–Trotter conjecture:** There exists a positive integer $M_0$ such that the $4$-dimensional grid $[M_0]^4$ admits no inclusion representation by filled ellipses in $\mathbb{R}^2$ (or in $K^2$ over any real closed field $K$). Together with the elementary $d = 3$ collinear-axis construction, this fixes the exact universality threshold dimension of planar ellipse containment orders at $3$, two dimensions below the five-parameter Alon–Scheinerman bound of $5$.
2. **Nonlinear $\mathrm{Trig}_{\le 2}(S^1)$ obstruction:** There exists a positive integer $N_0$ such that no arbitrary (even nonlinear or discontinuous) order-embedding $[N_0]^4 \to (\mathrm{Trig}_{\le 2}(S^1), \le_{\mathrm{pt}})$ exists, pinning down $d_{\max}(\mathrm{Trig}_{\le 2}(S^1)) = 3$.
3. **Sharpness $M_0 \ge 6$:** The grids $[3]^4$ (and hence $[2]^4$), $[4]^4$ ($256$ ellipses), and $[5]^4$ ($625$ ellipses) all embed into $(\mathcal{E}(\mathbb{R}^2), \subseteq)$, via a closed-form rank-one family for $[3]^4$ and exact rational S-lemma certificates for $[4]^4$ and $[5]^4$.

## How to verify

The companion rational certificates for $[4]^4$ and $[5]^4$ use only Python 3's standard library (`json` and `fractions.Fraction`, with zero floating-point operations):

```bash
cd code
python3 verify_rational_cert.py rational_cert_44.json rational_cert_54.json
```

SHA-256 checksums:

- `code/verify_rational_cert.py`: `b2e8ec1ec63a613a95c6e28c9c04bfe928cdef40457b4dcac03b7440ddd34fcf`
- `code/rational_cert_44.json`: `76deb28a9d7e1b079316e09e68d46aa874ce8a2d509960cf0131fa006c6e75d7`
- `code/rational_cert_54.json`: `b58d6d3b7ebf4515a16cc9c6dc9288acb989deb6e5cbca7d5cf92b090d86e807`

## License

Copyright (C) Dave Goel 2026--now. All rights reserved.
