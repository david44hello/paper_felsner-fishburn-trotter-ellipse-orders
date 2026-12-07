#!/usr/bin/env python3
"""
Standalone exact rational S-lemma certificate verifier (Python stdlib only: json + fractions).
Verifies rational_cert_44.json ([4]^4, 256 ellipses) and rational_cert_54.json ([5]^4, 625 ellipses):
  1. Every ellipse Q_i in Sym_3(Q) has A_00 > 0 and det(A) > 0 (strictly nondegenerate filled ellipse).
  2. Every covering edge x <cdot y has an explicit rational lambda > 0 with all 3 Sylvester leading
     principal minors M1, M2, M3 of (lambda Q_x - Q_y) STRICTLY > 0 (proving E_x subset int(E_y)).
  3. Every critical non-inclusion (L_k(t+1), U_k(t)) has an explicit rational point p* in Q^2 with
     [p*;1]^T Q_x [p*;1] < 0 AND [p*;1]^T Q_y [p*;1] > 0 (proving E_x not subseteq E_y).
By transitivity of inclusion on [n]^4, (1)-(3) constitute a 100% zero-float mathematical proof that
[n]^4 is a planar ellipse order.
"""
import json
import sys
import time
from fractions import Fraction


def build_Q(cx, cy, l00, l10, l11):
    a00 = l00 * l00
    a01 = l00 * l10
    a11 = l10 * l10 + l11 * l11
    ac0 = a00 * cx + a01 * cy
    ac1 = a01 * cx + a11 * cy
    q22 = cx * ac0 + cy * ac1 - Fraction(1)
    return ((a00, a01, -ac0), (a01, a11, -ac1), (-ac0, -ac1, q22))


def is_pd_3x3(M):
    m1 = M[0][0]
    if m1 <= 0:
        return False
    m2 = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    if m2 <= 0:
        return False
    m3 = (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )
    return m3 > 0


def eval_q(Q, x, y):
    return (
        Q[0][0] * x * x
        + Fraction(2) * Q[0][1] * x * y
        + Q[1][1] * y * y
        + Fraction(2) * Q[0][2] * x
        + Fraction(2) * Q[1][2] * y
        + Q[2][2]
    )


def verify(path):
    t0 = time.time()
    with open(path) as fp:
        cert = json.load(fp)
    n, d, N = cert["n"], cert["d"], cert["N"]
    assert d == 4 and N == n**4
    dg = cert["denom_geom"]
    Q = []
    for i, row in enumerate(cert["ellipses_int"]):
        cx, cy, l00, l10, l11 = [Fraction(v, dg) for v in row]
        Qi = build_Q(cx, cy, l00, l10, l11)
        assert Qi[0][0] > 0 and (Qi[0][0] * Qi[1][1] - Qi[0][1] * Qi[0][1]) > 0, f"Bad ellipse {i}"
        Q.append(Qi)

    # Verify exact covering edge set of [n]^4
    strides = [n**3, n**2, n, 1]
    expected_cov = set()
    for i in range(N):
        c = [(i // s) % n for s in strides]
        for k in range(4):
            if c[k] + 1 < n:
                expected_cov.add((i, i + strides[k]))
    seen_cov = set()
    for i, j, lnum, lden in cert["covering_lambdas"]:
        lam = Fraction(lnum, lden)
        assert lam > 0
        M = tuple(tuple(lam * Q[i][r][s] - Q[j][r][s] for s in range(3)) for r in range(3))
        assert is_pd_3x3(M), f"Edge ({i},{j}) failed Sylvester PD"
        seen_cov.add((i, j))
    assert seen_cov == expected_cov, "Covering edge mismatch!"

    # Verify exact critical non-inclusion set of [n]^4
    expected_crit = set()
    for k in range(4):
        for t in range(n - 1):
            x = [0, 0, 0, 0]; x[k] = t + 1
            y = [n - 1, n - 1, n - 1, n - 1]; y[k] = t
            expected_crit.add((sum(a * b for a, b in zip(x, strides)), sum(a * b for a, b in zip(y, strides))))
    seen_crit = set()
    for i, j, xn, xd, yn, yd in cert["critical_witnesses"]:
        px, py = Fraction(xn, xd), Fraction(yn, yd)
        assert eval_q(Q[i], px, py) < 0 and eval_q(Q[j], px, py) > 0, f"Crit ({i},{j}) failed witness"
        seen_crit.add((i, j))
    assert seen_crit == expected_crit, "Critical pair mismatch!"

    print(f"PASS [{n}]^4 ({path}): {N} ellipses, {len(seen_cov)} cov edges, {len(seen_crit)} crit witnesses — 100% ZERO-FLOAT VERIFIED in {time.time()-t0:.2f}s!")


if __name__ == "__main__":
    for p in sys.argv[1:]:
        verify(p)
