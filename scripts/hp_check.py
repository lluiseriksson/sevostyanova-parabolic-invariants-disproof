"""50-digit mpmath high-precision numerical cross-check (NOT a proof of exactness)."""

from __future__ import annotations

import mpmath as mp

mp.mp.dps = 50


def mat_mul(A, B):
    m, k, n = len(A), len(A[0]), len(B[0])
    return [[sum(A[i][r] * B[r][j] for r in range(k)) for j in range(n)] for i in range(m)]


def eval_H(blocks, p, X):
    n1, n2, n3 = blocks[0], blocks[1], blocks[2]
    X2 = mat_mul(X, X)
    I0 = list(range(n1 - p + 1, n1))
    I1 = list(range(n1 - p - 1, n1))
    J0 = list(range(n1, n1 + p))
    K0 = list(range(n1 + n2, n1 + n2 + p))
    M = mp.zeros(2 * p, 2 * p)
    for ri, r in enumerate(I0):
        for ci, c in enumerate(J0):
            M[ri, ci] = X[r][c]
    for ri, r in enumerate(I1):
        for ci, c in enumerate(J0):
            M[p - 1 + ri, ci] = X[r][c]
        for ci, c in enumerate(K0):
            M[p - 1 + ri, p + ci] = X2[r][c]
    return mp.det(M)


def make_transcendental_X(blocks):
    n = sum(blocks)
    bid = []
    for idx, b in enumerate(blocks):
        bid.extend([idx] * b)
    X = [[mp.mpf(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if bid[i] < bid[j]:
                X[i][j] = mp.sin(mp.mpf((i + 1) * (j + 2)) * mp.sqrt(2) + mp.mpf((i + 1) ** 2 + 3 * (j + 1)) * mp.pi / 11)
    return X


def conj_gm(X, m, t):
    n = len(X)
    # g = I + t E_{m, m+1}, g^{-1} = I - t E_{m, m+1}
    Y = [[X[i][j] for j in range(n)] for i in range(n)]
    for j in range(n):
        Y[m][j] += t * X[m + 1][j]
    for i in range(n):
        Y[i][m + 1] -= t * X[i][m]
    return Y


def main() -> None:
    tol = mp.mpf("1e-44")
    max_rel = mp.mpf(0)
    t = mp.exp(mp.mpf(1)) / mp.mpf(3)
    for blocks, p in [((3, 4, 2), 2), ((4, 5, 3), 3), ((5, 6, 4), 4), ((3, 4, 2, 2), 2)]:
        X = make_transcendental_X(blocks)
        h0 = eval_H(blocks, p, X)
        assert abs(h0) > mp.mpf("1e-10"), f"Too small h0 for {blocks}: {h0}"
        n = sum(blocks)
        for m in range(n - 1):
            hm = eval_H(blocks, p, conj_gm(X, m, t))
            rel = abs(hm - h0) / abs(h0)
            if rel > max_rel:
                max_rel = rel
            assert rel < tol, f"Residual too large for {blocks}, m={m}: {rel}"
    print(f"hp_check.py (50-dps numerical cross-check): max relative residual = {mp.nstr(max_rel, 6)}")


if __name__ == "__main__":
    main()
