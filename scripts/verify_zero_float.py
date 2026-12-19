"""Exact zero-float Z/Q verification for Sevostyanova (2012) disproof."""

from __future__ import annotations

import json
import os
from pathlib import Path
import sympy as sp

ROOT = Path(__file__).resolve().parent.parent


def det_int(mat: list[list[int]]) -> int:
    """Exact fraction-free Bareiss determinant over Z (zero floats)."""
    m = len(mat)
    if m == 0:
        return 1
    A = [[int(x) for x in row] for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(m - 1):
        piv = -1
        for r in range(k, m):
            if A[r][k] != 0:
                piv = r
                break
        if piv == -1:
            return 0
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        pk = A[k][k]
        for i in range(k + 1, m):
            for j in range(k + 1, m):
                A[i][j] = (A[i][j] * pk - A[i][k] * A[k][j]) // prev_pivot
            A[i][k] = 0
        prev_pivot = pk
    return sign * A[m - 1][m - 1]


def build_H_matrix_int(
    n1: int, n2: int, n3: int, p: int, A: list[list[int]], B: list[list[int]]
) -> list[list[int]]:
    AB = [
        [sum(A[i][k] * B[k][j] for k in range(n2)) for j in range(n3)]
        for i in range(n1)
    ]
    I0 = list(range(n1 - p + 1, n1))
    I1 = list(range(n1 - p - 1, n1))
    M = [[0] * (2 * p) for _ in range(2 * p)]
    for ri, r in enumerate(I0):
        for c in range(p):
            M[ri][c] = A[r][c]
    for ri, r in enumerate(I1):
        for c in range(p):
            M[p - 1 + ri][c] = A[r][c]
            M[p - 1 + ri][p + c] = AB[r][c]
    return M


def build_H_symbolic(blocks: tuple[int, ...], p: int):
    n1, n2, n3 = blocks[0], blocks[1], blocks[2]
    n = sum(blocks)
    bid = []
    for idx, b in enumerate(blocks):
        bid.extend([idx] * b)
    vars_dict = {}
    X = sp.zeros(n, n)
    for i in range(n):
        for j in range(i + 1, n):
            if bid[i] < bid[j]:
                s = sp.Symbol(f"x_{i+1}_{j+1}")
                vars_dict[(i, j)] = s
                X[i, j] = s
    X2 = X * X
    I0 = list(range(n1 - p + 1, n1))
    I1 = list(range(n1 - p - 1, n1))
    J0 = list(range(n1, n1 + p))
    K0 = list(range(n1 + n2, n1 + n2 + p))
    M = sp.zeros(2 * p, 2 * p)
    for ri, r in enumerate(I0):
        for ci, c in enumerate(J0):
            M[ri, ci] = X[r, c]
    for ri, r in enumerate(I1):
        for ci, c in enumerate(J0):
            M[p - 1 + ri, ci] = X[r, c]
        for ci, c in enumerate(K0):
            M[p - 1 + ri, p + ci] = X2[r, c]
    H = sp.expand(M.det())
    return n, bid, vars_dict, X, H


def check_invariance(n: int, vars_dict, X, poly) -> bool:
    for m in range(n - 1):
        E = sp.zeros(n, n)
        E[m, m + 1] = 1
        dX = E * X - X * E
        val = 0
        for (a, b), sym in vars_dict.items():
            entry = dX[a, b]
            if entry != 0:
                val += entry * sp.diff(poly, sym)
        if sp.expand(val) != 0:
            return False
    return True


def check_multidegree(n: int, vars_dict, poly) -> list[list[int]]:
    syms = [vars_dict[k] for k in sorted(vars_dict)]
    keys = sorted(vars_dict)
    p = sp.Poly(poly, *syms, domain="ZZ")
    weights = set()
    for mon in p.monoms():
        w = [0] * n
        for (a, b), e in zip(keys, mon):
            w[a] += e
            w[b] -= e
        weights.add(tuple(w))
    return [list(w) for w in sorted(weights)]


def expected_weight(blocks: tuple[int, ...], p: int) -> list[int]:
    n1, n2, n3 = blocks[0], blocks[1], blocks[2]
    n = sum(blocks)
    w = [0] * n
    for r in range(n1 - p - 1, n1):
        w[r] += 1
    for r in range(n1 - p + 1, n1):
        w[r] += 1
    for c in range(n1, n1 + p):
        w[c] -= 1
    for c in range(n1 + n2, n1 + n2 + p):
        w[c] -= 1
    return w


def verify_witness_unitriangular(p_max: int = 8) -> list[dict]:
    out = []
    for p in range(2, p_max + 1):
        n1, n2, n3 = p + 1, p + 2, p
        A = [[0] * n2 for _ in range(n1)]
        B = [[0] * n3 for _ in range(n2)]
        A[0][p - 1] = 1
        A[1][p] = 1
        B[p][0] = 1
        for t in range(p - 1):
            A[2 + t][t] = 1
            B[t][1 + t] = 1
        M = build_H_matrix_int(n1, n2, n3, p, A, B)
        d = det_int(M)
        assert d == 1, f"Witness det != 1 for p={p}: {d}"
        out.append({"p": p, "blocks": [n1, n2, n3], "det": d})
    return out


def verify_boundary_factorization_int(p_max: int = 6) -> list[dict]:
    # Deterministic non-trivial integer matrices (no random, pure arithmetic)
    out = []
    for p in range(2, p_max + 1):
        n1, n2, n3 = p + 1, p + 1, p
        # Use Vandermonde-like / quadratic integer entries to avoid degeneracy
        A = [[(i + 1) ** j + (i * j + 1 if (i + j) % 2 == 0 else -(i + 2 * j)) for j in range(n2)] for i in range(n1)]
        B = [[(i + 2) ** j + (3 * i - j + 1 if (i * j) % 3 == 0 else i + j + 2) for j in range(n3)] for i in range(n2)]
        AB = [[sum(A[i][k] * B[k][j] for k in range(n2)) for j in range(n3)] for i in range(n1)]
        M = build_H_matrix_int(n1, n2, n3, p, A, B)
        hval = det_int(M)
        detA = det_int(A)
        Q = [AB[2 + r][:] for r in range(p - 1)] + [B[p][:]]
        qval = det_int(Q)
        expected = ((-1) ** (p - 1)) * detA * qval
        assert detA != 0 and qval != 0, f"Degenerate test matrix at p={p}"
        assert hval == expected, f"Boundary factorization mismatch at p={p}: {hval} != {expected}"
        out.append({
            "p": p,
            "blocks": [n1, n2, n3],
            "sign": (-1) ** (p - 1),
            "h_val": str(hval),
            "det_A": str(detA),
            "q_val": str(qval),
            "exact_match": True,
        })
    return out


def verify_exhaustive_342_chains() -> dict:
    blocks = (3, 4, 2)
    n = sum(blocks)
    bid = [0, 0, 0, 1, 1, 1, 1, 2, 2]
    Mset = {(i, j) for i in range(n) for j in range(i + 1, n) if bid[i] < bid[j]}
    intervals = [(a, b) for a in range(n) for b in range(a, n)]

    def cond4(I, J):
        a1, a2 = I
        b1, b2 = J
        for a in range(a2 + 1, n):
            for b in range(b1, b2 + 1):
                if a < b and (a, b) in Mset:
                    return False
        for a in range(a1, a2 + 1):
            for b in range(0, b1):
                if a < b and (a, b) in Mset:
                    return False
        return True

    valid_pairs = [(I, J) for I in intervals for J in intervals if cond4(I, J)]
    valid_pairs_nz = [(I, J) for (I, J) in valid_pairs if J[1] > I[0]]

    valid_weights = set()
    total_chains = 0

    def enum_chains(last_I_end: int, last_J_end: int, cur_pairs):
        nonlocal total_chains
        if cur_pairs:
            sI = sum(I[1] - I[0] + 1 for I, _ in cur_pairs)
            sJ = sum(J[1] - J[0] + 1 for _, J in cur_pairs)
            if sI == sJ:
                total_chains += 1
                w = [0] * n
                for I, J in cur_pairs:
                    for a in range(I[0], I[1] + 1):
                        w[a] += 1
                    for b in range(J[0], J[1] + 1):
                        w[b] -= 1
                valid_weights.add(tuple(w))
        for I, J in valid_pairs_nz:
            if I[0] > last_I_end and J[0] > last_J_end:
                enum_chains(I[1], J[1], cur_pairs + [(I, J)])

    enum_chains(-1, -1, [])

    # Also test all generalized profiles (a, b, c, d) with a in 0..3, d in 0..2, b,c in 0..4, a+c=b+d
    # (which includes empty-interval degenerate chains like L_{3,8} = (X^2)_{3,8}).
    profile_weights = set()
    for a in range(4):
        for d in range(3):
            if a == 0 and d == 0:
                continue
            for b in range(min(a, 4) + 1):
                for c in range(min(d, 4) + 1):
                    if a + c != b + d:
                        continue
                    w = [0] * n
                    for r in range(3 - a, 3):
                        w[r] += 1
                    for col in range(3, 3 + b):
                        w[col] -= 1
                    for r in range(7 - c, 7):
                        w[r] += 1
                    for col in range(7, 7 + d):
                        w[col] -= 1
                    profile_weights.add(tuple(w))

    target = (1, 1, 2, -1, -1, 0, 0, -1, -1)

    def count_decomps(wset):
        wl = sorted(w for w in wset if all(w[t] >= 0 for t in range(3)) and all(w[t] <= 0 for t in range(7, 9)))
        found = 0

        def dfs(idx, rem):
            nonlocal found
            if all(x == 0 for x in rem):
                found += 1
                return
            if idx == len(wl):
                return
            w = wl[idx]
            if all(w[t] == 0 for t in range(3)) and all(w[t] == 0 for t in range(7, 9)):
                return
            dfs(idx + 1, rem)
            k = 1
            while True:
                nr = tuple(rem[t] - k * w[t] for t in range(n))
                if any(nr[t] < 0 for t in range(3)) or any(nr[t] > 0 for t in range(7, 9)):
                    break
                dfs(idx + 1, nr)
                k += 1

        dfs(0, target)
        return found

    # Count only nonzero-sign-consistent valid weights for exact DFS
    # (for all_chains, every nonzero chain lies inside profile_weights; verify!)
    nonneg_chains = count_decomps(valid_weights)
    nonneg_profiles = count_decomps(profile_weights)
    assert nonneg_chains == 0
    assert nonneg_profiles == 0
    return {
        "valid_cond4_pairs": len(valid_pairs),
        "valid_cond4_pairs_posroot": len(valid_pairs_nz),
        "total_chains": total_chains,
        "distinct_chain_weights": len(valid_weights),
        "distinct_profile_weights": len(profile_weights),
        "decomps_from_valid_chains": nonneg_chains,
        "decomps_from_all_profiles": nonneg_profiles,
    }


def verify_hyp_small_weights(n1: int, n2: int, n3: int, p: int, relaxed: bool) -> int:
    n = n1 + n2 + n3

    def w_M(a):
        w = [0] * n
        for r in range(n1 - a, n1):
            w[r] += 1
        for c in range(n1, n1 + a):
            w[c] -= 1
        return tuple(w)

    def w_N(d):
        w = [0] * n
        for r in range(n1 + n2 - d, n1 + n2):
            w[r] += 1
        for c in range(n1 + n2, n1 + n2 + d):
            w[c] -= 1
        return tuple(w)

    def w_L(a, d):
        b, c = a - 1, d - 1
        if b > n2 or c > n2:
            return None
        w = [0] * n
        for r in range(n1 - a, n1):
            w[r] += 1
        for col in range(n1, n1 + b):
            w[col] -= 1
        for r in range(n1 + n2 - c, n1 + n2):
            w[r] += 1
        for col in range(n1 + n2, n1 + n2 + d):
            w[col] -= 1
        return tuple(w)

    def add(u, v):
        return tuple(x + y for x, y in zip(u, v))

    def sub(u, v):
        return tuple(x - y for x, y in zip(u, v))

    wset = set()
    Ms = {a: w_M(a) for a in range(1, min(n1, n2) + 1)}
    Ns = {d: w_N(d) for d in range(1, min(n2, n3) + 1)}
    Ls = {}
    for a in range(1, min(n1, n2 + 1) + 1):
        for d in range(1, min(n3, n2 + 1) + 1):
            wl = w_L(a, d)
            if wl is not None:
                Ls[(a, d)] = wl
    wset.update(Ms.values())
    wset.update(Ns.values())
    wset.update(Ls.values())
    for a in range(2, n1 + 1):
        for d1 in range(1, n3 + 1):
            d2_range = range(d1 + 1, n3 + 1) if relaxed else [d1 + 1]
            for d2 in d2_range:
                if d2 > n3:
                    continue
                for ap in [a - 1, a]:
                    if (a - 1, d1) in Ls and (a, d2) in Ls and ap in Ms:
                        wset.add(sub(add(Ls[(a - 1, d1)], Ls[(a, d2)]), Ms[ap]))
    for a2 in range(1, n1 + 1):
        for a1 in range(a2 + 1, n1 + 1):
            for d1 in range(1, n3 + 1):
                d2_range = range(d1 + 1, n3 + 1) if relaxed else [d1 + 1]
                for d2 in d2_range:
                    if d2 > n3:
                        continue
                    for dp in [d1, d2]:
                        if (a1, d2) in Ls and (a2, d1) in Ls and dp in Ns:
                            wset.add(sub(add(Ls[(a1, d2)], Ls[(a2, d1)]), Ns[dp]))
    for a in range(2, n1 + 1):
        for d1 in range(1, n3 + 1):
            d2_range = range(d1 + 1, n3 + 1) if relaxed else [d1 + 1]
            for d2 in d2_range:
                if d2 > n3:
                    continue
                for ap in [a - 1, a]:
                    for dp in [d1, d2]:
                        if (a - 1, d1) in Ls and (a, d2) in Ls and ap in Ms and dp in Ns:
                            wset.add(sub(sub(add(Ls[(a - 1, d1)], Ls[(a, d2)]), Ms[ap]), Ns[dp]))
    target = tuple(expected_weight((n1, n2, n3), p))
    wl = sorted(wset)
    found = 0

    def dfs(idx, rem):
        nonlocal found
        if all(x == 0 for x in rem):
            found += 1
            return
        if idx == len(wl):
            return
        w = wl[idx]
        dfs(idx + 1, rem)
        k = 1
        while True:
            nr = tuple(rem[t] - k * w[t] for t in range(n))
            if any(nr[t] < 0 for t in range(n1)) or any(nr[t] > 0 for t in range(n1 + n2, n)):
                break
            dfs(idx + 1, nr)
            k += 1

    dfs(0, target)
    return found


def verify_B13_identity() -> dict:
    n1, n2, n3 = 3, 4, 2
    A = sp.Matrix(n1, n2, lambda i, j: sp.Symbol(f"x_{i+1}_{n1+j+1}"))
    B = sp.Matrix(n2, n3, lambda i, j: sp.Symbol(f"x_{n1+i+1}_{n1+n2+j+1}"))
    AB = A * B

    def cm(a, b, c, d):
        M11 = A[n1 - a : n1, 0:b] if (a > 0 and b > 0) else sp.zeros(a, b)
        M12 = AB[n1 - a : n1, 0:d] if (a > 0 and d > 0) else sp.zeros(a, d)
        M21 = sp.zeros(c, b)
        M22 = B[n2 - c : n2, 0:d] if (c > 0 and d > 0) else sp.zeros(c, d)
        return sp.expand(sp.BlockMatrix([[M11, M12], [M21, M22]]).as_explicit().det())

    N1 = cm(0, 0, 1, 1)
    L18 = cm(3, 2, 0, 1)
    L19 = cm(3, 2, 1, 2)
    L38 = cm(1, 0, 0, 1)
    L39 = cm(1, 0, 1, 2)
    B13_8, rem = sp.div(sp.expand(L19 * L38 - L39 * L18), N1)
    assert rem == 0
    _, _, _, _, H = build_H_symbolic((3, 4, 2), 2)
    assert sp.expand(B13_8 - H) == 0
    fac = sp.factor_list(H)
    assert len(fac[1]) == 1 and fac[1][0][1] == 1
    deg = int(sp.Poly(fac[1][0][0], domain="ZZ").total_degree())
    assert deg == 6
    return {
        "n_terms": len(sp.Add.make_args(H)),
        "exact_eq_B13_8": True,
        "remainder_zero": True,
        "irreducible_over_Q": True,
        "total_degree": deg,
    }


def verify_symbolic_family() -> list[dict]:
    cases = [
        ((3, 4, 2), 2),
        ((3, 5, 2), 2),
        ((4, 4, 2), 2),
        ((3, 4, 3), 2),
        ((3, 4, 2, 1), 2),
        ((3, 3, 2), 2),
    ]
    out = []
    for blocks, p in cases:
        n, bid, vd, X, H = build_H_symbolic(blocks, p)
        assert H != 0
        inv_ok = check_invariance(n, vd, X, H)
        assert inv_ok, f"Invariance failed for {blocks}"
        ws = check_multidegree(n, vd, H)
        exp_w = expected_weight(blocks, p)
        assert ws == [exp_w], f"Weight mismatch for {blocks}: {ws} vs {exp_w}"
        out.append({
            "blocks": list(blocks),
            "p": p,
            "n": n,
            "n_terms": len(sp.Add.make_args(H)),
            "n_invariant": inv_ok,
            "weight": exp_w,
        })
    return out


def verify_p2_boundary_symbolic() -> bool:
    A = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f"a_{i+1}_{j+1}"))
    B = sp.Matrix(3, 2, lambda i, j: sp.Symbol(f"b_{i+1}_{j+1}"))
    AB = A * B
    M = sp.Matrix([
        [A[2, 0], A[2, 1], 0, 0],
        [A[0, 0], A[0, 1], AB[0, 0], AB[0, 1]],
        [A[1, 0], A[1, 1], AB[1, 0], AB[1, 1]],
        [A[2, 0], A[2, 1], AB[2, 0], AB[2, 1]],
    ])
    Q = sp.Matrix([
        [AB[2, 0], AB[2, 1]],
        [B[2, 0], B[2, 1]],
    ])
    diff = sp.expand(M.det() + A.det() * Q.det())
    assert diff == 0
    return True


def main() -> None:
    os.makedirs(ROOT / "verification", exist_ok=True)
    sym_family = verify_symbolic_family()
    b13 = verify_B13_identity()
    p2_bnd_sym = verify_p2_boundary_symbolic()
    bnd_int = verify_boundary_factorization_int(p_max=6)
    witnesses = verify_witness_unitriangular(p_max=8)
    chains_342 = verify_exhaustive_342_chains()
    hyp = {
        "strict_3_4_2_p2": verify_hyp_small_weights(3, 4, 2, 2, relaxed=False),
        "strict_4_5_3_p3": verify_hyp_small_weights(4, 5, 3, 3, relaxed=False),
        "strict_4_6_3_p3": verify_hyp_small_weights(4, 6, 3, 3, relaxed=False),
        "strict_5_6_4_p4": verify_hyp_small_weights(5, 6, 4, 4, relaxed=False),
        "relaxed_4_5_3_p3": verify_hyp_small_weights(4, 5, 3, 3, relaxed=True),
        "relaxed_4_6_3_p3": verify_hyp_small_weights(4, 6, 3, 3, relaxed=True),
        "relaxed_5_6_4_p4": verify_hyp_small_weights(5, 6, 4, 4, relaxed=True),
    }
    assert hyp["strict_3_4_2_p2"] == 1
    assert hyp["strict_4_5_3_p3"] == 0
    assert hyp["strict_4_6_3_p3"] == 0
    assert hyp["strict_5_6_4_p4"] == 0
    assert hyp["relaxed_4_5_3_p3"] == 1
    assert hyp["relaxed_4_6_3_p3"] == 0
    assert hyp["relaxed_5_6_4_p4"] == 0

    results = {
        "symbolic_family": sym_family,
        "b13_8_identity": b13,
        "p2_boundary_symbolic_exact": p2_bnd_sym,
        "boundary_factorization_int": bnd_int,
        "witness_unitriangular": witnesses,
        "exhaustive_342_chains": chains_342,
        "hyp_small_decomps": hyp,
    }
    out_path = ROOT / "verification" / "results.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print("verify_zero_float.py: ALL CHECKS PASSED.")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
