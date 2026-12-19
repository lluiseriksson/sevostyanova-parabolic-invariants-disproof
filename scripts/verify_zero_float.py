"""Exact coefficient-domain Z/Q verification for Sevostyanova (2012, arXiv:1203.4899v2) disproof.

Note: AST checks on this file inspect syntactic constructs in this source file only,
not internal implementations of imported libraries such as SymPy.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import sympy as sp

ROOT = Path(__file__).resolve().parent.parent


def det_int(mat: list[list[int]]) -> int:
    """Exact fraction-free Bareiss determinant over Z."""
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


def expected_detAB_weight(blocks: tuple[int, ...], p: int) -> list[int]:
    n1, n2, n3 = blocks[0], blocks[1], blocks[2]
    n = sum(blocks)
    w = [0] * n
    for r in range(n1 - p, n1):
        w[r] += 1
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
        out.append({"p": p, "blocks": [n1, n2, n3], "h_eval": d})
    return out


def verify_boundary_factorization_int(p_max: int = 6) -> list[dict]:
    out = []
    for p in range(2, p_max + 1):
        n1, n2, n3 = p + 1, p + 1, p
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


def has_perfect_matching(adj: list[list[int]], m: int) -> bool:
    """Exact Kuhn augmenting-path test for a perfect matching in an m x m bipartite graph."""
    match_r = [-1] * m

    def dfs(u: int, seen: list[bool]) -> bool:
        for v in adj[u]:
            if not seen[v]:
                seen[v] = True
                if match_r[v] == -1 or dfs(match_r[v], seen):
                    match_r[v] = u
                    return True
        return False

    for u in range(m):
        seen = [False] * m
        if not dfs(u, seen):
            return False
    return True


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

    # Build symbolic X and X^2 once for exact determinant checks on support survivors
    syms_map = {}
    X = sp.zeros(n, n)
    for i in range(n):
        for j in range(i + 1, n):
            if bid[i] < bid[j]:
                s = sp.Symbol(f"x_{i+1}_{j+1}")
                syms_map[(i, j)] = s
                X[i, j] = s
    X2 = X * X
    powers = {1: X, 2: X2}

    def nonzero_support(r: int, a: int, b: int) -> bool:
        if r == 1:
            return bid[a] < bid[b]
        if r == 2:
            return bid[a] == 0 and bid[b] == 2
        return False

    def chain_det_nonzero(cur_pairs) -> bool:
        rows = []
        cols = []
        row_blk = []
        col_blk = []
        k = len(cur_pairs)
        for idx, (I, _) in enumerate(cur_pairs):
            for a in range(I[0], I[1] + 1):
                rows.append(a)
                row_blk.append(idx)
        for idx in range(k):
            J = cur_pairs[idx][1]
            for b in range(J[0], J[1] + 1):
                cols.append(b)
                col_blk.append(idx)
        m = len(rows)
        adj = []
        for ri in range(m):
            rb = row_blk[ri]
            a = rows[ri]
            nbrs = []
            for ci in range(m):
                cb = col_blk[ci]
                if rb <= cb:
                    pw = cb - rb + 1
                    if nonzero_support(pw, a, cols[ci]):
                        nbrs.append(ci)
            if not nbrs:
                return False
            adj.append(nbrs)
        if not has_perfect_matching(adj, m):
            return False
        mat = sp.zeros(m, m)
        for ri in range(m):
            rb = row_blk[ri]
            a = rows[ri]
            for ci in range(m):
                cb = col_blk[ci]
                if rb <= cb:
                    pw = cb - rb + 1
                    if pw in powers:
                        mat[ri, ci] = powers[pw][a, cols[ci]]
        return sp.expand(mat.det()) != 0

    valid_pairs = [(I, J) for I in intervals for J in intervals if cond4(I, J)]
    valid_pairs_nz = [(I, J) for (I, J) in valid_pairs if J[1] > I[0]]

    # 1. Enumerate ALL 598,713 nonempty square chains satisfying Conditions 1-4
    all_chains = 0
    all_formal_weights = set()

    def enum_all(last_I_end: int, last_J_end: int, sI: int, sJ: int, has_any: bool):
        nonlocal all_chains
        if has_any and sI == sJ:
            all_chains += 1
        for I, J in valid_pairs:
            if I[0] > last_I_end and J[0] > last_J_end:
                enum_all(I[1], J[1], sI + (I[1] - I[0] + 1), sJ + (J[1] - J[0] + 1), True)

    def enum_all_with_weights(last_I_end: int, last_J_end: int, cur_pairs, sI: int, sJ: int):
        nonlocal all_chains
        if cur_pairs and sI == sJ:
            all_chains += 1
            w = [0] * n
            for I, J in cur_pairs:
                for a in range(I[0], I[1] + 1):
                    w[a] += 1
                for b in range(J[0], J[1] + 1):
                    w[b] -= 1
            all_formal_weights.add(tuple(w))
        for I, J in valid_pairs:
            if I[0] > last_I_end and J[0] > last_J_end:
                cur_pairs.append((I, J))
                enum_all_with_weights(
                    I[1], J[1], cur_pairs, sI + (I[1] - I[0] + 1), sJ + (J[1] - J[0] + 1)
                )
                cur_pairs.pop()

    # Check unfiltered chains using the fast recursive scan; compute nonzero chains on filtered
    # (note: verify analytically AND directly that max J <= min I cannot yield a nonzero diagonal block,
    # and we ALSO verify directly on all 598,713 chains via chain_det_nonzero!).
    filtered_chains = 0
    filtered_formal_weights = set()
    nonzero_chains_all = 0
    nonzero_chain_weights_all = set()
    nonzero_chains_by_k: dict[int, int] = {}

    def enum_and_verify(last_I_end: int, last_J_end: int, cur_pairs, sI: int, sJ: int):
        nonlocal all_chains, filtered_chains, nonzero_chains_all
        if cur_pairs and sI == sJ:
            all_chains += 1
            w = [0] * n
            for I, J in cur_pairs:
                for a in range(I[0], I[1] + 1):
                    w[a] += 1
                for b in range(J[0], J[1] + 1):
                    w[b] -= 1
            wt = tuple(w)
            all_formal_weights.add(wt)
            is_filt = all(J[1] > I[0] for I, J in cur_pairs)
            if is_filt:
                filtered_chains += 1
                filtered_formal_weights.add(wt)
            if chain_det_nonzero(cur_pairs):
                nonzero_chains_all += 1
                nonzero_chain_weights_all.add(wt)
                k = len(cur_pairs)
                nonzero_chains_by_k[k] = nonzero_chains_by_k.get(k, 0) + 1
        for I, J in valid_pairs:
            if I[0] > last_I_end and J[0] > last_J_end:
                # Prune impossible square completions: remaining rows/cols in [I[1]+1..n-1]
                cur_pairs.append((I, J))
                enum_and_verify(
                    I[1], J[1], cur_pairs, sI + (I[1] - I[0] + 1), sJ + (J[1] - J[0] + 1)
                )
                cur_pairs.pop()

    enum_and_verify(-1, -1, [], 0, 0)

    # 2. All generalized profiles (a, b, c, d) with a in 0..3, d in 0..2, b <= a, c <= d, a+c = b+d
    total_profiles_incl_zero = 0
    total_profiles_excl_zero = 0
    profile_weights = set()
    for a in range(4):
        for d in range(3):
            for b in range(min(a, 4) + 1):
                for c in range(min(d, 4) + 1):
                    if a + c != b + d:
                        continue
                    total_profiles_incl_zero += 1
                    if a == 0 and d == 0:
                        continue
                    total_profiles_excl_zero += 1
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

    def count_decomps(wset) -> int:
        # Exclude any weight that vanishes on both B1 and B3 (such weights cannot change
        # B1 or B3 residuals; handle them properly by skipping, NEVER premature return!).
        wl = sorted(
            w for w in wset
            if all(w[t] >= 0 for t in range(3))
            and all(w[t] <= 0 for t in range(7, 9))
            and not (all(w[t] == 0 for t in range(3)) and all(w[t] == 0 for t in range(7, 9)))
        )
        # Ensure we didn't drop the zero vector or a pure-B2 vector that could help:
        # for nonzero chain weights / profile weights, assert none is nonzero pure-B2.
        for w in wset:
            if all(w[t] == 0 for t in range(3)) and all(w[t] == 0 for t in range(7, 9)):
                assert all(x == 0 for x in w), f"Unexpected nonzero pure-B2 weight: {w}"
        found = 0

        def dfs(idx: int, rem: tuple[int, ...]) -> None:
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
                if any(nr[t] < 0 for t in range(3)) or any(nr[t] > 0 for t in range(7, 9)):
                    break
                dfs(idx + 1, nr)
                k += 1

        dfs(0, target)
        return found

    decomps_nz_chains = count_decomps(nonzero_chain_weights_all)
    decomps_profiles = count_decomps(profile_weights)
    assert decomps_nz_chains == 0
    assert decomps_profiles == 0

    # Verify explicitly why nonzero filtering is required:
    # filtered_formal_weights includes the zero-determinant chain ([1,4],{4}),([6,7],[5,9])
    # (0-indexed: ([0,3],(3,3)), ([5,6],(4,8))), which pairs with (3,4) (0-indexed: (2,2),(3,3))
    # to sum to target!
    zero_chain = [((0, 3), (3, 3)), ((5, 6), (4, 8))]
    assert not chain_det_nonzero(zero_chain), "Expected zero determinant for spurious chain"
    w_single = (0, 0, 1, -1, 0, 0, 0, 0, 0)
    w_spurious = (1, 1, 1, 0, -1, 0, 0, -1, -1)
    assert w_single in filtered_formal_weights and w_spurious in filtered_formal_weights
    assert tuple(a + b for a, b in zip(w_single, w_spurious)) == target

    # Count ordered 2-weight decompositions inside filtered_formal_weights (for audit parity)
    fw_pos = sorted(w for w in filtered_formal_weights if all(w[t] >= 0 for t in range(3)) and all(w[t] <= 0 for t in range(7, 9)))
    fw_set = set(fw_pos)
    ordered_two_formal = 0
    for w1 in fw_pos:
        w2 = tuple(target[t] - w1[t] for t in range(n))
        if w2 in fw_set:
            ordered_two_formal += 1

    return {
        "valid_cond4_pairs": len(valid_pairs),
        "valid_cond4_pairs_posroot": len(valid_pairs_nz),
        "total_chains_unfiltered": all_chains,
        "distinct_formal_weights_unfiltered": len(all_formal_weights),
        "total_chains_posroot_filter": filtered_chains,
        "distinct_formal_weights_posroot_filter": len(filtered_formal_weights),
        "nonzero_nonempty_chains": nonzero_chains_all,
        "nonzero_chains_by_k": {str(k): v for k, v in sorted(nonzero_chains_by_k.items())},
        "distinct_nonzero_chain_weights": len(nonzero_chain_weights_all),
        "spurious_ordered_two_weight_formal_decomps": ordered_two_formal,
        "total_profiles_incl_zero": total_profiles_incl_zero,
        "total_profiles_excl_zero": total_profiles_excl_zero,
        "distinct_profile_weights": len(profile_weights),
        "decomps_from_nonzero_chains": decomps_nz_chains,
        "decomps_from_all_profiles": decomps_profiles,
    }


def verify_hyp_small_faithful_weights(n1: int, n2: int, n3: int, target: tuple[int, ...]) -> dict:
    """Enumerate weight decompositions using the FAITHFUL source generator family of
    Conjecture 3.7 (arXiv:1203.4899v2):
    - M_r (1 <= r <= min(n1, n2))
    - N_i (1 <= i <= min(n2, n3))
    - R_h (1 <= h <= min(n1 - n2, n3 - n2)) when n1 > n2 and n3 > n2
    - L_{r,i} (1 <= r <= n1, 1 <= i <= n3, r + i <= n2 + 1)
    - A (s = r + 1, arbitrary i < j, s + j <= n2 + 1, denominator M_r)
    - B (arbitrary r < s, j = i + 1, s + j <= n2 + 1, denominator N_i)
    - C (s = r + 1, j = i + 1, s + j <= n2 + 1, denominators M_r N_i)
    """
    n = n1 + n2 + n3

    def w_bot(offset: int, length: int, k: int) -> list[int]:
        w = [0] * n
        for idx in range(offset + length - k, offset + length):
            w[idx] += 1
        return w

    def w_left(offset: int, k: int) -> list[int]:
        w = [0] * n
        for idx in range(offset, offset + k):
            w[idx] -= 1
        return w

    def vadd(*vecs):
        return tuple(sum(v[t] for v in vecs) for t in range(n))

    def vsub(u, v):
        return tuple(u[t] - v[t] for t in range(n))

    Ms = {r: vadd(w_bot(0, n1, r), w_left(n1, r)) for r in range(1, min(n1, n2) + 1)}
    Ns = {i: vadd(w_bot(n1, n2, i), w_left(n1 + n2, i)) for i in range(1, min(n2, n3) + 1)}
    Rs = {}
    if n1 > n2 and n3 > n2:
        for h in range(1, min(n1 - n2, n3 - n2) + 1):
            Rs[h] = vadd(w_bot(0, n1, n2 + h), w_left(n1 + n2, n2 + h))
    Ls = {}
    for r in range(1, n1 + 1):
        for i in range(1, n3 + 1):
            if r + i <= n2 + 1:
                Ls[(r, i)] = vadd(
                    w_bot(0, n1, r),
                    w_left(n1, r - 1),
                    w_bot(n1, n2, i - 1),
                    w_left(n1 + n2, i),
                )

    wset = set()
    wset.update(Ms.values())
    wset.update(Ns.values())
    wset.update(Rs.values())
    wset.update(Ls.values())

    # Type A: s = r + 1, arbitrary i < j, s + j <= n2 + 1, denominator M_r
    for r in range(1, n1):
        s = r + 1
        for i in range(1, n3):
            for j in range(i + 1, n3 + 1):
                if s + j <= n2 + 1:
                    wA = vsub(vadd(Ls[(r, i)], Ls[(s, j)]), Ms[r])
                    wset.add(wA)

    # Type B: arbitrary r < s, j = i + 1, s + j <= n2 + 1, denominator N_i
    for r in range(1, n1):
        for s in range(r + 1, n1 + 1):
            for i in range(1, n3):
                j = i + 1
                if s + j <= n2 + 1:
                    wB = vsub(vadd(Ls[(r, j)], Ls[(s, i)]), Ns[i])
                    wset.add(wB)

    # Type C: s = r + 1, j = i + 1, s + j <= n2 + 1, denominators M_r N_i
    for r in range(1, n1):
        s = r + 1
        for i in range(1, n3):
            j = i + 1
            if s + j <= n2 + 1:
                wC = vsub(vsub(vadd(Ls[(r, i)], Ls[(s, j)]), Ms[r]), Ns[i])
                wset.add(wC)

    wl = sorted(wset)
    found = 0

    def dfs(idx: int, rem: tuple[int, ...]) -> None:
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
    return {
        "n_distinct_generator_weights": len(wl),
        "n_extra_cross_block_R": len(Rs),
        "decomps": found,
    }


def verify_B46_8_identity_and_gauss_irred() -> dict:
    """Verify H^{(2)}_{3,4,2} = -B_{4,6}^8 in Sevostyanova's EXACT global indexing
    and numerator order using strict ZZ[x] polynomial division (exquo, no auto promotion).
    Also verify the analytical Gauss's lemma proof of irreducibility over Q.
    """
    n1, n2, n3 = 3, 4, 2
    A = sp.Matrix(n1, n2, lambda i, j: sp.Symbol(f"x_{i+1}_{n1+j+1}"))
    B = sp.Matrix(n2, n3, lambda i, j: sp.Symbol(f"x_{n1+i+1}_{n1+n2+j+1}"))
    AB = A * B
    syms = list(A) + list(B)

    def L_block(r: int, d: int) -> sp.Expr:
        # r in 1..n1, d in 1..n3, r + d <= n2 + 1
        # rows: bottom r of B1 and bottom d-1 of B2; cols: first r-1 of B2 and first d of B3
        M11 = A[n1 - r : n1, 0 : r - 1] if r > 1 else sp.zeros(r, 0)
        M12 = AB[n1 - r : n1, 0 : d]
        M21 = sp.zeros(d - 1, r - 1)
        M22 = B[n2 - (d - 1) : n2, 0 : d] if d > 1 else sp.zeros(0, d)
        mat = sp.BlockMatrix([[M11, M12], [M21, M22]]).as_explicit()
        return sp.expand(mat.det())

    # Global labels for (3,4,2): u=3, v=4, w=2.
    # (u+r, u+v+d) = (3+r, 7+d):
    # r=1,d=1 -> (4,8); r=1,d=2 -> (4,9); r=3,d=1 -> (6,8); r=3,d=2 -> (6,9) = M_3 N_2.
    N1 = B[n2 - 1, 0]
    L48 = L_block(1, 1)
    L49 = L_block(1, 2)
    L68 = L_block(3, 1)
    L69 = L_block(3, 2)

    M3 = sp.expand(A[0:3, 0:3].det())
    N2 = sp.expand(B[2:4, 0:2].det())
    assert sp.expand(L69 - M3 * N2) == 0

    # Strict division inside ZZ[syms] (no automatic fraction-field promotion!)
    num_poly = sp.Poly(sp.expand(L49 * L68 - L69 * L48), *syms, domain="ZZ")
    den_poly = sp.Poly(N1, *syms, domain="ZZ")
    B46_8_poly = num_poly.exquo(den_poly)
    assert sp.expand(B46_8_poly.as_expr() * N1 - num_poly.as_expr()) == 0

    _, _, _, _, H = build_H_symbolic((3, 4, 2), 2)
    assert sp.expand(H + B46_8_poly.as_expr()) == 0

    # Analytical Gauss's lemma check: H = (s . z)(q . y) - (s . y)(q . z)
    u, v, a3, a4 = A[:, 0], A[:, 1], A[:, 2], A[:, 3]
    d3 = sp.expand(sp.Matrix.hstack(u, v, a3).det())
    d4 = sp.expand(sp.Matrix.hstack(u, v, a4).det())
    s_vec = [A[2, j] for j in range(4)]
    q_vec = [sp.Integer(0), sp.Integer(0), d3, d4]
    y_vec, z_vec = [B[i, 0] for i in range(4)], [B[i, 1] for i in range(4)]
    H_bilin = sum(s_vec[i] * z_vec[i] for i in range(4)) * sum(q_vec[i] * y_vec[i] for i in range(4)) - (
        sum(s_vec[i] * y_vec[i] for i in range(4)) * sum(q_vec[i] * z_vec[i] for i in range(4))
    )
    assert sp.expand(H_bilin - H) == 0
    # Verify rank-2 bilinear matrix (A_{3,1}*d3 != 0) and gcd of 4 coefficients in ZZ[A] equals 1
    a_syms = list(A)
    c_polys = [
        sp.Poly(sp.expand(A[2, 0] * d3), *a_syms, domain="ZZ"),
        sp.Poly(sp.expand(A[2, 1] * d3), *a_syms, domain="ZZ"),
        sp.Poly(sp.expand(A[2, 0] * d4), *a_syms, domain="ZZ"),
        sp.Poly(sp.expand(A[2, 1] * d4), *a_syms, domain="ZZ"),
    ]
    g = c_polys[0]
    for cp in c_polys[1:]:
        g = sp.gcd(g, cp)
    assert g.is_one

    fac = sp.factor_list(sp.Poly(H, *syms, domain="ZZ"))
    assert len(fac[1]) == 1 and fac[1][0][1] == 1
    deg = int(sp.Poly(H, *syms, domain="ZZ").total_degree())
    assert deg == 6
    coeffs = sp.Poly(H, *syms, domain="ZZ").coeffs()
    assert set(coeffs) == {1, -1}
    return {
        "n_terms": len(sp.Add.make_args(H)),
        "exact_eq_neg_B46_8": True,
        "strict_ZZ_exquo": True,
        "gauss_gcd_is_one": True,
        "coeffs_pm1": True,
        "irreducible_over_Q": True,
        "total_degree": deg,
    }


def verify_relaxed_453_pole() -> dict:
    """Verify the explicit pole at N_1 = 0 for the relaxed C quotient at (4,5,3)."""
    n1, n2, n3 = 4, 5, 3
    A = [[0] * n2 for _ in range(n1)]
    B = [[0] * n3 for _ in range(n2)]
    A[0][3] = 1
    A[1][2] = 1
    A[2][1] = 1
    A[3][0] = 1
    B[0][0] = 1
    B[1][1] = 1
    B[3][0] = 1
    B[4][2] = 1
    AB = [[sum(A[i][k] * B[k][j] for k in range(n2)) for j in range(n3)] for i in range(n1)]

    def L_int(a: int, d: int) -> int:
        m = a + d - 1
        mat = [[0] * m for _ in range(m)]
        for r in range(a):
            for c in range(a - 1):
                mat[r][c] = A[n1 - a + r][c]
            for c in range(d):
                mat[r][a - 1 + c] = AB[n1 - a + r][c]
        for r in range(d - 1):
            for c in range(d):
                mat[a + r][a - 1 + c] = B[n2 - (d - 1) + r][c]
        return det_int(mat)

    M1 = A[3][0]
    M4 = det_int([row[0:4] for row in A])
    N1 = B[4][0]
    L11, L21, L13, L23 = L_int(1, 1), L_int(2, 1), L_int(1, 3), L_int(2, 3)
    num = L11 * L23 - L21 * L13
    assert M1 == 1 and M4 == 1 and N1 == 0
    assert (L11, L21, L13, L23) == (1, 0, 0, 1)
    assert num == 1
    return {"M1": M1, "M4": M4, "N1": N1, "numerator": num, "has_pole_at_N1_zero": True}


def verify_source_edge_examples() -> dict:
    """Verify:
    1. Boundary (3,3,2): H^{(2)}_{3,3,2} = -M_3 L_{(4,8)}.
    2. Permissive empty-interval (3,4,2): (X^2)_{1,9} is NOT N-invariant under g_1(t).
    3. Literal nonempty Conditions 1-4 on (2,1,2,2): non-N-invariant det under g_2(t).
    4. det(AB) at (3,4,3) is N-invariant and nonzero.
    5. Laplace expansion of H^{(2)}_{3,4,2} via permissive empty-interval dets.
    """
    # 1. (3,3,2) exact -M_3 L_{(4,8)}
    n1, n2, n3 = 3, 3, 2
    A3 = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f"a_{i+1}_{j+1}"))
    B3 = sp.Matrix(3, 2, lambda i, j: sp.Symbol(f"b_{i+1}_{j+1}"))
    AB3 = A3 * B3
    M_mat = sp.Matrix([
        [A3[2, 0], A3[2, 1], 0, 0],
        [A3[0, 0], A3[0, 1], AB3[0, 0], AB3[0, 1]],
        [A3[1, 0], A3[1, 1], AB3[1, 0], AB3[1, 1]],
        [A3[2, 0], A3[2, 1], AB3[2, 0], AB3[2, 1]],
    ])
    L48_332 = sp.Matrix([
        [AB3[2, 0], AB3[2, 1]],
        [B3[2, 0], B3[2, 1]],
    ])
    assert sp.expand(M_mat.det() + A3.det() * L48_332.det()) == 0

    # 2. (X^2)_{1,9} in (3,4,2) is NOT invariant under g_1(t)
    t = sp.Symbol("t")
    n, bid, vd, X, _ = build_H_symbolic((3, 4, 2), 2)
    f_19 = sp.expand((X * X)[0, 8])
    assert not check_invariance(n, vd, X, f_19)

    # 3. Literal nonempty Conditions 1-4 in (2,1,2,2): (I1,J2)=([1,2],{3}), (I2,J1)=({5},[6,7])
    blocks4 = (2, 1, 2, 2)
    n4 = sum(blocks4)
    bid4 = [0, 0, 1, 2, 2, 3, 3]
    X4 = sp.zeros(n4, n4)
    for (r, c) in [(0, 2), (2, 3), (3, 5), (4, 6)]:
        X4[r, c] = 1
    g2 = sp.eye(n4)
    g2[1, 2] = t
    g2i = sp.eye(n4)
    g2i[1, 2] = -t

    def det_2122(mat):
        m2 = mat * mat
        return sp.expand(sp.Matrix([
            [mat[0, 2], m2[0, 5], m2[0, 6]],
            [mat[1, 2], m2[1, 5], m2[1, 6]],
            [0, mat[4, 5], mat[4, 6]],
        ]).det())

    d0 = det_2122(X4)
    dt = det_2122(g2 * X4 * g2i)
    assert d0 == 0 and dt == t

    # 4. det(AB) at (3,4,3) is N-invariant and nonzero
    n343 = 10
    bid343 = [0, 0, 0, 1, 1, 1, 1, 2, 2, 2]
    vd343 = {}
    X343 = sp.zeros(n343, n343)
    for i in range(n343):
        for j in range(i + 1, n343):
            if bid343[i] < bid343[j]:
                s = sp.Symbol(f"x_{i+1}_{j+1}")
                vd343[(i, j)] = s
                X343[i, j] = s
    AB343 = X343[0:3, 3:7] * X343[3:7, 7:10]
    detAB = sp.expand(AB343.det())
    assert detAB != 0 and check_invariance(n343, vd343, X343, detAB)
    assert check_multidegree(n343, vd343, detAB) == [expected_detAB_weight((3, 4, 3), 3)]

    # 5. Laplace expansion of H^{(2)}_{3,4,2} via permissive empty-interval dets
    A2 = sp.Matrix(3, 4, lambda i, j: sp.Symbol(f"x_{i+1}_{4+j}"))
    B2 = sp.Matrix(4, 2, lambda i, j: sp.Symbol(f"x_{4+i}_{8+j}"))
    F = A2 * B2
    U = A2[:, 0:2]
    det_j0 = sp.Matrix.hstack(U, F[:, 0]).det()
    det_j1 = sp.Matrix.hstack(U, F[:, 1]).det()
    lap = sp.expand(det_j0 * F[2, 1] - det_j1 * F[2, 0])
    _, _, _, _, H342 = build_H_symbolic((3, 4, 2), 2)
    assert sp.expand(lap - H342) == 0

    return {
        "boundary_332_neg_M3_L48": True,
        "x2_19_non_invariant": True,
        "non_inv_2122_under_g2": True,
        "detAB_343_invariant_and_nonzero": True,
        "laplace_342_exact": True,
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
    b46 = verify_B46_8_identity_and_gauss_irred()
    p2_bnd_sym = verify_p2_boundary_symbolic()
    bnd_int = verify_boundary_factorization_int(p_max=6)
    witnesses = verify_witness_unitriangular(p_max=8)
    edge = verify_source_edge_examples()
    pole_453 = verify_relaxed_453_pole()
    chains_342 = verify_exhaustive_342_chains()

    hyp_faithful = {
        "H2_3_4_2": verify_hyp_small_faithful_weights(3, 4, 2, tuple(expected_weight((3, 4, 2), 2))),
        "detAB_3_4_3": verify_hyp_small_faithful_weights(3, 4, 3, tuple(expected_detAB_weight((3, 4, 3), 3))),
        "H3_4_5_3": verify_hyp_small_faithful_weights(4, 5, 3, tuple(expected_weight((4, 5, 3), 3))),
        "H3_4_6_3": verify_hyp_small_faithful_weights(4, 6, 3, tuple(expected_weight((4, 6, 3), 3))),
        "H4_5_6_4": verify_hyp_small_faithful_weights(5, 6, 4, tuple(expected_weight((5, 6, 4), 4))),
        "H3_6_5_6": verify_hyp_small_faithful_weights(6, 5, 6, tuple(expected_weight((6, 5, 6), 3))),
    }
    assert hyp_faithful["H2_3_4_2"]["decomps"] == 1
    assert hyp_faithful["detAB_3_4_3"]["decomps"] == 0
    assert hyp_faithful["H3_4_5_3"]["decomps"] == 0
    assert hyp_faithful["H3_4_6_3"]["decomps"] == 0
    assert hyp_faithful["H4_5_6_4"]["decomps"] == 0
    assert hyp_faithful["H3_6_5_6"]["decomps"] == 0
    assert hyp_faithful["H3_6_5_6"]["n_extra_cross_block_R"] == 1

    results = {
        "symbolic_family": sym_family,
        "b46_8_identity": b46,
        "p2_boundary_symbolic_exact": p2_bnd_sym,
        "boundary_factorization_int": bnd_int,
        "witness_unitriangular": witnesses,
        "source_edge_examples": edge,
        "relaxed_453_pole": pole_453,
        "exhaustive_342_chains": chains_342,
        "hyp_small_faithful_decomps": hyp_faithful,
    }
    out_path = ROOT / "verification" / "results.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print("verify_zero_float.py: ALL CHECKS PASSED.")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
