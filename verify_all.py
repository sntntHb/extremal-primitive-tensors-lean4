#!/usr/bin/env python3
"""
Independent stdlib-only verifier for Question 4.1 of Yuan, He, and You (arXiv:1408.3457):
Complete characterization of nonnegative primitive tensors with maximal primitive degree (n-1)^2 + 1.
"""

import itertools
import os
import re
import sys


def wielandt_next(S, n):
    """One step of the reversed digraph of M_1 on 0-indexed {0, ..., n-1}:
    0 -> 1 -> ... -> n-1 -> {0, 1}.
    """
    res = set()
    for v in S:
        if v + 1 < n:
            res.add(v + 1)
        else:
            res.add(0)
            res.add(1)
    return frozenset(res)


def maximal_allowed(I, n):
    """Allowed row indices u for a subset I = {i_2, ..., i_m} with |I| >= 2."""
    res = set(wielandt_next(I, n))
    if n >= 3 and 0 in I:
        res.add(2)
    return frozenset(res)


def compute_gamma_from_operator(F_func, n):
    full = frozenset(range(n))
    gammas = []
    for j in range(n):
        s = frozenset([j])
        seen = set()
        g = None
        for step in range(1, (n - 1) ** 2 + 5):
            s = F_func(s)
            if s == full:
                g = step
                break
            if s in seen or not s:
                break
            seen.add(s)
        if g is None:
            return None, None
        gammas.append(g)
    return max(gammas), gammas


def verify_exact_shao_majorization(A_entries, m, n, max_steps):
    """Directly compute M(A^k) using exact integer arithmetic via equation (2.2) / Shao product:
    (M(A^{k+1}))_{u, j} = sum_{i_2, ..., i_m} A_{u, i_2, ..., i_m} * prod_{r=2}^m (M(A^k))_{i_r, j}.
    """
    # M_curr[u][j] = (M(A^1))_{u, j} = A_{u, j, ..., j}
    M_curr = [[A_entries.get((u,) + (j,) * (m - 1), 0) for j in range(n)] for u in range(n)]
    gamma_j = [None] * n
    for step in range(1, max_steps + 1):
        for j in range(n):
            if gamma_j[j] is None and all(M_curr[u][j] > 0 for u in range(n)):
                gamma_j[j] = step
        if all(g is not None for g in gamma_j):
            return max(gamma_j), gamma_j
        M_next = [[0] * n for _ in range(n)]
        for idx, val in A_entries.items():
            if val == 0:
                continue
            u = idx[0]
            tail = idx[1:]
            for j in range(n):
                prod = val
                for v in tail:
                    prod *= M_curr[v][j]
                    if prod == 0:
                        break
                M_next[u][j] += prod
        M_curr = M_next
    return None, gamma_j


def test_1_exhaustive_n2_n3():
    # n = 2: all 2^4 = 16 matrices, all monotone operators (only 1 subset of size 2: {0,1})
    n = 2
    ext_n2 = 0
    for m0 in range(1, 4):
        for m1 in range(1, 4):
            M = (m0, m1)
            base = m0 | m1
            for f3 in range(4):
                if (f3 & base) != base:
                    continue
                F = [0, m0, m1, f3]
                ok = True
                gs = []
                for j in range(2):
                    s = 1 << j
                    g = None
                    for step in range(1, 6):
                        s = F[s]
                        if s == 3:
                            g = step
                            break
                    if g is None:
                        ok = False
                        break
                    gs.append(g)
                if ok and max(gs) == 2:
                    ext_n2 += 1
                    assert M in ((2, 3), (3, 1)), f"Unexpected n=2 M={M}"
    assert ext_n2 == 2, f"Expected 2 extremal operators for n=2, got {ext_n2}"

    # n = 3: exhaustive over all monotone operators on 2^[3]
    ext_n3 = []
    for m0 in range(1, 8):
        if m0 == 1:
            continue
        for m1 in range(1, 8):
            if m1 == 2:
                continue
            for m2 in range(1, 8):
                if m2 == 4:
                    continue
                b3, b5, b6 = m0 | m1, m0 | m2, m1 | m2
                for f3 in range(8):
                    if (f3 & b3) != b3:
                        continue
                    for f5 in range(8):
                        if (f5 & b5) != b5:
                            continue
                        for f6 in range(8):
                            if (f6 & b6) != b6:
                                continue
                            F = [0, m0, m1, f3, m2, f5, f6, f3 | f5 | f6]
                            ok = True
                            gs = []
                            for j in range(3):
                                s = 1 << j
                                seen = set()
                                g = None
                                for step in range(1, 8):
                                    s = F[s]
                                    if s == 7:
                                        g = step
                                        break
                                    if s in seen:
                                        break
                                    seen.add(s)
                                if g is None:
                                    ok = False
                                    break
                                gs.append(g)
                            if ok and max(gs) >= 5:
                                assert max(gs) == 5
                                ext_n3.append(((m0, m1, m2), (f3, f5, f6)))
    # 3! = 6 permutations of M_1, each with 2 choices for the unvisited pair -> 12 total
    assert len(ext_n3) == 12, f"Expected 12 extremal operators for n=3, got {len(ext_n3)}"
    print("[PASS] Test 1: Exhaustive verification for n=2 (2 operators) and n=3 (12 operators).")


def test_2_boolean_interval_and_minimality():
    for n in range(2, 8):
        target = (n - 1) ** 2 + 1
        g0, gs0 = compute_gamma_from_operator(lambda S, n=n: wielandt_next(S, n), n)
        assert g0 == target, f"n={n}: A_0 gave {g0}"

        gmax, gsmax = compute_gamma_from_operator(
            lambda S, n=n: wielandt_next(S, n) if len(S) <= 1 else maximal_allowed(S, n), n
        )
        assert gmax == target and gsmax == gs0, f"n={n}: A_max gave {gmax}"

        # Every single forbidden (u, I) with |I| >= 2 strictly drops gamma below (n-1)^2 + 1
        forbidden_count = 0
        for mask in range(1, 1 << n):
            if bin(mask).count("1") < 2:
                continue
            I = frozenset(i for i in range(n) if (mask >> i) & 1)
            allowed = maximal_allowed(I, n)
            for u in range(n):
                if u in allowed:
                    continue
                forbidden_count += 1
                gp, _ = compute_gamma_from_operator(
                    lambda S, n=n, I=I, u=u: wielandt_next(S, n) | ({u} if I.issubset(S) else set()), n
                )
                assert gp is not None and gp < target, f"n={n}: forbidden ({u}, {sorted(I)}) gave {gp}"
        print(f"[PASS] Test 2 (n={n}): gamma(A_0)=gamma(A_max)={target}, all {forbidden_count} forbidden pairs strictly drop gamma.")


def test_3_exact_shao_tensor_powers():
    # Direct integer tensor-power verification for m=3, n=3 and m=3, n=4
    for n in (3, 4):
        m = 3
        target = (n - 1) ** 2 + 1
        # Build A_max explicitly as an order-3 dimension-n tensor with integer entries
        A_max = {}
        for u in range(n):
            for i2 in range(n):
                for i3 in range(n):
                    if i2 == i3:
                        if (i2 + 1 < n and u == i2 + 1) or (i2 + 1 == n and u in (0, 1)):
                            A_max[(u, i2, i3)] = 1
                    else:
                        if u in maximal_allowed(frozenset([i2, i3]), n):
                            A_max[(u, i2, i3)] = 1
        g, gs = verify_exact_shao_majorization(A_max, m, n, target + 2)
        assert g == target, f"Exact Shao power failed for A_max (m=3, n={n}): got {g}"

        # Add one forbidden entry: u = 0, (i2, i3) = (0, 1) (not in maximal_allowed({0,1}) = {1, 2})
        A_bad = dict(A_max)
        A_bad[(0, 0, 1)] = 1
        g_bad, _ = verify_exact_shao_majorization(A_bad, m, n, target + 2)
        assert g_bad is not None and g_bad < target, f"Expected strict drop for A_bad (n={n}), got {g_bad}"
        print(f"[PASS] Test 3 (m=3, n={n}): Exact Shao majorization power confirms gamma(A_max)={g} and gamma(A_bad)={g_bad} < {target}.")


def test_4_lean_hygiene():
    here = os.path.dirname(os.path.abspath(__file__))
    lean_path = os.path.join(here, "Solution.lean")
    assert os.path.exists(lean_path), "Solution.lean not found"
    text = open(lean_path, encoding="utf-8").read()
    banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ry" + "Ax",
        "#ev" + "al",
        "mac" + "ro_rules",
        "el" + "ab ",
        "axi" + "om ",
        "imp" + "ort ",
    ]
    for tok in banned:
        assert tok not in text, f"Banned token {tok!r} found in Solution.lean!"
    assert "question_4_1_characterization" in text
    assert "boolean_interval_characterization" in text
    assert "primDegree_le_wielandt" in text
    print("[PASS] Test 4: Solution.lean hygiene check passed (zero banned tokens, zero imports).")


if __name__ == "__main__":
    test_1_exhaustive_n2_n3()
    test_2_boolean_interval_and_minimality()
    test_3_exact_shao_tensor_powers()
    test_4_lean_hygiene()
    print("ALL VERIFICATION TESTS PASSED.")
