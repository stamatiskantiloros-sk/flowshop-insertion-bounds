#!/usr/bin/env python3
"""Standalone exact-arithmetic verifier for flow-shop insertion-search bounds.

Zero external dependencies (Python 3.10+ standard library only). Uses exact
integer and fractions.Fraction arithmetic throughout, verifying all theorems,
layer-cake identities, parametric families, edge cases, escape barriers,
n-move cap witnesses, reverse-dominance refutations, and general n <= 3
exactness checks independently of the repository source code.
"""
from __future__ import annotations

import json
import random
from collections import deque
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
from typing import Iterable, Sequence, Union

if not __debug__:
    raise RuntimeError("Run without -O so all assertion checks remain active.")

Number = Union[int, Fraction]
Order = tuple[int, ...]
Pair = tuple[Number, Number]


# ---------------------------------------------------------------------------
# Core independent model (exact arithmetic: int or Fraction)
# ---------------------------------------------------------------------------

def score_exact(order: Sequence[int], times: dict[int, Pair]) -> tuple[int | Fraction, int | Fraction]:
    """Return (makespan M, total machine-2 completion time F) by direct recurrence."""
    A = 0
    C = 0
    F = 0
    for j in order:
        a, b = times[j]
        A = A + a
        C = (A if A >= C else C) + b
        F = F + C
    return C, F


def score_idle_form(order: Sequence[int], times: dict[int, Pair]) -> tuple[int | Fraction, int | Fraction]:
    """Independent recomputation via accumulated idle time I_k = max_{h<=k}(A_h - B_{h-1})."""
    A = 0
    B_prev = 0
    idle = 0
    F = 0
    for j in order:
        a, b = times[j]
        A = A + a
        diff = A - B_prev
        if diff > idle:
            idle = diff
        B_prev = B_prev + b
        F = F + B_prev + idle
    return B_prev + idle, F


def johnson_order(times: dict[int, Pair]) -> Order:
    """Johnson's rule: {a <= b} ascending a, then {a > b} descending b, label ties."""
    def key(j: int):
        a, b = times[j]
        return (0, a, j) if a <= b else (1, -b, j)
    return tuple(sorted(times, key=key))


def insertion_neighbors(order: Order) -> list[Order]:
    """All (n-1)^2 distinct single-insertion neighbors in (leftmost source, leftmost dest) order."""
    n = len(order)
    out: list[Order] = []
    seen: set[Order] = set()
    for i in range(n):
        job = order[i]
        rest = order[:i] + order[i + 1:]
        for j in range(n):
            if j == i or j == i - 1:
                continue
            q = rest[:j] + (job,) + rest[j:]
            assert q != order and q not in seen
            seen.add(q)
            out.append(q)
    assert len(out) == (n - 1) ** 2
    return out


def insertion_descent(
    start: Order,
    times: dict[int, Pair],
    cap: int | None = None,
) -> list[Order]:
    """Greedy best-improvement makespan-preserving insertion descent.

    cap=None runs to convergence (local minimum); cap=n matches the n-move-capped budget.
    """
    cur = start
    M, F = score_exact(cur, times)
    path = [cur]
    steps = 0
    while cap is None or steps < cap:
        best_q = cur
        best_F = F
        for q in insertion_neighbors(cur):
            mq, fq = score_exact(q, times)
            if mq == M and fq < best_F:
                best_q, best_F = q, fq
        if best_q == cur:
            break
        cur, F = best_q, best_F
        path.append(cur)
        steps += 1
    return path


def is_local_min(order: Order, times: dict[int, Pair]) -> tuple[bool, bool]:
    """Return (is_weak_local_min, is_strict_local_min) under feasible single insertion."""
    M, F = score_exact(order, times)
    weak = True
    strict = True
    for q in insertion_neighbors(order):
        mq, fq = score_exact(q, times)
        if mq == M:
            if fq < F:
                return False, False
            if fq == F:
                strict = False
    return weak, strict


def exact_optimum_dp(times: dict[int, Pair]) -> tuple[int | Fraction, int | Fraction]:
    """Independent subset Pareto-frontier DP for lexicographic (M*, F*)."""
    jobs = sorted(times)
    frontiers: dict[frozenset[int], list[tuple[int | Fraction, int | Fraction]]] = {
        frozenset(): [(0, 0)]
    }
    for sz in range(1, len(jobs) + 1):
        for comb in combinations(jobs, sz):
            S = frozenset(comb)
            release = sum((times[j][0] for j in comb), 0)
            cands = []
            for last in comb:
                bl = times[last][1]
                for fin, tot in frontiers[S - {last}]:
                    done = (release if release >= fin else fin) + bl
                    cands.append((done, tot + done))
            cands.sort()
            fr = []
            for pt in cands:
                if not fr or pt[1] < fr[-1][1]:
                    fr.append(pt)
            frontiers[S] = fr
    return frontiers[frozenset(jobs)][0]


def exact_optimum_enum(times: dict[int, Pair]) -> tuple[int | Fraction, int | Fraction, list[Order]]:
    """Exhaustive enumeration over all n! permutations (for small n)."""
    jobs = sorted(times)
    best_M = None
    best_F = None
    opts: list[Order] = []
    for p in permutations(jobs):
        m, f = score_exact(p, times)
        assert (m, f) == score_idle_form(p, times)
        if best_M is None or m < best_M or (m == best_M and f < best_F):
            best_M, best_F = m, f
            opts = [p]
        elif m == best_M and f == best_F:
            opts.append(p)
    assert best_M is not None and best_F is not None
    return best_M, best_F, opts


def exact_escape_rise(start: Order, times: dict[int, Pair]) -> tuple[int | Fraction, list[Order]]:
    """Exact minimax temporary cost increase over ALL feasible insertion paths to ANY optimum."""
    M, F0 = score_exact(start, times)
    feas = {
        p: score_exact(p, times)[1]
        for p in permutations(sorted(times))
        if score_exact(p, times)[0] == M
    }
    F_opt = min(feas.values())
    thresholds = sorted({v for v in feas.values() if v >= F0})
    for cap in thresholds:
        q: deque[list[Order]] = deque([[start]])
        seen = {start}
        while q:
            path = q.popleft()
            if feas[path[-1]] == F_opt:
                return cap - F0, path
            for nb in insertion_neighbors(path[-1]):
                if nb in feas and nb not in seen and feas[nb] <= cap:
                    seen.add(nb)
                    q.append(path + [nb])
    raise AssertionError("Optimum unreachable in feasible insertion graph")


# ---------------------------------------------------------------------------
# Exact piecewise-constant layer-cake integration (for int or Fraction)
# ---------------------------------------------------------------------------

def integrate_step(
    values: Sequence[int | Fraction],
    lo: int | Fraction,
    hi: int | Fraction | None,
    fn,
) -> Fraction:
    """Exactly integrate fn(r(u)) du over (lo, hi), where r(u) = #{v in values : v >= u}.

    If hi is None, integrates to +infinity (i.e. max(values), since r(u)=0 above max).
    """
    pts = [Fraction(v) for v in values]
    lo_f = Fraction(lo)
    hi_f = max(pts) if hi is None else Fraction(hi)
    if hi_f <= lo_f:
        return Fraction(0)
    breaks = sorted({lo_f, hi_f} | {v for v in pts if lo_f < v < hi_f})
    total = Fraction(0)
    for x, y in zip(breaks, breaks[1:]):
        mid = (x + y) / 2
        r = sum(1 for v in pts if v >= mid)
        total += Fraction(fn(r)) * (y - x)
    return total


# ---------------------------------------------------------------------------
# Fast exact O(n^2) weighted descent for large-n FMD / RMD families
# ---------------------------------------------------------------------------

def fast_dominant_descent(
    start: Order,
    weights: dict[int, int],
    elig: set[int],
    endpoint: str,  # "last" (FMD) or "first" (RMD)
    cap: int | None = None,
) -> list[Order]:
    """Exact O(n^2)-per-step greedy best-insertion matching insertion_descent tie rules."""
    n = len(start)
    cur = list(start)
    path: list[Order] = [tuple(cur)]
    steps = 0
    while cap is None or steps < cap:
        ps = [0] * (n + 1)
        for k in range(n):
            ps[k + 1] = ps[k] + weights[cur[k]]
        best_gain = 0
        best_ij = None
        for i in range(n):
            wi = weights[cur[i]]
            for j in range(n):
                if j == i or j == i - 1:
                    continue
                if endpoint == "last":
                    end_job = cur[i] if j == n - 1 else (cur[n - 2] if i == n - 1 else cur[n - 1])
                else:
                    end_job = cur[i] if j == 0 else (cur[1] if i == 0 else cur[0])
                if end_job not in elig:
                    continue
                gain = (j - i) * wi - (ps[j + 1] - ps[i + 1]) if j > i else (ps[i] - ps[j]) - (i - j) * wi
                if gain > best_gain:
                    best_gain = gain
                    best_ij = (i, j)
        if best_ij is None:
            break
        i, j = best_ij
        job = cur.pop(i)
        cur.insert(j, job)
        path.append(tuple(cur))
        steps += 1
    return path


def fmd_exact_opt(times: dict[int, Pair]) -> tuple[int | Fraction, int | Fraction, Order]:
    """Theorem 10 (Gupta, Neppalli & Werner 2001) exact optimizer for min a >= max b."""
    bmin = min(b for _, b in times.values())
    elig = [j for j, (_, b) in times.items() if b == bmin]
    last = max(elig, key=lambda j: times[j][0])
    pref = sorted([j for j in times if j != last], key=lambda j: (times[j][0], j))
    opt = tuple(pref + [last])
    m, f = score_exact(opt, times)
    return m, f, opt


def rmd_exact_opt(times: dict[int, Pair]) -> tuple[int | Fraction, int | Fraction, Order]:
    """Theorem 3 (T'Kindt, Gupta & Billaut ORP3 2001) exact optimizer for min b >= max a."""
    amin = min(a for a, _ in times.values())
    elig1 = [j for j, (a, _) in times.items() if a == amin]
    first = min(elig1, key=lambda j: times[j][1])
    suf = sorted([j for j in times if j != first], key=lambda j: (times[j][1], j))
    opt = tuple([first] + suf)
    m, f = score_exact(opt, times)
    return m, f, opt


# ---------------------------------------------------------------------------
# Verification suites
# ---------------------------------------------------------------------------

def verify_fmd_layer_cake_and_characterization() -> dict:
    """Verify Theorem 1 exact 5-term identity, Lemma 1 characterization (all ties/degeneracies),
    strict inequality, and sharpness across n=1..12 (integers and rationals)."""
    rng = random.Random(202601)
    checked_local_minima = 0
    checked_non_minima = 0
    max_ratio = Fraction(1, 1)

    # 1. Explicit edge-case battery: n=1, n=2, min a == max b, |E|=1, |E|=n, repeated a's,
    #    weak local min (Delta_ins = 0), strict local min with A = B and non-unique global opt.
    edge_cases: list[tuple[str, dict[int, Pair]]] = [
        ("n=1", {1: (5, 3)}),
        ("n=2_tied_b", {1: (7, 2), 2: (4, 2)}),
        ("n=2_boundary_min_a_eq_max_b", {1: (3, 3), 2: (5, 3)}),
        ("n=3_all_equal", {1: (4, 4), 2: (4, 4), 3: (4, 4)}),
        ("n=3_boundary_tied_a_and_b", {1: (4, 4), 2: (4, 2), 3: (8, 2)}),
        ("n=4_A_eq_B_strict_insertion_nonunique_opt", {1: (10, 5), 2: (20, 1), 3: (30, 5), 4: (20, 1)}),
        ("n=4_weak_local_min_m_eq_h", {1: (13, 4), 2: (11, 1), 3: (8, 3), 4: (9, 1)}),
        ("n=5_multiple_A_ties", {1: (10, 4), 2: (10, 1), 3: (10, 1), 4: (18, 5), 5: (6, 1)}),
        ("n=4_fractional_durations", {
            1: (Fraction(19, 3), Fraction(4, 5)),
            2: (Fraction(11, 3), Fraction(1, 5)),
            3: (Fraction(5, 3), Fraction(3, 5)),
            4: (Fraction(7, 3), Fraction(1, 5)),
        }),
    ]
    for label, times in edge_cases:
        n = len(times)
        a_vals = [a for a, _ in times.values()]
        b_vals = [b for _, b in times.values()]
        assert min(a_vals) >= max(b_vals), f"{label} violates FMD"
        j0 = johnson_order(times)
        M_opt, F_opt, _ = fmd_exact_opt(times)
        if n <= 6:
            M_e, F_e, _ = exact_optimum_enum(times)
            assert (M_opt, F_opt) == (M_e, F_e)
        assert score_exact(j0, times)[0] == M_opt, f"Johnson failed M* on {label}"

        bmin = min(b_vals)
        elig = {j for j, (_, b) in times.items() if b == bmin}
        A = max(times[j][0] for j in elig)

        # Exhaustively test Lemma 1 (weak and strict characterization) on EVERY feasible permutation!
        for p in permutations(sorted(times)):
            mp, fp = score_exact(p, times)
            assert (mp == M_opt) == (p[-1] in elig)
            if mp != M_opt:
                continue
            weak, strict = is_local_min(p, times)
            B = times[p[-1]][0]
            pref_a = [times[j][0] for j in p[:-1]]
            pref_sorted = all(pref_a[k] <= pref_a[k + 1] for k in range(len(pref_a) - 1))
            pref_strict = all(pref_a[k] < pref_a[k + 1] for k in range(len(pref_a) - 1))
            delta = sum((max(0, times[j][0] - A) for j in times), 0) - (A - B)
            pred_weak = pref_sorted and (A == B or delta >= 0)
            if A > B:
                pred_strict = pref_strict and (delta > 0)
            else:
                pred_strict = pref_strict and not (n >= 2 and p[-2] in elig and times[p[-2]][0] == B)
            assert weak == pred_weak, f"Lemma 1 weak mismatch on {label} p={p}"
            assert strict == pred_strict, f"Lemma 1 strict mismatch on {label} p={p}"

            if weak:
                checked_local_minima += 1
                # Verify exact 5-term layer-cake identity!
                gap = Fraction(fp - F_opt)
                gap_lc = integrate_step(a_vals, B, A, lambda r: r)
                assert gap == gap_lc, f"Gap layer-cake mismatch on {label}"
                lhs = Fraction(7 * F_opt - 5 * fp)
                assert lhs == Fraction(2 * fp - 7 * (fp - F_opt))
                rhs = (
                    2 * sum(Fraction(b) for b in b_vals)
                    + integrate_step(a_vals, 0, B, lambda r: r * (r + 1))
                    + integrate_step(a_vals, B, A, lambda r: (r - 2) ** 2)
                    + 4 * Fraction(delta)
                    + integrate_step(a_vals, A, None, lambda r: r * (r - 1))
                )
                assert lhs == rhs, f"5-term identity mismatch on {label}: {lhs} != {rhs}"
                slack_lb = 2 * sum(Fraction(b) for b in b_vals) + n * (n + 1) * Fraction(min(a_vals))
                assert lhs >= slack_lb > 0
                r_val = Fraction(fp, F_opt)
                assert r_val < Fraction(7, 5)
                if r_val > max_ratio:
                    max_ratio = r_val
            else:
                checked_non_minima += 1

    # 2. Randomized stress test for n = 3..12 (including boundary min a == max b and ties)
    for n in [3, 4, 5, 6, 8, 10, 12]:
        trials = 400 if n <= 6 else 150
        for t_idx in range(trials):
            b = [rng.choice([1, 1, 2, 3, 4]) for _ in range(n)]
            bmax = max(b)
            if t_idx % 3 == 0:
                a = [bmax + rng.choice([0, 0, 1, 2, 5, 10, 20]) for _ in range(n)]
            else:
                a = [bmax + int(2 ** rng.uniform(0, 12)) for _ in range(n)]
            times = {j + 1: (a[j], b[j]) for j in range(n)}
            M_opt, F_opt, _ = fmd_exact_opt(times)
            j0 = johnson_order(times)
            assert score_exact(j0, times)[0] == M_opt
            bmin = min(b)
            elig = [j for j in times if times[j][1] == bmin]
            A = max(times[j][0] for j in elig)
            for last in elig:
                pref = sorted([j for j in times if j != last], key=lambda j: (times[j][0], j))
                cand = tuple(pref + [last])
                B = times[last][0]
                delta = sum(max(0, times[j][0] - A) for j in times) - (A - B)
                if A == B or delta >= 0:
                    _, fc = score_exact(cand, times)
                    checked_local_minima += 1
                    gap_lc = integrate_step(a, B, A, lambda r: r)
                    assert Fraction(fc - F_opt) == gap_lc
                    lhs = Fraction(7 * F_opt - 5 * fc)
                    rhs = (
                        2 * Fraction(sum(b))
                        + integrate_step(a, 0, B, lambda r: r * (r + 1))
                        + integrate_step(a, B, A, lambda r: (r - 2) ** 2)
                        + 4 * Fraction(delta)
                        + integrate_step(a, A, None, lambda r: r * (r - 1))
                    )
                    assert lhs == rhs and lhs >= 2 * sum(b) + n * (n + 1) * min(a) > 0
                    r_val = Fraction(fc, F_opt)
                    assert r_val < Fraction(7, 5)
                    if r_val > max_ratio:
                        max_ratio = r_val

    return {
        "edge_cases_checked": len(edge_cases),
        "local_minima_identity_verified": checked_local_minima,
        "non_minima_checked": checked_non_minima,
        "max_random_ratio_observed": str(max_ratio),
        "max_random_ratio_float": round(float(max_ratio), 6),
    }


def verify_fmd_sharp_families() -> dict:
    """Verify n=3 local-min sharpness + Johnson exactness, n=4 sharp family a=t+(2s,s,0,1),
    and padded n>=4 Johnson-reachable 1-move sharp family."""
    # 1. n=3 strict local min approaching 7/5, while Johnson+best-insert is exact!
    n3_records = []
    for s in [2, 10, 100, 10000]:
        times = {1: (2 * s + 3, 2), 2: (s + 2, 1), 3: (2, 1)}
        trap = (2, 1, 3)
        M_opt, F_opt, opts = exact_optimum_enum(times)
        assert opts == [(3, 1, 2)] and F_opt == 5 * s + 18
        m_t, f_t = score_exact(trap, times)
        assert m_t == M_opt and f_t == 7 * s + 18
        weak, strict = is_local_min(trap, times)
        assert weak and strict
        rise, _ = exact_escape_rise(trap, times)
        assert rise == 1
        # Johnson descent reaches global optimum in <= 1 move!
        j0 = johnson_order(times)
        path = insertion_descent(j0, times, cap=None)
        assert len(path) - 1 <= 1 and score_exact(path[-1], times) == (M_opt, F_opt)
        n3_records.append({
            "s": s, "F_trap": f_t, "F_opt": F_opt,
            "F_over_Fopt": round(float(Fraction(f_t, F_opt)), 8),
            "savings_frac": round(float(Fraction(f_t - F_opt, f_t)), 8),
        })

    # 2. n=4 prompt family a = t + (2s, s, 0, 1)
    n4_records = []
    for s in [2, 5, 20, 100, 10000]:
        t = 3
        b = (3, 1, 2, 1)
        a = (t + 2 * s, t + s, t, t + 1)
        times = {j + 1: (a[j], b[j]) for j in range(4)}
        K = 10 * t + sum(b)
        j0 = johnson_order(times)
        assert j0 == (1, 3, 2, 4)
        path = insertion_descent(j0, times, cap=None)
        assert path == [(1, 3, 2, 4), (3, 2, 1, 4)]
        weak, strict = is_local_min((3, 2, 1, 4), times)
        assert weak and strict
        M_opt, F_opt, opts = exact_optimum_enum(times)
        assert opts == [(3, 4, 1, 2)] and F_opt == K + 5 * s + 3
        _, F_trap = score_exact((3, 2, 1, 4), times)
        assert F_trap == K + 7 * s + 1
        rise, esc_path = exact_escape_rise((3, 2, 1, 4), times)
        assert rise == 1 and esc_path == [(3, 2, 1, 4), (3, 1, 4, 2), (3, 4, 1, 2)]
        n4_records.append({
            "s": s, "F_trap": F_trap, "F_opt": F_opt,
            "F_over_Fopt": round(float(Fraction(F_trap, F_opt)), 8),
            "savings_frac": round(float(Fraction(F_trap - F_opt, F_trap)), 8),
        })

    # 3. Padded n >= 4 Johnson-reachable 1-move sharp family
    padded_records = []
    for n in [4, 5, 6, 8, 10, 20, 50]:
        s = 100000
        M_base = 2 * n
        a = [n + 1 + j for j in range(n - 4)] + [M_base + 2 * s, M_base + s, M_base, M_base + 1]
        b = [n - j for j in range(n - 4)] + [4, 1, 3, 1]
        times = {j + 1: (a[j], b[j]) for j in range(n)}
        assert min(a) >= max(b)
        j0 = johnson_order(times)
        expected_j0 = tuple(range(1, n - 3)) + (n - 3, n - 1, n - 2, n)
        assert j0 == expected_j0
        elig = {n - 2, n}
        weights = {j: times[j][0] for j in times}
        path = fast_dominant_descent(j0, weights, elig, "last", cap=None)
        if n <= 10:
            assert path == insertion_descent(j0, times, cap=None)
        expected_trap = tuple(range(1, n - 3)) + (n - 1, n - 2, n - 3, n)
        assert path == [expected_j0, expected_trap]
        weak, strict = is_local_min(expected_trap, times)
        assert weak and strict
        _, F_opt, _ = fmd_exact_opt(times)
        _, F_trap = score_exact(expected_trap, times)
        padded_records.append({
            "n": n, "s": s, "steps": 1, "F_trap": F_trap, "F_opt": F_opt,
            "F_over_Fopt": round(float(Fraction(F_trap, F_opt)), 8),
            "savings_frac": round(float(Fraction(F_trap - F_opt, F_trap)), 8),
        })

    return {"n3_local_min_family": n3_records, "n4_johnson_family": n4_records, "padded_johnson_family": padded_records}


def verify_prop2_generalization() -> dict:
    """Verify Theorem 2: 4-parameter family z < c < x < y with g=c-z, h=x-c, m=y-x >= h."""
    test_params = [
        # (z, g, h, m, b_tuple, note)
        (24, 1, 1, 2, (13, 2, 9, 2), "paper_case_0648"),
        (3, 5, 5, 10, (3, 1, 2, 1), "paper_prop2_d5"),
        (3, 1, 9, 10, (3, 1, 2, 1), "sharp_2_7_s10"),
        (10, 3, 2, 17, (8, 1, 5, 1), "high_barrier_to_gap_ratio"),
        (10, 7, 11, 12, (10, 2, 6, 2), "boundary_b1_eq_z_low_barrier"),
        (10, 4, 6, 6, (9, 1, 5, 1), "weak_boundary_m_eq_h"),
        (Fraction(7, 2), Fraction(1, 3), Fraction(5, 4), Fraction(11, 3),
         (Fraction(7, 2), Fraction(1, 7), Fraction(2, 3), Fraction(1, 7)), "exact_rationals"),
    ]
    checked = []
    for z, g, h, m, b, note in test_params:
        c = z + g
        x = c + h
        y = x + m
        times = {1: (y, b[0]), 2: (x, b[1]), 3: (z, b[2]), 4: (c, b[3])}
        assert 0 < b[1] == b[3] < b[2] < b[0] <= z < c < x < y
        j0 = johnson_order(times)
        assert j0 == (1, 3, 2, 4)

        # Verify ALL 7 feasible insertion neighbors of 1324 against closed-form formulas!
        M_star, F_trap = score_exact((3, 2, 1, 4), times)
        expected_offsets_1324 = {
            (3, 2, 1, 4): 0,
            (3, 1, 2, 4): m,
            (1, 2, 3, 4): 2 * (g + h + m),
            (2, 1, 3, 4): 2 * g + 2 * h + m,
            (1, 3, 4, 2): 2 * m + g,
            (4, 1, 3, 2): 2 * g + m - h,
            (1, 4, 3, 2): 2 * m + 2 * g,
        }
        actual_1324 = {
            q: score_exact(q, times)[1] - F_trap
            for q in insertion_neighbors(j0)
            if score_exact(q, times)[0] == M_star
        }
        assert actual_1324 == expected_offsets_1324, f"{note}: {actual_1324}"

        # Unique best first step 1324 -> 3214, then stop!
        path = insertion_descent(j0, times, cap=None)
        assert path == [(1, 3, 2, 4), (3, 2, 1, 4)]

        # Verify ALL 5 feasible insertion neighbors of 3214!
        expected_offsets_3214 = {
            (2, 3, 1, 4): g + h,
            (2, 1, 3, 4): 2 * g + 2 * h + m,
            (3, 1, 2, 4): m,
            (3, 1, 4, 2): m - h,
            (1, 3, 2, 4): g + h + 2 * m,
        }
        actual_3214 = {
            q: score_exact(q, times)[1] - F_trap
            for q in insertion_neighbors((3, 2, 1, 4))
            if score_exact(q, times)[0] == M_star
        }
        assert actual_3214 == expected_offsets_3214
        weak, strict = is_local_min((3, 2, 1, 4), times)
        assert weak and (strict == (m > h))

        # Unique optimum 3412, gap 2h, exact escape rise m-h!
        M_e, F_opt, opts = exact_optimum_enum(times)
        assert M_e == M_star and opts == [(3, 4, 1, 2)]
        assert F_trap - F_opt == 2 * h
        rise, esc_path = exact_escape_rise((3, 2, 1, 4), times)
        assert rise == m - h and esc_path == [(3, 2, 1, 4), (3, 1, 4, 2), (3, 4, 1, 2)]

        # Reversed tie start 1342 reaches 3412 in 1 best insertion!
        rev_path = insertion_descent((1, 3, 4, 2), times, cap=None)
        assert rev_path == [(1, 3, 4, 2), (3, 4, 1, 2)]

        # Non-greedy monotone path 1324 -> 1342 -> 3412 strictly decreases!
        f_1324 = score_exact((1, 3, 2, 4), times)[1]
        f_1342 = score_exact((1, 3, 4, 2), times)[1]
        assert f_1324 - f_1342 == h > 0 and f_1342 - F_opt == g + 2 * h + 2 * m > 0

        checked.append({
            "note": note, "gap": str(2 * h), "escape_rise": str(m - h),
            "strict_local_min": strict,
            "barrier_over_gap": str(Fraction(m - h, 2 * h)),
        })
    return {"cases_verified": checked}


def verify_fmd_move_cap_witnesses() -> dict:
    """Verify Theorem 3: FMD Johnson best-insertion exceeding the n-move cap,
    both at n=8 (small integer witness) and at n=15 with |E|=1."""
    # Witness 1: n=8, 9 accepted moves (strictly > n=8), stops suboptimal at cap=8!
    a8 = [210, 211, 173, 29, 17, 16, 20, 18]
    b8 = [3, 7, 1, 6, 1, 1, 1, 7]
    t8 = {j + 1: (a8[j], b8[j]) for j in range(8)}
    assert min(a8) > max(b8)
    j0_8 = johnson_order(t8)
    path_uncapped_8 = insertion_descent(j0_8, t8, cap=None)
    path_capped_8 = insertion_descent(j0_8, t8, cap=8)
    assert len(path_uncapped_8) - 1 == 9
    assert len(path_capped_8) - 1 == 8
    assert path_capped_8 == path_uncapped_8[:9]
    M8, F_opt8, _ = fmd_exact_opt(t8)
    assert exact_optimum_dp(t8) == (M8, F_opt8)
    _, F_cap8 = score_exact(path_capped_8[-1], t8)
    _, F_conv8 = score_exact(path_uncapped_8[-1], t8)
    assert F_cap8 == 1824 and F_conv8 == F_opt8 == 1823
    assert not is_local_min(path_capped_8[-1], t8)[0]
    assert is_local_min(path_uncapped_8[-1], t8)[0]

    # Witness 2: n=15, |E|=1 (unique eligible last job: EVERY true local min is globally optimal!),
    # yet Johnson best-insertion takes 16 accepted moves (> 15) and stops strictly suboptimal at cap=15!
    a15 = [27614, 97504, 7921, 9190, 19771, 1376, 766, 3777, 694, 2741, 824, 326626, 19785, 1600, 17]
    b15 = [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]
    t15 = {j + 1: (a15[j], b15[j]) for j in range(15)}
    assert min(a15) > max(b15)
    j0_15 = johnson_order(t15)
    assert j0_15 == tuple(range(1, 16))
    # Verify BOTH via full schedule-recurrence insertion_descent AND fast_dominant_descent!
    path_uncapped_15 = insertion_descent(j0_15, t15, cap=None)
    path_fast_15 = fast_dominant_descent(j0_15, {j: t15[j][0] for j in t15}, {15}, "last", cap=None)
    assert path_uncapped_15 == path_fast_15
    assert len(path_uncapped_15) - 1 == 16
    path_capped_15 = insertion_descent(j0_15, t15, cap=15)
    M15, F_opt15, _ = fmd_exact_opt(t15)
    _, F_cap15 = score_exact(path_capped_15[-1], t15)
    _, F_conv15 = score_exact(path_uncapped_15[-1], t15)
    assert F_cap15 > F_conv15 == F_opt15
    assert not is_local_min(path_capped_15[-1], t15)[0]
    assert is_local_min(path_uncapped_15[-1], t15)[0]

    return {
        "n8_witness": {
            "a": a8, "b": b8, "johnson": list(j0_8),
            "accepted_moves_to_convergence": len(path_uncapped_8) - 1,
            "F_at_cap_8": F_cap8, "F_at_convergence": F_conv8, "F_opt": F_opt8,
            "cap_stop_order": list(path_capped_8[-1]),
            "converged_order": list(path_uncapped_8[-1]),
        },
        "n15_unique_eligible_witness": {
            "a": a15, "b": b15, "eligible_count": 1,
            "accepted_moves_to_convergence": len(path_uncapped_15) - 1,
            "F_at_cap_15": F_cap15, "F_at_convergence": F_conv15, "F_opt": F_opt15,
            "gap_at_cap_15": F_cap15 - F_opt15,
        },
    }


def verify_rmd_bounds_and_families() -> dict:
    """Verify Theorem 4A (exact RMD layer-cake identity & (n^2-n+1)/(2n-1) bound),
    Theorem 4B (strict 2-move Johnson family -> (2n-3)/n, disproving 7/5 at n=6),
    and Theorem 4C (|E1|=2 Johnson descent < 3)."""
    rng = random.Random(202604)
    checked_rmd_lm = 0

    # 1. Exact 5-term RMD layer-cake identity & strict bound for n=2..10
    for n in [2, 3, 4, 5, 6, 8, 10]:
        for _ in range(120):
            a = [rng.choice([1, 1, 2, 3]) for _ in range(n)]
            amax = max(a)
            b = [amax + int(2 ** rng.uniform(0, 12)) for _ in range(n)]
            times = {j + 1: (a[j], b[j]) for j in range(n)}
            M_opt, F_opt, _ = rmd_exact_opt(times)
            j0 = johnson_order(times)
            assert score_exact(j0, times)[0] == M_opt
            amin = min(a)
            elig1 = [j for j in times if times[j][0] == amin]
            B_star = min(times[j][1] for j in elig1)
            for first in elig1:
                suf = sorted([j for j in times if j != first], key=lambda j: (times[j][1], j))
                cand = tuple([first] + suf)
                B1 = times[first][1]
                delta = sum(max(0, B_star - times[j][1]) for j in times) - (B1 - B_star)
                if B1 == B_star or delta >= 0:
                    _, fc = score_exact(cand, times)
                    checked_rmd_lm += 1
                    gap_lc = integrate_step(b, B_star, B1, lambda r: n - r)
                    assert Fraction(fc - F_opt) == gap_lc
                    lhs = Fraction((n * n - n + 1) * F_opt - (2 * n - 1) * fc)
                    rhs = (
                        Fraction((n - 1) * (n - 2) * n * amin)
                        + Fraction((n * n - 1) * delta)
                        + integrate_step(
                            b, 0, B_star,
                            lambda r: Fraction((n - 1) * (r - 2) * ((n - 2) * (r + 1) + 2 * (n + 1)), 2),
                        )
                        + integrate_step(
                            b, B_star, B1,
                            lambda r: Fraction((r - 1) * ((n - 1) * (n - 2) * (r + 2) + 2 * (2 * n - 1)), 2),
                        )
                        + Fraction((n - 1) * (n - 2)) * integrate_step(
                            b, B1, None, lambda r: Fraction(r * (r + 1), 2)
                        )
                    )
                    assert lhs == rhs
                    if n >= 3:
                        assert lhs > 0 and Fraction(fc, F_opt) < Fraction(n * n - n + 1, 2 * n - 1)
                    else:
                        assert fc == F_opt

            # Also check Theorem 4C whenever |E1| == 2!
            if len(elig1) == 2:
                weights = {j: times[j][1] for j in times}
                path = fast_dominant_descent(j0, weights, set(elig1), "first", cap=None)
                _, f_end = score_exact(path[-1], times)
                assert Fraction(f_end, F_opt) < Fraction(3, 1)

    # 2. Tightness of Theorem 4A: strict local minimum approaching (n^2-n+1)/(2n-1) for every n >= 3
    rmd_lm_tight = []
    for n in [3, 4, 5, 6, 10, 20]:
        S = 100000
        tiny_b = list(range(2, n))  # n-2 strictly increasing values >= 2
        T_tiny = sum(tiny_b)
        b1 = (n - 1) * S - T_tiny - 1
        a = [1, 1] + [2] * (n - 2)
        b = [b1, S] + tiny_b
        times = {j + 1: (a[j], b[j]) for j in range(n)}
        assert min(b) >= max(a)
        trap = (1,) + tuple(range(3, n + 1)) + (2,)
        weak, strict = is_local_min(trap, times)
        assert weak and strict
        _, F_trap = score_exact(trap, times)
        _, F_opt, _ = rmd_exact_opt(times)
        sup_val = Fraction(n * n - n + 1, 2 * n - 1)
        assert Fraction(F_trap, F_opt) < sup_val
        rmd_lm_tight.append({
            "n": n, "F_trap": F_trap, "F_opt": F_opt,
            "F_over_Fopt": round(float(Fraction(F_trap, F_opt)), 6),
            "exact_sup": f"{sup_val.numerator}/{sup_val.denominator}",
            "exact_sup_float": round(float(sup_val), 6),
        })

    # 3. Theorem 4B: Explicit small 6-job witness AND general k>=3 (n=k+3>=6) 2-move Johnson family
    # Small explicit 6-job refutation of 7/5:
    t6 = {1: (1, 144), 2: (1, 40), 3: (2, 5), 4: (2, 6), 5: (3, 347), 6: (4, 4)}
    j0_6 = johnson_order(t6)
    assert j0_6 == (1, 2, 3, 4, 5, 6)
    p6_uncap = insertion_descent(j0_6, t6, cap=None)
    p6_cap = insertion_descent(j0_6, t6, cap=6)
    assert p6_uncap == p6_cap == [(1, 2, 3, 4, 5, 6), (1, 6, 2, 3, 4, 5), (1, 6, 3, 4, 2, 5)]
    M6_opt, F6_opt, opts6 = exact_optimum_enum(t6)
    assert exact_optimum_dp(t6) == (M6_opt, F6_opt)
    assert opts6 == [(2, 6, 3, 4, 1, 5)] and F6_opt == 939
    M6_t, F6_t = score_exact(p6_uncap[-1], t6)
    assert M6_t == M6_opt and F6_t == 1355
    assert Fraction(F6_t, F6_opt) == Fraction(1355, 939) > Fraction(7, 5)
    assert is_local_min(p6_uncap[-1], t6) == (True, True)
    rise6, _ = exact_escape_rise(p6_uncap[-1], t6)
    assert rise6 == 1

    # General k >= 3 (n = k+3 >= 6) 2-move Johnson family -> (2n-3)/n
    rmd_john_family = []
    for k in [3, 4, 5, 10, 20, 40]:
        n = k + 3
        T_sum = sum(range(5, k + 4))
        S = 100000
        assert S >= 2 * T_sum + 10
        M_b = (k + 1) * S - T_sum - 5
        L_b = k * M_b - 2 * S - 2 * T_sum + 4 * k + 5
        a = [1, 1] + [2] * (k - 1) + [3, 4]
        b = [M_b, S] + list(range(5, k + 4)) + [L_b, 4]
        times = {j + 1: (a[j], b[j]) for j in range(n)}
        assert min(b) >= max(a)
        j0 = johnson_order(times)
        assert j0 == tuple(range(1, n + 1))
        weights = {j: times[j][1] for j in times}
        path = fast_dominant_descent(j0, weights, {1, 2}, "first", cap=None)
        if n <= 10:
            assert path == insertion_descent(j0, times, cap=None)
        expected_trap = (1, n) + tuple(range(3, k + 2)) + (2, k + 2)
        assert len(path) == 3 and path[-1] == expected_trap
        assert is_local_min(expected_trap, times) == (True, True)
        _, F_t = score_exact(expected_trap, times)
        _, F_o, _ = rmd_exact_opt(times)
        assert Fraction(7, 5) < Fraction(F_t, F_o) < Fraction(2 * n - 3, n)
        rmd_john_family.append({
            "k": k, "n": n, "steps": 2, "F_trap": F_t, "F_opt": F_o,
            "F_over_Fopt": round(float(Fraction(F_t, F_o)), 6),
            "savings_frac": round(float(Fraction(F_t - F_o, F_t)), 6),
            "limit_ratio": f"{2 * n - 3}/{n}",
        })

    return {
        "rmd_local_minima_identity_verified": checked_rmd_lm,
        "rmd_local_min_tightness": rmd_lm_tight,
        "small_n6_rmd_johnson_witness": {
            "times": {str(k): list(v) for k, v in t6.items()},
            "F_trap": F6_t, "F_opt": F6_opt, "ratio": "1355/939",
            "ratio_float": round(float(Fraction(F6_t, F6_opt)), 6),
            "savings_frac_float": round(float(Fraction(F6_t - F6_opt, F6_t)), 6),
            "escape_rise": rise6, "steps": 2,
        },
        "rmd_johnson_family": rmd_john_family,
    }


def verify_general_n3_universal_exactness() -> dict:
    """Verify Theorem 5: universal exactness of Johnson + best insertion in <= 2 moves for all n <= 3."""
    # Exhaustive check on {1..6}^6 = 46,656 instances + 10,000 random wide-range instances (testing ALL valid Johnson orders!)
    exhaustive_count = 0
    max_steps = 0
    for a0, a1, a2, b0, b1, b2 in product(range(1, 7), repeat=6):
        times = {1: (a0, b0), 2: (a1, b1), 3: (a2, b2)}
        j0 = johnson_order(times)
        path = insertion_descent(j0, times, cap=None)
        M_e, F_e, _ = exact_optimum_enum(times)
        steps = len(path) - 1
        assert steps <= 2 and score_exact(path[-1], times) == (M_e, F_e)
        if steps > max_steps:
            max_steps = steps
        exhaustive_count += 1

    rng = random.Random(202605)
    random_checked = 0
    for _ in range(10000):
        times = {
            j: (1 + int(2 ** rng.uniform(0, 14)), 1 + int(2 ** rng.uniform(0, 14)))
            for j in (1, 2, 3)
        }
        M_e, F_e, _ = exact_optimum_enum(times)
        # Test EVERY valid Johnson tie-breaking order (any permutation respecting U/V keys)!
        def base_key(j):
            a, b = times[j]
            return (0, a) if a <= b else (1, -b)
        for p in permutations((1, 2, 3)):
            if [base_key(j) for j in p] == sorted(base_key(j) for j in (1, 2, 3)):
                path = insertion_descent(p, times, cap=None)
                steps = len(path) - 1
                assert steps <= 2 and score_exact(path[-1], times) == (M_e, F_e)
                if steps > max_steps:
                    max_steps = steps
                random_checked += 1

    return {
        "exhaustive_grid_1_to_6_checked": exhaustive_count,
        "random_valid_johnson_starts_checked": random_checked,
        "max_steps_observed": max_steps,
        "misses": 0,
    }


def verify_prior_work_example_4_1() -> dict:
    """Re-verify Abdul-Razaq & Motair (2018) Example 4.1 independently."""
    times = {1: (15, 19), 2: (5, 10), 3: (16, 12), 4: (5, 20), 5: (7, 12)}
    M_opt, F_opt, opts = exact_optimum_enum(times)
    assert (M_opt, F_opt) == (78, 224) and opts == [(2, 5, 1, 3, 4)]
    trap = (2, 5, 4, 3, 1)
    assert score_exact(trap, times) == (78, 226)
    assert is_local_min(trap, times) == (True, True)
    rise, esc_path = exact_escape_rise(trap, times)
    assert rise == 6 and esc_path == [(2, 5, 4, 3, 1), (2, 5, 1, 4, 3), (2, 5, 1, 3, 4)]
    # Both Johnson orders reach optimum immediately in 1 best insertion!
    for j0 in ((2, 4, 5, 1, 3), (4, 2, 5, 1, 3)):
        path = insertion_descent(j0, times, cap=None)
        assert path == [j0, (2, 5, 1, 3, 4)]
    return {
        "makespan": M_opt, "F_opt": F_opt, "F_trap": 226,
        "escape_rise": rise, "both_johnson_starts_optimal_in_1_move": True,
    }


def main() -> None:
    results = {
        "fmd_theorem1_identity_and_characterization": verify_fmd_layer_cake_and_characterization(),
        "fmd_sharp_families": verify_fmd_sharp_families(),
        "prop2_four_parameter_generalization": verify_prop2_generalization(),
        "fmd_move_cap_witnesses": verify_fmd_move_cap_witnesses(),
        "rmd_theorem4_bounds_and_families": verify_rmd_bounds_and_families(),
        "general_n3_universal_exactness": verify_general_n3_universal_exactness(),
        "prior_work_abdul_razaq_motair_2018_ex4_1": verify_prior_work_example_4_1(),
    }
    out_path = Path(__file__).resolve().parent / "verification_results.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print("ALL VERIFICATION CHECKS PASSED.")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
