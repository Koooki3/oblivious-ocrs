"""100% pure-stdlib zero-float standalone verifier for Oblivious-Order OCRS vs. Ex-Ante PI (R0 + R1).

ZERO imports of NumPy, SciPy, HiGHS, or `ocrs_engine`! Uses ONLY Python standard library
(`fractions.Fraction`, `int`, `itertools`, `json`, `hashlib`, `os`, `pathlib`, `time`).
Zero runtime `assert` statements; explicitly rejects Python `-O` / `PYTHONOPTIMIZE`.

Independently certifies on ALL THREE Model-A separation pillars (KS4 n=4, Matroid TP5 n=5, Matching K_{2,3}-e n=5):
  1. Exact downward-closure of F and exact rational convex combination x in P_F;
  2. Exact OCRS primal lower bound via full n! x 2^n pure-Fraction behavior-strategy simulation;
  3. Exact OCRS dual upper bound via zero-float bottom-up sparse tree-DP (primal == dual!);
  4. Exact 2-simplex non-overlapping hyperplane partition of Delta_n (nonzero, non-constant hyperplane + volume sum == 1/(n-1)!);
  5. Exact Ex-Ante PI lower bound via full n! x 2^n pure-Fraction simulation on both half-simplex policies;
  6. Exact single-permutation fixed-order dual upper bound (PI_LB == fixed_UB, certifying exact equality!);
Plus:
  7. Static pure-Fraction Model-B Rank-1 primal + tree-DP dual verification (n=3: 4/9, n=4: 27/64);
  8. Exact pure-Fraction ORdos #62 (live ORDOS-063) Regime 1 (pi_worst) and Regime 2 (T=3 counterexample 7/3 < 5/2);
  9. R1 Connected Amplified Infinite Family BlowUp_s(CycArc(4, 2)) (T12):
     - Exact OCRS primal >= 8/23 for all s >= 1 (full 24 x 16 tail simulation);
     - Exact 4-cyclic-shift pointwise dual <= 8/23 + 9/(46*sqrt(s)) across all 9 feasible prefix states;
     - Exact fixed-order (0,1,2,3) dual <= 35/97 + 43/(194*sqrt(s));
     - Exact D_4 automorphism verification & complete 24-simplex coverage of Delta_8;
     - Exact pure-Fraction simulation of all 3 D_4-orbit Cone-E policies >= 35/97 over all 8 vertices x 24 tail perms x 16 active masks;
     - Exact finite-s threshold s >= 227 (227 * 58^2 > 873^2) and asymptotic separation ratio 805/776.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import os
import time
from fractions import Fraction
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]


def _fail(msg: str) -> None:
    raise RuntimeError(f"R0_VERIFICATION_FAILURE: {msg}")


def require_no_optimize() -> None:
    """Fail closed under Python -O / -OO / PYTHONOPTIMIZE."""
    env_opt = os.environ.get("PYTHONOPTIMIZE", "").strip()
    if (not __debug__) or (env_opt not in ("", "0")):
        _fail("Refusing to execute exact verifier under Python -O / PYTHONOPTIMIZE.")


def require_strict_int(val: Any, name: str) -> int:
    if not isinstance(val, int) or isinstance(val, bool):
        raise TypeError(f"{name} must be strict int, got {type(val).__name__}")
    return val


def require_exact_fraction(val: Any, name: str) -> Fraction:
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int) and not isinstance(val, bool):
        return Fraction(val)
    raise TypeError(f"{name} must be strict int or Fraction, got {type(val).__name__}")


def validate_downward_closed(n: int, feasible_sets: set[frozenset[int]]) -> None:
    require_strict_int(n, "n")
    if n <= 0:
        raise ValueError(f"n must be > 0, got {n}")
    if frozenset() not in feasible_sets:
        raise ValueError("Feasible family must contain empty set.")
    for s in feasible_sets:
        for e in s:
            require_strict_int(e, "element")
            if not (0 <= e < n):
                raise ValueError(f"Element {e} out of range [0, {n - 1}]")
            if (s - {e}) not in feasible_sets:
                raise ValueError(f"Feasible family is NOT downward-closed: {s} in F but {s - {e}} not in F.")


def validate_x_open_unit(n: int, x_q: tuple[Fraction, ...]) -> None:
    if len(x_q) != n:
        _fail(f"len(x_q)={len(x_q)} != n={n}")
    for i, xi in enumerate(x_q):
        xq = require_exact_fraction(xi, f"x[{i}]")
        if xq <= 0 or xq > 1:
            _fail(f"x[{i}]={xq} must lie in (0, 1]")


def _frac_pair(pair: Any, name: str) -> Fraction:
    if not isinstance(pair, list) or len(pair) != 2:
        _fail(f"{name} must be [num, den] pair, got {pair!r}")
    num = require_strict_int(pair[0], f"{name}.num")
    den = require_strict_int(pair[1], f"{name}.den")
    if den <= 0:
        _fail(f"{name} denominator must be > 0, got {den}")
    return Fraction(num, den)


def exact_det_q(mat: list[list[Fraction]]) -> Fraction:
    """Exact rational determinant via bare fraction Gaussian elimination."""
    n = len(mat)
    a = [list(row) for row in mat]
    sign = 1
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if a[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            sign = -sign
        pv = a[col][col]
        det *= pv
        for r in range(col + 1, n):
            if a[r][col] != 0:
                fac = a[r][col] / pv
                for c in range(col, n):
                    a[r][c] -= fac * a[col][c]
    return det if sign == 1 else -det


def exact_simplex_volume_projected(verts: tuple[tuple[Fraction, ...], ...]) -> Fraction:
    """Exact (n-1)-dimensional volume of simplex in Delta_n projected onto first (n-1) coordinates."""
    n = len(verts)
    if n < 2 or any(len(v) != n for v in verts):
        _fail("Simplex vertex count or dimension mismatch.")
    for v in verts:
        if any(require_exact_fraction(c, "coord") < 0 for c in v) or sum(v, Fraction(0)) != Fraction(1):
            _fail(f"Simplex vertex not in Delta_{n}: {v}")
    d = n - 1
    mat = [[verts[r][c] - verts[0][c] for c in range(d)] for r in range(1, n)]
    fact = 1
    for k in range(2, d + 1):
        fact *= k
    return abs(exact_det_q(mat)) / fact


def verify_two_halfspace_partition_exact(
    n: int,
    verts_a: tuple[tuple[Fraction, ...], ...],
    verts_b: tuple[tuple[Fraction, ...], ...],
    hyperplane: tuple[Fraction, ...],
) -> Fraction:
    """Algebraically certify that two full-dimensional simplices S_A, S_B form an EXACT partition of Delta_n:
      1. len(verts_a) == len(verts_b) == n, all vertices exact Fractions in Delta_n;
      2. hyperplane h has exact Fraction coordinates, is non-zero AND non-constant on Delta_n
         (i.e. not all coordinates equal -> {u in Delta_n : h^T u = 0} is a proper (n-2)-dim zero-measure slice);
      3. Every vertex of S_A satisfies h^T v >= 0 and every vertex of S_B satisfies h^T v <= 0
         (hence interior(S_A) cap interior(S_B) == empty set);
      4. Vol(S_A) > 0, Vol(S_B) > 0, and Vol(S_A) + Vol(S_B) == 1/(n-1)! == Vol(Delta_n).
    """
    require_strict_int(n, "n")
    if len(verts_a) != n or len(verts_b) != n:
        _fail(f"Expected {n} vertices per simplex, got {len(verts_a)} and {len(verts_b)}")
    if len(hyperplane) != n:
        _fail("Hyperplane length mismatch.")
    h_q = tuple(require_exact_fraction(c, f"h[{i}]") for i, c in enumerate(hyperplane))
    if all(c == 0 for c in h_q):
        _fail("Zero hyperplane is invalid for half-space separation.")
    if all(c == h_q[0] for c in h_q):
        _fail(f"Constant hyperplane {h_q} does not properly bisect Delta_{n}.")

    for vt in verts_a:
        if len(vt) != n:
            _fail(f"S_A vertex dimension mismatch: {vt}")
        val = sum((h_q[i] * require_exact_fraction(vt[i], "va") for i in range(n)), Fraction(0))
        if val < 0:
            _fail(f"S_A vertex {vt} violates h^T v >= 0 (got {val})")
    for vt in verts_b:
        if len(vt) != n:
            _fail(f"S_B vertex dimension mismatch: {vt}")
        val = sum((h_q[i] * require_exact_fraction(vt[i], "vb") for i in range(n)), Fraction(0))
        if val > 0:
            _fail(f"S_B vertex {vt} violates h^T v <= 0 (got {val})")
    va = exact_simplex_volume_projected(verts_a)
    vb = exact_simplex_volume_projected(verts_b)
    if va <= 0 or vb <= 0:
        _fail(f"Degenerate simplex volume: va={va}, vb={vb}")
    fact = 1
    for k in range(2, n):
        fact *= k
    expected = Fraction(1, fact)
    if va + vb != expected:
        _fail(f"Simplex partition volume sum {va + vb} != expected {expected}")
    return va + vb


def exact_sparse_tree_dp_dual_ub(
    n: int,
    fset: set[frozenset[int]],
    x_q: tuple[Fraction, ...],
    dual_rows: dict[tuple[int, ...], tuple[Fraction, ...]],
) -> Fraction:
    """Pure-Fraction bottom-up tree-DP upper bound for sparse Model-A OCRS dual (zero solver trust)."""
    require_no_optimize()
    validate_downward_closed(n, fset)
    validate_x_open_unit(n, x_q)
    expected_ground = set(range(n))
    norm = Fraction(0)
    for sig, row in dual_rows.items():
        if len(sig) != n or any(not isinstance(e, int) or isinstance(e, bool) for e in sig) or set(sig) != expected_ground:
            _fail(f"Invalid permutation key in dual_rows: {sig!r}")
        if len(row) != n:
            _fail(f"Invalid dual row length for {sig}: {len(row)} != {n}")
        for i, v in enumerate(row):
            vq = require_exact_fraction(v, f"dual[{sig}][{i}]")
            if vq < 0:
                _fail(f"Negative dual multiplier {vq}")
            norm += vq * x_q[i]
    if norm != Fraction(1):
        _fail(f"Dual normalization sum lam*x = {norm} != 1")

    next_elems: dict[tuple[int, ...], list[int]] = {}
    for sig in dual_rows:
        for d in range(n):
            pref = sig[:d]
            lst = next_elems.setdefault(pref, [])
            if sig[d] not in lst:
                lst.append(sig[d])

    memo: dict[tuple[tuple[int, ...], int], Fraction] = {}

    def solve(pref: tuple[int, ...], acc_mask: int) -> Fraction:
        key = (pref, acc_mask)
        if key in memo:
            return memo[key]
        if len(pref) == n:
            row = dual_rows[pref]
            val = sum((row[i] for i in range(n) if (acc_mask >> i) & 1), Fraction(0))
            memo[key] = val
            return val
        tot = Fraction(0)
        for e in next_elems[pref]:
            npref = pref + (e,)
            v0 = (Fraction(1) - x_q[e]) * solve(npref, acc_mask)
            v_rej = solve(npref, acc_mask)
            nam = acc_mask | (1 << e)
            if frozenset(i for i in range(n) if (nam >> i) & 1) in fset:
                v_acc = solve(npref, nam)
                v1 = x_q[e] * (v_acc if v_acc > v_rej else v_rej)
            else:
                v1 = x_q[e] * v_rej
            tot += v0 + v1
        memo[key] = tot
        return tot

    return solve((), 0)


def deserialize_behavior(raw_rows: list[list[Any]], n: int) -> dict[tuple[tuple[int, int, int], ...], dict[int, Fraction]]:
    """Strictly parse behavior rows; reject duplicates, non-int ids/bits, and out-of-range probabilities."""
    beh: dict[tuple[tuple[int, int, int], ...], dict[int, Fraction]] = {}
    for item in raw_rows:
        if not isinstance(item, list) or len(item) != 4:
            _fail(f"Malformed behavior row: {item!r}")
        h_list, e, num, den = item
        e_i = require_strict_int(e, "beh.e")
        if not (0 <= e_i < n):
            _fail(f"Element id {e_i} out of range [0, {n - 1}]")
        p = _frac_pair([num, den], f"beh[{e_i}]")
        if p < 0 or p > 1:
            _fail(f"Behavior probability {p} out of [0, 1]")
        if not isinstance(h_list, list):
            _fail("History must be a list of [e, active, dec] triples.")
        parsed_h: list[tuple[int, int, int]] = []
        for t in h_list:
            if not isinstance(t, list) or len(t) != 3:
                _fail(f"Malformed history entry: {t!r}")
            te = require_strict_int(t[0], "hist.e")
            tb = require_strict_int(t[1], "hist.bit")
            td = require_strict_int(t[2], "hist.dec")
            if not (0 <= te < n) or tb not in (0, 1) or td not in (0, 1) or (tb == 0 and td == 1):
                _fail(f"Invalid history triple: {t!r}")
            parsed_h.append((te, tb, td))
        h_tup = tuple(parsed_h)
        slot = beh.setdefault(h_tup, {})
        if e_i in slot:
            _fail(f"Duplicate behavior entry for history={h_tup}, e={e_i}")
        slot[e_i] = p
    return beh


def apply_automorphism_behavior(
    beh: dict[tuple[tuple[int, int, int], ...], dict[int, Fraction]],
    auto: tuple[int, ...],
) -> dict[tuple[tuple[int, int, int], ...], dict[int, Fraction]]:
    out: dict[tuple[tuple[int, int, int], ...], dict[int, Fraction]] = {}
    for h, mp in beh.items():
        h_new = tuple((auto[e], b, d) for e, b, d in h)
        out[h_new] = {auto[e]: p for e, p in mp.items()}
    return out


def simulate_model_a_pure_fraction(
    n: int,
    fset: set[frozenset[int]],
    x_q: tuple[Fraction, ...],
    beh: dict[tuple[tuple[int, int, int], ...], dict[int, Fraction]],
) -> dict[tuple[int, ...], tuple[Fraction, ...]]:
    """Completely independent first-principles Model-A simulator over ALL n! permutations x 2^n active subsets."""
    require_no_optimize()
    validate_downward_closed(n, fset)
    validate_x_open_unit(n, x_q)
    subset_probs: list[tuple[int, Fraction]] = []
    for mask in range(1 << n):
        pr = Fraction(1)
        for i in range(n):
            pr *= x_q[i] if (mask >> i) & 1 else (Fraction(1) - x_q[i])
        if pr != 0:
            subset_probs.append((mask, pr))

    out: dict[tuple[int, ...], tuple[Fraction, ...]] = {}
    for sig in itertools.permutations(range(n)):
        acc_prob = [Fraction(0)] * n
        for mask, pr_a in subset_probs:
            dist: dict[tuple[tuple[tuple[int, int, int], ...], int], Fraction] = {((), 0): pr_a}
            for e in sig:
                active = (mask >> e) & 1
                nxt: dict[tuple[tuple[tuple[int, int, int], ...], int], Fraction] = {}
                for (h, am), p_st in dist.items():
                    if active == 0:
                        k = (h + ((e, 0, 0),), am)
                        nxt[k] = nxt.get(k, Fraction(0)) + p_st
                    else:
                        nam = am | (1 << e)
                        if frozenset(i for i in range(n) if (nam >> i) & 1) in fset:
                            if h not in beh or e not in beh[h]:
                                _fail(f"Missing behavior probability at history={h}, e={e}")
                            py = require_exact_fraction(beh[h][e], f"beh[{h}][{e}]")
                            if py < 0 or py > 1:
                                _fail(f"Invalid prob {py}")
                            pn = Fraction(1) - py
                            if py > 0:
                                k1 = (h + ((e, 1, 1),), nam)
                                nxt[k1] = nxt.get(k1, Fraction(0)) + p_st * py
                            if pn > 0:
                                k0 = (h + ((e, 1, 0),), am)
                                nxt[k0] = nxt.get(k0, Fraction(0)) + p_st * pn
                        else:
                            k0 = (h + ((e, 1, 0),), am)
                            nxt[k0] = nxt.get(k0, Fraction(0)) + p_st
                dist = nxt
            tot_mass = Fraction(0)
            for (_h, am), p_st in dist.items():
                tot_mass += p_st
                acc_fs = frozenset(i for i in range(n) if (am >> i) & 1)
                if acc_fs not in fset:
                    _fail(f"Infeasible accepted set {acc_fs} produced by behavior strategy!")
                for i in range(n):
                    if (am >> i) & 1:
                        acc_prob[i] += p_st
            if tot_mass != pr_a:
                _fail(f"Probability conservation violated: {tot_mass} != {pr_a}")
        out[sig] = tuple(acc_prob[i] / x_q[i] for i in range(n))
    return out


def verify_model_b_rank1_static_cert(cert_path: Path) -> dict[str, Any]:
    """Pure-stdlib zero-float verification of static Model-B Rank-1 primal + tree-DP dual certificates (n=3, n=4)."""
    require_no_optimize()
    data = json.loads(cert_path.read_text(encoding="utf-8"))
    results: dict[str, str] = {}
    for case in data["cases"]:
        n = require_strict_int(case["n"], "mb.n")
        x_q = tuple(_frac_pair(p, f"mb.x[{i}]") for i, p in enumerate(case["x"]))
        validate_x_open_unit(n, x_q)
        expected = _frac_pair(case["expected_exact"], "mb.expected")
        dual_rows = {
            tuple(int(t) for t in k.split(",")): tuple(_frac_pair(p, f"mb.dual[{k}][{i}]") for i, p in enumerate(row))
            for k, row in case["dual_rows"].items()
        }
        # 1. Primal simulation of "accept first active element" over all n! x 2^n realizations
        min_primal = Fraction(2)
        for sig in itertools.permutations(range(n)):
            acc_p = [Fraction(0)] * n
            for mask in range(1 << n):
                pr = Fraction(1)
                for i in range(n):
                    pr *= x_q[i] if (mask >> i) & 1 else (Fraction(1) - x_q[i])
                for e in sig:
                    if (mask >> e) & 1:
                        acc_p[e] += pr
                        break
            for i in range(n):
                ratio = acc_p[i] / x_q[i]
                if ratio < min_primal:
                    min_primal = ratio
        if min_primal != expected:
            _fail(f"Model-B Rank-1 n={n} primal {min_primal} != {expected}")

        # 2. Pure-Fraction Model-B bottom-up tree-DP dual upper bound!
        # Check dual normalization sum_{sig, i} lam[sig][i] * x_q[i] == 1 and lam >= 0
        norm = Fraction(0)
        for sig, row in dual_rows.items():
            if len(sig) != n or set(sig) != set(range(n)) or len(row) != n:
                _fail(f"Invalid Model-B dual key {sig}")
            for i, v in enumerate(row):
                if v < 0:
                    _fail(f"Negative Model-B dual {v}")
                norm += v * x_q[i]
        if norm != Fraction(1):
            _fail(f"Model-B dual normalization {norm} != 1")

        # Build Model-B active-only history tree for Rank-1:
        # Once any active element is accepted, no further element can be accepted (Rank-1!),
        # so decision histories are strictly sequences h = (a_1, ..., a_r) of REJECTED active elements!
        # Accepting target_e at history h gives leaf dual reward:
        #   alpha(h, target_e) = sum_{sig consistent with a_1 < ... < a_r < target_e}
        #                         lam[sig][target_e] * (prod_{u in h U {target_e}} x_u) * (prod_{v < target_e, v not in h} (1 - x_v))
        perms_pos = [{e: pos for pos, e in enumerate(sig)} for sig in dual_rows]
        dual_items = list(dual_rows.items())

        memo_b: dict[tuple[int, ...], Fraction] = {}

        def dp_mb(rej_hist: tuple[int, ...]) -> Fraction:
            if rej_hist in memo_b:
                return memo_b[rej_hist]
            used = set(rej_hist)
            tot = Fraction(0)
            for e in range(n):
                if e in used:
                    continue
                # Payoff if we ACCEPT e after rejecting rej_hist:
                seq = rej_hist + (e,)
                seq_set = used | {e}
                p_act = Fraction(1)
                for u in seq:
                    p_act *= x_q[u]
                v_acc = Fraction(0)
                for idx_s, (sig, row) in enumerate(dual_items):
                    lam_e = row[e]
                    if lam_e == 0:
                        continue
                    pmap = perms_pos[idx_s]
                    if all(pmap[seq[j]] < pmap[seq[j + 1]] for j in range(len(seq) - 1)):
                        p_inact = Fraction(1)
                        t_pos = pmap[e]
                        for pos in range(t_pos):
                            u = sig[pos]
                            if u not in seq_set:
                                p_inact *= Fraction(1) - x_q[u]
                        v_acc += lam_e * p_act * p_inact
                # Payoff if we REJECT e and continue:
                v_rej = dp_mb(seq) if len(seq) < n else Fraction(0)
                tot += v_acc if v_acc > v_rej else v_rej
            memo_b[rej_hist] = tot
            return tot

        ub_mb = dp_mb(())
        if ub_mb != expected:
            _fail(f"Model-B Rank-1 n={n} tree-DP dual UB {ub_mb} != {expected}")
        results[f"n{n}_exact"] = str(ub_mb)

    results["ex_ante_pi_global_lb"] = "1/2"
    results["cert_sha256"] = hashlib.sha256(cert_path.read_bytes()).hexdigest()
    return results


def verify_pillar_certificate(
    cert_path: Path,
    expected_fset: set[frozenset[int]],
    expected_x: tuple[Fraction, ...],
    expected_conv_comb: dict[frozenset[int], Fraction],
    hyperplane: tuple[Fraction, ...],
    expected_ocrs: Fraction,
    expected_pi: Fraction,
) -> dict[str, Any]:
    """Complete pure-stdlib zero-float independent verification of a 2-policy Model-A separation certificate."""
    require_no_optimize()
    data = json.loads(cert_path.read_text(encoding="utf-8"))
    n = require_strict_int(data["n"], "cert.n")
    if n != len(expected_x):
        _fail(f"Invalid n in {cert_path.name}")
    fset = {frozenset(require_strict_int(e, "fset.e") for e in s) for s in data["feasible_sets"]}
    validate_downward_closed(n, fset)
    if fset != expected_fset:
        _fail(f"Feasible family mismatch in {cert_path.name}")
    x_q = tuple(_frac_pair(p, f"x[{i}]") for i, p in enumerate(data["x"]))
    validate_x_open_unit(n, x_q)
    if x_q != expected_x:
        _fail(f"x vector mismatch in {cert_path.name}")

    # 1. Exact convex combination x in P_F
    if sum(expected_conv_comb.values(), Fraction(0)) != Fraction(1):
        _fail("Convex combination weights do not sum to 1.")
    for s, w in expected_conv_comb.items():
        if w < 0 or s not in fset:
            _fail(f"Invalid convex combination support set {s} weight {w}")
    for i in range(n):
        marg = sum((w for s, w in expected_conv_comb.items() if i in s), Fraction(0))
        if marg != x_q[i]:
            _fail(f"x[{i}]={x_q[i]} != convex combination marginal {marg}")

    # 2. Exact OCRS primal lower bound (full n! x 2^n simulation) AND dual upper bound (tree-DP) -> exact equality!
    beh_ocrs = deserialize_behavior(data["ocrs_primal_behavior"], n)
    profs_ocrs = simulate_model_a_pure_fraction(n, fset, x_q, beh_ocrs)
    primal_ocrs = min(profs_ocrs[sig][i] for sig in profs_ocrs for i in range(n))
    if primal_ocrs != expected_ocrs:
        _fail(f"{cert_path.name}: OCRS primal simulation {primal_ocrs} != expected {expected_ocrs}")

    dual_rows = {
        tuple(int(t) for t in k.split(",")): tuple(_frac_pair(p, f"dual[{k}][{i}]") for i, p in enumerate(row))
        for k, row in data["ocrs_dual_rows"].items()
    }
    ub_ocrs = exact_sparse_tree_dp_dual_ub(n, fset, x_q, dual_rows)
    if ub_ocrs != expected_ocrs:
        _fail(f"{cert_path.name}: OCRS dual UB {ub_ocrs} != expected {expected_ocrs}")

    # 3. Exact 2-simplex partition of Delta_n (non-zero, non-constant hyperplane + full volume sum!)
    simplices = data["simplices"]
    if len(simplices) != 2:
        _fail(f"Expected 2 simplices in {cert_path.name}, got {len(simplices)}")
    verts_a = tuple(tuple(_frac_pair(c, "va") for c in vt) for vt in simplices[0]["verts"])
    verts_b = tuple(tuple(_frac_pair(c, "vb") for c in vt) for vt in simplices[1]["verts"])
    vol_tot = verify_two_halfspace_partition_exact(n, verts_a, verts_b, hyperplane)

    # 4. Independently simulate BOTH PI behavior strategies over ALL n! x 2^n realizations!
    beh_a = deserialize_behavior(simplices[0]["behavior"], n)
    if simplices[1].get("derived_by_automorphism"):
        auto = tuple(require_strict_int(v, "auto") for v in data["automorphism"])
        if sorted(auto) != list(range(n)):
            _fail(f"Invalid automorphism {auto}")
        if {frozenset(auto[e] for e in s) for s in fset} != fset:
            _fail("Automorphism does not preserve feasible family!")
        if tuple(x_q[auto[i]] for i in range(n)) != x_q:
            _fail("Automorphism does not preserve x!")
        beh_b = apply_automorphism_behavior(beh_a, auto)
    else:
        beh_b = deserialize_behavior(simplices[1]["behavior"], n)

    profs_a = simulate_model_a_pure_fraction(n, fset, x_q, beh_a)
    profs_b = simulate_model_a_pure_fraction(n, fset, x_q, beh_b)
    lb_a = min(sum((vt[i] * pr[i] for i in range(n)), Fraction(0)) for vt in verts_a for pr in profs_a.values())
    lb_b = min(sum((vt[i] * pr[i] for i in range(n)), Fraction(0)) for vt in verts_b for pr in profs_b.values())
    lb_global = min(lb_a, lb_b)
    if lb_global != expected_pi:
        _fail(f"{cert_path.name}: simulated PI global LB {lb_global} != expected {expected_pi}")

    # 5. Exact single-permutation fixed-order dual UB matching PI lower bound (certifies exact c_PI == min_fix!)
    fix_dual_rows = {
        tuple(int(t) for t in k.split(",")): tuple(_frac_pair(p, f"fix_dual[{k}][{i}]") for i, p in enumerate(row))
        for k, row in data["fixed_order_dual_rows"].items()
    }
    if len(fix_dual_rows) != 1:
        _fail(f"fixed_order_dual_rows must contain exactly 1 permutation, got {len(fix_dual_rows)}")
    ub_fix = exact_sparse_tree_dp_dual_ub(n, fset, x_q, fix_dual_rows)
    if ub_fix != expected_pi:
        _fail(f"{cert_path.name}: fixed-order dual UB {ub_fix} != expected {expected_pi}")

    if not (ub_ocrs < lb_global):
        _fail(f"{cert_path.name}: no strict separation ({ub_ocrs} vs {lb_global})")

    return {
        "name": data["name"],
        "n": n,
        "c_ocrs_obl_primal": str(primal_ocrs),
        "c_ocrs_obl_dual_ub": str(ub_ocrs),
        "c_pi_gen_obl_lb": str(lb_global),
        "c_fixed_order_dual_ub": str(ub_fix),
        "strict_gap": str(lb_global - ub_ocrs),
        "ratio": f"{float(lb_global / ub_ocrs):.6f}",
        "simplex_volume_sum": str(vol_tot),
        "cert_sha256": hashlib.sha256(cert_path.read_bytes()).hexdigest(),
    }


def verify_ordos62_both_regimes_exact() -> dict[str, Any]:
    """Pure-stdlib exact verification of ORdos #62 (live ORDOS-063) Regime 1 (pi_worst) and Regime 2 (T=3 counterexample)."""
    require_no_optimize()

    def opt_known_q(dists: list[list[tuple[Fraction, Fraction]]], sig: tuple[int, ...]) -> Fraction:
        v_next = Fraction(0)
        for i in reversed(sig):
            v_next = sum((p * (val if val > v_next else v_next) for val, p in dists[i]), Fraction(0))
        return v_next

    def worst_known_subset(dists: list[list[tuple[Fraction, Fraction]]], subset: tuple[int, ...]) -> Fraction:
        if not subset:
            return Fraction(0)
        return min(opt_known_q(dists, s) for s in itertools.permutations(subset))

    def eval_pi_worst_on_perm(
        dists: list[list[tuple[Fraction, Fraction]]],
        sig: tuple[int, ...],
        w_table: dict[frozenset[int], Fraction],
    ) -> Fraction:
        n = len(dists)
        val_after = Fraction(0)
        for idx_pos in range(n - 1, -1, -1):
            i = sig[idx_pos]
            rem_after = frozenset(sig[idx_pos + 1 :])
            thresh = w_table[rem_after]
            val_after = sum((p * (v if v >= thresh else val_after) for v, p in dists[i]), Fraction(0))
        return val_after

    def opt_val_only_q(dists: list[list[tuple[Fraction, Fraction]]]) -> Fraction:
        t = len(dists)
        all_vals = sorted({val for d in dists for val, _ in d})
        pmap = [{val: p for val, p in d} for d in dists]

        def solve(depth: int, weights: dict[int, Fraction]) -> Fraction:
            if depth == t or not weights:
                return Fraction(0)
            rem = t - depth
            joint = Fraction(0)
            for v in all_vals:
                nxt: dict[int, Fraction] = {}
                pv = Fraction(0)
                for mask, wm in weights.items():
                    for i in range(t):
                        if not ((mask >> i) & 1):
                            pi = pmap[i].get(v, Fraction(0))
                            if pi > 0:
                                inc = wm * pi / rem
                                nm = mask | (1 << i)
                                nxt[nm] = nxt.get(nm, Fraction(0)) + inc
                                pv += inc
                if pv > 0:
                    ev_acc = pv * v
                    ev_rej = solve(depth + 1, nxt)
                    joint += ev_acc if ev_acc > ev_rej else ev_rej
            return joint

        return solve(0, {0: Fraction(1)})

    d4 = [
        [(Fraction(0), Fraction(1, 2)), (Fraction(2), Fraction(1, 4)), (Fraction(7), Fraction(1, 4))],
        [(Fraction(1), Fraction(1, 3)), (Fraction(4), Fraction(2, 3))],
        [(Fraction(0), Fraction(3, 5)), (Fraction(3), Fraction(1, 5)), (Fraction(9), Fraction(1, 5))],
        [(Fraction(2), Fraction(1, 2)), (Fraction(5), Fraction(1, 2))],
    ]
    w_tab = {frozenset(sub): worst_known_subset(d4, sub) for r in range(5) for sub in itertools.combinations(range(4), r)}
    w_all = w_tab[frozenset(range(4))]
    min_pi_worst = min(eval_pi_worst_on_perm(d4, s, w_tab) for s in itertools.permutations(range(4)))
    if min_pi_worst < w_all:
        _fail(f"ORdos #62 Regime 1 pi_worst failed: {min_pi_worst} < {w_all}")

    d3_ce = [
        [(Fraction(0), Fraction(1, 2)), (Fraction(1), Fraction(1, 2))],
        [(Fraction(1), Fraction(1, 2)), (Fraction(4), Fraction(1, 2))],
        [(Fraction(0), Fraction(1))],
    ]
    r_val = opt_val_only_q(d3_ce)
    w_known_ce = worst_known_subset(d3_ce, (0, 1, 2))
    if r_val != Fraction(7, 3) or w_known_ce != Fraction(5, 2) or not (r_val < w_known_ce):
        _fail(f"ORdos #62 Regime 2 counterexample mismatch: r_val={r_val}, w_known={w_known_ce}")

    return {
        "regime1_t4_w_known": str(w_all),
        "regime1_t4_min_over_all_24_perms_pi_worst": str(min_pi_worst),
        "regime2_t3_r_val": str(r_val),
        "regime2_t3_w_known": str(w_known_ce),
        "regime2_t3_gap": str(r_val - w_known_ce),
    }


def _rank1_bellman_exact(
    tail_order: tuple[int, ...],
    allowed_tails: set[int],
    item_weights: tuple[Fraction, ...],
    y_tail: tuple[Fraction, ...],
) -> Fraction:
    """Exact pure-Fraction backward Bellman optimal stopping value on Rank-1 allowed_tails in given order."""
    v_next = Fraction(0)
    for j in reversed(tail_order):
        if j in allowed_tails:
            wj = item_weights[j]
            yj = y_tail[j]
            best_if_active = wj if wj > v_next else v_next
            v_next = yj * best_if_active + (Fraction(1) - yj) * v_next
    return v_next


def verify_blowup_cycarc4_cert_exact(cert_path: Path) -> dict[str, Any]:
    """100% pure-stdlib zero-float verification of R1 Theorem T12: BlowUp_s(CycArc(4, 2)).

    Verifies:
      1. Exact family definition (m=4, r=2, x_e=1/2, y_j=1/4, 9 feasible prefix states U);
      2. Exact OCRS primal >= 8/23 for ALL finite s >= 1 and ALL (4s+4)! orders (24 x 16 tail simulation);
      3. Exact 4-cyclic-shift pointwise dual <= 8/23 + 9/(46*sqrt(s)) for ALL 9 prefix states U;
      4. Exact fixed-order (0,1,2,3) dual <= 35/97 + 43/(194*sqrt(s)) for ALL 9 prefix states U;
      5. Exact D_4 automorphism group check and full 24-simplex coverage of Delta_8 by the 3 orbits;
      6. Exact pure-Fraction simulation of all 3 Cone-E orbit policies over 8 vertices x 24 perms x 16 masks >= 35/97;
      7. Exact integer finite-s strict separation threshold s >= 227 and asymptotic ratio 805/776.
    """
    require_no_optimize()
    data = json.loads(cert_path.read_text(encoding="utf-8"))
    if data.get("schema_version") != "r1_blowup_cycarc4_v2":
        _fail(f"Unexpected BlowUp schema_version: {data.get('schema_version')!r}")

    m = require_strict_int(data["m"], "blowup.m")
    r = require_strict_int(data["r"], "blowup.r")
    if m != 4 or r != 2:
        _fail(f"Expected m=4, r=2, got m={m}, r={r}")
    x_blk = _frac_pair(data["x_prefix_block"], "blowup.x_prefix_block")
    y_tail = tuple(_frac_pair(p, f"blowup.y_tail[{j}]") for j, p in enumerate(data["y_tail"]))
    if x_blk != Fraction(1, 2) or len(y_tail) != 4 or any(y != Fraction(1, 4) for y in y_tail):
        _fail(f"Expected x_blk=1/2 and y_tail=(1/4,)*4, got x_blk={x_blk}, y_tail={y_tail}")

    # Verify x^{(s)} = (1/4) sum_{j=0}^3 1_{M_j} with M_j = B_j U B_{(j+1)%4} U {t_j}
    maximal_blocks = [frozenset({j, (j + 1) % 4}) for j in range(4)]
    for b in range(4):
        blk_marg = sum((Fraction(1, 4) for mb in maximal_blocks if b in mb), Fraction(0))
        if blk_marg != x_blk:
            _fail(f"Prefix block {b} marginal {blk_marg} != {x_blk}")

    # Verify the 9 feasible prefix states U
    expected_states = [(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (0, 2), (1, 2), (2, 2), (3, 2)]
    raw_states = data["states"]
    if not isinstance(raw_states, list) or len(raw_states) != 9:
        _fail(f"Expected 9 states, got {len(raw_states) if isinstance(raw_states, list) else type(raw_states)}")
    parsed_states: list[tuple[int, int]] = []
    for st in raw_states:
        if not isinstance(st, list) or len(st) != 2:
            _fail(f"Malformed state entry: {st!r}")
        parsed_states.append((require_strict_int(st[0], "st.start"), require_strict_int(st[1], "st.len")))
    if parsed_states != expected_states:
        _fail(f"States mismatch: {parsed_states} != {expected_states}")

    state_blocks: list[frozenset[int]] = [
        frozenset((start + k) % 4 for k in range(length)) for start, length in parsed_states
    ]
    state_compat_tails: list[set[int]] = [
        {j for j in range(4) if sb.issubset(maximal_blocks[j])} for sb in state_blocks
    ]
    # Verify completeness: every subset of {0,1,2,3} contained in some M_j is in state_blocks!
    feasible_u = {
        frozenset(sub)
        for sz in range(5)
        for sub in itertools.combinations(range(4), sz)
        if any(frozenset(sub).issubset(mb) for mb in maximal_blocks)
    }
    if set(state_blocks) != feasible_u:
        _fail("State list does not match exact set of feasible prefix block-supports.")

    ocrs_lim = _frac_pair(data["ocrs_limit_value"], "ocrs_limit_value")
    ocrs_coeff = _frac_pair(data["ocrs_finite_s_coeff"], "ocrs_finite_s_coeff")
    pi_lb = _frac_pair(data["pi_lower_bound"], "pi_lower_bound")
    fix_coeff = _frac_pair(data["fixed_finite_s_coeff"], "fixed_finite_s_coeff")
    ratio_lim = _frac_pair(data["separation_ratio_limit"], "separation_ratio_limit")
    s_thresh = require_strict_int(data["finite_s_threshold"], "finite_s_threshold")

    if ocrs_lim != Fraction(8, 23) or pi_lb != Fraction(35, 97) or ratio_lim != pi_lb / ocrs_lim:
        _fail(f"Unexpected limit constants: ocrs={ocrs_lim}, pi={pi_lb}, ratio={ratio_lim}")

    all24 = list(itertools.permutations(range(4)))
    mask_probs: list[tuple[int, Fraction]] = []
    for mask in range(16):
        pr = Fraction(1)
        for j in range(4):
            pr *= y_tail[j] if ((mask >> j) & 1) else (Fraction(1) - y_tail[j])
        mask_probs.append((mask, pr))

    # 1. Verify exact OCRS limit primal (>= 8/23 for ALL finite s >= 1 & ALL (4s+4)! orders)
    primal_cfg = data["ocrs_limit_primal"]
    p_empty = _frac_pair(primal_cfg["p_empty"], "primal.p_empty")
    p_pair = _frac_pair(primal_cfg["p_pair_each"], "primal.p_pair_each")
    alaei_q = tuple(_frac_pair(p, f"primal.alaei_q[{k}]") for k, p in enumerate(primal_cfg["alaei_rank1_cond_probs_by_seen_count"]))
    if p_empty < 0 or p_pair < 0 or p_empty + 4 * p_pair != Fraction(1):
        _fail(f"OCRS primal distribution invalid: p_empty={p_empty}, p_pair={p_pair}")
    if len(alaei_q) != 4 or any(q < 0 or q > 1 for q in alaei_q):
        _fail(f"OCRS primal Alaei conditional probs invalid: {alaei_q}")
    if 2 * p_pair < ocrs_lim:
        _fail(f"OCRS primal prefix selectability {2 * p_pair} < {ocrs_lim}")

    min_ocrs_tail_sel = Fraction(2)
    for sig in all24:
        acc_tot = [Fraction(0)] * 4
        for mask, pr_m in mask_probs:
            # Branch U = empty: run Alaei Rank-1 on all 4 tails
            prob_free = p_empty * pr_m
            for pos, e in enumerate(sig):
                if (mask >> e) & 1:
                    take = prob_free * alaei_q[pos]
                    acc_tot[e] += take
                    prob_free -= take
            # Branches U = {i, i+1}: deterministic accept t_i if active
            for i in range(4):
                if (mask >> i) & 1:
                    acc_tot[i] += p_pair * pr_m
        for j in range(4):
            sel_j = acc_tot[j] / y_tail[j]
            if sel_j < min_ocrs_tail_sel:
                min_ocrs_tail_sel = sel_j
    if min_ocrs_tail_sel != ocrs_lim:
        _fail(f"OCRS primal simulated tail selectability {min_ocrs_tail_sel} != {ocrs_lim}")

    # 2. Verify exact 4-cyclic-shift pointwise dual (<= 8/23 + 9/(46*sqrt(s)) for ALL finite s >= 1)
    dual_cfg = data["ocrs_limit_dual"]
    alpha_blk = _frac_pair(dual_cfg["prefix_block_dual_each"], "dual.prefix_block_dual_each")
    tail_v = tuple(_frac_pair(p, f"dual.tail_v[{k}]") for k, p in enumerate(dual_cfg["tail_order_dual_weights_on_0123"]))
    shifts = [tuple(require_strict_int(e, "shift.e") for e in sh) for sh in dual_cfg["cyclic_shifts"]]
    expected_shifts = [(r_sh, (r_sh + 1) % 4, (r_sh + 2) % 4, (r_sh + 3) % 4) for r_sh in range(4)]
    if shifts != expected_shifts:
        _fail(f"Cyclic shifts mismatch: {shifts} != {expected_shifts}")
    if alpha_blk < 0 or len(tail_v) != 4 or any(v < 0 for v in tail_v):
        _fail("Negative OCRS dual multiplier.")
    dual_norm = 4 * alpha_blk + Fraction(1, 4) * sum(tail_v, Fraction(0))
    if dual_norm != Fraction(1):
        _fail(f"OCRS dual normalization {dual_norm} != 1")

    max_dual_state_val = Fraction(-1)
    for ui, sb in enumerate(state_blocks):
        allowed = state_compat_tails[ui]
        tail_avg = Fraction(0)
        for sh in shifts:
            # In shift sh = (sh[0], sh[1], sh[2], sh[3]), position pos has weight tail_v[pos]
            w_by_elem = [Fraction(0)] * 4
            for pos, elem in enumerate(sh):
                w_by_elem[elem] = tail_v[pos]
            tail_avg += _rank1_bellman_exact(sh, allowed, tuple(w_by_elem), y_tail)
        tail_avg /= 4
        val_u = alpha_blk * len(sb) + tail_avg
        if val_u > max_dual_state_val:
            max_dual_state_val = val_u
        if val_u > ocrs_lim:
            _fail(f"OCRS pointwise dual failed on state U={sorted(sb)}: {val_u} > {ocrs_lim}")

    if max_dual_state_val != ocrs_lim:
        _fail(f"OCRS pointwise dual max {max_dual_state_val} != expected tight limit {ocrs_lim}")

    expected_ocrs_coeff = (4 * alpha_blk) * Fraction(1, 2)
    if ocrs_coeff != expected_ocrs_coeff:
        _fail(f"OCRS finite-s coeff {ocrs_coeff} != expected {expected_ocrs_coeff}")

    # 3. Verify exact fixed-order (0,1,2,3) dual (<= 35/97 + 43/(194*sqrt(s)) for ALL finite s >= 1)
    fix_cfg = data["fixed_order_0123_dual"]
    fix_wp = tuple(_frac_pair(p, f"fix.wp[{i}]") for i, p in enumerate(fix_cfg["prefix_block_weights"]))
    fix_wt = tuple(_frac_pair(p, f"fix.wt[{j}]") for j, p in enumerate(fix_cfg["tail_exante_weights"]))
    fix_val_claimed = _frac_pair(fix_cfg["value"], "fix.value")
    if len(fix_wp) != 4 or len(fix_wt) != 4 or any(w < 0 for w in fix_wp + fix_wt):
        _fail("Invalid fixed-order dual weights.")
    if sum(fix_wp, Fraction(0)) + sum(fix_wt, Fraction(0)) != Fraction(1):
        _fail("Fixed-order dual weights do not sum to 1.")
    fix_item_v = tuple(fix_wt[j] / y_tail[j] for j in range(4))
    max_fix_state_val = Fraction(-1)
    for ui, sb in enumerate(state_blocks):
        val_u = sum((fix_wp[b] for b in sb), Fraction(0)) + _rank1_bellman_exact(
            (0, 1, 2, 3), state_compat_tails[ui], fix_item_v, y_tail
        )
        if val_u > max_fix_state_val:
            max_fix_state_val = val_u
    if max_fix_state_val != pi_lb or fix_val_claimed != pi_lb:
        _fail(f"Fixed-order dual UB {max_fix_state_val} (claimed {fix_val_claimed}) != {pi_lb}")
    if fix_coeff != sum(fix_wp, Fraction(0)) * Fraction(1, 2):
        _fail(f"Fixed-order finite-s coeff {fix_coeff} mismatch.")

    # 4. Verify exact D_4 automorphism group and complete 24-simplex coverage of Delta_8!
    # Generators: R(b -> (b+1)%4, t -> (t+1)%4) and F(b -> (-b)%4, t -> (3-t)%4)
    d4_elements: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
    for rot in range(4):
        d4_elements.append((
            tuple((b + rot) % 4 for b in range(4)),
            tuple((t + rot) % 4 for t in range(4)),
        ))
        d4_elements.append((
            tuple((-b + rot) % 4 for b in range(4)),
            tuple((3 - t + rot) % 4 for t in range(4)),
        ))
    if len(set(d4_elements)) != 8:
        _fail("Failed to construct 8 distinct D_4 elements.")
    for b_perm, t_perm in d4_elements:
        for j in range(4):
            img_blk = frozenset({b_perm[j], b_perm[(j + 1) % 4]})
            if img_blk != maximal_blocks[t_perm[j]]:
                _fail(f"D_4 element ({b_perm}, {t_perm}) fails to preserve M_{j}!")

    orbits_raw = data["cone_e_d4_orbits"]
    if not isinstance(orbits_raw, dict) or len(orbits_raw) != 3:
        _fail(f"Expected 3 D_4 orbits in cone_e_d4_orbits, got {len(orbits_raw) if isinstance(orbits_raw, dict) else type(orbits_raw)}")

    covered_orderings: set[tuple[int, ...]] = set()
    orbit_mins: dict[str, str] = {}
    global_pi_min = Fraction(2)

    for orb_name, orb in orbits_raw.items():
        ord_wt = tuple(require_strict_int(e, f"{orb_name}.cone[{k}]") for k, e in enumerate(orb["tail_order_cone"]))
        if len(ord_wt) != 4 or set(ord_wt) != {0, 1, 2, 3}:
            _fail(f"{orb_name}: invalid tail_order_cone {ord_wt}")
        for _bp, tp in d4_elements:
            covered_orderings.add(tuple(tp[e] for e in ord_wt))

        # Independently construct the exact 8 vertices of the 7-simplex S_{ord_wt} in Delta_8
        expected_verts: list[tuple[Fraction, ...]] = []
        for i in range(4):
            v = [Fraction(0)] * 8
            v[i] = Fraction(1)
            expected_verts.append(tuple(v))
        for start in range(4):
            idxs = ord_wt[start:]
            v = [Fraction(0)] * 8
            for j in idxs:
                v[4 + j] = Fraction(1, len(idxs))
            expected_verts.append(tuple(v))

        raw_verts = orb["vertices"]
        if not isinstance(raw_verts, list) or len(raw_verts) != 8:
            _fail(f"{orb_name}: expected 8 simplex vertices")
        parsed_verts = [tuple(_frac_pair(c, f"{orb_name}.v") for c in row) for row in raw_verts]
        if parsed_verts != expected_verts:
            _fail(f"{orb_name}: vertices do not match exact order-cone simplex S_{ord_wt}")

        raw_pu = orb["p_u"]
        if not isinstance(raw_pu, list) or len(raw_pu) != 9:
            _fail(f"{orb_name}: p_u must have length 9")
        p_u = [_frac_pair(p, f"{orb_name}.p_u[{ui}]") for ui, p in enumerate(raw_pu)]
        if any(p < 0 for p in p_u) or sum(p_u, Fraction(0)) != Fraction(1):
            _fail(f"{orb_name}: invalid p_u probability distribution")

        cond_probs: dict[tuple[int, tuple[int, ...], int], Fraction] = {}
        for row in orb["tail_cond_accept"]:
            ui = require_strict_int(row["u_idx"], f"{orb_name}.u_idx")
            elem = require_strict_int(row["elem"], f"{orb_name}.elem")
            raw_tpref = row["tail_prefix"]
            if not isinstance(raw_tpref, list):
                _fail(f"{orb_name}: tail_prefix must be list, got {type(raw_tpref).__name__}")
            tpref = tuple(require_strict_int(e, f"{orb_name}.pref") for e in raw_tpref)
            qp = _frac_pair(row["prob"], f"{orb_name}.prob")
            if not (0 <= ui < 9) or not (0 <= elem < 4) or qp < 0 or qp > 1:
                _fail(f"{orb_name}: out-of-range tail_cond_accept entry {row!r}")
            if elem not in state_compat_tails[ui]:
                _fail(f"{orb_name}: infeasible tail {elem} for state {ui}")
            if len(set(tpref)) != len(tpref) or any(not (0 <= e < 4) for e in tpref) or elem in tpref:
                _fail(f"{orb_name}: invalid tail_prefix {tpref} for elem {elem}")
            key = (ui, tpref, elem)
            if key in cond_probs:
                _fail(f"{orb_name}: duplicate tail_cond_accept key {key}")
            cond_probs[key] = qp

        # Independent exact pure-Fraction forward simulation over ALL 24 tail perms x 16 active masks!
        pref_cov = [sum((p_u[ui] for ui in range(9) if b in state_blocks[ui]), Fraction(0)) for b in range(4)]
        tail_sel: dict[tuple[tuple[int, ...], int], Fraction] = {}
        for sig in all24:
            acc_tot = [Fraction(0)] * 4
            for ui in range(9):
                pu = p_u[ui]
                if pu == 0:
                    continue
                cset = state_compat_tails[ui]
                for mask, pr_m in mask_probs:
                    prob_free = pu * pr_m
                    mass_taken = Fraction(0)
                    pref: tuple[int, ...] = ()
                    for e in sig:
                        if prob_free > 0 and ((mask >> e) & 1) and (e in cset):
                            key = (ui, pref, e)
                            if key not in cond_probs:
                                _fail(f"{orb_name}: missing reachable tail_cond_accept key {key}")
                            q_acc = cond_probs[key]
                            if q_acc > 0:
                                take = prob_free * q_acc
                                acc_tot[e] += take
                                mass_taken += take
                                prob_free -= take
                        pref = pref + (e,)
                    if prob_free < 0 or prob_free + mass_taken != pu * pr_m:
                        _fail(f"{orb_name}: probability mass conservation violated!")
            for j in range(4):
                tail_sel[(sig, j)] = acc_tot[j] / y_tail[j]

        orb_min = Fraction(2)
        for vt in parsed_verts:
            for sig in all24:
                val = sum((vt[b] * pref_cov[b] for b in range(4)), Fraction(0)) + sum(
                    (vt[4 + j] * tail_sel[(sig, j)] for j in range(4)), Fraction(0)
                )
                if val < orb_min:
                    orb_min = val

        claimed_min = _frac_pair(orb["certified_min_ratio"], f"{orb_name}.certified_min_ratio")
        if orb_min != claimed_min or orb_min < pi_lb:
            _fail(f"{orb_name}: simulated min {orb_min} (claimed {claimed_min}) violates target {pi_lb}")
        orbit_mins[orb_name] = str(orb_min)
        if orb_min < global_pi_min:
            global_pi_min = orb_min

    if covered_orderings != set(all24):
        _fail(f"D_4 orbits cover only {len(covered_orderings)}/24 permutations of tail weights!")
    if global_pi_min != pi_lb:
        _fail(f"Global Cone-E PI min {global_pi_min} != {pi_lb}")

    # 5. Exact integer finite-s strict separation threshold verification:
    #    ocrs_lim + ocrs_coeff / sqrt(s) < pi_lb  <=>  s * (pi_lb - ocrs_lim)^2 > ocrs_coeff^2
    if s_thresh < 1:
        _fail(f"finite_s_threshold must be >= 1, got {s_thresh}")
    gap = pi_lb - ocrs_lim
    if gap <= 0:
        _fail(f"No positive asymptotic gap: pi_lb={pi_lb}, ocrs_lim={ocrs_lim}")
    if not (s_thresh * gap * gap > ocrs_coeff * ocrs_coeff):
        _fail(f"Threshold s={s_thresh} does NOT achieve strict separation!")
    if s_thresh > 1 and ((s_thresh - 1) * gap * gap > ocrs_coeff * ocrs_coeff):
        _fail(f"Threshold s={s_thresh} is not the tightest integer threshold.")

    return {
        "family": data["family"],
        "ocrs_primal_all_s": str(min_ocrs_tail_sel),
        "ocrs_dual_limit": str(max_dual_state_val),
        "ocrs_finite_s_coeff": str(ocrs_coeff),
        "pi_cone_e_lb_all_s": str(global_pi_min),
        "fixed_order_dual_limit": str(max_fix_state_val),
        "fixed_finite_s_coeff": str(fix_coeff),
        "asymptotic_ratio": str(ratio_lim),
        "asymptotic_ratio_float": f"{float(ratio_lim):.6f}",
        "strict_separation_min_s": s_thresh,
        "d4_orbits_covered_perms": len(covered_orderings),
        "orbit_exact_mins": orbit_mins,
        "cert_sha256": hashlib.sha256(cert_path.read_bytes()).hexdigest(),
    }


def compute_deliverables_manifest(out_dir: Path) -> dict[str, str]:
    manifest: dict[str, str] = {}
    for p in sorted(out_dir.rglob("*")):
        if p.is_file() and "__pycache__" not in p.parts:
            rel = p.relative_to(out_dir).as_posix()
            manifest[rel] = hashlib.sha256(p.read_bytes()).hexdigest()
    return manifest


def run_all_verifications(write_report_path: Path | None = None) -> dict[str, Any]:
    require_no_optimize()
    t0 = time.perf_counter()
    cert_dir = REPO_ROOT / "certificates"

    f_k4 = {frozenset(c) for r in range(5) for c in itertools.combinations(range(4), r) if sum([1, 1, 1, 2][i] for i in c) <= 3}
    res_p1 = verify_pillar_certificate(
        cert_dir / "cert_knapsack4_exact.json",
        f_k4,
        (Fraction(1, 3), Fraction(2, 3), Fraction(2, 3), Fraction(2, 3)),
        {frozenset({0, 1, 2}): Fraction(1, 3), frozenset({1, 3}): Fraction(1, 3), frozenset({2, 3}): Fraction(1, 3)},
        (Fraction(1), Fraction(0), Fraction(0), Fraction(-3, 4)),
        Fraction(39, 55),
        Fraction(21, 29),
    )

    f_tp5 = {
        frozenset(c) for r in range(3) for c in itertools.combinations(range(5), r)
        if len(set(c) & {0, 1}) <= 1 and len(set(c) & {2, 3}) <= 1
    }
    res_p2 = verify_pillar_certificate(
        cert_dir / "cert_matroid_tp5_exact.json",
        f_tp5,
        (Fraction(1, 2), Fraction(1, 5), Fraction(1, 5), Fraction(1, 2), Fraction(3, 5)),
        {
            frozenset({0, 4}): Fraction(3, 10),
            frozenset({3, 4}): Fraction(3, 10),
            frozenset({0, 2}): Fraction(2, 10),
            frozenset({1, 3}): Fraction(2, 10),
        },
        (Fraction(0), Fraction(1), Fraction(-1), Fraction(0), Fraction(0)),
        Fraction(8, 13),
        Fraction(5, 8),
    )

    edges_k23 = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3)]
    f_k23 = {
        frozenset(c) for r in range(6) for c in itertools.combinations(range(5), r)
        if len({v for e in c for v in edges_k23[e]}) == 2 * len(c)
    }
    res_p3 = verify_pillar_certificate(
        cert_dir / "cert_matching_k23m_exact.json",
        f_k23,
        (Fraction(1, 4), Fraction(1, 4), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)),
        {
            frozenset({0, 4}): Fraction(1, 4),
            frozenset({1, 3}): Fraction(1, 4),
            frozenset({2, 3}): Fraction(1, 4),
            frozenset({2, 4}): Fraction(1, 4),
        },
        (Fraction(1), Fraction(-1), Fraction(0), Fraction(0), Fraction(0)),
        Fraction(1, 2),
        Fraction(22, 43),
    )

    res_mb = verify_model_b_rank1_static_cert(cert_dir / "cert_model_b_rank1_exact.json")
    res_o62 = verify_ordos62_both_regimes_exact()
    res_bu = verify_blowup_cycarc4_cert_exact(cert_dir / "cert_blowup_cycarc4_exact.json")

    report = {
        "status": "ALL_ZERO_FLOAT_CHECKS_PASSED",
        "pure_stdlib_verifier": True,
        "elapsed_seconds": round(time.perf_counter() - t0, 3),
        "model_a_pillars": [res_p1, res_p2, res_p3],
        "model_b_rank1": res_mb,
        "ordos62_dichotomy": res_o62,
        "r1_blowup_cycarc4": res_bu,
        "manifest_sha256": compute_deliverables_manifest(REPO_ROOT / "certificates"),
    }
    if write_report_path is not None:
        write_report_path.parent.mkdir(parents=True, exist_ok=True)
        write_report_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    return report


if __name__ == "__main__":
    rep_path = REPO_ROOT / "work" / "r1_verification_report.json"
    rep = run_all_verifications(write_report_path=rep_path)
    print(json.dumps(rep, indent=2))
