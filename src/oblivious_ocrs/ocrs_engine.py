"""Dual-implementation zero-float exact sequence-form engine for Oblivious-Order OCRS & Ex-Ante PI.

Supports BOTH reveal models (Rule 5 Definition-Fidelity):
  - Model A ("model_a"): full reveal (all n elements arrive in order sigma revealing (id, active_bit)).
  - Model B ("model_b"): active-only reveal (only active elements arrive in sigma-induced sub-order).

Independent dual-path verification:
  1. Sequence-form realization-plan LP (HiGHS proposal oracle -> exact Fraction primal lift +
     exact bottom-up tree-DP dual upper bound -> zero-float strong duality certification).
  2. Independent first-principles behavior-strategy simulator over all n! permutations x 2^n active sets.

Zero runtime `assert` statements; explicitly rejects Python `-O` / `PYTHONOPTIMIZE`.
"""
from __future__ import annotations

import hashlib
import json
import os
from dataclasses import dataclass
from fractions import Fraction
from itertools import permutations
from typing import Any, Mapping, Sequence

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix


def _fail(msg: str) -> None:
    raise RuntimeError(f"EXACT_ENGINE_FAILURE: {msg}")


def require_no_optimize() -> None:
    """Fail closed under Python -O / -OO / PYTHONOPTIMIZE."""
    env_opt = os.environ.get("PYTHONOPTIMIZE", "").strip()
    if (not __debug__) or (env_opt not in ("", "0")):
        _fail("Refusing to execute exact verifier under Python -O / PYTHONOPTIMIZE.")


def require_exact_fraction(val: Any, name: str) -> Fraction:
    """Accept strict int or Fraction; reject bool, float, and arbitrary types."""
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int) and not isinstance(val, bool):
        return Fraction(val)
    raise TypeError(f"{name} must be strict int or Fraction, got {type(val).__name__}")


def validate_downward_closed(n: int, feasible_sets: set[frozenset[int]]) -> None:
    """Verify F is a valid non-empty downward-closed subset family on {0, ..., n - 1}."""
    if not isinstance(n, int) or isinstance(n, bool) or n <= 0:
        raise ValueError(f"n must be positive strict int, got {n!r}")
    if frozenset() not in feasible_sets:
        raise ValueError("Feasible family must contain empty set.")
    for s in feasible_sets:
        for e in s:
            if not isinstance(e, int) or isinstance(e, bool) or not (0 <= e < n):
                raise ValueError(f"Invalid element {e!r} in feasible set {s}")
            if (s - {e}) not in feasible_sets:
                raise ValueError(f"Feasible family is NOT downward-closed: {s} in F but {s - {e}} not in F.")


def is_in_feasible_polytope_exact(
    n: int, feasible_sets: set[frozenset[int]], x: tuple[Fraction, ...]
) -> tuple[bool, dict[frozenset[int], Fraction] | None]:
    """Certify whether x lies in P_F = conv({1_I : I in F}) via exact rational convex combination."""
    validate_downward_closed(n, feasible_sets)
    if len(x) != n:
        raise ValueError(f"len(x)={len(x)} != n={n}")
    x_q = tuple(require_exact_fraction(v, f"x[{i}]") for i, v in enumerate(x))
    for i, xi in enumerate(x_q):
        if xi < 0 or xi > 1:
            return False, None
    f_list = sorted(feasible_sets, key=lambda s: (len(s), sorted(s)))
    m = len(f_list)
    a_eq = np.zeros((n + 1, m), dtype=float)
    b_eq = np.zeros(n + 1, dtype=float)
    for j, s in enumerate(f_list):
        a_eq[n, j] = 1.0
        for e in s:
            a_eq[e, j] = 1.0
    for i in range(n):
        b_eq[i] = float(x_q[i])
    b_eq[n] = 1.0
    res = linprog(np.zeros(m), A_eq=a_eq, b_eq=b_eq, bounds=[(0.0, 1.0)] * m, method="highs")
    if not res.success or res.x is None:
        return False, None
    # Lift active support via exact Gaussian elimination or limit_denominator
    supp = [j for j in range(m) if res.x[j] > 1e-11]
    cand = {f_list[j]: Fraction(float(res.x[j])).limit_denominator(10**6) for j in supp}
    tot = sum(cand.values(), Fraction(0))
    if tot > 0:
        cand = {s: w / tot for s, w in cand.items() if w > 0}
        if all(
            sum((w for s, w in cand.items() if i in s), Fraction(0)) == x_q[i] for i in range(n)
        ):
            return True, cand
    # Exact basis solve on active columns
    rows = [[Fraction(1) if i in f_list[j] else Fraction(0) for j in supp] for i in range(n)]
    rows.append([Fraction(1) for _ in supp])
    rhs = list(x_q) + [Fraction(1)]
    sol = _solve_overdetermined_exact_q(rows, rhs)
    if sol is not None and all(v >= 0 for v in sol) and sum(sol, Fraction(0)) == Fraction(1):
        out = {f_list[supp[k]]: sol[k] for k in range(len(supp)) if sol[k] > 0}
        if all(sum((w for s, w in out.items() if i in s), Fraction(0)) == x_q[i] for i in range(n)):
            return True, out
    return False, None


def _solve_overdetermined_exact_q(rows: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction] | None:
    """Solve linear system A w = b over Q via exact RREF (returns unique solution if full column rank)."""
    if not rows or not rows[0]:
        return None
    m_rows = len(rows)
    n_cols = len(rows[0])
    mat = [list(rows[r]) + [rhs[r]] for r in range(m_rows)]
    piv_row = 0
    piv_cols: list[int] = []
    for col in range(n_cols):
        found = None
        for r in range(piv_row, m_rows):
            if mat[r][col] != 0:
                found = r
                break
        if found is None:
            continue
        mat[piv_row], mat[found] = mat[found], mat[piv_row]
        pv = mat[piv_row][col]
        for c in range(col, n_cols + 1):
            mat[piv_row][c] /= pv
        for r in range(m_rows):
            if r != piv_row and mat[r][col] != 0:
                fac = mat[r][col]
                for c in range(col, n_cols + 1):
                    mat[r][c] -= fac * mat[piv_row][c]
        piv_cols.append(col)
        piv_row += 1
        if piv_row == m_rows:
            break
    for r in range(piv_row, m_rows):
        if mat[r][n_cols] != 0:
            return None
    if len(piv_cols) != n_cols:
        return None
    sol = [Fraction(0)] * n_cols
    for r, col in enumerate(piv_cols):
        sol[col] = mat[r][n_cols]
    return sol


@dataclass(frozen=True)
class SequenceFormModel:
    reveal_model: str  # "model_a" | "model_b"
    n: int
    feasible_sets: frozenset[frozenset[int]]
    x: tuple[Fraction, ...]
    nodes: tuple[tuple[Any, ...], ...]
    idx: dict[tuple[Any, ...], int]
    eq_rows: tuple[tuple[tuple[int, Fraction], ...], ...]
    perms: tuple[tuple[int, ...], ...]
    p_acc: dict[tuple[tuple[int, ...], int], dict[int, Fraction]]

    def model_digest(self) -> str:
        payload = {
            "reveal_model": self.reveal_model,
            "n": self.n,
            "feasible_sets": sorted(sorted(s) for s in self.feasible_sets),
            "x": [[v.numerator, v.denominator] for v in self.x],
        }
        raw = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
        return hashlib.sha256(raw).hexdigest()


def build_sequence_form_model_a(
    n: int, feasible_sets: set[frozenset[int]], x: tuple[Fraction, ...]
) -> SequenceFormModel:
    """Build exact Model-A (full-reveal) sequence-form tree and exact acceptance probability coefficients."""
    require_no_optimize()
    validate_downward_closed(n, feasible_sets)
    if len(x) != n:
        raise ValueError(f"len(x)={len(x)} != n={n}")
    x_q = tuple(require_exact_fraction(v, f"x[{i}]") for i, v in enumerate(x))
    for i, xi in enumerate(x_q):
        if xi <= 0 or xi > 1:
            raise ValueError(f"x[{i}] must lie in (0, 1], got {xi}")

    nodes: list[tuple[tuple[int, int, int], ...]] = [()]
    idx: dict[tuple[tuple[int, int, int], ...], int] = {(): 0}
    eq_rows: list[tuple[tuple[int, Fraction], ...]] = []

    head = 0
    while head < len(nodes):
        h = nodes[head]
        head += 1
        if len(h) == n:
            continue
        h_id = idx[h]
        used = {t[0] for t in h}
        acc = frozenset(t[0] for t in h if t[2] == 1)
        for e in range(n):
            if e in used:
                continue
            h0 = h + ((e, 0, 0),)
            if h0 not in idx:
                idx[h0] = len(nodes)
                nodes.append(h0)
                eq_rows.append(((idx[h0], Fraction(1)), (h_id, Fraction(-1))))
            if (acc | {e}) in feasible_sets:
                ha = h + ((e, 1, 1),)
                hr = h + ((e, 1, 0),)
                for nxt in (ha, hr):
                    if nxt not in idx:
                        idx[nxt] = len(nodes)
                        nodes.append(nxt)
                eq_rows.append(((idx[ha], Fraction(1)), (idx[hr], Fraction(1)), (h_id, Fraction(-1))))
            else:
                hr = h + ((e, 1, 0),)
                if hr not in idx:
                    idx[hr] = len(nodes)
                    nodes.append(hr)
                    eq_rows.append(((idx[hr], Fraction(1)), (h_id, Fraction(-1))))

    perms = tuple(permutations(range(n)))
    p_acc: dict[tuple[tuple[int, ...], int], dict[int, Fraction]] = {
        (sig, i): {} for sig in perms for i in range(n)
    }
    for vid, h in enumerate(nodes):
        if len(h) != n:
            continue
        sig = tuple(t[0] for t in h)
        p_nat = Fraction(1)
        for e, bit, _dec in h:
            p_nat *= x_q[e] if bit == 1 else (Fraction(1) - x_q[e])
        if p_nat == 0:
            continue
        for e, _bit, dec in h:
            if dec == 1:
                p_acc[(sig, e)][vid] = p_acc[(sig, e)].get(vid, Fraction(0)) + p_nat

    return SequenceFormModel(
        reveal_model="model_a",
        n=n,
        feasible_sets=frozenset(feasible_sets),
        x=x_q,
        nodes=tuple(nodes),
        idx=idx,
        eq_rows=tuple(eq_rows),
        perms=perms,
        p_acc=p_acc,
    )


def build_sequence_form_model_b(
    n: int, feasible_sets: set[frozenset[int]], x: tuple[Fraction, ...]
) -> SequenceFormModel:
    """Build exact Model-B (active-only reveal) sequence-form tree and exact acceptance coefficients.

    A history h = ((a_1, d_1), ..., (a_r, d_r)) records ONLY active elements revealed so far and
    decisions d_j in {0, 1}. Inactive elements are invisible to the algorithm.
    """
    require_no_optimize()
    validate_downward_closed(n, feasible_sets)
    if len(x) != n:
        raise ValueError(f"len(x)={len(x)} != n={n}")
    x_q = tuple(require_exact_fraction(v, f"x[{i}]") for i, v in enumerate(x))
    for i, xi in enumerate(x_q):
        if xi <= 0 or xi > 1:
            raise ValueError(f"x[{i}] must lie in (0, 1], got {xi}")

    nodes: list[tuple[tuple[int, int], ...]] = [()]
    idx: dict[tuple[tuple[int, int], ...], int] = {(): 0}
    eq_rows: list[tuple[tuple[int, Fraction], ...]] = []

    head = 0
    while head < len(nodes):
        h = nodes[head]
        head += 1
        if len(h) == n:
            continue
        h_id = idx[h]
        used = {t[0] for t in h}
        acc = frozenset(t[0] for t in h if t[1] == 1)
        for e in range(n):
            if e in used:
                continue
            if (acc | {e}) in feasible_sets:
                ha = h + ((e, 1),)
                hr = h + ((e, 0),)
                for nxt in (ha, hr):
                    if nxt not in idx:
                        idx[nxt] = len(nodes)
                        nodes.append(nxt)
                eq_rows.append(((idx[ha], Fraction(1)), (idx[hr], Fraction(1)), (h_id, Fraction(-1))))
            else:
                hr = h + ((e, 0),)
                if hr not in idx:
                    idx[hr] = len(nodes)
                    nodes.append(hr)
                    eq_rows.append(((idx[hr], Fraction(1)), (h_id, Fraction(-1))))

    perms = tuple(permutations(range(n)))
    p_acc: dict[tuple[tuple[int, ...], int], dict[int, Fraction]] = {
        (sig, i): {} for sig in perms for i in range(n)
    }
    # Precompute permutation positions for fast exact prefix-order filtering
    pos_in_sig = [{e: pos for pos, e in enumerate(sig)} for sig in perms]
    for vid, h in enumerate(nodes):
        if not h or h[-1][1] != 1:
            continue
        target_e = h[-1][0]
        seq_elems = [t[0] for t in h]
        active_set = set(seq_elems)
        p_active = Fraction(1)
        for e in seq_elems:
            p_active *= x_q[e]
        for s_idx, sig in enumerate(perms):
            pmap = pos_in_sig[s_idx]
            # Check strict increasing order in sig: a_1 <_sig ... <_sig a_{r-1} <_sig target_e
            valid_order = True
            for j in range(len(seq_elems) - 1):
                if pmap[seq_elems[j]] >= pmap[seq_elems[j + 1]]:
                    valid_order = False
                    break
            if not valid_order:
                continue
            # All elements strictly before target_e in sig not in active_set must be inactive
            p_inact = Fraction(1)
            t_pos = pmap[target_e]
            for pos in range(t_pos):
                u = sig[pos]
                if u not in active_set:
                    p_inact *= Fraction(1) - x_q[u]
            coeff = p_active * p_inact
            if coeff != 0:
                p_acc[(sig, target_e)][vid] = p_acc[(sig, target_e)].get(vid, Fraction(0)) + coeff

    return SequenceFormModel(
        reveal_model="model_b",
        n=n,
        feasible_sets=frozenset(feasible_sets),
        x=x_q,
        nodes=tuple(nodes),
        idx=idx,
        eq_rows=tuple(eq_rows),
        perms=perms,
        p_acc=p_acc,
    )


def extract_behavior_strategy(
    model: SequenceFormModel, r_exact: Sequence[Fraction]
) -> dict[tuple[tuple[Any, ...], int], Fraction]:
    """Extract exact conditional acceptance probabilities p(h, e) in [0, 1] from a realization plan R."""
    if len(r_exact) != len(model.nodes):
        _fail("Realization plan length mismatch.")
    beh: dict[tuple[tuple[Any, ...], int], Fraction] = {}
    for h_id, h in enumerate(model.nodes):
        if len(h) == model.n:
            continue
        used = {t[0] for t in h}
        r_par = r_exact[h_id]
        for e in range(model.n):
            if e in used:
                continue
            ha = h + ((e, 1, 1),) if model.reveal_model == "model_a" else h + ((e, 1),)
            if ha in model.idx:
                if r_par == 0:
                    beh[(h, e)] = Fraction(0)
                else:
                    p_acc_e = r_exact[model.idx[ha]] / r_par
                    if p_acc_e < 0 or p_acc_e > 1:
                        _fail(f"Invalid conditional acceptance prob {p_acc_e} at {(h, e)}")
                    beh[(h, e)] = p_acc_e
    return beh


def simulate_behavior_strategy_exact(
    model: SequenceFormModel,
    behavior: Mapping[tuple[tuple[Any, ...], int], Fraction],
) -> dict[tuple[tuple[int, ...], int], Fraction]:
    """Independent first-principles evaluator over ALL n! permutations x 2^n active subsets (zero sequence-form reuse)."""
    require_no_optimize()
    n = model.n
    x = model.x
    f_sets = model.feasible_sets
    out: dict[tuple[tuple[int, ...], int], Fraction] = {(sig, i): Fraction(0) for sig in model.perms for i in range(n)}

    # Precompute active-set probabilities P[R(x) = A]
    subset_probs: list[tuple[int, Fraction]] = []
    for mask in range(1 << n):
        pr = Fraction(1)
        for i in range(n):
            pr *= x[i] if (mask >> i) & 1 else (Fraction(1) - x[i])
        if pr != 0:
            subset_probs.append((mask, pr))

    for sig in model.perms:
        for mask, pr_a in subset_probs:
            # Distribution over (history, accepted_mask) -> prob
            dist: dict[tuple[tuple[Any, ...], int], Fraction] = {((), 0): pr_a}
            for e in sig:
                active = (mask >> e) & 1
                if model.reveal_model == "model_b" and active == 0:
                    continue
                nxt_dist: dict[tuple[tuple[Any, ...], int], Fraction] = {}
                for (h, acc_mask), p_state in dist.items():
                    if active == 0:
                        # Model A only
                        h0 = h + ((e, 0, 0),)
                        nxt_dist[(h0, acc_mask)] = nxt_dist.get((h0, acc_mask), Fraction(0)) + p_state
                    else:
                        acc_set = frozenset(i for i in range(n) if (acc_mask >> i) & 1)
                        if (acc_set | {e}) in f_sets:
                            p_yes = behavior[(h, e)]
                            p_no = Fraction(1) - p_yes
                            ha = h + ((e, 1, 1),) if model.reveal_model == "model_a" else h + ((e, 1),)
                            hr = h + ((e, 1, 0),) if model.reveal_model == "model_a" else h + ((e, 0),)
                            if p_yes > 0:
                                nxt_dist[(ha, acc_mask | (1 << e))] = (
                                    nxt_dist.get((ha, acc_mask | (1 << e)), Fraction(0)) + p_state * p_yes
                                )
                            if p_no > 0:
                                nxt_dist[(hr, acc_mask)] = nxt_dist.get((hr, acc_mask), Fraction(0)) + p_state * p_no
                        else:
                            hr = h + ((e, 1, 0),) if model.reveal_model == "model_a" else h + ((e, 0),)
                            nxt_dist[(hr, acc_mask)] = nxt_dist.get((hr, acc_mask), Fraction(0)) + p_state
                dist = nxt_dist
            for (_h, acc_mask), p_state in dist.items():
                for i in range(n):
                    if (acc_mask >> i) & 1:
                        out[(sig, i)] += p_state
    return out


def compute_exact_tree_dp_dual_ub(
    model: SequenceFormModel,
    ineq_rows: Sequence[tuple[Mapping[int, Fraction], Fraction]],
    lam_exact: Sequence[Fraction],
) -> Fraction:
    """Zero-float exact bottom-up tree-DP dual upper bound for BOTH Model A and Model B.

    Given any lam_k >= 0 normalized so sum_k lam_k * rhs_k == 1, returns exact Fraction V(())
    satisfying c <= V(()) for EVERY feasible realization plan R of `model`.
    """
    require_no_optimize()
    if len(lam_exact) != len(ineq_rows):
        _fail("Dual multiplier length mismatch.")
    norm = Fraction(0)
    for k, lk in enumerate(lam_exact):
        lk_q = require_exact_fraction(lk, f"lam[{k}]")
        if lk_q < 0:
            _fail(f"Negative dual multiplier lam[{k}]={lk_q}")
        norm += lk_q * ineq_rows[k][1]
    if norm != Fraction(1):
        _fail(f"Dual normalization sum(lam_k * rhs_k)={norm} != 1")

    num_r = len(model.nodes)
    alpha = [Fraction(0)] * num_r
    for k, (coeffs, _rhs) in enumerate(ineq_rows):
        lk = lam_exact[k]
        if lk == 0:
            continue
        for v, coef in coeffs.items():
            alpha[v] += lk * coef

    dp_val = [Fraction(0)] * num_r
    nodes = model.nodes
    idx = model.idx
    is_a = model.reveal_model == "model_a"
    for h_i in range(num_r - 1, -1, -1):
        h = nodes[h_i]
        total = alpha[h_i]
        if len(h) < model.n:
            used = {t[0] for t in h}
            for e in range(model.n):
                if e in used:
                    continue
                if is_a:
                    v0 = dp_val[idx[h + ((e, 0, 0),)]]
                    ha = h + ((e, 1, 1),)
                    hr = h + ((e, 1, 0),)
                    v1 = max(dp_val[idx[ha]], dp_val[idx[hr]]) if ha in idx else dp_val[idx[hr]]
                    total += v0 + v1
                else:
                    ha = h + ((e, 1),)
                    hr = h + ((e, 0),)
                    v1 = max(dp_val[idx[ha]], dp_val[idx[hr]]) if ha in idx else dp_val[idx[hr]]
                    total += v1
        dp_val[h_i] = total
    return dp_val[0]


@dataclass(frozen=True)
class ExactLPCertification:
    certified: bool
    c_primal: Fraction
    c_dual_ub: Fraction
    float_oracle_val: float
    r_exact: tuple[Fraction, ...]
    lam_exact: tuple[Fraction, ...]


def solve_sequence_lp_float(
    model: SequenceFormModel,
    ineq_rows: Sequence[tuple[Mapping[int, Fraction], Fraction]],
) -> tuple[float, np.ndarray, np.ndarray]:
    """Fast sparse HiGHS LP proposal oracle (returns float c, raw primal r, raw dual lambda >= 0)."""
    num_r = len(model.nodes)
    nvars = num_r + 1
    c_var = num_r
    eq_rows = model.eq_rows

    eq_r: list[int] = [0]
    eq_c: list[int] = [0]
    eq_v: list[float] = [1.0]
    b_eq = np.zeros(len(eq_rows) + 1, dtype=float)
    b_eq[0] = 1.0
    for r_i, terms in enumerate(eq_rows, start=1):
        for v, coef in terms:
            eq_r.append(r_i)
            eq_c.append(v)
            eq_v.append(float(coef))
    a_eq = csc_matrix((eq_v, (eq_r, eq_c)), shape=(len(eq_rows) + 1, nvars))

    ub_r: list[int] = []
    ub_c: list[int] = []
    ub_v: list[float] = []
    for k, (coeffs, rhs) in enumerate(ineq_rows):
        for v, coef in coeffs.items():
            ub_r.append(k)
            ub_c.append(v)
            ub_v.append(-float(coef))
        ub_r.append(k)
        ub_c.append(c_var)
        ub_v.append(float(rhs))
    a_ub = csc_matrix((ub_v, (ub_r, ub_c)), shape=(len(ineq_rows), nvars))
    b_ub = np.zeros(len(ineq_rows), dtype=float)

    obj = np.zeros(nvars, dtype=float)
    obj[c_var] = -1.0
    bounds = [(0.0, None)] * num_r + [(0.0, 1.0)]
    res = linprog(obj, A_ub=a_ub, b_ub=b_ub, A_eq=a_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success or res.x is None:
        _fail(f"HiGHS sparse LP failed: {res.message}")
    lam_raw = np.maximum(0.0, -np.asarray(res.ineqlin.marginals, dtype=float))
    return float(res.x[c_var]), np.asarray(res.x[:num_r], dtype=float), lam_raw


def verify_primal_realization_plan(
    model: SequenceFormModel,
    r_exact: Sequence[Fraction],
    ineq_rows: Sequence[tuple[Mapping[int, Fraction], Fraction]],
) -> Fraction:
    """Zero-float exact verification of sequence-form conservation + lower bound c_primal."""
    require_no_optimize()
    if len(r_exact) != len(model.nodes):
        _fail("r_exact length mismatch.")
    if r_exact[0] != Fraction(1):
        _fail(f"Root R[()]={r_exact[0]} != 1")
    for idx_v, rv in enumerate(r_exact):
        rv_q = require_exact_fraction(rv, f"r[{idx_v}]")
        if rv_q < 0:
            _fail(f"Negative realization weight r[{idx_v}]={rv_q}")
    for terms in model.eq_rows:
        s = sum((coef * r_exact[v] for v, coef in terms), Fraction(0))
        if s != 0:
            _fail(f"Sequence-form conservation violated: residual={s}")
    ratios = [
        sum((coef * r_exact[v] for v, coef in coeffs.items()), Fraction(0)) / rhs
        for coeffs, rhs in ineq_rows
    ]
    return min(ratios)


def lift_and_certify_lp(
    model: SequenceFormModel,
    ineq_rows: Sequence[tuple[Mapping[int, Fraction], Fraction]],
    *,
    max_dens: tuple[int, ...] = (10000, 1000000, 10**9),
    require_zero_gap: bool = False,
) -> ExactLPCertification:
    """Solve with sparse HiGHS proposal oracle and lift both primal & dual to certified exact Fractions."""
    require_no_optimize()
    c_flt, r_raw, lam_raw = solve_sequence_lp_float(model, ineq_rows)
    num_r = len(model.nodes)
    nodes = model.nodes
    idx = model.idx
    is_a = model.reveal_model == "model_a"

    best_primal = Fraction(-1)
    best_r: tuple[Fraction, ...] = ()
    best_dual = Fraction(2)
    best_lam: tuple[Fraction, ...] = ()

    for md in max_dens:
        # Lift primal top-down preserving exact sequence-form equalities
        r_ex = [Fraction(0)] * num_r
        r_ex[0] = Fraction(1)
        for h_i, h in enumerate(nodes):
            if len(h) == model.n:
                continue
            par = r_ex[h_i]
            used = {t[0] for t in h}
            for e in range(model.n):
                if e in used:
                    continue
                if is_a:
                    r_ex[idx[h + ((e, 0, 0),)]] = par
                    ha = h + ((e, 1, 1),)
                    hr = h + ((e, 1, 0),)
                else:
                    ha = h + ((e, 1),)
                    hr = h + ((e, 0),)
                if ha in idx:
                    if par == 0:
                        r_ex[idx[ha]] = Fraction(0)
                        r_ex[idx[hr]] = Fraction(0)
                    else:
                        pr = float(r_raw[idx[ha]]) / max(float(r_raw[h_i]), 1e-15)
                        pr = min(1.0, max(0.0, pr))
                        p_q = Fraction(pr).limit_denominator(md)
                        r_ex[idx[ha]] = par * p_q
                        r_ex[idx[hr]] = par * (Fraction(1) - p_q)
                else:
                    r_ex[idx[hr]] = par
        c_p = verify_primal_realization_plan(model, r_ex, ineq_rows)
        if c_p > best_primal:
            best_primal = c_p
            best_r = tuple(r_ex)

        # Lift dual multipliers >= 0 normalized so sum lam_k * rhs_k == 1
        lam_q = [Fraction(float(v)).limit_denominator(md) if float(v) > 1e-13 else Fraction(0) for v in lam_raw]
        norm = sum((lam_q[k] * ineq_rows[k][1] for k in range(len(ineq_rows))), Fraction(0))
        if norm > 0:
            lam_q = [v / norm for v in lam_q]
            c_d = compute_exact_tree_dp_dual_ub(model, ineq_rows, lam_q)
            if c_d < best_dual:
                best_dual = c_d
                best_lam = tuple(lam_q)
        if best_primal == best_dual:
            break

    # Final dyadic exact fallback if rational rounding left tiny gap
    if best_primal < best_dual:
        lam_dy = [Fraction(float(v)) if float(v) > 0.0 else Fraction(0) for v in lam_raw]
        norm_dy = sum((lam_dy[k] * ineq_rows[k][1] for k in range(len(ineq_rows))), Fraction(0))
        if norm_dy > 0:
            lam_dy = [v / norm_dy for v in lam_dy]
            c_d2 = compute_exact_tree_dp_dual_ub(model, ineq_rows, lam_dy)
            if c_d2 < best_dual:
                best_dual = c_d2
                best_lam = tuple(lam_dy)

    if best_primal > best_dual:
        _fail(f"Weak duality violated: primal={best_primal} > dual={best_dual}")
    certified = best_primal == best_dual
    if require_zero_gap and not certified:
        _fail(f"Nonzero duality gap: primal={best_primal} ({float(best_primal):.10f}) < dual={best_dual} ({float(best_dual):.10f})")

    return ExactLPCertification(
        certified=certified,
        c_primal=best_primal,
        c_dual_ub=best_dual,
        float_oracle_val=c_flt,
        r_exact=best_r,
        lam_exact=best_lam,
    )


def build_ocrs_oblivious_ineqs(model: SequenceFormModel) -> list[tuple[dict[int, Fraction], Fraction]]:
    return [(model.p_acc[(sig, i)], model.x[i]) for sig in model.perms for i in range(model.n)]


def build_ocrs_fixed_ineqs(
    model: SequenceFormModel, sig: tuple[int, ...]
) -> list[tuple[dict[int, Fraction], Fraction]]:
    return [(model.p_acc[(sig, i)], model.x[i]) for i in range(model.n)]


def build_rcrs_random_order_ineqs(model: SequenceFormModel) -> list[tuple[dict[int, Fraction], Fraction]]:
    """Uniform random arrival order RCRS: (1/n!) sum_sigma P[i acc | sigma] >= c * x_i."""
    inv_nfact = Fraction(1, len(model.perms))
    out: list[tuple[dict[int, Fraction], Fraction]] = []
    for i in range(model.n):
        comb: dict[int, Fraction] = {}
        for sig in model.perms:
            for v, coef in model.p_acc[(sig, i)].items():
                comb[v] = comb.get(v, Fraction(0)) + coef * inv_nfact
        out.append((comb, model.x[i]))
    return out


def build_pi_oblivious_ineqs(
    model: SequenceFormModel, weights: Sequence[Fraction]
) -> list[tuple[dict[int, Fraction], Fraction]]:
    """Oblivious-order Ex-Ante PI for Bernoulli weights w >= 0 (w^T x > 0)."""
    if len(weights) != model.n:
        raise ValueError("weights length mismatch")
    w_q = tuple(require_exact_fraction(v, f"weights[{i}]") for i, v in enumerate(weights))
    if any(wi < 0 for wi in w_q):
        raise ValueError("weights must be >= 0")
    denom = sum((w_q[i] * model.x[i] for i in range(model.n)), Fraction(0))
    if denom <= 0:
        raise ValueError("w^T x must be > 0")
    out: list[tuple[dict[int, Fraction], Fraction]] = []
    for sig in model.perms:
        comb: dict[int, Fraction] = {}
        for i in range(model.n):
            wi = w_q[i]
            if wi == 0:
                continue
            for v, coef in model.p_acc[(sig, i)].items():
                comb[v] = comb.get(v, Fraction(0)) + wi * coef
        out.append((comb, denom))
    return out


def dual_matrix_and_marginals(
    model: SequenceFormModel, lam_ocrs: Sequence[Fraction]
) -> tuple[list[list[Fraction]], tuple[Fraction, ...], int]:
    """Reshape oblivious OCRS dual lambda(sigma, i) into |S_n| x n matrix, compute w_marg, and exact rank."""
    n = model.n
    n_p = len(model.perms)
    mat = [[lam_ocrs[s_idx * n + i] for i in range(n)] for s_idx in range(n_p)]
    w_marg = tuple(sum((mat[s_idx][i] for s_idx in range(n_p)), Fraction(0)) for i in range(n))
    # Exact rank over Q via Gaussian elimination
    work = [list(row) for row in mat if any(v != 0 for v in row)]
    rank = 0
    for col in range(n):
        piv = None
        for r in range(rank, len(work)):
            if work[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        work[rank], work[piv] = work[piv], work[rank]
        pv = work[rank][col]
        for c in range(col, n):
            work[rank][c] /= pv
        for r in range(rank + 1, len(work)):
            if work[r][col] != 0:
                fac = work[r][col]
                for c in range(col, n):
                    work[r][c] -= fac * work[rank][c]
        rank += 1
    return mat, w_marg, rank
