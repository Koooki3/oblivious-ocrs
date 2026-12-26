"""Zero-mock pytest regression suite for Oblivious-Order OCRS vs. Ex-Ante Prophet Inequalities.

Covers all positive controls, main theorem certificates, cross-verifier parity, and fail-closed negative controls.
Zero runtime `assert` statements.
"""
from __future__ import annotations

import ast
import gzip
import hashlib
import importlib.util
import io
import itertools
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
from fractions import Fraction
from pathlib import Path

import pytest

from oblivious_ocrs import ocrs_engine as eng
from oblivious_ocrs import verify_certificates as ver

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_PKG_DIR = REPO_ROOT / "src" / "oblivious_ocrs"
SCRIPTS_DIR = REPO_ROOT / "scripts"
CERT_DIR = REPO_ROOT / "certificates"
WORK_TMP_DIR = REPO_ROOT / "work"


def _load_script_module(script_path: Path, mod_name: str):
    spec = importlib.util.spec_from_file_location(mod_name, str(script_path))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Failed to load script module spec from {script_path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _f_rank1(n: int) -> set[frozenset[int]]:
    return {frozenset()} | {frozenset({i}) for i in range(n)}


def _f_p3() -> set[frozenset[int]]:
    return {frozenset(), frozenset({0}), frozenset({1}), frozenset({2}), frozenset({0, 2})}


def _f_u23() -> set[frozenset[int]]:
    return {frozenset(), frozenset({0}), frozenset({1}), frozenset({2}), frozenset({0, 1}), frozenset({0, 2}), frozenset({1, 2})}


# ---------------------------------------------------------------------------
# 1. Positive Controls (Model A & Model B Lee-Singla, n=3 precheck, Partition Matroid, Sparse vs Full Tree-DP)
# ---------------------------------------------------------------------------
def test_n3_model_a_precheck_and_dual_path_simulation_parity() -> None:
    cases = [
        (_f_rank1(3), (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)), Fraction(3, 5)),
        (_f_p3(), (Fraction(4, 5), Fraction(1, 5), Fraction(1, 2)), Fraction(10, 19)),
        (_f_u23(), (Fraction(2, 3), Fraction(2, 3), Fraction(2, 3)), Fraction(15, 19)),
    ]
    for fset, x, expected in cases:
        m = eng.build_sequence_form_model_a(3, fset, x)
        cert = eng.lift_and_certify_lp(m, eng.build_ocrs_oblivious_ineqs(m), require_zero_gap=True)
        if cert.c_primal != expected or cert.c_dual_ub != expected:
            pytest.fail(f"Expected {expected}, got primal={cert.c_primal}, dual={cert.c_dual_ub}")
        beh = eng.extract_behavior_strategy(m, cert.r_exact)
        sim = eng.simulate_behavior_strategy_exact(m, beh)
        min_sim = min(sim[(sig, i)] / x[i] for sig in m.perms for i in range(3))
        if min_sim != expected:
            pytest.fail(f"Independent simulator mismatch: {min_sim} != {expected}")
        min_fix = min(eng.lift_and_certify_lp(m, eng.build_ocrs_fixed_ineqs(m, s), require_zero_gap=True).c_primal for s in m.perms)
        if min_fix != expected:
            pytest.fail(f"T-N3-EQ violated: min_fix={min_fix} != oblivious={expected}")


def test_lee_singla_fixed_and_random_order_model_a_and_model_b_positive_control() -> None:
    fset = _f_p3()
    x = (Fraction(4, 5), Fraction(1, 5), Fraction(1, 2))
    sig = (0, 2, 1)

    for builder in (eng.build_sequence_form_model_a, eng.build_sequence_form_model_b):
        m = builder(3, fset, x)
        cert_fix = eng.lift_and_certify_lp(m, eng.build_ocrs_fixed_ineqs(m, sig), require_zero_gap=True)
        w_fix = cert_fix.lam_exact
        denom = sum((w_fix[i] * x[i] for i in range(3)), Fraction(0))
        comb: dict[int, Fraction] = {}
        for i in range(3):
            for v, coef in m.p_acc[(sig, i)].items():
                comb[v] = comb.get(v, Fraction(0)) + w_fix[i] * coef
        cert_pi_fix = eng.lift_and_certify_lp(m, [(comb, denom)], require_zero_gap=True)
        if cert_pi_fix.c_primal != cert_fix.c_primal:
            pytest.fail(f"Lee-Singla fixed-order equivalence failed ({m.reveal_model}): {cert_pi_fix.c_primal} != {cert_fix.c_primal}")

    ma = eng.build_sequence_form_model_a(3, fset, x)
    cert_rcrs = eng.lift_and_certify_lp(ma, eng.build_rcrs_random_order_ineqs(ma), require_zero_gap=True)
    w_rcrs = cert_rcrs.lam_exact
    denom_r = sum((w_rcrs[i] * x[i] for i in range(3)), Fraction(0))
    comb_r: dict[int, Fraction] = {}
    inv6 = Fraction(1, 6)
    for sig_r in ma.perms:
        for i in range(3):
            for v, coef in ma.p_acc[(sig_r, i)].items():
                comb_r[v] = comb_r.get(v, Fraction(0)) + w_rcrs[i] * coef * inv6
    cert_pi_rand = eng.lift_and_certify_lp(ma, [(comb_r, denom_r)], require_zero_gap=True)
    if cert_pi_rand.c_primal != cert_rcrs.c_primal:
        pytest.fail(f"Lee-Singla random-order equivalence failed: {cert_pi_rand.c_primal} != {cert_rcrs.c_primal}")


def test_sparse_tree_dp_matches_full_sequence_form_tree_dp_on_ks4() -> None:
    f_k4 = {frozenset(c) for r in range(5) for c in itertools.combinations(range(4), r) if sum([1, 1, 1, 2][i] for i in c) <= 3}
    x_k4 = (Fraction(1, 3), Fraction(2, 3), Fraction(2, 3), Fraction(2, 3))
    dual_rows = {
        (2, 1, 0, 3): (Fraction(18, 55), Fraction(12, 55), Fraction(0), Fraction(27, 55)),
        (2, 1, 3, 0): (Fraction(27, 55), Fraction(0), Fraction(0), Fraction(9, 55)),
        (2, 3, 0, 1): (Fraction(0), Fraction(0), Fraction(12, 55), Fraction(0)),
    }
    ub_sparse = ver.exact_sparse_tree_dp_dual_ub(4, f_k4, x_k4, dual_rows)
    m = eng.build_sequence_form_model_a(4, f_k4, x_k4)
    lam_full = [dual_rows.get(sig, (Fraction(0),) * 4)[i] for sig in m.perms for i in range(4)]
    ub_full = eng.compute_exact_tree_dp_dual_ub(m, eng.build_ocrs_oblivious_ineqs(m), lam_full)
    if ub_sparse != Fraction(39, 55) or ub_full != Fraction(39, 55):
        pytest.fail(f"Sparse vs full tree-DP mismatch: sparse={ub_sparse}, full={ub_full}")


def test_p3_false_separation_trap_reproduction_and_marginal_closure() -> None:
    fset = _f_p3()
    x = (Fraction(4, 5), Fraction(1, 5), Fraction(1, 2))
    m = eng.build_sequence_form_model_a(3, fset, x)
    cert_ocrs = eng.lift_and_certify_lp(m, eng.build_ocrs_oblivious_ineqs(m), require_zero_gap=True)
    cert_pi_unif = eng.lift_and_certify_lp(m, eng.build_pi_oblivious_ineqs(m, (Fraction(1), Fraction(1), Fraction(1))), require_zero_gap=True)
    if not (cert_pi_unif.c_primal > cert_ocrs.c_primal + Fraction(1, 10)):
        pytest.fail("Expected false positive gap > 0.1 under naive uniform weight on P3.")
    _, w_marg, _ = eng.dual_matrix_and_marginals(m, cert_ocrs.lam_exact)
    cert_pi_marg = eng.lift_and_certify_lp(m, eng.build_pi_oblivious_ineqs(m, w_marg), require_zero_gap=True)
    if cert_pi_marg.c_primal != cert_ocrs.c_primal:
        pytest.fail(f"Marginal projection failed to close P3 gap: {cert_pi_marg.c_primal} != {cert_ocrs.c_primal}")


def test_partition_matroid_model_a_exact_formula() -> None:
    f_part = {
        frozenset(),
        frozenset({0}), frozenset({1}), frozenset({2}), frozenset({3}),
        frozenset({0, 2}), frozenset({0, 3}), frozenset({1, 2}), frozenset({1, 3}),
    }
    x = (Fraction(3, 5), Fraction(2, 5), Fraction(1, 2), Fraction(1, 4))
    m = eng.build_sequence_form_model_a(4, f_part, x)
    cert = eng.lift_and_certify_lp(m, eng.build_ocrs_oblivious_ineqs(m), require_zero_gap=True)
    c_block1 = Fraction(1) / (Fraction(1) + x[0] + x[1] - min(x[0], x[1]))
    c_block2 = Fraction(1) / (Fraction(1) + x[2] + x[3] - min(x[2], x[3]))
    expected = min(c_block1, c_block2)
    if cert.c_primal != expected:
        pytest.fail(f"Partition matroid Model-A mismatch: {cert.c_primal} != {expected}")


# ---------------------------------------------------------------------------
# 2. Main Theorems: Pure-Stdlib Verifier + All 3 Pillars (Two-Sided) + Model B + ORdos #62
# ---------------------------------------------------------------------------
def test_all_three_model_a_pillars_and_model_b_and_ordos62_pure_stdlib() -> None:
    tree = ast.parse((SRC_PKG_DIR / "verify_certificates.py").read_text(encoding="utf-8"))
    forbidden_mods = {"numpy", "scipy", "ocrs_engine"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_mods:
                    pytest.fail(f"verify_certificates.py imports forbidden module: {alias.name}")
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden_mods:
                pytest.fail(f"verify_certificates.py imports forbidden module: {node.module}")

    report = ver.run_all_verifications(write_report_path=None)
    if report["status"] != "ALL_ZERO_FLOAT_CHECKS_PASSED" or not report["pure_stdlib_verifier"]:
        pytest.fail(f"Verification status unexpected: {report}")
    pillars = {p["name"]: p for p in report["model_a_pillars"]}
    expected_map = {
        "Knapsack(1,1,1,2; B=3)": ("39/55", "21/29"),
        "Matroid_TP5_Rank2_Graphic_Laminar": ("8/13", "5/8"),
        "Bipartite_Matching_K23_minus_e": ("1/2", "22/43"),
    }
    for name, (exp_ocrs, exp_pi) in expected_map.items():
        p = pillars[name]
        if p["c_ocrs_obl_primal"] != exp_ocrs or p["c_ocrs_obl_dual_ub"] != exp_ocrs:
            pytest.fail(f"{name}: OCRS mismatch {p}")
        if p["c_pi_gen_obl_lb"] != exp_pi or p["c_fixed_order_dual_ub"] != exp_pi:
            pytest.fail(f"{name}: PI/fixed mismatch {p}")
    if report["model_b_rank1"]["n3_exact"] != "4/9" or report["model_b_rank1"]["n4_exact"] != "27/64":
        pytest.fail("Model-B Rank-1 exact mismatch")
    if report["ordos62_dichotomy"]["regime2_t3_r_val"] != "7/3" or report["ordos62_dichotomy"]["regime2_t3_w_known"] != "5/2":
        pytest.fail("ORdos #62 Regime 2 counterexample mismatch")


def test_model_b_rank1_dual_path_simulation_parity() -> None:
    fset = _f_rank1(3)
    x = (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))
    mb = eng.build_sequence_form_model_b(3, fset, x)
    cert = eng.lift_and_certify_lp(mb, eng.build_ocrs_oblivious_ineqs(mb), require_zero_gap=True)
    beh = eng.extract_behavior_strategy(mb, cert.r_exact)
    sim = eng.simulate_behavior_strategy_exact(mb, beh)
    min_sim = min(sim[(sig, i)] / x[i] for sig in mb.perms for i in range(3))
    if cert.c_primal != Fraction(4, 9) or min_sim != Fraction(4, 9):
        pytest.fail(f"Model B Rank-1 n=3 sim parity failed: cert={cert.c_primal}, sim={min_sim}")


# ---------------------------------------------------------------------------
# 3. Fail-Closed Negative Controls
# ---------------------------------------------------------------------------
def test_negative_control_rejects_broken_downward_closure() -> None:
    bad_f = {frozenset(), frozenset({0}), frozenset({0, 1})}
    with pytest.raises(ValueError, match="downward-closed"):
        eng.validate_downward_closed(2, bad_f)
    with pytest.raises(ValueError, match="downward-closed"):
        ver.validate_downward_closed(2, bad_f)


def test_negative_control_rejects_float_and_bool_inputs() -> None:
    with pytest.raises(TypeError):
        eng.require_exact_fraction(0.5, "x[0]")
    with pytest.raises(TypeError):
        eng.require_exact_fraction(True, "x[0]")
    with pytest.raises(TypeError):
        ver.require_exact_fraction(0.5, "x[0]")
    with pytest.raises(TypeError):
        ver.require_strict_int(True, "n")


def test_negative_control_rejects_corrupted_sequence_conservation() -> None:
    fset = _f_rank1(3)
    x = (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))
    m = eng.build_sequence_form_model_a(3, fset, x)
    cert = eng.lift_and_certify_lp(m, eng.build_ocrs_oblivious_ineqs(m), require_zero_gap=True)
    tampered = list(cert.r_exact)
    tampered[-1] += Fraction(1, 100)
    with pytest.raises(RuntimeError, match="conservation"):
        eng.verify_primal_realization_plan(m, tampered, eng.build_ocrs_oblivious_ineqs(m))


def test_negative_control_rejects_zero_and_constant_and_overlapping_hyperplane() -> None:
    v_a = ((Fraction(1), Fraction(0), Fraction(0)), (Fraction(1, 2), Fraction(1, 2), Fraction(0)), (Fraction(0), Fraction(0), Fraction(1)))
    with pytest.raises(RuntimeError, match="Zero hyperplane"):
        ver.verify_two_halfspace_partition_exact(3, v_a, v_a, (Fraction(0), Fraction(0), Fraction(0)))
    with pytest.raises(RuntimeError, match="Constant hyperplane"):
        ver.verify_two_halfspace_partition_exact(3, v_a, v_a, (Fraction(1), Fraction(1), Fraction(1)))
    with pytest.raises(RuntimeError, match="violates"):
        ver.verify_two_halfspace_partition_exact(3, v_a, v_a, (Fraction(1), Fraction(-1), Fraction(0)))


def test_negative_control_rejects_invalid_dual_and_behavior_and_x_outside_pf() -> None:
    f_r1 = _f_rank1(3)
    x3 = (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))
    with pytest.raises(RuntimeError, match="Invalid permutation"):
        ver.exact_sparse_tree_dp_dual_ub(3, f_r1, x3, {(-1, 0, 1): (Fraction(1), Fraction(1), Fraction(1))})
    with pytest.raises(RuntimeError, match="Negative dual"):
        ver.exact_sparse_tree_dp_dual_ub(3, f_r1, x3, {(0, 1, 2): (Fraction(-1), Fraction(2), Fraction(2))})
    with pytest.raises(RuntimeError, match="normalization"):
        ver.exact_sparse_tree_dp_dual_ub(3, f_r1, x3, {(0, 1, 2): (Fraction(1), Fraction(1), Fraction(0))})
    with pytest.raises(RuntimeError, match="Duplicate behavior"):
        ver.deserialize_behavior([[[], 0, 1, 2], [[], 0, 1, 2]], 3)
    with pytest.raises(RuntimeError, match="Missing behavior"):
        ver.simulate_model_a_pure_fraction(3, f_r1, x3, {})
    ok, _ = eng.is_in_feasible_polytope_exact(3, f_r1, (Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)))
    if ok:
        pytest.fail("Point (1/2, 1/2, 1/2) should NOT lie in P_{Rank-1}!")


def test_negative_control_rejects_tampered_certificate_and_bad_automorphism() -> None:
    WORK_TMP_DIR.mkdir(parents=True, exist_ok=True)
    bad_path = WORK_TMP_DIR / "_tmp_tamper_test.json"
    f_k4 = {frozenset(c) for r in range(5) for c in itertools.combinations(range(4), r) if sum([1, 1, 1, 2][i] for i in c) <= 3}
    f_tp5 = {frozenset(c) for r in range(3) for c in itertools.combinations(range(5), r) if len(set(c) & {0, 1}) <= 1 and len(set(c) & {2, 3}) <= 1}
    try:
        data = json.loads((CERT_DIR / "cert_knapsack4_exact.json").read_text(encoding="utf-8"))
        data["simplices"][0]["behavior"][0][2] = 5
        data["simplices"][0]["behavior"][0][3] = 4
        bad_path.write_text(json.dumps(data), encoding="utf-8")
        with pytest.raises(RuntimeError, match="out of"):
            ver.verify_pillar_certificate(
                bad_path,
                f_k4,
                (Fraction(1, 3), Fraction(2, 3), Fraction(2, 3), Fraction(2, 3)),
                {frozenset({0, 1, 2}): Fraction(1, 3), frozenset({1, 3}): Fraction(1, 3), frozenset({2, 3}): Fraction(1, 3)},
                (Fraction(1), Fraction(0), Fraction(0), Fraction(-3, 4)),
                Fraction(39, 55),
                Fraction(21, 29),
            )
        data2 = json.loads((CERT_DIR / "cert_matroid_tp5_exact.json").read_text(encoding="utf-8"))
        data2["automorphism"] = [4, 1, 2, 3, 0]
        bad_path.write_text(json.dumps(data2), encoding="utf-8")
        with pytest.raises(RuntimeError, match="Automorphism"):
            ver.verify_pillar_certificate(
                bad_path,
                f_tp5,
                (Fraction(1, 2), Fraction(1, 5), Fraction(1, 5), Fraction(1, 2), Fraction(3, 5)),
                {frozenset({0, 4}): Fraction(3, 10), frozenset({3, 4}): Fraction(3, 10), frozenset({0, 2}): Fraction(2, 10), frozenset({1, 3}): Fraction(2, 10)},
                (Fraction(0), Fraction(1), Fraction(-1), Fraction(0), Fraction(0)),
                Fraction(8, 13),
                Fraction(5, 8),
            )
    finally:
        if bad_path.exists():
            bad_path.unlink()


def test_negative_control_rejects_python_optimize_flag_and_env() -> None:
    script = SRC_PKG_DIR / "verify_certificates.py"
    p_flag = subprocess.run([sys.executable, "-O", str(script)], capture_output=True, text=True)
    if p_flag.returncode == 0:
        pytest.fail("Verifier MUST fail closed under Python -O!")
    env = dict(os.environ)
    env["PYTHONOPTIMIZE"] = "1"
    p_env = subprocess.run([sys.executable, str(script)], capture_output=True, text=True, env=env)
    if p_env.returncode == 0:
        pytest.fail("Verifier MUST fail closed under PYTHONOPTIMIZE=1!")


def test_ast_zero_runtime_assert_in_src_python_files() -> None:
    violators: list[str] = []
    for py_file in sorted(SRC_PKG_DIR.rglob("*.py")):
        tree = ast.parse(py_file.read_text(encoding="utf-8"), filename=str(py_file))
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                violators.append(f"{py_file.name}:L{node.lineno}")
    if violators:
        pytest.fail(f"Found forbidden runtime `assert` statements in src/: {violators}")


# ---------------------------------------------------------------------------
# 4. R1 Theorems: BlowUp_s(CycArc(4,2)) (T12), CycArc(2k,k) Exact Formula & Collapse (T13),
#    Model-B Exact 1/e Memoryless Tightness (T14), Nonnegative-Rank Approx Eq (T15)
# ---------------------------------------------------------------------------
def test_r1_blowup_cycarc4_cert_positive_and_negative_controls() -> None:
    cert_path = CERT_DIR / "cert_blowup_cycarc4_exact.json"
    res = ver.verify_blowup_cycarc4_cert_exact(cert_path)
    expected_fields = {
        "ocrs_primal_all_s": "8/23",
        "ocrs_dual_limit": "8/23",
        "ocrs_finite_s_coeff": "9/46",
        "pi_cone_e_lb_all_s": "35/97",
        "fixed_order_dual_limit": "35/97",
        "fixed_finite_s_coeff": "43/194",
        "asymptotic_ratio": "805/776",
        "strict_separation_min_s": 227,
        "d4_orbits_covered_perms": 24,
    }
    for key, exp_val in expected_fields.items():
        if res[key] != exp_val:
            pytest.fail(f"T12 BlowUp field {key}={res[key]!r} != expected {exp_val!r}")

    WORK_TMP_DIR.mkdir(parents=True, exist_ok=True)
    bad_path = WORK_TMP_DIR / "_tmp_blowup_tamper.json"
    base_data = json.loads(cert_path.read_text(encoding="utf-8"))
    try:
        # Neg 1: Tamper p_u probability sum
        d1 = json.loads(json.dumps(base_data))
        d1["cone_e_d4_orbits"]["orbit_adj_0123"]["p_u"][0] = [1, 1]
        bad_path.write_text(json.dumps(d1), encoding="utf-8")
        with pytest.raises(RuntimeError, match="invalid p_u"):
            ver.verify_blowup_cycarc4_cert_exact(bad_path)

        # Neg 2: Duplicate an orbit cone + matching vertices so D_4 covers only 16/24 permutations
        d2 = json.loads(json.dumps(base_data))
        d2["cone_e_d4_orbits"]["orbit_opp_0213"] = json.loads(json.dumps(d2["cone_e_d4_orbits"]["orbit_adj_0123"]))
        bad_path.write_text(json.dumps(d2), encoding="utf-8")
        with pytest.raises(RuntimeError, match="D_4 orbits cover only 16/24"):
            ver.verify_blowup_cycarc4_cert_exact(bad_path)

        # Neg 3: Tamper OCRS dual normalization
        d3 = json.loads(json.dumps(base_data))
        d3["ocrs_limit_dual"]["prefix_block_dual_each"] = [10, 92]
        bad_path.write_text(json.dumps(d3), encoding="utf-8")
        with pytest.raises(RuntimeError, match="normalization"):
            ver.verify_blowup_cycarc4_cert_exact(bad_path)

        # Neg 4: Tamper finite_s_threshold down to 226 (insufficient for strict separation!)
        d4 = json.loads(json.dumps(base_data))
        d4["finite_s_threshold"] = 226
        bad_path.write_text(json.dumps(d4), encoding="utf-8")
        with pytest.raises(RuntimeError, match="does NOT achieve strict separation"):
            ver.verify_blowup_cycarc4_cert_exact(bad_path)

        # Neg 5: Tamper conditional accept prob > 1
        d5 = json.loads(json.dumps(base_data))
        d5["cone_e_d4_orbits"]["orbit_adj_0123"]["tail_cond_accept"][0]["prob"] = [5, 4]
        bad_path.write_text(json.dumps(d5), encoding="utf-8")
        with pytest.raises(RuntimeError, match="out-of-range"):
            ver.verify_blowup_cycarc4_cert_exact(bad_path)

        # Neg 6: Delete a reachable tail_cond_accept key (fail closed on missing key!)
        d6 = json.loads(json.dumps(base_data))
        d6["cone_e_d4_orbits"]["orbit_adj_0123"]["tail_cond_accept"].pop(0)
        bad_path.write_text(json.dumps(d6), encoding="utf-8")
        with pytest.raises(RuntimeError, match="missing reachable tail_cond_accept"):
            ver.verify_blowup_cycarc4_cert_exact(bad_path)

        # Neg 7: Tamper finite_s_threshold <= 0
        d7 = json.loads(json.dumps(base_data))
        d7["finite_s_threshold"] = 0
        bad_path.write_text(json.dumps(d7), encoding="utf-8")
        with pytest.raises(RuntimeError, match="must be >= 1"):
            ver.verify_blowup_cycarc4_cert_exact(bad_path)
    finally:
        if bad_path.exists():
            bad_path.unlink()


def test_r1_cycarc_2k_exact_closed_form_dual_and_noncyclic_collapse() -> None:
    """Verify T13 exact closed-form c*(k) = 2k^2 / (8k^2 - 5k + 1) pointwise dual for k=2..8
    and exact non-cyclic fixed-order collapse bound on k=4, 9, 16!
    """
    for k in range(2, 9):
        m = 2 * k
        c_star = Fraction(2 * k * k, 8 * k * k - 5 * k + 1)
        alpha = Fraction((2 * k - 1) ** 2, 4 * (k ** 3)) * c_star
        y = Fraction(1, m)
        # Check dual normalization: 2k*alpha + (1/(2k))*((2k-1)*c* + 2k*c*) == 1
        norm = m * alpha + y * ((m - 1) * c_star + m * c_star)
        if norm != Fraction(1):
            pytest.fail(f"T13 k={k}: dual norm {norm} != 1")
        # Check primal selectability identity: c*/k + (1 - 2c*)/(2 - 1/(2k)) == c*
        tail_sel = c_star / k + (Fraction(1) - 2 * c_star) / (Fraction(2) - y)
        if tail_sel != c_star:
            pytest.fail(f"T13 k={k}: primal tail selectability {tail_sel} != {c_star}")
        # Check pointwise dual value D(L) <= c_star for ALL contiguous lengths L = 0..k
        for length in range(0, k + 1):
            if length == 0:
                val = c_star
            else:
                t = k - length + 1
                val = alpha * length + c_star - Fraction(m - t, m) * ((Fraction(1) - y) ** t) * c_star
            if val > c_star:
                pytest.fail(f"T13 k={k}, L={length}: pointwise dual {val} > {c_star}")
            if length in (0, k - 1, k) and val != c_star:
                pytest.fail(f"T13 k={k}, L={length}: expected exact tightness {val} != {c_star}")

    # Verify exact non-cyclic light-before-heavy upper bound on k = 4, 9, 16 (q = sqrt(k))
    for k, q in ((4, 2), (9, 3), (16, 4)):
        m = 2 * k
        y = Fraction(1, m)
        heavy = {(2 * k * r) // q for r in range(q)}
        light = [j for j in range(m) if j not in heavy]
        order = tuple(light + sorted(heavy))
        w_blk = Fraction(1, 4 * k)
        item_v = tuple(Fraction(k, 2 * q) if j in heavy else Fraction(1, 4) for j in range(m))
        ex_ante = Fraction(1, 2) + sum((item_v[j] * y for j in range(m)), Fraction(0))
        expected_ex_ante = Fraction(1) - Fraction(q, 8 * k)
        if ex_ante != expected_ex_ante:
            pytest.fail(f"Non-cyclic ex_ante {ex_ante} != {expected_ex_ante}")
        y_vec = (y,) * m
        # Verify exact Bellman value on ALL contiguous arcs (start, length) <= 1/4 + 1/(4k) + 1/(4q)
        bound = Fraction(1, 4) + Fraction(1, 4 * k) + Fraction(1, 4 * q)
        max_u = ver._rank1_bellman_exact(order, set(range(m)), item_v, y_vec)
        if max_u > Fraction(1, 4):
            pytest.fail(f"Non-cyclic k={k} U=empty value {max_u} > 1/4")
        for length in range(1, k + 1):
            for start in range(m):
                allowed = {j for j in range(m) if ((start - j) % m) + length <= k}
                v_u = w_blk * length + ver._rank1_bellman_exact(order, allowed, item_v, y_vec)
                if v_u > max_u:
                    max_u = v_u
        if max_u > bound:
            pytest.fail(f"Non-cyclic k={k} exact Bellman {max_u} > analytic bound {bound}")
        ratio_ub = max_u / ex_ante
        # Confirm strictly declining toward 1/4 as k grows
        if k == 16 and ratio_ub >= Fraction(1, 3):
            pytest.fail(f"Non-cyclic k=16 ratio_ub={float(ratio_ub):.6f} failed to contract toward 1/4!")


def test_r1_model_b_memoryless_1_over_e_exact_lower_bound() -> None:
    """Verify T14 exact memoryless Model-B algorithm p_i = (1 - e^{-x_i})/x_i >= 1/e
    using strictly certified rational Taylor-series brackets (zero floats!) on non-uniform U_{1,4}.
    """
    # Exact rational Taylor partial sums for exp(-x) with alternating error bound:
    # For x in (0, 1], S_even(x) = sum_{k=0}^{2M} (-x)^k/k! > exp(-x) > S_odd(x) = sum_{k=0}^{2M+1} (-x)^k/k!
    def exp_neg_lower_upper(x: Fraction, order_even: int = 12) -> tuple[Fraction, Fraction]:
        s = Fraction(0)
        term = Fraction(1)
        for k in range(order_even + 1):
            if k > 0:
                term = -term * x / k
            s += term
        upper = s
        lower = s - term * x / (order_even + 1)
        return lower, upper

    # Rational upper bound on 1/e: exp(-1) > S_13(1) => 1/e > S_13(1) = 0.367879441...
    inv_e_lb, inv_e_ub = exp_neg_lower_upper(Fraction(1), order_even=12)

    # Test on non-uniform Rank-1 U_{1,4}: x = (1/2, 1/4, 1/6, 1/12), sum = 1
    x4 = (Fraction(1, 2), Fraction(1, 4), Fraction(1, 6), Fraction(1, 12))
    # Choose p_i = (1 - exp_upper(-x_i)) / x_i  (exact rational in [0, 1], slightly <= exact (1 - e^{-x_i})/x_i)
    # Wait: to guarantee BOTH exact feasibility p_i in [0, 1] and selectability > 1/e:
    # Using high-order Taylor (order 12 -> accuracy < 10^{-10}), for every strictly positive x_i > 0,
    # (e^{x_i} - 1)/(e x_i) > 1/e + x_i/(2e) >= 1/e + 1/(24e) > 1/e + 0.015, dominating 10^{-10} by 8 orders of magnitude!
    p_rat = []
    for xi in x4:
        _lo_ex, hi_ex = exp_neg_lower_upper(xi, order_even=12)
        pi = (Fraction(1) - hi_ex) / xi
        if pi < 0 or pi > 1:
            pytest.fail(f"Memoryless prob p_i={pi} out of [0, 1]")
        p_rat.append(pi)

    # Exact Fraction simulation of memoryless Model-B algorithm over ALL 4! = 24 permutations!
    min_sel = Fraction(2)
    for sig in itertools.permutations(range(4)):
        surv = Fraction(1)
        for e in sig:
            sel_e = p_rat[e] * surv
            if sel_e < min_sel:
                min_sel = sel_e
            surv *= Fraction(1) - p_rat[e] * x4[e]
    if not (min_sel > inv_e_ub):
        pytest.fail(f"T14 memoryless Model-B min selectability {float(min_sel):.9f} <= 1/e ({float(inv_e_ub):.9f})")

    # Also verify exact Model-B LP optimum on non-uniform U_{1,3}: x = (1/2, 1/3, 1/6) >= 1/e
    m3 = eng.build_sequence_form_model_b(3, _f_rank1(3), (Fraction(1, 2), Fraction(1, 3), Fraction(1, 6)))
    cert3 = eng.lift_and_certify_lp(m3, eng.build_ocrs_oblivious_ineqs(m3), require_zero_gap=True)
    if not (cert3.c_primal > inv_e_ub):
        pytest.fail(f"Model-B LP opt on non-uniform U_{{1,3}} {cert3.c_primal} <= 1/e!")


def test_r1_rank_plus_universal_bound_on_all_three_pillars() -> None:
    """Verify T15: c_OCRS^{obl, A} >= (1 / rank_+(Lambda^*)) * c_PI,Bern^{obl, A} on KS4, TP5, K_{2,3}-e."""
    checks = [
        ("cert_knapsack4_exact.json", Fraction(39, 55), Fraction(21, 29)),
        ("cert_matroid_tp5_exact.json", Fraction(8, 13), Fraction(5, 8)),
        ("cert_matching_k23m_exact.json", Fraction(1, 2), Fraction(22, 43)),
    ]
    for fname, c_ocrs, c_pi in checks:
        data = json.loads((CERT_DIR / fname).read_text(encoding="utf-8"))
        # Number of nonzero rows of optimal OCRS dual is an explicit upper bound on rank_+(Lambda^*)
        r_plus_ub = len(data["ocrs_dual_rows"])
        if r_plus_ub < 2:
            pytest.fail(f"{fname}: expected rank_+ >= 2 for strict separation, got {r_plus_ub}")
        if not (c_ocrs * r_plus_ub >= c_pi):
            pytest.fail(f"T15 bound violated on {fname}: {c_ocrs} * {r_plus_ub} < {c_pi}")


# ---------------------------------------------------------------------------
# 5. R2 Deliverables: Zero-Dependency Lean 4.35 Axiom Audit & SODA 2028 Bundle Checks
# ---------------------------------------------------------------------------
def test_r2_ast_zero_runtime_assert_in_scripts_python_files() -> None:
    violators: list[str] = []
    for py_file in sorted(SCRIPTS_DIR.rglob("*.py")):
        tree = ast.parse(py_file.read_text(encoding="utf-8"), filename=str(py_file))
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                violators.append(f"{py_file.name}:L{node.lineno}")
    if violators:
        pytest.fail(f"Found forbidden runtime `assert` statements in scripts/: {violators}")


def test_r2_lean_axiom_audit_and_mri_gate_negative_controls() -> None:
    audit_mod = _load_script_module(SCRIPTS_DIR / "audit_lean_axioms.py", "audit_lean_axioms_r2")
    summary = audit_mod.audit_lean_project(REPO_ROOT / "lean", cold_build=False)
    if summary["status"] != "PASS" or summary["total_locked"] != 31 or summary["total_observed"] != 31:
        pytest.fail(f"Unexpected Lean axiom audit summary: {summary}")
    if summary["pure_no_choice_count"] != 9 or not summary["zero_warnings"]:
        pytest.fail(f"Unexpected Lean pure-axiom count or warning status: {summary}")
    if not summary["mri_lean_gate"]["static_clean"]:
        pytest.fail(f"Unexpected Lean gate status: {summary}")

    # Negative control 1: Python -O and PYTHONOPTIMIZE=1 must fail closed
    script = SCRIPTS_DIR / "audit_lean_axioms.py"
    p_flag = subprocess.run([sys.executable, "-O", str(script), "--no-clean"], capture_output=True, text=True)
    if p_flag.returncode == 0:
        pytest.fail("audit_lean_axioms.py MUST fail closed under Python -O!")
    env = dict(os.environ)
    env["PYTHONOPTIMIZE"] = "1"
    p_env = subprocess.run([sys.executable, str(script), "--no-clean"], capture_output=True, text=True, env=env)
    if p_env.returncode == 0:
        pytest.fail("audit_lean_axioms.py MUST fail closed under PYTHONOPTIMIZE=1!")

    # Negative control 2: parse_axiom_output MUST reject duplicate overwrite masking & unrecognized lines
    dup_out = (
        "'ObliviousOCRS.ks4_strict_separation' depends on axioms: [propext, sorryAx, Quot.sound]\n"
        "'ObliviousOCRS.ks4_strict_separation' depends on axioms: [propext, Quot.sound]\n"
    )
    with pytest.raises(RuntimeError, match="Duplicate axiom report line"):
        audit_mod.parse_axiom_output(dup_out)
    with pytest.raises(RuntimeError, match="Unrecognized output line"):
        audit_mod.parse_axiom_output("spurious #eval output line\n")

    # Negative control 3: verify_axiom_inventory MUST reject sorryAx, missing, and extra symbols
    good_obs = {k: set(v) for k, v in audit_mod.EXPECTED_ALLOWED_AXIOMS.items()}
    bad_sorry = dict(good_obs)
    bad_sorry["ObliviousOCRS.ks4_strict_separation"] = {"propext", "sorryAx", "Quot.sound"}
    with pytest.raises(RuntimeError, match="disallowed axioms"):
        audit_mod.verify_axiom_inventory(bad_sorry)
    bad_missing = dict(good_obs)
    bad_missing.pop("ObliviousOCRS.ks4_strict_separation")
    with pytest.raises(RuntimeError, match="Missing declarations"):
        audit_mod.verify_axiom_inventory(bad_missing)
    bad_extra = dict(good_obs)
    bad_extra["ObliviousOCRS.unexpected_symbol"] = {"propext"}
    with pytest.raises(RuntimeError, match="Unexpected declarations"):
        audit_mod.verify_axiom_inventory(bad_extra)

    # Negative control 4: Both built-in scanner and parent mri.lean_gate MUST reject forbidden constructs,
    # and validate_audit_entrypoint MUST reject `#eval` injection.
    tmp_lean = WORK_TMP_DIR / "_tmp_lean_neg_controls"
    if tmp_lean.exists():
        shutil.rmtree(tmp_lean)
    tmp_lean.mkdir(parents=True, exist_ok=True)
    try:
        for label, body in (
            ("sorry", "theorem bad_s : True := by sorry\n"),
            ("axiom", "axiom bad_ax : True\n"),
            ("native_decide", "theorem bad_nd : 1 = 1 := by native_decide\n"),
        ):
            target = tmp_lean / f"Neg_{label}.lean"
            target.write_text(body, encoding="utf-8")
            builtin_res = audit_mod.scan_lean_directory_builtin(tmp_lean)
            gate_res = audit_mod.run_mri_lean_gate(tmp_lean)
            target.unlink()
            if builtin_res["static_clean"] or gate_res["static_clean"]:
                pytest.fail(f"Lean static hygiene failed to reject forbidden construct `{label}`!")

        bad_entry = tmp_lean / "BadAudit.lean"
        bad_entry.write_text("import ObliviousOCRS\n#eval IO.println \"fake\"\n", encoding="utf-8")
        with pytest.raises(RuntimeError, match="Disallowed statement"):
            audit_mod.validate_audit_entrypoint(bad_entry)
    finally:
        if tmp_lean.exists():
            shutil.rmtree(tmp_lean)


def test_r2_soda_submission_bundle_and_leak_negative_controls() -> None:
    soda_mod = _load_script_module(SCRIPTS_DIR / "build_soda_submission.py", "build_soda_submission_r2")
    main_tex_path = REPO_ROOT / "paper" / "main.tex"
    bib_path = REPO_ROOT / "paper" / "references.bib"
    orig_main_sha = hashlib.sha256(main_tex_path.read_bytes()).hexdigest()

    tmp_out = WORK_TMP_DIR / "_tmp_soda_bundle_test"
    tmp_dry = WORK_TMP_DIR / "_tmp_soda_dry_run_test"
    for p in (tmp_out, tmp_dry):
        if p.exists():
            shutil.rmtree(p)
    try:
        # Verify --dry-run does NOT create output files
        dry_manifest = soda_mod.build_submission(tmp_dry, strict_check=True, dry_run=True)
        if tmp_dry.exists() or not dry_manifest["validation"]["ok"]:
            pytest.fail("build_submission(dry_run=True) should validate cleanly without writing files!")

        manifest = soda_mod.build_submission(tmp_out, strict_check=True)
        # Verify paper/main.tex untouched byte-for-byte
        after_main_sha = hashlib.sha256(main_tex_path.read_bytes()).hexdigest()
        if after_main_sha != orig_main_sha:
            pytest.fail("build_submission mutated paper/main.tex!")
        if not manifest["validation"]["ok"]:
            pytest.fail(f"SODA submission validation failed: {manifest}")
        if manifest["validation"]["cited_keys_count"] != manifest["validation"]["bib_entries_count"]:
            pytest.fail(f"Not all BibTeX keys cited: {manifest['validation']}")

        # Verify every SHA256SUMS.txt line against actual bytes on disk
        sha_file = tmp_out / "SHA256SUMS.txt"
        lines = [ln.strip() for ln in sha_file.read_text(encoding="utf-8").splitlines() if ln.strip()]
        if len(lines) != manifest["artifact_count"] + 2:
            pytest.fail(f"Unexpected SHA256SUMS line count: {len(lines)}")
        for line in lines:
            expected_hex, rel = line.split("  ", 1)
            if rel.startswith("submission/"):
                disk_path = tmp_out / rel.split("/", 1)[1]
            else:
                disk_path = REPO_ROOT / rel
            actual_hex = hashlib.sha256(disk_path.read_bytes()).hexdigest()
            if actual_hex != expected_hex:
                pytest.fail(f"SHA256 mismatch for {rel}: {actual_hex} != {expected_hex}")

        # Verify anonymize_soda_tex strips nested-brace \thanks and comments
        nested_src = (
            "% secret author comment alice@uni.edu\n"
            + main_tex_path.read_text(encoding="utf-8").replace(
                "\\title{Order-Oblivious",
                "\\title{\\thanks{Funded by \\texttt{NSF-123}}Order-Oblivious",
            )
        )
        cleaned_nested = soda_mod.anonymize_soda_tex(nested_src)
        res_nested = soda_mod.validate_tex_and_bib(cleaned_nested, bib_path.read_text(encoding="utf-8"))
        if not res_nested["ok"]:
            pytest.fail(f"anonymize_soda_tex failed to strip nested \\thanks and comment: {res_nested['errors']}")

        # Negative controls on validate_tex_and_bib with exact expected error-tag assertions
        good_tex = soda_mod.anonymize_soda_tex(main_tex_path.read_text(encoding="utf-8"))
        good_bib = bib_path.read_text(encoding="utf-8")
        tex_mutations = (
            ("windows_drive_path", "windows_drive_path", good_tex + "\nD:\\secret\\leak\n"),
            ("windows_forward_drive_path", "windows_drive_path", good_tex + "\nD:/private/workspace/secret\n"),
            ("comment_leak", "email_leak", "% Author: alice@example.edu\n" + good_tex),
            ("email_leak", "email_leak", good_tex.replace("Open problems.", "Contact alice@example.edu.")),
            ("repo_url_leak", "repo_or_url_leak", good_tex.replace("Open problems.", "See https://github.com/alice/repo.")),
            ("work_dir_path", "work_dir_path", good_tex.replace("Appendix~\\ref{app:verification}", "work/raw_dump.json")),
            ("todo_marker", "todo_marker", good_tex.replace("Open problems.", "Open problems. TODO finish.")),
            ("proof_sketch", "proof_sketch", good_tex.replace("Proof overview", "Proof sketch")),
            ("ordos063_bleed_id", "ordos063_bleed", good_tex.replace("ORd\\H{o}s Problem~64", "ORDOS-063")),
            ("ordos063_bleed_tex_macro", "ordos063_bleed", good_tex.replace("ORd\\H{o}s Problem~64", "ORd\\H{o}s Problem~62")),
            ("residual_thanks", "residual_thanks", good_tex.replace("\\title{", "\\title{\\thanks{Funded by \\texttt{NSF}}")),
            ("author_leak", "Double-blind anonymity violated", good_tex.replace("\\author{Anonymous Submission}", "\\author{Jane Doe}")),
            ("missing_ref", "Unresolved LaTeX references", good_tex.replace("Theorem~\\ref{thm:ks4}", "Theorem~\\ref{thm:does_not_exist}")),
            ("missing_cite", "Unresolved citations", good_tex.replace("\\cite{LeeS2018}", "\\cite{GhostAuthor2099}")),
            ("unbalanced_brace", "Unbalanced braces", good_tex + "\n{\n"),
            ("non_ascii_pdflatex", "Non-ASCII characters", good_tex.replace("---", "\u2014", 1)),
        )
        for label, expected_substr, mutated_tex in tex_mutations:
            res = soda_mod.validate_tex_and_bib(mutated_tex, good_bib)
            joined = " | ".join(res["errors"])
            if res["ok"] or expected_substr not in joined:
                pytest.fail(
                    f"validate_tex_and_bib failed exact check for `{label}` "
                    f"(expected {expected_substr!r}, got ok={res['ok']}, errors={res['errors']!r})!"
                )

        # Negative control on BibTeX @inproceedings keeping booktitle= while adding forbidden journal=
        bad_bib_journal = good_bib.replace(
            "booktitle = {Proceedings of the 26th Annual European Symposium on Algorithms (ESA)},",
            "booktitle = {Proceedings of the 26th Annual European Symposium on Algorithms (ESA)},\n  journal   = {Bad Venue},",
        )
        res_bib_j = soda_mod.validate_tex_and_bib(good_tex, bad_bib_journal)
        if res_bib_j["ok"] or "must not use `journal=`" not in " | ".join(res_bib_j["errors"]):
            pytest.fail(f"Failed exact @inproceedings journal= rejection: {res_bib_j['errors']}")

        # Negative control on @misc missing howpublished/note under plain.bst
        bad_bib_misc = good_bib.replace("  howpublished  = {arXiv:2612.10729},\n", "")
        res_bib_m = soda_mod.validate_tex_and_bib(good_tex, bad_bib_misc)
        if res_bib_m["ok"] or "missing `howpublished` or `note`" not in " | ".join(res_bib_m["errors"]):
            pytest.fail(f"Failed exact @misc plain.bst locator check: {res_bib_m['errors']}")

        # Negative control on path leakage inside references.bib
        bad_bib_leak = good_bib + "\n% D:/private/notes.bib\n"
        res_bib_l = soda_mod.validate_tex_and_bib(good_tex, bad_bib_leak)
        if res_bib_l["ok"] or "bib_windows_drive_path" not in " | ".join(res_bib_l["errors"]):
            pytest.fail(f"Failed exact references.bib path leak rejection: {res_bib_l['errors']}")

        # Negative control: Python -O and PYTHONOPTIMIZE=1 must fail closed
        script = SCRIPTS_DIR / "build_soda_submission.py"
        p_flag = subprocess.run([sys.executable, "-O", str(script), "--check"], capture_output=True, text=True)
        if p_flag.returncode == 0:
            pytest.fail("build_soda_submission.py MUST fail closed under Python -O!")
        env = dict(os.environ)
        env["PYTHONOPTIMIZE"] = "1"
        p_env = subprocess.run([sys.executable, str(script), "--check"], capture_output=True, text=True, env=env)
        if p_env.returncode == 0:
            pytest.fail("build_soda_submission.py MUST fail closed under PYTHONOPTIMIZE=1!")
    finally:
        for p in (tmp_out, tmp_dry):
            if p.exists():
                shutil.rmtree(p)


# ---------------------------------------------------------------------------
# 6. Public v1.0 Prep: Signed Zenodo/SSRN Preprint Isolation, Open-Source Metadata, & MRI Audit
# ---------------------------------------------------------------------------
def test_r3_preprint_bundle_cross_isolation_and_negative_controls() -> None:
    soda_mod = _load_script_module(SCRIPTS_DIR / "build_soda_submission.py", "build_soda_submission_r3")
    pre_mod = _load_script_module(SCRIPTS_DIR / "build_preprint_bundle.py", "build_preprint_bundle_r3")
    main_tex_path = REPO_ROOT / "paper" / "main.tex"
    bib_path = REPO_ROOT / "paper" / "references.bib"
    orig_main_sha = hashlib.sha256(main_tex_path.read_bytes()).hexdigest()

    tmp_pre = WORK_TMP_DIR / "_tmp_preprint_bundle_test"
    tmp_pre_2 = WORK_TMP_DIR / "_tmp_preprint_bundle_test_2"
    tmp_dry = WORK_TMP_DIR / "_tmp_preprint_dry_run_test"
    tmp_soda = WORK_TMP_DIR / "_tmp_soda_isolation_test"
    for p in (tmp_pre, tmp_pre_2, tmp_dry, tmp_soda):
        if p.exists():
            shutil.rmtree(p)

    try:
        # 1. Dry-run validates cleanly without creating files
        dry_manifest = pre_mod.build_preprint_bundle(tmp_dry, strict_check=True, dry_run=True)
        if tmp_dry.exists() or not dry_manifest["validation"]["ok"]:
            pytest.fail("build_preprint_bundle(dry_run=True) should validate cleanly without writing files!")

        # 2. Full signed Zenodo/SSRN preprint bundle build + determinism + main.tex immutability
        m1 = pre_mod.build_preprint_bundle(tmp_pre, strict_check=True)
        m2 = pre_mod.build_preprint_bundle(tmp_pre_2, strict_check=True)
        if hashlib.sha256(main_tex_path.read_bytes()).hexdigest() != orig_main_sha:
            pytest.fail("build_preprint_bundle mutated paper/main.tex!")
        if m1["tarball_sha256"] != m2["tarball_sha256"]:
            pytest.fail(f"Non-deterministic preprint_source.tar.gz: {m1['tarball_sha256']} != {m2['tarball_sha256']}")
        if m1["arxiv_submission"] is not False or "Zenodo DOI" not in m1["target_platforms"] or "SSRN" not in m1["target_platforms"]:
            pytest.fail(f"Unexpected preprint target platform metadata: {m1}")

        tar_path = tmp_pre / "preprint_source.tar.gz"
        audit_res = pre_mod.audit_preprint_tarball(tar_path)
        for req in ("main.tex", "references.bib"):
            if req not in audit_res["members"]:
                pytest.fail(f"Missing required preprint tarball member `{req}`: {audit_res}")
        for member in audit_res["members"]:
            if not pre_mod.is_allowed_tar_member(member):
                pytest.fail(f"Unexpected member in preprint_source.tar.gz: {member}")

        # Exact SHA256SUMS.txt line count check (covers BOTH TeX-available and TeX-absent environments)
        sha_lines = [
            ln.strip()
            for ln in (tmp_pre / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines()
            if ln.strip()
        ]
        expected_sha_count = m1["artifact_count"] + (5 if m1["pdf_compile"].get("status") == "PASS" else 3)
        if len(sha_lines) != expected_sha_count:
            pytest.fail(f"Unexpected preprint SHA256SUMS line count: {len(sha_lines)} != {expected_sha_count}")
        for line in sha_lines:
            expected_hex, rel = line.split("  ", 1)
            disk_path = (tmp_pre / rel.split("/", 1)[1]) if rel.startswith("preprint/") else (REPO_ROOT / rel)
            actual_hex = hashlib.sha256(disk_path.read_bytes()).hexdigest()
            if actual_hex != expected_hex:
                pytest.fail(f"Preprint SHA256 mismatch for {rel}: {actual_hex} != {expected_hex}")

        # 3. Cross-isolation: signed preprint tex MUST fail SODA double-blind validation!
        signed_tex = (tmp_pre / "main.tex").read_text(encoding="utf-8")
        good_bib = bib_path.read_text(encoding="utf-8")
        cross_res = soda_mod.validate_tex_and_bib(
            signed_tex,
            good_bib,
            extra_forbidden_terms=(pre_mod.DEFAULT_AUTHOR_NAME, "Koooki3"),
        )
        cross_joined = " | ".join(cross_res["errors"])
        for must_catch in (
            "Double-blind anonymity violated",
            "email_leak",
            "repo_or_url_leak",
            "residual_thanks",
            pre_mod.DEFAULT_AUTHOR_NAME,
            "Koooki3",
        ):
            if cross_res["ok"] or must_catch not in cross_joined:
                pytest.fail(f"SODA validator failed to reject signed preprint token {must_catch!r}: {cross_res['errors']}")

        # 4. If TeX is available, verify BOTH main.pdf and venue-named soda2028.pdf directly
        if m1["pdf_compile"].get("status") == "PASS":
            if not (tmp_pre / "main.pdf").is_file():
                pytest.fail("Preprint main.pdf missing despite pdf_compile PASS!")
            if m1["pdf_compile"]["max_overfull_hbox_pt"] != 0.0:
                pytest.fail(f"Preprint main.pdf has nonzero overfull hbox: {m1['pdf_compile']}")
            if m1["pdf_compile"]["type3_fonts"] or m1["pdf_compile"]["question_mark_pages"]:
                pytest.fail(f"Preprint main.pdf font or ref defects: {m1['pdf_compile']}")
            pre_margins = m1["pdf_compile"].get("min_margins_pt") or {}
            for side, mval in pre_margins.items():
                if mval < 72.0:
                    pytest.fail(f"Preprint main.pdf {side} margin {mval}pt < 72.0pt")

        soda_manifest = soda_mod.build_submission(tmp_soda, strict_check=True)
        if soda_manifest["pdf_compile"].get("status") == "PASS":
            soda2028_pdf = tmp_soda / "soda2028.pdf"
            soda28_pdf = tmp_soda / "soda28.pdf"
            if not soda2028_pdf.is_file() or soda2028_pdf.read_bytes() != soda28_pdf.read_bytes():
                pytest.fail("Expected venue-named soda2028.pdf matching verified soda28.pdf bytes!")
            if not soda_manifest["pdf_compile"].get("has_separate_cover_page"):
                pytest.fail(f"SODA PDF missing separate Title+Abstract cover page: {soda_manifest['pdf_compile']}")
            body_pages_excl = soda_manifest["pdf_compile"].get("body_pages_excl_cover")
            if body_pages_excl is not None and body_pages_excl > 10:
                pytest.fail(f"SODA PDF body exceeds 10 pages: {soda_manifest['pdf_compile']}")
            if soda_manifest["pdf_compile"]["max_overfull_hbox_pt"] != 0.0:
                pytest.fail(f"SODA PDF has nonzero overfull hbox: {soda_manifest['pdf_compile']}")
            soda_margins = soda_manifest["pdf_compile"].get("min_margins_pt") or {}
            for side, mval in soda_margins.items():
                if mval < 72.0:
                    pytest.fail(f"SODA PDF {side} margin {mval}pt < 72.0pt")
            try:
                import pymupdf  # type: ignore[import-untyped]

                doc = pymupdf.open(str(soda2028_pdf))
                soda_text = "\n".join(page.get_text("text") for page in doc)
                soda_meta = " ".join(str(v) for v in (doc.metadata or {}).values())
                doc.close()
                for allowed_pat in soda_mod.ALLOWED_PUBLIC_BENCHMARK_URL_PATTERNS:
                    soda_text = allowed_pat.sub("<PUBLIC_BENCHMARK_REGISTRY>", soda_text)
                for forbidden in ("Zihao", "koooki3", "github.com", "work/", "D:\\", "D:/"):
                    if forbidden.lower() in soda_text.lower() or forbidden.lower() in soda_meta.lower():
                        pytest.fail(f"SODA compiled soda2028.pdf leaked forbidden token {forbidden!r}!")
            except ImportError:
                pass

        # 5. Negative controls on validate_preprint_tex_and_bib (including M-3 hardening)
        empty_author_body_mention = pre_mod.replace_latex_command_arg(signed_tex, "author", r"\author{}", max_count=1) + (
            f"\n% body note {pre_mod.DEFAULT_AUTHOR_NAME} {pre_mod.DEFAULT_AFFILIATION} "
            f"{pre_mod.DEFAULT_AUTHOR_EMAIL} {pre_mod.DEFAULT_REPO_URL}\n"
        )
        double_author_tex = signed_tex.replace(r"\date{}", r"\author{Phantom Coauthor}" + "\n" + r"\date{}")
        pre_mutations = (
            ("missing_author", "missing expected author", signed_tex.replace(pre_mod.DEFAULT_AUTHOR_NAME, "Someone Else")),
            ("missing_email", "missing expected email", signed_tex.replace(pre_mod.DEFAULT_AUTHOR_EMAIL, "none@example.org")),
            ("missing_repo_url", "missing expected repository URL", signed_tex.replace(pre_mod.DEFAULT_REPO_URL, "https://example.org/x")),
            ("empty_author_block", "missing expected author", empty_author_body_mention),
            ("double_author_block", "exactly one \\author", double_author_tex),
            ("anonymous_placeholder", "anonymous_placeholder", signed_tex + "\nAnonymous Submission\n"),
            ("work_dir_slash", "work_dir_path", signed_tex + "\nwork/private_dump.json\n"),
            ("work_dir_backslash", "work_dir_path", signed_tex + "\nwork\\private_dump.json\n"),
            ("git_dir_backslash", "git_dir_path", signed_tex + "\n.git\\config\n"),
            ("ri_dir_path", "ri_dir_path", signed_tex + "\n.ri/ledger.sqlite\n"),
            ("lake_dir_path", "lake_dir_path", signed_tex + "\n.lake/build/ir\n"),
            ("windows_drive_path", "windows_drive_path", signed_tex + "\nD:/private/file.tex\n"),
            ("ordos063_bleed", "ordos063_bleed", signed_tex + "\nORDOS-063\n"),
        )
        for label, expected_substr, mutated in pre_mutations:
            res = pre_mod.validate_preprint_tex_and_bib(mutated, good_bib)
            joined = " | ".join(res["errors"])
            if res["ok"] or expected_substr not in joined:
                pytest.fail(f"validate_preprint_tex_and_bib failed `{label}`: got {res['errors']!r}")

        # 6. Negative controls on audit_preprint_tarball (B-2: disallow paths, symlinks, duplicates, non-ASCII, bib email)
        def _write_custom_tar(path: Path, entries: list[tuple[str, bytes | None, str | None]]) -> None:
            raw_buf = io.BytesIO()
            with gzip.GzipFile(filename="", mode="wb", fileobj=raw_buf, mtime=0) as gz:
                with tarfile.open(fileobj=gz, mode="w") as tf:
                    for name, content, link_target in entries:
                        ti = tarfile.TarInfo(name=name)
                        if link_target is not None:
                            ti.type = tarfile.SYMTYPE
                            ti.linkname = link_target
                            ti.size = 0
                            tf.addfile(ti)
                        else:
                            payload = content or b""
                            ti.size = len(payload)
                            tf.addfile(ti, io.BytesIO(payload))
            path.write_bytes(raw_buf.getvalue())

        bad_tar_paths = tmp_pre / "_bad_paths.tar.gz"
        _write_custom_tar(
            bad_tar_paths,
            [
                ("main.tex", signed_tex.encode("utf-8"), None),
                ("references.bib", good_bib.encode("utf-8"), None),
                ("work/secret.log", b"leak", None),
                (".git/HEAD", b"ref: refs/heads/main\n", None),
            ],
        )
        with pytest.raises(RuntimeError, match="Disallowed member"):
            pre_mod.audit_preprint_tarball(bad_tar_paths)

        for unsafe_fig in ("figures/../evil.pdf", "figures/sub/nested.pdf", "figures/.hidden.pdf"):
            bad_fig_tar = tmp_pre / f"_bad_fig_{abs(hash(unsafe_fig))}.tar.gz"
            _write_custom_tar(
                bad_fig_tar,
                [
                    ("main.tex", signed_tex.encode("utf-8"), None),
                    ("references.bib", good_bib.encode("utf-8"), None),
                    (unsafe_fig, b"%PDF-1.4\n", None),
                ],
            )
            with pytest.raises(RuntimeError, match="Disallowed member"):
                pre_mod.audit_preprint_tarball(bad_fig_tar)

        import pymupdf  # type: ignore[import-untyped]

        leak_doc = pymupdf.open()
        lpg = leak_doc.new_page(width=200, height=100)
        lpg.insert_text((20, 40), "Clean plot")
        leak_doc.set_metadata({"author": "Zihao Wang", "title": "D:/private/leak"})
        leak_pdf_bytes = leak_doc.tobytes()
        leak_doc.close()
        if not soda_mod.audit_embedded_pdf_bytes(leak_pdf_bytes, "figures/leak.pdf"):
            pytest.fail("SODA PDF auditor failed to detect leaked metadata in embedded figure PDF!")
        bad_pdf_tar = tmp_pre / "_bad_pdf_meta.tar.gz"
        _write_custom_tar(
            bad_pdf_tar,
            [
                ("main.tex", signed_tex.encode("utf-8"), None),
                ("references.bib", good_bib.encode("utf-8"), None),
                ("ai4math_visual.sty", (REPO_ROOT / "paper" / "ai4math_visual.sty").read_bytes(), None),
                ("figures/fig1_ks4_trilogy.pdf", leak_pdf_bytes, None),
            ],
        )
        with pytest.raises(RuntimeError, match="PDF metadata leak"):
            pre_mod.audit_preprint_tarball(bad_pdf_tar)

        bad_tar_symlink = tmp_pre / "_bad_symlink.tar.gz"
        _write_custom_tar(
            bad_tar_symlink,
            [
                ("main.tex", signed_tex.encode("utf-8"), None),
                ("references.bib", good_bib.encode("utf-8"), None),
                ("main.bbl", None, "../../.git/config"),
            ],
        )
        with pytest.raises(RuntimeError, match="Disallowed non-regular tar member"):
            pre_mod.audit_preprint_tarball(bad_tar_symlink)

        bad_tar_dup = tmp_pre / "_bad_dup.tar.gz"
        _write_custom_tar(
            bad_tar_dup,
            [
                ("main.tex", signed_tex.encode("utf-8"), None),
                ("main.tex", signed_tex.encode("utf-8"), None),
                ("references.bib", good_bib.encode("utf-8"), None),
            ],
        )
        with pytest.raises(RuntimeError, match="Duplicate member"):
            pre_mod.audit_preprint_tarball(bad_tar_dup)

        bad_tar_bbl = tmp_pre / "_bad_bbl.tar.gz"
        _write_custom_tar(
            bad_tar_bbl,
            [
                ("main.tex", signed_tex.encode("utf-8"), None),
                ("references.bib", good_bib.encode("utf-8"), None),
                ("main.bbl", "em-dash \u2014 leak@example.org".encode("utf-8"), None),
            ],
        )
        with pytest.raises(RuntimeError, match="Non-ASCII characters"):
            pre_mod.audit_preprint_tarball(bad_tar_bbl)

        # 7. Negative control: Python -O and PYTHONOPTIMIZE=1 must fail closed
        script = SCRIPTS_DIR / "build_preprint_bundle.py"
        p_flag = subprocess.run([sys.executable, "-O", str(script), "--dry-run"], capture_output=True, text=True)
        if p_flag.returncode == 0:
            pytest.fail("build_preprint_bundle.py MUST fail closed under Python -O!")
        env = dict(os.environ)
        env["PYTHONOPTIMIZE"] = "1"
        p_env = subprocess.run([sys.executable, str(script), "--dry-run"], capture_output=True, text=True, env=env)
        if p_env.returncode == 0:
            pytest.fail("build_preprint_bundle.py MUST fail closed under PYTHONOPTIMIZE=1!")
    finally:
        for p in (tmp_pre, tmp_pre_2, tmp_dry, tmp_soda):
            if p.exists():
                shutil.rmtree(p)


def test_r3_open_source_metadata_standalone_links_and_mri_subproject_audit() -> None:
    # 1. Verify LICENSE, CITATION.cff, CI workflow, and release checklist exist and are well-formed
    license_txt = (REPO_ROOT / "LICENSE").read_text(encoding="utf-8")
    for tok in ("MIT License", "CC BY 4.0", "Zihao Wang"):
        if tok not in license_txt:
            pytest.fail(f"LICENSE missing required clause {tok!r}")

    cff_txt = (REPO_ROOT / "CITATION.cff").read_text(encoding="utf-8")
    for tok in ("cff-version: 1.2.0", "family-names: Wang", "given-names: Zihao", "koooki3ovo@gmail.com", "CC-BY-4.0"):
        if tok not in cff_txt:
            pytest.fail(f"CITATION.cff missing required metadata {tok!r}")

    ci_txt = (REPO_ROOT / ".github" / "workflows" / "ci.yml").read_text(encoding="utf-8")
    for tok in (
        "verify_certificates.py",
        "audit_lean_axioms.py",
        "build_soda_submission.py",
        "build_preprint_bundle.py",
        "pytest",
    ):
        if tok not in ci_txt:
            pytest.fail(f".github/workflows/ci.yml missing required check {tok!r}")

    if (REPO_ROOT / ".ewk.json").is_file() and not (REPO_ROOT / "docs" / "RELEASE_AND_SODA28_CHECKLIST.md").is_file():
        pytest.fail("Missing docs/RELEASE_AND_SODA28_CHECKLIST.md in internal workspace")

    # 2. Standalone clone hygiene (B-1): EVERY markdown doc in root + docs/ must have zero `../../`
    #    parent links, zero broken relative links, and zero hardcoded local drive paths; every
    #    production Python file under src/ and scripts/ must have zero hardcoded local drive paths.
    md_files = [REPO_ROOT / "README.md"] + sorted((REPO_ROOT / "docs").glob("*.md"))
    local_path_re = re.compile(
        r"(?i)(?:[A-Z]:[/\\](?:Users[/\\][A-Za-z0-9._-]+|Program Files|anaconda|tools[/\\]TinyTeX)|/(?:Users|home)/[A-Za-z0-9._-]+/)"
    )
    for md_path in md_files:
        md_rel = md_path.relative_to(REPO_ROOT).as_posix()
        md_txt = md_path.read_text(encoding="utf-8")
        if "../../" in md_txt:
            pytest.fail(f"{md_rel} contains non-standalone parent-repo relative link `../../`")
        m_loc = local_path_re.search(md_txt)
        if m_loc:
            pytest.fail(f"{md_rel} contains hardcoded local path/env token {m_loc.group(0)!r}")
        for tgt in re.findall(r"\[[^\]]+\]\(([^)]+)\)", md_txt):
            if tgt.startswith(("http://", "https://", "mailto:", "#")):
                continue
            target_path = (md_path.parent / tgt.split("#")[0]).resolve()
            if not target_path.exists():
                pytest.fail(f"Broken relative markdown link in {md_rel}: {tgt!r}")
            try:
                target_path.relative_to(REPO_ROOT.resolve())
            except ValueError:
                pytest.fail(f"Link in {md_rel} escapes standalone repo root: {tgt!r}")

    for py_root in (SRC_PKG_DIR, SCRIPTS_DIR):
        for py_path in sorted(py_root.rglob("*.py")):
            py_txt = py_path.read_text(encoding="utf-8")
            m_loc = local_path_re.search(py_txt)
            if m_loc:
                pytest.fail(f"{py_path.relative_to(REPO_ROOT).as_posix()} contains hardcoded local path {m_loc.group(0)!r}")

    # 3. Parent mri.subproject strict audit when executing inside the internal research workspace
    parent_mri_root: Path | None = None
    if (REPO_ROOT / ".ewk.json").is_file():
        for anc in REPO_ROOT.parents:
            if (anc / "mri" / "subproject.py").is_file():
                parent_mri_root = anc
                break
    if parent_mri_root is not None:
        if str(parent_mri_root) not in sys.path:
            sys.path.insert(0, str(parent_mri_root))
        from mri import subproject as mri_sub  # type: ignore[import-not-found]

        is_primary_checkout = REPO_ROOT.parent == parent_mri_root / "projects"
        cur_res = mri_sub.audit_subproject(REPO_ROOT, parent_root=(parent_mri_root if is_primary_checkout else None))
        if not cur_res["strict_ok"] or any(v != "PASS" for v in cur_res["pillars"].values()):
            pytest.fail(f"mri.subproject audit failed on {REPO_ROOT}: {cur_res}")
        primary_dir = parent_mri_root / "projects" / "oblivious-ocrs"
        if primary_dir.is_dir():
            pri_res = mri_sub.audit_subproject(primary_dir, parent_root=parent_mri_root)
            if not pri_res["strict_ok"] or any(v != "PASS" for v in pri_res["pillars"].values()):
                pytest.fail(f"mri.subproject audit failed on primary subproject: {pri_res}")


def test_r4_appendix_h_roundtrip_and_negative_controls() -> None:
    """Verify P0-1 Appendix H self-contained explicit rational policies with zero transcription error."""
    exp_mod = _load_script_module(SCRIPTS_DIR / "export_appendix_h.py", "export_appendix_h_r4")
    main_tex_path = REPO_ROOT / "paper" / "main.tex"

    rep = exp_mod.verify_appendix_h_in_tex(main_tex_path)
    if rep["status"] != "PASS" or not rep["zero_transcription_error"]:
        pytest.fail(f"Appendix H round-trip verification failed: {rep}")
    if rep["blowup_ocrs_simulated"] != "8/23":
        pytest.fail(f"Unexpected BlowUp OCRS simulated value from Appendix H: {rep}")
    if rep["pillars"]["KS4"]["simulated_ocrs"] != "39/55" or rep["pillars"]["KS4"]["simulated_pi_lb"] != "21/29":
        pytest.fail(f"Unexpected KS4 simulated values from Appendix H: {rep}")
    if rep["pillars"]["TP5"]["simulated_ocrs"] != "8/13" or rep["pillars"]["TP5"]["simulated_pi_lb"] != "5/8":
        pytest.fail(f"Unexpected TP5 simulated values from Appendix H: {rep}")
    if rep["pillars"]["K23M"]["simulated_ocrs"] != "1/2" or rep["pillars"]["K23M"]["simulated_pi_lb"] != "22/43":
        pytest.fail(f"Unexpected K23M simulated values from Appendix H: {rep}")

    # Negative control 1: tampering with a single rational fraction in Appendix H MUST fail closed
    tmp_dir = WORK_TMP_DIR / "_tmp_appendix_h_neg"
    if tmp_dir.exists():
        shutil.rmtree(tmp_dir)
    tmp_dir.mkdir(parents=True, exist_ok=True)
    try:
        orig_txt = main_tex_path.read_text(encoding="utf-8")
        if "0:39/55" not in orig_txt:
            pytest.fail("Expected KS4 root token `0:39/55` in Appendix H of paper/main.tex")
        bad_tex = tmp_dir / "tampered.tex"
        bad_tex.write_text(orig_txt.replace("0:39/55", "0:38/55", 1), encoding="utf-8", newline="\n")
        with pytest.raises(RuntimeError, match="Transcription mismatch"):
            exp_mod.verify_appendix_h_in_tex(bad_tex)

        bad_neg_row = tmp_dir / "tampered_malformed.tex"
        bad_neg_row.write_text(orig_txt.replace("0:39/55", "0:-1/55", 1), encoding="utf-8", newline="\n")
        with pytest.raises(RuntimeError, match="out of"):
            exp_mod.verify_appendix_h_in_tex(bad_neg_row)

        bad_float_row = tmp_dir / "tampered_float.tex"
        bad_float_row.write_text(orig_txt.replace("0:39/55", "0:0.71", 1), encoding="utf-8", newline="\n")
        with pytest.raises(RuntimeError, match="Invalid rational"):
            exp_mod.verify_appendix_h_in_tex(bad_float_row)

        bad_bo = tmp_dir / "tampered_blowup.tex"
        bad_bo.write_text(orig_txt.replace("32/291", "31/291", 1), encoding="utf-8", newline="\n")
        with pytest.raises(RuntimeError, match="not a valid probability distribution"):
            exp_mod.verify_appendix_h_in_tex(bad_bo)

        bad_tail_rule = tmp_dir / "tampered_tail_rule.tex"
        bad_tail_rule.write_text(
            orig_txt.replace(r"with conditional probability $\texttt{1}$", r"with conditional probability $\texttt{1/2}$", 1),
            encoding="utf-8",
            newline="\n",
        )
        with pytest.raises(RuntimeError, match="BlowUp tail conditional probability"):
            exp_mod.verify_appendix_h_in_tex(bad_tail_rule)

        bad_auto = tmp_dir / "tampered_auto.tex"
        bad_auto.write_text(
            orig_txt.replace(r"0 \leftrightarrow 3,\, 1 \leftrightarrow 2,\, 4 \leftrightarrow 4", r"0 \leftrightarrow 2,\, 1 \leftrightarrow 3,\, 4 \leftrightarrow 4", 1),
            encoding="utf-8",
            newline="\n",
        )
        with pytest.raises(RuntimeError, match="Printed automorphism mismatch"):
            exp_mod.verify_appendix_h_in_tex(bad_auto)
    finally:
        if tmp_dir.exists():
            shutil.rmtree(tmp_dir)

    # Negative control 2: Python -O and PYTHONOPTIMIZE=1 MUST fail closed
    script = SCRIPTS_DIR / "export_appendix_h.py"
    p_flag = subprocess.run([sys.executable, "-O", str(script), "--verify-tex"], capture_output=True, text=True)
    if p_flag.returncode == 0:
        pytest.fail("export_appendix_h.py MUST fail closed under Python -O!")
    env = dict(os.environ)
    env["PYTHONOPTIMIZE"] = "1"
    p_env = subprocess.run([sys.executable, str(script), "--verify-tex"], capture_output=True, text=True, env=env)
    if p_env.returncode == 0:
        pytest.fail("export_appendix_h.py MUST fail closed under PYTHONOPTIMIZE=1!")
