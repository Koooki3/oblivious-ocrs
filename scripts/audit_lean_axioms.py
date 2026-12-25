#!/usr/bin/env python3
"""Tracked reproducible Lean 4.35 cold-build, axiom whitelist, and static hygiene auditor.

Self-contained and runnable both inside the parent research monorepo (cross-checking
against `mri.lean_gate.audit_lean_directory`) and inside a standalone reproducibility
bundle (using the identical built-in pure-stdlib Lean hygiene scanner).

Verifies for `lean/` (zero Mathlib dependencies):
  1. Static hygiene scan across all `.lean` files outside `.lake/` (zero `sorry`,
     `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `debug.skipKernelTC`,
     `sorryAsAxiom`);
  2. Strict structural check on `AuditAxioms.lean` (only `import` and `#print axioms`);
  3. Clean cold build (`lake clean` + `lake build` unless `--no-clean`), fail-closed on
     any compiler warning;
  4. Strict line-by-line `#print axioms` audit via `lake env lean AuditAxioms.lean`:
     - Zero warnings and zero unrecognized non-empty lines;
     - Zero duplicate declaration lines (prevents overwrite masking);
     - Exact match with all 31 locked declarations and standard axiom whitelists
       (`[propext, Quot.sound]` or `[propext, Classical.choice, Quot.sound]`).

Zero runtime `assert` statements; fails closed under Python `-O` / `PYTHONOPTIMIZE`.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
PARENT_ROOT: Path | None = REPO_ROOT.parents[1] if len(REPO_ROOT.parents) > 1 else None

PURE_STANDARD = frozenset({"propext", "Quot.sound"})
CLASSICAL_STANDARD = frozenset({"propext", "Classical.choice", "Quot.sound"})

# Locked 31-declaration inventory and maximum allowed axiom set per declaration.
EXPECTED_ALLOWED_AXIOMS: dict[str, frozenset[str]] = {
    # Lemma L-CONCAVE-PART (2)
    "ObliviousOCRS.concave_vertex_certification": CLASSICAL_STANDARD,
    "ObliviousOCRS.simplex_cover_certification": CLASSICAL_STANDARD,
    # Theorem T15 (2)
    "ObliviousOCRS.exists_weight_mul_r_ge_one": CLASSICAL_STANDARD,
    "ObliviousOCRS.nonnegative_rank_approx_equivalence": CLASSICAL_STANDARD,
    # Theorems T5, T6, T7, T10(2) (11)
    "ObliviousOCRS.ks4_ocrs_upper_bound": CLASSICAL_STANDARD,
    "ObliviousOCRS.ks4_fixed_order_upper_bound": CLASSICAL_STANDARD,
    "ObliviousOCRS.ks4_strict_separation": PURE_STANDARD,
    "ObliviousOCRS.tp5_fixed_order_upper_bound": CLASSICAL_STANDARD,
    "ObliviousOCRS.tp5_ocrs_upper_bound": CLASSICAL_STANDARD,
    "ObliviousOCRS.tp5_strict_separation": PURE_STANDARD,
    "ObliviousOCRS.k23m_ocrs_upper_bound": CLASSICAL_STANDARD,
    "ObliviousOCRS.k23m_strict_separation": PURE_STANDARD,
    "ObliviousOCRS.binom_mode_step": PURE_STANDARD,
    "ObliviousOCRS.binom_mode_le_zero": PURE_STANDARD,
    "ObliviousOCRS.modelb_rank1_sym_upper_bound": CLASSICAL_STANDARD,
    # Lemma L-ARC-DOM & Theorem T13 (7)
    "ObliviousOCRS.two_short_arcs_inter_is_arc": CLASSICAL_STANDARD,
    "ObliviousOCRS.finite_short_arcs_inter_is_arc": CLASSICAL_STANDARD,
    "ObliviousOCRS.g_ratio_monotone_iff": CLASSICAL_STANDARD,
    "ObliviousOCRS.g_ratio_ge_one": CLASSICAL_STANDARD,
    "ObliviousOCRS.g_ratio_eq_at_km1": CLASSICAL_STANDARD,
    "ObliviousOCRS.cycarc_g_ge_gk": CLASSICAL_STANDARD,
    "ObliviousOCRS.cycarc_dual_norm_identity": PURE_STANDARD,
    # Lemma lem:block-cs, Theorem T12, & Theorem T14 (9)
    "ObliviousOCRS.finite_discrete_cauchy_schwarz": CLASSICAL_STANDARD,
    "ObliviousOCRS.bernoulli_var_le_quarter": CLASSICAL_STANDARD,
    "ObliviousOCRS.block_covariance_sq_bound": CLASSICAL_STANDARD,
    "ObliviousOCRS.blowup_c4_threshold_227_sufficient": PURE_STANDARD,
    "ObliviousOCRS.blowup_c4_threshold_226_insufficient": PURE_STANDARD,
    "ObliviousOCRS.blowup_c4_gap_and_ratio_identities": PURE_STANDARD,
    "ObliviousOCRS.modelb_memoryless_product_cancellation": CLASSICAL_STANDARD,
    "ObliviousOCRS.modelb_u12_global_half": CLASSICAL_STANDARD,
    "ObliviousOCRS.taylor_exp_minus_one_gt_x": CLASSICAL_STANDARD,
}

FORBIDDEN_LEAN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("debug.skipKernelTC", re.compile(r"debug\.skipKernelTC")),
    ("sorryAsAxiom", re.compile(r"\bsorryAsAxiom\b")),
)

AXIOM_LIST_LINE_RE = re.compile(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]$")
NO_AXIOM_LINE_RE = re.compile(r"^'([^']+)'\s+does not depend on any axioms$")
WARNING_RE = re.compile(r"(?i)\bwarning:")
AUDIT_ALLOWED_LINE_RE = re.compile(
    r"^(?:import\s+[A-Za-z0-9_.]+|#print\s+axioms\s+[A-Za-z0-9_.]+)$"
)


def require_no_optimize() -> None:
    env_opt = os.environ.get("PYTHONOPTIMIZE", "").strip()
    if (not __debug__) or (env_opt not in ("", "0")):
        raise RuntimeError("LEAN_AUDIT_FAILURE: refusing to execute under Python -O / PYTHONOPTIMIZE.")


def strip_lean_comments_and_strings(text: str) -> str:
    """Strip nested Lean block comments `/- ... -/`, line comments `-- ...`, and string literals."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def scan_lean_directory_builtin(lean_dir: Path) -> dict[str, object]:
    """Pure-stdlib static Lean hygiene scan (mirrors parent `mri.lean_gate`)."""
    lean_files = sorted(
        p for p in lean_dir.rglob("*.lean") if ".lake" not in p.relative_to(lean_dir).parts
    )
    findings: list[str] = []
    for lf in lean_files:
        cleaned = strip_lean_comments_and_strings(lf.read_text(encoding="utf-8"))
        rel = lf.relative_to(lean_dir).as_posix()
        for label, pat in FORBIDDEN_LEAN_PATTERNS:
            if pat.search(cleaned):
                findings.append(f"{rel}: forbidden construct `{label}`")
    return {
        "static_clean": len(findings) == 0,
        "files_scanned": len(lean_files),
        "findings": findings,
    }


def run_mri_lean_gate(lean_dir: Path) -> dict[str, object]:
    """Run built-in static hygiene check and cross-check `mri.lean_gate` when importable."""
    builtin_res = scan_lean_directory_builtin(lean_dir)
    lean_gate = None
    try:
        from mri import lean_gate as _lg  # type: ignore[import-not-found]
        lean_gate = _lg
    except ImportError:
        if PARENT_ROOT is not None:
            mri_dir = PARENT_ROOT / "mri"
            if (mri_dir / "lean_gate.py").is_file():
                if str(PARENT_ROOT) not in sys.path:
                    sys.path.insert(0, str(PARENT_ROOT))
                from mri import lean_gate as _lg  # type: ignore[import-not-found]
                lean_gate = _lg

    if lean_gate is None:
        builtin_res["mode"] = "standalone_builtin"
        return builtin_res

    parent_res = lean_gate.audit_lean_directory(lean_dir, check_palomar=False)
    combined_findings = list(dict.fromkeys(list(builtin_res["findings"]) + list(parent_res.findings)))
    return {
        "static_clean": bool(builtin_res["static_clean"]) and bool(parent_res.static_clean),
        "files_scanned": int(parent_res.files_scanned),
        "findings": combined_findings,
        "mode": "dual_builtin_and_mri_lean_gate",
    }


def validate_audit_entrypoint(audit_file: Path) -> None:
    """Verify `AuditAxioms.lean` contains strictly `import` and `#print axioms` statements."""
    cleaned = strip_lean_comments_and_strings(audit_file.read_text(encoding="utf-8"))
    for idx, raw_line in enumerate(cleaned.splitlines(), start=1):
        line = raw_line.strip()
        if not line:
            continue
        if not AUDIT_ALLOWED_LINE_RE.match(line):
            raise RuntimeError(
                f"Disallowed statement in {audit_file.name}:L{idx}: {line!r} "
                "(only `import` and `#print axioms` are permitted)."
            )


def resolve_lake(explicit: str | None) -> Path:
    if explicit:
        p = Path(explicit).resolve()
        if p.is_file():
            return p
        raise FileNotFoundError(f"Explicit --lake path not found: {p}")
    env_lake = os.environ.get("LAKE_BIN", "").strip()
    if env_lake:
        p = Path(env_lake).resolve()
        if p.is_file():
            return p
    found = shutil.which("lake")
    if found:
        return Path(found).resolve()
    elan_bin = Path.home() / ".elan" / "bin"
    for exe in ("lake.exe", "lake"):
        cand = elan_bin / exe
        if cand.is_file():
            return cand.resolve()
    # Lightweight generic workspace toolchain discovery (no hardcoded sibling names or paths)
    if PARENT_ROOT is not None and (PARENT_ROOT / "mri" / "lean_gate.py").is_file():
        for top in sorted(PARENT_ROOT.iterdir()):
            if not top.is_dir():
                continue
            for sub in sorted(top.iterdir()):
                if not sub.is_dir():
                    continue
                for leaf in sorted(sub.iterdir()):
                    if leaf.is_dir() and leaf.name.startswith("lean-4."):
                        for exe in ("lake.exe", "lake"):
                            cand = leaf / "bin" / exe
                            if cand.is_file():
                                return cand.resolve()
    raise FileNotFoundError(
        "Could not locate `lake` executable. Pass --lake <path>, set LAKE_BIN, or put `lake` on PATH."
    )


def parse_axiom_output(text: str) -> dict[str, set[str]]:
    """Strict line-by-line parser: rejects duplicate declarations and unrecognized lines."""
    parsed: dict[str, set[str]] = {}
    for raw_line in text.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        m_list = AXIOM_LIST_LINE_RE.match(line)
        if m_list:
            sym = m_list.group(1).strip()
            if sym in parsed:
                raise RuntimeError(f"Duplicate axiom report line for declaration `{sym}`.")
            raw = m_list.group(2).strip()
            parsed[sym] = {tok.strip() for tok in raw.split(",") if tok.strip()} if raw else set()
            continue
        m_none = NO_AXIOM_LINE_RE.match(line)
        if m_none:
            sym = m_none.group(1).strip()
            if sym in parsed:
                raise RuntimeError(f"Duplicate axiom report line for declaration `{sym}`.")
            parsed[sym] = set()
            continue
        raise RuntimeError(f"Unrecognized output line during axiom audit: {line!r}")
    return parsed


def verify_axiom_inventory(observed: dict[str, set[str]]) -> None:
    """Verify exact symbol match and standard axiom whitelists against EXPECTED_ALLOWED_AXIOMS."""
    errors: list[str] = []
    expected_keys = set(EXPECTED_ALLOWED_AXIOMS.keys())
    observed_keys = set(observed.keys())
    missing = sorted(expected_keys - observed_keys)
    extra = sorted(observed_keys - expected_keys)
    if missing:
        errors.append(f"Missing declarations in axiom output: {missing}")
    if extra:
        errors.append(f"Unexpected declarations in axiom output: {extra}")

    for sym, allowed in EXPECTED_ALLOWED_AXIOMS.items():
        if sym not in observed:
            continue
        actual = observed[sym]
        forbidden = sorted(actual - allowed)
        if forbidden:
            errors.append(
                f"{sym}: disallowed axioms {forbidden} (observed={sorted(actual)}, allowed={sorted(allowed)})"
            )
    if errors:
        raise RuntimeError("Lean axiom audit failed:\n" + "\n".join(errors))


def audit_lean_project(
    lean_dir: Path,
    *,
    lake_explicit: str | None = None,
    cold_build: bool = True,
) -> dict[str, object]:
    require_no_optimize()
    t0 = time.perf_counter()
    lean_dir = lean_dir.resolve()
    audit_file = lean_dir / "AuditAxioms.lean"
    if not audit_file.is_file():
        raise FileNotFoundError(f"Missing tracked audit file: {audit_file}")

    validate_audit_entrypoint(audit_file)
    gate_report = run_mri_lean_gate(lean_dir)
    if not gate_report["static_clean"]:
        raise RuntimeError(f"Lean static hygiene failed: {gate_report['findings']}")

    lake_bin = resolve_lake(lake_explicit)
    env = dict(os.environ)
    env["PATH"] = str(lake_bin.parent) + os.pathsep + env.get("PATH", "")

    if cold_build:
        p_clean = subprocess.run(
            [str(lake_bin), "clean"],
            cwd=str(lean_dir),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        if p_clean.returncode != 0:
            raise RuntimeError(f"`lake clean` failed ({p_clean.returncode}): {p_clean.stdout}\n{p_clean.stderr}")

    p_build = subprocess.run(
        [str(lake_bin), "build"],
        cwd=str(lean_dir),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    build_combined = p_build.stdout + ("\n" + p_build.stderr if p_build.stderr else "")
    if p_build.returncode != 0:
        raise RuntimeError(f"`lake build` failed ({p_build.returncode}): {build_combined}")
    if WARNING_RE.search(build_combined):
        raise RuntimeError(f"`lake build` emitted compiler warnings:\n{build_combined}")

    p_ax = subprocess.run(
        [str(lake_bin), "env", "lean", str(audit_file)],
        cwd=str(lean_dir),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    combined = p_ax.stdout + ("\n" + p_ax.stderr if p_ax.stderr else "")
    if p_ax.returncode != 0:
        raise RuntimeError(f"`lake env lean AuditAxioms.lean` failed ({p_ax.returncode}): {combined}")
    if WARNING_RE.search(combined):
        raise RuntimeError(f"`AuditAxioms.lean` emitted compiler warnings:\n{combined}")

    observed = parse_axiom_output(combined)
    verify_axiom_inventory(observed)

    return {
        "status": "PASS",
        "cold_build": cold_build,
        "zero_warnings": True,
        "elapsed_seconds": round(time.perf_counter() - t0, 3),
        "mri_lean_gate": gate_report,
        "total_locked": len(EXPECTED_ALLOWED_AXIOMS),
        "total_observed": len(observed),
        "pure_no_choice_count": sum(1 for v in observed.values() if "Classical.choice" not in v),
        "declarations": {sym: sorted(observed[sym]) for sym in EXPECTED_ALLOWED_AXIOMS},
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Lean 4.35 cold build, static hygiene, and locked axiom inventory.")
    parser.add_argument("--lake", default=None, help="Optional explicit path to `lake` executable.")
    parser.add_argument("--lean-dir", default=str(REPO_ROOT / "lean"), help="Path to Lean project directory.")
    parser.add_argument("--no-clean", action="store_true", help="Skip `lake clean` before `lake build`.")
    parser.add_argument("--json-out", default=None, help="Optional path to write JSON summary.")
    args = parser.parse_args()

    try:
        summary = audit_lean_project(
            Path(args.lean_dir),
            lake_explicit=args.lake,
            cold_build=(not args.no_clean),
        )
    except Exception as exc:  # noqa: BLE001
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1

    if args.json_out:
        out_p = Path(args.json_out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print(
        f"PASS: Lean 4.35 audit verified all {summary['total_locked']} locked declarations "
        f"(cold_build={summary['cold_build']}, zero_warnings={summary['zero_warnings']}, "
        f"pure_no_choice={summary['pure_no_choice_count']}, "
        f"lean_gate={summary['mri_lean_gate']['mode']}:{summary['mri_lean_gate']['files_scanned']}, "
        f"elapsed={summary['elapsed_seconds']}s)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
