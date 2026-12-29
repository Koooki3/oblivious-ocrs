#!/usr/bin/env python3
"""Deterministic pure-stdlib exporter and round-trip verifier for Appendix B explicit policies.

Reads the four certified Model-A separation JSON certificates under `certificates/`,
formats lossless compact rational policy tables for Appendix B of `paper/main.tex`
(keeping the legacy marker names for backward compatibility),
and verifies in `--verify-tex` mode that parsing the rendered LaTeX tables straight back
from `paper/main.tex` reproduces every reachable rational probability with ZERO
transcription error and passes full exact pure-Fraction simulation over all permutations
and active masks.

Zero third-party imports, zero floating-point arithmetic, zero runtime `assert`
statements; fails closed under Python `-O` / `PYTHONOPTIMIZE`.
"""

from __future__ import annotations

import argparse
import itertools
import json
import os
import re
import sys
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
CERT_DIR = REPO_ROOT / "certificates"
DEFAULT_MAIN_TEX = REPO_ROOT / "paper" / "main.tex"
SRC_DIR = REPO_ROOT / "src"

BEGIN_MARKER = "% BEGIN AUTO-GENERATED APPENDIX H POLICIES (scripts/export_appendix_h.py)"
END_MARKER = "% END AUTO-GENERATED APPENDIX H POLICIES"


def _fail(msg: str) -> None:
    raise RuntimeError(f"APPENDIX_H_VERIFICATION_FAILURE: {msg}")


def require_no_optimize() -> None:
    env_opt = os.environ.get("PYTHONOPTIMIZE", "").strip()
    if (not __debug__) or (env_opt not in ("", "0")):
        _fail("Refusing to run under Python -O / PYTHONOPTIMIZE.")


def _parse_frac_str(tok: str) -> Fraction:
    tok = tok.strip()
    if not re.fullmatch(r"-?\d+(?:/\d+)?", tok):
        _fail(f"Invalid rational token: {tok!r}")
    if "/" in tok:
        parts = tok.split("/")
        num = int(parts[0])
        den = int(parts[1])
        if den <= 0:
            _fail(f"Non-positive denominator in {tok!r}")
        return Fraction(num, den)
    return Fraction(int(tok), 1)


def _fmt_frac(f: Fraction) -> str:
    if f.denominator == 1:
        return str(f.numerator)
    return f"{f.numerator}/{f.denominator}"


def _encode_history(h: tuple[tuple[int, int, int], ...]) -> str:
    if not h:
        return "emp"
    parts: list[str] = []
    for e, a, s in h:
        if a == 0:
            parts.append(f"{e}-")
        elif s == 1:
            parts.append(f"{e}1")
        else:
            parts.append(f"{e}0")
    return "".join(parts)


def _decode_history(code: str, n: int) -> tuple[tuple[int, int, int], ...]:
    code = code.strip()
    if code == "emp":
        return ()
    if len(code) % 2 != 0:
        _fail(f"Malformed history code length: {code!r}")
    out: list[tuple[int, int, int]] = []
    seen: set[int] = set()
    for i in range(0, len(code), 2):
        e_ch, st_ch = code[i], code[i + 1]
        if not e_ch.isdigit():
            _fail(f"Invalid element digit in history code {code!r}")
        e = int(e_ch)
        if not (0 <= e < n) or e in seen:
            _fail(f"Out-of-range or duplicate element {e} in history code {code!r}")
        seen.add(e)
        if st_ch == "-":
            out.append((e, 0, 0))
        elif st_ch == "0":
            out.append((e, 1, 0))
        elif st_ch == "1":
            out.append((e, 1, 1))
        else:
            _fail(f"Invalid state char {st_ch!r} in history code {code!r}")
    return tuple(out)


def _extract_reachable_non1(
    n: int,
    fset: set[frozenset[int]],
    beh: dict[tuple[tuple[int, int, int], ...], dict[int, Fraction]],
) -> dict[tuple[tuple[int, int, int], ...], dict[int, Fraction]]:
    """Extract all reachable feasible (history, item) pairs with acceptance probability != 1."""
    reach_non1: dict[tuple[tuple[int, int, int], ...], dict[int, Fraction]] = defaultdict(dict)

    def walk(h: tuple[tuple[int, int, int], ...], sel: frozenset[int]) -> None:
        used = {t[0] for t in h}
        for e in range(n):
            if e in used:
                continue
            if (sel | {e}) not in fset:
                walk(h + ((e, 0, 0),), sel)
                walk(h + ((e, 1, 0),), sel)
                continue
            if h not in beh or e not in beh[h]:
                _fail(f"Missing reachable behavior entry for h={h}, e={e}")
            p = beh[h][e]
            if p != Fraction(1):
                reach_non1[h][e] = p
            walk(h + ((e, 0, 0),), sel)
            if p > 0:
                walk(h + ((e, 1, 1),), sel | {e})
            if p < 1:
                walk(h + ((e, 1, 0),), sel)

    walk((), frozenset())
    return {h: dict(sorted(mp.items())) for h, mp in sorted(reach_non1.items())}


def _format_two_col_policy_tables(
    policy_tag: str,
    title: str,
    rows: list[tuple[str, str]],
) -> list[str]:
    """Render a continuous 2-column paired longtable (`Hist | Probs | Hist | Probs`) with clean continuation headers."""
    lines: list[str] = []
    lines.append("\\Needspace{14\\baselineskip}")
    lines.append(f"\\policyhead{{{title} (\\texttt{{{policy_tag}}}; {len(rows)} non-unit histories).}}")
    lines.append("\\begingroup")
    lines.append("\\scriptsize")
    lines.append("\\setlength{\\tabcolsep}{3.5pt}")
    lines.append("\\renewcommand{\\arraystretch}{1.02}")
    lines.append("\\begin{NoHyper}")
    lines.append("\\begin{longtable}[c]{@{}ll@{\\hspace{1.4em}}ll@{}}")
    lines.append("\\toprule")
    lines.append("\\textbf{Hist} & \\textbf{Accept probs} & \\textbf{Hist} & \\textbf{Accept probs} \\\\")
    lines.append("\\midrule")
    lines.append("\\endfirsthead")
    lines.append(f"\\multicolumn{{4}}{{@{{}}l@{{}}}}{{\\textit{{\\texttt{{{policy_tag}}} (continued)}}}}\\\\[2pt]")
    lines.append("\\toprule")
    lines.append("\\textbf{Hist} & \\textbf{Accept probs} & \\textbf{Hist} & \\textbf{Accept probs} \\\\")
    lines.append("\\midrule")
    lines.append("\\endhead")
    lines.append("\\midrule")
    lines.append("\\multicolumn{4}{@{}r@{}}{\\textit{Continued on next page}} \\\\")
    lines.append("\\endfoot")
    lines.append("\\bottomrule")
    lines.append("\\endlastfoot")
    row_lines: list[str] = []
    for idx in range(0, len(rows), 2):
        lh, lv = rows[idx]
        if idx + 1 < len(rows):
            rh, rv = rows[idx + 1]
            row_lines.append(
                f"\\texttt{{{lh}}} & \\texttt{{{lv}}} & \\texttt{{{rh}}} & \\texttt{{{rv}}}"
            )
        else:
            row_lines.append(f"\\texttt{{{lh}}} & \\texttt{{{lv}}} &  & ")
    for r_i, r_str in enumerate(row_lines):
        lines.append(f"{r_str} \\\\" if r_i + 1 < len(row_lines) else r_str)
    lines.append("\\end{longtable}")
    lines.append("\\addtocounter{table}{-1}")
    lines.append("\\end{NoHyper}")
    lines.append("\\endgroup")
    lines.append("")
    return lines


def load_certificate_data() -> dict[str, Any]:
    """Load all four certified Model-A JSON files using pure stdlib."""
    if str(SRC_DIR) not in sys.path:
        sys.path.insert(0, str(SRC_DIR))
    from oblivious_ocrs.verify_certificates import deserialize_behavior

    blowup = json.loads((CERT_DIR / "cert_blowup_cycarc4_exact.json").read_text(encoding="utf-8"))
    pillars: dict[str, dict[str, Any]] = {}
    for key, fname in (
        ("KS4", "cert_knapsack4_exact.json"),
        ("TP5", "cert_matroid_tp5_exact.json"),
        ("K23M", "cert_matching_k23m_exact.json"),
    ):
        raw = json.loads((CERT_DIR / fname).read_text(encoding="utf-8"))
        n = int(raw["n"])
        fset = {frozenset(int(e) for e in s) for s in raw["feasible_sets"]}
        x_q = tuple(Fraction(int(a), int(b)) for a, b in raw["x"])
        ocrs_beh = deserialize_behavior(raw["ocrs_primal_behavior"], n)
        simplices = []
        for idx, simp in enumerate(raw["simplices"]):
            entry: dict[str, Any] = {
                "label": simp["label"],
                "verts": tuple(tuple(Fraction(int(a), int(b)) for a, b in vt) for vt in simp["verts"]),
                "derived_by_automorphism": bool(simp.get("derived_by_automorphism", False)),
            }
            if not entry["derived_by_automorphism"]:
                entry["behavior"] = deserialize_behavior(simp["behavior"], n)
            simplices.append(entry)
        pillars[key] = {
            "raw": raw,
            "n": n,
            "fset": fset,
            "x_q": x_q,
            "ocrs_beh": ocrs_beh,
            "simplices": simplices,
            "automorphism": tuple(int(v) for v in raw["automorphism"]) if "automorphism" in raw else None,
        }
    return {"blowup": blowup, "pillars": pillars}


def generate_appendix_h_tex() -> str:
    """Generate the complete self-contained LaTeX body of Appendix H."""
    require_no_optimize()
    data = load_certificate_data()
    blowup = data["blowup"]
    pillars = data["pillars"]

    out: list[str] = [BEGIN_MARKER]

    # H.1: BlowUp_s(CycArc(4, 2))
    primal = blowup["ocrs_limit_primal"]
    p_empty = Fraction(*primal["p_empty"])
    p_pair = Fraction(*primal["p_pair_each"])
    alaei = [Fraction(*pair) for pair in primal["alaei_rank1_cond_probs_by_seen_count"]]
    orbits = blowup["cone_e_d4_orbits"]
    for orb_name, orb in orbits.items():
        non1 = [row for row in orb["tail_cond_accept"] if row["prob"] != [1, 1]]
        if non1:
            _fail(f"BlowUp orbit {orb_name} has {len(non1)} non-unit tail_cond_accept entries; update exporter.")

    out.extend(
        [
            "\\subsection{Explicit Policies for Theorem~\\ref{thm:blowup-c4} (\\texorpdfstring{$\\mathrm{BlowUp}_s(\\mathrm{CycArc}(4, 2))$}{BlowUp-s(CycArc(4, 2))})}",
            "\\label{app:policies-blowup}",
            "",
            "\\paragraph{Oblivious OCRS primal policy (\\texttt{BLOWUP-OCRS}; selectability $\\frac{8}{23}$ for all $s \\ge 1$).}",
            (
                f"Before arrivals, sample the active block support $U$ with "
                f"$p_\\emptyset = \\texttt{{{_fmt_frac(p_empty)}}}$ and "
                f"$p_{{\\{{i, i+1\\}}}} = \\texttt{{{_fmt_frac(p_pair)}}}$ for each $i \\in \\Z_4$. "
                "Accept every active element $e \\in B_b$ whenever $b \\in U$. "
                "When $U = \\{i, i+1\\}$, accept tail $t_i$ whenever it is active. "
                "When $U = \\emptyset$, run Alaei's rank-1 rule on the four tails: if no tail has been accepted and "
                "exactly $k \\in \\{0, 1, 2, 3\\}$ prior tails have arrived, accept the arriving active tail with probability "
                f"$\\texttt{{[{', '.join(_fmt_frac(q) for q in alaei)}]}}_k$."
            ),
            "",
            "\\paragraph{Ex-ante PI policies on the three $D_4$ orbits (\\texttt{BLOWUP-PI-ORBITS}; ratio $\\ge \\frac{35}{97}$ for all $s \\ge 1$).}",
            (
                "Fix a canonical tail-weight cone representative $\\tau = (\\tau_0, \\tau_1, \\tau_2, \\tau_3)$ "
                "with $u_{4+\\tau_0} \\le u_{4+\\tau_1} \\le u_{4+\\tau_2} \\le u_{4+\\tau_3}$. "
                "Pre-sample a feasible prefix support $U$ from $p_U$ in Table~\\ref{tab:blowup-policies}, "
                "and accept every active prefix element in $\\bigcup_{b \\in U} B_b$. "
                "On the tails, greedily accept the first active compatible tail in $T(U)$ with conditional probability $\\texttt{1}$. "
                "The remaining $21$ cones in $\\Delta_8$ follow by $D_4$ symmetry."
            ),
            "",
            "\\begin{table}[htbp]",
            "\\centering",
            "\\scriptsize",
            "\\setlength{\\tabcolsep}{3.5pt}",
            "\\begin{tabular}{@{}lcccccccccc@{}}",
            "\\toprule",
            "\\textbf{Orbit (Cone)} & $\\emptyset$ & $\\{0\\}$ & $\\{1\\}$ & $\\{2\\}$ & $\\{3\\}$ & $\\{0,1\\}$ & $\\{1,2\\}$ & $\\{2,3\\}$ & $\\{3,0\\}$ & \\textbf{Min ratio} \\\\",
            "\\midrule",
        ]
    )
    for orb_key, disp_name in (
        ("orbit_adj_0123", "adj (0,1,2,3)"),
        ("orbit_mid_1023", "mid (1,0,2,3)"),
        ("orbit_opp_0213", "opp (0,2,1,3)"),
    ):
        orb = orbits[orb_key]
        pu_cells = " & ".join(f"\\texttt{{{_fmt_frac(Fraction(*p))}}}" for p in orb["p_u"])
        min_r = _fmt_frac(Fraction(*orb["certified_min_ratio"]))
        out.append(f"\\texttt{{{disp_name}}} & {pu_cells} & \\texttt{{{min_r}}} \\\\")
    out.extend(
        [
            "\\bottomrule",
            "\\end{tabular}",
            "\\caption{Exact rational pre-sampling distributions $p_U$ for the three $D_4$-orbit ex-ante PI policies of Theorem~\\ref{thm:blowup-c4}. On all three orbits, every reachable compatible active tail is accepted deterministically (conditional probability~$1$).}",
            "\\label{tab:blowup-policies}",
            "\\end{table}",
            "",
        ]
    )

    # Decoding legend for Theorems 4.4, 4.5, 4.6
    out.extend(
        [
            "\\FloatBarrier",
            "\\subsection{Compact Encoding for Theorems~\\ref{thm:ks4}--\\ref{thm:k23m}}",
            "\\label{app:policies-encoding}",
            (
                "We encode each ordered history $h$ as a string of two-character tokens, writing \\texttt{emp} for the empty history. "
                "Token \\texttt{e-} records inactive arrival $(e, 0, 0)$, \\texttt{e0} records active rejection $(e, 1, 0)$, "
                "and \\texttt{e1} records active acceptance $(e, 1, 1)$. "
                "Each entry \\texttt{e:p} gives acceptance probability $p \\in [0, 1) \\cap \\mathbb{Q}$ when active element $e$ "
                "arrives after history $h$ with $S(h) \\cup \\{e\\} \\in \\F$. "
                "Every unlisted reachable feasible pair $(h, e)$ is accepted with probability~$1$, "
                "and every infeasible pair is rejected with probability~$0$."
            ),
            "",
        ]
    )

    # H.2: KS4
    ks4 = pillars["KS4"]
    out.extend(
        [
            "\\subsection{Explicit Policies for Theorem~\\ref{thm:ks4} (\\texorpdfstring{$\\F_{\\mathrm{KS4}}$, $n = 4$}{F-KS4, n = 4})}",
            "\\label{app:policies-ks4}",
            "This subsection lists the exact rational oblivious OCRS primal policy and both half-simplex ex-ante PI policies $\\pi_A, \\pi_B$ for $\\F_{\\mathrm{KS4}}$.",
            "",
        ]
    )
    for tag, title, beh in (
        ("KS4-OCRS", "Oblivious OCRS primal policy, selectability $\\frac{39}{55}$", ks4["ocrs_beh"]),
        ("KS4-PI-SA", "Ex-ante PI policy $\\pi_A$ on $S_A$ ($u_0 \\ge \\frac{3}{4} u_3$), ratio $\\frac{21}{29}$", ks4["simplices"][0]["behavior"]),
        ("KS4-PI-SB", "Ex-ante PI policy $\\pi_B$ on $S_B$ ($u_0 \\le \\frac{3}{4} u_3$), ratio $\\frac{21}{29}$", ks4["simplices"][1]["behavior"]),
    ):
        rn1 = _extract_reachable_non1(ks4["n"], ks4["fset"], beh)
        rows = [
            (_encode_history(h), ", ".join(f"{e}:{_fmt_frac(p)}" for e, p in mp.items()))
            for h, mp in rn1.items()
        ]
        out.extend(_format_two_col_policy_tables(tag, title, rows))

    # H.3: TP5
    tp5 = pillars["TP5"]
    out.extend(
        [
            "\\Needspace{18\\baselineskip}",
            "\\subsection{Explicit Policies for Theorem~\\ref{thm:tp5} (\\texorpdfstring{$\\mathrm{TP}_5$, $n = 5$}{TP-5, n = 5})}",
            "\\label{app:policies-tp5}",
            (
                "For the half-simplex $S_-$ ($u_1 \\le u_2$), the policy $\\pi_-$ is obtained directly from $\\pi_+$ "
                "by applying the exact matroid and marginal automorphism $(0 \\leftrightarrow 3,\\, 1 \\leftrightarrow 2,\\, 4 \\leftrightarrow 4)$ "
                "to all element indices."
            ),
            "",
        ]
    )
    for tag, title, beh in (
        ("TP5-OCRS", "Oblivious OCRS primal policy, selectability $\\frac{8}{13}$", tp5["ocrs_beh"]),
        ("TP5-PI-PLUS", "Ex-ante PI policy $\\pi_+$ on $S_+$ ($u_1 \\ge u_2$), ratio $\\frac{5}{8}$", tp5["simplices"][0]["behavior"]),
    ):
        rn1 = _extract_reachable_non1(tp5["n"], tp5["fset"], beh)
        rows = [
            (_encode_history(h), ", ".join(f"{e}:{_fmt_frac(p)}" for e, p in mp.items()))
            for h, mp in rn1.items()
        ]
        out.extend(_format_two_col_policy_tables(tag, title, rows))

    # H.4: K_{2,3}-e
    k23 = pillars["K23M"]
    out.extend(
        [
            "\\Needspace{18\\baselineskip}",
            "\\subsection{Explicit Policies for Theorem~\\ref{thm:k23m} (\\texorpdfstring{$K_{2,3}-e$, $n = 5$}{K(2,3)-e, n = 5})}",
            "\\label{app:policies-k23m}",
            (
                "For the half-simplex $S_-$ ($u_0 \\le u_1$), the policy $\\pi_-$ is obtained directly from $\\pi_+$ "
                "by applying the exact graph and marginal automorphism $(0 \\leftrightarrow 1,\\, 3 \\leftrightarrow 4,\\, 2 \\leftrightarrow 2)$ "
                "to all edge indices."
            ),
            "",
        ]
    )
    for tag, title, beh in (
        ("K23M-OCRS", "Oblivious OCRS primal policy, selectability $\\frac{1}{2}$", k23["ocrs_beh"]),
        ("K23M-PI-PLUS", "Ex-ante PI policy $\\pi_+$ on $S_+$ ($u_0 \\ge u_1$), ratio $\\frac{22}{43}$", k23["simplices"][0]["behavior"]),
    ):
        rn1 = _extract_reachable_non1(k23["n"], k23["fset"], beh)
        rows = [
            (_encode_history(h), ", ".join(f"{e}:{_fmt_frac(p)}" for e, p in mp.items()))
            for h, mp in rn1.items()
        ]
        out.extend(_format_two_col_policy_tables(tag, title, rows))

    out.append(END_MARKER)
    return "\n".join(out)


def _strip_comments(tex: str) -> str:
    cleaned: list[str] = []
    for line in tex.splitlines():
        buf: list[str] = []
        i = 0
        while i < len(line):
            ch = line[i]
            if ch == "\\" and i + 1 < len(line):
                buf.append(ch)
                buf.append(line[i + 1])
                i += 2
            elif ch == "%":
                break
            else:
                buf.append(ch)
                i += 1
        cleaned.append("".join(buf))
    return "\n".join(cleaned)


def _parse_policy_tables_from_tex(tex_text: str) -> dict[str, Any]:
    """Parse rendered Appendix H policies straight back from comment-stripped LaTeX source."""
    cleaned = _strip_comments(tex_text)

    # 1. Parse BlowUp OCRS primal sentence
    m_bo = re.search(
        r"\\texttt\{BLOWUP-OCRS\}.*?p_\\emptyset\s*=\s*\\texttt\{([^}]+)\}.*?"
        r"\\texttt\{([^}]+)\}.*?\\texttt\{\[([^\]]+)\]\}",
        cleaned,
        re.DOTALL,
    )
    if not m_bo:
        _fail("Could not parse BLOWUP-OCRS primal specification from LaTeX source.")
    bo_p_empty = _parse_frac_str(m_bo.group(1))
    bo_p_pair = _parse_frac_str(m_bo.group(2))
    bo_alaei = [_parse_frac_str(tok) for tok in m_bo.group(3).split(",")]

    # 2. Parse BlowUp orbit table
    m_tab = re.search(
        r"\\label\{tab:blowup-policies\}",
        cleaned,
    )
    if not m_tab:
        _fail("Could not locate tab:blowup-policies in LaTeX source.")
    orbit_rows: dict[str, tuple[list[Fraction], Fraction]] = {}
    for disp_name, orb_key in (
        ("adj (0,1,2,3)", "orbit_adj_0123"),
        ("mid (1,0,2,3)", "orbit_mid_1023"),
        ("opp (0,2,1,3)", "orbit_opp_0213"),
    ):
        pat = re.compile(
            r"\\texttt\{" + re.escape(disp_name) + r"\}\s*&([^\n]+)\\\\"
        )
        mo = pat.search(cleaned)
        if not mo:
            _fail(f"Missing BlowUp orbit row {disp_name!r} in LaTeX source.")
        cells = re.findall(r"\\texttt\{([^}]+)\}", mo.group(1))
        if len(cells) != 10:
            _fail(f"Expected 10 rational cells for {disp_name!r}, found {len(cells)}")
        orbit_rows[orb_key] = ([_parse_frac_str(c) for c in cells[:9]], _parse_frac_str(cells[9]))

    # 2b. Verify explicit conditional tail-acceptance rule statement for BlowUp orbits
    m_tail_rule = re.search(
        r"accept the first active compatible tail in \$T\(U\)\$ with conditional probability\s*\$?\\texttt\{([^}]+)\}\$?",
        cleaned,
    )
    if not m_tail_rule or _parse_frac_str(m_tail_rule.group(1)) != Fraction(1):
        _fail("Missing or altered BlowUp tail conditional probability '1' statement in LaTeX source.")

    # 2c. Parse printed automorphism involutions for TP5 and K23M directly from LaTeX
    def _parse_automorphism_for_label(label_name: str, n_items: int) -> list[int]:
        m_lbl = re.search(r"\\label\{" + re.escape(label_name) + r"\}(.{0,400})", cleaned, re.DOTALL)
        if not m_lbl:
            _fail(f"Missing section label {label_name!r} for automorphism parsing.")
        snippet = m_lbl.group(1)
        m_auto = re.search(r"automorphism\s*\$\(([^$]+)\)\$", snippet)
        if not m_auto:
            _fail(f"Missing printed automorphism formula after label {label_name!r}.")
        mapping: dict[int, int] = {}
        for part in m_auto.group(1).replace("\\,", "").split(","):
            tok = part.strip()
            if not tok:
                continue
            m_pair = re.fullmatch(r"(\d+)\s*\\leftrightarrow\s*(\d+)", tok)
            if not m_pair:
                _fail(f"Malformed automorphism pair {tok!r} in {label_name!r}.")
            a_i, b_i = int(m_pair.group(1)), int(m_pair.group(2))
            if not (0 <= a_i < n_items and 0 <= b_i < n_items):
                _fail(f"Out-of-range automorphism index in {tok!r} for {label_name!r}.")
            if a_i in mapping or (b_i != a_i and b_i in mapping):
                _fail(f"Duplicate automorphism index in {tok!r} for {label_name!r}.")
            mapping[a_i] = b_i
            mapping[b_i] = a_i
        if len(mapping) != n_items or set(mapping.keys()) != set(range(n_items)):
            _fail(f"Incomplete automorphism parsed for {label_name!r}: {mapping}")
        return [mapping[i] for i in range(n_items)]

    parsed_automorphisms = {
        "TP5": _parse_automorphism_for_label("app:policies-tp5", 5),
        "K23M": _parse_automorphism_for_label("app:policies-k23m", 5),
    }

    # 3. Parse all 7 compact pillar behavior policy sections strictly row-by-row (fail-closed)
    tags = (
        ("KS4-OCRS", 4),
        ("KS4-PI-SA", 4),
        ("KS4-PI-SB", 4),
        ("TP5-OCRS", 5),
        ("TP5-PI-PLUS", 5),
        ("K23M-OCRS", 5),
        ("K23M-PI-PLUS", 5),
    )
    parsed_pillars: dict[str, dict[tuple[tuple[int, int, int], ...], dict[int, Fraction]]] = {}
    para_pat = re.compile(r"\\(?:policyhead|paragraph)\{[^\n]*\(\\texttt\{([A-Z0-9-]+)\}[;,]")
    matches = list(para_pat.finditer(cleaned))
    tag_spans: dict[str, str] = {}
    for idx, m in enumerate(matches):
        tname = m.group(1)
        if tname in tag_spans:
            _fail(f"Duplicate policy section tag {tname!r} in LaTeX source.")
        start = m.end()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(cleaned)
        sec_cut = re.search(r"\\(?:subsection|section|bibliographystyle|end\{document\})", cleaned[start:end])
        if sec_cut:
            end = start + sec_cut.start()
        tag_spans[tname] = cleaned[start:end]

    def _iter_table_envs(block_text: str) -> list[tuple[str, str]]:
        """Extract (env_name, body) for tabular/longtable with balanced-brace column specs."""
        out_envs: list[tuple[str, str]] = []
        begin_re = re.compile(r"\\begin\{(tabular|longtable)\}(?:\[[^\]]*\])?\s*\{")
        pos = 0
        while pos < len(block_text):
            m_b = begin_re.search(block_text, pos)
            if not m_b:
                break
            env_name = m_b.group(1)
            # Scan balanced braces for the column specification argument
            depth = 1
            j = m_b.end()
            while j < len(block_text) and depth > 0:
                if block_text[j] == "\\" and j + 1 < len(block_text):
                    j += 2
                    continue
                if block_text[j] == "{":
                    depth += 1
                elif block_text[j] == "}":
                    depth -= 1
                j += 1
            if depth != 0:
                _fail(f"Unbalanced column-spec braces in \\begin{{{env_name}}}.")
            end_tok = f"\\end{{{env_name}}}"
            end_pos = block_text.find(end_tok, j)
            if end_pos == -1:
                _fail(f"Unclosed \\begin{{{env_name}}} environment.")
            out_envs.append((env_name, block_text[j:end_pos]))
            pos = end_pos + len(end_tok)
        return out_envs

    cell_tt_pat = re.compile(r"^\s*\\texttt\{([^}]+)\}\s*$")

    def _parse_cell_pair(
        h_cell: str,
        v_cell: str,
        n_items: int,
        tname: str,
        pol: dict[tuple[tuple[int, int, int], ...], dict[int, Fraction]],
    ) -> None:
        mh = cell_tt_pat.fullmatch(h_cell)
        mv = cell_tt_pat.fullmatch(v_cell)
        if not mh or not mv:
            _fail(f"Malformed table cell pair ({h_cell!r}, {v_cell!r}) in {tname!r}")
        h_code, val_str = mh.group(1).strip(), mv.group(1).strip()
        h_tup = _decode_history(h_code, n_items)
        if h_tup in pol:
            _fail(f"Duplicate history {h_code!r} in policy {tname!r}")
        if not val_str:
            _fail(f"Empty probability list for history {h_code!r} in {tname!r}")
        mp: dict[int, Fraction] = {}
        for item_tok in val_str.split(","):
            item_tok = item_tok.strip()
            if not item_tok:
                _fail(f"Trailing or empty token in {val_str!r} for {tname!r} history {h_code!r}")
            if ":" not in item_tok:
                _fail(f"Malformed item:prob token {item_tok!r} in {tname!r}")
            e_s, p_s = item_tok.split(":", 1)
            if not re.fullmatch(r"\d+", e_s.strip()):
                _fail(f"Non-integer item id {e_s!r} in {tname!r} history {h_code!r}")
            e_i = int(e_s.strip())
            if not (0 <= e_i < n_items) or e_i in mp:
                _fail(f"Invalid or duplicate item {e_i} in {tname!r} history {h_code!r}")
            p_q = _parse_frac_str(p_s)
            if p_q < 0 or p_q >= 1:
                _fail(f"Non-unit table entry {p_q} out of [0, 1) in {tname!r}")
            mp[e_i] = p_q
        pol[h_tup] = mp

    for tname, n in tags:
        if tname not in tag_spans:
            _fail(f"Missing policy section tag {tname!r} in LaTeX source.")
        block = tag_spans[tname]
        tabulars = _iter_table_envs(block)
        if not tabulars:
            _fail(f"No tabular/longtable environment found for policy {tname!r}.")
        pol: dict[tuple[tuple[int, int, int], ...], dict[int, Fraction]] = {}
        for env_name, tab_body in tabulars:
            if env_name == "longtable":
                m_lt = re.search(r"\\endlastfoot(.*)", tab_body, re.DOTALL)
                if not m_lt:
                    _fail(f"Missing \\endlastfoot inside longtable for {tname!r}.")
                body_text = m_lt.group(1)
            else:
                m_mid = re.search(r"\\midrule(.*?)\\bottomrule", tab_body, re.DOTALL)
                if not m_mid:
                    _fail(f"Missing \\midrule...\\bottomrule inside tabular for {tname!r}.")
                body_text = m_mid.group(1)
            for raw_row in body_text.split("\\\\"):
                row_s = raw_row.strip()
                if not row_s:
                    continue
                cols = row_s.split("&")
                if len(cols) != 4:
                    _fail(f"Expected 4 columns in paired row of {tname!r}, got {len(cols)}: {row_s!r}")
                _parse_cell_pair(cols[0], cols[1], n, tname, pol)
                if cols[2].strip() or cols[3].strip():
                    _parse_cell_pair(cols[2], cols[3], n, tname, pol)
        parsed_pillars[tname] = pol

    return {
        "blowup_ocrs": {"p_empty": bo_p_empty, "p_pair": bo_p_pair, "alaei": bo_alaei},
        "blowup_orbits": orbit_rows,
        "automorphisms": parsed_automorphisms,
        "pillars": parsed_pillars,
    }


def _build_complete_behavior_from_non1(
    n: int,
    fset: set[frozenset[int]],
    non1_map: dict[tuple[tuple[int, int, int], ...], dict[int, Fraction]],
) -> dict[tuple[tuple[int, int, int], ...], dict[int, Fraction]]:
    """Expand sparse non-unit table into a complete Model-A behavior dict via default-accept-1 rule."""
    beh: dict[tuple[tuple[int, int, int], ...], dict[int, Fraction]] = {}

    def walk(h: tuple[tuple[int, int, int], ...], sel: frozenset[int]) -> None:
        used = {t[0] for t in h}
        for e in range(n):
            if e in used:
                continue
            if (sel | {e}) not in fset:
                walk(h + ((e, 0, 0),), sel)
                walk(h + ((e, 1, 0),), sel)
                continue
            p = non1_map.get(h, {}).get(e, Fraction(1))
            beh.setdefault(h, {})[e] = p
            walk(h + ((e, 0, 0),), sel)
            if p > 0:
                walk(h + ((e, 1, 1),), sel | {e})
            if p < 1:
                walk(h + ((e, 1, 0),), sel)

    walk((), frozenset())
    return beh


def verify_appendix_h_in_tex(tex_path: Path) -> dict[str, Any]:
    """Parse Appendix H from `tex_path` and verify 100% zero-transcription-error equivalence + simulation."""
    require_no_optimize()
    if str(SRC_DIR) not in sys.path:
        sys.path.insert(0, str(SRC_DIR))
    from oblivious_ocrs.verify_certificates import (
        apply_automorphism_behavior,
        simulate_model_a_pure_fraction,
    )

    tex_text = tex_path.read_text(encoding="utf-8")
    parsed = _parse_policy_tables_from_tex(tex_text)
    data = load_certificate_data()
    blowup = data["blowup"]
    pillars = data["pillars"]

    # 1. Cross-check BlowUp OCRS + 3 D_4 orbits AND simulate independently from parsed LaTeX!
    primal_json = blowup["ocrs_limit_primal"]
    bo = parsed["blowup_ocrs"]
    if bo["p_empty"] < 0 or bo["p_pair"] < 0 or bo["p_empty"] + 4 * bo["p_pair"] != Fraction(1):
        _fail(f"Parsed BLOWUP-OCRS distribution does not sum to 1: p_empty={bo['p_empty']}, p_pair={bo['p_pair']}")
    if len(bo["alaei"]) != 4 or any(q < 0 or q > 1 for q in bo["alaei"]):
        _fail(f"Parsed BLOWUP-OCRS Alaei vector out of [0, 1]: {bo['alaei']}")
    if (
        bo["p_empty"] != Fraction(*primal_json["p_empty"])
        or bo["p_pair"] != Fraction(*primal_json["p_pair_each"])
        or bo["alaei"] != [Fraction(*p) for p in primal_json["alaei_rank1_cond_probs_by_seen_count"]]
    ):
        _fail("Parsed BLOWUP-OCRS parameters do not match cert_blowup_cycarc4_exact.json.")

    # Simulate parsed BlowUp OCRS over all 24 tail perms x 16 masks
    all24 = list(itertools.permutations(range(4)))
    y_tail = (Fraction(1, 4),) * 4
    mask_probs = [
        (
            mask,
            Fraction(1, 4) ** mask.bit_count() * Fraction(3, 4) ** (4 - mask.bit_count()),
        )
        for mask in range(16)
    ]
    min_bo_tail = Fraction(2)
    for sig in all24:
        acc_tot = [Fraction(0)] * 4
        for mask, pr_m in mask_probs:
            prob_free = bo["p_empty"] * pr_m
            for pos, e in enumerate(sig):
                if (mask >> e) & 1:
                    take = prob_free * bo["alaei"][pos]
                    acc_tot[e] += take
                    prob_free -= take
            for i in range(4):
                if (mask >> i) & 1:
                    acc_tot[i] += bo["p_pair"] * pr_m
        for j in range(4):
            sel = acc_tot[j] / y_tail[j]
            if sel < min_bo_tail:
                min_bo_tail = sel
    if min_bo_tail != Fraction(8, 23) or 2 * bo["p_pair"] != Fraction(8, 23):
        _fail(f"Parsed BLOWUP-OCRS simulation failed: tail={min_bo_tail}, pref={2 * bo['p_pair']}")

    # Simulate parsed BlowUp 3 orbits (default tail accept prob = 1 on all compatible active tails)
    states = [(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (0, 2), (1, 2), (2, 2), (3, 2)]
    state_blocks = [frozenset((st + k) % 4 for k in range(ln)) for st, ln in states]
    maximal_blocks = [frozenset({j, (j + 1) % 4}) for j in range(4)]
    compat = [{j for j in range(4) if sb.issubset(maximal_blocks[j])} for sb in state_blocks]
    blowup_orbit_mins: dict[str, str] = {}
    for orb_key, orb in blowup["cone_e_d4_orbits"].items():
        if any(row["prob"] != [1, 1] for row in orb["tail_cond_accept"]):
            _fail(f"Certificate BlowUp orbit {orb_key} has non-unit tail_cond_accept entry.")
        p_u_tex, min_tex = parsed["blowup_orbits"][orb_key]
        if any(q < 0 for q in p_u_tex) or sum(p_u_tex, Fraction(0)) != Fraction(1):
            _fail(f"Parsed BlowUp orbit {orb_key} p_U is not a valid probability distribution: {p_u_tex}")
        p_u_json = [Fraction(*p) for p in orb["p_u"]]
        min_json = Fraction(*orb["certified_min_ratio"])
        if p_u_tex != p_u_json or min_tex != min_json:
            _fail(f"Parsed BlowUp orbit {orb_key} differs from JSON certificate.")
        verts = [tuple(Fraction(*c) for c in row) for row in orb["vertices"]]
        pref_cov = [sum((p_u_tex[ui] for ui in range(9) if b in state_blocks[ui]), Fraction(0)) for b in range(4)]
        tail_sel: dict[tuple[tuple[int, ...], int], Fraction] = {}
        for sig in all24:
            acc_tot = [Fraction(0)] * 4
            for ui in range(9):
                pu = p_u_tex[ui]
                if pu == 0:
                    continue
                cset = compat[ui]
                for mask, pr_m in mask_probs:
                    for e in sig:
                        if ((mask >> e) & 1) and (e in cset):
                            acc_tot[e] += pu * pr_m
                            break
            for j in range(4):
                tail_sel[(sig, j)] = acc_tot[j] / y_tail[j]
        orb_min = min(
            sum((vt[b] * pref_cov[b] for b in range(4)), Fraction(0))
            + sum((vt[4 + j] * tail_sel[(sig, j)] for j in range(4)), Fraction(0))
            for vt in verts
            for sig in all24
        )
        if orb_min != min_json or orb_min < Fraction(35, 97):
            _fail(f"Parsed BlowUp orbit {orb_key} simulated min {orb_min} != {min_json}")
        blowup_orbit_mins[orb_key] = str(orb_min)

    # 2. Cross-check all 7 pillar behavior tables + full pure-Fraction simulation!
    summary_pillars: dict[str, dict[str, Any]] = {}
    specs = (
        ("KS4", "KS4-OCRS", "KS4-PI-SA", "KS4-PI-SB", Fraction(39, 55), Fraction(21, 29)),
        ("TP5", "TP5-OCRS", "TP5-PI-PLUS", None, Fraction(8, 13), Fraction(5, 8)),
        ("K23M", "K23M-OCRS", "K23M-PI-PLUS", None, Fraction(1, 2), Fraction(22, 43)),
    )
    for pkey, ocrs_tag, pi_a_tag, pi_b_tag, exp_ocrs, exp_pi in specs:
        p = pillars[pkey]
        n, fset, x_q = p["n"], p["fset"], p["x_q"]

        # Exact set equality on reachable non-1 rules for OCRS
        exp_ocrs_non1 = _extract_reachable_non1(n, fset, p["ocrs_beh"])
        got_ocrs_non1 = parsed["pillars"][ocrs_tag]
        if got_ocrs_non1 != exp_ocrs_non1:
            _fail(f"Transcription mismatch in {ocrs_tag}: parsed != certificate reachable non-1 table.")
        beh_ocrs_tex = _build_complete_behavior_from_non1(n, fset, got_ocrs_non1)
        profs_ocrs = simulate_model_a_pure_fraction(n, fset, x_q, beh_ocrs_tex)
        min_ocrs = min(profs_ocrs[sig][i] for sig in profs_ocrs for i in range(n))
        if min_ocrs != exp_ocrs:
            _fail(f"Parsed {ocrs_tag} simulated selectability {min_ocrs} != {exp_ocrs}")

        # Exact set equality on simplex[0]
        exp_a_non1 = _extract_reachable_non1(n, fset, p["simplices"][0]["behavior"])
        got_a_non1 = parsed["pillars"][pi_a_tag]
        if got_a_non1 != exp_a_non1:
            _fail(f"Transcription mismatch in {pi_a_tag}: parsed != certificate reachable non-1 table.")
        beh_a_tex = _build_complete_behavior_from_non1(n, fset, got_a_non1)

        if pi_b_tag is not None:
            exp_b_non1 = _extract_reachable_non1(n, fset, p["simplices"][1]["behavior"])
            got_b_non1 = parsed["pillars"][pi_b_tag]
            if got_b_non1 != exp_b_non1:
                _fail(f"Transcription mismatch in {pi_b_tag}: parsed != certificate reachable non-1 table.")
            beh_b_tex = _build_complete_behavior_from_non1(n, fset, got_b_non1)
            b_hist_count = len(got_b_non1)
        else:
            auto_json = p["automorphism"]
            auto_tex = parsed["automorphisms"].get(pkey)
            if auto_json is None or auto_tex is None or tuple(auto_tex) != tuple(auto_json):
                _fail(f"Printed automorphism mismatch for {pkey}: tex={auto_tex} vs json={auto_json}")
            beh_b_tex = apply_automorphism_behavior(beh_a_tex, tuple(auto_tex))
            b_hist_count = len(got_a_non1)

        profs_a = simulate_model_a_pure_fraction(n, fset, x_q, beh_a_tex)
        profs_b = simulate_model_a_pure_fraction(n, fset, x_q, beh_b_tex)
        lb_a = min(
            sum((vt[i] * pr[i] for i in range(n)), Fraction(0))
            for vt in p["simplices"][0]["verts"]
            for pr in profs_a.values()
        )
        lb_b = min(
            sum((vt[i] * pr[i] for i in range(n)), Fraction(0))
            for vt in p["simplices"][1]["verts"]
            for pr in profs_b.values()
        )
        lb_glob = min(lb_a, lb_b)
        if lb_glob != exp_pi:
            _fail(f"Parsed {pkey} PI policies simulated global LB {lb_glob} != {exp_pi}")

        summary_pillars[pkey] = {
            "ocrs_histories": len(got_ocrs_non1),
            "pi_a_histories": len(got_a_non1),
            "pi_b_histories": b_hist_count,
            "simulated_ocrs": str(min_ocrs),
            "simulated_pi_lb": str(lb_glob),
        }

    return {
        "status": "PASS",
        "tex_path": str(tex_path),
        "zero_transcription_error": True,
        "blowup_ocrs_simulated": str(min_bo_tail),
        "blowup_orbit_mins": blowup_orbit_mins,
        "pillars": summary_pillars,
    }


def update_tex_in_place(tex_path: Path) -> None:
    """Replace the auto-generated Appendix H block inside `tex_path` deterministically."""
    require_no_optimize()
    src = tex_path.read_text(encoding="utf-8")
    b_idx = src.find(BEGIN_MARKER)
    e_idx = src.find(END_MARKER)
    if b_idx == -1 or e_idx == -1 or e_idx < b_idx:
        _fail(f"Auto-generated Appendix H markers not found in {tex_path}")
    fragment = generate_appendix_h_tex()
    updated = src[:b_idx] + fragment + src[e_idx + len(END_MARKER) :]
    tex_path.write_text(updated, encoding="utf-8", newline="\n")


def main(argv: list[str] | None = None) -> int:
    require_no_optimize()
    parser = argparse.ArgumentParser(description="Export and round-trip verify Appendix B rational policy tables.")
    parser.add_argument("--tex", type=Path, default=DEFAULT_MAIN_TEX, help="Target LaTeX file (default: paper/main.tex).")
    parser.add_argument("--update-tex", action="store_true", help="Update the auto-generated Appendix B block in --tex.")
    parser.add_argument("--verify-tex", action="store_true", help="Parse Appendix B back from --tex and verify exact simulation.")
    parser.add_argument("--print-tex", action="store_true", help="Print generated Appendix B LaTeX fragment to stdout.")
    args = parser.parse_args(argv)

    try:
        if args.print_tex:
            print(generate_appendix_h_tex())
            return 0
        if args.update_tex:
            update_tex_in_place(args.tex)
        if args.verify_tex or not (args.update_tex or args.print_tex):
            rep = verify_appendix_h_in_tex(args.tex)
            print(json.dumps(rep, indent=2))
    except Exception as exc:  # noqa: BLE001
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
