#!/usr/bin/env python3
"""Deterministic analytical-geometry & TikZ-standalone figure generator for `oblivious-ocrs`.

Builds all external vector figures in `paper/figures/`:
1. `fig1_ks4_trilogy.pdf` (offline `TikZ standalone` 3-panel equal-height strip, height <= 185pt):
   (a) Prefix causality deadlock on F_KS4;
   (b) Dual manifold geometry: rank-1 mu*w^T vs. rank-2 coupling Lambda*;
   (c) 1-bit hyperplane bisection of Delta_4 (c_PI = 21/29).
2. `fig2a_blowup_ring.pdf` (offline `TikZ standalone` ring topology of BlowUp_s(CycArc(4, 2))).
3. `fig2b_cycarc_collapse.pdf` (exact s -> infinity HiGHS LP solver over contiguous cyclic arcs):
   Cyclic-shift mirage (> 1.067) vs. best tested order (cyclic, even-odd, sigma_NC) and
   asymptotic collapse of sigma_NC to 1.00 as k, s -> infinity (Theorem 5.4).

Domain palette: `tcs_econcs` (#1F5A96, #C44E1C, #1F2933, #64748B).
Zero bare runtime `assert` statements; fails closed under Python `-O` / `PYTHONOPTIMIZE`.
"""

from __future__ import annotations

import argparse
import json
import math
import os
import sys
from pathlib import Path
from typing import Any

PLOT_SCRIPT_MODE = "analytical_geometry"

REPO_ROOT = Path(__file__).resolve().parents[1]

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

TCS_BLUE = "#1F5A96"
TCS_VERMILION = "#C44E1C"
TCS_INK = "#1F2933"
TCS_SLATE = "#64748B"
TCS_GRID = "#D9E2EC"
TCS_TINT = "#EEF4FA"

SOURCE_DATE_EPOCH_LOCK = "1704067200"

def _save_dual_figure_impl(
    fig: Any,
    pdf_out: Path,
    png_out: Path | None = None,
    *,
    tight: bool = False,
    png_dpi: int = 180,
    audit_width_pt: float = 279.0,
    fail_pt: float = 6.5,
    warn_pt: float = 7.5,
    source_date_epoch: str = SOURCE_DATE_EPOCH_LOCK,
) -> dict[str, Any]:
    try:
        from mri.visual_kit.style import save_dual_figure  # type: ignore[import-not-found]
        return save_dual_figure(
            fig, pdf_out, png_out=png_out, tight=tight, png_dpi=png_dpi,
            audit_width_pt=audit_width_pt, fail_pt=fail_pt, warn_pt=warn_pt,
            source_date_epoch=source_date_epoch,
        )
    except ImportError:
        os.environ["SOURCE_DATE_EPOCH"] = source_date_epoch
        pdf_out.parent.mkdir(parents=True, exist_ok=True)
        bbox = "tight" if tight else None
        fig.savefig(
            pdf_out, format="pdf", bbox_inches=bbox,
            metadata={"Creator": "", "Producer": "", "Title": "", "CreationDate": None},
        )
        if png_out is not None:
            png_out.parent.mkdir(parents=True, exist_ok=True)
            fig.savefig(png_out, format="png", dpi=png_dpi, bbox_inches=bbox)
        return {"pdf": str(pdf_out), "mode": "standalone_matplotlib"}


def _compile_tikz_standalone_impl(
    tex_src: Path,
    pdf_out: Path,
    *,
    png_out: Path | None = None,
    png_dpi: int = 180,
    target_width_pt: float = 468.0,
) -> dict[str, Any]:
    try:
        from mri.visual_kit.style import compile_tikz_standalone  # type: ignore[import-not-found]
        return compile_tikz_standalone(
            tex_src, pdf_out, png_out=png_out, png_dpi=png_dpi, target_width_pt=target_width_pt
        )
    except ImportError:
        import shutil as _shutil, subprocess as _sp, tempfile as _tf
        if _shutil.which("pdflatex") is None:
            raise RuntimeError("pdflatex is required to recompile standalone TikZ figures.")
        src_text = tex_src.read_text(encoding="utf-8")
        det_hdr = "\\pdfinfoomitdate=1\\pdfsuppressptexinfo=-1\\pdftrailerid{}\n"
        if "\\documentclass" in src_text:
            full_tex = src_text if "\\pdfinfoomitdate" in src_text else (det_hdr + src_text)
        else:
            full_tex = (
                det_hdr
                + "\\documentclass[tikz,border=2pt]{standalone}\n"
                + "\\usepackage{amsmath,amssymb,tikz}\n"
                + "\\usetikzlibrary{arrows.meta,positioning,calc,fit,backgrounds,shapes.geometric}\n"
                + "\\usepackage{ai4math_visual}\n\\begin{document}\n"
                + src_text.rstrip()
                + "\n\\end{document}\n"
            )
        with _tf.TemporaryDirectory() as td:
            tdp = Path(td)
            sty_src = REPO_ROOT / "paper" / "ai4math_visual.sty"
            if sty_src.is_file():
                _shutil.copy2(sty_src, tdp / "ai4math_visual.sty")
            work_tex = tdp / tex_src.name
            work_tex.write_text(full_tex, encoding="utf-8", newline="\n")
            env = dict(os.environ)
            env["SOURCE_DATE_EPOCH"] = SOURCE_DATE_EPOCH_LOCK
            _sp.run(
                ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", work_tex.name],
                cwd=str(tdp), env=env, check=True, capture_output=True, text=True,
            )
            pdf_out.parent.mkdir(parents=True, exist_ok=True)
            _shutil.copy2(tdp / f"{tex_src.stem}.pdf", pdf_out)
        return {"pdf": str(pdf_out), "mode": "standalone_pdflatex"}


def require_no_optimize() -> None:
    env_opt = os.environ.get("PYTHONOPTIMIZE", "").strip()
    if (not __debug__) or (env_opt not in ("", "0")):
        raise RuntimeError("FIGURE_GEN_FAILURE: refusing to run under Python -O / PYTHONOPTIMIZE.")


def solve_cycarc_inf_fixed_order(k: int, order: list[int]) -> float:
    """Solve exact s -> infinity fixed-order OCRS LP on BlowUp_s(CycArc(2k, k)) for tail order `order`."""
    m = 2 * k
    y = 1.0 / float(m)

    states: list[tuple[int, ...]] = [()]
    state_tails: list[list[int]] = [list(order)]
    for length in range(1, k + 1):
        for start in range(m):
            arc = tuple((start + d) % m for d in range(length))
            compat = {(start - d) % m for d in range(k - length + 1)}
            t_ord = [j for j in order if j in compat]
            states.append(arc)
            state_tails.append(t_ord)

    n_states = len(states)
    q_offsets: list[int] = []
    cur = 1 + n_states
    for t_ord in state_tails:
        q_offsets.append(cur)
        cur += len(t_ord)
    n_vars = cur

    c_obj = np.zeros(n_vars, dtype=np.float64)
    c_obj[0] = -1.0

    # Equality: sum_u p_u = 1
    eq_rows = np.zeros(n_states, dtype=np.int32)
    eq_cols = np.arange(1, 1 + n_states, dtype=np.int32)
    eq_vals = np.ones(n_states, dtype=np.float64)
    a_eq = coo_matrix((eq_vals, (eq_rows, eq_cols)), shape=(1, n_vars)).tocsc()
    b_eq = np.array([1.0], dtype=np.float64)

    # Inequalities: block selectability + tail selectability + known-order stopping rule
    ub_r: list[int] = []
    ub_c: list[int] = []
    ub_v: list[float] = []
    row = 0

    for i in range(m):
        ub_r.append(row)
        ub_c.append(0)
        ub_v.append(1.0)
        for u, arc in enumerate(states):
            if i in arc:
                ub_r.append(row)
                ub_c.append(1 + u)
                ub_v.append(-1.0)
        row += 1

    tail_to_vars: list[list[int]] = [[] for _ in range(m)]
    for u, t_ord in enumerate(state_tails):
        off = q_offsets[u]
        for r_idx, tj in enumerate(t_ord):
            tail_to_vars[tj].append(off + r_idx)

    for j in range(m):
        ub_r.append(row)
        ub_c.append(0)
        ub_v.append(1.0)
        for v_idx in tail_to_vars[j]:
            ub_r.append(row)
            ub_c.append(v_idx)
            ub_v.append(-float(m))
        row += 1

    for u, t_ord in enumerate(state_tails):
        off = q_offsets[u]
        for r_idx in range(len(t_ord)):
            ub_r.append(row)
            ub_c.append(1 + u)
            ub_v.append(-y)
            for s_idx in range(r_idx):
                ub_r.append(row)
                ub_c.append(off + s_idx)
                ub_v.append(y)
            ub_r.append(row)
            ub_c.append(off + r_idx)
            ub_v.append(1.0)
            row += 1

    a_ub = coo_matrix((np.array(ub_v, dtype=np.float64), (np.array(ub_r), np.array(ub_c))), shape=(row, n_vars)).tocsc()
    b_ub = np.zeros(row, dtype=np.float64)

    res = linprog(c_obj, A_ub=a_ub, b_ub=b_ub, A_eq=a_eq, b_eq=b_eq, bounds=(0.0, None), method="highs")
    if not res.success:
        raise RuntimeError(f"HiGHS LP failed for k={k}: {res.message}")
    return -float(res.fun)


def compute_cycarc_ratio_series() -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Compute exact s -> infinity cyclic-shift and best-tested ratios across k = 2..16."""
    ks = [2, 3, 4, 5, 6, 8, 10, 12, 16]
    cyc_ratios: list[float] = []
    best_ratios: list[float] = []
    for k in ks:
        m = 2 * k
        c_star = (2.0 * k * k) / (8.0 * k * k - 5.0 * k + 1.0)
        ord_cyc = list(range(m))
        ord_eo = list(range(0, m, 2)) + list(range(1, m, 2))
        r_cyc = solve_cycarc_inf_fixed_order(k, ord_cyc) / c_star
        r_eo = solve_cycarc_inf_fixed_order(k, ord_eo) / c_star
        if k >= 4:
            mm = int(math.isqrt(k))
            heavy = sorted({(2 * k * r) // mm for r in range(mm)})
            light = [j for j in range(m) if j not in heavy]
            r_nc = solve_cycarc_inf_fixed_order(k, light + heavy) / c_star
        else:
            r_nc = r_cyc
        cyc_ratios.append(r_cyc)
        best_ratios.append(min(r_cyc, r_eo, r_nc))
    return np.array(ks, dtype=float), np.array(cyc_ratios, dtype=float), np.array(best_ratios, dtype=float)


def generate_fig2b_cycarc_collapse(pdf_out: Path, png_out: Path | None = None) -> dict[str, Any]:
    """Render exact LP-computed Fig. 2(b) matching the 0.60 textwidth slot (Delta height <= 0)."""
    ks, cyc_ratios, best_ratios = compute_cycarc_ratio_series()

    rc = {
        "text.usetex": False,
        "font.family": "serif",
        "font.serif": ["DejaVu Serif", "Computer Modern Roman", "Times New Roman"],
        "mathtext.fontset": "cm",
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "font.size": 9.2,
        "axes.titlesize": 9.5,
        "axes.labelsize": 9.2,
        "xtick.labelsize": 8.8,
        "ytick.labelsize": 8.8,
        "axes.edgecolor": TCS_INK,
        "axes.linewidth": 0.75,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "savefig.dpi": 300,
    }

    with plt.rc_context(rc):
        # 3.92 in = 282.2pt matches 0.62 * 465pt (~288pt) with scale ~1.0; height 1.64 in = 118pt (Delta height <= 0)
        fig, ax = plt.subplots(figsize=(3.92, 1.64))
        fig.subplots_adjust(left=0.145, right=0.975, top=0.92, bottom=0.255)

        ax.axhline(1.00, color=TCS_SLATE, linestyle="--", linewidth=0.85, zorder=1)
        ax.grid(True, axis="y", color=TCS_GRID, linestyle=":", linewidth=0.7, zorder=0)

        ax.plot(
            ks,
            cyc_ratios,
            color=TCS_VERMILION,
            linewidth=1.75,
            marker="o",
            markersize=4.2,
            markerfacecolor=TCS_VERMILION,
            markeredgecolor="white",
            markeredgewidth=0.4,
            zorder=4,
        )
        ax.plot(
            ks,
            best_ratios,
            color=TCS_BLUE,
            linewidth=1.75,
            marker="s",
            markersize=4.0,
            markerfacecolor="white",
            markeredgecolor=TCS_BLUE,
            markeredgewidth=1.2,
            zorder=5,
        )

        # Smooth asymptotic collapse indicator from k=16 toward k -> inf at ratio 1.00
        ax.annotate(
            "",
            xy=(18.6, 1.002),
            xytext=(16.0, float(best_ratios[-1])),
            arrowprops={
                "arrowstyle": "->",
                "color": TCS_BLUE,
                "lw": 1.35,
                "linestyle": "--",
                "connectionstyle": "arc3,rad=-0.22",
                "shrinkA": 3,
                "shrinkB": 2,
            },
            zorder=4,
        )

        ax.set_xlim(1.3, 19.3)
        ax.set_ylim(0.992, 1.084)
        ax.set_xticks([2, 4, 6, 8, 10, 12, 16, 18.6])
        ax.set_xticklabels(["2", "4", "6", "8", "10", "12", "16", r"$\infty$"])
        ax.set_yticks([1.00, 1.02, 1.04, 1.06, 1.08])
        ax.set_yticklabels(["1.00", "1.02", "1.04", "1.06", "1.08"])
        ax.set_xlabel(r"Arc half-length $k$", labelpad=2)
        ax.set_ylabel(r"Ratio to $c^*(k)$", labelpad=3)

        # Clean non-overlapping direct labels
        ax.text(
            10.2,
            1.0765,
            r"Cyclic shifts only (mirage $>1.067$)",
            ha="center",
            va="center",
            fontsize=8.6,
            color=TCS_VERMILION,
            bbox={"boxstyle": "round,pad=0.10", "fc": "white", "ec": "none", "alpha": 0.92},
            zorder=6,
        )
        ax.text(
            10.4,
            1.023,
            "Best tested (cyclic / even-odd / $\\sigma_{\\mathrm{NC}}$)\nThm. 5.4: $\\sigma_{\\mathrm{NC}} \\to 1.00$ as $k, s \\to \\infty$",
            ha="center",
            va="center",
            fontsize=8.5,
            color=TCS_BLUE,
            bbox={"boxstyle": "round,pad=0.14", "fc": "white", "ec": "none", "alpha": 0.94},
            zorder=6,
        )

        res = _save_dual_figure_impl(
            fig,
            pdf_out,
            png_out=png_out,
            tight=False,
            png_dpi=180,
            audit_width_pt=279.0,
            fail_pt=6.5,
            warn_pt=7.5,
            source_date_epoch=SOURCE_DATE_EPOCH_LOCK,
        )
        plt.close(fig)
        return res


def main(argv: list[str] | None = None) -> int:
    require_no_optimize()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--src-dir", type=Path, default=REPO_ROOT / "paper" / "figures")
    parser.add_argument("--fig-dir", type=Path, default=REPO_ROOT / "paper" / "figures")
    parser.add_argument("--png-dir", type=Path, default=REPO_ROOT / "work" / "fig_previews")
    args = parser.parse_args(argv)

    args.fig_dir.mkdir(parents=True, exist_ok=True)
    args.png_dir.mkdir(parents=True, exist_ok=True)

    r1 = _compile_tikz_standalone_impl(
        args.src_dir / "fig1_ks4_trilogy.tex",
        args.fig_dir / "fig1_ks4_trilogy.pdf",
        png_out=args.png_dir / "fig1_ks4_trilogy.png",
        png_dpi=180,
        target_width_pt=468.0,
    )
    r2a = _compile_tikz_standalone_impl(
        args.src_dir / "fig2a_blowup_ring.tex",
        args.fig_dir / "fig2a_blowup_ring.pdf",
        png_out=args.png_dir / "fig2a_blowup_ring.png",
        png_dpi=180,
        target_width_pt=175.0,
    )
    r2b = generate_fig2b_cycarc_collapse(
        args.fig_dir / "fig2b_cycarc_collapse.pdf",
        args.png_dir / "fig2b_cycarc_collapse.png",
    )
    print(json.dumps({"fig1": r1, "fig2a": r2a, "fig2b": r2b}, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
