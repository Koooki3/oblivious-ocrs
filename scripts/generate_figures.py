#!/usr/bin/env python3
"""Standalone deterministic analytical-geometry & TikZ-standalone figure generator for `oblivious-ocrs`.

Zero parent monorepo (`mri`) imports; runs identically in a standalone clone or inside the workspace.

Builds all external vector figures in `paper/figures/` tuned to stay >= 7.5pt effective font size
at both narrow journal width (`369pt` = `5.125in`) and standard working-paper width (`468pt`):
1. `fig1_ks4_trilogy.pdf` (offline `TikZ standalone` 3-panel equal-height strip):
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
import shutil
import subprocess
import tempfile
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


def require_no_optimize() -> None:
    env_opt = os.environ.get("PYTHONOPTIMIZE", "").strip()
    if (not __debug__) or (env_opt not in ("", "0")):
        raise RuntimeError("FIGURE_GEN_FAILURE: refusing to run under Python -O / PYTHONOPTIMIZE.")


def _resolve_pdflatex() -> str:
    found = shutil.which("pdflatex")
    if found:
        return found
    tex_dir = os.environ.get("TEX_BIN_DIR", "").strip()
    if tex_dir:
        for exe in ("pdflatex.exe", "pdflatex"):
            cand = Path(tex_dir) / exe
            if cand.is_file():
                return str(cand)
    raise FileNotFoundError("Could not locate `pdflatex` on PATH or TEX_BIN_DIR.")


def _audit_pdf_and_render_png(
    pdf_path: Path,
    *,
    png_out: Path | None,
    png_dpi: int,
    target_width_pt: float,
    fail_pt: float = 6.5,
    warn_pt: float = 7.5,
) -> dict[str, Any]:
    info: dict[str, Any] = {
        "pdf": pdf_path.name,
        "bytes": pdf_path.stat().st_size,
        "target_width_pt": target_width_pt,
    }
    try:
        import pymupdf  # type: ignore[import-untyped]
    except ImportError:
        info["pymupdf"] = "unavailable"
        return info

    doc = pymupdf.open(str(pdf_path))
    try:
        page = doc[0]
        rect = page.rect
        scale = target_width_pt / float(rect.width) if rect.width > 0 else 1.0
        sizes: list[float] = []
        for blk in page.get_text("dict").get("blocks", []):
            for ln in blk.get("lines", []):
                for sp in ln.get("spans", []):
                    txt = str(sp.get("text", "")).strip()
                    if txt:
                        sizes.append(float(sp.get("size", 0.0)) * scale)
        min_eff = min(sizes) if sizes else 0.0
        info.update(
            {
                "raw_width_pt": round(float(rect.width), 2),
                "raw_height_pt": round(float(rect.height), 2),
                "scale": round(scale, 4),
                "min_effective_font_pt": round(min_eff, 2),
                "below_fail_floor": min_eff > 0 and min_eff < fail_pt,
                "below_warn_floor": min_eff > 0 and min_eff < warn_pt,
            }
        )
        if png_out is not None:
            png_out.parent.mkdir(parents=True, exist_ok=True)
            pix = page.get_pixmap(dpi=png_dpi, alpha=False)
            pix.save(str(png_out))
            info["png"] = png_out.name
    finally:
        doc.close()
    return info


def _compile_tikz_standalone(
    tex_src: Path,
    pdf_out: Path,
    *,
    png_out: Path | None = None,
    png_dpi: int = 180,
    target_width_pt: float = 369.0,
) -> dict[str, Any]:
    pdflatex = _resolve_pdflatex()
    sty_src = REPO_ROOT / "paper" / "ai4math_visual.sty"
    with tempfile.TemporaryDirectory(prefix="tikz_fig_") as td:
        tdir = Path(td)
        shutil.copy2(tex_src, tdir / tex_src.name)
        if sty_src.is_file():
            shutil.copy2(sty_src, tdir / sty_src.name)
        env = dict(os.environ)
        env["SOURCE_DATE_EPOCH"] = SOURCE_DATE_EPOCH_LOCK
        proc = subprocess.run(
            [pdflatex, "-interaction=nonstopmode", "-halt-on-error", tex_src.name],
            cwd=str(tdir),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=90,
        )
        built_pdf = tdir / f"{tex_src.stem}.pdf"
        if proc.returncode != 0 or not built_pdf.is_file():
            raise RuntimeError(f"TikZ compilation failed for {tex_src.name}:\n{proc.stdout[-1500:]}\n{proc.stderr[-800:]}")
        pdf_out.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(built_pdf, pdf_out)
    return _audit_pdf_and_render_png(pdf_out, png_out=png_out, png_dpi=png_dpi, target_width_pt=target_width_pt)


def _save_dual_figure(
    fig: Any,
    pdf_out: Path,
    *,
    png_out: Path | None = None,
    png_dpi: int = 180,
    audit_width_pt: float = 228.8,
    fail_pt: float = 6.5,
    warn_pt: float = 7.5,
) -> dict[str, Any]:
    pdf_out.parent.mkdir(parents=True, exist_ok=True)
    prev_sde = os.environ.get("SOURCE_DATE_EPOCH")
    os.environ["SOURCE_DATE_EPOCH"] = SOURCE_DATE_EPOCH_LOCK
    try:
        fig.savefig(
            str(pdf_out),
            format="pdf",
            metadata={"Creator": "", "Producer": "", "Title": "", "Author": "", "Subject": "", "Keywords": ""},
        )
    finally:
        if prev_sde is None:
            os.environ.pop("SOURCE_DATE_EPOCH", None)
        else:
            os.environ["SOURCE_DATE_EPOCH"] = prev_sde
    return _audit_pdf_and_render_png(
        pdf_out,
        png_out=png_out,
        png_dpi=png_dpi,
        target_width_pt=audit_width_pt,
        fail_pt=fail_pt,
        warn_pt=warn_pt,
    )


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

    eq_rows = np.zeros(n_states, dtype=np.int32)
    eq_cols = np.arange(1, 1 + n_states, dtype=np.int32)
    eq_vals = np.ones(n_states, dtype=np.float64)
    a_eq = coo_matrix((eq_vals, (eq_rows, eq_cols)), shape=(1, n_vars)).tocsc()
    b_eq = np.array([1.0], dtype=np.float64)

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
    """Render exact LP-computed Fig. 2(b) staying >= 7.8pt effective font at narrow 0.62*369pt width."""
    require_no_optimize()
    ks, cyc_ratios, best_ratios = compute_cycarc_ratio_series()

    rc = {
        "text.usetex": False,
        "font.family": "serif",
        "font.serif": ["DejaVu Serif", "Computer Modern Roman", "Times New Roman"],
        "mathtext.fontset": "cm",
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "font.size": 9.8,
        "axes.titlesize": 10.0,
        "axes.labelsize": 9.8,
        "xtick.labelsize": 9.2,
        "ytick.labelsize": 9.2,
        "axes.edgecolor": TCS_INK,
        "axes.linewidth": 0.75,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "savefig.dpi": 300,
    }

    with plt.rc_context(rc):
        # 3.45 in = 248.4pt -> at 0.62*369pt = 228.8pt, scale = 0.921, keeping 9.2pt >= 8.4pt!
        fig, ax = plt.subplots(figsize=(3.45, 1.56))
        fig.subplots_adjust(left=0.175, right=0.975, top=0.91, bottom=0.275)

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
        ax.set_ylim(0.992, 1.086)
        ax.set_xticks([2, 4, 6, 8, 10, 12, 16, 18.6])
        ax.set_xticklabels(["2", "4", "6", "8", "10", "12", "16", r"$\infty$"])
        ax.set_yticks([1.00, 1.02, 1.04, 1.06, 1.08])
        ax.set_yticklabels(["1.00", "1.02", "1.04", "1.06", "1.08"])
        ax.set_xlabel(r"Arc half-length $k$", labelpad=2)
        ax.set_ylabel(r"Fixed-order / $c^*(k)$", fontsize=9.4, labelpad=3)

        ax.text(
            10.2,
            1.0775,
            r"Cyclic shifts only (mirage $>1.067$)",
            ha="center",
            va="center",
            fontsize=8.9,
            color=TCS_VERMILION,
            bbox={"boxstyle": "round,pad=0.10", "fc": "white", "ec": "none", "alpha": 0.92},
            zorder=6,
        )
        ax.text(
            11.0,
            1.0225,
            "Best tested (cyclic / even-odd / $\\sigma_{\\mathrm{NC}}$)\nThm. 5.4: $\\sigma_{\\mathrm{NC}} \\to 1.00$ as $k, s \\to \\infty$",
            ha="center",
            va="center",
            fontsize=8.6,
            color=TCS_BLUE,
            bbox={"boxstyle": "round,pad=0.12", "fc": "white", "ec": "none", "alpha": 0.94},
            zorder=6,
        )

        res = _save_dual_figure(
            fig,
            pdf_out,
            png_out=png_out,
            png_dpi=180,
            audit_width_pt=228.8,
            fail_pt=6.5,
            warn_pt=7.5,
        )
        plt.close(fig)
        return res


def main(argv: list[str] | None = None) -> int:
    require_no_optimize()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fig-dir", type=Path, default=REPO_ROOT / "paper" / "figures")
    parser.add_argument("--png-dir", type=Path, default=REPO_ROOT / "work" / "fig_previews")
    args = parser.parse_args(argv)

    args.fig_dir.mkdir(parents=True, exist_ok=True)
    args.png_dir.mkdir(parents=True, exist_ok=True)

    r1 = _compile_tikz_standalone(
        args.fig_dir / "fig1_ks4_trilogy.tex",
        args.fig_dir / "fig1_ks4_trilogy.pdf",
        png_out=args.png_dir / "fig1_ks4_trilogy.png",
        png_dpi=180,
        target_width_pt=369.0,
    )
    r2a = _compile_tikz_standalone(
        args.fig_dir / "fig2a_blowup_ring.tex",
        args.fig_dir / "fig2a_blowup_ring.pdf",
        png_out=args.png_dir / "fig2a_blowup_ring.png",
        png_dpi=180,
        target_width_pt=130.0,
    )
    r2b = generate_fig2b_cycarc_collapse(
        args.fig_dir / "fig2b_cycarc_collapse.pdf",
        args.png_dir / "fig2b_cycarc_collapse.png",
    )
    print(json.dumps({"fig1": r1, "fig2a": r2a, "fig2b": r2b}, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
