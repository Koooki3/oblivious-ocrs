#!/usr/bin/env python3
"""Deterministic signed preprint exporter, tarball packager, and PDF quality auditor.

Designed for GitHub Release + Zenodo DOI + SSRN distribution (not arXiv submission),
while preserving an arXiv-compatible standard single-column LaTeX layout.

Derives signed `main.tex` (author Zihao Wang, Independent Researcher, contact email, and
repository URL) from the read-only single-source `paper/main.tex` WITHOUT modifying
`paper/main.tex`, validates LaTeX/BibTeX/hygiene invariants, compiles `main.pdf` when
TeX Live is present, packages a deterministic `preprint_source.tar.gz` (strict allowlist:
`main.tex`, `references.bib`, and `main.bbl` when compiled), and writes `SHA256SUMS.txt`
and `REPRODUCIBILITY_MANIFEST.json` into `--out-dir` (default: `work/preprint_preview/`).

Zero runtime `assert` statements; fails closed under Python `-O` / `PYTHONOPTIMIZE`.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
MAIN_TEX = REPO_ROOT / "paper" / "main.tex"
REFS_BIB = REPO_ROOT / "paper" / "references.bib"
VISUAL_STY = REPO_ROOT / "paper" / "ai4math_visual.sty"
FIGURES_DIR = REPO_ROOT / "paper" / "figures"
DEFAULT_OUT_DIR = REPO_ROOT / "work" / "preprint_preview"

DEFAULT_AUTHOR_NAME = "Zihao Wang"
DEFAULT_AFFILIATION = "Independent Researcher"
DEFAULT_AUTHOR_EMAIL = "koooki3ovo@gmail.com"
DEFAULT_REPO_URL = "https://github.com/Koooki3/oblivious-ocrs"

DATE_BLOCK_RE = re.compile(r"(?m)^\\date\{[^\r\n]*\}[ \t]*\r?$")

PRIVATE_LEAK_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("windows_drive_path", re.compile(r"(?i)\b[A-Z]:[/\\]")),
    ("users_path", re.compile(r"(?i)(?:/Users/|/home/|/mnt/)")),
    ("work_dir_path", re.compile(r"(?<![A-Za-z0-9_])work[/\\]")),
    ("git_dir_path", re.compile(r"(?<![A-Za-z0-9_])\.git[/\\]")),
    ("ri_dir_path", re.compile(r"(?<![A-Za-z0-9_])\.ri[/\\]")),
    ("lake_dir_path", re.compile(r"(?<![A-Za-z0-9_])\.lake[/\\]")),
    ("todo_marker", re.compile(r"\b(?:TODO|TBD|FIXME|XXX)\b")),
    ("proof_sketch", re.compile(r"(?i)\bproof\s+sketch\b")),
    (
        "ordos063_bleed",
        re.compile(
            r"(?i)(?:ORDOS-063|T-ORDOS62|\bT11\b|random-order-vs-worst-case-known-order"
            r"|ORd.{0,8}s(?:\s+Problem)?[\s~#]*62)"
        ),
    ),
    ("anonymous_placeholder", re.compile(r"(?i)\bAnonymous\s+Submission\b")),
)

BIB_LEAK_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("bib_windows_drive_path", re.compile(r"(?i)\b[A-Z]:[/\\]")),
    ("bib_users_path", re.compile(r"(?i)(?:/Users/|/home/|/mnt/)")),
    ("bib_work_dir_path", re.compile(r"(?<![A-Za-z0-9_])work[/\\]")),
    ("bib_git_dir_path", re.compile(r"(?<![A-Za-z0-9_])\.git[/\\]")),
    ("bib_ri_dir_path", re.compile(r"(?<![A-Za-z0-9_])\.ri[/\\]")),
    ("bib_lake_dir_path", re.compile(r"(?<![A-Za-z0-9_])\.lake[/\\]")),
    ("bib_email_leak", re.compile(r"(?i)\b[A-Z0-9._%+-]+@[A-Z0-9.-]+\.[A-Z]{2,}\b")),
    ("bib_todo_marker", re.compile(r"\b(?:TODO|TBD|FIXME|XXX)\b")),
)

ALLOWED_TAR_MEMBERS = frozenset({"main.tex", "references.bib", "main.bbl", "ai4math_visual.sty"})
ALLOWED_FIGURE_TAR_RE = re.compile(r"^figures/[A-Za-z0-9._-]+\.pdf$")


def is_allowed_tar_member(name: str) -> bool:
    """Allow root TeX/Bib/style files and single-level `figures/<safe>.pdf` paths only."""
    if not name or "\\" in name or ".." in name or name.startswith("/") or name.startswith("."):
        return False
    if any(seg.startswith(".") for seg in name.split("/")):
        return False
    if name in ALLOWED_TAR_MEMBERS:
        return True
    return bool(ALLOWED_FIGURE_TAR_RE.fullmatch(name))


def discover_figure_pdfs(figures_dir: Path = FIGURES_DIR) -> dict[str, bytes]:
    found: dict[str, bytes] = {}
    if not figures_dir.is_dir():
        return found
    for item in sorted(figures_dir.rglob("*")):
        if item.is_dir() or item.suffix.lower() != ".pdf":
            continue
        rel = f"figures/{item.relative_to(figures_dir).as_posix()}"
        if not is_allowed_tar_member(rel):
            raise RuntimeError(f"Unsafe or disallowed figure path for preprint tarball: {rel!r}")
        found[rel] = item.read_bytes()
    return found


def audit_embedded_pdf_bytes(pdf_bytes: bytes, member_name: str) -> list[str]:
    """Audit binary PDF tarball member via PyMuPDF text/metadata privacy scan and zero Type-3 font check."""
    import pymupdf  # type: ignore[import-untyped]

    errors: list[str] = []
    try:
        doc = pymupdf.open(stream=pdf_bytes, filetype="pdf")
    except Exception as exc:
        return [f"Corrupt or unreadable PDF member `{member_name}`: {exc}"]
    try:
        if len(doc) == 0:
            return [f"Empty PDF member `{member_name}`"]
        meta_blob = "\n".join(f"{k}={v or ''}" for k, v in (doc.metadata or {}).items())
        for label, pat in PRIVATE_LEAK_PATTERNS:
            m = pat.search(meta_blob)
            if m:
                errors.append(f"PDF metadata leak `{label}` inside `{member_name}`: {m.group(0)!r}")
        type3_fonts: list[str] = []
        for idx in range(len(doc)):
            page = doc[idx]
            txt = page.get_text("text")
            for label, pat in PRIVATE_LEAK_PATTERNS:
                m = pat.search(txt)
                if m:
                    errors.append(f"PDF text leak `{label}` inside `{member_name}` p.{idx + 1}: {m.group(0)!r}")
            for font in page.get_fonts(full=True):
                if len(font) > 3 and "type3" in str(font[2]).lower():
                    type3_fonts.append(str(font[3]))
        if type3_fonts:
            errors.append(f"Bitmap Type3 fonts inside `{member_name}`: {sorted(set(type3_fonts))}")
    finally:
        doc.close()
    return errors


def require_no_optimize() -> None:
    env_opt = os.environ.get("PYTHONOPTIMIZE", "").strip()
    if (not __debug__) or (env_opt not in ("", "0")):
        raise RuntimeError("PREPRINT_BUNDLE_FAILURE: refusing to run under Python -O / PYTHONOPTIMIZE.")


def strip_tex_comments(tex: str) -> str:
    """Remove unescaped `% ...` LaTeX comments while preserving line count."""
    out_lines: list[str] = []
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
        out_lines.append("".join(buf))
    return "\n".join(out_lines)


def _find_matching_brace(text: str, open_pos: int) -> int:
    if open_pos >= len(text) or text[open_pos] != "{":
        return -1
    depth = 1
    i = open_pos + 1
    n = len(text)
    while i < n and depth > 0:
        if text[i] == "\\" and i + 1 < n:
            i += 2
            continue
        if text[i] == "{":
            depth += 1
        elif text[i] == "}":
            depth -= 1
            if depth == 0:
                return i
        i += 1
    return -1


def extract_latex_command_args(text: str, cmd: str) -> list[str]:
    """Return the balanced argument body of every `\\cmd{...}` occurrence in `text`."""
    pat = re.compile(rf"\\{re.escape(cmd)}\s*\{{")
    results: list[str] = []
    pos = 0
    while pos < len(text):
        m = pat.search(text, pos)
        if not m:
            break
        open_pos = m.end() - 1
        close_pos = _find_matching_brace(text, open_pos)
        if close_pos == -1:
            break
        results.append(text[open_pos + 1 : close_pos])
        pos = close_pos + 1
    return results


def replace_latex_command_arg(text: str, cmd: str, replacement: str, *, max_count: int = 0) -> str:
    pat = re.compile(rf"\\{re.escape(cmd)}\s*\{{")
    out: list[str] = []
    pos = 0
    replaced = 0
    while pos < len(text):
        m = pat.search(text, pos)
        if not m or (max_count > 0 and replaced >= max_count):
            out.append(text[pos:])
            break
        open_pos = m.end() - 1
        close_pos = _find_matching_brace(text, open_pos)
        if close_pos == -1:
            out.append(text[pos:])
            break
        out.append(text[pos : m.start()])
        out.append(replacement)
        pos = close_pos + 1
        replaced += 1
    return "".join(out)


def derive_preprint_tex(
    main_text: str,
    *,
    author_name: str = DEFAULT_AUTHOR_NAME,
    affiliation: str = DEFAULT_AFFILIATION,
    email: str = DEFAULT_AUTHOR_EMAIL,
    repo_url: str = DEFAULT_REPO_URL,
) -> str:
    """Derive comment-stripped, venue-fingerprint-free working-paper LaTeX from read-only `paper/main.tex`."""
    cleaned = strip_tex_comments(main_text)
    signed_author = (
        f"\\author{{{author_name}"
        f"\\thanks{{{affiliation}. Email: \\texttt{{{email}}}. "
        f"Code, exact rational certificates, and Lean~4 formalization: \\url{{{repo_url}}}.}}}}"
    )
    out = replace_latex_command_arg(cleaned, "author", signed_author, max_count=1)
    out = DATE_BLOCK_RE.sub(r"\\date{}", out, count=1)

    # Populate clean working-paper PDF metadata
    meta_rep = (
        "  urlcolor=ai4Blue,\n"
        "  pdftitle={Order-Oblivious Online Contention Resolution vs. Ex-Ante Prophet Inequalities: "
        "Exact Separations, Connected Amplification, and Structural Boundaries},\n"
        f"  pdfauthor={{{author_name}}}\n"
        "}"
    )
    if "  urlcolor=ai4Blue\n}" not in out:
        raise RuntimeError("Could not locate `\\hypersetup` urlcolor anchor in paper/main.tex.")
    out = out.replace("  urlcolor=ai4Blue\n}", meta_rep, 1)

    # Remove any separate-cover `\clearpage` after abstract and forced pre-References `\clearpage` (idempotent)
    out = re.sub(r"(\\end\{abstract\}\s*\n)\s*\\clearpage\s*\n", r"\1", out, count=1)
    out = re.sub(r"(?m)^\\clearpage\s*\n(?=\\bibliographystyle\{)", "\n", out, count=1)
    return out


def parse_bibtex_entries(
    bib_text: str,
    *,
    require_plain_misc_locator: bool = True,
) -> tuple[dict[str, dict[str, Any]], list[str]]:
    errors: list[str] = []
    entries: dict[str, dict[str, Any]] = {}
    pos = 0
    n = len(bib_text)
    header_re = re.compile(r"@([A-Za-z]+)\s*\{")
    while pos < n:
        m = header_re.search(bib_text, pos)
        if not m:
            break
        etype = m.group(1).lower()
        open_pos = m.end() - 1
        close_pos = _find_matching_brace(bib_text, open_pos)
        if close_pos == -1:
            errors.append(f"Unbalanced braces in BibTeX entry @{etype} near offset {m.start()}")
            break
        raw_inner = bib_text[open_pos + 1 : close_pos]
        pos = close_pos + 1

        if etype in ("comment", "string", "preamble"):
            continue
        comma_idx = raw_inner.find(",")
        if comma_idx == -1:
            errors.append(f"Malformed BibTeX entry @{etype} missing citation key separator")
            continue
        key = raw_inner[:comma_idx].strip()
        body = raw_inner[comma_idx + 1 :]
        if key in entries:
            errors.append(f"Duplicate BibTeX key: {key}")

        fields: dict[str, str] = {}
        f_re = re.compile(r"([A-Za-z][A-Za-z0-9_-]*)\s*=\s*")
        fpos = 0
        while fpos < len(body):
            fm = f_re.search(body, fpos)
            if not fm:
                break
            fname = fm.group(1).lower()
            vstart = fm.end()
            while vstart < len(body) and body[vstart].isspace():
                vstart += 1
            if vstart >= len(body):
                break
            if body[vstart] == "{":
                fclose = _find_matching_brace(body, vstart)
                if fclose == -1:
                    errors.append(f"Unbalanced field braces in BibTeX entry `{key}` field `{fname}`")
                    break
                fval = body[vstart + 1 : fclose].strip()
                fpos = fclose + 1
            elif body[vstart] == '"':
                j = vstart + 1
                closed = False
                while j < len(body):
                    if body[j] == "\\" and j + 1 < len(body):
                        j += 2
                    elif body[j] == '"':
                        closed = True
                        j += 1
                        break
                    else:
                        j += 1
                if not closed:
                    errors.append(f"Unterminated quoted field in BibTeX entry `{key}` field `{fname}`")
                    break
                fval = body[vstart + 1 : j - 1].strip()
                fpos = j
            else:
                j = vstart
                while j < len(body) and body[j] not in ",\r\n":
                    j += 1
                fval = body[vstart:j].strip()
                fpos = j
            if fname in fields:
                errors.append(f"Duplicate field `{fname}` in BibTeX entry `{key}`")
            fields[fname] = fval

        for req in ("author", "title", "year"):
            if not fields.get(req):
                errors.append(f"BibTeX entry `{key}` missing required field `{req}`")
        if etype == "inproceedings":
            if "journal" in fields:
                errors.append(f"BibTeX @inproceedings `{key}` must not use `journal=` (use `booktitle=`)")
            if not fields.get("booktitle"):
                errors.append(f"BibTeX @inproceedings `{key}` missing `booktitle=`")
        elif etype == "article":
            if "booktitle" in fields:
                errors.append(f"BibTeX @article `{key}` must not use `booktitle=` (use `journal=`)")
            if not fields.get("journal"):
                errors.append(f"BibTeX @article `{key}` missing `journal=`")
        elif etype == "misc" and require_plain_misc_locator:
            if not fields.get("howpublished") and not fields.get("note"):
                errors.append(
                    f"BibTeX @misc `{key}` missing `howpublished` or `note` "
                    "(plain.bst drops eprint-only arXiv identifiers)"
                )
        title_val = fields.get("title", "")
        if title_val and require_plain_misc_locator:
            for m_acc in re.finditer(r"\\(H|L|O|AA|AE|OE|SS)\b", title_val):
                depth = 0
                j = 0
                while j < m_acc.start():
                    if title_val[j] == "\\" and j + 1 < len(title_val):
                        j += 2
                        continue
                    if title_val[j] == "{":
                        depth += 1
                    elif title_val[j] == "}":
                        depth = max(0, depth - 1)
                    j += 1
                if depth == 0:
                    errors.append(
                        f"BibTeX `{key}` title has unbraced uppercase macro `\\{m_acc.group(1)}` "
                        "(plain.bst lowercases it into an undefined LaTeX command)"
                    )

        entries[key] = {"type": etype, "fields": fields}
    return entries, errors


def validate_preprint_tex_and_bib(
    tex_text: str,
    bib_text: str,
    *,
    expected_author: str = DEFAULT_AUTHOR_NAME,
    expected_affiliation: str = DEFAULT_AFFILIATION,
    expected_email: str = DEFAULT_AUTHOR_EMAIL,
    expected_repo_url: str = DEFAULT_REPO_URL,
) -> dict[str, Any]:
    """Run fail-closed static checks for the signed Zenodo/SSRN preprint."""
    require_no_optimize()
    errors: list[str] = []
    cleaned = strip_tex_comments(tex_text)

    # 1. Exact single \author{...} block attribution check
    author_blocks = extract_latex_command_args(cleaned, "author")
    if len(author_blocks) != 1:
        errors.append(f"Signed preprint must define exactly one \\author{{...}} block (found {len(author_blocks)}).")
    else:
        ab = author_blocks[0]
        if expected_author not in ab:
            errors.append(f"Signed preprint \\author block missing expected author `{expected_author}`.")
        if expected_affiliation not in ab:
            errors.append(f"Signed preprint \\author block missing expected affiliation `{expected_affiliation}`.")
        if expected_email not in ab:
            errors.append(f"Signed preprint \\author block missing expected email `{expected_email}`.")
        if expected_repo_url not in ab:
            errors.append(f"Signed preprint \\author block missing expected repository URL `{expected_repo_url}`.")
    if r"\appendix" not in cleaned:
        errors.append("Signed preprint must include the complete Appendix.")

    # 2. Private-path / workspace / ORDOS-063 leakage checks (over RAW tex_text and bib_text)
    for label, pat in PRIVATE_LEAK_PATTERNS:
        m = pat.search(tex_text)
        if m:
            errors.append(f"Forbidden preprint leakage `{label}` detected: {m.group(0)!r}")
    for label, pat in BIB_LEAK_PATTERNS:
        m = pat.search(bib_text)
        if m:
            errors.append(f"Forbidden leakage `{label}` detected in references.bib: {m.group(0)!r}")

    # 3. Pure-ASCII guard for pdflatex OT1 compatibility
    for src_name, raw_src in (("LaTeX", tex_text), ("BibTeX", bib_text)):
        bad_chars = sorted({f"U+{ord(ch):04X}" for ch in raw_src if ord(ch) > 127})
        if bad_chars:
            errors.append(f"Non-ASCII characters in {src_name} source: {bad_chars}")

    # 4. Balanced braces
    brace_depth = 0
    i = 0
    while i < len(cleaned):
        ch = cleaned[i]
        if ch == "\\" and i + 1 < len(cleaned):
            i += 2
            continue
        if ch == "{":
            brace_depth += 1
        elif ch == "}":
            brace_depth -= 1
            if brace_depth < 0:
                errors.append("Unmatched closing brace `}` in preprint LaTeX source.")
                break
        i += 1
    if brace_depth != 0:
        errors.append(f"Unbalanced braces in preprint LaTeX source (final depth={brace_depth}).")

    # 5. Balanced environments
    env_stack: list[str] = []
    for m in re.finditer(r"\\(begin|end)\{([A-Za-z0-9_*]+)\}", cleaned):
        kind, env_name = m.group(1), m.group(2)
        if kind == "begin":
            env_stack.append(env_name)
        else:
            if not env_stack or env_stack[-1] != env_name:
                top = env_stack[-1] if env_stack else "<empty>"
                errors.append(f"Mismatched environment: saw `\\end{{{env_name}}}` while top was `{top}`.")
            else:
                env_stack.pop()
    if env_stack:
        errors.append(f"Unclosed LaTeX environments: {env_stack}")

    # 6. References and citations
    labels = set(re.findall(r"\\label\{([^}]+)\}", cleaned))
    refs = re.findall(r"\\(?:eq)?ref\{([^}]+)\}", cleaned)
    missing_refs = sorted({r for r in refs if r not in labels})
    if missing_refs:
        errors.append(f"Unresolved LaTeX references: {missing_refs}")

    uses_plain_bst = bool(re.search(r"\\bibliographystyle\{plain\}", cleaned))
    bib_entries, bib_errors = parse_bibtex_entries(bib_text, require_plain_misc_locator=uses_plain_bst)
    errors.extend(bib_errors)
    cited_keys: set[str] = set()
    for m in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", cleaned):
        for raw_k in m.group(1).split(","):
            k = raw_k.strip()
            if k:
                cited_keys.add(k)
    missing_cites = sorted(cited_keys - set(bib_entries.keys()))
    uncited_bib = sorted(set(bib_entries.keys()) - cited_keys)
    if missing_cites:
        errors.append(f"Unresolved citations missing from references.bib: {missing_cites}")
    if uncited_bib:
        errors.append(f"Uncited entries in references.bib: {uncited_bib}")

    return {
        "ok": len(errors) == 0,
        "errors": errors,
        "labels_count": len(labels),
        "refs_checked": len(refs),
        "bib_entries_count": len(bib_entries),
        "cited_keys_count": len(cited_keys),
        "signed_author": expected_author,
        "repo_url": expected_repo_url,
    }


def _resolve_tex_bin(cmd: str) -> str | None:
    found = shutil.which(cmd)
    if found:
        return found
    tex_dir_env = os.environ.get("TEX_BIN_DIR", "").strip()
    if tex_dir_env:
        tex_dir = Path(tex_dir_env)
        for ext in ("", ".exe", ".bat"):
            cand = tex_dir / f"{cmd}{ext}"
            if cand.is_file():
                return str(cand)
    return None


def probe_tex_compiler() -> dict[str, Any]:
    for cmd in ("pdflatex", "tectonic", "xelatex", "lualatex"):
        found = _resolve_tex_bin(cmd)
        if found:
            return {"available": True, "compiler": cmd, "binary": found, "status": "AVAILABLE"}
    return {
        "available": False,
        "compiler": None,
        "status": "NOT_RUN",
        "reason": "No local TeX compiler (pdflatex/tectonic/xelatex/lualatex) installed on PATH.",
    }


def compile_preprint_pdf(
    out_dir: Path,
    *,
    max_hbox_pt: float = 0.0,
    min_margin_pt: float = 72.0,
    expected_author: str = DEFAULT_AUTHOR_NAME,
    expected_email: str = DEFAULT_AUTHOR_EMAIL,
    expected_repo_url: str = DEFAULT_REPO_URL,
) -> dict[str, Any]:
    """Compile exported `main.tex` + `references.bib` to `main.pdf` and verify PDF quality."""
    pdflatex = _resolve_tex_bin("pdflatex")
    bibtex = _resolve_tex_bin("bibtex")
    if not pdflatex or not bibtex:
        return {
            "available": False,
            "compiler": None,
            "status": "NOT_RUN",
            "pdf_audit_status": "NOT_RUN",
            "reason": "pdflatex or bibtex not installed on PATH.",
        }
    env = dict(os.environ)
    tex_parent = str(Path(pdflatex).parent)
    cur_path = env.get("PATH", env.get("Path", ""))
    if tex_parent.lower() not in cur_path.lower():
        env["PATH"] = f"{tex_parent}{os.pathsep}{cur_path}"

    def _run(cmd: list[str], timeout: int = 120) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            cmd,
            cwd=str(out_dir),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=env,
            timeout=timeout,
        )

    for stage_name, cmd in (
        ("pdflatex_1", [pdflatex, "-interaction=nonstopmode", "-halt-on-error", "main.tex"]),
        ("bibtex", [bibtex, "main"]),
        ("pdflatex_2", [pdflatex, "-interaction=nonstopmode", "-halt-on-error", "main.tex"]),
        ("pdflatex_3", [pdflatex, "-interaction=nonstopmode", "-halt-on-error", "main.tex"]),
    ):
        proc = _run(cmd)
        if proc.returncode != 0:
            raise RuntimeError(
                f"Preprint TeX compilation failed at {stage_name} (exit={proc.returncode}):\n"
                + "\n".join((proc.stdout + proc.stderr).splitlines()[-25:])
            )

    log_text = (out_dir / "main.log").read_text(encoding="utf-8", errors="replace")
    undef_refs = sorted(set(re.findall(r"LaTeX Warning: Reference `([^']+)' on page \S+ undefined", log_text)))
    undef_cites = sorted(set(re.findall(r"LaTeX Warning: Citation `([^']+)' on page \S+ undefined", log_text)))
    multi_labels = sorted(set(re.findall(r"LaTeX Warning: Label `([^']+)' multiply defined", log_text)))
    overfull_hbox = [float(x) for x in re.findall(r"Overfull \\hbox \(([0-9.]+)pt too wide\)", log_text)]
    max_hbox = round(max(overfull_hbox), 2) if overfull_hbox else 0.0

    errors: list[str] = []
    if undef_refs:
        errors.append(f"Undefined references in main.log: {undef_refs}")
    if undef_cites:
        errors.append(f"Undefined citations in main.log: {undef_cites}")
    if multi_labels:
        errors.append(f"Multiply defined labels in main.log: {multi_labels}")
    if max_hbox > max_hbox_pt:
        errors.append(f"Overfull \\hbox max {max_hbox}pt exceeds cap {max_hbox_pt}pt")

    pdf_file = out_dir / "main.pdf"
    if not pdf_file.is_file():
        errors.append("Expected main.pdf was not produced.")
    bbl_file = out_dir / "main.bbl"
    if not bbl_file.is_file():
        errors.append("Expected main.bbl was not produced by bibtex.")

    total_pages: int | None = None
    body_pages: int | None = None
    body_pages_excl_cover: int | None = None
    min_margins_pt: dict[str, float] | None = None
    qmark_pages: list[int] = []
    type3_fonts: list[str] = []
    pdf_audit_status = "NOT_RUN"
    try:
        import pymupdf  # type: ignore[import-untyped]

        doc = pymupdf.open(str(pdf_file))
        total_pages = len(doc)
        first_page_text = doc[0].get_text("text") if total_pages > 0 else ""
        if expected_author not in first_page_text:
            errors.append(f"Rendered page 1 of main.pdf missing author `{expected_author}`.")
        if expected_email not in first_page_text:
            errors.append(f"Rendered page 1 of main.pdf missing email `{expected_email}`.")
        if expected_repo_url not in first_page_text:
            errors.append(f"Rendered page 1 of main.pdf missing repository URL `{expected_repo_url}`.")

        ref_page: int | None = None
        app_page: int | None = None
        min_l = min_r = min_t = min_b = 9999.0
        for idx in range(total_pages):
            page = doc[idx]
            pno = idx + 1
            rect = page.rect
            txt = page.get_text("text")
            if "Anonymous Submission" in txt:
                errors.append(f"Rendered page {pno} of main.pdf still contains `Anonymous Submission`.")
            if re.search(r"(\[\?\]|\?\?)", txt):
                qmark_pages.append(pno)
            if ref_page is None and re.search(r"(?m)^\s*References\s*$", txt):
                ref_page = pno
            if app_page is None and re.search(r"(?m)^\s*(?:Appendix\s+A|A\s+Full\s+Proofs)", txt):
                app_page = pno
            for f in page.get_fonts(full=True):
                if len(f) > 3 and "type3" in str(f[2]).lower():
                    type3_fonts.append(str(f[3]))
            blks = [b for b in page.get_text("blocks") if str(b[4]).strip()]
            if blks:
                min_l = min(min_l, min(b[0] for b in blks))
                min_t = min(min_t, min(b[1] for b in blks))
                min_r = min(min_r, rect.width - max(b[2] for b in blks))
                min_b = min(min_b, rect.height - max(b[3] for b in blks))
        boundary = min([p for p in (ref_page, app_page) if p is not None], default=total_pages + 1)
        if boundary <= total_pages:
            b_blocks = doc[boundary - 1].get_text("blocks")
            body_before = any(
                re.match(r"^(?:References|Appendix\s+A|A\s+Full\s+Proofs)", str(b[4]).strip()) and b[1] > 130.0
                for b in b_blocks
            )
            body_pages = boundary if body_before else max(1, boundary - 1)
        else:
            body_pages = total_pages
        has_cover = total_pages >= 2 and ("Abstract" in first_page_text) and not bool(
            re.search(r"(?m)^\s*1\s+Introduction\b", first_page_text)
        )
        body_pages_excl_cover = max(1, body_pages - 1) if has_cover else body_pages
        min_margins_pt = {
            "left": round(min_l, 1),
            "right": round(min_r, 1),
            "top": round(min_t, 1),
            "bottom": round(min_b, 1),
        }
        doc.close()
        if qmark_pages:
            errors.append(f"Rendered unresolved markers ([?]/??) on main.pdf pages: {qmark_pages}")
        if type3_fonts:
            errors.append(f"Bitmap Type3 fonts detected in main.pdf: {sorted(set(type3_fonts))}")
        for side, mval in min_margins_pt.items():
            if mval < min_margin_pt:
                errors.append(f"Preprint main.pdf {side} margin {mval}pt is below minimum {min_margin_pt}pt")
        pdf_audit_status = "PASS"
    except ImportError:
        pass

    if errors:
        raise RuntimeError("Preprint PDF quality check failed:\n" + "\n".join(errors))

    return {
        "available": True,
        "compiler": "pdflatex",
        "status": "PASS",
        "pdf_audit_status": pdf_audit_status,
        "pdf_filename": "main.pdf",
        "total_pages": total_pages,
        "body_pages": body_pages,
        "body_pages_excl_cover": body_pages_excl_cover,
        "min_margins_pt": min_margins_pt,
        "overfull_hbox_count": len(overfull_hbox),
        "max_overfull_hbox_pt": max_hbox,
        "question_mark_pages": qmark_pages,
        "type3_fonts": sorted(set(type3_fonts)),
        "pdf_sha256": hashlib.sha256(pdf_file.read_bytes()).hexdigest(),
    }


def write_deterministic_preprint_tarball(
    tar_path: Path,
    members: dict[str, bytes],
) -> list[str]:
    """Create a deterministic `.tar.gz` containing strictly allowlisted regular preprint files."""
    member_names = sorted(members.keys())
    for name in member_names:
        if not is_allowed_tar_member(name):
            raise RuntimeError(f"Refusing non-allowlisted or unsafe preprint archive member path: {name!r}")

    buf = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", compresslevel=9, fileobj=buf, mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode="w") as tf:
            for name in member_names:
                payload = members[name]
                ti = tarfile.TarInfo(name=name)
                ti.size = len(payload)
                ti.mode = 0o644
                ti.mtime = 0
                ti.uid = 0
                ti.gid = 0
                ti.uname = ""
                ti.gname = ""
                tf.addfile(ti, io.BytesIO(payload))
    tar_path.write_bytes(buf.getvalue())
    return member_names


def audit_preprint_tarball(tar_path: Path) -> dict[str, Any]:
    """Inspect a built `preprint_source.tar.gz` and fail closed on links, duplicates, non-ASCII, or leaks."""
    require_no_optimize()
    errors: list[str] = []
    seen: set[str] = set()
    main_tex_text = ""
    with tarfile.open(tar_path, mode="r:gz") as tf:
        for member in tf.getmembers():
            if member.name in seen:
                errors.append(f"Duplicate member in preprint tarball: {member.name!r}")
            seen.add(member.name)
            if not is_allowed_tar_member(member.name):
                errors.append(f"Disallowed member in preprint tarball: {member.name!r}")
                continue
            if any(bad in member.name.lower() for bad in (".git", ".ri", ".lake", "work/", "work\\", "..", "\\")):
                errors.append(f"Forbidden path component in preprint tarball: {member.name!r}")
                continue
            if (not member.isreg()) or bool(member.linkname):
                errors.append(
                    f"Disallowed non-regular tar member {member.name!r} "
                    f"(type={member.type!r}, linkname={member.linkname!r})"
                )
                continue
            extracted = tf.extractfile(member)
            raw = extracted.read() if extracted is not None else b""
            if member.name.lower().endswith(".pdf"):
                errors.extend(audit_embedded_pdf_bytes(raw, member.name))
                continue
            try:
                text = raw.decode("utf-8", errors="strict")
            except UnicodeDecodeError as exc:
                errors.append(f"Invalid UTF-8 in {member.name}: {exc}")
                continue
            if member.name == "main.tex":
                main_tex_text = text
            bad_chars = sorted({f"U+{ord(ch):04X}" for ch in text if ord(ch) > 127})
            if bad_chars:
                errors.append(f"Non-ASCII characters in {member.name}: {bad_chars}")
            for label, pat in PRIVATE_LEAK_PATTERNS:
                m = pat.search(text)
                if m:
                    errors.append(f"Leak `{label}` inside {member.name}: {m.group(0)!r}")
            if member.name in ("references.bib", "main.bbl"):
                for label, pat in BIB_LEAK_PATTERNS:
                    m = pat.search(text)
                    if m:
                        errors.append(f"Leak `{label}` inside {member.name}: {m.group(0)!r}")
    for req in ("main.tex", "references.bib"):
        if req not in seen:
            errors.append(f"Required member `{req}` missing from preprint tarball")
    if "ai4math_visual" in main_tex_text and "ai4math_visual.sty" not in seen:
        errors.append("Required style `ai4math_visual.sty` missing from preprint tarball")
    for m_fig in re.finditer(r"\\includegraphics(?:\[[^\]]*\])?\{([^}]+)\}", strip_tex_comments(main_tex_text)):
        fig_ref = m_fig.group(1).strip()
        if not fig_ref.lower().endswith(".pdf"):
            fig_ref = f"{fig_ref}.pdf"
        if fig_ref not in seen:
            errors.append(f"Referenced figure `{fig_ref}` missing from preprint tarball")
    if errors:
        raise RuntimeError("Preprint tarball audit failed:\n" + "\n".join(errors))
    return {"ok": True, "members": sorted(seen)}


def collect_artifact_files(repo_root: Path) -> list[Path]:
    files: list[Path] = [
        repo_root / "paper" / "ai4math_visual.sty",
        repo_root / "src" / "oblivious_ocrs" / "verify_certificates.py",
        repo_root / "scripts" / "audit_lean_axioms.py",
        repo_root / "scripts" / "export_appendix_h.py",
        repo_root / "lean" / "lakefile.toml",
        repo_root / "lean" / "lake-manifest.json",
        repo_root / "lean" / "lean-toolchain",
    ]
    fig_dir = repo_root / "paper" / "figures"
    if fig_dir.is_dir():
        files.extend(sorted(fig_dir.glob("*.pdf")))
    files.extend(sorted((repo_root / "certificates").glob("*.json")))
    lean_dir = repo_root / "lean"
    files.extend(
        sorted(p for p in lean_dir.rglob("*.lean") if ".lake" not in p.relative_to(lean_dir).parts)
    )
    return files


def build_preprint_bundle(
    out_dir: Path,
    *,
    strict_check: bool = False,
    dry_run: bool = False,
    author_name: str = DEFAULT_AUTHOR_NAME,
    affiliation: str = DEFAULT_AFFILIATION,
    email: str = DEFAULT_AUTHOR_EMAIL,
    repo_url: str = DEFAULT_REPO_URL,
) -> dict[str, Any]:
    require_no_optimize()
    main_text = MAIN_TEX.read_text(encoding="utf-8")
    bib_text = REFS_BIB.read_text(encoding="utf-8")
    preprint_tex = derive_preprint_tex(
        main_text,
        author_name=author_name,
        affiliation=affiliation,
        email=email,
        repo_url=repo_url,
    )

    validation = validate_preprint_tex_and_bib(
        preprint_tex,
        bib_text,
        expected_author=author_name,
        expected_affiliation=affiliation,
        expected_email=email,
        expected_repo_url=repo_url,
    )
    if not validation["ok"]:
        raise RuntimeError("Preprint validation failed:\n" + "\n".join(validation["errors"]))

    artifacts = collect_artifact_files(REPO_ROOT)
    sums: dict[str, str] = {}
    sha_lines: list[str] = []
    for p in artifacts:
        if not p.is_file():
            raise FileNotFoundError(f"Expected reproducibility artifact missing: {p}")
        rel = p.relative_to(REPO_ROOT).as_posix()
        digest = hashlib.sha256(p.read_bytes()).hexdigest()
        sums[rel] = digest
        sha_lines.append(f"{digest}  {rel}")

    preprint_bytes = preprint_tex.encode("utf-8")
    bib_bytes = bib_text.encode("utf-8")
    for derived_name, raw_bytes in (("main.tex", preprint_bytes), ("references.bib", bib_bytes)):
        digest = hashlib.sha256(raw_bytes).hexdigest()
        sums[f"preprint/{derived_name}"] = digest
        sha_lines.append(f"{digest}  preprint/{derived_name}")

    tex_probe = probe_tex_compiler()
    tar_members: list[str] = ["ai4math_visual.sty", "main.tex", "references.bib"]
    tar_sha256: str | None = None

    if not dry_run:
        out_dir = out_dir.resolve()
        out_dir.mkdir(parents=True, exist_ok=True)
        (out_dir / "main.tex").write_text(preprint_tex, encoding="utf-8", newline="\n")
        (out_dir / "references.bib").write_text(bib_text, encoding="utf-8", newline="\n")
        visual_bytes = VISUAL_STY.read_bytes().replace(b"\r\n", b"\n")
        (out_dir / "ai4math_visual.sty").write_bytes(visual_bytes)

        members_payload: dict[str, bytes] = {
            "ai4math_visual.sty": visual_bytes,
            "main.tex": preprint_bytes,
            "references.bib": bib_bytes,
        }
        fig_map = discover_figure_pdfs()
        if fig_map:
            (out_dir / "figures").mkdir(parents=True, exist_ok=True)
            for fig_rel, fig_bytes in fig_map.items():
                (out_dir / fig_rel).write_bytes(fig_bytes)
                members_payload[fig_rel] = fig_bytes
        if tex_probe.get("available"):
            tex_probe = compile_preprint_pdf(
                out_dir,
                max_hbox_pt=0.0,
                expected_author=author_name,
                expected_email=email,
                expected_repo_url=repo_url,
            )
            bbl_path = out_dir / "main.bbl"
            if not bbl_path.is_file():
                raise RuntimeError("Preprint compile succeeded without producing main.bbl.")
            bbl_bytes = bbl_path.read_bytes().replace(b"\r\n", b"\n")
            bbl_path.write_bytes(bbl_bytes)
            members_payload["main.bbl"] = bbl_bytes
            bbl_sha = hashlib.sha256(bbl_bytes).hexdigest()
            sums["preprint/main.bbl"] = bbl_sha
            sha_lines.append(f"{bbl_sha}  preprint/main.bbl")

            pdf_path = out_dir / "main.pdf"
            pdf_sha = hashlib.sha256(pdf_path.read_bytes()).hexdigest()
            sums["preprint/main.pdf"] = pdf_sha
            sha_lines.append(f"{pdf_sha}  preprint/main.pdf")

        tar_path = out_dir / "preprint_source.tar.gz"
        tar_members = write_deterministic_preprint_tarball(tar_path, members_payload)
        audit_preprint_tarball(tar_path)
        tar_sha256 = hashlib.sha256(tar_path.read_bytes()).hexdigest()
        sums["preprint/preprint_source.tar.gz"] = tar_sha256
        sha_lines.append(f"{tar_sha256}  preprint/preprint_source.tar.gz")

    manifest: dict[str, Any] = {
        "target_platforms": ["GitHub Release", "Zenodo DOI", "SSRN"],
        "arxiv_submission": False,
        "latex_format": "arXiv-compatible single-column article (11pt, letterpaper, 1in)",
        "double_blind": False,
        "signed_author": author_name,
        "affiliation": affiliation,
        "repo_url": repo_url,
        "main_tex_unmodified": True,
        "strict_check": strict_check,
        "dry_run": dry_run,
        "validation": validation,
        "pdf_compile": tex_probe,
        "tarball_filename": "preprint_source.tar.gz",
        "tarball_members": tar_members,
        "tarball_sha256": tar_sha256,
        "artifact_count": len(artifacts),
        "sha256": sums,
    }

    if not dry_run:
        (out_dir / "SHA256SUMS.txt").write_text("\n".join(sha_lines) + "\n", encoding="utf-8", newline="\n")
        (out_dir / "REPRODUCIBILITY_MANIFEST.json").write_text(
            json.dumps(manifest, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
            newline="\n",
        )
    return manifest


def main() -> int:
    parser = argparse.ArgumentParser(description="Build and validate signed preprint bundle for GitHub/Zenodo/SSRN.")
    parser.add_argument(
        "--out-dir",
        default=str(DEFAULT_OUT_DIR),
        help="Output directory (default: work/preprint_preview).",
    )
    parser.add_argument("--repo-url", default=DEFAULT_REPO_URL, help="Public repository URL embedded in author note.")
    parser.add_argument("--check", action="store_true", help="Export tarball/PDF and run all fail-closed checks.")
    parser.add_argument("--dry-run", action="store_true", help="Run all fail-closed static checks without writing files.")
    args = parser.parse_args()

    try:
        manifest = build_preprint_bundle(
            Path(args.out_dir),
            strict_check=args.check,
            dry_run=args.dry_run,
            repo_url=args.repo_url,
        )
    except Exception as exc:  # noqa: BLE001
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1

    v = manifest["validation"]
    p = manifest["pdf_compile"]
    dest = "<dry-run>" if args.dry_run else str(Path(args.out_dir))
    pages_str = (
        f"pdf=main.pdf, body_pages={p.get('body_pages')}, total_pages={p.get('total_pages')}, "
        f"max_hbox={p.get('max_overfull_hbox_pt')}pt, audit={p.get('pdf_audit_status')}"
        if p.get("status") == "PASS"
        else f"pdf_compile={p.get('status')}"
    )
    print(
        f"PASS: Signed preprint bundle (GitHub/Zenodo/SSRN) verified in {dest} "
        f"(author={v['signed_author']!r}, labels={v['labels_count']}, refs={v['refs_checked']}, "
        f"cites={v['cited_keys_count']}/{v['bib_entries_count']}, members={manifest['tarball_members']}, "
        f"artifacts={manifest['artifact_count']}, {pages_str})."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
