#!/usr/bin/env python3
"""Deterministic double-blind SODA 2028 submission exporter, manifest generator, and static validator.

Exports comment-stripped, anonymized `soda28.tex`, `references.bib`,
`REPRODUCIBILITY_MANIFEST.json`, and `SHA256SUMS.txt` into `--out-dir`
(default: `work/soda28_preview/`) WITHOUT modifying `paper/main.tex` (pass `--dry-run`
to validate without writing output files).

Static fail-closed checks (zero runtime `assert`, rejects `-O` / `PYTHONOPTIMIZE`):
  1. Anonymity & leakage scan over BOTH raw `.tex` (including comments) and `.bib`:
     zero local/drive paths (forward or backward slash), usernames, `work/`, email
     addresses, repository/personal URLs, `TODO`/`TBD`/`FIXME`, `Proof sketch`,
     residual `\\thanks`/Acknowledgments, or isolated `ORDOS-063`/`T11`/`#62` bleed;
  2. LaTeX structural integrity (balanced braces, balanced begin/end environments, every
     `\\ref`/`\\eqref` resolves to a `\\label`, every `\\cite` resolves to `references.bib`,
     zero uncited BibTeX entries);
  3. BibTeX schema compliance (ignores `@comment`/`@string`/`@preamble`, checks field
     brace balance, `@inproceedings` forbids `journal=`, `@article` forbids `booktitle=`,
     `@misc` under `plain` style requires `howpublished` or `note`, zero duplicate keys);
  4. SODA 2028 layout & 10-page body budget check (`11pt`, `letterpaper`, `margin=1in`,
     double-blind `\\author{Anonymous Submission}`, body estimate <= 10-page cap);
  5. Read-only TeX compiler probe (never installs software; marks `NOT_RUN` if absent).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
MAIN_TEX = REPO_ROOT / "paper" / "main.tex"
REFS_BIB = REPO_ROOT / "paper" / "references.bib"
VISUAL_STY = REPO_ROOT / "paper" / "ai4math_visual.sty"
FIGURES_DIR = REPO_ROOT / "paper" / "figures"
DEFAULT_OUT_DIR = REPO_ROOT / "work" / "soda28_preview"

ALLOWED_FIGURE_REL_RE = re.compile(r"^figures/[A-Za-z0-9._-]+\.pdf$")

DATE_BLOCK_RE = re.compile(r"(?m)^\\date\{[^\r\n]*\}[ \t]*\r?$")
ACK_SECTION_RE = re.compile(
    r"\\(?:section|subsection|paragraph)\*?\{[^}]*(?:Acknowledgm|Funding)[^}]*\}.*?(?=\\(?:section|bibliographystyle|appendix|end\{document\})|\Z)",
    re.DOTALL | re.IGNORECASE,
)

LEAK_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("windows_drive_path", re.compile(r"(?i)\b[A-Z]:[/\\]")),
    ("users_path", re.compile(r"(?i)(?:/Users/|/home/|/mnt/)")),
    ("work_dir_path", re.compile(r"(?<![A-Za-z0-9_])work/")),
    ("email_leak", re.compile(r"(?i)\b[A-Z0-9._%+-]+@[A-Z0-9.-]+\.[A-Z]{2,}\b")),
    ("repo_or_url_leak", re.compile(r"(?i)(?:https?://|github\.com|gitlab\.com|bitbucket\.org)")),
    ("todo_marker", re.compile(r"\b(?:TODO|TBD|FIXME|XXX)\b")),
    ("proof_sketch", re.compile(r"(?i)\bproof\s+sketch\b")),
    (
        "ordos063_bleed",
        re.compile(
            r"(?i)(?:ORDOS-063|T-ORDOS62|\bT11\b|random-order-vs-worst-case-known-order"
            r"|ORd.{0,8}s(?:\s+Problem)?[\s~#]*62)"
        ),
    ),
    ("residual_thanks", re.compile(r"\\thanks\s*\{")),
    ("residual_ack", re.compile(r"(?i)\\(?:section|subsection|paragraph)\*?\{[^}]*(?:Acknowledgm|Funding)")),
)

BIB_LEAK_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("bib_windows_drive_path", re.compile(r"(?i)\b[A-Z]:[/\\]")),
    ("bib_users_path", re.compile(r"(?i)(?:/Users/|/home/|/mnt/)")),
    ("bib_work_dir_path", re.compile(r"(?<![A-Za-z0-9_])work/")),
    ("bib_email_leak", re.compile(r"(?i)\b[A-Z0-9._%+-]+@[A-Z0-9.-]+\.[A-Z]{2,}\b")),
    ("bib_todo_marker", re.compile(r"\b(?:TODO|TBD|FIXME|XXX)\b")),
)


def require_no_optimize() -> None:
    env_opt = os.environ.get("PYTHONOPTIMIZE", "").strip()
    if (not __debug__) or (env_opt not in ("", "0")):
        raise RuntimeError("SUBMISSION_CHECK_FAILURE: refusing to run under Python -O / PYTHONOPTIMIZE.")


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
    """Return index of matching `}` for `{` at `open_pos` (ignoring escaped braces), or -1."""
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


def replace_latex_command_arg(text: str, cmd: str, replacement: str, *, max_count: int = 0) -> str:
    """Replace `\\cmd{...}` supporting arbitrarily nested balanced braces."""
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


def anonymize_soda_tex(main_text: str) -> str:
    """Derive comment-stripped, anonymized double-blind SODA 2028 LaTeX source."""
    out = strip_tex_comments(main_text)
    out = replace_latex_command_arg(out, "author", r"\author{Anonymous Submission}", max_count=1)
    out = replace_latex_command_arg(out, "thanks", "")
    out = DATE_BLOCK_RE.sub(r"\\date{}", out, count=1)
    out = ACK_SECTION_RE.sub("", out)
    return out


def parse_bibtex_entries(
    bib_text: str,
    *,
    require_plain_misc_locator: bool = True,
) -> tuple[dict[str, dict[str, Any]], list[str]]:
    """Deterministic BibTeX parser verifying entry structure and field compliance."""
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


def validate_tex_and_bib(
    tex_text: str,
    bib_text: str,
    *,
    extra_forbidden_terms: tuple[str, ...] = (),
) -> dict[str, Any]:
    """Run all deterministic static LaTeX, BibTeX, anonymity, and SODA layout checks."""
    require_no_optimize()
    errors: list[str] = []
    cleaned = strip_tex_comments(tex_text)

    # 1. SODA layout requirements (checked on active LaTeX source)
    if not re.search(r"\\documentclass\[[^\]]*11pt[^\]]*\]\{article\}", cleaned):
        errors.append("Missing SODA standard `\\documentclass[11pt,...]{article}`.")
    if "letterpaper" not in cleaned:
        errors.append("Missing `letterpaper` option for SODA US Letter format.")
    if "margin=1in" not in cleaned:
        errors.append("Missing `margin=1in` geometry requirement for SODA format.")
    if not re.search(r"\\author\{Anonymous Submission\}", cleaned):
        errors.append("Double-blind anonymity violated: expected `\\author{Anonymous Submission}`.")

    # 2. Leakage & anonymity checks over RAW tex_text (including comments!) AND bib_text
    for label, pat in LEAK_PATTERNS:
        m = pat.search(tex_text)
        if m:
            errors.append(f"Forbidden leakage `{label}` detected: {m.group(0)!r}")
    for label, pat in BIB_LEAK_PATTERNS:
        m = pat.search(bib_text)
        if m:
            errors.append(f"Forbidden leakage `{label}` detected in references.bib: {m.group(0)!r}")
    for term in extra_forbidden_terms:
        if term and (term.lower() in tex_text.lower() or term.lower() in bib_text.lower()):
            errors.append(f"Forbidden identity token detected: {term!r}")

    # 2.5 Pure-ASCII guard for pdflatex/arXiv OT1 compatibility
    for src_name, raw_src in (("LaTeX", tex_text), ("BibTeX", bib_text)):
        bad_chars = sorted({f"U+{ord(ch):04X}" for ch in raw_src if ord(ch) > 127})
        if bad_chars:
            errors.append(
                f"Non-ASCII characters in {src_name} source (use LaTeX ASCII macros for pdflatex safety): {bad_chars}"
            )

    # 3. Balanced braces (ignoring escaped `\{` and `\}`)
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
                errors.append("Unmatched closing brace `}` in LaTeX source.")
                break
        i += 1
    if brace_depth != 0:
        errors.append(f"Unbalanced braces in LaTeX source (final depth={brace_depth}).")

    # 4. Balanced \begin{env} ... \end{env}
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

    # 5. Labels and \ref / \eqref resolution
    labels = set(re.findall(r"\\label\{([^}]+)\}", cleaned))
    refs = re.findall(r"\\(?:eq)?ref\{([^}]+)\}", cleaned)
    missing_refs = sorted({r for r in refs if r not in labels})
    if missing_refs:
        errors.append(f"Unresolved LaTeX references: {missing_refs}")

    # 6. BibTeX parsing & \cite resolution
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
        errors.append(f"Uncited entries in references.bib (clean up before submission): {uncited_bib}")

    # 7. SODA 10-page body word estimate (between \begin{document} and \bibliographystyle / \appendix)
    doc_start = cleaned.find(r"\begin{document}")
    bib_pos = cleaned.find(r"\bibliographystyle")
    app_pos = cleaned.find(r"\appendix")
    body_end = min([p for p in (bib_pos, app_pos) if p != -1], default=len(cleaned))
    body_tex = cleaned[doc_start:body_end] if doc_start != -1 else cleaned
    # Strip TikZ drawing code (coordinates/style tokens) before estimating prose word count
    body_prose = re.sub(r"\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}", " ", body_tex, flags=re.DOTALL)
    plain_words = re.findall(r"[A-Za-z0-9]+", re.sub(r"\\[A-Za-z]+", " ", body_prose))
    est_pages = round(len(plain_words) / 520.0, 2)
    if len(plain_words) > 5600:
        errors.append(
            f"Estimated body length too long for SODA 10-page limit: {len(plain_words)} words (~{est_pages} pp)."
        )

    return {
        "ok": len(errors) == 0,
        "errors": errors,
        "labels_count": len(labels),
        "refs_checked": len(refs),
        "bib_entries_count": len(bib_entries),
        "cited_keys_count": len(cited_keys),
        "body_words_estimate": len(plain_words),
        "body_pages_estimate": est_pages,
    }


def discover_figure_pdfs(figures_dir: Path = FIGURES_DIR) -> dict[str, bytes]:
    """Collect single-level external vector PDFs matching `^figures/[A-Za-z0-9._-]+\\.pdf$`."""
    found: dict[str, bytes] = {}
    if not figures_dir.is_dir():
        return found
    for item in sorted(figures_dir.rglob("*")):
        if item.is_dir() or item.suffix.lower() != ".pdf":
            continue
        rel = f"figures/{item.relative_to(figures_dir).as_posix()}"
        if "\\" in rel or ".." in rel or rel.startswith(".") or item.name.startswith(".") or not ALLOWED_FIGURE_REL_RE.fullmatch(rel):
            raise RuntimeError(f"Unsafe or disallowed figure path for SODA bundle: {rel!r}")
        found[rel] = item.read_bytes()
    return found


def audit_embedded_pdf_bytes(pdf_bytes: bytes, member_name: str) -> list[str]:
    """Audit binary figure PDF via PyMuPDF text extraction, metadata anonymity scan, and zero Type-3 font check."""
    import pymupdf  # type: ignore[import-untyped]

    errors: list[str] = []
    try:
        doc = pymupdf.open(stream=pdf_bytes, filetype="pdf")
    except Exception as exc:
        return [f"Corrupt or unreadable figure PDF `{member_name}`: {exc}"]
    try:
        if len(doc) == 0:
            return [f"Empty figure PDF `{member_name}`"]
        meta_blob = "\n".join(f"{k}={v or ''}" for k, v in (doc.metadata or {}).items())
        full_chunks: list[str] = []
        type3_fonts: list[str] = []
        for idx in range(len(doc)):
            page = doc[idx]
            full_chunks.append(page.get_text("text"))
            for font in page.get_fonts(full=True):
                if len(font) > 3 and "type3" in str(font[2]).lower():
                    type3_fonts.append(str(font[3]))
        if type3_fonts:
            errors.append(f"Bitmap Type3 fonts in `{member_name}`: {sorted(set(type3_fonts))}")
        blob = "\n".join(full_chunks) + "\n" + meta_blob
        for allowed_pat in ALLOWED_PUBLIC_BENCHMARK_URL_PATTERNS:
            blob = allowed_pat.sub("<PUBLIC_BENCHMARK_REGISTRY>", blob)
        for label, pat in (
            ("author_name_leak", re.compile(r"(?i)\bZihao\s+Wang\b")),
            ("email_leak", re.compile(r"(?i)\b[A-Z0-9._%+-]+@[A-Z0-9.-]+\.[A-Z]{2,}\b")),
            ("repo_or_url_leak", re.compile(r"(?i)(?:https?://|github\.com|gitlab\.com|bitbucket\.org|koooki3)")),
            ("windows_drive_path", re.compile(r"(?i)\b[A-Z]:[/\\]")),
            ("users_path", re.compile(r"(?i)(?:/Users/|/home/|/mnt/)")),
            ("work_dir_path", re.compile(r"(?<![A-Za-z0-9_])work[/\\]")),
        ):
            m = pat.search(blob)
            if m:
                errors.append(f"Double-blind leak `{label}` in `{member_name}`: {m.group(0)!r}")
    finally:
        doc.close()
    return errors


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


ALLOWED_PUBLIC_BENCHMARK_URL_PATTERNS: tuple[re.Pattern[str], ...] = (
    re.compile(r"(?i)https://\s*ordos-\s*problems\.\s*github\.\s*io/?"),
)


def compile_soda_pdf(
    out_dir: Path,
    *,
    max_body_pages: int = 10,
    max_hbox_pt: float = 0.0,
    min_margin_pt: float = 72.0,
) -> dict[str, Any]:
    """Compile exported `soda28.tex` + `references.bib` with real pdflatex/bibtex and verify PDF quality."""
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
        ("pdflatex_1", [pdflatex, "-interaction=nonstopmode", "-halt-on-error", "soda28.tex"]),
        ("bibtex", [bibtex, "soda28"]),
        ("pdflatex_2", [pdflatex, "-interaction=nonstopmode", "-halt-on-error", "soda28.tex"]),
        ("pdflatex_3", [pdflatex, "-interaction=nonstopmode", "-halt-on-error", "soda28.tex"]),
    ):
        proc = _run(cmd)
        if proc.returncode != 0:
            raise RuntimeError(
                f"TeX compilation failed at {stage_name} (exit={proc.returncode}):\n"
                + "\n".join((proc.stdout + proc.stderr).splitlines()[-25:])
            )

    log_text = (out_dir / "soda28.log").read_text(encoding="utf-8", errors="replace")
    undef_refs = sorted(set(re.findall(r"LaTeX Warning: Reference `([^']+)' on page \S+ undefined", log_text)))
    undef_cites = sorted(set(re.findall(r"LaTeX Warning: Citation `([^']+)' on page \S+ undefined", log_text)))
    multi_labels = sorted(set(re.findall(r"LaTeX Warning: Label `([^']+)' multiply defined", log_text)))
    overfull_hbox = [float(x) for x in re.findall(r"Overfull \\hbox \(([0-9.]+)pt too wide\)", log_text)]
    max_hbox = round(max(overfull_hbox), 2) if overfull_hbox else 0.0

    errors: list[str] = []
    if undef_refs:
        errors.append(f"Undefined references in soda28.log: {undef_refs}")
    if undef_cites:
        errors.append(f"Undefined citations in soda28.log: {undef_cites}")
    if multi_labels:
        errors.append(f"Multiply defined labels in soda28.log: {multi_labels}")
    if max_hbox > max_hbox_pt:
        errors.append(f"Overfull \\hbox max {max_hbox}pt exceeds SODA cap {max_hbox_pt}pt")

    pdf_file = out_dir / "soda28.pdf"
    if not pdf_file.is_file():
        errors.append("Expected soda28.pdf was not produced.")

    total_pages: int | None = None
    body_pages: int | None = None
    body_pages_excl_cover: int | None = None
    has_separate_cover_page: bool | None = None
    min_margins_pt: dict[str, float] | None = None
    qmark_pages: list[int] = []
    type3_fonts: list[str] = []
    pdf_audit_status = "NOT_RUN"
    pdf_anonymity_clean: bool | None = None
    try:
        import pymupdf  # type: ignore[import-untyped]

        doc = pymupdf.open(str(pdf_file))
        total_pages = len(doc)
        ref_page: int | None = None
        app_page: int | None = None
        full_text_chunks: list[str] = []
        min_l = min_r = min_t = min_b = 9999.0
        for idx in range(total_pages):
            page = doc[idx]
            pno = idx + 1
            rect = page.rect
            txt = page.get_text("text")
            full_text_chunks.append(txt)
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

        # Check separate Title + Abstract cover page (page 1 without Section 1 heading)
        if total_pages >= 2:
            p1_txt = full_text_chunks[0]
            p2_txt = full_text_chunks[1]
            has_separate_cover_page = (
                "Abstract" in p1_txt
                and not bool(re.search(r"(?m)^\s*1\s+Introduction\b", p1_txt))
                and bool(re.search(r"(?m)^\s*1\s+Introduction\b", p2_txt))
            )
        else:
            has_separate_cover_page = False

        boundary = min([p for p in (ref_page, app_page) if p is not None], default=total_pages + 1)
        if boundary <= total_pages:
            b_blocks = doc[boundary - 1].get_text("blocks")
            body_before = any(
                re.match(r"^(?:References|Appendix\s+A|A\s+Full\s+Proofs)", str(b[4]).strip()) and b[1] > 130.0
                for b in b_blocks
            )
            pages_before_boundary = boundary if body_before else max(1, boundary - 1)
        else:
            pages_before_boundary = total_pages
        body_pages = pages_before_boundary
        body_pages_excl_cover = max(1, pages_before_boundary - 1) if has_separate_cover_page else pages_before_boundary
        min_margins_pt = {
            "left": round(min_l, 1),
            "right": round(min_r, 1),
            "top": round(min_t, 1),
            "bottom": round(min_b, 1),
        }

        meta_blob = " ".join(str(v) for v in (doc.metadata or {}).values())
        doc.close()
        rendered_blob = "\n".join(full_text_chunks) + "\n" + meta_blob
        # Strip explicitly allowlisted public problem-registry URL (allowing PDF line wraps)
        sanitized_blob = rendered_blob
        for allowed_pat in ALLOWED_PUBLIC_BENCHMARK_URL_PATTERNS:
            sanitized_blob = allowed_pat.sub("<PUBLIC_BENCHMARK_REGISTRY>", sanitized_blob)
        pdf_leaks: list[str] = []
        for label, pat in (
            ("author_name_leak", re.compile(r"(?i)\bZihao\s+Wang\b")),
            ("email_leak", re.compile(r"(?i)\b[A-Z0-9._%+-]+@[A-Z0-9.-]+\.[A-Z]{2,}\b")),
            ("repo_or_url_leak", re.compile(r"(?i)(?:https?://|github\.com|gitlab\.com|bitbucket\.org)")),
            ("windows_drive_path", re.compile(r"(?i)\b[A-Z]:[/\\]")),
            ("work_dir_path", re.compile(r"(?<![A-Za-z0-9_])work[/\\]")),
        ):
            m_leak = pat.search(sanitized_blob)
            if m_leak:
                pdf_leaks.append(f"{label}:{m_leak.group(0)!r}")
        if pdf_leaks:
            errors.append(f"Double-blind leak detected in compiled PDF text/metadata: {pdf_leaks}")
        pdf_anonymity_clean = len(pdf_leaks) == 0
        if qmark_pages:
            errors.append(f"Rendered unresolved markers ([?]/??) on PDF pages: {qmark_pages}")
        if type3_fonts:
            errors.append(f"Bitmap Type3 fonts detected in soda28.pdf: {sorted(set(type3_fonts))}")
        if not has_separate_cover_page:
            errors.append("Expected separate Title + Abstract cover page (page 1) with Section 1 starting on page 2.")
        if body_pages_excl_cover is not None and body_pages_excl_cover > max_body_pages:
            errors.append(f"Compiled main body {body_pages_excl_cover} pages exceeds SODA {max_body_pages}-page limit")
        for side, mval in min_margins_pt.items():
            if mval < min_margin_pt:
                errors.append(f"PDF {side} margin {mval}pt is below SODA minimum {min_margin_pt}pt")
        pdf_audit_status = "PASS"
    except ImportError:
        pass

    if errors:
        raise RuntimeError("SODA PDF quality check failed:\n" + "\n".join(errors))

    pdf_bytes = pdf_file.read_bytes()
    pdf_sha = hashlib.sha256(pdf_bytes).hexdigest()
    # Emit venue-named primary double-blind PDF `soda2028.pdf` alongside backward-compatible `soda28.pdf`
    submission_pdf_file = out_dir / "soda2028.pdf"
    submission_pdf_file.write_bytes(pdf_bytes)

    return {
        "available": True,
        "compiler": "pdflatex",
        "status": "PASS",
        "pdf_audit_status": pdf_audit_status,
        "pdf_anonymity_clean": pdf_anonymity_clean,
        "submission_pdf": "soda2028.pdf",
        "submission_pdf_sha256": pdf_sha,
        "total_pages": total_pages,
        "has_separate_cover_page": has_separate_cover_page,
        "body_pages": body_pages,
        "body_pages_excl_cover": body_pages_excl_cover,
        "min_margins_pt": min_margins_pt,
        "overfull_hbox_count": len(overfull_hbox),
        "max_overfull_hbox_pt": max_hbox,
        "question_mark_pages": qmark_pages,
        "type3_fonts": sorted(set(type3_fonts)),
        "pdf_sha256": pdf_sha,
    }


def build_submission(
    out_dir: Path,
    *,
    strict_check: bool = False,
    dry_run: bool = False,
) -> dict[str, Any]:
    require_no_optimize()
    main_text = MAIN_TEX.read_text(encoding="utf-8")
    bib_text = REFS_BIB.read_text(encoding="utf-8")
    anon_tex = anonymize_soda_tex(main_text)

    validation = validate_tex_and_bib(anon_tex, bib_text)
    if not validation["ok"]:
        raise RuntimeError("SODA submission validation failed:\n" + "\n".join(validation["errors"]))

    fig_map = discover_figure_pdfs()
    fig_errors: list[str] = []
    for fig_rel, fig_bytes in fig_map.items():
        fig_errors.extend(audit_embedded_pdf_bytes(fig_bytes, fig_rel))
    for m_fig in re.finditer(r"\\includegraphics(?:\[[^\]]*\])?\{([^}]+)\}", strip_tex_comments(anon_tex)):
        fig_ref = m_fig.group(1).strip()
        if not fig_ref.lower().endswith(".pdf"):
            fig_ref = f"{fig_ref}.pdf"
        if fig_ref not in fig_map:
            fig_errors.append(f"Referenced figure `{fig_ref}` missing from paper/figures/")
    if fig_errors:
        raise RuntimeError("SODA figure PDF audit failed:\n" + "\n".join(fig_errors))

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

    anon_bytes = anon_tex.encode("utf-8")
    bib_bytes = bib_text.encode("utf-8")
    for derived_name, raw_bytes in (("soda28.tex", anon_bytes), ("references.bib", bib_bytes)):
        digest = hashlib.sha256(raw_bytes).hexdigest()
        sums[f"submission/{derived_name}"] = digest
        sha_lines.append(f"{digest}  submission/{derived_name}")

    tex_probe = probe_tex_compiler()
    manifest = {
        "target_venue": "SODA 2028",
        "double_blind": True,
        "main_tex_unmodified": True,
        "strict_check": strict_check,
        "dry_run": dry_run,
        "validation": validation,
        "pdf_compile": tex_probe,
        "artifact_count": len(artifacts),
        "sha256": sums,
    }

    if not dry_run:
        out_dir = out_dir.resolve()
        out_dir.mkdir(parents=True, exist_ok=True)
        (out_dir / "soda28.tex").write_text(anon_tex, encoding="utf-8", newline="\n")
        (out_dir / "references.bib").write_text(bib_text, encoding="utf-8", newline="\n")
        if VISUAL_STY.is_file():
            (out_dir / "ai4math_visual.sty").write_bytes(VISUAL_STY.read_bytes().replace(b"\r\n", b"\n"))
        if fig_map:
            (out_dir / "figures").mkdir(parents=True, exist_ok=True)
            for fig_rel, fig_bytes in fig_map.items():
                (out_dir / fig_rel).write_bytes(fig_bytes)
        if tex_probe.get("available"):
            tex_probe = compile_soda_pdf(out_dir)
            manifest["pdf_compile"] = tex_probe
        (out_dir / "SHA256SUMS.txt").write_text("\n".join(sha_lines) + "\n", encoding="utf-8", newline="\n")
        (out_dir / "REPRODUCIBILITY_MANIFEST.json").write_text(
            json.dumps(manifest, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
            newline="\n",
        )
    return manifest


def main() -> int:
    parser = argparse.ArgumentParser(description="Build and validate anonymized SODA 2028 submission bundle.")
    parser.add_argument("--out-dir", default=str(DEFAULT_OUT_DIR), help="Output directory (default: work/soda28_preview).")
    parser.add_argument("--check", action="store_true", help="Export preview bundle and run all fail-closed static checks.")
    parser.add_argument("--dry-run", action="store_true", help="Run all fail-closed static checks without writing files.")
    args = parser.parse_args()

    try:
        manifest = build_submission(Path(args.out_dir), strict_check=args.check, dry_run=args.dry_run)
    except Exception as exc:  # noqa: BLE001
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1

    v = manifest["validation"]
    p = manifest["pdf_compile"]
    dest = "<dry-run>" if args.dry_run else str(Path(args.out_dir))
    print(
        f"PASS: SODA 2028 anonymized bundle verified in {dest} "
        f"(labels={v['labels_count']}, refs={v['refs_checked']}, cites={v['cited_keys_count']}/{v['bib_entries_count']}, "
        f"body_words~={v['body_words_estimate']}, est_pages~={v['body_pages_estimate']}, "
        f"artifacts={manifest['artifact_count']}, pdf_compile={p['status']})."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
