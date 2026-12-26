# Order-Oblivious Online Contention Resolution vs. Ex-Ante Prophet Inequalities
## Exact Separations, Connected Amplification, and Structural Boundaries

[![Lean 4.35](https://img.shields.io/badge/Lean-v4.35.0--rc2%20(31%20audited%2C%200%20sorry)-2b7a78)](lean/AuditAxioms.lean)
[![Python 3.11+](https://img.shields.io/badge/Python-3.11%2B%20(pure%20stdlib%20verifier)-3776ab)](pyproject.toml)
[![License: MIT / CC BY 4.0](https://img.shields.io/badge/License-MIT%20%2F%20CC%20BY%204.0-blue)](LICENSE)

**Author**: Zihao Wang (Independent Researcher, `koooki3ovo@gmail.com`, ORCID: [0009-0005-2314-5629](https://orcid.org/0009-0005-2314-5629))  
**Problem Reference**: Will Ma's ORdős Open Problem 64 (`ocrs-ex-ante-equivalence-oblivious-adversary`).  
**Artifact Contents**: Single-source manuscript (`paper/main.tex` + `paper/references.bib`, 23 verified entries, dedicated Title+Abstract cover page + 9-page body + Appendices A–H with self-contained explicit rational policy tables), five exact rational JSON certificates verified solely with Python's standard library (`src/oblivious_ocrs/verify_certificates.py`), round-trip LaTeX Appendix H policy verifier (`scripts/export_appendix_h.py`), zero-dependency Lean 4.35.0-rc2 formalization (6 modules, 31 axiom-audited declarations), isolated exporters for both double-blind SODA submission (`scripts/build_soda_submission.py`) and signed preprint release (`scripts/build_preprint_bundle.py`), and a zero-mock `pytest` regression suite.

---

## Overview & Main Results

Lee and Singla (ESA 2018) proved via LP duality that under a **known fixed** or **uniformly random** arrival order, optimal $c$-selectable Online Contention Resolution Schemes (OCRSs) match optimal $c$-competitive ex-ante prophet inequalities for every downward-closed family $\mathcal{F}$ and every fractional point $x \in P_{\mathcal{F}}$. This repository accompanies our paper resolving whether this equivalence persists under an **oblivious adversarial arrival order** (worst-case permutation $\sigma \in S_n$ fixed before realizations and unknown to the online algorithm) across both reveal models:

1. **General-to-Bernoulli Reduction & Rank-1 Dual Manifold (Theorems 3.2 & 3.3)**: General independent nonnegative distributions (allowing discrete atoms and ties) reduce unconditionally to single-point Bernoulli weights under full reveal (**Model A**), and globally over $P_{\mathcal{F}}$ under active-only reveal (**Model B**). Sequence-form LP duality shows that oblivious OCRSs allow arbitrary nonnegative adversary couplings $\Lambda(\sigma, i)$, whereas oblivious ex-ante prophet inequalities restrict the adversary to the rank-1 product manifold $\mu(\sigma) w_i$.
2. **Exact Equivalence Thresholds in Model A (Theorems 4.1 & 4.2)**: Exact equivalence $c_{\mathrm{OCRS}}^{\mathrm{obl}, A} = c_{\mathrm{PI,gen}}^{\mathrm{obl}, A} = \min_\sigma c_{\mathrm{OCRS}}^{\mathrm{fixed}, A}$ holds for every downward-closed family with $n \le 3$ and for every partition matroid (including all rank-1 matroids) of arbitrary size $n$.
3. **Three-Pillar Pointwise Separation in Model A (Theorems 4.3–4.6)**: At $n = 4$ (exact minimum size) and $n = 5$, Model A strictly separates at explicit rational points $x \in P_{\mathcal{F}}$ across every canonical packing class, lifting to arbitrary $n$ via class-preserving direct sums:
   - **Knapsack** $\mathrm{KS4} = \mathrm{Knapsack}(1,1,1,2; B=3)$ ($n=4$): $\frac{39}{55} < \frac{21}{29}$ (ratio $\frac{385}{377} \approx 1.0212$).
   - **Graphic / Laminar / Strongly Rayleigh Matroid** $\mathrm{TP}_5$ ($n=5$, rank 2): $\frac{8}{13} < \frac{5}{8}$ (ratio $\frac{65}{64} = 1.015625$).
   - **Bipartite Matching** $K_{2,3}-e$ ($n=5$, 2-matroid intersection): $\frac{1}{2} < \frac{22}{43}$ (ratio $\frac{44}{43} \approx 1.0233$).
4. **Connected Amplification & Non-Cyclic Collapse (Theorems 5.2 & 5.4)**: Breaking the additive direct-sum ratio barrier ($\frac{44}{43}$), the connected family $\mathrm{BlowUp}_s(\mathrm{CycArc}(4, 2))$ ($n = 4s + 4$) satisfies two-sided finite-$s$ bounds $\frac{8}{23} \le c_{\mathrm{OCRS}}^{\mathrm{obl}, A} \le \frac{8}{23} + \frac{9}{46\sqrt{s}}$ and $\frac{35}{97} \le c_{\mathrm{PI,gen}}^{\mathrm{obl}, A} \le \min_\sigma c_{\mathrm{OCRS}}^{\mathrm{fixed}, A} \le \frac{35}{97} + \frac{43}{194\sqrt{s}}$ for all $s \ge 1$, strictly separating for every finite $s \ge 227$ across all $(4s+4)!$ orders with exact asymptotic ratio $\frac{805}{776} \approx 1.037371$. Scaling to $\mathrm{BlowUp}_s(\mathrm{CycArc}(2k, k))$ yields the closed-form limit $c^*(k) = \frac{2k^2}{8k^2-5k+1} \to \frac{1}{4}$ via Contiguous-Arc Dominance, while an explicit non-cyclic order proves the full-permutation ratio contracts back to $1$ as $k, s \to \infty$.
5. **Tight Global Separation in Model B (Theorems 6.1 & 6.2)**: Under active-only reveal, rank-1 and partition matroids separate *globally*. Combining the symmetric-point binomial-mode bound $(1 - \frac{1}{n})^{n-1} \to \frac{1}{e}$ with memoryless exponential thinning $p_i = \frac{1 - e^{-x_i}}{x_i}$ (guaranteeing $> \frac{1}{e}$ for all $x \in P_{\mathcal{M}}$) closes the exact global separation ratio $\frac{e}{2} \approx 1.359141$ whenever maximum block size $m_{\max} \to \infty$, with sharp thresholds $m_{\max} = 1, 2, \ge 3$.
6. **Universal Nonnegative-Rank Bound & Class Map (Theorem 7.1 & Corollary 7.3)**: For every downward-closed $\mathcal{F}$, $x \in P_{\mathcal{F}} \cap (0, 1]^n$, and $M \in \{A, B\}$, $c_{\mathrm{OCRS}}^{\mathrm{obl}, M}(\mathcal{F}, x) \ge \frac{1}{\min \operatorname{rank}_+(\Lambda^*)} c_{\mathrm{PI,Bern}}^{\mathrm{obl}, M}(\mathcal{F}, x) \ge \frac{1}{n} c_{\mathrm{PI,Bern}}^{\mathrm{obl}, M}(\mathcal{F}, x)$; on size-stratified general families $\mathcal{C}_n$, the class-worst global ratio lies in $[1, 4 + o(1)]$.

| Domain / Family | Model / Polytope | Pointwise Bound | Global Bound | Exact Certificate / Lean Module |
|---|---|---|---|---|
| Rank-1 / Partition Matroids | A, $P_{\mathcal{M}}$ | $= 1$ | $= 1$ | Analytic (Thm. 4.2) |
| Rank-1 / Partition Matroids | **B**, $P_{\mathcal{M}}$ | $> 1$ ($m_{\max}\ge 2$) | **Tight $= e/2 \approx 1.3591$** ($m_{\max}\to\infty$) | `cert_model_b_rank1_exact.json` · `PillarAlgebra`, `BlowUpAndModelB` |
| Knapsack $\mathrm{KS4}$ ($n = 4$ min.) | A, $P_{\mathcal{F}}$ | $\frac{39}{55} < \frac{21}{29}$ ($\frac{385}{377}$) | Open on $P_{\mathcal{F}}$; $=1$ on $P_{\mathrm{LP}}$ | `cert_knapsack4_exact.json` · `PillarAlgebra`, `ConcavePartition` |
| Matroid $\mathrm{TP}_5$ ($n = 5$) | A, $P_{\mathcal{M}}$ | $\frac{8}{13} < \frac{5}{8}$ ($\frac{65}{64}$) | $= 1$ (2-circuit WR) | `cert_matroid_tp5_exact.json` · `PillarAlgebra`, `ConcavePartition` |
| Bipartite Matching $K_{2,3}-e$ | A, $P_{\mathcal{F}}$ | $\frac{1}{2} < \frac{22}{43}$ ($\frac{44}{43}$) | $\le 1.123$ (class, via $\frac{3-\sqrt{5}}{2}$ S-OCRS) | `cert_matching_k23m_exact.json` · `PillarAlgebra`, `ConcavePartition` |
| Connected $\mathrm{BlowUp}_s(\mathrm{CycArc}(4,2))$ | A, $P_{\mathcal{F}}$ | $\frac{8}{23}$ vs $\frac{35}{97}$ ($\frac{805}{776}$, $\forall s\ge 227$) | $\in [1, 4+o(1)]$ on $\mathcal{C}_n$ (pointwise $O(1)$ vs $\omega(1)$ open) | `cert_blowup_cycarc4_exact.json` · `CyclicArc`, `BlowUpAndModelB` |
| Universal Nonnegative-Rank Bound | A / B | $\ge \frac{1}{\min\operatorname{rank}_+(\Lambda^*)} \ge \frac{1}{n}$ | Applies pointwise | `ObliviousOCRS.RankPlus` |

Version 1.0.1 refines Definition 3.1 to explicitly take the minimum over $\mathrm{supp}(x)$, distinguishes the 8 exact full-permutation polytopes from the 8 restricted-subset heuristic observations in Open Problem 1, adds precompiled deterministic vector figures (`paper/figures/`, `scripts/generate_figures.py`, `paper/ai4math_visual.sty`) and `algorithm2e` pseudocode, and completes readability polishing. All main theorems, all five exact rational certificates, and all 31 axiom-audited Lean 4.35 declarations are unchanged. Archived v1.0.0 records remain at [Zenodo 10.5281/zenodo.25617722](https://doi.org/10.5281/zenodo.25617722) and [SSRN 7863340](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7863340).

See [`docs/PAPER_TO_LEAN_MAP.md`](docs/PAPER_TO_LEAN_MAP.md) for the full theorem-to-Lean-to-certificate traceability matrix and explicit formalization boundaries.

---

## Repository Structure

```text
├── paper/
│   ├── main.tex                         # Single-source manuscript (cover + 9-page body + Appendices A-H)
│   ├── references.bib                   # Verified BibTeX bibliography (23 entries, 100% cited)
│   ├── ai4math_visual.sty               # Pure-ASCII vector styling package
│   └── figures/                         # Precompiled deterministic vector PDFs & standalone TikZ sources
├── certificates/                        # 5 exact rational JSON certificates (KS4, TP5, K23-e, BlowUp, Model B)
├── lean/
│   ├── lean-toolchain                   # Pinned Lean v4.35.0-rc2 (zero Mathlib / network deps)
│   ├── lakefile.toml                    # Lake package manifest (`ObliviousOCRS` v1.0.0)
│   ├── lake-manifest.json               # Locked zero-package manifest (`packages: []`)
│   ├── ObliviousOCRS.lean               # Root library import
│   ├── AuditAxioms.lean                 # Tracked `#print axioms` audit for all 31 locked declarations
│   └── ObliviousOCRS/                   # 6 zero-dependency Lean 4 modules
├── src/oblivious_ocrs/
│   ├── verify_certificates.py           # Pure Python stdlib zero-float verifier (rejects `-O`)
│   └── ocrs_engine.py                   # Sequence-form LP lifting & dual-path behavior simulator
├── scripts/
│   ├── audit_lean_axioms.py             # Standalone Lean cold-build, warning, hygiene & 31-axiom auditor
│   ├── export_appendix_h.py             # Pure-stdlib Appendix H policy exporter & round-trip verifier
│   ├── build_soda_submission.py         # Double-blind SODA submission exporter & leak auditor
│   ├── build_preprint_bundle.py         # Signed preprint exporter (`main.pdf`, `preprint_source.tar.gz`)
│   └── generate_figures.py              # Standalone deterministic vector figure generator
├── tests/
│   ├── test_oblivious_ocrs_exact.py     # Zero-mock positive/negative control regression suite (26 tests)
│   └── test_smoke.py                    # Package version smoke test
├── docs/
│   └── PAPER_TO_LEAN_MAP.md             # Theorem <-> Lean 4.35 <-> exact certificate traceability map
├── .github/workflows/
│   ├── ci.yml                           # CI: pure-stdlib checks, Lean 4.35 cold build, and full pytest
│   └── release.yml                      # Release OIDC checksum attestation for published assets
├── CITATION.cff                         # CFF 1.2.0 citation metadata
└── LICENSE                              # Dual license: MIT (code/Lean/certs) + CC BY 4.0 (paper/docs)
```

---

## Quickstart & Independent Reproduction

All commands below run in a clean standalone clone with zero external monorepo dependencies.

### 1. Pure Standard-Library Exact Rational Certificate Verification (Zero Third-Party Packages)

Requires only Python 3.11+ (no `numpy`, `scipy`, or LP solver):

```bash
python src/oblivious_ocrs/verify_certificates.py
python scripts/export_appendix_h.py --verify-tex
```

Both verifiers explicitly refuse execution under `python -O` or `PYTHONOPTIMIZE=1`.

### 2. Zero-Dependency Lean 4.35 Cold Build & 31-Declaration Axiom Audit

Requires [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0-rc2` from `lean/lean-toolchain`; zero Mathlib downloads):

```bash
python scripts/audit_lean_axioms.py
```

Pass `--lake /path/to/lake` or set `LAKE_BIN` if `lake` is not on `PATH`.

### 3. Full Zero-Mock Regression Suite

Requires `pytest`, `numpy`, `scipy`, and [elan](https://github.com/leanprover/elan) / Lean 4.35 (`lake` on `PATH` or `LAKE_BIN`) for the full suite (optional `pymupdf` and TeX Live enable live PDF auditing):

```bash
PYTHONPATH=src python -m pytest -v
# Without a local Lean installation, run Python-only tests via:
PYTHONPATH=src python -m pytest -v -k "not lean_axiom"
```

### 4. Isolated Preprint and Double-Blind Submission Exporters

Both exporters treat `paper/main.tex` as a read-only single source of truth and never mutate tracked sources:

```bash
# Signed preprint bundle (outputs work/preprint_preview/main.pdf and preprint_source.tar.gz)
python scripts/build_preprint_bundle.py --check

# Double-blind SODA submission bundle (outputs work/soda28_preview/soda2028.pdf if pdflatex is installed)
python scripts/build_soda_submission.py --check
```

### 5. Verifying Published Release Checksums & OIDC Attestations

Published GitHub Releases include `main.pdf`, `preprint_source.tar.gz`, and `SHA256SUMS.txt`. To verify downloaded release assets against both `SHA256SUMS.txt` and GitHub OIDC build attestations:

```bash
sha256sum -c SHA256SUMS.txt
gh attestation verify main.pdf --repo Koooki3/oblivious-ocrs --predicate-type https://github.com/Koooki3/oblivious-ocrs/release-checksums/v1
gh attestation verify preprint_source.tar.gz --repo Koooki3/oblivious-ocrs --predicate-type https://github.com/Koooki3/oblivious-ocrs/release-checksums/v1
```

The release workflow attests to the verified checksums of the published assets; it does not constitute a personal PGP signature or bit-for-bit TeX build provenance.

---

## Citation

See [`CITATION.cff`](CITATION.cff), or use the BibTeX entry below:

```bibtex
@misc{wang2026obliviousocrs,
  author       = {Wang, Zihao},
  title        = {{Order-Oblivious Online Contention Resolution vs.\ Ex-Ante Prophet Inequalities: Exact Separations, Connected Amplification, and Structural Boundaries}},
  year         = {2026},
  url          = {https://github.com/Koooki3/oblivious-ocrs/releases/tag/v1.0.1},
  howpublished = {Preprint and verified artifact release v1.0.1}
}
```

---

## Transparency Statement on AI Assistance

The author directed the research, formulated the verification standards, and takes full responsibility for all mathematical claims and code. AI systems (Google Gemini and OpenAI Codex) assisted with mathematical exploration, exact certificate search, proof drafting and revision, Python implementation, automated testing, and Lean 4 formalization. All finite separation bounds are independently verified over exact rational arithmetic (`fractions.Fraction`), and core structural lemmas are kernel-checked in zero-dependency Lean 4.35 without `sorry` or custom axioms.

---

## License & Contact

- **Code, Lean 4 formalization, exact certificates, scripts, and tests**: [MIT License](LICENSE)
- **Manuscript sources (`paper/`) and documentation (`docs/`, `README.md`)**: [CC BY 4.0](LICENSE)
- **Contact**: Zihao Wang (`koooki3ovo@gmail.com`)
