# Paper-to-Lean & Zero-Float Certificate Traceability Map

Updated: 2026-12-29 (v1.1.0 complete-proof manuscript, Sections 1–7 + Appendices A–B) · Toolchain: zero-Mathlib Lean 4.35.0-rc2 (`lean/lakefile.toml`) + pure Python standard-library exact rational verifier (`src/oblivious_ocrs/verify_certificates.py`).

---

## 1. Manuscript (`paper/main.tex` / `main.pdf`) <-> Lean 4.35 Declarations <-> Exact Certificates

| Manuscript Reference (`paper/main.tex`) | Lean 4.35 Module & Locked Declarations (31 total) | Formalized Slice & Explicit Proof-Bridge Boundary | Verified Axioms | Pure-Stdlib Exact Certificate / Verifier |
|---|---|---|---|---|
| **Lemma 4.3** (`lem:concave-part`, Simplex-Partition Concavity) | `ObliviousOCRS.ConcavePartition`:<br>`concave_vertex_certification`, `simplex_cover_certification` | Formalizes propagation of $\min_\sigma$ linear lower bounds over rational convex combinations on $\mathbb{Q}$; hyperplane separation + projected volume sum $= \frac{1}{(n-1)!} \implies$ simplex cover is proved in Section 4 and checked by `verify_two_halfspace_partition_exact`. | `[propext, Classical.choice, Quot.sound]` | `verify_two_halfspace_partition_exact` & 3 pillars + `BlowUp` certificates |
| **Theorem 7.1** (`thm:rankplus`, Nonnegative-Rank Approx.\ Eq.) | `ObliviousOCRS.RankPlus`:<br>`exists_weight_mul_r_ge_one`, `nonnegative_rank_approx_equivalence` | Formalizes $c_{\mathrm{PI}} \le r \cdot c_{\mathrm{OCRS}}$ under normalized rank-$r$ factorization; matrix $\operatorname{rank}_+(\Lambda^*) \le n$ normalization step is proved in Section 7. | `[propext, Classical.choice, Quot.sound]` | `test_r1_rank_plus_universal_bound_on_all_three_pillars` |
| **Theorem 4.4** (`thm:ks4`, $n=4$ Knapsack $\frac{39}{55} < \frac{21}{29}$) | `ObliviousOCRS.PillarAlgebra`:<br>`ks4_ocrs_upper_bound`, `ks4_fixed_order_upper_bound`, `ks4_strict_separation` | Formalizes two-suffix and single-order $(2,1,3,0)$ exact rational elimination and strict gap; online probability derivation and 384-state exact simulation are in Section 4, Appendix B.3, and JSON certificate. | Standard 3 axioms (`ks4_strict_separation`: `[propext, Quot.sound]`) | `certificates/cert_knapsack4_exact.json` (384 states + tree DP + volume sum $1/6$) |
| **Theorem 4.5** (`thm:tp5`, $\mathrm{TP}_5$ Matroid $\frac{8}{13} < \frac{5}{8}$) | `ObliviousOCRS.PillarAlgebra`:<br>`tp5_fixed_order_upper_bound`, `tp5_ocrs_upper_bound`, `tp5_strict_separation` | Formalizes single-order $(0,3,4,1,2)$ upper bound ($c \le 5/8$) and online-independence OCRS bound ($c \le 8/13$); full 3,840-state simulation and tree DP are in Appendix B.4 and JSON certificate. | Standard 3 axioms (`tp5_strict_separation`: `[propext, Quot.sound]`) | `certificates/cert_matroid_tp5_exact.json` (3,840 states + tree DP + automorphism + volume sum $1/24$) |
| **Theorem 4.6** (`thm:k23m`, $K_{2,3}-e$ Matching $\frac{1}{2} < \frac{22}{43}$) | `ObliviousOCRS.PillarAlgebra`:<br>`k23m_ocrs_upper_bound`, `k23m_strict_separation` | Formalizes two-suffix elimination of $p_{23}$ yielding $c \le 1/2$ and strict gap; single-order $(2,3,4,0,1)$ Bellman proof is in Section 4, 3,840-state simulation in Appendix B.5 and JSON certificate. | Standard 3 axioms (`k23m_strict_separation`: `[propext, Quot.sound]`) | `certificates/cert_matching_k23m_exact.json` (3,840 states + single-order tree DP + volume sum $1/24$) |
| **Theorem 6.1(2)** (`thm:modelb-rank1`, Model-B $U_{1,n}$ Binomial Mode) | `ObliviousOCRS.PillarAlgebra`:<br>`binom_mode_step`, `binom_mode_le_zero`, `modelb_rank1_sym_upper_bound` | Defines `binom` from scratch and proves absorption identity, mode monotonicity, and stopping-weighted upper bound $(1-1/n)^{n-1}$ for all $n \ge 2$; $S_n$-symmetrization reduction is proved in Section 6. | `[propext, Quot.sound]` / standard 3 axioms | `certificates/cert_model_b_rank1_exact.json` ($n=3: 4/9$, $n=4: 27/64$) |
| **Lemma 5.3** (`lem:arc-dom`, Contiguous-Arc Dominance) | `ObliviousOCRS.CyclicArc`:<br>`two_short_arcs_inter_is_arc`, `finite_short_arcs_inter_is_arc` | Formalizes that any nonempty finite intersection of short arcs ($m \ge 3, 2r \le m$) is a single contiguous arc of length $\in [1, r]$; $T(\overline{U}) = T(U)$ and uniqueness of $\overline{U}$ are proved in Section 5. | `[propext, Classical.choice, Quot.sound]` | All finite $m \ge 3, 2r \le m$ |
| **Theorem 5.4(1)** (`thm:cycarc-asymp`, $\mathrm{BlowUp}_s(\mathrm{CycArc}(2k,k))$ Dual & $g(\ell)$) | `ObliviousOCRS.CyclicArc`:<br>`g_ratio_monotone_iff`, `g_ratio_ge_one`, `g_ratio_eq_at_km1`, `cycarc_g_ge_gk`, `cycarc_dual_norm_identity` | Formalizes $g(\ell)/g(\ell+1) \ge 1$ iff condition, equality at $\ell=k-1$, minimum over $1 \le \ell \le k$, and dual normalization; connection to $2k$-shift Bellman values is proved in Section 5 and tested in Python. | `[propext, Quot.sound]` / standard 3 axioms | `test_r1_cycarc_2k_exact_closed_form_dual_and_noncyclic_collapse` ($k=2..8$ duals & $k=4,9,16$ collapse) |
| **Lemma 5.2 & Theorem 5.5** (`lem:block-cs`, `thm:blowup-c4`, Block Cauchy–Schwarz & $s \ge 227$) | `ObliviousOCRS.BlowUpAndModelB`:<br>`finite_discrete_cauchy_schwarz`, `bernoulli_var_le_quarter`, `block_covariance_sq_bound`, `blowup_c4_threshold_227_sufficient`, `blowup_c4_threshold_226_insufficient`, `blowup_c4_gap_and_ratio_identities` | Formalizes discrete weighted Cauchy–Schwarz, indicator variance $\le 1/4$, threshold ratio $(9/46)/(29/2231)=873/58$, and sharp integer threshold $s \ge 227$ (and $s=226$ insufficiency); $\mathrm{Var}(\mathrm{Bin}(s,1/2))=s/4$ is proved in Section 5, $D_4$/3-orbit/Bellman bounds in Appendix B.1 and JSON certificate. | `[propext, Quot.sound]` / standard 3 axioms | `certificates/cert_blowup_cycarc4_exact.json` (OCRS $8/23$ + 9-state 4-shift dual + fixed-order $35/97$ + $D_4$ 24-perm cover + 3-orbit $8 \times 24 \times 16$ simulation) |
| **Theorem 6.2** (`thm:modelb-tight`, Model-B Memoryless Thinning & $U_{1,2}$) | `ObliviousOCRS.BlowUpAndModelB`:<br>`modelb_memoryless_product_cancellation`, `modelb_u12_global_half`, `taylor_exp_minus_one_gt_x` | Formalizes global $U_{1,2} \ge 1/2$ boundary, survival product cancellation, and positive Taylor partial sums $\sum_{r=1}^M x^r/r! > x$; real-exponential 3-line proof is in Section 6, rational Taylor bracket simulation in Python tests. | `[propext, Classical.choice, Quot.sound]` | `test_r1_model_b_memoryless_1_over_e_exact_lower_bound` (24-order rational Taylor simulation) |

---

## 2. Analytic Proofs & Empirical Survey Boundaries Outside Lean 4

The following analytic proofs appear in full in `paper/main.tex` (Sections 3–7) without importing real-analysis/measure-theory libraries into the zero-Mathlib Lean project:
- **Theorem 3.2** (`thm:bern-eq`): general-to-Bernoulli quantile reduction and randomized tie-breaking coupling;
- **Theorem 3.3** (`thm:rank1-dual`): sequence-form LP strong duality and von Neumann minimax theorem;
- **Theorems 4.1, 4.2, and 4.7** (`thm:n3-eq`, `thm:part-eq`, `thm:directsum`): $n \le 3$ virtual coupling, partition-matroid Alaei induction, and class-preserving direct sums;
- **Theorem 5.4(2)** (`thm:cycarc-asymp`): non-cyclic lattice-count and Bellman contraction analysis (independently verified in exact rational arithmetic for $k = 4, 9, 16$ in `tests/test_oblivious_ocrs_exact.py`);
- **Theorem 6.1(1) & 6.1(2) symmetrization** (`thm:modelb-rank1`): half-ex-ante threshold proof for arbitrary zero atoms and $S_n$ relabeling symmetrization;
- **Corollary 7.3** (`cor:landscape`): FKG $k$-matchoid extension and class-worst global ratio landscape (Table 1).

**Appendix A Table 2 Empirical Polytope Survey Boundary**: Table 2 (`tab:polytope-survey`) provides valid upper bounds on global infima across 16 finite packing polytopes and does not constitute a proof of global equivalence: the 8 unmarked families ($|\mathrm{supp}(x^*)| \le 5$) are evaluated over full $S_{|\mathrm{supp}(x^*)|}$, whereas the 8 families marked $^\dagger$ ($|\mathrm{supp}(x^*)| \ge 6$: $M(K_4)^\dagger, F_7^\dagger, H_3(K_{2,2,2})^\dagger, \mathrm{Anti3}^\dagger, \mathrm{CompAnti3}^\dagger, \mathrm{CycArc}(3,2)^\dagger, \mathrm{CycArc}(4,2)^\dagger, \mathrm{CycArc}(5,3)^\dagger$) are evaluated over an explicit 5–7 permutation structured test set $\Sigma_{\mathrm{test}}$.

---

## 3. Standalone Reproduction Commands

```sh
python src/oblivious_ocrs/verify_certificates.py
python scripts/export_appendix_h.py --verify-tex
python scripts/audit_lean_axioms.py
```
