# Paper-to-Lean and Exact Rational Certificate Traceability Map

Toolchain: standalone zero-Mathlib Lean 4.35.0-rc2 (`lean/lakefile.toml`, `lean/lake-manifest.json`) and pure Python standard-library zero-float verifiers (`src/oblivious_ocrs/verify_certificates.py`, `scripts/export_appendix_h.py`).

---

## 1. Manuscript (`paper/main.tex`) to Lean 4.35 and Certificate Map

| Manuscript Result (`paper/main.tex`) | Lean 4.35 Module & Locked Declarations (31 total) | Scope Formalized in Lean vs. Manuscript / Certificate Layer | Observed Axiom Set | Exact Rational Certificate / Verifier |
|---|---|---|---|---|
| **Lemma 4.7** (Simplex-Partition Concavity) | `ObliviousOCRS.ConcavePartition`:<br>`concave_vertex_certification`, `simplex_cover_certification` | Formalizes propagation of linear and min-over-permutations lower bounds across rational simplex convex combinations; hyperplane separation and exact volume sum `1/(n-1)!` are verified in Python | `[propext, Classical.choice, Quot.sound]` | `verify_two_halfspace_partition_exact` (all 3 pillars + BlowUp) |
| **Theorem 7.1** (Nonnegative-Rank Approx. Eq.) | `ObliviousOCRS.RankPlus`:<br>`exists_weight_mul_r_ge_one`, `nonnegative_rank_approx_equivalence` | Formalizes `c_PI <= r * c_OCRS` from normalized rank-`r` decompositions; matrix normalization `rank_+(Lambda^*) <= n` appears in Appendix F | `[propext, Classical.choice, Quot.sound]` | `test_r1_rank_plus_universal_bound_on_all_three_pillars` |
| **Theorem 4.3** ($n=4$ Knapsack $\frac{39}{55} < \frac{21}{29}$) | `ObliviousOCRS.PillarAlgebra`:<br>`ks4_ocrs_upper_bound`, `ks4_fixed_order_upper_bound`, `ks4_strict_separation` | Formalizes two-suffix and single-permutation `(2,1,3,0)` algebraic elimination and strict comparison; 384-state exact simulation and sparse tree-DP duals are certified in JSON and Appendix H | Standard 3 axioms (`ks4_strict_separation`: `[propext, Quot.sound]`) | `certificates/cert_knapsack4_exact.json` & Appendix H |
| **Theorem 4.4** ($\mathrm{TP}_5$ Matroid $\frac{8}{13} < \frac{5}{8}$) | `ObliviousOCRS.PillarAlgebra`:<br>`tp5_fixed_order_upper_bound`, `tp5_ocrs_upper_bound`, `tp5_strict_separation` | Formalizes single-permutation `(0,3,4,1,2)` upper bound (`5/8`), prefix-independent OCRS upper bound (`8/13`), and strict comparison; 3,840-state exact simulation and automorphism are certified in JSON and Appendix H | Standard 3 axioms (`tp5_strict_separation`: `[propext, Quot.sound]`) | `certificates/cert_matroid_tp5_exact.json` & Appendix H |
| **Theorem 4.5** ($K_{2,3}-e$ Matching $\frac{1}{2} < \frac{22}{43}$) | `ObliviousOCRS.PillarAlgebra`:<br>`k23m_ocrs_upper_bound`, `k23m_strict_separation` | Formalizes two-suffix elimination of `p_{23}` (`c <= 1/2`) and strict comparison; single-permutation `22/43` dual and 3,840-state simulation are certified in JSON and Appendix H | Standard 3 axioms (`k23m_strict_separation`: `[propext, Quot.sound]`) | `certificates/cert_matching_k23m_exact.json` & Appendix H |
| **Theorem 6.1(2)** (Model-B $U_{1,n}$ Binomial Mode) | `ObliviousOCRS.PillarAlgebra`:<br>`binom_mode_step`, `binom_mode_le_zero`, `modelb_rank1_sym_upper_bound` | Defines `binom` from scratch and proves absorption identity, mode monotonicity, and weighted stopping bound `(1-1/n)^(n-1)`; `S_n` symmetrization appears in Appendix E | `binom_mode_step/le_zero`: `[propext, Quot.sound]`; third: standard 3 | `certificates/cert_model_b_rank1_exact.json` ($n=3: 4/9$, $n=4: 27/64$) |
| **Lemma 5.3** (Contiguous-Arc Dominance) | `ObliviousOCRS.CyclicArc`:<br>`two_short_arcs_inter_is_arc`, `finite_short_arcs_inter_is_arc` | Proves that any nonempty finite intersection of length-`r` cyclic arcs on `Z_m` (`m >= 3`, `2r <= m`) is a single contiguous arc of length in `[1, r]`; minimal covering corollary appears in Appendix D | `[propext, Classical.choice, Quot.sound]` | All finite `m >= 3`, `2r <= m` |
| **Theorem 5.4(1)** ($\mathrm{BlowUp}_s(\mathrm{CycArc}(2k,k))$ Dual & $g(L)$) | `ObliviousOCRS.CyclicArc`:<br>`g_ratio_monotone_iff`, `g_ratio_ge_one`, `g_ratio_eq_at_km1`, `cycarc_g_ge_gk`, `cycarc_dual_norm_identity` | Proves `g(L)/g(L+1) >= 1` equivalence, equality at `L = k-1`, global extremum over `1 <= L <= k`, and dual normalization; `2k`-shift Bellman connection appears in Appendix D and exact Python tests | `cycarc_dual_norm_identity`: `[propext, Quot.sound]`; other 4: standard 3 | `test_r1_cycarc_2k_exact_closed_form_dual_and_noncyclic_collapse` |
| **Lemma 5.1 & Theorem 5.2** (Block Cauchy-Schwarz & $s \ge 227$) | `ObliviousOCRS.BlowUpAndModelB`:<br>`finite_discrete_cauchy_schwarz`, `bernoulli_var_le_quarter`, `block_covariance_sq_bound`, `blowup_c4_threshold_227_sufficient`, `blowup_c4_threshold_226_insufficient`, `blowup_c4_gap_and_ratio_identities` | Proves discrete weighted Cauchy-Schwarz, indicator variance `<= 1/4`, exact ratio `(9/46)/(29/2231) = 873/58`, and sharp integer threshold `s >= 227` (`226` insufficient); `D_4`/3-orbit/Bellman simulation is certified in JSON and Appendix H | Last 3: `[propext, Quot.sound]`; first 3: standard 3 | `certificates/cert_blowup_cycarc4_exact.json` & Appendix H |
| **Theorem 6.2** (Model-B Memoryless Thinning & $U_{1,2}$ Boundary) | `ObliviousOCRS.BlowUpAndModelB`:<br>`modelb_memoryless_product_cancellation`, `modelb_u12_global_half`, `taylor_exp_minus_one_gt_x` | Proves `U_{1,2}` global `1/2` boundary, survival-product substitution, and positive Taylor partial-sum inequality; real-exponential proof appears in Appendix E, rational Taylor bracket simulation on `U_{1,4}` in pytest | `[propext, Classical.choice, Quot.sound]` | `test_r1_model_b_memoryless_1_over_e_exact_lower_bound` |

---

## 2. Analytic Proofs Remaining in the Manuscript (Not Mechanized in Lean)

To keep the Lean 4 artifact completely standalone with zero Mathlib or real-measure dependencies, the following analytic results are proved in full in `paper/main.tex` (Appendices A–F) rather than mechanized in Lean:

- **Theorem 3.2** (General-to-Bernoulli quantile reduction with arbitrary discrete atoms and ties);
- **Theorem 3.3** (Sequence-form LP strong duality and von Neumann minimax on compact convex polytopes);
- **Theorems 4.1, 4.2, and 4.6** ($n \le 3$ virtual-acceptance coupling, partition-matroid Alaei residual-mass scheme, and direct-sum lifting; cross-checked on representative instances via `src/oblivious_ocrs/ocrs_engine.py`);
- **Theorem 5.4(2)** (Non-cyclic lattice-point counting and Bellman recursion; exact `Fraction` checks for $k \in \{4, 9, 16\}$ in `tests/test_oblivious_ocrs_exact.py`);
- **Theorem 6.1(1)** (Single positive threshold $\tau = \frac{1}{2}\mathrm{ExAnte}(D, x)$ yielding Model-B $\frac{1}{2}$ lower bound);
- **Corollary 7.3** (FKG $k$-matchoid extension of Feldman–Svensson–Zenklusen, $\mathcal{C}_n$ disjoint-block bound, and Table 1 literature synthesis).

---

## 3. One-Command Standalone Verification

```bash
python src/oblivious_ocrs/verify_certificates.py
python scripts/export_appendix_h.py --verify-tex
python scripts/audit_lean_axioms.py
```

The Lean auditor performs built-in static hygiene checks (zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`), validates `lean/AuditAxioms.lean`, runs a zero-warning cold build (`lake clean && lake build`), and verifies `#print axioms` across all 31 locked declarations against the standard axiom allowlist.
