/-
  Tracked Reproducible Axiom Audit Entrypoint (`lean/AuditAxioms.lean`).

  Run via `scripts/audit_lean_axioms.py` (which invokes `lake build` and
  `lake env lean AuditAxioms.lean`, verifying exact symbol coverage and
  allowed standard axiom sets `[propext, Classical.choice, Quot.sound]`).
-/

import ObliviousOCRS

-- Lemma L-CONCAVE-PART (2 declarations)
#print axioms ObliviousOCRS.concave_vertex_certification
#print axioms ObliviousOCRS.simplex_cover_certification

-- Theorem T15 (2 declarations)
#print axioms ObliviousOCRS.exists_weight_mul_r_ge_one
#print axioms ObliviousOCRS.nonnegative_rank_approx_equivalence

-- Theorems T5, T6, T7, T10(2) (11 declarations)
#print axioms ObliviousOCRS.ks4_ocrs_upper_bound
#print axioms ObliviousOCRS.ks4_fixed_order_upper_bound
#print axioms ObliviousOCRS.ks4_strict_separation
#print axioms ObliviousOCRS.tp5_fixed_order_upper_bound
#print axioms ObliviousOCRS.tp5_ocrs_upper_bound
#print axioms ObliviousOCRS.tp5_strict_separation
#print axioms ObliviousOCRS.k23m_ocrs_upper_bound
#print axioms ObliviousOCRS.k23m_strict_separation
#print axioms ObliviousOCRS.binom_mode_step
#print axioms ObliviousOCRS.binom_mode_le_zero
#print axioms ObliviousOCRS.modelb_rank1_sym_upper_bound

-- Lemma L-ARC-DOM & Theorem T13 (7 declarations)
#print axioms ObliviousOCRS.two_short_arcs_inter_is_arc
#print axioms ObliviousOCRS.finite_short_arcs_inter_is_arc
#print axioms ObliviousOCRS.g_ratio_monotone_iff
#print axioms ObliviousOCRS.g_ratio_ge_one
#print axioms ObliviousOCRS.g_ratio_eq_at_km1
#print axioms ObliviousOCRS.cycarc_g_ge_gk
#print axioms ObliviousOCRS.cycarc_dual_norm_identity

-- Lemma lem:block-cs, Theorem T12, & Theorem T14 (9 declarations)
#print axioms ObliviousOCRS.finite_discrete_cauchy_schwarz
#print axioms ObliviousOCRS.bernoulli_var_le_quarter
#print axioms ObliviousOCRS.block_covariance_sq_bound
#print axioms ObliviousOCRS.blowup_c4_threshold_227_sufficient
#print axioms ObliviousOCRS.blowup_c4_threshold_226_insufficient
#print axioms ObliviousOCRS.blowup_c4_gap_and_ratio_identities
#print axioms ObliviousOCRS.modelb_memoryless_product_cancellation
#print axioms ObliviousOCRS.modelb_u12_global_half
#print axioms ObliviousOCRS.taylor_exp_minus_one_gt_x
