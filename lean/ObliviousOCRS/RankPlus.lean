/-
  ObliviousOCRS.RankPlus
  Formalization of Theorem `T-RANKPLUS-APPROX-EQ` (Theorem 15):
  For any normalized nonnegative-rank-r decomposition `Λ = ∑_{t < r} α_t Λ_t`
  (`α_t ≥ 0`, `∑ α_t = 1`, `r ≥ 1`), any upper bound `c_OCRS` dominating `⟨Λ, q(R)⟩`
  for all policies `R` satisfies `r * c_OCRS ≥ c_PI`, i.e. `c_OCRS ≥ (1 / r) * c_PI`.
-/

import ObliviousOCRS.RatCore

namespace ObliviousOCRS

open Q

/-- Pigeonhole averaging lemma over `Fin r`: if `r ≥ 1`, there exists an index `t : Fin r`
    achieving the maximum weight and satisfying `∑_{i < r} α_i ≤ r * α_t` (using standard
    axioms `[propext, Classical.choice, Quot.sound]`). -/
theorem exists_index_mul_ge_sum {r : Nat} (hr : 0 < r) (α : Fin r → Q) :
    ∃ t : Fin r, sumFin α ≤q (Q.ofNat r *q α t) := by
  -- Helper: find an explicit maximum index in `Fin (k + 1)`
  have hmax : ∀ (k : Nat) (f : Fin (k + 1) → Q), ∃ t : Fin (k + 1), ∀ i, f i ≤q f t := by
    intro k
    induction k with
    | zero =>
      intro f
      refine ⟨⟨0, by omega⟩, ?_⟩
      intro i
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hi]
      exact le_refl _
    | succ m ih =>
      intro f
      rcases ih (fun i => f i.castSucc) with ⟨t0, ht0⟩
      -- Decidable integer comparison between `f t0.castSucc` and `f (Fin.last (m + 1))`
      by_cases hcmp : (f t0.castSucc).num * (f (Fin.last (m + 1))).den
                    ≤ (f (Fin.last (m + 1))).num * (f t0.castSucc).den
      · refine ⟨Fin.last (m + 1), ?_⟩
        intro i
        cases i using Fin.lastCases with
        | last => exact le_refl _
        | cast j => exact le_trans (ht0 j) hcmp
      · refine ⟨t0.castSucc, ?_⟩
        intro i
        cases i using Fin.lastCases with
        | last =>
          unfold Q.le
          omega
        | cast j => exact ht0 j
  cases r with
  | zero => omega
  | succ m =>
    rcases hmax m α with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have h1 : sumFin α ≤q sumFin (fun _ : Fin (m + 1) => α t) := sumFin_le_sumFin ht
    exact le_trans h1 (le_of_eqv (sumFin_const_eqv (α t)))

/-- Corollary: for normalized weights `∑_{t < r} α_t = 1` (`r ≥ 1`), there exists an
    explicit index `t : Fin r` with `1 ≤ r * α_t`. -/
theorem exists_weight_mul_r_ge_one {r : Nat} (hr : 0 < r) (α : Fin r → Q)
    (hsum : sumFin α ≈q Q.one) :
    ∃ t : Fin r, Q.one ≤q (Q.ofNat r *q α t) := by
  rcases exists_index_mul_ge_sum hr α with ⟨t, ht⟩
  exact ⟨t, le_trans (le_of_eqv (eqv_symm hsum)) ht⟩

/-- **Theorem `T-RANKPLUS-APPROX-EQ` (Nonnegative-Rank Approximate Equivalence)**:
    Let `Policy` be the strategy space, `Λ = ∑_{t < r} α_t Λ_t` be a normalized
    nonnegative rank-1 decomposition (`r ≥ 1`, `α_t ≥ 0`, `∑_t α_t = 1`), and
    `payoff t R ≥ 0` be the linear dual payoff `⟨Λ_t, q(R)⟩` of policy `R`.
    If:
      1. `c_OCRS` dominates the aggregate dual payoff `∑_t α_t * payoff t R` for every `R`
         (i.e. `c_OCRS = F_M(Λ)`), and
      2. For each rank-1 component `t`, there exists a policy `R_t` achieving
         `payoff t R_t ≥ c_PI` (from Theorem 2(2): `F_M(μ^{(t)} (w^{(t)})^T) ≥ c_PI,Bern`),
    then `c_PI ≤ r * c_OCRS` (equivalently `c_OCRS ≥ (1 / r) * c_PI`). -/
theorem nonnegative_rank_approx_equivalence {Policy : Type} {r : Nat} (hr : 0 < r)
    (α : Fin r → Q) (payoff : Fin r → Policy → Q) (c_OCRS c_PI : Q)
    (h_α_nonneg : ∀ t, Q.zero ≤q α t)
    (h_α_sum : sumFin α ≈q Q.one)
    (h_payoff_nonneg : ∀ t R, Q.zero ≤q payoff t R)
    (h_c_PI_nonneg : Q.zero ≤q c_PI)
    (h_ocrs_ub : ∀ R, sumFin (fun t => α t *q payoff t R) ≤q c_OCRS)
    (h_pi_lb : ∀ t, ∃ R, c_PI ≤q payoff t R) :
    c_PI ≤q (Q.ofNat r *q c_OCRS) := by
  rcases exists_weight_mul_r_ge_one hr α h_α_sum with ⟨t, ht⟩
  rcases h_pi_lb t with ⟨Rt, hRt⟩
  -- Nonnegativity of all terms in `∑_{s < r} α_s * payoff s Rt`
  have hterm_nn : ∀ s, Q.zero ≤q (α s *q payoff s Rt) :=
    fun s => mul_nonneg (h_α_nonneg s) (h_payoff_nonneg s Rt)
  -- Dropping all s ≠ t terms gives `α_t * payoff t Rt ≤ ∑_s α_s * payoff s Rt ≤ c_OCRS`
  have hdrop : (α t *q payoff t Rt) ≤q c_OCRS :=
    le_trans (le_sumFin_of_nonneg hterm_nn t) (h_ocrs_ub Rt)
  have h1 : (α t *q c_PI) ≤q c_OCRS :=
    le_trans (mul_le_mul_of_nonneg_left (h_α_nonneg t) hRt) hdrop
  -- Multiply by `r ≥ 0` and apply `1 ≤ r * α_t`
  have hr_nn : Q.zero ≤q Q.ofNat r := by
    rw [nonneg_iff]; simp only [Q.ofNat]; omega
  have h2 : (Q.ofNat r *q (α t *q c_PI)) ≤q (Q.ofNat r *q c_OCRS) :=
    mul_le_mul_of_nonneg_left hr_nn h1
  have h3 : c_PI ≤q ((Q.ofNat r *q α t) *q c_PI) :=
    le_trans (le_of_eqv (eqv_symm (one_mul_eqv c_PI)))
             (mul_le_mul_of_nonneg_right h_c_PI_nonneg ht)
  exact le_trans h3 (le_trans (le_of_eqv (mul_assoc_eqv (Q.ofNat r) (α t) c_PI)) h2)

end ObliviousOCRS
