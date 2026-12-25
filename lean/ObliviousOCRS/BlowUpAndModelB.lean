/-
  ObliviousOCRS.BlowUpAndModelB
  Machine-checked formalization of:
    - Lemma `lem:block-cs` & Theorem T12 (`T-BLOWUP-CYCARC4-AMP`):
        * Finite discrete weighted Cauchy-Schwarz inequality;
        * Bernoulli indicator variance bound `p * (1 - p) <= 1/4`;
        * Block covariance squared bound `(E[(N - mu)(I - p)])^2 <= Var(N) * p(1 - p) <= (1/4) Var(N)`;
        * Exact integer separation threshold `227 * 58^2 > 873^2` and minimality `226 * 58^2 <= 873^2`;
        * Exact rational gap `35/97 - 8/23 = 29/2231` and limit ratio `(35/97)/(8/23) = 805/776`.
    - Theorem T14 (`T-MODELB-RANK1-TIGHT`):
        * Exact product cancellation `prod (1 - p_j x_j) = prod b_j` under `p_j x_j = 1 - b_j`;
        * Exact `m_max = 2` (`U_{1,2}`) global `1/2` boundary proof (`p0 = 1`, `p1 = 1/(2(1 - x0))`);
        * Exact rational exponential Taylor positive-tail inequality `sum_{r=1}^{M} x^r / r! > x`.
-/

import ObliviousOCRS.RatCore

namespace ObliviousOCRS

open Q

/-! ### Part 1: Finite Discrete Weighted Cauchy-Schwarz & Block Variance Bound (T12) -/

/-- Pure algebraic inequality on `Q`: `2ab ≤ a^2 + b^2`. -/
theorem two_mul_le_sq_add_sq (a b : Q) :
    (Q.ofInt 2 *q (a *q b)) ≤q ((a *q a) +q (b *q b)) := by
  have hsq : 0 ≤ (a.num * b.den - b.num * a.den) * (a.num * b.den - b.num * a.den) :=
    int_sq_nonneg _
  have hineq : 2 * (a.num * b.den * (b.num * a.den))
             ≤ a.num * b.den * (a.num * b.den) + b.num * a.den * (b.num * a.den) := by grind
  have hmul := Int.mul_le_mul_of_nonneg_right hineq (Int.mul_nonneg (den_nonneg a) (den_nonneg b))
  simp only [Q.le, Q.add, Q.mul, Q.ofInt]
  have eL : 2 * (a.num * b.num) * (a.den * a.den * (b.den * b.den))
          = 2 * (a.num * b.den * (b.num * a.den)) * (a.den * b.den) := by grind
  have eR : (a.num * a.num * (b.den * b.den) + b.num * b.num * (a.den * a.den)) * (1 * (a.den * b.den))
          = (a.num * b.den * (a.num * b.den) + b.num * a.den * (b.num * a.den)) * (a.den * b.den) := by grind
  rw [eL, eR]
  exact hmul

/-- **Finite Discrete Weighted Cauchy-Schwarz Inequality**:
    For any finite space `Fin N`, nonnegative weights `w : Fin N → Q`, and functions
    `f g : Fin N → Q`,
    `(∑_i w_i f_i g_i)^2 ≤ (∑_i w_i f_i^2) * (∑_i w_i g_i^2)`. -/
theorem finite_discrete_cauchy_schwarz {N : Nat} (w f g : Fin N → Q)
    (hw : ∀ i, Q.zero ≤q w i) :
    (sumFin (fun i => w i *q (f i *q g i)) *q sumFin (fun i => w i *q (f i *q g i)))
    ≤q (sumFin (fun i => w i *q (f i *q f i)) *q sumFin (fun i => w i *q (g i *q g i))) := by
  have hpair : ∀ i j : Fin N,
      (Q.ofInt 2 *q ((w i *q (f i *q g i)) *q (w j *q (f j *q g j))))
      ≤q ((w i *q (f i *q f i)) *q (w j *q (g j *q g j))
        +q (w j *q (f j *q f j)) *q (w i *q (g i *q g i))) := by
    intro i j
    have hww : Q.zero ≤q (w i *q w j) := mul_nonneg (hw i) (hw j)
    have h2 := mul_le_mul_of_nonneg_left hww (two_mul_le_sq_add_sq (f i *q g j) (f j *q g i))
    have hL_eqv : (Q.ofInt 2 *q ((w i *q (f i *q g i)) *q (w j *q (f j *q g j))))
               ≈q ((w i *q w j) *q (Q.ofInt 2 *q ((f i *q g j) *q (f j *q g i)))) := by
      simp only [Q.eqv, Q.mul, Q.ofInt]; grind
    have hR_eqv : ((w i *q w j) *q (((f i *q g j) *q (f i *q g j)) +q ((f j *q g i) *q (f j *q g i))))
               ≈q ((w i *q (f i *q f i)) *q (w j *q (g j *q g j))
                 +q (w j *q (f j *q f j)) *q (w i *q (g i *q g i))) := by
      apply eqv_trans (mul_add_eqv _ _ _)
      apply add_eqv_add
      · simp only [Q.eqv, Q.mul]; grind
      · simp only [Q.eqv, Q.mul]; grind
    exact le_trans (le_of_eqv hL_eqv) (le_trans h2 (le_of_eqv hR_eqv))
  have hsum := sumFin_le_sumFin (fun i : Fin N => sumFin_le_sumFin (fun j : Fin N => hpair i j))
  have hprod_sum : ∀ (a b : Fin N → Q),
      (sumFin a *q sumFin b) ≈q sumFin (fun i => sumFin (fun j => a i *q b j)) := by
    intro a b
    exact eqv_trans (sumFin_mul_right_eqv a (sumFin b))
                    (sumFin_eqv_sumFin (fun i => sumFin_mul_left_eqv (a i) b))
  let A := fun i : Fin N => w i *q (f i *q g i)
  let B := fun i : Fin N => w i *q (f i *q f i)
  let C := fun i : Fin N => w i *q (g i *q g i)
  have hLHS_eqv : (Q.ofInt 2 *q (sumFin A *q sumFin A))
               ≈q sumFin (fun i => sumFin (fun j => Q.ofInt 2 *q (A i *q A j))) := by
    apply eqv_trans (eqv_mul_left (Q.ofInt 2) (hprod_sum A A))
    apply eqv_trans (sumFin_mul_left_eqv (Q.ofInt 2) _)
    exact sumFin_eqv_sumFin (fun i => sumFin_mul_left_eqv (Q.ofInt 2) _)
  have hRHS_eqv : sumFin (fun i => sumFin (fun j => (B i *q C j) +q (B j *q C i)))
               ≈q (Q.ofInt 2 *q (sumFin B *q sumFin C)) := by
    have s1 := eqv_trans (sumFin_eqv_sumFin (fun i => sumFin_add_eqv (fun j => B i *q C j) (fun j => B j *q C i)))
                         (sumFin_add_eqv _ _)
    have s2 : sumFin (fun i => sumFin (fun j => B j *q C i))
           ≈q sumFin (fun i => sumFin (fun j => B i *q C j)) :=
      sumFin_swap_eqv (fun i j => B j *q C i)
    have s3 : ((sumFin B *q sumFin C) +q (sumFin B *q sumFin C))
           ≈q (Q.ofInt 2 *q (sumFin B *q sumFin C)) := by
      simp only [Q.eqv, Q.add, Q.mul, Q.ofInt]; grind
    exact eqv_trans s1
      (eqv_trans (add_eqv_add (eqv_symm (hprod_sum B C)) (eqv_trans s2 (eqv_symm (hprod_sum B C)))) s3)
  have h2le : (Q.ofInt 2 *q (sumFin A *q sumFin A)) ≤q (Q.ofInt 2 *q (sumFin B *q sumFin C)) :=
    le_trans (le_of_eqv hLHS_eqv) (le_trans hsum (le_of_eqv hRHS_eqv))
  change (sumFin A *q sumFin A) ≤q (sumFin B *q sumFin C)
  simp only [Q.le, Q.mul, Q.ofInt, Int.one_mul] at h2le ⊢
  have h2mul : 2 * ((sumFin A).num * (sumFin A).num * ((sumFin B).den * (sumFin C).den))
             ≤ 2 * ((sumFin B).num * (sumFin C).num * ((sumFin A).den * (sumFin A).den)) := by
    have e1 : 2 * ((sumFin A).num * (sumFin A).num) * ((sumFin B).den * (sumFin C).den)
            = 2 * ((sumFin A).num * (sumFin A).num * ((sumFin B).den * (sumFin C).den)) := Int.mul_assoc _ _ _
    have e2 : 2 * ((sumFin B).num * (sumFin C).num) * ((sumFin A).den * (sumFin A).den)
            = 2 * ((sumFin B).num * (sumFin C).num * ((sumFin A).den * (sumFin A).den)) := Int.mul_assoc _ _ _
    rw [← e1, ← e2]
    exact h2le
  omega

/-- **Bernoulli Indicator Variance Upper Bound**:
    For every `p : Q`, `p * (1 - p) ≤ 1/4` (since `1 - 4p(1-p) = (2p - 1)^2 ≥ 0`). -/
theorem bernoulli_var_le_quarter (p : Q) :
    (p *q (Q.one -q p)) ≤q Q.mkQ 1 4 (by omega) := by
  have hsq : 0 ≤ (2 * p.num - p.den) * (2 * p.num - p.den) := int_sq_nonneg _
  simp only [Q.le, Q.sub, Q.mul, Q.one, Q.ofInt, Q.mkQ]
  grind

/-- **Lemma `lem:block-cs` (Block Covariance Squared Bound)**:
    On any finite probability space `(Fin N, w)` (`w ≥ 0`, `∑ w = 1`), for any random
    variable `X : Fin N → Q` with mean `μ` and any `{0, 1}`-valued indicator `I : Fin N → Q`
    with probability `p = ∑_ω w(ω) I(ω)`:
      `(∑_ω w(ω)(X(ω) - μ)(I(ω) - p))^2 ≤ (∑_ω w(ω)(X(ω) - μ)^2) * p(1 - p) ≤ (1/4) Var(X)`. -/
theorem block_covariance_sq_bound {N : Nat} (w X I : Fin N → Q) (μ p : Q)
    (hw : ∀ i, Q.zero ≤q w i)
    (hw_sum : sumFin w ≈q Q.one)
    (hI_bool : ∀ i, I i = Q.zero ∨ I i = Q.one)
    (hp : sumFin (fun i => w i *q I i) ≈q p) :
    let cov := sumFin (fun i => w i *q ((X i -q μ) *q (I i -q p)))
    let varX := sumFin (fun i => w i *q ((X i -q μ) *q (X i -q μ)))
    (cov *q cov) ≤q (varX *q (p *q (Q.one -q p)))
    ∧ (cov *q cov) ≤q (varX *q Q.mkQ 1 4 (by omega)) := by
  intro cov varX
  have hcs := finite_discrete_cauchy_schwarz w (fun i => X i -q μ) (fun i => I i -q p) hw
  have hvarI : sumFin (fun i => w i *q ((I i -q p) *q (I i -q p))) ≈q (p *q (Q.one -q p)) := by
    have hpt : ∀ i, (w i *q ((I i -q p) *q (I i -q p)))
                 ≈q ((w i *q I i) *q (Q.one -q Q.ofInt 2 *q p) +q w i *q (p *q p)) := by
      intro i
      rcases hI_bool i with h0 | h1
      · rw [h0]; simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.zero, Q.one, Q.ofInt]; grind
      · rw [h1]; simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.one, Q.ofInt]; grind
    have s1 := sumFin_eqv_sumFin hpt
    have s2 := sumFin_add_eqv (fun i => (w i *q I i) *q (Q.one -q Q.ofInt 2 *q p))
                              (fun i => w i *q (p *q p))
    have s3 : sumFin (fun i => (w i *q I i) *q (Q.one -q Q.ofInt 2 *q p))
           ≈q (p *q (Q.one -q Q.ofInt 2 *q p)) :=
      eqv_trans (eqv_symm (sumFin_mul_right_eqv (fun i => w i *q I i) _)) (eqv_mul_right hp _)
    have s4 : sumFin (fun i => w i *q (p *q p)) ≈q (p *q p) :=
      eqv_trans (eqv_symm (sumFin_mul_right_eqv w (p *q p)))
        (eqv_trans (eqv_mul_right hw_sum (p *q p)) (one_mul_eqv (p *q p)))
    have s5 : ((p *q (Q.one -q Q.ofInt 2 *q p)) +q (p *q p)) ≈q (p *q (Q.one -q p)) := by
      simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.one, Q.ofInt]; grind
    exact eqv_trans s1 (eqv_trans s2 (eqv_trans (add_eqv_add s3 s4) s5))
  have h1 : (cov *q cov) ≤q (varX *q (p *q (Q.one -q p))) :=
    le_trans hcs (le_of_eqv (eqv_mul_left varX hvarI))
  have hvarX_nn : Q.zero ≤q varX :=
    sumFin_nonneg (fun i => mul_nonneg (hw i) (sq_nonneg (X i -q μ)))
  have h2 : (cov *q cov) ≤q (varX *q Q.mkQ 1 4 (by omega)) :=
    le_trans h1 (mul_le_mul_of_nonneg_left hvarX_nn (bernoulli_var_le_quarter p))
  exact ⟨h1, h2⟩

/-! ### Part 2: Theorem T12 Exact Finite-s Separation Threshold (`s ≥ 227`) & Gap Identities -/

/-- **Theorem T12 (Strict Separation Threshold Sufficiency)**: `s ≥ 227 => s * 58^2 > 873^2`. -/
theorem blowup_c4_threshold_227_sufficient (s : Nat) (hs : 227 ≤ s) :
    873 * 873 < s * (58 * 58) := by
  omega

/-- **Theorem T12 (Exact Minimality of Threshold `227`)**: `226 * 58^2 ≤ 873^2`. -/
theorem blowup_c4_threshold_226_insufficient :
    226 * (58 * 58) ≤ 873 * 873 := by
  omega

/-- **Theorem T12 (Exact Asymptotic Gap, Threshold Ratio, and Amplification Identities)**:
    `35/97 - 8/23 = 29/2231`, `(9/46) / (29/2231) = 873/58` (exact threshold ratio
    yielding `s ≥ 227`), `(35/97) = (805/776) * (8/23)`, and `44/43 < 805/776`. -/
theorem blowup_c4_gap_and_ratio_identities :
    ((Q.mkQ 35 97 (by omega) -q Q.mkQ 8 23 (by omega)) ≈q Q.mkQ 29 2231 (by omega))
    ∧ ((Q.mkQ 9 46 (by omega) *q Q.mkQ 2231 29 (by omega)) ≈q Q.mkQ 873 58 (by omega))
    ∧ (Q.mkQ 35 97 (by omega) ≈q (Q.mkQ 805 776 (by omega) *q Q.mkQ 8 23 (by omega)))
    ∧ (Q.mkQ 44 43 (by omega) <q Q.mkQ 805 776 (by omega)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Q.eqv, Q.sub, Q.mkQ]; omega
  · simp only [Q.eqv, Q.mul, Q.mkQ]; omega
  · simp only [Q.eqv, Q.mul, Q.mkQ]; omega
  · simp only [Q.lt, Q.mkQ]; omega

/-! ### Part 3: Theorem T14 (Model-B Memoryless Thinning, `U_{1,2}` Boundary, & Taylor Tail) -/

/-- **Theorem T14 (Exact Memoryless Survival-Product Cancellation)**:
    For any prefix list of `(p_j, x_j, b_j)` satisfying `p_j * x_j = 1 - b_j`,
    `∏_j (1 - p_j x_j) = ∏_j b_j` identically. -/
theorem modelb_memoryless_product_cancellation (triples : List (Q × Q × Q))
    (hcal : ∀ t ∈ triples, (t.1 *q t.2.1) ≈q (Q.one -q t.2.2)) :
    prodList (triples.map (fun t => Q.one -q (t.1 *q t.2.1)))
    ≈q prodList (triples.map (fun t => t.2.2)) := by
  induction triples with
  | nil => exact eqv_refl Q.one
  | cons hd tl ih =>
    simp only [List.map_cons, prodList]
    have hhd : (Q.one -q (hd.1 *q hd.2.1)) ≈q hd.2.2 := by
      have h1 := hcal hd (by simp)
      simp only [Q.eqv, Q.sub, Q.mul, Q.one, Q.ofInt] at h1 ⊢
      grind
    have htl := ih (fun t ht => hcal t (by simp [ht]))
    exact eqv_trans (eqv_mul_right hhd _) (eqv_mul_left hd.2.2 htl)

/-- **Theorem T14 (Exact `m_max = 2` Global `1/2` Boundary for `U_{1,2}`)**:
    On `U_{1,2}` with `0 < x0 ≤ x1` and `x0 + x1 ≤ 1`, the memoryless Model-B policy
    `p0 = 1`, `p1 = 1 / (2 * (1 - x0))` satisfies `0 ≤ p1 ≤ 1` and achieves selectability
    `≥ 1/2` for BOTH elements under BOTH arrival orders `(0, 1)` and `(1, 0)`. -/
theorem modelb_u12_global_half (x0 x1 : Q)
    (hx0_pos : Q.zero <q x0) (hx01 : x0 ≤q x1) (hsum : (x0 +q x1) ≤q Q.one) :
    ∃ p1 : Q,
      (Q.zero ≤q p1) ∧ (p1 ≤q Q.one)
      ∧ (Q.mkQ 1 2 (by omega) ≤q (Q.one -q (p1 *q x1)))
      ∧ (Q.mkQ 1 2 (by omega) ≤q p1)
      ∧ (Q.mkQ 1 2 (by omega) ≤q (p1 *q (Q.one -q x0))) := by
  have hx0_le_half : (Q.ofInt 2 *q x0) ≤q Q.one := by
    have := le_trans (add_le_add (le_refl x0) hx01) hsum
    apply le_of_eqv_left _ this
    simp only [Q.eqv, Q.add, Q.mul, Q.ofInt]; grind
  have h1mx0_pos : 0 < 2 * (x0.den - x0.num) := by
    simp only [Q.le, Q.mul, Q.one, Q.ofInt] at hx0_le_half
    have hd := x0.den_pos
    omega
  let p1 : Q := ⟨x0.den, 2 * (x0.den - x0.num), h1mx0_pos⟩
  refine ⟨p1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nonneg_iff]; exact den_nonneg x0
  · simp only [Q.le, Q.mul, Q.one, Q.ofInt, p1] at hx0_le_half ⊢; omega
  · simp only [Q.le, Q.add, Q.sub, Q.mul, Q.one, Q.ofInt, Q.mkQ, p1] at hsum ⊢; grind
  · rw [pos_iff] at hx0_pos; simp only [Q.le, Q.mkQ, p1]; omega
  · simp only [Q.le, Q.sub, Q.mul, Q.one, Q.ofInt, Q.mkQ, p1]; grind

/-- Exact factorial `n!`. -/
def fact : Nat → Nat
  | 0     => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (by omega) ih

/-- Exact rational power `x^k`. -/
def powQ (x : Q) : Nat → Q
  | 0     => Q.one
  | k + 1 => x *q powQ x k

theorem powQ_pos {x : Q} (hx : Q.zero <q x) (k : Nat) : Q.zero <q powQ x k := by
  induction k with
  | zero => simp only [powQ, Q.lt, Q.zero, Q.one, Q.ofInt]; omega
  | succ j ih =>
    simp only [powQ]
    rw [pos_iff] at hx ih ⊢
    exact Int.mul_pos hx ih

/-- Exact rational Taylor partial sum `∑_{r=1}^{M} x^r / r!` approximating `e^x - 1`. -/
def expMinusOneTaylor (x : Q) : Nat → Q
  | 0     => Q.zero
  | m + 1 => expMinusOneTaylor x m +q (powQ x (m + 1) *q Q.mkQ 1 (fact (m + 1)) (fact_pos (m + 1)))

/-- **Theorem T14 (Strict Rational Taylor Tail Bound)**:
    For every `x > 0` and every truncation order `M ≥ 2`, `x < ∑_{r=1}^{M} x^r / r!`. -/
theorem taylor_exp_minus_one_gt_x (x : Q) (M : Nat) (hx : Q.zero <q x) (hM : 2 ≤ M) :
    x <q expMinusOneTaylor x M := by
  have lt_add_pos : ∀ {a b c : Q}, a <q b → Q.zero <q c → a <q (b +q c) := by
    intro a b c hab hc
    rw [pos_iff] at hc
    simp only [Q.lt, Q.add] at hab ⊢
    have h1 := Int.mul_lt_mul_of_pos_right hab c.den_pos
    have h2 : 0 < c.num * (a.den * b.den) := Int.mul_pos hc (Int.mul_pos a.den_pos b.den_pos)
    grind
  have hbase : x <q expMinusOneTaylor x 2 := by
    simp only [expMinusOneTaylor, powQ, fact]
    have hx2 : Q.zero <q (x *q (x *q Q.one) *q Q.mkQ 1 (2 * (1 * 1)) (by omega)) := by
      rw [pos_iff] at hx ⊢
      simp only [Q.mul, Q.one, Q.ofInt, Q.mkQ, Int.mul_one]
      exact Int.mul_pos hx hx
    have h1 : x ≈q (Q.zero +q (x *q Q.one *q Q.mkQ 1 (1 * 1) (by omega))) := by
      simp only [Q.eqv, Q.add, Q.mul, Q.zero, Q.one, Q.ofInt, Q.mkQ]; grind
    have hlt_of_eqv : ∀ {a b c : Q}, a ≈q b → Q.zero <q c → a <q (b +q c) := by
      intro a b c hab hc
      rw [pos_iff] at hc
      simp only [Q.eqv] at hab
      simp only [Q.lt, Q.add]
      have h2 : 0 < c.num * (a.den * b.den) := Int.mul_pos hc (Int.mul_pos a.den_pos b.den_pos)
      have h1' : a.num * (b.den * c.den) = b.num * (a.den * c.den) := by grind
      grind
    exact hlt_of_eqv h1 hx2
  obtain ⟨d, rfl⟩ : ∃ d, M = d + 2 := ⟨M - 2, by omega⟩
  clear hM
  induction d with
  | zero => exact hbase
  | succ d' ih =>
    simp only [expMinusOneTaylor]
    have hterm_pos : Q.zero <q (powQ x (d' + 3) *q Q.mkQ 1 (fact (d' + 3)) (fact_pos (d' + 3))) := by
      have hp := powQ_pos hx (d' + 3)
      rw [pos_iff] at hp ⊢
      simp only [Q.mul, Q.mkQ]
      omega
    exact lt_add_pos ih hterm_pos

end ObliviousOCRS
