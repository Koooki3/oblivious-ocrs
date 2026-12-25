/-
  ObliviousOCRS.PillarAlgebra
  Machine-checked exact rational algebraic upper bounds for:
    - Theorem T5 (KS4, n = 4): c_OCRS <= 39/55 < 21/29 = c_fixed;
    - Theorem T6 (Matroid TP5, n = 5): c_OCRS <= 8/13 < 5/8 = c_fixed;
    - Theorem T7 (Bipartite Matching K_{2,3}-e, n = 5): c_OCRS <= 1/2 < 22/43;
    - Theorem T10(2) (Model-B Rank-1 U_{1,n}): exact binomial-mode monotonicity and
      symmetrized stopping-time upper bound <= (1 - 1/n)^{n-1}.
-/

import ObliviousOCRS.RatCore

namespace ObliviousOCRS

open Q

/-! ### Theorem T5 (KS4, n = 4) Exact Algebraic Elimination -/

/-- **Theorem T5 (OCRS upper bound)**:
    From the two suffix constraints `16c + 3p11 ≤ 12` and `23c - 6p11 ≤ 15`
    after shared prefix `(2, 1)`, eliminating `p11` yields `c ≤ 39/55`. -/
theorem ks4_ocrs_upper_bound (c p11 : Q)
    (h03 : (Q.ofInt 16 *q c +q Q.ofInt 3 *q p11) ≤q Q.ofInt 12)
    (h30 : (Q.ofInt 23 *q c -q Q.ofInt 6 *q p11) ≤q Q.ofInt 15) :
    c ≤q Q.mkQ 39 55 (by omega) := by
  simp only [Q.le, Q.add, Q.sub, Q.mul, Q.ofInt, Q.mkQ] at h03 h30 ⊢
  have h55 : 55 * (c.num * p11.den) ≤ 39 * (c.den * p11.den) := by grind
  have hmul : (c.num * 55) * p11.den ≤ (39 * c.den) * p11.den := by grind
  exact Int.le_of_mul_le_mul_right hmul p11.den_pos

/-- **Theorem T5 (Fixed-order upper bound on `(2, 1, 3, 0)`)**:
    From `23c - 6p11 ≤ 15` and `c + p11 ≤ 1`, eliminating `p11` yields `c ≤ 21/29`. -/
theorem ks4_fixed_order_upper_bound (c p11 : Q)
    (h30 : (Q.ofInt 23 *q c -q Q.ofInt 6 *q p11) ≤q Q.ofInt 15)
    (h3  : (c +q p11) ≤q Q.one) :
    c ≤q Q.mkQ 21 29 (by omega) := by
  simp only [Q.le, Q.add, Q.sub, Q.mul, Q.one, Q.ofInt, Q.mkQ] at h30 h3 ⊢
  have h29 : 29 * (c.num * p11.den) ≤ 21 * (c.den * p11.den) := by grind
  have hmul : (c.num * 29) * p11.den ≤ (21 * c.den) * p11.den := by grind
  exact Int.le_of_mul_le_mul_right hmul p11.den_pos

theorem ks4_strict_separation : Q.mkQ 39 55 (by omega) <q Q.mkQ 21 29 (by omega) := by
  simp only [Q.lt, Q.mkQ]; omega

/-! ### Theorem T6 (Matroid TP5, n = 5) Exact Algebraic Elimination -/

/-- **Theorem T6 (True single-permutation fixed-order upper bound on `(0, 3, 4, 1, 2)`)**:
    On the single fixed permutation `(0, 3, 4, 1, 2)` (no second suffix or shared-prefix
    assumption), expanding the residual rank-1 suffix inequality
    `(1/5) r1 + r2 ≤ (1/5) q3 + q0 + q4 + (6/5) q_empty` cancels `p03` and `p34`
    identically and yields `(1/5) r1 + r2 + (1/10) r0 + (1/2) r3 + (3/25) r4 + (4/5) p04 ≤ 6/5`.
    Combining with `0 ≤ p04` and `c ≤ r_i` proves `48/25 * c ≤ 6/5`, i.e., `c ≤ 5/8`. -/
theorem tp5_fixed_order_upper_bound (c r0 r1 r2 r3 r4 p04 : Q)
    (hr0 : c ≤q r0) (hr1 : c ≤q r1) (hr2 : c ≤q r2) (hr3 : c ≤q r3) (hr4 : c ≤q r4)
    (hp04_nn : Q.zero ≤q p04)
    (hsingle :
      ((Q.mkQ 1 5 (by omega) *q r1 +q r2) +q
       (Q.mkQ 1 10 (by omega) *q r0 +q Q.mkQ 1 2 (by omega) *q r3) +q
       (Q.mkQ 3 25 (by omega) *q r4 +q Q.mkQ 4 5 (by omega) *q p04))
      ≤q Q.mkQ 6 5 (by omega)) :
    c ≤q Q.mkQ 5 8 (by omega) := by
  have q15_nn  : Q.zero ≤q Q.mkQ 1 5 (by omega)  := by simp only [Q.le, Q.zero, Q.ofInt, Q.mkQ]; omega
  have q110_nn : Q.zero ≤q Q.mkQ 1 10 (by omega) := by simp only [Q.le, Q.zero, Q.ofInt, Q.mkQ]; omega
  have q12_nn  : Q.zero ≤q Q.mkQ 1 2 (by omega)  := by simp only [Q.le, Q.zero, Q.ofInt, Q.mkQ]; omega
  have q325_nn : Q.zero ≤q Q.mkQ 3 25 (by omega) := by simp only [Q.le, Q.zero, Q.ofInt, Q.mkQ]; omega
  have q45_nn  : Q.zero ≤q Q.mkQ 4 5 (by omega)  := by simp only [Q.le, Q.zero, Q.ofInt, Q.mkQ]; omega
  have h_sub :
      ((Q.mkQ 1 5 (by omega) *q c +q c) +q
       (Q.mkQ 1 10 (by omega) *q c +q Q.mkQ 1 2 (by omega) *q c) +q
       (Q.mkQ 3 25 (by omega) *q c +q Q.mkQ 4 5 (by omega) *q Q.zero))
      ≤q Q.mkQ 6 5 (by omega) :=
    le_trans
      (add_le_add
        (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left q15_nn hr1) hr2)
          (add_le_add (mul_le_mul_of_nonneg_left q110_nn hr0) (mul_le_mul_of_nonneg_left q12_nn hr3)))
        (add_le_add (mul_le_mul_of_nonneg_left q325_nn hr4) (mul_le_mul_of_nonneg_left q45_nn hp04_nn)))
      hsingle
  have hcollapse : (Q.mkQ 48 25 (by omega) *q c) ≤q Q.mkQ 6 5 (by omega) := by
    apply le_of_eqv_left _ h_sub
    simp only [Q.eqv, Q.add, Q.mul, Q.zero, Q.ofInt, Q.mkQ]
    grind
  simp only [Q.le, Q.mul, Q.mkQ] at hcollapse ⊢
  omega

/-- **Theorem T6 (OCRS upper bound `c ≤ 8/13`)**:
    Incorporating prefix online independence (`p03 ≤ (1/4) r0`,
    `q4 ≤ (3/5)(1 - (1/2) r0 - (1/2) r3 + p03)`, and `p04 + p34 ≥ (3/5) r4 - q4`)
    into the summed suffix inequality `(*)` yields `117/25 * c ≤ 72/25`, i.e., `c ≤ 8/13`. -/
theorem tp5_ocrs_upper_bound (c r0 r3 r4 r1a r2a r1b r2b p03 q4 p_pair : Q)
    (hr0 : c ≤q r0) (hr3 : c ≤q r3) (hr4 : c ≤q r4)
    (hr1a : c ≤q r1a) (hr2a : c ≤q r2a) (hr1b : c ≤q r1b) (hr2b : c ≤q r2b)
    (hp03 : p03 ≤q Q.mkQ 1 4 (by omega) *q r0)
    (hq4  : q4 ≤q (Q.mkQ 3 5 (by omega) -q Q.mkQ 3 10 (by omega) *q r0 -q Q.mkQ 3 10 (by omega) *q r3 +q Q.mkQ 3 5 (by omega) *q p03))
    (hpp  : (Q.mkQ 3 5 (by omega) *q r4 -q q4) ≤q p_pair)
    (hstar :
      ((Q.mkQ 1 5 (by omega) *q r1a +q r2a) +q
       (r1b +q Q.mkQ 1 5 (by omega) *q r2b) +q
       (Q.mkQ 3 5 (by omega) *q r0 +q Q.mkQ 3 5 (by omega) *q r3) +q
       (Q.mkQ 6 25 (by omega) *q r4 +q Q.mkQ 4 5 (by omega) *q p_pair))
      ≤q Q.mkQ 12 5 (by omega)) :
    c ≤q Q.mkQ 8 13 (by omega) := by
  have q15_nn : Q.zero ≤q Q.mkQ 1 5 (by omega) := by simp only [Q.le, Q.zero, Q.ofInt, Q.mkQ]; omega
  have q35_nn : Q.zero ≤q Q.mkQ 3 5 (by omega) := by simp only [Q.le, Q.zero, Q.ofInt, Q.mkQ]; omega
  have q45_nn : Q.zero ≤q Q.mkQ 4 5 (by omega) := by simp only [Q.le, Q.zero, Q.ofInt, Q.mkQ]; omega
  have q625_nn : Q.zero ≤q Q.mkQ 6 25 (by omega) := by simp only [Q.le, Q.zero, Q.ofInt, Q.mkQ]; omega
  have q320_nn : Q.zero ≤q Q.mkQ 3 20 (by omega) := by simp only [Q.le, Q.zero, Q.ofInt, Q.mkQ]; omega
  have q310_nn : Q.zero ≤q Q.mkQ 3 10 (by omega) := by simp only [Q.le, Q.zero, Q.ofInt, Q.mkQ]; omega
  -- Step 1: Eliminate `p03` from `hq4`
  have hq4_clean : q4 ≤q (Q.mkQ 3 5 (by omega) -q Q.mkQ 3 20 (by omega) *q r0 -q Q.mkQ 3 10 (by omega) *q r3) := by
    apply le_of_eqv_right (le_trans hq4 (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left q35_nn hp03)))
    simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.mkQ]
    grind
  -- Step 2: Lower-bound `p_pair` purely in terms of `c`
  have hq4_c : q4 ≤q (Q.mkQ 3 5 (by omega) -q Q.mkQ 9 20 (by omega) *q c) := by
    have hsub1 : (Q.mkQ 3 5 (by omega) -q Q.mkQ 3 20 (by omega) *q r0 -q Q.mkQ 3 10 (by omega) *q r3)
              ≤q (Q.mkQ 3 5 (by omega) -q Q.mkQ 3 20 (by omega) *q c -q Q.mkQ 3 10 (by omega) *q c) :=
      sub_le_sub (sub_le_sub (le_refl _) (mul_le_mul_of_nonneg_left q320_nn hr0))
                 (mul_le_mul_of_nonneg_left q310_nn hr3)
    apply le_of_eqv_right (le_trans hq4_clean hsub1)
    simp only [Q.eqv, Q.sub, Q.mul, Q.mkQ]
    grind
  have hpp_c : (Q.mkQ 21 20 (by omega) *q c -q Q.mkQ 3 5 (by omega)) ≤q p_pair := by
    apply le_of_eqv_left _ (le_trans (sub_le_sub (mul_le_mul_of_nonneg_left q35_nn hr4) hq4_c) hpp)
    simp only [Q.eqv, Q.sub, Q.mul, Q.mkQ]
    grind
  -- Step 3: Substitute into `hstar`, yielding `117/25 * c - 12/25 ≤ 12/5 => c ≤ 8/13`
  have h1 := le_trans
    (add_le_add
      (add_le_add
        (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left q15_nn hr1a) hr2a)
          (add_le_add hr1b (mul_le_mul_of_nonneg_left q15_nn hr2b)))
        (add_le_add (mul_le_mul_of_nonneg_left q35_nn hr0) (mul_le_mul_of_nonneg_left q35_nn hr3)))
      (add_le_add (mul_le_mul_of_nonneg_left q625_nn hr4) (mul_le_mul_of_nonneg_left q45_nn hpp_c)))
    hstar
  have h117 : (Q.mkQ 117 25 (by omega) *q c -q Q.mkQ 12 25 (by omega)) ≤q Q.mkQ 12 5 (by omega) := by
    apply le_of_eqv_left _ h1
    simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.mkQ]
    grind
  simp only [Q.le, Q.sub, Q.mul, Q.mkQ] at h117 ⊢
  omega

theorem tp5_strict_separation : Q.mkQ 8 13 (by omega) <q Q.mkQ 5 8 (by omega) := by
  simp only [Q.lt, Q.mkQ]; omega

/-! ### Theorem T7 (Bipartite Matching K_{2,3}-e, n = 5) Exact Algebraic Elimination -/

/-- **Theorem T7 (OCRS upper bound `c ≤ 1/2`)**:
    From the two suffix constraints after prefix `(3, 2, 4)` and the online independence
    bound `p24 ≤ (1/4) r2 - (1/2) p23`, `p23` cancels identically and yields `c ≤ 1/2`. -/
theorem k23m_ocrs_upper_bound (c r0a r1a r0b r1b r2 r3 r4 p23 p24 : Q)
    (hr0a : c ≤q r0a) (hr1a : c ≤q r1a) (hr0b : c ≤q r0b) (hr1b : c ≤q r1b)
    (hr2 : c ≤q r2) (hr3 : c ≤q r3) (hr4 : c ≤q r4)
    (hsuf1 : (Q.mkQ 1 4 (by omega) *q r0a +q r1a)
          ≤q (Q.one -q Q.mkQ 1 2 (by omega) *q r2 -q Q.mkQ 3 8 (by omega) *q r4 +q Q.mkQ 3 4 (by omega) *q p24))
    (hsuf2 : (r0b +q Q.mkQ 1 4 (by omega) *q r1b)
          ≤q (Q.one -q Q.mkQ 1 2 (by omega) *q r2 -q Q.mkQ 3 8 (by omega) *q r3 +q Q.mkQ 3 4 (by omega) *q p23))
    (hind  : p24 ≤q (Q.mkQ 1 4 (by omega) *q r2 -q Q.mkQ 1 2 (by omega) *q p23)) :
    c ≤q Q.mkQ 1 2 (by omega) := by
  have q14_nn : Q.zero ≤q Q.mkQ 1 4 (by omega) := by simp only [Q.le, Q.zero, Q.ofInt, Q.mkQ]; omega
  have q34_nn : Q.zero ≤q Q.mkQ 3 4 (by omega) := by simp only [Q.le, Q.zero, Q.ofInt, Q.mkQ]; omega
  have q38_nn : Q.zero ≤q Q.mkQ 3 8 (by omega) := by simp only [Q.le, Q.zero, Q.ofInt, Q.mkQ]; omega
  have h1a : (Q.mkQ 5 4 (by omega) *q c)
          ≤q (Q.one -q Q.mkQ 5 16 (by omega) *q r2 -q Q.mkQ 3 8 (by omega) *q c -q Q.mkQ 3 8 (by omega) *q p23) := by
    have hL : (Q.mkQ 5 4 (by omega) *q c) ≤q (Q.mkQ 1 4 (by omega) *q r0a +q r1a) := by
      apply le_of_eqv_left _ (add_le_add (mul_le_mul_of_nonneg_left q14_nn hr0a) hr1a)
      simp only [Q.eqv, Q.add, Q.mul, Q.mkQ]; grind
    have hR := add_le_add
      (sub_le_sub (le_refl (Q.one -q Q.mkQ 1 2 (by omega) *q r2)) (mul_le_mul_of_nonneg_left q38_nn hr4))
      (mul_le_mul_of_nonneg_left q34_nn hind)
    apply le_of_eqv_right (le_trans hL (le_trans hsuf1 hR))
    simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.one, Q.ofInt, Q.mkQ]; grind
  have h2a : (Q.mkQ 5 4 (by omega) *q c)
          ≤q (Q.one -q Q.mkQ 1 2 (by omega) *q r2 -q Q.mkQ 3 8 (by omega) *q c +q Q.mkQ 3 4 (by omega) *q p23) := by
    have hL : (Q.mkQ 5 4 (by omega) *q c) ≤q (r0b +q Q.mkQ 1 4 (by omega) *q r1b) := by
      apply le_of_eqv_left _ (add_le_add hr0b (mul_le_mul_of_nonneg_left q14_nn hr1b))
      simp only [Q.eqv, Q.add, Q.mul, Q.mkQ]; grind
    have hR := add_le_add
      (sub_le_sub (le_refl (Q.one -q Q.mkQ 1 2 (by omega) *q r2)) (mul_le_mul_of_nonneg_left q38_nn hr3))
      (le_refl (Q.mkQ 3 4 (by omega) *q p23))
    exact le_trans hL (le_trans hsuf2 hR)
  -- Take `2 * h1a + h2a` (exact elimination of `p23`): `(15/4) c <= 3 - (9/8) r2 - (9/8) c <= 3 - (9/4) c` => `6 c <= 3`!
  have h2_nn : Q.zero ≤q Q.ofInt 2 := by simp only [Q.le, Q.zero, Q.ofInt]; omega
  have hsum := add_le_add (mul_le_mul_of_nonneg_left h2_nn h1a) h2a
  have hcomb : (Q.mkQ 15 4 (by omega) *q c)
            ≤q (Q.ofInt 3 -q Q.mkQ 9 8 (by omega) *q r2 -q Q.mkQ 9 8 (by omega) *q c) := by
    have hL_eq : (Q.mkQ 15 4 (by omega) *q c) ≈q (Q.ofInt 2 *q (Q.mkQ 5 4 (by omega) *q c) +q (Q.mkQ 5 4 (by omega) *q c)) := by
      simp only [Q.eqv, Q.add, Q.mul, Q.ofInt, Q.mkQ]; grind
    have hR_eq :
        (Q.ofInt 2 *q (Q.one -q Q.mkQ 5 16 (by omega) *q r2 -q Q.mkQ 3 8 (by omega) *q c -q Q.mkQ 3 8 (by omega) *q p23)
         +q (Q.one -q Q.mkQ 1 2 (by omega) *q r2 -q Q.mkQ 3 8 (by omega) *q c +q Q.mkQ 3 4 (by omega) *q p23))
        ≈q (Q.ofInt 3 -q Q.mkQ 9 8 (by omega) *q r2 -q Q.mkQ 9 8 (by omega) *q c) := by
      simp only [Q.eqv, Q.add, Q.sub, Q.mul, Q.one, Q.ofInt, Q.mkQ]; grind
    exact le_of_eqv_left hL_eq (le_of_eqv_right hsum hR_eq)
  have q98_nn : Q.zero ≤q Q.mkQ 9 8 (by omega) := by simp only [Q.le, Q.zero, Q.ofInt, Q.mkQ]; omega
  have hfin : (Q.mkQ 15 4 (by omega) *q c) ≤q (Q.ofInt 3 -q Q.mkQ 9 4 (by omega) *q c) := by
    have hsub := sub_le_sub (sub_le_sub (le_refl (Q.ofInt 3)) (mul_le_mul_of_nonneg_left q98_nn hr2)) (le_refl (Q.mkQ 9 8 (by omega) *q c))
    apply le_of_eqv_right (le_trans hcomb hsub)
    simp only [Q.eqv, Q.sub, Q.mul, Q.ofInt, Q.mkQ]; grind
  simp only [Q.le, Q.sub, Q.mul, Q.ofInt, Q.mkQ] at hfin ⊢
  have hmul : (c.num * 2) * c.den ≤ (1 * c.den) * c.den := by grind
  exact Int.le_of_mul_le_mul_right hmul c.den_pos

theorem k23m_strict_separation : Q.mkQ 1 2 (by omega) <q Q.mkQ 22 43 (by omega) := by
  simp only [Q.lt, Q.mkQ]; omega

/-! ### Theorem T10(2) (Model-B Rank-1 Binomial Mode Monotonicity) -/

/-- Exact binomial coefficient `n.choose k` defined recursively (zero Mathlib). -/
def binom : Nat → Nat → Nat
  | _, 0         => 1
  | 0, _ + 1     => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_eq_zero_of_lt {n r : Nat} (h : n < r) : binom n r = 0 := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => omega
    | succ _ => rfl
  | succ n' ih =>
    cases r with
    | zero => omega
    | succ r' =>
      unfold binom
      rw [ih (by omega), ih (by omega)]

theorem binom_diag (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    unfold binom
    rw [ih, binom_eq_zero_of_lt (by omega)]

/-- Fundamental absorption identity: `(k + 1) * binom m (k + 1) = (m - k) * binom m k` for `k < m`. -/
theorem binom_succ_mul (m k : Nat) (hk : k < m) :
    (k + 1) * binom m (k + 1) = (m - k) * binom m k := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.one_mul, Nat.sub_zero, binom_zero_right, Nat.mul_one]
      clear ih hk
      induction m with
      | zero => rfl
      | succ m' ihm =>
        unfold binom
        rw [binom_zero_right, ihm]
        omega
    | succ k' =>
      unfold binom
      rw [Nat.mul_add]
      have h1 : (k' + 1) * binom m (k' + 1) = (m - k') * binom m k' := ih k' (by omega)
      by_cases hlt : k' + 1 < m
      · have h2 : (k' + 2) * binom m (k' + 2) = (m - (k' + 1)) * binom m (k' + 1) := ih (k' + 1) hlt
        have hstep : (k' + 2) * binom m (k' + 1) = (k' + 1) * binom m (k' + 1) + binom m (k' + 1) := by
          rw [show k' + 2 = (k' + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
        rw [hstep, h1, h2]
        have hsub1 : m + 1 - (k' + 1) = m - k' := by omega
        have hsub2 : 1 + (m - (k' + 1)) = m - k' := by omega
        have hmerge : binom m (k' + 1) + (m - (k' + 1)) * binom m (k' + 1) = (m - k') * binom m (k' + 1) := by
          calc binom m (k' + 1) + (m - (k' + 1)) * binom m (k' + 1)
              = (1 + (m - (k' + 1))) * binom m (k' + 1) := by rw [Nat.add_mul, Nat.one_mul]
            _ = (m - k') * binom m (k' + 1) := by rw [hsub2]
        rw [hsub1, Nat.mul_add, Nat.add_assoc, hmerge]
      · have heq : m = k' + 1 := by omega
        subst heq
        rw [binom_eq_zero_of_lt (n := k' + 1) (r := k' + 2) (by omega),
            Nat.mul_zero, Nat.add_zero, binom_diag (k' + 1)]
        have hk1 : binom (k' + 1) k' = k' + 1 := by
          rw [binom_diag (k' + 1), Nat.mul_one] at h1
          have hsub : k' + 1 - k' = 1 := by omega
          rw [hsub, Nat.one_mul] at h1
          exact h1.symm
        rw [hk1]
        have hsub : k' + 1 + 1 - (k' + 1) = 1 := by omega
        rw [hsub, Nat.one_mul]
        omega

/-- **Theorem T10(2) (Exact Binomial-Mode Monotonicity Step)**:
    For every `n ≥ 2` and `k` with `k + 1 ≤ n - 1`,
    `binom (n - 1) (k + 1) * (n - 1)^(n - 1 - (k + 1)) ≤ binom (n - 1) k * (n - 1)^(n - 1 - k)`. -/
theorem binom_mode_step (n k : Nat) (hn : 2 ≤ n) (hk : k + 1 ≤ n - 1) :
    binom (n - 1) (k + 1) * (n - 1) ^ (n - 1 - (k + 1))
    ≤ binom (n - 1) k * (n - 1) ^ (n - 1 - k) := by
  have hpow : (n - 1) ^ (n - 1 - k) = (n - 1) * (n - 1) ^ (n - 1 - (k + 1)) := by
    have heq : n - 1 - k = (n - 1 - (k + 1)) + 1 := by omega
    rw [heq, Nat.pow_succ, Nat.mul_comm]
  rw [hpow, ← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  have habs : (k + 1) * binom (n - 1) (k + 1) = ((n - 1) - k) * binom (n - 1) k :=
    binom_succ_mul (n - 1) k (by omega)
  have hle1 : ((n - 1) - k) * binom (n - 1) k ≤ (k + 1) * (binom (n - 1) k * (n - 1)) := by
    have hcoeff : (n - 1) - k ≤ (k + 1) * (n - 1) := by
      have : 1 * (n - 1) ≤ (k + 1) * (n - 1) := Nat.mul_le_mul_right (n - 1) (by omega)
      omega
    calc ((n - 1) - k) * binom (n - 1) k
        ≤ ((k + 1) * (n - 1)) * binom (n - 1) k := Nat.mul_le_mul_right _ hcoeff
      _ = (k + 1) * (binom (n - 1) k * (n - 1)) := by
            rw [Nat.mul_assoc, Nat.mul_comm (n - 1) (binom (n - 1) k)]
  have hle2 : (k + 1) * binom (n - 1) (k + 1) ≤ (k + 1) * (binom (n - 1) k * (n - 1)) := by
    rw [habs]; exact hle1
  exact Nat.le_of_mul_le_mul_left hle2 (by omega)

/-- **Theorem T10(2) (Global Mode Maximum)**:
    For every `n ≥ 2` and every `0 ≤ k ≤ n - 1`,
    `binom (n - 1) k * (n - 1)^(n - 1 - k) ≤ (n - 1)^(n - 1)`. -/
theorem binom_mode_le_zero (n k : Nat) (hn : 2 ≤ n) (hk : k ≤ n - 1) :
    binom (n - 1) k * (n - 1) ^ (n - 1 - k) ≤ (n - 1) ^ (n - 1) := by
  induction k with
  | zero =>
    rw [binom_zero_right, Nat.one_mul, Nat.sub_zero]
    exact Nat.le_refl _
  | succ k' ih =>
    exact Nat.le_trans (binom_mode_step n k' hn hk) (ih (by omega))

/-- Exact rational binomial probability `Pr[Bin(n - 1, 1/n) = k]`. -/
def binomProbQ (n k : Nat) (hn : 2 ≤ n) : Q :=
  Q.mkQ (binom (n - 1) k * (n - 1) ^ (n - 1 - k) : Nat) (n ^ (n - 1))
    (Nat.pow_pos (by omega))

/-- **Theorem T10(2) (Symmetrized Stopping-Time Upper Bound)**:
    For every `n ≥ 2` and any nonnegative stopping probabilities `q : Fin n → Q` with
    `∑_k q_k ≤ 1`, `∑_k q_k * Pr[Bin(n - 1, 1/n) = k] ≤ (1 - 1/n)^{n - 1}`. -/
theorem modelb_rank1_sym_upper_bound (n : Nat) (hn : 2 ≤ n) (q : Fin n → Q)
    (hq_nn : ∀ k : Fin n, Q.zero ≤q q k)
    (hq_sum : sumFin q ≤q Q.one) :
    sumFin (fun k : Fin n => q k *q binomProbQ n k.val hn) ≤q binomProbQ n 0 hn := by
  have hmode : ∀ k : Fin n, binomProbQ n k.val hn ≤q binomProbQ n 0 hn := by
    intro k
    simp only [binomProbQ, Q.le, Q.mkQ]
    have hle := binom_mode_le_zero n k.val hn (by omega)
    rw [binom_zero_right, Nat.one_mul, Nat.sub_zero]
    exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hle) (by omega)
  have hterm : ∀ k : Fin n, (q k *q binomProbQ n k.val hn) ≤q (q k *q binomProbQ n 0 hn) :=
    fun k => mul_le_mul_of_nonneg_left (hq_nn k) (hmode k)
  have hp0_nn : Q.zero ≤q binomProbQ n 0 hn := by
    rw [nonneg_iff]; simp only [binomProbQ, Q.mkQ]; omega
  exact le_trans (sumFin_le_sumFin hterm)
    (le_trans (le_of_eqv (eqv_symm (sumFin_mul_right_eqv q (binomProbQ n 0 hn))))
      (le_trans (mul_le_mul_of_nonneg_right hp0_nn hq_sum)
                (le_of_eqv (one_mul_eqv (binomProbQ n 0 hn)))))

end ObliviousOCRS
