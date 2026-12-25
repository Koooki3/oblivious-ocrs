/-
  ObliviousOCRS.RatCore
  Self-contained exact rational arithmetic (zero Mathlib dependencies) for
  machine-checked proofs in Oblivious-Order OCRS vs. Ex-Ante Prophet Inequalities.
-/

namespace ObliviousOCRS

/-- Exact rational numbers represented as `(num, den)` with strictly positive denominator `den > 0`. -/
structure Q where
  num : Int
  den : Int
  den_pos : 0 < den

namespace Q

def ofInt (n : Int) : Q := ⟨n, 1, by omega⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, by omega⟩
def mkQ (n : Int) (d : Nat) (hd : 0 < d) : Q := ⟨n, (d : Int), by omega⟩

def zero : Q := ofInt 0
def one  : Q := ofInt 1

def add (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def neg (a : Q) : Q :=
  ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : Q) : Q :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def eqv (a b : Q) : Prop := a.num * b.den = b.num * a.den
def le  (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den
def lt  (a b : Q) : Prop := a.num * b.den < b.num * a.den

infixl:65 " +q " => Q.add
infixl:65 " -q " => Q.sub
infixl:70 " *q " => Q.mul
infix:50 " ≈q " => Q.eqv
infix:50 " ≤q " => Q.le
infix:50 " <q " => Q.lt

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← heq]
    exact hmul

theorem den_nonneg (a : Q) : 0 ≤ a.den := Int.le_of_lt a.den_pos

theorem nonneg_iff (a : Q) : (Q.zero ≤q a) ↔ 0 ≤ a.num := by
  simp only [Q.le, Q.zero, Q.ofInt]
  omega

theorem pos_iff (a : Q) : (Q.zero <q a) ↔ 0 < a.num := by
  simp only [Q.lt, Q.zero, Q.ofInt]
  omega

theorem eqv_refl (a : Q) : a ≈q a := rfl
theorem eqv_symm {a b : Q} (h : a ≈q b) : b ≈q a := h.symm

theorem eqv_trans {a b c : Q} (h1 : a ≈q b) (h2 : b ≈q c) : a ≈q c := by
  simp only [Q.eqv] at *
  have hb : b.den ≠ 0 := Int.ne_of_gt b.den_pos
  have h : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := Int.mul_right_comm _ _ _
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := Int.mul_right_comm _ _ _
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := Int.mul_right_comm _ _ _
  exact Int.eq_of_mul_eq_mul_right hb h

theorem le_refl (a : Q) : a ≤q a := Int.le_refl _
theorem le_of_eqv {a b : Q} (h : a ≈q b) : a ≤q b := Int.le_of_eq h
theorem le_of_lt {a b : Q} (h : a <q b) : a ≤q b := Int.le_of_lt h
theorem eqv_of_le_of_le {a b : Q} (h1 : a ≤q b) (h2 : b ≤q a) : a ≈q b := Int.le_antisymm h1 h2

theorem le_trans {a b c : Q} (h1 : a ≤q b) (h2 : b ≤q c) : a ≤q c := by
  simp only [Q.le] at *
  have hmul1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (den_nonneg c)
  have hmul2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
    Int.mul_le_mul_of_nonneg_right h2 (den_nonneg a)
  have hchain : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := Int.mul_right_comm _ _ _
      _ ≤ (b.num * a.den) * c.den := hmul1
      _ = (b.num * c.den) * a.den := Int.mul_right_comm _ _ _
      _ ≤ (c.num * b.den) * a.den := hmul2
      _ = (c.num * a.den) * b.den := Int.mul_right_comm _ _ _
  exact Int.le_of_mul_le_mul_right hchain b.den_pos

theorem le_of_eqv_left {a b c : Q} (h1 : a ≈q b) (h2 : b ≤q c) : a ≤q c :=
  le_trans (le_of_eqv h1) h2

theorem le_of_eqv_right {a b c : Q} (h1 : a ≤q b) (h2 : b ≈q c) : a ≤q c :=
  le_trans h1 (le_of_eqv h2)

theorem add_comm_eqv (a b : Q) : (a +q b) ≈q (b +q a) := by
  simp only [Q.eqv, Q.add]
  grind

theorem add_zero_eqv (a : Q) : (a +q Q.zero) ≈q a := by
  simp only [Q.eqv, Q.add, Q.zero, Q.ofInt]
  grind

theorem zero_add_eqv (a : Q) : (Q.zero +q a) ≈q a := by
  simp only [Q.eqv, Q.add, Q.zero, Q.ofInt]
  grind

theorem mul_one_eqv (a : Q) : (a *q Q.one) ≈q a := by
  simp only [Q.eqv, Q.mul, Q.one, Q.ofInt]
  grind

theorem one_mul_eqv (a : Q) : (Q.one *q a) ≈q a := by
  simp only [Q.eqv, Q.mul, Q.one, Q.ofInt]
  grind

theorem mul_zero_eqv (a : Q) : (a *q Q.zero) ≈q Q.zero := by
  simp only [Q.eqv, Q.mul, Q.zero, Q.ofInt]
  grind

theorem zero_mul_eqv (a : Q) : (Q.zero *q a) ≈q Q.zero := by
  simp only [Q.eqv, Q.mul, Q.zero, Q.ofInt]
  grind

theorem mul_comm_eqv (a b : Q) : (a *q b) ≈q (b *q a) := by
  simp only [Q.eqv, Q.mul]
  grind

theorem mul_assoc_eqv (a b c : Q) : ((a *q b) *q c) ≈q (a *q (b *q c)) := by
  simp only [Q.eqv, Q.mul]
  grind

theorem add_assoc_eqv (a b c : Q) : ((a +q b) +q c) ≈q (a +q (b +q c)) := by
  simp only [Q.eqv, Q.add]
  grind

theorem mul_add_eqv (a b c : Q) : (a *q (b +q c)) ≈q ((a *q b) +q (a *q c)) := by
  simp only [Q.eqv, Q.mul, Q.add]
  grind

theorem add_mul_eqv (a b c : Q) : ((a +q b) *q c) ≈q ((a *q c) +q (b *q c)) := by
  simp only [Q.eqv, Q.mul, Q.add]
  grind

theorem sub_eqv_add_neg (a b : Q) : (a -q b) ≈q (a +q Q.neg b) := by
  simp only [Q.eqv, Q.sub, Q.add, Q.neg]
  grind

theorem add_le_add {a b c d : Q} (h1 : a ≤q b) (h2 : c ≤q d) : (a +q c) ≤q (b +q d) := by
  simp only [Q.le, Q.add] at *
  have p1 : (a.num * b.den) * (c.den * d.den) ≤ (b.num * a.den) * (c.den * d.den) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (den_nonneg c) (den_nonneg d))
  have p2 : (c.num * d.den) * (a.den * b.den) ≤ (d.num * c.den) * (a.den * b.den) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg (den_nonneg a) (den_nonneg b))
  have e1 : a.num * c.den * (b.den * d.den) = (a.num * b.den) * (c.den * d.den) := by grind
  have e2 : b.num * d.den * (a.den * c.den) = (b.num * a.den) * (c.den * d.den) := by grind
  have e3 : c.num * a.den * (b.den * d.den) = (c.num * d.den) * (a.den * b.den) := by grind
  have e4 : d.num * b.den * (a.den * c.den) = (d.num * c.den) * (a.den * b.den) := by grind
  have eL : (a.num * c.den + c.num * a.den) * (b.den * d.den)
          = a.num * c.den * (b.den * d.den) + c.num * a.den * (b.den * d.den) := by grind
  have eR : (b.num * d.den + d.num * b.den) * (a.den * c.den)
          = b.num * d.den * (a.den * c.den) + d.num * b.den * (a.den * c.den) := by grind
  rw [eL, eR, e1, e2, e3, e4]
  exact Int.add_le_add p1 p2

theorem sub_le_sub {a b c d : Q} (h1 : a ≤q b) (h2 : d ≤q c) : (a -q c) ≤q (b -q d) := by
  have hneg : Q.neg c ≤q Q.neg d := by
    simp only [Q.le, Q.neg] at *
    have : (-c.num) * d.den = -(c.num * d.den) := Int.neg_mul _ _
    have : (-d.num) * c.den = -(d.num * c.den) := Int.neg_mul _ _
    omega
  exact le_trans (le_of_eqv (sub_eqv_add_neg a c))
    (le_trans (add_le_add h1 hneg) (le_of_eqv (eqv_symm (sub_eqv_add_neg b d))))

theorem add_eqv_add {a b c d : Q} (h1 : a ≈q b) (h2 : c ≈q d) : (a +q c) ≈q (b +q d) :=
  eqv_of_le_of_le (add_le_add (le_of_eqv h1) (le_of_eqv h2))
                  (add_le_add (le_of_eqv (eqv_symm h1)) (le_of_eqv (eqv_symm h2)))

theorem mul_le_mul_of_nonneg_left {a b c : Q} (hc : Q.zero ≤q c) (hab : a ≤q b) :
    (c *q a) ≤q (c *q b) := by
  have hcn : 0 ≤ c.num := (nonneg_iff c).mp hc
  simp only [Q.le, Q.mul] at *
  have h := Int.mul_le_mul_of_nonneg_left hab (Int.mul_nonneg hcn (den_nonneg c))
  have e1 : c.num * a.num * (c.den * b.den) = c.num * c.den * (a.num * b.den) := by grind
  have e2 : c.num * b.num * (c.den * a.den) = c.num * c.den * (b.num * a.den) := by grind
  rw [e1, e2]
  exact h

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hc : Q.zero ≤q c) (hab : a ≤q b) :
    (a *q c) ≤q (b *q c) :=
  le_trans (le_of_eqv (mul_comm_eqv a c))
    (le_trans (mul_le_mul_of_nonneg_left hc hab) (le_of_eqv (mul_comm_eqv c b)))

theorem mul_nonneg {a b : Q} (ha : Q.zero ≤q a) (hb : Q.zero ≤q b) : Q.zero ≤q (a *q b) := by
  rw [nonneg_iff] at *
  exact Int.mul_nonneg ha hb

theorem add_nonneg {a b : Q} (ha : Q.zero ≤q a) (hb : Q.zero ≤q b) : Q.zero ≤q (a +q b) :=
  le_trans (le_of_eqv (eqv_symm (add_zero_eqv Q.zero))) (add_le_add ha hb)

theorem sq_nonneg (a : Q) : Q.zero ≤q (a *q a) := by
  rw [nonneg_iff]
  simp only [Q.mul]
  exact int_sq_nonneg a.num

theorem eqv_mul_right {a b : Q} (h : a ≈q b) (c : Q) : (a *q c) ≈q (b *q c) := by
  simp only [Q.eqv, Q.mul] at *
  have e1 : a.num * c.num * (b.den * c.den) = (a.num * b.den) * (c.num * c.den) := by grind
  have e2 : b.num * c.num * (a.den * c.den) = (b.num * a.den) * (c.num * c.den) := by grind
  rw [e1, e2, h]

theorem eqv_mul_left {a b : Q} (c : Q) (h : a ≈q b) : (c *q a) ≈q (c *q b) :=
  eqv_trans (mul_comm_eqv c a) (eqv_trans (eqv_mul_right h c) (mul_comm_eqv b c))

/-- Exact sum over `Fin n`. -/
def sumFin : {n : Nat} → (Fin n → Q) → Q
  | 0, _     => Q.zero
  | _ + 1, f => sumFin (fun i => f i.castSucc) +q f (Fin.last _)

/-- Exact product over a list of rationals. -/
def prodList : List Q → Q
  | []      => Q.one
  | x :: xs => x *q prodList xs

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i ≤q g i) :
    sumFin f ≤q sumFin g := by
  induction n with
  | zero => exact le_refl Q.zero
  | succ k ih =>
    simp only [sumFin]
    exact add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem sumFin_eqv_sumFin {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i ≈q g i) :
    sumFin f ≈q sumFin g :=
  eqv_of_le_of_le (sumFin_le_sumFin (fun i => le_of_eqv (h i)))
                  (sumFin_le_sumFin (fun i => le_of_eqv (eqv_symm (h i))))

theorem sumFin_nonneg {n : Nat} {f : Fin n → Q} (h : ∀ i, Q.zero ≤q f i) :
    Q.zero ≤q sumFin f := by
  induction n with
  | zero => exact le_refl Q.zero
  | succ k ih =>
    simp only [sumFin]
    exact add_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem sumFin_add_eqv {n : Nat} (f g : Fin n → Q) :
    sumFin (fun i => f i +q g i) ≈q (sumFin f +q sumFin g) := by
  induction n with
  | zero =>
    simp only [sumFin]
    exact eqv_symm (add_zero_eqv Q.zero)
  | succ k ih =>
    simp only [sumFin]
    let A := sumFin (fun i : Fin k => f i.castSucc)
    let B := sumFin (fun i : Fin k => g i.castSucc)
    let C := f (Fin.last k)
    let D := g (Fin.last k)
    have h1 : (sumFin (fun i : Fin k => f i.castSucc +q g i.castSucc) +q (C +q D))
           ≈q ((A +q B) +q (C +q D)) :=
      add_eqv_add (ih (fun i => f i.castSucc) (fun i => g i.castSucc)) (eqv_refl (C +q D))
    apply eqv_trans h1
    apply eqv_trans (add_assoc_eqv A B (C +q D))
    apply eqv_trans (add_eqv_add (eqv_refl A) (eqv_symm (add_assoc_eqv B C D)))
    apply eqv_trans (add_eqv_add (eqv_refl A) (add_eqv_add (add_comm_eqv B C) (eqv_refl D)))
    apply eqv_trans (add_eqv_add (eqv_refl A) (add_assoc_eqv C B D))
    exact eqv_symm (add_assoc_eqv A C (B +q D))

theorem sumFin_mul_left_eqv {n : Nat} (c : Q) (f : Fin n → Q) :
    (c *q sumFin f) ≈q sumFin (fun i => c *q f i) := by
  induction n with
  | zero =>
    simp only [sumFin]
    exact mul_zero_eqv c
  | succ k ih =>
    simp only [sumFin]
    exact eqv_trans (mul_add_eqv c _ _)
      (add_eqv_add (ih (fun i => f i.castSucc)) (eqv_refl _))

theorem sumFin_mul_right_eqv {n : Nat} (f : Fin n → Q) (c : Q) :
    (sumFin f *q c) ≈q sumFin (fun i => f i *q c) := by
  induction n with
  | zero =>
    simp only [sumFin]
    exact zero_mul_eqv c
  | succ k ih =>
    simp only [sumFin]
    exact eqv_trans (add_mul_eqv _ _ c)
      (add_eqv_add (ih (fun i => f i.castSucc)) (eqv_refl _))

theorem sumFin_const_eqv {n : Nat} (c : Q) :
    sumFin (fun _ : Fin n => c) ≈q (Q.ofNat n *q c) := by
  induction n with
  | zero =>
    simp only [sumFin]
    exact eqv_symm (zero_mul_eqv c)
  | succ k ih =>
    simp only [sumFin]
    apply eqv_trans (add_eqv_add ih (eqv_symm (one_mul_eqv c)))
    apply eqv_trans (eqv_symm (add_mul_eqv (Q.ofNat k) Q.one c))
    apply eqv_mul_right _ c
    simp only [Q.eqv, Q.add, Q.ofNat, Q.one, Q.ofInt]
    omega

theorem sumFin_swap_eqv {m n : Nat} (f : Fin m → Fin n → Q) :
    sumFin (fun i => sumFin (fun j => f i j)) ≈q sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    have hL : sumFin (fun i : Fin 0 => sumFin (fun j => f i j)) = Q.zero := rfl
    have hR : sumFin (fun j : Fin n => sumFin (fun i : Fin 0 => f i j))
           = sumFin (fun _ : Fin n => Q.zero) := rfl
    rw [hL, hR]
    exact eqv_symm (eqv_trans (sumFin_const_eqv Q.zero) (mul_zero_eqv _))
  | succ k ih =>
    have hL : sumFin (fun i : Fin (k + 1) => sumFin (fun j => f i j))
           = sumFin (fun i : Fin k => sumFin (fun j => f i.castSucc j)) +q sumFin (fun j => f (Fin.last k) j) := rfl
    have hR : sumFin (fun j : Fin n => sumFin (fun i : Fin (k + 1) => f i j))
           = sumFin (fun j : Fin n => sumFin (fun i : Fin k => f i.castSucc j) +q f (Fin.last k) j) := rfl
    rw [hL, hR]
    apply eqv_trans (add_eqv_add (ih (fun i j => f i.castSucc j)) (eqv_refl _))
    exact eqv_symm (sumFin_add_eqv (fun j => sumFin (fun i : Fin k => f i.castSucc j))
                                   (fun j => f (Fin.last k) j))

theorem le_sumFin_of_nonneg {n : Nat} {f : Fin n → Q} (hnn : ∀ i, Q.zero ≤q f i) (j : Fin n) :
    f j ≤q sumFin f := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [sumFin]
    cases j using Fin.lastCases with
    | last =>
      have h0 : Q.zero ≤q sumFin (fun i : Fin k => f i.castSucc) :=
        sumFin_nonneg (fun i => hnn i.castSucc)
      exact le_trans (le_of_eqv (eqv_symm (zero_add_eqv (f (Fin.last k)))))
                     (add_le_add h0 (le_refl _))
    | cast i =>
      have h1 : f i.castSucc ≤q sumFin (fun t : Fin k => f t.castSucc) :=
        ih (fun t => hnn t.castSucc) i
      exact le_trans (le_of_eqv (eqv_symm (add_zero_eqv (f i.castSucc))))
                     (add_le_add h1 (hnn (Fin.last k)))

end Q

end ObliviousOCRS
