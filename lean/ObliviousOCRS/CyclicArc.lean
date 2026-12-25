/-
  ObliviousOCRS.CyclicArc
  Machine-checked formalization of Lemma `L-ARC-DOM` (Contiguous-Arc Dominance) and
  Theorem `T-CYCARC-ASYMPTOTIC` (T13) dual normalization & `g(L)` monotonicity.
-/

import ObliviousOCRS.RatCore

namespace ObliviousOCRS

open Q

/-! ### Part 1: Lemma `L-ARC-DOM` (Contiguous-Arc Intersection on `Z_m`) -/

/-- Membership in the contiguous cyclic arc starting at `start % m` of length `len` on `Z_m`. -/
def inArc (m start len x : Nat) : Prop :=
  (x + m - start % m) % m < len

/-- **Core Lemma (`L-ARC-DOM` Step 1)**:
    Let `m ≥ 3` and `2 * r ≤ m`. If two contiguous cyclic arcs `(s1, l1)` and `(s2, l2)`
    of lengths `l1 ≤ r`, `l2 ≤ r` intersect at some point `x0 < m`, then their intersection
    over `{0, ..., m - 1}` is a single contiguous cyclic arc `(s3, l3)` with `l3 ≤ r`. -/
theorem two_short_arcs_inter_is_arc (m r s1 l1 s2 l2 : Nat)
    (hm : 3 ≤ m) (hr : 2 * r ≤ m) (hl1 : l1 ≤ r) (hl2 : l2 ≤ r)
    (hinter : ∃ x0, x0 < m ∧ inArc m s1 l1 x0 ∧ inArc m s2 l2 x0) :
    ∃ s3 l3, 1 ≤ l3 ∧ l3 ≤ r ∧ (∀ x, x < m → ((inArc m s1 l1 x ∧ inArc m s2 l2 x) ↔ inArc m s3 l3 x)) := by
  let a1 := s1 % m
  let a2 := s2 % m
  have ha1 : a1 < m := Nat.mod_lt s1 (by omega)
  have ha2 : a2 < m := Nat.mod_lt s2 (by omega)
  let d := (a2 + m - a1) % m
  have hd : d < m := Nat.mod_lt _ (by omega)
  have hshift : ∀ x, x < m →
      (x + m - a2) % m = ((x + m - a1) % m + m - d) % m := by
    intro x hx
    by_cases h12 : a1 ≤ a2
    · have hd_eq : d = a2 - a1 := by
        show (a2 + m - a1) % m = a2 - a1
        have : a2 + m - a1 = (a2 - a1) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hd_eq]
      by_cases hx1 : a1 ≤ x
      · have hy : (x + m - a1) % m = x - a1 := by
          have : x + m - a1 = (x - a1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hy]
        by_cases hx2 : a2 ≤ x
        · have hL : (x + m - a2) % m = x - a2 := by
            have : x + m - a2 = (x - a2) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hR : (x - a1 + m - (a2 - a1)) % m = x - a2 := by
            have : x - a1 + m - (a2 - a1) = (x - a2) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hL, hR]
        · have hL : (x + m - a2) % m = x + m - a2 := Nat.mod_eq_of_lt (by omega)
          have hR : (x - a1 + m - (a2 - a1)) % m = x + m - a2 := by
            have : x - a1 + m - (a2 - a1) = x + m - a2 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hL, hR]
      · have hy : (x + m - a1) % m = x + m - a1 := Nat.mod_eq_of_lt (by omega)
        rw [hy]
        have hL : (x + m - a2) % m = x + m - a2 := Nat.mod_eq_of_lt (by omega)
        have hR : (x + m - a1 + m - (a2 - a1)) % m = x + m - a2 := by
          have : x + m - a1 + m - (a2 - a1) = (x + m - a2) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hL, hR]
    · have hd_eq : d = a2 + m - a1 := by
        show (a2 + m - a1) % m = a2 + m - a1
        exact Nat.mod_eq_of_lt (by omega)
      rw [hd_eq]
      by_cases hx1 : a1 ≤ x
      · have hy : (x + m - a1) % m = x - a1 := by
          have : x + m - a1 = (x - a1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hy]
        have hL : (x + m - a2) % m = x - a2 := by
          have : x + m - a2 = (x - a2) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hR : (x - a1 + m - (a2 + m - a1)) % m = x - a2 := by
          have : x - a1 + m - (a2 + m - a1) = x - a2 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [hL, hR]
      · have hy : (x + m - a1) % m = x + m - a1 := Nat.mod_eq_of_lt (by omega)
        rw [hy]
        by_cases hx2 : a2 ≤ x
        · have hL : (x + m - a2) % m = x - a2 := by
            have : x + m - a2 = (x - a2) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hR : (x + m - a1 + m - (a2 + m - a1)) % m = x - a2 := by
            have : x + m - a1 + m - (a2 + m - a1) = (x - a2) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hL, hR]
        · have hL : (x + m - a2) % m = x + m - a2 := Nat.mod_eq_of_lt (by omega)
          have hR : (x + m - a1 + m - (a2 + m - a1)) % m = x + m - a2 := by
            have : x + m - a1 + m - (a2 + m - a1) = x + m - a2 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hL, hR]
  by_cases hcase : d < l1
  · have hiff : ∀ x, x < m → ((inArc m s1 l1 x ∧ inArc m s2 l2 x) ↔ inArc m a2 (min (l1 - d) l2) x) := by
      intro x hx
      unfold inArc
      have hmod2 : a2 % m = a2 := Nat.mod_eq_of_lt ha2
      rw [hmod2, hshift x hx]
      let y := (x + m - a1) % m
      have hy : y < m := Nat.mod_lt _ (by omega)
      change (y < l1 ∧ (y + m - d) % m < l2) ↔ (y + m - d) % m < min (l1 - d) l2
      by_cases hyd : d ≤ y
      · have hsub : (y + m - d) % m = y - d := by
          have : y + m - d = (y - d) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub]; omega
      · have hsub : (y + m - d) % m = y + m - d := Nat.mod_eq_of_lt (by omega)
        rw [hsub]; omega
    rcases hinter with ⟨x0, hx0, h1, h2⟩
    have hpos : inArc m a2 (min (l1 - d) l2) x0 := (hiff x0 hx0).mp ⟨h1, h2⟩
    unfold inArc at hpos
    exact ⟨a2, min (l1 - d) l2, by omega, by omega, hiff⟩
  · have hiff : ∀ x, x < m → ((inArc m s1 l1 x ∧ inArc m s2 l2 x) ↔ inArc m a1 (min l1 (d + l2 - m)) x) := by
      intro x hx
      unfold inArc
      have hmod1 : a1 % m = a1 := Nat.mod_eq_of_lt ha1
      rw [hmod1, hshift x hx]
      let y := (x + m - a1) % m
      have hy : y < m := Nat.mod_lt _ (by omega)
      change (y < l1 ∧ (y + m - d) % m < l2) ↔ y < min l1 (d + l2 - m)
      by_cases hyd : d ≤ y
      · have hsub : (y + m - d) % m = y - d := by
          have : y + m - d = (y - d) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub]; omega
      · have hsub : (y + m - d) % m = y + m - d := Nat.mod_eq_of_lt (by omega)
        rw [hsub]; omega
    rcases hinter with ⟨x0, hx0, h1, h2⟩
    have hpos : inArc m a1 (min l1 (d + l2 - m)) x0 := (hiff x0 hx0).mp ⟨h1, h2⟩
    unfold inArc at hpos
    exact ⟨a1, min l1 (d + l2 - m), by omega, by omega, hiff⟩

/-- **Lemma `L-ARC-DOM` (Finite Intersection of Short Arcs)**:
    Any nonempty finite family of contiguous cyclic arcs of length `≤ r ≤ m/2` containing
    a common element `x0 < m` has an intersection equal to a single nonempty contiguous
    cyclic arc of length `1 ≤ l ≤ r`. -/
theorem finite_short_arcs_inter_is_arc (m r : Nat) (hm : 3 ≤ m) (hr : 2 * r ≤ m)
    (arcs : List (Nat × Nat)) (hne : arcs ≠ [])
    (hlen : ∀ a ∈ arcs, a.2 ≤ r)
    (hcommon : ∃ x0, x0 < m ∧ ∀ a ∈ arcs, inArc m a.1 a.2 x0) :
    ∃ s l, 1 ≤ l ∧ l ≤ r ∧ (∀ x, x < m → ((∀ a ∈ arcs, inArc m a.1 a.2 x) ↔ inArc m s l x)) := by
  induction arcs with
  | nil => contradiction
  | cons hd tl ih =>
    cases tl with
    | nil =>
      rcases hcommon with ⟨x0, _, hall⟩
      have hpos : inArc m hd.1 hd.2 x0 := hall hd (by simp)
      unfold inArc at hpos
      refine ⟨hd.1, hd.2, by omega, hlen hd (by simp), ?_⟩
      intro x _
      simp
    | cons hd2 tl2 =>
      have hne_tl : hd2 :: tl2 ≠ [] := by simp
      have hlen_tl : ∀ a ∈ hd2 :: tl2, a.2 ≤ r := fun a ha => hlen a (by simp [ha])
      have hcomm_tl : ∃ x0, x0 < m ∧ ∀ a ∈ hd2 :: tl2, inArc m a.1 a.2 x0 := by
        rcases hcommon with ⟨x0, hx0, hall⟩
        exact ⟨x0, hx0, fun a ha => hall a (by simp [ha])⟩
      rcases ih hne_tl hlen_tl hcomm_tl with ⟨st, lt, _, hlt_r, hiff_tl⟩
      have hinter : ∃ x0, x0 < m ∧ inArc m hd.1 hd.2 x0 ∧ inArc m st lt x0 := by
        rcases hcommon with ⟨x0, hx0, hall⟩
        exact ⟨x0, hx0, hall hd (by simp), (hiff_tl x0 hx0).mp (fun a ha => hall a (by simp [ha]))⟩
      rcases two_short_arcs_inter_is_arc m r hd.1 hd.2 st lt hm hr (hlen hd (by simp)) hlt_r hinter with
        ⟨s3, l3, hl3_pos, hl3, hiff3⟩
      refine ⟨s3, l3, hl3_pos, hl3, ?_⟩
      intro x hx
      rw [← hiff3 x hx, ← hiff_tl x hx]
      simp

/-! ### Part 2: Theorem `T-CYCARC-ASYMPTOTIC` (T13) Closed-Form Dual & `g(L)` Monotonicity -/

/-- Exact integer equivalence for `g(L) / g(L + 1) ≥ 1`:
    `2k * L * (k + L) ≤ (k + L - 1) * (L + 1) * (2k - 1) <=> L * (k + L) ≤ (k - 1) * (2k - 1)`. -/
theorem g_ratio_monotone_iff (k L : Nat) (hk : 2 ≤ k) (hL1 : 1 ≤ L) (_hL2 : L ≤ k - 1) :
    (2 * k * L * (k + L) ≤ (k + L - 1) * (L + 1) * (2 * k - 1))
    ↔ (L * (k + L) ≤ (k - 1) * (2 * k - 1)) := by
  have hLHS : (k + L - 1) * (L + 1) = L * (k + L) + (k - 1) := by
    have h1 : k + L - 1 + 1 = k + L := by omega
    have h2 : (k + L - 1) * (L + 1) = (k + L - 1) * L + (k + L - 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    have h3 : L * (k + L) = (k + L - 1) * L + L := by
      calc L * (k + L) = (k + L) * L := Nat.mul_comm _ _
        _ = ((k + L - 1) + 1) * L := by rw [h1]
        _ = (k + L - 1) * L + L := by rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [hLHS, Nat.add_mul]
  have h2k : 2 * k * L * (k + L) = L * (k + L) * (2 * k - 1) + L * (k + L) := by
    have h1 : (2 * k - 1) + 1 = 2 * k := by omega
    calc 2 * k * L * (k + L)
        = (2 * k) * (L * (k + L)) := Nat.mul_assoc _ _ _
      _ = L * (k + L) * (2 * k) := Nat.mul_comm _ _
      _ = L * (k + L) * ((2 * k - 1) + 1) := by rw [h1]
      _ = L * (k + L) * (2 * k - 1) + L * (k + L) := by rw [Nat.mul_add, Nat.mul_one]
  rw [h2k]
  omega

/-- **Theorem T13 (`g(L)` Monotonicity)**:
    For every `k ≥ 2` and `1 ≤ L ≤ k - 1`, `g(L) ≥ g(L + 1)`. -/
theorem g_ratio_ge_one (k L : Nat) (hk : 2 ≤ k) (hL1 : 1 ≤ L) (hL2 : L ≤ k - 1) :
    2 * k * L * (k + L) ≤ (k + L - 1) * (L + 1) * (2 * k - 1) := by
  rw [g_ratio_monotone_iff k L hk hL1 hL2]
  exact Nat.mul_le_mul hL2 (by omega)

/-- **Theorem T13 (Exact Tightness at `L = k - 1`)**:
    At `L = k - 1`, `g(k - 1) = g(k)` holds with exact equality for every `k ≥ 2`. -/
theorem g_ratio_eq_at_km1 (k : Nat) (hk : 2 ≤ k) :
    2 * k * (k - 1) * (k + (k - 1)) = (k + (k - 1) - 1) * ((k - 1) + 1) * (2 * k - 1) := by
  grind

/-- Exact rational definition of `g(L) = ((k + L - 1) / L) * ((2k - 1) / (2k))^(k - L + 1)`. -/
def gTermQ (k L : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) : Q :=
  Q.mkQ ((k + L - 1) * (2 * k - 1) ^ (k + 1 - L) : Nat)
        (L * (2 * k) ^ (k + 1 - L))
        (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))

/-- **Theorem T13 (`g(L) ≥ g(k)` for ALL `1 ≤ L ≤ k`)**:
    Inductively certifies that every contiguous arc length `1 ≤ L ≤ k` satisfies `g(L) ≥ g(k)`. -/
theorem cycarc_g_ge_gk (k L : Nat) (hk : 2 ≤ k) (hL1 : 1 ≤ L) (hL2 : L ≤ k) :
    gTermQ k k hk (by omega) ≤q gTermQ k L hk hL1 := by
  have hstep : ∀ d (hd : d ≤ k - 1),
      gTermQ k k hk (by omega) ≤q gTermQ k (k - d) hk (by omega) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [gTermQ, Q.le, Q.mkQ, Nat.sub_zero]
      exact Int.le_refl _
    | succ d' ih =>
      intro hd
      apply le_trans (ih (by omega))
      let L0 := k - (d' + 1)
      have hL0_1 : 1 ≤ L0 := by omega
      have hL0_2 : L0 ≤ k - 1 := by omega
      have hL_succ : k - d' = L0 + 1 := by omega
      have hmono := g_ratio_ge_one k L0 hk hL0_1 hL0_2
      simp only [gTermQ, Q.le, Q.mkQ]
      change (((k + (k - d') - 1) * (2 * k - 1) ^ (k + 1 - (k - d')) : Nat) : Int) *
             ((L0 * (2 * k) ^ (k + 1 - L0) : Nat) : Int)
           ≤ (((k + L0 - 1) * (2 * k - 1) ^ (k + 1 - L0) : Nat) : Int) *
             (((k - d') * (2 * k) ^ (k + 1 - (k - d')) : Nat) : Int)
      have hexp : k + 1 - L0 = (k + 1 - (L0 + 1)) + 1 := by omega
      rw [hL_succ, hexp, Nat.pow_succ (2 * k - 1), Nat.pow_succ (2 * k)]
      let P1 := (2 * k - 1) ^ (k + 1 - (L0 + 1))
      let P2 := (2 * k) ^ (k + 1 - (L0 + 1))
      have hnat : ((k + (L0 + 1) - 1) * P1) * (L0 * (P2 * (2 * k)))
                ≤ ((k + L0 - 1) * (P1 * (2 * k - 1))) * ((L0 + 1) * P2) := by
        have hkl : k + (L0 + 1) - 1 = k + L0 := by omega
        rw [hkl]
        have e1 : ((k + L0) * P1) * (L0 * (P2 * (2 * k))) = (2 * k * L0 * (k + L0)) * (P1 * P2) := by grind
        have e2 : ((k + L0 - 1) * (P1 * (2 * k - 1))) * ((L0 + 1) * P2)
                = ((k + L0 - 1) * (L0 + 1) * (2 * k - 1)) * (P1 * P2) := by grind
        rw [e1, e2]
        exact Nat.mul_le_mul_right (P1 * P2) hmono
      exact Int.ofNat_le.mpr hnat
  have hd_eq : k - (k - L) = L := by omega
  have hres := hstep (k - L) (by omega)
  simp only [gTermQ, Q.le, Q.mkQ] at hres ⊢
  simpa only [hd_eq] using hres

/-- **Theorem T13 (Exact Dual Normalization Identity)**:
    For every `k ≥ 2`, `(2k - 1)^2 + k * (4k - 1) = 8k^2 - 5k + 1`. -/
theorem cycarc_dual_norm_identity (k : Nat) (hk : 2 ≤ k) :
    (2 * k - 1) * (2 * k - 1) + k * (4 * k - 1) = 8 * (k * k) - 5 * k + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have h2 : 4 * (m + 1) - 1 = 4 * m + 3 := by omega
  rw [h1, h2]
  have e1 : (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + 4 * m + 1 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    have : 2 * m * (2 * m) = 4 * (m * m) := by
      rw [Nat.mul_assoc 2, Nat.mul_left_comm m 2 m, ← Nat.mul_assoc 2]
    omega
  have e2 : (m + 1) * (4 * m + 3) = 4 * (m * m) + 7 * m + 3 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]
    have : m * (4 * m) = 4 * (m * m) := Nat.mul_left_comm m 4 m
    omega
  have e3 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  rw [e1, e2, e3]
  omega

end ObliviousOCRS
