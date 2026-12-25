/-
  ObliviousOCRS.ConcavePartition
  Formalization of Lemma `L-CONCAVE-PART` (Simplex-Partition Concavity Certification):
  If a policy attains weighted selectability ≥ c at every vertex of a simplex across all
  permutations, then it attains ≥ c at every convex combination in that simplex across all
  permutations. Consequently, any finite family of simplices covering Delta_n certifies a
  universal lower bound over all nonnegative weight vectors.
-/

import ObliviousOCRS.RatCore

namespace ObliviousOCRS

open Q

/-- Exact weighted selectability inner product `∑_{i < n} u_i * sel_i`. -/
def dotQ {n : Nat} (u sel : Fin n → Q) : Q :=
  sumFin (fun i => u i *q sel i)

/-- Exact convex combination `∑_{k < m} lam_k * vert_k` coordinatewise on `Fin n`. -/
def convexPoint {m n : Nat} (lam : Fin m → Q) (vert : Fin m → Fin n → Q) : Fin n → Q :=
  fun i => sumFin (fun k => lam k *q vert k i)

/-- Linearity of `dotQ` in convex combinations:
    `⟨∑_k lam_k v_k, sel⟩ = ∑_k lam_k ⟨v_k, sel⟩`. -/
theorem dotQ_convexPoint_eqv {m n : Nat} (lam : Fin m → Q) (vert : Fin m → Fin n → Q)
    (sel : Fin n → Q) :
    dotQ (convexPoint lam vert) sel ≈q sumFin (fun k => lam k *q dotQ (vert k) sel) := by
  unfold dotQ convexPoint
  have step1 : sumFin (fun i => sumFin (fun k => lam k *q vert k i) *q sel i)
      ≈q sumFin (fun i => sumFin (fun k => (lam k *q vert k i) *q sel i)) :=
    sumFin_eqv_sumFin (fun i => sumFin_mul_right_eqv (fun k => lam k *q vert k i) (sel i))
  have step2 := sumFin_swap_eqv (fun i k => (lam k *q vert k i) *q sel i)
  have step3 : sumFin (fun k => sumFin (fun i => (lam k *q vert k i) *q sel i))
      ≈q sumFin (fun k => sumFin (fun i => lam k *q (vert k i *q sel i))) :=
    sumFin_eqv_sumFin (fun k => sumFin_eqv_sumFin (fun i => mul_assoc_eqv (lam k) (vert k i) (sel i)))
  have step4 : sumFin (fun k => sumFin (fun i => lam k *q (vert k i *q sel i)))
      ≈q sumFin (fun k => lam k *q sumFin (fun i => vert k i *q sel i)) :=
    sumFin_eqv_sumFin (fun k => eqv_symm (sumFin_mul_left_eqv (lam k) (fun i => vert k i *q sel i)))
  exact eqv_trans step1 (eqv_trans step2 (eqv_trans step3 step4))

/-- **Lemma `L-CONCAVE-PART` (Single Simplex Vertex Certification)**:
    If a fixed policy achieves weighted selectability `≥ c` at every vertex `vert k` across
    every arrival order `σ : Perm`, then it achieves `≥ c` at every convex combination
    `u = ∑_k lam_k vert_k` (`lam_k ≥ 0`, `∑_k lam_k = 1`) across every arrival order `σ`. -/
theorem concave_vertex_certification {Perm : Type} {m n : Nat}
    (sel : Perm → Fin n → Q) (vert : Fin m → Fin n → Q) (lam : Fin m → Q) (c : Q)
    (h_nonneg : ∀ k, Q.zero ≤q lam k)
    (h_sum_one : sumFin lam ≈q Q.one)
    (h_verts : ∀ k (σ : Perm), c ≤q dotQ (vert k) (sel σ)) :
    ∀ σ : Perm, c ≤q dotQ (convexPoint lam vert) (sel σ) := by
  intro σ
  have hterm : ∀ k, (lam k *q c) ≤q (lam k *q dotQ (vert k) (sel σ)) :=
    fun k => mul_le_mul_of_nonneg_left (h_nonneg k) (h_verts k σ)
  have hsum : sumFin (fun k => lam k *q c) ≤q sumFin (fun k => lam k *q dotQ (vert k) (sel σ)) :=
    sumFin_le_sumFin hterm
  have hleft : c ≈q sumFin (fun k => lam k *q c) :=
    eqv_trans (eqv_symm (one_mul_eqv c))
      (eqv_trans (eqv_mul_right (eqv_symm h_sum_one) c)
                 (sumFin_mul_right_eqv lam c))
  exact le_trans (le_of_eqv hleft)
    (le_trans hsum (le_of_eqv (eqv_symm (dotQ_convexPoint_eqv lam vert (sel σ)))))

/-- **Lemma `L-CONCAVE-PART` (Multi-Piece Simplex Cover Certification)**:
    Suppose `P` simplex pieces cover a normalized weight domain `Dom ⊆ Q^n` (for example,
    the 2-simplex hyperplane partition of `Delta_4` / `Delta_5` in Theorems T5–T7, or the
    24 `D_4`-orbit simplices covering `Delta_8` in Theorem T12). If each piece `p` has a
    policy achieving `≥ c` on all its vertices across all permutations `σ`, then for every
    `u ∈ Dom`, some piece policy achieves `≥ c` across all permutations `σ`. -/
theorem simplex_cover_certification {Perm : Type} {P m n : Nat}
    (Dom : (Fin n → Q) → Prop)
    (selPiece : Fin P → Perm → Fin n → Q)
    (vertPiece : Fin P → Fin m → Fin n → Q)
    (c : Q)
    (h_cover : ∀ u, Dom u → ∃ p : Fin P, ∃ lam : Fin m → Q,
        (∀ k, Q.zero ≤q lam k) ∧ (sumFin lam ≈q Q.one) ∧
        (∀ i, u i ≈q convexPoint lam (vertPiece p) i))
    (h_verts : ∀ p k (σ : Perm), c ≤q dotQ (vertPiece p k) (selPiece p σ)) :
    ∀ u, Dom u → ∃ p : Fin P, ∀ σ : Perm, c ≤q dotQ u (selPiece p σ) := by
  intro u hu
  rcases h_cover u hu with ⟨p, lam, hnn, hsum, hu_eq⟩
  refine ⟨p, ?_⟩
  intro σ
  have hc := concave_vertex_certification (selPiece p) (vertPiece p) lam c hnn hsum (h_verts p) σ
  have hdot : dotQ (convexPoint lam (vertPiece p)) (selPiece p σ) ≈q dotQ u (selPiece p σ) :=
    sumFin_eqv_sumFin (fun i => eqv_mul_right (eqv_symm (hu_eq i)) (selPiece p σ i))
  exact le_trans hc (le_of_eqv hdot)

end ObliviousOCRS
