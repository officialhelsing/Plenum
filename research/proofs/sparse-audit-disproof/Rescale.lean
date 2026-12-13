import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace SparseAudit.Rescale

/-- Any two distinct address polynomials collide on at most d of the
chosen evaluations. No condition on the leading coefficient is needed. -/
theorem evaluation_collisions {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (p r : Polynomial F) (ne : p ≠ r) {d : ℕ}
    (hp : p.natDegree ≤ d) (hr : r.natDegree ≤ d) :
    (A.filter (fun a => p.eval a = r.eval a)).card ≤ d := by
  apply le_trans (Polynomial.card_le_degree_of_subset_roots (p := p-r) ?_)
  · exact (Polynomial.natDegree_sub_le p r).trans (max_le hp hr)
  · intro a ha
    have eq := (Finset.mem_filter.mp (show a ∈ A.filter (fun z => p.eval z = r.eval z) from ha)).2
    exact (Polynomial.mem_roots (sub_ne_zero.mpr ne)).2 (by
      simpa [Polynomial.IsRoot, Polynomial.eval_sub] using sub_eq_zero.mpr eq)

/-- A panel can be routed under a pairwise collision bound. The strict
inequality accounts for the target being separate from all blockers. -/
theorem route {X A : Type*} (B : Finset X) (T : Finset A)
    (collision : X → A → ℕ) {d t : ℕ}
    (perBlocker : ∀ x ∈ B, ∑ a ∈ T, collision x a ≤ d)
    (room : B.card * d < T.card * t) :
    ∃ a ∈ T, (∑ x ∈ B, collision x a) < t := by
  classical
  by_contra! bad
  have h : T.card * t ≤ B.card * d := calc
    T.card * t = ∑ _a ∈ T, t := by simp
    _ ≤ ∑ a ∈ T, ∑ x ∈ B, collision x a := Finset.sum_le_sum bad
    _ = ∑ x ∈ B, ∑ a ∈ T, collision x a := Finset.sum_comm
    _ ≤ ∑ _x ∈ B, d := Finset.sum_le_sum perBlocker
    _ = B.card * d := by simp
  exact (Nat.not_le_of_gt room) h

end SparseAudit.Rescale

#print axioms SparseAudit.Rescale.evaluation_collisions
#print axioms SparseAudit.Rescale.route
