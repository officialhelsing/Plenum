import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SparseAudit.HallRepair

/-- A partial transition of mass p and a fallback on both copies have
    complementary mass equal to the product of the two defects. -/
theorem first_success (p t : ℚ) :
    1 - (p + (1-p)*t) = (1-p)*(1-t) := by ring

/-- A positive drop in the cut indicator along a walk is paid for by
    the sum of the exceptional transition charges. -/
theorem path_charge (n : ℕ) (f c : ℕ → ℚ)
    (step : ∀ i < n, f i - f (i+1) ≤ c i) :
    f 0 - f n ≤ ∑ i ∈ Finset.range n, c i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    linarith [step n (Nat.lt_succ_self n)]

variable {L R : Type*} [Fintype L] [Fintype R]

/-- Every base edge from A arrives in B. A marked outside row sends
    its whole mass into B, and a marked inside column receives nothing
    from A. Two charges may coincide on one edge. -/
theorem edge_charge (k : L → R → ℚ) (a u : L → ℚ) (b v : R → ℚ)
    (pos : ∀ i j, 0 ≤ k i j)
    (left : ∀ i j, 0 < k i j → a i + u i ≤ b j)
    (right : ∀ i j, 0 < k i j → a i + v j ≤ b j) :
    (∑ i, (2*a i+u i) * ∑ j, k i j) ≤
      ∑ j, (2*b j-v j) * ∑ i, k i j := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  rcases (pos i j).eq_or_lt with e | h
  · simp [← e]
  · exact mul_le_mul_of_nonneg_right (by linarith [left i j h, right i j h]) h.le

/-- A cut comparison from edge charges, a residual bound and the
    aggregate charge supplied by the paths. All measures are finite. -/
theorem hall_cut (k : L → R → ℚ) (a u : L → ℚ) (b v : R → ℚ)
    (pos : ∀ i j, 0 ≤ k i j)
    (left : ∀ i j, 0 < k i j → a i + u i ≤ b j)
    (right : ∀ i j, 0 < k i j → a i + v j ≤ b j)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (δ C : ℚ) (cap : 2*C*δ ≤ 1-δ)
    (row : ∀ i, 1-δ ≤ ∑ j, k i j)
    (col : ∀ j, 1-δ ≤ ∑ i, k i j)
    (paths : (∑ i, a i * (1-∑ j, k i j)) - (∑ j, b j * (1-∑ i, k i j))
      ≤ C*δ*((∑ i, u i) + ∑ j, v j)) :
    ∑ i, a i ≤ ∑ j, b j := by
  have e := edge_charge k a u b v pos left right
  have r : (∑ i, u i)*(1-δ) ≤ ∑ i, u i * ∑ j, k i j := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row i) (hu i)
  have s : (∑ j, v j)*(1-δ) ≤ ∑ j, v j * ∑ i, k i j := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (col j) (hv j)
  have h := mul_le_mul_of_nonneg_right cap
    (add_nonneg (Finset.sum_nonneg (s := Finset.univ) (fun i _ => hu i))
      (Finset.sum_nonneg (s := Finset.univ) (fun j _ => hv j)))
  simp only [add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at e
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at paths
  linarith only [h, e, paths, r, s]

#print axioms first_success
#print axioms path_charge
#print axioms edge_charge
#print axioms hall_cut
end SparseAudit.HallRepair
