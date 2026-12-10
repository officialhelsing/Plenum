import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace SparseAudit.Barriers

/-- Restricting a mass by a character sum spreads its transform over
the translated frequencies. The indicator is left unnormalized. -/
theorem restrict_transform {I E : Type*} [Fintype I] [Fintype E]
    (mass freq : I → ℝ) (sign : E → I → ℝ) :
    (∑ x, mass x * (∑ e, sign e x) * freq x) =
      ∑ e, ∑ x, mass x * (sign e x * freq x) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum,Finset.sum_mul]
  simp only [mul_assoc]

/-- Each crossing is charged only to the corresponding input and output
marginal; their overlap dominates the total probability of that move. -/
theorem overlap_charge {I : Type*} [Fintype I] (cross p t : I → ℝ)
    (input : ∀ i, cross i ≤ p i) (output : ∀ i, cross i ≤ t i) :
    ∑ i, cross i ≤ ∑ i, min (p i) (t i) := by
  exact Finset.sum_le_sum (fun i _ => le_min (input i) (output i))

/-- Every balanced output costs at least q units of change over the
allowed line shifts. The missing address leaves only q(t-1) units. -/
theorem slice_contradiction {W L : Type*} [Fintype W] [Fintype L]
    (cost : W → L → ℝ) (budget : L → ℝ) (q : ℝ) (hq : 0 < q)
    (price : ∀ w, q ≤ ∑ l, cost w l) (cap : ∀ l, ∑ w, cost w l ≤ budget l)
    (missing : ∑ l, budget l = (Fintype.card W - 1 : ℝ)*q) : False := by
  have a := Finset.sum_le_sum (s := Finset.univ) (fun w _ => price w)
  have b := Finset.sum_le_sum (s := Finset.univ) (fun l _ => cap l)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at a
  rw [Finset.sum_comm] at a
  rw [missing,sub_mul,one_mul] at b
  linarith

#print axioms restrict_transform
#print axioms overlap_charge
#print axioms slice_contradiction
end SparseAudit.Barriers
