import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace SparseAudit

/-- A law-preserving choice between two repairs of negative character
sign still forces that character's expectation to vanish. -/
theorem forced_zero {X : Type*} [Fintype X] (p c : X → ℝ) (e : Equiv.Perm X)
    (left right : X → X) (law : ∀ x, p (e x) = p x)
    (choice : ∀ x, e x = left x ∨ e x = right x)
    (hl : ∀ x, c (left x) = -c x) (hr : ∀ x, c (right x) = -c x) :
    ∑ x, p x * c x = 0 := by
  have hs : (∑ x, p (e x) * c (e x)) = ∑ x, p x * c x :=
    Equiv.sum_comp e (fun x => p x * c x)
  have neg : (∑ x, p (e x) * c (e x)) = -(∑ x, p x * c x) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have hc : c (e x) = -c x := by
      rcases choice x with h | h
      · rw [h,hl]
      · rw [h,hr]
    rw [law,hc,mul_neg]
  linarith

/-- Fourier inversion for this application, given the delta-kernel
orthogonality of the finite sign table. Normalization is unnecessary. -/
theorem equal_masses {X J : Type*} [Fintype X] [DecidableEq X]
    [Fintype J] [DecidableEq J] (p : X → ℝ) (c : J → X → ℝ) (z : J)
    (h0 : ∀ x, c z x = 1) (d : ℝ) (hd : d ≠ 0)
    (orth : ∀ x y, (∑ j, c j y * c j x) = if y = x then d else 0)
    (vanish : ∀ j, j ≠ z → (∑ y, p y * c j y) = 0) :
    ∀ x y, p x = p y := by
  have key (x : X) : p x * d = ∑ y, p y := by
    calc
      p x * d = ∑ y, p y * (if y = x then d else 0) := by simp
      _ = ∑ y, ∑ j, (p y * c j y) * c j x := by
        apply Finset.sum_congr rfl
        intro y _
        rw [← orth x y,Finset.mul_sum]
        simp only [mul_assoc]
      _ = ∑ j, (∑ y, p y * c j y) * c j x := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ = ∑ y, p y := by
        rw [Finset.sum_eq_single z]
        · simp [h0]
        · intro j _ h
          rw [vanish j h,zero_mul]
        · simp
  intro x y
  exact mul_right_cancel₀ hd ((key x).trans (key y).symm)

#print axioms forced_zero
#print axioms equal_masses
end SparseAudit
