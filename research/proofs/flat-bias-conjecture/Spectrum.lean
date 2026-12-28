import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Spectrum
open Finset
theorem interior {I : Type} [Fintype I] (w : I → ℤ) (N : ℤ) (pos : 0 < N)
    (energy : ∑ i, (w i)^2 ≤ 2*N^3)
    (gap : N^2 < ∑ i, w i) :
    ∃ i, 0 < w i ∧ w i < 2*N := by
  by_contra! h
  have aux : (2*N)*(∑ i, w i) ≤ ∑ i, (w i)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    by_cases a : 0 < w i
    · nlinarith [mul_nonneg a.le (sub_nonneg.mpr (h i a))]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos pos.le (le_of_not_gt a)]
  have big := mul_lt_mul_of_pos_left gap (show (0:ℤ) < 2*N by omega)
  nlinarith [aux.trans energy]

theorem bound {I : Type} [Fintype I] (w : I → ℤ) (N : ℤ) (pos : 0 < N)
    (energy : ∑ i, (w i)^2 ≤ 2*N^3)
    (levels : ∀ i, w i = 0 ∨ w i = 2*N ∨ w i = -(2*N)) :
    ∑ i, w i ≤ N^2 := by
  by_contra! gap
  obtain ⟨i,a,b⟩ := interior w N pos energy gap
  have := levels i
  omega

#print axioms interior
#print axioms bound
end Spectrum
