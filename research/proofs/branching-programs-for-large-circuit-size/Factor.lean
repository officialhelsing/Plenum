import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

namespace CutBounds
open Finset
set_option autoImplicit false

theorem twoSigns (v T u : ℝ) (hi : u + v/4 ≤ T) (lo : -T ≤ u - v/4) :
    v ≤ 4*T := by linarith

/-- The groupings use ordinary addition on the two coordinate blocks. -/
theorem addReflections (A B : Finset ℕ) (t : ℕ) (v w : ℕ → ℝ)
    (T : ℝ) (hA : ∀ i ∈ A, i < t) (hB : ∀ j ∈ B, j < t)
    (gain : ∀ c ∈ range (2*t),
      ∑ p ∈ (A ×ˢ B).filter (fun p => p.1+p.2 = c), v p.1*w p.2 ≤ 4*T) :
    (∑ i ∈ A, v i)*(∑ j ∈ B, w j) ≤ 8*(t:ℝ)*T := by
  have hs : ∀ p ∈ A ×ˢ B, p.1 + p.2 ∈ range (2*t) := by
    intro p hp
    have hi := hA p.1 (mem_product.mp hp).1
    have hj := hB p.2 (mem_product.mp hp).2
    exact mem_range.mpr (by omega)
  have h := sum_le_sum gain
  rw [sum_fiberwise_of_maps_to (s := A ×ˢ B) (t := range (2*t))
    (g := fun p : ℕ × ℕ => p.1 + p.2) hs (fun p : ℕ × ℕ => v p.1*w p.2),
    sum_product, sum_const, card_range, nsmul_eq_mul] at h
  simp_rw [← mul_sum] at h
  rw [← sum_mul] at h
  push_cast at h
  linarith

theorem smallSide (x y V W t T : ℝ) (sx : x^2 ≤ 4*t*V) (sy : y^2 ≤ 4*t*W)
    (cap : V*W ≤ 8*t*T) :
    x^4 ≤ 128*t^3*T ∨ y^4 ≤ 128*t^3*T := by
  have k := mul_le_mul sx sy (sq_nonneg y) (sq_nonneg x |>.trans sx)
  have c := mul_le_mul_of_nonneg_left cap (sq_nonneg (4*t))
  have prod : (x^2)*(y^2) ≤ 128*t^3*T := by nlinarith only [k,c]
  rcases le_total (x^2) (y^2) with h|h
  · left
    nlinarith only [prod,mul_le_mul_of_nonneg_left h (sq_nonneg x)]
  · right
    nlinarith only [prod,mul_le_mul_of_nonneg_right h (sq_nonneg y)]

#print axioms twoSigns
#print axioms addReflections
#print axioms smallSide
end CutBounds
