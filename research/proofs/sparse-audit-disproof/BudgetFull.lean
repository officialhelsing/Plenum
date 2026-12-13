import BudgetNat
import UniformEdges

namespace SparseAudit.Sizes
open Marked
variable {m n L t u : ℕ}

theorem cap_height (h : Params n m L t) :
    congestion m + 2 ≤ bits n := by
  have hn := h.large
  have big := h.enough
  have b := h.small
  have e : 2^(n+n+4) ≤ bits n :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add,pow_add] at e
  unfold congestion
  have g : m*m ≤ 2^n * 2^n := Nat.mul_le_mul b b
  nlinarith

theorem cap (h : Params n m L t) :
    2*((2:ℚ)^congestion m)+1 ≤ (2:ℚ)^bits n := by
  have more := pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by decide) (cap_height h)
  have g := one_le_pow₀ (show (1:ℚ) ≤ 2 by decide) (n:=congestion m)
  rw [pow_add] at more
  linarith

theorem price_nat (h : Params n m L t) :
    (1+18*2^(16*n)*2^(8*n)+128*2^(2*(16*n)))*(4*(m+1))+1 ≤ rounds n := by
  have hn := h.large
  have big := h.enough
  have tmp : 2^(16*n)*2^(8*n) ≤ 2^(2*(16*n)) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ge : 1 ≤ 2^(2*(16*n)) := Nat.one_le_two_pow
  have a : 1+18*2^(16*n)*2^(8*n)+128*2^(2*(16*n)) ≤ 2^(8+2*(16*n)) := by
    rw [pow_add 2 8,mul_assoc 18]
    omega
  have b : 4*(m+1) ≤ 2^(3+n) := by
    have := h.small
    rw [pow_add]
    omega
  have c : 2^(8+2*(16*n))*2^(3+n) ≤ 2^(36*n) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have d := (Nat.mul_le_mul a b).trans c
  have e : 1 ≤ 2^(36*n) := Nat.one_le_two_pow
  unfold rounds
  rw [pow_succ]
  omega

theorem price (h : Params n m L t) :
    penalty m L (16*n)+1 ≤ (rounds n : ℚ) := by
  have hl : (L:ℚ) ≠ 0 := by exact_mod_cast (basic h).1.ne'
  have e : Marked.scale m * (1 / (L:ℚ)) = (2:ℚ)^(8*n) := by
    have eq : (2:ℚ)^m = L * (2:ℚ)^(8*n) := by exact_mod_cast h.factor
    unfold Marked.scale
    rw [eq,← mul_div_assoc,mul_one, mul_comm, mul_div_cancel_right₀ _ hl]
  unfold penalty loss
  rw [e]
  exact_mod_cast price_nat h

theorem phase_room (h : Params n m L t) : aux m ≤ 2^(m+3*n) := by
  have s := h.small
  have b := h.enough
  have hn := h.large
  have extra : 2*m+1 ≤ 2^(n+2) := by rw [pow_add]; omega
  have v := Nat.mul_le_mul (Nat.mul_le_mul_left (32768*2^m) s) extra
  apply le_trans v
  rw [show 32768=(2:ℕ)^15 by decide,← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem room (h : Params n m L t) (hu : 48*n ≤ u) :
    6*2^m + 1 + (8*L*m*(rounds n*bits n)+aux m) ≤ 2^(m+u) := by
  have hn := h.large
  have list := (basic h).2.1
  have big : 8*L*m*(rounds n*bits n) ≤ 2^(m+41*n) := by
    have v := Nat.mul_le_mul (Nat.mul_le_mul_left 8 list) h.small
    apply le_trans (Nat.mul_le_mul_right (rounds n * bits n) v)
    unfold rounds bits
    rw [show 8=(2:ℕ)^3 by decide, ← pow_add,← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have other := (phase_room h).trans (show 2^(m+3*n) ≤ 2^(m+41*n)
    from Nat.pow_le_pow_right (by decide) (by omega))
  have small : 2^m ≤ 2^(m+41*n) := Nat.pow_le_pow_right (by decide) (by omega)
  have one : 1 ≤ 2^m := Nat.one_le_two_pow
  have last : 2^(m+41*n+4) ≤ 2^(m+u) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at last
  omega

#print axioms cap
#print axioms price
#print axioms room
end SparseAudit.Sizes

