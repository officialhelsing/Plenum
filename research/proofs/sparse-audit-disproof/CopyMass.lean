import OwnerForward
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

namespace SparseAudit.Marked
open Finset SparseAudit.OwnedMasks
open scoped Classical
noncomputable section

-- Each owned mask can pay one denominator, even with many masks at one owner.
def blockMass (m r : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => (2^m)^j * (j+1).factorial * 2^r

theorem block_pos (m r j : ℕ) : 0 < blockMass m r j := by
  cases j with
  | zero => exact one_pos
  | succ j => exact Nat.mul_pos (Nat.mul_pos (by positivity) (Nat.factorial_pos _)) (by positivity)

theorem cast_fact (j : ℕ) : (j.factorial : ℚ) = fac j := by
  induction j with
  | zero => simp [fac]
  | succ j ih => rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ih, fac]

theorem cast_block (m r j : ℕ) :
    (blockMass m r j : ℚ) = scale m ^ j * fee (2^r / scale m) j := by
  cases j with
  | zero => simp [blockMass, fee]
  | succ j =>
    simp only [blockMass, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      cast_fact, fee, if_neg (Nat.succ_ne_zero j)]
    rw [pow_succ (scale m)]
    have eq : (2:ℚ)^m = scale m := rfl
    rw [eq]
    have hp := (scale_pos m).ne'
    field_simp

variable {J A : Type} [DecidableEq A] [Fintype A]
    (D : J → Finset A) (m L : ℕ) (x : State J A)

def copies : ℕ :=
  (2^m)^(2*L - (x.card + ∑ v, count x v)) *
    ∏ v, blockMass m (ordinary D x v) (count x v)

theorem copies_pos : 0 < copies D m L x :=
  Nat.mul_pos (by positivity) (Finset.prod_pos (fun _ _ => block_pos _ _ _))

theorem scale_copies (hx : x.card ≤ L) :
    (copies D m L x : ℚ) = scale m^(2*L) * weight D m x := by
  have apart := partition_count (univ : Finset A) x
  let gap := 2*L - (x.card + ∑ v, count x v)
  have total : gap + (∑ v, count x v) + x.card = 2*L := by unfold gap; omega
  simp only [copies, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod, cast_block,
    prod_mul_distrib, Finset.prod_pow_eq_pow_sum, weight, charge]
  change scale m ^ gap * (scale m ^ (∑ v, count x v) * _) =
    scale m ^ (2*L) * ((1 / scale m) ^ x.card * _)
  rw [← total, pow_add _ _ x.card, pow_add _ gap, div_pow, one_pow]
  have hp := (scale_pos m).ne'
  field_simp

#print axioms copies_pos
#print axioms scale_copies

-- extension point
end
end SparseAudit.Marked
