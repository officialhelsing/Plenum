import TrieCorrect
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace CutBounds.Ordered
open Finset
set_option autoImplicit false
def tier (n B Δ : ℕ) := min (B/2) (Nat.log 2 Δ - (n+3))

abbrev VectorAt (t : ℕ) := Fin (t+1) → Fin 2

theorem vectorCard (t : ℕ) : Fintype.card (VectorAt t) = 2^(t+1) := by
  simp [VectorAt]

theorem tierCap {n B Δ : ℕ} (two : 2 ≤ Δ) (h : 2^tier n B Δ - 1 ≠ 0) :
    (2^n+1)*2^(tier n B Δ+1)+1 ≤ Δ := by
  let t := tier n B Δ
  have pos : 0 < t := Nat.pos_of_ne_zero fun e => h (by change 2^t-1=0; simp [e])
  have limit : t ≤ Nat.log 2 Δ - (n+3) := min_le_right _ _
  have d : n+t+3 ≤ Nat.log 2 Δ := by omega
  have m := (Nat.pow_le_pow_right (by decide : 0 < 2) d).trans
    (Nat.pow_log_le_self 2 (show Δ ≠ 0 by omega))
  have a : 0 < (2:ℕ)^n := by positivity
  have b : 0 < (2:ℕ)^t := by positivity
  rw [pow_add,pow_add] at m
  change (2^n+1)*2^(t+1)+1 ≤ Δ
  rw [pow_succ]
  have e := Nat.mul_le_mul_right (2^t) (show 1 ≤ (2:ℕ)^n from a)
  nlinarith

theorem tierPrice {n B M t : ℕ} (m : M ≤ 2^B) (small : t ≤ B / 2) :
    3 + 2^n*(M / (2^t-1+1) * 2) + 2^n*(2^n*(2^n+1)*2^(t+1)) ≤
      2^(B-t+3*n+4) := by
  have a : 0 < (2:ℕ)^n := by positivity
  have e : 0 < (2:ℕ)^t := by positivity
  have less : (2:ℕ)^t ≤ 2^(B-t) := Nat.pow_le_pow_right (by decide) (by omega)
  have c : M / (2^t-1+1) ≤ 2^(B-t) := by
    rw [Nat.sub_add_cancel e]
    apply (Nat.div_le_iff_le_mul e).mpr
    rw [← pow_add, Nat.sub_add_cancel (show t ≤ B by omega)]
    omega
  have aa : (2:ℕ)^n ≤ (2^n)^3 := Nat.le_self_pow (by decide) _
  have u : (2:ℕ)^n + 1 ≤ 2*2^n := by omega
  rw [pow_succ 2 t,pow_add _ _ 4,pow_add _ (B-t),Nat.mul_comm 3 n,pow_mul]
  calc
    _ ≤ 3 + (2^n)^3*(2^(B-t)*2) + 2^n*(2^n*(2*2^n)*(2^(B-t)*2)) := by gcongr
    _ ≤ _ := by
      have q : 0 < (2^n)^3 * (2:ℕ)^(B-t) := by positivity
      nlinarith

#print axioms vectorCard
#print axioms tierCap
#print axioms tierPrice
end CutBounds.Ordered
