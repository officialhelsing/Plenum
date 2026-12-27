import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace CutBounds
open Finset Real
set_option autoImplicit false
noncomputable section

def symbolPrice (p : ℝ) (y : Bool) := -log (if y then p else 1-p) / log 2
def lengthBits (n : ℕ) (f : ℕ → Bool) (p : ℝ) :=
  ∑ i ∈ range n, symbolPrice p (f i)
def drift (n : ℕ) (f : ℕ → Bool) :=
  ∑ i ∈ range n, (if f i then (-1:ℝ) else 1)

theorem lnTwo : 0 < log 2 := log_pos (by norm_num)

theorem fairLength (n : ℕ) (f : ℕ → Bool) : lengthBits n f (1/2) = (n:ℝ) := by
  have h (y : Bool) : symbolPrice (1/2) y = 1 := by
    cases y <;> norm_num [symbolPrice,show (1:ℝ)-1/2 = 1/2 by norm_num,
      log_div,log_inv,lnTwo.ne']
  simp only [lengthBits,h,sum_const,card_range,nsmul_eq_mul,mul_one]

theorem elementaryLog {u : ℝ} (lo : -(1/2) ≤ u) :
    u - 2*u^2 ≤ log (1+u) := by
  have pos : 0 < 1+u := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [log_inv] at h
  have le : (1+u)⁻¹ ≤ 1 - (u - 2*u^2) := by
    rw [inv_eq_one_div,div_le_iff₀ pos]
    nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1+2*u by linarith)]
  linarith

theorem priceBound (y : Bool) {d : ℝ} (hd : -(1/2) ≤ d) (hu : d ≤ 1/2) :
    symbolPrice ((1-d)/2) y * log 2 ≤
      log 2 - d*(if y then (-1:ℝ) else 1) + 2*d^2 := by
  unfold symbolPrice
  rw [div_mul_cancel₀ _ lnTwo.ne']
  cases y
  · change -log (1 - (1-d)/2) ≤ log 2 - d*1 + 2*d^2
    rw [show 1 - (1-d)/2 = (1+d)/2 by ring,log_div (by linarith) (by norm_num)]
    linarith [elementaryLog hd]
  · change -log ((1-d)/2) ≤ log 2 - d*(-1) + 2*d^2
    rw [log_div (by linarith) (by norm_num)]
    have low : -(1/2) ≤ -d := by linarith
    rw [sub_eq_add_neg 1 d]
    linarith [elementaryLog low]

theorem biasedLength (n : ℕ) (f : ℕ → Bool) {d : ℝ}
    (hd : -(1/2) ≤ d) (hu : d ≤ 1/2) :
    lengthBits n f ((1-d)/2) * log 2 ≤
      n * log 2 - d * drift n f + n * (2*d^2) := by
  unfold lengthBits drift
  rw [sum_mul]
  have h := sum_le_sum (s := range n) (fun i _ => priceBound (f i) hd hu)
  simpa only [sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    ← mul_sum] using h

#print axioms lnTwo
#print axioms fairLength
#print axioms elementaryLog
#print axioms priceBound
#print axioms biasedLength
end
end CutBounds

