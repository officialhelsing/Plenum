import Room

namespace CutBounds
open Real
set_option autoImplicit false
noncomputable section

def binaryLog (x : ℝ) := log x / log 2

theorem logTwoBounds : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at h
  constructor
  · norm_num at h
    linarith
  · linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem binaryMono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    binaryLog x ≤ binaryLog y :=
  div_le_div_of_nonneg_right (log_le_log hx h) lnTwo.le

theorem binaryPower (n : ℕ) : binaryLog ((2:ℝ)^n) = n := by
  rw [binaryLog,log_pow,mul_div_cancel_right₀ _ lnTwo.ne']

theorem binaryInverse {x : ℝ} (hx : 0 < x) : (2:ℝ)^binaryLog x = x := by
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),binaryLog,mul_div_cancel₀ _ lnTwo.ne',exp_log hx]

theorem binaryProduct {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    binaryLog (x*y) = binaryLog x + binaryLog y := by
  simp only [binaryLog,log_mul hx.ne' hy.ne',add_div]

theorem binaryDouble {x : ℝ} (hx : 0 < x) : binaryLog (2*x) = 1 + binaryLog x := by
  rw [binaryProduct (by norm_num) hx]
  simp only [binaryLog,div_self lnTwo.ne']

theorem binaryCeiling (m : ℕ) (hm : 0 < m) :
    binaryLog m ≤ bitsUsed m ∧ (bitsUsed m:ℝ) ≤ binaryLog m + 1 := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  constructor
  · rw [← binaryPower (bitsUsed m)]
    exact binaryMono hp (by exact_mod_cast bitsCover m)
  · by_cases h : m = 1
    · subst m
      have eq : bitsUsed 1 ≤ 0 := Nat.clog_le_of_le_pow (by simp)
      simp [Nat.eq_zero_of_le_zero eq,binaryLog]
    have h1 : 1 < m := by omega
    have b : ((2:ℝ)^(bitsUsed m).pred) ≤ m := by
      exact_mod_cast (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h1).le
    have e := binaryMono (by positivity) b
    rw [binaryPower] at e
    have k : (bitsUsed m:ℝ) ≤ ((bitsUsed m).pred:ℝ)+1 := by
      exact_mod_cast (show bitsUsed m ≤ (bitsUsed m).pred+1 by rw [Nat.pred_eq_sub_one];omega)
    linarith

theorem tangentLog {x : ℝ} (k : ℕ) (hx : (2:ℝ)^k ≤ x) :
    binaryLog x ≤ (k:ℝ) + 2*(x/2^k - 1) := by
  have p : (0:ℝ) < 2^k := by positivity
  have h : 1 ≤ x/2^k := (le_div_iff₀ p).mpr (by simpa using hx)
  have e := log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one h)
  rw [log_div (p.trans_le hx).ne' p.ne',log_pow] at e
  rw [binaryLog,div_le_iff₀ lnTwo]
  linarith [mul_le_mul_of_nonneg_left logTwoBounds.1 (sub_nonneg.mpr h)]

#print axioms logTwoBounds
#print axioms binaryMono
#print axioms binaryPower
#print axioms binaryInverse
#print axioms binaryProduct
#print axioms binaryDouble
#print axioms binaryCeiling
#print axioms tangentLog
end
end CutBounds

