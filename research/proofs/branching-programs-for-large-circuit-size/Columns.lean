import BinaryLog

namespace CutBounds
open Real
set_option autoImplicit false
noncomputable section

def columnWidth (a : ℝ) := ⌈2 * binaryLog a⌉₊
def partLimit (a : ℝ) := a - 7 * binaryLog a

variable {a : ℝ}

theorem tameLog (large : (2:ℝ)^48 ≤ a) : 0 ≤ binaryLog a ∧ binaryLog a ≤ a/32 := by
  have top := tangentLog 48 large
  have one : 1 ≤ a := (by norm_num : (1:ℝ) ≤ 2^48).trans large
  refine ⟨div_nonneg (log_nonneg one) lnTwo.le,?_⟩
  norm_num at top large
  linarith

theorem payCut (large : (2:ℝ)^48 ≤ a) :
    (1061+113*binaryLog a)*(4*log 2) ≤ a^(1/3:ℝ) := by
  let c := a^(1/3:ℝ)
  have pos := (by norm_num : (0:ℝ)<2^48).trans_le large
  have low : (2:ℝ)^16 ≤ c := by
    have h := rpow_le_rpow (by positivity : (0:ℝ) ≤ 2^48) large
      (by norm_num : (0:ℝ) ≤ 1/3)
    have e : ((2:ℝ)^48)^(1/3:ℝ) = (2:ℝ)^16 := by
      rw [show (2:ℝ)^48 = ((2:ℝ)^16)^3 by ring]
      simpa only [Nat.cast_ofNat,one_div] using
        Real.pow_rpow_inv_natCast (show (0:ℝ) ≤ 2^16 by positivity) (by decide : (3:ℕ) ≠ 0)
    exact e.symm.le.trans h
  have eq : binaryLog c = binaryLog a / 3 := by
    unfold c binaryLog
    rw [log_rpow pos]
    ring
  have up := tangentLog 16 low
  rw [eq] at up
  norm_num at up low
  have b := (tameLog large).1
  change _ ≤ c
  linarith [mul_le_mul_of_nonneg_left logTwoBounds.2
    (show 0 ≤ 1061+113*binaryLog a by positivity)]

theorem twiceLogExp (ha : 0 < a) (k : ℕ) :
    (2:ℝ) ^ ((k:ℝ) * binaryLog a) = a^k := by
  rw [mul_comm,rpow_mul_natCast (by norm_num),binaryInverse ha]

theorem columnEstimates (large : (2:ℝ)^48 ≤ a) :
    (columnWidth a:ℝ) ≤ a ∧ a^2 ≤ ((2^columnWidth a : ℕ):ℝ) ∧
      ((2^columnWidth a : ℕ):ℝ) ≤ 2*a^2 := by
  have ha : 0 < a := (by norm_num : (0:ℝ)<2^48).trans_le large
  obtain ⟨b,u⟩ := tameLog large
  have dlo : 2*binaryLog a ≤ (columnWidth a:ℝ) := Nat.le_ceil _
  have dhi : (columnWidth a:ℝ) < 2*binaryLog a+1 := Nat.ceil_lt_add_one (by positivity)
  have eq : (2:ℝ)^(2*binaryLog a) = a^2 := by simpa using twiceLogExp ha 2
  have l := rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) dlo
  have h := rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) dhi.le
  rw [rpow_natCast,eq] at l
  rw [rpow_natCast,rpow_add (by norm_num),eq,rpow_one,mul_comm] at h
  have h2 : 2 ≤ a := le_trans (by norm_num : (2:ℝ) ≤ 2^48) large
  push_cast
  exact ⟨by linarith,l,h⟩

theorem scaleCharges {s : ℕ} (hs : 0 < s) (large : (2:ℝ)^48 ≤ scaleOf s) :
    (scaleOf s)^3 ≤ (s:ℝ) ∧
    (2:ℝ)^partLimit (scaleOf s) * (scaleOf s)^7 = s := by
  let x := scaleOf s
  have pos : 0 < x := (by norm_num : (0:ℝ)<2^48).trans_le large
  have u : binaryLog x ≤ x/32 := (tameLog large).2
  have raw : (2:ℝ)^x = s := binaryInverse (by exact_mod_cast hs : (0:ℝ)<s)
  constructor
  · change x^3 ≤ (s:ℝ)
    rw [← twiceLogExp pos 3]
    apply le_trans _ raw.le
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    norm_num
    linarith
  change (2:ℝ)^(x-7*binaryLog x) * x^7 = s
  rw [← twiceLogExp pos 7,← rpow_add (by norm_num : (0:ℝ)<2)]
  norm_num
  exact raw

#print axioms tameLog
#print axioms payCut
#print axioms twiceLogExp
#print axioms columnEstimates
#print axioms scaleCharges
end
end CutBounds

