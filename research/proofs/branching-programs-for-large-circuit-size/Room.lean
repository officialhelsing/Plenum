import Capacity

namespace CutBounds
open Real
set_option autoImplicit false
noncomputable section

variable {n s t d : ℕ} {a b : ℝ}

theorem excessCharge (ha : 0 < a) (hb : 0 ≤ b)
    (ample : a/2 ≤ a-7*b-2) (fit : (t:ℝ) ≤ 2*s*a) :
    spill t a (a-7*b) ≤ (s:ℝ)*(56*b+16) := by
  unfold spill
  rw [div_le_iff₀ (lt_of_lt_of_le (half_pos ha) ample)]
  linarith [mul_le_mul_of_nonneg_right fit (show 0 ≤ 7*b+2 by positivity),
    mul_le_mul_of_nonneg_left ample (show 0 ≤ (s:ℝ)*(56*b+16) by positivity)]

theorem totalLoss (ha : 6 ≤ a) (hb : 0 ≤ b)
    (ample : a/2 ≤ a-7*b-2)
    (width : a*(n:ℝ) ≤ s) (poly : a^3 ≤ s)
    (fit : (t:ℝ) ≤ 2*s*a)
    (qlo : a^2 ≤ ((2^d : ℕ):ℝ)) (qhi : ((2^d : ℕ):ℝ) ≤ 2*a^2)
    (power : (2:ℝ)^(a-7*b) * a^7 ≤ s) :
    lookupLoss n t d a (a-7*b) ≤ (s:ℝ)*(38+56*b) := by
  have pos : 0 < a := by linarith
  have tiny : a ≤ (s:ℝ) := by
    exact (show a ≤ a^3 by nlinarith [mul_nonneg (sub_nonneg.mpr
      (show 1 ≤ a^2 by nlinarith)) pos.le]).trans poly
  have col : a * ((2^d : ℕ):ℝ) ≤ 2*s := by
    linarith [mul_le_mul_of_nonneg_left qhi pos.le]
  have r := rowIndexCharge pos fit qlo
  have c := bookCharge ha (by linarith : 2 < a-7*b) (by linarith) qhi power
  have e := excessCharge pos hb ample fit
  unfold lookupLoss overhead
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith

theorem roomTest (hs : 0 < s) (ha : 6 ≤ a) (hb : 0 ≤ b)
    (ample : a/2 ≤ a-7*b-2) (spare : 15+b ≤ a)
    (width : a*(n:ℝ) ≤ s) (poly : a^3 ≤ s)
    (base : (s:ℝ)*a ≤ t) (fit : (t:ℝ) ≤ s*(a+15+b))
    (qlo : a^2 ≤ ((2^d : ℕ):ℝ)) (qhi : ((2^d : ℕ):ℝ) ≤ 2*a^2)
    (power : (2:ℝ)^(a-7*b) * a^7 ≤ s)
    (pay : (1061+113*b)*(4*log 2) ≤ a^(1/3:ℝ)) :
    t - saved t (t*a^(-(1/3:ℝ))) + 2*lookupLoss n t d a (a-7*b) +
      (routePrice n+6:ℝ)*a ≤ s*a := by
  have pos : 0 < a := by linarith
  have tiny : a ≤ (s:ℝ) := by
    exact (show a ≤ a^3 by nlinarith [mul_nonneg (sub_nonneg.mpr
      (show 1 ≤ a^2 by nlinarith)) pos.le]).trans poly
  have h : (t:ℝ) ≤ 2*s*a := by
    linarith [mul_le_mul_of_nonneg_left spare (Nat.cast_nonneg (α := ℝ) s)]
  have c := totalLoss ha hb ample width poly h qlo qhi power
  have e := savedCapacity hs pos base pay
  unfold routePrice
  push_cast
  linarith

#print axioms excessCharge
#print axioms totalLoss
#print axioms roomTest
end
end CutBounds

