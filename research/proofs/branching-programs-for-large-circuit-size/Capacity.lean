import UniformCut

namespace CutBounds
open Real
set_option autoImplicit false
noncomputable section

variable {s t d : ℕ} {a b L : ℝ}

/-- Size in bits of the occupied row index set, including an incomplete row. -/
theorem rowIndexCharge (ha : 0 < a) (fit : (t:ℝ) ≤ 2*s*a)
    (cols : a^2 ≤ ((2^d : ℕ):ℝ)) :
    a * rowsNeeded t (2^d) ≤ 2*s+a := by
  let q : ℕ := 2^d
  have h : rowsNeeded t q*q ≤ t+q :=
    (Nat.div_mul_le_self (t+q-1) q).trans (Nat.sub_le _ _)
  have h' : (rowsNeeded t q:ℝ)*q ≤ (t:ℝ)+q := by exact_mod_cast h
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < q)
  have e : a^2 ≤ (q:ℝ) := cols
  change a * rowsNeeded t q * (q:ℝ) ≤ _
  linarith [mul_le_mul_of_nonneg_left h' ha.le, mul_le_mul_of_nonneg_right fit ha.le,
    mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) s)]

theorem bookCharge (ha : 6 ≤ a) (hl : 2 < L) (le : L ≤ a)
    (cols : ((2^d : ℕ):ℝ) ≤ 2*a^2)
    (pow : (2:ℝ)^L * a^7 ≤ s) :
    a * bookCost (2^d) ⌈3*L⌉₊ L ≤ s := by
  have pos : 0 < a := by linarith
  have width : (⌈3*L⌉₊:ℝ) ≤ 4*a := by
    have e := Nat.ceil_lt_add_one (by linarith : 0 ≤ 3*L)
    linarith
  have rounded : (bookCost (2^d) ⌈3*L⌉₊ L:ℝ) ≤
      ((2^d : ℕ):ℝ)*(⌈3*L⌉₊:ℝ)^2*(2:ℝ)^L :=
    Nat.floor_le (by positivity)
  calc
    _ ≤ a * (((2^d : ℕ):ℝ)*(⌈3*L⌉₊:ℝ)^2*(2:ℝ)^L) :=
      mul_le_mul_of_nonneg_left rounded pos.le
    _ ≤ a * (2*a^2*(4*a)^2*(2:ℝ)^L) := by gcongr
    _ = (2:ℝ)^L * a^5 * 32 := by ring
    _ ≤ (2:ℝ)^L * a^5 * a^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    _ = (2:ℝ)^L * a^7 := by ring
    _ ≤ _ := pow

theorem savedCapacity (hs : 0 < s) (ha : 0 < a)
    (base : (s:ℝ)*a ≤ t) (pay : (1061 + 113*b)*(4*log 2) ≤ a^(1/3:ℝ)) :
    (s:ℝ)*(1061 + 113*b) ≤ saved t (t*a^(-(1/3:ℝ))) := by
  let c := a^(1/3:ℝ)
  have cube : c^3 = a := by
    simpa [c,one_div] using Real.rpow_inv_natCast_pow ha.le (by decide : (3:ℕ) ≠ 0)
  have h : 0 < c := by unfold c; positivity
  have hp : 0 < (t:ℝ) := lt_of_lt_of_le (by positivity) base
  have scale : (s:ℝ)*(1061+113*b)*(4*log 2)*c^2 ≤ (t:ℝ) := calc
    _ ≤ s*c*c^2 := by
      rw [mul_assoc (s:ℝ) (1061+113*b)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pay (by positivity))
        (by positivity)
    _ = (s:ℝ)*a := by rw [← cube]; ring
    _ ≤ _ := base
  unfold saved
  rw [Real.rpow_neg ha.le]
  change _ ≤ ((t:ℝ)*c⁻¹)^2 / _
  rw [le_div_iff₀ (by have := lnTwo; positivity : 0 < 4*(t:ℝ)*log 2)]
  field_simp
  linarith [mul_le_mul_of_nonneg_right scale hp.le]

#print axioms rowIndexCharge
#print axioms bookCharge
#print axioms savedCapacity
end
end CutBounds

