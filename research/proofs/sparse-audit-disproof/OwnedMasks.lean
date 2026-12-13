import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SparseAudit.OwnedMasks

/-- Factorial over rationals. -/
def fac : ℕ → ℚ
  | 0 => 1
  | j+1 => (j+1 : ℚ) * fac j

theorem fac_pos (j : ℕ) : 0 < fac j := by
  induction j with
  | zero => exact one_pos
  | succ j ih =>
    have h : (0:ℚ) ≤ j := Nat.cast_nonneg j
    exact mul_pos (by linarith) ih

/-- z = 2^d / q. Only active owners carry the activation factor. -/
def fee (z : ℚ) (j : ℕ) : ℚ := if j = 0 then 1 else fac j * z
def restore (z : ℚ) (j : ℕ) : ℚ := if j = 0 then z else (j:ℚ)+1

theorem fee_nonneg (z : ℚ) (hz : 0 ≤ z) (j : ℕ) : 0 ≤ fee z j := by
  unfold fee
  split
  · exact zero_le_one
  · exact mul_nonneg (fac_pos _).le hz

/-- Restoring a single owned mask, including the case of an absent owner. -/
theorem one_restore (z : ℚ) (j : ℕ) :
    fee z (j+1) = restore z j * fee z j := by
  cases j with
  | zero => simp [fee, restore, fac]
  | succ j =>
    simp only [fee, restore, Nat.succ_ne_zero, if_false, fac, Nat.cast_succ]
    ring

/-- At saturation the first activation has the same multiplier as later ones. -/
theorem saturated (m j : ℕ) :
    fee ((2:ℚ)^m/2^m) (j+1) = ((j:ℚ)+1) * fee ((2:ℚ)^m/2^m) j := by
  rw [one_restore, div_self (pow_ne_zero m (by decide : (2:ℚ) ≠ 0))]
  cases j <;> simp [restore]

/-- The loss from a possibly disappearing owner is harmless for a pair.
    Cancel one factor with the source count appearing in deletion probability. -/
theorem pair_restore (z : ℚ) (hz : 0 ≤ z) (hz' : z ≤ 1) (j : ℕ) :
    fee z (j+2) / ((j:ℚ)+2) ≤ ((j:ℚ)+1) * fee z j := by
  have hn : (0:ℚ) ≤ j := Nat.cast_nonneg j
  have hs : restore z j ≤ (j:ℚ)+1 := by
    cases j with
    | zero => simpa [restore] using hz'
    | succ j => simp [restore]
  have ht : restore z (j+1) = (j:ℚ)+2 := by
    simp only [restore, Nat.succ_ne_zero, if_false, Nat.cast_succ]
    ring
  rw [one_restore z (j+1), ht, one_restore z j, mul_div_cancel_left₀ _ (by linarith : (j:ℚ)+2 ≠ 0)]
  exact mul_le_mul_of_nonneg_right hs (fee_nonneg z hz j)

/-- The extra factor at other owners as a function of aggregate changes. -/
theorem unchanged_owners {I : Type*} (s : Finset I) (c d Δ : I → ℕ)
    (q : ℚ) (hc : ∀ i ∈ s, c i ≠ 0) :
    (∏ i ∈ s, fee ((2:ℚ)^(d i+Δ i)/q) (c i)) =
    2^(∑ i ∈ s, Δ i) * ∏ i ∈ s, fee ((2:ℚ)^(d i)/q) (c i) := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [fee, if_neg (hc i hi), pow_add, div_eq_mul_inv]
  ring

/-- Sum over all possible restored owners in (5). -/
theorem owner_budget {I : Type*} [Fintype I] (c : I → ℕ) (z : I → ℚ)
    (L q : ℚ) (hz : ∀ i, 0 ≤ z i)
    (occ : (∑ i, (c i : ℚ)) ≤ L) (charge : ∑ i, z i ≤ 2*q) :
    ∑ i, restore (z i) (c i) ≤ 2*L+2*q := by
  have bound (i : I) : restore (z i) (c i) ≤ 2*(c i:ℚ)+z i := by
    cases h : c i with
    | zero => simp [restore]
    | succ j =>
      have nn : (0:ℚ) ≤ j := Nat.cast_nonneg j
      simp only [restore, Nat.succ_ne_zero, if_false, Nat.cast_succ]
      linarith [hz i]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => bound i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  linarith

/-- Weighted incoming bounds multiply even when the intermediate states
    have very different multiplicities. -/
theorem compose {X : Type*} [Fintype X] (w : X → ℚ) (T U : X → X → ℚ)
    (B₁ B₂ : ℚ) (nn : 0 ≤ B₁) (hu : ∀ y z, 0 ≤ U y z)
    (left : ∀ y, ∑ x, w x * T x y ≤ B₁ * w y)
    (right : ∀ z, ∑ y, w y * U y z ≤ B₂ * w z) (z : X) :
    ∑ x, w x * (∑ y, T x y * U y z) ≤ B₁ * B₂ * w z := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ y, B₁ * w y * U y z := by
      apply Finset.sum_le_sum
      intro y _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (left y) (hu y z)
    _ = B₁ * (∑ y, w y * U y z) := by simp_rw [mul_assoc, Finset.mul_sum]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (right z) nn

/-- Exact finite matrix formulation of the conversion to partial matching. -/
theorem symmetric_bounds {X : Type*} [Fintype X] (T : X → X → ℚ) (a : ℚ)
    (ha : 0 ≤ a) (nn : ∀ i j, 0 ≤ T i j)
    (rows : ∀ i, ∑ j, T i j = 1) (cols : ∀ i, ∑ j, T j i ≤ a) (i : X) :
    1/(a+1) ≤ (∑ j, (T i j + T j i)/(a+1)) ∧
      (∑ j, (T i j + T j i)/(a+1)) ≤ 1 := by
  have hp : 0 < a+1 := by linarith
  have h : (∑ j, (T i j + T j i)/(a+1)) = (1 + ∑ j, T j i)/(a+1) := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, rows]
  have nc : 0 ≤ ∑ j, T j i := Finset.sum_nonneg fun j _ => nn j i
  rw [h]
  constructor
  · exact div_le_div_of_nonneg_right (by linarith) hp.le
  · rw [div_le_iff₀ hp]
    linarith [cols i]

#print axioms one_restore
#print axioms saturated
#print axioms pair_restore
#print axioms unchanged_owners
#print axioms owner_budget
#print axioms compose
#print axioms symmetric_bounds
end SparseAudit.OwnedMasks
