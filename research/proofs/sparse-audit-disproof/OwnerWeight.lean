import OwnedMasks
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/- A marked mask is an index paired with an optional address. The identities
   below even hold for sets with repeated first coordinates. Later eligibility
   rules may restrict the state set without changing the weight identities. -/
namespace SparseAudit.Marked
open SparseAudit.OwnedMasks
noncomputable section
abbrev Row (J A : Type) := J × Option A
abbrev State (J A : Type) := Finset (Row J A)

variable {J A : Type} [DecidableEq A] [DecidableEq J]
def count (x : State J A) (i : A) : ℕ :=
  ∑ e ∈ x, if e.2 = some i then 1 else 0

def ordinary (D : J → Finset A) (x : State J A) (i : A) : ℕ :=
  ∑ e ∈ x, if i ∈ D e.1 ∧ e.2 ≠ some i then 1 else 0

def scale (m : ℕ) : ℚ := (2:ℚ)^m

theorem scale_pos (m : ℕ) : 0 < scale m := by
  unfold scale
  positivity

def charge (D : J → Finset A) (m : ℕ) (x : State J A) (i : A) : ℚ :=
  2 ^ ordinary D x i / scale m

def tariff (D : J → Finset A) (m : ℕ) (x : State J A) : Option A → ℚ
  | none => 1
  | some i => restore (charge D m x i) (count x i)

def extra (D : J → Finset A) (x : State J A) (e : Row J A) (i : A) : ℕ :=
  if i ∈ D e.1 ∧ e.2 ≠ some i ∧ count x i ≠ 0 then 1 else 0

variable [Fintype A]

def impact (D : J → Finset A) (x : State J A) (e : Row J A) : ℕ :=
  ∑ i, extra D x e i

def weight (D : J → Finset A) (m : ℕ) (x : State J A) : ℚ :=
  (1 / scale m)^x.card * ∏ i, fee (charge D m x i) (count x i)

variable (D : J → Finset A) (m : ℕ) (x : State J A)

omit [DecidableEq J] [Fintype A] in
theorem charge_pos (i : A) : 0 < charge D m x i := by
  exact div_pos (by positivity) (scale_pos m)

omit [DecidableEq J] [Fintype A] in
theorem charge_le (i : A) (h : ordinary D x i ≤ m) :
    charge D m x i ≤ 1 := by
  apply (div_le_iff₀ (scale_pos m)).mpr
  rw [one_mul]
  exact pow_le_pow_right₀ (by decide : (1:ℚ) ≤ 2) h

omit [DecidableEq J] in
theorem weight_nn : 0 ≤ weight D m x := by
  have h := scale_pos m
  exact mul_nonneg (pow_nonneg (div_nonneg zero_le_one h.le) _) (Finset.prod_nonneg fun i _ =>
    fee_nonneg _ (charge_pos D m x i).le _)

omit [DecidableEq J] [Fintype A] in
theorem tariff_nn (v : Option A) : 0 ≤ tariff D m x v := by
  cases v with
  | none => exact zero_le_one
  | some i =>
    simp only [tariff,restore]
    split
    · exact (charge_pos D m x i).le
    · positivity

omit [Fintype A] in
theorem count_insert {e : Row J A} (fresh : e ∉ x) (i : A) :
    count (insert e x) i = count x i + if e.2 = some i then 1 else 0 := by
  rw [count, Finset.sum_insert fresh, add_comm, count]

omit [Fintype A] in
theorem ord_insert {e : Row J A} (fresh : e ∉ x) (i : A) :
    ordinary D (insert e x) i =
    ordinary D x i + if i ∈ D e.1 ∧ e.2 ≠ some i then 1 else 0 := by
  rw [ordinary, Finset.sum_insert fresh, add_comm, ordinary]

omit [Fintype A] in
theorem local_change {e : Row J A} (fresh : e ∉ x) (i : A) :
    fee (charge D m (insert e x) i) (count (insert e x) i) =
    (2:ℚ)^extra D x e i * (if e.2 = some i then tariff D m x (some i) else 1) *
      fee (charge D m x i) (count x i) := by
  rw [count_insert x fresh, charge, ord_insert D x fresh]
  by_cases own : e.2 = some i
  · simp [own,extra,tariff,one_restore,charge]
  by_cases inc : i ∈ D e.1
  · by_cases active : count x i = 0
    · simp [own,inc,extra,active,fee]
    · simp [own,inc,active,extra,fee,charge,pow_succ,div_eq_mul_inv]
      ring
  · simp [own,inc,extra,charge]

/-- Exact identity for an inserted marked index. Unlike a comparison of a
    single fee, this includes every affected owner of the old state. -/
theorem weight_insert {e : Row J A} (fresh : e ∉ x) :
    weight D m (insert e x) =
    (2:ℚ)^impact D x e * tariff D m x e.2 * weight D m x / scale m := by
  have coeff : (∏ i, if e.2 = some i then tariff D m x (some i) else 1) =
      tariff D m x e.2 := by
    cases ho : e.2 with
    | none => simp [tariff]
    | some v => simp [Finset.prod_ite_eq]
  unfold weight
  rw [Finset.card_insert_of_notMem fresh,pow_succ]
  simp_rw [local_change D m x fresh]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,coeff,
      Finset.prod_pow_eq_pow_sum]
  unfold impact
  simp only [div_eq_mul_inv]
  ring

omit [Fintype A] in
/-- Completion of an owner pair at a destination with ordinary count ≤ m. -/
theorem pair_tariff (i : A) (j : J) (fresh : (j,some i) ∉ x)
    (cap : ordinary D x i ≤ m) :
    tariff D m (insert (j,some i) x) (some i) * tariff D m x (some i)
      ≤ ((count x i:ℚ)+2) * ((count x i:ℚ)+1) := by
  have h : tariff D m x (some i) ≤ (count x i:ℚ)+1 := by
    simp only [tariff,restore]
    split
    · exact (charge_le D m x i cap).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
    · exact le_rfl
  have eq : tariff D m (insert (j,some i) x) (some i) = (count x i:ℚ)+2 := by
    simp [tariff,restore,count_insert x fresh]
    ring
  rw [eq]
  exact mul_le_mul_of_nonneg_left h (by positivity)

omit [DecidableEq J] [Fintype A] in
theorem saturated_tariff (i : A) (h : ordinary D x i = m) :
    tariff D m x (some i) = (count x i:ℚ)+1 := by
  simp only [tariff,restore,charge,h,scale,div_self (pow_ne_zero m (by decide : (2:ℚ) ≠ 0))]
  split
  · rename_i h0
    simp [h0]
  · exact rfl

#print axioms weight_insert
#print axioms pair_tariff
#print axioms saturated_tariff
end
end SparseAudit.Marked
