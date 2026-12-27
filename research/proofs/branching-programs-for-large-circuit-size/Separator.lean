import EdgeCode
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CutBounds
open Finset
set_option autoImplicit false
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  [AddCommGroup β]

def weigh (x : Word α) (f : α → β) := ∑ i, if x i then f i else 0

def bump (i : α) (f : α → β) (b : β) (j : α) := f j + if j = i then b else 0

omit [Fintype β] [DecidableEq β] in
theorem shifted (x : Word α) (f : α → β) (i : α) (b : β) :
    weigh x (bump i f b) = weigh x f + (if x i then b else 0) := by
  unfold weigh bump
  have h (j : α) :
      (if x j then f j + (if j = i then b else 0) else 0) =
      (if x j then f j else 0) + (if j = i then (if x i then b else 0) else 0) := by
    by_cases hj : j = i
    · subst j; cases x i <;> simp
    · simp [hj]
  simp_rw [h]
  rw [sum_add_distrib]
  simp

def clashes (x y : Word α) : Finset (α → β) :=
  univ.filter fun f : α → β => weigh x f = weigh y f

theorem pairPrice (x y : Word α) (h : x ≠ y) :
    (clashes (β := β) x y).card * Fintype.card β ≤ Fintype.card (α → β) := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! hn
    exact h (funext hn)
  let D := clashes (β := β) x y ×ˢ (univ : Finset β)
  have e : D.card ≤ (univ : Finset (α → β)).card := by
    apply card_le_card_of_injOn (fun p : (α → β) × β => bump i p.1 p.2)
    · intro p _
      exact mem_univ _
    · rintro ⟨f,b⟩ hf ⟨g,c⟩ hg eq
      have a := (mem_filter.mp (mem_product.mp hf).1).2
      have d := (mem_filter.mp (mem_product.mp hg).1).2
      change bump i f b = bump i g c at eq
      have ex := congrArg (weigh x) eq
      have ey := congrArg (weigh y) eq
      change weigh x f = weigh y f at a
      change weigh x g = weigh y g at d
      rw [shifted, shifted, a, d] at ex
      rw [shifted, shifted] at ey
      have bc : b = c := by
        cases hx : x i <;> cases hy : y i <;> simp [hx,hy] at hi ex ey
        · rw [ex] at ey
          exact add_left_cancel ey
        · rw [ey] at ex
          exact add_left_cancel ex
      subst c
      have fg : f = g := by
        funext j
        exact add_right_cancel (show f j + (if j = i then b else 0) =
          g j + (if j = i then b else 0) from congrFun eq j)
      rw [fg]
  simpa only [D,card_product,card_univ] using e

def spoiled (x : Word α) (F : Finset (Word α)) : Finset (α → β) :=
  F.biUnion (fun y => clashes x y)

theorem listPrice (x : Word α) (F : Finset (Word α)) (hx : x ∉ F)
    (light : 2 * F.card ≤ Fintype.card β) :
    2 * (spoiled (β := β) x F).card ≤ Fintype.card (α → β) := by
  let c := fun y => (clashes (β := β) x y).card
  have h : (spoiled (β := β) x F).card ≤ ∑ y ∈ F, c y := card_biUnion_le
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := β))
  calc
    _ ≤ 2 * (∑ y ∈ F, c y) * Fintype.card β :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = 2 * ∑ y ∈ F, c y * Fintype.card β := by rw [Nat.mul_assoc, sum_mul]
    _ ≤ 2 * ∑ _y ∈ F, Fintype.card (α → β) := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro y hy
      exact pairPrice x y (by intro e; rw [←e] at hy; exact hx hy)
    _ = (2 * F.card) * Fintype.card (α → β) := by
      rw [sum_const_nat (fun _ _ => rfl), Nat.mul_assoc]
    _ ≤ _ := by rw [Nat.mul_comm (Fintype.card (α → β))]; exact Nat.mul_le_mul_right _ light

#print axioms shifted
#print axioms pairPrice
#print axioms listPrice
end CutBounds
