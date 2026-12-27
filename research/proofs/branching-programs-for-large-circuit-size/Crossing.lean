import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CutBounds
open Finset
set_option autoImplicit false

variable {α : Type} [DecidableEq α]

theorem exceptionBound (I P Q U : Finset α) (r g : ℕ) (sub : I ⊆ U)
    (mixed : (I ∩ Q).card ≤ r) (absent : (U \ (P ∪ Q)).card ≤ g) :
    (I \ P).card ≤ r + g := by
  have h : I \ P ⊆ (I ∩ Q) ∪ (U \ (P ∪ Q)) := by
    intro x hx
    obtain ⟨hi,hp⟩ := mem_sdiff.mp hx
    by_cases hq : x ∈ Q
    · exact mem_union_left _ (mem_inter.mpr ⟨hi,hq⟩)
    · exact mem_union_right _ (mem_sdiff.mpr
        ⟨sub hi, fun h => (mem_union.mp h).elim hp hq⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add mixed absent))

theorem atVertex (I J P Q U : Finset α) (r g : ℕ)
    (hi : I ⊆ U) (hp : P ⊆ U)
    (fwd : (I ∩ Q).card ≤ r) (rev : (P ∩ J).card ≤ r)
    (actual : (U \ (I ∪ J)).card ≤ g)
    (anchor : (U \ (P ∪ Q)).card ≤ g) :
    (I \ P).card ≤ r + g ∧ (J ∩ P).card ≤ r ∧ (P \ I).card ≤ r + g := by
  rw [inter_comm J P]
  exact ⟨exceptionBound I P Q U r g hi fwd anchor, rev,
    exceptionBound P I J U r g hp rev actual⟩

def merge (P : Finset α) (x y : α → Bool) (i : α) := if i ∈ P then x i else y i

/-- Values on the exceptional sites suffice for joint consistency.
The two lists of queries may differ in order or repeat positions. -/
theorem joined (I J P : Finset α) (x y : α → Bool)
    (pins : ∀ i ∈ (I \ P) ∪ (J ∩ P), x i = y i) :
    (∀ i ∈ I, merge P x y i = x i) ∧ (∀ i ∈ J, merge P x y i = y i) := by
  constructor
  · intro i hi
    by_cases h : i ∈ P
    · simp [merge, h]
    · simp only [merge, if_neg h]
      exact (pins _ (mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩))).symm
  · intro i hi
    by_cases h : i ∈ P
    · simp only [merge, if_pos h]
      exact pins _ (mem_union_right _ (mem_inter.mpr ⟨hi,h⟩))
    · simp [merge, h]

theorem edgeGap (P Q I J : Finset α) (r g : ℕ)
    (src : (I \ P).card ≤ r + g) (hop : (J \ I).card ≤ 1)
    (dst : (Q \ J).card ≤ r + g) : (Q \ P).card ≤ 2*(r+g)+1 := by
  have h : Q \ P ⊆ (Q \ J) ∪ (J \ I) ∪ (I \ P) := by
    intro x hx
    simp only [mem_union, mem_sdiff] at *
    by_cases j : x ∈ J
    · by_cases i : x ∈ I
      · exact Or.inr ⟨i,hx.2⟩
      · exact Or.inl (Or.inr ⟨j,i⟩)
    · exact Or.inl (Or.inl ⟨hx.1,j⟩)
  have h1 := card_le_card h
  have h2 := card_union_le ((Q \ J) ∪ (J \ I)) (I \ P)
  have h3 := card_union_le (Q \ J) (J \ I)
  omega

theorem switchEdge (label : ℕ → Bool) (n : ℕ)
    (first : label 0 = false) (last : label n = true) :
    ∃ i < n, label i = false ∧ label (i+1) = true := by
  induction n with
  | zero => simp [first] at last
  | succ n ih =>
    cases h : label n with
    | false => exact ⟨n, Nat.lt_succ_self _, h, last⟩
    | true =>
      obtain ⟨i,hi,hf,ht⟩ := ih h
      exact ⟨i,Nat.lt_succ_of_lt hi,hf,ht⟩

#print axioms exceptionBound
#print axioms atVertex
#print axioms joined
#print axioms edgeGap
#print axioms switchEdge
end CutBounds
