import OwnerQuota
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

namespace SparseAudit.Marked
noncomputable section
open scoped Classical

variable {J A : Type} [DecidableEq J] [DecidableEq A] [Fintype A]
  (D : J → Finset A) (m n L : ℕ)

def proper (e : Row J A) : Prop := ∀ v, e.2 = some v → v ∈ D e.1

def states [Fintype J] : Finset (State J A) :=
  Finset.univ.filter fun x => Legal D m L x ∧ ∀ e ∈ x, proper D e

def pencil [Fintype J] (v : A) : Finset J := Finset.univ.filter fun j => v ∈ D j

theorem state_iff [Fintype J] {x : State J A} :
    x ∈ states D m L ↔ Legal D m L x ∧ ∀ e ∈ x, proper D e := by
  simp [states]

theorem substate [Fintype J] {x y : State J A} (hx : x ∈ states D m L)
    (sub : y ⊆ x) : y ∈ states D m L := by
  obtain ⟨legal,hp⟩ := (state_iff D m L).mp hx
  apply (state_iff D m L).mpr
  refine ⟨⟨legal.distinct.mono sub,(Finset.card_le_card sub).trans legal.size,?_⟩,
    fun e he => hp e (sub he)⟩
  intro i
  exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans (legal.cap i)

theorem empty_state [Fintype J] : ∅ ∈ states D m L := by
  apply (state_iff D m L).mpr
  exact ⟨⟨by simp,by simp,by simp [ordinary]⟩,by simp⟩

omit [Fintype A] in
theorem read_insert {x : State J A} {e : Row J A} (h : e ∉ x) (v : A) :
    readBit D (insert e x) v = if v ∈ D e.1 then !(readBit D x v) else readBit D x v := by
  unfold readBit
  rw [Finset.sum_insert h]
  by_cases hv : v ∈ D e.1
  · simp only [if_pos hv]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
    omega
  · simp [hv]

theorem distance_insert (geo : Sparse D m n L) {x : State J A} {e : Row J A}
    (h : e ∉ x) : dist D x (insert e x) ≤ 2*2^m := by
  have eq : Finset.univ.filter (fun v => v ∈ D e.1) = D e.1 := by ext; simp
  calc
    _ ≤ ∑ v, if v ∈ D e.1 then 1 else 0 := by
      apply Finset.sum_le_sum
      intro v _
      rw [read_insert D h]
      split_ifs <;> first | omega | contradiction
    _ ≤ 2*2^m := by
      rw [← Finset.sum_filter,eq]
      simpa using geo.width e.1

omit [DecidableEq J] in
theorem distance_swap (x y : State J A) : dist D x y = dist D y x := by
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> grind

omit [DecidableEq J] in
theorem distance_chain (x y z : State J A) :
    dist D x z ≤ dist D x y + dist D y z := by
  unfold dist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  split_ifs <;> first | omega | grind

theorem paid_image {B I : Type} [DecidableEq I] (U : Finset B) (X : Finset I)
    (w : I → ℚ) (f : B → I) (r : ℚ) (nn : ∀ i, 0 ≤ w i)
    (inj : Set.InjOn f (↑U : Set B))
    (hit : ∀ j ∈ U, f j ∈ X ∧ r ≤ w (f j)) :
    U.card * r ≤ ∑ i ∈ X, w i := by
  have sub : U.image f ⊆ X := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact (hit j hj).1
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => nn i))
  rw [Finset.sum_image inj]
  simpa using Finset.sum_le_sum (s := U) fun j hj => (hit j hj).2

end
end SparseAudit.Marked
