import Mathlib.Data.Finset.Card

namespace SparseAudit

/-- At a target, each protected point rules out at most its joining line.
If there are more available lines than protected points, a line survives. -/
theorem unblocked_line {P L : Type*} [DecidableEq L]
    (pencil : Finset L) (protectedPoints : Finset P) (joining : P → L)
    (h : protectedPoints.card < pencil.card) :
    ∃ line ∈ pencil, ∀ y ∈ protectedPoints, joining y ≠ line := by
  have ht : (protectedPoints.image joining).card < pencil.card :=
    lt_of_le_of_lt Finset.card_image_le h
  obtain ⟨l, hl, hmiss⟩ := Finset.exists_mem_notMem_of_card_lt_card ht
  exact ⟨l, hl, fun y hy e => hmiss (e ▸ Finset.mem_image_of_mem joining hy)⟩

#print axioms unblocked_line
end SparseAudit

