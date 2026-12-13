import TagCode
import Rescale

/- Match a small intermediate panel after choosing an evaluation fiber. -/
namespace SparseAudit.RoutedTags
open Finset Visible ExactRepair
open scoped Classical
noncomputable section

variable {I E F X L : Type} [Fintype I] [Fintype E] [Fintype F] [Fintype X]
variable {Q d t c k : ℕ}

/-- The same intermediate family of labels works for each request.
    Its reading map need not be injective. -/
def LocalEdits (w : L → Bits X) (t c : ℕ) : Prop :=
  ∀ B : Finset X, B.card ≤ t → ∀ x ∈ B, HasEdit w B x c

/-- The address i contributes only in its value class. -/
def region (value : E → I → F) (pos : E → I → X) (w : L → Bits X)
    (r : E × F) (l : L) : Bits I :=
  fun i => if value r.1 i = r.2 then w l (pos r.1 i) else false

theorem mismatch {A : Type} [Fintype A] (x y : Bits A) :
    distance x y = (univ.filter (fun i => x i ≠ y i)).card := by
  unfold distance
  have h (i : A) : (if x i=y i then (0:ℕ) else 1) =
      if x i ≠ y i then 1 else 0 := by by_cases e : x i=y i <;> simp [e]
  simp only [h,sum_boole,Nat.cast_id]

omit [Fintype E] [Fintype F] in
theorem expand (value : E → I → F) (pos : E → I → X)
    (sep : ∀ e i j, value e i=value e j → pos e i=pos e j → i=j)
    (w : L → Bits X) (r : E × F) (x y : L) :
    distance (region value pos w r x) (region value pos w r y) ≤ distance (w x) (w y) := by
  rw [mismatch,mismatch]
  have atR (i : I) (bad : region value pos w r x i ≠ region value pos w r y i) :
      value r.1 i = r.2 ∧ w x (pos r.1 i) ≠ w y (pos r.1 i) := by
    by_cases h : value r.1 i = r.2
    · exact ⟨h,by simpa [region,h] using bad⟩
    · simp [region,h] at bad
  apply card_le_card_of_injOn (pos r.1)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(atR i (mem_filter.mp hi).2).2⟩
  · intro i hi j hj eq
    exact sep _ _ _ ((atR i (mem_filter.mp hi).2).1.trans
      (atR j (mem_filter.mp hj).2).1.symm) eq

omit [Fintype F] in
theorem route (value : E → I → F) (pos : E → I → X)
    (sep : ∀ e i j, value e i=value e j → pos e i=pos e j → i=j)
    (collide : ∀ i j, i ≠ j → (univ.filter (fun e => value e i=value e j)).card ≤ d)
    (space : (Q-1)*d < Fintype.card E * t)
    (w : L → Bits X) (ed : LocalEdits w t c) :
    Routed (region value pos w) Q c := by
  intro P hp i hi
  let hit := fun j e => if value e j=value e i then (1:ℕ) else 0
  have bound (j) (hj : j ∈ P.erase i) : (∑ e, hit j e) ≤ d := by
    simpa [hit,sum_boole] using collide j i (mem_erase.mp hj).1
  have room : (P.erase i).card * d < (univ : Finset E).card * t := by
    rw [card_univ,card_erase_of_mem hi]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right d (by omega)) space
  obtain ⟨e,_,few⟩ := Rescale.route (P.erase i) univ hit bound room
  let S := (P.erase i).filter (fun j => value e j = value e i)
  have hs : S.card < t := by
    unfold hit at few
    simpa [S,sum_boole] using few
  let B := insert (pos e i) (S.image (pos e))
  have hb : B.card ≤ t := by
    exact (card_insert_le _ _).trans (Nat.succ_le_of_lt (lt_of_le_of_lt card_image_le hs))
  obtain ⟨f,inv,edits⟩ := ed B hb (pos e i) (mem_insert_self _ _)
  refine ⟨(e,value e i),f,inv,fun l => ?_⟩
  obtain ⟨flip,fix,cost⟩ := edits l
  refine ⟨by simpa [region] using flip,?_,(expand value pos sep w _ _ _).trans cost⟩
  intro j hj ne
  by_cases on : value e j=value e i
  · have present : j ∈ S := mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hj⟩,on⟩
    have eq := fix (pos e j) (mem_insert_of_mem (mem_image_of_mem _ present))
      (fun same => ne (sep _ _ _ on same))
    simpa [region,on] using eq
  · simp [region,on]

theorem assemble [Fintype L] [Nonempty L]
    (value : E → I → F) (pos : E → I → X)
    (sep : ∀ e i j, value e i=value e j → pos e i=pos e j → i=j)
    (collide : ∀ i j, i ≠ j → (univ.filter (fun e => value e i=value e j)).card ≤ d)
    (space : (Q-1)*d < Fintype.card E * t)
    (w : L → Bits X) (ed : LocalEdits w t c)
    (labels : Fintype.card L ≤ 2^k) (room : c+k ≤ Q) (roomTag : 1+k ≤ Q) :
    Family (Address I (E × F) (Fin (8*Q))) Q (8*Q*Fintype.card (E × F)) :=
  TagCode.tagged _ (route value pos sep collide space w ed) labels room roomTag

#print axioms route
#print axioms assemble
-- extension point
end
end SparseAudit.RoutedTags

