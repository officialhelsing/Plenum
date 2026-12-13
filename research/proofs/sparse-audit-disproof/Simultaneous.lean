import CommonSample
import TwoDesigns
import Mathlib.Order.Interval.Finset.Nat

namespace SparseAudit.Blocks
open Finset Assign Sizes Marked
open scoped Classical
noncomputable section

variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D] {n m L t : ℕ}

local instance dec : DecidableEq (Paint A B D) := fun _ _ => Classical.propDecidable _

theorem exists_paint [Nonempty D] (p : Params n m L t) (hm : m=n*n)
    (addr : Fintype.card A = (2^m)^2) (blocks : 2*Fintype.card B = 2^m)
    (colors : Fintype.card D = 2*2^m) :
    ∃ w : Paint A B D, Sparse (masks w) m n L ∧
      ∀ x y, y ≠ x → (pencil (masks w) x ∩ pencil (masks w) y).card ≤ m := by
  have idx : Fintype.card (B × D) = (2^m)^2 := by
    rw [Fintype.card_prod,colors,← mul_assoc,mul_comm _ 2,blocks,sq]
  let U := (univ : Finset (B × D)).biUnion (rowEvent A m)
  let V := (univ.offDiag : Finset (A × A)).biUnion (pairEvent B D m)
  let W : Finset (Paint A B D) := (Icc 1 L).biUnion fun a =>
    (Icc 1 ((2^m)^2)).biUnion (batches n a)
  have u : Small U ((2^m)^4) := by
    refine union_bound _ (rowEvent A m) _ ?_
    intro j _
    rw [card_univ,idx,← pow_add]
    exact single_row p addr colors j
  have v : Small V ((2^m)^4) := by
    refine union_bound (univ.offDiag : Finset (A × A)) (pairEvent B D m) _ ?_
    rintro ⟨x,y⟩ hx
    apply weaker _ (single_pair p blocks colors x y (Ne.symm (mem_offDiag.mp hx).2.2))
    have le := card_le_univ (univ.offDiag : Finset (A × A))
    rw [Fintype.card_prod,addr,← pow_add] at le
    apply le_trans (Nat.mul_le_mul_left _ le)
    rw [← pow_add]
  have small : L ≤ (2^m)^2 := (basic p).2.1.trans (by
    rw [sq]
    exact Nat.le_mul_of_pos_right _ (by positivity))
  have w : Small W ((2^m)^4) := by
    unfold W
    refine union_bound (Icc 1 L) (fun a => (Icc 1 ((2^m)^2)).biUnion
      (batches (A:=A) (B:=B) (D:=D) n a)) _ ?_
    intro a ha
    refine union_bound _ (batches (A:=A) (B:=B) (D:=D) n a) _ ?_
    intro c hc
    obtain ⟨a1,al⟩ := mem_Icc.mp ha
    apply weaker _ (batches_bound p hm colors addr idx a1 (mem_Icc.mp hc).1 al)
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small))
    rw [← pow_add,← pow_add]
  have hn := p.large
  have high := p.enough
  have big : 3 < (2^m)^4 := by
    rw [← pow_mul]
    exact lt_of_lt_of_le (by decide : 3 < 2^2) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨z,rows,pairs,cells⟩ := outside_three U V W _ big u v w
  refine ⟨z,⟨?_,?_⟩,?_⟩
  · intro j
    by_contra! bad
    apply rows
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr
      ⟨mem_univ _,by rw [width_eq]; exact bad.le⟩⟩
  · intro S hs V
    by_cases se : S = ∅
    · simp [se,incidences]
    by_cases ve : V = ∅
    · simp [ve,incidences]
    have s1 := card_pos.mpr (nonempty_iff_ne_empty.mpr se)
    have v1 := card_pos.mpr (nonempty_iff_ne_empty.mpr ve)
    have vv := (card_le_univ V).trans addr.le
    by_contra! bad
    apply cells
    refine mem_biUnion.mpr ⟨S.card,mem_Icc.mpr ⟨s1,hs⟩,?_⟩
    refine mem_biUnion.mpr ⟨V.card,mem_Icc.mpr ⟨v1,vv⟩,?_⟩
    unfold batches
    refine mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,?_⟩
    refine mem_biUnion.mpr ⟨V,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,?_⟩
    exact mem_filter.mpr ⟨mem_univ _,by rw [incidence_eq];exact bad.le⟩
  · intro x y ne
    rw [pair_card]
    by_contra! bad
    apply pairs
    exact mem_biUnion.mpr ⟨(x,y),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,Ne.symm ne⟩,
      mem_filter.mpr ⟨mem_univ _,bad.le⟩⟩

omit [DecidableEq B] [DecidableEq D] [Fintype B] [Fintype D] in
theorem dictionary_exists (hn : 192 ≤ n) (hm : m=n*n)
    (addr : Fintype.card A = (2^m)^2) : Sizes.Dictionary A n m := by
  let B := Fin (2^(m-1))
  let D := Fin (2*2^m)
  have mpos : 0 < m := by rw [hm]; exact Nat.mul_pos (by omega) (by omega)
  have blocks : 2*Fintype.card B = 2^m := by
    unfold B
    rw [Fintype.card_fin,← pow_succ',Nat.sub_add_cancel mpos]
  have colors : Fintype.card D = 2*2^m := Fintype.card_fin _
  haveI : Nonempty D := Fintype.card_pos_iff.mp (by rw [colors]; positivity)
  obtain ⟨w,geo,co⟩ := exists_paint (params hn hm) hm addr blocks colors
  refine ⟨B × D,inferInstance,masks w,?_,geo,?_,?_,?_⟩
  · rw [Fintype.card_prod,colors,← mul_assoc,mul_comm _ 2,blocks,sq]
  · intro i
    rw [pencil_card,blocks]
  · intro i
    rw [pencil_card]
    omega
  · intro i v ne
    have eq : (fun a b : B × D => Classical.propDecidable (a=b)) =
        (inferInstance : DecidableEq (B × D)) := Subsingleton.elim _ _
    rw [eq]
    exact co i v ne

#print axioms exists_paint
#print axioms dictionary_exists
end
end SparseAudit.Blocks

