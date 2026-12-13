import OwnerSupport
import Mathlib.Data.Finset.Union

namespace SparseAudit.Marked
noncomputable section
open scoped Classical

variable {J A : Type} [DecidableEq J] [DecidableEq A] [Fintype A] [Fintype J]
  (D : J → Finset A) (m n L : ℕ) (P : Finset A) (i : A) (y : State J A)

def candidates : Finset J :=
  pencil D i \ (indices y ∪ ((P ∪ high D n y).erase i).biUnion
    (fun v => pencil D i ∩ pencil D v))

theorem many_candidates (hn : 0 < n) (geo : Sparse D m n L) (legal : Legal D m L y)
    (deg : 2^m ≤ 2*(pencil D i).card)
    (codeg : ∀ v ≠ i, (pencil D i ∩ pencil D v).card ≤ m)
    (slack : 4*(L + (P.card + L/3)*m) ≤ 2^m) :
    2^m ≤ 4*(candidates D n P i y).card := by
  let V := (P ∪ high D n y).erase i
  let W := V.biUnion (fun v => pencil D i ∩ pencil D v)
  have vh := few_high D m n L y hn geo legal
  have vs : V.card ≤ P.card + L/3 :=
    (Finset.card_le_card (Finset.erase_subset _ _)).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (by omega) _))
  have ws : W.card ≤ (P.card + L/3)*m := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _v ∈ V, m := Finset.sum_le_sum fun v hv => codeg v (Finset.mem_erase.mp hv).1
      _ ≤ _ := by simpa using Nat.mul_le_mul_right m vs
  have ys : (indices y).card ≤ L := Finset.card_image_le.trans legal.size
  have uu := (Finset.card_union_le (indices y) W).trans (Nat.add_le_add ys ws)
  have cover : pencil D i ⊆ candidates D n P i y ∪ (indices y ∪ W) := by
    intro j hj
    by_cases bad : j ∈ indices y ∪ W
    · exact Finset.mem_union_right _ bad
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj,bad⟩)
  have countCover := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  omega

def newRow (j : J) : Row J A :=
  (j, if ordinary D y i = m then some i else none)

theorem candidate_spec {j : J} (hj : j ∈ candidates D n P i y) :
    j ∉ indices y ∧ i ∈ D j ∧ ∀ v ∈ P ∪ high D n y, v ≠ i → v ∉ D j := by
  obtain ⟨through,free⟩ := Finset.mem_sdiff.mp hj
  refine ⟨fun h => free (Finset.mem_union_left _ h),(Finset.mem_filter.mp through).2,?_⟩
  intro v hv ne inc
  exact free (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨v,Finset.mem_erase.mpr ⟨ne,hv⟩,Finset.mem_inter.mpr
      ⟨through,Finset.mem_filter.mpr ⟨Finset.mem_univ _,inc⟩⟩⟩))

omit [Fintype J] [Fintype A] [DecidableEq A] in
theorem fresh_row {e : Row J A} (h : e.1 ∉ indices y) : e ∉ y :=
  fun he => h (Finset.mem_image_of_mem _ he)

omit [Fintype J] [Fintype A] in
theorem insert_distinct {e : Row J A} (legal : Legal D m L y) (h : e.1 ∉ indices y) :
    Set.InjOn Prod.fst (↑(insert e y) : Set (Row J A)) := by
  intro a ha b hb eq
  rcases Finset.mem_insert.mp ha with rfl|ma <;> rcases Finset.mem_insert.mp hb with rfl|mb
  · rfl
  · exact False.elim (h (Finset.mem_image.mpr ⟨_,mb,eq.symm⟩))
  · exact False.elim (h (Finset.mem_image.mpr ⟨_,ma,eq⟩))
  · exact legal.distinct ma mb eq

theorem candidate_paid (geo : Sparse D m n L) (sat : 4*n ≤ m)
    (hy : y ∈ states D m L) (short : y.card < L)
    {j : J} (hj : j ∈ candidates D n P i y) :
    let z := insert (newRow D m i y j) y
    z ∈ states D m L ∧ 4/scale m ≤
      retained (request D P i (2*2^m)) (fun u v => arrivals D m v i u) y z := by
  let e := newRow D m i y j
  let z := insert e y
  obtain ⟨unused,through,avoid⟩ := candidate_spec D n P i y hj
  obtain ⟨legal,pr⟩ := (state_iff D m L).mp hy
  have fresh : e ∉ y := fresh_row y (e := e) unused
  have cap (v : A) : ordinary D z v ≤ m := by
    dsimp only [z]
    rw [ord_insert D y fresh]
    have old := legal.cap v
    split
    · next inc =>
      by_contra! highDegree
      have eq : ordinary D y v = m := by omega
      by_cases same : v = i
      · subst v
        exact inc.2 (by simp [e,newRow,eq])
      · exact avoid v (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)) same inc.1
    · omega
  have pe : proper D e := by
    intro v h
    have : i = v := by
      by_cases a : ordinary D y i = m <;> simp [e,newRow,a] at h
      exact h
    exact this ▸ through
  have ok : request D P i (2*2^m) y z := by
    refine ⟨?_,?_,distance_insert D m n L geo fresh⟩
    · rw [show z = insert e y from rfl, read_insert D fresh, if_pos (show i ∈ D e.1 from through)]
      cases readBit D y i <;> decide
    · intro v hv ne
      have miss : v ∉ D e.1 := avoid v (Finset.mem_union_left _ hv) ne
      rw [show z = insert e y from rfl, read_insert D fresh, if_neg miss]
  have test : (e.2 = none ∧ i ∈ D e.1) ∨ (e.2 = some i ∧ ordinary D z i = m) := by
    by_cases a : ordinary D y i = m
    · right
      rw [show z = insert e y from rfl, ord_insert D y fresh]
      simp [e,newRow,a]
    · exact Or.inl ⟨by simp [e,newRow,a],through⟩
  refine ⟨(state_iff D m L).mpr ⟨⟨insert_distinct D m L y (e := e) legal unused,
    by rw [Finset.card_insert_of_notMem fresh]; omega,cap⟩,?_⟩,?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact pe
    · exact pr a ha
  · change 4/scale m ≤ if request D P i (2*2^m) y z then arrivals D m z i y else 0
    rw [if_pos ok]
    have nn (f : Row J A) (_ : f ∈ z) : 0 ≤ arrival D m z i f y := by
      unfold arrival
      split
      · exact spike_nonneg _ _ _ (div_nonneg (by decide) (scale_pos m).le)
      · exact le_rfl
    apply le_trans _ (Finset.single_le_sum nn (show e ∈ z from Finset.mem_insert_self _ _))
    have undoEq : z.erase e = y := Finset.erase_insert fresh
    rw [arrival,if_pos test,spike,undoEq,if_pos rfl]

theorem insertion_full (hn : 0 < n) (geo : Sparse D m n L) (sat : 4*n ≤ m)
    (deg : 2^m ≤ 2*(pencil D i).card)
    (codeg : ∀ v ≠ i, (pencil D i ∩ pencil D v).card ≤ m)
    (slack : 4*(L + (P.card + L/3)*m) ≤ 2^m)
    (hy : y ∈ states D m L) (short : y.card < L) :
    1 ≤ available (states D m L) (request D P i (2*2^m))
        (fun u v => arrivals D m v i u) y := by
  let U := candidates D n P i y
  let f := fun j => insert (newRow D m i y j) y
  let w := retained (request D P i (2*2^m)) (fun u v => arrivals D m v i u) y
  have nn (z : State J A) : 0 ≤ w z := by
    unfold w retained
    split
    · exact arrivals_nn D m i y z
    · exact le_rfl
  have inj : Set.InjOn f (↑U : Set J) := by
    intro j hj k _ eq
    have fresh : newRow D m i y j ∉ y :=
      fresh_row y (e := newRow D m i y j) (candidate_spec D n P i y hj).1
    have mem : newRow D m i y j ∈ f k := eq ▸ (show newRow D m i y j ∈ f j from
      Finset.mem_insert_self _ _)
    exact congrArg Prod.fst ((Finset.mem_insert.mp mem).resolve_right fresh)
  apply le_trans _ (paid_image U (states D m L) w f (4/scale m) nn inj
    (fun _ hj => candidate_paid D m n L P i y geo sat hy short hj))
  have num : 2^m ≤ 4*U.card :=
    many_candidates D m n L P i y hn geo ((state_iff D m L).mp hy).1 deg codeg slack
  rw [← mul_div_assoc,le_div_iff₀ (scale_pos m),one_mul,mul_comm]
  unfold scale
  exact_mod_cast num

#print axioms insertion_full
end
end SparseAudit.Marked
