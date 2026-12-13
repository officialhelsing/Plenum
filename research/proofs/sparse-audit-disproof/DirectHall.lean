import WeightedCharge
import PowerBudget

namespace SparseAudit.Phase
open Finset Visible ExactRepair Repeat
open scoped Classical
noncomputable section
variable {N : ℕ} {X H : Type} [Fintype X] [Fintype H]
    {P : Finset (Fin N)} {i : Fin N} {v : X → Word N} {z : H → Word N}
    {r : ℕ} {C δ : ℚ}

/-- Direct Hall test. Incoming and outgoing defects at a label agree.
    The two indicators charge an outside row and an inside column. -/
theorem hall (T : Thin v P i r δ) (credit : Charge P z i C)
    (hi : i ∈ P) (cn : 0 ≤ C) (cap : 2*C*δ ≤ 1-δ)
    (A B : Finset (X × H))
    (covers : ∀ x y, x ∈ A → Edit (· ∈ P) i (r+1) (join v z x) (join v z y) → y ∈ B) :
    A.card ≤ B.card := by
  let k := block (H:=H) T
  have pos (x y : X × H) : 0 ≤ k x y := by
    unfold k block
    split
    · exact T.nn _ _
    · exact le_rfl
  have legal (x y) (h : 0 < k x y) : Edit (· ∈ P) i r (join v z x) (join v z y) := by
    unfold k block at h
    split at h
    next e =>
      unfold join
      rw [e]
      exact translated _ (T.legal _ _ h)
    next => exact (lt_irrefl _ h).elim
  have edge (x y) (h : 0 < k x y) : Edit (· ∈ P) i (r+1) (join v z x) (join v z y) := by
    obtain ⟨a,b,c⟩ := legal x y h
    exact ⟨a,b,by omega⟩
  have row (x) : 1-δ ≤ ∑ y, k x y := by unfold k; rw [total]; exact T.lo _
  have col (y) : 1-δ ≤ ∑ x, k x y := by unfold k; rw [reverse_total]; exact T.lo _
  let a := fun i => bit (i ∈ A)
  let b := fun j => bit (j ∈ B)
  let u := fun i => bit (i ∉ A ∧ ∀ j, 0 < k i j → j ∈ B)
  let markR := fun j => bit (j ∈ B ∧ ∀ i, 0 < k i j → i ∉ A)
  have hu : ∀ i, 0 ≤ u i := fun i => bit_nn _
  have hv : ∀ j, 0 ≤ markR j := fun j => bit_nn _
  have left (i j) (h : 0 < k i j) : a i + u i ≤ b j := by
    by_cases yes : i ∈ A
    · simp [a,u,b,bit,yes,covers i j yes (edge i j h)]
    · have z : a i = 0 := by simp [a,bit,yes]
      rw [z,zero_add]
      exact order fun w => w.2 j h
  have right (i j) (h : 0 < k i j) : a i + markR j ≤ b j := by
    by_cases yes : i ∈ A
    · have no : ¬ (j ∈ B ∧ ∀ x, 0 < k x j → x ∉ A) := fun w => w.2 i h yes
      have z : markR j = 0 := if_neg no
      rw [z,add_zero]
      exact order (fun hi => covers i j hi (edge i j h))
    · have z : a i = 0 := by simp [a,bit,yes]
      rw [z,zero_add]
      exact order fun w => w.1
  let c := fun x => u x + markR x
  have l : Slow P (join v z) c a := by
    intro x y quiet
    by_cases yes : x ∈ A
    · by_cases yy : y ∈ A
      · have e : a x = a y := by simp [a,bit,yes,yy]
        rw [e,sub_self]
        exact add_nonneg (add_nonneg (hu x) (hv x)) (add_nonneg (hu y) (hv y))
      · have absent : ∀ j, 0 < k y j → j ∈ B :=
          fun j h => covers x j yes (prepend hi (wait quiet) (legal y j h))
        have one : u y = 1 := if_pos ⟨yy,absent⟩
        have ax : a x ≤ 1 := bit_le _
        have ay : 0 ≤ a y := bit_nn _
        unfold c
        linarith [hu x,hv x,hv y]
    · have e : a x = 0 := if_neg yes
      have ay : 0 ≤ a y := bit_nn _
      unfold c
      linarith [hu x,hv x,hu y,hv y]
  have rightSlow : Slow P (join v z) c b := by
    intro x y quiet
    by_cases yes : x ∈ B
    · by_cases yy : y ∈ B
      · have e : b x = b y := by simp [b,bit,yes,yy]
        rw [e,sub_self]
        exact add_nonneg (add_nonneg (hu x) (hv x)) (add_nonneg (hu y) (hv y))
      · have absent : ∀ j, 0 < k j x → j ∉ A :=
          fun j h hj => yy (covers j y hj (append hi (legal j x h) (wait quiet)))
        have one : markR x = 1 := if_pos ⟨yes,absent⟩
        have bx : b x ≤ 1 := bit_le _
        have byy : 0 ≤ b y := bit_nn _
        unfold c
        linarith [hu x,hu y,hv y]
    · have e : b x = 0 := if_neg yes
      have byy : 0 ≤ b y := bit_nn _
      unfold c
      linarith [hu x,hv x,hu y,hv y]
  have charged := weighted T credit cn a b c (fun x => add_nonneg (hu x) (hv x)) l rightSlow
    (fun x y e => by
      have cost : Edit (· ∈ P) i (r+1) (join v z x) (join v z y) := by
        rw [e]
        exact edit _ _
      have le : a x ≤ b y := order (fun h => covers x y h cost)
      unfold c
      linarith [hu x,hv x,hu y,hv y])
  unfold c at charged
  rw [sum_add_distrib] at charged
  have result := HallRepair.hall_cut k a u b markR pos left right hu hv δ C cap row col charged
  unfold a b at result
  rw [cardinal,cardinal] at result
  exact Nat.cast_le.mp result

theorem repair (T : Thin v P i r δ) (credit : Charge P z i C)
    (hi : i ∈ P) (cn : 0 ≤ C) (cap : 2*C*δ ≤ 1-δ) :
    HasEdit (join v z) P i (r+1) := by
  let adj := fun x y => Edit (· ∈ P) i (r+1) (join v z x) (join v z y)
  let nbr := fun x => univ.filter (adj x)
  have test (A : Finset (X × H)) : A.card ≤ (A.biUnion nbr).card := by
    apply hall T credit hi cn cap
    exact fun x y hx h => mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨f,inj,good⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp test
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩
  exact orient (Equiv.ofBijective f bij) (fun x => (mem_filter.mp (good x)).2)

#print axioms hall
#print axioms repair
end
end SparseAudit.Phase

