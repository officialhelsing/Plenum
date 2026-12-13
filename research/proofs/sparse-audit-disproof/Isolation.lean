import Representatives
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Choose.Bounds

namespace SparseAudit.Isolate
open Finset Assign
open scoped Classical
noncomputable section

variable {A B D : Type} [DecidableEq A] [DecidableEq B] [DecidableEq D]
  [Fintype A] [Fintype B] [Fintype D] {m : ℕ}

def bad (B D : Type) [Fintype B] [Fintype D] [DecidableEq B] [DecidableEq D]
    (m : ℕ) (S : Finset A) : Finset (Sample A B D) :=
  tail (repeats S) (4*m*S.card)

theorem one (mpos : 0 < m) (blocks : Fintype.card B = 32*m)
    (colors : Fintype.card D = 1024*2^m)
    (S : Finset A) (pos : 1 ≤ S.card) (small : S.card ≤ 2^m) :
    Small (bad B D m S) ((2^m)^(12*S.card)) := by
  apply bound (triples B S) _ _ (2*m*S.card) (Fintype.card D) 64
  · exact fun _ => filter_subset _ _
  · rw [mul_assoc,mul_assoc]; omega
  · simp only [triples,card_product,card_univ,blocks]
    exact Nat.mul_pos (Nat.mul_pos (by decide) mpos) (Nat.mul_pos pos pos)
  · simp only [triples,card_product,card_univ,blocks,colors]
    calc
      _ = (2048*m*S.card)*S.card := by ring
      _ ≤ (2048*m*S.card)*2^m := Nat.mul_le_mul_left _ small
      _ = _ := by ring
  · rw [show 64=(2:ℕ)^6 by decide,← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [show 4*m*S.card-2*m*S.card=2*m*S.card by rw [mul_assoc,mul_assoc]; omega]
    exact le_of_eq (by ring)
  · exact fun W F _ => joint S W F

local instance sampleDec : DecidableEq (Sample A B D) := fun _ _ => Classical.propDecidable _

theorem simultaneous [Nonempty D] (mpos : 0 < m) (blocks : Fintype.card B = 32*m)
    (colors : Fintype.card D = 1024*2^m) (addr : Fintype.card A = (2^m)^2) :
    ∃ w : Sample A B D, ∀ S : Finset A, S.card ≤ 2^m → 2*(stuck S w).card ≤ S.card := by
  let event := fun a => (univ.powersetCard a).biUnion (bad (A:=A) B D m)
  let W := (Icc 1 (2^m)).biUnion event
  have total : Small W 2 := by
    refine union_bound _ event 2 ?_
    intro a ha
    obtain ⟨ap,al⟩ := mem_Icc.mp ha
    refine union_bound (univ.powersetCard a) (bad B D m) _ ?_
    intro S hs
    have sz := (mem_powersetCard.mp hs).2
    apply weaker _ (one mpos blocks colors S (by omega) (by omega))
    rw [card_powersetCard,card_univ,addr,sz,Nat.card_Icc,Nat.add_sub_cancel]
    have two : 2 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) mpos
    apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ two) (Nat.choose_le_pow _ _))
    rw [← sq,← pow_mul ((2:ℕ)^m) 2 a,← pow_add]
    exact Nat.pow_le_pow_right (by positivity) (by omega)
  have lt : W.card < Fintype.card (Sample A B D) := by
    have pos := Fintype.card_pos (α:=Sample A B D)
    unfold Small at total
    omega
  obtain ⟨w,hw⟩ := exists_mem_notMem_of_card_lt_card (lt.trans_eq card_univ.symm)
  refine ⟨w,fun S small => ?_⟩
  by_cases empty : S=∅
  · simp [empty,stuck]
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  have low : (repeats S w).card < 4*m*S.card := by
    by_contra! nope
    apply hw.2
    apply mem_biUnion.mpr
    refine ⟨S.card,mem_Icc.mpr ⟨pos,small⟩,mem_biUnion.mpr ⟨S,mem_powersetCard.mpr
      ⟨subset_univ _,rfl⟩,?_⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,nope⟩
  have h := few S w
  rw [blocks,mul_assoc] at h
  rw [mul_assoc] at low
  apply Nat.le_of_mul_le_mul_left _ mpos
  rw [mul_left_comm]
  omega

/-- A mask containing just x from S witnesses its departure from S. -/
def Isolates {J : Type} (rows : J → Finset A) (q : ℕ) : Prop :=
  ∀ S : Finset A, S.card ≤ q →
    ∃ T : Finset A, T ⊆ S ∧ 2*T.card ≤ S.card ∧
      ∀ x ∈ S, x ∉ T → ∃ j, x ∈ rows j ∧ ∀ y ∈ S, y ∈ rows j → y=x

omit [Fintype A] [Fintype D] [DecidableEq B] in
theorem stuck_sub (S : Finset A) (w : Sample A B D) : stuck S w ⊆ S := filter_subset _ _

omit [Fintype A] [Fintype D] [DecidableEq B] in
theorem is_stuck (S : Finset A) (w : Sample A B D) (x : A) (hx : x ∈ S)
    (all : ∀ b, ∃ y ∈ S, y ≠ x ∧ w (b,y)=w (b,x)) : x ∈ stuck S w :=
  mem_filter.mpr ⟨hx,all⟩

theorem rows_exist (mpos : 0 < m) (addr : Fintype.card A = (2^m)^2) :
    ∃ (J : Type) (_ : Fintype J) (rows : J → Finset A),
       Fintype.card J = 32768*2^m*m ∧ Isolates rows (2^m) := by
  let B := Fin (32*m)
  let D := Fin (1024*2^m)
  haveI : Nonempty D := ⟨⟨0,by positivity⟩⟩
  obtain ⟨w,hw⟩ := simultaneous mpos (show Fintype.card B = 32*m from Fintype.card_fin _)
    (show Fintype.card D = 1024*2^m from Fintype.card_fin _) addr
  let rows := fun t : B × D => line univ w t.1 t.2
  refine ⟨B × D,inferInstance,rows,?_,?_⟩
  · simp only [B,D,Fintype.card_prod,Fintype.card_fin]
    ring
  intro S small
  refine ⟨stuck S w,stuck_sub _ _,hw S small,?_⟩
  intro x hx good
  have priv : ∃ b : B, ∀ y ∈ S, w (b,y)=w (b,x) → y=x := by
    by_contra! bad
    apply good
    refine is_stuck _ _ _ hx (fun b => ?_)
    obtain ⟨y,hy,e,n⟩ := bad b
    exact ⟨y,hy,n,e⟩
  obtain ⟨b,key⟩ := priv
  exact ⟨(b,w (b,x)),mem_filter.mpr ⟨mem_univ x,rfl⟩,fun y hy h => key y hy (mem_filter.mp h).2⟩

#print axioms simultaneous
#print axioms rows_exist
end
end SparseAudit.Isolate

