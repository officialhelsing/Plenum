import Ordered
import Fibers

namespace CutBounds.Ordered
open Finset
set_option autoImplicit false
variable {N : ℕ} {β : Type} [AddCommGroup β] [DecidableEq β] [Fintype β]

abbrev MapAt (N : ℕ) (β : Type) := Fin N → β

/-- The tag on a stem is the actual set of completions. A tail forgets that set. -/
inductive State (N : ℕ) (β : Type)
  | sink (value : Bool)
  | stem (i : Fin N) (A : Bag N)
  | tail (i : Fin N) (f : MapAt N β) (h : β)
  deriving DecidableEq

open State
structure Plan (N : ℕ) (β : Type) where
  pos : 0 < N
  Y : Bag N
  b : ℕ
  maps : Fin N → Finset (MapAt N β)

def down (i : Fin N) (A : Bag N) (t : Bool) : State N β :=
  if u : i.val+1 < N then stem ⟨i.val+1,u⟩ (narrow A i t)
  else sink (decide (narrow A i t = ∅))

def roll (i : Fin N) (f : MapAt N β) (h : β) (t : Bool) : State N β :=
  let z := h - if t then f i else 0
  if u : i.val+1 < N then tail ⟨i.val+1,u⟩ f z
  else sink (decide (z = 0))

variable (P : Plan N β)
def pool := univ.biUnion P.maps

def kids (i : Fin N) : Finset (State N β) :=
  (heavy P.Y P.b i).biUnion fun A => univ.image (down i A)

def tails (i : Fin N) : Finset (State N β) :=
  (pool P).biUnion fun f => univ.image (tail i f)

def vertices : Finset (State N β) :=
  insert (stem ⟨0,P.pos⟩ P.Y) ((univ.image sink ∪ univ.biUnion (kids P)) ∪ univ.biUnion (tails P))

def startSet (i : Fin N) (A : Bag N) : Finset (State N β) :=
  insert (sink false) ((P.maps i).biUnion fun f =>
    (univ.filter fun h => h ∉ A.image (fun y => weigh (afterCut i.val y) f)).image (tail i f))

def moves : State N β → Cmd N (State N β)
  | .sink _ => .halt
  | .tail i f h => .ask i (roll i f h)
  | .stem i A =>
    if A ∈ heavy P.Y P.b i then .ask i (down i A)
    else if P.b = 0 then .ask i (fun _ => sink true)
    else .pick (startSet P i A)

def depth : State N β → ℕ
  | .sink _ => N
  | .stem i _ => i.val
  | .tail i _ _ => i.val

def height : State N β → ℕ
  | .sink _ => 2*N
  | .stem i _ => 2*i.val
  | .tail i _ _ => 2*i.val+1

def machine : Graph N (State N β) where
  nodes := vertices P
  root := stem ⟨0,P.pos⟩ P.Y
  yes := sink true
  no := sink false
  level := depth
  rank := height
  cmd := moves P

omit [AddCommGroup β] in
theorem leafMem (t : Bool) : sink t ∈ vertices P :=
  mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ t))))

omit [AddCommGroup β] in
theorem startMem : stem ⟨0,P.pos⟩ P.Y ∈ vertices P := mem_insert_self _ _

omit [AddCommGroup β] in
theorem downMem {i : Fin N} {A : Bag N} (m : A ∈ heavy P.Y P.b i) (t : Bool) :
    down i A t ∈ vertices P :=
  mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
    ⟨i,mem_univ _,mem_biUnion.mpr ⟨A,m,mem_image_of_mem _ (mem_univ t)⟩⟩)))

omit [AddCommGroup β] in
theorem tailMem (i : Fin N) {f : MapAt N β} (m : f ∈ pool P) (h : β) :
    tail i f h ∈ vertices P :=
  mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
    ⟨i,mem_univ _,mem_biUnion.mpr ⟨f,m,mem_image_of_mem _ (mem_univ h)⟩⟩))

omit [AddCommGroup β] in
theorem poolMem {i : Fin N} {f : MapAt N β} {h : β}
    (m : tail i f h ∈ vertices P) : f ∈ pool P := by
  simp only [vertices,mem_insert,mem_union,mem_biUnion,mem_image,kids,tails] at m
  rcases m with e|((⟨t,_,e⟩|⟨j,_,A,_,t,_,e⟩)|⟨j,_,g,m,z,_,e⟩)
  · contradiction
  · contradiction
  · unfold down at e
    split at e <;> contradiction
  · cases e
    exact m

omit [AddCommGroup β] in
theorem vertexPrice (maps : ∀ i, (P.maps i).card ≤ N+1) :
    (vertices P).card ≤ 3 + N*(P.Y.card / (P.b+1) * 2) +
      N*(N*(N+1)*Fintype.card β) := by
  have co : (pool P).card ≤ N*(N+1) := by
    simpa [pool] using (unionPrice (A := univ) (F := P.maps) (m := N+1) (fun i _ => maps i))
  have ki (i : Fin N) : (kids P i).card ≤ P.Y.card / (P.b+1) * 2 := by
    have a : (kids P i).card ≤ (heavy P.Y P.b i).card * 2 :=
      unionPrice fun _ _ => card_image_le.trans (by simp)
    exact a.trans (Nat.mul_le_mul_right _ (heavyBound P.Y P.b i))
  have ta (i : Fin N) : (tails P i).card ≤ N*(N+1)*Fintype.card β := by
    have a : (tails P i).card ≤ (pool P).card * Fintype.card β :=
      unionPrice fun _ _ => card_image_le.trans (by simp)
    exact a.trans (Nat.mul_le_mul_right _ co)
  have c := unionPrice (A := univ) (F := kids P) (fun i _ => ki i)
  have d := unionPrice (A := univ) (F := tails P) (fun i _ => ta i)
  simp only [card_univ,Fintype.card_fin] at c d
  have t : (univ.image (sink : Bool → State N β)).card ≤ 2 := card_image_le.trans (by simp)
  unfold vertices
  apply (card_insert_le _ _).trans
  refine le_trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add t c)) d)) 1) ?_
  omega

theorem pickPrice (maps : ∀ i, (P.maps i).card ≤ N+1) (i : Fin N) (A : Bag N) :
    (startSet P i A).card ≤ (N+1)*Fintype.card β + 1 := by
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  refine le_trans (unionPrice (m := Fintype.card β) fun _ _ => ?_) (Nat.mul_le_mul_right _ (maps i))
  exact card_image_le.trans ((card_filter_le _ _).trans (by simp))

#print axioms leafMem
#print axioms startMem
#print axioms downMem
#print axioms tailMem
#print axioms poolMem
#print axioms vertexPrice
#print axioms pickPrice
end CutBounds.Ordered
