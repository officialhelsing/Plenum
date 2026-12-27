import TableBound
import Mathlib.Data.Fintype.Vector

namespace CutBounds
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

/-- Padding, a reference, or one of the sixteen Boolean gate tables. -/
abbrev GateTag := Option (Option (Bool → Bool → Bool))
variable {α : Type} {K : ℕ}

def selectWire (H : Finset (Wire α)) (i : Fin K) : Wire α :=
  H.toList.getD i.val (fun _ => false)

theorem selectAll (H : Finset (Wire α)) (le : H.card ≤ K)
    (w : Wire α) (hw : w ∈ H) : ∃ i : Fin K, selectWire H i = w := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (mem_toList.mpr hw)
  refine ⟨⟨i,hi.trans_le (by simpa using le)⟩,?_⟩
  unfold selectWire
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,eq,Option.getD_some]

/-- Read two streams in lockstep at references only. The wire set contains
the primary inputs and every gate already completed. An invalid instruction
may reject by returning the empty stack. -/
def execute : List GateTag → List (Fin K) → Finset (Wire α) → List (Wire α) → List (Wire α)
  | [], _, _, Y => Y
  | none::ts, rs, H, Y => execute ts rs H Y
  | some none::ts, i::rs, H, Y => execute ts rs H (selectWire H i :: Y)
  | some none::_, [], _, _ => []
  | some (some op)::ts, rs, H, b::a::Y =>
    execute ts rs (insert (gate op a b) H) (gate op a b :: Y)
  | some (some _)::_, _, _, _ => []

def emits (K : ℕ) (T : Set (Wire α)) (H : Finset (Wire α)) (w : Wire α) :=
  ∃ (V : List GateTag) (I : List (Fin K)) (J : Finset (Wire α)),
    H ⊆ J ∧ (∀ x ∈ J, x ∈ H ∨ x ∈ T) ∧
    V.length + 2*H.card = 2*J.card + 1 ∧ I.length + H.card = J.card + 1 ∧
    ∀ ts rs Y, execute (V++ts) (I++rs) H Y = execute ts rs J (w::Y)

theorem emitRef (H : Finset (Wire α)) (T : Set (Wire α)) (le : H.card ≤ K)
    (w : Wire α) (hw : w ∈ H) : emits K T H w := by
  obtain ⟨i,r⟩ := selectAll H le w hw
  refine ⟨[some none],[i],H,Subset.rfl,fun _ h => .inl h,by simp [Nat.add_comm],
    by simp [Nat.add_comm],?_⟩
  intro ts rs Y
  simp [execute,r]

theorem emitWeaken {H : Finset (Wire α)} {w : Wire α} {T U : Set (Wire α)}
    (h : emits K T H w) (sub : T ⊆ U) : emits K U H w := by
  obtain ⟨V,I,J,e,f,b,c,v⟩ := h
  exact ⟨V,I,J,e,fun x hx => (f x hx).imp_right (@sub x),b,c,v⟩

theorem emitGate {H : Finset (Wire α)} {a b : Wire α} {T : Set (Wire α)}
    (op : Bool → Bool → Bool) (missing : gate op a b ∉ H) (fresh : gate op a b ∉ T)
    (left : emits K T H a)
    (right : ∀ J : Finset (Wire α), H ⊆ J → (∀ x ∈ J, x ∈ H ∨ x ∈ T) →
      emits K T J b) :
    emits K (insert (gate op a b) T) H (gate op a b) := by
  obtain ⟨V,I,J,sub,mem,c,d,v⟩ := left
  obtain ⟨W,L,M,sub',mem',e,f,u⟩ := right J sub mem
  have both (x : Wire α) (hx : x ∈ M) : x ∈ H ∨ x ∈ T := by
    rcases mem' x hx with r|r
    · exact mem x r
    · exact .inr r
  have new : gate op a b ∉ M := fun h => (both _ h).elim missing fresh
  refine ⟨V ++ W ++ [some (some op)],I ++ L,insert (gate op a b) M,
    (sub.trans sub').trans (subset_insert _ _),?_,?_,?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact .inr (Set.mem_insert _ _)
    exact (both _ h).imp_right (fun r => Set.mem_insert_of_mem _ r)
  · simp only [List.length_append,List.length_cons,List.length_nil,card_insert_of_notMem new]
    omega
  · rw [List.length_append,card_insert_of_notMem new]
    omega
  · intro ts rs Y
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    rw [v,u,execute]

#print axioms selectAll
#print axioms emitRef
#print axioms emitWeaken
#print axioms emitGate
end
end CutBounds

