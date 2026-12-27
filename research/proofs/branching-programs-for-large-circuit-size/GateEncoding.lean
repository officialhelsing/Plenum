import Postfix

namespace CutBounds
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {α : Type} {S T : Set (Wire α)} {j K : ℕ} {full : Bool}

/-- A global supply of at most the number of primary signals plus
the number of gates suffices. Redundant gates need no new slot. -/
theorem supply (d : Net full S j T) (H : Finset (Wire α)) (base : S ⊆ ↑H) :
    ∃ P : Finset (Wire α), H ⊆ P ∧ T ⊆ ↑P ∧ P.card ≤ H.card+j := by
  induction d with
  | start => exact ⟨H,Subset.rfl,base,by simp⟩
  | @add k U a b op _ _ _ _ ih =>
    obtain ⟨P,sub,cov,size⟩ := ih
    refine ⟨insert (gate op a b) P,sub.trans (subset_insert _ _),?_,?_⟩
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with h|h
      · exact mem_insert.mpr (.inl h)
      exact mem_insert.mpr (.inr (cov h))
    · have h := card_insert_le (gate op a b) P
      omega

/-- A secondary traversal of an old subcircuit may start with more
available wires than its original construction had. -/
theorem encodeFrom (d : Net full S j T) (P : Finset (Wire α)) (cap : P.card ≤ K)
    (room : T ⊆ ↑P) (H : Finset (Wire α)) (base : S ⊆ ↑H) (part : H ⊆ P)
    (w : Wire α) (out : w ∈ T) : emits K T H w := by
  induction d generalizing H w with
  | start => exact emitRef H _ ((card_le_card part).trans cap) w (base out)
  | @add k U a b op _ _ left right ih =>
    have cover : U ⊆ ↑P := (Set.subset_insert _ _).trans room
    by_cases read : w ∈ H
    · exact emitRef H _ ((card_le_card part).trans cap) w read
    by_cases old : w ∈ U
    · exact emitWeaken (ih cover H base part w old) (Set.subset_insert _ _)
    have h := (Set.mem_insert_iff.mp out).resolve_right old
    subst w
    refine emitGate op read old (ih cover H base part a left) ?_
    intro J sub inside
    have inc : J ⊆ P := by
      intro x hx
      exact (inside x hx).elim (fun r => part r) (fun r => cover r)
    exact ih cover J (base.trans (show (↑H : Set (Wire α)) ⊆ ↑J from sub)) inc b right

abbrev Recipe (s K : ℕ) :=
  List.Vector GateTag (2*s+1) × List.Vector (Fin K) (s+1)

def evaluateRecipe {s : ℕ} (H : Finset (Wire α)) (c : Recipe s K) : Wire α :=
  (execute c.1.toList c.2.toList H []).headD (fun _ => false)

theorem idle (n : ℕ) (rs : List (Fin K)) (H : Finset (Wire α)) (Y : List (Wire α)) :
    execute (List.replicate n none) rs H Y = Y := by
  induction n with
  | zero => simp [execute]
  | succ n ih => rw [List.replicate_succ,execute,ih]

theorem describe {s : ℕ} (d : Net full S j T) (H : Finset (Wire α)) (base : S ⊆ ↑H)
    (size : j ≤ s) (cap : H.card+s ≤ K) (pos : 0 < K) (w : Wire α) (out : w ∈ T) :
    ∃ c : Recipe s K, evaluateRecipe H c = w := by
  obtain ⟨P,sub,room,bound⟩ := supply d H base
  obtain ⟨V,I,J,_,mem,len,refs,run⟩ := encodeFrom d P (K := K) (by omega) room H base sub w out
  have subset : J ⊆ P := by
    intro x hx
    exact (mem x hx).elim (fun r => sub r) (fun r => room r)
  have hcard := card_le_card subset
  let ts : List GateTag := List.replicate (2*s+1-V.length) none
  let rs : List (Fin K) := List.replicate (s+1-I.length) ⟨0,pos⟩
  have l1 : (V++ts).length = 2*s+1 := by
    unfold ts
    rw [List.length_append,List.length_replicate]
    omega
  have l2 : (I++rs).length = s+1 := by
    unfold rs
    rw [List.length_append,List.length_replicate]
    omega
  refine ⟨(⟨V++ts,l1⟩,⟨I++rs,l2⟩),?_⟩
  change (execute (V++ts) (I++rs) H []).headD _ = w
  rw [run ts rs [],idle]
  rfl

#print axioms supply
#print axioms encodeFrom
#print axioms idle
#print axioms describe
end
end CutBounds

