import BooleanNet
import Init.Data.BitVec.Bitblast

namespace CutBounds
set_option autoImplicit false
variable {α : Type} {full : Bool} {S T : Set (Wire α)} {p : ℕ}

def hasConst (T : Set (Wire α)) := ∀ b : Bool, (fun _ => b) ∈ T

theorem muxGate (d : Net full S p T) {z x y : Wire α}
    (a : z ∈ T) (b : x ∈ T) (c : y ∈ T) :
    ∃ U, Net full S (p+4) U ∧ T ⊆ U ∧ (fun i => if z i then x i else y i) ∈ U := by
  have andOk : permitted full both := Or.inr (Or.inl rfl)
  have orOk : permitted full eitherBit := Or.inr (Or.inr (Or.inl rfl))
  have notOk : permitted full invertBit := Or.inr (Or.inr (Or.inr rfl))
  let f := gate both z x
  let g := gate invertBit z z
  let h := gate both g y
  let j := gate eitherBit f h
  have d1 : Net full S (p+1) (insert f T) := .add d andOk a b
  have d2 : Net full S (p+2) (insert g (insert f T)) :=
    .add d1 notOk (by simp [a]) (by simp [a])
  have d3 : Net full S (p+3) (insert h (insert g (insert f T))) :=
    .add d2 andOk (Set.mem_insert _ _) (by simp [c])
  have d4 : Net full S (p+4) (insert j (insert h (insert g (insert f T)))) :=
    .add d3 orOk (by simp) (Set.mem_insert _ _)
  have eq : (fun i => if z i then x i else y i) = j := by
    funext i
    cases e : z i <;> simp [j,h,g,f,gate,both,eitherBit,invertBit,e]
  rw [eq]
  exact ⟨_,d4,fun i hi => by simp [hi],Set.mem_insert _ _⟩

theorem anyOne (d : Net full S p T) (hc : hasConst S)
    {x : Wire α} (a : x ∈ T) (f : Bool → Bool) :
    ∃ U, Net full S (p+4) U ∧ T ⊆ U ∧ (fun i => f (x i)) ∈ U := by
  obtain ⟨U,e,s,h⟩ := muxGate d a (retain d (hc (f true))) (retain d (hc (f false)))
  have eq : (fun i => f (x i)) = (fun i => if x i then f true else f false) := by
    funext i
    cases x i <;> rfl
  exact ⟨U,e,s,eq.symm ▸ h⟩

theorem anyTwo (d : Net full S p T) (hc : hasConst S)
    {x y : Wire α} (a : x ∈ T) (b : y ∈ T) (f : Bool → Bool → Bool) :
    ∃ U, Net full S (p+12) U ∧ T ⊆ U ∧ (fun i => f (x i) (y i)) ∈ U := by
  obtain ⟨_,d1,s,h⟩ := anyOne d hc b (f true)
  obtain ⟨_,d2,r,k⟩ := anyOne d1 hc (s b) (f false)
  obtain ⟨U,e,q,t⟩ := muxGate d2 (r (s a)) (r h) k
  have eq : (fun i => f (x i) (y i)) =
      (fun i => if x i then f true (y i) else f false (y i)) := by
    funext i
    cases x i <;> rfl
  rw [eq]
  exact ⟨U,e,(s.trans r).trans q,t⟩

theorem anyThree (d : Net full S p T) (hc : hasConst S)
    {x y z : Wire α} (a : x ∈ T) (b : y ∈ T) (c : z ∈ T)
    (f : Bool → Bool → Bool → Bool) :
    ∃ U, Net full S (p+28) U ∧ T ⊆ U ∧ (fun i => f (x i) (y i) (z i)) ∈ U := by
  obtain ⟨_,d1,s,h⟩ := anyTwo d hc b c (f true)
  obtain ⟨_,d2,r,k⟩ := anyTwo d1 hc (s b) (s c) (f false)
  obtain ⟨U,e,q,t⟩ := muxGate d2 (r (s a)) (r h) k
  have eq : (fun i => f (x i) (y i) (z i)) =
      (fun i => if x i then f true (y i) (z i) else f false (y i) (z i)) := by
    funext i
    cases x i <;> rfl
  rw [eq]
  exact ⟨U,e,(s.trans r).trans q,t⟩

#print axioms muxGate
#print axioms anyOne
#print axioms anyTwo
#print axioms anyThree
end CutBounds

