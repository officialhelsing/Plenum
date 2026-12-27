import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith

namespace CutBounds
set_option autoImplicit false

abbrev Wire (α : Type) := α → Bool
def both (a b : Bool) := a && b
def eitherBit (a b : Bool) := a || b
def invertBit (a _ : Bool) := !a
def permitted (full : Bool) (op : Bool → Bool → Bool) : Prop :=
  full = true ∨ op = both ∨ op = eitherBit ∨ op = invertBit
def gate {α : Type} (op : Bool → Bool → Bool) (a b : Wire α) : Wire α :=
  fun i => op (a i) (b i)

/-- The number of insertions counts gates, including redundant outputs.
Wires are retained, so multiple reads require no copying gates. -/
inductive Net {α : Type} (full : Bool) (S : Set (Wire α)) : ℕ → Set (Wire α) → Prop where
  | start : Net full S 0 S
  | add {j : ℕ} {T : Set (Wire α)} {a b : Wire α} {op : Bool → Bool → Bool}
      (old : Net full S j T) (allowed : permitted full op) (left : a ∈ T) (right : b ∈ T) :
      Net full S (j+1) (insert (gate op a b) T)

variable {α β : Type} {full : Bool} {S T : Set (Wire α)} {p : ℕ}

theorem retain (d : Net full S p T) : S ⊆ T := by
  induction d with
  | start => exact Set.Subset.rfl
  | add _ _ _ _ ih => exact ih.trans (Set.subset_insert _ _)

/-- Substitute actual address wires for a lookup's inputs. Every gate in
the lookup is charged exactly once, regardless of its number of uses. -/
theorem feed {X Y : Set (Wire β)} {q : ℕ} (d : Net full S p T)
    (e : Net full X q Y) (f : α → β) (ready : ∀ x ∈ X, x ∘ f ∈ T) :
    ∃ U, Net full S (p+q) U ∧ T ⊆ U ∧ ∀ y ∈ Y, y ∘ f ∈ U := by
  induction e with
  | start => exact ⟨T,d,Set.Subset.rfl,ready⟩
  | @add j V a b op _ ok l r ih =>
    obtain ⟨U,h,sub,all⟩ := ih
    refine ⟨_, Net.add h ok (all a l) (all b r), sub.trans (Set.subset_insert _ _), ?_⟩
    intro y hy
    rcases Set.mem_insert_iff.mp hy with eq|mem
    · subst y
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (all _ mem)

def answer {α : Type} (inside useXor f g : Wire α) : Wire α :=
  fun i => if inside i then xor (f i) (if useXor i then g i else false) else false

theorem finishDecode {inside useXor f g : Wire α}
    (d : Net full S p T) (i : inside ∈ T) (u : useXor ∈ T) (a : f ∈ T) (b : g ∈ T) :
    ∃ U, Net full S (p+6) U ∧ answer inside useXor f g ∈ U := by
  have andOk : permitted full both := Or.inr (Or.inl rfl)
  have orOk : permitted full eitherBit := Or.inr (Or.inr (Or.inl rfl))
  have notOk : permitted full invertBit := Or.inr (Or.inr (Or.inr rfl))
  let h := gate both useXor g
  let j := gate both f h
  let k := gate invertBit j j
  let l := gate eitherBit f h
  let v := gate both l k
  have eq : answer inside useXor f g = gate both inside v := by
    funext z
    simp only [v,k,l,j,h,gate,both,eitherBit,invertBit,answer]
    cases inside z <;> cases useXor z <;> cases f z <;> cases g z <;> rfl
  have d1 : Net full S (p+1) (insert h T) := .add d andOk u b
  have d2 : Net full S (p+2) (insert j (insert h T)) :=
    .add d1 andOk (Set.mem_insert_of_mem _ a) (Set.mem_insert _ _)
  have d3 : Net full S (p+3) (insert k (insert j (insert h T))) :=
    .add d2 notOk (Set.mem_insert _ _) (Set.mem_insert _ _)
  have d4 : Net full S (p+4) (insert l (insert k (insert j (insert h T)))) :=
    .add d3 orOk (by simp [a]) (by simp)
  have d5 : Net full S (p+5) (insert v (insert l (insert k (insert j (insert h T))))) :=
    .add d4 andOk (Set.mem_insert _ _) (by simp)
  rw [eq]
  exact ⟨_, Net.add d5 andOk (a := inside) (b := v) (by simp [i]) (Set.mem_insert _ _),
    Set.mem_insert _ _⟩

#print axioms retain
#print axioms feed
#print axioms finishDecode
end CutBounds

