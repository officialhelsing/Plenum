import Prefix
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CutBounds
open Finset
set_option autoImplicit false
noncomputable section
variable {α β : Type} {full : Bool} {S T : Set (Wire α)} {p : ℕ}

def disj (I : Finset β) (f : β → Wire α) : Wire α := by
  classical
  exact fun i => decide (∃ j ∈ I, f j i = true)

theorem disjSpec (I : Finset β) (f : β → Wire α) (i : α) :
    disj I f i = true ↔ ∃ j ∈ I, f j i = true := by
  classical
  simp [disj]

theorem makeOr (d : Net full S p T) (hc : hasConst S) (I : Finset β)
    (f : β → Wire α) (h : ∀ j ∈ I, f j ∈ T) :
    ∃ U, Net full S (p+I.card) U ∧ T ⊆ U ∧ disj I f ∈ U := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have eq : disj ∅ f = fun _ => false := by funext i; simp [disj]
    rw [eq,card_empty]
    exact ⟨T,d,Set.Subset.rfl,retain d (hc false)⟩
  | @insert a I fresh ih =>
    obtain ⟨U,e,s,u⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    have eq : disj (insert a I) f = gate eitherBit (f a) (disj I f) := by
      funext i
      apply Bool.eq_iff_iff.mpr
      simp [disjSpec,gate,eitherBit]
    rw [eq,card_insert_of_notMem fresh,← Nat.add_assoc]
    exact ⟨_,Net.add e (op := eitherBit) (Or.inr (Or.inr (Or.inl rfl)))
      (s (h a (mem_insert_self _ _))) u,s.trans (Set.subset_insert _ _),Set.mem_insert _ _⟩

theorem makePool (d : Net full S p T) (I : Finset β) (f : β → Wire α)
    (cost : β → ℕ) (one : ∀ j ∈ I, ∀ k U, Net full S k U → T ⊆ U →
      ∃ V, Net full S (k+cost j) V ∧ U ⊆ V ∧ f j ∈ V) :
    ∃ U, Net full S (p+∑ j ∈ I, cost j) U ∧ T ⊆ U ∧ ∀ j ∈ I, f j ∈ U := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨T,by simpa using d,Set.Subset.rfl,by simp⟩
  | @insert a I fresh ih =>
    obtain ⟨U,e,s,h⟩ := ih (fun j hj => one j (mem_insert_of_mem hj))
    obtain ⟨V,g,r,v⟩ := one a (mem_insert_self _ _) _ U e s
    rw [sum_insert fresh,Nat.add_comm (cost a),←Nat.add_assoc]
    refine ⟨V,g,s.trans r,?_⟩
    intro j hj
    rcases mem_insert.mp hj with eq|m
    · exact eq.symm ▸ v
    · exact r (h _ m)

abbrev Pattern := Finset ℕ
abbrev Dictionary := Finset Pattern

def signalFor (n d : ℕ) (P : Pattern) : Wire (Addr n) :=
  disj P (indicatorAt (colIdx d))
def rowSignal (n d : ℕ) (L : ℕ → Dictionary) (j : ℕ) : Wire (Addr n) :=
  gate both (indicatorAt (rowIdx d) j) (disj (L j) (signalFor n d))
def assembled (n d R : ℕ) (L : ℕ → Dictionary) :=
  disj (range R) (rowSignal n d L)

theorem assembledSpec (n d R : ℕ) (L : ℕ → Dictionary) (i : Addr n) :
    assembled n d R L i = true ↔
      rowIdx d i < R ∧ ∃ P ∈ L (rowIdx d i), colIdx d i ∈ P := by
  simp [assembled,disjSpec,rowSignal,gate,both,indicatorAt,signalFor]

theorem sharedDictionary (full : Bool) (n d R : ℕ) (hd : d ≤ n)
    (D : Dictionary) (L : ℕ → Dictionary)
    (cols : ∀ P ∈ D, P ⊆ range (2^d)) (uses : ∀ j ∈ range R, L j ⊆ D) :
    ∃ k U, Net full (primary full n) k U ∧ assembled n d R L ∈ U ∧
      k ≤ 2*n + 2*2^d + 4*R + (∑ P ∈ D, P.card) + ∑ j ∈ range R, (L j).card := by
  obtain ⟨a,T,h,cost,cs,rs⟩ := rowAndColumn full n d R hd
  have dict (P : Pattern) (hp : P ∈ D) (k : ℕ) (U : Set (Wire (Addr n)))
      (e : Net full (primary full n) k U) (s : T ⊆ U) :
      ∃ V, Net full (primary full n) (k+P.card) V ∧ U ⊆ V ∧ signalFor n d P ∈ V :=
    makeOr e primaryConst P (indicatorAt (colIdx d))
      (fun j hj => s (cs j (mem_range.mp (cols P hp hj))))
  obtain ⟨U,e,s,wires⟩ := makePool h D (signalFor n d) Finset.card dict
  have row (j : ℕ) (hj : j ∈ range R) (k : ℕ) (V : Set (Wire (Addr n)))
      (g : Net full (primary full n) k V) (r : U ⊆ V) :
      ∃ W, Net full (primary full n) (k+((L j).card+1)) W ∧ V ⊆ W ∧ rowSignal n d L j ∈ W := by
    obtain ⟨W,b,m,z⟩ := makeOr g primaryConst (L j) (signalFor n d)
      (fun P hp => r (wires P (uses j hj hp)))
    rw [←Nat.add_assoc]
    exact ⟨_,Net.add b (op := both) (Or.inr (Or.inl rfl))
      (m (r (s (rs j (mem_range.mp hj))))) z,m.trans (Set.subset_insert _ _),Set.mem_insert _ _⟩
  obtain ⟨_,g,_,rows⟩ := makePool e (range R) (rowSignal n d L) (fun j => (L j).card+1) row
  obtain ⟨W,f,_,out⟩ := makeOr g primaryConst (range R) _ rows
  refine ⟨_,W,f,out,?_⟩
  simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
  omega

#print axioms disjSpec
#print axioms makeOr
#print axioms makePool
#print axioms assembledSpec
#print axioms sharedDictionary
end
end CutBounds

