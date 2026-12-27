import SwitchNet
import Mathlib.Tactic.Ring

namespace CutBounds
set_option autoImplicit false
variable {α : Type} {full : Bool} {S T : Set (Wire α)} {p w : ℕ}

abbrev Bus (α : Type) (w : ℕ) := α → BitVec w
def ready (T : Set (Wire α)) (X : Bus α w) :=
  ∀ j, j < w → (fun i => (X i).getLsbD j) ∈ T
theorem liftBus {U : Set (Wire α)} {X : Bus α w} (le : T ⊆ U) (r : ready T X) :
    ready U X := fun j hj => le (r j hj)

def borrowCarry (X Y : Bus α w) (j : ℕ) :=
  fun i => BitVec.carry j (X i) (~~~(Y i)) true

theorem subBit (x y : BitVec w) (j : ℕ) (hj : j < w) :
    (x-y).getLsbD j = (x.getLsbD j ^^ ((!y.getLsbD j) ^^ BitVec.carry j x (~~~y) true)) := by
  have a := BitVec.getLsbD_add_add_bool hj x (~~~y) true
  rw [BitVec.getLsbD_not,decide_eq_true hj,Bool.true_and] at a
  rw [BitVec.sub_eq_add_neg,BitVec.neg_eq_not_add,←BitVec.add_assoc]
  have h : BitVec.setWidth w (BitVec.ofBool true) = 1#w := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [h] at a
  exact a

theorem ripple (d : Net full S p T) (hc : hasConst S)
    {X Y : Bus α w} (hx : ready T X) (hy : ready T Y) (j : ℕ) (hj : j ≤ w) :
    ∃ U, Net full S (p+56*j) U ∧ T ⊆ U ∧ borrowCarry X Y j ∈ U ∧
      ∀ l, l < j → (fun i => (X i - Y i).getLsbD l) ∈ U := by
  induction j with
  | zero =>
    have eq : borrowCarry X Y 0 = fun _ => true := by funext i; simp [borrowCarry]
    rw [eq]
    exact ⟨_,d,Set.Subset.rfl,retain d (hc true),by intros; omega⟩
  | succ j ih =>
    have jw : j < w := hj
    obtain ⟨_,e,s,h,bits⟩ := ih (by omega)
    obtain ⟨_,e1,r,bit⟩ := anyThree e hc (s (hx j jw)) (s (hy j jw)) h
      (fun a b c => a ^^ ((!b) ^^ c))
    obtain ⟨U,e2,q,cy⟩ := anyThree e1 hc (r (s (hx j jw))) (r (s (hy j jw))) (r h)
      (fun a b c => Bool.atLeastTwo a (!b) c)
    rw [show p+56*(j+1) = p+56*j+28+28 by ring]
    refine ⟨U,e2,(s.trans r).trans q,?_,?_⟩
    · have eq : borrowCarry X Y (j+1) = fun i =>
          Bool.atLeastTwo ((X i).getLsbD j) (!(Y i).getLsbD j) (borrowCarry X Y j i) := by
        funext i
        simp only [borrowCarry,BitVec.carry_succ,BitVec.getLsbD_not,decide_eq_true jw,
          Bool.true_and]
      rw [eq]
      exact cy
    · intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with lt|eq
      · exact q (r (bits l lt))
      · subst l
        simp only [subBit _ _ j jw]
        exact q bit

theorem subtractBus (d : Net full S p T) (hc : hasConst S)
    {X Y : Bus α w} (hx : ready T X) (hy : ready T Y) :
    ∃ U, Net full S (p+56*w+4) U ∧ T ⊆ U ∧
      ready U (fun i => X i - Y i) ∧ (fun i => decide ((X i).toNat < (Y i).toNat)) ∈ U := by
  obtain ⟨_,e,s,cy,all⟩ := ripple d hc hx hy w le_rfl
  obtain ⟨U,f,r,v⟩ := anyOne e hc cy Bool.not
  refine ⟨U,f,s.trans r,fun j h => r (all j h),?_⟩
  have eq : (fun i => decide ((X i).toNat < (Y i).toNat)) =
      (fun i => !(borrowCarry X Y w i)) := by
    funext i
    exact BitVec.ult_eq_not_carry _ _
  rw [eq]
  exact v

theorem makeBits {F : ℕ → Wire α} {D : ℕ}
    (d : Net full S p T) (len : ℕ)
    (one : ∀ k U j, j < len → Net full S k U → T ⊆ U →
      ∃ V, Net full S (k+D) V ∧ U ⊆ V ∧ F j ∈ V) :
    ∃ U, Net full S (p+D*len) U ∧ T ⊆ U ∧ ∀ j, j < len → F j ∈ U := by
  induction len with
  | zero => exact ⟨_,d,Set.Subset.rfl,by intros; omega⟩
  | succ l ih =>
    obtain ⟨_,e,s,h⟩ := ih (fun k U j hj => one k U j (by omega))
    obtain ⟨V,f,r,v⟩ := one _ _ l (by omega) e s
    rw [Nat.mul_succ,←Nat.add_assoc]
    refine ⟨V,f,s.trans r,?_⟩
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt|eq
    · exact r (h j lt)
    · exact eq.symm ▸ v

theorem chooseBus (d : Net full S p T) {z : Wire α} {X Y : Bus α w}
    (hz : z ∈ T) (hx : ready T X) (hy : ready T Y) :
    ∃ U, Net full S (p+4*w) U ∧ T ⊆ U ∧ ready U (fun i => if z i then X i else Y i) := by
  apply makeBits (F := fun j i => (if z i then X i else Y i).getLsbD j) d w
  intro k U j hj e s
  obtain ⟨V,f,r,v⟩ := muxGate e (s hz) (s (hx j hj)) (s (hy j hj))
  refine ⟨V,f,r,?_⟩
  have eq : (fun i => (if z i then X i else Y i).getLsbD j) =
      fun i => if z i then (X i).getLsbD j else (Y i).getLsbD j := by
    funext i
    split <;> rfl
  rw [eq]
  exact v

#print axioms liftBus
#print axioms subBit
#print axioms ripple
#print axioms subtractBus
#print axioms makeBits
#print axioms chooseBus
end CutBounds

