import Ripple
import WireAddress

namespace CutBounds
set_option autoImplicit false
variable {α : Type} {full : Bool} {S T : Set (Wire α)} {p w n : ℕ}

def digits (w : ℕ) (X : α → ℕ) : Bus α w := fun i => BitVec.ofNat w (X i)

theorem constBus (hc : hasConst T) (k : ℕ) : ready T (digits w (fun _ => k)) :=
  fun j _ => hc ((BitVec.ofNat w k).getLsbD j)

theorem naturalSub (d : Net full S p T) (hc : hasConst S)
    {X Y : α → ℕ} (hx : ready T (digits w X)) (hy : ready T (digits w Y))
    (lx : ∀ i, X i < 2^w) (ly : ∀ i, Y i < 2^w) :
    ∃ U, Net full S (p+60*w+4) U ∧ T ⊆ U ∧
      ready U (digits w (fun i => X i - Y i)) ∧ (fun i => decide (X i < Y i)) ∈ U := by
  obtain ⟨_,e,s,sub,lt⟩ := subtractBus d hc hx hy
  have cmp : (fun i => decide (X i < Y i)) =
      (fun i => decide ((digits w X i).toNat < (digits w Y i).toNat)) := by
    funext i
    simp only [digits,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lx i),Nat.mod_eq_of_lt (ly i)]
  rw [←cmp] at lt
  have zero := constBus (w := w) (fun b => retain e (hc b)) 0
  obtain ⟨U,f,r,z⟩ := chooseBus e lt zero sub
  have eq : digits w (fun i => X i - Y i) = fun i =>
      if decide (X i < Y i) then digits w (fun _ => 0) i else digits w X i - digits w Y i := by
    funext i
    by_cases a : X i < Y i
    · simp [digits,a,Nat.sub_eq_zero_of_le a.le]
    · rw [if_neg (by simpa using a)]
      have le : digits w Y i ≤ digits w X i := by
        change (digits w Y i).toNat ≤ (digits w X i).toNat
        simp only [digits,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lx i),Nat.mod_eq_of_lt (ly i)]
        omega
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le le]
      have sm : X i - Y i < 2^w := lt_of_le_of_lt (Nat.sub_le _ _) (lx i)
      simp only [digits,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lx i),Nat.mod_eq_of_lt (ly i),
        Nat.mod_eq_of_lt sm]
  rw [eq,show p+60*w+4 = p+56*w+4+4*w by omega]
  exact ⟨U,f,s.trans r,z,r lt⟩

theorem naturalMux (d : Net full S p T) {z : Wire α} {X Y : α → ℕ}
    (hz : z ∈ T) (hx : ready T (digits w X)) (hy : ready T (digits w Y)) :
    ∃ U, Net full S (p+4*w) U ∧ T ⊆ U ∧
      ready U (digits w (fun i => if z i then X i else Y i)) := by
  obtain ⟨U,e,s,r⟩ := chooseBus d hz hx hy
  have eq : digits w (fun i => if z i then X i else Y i) = fun i =>
      if z i then digits w X i else digits w Y i := by
    funext i
    cases e : z i <;> simp [digits,e]
  rw [eq]
  exact ⟨U,e,s,r⟩

theorem primaryConst : hasConst (primary full n) := fun b => Or.inl ⟨b,rfl⟩

theorem addrInput : ready (primary full n) (digits w (fun i : Addr n => i.val)) := by
  intro j hj
  simp only [digits,BitVec.getLsbD_ofNat,decide_eq_true hj,Bool.true_and]
  by_cases h : j < n
  · exact Or.inr (Or.inl ⟨⟨j,h⟩,rfl⟩)
  · refine Or.inl ⟨false,?_⟩
    funext i
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le i.isLt
      (Nat.pow_le_pow_right (by decide) (by omega : n ≤ j)))

theorem ports {U : Set (Wire (Addr n))} {X : Addr n → ℕ}
    (d : Net full (primary full n) p U)
    (hw : n ≤ w) (h : ready U (digits w X)) :
    ∃ V, Net full (primary full n) (p+4*n) V ∧ U ⊆ V ∧
      ∀ x ∈ primary full n, x ∘ (fun i => truncateAt n (X i)) ∈ V := by
  have col (j : ℕ) (hj : j < n) : (fun i => (truncateAt n (X i)).val.testBit j) ∈ U := by
    have small : j < w := by omega
    simpa only [digits,BitVec.getLsbD_ofNat,decide_eq_true small,Bool.true_and,
      truncateAt,Nat.testBit_mod_two_pow,decide_eq_true hj] using (h j small)
  obtain ⟨V,e,s,r⟩ := makeBits (D := 4)
    (F := fun j i => !((truncateAt n (X i)).val.testBit j)) d n
    (fun _ _ j hj a b => anyOne a primaryConst (b (col j hj)) Bool.not)
  refine ⟨V,e,s,?_⟩
  intro x hx
  rcases hx with ⟨b,rfl⟩ | ⟨j,rfl⟩ | ⟨_,j,rfl⟩
  · exact retain e (primaryConst b)
  · exact s (col j j.isLt)
  · exact r j j.isLt

#print axioms constBus
#print axioms naturalSub
#print axioms naturalMux
#print axioms primaryConst
#print axioms addrInput
#print axioms ports
end CutBounds

