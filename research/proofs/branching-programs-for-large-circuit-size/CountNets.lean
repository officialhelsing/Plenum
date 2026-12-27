import GateEncoding
import Mathlib.Data.Nat.Log

namespace CutBounds
open Finset
set_option autoImplicit false
noncomputable section

def primaryList (n : ℕ) : Bool ⊕ (Fin n × Bool) → Wire (Addr n)
  | .inl b => fun _ => b
  | .inr (j,b) => fun i => if b then !(i.val.testBit j.val) else i.val.testBit j.val

def baseWires (n : ℕ) := univ.image (primaryList n)

theorem primaryIncluded (full : Bool) (n : ℕ) : primary full n ⊆ ↑(baseWires n) := by
  intro w h
  rcases h with ⟨b,rfl⟩|⟨j,rfl⟩|⟨_,j,rfl⟩
  · exact mem_image.mpr ⟨.inl b,mem_univ _,rfl⟩
  · exact mem_image.mpr ⟨.inr (j,false),mem_univ _,rfl⟩
  · exact mem_image.mpr ⟨.inr (j,true),mem_univ _,rfl⟩

theorem baseSize (n : ℕ) : (baseWires n).card ≤ 2*n+2 := by
  unfold baseWires
  apply card_image_le.trans
  simp only [card_univ,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  omega

theorem countDescriptions (s K : ℕ) :
    Fintype.card (Recipe s K) = 18^(2*s+1)*K^(s+1) := by
  have tag : Fintype.card GateTag = 18 := by
    simp only [GateTag,Fintype.card_option,Fintype.card_fun,Fintype.card_bool]
    rfl
  simp only [Recipe,Fintype.card_prod,card_vector,tag,Fintype.card_fin]

theorem tableCount (full : Bool) (n s : ℕ) :
    (easyTables full n s).card ≤ 18^(2*s+1)*(2*n+s+2)^(s+1) := by
  classical
  let K := 2*n+s+2
  let A := (univ : Finset (Recipe s K)).image (evaluateRecipe (baseWires n))
  have all : easyTables full n s ⊆ A := by
    intro w hw
    obtain ⟨j,U,d,out,cost⟩ := (mem_filter.mp hw).2
    have cap : (baseWires n).card+s ≤ K := by
      unfold K
      have := baseSize n
      omega
    obtain ⟨c,v⟩ := describe d (baseWires n) (primaryIncluded full n)
      cost cap (by unfold K;omega) w out
    exact mem_image.mpr ⟨c,mem_univ _,v⟩
  apply (card_le_card all).trans
  unfold A
  apply card_image_le.trans
  rw [card_univ,countDescriptions]

def descriptionBits (n s : ℕ) := 5*(2*s+1)+(s+1)*Nat.clog 2 (2*n+s+2)

theorem tableBits (full : Bool) (n s : ℕ) :
    (easyTables full n s).card ≤ 2^descriptionBits n s := by
  apply (tableCount full n s).trans
  unfold descriptionBits
  rw [Nat.pow_add 2 (5*(2*s+1)),Nat.pow_mul 2 5,Nat.mul_comm (s+1),
    Nat.pow_mul 2 (Nat.clog 2 (2*n+s+2))]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

#print axioms primaryIncluded
#print axioms baseSize
#print axioms countDescriptions
#print axioms tableCount
#print axioms tableBits
end
end CutBounds

