import BlockTails
import Mathlib.Data.Finset.Powerset

namespace SparseAudit.Blocks
open Finset Assign Sizes
open scoped Classical
noncomputable section
variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

theorem outside_three (U V W : Finset Ω) (k : ℕ) (hk : 3 < k)
    (u : Small U k) (v : Small V k) (w : Small W k) :
    ∃ x, x ∉ U ∧ x ∉ V ∧ x ∉ W := by
  by_contra! h
  have le : (univ : Finset Ω) ⊆ U ∪ (V ∪ W) := by
    intro x _
    simp only [mem_union]
    by_cases a : x ∈ U
    · exact Or.inl a
    by_cases b : x ∈ V
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (h x a b))
  have sub := ((card_le_card le).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left (card_union_le V W) U.card)
  rw [card_univ] at sub
  have bigger := Nat.mul_lt_mul_of_pos_left hk (Fintype.card_pos (α:=Ω))
  have bound := Nat.mul_le_mul_right k sub
  rw [add_mul,add_mul] at bound
  unfold Small at u v w
  omega

variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D] {n m L t : ℕ}

local instance paintDecidable : DecidableEq (Paint A B D) := fun _ _ => Classical.propDecidable _

def batches (n a c : ℕ) : Finset (Paint A B D) :=
  (univ.powersetCard a).biUnion fun S =>
    (univ.powersetCard c).biUnion fun V => cellEvent n S V

theorem batches_bound (p : Params n m L t) (hm : m=n*n)
    (colors : Fintype.card D = 2*2^m)
    (addr : Fintype.card A = (2^m)^2) (idx : Fintype.card (B × D) = (2^m)^2)
    {a c : ℕ} (sa : 1 ≤ a) (vc : 1 ≤ c) (sz : a ≤ L) :
    Small (batches (A:=A) (B:=B) (D:=D) n a c) ((2^m)^8) := by
  unfold batches
  refine union_bound (univ.powersetCard a) (fun S : Finset (B × D) =>
    (univ.powersetCard c).biUnion (fun V : Finset A => cellEvent n S V)) _ ?_
  intro S hs
  refine union_bound (univ.powersetCard c) (cellEvent n S) _ ?_
  intro V hv
  have eqs := (mem_powersetCard.mp hs).2
  have eqv := (mem_powersetCard.mp hv).2
  apply weaker _ (single_cell p hm colors S V (eqs.le.trans sz) (by omega) (by omega))
  rw [card_powersetCard,card_powersetCard,card_univ,card_univ,idx,addr,eqs,eqv]
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ a)) (Nat.choose_le_pow _ c))
  rw [← pow_mul ((2:ℕ)^m) 2 a,← pow_mul ((2:ℕ)^m) 2 c,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by positivity) (by omega)

#print axioms outside_three
#print axioms batches_bound
end
end SparseAudit.Blocks

