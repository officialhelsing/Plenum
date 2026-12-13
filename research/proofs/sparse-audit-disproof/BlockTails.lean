import BlockHits
import BudgetNat
import Mathlib.Data.Nat.Choose.Bounds

namespace SparseAudit.Blocks
open Finset Assign Sizes
open scoped Classical
noncomputable section
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D] {n m L t : ℕ}

/-- A row consists of one block and one of its colors. -/
def rowEvent (A : Type) [Fintype A] [DecidableEq A] (m : ℕ) (j : B × D) :
    Finset (Paint A B D) := tail (hits ({j} ×ˢ univ)) (2*2^m)

def pairEvent (B D : Type) [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
    (m : ℕ) (p : A × A) : Finset (Paint A B D) :=
  tail (ties p.1 p.2) m

def cellEvent (n : ℕ) (S : Finset (B × D)) (V : Finset A) : Finset (Paint A B D) :=
  tail (hits (S ×ˢ V)) (n*(S.card+V.card))

theorem single_row (p : Params n m L t) (addr : Fintype.card A = (2^m)^2)
    (colors : Fintype.card D = 2*2^m) (j : B × D) :
    Small (rowEvent A m j) ((2^m)^6) := by
  have hn := p.large
  have big := p.enough
  have hm : 6 ≤ m := by omega
  have card : (({j} : Finset (B × D)) ×ˢ (univ : Finset A)).card = (2^m)^2 := by
    simp [addr]
  apply bound _ _ _ (2^m) (Fintype.card D) 2
  · exact fun _ => filter_subset _ _
  · omega
  · rw [card]; positivity
  · rw [card, colors]; exact le_of_eq (by ring)
  · rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have lower := square (n:=m) (by omega)
    have := Nat.mul_le_mul_left m hm
    omega
  · exact fun W F _ => joint _ W F

theorem single_pair (p : Params n m L t) (blocks : 2*Fintype.card B = 2^m)
    (colors : Fintype.card D = 2*2^m) (x y : A) (hne : y ≠ x) :
    Small (pairEvent B D m (x,y)) ((2^m)^8) := by
  have hn := p.large
  have big := p.enough
  have q : 0 < 2^m := by positivity
  apply bound (univ : Finset B) _ _ (m/2) (Fintype.card D) (2^16)
  · exact fun _ => filter_subset _ _
  · omega
  · rw [card_univ]; omega
  · rw [card_univ,colors,← blocks]
    have s : 2^16 ≤ m/2*4 := by omega
    apply le_trans (Nat.mul_le_mul_right (Fintype.card B) s)
    exact le_of_eq (by ring)
  · rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact fun W F _ => fixed_pair _ _ hne W F

theorem single_cell (p : Params n m L t) (hm : m=n*n)
    (colors : Fintype.card D = 2*2^m)
    (S : Finset (B × D)) (V : Finset A) (sz : S.card ≤ L)
    (sa : 1 ≤ S.card) (vc : 1 ≤ V.card) :
    Small (cellEvent n S V) ((2^m)^(6*(S.card+V.card))) := by
  have hn := p.large
  let T := n*(S.card+V.card)
  apply bound (S ×ˢ V) _ T (T/4) (Fintype.card D) (2^(8*n))
  · exact fun _ => filter_subset _ _
  · omega
  · rw [card_product]; exact Nat.mul_pos sa vc
  · have h : V.card ≤ T/4 := by
      have := Nat.mul_le_mul_right (S.card+V.card) (show 4 ≤ n by omega)
      unfold T
      omega
    rw [card_product,colors,← mul_assoc,mul_comm (2^(8*n))]
    have q : S.card*2^(8*n) ≤ 2*2^m := by
      have b := (Nat.mul_le_mul_right (2^(8*n)) sz).trans p.factor.ge
      omega
    rw [mul_comm (T/4)]
    exact Nat.mul_le_mul q h
  · rw [← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have q : 6*T ≤ 8*(T-T/4) := by omega
    rw [mul_comm 8 n, mul_assoc n 8]
    apply le_trans _ (Nat.mul_le_mul_left n q)
    unfold T
    rw [hm]
    exact le_of_eq (by ring)
  · exact fun W F _ => joint _ W F

#print axioms single_row
#print axioms single_pair
#print axioms single_cell
end
end SparseAudit.Blocks

