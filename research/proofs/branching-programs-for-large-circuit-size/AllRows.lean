import PieceRows

namespace CutBounds
open Finset
set_option autoImplicit false
noncomputable section

variable {p L a : ℝ} {q R m t : ℕ}

def boundary (m q j : ℕ) := min (q*j) m

theorem rowCharge (lo : 1/4 ≤ p) (hi : p ≤ 3/4) (hl : 2 < L)
    (m q j : ℕ) (f : ℕ → Bool) :
    ∃ U : Dictionary, U ⊆ book q ⌈3*L⌉₊ p L ∧
      (∀ i, (∃ C ∈ U, i ∈ C) ↔ i < q ∧ q*j+i < m ∧ f (q*j+i) = true) ∧
      (U.card:ℝ)*(L-2) ≤ lengthBits (boundary m q (j+1)) f p -
        lengthBits (boundary m q j) f p + (L-2) := by
  let n := min q (m - q*j)
  obtain ⟨U,sub,spec,cost⟩ := rowPieces lo hi hl (n := n) (s := 0) (q := q)
    (fun i => f (q*j+i)) (by simp [n])
  refine ⟨U,sub,?_,?_⟩
  · intro i
    rw [spec]
    simp only [zero_add,Nat.sub_zero,Nat.zero_le,true_and]
    unfold n
    constructor
    · intro h
      exact ⟨by omega,by omega,h.2⟩
    · rintro ⟨e,b,c⟩
      exact ⟨by omega,c⟩
  · unfold boundary
    rw [Nat.mul_succ]
    by_cases fits : q*j ≤ m
    · rw [min_eq_left fits,show min (q*j+q) m = q*j+n by unfold n;omega,priceAppend]
      linarith
    · rw [min_eq_right (by omega : m ≤ q*j+q),min_eq_right (by omega : m ≤ q*j)]
      have nil : n = 0 := by unfold n; omega
      simpa [nil,lengthBits] using cost

theorem allRows (lo : 1/4 ≤ p) (hi : p ≤ 3/4) (hl : 2 < L)
    (f : ℕ → Bool) (pos : 0 < q) (fit : m ≤ q*R) :
    ∃ U : ℕ → Dictionary, (∀ j ∈ range R, U j ⊆ book q ⌈3*L⌉₊ p L) ∧
      (∀ i, zeroPad m f i = true ↔ i / q < R ∧ ∃ C ∈ U (i / q), i % q ∈ C) ∧
      ((∑ j ∈ range R, (U j).card : ℕ) : ℝ)*(L-2) ≤ lengthBits m f p + R*(L-2) := by
  choose U sub spec bill using fun j => rowCharge lo hi hl m q j f
  refine ⟨U,fun j _ => sub j,?_,?_⟩
  · intro i
    rw [spec,Nat.div_add_mod]
    have col := Nat.mod_lt i pos
    unfold zeroPad
    split
    · rename_i h
      have row := (Nat.div_lt_iff_lt_mul pos).mpr
        (lt_of_lt_of_le h (by rw [Nat.mul_comm];exact fit : m ≤ R*q))
      simp [row,col,h]
    · rename_i h
      simp [h]
  · have total := sum_le_sum (s := range R) (fun j _ => bill j)
    rw [sum_add_distrib,sum_range_sub (fun j => lengthBits (boundary m q j) f p),
      sum_const,card_range,nsmul_eq_mul,← sum_mul] at total
    have hR : boundary m q R = m := min_eq_right fit
    have hz : lengthBits (boundary m q 0) f p = 0 := by simp [boundary,lengthBits]
    rw [hR,hz,sub_zero] at total
    push_cast
    exact total

def spill (t : ℕ) (a L : ℝ) := 2*t*(a-L+2)/(L-2)

theorem referencePrice (hl : 2 < L) (ha : L ≤ a) (ht : m ≤ t)
    {z W : ℝ} (bound : W ≤ 2*m) (refs : z*(L-2) ≤ W + R*(L-2)) :
    z*a ≤ W+R*a+spill t a L := by
  have top : W ≤ 2*t := bound.trans (by gcongr)
  have scaled := mul_le_mul_of_nonneg_right refs (show 0 ≤ a by linarith)
  have delta := mul_le_mul_of_nonneg_right top (show 0 ≤ a-L+2 by linarith)
  unfold spill
  rw [add_comm (W+R*a),← sub_le_iff_le_add,le_div_iff₀ (by linarith : 0 < L-2)]
  linarith

def rowsNeeded (t q : ℕ) := (t+q-1)/q

theorem rowsFit (t : ℕ) (pos : 0 < q) : t ≤ q*rowsNeeded t q := by
  unfold rowsNeeded
  have e := Nat.div_add_mod (t+q-1) q
  have b := Nat.mod_lt (t+q-1) pos
  omega

theorem universalPacking (t d : ℕ) (hl : 2 < L) (ha : L ≤ a) :
    packing t d (rowsNeeded t (2^d)) (bookCost (2^d) ⌈3*L⌉₊ L) a (spill t a L) := by
  intro m hm f p lo hi
  have pos : 0 < 2^d := by positivity
  obtain ⟨U,uses,spec,bill⟩ := allRows lo hi hl f pos (hm.trans (rowsFit t pos))
  exact ⟨_,U,validBook _ _ _ _,uses,spec,bookBound lo hi _ _ _,
    referencePrice hl ha hm (lengthWindow lo hi m f).2 bill⟩

#print axioms rowCharge
#print axioms allRows
#print axioms referencePrice
#print axioms rowsFit
#print axioms universalPacking
end
end CutBounds

