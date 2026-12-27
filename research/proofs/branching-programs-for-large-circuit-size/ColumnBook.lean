import WordBudget

namespace CutBounds
open Finset
set_option autoImplicit false
noncomputable section

variable {p L : ℝ} {D q s n : ℕ}

/-- Absolute column positions of the ones. The word length and the start
need not be recoverable from this set. -/
def onesAt (s : ℕ) {n : ℕ} (x : Fin n → Bool) : Pattern :=
  (univ.filter fun j => x j = true).image fun j => s + j.val

theorem atSpec (s n i : ℕ) (f : ℕ → Bool) :
    i ∈ onesAt s (n := n) (fun j => f j.val) ↔
      s ≤ i ∧ i < s+n ∧ f (i-s) = true := by
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact ⟨by omega, by omega, by simpa using (mem_filter.mp hj).2⟩
  · rintro ⟨a,b,c⟩
    exact mem_image.mpr ⟨⟨i-s,by omega⟩,mem_filter.mpr ⟨mem_univ _,c⟩,by simp [a]⟩

def page (s n : ℕ) (p L : ℝ) : Dictionary :=
  (cheapWords n p L).image (onesAt s)

def shelf (s D : ℕ) (p L : ℝ) : Dictionary :=
  (range D).biUnion fun i => page s (i+1) p L

def book (q D : ℕ) (p L : ℝ) : Dictionary :=
  ((range q).biUnion fun s => shelf s D p L).filter
    fun C => C ⊆ range q ∧ C.card ≤ D

theorem validBook (q D : ℕ) (p L : ℝ) :
    ∀ C ∈ book q D p L, C ⊆ range q := by
  intro C hC
  exact (mem_filter.mp hC).2.1

theorem partOfBook (f : ℕ → Bool) (hn : 0 < n) (fit : s+n ≤ q)
    (small : n ≤ D) (cheap : lengthBits n f p ≤ L) :
    onesAt s (n := n) (fun j => f j.val) ∈ book q D p L := by
  have ok : (fun j : Fin n => f j.val) ∈ cheapWords n p L := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    unfold priceWord
    rw [Fin.sum_univ_eq_sum_range (fun i => symbolPrice p (f i))]
    exact cheap
  apply mem_filter.mpr
  refine ⟨mem_biUnion.mpr ⟨s,mem_range.mpr (by omega),?_⟩,?_,?_⟩
  · rcases n with _|i
    · omega
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_image.mpr ⟨_,ok,rfl⟩⟩
  · intro i hi
    rw [atSpec] at hi
    exact mem_range.mpr (by omega)
  · unfold onesAt
    exact card_image_le.trans ((card_filter_le _ _).trans (by simpa using small))

theorem familySize (F : ℕ → Dictionary) (r B : ℕ) (cap : ∀ i, (F i).card ≤ B) :
    ((range r).biUnion F).card ≤ r*B := by
  apply card_biUnion_le.trans
  simpa using (sum_le_card_nsmul (range r) (fun i => (F i).card) B (fun i _ => cap i))

def bookCost (q D : ℕ) (L : ℝ) : ℕ := ⌊(q:ℝ)*(D:ℝ)^2*(2:ℝ)^L⌋₊

theorem bookBound (lo : 1/4 ≤ p) (hi : p ≤ 3/4) (q D : ℕ) (L : ℝ) :
    ∑ C ∈ book q D p L, C.card ≤ bookCost q D L := by
  let K := ⌊(2:ℝ)^L⌋₊
  have singleton (s n : ℕ) : (page s n p L).card ≤ K :=
    card_image_le.trans (Nat.le_floor (countWords lo hi n L))
  have byStart (s : ℕ) : (shelf s D p L).card ≤ D*K :=
    familySize _ _ _ (fun i => singleton s (i+1))
  have number : (book q D p L).card ≤ q*(D*K) :=
    (card_filter_le _ _).trans (familySize _ _ _ byStart)
  have total : (∑ C ∈ book q D p L, C.card) ≤ (book q D p L).card * D := by
    simpa using sum_le_card_nsmul (book q D p L) Finset.card D
      (fun C h => (mem_filter.mp h).2.2)
  apply (total.trans (Nat.mul_le_mul_right D number)).trans
  apply Nat.le_floor
  push_cast
  have bound : (K:ℝ) ≤ (2:ℝ)^L := Nat.floor_le (by positivity)
  calc
    _ = (q:ℝ)*(D:ℝ)^2*K := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (by positivity)

#print axioms atSpec
#print axioms validBook
#print axioms partOfBook
#print axioms familySize
#print axioms bookBound
end
end CutBounds

