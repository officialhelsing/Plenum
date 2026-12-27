import Predict

namespace CutBounds
open Finset
set_option autoImplicit false
noncomputable section

theorem recoverErrors (A : Family) (t : ℕ) {x y : LetterSet}
    (hx : x ⊆ range t) (hy : y ⊆ range t) (same : errors t A x = errors t A y) : x = y := by
  ext i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < t
    · have sub : past i x = past i y := by
        ext j
        by_cases h : j < i
        · simp [past,h,ih j h]
        · simp [past,h]
      have eq : i ∈ errors t A x ↔ i ∈ errors t A y := by rw [same]
      simp only [errors,mem_filter,mem_range,hi,true_and,sub] at eq
      by_cases e : 0 < avg A i (past i y)
      · apply not_iff_not.mp
        simpa [e] using eq
      · simpa [e] using eq
    · have a : i ∉ x := fun h => hi (mem_range.mp (hx h))
      have b : i ∉ y := fun h => hi (mem_range.mp (hy h))
      simp [a,b]

theorem rareErrors (A : Family) (t k : ℕ) (inside : ∀ x ∈ A, x ⊆ range t) :
    (A.filter (fun x => (errors t A x).card ≤ k)).card ≤ choices t k := by
  have h : (A.filter (fun x => (errors t A x).card ≤ k)).card ≤
      (subsets (range t) k).card := by
    apply card_le_card_of_injOn (errors t A)
    · intro x hx
      exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2),
        mem_powersetCard.mpr ⟨filter_subset _ _,rfl⟩⟩
    · intro x hx y hy
      exact recoverErrors A t (inside x (mem_filter.mp hx).1) (inside y (mem_filter.mp hy).1)
  apply h.trans
  unfold subsets choices
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro i _
  rw [card_powersetCard,card_range]

def total (A : Family) (t : ℕ) := ∑ i ∈ range t, gain A i

theorem mistakes (A : Family) (t : ℕ) :
    (∑ x ∈ A, ((errors t A x).card:ℝ)) ≤ total A t := by
  unfold total gain
  rw [sum_comm (s := range t)]
  apply sum_le_sum
  intro x _
  have h := sum_le_sum (s := range t) (fun i _ => forecastCost A i x)
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  exact h

theorem demand (A : Family) (t k : ℕ) (inside : ∀ x ∈ A, x ⊆ range t)
    (many : 2 * choices t k < A.card) :
    k * (A.card:ℝ) < 2 * total A t := by
  let D := A.filter fun x => (errors t A x).card ≤ k
  have hd : D.card ≤ choices t k := rareErrors A t k inside
  have hD : D ⊆ A := filter_subset _ _
  have hw : A.card < 2*(A \ D).card := by rw [card_sdiff_of_subset hD]; omega
  have cost : ((A \ D).card:ℝ) * (k+1:ℝ) ≤ total A t := by
    calc
      _ = ∑ _x ∈ A \ D, (k+1:ℝ) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ A \ D, ((errors t A x).card:ℝ) := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
        have n : k+1 ≤ (errors t A x).card := by
          by_contra! h
          exact hn (mem_filter.mpr ⟨hx,by omega⟩)
        exact_mod_cast n
      _ ≤ ∑ x ∈ A, ((errors t A x).card:ℝ) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ _ := mistakes A t
  have more : (A.card:ℝ) < 2*((A \ D).card:ℝ) := by exact_mod_cast hw
  nlinarith [mul_le_mul_of_nonneg_left more.le (Nat.cast_nonneg (α := ℝ) k),
    Nat.cast_nonneg (α := ℝ) A.card]

#print axioms recoverErrors
#print axioms rareErrors
#print axioms mistakes
#print axioms demand
end
end CutBounds
