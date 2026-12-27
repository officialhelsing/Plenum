import ReaderBound

namespace CutBounds
open Finset
set_option autoImplicit false
noncomputable section

def firstRight (c : ℕ) := c/2+1
def rightCount (t c : ℕ) := min t (c+1) - firstRight c
def omitted (t c : ℕ) := (line t c).filter (fun i => c-i < i)
def remaining (t c : ℕ) := (line t c).filter (fun i => ¬ c-i < i)
def prodAt (c : ℕ) (x : LetterSet) (i : ℕ) := signAt i x * signAt (c-i) x
def halfScore (t c : ℕ) (x : LetterSet) := ∑ i ∈ omitted t c, prodAt c x i

theorem rightRange (t c i : ℕ) :
    i ∈ omitted t c ↔ firstRight c ≤ i ∧ i < firstRight c + rightCount t c := by
  simp only [omitted,line,mem_filter,mem_range,firstRight,rightCount]
  omega

theorem rightCard (t c : ℕ) : (omitted t c).card = rightCount t c := by
  have h : (range (rightCount t c)).card = (omitted t c).card := by
    apply card_bij (fun i _ => firstRight c + i)
    · intro i hi
      rw [rightRange]
      rw [mem_range] at hi
      omega
    · intro i _ j _ eq
      omega
    · intro i hi
      rw [rightRange] at hi
      exact ⟨i-firstRight c,mem_range.mpr (by omega),by omega⟩
  simpa only [card_range] using h.symm

theorem halves (t c : ℕ) : 2 * rightCount t c ≤ t := by
  unfold rightCount firstRight
  omega

theorem flipRight (t c : ℕ) (x : LetterSet) :
    (∑ i ∈ (remaining t c).filter (fun i => i ≠ c-i), prodAt c x i) =
      halfScore t c x := by
  apply sum_bij (fun i _ => c-i)
  · intro i h
    simp only [omitted,remaining,line,mem_filter,mem_range] at h ⊢
    omega
  · intro i hi j hj eq
    simp only [remaining,line,mem_filter,mem_range] at hi hj
    omega
  · intro i hi
    refine ⟨c-i,?_,?_⟩ <;>
      simp only [remaining,omitted,line,mem_filter,mem_range] at hi ⊢ <;> omega
  · intro i hi
    simp only [remaining,line,mem_filter,mem_range] at hi
    unfold prodAt
    rw [show c-(c-i) = i by omega, mul_comm]

theorem oneCenter (t c : ℕ) (x : LetterSet) :
    let z := ∑ i ∈ (remaining t c).filter (fun i => ¬ i ≠ c-i), prodAt c x i
    0 ≤ z ∧ z ≤ 1 := by
  let S := (remaining t c).filter (fun i => ¬ i ≠ c-i)
  have small : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    simp only [S,remaining,line,mem_filter,mem_range,not_not] at hi hj
    omega
  have eq : (∑ i ∈ S, prodAt c x i) = (S.card:ℝ) := by
    calc
      _ = ∑ _ ∈ S, (1:ℝ) := by
        apply sum_congr rfl
        intro i hi
        have a := not_not.mp (mem_filter.mp hi).2
        unfold prodAt
        rw [← a]
        by_cases e : i ∈ x <;> norm_num [signAt,e]
      _ = _ := by simp
  change 0 ≤ ∑ i ∈ S, prodAt c x i ∧ (∑ i ∈ S, prodAt c x i) ≤ 1
  rw [eq]
  exact ⟨by positivity,by exact_mod_cast small⟩

theorem scoreSplit (t c : ℕ) (x : LetterSet) :
    2 * halfScore t c x ≤ score t c x ∧ score t c x ≤ 2 * halfScore t c x + 1 := by
  have a : halfScore t c x + (∑ i ∈ remaining t c, prodAt c x i) = score t c x :=
    sum_filter_add_sum_filter_not (line t c) (fun i => c-i < i) _
  have b := sum_filter_add_sum_filter_not (remaining t c) (fun i => i ≠ c-i) (prodAt c x)
  rw [flipRight] at b
  obtain ⟨l,u⟩ := oneCenter t c x
  constructor <;> linarith

#print axioms rightRange
#print axioms rightCard
#print axioms halves
#print axioms flipRight
#print axioms oneCenter
#print axioms scoreSplit
end
end CutBounds

