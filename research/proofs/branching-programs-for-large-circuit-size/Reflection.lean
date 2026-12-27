import Mass

namespace CutBounds
open Finset
set_option autoImplicit false
noncomputable section

def score (t c : ℕ) (x : LetterSet) := crossScore t c x x
def adjust (t c : ℕ) (x : LetterSet) :=
  ∑ i ∈ line t c, (signAt i x * signAt (c-i) x + signAt i x + signAt (c-i) x)

theorem reversed (t c : ℕ) (x y : LetterSet) :
    crossScore t c x y = crossScore t c y x := by
  have rev (i : ℕ) (h : i ∈ line t c) :
      c-i ∈ line t c ∧ c-(c-i) = i := by
    simp only [line,mem_filter,mem_range] at h ⊢
    omega
  apply sum_bij (fun i _ => c-i)
  · exact fun i h => (rev i h).1
  · intro i hi j hj e
    exact (rev i hi).2.symm.trans ((congrArg (fun k => c-k) e).trans (rev j hj).2)
  · exact fun i h => ⟨_,(rev i h).1,(rev i h).2⟩
  · intro i hi
    rw [(rev i hi).2,mul_comm]

theorem superpose (x y : LetterSet) (sep : Disjoint x y) (i : ℕ) :
    signAt i (x ∪ y) = signAt i x + signAt i y + 1 := by
  unfold signAt
  by_cases h : i ∈ x
  · have hy : i ∉ y := fun hi => disjoint_left.mp sep h hi
    norm_num [h,hy]
  · by_cases k : i ∈ y <;> norm_num [h,k]

theorem separate (x y : LetterSet) (sep : Disjoint x y) (t c : ℕ) :
    score t c (x ∪ y) =
      (adjust t c x + (adjust t c y + (line t c).card)) + 2 * crossScore t c x y := by
  have mix : 2 * crossScore t c x y = crossScore t c x y + crossScore t c y x := by
    rw [two_mul, reversed t c y x]
  rw [mix, show ((line t c).card:ℝ) = ∑ _i ∈ line t c, (1:ℝ) by simp]
  unfold score adjust crossScore
  simp only [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [superpose x y sep, superpose x y sep]
  ring

theorem allPairs (A B : Family) (t : ℕ) :
    (∑ c ∈ range (2*t), benefit A B t c) = total A t * total B t := by
  let D := range t ×ˢ range t
  have sub (p : ℕ × ℕ) (hp : p ∈ D) : p.1+p.2 ∈ range (2*t) := by
    simp only [D,mem_product,mem_range] at hp ⊢
    omega
  have row (c : ℕ) :
      benefit A B t c = ∑ p ∈ D.filter (fun p => p.1+p.2=c), gain A p.1 * gain B p.2 := by
    unfold benefit
    apply sum_bij (fun i _ => (i,c-i))
    · intro i hi
      simp only [line,mem_filter,mem_range,D,mem_product] at hi ⊢
      omega
    · intro i _ j _ h
      exact congrArg Prod.fst h
    · rintro ⟨i,j⟩ h
      simp only [D,mem_product,mem_filter,mem_range] at h
      refine ⟨i,?_,?_⟩
      · simp only [line,mem_filter,mem_range]
        omega
      · have e : i + j = c := h.2
        exact Prod.ext rfl (show c-i = j by omega)
    · intros; rfl
  simp_rw [row]
  rw [sum_fiberwise_of_maps_to (s := D) (t := range (2*t))
      (g := fun p : ℕ × ℕ => p.1+p.2) sub (fun p : ℕ × ℕ => gain A p.1*gain B p.2)]
  unfold D total
  rw [sum_product,sum_mul]
  simp_rw [mul_sum]

def Quiet (A B : Family) (t : ℕ) (T : ℝ) :=
  ∀ c ∈ range (2*t), ∀ x ∈ A, ∀ y ∈ B, -T ≤ score t c (x ∪ y) ∧ score t c (x ∪ y) ≤ T

theorem joint (A B : Family) (t : ℕ) (T : ℝ)
    (apart : ∀ x ∈ A, ∀ y ∈ B, Disjoint x y) (quiet : Quiet A B t T) :
    total A t * total B t ≤ 4 * t * T * A.card * B.card := by
  rw [← allPairs]
  have row (c : ℕ) (hc : c ∈ range (2*t)) : benefit A B t c ≤ 2*T*A.card*B.card := by
    apply control A B t c T (adjust t c) (fun y => adjust t c y + (line t c).card)
    intro x hx y hy
    rw [←separate x y (apart x hx y hy)]
    exact quiet c hc x hx y hy
  have h := sum_le_sum row
  rw [sum_const,card_range,nsmul_eq_mul] at h
  push_cast at h
  exact h.trans (le_of_eq (by ring))

theorem smallProjection (A B : Family) (t k : ℕ) (T : ℝ)
    (ha : ∀ x ∈ A, x ⊆ range t) (hb : ∀ y ∈ B, y ⊆ range t)
    (apart : ∀ x ∈ A, ∀ y ∈ B, Disjoint x y) (quiet : Quiet A B t T)
    (rate : 16 * t * T ≤ (k:ℝ)^2) :
    A.card ≤ 2 * choices t k ∨ B.card ≤ 2 * choices t k := by
  by_contra! both
  have a := demand A t k ha both.1
  have b := demand B t k hb both.2
  have pa : 0 < 2 * total A t := lt_of_le_of_lt (by positivity) a
  have lt := (mul_le_mul_of_nonneg_right a.le (show 0 ≤ (k:ℝ)*B.card by positivity)).trans_lt
    (mul_lt_mul_of_pos_left b pa)
  have ub := joint A B t T apart quiet
  have scale := mul_le_mul_of_nonneg_right rate (show 0 ≤ (A.card:ℝ)*B.card by positivity)
  nlinarith only [lt,ub,scale]

#print axioms reversed
#print axioms superpose
#print axioms separate
#print axioms allPairs
#print axioms joint
#print axioms smallProjection
end
end CutBounds
