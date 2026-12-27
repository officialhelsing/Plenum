import Pins
import TiltPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

namespace CutBounds
open Finset
set_option autoImplicit false
noncomputable section
abbrev LetterSet := Finset ℕ
abbrev Family := Finset LetterSet

def signAt (i : ℕ) (x : LetterSet) : ℝ := if i ∈ x then (1:ℝ) else -1
def past (i : ℕ) (x : LetterSet) := x.filter (· < i)
def fiber (A : Family) (i : ℕ) (s : LetterSet) := A.filter (fun x => past i x = s)
def avg (A : Family) (i : ℕ) (s : LetterSet) : ℝ :=
  (∑ x ∈ fiber A i s, signAt i x) / (fiber A i s).card
def errorAt (A : Family) (i : ℕ) (x : LetterSet) := signAt i x - avg A i (past i x)
def gain (A : Family) (i : ℕ) := ∑ x ∈ A, signAt i x * errorAt A i x
def errors (t : ℕ) (A : Family) (x : LetterSet) :=
  (range t).filter fun i => decide (i ∈ x) ≠ decide (0 < avg A i (past i x))

theorem avgRange (A : Family) (i : ℕ) (s : LetterSet) :
    -1 ≤ avg A i s ∧ avg A i s ≤ 1 := by
  unfold avg
  set D := fiber A i s
  by_cases h : D = ∅
  · simp [h]
  have hp : 0 < (D.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  have h1 : (∑ _x ∈ D, (-1:ℝ)) ≤ ∑ x ∈ D, signAt i x := by
    apply sum_le_sum
    intro x _
    unfold signAt
    split <;> norm_num
  have h2 : (∑ x ∈ D, signAt i x) ≤ ∑ _x ∈ D, (1:ℝ) := by
    apply sum_le_sum
    intro x _
    unfold signAt
    split <;> norm_num
  simp only [sum_const,nsmul_eq_mul] at h1 h2
  constructor <;> linarith

theorem errorRange (A : Family) (i : ℕ) (x : LetterSet) :
    -2 ≤ errorAt A i x ∧ errorAt A i x ≤ 2 := by
  have h := avgRange A i (past i x)
  unfold errorAt signAt
  split <;> constructor <;> linarith

theorem forecastCost (A : Family) (i : ℕ) (x : LetterSet) :
    (if decide (i ∈ x) ≠ decide (0 < avg A i (past i x)) then (1:ℝ) else 0) ≤
      signAt i x * errorAt A i x := by
  have h := avgRange A i (past i x)
  unfold errorAt signAt
  by_cases hi : i ∈ x <;> by_cases hm : 0 < avg A i (past i x) <;>
    simp [hi,hm] <;> linarith

theorem pastSign {i j : ℕ} {x y : LetterSet} (h : j < i) (same : past i x = past i y) :
    signAt j x = signAt j y := by
  have eq : j ∈ past i x ↔ j ∈ past i y := by rw [same]
  simp [past,h] at eq
  simp [signAt,eq]

theorem earlier {i j : ℕ} {x y : LetterSet} (h : j ≤ i) (same : past i x = past i y) :
    past j x = past j y := by
  ext k
  by_cases hk : k < j
  · have hki := hk.trans_le h
    have eq : k ∈ past i x ↔ k ∈ past i y := by rw [same]
    simpa [past,hk,hki] using eq
  · simp [past,hk]

theorem pastError (A : Family) {i j : ℕ} {x y : LetterSet}
    (h : j < i) (same : past i x = past i y) :
    errorAt A j x = errorAt A j y := by
  rw [errorAt,errorAt,pastSign h same,earlier h.le same]

theorem centers (A : Family) (i : ℕ) (s : LetterSet) :
    ∑ x ∈ fiber A i s, errorAt A i x = 0 := by
  have eq : ∑ x ∈ fiber A i s, errorAt A i x =
      ∑ x ∈ fiber A i s, (signAt i x - avg A i s) := by
    apply sum_congr rfl
    intro x hx
    rw [errorAt,(mem_filter.mp hx).2]
  rw [eq,sum_sub_distrib,sum_const,nsmul_eq_mul,avg]
  by_cases h : fiber A i s = ∅
  · simp [h]
  have hp : ((fiber A i s).card:ℝ) ≠ 0 := by
    exact_mod_cast (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h))
  rw [mul_div_cancel₀ _ hp,sub_self]

theorem predictZero (A : Family) (i : ℕ) (f : LetterSet → ℝ)
    (stable : ∀ x y, past i x = past i y → f x = f y) :
    ∑ x ∈ A, f x * errorAt A i x = 0 := by
  have mem : ∀ x ∈ A, past i x ∈ A.image (past i) := fun _ h => mem_image_of_mem _ h
  rw [←sum_fiberwise_of_maps_to (g := past i) mem (fun x => f x * errorAt A i x)]
  apply sum_eq_zero
  intro s hs
  obtain ⟨y,_,hy⟩ := mem_image.mp hs
  change ∑ x ∈ fiber A i s, f x * errorAt A i x = 0
  calc
    _ = ∑ x ∈ fiber A i s, f y * errorAt A i x := by
      apply sum_congr rfl
      intro x hx
      rw [stable x y ((mem_filter.mp hx).2.trans hy.symm)]
    _ = 0 := by rw [← mul_sum,centers,mul_zero]

#print axioms avgRange
#print axioms errorRange
#print axioms forecastCost
#print axioms pastSign
#print axioms earlier
#print axioms pastError
#print axioms centers
#print axioms predictZero
end
end CutBounds
