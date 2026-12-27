import Decode
namespace CutBounds
open Finset TiltPair
set_option autoImplicit false
noncomputable section

def line (t c : ℕ) := (range t).filter (fun i => i ≤ c ∧ c-i < t)
def lRes (A : Family) (r : ℝ) (i : ℕ) (x : LetterSet) := r * errorAt A i x
def rRes (B : Family) (c i : ℕ) (y : LetterSet) := errorAt B (c-i) y

def Follows (i : ℕ) (f : LetterSet → ℝ) :=
  ∀ x y, past i x = past i y → f x = f y

theorem extremal (A : Family) (f : LetterSet → ℝ) (idx : ℕ → ℕ) (r : ℝ)
    {S : Finset ℕ} {i : ℕ} (hi : i ∈ S)
    (last : ∀ j ∈ S, j ≠ i → idx j < idx i) (before : Follows (idx i) f) :
    moment A f (fun j x => r * errorAt A (idx j) x) S = 0 := by
  let u := fun j x => r * errorAt A (idx j) x
  let w := fun x => (f x * r) * ∏ j ∈ S.erase i, u j x
  have h : Follows (idx i) w := by
    intro x y same
    have eq : (∏ j ∈ S.erase i, u j x) = ∏ j ∈ S.erase i, u j y := by
      apply prod_congr rfl
      intro j hj
      obtain ⟨ne,mem⟩ := mem_erase.mp hj
      exact congrArg (fun z => r*z) (pastError A (last j mem ne) same)
    unfold w
    rw [before x y same,eq]
  rw [←predictZero A (idx i) w h]
  apply sum_congr rfl
  intro x _
  change f x * (∏ j ∈ S, u j x) = w x * errorAt A (idx i) x
  rw [← mul_prod_erase _ _ hi]
  unfold w u
  ring

theorem fwdZero (A : Family) (r : ℝ) (f : LetterSet → ℝ)
    {S : Finset ℕ} {i : ℕ} (hi : i ∈ S)
    (before : ∀ j ∈ S, i ≤ j → Follows j f) :
    moment A f (lRes A r) S = 0 := by
  have hn : S.Nonempty := ⟨i,hi⟩
  have hm := S.max'_mem hn
  exact extremal A f id r hm
    (fun _ hj hne => lt_of_le_of_ne (le_max' _ _ hj) hne)
    (before _ hm (le_max' _ _ hi))

theorem revZero (B : Family) (c : ℕ) (g : LetterSet → ℝ)
    {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) (valid : ∀ j ∈ S, j ≤ c)
    (before : ∀ j ∈ S, j ≤ i → Follows (c-j) g) :
    moment B g (rRes B c) S = 0 := by
  have hn : S.Nonempty := ⟨i,hi⟩
  have hm := S.min'_mem hn
  have l : ∀ j ∈ S, j ≠ S.min' hn → c-j < c-S.min' hn := by
    intro j hj hne
    have := min'_le _ _ hj
    have := valid j hj
    omega
  unfold rRes
  simpa only [one_mul] using extremal B g (fun j => c-j) 1 hm l
    (before _ hm (min'_le _ _ hi))

def weight (A B : Family) (t c : ℕ) (r : ℝ) (x y : LetterSet) :=
  ∏ i ∈ line t c, (1 + lRes A r i x * rRes B c i y)

theorem positiveWeight (A B : Family) (t c : ℕ) {r : ℝ} (hr : r = 1/4 ∨ r = -(1/4))
    (x y : LetterSet) : 0 ≤ weight A B t c r x y := by
  apply prod_nonneg
  intro i _
  obtain ⟨a,b⟩ := errorRange A i x
  obtain ⟨d,e⟩ := errorRange B (c-i) y
  unfold lRes rRes
  rcases hr with h|h <;> rw [h] <;> nlinarith

theorem pairSum (A B : Family) (t c : ℕ) (r : ℝ) {j : ℕ} (hj : j ∈ line t c) :
    shifted A B (line t c) (signAt j) (signAt (c-j)) (lRes A r) (rRes B c) =
      (∑ x ∈ A, signAt j x) * (∑ y ∈ B, signAt (c-j) y) +
      r * (gain A j * gain B (c-j)) := by
  have h : ∀ i ∈ line t c, i ≤ c := fun _ h => (mem_filter.mp h).2.1
  have eq : (∑ x ∈ A, signAt j x * lRes A r j x) = r * gain A j := by
    rw [gain,mul_sum]
    apply sum_congr rfl
    intro x _
    unfold lRes
    ring
  rw [pair A B (line t c) _ _ _ _ j hj,eq,mul_assoc]
  · rfl
  · intro S _ i hi lt
    apply fwdZero _ _ _ hi
    intro k _ hik x y hs
    exact pastSign (lt.trans_le hik) hs
  · intro S sub i hi lt
    apply revZero _ _ _ hi (fun k hk => h k (sub hk))
    intro k _ hki x y hs
    have := h j hj
    exact pastSign (by omega : c-j < c-k) hs

#print axioms extremal
#print axioms fwdZero
#print axioms revZero
#print axioms positiveWeight
#print axioms pairSum
end
end CutBounds
