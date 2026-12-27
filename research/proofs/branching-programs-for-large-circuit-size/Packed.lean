import OrbitScore

namespace CutBounds
open Finset
set_option autoImplicit false
noncomputable section

def atBit (x : LetterSet) (i : ℕ) := decide (i ∈ x)
def keepBits (t c : ℕ) (x : LetterSet) (j : ℕ) :=
  atBit x (if j < firstRight c then j else j + rightCount t c)
def xorBits (c : ℕ) (x : LetterSet) (j : ℕ) :=
  let i := firstRight c + j
  xor (atBit x i) (atBit x (c-i))
def dropSite (t c i : ℕ) : Prop :=
  firstRight c ≤ i ∧ i < firstRight c + rightCount t c
instance decideDrop (t c i : ℕ) : Decidable (dropSite t c i) := by
  unfold dropSite
  infer_instance
def address (t c i : ℕ) :=
  if i < firstRight c then i else if dropSite t c i then c-i else i-rightCount t c
def zeroPad (t : ℕ) (f : ℕ → Bool) (i : ℕ) := if i < t then f i else false
def unpackBits (t c : ℕ) (f g : ℕ → Bool) (i : ℕ) :=
  if i < t then
    xor (f (address t c i)) (if dropSite t c i then g (i-firstRight c) else false)
  else false

theorem keptAddr (t c i : ℕ) (hi : i < t) :
    address t c i < t - rightCount t c := by
  unfold address
  split_ifs <;> simp only [dropSite,rightCount,firstRight] at * <;> omega

theorem xorAddr (t c i : ℕ) (h : dropSite t c i) :
    i-firstRight c < rightCount t c := by
  unfold dropSite at h
  omega

theorem decodeTable (t c : ℕ) (x : LetterSet) :
    unpackBits t c (zeroPad (t-rightCount t c) (keepBits t c x))
      (zeroPad (rightCount t c) (xorBits c x)) = zeroPad t (atBit x) := by
  funext i
  by_cases hi : i < t
  · simp only [unpackBits,zeroPad,if_pos hi,if_pos (keptAddr t c i hi)]
    by_cases hd : dropSite t c i
    · have h := hd
      unfold dropSite rightCount firstRight at h
      have le : firstRight c ≤ i := hd.1
      have small : c-i < firstRight c := by unfold firstRight; omega
      simp only [if_pos hd,if_pos (xorAddr t c i hd),address,if_neg (not_lt.mpr le),
        keepBits,if_pos small,xorBits,Nat.add_sub_of_le le]
      cases atBit x i <;> cases atBit x (c-i) <;> rfl
    · rw [if_neg hd]
      have h := hd
      unfold dropSite at h
      by_cases low : i < firstRight c
      · simp [address,low,keepBits]
      · have e : ¬ i-rightCount t c < firstRight c := by omega
        have le : rightCount t c ≤ i := by omega
        simp [address,low,hd,keepBits,e,Nat.sub_add_cancel le]
  · simp [unpackBits,hi,zeroPad]

theorem xorSign (c : ℕ) (x : LetterSet) (j : ℕ) :
    prodAt c x (firstRight c+j) = if xorBits c x j then -1 else 1 := by
  unfold prodAt xorBits atBit signAt
  by_cases a : firstRight c+j ∈ x <;> by_cases b : c-(firstRight c+j) ∈ x <;>
    norm_num [a,b]

theorem halfByOffset (t c : ℕ) (x : LetterSet) :
    halfScore t c x =
    ∑ j ∈ range (rightCount t c), (if xorBits c x j then (-1:ℝ) else 1) := by
  symm
  apply sum_bij (fun i _ => firstRight c + i)
  · intro i hi
    rw [rightRange]
    rw [mem_range] at hi
    omega
  · intro i _ j _ eq
    omega
  · intro i hi
    rw [rightRange] at hi
    exact ⟨i-firstRight c,mem_range.mpr (by omega),by omega⟩
  · exact fun i _ => (xorSign c x i).symm

#print axioms keptAddr
#print axioms xorAddr
#print axioms decodeTable
#print axioms xorSign
#print axioms halfByOffset
end
end CutBounds

