import Std

namespace PairDeletion.Obstruction

/-- For a duplicate-free list of canonical residues, a<b selects one orientation. -/
def count (n : Nat) (A : List Nat) (r : Nat) : Nat :=
  (A.flatMap fun a => A.filter fun b => a < b && (a+b)%n == r).length

def histogram (n : Nat) (A : List Nat) : List Nat := (List.range n).map (count n A)

def answer (n : Nat) (A : List Nat) (d : Nat) : List Nat :=
  (List.range n).filter fun r => count n A r == 1 && count n (A.erase d) r == 0

def first := [0,1,2,3,4]
def second := [0,1,3,4,5]

theorem collision :
    first.Nodup ∧ second.Nodup ∧ 0 ∈ first ∧ 0 ∈ second ∧
    first.length = second.length ∧
    histogram 6 first = [1,2,1,2,2,2] ∧ histogram 6 second = histogram 6 first ∧
    answer 6 first 0 = [2] ∧ answer 6 second 0 = [] := by decide

/-- Even predicting only the number lost fails on one of these two
inputs for every deterministic decoder of every histogram-only encoding. -/
theorem every_histogram_decoder_fails {Q : Type} (encode : List Nat → Q)
    (decode : Q → Nat) :
    ∃ A ∈ [first,second], decode (encode (histogram 6 A)) ≠ (answer 6 A 0).length := by
  have hh : histogram 6 second = histogram 6 first := by decide
  by_cases h : decode (encode (histogram 6 first)) = 1
  · refine ⟨second, by simp, ?_⟩
    rw [hh,h]
    decide
  · exact ⟨first,by simp,h⟩

#print axioms collision
#print axioms every_histogram_decoder_fails

theorem odd_label_collision :
    histogram 9 [0,1,3,5,6] = histogram 9 [0,2,3,4,6] ∧
    answer 9 [0,1,3,5,6] 0 = [1,3,5] ∧ answer 9 [0,2,3,4,6] 0 = [2,3,4] := by decide

#print axioms odd_label_collision
end PairDeletion.Obstruction
