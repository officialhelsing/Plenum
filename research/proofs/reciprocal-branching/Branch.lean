import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.Field.Defs

namespace Branch
open Finset

variable {X K : Type} [Field K]

/-- Earlier columns are all permitted here, including ones that might be inactive. -/
def pivot (f : ℕ → X → K) (i : ℕ) (A : Set X) : Prop :=
  ∀ a : ℕ → K, ∃ x ∈ A, f i x ≠ ∑ j ∈ range i, a j * f j x

theorem upward {f : ℕ → X → K} {i : ℕ} {A B : Set X} (h : pivot f i A)
    (inc : A ⊆ B) : pivot f i B := by
  intro a
  obtain ⟨x, hx, val⟩ := h a
  exact ⟨x, inc hx, val⟩

theorem support {f : ℕ → X → K} {i : ℕ} {A : Set X} (h : pivot f i A) :
    ∃ x ∈ A, f i x ≠ 0 := by
  simpa using h (fun _ => 0)

def slot (d t a : ℕ) := d*t+a

theorem bounds {d u v t a : ℕ} (ha : a < d) (ht : t < v)
    (pay : d*v ≤ u) : t ≤ slot d t a ∧ slot d t a < u := by
  unfold slot
  have h := Nat.mul_le_mul_right t (show 1 ≤ d by omega)
  have h' := Nat.mul_le_mul_left d (show t+1 ≤ v by omega)
  rw [Nat.mul_add, Nat.mul_one] at h'
  omega

theorem unique {d t v a b : ℕ} (ha : a < d) (hb : b < d)
    (eq : slot d t a = slot d v b) : t = v ∧ a = b := by
  unfold slot at eq
  have strict : ∀ j k : ℕ, j < k → d*j+d ≤ d*k := by
    intro j k hj
    simpa [Nat.mul_add] using Nat.mul_le_mul_left d (show j+1 ≤ k by omega)
  have tv : t = v := by
    rcases lt_trichotomy t v with h | h | h
    · have := strict _ _ h
      omega
    · exact h
    · have := strict _ _ h
      omega
  subst v
  exact ⟨rfl, by omega⟩

/-- Triples are (witness index, threshold, child). Pairs are (index, threshold).
The child label is an ordinal among large children of this particular witness. -/
theorem contract (f : ℕ → X → K) (A : ℕ → Set X) (C : ℕ → ℕ → Set X)
    (w v d : ℕ → ℕ) (label : ℕ → ℕ → ℕ)
    (inc : ∀ t s, t ≤ s → A t ⊆ A s) (sub : ∀ t c, C t c ⊆ A t)
    (pay : ∀ i, d i * v i ≤ w i)
    (large : ∀ i t c, t < v i → (∃ x ∈ C t c, f i x ≠ 0) → label i c < d i)
    (dist : ∀ i a b, label i a < d i → label i b < d i → label i a = label i b → a = b)
    (children : Finset (ℕ × ℕ × ℕ)) (parents : Finset (ℕ × ℕ))
    (hchild : ∀ i t c, (i,t,c) ∈ children → t < v i ∧ pivot f i (C t c))
    (hparent : ∀ i s, s < w i → pivot f i (A s) → (i,s) ∈ parents) :
    children.card ≤ parents.card := by
  have live : ∀ i t c, (i,t,c) ∈ children → label i c < d i := by
    intro i t c h
    obtain ⟨ht, hp⟩ := hchild i t c h
    exact large i t c ht (support hp)
  refine card_le_card_of_injOn
    (fun p : ℕ × ℕ × ℕ => (p.1, slot (d p.1) p.2.1 (label p.1 p.2.2))) ?_ ?_
  · rintro ⟨i,t,c⟩ h
    obtain ⟨ht, hp⟩ := hchild i t c h
    obtain ⟨lo, hi⟩ := bounds (live i t c h) ht (pay i)
    exact hparent i _ hi (upward hp ((sub t c).trans (inc _ _ lo)))
  · rintro ⟨i,t,c⟩ hi ⟨j,u,b⟩ hj eq
    change (i,slot (d i) t (label i c)) = (j,slot (d j) u (label j b)) at eq
    have ij := congrArg Prod.fst eq
    change i = j at ij
    subst j
    have x := live i t c hi
    have y := live i u b hj
    obtain ⟨tu, lab⟩ := unique x y (congrArg Prod.snd eq)
    rw [tu, dist i c b x y lab]

/-- A node can debit a rank slot for continuing children or for small-witness
losses. The surviving rank is subtracted from the naive qP charge. -/
theorem addLevel (r children lost later q P B : ℕ)
    (dec : children ≤ r) (cost : lost + P * children ≤ q * P * r)
    (ind : later ≤ B * children) (positive : 1 ≤ q) (hb : P ≤ B) :
    lost + later ≤ ((q-1)*P+B)*r := by
  have slack := Nat.mul_le_mul_left (B-P) dec
  rw [Nat.sub_mul,Nat.sub_mul] at slack
  have a := Nat.mul_le_mul_right children hb
  have b := Nat.mul_le_mul_right r hb
  have aux : q*P = (q-1)*P+P := by
    simpa [Nat.add_mul] using congrArg (fun z => z * P) (show q = q-1+1 by omega)
  rw [aux, Nat.add_mul] at cost
  rw [Nat.add_mul]
  omega

end Branch

#print axioms Branch.upward
#print axioms Branch.support
#print axioms Branch.bounds
#print axioms Branch.unique
#print axioms Branch.contract
#print axioms Branch.addLevel
