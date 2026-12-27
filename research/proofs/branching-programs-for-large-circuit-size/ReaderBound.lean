import OneInput
import Reflection

namespace CutBounds
open Finset
set_option autoImplicit false
noncomputable section

variable {t : ℕ}

def unpack (D : Finset (Fin t)) : LetterSet := D.image Fin.val

theorem unpackInjective : Function.Injective (unpack (t := t)) := by
  intro A B h
  ext i
  have e : i.val ∈ unpack A ↔ i.val ∈ unpack B := by rw [h]
  have back (U : Finset (Fin t)) : i.val ∈ unpack U ↔ i ∈ U := by
    constructor
    · intro hi
      obtain ⟨j,hj,eq⟩ := mem_image.mp hi
      exact Fin.ext eq ▸ hj
    · intro hi
      exact mem_image_of_mem Fin.val hi
  simpa only [back] using e

theorem inRange (S : Finset (Finset (Fin t))) :
    ∀ x ∈ S.image unpack, x ⊆ range t := by
  intro x hx j hj
  obtain ⟨D,_,rfl⟩ := mem_image.mp hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  exact mem_range.mpr i.isLt

theorem splitOn (P : Finset (Fin t)) (x y : Word (Fin t)) :
    Disjoint (unpack (bits P x)) (unpack (bits (univ \ P) y)) ∧
    unpack (bits P x) ∪ unpack (bits (univ \ P) y) =
      unpack (bits univ (merge P x y)) := by
  constructor
  · rw [disjoint_left]
    intro i hi hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,he⟩ := mem_image.mp hj
    have h : b = a := Fin.ext he
    subst b
    exact (mem_sdiff.mp (mem_filter.mp hb).1).2 (mem_filter.mp ha).1
  · unfold unpack
    rw [← image_union]
    congr 1
    ext i
    by_cases h : i ∈ P <;> simp [bits,merge,h]

/-- Ordered sum. Every ordinary pair occurs twice and a present fixed point
contributes one. Changing the sign convention on all bits has no effect. -/
def Flat (t : ℕ) (T : ℝ) (x : Word (Fin t)) :=
  ∀ c ∈ range (2*t), -T ≤ score t c (unpack (bits univ x)) ∧
    score t c (unpack (bits univ x)) ≤ T

theorem projectionFromScores (T : ℝ) (k b : ℕ)
    (rate : 16 * t * T ≤ (k:ℝ)^2)
    (amount : 2 * choices t k ≤ 2^b) : SmallProduct (Flat t T) b := by
  intro P S good
  let A := S.image (bits P)
  let B := S.image (bits (univ \ P))
  have apart : ∀ x ∈ A.image unpack, ∀ y ∈ B.image unpack, Disjoint x y := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp ha
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
    obtain ⟨w,_,rfl⟩ := mem_image.mp hd
    exact (splitOn P z w).1
  have quiet : Quiet (A.image unpack) (B.image unpack) t T := by
    intro c hc x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
    rw [(splitOn P z w).2]
    exact good z hz w hw c hc
  have h := smallProjection _ _ t k T (inRange A) (inRange B) apart quiet rate
  rw [card_image_of_injective _ unpackInjective, card_image_of_injective _ unpackInjective] at h
  exact h.imp (fun a => a.trans amount) (fun a => a.trans amount)

/-- A complete finite implication from ordered reflection bounds on accepted
words to a lower bound on edges. No input-distribution or uniformity promise. -/
theorem readerBound {V E : Type} [DecidableEq E] (G : Program (Fin t) V E)
    (S : Finset (Word (Fin t))) (r k b : ℕ) (T : ℝ)
    (budget : Restricted G r) (success : ∀ x ∈ S, Accepts G x)
    (quiet : ∀ x, Accepts G x → Flat t T x) (rate : 16 * t * T ≤ (k:ℝ)^2)
    (amount : 2 * choices t k ≤ 2^b) :
    S.card ≤ G.edges.card * (price t r (2*b+1))^2 *
      2^(2*(2*b+1)+2*(r+(2*b+1))+1) := by
  simpa only [Fintype.card_fin] using fromProducts G S success quiet
    (projectionFromScores T k b rate amount) budget

#print axioms unpackInjective
#print axioms inRange
#print axioms splitOn
#print axioms projectionFromScores
#print axioms readerBound
end
end CutBounds
