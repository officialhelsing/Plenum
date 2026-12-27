import SuffixChoice

namespace CutBounds
open Finset
set_option autoImplicit false
variable {N : ℕ} {β : Type} [AddCommGroup β]

/-- From position j, each move reads exactly j and goes to j+1. -/
inductive ResidualWalk (x : Word (Fin N)) (f : Fin N → β) : ℕ → β → Prop
  | done : ResidualWalk x f N 0
  | query {j : ℕ} {h : β} (lt : j < N) :
      ResidualWalk x f (j+1) (h - if x ⟨j,lt⟩ then f ⟨j,lt⟩ else 0) →
      ResidualWalk x f j h

theorem peelSuffix (x : Word (Fin N)) (f : Fin N → β) (i : Fin N) :
    weigh (afterCut i.val x) f =
    (if x i then f i else 0) + weigh (afterCut (i.val+1) x) f := by
  have step (k : Fin N) :
      (if afterCut i.val x k then f k else 0) =
      (if k = i then (if x i then f i else 0) else 0) +
      (if afterCut (i.val+1) x k then f k else 0) := by
    by_cases e : k = i
    · subst k
      simp [afterCut]
    have ne : k.val ≠ i.val := fun a => e (Fin.ext a)
    have w : k.val < i.val+1 ↔ k.val < i.val := by omega
    simp [afterCut,e,w]
  unfold weigh
  simp_rw [step]
  rw [sum_add_distrib]
  simp

theorem walkValue (x : Word (Fin N)) (f : Fin N → β) {j : ℕ} (hj : j ≤ N) (h : β) :
    ResidualWalk x f j h ↔ h - weigh (afterCut j x) f = 0 := by
  constructor
  · intro t
    induction t with
    | done =>
      have e (i : Fin N) : afterCut N x i = false := by simp [afterCut,i.isLt]
      simp [weigh,e]
    | @query i v lt _ ih =>
      rw [peelSuffix x f ⟨i,lt⟩, ← sub_sub]
      exact ih lt
  · intro e
    by_cases lt : j < N
    · apply ResidualWalk.query lt
      apply (walkValue x f (j := j+1) lt _).mpr
      rw [peelSuffix x f ⟨j,lt⟩, ← sub_sub] at e
      exact e
    have eq : j = N := by omega
    subst j
    have a (i : Fin N) : afterCut N x i = false := by simp [afterCut,i.isLt]
    simp [weigh,a] at e
    subst h
    exact .done
termination_by N-j

theorem suffixWalks (β : Type) [AddCommGroup β] [Fintype β] [DecidableEq β]
    (Y : Finset (Word (Fin N))) {j : ℕ} (hj : j ≤ N) :
    ∃ S : Finset (Fin N → β), S.card ≤ N+1 ∧
      ∀ x : Word (Fin N), 2*(forbiddenAt Y j x).card ≤ Fintype.card β →
        (x ∉ Y ↔ ∃ f ∈ S, ∃ h : β, h ∉ blocked Y j x f ∧ ResidualWalk x f j h) := by
  obtain ⟨S,size,ok⟩ := commonSuffix β Y j
  refine ⟨S,size,?_⟩
  intro x light
  simp_rw [walkValue x _ hj]
  exact ok x light

#print axioms peelSuffix
#print axioms walkValue
#print axioms suffixWalks
end CutBounds
