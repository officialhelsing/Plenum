import WalkGraph
import Mathlib.Data.Finset.Lattice.Fold

namespace CutBounds.Ordered
open Finset
set_option autoImplicit false
variable {N : ℕ} {V : Type} [DecidableEq V] {cap : ℕ}

def dual (D : Graph N V) : Graph N V := {D with yes := D.no, no := D.yes}

variable {D : Graph N V} (l : Legal D cap) (start : D.root ≠ D.no)

omit [DecidableEq V] in
include l start in
theorem dualLegal : Legal (dual D) cap := by
  refine ⟨l.root,l.no,l.yes,l.different.symm,start,l.capTwo,l.haltN,l.haltY,?_⟩
  intro v m
  have h := l.step v m
  simp only [legalAt,dual] at h ⊢
  cases eq : D.cmd v <;> rw [eq] at h
  · exact h.symm
  · exact h
  · exact h

theorem exchange (det : fixed D) (x : Word (Fin N)) (v : V) (hv : v ∈ D.nodes) :
    wins (dualLegal l start) x v ↔ ¬ wins l x v := by
  have ok := l.step v hv
  unfold legalAt at ok
  cases e : D.cmd v with
  | halt =>
    rw [winHalt (dualLegal l start) x hv e,winHalt l x hv e]
    rw [e] at ok
    change v = D.no ↔ v ≠ D.yes
    rcases ok with rfl|rfl
    · simp [l.different]
    · simp [l.different.symm]
  | pick T => exact (det v hv T e).elim
  | ask i f =>
    rw [e] at ok
    rw [winAsk (dualLegal l start) x hv e,winAsk l x hv e]
    exact exchange det x _ (ok.2 (x i)).1
termination_by D.nodes.sup D.rank - D.rank v
decreasing_by
  have q := l.step v hv
  unfold legalAt at q
  rw [e] at q
  have a := q.2 (x i)
  have b := Finset.le_sup (f := D.rank) a.1
  omega

theorem dualAccept (det : fixed D) (x : Word (Fin N)) :
    Accepts (program (dualLegal l start)) x ↔ ¬ Accepts (program l) x :=
  exchange l start det x D.root l.root

#print axioms dualLegal
#print axioms exchange
#print axioms dualAccept
end CutBounds.Ordered
