import EveryStep
import Diagonal
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1800000
open scoped Classical

open Boundary.TwoEnds Exchange.Diagonal
def back (k : ℕ) (X : ℕ → Option Bool) (j : ℕ) := X (k-j)
def Separate (u : Dict k) :=
    Apart (stream u.p) (stream u.q) ∧ Apart (back k (stream u.p)) (back k (stream u.q))

theorem late (hk : 3≤k) (pre : Shared u v) (diff : ¬Identical u v) :
    ∃ i, k-1≤i ∧ i≤k ∧ coeff i (Contrast.S u)≠0 := by
  by_contra! bad
  have end₁ := bad k (by omega) le_rfl
  rw [(capS u).top] at end₁
  have eq : orientation u=0 := by omega
  apply diff
  apply (Atlas.last_bit u v hk pre).2.mpr
  rw [eq,mul_zero,marker,bad (k-1) le_rfl (by omega),sub_zero,mul_assoc]
  omega

theorem separate (hk : 3≤k) (pre : Shared u v) (diff : ¬Identical u v) :
    Separate u := by
  obtain ⟨i,lo,hi,nz⟩ := late hk pre diff
  have hp : Member u u.p := .inl rfl
  have hq : Member u u.q := .inr rfl
  have equal (w z x y : Word) (q : Edge w z i ↔ Edge x y i) :
      coeff i (corr w z)=coeff i (corr x y) := by
    unfold Edge at q
    have a₁ := bit w z i
    have a₂ := bit x y i
    omega
  constructor
  · intro eq
    have pair (x : Word) (hx : Member u x) :
        coeff i (corr x u.p)=coeff i (corr x u.q) := by
      apply equal
      rw [Edge,Edge,literal_hit hx.len u.hp hi,literal_hit hx.len u.hq hi]
      constructor
      · exact fun a j hj => (a j hj).trans (eq j (by omega))
      exact fun a j hj => (a j hj).trans (eq j (by omega)).symm
    apply nz
    simp only [Contrast.S,signedSum,map_add,map_sub,pair u.p hp,pair u.q hq]
    ring
  · intro eq
    have same (j : ℕ) (le : i+j<k+1) : stream u.p (i+j)=stream u.q (i+j) := by
      have e := eq (k-(i+j)) (by omega)
      unfold back at e
      rwa [show k-(k-(i+j))=i+j by omega] at e
    have pair (x : Word) (hx : Member u x) :
        coeff i (corr u.p x)=coeff i (corr u.q x) := by
      apply equal
      rw [Edge,Edge,literal_hit u.hp hx.len hi,literal_hit u.hq hx.len hi]
      constructor
      · exact fun a j hj => (same j hj).symm.trans (a j hj)
      exact fun a j hj => (same j hj).trans (a j hj)
    apply nz
    simp only [Contrast.S,signedSum,map_add,map_sub,pair u.p hp,pair u.q hq]
    ring

theorem Separate.swapped (s : Separate u) : Separate (sw u) :=
  ⟨fun e => s.1 fun i h => (e i h).symm,fun e => s.2 fun i h => (e i h).symm⟩

#print axioms separate
end
end Exchange.Reentry
