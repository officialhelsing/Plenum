import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Fin.VecNotation

namespace PairDeletion.FourPoints

abbrev Edge := Fin 3 × Fin 2

/-- The three partitions of a labelled four-element set into opposite pairs. -/
def ends (e : Edge) : Fin 4 × Fin 4 :=
  (![![(0,1),(2,3)], ![(0,2),(1,3)], ![(0,3),(1,2)]] : Fin 3 → Fin 2 → Fin 4 × Fin 4)
    e.1 e.2

def opposite (e : Edge) : Edge := (e.1, (![1,0] : Fin 2 → Fin 2) e.2)
def incident (e : Edge) (d : Fin 4) : Bool := (ends e).1 == d || (ends e).2 == d

theorem enumerates_pairs : ∀ i j : Fin 4, i < j → ∃ e : Edge,
    ends e = (i,j) ∧ ∀ f : Edge, ends f = (i,j) → f=e := by decide
theorem ordered_edges : ∀ e : Edge, (ends e).1 < (ends e).2 := by decide

private theorem overlap : ∀ e f : Edge, e ≠ f → opposite e ≠ f →
    (ends e).1 = (ends f).1 ∨ (ends e).1 = (ends f).2 ∨
    (ends e).2 = (ends f).1 ∨ (ends e).2 = (ends f).2 := by decide

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
def weight (p : Fin 4 → G) (e : Edge) := p (ends e).1 + p (ends e).2

def single (p : Fin 4 → G) (e : Edge) : Bool :=
  decide (∀ f : Edge, weight p e = weight p f → e=f)

private theorem single_iff (p : Fin 4 → G) (hp : Function.Injective p) (e : Edge) :
    single p e = true ↔ weight p e ≠ weight p (opposite e) := by
  have opp : ∀ i : Edge, i ≠ opposite i := by decide
  simp only [single, decide_eq_true_eq]
  constructor
  · intro h he
    exact opp e (h _ he)
  · intro hn f he
    by_contra ne
    have hne : opposite e ≠ f := by rintro rfl; exact hn he
    have left := ordered_edges e
    have right := ordered_edges f
    have edges_inj : ∀ i j : Edge, ends i = ends j → i=j := by decide
    apply ne
    apply edges_inj
    change p _ + p _ = p _ + p _ at he
    rcases overlap e f ne hne with h | h | h | h
    · rw [h] at he
      exact Prod.ext h (hp (add_left_cancel he))
    · rw [h,add_comm (p (ends f).1)] at he
      have rev := hp (add_left_cancel he)
      omega
    · rw [h,add_comm (p (ends e).1)] at he
      have rev := hp (add_left_cancel he)
      omega
    · rw [h] at he
      exact Prod.ext (hp (add_right_cancel he)) h

def uniqueCount (p : Fin 4 → G) := (Finset.univ.filter (single p ·)).card
def lossCount (p : Fin 4 → G) (d : Fin 4) :=
  (Finset.univ.filter (fun e => single p e && incident e d)).card

/-- Twice the mark's loss is the number of singleton residues. The six edges
enumerate each unordered distinct pair once. A singleton residue has one edge. -/
theorem twice_loss_eq_unique (p : Fin 4 → G) (hp : Function.Injective p) (d : Fin 4) :
    2*lossCount p d = uniqueCount p := by
  let mask : Fin 3 → Bool := fun i => single p (i,0)
  have opposite_invariant (e : Edge) : single p e = single p (opposite e) := by
    apply Bool.eq_iff_iff.mpr
    rw [single_iff p hp, single_iff p hp]
    have invol : ∀ i : Edge, opposite (opposite i) = i := by decide
    rw [invol, ne_comm]
  have hmask (e : Edge) : single p e = mask e.1 := by
    obtain ⟨i,j⟩ := e
    have hj : j=0 ∨ j=1 := by omega
    rcases hj with rfl | rfl
    · rfl
    · exact opposite_invariant (i,1)
  have combinatorial : ∀ (b : Fin 3 → Bool) (v : Fin 4),
      2*(Finset.univ.filter (fun e : Edge => b e.1 && incident e v)).card =
        (Finset.univ.filter (fun e : Edge => b e.1)).card := by decide
  simpa only [lossCount,uniqueCount,hmask] using combinatorial mask d

#print axioms twice_loss_eq_unique
end PairDeletion.FourPoints
