import Limits

namespace Rim
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity Avoidance.Single
open Boundary.TwoEnds PowerSeries
noncomputable section
variable {k : ℕ} (u v : Dict k)
set_option maxHeartbeats 2500000

def rich (u : Dict k) := (orientation u = 1 ∨ orientation u = -1) ∧ marker u = 2*orientation u
def bare (u : Dict k) := (orientation u = 1 ∨ orientation u = -1) ∧ marker u = 0

theorem twoKinds : ∀ x ∈ labels, ∀ y ∈ labels,
    x.2*y.1-y.2*x.1 = 2 ∨ x.2*y.1-y.2*x.1 = -2 →
    ((x.1 = 1 ∨ x.1 = -1) ∧ x.2 = 2*x.1) ∧ ((y.1 = 1 ∨ y.1 = -1) ∧ y.2 = 0) ∨
    ((y.1 = 1 ∨ y.1 = -1) ∧ y.2 = 2*y.1) ∧ ((x.1 = 1 ∨ x.1 = -1) ∧ x.2 = 0) := by
  decide

theorem kinds (hk : 0 < k) (h : defect u v = 2 ∨ defect u v = -2) :
    rich u ∧ bare v ∨ rich v ∧ bare u :=
  twoKinds (orientation u,marker u) (by rw [literal u hk]; apply table)
    (orientation v,marker v) (by rw [literal v hk]; apply table) h

theorem mid (hk : 2 ≤ k) (p q : Word) (hp : p.length = k+1)
    (e : coeff (k-2) (corr p q) = 1) :
    (p.drop (k-1)).headD false = q.tail.headD false := by
  have eq := read_match e
  rw [hp,show k+1-(k-2) = 3 by omega] at eq
  rw [show k-1 = (k-2)+1 by omega, ← List.drop_drop, eq]
  cases q with
  | nil => rfl
  | cons x q => cases q <;> rfl

/-- The inner letter must be simultaneously the penultimate and second bit. -/
def compatible (x z b d : Bool) (s : ℤ) : Prop :=
  (x = b → s = 1) ∧ (z = d → s = 1) ∧ (x = d → s = -1) ∧ (z = b → s = -1)
instance (x z b d : Bool) (s : ℤ) : Decidable (compatible x z b d s) := by
  unfold compatible; infer_instance

theorem endpoints : ∀ x y z w a b c d : Bool,
    let e := (code x y z w a b c d).1
    let f := (code x y z w a b c d).2
    let aa := matchTwo x y a b
    let ab := matchTwo x y c d
    let ba := matchTwo z w a b
    let bb := matchTwo z w c d
    (e = 1 ∨ e = -1) →
    (f = 2*e → (aa+ab+(ba+bb) = 2 ∧ (e*(aa+bb-ab-ba) = 2 ∨ e*(aa+bb-ab-ba) = -2) ∧
                compatible x z b d e)) ∧
    (f = 0 → (aa+ab+(ba+bb) = 0 ∧ aa+bb-ab-ba=0 ∧ compatible x z b d (-e))) := by
  decide

def pop (u : Dict k) (j : ℕ) := coeff (k-j) (Pop u)
def sig (u : Dict k) (j : ℕ) := orientation u * coeff (k-j) (Contrast.S u)
def midOK (u : Dict k) (s : ℤ) :=
  compatible ((u.p.drop (k-1)).headD false) ((u.q.drop (k-1)).headD false)
    (u.p.tail.headD false) (u.q.tail.headD false) s

theorem classify (hk : 0 < k) (hw : orientation u = 1 ∨ orientation u = -1) :
    (marker u = 2*orientation u →
      pop u 1 = 2 ∧ (sig u 1 = 2 ∨ sig u 1 = -2) ∧ midOK u (orientation u)) ∧
    (marker u = 0 → pop u 1 = 0 ∧ coeff (k-1) (Contrast.S u) = 0 ∧ midOK u (-orientation u)) := by
  have a₁ := congrArg Prod.fst (Boundary.TwoEnds.literal u hk)
  have a₂ := congrArg Prod.snd (Boundary.TwoEnds.literal u hk)
  change orientation u = _ at a₁
  change marker u = _ at a₂
  simp only [pop,sig,a₁,a₂,midOK,Pop,a,b,c,d,Contrast.S,signedSum,map_add,map_sub,
    readTwo hk _ _ u.hp u.hp,readTwo hk _ _ u.hp u.hq,readTwo hk _ _ u.hq u.hp,
    readTwo hk _ _ u.hq u.hq]
  rw [a₁] at hw
  exact endpoints _ _ _ _ _ _ _ _ hw

theorem inner (hk : 2 ≤ k) (w : ℤ) (h : midOK u w) :
    coeff (k-2) (Contrast.S u) = w * pop u 2 := by
  have da : coeff (k-2) (a u) = w * coeff (k-2) (a u) := by
    rcases bit u.p u.p (k-2) with e|e
    · simp [a,e]
    · rw [h.1 (mid hk _ _ u.hp e),one_mul]
  have db : -(coeff (k-2) (b u)) = w * coeff (k-2) (b u) := by
    rcases bit u.p u.q (k-2) with e|e
    · simp [b,e]
    · rw [h.2.2.1 (mid hk _ _ u.hp e),neg_one_mul]
  have dc : -(coeff (k-2) (c u)) = w * coeff (k-2) (c u) := by
    rcases bit u.q u.p (k-2) with e|e
    · simp [c,e]
    · rw [h.2.2.2 (mid hk _ _ u.hq e),neg_one_mul]
  have dd : coeff (k-2) (d u) = w * coeff (k-2) (d u) := by
    rcases bit u.q u.q (k-2) with e|e
    · simp [d,e]
    · rw [h.2.1 (mid hk _ _ u.hq e),one_mul]
  change coeff (k-2) (a u + d u - b u - c u) = _
  simp only [pop,Pop,map_sub,map_add]
  linear_combination da+db+dc+dd

#print axioms kinds
#print axioms classify
#print axioms inner
end
end Rim
