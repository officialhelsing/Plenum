import Runs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CutBounds.Ordered
open Finset
set_option autoImplicit false
variable {N : ℕ} {V : Type} [DecidableEq V]

inductive Cmd (N : ℕ) (V : Type)
  | halt
  | ask (i : Fin N) (go : Bool → V)
  | pick (T : Finset V)

abbrev Mark (N : ℕ) := Option (Fin N × Bool)
abbrev Arc (N : ℕ) (V : Type) := Mark N × V
abbrev Edge (N : ℕ) (V : Type) := V × Arc N V

def arcs : Cmd N V → Finset (Arc N V)
  | .halt => ∅
  | .ask i go => univ.image fun b => (some (i,b),go b)
  | .pick T => T.image fun u => (none,u)

def sites : Mark N → Finset (Fin N)
  | none => ∅
  | some (i,_) => {i}

def enabled (x : Word (Fin N)) : Mark N → Prop
  | none => True
  | some (i,b) => x i = b

structure Graph (N : ℕ) (V : Type) where
  nodes : Finset V
  root : V
  yes : V
  no : V
  level : V → ℕ
  rank : V → ℕ
  cmd : V → Cmd N V

variable (D : Graph N V)
def legalAt (cap : ℕ) (v : V) : Prop :=
  match D.cmd v with
  | .halt => v = D.yes ∨ v = D.no
  | .ask i go => D.level v = i.val ∧ ∀ b, go b ∈ D.nodes ∧
      D.rank v < D.rank (go b) ∧ i.val < D.level (go b)
  | .pick T => T.Nonempty ∧ T.card ≤ cap ∧ ∀ u ∈ T, u ∈ D.nodes ∧
      D.rank v < D.rank u ∧ D.level v ≤ D.level u

structure Legal (cap : ℕ) : Prop where
  root : D.root ∈ D.nodes
  yes : D.yes ∈ D.nodes
  no : D.no ∈ D.nodes
  different : D.yes ≠ D.no
  initial : D.root ≠ D.yes
  capTwo : 2 ≤ cap
  haltY : D.cmd D.yes = .halt
  haltN : D.cmd D.no = .halt
  step : ∀ v ∈ D.nodes, legalAt D cap v

def fixed : Prop := ∀ v ∈ D.nodes, ∀ T, D.cmd v ≠ .pick T

def edgeSet : Finset (Edge N V) :=
  D.nodes.biUnion fun v => (arcs (D.cmd v)).image (fun a => (v,a))

theorem edgeMem {v : V} {a : Arc N V} :
    (v,a) ∈ edgeSet D ↔ v ∈ D.nodes ∧ a ∈ arcs (D.cmd v) := by
  simp [edgeSet]

variable {D} {cap : ℕ} (l : Legal D cap)
include l

theorem validEdge {e : Edge N V} (he : e ∈ edgeSet D) :
    e.1 ∈ D.nodes ∧ e.2.2 ∈ D.nodes ∧ D.rank e.1 < D.rank e.2.2 ∧
    D.level e.1 ≤ D.level e.2.2 ∧
    ∀ i ∈ sites e.2.1, D.level e.1 = i.val ∧ i.val < D.level e.2.2 := by
  rcases e with ⟨v,a⟩
  obtain ⟨hv,ha⟩ := (edgeMem D).mp he
  have ok := l.step v hv
  unfold legalAt at ok
  cases eq : D.cmd v <;> rw [eq] at ha ok
  · simp [arcs] at ha
  · obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    have h := ok.2 b
    refine ⟨hv,h.1,h.2.1,le_trans ok.1.le h.2.2.le,?_⟩
    simpa [sites] using And.intro ok.1 h.2.2
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    have h := ok.2.2 u hu
    exact ⟨hv,h.1,h.2.1,h.2.2,by simp [sites]⟩

def program : Program (Fin N) V (Edge N V) where
  edges := edgeSet D
  src := Prod.fst
  dst := fun e => e.2.2
  start := D.root
  stop := D.yes
  distinct := l.initial
  rank := D.rank
  rise := fun _ he => (validEdge l he).2.2.1
  test := fun e => sites e.2.1
  one := by
    intro e _
    cases e.2.1 <;> simp [sites]
  enable := fun e x => enabled x e.2.1
  agree := by
    rintro ⟨v,m,w⟩ x y same hx
    cases m with
    | none => trivial
    | some p =>
      rcases p with ⟨i,b⟩
      exact (same i (by simp [sites])).trans hx

theorem ordered {v w : V} {p : List (Edge N V)}
    (h : Route (program l) v w p) :
    (∀ i ∈ seen (program l) p, D.level v ≤ i.val) ∧ repeated (program l) p = ∅ := by
  induction h with
  | nil => simp [seen,repeated]
  | @step e p z he _ ih =>
    have a := (validEdge l he).2.2.2
    constructor
    · intro i hi
      rcases mem_union.mp hi with t|t
      · exact (a.2 i t).1.le
      exact a.1.trans (ih.1 i t)
    · have dis : (program l).test e ∩ seen (program l) p = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨test,rest⟩ := mem_inter.mp hi
        exact (a.2 i test).2.not_ge (ih.1 i rest)
      rw [repeated,dis,ih.2,union_empty]

theorem readOnce : Restricted (program l) 0 := by
  intro p h
  rw [(ordered l h).2,card_empty]

#print axioms edgeMem
#print axioms validEdge
#print axioms ordered
#print axioms readOnce
end CutBounds.Ordered
