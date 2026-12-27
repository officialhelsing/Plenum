import Runs
import Mathlib.Data.Finset.Lattice.Fold

namespace CutBounds.Ordered
open Finset
set_option autoImplicit false
variable {ι V E : Type} (G : Program ι V E)

/-- No ordering restriction. The two sinks are named by the circuit-size
outcome they certify. A deterministic query has one enabled destination. -/
structure TotalBinary (W : Finset V) (other : V) : Prop where
  root : G.start ∈ W
  hard : G.stop ∈ W
  easy : other ∈ W
  distinct : G.stop ≠ other
  ends : ∀ e ∈ G.edges, G.src e ∈ W ∧ G.dst e ∈ W
  closed : ∀ e ∈ G.edges, G.src e ≠ G.stop ∧ G.src e ≠ other
  total : ∀ v ∈ W, v ≠ G.stop → v ≠ other →
    ∀ x, ∃ e ∈ G.edges, G.src e = v ∧ G.enable e x
  single : ∀ e ∈ G.edges, ∀ d ∈ G.edges, G.src e = G.src d →
    ∀ x, G.enable e x → G.enable d x → G.dst e = G.dst d

def arrives (x : Word ι) (v w : V) := ∃ p, Route G v w p ∧ Reads G x p

theorem unfoldArrival (x : Word ι) (v w : V) :
    arrives G x v w ↔ v = w ∨
      ∃ e ∈ G.edges, G.src e = v ∧ G.enable e x ∧ arrives G x (G.dst e) w := by
  constructor
  · rintro ⟨p,h,ok⟩
    cases h with
    | nil => exact .inl rfl
    | @step e p z he tail =>
      exact .inr ⟨e,he,rfl,ok _ List.mem_cons_self,p,tail,
        fun a ha => ok a (List.mem_cons_of_mem _ ha)⟩
  · rintro (rfl|⟨e,m,rfl,en,p,h,ok⟩)
    · exact ⟨[],.nil _,by simp [Reads]⟩
    refine ⟨e::p,Route.step (G := G) (e := e) m h,?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl|a
    · exact en
    exact ok d a

variable {G} {W : Finset V} {z : V} (a : TotalBinary G W z)
include a

theorem uniqueTerminal (x : Word ι) (v : V) (hv : v ∈ W) :
    arrives G x v G.stop ↔ ¬ arrives G x v z := by
  by_cases h : v = G.stop
  · rw [unfoldArrival,unfoldArrival G x v z]
    refine iff_of_true (.inl h) ?_
    rintro (e|⟨e,m,q,_⟩)
    · exact a.distinct (h.symm.trans e)
    exact (a.closed e m).1 (q.trans h)
  by_cases t : v = z
  · rw [unfoldArrival,unfoldArrival G x v z]
    refine iff_of_false ?_ (not_not.mpr (.inl t))
    rintro (e|⟨e,m,q,_⟩)
    · exact h e
    exact (a.closed e m).2 (q.trans t)
  obtain ⟨e,m,q,en⟩ := a.total v hv h t x
  have step (w : V) (ne : v ≠ w) : arrives G x v w ↔ arrives G x (G.dst e) w := by
    rw [unfoldArrival,or_iff_right ne]
    constructor
    · rintro ⟨d,md,r,y,ok⟩
      rw [a.single e m d md (q.trans r.symm) x en y]
      exact ok
    exact fun ok => ⟨e,m,q,en,ok⟩
  rw [step _ h,step _ t]
  exact uniqueTerminal x _ (a.ends e m).2
termination_by W.sup G.rank - G.rank v
decreasing_by
  have b := Finset.le_sup (f := G.rank) (a.ends e m).2
  have c := G.rise e m
  rw [q] at c
  omega

#print axioms unfoldArrival
#print axioms uniqueTerminal
end CutBounds.Ordered
