import Ordered

namespace CutBounds.Ordered
open Finset
set_option autoImplicit false
variable {N : ℕ} {V : Type} [DecidableEq V] {D : Graph N V} {cap : ℕ}
    (l : Legal D cap) (x : Word (Fin N))

def wins (v : V) := ∃ p, Route (program l) v D.yes p ∧ Reads (program l) x p

theorem winStep (v : V) (hv : v ∈ D.nodes) :
    wins l x v ↔ v = D.yes ∨ ∃ a ∈ arcs (D.cmd v), enabled x a.1 ∧ wins l x a.2 := by
  constructor
  · rintro ⟨p,h,ok⟩
    generalize eq : D.yes = w at h
    cases h with
    | nil => exact .inl rfl
    | @step e p z he tail =>
      subst w
      exact .inr ⟨e.2,((edgeMem D).mp he).2,ok _ List.mem_cons_self,
        p,tail,fun a ha => ok a (List.mem_cons_of_mem _ ha)⟩
  · rintro (rfl|⟨a,ha,en,p,h,ok⟩)
    · exact ⟨[],.nil _,by simp [Reads]⟩
    refine ⟨(v,a)::p,Route.step (G := program l) (e := (v,a)) ((edgeMem D).mpr ⟨hv,ha⟩) h,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|m
    · exact en
    exact ok e m

theorem winHalt {v : V} (hv : v ∈ D.nodes) (eq : D.cmd v = .halt) :
    wins l x v ↔ v = D.yes := by
  simp [winStep l x v hv,eq,arcs]

theorem winAsk {v : V} (hv : v ∈ D.nodes) {i : Fin N} {go : Bool → V}
    (eq : D.cmd v = .ask i go) : wins l x v ↔ wins l x (go (x i)) := by
  have ne : v ≠ D.yes := by
    rintro rfl
    rw [l.haltY] at eq
    contradiction
  rw [winStep l x v hv,eq,or_iff_right ne]
  constructor
  · rintro ⟨a,m,h,w⟩
    obtain ⟨b,_,rfl⟩ := mem_image.mp m
    have hb : x i = b := h
    rw [hb]
    exact w
  · intro w
    exact ⟨_,mem_image_of_mem _ (mem_univ (x i)),rfl,w⟩

theorem winPick {v : V} (hv : v ∈ D.nodes) {T : Finset V} (eq : D.cmd v = .pick T) :
    wins l x v ↔ ∃ u ∈ T, wins l x u := by
  have ne : v ≠ D.yes := by
    rintro rfl
    rw [l.haltY] at eq
    contradiction
  rw [winStep l x v hv,eq,or_iff_right ne]
  constructor
  · rintro ⟨a,m,_,w⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp m
    exact ⟨u,hu,w⟩
  · rintro ⟨u,hu,w⟩
    exact ⟨_,mem_image_of_mem _ hu,trivial,w⟩

#print axioms winStep
#print axioms winHalt
#print axioms winAsk
#print axioms winPick
end CutBounds.Ordered
