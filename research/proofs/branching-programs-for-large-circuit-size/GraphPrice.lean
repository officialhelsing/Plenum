import Ordered
import NodeBudget

namespace CutBounds.Ordered
open Finset
set_option autoImplicit false
variable {N : ℕ} {V : Type} [DecidableEq V] {D : Graph N V} {cap : ℕ}
    (l : Legal D cap)

include l in
theorem choices (v : V) (hv : v ∈ D.nodes) :
    (arcs (D.cmd v)).card ≤ cap ∧
    ((arcs (D.cmd v)).card ≤ 2 ∨ ∀ a ∈ arcs (D.cmd v), ∀ x, enabled x a.1) := by
  have h := l.step v hv
  unfold legalAt at h
  cases eq : D.cmd v with
  | halt => simp [arcs]
  | ask i f =>
    have m : (arcs (.ask i f)).card ≤ 2 := card_image_le.trans (by simp)
    exact ⟨m.trans l.capTwo,.inl m⟩
  | pick T =>
    rw [eq] at h
    refine ⟨card_image_le.trans h.2.1,.inr ?_⟩
    intro a ha _
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    trivial

include l in
theorem edgePrice : (program l).edges.card ≤ D.nodes.card * cap := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _v ∈ D.nodes, cap := sum_le_sum fun v hv => card_image_le.trans (choices l v hv).1
    _ = _ := by simp

theorem model : vertexModel (program l) D.nodes cap := by
  refine ⟨l.root,l.yes,fun e he => ⟨(validEdge l he).1,(validEdge l he).2.1⟩,l.capTwo,?_⟩
  intro v
  let E := outgoing (program l) v
  have get : ∀ e ∈ E, v ∈ D.nodes ∧ e.2 ∈ arcs (D.cmd v) := by
    intro e he
    obtain ⟨m,eq⟩ := mem_filter.mp he
    rw [← show e.1 = v from eq]
    exact (edgeMem D).mp m
  have price : E.card ≤ (arcs (D.cmd v)).card := by
    have sub : E ⊆ (arcs (D.cmd v)).image (fun a => (v,a)) := by
      intro e he
      exact mem_image.mpr ⟨e.2,(get e he).2,Prod.ext
        (show e.1 = v from (mem_filter.mp he).2).symm rfl⟩
    exact (card_le_card sub).trans card_image_le
  by_cases small : E.card ≤ 2
  · exact .inl small
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < E.card by omega)
  obtain ⟨size,kind⟩ := choices l v (get e he).1
  exact .inr ⟨fun a ha => kind.resolve_left (fun h => small (price.trans h)) _ (get a ha).2,
    card_image_le.trans (price.trans size)⟩

#print axioms choices
#print axioms edgePrice
#print axioms model
end CutBounds.Ordered
