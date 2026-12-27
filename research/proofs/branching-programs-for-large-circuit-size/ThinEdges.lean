import Runs

namespace CutBounds
open Finset
set_option autoImplicit false
noncomputable section

variable {ι V E : Type} (G : Program ι V E) {H : Finset E}

/-- A retained edge with the same endpoints must still work on the
given input. The replacement need not be chosen uniformly in the input. -/
def coversEdges (H : Finset E) : Prop :=
  ∀ e ∈ G.edges, ∀ x, G.enable e x →
    ∃ a ∈ H, G.src a = G.src e ∧ G.dst a = G.dst e ∧ G.enable a x

def narrow (sub : H ⊆ G.edges) : Program ι V E :=
  { G with
    edges := H
    rise := fun e he => G.rise e (sub he)
    one := fun e he => G.one e (sub he) }

theorem liftRoute (sub : H ⊆ G.edges) {u v : V} {p : List E}
    (path : Route (narrow G sub) u v p) : Route G u v p := by
  induction path with
  | nil => exact .nil _
  | step he _ ih => exact Route.step (sub he) ih

theorem mirrorRoute (sub : H ⊆ G.edges) (cover : coversEdges G H)
    {u v : V} {p : List E} {x : Word ι} (path : Route G u v p) (read : Reads G x p) :
    ∃ q, Route (narrow G sub) u v q ∧ Reads (narrow G sub) x q := by
  induction path with
  | nil => exact ⟨[],.nil _,by simp [Reads]⟩
  | @step e p z he _ ih =>
    obtain ⟨q,route,used⟩ := ih (fun a ha => read a (List.mem_cons_of_mem _ ha))
    obtain ⟨a,ha,src,dst,ok⟩ := cover e he x (read e (by simp))
    refine ⟨a::q,?_,?_⟩
    · rw [← src]
      rw [← dst] at route
      exact Route.step (G := narrow G sub) (e := a) ha route
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|t
      · exact ok
      exact used b t

theorem narrowCorrect (sub : H ⊆ G.edges) (cover : coversEdges G H) (x : Word ι) :
    Accepts (narrow G sub) x ↔ Accepts G x := by
  constructor
  · rintro ⟨p,path,read⟩
    exact ⟨p,liftRoute G sub path,read⟩
  · rintro ⟨p,path,read⟩
    exact mirrorRoute G sub cover path read

theorem narrowRestricted [DecidableEq ι] (sub : H ⊆ G.edges)
    {r : ℕ} (budget : Restricted G r) : Restricted (narrow G sub) r := by
  have same (p : List E) : seen (narrow G sub) p = seen G p ∧
      repeated (narrow G sub) p = repeated G p := by
    induction p with
    | nil => exact ⟨rfl,rfl⟩
    | cons e t ih =>
      simp only [seen,repeated,ih.1,ih.2]
      exact ⟨rfl,rfl⟩
  intro p path
  rw [(same p).2]
  exact budget p (liftRoute G sub path)

#print axioms liftRoute
#print axioms mirrorRoute
#print axioms narrowCorrect
#print axioms narrowRestricted
end
end CutBounds

