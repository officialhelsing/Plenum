import UpperRange

namespace CutBounds.Ordered
open Finset
set_option autoImplicit false
open Filter Topology

/-- Both size estimates for existential acceptance of large circuit size.
The lower bound allows structural repeats and arbitrary order. The upper
graphs use one order, with zero repeats, and include two distinct sinks. -/
theorem sizeRange {n s r : ℕ → ℕ} (inf : Tendsto n atTop atTop)
    (valid : ∀ᶠ i in atTop, 0 < n i ∧ (n i)^2 ≤ s i ∧ s i ≤ 2^(n i)/n i)
    (few : Tendsto (fun i => (r i:ℝ)/mainTerm (s i)) atTop (𝓝 0)) :
    ∃ err : ℕ → ℝ, (∀ i, 0 ≤ err i) ∧
      Tendsto (fun i => err i / mainTerm (s i)) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∀ full : Bool,
      (∀ {V E : Type} [DecidableEq V] [DecidableEq E] (G : Program (Addr (n i)) V E),
        Restricted G (r i) → (∀ x, Accepts G x ↔ ¬ realizable full (n i) (s i) x) →
        0 < G.edges.card ∧ mainTerm (s i) - err i ≤ binaryLog G.edges.card ∧
        ∀ W Δ, vertexModel G W Δ →
          max (mainTerm (s i)/2) (mainTerm (s i)-binaryLog Δ) - err i ≤ binaryLog W.card) ∧
      (∀ Δ, 2 ≤ Δ → ∃ (V : Type) (_ : DecidableEq V) (D : Graph (2^(n i)) V) (l : Legal D Δ),
        (∀ x, Accepts (program l) x ↔ ¬ realizable full (n i) (s i) x) ∧
        Restricted (program l) 0 ∧ vertexModel (program l) D.nodes Δ ∧
        0 < D.nodes.card ∧
        binaryLog D.nodes.card ≤ max (mainTerm (s i)/2) (mainTerm (s i)-binaryLog Δ) + err i) ∧
      (∀ hard : Bool, ∃ (V : Type) (_ : DecidableEq V) (D : Graph (2^(n i)) V) (l : Legal D 2),
        fixed D ∧ (∀ x, Accepts (program l) x ↔ if hard then
          ¬ realizable full (n i) (s i) x else realizable full (n i) (s i) x) ∧
        Restricted (program l) 0 ∧ vertexModel (program l) D.nodes 2 ∧
        0 < D.nodes.card ∧ 0 < (program l).edges.card ∧
        binaryLog D.nodes.card ≤ mainTerm (s i) + err i ∧
        binaryLog (program l).edges.card ≤ mainTerm (s i) + err i) := by
  obtain ⟨e,pos,rate,lower⟩ := lowerRange inf valid few
  refine ⟨fun i => e i + 32*s i,fun i => add_nonneg (pos i) (by positivity),?_,?_⟩
  · simp only [add_div]
    simpa only [add_zero] using rate.add (overhead inf valid)
  filter_upwards [valid,lower,inf.eventually (eventually_ge_atTop 4)] with i ok low large
  intro full
  have le : e i ≤ e i + 32*s i := le_add_of_nonneg_right (by positivity)
  have ge : 32*(s i:ℝ) ≤ e i + 32*s i := le_add_of_nonneg_left (pos i)
  refine ⟨?_,?_,?_⟩
  · intro V E dv de G rep c
    obtain ⟨p,edges,w⟩ := low G full rep c
    exact ⟨p,(sub_le_sub_left le _).trans edges,fun W Δ h =>
      (sub_le_sub_left le _).trans (w W Δ h)⟩
  · intro Δ two
    obtain ⟨V,dv,D,l,c,a,m,p,w⟩ := cappedUpper large ok full Δ two
    exact ⟨V,dv,D,l,c,a,m,p,w.trans (add_le_add_right ge _)⟩
  · intro hard
    obtain ⟨V,dv,D,l,f,c,a,m,p,q,w,z⟩ := deterministicUpper large ok full hard
    exact ⟨V,dv,D,l,f,c,a,m,p,q,w.trans (add_le_add_right ge _),z.trans (add_le_add_right ge _)⟩

#print axioms sizeRange
end CutBounds.Ordered
