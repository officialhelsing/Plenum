import TerminalChoice
import Cost

namespace CutBounds.Ordered
open Finset
set_option autoImplicit false
open Filter Topology

/-- G.stop names the large-circuit terminal even when the caller regards
the other terminal as accepting. Every route to either obeys the budget. -/
theorem deterministicRange {n s r : ℕ → ℕ} (inf : Tendsto n atTop atTop)
    (valid : ∀ᶠ i in atTop, 0 < n i ∧ (n i)^2 ≤ s i ∧ s i ≤ 2^(n i)/n i)
    (few : Tendsto (fun i => (r i:ℝ)/mainTerm (s i)) atTop (𝓝 0)) :
    ∃ err : ℕ → ℝ, (∀ i, 0 ≤ err i) ∧
      Tendsto (fun i => err i / mainTerm (s i)) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∀ (full hard : Bool) {V E : Type} [DecidableEq V] [DecidableEq E]
        (G : Program (Addr (n i)) V E) (W : Finset V) (z : V),
        TotalBinary G W z → (∀ v, (outgoing G v).card ≤ 2) →
        (∀ p, Route G G.start G.stop p ∨ Route G G.start z p →
          (repeated G p).card ≤ r i) →
        (∀ x, arrives G x G.start (if hard then G.stop else z) ↔ if hard then
          ¬ realizable full (n i) (s i) x else realizable full (n i) (s i) x) →
        0 < G.edges.card ∧ mainTerm (s i) - err i ≤ binaryLog G.edges.card ∧
        mainTerm (s i) - err i ≤ binaryLog W.card := by
  obtain ⟨e,pos,rate,lower⟩ := lowerRange inf valid few
  refine ⟨fun i => e i + 32*s i,fun i => add_nonneg (pos i) (by positivity),?_,?_⟩
  · simp only [add_div]
    simpa only [add_zero] using rate.add (overhead inf valid)
  filter_upwards [valid,lower] with i hi low
  intro full hard V E dv de G W z det binary budget c
  have model' : vertexModel G W 2 :=
    ⟨det.root,det.hard,det.ends,le_rfl,fun v => .inl (binary v)⟩
  have correct' : ∀ x, Accepts G x ↔ ¬ realizable full (n i) (s i) x := by
    intro x
    cases hard
    · exact (uniqueTerminal det x _ det.root).trans (not_congr (c x))
    · exact c x
  obtain ⟨p,edges,nodes⟩ := low G full (fun path h => budget path (.inl h)) correct'
  have u := (sub_le_sub_right (le_max_right _ _) (e i)).trans (nodes W 2 model')
  have eq : binaryLog (↑(2:ℕ)) = 1 := by
    norm_num [binaryLog,div_self lnTwo.ne']
  rw [eq] at u
  have a : (1:ℝ) ≤ s i := by
    exact_mod_cast (sizeScale hi.1 hi.2.1 hi.2.2).1
  exact ⟨p,by linarith,by linarith⟩

#print axioms deterministicRange
end CutBounds.Ordered
