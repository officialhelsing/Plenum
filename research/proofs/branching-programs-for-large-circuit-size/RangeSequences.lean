import BudgetRange

namespace CutBounds
open Real Filter Topology
set_option autoImplicit false
noncomputable section

def cutLoss (n s r : ℕ) := lostAt (sliceLength n s) r s

variable {n s r : ℕ → ℕ}

theorem growingThreshold (inf : Tendsto n atTop atTop)
    (valid : ∀ᶠ i in atTop, admissible (n i) (s i)) :
    Tendsto s atTop atTop := by
  apply tendsto_atTop_mono' atTop _ inf
  filter_upwards [valid] with i ok
  exact (Nat.le_self_pow (by decide : 2 ≠ 0) (n i)).trans ok.2.1

theorem repeatedRatio (valid : ∀ᶠ i in atTop, admissible (n i) (s i))
    (large : ∀ᶠ i in atTop, (2:ℝ)^48 ≤ scaleOf (s i))
    (few : Tendsto (fun i => (r i:ℝ)/mainTerm (s i)) atTop (𝓝 0)) :
    minor (fun i => sliceLength (n i) (s i)) r := by
  unfold minor
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds few
    (Eventually.of_forall (fun i => by positivity))
  filter_upwards [valid,large] with i ok big
  have h := sliceComparison ok big
  exact div_le_div_of_nonneg_left (by positivity) h.2.1 h.2.2.1

theorem chargeRatio (valid : ∀ᶠ i in atTop, admissible (n i) (s i))
    (large : ∀ᶠ i in atTop, (2:ℝ)^48 ≤ scaleOf (s i))
    (few : minor (fun i => sliceLength (n i) (s i)) r) :
    Tendsto (fun i => (r i:ℝ)/mainTerm (s i)) atTop (𝓝 0) := by
  unfold minor at few
  have upper : Tendsto (fun i => 2*((r i:ℝ)/sliceLength (n i) (s i))) atTop (𝓝 0) := by
    simpa only [mul_zero] using few.const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · filter_upwards [valid,large] with i ok big
    exact div_nonneg (Nat.cast_nonneg _) (sliceComparison ok big).2.1.le
  filter_upwards [valid,large] with i ok big
  obtain ⟨_,a,b,c⟩ := sliceComparison ok big
  rw [← mul_div_assoc,div_le_div_iff₀ a (a.trans_le b)]
  linarith [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) (r i))]

/-- All numerical room, slice and address conditions have been discharged.
The first conclusion includes two spare bits for the final logarithms. -/
theorem rangedCut (inf : Tendsto n atTop atTop)
    (valid : ∀ᶠ i in atTop, admissible (n i) (s i))
    (few : Tendsto (fun i => (r i:ℝ)/mainTerm (s i)) atTop (𝓝 0)) :
    Tendsto (fun i => ((cutLoss (n i) (s i) (r i):ℝ)+2)/mainTerm (s i)) atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, ∀ {V E : Type} [DecidableEq V] [DecidableEq E]
      (G : Program (Addr (n i)) V E) (full : Bool),
      Restricted G (r i) → (∀ y, Accepts G y ↔ ¬ realizable full (n i) (s i) y) →
      sliceLength (n i) (s i) ≤ bitsUsed G.edges.card + cutLoss (n i) (s i) (r i) ∧
      ∀ W Δ, vertexModel G W Δ →
        sliceLength (n i) (s i) ≤ bitsUsed W.card + min (bitsUsed W.card) (bitsUsed Δ) +
          cutLoss (n i) (s i) (r i) := by
  have hi := growingThreshold inf valid
  have large := (growingScale hi).eventually (eventually_ge_atTop ((2:ℝ)^48))
  have ht : Tendsto (fun i => sliceLength (n i) (s i)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hi
    filter_upwards [valid,large] with i ok big
    exact (sliceComparison ok big).1
  obtain ⟨small,bound⟩ := uniformCut hi ht (repeatedRatio valid large few)
  constructor
  · have rate := chargeRatio valid large (minorAdd small (minorConst ht 2))
    simpa only [Nat.cast_add,Nat.cast_ofNat,cutLoss] using rate
  filter_upwards [valid,large,bound] with i ok big applyCut
  obtain ⟨hd,hl,ha,dense,size,room⟩ := fullRoom ok big
  intro V E dv de G full rep correct
  exact applyCut G full hd hl ha dense size room rep correct

#print axioms growingThreshold
#print axioms repeatedRatio
#print axioms chargeRatio
#print axioms rangedCut
end
end CutBounds

