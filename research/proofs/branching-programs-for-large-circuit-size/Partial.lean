import LowerRange

namespace CutBounds.Ordered
open Finset
set_option autoImplicit false
open Filter Topology

theorem positiveCount {S E U d : ℕ} (nonempty : 0 < S) (count : S ≤ E*U^2*2^d) :
    0 < E ∧ binaryLog S ≤ binaryLog E + ((2*bitsUsed U+d+1 : ℕ):ℝ) := by
  have pos : 0 < E := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at count
    omega
  have bound : S ≤ 2^(bitsUsed E + 2*bitsUsed U+d) := by
    rw [Nat.pow_add 2 _ d,Nat.pow_add 2 (bitsUsed E),Nat.mul_comm 2 (bitsUsed U),
      Nat.pow_mul 2 (bitsUsed U)]
    exact count.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (bitsCover E) (Nat.pow_le_pow_left (bitsCover U) 2)))
  have l := binaryMono (by exact_mod_cast nonempty : (0:ℝ)<S)
    (by exact_mod_cast bound : (S:ℝ) ≤ (2:ℝ)^(bitsUsed E + 2*bitsUsed U+d))
  rw [binaryPower] at l
  refine ⟨pos,?_⟩
  push_cast at l ⊢
  linarith [(binaryCeiling E pos).2]

/-- Any nonempty set of accepted words pays the same logarithmic overhead.
Soundness is required only on the specified slice, not off the slice. -/
theorem partialRange {n s r : ℕ → ℕ} (inf : Tendsto n atTop atTop)
    (valid : ∀ᶠ i in atTop, 0 < n i ∧ (n i)^2 ≤ s i ∧ s i ≤ 2^(n i)/n i)
    (few : Tendsto (fun i => (r i:ℝ)/mainTerm (s i)) atTop (𝓝 0)) :
    ∃ err : ℕ → ℝ, (∀ i, 0 ≤ err i) ∧
      Tendsto (fun i => err i / mainTerm (s i)) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∀ {V E : Type} [DecidableEq E] (G : Program (Addr (n i)) V E)
        (full : Bool) (S : Finset (Word (Fin (sliceLength (n i) (s i))))),
        Restricted G (r i) → S.Nonempty →
        (∀ x ∈ S, Accepts G (whole (n i) (sliceLength (n i) (s i)) x)) →
        (∀ x, Accepts G (whole (n i) (sliceLength (n i) (s i)) x) →
          ¬ realizable full (n i) (s i) (whole (n i) (sliceLength (n i) (s i)) x)) →
        0 < G.edges.card ∧ binaryLog S.card - err i ≤ binaryLog G.edges.card := by
  have hi := growingThreshold inf valid
  have large := (growingScale hi).eventually (eventually_ge_atTop ((2:ℝ)^48))
  have ht : Tendsto (fun i => sliceLength (n i) (s i)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hi
    filter_upwards [valid,large] with i ok big
    exact (sliceComparison ok big).1
  have small := relativeCut hi ht
  refine ⟨fun i => (cutLoss (n i) (s i) (r i):ℝ),fun _ => by positivity,?_,?_⟩
  · exact chargeRatio valid large (negligibleLoss ht (repeatedRatio valid large few) small)
  filter_upwards [valid,large,small.eventually_lt_const one_pos,
    ht.eventually (eventually_gt_atTop 0)] with i ok big ratio pos
  obtain ⟨hd,hl,ha,_,size,room⟩ := fullRoom ok big
  intro V E de G full S budget ne accepted sound
  let t := sliceLength (n i) (s i)
  let T := cutoffAt t (s i)
  let k := radius t T
  have hp : (0:ℝ) < t := by exact_mod_cast pos
  have low : 0 ≤ T := mul_nonneg hp.le (Real.rpow_nonneg (by linarith) _)
  have high : T ≤ t := by
    simpa only [one_mul] using ((div_lt_iff₀ hp).mp ratio).le
  have quiet : ∀ x, Accepts (onSlice size G) x → Flat t (2*T+1) x := by
    intro x h
    exact hardScores (universalLookup full hd t hl ha) pos size low high
      (by linarith) room x (sound x ((sameRun size G x).mp h))
  have count := readerBound (onSlice size G) S (r i) k (bitsUsed (2*choices t k)) (2*T+1)
    (sliceBudget size G budget) (fun x m => (sameRun size G x).mpr (accepted x m))
    quiet (radiusRate _ _ low) (bitsCover _)
  have u := positiveCount (card_pos.mpr ne) count
  exact ⟨u.1,sub_le_iff_le_add.mpr u.2⟩

#print axioms positiveCount
#print axioms partialRange
end CutBounds.Ordered
