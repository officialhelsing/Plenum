import NodeBudget
import MovingRadius
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace CutBounds
open Real Filter Topology
set_option autoImplicit false
noncomputable section

def scaleOf (s : ℕ) := log (s:ℝ) / log 2
def cutoffAt (t s : ℕ) : ℝ := t * (scaleOf s)^(-(1/3:ℝ))
def lostAt (t r s : ℕ) := edgeLoss t r (radius t (cutoffAt t s))

theorem growingScale {s : ℕ → ℕ} (h : Tendsto s atTop atTop) :
    Tendsto (fun i => scaleOf (s i)) atTop atTop := by
  have u : Tendsto (fun i => (s i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h
  exact (Real.tendsto_log_atTop.comp u).atTop_div_const lnTwo

theorem relativeCut {s t : ℕ → ℕ} (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop) :
    Tendsto (fun i => cutoffAt (t i) (s i) / t i) atTop (𝓝 0) := by
  have a := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/3:ℝ))).comp (growingScale hs)
  apply a.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  unfold cutoffAt
  rw [mul_div_cancel_left₀ _ (by positivity : (t i:ℝ) ≠ 0)]
  rfl

/-- The same loss sequence works for every graph, either gate basis,
every column width and every admissible circuit overhead on this slice. -/
theorem uniformCut {s t r : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (ht : Tendsto t atTop atTop) (hr : minor t r) :
    minor t (fun i => lostAt (t i) (r i) (s i)) ∧
    ∀ᶠ i in atTop, ∀ {n d : ℕ} {L : ℝ} {V E : Type} [DecidableEq V] [DecidableEq E]
      (G : Program (Addr n) V E) (full : Bool), d ≤ n → 2 < L → L ≤ scaleOf (s i) →
      descriptionBits n (s i) < t i → t i ≤ 2^n →
      t i - saved (t i) (cutoffAt (t i) (s i)) +
        2*lookupLoss n (t i) d (scaleOf (s i)) L +
        (routePrice n+6:ℝ)*scaleOf (s i) ≤ s i*scaleOf (s i) →
      Restricted G (r i) → (∀ y, Accepts G y ↔ ¬ realizable full n (s i) y) →
      t i ≤ bitsUsed G.edges.card + lostAt (t i) (r i) (s i) ∧
      ∀ W Δ, vertexModel G W Δ →
        t i ≤ bitsUsed W.card + min (bitsUsed W.card) (bitsUsed Δ) + lostAt (t i) (r i) (s i) := by
  have small := relativeCut hs ht
  refine ⟨negligibleLoss (T := fun i => cutoffAt (t i) (s i)) ht hr small,?_⟩
  filter_upwards [small.eventually_lt_const one_pos, ht.eventually (eventually_gt_atTop 0)]
    with i hi pos
  intro n d L V E decV decE G full hd hl ha dense size room budget correct
  have hp : 0 < (t i:ℝ) := by exact_mod_cast pos
  have low : 0 ≤ cutoffAt (t i) (s i) := by
    unfold cutoffAt
    exact mul_nonneg hp.le (Real.rpow_nonneg (by linarith) _)
  have high : cutoffAt (t i) (s i) ≤ t i := by
    simpa only [one_mul] using ((div_lt_iff₀ hp).mp hi).le
  have rate := radiusRate (t i) _ low
  exact ⟨finiteEdges G full hd hl ha dense size low high room budget correct rate,
    fun _ _ m => finiteNodes G m full hd hl ha dense size low high room budget correct rate⟩

#print axioms growingScale
#print axioms relativeCut
#print axioms uniformCut
end
end CutBounds

