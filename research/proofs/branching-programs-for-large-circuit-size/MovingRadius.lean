import VanishingLoss
import Mathlib.Analysis.Real.Sqrt

namespace CutBounds
open Filter Topology Real
set_option autoImplicit false
noncomputable section

def radiusFraction (t : ℕ) (T : ℝ) := 4 * √(2*(T/t) + 1/t)
def radius (t : ℕ) (T : ℝ) := ⌈t * radiusFraction t T⌉₊

theorem radiusRate (t : ℕ) (T : ℝ) (lo : 0 ≤ T) :
    16 * t * (2*T+1) ≤ (radius t T:ℝ)^2 := by
  by_cases h : t = 0
  · simp [h]
  have ht : (t:ℝ) ≠ 0 := by exact_mod_cast h
  have pos : 0 ≤ t * radiusFraction t T := by unfold radiusFraction; positivity
  refine le_trans ?_ (pow_le_pow_left₀ pos (Nat.le_ceil _) 2)
  unfold radiusFraction
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  apply le_of_eq
  field_simp
  ring

theorem negligibleRadius {t : ℕ → ℕ} {T : ℕ → ℝ}
    (inf : Tendsto t atTop atTop)
    (small : Tendsto (fun i => T i / t i) atTop (𝓝 0)) :
    minor t (fun i => radius (t i) (T i)) := by
  have ht : Tendsto (fun i => (t i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp inf
  have inv := ht.const_div_atTop 1
  have frac : Tendsto (fun i => radiusFraction (t i) (T i)) atTop (𝓝 0) := by
    simpa only [radiusFraction,mul_zero,add_zero,Real.sqrt_zero] using
      (((small.const_mul 2).add inv).sqrt.const_mul 4)
  have major : Tendsto (fun i => radiusFraction (t i) (T i)+1/t i) atTop (𝓝 0) := by
    simpa only [add_zero] using frac.add inv
  unfold minor
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds major
    (Eventually.of_forall (fun i => by positivity)) ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  have pos : 0 ≤ t i * radiusFraction (t i) (T i) := by unfold radiusFraction; positivity
  have h := div_le_div_of_nonneg_right (Nat.ceil_lt_add_one pos).le hi.le
  rw [add_div,mul_div_cancel_left₀ _ hi.ne'] at h
  exact h

theorem negligibleLoss {t r : ℕ → ℕ} {T : ℕ → ℝ}
    (inf : Tendsto t atTop atTop) (low : minor t r)
    (small : Tendsto (fun i => T i / t i) atTop (𝓝 0)) :
    minor t (fun i => edgeLoss (t i) (r i) (radius (t i) (T i))) :=
  sublinearLoss inf low (negligibleRadius inf small)

#print axioms radiusRate
#print axioms negligibleRadius
#print axioms negligibleLoss
end
end CutBounds

