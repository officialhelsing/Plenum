import FiniteEdges

namespace CutBounds
open Finset Real Filter Topology
set_option autoImplicit false
noncomputable section

/-- Use the longer row t+k so the estimate also applies when k > t. -/
theorem weightedChoices (t k : ℕ) {z : ℝ} (pos : 0 < z) (small : z ≤ 1) :
    z^k*(choices t k : ℝ) ≤ (z+1)^(t+k) := by
  unfold choices
  rw [Nat.cast_sum,mul_sum,add_pow]
  simp only [one_pow,mul_one]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (range_mono (show k+1 ≤ t+k+1 by omega)) (fun i _ _ => by positivity))
  apply sum_le_sum
  intro i hi
  have a := mem_range.mp hi
  apply mul_le_mul (pow_le_pow_of_le_one pos.le small (show i ≤ k by omega))
    _ (by positivity) (by positivity)
  exact_mod_cast Nat.choose_le_choose i (Nat.le_add_right t k)

theorem entropyCeiling (t k : ℕ) {z : ℝ} (pos : 0 < z) (small : z ≤ 1) :
    (bitsUsed (choices t k) : ℝ) * log 2 ≤ log 2 + (t:ℝ)*z + k*(z-log z) := by
  by_cases big : 1 < choices t k
  · let b := bitsUsed (choices t k)
    have low : (2:ℝ)^b.pred < choices t k := by
      exact_mod_cast Nat.pow_pred_clog_lt_self (by decide : 1 < 2) big
    have e := log_le_log (by positivity : 0 < z^k * (2:ℝ)^b.pred)
      ((mul_le_mul_of_nonneg_left low.le (pow_pos pos k).le).trans (weightedChoices t k pos small))
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,Nat.cast_add] at e
    have l := log_le_sub_one_of_pos (by positivity : 0 < z+1)
    have rise : (b:ℝ) ≤ (b.pred:ℝ)+1 := by
      exact_mod_cast (show b ≤ b.pred+1 by rw [Nat.pred_eq_sub_one]; omega)
    change (b:ℝ)*log 2 ≤ _
    linarith [mul_le_mul_of_nonneg_right rise lnTwo.le,
      mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ t+(k:ℝ) by positivity)]
  · have eq : bitsUsed (choices t k) ≤ 0 := Nat.clog_le_of_le_pow (by simpa using le_of_not_gt big)
    rw [Nat.eq_zero_of_le_zero eq,Nat.cast_zero,zero_mul]
    have d : 0 ≤ z-log z := by linarith [log_le_sub_one_of_pos pos]
    exact add_nonneg (add_nonneg lnTwo.le (by positivity)) (mul_nonneg (by positivity) d)

def minor (t j : ℕ → ℕ) : Prop :=
  Tendsto (fun i => (j i:ℝ)/t i) atTop (𝓝 0)

theorem sublinearChoices {t j : ℕ → ℕ} (large : Tendsto t atTop atTop) (small : minor t j) :
    minor t (fun i => bitsUsed (choices (t i) (j i))) := by
  unfold minor at *
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun i => ha.trans_le (by positivity))
  intro a ha
  let z := min 1 (a*log 2/2)
  have pos : 0 < z := lt_min one_pos (by have := lnTwo; positivity)
  have zle : z ≤ 1 := min_le_left _ _
  have gap : z < a*log 2 :=
    lt_of_le_of_lt (min_le_right _ _) (by have := lnTwo; linarith [mul_pos ha lnTwo])
  have inf : Tendsto (fun i => (t i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp large
  have conv : Tendsto (fun i => log 2/(t i:ℝ) + z + (j i:ℝ)/t i*(z-log z)) atTop (𝓝 z) := by
    simpa only [zero_add,zero_mul,add_zero] using
      (((inf.const_div_atTop (log 2)).add_const z).add (small.mul_const (z-log z)))
  filter_upwards [inf.eventually (eventually_gt_atTop 0),conv.eventually_lt_const gap] with i ht h
  apply lt_of_mul_lt_mul_right _ lnTwo.le
  apply lt_of_le_of_lt _ h
  have e := div_le_div_of_nonneg_right (entropyCeiling (t i) (j i) pos zle) ht.le
  rw [add_div,add_div,mul_div_cancel_left₀ _ ht.ne'] at e
  simpa only [div_mul_eq_mul_div] using e

#print axioms weightedChoices
#print axioms entropyCeiling
#print axioms sublinearChoices
end
end CutBounds

