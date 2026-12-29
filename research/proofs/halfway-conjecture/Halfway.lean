import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Halfway
open Finset
set_option autoImplicit false

/-- Power form of AM-GM used once at each character. -/
theorem powerMean {β : Type*} (s : Finset β) (hs : 0 < (s.card : ℝ))
    (v : β → ℝ) (hv : ∀ b ∈ s, 0 ≤ v b) :
    (∏ b ∈ s, v b) * (s.card : ℝ) ≤ ∑ b ∈ s, v b ^ s.card := by
  have g := Real.geom_mean_le_arith_mean s (fun _ => 1)
    (fun b => v b ^ s.card) (by intros; exact zero_le_one)
    (by simpa using hs) (fun b hb => pow_nonneg (hv b hb) _)
  simp only [Real.rpow_one, one_mul, sum_const, nsmul_eq_mul, mul_one] at g
  rw [prod_pow, ← Real.rpow_natCast, ← Real.rpow_mul (prod_nonneg hv),
      mul_inv_cancel₀ hs.ne', Real.rpow_one] at g
  exact (le_div_iff₀ hs).mp g

/-- The *same* nonzero character travels through every disjoint basis. -/
theorem blockBound {β γ : Type*} (s : Finset β) (t : Finset γ)
    (hs : 0 < (s.card : ℝ)) (v : β → γ → ℝ) (cap : ℝ)
    (hv : ∀ b ∈ s, ∀ u ∈ t, 0 ≤ v b u)
    (hb : ∀ b ∈ s, ∑ u ∈ t, (v b u) ^ s.card ≤ cap) :
    ∑ u ∈ t, (∏ b ∈ s, v b u) ≤ cap := by
  apply le_of_mul_le_mul_right _ hs
  rw [sum_mul]
  refine le_trans (sum_le_sum fun u hu =>
    powerMean s hs (fun b => v b u) (fun b h => hv b h u hu)) ?_
  rw [sum_comm]
  simpa [mul_comm] using sum_le_sum hb

theorem permuteBound {β γ : Type*} [Fintype γ] (s : Finset β)
    (hs : 0 < (s.card : ℝ)) (p : β → Equiv.Perm γ)
    (v : γ → ℝ) (hv : ∀ u, 0 ≤ v u) :
    ∑ u : γ, (∏ b ∈ s, v (p b u)) ≤ ∑ u : γ, v u ^ s.card := by
  apply blockBound s univ hs (fun b u => v (p b u)) _ (fun _ _ _ _ => hv _)
  intro b _
  exact (Equiv.sum_comp (p b) (fun u => v u ^ s.card)).le

/-- Real part after extracting the constant character.
    The complex expansion and the pointwise tangent bound are hypotheses. -/
theorem phaseControl {γ : Type*} (t : Finset γ) (r cost : γ → ℝ)
    (cap : ℝ) (bound : ∀ u ∈ t, |r u| ≤ cost u) (budget : ∑ u ∈ t, cost u ≤ cap) :
    |(1 + ∑ u ∈ t, r u) - 1| ≤ cap := by
  rw [add_sub_cancel_left]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum bound).trans budget)

/-- Translate nonnegative weights and coordinatewise moment bills to a count.
    w is in [0,1], F is the set of rows. d is the moment already divided
    by the threshold power, and good names the accepted observations. -/
theorem goodMass {α β : Type*} (X : Finset α) (F : Finset β)
    (w : α → ℝ) (d : β → α → ℝ) (good : α → Prop) [DecidablePred good]
    (c : ℝ) (lo : ∀ x ∈ X, 0 ≤ w x) (hi : ∀ x ∈ X, w x ≤ 1)
    (pos : ∀ b ∈ F, ∀ x ∈ X, 0 ≤ d b x)
    (bad : ∀ x ∈ X, ¬good x → ∃ b ∈ F, 1 ≤ d b x)
    (cost : ∀ b ∈ F, ∑ x ∈ X, w x * d b x ≤ c) :
    (∑ x ∈ X, w x) - (F.card : ℝ) * c ≤ ((X.filter good).card : ℝ) := by
  have h : ∑ x ∈ X, w x ≤ ∑ x ∈ X,
      ((if good x then (1 : ℝ) else 0) + ∑ b ∈ F, w x * d b x) := by
    apply sum_le_sum
    intro x hx
    have h0 : ∀ b ∈ F, 0 ≤ w x * d b x :=
      fun b hb => mul_nonneg (lo x hx) (pos b hb x hx)
    by_cases g : good x
    · rw [if_pos g]
      exact (hi x hx).trans (le_add_of_nonneg_right (sum_nonneg h0))
    · rw [if_neg g, zero_add]
      obtain ⟨b,hb,hd⟩ := bad x hx g
      exact (le_mul_of_one_le_right (lo x hx) hd).trans (single_le_sum h0 hb)
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, sum_comm] at h
  have J : ∑ b ∈ F, ∑ x ∈ X, w x * d b x ≤ (F.card : ℝ) * c := by
    simpa using sum_le_sum cost
  linarith only [h,J]

open Polynomial

/-- p is the seed polynomial minus 1. -/
theorem middleZero {K : Type*} [Field K] {k U j : ℕ} (p : K[X])
    (c : K) (s : Finset K) (card : s.card = U) (u : 0 < U) (small : U < k)
    (deg : p.natDegree < k) (roots : ∀ y ∈ s, y ^ U = c)
    (vanish : ∀ y ∈ s, p.eval y = 0)
    (left : k - U ≤ j) (right : j < U) : p.coeff j = 0 := by
  let D : K[X] := X ^ U - C c
  have m : D.Monic := monic_X_pow_sub_C c u.ne'
  have dn : D.natDegree = U := natDegree_X_pow_sub_C
  have ne : D ≠ 1 := by
    intro e
    rw [e, natDegree_one] at dn
    omega
  have h := modByMonic_add_div p m
  have zero : p %ₘ D = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ s
    · intro y hy
      have dv : D.eval y = 0 := by simp [D, roots y hy]
      have ev := congrArg (fun f : K[X] => f.eval y) h
      simpa only [eval_add,eval_mul,dv,zero_mul,add_zero,vanish y hy] using ev
    · rw [card, ← dn]
      exact natDegree_modByMonic_lt p m ne
  rw [zero,zero_add] at h
  have dim : (p /ₘ D).natDegree < j := by
    rw [natDegree_divByMonic p m, dn]
    omega
  have z := coeff_eq_zero_of_natDegree_lt dim
  calc
    p.coeff j = (D * (p /ₘ D)).coeff j := congrArg (fun f : K[X] => f.coeff j) h.symm
    _ = 0 := by
      change ((X ^ U - C c) * (p /ₘ D)).coeff j = 0
      rw [sub_mul,coeff_sub,coeff_X_pow_mul',if_neg (not_le.mpr right),coeff_C_mul,z,mul_zero,sub_zero]

theorem twoGuesses (middle tail : ℝ) :
    middle ≤ max |middle + tail| |middle - tail| := by
  rcases le_total 0 tail with h | h
  · exact le_trans (le_add_of_nonneg_right h)
      (le_trans (le_abs_self _) (le_max_left _ _))
  · exact le_trans (show middle ≤ middle - tail by linarith)
      (le_trans (le_abs_self _) (le_max_right _ _))

#print axioms middleZero
#print axioms twoGuesses
#print axioms powerMean
#print axioms blockBound
#print axioms permuteBound
#print axioms phaseControl
#print axioms goodMass
end Halfway
