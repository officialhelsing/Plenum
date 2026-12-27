import Packing
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace CutBounds
open Finset Real
set_option autoImplicit false
noncomputable section

variable {p L : ℝ}

theorem symbolWindow (lo : 1/4 ≤ p) (hi : p ≤ 3/4) (b : Bool) :
    1/3 ≤ symbolPrice p b ∧ symbolPrice p b ≤ 2 := by
  let z := if b then p else 1-p
  have h : 1/4 ≤ z ∧ z ≤ 3/4 := by
    unfold z
    split <;> constructor <;> linarith
  have hz : 0 < z := by linarith
  have c : z^3 ≤ (2:ℝ)⁻¹ :=
    le_trans (pow_le_pow_left₀ hz.le h.2 3) (by norm_num)
  have u := log_le_log (pow_pos hz 3) c
  have v := log_le_log (by norm_num : 0 < ((2:ℝ)^2)⁻¹)
    (show ((2:ℝ)^2)⁻¹ ≤ z by norm_num; linarith)
  rw [log_pow,log_inv] at u
  rw [log_inv,log_pow] at v
  change 1/3 ≤ -log z / log 2 ∧ -log z / log 2 ≤ 2
  rw [le_div_iff₀ lnTwo,div_le_iff₀ lnTwo]
  norm_num at u v
  constructor <;> linarith

theorem lengthWindow (lo : 1/4 ≤ p) (hi : p ≤ 3/4) (n : ℕ) (f : ℕ → Bool) :
    (n:ℝ)/3 ≤ lengthBits n f p ∧ lengthBits n f p ≤ 2*n := by
  have b := sum_le_sum (s := range n) (fun i _ => (symbolWindow lo hi (f i)).1)
  have c := sum_le_sum (s := range n) (fun i _ => (symbolWindow lo hi (f i)).2)
  simp only [sum_const,card_range,nsmul_eq_mul] at b c
  unfold lengthBits
  constructor <;> linarith

def priceWord {n : ℕ} (p : ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i, symbolPrice p (x i)

def cheapWords (n : ℕ) (p L : ℝ) : Finset (Fin n → Bool) :=
  univ.filter fun x => priceWord p x ≤ L

theorem allWords (lo : 1/4 ≤ p) (hi : p ≤ 3/4) (n : ℕ) :
    (∑ x : Fin n → Bool, exp (-(priceWord p x)*log 2)) = 1 := by
  let w (b : Bool) : ℝ := if b then p else 1-p
  have one (b : Bool) : exp (symbolPrice p b * (-log 2)) = w b := by
    have pos : 0 < w b := by unfold w; split <;> linarith
    change exp ((-log (w b) / log 2) * (-log 2)) = w b
    rw [mul_neg,div_mul_cancel₀ _ lnTwo.ne',neg_neg,exp_log pos]
  have h : (∑ b : Bool, w b) = 1 := by
    rw [Fintype.sum_bool]
    simp [w]
  calc
    _ = ∑ x : Fin n → Bool, ∏ i, w (x i) := by
      apply sum_congr rfl
      intro x _
      rw [neg_mul,← mul_neg,priceWord,sum_mul,exp_sum]
      simp only [one]
    _ = ∏ _ : Fin n, ∑ b : Bool, w b :=
      (Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun _ b => w b)).symm
    _ = 1 := by simp only [h,prod_const_one]

theorem countWords (lo : 1/4 ≤ p) (hi : p ≤ 3/4) (n : ℕ) (L : ℝ) :
    ((cheapWords n p L).card : ℝ) ≤ (2:ℝ)^L := by
  let F (x : Fin n → Bool) := exp (-(priceWord p x)*log 2)
  have low : ∀ x ∈ cheapWords n p L, exp (-(log 2 * L)) ≤ F x := by
    intro x hx
    have eq := (mem_filter.mp hx).2
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right eq lnTwo.le]
  have h := (sum_le_sum low).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ (cheapWords n p L)) (fun x _ _ => (exp_pos _).le))
  unfold F at h
  rw [sum_const,nsmul_eq_mul,allWords lo hi n,exp_neg,← div_eq_mul_inv] at h
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  simpa only [one_mul] using (div_le_iff₀ (exp_pos _)).mp h

#print axioms symbolWindow
#print axioms lengthWindow
#print axioms allWords
#print axioms countWords
end
end CutBounds

