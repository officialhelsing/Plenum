import ContrastCutoff
import Profile

namespace Avoidance.Rigidity
open Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast PowerSeries
noncomputable section

/-- At the first nonzero coefficient of X, parity of X*T at the
    corresponding shifted index depends on the next untreated digit of T. -/
theorem odd_step {X T : Series} {h j : ℕ} (low : Low h X)
    (old : ∀ i < j, (2:ℤ) ∣ coeff i T) :
    (2:ℤ) ∣ coeff (h+j) (X*T) - coeff h X * coeff j T := by
  rw [coeff_mul,← Finset.add_sum_erase _ _ (show (h,j) ∈ Finset.antidiagonal (h+j) by simp)]
  simp only [add_sub_cancel_left]
  apply Finset.dvd_sum
  rintro ⟨x,y⟩ mem
  obtain ⟨ne,inSum⟩ := Finset.mem_erase.mp mem
  have e : x+y=h+j := Finset.mem_antidiagonal.mp inSum
  by_cases early : x<h
  · simp [low x early]
  have pre : y<j := by
    by_contra! late
    have : x=h := by omega
    have : y=j := by omega
    subst x; subst y; contradiction
  exact dvd_mul_of_dvd_right (old y pre) _

theorem odd_transfer {X T M : Series} {h n : ℕ} (low : Low h X)
    (one : coeff h X = 1 ∨ coeff h X = -1)
    (par : ∀ i, (2:ℤ) ∣ coeff i M - coeff i (X*T))
    (before : Low (h+n) M) (top : ¬ (2:ℤ) ∣ coeff (h+n) M) :
    ¬ (2:ℤ) ∣ coeff n T := by
  have even : ∀ j < n, (2:ℤ) ∣ coeff j T := by
    intro j hj
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have e := odd_step (T := T) (j := j) low (fun i hi => ih i hi (by omega))
      have p := par (h+j)
      rw [before _ (by omega),zero_sub] at p
      rcases one with a|a <;> rw [a] at e <;> omega
  have e := odd_step low even
  have p := par (h+n)
  rcases one with a|a <;> rw [a] at e <;> omega

/-- The low-order identity M*S = X*Y*T at a nonzero leading product
    forces a double difference at t and an odd difference at h+t. -/
theorem parity_jump {X Y T M W : Series} {h t : ℕ}
    (hx : Low h X) (hy : Low h Y) (ht : Low t T)
    (ax : coeff h X = 1 ∨ coeff h X = -1)
    (ay : coeff h Y = 1 ∨ coeff h Y = -1)
    (atop : coeff t T ≠ 0) (bound : -2 ≤ coeff t T ∧ coeff t T ≤ 2)
    (s : constantCoeff W = 2)
    (par : ∀ i, (2:ℤ) ∣ coeff i M - coeff i (X*T))
    (eq : Low (h+h+t+1) (X*Y*T-W*M)) :
    (coeff t T = 2 ∨ coeff t T = -2) ∧ ¬ (2:ℤ) ∣ coeff (h+t) T := by
  have prod := (hx.mul hy).mul ht
  have small : Low (h+h+t) (W*M) := by
    intro i hi
    have e := eq i (by omega)
    rw [map_sub,prod i hi] at e
    omega
  have init := cancel_low (by rw [s]; decide) small
  have front := eq (h+h+t) (by omega)
  have lead : coeff (h+h+t) (W*M) = 2*coeff (h+h+t) M := by
    have w : Low 0 W := by intro _ x; omega
    simpa only [zero_add,coeff_zero_eq_constantCoeff_apply,s] using leading w init
  rw [map_sub,lead,leading (hx.mul hy) ht,leading hx hy] at front
  have step : (coeff t T = 2 ∨ coeff t T = -2) ∧ ¬ (2:ℤ) ∣ coeff (h+h+t) M := by
    rcases ax with x|x <;> rcases ay with y|y <;> rw [x,y] at front <;> omega
  rw [add_assoc h h t] at init step
  exact ⟨step.1,odd_transfer hx ax par init step.2⟩

#print axioms parity_jump
end
end Avoidance.Rigidity
