import Totals

namespace Avoidance.UnitTotals.Prefix
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.LongDelay PowerSeries
open Boundary.TwoEnds
noncomputable section
variable {k t n m : ℕ} {f g : Series}
set_option maxHeartbeats 960000

/-- The left factor is unknown only on an interval, modulo two. -/
theorem weighted_tail (lo : Low t f) (hi : ∀ i, m≤i → (2:ℤ) ∣ coeff i f)
    (test : ∀ j, t≤j → j<m → (2:ℤ) ∣ coeff (n-j) g) :
    (2:ℤ) ∣ coeff n (f*g) := by
  rw [coeff_mul]
  apply Finset.dvd_sum
  rintro ⟨i,j⟩ mem
  have ij : i+j=n := Finset.mem_antidiagonal.mp mem
  by_cases small : i<t
  · simp [lo i small]
  by_cases big : m≤i
  · exact dvd_mul_of_dvd_left (hi i big) _
  have a := test i (by omega) (by omega)
  rw [show n-i=j by omega] at a
  exact dvd_mul_of_dvd_right a _

/-- f,g are the known initial determinant and signed sum on the unknown side.
    The high signed coefficient at k is even, so it costs no test row. -/
theorem prefix_forces_equality (u v : Dict k) (hk : 3≤k)
    (pre : ∀ n<4*k, A u n=A v n)
    (df : Low t (Det u-f)) (sg : Low t (Contrast.S u-g))
    (fh : High (2*k+1) f) (gh : High k g) (w : Series)
    (ds : ∀ i, t≤i → i<2*k+1 → (2:ℤ) ∣ coeff (3*k-i) (Contrast.S v*w))
    (sd : ∀ i, t≤i → i<k → (2:ℤ) ∣ coeff (3*k-i) (Det v*w))
    (bad : ¬(2:ℤ) ∣ (coeff (3*k) (f*(Contrast.S v*w)-g*(Det v*w))-coeff 1 w)) :
    ∀ n, A u n=A v n := by
  have d := weighted_tail df (by
    intro i hi
    rw [map_sub,fh i hi,(capD u).above i (by omega),sub_zero]
    exact dvd_zero _) ds
  have s := weighted_tail sg (by
    intro i hi
    rw [map_sub,gh i hi,sub_zero]
    rcases eq_or_lt_of_le hi with rfl|lt
    · rw [(capS u).top]
      exact dvd_mul_right _ _
    rw [(capS u).above i lt]
    exact dvd_zero _) sd
  let B := (Det u-f)*(Contrast.S v*w)-(Contrast.S u-g)*(Det v*w)
  let C₀ := f*(Contrast.S v*w)-g*(Det v*w)
  have even : (2:ℤ) ∣ coeff (3*k) B := by
    unfold B
    rw [map_sub]
    exact dvd_sub d s
  change ¬(2:ℤ) ∣ coeff (3*k) C₀ - coeff 1 w at bad
  have iden : (4:Series)*(B+C₀) = Z^(3*k-1)*(PowerSeries.C (4*defect u v)*w) := by
    rw [←mul_assoc,←lone u v (by omega) pre]
    unfold B C₀ Contrast.R
    ring
  have e := congrArg (coeff (3*k)) iden
  rw [coeff_X_pow_mul',if_pos (by omega),show 3*k-(3*k-1)=1 by omega,coeff_C_mul,
      show (4:Series)=2+2 by norm_num,add_mul,two_mul,map_add,map_add,map_add] at e
  have unit := Atlas.unit_gap u v hk pre
  rw [last_value u v (by omega) pre] at unit
  apply (all_iff u v (by omega) pre).mpr
  rcases show defect u v=0 ∨ defect u v=1 ∨ defect u v= -1 by omega with z|p|q
  · exact z
  · rw [p] at e
    omega
  · rw [q] at e
    omega

#print axioms weighted_tail
#print axioms prefix_forces_equality
end
end Avoidance.UnitTotals.Prefix
