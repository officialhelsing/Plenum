import Limits

namespace Boundary.TwoEnds
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.LongDelay Avoidance.Contrast PowerSeries
noncomputable section
variable {k : ℕ} (u v w : Dict k)

/-- The complete residual after equality through 4m-5. -/
theorem lone (hk : 0 < k) (agree : ∀ n < 4*k, A u n = A v n) :
    Contrast.R u v = Z^(3*k-1) * PowerSeries.C (4 * defect u v) := by
  have lo := (read_cross u v (3*k-1)).mp (fun n h => agree n (by omega))
  have hi : High (3*k) (Contrast.R u v) := by
    have m := peak (capD u) (capS v)
    have n := peak (capD v) (capS u)
    intro i h
    rw [Contrast.R,show (4:Series) = 1+1+1+1 by norm_num]
    simp only [add_mul,one_mul,map_add,map_sub]
    rcases lt_or_eq_of_le h with lt | eq
    · rw [m.above i (by omega),n.above i (by omega)]
      ring
    · rw [show i = 2*k+k by omega,m.top,n.top]
      ring
  ext i
  rw [coeff_X_pow_mul',coeff_C]
  split_ifs with a b
  · rw [show i = 3*k-1 by omega,last_cross u v hk]
  · exact hi i (by omega)
  · exact lo i (by omega)

private theorem line_helper (hk : 0 < k)
    (uv : ∀ n < 4*k, A u n = A v n) (uw : ∀ n < 4*k, A u n = A w n)
    (f : Dict k → Series)
    (eq : Contrast.R u v * f w - Contrast.R u w * f v + Contrast.R v w * f u = 0)
    (i : ℕ) :
    defect u v * coeff i (f w) - defect u w * coeff i (f v) +
      defect v w * coeff i (f u) = 0 := by
  have vw (n) (h : n < 4*k) := (uv n h).symm.trans (uw n h)
  rw [lone u v hk uv,lone u w hk uw,lone v w hk vw] at eq
  have e := congrArg (coeff (3*k-1+i)) eq
  simp only [mul_assoc,map_add,map_sub,map_zero,coeff_X_pow_mul',
    Nat.le_add_right,if_true,Nat.add_sub_cancel_left,coeff_C_mul] at e
  linarith only [e]

/-- All raw signed sums and determinants in the same prefix class lie on
    an affine line if a last split occurs. This does not assume coprimality. -/
theorem line (hk : 0 < k)
    (uv : ∀ n < 4*k, A u n = A v n) (uw : ∀ n < 4*k, A u n = A w n)
    (i : ℕ) :
    (defect u v * coeff i (Det w) - defect u w * coeff i (Det v) +
        defect v w * coeff i (Det u) = 0) ∧
    (defect u v * coeff i (Contrast.S w) - defect u w * coeff i (Contrast.S v) +
        defect v w * coeff i (Contrast.S u) = 0) := by
  exact ⟨line_helper u v w hk uv uw Det (by unfold Contrast.R; ring) i,
    line_helper u v w hk uv uw Contrast.S (by unfold Contrast.R; ring) i⟩

/-- Two distinct raw presentations for the same count sequence rule out
    every later split in their common prefix class. -/
theorem collision (hk : 0 < k) (same : ∀ n, A u n = A v n)
    (different : Det u ≠ Det v ∨ Contrast.S u ≠ Contrast.S v)
    (pre : ∀ n < 4*k, A u n = A w n) : ∀ n, A u n = A w n := by
  have uv := fun n (_ : n < 4*k) => same n
  have vw (n) (h : n < 4*k) := (same n).symm.trans (pre n h)
  have eq := (all_iff u v hk uv).mp same
  have t : defect v w = defect u w := by
    rw [← last_value v w hk vw,← last_value u w hk pre,same]
  apply (all_iff u w hk pre).mpr
  by_contra bad
  apply different.elim <;> intro ne <;> apply ne <;> ext i
  · have e := (line u v w hk uv pre i).1
    rw [eq,t,zero_mul] at e
    exact mul_left_cancel₀ bad (by linarith only [e])
  · have e := (line u v w hk uv pre i).2
    rw [eq,t,zero_mul] at e
    exact mul_left_cancel₀ bad (by linarith only [e])

#print axioms lone
#print axioms line
#print axioms collision
end
end Boundary.TwoEnds
