import OverlapContrast
namespace Avoidance.Contrast
open Avoidance.Words Avoidance.Overlap Avoidance.LongDelay Avoidance.OpenPair PowerSeries
noncomputable section
variable {k : ℕ} (u v : Dict k)

def R := 4 * (Det u * S v - Det v * S u)

theorem decompose :
    R u v = (Pop u - Pop v) * (S u * S v) - K u * S v + K v * S u := by
  unfold R
  linear_combination S v * factor u - S u * factor v

theorem cross_identity :
    (4 * (Q u * Q v)) * (F u - F v) = Z^(k+1) * R u v := by
  calc
    _ = 4 * (Q v * Det u - Q u * Det v) := by
      linear_combination 4 * Q v * identity u - 4 * Q u * identity v
    _ = _ := by
      simp only [R,Q,denominator,u.hp,v.hp,S,Det]
      ring

theorem low_le {h t : ℕ} {s : Series} (hs : Low h s) (le : t ≤ h) : Low t s :=
  fun i hi => hs i (hi.trans_le le)

theorem low_add {h : ℕ} {s t : Series} (hs : Low h s) (ht : Low h t) : Low h (s+t) :=
  fun i hi => by simp [hs i hi,ht i hi]

theorem glue {h : ℕ} {s : Series} (lo : Low h s) (hi : High h s) : s = 0 := by
  ext i
  rw [map_zero]
  exact (lt_or_ge i h).elim (lo i) (hi i)

theorem read_cross (t : ℕ) :
    (∀ n < k+1+t, A u n = A v n) ↔ Low t (R u v) := by
  constructor
  · intro agree
    have low : Low (k+1+t) (F u - F v) := by
      intro n hn
      rw [map_sub,coeff_F,coeff_F,agree n hn,sub_self]
    have z := low.right (4 * (Q u * Q v))
    rw [mul_comm (F u - F v),cross_identity] at z
    intro i hi
    have h := z (k+1+i) (by omega)
    rwa [coeff_X_pow_mul',if_pos (by omega),Nat.add_sub_cancel_left] at h
  · intro lo
    have h : Low (k+1+t) ((4 * (Q u * Q v)) * (F u - F v)) := by
      rw [cross_identity]
      intro n hn
      rw [coeff_X_pow_mul']
      split
      · exact lo _ (by omega)
      · rfl
    have nz : constantCoeff (4 * (Q u * Q v)) ≠ 0 := by simp [map_ofNat,start_Q]
    intro n hn
    have eq := cancel_low nz h n hn
    rw [map_sub,coeff_F,coeff_F] at eq
    omega

/-- The first band determines the polynomial counting all four overlaps,
    even when the individual rows and columns are not determined. -/
theorem recover_pop (hu : Low (k+1) (K u)) (hv : Low (k+1) (K v))
    (lo : Low (k+1) (R u v)) : Pop u = Pop v := by
  have z := (low_add lo (hu.right (S v))).sub (hv.right (S u))
  have eq : R u v + K u * S v - K v * S u = (Pop u - Pop v) * (S u * S v) := by
    rw [decompose]; ring
  rw [eq,mul_comm (Pop u - Pop v)] at z
  have nz : constantCoeff (S u * S v) ≠ 0 := by simp [start_S]
  exact sub_eq_zero.mp (glue (cancel_low nz z) ((all_high u).1.sub (all_high v).1))

/-- The second band needs the low-order vanishing of just one mixed term. -/
theorem recover_K (eq : Pop u = Pop v)
    (mixed : Low (2*k) (K v * (S u - S v))) (lo : Low (2*k) (R u v)) : K u = K v := by
  have z := mixed.sub lo
  have id : K v * (S u - S v) - R u v = S v * (K u - K v) := by
    rw [decompose,eq]; ring
  rw [id] at z
  have nz : constantCoeff (S v) ≠ 0 := by rw [start_S]; decide
  exact sub_eq_zero.mp (glue (cancel_low nz z) ((K_high u).sub (K_high v)))

theorem equal_if (z : R u v = 0) : ∀ n, A u n = A v n := by
  intro n
  apply (read_cross u v (n+1)).mpr _ n (by omega)
  rw [z]
  intro i _; simp

/-- This version also permits large overlaps when their row or column
    differences cancel. All comparisons count literal avoiding words. -/
theorem contrast_cutoff (hk : 1 ≤ k)
    (hu : Low (k+1) (K u)) (hv : Low (k+1) (K v))
    (mixed : Low (2*k) (K v * (S u - S v)))
    (agree : ∀ n < 4*k, A u n = A v n) : ∀ n, A u n = A v n := by
  have lo := (read_cross u v (3*k-1)).mp (fun n h => agree n (by omega))
  have p := recover_pop u v hu hv (low_le lo (by omega))
  have same := recover_K u v p mixed (low_le lo (by omega))
  have eq : R u v = K u * (S u - S v) := by
    rw [decompose,p,same]; ring
  apply equal_if u v
  apply glue lo
  rw [eq]
  exact common_high u v same

/-- To attain the unrestricted last possible discrepancy, there must be
    a short shift with uncompensated row and column effects, or a mixed
    interaction visible before degree 2k. -/
theorem contrast_obstruction (hk : 1 ≤ k) (agree : ∀ n < 4*k, A u n = A v n)
    (diff : A u (4*k) ≠ A v (4*k)) :
    ¬ Low (k+1) (K u) ∨ ¬ Low (k+1) (K v) ∨ ¬ Low (2*k) (K v * (S u - S v)) := by
  by_contra! all
  exact diff (contrast_cutoff u v hk all.1 all.2.1 all.2.2 agree _)

#print axioms recover_pop
#print axioms recover_K
#print axioms contrast_cutoff
#print axioms contrast_obstruction
end
end Avoidance.Contrast
