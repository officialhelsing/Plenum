import ShiftLinks

namespace Avoidance.Rigidity
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast PowerSeries
noncomputable section
variable {k : ℕ} (u v : Dict k)

def T := (a u + d u) - (a v + d v)
def M := Pop u * T u v - 2 * (Det u - Det v)

theorem t_bound (i : ℕ) : -2 ≤ coeff i (T u v) ∧ coeff i (T u v) ≤ 2 := by
  have x := bounds u.p u.p i
  have y := bounds u.q u.q i
  have z := bounds v.p v.p i
  have w := bounds v.q v.q i
  simp only [T,a,d,map_add,map_sub]
  omega

theorem t_high : High (k+1) (T u v) := by
  intro i hi
  simp [T,a,d,corr_digit,u.hp,u.hq,v.hp,v.hq,not_lt.mpr hi]

theorem m_mod (i : ℕ) : (2:ℤ) ∣ coeff i (M u v) - coeff i (Rows u * T u v) := by
  have rel : M u v - Rows u * T u v =
      2 * ((c u + d u)*T u v - (Det u - Det v)) := by
    unfold M Pop Rows
    ring
  rw [← map_sub,rel,two_mul,map_add]
  exact ⟨_, (two_mul _).symm⟩

theorem t_diff (p : Pop u = Pop v) : Contrast.S u - Contrast.S v = 2 * T u v := by
  have id : Contrast.S u - Contrast.S v = 2 * T u v - (Pop u - Pop v) := by
    unfold Contrast.S signedSum T Pop a b c d
    ring
  rw [id,p,sub_self,sub_zero]

theorem k_diff (p : Pop u = Pop v) : K u - K v = 2 * M u v := by
  have f := factor v
  rw [← p] at f
  unfold M
  linear_combination factor u - f + Pop u * t_diff u v p

theorem low_relation (p : Pop u = Pop v) (lo : Low (2*k) (R u v)) :
    Low (2*k) (Rows u * Cols u * T u v - Contrast.S u * M u v) := by
  have e : R u v = K u * (Contrast.S u - Contrast.S v) - (K u - K v) * Contrast.S u := by
    rw [decompose,p]
    ring
  rw [t_diff u v p,k_diff u v p] at e
  have f : R u v = 2 * (Rows u * Cols u * T u v - Contrast.S u * M u v) := by
    rw [e,K]; ring
  intro i hi
  have z := lo i hi
  rw [f,two_mul,map_add] at z
  omega

/-- Necessary pattern for unequal imbalance products after recovery of Pop.
    No minimum overlap shift is assumed here. -/
theorem forced (reg : Regular u) (p : Pop u = Pop v) (lo : Low (2*k) (R u v))
    (diff : K u ≠ K v) :
    ∃ h t, Low h (Rows u) ∧ coeff h (Rows u) ≠ 0 ∧
      Low t (T u v) ∧ (coeff t (T u v) = 2 ∨ coeff t (T u v) = -2) ∧
      h+h+t < 2*k ∧ h+t ≤ k ∧ ¬ (2:ℤ) ∣ coeff (h+t) (T u v) := by
  have rel := low_relation u v p lo
  have nz : ¬ Low (2*k) (Rows u * Cols u * T u v) := by
    intro z
    have low : Low (2*k) (Contrast.S u * M u v) := by
      intro i hi
      have e := rel i hi
      rw [map_sub,z i hi] at e
      omega
    have lm := cancel_low (by rw [start_S]; decide) low
    apply diff
    apply sub_eq_zero.mp
    apply glue _ ((K_high u).sub (K_high v))
    rw [k_diff u v p,two_mul (M u v)]
    exact low_add lm lm
  have x : Rows u ≠ 0 := by intro eq; apply nz; rw [eq]; intro i _; simp
  have y : T u v ≠ 0 := by intro eq; apply nz; rw [eq]; intro i _; simp
  obtain ⟨h,hx,ax⟩ := first_nonzero x
  obtain ⟨t,ht,top⟩ := first_nonzero y
  have hy : Low h (Cols u) := by
    intro i hi
    rcases unit_pair u reg i with z|z
    · exact z.2
    have := hx i hi
    omega
  have units := (unit_pair u reg h).resolve_left (fun z => ax z.1)
  have small : h+h+t < 2*k := by
    by_contra! rev
    exact nz (low_le ((hx.mul hy).mul ht) rev)
  have jump := parity_jump hx hy ht units.1 units.2 top (t_bound u v t) (start_S u)
    (m_mod u v) (low_le rel (by omega))
  refine ⟨h,t,hx,ax,ht,jump.1,small,?_,jump.2⟩
  by_contra! large
  apply jump.2
  rw [t_high u v _ (by omega)]
  exact dvd_zero _

#print axioms forced
end
end Avoidance.Rigidity
