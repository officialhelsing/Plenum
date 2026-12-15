import OpenPair
namespace Avoidance.OpenPair
open Avoidance.Words Avoidance.Overlap Avoidance.LongDelay PowerSeries
noncomputable section
variable {m : ℕ} (u v : Pair m)

def f (n : ℕ) := coeff n (avoid u - avoid v)

theorem f_zero (n : ℕ) : f u v n = 0 ↔ counts u n = counts v n := by
  simp [f,obs,sub_eq_zero]

theorem first_diff (a : Series) (n : ℕ) :
    coeff (n+1) (L*a) = coeff (n+1) a - 2*coeff n a := by
  rw [L,sub_mul,one_mul,mul_assoc, two_mul, map_sub, map_add,coeff_succ_X_mul,two_mul]

theorem extract (n : ℕ) (hn : n < m+m) :
    coeff n (L^2 * (avoid u - avoid v)) =
      coeff n (Z^m * (total u - total v)) := by
  have h := ((low_second u).sub (low_second v)) n hn
  rw [rate_eq,rate_eq] at h
  have eq : L^2 * (avoid u - avoid v) - Z^m * (total u - total v) =
      L^2 * avoid u - L + Z^m * (2-total u) -
        (L^2 * avoid v - L + Z^m * (2-total v)) := by ring
  exact sub_eq_zero.mp (by rw [← map_sub,eq,h])

theorem recurrence (n : ℕ) (hn : n+2 < m+m) :
    f u v (n+2) - 4*f u v (n+1) + 4*f u v n =
      coeff (n+2) (Z^m * (total u - total v)) := by
  rw [← extract u v _ hn,pow_two,mul_assoc,first_diff,first_diff,first_diff]
  unfold f
  ring

theorem bounded (u : Pair m) (n : ℕ) :
    0 ≤ coeff n (total u) ∧ coeff n (total u) ≤ 2 := by
  have h := bit u.p u.q n
  have g := bit u.q u.p n
  rw [total,map_add,B,D]
  omega

theorem small_error (n : ℕ) (hn : n+2 < m+m) :
    -2 ≤ f u v (n+2) - 4*f u v (n+1) + 4*f u v n ∧
    f u v (n+2) - 4*f u v (n+1) + 4*f u v n ≤ 2 := by
  rw [recurrence u v n hn,coeff_X_pow_mul']
  split
  · rw [map_sub]
    have := bounded u (n+2-m)
    have := bounded v (n+2-m)
    omega
  · omega

theorem reverse_step (k : ℕ) (hk : k+1 < m+m)
    (a : f u v k = 0) (b : f u v (k+1) = 0) :
    ∀ n ≤ k+1, f u v n = 0 := by
  induction k with
  | zero =>
    intro n hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl <;> assumption
  | succ k ih =>
    have raw := small_error u v k hk
    change f u v (k+2) = 0 at b
    change f u v (k+1) = 0 at a
    have prev : f u v k = 0 := by omega
    intro n hn
    by_cases top : n = k+2
    · subst n; exact b
    exact ih (by omega) prev a _ (by omega)

theorem total_of_prefix (eq : ∀ n < m+m, f u v n = 0) : total u = total v := by
  ext i
  by_cases small : i < m
  · have h := extract u v (m+i) (by omega)
    rw [coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left, map_sub] at h
    apply sub_eq_zero.mp
    rw [← h,coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨x,y⟩ hxy
    have sum : x+y=m+i := Finset.mem_antidiagonal.mp hxy
    exact mul_eq_zero_of_right _ (eq y (by omega))
  · rw [high_zero u (le_of_not_gt small),high_zero v (le_of_not_gt small)]

theorem prefix_of_total (eq : total u = total v) :
    ∀ n < m+m, f u v n = 0 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have a := extract u v n hn
    rw [eq,sub_self,mul_zero,map_zero,coeff_mul,Finset.sum_eq_single (0,n)] at a
    · simpa [L,Z,coeff_zero_eq_constantCoeff_apply,f] using a
    · rintro ⟨x,y⟩ mem different
      have sum : x+y=n := Finset.mem_antidiagonal.mp mem
      have sy : y < n := by
        by_contra! bad
        exact different (Prod.ext (by simp; omega) (by simp; omega))
      exact mul_eq_zero_of_right _ (ih y sy (by omega))
    · simp

theorem two_samples :
    (counts u (m+m-2) = counts v (m+m-2) ∧ counts u (m+m-1) = counts v (m+m-1)) ↔
      total u = total v := by
  have hm := u.positive
  simp only [← f_zero]
  constructor
  · rintro ⟨a,b⟩
    apply total_of_prefix
    intro n hn
    have e : m+m-2+1=m+m-1 := by omega
    exact reverse_step u v (m+m-2) (by omega) a (by rw [e]; exact b) n (by omega)
  · intro eq
    exact ⟨prefix_of_total u v eq _ (by omega),prefix_of_total u v eq _ (by omega)⟩


/-- The allowed range has width one at every preterminal coefficient. -/
def Narrow : Prop := ∀ i, i+1 < m →
  -1 ≤ coeff i (total u - total v) ∧ coeff i (total u - total v) ≤ 1

theorem initial : f u v 0 = 0 := by
  have h := extract u v 0 (by have := u.positive; omega)
  have hm := u.positive
  rw [coeff_X_pow_mul',if_neg (by omega)] at h
  simpa [f,coeff_zero_eq_constantCoeff_apply,L,Z] using h

theorem grow (thin : Narrow u v) (k : ℕ) (hk : k+2 < m+m) :
    (f u v (k+1) = 0 ∧ f u v k = 0) ∨
    (0 ≤ f u v k ∧ 2*f u v k < f u v (k+1)) ∨
    (f u v k ≤ 0 ∧ f u v (k+1) < 2*f u v k) := by
  induction k with
  | zero =>
    have := initial u v
    omega
  | succ k ih =>
    have old := ih (by omega)
    have step := recurrence u v k (by omega)
    change (f u v (k+2) = 0 ∧ f u v (k+1) = 0) ∨
      (0 ≤ f u v (k+1) ∧ 2*f u v (k+1) < f u v (k+2)) ∨
      (f u v (k+1) ≤ 0 ∧ f u v (k+2) < 2*f u v (k+1))
    rw [coeff_X_pow_mul'] at step
    split at step
    · have := thin (k+2-m) (by omega)
      omega
    · omega

theorem one_sample (hm : 2 ≤ m) (thin : Narrow u v) :
    counts u (m+m-1) = counts v (m+m-1) ↔ total u = total v := by
  refine ⟨fun eq => (two_samples u v).mp ⟨?_,eq⟩,fun eq => ((two_samples u v).mpr eq).2⟩
  rw [← f_zero] at eq ⊢
  let k := m+m-3
  have a := grow u v thin k (by omega)
  have b := small_error u v k (by omega)
  rw [show m+m-2=k+1 by omega]
  rw [show m+m-1=k+2 by omega] at eq
  omega

/-- At lengths two and above at most one designated direction can overlap.
    A pair can be swapped before testing this condition. -/
def Oriented (u : Pair m) := ∀ i, i+1 < m → coeff i (D u) = 0

theorem oriented_narrow (hu : Oriented u) (hv : Oriented v) : Narrow u v := by
  intro i hi
  simp only [map_sub,total,map_add,hu i hi,hv i hi,B]
  have := bit u.p u.q i
  have := bit v.p v.q i
  omega

#print axioms two_samples
#print axioms one_sample
end
end Avoidance.OpenPair
