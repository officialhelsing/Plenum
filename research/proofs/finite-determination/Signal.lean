import Guard
namespace Exchange
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single
noncomputable section
variable {k h i r j : ℕ}
set_option maxHeartbeats 900000

def signal (u : Dict k) (i : ℕ) : ℤ :=
  (A u (k+1+i) : ℤ) - 4 * (A u (k+i) : ℤ) + 4 * (A u (k+i-1) : ℤ)

def Visible (u : Dict k) (t : ℕ) : Prop :=
  ∀ j, 0 < j → j < t → (∀ i, 0 < i → i < j → signal u i = 0) → signal u j ≠ 1

variable (u v : Dict k)
def C₀ : Series :=
  F u - 4*(Z*F u) + 4*(Z^2 * F u) - 1 + 2*Z + 2*Z^(k+1)

private theorem expand (j : ℕ) (jp : 0 < j) (jk : j ≤ k) :
    coeff (k+1+j) (C₀ u) = signal u j := by
  have zz : coeff (k+1+j) Z = 0 := by
    rw [coeff_X,if_neg (by omega)]
  have t : coeff (k+1+j) (Z*F u) = coeff (k+j) (F u) := by
    rw [← pow_one Z,coeff_X_pow_mul',if_pos (by omega),show k+1+j-1=k+j by omega]
  have w : coeff (k+1+j) (Z^2*F u) = coeff (k+j-1) (F u) := by
    rw [coeff_X_pow_mul',if_pos (by omega),show k+1+j-2=k+j-1 by omega]
  have f : (4:Series) = (1+1)+(1+1) := by norm_num
  simp only [C₀,signal,f,add_mul,one_mul,two_mul,map_sub,map_add,t,w,zz,
    coeff_X_pow,if_neg (show ¬ k+1+j=k+1 by omega),
    coeff_one,if_neg (show ¬ k+1+j=0 by omega),coeff_F]
  omega

theorem signal_identity :
    (2*Q u)*(C₀ u-Z^(k+1)*(Pop u-2)) =
      Z^(k+1)*((Pop u-2)*((1-2*Z)*Contrast.S u-2*Q u) -
        K u*(1-2*Z)+Z^(k+1)*(4*Contrast.S u)) := by
  have q : Q u = (1-2*Z)*Det u + Z^(k+1)*Contrast.S u := by
    simp only [Contrast.Q,denominator,u.hp,Det,Contrast.S]
  unfold C₀
  linear_combination 2*(1-2*Z)^2 * Contrast.identity u +
    Z^(k+1)*(1-2*Z) * factor u + (4*Z^(k+1)-2*(1-2*Z))*q

/-- Until and including the first proper overlap, the second difference
    in the counts gives the exact number of matches at each shift. -/
theorem first_signal (jp : 0<j) (jk : j ≤ k)
    (quiet : ∀ i, 0<i → i<j → coeff i (Pop u) = 0) :
    signal u j = coeff j (Pop u) := by
  have pre : NoneBefore u j := by
    intro i hi
    by_cases z : i = 0
    · rw [z,origin_two]; decide
    · rw [quiet i (by omega) hi]; decide
  have p : Low j (Pop u-2) := by
    intro i hi
    rw [map_sub,show (2:Series) = 1+1 by norm_num,map_add,coeff_one]
    by_cases z : i = 0
    · rw [z,origin_two,if_pos rfl]; decide
    · rw [if_neg z,quiet i (by omega) hi]; decide
  have z : Low 1 ((1-2*Z)*Contrast.S u-2*Q u) := by
    intro i hi
    rw [show i=0 by omega,coeff_zero_eq_constantCoeff_apply]
    simp [map_ofNat,start_S,start_Q]
  have lo := low_add ((p.mul z).sub
    ((low_le (low_none u pre) (show j+1≤j+j by omega)).right (1-2*Z)))
    (low_le (shift (k+1) (4*Contrast.S u)) (by omega))
  have all := (shift (k+1) (1:Series)).mul lo
  rw [mul_one,← signal_identity] at all
  have main := cancel_low (by simp [map_ofNat,start_Q] : constantCoeff (2*Q u) ≠ 0) all (k+1+j) (by omega)
  rw [map_sub,expand u j jp jk,coeff_X_pow_mul',if_pos (by omega),
    Nat.add_sub_cancel_left,map_sub,show (2:Series) = 1+1 by norm_num,map_add,
    coeff_one,if_neg (by omega)] at main
  omega

theorem visible_iff (t : ℕ) (tk : t ≤ k+1) : Visible u t ↔ Guard u t := by
  constructor
  · intro e j jp jt quiet
    rw [← first_signal u jp (by omega) quiet]
    exact e j jp jt (fun i pi ij => (first_signal u pi (by omega)
      (fun l pl li => quiet l pl (by omega))).trans (quiet i pi ij))
  · intro g j jp jt quiet
    have no : ∀ i, 0 < i → i < j → coeff i (Pop u) = 0 := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih =>
        intro pi ij
        rw [← first_signal u pi (by omega) (fun l pl li => ih l li pl (by omega))]
        exact quiet i pi ij
    rw [first_signal u jp (by omega) no]
    exact g j jp jt no

theorem visible_cutoff (hk : 1 ≤ k) (vis : Visible u ((k+1)/2))
    (pre : ∀ n < 4*k, A u n = A v n) : ∀ n, A u n = A v n :=
  guard_cutoff u v hk ((visible_iff u _ (by omega)).mp vis) pre

theorem exact_visible (k t N : ℕ) (hk : 3 ≤ k) (ht : t ≤ k+1) :
    (∀ u v : Dict k, Visible u t → (∀ i < N, A u i = A v i) → Pop u = Pop v) ↔
      ((k+1)/2 ≤ t ∧ 2*(k+1) ≤ N) := by
  simp only [visible_iff _ t ht]
  exact exact_guard k t N hk

#print axioms first_signal
#print axioms visible_iff
#print axioms visible_cutoff
#print axioms exact_visible
end
end Exchange

