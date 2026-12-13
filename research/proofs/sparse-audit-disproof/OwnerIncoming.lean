import OwnerWeight
import Mathlib.Tactic.FieldSimp

namespace SparseAudit.Marked
open SparseAudit.OwnedMasks
noncomputable section

variable {J A : Type} [DecidableEq J] [DecidableEq A] [Fintype A]
variable (D : J → Finset A) (m : ℕ) (X : Finset (State J A))
def mass (f : State J A → ℚ) : ℚ := ∑ x ∈ X, weight D m x * f x

omit [DecidableEq J] in
theorem mass_sum {I : Type} (s : Finset I) (g : I → State J A → ℚ) :
    mass D m X (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, mass D m X (g i) := by
  unfold mass
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

omit [DecidableEq J] in
theorem mass_add (g h : State J A → ℚ) :
    mass D m X (fun x => g x + h x) = mass D m X g + mass D m X h := by
  simp only [mass,mul_add,Finset.sum_add_distrib]

omit [DecidableEq J] in
theorem mass_mono {g h : State J A → ℚ} (le : ∀ x ∈ X, g x ≤ h x) :
    mass D m X g ≤ mass D m X h := by
  exact Finset.sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left (le x hx) (weight_nn D m x)

def spike {S : Type} [DecidableEq S] (s : S) (p : ℚ) (x : S) : ℚ :=
  if s = x then p else 0

theorem mass_spike (s : State J A) (p : ℚ) (hp : 0 ≤ p) :
    mass D m X (spike s p) ≤ weight D m s * p := by
  simp only [mass,spike,mul_ite,mul_zero,Finset.sum_ite_eq]
  split
  · exact le_rfl
  · exact mul_nonneg (weight_nn D m s) hp

theorem sum_budget {I : Type} (s : Finset I) (f : I → ℚ) (r u : ℚ)
    (hu : 0 ≤ u) (card : (s.card:ℚ) ≤ r) (bound : ∀ i ∈ s, f i ≤ u) :
    ∑ i ∈ s, f i ≤ r*u := by
  calc
    _ ≤ ∑ _i ∈ s, u := Finset.sum_le_sum bound
    _ = (s.card:ℚ)*u := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right card hu

variable (y : State J A) (b : ℕ) (h : ℚ)

/-- In reverse, reinstate one specific marked mask. The envelope omits
    several forward filters. Including extra options can only increase mass.
    h is 1/L. -/
def oneBack (e : Row J A) (x : State J A) : ℚ :=
  if e ∉ y ∧ impact D y e ≤ b then spike (insert e y) (2*h) x else 0

def unit1 : ℚ := 2*h*2^b * weight D m y / scale m

omit [DecidableEq J] in
theorem unit1_nn (hh : 0 ≤ h) : 0 ≤ unit1 D m y b h := by
  unfold unit1
  exact div_nonneg (mul_nonneg (by positivity) (weight_nn D m y)) (scale_pos m).le

theorem one_bound (e : Row J A) (hh : 0 ≤ h) :
    mass D m X (oneBack D y b h e) ≤ unit1 D m y b h * tariff D m y e.2 := by
  by_cases good : e ∉ y ∧ impact D y e ≤ b
  · have eq : oneBack D y b h e = spike (insert e y) (2*h) := by
      funext x
      simp [oneBack,good]
    rw [eq]
    apply (mass_spike D m X _ _ (by positivity)).trans
    rw [weight_insert D m y good.1]
    have hpow : (2:ℚ)^impact D y e ≤ 2^b := pow_le_pow_right₀ (by decide) good.2
    have h1 := mul_le_mul_of_nonneg_right hpow (tariff_nn D m y e.2)
    have h2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (weight_nn D m y)) (scale_pos m).le
    exact (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 2*h)).trans_eq
      (by unfold unit1; ring)
  · simpa [mass,oneBack,good] using mul_nonneg
      (unit1_nn D m y b h hh) (tariff_nn D m y e.2)

/-- A common owner remains exempt from the ordinary count on both additions.
    The factor in the denominator is the SOURCE count, including both rows. -/
def twoBack (i : A) (j k : J) (x : State J A) : ℚ :=
  let e : Row J A := (j,some i)
  let f : Row J A := (k,some i)
  let z := insert e y
  if e ∉ y ∧ f ∉ z ∧ impact D y e ≤ b ∧ impact D z f ≤ b
  then spike (insert f z) (16*h/((count y i:ℚ)+2)) x else 0

def unit2 : ℚ := 16*h*2^b*2^b * weight D m y / (scale m)^2

omit [DecidableEq J] in
theorem unit2_nn (hh : 0 ≤ h) : 0 ≤ unit2 D m y b h := by
  unfold unit2
  exact div_nonneg (mul_nonneg (by positivity) (weight_nn D m y)) (sq_nonneg _)

theorem two_bound (i : A) (j k : J) (hh : 0 ≤ h) (cap : ordinary D y i ≤ m) :
    mass D m X (twoBack D y b h i j k) ≤ unit2 D m y b h * ((count y i:ℚ)+1) := by
  let e : Row J A := (j,some i)
  let f : Row J A := (k,some i)
  let z := insert e y
  let c : ℚ := count y i
  have hc : 0 ≤ c := Nat.cast_nonneg _
  by_cases good : e ∉ y ∧ f ∉ z ∧ impact D y e ≤ b ∧ impact D z f ≤ b
  · have eq : twoBack D y b h i j k = spike (insert f z) (16*h/(c+2)) := by
      funext x
      unfold twoBack
      exact if_pos good
    rw [eq]
    have cpos : 0 < c+2 := by linarith
    apply (mass_spike D m X _ _ (div_nonneg (by positivity) cpos.le)).trans
    rw [weight_insert D m z good.2.1]
    have hw : weight D m z = (2:ℚ)^impact D y e * tariff D m y (some i) *
          weight D m y / scale m := weight_insert D m y good.1
    rw [hw]
    have t : tariff D m z f.2 * tariff D m y (some i) ≤ (c+2)*(c+1) :=
      pair_tariff D m y i j good.1 cap
    have hn := mul_nonneg (tariff_nn D m z f.2) (tariff_nn D m y (some i))
    have po : (2:ℚ)^impact D z f * 2^impact D y e ≤ 2^b*2^b :=
      mul_le_mul (pow_le_pow_right₀ (by decide) good.2.2.2)
        (pow_le_pow_right₀ (by decide) good.2.2.1) (by positivity) (by positivity)
    let coeff := weight D m y * (16*h) / ((scale m)^2 * (c+2))
    have hnw := weight_nn D m y
    have hcp : 0 ≤ coeff := div_nonneg (mul_nonneg hnw (by positivity))
      (mul_nonneg (sq_nonneg _) cpos.le)
    have key := mul_le_mul_of_nonneg_right (mul_le_mul po t hn (by positivity)) hcp
    refine le_trans (le_of_eq ?_) (key.trans_eq ?_)
    · unfold coeff
      have hs := scale_pos m
      field_simp
    · unfold coeff unit2
      change (2:ℚ)^b*2^b*((c+2)*(c+1))*
        (weight D m y * (16*h) / (scale m ^ 2 * (c + 2))) =
        16*h*2^b*2^b*weight D m y/scale m^2*(c+1)
      have hs := scale_pos m
      field_simp
  · have eq : twoBack D y b h i j k = fun _ => 0 := by
      funext x
      unfold twoBack
      exact if_neg good
    rw [eq]
    simpa [mass] using mul_nonneg (unit2_nn D m y b h hh)
      (by positivity : (0:ℚ) ≤ (count y i:ℚ)+1)

#print axioms one_bound
#print axioms two_bound
end
end SparseAudit.Marked
