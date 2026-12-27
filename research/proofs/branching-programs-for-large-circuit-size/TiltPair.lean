import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TiltPair
open Finset
variable {X Y : Type}

/-- f and g include the base weights. The scalar tilt can be included in u. -/
noncomputable def moment (A : Finset X) (f : X → ℝ) (u : ℕ → X → ℝ) (S : Finset ℕ) :=
  ∑ x ∈ A, f x * ∏ i ∈ S, u i x

noncomputable def shifted (A : Finset X) (B : Finset Y) (I : Finset ℕ)
    (f : X → ℝ) (g : Y → ℝ) (u : ℕ → X → ℝ) (v : ℕ → Y → ℝ) :=
  ∑ x ∈ A, ∑ y ∈ B, (f x * g y) * ∏ i ∈ I, (1 + u i x * v i y)

theorem expansion (A : Finset X) (B : Finset Y) (I : Finset ℕ)
    (f : X → ℝ) (g : Y → ℝ) (u : ℕ → X → ℝ) (v : ℕ → Y → ℝ) :
    shifted A B I f g u v =
      ∑ S ∈ I.powerset, moment A f u S * moment B g v S := by
  unfold shifted moment
  simp only [prod_one_add, prod_mul_distrib, mul_sum]
  calc
    _ = ∑ x ∈ A, ∑ S ∈ I.powerset, ∑ y ∈ B,
      f x * g y * ((∏ i ∈ S, u i x) * ∏ i ∈ S, v i y) :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑ S ∈ I.powerset, ∑ x ∈ A, ∑ y ∈ B,
      f x * g y * ((∏ i ∈ S, u i x) * ∏ i ∈ S, v i y) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro s _
      simp only [sum_mul]
      rw [sum_comm (s := B)]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      ring

/-- All nonempty moments vanish on the centered side. -/
theorem marginal (A : Finset X) (B : Finset Y) (I : Finset ℕ)
    (f : X → ℝ) (g : Y → ℝ) (u : ℕ → X → ℝ) (v : ℕ → Y → ℝ)
    (center : ∀ S ⊆ I, S ≠ ∅ → moment B g v S = 0) :
    shifted A B I f g u v = (∑ x ∈ A, f x) * ∑ y ∈ B, g y := by
  rw [expansion, sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset I))]
  · simp [moment]
  · intro S h hn
    rw [center S (mem_powerset.mp h) hn, mul_zero]

/-- For f and g including the two signs at j, the forward and reverse
    moment conditions leave exactly the empty and singleton terms. -/
theorem pair (A : Finset X) (B : Finset Y) (I : Finset ℕ)
    (f : X → ℝ) (g : Y → ℝ) (u : ℕ → X → ℝ) (v : ℕ → Y → ℝ)
    (j : ℕ) (hj : j ∈ I)
    (left : ∀ S ⊆ I, ∀ i ∈ S, j < i → moment A f u S = 0)
    (right : ∀ S ⊆ I, ∀ i ∈ S, i < j → moment B g v S = 0) :
    shifted A B I f g u v =
      (∑ x ∈ A, f x) * (∑ y ∈ B, g y) +
      (∑ x ∈ A, f x * u j x) * (∑ y ∈ B, g y * v j y) := by
  rw [expansion, ← add_sum_erase _ _ (mem_powerset.mpr (empty_subset I))]
  have mem : ({j} : Finset ℕ) ∈ I.powerset.erase ∅ :=
    mem_erase.mpr ⟨by simp,mem_powerset.mpr (singleton_subset_iff.mpr hj)⟩
  rw [sum_eq_single_of_mem _ mem]
  · simp [moment]
  · intro S hs ne
    obtain ⟨nz,sub⟩ := mem_erase.mp hs
    have ss := mem_powerset.mp sub
    by_cases bad : ∃ i ∈ S, j < i
    · obtain ⟨i,hi,lt⟩ := bad
      rw [left S ss i hi lt, zero_mul]
    by_cases bad' : ∃ i ∈ S, i < j
    · obtain ⟨i,hi,lt⟩ := bad'
      rw [right S ss i hi lt, mul_zero]
    have eq : ∀ i ∈ S, i = j := fun i h =>
      le_antisymm (le_of_not_gt fun lt => bad ⟨i,h,lt⟩)
        (le_of_not_gt fun lt => bad' ⟨i,h,lt⟩)
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr nz
    apply False.elim
    apply ne
    exact Subset.antisymm (fun i hi => mem_singleton.mpr (eq i hi))
      (singleton_subset_iff.mpr (eq a ha ▸ ha))

/-- Second moment to mass, conditional on the established gain and loss. -/
theorem tail (s : Finset X) (w l : X → ℝ) (base bound T : ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (ht : 0 ≤ T)
    (gain : 2*T ≤ bound * ∑ x ∈ s, w x * l x)
    (loss : ∑ x ∈ s, w x * (l x)^2 ≤ base) :
    (2*T)^2 ≤ bound^2 * ((∑ x ∈ s, w x) * base) := by
  have h : ∀ x ∈ s, 0 ≤ w x * (l x)^2 :=
    fun x hx => mul_nonneg (hw x hx) (sq_nonneg _)
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := fun x => w x * l x)
    hw h (fun x _ => le_of_eq (by ring))
  have step := pow_le_pow_left₀ (by linarith : 0 ≤ 2*T) gain 2
  rw [mul_pow bound] at step
  exact step.trans (mul_le_mul_of_nonneg_left
    (cs.trans (mul_le_mul_of_nonneg_left loss (sum_nonneg hw))) (sq_nonneg bound))

#print axioms expansion
#print axioms marginal
#print axioms pair
#print axioms tail
end TiltPair
