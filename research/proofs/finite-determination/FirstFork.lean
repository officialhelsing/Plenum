import SharedSingle

namespace Avoidance.Single
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
noncomputable section
variable {k : ℕ} (u v : Dict k)

def Safe : Prop := ∀ i, i+i < k → coeff i (Pop u) ≠ 1

theorem one_side (safe : Safe u) (lo : Low (k+1) (R u v)) :
    Pop u = Pop v := by
  by_cases yes : ∀ i, i+i < k+1 → coeff i (Pop u) ≠ 1
  · have pre : NoneBefore u (k/2+1) := fun i hi => yes i (by omega)
    have pre' := inherit_none u v pre (low_le lo (by omega))
    exact recover_pop u v (low_le (low_none u pre) (by omega))
      (low_le (low_none v pre') (by omega)) lo
  push Not at yes
  obtain ⟨i,hi,e⟩ := yes
  have eq : i+i = k := by
    by_contra ne
    exact safe i (by omega) e
  exact boundary u v ⟨fun j hj => safe j (by omega),e⟩ eq lo

theorem cutoff (hk : 1 ≤ k) (s : Safe u)
    (a : ∀ n < 4*k, A u n = A v n) : ∀ n, A u n = A v n := by
  have lo := (read_cross u v (k+1)).mp (fun i hi => a i (by omega))
  exact population_cutoff u v hk (one_side u v s lo) a

theorem joint_obstruction (hk : 1 ≤ k)
    (a : ∀ n < 4*k, A u n = A v n) (diff : ¬ ∀ n, A u n = A v n) :
    ∃ h, 0 < h ∧ h+h < k ∧ First u h ∧ First v h ∧
      Low (h+h) (Pop u - Pop v) ∧
      2 * (coeff (h+h) (Pop u) - coeff (h+h) (Pop v)) =
      coeff h (Contrast.S u) - coeff h (Contrast.S v) := by
  classical
  have ex : ∃ h, h+h < k ∧ coeff h (Pop u) = 1 := by
    by_contra! no
    exact diff (cutoff u v hk no a)
  let h := Nat.find ex
  have e : h+h < k ∧ coeff h (Pop u) = 1 := Nat.find_spec ex
  have f : First u h := by
    refine ⟨?_,e.2⟩
    intro i hi hit
    have := e.1
    exact Nat.find_min ex hi ⟨by omega,hit⟩
  have l := e.1
  have lo := (read_cross u v (h+h+1)).mp (fun n hn => a n (by omega))
  exact ⟨h,first_positive u f,l,f,first_fork u v f lo⟩

/-- Equality through length 2m-1 already fixes all total overlaps if the
    first dictionary has no singleton with 2i strictly below m-1. -/
theorem fast_recovery (s : Safe u)
    (a : ∀ n < 2*(k+1), A u n = A v n) : Pop u = Pop v :=
  one_side u v s ((read_cross u v (k+1)).mp (fun n hn => a n (by omega)))

theorem single_sharp (j : ℕ) :
    (∀ u v : Dict (j+3), Safe u →
      (∀ n ≤ 4*j+11, A u n = A v n) → ∀ n, A u n = A v n) ∧
    (∃ u v : Dict (j+3), Safe u ∧ Safe v ∧
      (∀ n < 4*j+11, A u n = A v n) ∧ A v (4*j+11) = A u (4*j+11) + 1) := by
  constructor
  · intro x y sx a
    exact cutoff x y (by omega) sx (fun n hn => a n (by omega))
  obtain ⟨x,y,hx,hy,w⟩ := (product_sharp j).2
  exact ⟨x,y,(low_iff x (j+3)).mp (low_le hx (by omega)),
    (low_iff y (j+3)).mp (low_le hy (by omega)),w⟩

#print axioms fast_recovery
#print axioms joint_obstruction
#print axioms single_sharp
end
end Avoidance.Single
