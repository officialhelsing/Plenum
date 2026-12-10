import Mathlib.LinearAlgebra.Dual.Lemmas

namespace PointwiseRecovery

-- A feature vector is distinguishable from a branch iff some linear
-- functional annihilates the entire branch span and is nonzero on the vector.
-- Over the binary field the nonzero value is one.
theorem separation_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Subspace K V) (z : V) :
    (∃ f : Module.Dual K V, f ∈ B.dualAnnihilator ∧ f z ≠ 0) ↔ z ∉ B := by
  classical
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff B z]
  push Not
  rfl

#print axioms separation_iff
end PointwiseRecovery
