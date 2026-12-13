import NoPower

/- Independent positive witness, with no use of project abbreviations,
   "admissible", "Edit", "distance", or "shannon" in the statement.
   A Boolean complement must occur, and the count is a cardinality. -/
open Finset
open scoped Classical
noncomputable section

theorem independently_stated :
    ∀ δ : ℝ, 0 < δ → ∀ m₀ : ℕ, ∃ m : ℕ, m₀ ≤ m ∧
    ∃ (S : Finset (Fin (2^m * 2^m) → Bool)) (p : ↥S → ℝ),
      (∀ x, 0 < p x) ∧ (∑ x, p x) = 1 ∧ (∀ x, p x = (S.card : ℝ)⁻¹) ∧
      (∀ P : Finset (Fin (2^m * 2^m)), P.card = 2^m → ∀ i ∈ P,
        ∃ f : ↥S → ↥S, ∀ x, f (f x) = x ∧ p (f x) = p x ∧
          (f x).val i = (!(x.val i)) ∧
          (∀ j ∈ P, j ≠ i → (f x).val j = x.val j) ∧
          (univ.filter (fun j => (f x).val j ≠ x.val j)).card ≤ 2^m) ∧
      -(∑ x, p x * Real.logb 2 (p x)) < ((2:ℝ)^m)^(1+δ) := by
  intro δ hd m₀
  obtain ⟨m,large,start,strict⟩ := SparseAudit.Entropy.eventual_small δ hd m₀
  obtain ⟨p,uniform,good,small⟩ := SparseAudit.Phase.uniform_bound m start
  refine ⟨m,large,p.S,p.mass,p.positive,p.total,uniform,?_,?_⟩
  · intro P hP i hi
    obtain ⟨g,inv,req⟩ := good P hP i hi
    refine ⟨g,fun x => ?_⟩
    obtain ⟨eq,diff,fix,cost⟩ := req x
    refine ⟨inv x,eq,?_,fun j hj ne => (fix j hj ne).symm,?_⟩
    · cases a : x.val i <;> cases b : (g x).val i <;> simp [a,b] at diff ⊢
    · have h (j : Fin (2^m * 2^m)) :
          (if x.val j = (g x).val j then (0:ℕ) else 1) =
          if (g x).val j ≠ x.val j then 1 else 0 := by
        by_cases e : x.val j = (g x).val j
        · simp [e]
        · simp [e,Ne.symm e]
      unfold SparseAudit.ExactRepair.distance at cost
      simp only [h,sum_boole,Nat.cast_id] at cost
      exact cost
  · have less := small.trans_lt strict
    simpa only [SparseAudit.Entropy.shannon,Nat.cast_pow,Nat.cast_ofNat] using less

example : ¬SparseAudit.Entropy.Conjecture := SparseAudit.Phase.no_power_bound
#check @SparseAudit.Phase.no_power_bound
#check @SparseAudit.Phase.uniform_bound
#print SparseAudit.Entropy.Conjecture
#print SparseAudit.Entropy.Law
#print SparseAudit.Visible.Bits
#print SparseAudit.Entropy.admissible
#print SparseAudit.Entropy.shannon
#print SparseAudit.ExactRepair.Edit
#print SparseAudit.ExactRepair.distance
#print SparseAudit.Phase.no_power_bound
#print axioms SparseAudit.Phase.no_power_bound
#print axioms independently_stated
end

