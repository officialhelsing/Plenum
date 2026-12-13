import NoPower

/- Direct formulation of The Sparse Audit Conjecture, §1, 10 December 2026.
   The conclusion uses only standard types and operations. Construct the law
   again directly from the support theorem. Every panel uses that same support.
   The Hamming distance counts all changed addresses including the target. -/
namespace PrintedAudit
open Finset
open scoped Classical

private theorem bit (a b : Bool) (h : a ≠ b) : b = Bool.not a := by
  cases a <;> cases b <;> simp_all

theorem counterexample (δ : ℝ) (hd : 0 < δ) (m₀ : ℕ) :
    ∃ m : ℕ, m₀ ≤ m ∧ 46080 ≤ m ∧
    (let q : ℕ := 2^m
     ∃ S : Finset (Fin (q*q) → Bool), S.Nonempty ∧
       ∃ p : ↥S → ℝ, (∀ x, 0 < p x) ∧ (∀ x, p x = (S.card : ℝ)⁻¹) ∧
         (∑ x, p x) = 1 ∧
         -(∑ x, p x * (Real.log (p x) / Real.log 2)) < (q : ℝ)^(1 + δ) ∧
         ∀ P : Finset (Fin (q*q)), P.card = q → ∀ i ∈ P,
           ∃ g : Equiv.Perm S, (∀ x, g (g x) = x) ∧
             ∀ x, p (g x) = p x ∧ (g x).val i = Bool.not (x.val i) ∧
               (∀ j ∈ P, j ≠ i → (g x).val j = x.val j) ∧
               (Finset.univ.filter (fun j => x.val j ≠ (g x).val j)).card ≤ q) := by
  obtain ⟨m,late,start,strict⟩ := SparseAudit.Entropy.eventual_small δ hd m₀
  obtain ⟨S,live,count,all⟩ := SparseAudit.Phase.table_family m start
  have pos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr live
  refine ⟨m,late,start,S,live,fun _ => (S.card : ℝ)⁻¹,
    fun _ => inv_pos.mpr pos,fun _ => rfl,?_,?_,?_⟩
  · simp [pos.ne']
  · have upper : (S.card : ℝ) ≤ 2^(2^m * 2^(208 * Nat.sqrt m + 3) : ℕ) := by
      exact_mod_cast count
    have le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) pos upper
    rw [Real.logb_pow, SparseAudit.Entropy.base_two, mul_one] at le
    change -(∑ _ : ↥S, (S.card : ℝ)⁻¹ * Real.logb 2 (S.card : ℝ)⁻¹) < _
    simpa [Real.logb_inv, pos.ne'] using lt_of_le_of_lt le strict
  · intro P hp i hi
    obtain ⟨g,inv,legal⟩ := all P hp.le i hi
    refine ⟨g,inv,fun x => ?_⟩
    obtain ⟨flip,fix,cost⟩ := legal x
    refine ⟨rfl,bit _ _ flip,fun j hj ne => (fix j hj ne).symm,?_⟩
    rw [SparseAudit.RoutedTags.mismatch] at cost
    exact cost

#check @SparseAudit.Phase.no_power_bound
#print axioms SparseAudit.Phase.no_power_bound
#check @counterexample
#print axioms counterexample
end PrintedAudit

