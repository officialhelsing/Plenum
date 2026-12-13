import OwnerFlow
namespace SparseAudit.Marked
noncomputable section

/-- The ordered pair quota can be summed without a second pruning pass.
    r denotes surviving members and c all members of one owner group. -/
theorem group_room (r c : ℕ) (rc : r ≤ c) :
    (r:ℚ) - ((c:ℚ)-r) - 1 ≤ (r:ℚ)*((r:ℚ)-1)/(c:ℚ) := by
  by_cases zero : c = 0
  · have zr : r = 0 := by omega
    rw [zero,zr]
    simp
  · have hp : (0:ℚ) < c := by exact_mod_cast Nat.pos_of_ne_zero zero
    have le : (r:ℚ) ≤ c := by exact_mod_cast rc
    rw [le_div_iff₀ hp]
    linarith only [le, sq_nonneg ((c:ℚ)-r)]

theorem pair_nonnegative (r c : ℕ) :
    0 ≤ (r:ℚ)*((r:ℚ)-1)/(c:ℚ) := by
  cases r with
  | zero => simp
  | succ r =>
    have hp : (1:ℚ) ≤ (r.succ:ℚ) := by exact_mod_cast Nat.succ_pos r
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp)) (Nat.cast_nonneg _)

/-- For L slots and E excluded slots, at least unit mass remains provided
    L ≥ 4E + 2|P|. The conclusion is about raw rates before normalization. -/
theorem removal_quota {A : Type} (P : Finset A) (r c : A → ℕ) (s E L : ℚ)
    (pos : 0 < L) (kept : ∀ i ∈ P, r i ≤ c i)
    (partition : s + ∑ i ∈ P, (r i:ℚ) = L - E)
    (lost : ∑ i ∈ P, ((c i:ℚ)-r i) ≤ E)
    (room : 4*E + 2*P.card ≤ L) :
    1 ≤ (2/L)*s + (16/L) * ∑ i ∈ P, (r i:ℚ)*((r i:ℚ)-1)/(c i:ℚ) := by
  have total := Finset.sum_le_sum (s := P) (fun i hi => group_room (r i) (c i) (kept i hi))
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at total
  have nonneg := Finset.sum_nonneg (s := P) (fun i _ => pair_nonnegative (r i) (c i))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,le_div_iff₀ pos]
  linarith

#print axioms group_room
#print axioms removal_quota
end
end SparseAudit.Marked
