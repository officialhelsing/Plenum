import Simplex.Assembly

/-! The Length of Functional Batch and PIR Codes, arXiv:2508.02586v2,
Open Problem 3.13. The field itself is a parameter, so the result covers
every finite field, with q equal to its cardinality. -/
namespace Simplex

/-- Two physically separate columns for each projective direction serve every
list of N+1 requests with at most two columns per request. -/
theorem doubled_simplex (F : Type) [Field F] [Fintype F] (k : ℕ) (hk : 0 < k)
    (r : Fin (N F k + 1) → Vec F k) :
    ∃ S, Serves columns r S ∧ ∀ i, (S i).card ≤ 2 :=
  (all_schedules hk r).recover

/-- Attainment and the converse for arbitrary full-rank generator matrices.
The minimum allows recovery sets of any size. -/
theorem minimum_length (F : Type) [Field F] [Fintype F] (k : ℕ) (hk : 0 < k) :
    IsLeast (Lengths F k (N F k + 1)) (2 * N F k) :=
  optimal_of_schedule (fun r _ => all_schedules hk r)

/-- Kılıç, Ravagnani and Salizzoni, Open Problem 3.13. -/
theorem open_problem_3_13 (F : Type) [Field F] [Fintype F] (k : ℕ) (hk : 0 < k) :
    FB F k ((Fintype.card F ^ k - 1) / (Fintype.card F - 1) + 1) =
      2 * ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) :=
  (minimum_length F k hk).csInf_eq

end Simplex
