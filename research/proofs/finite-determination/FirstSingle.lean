import MatchPersistence
namespace Avoidance.Single
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
noncomputable section
variable {k : ℕ} (u : Dict k) {h : ℕ}

def NoneBefore (n : ℕ) := ∀ i < n, coeff i (Pop u) ≠ 1
def First (i : ℕ) := NoneBefore u i ∧ coeff i (Pop u) = 1

theorem origin_two : coeff 0 (Pop u) = 2 := by
  obtain ⟨x,y,z,w⟩ := Boundary.OneSided.origin u
  simp only [map_sub,coeff_one,↓reduceIte] at x w
  simp only [Pop,map_add]
  omega

theorem first_positive (f : First u h) : 0 < h := by
  by_contra! z
  have : h = 0 := by omega
  have g := f.2
  rw [this,origin_two] at g
  omega

theorem low_none (pre : NoneBefore u h) : Low (h+h) (K u) := by
  intro n lt
  rw [K,coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ ij
  have sum : i+j=n := Finset.mem_antidiagonal.mp ij
  by_cases x : coeff i (Rows u) = 0
  · simp [x]
  by_cases y : coeff j (Cols u) = 0
  · simp [y]
  exact False.elim (pre (min i j) (by omega) (earlier u x y))

theorem sign_at (e : coeff h (Pop u) = 1) :
    (coeff h (Contrast.S u) = 1 ∨ coeff h (Contrast.S u) = -1) ∧
    coeff h (Rows u) * coeff h (Cols u) = coeff h (Contrast.S u) := by
  simp only [Pop,Contrast.S,signedSum,Rows,Cols,a,b,c,d,map_add,map_sub] at e ⊢
  rcases bit u.p u.p h with l|l <;> rcases bit u.p u.q h with m|m <;>
    rcases bit u.q u.p h with n|n <;> rcases bit u.q u.q h with o|o <;>
      rw [l,m,n,o] at e ⊢ <;> first | decide | omega

theorem first_digits (f : First u h) :
    Low h (Rows u) ∧ Low h (Cols u) ∧
    (coeff h (Contrast.S u) = 1 ∨ coeff h (Contrast.S u) = -1) ∧
    coeff (h+h) (K u) = coeff h (Contrast.S u) := by
  obtain ⟨unit,mul⟩ := sign_at u f.2
  have x : coeff h (Rows u) ≠ 0 := by
    intro z
    rw [z,zero_mul] at mul
    omega
  have y : coeff h (Cols u) ≠ 0 := by
    intro z
    rw [z,mul_zero] at mul
    omega
  have lx : Low h (Rows u) := by
    intro i hi
    exact Classical.byContradiction fun ne => f.1 i hi (from_row u hi.le ne y)
  have ly : Low h (Cols u) := by
    intro i hi
    exact Classical.byContradiction fun ne => f.1 i hi (from_col u hi.le x ne)
  exact ⟨lx,ly,unit,(leading lx ly).trans mul⟩

/-- The first shift with exactly one match determines the order of K
    including the zero case, without doing any polynomial arithmetic. -/
theorem low_iff (n : ℕ) :
    Low n (K u) ↔ ∀ i, i+i < n → coeff i (Pop u) ≠ 1 := by
  constructor
  · intro low i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi e
      have f : First u i := ⟨fun j hj => ih j hj (by omega),e⟩
      obtain ⟨_,_,s,z⟩ := first_digits u f
      rw [low _ hi] at z
      omega
  · intro pre
    apply low_le (low_none u (h := (n+1)/2) _) (by omega)
    exact fun i hi => pre i (by omega)

theorem zero_iff : K u = 0 ↔ ∀ i, coeff i (Pop u) ≠ 1 := by
  constructor
  · intro eq i
    apply (low_iff u (i+i+1)).mp _ i (by omega)
    rw [eq]
    intro j _; simp
  · intro none
    ext i
    rw [map_zero]
    exact (low_iff u (i+1)).mpr (fun j _ => none j) i (by omega)

#print axioms first_digits
#print axioms low_iff
#print axioms zero_iff
end
end Avoidance.Single
