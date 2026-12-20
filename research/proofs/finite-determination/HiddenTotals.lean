import SparseBlocks

namespace Avoidance.Single
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast PowerSeries
noncomputable section

theorem blocks_cancel {n j : ℕ} (le : j ≤ n) :
    (∀ i, A (leftD n j) i = A (rightD n j) i) ∧
    Pop (leftD n j) - Pop (rightD n j) = Z^(2*(n+1)) ∧
    Pop (leftD n j) = 2 + Z^(n+1) + 2*Z^(2*(n+1)) + 4*Z^(3*(n+1)) := by
  obtain ⟨aa,bb,cc,dd⟩ := left_entries le
  obtain ⟨ee,ff,gg,hh⟩ := right_entries le
  have det (k : ℕ) (u : Dict k) : Det u = a u * d u - b u * c u := rfl
  have sig (k : ℕ) (u : Dict k) : Contrast.S u = a u + d u - b u - c u := rfl
  refine ⟨equal_if _ _ ?_,?_,?_⟩
  · rw [Contrast.R,det,det,sig,sig,aa,bb,cc,dd,ee,ff,gg,hh]
    ring
  · rw [Pop,Pop,aa,bb,cc,dd,ee,ff,gg,hh,mul_comm 2 (n+1),pow_mul]
    ring
  · rw [Pop,aa,bb,cc,dd,mul_comm 2 (n+1),mul_comm 3 (n+1),pow_mul,pow_mul]
    ring

theorem block_first {n j : ℕ} (le : j ≤ n) : First (leftD n j) (n+1) := by
  have p := (blocks_cancel le).2.2
  have e : ∀ i ≤ n+1, coeff i (Pop (leftD n j)) =
      (if i = 0 then 2 else 0) + (if i = n+1 then 1 else 0) := by
    intro i hi
    rw [p,show (4:Series) = 2+2 by norm_num,add_mul]
    simp only [show (2:Series) = 1+1 by norm_num,add_mul,one_mul,
      map_add,coeff_one,coeff_X_pow]
    split_ifs <;> omega
  constructor
  · intro i hi
    rw [e i hi.le]
    split_ifs <;> omega
  · rw [e (n+1) le_rfl]
    simp

/-- Every integer width from 3h+1 through 4h realizes the information loss.
    The two dictionaries agree forever but differ in population exactly at
    shift 2h. Each first has a unique overlap at shift h. -/
theorem failure_in_band (m h : ℕ) (l : 3*h < m) (r : m ≤ 4*h) :
    ∃ u v : Dict (m-1), First u h ∧ First v h ∧
      Pop u - Pop v = Z^(2*h) ∧ coeff (2*h) (Pop u) = coeff (2*h) (Pop v) + 1 ∧
      (∀ i, A u i = A v i) := by
  obtain ⟨n,rfl⟩ : ∃ n, h = n+1 := ⟨h-1,by omega⟩
  obtain ⟨j,w,le⟩ : ∃ j, m-1 = 3*(n+1)+j ∧ j ≤ n :=
    ⟨m-1-3*(n+1),by omega,by omega⟩
  rw [w]
  obtain ⟨agree,diff,_⟩ := blocks_cancel le
  have f := block_first le
  have lo := (read_cross (leftD n j) (rightD n j) (n+1+1)).mp (fun i _ => agree i)
  refine ⟨leftD n j,rightD n j,f,shared _ _ f lo,diff,?_,agree⟩
  have e := congrArg (coeff (2*(n+1))) diff
  rw [map_sub,coeff_X_pow,if_pos rfl] at e
  omega

#print axioms failure_in_band
end
end Avoidance.Single
