import LastMarker
namespace Avoidance.Single
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast PowerSeries
noncomputable section

def fourA : Dict 3 := ⟨[false,false,false,true],[false,true,false,false],rfl,rfl,by decide⟩
def fourB : Dict 3 := ⟨[false,false,false,true],[false,true,false,true],rfl,rfl,by decide⟩

theorem four_values :
    Pop fourA = 2 + 2*Z^2 + 2*Z^3 ∧ Pop fourB = 2 + 2*Z^2 := by
  simp [Pop,a,b,c,d,fourA,fourB,corr,Avoidance.Overlap.C,flag,indicator]
  constructor <;> ring

theorem endpoint_examples (k : ℕ) (hk : 3 ≤ k) :
    ∃ u v : Dict k, (∀ i, coeff i (Pop u) ≠ 1) ∧
      (∀ i, coeff i (Pop v) ≠ 1) ∧ Pop u - Pop v = 2*Z^k := by
  by_cases w : k=3
  · subst k
    refine ⟨fourA,fourB,?_,?_,?_⟩
    · intro i
      rw [four_values.1]
      simp only [show (2:Series) = 1+1 by norm_num,add_mul,one_mul,
        map_add,coeff_one,coeff_X_pow]
      split_ifs <;> omega
    · intro i
      rw [four_values.2]
      simp only [show (2:Series) = 1+1 by norm_num,add_mul,one_mul,
        map_add,coeff_one,coeff_X_pow]
      split_ifs <;> omega
    · rw [four_values.1,four_values.2]; ring
  obtain ⟨n,rfl⟩ : ∃ n, k=n+4 := ⟨k-4,by omega⟩
  obtain ⟨e,f⟩ := totals_last n
  refine ⟨lastHit n,quiet n,?_,?_,?_⟩
  · intro i
    rw [f]
    simp only [show (2:Series) = 1+1 by norm_num,add_mul,one_mul,
      map_add,coeff_one,coeff_X_pow]
    split_ifs <;> omega
  · intro i
    rw [e]
    simp only [show (2:Series) = 1+1 by norm_num,map_add,coeff_one]
    split_ifs <;> omega
  · rw [e,f]; ring

theorem need_last (k : ℕ) (hk : 3 ≤ k) :
    ∃ u v : Dict k, (∀ i, coeff i (Pop u) ≠ 1) ∧
      (∀ i, coeff i (Pop v) ≠ 1) ∧
      (∀ i < k+1+k, A u i = A v i) ∧ Pop u ≠ Pop v := by
  obtain ⟨u,v,a,b,diff⟩ := endpoint_examples k hk
  refine ⟨u,v,a,b,?_,?_⟩
  · apply (read_cross u v k).mpr
    rw [decompose,diff,(zero_iff u).mpr a,(zero_iff v).mpr b,zero_mul,zero_mul,
      sub_zero,add_zero,mul_comm (2:Series),mul_assoc]
    exact shift _ _
  · intro eq
    have e := congrArg (coeff k) diff
    rw [eq,sub_self,map_zero,two_mul,map_add,coeff_X_pow,if_pos rfl] at e
    omega

/-- Both thresholds are exact, even if the promise is imposed on both
    dictionaries for the necessity direction. N counts start at the empty word. -/
theorem exact_window (k t N : ℕ) (hk : 3 ≤ k) :
    (∀ u v : Dict k, NoneBefore u t →
        (∀ i < N, A u i = A v i) → Pop u = Pop v) ↔
      ((k+1)/2 ≤ t ∧ 2*(k+1) ≤ N) := by
  constructor
  · intro recovers
    constructor
    · apply (recovery_threshold k t hk).2.mpr
      exact fun u v h _ g => recovers u v h fun i _ => g i
    · by_contra! low
      obtain ⟨u,v,a,_,same,ne⟩ := need_last k hk
      exact ne (recovers u v (fun i _ => a i) (fun i hi => same i (by omega)))
  · rintro ⟨cut,bound⟩ u v f a
    exact (recovery_threshold k t hk).1.mp cut u v f (fun i hi => a i (by omega))

#print axioms need_last
#print axioms exact_window
end
end Avoidance.Single
