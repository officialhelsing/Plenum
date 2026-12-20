import FirstSplit
namespace Exchange.Fork
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single
noncomputable section
variable {k h i r j t N : ℕ}
set_option maxHeartbeats 900000


def Same (u v : Dict k) (j : ℕ) : Prop :=
  (coeff j (Pop u) = 1 ↔ coeff j (Pop v) = 1)

def SameTail (u v : Dict k) : Prop :=
  ∀ h, First u h → ∀ j, h+h ≤ j → j<k → Same u v j

variable (u v : Dict k)

theorem half_step (hk : 1≤k) (pre : ∀ n < 4*k, A u n = A v n)
    (diff : ¬∀ n, A u n = A v n) :
    ∃ h t, 0<h ∧ h≤t ∧ h+t<k ∧ First u h ∧ First v h ∧
      (∀ i, 0<i → i<h → coeff i (Pop u)=0 ∧ coeff i (Pop v)=0) ∧
      Low t (Contrast.S u-Contrast.S v) ∧
      (coeff t (Contrast.S u-Contrast.S v)=2 ∨ coeff t (Contrast.S u-Contrast.S v)= -2) ∧
      (∀ j<h+t, Same u v j) ∧ ¬ Same u v (h+t) := by
  classical
  obtain ⟨h,pos,room,one,two,early⟩ := obstruction u v hk pre diff
  have fu : First u h := by
    refine ⟨?_,one⟩
    intro i lt
    by_cases z : i=0
    · rw [z,origin_two];decide
    · rw [(early i (by omega) lt).1];decide
  have fv : First v h := by
    refine ⟨?_,two⟩
    intro i lt
    by_cases z : i=0
    · rw [z,origin_two];decide
    · rw [(early i (by omega) lt).2];decide
  have ex := must_split u v (by omega) pre diff
  let t := Nat.find ex
  have low : Low t (Contrast.S u-Contrast.S v) :=
    fun j lt => Classical.byContradiction (Nat.find_min ex lt)
  obtain ⟨le,small,unit,old,last⟩ := bump u v fu fv room early pre low (Nat.find_spec ex)
  refine ⟨h,t,pos,le,small,fu,fv,early,low,unit,old,?_⟩
  unfold Same; tauto

theorem mask_cutoff (hk : 1≤k) (s : SameTail u v)
    (pre : ∀ n < 4*k, A u n = A v n) : ∀ n, A u n = A v n := by
  by_contra bad
  obtain ⟨h,t,_,le,small,f,_,_,_,_,_,no⟩ := half_step u v hk pre bad
  exact no (s h f (h+t) (by omega) small)

theorem signed_cutoff (hk : 1≤k)
    (s : ∀ h, First u h → ∀ i, h≤i → h+i<k →
      coeff i (Contrast.S u) = coeff i (Contrast.S v))
    (pre : ∀ n < 4*k, A u n = A v n) : ∀ n, A u n = A v n := by
  by_contra bad
  obtain ⟨h,t,_,le,small,f,_,_,_,unit,_⟩ := half_step u v hk pre bad
  simp only [map_sub,s h f t le small,sub_self] at unit
  omega

theorem mask_sharp (j : ℕ) :
    (∀ x y : Dict (j+3), SameTail x y →
      (∀ n ≤ 4*j+11, A x n = A y n) → ∀ n, A x n = A y n) ∧
    (∃ x y : Dict (j+3), SameTail x y ∧
      (∀ n < 4*j+11, A x n = A y n) ∧ A y (4*j+11) = A x (4*j+11) + 1) := by
  constructor
  · exact fun x y st a₁ => mask_cutoff x y (by omega) st (fun i li => a₁ i (by omega))
  · obtain ⟨x,y,same,rest⟩ := (population_sharp j).2
    refine ⟨x,y,?_,rest⟩
    intro h f i hi lt
    unfold Same
    rw [same]

#print axioms half_step
#print axioms mask_cutoff
#print axioms signed_cutoff
#print axioms mask_sharp
end
end Exchange.Fork

