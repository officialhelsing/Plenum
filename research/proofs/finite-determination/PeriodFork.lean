import EndpointRead
namespace Exchange.Fork
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Avoidance.LongDelay Boundary.TwoEnds
noncomputable section
variable {k h i r j t N : ℕ} (u v : Dict k) {B Y : Series}
set_option maxHeartbeats 1100000

def Period (x : Dict k) (j : ℕ) : Prop :=
  coeff j (a x) = 1 ∨ coeff j (d x) = 1

theorem sign_period (cu : Clear u) (s : i<k) :
    Period u i ↔ 0 < coeff i (Contrast.S u) := by
  have z := cu i s
  rw [map_add] at z
  have x := bounds u.p u.p i
  have y := bounds u.q u.q i
  unfold Period a d
  unfold a d at z
  omega

theorem fall (cu : Clear u) (s : i<k) (nonpos : coeff i (Contrast.S u) ≤ 0) :
    coeff i (cycles u) = 0 := by
  have z := mt (sign_period u cu s).mp (not_lt.mpr nonpos)
  have x := bounds u.p u.p i
  have y := bounds u.q u.q i
  unfold Period a d at z
  apply absent u s.le <;> simp only [a,d] <;> omega

theorem difference (cu : Clear u) (cv : Clear v) (tk : t<k)
    (pre : Shared u v) (low : Low t (Contrast.S u-Contrast.S v)) :
    coeff t (cycles u)-coeff t (cycles v) = coeff t (Pop u)-coeff t (Pop v) := by
  have a₁ : Low t (diag u-diag v) := by
    intro j hj
    have z := low j hj
    rw [map_sub,sub_eq_zero] at z
    rw [map_sub,diag,diag,map_sub,map_sub,cu j (by omega),cv j (by omega),z,sub_self]
  have b₁ : Low 1 (diag u+diag v) := by
    intro j hj
    rw [show j=0 by omega,map_add,start_diag,start_diag,add_zero]
  have z := a₁.mul b₁ t (by omega)
  rw [show (diag u-diag v)*(diag u+diag v)=diag u*diag u-diag v*diag v by ring,map_sub] at z
  have s0 : coeff 0 (Contrast.S u)=2 := by rw [coeff_zero_eq_constantCoeff_apply,start_S]
  have eq := (fold (det_origin u) s0 (gap_eq u v pre) (by omega : t<3*k-1) low).2
  rw [map_sub,map_sub] at eq
  rw [expand_cycles,expand_cycles,two_mul,two_mul,population_read u cu tk,population_read v cv tk]
  simp only [map_add,map_sub] at z ⊢
  simp only [diag,map_sub,map_add] at z ⊢
  have tu := cu t tk
  have tv := cv t tk
  rw [map_add] at tu tv
  omega

/-- Oriented forms of the first change of signed coefficients.
    Either a singleton switches type, or two self-matches replace no match. -/
theorem shape (cu : Clear u) (cv : Clear v) (tk : t<k)
    (pre : Shared u v) (low : Low t (Contrast.S u-Contrast.S v))
    (jump : coeff t (Contrast.S u-Contrast.S v)=2) :
    (coeff t (Contrast.S u)=1 ∧ coeff t (Contrast.S v)= -1 ∧
      coeff t (cycles u)=0 ∧ coeff t (cycles v)=0) ∨
    (coeff t (Contrast.S u)=2 ∧ coeff t (Contrast.S v)=0 ∧
      coeff t (cycles u)=2 ∧ coeff t (cycles v)=0) := by
  have z := difference u v cu cv tk pre low
  rw [population_read u cu tk,population_read v cv tk] at z
  have x := signed_bound u t
  have y := signed_bound v t
  rw [map_sub] at jump
  have p := fall v cv tk (by omega)
  have q := fall u cu tk
  by_cases neg : coeff t (Contrast.S u) ≤ 0
  · have := q neg
    omega
  · omega

theorem first_period (hk : 0<k) (pre : Shared u v) (diff : ¬Identical u v)
    (low : Low t (Contrast.S u-Contrast.S v))
    (jump : coeff t (Contrast.S u-Contrast.S v)=2 ∨ coeff t (Contrast.S u-Contrast.S v)= -2)
    (tk : t<k) :
    (∀ i<t, Period u i ↔ Period v i) ∧ (Period u t ↔ ¬ Period v t) := by
  obtain ⟨cu,cv⟩ := split_clear u v hk pre diff
  constructor
  · intro i hi
    have e := low i hi
    rw [map_sub,sub_eq_zero] at e
    rw [sign_period u cu (by omega),sign_period v cv (by omega),e]
  rw [sign_period u cu tk,sign_period v cv tk]
  rcases jump with x | x
  · have := shape u v cu cv tk pre low x
    omega
  · have rev : Low t (Contrast.S v-Contrast.S u) := by
      intro j hj
      have z := low j hj
      rw [map_sub] at z ⊢
      omega
    have := shape v u cv cu tk (fun n hn => (pre n hn).symm) rev
      (by rw [map_sub] at x ⊢;omega)
    omega

#print axioms sign_period
#print axioms difference
#print axioms shape
#print axioms first_period
end
end Exchange.Fork
