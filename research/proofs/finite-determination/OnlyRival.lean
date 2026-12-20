import TransferPeriod
namespace Exchange.Fork
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Avoidance.LongDelay Boundary.TwoEnds
noncomputable section
variable {k h i r j t N : ℕ} (u v : Dict k) {B Y : Series}
set_option maxHeartbeats 1100000

theorem det_direction (hk : 0<k) (pre : Shared u v) (test : Test k B Y) (sol : fits u B Y) :
    ∀ i, -weight u B Y * coeff i (Det u-Det v) = defect u v * coeff i Y := by
  obtain ⟨a₁,x⟩ := residual_form u hk test sol
  obtain ⟨a₂,y⟩ := residual_form v hk test (fit_shared u v pre sol)
  have rel : 4*residual u B Y*Det v - 4*residual v B Y*Det u =
      Contrast.R u v * Y := by
    unfold residual Contrast.R; ring
  rw [x,y,lone u v hk pre] at rel
  have atIndex (i : ℕ) :
      a₁ * coeff i (Det v) - a₂ * coeff i (Det u) = defect u v * coeff i Y := by
    have e := congrArg (coeff (3*k-1+i)) rel
    simp only [show (4:Series)=2+2 by norm_num,add_mul,two_mul,mul_assoc,
      map_add,map_sub,coeff_X_pow_mul',Nat.le_add_right,if_true,Nat.add_sub_cancel_left,
      coeff_C_mul] at e
    linarith only [e]
  have z := fit_shared u v pre sol
  have eq : a₂=a₁ := by rw [← read_weight v hk z y,← read_weight u hk sol x,weight_shared u v pre test]
  subst a₂
  rw [read_weight u hk sol x]
  intro i
  rw [map_sub,← atIndex];ring


def orient (x : Dict k) (t : ℕ) : ℤ := if 0 < coeff t (a x+d x) then 2 else -2

theorem oriented (hk : 0<k) (pre : Shared u v) (diff : ¬Identical u v)
    (tk : t<k) (lo : Low t (Contrast.S u-Contrast.S v))
    (jump : coeff t (Contrast.S u-Contrast.S v)=2 ∨ coeff t (Contrast.S u-Contrast.S v)= -2) :
    coeff t (Contrast.S u-Contrast.S v) = orient u t := by
  obtain ⟨cu,cv⟩ := split_clear u v hk pre diff
  have flip := (first_period u v hk pre diff lo jump tk).2
  rw [sign_period u cu tk,sign_period v cv tk] at flip
  have su := signed_bound u t
  have sv := signed_bound v t
  rw [map_sub] at jump
  rw [map_sub,orient,cu t tk]
  split <;> omega

theorem counterform (hk : 0<k) (pre : Shared u v) (diff : ¬Identical u v)
    (test : Test k B Y) (sol : fits u B Y) (lo : Low t B) (nz : coeff t B ≠ 0) :
    defect u v * coeff t B = -weight u B Y * orient u t ∧
    (∀ i, coeff t B * coeff i (Contrast.S u-Contrast.S v) = orient u t * coeff i B) ∧
    (∀ i, coeff t B * coeff i (Det u-Det v) = orient u t * coeff i Y) := by
  have rel := direction u v hk pre test sol
  have det := det_direction u v hk pre test sol
  have c : -weight u B Y ≠ 0 := by
    intro bad
    have e := rel t
    rw [bad,zero_mul] at e
    exact diff ((all_iff u v hk pre).mpr ((mul_eq_zero.mp e.symm).resolve_right nz))
  obtain ⟨_,_,_,sm,_,_,jump⟩ := identified u v hk pre diff test sol lo nz
  have low : Low t (Contrast.S u-Contrast.S v) := by
    intro i hi
    have e := rel i
    rw [lo i hi,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left c
  have line := (rel t).symm
  rw [oriented u v hk pre diff (by omega) low jump] at line
  refine ⟨line,?_,?_⟩
  · intro i
    apply mul_left_cancel₀ c
    rw [mul_left_comm,rel i,← mul_assoc (-weight u B Y),← line]
    ring
  · intro i
    apply mul_left_cancel₀ c
    rw [mul_left_comm,det i,← mul_assoc (-weight u B Y),← line]
    ring

/-- A violation at a single coefficient settles the whole comparison.
    Neither the index nor the failed test uses the second dictionary. -/
theorem outside (hk : 0<k) (pre : Shared u v)
    (test : Test k B Y) (sol : fits u B Y) (lo : Low t B) (nz : coeff t B ≠ 0)
    (fail : ∃ i, ∀ s : ℤ, -2 ≤ s → s ≤ 2 →
      coeff t B * (coeff i (Contrast.S u)-s) ≠ orient u t * coeff i B) : Identical u v := by
  by_contra diff
  obtain ⟨i,f⟩ := fail
  have e := (counterform u v hk pre diff test sol lo nz).2.1 i
  have z := signed_bound v i
  rw [map_sub] at e
  exact f _ z.1 z.2 e

#print axioms det_direction
#print axioms oriented
#print axioms counterform
#print axioms outside
end
end Exchange.Fork
