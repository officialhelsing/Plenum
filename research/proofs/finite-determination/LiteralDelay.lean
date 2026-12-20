import LiteralSeries
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l p L J : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1900000
open scoped Classical
open Exchange.Traces Avoidance.ReturnGap.Fringe
namespace Sharp

theorem delay (u v : Dict k) (n : ℕ) (W : Series) (c : constantCoeff W=1)
    (e : R u v=4*(Z^n*W)) :
    (∀ j<k+1+n,A u j=A v j) ∧ A u (k+1+n)=A v (k+1+n)+1 := by
  have lo : Low n (R u v) := by
    intro j lt
    rw [e,show (4:Series)=2+2 by norm_num,add_mul,two_mul,map_add,map_add,
      Z,coeff_X_pow_mul',if_neg (by omega)]
    norm_num
  have pre := (read_cross u v n).mpr lo
  have left : Low 0 (4*(Q u*Q v)) := fun _ a => by omega
  have right : Low (k+1+n) (F u-F v) := by
    intro i a
    rw [map_sub,coeff_F,coeff_F,pre _ a,sub_self]
  have eq := leading left right
  rw [zero_add,cross_identity,Z,coeff_X_pow_mul',if_pos (by omega),Nat.add_sub_cancel_left,
    e,show (4:Series)=2+2 by norm_num,add_mul,two_mul,map_add,map_add,Z,coeff_X_pow_mul',
    if_pos le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,c,map_sub,coeff_F,coeff_F] at eq
  simp only [coeff_zero_eq_constantCoeff_apply,map_mul,map_add,start_Q,map_ofNat] at eq
  exact ⟨pre,by omega⟩

def Witness (u v : Dict k) (h : ℕ) : Prop :=
  Quiet u h ∧ Quiet v h ∧ Live u h ∧ Live v h ∧
  (∀ i≤k+1+h, coeff i (statistic u)=coeff i (statistic v)) ∧
  (∀ j<2*(k+1)+h, A u j=A v j) ∧
  A u (2*(k+1)+h)=A v (2*(k+1)+h)+1

theorem all_large (h : ℕ) (big : 2≤h) : Witness (leftPair h big) (rightPair h big) h := by
  obtain ⟨a,b⟩ := quiet h big
  obtain ⟨q,w⟩ := cuts h big
  have c : constantCoeff (1+(Z^h)^2+poly (late h)) = 1 := by
    rw [←coeff_zero_eq_constantCoeff_apply,←pow_mul]
    simp [poly,Z,late,show h*2≠0 by omega]
  have e := delay _ _ _ _ c (signal h big)
  refine ⟨a,b,⟨_,_,.inr rfl,.inr rfl,(q.dd h).mpr rfl⟩,
    ⟨_,_,.inl rfl,.inr rfl,(w.bb h).mpr (.inl rfl)⟩,?_,?_,?_⟩
  · intro i ik
    have z := congrArg (coeff i) (loss_diff h big)
    rw [map_sub,Z,coeff_X_pow_mul'] at z
    split at z
    · rw [poly,coeff_mk,if_neg (show ¬late h (i-2*h) by unfold late;omega)] at z
      exact (sub_eq_zero.mp z).symm
    exact (sub_eq_zero.mp z).symm
  · intro j hj
    exact e.1 j (by omega)
  rw [show 2*(3*h-1+1)+h=3*h-1+1+4*h by omega]
  exact e.2

#print axioms delay
#print axioms all_large

end Sharp
end
end Exchange.Reentry

