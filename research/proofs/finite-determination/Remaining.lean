import Absence
import Stride
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l p L J : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1900000
open scoped Classical
open Exchange.Traces Avoidance.ReturnGap.Fringe

open Avoidance.ReturnGap.Border

def Survives (u v : Dict k) (h t : ℕ) : Prop :=
  Choice u v h t ∧ (coeff t (Contrast.S u)=2 → 4≤h → 4≤t-h-h → k+3<3*(t-h))

theorem tighten (s : Separate u) (q : Choice u v h t) : Survives u v h t := by
  refine ⟨q,?_⟩
  intro du h4 p4
  rcases q with a|⟨_,_,req,x,y,ex,_,z⟩
  · have := a.1;omega
  have le := req.2.1
  by_contra! ge
  have sx : Separate x := by
    rcases ex with e|e
    · rwa [e]
    rw [e]; exact s.swapped
  exact exclude_boundary z.1 sx (by omega) h4 p4

theorem remaining (u v : Dict k) (hk : 3≤k)
    (pre : ∀ n<4*k, A u n=A v n) (diff : ¬∀ n, A u n=A v n) :
    (((A u (4*k) : ℤ)-A v (4*k)=1) ∨ ((A v (4*k) : ℤ)-A u (4*k)=1)) ∧
    ∃ h t, 0<h ∧ h≤t ∧ h+t<k ∧ coeff h (Pop u)=1 ∧ coeff h (Pop v)=1 ∧
      (∀ i, 0<i → i<h → coeff i (Pop u)=0 ∧ coeff i (Pop v)=0) ∧
      Low t (Contrast.S u-Contrast.S v) ∧
      (∀ i<t, Period u i ↔ Period v i) ∧ (Period u t ↔ ¬Period v t) ∧
      (Survives u v h t ∨ Survives v u h t) := by
  obtain ⟨h,t,a,b,c,d,e,f,g,q,w,z⟩ := count_window u v hk pre diff
  have h₁ := Atlas.unit_gap u v hk pre
  have h₂ := mt (Atlas.last_bit u v hk pre).1.mpr diff
  refine ⟨by omega,h,t,a,b,c,d,e,f,g,q,w,?_⟩
  rcases z with a|a
  · exact .inl (tighten (separate hk pre diff) a)
  have rev : Shared v u := fun n hn => (pre n hn).symm
  exact .inr (tighten (separate hk rev (fun he => diff fun n => (he n).symm)) a)

#print Survives
#check remaining
#print axioms remaining
#print axioms Atlas.two_continuations
#print axioms Atlas.last_bit

end
end Exchange.Reentry

