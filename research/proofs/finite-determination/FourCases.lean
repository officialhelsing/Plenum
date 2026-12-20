import Backstep
import Diagonal

namespace Exchange.Traces
open Exchange.Diagonal
variable {α : Type} {X Y : Nat → α} {p q h r t k L J : Nat}
set_option maxHeartbeats 1400000

structure Forward (k h p r t L J : Nat) (X Y : Nat → α) : Prop where
  h4 : 4≤h
  p4 : 4≤p
  rp : r=h+p
  tp : t=h+r
  lp : L=r+p
  jp : J=L+p
  width : k+3=3*r
  xy : Link k X Y h
  yx : Link k Y X r
  per : Link k Y Y t
  first : Link k X Y L

theorem forward_again (f : Forward k h p r t L J X Y) (sep : Apart X Y)
    (nz : p%(2*h)≠0) (no : ¬Link k Y Y p) : ¬Link k X Y J := by
  obtain ⟨h4,p4,rp,tp,lp,jp,width,xy,yx,per,first⟩ := f
  intro next
  have a : Trace Y p (2*h) := by
    refine ⟨by omega,by omega,?_,?_,?_⟩
    · intro j fit
      have w := first j (by omega)
      rw [show L+j=h+(p+(p+j)) by omega,xy _ (by omega)] at w
      exact w.symm
    · intro j fit
      rw [show p+2*h=t by omega]
      exact per j (by omega)
    · intro j fit
      have w := next j (by omega)
      rw [show J+j=L+(p+j) by omega,first _ (by omega)] at w
      exact w.symm
  have gap : ¬∀ j, j<p+p+2*h-2 → Good Y p j := by
    intro all
    apply no
    intro j fit
    by_cases lo : j<t
    · exact Eq.symm (all j (by omega))
    have w := per (p+(j-t)) (by omega)
    have u := per (j-t) (by omega)
    rw [show t+(p+(j-t))=p+j by omega] at w
    rw [show t+(j-t)=j by omega] at u
    exact w.trans ((Eq.symm (all (j-t) (by omega))).trans u.symm)
  have c := rigid a nz gap
  apply sep
  intro j small
  have e := a.start (h+j) (by omega)
  unfold Good at e
  rw [show p+(h+j)=r+j by omega,yx _ (by omega)] at e
  rw [←e,c (h+j) (by omega),c j (by omega)]

theorem other_three (f : Forward k h p r t L J X Y) (sep : Apart X Y)
    (miss : ¬∀ j, k+1≤L+j → j<t → X (L+j-t)=Y j) :
    ¬Link k X X J ∧ ¬Link k Y X J ∧ ¬Link k Y Y J := by
  obtain ⟨h4,p4,rp,tp,lp,jp,width,xy,yx,per,first⟩ := f
  have same (j : Nat) (hj : j<2) : X (J+(h+j))=X j := by
    rw [show J+(h+j)=L+(r+j) by omega,first (r+j) (by omega),yx j (by omega)]
  refine ⟨?_,?_,?_⟩
  · intro e
    apply sep
    intro j hj
    have w := same j hj
    rw [e _ (by omega),xy j (by omega)] at w
    exact w.symm
  · intro e
    apply miss
    intro j missing small
    have w := e (j-r) (by omega)
    rw [show J+(j-r)=t+(p+(p+j)-t) by omega,per _ (by omega)] at w
    rw [show L+j-t=h+(p+(p+j)-t) by omega,xy _ (by omega),w,←yx (j-r) (by omega),
      show r+(j-r)=j by omega]
  intro e
  apply sep
  intro j hj
  have w := same j hj
  rw [show J+(h+j)=h+(J+j) by omega,xy _ (by omega),e j (by omega)] at w
  exact w.symm

#print axioms forward_again
#print axioms other_three
end Exchange.Traces
