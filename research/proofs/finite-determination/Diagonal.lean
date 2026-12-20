import Std
/- Pure word argument. Here k is width minus one. -/
namespace Exchange.Diagonal
variable {α : Type} {X Y : Nat → α} {k h r p t L J : Nat}
set_option maxHeartbeats 1200000

def Link (k : Nat) (X Y : Nat → α) (i : Nat) := ∀ j, i+j<k+1 → X (i+j)=Y j

structure Frame (k h r p t L J : Nat) (X Y : Nat → α) : Prop where
  h4 : 4≤h
  p4 : 4≤p
  rp : r=h+p
  tp : t=h+r
  lp : L=r+p
  jp : J=L+p
  width : k+3=3*r
  xy : Link k X Y h
  yx : Link k Y X r
  periodX : Link k X X t
  first : Link k X X L

def Apart (X Y : Nat → α) := ¬ ∀ j, j<2 → X j=Y j

theorem alternatives (f : Frame k h r p t L J X Y) (sep : Apart X Y) :
    ¬Link k X X J ∧ ¬Link k Y X J ∧ ¬Link k Y Y J := by
  obtain ⟨h4,p4,rp,tp,lp,jp,width,xy,yx,per,first⟩ := f
  refine ⟨?_,?_,?_⟩
  · intro e
    apply sep
    intro j hj
    have a := first (p+j) (by omega)
    have b := first (h+j) (by omega)
    rw [show L+(p+j)=J+j by omega,e j (by omega)] at a
    rw [show L+(h+j)=t+(p+j) by omega,per (p+j) (by omega),xy j (by omega)] at b
    exact a.trans b
  · intro e
    apply sep
    intro j hj
    have w := e (h+j) (by omega)
    rw [show J+(h+j)=r+(L+j) by omega,yx (L+j) (by omega),first j (by omega),
      xy j (by omega)] at w
    exact w
  · intro e
    apply sep
    intro j hj
    have w := e (h+j) (by omega)
    rw [show J+(h+j)=r+(L+j) by omega,yx (L+j) (by omega),first j (by omega),
      ←xy (h+j) (by omega),←first (h+(h+j)) (by omega),
      show L+(h+(h+j))=t+(r+j) by omega,per (r+j) (by omega)] at w
    have z := xy (J+j) (by omega)
    rw [show h+(J+j)=L+(r+j) by omega,first (r+j) (by omega),e j (by omega)] at z
    exact w.trans z

theorem forward_cut (f : Frame k h r p t L J X Y) (sep : Apart X Y)
    (early : ∀ i, 0<i → i<h → ¬Link k X X i)
    (e : Link k X Y J) : Link k X X (J-h) := by
  obtain ⟨h4,p4,rp,tp,lp,jp,width,xy,yx,per,first⟩ := f
  by_cases large : h≤p
  · intro j hj
    by_cases lo : j<h
    · have w := first (p-h+j) (by omega)
      rw [show L+(p-h+j)=J-h+j by omega] at w
      have q := first j (by omega)
      rw [show L+j=t+(p-h+j) by omega,per (p-h+j) (by omega)] at q
      exact w.trans q
    have w := e (j-h) (by omega)
    rw [show J+(j-h)=J-h+j by omega,←xy (j-h) (by omega),show h+(j-h)=j by omega] at w
    exact w
  by_cases near : p+1=h
  · exfalso
    have const (a : Nat) (ha : a≤h+1) : X a=X 0 := by
      induction a with
      | zero => rfl
      | succ a ih =>
        have w := first (a+1) (by omega)
        rw [show L+(a+1)=t+a by omega,per a (by omega)] at w
        exact w.symm.trans (ih (by omega))
    apply sep
    intro j hj
    rw [←xy j (by omega),const (h+j) (by omega),const j (by omega)]
  exfalso
  apply early (h-p) (by omega) (by omega)
  intro j hj
  by_cases lo : h-p+j<t-2
  · have w := first (h-p+j) (by omega)
    rw [show L+(h-p+j)=t+j by omega,per j (by omega)] at w
    exact w.symm
  by_cases hi : t≤h-p+j
  · have w := per (h-p+j-t) (by omega)
    rw [show t+(h-p+j-t)=h-p+j by omega,←first (h-p+j-t) (by omega),
      show L+(h-p+j-t)=j by omega] at w
    exact w
  have w := e (j-p) (by omega)
  rw [show J+(j-p)=L+j by omega,first j (by omega),←xy (j-p) (by omega),
    show h+(j-p)=h-p+j by omega] at w
  exact w.symm

#print axioms alternatives
#print axioms forward_cut
end Exchange.Diagonal
