import NoDiagonal
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1800000
open scoped Classical

open Avoidance.ReturnGap.Fringe

theorem boundary_parity (z : Placed u v h r t) (sep : Separate u)
    (size : k+3=3*r) (h4 : 4≤h) (p4 : 4≤r-h) :
    ¬Edge u.p u.p (r+(r-h)) ∧ ¬Edge u.q u.q (r+(r-h)) ∧ t%2=1 := by
  have ht := z.eq
  obtain ⟨na,nd⟩ := no_diagonal (p:=r-h) (L:=r+(r-h)) (J:=r+(r-h)+(r-h))
    z sep size h4 p4 (by omega) rfl rfl
  refine ⟨na,nd,?_⟩
  obtain ⟨_,x,y,a,b,pa,pb,hit,_,co⟩ := boundary u v z size
  by_contra wrong
  have dt : 2 ∣ t := by omega
  have ds : 2 ∣ r+(r-h)+a+t-b := by
    rcases pa with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases pb with ⟨rfl,w⟩|⟨rfl,w⟩
    · exact (na hit).elim
    · omega
    · omega
    exact (nd hit).elim
  have dv := Nat.dvd_gcd dt ds
  rw [show Nat.gcd t (r+(r-h)+a+t-b)=1 from co] at dv
  omega

def Progression (u v : Dict k) (h r t : ℕ) :=
  (t+r≤k+2 → ∀ n, h+(r-h)*n≤k →
     Direct v v.p v.q (h+(r-h)*n) ∧
     (∃ x y, Member u x ∧ Member u y ∧ Direct u x y (h+(r-h)*n)) ∧
     (r<h+(r-h)*n → ∃ x y a b, Phase u h x a ∧ Phase u h y b ∧
       Direct u x y (h+(r-h)*n) ∧ ¬Fills k t (h+(r-h)*n) x y ∧
       k+1+Nat.gcd t (h+(r-h)*n+a+t-b)<t+(h+(r-h)*n))) ∧
  (k+3=3*r → 4≤h → 4≤r-h →
    ¬Edge u.p u.p (r+(r-h)) ∧ ¬Edge u.q u.q (r+(r-h)) ∧ t%2=1)

def Branch (u v : Dict k) (h t : ℕ) :=
  (coeff t (Contrast.S u)=1 ∧ coeff t (Contrast.S v)= -1) ∨
  (coeff t (Contrast.S u)=2 ∧ coeff t (Contrast.S v)=0 ∧ Required k h t ∧
    ∃ x y, (x=u ∨ x=sw u) ∧ (y=v ∨ y=sw v) ∧
      Placed x y h (t-h) t ∧ Progression x y h (t-h) t)

theorem refine_branch (sep : Separate u) (q : Avoidance.ReturnGap.Fringe.Alternative u v h t) :
    Branch u v h t := by
  rcases q with a₁|⟨a₁,a₂,a₃,x,y,ex,ey,z,_,_⟩
  · exact .inl a₁
  have sep' : Separate x := by rcases ex with e|e; rw [e];exact sep; rw [e];exact sep.swapped
  refine .inr ⟨a₁,a₂,a₃,x,y,ex,ey,z,?_,boundary_parity z sep'⟩
  intro room n fit
  exact ⟨forward z room fit,forced z room fit,fun ri => all_steps z room ri fit rfl⟩

theorem progression_window (u v : Dict k) (hk : 3≤k)
    (pre : ∀ n<4*k, A u n=A v n) (diff : ¬∀ n, A u n=A v n) :
    ∃ h t, 0<h ∧ h≤t ∧ h+t<k ∧ coeff h (Pop u)=1 ∧ coeff h (Pop v)=1 ∧
      (∀ i, 0<i → i<h → coeff i (Pop u)=0 ∧ coeff i (Pop v)=0) ∧
      Low t (Contrast.S u-Contrast.S v) ∧
      (∀ i<t, Period u i ↔ Period v i) ∧ (Period u t ↔ ¬Period v t) ∧
      (Branch u v h t ∨ Branch v u h t) := by
  obtain ⟨h,t,a₁,a₂,a₃,b₁,b₂,b₃,c₁,c₂,c₃,d₁⟩ := refined_window u v (by omega) pre diff
  refine ⟨h,t,a₁,a₂,a₃,b₁,b₂,b₃,c₁,c₂,c₃,?_⟩
  rcases d₁ with e|e
  · exact .inl (refine_branch (separate hk pre diff) e)
  have rev : Shared v u := fun n hn => (pre n hn).symm
  exact .inr (refine_branch (separate hk rev (fun he => diff fun n => (he n).symm)) e)

#print axioms boundary_parity
#print axioms progression_window
end
end Exchange.Reentry
