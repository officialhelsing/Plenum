import DirectionOnly
import ReflectedPair
import Terminal
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1800000
open scoped Classical

open Exchange.Traces Avoidance.ReturnGap.Fringe Avoidance.ReturnGap.Terminal

def Reflection (u : Dict k) (h r t : ℕ) :=
  let L := r+(r-h)
  (∀ x y, Member u x → Member u y → (Direct u x y L ↔ x=u.q ∧ y=u.p)) ∧
  t%2=1 ∧ Nat.Coprime t (r-h) ∧ (∀ j≤k, stream u.p j=stream u.q (k-j))

theorem reflection (z : Placed u v h r t) (sep : Separate u)
    (size : k+3=3*r) (h4 : 4≤h) (p4 : 4≤r-h) :
    Reflection u h r t := by
  have ht := z.eq
  have hp : Member u u.p := .inl rfl
  have hq : Member u u.q := .inr rfl
  obtain ⟨unique,fail,odd⟩ := reverse_only z sep size h4 p4
  have link := ((unique u.q u.p hq hp).mpr ⟨rfl,rfl⟩).2.1
  have pa : Phase u h u.q h := .inr ⟨rfl,rfl⟩
  have pb : Phase u h u.p 0 := .inl ⟨rfl,rfl⟩
  have d := displacement z (by omega : r+(r-h)≤k) pa pb link fail
  rw [show r+(r-h)+h+t-0=t+t+(r-h) by omega] at d
  have co : Nat.Coprime t (r-h) := by
    have a₁ := Nat.gcd_dvd_left t (r-h)
    have a₂ := Nat.gcd_dvd_right t (r-h)
    have q := Nat.dvd_gcd a₁ (dvd_add (dvd_add a₁ a₁) a₂)
    have pos := Nat.gcd_pos_of_pos_left (t+t+(r-h)) (by omega : 0<t)
    rw [show Nat.gcd t (t+t+(r-h))=1 by omega] at q
    exact Nat.eq_one_of_dvd_one q
  refine ⟨unique,odd,co,?_⟩
  exact mirror (k:=k) (r:=r) (L:=r+(r-h)) co (by omega) p4 rfl (by omega) (by omega)
    ((literal_hit u.hp u.hp (by omega : t≤k)).mp z.aa)
    ((literal_hit u.hq u.hq (by omega : t≤k)).mp z.dd)
    ((literal_hit u.hq u.hp (by omega : r≤k)).mp z.cr) (link.read hq hp (by omega))

def Necessary (u v : Dict k) (h t : ℕ) :=
  (coeff t (Contrast.S u)=1 ∧ coeff t (Contrast.S v)= -1) ∨
  (coeff t (Contrast.S u)=2 ∧ coeff t (Contrast.S v)=0 ∧ Required k h t ∧
    ∃ x y, (x=u ∨ x=sw u) ∧ (y=v ∨ y=sw v) ∧ Placed x y h (t-h) t ∧
      Exotic x h t (horizon k h (t-h)) ∧ (k+3=3*(t-h) → Nat.Coprime h (t-h)) ∧
      Progression x y h (t-h) t ∧
      (k+3=3*(t-h) → 4≤h → 4≤t-h-h → Reflection x h (t-h) t))

theorem combine (s : Separate u) (w : Avoidance.ReturnGap.Terminal.Condition u v h t) :
    Necessary u v h t := by
  rcases w with a|⟨a,b,c,x,y,ex,ey,z,f,co⟩
  · exact .inl a
  have sx : Separate x := by rcases ex with e|e; rw [e];exact s; rw [e];exact s.swapped
  refine .inr ⟨a,b,c,x,y,ex,ey,z,f,co,⟨?_,boundary_parity z sx⟩,reflection z sx⟩
  intro room n fit
  exact ⟨forward z room fit,forced z room fit,fun ri => all_steps z room ri fit rfl⟩

theorem full_window (u v : Dict k) (hk : 3≤k)
    (pre : ∀ n<4*k, A u n=A v n) (diff : ¬∀ n, A u n=A v n) :
    ∃ h t, 0<h ∧ h≤t ∧ h+t<k ∧ coeff h (Pop u)=1 ∧ coeff h (Pop v)=1 ∧
      (∀ i, 0<i → i<h → coeff i (Pop u)=0 ∧ coeff i (Pop v)=0) ∧
      Low t (Contrast.S u-Contrast.S v) ∧
      (∀ i<t, Period u i ↔ Period v i) ∧ (Period u t ↔ ¬Period v t) ∧
      (Necessary u v h t ∨ Necessary v u h t) := by
  obtain ⟨h,t,a₁,a₂,a₃,b₁,b₂,b₃,c₁,c₂,c₃,q⟩ := all_widths u v (by omega) pre diff
  refine ⟨h,t,a₁,a₂,a₃,b₁,b₂,b₃,c₁,c₂,c₃,?_⟩
  rcases q with e|e
  · exact .inl (combine (separate hk pre diff) e)
  have rev : Shared v u := fun n hn => (pre n hn).symm
  exact .inr (combine (separate hk rev (fun he => diff fun n => (he n).symm)) e)

#print axioms reflection
#print axioms full_window
end
end Exchange.Reentry
