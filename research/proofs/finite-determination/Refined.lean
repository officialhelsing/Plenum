import Exceptional
import Window
/- Refine Place.lean and Window.lean, retaining the actual order of both inputs. -/
namespace Avoidance.ReturnGap.Fringe
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork
noncomputable section
variable {k t h i j r L p : ℕ}
set_option maxHeartbeats 2000000


variable (u v : Dict k)

theorem orient (neg : coeff h (Contrast.S u) = -1) :
    ∃ w, (w=u ∨ w=sw u) ∧ As u w ∧ coeff h (b w)=1 := by
  have a₁ := bounds u.p u.p h
  have a₂ := bounds u.q u.q h
  have b₁ := bounds u.p u.q h
  have b₂ := bounds u.q u.p h
  simp only [Contrast.S,signedSum,map_add,map_sub] at neg
  by_cases e : coeff h (corr u.p u.q)=1
  · exact ⟨u,Or.inl rfl,⟨rfl,rfl,rfl,rfl⟩,e⟩
  refine ⟨sw u,Or.inr rfl,?_,show coeff h (corr u.q u.p)=1 by omega⟩
  constructor <;> simp only [sw,Pop,cycles,Det,determinant,Contrast.S,signedSum,a,b,c,d] <;> ring

theorem place (hp : 0<h) (ht : h≤t) (room : h+t<k)
    (ph : coeff h (Pop u)=1)
    (early : ∀ i, 0<i → i<h → coeff i (Pop u)=0)
    (pre : Shared u v) (diff : ¬Identical u v)
    (low : Low t (Contrast.S u-Contrast.S v)) (s : coeff t (Contrast.S u)=2)
    (z : coeff t (Contrast.S v)=0) :
    ∃ u' v' : Dict k, (u'=u ∨ u'=sw u) ∧ (v'=v ∨ v'=sw v) ∧ Placed u' v' h (t-h) t := by
  have tk : t<k := by omega
  obtain ⟨cu,cv⟩ := split_clear u v (by omega) pre diff
  have jump : coeff t (Contrast.S u-Contrast.S v)=2 := by rw [map_sub,s,z];rfl
  have cy : coeff t (cycles u)=2 := by
    rcases shape u v cu cv tk pre low jump with e|e
    · omega
    exact e.2.2.1
  have hlt : h<t := by
    have w := population_read u cu tk
    by_contra! bad
    rw [show t=h by omega] at s w
    omega
  have absentV : ¬Period v t := by rw [sign_period v cv tk];omega
  have carry := (first_period u v (by omega) pre diff low (.inl jump) tk).1
  have neg : coeff h (Contrast.S u) = -1 := by
    have y := population_read u cu (by omega : h<k)
    by_contra! ne
    have has := (sign_period u cu (by omega : h<k)).mpr (by omega)
    rcases has with e|e
    · have clear := new_period v u.hp tk (fun i _ it hi => (carry i it).mp (.inl hi))
        absentV (full u s).1
      exact clear ⟨h,hp,hlt,by rw [u.hp];omega,e⟩
    · have clear := new_period v u.hq tk (fun i _ it hi => (carry i it).mp (.inr hi))
        absentV (full u s).2
      exact clear ⟨h,hp,hlt,by rw [u.hq];omega,e⟩
  have comp (i : ℕ) (e : i<t) : coeff i (Contrast.S u)=coeff i (Contrast.S v) := by
    have a₁ := low i e
    rwa [map_sub,sub_eq_zero] at a₁
  obtain ⟨x,ex,ux,bx⟩ := orient u neg
  obtain ⟨y,ey,vy,by₁⟩ := orient v ((comp h hlt).symm.trans neg)
  obtain ⟨ax,dx⟩ := full x (show coeff t (Contrast.S x)=2 by rw [ux.s,s])
  have cx : coeff (t-h) (c x)=1 :=
    reflected x.hp x.hq ax dx bx hlt (by omega) tk.le
  have phx : coeff h (Pop x)=1 := by rw [ux.p,ph]
  have few := (entries x phx bx).2.1
  have noCross : coeff (t-h) (c y)=0 := by
    rcases bit y.q y.p (t-h) with e|e
    · exact e
    have ah := ((literal_hit y.hp y.hq (by omega : h≤k)).mp by₁).chain
      ((literal_hit y.hq y.hp (by omega : t-h≤k)).mp e)
    rw [show h+(t-h)=t by omega] at ah
    have p := (literal_hit y.hp y.hp tk.le).mpr ah
    have empty := population_read v cv tk
    rw [←vy.p,z] at empty
    have m := bounds y.p y.q t
    have n := bounds y.q y.p t
    have o := bounds y.q y.q t
    simp only [Pop,a,b,c,d,map_add] at empty
    omega
  have bound : coeff (t-h) (Pop x)=1 ∧ coeff (t-h) (b y)=1 := by
    have xeq := population_read u cu (by omega : t-h<k)
    have yeq := population_read v cv (by omega : t-h<k)
    rw [← ux.p,← ux.s] at xeq
    rw [← vy.p,← vy.s] at yeq
    have eq := comp (t-h) (by omega)
    rw [← ux.s,←vy.s] at eq
    have xa := bounds x.p x.p (t-h)
    have xd := bounds x.q x.q (t-h)
    have xb := bounds x.p x.q (t-h)
    have ya := bounds y.p y.p (t-h)
    have yd := bounds y.q y.q (t-h)
    have yb := bounds y.p y.q (t-h)
    simp only [Contrast.S,signedSum,Pop,a,b,c,d,map_add,map_sub] at xeq yeq eq cx noCross ⊢
    omega
  have lt : h<t-h := by
    by_contra! bad
    rcases bad.eq_or_lt with he|he
    · rw [he] at cx
      omega
    have empty := early (t-h) (by omega) he
    rw [← ux.p] at empty
    omega
  refine ⟨x,y,ex,ey,hp,lt,by omega,room,ax,dx,?_,phx,bx,bound.1,cx,by₁,bound.2,?_,?_⟩
  · rwa [ux.c]
  · rw [vy.p,population_read v cv tk,z]; decide
  rw [ux.d,ux.s,vy.d,vy.s]
  exact gap_eq u v pre

theorem boundary (z : Placed u v h r t) (size : k+3=3*r) :
    Nat.Coprime h r ∧ ∃ (x y : Word) (a b : ℕ), Phase u h x a ∧ Phase u h y b ∧
      coeff (r+(r-h)) (corr x y)=1 ∧ ¬Fills k t (r+(r-h)) x y ∧
      Nat.Coprime t (r+(r-h)+a+t-b) := by
  have hp := z.pos
  have eq := z.eq
  have lt := z.lt
  have room := z.room
  obtain ⟨x,y,a,b,i,pa,pb,il,hit,miss,bad⟩ := exceptional u v z (by omega)
  have pos := Nat.gcd_pos_of_pos_left (i+a+t-b) (by omega : 0<t)
  have ie : i=r+(r-h) := by omega
  subst i
  have eqone : Nat.gcd t (r+(r-h)+a+t-b)=1 := by omega
  refine ⟨?_,x,y,a,b,pa,pb,hit,miss,eqone⟩
  have dh := Nat.gcd_dvd_left h r
  have dr := Nat.gcd_dvd_right h r
  have dt : Nat.gcd h r ∣ t := eq.symm ▸ dvd_add dh dr
  have da : Nat.gcd h r ∣ a := by rcases pa with ⟨_,rfl⟩|⟨_,w⟩; exact dvd_zero _; rwa [w]
  have db : Nat.gcd h r ∣ b := by rcases pb with ⟨_,rfl⟩|⟨_,w⟩; exact dvd_zero _; rwa [w]
  have ds : Nat.gcd h r ∣ r+(r-h)+a+t-b :=
    Nat.dvd_sub (dvd_add (dvd_add (dvd_add dr (Nat.dvd_sub dr dh)) da) dt) db
  have one := Nat.dvd_gcd dt ds
  rw [eqone] at one
  exact Nat.eq_one_of_dvd_one one

def Restricted (u v : Dict k) (h r t : ℕ) :=
  ∃ x y : Dict k, (x=u ∨ x=sw u) ∧ (y=v ∨ y=sw v) ∧ Placed x y h r t ∧
    (r+(r-h)≤k → Exotic x h t (r+(r-h))) ∧ (k+3=3*r → Nat.Coprime h r)

def Alternative (u v : Dict k) (h t : ℕ) : Prop :=
  (coeff t (Contrast.S u)=1 ∧ coeff t (Contrast.S v) = -1) ∨
  (coeff t (Contrast.S u)=2 ∧ coeff t (Contrast.S v)=0 ∧ Required k h t ∧ Restricted u v h (t-h) t)

theorem directed (hp : 0<h) (ht : h≤t) (room : h+t<k) (ph : coeff h (Pop u)=1)
    (early : ∀ i, 0<i → i<h → coeff i (Pop u)=0)
    (pre : Shared u v) (diff : ¬Identical u v)
    (low : Low t (Contrast.S u-Contrast.S v))
    (jump : coeff t (Contrast.S u-Contrast.S v)=2) : Alternative u v h t := by
  obtain ⟨cu,cv⟩ := split_clear u v (by omega) pre diff
  rcases shape u v cu cv (by omega) pre low jump with e|e
  · exact .inl ⟨e.1,e.2.1⟩
  obtain ⟨x,y,ex,ey,z⟩ := place u v hp ht room ph early pre diff low e.1 e.2.1
  have ne := z.lt
  exact .inr ⟨e.1,e.2.1,⟨by omega,limit x y z,residue x y z⟩,x,y,ex,ey,z,
    exceptional x y z,fun size => (boundary x y z size).1⟩

theorem refined_window (hk : 1≤k) (pre : Shared u v) (diff : ¬Identical u v) :
    ∃ h t, 0<h ∧ h≤t ∧ h+t<k ∧ coeff h (Pop u)=1 ∧ coeff h (Pop v)=1 ∧
      (∀ i, 0<i → i<h → coeff i (Pop u)=0 ∧ coeff i (Pop v)=0) ∧
      Low t (Contrast.S u-Contrast.S v) ∧
      (∀ i<t, Period u i ↔ Period v i) ∧ (Period u t ↔ ¬Period v t) ∧
      (Alternative u v h t ∨ Alternative v u h t) := by
  obtain ⟨h,t,p,ht,sm,fu,fv,early,lo,jump,_⟩ := half_step u v hk pre diff
  have a₁ := first_period u v hk pre diff lo jump (by omega)
  refine ⟨h,t,p,ht,sm,fu.2,fv.2,early,lo,a₁.1,a₁.2,?_⟩
  rcases jump with e|e
  · exact .inl (directed u v p ht sm fu.2 (fun i ip ih => (early i ip ih).1)
      pre diff lo e)
  have rev : Low t (Contrast.S v-Contrast.S u) := by
    intro j hj
    have i₁ := lo j hj
    rw [map_sub] at i₁ ⊢
    omega
  rw [map_sub] at e
  exact .inr (directed v u p ht sm fv.2 (fun i ip ih => (early i ip ih).2)
    (fun n hn => (pre n hn).symm) (fun h => diff fun n => (h n).symm)
    rev (by rw [map_sub]; omega))

#print axioms boundary
#print axioms refined_window
end
end Avoidance.ReturnGap.Fringe
