import Rotations
namespace Avoidance.ReturnGap
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork
noncomputable section
variable {k t h i r L : ℕ} (u v : Dict k)
set_option maxHeartbeats 1800000

def sw : Dict k := ⟨u.q,u.p,u.hq,u.hp,u.ne.symm⟩

structure As (u w : Dict k) : Prop where
  s : Contrast.S w = Contrast.S u
  p : Pop w = Pop u
  d : Det w = Det u
  c : cycles w = cycles u

theorem orient (neg : coeff h (Contrast.S u) = -1) :
    ∃ w, As u w ∧ coeff h (b w)=1 := by
  have a₁ := bounds u.p u.p h
  have a₂ := bounds u.q u.q h
  have b₁ := bounds u.p u.q h
  have b₂ := bounds u.q u.p h
  simp only [Contrast.S,signedSum,map_add,map_sub] at neg
  by_cases e : coeff h (corr u.p u.q)=1
  · exact ⟨u,⟨rfl,rfl,rfl,rfl⟩,e⟩
  refine ⟨sw u,?_,show coeff h (corr u.q u.p)=1 by omega⟩
  constructor <;> simp only [sw,Pop,cycles,Det,determinant,Contrast.S,signedSum,a,b,c,d] <;> ring

theorem full (s : coeff t (Contrast.S u)=2) :
    coeff t (a u)=1 ∧ coeff t (d u)=1 := by
  have aa := bounds u.p u.p t
  have dd := bounds u.q u.q t
  have bb := bounds u.p u.q t
  have cc := bounds u.q u.p t
  simp only [Contrast.S,signedSum,map_add,map_sub] at s
  unfold a d
  omega

theorem entries (pop : coeff i (Pop u)=1) (z : coeff i (b u)=1) :
    coeff i (a u)=0 ∧ coeff i (c u)=0 ∧ coeff i (d u)=0 := by
  have x := bounds u.p u.p i
  have y := bounds u.q u.p i
  have w := bounds u.q u.q i
  simp only [Pop,map_add,a,b,c,d] at pop z ⊢
  omega

structure Placed (u v : Dict k) (h r t : ℕ) : Prop where
  pos : 0<h
  lt : h<r
  eq : t=h+r
  room : h+t<k
  aa : coeff t (a u)=1
  dd : coeff t (d u)=1
  ret : coeff t (cycles u)=2
  ph : coeff h (Pop u)=1
  bh : coeff h (b u)=1
  pr : coeff r (Pop u)=1
  cr : coeff r (c u)=1
  vb : coeff h (b v)=1
  vr : coeff r (b v)=1
  vt : coeff t (Pop v)=0
  gap : Low (3*k-1) (Det u*(Contrast.S u-Contrast.S v)-Contrast.S u*(Det u-Det v))

theorem place (hp : 0<h) (ht : h≤t) (room : h+t<k)
    (ph : coeff h (Pop u)=1)
    (early : ∀ i, 0<i → i<h → coeff i (Pop u)=0)
    (pre : Shared u v) (diff : ¬Identical u v)
    (low : Low t (Contrast.S u-Contrast.S v)) (s : coeff t (Contrast.S u)=2)
    (z : coeff t (Contrast.S v)=0) :
    ∃ u' v' : Dict k, Placed u' v' h (t-h) t := by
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
  obtain ⟨x,ux,bx⟩ := orient u neg
  obtain ⟨y,vy,by₁⟩ := orient v ((comp h hlt).symm.trans neg)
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
  refine ⟨x,y,hp,lt,by omega,room,ax,dx,?_,phx,bx,bound.1,cx,by₁,bound.2,?_,?_⟩
  · rwa [ux.c]
  · rw [vy.p,population_read v cv tk,z]; decide
  rw [ux.d,ux.s,vy.d,vy.s]
  exact gap_eq u v pre

#print axioms place
end
end Avoidance.ReturnGap
