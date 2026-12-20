import Refined

/- Middle -/
namespace Avoidance.ReturnGap.Terminal
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork
noncomputable section
variable {k t h i r L : ℕ} {u v : Dict k}
set_option maxHeartbeats 2000000

/-- If the shoulders of the convolution miss all possible nonzero digits,
only the middle product remains. -/
theorem middle {x y : Series} (edge : k+h<2*r)
    (hx : High (k+1) x) (hy : High (k+1) y)
    (px : ∀ i, h<i → i<r → coeff i x=0)
    (py : ∀ i, h<i → i<r → coeff i y=0) :
    coeff (2*r) (x*y)=coeff r x*coeff r y := by
  rw [coeff_mul,Finset.sum_eq_single (r,r)]
  · rintro ⟨i,j⟩ m ne
    have eq : i+j=2*r := Finset.mem_antidiagonal.mp m
    have n : i≠r := fun e => ne (Prod.ext e (by change j=r;omega))
    change coeff i x * coeff j y=0
    by_cases a : k<i
    · rw [hx i a,zero_mul]
    by_cases b : k<j
    · rw [hy j b,mul_zero]
    by_cases lt : i<r
    · rw [px i (by omega) lt,zero_mul]
    rw [py j (by omega) (by omega),mul_zero]
  · intro bad
    exact (bad (Finset.mem_antidiagonal.mpr (by omega))).elim

theorem no_middle (w : Dict k) (edge : k+h<2*r)
    (sparse : ∀ i, h<i → i<r → coeff i (Pop w)=0)
    (one : coeff r (Pop w)=1) : coeff (2*r) (Det w)=0 := by
  have rem (i : ℕ) (hi : h<i) (lt : i<r) :
      coeff i (corr w.p w.p)=0 ∧ coeff i (corr w.p w.q)=0 ∧
      coeff i (corr w.q w.p)=0 ∧ coeff i (corr w.q w.q)=0 := by
    have j := sparse i hi lt
    have q₁ := bounds w.p w.p i
    have q₂ := bounds w.p w.q i
    have q₃ := bounds w.q w.p i
    have q₄ := bounds w.q w.q i
    simp only [Pop,a,b,c,d,map_add] at j
    omega
  have high (x y : Word) (hx : x.length=k+1) : High (k+1) (corr x y) := by
    intro i hi
    rw [corr_digit,if_neg (fun h => by omega)]
  unfold Det determinant
  rw [map_sub,middle edge (high _ _ w.hp) (high _ _ w.hq)
    (fun i a b => (rem i a b).1) (fun i a b => (rem i a b).2.2.2),
    middle edge (high _ _ w.hp) (high _ _ w.hq)
    (fun i a b => (rem i a b).2.1) (fun i a b => (rem i a b).2.2.1)]
  have q₁ := bounds w.p w.p r
  have q₂ := bounds w.p w.q r
  have q₃ := bounds w.q w.p r
  have q₄ := bounds w.q w.q r
  simp only [Pop,a,b,c,d,map_add] at one
  have f : coeff r (corr w.p w.p)=0 ∨ coeff r (corr w.q w.q)=0 := by omega
  have g : coeff r (corr w.p w.q)=0 ∨ coeff r (corr w.q w.p)=0 := by omega
  rw [mul_eq_zero.mpr f,mul_eq_zero.mpr g,sub_zero]

#print axioms middle
#print axioms no_middle
end
end Avoidance.ReturnGap.Terminal

/- Late -/
namespace Avoidance.ReturnGap.Terminal
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork
noncomputable section
variable {k t h i r L : ℕ} {u v : Dict k}
set_option maxHeartbeats 280000

theorem parity (hp : 0<h) (hr : h<r) (ht : t=h+r)
    (l : Low (t+r+1) (Det u*(Contrast.S u-Contrast.S v)-Contrast.S u*(Det u-Det v))) (low : Low t (Contrast.S u-Contrast.S v))
    (start : coeff t (Contrast.S u-Contrast.S v)=2)
    (simple : Low (r+1) (Contrast.S u-band h r))
    (unit : Low (r+1) (Det u-1))
    (mid : coeff (2*r) (Det u-Det v)=0) : t+r≤k := by
  by_contra! bad
  have y : Low t (Det u-Det v) := by
    apply cancel_low (a:=Contrast.S u) (by rw [start_S];decide)
    have w := low.right (Det u)
    rw [mul_comm] at w
    intro i hi
    have e := l i (by omega)
    rw [map_sub,w i hi] at e
    omega
  have ratio : Low (t+r+1)
      ((Contrast.S u-Contrast.S v)-band h r*(Det u-Det v)) := by
    have x := low.mul unit
    have c := y.mul simple
    have eq : (Contrast.S u-Contrast.S v)-band h r*(Det u-Det v) =
        (Det u*(Contrast.S u-Contrast.S v)-Contrast.S u*(Det u-Det v)) -
        (Contrast.S u-Contrast.S v)*(Det u-1)+(Det u-Det v)*(Contrast.S u-band h r) := by ring
    rw [eq]
    exact plus (l.sub x) c
  have e := ratio t (by omega)
  unfold band at e
  rw [map_sub,start,sub_mul,sub_mul,two_mul,map_sub,map_sub,map_add,
    coeff_X_pow_mul',coeff_X_pow_mul',if_pos (by omega),if_pos (by omega),
    y (t-h) (by omega),y (t-r) (by omega)] at e
  have first : coeff t (Det u-Det v)=1 := by omega
  have g := ratio (t+r) (by omega)
  unfold band at g
  rw [map_sub,(High.sub (all_high u).2.2.2 (all_high v).2.2.2) _ (by omega),
      sub_mul,sub_mul,two_mul,map_sub,map_sub,map_add,coeff_X_pow_mul',
      coeff_X_pow_mul',if_pos (by omega),if_pos (by omega),
      show t+r-h=2*r by omega,Nat.add_sub_cancel,mid,first] at g
  omega

theorem short_test (hp : 0<h) (hr : h<r) (ht : t=h+r)
    (edge : k<r+(r-h))
    (low : Low t (Contrast.S u-Contrast.S v))
    (start : coeff t (Contrast.S u-Contrast.S v)=2)
    (simple : Low (r+1) (Contrast.S u-band h r))
    (unit : Low (r+1) (Det u-1))
    (s₁ : ∀ i, h<i → i<r → coeff i (Pop u)=0)
    (s₂ : ∀ i, h<i → i<r → coeff i (Pop v)=0)
    (p₁ : coeff r (Pop u)=1) (p₂ : coeff r (Pop v)=1) :
    ∃ j ≤ k+1+t+r, A u j≠A v j := by
  by_contra! pre
  have le : k+h<2*r := by omega
  have mid : coeff (2*r) (Det u-Det v)=0 := by
    rw [map_sub,no_middle u le s₁ p₁,no_middle v le s₂ p₂,sub_self]
  have w := (read_cross u v (t+r+1)).mp (fun n hn => pre n (by omega))
  have g : Low (t+r+1) (Det u*(Contrast.S u-Contrast.S v)-Contrast.S u*(Det u-Det v)) := by
    intro j hj
    have g := w j hj
    have eq : Contrast.R u v = -4*(Det u*(Contrast.S u-Contrast.S v)-Contrast.S u*(Det u-Det v)) := by
      unfold Contrast.R;ring
    rw [eq,neg_mul,show (4:Series) = 2+2 by norm_num,add_mul,two_mul,map_neg,map_add,map_add] at g
    omega
  have a := parity hp hr ht g low start simple unit mid
  omega

#print axioms parity
#print axioms short_test
end
end Avoidance.ReturnGap.Terminal

/- Before -/
namespace Avoidance.ReturnGap.Terminal
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork
noncomputable section
variable {k t h i r L : ℕ} {u v : Dict k}
set_option maxHeartbeats 2000000

theorem before (z : Placed u v h r t) (off : k<r+(r-h))
    (low : Low t (Contrast.S u-Contrast.S v))
    (start : coeff t (Contrast.S u-Contrast.S v)=2) : Fringe.Exotic u h t r := by
  by_contra empty
  have hp := z.pos
  have hr := z.lt
  have ht := z.eq
  have hk := z.room
  have edge : k+h<2*r := by omega
  have rk : r≤k := by omega
  have bal := balanced u.hp u.hq z.aa z.bh (by omega)
  have su (i : ℕ) (hi : h<i) (lt : i<r) : coeff i (Pop u)=0 :=
    Fringe.only_two u hp hr ht (by omega) (by omega) z.ph z.aa z.dd z.ret bal
      (by omega) (by omega) (by omega : i≤r) (by omega) (by omega)
      (fun a b => Fringe.fill z rk empty a b)
  have tr := Fringe.transfer u v z rk empty
  have values := residual v hp hr z.vb z.vr tr
  have vv (i : ℕ) (hi : i≤r) :
      coeff i (Contrast.S v)=coeff i (band h r) ∧
      coeff i (Pop v)=coeff i (2+Z^h+Z^r) := by
    obtain ⟨w,x,y,e⟩ := values i hi
    simp only [map_sub,sub_eq_zero] at w x
    change coeff i (a v+d v-b v-c v)=_ ∧ _
    unfold Pop band
    rw [show (2:Series)=1+1 by norm_num]
    simp only [map_add,map_sub,w,x,y,e]
    constructor <;> ring
  have sv (i : ℕ) (hi : h<i) (lt : i<r) : coeff i (Pop v)=0 := by
    rw [(vv i lt.le).2,show (2:Series)=1+1 by norm_num,map_add,map_add,map_add,
      coeff_one,coeff_X_pow,coeff_X_pow,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    ring
  have vr : coeff r (Pop v)=1 := by
    rw [(vv r le_rfl).2,show (2:Series)=1+1 by norm_num,map_add,map_add,map_add,
      coeff_one,coeff_X_pow,coeff_X_pow,if_neg (by omega),if_neg (by omega),if_pos rfl]
    ring
  have simple : Low (r+1) (Contrast.S u-band h r) := by
    intro j hj
    have g := low j (by omega)
    rw [map_sub,sub_eq_zero] at g
    rw [map_sub,g,(vv j (by omega)).1,sub_self]
  have unit : Low (r+1) (Det u-1) := by
    apply cancel_low (a:=band h r)
    · simp [band,Z,map_ofNat,show h≠0 by omega,show r≠0 by omega]
    convert plus (Fringe.reduce u v z rk empty) simple using 1
    ring
  have mid : coeff (2*r) (Det u-Det v)=0 := by
    rw [map_sub,no_middle u edge su z.pr,no_middle v edge sv vr,sub_self]
  have gap : Low (t+r+1)
      (Det u*(Contrast.S u-Contrast.S v)-Contrast.S u*(Det u-Det v)) :=
    fun i hi => z.gap i (by omega)
  have late := parity hp hr ht gap low start simple unit mid
  omega

#print axioms before
end
end Avoidance.ReturnGap.Terminal

/- Earlier -/
namespace Avoidance.ReturnGap.Terminal
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork
noncomputable section
variable {k t h i r L : ℕ} {u v : Dict k}
set_option maxHeartbeats 2000000

theorem return_fills (z : Placed u v h r t) :
    Fringe.Fills k t r u.q u.p := by
  intro j miss jt
  have room := z.room
  have eq := z.eq
  have a := (literal_hit u.hp u.hq (by omega : h≤k)).mp z.bh (r+j-t) (by omega)
  rw [show h+(r+j-t)=j by omega] at a
  exact a.symm

theorem earlier (z : Placed u v h r t) (off : k<r+(r-h))
    (low : Low t (Contrast.S u-Contrast.S v))
    (start : coeff t (Contrast.S u-Contrast.S v)=2) :
    Fringe.Exotic u h t (r-1) := by
  obtain ⟨x,y,a,b,i,pa,pb,le,hit,miss,bad⟩ := before z off low start
  have g : i<r := by
    by_contra! ge
    have e : i=r := by omega
    subst i
    have pr := z.pr
    have cr := z.cr
    have aa := bounds u.p u.p r
    have dd := bounds u.q u.q r
    have bb := bounds u.p u.q r
    simp only [Pop,Contrast.a,Contrast.b,Contrast.c,Contrast.d,map_add] at pr cr
    rcases pa with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rcases pb with ⟨rfl,_⟩|⟨rfl,_⟩
    · omega
    · omega
    · exact miss (return_fills z)
    · omega
  exact ⟨x,y,a,b,i,pa,pb,by omega,hit,miss,bad⟩

def horizon (k h r : ℕ) : ℕ := if r+(r-h)≤k then r+(r-h) else r-1

theorem combined (z : Placed u v h r t)
    (low : Low t (Contrast.S u-Contrast.S v))
    (start : coeff t (Contrast.S u-Contrast.S v)=2) :
    Fringe.Exotic u h t (horizon k h r) := by
  unfold horizon
  split
  · exact Fringe.exceptional _ _ z (by omega)
  · exact earlier z (by omega) low start

#print axioms earlier
#print axioms combined
end
end Avoidance.ReturnGap.Terminal

/- AllWidths -/
namespace Avoidance.ReturnGap.Terminal
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork
noncomputable section
variable {k t h i r L : ℕ} {u v : Dict k}
set_option maxHeartbeats 2000000

theorem signed {x : Dict k} (h : x=u ∨ x=sw u) : Contrast.S x=Contrast.S u := by
  rcases h with rfl|rfl
  · rfl
  simp only [sw,Contrast.S,signedSum]
  ring

def Condition (u v : Dict k) (h t : ℕ) : Prop :=
  (coeff t (Contrast.S u)=1 ∧ coeff t (Contrast.S v) = -1) ∨
  (coeff t (Contrast.S u)=2 ∧ coeff t (Contrast.S v)=0 ∧ Required k h t ∧
    ∃ x y : Dict k, (x=u ∨ x=sw u) ∧ (y=v ∨ y=sw v) ∧ Placed x y h (t-h) t ∧
      Fringe.Exotic x h t (horizon k h (t-h)) ∧ (k+3=3*(t-h) → Nat.Coprime h (t-h)))

theorem sharpen (low : Low t (Contrast.S u-Contrast.S v))
    (w : Fringe.Alternative u v h t) : Condition u v h t := by
  rcases w with s|⟨su,sv,rq,x,y,hx,hy,z,_,cop⟩
  · exact Or.inl s
  refine Or.inr ⟨su,sv,rq,x,y,hx,hy,z,combined z ?_ ?_,cop⟩
  · rwa [signed hx,signed hy]
  rw [signed hx,signed hy,map_sub,su,sv]
  decide

/-- At every width, the two-period branch requires a link that fails to wrap. -/
theorem all_widths (u v : Dict k) (hk : 1≤k) (pre : Shared u v) (diff : ¬Identical u v) :
    ∃ h t, 0<h ∧ h≤t ∧ h+t<k ∧ coeff h (Pop u)=1 ∧ coeff h (Pop v)=1 ∧
      (∀ i, 0<i → i<h → coeff i (Pop u)=0 ∧ coeff i (Pop v)=0) ∧
      Low t (Contrast.S u-Contrast.S v) ∧
      (∀ i<t, Period u i ↔ Period v i) ∧ (Period u t ↔ ¬Period v t) ∧
      (Condition u v h t ∨ Condition v u h t) := by
  obtain ⟨h,t,p,ht,room,a,b,c,lo,g,q,w⟩ := Fringe.refined_window u v hk pre diff
  refine ⟨h,t,p,ht,room,a,b,c,lo,g,q,?_⟩
  rcases w with w|w
  · exact .inl (sharpen lo w)
  right
  apply sharpen _ w
  intro j hj
  have same := lo j hj
  rw [map_sub] at same ⊢
  omega

#print axioms sharpen
#print axioms all_widths
end
end Avoidance.ReturnGap.Terminal

/- InspectTerminal -/
open Avoidance.ReturnGap.Terminal
#print Avoidance.Contrast.Dict
#print Avoidance.Contrast.A
#print Avoidance.LongDelay.literal
#print Avoidance.Overlap.Safe
#print Exchange.Fork.Shared
#print Exchange.Fork.Identical
#print Avoidance.ReturnGap.Fringe.Fills
#print Avoidance.ReturnGap.Fringe.Exotic
#print Avoidance.ReturnGap.Placed
#print horizon
#print Condition
#check short_test
#check earlier
#check all_widths
#print axioms short_test
#print axioms earlier
#print axioms all_widths
