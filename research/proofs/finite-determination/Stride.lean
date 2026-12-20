import Progression
import Terminal
namespace Avoidance.ReturnGap.Border
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Exchange.Reentry
noncomputable section
variable {k t h i j r p n : ℕ} {u v : Dict k} {X Y : ℕ → Option Bool}
set_option maxHeartbeats 1100000

/-- A forward link h+i is a period of the common part. -/
theorem core (e : Hit n X Y h) (hn : h≤n) :
    Hit n X Y (h+i) ↔ Hit (n-h) Y Y i := by
  constructor
  · intro w j hj
    rw [← e (i+j) (by omega),← Nat.add_assoc,w _ (by omega)]
  intro w j hj
  rw [Nat.add_assoc,e (i+j) (by omega),w _ (by omega)]

theorem consecutive (pos : 0<p) (wide : 2*p≤n)
    (a : Hit n X X p) (b : Hit n X X (p+1)) : Hit n X X 1 := by
  have run (j : ℕ) (hj : j<p) : X j=X 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have w := a (j+1) (by omega)
      rw [show p+(j+1)=p+1+j by omega,b j (by omega)] at w
      exact w.symm.trans (ih (by omega))
  apply a.raisePeriod (N:=p+1) _ pos (by omega)
  intro j hj
  by_cases e : 1+j=p
  · rw [e,show p=p+0 from rfl,a 0 (by omega),run j (by omega)]
  rw [run (1+j) (by omega),run j (by omega)]

/-- Distinct initial two-letter prefixes exclude consecutive long periods
on the source when the first link ends far enough inside it. -/
theorem endpoints (f : Hit (k+1) X Y h) (hp : 0<h) (room : h+t<k)
    (tp : 0<t) (a : Hit (k+1) X X (t-1)) (b : Hit (k+1) X X t)
    (apart : Diagonal.Apart X Y) : False := by
  have step (j : ℕ) (hj : j≤h) : X (j+1)=X j := by
    have w := a (j+1) (by omega)
    rw [show t-1+(j+1)=t+j by omega,b _ (by omega)] at w
    exact w.symm
  have run (j : ℕ) (hj : j≤h+1) : X j=X 0 := by
    induction j with
    | zero => rfl
    | succ j ih => exact (step j (by omega)).trans (ih (by omega))
  apply apart
  intro j hj
  rw [← f j (by omega), run j (by omega),run (h+j) (by omega)]

theorem no_adjacent (z : Placed u v h r t) (s : Separate u) :
    ¬ Period u (t-1) := by
  have hp := z.pos
  have ht := z.eq
  have room := z.room
  have f := (literal_hit u.hp u.hq (by omega : h≤k)).mp z.bh
  rintro (e|e)
  · exact endpoints f hp room (by omega) ((literal_hit u.hp u.hp (by omega : t-1≤k)).mp e)
      ((literal_hit u.hp u.hp (by omega : t≤k)).mp z.aa) s.1
  apply endpoints (reverse_match f) hp room (by omega)
    (reverse_match ((literal_hit u.hq u.hq (by omega : t-1≤k)).mp e))
    (reverse_match ((literal_hit u.hq u.hq (by omega : t≤k)).mp z.dd))
  exact fun bad => s.2 (fun j hj => (bad j hj).symm)

#print axioms consecutive
#print axioms no_adjacent
end
end Avoidance.ReturnGap.Border

/- Together -/
namespace Avoidance.ReturnGap.Border
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Exchange.Reentry
noncomputable section
variable {k t h i j r p n : ℕ} {u v : Dict k} {X Y : ℕ → Option Bool}
set_option maxHeartbeats 1100000

variable {x y : Word}

def SomeLink (u : Dict k) (i : ℕ) := ∃ x y, Member u x ∧ Member u y ∧ Edge x y i
def SomeDirect (u : Dict k) (i : ℕ) := ∃ x y, Member u x ∧ Member u y ∧ Direct u x y i

theorem empty (zero : coeff i (Pop u)=0) : ¬SomeLink u i := by
  have aa := bounds u.p u.p i
  have dd := bounds u.q u.q i
  have bb := bounds u.p u.q i
  have cc := bounds u.q u.p i
  simp only [Pop,a,b,c,d,map_add] at zero
  rintro ⟨x,y,hx,hy,e⟩
  unfold Edge at e
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> omega

theorem early (z : Placed u v h r t) (ip : 0<i) (ir : i<r)
    (fit : t+i≤k+2) (e : SomeLink u i) : i=h := by
  have hp := z.pos
  have ht := z.eq
  have span := z.room
  have bal := balanced u.hp u.hq z.aa z.bh (by omega)
  by_contra ne
  exact empty (only_two u hp z.lt ht (by omega) (by omega) z.ph z.aa z.dd z.ret bal
    ip (by omega) fit ne ir.ne) e

theorem at_h (z : Placed u v h r t) (hx : Member u x) (hy : Member u y)
    (e : Edge x y h) : x=u.p ∧ y=u.q := by
  obtain ⟨aa,cc,dd⟩ := entries u z.ph z.bh
  simp only [a,c,d] at aa cc dd
  unfold Edge at e
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · omega
  · exact ⟨rfl,rfl⟩
  · omega
  · omega

theorem transfer_direct (z : Placed u v h r t) (ik : i≤k) :
    SomeDirect u i ↔ SomeDirect v i := by
  have sm := z.room
  have low : Low (k+1) (Exchange.Reentry.total u-Exchange.Reentry.total v) :=
    (cross u v le_rfl).mp (fun j hj => z.gap j (by omega))
  have eq := low i (by omega)
  rw [map_sub,sub_eq_zero] at eq
  unfold SomeDirect
  rw [← presence,← presence,eq]

/-- A failure before r forces a direct comparison on each side at the same shift. -/
theorem paired (z : Placed u v h r t) (off : k<r+(r-h))
    (low : Low t (Contrast.S u-Contrast.S v))
    (jump : coeff t (Contrast.S u-Contrast.S v)=2) :
    ∃ i, h<i ∧ i<r ∧ k+2<t+i ∧ SomeDirect u i ∧ SomeDirect v i := by
  classical
  have hp := z.pos
  have hr := z.lt
  have ht := z.eq
  have span := z.room
  have ex : ∃ i, h<i ∧ i<r ∧ SomeLink u i := by
    obtain ⟨x,y,a,b,i,hx,hy,le,e,_,gg⟩ := Terminal.earlier z off low jump
    have mx : Member u x := hx.imp And.left And.left
    have my : Member u y := hy.imp And.left And.left
    exact ⟨i,by omega,by omega,x,y,mx,my,e⟩
  let i := Nat.find ex
  obtain ⟨hi,ir,x,y,hx,hy,e⟩ := Nat.find_spec ex
  have before (j : ℕ) (pj : 0<j) (ji : j<i) (s : SomeLink u j) : j=h := by
    by_cases lt : h<j
    · exact (Nat.find_min ex ji ⟨lt,by unfold i at ji;omega,s⟩).elim
    apply early z pj (by omega) (by omega) s
  have dir : SomeDirect u i := by
    refine ⟨x,y,hx,hy,by unfold i;omega,e,?_⟩
    intro w hw j pj ji a b
    have l := before j pj ji ⟨x,w,hx,hw,a⟩
    have g := before (i-j) (by omega) (by omega) ⟨w,y,hw,hy,b⟩
    rw [l] at a
    rw [g] at b
    exact u.ne ((at_h z hw hy b).1.symm.trans (at_h z hx hw a).2)
  refine ⟨i,hi,ir,?_,dir,(transfer_direct z (by unfold i;omega)).mp dir⟩
  by_contra! fit
  have eq := early z (by omega) ir fit ⟨x,y,hx,hy,e⟩
  omega

#print axioms paired
end
end Avoidance.ReturnGap.Border

/- ReturnEdge -/
namespace Avoidance.ReturnGap.Border
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Exchange.Reentry
noncomputable section
variable {k t h i j r p n : ℕ} {u v : Dict k} {X Y : ℕ → Option Bool}
set_option maxHeartbeats 1100000

/-- The two known returns already exhaust the trace at t. Adapted from only_two. -/
theorem no_extra (z : Placed u v h r t) (ir : i<r) (ih : i≠h) :
    paths u i (t-i)=0 := by
  have hp := z.pos
  have hr := z.lt
  have ht := z.eq
  have room := z.room
  have count := z.ret
  have bal := balanced u.hp u.hq z.aa z.bh (by omega)
  have e := path_hit u hp (by omega) (by omega) (by omega) bal z.aa z.dd
  rw [show t-h=r by omega,z.ph] at e
  have f : paths u r h = 1 := by rw [←e];unfold paths;ring
  rw [count_paths] at count
  let A := Finset.antidiagonal t
  have mh : (h,r) ∈ A := Finset.mem_antidiagonal.mpr (by omega)
  have mr : (r,h) ∈ A.erase (h,r) := by
    rw [Finset.mem_erase]; exact ⟨by simp;omega,Finset.mem_antidiagonal.mpr (by omega)⟩
  have mi : (i,t-i) ∈ (A.erase (h,r)).erase (r,h) := by
    rw [Finset.mem_erase,Finset.mem_erase]
    exact ⟨fun he => ir.ne (congrArg Prod.fst he),fun he => ih (congrArg Prod.fst he),
      Finset.mem_antidiagonal.mpr (by omega)⟩
  let w := fun x : ℕ × ℕ => paths u x.1 x.2
  change ∑ x ∈ A, w x = 2 at count
  rw [← Finset.add_sum_erase _ w mh,← Finset.add_sum_erase _ w mr,
    ← Finset.add_sum_erase _ w mi] at count
  have rest : 0 ≤ ∑ x ∈ ((A.erase (h,r)).erase (r,h)).erase (i,t-i), w x :=
    Finset.sum_nonneg fun x _ => good u _ _
  have pos : 0 ≤ w (i,t-i) := good u _ _
  rw [show w (h,r) = 1 from e,show w (r,h) = 1 from f] at count
  change w (i,t-i)=0
  omega

theorem no_self_pair (z : Placed u v h r t) (ip : 0<i) (ir : i<r)
    (self : (Edge u.p u.p i ∧ Edge u.p u.p (t-i)) ∨
      (Edge u.q u.q i ∧ Edge u.q u.q (t-i))) : False := by
  have hp := z.pos
  have ht := z.eq
  have ih : i≠h := by
    rintro rfl
    obtain ⟨aa,_,dd⟩ := entries u z.ph z.bh
    simp only [Edge,a,d] at aa dd self
    rcases self with e|e <;> omega
  have a₁ := no_extra z ir ih
  simp only [paths,a,b,c,d,map_sub,coeff_one,if_neg (by omega : i≠0),
    if_neg (by omega : t-i≠0),sub_zero] at a₁
  have nn (x y : Word) (j : ℕ) := (bounds x y j).1
  have nn₁ := mul_nonneg (nn u.p u.p i) (nn u.p u.p (t-i))
  have nn₂ := mul_nonneg (nn u.q u.q i) (nn u.q u.q (t-i))
  have nn₃ := mul_nonneg (nn u.p u.q i) (nn u.q u.p (t-i))
  have nn₄ := mul_nonneg (nn u.q u.p i) (nn u.p u.q (t-i))
  simp only [Edge] at self
  rcases self with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f,one_mul] at a₁ <;> omega

theorem reverse_direct (z : Placed u v h r t) : Direct u u.q u.p r := by
  have hp := z.pos
  have hr := z.lt
  have ht := z.eq
  have span := z.room
  have a₁ : Member u u.p := .inl rfl
  have a₂ : Member u u.q := .inr rfl
  refine ⟨by omega,z.cr,?_⟩
  intro w hw j pj jr e f
  rcases hw with rfl|rfl
  · apply no_self_pair z (by omega : 0<r-j) (by omega)
    left
    exact ⟨f,join a₁ a₁ a₂ (show Edge u.p u.q h from z.bh)
      (by rw [show t-(r-j)-h=j by omega];exact e) (by omega) (by omega)⟩
  apply no_self_pair z pj jr
  right
  exact ⟨e,join a₂ a₂ a₁ f
    (by rw [show t-j-(r-j)=h by omega];exact z.bh) (by omega) (by omega)⟩

theorem clean_return (z : Placed u v h r t) : Direct v v.p v.q r := by
  have hp := z.pos
  have hr := z.lt
  have ht := z.eq
  have span := z.room
  have eu : SomeDirect u r := ⟨u.q,u.p,.inr rfl,.inl rfl,reverse_direct z⟩
  obtain ⟨x,y,hx,hy,e⟩ := (transfer_direct z (by omega)).mp eu
  have a₁ : Member v v.p := .inl rfl
  have a₂ : Member v v.q := .inr rfl
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact (empty z.vt ⟨_,_,a₁,a₂,join a₁ a₂ a₁ e.2.1
      (by rw [show t-r=h by omega];exact z.vb) (by omega) (by omega)⟩).elim
  · exact e
  · exact (empty z.vt ⟨_,_,a₂,a₂,join a₂ a₂ a₁ e.2.1
      (by rw [show t-r=h by omega];exact z.vb) (by omega) (by omega)⟩).elim
  exact (empty z.vt ⟨_,_,a₁,a₂,join a₁ a₂ a₂ (show Edge v.p v.q h from z.vb)
    (by rw [show t-h=r by omega];exact e.2.1) (by omega) (by omega)⟩).elim

theorem not_p (z : Placed u v h r t) (e : Direct v v.p v.q r) :
    ¬ Period v (r-h) := by
  have hp := z.pos
  have hr := z.lt
  rintro (f|f)
  · exact e.2.2 v.p (.inl rfl) (r-h) (by omega) (by omega) f
      (by rw [show r-(r-h)=h by omega];exact z.vb)
  exact e.2.2 v.q (.inr rfl) h hp hr z.vb f

theorem forbidden_return (z : Placed u v h r t)
    (e : Direct v v.p v.q r) (near : t+r≤k+5)
    (adj : ¬ Period v (t-1)) (off : k<r+(r-h))
    (ir : i<r) (lo : k+2<t+i) : ¬ Edge v.q v.p i := by
  have hp := z.pos
  have hr := z.lt
  have ht := z.eq
  have span := z.room
  have a₁ : Member v v.p := .inl rfl
  have a₂ : Member v v.q := .inr rfl
  intro f
  have per : Edge v.p v.p (h+i) :=
    join a₁ a₁ a₂ (show Edge v.p v.q h from z.vb)
       (by rw [Nat.add_sub_cancel_left];exact f) (by omega) (by omega)
  by_cases one : i=r-1
  · rw [show h+i=t-1 by omega] at per
    exact adj (.inl per)
  by_cases sm : h=1
  · rw [show h+i=r-h by omega] at per
    exact not_p z e (.inl per)
  exact empty z.vt ⟨_,_,a₁,a₂,join a₁ a₂ a₁ per
    (by rw [show t-(h+i)=h by omega];exact z.vb) (by omega) (by omega)⟩

#print axioms reverse_direct
#print axioms clean_return
#print axioms forbidden_return
end
end Avoidance.ReturnGap.Border

/- SeriesLinks -/
namespace Avoidance.ReturnGap.Border
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Exchange.Reentry
noncomputable section
variable {k t h i j r p n : ℕ} {u v : Dict k} {X Y : ℕ → Option Bool}
set_option maxHeartbeats 1100000

theorem beginning (z : Placed u v h r t) (ip : 0<i) (small : i≤h+2) (ir : i<r) :
    ¬Edge v.p v.p i ∧ ¬Edge v.q v.q i ∧ (Edge v.p v.q i → i=h) := by
  have hp := z.pos
  have ht := z.eq
  have room := z.room
  have free : ¬Fringe.Exotic u h t i := by
    rintro ⟨x,y,a,b,j,_,_,le,_,_,gg⟩
    have pos := Nat.gcd_pos_of_pos_left (j+a+t-b) (by omega : 0<t)
    omega
  have lo := Fringe.transfer u v z (by omega) free
  obtain ⟨aa,dd,_,bb⟩ := residual v z.pos z.lt z.vb z.vr lo i le_rfl
  simp only [map_sub,coeff_one,if_neg (by omega : i≠0),sub_zero] at aa dd
  simp only [Edge,← show a v=corr v.p v.p from rfl,← show d v=corr v.q v.q from rfl,
    ← show b v=corr v.p v.q from rfl,aa,dd,bb,map_add,Z,coeff_X_pow,if_neg ir.ne]
  split_ifs <;> omega

/-- A composite step forces a period at the spacing. This uses the actual
remaining link j, which need not equal h or exceed the second link. -/
theorem spacing {l : ℕ}
    (e : Hit (k+1) X Y h) (f : Hit (k+1) X Y (h+p))
    (ln : l+j≤k) (hl : 0<l) (hj : h≤j) (form : l+j=h+p*n)
    (per : Hit (k+1) X X l) (link : Hit (k+1) X Y j) : Hit (k+1) X X p := by
  have suffix (a : ℕ) (lo : h≤a) (hi : p+a≤k) : X (p+a)=X a := by
    have w := f (a-h) (by omega)
    have v := e (a-h) (by omega)
    rw [show h+p+(a-h)=p+a by omega] at w
    rw [show h+(a-h)=a by omega] at v
    exact w.trans v.symm
  have tail (a : ℕ) (ha : p+a<k+1) (reach : h≤l+a) : X (p+a)=X a := by
    by_cases start : h≤a
    · exact suffix a start (by omega)
    by_cases long : p+a≤j
    · have w := suffix (l+a) (by omega) (by omega)
      rw [show p+(l+a)=l+(p+a) by omega,per (p+a) (by omega),per a (by omega)] at w
      exact w
    have step (b : ℕ) (pos : 0<b) (le : p*b+a≤k) : X (p*b+a)=X (p+a) := by
      induction b with
      | zero => omega
      | succ b ih =>
        rw [Nat.mul_succ] at le ⊢
        by_cases zero : b=0
        · subst b
          rw [Nat.mul_zero,zero_add]
        have geq := Nat.mul_le_mul_left p (show 1≤b by omega)
        rw [Nat.mul_one] at geq
        have w := suffix (p*b+a) (by omega) (by omega)
        rw [show p+(p*b+a)=p*b+p+a by omega] at w
        exact w.trans (ih (by omega) (by omega))
    have pn : 0<n := by by_contra! bad;rw [show n=0 by omega,Nat.mul_zero] at form;omega
    have v := link (l+a-h) (by omega)
    have w := e (l+a-h) (by omega)
    rw [show j+(l+a-h)=p*n+a by omega,step n pn (by omega)] at v
    rw [show h+(l+a-h)=l+a by omega,per a (by omega)] at w
    exact v.trans w.symm
  have pull (b : ℕ) : ∀ a, h≤b+a → p+a<k+1 → X (p+a)=X a := by
    induction b with
    | zero =>
      intro a high ha
      exact tail a ha (by omega)
    | succ b ih =>
      intro a high ha
      by_cases reach : h≤l+a
      · exact tail a ha reach
      have space : h+p≤k := by
        have pn : 0<n := by by_contra! bad;rw [show n=0 by omega,Nat.mul_zero] at form;omega
        have w := Nat.mul_le_mul_left p pn
        rw [Nat.mul_one] at w
        omega
      have v := ih (l+a) (by omega) (by omega)
      rw [show p+(l+a)=l+(p+a) by omega,per (p+a) (by omega),per a (by omega)] at v
      exact v
  intro a ha
  exact pull h a (by omega) ha

theorem all_links (lt : h<r) (rk : r≤k) (a : Edge v.p v.q h)
    (b : Edge v.p v.q r) (room : h+(r-h)*n≤k) : Edge v.p v.q (h+(r-h)*n) := by
  have pre := (literal_hit v.hp v.hq (by omega : h≤k)).mp a
  have nxt := (literal_hit v.hp v.hq rk).mp b
  induction n with
  | zero => simpa using a
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc] at room ⊢
    have l : h+(r-h)*j ≤ k := by omega
    have old := (literal_hit v.hp v.hq l).mp (ih l)
    apply (literal_hit v.hp v.hq room).mpr
    intro i hi
    have e := pre (r-h+i) (by omega)
    rw [show h+(r-h+i)=r+i by omega,nxt i (by omega)] at e
    rw [Nat.add_assoc (h+(r-h)*j),old _ (by omega)]
    exact e.symm

/-- A progression starting at the first positive forward link has only
one possible directness value after its first member. -/
theorem law (hp : 0<h) (lt : h<r) (rk : r≤k)
    (a : Edge v.p v.q h) (b : Edge v.p v.q r)
    (first : ∀ j, 0<j → Edge v.p v.q j → h≤j) (fit : h+(r-h)*n≤k) :
    Edge v.p v.q (h+(r-h)*n) ∧
    (Direct v v.p v.q (h+(r-h)*n) ↔ n=0 ∨ ¬ Period v (r-h)) := by
  have hit := all_links lt rk a b fit
  have xy := (literal_hit v.hp v.hq (by omega : h≤k)).mp a
  have xy' := (literal_hit v.hp v.hq (by omega : h+(r-h)≤k)).mp
    (by rw [show h+(r-h)=r by omega];exact b)
  refine ⟨hit,?_,?_⟩
  · intro dir
    cases n with
    | zero => exact .inl rfl
    | succ n =>
      right
      rw [Nat.mul_succ,← Nat.add_assoc] at fit dir
      have prev := all_links lt rk a b (by omega : h+(r-h)*n≤k)
      rintro (p|p)
      · exact dir.2.2 v.p (.inl rfl) (r-h) (by omega) (by omega) p
          (by rw [Nat.add_sub_cancel];exact prev)
      exact dir.2.2 v.q (.inr rfl) (h+(r-h)*n) (by omega) (by omega) prev
        (by rw [Nat.add_sub_cancel_left];exact p)
  intro cases₁
  refine ⟨by omega,hit,?_⟩
  intro w hw i pi il e f
  rcases hw with rfl|rfl
  · have jh := first _ (by omega) f
    rcases cases₁ with eq|no
    · rw [eq,Nat.mul_zero] at jh
      omega
    apply no
    left
    apply (literal_hit v.hp v.hp (by omega : r-h≤k)).mpr
    exact spacing (n:=n) xy xy' (by omega) pi jh (by omega)
      ((literal_hit v.hp v.hp (by omega)).mp e) ((literal_hit v.hp v.hq (by omega)).mp f)
  have jh := first _ pi e
  rcases cases₁ with eq|no
  · rw [eq,Nat.mul_zero] at il
    omega
  apply no
  right
  apply (literal_hit v.hq v.hq (by omega : r-h≤k)).mpr
  apply reverse_back
  exact spacing (n:=n) (reverse_match xy) (reverse_match xy') (by omega)
    (by omega) jh (by omega) (reverse_match ((literal_hit v.hq v.hq (by omega)).mp f))
    (reverse_match ((literal_hit v.hp v.hq (by omega)).mp e))

theorem every_forward (z : Placed u v h r t) (fit : h+(r-h)*n≤k) :
    Direct v v.p v.q (h+(r-h)*n) := by
  have hp := z.pos
  have lt := z.lt
  have ht := z.eq
  have span := z.room
  have first (j : ℕ) (pj : 0<j) (e : Edge v.p v.q j) : h≤j := by
    by_contra! bad
    exact bad.ne ((beginning z pj (by omega) (by omega)).2.2 e)
  exact (law hp lt (by omega) z.vb z.vr first fit).2.mpr (.inr (not_p z (clean_return z)))

#print axioms spacing
#print axioms law
#print axioms every_forward
end
end Avoidance.ReturnGap.Border

/- LastTwo -/
namespace Avoidance.ReturnGap.Border
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Exchange.Reentry
noncomputable section
variable {k t h i j r p n : ℕ} {u v : Dict k} {X Y : ℕ → Option Bool}
set_option maxHeartbeats 1100000

theorem exclude_last_two (z : Placed u v h r t) (off : k<r+(r-h))
    (adj : ¬Period v (t-1)) (near : t+r≤k+5)
    (ir : i<r) (lo : k+2<t+i) (hit : SomeDirect v i) : False := by
  have hp := z.pos
  have hr := z.lt
  have ht := z.eq
  have room := z.room
  have dir := clean_return z
  let p := r-h
  have ph : p=r-h := rfl
  let N := k+1-h
  have nh : N=k+1-h := rfl
  have xy := (literal_hit v.hp v.hq (by omega : h≤k)).mp z.vb
  have pp : Hit N (stream v.q) (stream v.q) p := by
    apply (core xy (by omega)).mp
    rw [show h+p=r by omega]
    exact (literal_hit v.hp v.hq (by omega : r≤k)).mp z.vr
  have avoid (a : ℕ) (pos : 0<a) (small : a≤2)
      (e : Hit N (stream v.q) (stream v.q) a) : False := by
    have f : Edge v.p v.q (h+a) :=
      (literal_hit v.hp v.hq (by omega : h+a≤k)).mpr ((core xy (by omega)).mpr e)
    have w := (beginning z (by omega) (by omega) (by omega : h+a<r)).2.2 f
    omega
  have no_self (e : Period v i) : False := by
    by_cases eq : i=p
    · rw [eq] at e
      exact not_p z dir e
    have f : Hit N (stream v.q) (stream v.q) i := by
      rcases e with a|a
      · exact xy.prefix ((literal_hit v.hp v.hp (by omega : i≤k)).mp a) (by omega)
      exact ((literal_hit v.hq v.hq (by omega : i≤k)).mp a).restrict (by omega)
    apply avoid 1 (by omega) (by omega)
    by_cases left : i<p
    · apply consecutive (by omega : 0<i) (by omega) f
      rwa [show i+1=p by omega]
    apply consecutive (by omega : 0<p) (by omega) pp
    rwa [show p+1=i by omega]
  obtain ⟨x,y,hx,hy,_,e,_⟩ := hit
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact no_self (.inl e)
  · have f : Hit N (stream v.q) (stream v.q) (i-h) := by
      apply (core xy (by omega)).mp
      rw [show h+(i-h)=i by omega]
      exact (literal_hit v.hp v.hq (by omega : i≤k)).mp e
    by_cases endpt : i=r-1
    · apply avoid 1 (by omega) (by omega)
      apply consecutive (by omega : 0<i-h) (by omega) f
      rwa [show i-h+1=p by omega]
    exact avoid _ (by omega : 0<p-(i-h)) (by omega) (f.minus pp (by omega) (by omega))
  · exact forbidden_return z dir near adj off ir lo e
  exact no_self (.inr e)

theorem margin (z : Placed u v h r t) (off : k<r+(r-h))
    (s : Separate u) (same : ∀ j<t, Period u j ↔ Period v j)
    (low : Low t (Contrast.S u-Contrast.S v))
    (jump : coeff t (Contrast.S u-Contrast.S v)=2) : k+6≤t+r := by
  have hp := z.pos
  have ht := z.eq
  by_contra! near
  obtain ⟨i,_,ir,lo,_,hit⟩ := paired z off low jump
  exact exclude_last_two z off (fun a => no_adjacent z s ((same (t-1) (by omega)).mpr a))
    (by omega) ir lo hit

#print axioms margin
end
end Avoidance.ReturnGap.Border

/- BorderScope -/
namespace Avoidance.ReturnGap.Border
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Exchange.Reentry
noncomputable section
variable {k t h i j r p n : ℕ} {u v : Dict k} {X Y : ℕ → Option Bool}
set_option maxHeartbeats 1100000

open Avoidance.ReturnGap.Fringe

def Steps (u v : Dict k) (h r t : ℕ) :=
  ∀ n, h+(r-h)*n≤k →
    Direct v v.p v.q (h+(r-h)*n) ∧ SomeDirect u (h+(r-h)*n) ∧
    (r<h+(r-h)*n → ∃ x y a b, Phase u h x a ∧ Phase u h y b ∧
       Direct u x y (h+(r-h)*n) ∧ ¬Fills k t (h+(r-h)*n) x y ∧
       k+1+Nat.gcd t (h+(r-h)*n+a+t-b)<t+(h+(r-h)*n))

theorem uniform (z : Placed u v h r t) : Steps u v h r t := by
  intro n fit
  have f := every_forward z fit
  have d := (transfer_direct z fit).mpr ⟨_,_,.inl rfl,.inr rfl,f⟩
  refine ⟨f,d,?_⟩
  intro ri
  obtain ⟨x,y,hx,hy,dir⟩ := d
  have ph {w : Word} (e : Member u w) : ∃ a, Phase u h w a := by
    rcases e with rfl|rfl
    · exact ⟨0,.inl ⟨rfl,rfl⟩⟩
    exact ⟨h,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨a,pa⟩ := ph hx
  obtain ⟨b,pb⟩ := ph hy
  have miss := breaks z hx hy ri fit dir
  exact ⟨x,y,a,b,pa,pb,dir,miss,displacement z fit pa pb dir.2.1 miss⟩

def Bounds (u v : Dict k) (h r t : ℕ) :=
  Placed u v h r t ∧ Steps u v h r t ∧ Direct u u.q u.p r ∧
  ¬Period v (r-h) ∧
  (k<r+(r-h) → k+6≤t+r ∧
      ∃ i, h<i ∧ i<r ∧ k+2<t+i ∧ SomeDirect u i ∧ SomeDirect v i) ∧
  (k+3=3*r → 4≤h → 4≤r-h →
    ¬Edge u.p u.p (r+(r-h)) ∧ ¬Edge u.q u.q (r+(r-h)) ∧ t%2=1)

def Choice (u v : Dict k) (h t : ℕ) :=
  (coeff t (Contrast.S u)=1 ∧ coeff t (Contrast.S v)= -1) ∨
  (coeff t (Contrast.S u)=2 ∧ coeff t (Contrast.S v)=0 ∧ Required k h t ∧
    ∃ x y, (x=u ∨ x=sw u) ∧ (y=v ∨ y=sw v) ∧ Bounds x y h (t-h) t)

theorem perm {x : Dict k} (e : x=u ∨ x=sw u) : Period x i ↔ Period u i := by
  rcases e with rfl|rfl
  · rfl
  exact or_comm

theorem convert_case (sep : Separate u) (same : ∀ j<t, Period u j ↔ Period v j)
    (low : Low t (Contrast.S u-Contrast.S v)) (alt : Fringe.Alternative u v h t) :
    Choice u v h t := by
  rcases alt with a|⟨a,b,c,x,y,ex,ey,z,_,_⟩
  · exact .inl a
  have sx : Separate x := by
    rcases ex with e|e
    · rwa [e]
    rw [e]
    exact sep.swapped
  have sy (j : ℕ) (jt : j<t) : Period x j ↔ Period y j := by
    rw [perm ex,perm ey]
    exact same j jt
  have lo : Low t (Contrast.S x-Contrast.S y) := by rwa [Terminal.signed ex,Terminal.signed ey]
  have jump : coeff t (Contrast.S x-Contrast.S y)=2 := by
    rw [map_sub,Terminal.signed ex,Terminal.signed ey,a,b]
    decide
  refine .inr ⟨a,b,c,x,y,ex,ey,z,uniform z,reverse_direct z,not_p z (clean_return z),
    fun off => ⟨margin z off sx sy lo jump,paired z off lo jump⟩,boundary_parity z sx⟩

theorem count_window (u v : Dict k) (hk : 3≤k)
    (pre : ∀ n<4*k, A u n=A v n) (diff : ¬∀ n, A u n=A v n) :
    ∃ h t, 0<h ∧ h≤t ∧ h+t<k ∧ coeff h (Pop u)=1 ∧ coeff h (Pop v)=1 ∧
      (∀ i, 0<i → i<h → coeff i (Pop u)=0 ∧ coeff i (Pop v)=0) ∧
      Low t (Contrast.S u-Contrast.S v) ∧
      (∀ i<t, Period u i ↔ Period v i) ∧ (Period u t ↔ ¬Period v t) ∧
      (Choice u v h t ∨ Choice v u h t) := by
  obtain ⟨h,t,a,b,c,d,e,f,g,q,w,z⟩ := refined_window u v (by omega) pre diff
  refine ⟨h,t,a,b,c,d,e,f,g,q,w,?_⟩
  rcases z with z|z
  · exact .inl (convert_case (separate hk pre diff) q g z)
  have rev : Shared v u := fun n hn => (pre n hn).symm
  right
  apply convert_case (separate hk rev (fun he => diff fun n => (he n).symm))
    (fun j hj => (q j hj).symm) _ z
  intro j hj
  have same := g j hj
  rw [map_sub] at same ⊢
  omega

#print axioms uniform
#print axioms count_window
end
end Avoidance.ReturnGap.Border

open Avoidance.ReturnGap.Border
#print Avoidance.Contrast.Dict
#print Avoidance.Contrast.A
#print Avoidance.LongDelay.literal
#print Avoidance.Overlap.Safe
#print Exchange.Reentry.Direct
#print Exchange.Fork.Period
#print Steps
#print Bounds
#print Choice
#check law
#check count_window
#print axioms law
#print axioms count_window
