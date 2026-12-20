import TwoPaths
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l p L J : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1900000
open scoped Classical
open Exchange.Traces Avoidance.ReturnGap.Fringe

structure Rim (u v : Dict k) (h r t p L J : ℕ) : Prop where
  z : Placed u v h r t
  width : k+3=3*r
  h4 : 4≤h
  p4 : 4≤p
  rp : r=h+p
  lp : L=r+p
  jp : J=L+p
  sep : Separate u

variable (f : Rim u v h r t p L J)
include f
theorem Rim.frame : Shape u h r t :=
  shape_of f.z f.sep f.width f.h4 (by have := f.p4;have := f.rp; omega)

theorem Rim.stepX (j : ℕ) (fit : j+2<t) : stream u.p j=stream u.p (p+j) := by
  have size := f.width
  have ht := f.z.eq
  have hr := f.rp
  have h4 := f.h4
  have p4 := f.p4
  have lp := f.lp
  have jp := f.jp
  have e := twin f.frame j fit
  rw [show r-h=p by omega,Nat.add_comm j] at e
  exact e.trans (periodic ((literal_hit u.hp u.hp (by omega : t≤k)).mp f.z.aa)
    (by omega) (by omega : p+j≤k)).symm

theorem Rim.breakX : stream u.p (t-1) ≠ stream u.p (p+(t-1)) := by
  have size := f.width
  have ht := f.z.eq
  have hr := f.rp
  have h4 := f.h4
  have p4 := f.p4
  have lp := f.lp
  have jp := f.jp
  have rev := f.frame.refl.2.2.2 (t-2) (by omega)
  rw [show k-(t-2)=r+(p-1) by omega,
    ((literal_hit u.hq u.hp (by omega : r≤k)).mp f.z.cr) _ (by omega)] at rev
  rw [show p+(t-1)=t+(p-1) by omega,
     ((literal_hit u.hp u.hp (by omega : t≤k)).mp f.z.aa) _ (by omega),←rev]
  exact Ne.symm (different f.frame)

theorem Rim.noX (hy : Member u y) (ri : r<i) (it : i<t) :
    ¬ Edge u.p y i := by
  have size := f.width
  have ht := f.z.eq
  have hr := f.rp
  have h4 := f.h4
  have p4 := f.p4
  have lp := f.lp
  have jp := f.jp
  intro hit
  apply f.breakX
  let q := t-1-i
  have eq : t-1=i+q := by unfold q; omega
  have e := hit.read (.inl rfl : Member u u.p) hy (by omega)
  rw [eq,show p+(i+q)=i+(p+q) by omega,e _ (by omega),e _ (by omega)]
  rcases hy with rfl|rfl
  · exact f.stepX q (by omega)
  have a := (literal_hit u.hp u.hq (by omega : h≤k)).mp f.z.bh
  rw [←a q (by omega),←a (p+q) (by omega),show h+(p+q)=p+(h+q) by omega]
  exact f.stepX _ (by omega)

theorem Rim.reverse (ri : r<i) (it : i<t) (hx : Member u x) (hy : Member u y)
    (hit : Edge x y i) : Edge u.q u.p i := by
  have size := f.width
  have ht := f.z.eq
  have hr := f.rp
  have h4 := f.h4
  have p4 := f.p4
  have lp := f.lp
  have jp := f.jp
  rcases hx with rfl|rfl
  · exact (f.noX hy ri it hit).elim
  rcases hy with rfl|rfl
  · exact hit
  apply (f.noX (.inl rfl) ri it).elim
  apply (literal_hit u.hp u.hp (by omega : i≤k)).mpr
  intro j fit
  have e := (literal_hit u.hq u.hq (by omega : i≤k)).mp hit
  rw [f.frame.refl.2.2.2 _ (by omega),f.frame.refl.2.2.2 j (by omega),
    show k-j=i+(k-(i+j)) by omega,e _ (by omega)]

theorem Rim.noJ : ¬Edge u.p u.q J := by
  have size := f.width
  have ht := f.z.eq
  have hr := f.rp
  have h4 := f.h4
  have p4 := f.p4
  have lp := f.lp
  have jp := f.jp
  intro hit
  have w := (literal_hit u.hp u.hq (by omega : J≤k)).mp hit (h-1) (by omega)
  rw [show J+(h-1)=t+(p+(p-1)) by omega,
    ((literal_hit u.hp u.hp (by omega : t≤k)).mp f.z.aa) _ (by omega),
    ←f.stepX (p-1) (by omega),←((literal_hit u.hp u.hq (by omega : h≤k)).mp f.z.bh) (h-1) (by omega),
    f.stepX (h+(h-1)) (by omega),show p+(h+(h-1))=t-1 by omega] at w
  apply f.breakX
  rw [show p+(t-1)=t+(p-1) by omega,
    ((literal_hit u.hp u.hp (by omega : t≤k)).mp f.z.aa) _ (by omega),w]

#print axioms Rim.reverse
#print axioms Rim.noJ

end
end Exchange.Reentry

