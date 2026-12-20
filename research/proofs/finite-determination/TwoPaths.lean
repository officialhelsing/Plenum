import BoundaryReflection
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1800000
open scoped Classical

open Exchange.Traces
open Avoidance.ReturnGap.Fringe

def Matches (u v : Dict k) (f : Option Bool → Option Bool) :=
  ∀ i≤k, stream v.p i=f (stream u.p i) ∧ stream v.q i=f (stream u.q i)

structure Shape (u : Dict k) (h r t : ℕ) : Prop where
  size : k+3=3*r
  ht : t=h+r
  h4 : 4≤h
  p4 : 4≤r-h
  sep : Separate u
  yx : Edge u.q u.p r
  xt : Edge u.p u.p t
  refl : Reflection u h r t

theorem shape_of (z : Placed u v h r t) (sep : Separate u)
    (size : k+3=3*r) (h4 : 4≤h) (p4 : 4≤r-h) : Shape u h r t :=
  ⟨size,z.eq,h4,p4,sep,z.cr,z.aa,reflection z sep size h4 p4⟩

theorem twin (a : Shape u h r t) (i : ℕ) (fit : i+2<t) :
    stream u.p i=stream u.p ((i+(r-h))%t) := by
  have width := a.size
  have ht := a.ht
  have h4 := a.h4
  have p4 := a.p4
  have link := ((a.refl.1 u.q u.p (.inr rfl) (.inl rfl)).mpr ⟨rfl,rfl⟩).2.1
  have l := (literal_hit u.hq u.hp (by omega : r+(r-h)≤k)).mp link i (by omega)
  have q := (literal_hit u.hq u.hp (by omega : r≤k)).mp a.yx (i+(r-h)) (by omega)
  rw [show r+(i+(r-h))=r+(r-h)+i by omega,l] at q
  exact q.trans (periodic ((literal_hit u.hp u.hp (by omega : t≤k)).mp a.xt)
    (by omega) (by omega))

theorem follow (a : Shape u h r t) (b : Shape v h r t) (f : Option Bool → Option Bool)
    (e : stream v.p (t-2)=f (stream u.p (t-2)))
    (g : stream v.p (t-1)=f (stream u.p (t-1))) : Matches u v f := by
  have width := a.size
  have ht := a.ht
  have h4 := a.h4
  have p4 := a.p4
  let F := fun j => stream v.p j=f (stream u.p j)
  have step (j : ℕ) (jt : j<t) (w : F ((j+(r-h))%t)) : F j := by
    by_cases a₁ : j=t-2
    · rw [a₁];exact e
    by_cases a₂ : j=t-1
    · rw [a₂];exact g
    unfold F
    rw [twin a j (by omega),twin b j (by omega)]
    exact w
  have all (j : ℕ) (jk : j≤k) : stream v.p j=f (stream u.p j) := by
    rw [periodic ((literal_hit u.hp u.hp (by omega : t≤k)).mp a.xt) (by omega) jk,
      periodic ((literal_hit v.hp v.hp (by omega : t≤k)).mp b.xt) (by omega) jk]
    exact spread a.refl.2.2.1 (by omega : t-2<t) F e step _ (Nat.mod_lt j (by omega))
  intro i ik
  refine ⟨all i ik,?_⟩
  have w := all (k-i) (by omega)
  rwa [a.refl.2.2.2 _ (by omega), b.refl.2.2.2 _ (by omega),
       show k-(k-i)=i by omega] at w

theorem different (a : Shape u h r t) : stream u.p (t-2) ≠ stream u.p (t-1) := by
  intro eq
  have w := follow a a (fun _ => stream u.p (t-1)) eq rfl
  have width := a.size
  have ht := a.ht
  have h4 := a.h4
  have p4 := a.p4
  apply a.sep.1
  intro j hj
  exact (w j (by omega)).1.trans (w j (by omega)).2.symm

theorem two_bits (x y a b : Bool) (dx : some x ≠ some y) (dy : some a ≠ some b) :
    (a=x ∧ b=y) ∨ (a=(!x) ∧ b=(!y)) := by
  cases x <;> cases y <;> cases a <;> cases b <;> simp_all

theorem one_pair (a : Shape u h r t) (b : Shape v h r t) :
    Matches u v id ∨ Matches u v (Option.map Bool.not) := by
  have width := a.size
  have ht := a.ht
  have h4 := a.h4
  have p4 := a.p4
  have bits (x : Dict k) (i : ℕ) (ik : i≤k) : ∃ d, stream x.p i=some d := by
    have len := x.hp
    simp [stream,List.getElem?_eq_getElem (show i<x.p.length by omega)]
  obtain ⟨x1,e1⟩ := bits u (t-2) (by omega)
  obtain ⟨x2,e2⟩ := bits u (t-1) (by omega)
  obtain ⟨y1,f1⟩ := bits v (t-2) (by omega)
  obtain ⟨y2,f2⟩ := bits v (t-1) (by omega)
  have dx := different a
  have dy := different b
  rw [e1,e2] at dx
  rw [f1,f2] at dy
  rcases two_bits _ _ _ _ dx dy with e|e
  · left
    exact follow a b id (by simp [e1,f1,e.1]) (by simp [e2,f2,e.2])
  right
  exact follow a b (Option.map Bool.not) (by simp [e1,f1,e.1]) (by simp [e2,f2,e.2])

#print axioms shape_of
#print axioms one_pair
end
end Exchange.Reentry
