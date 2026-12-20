import Third
namespace Avoidance.ReturnGap
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork
noncomputable section
variable {k t h i r L : ℕ} (u v : Dict k)
set_option maxHeartbeats 1800000

theorem repeated (z : Placed u v h r t) (j : ℕ) (room : h+(r-h)*j≤k) :
    coeff (h+(r-h)*j) (b v)=1 := by
  have x := z.lt
  have hp := z.pos
  have pre := (literal_hit v.hp v.hq (by have := z.room; omega : h≤k)).mp z.vb
  have nxt := (literal_hit v.hp v.hq (by have := z.room;have := z.eq;omega : r≤k)).mp z.vr
  induction j with
  | zero => simpa using z.vb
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

theorem residue (z : Placed u v h r t) : ¬ (r-h) ∣ h := by
  intro dv
  have h₁ := z.lt
  have q := z.room
  have f := z.eq
  have divr : (r-h) ∣ r := by
    simpa [show r-h+h=r by omega] using dvd_add (dvd_refl (r-h)) dv
  obtain ⟨j,e⟩ := divr
  have reach : h+(r-h)*j=t := by omega
  have b₁ := repeated u v z j (by omega)
  rw [reach] at b₁
  have p := z.vt
  have va := bounds v.p v.p t
  have vc := bounds v.q v.p t
  have vd := bounds v.q v.q t
  simp only [Pop,a,b,c,d,map_add] at p b₁
  omega

def Required (k h t : ℕ) : Prop :=
  2*h<t ∧ k+2<3*(t-h) ∧ ¬ (t-h-h) ∣ h

def Alternative (u v : Dict k) (h t : ℕ) : Prop :=
  (coeff t (Contrast.S u)=1 ∧ coeff t (Contrast.S v) = -1) ∨
  (coeff t (Contrast.S u)=2 ∧ coeff t (Contrast.S v)=0 ∧ Required k h t)

theorem directed (hp : 0<h) (ht : h≤t) (room : h+t<k) (ph : coeff h (Pop u)=1)
    (early : ∀ i, 0<i → i<h → coeff i (Pop u)=0)
    (pre : Shared u v) (diff : ¬Identical u v)
    (low : Low t (Contrast.S u-Contrast.S v))
    (jump : coeff t (Contrast.S u-Contrast.S v)=2) : Alternative u v h t := by
  obtain ⟨cu,cv⟩ := split_clear u v (by omega) pre diff
  rcases shape u v cu cv (by omega) pre low jump with e|e
  · exact .inl ⟨e.1,e.2.1⟩
  obtain ⟨x,y,z⟩ := place u v hp ht room ph early pre diff low e.1 e.2.1
  have ne := z.lt
  exact .inr ⟨e.1,e.2.1,by omega,limit x y z,residue x y z⟩

theorem period_window (hk : 1≤k) (pre : Shared u v) (diff : ¬Identical u v) :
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

#print axioms residue
#print axioms period_window
end
end Avoidance.ReturnGap
