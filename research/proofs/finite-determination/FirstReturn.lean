import Overflow

namespace Exchange.Reentry.Return
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast PowerSeries
noncomputable section
variable {k n h i j : ℕ} {u v : Dict k} {x y z : Word}
set_option maxHeartbeats 1600000

def Forward (v : Dict k) (h : ℕ) : Prop :=
  ∀ a b, Member v a → Member v b → Edge a b h → a=v.p ∧ b=v.q

def Needed (v : Dict k) (h n : ℕ) : Prop :=
  (∃ i, h<i ∧ 2*i≤n ∧ Live v i) ∨
  Live v (n-h) ∨ Direct v v.q v.p (n-2*h)

theorem power (hx : Member u x) (e : Edge x x h) (d : h ∣ i) (ik : i≤k) :
    Edge x x i := by
  obtain ⟨r,rfl⟩ := d
  induction r with
  | zero => rw [Nat.mul_zero];exact (zero hx hx).mpr rfl
  | succ r ih =>
    rw [Nat.mul_succ] at ik ⊢
    exact join hx hx hx (ih (by omega)) (by simpa using e) (by omega) ik

theorem restrict (q : Quiet v h) (f : Forward v h) (no : ¬Needed v h n)
    (hx : Member v x) (hy : Member v y) (a : Direct v x y i) :
    n<2*i ∨ (i=h ∧ x=v.p ∧ y=v.q) := by
  by_cases big : n<2*i
  · exact .inl big
  by_cases gt : h<i
  · exact False.elim (no (.inl ⟨i,gt,by omega,x,y,hx,hy,a⟩))
  have pos := a.1
  have lo : ¬i<h := fun lt => q x y hx hy i pos lt a.2.1
  have eq : i=h := by omega
  exact .inr ⟨eq,f x y hx hy (eq ▸ a.2.1)⟩

theorem adjacent (q : Quiet v h) (f : Forward v h) (no : ¬Needed v h n)
    (hx : Member v x) (hy : Member v y) (hz : Member v z)
    (a : Direct v x y i) (b : Direct v y z j) :
    n<2*i ∨ n<2*j := by
  rcases restrict q f no hx hy a with e|⟨_,_,ty⟩
  · exact .inl e
  rcases restrict q f no hy hz b with e|⟨_,sy,_⟩
  · exact .inr e
  exact False.elim (v.ne (sy.symm.trans ty))

theorem cut_forces (q : Quiet v h) (f : Forward v h) (kn : k<n)
    (hx : Member v x) (hy : Member v y) (cut : Cut v x y n z i) :
    Needed v h n := by
  by_contra no
  obtain ⟨hz,_,a,t⟩ := cut
  have ik : i≤k := by
    have e := a.2.1
    rw [Edge,corr_digit,hx.len] at e
    split at e
    · omega
    contradiction
  obtain ⟨j,w,hw,jn,b,c⟩ := factorization hz hy (by
    rw [Edge,corr_digit,hz.len] at t
    split at t
    · omega
    contradiction) (by omega) t
  have ab := adjacent q f no hx hz hw a b
  have ai := restrict q f no hx hz a
  have bj := restrict q f no hz hw b
  by_cases eq : j=n-i
  · have e : i=n-h ∨ j=n-h := by omega
    apply no
    right;left
    rcases e with e|e
    · rw [←e];exact ⟨x,z,hx,hz,a⟩
    · rw [←e];exact ⟨z,w,hz,hw,b⟩
  have rest : n-i≤k := by
    rw [Edge,corr_digit,hz.len] at t
    split at t
    · omega
    contradiction
  obtain ⟨l,r,hr,ln,d,g⟩ := factorization hw hy (by omega) (by omega) c
  have bd := adjacent q f no hz hw hr b d
  have fin : l=n-i-j := by
    by_contra bad
    obtain ⟨s,p,hp,sn,m,_⟩ := factorization hr hy (by omega) (by omega) g
    have := adjacent q f no hw hr hp d m
    omega
  have dl := restrict q f no hw hr d
  rcases ai with big|⟨e,_,tz⟩
  · omega
  rcases dl with big|⟨el,sw,_⟩
  · omega
  apply no
  right;right
  rw [←tz,←sw,show n-2*h=j by omega]
  exact b

theorem first_return (pos : 0<h) (kn : k<n) (nh : n<k+1+h) (long : h<n)
    (mult : h ∣ n) (qu : Quiet u h) (qv : Quiet v h) (hx : Member u x)
    (loop : Edge x x h) (f : Forward v h)
    (pre : ∀ i<2*(k+1)+h, A u i=A v i) : Needed v h n := by
  have d : Direct u x x h := by
    refine ⟨pos,loop,?_⟩
    intro w hw i p l a _
    exact qu _ _ hx hw _ p l a
  have c : Cut u x x n x h :=
    ⟨hx,by omega,d,power hx loop (Nat.dvd_sub mult (dvd_refl h)) (by omega)⟩
  have p := (debt_read u kn).mpr ⟨x,x,h,x,hx,hx,c⟩
  have e := (read_beyond qu qv (le_refl (k+1+h))).mp
    (fun i lt => pre i (by omega)) n nh
  rw [statistic,statistic,map_sub,map_sub,total_end u kn,total_end v kn] at e
  obtain ⟨a,b,j,z,ha,hb,cut⟩ := (debt_read v kn).mp (by omega)
  exact cut_forces qv f kn ha hb cut

#print axioms cut_forces
#print axioms first_return
end
end Exchange.Reentry.Return
