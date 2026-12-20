import ForcedRun
import Refined
/- Localize the phase argument in PhaseTest.lean to each direct link. -/
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1800000
open scoped Classical

open Avoidance.ReturnGap.Fringe

theorem breaks (z : Placed u v h r t) (hx : Member u x) (hy : Member u y)
    (ri : r<i) (ik : i≤k) (dir : Direct u x y i) : ¬Fills k t i x y := by
  have hp := z.pos
  have lt := z.lt
  have eq := z.eq
  have span := z.room
  have yt : Edge y y t := by rcases hy with rfl | rfl; exact z.aa; exact z.dd
  have w : ∃ w l, Member u w ∧ 0<l ∧ l<i ∧ l<t ∧ Edge x w l ∧ Edge w x (t-l) := by
    rcases hx with rfl|rfl
    · exact ⟨u.q,h,.inr rfl,hp,by omega,by omega,z.bh,by rw [show t-h=r by omega]; exact z.cr⟩
    exact ⟨u.p,r,.inl rfl,by omega,ri,by omega,z.cr,by rw [show t-r=h by omega]; exact z.bh⟩
  obtain ⟨w,l,hw,lp,li,lt',a,b⟩ := w
  intro fills
  apply dir.2.2 w hw l lp li a
  apply (literal_hit hw.len hy.len (by omega : i-l≤k)).mpr
  intro j bj
  have e := dir.2.1.read hx hy ik
  by_cases short : i+j<k+1
  · have q := a.read hx hw (by omega) (i-l+j) (by omega)
    rw [show l+(i-l+j)=i+j by omega,e j short] at q
    exact q.symm
  have q := b.read hw hx (by omega) (i+j-t) (by omega)
  rw [show t-l+(i+j-t)=i-l+j by omega] at q
  refine q.trans ?_
  by_cases small : j<t
  · exact fills j (by omega) small
  have a₁ := e (j-t) (by omega)
  have b₁ := yt.read hy hy (by omega) (j-t) (by omega)
  rw [show i+(j-t)=i+j-t by omega] at a₁
  rw [show t+(j-t)=j by omega] at b₁
  exact a₁.trans b₁.symm

theorem displacement (z : Placed u v h r t) {a b : ℕ} (ik : i≤k)
    (pa : Phase u h x a) (pb : Phase u h y b) (link : Edge x y i)
    (missing : ¬Fills k t i x y) : k+1+Nat.gcd t (i+a+t-b)<t+i := by
  by_contra! bad
  have room := z.room
  have hp := z.pos
  have eq := z.eq
  have hx : x.length=k+1 := by rcases pa with ⟨rfl,_⟩|⟨rfl,_⟩; exact u.hp; exact u.hq
  have hy : y.length=k+1 := by rcases pb with ⟨rfl,_⟩|⟨rfl,_⟩; exact u.hp; exact u.hq
  have bt : b≤t := by rcases pb with ⟨_,w⟩|⟨_,w⟩ <;> omega
  let s := i+a+t-b
  let f := fun n => stream u.p ((n+b)%t)
  have enough : t≤k+1-i+Nat.gcd t s := by
    unfold s
    omega
  have turn (j : ℕ) : f (j+s)=stream u.p ((i+j+a)%t) := by
    unfold f
    rw [show j+s+b=i+j+a+t by unfold s; omega,Nat.add_mod_right]
  have base (j : ℕ) (hj : j<k+1-i) : f (j+s)=f j := by
    rw [turn,← read_phase (j:=i+j) z pa (by omega)]
    exact (((literal_hit hx hy (by omega : i≤k)).mp link) j (by omega)).trans
      (read_phase z pb (by omega))
  apply missing
  intro j bj jt
  have w := orbit f (fun n => by unfold f; rw [Nat.mod_add_mod]) (by omega)
    base (Nat.gcd_dvd_left t s) (Nat.gcd_dvd_right t s) enough j jt
  rw [turn] at w
  rw [read_phase z pa (by omega),read_phase z pb (by omega),
    show i+j-t+a=i+j+a-t by omega,←Nat.mod_eq_sub_mod (by omega : t≤i+j+a)]
  exact w


theorem all_steps (z : Placed u v h r t) (room : t+r≤k+2)
    (ri : r<i) (ik : i≤k) (form : i=h+(r-h)*n) :
    ∃ x y a b, Phase u h x a ∧ Phase u h y b ∧ Direct u x y i ∧
      ¬Fills k t i x y ∧ k+1+Nat.gcd t (i+a+t-b)<t+i := by
  subst i
  obtain ⟨x,y,hx,hy,dir⟩ := forced z room ik
  have ph {w : Word} (e : Member u w) : ∃ a, Phase u h w a := by
    rcases e with rfl|rfl
    · exact ⟨0,.inl ⟨rfl,rfl⟩⟩
    exact ⟨h,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨a,pa⟩ := ph hx
  obtain ⟨b,pb⟩ := ph hy
  have miss := breaks z hx hy ri ik dir
  exact ⟨x,y,a,b,pa,pb,dir,miss,displacement z ik pa pb dir.2.1 miss⟩

#print axioms breaks
#print axioms all_steps
end
end Exchange.Reentry
