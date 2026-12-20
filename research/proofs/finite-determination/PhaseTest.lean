import Orbit
namespace Avoidance.ReturnGap.Fringe
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork
noncomputable section
variable {k t h i j r L p : ℕ}
set_option maxHeartbeats 2000000


def Phase (u : Dict k) (h : ℕ) (x : Word) (a : ℕ) :=
  x=u.p ∧ a=0 ∨ x=u.q ∧ a=h

def Fills (k t i : ℕ) (x y : Word) :=
  ∀ j, k+1≤i+j → j<t → stream x (i+j-t)=stream y j

def Complete (k t L : ℕ) (x y : Word) :=
  ∀ i, i≤L → coeff i (corr x y)=1 → Fills k t i x y

def Exotic (u : Dict k) (h t L : ℕ) :=
  ∃ (x y : Word) (a b i : ℕ), Phase u h x a ∧ Phase u h y b ∧
    i≤L ∧ coeff i (corr x y)=1 ∧ ¬Fills k t i x y ∧
    k+1+Nat.gcd t (i+a+t-b)<t+i

theorem periodic {x : Word} (xt : Hit (k+1) (stream x) (stream x) t)
    (tp : 0<t) (jk : j≤k) : stream x j = stream x (j%t) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases small : j<t
    · rw [Nat.mod_eq_of_lt small]
    have w := xt (j-t) (by omega)
    rw [show t+(j-t)=j by omega] at w
    exact w.trans ((ih (j-t) (by omega) (by omega)).trans
      (congrArg (stream x) (Nat.mod_eq_sub_mod (by omega : t≤j)).symm))

theorem read_phase {u v : Dict k} (z : Placed u v h r t) {x : Word} {a : ℕ}
    (p : Phase u h x a) (jk : j≤k) :
    stream x j = stream u.p ((j+a)%t) := by
  have room := z.room
  have hp := z.pos
  have eq := z.eq
  have xt := (literal_hit u.hp u.hp (by omega : t≤k)).mp z.aa
  have yt := (literal_hit u.hq u.hq (by omega : t≤k)).mp z.dd
  have hh := (literal_hit u.hp u.hq (by omega : h≤k)).mp z.bh
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact periodic xt (by omega) jk
  have md := Nat.mod_lt j (by omega : 0<t)
  rw [periodic yt (by omega) jk,←hh (j%t) (by omega),periodic xt (by omega) (by omega),
    Nat.add_comm a,Nat.mod_add_mod]

theorem fill {u v : Dict k} (z : Placed u v h r t) (lk : L≤k)
    (notex : ¬Exotic u h t L) {x y : Word} {a b : ℕ}
    (pa : Phase u h x a) (pb : Phase u h y b) : Complete k t L x y := by
  intro i il link
  by_contra missing
  have room := z.room
  have hp := z.pos
  have eq := z.eq
  have hx : x.length=k+1 := by rcases pa with ⟨rfl,_⟩|⟨rfl,_⟩; exact u.hp; exact u.hq
  have hy : y.length=k+1 := by rcases pb with ⟨rfl,_⟩|⟨rfl,_⟩; exact u.hp; exact u.hq
  have bt : b≤t := by rcases pb with ⟨_,w⟩|⟨_,w⟩ <;> omega
  let s := i+a+t-b
  let f := fun n => stream u.p ((n+b)%t)
  have enough : t≤k+1-i+Nat.gcd t s := by
    by_contra! bad
    exact notex ⟨x,y,a,b,i,pa,pb,il,link,missing,by unfold s at bad; omega⟩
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

#print axioms read_phase
#print axioms fill
end
end Avoidance.ReturnGap.Fringe
