import Obstruction

namespace Readers.Tableau
open Readers.Pulse Readers.Cycle Readers.Fold
set_option autoImplicit false

/-- Rows have finite but unbounded width. Neither determinism nor
    regularity is needed for the correspondence in this file. -/
structure System where
  start : List Bool → Prop
  step : List Bool → List Bool → Prop

def Runs (S : System) (n : ℕ) : Prop :=
  ∃ a : ℕ → List Bool, S.start (a 0) ∧
    (∀ t ≤ n, (a t).length = (a 0).length) ∧
    ∀ t < n, S.step (a t) (a (t+1))

theorem cutRun {S : System} {k n : ℕ} (u : Runs S n) (h : k ≤ n) : Runs S k := by
  obtain ⟨a,b,c,d⟩ := u
  exact ⟨a,b,fun t e => c t (by omega),fun t e => d t (by omega)⟩

def columns (m : ℕ) (a : ℕ → List Bool) : List Block :=
  List.ofFn fun j : Fin (a 0).length =>
    code (m+1) (fun h => (a (m-h))[j.val]?.getD false)

theorem project {a : ℕ → List Bool} {m t : ℕ} (p : t ≤ m)
    (len : (a t).length = (a 0).length) :
    bright (m-t) (columns m a) = a t := by
  apply List.ext_getElem
  · simp [bright,columns,len]
  · intro j _ hj
    simp only [bright,columns,List.getElem_map,List.getElem_ofFn]
    rw [prescribed _ _ _ (by omega), Nat.sub_sub_self p, List.getElem?_eq_getElem hj]
    rfl

theorem observed (c : List Block) (h k : ℕ) :
    bright k (iter next c h) = bright (k+h) c := by
  induction h generalizing k c with
  | zero => rfl
  | succ i ih =>
    rw [← Cycle.shift,ih,tomorrow,Nat.add_assoc]

def test (S : System) (m : ℕ) (c : List Block) (h : ℕ) : Prop :=
  if h = m then S.start (bright h c)
  else S.step (bright (h+1) c) (bright h c)

/-- One row from the present lamps and one from the lamps after
    a forward difference. No numeric height is read by the test. -/
theorem localTest (S : System) {m i : ℕ} (p : i < 2*m) (c : List Block) :
    let z := view m next c (addr m i)
    test S m c (left i) ↔
      if i+1 = 2*m then S.start (bright 0 z)
      else S.step (bright 0 (next z)) (bright 0 z) := by
  dsimp only [view,test]
  rw [Reflect.display (by omega) p,tomorrow,observed,observed,Nat.zero_add,Nat.add_comm 1]
  split_ifs <;> first | exact Iff.rfl | (unfold left at *; omega)

/-- Every suffix of consecutive successful tests is a genuine run
    from the prescribed initial row. The order of heights is reversed. -/
theorem extract {S : System} {m i : ℕ} {c : List Block} (p : i < 2*m)
    (ok : ∀ j, i ≤ j → j < 2*m → test S m c (left j)) :
    Runs S (m-left i) := by
  refine ⟨fun t => bright (m-t) c,?_,?_,?_⟩
  · have s := ok (2*m-1) (by omega) (by omega)
    rw [show left (2*m-1) = m by unfold left; omega,test,if_pos rfl] at s
    exact s
  · intro t _
    simp [bright]
  · intro t lt
    have a : left i ≤ m-(t+1) := by omega
    have q := ok (2*(m-(t+1))) (by unfold left at a; omega) (by omega)
    rw [show left (2*(m-(t+1))) = m-(t+1) by unfold left; omega,test,if_neg (by omega),
        show m-(t+1)+1 = m-t by omega] at q
    exact q

theorem implant {S : System} {n m : ℕ} (u : Runs S n) (h : n ≤ m) :
    ∃ c : List Block, ∀ k, m-n ≤ k → k ≤ m → test S m c k := by
  obtain ⟨a,s,l,b⟩ := u
  refine ⟨columns m a,?_⟩
  have lampAt (k : ℕ) (lo : m-n ≤ k) (hi : k ≤ m) :
      bright k (columns m a) = a (m-k) := by
    have e := project (m:=m) (t:=m-k) (by omega) (l _ (by omega))
    rwa [Nat.sub_sub_self hi] at e
  intro k lo hi
  rw [test,lampAt k lo hi]
  split
  · subst k
    rwa [Nat.sub_self]
  · rw [lampAt (k+1) (by omega) (by omega)]
    have z := b (m-(k+1)) (by omega)
    rwa [show m-(k+1)+1 = m-k by omega] at z

def live {d : ℕ} (S : System) (c : List Block) (b : Obstruction.Base d) (i : ℕ) :=
  Obstruction.legal b i ∧ test S (2^d) c (left i)

def Yes {d : ℕ} (S : System) (c : List Block) (b : Obstruction.Base d) :=
  reaches (2*2^d) (live S c b)

theorem sound {S : System} {d i : ℕ} {c : List Block} {b : Obstruction.Base d}
    (p : i < 2*2^d) (ok : Yes S c b i) : Runs S (2^d-left i) :=
  extract (c:=c) p fun j a t => (ok j a t).2

theorem realize {S : System} {n d : ℕ} (u : Runs S n) (h : n < 2^d) :
    ∃ (c : List Block) (b : Obstruction.Base d) (i : ℕ),
      i < 2*2^d ∧ Yes S c b i ∧ i+1+2*n = 2*2^d := by
  obtain ⟨c,v⟩ := implant u h.le
  let x : Fin (2^d) → Bool := fun _ => false
  refine ⟨c,Obstruction.sample x x,2*(2^d-n)-1,by omega,?_,by omega⟩
  intro j lo hi
  exact ⟨(Obstruction.passes x x hi).mpr rfl,v _ (by unfold left; omega) (by unfold left; omega)⟩

def Bounded (S : System) (H : ℕ) := ∀ n, Runs S n → n ≤ H

def Radius (S : System) (R : ℕ) := ∀ (d : ℕ) (c : List Block) (b : Obstruction.Base d) (i : ℕ),
  i < 2*2^d → Yes S c b i → 2*2^d ≤ i+1+R

/-- Sharp at every integer threshold, including zero and odd radii. -/
theorem exactRadius (S : System) (R : ℕ) : Radius S R ↔ Bounded S (R/2) := by
  constructor
  · intro h n u
    obtain ⟨c,b,i,p,y,eq⟩ := realize u (Nat.lt_two_pow_self (n:=n))
    have t := h _ c b i p y
    omega
  · intro h d c b i p y
    have t := h _ (sound p y)
    unfold left at t
    omega

#print axioms cutRun
#print axioms project
#print axioms observed
#print axioms localTest
#print axioms extract
#print axioms implant
#print axioms sound
#print axioms realize
#print axioms exactRadius
end Readers.Tableau
