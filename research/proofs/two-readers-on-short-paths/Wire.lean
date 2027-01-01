import Window

namespace Readers.Wire
open Readers.Pulse Readers.Cycle Readers.Obstruction
set_option autoImplicit false

/-- A/B, 0/1, bar, semicolon/colon, at sign, dot. -/
inductive Letter where
  | digit : Bool → Letter
  | bit : Bool → Letter
  | bar
  | stop : Bool → Letter
  | atSign
  | dot
  deriving DecidableEq, Repr

abbrev Word := List Letter

def bits (v : List Bool) (tail : Word) : Word :=
  v.map Letter.bit ++ .bar :: tail

theorem bitsUnique {x y : List Bool} {s t : Word} (e : bits x s = bits y t) :
    x = y ∧ s = t := by
  induction x generalizing y with
  | nil =>
    cases y <;> simp_all [bits]
  | cons b x ih =>
    cases y with
    | nil => simp [bits] at e
    | cons a y =>
      change Letter.bit b :: bits x s = Letter.bit a :: bits y t at e
      obtain ⟨p,q⟩ := List.cons.inj e
      obtain ⟨r,u⟩ := ih q
      exact ⟨by rw [Letter.bit.inj p,r],u⟩

def block (x : Block) := bits x.reverse

theorem blockUnique {x y : Block} {s t : Word} (e : block x s = block y t) :
    x = y ∧ s = t := by
  obtain ⟨a,b⟩ := bitsUnique e
  exact ⟨by simpa using congrArg List.reverse a,b⟩

def chunk (endBit : Bool) : List Block → Word → Word
  | [], t => .stop endBit :: t
  | a :: p, t => block a (chunk endBit p t)

theorem chunkUnique {e : Bool} {x y : List Block} {s t : Word}
    (h : chunk e x s = chunk e y t) : x=y ∧ s=t := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simpa [chunk] using h
    | cons b y => cases k : b.reverse <;> simp [chunk,block,bits,k] at h
  | cons a x ih =>
    cases y with
    | nil => cases k : a.reverse <;> simp [chunk,block,bits,k] at h
    | cons b y =>
      obtain ⟨ab,q⟩ := blockUnique h
      obtain ⟨xy,st⟩ := ih q
      exact ⟨by rw [ab,xy],st⟩

abbrev Lists := ℕ → List Block

def groups : ℕ → ℕ → Lists → Word → Word
  | 0, _, _, tail => .atSign :: tail
  | n+1, a, g, tail => .digit (decide (a%2=1)) ::
      chunk false (g 0) (groups n (a/2) (fun j => g (j+1)) tail)

/-- Even the number of address groups and the block boundaries
    must be recovered from the observed symbols. -/
theorem groupsUnique {n k a b : ℕ} {g u : Lists} {s t : Word}
    (ha : a < 2^n) (hb : b < 2^k) (h : groups n a g s = groups k b u t) :
    n=k ∧ a=b ∧ (∀ j, j<n → g j=u j) ∧ s=t := by
  induction n generalizing k a b g u with
  | zero =>
    cases k with
    | zero =>
      simp [groups] at h
      simp only [pow_zero] at ha hb
      exact ⟨rfl,by omega,by intro j hj; omega,h⟩
    | succ k => simp [groups] at h
  | succ n ih =>
    cases k with
    | zero => simp [groups] at h
    | succ k =>
      rw [groups,groups] at h
      obtain ⟨p,q⟩ := List.cons.inj h
      obtain ⟨r,e⟩ := chunkUnique q
      rw [pow_succ] at ha hb
      obtain ⟨nk,ab,v,w⟩ := ih (k:=k) (a:=a/2) (b:=b/2) (by omega) (by omega) e
      have z : a%2=1 ↔ b%2=1 := by simpa using Letter.digit.inj p
      refine ⟨by omega,by omega,?_,w⟩
      intro j hj
      cases j with
      | zero => exact r
      | succ j => exact v j (by omega)

def bankAt (g : Lists) (a j : ℕ) := view (2^j) next (g j) a

def serial (d : ℕ) (c : List Block) (b : Base d) (a : ℕ) : Word :=
  let m := 2^d
  groups (d+1) a (bankAt b.bank a)
    (chunk true (view m next c a)
      (block (view m tick b.x a) (block (view m tick b.y a) [.dot])))

theorem cancel {A : Type} {f g : A → A} (inv : ∀ a, g (f a) = a)
    {k r : ℕ} {x y : A} (h : view k f x r = view k f y r) : x=y := by
  have u := congrArg (fun a => iter g a (height k r)) h
  simpa only [view,back inv] using u

theorem width {d e a b : ℕ} {c t : List Block} {v : Base d} {z : Base e}
    (ha : a < 2*2^d) (hb : b < 2*2^e) (h : serial d c v a = serial e t z b) :
    d=e ∧ a=b := by
  rw [Nat.mul_comm,← pow_succ] at ha hb
  obtain ⟨w,x,_⟩ := groupsUnique ha hb h
  exact ⟨by omega,x⟩

theorem baseUnique {d a : ℕ} {c t : List Block} {v z : Base d}
    (ha : a < 2*2^d) (h : serial d c v a = serial d t z a) :
    c=t ∧ v.x=z.x ∧ v.y=z.y ∧ ∀ j, j≤d → v.bank j=z.bank j := by
  rw [Nat.mul_comm,← pow_succ] at ha
  obtain ⟨_,_,p,q⟩ := groupsUnique ha ha h
  obtain ⟨u,r⟩ := chunkUnique q
  obtain ⟨x,w⟩ := blockUnique r
  obtain ⟨y,_⟩ := blockUnique w
  exact ⟨cancel (fun a => (Limit.inverse a).1) u,cancel Limit.left x,cancel Limit.left y,
    fun j le => cancel (fun a => (Limit.inverse a).1) (p j (by omega))⟩

theorem bitSuffix (v : List Bool) (s t : Word) :
    bits v (s ++ t) = bits v s ++ t := by simp [bits]

theorem chunkSuffix (e : Bool) (g : List Block) (s t : Word) :
    chunk e g (s ++ t) = chunk e g s ++ t := by
  induction g with
  | nil => rfl
  | cons x l ih => rw [chunk,chunk,ih,block,bitSuffix]

theorem groupSuffix (n a : ℕ) (g : Lists) (s t : Word) :
    groups n a g (s ++ t) = groups n a g s ++ t := by
  induction n generalizing a g with
  | zero => rfl
  | succ n ih => rw [groups,groups,ih,chunkSuffix]; rfl

theorem factor (d a : ℕ) (c : List Block) :
    ∃ l r : (Fin (2^d) → Bool) → Word,
      ∀ x y, serial d c (sample x y) a = l x ++ r y := by
  refine ⟨fun x => groups (d+1) a (bankAt (fun j => padding (2^j)) a)
    (chunk true (view (2^d) next c a) (block (view (2^d) tick (field x) a) [])),
    fun y => block (view (2^d) tick (field y) a) [.dot],?_⟩
  intro x y
  rw [← groupSuffix,← chunkSuffix,block,← bitSuffix,List.nil_append]
  rfl

#print axioms bitsUnique
#print axioms blockUnique
#print axioms chunkUnique
#print axioms groupsUnique
#print axioms cancel
#print axioms width
#print axioms baseUnique
#print axioms bitSuffix
#print axioms chunkSuffix
#print axioms groupSuffix
#print axioms factor
end Readers.Wire
