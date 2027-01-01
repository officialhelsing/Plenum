import Reflect

namespace Readers.Obstruction
open Readers.Pulse Readers.Fold Readers.Cycle
set_option autoImplicit false

/-- At address zero the two lamps start dark. Display arbitrary
    prescribed comparison observations at phases 1 through m. -/
def request {m : ℕ} (x : Fin m → Bool) : Signal
  | 0 => false
  | t+1 => stream x t

def field {m : ℕ} (x : Fin m → Bool) := code (m+1) (request x)

theorem visible {m : ℕ} (x : Fin m → Bool) (r : ℕ) (h : r < 2*m) :
    lamp (view m tick (field x) (addr m r)) = request x (left r) := by
  rw [view,Reflect.display (by omega) h,Test.value,field]
  exact prescribed _ _ _ (by unfold left; omega)

/-- These are the typed raw records in a fixed orbit. The lists are
    represented by their common base values at address zero. -/
structure Base (d : ℕ) where
  bank : ℕ → List Block
  x : Block
  y : Block

def legal {d : ℕ} (b : Base d) (r : ℕ) :=
  let m := 2^d
  let a := addr m r
  r < 2*m ∧
  (∀ j, j ≤ d → Limit.allowed (2^j) (b.bank j) a) ∧
  lamp (view m tick b.x a) = lamp (view m tick b.y a)

def sample {d : ℕ} (x y : Fin (2^d) → Bool) : Base d :=
  ⟨fun j => padding (2^j),field x,field y⟩

theorem passes {d r : ℕ} (x y : Fin (2^d) → Bool) (h : r < 2*2^d) :
    legal (sample x y) r ↔ request x (left r) = request y (left r) := by
  simp only [legal,sample,visible _ _ h]
  exact ⟨fun q => q.2.2,fun q => ⟨h,fun j _ => Test.paid _ _,q⟩⟩

theorem initial {d : ℕ} (x y : Fin (2^d) → Bool) : legal (sample x y) 0 := by
  have p : 0 < (2:ℕ)^d := Nat.pow_pos (by decide)
  exact (passes x y (by omega : 0 < 2*2^d)).mpr rfl

theorem survives {d : ℕ} (x y : Fin (2^d) → Bool) :
    reaches (2*2^d) (legal (sample x y)) 0 ↔ x = y := by
  constructor
  · intro all
    funext i
    have h : 2*i.val+1 < 2*2^d := by omega
    have e := (passes x y h).mp (all _ (by omega) h)
    rw [show left (2*i.val+1) = i.val+1 by unfold left; omega] at e
    simpa [request,stream,i.isLt] using e
  · rintro rfl r _ h
    exact (passes x x h).mpr rfl

/-- An edge label is the shared verdict. Agreement on either local
    view propagates to the next edge. Only a component's final edge is pinned. -/
structure Valid {d : ℕ} (f : Base d → ℕ → Prop) : Prop where
  agree : ∀ b i j, legal b i → legal b j →
    (left i = left j ∨ right i = right j) → (f b i ↔ f b j)
  pin : ∀ b i, legal b i → ¬ legal b (i+1) → (f b i ↔ i+1 = 2*2^d)

theorem laws {d : ℕ} {f : Base d → ℕ → Prop} (h : Valid f) (b : Base d) :
    Laws (2*2^d) (legal b) (f b) := by
  intro i _ a
  constructor
  · intro _ c
    exact h.agree b i (i+1) a c ((neighbors _ _).mpr (by omega))
  · intro no
    exact h.pin b i a (fun t => no ⟨t.1,t⟩)

theorem existsLabels (d : ℕ) :
    Valid (fun b : Base d => reaches (2*2^d) (legal b)) := by
  constructor
  · intro b i j a c e
    rcases (neighbors _ _).mp e with rfl|rfl|rfl
    · rfl
    · exact (existsRule _ (legal b) i a.1 a).1 c.1 c
    · exact ((existsRule _ (legal b) j c.1 c).1 a.1 a).symm
  · intro b i a no
    exact (existsRule _ (legal b) i a.1 a).2 (fun z => no z.2)

theorem forces {d : ℕ} {f : Base d → ℕ → Prop} (h : Valid f)
    (x y : Fin (2^d) → Bool) : f (sample x y) 0 ↔ x = y :=
  (forced (laws h _) 0 (initial x y).1 (initial x y)).trans (survives x y)

theorem memory {d : ℕ} {f : Base d → ℕ → Prop} (h : Valid f)
    {Q : Type} [Fintype Q] (cut : (Fin (2^d) → Bool) → Q)
    (finish : Q → (Fin (2^d) → Bool) → Prop)
    (ok : ∀ x y, finish (cut x) y ↔ f (sample x y) 0) :
    2^(2^d) ≤ Fintype.card Q := by
  have inj : Function.Injective cut := by
    intro x y e
    have a := (ok y y).mpr ((forces h y y).mpr rfl)
    rw [← e] at a
    exact (forces h x y).mp ((ok x y).mp a)
  simpa only [Fintype.card_pi_const, Fintype.card_bool] using Fintype.card_le_of_injective cut inj

theorem noFixed {Q : Type} [Fintype Q] (f : ∀ d, Base d → ℕ → Prop)
    (h : ∀ d, Valid (f d))
    (cut : ∀ d : ℕ, (Fin (2^d) → Bool) → Q)
    (finish : ∀ d : ℕ, Q → (Fin (2^d) → Bool) → Prop)
    (ok : ∀ d x y, finish d (cut d x) y ↔ f d (sample x y) 0) : False := by
  let d := Fintype.card Q
  have a := memory (h d) (cut d) (finish d) (ok d)
  have b : d < 2^d := Nat.lt_two_pow_self
  exact (Nat.lt_trans b Nat.lt_two_pow_self).not_ge a

#print axioms visible
#print axioms passes
#print axioms initial
#print axioms survives
#print axioms laws
#print axioms existsLabels
#print axioms forces
#print axioms memory
#print axioms noFixed
end Readers.Obstruction
