import Limit

namespace Readers.Test
open Readers.Cycle Readers.Pulse
set_option autoImplicit false

/-- A configuration has d+1 low-first address digits and hence a top
    half-period of 2^d. Only 0 ≤ index < 2^(d+1) is serialized. -/
structure State (d : ℕ) where
  index : ℕ
  aux : Fin (d+1) → List Block
  x : Block
  y : Block

def permit {d : ℕ} (s : State d) :=
  s.index < 2^d ∧ lamp s.x = lamp s.y ∧
  ∀ j, low (2^j.val) s.index → Limit.check (s.aux j)

def step {d : ℕ} (s : State d) : State d where
  index := s.index+1
  aux := fun j => if low (2^j.val) s.index then next (s.aux j) else Limit.undo (s.aux j)
  x := tick s.x
  y := tick s.y

structure Valid {d : ℕ} (f : State d → Prop) : Prop where
  move : ∀ s, permit s → (f s ↔ f (step s))
  pin : ∀ s, ¬ permit s → (f s ↔ 2^d ≤ s.index)

/-- Unserialized indices are isolated true vertices. -/
inductive Reach {d : ℕ} : State d → Prop
  | endPoint {s} : 2^d ≤ s.index → Reach s
  | forward {s} : permit s → Reach (step s) → Reach s

theorem available (d : ℕ) : Valid (Reach (d := d)) := by
  constructor
  · intro s h
    constructor
    · intro r
      cases r with
      | endPoint z => exact False.elim (Nat.not_le_of_lt h.1 z)
      | forward _ w => exact w
    · exact .forward h
  · intro s no
    constructor
    · intro r
      cases r with
      | endPoint z => exact z
      | forward e _ => exact False.elim (no e)
    · exact .endPoint

theorem future {k : ℕ} (ps : List Block) (r : Ready k ps) (t : ℕ) (b : t ≤ k) :
    Ready (k-t) (iter next ps t) := by
  induction t with
  | zero => exact r
  | succ i ih =>
    have p := ih (by omega)
    rw [show k-i=k-(i+1)+1 by omega] at p
    exact follows p

theorem paid (k t : ℕ) : Limit.allowed k (padding k) t := by
  intro h
  have l : phase k t < k := h
  have r := future _ (realizable k) (phase k t) (by omega)
  rw [view,height,if_pos h]
  constructor
  · rw [exactMass r,show k-phase k t=k-phase k t-1+1 by omega,pow_succ]
    have : 0 < (2:ℕ)^(k-phase k t-1) := Nat.pow_pos (by decide)
    omega
  · exact r.1 0 (by omega)

def specimen {d : ℕ} (x y : Fin (2^d) → Bool) (t : ℕ) : State d where
  index := t
  aux := fun j => view (2^j.val) next (padding (2^j.val)) t
  x := iter tick (word x) t
  y := iter tick (word y) t

theorem evolves {d : ℕ} (x y : Fin (2^d) → Bool) (t : ℕ) :
    step (specimen x y t) = specimen x y (t+1) := by
  have a (j : Fin (d+1)) :=
    Cycle.evolve (fun z => (Limit.inverse z).1)
      (k := 2^j.val) (Nat.pow_pos (by decide)) (padding (2^j.val)) t
  unfold step specimen
  simp only [iter]
  congr 1
  funext j
  exact (a j).symm

theorem value (b : Block) (t : ℕ) : lamp (iter tick b t) = readAt t b := by
  induction t generalizing b with
  | zero => rfl
  | succ i ih =>
    rw [← Cycle.shift,ih]
    rfl

theorem enabledIff {d : ℕ} (x y : Fin (2^d) → Bool) (t : ℕ) :
    permit (specimen x y t) ↔
    t < 2^d ∧ readAt t (word x) = readAt t (word y) := by
  simp only [permit,specimen,value]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun j => paid _ _⟩⟩

theorem suffix {d : ℕ} {f : State d → Prop} (h : Valid f)
    (x y : Fin (2^d) → Bool) (r t : ℕ) (e : t+r=2^d) :
    f (specimen x y t) ↔ ∀ i, t ≤ i → ∀ u : i < 2^d, x ⟨i,u⟩ = y ⟨i,u⟩ := by
  induction r generalizing t with
  | zero =>
    have no : ¬ permit (specimen x y t) := fun p => by
      have a := ((enabledIff x y t).mp p).1
      omega
    rw [h.pin _ no]
    change 2^d ≤ t ↔ _
    constructor
    · intro _ i l u
      omega
    · intro _
      omega
  | succ r ih =>
    have lt : t < 2^d := by omega
    have ok : permit (specimen x y t) ↔ x ⟨t,lt⟩ = y ⟨t,lt⟩ := by
      rw [enabledIff,word,word,prescribed _ _ _ lt,prescribed _ _ _ lt]
      simp [stream,lt]
    by_cases a : permit (specimen x y t)
    · rw [h.move _ a,evolves,ih _ (by omega)]
      constructor
      · intro b i l u
        by_cases j : i=t
        · subst i
          exact ok.mp a
        · exact b i (by omega) u
      · intro b i l u
        exact b i (by omega) u
    · rw [h.pin _ a]
      change 2^d ≤ t ↔ _
      exact ⟨fun z => False.elim ((Nat.not_le_of_lt lt) z),
        fun b => False.elim (a (ok.mpr (b t (by omega) lt)))⟩

theorem forces {d : ℕ} {f : State d → Prop} (h : Valid f) (x y : Fin (2^d) → Bool) :
    f (specimen x y 0) ↔ x = y := by
  rw [suffix h x y (2^d) 0 (by omega)]
  constructor
  · intro a
    funext i
    exact a i.val (by omega) i.isLt
  · rintro rfl _ _ _
    rfl

theorem memory {d : ℕ} {f : State d → Prop} (h : Valid f)
    {Q : Type} [Fintype Q] (after : (Fin (2^d) → Bool) → Q)
    (finish : Q → (Fin (2^d) → Bool) → Prop)
    (ok : ∀ x y, finish (after x) y ↔ f (specimen x y 0)) :
    2^(2^d) ≤ Fintype.card Q := by
  have inj : Function.Injective after := by
    intro x y e
    have a := (ok y y).mpr ((forces h y y).mpr rfl)
    rw [← e] at a
    exact (forces h x y).mp ((ok x y).mp a)
  simpa only [Fintype.card_pi_const,Fintype.card_bool] using Fintype.card_le_of_injective after inj

theorem noFixed {Q : Type} [Fintype Q] (f : ∀ d : ℕ, State d → Prop)
    (h : ∀ d, Valid (f d))
    (after : ∀ d : ℕ, (Fin (2^d) → Bool) → Q)
    (finish : ∀ d : ℕ, Q → (Fin (2^d) → Bool) → Prop)
    (ok : ∀ d x y, finish d (after d x) y ↔ f d (specimen x y 0)) : False := by
  let d := Fintype.card Q
  have a := memory (h d) (after d) (finish d) (ok d)
  have b : d < 2^d := Nat.lt_two_pow_self
  exact (Nat.lt_trans b Nat.lt_two_pow_self).not_ge a

#print axioms available
#print axioms future
#print axioms paid
#print axioms evolves
#print axioms value
#print axioms enabledIff
#print axioms suffix
#print axioms forces
#print axioms memory
#print axioms noFixed
end Readers.Test
