import Std

namespace Plenum.ThreeColors

universe u v

inductive Color | zero | first | second
  deriving DecidableEq

abbrev Bits := Bool × Bool

def encode : Color → Bits
  | .zero => (false, false)
  | .first => (true, false)
  | .second => (false, true)

def decode : Bits → Color
  | (true, false) => .first
  | (false, true) => .second
  | _ => .zero

theorem decode_encode (c : Color) : decode (encode c) = c := by
  cases c <;> rfl

def add (a b : Bits) : Bits := (xor a.1 b.1, xor a.2 b.2)

def gate (a b c : Color) : Prop :=
  add (add (encode a) (encode b)) (encode c) = (true, true)

def third : Color → Color → Color
  | .zero, .first | .first, .zero => .second
  | .zero, .second | .second, .zero => .first
  | _, _ => .zero

theorem gate_distinct (a b c : Color) (h : gate a b c) : a ≠ b := by
  intro eq
  subst b
  cases a <;> cases c <;> cases h

theorem gate_of_distinct (a b : Color) (h : a ≠ b) : gate a b (third a b) := by
  cases a <;> cases b <;> first | rfl | exact False.elim (h rfl)

-- The raw two-bit blocks are unconstrained. Their maps have the three images above.
theorem coloring_iff_blocks {V : Type u} {E : Type v} (src dst : E → V) :
    (∃ c : V → Color, ∀ e, c (src e) ≠ c (dst e)) ↔
    (∃ x : V → Bits, ∃ y : E → Bits, ∀ e,
      gate (decode (x (src e))) (decode (x (dst e))) (decode (y e))) := by
  constructor
  · rintro ⟨c, h⟩
    refine ⟨fun v => encode (c v), fun e => encode (third (c (src e)) (c (dst e))), ?_⟩
    intro e
    simp only [decode_encode]
    exact gate_of_distinct _ _ (h e)
  · rintro ⟨x, y, h⟩
    exact ⟨fun v => decode (x v), fun e => gate_distinct _ _ _ (h e)⟩

#print axioms coloring_iff_blocks

end Plenum.ThreeColors
