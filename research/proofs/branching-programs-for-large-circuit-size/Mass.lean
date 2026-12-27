import Diagonals
namespace CutBounds
open Finset TiltPair
set_option autoImplicit false
noncomputable section

def integral (A B : Family) (t c : ℕ) (r : ℝ) (f : LetterSet → LetterSet → ℝ) :=
  ∑ x ∈ A, ∑ y ∈ B, f x y * weight A B t c r x y

def crossScore (t c : ℕ) (x y : LetterSet) :=
  ∑ j ∈ line t c, signAt j x * signAt (c-j) y

def benefit (A B : Family) (t c : ℕ) :=
  ∑ i ∈ line t c, gain A i * gain B (c-i)

theorem leftMass (A B : Family) (t c : ℕ) (r : ℝ) (f : LetterSet → ℝ) :
    integral A B t c r (fun x _ => f x) = (∑ x ∈ A, f x) * B.card := by
  have hc : ∀ S ⊆ line t c, S ≠ ∅ → moment B (fun _ => 1) (rRes B c) S = 0 := by
    intro S sub h
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
    exact revZero B c _ hi (fun _ hj => (mem_filter.mp (sub hj)).2.1)
      (fun _ _ _ _ _ _ => rfl)
  simpa [integral,weight,shifted] using marginal A B _ f _ (lRes A r) _ hc

theorem rightMass (A B : Family) (t c : ℕ) (r : ℝ) (g : LetterSet → ℝ) :
    integral A B t c r (fun _ y => g y) = (∑ y ∈ B, g y) * A.card := by
  have hc : ∀ S ⊆ line t c, S ≠ ∅ → moment A (fun _ => 1) (lRes A r) S = 0 := by
    intro S _ h
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
    exact fwdZero A r _ hi (fun _ _ _ _ _ _ => rfl)
  have e := marginal B A _ g _ (rRes B c) _ hc
  unfold shifted at e
  rw [sum_comm] at e
  simpa [integral,weight,mul_comm] using e

theorem addMass (A B : Family) (t c : ℕ) (r : ℝ) (f g : LetterSet → LetterSet → ℝ) :
    integral A B t c r (fun x y => f x y + g x y) =
      integral A B t c r f + integral A B t c r g := by
  simp only [integral,add_mul,sum_add_distrib]

theorem scaleMass (A B : Family) (t c : ℕ) (r u : ℝ) (f : LetterSet → LetterSet → ℝ) :
    integral A B t c r (fun x y => u * f x y) = u * integral A B t c r f := by
  simp only [integral,mul_sum,mul_assoc]

theorem crossMass (A B : Family) (t c : ℕ) (r : ℝ) :
    integral A B t c r (crossScore t c) =
      (∑ i ∈ line t c, (∑ x ∈ A, signAt i x) * (∑ y ∈ B, signAt (c-i) y)) +
      r * benefit A B t c := by
  unfold integral crossScore
  simp_rw [sum_mul]
  rw [benefit,mul_sum,←sum_add_distrib]
  simp_rw [sum_comm (s := B) (t := line t c)]
  rw [sum_comm (s := A)]
  apply sum_congr rfl
  intro j hj
  simpa only [sum_mul,weight,shifted] using pairSum A B t c r hj

theorem limited (A B : Family) (t c : ℕ) (r : ℝ)
    (hr : r = 1/4 ∨ r = -(1/4)) (f : LetterSet → LetterSet → ℝ) (T : ℝ)
    (bound : ∀ x ∈ A, ∀ y ∈ B, -T ≤ f x y ∧ f x y ≤ T) :
    -T * A.card * B.card ≤ integral A B t c r f ∧
      integral A B t c r f ≤ T * A.card * B.card := by
  have const (u : ℝ) : integral A B t c r (fun _ _ => u) = u * A.card * B.card := by
    rw [leftMass A B t c r (fun _ => u),sum_const,nsmul_eq_mul,mul_comm _ u]
  rw [←const (-T),←const T]
  constructor
  · exact sum_le_sum (fun x hx => sum_le_sum (fun y hy => mul_le_mul_of_nonneg_right
      (bound x hx y hy).1 (positiveWeight A B t c hr x y)))
  · exact sum_le_sum (fun x hx => sum_le_sum (fun y hy => mul_le_mul_of_nonneg_right
      (bound x hx y hy).2 (positiveWeight A B t c hr x y)))

theorem control (A B : Family) (t c : ℕ) (T : ℝ)
    (f g : LetterSet → ℝ)
    (bound : ∀ x ∈ A, ∀ y ∈ B,
      -T ≤ (f x + g y) + 2 * crossScore t c x y ∧
      (f x + g y) + 2 * crossScore t c x y ≤ T) :
    benefit A B t c ≤ 2 * T * A.card * B.card := by
  let H := fun x y => (f x + g y) + 2 * crossScore t c x y
  have both (r : ℝ) (h : r = 1/4 ∨ r = -(1/4)) := limited A B t c r h H T bound
  have pos := (both (1/4) (Or.inl rfl)).2
  have neg := (both (-(1/4)) (Or.inr rfl)).1
  unfold H at pos neg
  rw [addMass _ _ _ _ _ (fun x y => f x + g y) (fun x y => 2 * crossScore t c x y),
    addMass _ _ _ _ _ (fun x _ => f x) (fun _ y => g y),leftMass,rightMass,
    scaleMass _ _ _ _ _ 2 (crossScore t c),crossMass] at pos neg
  linarith

#print axioms leftMass
#print axioms rightMass
#print axioms addMass
#print axioms scaleMass
#print axioms crossMass
#print axioms limited
#print axioms control
end
end CutBounds
