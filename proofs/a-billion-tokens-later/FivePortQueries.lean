import Std

namespace Plenum.FivePortQueries

-- A support is a set of boundary patterns. A support covered by available
-- probes contains a whole probe through each of its points.
def Covered {V : Type} (tests : (V → Prop) → Prop) (s : V → Prop) : Prop :=
  ∀ x, s x → ∃ p, tests p ∧ p x ∧ ∀ y, p y → s y

def RejectedCore {V : Type} (tests : (V → Prop) → Prop) (s : V → Prop) (x : V) : Prop :=
  ∃ p, tests p ∧ p x ∧ ∀ y, p y → ¬ s y

theorem incompatible_iff_subset {V : Type} {tests : (V → Prop) → Prop}
    {s t : V → Prop} (ht : Covered tests t) :
    (∀ x, t x → ¬ s x) ↔ (∀ x, t x → RejectedCore tests s x) := by
  constructor
  · intro disjoint x hx
    obtain ⟨p, hp, hpx, hpt⟩ := ht x hx
    exact ⟨p, hp, hpx, fun y hy => disjoint y (hpt y hy)⟩
  · intro sub x hx
    obtain ⟨p, _, hpx, bad⟩ := sub x hx
    exact bad x hpx

theorem tests_determine_core {V : Type} {tests : (V → Prop) → Prop}
    {s t : V → Prop} (outcome : ∀ p, tests p →
      ((∀ y, p y → ¬ s y) ↔ (∀ y, p y → ¬ t y))) (x : V) :
    RejectedCore tests s x ↔ RejectedCore tests t x := by
  constructor
  · rintro ⟨p, hp, hx, h⟩
    exact ⟨p, hp, hx, (outcome p hp).mp h⟩
  · rintro ⟨p, hp, hx, h⟩
    exact ⟨p, hp, hx, (outcome p hp).mpr h⟩

-- If two integer-weighted lower bounds on error hold on A equally weighted
-- random seeds, the minimax lower bound follows without rational division.
theorem weighted_error (m q A bad maxError : Nat)
    (h₀ : bad ≤ maxError) (h₁ : (m-q) * (A-bad) ≤ m*maxError) :
    (m-q)*A ≤ (m+(m-q))*maxError := by
  have split : A ≤ (A-bad)+bad := by omega
  have h₂ := Nat.mul_le_mul_left (m-q) split
  have h₃ := Nat.mul_le_mul_left (m-q) h₀
  rw [Nat.mul_add] at h₂
  rw [Nat.add_mul]
  exact Nat.le_trans h₂ (Nat.add_le_add h₁ h₃)

#print axioms incompatible_iff_subset
#print axioms tests_determine_core
#print axioms weighted_error

end Plenum.FivePortQueries
