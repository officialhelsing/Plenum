import Sharp

namespace Boundary.Sharp
open Avoidance.Contrast
noncomputable section

/-- A single family recognizable from one dictionary. -/
def Eligible {k : ℕ} (u : Dict k) : Prop := ¬ Risk u ∨ Balanced u

/-- The word condition alone suffices against an arbitrary opponent.
    If it fails on both, two polynomial certificates still suffice. -/
theorem combined (j : ℕ) :
    (∀ u v : Dict (j+3), (¬ Risk u ∨ ¬ Risk v ∨ (Balanced u ∧ Balanced v)) →
      (∀ n ≤ 4*j+11, A u n = A v n) → ∀ n, A u n = A v n) ∧
    (∃ u v : Dict (j+3), Eligible u ∧ Eligible v ∧
      (∀ n < 4*j+11, A u n = A v n) ∧ A v (4*j+11) = A u (4*j+11) + 1) := by
  constructor
  · intro u v h a
    rcases h with x|y|⟨x,y⟩
    · exact (sharp j).1 u v (Or.inl x) a
    · exact (sharp j).1 u v (Or.inr y) a
    · exact (sharp_balanced j).1 u v x y a
  · obtain ⟨x,y,hx,hy,w⟩ := (sharp j).2
    exact ⟨x,y,Or.inl hx,Or.inl hy,w⟩

theorem common_family (j : ℕ) (u v : Dict (j+3)) (x : Eligible u) (y : Eligible v)
    (h : ∀ n ≤ 4*j+11, A u n = A v n) : ∀ n, A u n = A v n := by
  apply (combined j).1 u v _ h
  rcases x with sx | bx
  · exact Or.inl sx
  rcases y with sy | by'
  · exact Or.inr (Or.inl sy)
  exact Or.inr (Or.inr ⟨bx,by'⟩)

#print axioms combined
#print axioms common_family
end
end Boundary.Sharp

