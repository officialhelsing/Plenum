import Peel

namespace SparseAudit.Phase
open Finset Visible ExactRepair Repeat
open scoped Classical
noncomputable section
variable {N : ℕ} {X H : Type} [Fintype X] [Fintype H]
    {P : Finset (Fin N)} {i : Fin N} {v : X → Word N} {z : H → Word N}
    {r : ℕ} {C δ : ℚ}

theorem dist_toggle (x : Word N) (t : Fin N) : distance x (toggle t x) = 1 := by
  unfold distance
  rw [sum_eq_single t]
  · unfold toggle
    cases x t <;> simp
  · intro y _ ne
    simp [toggle,ne]
  · simp

theorem wait {x y : Word N} (q : Quiet P x y) : Wait (· ∈ P) x y := by
  rcases q with rfl | ⟨t,nt,rfl⟩
  · exact ⟨fun _ _ => rfl, by simp [distance]⟩
  exact ⟨fun j hj => by simp [toggle, show j≠t from fun eq => nt (eq ▸ hj)],(dist_toggle x t).le⟩

theorem edit (x : Word N) (b : ℕ) : Edit (· ∈ P) i (b+1) x (toggle i x) := by
  refine ⟨?_, fun j _ ne => by simp [toggle,ne], by rw [dist_toggle];omega⟩
  unfold toggle
  cases x i <;> simp

theorem toggle_plus (x y : Word N) (t : Fin N) :
    plus x (toggle t y) = toggle t (plus x y) := by
  funext j
  unfold plus toggle
  by_cases h : j=t
  · rw [if_pos h,if_pos h]
    change (x j ^^ !(y j)) = !(x j ^^ y j)
    cases x j <;> cases y j <;> rfl
  · rw [if_neg h,if_neg h]

theorem translate_wait (u : Word N) {x y : Word N} (h : Quiet P x y) :
    Quiet P (plus u x) (plus u y) := by
  rcases h with rfl|⟨t,nt,rfl⟩
  · exact Or.inl rfl
  exact Or.inr ⟨t,nt,toggle_plus _ _ _⟩

/-- A test on the phase space, multiplied by the unused mass of a
    fixed amplified label. That mass is constant across this fiber. -/
theorem weighted (T : Thin v P i r δ) (credit : Charge P z i C) (cn : 0 ≤ C)
    (a b c : X × H → ℚ) (hc : ∀ y, 0 ≤ c y)
    (l : Slow P (join v z) c a) (right : Slow P (join v z) c b)
    (flip : ∀ x y, join v z y = toggle i (join v z x) → a x - b y ≤ c x + c y) :
    (∑ x, a x * (1-∑ y, block T x y)) - (∑ y, b y * (1-∑ x, block T x y))
       ≤ C*δ*∑ x, c x := by
  have fixed (x : X) :
      (∑ h, a (x,h)) - (∑ h, b (x,h)) ≤ C * ∑ h, c (x,h) := by
    apply credit (fun h => a (x,h)) (fun h => b (x,h)) (fun h => c (x,h)) (fun h => hc _)
    · exact fun y u e => l (x,y) (x,u) (translate_wait _ e)
    · exact fun y u e => right (x,y) (x,u) (translate_wait _ e)
    intro y u e
    exact flip (x,y) (x,u) (by simp only [join,e,toggle_plus])
  simp only [total,reverse_total]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type,
    ← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun x _ => ?_
  simp only [← sum_mul,← sub_mul]
  apply le_trans (mul_le_mul (fixed x) (rem_le T x) (rem_nn T x)
    (mul_nonneg cn (sum_nonneg (fun h _ => hc (x,h)))))
  exact le_of_eq (mul_right_comm C _ δ)

#print axioms weighted
end
end SparseAudit.Phase

