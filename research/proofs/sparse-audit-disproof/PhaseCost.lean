import WalkProduct
import Isolation

/- Work on cut functions instead of picking walks. A wait may change
   one off-panel bit. A crossing changes exactly the target bit. -/
namespace SparseAudit.Phase
open Finset Visible
open scoped Classical
noncomputable section

variable {N : ℕ} {H : Type} [Fintype H]
abbrev Word (N : ℕ) := Bits (Fin N)
def toggle (i : Fin N) (x : Word N) : Word N :=
  fun j => if j=i then !(x j) else x j

def Quiet (P : Finset (Fin N)) (x y : Word N) : Prop :=
  y = x ∨ ∃ i ∉ P, y = toggle i x

def Slow (P : Finset (Fin N)) (z : H → Word N) (c a : H → ℚ) : Prop :=
  ∀ x y, Quiet P (z x) (z y) → a x - a y ≤ c x + c y

def Charge (P : Finset (Fin N)) (z : H → Word N) (i : Fin N) (C : ℚ) : Prop :=
  ∀ a b c : H → ℚ, (∀ x, 0 ≤ c x) → Slow P z c a → Slow P z c b →
    (∀ x y, z y = toggle i (z x) → a x - b y ≤ c x + c y) →
    (∑ x, a x) - (∑ y, b y) ≤ C * ∑ x, c x

omit [Fintype H] in
theorem slow_mono {P : Finset (Fin N)} {z : H → Word N} {c a d : H → ℚ}
    (f : Slow P z c a) (le : ∀ x, c x ≤ d x) : Slow P z d a :=
  fun x y e => (f x y e).trans (add_le_add (le x) (le y))

theorem charge_mono {P : Finset (Fin N)} {z : H → Word N} {i : Fin N} {C D : ℚ}
    (f : Charge P z i C) (le : C ≤ D) : Charge P z i D :=
  fun a b c hc l r h => (f a b c hc l r h).trans
    (mul_le_mul_of_nonneg_right le (sum_nonneg (fun x _ => hc x)))

theorem toggle_twice (x : Word N) (i : Fin N) : toggle i (toggle i x) = x := by
  funext j
  by_cases h : j=i <;> simp [toggle,h]

/-- In the recursive step, the lower flip and the current increment
    cancel. The two functions are allowed to use different costs. -/
theorem synchronize {P : Finset (Fin N)} {i : Fin N} {C : ℚ} {z : H → Word N}
    (lower : Charge P z i C)
    (a b u v : H → ℚ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (l : Slow P z u a) (r : Slow P (fun x => toggle i (z x)) v b)
    (both : ∀ x y, toggle i (z y) = z x → a x - b y ≤ u x + v y) :
    (∑ x, a x) - (∑ x, b x) ≤ C * ((∑ x, u x) + ∑ x, v x) := by
  have ss : Slow P z v b := by
    intro x y h
    apply r
    rcases h with he|⟨j,hj,eq⟩
    · exact Or.inl (congrArg (toggle i) he)
    · refine Or.inr ⟨j,hj,?_⟩
      simp only [eq]
      funext k
      unfold toggle
      split <;> split <;> rfl
  rw [← sum_add_distrib]
  have f (x) : u x ≤ u x + v x := le_add_of_nonneg_right (hv x)
  have g (x) : v x ≤ u x + v x := le_add_of_nonneg_left (hu x)
  refine lower a b _ (fun x => add_nonneg (hu x) (hv x)) (slow_mono l f) (slow_mono ss g) ?_
  intro x y e
  exact (both x y (by rw [e,toggle_twice])).trans (add_le_add (f x) (g y))

/-- Telescoping in a half-open interval, with a rational uniform cap. -/
theorem arc (f : ℕ → ℚ) (d : ℚ) (l r : ℕ) (le : l ≤ r)
    (step : ∀ j, l ≤ j → j < r → f j - f (j+1) ≤ d) :
    f l - f r ≤ (r:ℚ)*d - (l:ℚ)*d := by
  induction r,le using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    have a := ih (fun j lj jr => step j lj (by omega))
    have b := step r hr (by omega)
    rw [Nat.cast_succ]
    linarith

/-- Remove the target step from the cycle. On the remaining arc we
    transport both cut functions, then use the target inequality once. -/
theorem circle (f g : ℕ → ℚ) (d : ℚ) (i : Fin N) (hf : f N=f 0) (hg : g N=g 0)
    (before : ∀ j, j<N → j≠i.val → f j - f (j+1) ≤ d)
    (after : ∀ j, j<N → j≠i.val → g j - g (j+1) ≤ d)
    (flip : f i.val - g (i.val+1) ≤ d) (k : Fin N) :
    f k.val - g k.val ≤ N*d := by
  by_cases h : k.val ≤ i.val
  · have a := arc f d k.val i.val h (fun j _ hj => before j (by omega) (by omega))
    have b := arc g d (i.val+1) N (by omega) (fun j hj e => after j e (by omega))
    have c := arc g d 0 k.val (by omega) (fun j _ hj => after j (by omega) (by omega))
    simp only [Nat.cast_succ,Nat.cast_zero] at a b c
    linarith only [a,b,c,flip,hg]
  · have a := arc f d k.val N (by omega) (fun j hj e => before j e (by omega))
    have b := arc f d 0 i.val (by omega) (fun j _ hj => before j (by omega) (by omega))
    have c := arc g d (i.val+1) k.val (by omega) (fun j hj e => after j (by omega) (by omega))
    simp only [Nat.cast_succ,Nat.cast_zero] at a b c
    linarith only [a,b,c,flip,hf]

#print axioms synchronize
#print axioms circle
end
end SparseAudit.Phase

