import Mathlib.Data.Nat.Basic

namespace Readers.Cycle
set_option autoImplicit false

def phase (k t : ℕ) := t % (2*k)
abbrev low (k t : ℕ) := phase k t < k
def height (k t : ℕ) := if low k t then phase k t else 2*k - phase k t

theorem base {k t : ℕ} (h : t < 2*k) : phase k t = t := Nat.mod_eq_of_lt h

theorem period (k t h : ℕ) : phase k (t + 2*k*h) = phase k t := by
  simp [phase]

theorem advance {k t : ℕ} (p : 0 < k) :
    phase k (t+1) = if phase k t + 1 < 2*k then phase k t + 1 else 0 := by
  have b : phase k t < 2*k := Nat.mod_lt _ (by omega)
  have r : phase k (t+1) = (phase k t + 1) % (2*k) := by
    unfold phase
    rw [Nat.mod_add_mod]
  rw [r]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show phase k t + 1 = 2*k by omega,Nat.mod_self]

theorem ramp {k t : ℕ} (p : 0 < k) :
    if low k t then height k (t+1) = height k t + 1
    else height k t = height k (t+1) + 1 := by
  have b : phase k t < 2*k := Nat.mod_lt _ (by omega)
  unfold height low
  rw [advance p]
  split_ifs <;> omega

theorem first {k i : ℕ} (p : 0 < k) (h : i ≤ k) : height k i = i := by
  unfold height low
  rw [base (by omega : i < 2*k)]
  split <;> omega

/-- Any interval of 2k consecutive edges visits every price-bearing
    phase, even when the low half is split at the ends of the interval. -/
theorem cover {k i : ℕ} (p : 0 < k) (h : i < k) (t : ℕ) :
    ∃ j < 2*k, phase k (t+j) = i := by
  let r := phase k t
  have b : r < 2*k := Nat.mod_lt _ (by omega)
  have a (j : ℕ) : phase k (t+j) = (r+j) % (2*k) := by
    unfold r phase
    rw [Nat.mod_add_mod]
  by_cases c : r ≤ i
  · refine ⟨i-r,by omega,?_⟩
    rw [a,show r+(i-r) = i by omega,Nat.mod_eq_of_lt (by omega)]
  · refine ⟨2*k-r+i,by omega,?_⟩
    rw [a,show r+(2*k-r+i) = i+2*k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

variable {A : Type}

def iter (f : A → A) (a : A) : ℕ → A
  | 0 => a
  | t+1 => f (iter f a t)

theorem shift (f : A → A) (a : A) (n : ℕ) : iter f (f a) n = iter f a (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem back {f g : A → A} (h : ∀ a, f (g a) = a) (a : A) (n : ℕ) :
    iter f (iter g a n) n = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change iter f (g (iter g a n)) (n+1) = a
    rw [← shift f,h,ih]

def view (k : ℕ) (f : A → A) (a : A) (t : ℕ) := iter f a (height k t)

theorem cycle (k : ℕ) (f : A → A) (a : A) (t h : ℕ) :
    view k f a (t+2*k*h) = view k f a t := by
  simp only [view,height,low,period]

theorem arbitrary {f g : A → A} (r : ∀ a, f (g a) = a) (k t : ℕ) (w : A) :
    ∃ a, view k f a t = w :=
  ⟨iter g w (height k t),back r w _⟩

theorem evolve {f g : A → A} (r : ∀ a, g (f a) = a)
    {k : ℕ} (p : 0 < k) (a : A) (t : ℕ) :
    view k f a (t+1) =
    if low k t then f (view k f a t) else g (view k f a t) := by
  have h := ramp (t := t) p
  unfold view
  split
  · rename_i e
    rw [if_pos e] at h
    rw [h,iter]
  · rename_i e
    rw [if_neg e] at h
    rw [h,iter,r]

#print axioms base
#print axioms period
#print axioms advance
#print axioms ramp
#print axioms first
#print axioms cover
#print axioms shift
#print axioms back
#print axioms cycle
#print axioms arbitrary
#print axioms evolve
end Readers.Cycle
