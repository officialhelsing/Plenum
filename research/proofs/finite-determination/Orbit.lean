import Third
namespace Avoidance.ReturnGap.Fringe
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork
noncomputable section
variable {k t h i j r L p : ℕ}
set_option maxHeartbeats 2000000


variable {n e g s : ℕ}

-- A periodic sequence that agrees except on a short terminal interval.
theorem close (x y : ℕ) (a : x%g=y%g) (hi : x<y+g) (lo : y<x+g) : x=y := by
  have ex := Nat.mod_add_div x g
  have ey := Nat.mod_add_div y g
  rcases lt_trichotomy (x/g) (y/g) with less|eq|more
  · have w := Nat.mul_le_mul_left g (show x/g+1 ≤ y/g by omega)
    rw [Nat.mul_add,Nat.mul_one] at w
    omega
  · rw [eq] at ex
    omega
  · have w := Nat.mul_le_mul_left g (show y/g+1 ≤ x/g by omega)
    rw [Nat.mul_add,Nat.mul_one] at w
    omega

theorem orbit {α : Type} (f : ℕ → α) (period : ∀ j, f (j%t) = f j)
    (tp : 0<t) (forward : ∀ j, j<n → f (j+s)=f j)
    (gt : g ∣ t) (gs : g ∣ s) (enough : t≤n+g) (j : ℕ) (jt : j<t) :
    f (j+s)=f j := by
  by_cases seen : j<n
  · exact forward j seen
  let w := fun a => (j+a*s)%t
  have same (a : ℕ) : w a%g=j%g := by
    unfold w
    rw [Nat.mod_mod_of_dvd _ gt]
    obtain ⟨b,hb⟩ := gs
    rw [hb,←Nat.mul_assoc,Nat.mul_comm a g,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have finish (a b : ℕ) (endp : a+b=t) : f (w a)=f j := by
    induction b generalizing a with
    | zero =>
      rw [show a=t by omega]
      unfold w
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt jt]
    | succ b ih =>
      have later := ih (a+1) (by omega)
      by_cases eq : w a=j
      · rw [eq]
      have ok : w a<n := by
        have wlt : w a<t := Nat.mod_lt _ tp
        by_contra! bad
        exact eq (close _ _ (same a) (by omega) (by omega))
      rw [←forward (w a) ok,←period (w a+s)]
      unfold w at *
      rw [Nat.mod_add_mod,show j+a*s+s=j+(a+1)*s by ring]
      exact later
  have z := finish 1 (t-1) (by omega)
  unfold w at z
  rwa [one_mul,period] at z

#print axioms orbit
end
end Avoidance.ReturnGap.Fringe
