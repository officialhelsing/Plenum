import Fold
import Test

namespace Readers.Reflect
open Readers.Cycle Readers.Pulse
set_option autoImplicit false

theorem opposite {k m a b : ℕ} (p : 0 < k) (dk : 2*k ∣ 2*m) (s : a+b=2*m) :
    height k a = height k b := by
  have h : (phase k a + phase k b) % (2*k) = 0 := by
    unfold phase
    rw [← Nat.add_mod,s]
    exact Nat.mod_eq_zero_of_dvd dk
  have u : phase k a < 2*k := Nat.mod_lt _ (by omega)
  have v : phase k b < 2*k := Nat.mod_lt _ (by omega)
  have z : phase k a + phase k b = 0 ∨ phase k a + phase k b = 2*k := by
    by_cases small : phase k a + phase k b < 2*k
    · exact .inl ((Nat.mod_eq_of_lt small).symm.trans h)
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at h
      omega
  unfold height low
  split_ifs <;> omega

theorem commonPeriod {k m : ℕ} (dk : 2*k ∣ 2*m) (a : ℕ) :
    height k (a+2*m) = height k a := by
  obtain ⟨h,e⟩ := dk
  simp only [height,low,e,period]

/-- The data action of the right reflection. Negate the address, then
    apply one signed step. The partner's lists use the same base. -/
theorem reflects {k m a b : ℕ} (p : 0 < k) (dk : 2*k ∣ 2*m) (ha : a < 2*m)
    (s : a+b=1 ∨ a+b=2*m+1) (ps : List Block) :
    view k next ps b =
      if low k (2*m-a) then next (view k next ps a) else Limit.undo (view k next ps a) := by
  have eq : view k next ps (2*m-a) = view k next ps a := by
    rw [view,view,opposite (a := 2*m-a) (b := a) p dk (by omega)]
  have t := evolve (fun x => (Limit.inverse x).1) p ps (2*m-a)
  rw [eq] at t
  rw [← t,view,view]
  rcases s with h|h
  · rw [show 2*m-a+1=b+2*m by omega,commonPeriod dk]
  · rw [show 2*m-a+1=b by omega]

theorem divides {j d : ℕ} (le : j ≤ d) : 2*(2:ℕ)^j ∣ 2*2^d := by
  refine ⟨2^(d-j),?_⟩
  rw [Nat.mul_assoc,← pow_add,Nat.add_sub_of_le le]

/-- The length of a connected component is its number n of retained
    consecutive edges in the path. Every group except possibly the last
    is already closed and tested at the current prefix. -/
theorem prefixBound {d N L a n : ℕ} (cap : N < 2^L) (pos : 0 < L)
    (range : a+n ≤ 2*2^d)
    (p : ℕ → List Block) (cost : ∀ j < d, (p j).length ≤ N)
    (prior : ∀ r, a ≤ r → r < a+n → ∀ j < d,
      Limit.allowed (2^j) (p j) (Fold.addr (2^d) r)) : n < 8*L := by
  obtain ⟨j,l,u⟩ := Limit.interpolate L pos
  by_contra bad
  have long : 4*2^j ≤ n := by omega
  have small : j < d := by
    by_contra no
    have e : (2:ℕ)^d ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨s,_,t⟩ := Fold.interval range long
  have full : ∀ i < 2*2^j, Limit.allowed (2^j) (p j) (s+i) := by
    intro i hi
    obtain ⟨lo,up,_,eq⟩ := t i hi
    have h := prior _ lo up j small
    rwa [eq] at h
  have z := Limit.toll (by omega : 0 < 2^j) (p j) s full
  have q := cost j small
  have e : (2:ℕ)^L ≤ 2^(2^j) := Nat.pow_le_pow_right (by decide) l
  omega

theorem display {m r : ℕ} (p : 0 < m) (b : r < 2*m) :
    height m (Fold.addr m r) = Fold.left r := by
  have t := Fold.addrBound b
  unfold height low
  rw [Cycle.base t]
  unfold Fold.addr Fold.left
  split_ifs <;> omega

#print axioms opposite
#print axioms commonPeriod
#print axioms reflects
#print axioms divides
#print axioms prefixBound
#print axioms display
end Readers.Reflect
