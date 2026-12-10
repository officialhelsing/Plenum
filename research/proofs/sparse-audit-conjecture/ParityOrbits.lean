import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

namespace SparseAudit.ParityOrbits

def numerator (w : Fin 17) : ℤ :=
  let x : ℤ := w.val
  (x - 1) * (x - 3) * (x - 5) * (x - 7)

private theorem odd_entry : ∀ w : Fin 17, w.val % 2 = 1 → (384 : ℤ) ∣ numerator w := by
  decide

/-- Counted on the whole cube, the quartic numerator has expectation 495. -/
theorem cube_moment :
    (∑ w : Fin 17, (Nat.choose 16 w.val : ℤ) * numerator w) = 65536 * 495 := by
  decide

/-- Orbit divisibility and the sharp threshold from the two certified
moment constraints. The histogram is relative to an opposite-parity
reference; the local bound uses a reference in the orbit. -/
theorem constant_parity_bound (M : ℤ) (h : Fin 17 → ℤ)
    (onlyOdd : ∀ w, w.val % 2 ≠ 1 → h w = 0)
    (moment : (∑ w, h w * numerator w) = 495*M)
    (localBound : 5760+16*384 ≤ 30*M) : (128 : ℤ) ∣ M ∧ 512 ≤ M := by
  have hd : (384 : ℤ) ∣ ∑ w, h w * numerator w := by
    apply Finset.dvd_sum
    intro w _
    by_cases hw : w.val % 2 = 1
    · exact dvd_mul_of_dvd_right (odd_entry w hw) _
    · simp [onlyOdd w hw]
  rw [moment] at hd
  omega

#print axioms cube_moment
#print axioms constant_parity_bound

private def c (n k : ℕ) : ℤ := Nat.choose n k
def unitPrice (s : ℕ) : ℤ :=
  3080 - 1280*(s:ℤ) + 440*c s 2 - 112*c s 3 + 16*c s 4
def triplePrice (t s : ℕ) : ℤ :=
  1800 - 840*(s:ℤ) + 328*c s 2 - 96*c s 3 + 16*c s 4 +
    (if t=0 then 216 - 56*(s:ℤ) + 8*c s 2 else 0)
def hit (d : ℕ) : ℕ := if d ≤ 4 then 1 else 0
def marked (t s : ℕ) : ℕ := t*hit (s+t) + (3-t)*hit (s+3-t)
def shared (t s : ℕ) : ℕ := s*(hit (s+t) + hit (s+3-t))

theorem unit_entries : ∀ s : Fin 16, 0 < s.val →
    42 * (s.val * (hit s.val + hit (s.val+1)) +
      (if s.val=1 then 3 else 0) : ℕ) ≤ unitPrice s.val := by decide

theorem triple_entries : ∀ t : Fin 2, ∀ s : Fin 14, 2 ≤ s.val+t.val →
    (108*(marked t.val s.val : ℤ) + 20*(shared t.val s.val : ℤ) +
      (if s.val+t.val ≤ 3 then 44 else 0)) ≤ triplePrice t.val s.val := by decide

theorem pair_means :
    (∑ s : Fin 16, c 15 s.val * unitPrice s.val) = 25*32768 ∧
    (∑ u : Fin 4, ∑ s : Fin 14, c 3 u.val * c 13 s.val *
      triplePrice (min u.val (3-u.val)) s.val) = 21*65536 := by decide

/-- Summed prices for noncenter incidences and the extra neighbor or
incidence alternative. M is divisible by 16 by exact panel uniformity. -/
theorem triple_bound (M I J R : ℕ) (dvd : 16 ∣ M)
    (inside : 18 ≤ I) (outside : 104 ≤ J)
    (cost : 4032+108*I+20*J+R ≤ 21*M)
    (extra : 44 ≤ R ∨ 125 ≤ I+J) : 400 ≤ M := by omega

#print axioms unit_entries
#print axioms triple_entries
#print axioms pair_means
#print axioms triple_bound

end SparseAudit.ParityOrbits
