import Consequence
import Verified

namespace Atlas
open Avoidance Avoidance.Contrast Boundary.TwoEnds
variable {k : ℕ} (u v w : Dict k)

/-- For two distinct forbidden binary words of common width k+1 ≥ 4 per
    dictionary, agreement for every n < 4k leaves at most one unit at 4k. -/
theorem unit_gap (hk : 3 ≤ k) (pre : ∀ n < 4*k, A u n = A v n) :
    -1 ≤ (A u (4*k) : ℤ) - A v (4*k) ∧ (A u (4*k) : ℤ) - A v (4*k) ≤ 1 :=
  exclusion u v exhausted hk pre

theorem last_bit (hk : 3 ≤ k) (pre : ∀ n < 4*k, A u n = A v n) :
    ((∀ n, A u n = A v n) ↔ A u (4*k) % 2 = A v (4*k) % 2) ∧
    ((∀ n, A u n = A v n) ↔
      (marker u * orientation v) % 2 = (marker v * orientation u) % 2) :=
  decide_next u v hk pre (unit_gap u v hk pre)

theorem two_continuations (hk : 3 ≤ k)
    (p : ∀ n < 4*k, A u n = A v n) (q : ∀ n < 4*k, A u n = A w n) :
    (∀ n, A u n = A v n) ∨ (∀ n, A u n = A w n) ∨ (∀ n, A v n = A w n) :=
  three u v w exhausted hk p q

#print axioms unit_gap
#print axioms last_bit
#print axioms two_continuations
end Atlas
