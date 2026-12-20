import Compare

namespace Atlas
open Avoidance Avoidance.Contrast Boundary.TwoEnds Rim

noncomputable section
variable {k : ℕ} (u v w : Dict k)
theorem exclusion (no : states 10 = []) (hk : 3 ≤ k)
    (pre : ∀ n < 4*k, A u n = A v n) :
    -1 ≤ (A u (4*k) : ℤ) - A v (4*k) ∧ (A u (4*k) : ℤ) - A v (4*k) ≤ 1 := by
  have bnd := bounded u v (by omega) pre
  by_contra bad
  have ex : defect u v = 2 ∨ defect u v = -2 := by
    rw [← last_value u v (by omega) pre]; omega
  have alive : ∃ s, s ∈ states 10 := by
    rcases kinds u v (by omega) ex with pair|pair
    · exact survive u v pair.1 pair.2 hk pre
    · exact survive v u pair.1 pair.2 hk (fun n hn => (pre n hn).symm)
  rw [no] at alive
  simp at alive

theorem decide_next (hk : 3 ≤ k) (pre : ∀ n < 4*k, A u n = A v n)
    (bnd : -1 ≤ (A u (4*k) : ℤ) - A v (4*k) ∧ (A u (4*k) : ℤ) - A v (4*k) ≤ 1) :
    ((∀ n, A u n = A v n) ↔ A u (4*k) % 2 = A v (4*k) % 2) ∧
    ((∀ n, A u n = A v n) ↔
      (marker u * orientation v) % 2 = (marker v * orientation u) % 2) := by
  have e := last_value u v (by omega) pre
  rw [all_iff u v (by omega) pre]
  unfold defect at e ⊢
  omega

theorem three (no : states 10 = []) (hk : 3 ≤ k)
    (p : ∀ n < 4*k, A u n = A v n) (q : ∀ n < 4*k, A u n = A w n) :
    (∀ n, A u n = A v n) ∨ (∀ n, A u n = A w n) ∨ (∀ n, A v n = A w n) := by
  have r := fun n (h : n<4*k) => (p n h).symm.trans (q n h)
  rw [(decide_next u v hk p (exclusion u v no hk p)).1,
      (decide_next u w hk q (exclusion u w no hk q)).1,
      (decide_next v w hk r (exclusion v w no hk r)).1]
  omega

#print axioms exclusion
#print axioms decide_next
#print axioms three
end
end Atlas
