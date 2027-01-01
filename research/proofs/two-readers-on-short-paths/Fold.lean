import Mathlib.Data.Nat.Basic

namespace Readers.Fold
set_option autoImplicit false

/-- Order the 2m records as 0, 1, -1, 2, -2, ..., m modulo 2m. -/
def rank (m a : ℕ) := if a ≤ m then 2*a-1 else 2*(2*m-a)

def addr (m r : ℕ) :=
  if r = 0 then 0 else if r % 2 = 1 then (r+1)/2 else 2*m-r/2

def left (r : ℕ) := (r+1)/2
def right (r : ℕ) := r/2

theorem rankBound {m a : ℕ} (h : a < 2*m) : rank m a < 2*m := by
  unfold rank
  split <;> omega

theorem addrBound {m r : ℕ} (h : r < 2*m) : addr m r < 2*m := by
  unfold addr
  split_ifs <;> omega

theorem decode {m a : ℕ} (h : a < 2*m) : addr m (rank m a) = a := by
  unfold addr rank
  split_ifs <;> omega

theorem encode {m r : ℕ} (h : r < 2*m) : rank m (addr m r) = r := by
  unfold rank addr
  split_ifs <;> omega

theorem leftFiber {m a b : ℕ} (ha : a < 2*m) (hb : b < 2*m) :
    left (rank m a) = left (rank m b) ↔ a=b ∨ a+b=2*m := by
  unfold left rank
  split_ifs <;> omega

theorem rightFiber {m a b : ℕ} (ha : a < 2*m) (hb : b < 2*m) :
    right (rank m a) = right (rank m b) ↔ a=b ∨ a+b=1 ∨ a+b=2*m+1 := by
  unfold right rank
  split_ifs <;> omega

theorem identify {m a b : ℕ} (ha : a < 2*m) (hb : b < 2*m)
    (l : left (rank m a) = left (rank m b)) (r : right (rank m a) = right (rank m b)) :
    a = b := by
  rw [leftFiber ha hb] at l
  rw [rightFiber ha hb] at r
  omega

theorem neighbors (p q : ℕ) :
    (left p = left q ∨ right p = right q) ↔ p = q ∨ p+1=q ∨ q+1=p := by
  unfold left right
  omega

theorem positive {m a : ℕ} (ha : 0 < a) (b : a ≤ m) :
    addr m (2*a-1) = a := by
  have e := decode (m := m) (a := a) (by omega)
  rwa [rank,if_pos b] at e

/-- A block of 4k consecutive edges in the folded order contains
    representatives of 2k consecutive positive addresses. -/
theorem interval {m a n k : ℕ} (b : a+n ≤ 2*m) (long : 4*k ≤ n) :
    ∃ s > 0, ∀ i < 2*k,
      a ≤ 2*(s+i)-1 ∧ 2*(s+i)-1 < a+n ∧ s+i ≤ m ∧
      addr m (2*(s+i)-1) = s+i := by
  refine ⟨a/2+1,by omega,?_⟩
  intro i lt
  exact ⟨by omega,by omega,by omega,positive (by omega) (by omega)⟩

def Laws (N : ℕ) (live f : ℕ → Prop) :=
  ∀ i, i < N → live i →
    (i+1 < N → live (i+1) → (f i ↔ f (i+1))) ∧
    (¬(i+1 < N ∧ live (i+1)) → (f i ↔ i+1=N))

def reaches (N : ℕ) (live : ℕ → Prop) (i : ℕ) := ∀ j, i ≤ j → j < N → live j

theorem existsRule (N : ℕ) (live : ℕ → Prop) : Laws N live (reaches N live) := by
  intro i hi v
  constructor
  · intro _ _
    constructor
    · exact fun a j low hj => a j (by omega) hj
    · intro a j low hj
      by_cases h : i=j
      · exact h ▸ v
      · exact a j (by omega) hj
  · intro h
    constructor
    · intro a
      by_contra bad
      exact h ⟨by omega,a (i+1) (by omega) (by omega)⟩
    · intro endAt j low hj
      have : i=j := by omega
      exact this ▸ v

theorem forced {N : ℕ} {live f : ℕ → Prop} (h : Laws N live f)
    (i : ℕ) (hi : i < N) (v : live i) : f i ↔ reaches N live i := by
  suffices claim : ∀ r j, j+r=N → j<N → live j → (f j ↔ reaches N live j) from
    claim (N-i) i (by omega) hi v
  intro r
  induction r with
  | zero => intro j e a; omega
  | succ r ih =>
    intro j e a l
    have u := existsRule N live j a l
    by_cases ok : j+1<N ∧ live (j+1)
    · exact (h j a l).1 ok.1 ok.2 |>.trans
        ((ih _ (by omega) ok.1 ok.2).trans (u.1 ok.1 ok.2).symm)
    · exact ((h j a l).2 ok).trans (u.2 ok).symm

#print axioms rankBound
#print axioms addrBound
#print axioms decode
#print axioms encode
#print axioms leftFiber
#print axioms rightFiber
#print axioms identify
#print axioms neighbors
#print axioms positive
#print axioms interval
#print axioms existsRule
#print axioms forced
end Readers.Fold
