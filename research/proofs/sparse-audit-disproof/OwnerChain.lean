import OwnerColumns
import OwnerArrival

/- This file does not assume aggregate incoming bounds on either matrix.
   The columns are explicit upper envelopes indexed by individual mask choices.
   They need not be stochastic. A submatrix may remove forbidden choices and
   normalize rows if their mass was at least one. -/
namespace SparseAudit.Marked
noncomputable section
variable {J A : Type} [DecidableEq J] [DecidableEq A] [Fintype A]
variable (D : J → Finset A) (m : ℕ) (X : Finset (State J A))
  (b : ℕ) (h : ℚ) (allJ : Finset J) (near : A → Finset J)
  (P : Finset A) (L : ℚ) (i : A)

def dropLimit (x y : State J A) : ℚ :=
  spike y 1 x + singles D y b h allJ near x + pairs D y b h near P x

def loss (m b : ℕ) (h : ℚ) : ℚ :=
  1 + 18 * 2^b * (scale m*h) + 128 * 2^(2*b)

theorem loss_nonneg (hh : 0 ≤ h) : 0 ≤ loss m b h := by
  have hs := scale_pos m
  unfold loss
  positivity

theorem drop_total (hh : 0 ≤ h) (geo : IndexBounds allJ near m)
    (short : L ≤ scale m) (small : (P.card:ℚ) ≤ L) (inv : h*L = 1)
    (y : State J A) (st : LocalBounds D m y L) :
    mass D m X (fun x => dropLimit D b h allJ near P x y) ≤
    loss m b h * weight D m y := by
  have single := singles_total D m X y b h allJ near L hh geo st short
  have pair := pairs_total D m X y b h allJ near P L hh geo st small inv
  have hold := mass_spike D m X y 1 zero_le_one
  unfold dropLimit
  rw [mass_add,mass_add]
  refine (add_le_add (add_le_add hold single) pair).trans_eq ?_
  unfold loss
  ring

/-- Pointwise incoming estimate (4) on any finite set of marked states.
    The majorants are the actual reverse lists, not bounds on column sums.
    X may exclude arbitrary represented states. Both transitions are summed
    over the same X, so no disjointness assumption on mask choices occurs. -/
theorem incoming (hh : 0 ≤ h) (geo : IndexBounds allJ near m)
    (short : L ≤ scale m) (small : (P.card:ℚ) ≤ L) (inv : h*L = 1)
    (st : ∀ x ∈ X, LocalBounds D m x L)
    (T U : State J A → State J A → ℚ)
    (td : ∀ x ∈ X, ∀ y ∈ X, T x y ≤ dropLimit D b h allJ near P x y)
    (ud : ∀ y ∈ X, ∀ z ∈ X, 0 ≤ U y z ∧ U y z ≤ arrivals D m z i y)
    (z : State J A) (hz : z ∈ X) :
    ∑ x ∈ X, weight D m x * (∑ y ∈ X, T x y * U y z) ≤
      loss m b h * (4*((m:ℚ)+1)) * weight D m z := by
  have first (y : State J A) (hy : y ∈ X) :
      (∑ x ∈ X, weight D m x * T x y) ≤ loss m b h * weight D m y :=
    (mass_mono D m X (g := fun x => T x y)
      (h := fun x => dropLimit D b h allJ near P x y) (fun x hx => td x hx y hy)).trans
        (drop_total D m X b h allJ near P L hh geo short small inv y (st y hy))
  have second : (∑ y ∈ X, weight D m y * U y z) ≤ 4*((m:ℚ)+1)*weight D m z :=
    (mass_mono D m X (g := fun y => U y z) (h := arrivals D m z i)
      (fun y hy => (ud y hy z hz).2)).trans
        (arrival_total D m X z i ((st z hz).cap i))
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ y ∈ X, loss m b h * weight D m y * U y z := by
      apply Finset.sum_le_sum
      intro y hy
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (first y hy) (ud y hy z hz).1
    _ = loss m b h * (∑ y ∈ X, weight D m y * U y z) := by
      simp_rw [mul_assoc, Finset.mul_sum]
    _ ≤ _ := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left second (loss_nonneg m b h hh)

#print axioms drop_total
#print axioms incoming
end
end SparseAudit.Marked
