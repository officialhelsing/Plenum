import AllRows

namespace CutBounds
set_option autoImplicit false
noncomputable section

/-- Total overhead in bits, including the two indices. -/
def lookupLoss (n t d : ℕ) (a L : ℝ) : ℝ :=
  overhead n d (rowsNeeded t (2^d)) (bookCost (2^d) ⌈3*L⌉₊ L) a (spill t a L)

variable {n t d s r k b : ℕ} {a L T : ℝ}

theorem universalLookup (full : Bool) (hd : d ≤ n) (t : ℕ) (hl : 2 < L) (ha : L ≤ a) :
    lookupBudget full n t a (lookupLoss n t d a L) :=
  lookupFromPacking full hd (by linarith) (universalPacking t d hl ha)

theorem explicitBound {V E : Type} [DecidableEq E]
    (G : Program (Addr n) V E) (full : Bool) (hd : d ≤ n)
    (hl : 2 < L) (ha : L ≤ a)
    (ht : 0 < t) (size : t ≤ 2^n) (lo : 0 ≤ T) (hi : T ≤ t)
    (room : t - saved t T + 2*lookupLoss n t d a L + (routePrice n+6:ℝ)*a ≤ s*a)
    (budget : Restricted G r)
    (correct : ∀ y, Accepts G y ↔ ¬ realizable full n s y)
    (rate : 16 * t * (2*T+1) ≤ (k:ℝ)^2)
    (amount : 2 * choices t k ≤ 2^b) :
    2^t ≤ (easyTables full n s).card + G.edges.card * (price t r (2*b+1))^2 *
      2^(2*(2*b+1)+2*(r+(2*b+1))+1) :=
  tableBound G (universalLookup full hd t hl ha) ht size lo hi (by linarith)
    room budget correct rate amount

#print axioms universalLookup
#print axioms explicitBound
end
end CutBounds

