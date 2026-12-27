import CountNets
import LookupBound

namespace CutBounds
set_option autoImplicit false
noncomputable section

def bitsUsed (z : ℕ) := Nat.clog 2 z

theorem bitsCover (z : ℕ) : z ≤ 2^bitsUsed z := Nat.le_pow_clog (by decide) z

/-- Charging the whole smaller half to the coded classes costs one bit.
The zero-class case is impossible under these hypotheses. -/
theorem absorbEasy {t B E M U e : ℕ} (large : B < t)
    (few : M ≤ 2^B) (count : 2^t ≤ M + E*U^2*2^e) :
    t ≤ bitsUsed E + 2*bitsUsed U + e + 1 := by
  have double : 2*M ≤ 2^t := calc
    _ ≤ 2*2^B := Nat.mul_le_mul_left _ few
    _ = 2^(B+1) := by rw [Nat.pow_succ,Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) large
  have key : 2^t ≤ E*U^2*2^e*2 := by omega
  have upper : 2^t ≤ 2^(bitsUsed E + 2*bitsUsed U + e + 1) := by
    rw [Nat.pow_succ,Nat.pow_add 2 _ e,Nat.pow_add 2 (bitsUsed E),Nat.mul_comm 2 (bitsUsed U),
      Nat.pow_mul 2 (bitsUsed U)]
    apply key.trans
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (bitsCover E) (Nat.pow_le_pow_left (bitsCover U) 2)))
  have h := Nat.clog_le_of_le_pow upper
  rwa [Nat.clog_pow _ _ (by decide)] at h

def labelWidth (t k : ℕ) := 2*bitsUsed (2*choices t k)+1

def edgeLoss (t r k : ℕ) : ℕ :=
  let g := labelWidth t k
  2*bitsUsed (price t r g) + (2*g+2*(r+g)+1) + 1

theorem finiteEdges {n t d s r k : ℕ} {a L T : ℝ} {V E : Type} [DecidableEq E]
    (G : Program (Addr n) V E) (full : Bool) (hd : d ≤ n)
    (hl : 2 < L) (ha : L ≤ a)
    (dense : descriptionBits n s < t) (size : t ≤ 2^n) (lo : 0 ≤ T) (hi : T ≤ t)
    (room : t - saved t T + 2*lookupLoss n t d a L + (routePrice n+6:ℝ)*a ≤ s*a)
    (budget : Restricted G r)
    (correct : ∀ y, Accepts G y ↔ ¬ realizable full n s y)
    (rate : 16 * t * (2*T+1) ≤ (k:ℝ)^2) :
    t ≤ bitsUsed G.edges.card + edgeLoss t r k := by
  have count := explicitBound G full hd hl ha (by omega : 0 < t) size lo hi room
    budget correct rate (bitsCover (2*choices t k))
  have h := absorbEasy dense (tableBits full n s) count
  unfold edgeLoss labelWidth
  simp only [Nat.add_assoc] at h ⊢
  exact h

#print axioms bitsCover
#print axioms absorbEasy
#print axioms finiteEdges
end
end CutBounds

