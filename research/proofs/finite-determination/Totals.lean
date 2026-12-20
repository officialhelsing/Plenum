import Evaluate
namespace Avoidance.UnitTotals
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.LongDelay PowerSeries
open Boundary.TwoEnds Exchange.Fork
noncomputable section
variable {k n p q : ℕ} {f g : Series}
set_option maxHeartbeats 850000

variable (u v : Dict k)

theorem divisor (hk : 3≤k) (pre : ∀ n<4*k,A u n=A v n)
    (diff : ¬∀ n,A u n=A v n) (x d : ℤ)
    (hd : d ∣ denom x u) (hs : d ∣ numer x u) : d ∣ x := by
  have e : d ∣ denom x u*numer x v-denom x v*numer x u :=
    dvd_sub (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_right hs _)
  rw [cross_at u v (by omega) pre] at e
  have a := Atlas.unit_gap u v hk pre
  rw [last_value u v (by omega) pre] at a
  have b : defect u v ≠ 0 := fun eq => diff ((all_iff u v (by omega) pre).mpr eq)
  rcases show defect u v=1 ∨ defect u v= -1 by omega with pos|neg
  · rwa [pos,one_mul] at e
  rwa [neg,neg_one_mul,dvd_neg] at e

theorem criterion (hk : 3≤k) (pre : ∀ n<4*k,A u n=A v n)
    (x d : ℤ) (hd : d ∣ denom x u) (hs : d ∣ numer x u)
    (miss : ¬ d ∣ x) : ∀ n,A u n=A v n := by
  by_contra neg
  exact miss (divisor u v hk pre neg x d hd hs)

theorem entries (x : ℤ) :
    denom x u = readAt x k (a u)*readAt x k (Contrast.d u) -
      readAt x k (b u)*readAt x k (c u) ∧
    numer x u = readAt x k (a u)+readAt x k (Contrast.d u) -
      readAt x k (b u)-readAt x k (c u) := by
  have high (p q : Word) (hp : p.length=k+1) (nq : q≠[]) :
      High (k+1) (corr p q) := fun i hi => (corr_cap k p q hp nq).above i hi
  constructor
  · unfold denom Det determinant a b c Contrast.d
    rw [show 2*k=k+k by omega,sub_at,
      product_at x (high _ _ u.hp (nonempty_p u)) (high _ _ u.hq (nonempty_q u)),
      product_at x (high _ _ u.hp (nonempty_q u)) (high _ _ u.hq (nonempty_p u))]
  unfold numer Contrast.S signedSum a b c Contrast.d
  rw [sub_at,sub_at,add_at]

def equal_side (x : ℤ) (u : Dict k) :=
  readAt x k (a u)=readAt x k (b u) ∨ readAt x k (a u)=readAt x k (c u) ∨
  readAt x k (Contrast.d u)=readAt x k (b u) ∨ readAt x k (Contrast.d u)=readAt x k (c u)

theorem side (hk : 3≤k) (pre : ∀ n<4*k,A u n=A v n) (diff : ¬∀ n,A u n=A v n)
    (x : ℤ) (tie : equal_side x u) : numer x u ∣ x := by
  apply divisor u v hk pre diff x (numer x u) _ (dvd_refl _)
  obtain ⟨de,se⟩ := entries u x
  rw [de,se]
  rcases tie with e|e|e|e
  · exact ⟨readAt x k (b u),by rw [e];ring⟩
  · exact ⟨readAt x k (c u),by rw [e];ring⟩
  · exact ⟨readAt x k (b u),by rw [e];ring⟩
  exact ⟨readAt x k (c u),by rw [e];ring⟩

def count (k : ℕ) (f : Series) := ∑ i ∈ Finset.range (k+1), coeff i f

theorem tally (n : ℕ) (f : Series) : readAt 1 n f=count n f := by
  simp only [formula,one_pow,mul_one,count]

/-- Total forward and both self totals coincide. The remaining
reverse total must be one away in a genuinely differing continuation. -/
theorem one_away (hk : 3≤k) (pre : ∀ n<4*k,A u n=A v n) (diff : ¬∀ n,A u n=A v n)
    (fst : count k (a u)=count k (b u)) (snd : count k (Contrast.d u)=count k (b u)) :
    count k (c u)=count k (b u)+1 ∨ count k (c u)+1=count k (b u) := by
  have tie : equal_side 1 u := .inl (by rwa [tally,tally])
  obtain ⟨q,eq⟩ := side u v hk pre diff 1 tie
  have w := Int.eq_one_or_neg_one_of_mul_eq_one eq.symm
  have s := (entries u 1).2
  simp only [tally] at s
  omega

#print axioms divisor
#print axioms criterion
#print axioms side
#print axioms one_away
#print Avoidance.Contrast.A
#print Avoidance.LongDelay.literal
#print Avoidance.Overlap.Safe
#print denom
#print numer
#print count
#print equal_side
#check formula
#check cross_at
#check criterion
#check one_away
end
end Avoidance.UnitTotals
