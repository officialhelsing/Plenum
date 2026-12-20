import EqualPopulation
import UpperDelay
import Combined

namespace Boundary.TwoEnds
open Avoidance
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.LongDelay Avoidance.Contrast PowerSeries
noncomputable section

theorem peak {s t : Series} {i j : ℕ} {x y : ℤ}
    (a : Cap s i x) (b : Cap t j y) : Cap (s*t) (i+j) (x*y) := by
  constructor
  · intro n hn
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨p,q⟩ h
    have eq : p+q=n := Finset.mem_antidiagonal.mp h
    by_cases hp : i < p
    · simp [a.above p hp]
    · simp [b.above q (by omega)]
  · rw [coeff_mul, Finset.sum_eq_single (i,j)]
    · simp [a.top,b.top]
    · rintro ⟨p,q⟩ h ne
      have eq : p+q=i+j := Finset.mem_antidiagonal.mp h
      by_cases hp : i < p
      · simp [a.above p hp]
      · have hq : j < q := by
          by_contra! e
          exact ne (Prod.ext (by simp; omega) (by simp; omega))
        simp [b.above q hq]
    · simp

private theorem next {s t : Series} {i j : ℕ} {x y : ℤ} (hi : 0 < i) (hj : 0 < j)
    (a : Cap s i x) (b : Cap t j y) :
    coeff (i+j-1) (s*t) = coeff (i-1) s * y + x * coeff (j-1) t := by
  let F : Finset (ℕ × ℕ) := {(i-1,j),(i,j-1)}
  have sub : F ⊆ Finset.antidiagonal (i+j-1) := by
    intro z hz
    simp [F] at hz
    rcases hz with rfl|rfl <;> rw [Finset.mem_antidiagonal] <;> simp <;> omega
  rw [coeff_mul,← Finset.sum_subset sub]
  · have dif : i-1 ≠ i := by omega
    simp [F,dif,a.top,b.top]
  · rintro ⟨p,q⟩ h ne
    have eq : p+q=i+j-1 := Finset.mem_antidiagonal.mp h
    simp [F] at ne
    by_cases hp : i < p
    · simp [a.above p hp]
    · simp [b.above q (by omega)]

variable {k : ℕ} (u v : Dict k)

def orientation := edge u.p u.p * edge u.q u.q - edge u.p u.q * edge u.q u.p

def penultimate :=
  coeff (k-1) (a u) * edge u.q u.q + edge u.p u.p * coeff (k-1) (d u) -
  (coeff (k-1) (b u) * edge u.q u.p + edge u.p u.q * coeff (k-1) (c u))

def marker := 2 * penultimate u - coeff (k-1) (Contrast.S u)

theorem capD : Cap (Det u) (2*k) (orientation u) := by
  have ad := peak (corr_cap k _ _ u.hp (nonempty_p u)) (corr_cap k _ _ u.hq (nonempty_q u))
  have bc := peak (corr_cap k _ _ u.hp (nonempty_q u)) (corr_cap k _ _ u.hq (nonempty_p u))
  rw [two_mul]
  constructor
  · intro n hn
    simp [Det,determinant,ad.above n hn,bc.above n hn]
  · simp [Det,determinant,orientation,ad.top,bc.top]

theorem capS : Cap (Contrast.S u) k (2 * orientation u) := by
  refine ⟨fun i hi => (all_high u).2.2.2 i hi,?_⟩
  simp only [Contrast.S,signedSum,map_sub,map_add,
    (corr_cap k _ _ u.hp (nonempty_p u)).top,(corr_cap k _ _ u.hq (nonempty_q u)).top,
    (corr_cap k _ _ u.hp (nonempty_q u)).top,(corr_cap k _ _ u.hq (nonempty_p u)).top,
    orientation,edge]
  cases u.p.getLastD false <;> cases u.q.getLastD false <;>
    cases u.p.headD false <;> cases u.q.headD false <;> decide

theorem nextD (hk : 0 < k) : coeff (2*k-1) (Det u) = penultimate u := by
  have ad := next hk hk (corr_cap k _ _ u.hp (nonempty_p u)) (corr_cap k _ _ u.hq (nonempty_q u))
  have bc := next hk hk (corr_cap k _ _ u.hp (nonempty_q u)) (corr_cap k _ _ u.hq (nonempty_p u))
  rw [two_mul,Det,determinant,map_sub,ad,bc]
  rfl

def defect := marker u * orientation v - marker v * orientation u

theorem last_cross (hk : 0 < k) : coeff (3*k-1) (R u v) = 4 * defect u v := by
  have ad := next (by omega : 0 < 2*k) hk (capD u) (capS v)
  have bc := next (by omega : 0 < 2*k) hk (capD v) (capS u)
  rw [show 3*k=2*k+k by omega,Contrast.R,show (4:Series) = 1+1+1+1 by norm_num]
  simp only [add_mul,one_mul,map_add,map_sub,ad,bc,nextD u hk,nextD v hk,defect,marker]
  ring

/-- When all earlier counts agree, the only remaining coefficient is a
    signed determinant of two functions of the length-one and length-two matches. -/
theorem last_value (hk : 0 < k) (agree : ∀ n < 4*k, A u n = A v n) :
    (A u (4*k) : ℤ) - A v (4*k) = defect u v := by
  have low : Low (4*k) (F u - F v) := by
    intro i hi
    rw [map_sub,coeff_F,coeff_F,agree i hi,sub_self]
  have initial : Low 0 (4 * (Q u * Q v)) := fun i hi => by omega
  have e := leading initial low
  rw [zero_add,cross_identity,coeff_X_pow_mul',if_pos (by omega),
    show 4*k-(k+1)=3*k-1 by omega,last_cross u v hk,
    coeff_zero_eq_constantCoeff_apply,map_sub,coeff_F,coeff_F] at e
  simp only [map_mul,map_ofNat,start_Q,mul_one] at e
  omega

theorem all_iff (hk : 0 < k) (agree : ∀ n < 4*k, A u n = A v n) :
    (∀ n, A u n = A v n) ↔ defect u v = 0 := by
  have h := last_value u v hk agree
  constructor
  · intro same
    rw [same] at h
    omega
  · intro eq
    apply Avoidance.UpperDelay.finite_cutoff k u.p u.q v.p v.q u.hp u.hq v.hp v.hq u.ne v.ne
    intro n hn
    change A u n = A v n
    rcases lt_or_eq_of_le hn with lt|rfl
    · exact agree n lt
    · omega

#print axioms capD
#print axioms capS
#print axioms nextD
#print axioms last_cross
#print axioms last_value
#print axioms all_iff
end
end Boundary.TwoEnds
