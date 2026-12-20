import TwoPaths
namespace Avoidance.UnitTotals
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.LongDelay PowerSeries
open Boundary.TwoEnds Exchange.Fork
noncomputable section
variable {k n p q : ℕ} {f g : Series}
set_option maxHeartbeats 850000

/-- Read coefficients through n as digits from most to least significant. -/
def geo (x : ℤ) : Series := PowerSeries.mk fun i => x^i
def readAt (x : ℤ) (n : ℕ) (f : Series) := coeff n (f * geo x)

theorem formula (x : ℤ) (n : ℕ) (f : Series) :
    readAt x n f = ∑ i ∈ Finset.range (n+1), coeff i f * x^(n-i) := by
  rw [readAt,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j (geo x))]
  simp only [geo,coeff_mk]

theorem extend (x : ℤ) (hg : High (q+1) g) (qn : q≤n) :
    readAt x n g = readAt x q g * x^(n-q) := by
  induction n,qn using Nat.le_induction with
  | base => simp
  | succ n le ih =>
    have step : readAt x (n+1) g = readAt x n g * x := by
      rw [formula,formula,Finset.sum_range_succ,hg (n+1) (by omega),zero_mul,add_zero,
        Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have := Finset.mem_range.mp hi
      rw [show n+1-i=n-i+1 by omega,pow_succ,mul_assoc]
    rw [step,ih,show n+1-q=n-q+1 by omega,pow_succ,mul_assoc]

theorem product_at (x : ℤ) (hf : High (p+1) f) (hg : High (q+1) g) :
    readAt x (p+q) (f*g) = readAt x p f * readAt x q g := by
  rw [readAt,mul_assoc,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j (g*geo x)),formula x p f,Finset.sum_mul]
  let z := fun i => coeff i f * coeff (p+q-i) (g*geo x)
  have drop : ∑ i ∈ Finset.range (p+1), z i =
      ∑ i ∈ Finset.range (p+q).succ, z i := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ h
    rw [Finset.mem_range] at h
    unfold z
    rw [hf i (by omega),zero_mul]
  rw [← drop]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  change coeff i f * readAt x (p+q-i) g = _
  rw [extend x hg (by omega : q≤p+q-i),show p+q-i-q=p-i by omega]
  ring

theorem sub_at (x : ℤ) (n : ℕ) (f g : Series) :
    readAt x n (f-g)=readAt x n f-readAt x n g := by
  rw [readAt,sub_mul,map_sub];rfl

theorem add_at (x : ℤ) (n : ℕ) (f g : Series) :
    readAt x n (f+g)=readAt x n f+readAt x n g := by
  rw [readAt,add_mul,map_add];rfl

variable (u v : Dict k)
def denom (x : ℤ) (u : Dict k) := readAt x (2*k) (Det u)
def numer (x : ℤ) (u : Dict k) := readAt x k (Contrast.S u)

theorem cross_at (hk : 0<k) (pre : ∀ n<4*k, A u n=A v n) (x : ℤ) :
    denom x u*numer x v - denom x v*numer x u = defect u v * x := by
  have e := congrArg (readAt x (3*k)) (lone u v hk pre)
  have right : readAt x (3*k) (Z^(3*k-1)*PowerSeries.C (4*defect u v)) =
      4*defect u v*x := by
    rw [readAt,mul_assoc,coeff_X_pow_mul',if_pos (by omega),
        show 3*k-(3*k-1)=1 by omega,coeff_C_mul,geo,coeff_mk,pow_one]
  rw [right,Contrast.R,show (4:Series)=2+2 by norm_num,add_mul,two_mul,add_at,add_at,
      sub_at,show 3*k=2*k+k by omega,product_at x (det_high u) (all_high v).2.2.2,
      product_at x (det_high v) (all_high u).2.2.2] at e
  unfold denom numer
  rw [mul_assoc] at e
  omega

#print axioms product_at
#print axioms cross_at
end
end Avoidance.UnitTotals
