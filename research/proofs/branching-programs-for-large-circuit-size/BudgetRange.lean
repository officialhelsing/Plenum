import SliceLength
import Columns

namespace CutBounds
open Real
set_option autoImplicit false
noncomputable section

def admissible (n s : ℕ) := 0 < n ∧ n^2 ≤ s ∧ s ≤ 2^n/n
def mainTerm (s : ℕ) : ℝ := s * scaleOf s

variable {n s : ℕ}

theorem fullRoom (bounds : admissible n s) (large : (2:ℝ)^48 ≤ scaleOf s) :
    columnWidth (scaleOf s) ≤ n ∧ 2 < partLimit (scaleOf s) ∧
    partLimit (scaleOf s) ≤ scaleOf s ∧
    descriptionBits n s < sliceLength n s ∧ sliceLength n s ≤ 2^n ∧
    sliceLength n s - saved (sliceLength n s) (cutoffAt (sliceLength n s) s) +
      2*lookupLoss n (sliceLength n s) (columnWidth (scaleOf s)) (scaleOf s)
        (partLimit (scaleOf s)) + (routePrice n+6:ℝ)*scaleOf s ≤ mainTerm s := by
  obtain ⟨pos,low,high⟩ := bounds
  obtain ⟨sp,_,_,an⟩ := sizeScale pos low high
  obtain ⟨dense,cap,base,fit⟩ := sliceWindow pos low high large
  obtain ⟨b,small⟩ := tameLog large
  obtain ⟨d,c1,c2⟩ := columnEstimates large
  obtain ⟨poly,power⟩ := scaleCharges sp large
  have grow : 64 ≤ scaleOf s := (by norm_num : (64:ℝ) ≤ 2^48).trans large
  have price : 2 < partLimit (scaleOf s) := by unfold partLimit; linarith
  have cost : partLimit (scaleOf s) ≤ scaleOf s := by unfold partLimit; linarith
  have width : scaleOf s*(n:ℝ) ≤ s := calc
    _ ≤ (n:ℝ)*n := mul_le_mul_of_nonneg_right an (by positivity)
    _ ≤ _ := by rw [← sq];exact_mod_cast low
  exact ⟨Nat.cast_le.mp (d.trans an),price,cost,dense,cap,
    roomTest sp (by linarith) b (by linarith) (by linarith) width poly base fit c1 c2
      power.le (payCut large)⟩

theorem sliceComparison (bounds : admissible n s) (large : (2:ℝ)^48 ≤ scaleOf s) :
    s ≤ sliceLength n s ∧ 0 < mainTerm s ∧
    mainTerm s ≤ sliceLength n s ∧ (sliceLength n s:ℝ) ≤ 2*mainTerm s := by
  obtain ⟨pos,low,high⟩ := bounds
  obtain ⟨sp,_,_,_⟩ := sizeScale pos low high
  obtain ⟨_,_,base,fit⟩ := sliceWindow pos low high large
  have grow : 64 ≤ scaleOf s := (by norm_num : (64:ℝ) ≤ 2^48).trans large
  have one : 1 ≤ scaleOf s := by linarith
  have more : (s:ℝ) ≤ mainTerm s := le_mul_of_one_le_right (by positivity) one
  have u := (tameLog large).2
  have spare : scaleOf s+15+binaryLog (scaleOf s) ≤ 2*scaleOf s := by linarith
  refine ⟨Nat.cast_le.mp (more.trans base), lt_of_lt_of_le (by positivity : (0:ℝ)<s) more,
    base,fit.trans ?_⟩
  unfold mainTerm
  linarith [mul_le_mul_of_nonneg_left spare (Nat.cast_nonneg (α := ℝ) s)]

#print axioms fullRoom
#print axioms sliceComparison
end
end CutBounds

