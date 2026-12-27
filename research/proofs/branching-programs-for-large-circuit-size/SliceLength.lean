import BinaryLog

namespace CutBounds
open Real
set_option autoImplicit false
noncomputable section

def sliceLength (n s : ℕ) :=
  if s = 2^n / n then 2^n else descriptionBits n s + s

variable {s n : ℕ}

theorem sizeScale (pos : 0 < n) (low : n^2 ≤ s) (high : s ≤ 2^n/n) :
    0 < s ∧ n ≤ s ∧ scaleOf s + binaryLog n ≤ n ∧ scaleOf s ≤ n := by
  have np : n ≤ s := (Nat.le_self_pow (by decide : 2 ≠ 0) n).trans low
  have sp : 0 < s := pos.trans_le np
  have p : (0:ℝ) < n := by exact_mod_cast pos
  have v : (0:ℝ) < s := by exact_mod_cast sp
  have endpt : (s:ℝ)*n ≤ (2:ℝ)^n := by exact_mod_cast (Nat.le_div_iff_mul_le pos).mp high
  have upper := binaryMono (mul_pos v p) endpt
  rw [binaryProduct v p,binaryPower] at upper
  have b : 0 ≤ binaryLog n :=
    div_nonneg (log_nonneg (by exact_mod_cast pos : (1:ℝ) ≤ n)) lnTwo.le
  exact ⟨sp,np,upper,le_trans (le_add_of_nonneg_right b) upper⟩

theorem codeLength (large : 4 ≤ n) (low : n^2 ≤ s) (a : scaleOf s ≤ n) :
    (s:ℝ)*scaleOf s ≤ descriptionBits n s ∧
    (descriptionBits n s:ℝ) ≤ s*(scaleOf s+14) := by
  have x : 2*n+2 ≤ s := by nlinarith
  have sp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  let z := 2*n+s+2
  have hz : 0 < z := by unfold z;omega
  obtain ⟨l,h⟩ := binaryCeiling z hz
  have lb : scaleOf s ≤ (bitsUsed z:ℝ) :=
    le_trans (binaryMono sp (by exact_mod_cast (show s ≤ z by unfold z;omega))) l
  have ub : (bitsUsed z:ℝ) ≤ scaleOf s + 2 := by
    have e := binaryMono (by exact_mod_cast hz : (0:ℝ)<z)
      (by exact_mod_cast (show z ≤ 2*s by unfold z;omega) : (z:ℝ) ≤ 2*s)
    rw [binaryDouble sp] at e
    change (bitsUsed z:ℝ) ≤ binaryLog s + 2
    linarith
  have extra : (n:ℝ)+7 ≤ 2*s := by exact_mod_cast (show n+7 ≤ 2*s by omega)
  change _ ≤ ((5*(2*s+1)+(s+1)*bitsUsed z : ℕ):ℝ) ∧
    ((5*(2*s+1)+(s+1)*bitsUsed z : ℕ):ℝ) ≤ _
  push_cast
  constructor
  · linarith [mul_le_mul_of_nonneg_left lb sp.le,Nat.cast_nonneg (α := ℝ) (bitsUsed z)]
  · linarith [mul_le_mul_of_nonneg_left ub sp.le]

theorem lastSlice (pos : 0 < n) (low : n^2 ≤ s) (endpoint : s = 2^n/n)
    (large : 16 ≤ n) (ap : 0 < scaleOf s) :
    ((2^n : ℕ):ℝ) ≤ s*(scaleOf s+15+binaryLog (scaleOf s)) := by
  obtain ⟨sp,np,_,_⟩ := sizeScale pos low endpoint.le
  have pn : (0:ℝ) < n := by exact_mod_cast pos
  have ps : (0:ℝ) < s := by exact_mod_cast sp
  have edge : (2:ℝ)^n ≤ n*((s:ℝ)+1) := by
    exact_mod_cast (show 2^n ≤ n*(s+1) by rw [endpoint]; exact (Nat.lt_mul_div_succ _ pos).le)
  have double : (2:ℝ)^n ≤ 2*((s:ℝ)*n) := by
    have one : (1:ℝ) ≤ s := by exact_mod_cast sp
    linarith [mul_le_mul_of_nonneg_left one pn.le]
  have logEdge := binaryMono (by positivity) double
  rw [binaryPower,binaryDouble (mul_pos ps pn),binaryProduct ps pn] at logEdge
  change (n:ℝ) ≤ 1+(scaleOf s + binaryLog n) at logEdge
  have big : (2:ℝ)^4 ≤ n := by norm_num;exact_mod_cast large
  have e := tangentLog 4 big
  norm_num at e
  have n16 : (16:ℝ) ≤ n := by exact_mod_cast large
  have bound : (n:ℝ) ≤ 2*scaleOf s := by linarith
  have u := binaryMono pn bound
  rw [binaryDouble ap] at u
  have tight : (n:ℝ) ≤ scaleOf s+binaryLog (scaleOf s)+2 := by linarith
  push_cast
  linarith [mul_le_mul_of_nonneg_left tight ps.le, (by exact_mod_cast np : (n:ℝ) ≤ s)]

theorem sliceWindow (pos : 0 < n) (low : n^2 ≤ s) (high : s ≤ 2^n/n)
    (large : (2:ℝ)^48 ≤ scaleOf s) :
    descriptionBits n s < sliceLength n s ∧ sliceLength n s ≤ 2^n ∧
    (s:ℝ)*scaleOf s ≤ sliceLength n s ∧
    (sliceLength n s:ℝ) ≤ s*(scaleOf s+15+binaryLog (scaleOf s)) := by
  obtain ⟨sp,_,size,an⟩ := sizeScale pos low high
  have atLeast : (2:ℝ)^15 ≤ n := le_trans
    (by norm_num : (2:ℝ)^15 ≤ (2:ℝ)^48) (large.trans an)
  have n16 : 16 ≤ n := by
    exact_mod_cast (le_trans (by norm_num : (16:ℝ) ≤ 2^15) atLeast)
  have hp : (0:ℝ) < scaleOf s := lt_of_lt_of_le (by positivity) large
  have logN := binaryMono (by positivity) atLeast
  rw [binaryPower] at logN
  norm_num at logN
  have spend : scaleOf s+15 ≤ n := by linarith
  obtain ⟨base,cost⟩ := codeLength (by omega) low an
  have sc := Nat.cast_nonneg (α := ℝ) s
  have small : descriptionBits n s + s ≤ 2^n := by
    apply le_trans _ ((Nat.le_div_iff_mul_le pos).mp high)
    have h : (descriptionBits n s:ℝ)+s ≤ s*(n:ℝ) := by
      linarith [mul_le_mul_of_nonneg_left spend sc]
    exact_mod_cast h
  have both : descriptionBits n s < sliceLength n s ∧ sliceLength n s ≤ 2^n := by
    unfold sliceLength
    split <;> omega
  have more : (descriptionBits n s:ℝ) ≤ sliceLength n s := by exact_mod_cast both.1.le
  refine ⟨both.1,both.2,base.trans more,?_⟩
  unfold sliceLength
  split
  · rename_i h
    exact lastSlice pos low h n16 hp
  have b : 0 ≤ binaryLog (scaleOf s) := div_nonneg
    (log_nonneg ((by norm_num : (1:ℝ) ≤ 2^48).trans large)) lnTwo.le
  rw [Nat.cast_add]
  linarith [mul_nonneg sc b]

#print axioms sizeScale
#print axioms codeLength
#print axioms lastSlice
#print axioms sliceWindow
end
end CutBounds

