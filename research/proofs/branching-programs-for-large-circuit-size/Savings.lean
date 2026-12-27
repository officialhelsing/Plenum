import BitPrice
import Packed

namespace CutBounds
open Real Finset
set_option autoImplicit false
noncomputable section

def saved (t : ℕ) (T : ℝ) := T^2/(4*t*log 2)
def twoPrices (t : ℕ) (T p : ℝ) :=
  p = (1-T/(2*t))/2 ∨ p = (1+T/(2*t))/2

theorem gainAtBias {m t : ℕ} {T : ℝ} (ht : 0 < t) (lo : 0 ≤ T) (hi : T ≤ t)
    (hm : 2*m ≤ t) (f : ℕ → Bool) (signal : T ≤ drift m f ∨ drift m f ≤ -T) :
    ∃ p : ℝ, twoPrices t T p ∧ 1/4 ≤ p ∧ p ≤ 3/4 ∧
      lengthBits m f p + saved t T ≤ (m:ℝ) := by
  let a : ℝ := T/(2*t)
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have ha : 0 ≤ a := div_nonneg lo (by positivity)
  have small : a ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 2*(t:ℝ))).mpr (by linarith)
  have eq : T = 2*t*a := (mul_div_cancel₀ T (by positivity : (2:ℝ)*t ≠ 0)).symm
  have hs : saved t T * log 2 = t*a^2 := by
    unfold saved a
    have lh := lnTwo
    field_simp
    ring
  have hm' : (2:ℝ)*m ≤ t := by exact_mod_cast hm
  have loss := mul_le_mul_of_nonneg_right hm' (sq_nonneg a)
  rcases signal with pos | neg
  · refine ⟨(1-a)/2,Or.inl rfl,by linarith,by linarith,?_⟩
    have b := biasedLength m f (by linarith : -(1/2) ≤ a) small
    have hit := mul_le_mul_of_nonneg_left pos ha
    rw [eq] at hit
    apply le_of_mul_le_mul_right _ lnTwo
    rw [add_mul,hs]
    linarith
  · refine ⟨(1- -a)/2,Or.inr (by rw [sub_neg_eq_add]),by linarith,by linarith,?_⟩
    have b := biasedLength m f (by linarith : -(1/2) ≤ -a) (by linarith)
    have hit := mul_le_mul_of_nonneg_left neg ha
    rw [eq] at hit
    apply le_of_mul_le_mul_right _ lnTwo
    rw [add_mul,hs]
    linarith

def listCost (t c : ℕ) (x : LetterSet) (p : ℝ) :=
  lengthBits (t-rightCount t c) (keepBits t c x) (1/2) +
  lengthBits (rightCount t c) (xorBits c x) p

theorem compressHalf {t : ℕ} {T : ℝ} (ht : 0 < t) (lo : 0 ≤ T) (hi : T ≤ t)
    (x : LetterSet) (c : ℕ)
    (signal : T ≤ halfScore t c x ∨ halfScore t c x ≤ -T) :
    ∃ p : ℝ, twoPrices t T p ∧ 1/4 ≤ p ∧ p ≤ 3/4 ∧
      listCost t c x p + saved t T ≤ (t:ℝ) := by
  have hm := halves t c
  rw [halfByOffset] at signal
  obtain ⟨p,tw,l,u,h⟩ := gainAtBias ht lo hi hm (xorBits c x) signal
  refine ⟨p,tw,l,u,?_⟩
  unfold listCost
  rw [fairLength,Nat.cast_sub (show rightCount t c ≤ t by omega)]
  linarith

theorem compressTable {t : ℕ} {T : ℝ} (ht : 0 < t) (lo : 0 ≤ T) (hi : T ≤ t)
    (x : LetterSet) (c : ℕ)
    (large : ¬ (-(2*T+1) ≤ score t c x ∧ score t c x ≤ 2*T+1)) :
    ∃ p : ℝ, twoPrices t T p ∧ 1/4 ≤ p ∧ p ≤ 3/4 ∧
      listCost t c x p + saved t T ≤ (t:ℝ) ∧
      unpackBits t c (zeroPad (t-rightCount t c) (keepBits t c x))
        (zeroPad (rightCount t c) (xorBits c x)) = zeroPad t (atBit x) := by
  have h : T ≤ halfScore t c x ∨ halfScore t c x ≤ -T := by
    obtain ⟨l,u⟩ := scoreSplit t c x
    by_contra! bad
    apply large
    constructor <;> linarith
  obtain ⟨p,tw,l,u,b⟩ := compressHalf ht lo hi x c h
  exact ⟨p,tw,l,u,b,decodeTable t c x⟩

#print axioms gainAtBias
#print axioms compressHalf
#print axioms compressTable
end
end CutBounds

