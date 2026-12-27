import SparseChoices

namespace CutBounds
open Filter Topology
set_option autoImplicit false
noncomputable section

variable {t u v : ℕ → ℕ}

theorem minorAdd (a : minor t u) (b : minor t v) :
    minor t (fun i => u i+v i) := by
  unfold minor at *
  simpa only [Nat.cast_add,add_div,add_zero] using a.add b

theorem minorScale (c : ℕ) (a : minor t u) : minor t (fun i => c*u i) := by
  unfold minor at *
  simpa only [Nat.cast_mul,mul_div_assoc,mul_zero] using a.const_mul (c:ℝ)

theorem minorLe (a : minor t v) (le : ∀ i, u i ≤ v i) : minor t u := by
  unfold minor at *
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a
    (Eventually.of_forall (fun i => by positivity)) (Eventually.of_forall ?_)
  intro i
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le i)) (by positivity)

theorem minorConst (inf : Tendsto t atTop atTop) (c : ℕ) : minor t (fun _ => c) := by
  have ht : Tendsto (fun i => (t i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp inf
  exact ht.const_div_atTop (c:ℝ)

theorem sumBits (x y : ℕ) : bitsUsed (x*y) ≤ bitsUsed x + bitsUsed y := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (bitsCover x) (bitsCover y)

theorem minorProduct (a : minor t (fun i => bitsUsed (u i)))
    (b : minor t (fun i => bitsUsed (v i))) :
    minor t (fun i => bitsUsed (u i*v i)) :=
  minorLe (minorAdd a b) (fun i => sumBits (u i) (v i))

theorem smallLabels (inf : Tendsto t atTop atTop) (hk : minor t u) :
    minor t (fun i => labelWidth (t i) (u i)) := by
  have b := sublinearChoices inf hk
  have d := minorProduct (u := fun _ => 2) (minorConst inf (bitsUsed 2)) b
  exact minorAdd (minorScale 2 d) (minorConst inf 1)

theorem smallClasses (inf : Tendsto t atTop atTop) (hr : minor t u) (hg : minor t v) :
    minor t (fun i => bitsUsed (price (t i) (u i) (v i))) := by
  have e : minor t (fun i => bitsUsed (2^(2*u i+v i))) := by
    simp only [bitsUsed,Nat.clog_pow 2 _ (by decide)]
    exact minorAdd (minorScale 2 hr) hg
  exact minorProduct (minorProduct e (sublinearChoices inf (minorAdd hr hg)))
    (sublinearChoices inf hr)

theorem sublinearLoss (inf : Tendsto t atTop atTop) (hr : minor t u) (hk : minor t v) :
    minor t (fun i => edgeLoss (t i) (u i) (v i)) := by
  have g := smallLabels inf hk
  have c := smallClasses inf hr g
  have single := minorConst inf 1
  exact minorAdd (minorAdd (minorScale 2 c)
    (minorAdd (minorAdd (minorScale 2 g) (minorScale 2 (minorAdd hr g))) single)) single

#print axioms minorAdd
#print axioms minorScale
#print axioms minorLe
#print axioms minorConst
#print axioms sumBits
#print axioms minorProduct
#print axioms smallLabels
#print axioms smallClasses
#print axioms sublinearLoss
end
end CutBounds

