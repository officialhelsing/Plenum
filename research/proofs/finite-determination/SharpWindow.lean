import FiveLetters
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l p L J : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1900000
open scoped Classical
open Exchange.Traces Avoidance.ReturnGap.Fringe
namespace Sharp

theorem smallEval :
    R smallU smallV = 4*(Z^6*(1-Z-Z^2-Z^5)) ∧
    statistic smallU-statistic smallV=Z^7*(Z-2) := by
  obtain ⟨a,b⟩ := smallRaw
  obtain ⟨c,d⟩ := smallCuts
  have p₁ : poly (fun i => i≤4)=1+Z+Z^2+Z^3+Z^4 := by
    ext i
    simp only [poly,coeff_mk,map_add,coeff_one,Z,coeff_X_pow,coeff_X]
    split_ifs <;> first | contradiction | omega
  have p₂ : poly noneAt=0 := by ext i;simp [poly,noneAt]
  have p₃ : poly (fun i => i=0 ∨ i=3 ∨ i=4)=1+Z^3+Z^4 := by
    ext i;simp only [poly,coeff_mk,map_add,coeff_one,Z,coeff_X_pow];split_ifs <;> omega
  have p₄ : poly (fun i => i=0 ∨ i=4)=1+Z^4 := by
    ext i;simp only [poly,coeff_mk,map_add,coeff_one,Z,coeff_X_pow];split_ifs <;> omega
  have p₅ : poly (fun i => i=1 ∨ i=4)=Z+Z^4 := by
    ext i;simp only [poly,coeff_mk,map_add,Z,coeff_X_pow,coeff_X];split_ifs <;> omega
  have p₆ : poly (fun i => i=0 ∨ i=3)=1+Z^3 := by
    ext i;simp only [poly,coeff_mk,map_add,coeff_one,Z,coeff_X_pow];split_ifs <;> omega
  have p₇ : poly (fun i => i=1)=Z := by
    ext i;simp only [poly,coeff_mk,Z,coeff_X];split_ifs <;> omega
  have p₈ : poly (fun i => i=3 ∨ i=4)=Z^3+Z^4 := by
    ext i;simp only [poly,coeff_mk,map_add,Z,coeff_X_pow];split_ifs <;> omega
  have p₉ : poly (fun i => i=4)=Z^4 := by
    ext i;simp only [poly,coeff_mk,Z,coeff_X_pow];split_ifs <;> omega
  have p₀ : poly (fun i => i=3)=Z^3 := by
    ext i;simp only [poly,coeff_mk,Z,coeff_X_pow];split_ifs <;> omega
  rw [getStat a c,getStat b d]
  simp only [Contrast.R,Det,determinant,Contrast.S,signedSum,
    rawPol a.aa,rawPol a.bb,rawPol a.cc,rawPol a.dd,rawPol b.aa,rawPol b.bb,rawPol b.cc,rawPol b.dd,
    p₁,p₂,p₃,p₄,p₅,p₆,p₇,p₈,p₉,p₀]
  constructor <;> ring

theorem small : Witness smallU smallV 1 := by
  obtain ⟨a,b⟩ := smallCuts
  obtain ⟨r,s⟩ := smallEval
  have e := delay smallU smallV 6 (1-Z-Z^2-Z^5) (by simp [Z]) r
  refine ⟨fun _ _ _ _ i p t => by omega,fun _ _ _ _ i p t => by omega,
    ⟨_,_,.inl rfl,.inl rfl,(a.aa 1).mpr rfl⟩,
    ⟨_,_,.inl rfl,.inr rfl,(b.bb 1).mpr rfl⟩,?_,e.1,e.2⟩
  intro i fit
  have y := congrArg (coeff i) s
  rw [map_sub,Z,coeff_X_pow_mul',if_neg (by omega)] at y
  exact sub_eq_zero.mp y

/-- Each spacing admits a genuine counterexample at the first excluded length. -/
theorem sharp (h : ℕ) (pos : 0<h) :
    ∃ k, 3≤k ∧ h≤k ∧ (h=1 → k+1=5) ∧ (2≤h → k+1=3*h) ∧
      ∃ u v : Dict k, Witness u v h := by
  by_cases big : 2≤h
  · exact ⟨3*h-1,by omega,by omega,by omega,by omega,_,_,all_large h big⟩
  rw [show h=1 by omega]
  exact ⟨4,by decide,by decide,by decide,by decide,_,_,small⟩

#print Witness
#check read_beyond
#check sharp
#print axioms smallEval
#print axioms small
#print axioms sharp

end Sharp
end
end Exchange.Reentry

