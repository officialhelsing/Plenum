import OnlyRival
import UnitGap

namespace Exchange.Fork
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Avoidance.LongDelay Boundary.TwoEnds
noncomputable section
variable {k h i r j t N : ℕ} (u v : Dict k) {B Y : Series}
set_option maxHeartbeats 1100000

/-- Any split forces a unit residual after primitive normalization. -/
theorem whole_direction (hk : 3≤k) (pre : Shared u v) (diff : ¬Identical u v)
    (test : Test k B Y) (sol : fits u B Y) :
    (∀ i, weight u B Y ∣ coeff i B) ∧ (∀ i, weight u B Y ∣ coeff i Y) := by
  have bound := Atlas.unit_gap u v hk pre
  rw [last_value u v (by omega) pre] at bound
  have ne := mt (all_iff u v (by omega) pre).mpr diff
  have rel := direction u v (by omega) pre test sol
  have det := det_direction u v (by omega) pre test sol
  have step (x y : ℤ) (e : -weight u B Y * x = defect u v * y) :
      weight u B Y ∣ y := by
    rcases (show defect u v=1 ∨ defect u v= -1 by omega) with p|p
    · rw [p,one_mul] at e
      exact ⟨-x,by rw [← e];ring⟩
    · rw [p,neg_one_mul] at e
      exact ⟨x,by linarith only [e]⟩
  exact ⟨fun i => step _ _ (rel i),fun i => step _ _ (det i)⟩

theorem unit_price (hk : 3≤k) (pre : Shared u v) (diff : ¬Identical u v)
    (test : Test k B Y) (sol : fits u B Y) (lo : Low t B) (nz : coeff t B ≠ 0) :
    coeff t B = 2 * weight u B Y ∨ coeff t B = -2 * weight u B Y := by
  have bound := Atlas.unit_gap u v hk pre
  have ne := mt (all_iff u v (by omega) pre).mpr diff
  have rel := gap_size u v (by omega) pre diff test sol lo nz
  rw [last_value u v (by omega) pre] at bound rel
  rcases (show defect u v=1 ∨ defect u v= -1 by omega) with p|p <;>
    rw [p] at rel <;> omega

theorem primitive_weight (hk : 3≤k) (pre : Shared u v) (diff : ¬Identical u v)
    (test : Test k B Y) (sol : fits u B Y)
    (primitive : ∀ z : ℤ, (∀ i, z ∣ coeff i B) → (∀ i, z ∣ coeff i Y) → z=1 ∨ z= -1) :
    weight u B Y = 1 ∨ weight u B Y = -1 := by
  obtain ⟨b,y⟩ := whole_direction u v hk pre diff test sol
  exact primitive _ b y

#print axioms whole_direction
#print axioms unit_price
#print axioms primitive_weight
end
end Exchange.Fork
