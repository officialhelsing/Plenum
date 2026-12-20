import CutSeries
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1800000
open scoped Classical


theorem transform (u : Dict k) :
    Low (k+1) (Det u * (2-total u) - Contrast.S u) := by
  have hp : Member u u.p := .inl rfl
  have hq : Member u u.q := .inr rfl
  have aa := recurrence hp hp
  have bb := recurrence hp hq
  have cc := recurrence hq hp
  have dd := recurrence hq hq
  simp only [ite_true,if_neg u.ne,if_neg (Ne.symm u.ne)] at aa bb cc dd
  convert plus ((plus aa cc).right (d u-b u)) ((plus bb dd).right (a u-c u)) using 1
  simp only [total,Det,determinant,Contrast.S,signedSum,a,b,c,d]
  ring

theorem cross (u v : Dict k) {l : ℕ} (le : l≤k+1) :
    Low l (Det u*(Contrast.S u-Contrast.S v)-Contrast.S u*(Det u-Det v)) ↔
    Low l (total u - total v) := by
  have low : Low l (Det u * (2-total u) - Contrast.S u) :=
    fun i hi => transform u i (by omega)
  have low' : Low l (Det v * (2-total v) - Contrast.S v) :=
    fun i hi => transform v i (by omega)
  have w := (low'.right (Det u)).sub (low.right (Det v))
  constructor
  · intro g
    apply cancel_low (a:=Det u) (by rw [←coeff_zero_eq_constantCoeff_apply,det_origin];decide)
    apply cancel_low (a:=Det v) (by rw [←coeff_zero_eq_constantCoeff_apply,det_origin];decide)
    convert w.sub g using 1
    ring
  · intro p
    convert w.sub ((p.right (Det u)).right (Det v)) using 1
    ring

theorem observed (u v : Dict k) (le : l≤k+1) :
    (∀ n < k+1+l, A u n=A v n) ↔
    (∀ i < l, coeff i (total u)=coeff i (total v)) := by
  rw [read_cross u v l]
  have eq : R u v = -4*(Det u*(Contrast.S u-Contrast.S v)-Contrast.S u*(Det u-Det v)) := by
    unfold Contrast.R;ring
  have tr : Low l (R u v) ↔ Low l (total u-total v) := by
    rw [←cross u v le]
    constructor <;> intro p i hi <;> specialize p i hi <;>
      simp only [eq,neg_mul,show (4:Series) = 2+2 by norm_num,add_mul,two_mul,map_neg,map_add,map_add]
        at * <;> omega
  rw [tr]
  simp only [Low,map_sub,sub_eq_zero]

theorem presence (u : Dict k) :
    0<coeff i (total u) ↔ ∃ x y, Member u x ∧ Member u y ∧ Direct u x y i := by
  simp only [total,directSeries,map_add,coeff_mk]
  have hp : Member u u.p := .inl rfl
  have hq : Member u u.q := .inr rfl
  constructor
  · intro pos
    by_contra no
    rw [if_neg (fun h => no ⟨_,_,hp,hp,h⟩),if_neg (fun h => no ⟨_,_,hp,hq,h⟩),
      if_neg (fun h => no ⟨_,_,hq,hp,h⟩),if_neg (fun h => no ⟨_,_,hq,hq,h⟩)] at pos
    omega
  · rintro ⟨x,y,a,b,h⟩
    rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> rw [if_pos h] <;>
      split_ifs <;> omega

#print axioms observed
#print axioms presence
end
end Exchange.Reentry
