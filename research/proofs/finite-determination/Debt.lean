import Chain
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l p L J : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1900000
open scoped Classical
open Exchange.Traces Avoidance.ReturnGap.Fringe

def loss (u : Dict k) (x y : Word) : Series :=
  directSeries u x u.p * corr u.p y + directSeries u x u.q * corr u.q y -
    (corr x y - (if x=y then 1 else 0))

def debt (u : Dict k) : Series :=
  loss u u.p u.p + loss u u.q u.p + (loss u u.p u.q + loss u u.q u.q)

def Quiet (u : Dict k) (h : ℕ) : Prop :=
  ∀ x y, Member u x → Member u y → ∀ i, 0<i → i<h → ¬Edge x y i

theorem lowM (q : Quiet u h) (hx : Member u x) (hy : Member u y) :
    Low h (corr x y - (if x=y then 1 else 0)) := by
  intro i lt
  rw [map_sub,sub_eq_zero]
  by_cases eq : i=0
  · subst i
    by_cases e : x=y
    · rw [if_pos e,coeff_one,if_pos rfl]
      exact (zero hx hy).mpr e
    rw [if_neg e,map_zero]
    exact (bit x y 0).resolve_right (mt (zero hx hy).mp e)
  rw [(bit x y i).resolve_right (q x y hx hy i (by omega) lt)]
  split <;> simp [coeff_one,eq]

theorem lowLoss (hx : Member u x) (hy : Member u y) :
    Low (k+1) (loss u x y) := by
  intro i ik
  have e := recurrence hx hy i ik
  rw [map_sub,sub_eq_zero] at e
  rw [loss,map_sub,sub_eq_zero]
  exact e.symm

theorem lowDebt (u : Dict k) : Low (k+1) (debt u) := by
  have hp : Member u u.p := .inl rfl
  have hq : Member u u.q := .inr rfl
  exact plus (plus (lowLoss hp hp) (lowLoss hq hp)) (plus (lowLoss hp hq) (lowLoss hq hq))

theorem lowD (q : Quiet u h) : Low h (Det u-1) := by
  have hp : Member u u.p := .inl rfl
  have hq : Member u u.q := .inr rfl
  have aa := lowM q hp hp
  have dd := lowM q hq hq
  have bb := lowM q hp hq
  simp only [ite_true,if_neg u.ne,sub_zero] at aa bb dd
  convert ((plus (aa.right (corr u.q u.q)) dd).sub (bb.right (corr u.q u.p))) using 1
  simp only [Det,determinant]
  ring

theorem quietTransform (q : Quiet u h) :
    Low (k+1+h) (Det u*(2-total u)-Contrast.S u + debt u) := by
  have hp : Member u u.p := .inl rfl
  have hq : Member u u.q := .inr rfl
  have aa := lowM q hp hp
  have dd := lowM q hq hq
  have bb := lowM q hp hq
  have cc := lowM q hq hp
  simp only [ite_true,if_neg u.ne,if_neg (Ne.symm u.ne),sub_zero] at aa bb cc dd
  have g := (plus (lowLoss hp hp) (lowLoss hq hp)).mul (bb.sub dd)
  have e := (plus (lowLoss hp hq) (lowLoss hq hq)).mul (cc.sub aa)
  convert plus g e using 1
  simp only [loss,debt,total,Det,determinant,Contrast.S,signedSum,ite_true,
    if_neg u.ne,if_neg (Ne.symm u.ne)]
  ring

theorem compareDebt (a : Quiet u h) (b : Quiet v h)
    (hit : Low (k+1+h) (Det u*(Contrast.S u-Contrast.S v)-Contrast.S u*(Det u-Det v)))
    (eq : total u=total v) : Low (k+1+h) (debt u-debt v) := by
  have z₁ := (quietTransform a).right (Det v)
  have z₂ := (quietTransform b).right (Det u)
  rw [eq] at z₁
  convert plus ((plus (z₁.sub z₂) hit).sub ((lowDebt u).mul (lowD b)))
      ((lowDebt v).mul (lowD a)) using 1
  ring


def statistic (u : Dict k) := total u-debt u

theorem refinedTransform (q : Quiet u h) :
    Low (k+1+h) (Det u*(2-statistic u)-Contrast.S u) := by
  convert plus (quietTransform q) ((lowDebt u).mul (lowD q)) using 1
  unfold statistic
  ring

theorem read_beyond (q : Quiet u h) (q' : Quiet v h) (le : l≤k+1+h) :
    (∀ n < k+1+l, A u n=A v n) ↔
    (∀ i < l, coeff i (statistic u)=coeff i (statistic v)) := by
  have f : Low l (Det u*(2-statistic u)-Contrast.S u) :=
    fun i hi => refinedTransform q i (by omega)
  have g : Low l (Det v*(2-statistic v)-Contrast.S v) :=
    fun i hi => refinedTransform q' i (by omega)
  have w := (g.right (Det u)).sub (f.right (Det v))
  have compare : Low l (Det u*(Contrast.S u-Contrast.S v)-Contrast.S u*(Det u-Det v)) ↔
      Low l (statistic u-statistic v) := by
    constructor
    · intro x
      apply cancel_low (a:=Det u) (by rw [←coeff_zero_eq_constantCoeff_apply,det_origin];decide)
      apply cancel_low (a:=Det v) (by rw [←coeff_zero_eq_constantCoeff_apply,det_origin];decide)
      convert w.sub x using 1
      ring
    intro x
    convert w.sub ((x.right (Det u)).right (Det v)) using 1
    ring
  rw [read_cross u v l]
  have eq : R u v = -4*(Det u*(Contrast.S u-Contrast.S v)-Contrast.S u*(Det u-Det v)) := by
    unfold Contrast.R;ring
  have tr : Low l (R u v) ↔ Low l (statistic u-statistic v) := by
    rw [←compare]
    constructor <;> intro p i hi <;> specialize p i hi <;>
      simp only [eq,neg_mul,show (4:Series) = 2+2 by norm_num,add_mul,two_mul,map_neg,map_add]
        at * <;> omega
  rw [tr]
  simp only [Low,map_sub,sub_eq_zero]

#print axioms read_beyond
#print axioms quietTransform
#print axioms compareDebt

end
end Exchange.Reentry

