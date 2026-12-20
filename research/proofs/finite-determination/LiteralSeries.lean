import LiteralLinks
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l p L J : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1900000
open scoped Classical
open Exchange.Traces Avoidance.ReturnGap.Fringe
namespace Sharp

def poly (P : ℕ → Prop) : Series :=
  PowerSeries.mk fun i => if P i then 1 else 0

theorem rawPol {P : ℕ → Prop} (e : ∀ i, Edge x y i ↔ P i) : corr x y=poly P := by
  ext i
  rw [poly,coeff_mk]
  split
  · rename_i h;exact (e i).mpr h
  rename_i h
  exact (bit x y i).resolve_right (mt (e i).mp h)

theorem cutPol {P : ℕ → Prop} (e : ∀ i, Direct u x y i ↔ P i) :
    directSeries u x y=poly P := by
  ext i
  simp only [poly,directSeries,coeff_mk,e]

theorem getStat {a b c d A B C D : ℕ → Prop}
    (r : Data u a b c d) (q : Cuts u A B C D) :
    statistic u =
      (1-poly A-poly C)*(poly a-1+poly b) + (1-poly B-poly D)*(poly c+poly d-1) := by
  simp only [statistic,debt,loss,total,ite_true,if_neg u.ne,if_neg (Ne.symm u.ne),
    rawPol r.aa,rawPol r.bb,rawPol r.cc,rawPol r.dd,
    cutPol q.aa,cutPol q.bb,cutPol q.cc,cutPol q.dd]
  ring

theorem polynomials (h : ℕ) (big : 2≤h) :
    poly (fun i => i=0 ∨ loopX h i)=1+(Z^h)^2+poly (late h) ∧
    poly (loopX h)=(Z^h)^2+poly (late h) ∧
    poly noneAt=0 ∧
    poly (fun i => i=0 ∨ i=h ∨ i=2*h)=1+Z^h+(Z^h)^2 ∧
    poly (fun i => i=h ∨ late h i)=Z^h+poly (late h) ∧
    poly (fun i => i=0)=1 ∧ poly (fun i => i=h)=Z^h := by
  rw [←pow_mul]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> ext i <;>
    simp only [poly,coeff_mk,map_zero,map_add,coeff_one,Z,coeff_X_pow,late,loopX,noneAt] <;>
    split_ifs <;> first | contradiction | omega

theorem loss_diff (h : ℕ) (big : 2≤h) :
    statistic (rightPair h big) - statistic (leftPair h big) =
    Z^(2*h)*poly (late h) := by
  obtain ⟨r,s⟩ := raw h big
  obtain ⟨q,w⟩ := cuts h big
  obtain ⟨a,b,c,d,e,f,g⟩ := polynomials h big
  rw [getStat r q,getStat s w,a,b,c,d,e,f,g,show 2*h=h*2 by omega,pow_mul]
  ring

theorem signal (h : ℕ) (big : 2≤h) :
    R (leftPair h big) (rightPair h big) =
      4*(Z^(4*h)*(1+(Z^h)^2+poly (late h))) := by
  obtain ⟨r,s⟩ := raw h big
  obtain ⟨aa,_,cc,dd,eb,ed,_⟩ := polynomials h big
  have e := sharp_profile (leftPair h big) (rightPair h big) h (poly (late h))
    ((rawPol r.aa).trans aa) (rawPol r.bb)
    ((rawPol r.cc).trans cc) ((rawPol r.dd).trans dd) rfl
    ((rawPol s.bb).trans eb) ((rawPol s.cc).trans cc) ((rawPol s.dd).trans ed)
  rw [e,show 4*h=h*4 by omega,pow_mul,show a (leftPair h big)=_ from (rawPol r.aa).trans aa]
  ring

#print axioms loss_diff
#print axioms signal

end Sharp
end
end Exchange.Reentry

