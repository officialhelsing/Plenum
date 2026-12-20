import Remaining
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l p L J : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1900000
open scoped Classical
open Exchange.Traces Avoidance.ReturnGap.Fringe

/-- Overlap matrices in the sharpness construction. The identification of the
    literal words with these eight polynomials is given in the manuscript. -/
theorem sharp_identity (s b : Series) :
    let a := 1+s^2+b
    let d := 1+s+s^2
    let e := s^2+b
    let lossU := e*e + e*b + b*(s+s^2) + s^3
    let lossV := e*e + e*(s+b)
    lossU-lossV = s^2*b ∧ a*d*(a+1-s-b)-a*(a+d-b)=a*s^4 := by
  dsimp only
  constructor <;> ring

/-- Scope: raw-polynomial hypotheses, no implicit claim about realizability. -/
theorem sharp_profile (u v : Dict k) (h : ℕ) (B : Series)
    (aa : a u=1+(Z^h)^2+B) (bb : b u=B)
    (cc : c u=0) (dd : d u=1+Z^h+(Z^h)^2)
    (ea : a v=a u) (eb : b v=Z^h+B) (ec : c v=0) (ed : d v=1) :
    R u v = 4*(a u*(Z^h)^4) := by
  simp only [Contrast.R,Det,determinant,Contrast.S,signedSum,a,b,c,d] at *
  rw [ea,aa,bb,cc,dd,eb,ec,ed]
  ring
#print axioms sharp_identity
#print axioms sharp_profile

end
end Exchange.Reentry

