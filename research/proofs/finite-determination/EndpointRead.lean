import Direction
namespace Exchange.Fork
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Avoidance.LongDelay Boundary.TwoEnds
noncomputable section
variable {k h i r j t N : ℕ} (u v : Dict k) {B Y : Series}
set_option maxHeartbeats 1100000

-- This coefficient extraction is the penultimate-coefficient calculation of TwoEnds.
private theorem below_top {s t : Series} {i j : ℕ} {x y : ℤ} (hi : 0 < i) (hj : 0 < j)
    (a : Cap s i x) (b : Cap t j y) :
    coeff (i+j-1) (s*t) = coeff (i-1) s * y + x * coeff (j-1) t := by
  let F : Finset (ℕ × ℕ) := {(i-1,j),(i,j-1)}
  have sub : F ⊆ Finset.antidiagonal (i+j-1) := by
    intro z hz
    simp [F] at hz
    rcases hz with rfl|rfl <;> rw [Finset.mem_antidiagonal] <;> simp <;> omega
  rw [coeff_mul,← Finset.sum_subset sub]
  · have dif : i-1 ≠ i := by omega
    simp [F,dif,a.top,b.top]
  · rintro ⟨p,q⟩ h ne
    have eq : p+q=i+j-1 := Finset.mem_antidiagonal.mp h
    simp [F] at ne
    by_cases hp : i < p
    · simp [a.above p hp]
    · simp [b.above q (by omega)]


theorem price (hk : 0<k) (test : Test k B Y) (sol : fits u B Y) :
    weight u B Y = marker u * coeff (2*k) Y +
      orientation u * (coeff (k-1) B - 2*coeff (2*k-1) Y) := by
  obtain ⟨z,p⟩ := residual_form u hk test sol
  have c := congrArg (coeff (3*k-1)) p
  rw [coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,
    constantCoeff_C] at c
  have b₁ : Cap B k (coeff k B) := ⟨fun i hi => test.short i hi,rfl⟩
  have y₁ : Cap Y (2*k) (coeff (2*k) Y) := ⟨fun i hi => test.long i hi,rfl⟩
  have x := below_top (by omega : 0<2*k) hk (capD u) b₁
  have y := below_top hk (by omega : 0<2*k) (capS u) y₁
  rw [show 2*k+k=3*k by omega] at x
  rw [show k+2*k=3*k by omega] at y
  rw [read_weight u hk sol p,← c,residual,map_sub,x,y,nextD u hk,test.top,marker]
  ring

def Clear (x : Dict k) := ∀ i<k, coeff i (a x+d x) = max (coeff i (Contrast.S x)) 0

theorem endpoint_clear (hk : 0<k) (ne : orientation u ≠ 0 ∨ marker u ≠ 0) : Clear u := by
  intro i hi
  by_cases a₁ : orientation u = 0
  · have f : (orientation u,marker u) ∈ labels := by
      rw [Boundary.TwoEnds.literal u hk];apply table
    have small : ∀ p ∈ labels, p.1=0 → p.2≠0 → p.2=1 ∨ p.2= -1 := by decide
    apply unique_trace u (t:=k-1) _ (by omega)
    have b : marker u=1 ∨ marker u= -1 := small _ f a₁ (ne.resolve_left (not_not.mpr a₁))
    unfold marker at b
    omega
  · apply unique_trace u (t:=k) _ hi.le
    rw [(capS u).top];omega

theorem weighted_clear (hk : 0<k) (test : Test k B Y) (sol : fits u B Y)
    (nz : weight u B Y ≠ 0) : Clear u := by
  apply endpoint_clear u hk
  by_contra! bad
  rw [price u hk test sol,bad.1,bad.2,zero_mul,zero_mul,add_zero] at nz
  exact nz rfl

theorem split_clear (hk : 0<k) (pre : Shared u v) (diff : ¬Identical u v) :
    Clear u ∧ Clear v := by
  have ne := mt (all_iff u v hk pre).mpr diff
  unfold defect at ne
  constructor
  · apply endpoint_clear u hk; by_contra! z
    rw [z.1,z.2,zero_mul,mul_zero,sub_zero] at ne;exact ne rfl
  · apply endpoint_clear v hk; by_contra! z
    rw [z.1,z.2,zero_mul,mul_zero,sub_zero] at ne;exact ne rfl

theorem population_read (clear : Clear u) (sm : i < k) :
    coeff i (Pop u) = max (coeff i (Contrast.S u)) (-(coeff i (Contrast.S u))) := by
  have h₁ := clear i sm
  have h₂ : coeff i (Pop u) + coeff i (Contrast.S u) = 2*coeff i (a u+d u) := by
    simp only [Pop,Contrast.S,signedSum,a,b,c,d,map_add,map_sub];ring
  omega

#print axioms price
#print axioms weighted_clear
#print axioms split_clear
#print axioms population_read
end
end Exchange.Fork
