import OneBit
import Signal
namespace Exchange.Fork
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single
noncomputable section
variable {k h i r j t N : ℕ}
set_option maxHeartbeats 900000

open Avoidance.LongDelay Boundary.TwoEnds

/-- A candidate is specified by a homogeneous system in the given counts alone.
    Coefficients outside the two indicated finite ranges are zero. -/
structure Test (k : ℕ) (B Y : Series) : Prop where
  b0 : coeff 0 B = 0
  y0 : coeff 0 Y = 0
  short : High (k+1) B
  long : High (2*k+1) Y
  top : coeff k B = 2*coeff (2*k) Y

def model (k : ℕ) (B Y : Series) := (1-2*Z)*Y+Z^(k+1)*B
def fits (u : Dict k) (B Y : Series) := Low (4*k) (F u * model k B Y - Y)
def residual (u : Dict k) (B Y : Series) := Det u*B - Contrast.S u*Y

variable (u v : Dict k) {B Y : Series}

theorem fit_shared (pre : Shared u v) (sol : fits u B Y) : fits v B Y := by
  have agree : Low (4*k) (F u - F v) := by
    intro i hi
    rw [map_sub,coeff_F,coeff_F,pre i hi,sub_self]
  have z := sol.sub (agree.right (model k B Y))
  rw [show F u * model k B Y - Y - (F u - F v)*model k B Y =
    F v * model k B Y - Y by ring] at z
  exact z

theorem fits_iff (hk : 0<k) : fits u B Y ↔ Low (3*k-1) (residual u B Y) := by
  have eq : Contrast.Q u * (F u*model k B Y-Y) = Z^(k+1)*residual u B Y := by
    rw [mul_sub,← mul_assoc,Contrast.identity]
    simp only [model,residual,Contrast.Q,denominator,u.hp,Det,Contrast.S]
    ring
  constructor
  · intro sol j hj
    have f := sol.right (Contrast.Q u)
    rw [mul_comm (F u * model k B Y - Y),eq] at f
    have e := f (k+1+j) (by omega)
    rwa [coeff_X_pow_mul',if_pos (by omega),Nat.add_sub_cancel_left] at e
  · intro low
    apply cancel_low (a:=Contrast.Q u) (by simp [start_Q])
    rw [eq]
    intro j hj
    rw [coeff_X_pow_mul']
    split
    · exact low _ (by omega)
    · rfl

theorem residual_form (hk : 0<k) (test : Test k B Y) (sol : fits u B Y) :
    ∃ c : ℤ, residual u B Y = Z^(3*k-1) * PowerSeries.C c := by
  have b₁ : Cap B k (coeff k B) := ⟨fun i hi => test.short i hi,rfl⟩
  have y₁ : Cap Y (2*k) (coeff (2*k) Y) := ⟨fun i hi => test.long i hi,rfl⟩
  have m := peak (capD u) b₁
  have n := peak (capS u) y₁
  have hi : High (3*k) (residual u B Y) := by
    intro i hi
    rw [residual,map_sub]
    rcases lt_or_eq_of_le hi with lt|e
    · rw [m.above i (by omega),n.above i (by omega),sub_self]
    · have t := n.top
      rw [show k+2*k=2*k+k by omega] at t
      rw [show i=2*k+k by omega,m.top,t,test.top];ring
  refine ⟨coeff (3*k-1) (residual u B Y),?_⟩
  ext i
  rw [coeff_X_pow_mul',coeff_C]
  split_ifs with x y
  · rw [show i=3*k-1 by omega]
  · exact hi i (by omega)
  · exact (fits_iff u hk).mp sol i (by omega)

def weight (x : Dict k) (b y : Series) : ℤ :=
  coeff (4*k) (F x * model k b y - y)

theorem weight_shared (pre : Shared u v) (test : Test k B Y) :
    weight u B Y = weight v B Y := by
  have a : Low (4*k) (F u-F v) := by
    intro i hi
    rw [map_sub,coeff_F,coeff_F,pre i hi,sub_self]
  have b : Low 1 (model k B Y) := by
    intro i hi
    rw [show i=0 by omega,model,map_add,coeff_X_pow_mul',if_neg (by omega),add_zero,
      coeff_zero_eq_constantCoeff_apply,map_mul,← coeff_zero_eq_constantCoeff_apply Y,
      test.y0,mul_zero]
  have z := a.mul b (4*k) (by omega)
  rw [sub_mul,map_sub] at z
  unfold weight
  rw [map_sub,map_sub,sub_eq_zero.mp z]

theorem read_weight (hk : 0<k) (sol : fits u B Y) {c : ℤ}
    (r : residual u B Y = Z^(3*k-1) * PowerSeries.C c) : weight u B Y = c := by
  have eq : Contrast.Q u * (F u*model k B Y-Y) = Z^(k+1)*residual u B Y := by
    rw [mul_sub,← mul_assoc,Contrast.identity]
    simp only [model,residual,Contrast.Q,denominator,u.hp,Det,Contrast.S]
    ring
  have low : Low 0 (Contrast.Q u) := fun _ h => by omega
  have z := leading low sol
  rw [Nat.zero_add,eq,r,← mul_assoc,← pow_add,show k+1+(3*k-1)=4*k by omega,
    coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,
    constantCoeff_C,coeff_zero_eq_constantCoeff_apply,start_Q,one_mul] at z
  exact z.symm

theorem direction (hk : 0<k) (pre : Shared u v) (test : Test k B Y) (sol : fits u B Y) :
    ∀ i, -weight u B Y * coeff i (Contrast.S u-Contrast.S v) = defect u v * coeff i B := by
  obtain ⟨a₁,x⟩ := residual_form u hk test sol
  obtain ⟨a₂,y⟩ := residual_form v hk test (fit_shared u v pre sol)
  have rel : 4*residual u B Y*Contrast.S v - 4*residual v B Y*Contrast.S u =
      Contrast.R u v * B := by
    unfold residual Contrast.R; ring
  rw [x,y,lone u v hk pre] at rel
  have atIndex (i : ℕ) :
      a₁ * coeff i (Contrast.S v) - a₂ * coeff i (Contrast.S u) = defect u v * coeff i B := by
    have e := congrArg (coeff (3*k-1+i)) rel
    simp only [show (4:Series)=2+2 by norm_num,add_mul,two_mul,mul_assoc,
      map_add,map_sub,coeff_X_pow_mul',Nat.le_add_right,if_true,Nat.add_sub_cancel_left,
      coeff_C_mul] at e
    linarith only [e]
  have e := atIndex 0
  rw [test.b0,mul_zero,coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,
     start_S,start_S] at e
  have eq : a₂=a₁ := by omega
  subst a₂
  rw [read_weight u hk sol x]
  intro i
  rw [map_sub,← atIndex];ring

theorem real_solution (hk : 0<k) (pre : Shared u v) :
    Test k (Contrast.S u-Contrast.S v) (Det u-Det v) ∧
      fits u (Contrast.S u-Contrast.S v) (Det u-Det v) := by
  constructor
  · refine ⟨?_,?_,(all_high u).2.2.2.sub (all_high v).2.2.2,
      (det_high u).sub (det_high v),?_⟩
    · rw [coeff_zero_eq_constantCoeff_apply,map_sub,start_S,start_S,sub_self]
    · rw [map_sub,det_origin,det_origin,sub_self]
    · rw [map_sub,map_sub,(capS u).top,(capS v).top,(capD u).top,(capD v).top,mul_sub]
  · exact (fits_iff u hk).mpr (gap_eq u v pre)

/-- The earliest forbidden signal is readable without the words. -/
def Spike (u : Dict k) (h : ℕ) : Prop :=
  0<h ∧ h+h<k ∧ signal u h = 1 ∧
  ∀ j, 0<j → j<h → signal u j = 0

theorem identified (hk : 0<k) (pre : Shared u v) (diff : ¬Identical u v)
    (test : Test k B Y) (sol : fits u B Y) (lo : Low t B) (nonzero : coeff t B ≠ 0) :
    ∃ h, Spike u h ∧ h≤t ∧ h+t<k ∧ (∀ i<h+t, Same u v i) ∧ ¬ Same u v (h+t) ∧
      (coeff t (Contrast.S u-Contrast.S v) = 2 ∨ coeff t (Contrast.S u-Contrast.S v) = -2) := by
  obtain ⟨h,r,pos,le,small,f,_,early,before,unit,same,no⟩ := half_step u v hk pre diff
  let c := -weight u B Y
  have rel : ∀ i, c * coeff i (Contrast.S u-Contrast.S v) = defect u v * coeff i B :=
    direction u v hk pre test sol
  have ne := mt (all_iff u v hk pre).mpr diff
  have cn : c ≠ 0 := by
    intro z
    have p := rel t
    rw [z,zero_mul] at p
    exact nonzero ((mul_eq_zero.mp p.symm).resolve_left ne)
  have eq : t=r := by
    rcases lt_trichotomy t r with l|e|g
    · have p := rel t
      rw [before t l,mul_zero] at p
      exact False.elim (nonzero ((mul_eq_zero.mp p.symm).resolve_left ne))
    · exact e
    · have p := rel r
      rw [lo r g,mul_zero] at p
      have := (mul_eq_zero.mp p).resolve_left cn
      omega
  subst t
  refine ⟨h,⟨pos,by omega,?_,?_⟩,le,small,same,no,unit⟩
  · rw [first_signal u pos (by omega) (fun i a₁ b₁ => (early i a₁ b₁).1),f.2]
  · intro i a₁ b₁
    rw [first_signal u a₁ (by omega) (fun j a₂ b₂ => (early j a₂ (by omega)).1),
      (early i a₁ b₁).1]

theorem spike_unique (a₁ : Spike u h) (b₁ : Spike u i) : h=i := by
  rcases lt_trichotomy h i with lt|eq|gt
  · have x := b₁.2.2.2 h a₁.1 lt
    rw [a₁.2.2.1] at x;omega
  · exact eq
  · have x := a₁.2.2.2 i b₁.1 gt
    rw [b₁.2.2.1] at x;omega

theorem predictive_bit (hk : 0<k) (pre : Shared u v)
    (test : Test k B Y) (sol : fits u B Y) (lo : Low t B) (nonzero : coeff t B ≠ 0)
    (sp : Spike u h)
    (check : h≤t → h+t<k → Same u v (h+t)) : Identical u v := by
  by_contra diff
  obtain ⟨g,s,l,z,_,no,_⟩ := identified u v hk pre diff test sol lo nonzero
  rw [spike_unique u s sp] at l z no
  exact no (check l z)

/-- If the linear equations have no nonzero short polynomial, the
    prefix already determines the entire sequence. -/
theorem trivial_kernel (hk : 0<k) (pre : Shared u v)
    (quiet : ∀ B Y, Test k B Y → fits u B Y → B=0) : Identical u v := by
  by_contra diff
  obtain ⟨_,t,_,_,_,_,_,_,_,unit,_⟩ := half_step u v hk pre diff
  obtain ⟨z,f⟩ := real_solution u v hk pre
  have eq := quiet _ _ z f
  rw [eq,map_zero] at unit
  omega

theorem exact_selector (hk : 0<k) (pre : Shared u v)
    (test : Test k B Y) (sol : fits u B Y) (lo : Low t B) (nz : coeff t B ≠ 0) :
    Identical u v ↔
      (weight u B Y ≠ 0 → ∀ h, Spike u h → h≤t → h+t<k → Same u v (h+t)) := by
  have rel := direction u v hk pre test sol
  constructor
  · intro eq cw h _ _ _
    have sign : Contrast.S u = Contrast.S v := by
      ext i
      have a := rel i
      rw [(all_iff u v hk pre).mp eq,zero_mul] at a
      have g := (mul_eq_zero.mp a).resolve_left (neg_ne_zero.mpr cw)
      rwa [map_sub,sub_eq_zero] at g
    unfold Same
    rw [singleParity,singleParity,sign]
  · intro use
    by_contra diff
    have cw : weight u B Y ≠ 0 := by
      intro bad
      have e := rel t
      rw [bad,neg_zero,zero_mul] at e
      exact diff ((all_iff u v hk pre).mpr ((mul_eq_zero.mp e.symm).resolve_right nz))
    obtain ⟨h,sp,l,r,_,no,_⟩ := identified u v hk pre diff test sol lo nz
    exact no (use cw h sp l r)

theorem gap_size (hk : 0<k) (pre : Shared u v) (diff : ¬Identical u v)
    (test : Test k B Y) (sol : fits u B Y) (lo : Low t B) (nz : coeff t B ≠ 0) :
    ((A u (4*k) : ℤ) - A v (4*k)) * coeff t B = 2 * weight u B Y ∨
    ((A u (4*k) : ℤ) - A v (4*k)) * coeff t B = -2 * weight u B Y := by
  obtain ⟨_,_,_,_,_,_,unit⟩ := identified u v hk pre diff test sol lo nz
  have rel := direction u v hk pre test sol t
  rw [last_value u v hk pre,← rel]
  rcases unit with alt | alt
  · right; rw [alt]; ring
  · left; rw [alt]; ring

#print axioms gap_size
#print axioms weight_shared
#print axioms read_weight
#print axioms exact_selector
#print axioms direction
#print axioms real_solution
#print axioms identified
#print axioms predictive_bit
#print axioms trivial_kernel
end
end Exchange.Fork

