import Place
namespace Avoidance.ReturnGap
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork
noncomputable section
variable {k t h i r L : ℕ} (u v : Dict k)
set_option maxHeartbeats 1800000

def band (h r : ℕ) : Series := 2-Z^h-Z^r

theorem plus {f g : Series} (x : Low i f) (y : Low i g) : Low i (f+g) := by
  intro j hj
  rw [map_add,x _ hj,y _ hj,add_zero]

theorem prod {x y f g : Series} (e : Low i (x-f)) (a₁ : Low i (y-g)) :
    Low i (x*y-f*g) := by
  rw [show x*y-f*g=(x-f)*y+(y-g)*f by ring]
  exact plus (e.right _) (a₁.right _)

theorem reduce (z : Placed u v h r t) (space : t+L ≤ k+2) :
    Low (L+1) (Det u * band h r - Contrast.S u) := by
  have hp := z.pos
  have hr := z.lt
  have eq := z.eq
  have room := z.room
  have tk : t ≤ k := by omega
  have bal := balanced u.hp u.hq z.aa z.bh (by omega)
  have init := Boundary.OneSided.origin u
  unfold Boundary.OneSided.ClearAt at init
  simp only [map_sub,coeff_one,sub_eq_zero] at init
  have atH := entries u z.ph z.bh
  have atR : coeff r (a u)=0 ∧ coeff r (b u)=0 ∧ coeff r (d u)=0 := by
    have p := z.pr
    have c₁ := z.cr
    have aa := bounds u.p u.p r
    have bb := bounds u.p u.q r
    have dd := bounds u.q u.q r
    simp only [Pop,a,b,c,d,map_add] at p c₁ ⊢
    omega
  let q : Series := 1-Z^t
  have row (x : Series) (e0 : ℤ) (target : Series)
      (v0 : coeff 0 x=e0)
      (vh : coeff h x=coeff h target) (vr : coeff r x=coeff r target)
      (t0 : coeff 0 target=e0)
      (rest : ∀ i, i≠0 → i≠h → i≠r → coeff i target=0)
      (off : ∀ i, 0≤coeff i x ∧ coeff i x ≤ coeff i (Pop u))
      (drop : ∀ i, t≤i → t+i≤k+2 → i≤k → coeff i x=coeff (i-t) x) :
      Low (L+1) (q*x-target) := by
    intro i hi
    simp only [q,sub_mul,one_mul,map_sub,Z,coeff_X_pow_mul']
    split
    · rename_i le
      rw [drop i (by omega) (by omega) (by omega),sub_self,
        rest i (by omega) (by omega) (by omega),sub_self]
    · rename_i ne
      rw [sub_zero]
      by_cases e : i=0
      · rw [e,t0,v0,sub_self]
      by_cases i₁ : i=h
      · rw [i₁,vh,sub_self]
      by_cases i₂ : i=r
      · rw [i₂,vr,sub_self]
      have o := off i
      have p := only_two u hp hr eq tk (by omega) z.ph z.aa z.dd z.ret bal
        (by omega : 0<i) (by omega) (by omega) i₁ i₂
      rw [rest i e i₁ i₂]
      omega
  have off (i : ℕ) :
      (0≤coeff i (a u) ∧ coeff i (a u)≤coeff i (Pop u)) ∧
      (0≤coeff i (b u) ∧ coeff i (b u)≤coeff i (Pop u)) ∧
      (0≤coeff i (c u) ∧ coeff i (c u)≤coeff i (Pop u)) ∧
      (0≤coeff i (d u) ∧ coeff i (d u)≤coeff i (Pop u)) := by
    have w := bounds u.p u.p i
    have x := bounds u.p u.q i
    have y := bounds u.q u.p i
    have a₁ := bounds u.q u.q i
    simp only [Pop,a,b,c,d,map_add]
    omega
  have m₁ : Low (L+1) (q*a u-1) := by
    apply row _ 1 _ init.1 _ _ _ _ (fun i => (off i).1)
      (fun i le sp ik => subtractTurn u.hp u.hp z.aa z.aa rfl le sp ik)
    · rw [atH.1,coeff_one,if_neg (by omega)]
    · rw [atR.1,coeff_one,if_neg (by omega)]
    · simp
    · intro i a₁ _ _; rw [coeff_one,if_neg a₁]
  have m₂ : Low (L+1) (q*b u-Z^h) := by
    apply row _ 0 _ init.2.1 _ _ _ _ (fun i => (off i).2.1)
      (fun i le sp ik => subtractTurn u.hp u.hq z.aa z.dd bal le sp ik)
    · simp [z.bh,Z]
    · simp [atR.2.1,Z,coeff_X_pow,ne_of_gt hr]
    · simp [Z,coeff_X_pow,ne_of_lt hp]
    · intro i _ w _; simp [Z,coeff_X_pow,w]
  have m₃ : Low (L+1) (q*c u-Z^r) := by
    apply row _ 0 _ init.2.2.1 _ _ _ _ (fun i => (off i).2.2.1)
      (fun i le sp ik => subtractTurn u.hq u.hp z.dd z.aa bal.symm le sp ik)
    · simp [atH.2.1,Z,coeff_X_pow,ne_of_lt hr]
    · simp [z.cr,Z]
    · simp [Z,coeff_X_pow,show 0≠r by omega]
    · intro i _ _ w; simp [Z,coeff_X_pow,w]
  have m₄ : Low (L+1) (q*d u-1) := by
    apply row _ 1 _ init.2.2.2 _ _ _ _ (fun i => (off i).2.2.2)
      (fun i le sp ik => subtractTurn u.hq u.hq z.dd z.dd rfl le sp ik)
    · rw [atH.2.2,coeff_one,if_neg (by omega)]
    · rw [atR.2.2,coeff_one,if_neg (by omega)]
    · simp
    · intro i a₁ _ _;rw [coeff_one,if_neg a₁]
  have sig := ((plus m₁ m₄).sub m₂).sub m₃
  have det := (prod m₁ m₄).sub (prod m₂ m₃)
  have sd : Low (L+1) (q*Contrast.S u-band h r) := by
    convert sig using 1
    simp only [Contrast.S,signedSum,band,a,b,c,d]
    ring
  have dd : Low (L+1) (q*q*Det u-q) := by
    rw [← pow_add,←eq] at det
    convert det using 1
    simp only [Det,determinant,a,b,c,d,q]
    ring
  apply cancel_low (a:=q*q)
  · simp [q,Z,show t≠0 by omega]
  convert (dd.right (band h r)).sub (sd.right q) using 1
  ring

theorem transfer (z : Placed u v h r t) (space : t+L ≤ k+2) :
    Low (L+1) (Det v * band h r - Contrast.S v) := by
  have room := z.room
  have hp := z.pos
  have eq := z.eq
  have e : Low (L+1) (Det u*(Contrast.S u-Contrast.S v)-Contrast.S u*(Det u-Det v)) :=
    fun i hi => z.gap i (by omega)
  apply cancel_low (a:=Det u) (by rw [← coeff_zero_eq_constantCoeff_apply,det_origin]; decide)
  convert plus ((reduce u v z space).right (Det v)) e using 1
  ring

#print axioms reduce
#print axioms transfer
end
end Avoidance.ReturnGap
