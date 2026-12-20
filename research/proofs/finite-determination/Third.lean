import Band
namespace Avoidance.ReturnGap
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork
noncomputable section
variable {k t h i r L : ℕ} (u v : Dict k)
set_option maxHeartbeats 1800000

theorem residual (hp : 0<h) (hr : h<r)
    (vb : coeff h (b v)=1) (vr : coeff r (b v)=1)
    (lo : Low (L+1) (Det v * band h r - Contrast.S v))
    (i : ℕ) (il : i≤L) :
    coeff i (a v-1)=0 ∧ coeff i (d v-1)=0 ∧ coeff i (c v)=0 ∧
    coeff i (b v)=coeff i (Z^h+Z^r) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    obtain ⟨a₀,b₀,c₀,d₀⟩ := Boundary.OneSided.origin v
    by_cases eq : i=0
    · rw [eq]
      refine ⟨a₀,d₀,c₀,?_⟩
      rw [b₀,map_add,Z,coeff_X_pow,coeff_X_pow,if_neg (by omega),if_neg (by omega)]
      rfl
    have aa : Low i (a v-1) := fun j hj => (ih j hj (by omega)).1
    have dd : Low i (d v-1) := fun j hj => (ih j hj (by omega)).2.1
    have cc : Low i (c v) := fun j hj => (ih j hj (by omega)).2.2.1
    have l₁ : Low 1 (d v-1) := by
      intro j hj
      rwa [show j=0 by omega]
    have l₂ : Low 1 (b v) := by
      intro j hj
      rwa [show j=0 by omega]
    have l₃ : Low 1 (Z^h+Z^r) := by
      intro j hj
      rw [map_add,Z,coeff_X_pow,coeff_X_pow,if_neg (by omega),if_neg (by omega),add_zero]
    have y := ((aa.mul l₁).sub (cc.mul l₂)).right (band h r)
    have x := (plus aa dd).mul l₃
    have e : Low (i+1) ((a v-1)+(d v-1)+c v+b v-(Z^h+Z^r)) := by
      have q : Low (i+1) (Det v * band h r - Contrast.S v) := fun j hj => lo j (by omega)
      convert plus (q.sub y) x using 1
      simp only [Det,determinant,Contrast.S,signedSum,a,b,c,d,band]
      ring
    have total := e i (by omega)
    have ma : coeff i (Z^h+Z^r) ≤ coeff i (b v) := by
      rw [map_add,Z,coeff_X_pow,coeff_X_pow]
      by_cases first : i=h
      · rw [first,vb]; split_ifs <;> omega
      by_cases second : i=r
      · rw [second,vr]; split_ifs <;> omega
      rw [if_neg first,if_neg second,add_zero]
      exact (bounds v.p v.q i).1
    have ap : 0 ≤ coeff i (a v) := (bounds v.p v.p i).1
    have dp : 0 ≤ coeff i (d v) := (bounds v.q v.q i).1
    have cp : 0 ≤ coeff i (c v) := (bounds v.q v.p i).1
    simp only [map_sub,map_add,coeff_one,if_neg eq] at total ma ⊢
    omega

theorem limit (z : Placed u v h r t) : k+2 < 3*r := by
  by_contra! bad
  have hp := z.pos
  have hr := z.lt
  have eq := z.eq
  have sp : t+(r+(r-h)) ≤ k+2 := by omega
  have lo := transfer u v z sp
  have a₁ := (residual v hp hr z.vb z.vr lo (r+(r-h)) le_rfl).2.2.2
  have b₁ : coeff (r+(r-h)) (b v)=1 := repeatLink v.hp v.hq z.vb z.vr hr (by omega)
  rw [b₁,map_add,Z,coeff_X_pow,coeff_X_pow,if_neg (by omega),if_neg (by omega)] at a₁
  omega

#print axioms limit
end
end Avoidance.ReturnGap
