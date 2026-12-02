import Std

/-! Upper-band classification for the shifted-cofactor criterion.
    Lean 4.24.0, standard distribution. All coefficients are natural numbers. -/
namespace Plenum.UpperBand

def Admissible (r k : Nat) : Prop :=
  ∃ a u : Nat, 0 < a ∧ 0 < u ∧ 4*a*u ∣ k+1 ∧ k ∣ r+4*a*a*u

def Listed (m t : Nat) : Prop :=
  t = 1 ∨ (t = 2 ∧ 2 ∣ m) ∨ (t = 3 ∧ 3 ∣ m) ∨
  (t = 4 ∧ 2 ∣ m) ∨ (t = 5 ∧ 5 ∣ m)

/-- Standard coefficient transformation, adapted from the 76,441 paper. -/
private theorem recover {r k a u : Nat} (hr : 0<r) (ha : 0<a) (hu : 0<u)
    (dk : 4*a*u ∣ k+1) (dv : k ∣ r+4*a*a*u) :
    ∃ b c g : Nat, 0<b ∧ 0<c ∧ 0<g ∧ r+g=4*a*u*b ∧
      c*g=a+b ∧ k*g=r+4*a*a*u := by
  obtain ⟨g, hg⟩ := dv
  obtain ⟨c, hc⟩ := dk
  have gp : 0 < g := by cases g <;> simp_all <;> omega
  have cp : 0 < c := by cases c <;> simp_all
  have idn : (c*g)*(4*a*u) = a*(4*a*u)+(r+g) := by
    have h := congrArg (fun n => n*g) hc
    grind
  have gt : a<c*g := by
    by_cases h : a<c*g
    · exact h
    have e := Nat.mul_le_mul_right (4*a*u) (by omega : c*g ≤ a)
    omega
  let b := c*g-a
  have ab : a+b=c*g := by dsimp [b]; omega
  have bd : b*(4*a*u)=r+g := by rw [← ab,Nat.add_mul] at idn; omega
  exact ⟨b,c,g, by dsimp [b]; omega, cp,gp, bd.symm.trans (Nat.mul_comm _ _),
    ab.symm, hg.symm⟩

/-- A large cofactor forces every witness to have complementary gap one. -/
theorem gap_one {m r k a b u c g : Nat} (hm : 0<m) (hr : r+1=4*m)
    (ha : 0<a) (hb : 0<b) (hu : 0<u) (hc : 0<c) (hg : 0<g)
    (bal : r+g=4*a*u*b) (sum : c*g=a+b) (prod : k*g=r+4*a*a*u)
    (band : 5*r+4*m*m ≤ 5*k) : g=1 := by
  let z := a*u*b
  have a_le : a ≤ z := calc
    a ≤ a*u := by simpa using Nat.mul_le_mul_left a hu
    _ ≤ a*u*b := by simpa using Nat.mul_le_mul_left (a*u) hb
  have b_le : b ≤ z := by simpa [z] using Nat.mul_le_mul_right b (Nat.mul_pos ha hu)
  have g_le : g ≤ a+b := by rw [← sum]; simpa using Nat.mul_le_mul_right g hc
  have bz : r+g=4*z := by dsimp [z]; grind
  obtain ⟨h, gh⟩ : ∃ h, g=4*h+1 := ⟨(g-1)/4, by omega⟩
  by_cases hzero : h=0
  · omega
  have hmgt : h < m := by omega
  have z_eq : z=m+h := by omega
  have au_le : a*u ≤ z := by simpa [z] using Nat.mul_le_mul_left (a*u) hb
  have sq := Nat.mul_le_mul a_le au_le
  have bound := Nat.mul_le_mul_right g band
  have upper : (5*r+4*m*m)*g ≤ 5*r+20*(m+h)*(m+h) := by
    have eqn : 5*k*g=5*r+20*(a*(a*u)) := by grind
    rw [z_eq] at sq
    rw [Nat.mul_assoc 20]
    omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hzero
  let v := m-h-1
  have mv : m=h+v+1 := by dsimp [v]; omega
  have rv : r=4*(t+v)+7 := by omega
  have identity : (5*r+4*m*m)*g = 5*r+20*(m+h)*(m+h) +
      16*t*m*m + 20*h*(m+v) := by
    rw [gh, mv, ht, rv]
    grind
  have pos := Nat.mul_pos (Nat.mul_pos (by decide : 0<20) (by omega : 0<h))
    (by omega : 0<m+v)
  omega

private theorem smallIndex {a b u m : Nat} (hb : 0<b) (hu : 0<u)
    (eqn : m=a*u*b) (small : u*b*b≤5) : Listed m (u*b*b) := by
  have bs : b*b ≤ u*b*b := by
    have h := Nat.mul_le_mul_right (b*b) hu
    simpa [Nat.mul_assoc] using h
  have two : b≤2 := by
    by_cases h : b≤2
    · exact h
    have := Nat.mul_le_mul (by omega : 3≤b) (by omega : 3≤b)
    omega
  rcases (show b=1 ∨ b=2 by omega) with one|two
  · subst b
    simp only [Nat.mul_one] at *
    have div : u ∣ m := ⟨a,by grind⟩
    unfold Listed
    rcases (show u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 by omega) with h|h|h|h|h
    · exact Or.inl h
    · subst u; simp [div]
    · subst u; simp [div]
    · subst u
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Nat.dvd_trans (by decide : 2∣4) div⟩)))
    · subst u; simp [div]
  · subst b
    have uone : u=1 := by omega
    subst u
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,⟨a,by omega⟩⟩)))

private theorem realize {m t : Nat} (hm : 0<m) (l : Listed m t) :
    ∃ a b u : Nat, 0<a ∧ 0<b ∧ 0<u ∧ m=a*u*b ∧ t=u*b*b := by
  rcases l with one | ⟨two, q, e⟩ | ⟨three, q, e⟩ | ⟨four, q, e⟩ | ⟨five, q, e⟩
  · exact ⟨m,1,1,hm,by decide,by decide,by simp,one⟩
  · exact ⟨q,1,2,by omega,by decide,by decide,by omega,two⟩
  · exact ⟨q,1,3,by omega,by decide,by decide,by omega,three⟩
  · exact ⟨q,2,1,by omega,by decide,by decide,by omega,four⟩
  · exact ⟨q,1,5,by omega,by decide,by decide,by omega,five⟩

/-- Main theorem. The equation on the right avoids truncated division. -/
theorem classification {m r k : Nat} (hm : 0<m) (hr : r+1=4*m) :
    (Admissible r k ∧ 5*r+4*m*m ≤ 5*k) ↔
    ∃ t : Nat, Listed m t ∧ t*k=t*r+4*m*m := by
  constructor
  · rintro ⟨⟨a,u,ha,hu,dk,dv⟩,band⟩
    obtain ⟨b,c,g,hb,hc,hg,bal,sum,prod⟩ := recover (by omega) ha hu dk dv
    have gone := gap_one hm hr ha hb hu hc hg bal sum prod band
    subst g
    simp only [Nat.mul_one] at prod
    have mb : m=a*u*b := by grind
    let t := u*b*b
    have y : 0 < 4*a*a*u := by exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ha) ha) hu
    have identity : t*(4*a*a*u)=4*m*m := by rw [mb]; dsimp [t]; grind
    have ud : 4*m*m ≤ 5*(4*a*a*u) := by omega
    have sm : t≤5 := Nat.le_of_mul_le_mul_right (by rw [identity]; exact ud) y
    exact ⟨t,smallIndex hb hu mb sm,by rw [prod, Nat.mul_add,identity]⟩
  · rintro ⟨t,l,eqn⟩
    obtain ⟨a,b,u,ha,hb,hu,mb,tt⟩ := realize hm l
    have tp : 0<t := by rw [tt]; exact Nat.mul_pos (Nat.mul_pos hu hb) hb
    have idn : t*(4*a*a*u)=4*m*m := by rw [tt,mb]; grind
    have kp : k=r+4*a*a*u := by
      apply Nat.eq_of_mul_eq_mul_left tp
      rw [Nat.mul_add,idn,eqn]
    have dc : k+1=(4*a*u)*(a+b) := by grind
    have small : t≤5 := by rcases l with h|h|h|h|h <;> omega
    refine ⟨⟨a,u,ha,hu,⟨a+b,dc⟩,⟨1,by omega⟩⟩,?_⟩
    have le := Nat.mul_le_mul_right (4*a*a*u) small
    omega

/-- Denominator six would admit a cofactor outside the gap-one branch. -/
theorem sixth_threshold :
    Admissible 51 167 ∧ 6*51+4*13*13 ≤ 6*167 ∧
    ¬ (∃ t : Nat, t*167=t*51+4*13*13) := by
  refine ⟨⟨14,1,by decide,by decide,⟨3,by decide⟩,⟨5,by decide⟩⟩,by decide,?_⟩
  rintro ⟨t,h⟩
  omega

#print axioms gap_one
#print axioms classification
#print axioms sixth_threshold

/-- For every N>0 a gap-five example falls strictly between the cutoffs
    with multipliers 5 and 5+1/N. No integer times its excess equals 4m². -/
theorem sharp {N : Nat} (hn : 0<N) :
    let t := 4*N+2
    let m := 5*t+3
    let r := 20*t+11
    let a := 5*t+4
    let k := 20*t*t+36*t+15
    let y := 20*t*t+16*t+4
    r+1=4*m ∧ k=r+y ∧ Admissible r k ∧ 5*k=r+4*a*a ∧
    5*y<4*m*m ∧ N*(4*m*m)<(5*N+1)*y ∧ ¬ ∃ v : Nat, v*y=4*m*m := by
  dsimp only
  let t := 4*N+2
  let m := 5*t+3
  let y := 20*t*t+16*t+4
  have identity : 4*m*m=5*y+(40*t+16) := by dsimp [m,y]; grind
  have slack : y=N*(40*t+16)+(160*N*N+288*N+116) := by dsimp [y,t]; grind
  have narrow : 4*m*m < (5+1)*y := by
    have q := Nat.mul_le_mul_right (40*t+16) hn
    omega
  have rational : N*(4*m*m)<(5*N+1)*y := by
    rw [identity]
    have eqn : (5*N+1)*y=N*(5*y)+y := by grind
    rw [eqn,Nat.mul_add]
    omega
  refine ⟨by omega,by dsimp [t] at *; grind,?_,by grind,?_,rational,?_⟩
  · exact ⟨5*t+4,1,by omega,by decide,⟨t+1,by dsimp [t]; grind⟩,
      ⟨5,by dsimp [t]; grind⟩⟩
  · change 5*y<4*m*m
    omega
  · change ¬ ∃ v : Nat, v*y=4*m*m
    rintro ⟨v,h⟩
    by_cases hv : v≤5
    · have := Nat.mul_le_mul_right y hv
      omega
    · have := Nat.mul_le_mul_right y (by omega : 6≤v)
      omega

#print axioms sharp

/-- Clearing the common denominator a*b*c*u*r gives the unit-fraction identity. -/
theorem fractionNumerator {r a b c u g : Nat}
    (bal : r+g=4*a*u*b) (sum : c*g=a+b) :
    4*(a*b*c*u)=c*r+a+b := by
  have h := congrArg (fun n => c*n) bal
  grind

#print axioms fractionNumerator
end Plenum.UpperBand
