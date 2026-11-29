import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Plenum.Ranked

/-- Positive shifted divisors: the cofactor itself may be composite. -/
def Occurs (p k : ℤ) : Prop :=
  0 < k ∧ ∃ a u : ℤ, 0 < a ∧ 0 < u ∧ 4*a*u ∣ k+1 ∧ k ∣ p+4*a^2*u

def input (t : ℤ) : ℤ := 73 + 1848*t
def first (t : ℤ) : ℤ := 4*(20+462*t)*(3+66*t)-1
def second (t : ℤ) : ℤ := 4*(21+462*t)*(2+42*t)-1

theorem witnesses (t : ℤ) (ht : 0 ≤ t) :
    Occurs (input t) (first t) ∧ Occurs (input t) (second t) := by
  constructor
  · refine ⟨?_, 20+462*t, 1, by omega, by decide, ⟨3+66*t, ?_⟩, ⟨7, ?_⟩⟩
    · unfold first; nlinarith only [ht,sq_nonneg t]
    · unfold first; ring
    · unfold first input; ring
  · refine ⟨?_, 21+462*t, 1, by omega, by decide, ⟨2+42*t, ?_⟩, ⟨11, ?_⟩⟩
    · unfold second; nlinarith only [ht,sq_nonneg t]
    · unfold second; ring
    · unfold second input; ring

theorem formulas (t : ℤ) :
    28*first t = (input t+7)^2+4*input t ∧
    44*second t = (input t+11)^2+4*input t := by
  unfold first second input; constructor <;> ring

private theorem parameters {p k : ℤ} (hp : 0<p) (ok : Occurs p k) :
    ∃ a u b c g : ℤ, 0<a ∧ 0<u ∧ 0<b ∧ 0<c ∧ 0<g ∧
      p+g=4*(a*u*b) ∧ a+b=c*g ∧ k*g=p+4*a^2*u ∧ g≤p := by
  obtain ⟨hk,a,u,ha,hu,⟨c,hc⟩,⟨g,hg⟩⟩:=ok
  have dpos : 0<4*a*u := by positivity
  have cp : 0<c := by
    by_contra! h
    nlinarith only [hc,hk,mul_nonpos_of_nonneg_of_nonpos dpos.le h]
  have gp : 0<g := by
    by_contra! h
    have pos : 0<p+4*a^2*u := by positivity
    nlinarith only [hg,pos,mul_nonpos_of_nonneg_of_nonpos hk.le h]
  let b := c*g-a
  have prodEq : p+g=4*(a*u*b) := by
    calc
      _ = (k+1)*g-4*a^2*u := by nlinarith only [hg]
      _ = _ := by rw [hc]; dsimp [b]; ring
  have bp : 0<b := by
    by_contra! h
    nlinarith only [prodEq,hp,gp,mul_nonpos_of_nonneg_of_nonpos dpos.le h]
  have sumEq : a+b=c*g := by dsimp [b]; ring
  have ub : 1≤u*b := by have := mul_pos hu bp; omega
  have ua : 1≤u*a := by have := mul_pos hu ha; omega
  have gr : g≤p := by
    nlinarith only [sumEq,prodEq,mul_nonneg (show 0≤c-1 by omega) gp.le,
      mul_nonneg ha.le (sub_nonneg.mpr ub),mul_nonneg bp.le (sub_nonneg.mpr ua)]
  exact ⟨a,u,b,c,g,ha,hu,bp,cp,gp,prodEq,sumEq,hg.symm,gr⟩

private theorem mass_bound {p k g e m : ℤ}
    (h : m≤e) (pos : 0≤k*g-p) (idn : 4*e*(k*g-p)=(p+g)^2) :
    4*m*(k*g-p)≤(p+g)^2 := by
  nlinarith only [idn,mul_nonneg (sub_nonneg.mpr h) pos]

private theorem mass_three {t a u b c : ℤ} (hu : 0<u) (hb : 0<b)
    (eqn : (25+24*t)+3=4*(a*u*b)) (sumEq : a+b=c*3) : 5≤u*b^2 := by
  have mod3 : (25+24*t)+4*(u*b^2)=3*(4*u*b*c-1) := by
    calc
      _ = 4*u*b*(a+b)-3 := by nlinarith only [eqn]
      _ = _ := by rw [sumEq]; ring
  have ep : 0<u*b^2 := by positivity
  by_contra! low
  have hm : u*b^2=2 := by omega
  have one : b=1 := by
    by_contra h
    have h2 : 2≤b := by omega
    nlinarith only [hm,mul_nonneg (show 0≤u-1 by omega) (sq_nonneg b),
      mul_nonneg (sub_nonneg.mpr h2) (show 0≤b+2 by omega)]
  subst b
  simp at hm
  subst u
  omega

private theorem realize {p k h a c : ℤ} (hp : 0<p) (hh : 0<h) (ha : 0<a)
    (pa : p+h=4*a) (ac : a+1=h*c)
    (level : 4*h*k=(p+h)^2+4*p) : Occurs p k := by
  have kg : k*h=p+4*a^2 := by rw [pa] at level; nlinarith only [level]
  have eqprod : h*(k+1)=h*(4*a*c) := by
    calc
      _ = p+4*a^2+h := by nlinarith only [kg]
      _ = 4*a*(a+1) := by nlinarith only [pa]
      _ = _ := by rw [ac]; ring
  have inc := mul_left_cancel₀ (ne_of_gt hh) eqprod
  have kp : 0<k := by
    by_contra! hn
    nlinarith only [kg,hp,sq_nonneg a,mul_nonpos_of_nonpos_of_nonneg hn hh.le]
  refine ⟨kp,a,1,ha,by decide,⟨c,?_⟩,⟨h,?_⟩⟩
  · simpa using inc
  · simpa using kg.symm

/-- Complete closed upper band for all nontrivial inputs 1 modulo 24. -/
theorem band (t k : ℤ) (ht : 0≤t) :
    let p := 25+24*t
    (Occurs p k ∧ (p+11)^2+4*p ≤ 44*k) ↔
      (7 ∣ p+4 ∧ 28*k=(p+7)^2+4*p) ∨
      (11 ∣ p+4 ∧ 44*k=(p+11)^2+4*p) := by
  dsimp only
  let p:=25+24*t
  change (Occurs p k ∧ (p+11)^2+4*p ≤ 44*k) ↔
    (7 ∣ p+4 ∧ 28*k=(p+7)^2+4*p) ∨ (11 ∣ p+4 ∧ 44*k=(p+11)^2+4*p)
  have hp : 25≤p := by dsimp [p]; omega
  constructor
  · rintro ⟨ok,cutoff⟩
    obtain ⟨a,u,b,c,g,ha,hu,hb,hc,hg,pr,sm,kg,gr⟩ :=
      parameters (p:=p) (by omega) ok
    let e:=u*b^2
    have ep : 0<e := by dsimp [e]; positivity
    have pos : 0≤k*g-p := by
      rw [kg]
      have hh : 0<4*a^2*u := by positivity
      omega
    have idn : 4*e*(k*g-p)=(p+g)^2 := by rw [kg,pr]; dsimp [e]; ring
    have divisor : g ∣ p+4*e := by
      refine ⟨4*u*b*c-1,?_⟩
      calc
        _ = 4*u*b*(a+b)-g := by dsimp [e]; nlinarith only [pr]
        _ = _ := by rw [sm]; ring
    have classes : g=3 ∨ g=7 ∨ g=11 ∨ 11<g := by dsimp [p] at pr; omega
    rcases classes with h|h|h|h
    · subst g
      have bound:=mass_bound (mass_three hu hb pr sm) pos idn
      dsimp [p] at bound cutoff
      exfalso; nlinarith only [bound,cutoff,ht,sq_nonneg t]
    · subst g
      by_cases he : e=1
      · rw [he] at idn divisor
        left; exact ⟨by simpa using divisor,by nlinarith only [idn]⟩
      · have bound:=mass_bound (show 2≤e by omega) pos idn
        dsimp [p] at bound cutoff
        exfalso; nlinarith only [bound,cutoff,ht,sq_nonneg t]
    · subst g
      by_cases he : e=1
      · rw [he] at idn divisor
        right; exact ⟨by simpa using divisor,by nlinarith only [idn]⟩
      · have bound:=mass_bound (show 2≤e by omega) pos idn
        dsimp [p] at bound cutoff
        exfalso; nlinarith only [bound,cutoff,ht,sq_nonneg t]
    · have bound:=mass_bound (show 1≤e by omega) pos idn
      have strict : 0<(g-11)*(p^2+4*p-11*g) := by
        apply mul_pos (by omega)
        nlinarith only [gr,hp,mul_nonneg (show 0≤p-11 by omega) (show 0≤p by omega)]
      have key : g*((p+11)^2+4*p)-11*((p+g)^2+4*p)=(g-11)*(p^2+4*p-11*g) := by ring
      exfalso
      nlinarith only [strict,key,bound,mul_nonneg hg.le (sub_nonneg.mpr cutoff)]
  · rintro (⟨⟨q,hq⟩,h⟩|⟨⟨q,hq⟩,h⟩)
    · constructor
      · apply realize (h:=7) (a:=8+6*t) (c:=(9+6*t)/7) (by omega) (by decide) (by omega)
        · dsimp [p]; ring
        · dsimp [p] at hq; omega
        · exact h
      · dsimp [p] at h ⊢
        nlinarith only [h,sq_nonneg t,ht]
    · constructor
      · apply realize (h:=11) (a:=9+6*t) (c:=(10+6*t)/11) (by omega) (by decide) (by omega)
        · dsimp [p]; ring
        · dsimp [p] at hq; omega
        · exact h
      · omega

theorem ranking (t : ℤ) (ht : 0≤t) :
    Occurs (input t) (first t) ∧ Occurs (input t) (second t) ∧
    second t < first t ∧
    ∀ k : ℤ, Occurs (input t) k → second t ≤ k → (k=first t ∨ k=second t) := by
  refine ⟨(witnesses t ht).1,(witnesses t ht).2,?_,?_⟩
  · unfold first second; nlinarith only [ht,sq_nonneg t]
  · intro k ok cutoff
    have hx : 25+24*(2+77*t)=input t := by unfold input; ring
    have h:=band (2+77*t) k (by omega)
    dsimp only at h
    rw [hx] at h
    have edge := (formulas t).2
    have top := (formulas t).1
    rcases h.mp ⟨ok,by omega⟩ with ⟨_,eqn⟩|⟨_,eqn⟩
    · left; omega
    · right; omega

private theorem unitLevel {p h a c : ℤ} (pa : p+h=4*a) (ac : a+1=h*c) :
    4*h*(4*a*c-1)=(p+h)^2+4*p := by
  have kg : (4*a*c-1)*h=p+4*a^2 := by
    calc
      _ = 4*a*(h*c)-h := by ring
      _ = _ := by rw [← ac]; nlinarith only [pa]
  rw [pa]
  nlinarith only [kg]

/-- Divisibility supplies an actual cofactor at each indicated rational level. -/
theorem attainment (t : ℤ) (ht : 0≤t) :
    let p := 25+24*t
    (7 ∣ p+4 → ∃ k, Occurs p k ∧ 28*k=(p+7)^2+4*p) ∧
    (11 ∣ p+4 → ∃ k, Occurs p k ∧ 44*k=(p+11)^2+4*p) := by
  dsimp only
  constructor
  · rintro ⟨q,hq⟩
    let a := 8+6*t
    let c := (a+1)/7
    have pa : 25+24*t+7=4*a := by dsimp [a]; ring
    have ac : a+1=7*c := by dsimp [c,a]; omega
    have value:=unitLevel pa ac
    exact ⟨_,realize (by omega) (by decide) (by dsimp [a]; omega) pa ac value,value⟩
  · rintro ⟨q,hq⟩
    let a := 9+6*t
    let c := (a+1)/11
    have pa : 25+24*t+11=4*a := by dsimp [a]; ring
    have ac : a+1=11*c := by dsimp [c,a]; omega
    have value:=unitLevel pa ac
    exact ⟨_,realize (by omega) (by decide) (by dsimp [a]; omega) pa ac value,value⟩

/-- The two indicator functions have one common residue per period of 77. -/
theorem residues (t : ℤ) :
    (7 ∣ 25+24*t+4 ↔ t%7=2) ∧ (11 ∣ 25+24*t+4 ↔ t%11=2) ∧
    (t%7=2 ∧ t%11=2 ↔ t%77=2) := by omega

/-- The top two values are separated by a quadratic gap. -/
theorem separation (t : ℤ) :
    77*(first t-second t)=(input t)^2+4*input t-77 := by
  unfold first second input; ring

/-- The unit-side witness yields an actual three-term rational identity. -/
theorem fractions {n h a c : ℚ} (hn : n ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0)
    (pa : n+h=4*a) (ac : a+1=h*c) :
    4/n = 1/a + 1/(n*c) + 1/(n*a*c) := by
  have numerator : 4*a*c=n*c+a+1 := by
    calc
      _ = (n+h)*c := by rw [pa]
      _ = _ := by nlinarith only [ac]
  field_simp
  nlinarith only [numerator]

#print axioms fractions
#print axioms separation
#print axioms attainment
#print axioms residues

#print axioms band
#print axioms formulas
#print axioms ranking
end Plenum.Ranked

