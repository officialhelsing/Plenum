import Std

/-! A symmetric finite search for prime shifted cofactors. Lean 4.24.0, standard
    distribution only. Finite certificates are evaluated by the kernel. -/
namespace Plenum.ShiftedCofactor

/-- Elementary proper-divisor definition of primality in the natural numbers. -/
def Prime (k : Nat) : Prop :=
  2 ≤ k ∧ ¬ ∃ f, 1 < f ∧ f < k ∧ f ∣ k

def Solution (p a u k : Nat) : Prop :=
  0 < a ∧ 0 < u ∧ Prime k ∧ (4*a*u ∣ k+1) ∧ k ∣ p+a*(4*a*u)

/-- Recover the second coefficient b, quotient c and complementary gap g. -/
theorem recover {p a u k : Nat} (hp : 0<p) (ha : 0<a) (hu : 0<u)
    (dv : k ∣ p+a*(4*a*u)) (res : 4*a*u ∣ k+1) :
    ∃ b c g : Nat, 0<b ∧ 0<c ∧ 0<g ∧
      4*a*u*b=p+g ∧ a+b=c*g ∧ k+1=4*a*u*c := by
  let d := 4*a*u
  change k ∣ p+a*d at dv
  change d ∣ k+1 at res
  obtain ⟨g,hg⟩ := dv
  obtain ⟨c,hc⟩ := res
  have gpos : 0<g := by cases g <;> simp_all <;> omega
  have cpos : 0<c := by cases c <;> simp_all
  have ident : (c*g)*d=a*d+(p+g) := by
    have h := congrArg (fun n => n*g) hc
    grind
  have gt : a<c*g := by
    by_cases h : a<c*g
    · exact h
    · have := Nat.mul_le_mul_right d (by omega : c*g≤a)
      omega
  let b := c*g-a
  have ab : a+b=c*g := by dsimp [b]; omega
  have bd : b*d=p+g := by rw [← ab,Nat.add_mul] at ident; omega
  exact ⟨b,c,g,by dsimp [b]; omega,cpos,gpos,(Nat.mul_comm d b).trans bd,ab,hc⟩

/-- Converse of the parameter transformation prior to imposing primality. -/
theorem rebuild {p a b u c g : Nat} (ha : 0<a) (hu : 0<u) (hc : 0<c)
    (bd : 4*a*u*b=p+g) (ab : a+b=c*g) :
    let d := 4*a*u
    let k := d*c-1
    d ∣ k+1 ∧ k ∣ p+a*d := by
  dsimp only
  have dc : 0<4*a*u*c := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ha) hu) hc
  have inc : 4*a*u*c-1+1=4*a*u*c := by omega
  refine ⟨⟨c,inc⟩,g,?_⟩
  have h := congrArg (fun n => n*g) inc
  change (4*a*u*c-1+1)*g=(4*a*u*c)*g at h
  rw [Nat.mul_assoc (4*a*u) c g,← ab,Nat.mul_add,bd,Nat.add_mul,Nat.one_mul] at h
  rw [Nat.mul_comm a (4*a*u)]
  omega

/-- Bounds after putting the two coefficients in increasing order. -/
theorem stripBounds {p s t u c g : Nat}
    (hs : 0<s) (hu : 0<u) (hc : 0<c) (hg : 0<g) (ord : s≤t)
    (prodEq : 4*s*u*t=p+g) (sumEq : s+t=c*g) :
    u ≤ p/(2*s*s) ∧ p/(4*s*u)<t ∧ t≤(p+s)/(4*s*u-1) := by
  have vu : 0<s*u := Nat.mul_pos hs hu
  have v : 0<4*s*u := Nat.mul_pos (Nat.mul_pos (by decide) hs) hu
  have four : 4*s*u=4*(s*u) := by ac_rfl
  have gt : g≤s+t := by
    have h := Nat.mul_le_mul_right g (by omega : 1≤c)
    simpa [sumEq] using h
  have tt : t≤s*u*t := by
    simpa using Nat.mul_le_mul_right t (by omega : 1≤s*u)
  have eq4 : 4*(s*u*t)=p+g := by simpa only [Nat.mul_assoc] using prodEq
  have upper : 2*(s*u*t)≤p := by omega
  have small := Nat.mul_le_mul_left (2*(s*u)) ord
  have bound : u*(2*s*s)≤p := by
    calc
      _ = (2*(s*u))*s := by ac_rfl
      _ ≤ (2*(s*u))*t := small
      _ = 2*(s*u*t) := by ac_rfl
      _ ≤ p := upper
  refine ⟨(Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (by decide) hs) hs)).2 bound, ?_, ?_⟩
  · apply (Nat.div_lt_iff_lt_mul v).2
    rw [Nat.mul_comm t]; omega
  · apply (Nat.le_div_iff_mul_le (by omega : 0<4*s*u-1)).2
    rw [Nat.mul_comm t,Nat.sub_mul,Nat.one_mul,prodEq]
    omega

/-- The rows are ordered as (smaller coefficient, larger coefficient, u). -/
def rows : List (Nat × Nat × Nat) :=
  [(1,659,29),(1,29,659),(2,4783,2),(3,116,55),(4,4781,1),
   (4,4811,1),(5,274,14),(17,1126,1),(121,158,1)]

private def oriented (a u k : Nat) : Bool :=
  decide (a=3 ∧ u=55 ∧ k=659) ||
    [3,5,11,13,43,47,67,607].any (fun f => decide (1<f ∧ f<k ∧ f∣k))

private theorem accept {a u k : Nat} (pr : Prime k) (h : oriented a u k = true) :
    a=3 ∧ u=55 ∧ k=659 := by
  by_cases ok : a=3 ∧ u=55 ∧ k=659
  · exact ok
  · have blocked : [3,5,11,13,43,47,67,607].any (fun f => decide (1<f ∧ f<k ∧ f∣k)) = true := by
      simpa [oriented,ok] using h
    obtain ⟨f,_,hf⟩ := List.any_eq_true.mp blocked
    exact False.elim (pr.2 ⟨f,of_decide_eq_true hf⟩)

private def test (s t u : Nat) : Bool :=
  let g := 4*s*u*t-76441
  let c := (s+t)/g
  if 0<g ∧ g∣s+t then
    rows.contains (s,t,u) && (oriented s u (4*s*u*c-1) && oriented t u (4*t*u*c-1))
  else true

/-- Blocking a long range keeps the kernel's list recursion shallow. -/
private def upTo (n : Nat) (f : Nat → Bool) : Bool :=
  (List.range (n/128+1)).all fun q =>
    (List.range 128).all fun r =>
      let x := 128*q+r
      if x≤n then f x else true

private theorem pick {n x : Nat} {f : Nat → Bool} (h : (List.range n).all f=true)
    (lt : x<n) : f x=true := List.all_eq_true.mp h x (List.mem_range.mpr lt)

private theorem pickUpTo {n x : Nat} {f : Nat → Bool} (h : upTo n f=true) (le : x≤n) :
    f x=true := by
  have outer := pick h (show x/128<n/128+1 by omega)
  have inner := pick outer (show x%128<128 by omega)
  simpa only [Nat.div_add_mod,if_pos le] using inner

private def checkU (s u : Nat) : Bool :=
  if u=0 then true else
    let low := max s (76441/(4*s*u)+1)
    let high := (76441+s)/(4*s*u-1)
    (List.range (high+1-low)).all fun j => test s (low+j) u

private def checkS (s : Nat) : Bool :=
  if s=0 then true else upTo (76441/(2*s*s)) (checkU s)

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

private theorem coverage : (List.range 196).all checkS=true := by decide +kernel

theorem row_certificate {s t u c g : Nat}
    (hs : 0<s) (hu : 0<u) (hc : 0<c) (hg : 0<g) (ord : s≤t)
    (eqp : 4*s*u*t=76441+g) (eqs : s+t=c*g) :
    (s,t,u) ∈ rows ∧ oriented s u (4*s*u*c-1)=true ∧ oriented t u (4*t*u*c-1)=true := by
  obtain ⟨ub,lo,hi⟩ := stripBounds hs hu hc hg ord eqp eqs
  have denom := Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hs) hs
  have bound := (Nat.le_div_iff_mul_le denom).1 ub
  have scale := Nat.mul_le_mul_right (2*s*s) (by omega : 1≤u)
  have lim : s<196 := by
    by_cases small : s<196
    · exact small
    · have sq := Nat.mul_le_mul (by omega : 196≤s) (by omega : 196≤s)
      have same : 2*s*s=2*(s*s) := by ac_rfl
      simp only [Nat.one_mul] at scale
      omega
  have h := pick coverage lim
  simp only [checkS,if_neg (Nat.ne_of_gt hs)] at h
  have h' := pickUpTo h ub
  simp only [checkU,if_neg (Nat.ne_of_gt hu)] at h'
  let low := max s (76441/(4*s*u)+1)
  have lowle : low≤t := Nat.max_le_of_le_of_le ord (by omega)
  have cell := pick h' (show t-low<(76441+s)/(4*s*u-1)+1-low by omega)
  have idx : low+(t-low)=t := by omega
  change test s (low+(t-low)) u=true at cell
  rw [idx] at cell
  have gap : 4*s*u*t-76441=g := by omega
  have divides : g∣s+t := ⟨c,by rw [eqs,Nat.mul_comm c g]⟩
  have quotient : (s+t)/g=c := by rw [eqs,Nat.mul_div_cancel _ hg]
  simpa [test,gap,hg,divides,quotient,Bool.and_eq_true] using cell

/-- The table of symmetric rows is exact, before either orientation is tested for primality. -/
theorem admissible_iff_listed (s t u : Nat) :
    (0<s ∧ s≤t ∧ 0<u ∧ 76441<4*s*u*t ∧ (4*s*u*t-76441) ∣ s+t) ↔
      (s,t,u) ∈ rows := by
  constructor
  · rintro ⟨hs,ord,hu,hg,c,hc⟩
    let g := 4*s*u*t-76441
    have pg : 0<g := by dsimp [g]; omega
    have eqs : s+t=c*g := hc.trans (Nat.mul_comm g c)
    have pc : 0<c := by cases c <;> simp_all
    exact (row_certificate hs hu pc pg ord (by dsimp [g]; omega) eqs).1
  · intro mem
    let valid := fun (r : Nat × Nat × Nat) =>
      let s:=r.1; let t:=r.2.1; let u:=r.2.2
      decide (0<s ∧ s≤t ∧ 0<u ∧ 76441<4*s*u*t ∧ (4*s*u*t-76441) ∣ s+t)
    have h : rows.all valid=true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h (s,t,u) mem)

private theorem witnessPrime : Prime 659 := by
  have h : (List.range 659).all (fun f => decide (1<f → ¬f∣659))=true := by decide +kernel
  refine ⟨by decide,?_⟩
  rintro ⟨f,one,lt,dv⟩
  exact (of_decide_eq_true (pick h lt)) one dv

theorem input_prime : Prime 76441 := by
  have small : (List.range 277).all (fun f => decide (1<f → ¬ f∣76441)) = true := by decide +kernel
  refine ⟨by decide,?_⟩
  rintro ⟨f,one,lt,dv⟩
  by_cases h : f<277
  · exact (of_decide_eq_true (pick small h)) one dv
  · obtain ⟨m,em⟩ := dv
    have msmall : m<277 := by
      by_cases q : m<277
      · exact q
      · have lim := Nat.mul_le_mul (Nat.le_of_not_gt h) (Nat.le_of_not_gt q)
        omega
    have mone : 1<m := by
      cases m with
      | zero => simp at em
      | succ m => cases m with
        | zero => simp at em; omega
        | succ m => omega
    exact (of_decide_eq_true (pick small msmall)) mone ⟨f,em.trans (Nat.mul_comm f m)⟩

/-- Complete classification, with no prior bound on any of the three unknowns. -/
theorem classification (a u k : Nat) :
    Solution 76441 a u k ↔ a=3 ∧ u=55 ∧ k=659 := by
  constructor
  · rintro ⟨ha,hu,hk,res,dv⟩
    obtain ⟨b,c,g,hb,hc,hg,prodEq,sumEq,kEq⟩ := recover (by decide : 0<76441) ha hu dv res
    have kval : 4*a*u*c-1=k := by omega
    rcases Nat.le_total a b with h | h
    · have cell := (row_certificate ha hu hc hg h prodEq sumEq).2.1
      rw [kval] at cell
      exact accept hk cell
    · have perm : 4*b*u*a=76441+g := by simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using prodEq
      have cell := (row_certificate hb hu hc hg h perm ((Nat.add_comm b a).trans sumEq)).2.2
      rw [kval] at cell
      exact accept hk cell
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨by decide,by decide,witnessPrime,by decide,by decide⟩

theorem square_cutoff_fails {a u k : Nat} (h : Solution 76441 a u k) :
    76441 < (4*a*u)^2 := by
  obtain ⟨rfl,rfl,rfl⟩ := (classification _ _ _).1 h
  decide


/-- Cleared-denominator form of the associated three-term unit-fraction identity. -/
theorem unitFractionNumerator {p a b u c g : Nat} (prodEq : 4*a*u*b = p+g)
    (sumEq : a+b=c*g) : (4*a*u*b)*c = p*c+(a+b) := by
  rw [prodEq,Nat.add_mul,sumEq,Nat.mul_comm g c]

theorem explicit_decomposition :
    (4 : Rat)/76441 = 1/19140 + 1/12612765 + 1/487693580 := by decide +kernel

#print axioms input_prime
#print axioms admissible_iff_listed
#print axioms unitFractionNumerator
#print axioms explicit_decomposition
#print axioms recover
#print axioms rebuild
#print axioms stripBounds
#print axioms row_certificate
#print axioms classification
#print axioms square_cutoff_fails
end Plenum.ShiftedCofactor
