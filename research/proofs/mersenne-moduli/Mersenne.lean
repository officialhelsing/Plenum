import Std

/-! Residue classes and exact search cutoffs for a fixed Mersenne cofactor.
    Only Lean's standard distribution is required. -/
namespace MersenneProfile

def K (m : Nat) := 2^m - 1
def Witness (m p a u : Nat) : Prop :=
  0 < a ∧ 0 < u ∧ 4*a*u ∣ K m + 1 ∧ K m ∣ p + a*(4*a*u)

private theorem powers_of_product {n a b : Nat} (h : a*b = 2^n) :
    ∃ i j : Nat, a = 2^i ∧ b = 2^j := by
  induction n generalizing a b with
  | zero =>
    have h' : a*b = 1 := h
    have ha := Nat.le_of_dvd (by decide : 0<1) (show a ∣ 1 from ⟨b,h'.symm⟩)
    have hb := Nat.le_of_dvd (by decide : 0<1) (show b ∣ 1 from ⟨a,by rw [Nat.mul_comm,h']⟩)
    have az : a ≠ 0 := by intro hz; simp [hz] at h'
    have bz : b ≠ 0 := by intro hz; simp [hz] at h'
    exact ⟨0,0,by simp; omega,by simp; omega⟩
  | succ n ih =>
    rw [Nat.pow_succ] at h
    by_cases ha : a % 2 = 0
    · have eq : a = a/2*2 := by omega
      have low : (a/2*b)*2 = 2^n*2 := calc
        _ = (a/2*2)*b := by ac_rfl
        _ = _ := by rwa [← eq]
      obtain ⟨i,j,hi,hj⟩ := ih (by omega : a/2*b=2^n)
      exact ⟨i+1,j,by rw [Nat.pow_succ,← hi,← eq],hj⟩
    · have hm := congrArg (fun x => x%2) h
      change a*b%2=2^n*2%2 at hm
      rw [Nat.mul_mod] at hm
      have hb : b%2=0 := by
        have : a%2=1 := by omega
        simpa [this] using hm
      have eq : b = b/2*2 := by omega
      have low : (a*(b/2))*2 = 2^n*2 := by rwa [Nat.mul_assoc,← eq]
      obtain ⟨i,j,hi,hj⟩ := ih (by omega : a*(b/2)=2^n)
      exact ⟨i,j+1,hi,by rw [Nat.pow_succ,← hj,← eq]⟩

private theorem power_of_dvd {a m : Nat} (h : a ∣ 2^m) : ∃ i : Nat, a=2^i := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨i,_,hi,_⟩ := powers_of_product hb.symm
  exact ⟨i,hi⟩

private theorem k_succ (m : Nat) : K m + 1 = 2^m := by
  have := Nat.pow_pos (n:=m) (by decide : 0<2)
  unfold K
  omega

private theorem scale (i j : Nat) : 4*(2^i)*2^j = 2^(i+j+2) := by
  rw [Nat.pow_add,Nat.pow_add]; have : (2:Nat)^2=4 := rfl; rw [this]; ac_rfl

/-- Triangular coordinates give the original, unrestricted divisibilities. -/
theorem normalForm (m p a u : Nat) :
    Witness m p a u ↔ ∃ x y : Nat, 1≤x ∧ x≤y ∧ y<m ∧
      a=2^(x-1) ∧ u=2^(y-x) ∧ K m ∣ p+2^(x+y) := by
  constructor
  · rintro ⟨_,_,hd,hp⟩
    rw [k_succ] at hd
    have da := Nat.dvd_trans (Nat.dvd_mul_left a 4) (Nat.dvd_mul_right (4*a) u)
    obtain ⟨i,rfl⟩ := power_of_dvd (Nat.dvd_trans da hd)
    obtain ⟨j,rfl⟩ := power_of_dvd (Nat.dvd_trans (Nat.dvd_mul_left u (4*2^i)) hd)
    rw [scale] at hd hp
    have bound := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      (Nat.le_of_dvd (Nat.pow_pos (by decide)) hd)
    refine ⟨i+1,i+j+1,by omega,by omega,by omega,by simp,?_,?_⟩
    · rw [show i+j+1-(i+1)=j by omega]
    · rwa [← Nat.pow_add,show i+(i+j+2)=(i+1)+(i+j+1) by omega] at hp
  · rintro ⟨x,y,hx,hxy,hm,rfl,rfl,hp⟩
    have exp : x-1+(y-x)+2=y+1 := by omega
    refine ⟨Nat.pow_pos (by decide),Nat.pow_pos (by decide),?_,?_⟩
    · rw [scale,exp,k_succ]; exact Nat.pow_dvd_pow 2 (by omega)
    · rwa [scale,exp,← Nat.pow_add,show x-1+(y+1)=x+y by omega]

private theorem smallPower {e m : Nat} (hm : 3≤m) (he : e<m) : 2^e < K m := by
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show e≤m-1 by omega)
  have h2 := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤m-1 by omega)
  have eq : 2^m = 2^(m-1)*2 := by
    rw [← Nat.pow_succ]; congr 1; omega
  unfold K; change 2^1 ≤ 2^(m-1) at h2; omega

/-- In the triangular coordinates the exponent crosses the period at most once. -/
private theorem wrap {m s : Nat} (hm : 3≤m) (hs : s<2*m) :
    2^s % K m = 2^(if s<m then s else s-m) := by
  by_cases h : s<m
  · simp [h,Nat.mod_eq_of_lt (smallPower hm h)]
  · have low : s-m<m := by omega
    have kp : 1<K m := by have := smallPower (e:=1) hm (by omega); omega
    have per : 2^m % K m = 1 := by
      rw [← k_succ,Nat.add_mod_left,Nat.mod_eq_of_lt kp]
    calc
      _ = (2^m*2^(s-m))%K m := by rw [← Nat.pow_add,show m+(s-m)=s by omega]
      _ = 2^(s-m) := by rw [Nat.mul_mod,per,Nat.mod_eq_of_lt (smallPower hm low),Nat.one_mul,Nat.mod_eq_of_lt (smallPower hm low)]
      _ = _ := by simp [h]

private theorem addHits {p k z : Nat} (hz : 0<z) (hk : z<k) :
    k ∣ p+z ↔ p%k=k-z := by
  have hp := Nat.mod_lt p (by omega : 0<k)
  have hmod : (p+z)%k=(p%k+z)%k := by rw [Nat.add_mod p z k,Nat.mod_eq_of_lt hk]
  by_cases h : p%k+z<k
  · rw [Nat.dvd_iff_mod_eq_zero,hmod,Nat.mod_eq_of_lt h]; omega
  · rw [Nat.dvd_iff_mod_eq_zero,hmod,Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (show p%k+z-k<k by omega)]; omega

private theorem exponentHit {m s p : Nat} (hm : 3≤m) (hs : s<2*m) :
    K m ∣ p+2^s ↔ p%K m = K m-2^(if s<m then s else s-m) := by
  let e := if s<m then s else s-m
  have he : e<m := by dsimp [e]; split <;> omega
  have h : (p+2^s)%K m=(p+2^e)%K m := by
    rw [Nat.add_mod p (2^s),Nat.add_mod p (2^e),wrap hm hs,Nat.mod_eq_of_lt (smallPower hm he)]
  rw [Nat.dvd_iff_mod_eq_zero,h,← Nat.dvd_iff_mod_eq_zero]
  exact addHits (Nat.pow_pos (by decide)) (smallPower hm he)

/-- Residue r is represented by the negative power -2^r. -/
def Class (m p r : Nat) : Prop := r<m ∧ p % K m = K m - 2^r

def Fits (m r x y : Nat) : Prop :=
  1≤x ∧ x≤y ∧ y<m ∧ (x+y=r ∨ x+y=r+m)

theorem class_unique {m p r t : Nat} (hm : 3≤m) (hr : Class m p r)
    (ht : Class m p t) : r=t := by
  obtain ⟨hr,er⟩ := hr
  obtain ⟨ht,et⟩ := ht
  have := smallPower hm hr
  have := smallPower hm ht
  apply (Nat.pow_right_inj (by decide : 1<2)).mp
  omega

theorem classified {m p r : Nat} (hm : 3≤m) (hc : Class m p r) (a u : Nat) :
    Witness m p a u ↔ ∃ x y : Nat, Fits m r x y ∧ a=2^(x-1) ∧ u=2^(y-x) := by
  rw [normalForm]
  constructor
  · rintro ⟨x,y,hx,hxy,hy,ha,hu,hp⟩
    have hr := (exponentHit hm (by omega : x+y<2*m)).mp hp
    have he : (if x+y<m then x+y else x+y-m)<m := by split <;> omega
    have eq := class_unique hm hc ⟨he,hr⟩
    exact ⟨x,y,⟨hx,hxy,hy,by split at eq <;> omega⟩,ha,hu⟩
  · rintro ⟨x,y,⟨hx,hxy,hy,hs⟩,ha,hu⟩
    refine ⟨x,y,hx,hxy,hy,ha,hu,(exponentHit hm (by omega)).mpr ?_⟩
    have hr := hc.1
    have eq : (if x+y<m then x+y else x+y-m)=r := by split <;> omega
    rw [eq]; exact hc.2

theorem witness_has_class {m p a u : Nat} (hm : 3≤m) (hw : Witness m p a u) :
    ∃ r, Class m p r := by
  obtain ⟨x,y,_,hxy,hy,_,_,hp⟩ := (normalForm ..).mp hw
  exact ⟨_,by split <;> omega,(exponentHit hm (by omega)).mp hp⟩

theorem coordinates_unique {x y v w : Nat} (hx : 1≤x) (hxy : x≤y)
    (hv : 1≤v) (hvw : v≤w) (ha : (2:Nat)^(x-1)=2^(v-1))
    (hu : (2:Nat)^(y-x)=2^(w-v)) : x=v ∧ y=w := by
  have := (Nat.pow_right_inj (by decide : 1<2)).mp ha
  have := (Nat.pow_right_inj (by decide : 1<2)).mp hu
  omega

/-- Numbered witnesses, ordered by the smaller exponent within each possible sum. -/
def pairAt (m r i : Nat) : Nat × Nat :=
  if i ≤ r/2 then (i,r-i)
  else let x := r+i-r/2; (x,r+m-x)

def slot (r x : Nat) := if x≤r/2 then x else x-r+r/2

theorem index_valid {h r i : Nat} (hr : r<2*h+1) (hi : 1≤i) (hi' : i≤h) :
    Fits (2*h+1) r (pairAt (2*h+1) r i).1 (pairAt (2*h+1) r i).2 ∧
      slot r (pairAt (2*h+1) r i).1=i := by
  unfold pairAt; split <;> simp only [Fits,slot] <;> split <;> omega

theorem index_complete {h r x y : Nat} (hr : r<2*h+1) (hf : Fits (2*h+1) r x y) :
    1≤slot r x ∧ slot r x≤h ∧ pairAt (2*h+1) r (slot r x)=(x,y) := by
  obtain ⟨hx,hxy,hy,hs⟩ := hf
  rcases hs with hs | hs
  · have small : x≤r/2 := by omega
    simp only [slot,pairAt,if_pos small,Prod.mk.injEq]
    exact ⟨hx,by omega,trivial,by omega⟩
  · have large : ¬x≤r/2 := by omega
    have step : ¬x-r+r/2≤r/2 := by omega
    simp only [slot,pairAt,if_neg large,if_neg step,Prod.mk.injEq]
    omega

def parameters (m r i : Nat) : Nat × Nat :=
  let t := pairAt m r i
  (2^(t.1-1), 2^(t.2-t.1))

/-- Every actual witness is attained at exactly one of the h indices. -/
theorem uniform_fibres {h p r : Nat} (hh : 1≤h) (hc : Class (2*h+1) p r) :
    (∀ i, 1≤i → i≤h → Witness (2*h+1) p
      (parameters (2*h+1) r i).1 (parameters (2*h+1) r i).2) ∧
    (∀ a u, Witness (2*h+1) p a u →
      ∃ i, 1≤i ∧ i≤h ∧ parameters (2*h+1) r i=(a,u) ∧
        ∀ j, 1≤j → j≤h → parameters (2*h+1) r j=(a,u) → j=i) := by
  have hm : 3≤2*h+1 := by omega
  constructor
  · intro i hi hb
    have t := (index_valid hc.1 hi hb).1
    exact (classified hm hc ..).mpr ⟨_,_,t,rfl,rfl⟩
  · intro a u hw
    obtain ⟨x,y,fit,rfl,rfl⟩ := (classified hm hc ..).mp hw
    obtain ⟨hi,hb,pe⟩ := index_complete hc.1 fit
    refine ⟨slot r x,hi,hb,by simp [parameters,pe],?_⟩
    intro j hj hbj hjp
    obtain ⟨fj,sj⟩ := index_valid hc.1 hj hbj
    have eq := coordinates_unique fj.1 fj.2.1 fit.1 fit.2.1
      (congrArg Prod.fst hjp) (congrArg Prod.snd hjp)
    rw [eq.1] at sj
    exact sj.symm

/-- The least possible sum x+y in class r. -/
def firstSum (m r : Nat) := if r<2 then r+m else r

theorem least_scale {m p r : Nat} (hm : 3≤m) (hc : Class m p r) :
    let b := (firstSum m r + 1)/2
    (∃ a u, Witness m p a u ∧ 4*a*u=2^(b+1)) ∧
      ∀ a u, Witness m p a u → 2^(b+1)≤4*a*u := by
  dsimp only
  let q := firstSum m r
  have hr := hc.1
  have bounds : 2≤q ∧ q≤m+1 := by dsimp [q,firstSum]; split <;> omega
  have choice : q=r ∨ q=r+m := by dsimp [q,firstSum]; split <;> omega
  let x := q/2
  let y := (q+1)/2
  have fit : Fits m r x y := by dsimp [Fits,x,y]; omega
  constructor
  · refine ⟨2^(x-1),2^(y-x),(classified hm hc ..).mpr ⟨x,y,fit,rfl,rfl⟩,?_⟩
    rw [scale]; congr 1
    change x-1+(y-x)+2=y+1
    have := fit.1; have := fit.2.1; omega
  · intro a u hw
    obtain ⟨v,w,⟨hv,hvw,_,hs⟩,rfl,rfl⟩ := (classified hm hc ..).mp hw
    rw [scale]; apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mpr
    unfold firstSum; split <;> omega

theorem represented_iff {m p : Nat} (hm : 3≤m) :
    (∃ a u, Witness m p a u) ↔ ∃ r, Class m p r := by
  constructor
  · rintro ⟨a,u,h⟩; exact witness_has_class hm h
  · rintro ⟨r,hr⟩; obtain ⟨a,u,hw,_⟩ := (least_scale hm hr).1; exact ⟨a,u,hw⟩

theorem class_realized {m r : Nat} (hm : 3≤m) (hr : r<m) :
    Class m (K m-2^r) r := by
  have := smallPower hm hr
  have := Nat.pow_pos (n:=r) (by decide : 0<2)
  exact ⟨hr,Nat.mod_eq_of_lt (by omega)⟩

/-- For an odd exponent the two highest minima are tied, at r=0 and r=1. -/
theorem worst_classes {h r : Nat} (hr : r<2*h+1) :
    (firstSum (2*h+1) r+1)/2+1 ≤ h+2 ∧
    ((firstSum (2*h+1) r+1)/2+1 = h+2 ↔ r=0 ∨ r=1) := by
  unfold firstSum; split <;> omega

#print axioms normalForm
#print axioms classified
#print axioms represented_iff
#print axioms coordinates_unique
#print axioms index_valid
#print axioms index_complete
#print axioms uniform_fibres
#print axioms class_realized
#print axioms least_scale
#print axioms worst_classes



/-- Precisely which unreduced sums occur above a supported residue. -/
theorem diagonals {m r s : Nat} (hm : 3≤m) (hr : r<m) :
    (∃ x y, Fits m r x y ∧ x+y=s) ↔
      (s=r ∧ 2≤r) ∨ (s=r+m ∧ r+2≤m) := by
  constructor
  · rintro ⟨x,y,⟨hx,hxy,hy,hs⟩,he⟩; omega
  · intro hs
    refine ⟨s/2,(s+1)/2,?_,by omega⟩
    unfold Fits; omega

/-- Coordinates for the induced ordered three-term expansion. -/
theorem recover {m p a u : Nat} (hp : 0<p) (w : Witness m p a u) :
    ∃ b c g : Nat, 0<b ∧ 0<c ∧ 0<g ∧
      (4*a*u)*c=2^m ∧ (4*a*u)*b=p+g ∧ a+b=c*g ∧ K m*g=p+a*(4*a*u) := by
  obtain ⟨ha,hu,hd,hk⟩ := w
  let d := 4*a*u
  change d ∣ K m+1 at hd
  obtain ⟨c,hc⟩ := hd
  obtain ⟨g,hg⟩ := hk
  change p+a*d=K m*g at hg
  have h : d*(c*g)=a*d+(p+g) := by
    rw [← Nat.mul_assoc,← hc,Nat.add_mul,Nat.one_mul,← hg]; omega
  have gt : a<c*g := by
    by_cases ht : a<c*g
    · exact ht
    · have le := Nat.mul_le_mul_left d (show c*g≤a by omega)
      rw [Nat.mul_comm d a] at le; omega
  have cd : d*c=2^m := hc.symm.trans (k_succ m)
  have pos := Nat.pow_pos (n:=m) (by decide : 0<2)
  have cp : 0<c := by cases c <;> simp_all
  have gp : 0<g := by cases g <;> simp_all
  let b := c*g-a
  have ab : a+b=c*g := by dsimp [b]; omega
  have hd' : d*b=p+g := by rw [← ab,Nat.mul_add,Nat.mul_comm d a] at h; omega
  exact ⟨b,c,g,by dsimp [b]; omega,cp,gp,cd,hd',ab,hg.symm⟩

/-- The three scaled denominators depend only on the input and the diagonal. -/
theorem projection {p a b u c g M : Nat} (hc : (4*a*u)*c=M) (hb : (4*a*u)*b=p+g) :
    4*(a*b*u)=p+g ∧ 4*(p*a*c*u)=p*M ∧
    4*(a*(4*a*u))*(p*b*c*u)=p*M*(p+g) := by
  constructor
  · calc _ = (4*a*u)*b := by ac_rfl
         _ = _ := hb
  constructor
  · rw [← hc]; ac_rfl
  · rw [← hc,← hb]; ac_rfl

#print axioms diagonals
#print axioms recover
#print axioms projection

/-- For denominators satisfying the projection identities, equality of ordered
    triples is equivalent to equality of the unreduced exponent sums. -/
theorem diagonal_separation {p k M s t g j X Y Z V W T : Nat} (hk : 0<k)
    (gs : k*g=p+2^s) (gt : k*j=p+2^t)
    (xs : 4*X=p+g) (xt : 4*V=p+j)
    (ys : 4*Y=p*M) (yt : 4*W=p*M)
    (zs : 4*2^s*Z=p*M*(p+g)) (zt : 4*2^t*T=p*M*(p+j)) :
    (X=V ∧ Y=W ∧ Z=T) ↔ s=t := by
  constructor
  · rintro ⟨h,_,_⟩
    have e : g=j := by omega
    rw [e] at gs
    exact (Nat.pow_right_inj (by decide : 1<2)).mp (by omega)
  · rintro rfl
    have e : g=j := Nat.eq_of_mul_eq_mul_left hk (gs.trans gt.symm)
    rw [e] at zs
    exact ⟨by omega,by omega,Nat.eq_of_mul_eq_mul_left
      (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (zs.trans zt.symm)⟩

#print axioms diagonal_separation
#print axioms class_unique


def Prime (n : Nat) := 2≤n ∧ ∀ a b : Nat, n=a*b → a=1 ∨ b=1

private theorem prime_of_trials {n b : Nat} (hn : 2≤n) (bound : n<(b+1)*(b+1))
    (tests : ((List.range (b+1)).all (fun j => decide (j<2 ∨ n%j≠0)))=true) :
    Prime n := by
  refine ⟨hn,?_⟩
  intro x y e
  have pass (d : Nat) (hd : d≤b) (dv : d∣n) : d<2 := by
    have v := List.all_eq_true.mp tests d (List.mem_range.mpr (by omega))
    have z := Nat.mod_eq_zero_of_dvd dv
    simpa [z] using v
  have xp : x≠0 := by intro z; simp [z] at e; omega
  have yp : y≠0 := by intro z; simp [z] at e; omega
  by_cases hx : x≤b
  · have := pass x hx ⟨y,e⟩; omega
  · by_cases hy : y≤b
    · have := pass y hy ⟨x,e.trans (Nat.mul_comm ..)⟩; omega
    · have := Nat.mul_le_mul (by omega : b+1≤x) (by omega : b+1≤y)
      omega

theorem example_primes : Prime 8191 ∧ Prime 172009 := by
  exact ⟨prime_of_trials (b:=90) (by decide) (by decide) (by decide +kernel),
         prime_of_trials (b:=414) (by decide) (by decide) (by decide +kernel)⟩

theorem example_minimum : Witness 13 172009 64 1 ∧
    ∀ a u, Witness 13 172009 a u → 256≤4*a*u := by
  have hc : Class 13 172009 1 := by unfold Class K; decide +kernel
  exact ⟨⟨by decide,by decide,by decide +kernel,by decide +kernel⟩,
    (least_scale (by decide : 3≤13) hc).2⟩

theorem example_identity :
    (4 : Rat)/172009 = 1/43008 + 1/352274432 + 1/3698881536 := by decide +kernel

#print axioms example_primes
#print axioms example_minimum
#print axioms example_identity

end MersenneProfile


