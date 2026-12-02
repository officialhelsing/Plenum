import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Fixed shifted-cofactor witnesses, their residue classes and optimal parameter bounds.
    Checked with Lean 4.24.0 and mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7. -/
namespace Plenum.CofactorSpectrum

def modulus (q e : ℕ) := 4 * q^e - 1

def Witness (p k a u : ℕ) : Prop :=
  0 < a ∧ 0 < u ∧ 4*a*u ∣ k+1 ∧ k ∣ p+a*(4*a*u)

def Admits (p q e D : ℕ) : Prop :=
  ∃ a u, Witness p (modulus q e) a u ∧ 4*a*u ≤ D

def height (h : ℕ) := (h+1)/2

def shift (q e h : ℕ) := if h < e then 4*q^h else q^(h-e)

def spectrum (q e : ℕ) : Finset ℕ :=
  ((Finset.range e).image (fun j => 4*q^j)) ∪
  ((Finset.range (e+1)).image (fun j => q^j))

private theorem successor {q e : ℕ} (hq : 0 < q) :
    modulus q e + 1 = 4*q^e := by
  have := Nat.pow_pos (n := e) hq
  unfold modulus
  omega

private theorem split_product {q e a u : ℕ} (hq : q.Prime) :
    4*a*u ∣ modulus q e + 1 ↔
    ∃ x y : ℕ, a=q^x ∧ u=q^y ∧ x+y≤e := by
  rw [successor hq.pos, Nat.mul_assoc, Nat.mul_dvd_mul_iff_left (by decide : 0<4)]
  constructor
  · intro hau
    obtain ⟨x, _, hx⟩ := (Nat.dvd_prime_pow hq).1 (dvd_trans (dvd_mul_right a u) hau)
    obtain ⟨y, _, hy⟩ := (Nat.dvd_prime_pow hq).1 (dvd_trans (dvd_mul_left u a) hau)
    subst a; subst u
    exact ⟨x,y,rfl,rfl,(Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp (by simpa [pow_add] using hau)⟩
  · rintro ⟨x,y,rfl,rfl,hxy⟩
    simpa [pow_add] using (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mpr hxy

private theorem target (q x y : ℕ) :
    q^x * (4*q^x*q^y) = 4*q^(2*x+y) := by
  rw [pow_add, two_mul, pow_add]
  ring

private theorem reduce_shift {q e : ℕ} (hq : 0<q) (p h : ℕ) :
    modulus q e ∣ p+4*q^h ↔ modulus q e ∣ p+shift q e h := by
  unfold shift
  split_ifs with hlow
  · rfl
  · have hx : h=e+(h-e) := by omega
    have split : p+4*q^h = (p+q^(h-e)) + modulus q e*q^(h-e) := by
      conv_lhs => rw [hx, pow_add]
      have hh := congrArg (fun z : ℕ => z*q^(h-e)) (successor (e:=e) hq)
      simp only [Nat.add_mul, one_mul] at hh
      rw [Nat.mul_assoc] at hh
      omega
    rw [split]
    exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).symm

/-- Exact decision at any proposed bound D, including the minimum witness for each exponent. -/
theorem cutoff_iff {q : ℕ} (hq : q.Prime) (p e D : ℕ) :
    Admits p q e D ↔ ∃ h ≤ 2*e, modulus q e ∣ p+shift q e h ∧ 4*q^(height h) ≤ D := by
  constructor
  · rintro ⟨a,u,⟨_,_,hres,hdiv⟩,hD⟩
    obtain ⟨x,y,rfl,rfl,hxy⟩ := (split_product hq).mp hres
    refine ⟨2*x+y,by omega,(reduce_shift hq.pos p _).mp (by simpa [target] using hdiv),?_⟩
    have hb : height (2*x+y) ≤ x+y := by unfold height; omega
    have hpow := Nat.pow_le_pow_right hq.pos hb
    rw [Nat.mul_assoc, ← pow_add] at hD
    omega
  · rintro ⟨h,hle,hdiv,hD⟩
    let x := h/2
    let y := h%2
    have hsum : x+y=height h := by dsimp [x,y,height]; omega
    have hh : 2*x+y=h := by dsimp [x,y]; omega
    have hsmall : x+y≤e := by rw [hsum]; unfold height; omega
    refine ⟨q^x,q^y,⟨Nat.pow_pos hq.pos,Nat.pow_pos hq.pos,
      (split_product hq).mpr ⟨x,y,rfl,rfl,hsmall⟩,?_⟩,?_⟩
    · rw [target,hh]
      exact (reduce_shift hq.pos p h).mpr hdiv
    · rwa [Nat.mul_assoc, ← pow_add, hsum]

theorem mem_spectrum {q e r : ℕ} :
    r ∈ spectrum q e ↔ ∃ h ≤ 2*e, shift q e h=r := by
  simp only [spectrum, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩)
    · exact ⟨j,by omega,by simp [shift,hj]⟩
    · exact ⟨e+j,by omega,by simp [shift]⟩
  · rintro ⟨h,hle,rfl⟩
    by_cases hb : h<e
    · exact Or.inl ⟨h,hb,by simp [shift,hb]⟩
    · exact Or.inr ⟨h-e,by omega,by simp [shift,hb]⟩

/-- The two lists consist of positive, canonical representatives of minus the input. -/
theorem canonical {q e r : ℕ} (hq : q.Prime) (hr : r ∈ spectrum q e) :
    0<r ∧ r<modulus q e := by
  simp only [spectrum, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hr
  have hpos := Nat.pow_pos (n:=e) hq.pos
  unfold modulus
  rcases hr with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
  · have hl := Nat.pow_lt_pow_right hq.one_lt hj
    have hp := Nat.pow_pos (n:=j) hq.pos
    omega
  · have hl := Nat.pow_le_pow_right hq.pos (show j≤e by omega)
    exact ⟨Nat.pow_pos hq.pos,by omega⟩

theorem spectrum_iff {q e p : ℕ} (hq : q.Prime) :
    (∃ a u, Witness p (modulus q e) a u) ↔
      ∃ r ∈ spectrum q e, modulus q e ∣ p+r := by
  constructor
  · rintro ⟨a,u,hw⟩
    obtain ⟨h,hb,hd,_⟩ := (cutoff_iff hq p e (4*a*u)).mp ⟨a,u,hw,le_rfl⟩
    exact ⟨_,mem_spectrum.mpr ⟨h,hb,rfl⟩,hd⟩
  · rintro ⟨r,hr,hd⟩
    obtain ⟨h,hb,rfl⟩ := mem_spectrum.mp hr
    obtain ⟨a,u,hw,_⟩ := (cutoff_iff hq p e _).mpr ⟨h,hb,hd,le_rfl⟩
    exact ⟨a,u,hw⟩

theorem odd_card {q : ℕ} (hq : q.Prime) (hn : q ≠ 2) (e : ℕ) :
    (spectrum q e).card = 2*e+1 := by
  have inj := Nat.pow_right_injective hq.two_le
  have inj4 : Function.Injective (fun j : ℕ => 4*q^j) :=
    fun _ _ hh => inj (Nat.mul_left_cancel (by decide : 0<4) hh)
  unfold spectrum
  rw [Finset.card_union_of_disjoint,Finset.card_image_of_injective _ inj4,
    Finset.card_image_of_injective _ inj,Finset.card_range,Finset.card_range]
  · omega
  · rw [Finset.disjoint_left]
    intro r h₁ h₂
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h₂
    obtain ⟨v,hv⟩ := (hq.odd_of_ne_two hn).pow (n:=j)
    omega

theorem binary_spectrum {e : ℕ} (he : 0<e) :
    spectrum 2 e = (Finset.range (e+2)).image (fun j => 2^j) := by
  ext r
  simp only [spectrum,Finset.mem_union,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩)
    · exact ⟨2+j,by omega,by rw [pow_add]; rfl⟩
    · exact ⟨j,by omega,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    by_cases hb : j≤e
    · exact Or.inr ⟨j,by omega,rfl⟩
    · have heq : j=2+(j-2) := by omega
      exact Or.inl ⟨j-2,by omega,by
        conv_rhs => rw [heq, pow_add]
        rfl⟩

theorem binary_card {e : ℕ} (he : 0<e) : (spectrum 2 e).card=e+2 := by
  rw [binary_spectrum he,Finset.card_image_of_injective _ (Nat.pow_right_injective (by decide : 2≤2)),Finset.card_range]


/-- One bound that works for every input admitting this particular cofactor. -/
def Uniform (q e D : ℕ) : Prop :=
  ∀ p, (∃ a u, Witness p (modulus q e) a u) → Admits p q e D

private theorem identify {k r s : ℕ} (hr : 0<r ∧ r<k) (hs : 0<s ∧ s<k)
    (hd : k ∣ k-r+s) : s=r := by
  obtain ⟨t,ht⟩ := hd
  by_cases hz : t=0
  · subst t; simp at ht; omega
  by_cases ho : t=1
  · subst t; simp at ht; omega
  have hh := Nat.mul_le_mul_left k (show 2≤t by omega)
  omega

private theorem lower_test {q e h D : ℕ} (hq : q.Prime) (hb : h≤2*e)
    (hu : Uniform q e D) :
    ∃ t ≤ 2*e, shift q e t=shift q e h ∧ 4*q^(height t)≤D := by
  let k := modulus q e
  let r := shift q e h
  have hm : r ∈ spectrum q e := mem_spectrum.mpr ⟨h,hb,rfl⟩
  have hc := canonical hq hm
  have hd : k ∣ k-r+r := by rw [Nat.sub_add_cancel (le_of_lt hc.2)]
  have hw := (spectrum_iff hq).mpr ⟨r,hm,hd⟩
  obtain ⟨t,ht,htd,hD⟩ := (cutoff_iff hq _ _ _).mp (hu (k-r) hw)
  exact ⟨t,ht,identify hc (canonical hq (mem_spectrum.mpr ⟨t,ht,rfl⟩)) htd,hD⟩

theorem odd_uniform_iff {q e D : ℕ} (hq : q.Prime) (hn : q≠2) :
    Uniform q e D ↔ 4*q^e ≤ D := by
  constructor
  · intro hu
    obtain ⟨t,ht,heq,hD⟩ := lower_test (h:=2*e) hq le_rfl hu
    have htop : shift q e (2*e) = q^e := by
      simp [shift,show ¬2*e<e by omega,show 2*e-e=e by omega]
    rw [htop] at heq
    by_cases hsmall : t<e
    · rw [shift,if_pos hsmall] at heq
      obtain ⟨v,hv⟩ := (hq.odd_of_ne_two hn).pow (n:=e)
      omega
    · rw [shift,if_neg hsmall] at heq
      have hex := Nat.pow_right_injective hq.two_le heq
      have htall : height t=e := by unfold height; omega
      simpa [htall] using hD
  · intro hD p hw
    obtain ⟨a,u,hw⟩ := hw
    obtain ⟨x,y,ha,hu,hxy⟩ := (split_product hq).mp hw.2.2.1
    refine ⟨a,u,hw,?_⟩
    rw [ha,hu,Nat.mul_assoc,← pow_add]
    exact le_trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hq.pos hxy)) hD

theorem binary_uniform_iff {e D : ℕ} (he : 0<e) :
    Uniform 2 e D ↔ 4*2^(height (e+1)) ≤ D := by
  constructor
  · intro hu
    obtain ⟨t,ht,heq,hD⟩ := lower_test (h:=e+1) Nat.prime_two (by omega) hu
    have hone : shift 2 e (e+1)=2 := by simp [shift]
    rw [hone] at heq
    by_cases hsmall : t<e
    · rw [shift,if_pos hsmall] at heq
      omega
    · rw [shift,if_neg hsmall] at heq
      have hex := Nat.pow_right_injective (by decide : 2≤2) (show 2^(t-e)=2^1 by simpa using heq)
      have : t=e+1 := by omega
      simpa [this] using hD
  · intro hD p hw
    obtain ⟨r,hm,hd⟩ := (spectrum_iff Nat.prime_two).mp hw
    obtain ⟨h,hb,rfl⟩ := mem_spectrum.mp hm
    have build (j : ℕ) (hj : j≤e+1) (heq : shift 2 e j=shift 2 e h) : Admits p 2 e D := by
      apply (cutoff_iff Nat.prime_two _ _ _).mpr
      have hh : height j ≤ height (e+1) := by unfold height; omega
      exact ⟨j,by omega,heq.symm ▸ hd,
        le_trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 0<2) hh)) hD⟩
    by_cases low : h≤e+1
    · exact build h low rfl
    · let j := h-e-2
      have hj : j<e := by dsimp [j]; omega
      apply build j (by omega)
      rw [shift,if_pos hj,shift,if_neg (show ¬h<e by omega)]
      have hex : h-e=2+j := by dsimp [j]; omega
      rw [hex,pow_add]
      rfl


/-- A prime Mersenne cofactor in the stated range has odd e. -/
private theorem odd_binary_exponent {e : ℕ} (he : 0<e) (hk : (modulus 2 e).Prime) :
    Odd e := by
  by_contra hodd
  have heven : e=2*(e/2) := by
    by_contra hne
    exact hodd ⟨e/2,by omega⟩
  have hpow : 2^e % 3 = 1 := by
    rw [heven,pow_mul,Nat.pow_mod]
    norm_num
  have hbase := successor (q:=2) (e:=e) (by decide)
  have hmod := congrArg (fun v : ℕ => v % 3) hbase
  change (modulus 2 e + 1) % 3 = (4*2^e) % 3 at hmod
  rw [Nat.mul_mod, hpow] at hmod
  have hdiv : 3 ∣ modulus 2 e := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have eq := (Nat.dvd_prime hk).mp hdiv
  have hlarge := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤e by omega)
  norm_num at hlarge
  omega

theorem mersenne_square {e : ℕ} (he : 0<e) (hk : (modulus 2 e).Prime) :
    (4*2^(height (e+1)))^2 = 8*(modulus 2 e+1) := by
  obtain ⟨t,ht⟩ := odd_binary_exponent he hk
  have hh : height (e+1)=t+1 := by unfold height; omega
  have hp : 2^e=2^t*2^t*2 := by
    rw [show e=(t+t)+1 by omega,pow_succ,pow_add]
  rw [successor (by decide),hh,pow_succ,hp]
  ring


/-- No two exponents have the same reduced shift for an odd prime base. -/
theorem odd_shift_injective {q e i j : ℕ} (hq : q.Prime) (hn : q≠2)
    (hh : shift q e i=shift q e j) : i=j := by
  have inj := Nat.pow_right_injective hq.two_le
  by_cases hi : i<e <;> by_cases hj : j<e
  · simp only [shift,if_pos hi,if_pos hj] at hh
    exact inj (Nat.mul_left_cancel (by decide : 0<4) hh)
  · simp only [shift,if_pos hi,if_neg hj] at hh
    obtain ⟨v,hv⟩ := (hq.odd_of_ne_two hn).pow (n:=j-e)
    omega
  · simp only [shift,if_neg hi,if_pos hj] at hh
    obtain ⟨v,hv⟩ := (hq.odd_of_ne_two hn).pow (n:=i-e)
    omega
  · simp only [shift,if_neg hi,if_neg hj] at hh
    have := inj hh
    omega

/-- Reachable complementary residues at budget 4*q^m for m at most e. -/
def budgetSpectrum (q e m : ℕ) : Finset ℕ := (Finset.range (2*m+1)).image (shift q e)

theorem prefix_iff {q e m p : ℕ} (hq : q.Prime) (hm : m≤e) :
    Admits p q e (4*q^m) ↔ ∃ r ∈ budgetSpectrum q e m, modulus q e ∣ p+r := by
  rw [cutoff_iff hq]
  simp only [budgetSpectrum,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨h,hb,hd,hD⟩
    have hp : q^(height h) ≤ q^m := by omega
    have hh := (Nat.pow_le_pow_iff_right hq.one_lt).mp hp
    unfold height at hh
    exact ⟨_,⟨h,by omega,rfl⟩,hd⟩
  · rintro ⟨_,⟨h,hb,rfl⟩,hd⟩
    have hh : height h≤m := by unfold height; omega
    exact ⟨h,by omega,hd,Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hq.pos hh)⟩

theorem odd_prefix_card {q : ℕ} (hq : q.Prime) (hn : q≠2) (e m : ℕ) :
    (budgetSpectrum q e m).card=2*m+1 := by
  unfold budgetSpectrum
  exact (Finset.card_image_of_injective _ (fun _ _ hh => odd_shift_injective hq hn hh)).trans
    (Finset.card_range _)

/-- Exact optimum for each class, expressed against any proposed natural bound. -/
theorem odd_class_minimum {q e h p D : ℕ} (hq : q.Prime) (hn : q≠2)
    (hb : h≤2*e) (hd : modulus q e ∣ p+shift q e h) :
    Admits p q e D ↔ 4*q^(height h)≤D := by
  rw [cutoff_iff hq]
  constructor
  · rintro ⟨t,ht,htd,hD⟩
    have ha := canonical hq (mem_spectrum.mpr ⟨h,hb,rfl⟩)
    have hb' := canonical hq (mem_spectrum.mpr ⟨t,ht,rfl⟩)
    have cast := Nat.dvd_iff_mod_eq_zero.mp hd
    have cast' := Nat.dvd_iff_mod_eq_zero.mp htd
    rw [Nat.add_mod] at cast cast'
    rw [Nat.mod_eq_of_lt ha.2] at cast
    rw [Nat.mod_eq_of_lt hb'.2] at cast'
    have hk : 0<modulus q e := by omega
    have hp := Nat.mod_lt p hk
    have aux (r : ℕ) (hr : 0<r ∧ r<modulus q e)
        (hz : (p%modulus q e+r)%modulus q e=0) : p%modulus q e+r=modulus q e := by
      have heq := Nat.dvd_iff_mod_eq_zero.mpr hz
      obtain ⟨u,hu⟩ := heq
      by_cases h0 : u=0
      · subst u; simp at hu; omega
      by_cases h1 : u=1
      · simpa [h1] using hu
      have := Nat.mul_le_mul_left (modulus q e) (show 2≤u by omega)
      omega
    have eqr := (aux _ hb' cast').trans (aux _ ha cast).symm
    have heq := odd_shift_injective hq hn (Nat.add_left_cancel eqr)
    simpa [heq] using hD
  · intro hD
    exact ⟨h,hb,hd,hD⟩

/- A prime input attaining the odd-base optimum and its Egyptian fraction identity. -/
set_option maxRecDepth 8192 in
theorem example_401 :
    Nat.Prime 107 ∧ Nat.Prime 401 ∧ Witness 401 107 27 1 ∧
    (∀ D, Admits 401 3 3 D ↔ 108 ≤ D) ∧
    (4/401 : ℚ) = 1/108 + 1/1604 + 1/10827 := by
  refine ⟨by decide,by decide,?_,?_,by norm_num⟩
  · norm_num [Witness]
  · intro D
    have H := odd_class_minimum (q:=3) (e:=3) (h:=6) (p:=401) (D:=D)
      (by decide) (by decide) (by decide) (by decide)
    simpa [height] using H

#print axioms example_401
#print axioms odd_shift_injective
#print axioms prefix_iff
#print axioms odd_prefix_card
#print axioms odd_class_minimum

#print axioms mersenne_square
#print axioms cutoff_iff
#print axioms spectrum_iff
#print axioms canonical
#print axioms odd_card
#print axioms binary_spectrum
#print axioms binary_card
#print axioms odd_uniform_iff
#print axioms binary_uniform_iff

end Plenum.CofactorSpectrum
