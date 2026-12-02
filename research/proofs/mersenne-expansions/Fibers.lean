import Std

/-! Exact witness multiplicities for Mersenne shifted cofactors. Lean 4.24.0. -/
namespace MersenneFibers

def modulus (h : Nat) := 2 ^ h - 1
def residue (h j : Nat) := modulus h - 2 ^ j
def Witness (h p a u : Nat) : Prop :=
  0 < a ∧ 0 < u ∧ 4 * a * u ∣ modulus h + 1 ∧ modulus h ∣ p + a * (4 * a * u)

private theorem successor_modulus (h : Nat) : modulus h + 1 = 2 ^ h := by
  unfold modulus
  have := Nat.two_pow_pos h
  omega

private theorem power_factors {a b n : Nat} (prod : a * b = 2 ^ n) :
    ∃ x y, a = 2 ^ x ∧ b = 2 ^ y ∧ x + y = n := by
  induction n generalizing a b with
  | zero =>
    have one : a * b = 1 := prod
    have ab := Nat.eq_one_of_mul_eq_one_right one
    have ba := Nat.eq_one_of_mul_eq_one_left one
    exact ⟨0, 0, by omega, by omega, rfl⟩
  | succ n ih =>
    rw [Nat.pow_succ] at prod
    have par := congrArg (fun t => t % 2) prod
    change a * b % 2 = 2 ^ n * 2 % 2 at par
    rw [Nat.mul_mod] at par
    by_cases he : a % 2 = 0
    · have hhalf : a = a / 2 * 2 := by omega
      have reduced : (a / 2 * b) * 2 = 2 ^ n * 2 := by
        calc
          _ = (a / 2 * 2) * b := by ac_rfl
          _ = _ := by rwa [← hhalf]
      obtain ⟨x, y, ax, bys, sum⟩ := ih (by omega : a / 2 * b = 2 ^ n)
      exact ⟨x+1, y, by rw [Nat.pow_succ, ← ax, ← hhalf], bys, by omega⟩
    · have ha : a % 2 = 1 := by omega
      have hb : b % 2 = 0 := by simpa [ha] using par
      have hhalf : b = b / 2 * 2 := by omega
      have reduced : (a * (b / 2)) * 2 = 2 ^ n * 2 := by
        rwa [Nat.mul_assoc, ← hhalf]
      obtain ⟨x, y, axs, bsy, sum⟩ := ih (by omega : a * (b / 2) = 2 ^ n)
      exact ⟨x, y+1, axs, by rw [Nat.pow_succ, ← bsy, ← hhalf], by omega⟩

private theorem power_of_dvd {a h : Nat} (d : a ∣ 2 ^ h) : ∃ x, a = 2 ^ x := by
  obtain ⟨b, hb⟩ := d
  obtain ⟨x, _, hx, _, _⟩ := power_factors hb.symm
  exact ⟨x, hx⟩

private theorem divisor_power (x y : Nat) : 4 * 2^x * 2^y = 2^(2+x+y) := by
  simp [Nat.pow_add]
private theorem shift_power (x y : Nat) : 2^x * (4 * 2^x * 2^y) = 2^(2+2*x+y) := by
  rw [show 2+2*x+y = x+(2+x+y) by omega, Nat.pow_add, ← divisor_power]

private theorem small_power {h j : Nat} (hh : 3 ≤ h) (hj : j < h) :
    2 ^ j < modulus h := by
  let t := h - 1
  have ht : h = t + 1 := by dsimp [t]; omega
  have hjt : j ≤ t := by omega
  have hone : 1 ≤ t := by omega
  have lower := Nat.pow_le_pow_right (by decide : 0 < 2) hone
  have upper := Nat.pow_le_pow_right (by decide : 0 < 2) hjt
  unfold modulus
  rw [ht, Nat.pow_succ]
  change 2 ≤ 2 ^ t at lower
  omega

private theorem base_residue {k p v : Nat} (hv : 0 < v) (hlt : v < k) :
    k ∣ p + v ↔ p % k = k - v := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt hlt]
  have hr := Nat.mod_lt p (by omega : 0 < k)
  by_cases h : p % k + v < k
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega : k ≤ p % k + v),
        Nat.mod_eq_of_lt (by omega : p % k + v - k < k)]
    omega

private theorem wrap (h p t : Nat) :
    modulus h ∣ p + 2^(h+t) ↔ modulus h ∣ p + 2^t := by
  rw [Nat.pow_add, ← successor_modulus h, Nat.add_mul, Nat.one_mul,
      show p + (modulus h * 2 ^ t + 2 ^ t) = (p + 2 ^ t) + modulus h * 2 ^ t by omega]
  exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right _ _)).symm

private def reduced (h e : Nat) := if e < h then e else e - h

private theorem shift_residue {h e p : Nat} (hh : 3 ≤ h) (he : e < 2*h) :
    modulus h ∣ p + 2^e ↔ p % modulus h = residue h (reduced h e) := by
  unfold reduced residue
  split
  next lt => exact base_residue (Nat.two_pow_pos _) (small_power hh lt)
  next ge =>
    have sub : e-h < h := by omega
    have eqn : e = h + (e-h) := by omega
    calc
      _ ↔ modulus h ∣ p + 2^(e-h) := by
        conv => lhs; rw [eqn]
        exact wrap h p (e-h)
      _ ↔ _ := base_residue (Nat.two_pow_pos _) (small_power hh sub)

theorem residue_injective {h i j : Nat} (hh : 3 ≤ h) (hi : i < h) (hj : j < h)
    (eqr : residue h i = residue h j) : i = j := by
  have := small_power hh hi
  have := small_power hh hj
  unfold residue at eqr
  have eqp : 2^i = 2^j := by omega
  simpa only [Nat.log2_two_pow] using congrArg Nat.log2 eqp

private def Diagonal (h j x y : Nat) : Prop :=
  2+x+y ≤ h ∧ (2+2*x+y = j ∨ 2+2*x+y = h+j)

private theorem classify {h p a u : Nat} (hh : 3 ≤ h) :
    Witness h p a u ↔ ∃ j x y, j < h ∧ p % modulus h = residue h j ∧
      a = 2^x ∧ u = 2^y ∧ Diagonal h j x y := by
  constructor
  · rintro ⟨_, _, d, s⟩
    rw [successor_modulus] at d
    obtain ⟨x, rfl⟩ := power_of_dvd (Nat.dvd_trans
      (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left a 4) u) d)
    obtain ⟨y, rfl⟩ := power_of_dvd (Nat.dvd_trans (Nat.dvd_mul_left u _) d)
    rw [divisor_power, Nat.pow_dvd_pow_iff_le_right (by decide)] at d
    rw [shift_power, shift_residue hh (by omega)] at s
    refine ⟨reduced h (2+2*x+y), x, y, ?_, s, rfl, rfl, d, ?_⟩ <;>
      unfold reduced <;> split <;> omega
  · rintro ⟨j, x, y, hj, res, rfl, rfl, bound, diag⟩
    refine ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, ?_, ?_⟩
    · rw [successor_modulus, divisor_power]
      exact (Nat.pow_dvd_pow_iff_le_right (by decide)).mpr bound
    · rw [shift_power, shift_residue hh (by omega)]
      have eqj : reduced h (2+2*x+y) = j := by unfold reduced; split <;> omega
      rwa [eqj]

/-- Number of indices in the two diagonals. -/
def fiberSize (h j : Nat) := (h-j)/2 + j/2

private def exponents (h j i : Nat) : Nat × Nat :=
  let left := (h-j)/2
  if i < left then (i+j, h-2-2*i-j)
  else (i-left, j-2-2*(i-left))

private def rank (h j x y : Nat) :=
  if 2+2*x+y < h then (h-j)/2+x else x-j

private theorem at_sound {h j i : Nat} (hj : j < h) (hi : i < fiberSize h j) :
    Diagonal h j (exponents h j i).1 (exponents h j i).2 := by
  unfold fiberSize at hi
  unfold exponents Diagonal
  dsimp only
  split <;> simp only <;> omega

private theorem rank_at {h j i : Nat} (hj : j < h) (hi : i < fiberSize h j) :
    rank h j (exponents h j i).1 (exponents h j i).2 = i := by
  unfold fiberSize at hi
  unfold exponents rank
  dsimp only
  split <;> simp only <;> split <;> omega

private theorem diagonal_inverse {h j x y : Nat} (hj : j < h) (hd : Diagonal h j x y) :
    rank h j x y < fiberSize h j ∧ exponents h j (rank h j x y) = (x,y) := by
  unfold Diagonal at hd
  unfold rank fiberSize exponents
  dsimp only
  split <;> split <;> simp only [Prod.mk.injEq] <;> omega

/-- The ordered pair at the indicated position in the fiber. -/
def witnessAt (h j i : Nat) : Nat × Nat :=
  (2^(exponents h j i).1, 2^(exponents h j i).2)

/-- Exact multiplicity in the original divisibility variables: well-defined,
injective, and onto all ordered witnesses, with a finite initial segment as domain. -/
theorem fiber_bijection {h p j : Nat} (hh : 3 ≤ h) (hj : j < h)
    (res : p % modulus h = residue h j) :
    (∀ i : Fin (fiberSize h j),
      Witness h p (witnessAt h j i.val).1 (witnessAt h j i.val).2) ∧
    (∀ i l : Fin (fiberSize h j), witnessAt h j i.val = witnessAt h j l.val → i = l) ∧
    (∀ a u, Witness h p a u → ∃ i : Fin (fiberSize h j), witnessAt h j i.val = (a,u)) := by
  constructor
  · intro i
    exact (classify hh).mpr ⟨j, _, _, hj, res, rfl, rfl, at_sound hj i.isLt⟩
  constructor
  · intro i l he
    have hx := congrArg (fun t : Nat × Nat => Nat.log2 t.1) he
    have hy := congrArg (fun t : Nat × Nat => Nat.log2 t.2) he
    simp only [witnessAt, Nat.log2_two_pow] at hx hy
    apply Fin.ext
    rw [← rank_at hj i.isLt, hx, hy, rank_at hj l.isLt]
  · intro a u w
    obtain ⟨q,x,y,hq,rq,rfl,rfl,hd⟩ := (classify hh).mp w
    have eqj := residue_injective hh hq hj (rq.symm.trans res)
    subst q
    obtain ⟨lt,inv⟩ := diagonal_inverse hj hd
    exact ⟨⟨_,lt⟩, by simp [witnessAt, inv]⟩

theorem spectrum {h p : Nat} (hh : 3 ≤ h) :
    (∃ a u, Witness h p a u) ↔ ∃ j, j < h ∧ p % modulus h = residue h j := by
  constructor
  · rintro ⟨a,u,w⟩
    obtain ⟨j,_,_,hj,rj,_⟩ := (classify hh).mp w
    exact ⟨j,hj,rj⟩
  · rintro ⟨j,hj,rj⟩
    have nonempty : 0 < fiberSize h j := by unfold fiberSize; omega
    exact ⟨_, _, (fiber_bijection hh hj rj).1 ⟨0,nonempty⟩⟩

theorem odd_size {h j : Nat} (hj : j < h) (odd : h % 2 = 1) :
    fiberSize h j = (h-1)/2 := by unfold fiberSize; omega

theorem even_size {h j : Nat} (hj : j < h) (even : h % 2 = 0) :
    fiberSize h j = if j % 2 = 0 then h/2 else h/2-1 := by
  unfold fiberSize; split <;> omega

/-- Exactly the shifts that actually occur, including the two end conditions. -/
theorem shift_spectrum {h p j s : Nat} (hh : 3 ≤ h) (hj : j < h)
    (res : p % modulus h = residue h j) :
    (∃ a u, Witness h p a u ∧ a * (4*a*u) = s) ↔
      (2 ≤ j ∧ s = 2^j) ∨ (j+2 ≤ h ∧ s = 2^(h+j)) := by
  constructor
  · rintro ⟨a,u,w,hs⟩
    obtain ⟨q,x,y,hq,rq,rfl,rfl,hd⟩ := (classify hh).mp w
    have eqj := residue_injective hh hq hj (rq.symm.trans res)
    subst q
    rw [shift_power] at hs
    obtain ⟨bound, low | high⟩ := hd
    · exact Or.inl ⟨by omega, by rw [← hs, low]⟩
    · exact Or.inr ⟨by omega, by rw [← hs, high]⟩
  · rintro (⟨low,rfl⟩ | ⟨high,rfl⟩)
    · have e : 2+2*0+(j-2) = j := by omega
      exact ⟨2^0, 2^(j-2), (classify hh).mpr
        ⟨j,0,j-2,hj,res,rfl,rfl,by omega,Or.inl e⟩, by rw [shift_power, e]⟩
    · have e : 2+2*j+(h-2-j) = h+j := by omega
      exact ⟨2^j, 2^(h-2-j), (classify hh).mpr
        ⟨j,j,h-2-j,hj,res,rfl,rfl,by omega,Or.inr e⟩, by rw [shift_power, e]⟩

theorem at_1201 :
    witnessAt 5 3 0 = (8,1) ∧ witnessAt 5 3 1 = (1,2) ∧
    1201 % modulus 5 = residue 5 3 ∧ fiberSize 5 3 = 2 := by decide

/-- The positive Egyptian fraction identities, checked after clearing denominators. -/
def UnitSum (p x y z : Nat) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ 4*x*y*z = p*(x*y + x*z + y*z)

/-- A split in the order (abu, pacu, pbcu) of the usual Type II construction. -/
def Split (h p s X Y Z : Nat) : Prop :=
  ∃ a u b c g : Nat, Witness h p a u ∧ 0<b ∧ 0<c ∧
    4*a*u*b=p+g ∧ a+b=c*g ∧ modulus h+1=4*a*u*c ∧
    s=a*(4*a*u) ∧ X=a*b*u ∧ Y=p*a*c*u ∧ Z=p*b*c*u

/-- The parameter recovery argument follows Lemma 2 of the 76,441 paper. -/
theorem realizes {h p a u : Nat} (hp : 0<p) (w : Witness h p a u) :
    ∃ X Y Z, Split h p (a*(4*a*u)) X Y Z := by
  obtain ⟨ha,hu,⟨c,hc⟩,⟨g,hg⟩⟩ := w
  have cp : 0<c := by cases c <;> simp_all
  let d := 4*a*u
  have ident : (c*g)*d=a*d+(p+g) := by
    have e := congrArg (fun n => n*g) hc
    dsimp [d]
    grind
  have gt : a<c*g := by
    by_cases yes : a<c*g
    · exact yes
    · have := Nat.mul_le_mul_right d (by omega : c*g≤a)
      omega
  let b := c*g-a
  have ab : a+b=c*g := by dsimp [b]; omega
  have bd : b*d=p+g := by rw [← ab,Nat.add_mul] at ident; omega
  exact ⟨_,_,_,a,u,b,c,g,⟨ha,hu,⟨c,hc⟩,⟨g,hg⟩⟩,by dsimp [b]; omega,
    cp,(Nat.mul_comm d b).trans bd,ab,hc,rfl,rfl,rfl,rfl⟩

theorem split_equations {h p s X Y Z : Nat} (hp : 0<p) (sp : Split h p s X Y Z) :
    UnitSum p X Y Z ∧ 4*Y=p*(modulus h+1) ∧
    4*modulus h*X=p*(modulus h+1)+s ∧ s*Z=4*Y*X ∧ 0<s := by
  obtain ⟨a,u,b,c,g,w,hb,hc,bd,ab,dc,rfl,rfl,rfl,rfl⟩ := sp
  obtain ⟨ha,hu,_,_⟩ := w
  have G : modulus h*g=p+a*(4*a*u) := by
    have e := congrArg (fun n => n*g) dc
    change (modulus h+1)*g = 4*a*u*c*g at e
    rw [Nat.mul_assoc (4*a*u) c g, ← ab, Nat.mul_add, bd, Nat.add_mul, Nat.one_mul] at e
    grind
  have core : 4*a*u*b*c=p*c+(a+b) := by rw [bd,Nat.add_mul,ab,Nat.mul_comm g c]
  have identity := congrArg (fun n => n*(p*p*a*b*c*u*u)) core
  have xeq := congrArg (fun n => modulus h*n) bd
  refine ⟨⟨Nat.mul_pos (Nat.mul_pos ha hb) hu, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp ha) hc) hu,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp hb) hc) hu, ?_⟩, ?_, ?_, ?_, ?_⟩
  · grind only
  · rw [dc]; ac_rfl
  · grind only
  · ac_rfl
  · exact Nat.mul_pos ha (Nat.mul_pos (Nat.mul_pos (by decide) ha) hu)

/-- Equality of shifts is exactly equality of the ordered denominator triples. -/
theorem split_collision {h p s t X Y Z U V W : Nat} (hh : 3≤h) (hp : 0<p)
    (one : Split h p s X Y Z) (two : Split h p t U V W) :
    s=t ↔ X=U ∧ Y=V ∧ Z=W := by
  obtain ⟨_,y1,x1,z1,hs⟩ := split_equations hp one
  obtain ⟨_,y2,x2,z2,_⟩ := split_equations hp two
  have km := small_power hh (by omega : 0<h)
  have pos : 0 < 4*modulus h := by omega
  constructor
  · rintro rfl
    have ex := Nat.eq_of_mul_eq_mul_left pos (x1.trans x2.symm)
    have ey : Y=V := by omega
    subst U; subst V
    exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_left hs (z1.trans z2.symm)⟩
  · rintro ⟨rfl,_,_⟩; omega

theorem distinguished {h p s X Y Z : Nat} (hh : 3≤h) (hp : 1<p)
    (odd : p%2=1) (sp : Split h p s X Y Z) : (¬p ∣ X) ∧ p ∣ Y ∧ p ∣ Z := by
  obtain ⟨_,_,eqx,_,_⟩ := split_equations (by omega) sp
  obtain ⟨a,u,b,c,g,w,_,_,_,_,_,rfl,rfl,rfl,rfl⟩ := sp
  refine ⟨?_, ?_, ?_⟩
  · intro dx
    have ds : p ∣ a*(4*a*u) := by
      apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right p (modulus h+1))).mpr
      rw [← eqx]
      exact Nat.dvd_mul_left_of_dvd dx _
    obtain ⟨_,x,y,_,_,rfl,rfl,_⟩ := (classify hh).mp w
    rw [shift_power] at ds
    obtain ⟨v,hv⟩ := power_of_dvd ds
    cases v with
    | zero => simp_all
    | succ n => simp [hv,Nat.pow_succ] at odd
  · rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.dvd_mul_right _ _
  · rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.dvd_mul_right _ _

theorem unordered_collision {h p s t X Y Z U V W : Nat} (hh : 3≤h) (hp : 1<p)
    (odd : p%2=1) (one : Split h p s X Y Z) (two : Split h p t U V W) :
    s=t ↔ [X,Y,Z].Perm [U,V,W] := by
  constructor
  · intro same
    obtain ⟨rfl,rfl,rfl⟩ := (split_collision hh (by omega) one two).mp same
    exact List.Perm.refl _
  · intro perm
    obtain ⟨nx,_,_⟩ := distinguished hh hp odd one
    obtain ⟨_,dv,dw⟩ := distinguished hh hp odd two
    have mem : X ∈ [U,V,W] := perm.mem_iff.mp (by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    have ex : X=U := by
      rcases mem with e | e | e
      · exact e
      · exact False.elim (nx (e ▸ dv))
      · exact False.elim (nx (e ▸ dw))
    obtain ⟨_,_,e1,_,_⟩ := split_equations (by omega) one
    obtain ⟨_,_,e2,_,_⟩ := split_equations (by omega) two
    rw [ex] at e1
    omega

theorem expansion_spectrum {h p j s : Nat} (hh : 3≤h) (hp : 0<p) (hj : j<h)
    (res : p % modulus h = residue h j) :
    (∃ X Y Z, Split h p s X Y Z) ↔
      (2 ≤ j ∧ s=2^j) ∨ (j+2 ≤ h ∧ s=2^(h+j)) := by
  rw [← shift_spectrum hh hj res]
  constructor
  · rintro ⟨_,_,_,a,u,_,_,_,w,_,_,_,_,_,rfl,_,_,_⟩
    exact ⟨a,u,w,rfl⟩
  · rintro ⟨a,u,w,rfl⟩
    exact realizes hp w

theorem expansions_1201 :
    UnitSum 1201 312 9608 46839 ∧ UnitSum 1201 310 9608 1489240 := by
  unfold UnitSum
  decide

#print axioms fiber_bijection
#print axioms spectrum
#print axioms residue_injective
#print axioms odd_size
#print axioms even_size
#print axioms at_1201
#print axioms shift_spectrum
#print axioms expansions_1201
#print axioms realizes
#print axioms split_equations
#print axioms split_collision
#print axioms distinguished
#print axioms unordered_collision
#print axioms expansion_spectrum

end MersenneFibers
