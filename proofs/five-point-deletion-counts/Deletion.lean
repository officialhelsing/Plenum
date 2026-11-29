import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace PairDeletion
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Ordered witnesses are allowed in either order; the two endpoints differ. -/
def Represents (A : Finset G) (r a b : G) : Prop :=
  a ∈ A ∧ b ∈ A ∧ a ≠ b ∧ a + b = r

def UniquePair (A : Finset G) (r : G) : Prop :=
  ∃ a b, Represents A r a b ∧ ∀ x y, Represents A r x y →
    (x = a ∧ y = b) ∨ (x = b ∧ y = a)

def Missing (B : Finset G) (r : G) : Prop :=
  ¬ ∃ a b, Represents B r a b

noncomputable def lost [Fintype G] (A : Finset G) (d : G) : Finset G := by
  classical exact univ.filter fun r => UniquePair A r ∧ Missing (A.erase d) r

theorem unique_lost_iff (A : Finset G) {d r : G} (hd : d ∈ A) :
    (UniquePair A r ∧ Missing (A.erase d) r) ↔
    (r-d ∈ A.erase d ∧ Missing (A.erase d) r) := by
  classical
  have incident : ∀ x y, Represents A r x y → Missing (A.erase d) r →
      x = d ∨ y = d := by
    intro x y h miss
    by_contra! hn
    exact miss ⟨x,y,mem_erase.mpr ⟨hn.1,h.1⟩,mem_erase.mpr ⟨hn.2,h.2.1⟩,h.2.2⟩
  constructor
  · rintro ⟨⟨x,y,h,_⟩,miss⟩
    obtain hxd | hyd := incident x y h miss
    · subst x
      have he : r-d = y := by rw [← h.2.2.2]; abel
      exact ⟨he ▸ mem_erase.mpr ⟨h.2.2.1.symm,h.2.1⟩, miss⟩
    · subst y
      have he : r-d = x := by rw [← h.2.2.2]; abel
      exact ⟨he ▸ mem_erase.mpr ⟨h.2.2.1,h.1⟩, miss⟩
  · rintro ⟨h,miss⟩
    obtain ⟨hne,hm⟩ := mem_erase.mp h
    refine ⟨⟨d,r-d,⟨hd,hm,hne.symm,by abel⟩,?_⟩,miss⟩
    intro x y hxy
    obtain ex | ey := incident x y hxy miss
    · exact Or.inl ⟨ex,by rw [← hxy.2.2.2,ex]; abel⟩
    · exact Or.inr ⟨by rw [← hxy.2.2.2,ey]; abel,ey⟩

theorem loss_le_card_erase [Fintype G] (A : Finset G) {d : G} (hd : d ∈ A) :
    (lost A d).card ≤ (A.erase d).card := by
  classical
  apply card_le_card_of_injOn (fun r => r-d)
  · intro r hr
    exact ((unique_lost_iff A hd).mp (mem_filter.mp hr).2).1
  · exact (sub_left_injective).injOn

/-- A cached one-bit singleton test and the surviving partner decide a fresh query. -/
theorem singleton_bit_query (A : Finset G) {r d : G} (hd : d ∈ A) :
    (UniquePair A r ∧ Missing (A.erase d) r) ↔
    (UniquePair A r ∧ r-d ∈ A.erase d) := by
  constructor
  · intro h
    exact ⟨h.1,((unique_lost_iff A hd).mp h).1⟩
  · rintro ⟨hu,hp⟩
    refine ⟨hu,?_⟩
    obtain ⟨a,b,_,only⟩ := hu
    obtain ⟨hne,hmem⟩ := mem_erase.mp hp
    have marked := only d (r-d) ⟨hd,hmem,hne.symm,by abel⟩
    rintro ⟨x,y,h⟩
    obtain ⟨hx,hxA⟩ := mem_erase.mp h.1
    obtain ⟨hy,hyA⟩ := mem_erase.mp h.2.1
    have other := only x y ⟨hxA,hyA,h.2.2⟩
    rcases marked with ⟨h₁,_⟩ | ⟨h₁,_⟩ <;>
      rcases other with ⟨h₂,h₃⟩ | ⟨h₂,h₃⟩ <;> grind

section Critical
variable {n : ℕ} [NeZero n]

private theorem double_cases {r x : ZMod n} (h : x+x=r) :
    2*x.val = r.val ∨ 2*x.val = r.val+n := by
  have hx := x.val_lt
  have eq := congrArg ZMod.val h
  rw [ZMod.val_add] at eq
  by_cases small : x.val+x.val < n
  · rw [Nat.mod_eq_of_lt small] at eq
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ x.val+x.val),
      Nat.mod_eq_of_lt (by omega)] at eq
    omega

private theorem fixed_bound (I : Finset (ZMod n)) (r : ZMod n)
    (h : ∀ x ∈ I, x+x=r) : I.card ≤ 2*(n/2+1)-n := by
  have two : I.card ≤ 2 := by
    refine (card_le_card_of_injOn (t := {r.val,r.val+n}) (fun x : ZMod n => 2*x.val)
      (fun x hx => ?_) (fun x _ y _ he => ?_)).trans card_le_two
    · simpa using double_cases (h x hx)
    · apply ZMod.val_injective
      change 2*x.val = 2*y.val at he
      omega
  by_cases odd : n % 2 = 1
  · have one : I.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      apply ZMod.val_injective
      rcases double_cases (h x hx) with h₁ | h₁ <;>
        rcases double_cases (h y hy) with h₂ | h₂ <;> omega
    omega
  · omega

private def reflection (r : ZMod n) : ZMod n ↪ ZMod n :=
  ⟨fun x => r-x, fun _ _ e => sub_right_inj.mp e⟩

/-- At critical size a missing restricted sum forces the reflection to cover
the group together with B. Their overlap has exactly the allowed number of halves. -/
private theorem saturation (B : Finset (ZMod n)) (r : ZMod n)
    (size : B.card = n/2+1) (miss : Missing B r) :
    B ∪ B.map (reflection r) = univ ∧
    (B ∩ B.map (reflection r)).card = 2*(n/2+1)-n ∧
    ∀ x ∈ B ∩ B.map (reflection r), x+x=r := by
  have fixed : ∀ x ∈ B ∩ B.map (reflection r), x+x=r := by
    intro x hx
    obtain ⟨hxB, hm⟩ := mem_inter.mp hx
    obtain ⟨y,hy,e⟩ := mem_map.mp hm
    change r-y=x at e
    have sum : x+y=r := by rw [← e]; abel
    by_cases he : x=y
    · simpa only [← he] using sum
    · exact False.elim (miss ⟨x,y,hxB,hy,he,sum⟩)
  have hi := fixed_bound _ _ fixed
  have hc := card_union_add_card_inter B (B.map (reflection r))
  rw [card_map,size] at hc
  have hu := card_le_univ (B ∪ B.map (reflection r))
  rw [ZMod.card] at hu
  refine ⟨eq_univ_of_card _ ?_,by omega,fixed⟩
  rw [ZMod.card]
  omega

private theorem character_equation (χ : AddChar (ZMod n) ℂ) (B : Finset (ZMod n))
    (r : ZMod n) (size : B.card=n/2+1) (miss : Missing B r) :
    (∑ x ∈ B, χ (-(x+x))) * (χ r)^2 + (∑ x ∈ B, χ (x+x)) -
      (∑ x : ZMod n, χ (x+x)) = ((2*(n/2+1)-n : ℕ) : ℂ) * χ r := by
  classical
  obtain ⟨cover,count,fixed⟩ := saturation B r size miss
  let f := fun x : ZMod n => χ (x+x)
  have eqn := sum_union_inter (s₁ := B) (s₂ := B.map (reflection r)) (f := f)
  rw [cover] at eqn
  have isum : ∑ x ∈ B ∩ B.map (reflection r), f x =
      ((2*(n/2+1)-n : ℕ) : ℂ) * χ r := by
    calc
      _ = ∑ _x ∈ B ∩ B.map (reflection r), χ r :=
        sum_congr rfl fun x hx => congrArg χ (fixed x hx)
      _ = _ := by simp [count, nsmul_eq_mul]
  have rsum : ∑ x ∈ B.map (reflection r), f x =
      (∑ x ∈ B, χ (-(x+x))) * (χ r)^2 := by
    rw [sum_map, sum_mul]
    apply sum_congr rfl
    intro x _
    change χ ((r-x)+(r-x)) = _
    rw [show (r-x)+(r-x)= -(x+x)+(r+r) by abel]
    simp only [AddChar.map_add_eq_mul,pow_two]
  rw [isum,rsum] at eqn
  change _ + _ = _ + _ at eqn
  change _ + (∑ x ∈ B, f x) - (∑ x : ZMod n, f x) = _
  linear_combination -eqn

private theorem root_alternative {a b c u v w : ℂ} (hc : c ≠ 0)
    (hu : a*u^2+b=c*u) (hv : a*v^2+b=c*v) (hw : a*w^2+b=c*w)
    (huv : u ≠ v) : w=u ∨ w=v := by
  have diff (x y : ℂ) (hx : a*x^2+b=c*x) (hy : a*y^2+b=c*y) :
      (x-y)*(a*(x+y)-c)=0 := by linear_combination hx-hy
  have h₁ := (mul_eq_zero.mp (diff u v hu hv)).resolve_left (sub_ne_zero.mpr huv)
  by_cases hwu : w=u
  · exact Or.inl hwu
  · have h₂ := (mul_eq_zero.mp (diff w u hw hu)).resolve_left (sub_ne_zero.mpr hwu)
    have ha : a ≠ 0 := by intro e; simp [e] at h₁; exact hc h₁
    apply Or.inr
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_left ha
    linear_combination h₂-h₁

/-- For every cyclic group and every B of size floor(n/2)+1, there are at
most two residues with no unordered representation by distinct elements of B. -/
theorem critical_missing_le_two (B : Finset (ZMod n)) (size : B.card=n/2+1) :
    (univ.filter (fun r => decide (∀ x ∈ B, ∀ y ∈ B, x+y=r → x=y))).card ≤ 2 := by
  classical
  let S := univ.filter (fun r => decide (∀ x ∈ B, ∀ y ∈ B, x+y=r → x=y))
  change S.card ≤ 2
  let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have prim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  let χ := AddChar.zmodChar n prim.pow_eq_one
  have inj : Function.Injective χ := by
    intro x y h
    exact ZMod.val_injective n (prim.pow_inj x.val_lt y.val_lt h)
  have eqn (r : ZMod n) (hr : r ∈ S) := by
    have clean : ∀ x ∈ B, ∀ y ∈ B, x+y=r → x=y := by simpa [S] using hr
    have miss : Missing B r := by
      rintro ⟨x,y,h⟩
      exact h.2.2.1 (clean x h.1 y h.2.1 h.2.2.2)
    exact character_equation χ B r size miss
  by_cases h : S.card ≤ 1
  · omega
  · obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (by omega : 1 < S.card)
    refine (card_le_card (t := {u,v}) ?_).trans card_le_two
    intro w hw
    have hc : ((2*(n/2+1)-n : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (by omega : 2*(n/2+1)-n ≠ 0)
    have E (r) (hr : r ∈ S) := eqn r hr
    simp_rw [add_sub_assoc] at E
    simpa only [mem_insert,mem_singleton,inj.eq_iff] using
      root_alternative hc (E u hu) (E v hv) (E w hw) (fun e => ne (inj e))

theorem critical_loss_le_two (A : Finset (ZMod n)) {d : ZMod n} (hd : d ∈ A)
    (size : A.card=n/2+2) : (lost A d).card ≤ 2 := by
  classical
  refine (card_le_card ?_).trans (critical_missing_le_two (A.erase d) ?_)
  · intro r hr
    simp only [mem_filter,mem_univ,true_and,decide_eq_true_eq]
    intro x hx y hy hs
    by_contra ne
    exact (mem_filter.mp hr).2.2 ⟨x,y,hx,hy,ne,hs⟩
  · rw [card_erase_of_mem hd,size]
    omega

#print axioms critical_loss_le_two
#print axioms unique_lost_iff
#print axioms singleton_bit_query

end Critical
end PairDeletion
