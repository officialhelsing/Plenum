import ExactRepair
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

/- Visible support for Sparse Audit. A matrix is used through its XOR map
   and the short representatives available after protected columns are removed. -/
namespace SparseAudit.Visible
open Finset ExactRepair
open scoped Classical
noncomputable section

variable {T K L R I : Type} {Q c : ℕ}

abbrev Bits (U : Type) := U → Bool
def plus {U : Type} (x y : Bits U) : Bits U := fun j => x j ^^ y j

theorem cancel {U : Type} (x y : Bits U) : plus (plus x y) y = x := by
  funext i
  simp [plus]

theorem cancel' {U : Type} (x y : Bits U) : plus x (plus x y) = y := by
  funext i
  simp [plus]

theorem swap {U : Type} (x y : Bits U) : plus x y = plus y x := by
  funext i
  exact Bool.xor_comm _ _

def wt {U : Type} [Fintype U] (z : Bits U) := distance (fun _ => false) z

theorem cost {U : Type} [Fintype U] (x z : Bits U) :
    distance x (plus x z) = wt z := by
  unfold wt distance
  apply sum_congr rfl
  intro i _
  unfold plus
  cases x i <;> cases z i <;> simp

variable [Fintype T] [Fintype K]

structure Code (T K L : Type) [Fintype T] [Fintype K] (Q : ℕ) where
  syn : Bits T → Bits K
  add : ∀ x y, syn (plus x y) = plus (syn x) (syn y)
  name : L → Bits K
  inj : Function.Injective name
  span : ∀ B : Finset T, B.card ≤ Q → ∀ d : Bits K,
    ∃ z, syn z = d ∧ wt z ≤ Fintype.card K ∧ ∀ i ∈ B, z i = false

structure Cell (D : Code T K L Q) where
  label : L
  word : Bits T
  valid : D.syn word = D.name label

variable {D : Code T K L Q}

theorem cell_inj (D : Code T K L Q) :
    Function.Injective (Cell.word (D:=D)) := by
  rintro ⟨x,a,ha⟩ ⟨y,b,hb⟩ e
  change a=b at e
  subst b
  have eq := D.inj (ha.symm.trans hb)
  subst y
  rfl

instance (D : Code T K L Q) : Fintype (Cell D) :=
  Fintype.ofInjective _ (cell_inj D)

theorem has_cell (D : Code T K L Q) [Nonempty L] : Nonempty (Cell D) := by
  obtain ⟨l⟩ := (inferInstance : Nonempty L)
  obtain ⟨x,h,_⟩ := D.span ∅ (by simp) (D.name l)
  exact ⟨⟨l,x,h⟩⟩

/-- Choose one correction per syndrome difference, independent of the word. -/
theorem change_label (D : Code T K L Q) (B : Finset T) (small : B.card≤Q)
    (f : L → L) (inv : Function.Involutive f) :
    ∃ g : Cell D → Cell D, Function.Involutive g ∧
      ∀ x, (g x).label = f x.label ∧
        (∀ j ∈ B, (g x).word j=x.word j) ∧ distance x.word (g x).word ≤ Fintype.card K := by
  choose mask ok using D.span B small
  let diff := fun l => plus (D.name l) (D.name (f l))
  have rev (l) : diff (f l) = diff l := by
    unfold diff
    rw [inv l,swap]
  let g : Cell D → Cell D := fun x =>
    ⟨f x.label, plus x.word (mask (diff x.label)), by
      rw [D.add,x.valid,(ok _).1]
      exact cancel' _ _⟩
  refine ⟨g,?_,fun x => ⟨rfl,?_,?_⟩⟩
  · intro x
    apply cell_inj D
    change plus (plus x.word (mask (diff x.label))) (mask (diff (f x.label)))=x.word
    rw [rev,cancel]
  · intro j hj
    change (x.word j ^^ mask (diff x.label) j) = x.word j
    rw [(ok _).2.2 j hj,Bool.xor_false]
  · change distance x.word (plus x.word (mask (diff x.label))) ≤ _
    rw [cost]
    exact (ok _).2.1

/-- A request for a tag bit has a different repair: the syndrome stays fixed. -/
theorem change_tag (D : Code T K L Q) (B : Finset T) (small : B.card≤Q)
    (t : T) (ht : t ∈ B) :
    ∃ g : Cell D → Cell D, Function.Involutive g ∧
      ∀ x, (g x).label = x.label ∧ Edit (· ∈ B) t (1+Fintype.card K) x.word (g x).word := by
  let u : Bits T := fun j => if j=t then true else false
  obtain ⟨z,hz,w,fix⟩ := D.span B small (D.syn u)
  let g : Cell D → Cell D := fun x =>
    ⟨x.label, plus (plus x.word u) z, by rw [D.add,D.add,hz,cancel,x.valid]⟩
  refine ⟨g,?_,fun x => ⟨rfl,?_,?_,?_⟩⟩
  · intro x
    apply cell_inj D
    change plus (plus (plus (plus x.word u) z) u) z=x.word
    funext i
    unfold plus
    cases x.word i <;> cases u i <;> cases z i <;> decide
  · change x.word t ≠ (x.word t ^^ u t ^^ z t)
    rw [fix t ht]
    simp [u]
  · intro i hi ne
    change x.word i = (x.word i ^^ u i ^^ z i)
    simp [u,ne,fix i hi]
  · have wu : wt u=1 := by simp [wt,distance,u]
    apply (triangle x.word (plus x.word u) (plus (plus x.word u) z)).trans
    rw [cost,cost,wu]
    exact Nat.add_le_add_left w _

variable [Fintype R] [Fintype I]

abbrev Address (I R T : Type) := I ⊕ (R × T)
abbrev Readings (D : Code T K L Q) (R : Type) := R → Cell D

/-- XOR of regional readings. A region can return zero away from its addresses. -/
def read (a : R → L → Bits I) (x : Readings D R) (i : I) : Bool :=
  decide ((∑ r, (a r (x r).label i).toNat) % 2 = 1)

def visible (a : R → L → Bits I) (x : Readings D R) : Bits (Address I R T) :=
  Sum.elim (read a x) (fun p => (x p.1).word p.2)

omit [Fintype I] in
theorem visible_inj (D : Code T K L Q) (a : R → L → Bits I) :
    Function.Injective (visible (D:=D) a) := by
  intro x y h
  funext r
  apply cell_inj D
  funext t
  exact congrFun h (Sum.inr (r,t))

omit [Fintype I] in
theorem read_eq (a : R → L → Bits I) (x y : Readings D R) (r : R)
    (off : ∀ s, s ≠ r → x s = y s) (i : I) :
    read a x i = read a y i ↔ a r (x r).label i = a r (y r).label i := by
  have eq : (∑ s ∈ univ.erase r, (a s (x s).label i).toNat) =
      ∑ s ∈ univ.erase r, (a s (y s).label i).toNat := by
    apply sum_congr rfl
    intro s hs
    rw [off s (mem_erase.mp hs).1]
  unfold read
  rw [← sum_erase_add _ (fun s => (a s (x s).label i).toNat) (mem_univ r),
      ← sum_erase_add _ (fun s => (a s (y s).label i).toNat) (mem_univ r),eq]
  cases a r (x r).label i <;> cases a r (y r).label i <;> simp <;> omega

theorem dist_change (a : R → L → Bits I) (x y : Readings D R) (r : R)
    (off : ∀ s, s ≠ r → x s = y s) :
    distance (visible a x) (visible a y) =
      distance (a r (x r).label) (a r (y r).label) + distance (x r).word (y r).word := by
  unfold distance
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  apply congrArg₂ Nat.add
  · apply sum_congr rfl
    intro i _
    simp only [visible,Sum.elim_inl,read_eq a x y r off i]
  · rw [sum_eq_single r]
    · rfl
    · intro s _ ne
      simp [visible,off s ne]
    · simp

omit [Fintype R] in
theorem modify (r : R) (f : Cell D → Cell D) (inv : Function.Involutive f) :
    ∃ g : Readings D R → Readings D R, Function.Involutive g ∧
      ∀ x, (g x) r = f (x r) ∧ ∀ s, s ≠ r → x s = (g x) s := by
  let g := fun (x : Readings D R) s => if s=r then f (x r) else x s
  refine ⟨g,?_,fun x => ⟨if_pos rfl,fun s ne => (if_neg ne).symm⟩⟩
  intro x
  funext s
  by_cases h : s=r
  · subst s; simp [g,inv (x r)]
  · simp [g,h]

def restrictPanel {U V : Type} [Fintype U] (B : Finset V) (e : U → V) : Finset U :=
  univ.filter (fun i => e i ∈ B)

@[simp] theorem mem_restrict {U V : Type} [Fintype U] (B : Finset V) (e : U → V) (i : U) :
    i ∈ restrictPanel B e ↔ e i ∈ B := by simp [restrictPanel]

theorem card_restrict {U V : Type} [Fintype U] (B : Finset V) (e : U → V)
    (inj : Function.Injective e) : (restrictPanel B e).card ≤ B.card :=
  card_le_card_of_injOn e (fun i hi => (mem_restrict B e i).mp hi) (inj.injOn)

def tag (I : Type) (r : R) (t : T) : Address I R T := Sum.inr (r,t)
omit [Fintype T] [Fintype R] in
theorem tag_inj (I : Type) (r : R) : Function.Injective (tag (T:=T) I r) := by
  intro i j eq
  exact congrArg Prod.snd (Sum.inr.inj eq)

/-- A panel of ordinary addresses is assigned one region and an involution
    of that region's label. The region's readings alone must pass the edit. -/
def Routed (a : R → L → Bits I) (Q c : ℕ) : Prop :=
  ∀ P : Finset I, P.card ≤ Q → ∀ i ∈ P,
    ∃ r, ∃ f : L → L, Function.Involutive f ∧
       ∀ l, Edit (· ∈ P) i c (a r l) (a r (f l))

def HasEdit {A X : Type} [Fintype A] (showBits : X → Bits A) (P : Finset A) (t : A) (b : ℕ) :=
  ∃ g : X → X, Function.Involutive g ∧
    ∀ x, Edit (· ∈ P) t b (showBits x) (showBits (g x))

theorem ordinary (D : Code T K L Q) (a : R → L → Bits I) (routed : Routed a Q c)
    (room : c + Fintype.card K ≤ Q)
    (P : Finset (Address I R T)) (small : P.card ≤ Q) (i : I) (hi : Sum.inl i ∈ P) :
    HasEdit (visible (D:=D) a) P (Sum.inl i) Q := by
  obtain ⟨r,f,inv,legal⟩ := routed (restrictPanel P Sum.inl)
    ((card_restrict P _ Sum.inl_injective).trans small) i ((mem_restrict _ _ _).mpr hi)
  obtain ⟨h,ih,good⟩ := change_label D (restrictPanel P (tag I r))
    ((card_restrict P _ (tag_inj I r)).trans small) f inv
  obtain ⟨g,ig,effect⟩ := modify r h ih
  refine ⟨g,ig,fun x => ?_⟩
  obtain ⟨same,off⟩ := effect x
  obtain ⟨lab,fix,costH⟩ := good (x r)
  rw [← same] at lab fix costH
  obtain ⟨flip,protect,costF⟩ := legal (x r).label
  rw [← lab] at flip protect costF
  refine ⟨fun e => flip ((read_eq a x (g x) r off i).mp e),?_,?_⟩
  · rintro (j|⟨s,t⟩) hj ne
    · apply (read_eq a x (g x) r off j).mpr
      exact protect j ((mem_restrict _ _ _).mpr hj) (fun eq => ne (congrArg Sum.inl eq))
    · change (x s).word t = (g x s).word t
      by_cases e : s=r
      · subst s
        exact (fix t ((mem_restrict _ _ _).mpr hj)).symm
      · rw [off s e]
  · rw [dist_change a x (g x) r off]
    exact (Nat.add_le_add costF costH).trans room

theorem reserved (D : Code T K L Q) (a : R → L → Bits I)
    (room : 1 + Fintype.card K ≤ Q)
    (P : Finset (Address I R T)) (small : P.card ≤ Q) (r : R) (t : T)
    (ht : tag I r t ∈ P) :
    HasEdit (visible (D:=D) a) P (tag I r t) Q := by
  obtain ⟨h,ih,good⟩ := change_tag D (restrictPanel P (tag I r))
    ((card_restrict P _ (tag_inj I r)).trans small) t ((mem_restrict _ _ _).mpr ht)
  obtain ⟨g,ig,effect⟩ := modify r h ih
  refine ⟨g,ig,fun x => ?_⟩
  obtain ⟨same,off⟩ := effect x
  obtain ⟨lab,flip,protect,costH⟩ := good (x r)
  rw [← same] at lab flip protect costH
  refine ⟨flip,?_,?_⟩
  · rintro (j|⟨s,t'⟩) hj ne
    · exact (read_eq a x (g x) r off j).mpr (by rw [lab])
    · change (x s).word t' = (g x s).word t'
      by_cases e : s=r
      · subst s
        exact protect t' ((mem_restrict _ _ _).mpr hj) (fun eq => ne (congrArg (tag I r) eq))
      · rw [off s e]
  · rw [dist_change a x (g x) r off,lab]
    simpa [distance] using costH.trans room

/-- Finite uniform formulation. The involutions act on distinct tables in the
    support. Cardinality at most 2^H gives at most H bits of uniform entropy. -/
def Family (A : Type) [Fintype A] (Q H : ℕ) : Prop :=
  ∃ S : Finset (Bits A), S.Nonempty ∧ S.card ≤ 2^H ∧
    ∀ P : Finset A, P.card ≤ Q → ∀ t ∈ P,
      ∃ g : Equiv.Perm S, Function.Involutive g ∧
        ∀ x : S, Edit (· ∈ P) t Q x.val (g x).val

theorem expose {A X : Type} [Fintype A] [Fintype X] [Nonempty X] {H : ℕ}
    (output : X → Bits A) (inj : Function.Injective output)
    (size : Fintype.card X ≤ 2^H)
    (ed : ∀ P : Finset A, P.card ≤ Q → ∀ t ∈ P, HasEdit output P t Q) :
    Family A Q H := by
  let S := univ.image output
  have hS (x) : output x ∈ S := mem_image.mpr ⟨x,mem_univ x,rfl⟩
  let embed : X → S := fun x => ⟨output x,hS x⟩
  have bij : Function.Bijective embed := by
    constructor
    · exact fun _ _ e => inj (congrArg Subtype.val e)
    · rintro ⟨y,hy⟩
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      exact ⟨x,rfl⟩
  let e : X ≃ S := Equiv.ofBijective embed bij
  refine ⟨S,⟨_,hS (Classical.arbitrary X)⟩,?_,?_⟩
  · unfold S
    rw [card_image_of_injective _ inj,card_univ]
    exact size
  · intro P small t ht
    obtain ⟨g,inv,law⟩ := ed P small t ht
    let f : S → S := fun y => e (g (e.symm y))
    have fi : Function.Involutive f := by
      intro y
      simp [f,inv (e.symm y)]
    refine ⟨⟨f,f,fi,fi⟩,fi,?_⟩
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    change Edit (· ∈ P) t Q (e x).val (e (g (e.symm (e x)))).val
    rw [e.symm_apply_apply]
    exact law x

theorem lift [Nonempty L] (D : Code T K L Q) (a : R → L → Bits I)
    (routed : Routed a Q c) (room : c + Fintype.card K ≤ Q)
    (roomTag : 1 + Fintype.card K ≤ Q) :
    Family (Address I R T) Q (Fintype.card T * Fintype.card R) := by
  letI := has_cell D
  apply expose (visible a) (visible_inj D a)
  · have inj : Function.Injective (fun x : Readings D R => fun r => (x r).word) := by
      intro x y e
      funext r
      exact cell_inj D (congrFun e r)
    refine (Fintype.card_le_of_injective _ inj).trans ?_
    simp [Bits,pow_mul]
  · intro P small t ht
    rcases t with i|⟨r,z⟩
    · exact ordinary D a routed room P small i ht
    · exact reserved D a roomTag P small r z ht

#print axioms change_label
#print axioms change_tag
#print axioms lift

-- extension point
end
end SparseAudit.Visible

