import Runs
import Mathlib.Data.Nat.Choose.Basic

namespace CutBounds
open Finset
set_option autoImplicit false
variable {ι V E : Type} [DecidableEq ι] [Fintype ι]

def Holes (F : Word ι → Prop) (g : ℕ) :=
  ∀ (I : Finset ι) (x : Word ι), (∀ y, (∀ i ∈ I, y i = x i) → F y) →
    (univ \ I).card ≤ g

/-- A product of projections lies in F. No independence is required of the
original word family used to form the two projections. -/
def SmallProduct (F : Word ι → Prop) (b : ℕ) :=
  ∀ (P : Finset ι) (S : Finset (Word ι)),
    (∀ x ∈ S, ∀ y ∈ S, F (merge P x y)) →
    (S.image (bits P)).card ≤ 2^b ∨ (S.image (bits (univ \ P))).card ≤ 2^b

variable (G : Program ι V E)
def References (P : V → Finset ι) :=
  ∀ (v : V) (x : Word ι) (p q : List E), Visit G x v p q →
    ∃ y a d, Visit G y v a d ∧ P v = seen G a

omit [Fintype ι] in
theorem anchors : ∃ P, References G P := by
  classical
  have aux (v : V) : ∃ S : Finset ι, ∀ x p q, Visit G x v p q →
      ∃ y a d, Visit G y v a d ∧ S = seen G a := by
    by_cases h : ∃ y a d, Visit G y v a d
    · obtain ⟨y,a,d,hv⟩ := h
      exact ⟨seen G a,fun _ _ _ _ => ⟨y,a,d,hv,rfl⟩⟩
    · exact ⟨∅,fun x p q ht => (h ⟨x,p,q,ht⟩).elim⟩
  exact ⟨fun v => (aux v).choose, fun v => (aux v).choose_spec⟩

variable {F : Word ι → Prop} {r g : ℕ} {P : V → Finset ι}
  {x : Word ι} {v : V} {p q : List E}

theorem fewMissing (sound : ∀ z, Accepts G z → F z) (thin : Holes F g)
    (visit : Visit G x v p q) :
    (univ \ (seen G p ∪ seen G q)).card ≤ g := by
  apply thin _ x
  intro y hy
  exact sound y (splice G visit.1 visit.2.1 visit.2.2.1 visit.2.2.2
    (fun i hi => hy i (mem_union_left _ hi)) (fun i hi => hy i (mem_union_right _ hi)))

theorem departures (sound : ∀ z, Accepts G z → F z) (thin : Holes F g)
    (budget : Restricted G r) (ref : References G P) (h : Visit G x v p q) :
    (seen G p \ P v).card ≤ r+g ∧ (seen G q ∩ P v).card ≤ r ∧
      (P v \ seen G p).card ≤ r+g := by
  obtain ⟨y,a,d,t,e⟩ := ref _ _ _ _ h
  rw [e]
  exact atVertex _ _ _ _ univ r g (subset_univ _) (subset_univ _)
    (mixedBudget G budget h.1 t.2.1) (mixedBudget G budget t.1 h.2.1)
    (fewMissing G sound thin h) (fewMissing G sound thin t)

abbrev Pin (ι : Type) := Finset ι × Finset ι
abbrev Tag (ι : Type) := Pin ι × Pin ι

def record (S : Finset ι) (x : Word ι) : Pin ι := (S, bits S x)
def tag (D I J : Finset ι) (x : Word ι) : Tag ι :=
  (record (I \ D) x, record (J ∩ D) x)

omit [DecidableEq ι] [Fintype ι] in
theorem sameRecord {S T : Finset ι} {y : Word ι}
    (h : record S x = record T y) : ∀ i ∈ S, x i = y i := by
  have a : S = T := congrArg Prod.fst h
  subst T
  exact fun _ hi => recognize S (congrArg Prod.snd h) hi

omit [Fintype ι] in
theorem useRecord {x y : Word ι} {p q a d : List E} (D : Finset ι)
    (hx : Visit G x v p q) (hy : Visit G y v a d)
    (same : tag D (seen G p) (seen G q) x = tag D (seen G a) (seen G d) y) :
    Accepts G (merge D x y) := by
  have left : record (seen G p \ D) x = record (seen G a \ D) y := congrArg Prod.fst same
  have right : record (seen G q ∩ D) x = record (seen G d ∩ D) y := congrArg Prod.snd same
  have agree : ∀ i ∈ (seen G p \ D) ∪ (seen G d ∩ D), x i = y i := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact sameRecord left _ h
    · exact (sameRecord right.symm _ h).symm
  obtain ⟨l,r⟩ := joined _ _ _ _ _ agree
  exact splice G hx.1 hy.2.1 hx.2.2.1 hy.2.2.2 l r

def subsets (U : Finset ι) (k : ℕ) :=
  (range (k+1)).biUnion (fun i => powersetCard i U)

def menu (U : Finset ι) (k : ℕ) :=
  (subsets U k).biUnion (fun S => ({S} : Finset (Finset ι)) ×ˢ S.powerset)

def labels (U : Finset ι) (r g : ℕ) := menu U (r+g) ×ˢ menu U r

def choices (t k : ℕ) := ∑ i ∈ range (k+1), t.choose i
def price (t r g : ℕ) := 2^(2*r+g) * choices t (r+g) * choices t r

theorem recorded {k : ℕ} (I : Finset ι) (h : I.card ≤ k) (z : Word ι) :
    record I z ∈ menu univ k := by
  apply mem_biUnion.mpr
  refine ⟨I,mem_biUnion.mpr ⟨I.card,mem_range.mpr (by omega),?_⟩,
    mem_product.mpr ⟨mem_singleton_self _,mem_powerset.mpr (filter_subset _ _)⟩⟩
  exact mem_powersetCard.mpr ⟨subset_univ _,rfl⟩

omit [Fintype ι] in
theorem menuBound (U : Finset ι) (k : ℕ) :
    (menu U k).card ≤ 2^k * choices U.card k := by
  have count : (subsets U k).card ≤ choices U.card k := by
    unfold subsets choices
    exact card_biUnion_le.trans (sum_le_sum fun i _ => le_of_eq (card_powersetCard _ _))
  calc
    _ ≤ ∑ S ∈ subsets U k, (({S} : Finset (Finset ι)) ×ˢ S.powerset).card := card_biUnion_le
    _ ≤ ∑ _S ∈ subsets U k, 2^k := by
      apply sum_le_sum
      intro S hS
      obtain ⟨i,hi,h⟩ := mem_biUnion.mp hS
      have a := mem_range.mp hi
      have b := (mem_powersetCard.mp h).2
      rw [card_product,card_singleton,one_mul,card_powerset]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [sum_const_nat (fun _ _ => rfl),Nat.mul_comm]; exact Nat.mul_le_mul_left _ count

omit [Fintype ι] in
theorem labelsBound (U : Finset ι) (r g : ℕ) :
    (labels U r g).card ≤ price U.card r g := by
  rw [labels,card_product]
  apply (Nat.mul_le_mul (menuBound U (r+g)) (menuBound U r)).trans
  unfold price
  rw [show 2*r+g = r+g+r by omega, pow_add (2:ℕ) (r+g) r]
  exact le_of_eq (by ac_rfl)

#print axioms anchors
#print axioms fewMissing
#print axioms departures
#print axioms sameRecord
#print axioms useRecord
#print axioms recorded
#print axioms menuBound
#print axioms labelsBound
end CutBounds
