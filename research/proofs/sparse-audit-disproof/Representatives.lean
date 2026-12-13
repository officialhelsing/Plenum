import Assign
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Powerset

/- Pick one representative of each occupied color in each block.
   Every other occurrence points directly to that representative.
   Thus no overwritten coordinate is needed to reconstruct another. -/
namespace SparseAudit.Isolate
open Finset Assign Dictionary
open scoped Classical
noncomputable section

variable {A B D : Type} [DecidableEq A] [DecidableEq B] [DecidableEq D]
abbrev Sample (A B D : Type) := B × A → D

def line (S : Finset A) (w : Sample A B D) (b : B) (d : D) :=
  S.filter (fun x => w (b,x)=d)

def selected (V : Finset A) (y : A) : Prop :=
  ∃ p : V.Nonempty, y = p.choose

omit [DecidableEq A] in
theorem selected_eq {V : Finset A} {x y : A}
    (h : selected V x) (g : selected V y) : x=y := by
  obtain ⟨p,rfl⟩ := h
  obtain ⟨q,rfl⟩ := g
  rfl

variable [Fintype B]
def triples (B : Type) [Fintype B] (S : Finset A) := (univ : Finset B) ×ˢ (S ×ˢ S)

def repeats (S : Finset A) (w : Sample A B D) :=
  (triples B S).filter fun p =>
    p.2.1 ≠ p.2.2 ∧ w (p.1,p.2.1) = w (p.1,p.2.2) ∧
      selected (line S w p.1 (w (p.1,p.2.1))) p.2.2

def stuck (S : Finset A) (w : Sample A B D) :=
  S.filter fun x => ∀ b, ∃ y ∈ S, y ≠ x ∧ w (b,y) = w (b,x)

theorem few (S : Finset A) (w : Sample A B D) :
    Fintype.card B * (stuck S w).card ≤ 2 * (repeats S w).card := by
  let E := repeats S w
  let first := fun p : B × A × A => (p.1,p.2.1)
  let last := fun p : B × A × A => (p.1,p.2.2)
  have sub : (univ : Finset B) ×ˢ stuck S w ⊆ E.image first ∪ E.image last := by
    rintro ⟨b,x⟩ hx
    obtain ⟨xs,all⟩ := mem_filter.mp (mem_product.mp hx).2
    obtain ⟨y,ys,ne,matchy⟩ := all b
    have p : (line S w b (w (b,x))).Nonempty := ⟨x,mem_filter.mpr ⟨xs,rfl⟩⟩
    have pick : selected (line S w b (w (b,x))) p.choose := ⟨p,rfl⟩
    obtain ⟨rep,eq⟩ := mem_filter.mp p.choose_spec
    apply mem_union.mpr
    by_cases e : x=p.choose
    · right
      refine mem_image.mpr ⟨(b,y,x),?_,rfl⟩
      change (b,y,x) ∈ repeats S w
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨ys,xs⟩⟩,ne,matchy,?_⟩
      change selected (line S w b (w (b,y))) x
      rw [matchy]
      exact ⟨p,e⟩
    · left
      refine mem_image.mpr ⟨(b,x,p.choose),?_,rfl⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨xs,rep⟩⟩,
        e,eq.symm,pick⟩
  have bound := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add card_image_le card_image_le)
  simpa only [card_product,card_univ,E,two_mul] using bound

variable [Fintype A] [Fintype D]

theorem joint (S : Finset A) (W : Finset (Sample A B D)) (F : Finset (B × A × A)) :
    (cover W (repeats S) F).card * Fintype.card D ^ F.card ≤ Fintype.card (Sample A B D) := by
  let R := cover W (repeats S) F
  have edge (w) (hw : w ∈ R) (p) (hp : p ∈ F) :
      p.2.1 ≠ p.2.2 ∧ w (p.1,p.2.1) = w (p.1,p.2.2) ∧
        selected (line S w p.1 (w (p.1,p.2.1))) p.2.2 :=
    (mem_filter.mp ((mem_filter.mp hw).2 hp)).2
  refine overwrite R F (fun p => (p.1,p.2.1)) ?_ ?_
  · intro w hw p hp q hq eq
    rcases p with ⟨b,x,y⟩
    rcases q with ⟨b',x',z⟩
    change (b,x)=(b',x') at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have e : y=z := selected_eq (edge w hw _ hp).2.2 (edge w hw _ hq).2.2
    rw [e]
  · intro w hw v hv same
    funext k
    by_cases hit : ∃ p ∈ F, (p.1,p.2.1)=k
    · obtain ⟨⟨b,x,y⟩,hp,rfl⟩ := hit
      have a := edge w hw _ hp
      have d := edge v hv _ hp
      rw [a.2.1,d.2.1]
      apply same
      rintro ⟨b',u,z⟩ hq eq
      change (b',u)=(b,y) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have r := edge w hw _ hq
      have l := a.2.2
      rw [a.2.1] at l
      exact r.1 (selected_eq l r.2.2)
    · exact same k (fun p hp eq => hit ⟨p,hp,eq⟩)

#print axioms few
#print axioms joint
end
end SparseAudit.Isolate

