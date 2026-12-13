import Assign
import OwnerSupport

/- The same assignment drives all incidence and coincidence events.
   In the second calculation only one fixed pair of addresses is used. -/
namespace SparseAudit.Blocks
open Finset Marked Assign Dictionary
open scoped Classical
noncomputable section
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
abbrev Paint (A B D : Type) := B × A → D

def hits (U : Finset ((B × D) × A)) (w : Paint A B D) :=
  U.filter (fun p => w (p.1.1,p.2) = p.1.2)

def ties (x y : A) (w : Paint A B D) :=
  univ.filter (fun b : B => w (b,x) = w (b,y))

theorem joint (U : Finset ((B × D) × A)) (W : Finset (Paint A B D))
    (F : Finset ((B × D) × A)) :
    (cover W (hits U) F).card * Fintype.card D ^ F.card ≤ Fintype.card (Paint A B D) := by
  have eq (w) (hw : w ∈ cover W (hits U) F) (p) (hp : p ∈ F) :
      w (p.1.1,p.2) = p.1.2 := (mem_filter.mp ((mem_filter.mp hw).2 hp)).2
  refine overwrite (cover W (hits U) F) F (fun p => (p.1.1,p.2)) ?_ ?_
  · intro w hw p hp r hr he
    have hd := (eq w hw p hp).symm.trans ((congrArg w he).trans (eq w hw r hr))
    change (p.1.1,p.2) = (r.1.1,r.2) at he
    obtain ⟨hb,ha⟩ := Prod.mk.inj he
    exact Prod.ext (Prod.ext hb hd) ha
  · intro w hw v hv diff
    funext k
    by_cases h : ∃ p ∈ F, (p.1.1,p.2) = k
    · obtain ⟨p,hp,rfl⟩ := h
      exact (eq w hw p hp).trans (eq v hv p hp).symm
    · exact diff k (fun p hp same => h ⟨p,hp,same⟩)

theorem fixed_pair (x y : A) (ne : y ≠ x) (W : Finset (Paint A B D)) (F : Finset B) :
    (cover W (ties x y) F).card * Fintype.card D ^ F.card ≤ Fintype.card (Paint A B D) := by
  have eq (w) (hw : w ∈ cover W (ties x y) F) (b) (hb : b ∈ F) :
      w (b,x) = w (b,y) := (mem_filter.mp ((mem_filter.mp hw).2 hb)).2
  refine overwrite (cover W (ties x y) F) F (fun b => (b,x))
    (fun _ _ _ _ _ _ he => congrArg Prod.fst he) ?_
  intro w hw v hv diff
  funext k
  by_cases h : ∃ b ∈ F, (b,x) = k
  · obtain ⟨b,hb,rfl⟩ := h
    rw [eq w hw b hb,eq v hv b hb]
    exact diff (b,y) (fun _ _ same => ne (congrArg Prod.snd same.symm))
  · exact diff k (fun b hb same => h ⟨b,hb,same⟩)

def masks (w : Paint A B D) (j : B × D) :=
  univ.filter (fun x => w (j.1,x)=j.2)



omit [Fintype B] [Fintype D] [DecidableEq B] in
theorem incidence_eq (w : Paint A B D) (S : Finset (B × D)) (V : Finset A) :
    (hits (S ×ˢ V) w).card = incidences (masks w) S V := by
  have eq : (hits (S ×ˢ V) w).card = ∑ p ∈ S ×ˢ V,
      if w (p.1.1,p.2) = p.1.2 then (1:ℕ) else 0 := by simp [hits]
  rw [eq,sum_product,sum_comm]
  simp only [incidences,masks,mem_filter,mem_univ,true_and]

omit [Fintype B] [Fintype D] [DecidableEq B] in
theorem width_eq (w : Paint A B D) (j : B × D) :
    (hits ({j} ×ˢ univ) w).card = (masks w j).card := by
  rw [incidence_eq]
  simp only [incidences,sum_singleton]
  simp

omit [DecidableEq B] in
theorem pencil_card (w : Paint A B D) (x : A) :
    (pencil (masks w) x).card = Fintype.card B := by
  have e : pencil (masks w) x = univ.image (fun b : B => (b,w (b,x))) := by
    ext ⟨b,d⟩
    simp [pencil,masks]
  rw [e, card_image_of_injective,card_univ]
  exact fun _ _ he => congrArg Prod.fst he

theorem pair_card (w : Paint A B D) (x y : A) :
    (pencil (masks w) x ∩ pencil (masks w) y).card = (ties x y w).card := by
  have e : pencil (masks w) x ∩ pencil (masks w) y =
      (ties x y w).image (fun b : B => (b,w (b,x))) := by
    ext ⟨b,d⟩
    simp only [mem_inter, pencil, masks, ties, mem_filter,mem_univ,true_and,
      mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨e,f⟩
      exact ⟨b,e.trans f.symm,rfl,e⟩
    · rintro ⟨b',h,rfl,e⟩
      exact ⟨e,h.symm.trans e⟩
  rw [e,card_image_of_injective]
  exact fun _ _ he => congrArg Prod.fst he

#print axioms joint
#print axioms fixed_pair
#print axioms pair_card
end
end SparseAudit.Blocks

