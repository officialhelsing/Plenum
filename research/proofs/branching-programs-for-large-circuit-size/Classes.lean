import Pins

namespace CutBounds
open Finset
set_option autoImplicit false

variable {ι V E : Type} [DecidableEq ι] [Fintype ι]
  (G : Program ι V E) (P : V → Finset ι)

def mark (x : Word ι) (v : V) (p q : List E) : Tag ι :=
  tag (P v) (seen G p) (seen G q) x

/-- Include every passing path, so even a selection of one path per input is
unnecessary. Bucket membership is existential, not a unique-path requirement. -/
noncomputable def bucket (v : V) (c : Tag ι) : Finset (Word ι) := by
  classical
  exact univ.filter fun x => ∃ p q, Visit G x v p q ∧ mark G P x v p q = c

noncomputable def lhs (v : V) (c : Tag ι) :=
  (bucket G P v c).image (bits (P v))

noncomputable def rhs (v : V) (c : Tag ι) :=
  (bucket G P v c).image (bits (univ \ P v))

variable {P} {v : V} {x : Word ι} {p q : List E} {r g b : ℕ} {F : Word ι → Prop}

theorem membership {c : Tag ι} :
    x ∈ bucket G P v c ↔ ∃ a d, Visit G x v a d ∧ mark G P x v a d = c := by
  classical
  simp only [bucket,mem_filter,mem_univ,true_and]

theorem smallBucket (sound : ∀ z, Accepts G z → F z) (small : SmallProduct F b)
    (D : V → Finset ι) (u : V) (c : Tag ι) :
    (lhs G D u c).card ≤ 2^b ∨ (rhs G D u c).card ≤ 2^b := by
  apply small (D u) (bucket G D u c)
  intro y hy z hz
  obtain ⟨a,d,t,h⟩ := (membership G).mp hy
  obtain ⟨e,f,l,m⟩ := (membership G).mp hz
  exact sound _ (useRecord G (D u) t l (h.trans m.symm))

omit [Fintype ι] in
theorem projectionSize (S : Finset (Word ι)) (I : Finset ι) :
    (S.image (bits I)).card ≤ 2^I.card := by
  rw [←card_powerset]
  apply card_le_card
  intro i hi
  obtain ⟨z,_,eq⟩ := mem_image.mp hi
  rw [←eq]
  exact mem_powerset.mpr (filter_subset _ _)

theorem initial (ref : References G P) (vt : Visit G x G.start p q)
    (c : Tag ι) : (lhs G P G.start c).card ≤ 2^b := by
  obtain ⟨y,a,d,t,h⟩ := ref _ _ _ _ vt
  have hm := projectionSize (bucket G P G.start c) (P G.start)
  apply hm.trans
  rw [h,closedEmpty G t.1,seen,card_empty]
  exact Nat.pow_le_pow_right (by decide) (Nat.zero_le _)

theorem terminal (sound : ∀ z, Accepts G z → F z)
    (thin : Holes F g) (le : g ≤ b)
    (ref : References G P) (vt : Visit G x G.stop p q)
    (c : Tag ι) : (rhs G P G.stop c).card ≤ 2^b := by
  obtain ⟨y,a,d,t,h⟩ := ref _ _ _ _ vt
  have miss := fewMissing G sound thin t
  rw [closedEmpty G t.2.1,seen,union_empty] at miss
  apply (projectionSize (bucket G P G.stop c) (univ \ P G.stop)).trans
  rw [h]
  exact Nat.pow_le_pow_right (by decide) (miss.trans le)

theorem liveMark (sound : ∀ z, Accepts G z → F z)
    (thin : Holes F g) (budget : Restricted G r)
    (ref : References G P) (h : Visit G x v p q) :
    mark G P x v p q ∈ labels univ r g := by
  obtain ⟨a,l,_⟩ := departures G sound thin budget ref h
  exact mem_product.mpr ⟨recorded _ a x,recorded _ l x⟩

/-- A single actual transition, cut before and after its action, with a small
prefix projection at its source and small complementary projection at its target. -/
def Switch (D : V → Finset ι) (z : Word ι) (k : ℕ) :=
  ∃ (e : E) (a d : List E), e ∈ G.edges ∧
    Visit G z (G.src e) a (e :: d) ∧ Visit G z (G.dst e) (a++[e]) d ∧
    (lhs G D (G.src e) (mark G D z (G.src e) a (e :: d))).card ≤ 2^k ∧
    (rhs G D (G.dst e) (mark G D z (G.dst e) (a++[e]) d)).card ≤ 2^k

theorem alongRoute (sound : ∀ z, Accepts G z → F z)
    (thin : Holes F g) (small : SmallProduct F b) (le : g ≤ b)
    (ref : References G P) (h : Visit G x v p q)
    (left : (lhs G P v (mark G P x v p q)).card ≤ 2^b)
    (hne : v ≠ G.stop) : Switch G P x b := by
  induction q generalizing v p with
  | nil => cases h.2.1; exact (hne rfl).elim
  | cons e q ih =>
    cases h.2.1 with
    | step he tail =>
      have after := advance G h he tail
      let c := mark G P x (G.dst e) (p++[e]) q
      by_cases ht : (rhs G P (G.dst e) c).card ≤ 2^b
      · exact ⟨e,p,q,he,h,after,left,ht⟩
      · have next := (smallBucket G sound small P (G.dst e) c).resolve_right ht
        refine ih after next ?_
        intro eq
        apply ht
        rw [eq] at after ⊢
        exact terminal G sound thin le ref after _

theorem switching (sound : ∀ z, Accepts G z → F z)
    (thin : Holes F g) (small : SmallProduct F b) (le : g ≤ b)
    (ref : References G P) (h : Accepts G x) : Switch G P x b := by
  obtain ⟨d,t,a⟩ := h
  have visit : Visit G x G.start [] d :=
    ⟨Route.nil _,t,fun _ hnil => by simp at hnil,a⟩
  exact alongRoute G sound thin small le ref visit (initial G ref visit _) G.distinct

#print axioms membership
#print axioms smallBucket
#print axioms projectionSize
#print axioms initial
#print axioms terminal
#print axioms liveMark
#print axioms alongRoute
#print axioms switching
end CutBounds
