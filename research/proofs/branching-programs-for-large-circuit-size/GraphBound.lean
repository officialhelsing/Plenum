import Classes

namespace CutBounds
open Finset
set_option autoImplicit false

variable {ι V E : Type} [DecidableEq ι] [Fintype ι]

def cap (b : ℕ) (A : Finset (Finset ι)) := if A.card ≤ 2^b then A else ∅

omit [Fintype ι] [DecidableEq ι] in
theorem capSize (b : ℕ) (A : Finset (Finset ι)) : (cap b A).card ≤ 2^b := by
  unfold cap
  split
  · assumption
  · simp

abbrev Triple (ι E : Type) := E × Tag ι × Tag ι

variable (G : Program ι V E) (P : V → Finset ι)

noncomputable def front (b : ℕ) (k : Triple ι E) :=
  cap b (lhs G P (G.src k.1) k.2.1)

noncomputable def back (b : ℕ) (k : Triple ι E) :=
  cap b (rhs G P (G.dst k.1) k.2.2)

def Fits (r g b : ℕ) (k : Triple ι E) (x : Word ι) :=
  bits (P (G.src k.1)) x ∈ front G P b k ∧
  bits (univ \ P (G.dst k.1)) x ∈ back G P b k ∧
  ∃ I J : Finset ι, (I \ P (G.src k.1)).card ≤ r+g ∧
          (J \ I).card ≤ 1 ∧ (P (G.dst k.1) \ J).card ≤ r+g

variable {P} {r g b : ℕ} {F : Word ι → Prop}

theorem encode (sound : ∀ z, Accepts G z → F z)
    (thin : Holes F g) (budget : Restricted G r)
    (ref : References G P) (x : Word ι) (h : Switch G P x b) :
    ∃ e ∈ G.edges, ∃ i ∈ labels univ r g, ∃ j ∈ labels univ r g,
      Fits G P r g b (e,i,j) x := by
  obtain ⟨e,a,d,he,old,new,lo,hi⟩ := h
  refine ⟨e,he,_,liveMark G sound thin budget ref old,_,
    liveMark G sound thin budget ref new,?_,?_,?_⟩
  · simp only [front, cap, if_pos lo]
    exact mem_image.mpr ⟨x,(membership G).mpr ⟨a,e::d,old,rfl⟩,rfl⟩
  · simp only [back, cap, if_pos hi]
    exact mem_image.mpr ⟨x,(membership G).mpr ⟨a++[e],d,new,rfl⟩,rfl⟩
  · exact ⟨seen G a,seen G (a++[e]),(departures G sound thin budget ref old).1,
      growth G a e he,(departures G sound thin budget ref new).2.2⟩

variable [DecidableEq E]

/-- A finite edge lower bound. S is any set actually accepted. The proof builds
all reference paths, exceptional labels, projections and the whole cover. -/
theorem graphBound (S : Finset (Word ι)) (success : ∀ x ∈ S, Accepts G x)
    (sound : ∀ z, Accepts G z → F z)
    (thin : Holes F g) (small : SmallProduct F b) (le : g ≤ b)
    (budget : Restricted G r) :
    S.card ≤ G.edges.card * (price (Fintype.card ι) r g)^2 * 2^(2*b+2*(r+g)+1) := by
  classical
  obtain ⟨D,ref⟩ := anchors G
  let K := labels (univ : Finset ι) r g
  let cover := fun k => S.filter (Fits G D r g b k)
  have incl : ∀ x ∈ S, ∃ e ∈ G.edges, ∃ i ∈ K, ∃ j ∈ K, x ∈ cover (e,i,j) := by
    intro x hx
    obtain ⟨e,he,i,hi,j,hj,h⟩ := encode G sound thin budget ref x
      (switching G sound thin small le ref (success x hx))
    exact ⟨e,he,i,hi,j,hj,mem_filter.mpr ⟨hx,h⟩⟩
  have h := edgeCount G.edges K S cover (fun e => D (G.src e)) (fun e => D (G.dst e))
    (front G D b) (back G D b) r g b incl
    (fun k _ => ⟨capSize _ _,capSize _ _⟩) (fun k _ x hx => (mem_filter.mp hx).2)
  have cost : K.card ≤ price (Fintype.card ι) r g := by
    simpa only [card_univ] using labelsBound (univ : Finset ι) r g
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cost 2)))

#print axioms capSize
#print axioms encode
#print axioms graphBound
end CutBounds
