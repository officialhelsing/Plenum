import ThinEdges
import FiniteEdges

namespace CutBounds
open Finset
set_option autoImplicit false
noncomputable section

variable {ι V E : Type} [DecidableEq V] [DecidableEq E] (G : Program ι V E)

def outgoing (v : V) := G.edges.filter (fun e => G.src e = v)

/-- The set W includes all vertices charged to the program. A source with
more than two outgoing edges is a guess. The cap counts distinct guess
destinations, so repeated unconditional edges are allowed. -/
structure vertexModel (W : Finset V) (Δ : ℕ) : Prop where
  start : G.start ∈ W
  stop : G.stop ∈ W
  ends : ∀ e ∈ G.edges, G.src e ∈ W ∧ G.dst e ∈ W
  cap : 2 ≤ Δ
  kind : ∀ v, (outgoing G v).card ≤ 2 ∨
    ((∀ e ∈ outgoing G v, ∀ x, G.enable e x) ∧
      ((outgoing G v).image G.dst).card ≤ Δ)

variable {W : Finset V} {Δ : ℕ}

theorem keepAt (model : vertexModel G W Δ) (v : V) :
    ∃ H : Finset E, H ⊆ outgoing G v ∧ H.card ≤ min W.card Δ ∧
      ∀ e ∈ outgoing G v, ∀ x, G.enable e x →
        ∃ a ∈ H, G.src a = G.src e ∧ G.dst a = G.dst e ∧ G.enable a x := by
  rcases model.kind v with small|⟨free,bound⟩
  · have two : 2 ≤ W.card := by
      have h : ({G.start,G.stop} : Finset V) ⊆ W := by
        exact insert_subset model.start (singleton_subset_iff.mpr model.stop)
      simpa [G.distinct] using card_le_card h
    exact ⟨_,Subset.rfl,le_min (small.trans two) (small.trans model.cap),
      fun e he _ ok => ⟨e,he,rfl,rfl,ok⟩⟩
  let D := (outgoing G v).image G.dst
  have inc : D ⊆ W := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact (model.ends e (mem_filter.mp he).1).2
  have has (d : ↥D) : ∃ e ∈ outgoing G v, G.dst e = d.val :=
    mem_image.mp d.property
  choose pick good eq using has
  let H := D.attach.image pick
  have retainOut : H ⊆ outgoing G v := by
    intro a ha
    obtain ⟨d,_,rfl⟩ := mem_image.mp ha
    exact good d
  have few : H.card ≤ D.card :=
    card_image_le.trans (le_of_eq card_attach)
  refine ⟨H,retainOut,few.trans (le_min (card_le_card inc) bound),?_⟩
  intro e he x _
  let d : ↥D := ⟨G.dst e,mem_image_of_mem _ he⟩
  exact ⟨pick d,mem_image_of_mem _ (mem_attach _ d),
    (mem_filter.mp (good d)).2.trans (mem_filter.mp he).2.symm,eq d,free _ (good d) x⟩

theorem nodeCount (model : vertexModel G W Δ) :
    ∃ H : Finset E, H ⊆ G.edges ∧ coversEdges G H ∧ H.card ≤ W.card * min W.card Δ := by
  choose keep sub bound cover using keepAt G model
  refine ⟨W.biUnion keep,?_,?_,?_⟩
  · intro e he
    obtain ⟨v,_,h⟩ := mem_biUnion.mp he
    exact (mem_filter.mp (sub v h)).1
  · intro e he x hx
    obtain ⟨a,ha,eq⟩ := cover (G.src e) e (mem_filter.mpr ⟨he,rfl⟩) x hx
    exact ⟨a,mem_biUnion.mpr ⟨G.src e,(model.ends e he).1,ha⟩,eq⟩
  · apply card_biUnion_le.trans
    simpa using sum_le_card_nsmul W (fun v => (keep v).card) (min W.card Δ)
      (fun v _ => bound v)

theorem bitsProduct {e w Δ : ℕ} (h : e ≤ w * min w Δ) :
    bitsUsed e ≤ bitsUsed w + min (bitsUsed w) (bitsUsed Δ) := by
  have small : min w Δ ≤ 2^(min (bitsUsed w) (bitsUsed Δ)) := by
    rcases le_total (bitsUsed w) (bitsUsed Δ) with a|a
    · rw [min_eq_left a]
      exact (min_le_left _ _).trans (bitsCover _)
    · rw [min_eq_right a]
      exact (min_le_right _ _).trans (bitsCover _)
  apply Nat.clog_le_of_le_pow
  rw [Nat.pow_add]
  exact h.trans (Nat.mul_le_mul (bitsCover w) small)

theorem finiteNodes {n t d s r k : ℕ} {a L T : ℝ}
    (A : Program (Addr n) V E) (model : vertexModel A W Δ)
    (full : Bool) (hd : d ≤ n) (hl : 2 < L) (ha : L ≤ a)
    (dense : descriptionBits n s < t) (size : t ≤ 2^n) (lo : 0 ≤ T) (hi : T ≤ t)
    (room : t - saved t T + 2*lookupLoss n t d a L + (routePrice n+6:ℝ)*a ≤ s*a)
    (budget : Restricted A r)
    (correct : ∀ y, Accepts A y ↔ ¬ realizable full n s y)
    (rate : 16 * t * (2*T+1) ≤ (k:ℝ)^2) :
    t ≤ bitsUsed W.card + min (bitsUsed W.card) (bitsUsed Δ) + edgeLoss t r k := by
  obtain ⟨H,sub,cover,few⟩ := nodeCount A model
  have h := finiteEdges (narrow A sub) full hd hl ha dense size lo hi room
    (narrowRestricted A sub budget)
    (fun y => (narrowCorrect A sub cover y).trans (correct y)) rate
  exact h.trans (Nat.add_le_add_right (bitsProduct few) _)

#print axioms keepAt
#print axioms nodeCount
#print axioms bitsProduct
#print axioms finiteNodes
end
end CutBounds

