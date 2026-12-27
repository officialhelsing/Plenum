import EdgeCode

namespace CutBounds
open Finset
set_option autoImplicit false

/-- Finite edge set, arbitrary vertex names. Each transition can inspect at most
one site. An unconditional edge (a guess or a fixed input step) inspects none. -/
structure Program (ι V E : Type) where
  edges : Finset E
  src : E → V
  dst : E → V
  start : V
  stop : V
  distinct : start ≠ stop
  rank : V → ℕ
  rise : ∀ e ∈ edges, rank (src e) < rank (dst e)
  test : E → Finset ι
  one : ∀ e ∈ edges, (test e).card ≤ 1
  enable : E → Word ι → Prop
  agree : ∀ (e : E) (x y : Word ι), (∀ i ∈ test e, y i = x i) →
    enable e x → enable e y

variable {ι V E : Type} (G : Program ι V E)

inductive Route : V → V → List E → Prop where
  | nil (v : V) : Route v v []
  | step {e : E} {p : List E} {z : V} (he : e ∈ G.edges) (tail : Route (G.dst e) z p) :
      Route (G.src e) z (e :: p)

def Reads (x : Word ι) (p : List E) := ∀ e ∈ p, G.enable e x

def Accepts (x : Word ι) := ∃ p, Route G G.start G.stop p ∧ Reads G x p

def Visit (x : Word ι) (v : V) (p q : List E) :=
  Route G G.start v p ∧ Route G v G.stop q ∧ Reads G x p ∧ Reads G x q

theorem concatenate {u v w : V} {p q : List E}
    (a : Route G u v p) (b : Route G v w q) : Route G u w (p++q) := by
  induction a with
  | nil => exact b
  | step he _ ih => exact Route.step he (ih b)

theorem pathRank {u v : V} {p : List E} (a : Route G u v p) :
    G.rank u + p.length ≤ G.rank v := by
  induction a with
  | nil => simp
  | @step e p z he _ ih =>
    have hr := G.rise e he
    simp only [List.length_cons]
    omega

theorem closedEmpty {v : V} {p : List E} (r : Route G v v p) : p = [] := by
  have := pathRank G r
  exact List.length_eq_zero_iff.mp (by omega)

theorem advance {x : Word ι} {p q : List E} {e : E}
    (old : Visit G x (G.src e) p (e :: q)) (he : e ∈ G.edges)
    (tail : Route G (G.dst e) G.stop q) :
    Visit G x (G.dst e) (p++[e]) q := by
  refine ⟨concatenate G old.1 (Route.step he (Route.nil _)), tail, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact old.2.2.1 a h
    · exact old.2.2.2 a (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h)))
  · intro a ha
    exact old.2.2.2 a (List.mem_cons_of_mem e ha)

variable [DecidableEq ι]

def seen : List E → Finset ι
  | [] => ∅
  | e :: p => G.test e ∪ seen p

def repeated : List E → Finset ι
  | [] => ∅
  | e :: p => (G.test e ∩ seen G p) ∪ repeated p

/-- All structural paths, including ones with contradictory tests. -/
def Restricted (r : ℕ) :=
  ∀ p, Route G G.start G.stop p → (repeated G p).card ≤ r

theorem sitesAppend (p q : List E) : seen G (p++q) = seen G p ∪ seen G q := by
  induction p with
  | nil => simp [seen]
  | cons _ _ ih => simp only [List.cons_append,seen,ih,union_assoc]

theorem growth (p : List E) (e : E) (he : e ∈ G.edges) :
    (seen G (p++[e]) \ seen G p).card ≤ 1 := by
  rw [sitesAppend]
  refine le_trans (card_le_card ?_) (G.one e he)
  intro i hi
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
  simpa [seen] using (mem_union.mp ha).resolve_left hb

theorem mixedSites (p q : List E) :
    seen G p ∩ seen G q ⊆ repeated G (p++q) := by
  induction p with
  | nil => simp [seen]
  | cons e p ih =>
    intro i hi
    obtain ⟨h,hq⟩ := mem_inter.mp hi
    rw [List.cons_append, repeated, sitesAppend]
    rcases mem_union.mp h with he|hp
    · exact mem_union_left _ (mem_inter.mpr ⟨he,mem_union_right _ hq⟩)
    · exact mem_union_right _ (ih (mem_inter.mpr ⟨hp,hq⟩))

theorem mixedBudget {r : ℕ} (structural : Restricted G r) {v : V} {p q : List E}
    (a : Route G G.start v p) (b : Route G v G.stop q) :
    (seen G p ∩ seen G q).card ≤ r :=
  (card_le_card (mixedSites G p q)).trans (structural _ (concatenate G a b))

theorem siteSubset {p : List E} {e : E} (he : e ∈ p) : G.test e ⊆ seen G p := by
  induction p with
  | nil => simp at he
  | cons f p ih =>
    rw [seen]
    rcases List.mem_cons.mp he with h|h
    · subst e; exact subset_union_left
    · exact (ih h).trans subset_union_right

theorem replay {p : List E} {x y : Word ι}
    (actual : Reads G x p) (same : ∀ i ∈ seen G p, y i = x i) :
    Reads G y p :=
  fun e he => G.agree e x y (fun i hi => same i (siteSubset G he hi)) (actual e he)

theorem splice {v : V} {p q : List E} {x y z : Word ι}
    (a : Route G G.start v p) (b : Route G v G.stop q)
    (xok : Reads G x p) (yok : Reads G y q)
    (left : ∀ i ∈ seen G p, z i = x i) (right : ∀ i ∈ seen G q, z i = y i) :
    Accepts G z := by
  refine ⟨_,concatenate G a b,?_⟩
  intro e he
  rcases List.mem_append.mp he with hp|hq
  · exact replay G xok left e hp
  · exact replay G yok right e hq

#print axioms concatenate
#print axioms pathRank
#print axioms closedEmpty
#print axioms advance
#print axioms sitesAppend
#print axioms growth
#print axioms mixedSites
#print axioms mixedBudget
#print axioms siteSubset
#print axioms replay
#print axioms splice
end CutBounds
