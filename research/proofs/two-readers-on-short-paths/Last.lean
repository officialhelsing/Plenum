import ScanStep

namespace Readers.Last
open Readers.Pulse Readers.Tableau Readers.Wire Readers.Fold
open Readers.Reader Readers.Display Readers.Bounds Readers.ScanStep
set_option autoImplicit false

def DisplayGraph (S : System) (side : Bool) (T : Relation) :=
  ∀ w y, matchesPair T w y ↔
    ∃ d c b i, live S c b i ∧ showTo side d c b i = w ∧ raw d c b i = y

def MoveGraph (S : System) (T : Relation) :=
  ∀ d c b i, i < 2*2^d → ∀ y, matchesPair T (raw d c b i) y ↔
      live S c b i ∧ i+1 < 2*2^d ∧ y = raw d c b (i+1)

/-- Membership in the raw language cannot depend on a different
    typed origin or on unused entries of the bank. -/
theorem sameRaw {S : System} {d e i j : ℕ} {c t : List Block}
    {b : Obstruction.Base d} {z : Obstruction.Base e}
    (p : i < 2*2^d) (q : live S t z j) (eq : raw e t z j = raw d c b i) :
    live S c b i := by
  unfold raw at eq
  obtain ⟨ed,ad⟩ := width (addrBound q.1.1) (addrBound p) eq
  subst e
  have jEq := congrArg (rank (2^d)) ad
  rw [encode q.1.1,encode p] at jEq
  subst j
  obtain ⟨tc,x,y,g⟩ := baseUnique (addrBound p) eq
  subst t
  exact (transport S c x y g i).mp q

theorem source {S : System} {side : Bool} {T : Relation} (h : DisplayGraph S side T)
    (d : ℕ) (c : List Block) (b : Obstruction.Base d) (i : ℕ) (p : i < 2*2^d) :
    accepts (image T Prod.snd) (raw d c b i) ↔ live S c b i := by
  rw [projected]
  constructor
  · rintro ⟨w,a,t⟩
    obtain ⟨e,u,z,j,v,_,eq⟩ := (h (w.map Prod.fst) _).mp ⟨w,rfl,a,t⟩
    exact sameRaw p v eq
  · intro v
    obtain ⟨w,_,a,t⟩ := (h _ _).mpr ⟨d,c,b,i,v,rfl,rfl⟩
    exact ⟨w,a,t⟩

theorem outgoing {S : System} {T : Relation} (h : MoveGraph S T)
    (d : ℕ) (c : List Block) (b : Obstruction.Base d) (i : ℕ) (p : i < 2*2^d) :
    accepts (image T Prod.fst) (raw d c b i) ↔ live S c b i ∧ i+1 < 2*2^d := by
  rw [projected]
  constructor
  · rintro ⟨w,a,t⟩
    obtain ⟨v,l,_⟩ := (h d c b i p (w.map Prod.snd)).mp ⟨w,a,rfl,t⟩
    exact ⟨v,l⟩
  · rintro ⟨v,l⟩
    obtain ⟨w,a,_,t⟩ := (h d c b i p _).mpr ⟨v,l,rfl⟩
    exact ⟨w,a,t⟩

/-- Accept a legal word exactly when it has no grammatical successor.
    A legal successor requirement would give the wrong predicate. -/
noncomputable def terminal (D T : Relation) : Scan Letter :=
  parallel (image D Prod.snd) (image T Prod.fst) id (fun a b => a ∧ ¬ b)

theorem works {S : System} {side : Bool} {D T : Relation}
    (g : DisplayGraph S side D) (h : MoveGraph S T) : realizes (terminal D T) (search S 0) := by
  intro d c b i p
  rw [terminal,combine,List.map_id,source g d c b i p,outgoing h d c b i p,search]
  constructor
  · rintro ⟨v,a⟩
    have l : ¬ i+1 < 2*2^d := fun t => a ⟨v,t⟩
    exact ⟨v,by omega⟩
  · rintro ⟨v,t⟩
    exact ⟨v,fun a => (Nat.ne_of_lt a.2) t⟩

theorem assemble {S : System} {T : Relation} (h : MoveGraph S T)
    (g : ∀ side, ∃ D, DisplayGraph S side D) : Local S := by
  obtain ⟨D,v⟩ := g false
  exact ⟨⟨terminal D T,works v h⟩,⟨T,h⟩,g⟩

theorem criterionThree {S : System} {T : Relation} (h : MoveGraph S T)
    (g : ∀ side, ∃ D, DisplayGraph S side D) :
    ((∃ D, Outputs S (showTo false) D) ∧ (∃ D, Outputs S (showTo true) D)) ↔
    ∃ H, Bounded S H := criterion (assemble h g)

#print axioms sameRaw
#print axioms source
#print axioms outgoing
#print axioms works
#print axioms assemble
#print axioms criterionThree
end Readers.Last
