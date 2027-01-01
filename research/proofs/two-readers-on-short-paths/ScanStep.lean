import Display
import Mathlib.Data.Fintype.Prod

namespace Readers.ScanStep
open Readers.Pulse Readers.Fold Readers.Tableau Readers.Wire
open Readers.Reader Readers.Display Readers.Bounds
set_option autoImplicit false
variable {A B : Type}

/-- Parallel finite scans, one of them on a letter projection. -/
def parallel (D : Scan A) (E : Scan B) (f : A → B) (op : Prop → Prop → Prop) : Scan A where
  Q := D.Q × E.Q
  fin := by letI := D.fin; letI := E.fin; infer_instance
  start := (D.start,E.start)
  step := fun q a => (D.step q.1 a,E.step q.2 (f a))
  final := fun q => op (D.final q.1) (E.final q.2)

theorem combine (D : Scan A) (E : Scan B) (f : A → B) (op : Prop → Prop → Prop) (w : List A) :
    accepts (parallel D E f op) w ↔ op (accepts D w) (accepts E (w.map f)) := by
  have h (a : D.Q) (b : E.Q) : w.foldl (parallel D E f op).step (a,b) =
      (w.foldl D.step a,(w.map f).foldl E.step b) := by
    induction w generalizing a b with
    | nil => rfl
    | cons x w ih => exact ih (D.step a x) (E.step b (f x))
  unfold accepts
  rw [show (parallel D E f op).start = (D.start,E.start) from rfl,h]
  rfl

abbrev Relation := Scan (Letter × Letter)
def matchesPair (T : Relation) (x y : Word) :=
  ∃ p, p.map Prod.fst = x ∧ p.map Prod.snd = y ∧ accepts T p

noncomputable def pre (T : Relation) (D : Scan Letter) : Scan Letter :=
  image (parallel T D Prod.snd And) Prod.fst

theorem before (T : Relation) (D : Scan Letter) (w : Word) :
    accepts (pre T D) w ↔ ∃ y, matchesPair T w y ∧ accepts D y := by
  rw [pre,projected]
  constructor
  · rintro ⟨a,h,q⟩
    rw [combine] at q
    exact ⟨a.map Prod.snd,⟨a,h,rfl,q.1⟩,q.2⟩
  · rintro ⟨y,⟨a,h,rfl,q⟩,u⟩
    exact ⟨a,h,(combine _ _ _ _ _).mpr ⟨q,u⟩⟩

def raw (d : ℕ) (c : List Block) (b : Obstruction.Base d) (i : ℕ) :=
  serial d c b (addr (2^d) i)

def realizes (D : Scan Letter) (f : Label) :=
  ∀ d c b i, i < 2*2^d → (accepts D (raw d c b i) ↔ f d c b i)

/-- The local transition checks just the present guard. Its successor
    need not be legal. The display relation must reject spurious words. -/
structure Local (S : System) : Prop where
  last : ∃ D, realizes D (search S 0)
  move : ∃ T : Relation, ∀ d c b i, i < 2*2^d → ∀ y,
    matchesPair T (raw d c b i) y ↔
      live S c b i ∧ i+1 < 2*2^d ∧ y = raw d c b (i+1)
  display : ∀ side, ∃ T : Relation, ∀ w y, matchesPair T w y ↔
    ∃ d c b i, live S c b i ∧ showTo side d c b i = w ∧ raw d c b i = y

theorem propagate {S : System} (h : Local S) (R : ℕ) :
    ∃ D, realizes D (search S R) := by
  induction R with
  | zero => exact h.last
  | succ r ih =>
    obtain ⟨E,e⟩ := h.last
    obtain ⟨T,t⟩ := h.move
    obtain ⟨D,g⟩ := ih
    refine ⟨parallel E (pre T D) id Or,?_⟩
    intro d c b i p
    rw [combine,List.map_id,before,e d c b i p,search,search,more]
    constructor
    · rintro (⟨a,j⟩|⟨y,u,v⟩)
      · exact ⟨a,.inl j⟩
      · obtain ⟨a,j,rfl⟩ := (t d c b i p y).mp u
        exact ⟨a,.inr ⟨j,(g d c b _ j).mp v⟩⟩
    · rintro ⟨a,j|⟨j,v⟩⟩
      · exact .inl ⟨a,j⟩
      · exact .inr ⟨_,(t d c b i p _).mpr ⟨a,j,rfl⟩,(g d c b _ j).mpr v⟩

/-- The first track is the local display, the second is the guessed raw word. -/
theorem visible {S : System} (h : Local S) (side : Bool) :
    Cover S (showTo side) (Prod.fst : Letter × Letter → Letter) := by
  refine ⟨fun _ _ _ _ _ _ _ _ => stable side,?_⟩
  intro R
  obtain ⟨D,f⟩ := propagate h R
  obtain ⟨T,g⟩ := h.display side
  refine ⟨parallel T D Prod.snd And,?_⟩
  intro w
  rw [← projected]
  change accepts (pre T D) w ↔ _
  rw [before]
  constructor
  · rintro ⟨y,a,t⟩
    obtain ⟨d,c,b,i,u,v,rfl⟩ := (g w y).mp a
    exact ⟨d,c,b,i,u,(f d c b i u.1.1).mp t,v⟩
  · rintro ⟨d,c,b,i,u,v,rfl⟩
    exact ⟨_,(g _ _).mpr ⟨d,c,b,i,u,rfl,rfl⟩,(f d c b i u.1.1).mpr v⟩

theorem criterion {S : System} (h : Local S) :
    ((∃ D, Outputs S (showTo false) D) ∧ (∃ D, Outputs S (showTo true) D)) ↔
    ∃ H, Bounded S H :=
  Reader.pair (visible h false) (visible h true) (splitAtZero false)

#print axioms combine
#print axioms before
#print axioms propagate
#print axioms visible
#print axioms criterion
end Readers.ScanStep
