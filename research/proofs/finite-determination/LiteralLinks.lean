import LiteralFamily
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l p L J : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1900000
open scoped Classical
open Exchange.Traces Avoidance.ReturnGap.Fringe
namespace Sharp

structure Data (u : Dict k) (a b c d : ℕ → Prop) : Prop where
  aa : ∀ i, Edge u.p u.p i ↔ a i
  bb : ∀ i, Edge u.p u.q i ↔ b i
  cc : ∀ i, Edge u.q u.p i ↔ c i
  dd : ∀ i, Edge u.q u.q i ↔ d i

structure Cuts (u : Dict k) (a b c d : ℕ → Prop) : Prop where
  aa : ∀ i, Direct u u.p u.p i ↔ a i
  bb : ∀ i, Direct u u.p u.q i ↔ b i
  cc : ∀ i, Direct u u.q u.p i ↔ c i
  dd : ∀ i, Direct u u.q u.q i ↔ d i

theorem splitAt (u : Dict k) (x y : Word) (i : ℕ) :
    Direct u x y i ↔ (0<i ∧ Edge x y i ∧
      (∀ j, 0<j → j<i → Edge x u.p j → Edge u.p y (i-j) → False) ∧
      (∀ j, 0<j → j<i → Edge x u.q j → Edge u.q y (i-j) → False)) := by
  constructor
  · rintro ⟨p,e,a⟩
    exact ⟨p,e,a u.p (.inl rfl),a u.q (.inr rfl)⟩
  rintro ⟨p,e,a,b⟩
  refine ⟨p,e,?_⟩
  rintro w (rfl|rfl)
  · exact a
  exact b

def late (h i : ℕ) := 2*h<i ∧ i<3*h
def loopX (h i : ℕ) := 2*h≤i ∧ i<3*h
def noneAt (_ : ℕ) := (1:ℕ)=0

theorem raw (h : ℕ) (big : 2≤h) :
    Data (leftPair h big) (fun i => i=0 ∨ loopX h i) (late h) noneAt
      (fun i => i=0 ∨ i=h ∨ i=2*h) ∧
    Data (rightPair h big) (fun i => i=0 ∨ loopX h i) (fun i => i=h ∨ late h i)
      noneAt (fun i => i=0) := by
  constructor <;> constructor <;> intro i <;>
    simp only [leftPair,rightPair,link_iff (show 0<3*h by omega),loopX,late,noneAt]
  all_goals
    obtain ⟨a,b,c,d,e,f,g⟩ := patterns h i big
    first | assumption | simp [c,f]

theorem cuts (h : ℕ) (big : 2≤h) :
    Cuts (leftPair h big) (loopX h) (late h) noneAt (fun i => i=h) ∧
    Cuts (rightPair h big) (loopX h) (fun i => i=h ∨ late h i) noneAt noneAt := by
  obtain ⟨q,w⟩ := raw h big
  constructor <;> constructor <;> intro i
  all_goals
    simp only [splitAt,q.aa,q.bb,q.cc,q.dd,w.aa,w.bb,w.cc,w.dd,late,loopX,noneAt]
  all_goals
    constructor
    · rintro ⟨_,_,a,b⟩
      first | omega | by_contra e; apply b h <;> omega
    · intro e
      refine ⟨by omega,by omega,?_,?_⟩ <;> intros <;> omega

theorem silent {a b c d : ℕ → Prop} (raw : Data u a b c d)
    (q : ∀ i, 0<i → i<h → ¬a i ∧ ¬b i ∧ ¬c i ∧ ¬d i) : Quiet u h := by
  rintro x y (rfl|rfl) (rfl|rfl) i p lt <;>
    simp only [raw.aa,raw.bb,raw.cc,raw.dd]
  all_goals
    obtain ⟨e,f,g,w⟩ := q i p lt
    assumption

theorem quiet (h : ℕ) (big : 2≤h) :
    Quiet (leftPair h big) h ∧ Quiet (rightPair h big) h := by
  obtain ⟨q,w⟩ := raw h big
  refine ⟨silent q ?_,silent w ?_⟩ <;> intro i e f <;> unfold late loopX noneAt <;> omega

#print axioms raw
#print axioms cuts
#print axioms quiet

end Sharp
end
end Exchange.Reentry

