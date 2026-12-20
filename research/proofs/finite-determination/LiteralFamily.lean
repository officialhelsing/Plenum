import Example
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l p L J : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1900000
open scoped Classical
open Exchange.Traces Avoidance.ReturnGap.Fringe
namespace Sharp

/- Letter positions in each word are numbered from one. -/
def word (n : ℕ) (P : ℕ → Prop) : Word :=
  List.ofFn fun j : Fin n => decide (P (j.val+1))

theorem size (n : ℕ) (P : ℕ → Prop) : (word n P).length=n := by simp [word]

theorem at_letter {n : ℕ} (P : ℕ → Prop) (j : ℕ) (fit : j<n) :
    stream (word n P) j=some (decide (P (j+1))) := by simp [word,stream,fit]

def Links (n : ℕ) (P Q : ℕ → Prop) (i : ℕ) :=
  i<n ∧ ∀ j, 0<j → i+j≤n → (P (i+j) ↔ Q j)

theorem link_iff {n : ℕ} (hn : 0<n) (P Q : ℕ → Prop) (i : ℕ) :
    Edge (word n P) (word n Q) i ↔ Links n P Q i := by
  by_cases inside : i<n
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Edge,literal_hit (size _ P) (size _ Q) (by omega : i≤k)]
    constructor
    · intro e
      refine ⟨inside,?_⟩
      intro j pos fit
      have f := e (j-1) (by omega)
      rw [at_letter P _ (by omega),at_letter Q _ (by omega),
        show i+(j-1)+1=i+j by omega,show j-1+1=j by omega] at f
      simpa using f
    rintro ⟨_,e⟩ j fit
    rw [at_letter P _ (by omega),at_letter Q _ (by omega)]
    have f := e (j+1) (by omega) (by omega)
    rw [show i+j+1=i+(j+1) by omega]
    simp [f]
  rw [Edge,corr_digit,size,if_neg (by omega)]
  simp [Links,inside]

def single (h j : ℕ) := j=2*h
def stripe (h j : ℕ) := j=h ∨ j=2*h ∨ j=3*h
def doubleEnd (h j : ℕ) := j=h ∨ j=3*h-1 ∨ j=3*h

theorem patterns (h i : ℕ) (large : 2≤h) :
    (Links (3*h) (single h) (single h) i ↔ i=0 ∨ 2*h≤i ∧ i<3*h) ∧
    (Links (3*h) (single h) (stripe h) i ↔ 2*h<i ∧ i<3*h) ∧
    (Links (3*h) (stripe h) (single h) i ↔ False) ∧
    (Links (3*h) (stripe h) (stripe h) i ↔ i=0 ∨ i=h ∨ i=2*h) ∧
    (Links (3*h) (single h) (doubleEnd h) i ↔ i=h ∨ 2*h<i ∧ i<3*h) ∧
    (Links (3*h) (doubleEnd h) (single h) i ↔ False) ∧
    (Links (3*h) (doubleEnd h) (doubleEnd h) i ↔ i=0) := by
  unfold Links single stripe doubleEnd
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> constructor
  all_goals
    first
    | rintro ⟨_,e⟩
      have a := e (3*h-i)
      have b := e (3*h-1-i)
      have c := e (2*h-i)
      have d := e h
      have f := e (2*h)
      omega
    | intro a;exact ⟨by omega,by intros;omega⟩
    | intro bad;exact False.elim bad

theorem unequal {P : ℕ → Prop} (big : 2≤h) (yes : P h) :
    word (3*h) (single h) ≠ word (3*h) P := by
  intro eq
  have e := congrArg (fun x => stream x (h-1)) eq
  dsimp only at e
  rw [at_letter _ _ (by omega),at_letter _ _ (by omega),show h-1+1=h by omega] at e
  have no : ¬single h h := by unfold single;omega
  simp [yes,no] at e

def leftPair (h : ℕ) (big : 2≤h) : Dict (3*h-1) :=
  ⟨word (3*h) (single h),word (3*h) (stripe h),by rw [size];omega,
    by rw [size];omega,unequal big (.inl rfl)⟩

def rightPair (h : ℕ) (big : 2≤h) : Dict (3*h-1) :=
  ⟨word (3*h) (single h),word (3*h) (doubleEnd h),by rw [size];omega,
    by rw [size];omega,unequal big (.inl rfl)⟩

#print axioms patterns
#print axioms link_iff

end Sharp
end
end Exchange.Reentry

