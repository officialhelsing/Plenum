import Wire

namespace Readers.Display
open Readers.Pulse Readers.Obstruction Readers.Fold Readers.Tableau
open Readers.Wire Readers.Reader
set_option autoImplicit false

/-- false for the left observer and true for the right observer. -/
def index (side : Bool) (i : ℕ) := if side then right i else left i

/-- The first transmitted digit carries the largest lexical weight. -/
def key : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, a => (a%2)*2^d + key d (a/2)

/-- Choose within a fiber. Indices 0 and m on the left are singletons. -/
def choose (side : Bool) (d h : ℕ) :=
  let m := 2^d
  if side then
    if addr m (2*h) % 2 = 0 then 2*h else 2*h+1
  else
    if h=0 ∨ h=m then 2*h-1
    else if key (d+1) (addr m (2*h-1)) ≤ key (d+1) (addr m (2*h)) then 2*h-1 else 2*h

theorem representative (side : Bool) {d i : ℕ} (p : i < 2*2^d) :
    let r := choose side d (index side i)
    r < 2*2^d ∧ index side r = index side i := by
  cases side <;> simp only [choose,index,Bool.false_eq_true,if_false,if_true,left,right]
    <;> split_ifs <;> omega

def address (side : Bool) (d i : ℕ) := addr (2^d) (choose side d (index side i))

theorem bound (side : Bool) {d i : ℕ} (p : i < 2*2^d) : address side d i < 2*2^d :=
  addrBound (representative side p).1

theorem fibers (side : Bool) {d i j : ℕ} (a : i < 2*2^d) (b : j < 2*2^d) :
    address side d i = address side d j ↔ index side i = index side j := by
  constructor
  · intro h
    have t := congrArg (rank (2^d)) h
    unfold address at t
    rw [encode (representative side a).1,encode (representative side b).1] at t
    exact (representative side a).2.symm.trans
      ((congrArg (index side) t).trans (representative side b).2)
  · intro h
    rw [address,address,h]

def showTo (side : Bool) : ViewOf Letter :=
  fun d c b i => serial d c b (address side d i)

/-- Base.bank is a function on all naturals. Unsent entries beyond d
    are deliberately absent from this comparison. -/
theorem transport {d : ℕ} (S : System) (c : List Block) {b z : Base d}
    (x : b.x=z.x) (y : b.y=z.y) (g : ∀ j, j≤d → b.bank j=z.bank j) (i : ℕ) :
    live S c b i ↔ live S c z i := by
  unfold live legal
  simp only [x,y]
  constructor
  · rintro ⟨⟨a,h,t⟩,u⟩
    exact ⟨⟨a,fun j v => by rw [← g j v]; exact h j v,t⟩,u⟩
  · rintro ⟨⟨a,h,t⟩,u⟩
    exact ⟨⟨a,fun j v => by rw [g j v]; exact h j v,t⟩,u⟩

theorem stable {S : System} (side : Bool) {d e : ℕ} {c t : List Block}
    {b : Base d} {z : Base e} {i j : ℕ} (p : live S c b i) (q : live S t z j)
    (v : showTo side d c b i = showTo side e t z j) :
    Yes S c b i ↔ Yes S t z j := by
  unfold showTo at v
  obtain ⟨de,aa⟩ := width (bound side p.1.1) (bound side q.1.1) v
  subst e
  rw [← aa] at v
  obtain ⟨ct,x,y,g⟩ := baseUnique (bound side p.1.1) v
  subst t
  have eq := transport S c x y g
  have l : live S c b j := (eq j).mpr q
  have e := (fibers side p.1.1 q.1.1).mp aa
  have common : left i=left j ∨ right i=right j := by
    cases side
    · exact .inl e
    · exact .inr e
  have u : Yes S c b j ↔ Yes S c z j :=
    ⟨fun h k a r => (eq k).mp (h k a r),fun h k a r => (eq k).mpr (h k a r)⟩
  refine Iff.trans ?_ u
  rcases (neighbors i j).mp common with rfl|rfl|rfl
  · rfl
  · exact (existsRule _ (live S c b) i p.1.1 p).1 l.1.1 l
  · exact ((existsRule _ (live S c b) j l.1.1 l).1 p.1.1 p).symm

theorem splitAtZero (side : Bool) : Split (showTo side) :=
  fun d c => factor d (address side d 0) c

theorem everyRun {S : System} {side : Bool} {D : Scan Letter}
    (ok : Outputs S (showTo side) D) {n : ℕ} (u : Runs S n) :
    2^n ≤ @Fintype.card D.Q D.fin := by
  refine Window.states ok u (Nat.lt_two_pow_self (n:=n)) ?_
  intro c
  obtain ⟨l,r,t⟩ := factor n (address side n (Window.startRank (2^n) n)) c
  exact ⟨fun x => l (Window.place (2^n) x),fun y => r (Window.place (2^n) y),fun x y => t _ _⟩

theorem impossible {S : System} (nonstop : ∀ H, ¬ Bounded S H) (side : Bool) :
    ¬ ∃ D, Outputs S (showTo side) D := by
  rintro ⟨D,ok⟩
  apply nonstop (@Fintype.card D.Q D.fin)
  intro n u
  exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (everyRun ok u)

/-- Remaining full-record finite-scan premise, stated on the nine
    literal letters with projection from pairs of those letters. -/
def Joint (S : System) (side : Bool) (π : Letter × Letter → Letter) :=
  ∀ R, ∃ D : Scan (Letter × Letter), ∀ w, (∃ a, a.map π = w ∧ accepts D a) ↔
    ∃ d c b i, live S c b i ∧ Bounds.search S R d c b i ∧ showTo side d c b i = w

theorem iffBounded (S : System) (u : Joint S false Prod.fst) (v : Joint S true Prod.snd) :
    ((∃ D, Outputs S (showTo false) D) ∧ (∃ D, Outputs S (showTo true) D)) ↔
    ∃ H, Bounded S H :=
  Reader.pair (π:=Prod.fst) (ρ:=Prod.snd)
    ⟨fun _ _ _ _ _ _ _ _ => stable false,u⟩
    ⟨fun _ _ _ _ _ _ _ _ => stable true,v⟩ (splitAtZero false)

#print axioms representative
#print axioms bound
#print axioms fibers
#print axioms transport
#print axioms stable
#print axioms splitAtZero
#print axioms everyRun
#print axioms impossible
#print axioms iffBounded
end Readers.Display
