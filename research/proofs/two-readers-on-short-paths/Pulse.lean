import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

namespace Readers.Pulse
set_option autoImplicit false

/- A block is stored in reverse transmission order, last bit first. -/
abbrev Block := List Bool
abbrev Signal := ℕ → Bool

def lamp (w : Block) := w.headD false

def tick : Block → Block
  | [] => []
  | b :: w => (b != lamp w) :: tick w

def readAt : ℕ → Block → Bool
  | 0, w => lamp w
  | t+1, w => readAt t (tick w)

def delta (x : Signal) : Signal := fun t => x t != x (t+1)
def shift (x : Signal) : Signal := fun t => x (t+1)

def code : ℕ → Signal → Block
  | 0, _ => []
  | k+1, x => x 0 :: code k (delta x)

theorem size (k : ℕ) (x : Signal) : (code k x).length = k := by
  induction k generalizing x <;> simp_all [code]

theorem dropColumn (k : ℕ) (x : Signal) (z : Block) :
    ∃ w, tick (code (k+1) x ++ z) = code k (shift x) ++ w := by
  induction k generalizing x with
  | zero => exact ⟨_,rfl⟩
  | succ k ih =>
    obtain ⟨w,hw⟩ := ih (delta x)
    refine ⟨w,?_⟩
    rw [code, List.cons_append, tick, hw]
    conv => rhs; rw [code, List.cons_append]
    have e : delta (shift x) = shift (delta x) := rfl
    rw [e]
    simp [lamp,code,shift,delta]

theorem arbitrary (k : ℕ) (x : Signal) (z : Block) (i : ℕ) (lt : i < k) :
    readAt i (code k x ++ z) = x i := by
  induction i generalizing k x z with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨w,hw⟩ := dropColumn k x z
      rw [readAt,hw]
      exact ih k (shift x) w (by omega)

theorem prescribed (k : ℕ) (x : Signal) (i : ℕ) (lt : i < k) :
    readAt i (code k x) = x i := by simpa using arbitrary k x [] i lt

def ones : List Bool → ℕ
  | [] => 0
  | b :: w => b.toNat + ones w

/-- False starts a pair of lit blocks. Drop the first, keep the second.
    A dark block stays dark. Stop only between pairs. -/
inductive Thin : Bool → List Bool → List Bool → Prop
  | nil : Thin false [] []
  | dark {s a b} : Thin s a b → Thin s (false :: a) (false :: b)
  | first {a b} : Thin true a b → Thin false (true :: a) (false :: b)
  | second {a b} : Thin false a b → Thin true (true :: a) (true :: b)

theorem halves {s : Bool} {a b : List Bool} (h : Thin s a b) :
    s.toNat + ones a = 2 * ones b := by
  induction h with
  | nil => rfl
  | dark h ih => simpa [ones] using ih
  | first h ih => simpa [ones] using ih
  | second h ih => simp [ones] at *; omega

def space : List Bool → List Bool
  | [] => []
  | b :: a => false :: b :: space a

theorem spaceCount (w : List Bool) : ones (space w) = ones w := by
  induction w <;> simp_all [space,ones]

theorem spaceThin {s : Bool} {a b : List Bool} (h : Thin s a b) :
    Thin s (space a) (space b) := by
  induction h with
  | nil => exact .nil
  | dark _ ih => exact .dark (.dark ih)
  | first _ ih => exact .dark (.first ih)
  | second _ ih => exact .dark (.second ih)

def bright (t : ℕ) (ps : List Block) := ps.map (readAt t)
def next (ps : List Block) := ps.map tick

theorem tomorrow (t : ℕ) (ps : List Block) :
    bright t (next ps) = bright (t+1) ps := by
  simp only [bright,next,List.map_map]
  rfl

/-- Each schedule starts lit and first drops one of every pair.
    At later times, interleave a dark lamp before every old lamp. -/
def double : List Signal → List Signal
  | [] => []
  | x :: l => (fun t => decide (t = 0)) ::
      (fun t => match t with | 0 => true | i+1 => x i) :: double l

def plan : ℕ → List Signal
  | 0 => [fun _ => true]
  | k+1 => double (plan k)

def row (t : ℕ) (l : List Signal) := l.map (fun x => x t)

theorem planSize (k : ℕ) : (plan k).length = 2^k := by
  have aux (l : List Signal) : (double l).length = 2 * l.length := by
    induction l <;> simp_all [double]
    omega
  induction k with
  | zero => rfl
  | succ k ih => rw [plan,aux,ih,pow_succ,Nat.mul_comm]

theorem shifted (l : List Signal) (t : ℕ) :
    row (t+1) (double l) = space (row t l) := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (fun v => false :: x t :: v) ih

theorem starts (k : ℕ) : ∀ x ∈ plan k, x 0 = true := by
  cases k with
  | zero => simp [plan]
  | succ k =>
    rw [plan]
    generalize plan k = l
    induction l <;> simp_all [double]

theorem opened (l : List Signal) (h : ∀ x ∈ l, x 0 = true) :
    Thin false (row 0 (double l)) (row 1 (double l)) := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    change Thin false (true :: true :: row 0 (double l)) (false :: x 0 :: row 1 (double l))
    rw [a]
    exact .first (.second b)

theorem schedule (k : ℕ) :
    (∀ t < k, Thin false (row t (plan k)) (row (t+1) (plan k))) ∧
    ones (row k (plan k)) = 1 := by
  induction k with
  | zero => exact ⟨fun t h => by omega,rfl⟩
  | succ k ih =>
    rw [plan]
    constructor
    · intro t lt
      cases t with
      | zero => exact opened _ (starts k)
      | succ t =>
        rw [shifted,shifted]
        exact spaceThin (ih.1 t (by omega))
    · rw [shifted,spaceCount,ih.2]

def padding (k : ℕ) := (plan k).map (code (k+1))

theorem padSize (k : ℕ) :
    (padding k).length = 2^k ∧ ∀ w ∈ padding k, w.length = k+1 := by
  simp [padding,planSize,size]

theorem atTime (k t : ℕ) (le : t ≤ k) :
    bright t (padding k) = row t (plan k) := by
  simp only [bright,padding,List.map_map,row]
  apply List.map_congr_left
  intro x _
  exact prescribed _ x t (by omega)

def Ready (k : ℕ) (ps : List Block) :=
  (∀ t < k, Thin false (bright t ps) (bright (t+1) ps)) ∧ ones (bright k ps) = 1

theorem realizable (k : ℕ) : Ready k (padding k) := by
  constructor
  · intro t lt
    rw [atTime _ _ (by omega),atTime _ _ (by omega)]
    exact (schedule k).1 t lt
  · rw [atTime _ _ le_rfl]
    exact (schedule k).2

theorem follows {k : ℕ} {ps : List Block} (h : Ready (k+1) ps) :
    Ready k (next ps) := by
  unfold Ready
  simp only [tomorrow]
  exact ⟨fun t lt => h.1 (t+1) (by omega),h.2⟩

def mass (ps : List Block) := ones (bright 0 ps)

theorem exactMass {k : ℕ} {ps : List Block} (h : Ready k ps) :
    mass ps = 2^k := by
  induction k generalizing ps with
  | zero => exact h.2
  | succ k ih =>
    have a := halves (h.1 0 (by omega))
    have b := ih (follows h)
    rw [mass,tomorrow] at b
    change ones (bright 1 ps) = 2^k at b
    rw [mass,pow_succ,← b,Nat.mul_comm]
    simpa using a

structure View where
  x : Block
  y : Block
  ps : List Block

def move (v : View) : View := ⟨tick v.x,tick v.y,next v.ps⟩

def enabled (v : View) := 1 < mass v.ps ∧ lamp v.x = lamp v.y ∧
    Thin false (bright 0 v.ps) (bright 1 v.ps)

theorem descent {v : View} (h : enabled v) : mass v.ps = 2 * mass (move v).ps := by
  change ones (bright 0 v.ps) = 2 * ones (bright 0 (next v.ps))
  rw [tomorrow]
  simpa using halves h.2.2

theorem decreases {v : View} (h : enabled v) :
    0 < mass (move v).ps ∧ mass (move v).ps < mass v.ps := by
  have e := descent h
  have u := h.1
  omega

inductive Walk : ℕ → View → View → Prop
  | nil (v) : Walk 0 v v
  | step {i u v} : enabled u → Walk i (move u) v → Walk (i+1) u v

theorem lengthBound {i : ℕ} {u v : View} (p : Walk i u v) (h : 0 < mass u.ps) :
    2^i ≤ mass u.ps := by
  induction p with
  | nil => simpa using h
  | step e _ ih =>
    have le := ih (decreases e).1
    rw [descent e,pow_succ]
    omega

theorem lampCount (ps : List Block) : mass ps ≤ ps.length := by
  unfold mass bright
  induction ps with
  | nil => exact le_rfl
  | cons w ps ih =>
    simp only [List.map_cons,List.length_cons,ones]
    cases readAt 0 w <;> simp <;> omega

/-- The same rule at both readers. Identity pairs require equality,
    additional move pairs require agreement, terminal identities carry pins. -/
structure Valid (f : View → Prop) : Prop where
  follow : ∀ v, enabled v → (f v ↔ f (move v))
  pin : ∀ v, ¬ enabled v → (f v ↔ mass v.ps = 1)

def yes (v : View) := ∃ i w, Walk i v w ∧ mass w.ps = 1

theorem existsRule : Valid yes := by
  constructor
  · intro v e
    constructor
    · rintro ⟨i,w,p,h⟩
      cases p with
      | nil => exact False.elim ((Nat.ne_of_gt e.1) h)
      | step _ p => exact ⟨_,_,p,h⟩
    · rintro ⟨i,w,p,h⟩
      exact ⟨_,_,.step e p,h⟩
  · intro v no
    constructor
    · rintro ⟨i,w,p,h⟩
      cases p with
      | nil => exact h
      | step e _ => exact False.elim (no e)
    · exact fun h => ⟨0,v,.nil _,h⟩

theorem forced {f : View → Prop} (ok : Valid f) (k : ℕ) (x y : Block)
    (ps : List Block) (h : Ready k ps) :
    f ⟨x,y,ps⟩ ↔ ∀ i < k, readAt i x = readAt i y := by
  induction k generalizing x y ps with
  | zero =>
    have ne : ¬ enabled ⟨x,y,ps⟩ := fun e => Nat.ne_of_gt e.1 h.2
    rw [ok.pin _ ne]
    exact ⟨fun _ i lt => by omega,fun _ => h.2⟩
  | succ k ih =>
    have huge : 1 < mass ps := by
      rw [exactMass h,pow_succ]
      have : 0 < 2^k := Nat.pow_pos (by decide)
      omega
    by_cases a : lamp x = lamp y
    · have e : enabled ⟨x,y,ps⟩ := ⟨huge,a,h.1 0 (by omega)⟩
      rw [ok.follow _ e]
      change f ⟨tick x,tick y,next ps⟩ ↔ _
      rw [ih _ _ _ (follows h)]
      constructor
      · intro r i lt
        cases i with
        | zero => exact a
        | succ i => exact r i (by omega)
      · intro r i lt
        exact r (i+1) (by omega)
    · have ne : ¬ enabled ⟨x,y,ps⟩ := fun e => a e.2.1
      rw [ok.pin _ ne]
      exact ⟨fun q => False.elim ((Nat.ne_of_gt huge) q),
        fun r => False.elim (a (r 0 (by omega)))⟩

def stream {n : ℕ} (x : Fin n → Bool) : Signal := fun i => if h : i < n then x ⟨i,h⟩ else false
def word {n : ℕ} (x : Fin n → Bool) := code n (stream x)

theorem equality {f : View → Prop} (ok : Valid f) {n : ℕ} (x y : Fin n → Bool) :
    f ⟨word x,word y,padding n⟩ ↔ x = y := by
  rw [forced ok n _ _ _ (realizable n)]
  constructor
  · intro h
    funext i
    have a := h i.val i.isLt
    unfold word at a
    rw [prescribed _ _ _ i.isLt,prescribed _ _ _ i.isLt] at a
    simpa [stream,i.isLt] using a
  · rintro rfl _ _
    rfl

theorem memory {Q : Type} [Fintype Q] (n : ℕ) {f : View → Prop} (ok : Valid f)
    (after : (Fin n → Bool) → Q) (finish : Q → (Fin n → Bool) → Prop)
    (implements : ∀ x y, finish (after x) y ↔ f ⟨word x,word y,padding n⟩) :
    2^n ≤ Fintype.card Q := by
  have inj : Function.Injective after := by
    intro x y h
    have a := (implements x x).mpr ((equality ok x x).mpr rfl)
    rw [h] at a
    exact ((equality ok y x).mp ((implements y x).mp a)).symm
  simpa only [Fintype.card_pi_const, Fintype.card_bool] using Fintype.card_le_of_injective after inj

#print axioms size
#print axioms dropColumn
#print axioms arbitrary
#print axioms prescribed
#print axioms halves
#print axioms spaceCount
#print axioms spaceThin
#print axioms tomorrow
#print axioms planSize
#print axioms shifted
#print axioms starts
#print axioms opened
#print axioms schedule
#print axioms padSize
#print axioms atTime
#print axioms realizable
#print axioms follows
#print axioms exactMass
#print axioms descent
#print axioms decreases
#print axioms lengthBound
#print axioms lampCount
#print axioms existsRule
#print axioms forced
#print axioms equality
#print axioms memory
end Readers.Pulse
