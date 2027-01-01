import Bounds
import Mathlib.Data.Fintype.Powerset

namespace Readers.Reader
open Readers.Pulse Readers.Tableau Readers.Bounds Readers.Fold
set_option autoImplicit false
variable {A B : Type}

/-- Hidden letters can be guessed with a finite set of possible states. -/
structure Scan (X : Type) where
  Q : Type
  fin : Fintype Q
  start : Q
  step : Q → X → Q
  final : Q → Prop

def accepts (D : Scan A) (w : List A) := D.final (w.foldl D.step D.start)

def push (D : Scan A) (π : A → B) (s : Set D.Q) (y : B) : Set D.Q :=
  {v | ∃ u ∈ s, ∃ x, π x = y ∧ D.step u x = v}

noncomputable def image (D : Scan A) (π : A → B) : Scan B where
  Q := Set D.Q
  fin := by letI := D.fin; infer_instance
  start := {D.start}
  step := push D π
  final := fun s => ∃ v ∈ s, D.final v

theorem paths (D : Scan A) (π : A → B) (s : Set D.Q) (w : List B) (v : D.Q) :
    v ∈ w.foldl (push D π) s ↔
    ∃ u ∈ s, ∃ a : List A, a.map π = w ∧ a.foldl D.step u = v := by
  induction w generalizing s with
  | nil =>
    constructor
    · exact fun h => ⟨v,h,[],rfl,rfl⟩
    · rintro ⟨u,e,_|⟨x,l⟩,b,t⟩
      · change u=v at t
        exact t ▸ e
      · cases b
  | cons y w ih =>
    rw [List.foldl_cons,ih]
    constructor
    · rintro ⟨q,⟨u,e,x,rfl,rfl⟩,a,rfl,t⟩
      exact ⟨u,e,x::a,rfl,t⟩
    · rintro ⟨u,e,_|⟨x,l⟩,b,t⟩
      · cases b
      · simp only [List.map_cons,List.cons.injEq] at b
        exact ⟨D.step u x,⟨u,e,x,b.1,rfl⟩,l,b.2,t⟩

theorem projected (D : Scan A) (π : A → B) (w : List B) :
    accepts (image D π) w ↔ ∃ a, a.map π = w ∧ accepts D a := by
  change (∃ v ∈ w.foldl (push D π) {D.start}, D.final v) ↔ _
  constructor
  · rintro ⟨v,p,h⟩
    obtain ⟨u,e,a,b,t⟩ := (paths D π _ _ _).mp p
    change u=D.start at e
    subst u
    exact ⟨a,b,by unfold accepts; rwa [t]⟩
  · rintro ⟨a,b,h⟩
    exact ⟨_,(paths D π _ _ _).mpr ⟨D.start,rfl,a,b,rfl⟩,h⟩

abbrev ViewOf (Y : Type) :=
  ∀ d : ℕ, List Block → Obstruction.Base d → ℕ → List Y

def Outputs (S : System) (V : ViewOf B) (D : Scan B) :=
  Correct S (fun d c b i => accepts D (V d c b i))

/-- Agreement on indistinguishable histories and a synchronous
    full-information scan of each fixed-depth successor test. -/
structure Cover (S : System) (V : ViewOf B) (π : A → B) : Prop where
  uniform : ∀ d c b i e t z j, live S c b i → live S t z j →
    V d c b i = V e t z j → (Yes S c b i ↔ Yes S t z j)
  joint : ∀ R, ∃ D : Scan A, ∀ w, (∃ a, a.map π = w ∧ accepts D a) ↔
    ∃ d c b i, live S c b i ∧ search S R d c b i ∧ V d c b i = w

theorem reader {S : System} {V : ViewOf B} {π : A → B}
    (h : Cover S V π) {R : ℕ} (p : Radius S R) : ∃ D, Outputs S V D := by
  obtain ⟨D,best⟩ := h.joint R
  refine ⟨image D π,?_⟩
  have correct (d : ℕ) (c : List Block) (b : Obstruction.Base d) (i : ℕ)
      (v : live S c b i) :
      accepts (image D π) (V d c b i) ↔ Yes S c b i := by
    rw [projected,best]
    constructor
    · rintro ⟨e,t,z,j,u,a,l⟩
      exact (h.uniform _ _ _ _ _ _ _ _ u v l).mp ((distance _ _ _ _ _ _ u.1.1).mp a).1
    · intro y
      exact ⟨d,c,b,i,v,(distance _ _ _ _ _ _ v.1.1).mpr ⟨y,p d c b i v.1.1 y⟩,rfl⟩
  intro d c b i q v
  have law := existsRule _ (live S c b) i q v
  have same := correct d c b i v
  exact ⟨fun t u => same.trans ((law.1 t u).trans (correct d c b _ u).symm),
    fun stop => same.trans (law.2 stop)⟩

def Split (V : ViewOf B) :=
  ∀ d c, ∃ l r : (Fin (2^d) → Bool) → List B, ∀ x y,
    V d c (Obstruction.sample x y) 0 = l x ++ r y

theorem stateCut {V : ViewOf B} (h : Split V) (D : Scan B) :
    Fits (fun d c b i => accepts D (V d c b i)) (@Fintype.card D.Q D.fin) := by
  letI := D.fin
  let e := Fintype.equivFin D.Q
  intro d c
  obtain ⟨l,r,z⟩ := h d c
  refine ⟨fun x => e ((l x).foldl D.step D.start),
    fun q y => D.final ((r y).foldl D.step (e.symm q)),?_⟩
  intro x y
  simp only [accepts,z,List.foldl_append,Equiv.symm_apply_apply]

/-- Both readers observe one stream each. No hidden state is shared.
    Only one of the two needs a common-suffix factorization. -/
theorem pair {S : System} {V W : ViewOf B} {π ρ : A → B}
    (l : Cover S V π) (r : Cover S W ρ) (sep : Split V) :
    ((∃ D, Outputs S V D) ∧ (∃ D, Outputs S W D)) ↔ ∃ H, Bounded S H := by
  constructor
  · rintro ⟨⟨D,h⟩,_⟩
    exact ⟨_,finiteBound h (stateCut sep D)⟩
  · rintro ⟨H,u⟩
    have p := (exactRadius S (2*H)).mpr (by rwa [show 2*H/2=H by omega])
    exact ⟨reader l p,reader r p⟩

#print axioms paths
#print axioms projected
#print axioms reader
#print axioms stateCut
#print axioms pair
end Readers.Reader
