import WireAddress

namespace CutBounds
open Finset
set_option autoImplicit false
noncomputable section
variable {n t : ℕ} {V E : Type}

def portAt (size : t ≤ 2^n) (i : Fin t) : Addr n := ⟨i.val,lt_of_lt_of_le i.isLt size⟩

theorem portInjective (size : t ≤ 2^n) : Function.Injective (portAt size) :=
  fun _ _ eq => Fin.ext (congrArg (fun j : Addr n => j.val) eq)

theorem sliceInjective (size : t ≤ 2^n) : Function.Injective (whole n t) := by
  intro x y eq
  funext i
  have a := congrFun eq (portAt size i)
  simpa [whole,portAt] using a

def keepTest (size : t ≤ 2^n) (D : Finset (Addr n)) :=
  univ.filter (fun i => portAt size i ∈ D)

theorem keepTestSize (size : t ≤ 2^n) (D : Finset (Addr n)) :
    (keepTest size D).card ≤ D.card :=
  card_le_card_of_injOn (portAt size) (fun _ h => (mem_filter.mp h).2)
    (portInjective size).injOn

def onSlice (size : t ≤ 2^n) (G : Program (Addr n) V E) : Program (Fin t) V E where
  edges := G.edges
  src := G.src
  dst := G.dst
  start := G.start
  stop := G.stop
  distinct := G.distinct
  rank := G.rank
  rise := G.rise
  test := fun e => keepTest size (G.test e)
  one := fun e he => (keepTestSize size _).trans (G.one e he)
  enable := fun e x => G.enable e (whole n t x)
  agree := by
    intro e x y eq
    apply G.agree
    intro i hi
    by_cases h : i.val < t
    · simp only [whole,dif_pos h]
      exact eq ⟨i.val,h⟩ (mem_filter.mpr ⟨mem_univ _,hi⟩)
    · simp [whole,h]

variable (size : t ≤ 2^n) (G : Program (Addr n) V E)

theorem sameRoutes (u v : V) (p : List E) :
    Route (onSlice size G) u v p ↔ Route G u v p := by
  constructor
  · intro a
    induction a with
    | nil => exact .nil _
    | step he _ ih => exact .step he ih
  · intro a
    induction a with
    | nil => exact .nil _
    | step he _ ih => exact .step he ih

theorem sameRun (x : Word (Fin t)) :
    Accepts (onSlice size G) x ↔ Accepts G (whole n t x) := by
  constructor
  · rintro ⟨p,a,b⟩
    exact ⟨p,(sameRoutes size G _ _ _).mp a,b⟩
  · rintro ⟨p,a,b⟩
    exact ⟨p,(sameRoutes size G _ _ _).mpr a,b⟩

theorem sameSites (p : List E) (i : Fin t) :
    (i ∈ seen (onSlice size G) p ↔ portAt size i ∈ seen G p) ∧
    (i ∈ repeated (onSlice size G) p ↔ portAt size i ∈ repeated G p) := by
  induction p with
  | nil => simp [seen,repeated]
  | cons e p ih =>
    have h : i ∈ (onSlice size G).test e ↔ portAt size i ∈ G.test e := by
      simp [onSlice,keepTest]
    simp only [seen,repeated,mem_union,mem_inter,h,ih.1,ih.2,and_self]

theorem sliceBudget {r : ℕ} (budget : Restricted G r) :
    Restricted (onSlice size G) r := by
  intro p path
  have a := budget p ((sameRoutes size G _ _ p).mp path)
  refine le_trans ?_ a
  exact card_le_card_of_injOn (portAt size)
    (fun i h => (sameSites size G p i).2.mp h) (portInjective size).injOn

#print axioms portInjective
#print axioms sliceInjective
#print axioms keepTestSize
#print axioms sameRoutes
#print axioms sameRun
#print axioms sameSites
#print axioms sliceBudget
end
end CutBounds

