import Reader

namespace Readers.Window
open Readers.Pulse Readers.Tableau Readers.Bounds Readers.Fold Readers.Obstruction
set_option autoImplicit false

/-- The last n of the m positive heights carry the challenge. -/
def place {n : ℕ} (m : ℕ) (x : Fin n → Bool) (j : Fin m) :=
  if j.val < m-n then false else stream x (j.val-(m-n))

theorem first {m n : ℕ} (x : Fin n → Bool) :
    request (place m x) (m-n) = false := by
  generalize a : m-n = h
  cases h with
  | zero => rfl
  | succ k =>
    simp [request,stream,place,show k<m by omega,show k<m-n by omega]

theorem readBit {m n : ℕ} (x : Fin n → Bool) (le : n ≤ m) (i : Fin n) :
    request (place m x) (m-n+i.val+1) = x i := by
  simp [request,stream,place,show m-n+i.val<m by omega,
    show ¬ m-n+i.val<m-n by omega,i.isLt]

def startRank (m n : ℕ) := 2*(m-n)-1

theorem initialHeight {m n : ℕ} (lt : n<m) : left (startRank m n) = m-n := by
  unfold left startRank
  omega

theorem window {S : System} {d n : ℕ} {f : Label} (ok : Correct S f)
    (u : Runs S n) (lt : n < 2^d) :
    ∃ c, ∀ x y : Fin n → Bool,
      let b : Base d := sample (place (2^d) x) (place (2^d) y)
      live S c b (startRank (2^d) n) ∧
      (f d c b (startRank (2^d) n) ↔ x=y) := by
  obtain ⟨c,paid⟩ := implant u lt.le
  refine ⟨c,?_⟩
  intro x y b
  let s := startRank (2^d) n
  have es : left s = 2^d-n := initialHeight lt
  have sp : s < 2*2^d := by unfold s startRank; omega
  have v : live S c b s := by
    constructor
    · apply (passes _ _ sp).mpr
      rw [es,first,first]
    · exact paid _ es.ge (by omega)
  refine ⟨v,(Fold.forced (ok d c b) s sp v).trans ?_⟩
  constructor
  · intro h
    funext i
    let j := 2*(2^d-n+i.val)+1
    have e : left j = 2^d-n+i.val+1 := by unfold left j; omega
    have hj : j<2*2^d := by unfold j; omega
    have a := (passes _ _ hj).mp (h j (by unfold s startRank j; omega) hj).1
    rwa [e,readBit x lt.le,readBit y lt.le] at a
  · rintro rfl j low high
    exact ⟨(passes _ _ high).mpr rfl,paid _ (by unfold left at *; omega) (by unfold left; omega)⟩

/-- A uniform reader must have this many states. The split
    concerns the displayed string at the shifted starting address. -/
theorem states {S : System} {d n : ℕ} {Y : Type}
    {V : Reader.ViewOf Y} {D : Reader.Scan Y} (ok : Reader.Outputs S V D)
    (u : Runs S n) (lt : n < 2^d)
    (split : ∀ c, ∃ l r : (Fin n → Bool) → List Y, ∀ x y,
      V d c (sample (place (2^d) x) (place (2^d) y)) (startRank (2^d) n) = l x ++ r y) :
    2^n ≤ @Fintype.card D.Q D.fin := by
  letI := D.fin
  obtain ⟨c,cmp⟩ := window ok u lt
  obtain ⟨l,r,shape⟩ := split c
  let cut := fun x => (l x).foldl D.step D.start
  have eq (x y) : D.final ((r y).foldl D.step (cut x)) ↔ x=y := by
    have q := (cmp x y).2
    simp only [Reader.accepts,shape,List.foldl_append] at q
    exact q
  have inj : Function.Injective cut := by
    intro x y e
    have a := (eq x x).mpr rfl
    rw [e] at a
    exact ((eq y x).mp a).symm
  simpa only [Fintype.card_pi_const,Fintype.card_bool] using Fintype.card_le_of_injective cut inj

#print axioms first
#print axioms readBit
#print axioms initialHeight
#print axioms window
#print axioms states
end Readers.Window
