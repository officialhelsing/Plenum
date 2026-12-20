import Std
/- A two-step period and a nearly complete one-step prefix. -/
namespace Exchange.Traces
variable {α : Type} {Y : Nat → α} {p q : Nat}
set_option maxHeartbeats 1200000

def Good (Y : Nat → α) (p j : Nat) := Y j=Y (p+j)

structure Trace (Y : Nat → α) (p q : Nat) : Prop where
  pos : 0<p
  long : 4≤q
  twice : ∀ j, j+2<p+q → Y j=Y (p+(p+j))
  wrap : ∀ j, j+2<p+p → Y (p+q+j)=Y j
  start : ∀ j, j+2<q → Good Y p j

-- Pull a comparison back by q while preserving both bits in reverse order.
theorem descend (f : Trace Y p q) (j : Nat) (fit : j+2<p+q) :
    (Good Y p j ↔ Good Y p (j%q)) ∧ (Good Y p j → Y j=Y (j%q)) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases base : j<q
    · simp [Nat.mod_eq_of_lt base]
    have qpos := f.long
    have z := ih (j-q) (by omega) (by omega)
    have a := f.twice j fit
    have b := f.wrap (j-q) (by omega)
    have c := f.wrap (p+(j-q)) (by omega)
    rw [show p+q+(j-q)=p+j by omega] at b
    rw [show p+q+(p+(j-q))=p+(p+j) by omega] at c
    have e := a.trans c
    have eq : Good Y p j ↔ Good Y p (j-q) := by
      unfold Good
      rw [e,b,eq_comm]
    rw [Nat.mod_eq_sub_mod (show q≤j by omega)]
    exact ⟨eq.trans z.1,fun g => g.trans (b.trans (z.2 (eq.mp g)))⟩

theorem advance (f : Trace Y p q) (j : Nat) (fit : j+2<q) :
    Good Y p ((p+j)%q) ∧ Y j=Y ((p+j)%q) := by
  have e := f.start j fit
  have g : Good Y p (p+j) := Eq.trans (Eq.symm e) (f.twice j (by omega))
  have r := descend f (p+j) (by omega)
  exact ⟨r.1.mp g,Eq.trans e (r.2 g)⟩

theorem interior (f : Trace Y p q) (sm : 2≤p%q) (bg : p%q+2≤q) :
    ∀ j, j<p+p+q-2 → Good Y p j := by
  have qpos := f.long
  have pp := f.pos
  have init (i : Nat) (hi : i<q) : Good Y p i := by
    by_cases early : i+2<q
    · exact f.start i early
    have e := (advance f (i-p%q) (by omega)).1
    rw [←Nat.mod_add_mod, Nat.add_sub_of_le (show p%q≤i by omega),
      Nat.mod_eq_of_lt hi] at e
    exact e
  intro j hj
  by_cases fit : j+2<p+q
  · exact (descend f j fit).1.mpr (init _ (Nat.mod_lt _ (by omega)))
  have a : Good Y p (j-p) := (descend f (j-p) (by omega)).1.mpr
    (init _ (Nat.mod_lt _ (by omega)))
  have w := f.twice (j-p) (by omega)
  unfold Good at a ⊢
  rw [Nat.add_sub_of_le (show p≤j by omega)] at w a
  exact a.symm.trans w

theorem rigid (f : Trace Y p q) (nz : p%q≠0)
    (gap : ¬∀ j, j<p+p+q-2 → Good Y p j) :
    ∀ j, j+2<q → Y j=Y 0 := by
  have sz := Nat.mod_lt p (show 0<q by have := f.long;omega)
  have cut : p%q=1 ∨ p%q+1=q := by
    apply Classical.byContradiction
    intro no
    exact gap (interior f (by omega) (by omega))
  intro j
  induction j with
  | zero => exact fun _ => rfl
  | succ j ih =>
    intro fit
    rcases cut with pos|neg
    · have e := (advance f j (by omega)).2
      rw [←Nat.mod_add_mod,pos,show 1+j=j+1 by omega,Nat.mod_eq_of_lt (by omega)] at e
      exact e.symm.trans (ih (by omega))
    have e := (advance f (j+1) fit).2
    rw [←Nat.mod_add_mod,show p%q+(j+1)=j+q by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at e
    exact e.trans (ih (by omega))

#print axioms descend
#print axioms rigid
end Exchange.Traces
