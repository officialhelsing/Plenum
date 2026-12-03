import Std

/-!
The final-move obstruction for Wang tiles. Board coordinates range over the
whole integer plane. A step below uses a *weaker* guard than a legal game
step: at most one mismatch at the edited site before the edit. Thus the
impossibility applies in particular to every play in the one-defect game.
No effectiveness or undecidability claim is assumed or formalized here.
-/
namespace Repair

abbrev Site := Int × Int
abbrev Side := Fin 4  -- west, north, east, south

def neighbor (p : Site) (d : Side) : Site :=
  match d.val with
  | 0 => (p.1 - 1, p.2)
  | 1 => (p.1, p.2 + 1)
  | 2 => (p.1 + 1, p.2)
  | _ => (p.1, p.2 - 1)

theorem neighbor_ne (p : Site) (d : Side) : neighbor p d ≠ p := by
  rcases p with ⟨x,y⟩
  intro h
  unfold neighbor at h
  split at h <;> simp_all <;> omega

def opposite (d : Side) : Side := ⟨(d.val + 2) % 4, by omega⟩

variable {Tile Color : Type} (c : Tile → Side → Color)
abbrev Board (T : Type) := Site → T

def facing (a : Board Tile) (p : Site) (d : Side) :=
  c (a (neighbor p d)) (opposite d)
def Bad (a : Board Tile) (p : Site) (d : Side) :=
  c (a p) d ≠ facing c a p d
def Matched (a : Board Tile) :=
  ∀ p d, c (a p) d = facing c a p d

def Step (a b : Board Tile) : Prop :=
  ∃ p, a p ≠ b p ∧ (∀ q, q ≠ p → a q = b q) ∧
    (∀ d e, Bad c a p d → Bad c a p e → d = e)

inductive Play : Board Tile → Board Tile → Prop where
  | nil (a) : Play a a
  | snoc {a b z} : Play a b → Step c b z → Play a z

def Separated : Prop :=
  ∀ x y : Tile, x ≠ y → ∃ d e : Side,
    d ≠ e ∧ c x d ≠ c y d ∧ c x e ≠ c y e

theorem no_final_step (h : Separated c) {a b : Board Tile}
    (s : Step c a b) (m : Matched c b) : False := by
  obtain ⟨p, hdiff, rest, unique⟩ := s
  obtain ⟨d, e, hde, hd, he⟩ := h _ _ hdiff
  have mismatch (i : Side) (hi : c (a p) i ≠ c (b p) i) : Bad c a p i := by
    unfold Bad facing
    rw [rest (neighbor p i) (neighbor_ne p i)]
    exact fun eq => hi (eq.trans (m p i).symm)
  exact hde (unique _ _ (mismatch _ hd) (mismatch _ he))

theorem no_repair (h : Separated c) {a b : Board Tile}
    (bad : ¬ Matched c a) (play : Play c a b) : ¬ Matched c b := by
  cases play with
  | nil => exact bad
  | snoc _ s => exact fun m => no_final_step c h s m

-- Rows are the tuples 0000, 0110, 1100, 0011, 1201 in that order.
def five : Fin 5 → Side → Fin 3 := fun t d =>
  match t.val, d.val with
  | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 3, 2 | 3, 3 | 4, 0 | 4, 3 => 1
  | 4, 1 => 2
  | _, _ => 0

theorem five_separated : Separated five := by
  unfold Separated
  decide

def seed (p : Site) : Fin 5 :=
  if p = (0,0) then 1 else if p = (1,0) then 2 else
  if p = (0,1) then 3 else if p = (1,1) then 4 else 0

theorem seed_mismatch : Bad five seed (1,1) 1 := by
  unfold Bad facing
  decide

theorem seed_no_repair {b : Board (Fin 5)} (play : Play five seed b) :
    ¬ Matched five b :=
  no_repair five five_separated (fun m => seed_mismatch (m (1,1) 1)) play

#print axioms no_final_step
#print axioms seed_no_repair
end Repair
