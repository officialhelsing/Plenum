import Std

namespace Plenum.ProfileCounts

-- Count the two assignments of one new Boolean variable with a given selector.
def sumBool (f : Bool → Nat) : Nat := f false + f true
def imp (a b : Bool) : Bool := !a || b

inductive Program | base | double (p : Program) | increment (p : Program)

-- For double, q is the prior selector and z is a new leaf.
-- For increment, q is the new selector and z is the old selector.
def ways : Program → Bool → Nat
  | .base, _ => 1
  | .double p, q => sumBool (fun z => if imp q z then ways p q else 0)
  | .increment p, q => sumBool (fun z => if imp q z then ways p z else 0)

def realizes (p : Program) (n : Nat) : Prop := ways p false = n ∧ ways p true = 1

theorem double_count {p n} (h : realizes p n) : realizes (.double p) (2*n) := by
  rcases h with ⟨hf, ht⟩
  simp [realizes, ways, sumBool, imp, hf, ht, Nat.two_mul]

theorem increment_count {p n} (h : realizes p n) : realizes (.increment p) (n+1) := by
  rcases h with ⟨hf, ht⟩
  simp [realizes, ways, sumBool, imp, hf, ht]

theorem every_positive_count (n : Nat) : 0 < n → ∃ p, realizes p n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst n
      exact ⟨.base, rfl, rfl⟩
    · have hlt : n / 2 < n := by omega
      have hpos : 0 < n / 2 := by omega
      obtain ⟨p, hp⟩ := ih (n / 2) hlt hpos
      by_cases even : n % 2 = 0
      · have he : 2 * (n / 2) = n := by omega
        exact ⟨.double p, he ▸ double_count hp⟩
      · have ho : 2 * (n / 2) + 1 = n := by omega
        exact ⟨.increment (.double p), ho ▸ increment_count (double_count hp)⟩

-- Four vertices have allowed colors (0,1), (0,1), (1,2), (1,2).
-- Their color choices are encoded as literal colors, so this checks the graph edges.
def cell (l lc r rc : Fin 3) : Bool :=
  l != 2 && lc != 2 && r != 0 && rc != 0 &&
  l != lc && r != rc && l != rc && lc != r

theorem cell_exact : ∀ l lc r rc : Fin 3, cell l lc r rc = true ↔
    (l = 0 ∧ lc = 1 ∧ r = 2 ∧ rc = 1) ∨
    (l = 1 ∧ lc = 0 ∧ r = 1 ∧ rc = 2) := by decide

def cycleEdges (vertices : List Nat) : List (Nat × Nat) :=
  vertices.zip (vertices.drop 1 ++ vertices.take 1)

def legal (edges : List (Nat × Nat)) (word : Nat) : Bool :=
  edges.all fun (u,v) => (word / 3^u) % 3 != (word / 3^v) % 3

def countJoin (order : List Nat) : Nat :=
  let edges := cycleEdges (List.range 7) ++ cycleEdges order
  ((List.range (3^7)).filter (legal edges)).length

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem seven_vertex_collision :
    countJoin [0,2,4,1,6,3,5] = 0 ∧ countJoin [0,2,5,1,3,6,4] = 12 := by decide

#print axioms every_positive_count
#print axioms cell_exact
#print axioms seven_vertex_collision

end Plenum.ProfileCounts
