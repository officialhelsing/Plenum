import Std

/-! Parity and Smith forms of the two pentagon gluing matrices.
    Standalone, Lean 4.24.0. The finite evaluations below are kernel proofs. -/
namespace PentagonSmith
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

abbrev Order := Vector Nat 5
abbrev Matrix := Vector (Vector Int 12) 12

def tabulate (f : Fin 12 → Fin 12 → Int) : Matrix :=
  Vector.ofFn fun i => Vector.ofFn (f i)

def mul (a b : Matrix) : Matrix :=
  tabulate fun i j => (List.finRange 12).foldl (fun s k => s + a[i][k] * b[k][j]) 0

def diagonal (v : Vector Int 12) : Matrix :=
  tabulate fun i j => if i = j then v[i] else 0

def identity : Matrix := tabulate fun i j => if i = j then 1 else 0

/-- Each colour word specifies the five internal edges in traversal order. -/
def digit (w k : Nat) : Nat := w / 3^k % 3
def previous (k : Nat) : Nat := (k+4) % 5
def proper (w : Nat) : Bool :=
  (List.range 5).all fun k => digit w (previous k) != digit w k

/-- Terminals use the missing colour; its base-three place is the vertex label. -/
def boundary (o : Order) (w : Nat) : Nat :=
  (List.finRange 5).foldl (fun s k =>
    s + (3 - (digit w (previous k.val) + digit w k.val)) * 3^o[k]) 0

def properWords : List Nat := (List.range 243).filter proper
def traces (o : Order) (pin : Bool) : List Nat :=
  ((properWords.filter fun w => !pin || (digit w 4 == 0 && digit w 0 == 1)).map (boundary o))

def orbitCount (a b : Order) : Nat :=
  ((traces a true).map fun x => (traces b false).count x).sum

def inversions (o : Order) : Nat :=
  ((List.finRange 5).map fun i =>
    ((List.finRange 5).filter fun j => i < j && o[j] < o[i]).length).sum

def orders : Vector Order 12 :=
  #v[#v[0, 1, 2, 3, 4],
     #v[0, 1, 2, 4, 3],
     #v[0, 1, 3, 2, 4],
     #v[0, 1, 3, 4, 2],
     #v[0, 1, 4, 2, 3],
     #v[0, 1, 4, 3, 2],
     #v[0, 2, 1, 3, 4],
     #v[0, 2, 1, 4, 3],
     #v[0, 2, 3, 1, 4],
     #v[0, 2, 4, 1, 3],
     #v[0, 3, 1, 2, 4],
     #v[0, 3, 2, 1, 4]]

def graphCounts : Matrix := tabulate fun i j => Int.ofNat (orbitCount orders[i] orders[j])
def support (m : Matrix) : Matrix := tabulate fun i j => if 0 < m[i][j] then 1 else 0

theorem canonical_catalogue : orders.toList.Nodup ∧
    (orders.toList.all fun o => o[0] == 0 && o[1] < o[4] &&
      ([0, 1, 2, 3, 4] : List Nat).all (fun v => o.toList.contains v)) = true := by decide +kernel

/-- Invertible integral row and column basis changes taking m to diagonal d. -/
def HasDiagonal (m : Matrix) (d : Vector Int 12) : Prop :=
  ∃ u v ui vi : Matrix,
    mul u ui = identity ∧ mul ui u = identity ∧
    mul v vi = identity ∧ mul vi v = identity ∧ mul (mul u m) v = diagonal d

def countTable : Matrix :=
  #v[#v[5, 3, 3, 2, 2, 3, 3, 2, 2, 0, 2, 3],
     #v[3, 5, 2, 3, 3, 2, 2, 3, 0, 2, 3, 2],
     #v[3, 2, 5, 3, 3, 2, 2, 0, 3, 2, 3, 2],
     #v[2, 3, 3, 5, 2, 3, 3, 2, 2, 3, 2, 0],
     #v[2, 3, 3, 2, 5, 3, 0, 2, 2, 3, 2, 3],
     #v[3, 2, 2, 3, 3, 5, 2, 3, 3, 2, 0, 2],
     #v[3, 2, 2, 3, 0, 2, 5, 3, 3, 2, 3, 2],
     #v[2, 3, 0, 2, 2, 3, 3, 5, 2, 3, 2, 3],
     #v[2, 0, 3, 2, 2, 3, 3, 2, 5, 3, 2, 3],
     #v[0, 2, 2, 3, 3, 2, 2, 3, 3, 5, 3, 2],
     #v[2, 3, 3, 2, 2, 0, 3, 2, 2, 3, 5, 3],
     #v[3, 2, 2, 0, 3, 2, 2, 3, 3, 2, 3, 5]]

def countLeft : Matrix :=
  #v[#v[-1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     #v[-3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     #v[9, -5, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     #v[7, -4, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
     #v[8, -4, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0],
     #v[10, -5, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0],
     #v[-1, 1, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0],
     #v[0, 0, 1, 0, -1, 0, -1, 1, 0, 0, 0, 0],
     #v[0, 1, 0, 0, -1, 0, -1, 0, 1, 0, 0, 0],
     #v[1, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 0],
     #v[1, -1, -1, 1, 0, 0, -1, 0, 0, 0, 1, 0],
     #v[0, 0, 0, 1, -1, 0, -1, 0, 0, 0, 0, 1]]

def countRight : Matrix :=
  #v[#v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
     #v[0, 1, 0, 0, 0, 5, 0, 0, 1, 1, -1, 0],
     #v[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
     #v[1, -2, -1, -1, 0, 0, 0, 0, 0, -1, 1, 1],
     #v[0, 0, 0, 1, -1, 0, 1, 0, 0, -1, 1, 0],
     #v[0, 0, 0, 0, 0, 1, -1, -1, -1, 1, -2, -1],
     #v[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
     #v[0, 0, 1, 0, 0, -5, 0, 1, 0, -1, 1, 0],
     #v[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
     #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
     #v[0, 0, 0, 0, 1, -4, -1, -1, -1, 0, -1, -1],
     #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

def countLeftInv : Matrix :=
  #v[#v[2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     #v[3, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     #v[3, -4, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     #v[5, -7, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
     #v[2, -1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0],
     #v[3, -4, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0],
     #v[3, -4, 0, -1, 1, -1, 0, 0, 0, 0, 0, 0],
     #v[2, -1, 1, 0, 0, -1, 0, 1, 0, 0, 0, 0],
     #v[2, -4, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0],
     #v[3, -4, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0],
     #v[2, -1, 0, 0, 1, -1, 0, 0, 0, 0, 1, 0],
     #v[0, 2, 1, 1, 0, -1, 0, 0, 0, 0, 0, 1]]

def countRightInv : Matrix :=
  #v[#v[-2, 2, -1, 1, 1, -1, -1, 1, -2, 2, 1, -1],
     #v[-9, 1, -5, 0, 0, -5, -5, 0, -6, 4, 0, -5],
     #v[9, 0, 4, 0, 0, 5, 5, 1, 5, -4, 0, 5],
     #v[8, 0, 5, 0, 1, 4, 4, 0, 5, -3, 1, 5],
     #v[9, 0, 5, 0, 0, 4, 5, 0, 5, -4, 1, 5],
     #v[2, 0, 1, 0, 0, 1, 1, 0, 1, -1, 0, 1],
     #v[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
     #v[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     #v[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
     #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
     #v[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

def countFactors : Vector Int 12 := #v[1, 1, 3, 3, 3, 15, 0, 0, 0, 0, 0, 0]

def decisionTable : Matrix :=
  #v[#v[1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1],
     #v[1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1],
     #v[1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1],
     #v[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0],
     #v[1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1],
     #v[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1],
     #v[1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1],
     #v[1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1],
     #v[1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
     #v[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
     #v[1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1],
     #v[1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1]]

def decisionLeft : Matrix :=
  #v[#v[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     #v[1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     #v[1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     #v[-1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
     #v[0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0],
     #v[0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0],
     #v[0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0],
     #v[0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0],
     #v[0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0],
     #v[1, 1, 1, -8, 1, 1, 1, 1, 1, 1, 0, 0],
     #v[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0],
     #v[1, 1, 1, -10, 1, 1, 1, 1, 1, 1, 1, 1]]

def decisionRight : Matrix :=
  #v[#v[1, -1, -1, -2, -1, -1, -1, -1, -1, -1, 0, 1],
     #v[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1],
     #v[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
     #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -10],
     #v[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1],
     #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
     #v[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1],
     #v[0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1],
     #v[0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
     #v[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
     #v[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
     #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

def decisionLeftInv : Matrix :=
  #v[#v[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     #v[1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     #v[1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     #v[1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
     #v[1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0],
     #v[1, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0],
     #v[1, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0],
     #v[1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0],
     #v[1, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0],
     #v[0, 1, 1, 3, 1, 1, 1, 1, 1, 1, 0, 0],
     #v[1, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0],
     #v[1, 0, 0, 1, 0, 0, 0, 0, 0, -1, 1, 1]]

def decisionRightInv : Matrix :=
  #v[#v[1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1],
     #v[0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0],
     #v[0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0],
     #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1],
     #v[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1],
     #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1],
     #v[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1],
     #v[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1],
     #v[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
     #v[0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 9],
     #v[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1],
     #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

def decisionFactors : Vector Int 12 := #v[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 11]


theorem direct_graph_enumeration : graphCounts = countTable := by decide +kernel

theorem graph_decisions : support graphCounts = decisionTable := by
  rw [direct_graph_enumeration]
  decide +kernel

theorem count_mod_three (i j : Fin 12) :
    graphCounts[i][j] % 3 =
      (if inversions orders[i] % 2 = inversions orders[j] % 2 then 2 else 0) := by
  rw [direct_graph_enumeration]
  exact (by decide +kernel : ∀ a b : Fin 12, countTable[a][b] % 3 =
    (if inversions orders[a] % 2 = inversions orders[b] % 2 then 2 else 0)) i j

theorem count_smith : HasDiagonal graphCounts countFactors := by
  rw [direct_graph_enumeration]
  exact ⟨countLeft, countRight, countLeftInv, countRightInv, by decide +kernel⟩

theorem decision_smith : HasDiagonal (support graphCounts) decisionFactors := by
  rw [graph_decisions]
  exact ⟨decisionLeft, decisionRight, decisionLeftInv, decisionRightInv, by decide +kernel⟩

abbrev Colour := Fin 3
abbrev Block := Fin 12 × Fin 12

private theorem threeColours : List.finRange 3 = ([0, 1, 2] : List (Fin 3)) := by decide

/-- Opening the closing edge leaves four internal edges. At vertices 0 and 4
    in traversal order the missing incidences receive the seam colours a,b. -/
def openEnds (w k : Nat) (a b : Colour) : Nat × Nat :=
  (if k = 0 then a.val else digit w (k-1), if k = 4 then b.val else digit w k)

def openTraces (o : Order) (a b : Colour) : List Nat :=
  let ws := (List.range 81).filter fun w =>
    (List.range 5).all fun k => let (l,r) := openEnds w k a b; l != r
  ws.map fun w => (List.finRange 5).foldl (fun s k =>
    let (l,r) := openEnds w k.val a b
    s + (3 - (l+r)) * 3^o[k]) 0

def transfer (p : Block) (a b : Colour) : Nat :=
  ((openTraces orders[p.1] a b).map fun x => (traces orders[p.2] false).count x).sum

def kVal (p : Block) : Nat := countTable[p.1][p.2].toNat

private theorem open_row_0 : ∀ j : Fin 12, ∀ a b : Colour,
    transfer (0, j) a b = (if a = b then 2 * kVal (0, j) else 0) := by decide +kernel

private theorem open_row_1 : ∀ j : Fin 12, ∀ a b : Colour,
    transfer (1, j) a b = (if a = b then 2 * kVal (1, j) else 0) := by decide +kernel

private theorem open_row_2 : ∀ j : Fin 12, ∀ a b : Colour,
    transfer (2, j) a b = (if a = b then 2 * kVal (2, j) else 0) := by decide +kernel

private theorem open_row_3 : ∀ j : Fin 12, ∀ a b : Colour,
    transfer (3, j) a b = (if a = b then 2 * kVal (3, j) else 0) := by decide +kernel

private theorem open_row_4 : ∀ j : Fin 12, ∀ a b : Colour,
    transfer (4, j) a b = (if a = b then 2 * kVal (4, j) else 0) := by decide +kernel

private theorem open_row_5 : ∀ j : Fin 12, ∀ a b : Colour,
    transfer (5, j) a b = (if a = b then 2 * kVal (5, j) else 0) := by decide +kernel

private theorem open_row_6 : ∀ j : Fin 12, ∀ a b : Colour,
    transfer (6, j) a b = (if a = b then 2 * kVal (6, j) else 0) := by decide +kernel

private theorem open_row_7 : ∀ j : Fin 12, ∀ a b : Colour,
    transfer (7, j) a b = (if a = b then 2 * kVal (7, j) else 0) := by decide +kernel

private theorem open_row_8 : ∀ j : Fin 12, ∀ a b : Colour,
    transfer (8, j) a b = (if a = b then 2 * kVal (8, j) else 0) := by decide +kernel

private theorem open_row_9 : ∀ j : Fin 12, ∀ a b : Colour,
    transfer (9, j) a b = (if a = b then 2 * kVal (9, j) else 0) := by decide +kernel

private theorem open_row_10 : ∀ j : Fin 12, ∀ a b : Colour,
    transfer (10, j) a b = (if a = b then 2 * kVal (10, j) else 0) := by decide +kernel

private theorem open_row_11 : ∀ j : Fin 12, ∀ a b : Colour,
    transfer (11, j) a b = (if a = b then 2 * kVal (11, j) else 0) := by decide +kernel

theorem transfer_formula (p : Block) (a b : Colour) :
    transfer p a b = if a = b then 2 * kVal p else 0 := by
  obtain ⟨⟨i, hi⟩, j⟩ := p
  have cover : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases cover with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact open_row_0 j a b
  · exact open_row_1 j a b
  · exact open_row_2 j a b
  · exact open_row_3 j a b
  · exact open_row_4 j a b
  · exact open_row_5 j a b
  · exact open_row_6 j a b
  · exact open_row_7 j a b
  · exact open_row_8 j a b
  · exact open_row_9 j a b
  · exact open_row_10 j a b
  · exact open_row_11 j a b

def walk : List Block → Colour → Colour → Nat
  | [], a, b => if a = b then 1 else 0
  | p::ps, a, b => ((List.finRange 3).map fun c => transfer p a c * walk ps c b).sum

def weight : List Block → Nat
  | [] => 1
  | p::ps => (2 * kVal p) * weight ps

theorem walk_diagonal (ps : List Block) (a b : Colour) :
    walk ps a b = if a = b then weight ps else 0 := by
  induction ps generalizing a b with
  | nil => rfl
  | cons p ps ih =>
    simp only [walk, transfer_formula, ih, weight]
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    have ea : a=0 ∨ a=1 ∨ a=2 := by omega
    have eb : b=0 ∨ b=1 ∨ b=2 := by omega
    rcases ea with rfl|rfl|rfl <;> rcases eb with rfl|rfl|rfl <;>
      simp +decide [threeColours]

def ringOrbits (p : Block) (ps : List Block) : Nat :=
  (((List.finRange 3).map fun a => walk (p::ps) a a).sum) / 6

theorem ring_count (p : Block) (ps : List Block) :
    ringOrbits p ps = kVal p * weight ps := by
  simp [ringOrbits, walk_diagonal, threeColours, weight, Nat.mul_assoc]
  omega

def agrees (p : Block) : Bool :=
  inversions orders[p.1] % 2 == inversions orders[p.2] % 2

theorem local_residue (p : Block) : kVal p % 3 = if agrees p then 2 else 0 := by
  exact (by decide +kernel : ∀ i j : Fin 12, kVal (i,j) % 3 =
    if agrees (i,j) then 2 else 0) p.1 p.2

theorem weight_residue (ps : List Block) : weight ps % 3 = if ps.all agrees then 1 else 0 := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    simp only [weight, List.all_cons]
    rw [Nat.mul_mod (2 * kVal p), Nat.mul_mod 2, local_residue, ih]
    exact (fun (x y : Bool) => (by cases x <;> cases y <;> decide :
      (((2 % 3) * (if x then 2 else 0)) % 3 * (if y then 1 else 0)) % 3 =
        (if x && y then 1 else 0))) (agrees p) (ps.all agrees)

theorem ring_mod_three (p : Block) (ps : List Block) :
    ringOrbits p ps % 3 = if (p::ps).all agrees then 2 else 0 := by
  rw [ring_count, Nat.mul_mod, local_residue, weight_residue, List.all_cons]
  exact (fun (x y : Bool) => (by cases x <;> cases y <;> decide :
    ((if x then 2 else 0) * (if y then 1 else 0)) % 3 = (if x && y then 2 else 0)))
    (agrees p) (ps.all agrees)

#print axioms transfer_formula
#print axioms ring_count
#print axioms ring_mod_three
#print axioms direct_graph_enumeration
#print axioms count_mod_three
#print axioms count_smith
#print axioms decision_smith
end PentagonSmith
