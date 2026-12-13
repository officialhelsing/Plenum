import PhaseCost
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

namespace SparseAudit.Phase
open Finset Function
open scoped Classical
noncomputable section

abbrev Dial (N : ℕ) := Fin N × Bool
abbrev Board (J : Type) (N : ℕ) := J → Dial N

variable {J : Type} [DecidableEq J] {N : ℕ} [NeZero N]

def frame (N : ℕ) [NeZero N] (k : ℕ) (s : Bool) : Dial N :=
  if h : k < N then (⟨k,h⟩,s) else (0,!s)

def signal (R : Finset (Fin N)) (p : Dial N) (x : Fin N) :=
  if x ∈ R then p.2 ^^ decide (x.val < p.1.val) else false

theorem mark (R : Finset (Fin N)) (x : Fin N) (s : Bool) (k : ℕ) (hk : k ≤ N) :
    signal R (frame N k s) x = if x ∈ R then s ^^ decide (x.val < k) else false := by
  by_cases h : k < N
  · simp [signal,frame,h]
  · have g : x.val < k := by omega
    simp [signal,frame,h,g]

def advance (R : Finset (Fin N)) (i : Fin N) (x : Word N) :=
  if i ∈ R then toggle i x else x

def Moves (rows : J → Finset (Fin N)) (z : Board J N → Word N) (j : J) :=
  ∀ (h : Board J N) (s : Bool) (i : Fin N),
    z (update h j (frame N (i.val+1) s)) =
      advance (rows j) i (z (update h j (frame N i.val s)))

theorem freeze {rows : J → Finset (Fin N)} {z : Board J N → Word N}
    {j k : J} (good : Moves rows z k) (ne : k ≠ j) (p : Dial N) :
    Moves rows (fun h => z (update h j p)) k := by
  intro h s i
  simpa only [Function.update_comm ne] using good (update h j p) s i

variable [Fintype J]
def view (rows : J → Finset (Fin N)) (h : Board J N) (x : Fin N) : Bool :=
  decide ((∑ j, (signal (rows j) (h j) x).toNat) % 2 = 1)

theorem view_moves (rows : J → Finset (Fin N)) (j : J) : Moves rows (view rows) j := by
  intro h s i
  funext x
  let rest := ∑ k ∈ univ.erase j, (signal (rows k) (h k) x).toNat
  have eq (u : ℕ) (hu : u ≤ N) :
      view rows (update h j (frame N u s)) x =
       decide ((rest + (if x ∈ rows j then s ^^ decide (x.val < u) else false).toNat)%2=1) := by
    have r : (∑ k ∈ univ.erase j, (signal (rows k) (update h j (frame N u s) k) x).toNat) = rest := by
      apply sum_congr rfl
      intro k hk
      rw [update_of_ne (mem_erase.mp hk).1]
    unfold view
    rw [← sum_erase_add _ _ (mem_univ j),r,update_self,mark _ _ _ _ hu]
  by_cases same : x=i
  · subst x
    by_cases mem : i ∈ rows j
    · simp only [advance, if_pos mem,toggle,if_true,eq (i.val+1) (by omega),eq i.val (by omega)]
      rcases (show rest%2=0 ∨ rest%2=1 by omega) with h0|h1
      · have he : (rest+1)%2=1 := by omega
        cases s <;> simp [h0,he]
      · have he : (rest+1)%2=0 := by omega
        cases s <;> simp [h1,he]
    · simp only [advance, if_neg mem,eq (i.val+1) (by omega),eq i.val (by omega)]
  · have lt : x.val < i.val+1 ↔ x.val < i.val := by omega
    have e (y : Word N) : advance (rows j) i y x = y x := by
      unfold advance
      split <;> simp [toggle,same]
    rw [e,eq (i.val+1) (by omega),eq i.val (by omega)]
    simp only [lt]

def swapAt (j : J) : Equiv.Perm (Dial N × Board J N) where
  toFun a := (a.2 j,update a.2 j a.1)
  invFun a := (a.2 j,update a.2 j a.1)
  left_inv a := by simp
  right_inv a := by simp

def layer (j : J) (a : Board J N → ℚ) (k : ℕ) : ℚ :=
  ∑ s : Bool, ∑ h, a (update h j (frame N k s))

theorem close (j : J) (a : Board J N → ℚ) : layer j a N = layer j a 0 := by
  have nz := NeZero.pos N
  simp [layer,frame,nz,add_comm]

theorem layer_sum (j : J) (a : Board J N → ℚ) :
    ∑ k : Fin N, layer j a k.val = (2*N:ℚ) * ∑ h, a h := by
  have eq := Equiv.sum_comp (swapAt (N:=N) j) (fun x => a x.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  change (∑ k : Fin N, ∑ s : Bool, ∑ h, a (update h j (k,s))) =
    ∑ _ : Dial N, ∑ h, a h at eq
  simp only [layer,frame,Fin.isLt,dif_pos]
  rw [eq]
  simp [Dial,Fintype.card_prod,mul_comm]

theorem layer_nonneg (j : J) {a : Board J N → ℚ} (ha : ∀ h, 0 ≤ a h) (k : ℕ) :
    0 ≤ layer j a k := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => ha _))

theorem layer_cap (j : J) {a : Board J N → ℚ} (ha : ∀ h, 0 ≤ a h) (k : ℕ) (hk : k ≤ N) :
    layer j a k ≤ (2*N:ℚ) * ∑ h, a h := by
  have le (i : Fin N) : layer j a i.val ≤ (2*N:ℚ) * ∑ h, a h := by
    rw [← layer_sum j a]
    exact single_le_sum (f:=fun x : Fin N => layer j a x.val)
      (fun _ _ => layer_nonneg j ha _) (mem_univ i)
  by_cases h : k<N
  · exact le ⟨k,h⟩
  · rw [show k=N by omega, close]
    exact le 0

#print axioms view_moves
#print axioms layer_sum
end
end SparseAudit.Phase

