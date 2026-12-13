import ColumnCount
import Visible

/- Construct the tag matrix and derive a small family on actual binary tables.
   The input consists only of the cheaper regional label edits. -/
namespace SparseAudit.TagCode
open Visible Columns
open scoped Classical
noncomputable section

def asField (b : Bool) : F := if b then 1 else 0
def asBit (a : F) : Bool := decide (a ≠ 0)
theorem round1 : ∀ b : Bool, asBit (asField b)=b := by decide
theorem round2 : ∀ a : ZMod 2, asField (asBit a)=a := by decide
theorem weight_bit : ∀ a : ZMod 2, (if false = asBit a then (0:ℕ) else 1) =
    if a = 0 then (0:ℕ) else 1 := by decide
theorem add_field : ∀ a b : Bool, asField (a ^^ b)=asField a+asField b := by decide
theorem add_bit : ∀ a b : ZMod 2, asBit (a+b)=(asBit a ^^ asBit b) := by decide

variable {K T : Type} [Fintype T] [Fintype K]

def syndrome (w : T → V K) (z : Bits T) : Bits K :=
  fun i => asBit ((∑ j, asField (z j) • w j) i)

omit [Fintype K] in
theorem linear (w : T → V K) (x y : Bits T) :
    syndrome w (plus x y) = plus (syndrome w x) (syndrome w y) := by
  funext j
  simp only [syndrome,plus,add_field,add_smul,Finset.sum_add_distrib,Pi.add_apply]
  exact add_bit _ _

theorem exists_code (T K L : Type) [Fintype T] [Fintype K] [Fintype L]
    {Q : ℕ} (pos : 0<Q) (size : Fintype.card T = 8*Q) (small : Fintype.card K ≤ Q)
    (labels : Fintype.card L ≤ 2^Fintype.card K) : Nonempty (Code T K L Q) := by
  obtain ⟨w,res⟩ := resilient T K pos size small
  obtain ⟨name⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card L ≤ Fintype.card (Bits K) by simpa [Bits] using labels)
  refine ⟨⟨syndrome w,linear w,name,name.injective,?_⟩⟩
  intro B hB d
  obtain ⟨a,eq,wtA,hz⟩ := short w B (res B hB) (fun i => asField (d i))
  refine ⟨fun i => asBit (a i),?_,?_,?_⟩
  · funext i
    simp only [syndrome,round2,eq,round1]
  · simpa only [wt,ExactRepair.distance,weight_bit] using wtA
  · intro i hi
    change asBit (a i) = false
    rw [hz i hi]
    decide

/-- A single label space in each region. The conclusion has no tag-code
    hypothesis. It concerns permutations on the visible support itself. -/
theorem tagged {I R L : Type} [Fintype I] [Fintype R] [Fintype L] [Nonempty L]
    {Q c k : ℕ} (a : R → L → Bits I) (routed : Routed a Q c)
    (labels : Fintype.card L ≤ 2^k) (room : c + k ≤ Q) (roomTag : 1+k ≤ Q) :
    Family (Address I R (Fin (8*Q))) Q (8*Q*Fintype.card R) := by
  obtain ⟨D⟩ := exists_code (Fin (8*Q)) (Fin k) L (Q:=Q) (by omega)
    (by simp) (by simp; omega) (by simpa using labels)
  simpa using Visible.lift D a routed (by simpa using room) (by simpa using roomTag)

#print axioms exists_code
#print axioms tagged
end
end SparseAudit.TagCode

