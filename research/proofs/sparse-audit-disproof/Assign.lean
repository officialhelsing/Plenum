import DictionaryTail
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace SparseAudit.Assign
open Finset Dictionary
open scoped Classical
noncomputable section

variable {Ω K D I : Type} [Fintype Ω] [Fintype K] [Fintype D]

/-- No independence axiom. Replace each designated coordinate by a freely
    chosen color. Recovery requires only the other coordinates. -/
theorem overwrite [DecidableEq K] (W : Finset (K → D)) (F : Finset I) (key : I → K)
    (unique : ∀ w ∈ W, ∀ i ∈ F, ∀ j ∈ F, key i = key j → i=j)
    (recover : ∀ w ∈ W, ∀ v ∈ W, (∀ k, (∀ i ∈ F, key i ≠ k) → w k = v k) → w=v) :
    W.card * (Fintype.card D)^F.card ≤ Fintype.card (K → D) := by
  let patch (a : ↥W × (↥F → D)) (k : K) :=
    if h : ∃ i : ↥F, key i.val = k then a.2 h.choose else a.1.val k
  have fresh (a : ↥W × (↥F → D)) (i : ↥F) : patch a (key i.val) = a.2 i := by
    have h : ∃ j : ↥F, key j.val = key i.val := ⟨i,rfl⟩
    have eq : h.choose = i := Subtype.ext
      (unique a.1.val a.1.property _ h.choose.property _ i.property h.choose_spec)
    unfold patch
    rw [dif_pos h,eq]
  have inj : Function.Injective patch := by
    intro a b eq
    apply Prod.ext
    · apply Subtype.ext
      apply recover _ a.1.property _ b.1.property
      intro k away
      have no : ¬∃ i : ↥F, key i.val = k := fun ⟨i,e⟩ => away _ i.property e
      simpa only [patch,dif_neg no] using congrFun eq k
    · funext i
      rw [← fresh a i,← fresh b i,eq]
  simpa [Fintype.card_prod,Fintype.card_fun] using Fintype.card_le_of_injective patch inj

def Small (W : Finset Ω) (k : ℕ) := W.card * k ≤ Fintype.card Ω

theorem weaker {W : Finset Ω} {k l : ℕ} (le : k ≤ l) (h : Small W l) :
    Small W k := (Nat.mul_le_mul_left W.card le).trans h

theorem union_bound (U : Finset I) (event : I → Finset Ω) (k : ℕ)
    (each : ∀ i ∈ U, Small (event i) (k * U.card)) :
    Small (U.biUnion event) k := by
  by_cases z : U = ∅
  · simp [z,Small]
  have p := card_pos.mpr (nonempty_iff_ne_empty.mpr z)
  apply Nat.le_of_mul_le_mul_right _ p
  rw [mul_assoc]
  apply le_trans (Nat.mul_le_mul_right _ (card_biUnion_le))
  rw [sum_mul]
  calc
    _ ≤ ∑ _i ∈ U, Fintype.card Ω := sum_le_sum each
    _ = _ := by simp [mul_comm]

variable [DecidableEq I]
def tail (hits : Ω → Finset I) (T : ℕ) : Finset Ω :=
  univ.filter fun w => T ≤ (hits w).card

theorem bound (U : Finset I) (hits : Ω → Finset I) (T h d f k : ℕ)
    (allowed : ∀ w, hits w ⊆ U) (many : h ≤ T) (nonzero : 0 < U.card)
    (cost : f*U.card ≤ h*d) (pay : k ≤ f^(T-h))
    (joint : ∀ W : Finset Ω, ∀ F ⊆ U, (cover W hits F).card * d^F.card ≤ Fintype.card Ω) :
    Small (tail hits T) k := by
  let W := tail hits T
  have bad (w) (hw : w ∈ W) : h+(T-h) ≤ (hits w).card := by
    rw [Nat.add_sub_of_le many]
    exact (mem_filter.mp hw).2
  have up := extension_bound W U hits (Fintype.card Ω) d h (T-h)
    (fun w _ => allowed w) bad (fun F sub sz => by rw [← sz]; exact joint W F sub)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos nonzero (T-h))
  rw [mul_assoc]
  have lower : k * U.card^(T-h) ≤ (h*d)^(T-h) := by
    apply le_trans (Nat.mul_le_mul_right _ pay)
    rw [← mul_pow]
    exact Nat.pow_le_pow_left cost _
  exact (Nat.mul_le_mul_left _ lower).trans up

#print axioms overwrite
#print axioms union_bound
#print axioms bound
end
end SparseAudit.Assign

