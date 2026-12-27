import GateBounds
import Routing
import SliceNet

namespace CutBounds
open Finset
set_option autoImplicit false
noncomputable section

def easyTables (full : Bool) (n s : ℕ) : Finset (Wire (Addr n)) := by
  classical
  exact univ.filter (realizable full n s)

variable {full : Bool} {n t s r k b : ℕ} {a H T : ℝ}
variable {V E : Type} [DecidableEq E] (G : Program (Addr n) V E)

theorem hardScores (look : lookupBudget full n t a H)
    (ht : 0 < t) (size : t ≤ 2^n) (lo : 0 ≤ T) (hi : T ≤ t) (ha : 0 < a)
    (room : t - saved t T + 2*H + (routePrice n+6:ℝ)*a ≤ s*a)
    (x : Word (Fin t)) (hard : ¬ realizable full n s (whole n t x)) :
    Flat t (2*T+1) x :=
  flatOfHard look (fun _ h => realRouter full size (mem_range.mp h))
    ht size lo hi ha room x hard

omit [DecidableEq E] in
theorem sliceDensity (size : t ≤ 2^n)
    (complete : ∀ y, ¬ realizable full n s y → Accepts G y) :
    ∃ S : Finset (Word (Fin t)), (∀ x ∈ S, Accepts (onSlice size G) x) ∧
      2^t ≤ (easyTables full n s).card + S.card := by
  classical
  let A : Finset (Word (Fin t)) := univ.filter (fun x => realizable full n s (whole n t x))
  refine ⟨univ \ A,?_,?_⟩
  · intro x hx
    apply (sameRun size G x).mpr
    exact complete _ (fun c => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,c⟩))
  · have inc : A.image (whole n t) ⊆ easyTables full n s := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    have h := card_le_card inc
    rw [card_image_of_injective _ (sliceInjective size)] at h
    have num : (univ : Finset (Word (Fin t))).card = 2^t := by
      simp [Word]
    rw [card_sdiff_of_subset (subset_univ A),num]
    omega

/-- Finite edge inequality for the full complement language. The lookup
synthesis inequality is a hypothesis. The routing cost is proved here. -/
theorem tableBound (look : lookupBudget full n t a H)
    (ht : 0 < t) (size : t ≤ 2^n) (lo : 0 ≤ T) (hi : T ≤ t) (ha : 0 < a)
    (room : t - saved t T + 2*H + (routePrice n+6:ℝ)*a ≤ s*a)
    (budget : Restricted G r)
    (correct : ∀ y, Accepts G y ↔ ¬ realizable full n s y)
    (rate : 16 * t * (2*T+1) ≤ (k:ℝ)^2)
    (amount : 2 * choices t k ≤ 2^b) :
    2^t ≤ (easyTables full n s).card + G.edges.card * (price t r (2*b+1))^2 *
      2^(2*(2*b+1)+2*(r+(2*b+1))+1) := by
  obtain ⟨S,all,density⟩ := sliceDensity G size (fun y => (correct y).mpr)
  have quiet : ∀ x, Accepts (onSlice size G) x → Flat t (2*T+1) x := by
    intro x h
    exact hardScores look ht size lo hi ha room x
      ((correct _).mp ((sameRun size G x).mp h))
  have h := readerBound (onSlice size G) S r k b (2*T+1)
    (sliceBudget size G budget) all quiet rate amount
  exact density.trans (Nat.add_le_add_left h _)

#print axioms hardScores
#print axioms sliceDensity
#print axioms tableBound
end
end CutBounds

