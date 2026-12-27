import Shared
import TableBound

namespace CutBounds
open Finset
set_option autoImplicit false
noncomputable section

/-- A statement about sets of columns and information only. No wires or
circuit costs occur in these hypotheses. P counts the ones in distinct
stored patterns. A row with repeated identical references uses a set. -/
def packing (t d R P : ℕ) (a extra : ℝ) :=
  ∀ (m : ℕ), m ≤ t → ∀ (f : ℕ → Bool) (p : ℝ), 1/4 ≤ p → p ≤ 3/4 →
    ∃ (D : Dictionary) (L : ℕ → Dictionary),
      (∀ C ∈ D, C ⊆ range (2^d)) ∧ (∀ j ∈ range R, L j ⊆ D) ∧
      (∀ i : ℕ, zeroPad m f i = true ↔
        i / 2^d < R ∧ ∃ C ∈ L (i / 2^d), i % 2^d ∈ C) ∧
      (∑ C ∈ D, C.card) ≤ P ∧
      ((∑ j ∈ range R, (L j).card : ℕ) : ℝ)*a ≤ lengthBits m f p + R*a + extra

def overhead (n d R P : ℕ) (a extra : ℝ) :=
  ((2*n + 2*2^d + 5*R + P : ℕ) : ℝ)*a + extra

variable {t n d R P : ℕ} {a extra : ℝ}

theorem lookupFromPacking (full : Bool) (hd : d ≤ n) (ha : 0 < a)
    (pack : packing t d R P a extra) :
    lookupBudget full n t a (overhead n d R P a extra) := by
  intro m hm f p lo hi
  obtain ⟨D,L,cols,uses,dec,dict,refs⟩ := pack m hm f p lo hi
  obtain ⟨k,U,h,out,price⟩ := sharedDictionary full n d R hd D L cols uses
  have eq : outputAt n m f = assembled n d R L := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [assembledSpec]
    exact dec i.val
  refine ⟨k,U,h,eq.symm ▸ out,?_⟩
  have b : k+R ≤ (2*n+2*2^d+5*R+P) + ∑ j ∈ range R, (L j).card := by omega
  have br : (k:ℝ)+R ≤ ((2*n+2*2^d+5*R+P : ℕ) : ℝ) +
      ((∑ j ∈ range R, (L j).card : ℕ) : ℝ) := by exact_mod_cast b
  unfold overhead
  linarith [mul_le_mul_of_nonneg_right br ha.le]

theorem packedBound {s r k b : ℕ} {T : ℝ} {V E : Type} [DecidableEq E]
    (G : Program (Addr n) V E) (full : Bool) (hd : d ≤ n) (pack : packing t d R P a extra)
    (ht : 0 < t) (size : t ≤ 2^n) (lo : 0 ≤ T) (hi : T ≤ t) (ha : 0 < a)
    (room : t - saved t T + 2*overhead n d R P a extra + (routePrice n+6:ℝ)*a ≤ s*a)
    (budget : Restricted G r)
    (correct : ∀ y, Accepts G y ↔ ¬ realizable full n s y)
    (rate : 16 * t * (2*T+1) ≤ (k:ℝ)^2)
    (amount : 2 * choices t k ≤ 2^b) :
    2^t ≤ (easyTables full n s).card + G.edges.card * (price t r (2*b+1))^2 *
      2^(2*(2*b+1)+2*(r+(2*b+1))+1) :=
  tableBound G (lookupFromPacking full hd ha pack) ht size lo hi ha room budget correct rate amount

#print axioms lookupFromPacking
#print axioms packedBound
end
end CutBounds

