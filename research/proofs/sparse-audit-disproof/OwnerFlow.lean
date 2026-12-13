import OwnerGeometry

/- A concrete two-stage subprobability kernel. Normalize downwards only.
   Incoming estimates have no hypotheses on the two transition matrices.
   To obtain row sums one must still prove the two lower mass inequalities. -/
namespace SparseAudit.Marked
noncomputable section
open scoped Classical

variable {I : Type} (X : Finset I) (accept : I → I → Prop) (w : I → I → ℚ)
def retained (x y : I) : ℚ := if accept x y then w x y else 0

def available (x : I) : ℚ := ∑ y ∈ X, retained accept w x y

def trim (x y : I) : ℚ :=
  retained accept w x y / max 1 (available X accept w x)

theorem trim_bounds (x y : I) (nn : 0 ≤ w x y) :
    0 ≤ trim X accept w x y ∧ trim X accept w x y ≤ w x y := by
  let r := max 1 (available X accept w x)
  have hr : 1 ≤ r := le_max_left _ _
  have hp : 0 < r := by linarith
  unfold trim retained
  split
  · exact ⟨div_nonneg nn hp.le, (div_le_iff₀ hp).mpr
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr nn)⟩
  · rw [zero_div]
    exact ⟨le_rfl,nn⟩

theorem trim_support (x y : I) (pos : 0 < trim X accept w x y) : accept x y := by
  by_contra bad
  simp [trim,retained,bad] at pos

theorem trim_full (x : I) (room : 1 ≤ available X accept w x) :
    ∑ y ∈ X, trim X accept w x y = 1 := by
  have hp : 0 < available X accept w x := by linarith
  simp only [trim,max_eq_right room, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hp.ne'

variable {J A : Type} [DecidableEq J] [DecidableEq A] [Fintype A]
  (D : J → Finset A) (m n L b : ℕ) (S : Finset (State J A))
  (allJ : Finset J) (near : A → Finset J) (P : Finset A) (i : A)

def readBit (x : State J A) (v : A) : Bool :=
  decide (((∑ e ∈ x, if v ∈ D e.1 then 1 else 0 : ℕ) % 2) = 1)

def dist (x y : State J A) : ℕ :=
  ∑ v, if readBit D x v = readBit D y v then (0:ℕ) else 1

def conserve (x y : State J A) : Prop :=
  y.card < L ∧ (∀ v ∈ P, readBit D x v = readBit D y v) ∧ dist D x y ≤ 4*2^m

def request (r : ℕ) (x y : State J A) : Prop :=
  readBit D x i ≠ readBit D y i ∧
  (∀ v ∈ P, v ≠ i → readBit D x v = readBit D y v) ∧ dist D x y ≤ r

def release : State J A → State J A → ℚ :=
  trim S (conserve D m L P) (dropLimit D b (1/(L:ℚ)) allJ near P)

def selectMask : State J A → State J A → ℚ :=
  trim S (request D P i (2*2^m)) (fun y z => arrivals D m z i y)

def transition (x z : State J A) : ℚ :=
  ∑ y ∈ S, release D m L b S allJ near P x y * selectMask D m S P i y z

theorem spike_nonneg {B : Type} [DecidableEq B] (s x : B) (p : ℚ) (hp : 0 ≤ p) :
    0 ≤ spike s p x := by
  unfold spike
  split <;> simp [hp]

theorem limit_nn (x y : State J A) :
    0 ≤ dropLimit D b (1/(L:ℚ)) allJ near P x y := by
  have solo (e : Row J A) : 0 ≤ oneBack D y b (1/(L:ℚ)) e x := by
    unfold oneBack
    split
    · exact spike_nonneg _ _ _ (mul_nonneg (by decide) (div_nonneg zero_le_one (Nat.cast_nonneg _)))
    · exact le_rfl
  have duo (v : A) (j k : J) : 0 ≤ twoBack D y b (1/(L:ℚ)) v j k x := by
    simp only [twoBack]
    split
    · exact spike_nonneg _ _ _ (div_nonneg
        (mul_nonneg (by decide) (div_nonneg zero_le_one (Nat.cast_nonneg _)))
        (add_nonneg (Nat.cast_nonneg _) (by decide)))
    · exact le_rfl
  exact add_nonneg (add_nonneg (spike_nonneg y x 1 zero_le_one)
    (add_nonneg (Finset.sum_nonneg fun _ _ => solo _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => solo _)))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => duo _ _ _)

omit [Fintype A] in
theorem arrivals_nn (y z : State J A) : 0 ≤ arrivals D m z i y := by
  have hs := scale_pos m
  apply Finset.sum_nonneg
  intro e _
  unfold arrival
  split
  · exact spike_nonneg _ _ _ (div_nonneg (by decide) hs.le)
  · exact le_rfl

theorem release_bounds (x y : State J A) :
    0 ≤ release D m L b S allJ near P x y ∧
    release D m L b S allJ near P x y ≤ dropLimit D b (1/(L:ℚ)) allJ near P x y :=
  trim_bounds S _ _ x y (limit_nn D L b allJ near P x y)

theorem select_bounds (y z : State J A) :
    0 ≤ selectMask D m S P i y z ∧ selectMask D m S P i y z ≤ arrivals D m z i y :=
  trim_bounds S _ _ y z (arrivals_nn D m i y z)

theorem transition_nn (x z : State J A) :
    0 ≤ transition D m L b S allJ near P i x z :=
  Finset.sum_nonneg fun y _ =>
    mul_nonneg (release_bounds D m L b S allJ near P x y).1 (select_bounds D m S P i y z).1

/-- The weighted incoming bound for explicit rates with all Hamming and
    panel tests in place. No probability normalization hypothesis. -/
theorem transition_incoming (hn : 0 < n) (hl : 0 < L)
    (geo : Sparse D m n L) (idx : IndexBounds allJ near m)
    (short : (L:ℚ) ≤ scale m) (small : P.card ≤ L)
    (room : Fintype.card A + 2*2^m*L*2^(4*n) + L*2^m ≤ 2*2^m*2^m)
    (states : ∀ y ∈ S, Legal D m L y)
    (z : State J A) (hz : z ∈ S) :
    ∑ x ∈ S, weight D m x * transition D m L b S allJ near P i x z ≤
      loss m b (1/(L:ℚ)) * (4*((m:ℚ)+1)) * weight D m z := by
  have pos : (0:ℚ) < L := by exact_mod_cast hl
  exact incoming D m S b (1/(L:ℚ)) allJ near P (L:ℚ) i (div_nonneg zero_le_one pos.le) idx short
    (by exact_mod_cast small) (one_div_mul_cancel pos.ne')
    (fun y hy => local_of_sparse D m n L y hn geo (states y hy) room)
    (release D m L b S allJ near P) (selectMask D m S P i)
    (fun x _ y _ => (release_bounds D m L b S allJ near P x y).2)
    (fun y _ v _ => select_bounds D m S P i y v) z hz

theorem transition_legal (hi : i ∈ P) (x z : State J A)
    (pos : 0 < transition D m L b S allJ near P i x z) :
    request D P i (6*2^m) x z := by
  have found : ∃ y ∈ S, 0 < release D m L b S allJ near P x y * selectMask D m S P i y z := by
    by_contra! bad
    exact (not_le_of_gt pos) (Finset.sum_nonpos bad)
  obtain ⟨y,_,hprod⟩ := found
  have f : 0 < release D m L b S allJ near P x y := pos_of_mul_pos_left hprod
    (select_bounds D m S P i y z).1
  have g : 0 < selectMask D m S P i y z := pos_of_mul_pos_right hprod f.le
  obtain ⟨_,fixed,small⟩ := trim_support S (conserve D m L P) _ x y f
  obtain ⟨flips,protect,small'⟩ := trim_support S (request D P i (2*2^m)) _ y z g
  have tri : dist D x z ≤ dist D x y + dist D y z := by
    unfold dist
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v _
    split_ifs <;> first | omega | grind
  refine ⟨?_,fun v hv ne => (fixed v hv).trans (protect v hv ne),by omega⟩
  rw [fixed i hi]
  exact flips

theorem transition_full (x : State J A)
    (drop : 1 ≤ available S (conserve D m L P)
      (dropLimit D b (1/(L:ℚ)) allJ near P) x)
    (pick : ∀ y ∈ S, y.card < L →
      1 ≤ available S (request D P i (2*2^m)) (fun u v => arrivals D m v i u) y) :
    ∑ z ∈ S, transition D m L b S allJ near P i x z = 1 := by
  unfold transition
  rw [Finset.sum_comm]
  have r : ∑ y ∈ S, release D m L b S allJ near P x y = 1 :=
    trim_full S _ _ x drop
  refine Eq.trans (Finset.sum_congr rfl ?_) r
  intro y hy
  rw [← Finset.mul_sum]
  by_cases f : 0 < release D m L b S allJ near P x y
  · have valid := trim_support S (conserve D m L P) _ x y f
    have eq : ∑ z ∈ S, selectMask D m S P i y z = 1 :=
      trim_full S _ _ y (pick y hy valid.1)
    rw [eq,mul_one]
  · have zero := le_antisymm (le_of_not_gt f) (release_bounds D m L b S allJ near P x y).1
    rw [zero,zero_mul]

#print axioms transition_incoming
#print axioms transition_legal
#print axioms transition_full
end
end SparseAudit.Marked
