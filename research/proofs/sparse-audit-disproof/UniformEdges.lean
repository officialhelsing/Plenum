import CopyMass

namespace SparseAudit.Marked
open Finset SparseAudit.OwnedMasks
open scoped Classical
noncomputable section

section lift
variable {X : Type} (S : Finset X) (c : X → ℕ)
abbrev Labels := Σ x : ↥S, Fin (c x.val)

theorem sum_labels (f : X → ℚ) :
    (∑ a : Labels S c, f a.1.val) = ∑ x ∈ S, (c x : ℚ) * f x := by
  rw [Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simpa only [Finset.attach_eq_univ] using Finset.sum_attach S (fun x => (c x : ℚ) * f x)

def spread (T : X → X → ℚ) (a b : Labels S c) : ℚ :=
  T a.1.val b.1.val / c b.1.val

theorem spread_rows (T : X → X → ℚ) (pos : ∀ x ∈ S, 0 < c x)
    (rows : ∀ x ∈ S, ∑ y ∈ S, T x y = 1) (a : Labels S c) :
    ∑ b, spread S c T a b = 1 := by
  unfold spread
  rw [sum_labels S c (fun y => T a.1.val y / c y), ← rows a.1.val a.1.property]
  apply sum_congr rfl
  intro y hy
  have h : 0 < (c y : ℚ) := by exact_mod_cast pos y hy
  field_simp

theorem spread_cols (T : X → X → ℚ) (pos : ∀ x ∈ S, 0 < c x)
    (w : X → ℚ) (u A : ℚ) (hu : 0 ≤ u)
    (mult : ∀ x ∈ S, (c x : ℚ) = u * w x)
    (cols : ∀ y ∈ S, ∑ x ∈ S, w x * T x y ≤ A * w y) (b : Labels S c) :
    ∑ a, spread S c T a b ≤ A := by
  have h : 0 < (c b.1.val : ℚ) := by exact_mod_cast pos _ b.1.property
  unfold spread
  rw [sum_labels S c (fun x => T x b.1.val / c b.1.val)]
  simp_rw [← mul_div_assoc]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv, div_le_iff₀ h]
  calc
    _ = u * (∑ x ∈ S, w x * T x b.1.val) := by
      rw [mul_sum]
      exact sum_congr rfl fun x hx => by rw [mult x hx, mul_assoc]
    _ ≤ u * (A * w b.1.val) := mul_le_mul_of_nonneg_left (cols _ b.1.property) hu
    _ = A * c b.1.val := by rw [mult _ b.1.property, mul_left_comm]
end lift

variable {J A : Type} [DecidableEq J] [DecidableEq A] [Fintype A] [Fintype J]
    (D : J → Finset A) (m n L b : ℕ) (P : Finset A) (i : A)

abbrev Uniform := Labels (states D m L) (copies D m L)
def penalty := loss m b (1/(L:ℚ)) * (4*((m:ℚ)+1))

theorem populated : Nonempty (Uniform D m L) := by
  have h : (∅ : State J A) ∈ states D m L := by
    apply (state_iff D m L).mpr
    exact ⟨⟨by simp,by simp,fun v => by simp [ordinary]⟩,by simp⟩
  exact ⟨⟨⟨∅,h⟩,⟨0,copies_pos D m L ∅⟩⟩⟩

omit [Fintype J] [DecidableEq J] in
theorem request_rev {x y : State J A} {r : ℕ} (req : request D P i r x y) :
    request D P i r y x := by
  refine ⟨Ne.symm req.1,fun v hv hi => (req.2.1 v hv hi).symm,?_⟩
  apply le_trans _ req.2.2
  unfold dist
  apply Finset.sum_le_sum
  intro v _
  by_cases he : readBit D x v = readBit D y v
  · simp [he]
  · simp [he, Ne.symm he]

def forward : Uniform D m L → Uniform D m L → ℚ :=
  spread (states D m L) (copies D m L)
    (transition D m L b (states D m L) univ (pencil D) P i)

def edge (x y : Uniform D m L) : ℚ :=
  (forward D m L b P i x y + forward D m L b P i y x)/(penalty m L b+1)

theorem edge_bounds (hn : 0 < n) (hl : 0 < L) (geo : Sparse D m n L)
    (sat : 4*n ≤ m) (hb : 16*n ≤ b) (budget : 8*(P.card*m) + 4*P.card ≤ L)
    (slack : 4*(L + (P.card + L/3)*m) ≤ 2^m)
    (deg : 2^m ≤ 2*(pencil D i).card)
    (codeg : ∀ v ≠ i, (pencil D i ∩ pencil D v).card ≤ m)
    (idx : IndexBounds univ (pencil D) m) (short : (L:ℚ) ≤ scale m)
    (room : Fintype.card A + 2*2^m*L*2^(4*n) + L*2^m ≤ 2*2^m*2^m)
    (hi : i ∈ P) :
    (∀ x y, 0 ≤ edge D m L b P i x y ∧ edge D m L b P i x y = edge D m L b P i y x ∧
      (0 < edge D m L b P i x y → request D P i (6*2^m) x.1.val y.1.val)) ∧
    (∀ x, 1/(penalty m L b + 1) ≤ ∑ y, edge D m L b P i x y ∧
      ∑ y, edge D m L b P i x y ≤ 1) := by
  let S := states D m L
  let T := transition D m L b S univ (pencil D) P i
  have cp (x) (_ : x ∈ S) := copies_pos D m L x
  have nn (x y : Uniform D m L) : 0 ≤ forward D m L b P i x y :=
    div_nonneg (transition_nn D m L b S univ (pencil D) P i _ _) (Nat.cast_nonneg _)
  have ha : 0 ≤ penalty m L b :=
    mul_nonneg (loss_nonneg m b (1/(L:ℚ)) (div_nonneg zero_le_one (Nat.cast_nonneg L))) (by positivity)
  have legal (x) (hx : x ∈ S) := ((state_iff D m L).mp hx).1
  have support (x y : Uniform D m L) (h : 0 < forward D m L b P i x y) :
      request D P i (6*2^m) x.1.val y.1.val := by
    have pc : 0 < (copies D m L y.1.val : ℚ) := by exact_mod_cast copies_pos D m L _
    apply transition_legal D m L b S univ (pencil D) P i hi
    simpa only [zero_mul] using (lt_div_iff₀ pc).mp h
  constructor
  · intro x y
    have hdiv : 0 < penalty m L b + 1 := by linarith
    refine ⟨div_nonneg (add_nonneg (nn x y) (nn y x)) hdiv.le, by unfold edge; rw [add_comm], ?_⟩
    intro h
    by_cases f : 0 < forward D m L b P i x y
    · exact support x y f
    have sum : 0 < forward D m L b P i x y + forward D m L b P i y x := by
      simpa only [zero_mul] using (lt_div_iff₀ hdiv).mp h
    exact request_rev D P i (support y x (by linarith))
  · apply symmetric_bounds (forward D m L b P i) _ ha nn
    · exact spread_rows S _ T cp (stochastic D m n L b P hn hl geo sat hb budget slack i deg codeg)
    · exact spread_cols S _ T cp (weight D m) (scale m^(2*L)) _
        (pow_nonneg (scale_pos m).le _) (fun x hx => scale_copies D m L x (legal x hx).size)
        (transition_incoming D m n L b S univ (pencil D) P i hn hl geo idx short
          (by omega) room legal)

#print axioms populated
#print axioms edge_bounds

-- extension point
end
end SparseAudit.Marked
