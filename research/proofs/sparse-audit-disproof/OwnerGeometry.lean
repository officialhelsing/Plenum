import OwnerChain

namespace SparseAudit.Marked
noncomputable section
variable {J A : Type} [DecidableEq J] [DecidableEq A] [Fintype A]
variable (D : J → Finset A) (m n L : ℕ) (y : State J A)

def indices (y : State J A) : Finset J := y.image Prod.fst

def incidences (S : Finset J) (V : Finset A) : ℕ :=
  ∑ i ∈ V, ∑ j ∈ S, if i ∈ D j then 1 else 0

/-- Assumptions on the unmarked dictionary. Selection of the address
    set in the sparsity estimate may depend on the entire dictionary. -/
structure Sparse (D : J → Finset A) (m n L : ℕ) : Prop where
  width : ∀ j, (D j).card ≤ 2*2^m
  incidence : ∀ S : Finset J, S.card ≤ L → ∀ V : Finset A,
    incidences D S V ≤ n*(S.card+V.card)

/-- State conditions used for the incoming estimate. No assumption on the
    number of nonempty owner groups, or on their individual sizes. -/
structure Legal (D : J → Finset A) (m L : ℕ) (y : State J A) : Prop where
  distinct : Set.InjOn Prod.fst (↑y : Set (Row J A))
  size : y.card ≤ L
  cap : ∀ i, ordinary D y i ≤ m

omit [Fintype A] in
theorem ordinary_sum_le (V : Finset A) (legal : Legal D m L y) :
    ∑ i ∈ V, ordinary D y i ≤ incidences D (indices y) V := by
  apply Finset.sum_le_sum
  intro i _
  unfold indices
  rw [Finset.sum_image legal.distinct]
  apply Finset.sum_le_sum
  intro e _
  by_cases inc : i ∈ D e.1
  · by_cases own : e.2 = some i <;> simp [inc,own]
  · simp [inc]

theorem ordinary_total (geo : Sparse D m n L) (legal : Legal D m L y) :
    ∑ i, ordinary D y i ≤ 2*2^m*L := by
  apply (ordinary_sum_le D m L y Finset.univ legal).trans
  unfold incidences
  rw [Finset.sum_comm]
  have cap (j : J) : (∑ i, if i ∈ D j then 1 else 0 : ℕ) ≤ 2*2^m := by
    have eq : Finset.univ.filter (fun i => i ∈ D j) = D j := by ext; simp
    rw [← Finset.sum_filter,eq]
    simpa using geo.width j
  have step := Finset.sum_le_sum (s := indices y) fun j _ => cap j
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at step
  rw [Nat.mul_comm (indices y).card] at step
  exact step.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans legal.size))

def high : Finset A := Finset.univ.filter fun i => 4*n ≤ ordinary D y i

theorem few_high (hn : 0 < n) (geo : Sparse D m n L) (legal : Legal D m L y) :
    3*(high D n y).card ≤ L := by
  let V := high D n y
  have lower : V.card*(4*n) ≤ ∑ i ∈ V, ordinary D y i := by
    have hstep : (∑ _i ∈ V, 4*n) ≤ ∑ i ∈ V, ordinary D y i :=
      Finset.sum_le_sum fun _ hi => (Finset.mem_filter.mp hi).2
    simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] using hstep
  have sz : (indices y).card ≤ L := Finset.card_image_le.trans legal.size
  have step := lower.trans ((ordinary_sum_le D m L y V legal).trans
    (geo.incidence (indices y) sz V))
  have h : n*(3*V.card) ≤ n*(indices y).card := by
    linarith only [step]
  exact (Nat.le_of_mul_le_mul_left h hn).trans sz

theorem exponential_sum (hn : 0 < n) (geo : Sparse D m n L) (legal : Legal D m L y) :
    (∑ i, (2:ℕ)^ordinary D y i) ≤
      Fintype.card A + 2*2^m*L*2^(4*n) + L*2^m := by
  let V := high D n y
  have bound (i : A) : (2:ℕ)^ordinary D y i ≤
      1 + ordinary D y i * 2^(4*n) + (if i ∈ V then 2^m else 0) := by
    by_cases hi : i ∈ V
    · rw [if_pos hi]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (legal.cap i)).trans
        (Nat.le_add_left _ _)
    · rw [if_neg hi,add_zero]
      have sm : ordinary D y i < 4*n := by simpa [V,high] using hi
      by_cases hz : ordinary D y i = 0
      · simp [hz]
      · have prod := Nat.mul_le_mul_right (2^(4*n)) (Nat.one_le_iff_ne_zero.mpr hz)
        rw [one_mul] at prod
        exact (Nat.pow_le_pow_right (by decide : 0 < 2) sm.le).trans
          (prod.trans (Nat.le_add_left _ _))
  have vs : V.card ≤ L := by
    have hV : 3*V.card ≤ L := few_high D m n L y hn geo legal
    omega
  have step := Finset.sum_le_sum (s := Finset.univ) fun i _ => bound i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_filter] at step
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,mul_one] at step
  have eq : Finset.univ.filter (fun i => i ∈ V) = V := by ext; simp
  rw [eq] at step
  exact step.trans (Nat.add_le_add
    (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ (ordinary_total D m n L y geo legal)))
    (Nat.mul_le_mul_right _ vs))

theorem local_of_sparse (hn : 0 < n) (geo : Sparse D m n L) (legal : Legal D m L y)
    (room : Fintype.card A + 2*2^m*L*2^(4*n) + L*2^m ≤ 2*2^m*2^m) :
    LocalBounds D m y (L:ℚ) := by
  refine ⟨legal.cap, by exact_mod_cast legal.size, ?_⟩
  simp only [charge, div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv,div_le_iff₀ (scale_pos m)]
  unfold scale
  exact_mod_cast (exponential_sum D m n L y hn geo legal).trans room

#print axioms few_high
#print axioms local_of_sparse
end
end SparseAudit.Marked
