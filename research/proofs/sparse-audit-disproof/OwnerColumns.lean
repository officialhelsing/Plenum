import OwnerIncoming
namespace SparseAudit.Marked
open SparseAudit.OwnedMasks
noncomputable section
variable {J A : Type} [DecidableEq J] [DecidableEq A] [Fintype A]
variable (D : J → Finset A) (m : ℕ) (X : Finset (State J A))
  (y : State J A) (b : ℕ) (h : ℚ)

omit [DecidableEq J] in
theorem count_sum : ∑ i, (count y i : ℚ) ≤ (y.card : ℚ) := by
  have total : ∑ i, count y i ≤ y.card := by
    unfold count
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _e ∈ y, 1 := by
        apply Finset.sum_le_sum
        intro e _
        cases oe : e.2 with
        | none => simp
        | some v => simp [Finset.sum_ite_eq]
      _ = _ := by simp
  exact_mod_cast total

/-- Geometric bounds at one destination, independent of incoming probabilities. -/
structure LocalBounds (D : J → Finset A) (m : ℕ) (y : State J A)
    (L : ℚ) where
  cap : ∀ i, ordinary D y i ≤ m
  size : (y.card:ℚ) ≤ L
  fees : (∑ i, charge D m y i) ≤ 2*scale m

/-- The index set and the pencil through each address can be supersets
    of the actual available choices. -/
structure IndexBounds (allJ : Finset J) (near : A → Finset J) (m : ℕ) where
  all : (allJ.card : ℚ) ≤ (scale m)^2
  pencil : ∀ i, ((near i).card:ℚ) ≤ 2*scale m

variable (allJ : Finset J) (near : A → Finset J) (P : Finset A) (L : ℚ)

def singles (x : State J A) : ℚ :=
  (∑ j ∈ allJ, oneBack D y b h (j,none) x) +
  ∑ i, ∑ j ∈ near i, oneBack D y b h (j,some i) x

def pairs (x : State J A) : ℚ :=
  ∑ i ∈ P, ∑ j ∈ near i, ∑ k ∈ near i, twoBack D y b h i j k x

theorem singles_total (hh : 0 ≤ h) (geo : IndexBounds allJ near m)
    (st : LocalBounds D m y L) (short : L ≤ scale m) :
    mass D m X (singles D y b h allJ near) ≤
      (18 * 2^b * (scale m*h)) * weight D m y := by
  have un := unit1_nn D m y b h hh
  have qs := scale_pos m
  have first : mass D m X (fun x => ∑ j ∈ allJ, oneBack D y b h (j,none) x)
      ≤ (scale m)^2 * unit1 D m y b h := by
    rw [mass_sum D m X allJ (fun j => oneBack D y b h (j,none))]
    apply sum_budget _ _ _ _ un geo.all
    intro j _
    simpa [tariff] using one_bound D m X y b h (j,none) hh
  have group (i : A) :
      mass D m X (fun x => ∑ j ∈ near i, oneBack D y b h (j,some i) x)
        ≤ (2 * scale m * unit1 D m y b h) * tariff D m y (some i) := by
    rw [mass_sum D m X (near i) (fun j => oneBack D y b h (j,some i)), mul_assoc (2*scale m)]
    exact sum_budget _ _ _ _ (mul_nonneg un (tariff_nn D m y (some i)))
        (geo.pencil i) (fun j _ => one_bound D m X y b h (j,some i) hh)
  have fees : (∑ i, tariff D m y (some i)) ≤ 4*scale m := by
    have cost := owner_budget (count y) (charge D m y) L (scale m)
      (fun i => (charge_pos D m y i).le) ((count_sum y).trans st.size) st.fees
    exact cost.trans (by linarith)
  have owned : mass D m X (fun x => ∑ i, ∑ j ∈ near i, oneBack D y b h (j,some i) x)
      ≤ (2 * scale m * unit1 D m y b h) * (4*scale m) := by
    rw [mass_sum D m X Finset.univ
      (fun i x => ∑ j ∈ near i, oneBack D y b h (j,some i) x)]
    have step := Finset.sum_le_sum (s := Finset.univ) fun i _ => group i
    rw [← Finset.mul_sum] at step
    exact step.trans (mul_le_mul_of_nonneg_left fees (by positivity))
  unfold singles
  rw [mass_add]
  refine (add_le_add first owned).trans_eq ?_
  unfold unit1
  field_simp
  ring

theorem pairs_total (hh : 0 ≤ h) (geo : IndexBounds allJ near m)
    (st : LocalBounds D m y L) (small : (P.card:ℚ) ≤ L)
    (inv : h*L = 1) :
    mass D m X (pairs D y b h near P) ≤
      (128 * 2^(2*b)) * weight D m y := by
  have un := unit2_nn D m y b h hh
  have qs := scale_pos m
  have group (i : A) :
      mass D m X (fun x => ∑ j ∈ near i, ∑ k ∈ near i, twoBack D y b h i j k x)
      ≤ (2*scale m * (2*scale m * unit2 D m y b h)) * ((count y i:ℚ)+1) := by
    rw [mass_sum D m X (near i) (fun j x => ∑ k ∈ near i, twoBack D y b h i j k x)]
    rw [mul_assoc (2*scale m), mul_assoc (2*scale m) (unit2 D m y b h)]
    apply sum_budget _ _ _ _ (by positivity) (geo.pencil i)
    intro j _
    rw [mass_sum D m X (near i) (twoBack D y b h i j)]
    exact sum_budget _ _ _ _ (by positivity) (geo.pencil i)
      (fun k _ => two_bound D m X y b h i j k hh (st.cap i))
  have sumP : (∑ i ∈ P, ((count y i:ℚ)+1)) ≤ 2*L := by
    have c : (∑ i ∈ P, (count y i:ℚ)) ≤ ∑ i, (count y i:ℚ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P)
        (fun _ _ _ => Nat.cast_nonneg _)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith [(count_sum y).trans st.size]
  unfold pairs
  rw [mass_sum D m X P (fun i x => ∑ j ∈ near i, ∑ k ∈ near i, twoBack D y b h i j k x)]
  have step := Finset.sum_le_sum (s := P) fun i _ => group i
  rw [← Finset.mul_sum] at step
  refine (step.trans (mul_le_mul_of_nonneg_left sumP (by positivity))).trans_eq ?_
  unfold unit2
  rw [Nat.mul_comm 2 b,pow_mul]
  calc
    _ = (128 * ((2:ℚ)^b)^2 * weight D m y) * (h*L) := by field_simp; ring
    _ = _ := by rw [inv,mul_one]

#print axioms singles_total
#print axioms pairs_total
end
end SparseAudit.Marked
