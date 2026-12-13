import OwnerIncoming

namespace SparseAudit.Marked
noncomputable section

variable {J A : Type} [DecidableEq J] [DecidableEq A] [Fintype A]
variable (D : J → Finset A) (m : ℕ) (X : Finset (State J A))
  (y : State J A) (i : A)

/-- A necessary test for a restored insertion. There is no hypothesis on
    protected neighbors or on a choice algorithm in the upper envelope. -/
def arrival (e : Row J A) (x : State J A) : ℚ :=
  if (e.2 = none ∧ i ∈ D e.1) ∨ (e.2 = some i ∧ ordinary D y i = m)
  then spike (y.erase e) (4/scale m) x else 0

def arrivals (x : State J A) : ℚ := ∑ e ∈ y, arrival D m y i e x

theorem undo (e : Row J A) (he : e ∈ y) :
    (weight D m (y.erase e) * (4/scale m)) * tariff D m (y.erase e) e.2
      ≤ 4*weight D m y := by
  have hw := weight_insert D m (y.erase e) (Finset.notMem_erase e y)
  rw [Finset.insert_erase he] at hw
  have hs := scale_pos m
  have hm : 1 ≤ (2:ℚ)^impact D (y.erase e) e := one_le_pow₀ (by decide)
  have step := mul_le_mul_of_nonneg_right hm (tariff_nn D m (y.erase e) e.2)
  have step2 := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right step (weight_nn D m (y.erase e))) hs.le
  rw [one_mul] at step2
  rw [hw]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left step2 (by decide : (0:ℚ) ≤ 4))

theorem arrival_one (e : Row J A) (he : e ∈ y) :
    mass D m X (arrival D m y i e) ≤
      ((if i ∈ D e.1 ∧ e.2 ≠ some i then 1 else 0 : ℕ) : ℚ) * (4*weight D m y) +
      ((if e.2 = some i then 1 else 0 : ℕ) : ℚ) *
        (4*weight D m y / (count y i : ℚ)) := by
  have sq := scale_pos m
  have wy := weight_nn D m y
  have erase := undo D m y e he
  have point := mass_spike D m X (y.erase e) (4/scale m)
    (div_nonneg (by decide) sq.le)
  by_cases ok : (e.2 = none ∧ i ∈ D e.1) ∨ (e.2 = some i ∧ ordinary D y i = m)
  · have eq : arrival D m y i e = spike (y.erase e) (4/scale m) := by
      funext x
      exact if_pos ok
    rw [eq]
    apply point.trans
    rcases ok with ⟨old,inc⟩ | ⟨owned,sat⟩
    · simpa [old,inc,tariff] using erase
    · have hi := ord_insert D (y.erase e) (Finset.notMem_erase e y) i
      rw [Finset.insert_erase he] at hi
      have full : ordinary D (y.erase e) i = m := by
        simpa [owned,sat] using hi.symm
      have hc := count_insert (y.erase e) (Finset.notMem_erase e y) i
      rw [Finset.insert_erase he, if_pos owned] at hc
      have hc' : (count y i : ℚ) = (count (y.erase e) i : ℚ)+1 := by
        exact_mod_cast hc
      rw [owned,saturated_tariff D m _ i full, ← hc'] at erase
      have hp : 0 < (count y i : ℚ) := by rw [hc']; positivity
      simpa [owned] using (le_div_iff₀ hp).mpr erase
  · have eq : arrival D m y i e = fun _ => 0 := by
      funext x
      exact if_neg ok
    rw [eq]
    have zero : mass D m X (fun _ => 0) = 0 := by simp [mass]
    rw [zero]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by positivity) (Nat.cast_nonneg _)))

/-- The destination has at most m ordinary incoming choices and an arbitrary
    number of owned ones. Their combined charge remains bounded at zero. -/
theorem arrival_total (cap : ordinary D y i ≤ m) :
    mass D m X (arrivals D m y i) ≤ 4*((m:ℚ)+1)*weight D m y := by
  unfold arrivals
  rw [mass_sum D m X y (arrival D m y i)]
  have first := Finset.sum_le_sum (s := y) fun e he => arrival_one D m X y i e he
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Nat.cast_sum, ← Nat.cast_sum] at first
  change _ ≤ (ordinary D y i : ℚ) * (4 * weight D m y) +
    (count y i : ℚ) * (4*weight D m y / (count y i:ℚ)) at first
  have nonneg := weight_nn D m y
  have f : (ordinary D y i:ℚ) ≤ (m:ℚ) := by exact_mod_cast cap
  have k : (count y i:ℚ) * (4*weight D m y / (count y i:ℚ)) ≤ 4 * weight D m y := by
    by_cases z : (count y i:ℚ) = 0
    · rw [z, zero_mul]
      positivity
    · rw [mul_div_cancel₀ _ z]
  exact first.trans ((add_le_add (mul_le_mul_of_nonneg_right f
    (by positivity : (0:ℚ) ≤ 4 * weight D m y)) k).trans_eq (by ring))

#print axioms undo
#print axioms arrival_total
end
end SparseAudit.Marked
