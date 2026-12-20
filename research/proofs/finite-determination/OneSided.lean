import OverlapDensity

/- The short-overlap promise is needed only on one dictionary.
   Recover it on the other from an initial segment of the counts. -/
namespace Boundary.OneSided
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast PowerSeries
noncomputable section
variable {k : ℕ} (u v : Dict k)

def ClearAt (i : ℕ) : Prop :=
  coeff i (a u - 1) = 0 ∧ coeff i (b u) = 0 ∧
  coeff i (c u) = 0 ∧ coeff i (d u - 1) = 0

theorem origin : ClearAt u 0 := by
  have hp : ¬ u.p <+: u.q := fun h => u.ne (h.eq_of_length (u.hp.trans u.hq.symm))
  have hq : ¬ u.q <+: u.p := fun h => u.ne (h.eq_of_length (u.hq.trans u.hp.symm)).symm
  simp only [ClearAt,a,b,c,d,map_sub,corr_digit,coeff_one]
  simp [hp,hq,u.hp,u.hq]

theorem initial_K {i : ℕ} (before : ∀ j < i, ClearAt u j) :
    Low (i+i) (K u) := by
  have hr : Low i (Rows u) := by
    intro j hj
    obtain ⟨aa,bb,cc,dd⟩ := before j hj
    simp only [map_sub] at aa dd
    simp only [Rows,map_sub,map_add]
    omega
  have hc : Low i (Cols u) := by
    intro j hj
    obtain ⟨aa,bb,cc,dd⟩ := before j hj
    simp only [map_sub] at aa dd
    simp only [Cols,map_sub,map_add]
    omega
  exact hr.mul hc

/-- At the earliest nonempty proper shift, equal counts force equal total
    overlap multiplicities, without assumptions on later shifts. -/
theorem first_total {i : ℕ} (pos : 0 < i)
    (hu : ∀ j < i, ClearAt u j) (hv : ∀ j < i, ClearAt v j)
    (pre : ∀ n < k+1+(i+1), A u n = A v n) :
    coeff i (Pop u) = coeff i (Pop v) := by
  have lo := (read_cross u v (i+1)).mp pre
  have lhs := low_le (initial_K u hu) (show i+1 ≤ i+i by omega)
  have rhs := low_le (initial_K v hv) (show i+1 ≤ i+i by omega)
  have z := (low_add lo (lhs.right (S v))).sub (rhs.right (S u))
  have id : R u v + K u * S v - K v * S u = (S u * S v) * (Pop u - Pop v) := by
    rw [decompose]; ring
  rw [id] at z
  have nz : constantCoeff (S u * S v) ≠ 0 := by simp [start_S]
  have e := cancel_low nz z i (Nat.lt_succ_self i)
  rwa [map_sub,sub_eq_zero] at e

theorem inherit_clear {t : ℕ}
    (hu : ∀ i < t, ClearAt u i)
    (agree : ∀ n < k+1+t, A u n = A v n) :
    ∀ i < t, ClearAt v i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases z : i = 0
    · subst i; exact origin v
    have same := first_total u v (i:=i) (by omega) (fun j hj => hu j (by omega))
      (fun j hj => ih j hj (by omega)) (fun n hn => agree n (by omega))
    obtain ⟨aa,bb,cc,dd⟩ := hu i hi
    simp only [map_sub,coeff_one,z,if_false] at aa dd
    simp only [Pop,map_add] at same
    have h₁ : 0 ≤ coeff i (a v) := by rcases bit v.p v.p i with e|e <;> simp [a,e]
    have h₂ : 0 ≤ coeff i (b v) := by rcases bit v.p v.q i with e|e <;> simp [b,e]
    have h₃ : 0 ≤ coeff i (c v) := by rcases bit v.q v.p i with e|e <;> simp [c,e]
    have h₄ : 0 ≤ coeff i (d v) := by rcases bit v.q v.q i with e|e <;> simp [d,e]
    simp only [ClearAt,map_sub,coeff_one,z,if_false]
    omega

theorem test_short (hu : Short u) (pre : ∀ n < k+1+r k, A u n = A v n) : Short v := by
  obtain ⟨aa,bb,cc,dd⟩ := (short_iff u).mp hu
  have s := inherit_clear u v (fun i hi => ⟨aa i hi,bb i hi,cc i hi,dd i hi⟩) pre
  exact (short_iff v).mpr ⟨fun i hi => (s i hi).1,fun i hi => (s i hi).2.1,
    fun i hi => (s i hi).2.2.1,fun i hi => (s i hi).2.2.2⟩

theorem cutoff (hk : 1 ≤ k) (hu : Short u)
    (agree : ∀ n < 4*k, A u n = A v n) : ∀ n, A u n = A v n := by
  have hv := test_short u v hu (fun n hn => agree n (by unfold r at hn; omega))
  exact short_cutoff u v hk hu hv agree

/-- Both dictionaries of a counterexample would have to lie in the
    exceptional set, even though neither was preselected from it. -/
theorem obstruction (hk : 1 ≤ k) (agree : ∀ n < 4*k, A u n = A v n)
    (diff : ¬∀ n, A u n = A v n) :
    ((u.p,u.q),(v.p,v.q)) ∈ exceptional k ×ˢ exceptional k := by
  rw [Finset.mem_product, exceptional_iff u, exceptional_iff v]
  exact ⟨fun h => diff (cutoff u v hk h agree),
    fun h => diff fun n => (cutoff v u hk h (fun i hi => (agree i hi).symm) n).symm⟩

theorem exception_square (k : ℕ) :
    (exceptional k ×ˢ exceptional k).card ≤ (4 * (2^(r k) - 1) * 2^(k+1))^2 := by
  rw [Finset.card_product, sq]
  exact Nat.mul_le_mul (exceptional_bound k) (exceptional_bound k)

#print axioms first_total
#print axioms inherit_clear
#print axioms test_short
#print axioms cutoff
#print axioms obstruction
#print axioms exception_square
end
end Boundary.OneSided

