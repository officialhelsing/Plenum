import Visible
import Mathlib.Data.Fintype.Prod

/- The common space and its XOR table are chosen before the request.
   The unused mass is local to a row. It is not a constant failure rate. -/
namespace SparseAudit.Repeat
open Finset ExactRepair Visible
open scoped Classical
noncomputable section

variable {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y]
  {P : Finset A} {i : A} {r : ℕ} {d e : ℚ}

theorem shift (x y z : Bits A) : distance (plus x z) (plus y z) = distance x y := by
  unfold distance
  refine sum_congr rfl fun j _ => ?_
  unfold plus
  cases z j <;> simp

theorem translated {x y : Bits A} (z : Bits A) (h : Edit (· ∈ P) i r x y) :
    Edit (· ∈ P) i r (plus x z) (plus y z) := by
  refine ⟨?_,fun j hj hji => by simp only [plus,h.2.1 j hj hji],?_⟩
  · unfold plus
    cases hz : z i <;> simp [h.1]
  · rw [shift]
    exact h.2.2

def join (v : X → Bits A) (w : Y → Bits A) (a : X × Y) := plus (v a.1) (w a.2)

structure Thin (v : X → Bits A) (P : Finset A) (i : A) (r : ℕ) (d : ℚ) where
  k : X → X → ℚ
  nn : ∀ x y, 0 ≤ k x y
  symm : ∀ x y, k x y = k y x
  legal : ∀ x y, 0 < k x y → Edit (· ∈ P) i r (v x) (v y)
  lo : ∀ x, 1-d ≤ ∑ y, k x y
  hi : ∀ x, ∑ y, k x y ≤ 1

variable {v : X → Bits A} {w : Y → Bits A}
  (T : Thin v P i r d) (U : Thin w P i r e)

def rem (x : X) := 1 - ∑ y, T.k x y

theorem rem_nn (x : X) : 0 ≤ rem T x := sub_nonneg.mpr (T.hi x)

theorem rem_le (x : X) : rem T x ≤ d := by unfold rem; linarith [T.lo x]

def attempt (a b : X × Y) : ℚ :=
  (if a.2 = b.2 then T.k a.1 b.1 else 0) +
  (if a.1 = b.1 then rem T a.1 * U.k a.2 b.2 else 0)

theorem deficit (a : X × Y) :
    1 - (∑ b, attempt T U a b) = rem T a.1 * rem U a.2 := by
  rw [Fintype.sum_prod_type]
  simp only [attempt, sum_add_distrib]
  simp only [sum_ite_eq,mem_univ,if_true,← ite_sum_zero,← mul_sum]
  exact HallRepair.first_success _ _

def combine : Thin (join v w) P i r (d*e) where
  k := attempt T U
  nn a b := by
    unfold attempt
    apply add_nonneg
    · split
      · exact T.nn _ _
      · exact le_rfl
    · split
      · exact mul_nonneg (rem_nn T _) (U.nn _ _)
      · exact le_rfl
  symm a b := by
    unfold attempt
    congr 1
    · by_cases h : a.2 = b.2
      · rw [if_pos h,if_pos h.symm,T.symm]
      · rw [if_neg h,if_neg (Ne.symm h)]
    · by_cases h : a.1 = b.1
      · rw [if_pos h,if_pos h.symm,h,U.symm]
      · rw [if_neg h,if_neg (Ne.symm h)]
  legal a b h := by
    unfold attempt at h
    rcases lt_or_ge 0 (if a.2=b.2 then T.k a.1 b.1 else 0) with ht|ht
    · split at ht
      next he =>
        unfold join
        rw [he]
        exact translated _ (T.legal _ _ ht)
      next => exact (lt_irrefl _ ht).elim
    · have hu : 0 < (if a.1=b.1 then rem T a.1 * U.k a.2 b.2 else 0) := by linarith
      split at hu
      next he =>
        have good : 0 < U.k a.2 b.2 := by
          by_contra! bad
          exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (rem_nn T _) bad)) hu
        unfold join
        rw [he,swap (v b.1),swap (v b.1)]
        exact translated _ (U.legal _ _ good)
      next => exact (lt_irrefl _ hu).elim
  lo a := by
    have h := mul_le_mul (rem_le T a.1) (rem_le U a.2) (rem_nn U a.2)
      ((rem_nn T a.1).trans (rem_le T a.1))
    rw [← deficit T U a] at h
    linarith
  hi a := sub_nonneg.mp ((deficit T U a).symm ▸ mul_nonneg (rem_nn T a.1) (rem_nn U a.2) :
    0 ≤ 1 - ∑ b, attempt T U a b)

def Available (v : X → Bits A) (t r : ℕ) (d : ℚ) :=
  ∀ P : Finset A, P.card ≤ t → ∀ i ∈ P, Nonempty (Thin v P i r d)

/-- The size of the product is exact. No request can change the reading map. -/
theorem amplify [Nonempty X] {t : ℕ} (base : Available v t r d) (p : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (z : Y → Bits A),
      Fintype.card Y = Fintype.card X ^ p ∧ Available z t r (d^p) := by
  induction p with
  | zero =>
    refine ⟨Unit,inferInstance,inferInstance,fun _ _ => false,by simp,?_⟩
    intro P _ i _
    exact ⟨⟨fun _ _ => 0,fun _ _ => le_rfl,fun _ _ => rfl,
      fun _ _ h => (lt_irrefl _ h).elim,by simp,by simp⟩⟩
  | succ p ih =>
    obtain ⟨Y,fy,hy,z,count,recall⟩ := ih
    letI := fy
    letI := hy
    refine ⟨X × Y, inferInstance, inferInstance, join v z,?_,?_⟩
    · rw [Fintype.card_prod,count,pow_succ']
    intro P hp i hi
    obtain ⟨x⟩ := base P hp i hi
    obtain ⟨y⟩ := recall P hp i hi
    rw [pow_succ']
    exact ⟨combine x y⟩

#print axioms deficit
#print axioms amplify
end
end SparseAudit.Repeat

