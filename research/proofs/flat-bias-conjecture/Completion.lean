import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace Completion
open Finset
set_option autoImplicit false
variable {A : Type} [Fintype A] [AddCommGroup A]

def mass (w : A → ℕ) (t : A) := ∑ x, w x * w (x+t)

theorem peak (w : A → ℕ) (t : A) : mass w t ≤ mass w 0 := by
  have eq : ∑ x, w (x+t) * w (x+t) = ∑ x, w x * w x :=
    Equiv.sum_comp (Equiv.addRight t) (fun x => w x * w x)
  unfold mass
  simp only [add_zero]
  have h : 2 * (∑ x, w x * w (x+t)) ≤
      (∑ x, w x * w x) + (∑ x, w (x+t) * w (x+t)) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    nlinarith [sq_nonneg ((w i : ℤ) - w (i+t))]
  rw [eq] at h
  omega

theorem merge (w : A → ℕ) (t : A) (ht : t ≠ 0) :
    ∃ u : A, u ≠ 0 ∧ Fintype.card A * mass w u ≤ (∑ x, w x)^2 := by
  classical
  let f := fun z : A => if z = 0 then t else z
  obtain ⟨z, _, minimal⟩ := exists_min_image univ (fun z => mass w (f z))
    (show (univ : Finset A).Nonempty from ⟨0,mem_univ _⟩)
  refine ⟨f z, by unfold f; split <;> assumption, ?_⟩
  calc
    _ = ∑ _y : A, mass w (f z) := by simp
    _ ≤ ∑ y : A, mass w y := by
      apply sum_le_sum
      intro y hy
      apply le_trans (minimal y hy)
      by_cases h : y = 0
      · simpa [f, h] using peak w t
      · simp [f, h]
    _ = ∑ x, ∑ y, w x * w (x+y) := sum_comm
    _ = (∑ x, w x)^2 := by
      rw [sq, sum_mul]
      apply sum_congr rfl
      intro x _
      rw [← mul_sum]
      exact congrArg (fun z => w x * z) (Equiv.sum_comp (Equiv.addLeft x) w)

theorem capacity {I : Type} [Fintype I] (load rank : I → ℕ)
    (total : ∑ i, load i ≤ Fintype.card I)
    (potential : 4 * (∑ i, (2^load i - 1 : ℕ)) ≤ 7 * Fintype.card I)
    (dim : ∀ i, rank i = 0 ∨ rank i + 1 ≤ load i)
    (S : Finset I) (d : ℕ) (small : ∀ i ∈ S, d ≤ rank i) :
    S.card * 2^d ≤ Fintype.card I := by
  by_cases zero : d = 0
  · simpa [zero] using (card_le_univ S)
  by_cases one : d = 1
  · rw [one]
    calc
      _ = ∑ _i ∈ S, 2 := by simp
      _ ≤ ∑ i ∈ S, load i := sum_le_sum (fun i hi => by
        have := small i hi
        have := dim i
        omega)
      _ ≤ ∑ i, load i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
      _ ≤ _ := total
  have four : 4 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ d)
  have h : 7 * (S.card * 2^d) ≤ 7 * Fintype.card I := by
    calc
      _ = ∑ _i ∈ S, 7 * 2^d := by simp [Nat.mul_left_comm 7]
      _ ≤ ∑ i ∈ S, 4 * (2^load i - 1 : ℕ) := by
        apply sum_le_sum
        intro i hi
        have := small i hi
        have := dim i
        have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d+1 ≤ load i)
        rw [pow_succ] at hpow
        omega
      _ ≤ ∑ i, 4 * (2^load i - 1 : ℕ) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
      _ ≤ _ := by rw [← mul_sum]; exact potential
  omega

theorem assign {I V : Type} [Fintype I] [DecidableEq V] (load rank : I → ℕ)
    (total : ∑ i, load i ≤ Fintype.card I)
    (potential : 4 * (∑ i, (2^load i - 1 : ℕ)) ≤ 7 * Fintype.card I)
    (dim : ∀ i, rank i = 0 ∨ rank i + 1 ≤ load i)
    (N : I → Finset V) (size : ∀ i, (N i).card * 2^rank i = Fintype.card I) :
    ∃ φ : I → V, Function.Injective φ ∧ ∀ i, φ i ∈ N i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp
  intro S
  by_cases hn : S.Nonempty
  · obtain ⟨i, hi, hmin⟩ := exists_min_image S rank hn
    have h := capacity load rank total potential dim S (rank i) hmin
    rw [← size i] at h
    apply le_trans (Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by decide : 0 < 2)))
    exact card_le_card (fun x hx => mem_biUnion.mpr ⟨i, hi, hx⟩)
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem flat {I : Type} [Fintype I] (f : I → A → ℤ) (i : I)
    (bound : ∀ t : A, t ≠ 0 → (∑ j, ∑ x, f j x * f j (x+t)) ≤ 0) :
    (∑ x, f i x)^2 ≤ ∑ j, ∑ x, f j x * f j x := by
  classical
  let c := fun t : A => ∑ j, ∑ x, f j x * f j (x+t)
  have id : ∑ t, c t = ∑ j, (∑ x, f j x)^2 := by
    unfold c
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm, sq, sum_mul]
    apply sum_congr rfl
    intro x _
    rw [← mul_sum]
    exact congrArg (fun z => f j x * z) (Equiv.sum_comp (Equiv.addLeft x) (f j))
  calc
    _ ≤ ∑ j, (∑ x, f j x)^2 := single_le_sum (fun _ _ => sq_nonneg _) (mem_univ i)
    _ = ∑ t, c t := id.symm
    _ ≤ ∑ t : A, if t = 0 then c 0 else 0 := by
      apply sum_le_sum
      intro t _
      by_cases ht : t = 0
      · simp [ht]
      · simpa [ht] using (show c t ≤ 0 from bound t ht)
    _ = _ := by simp [c]

#print axioms peak
#print axioms merge
#print axioms capacity
#print axioms assign
#print axioms flat
end Completion
