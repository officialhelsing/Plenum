import Separator
namespace CutBounds
open Finset
set_option autoImplicit false

variable {ι γ : Type} [DecidableEq γ] [Fintype γ] [Nonempty γ]

def failures (D : Finset ι) (bad : ι → Finset γ) (f : γ) :=
  D.filter fun i => f ∈ bad i

theorem halve (D : Finset ι) (bad : ι → Finset γ)
    (price : ∀ i ∈ D, 2 * (bad i).card ≤ Fintype.card γ) :
    ∃ f, 2 * (failures D bad f).card ≤ D.card := by
  have h : ∑ f : γ, 2 * (failures D bad f).card ≤ ∑ _f : γ, D.card := by
    have row (f : γ) : (failures D bad f).card =
        ∑ i ∈ D, if f ∈ bad i then (1:ℕ) else 0 := by
      rw [← sum_filter, sum_const_nat (fun _ _ => rfl), Nat.mul_one]
      rfl
    have col (i : ι) : ∑ f : γ, (if f ∈ bad i then (1:ℕ) else 0) = (bad i).card := by
      rw [← sum_filter, sum_const_nat (fun _ _ => rfl), Nat.mul_one]
      simp
    simp_rw [row]
    rw [← mul_sum, sum_comm]
    simp_rw [col]
    rw [mul_sum]
    have h := sum_le_sum price
    rw [sum_const_nat (fun _ _ => rfl)] at h
    rw [sum_const_nat (fun _ _ => rfl), card_univ, Nat.mul_comm (Fintype.card γ)]
    exact h
  obtain ⟨f,_,hf⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨f,hf⟩

theorem selectMany (bad : ι → Finset γ) (d : ℕ) (D : Finset ι)
    (price : ∀ i ∈ D, 2 * (bad i).card ≤ Fintype.card γ)
    (budget : D.card < 2^d) :
    ∃ maps : Finset γ, maps.card ≤ d ∧ ∀ i ∈ D, ∃ f ∈ maps, f ∉ bad i := by
  induction d generalizing D with
  | zero =>
    rw [pow_zero] at budget
    refine ⟨∅, by simp, ?_⟩
    have h : D = ∅ := card_eq_zero.mp (by omega)
    simp [h]
  | succ d ih =>
    obtain ⟨f,hf⟩ := halve D bad price
    rw [pow_succ] at budget
    obtain ⟨maps,size,cov⟩ := ih (failures D bad f)
      (fun i hi => price i (mem_filter.mp hi).1) (by omega)
    refine ⟨insert f maps, (card_insert_le _ _).trans (by omega), ?_⟩
    intro i hi
    by_cases h : f ∈ bad i
    · obtain ⟨g,hg,sep⟩ := cov i (mem_filter.mpr ⟨hi,h⟩)
      exact ⟨g,mem_insert_of_mem hg,sep⟩
    · exact ⟨f,mem_insert_self _ _,h⟩

/-- One family works simultaneously for all requested lists and good suffixes
at a given remaining length. -/
theorem shared {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [AddCommGroup β] (D : Finset ι) (d : ℕ) (x : ι → Word α) (F : ι → Finset (Word α))
    (small : D.card < 2^d) (outside : ∀ i ∈ D, x i ∉ F i)
    (light : ∀ i ∈ D, 2 * (F i).card ≤ Fintype.card β) :
    ∃ maps : Finset (α → β), maps.card ≤ d ∧
      ∀ i ∈ D, ∃ f ∈ maps, ∀ y ∈ F i, weigh (x i) f ≠ weigh y f := by
  obtain ⟨maps,size,h⟩ := selectMany (fun i => spoiled (β := β) (x i) (F i))
    d D (fun i hi => listPrice _ _ (outside i hi) (light i hi)) small
  refine ⟨maps,size,?_⟩
  intro i hi
  obtain ⟨f,hf,sep⟩ := h i hi
  refine ⟨f,hf,?_⟩
  intro y hy eq
  exact sep (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _,eq⟩⟩)

#print axioms halve
#print axioms selectMany
#print axioms shared
end CutBounds
