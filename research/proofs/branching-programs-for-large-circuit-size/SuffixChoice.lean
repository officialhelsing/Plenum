import Advice
import Mathlib.Data.Fintype.BigOperators

namespace CutBounds
open Finset
set_option autoImplicit false

variable {N : ℕ} {β : Type} [AddCommGroup β]

def forbiddenAt (Y : Finset (Word (Fin N))) (j : ℕ) (x : Word (Fin N)) :=
  Y.filter fun y => ∀ i : Fin N, i.val < j → y i = x i

def afterCut (j : ℕ) (x : Word (Fin N)) : Word (Fin N) :=
  fun i => if i.val < j then false else x i

def blocked [DecidableEq β] (Y : Finset (Word (Fin N))) (j : ℕ) (x : Word (Fin N)) (f : Fin N → β) :=
  (forbiddenAt Y j x).image (fun y => weigh (afterCut j y) f)

theorem sameBlocked [DecidableEq β] (Y : Finset (Word (Fin N))) (j : ℕ)
    {x y : Word (Fin N)} (same : ∀ i : Fin N, i.val < j → x i = y i) (f : Fin N → β) :
    blocked Y j x f = blocked Y j y f := by
  have e : forbiddenAt Y j x = forbiddenAt Y j y := by
    ext z
    simp only [forbiddenAt,mem_filter]
    exact and_congr_right (fun _ => ⟨fun h i a => (h i a).trans (same i a),
      fun h i a => (h i a).trans (same i a).symm⟩)
  unfold blocked
  rw [e]

theorem suffixTest (Y : Finset (Word (Fin N))) (j : ℕ) (x : Word (Fin N)) :
    afterCut j x ∈ (forbiddenAt Y j x).image (afterCut j) ↔ x ∈ Y := by
  constructor
  · intro h
    obtain ⟨y,hy,eq⟩ := mem_image.mp h
    obtain ⟨m,same⟩ := mem_filter.mp hy
    have e : y = x := by
      funext i
      by_cases a : i.val < j
      · exact same i a
      simpa [afterCut,a] using congrFun eq i
    exact e ▸ m
  · intro h
    exact mem_image_of_mem _ (mem_filter.mpr ⟨h,fun _ _ => rfl⟩)

/-- Each position pays for just N+1 maps across all its light prefixes.
The allowed initial residuals depend only on the already read prefix. -/
theorem commonSuffix (β : Type) [AddCommGroup β] [Fintype β] [DecidableEq β]
    (Y : Finset (Word (Fin N))) (j : ℕ) :
    ∃ S : Finset (Fin N → β), S.card ≤ N+1 ∧
      ∀ x : Word (Fin N), 2*(forbiddenAt Y j x).card ≤ Fintype.card β →
        (x ∉ Y ↔ ∃ f ∈ S, ∃ h : β, h ∉ blocked Y j x f ∧
          h - weigh (afterCut j x) f = 0) := by
  let D := univ.filter fun x : Word (Fin N) =>
    x ∉ Y ∧ 2*(forbiddenAt Y j x).card ≤ Fintype.card β
  let F := fun x => (forbiddenAt Y j x).image (afterCut j)
  have small : D.card < 2^(N+1) := by
    have num : (univ : Finset (Word (Fin N))).card = 2^N := by simp [Word]
    have low : D.card ≤ 2^N := (card_filter_le _ _).trans num.le
    rw [pow_succ]
    have pos : 0 < 2^N := Nat.pow_pos (by decide)
    omega
  have outside : ∀ x ∈ D, afterCut j x ∉ F x :=
    fun x hx h => (mem_filter.mp hx).2.1 ((suffixTest Y j x).mp h)
  have light : ∀ x ∈ D, 2*(F x).card ≤ Fintype.card β :=
    fun _ hx => (Nat.mul_le_mul_left 2 card_image_le).trans (mem_filter.mp hx).2.2
  obtain ⟨S,price,ok⟩ := shared (β := β) D (N+1) (afterCut j) F small outside light
  refine ⟨S,price,?_⟩
  intro x hx
  constructor
  · intro h
    obtain ⟨f,m,good⟩ := ok x (mem_filter.mpr ⟨mem_univ _,h,hx⟩)
    refine ⟨f,m,weigh (afterCut j x) f,?_,sub_self _⟩
    intro hit
    obtain ⟨y,hy,eq⟩ := mem_image.mp hit
    exact good _ (mem_image_of_mem _ hy) eq.symm
  · rintro ⟨f,_,h,free,eq⟩ hy
    rw [sub_eq_zero.mp eq] at free
    exact free (mem_image_of_mem (fun y => weigh (afterCut j y) f)
      (mem_filter.mpr ⟨hy,fun _ _ => rfl⟩))

#print axioms sameBlocked
#print axioms suffixTest
#print axioms commonSuffix
end CutBounds

