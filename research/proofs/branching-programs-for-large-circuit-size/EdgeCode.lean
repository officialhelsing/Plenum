import Crossing

namespace CutBounds
open Finset
set_option autoImplicit false

variable {α : Type} [DecidableEq α] [Fintype α]
abbrev Word (α : Type) := α → Bool

def bits (P : Finset α) (x : Word α) : Finset α := P.filter (fun i => x i = true)

omit [DecidableEq α] [Fintype α] in
theorem recognize (P : Finset α) {x y : Word α} (h : bits P x = bits P y)
    {i : α} (hi : i ∈ P) : x i = y i := by
  have hh : i ∈ bits P x ↔ i ∈ bits P y := by rw [h]
  simp only [bits,mem_filter,hi,true_and] at hh
  exact Bool.eq_iff_iff.mpr hh

/-- A left signature, a right signature and the hole determine the word.
Overlapping signatures require no consistency information in the code. -/
theorem blockCode (S : Finset (Word α)) (P Q : Finset α)
    (A B : Finset (Finset α)) (r g b : ℕ)
    (smallA : A.card ≤ 2^b) (smallB : B.card ≤ 2^b)
    (witness : ∀ x ∈ S, bits P x ∈ A ∧ bits (univ \ Q) x ∈ B ∧
      ∃ I J : Finset α, (I \ P).card ≤ r+g ∧ (J \ I).card ≤ 1 ∧ (Q \ J).card ≤ r+g) :
    S.card ≤ 2^(2*b+2*(r+g)+1) := by
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨I,J,h1,h2,h3⟩ := (witness x hx).2.2
    have bound := edgeGap P Q I J r g h1 h2 h3
    have enc : S.card ≤ ((A ×ˢ B) ×ˢ (Q \ P).powerset).card := by
      apply card_le_card_of_injOn
        (fun z : Word α => ((bits P z, bits (univ \ Q) z), bits (Q \ P) z))
      · intro z hz
        obtain ⟨a,d,_⟩ := witness z hz
        exact mem_product.mpr ⟨mem_product.mpr ⟨a,d⟩,mem_powerset.mpr (filter_subset _ _)⟩
      · intro z _ w _ eq
        change ((bits P z, bits (univ \ Q) z), bits (Q \ P) z) =
          ((bits P w, bits (univ \ Q) w), bits (Q \ P) w) at eq
        simp only [Prod.mk.injEq] at eq
        funext i
        by_cases hp : i ∈ P
        · exact recognize P eq.1.1 hp
        by_cases hq : i ∈ Q
        · exact recognize (Q \ P) eq.2 (mem_sdiff.mpr ⟨hq,hp⟩)
        exact recognize (univ \ Q) eq.1.2 (mem_sdiff.mpr ⟨mem_univ _,hq⟩)
    rw [card_product,card_product,card_powerset] at enc
    have h4 := enc.trans (Nat.mul_le_mul (Nat.mul_le_mul smallA smallB)
      (Nat.pow_le_pow_right (by decide : 0 < 2) bound))
    rw [← pow_add, ← pow_add] at h4
    rw [show 2*b+2*(r+g)+1 = b+b+(2*(r+g)+1) by omega]
    exact h4
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Nat.zero_le _

/-- E is a set of directed edges. K is a class alphabet at each endpoint. -/
theorem edgeCount {β γ : Type} [DecidableEq β] [DecidableEq γ]
    (E : Finset β) (K : Finset γ) (S : Finset (Word α))
    (part : β × γ × γ → Finset (Word α))
    (P Q : β → Finset α) (A B : β × γ × γ → Finset (Finset α))
    (r g b : ℕ)
    (cover : ∀ x ∈ S, ∃ e ∈ E, ∃ i ∈ K, ∃ j ∈ K, x ∈ part (e,i,j))
    (sizes : ∀ k ∈ E ×ˢ (K ×ˢ K), (A k).card ≤ 2^b ∧ (B k).card ≤ 2^b)
    (paths : ∀ k ∈ E ×ˢ (K ×ˢ K), ∀ x ∈ part k,
       bits (P k.1) x ∈ A k ∧ bits (univ \ Q k.1) x ∈ B k ∧
       ∃ I J : Finset α, (I \ P k.1).card ≤ r+g ∧
         (J \ I).card ≤ 1 ∧ (Q k.1 \ J).card ≤ r+g) :
    S.card ≤ E.card * K.card^2 * 2^(2*b+2*(r+g)+1) := by
  let D := E ×ˢ (K ×ˢ K)
  have sub : S ⊆ D.biUnion part := by
    intro x hx
    obtain ⟨e,he,i,hi,j,hj,h⟩ := cover x hx
    exact mem_biUnion.mpr ⟨(e,i,j),mem_product.mpr ⟨he,mem_product.mpr ⟨hi,hj⟩⟩,h⟩
  calc
    S.card ≤ ∑ k ∈ D, (part k).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _k ∈ D, 2^(2*b+2*(r+g)+1) := by
      apply sum_le_sum
      intro k hk
      exact blockCode (part k) _ _ (A k) (B k) r g b
        (sizes k hk).1 (sizes k hk).2 (paths k hk)
    _ = _ := by rw [sum_const_nat (fun _ _ => rfl)]; simp [D, sq]

#print axioms recognize
#print axioms blockCode
#print axioms edgeCount
end CutBounds
