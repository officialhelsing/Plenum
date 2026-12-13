import RoutedTags
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Fintype.Sum

namespace SparseAudit.Panels
open Finset Visible ExactRepair RoutedTags Polynomial
open scoped Classical
noncomputable section

variable {A B I F Y : Type} [Fintype A] [Fintype B] [Fintype I]
  [Field F] [Fintype F] [Fintype Y] [Nonempty Y] {Q d t c k H : ℕ}

/-- The constant coefficient gives a free coordinate in each fiber.
    A position in the fiber supplies all higher coefficients. -/
theorem polynomials (addr : Fintype.card I ≤ Fintype.card F * Fintype.card A)
    (digits : Fintype.card A ≤ Fintype.card F ^ d) :
    ∃ (p : I → Polynomial F) (a : I → A), Function.Injective p ∧
      (∀ i, (p i).natDegree ≤ d) ∧
      (∀ e i j, (p i).eval e = (p j).eval e → a i = a j → i=j) := by
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (F × A) by simpa)
  obtain ⟨num⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card A ≤ Fintype.card (Fin d → F) by simpa [Fintype.card_fun])
  let q := fun a => (degreeLTEquiv F d).symm (num a)
  let a := fun i => (enc i).2
  let p := fun i => C (enc i).1 + X * (q (a i)).val
  have se (e : F) (i j) (he : (p i).eval e = (p j).eval e) (hs : a i = a j) : i=j := by
    have eq : (enc i).1=(enc j).1 := by simpa [p,hs] using he
    exact enc.injective (Prod.ext eq hs)
  refine ⟨p,a,?_,?_,se⟩
  · intro i j h
    have hz : (p i).eval 0 = (p j).eval 0 := by rw [h]
    have hc : (enc i).1 = (enc j).1 := by simpa [p] using hz
    apply se 0 i j hz
    apply num.injective
    apply (degreeLTEquiv F d).symm.injective
    apply Subtype.ext
    unfold p at h
    rw [hc] at h
    exact mul_left_cancel₀ X_ne_zero (add_left_cancel h)
  · intro i
    apply (natDegree_add_le _ _).trans
    apply max_le
    · simp
    · by_cases zero : (q (a i)).val = 0
      · simp [zero]
      have small := (natDegree_lt_iff_degree_lt zero).mpr (mem_degreeLT.mp (q (a i)).property)
      apply natDegree_mul_le.trans
      rw [natDegree_X]
      omega

theorem reindex (e : B ≃ A) (family : Family A Q H) : Family B Q H := by
  obtain ⟨S,ne,size,ed⟩ := family
  letI : Nonempty S := ne.to_subtype
  let read := fun x : ↥S => x.val ∘ e
  have inj : Function.Injective read := by
    intro x y h
    apply Subtype.ext
    funext a
    obtain ⟨b,rfl⟩ := e.surjective a
    exact congrFun h b
  refine expose read inj (by simpa using size) ?_
  intro P small i hi
  let B' := P.map e.toEmbedding
  obtain ⟨g,inv,legal⟩ := ed B' (by simpa [B'] using small) (e i)
    (mem_map.mpr ⟨i,hi,rfl⟩)
  refine ⟨g,inv,fun x => ?_⟩
  obtain ⟨flip,fix,dd⟩ := legal x
  refine ⟨flip,fun j hj hji => fix (e j) (mem_map.mpr ⟨j,hj,rfl⟩)
    (fun eq => hji (e.injective eq)),?_⟩
  unfold distance
  rw [show (∑ j, if read x j = read (g x) j then (0:ℕ) else 1) =
      distance x.val (g x).val from
      e.sum_comp (fun j => if x.val j=(g x).val j then (0:ℕ) else 1)]
  exact dd

/-- All field points can be used since the space bound pays for every
    point and every value. No choice of evaluation subset is needed. -/
theorem full_panel (F : Type) [Fintype F] [Field F]
    (addr : Q*Q ≤ Fintype.card F * Fintype.card A)
    (digits : Fintype.card A ≤ Fintype.card F ^ d)
    (space : (Q-1)*d < Fintype.card F * t)
    (tags : 8*Q*(Fintype.card F * Fintype.card F) ≤ Q*Q)
    (u : Y → Bits A) (ed : LocalEdits u t c)
    (labels : Fintype.card Y ≤ 2^k) (room : c+k ≤ Q) (roomTag : 1+k ≤ Q) :
    Family (Fin (Q*Q)) Q (8*Q*(Fintype.card F * Fintype.card F)) := by
  let R := Fintype.card F * Fintype.card F
  let I := Fin (Q*Q - 8*Q*R)
  have dim : Fintype.card I ≤ Fintype.card F * Fintype.card A := by
    unfold I
    rw [Fintype.card_fin]
    exact (Nat.sub_le _ _).trans addr
  obtain ⟨p,a,inj,deg,sep⟩ := polynomials dim digits
  have collide (i j : I) (ne : i ≠ j) :
      (univ.filter (fun e : F => (p i).eval e = (p j).eval e)).card ≤ d :=
    Rescale.evaluation_collisions univ _ _ (fun h => ne (inj h)) (deg i) (deg j)
  have law := assemble (fun e i => (p i).eval e) (fun _ => a) sep collide space u ed labels room roomTag
  rw [Fintype.card_prod] at law
  have eq : Fintype.card (Fin (Q*Q)) =
      Fintype.card (Address I (F × F) (Fin (8*Q))) := by
    simp only [Address,I,R,Fintype.card_fin,Fintype.card_sum,Fintype.card_prod]
    rw [mul_comm (Fintype.card F * Fintype.card F) (8*Q),Nat.sub_add_cancel tags]
  exact reindex (Fintype.equivOfCardEq eq) law

#print axioms polynomials
#print axioms reindex
#print axioms full_panel
end
end SparseAudit.Panels

