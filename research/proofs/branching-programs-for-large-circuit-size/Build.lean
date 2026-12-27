import Tier
import GraphPrice
import Dual

namespace CutBounds.Ordered
open Finset
set_option autoImplicit false
variable {n B Δ : ℕ}

theorem makePlan {N : ℕ} (β : Type) [AddCommGroup β] [Fintype β] [DecidableEq β]
    (Y : Bag N) (pos : 0 < N) (b : ℕ) (size : 2*b ≤ Fintype.card β)
    (two : 2 ≤ Δ) (cap : b ≠ 0 → (N+1)*Fintype.card β+1 ≤ Δ) :
    ∃ (V : Type) (_ : DecidableEq V) (D : Graph N V) (l : Legal D Δ),
      D.root ≠ D.no ∧ (Δ = 2 → fixed D) ∧
      (∀ x, Accepts (program l) x ↔ x ∉ Y) ∧
      D.nodes.card ≤ 3 + N*(Y.card / (b+1) * 2) + N*(N*(N+1)*Fintype.card β) := by
  obtain ⟨S,sm,good⟩ := selectMaps pos Y b size
  let P : Plan N β := ⟨pos,Y,b,S⟩
  have l := trieLegal P Δ two sm cap
  refine ⟨State N β,inferInstance,machine P,l,?_,?_,fun x => correct P l x good,vertexPrice P sm⟩
  · simp [machine]
  · intro eq
    apply noGuess
    by_contra ne
    have h := cap ne
    have lo : 0 < Fintype.card β := Fintype.card_pos
    have e := Nat.mul_le_mul (show 2 ≤ N+1 by omega) lo
    omega

theorem build (Y : Bag (2^n)) (m : Y.card ≤ 2^B) (two : 2 ≤ Δ) :
    ∃ (V : Type) (_ : DecidableEq V) (D : Graph (2^n) V) (l : Legal D Δ),
      D.root ≠ D.no ∧ (Δ = 2 → fixed D) ∧
      (∀ x, Accepts (program l) x ↔ x ∉ Y) ∧
      D.nodes.card ≤ 2^(B-tier n B Δ+3*n+4) := by
  let t := tier n B Δ
  let b := 2^t-1
  have pos : 0 < (2:ℕ)^n := by positivity
  have size : 2*b ≤ Fintype.card (VectorAt t) := by
    rw [vectorCard,pow_succ]
    unfold b
    omega
  have cap : b ≠ 0 → (2^n+1)*Fintype.card (VectorAt t)+1 ≤ Δ := by
    rw [vectorCard]
    exact tierCap two
  obtain ⟨V,inst,D,l,ne,fixedAt,ok,w⟩ := makePlan (VectorAt t) Y pos b size two cap
  refine ⟨V,inst,D,l,ne,fixedAt,ok,w.trans ?_⟩
  rw [vectorCard]
  exact tierPrice m (min_le_left _ _)

theorem binaryBuild (Y : Bag (2^n)) (m : Y.card ≤ 2^B) (large : Bool) :
    ∃ (V : Type) (_ : DecidableEq V) (D : Graph (2^n) V) (l : Legal D 2),
      D.root ≠ D.no ∧ fixed D ∧ (∀ x, Accepts (program l) x ↔ if large then x ∉ Y else x ∈ Y) ∧
      D.nodes.card ≤ 2^(B+3*n+4) ∧ (program l).edges.card ≤ 2^(B+3*n+5) := by
  obtain ⟨V,inst,D,l,ne,fix,ok,price⟩ := build Y m (le_refl 2)
  have w : D.nodes.card ≤ 2^(B+3*n+4) :=
    price.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have e : (program l).edges.card ≤ 2^(B+3*n+5) := by
    rw [show B+3*n+5 = (B+3*n+4)+1 by omega,pow_succ]
    exact (edgePrice l).trans (Nat.mul_le_mul_right 2 w)
  cases large
  · refine ⟨V,inst,dual D,dualLegal l ne,l.initial,fix rfl,?_,w,e⟩
    intro x
    rw [dualAccept l ne (fix rfl),ok]
    simp
  · exact ⟨V,inst,D,l,ne,fix rfl,ok,w,e⟩

#print axioms makePlan
#print axioms build
#print axioms binaryBuild
end CutBounds.Ordered
