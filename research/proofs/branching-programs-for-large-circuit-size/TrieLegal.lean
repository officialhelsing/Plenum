import Trie

namespace CutBounds.Ordered
open Finset
set_option autoImplicit false
variable {N : ℕ} {β : Type} [AddCommGroup β] [DecidableEq β] [Fintype β]
open State
variable (P : Plan N β)

theorem trieLegal (cap : ℕ) (two : 2 ≤ cap)
    (maps : ∀ i, (P.maps i).card ≤ N+1)
    (budget : P.b ≠ 0 → (N+1)*Fintype.card β + 1 ≤ cap) :
    Legal (machine P) cap := by
  refine ⟨startMem P,leafMem P _,leafMem P _,by simp [machine],by simp [machine],two,rfl,rfl,?_⟩
  intro v hv
  change v ∈ vertices P at hv
  simp only [legalAt,machine]
  cases v with
  | sink t => cases t <;> simp [moves]
  | tail i f h =>
    have m := poolMem P hv
    refine ⟨rfl,fun t => ?_⟩
    unfold roll
    dsimp only
    split
    · exact ⟨tailMem P _ m _,by simp only [height]; omega,by simp [depth]⟩
    · exact ⟨leafMem P _,by simp only [height]; omega,i.isLt⟩
  | stem i A =>
    simp only [moves]
    by_cases active : A ∈ heavy P.Y P.b i
    · rw [if_pos active]
      refine ⟨rfl,fun t => ⟨downMem P active t,?_⟩⟩
      unfold down
      split <;> simp only [height,depth] <;> constructor <;> omega
    rw [if_neg active]
    by_cases zero : P.b = 0
    · rw [if_pos zero]
      exact ⟨rfl,fun _ => ⟨leafMem P _,by simp only [height]; omega,i.isLt⟩⟩
    · rw [if_neg zero]
      refine ⟨insert_nonempty _ _,(pickPrice P maps i A).trans (budget zero),?_⟩
      intro u hu
      rcases mem_insert.mp hu with rfl|ht
      · exact ⟨leafMem P _,by simp only [height]; omega,i.isLt.le⟩
      obtain ⟨f,m,t⟩ := mem_biUnion.mp ht
      obtain ⟨h,_,rfl⟩ := mem_image.mp t
      exact ⟨tailMem P i (mem_biUnion.mpr ⟨i,mem_univ _,m⟩) h,Nat.lt_succ_self _,le_rfl⟩

theorem noGuess (zero : P.b = 0) : fixed (machine P) := by
  intro v _ T
  cases v <;> simp [machine,moves,zero]
  split <;> simp

#print axioms trieLegal
#print axioms noGuess
end CutBounds.Ordered
