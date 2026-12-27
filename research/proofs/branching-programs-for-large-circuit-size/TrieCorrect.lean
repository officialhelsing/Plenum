import TrieLegal
import TrieTail

namespace CutBounds.Ordered
open Finset
set_option autoImplicit false
variable {N : ℕ} {β : Type} [AddCommGroup β] [DecidableEq β] [Fintype β]
open State
variable (P : Plan N β)
variable {cap : ℕ} (l : Legal (machine P) cap) (x : Bits N)

def accurate : Prop := P.b ≠ 0 → ∀ (i : Fin N) (y : Bits N),
    (forbiddenAt P.Y i.val y).card ≤ P.b →
    (y ∉ P.Y ↔ ∃ f ∈ P.maps i, ∃ h : β,
      h ∉ blocked P.Y i.val y f ∧ ResidualWalk y f i.val h)

theorem winStem (good : accurate P) (i : Fin N)
    (mem : stem i (forbiddenAt P.Y i.val x) ∈ vertices P) :
    wins l x (stem i (forbiddenAt P.Y i.val x)) ↔ x ∉ P.Y := by
  by_cases big : forbiddenAt P.Y i.val x ∈ heavy P.Y P.b i
  · have eq : (machine P).cmd (stem i (forbiddenAt P.Y i.val x)) =
        .ask i (down i (forbiddenAt P.Y i.val x)) := by simp [machine,moves,big]
    rw [winAsk l x mem eq]
    have child := downMem P big (x i)
    unfold down at child ⊢
    rw [narrowNext] at child ⊢
    split
    next lt =>
      rw [dif_pos lt] at child
      exact winStem good ⟨i.val+1,lt⟩ child
    next ge =>
      have e : i.val+1 = N := by omega
      rw [winLeaf]
      simp [e,finalBag]
  have small := lightBag big
  by_cases z : P.b = 0
  · have eq : (machine P).cmd (stem i (forbiddenAt P.Y i.val x)) =
        .ask i (fun _ => sink true) := by simp only [machine,moves,if_neg big,if_pos z]
    have ok : x ∉ P.Y := by
      intro m
      have a : x ∈ forbiddenAt P.Y i.val x := mem_filter.mpr ⟨m,fun _ _ => rfl⟩
      have p := card_pos.mpr (show (forbiddenAt P.Y i.val x).Nonempty from ⟨_,a⟩)
      omega
    rw [winAsk l x mem eq,winLeaf]
    exact iff_of_true rfl ok
  exact (winList P l x i mem big z).trans (good z i x small).symm
termination_by N - i.val

theorem correct (good : accurate P) : Accepts (program l) x ↔ x ∉ P.Y := by
  change wins l x (stem ⟨0,P.pos⟩ P.Y) ↔ _
  have start : stem ⟨0,P.pos⟩ (forbiddenAt P.Y 0 x) ∈ vertices P := by
    rw [initialBag]
    exact startMem P
  have a := winStem P l x good ⟨0,P.pos⟩ start
  simpa only [initialBag] using a

theorem selectMaps (pos : 0 < N) (Y : Bag N) (b : ℕ)
    (size : 2*b ≤ Fintype.card β) :
    ∃ S : Fin N → Finset (MapAt N β),
      (∀ i, (S i).card ≤ N+1) ∧ accurate ⟨pos,Y,b,S⟩ := by
  choose S price valid using fun i : Fin N => suffixWalks β Y i.isLt.le
  refine ⟨S,price,?_⟩
  intro _ i y h
  exact valid i y ((Nat.mul_le_mul_left _ h).trans size)

#print axioms winStem
#print axioms correct
#print axioms selectMaps
end CutBounds.Ordered
