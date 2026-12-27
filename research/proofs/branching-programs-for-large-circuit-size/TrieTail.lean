import WalkGraph
import Trie

namespace CutBounds.Ordered
open Finset
set_option autoImplicit false
variable {N : ℕ} {β : Type} [AddCommGroup β] [DecidableEq β] [Fintype β]
open State
variable (P : Plan N β)
variable {cap : ℕ} (l : Legal (machine P) cap) (x : Bits N)

theorem winLeaf (t : Bool) : wins l x (sink t) ↔ t = true := by
  rw [winHalt l x (v := sink t) (leafMem P t) rfl]
  simp [machine]

theorem winTail (i : Fin N) (f : MapAt N β) (m : f ∈ pool P) (h : β) :
    wins l x (tail i f h) ↔ ResidualWalk x f i.val h := by
  rw [winAsk l x (v := tail i f h) (tailMem P i m h) (go := roll i f h) (i := i) rfl,
      walkValue x f i.isLt.le,peelSuffix x f i,← sub_sub]
  unfold roll
  dsimp only
  split
  next lt =>
    rw [winTail ⟨i.val+1,lt⟩ f m,walkValue x f lt.le]
  next ge =>
    have eq : i.val+1 = N := by omega
    have a (k : Fin N) : afterCut N x k = false := by simp [afterCut,k.isLt]
    rw [winLeaf,eq]
    simp [weigh,a]
termination_by N - i.val

theorem winList (i : Fin N)
    (mem : stem i (forbiddenAt P.Y i.val x) ∈ vertices P)
    (light : forbiddenAt P.Y i.val x ∉ heavy P.Y P.b i)
    (b : P.b ≠ 0) :
    wins l x (stem i (forbiddenAt P.Y i.val x)) ↔
      ∃ f ∈ P.maps i, ∃ h : β, h ∉ blocked P.Y i.val x f ∧ ResidualWalk x f i.val h := by
  have eq : (machine P).cmd (stem i (forbiddenAt P.Y i.val x)) =
      .pick (startSet P i (forbiddenAt P.Y i.val x)) := by simp [machine,moves,light,b]
  rw [winPick l x mem eq]
  constructor
  · rintro ⟨u,m,w⟩
    rcases mem_insert.mp m with rfl|m
    · exact False.elim (Bool.false_ne_true ((winLeaf P l x _).mp w))
    obtain ⟨f,hf,t⟩ := mem_biUnion.mp m
    obtain ⟨h,a,rfl⟩ := mem_image.mp t
    exact ⟨f,hf,h,(mem_filter.mp a).2,(winTail P l x i f
      (mem_biUnion.mpr ⟨i,mem_univ _,hf⟩) h).mp w⟩
  · rintro ⟨f,m,h,a,t⟩
    exact ⟨tail i f h,mem_insert_of_mem (mem_biUnion.mpr ⟨f,m,
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ h,a⟩)⟩),
      (winTail P l x i f (mem_biUnion.mpr ⟨i,mem_univ _,m⟩) h).mpr t⟩

#print axioms winLeaf
#print axioms winTail
#print axioms winList
end CutBounds.Ordered
