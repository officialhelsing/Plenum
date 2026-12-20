import FirstFork

namespace Avoidance.Single
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast PowerSeries
noncomputable section

def block (n : ℕ) (b : Bool) (v : Word) : Word :=
  b :: (List.replicate n false ++ v)

def tailMark (j : ℕ) : Word := block j true []

def allMarks (n j : ℕ) : Word := block n true
  (block n true (block n true (tailMark j)))
def skipThird (n j : ℕ) : Word := block n true
  (block n true (block n false (tailMark j)))
def skipSecond (n j : ℕ) : Word := block n true
  (block n false (block n true (tailMark j)))

theorem block_prefix (n : ℕ) (b c : Bool) (w v : Word) :
    block n b w <+: block n c v ↔ b = c ∧ w <+: v := by
  simp [block]

theorem tail_prefix {n j : ℕ} (le : j ≤ n) (b : Bool) (v : Word) :
    tailMark j <+: block n b v ↔ b = true := by
  cases b with
  | false => simp [tailMark,block]
  | true =>
    simp only [tailMark,block,List.append_nil]
    have h : List.replicate j false <+: List.replicate n false ++ v := by
      refine ⟨List.replicate (n-j) false ++ v,?_⟩
      rw [← List.append_assoc,← List.replicate_add,Nat.add_sub_of_le le]
    simp [h]

theorem corr_block (n : ℕ) (b : Bool) (w v : Word) :
    corr (block n b w) (block n true v) =
      (if block n b w <+: block n true v then 1 else 0) +
        Z^(n+1) * corr w (block n true v) := by
  have e := corr_opposite n false w (List.replicate n false ++ v)
  change corr _ (block n true v) = Z^n * corr w (block n true v) at e
  unfold block at e ⊢
  rw [corr,e,pow_succ]
  simp only [Avoidance.Overlap.C,flag,indicator]
  split <;> simp <;> ring

theorem corr_tail {n j : ℕ} (le : j ≤ n) (v : Word) :
    corr (tailMark j) (block n true v) = 1 := by
  have e := corr_opposite j false [] (List.replicate n false ++ v)
  have h := (tail_prefix le true v).mpr rfl
  unfold tailMark block at h ⊢
  rw [corr]
  change corr _ (true :: _) = _ at e
  rw [e]
  simp only [Avoidance.Overlap.C,flag,indicator,if_pos h,corr,mul_zero,add_zero]
  simp

def leftD (n j : ℕ) : Dict (3*(n+1)+j) :=
  ⟨allMarks n j,skipThird n j,by simp [allMarks,tailMark,block]; omega,
    by simp [skipThird,tailMark,block]; omega,by simp [allMarks,skipThird,block]⟩

def rightD (n j : ℕ) : Dict (3*(n+1)+j) :=
  ⟨skipThird n j,skipSecond n j,by simp [skipThird,tailMark,block]; omega,
    by simp [skipSecond,tailMark,block]; omega,by simp [skipThird,skipSecond,block]⟩

theorem left_entries {n j : ℕ} (le : j ≤ n) :
    let x := Z^(n+1)
    a (leftD n j) = 1+x+x^2+x^3 ∧ b (leftD n j) = x^2+x^3 ∧
    c (leftD n j) = x^3 ∧ d (leftD n j) = 1+x^3 := by
  dsimp only [leftD,a,b,c,d,allMarks,skipThird]
  simp only [corr_block,corr_tail le,block_prefix,tail_prefix le]
  simp; ring; simp

theorem right_entries {n j : ℕ} (le : j ≤ n) :
    let x := Z^(n+1)
    a (rightD n j) = 1+x^3 ∧ b (rightD n j) = x+x^3 ∧
    c (rightD n j) = x^2+x^3 ∧ d (rightD n j) = 1+x^3 := by
  dsimp only [rightD,a,b,c,d,skipThird,skipSecond]
  simp only [corr_block,corr_tail le,block_prefix,tail_prefix le]
  simp; ring; simp

#print axioms left_entries
#print axioms right_entries
end
end Avoidance.Single
