import TotalRecovery
namespace Avoidance.Single
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast PowerSeries
noncomputable section

def mark (n : ℕ) (v : Word) : Word :=
  true :: true :: (List.replicate (n+1) false ++ v)
def plain (n : ℕ) := mark (n+2) []
def penult (n : ℕ) := mark n [true,false]
def lastOne (n : ℕ) := mark (n+1) [true]

theorem plain_ne (n : ℕ) : plain n ≠ penult n ∧ plain n ≠ lastOne n := by
  have a := shorter_run false (n+1) (n+2+1) (by omega) [false] []
  have b := shorter_run false (n+1+1) (n+2+1) (by omega) [] []
  simp only [Bool.not_false,List.append_nil] at a b
  simp only [ne_eq,plain,penult,lastOne,mark,List.cons.injEq,true_and,List.append_nil]
  constructor
  · intro e
    exact a (by rw [e])
  · intro e
    exact b (by rw [e])

def quiet (n : ℕ) : Dict (n+4) :=
  ⟨plain n,penult n,by simp [plain,mark],by simp [penult,mark],(plain_ne n).1⟩
def lastHit (n : ℕ) : Dict (n+4) :=
  ⟨plain n,lastOne n,by simp [plain,mark],by simp [lastOne,mark],(plain_ne n).2⟩

theorem mark_strip (n : ℕ) (w v : Word) :
    corr (mark n w) (true::true::v) =
      Avoidance.Overlap.C (mark n w) (true::true::v) + Z^(n+3) * corr w (true::true::v) := by
  have clear : Avoidance.Overlap.C (true::(List.replicate (n+1) false ++ w)) (true::true::v) = 0 := by
    simp [Avoidance.Overlap.C,flag,indicator,List.replicate_succ]
  have eq := corr_opposite (n+1) false w (true::v)
  simp only [Bool.not_false] at eq
  unfold mark
  rw [corr,corr,clear,eq]
  rw [pow_succ Z (n+2),pow_succ Z (n+1)]
  ring

theorem correct (p q : Word) (len : p.length = q.length) :
    Avoidance.Overlap.C p q = if p = q then 1 else 0 := by
  by_cases eq : p=q
  · simp [Avoidance.Overlap.C,flag,indicator,eq]
  · have e : ¬p <+: q := fun h => eq (h.eq_of_length len)
    simp [Avoidance.Overlap.C,flag,indicator,e,eq]

theorem totals_last (n : ℕ) :
    Pop (quiet n) = 2 ∧ Pop (lastHit n) = 2 + 2*Z^(n+4) := by
  have a (v : Word) :
      corr (plain n) (true::true::v) = Avoidance.Overlap.C (plain n) (true::true::v) := by
    rw [plain,mark_strip,corr,mul_zero,add_zero]
  have b (v : Word) :
      corr (penult n) (true::true::v) = Avoidance.Overlap.C (penult n) (true::true::v) := by
    rw [penult,mark_strip]
    simp [corr,Avoidance.Overlap.C,flag,indicator]
  have c (v : Word) :
      corr (lastOne n) (true::true::v) =
      Avoidance.Overlap.C (lastOne n) (true::true::v) + Z^(n+4) := by
    rw [lastOne,mark_strip]
    simp [corr,Avoidance.Overlap.C,flag,indicator]
  have l : (plain n).length = (penult n).length := by simp [plain,penult,mark]
  have m : (plain n).length = (lastOne n).length := by simp [plain,lastOne,mark]
  have nl := (plain_ne n).1
  have nm := (plain_ne n).2
  simp only [Pop,quiet,lastHit,Contrast.a,Contrast.b,Contrast.c,d,plain,penult,lastOne,mark]
    at a b c l m nl nm ⊢
  constructor
  · rw [a,a,b,b,correct _ _ rfl,correct _ _ l,correct _ _ l.symm,correct _ _ rfl]
    simp only [↓reduceIte,if_neg nl,if_neg (Ne.symm nl)]
    ring
  · rw [a,a,c,c,correct _ _ rfl,correct _ _ m,correct _ _ m.symm,correct _ _ rfl]
    simp only [↓reduceIte,if_neg nm,if_neg (Ne.symm nm)]
    ring

#print axioms totals_last
end
end Avoidance.Single
