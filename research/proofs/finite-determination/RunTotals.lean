import HiddenTotals
namespace Avoidance.Single
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast PowerSeries
noncomputable section

def run (n : ℕ) (w : Word) : Word := List.replicate n false ++ true :: w

theorem run_prefix (n k : ℕ) (w v : Word) :
    run n w <+: run k v ↔ n = k ∧ w <+: v := by
  induction n generalizing k with
  | zero => cases k <;> simp [run,List.replicate_succ]
  | succ n ih =>
    cases k with
    | zero => simp [run,List.replicate_succ]
    | succ k =>
      change (false :: run n w <+: false :: run k v) ↔ _
      simpa using ih k

/-- Exactly one possible offset in the first run. This includes empty
    runs of zeroes, so consecutive ones require no separate convention. -/
theorem run_corr (n k : ℕ) (w v : Word) :
    corr (run n w) (run k v) =
      (if k ≤ n ∧ w <+: v then Z^(n-k) else 0) + Z^(n+1) * corr w (run k v) := by
  induction n with
  | zero =>
    change corr (true :: w) (run k v) = _
    rw [corr]
    change Avoidance.Overlap.C (run 0 w) (run k v) + _ = _
    simp only [Avoidance.Overlap.C,flag,indicator,run_prefix]
    by_cases z : k=0 <;> by_cases e : w <+: v <;> simp [z,e]
    omega
  | succ n ih =>
    change corr (false :: run n w) (run k v) = _
    rw [corr,ih]
    change Avoidance.Overlap.C (run (n+1) w) (run k v) + _ = _
    simp only [Avoidance.Overlap.C,flag,indicator,run_prefix]
    by_cases e : w <+: v
    · by_cases le : k ≤ n
      · have l : k ≤ n+1 := by omega
        have ne : n+1 ≠ k := by omega
        simp only [e,le,l,ne,true_and,false_and,↓reduceIte,map_zero,
          show n+1-k=n-k+1 by omega,pow_succ Z (n-k),pow_succ Z (n+1)]
        ring
      · by_cases eq : k=n+1
        · subst k
          simp [e,pow_succ]; ring
        · have big : ¬ k ≤ n+1 := by omega
          have ne : n+1 ≠ k := Ne.symm eq
          simp [e,le,big,ne,pow_succ]; ring
    · simp [e,pow_succ]; ring

def lone (h s : ℕ) := run (2*h+s) []
def spaced (h s : ℕ) := run s (run (h-1) (run (h-1) []))
def middle (h s : ℕ) := run (h+s-1) (run 0 (run (h-1) []))
def finalTwo (h s : ℕ) := run s (run (2*h-2) (run 0 []))

variable {h s : ℕ}

theorem pair_left (p : 1 ≤ s) (q : s < h) :
    let x := Z^h
    corr (lone h s) (lone h s) = 1 ∧ corr (lone h s) (spaced h s) = x^2 ∧
    corr (spaced h s) (lone h s) = 0 ∧ corr (spaced h s) (spaced h s) = 1+x+x^2 := by
  have b : h ≠ 0 := by omega
  have c : ¬ 2*h+s ≤ h-1 := by omega
  have e : s ≤ h-1 := by omega
  have f : s+1+(h-1-s) = h := by omega
  have g : h-1+1=h := by omega
  simp only [lone,spaced,run_corr,run_prefix]
  simp [corr,b,c,e,g]
  rw [mul_comm 2 h,pow_mul]
  rw [show Z^(s+1)*(Z^(h-1-s)+Z^h*Z^(h-1-s)) = Z^h+(Z^h)^2 by
    rw [mul_add,← pow_add,f,mul_left_comm,← pow_add,f,pow_two]]
  ring
  simp

theorem pair_right (p : 1 ≤ s) (q : s < h) :
    let x := Z^h
    corr (middle h s) (middle h s) = 1 ∧ corr (middle h s) (finalTwo h s) = x^2 ∧
    corr (finalTwo h s) (middle h s) = x ∧ corr (finalTwo h s) (finalTwo h s) = 1 := by
  have a : ¬ h+s-1 ≤ 0 := by omega
  have b : ¬ h+s-1 ≤ h-1 := by omega
  have c : ¬ s ≤ 0 := by omega
  have e : s ≤ h-1 := by omega
  have f : ¬ h+s-1 ≤ s := by omega
  have g : h+s-1 ≤ 2*h-2 := by omega
  have l : 0 ≠ 2*h-2 := by omega
  have o : s ≤ h+s-1 := by omega
  simp only [middle,finalTwo,run_corr,run_prefix]
  simp [corr,a,b,c,e,f,g,l,o]
  constructor
  · rw [← pow_succ',← pow_add,← pow_mul]
    congr 1
    omega
  · rw [← pow_add]
    congr 1
    omega

#print axioms pair_left
#print axioms pair_right
end
end Avoidance.Single
