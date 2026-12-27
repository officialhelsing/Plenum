import Savings
import WireAddress

namespace CutBounds
open Finset
set_option autoImplicit false
noncomputable section

/-- Finite, normalized version of the lookup obligation. The overhead H
is denominated in bits. Each lookup is a circuit on the primary inputs. -/
def lookupBudget (full : Bool) (n t : ℕ) (a H : ℝ) :=
  ∀ (m : ℕ), m ≤ t → ∀ (f : ℕ → Bool) (p : ℝ), 1/4 ≤ p → p ≤ 3/4 →
  ∃ (k : ℕ) (U : Set (Wire (Addr n))), Net full (primary full n) k U ∧
    outputAt n m f ∈ U ∧ (k:ℝ)*a ≤ lengthBits m f p + H

variable {full : Bool} {n t M s : ℕ} {a H T : ℝ}

theorem assemblyCost (look : lookupBudget full n t a H) (ht : t ≤ 2^n)
    (ha : 0 < a) (c : ℕ) (router : routed full n t c M)
    (x : LetterSet) (p : ℝ) (lo : 1/4 ≤ p) (hi : p ≤ 3/4)
    (cheap : listCost t c x p + 2*H + (M+6:ℝ)*a ≤ s*a) :
    realizable full n s (outputAt n t (atBit x)) := by
  have hm := halves t c
  obtain ⟨i,A,l,u,r⟩ := look _ (Nat.sub_le t (rightCount t c)) (keepBits t c x)
    (1/2) (by norm_num) (by norm_num)
  obtain ⟨j,B,e,v,q⟩ := look (rightCount t c) (by omega) (xorBits c x) p lo hi
  obtain ⟨k,U,d,w,b⟩ := composeLookups ht x router l u e v
  refine ⟨k,U,d,w,le_trans b ?_⟩
  have h : ((M:ℝ)+i+j+6)*a ≤ s*a := by
    unfold listCost at cheap
    linarith
  exact_mod_cast le_of_mul_le_mul_right h ha

theorem flatOfHard (look : lookupBudget full n t a H)
    (routing : ∀ c ∈ range (2*t), routed full n t c M)
    (ht : 0 < t) (size : t ≤ 2^n) (lo : 0 ≤ T) (hi : T ≤ t) (ha : 0 < a)
    (room : t - saved t T + 2*H + (M+6:ℝ)*a ≤ s*a) (x : Word (Fin t))
    (hard : ¬ realizable full n s (whole n t x)) : Flat t (2*T+1) x := by
  intro c hc
  by_contra bad
  obtain ⟨p,_,l,u,h,_⟩ := compressTable ht lo hi _ c bad
  apply hard
  rw [←embedWord]
  exact assemblyCost look size ha c (routing c hc) _ p l u (by linarith)

#print axioms assemblyCost
#print axioms flatOfHard
end
end CutBounds

