import Tier
import LowerRange

namespace CutBounds.Ordered
open Finset
set_option autoImplicit false
open Filter Topology
variable {n s Δ : ℕ}

theorem tierCost (large : 4 ≤ n) (ok : admissible n s) (two : 2 ≤ Δ) :
    ((descriptionBits n s - tier n (descriptionBits n s) Δ + 3*n+4 : ℕ) : ℝ) ≤
      max (mainTerm s/2) (mainTerm s - binaryLog Δ) + 32*s := by
  obtain ⟨sp,np,_,a⟩ := sizeScale ok.1 ok.2.1 ok.2.2
  have c := (codeLength large ok.2.1 a).2
  have c' : (descriptionBits n s:ℝ) ≤ mainTerm s + 14*s := by
    unfold mainTerm
    linarith
  have np' : (n:ℝ) ≤ s := by exact_mod_cast np
  have lp : (4:ℝ) ≤ n := by exact_mod_cast large
  have z : 0 < (Δ:ℝ) := by exact_mod_cast (show 0 < Δ by omega)
  have less : (Δ:ℝ) ≤ (2:ℝ)^(Nat.log 2 Δ + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) Δ).le
  have d := binaryMono z less
  rw [binaryPower,Nat.cast_add,Nat.cast_one] at d
  let B := descriptionBits n s
  let u := B - tier n B Δ + 3*n+4
  rcases le_total (B/2) (Nat.log 2 Δ - (n+3)) with h|h
  · have m : 2*u ≤ B+6*n+9 := by unfold u tier; omega
    have mr : 2*(u:ℝ) ≤ (B:ℝ)+6*n+9 := by exact_mod_cast m
    change (u:ℝ) ≤ _
    change (B:ℝ) ≤ _ at c'
    linarith [le_max_left (mainTerm s/2) (mainTerm s-binaryLog Δ)]
  · have m : u + Nat.log 2 Δ ≤ B+4*n+7 := by unfold u tier; omega
    have mr : (u:ℝ) + Nat.log 2 Δ ≤ (B:ℝ)+4*n+7 := by exact_mod_cast m
    change (u:ℝ) ≤ _
    change (B:ℝ) ≤ _ at c'
    linarith [le_max_right (mainTerm s/2) (mainTerm s-binaryLog Δ)]

theorem plainCost (large : 4 ≤ n) (ok : admissible n s) :
    ((descriptionBits n s + 3*n+5 : ℕ) : ℝ) ≤ mainTerm s + 32*s := by
  obtain ⟨_,np,_,a⟩ := sizeScale ok.1 ok.2.1 ok.2.2
  have c := (codeLength large ok.2.1 a).2
  have np' : (n:ℝ) ≤ s := by exact_mod_cast np
  have lp : (4:ℝ) ≤ n := by exact_mod_cast large
  unfold mainTerm
  push_cast
  linarith

theorem overhead {n s : ℕ → ℕ} (inf : Tendsto n atTop atTop)
    (valid : ∀ᶠ i in atTop, admissible (n i) (s i)) :
    Tendsto (fun i => 32*(s i:ℝ)/mainTerm (s i)) atTop (𝓝 0) := by
  have infS := growingThreshold inf valid
  have lim : Tendsto (fun i => 32/scaleOf (s i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (growingScale infS)
  apply lim.congr'
  filter_upwards [infS.eventually (eventually_gt_atTop 0)] with i pos
  have sp : (s i:ℝ) ≠ 0 := by positivity
  rw [mainTerm,mul_comm (32:ℝ)]
  exact (mul_div_mul_left _ _ sp).symm

#print axioms tierCost
#print axioms plainCost
#print axioms overhead
end CutBounds.Ordered
