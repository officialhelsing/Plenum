import NatBus

namespace CutBounds
open Finset
set_option autoImplicit false
noncomputable section

variable {n p w : ℕ} {full : Bool} {U : Set (Wire (Addr n))}

theorem shiftDown (d : Net full (primary full n) p U)
    (narrow : 2^n < 2^w) (k : ℕ) (small : k < 2^w) :
    ∃ V, Net full (primary full n) (p+60*w+4) V ∧ U ⊆ V ∧
      ready V (digits w (fun i => i.val-k)) ∧ (fun i => decide (i.val < k)) ∈ V :=
  naturalSub d primaryConst (liftBus (retain d) addrInput)
    (liftBus (retain d) (constBus primaryConst k))
    (fun i => lt_trans i.isLt narrow) (fun _ => small)

theorem shiftFlip (d : Net full (primary full n) p U)
    (narrow : 2^n < 2^w) (k : ℕ) (small : k < 2^w) :
    ∃ V, Net full (primary full n) (p+60*w+4) V ∧ U ⊆ V ∧
      ready V (digits w (fun i => k-i.val)) := by
  obtain ⟨V,e,s,r,_⟩ := naturalSub d primaryConst (liftBus (retain d) (constBus primaryConst k))
    (liftBus (retain d) addrInput) (fun _ => small) (fun i => lt_trans i.isLt narrow)
  exact ⟨V,e,s,r⟩

theorem rangeLogic (d : Net full (primary full n) p U) (t c : ℕ)
    (l : (fun i => decide (i.val < firstRight c)) ∈ U)
    (h : (fun i => decide (i.val < firstRight c + rightCount t c)) ∈ U) :
    ∃ V, Net full (primary full n) (p+12) V ∧ U ⊆ V ∧ useFlag n t c ∈ V := by
  have eq : useFlag n t c = fun i =>
      (!decide (i.val < firstRight c)) && decide (i.val < firstRight c + rightCount t c) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [useFlag,decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true',
      decide_eq_false_iff_not,Nat.not_lt]
    rfl
  rw [eq]
  exact anyTwo d primaryConst l h (fun a b => (!a) && b)

theorem selectLogic (d : Net full (primary full n) p U) (t c : ℕ)
    (l : (fun i => decide (i.val < firstRight c)) ∈ U)
    (h : useFlag n t c ∈ U)
    (x : ready U (digits w (fun i => c-i.val)))
    (y : ready U (digits w (fun i => i.val-rightCount t c))) :
    ∃ V, Net full (primary full n) (p+8*w) V ∧ U ⊆ V ∧
      ready V (digits w (fun i => address t c i.val)) := by
  obtain ⟨_,e,s,r⟩ := naturalMux d h x y
  obtain ⟨V,f,q,a⟩ := naturalMux e (s l) (liftBus (retain e) addrInput) r
  rw [show p+8*w = p+4*w+4*w by omega]
  refine ⟨V,f,s.trans q,?_⟩
  simpa only [useFlag,decide_eq_true_eq,address] using a

def routePrice (n : ℕ) := 316*n+648

theorem realRouter (full : Bool) {n t c : ℕ} (size : t ≤ 2^n) (hc : c < 2*t) :
    routed full n t c (routePrice n) := by
  let w := n+2
  have eq : 2^w = (2^n)*4 := by unfold w; rw [pow_add]; rfl
  have narrow : 2^n < 2^w := by omega
  have l : firstRight c ≤ t := by unfold firstRight; omega
  have r : firstRight c + rightCount t c ≤ t := by unfold rightCount; omega
  have d : Net full (primary full n) 0 (primary full n) := .start
  obtain ⟨_,d1,_,_,inside⟩ := shiftDown d narrow t (by omega)
  obtain ⟨_,d2,s2,second,low⟩ := shiftDown d1 narrow (firstRight c) (by omega)
  obtain ⟨_,d3,s3,_,high⟩ := shiftDown d2 narrow (firstRight c + rightCount t c) (by omega)
  obtain ⟨_,d4,s4,flag⟩ := rangeLogic d3 t c (s3 low) high
  obtain ⟨_,d5,s5,down,_⟩ := shiftDown d4 narrow (rightCount t c) (by omega)
  obtain ⟨_,d6,s6,flip⟩ := shiftFlip d5 narrow c (by omega)
  have sub := ((s3.trans s4).trans s5).trans s6
  obtain ⟨_,d7,s7,first⟩ := selectLogic d6 t c (sub low) (s6 (s5 flag)) flip (liftBus s6 down)
  obtain ⟨_,d8,s8,a⟩ := ports d7 (by unfold w; omega) first
  obtain ⟨V,d9,s9,b⟩ := ports d8 (by unfold w; omega)
    (liftBus ((sub.trans s7).trans s8) second)
  have tail := ((s7.trans s8).trans s9)
  refine ⟨_,V,d9,?_,tail (sub (s2 inside)),tail (s6 (s5 flag)),fun z h => s9 (a z h),b⟩
  unfold routePrice w
  omega

#print axioms shiftDown
#print axioms shiftFlip
#print axioms rangeLogic
#print axioms selectLogic
#print axioms realRouter
end
end CutBounds

