import PeriodFork
namespace Exchange.Fork
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Avoidance.LongDelay Boundary.TwoEnds
noncomputable section
variable {k h i r j t N : ℕ} (u v : Dict k) {B Y : Series}
set_option maxHeartbeats 1100000

theorem period_selector (hk : 0<k) (pre : Shared u v)
    (test : Test k B Y) (sol : fits u B Y) (lo : Low t B) (nz : coeff t B ≠ 0) :
    Identical u v ↔
      (weight u B Y ≠ 0 → t+1<k → (Period u t ↔ Period v t)) := by
  have rel := direction u v hk pre test sol
  constructor
  · intro eq cw small
    have s := rel t
    rw [(all_iff u v hk pre).mp eq,zero_mul] at s
    have e := (mul_eq_zero.mp s).resolve_left (neg_ne_zero.mpr cw)
    rw [map_sub,sub_eq_zero] at e
    have cu := weighted_clear u hk test sol cw
    have cv := weighted_clear v hk test (fit_shared u v pre sol)
      (by rw [← weight_shared u v pre test]; exact cw)
    rw [sign_period u cu (by omega),sign_period v cv (by omega),e]
  · intro same
    by_contra diff
    have cw : weight u B Y ≠ 0 := by
      intro bad
      have e := rel t
      rw [bad,neg_zero,zero_mul] at e
      exact diff ((all_iff u v hk pre).mpr ((mul_eq_zero.mp e.symm).resolve_right nz))
    obtain ⟨h,sp,_,sm,_,_,jump⟩ := identified u v hk pre diff test sol lo nz
    have low : Low t (Contrast.S u-Contrast.S v) := by
      intro i hi
      have e := rel i
      rw [lo i hi,mul_zero] at e
      exact (mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr cw)
    have flip := (first_period u v hk pre diff low jump (by omega)).2
    have eq := same cw (by have := sp.1;omega)
    exact not_iff_self (flip.symm.trans eq)

/-- A period is just a proper suffix of the word that is also a prefix. -/
def Border (u : Dict k) (shift : ℕ) : Prop :=
  u.p.drop shift <+: u.p ∨ u.q.drop shift <+: u.q

theorem literal_period (tk : t≤k) : Period u t ↔ Border u t := by
  unfold Period Border a d
  simp [corr_digit,u.hp,u.hq,Nat.lt_succ_of_le tk]

theorem common_periods (hk : 0<k) (pre : Shared u v)
    (sets : ∀ i, 0<i → i+1<k → (Border u i ↔ Border v i)) : Identical u v := by
  by_contra diff
  obtain ⟨h,r,pos,le,small,_,_,_,lo,jump,_⟩ := half_step u v hk pre diff
  have flip := (first_period u v hk pre diff lo jump (by omega)).2
  rw [literal_period u (by omega),literal_period v (by omega)] at flip
  exact not_iff_self (flip.symm.trans (sets r (by omega) (by omega)))

def SmallSelf (x : Dict k) : Prop := ∀ i, 0<i → i+1<k → ¬ Border x i

-- Self entries of the sharp witnesses, calculated as in Avoidance.Contrast.ShortSharp.
private theorem witnessA (k : Nat) :
    corr (A₁ k) (A₁ k) = 1+Z^(k+3) ∧ corr (A₁ k) (A₂ k) = Z^(k+2) ∧
    corr (A₂ k) (A₁ k) = 0 ∧ corr (A₂ k) (A₂ k) = 1+Z^(k+3) := by
  have aa := corr_same (k+1) false [false]
  have ab := corr_opposite (k+2) false [true,false] (List.replicate (k+1) false ++ [true,true])
  have ba := corr_shorter (k+1) (k+2) (by omega) false [true] [true,false]
  have bb := corr_opposite (k+1) false [true,true] (List.replicate (k+1) false ++ [true,true])
  change corr (A₁ k) (A₁ k) = 1 + Z^(k+2) * corr [true,false] (A₁ k) at aa
  change corr (A₁ k) (A₂ k) = Z^(k+2) * corr [true,false] (A₂ k) at ab
  change corr (List.replicate (k+1) false ++ [true,true]) (A₁ k) =
    Z^(k+1) * corr [true,true] (A₁ k) at ba
  change corr (List.replicate (k+1) false ++ [true,true]) (A₂ k) =
    Z^(k+1) * corr [true,true] (A₂ k) at bb
  have aab : corr [true,false] (A₁ k) = Z := by
    simp [corr,Avoidance.Overlap.C,flag,indicator,A₁,List.replicate_succ]
  have abb : corr [true,false] (A₂ k) = 1 := by
    simp [corr,Avoidance.Overlap.C,flag,indicator,A₂,List.replicate_succ]
  have bab : corr [true,true] (A₁ k) = 0 := by
    simp [corr,Avoidance.Overlap.C,flag,indicator,A₁,List.replicate_succ]
  have bbb : corr [true,true] (A₂ k) = Z := by
    simp [corr,Avoidance.Overlap.C,flag,indicator,A₂,List.replicate_succ]
  refine ⟨?_,by rw [ab,abb,mul_one],?_,?_⟩
  · rw [aa,aab,pow_succ Z (k+2)]
  · change Avoidance.Overlap.C (A₂ k) (A₁ k) + Z * corr _ _ = 0
    have h : Avoidance.Overlap.C (A₂ k) (A₁ k) = 0 :=
      c_false (by simp [A₁,A₂,List.replicate_succ])
    rw [h, ba, bab]; ring
  · change Avoidance.Overlap.C (A₂ k) (A₂ k) + Z * corr _ _ = _
    rw [c_true (List.prefix_refl _),bb,bbb,pow_succ Z (k+2),pow_succ Z (k+1)]
    ring

private theorem witnessB (k : Nat) :
    corr (B₁ k) (B₁ k) = 1 ∧ corr (B₁ k) (B₂ k) = Z^(k+3) ∧
    corr (B₂ k) (B₁ k) = Z^(k+2)+Z^(k+3) ∧ corr (B₂ k) (B₂ k) = 1 := by
  have aa := corr_same (k+2) false []
  have bb := corr_same (k+1) true [false]
  change corr (B₁ k) (B₁ k) = 1 + Z^(k+3) * corr [true] (B₁ k) at aa
  change corr (B₂ k) (B₂ k) = 1 + Z^(k+2) * corr [false,false] (B₂ k) at bb
  have ab : corr (B₁ k) (B₂ k) = Z^(k+3) * corr [true] (B₂ k) := by
    unfold B₁ B₂
    exact corr_opposite _ false _ (List.replicate (k+1) true ++ [false,false])
  have ba : corr (B₂ k) (B₁ k) = Z^(k+2) * corr [false,false] (B₁ k) := by
    unfold B₁ B₂
    exact corr_opposite _ true _ (List.replicate (k+2) false ++ [true])
  have h₁ : corr [true] (B₁ k) = 0 := by
    simp [corr,Avoidance.Overlap.C,flag,indicator,B₁,List.replicate_succ]
  have h₂ : corr [true] (B₂ k) = 1 := by
    simp [corr,Avoidance.Overlap.C,flag,indicator,B₂,List.replicate_succ]
  have h₃ : corr [false,false] (B₁ k) = 1+Z := by
    simp [corr,Avoidance.Overlap.C,flag,indicator,B₁,List.replicate_succ]
  have h₄ : corr [false,false] (B₂ k) = 0 := by
    simp [corr,Avoidance.Overlap.C,flag,indicator,B₂,List.replicate_succ]
  rw [aa,ab,ba,bb,h₁,h₂,h₃,h₄,pow_succ Z (k+2)]
  simp [mul_add]



theorem small_sharp (j : ℕ) :
    (∀ x y : Dict (j+3), SmallSelf x → SmallSelf y →
      (∀ n ≤ 4*j+11, A x n = A y n) → ∀ n, A x n = A y n) ∧
    (∃ x y : Dict (j+3), SmallSelf x ∧ SmallSelf y ∧
      (∀ n < 4*j+11, A x n = A y n) ∧ A y (4*j+11) = A x (4*j+11) + 1) := by
  constructor
  · intro x y sx sy eq
    exact common_periods x y (by omega) (fun n hn => eq n (by omega))
      (fun i p h => iff_of_false (sx i p h) (sy i p h))
  · obtain ⟨aa,_,_,bb⟩ := witnessA j
    obtain ⟨cc,_,_,dd⟩ := witnessB j
    refine ⟨firstDict j,secondDict j,?_,?_,first_divergence j⟩
    · intro i pi hi
      rw [← literal_period _ (by omega)]
      simp [Period,a,d,firstDict,aa,bb,coeff_one,coeff_X_pow,show i≠0 by omega,
        show i≠j+3 by omega]
    · intro i pi hi
      rw [← literal_period _ (by omega)]
      simp [Period,a,d,secondDict,cc,dd,coeff_one,show i≠0 by omega]

#print axioms period_selector
#print axioms common_periods
#print axioms small_sharp
end
end Exchange.Fork
