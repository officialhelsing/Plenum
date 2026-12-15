import ScalarHit
import LongDelay

namespace Avoidance.Scalar
open Avoidance.Words Avoidance.Overlap Avoidance.LongDelay PowerSeries
noncomputable section
open Classical

private theorem zeros (j : ℕ) (t i : Word) :
    corr (List.replicate j false ++ t) (true::i) = Z^j * corr t (true::i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,corr,ih,pow_succ']
    simp [Avoidance.Overlap.C,flag,indicator,mul_assoc]

private theorem strip (k : ℕ) (u : Word) :
    ¬ (List.replicate k false ++ true::u) <+: (List.replicate (k+1) false ++ [true]) := by
  induction k with
  | zero => simp [List.replicate_succ]
  | succ k ih => simpa [List.replicate_succ] using ih

private theorem stripEnd (k : ℕ) :
    ¬ (List.replicate (k+2) false) <+: (List.replicate (k+1) false ++ [true,false]) := by
  induction k with
  | zero => simp [List.replicate_succ]
  | succ k ih => simpa [List.replicate_succ] using ih

private theorem rowU (k : ℕ) :
    corr (u₁ k) (u₁ k) = 1 + Z^(k+3) ∧ corr (u₁ k) (u₂ k) = Z^(k+3) ∧
    corr (u₂ k) (u₁ k) = Z^(k+3) ∧ corr (u₂ k) (u₂ k) = 1 + Z^(k+3) := by
  have step (d : Word) :
      corr (true::(List.replicate (k+2) false ++ [true])) (true::d) =
      Avoidance.Overlap.C (true::(List.replicate (k+2) false ++ [true])) (true::d) + Z^(k+3) := by
    rw [corr,zeros,pow_succ' Z (k+2)]
    simp [corr,Avoidance.Overlap.C,flag,indicator]
  have more (d : Word) (h : ¬ (List.replicate (k+1) false ++ [true]) <+: d) :
      corr (u₂ k) (true::d) = Avoidance.Overlap.C (u₂ k) (true::d) + Z^(k+3) := by
    simp only [u₂,List.cons_append]
    rw [corr,corr,zeros]
    have hc : Avoidance.Overlap.C (true::(List.replicate (k+1) false ++ [true])) (true::d) = 0 := by
      simp [Avoidance.Overlap.C,flag,indicator,h]
    rw [hc]
    have last : corr [true] (true::d) = 1 := by simp [corr,Avoidance.Overlap.C,flag,indicator]
    rw [last]
    ring
  have a : u₁ k = true::(List.replicate (k+2) false ++ [true]) := rfl
  have b : u₂ k = true::true::(List.replicate (k+1) false ++ [true]) := rfl
  refine ⟨?_,?_,?_,?_⟩
  · rw [a,step]
    simp [Avoidance.Overlap.C,flag,indicator]
  · rw [a,b,step]
    simp [Avoidance.Overlap.C,flag,indicator,List.replicate_succ]
  · rw [a,more _ (strip (k+1) [])]
    simp [Avoidance.Overlap.C,flag,indicator,u₂,List.replicate_succ]
  · rw [show corr (u₂ k) (u₂ k) = corr (u₂ k) (true::true::(List.replicate (k+1) false ++ [true])) from rfl,
        more _ (by simp [List.replicate_succ])]
    simp [Avoidance.Overlap.C,flag,indicator,u₂]

private theorem rowV (k : ℕ) :
    corr (v₁ k) (v₁ k) = 1 + Z^(k+2) ∧ corr (v₁ k) (v₂ k) = 0 ∧
    corr (v₂ k) (v₁ k) = 0 ∧ corr (v₂ k) (v₂ k) = 1 := by
  have a : v₁ k = true::(List.replicate (k+1) false ++ [true,false]) := by simp [v₁]
  have b : v₂ k = true::true::List.replicate (k+2) false := by
    simp [v₂, List.replicate_succ']
  have tail (d : Word) (h : ¬ List.replicate (k+2) false <+: d) :
      corr (true::List.replicate (k+2) false) (true::d) = 0 := by
    rw [corr,show List.replicate (k+2) false = List.replicate (k+2) false ++ [] by simp,zeros]
    simp [Avoidance.Overlap.C,flag,indicator,h,corr]
  rw [a,b]
  refine ⟨?_,?_,?_,?_⟩
  · rw [corr,zeros,pow_succ' Z (k+1)]
    simp [corr,Avoidance.Overlap.C,flag,indicator,List.replicate_succ]
  · rw [corr,zeros]
    simp [corr,Avoidance.Overlap.C,flag,indicator,List.replicate_succ]
  · rw [corr,tail _ (stripEnd k)]
    simp [Avoidance.Overlap.C,flag,indicator,List.replicate_succ]
  · rw [corr,tail _ (by simp [List.replicate_succ])]
    simp [Avoidance.Overlap.C,flag,indicator]

private def J (p q : Word) : Series := PowerSeries.mk (hits p q)

private theorem shiftH (p q : Word) : H p q p = Z^p.length * J p q := by
  ext n
  rw [coeff_X_pow_mul']
  split
  next h =>
    simp only [J,coeff_mk,hits,Nat.add_sub_of_le h]
  next h =>
    simp only [H,mass,coeff_mk]
    have eq : (words n).map (hit p q p) = (words n).map (fun _ => (0:ℤ)) := by
      apply List.map_congr_left
      intro w hw
      have he : w.length = n := by
        have hh := List.count_pos_iff.mpr hw
        rw [words_count] at hh
        split at hh <;> omega
      have bad : ¬ p <+: w := fun h' => h (he ▸ h'.length_le)
      simp [hit,indicator,bad]
    rw [eq]
    simp

private theorem cancelZ (m : ℕ) {a b : Series} (h : Z^m * a = Z^m * b) : a=b := by
  ext n
  simpa only [coeff_X_pow_mul] using congrArg (coeff (R:=ℤ) (n+m)) h

private theorem eqs (p q : Word) (m : ℕ) (h : PairOK p q) (ne : p ≠ q) (len : p.length = m) :
    (Z^m * G p q [] = corr p p * H p q p + corr p q * H p q q) ∧
    (Z^m * G p q [] = corr q p * H p q p + corr q q * H p q q) ∧
    ((1-2*Z)*G p q [] + H p q p + H p q q = 1) := by
  have none (r : Word) (hr : r = p ∨ r = q) : G p q r = 0 := by
    have h0 : good p q r = fun _ => 0 := by
      funext w
      simp only [good, indicator, ite_eq_right_iff]
      rintro ⟨hp,hs⟩
      rcases hr with rfl | rfl
      · exact (hs.1 hp.isInfix).elim
      · exact (hs.2 hp.isInfix).elim
    ext i
    simp [G,mass,h0]
  have a := prefix_equation p q p h.same ne (le_refl _)
  have b := prefix_equation p q q h.same ne h.same.ge
  rw [none p (Or.inl rfl),zero_add,len] at a
  rw [none q (Or.inr rfl),zero_add,← h.same,len] at b
  exact ⟨a,b,extension_equation p q h.nonempty h.same ne⟩

private theorem sysU (k : ℕ) :
    G (u₁ k) (u₂ k) [] = (1+2*Z^(k+3))*J (u₁ k) (u₂ k) ∧
    (1-2*Z)*G (u₁ k) (u₂ k) [] + 2*Z^(k+4)*J (u₁ k) (u₂ k) = 1 := by
  have len : (u₁ k).length = k+4 := by simp [u₁]
  obtain ⟨a,b,c⟩ := eqs _ _ _ (u_ok k) (by simp [u₁,u₂,List.replicate_succ]) len
  obtain ⟨aa,ab,ba,bb⟩ := rowU k
  rw [aa,ab,shiftH,len] at a
  rw [ba,bb,shiftH,len] at b
  rw [shiftH,len] at c
  have d : H (u₁ k) (u₂ k) (u₂ k) = Z^(k+4)*J (u₁ k) (u₂ k) := by
    linear_combination a - b
  rw [d] at a c
  constructor
  · apply cancelZ (k+4)
    linear_combination a
  · linear_combination c

private theorem sysV (k : ℕ) :
    G (v₁ k) (v₂ k) [] = (1+Z^(k+2))*J (v₁ k) (v₂ k) ∧
    (1-2*Z)*G (v₁ k) (v₂ k) [] + (2+Z^(k+2))*Z^(k+4)*J (v₁ k) (v₂ k) = 1 := by
  have len : (v₁ k).length = k+4 := by simp [v₁]
  obtain ⟨a,b,c⟩ := eqs _ _ _ (v_ok k) (by simp [v₁,v₂,List.replicate_succ]) len
  obtain ⟨aa,ab,ba,bb⟩ := rowV k
  rw [aa,ab,shiftH,len] at a
  rw [ba,bb,shiftH,len] at b
  rw [shiftH,len] at c
  have d : H (v₁ k) (v₂ k) (v₂ k) = (1+Z^(k+2))*Z^(k+4)*J (v₁ k) (v₂ k) := by
    linear_combination a - b
  rw [d] at a c
  constructor
  · apply cancelZ (k+4)
    linear_combination a
  · linear_combination c

private def T (k : ℕ) := J (u₁ k) (u₂ k) * J (v₁ k) (v₂ k)

private theorem conv_eq (k n : ℕ) : coeff n (T k) = g k n := by
  rw [T,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [J,coeff_mk]
  rfl

private def gapSeries (k : ℕ) : Series :=
  -(T k) + 4*(Z*T k) + 2*(Z^(k+3)*T k)

theorem signed_identity (k : ℕ) :
    G (u₁ k) (u₂ k) [] - G (v₁ k) (v₂ k) [] = Z^(2*k+6) * gapSeries k := by
  obtain ⟨a,b⟩ := sysU k
  obtain ⟨c,d⟩ := sysV k
  calc
    _ = G (u₁ k) (u₂ k) [] * ((2+Z^(k+2))*Z^(k+4)*J (v₁ k) (v₂ k)) -
        G (v₁ k) (v₂ k) [] * (2*Z^(k+4)*J (u₁ k) (u₂ k)) := by
          linear_combination G (v₁ k) (v₂ k) [] * b - G (u₁ k) (u₂ k) [] * d
    _ = _ := by
      rw [a,c,gapSeries,T,show 2*k+6=k+4+(k+2) by omega,pow_add Z (k+4) (k+2)]
      ring

private theorem length_one (p q : Word) (hp : 1 < p.length) (hq : 1 < q.length) :
    coeff 1 (G p q []) = 2 := by
  have good1 (b : Bool) : good p q [] [b] = 1 := by
    have safe : Safe p q [b] := by
      constructor
      · intro h
        exact (not_le.mpr hp) h.sublist.length_le
      · intro h
        exact (not_le.mpr hq) h.sublist.length_le
    simp [good,indicator,safe]
  simp [G,mass,words,good1]

private theorem start (k : ℕ) : coeff 0 (T k) = 1 ∧ coeff 1 (T k) = 4 := by
  have hu := u_ok k
  have hv := v_ok k
  have u0 : constantCoeff (J (u₁ k) (u₂ k)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff,J,coeff_mk,hit_zero _ _ hu.nonempty hu.same]
  have v0 : constantCoeff (J (v₁ k) (v₂ k)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff,J,coeff_mk,hit_zero _ _ hv.nonempty hv.same]
  have u := congrArg (coeff (R:=ℤ) 1) (sysU k).1
  have v := congrArg (coeff (R:=ℤ) 1) (sysV k).1
  rw [length_one _ _ (by simp [u₁]) (by simp [u₂]),add_mul,one_mul,mul_assoc,two_mul,
    map_add,map_add,coeff_X_pow_mul',if_neg (by omega)] at u
  rw [length_one _ _ (by simp [v₁]) (by simp [v₂]),add_mul,one_mul,map_add,
    coeff_X_pow_mul',if_neg (by omega)] at v
  constructor
  · rw [T,coeff_zero_eq_constantCoeff,map_mul,u0,v0,one_mul]
  · rw [T,coeff_one_mul,u0,v0,mul_one,mul_one]
    omega

private theorem term (k n : ℕ) : coeff n (gapSeries k) =
    -(coeff n (T k)) + 4 * coeff n (Z*T k) +
    2 * (if k+3 ≤ n then coeff (n-(k+3)) (T k) else 0) := by
  have h (a : Series) : 4*a = (a+a)+(a+a) := by ring
  rw [gapSeries,h,two_mul,map_add,map_add,map_neg,map_add,map_add,map_add,coeff_X_pow_mul']
  ring

private theorem signs (k : ℕ) :
    coeff 0 (gapSeries k) = -1 ∧ coeff 1 (gapSeries k) = 0 ∧
    ∀ j, 0 < coeff (j+2) (gapSeries k) := by
  obtain ⟨a,b⟩ := start k
  constructor
  · rw [term,a,if_neg (by omega)]
    simp [coeff_zero_eq_constantCoeff,Z]
  constructor
  · rw [term,b,if_neg (by omega),coeff_succ_X_mul,a]
    norm_num
  · intro j
    rw [term,coeff_succ_X_mul]
    simp only [conv_eq]
    exact strict_gap k j

/-- For m=k+4 the two pairs first split at 2m−2, tie one step later, and reverse
strictly at every length from 2m onwards. The counts test literal infix avoidance. -/
theorem permanent_reversal (k : ℕ) :
    (∀ n, n < 2*k+6 → literal (u₁ k) (u₂ k) n = literal (v₁ k) (v₂ k) n) ∧
    literal (u₁ k) (u₂ k) (2*k+6) + 1 = literal (v₁ k) (v₂ k) (2*k+6) ∧
    literal (u₁ k) (u₂ k) (2*k+7) = literal (v₁ k) (v₂ k) (2*k+7) ∧
    (∀ n, 2*k+8 ≤ n → literal (v₁ k) (v₂ k) n < literal (u₁ k) (u₂ k) n) := by
  have e (n : ℕ) := congrArg (coeff (R:=ℤ) n) (signed_identity k)
  simp only [map_sub,coeff_literal,coeff_X_pow_mul'] at e
  obtain ⟨a,b,c⟩ := signs k
  refine ⟨?_,?_,?_,?_⟩
  · intro n hn
    have h := e n
    rw [if_neg (by omega)] at h
    omega
  · have h := e (2*k+6)
    rw [if_pos (by omega),Nat.sub_self,a] at h
    omega
  · have h := e (2*k+7)
    rw [if_pos (by omega),show 2*k+7-(2*k+6)=1 by omega,b] at h
    omega
  · intro n hn
    have h := e n
    rw [if_pos (by omega),show n-(2*k+6)=n-(2*k+8)+2 by omega] at h
    have := c (n-(2*k+8))
    omega

theorem order_at_test (k : ℕ) :
    literal (v₁ k) (v₂ k) (4*(k+4)-5) < literal (u₁ k) (u₂ k) (4*(k+4)-5) :=
  (permanent_reversal k).2.2.2 _ (by omega)

#print axioms signed_identity
#print axioms permanent_reversal
#print axioms order_at_test

#print axioms rowU
#print axioms rowV
end
end Avoidance.Scalar
