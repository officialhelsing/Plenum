import Overlap

namespace Avoidance.Scalar
open Avoidance.Words Avoidance.Overlap PowerSeries
noncomputable section
open Classical

private def totalAt (f : Word → ℤ) (n : ℕ) := ((words n).map f).sum

private theorem split (f : Word → ℤ) (n : ℕ) :
    totalAt f (n+1) = totalAt (fun w => f (false::w)) n + totalAt (fun w => f (true::w)) n := by
  simp [totalAt, words, Function.comp_def]

private theorem snoc (f : Word → ℤ) (n : ℕ) :
    totalAt f (n+1) = totalAt (fun w => f (w ++ [false])) n +
      totalAt (fun w => f (w ++ [true])) n := by
  induction n generalizing f with
  | zero => simp [totalAt, words]
  | succ n ih =>
    rw [split f, ih (fun w => f (false::w)), ih (fun w => f (true::w))]
    rw [split (fun w => f (w ++ [false])), split (fun w => f (w ++ [true]))]
    simp only [List.cons_append]
    omega

private theorem compareAt (f g : Word → ℤ) (n : ℕ)
    (h : ∀ w : Word, w.length = n → f w ≤ g w) : totalAt f n ≤ totalAt g n := by
  induction n generalizing f g with
  | zero => simpa [totalAt,words] using h [] rfl
  | succ n ih =>
    rw [split, split g]
    exact add_le_add (ih _ _ fun w hw => h (false::w) (by simp [hw]))
      (ih _ _ fun w hw => h (true::w) (by simp [hw]))

private theorem infix_drop (p : Word) (b : Bool) (never : ∀ v : Word, p ≠ v ++ [b])
    (w : Word) (h : p <:+: w ++ [b]) : p <:+: w := by
  obtain ⟨s,t,e⟩ := h
  cases t using List.reverseRecOn with
  | nil =>
    simp only [List.append_nil] at e
    cases p using List.reverseRecOn with
    | nil => simp
    | append_singleton u a =>
      rw [← List.append_assoc] at e
      have : a = b := by simpa using congrArg List.getLast? e
      exact (never u (by rw [this])).elim
  | append_singleton t a =>
    rw [← List.append_assoc] at e
    have : a = b := by simpa using congrArg List.getLast? e
    subst a
    exact ⟨s,t,List.append_cancel_right e⟩

private theorem dropHit (p q : Word) (hp : p ≠ []) (b : Bool) (w : Word)
    (hw : p.length ≤ w.length) : hit p q p (w ++ [b]) ≤ hit p q p w := by
  have wn : w ≠ [] := by rintro rfl; simp [hp] at hw
  have imp : ((w ++ [b]) ≠ [] ∧ p <+: w ++ [b] ∧ Safe p q (w ++ [b]).tail) →
      (w ≠ [] ∧ p <+: w ∧ Safe p q w.tail) := by
    rintro ⟨_, pref, a,c⟩
    have small : w.tail <:+: (w ++ [b]).tail := by
      cases w with
      | nil => contradiction
      | cons x xs => exact (List.prefix_append xs [b]).isInfix
    exact ⟨wn,List.prefix_of_prefix_length_le pref (List.prefix_append w [b]) hw,
      fun e => a (e.trans small),fun e => c (e.trans small)⟩
  unfold hit indicator
  split_ifs <;> first | omega | tauto

private theorem growHit (p q : Word) (b : Bool)
    (np : ∀ v : Word, p ≠ v ++ [b]) (nq : ∀ v : Word, q ≠ v ++ [b])
    (w : Word) : hit p q p w ≤ hit p q p (w ++ [b]) := by
  have imp : (w ≠ [] ∧ p <+: w ∧ Safe p q w.tail) →
      ((w ++ [b]) ≠ [] ∧ p <+: w ++ [b] ∧ Safe p q (w ++ [b]).tail) := by
    rintro ⟨wn,pref,a,c⟩
    refine ⟨by simp,pref.trans (List.prefix_append w [b]),?_⟩
    cases w with
    | nil => contradiction
    | cons x xs => exact ⟨fun h => a (infix_drop p b np xs h),fun h => c (infix_drop q b nq xs h)⟩
  unfold hit indicator
  split_ifs <;> first | omega | tauto

def hits (p q : Word) (n : ℕ) : ℤ := coeff (p.length+n) (H p q p)

theorem hit_bounds (p q : Word) (hp : p ≠ []) (b : Bool)
    (np : ∀ v : Word, p ≠ v ++ [b]) (nq : ∀ v : Word, q ≠ v ++ [b]) (n : ℕ) :
    hits p q n ≤ hits p q (n+1) ∧ hits p q (n+1) ≤ 2 * hits p q n := by
  let f := hit p q p
  let k := p.length + n
  have lo := compareAt f (fun w => f (w ++ [b])) k fun w _ => growHit p q b np nq w
  have hi (x : Bool) := compareAt (fun w => f (w ++ [x])) f k
    fun w hw => dropHit p q hp x w (by omega)
  have nn (x : Bool) : 0 ≤ totalAt (fun w => f (w ++ [x])) k := by
    have h := compareAt (fun _ => 0) (fun w => f (w ++ [x])) k fun w _ => by
      simp only [f, hit, indicator]
      split <;> omega
    simpa [totalAt] using h
  have e (i : ℕ) : hits p q i = totalAt f (p.length+i) := by simp [hits,H,mass,totalAt,f]
  rw [e,e,← Nat.add_assoc,snoc]
  have h0 := hi false
  have h1 := hi true
  have n0 := nn false
  have n1 := nn true
  change totalAt f k ≤ totalAt _ k + totalAt _ k ∧ totalAt _ k + totalAt _ k ≤ 2 * totalAt f k
  cases b <;> omega

private theorem count_single (p : Word) (ws : List Word) :
    (ws.map (fun w => indicator (w = p))).sum = (ws.count p : ℤ) := by
  induction ws with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons,List.sum_cons,ih]
    by_cases h : a = p
    · subst a
      simp [indicator,add_comm]
    · simp [indicator,h]

theorem hit_zero (p q : Word) (hp : p ≠ []) (len : p.length = q.length) :
    hits p q 0 = 1 := by
  have eq (w : Word) (hw : w.length = p.length) : hit p q p w = indicator (w = p) := by
    have h : (w ≠ [] ∧ p <+: w ∧ Safe p q w.tail) ↔ w = p := by
      constructor
      · exact fun h => (h.2.1.eq_of_length hw.symm).symm
      · rintro rfl
        have hs : w.tail.length < w.length := by
          cases w <;> simp_all
          omega
        exact ⟨hp,List.prefix_rfl,fun e => by have := e.sublist.length_le; omega,
          fun e => by have := e.sublist.length_le; omega⟩
    simp only [hit,h]
  have exactCount : totalAt (hit p q p) p.length =
      totalAt (fun w => indicator (w = p)) p.length :=
    le_antisymm (compareAt _ _ _ fun w hw => (eq w hw).le)
      (compareAt _ _ _ fun w hw => (eq w hw).ge)
  simpa [hits,H,mass,totalAt,count_single,words_count] using exactCount

structure PairOK (p q : Word) : Prop where
  nonempty : p ≠ []
  same : p.length = q.length
  common : ∃ b : Bool, (∀ v : Word, p ≠ v ++ [b]) ∧ (∀ v : Word, q ≠ v ++ [b])

theorem hit_pos {p q : Word} (h : PairOK p q) (n : ℕ) : 0 < hits p q n := by
  obtain ⟨b,bp,bq⟩ := h.common
  induction n with
  | zero => rw [hit_zero p q h.nonempty h.same]; omega
  | succ n ih => exact lt_of_lt_of_le ih (hit_bounds p q h.nonempty b bp bq n).1

def conv (u v : ℕ → ℤ) (n : ℕ) := ∑ i ∈ Finset.range (n+1), u i * v (n-i)

theorem strict_conv {p q r s : Word} (h : PairOK p q) (k : PairOK r s) (n : ℕ) :
    conv (hits p q) (hits r s) (n+2) < 4 * conv (hits p q) (hits r s) (n+1) := by
  let u := hits p q
  let v := hits r s
  have u0 : u 0 = 1 := hit_zero p q h.nonempty h.same
  have up (j : ℕ) : 0 < u j := hit_pos h j
  have vp (j : ℕ) : 0 < v j := hit_pos k j
  obtain ⟨b,bp,bq⟩ := h.common
  obtain ⟨c,cr,cs⟩ := k.common
  have du (j : ℕ) : u (j+1) ≤ 2 * u j := (hit_bounds p q h.nonempty b bp bq j).2
  have dv : v (n+2) ≤ 2 * v (n+1) := (hit_bounds r s k.nonempty c cr cs (n+1)).2
  have lt : v (n+1) < conv u v (n+1) := by
    unfold conv
    rw [Finset.sum_range_succ', Nat.sub_zero, u0, one_mul]
    have pos : 0 < ∑ i ∈ Finset.range (n+1), u (i+1) * v (n+1-(i+1)) :=
      Finset.sum_pos (fun i _ => mul_pos (up _) (vp _)) (by exact ⟨0,by simp⟩)
    omega
  have le : conv u v (n+2) ≤ 2 * conv u v (n+1) + v (n+2) := by
    unfold conv
    rw [Finset.sum_range_succ', Nat.sub_zero, u0, one_mul, Finset.mul_sum]
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro i _
    rw [Nat.succ_sub_succ_eq_sub, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (du _) (vp _).le
  change conv u v (n+2) < 4 * conv u v (n+1)
  omega

-- The parameter k is m-4. Both first-hit series use the direction of Overlap.H.
def u₁ (k : ℕ) : Word := (true :: List.replicate (k+2) false) ++ [true]
def u₂ (k : ℕ) : Word := (true :: true :: List.replicate (k+1) false) ++ [true]
def v₁ (k : ℕ) : Word := (true :: List.replicate (k+1) false ++ [true]) ++ [false]
def v₂ (k : ℕ) : Word := (true :: true :: List.replicate (k+1) false) ++ [false]

private theorem diff_end (w : Word) (b c : Bool) (h : b ≠ c) :
    ∀ v : Word, w ++ [b] ≠ v ++ [c] := by
  intro v e
  exact h (by simpa using congrArg List.getLast? e)

theorem u_ok (k : ℕ) : PairOK (u₁ k) (u₂ k) := by
  exact ⟨by simp [u₁],by simp [u₁,u₂], false,
    diff_end _ true false (by decide),diff_end _ true false (by decide)⟩

theorem v_ok (k : ℕ) : PairOK (v₁ k) (v₂ k) := by
  exact ⟨by simp [v₁],by simp [v₁,v₂], true,
    diff_end _ false true (by decide),diff_end _ false true (by decide)⟩

def g (k : ℕ) := conv (hits (u₁ k) (u₂ k)) (hits (v₁ k) (v₂ k))

theorem strict_gap (k j : ℕ) :
    0 < -(g k (j+2)) + 4 * g k (j+1) +
      2 * (if k+3 ≤ j+2 then g k (j+2-(k+3)) else 0) := by
  have h : g k (j+2) < 4 * g k (j+1) := strict_conv (u_ok k) (v_ok k) j
  have nn (i : ℕ) : 0 ≤ g k i := by
    unfold g conv
    apply Finset.sum_nonneg
    intro x _
    exact (mul_pos (hit_pos (u_ok k) x) (hit_pos (v_ok k) (i-x))).le
  have := nn (j+2-(k+3))
  split <;> omega

#print axioms hit_bounds
#print axioms hit_zero
#print axioms hit_pos
#print axioms strict_conv
#print axioms strict_gap
end
end Avoidance.Scalar
