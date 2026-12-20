import Balanced
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

namespace Avoidance.Contrast
open Avoidance.Words
noncomputable section
open scoped Classical

def bin (m : ℕ) : Finset Word := (words m).toFinset

theorem word_mem (w : Word) (m : ℕ) : w ∈ bin m ↔ w.length = m := by
  rw [bin,List.mem_toFinset,← List.count_pos_iff,words_count]
  split <;> simp_all

theorem size_bin (m : ℕ) : (bin m).card = 2^m := by
  have nd : (words m).Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro x
    have h : (words m).count x ≤ 1 := by rw [words_count]; split <;> omega
    apply le_trans _ h
    apply le_of_eq
    simp only [List.count_eq_countP]
    congr 1
    funext v
    apply Bool.eq_iff_iff.mpr
    simp
  rw [bin,List.toFinset_card_of_nodup nd]
  clear nd
  induction m with
  | zero => simp [words]
  | succ m ih => simp [words,ih,pow_succ,Nat.mul_two]

/-- An i-shift into the other word fixes the suffix outright. A self
    shift fixes it recursively, one letter at a time. -/
private theorem fixed_suffix {i : ℕ} (hi : 0 < i) (self : Bool)
    (p q t : Word) (len : p.length = q.length) (init : p.take i = q.take i)
    (hp : p.drop i <+: (if self then p else t))
    (hq : q.drop i <+: (if self then q else t)) : p=q := by
  apply List.ext_getElem len
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro pj qj
    by_cases small : j<i
    · have x : j < (p.take i).length := by simp; omega
      have e := List.getElem_of_eq init x
      simpa using e
    · have x : j-i < (p.drop i).length := by simp; omega
      have y : j-i < (q.drop i).length := by simp; omega
      have a := hp.getElem x
      have b := hq.getElem y
      cases self with
      | false =>
        have eq := a.trans b.symm
        simpa [Nat.add_sub_of_le (le_of_not_gt small)] using eq
      | true =>
        have z := ih (j-i) (by omega) (by omega) (by omega)
        have eq := a.trans (z.trans b.symm)
        simpa [Nat.add_sub_of_le (le_of_not_gt small)] using eq

def source (rev : Bool) (p : Word × Word) := if rev then p.2 else p.1
def other (rev : Bool) (p : Word × Word) := if rev then p.1 else p.2
def occurs (i : ℕ) (rev self : Bool) (p : Word × Word) : Prop :=
  (source rev p).drop i <+: (if self then source rev p else other rev p)

def hits (m i : ℕ) (rev self : Bool) :=
  (bin m ×ˢ bin m).filter (occurs i rev self)

theorem hits_bound {m i : ℕ} (hi : 0 < i) (im : i ≤ m) (rev self : Bool) :
    (hits m i rev self).card ≤ 2^i * 2^m := by
  let code := fun p => ((source rev p).take i,other rev p)
  have sizes (p : Word × Word) (hp : p ∈ hits m i rev self) :
      (source rev p).length = m ∧ (other rev p).length = m := by
    obtain ⟨a,b⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    rw [word_mem] at a b
    cases rev <;> simp [source,other,a,b]
  have maps : Set.MapsTo code (↑(hits m i rev self)) (↑(bin i ×ˢ bin m)) := by
    intro p hp
    obtain ⟨a,b⟩ := sizes p hp
    apply Finset.mem_product.mpr
    exact ⟨(word_mem _ _).mpr (by rw [List.length_take,a,min_eq_left im]), (word_mem _ _).mpr b⟩
  have inj : Set.InjOn code (↑(hits m i rev self)) := by
    intro p hp q hq eq
    have init : (source rev p).take i = (source rev q).take i := congrArg Prod.fst eq
    have oth : other rev p = other rev q := congrArg Prod.snd eq
    have a : occurs i rev self p := (Finset.mem_filter.mp hp).2
    have b : occurs i rev self q := (Finset.mem_filter.mp hq).2
    unfold occurs at a b
    rw [oth] at a
    have same := fixed_suffix hi self _ _ _ ((sizes p hp).1.trans (sizes q hq).1.symm) init a b
    cases rev with
    | false => exact Prod.ext same oth
    | true => exact Prod.ext oth same
  have bound := Finset.card_le_card_of_injOn code maps inj
  rwa [Finset.card_product,size_bin,size_bin] at bound

def failed (m i : ℕ) := (hits m i false false ∪ hits m i false true) ∪
    (hits m i true false ∪ hits m i true true)

/-- The exceptions include all ordered pairs violating the short condition.
    Keeping the diagonal in this upper estimate is harmless. -/
def exceptional (k : ℕ) :=
  ((Finset.range (r k)).erase 0).biUnion (failed (k+1))

theorem exceptional_iff {k : ℕ} (u : Dict k) :
    (u.p,u.q) ∈ exceptional k ↔ ¬ Short u := by
  simp only [exceptional,Finset.mem_biUnion,Finset.mem_erase,Finset.mem_range,
    failed,Finset.mem_union,hits,Finset.mem_filter,Finset.mem_product,word_mem,
    u.hp,u.hq,occurs,source,other,Short,r]
  simp only [Bool.false_eq_true,↓reduceIte,true_and]
  constructor
  · rintro ⟨i,⟨ne,le⟩,h⟩ a
    obtain ⟨pp,pq,qp,qq⟩ := a i (by omega) (by omega)
    tauto
  · intro h
    by_contra! no
    apply h
    intro i hi small
    have e := no i (by omega)
    tauto

theorem exceptional_bound (k : ℕ) :
    (exceptional k).card ≤ 4 * (2^(r k) - 1) * 2^(k+1) := by
  have point (i : ℕ) (hi : i ∈ (Finset.range (r k)).erase 0) :
      (failed (k+1) i).card ≤ 4 * 2^i * 2^(k+1) := by
    obtain ⟨ne,h⟩ := Finset.mem_erase.mp hi
    rw [Finset.mem_range,r] at h
    have cap := hits_bound (m := k+1) (i := i) (by omega) (by omega)
    have raw := (Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add
        (cap false false) (cap false true))) ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (cap true false) (cap true true))))
    unfold failed
    rw [mul_assoc 4]
    omega
  have geo (n : ℕ) : (∑ i ∈ Finset.range n, (2:ℕ)^i) + 1 = 2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,pow_succ]; omega
  apply Finset.card_biUnion_le.trans
  apply le_trans (Finset.sum_le_sum point)
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset 0 (Finset.range (r k))) (fun _ _ _ => Nat.zero_le _))
  rw [← Finset.sum_mul,← Finset.mul_sum]
  have e : (∑ i ∈ Finset.range (r k), (2:ℕ)^i) = 2^(r k) - 1 := by
    have := geo (r k)
    omega
  rw [e]

#print axioms exceptional_iff
#print axioms exceptional_bound
end
end Avoidance.Contrast
