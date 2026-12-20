import PopulationRigidity
import OneSided

/- The shift transfer is Boundary.OneSided.inherit_clear. The proof of the
   finite square estimate below follows Boundary.OneSided at a new threshold. -/
namespace Avoidance.Rigidity
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast PowerSeries
open Boundary.OneSided
noncomputable section
variable {k : ℕ} (u v : Dict k)

theorem margin {i j : ℕ} (hk : 1 ≤ k) (reg : Regular u) (pop : Pop u = Pop v)
    (x : Low i (Rows u)) (y : Low j (T u v)) (sum : k < i+j)
    (lo : Low (3*k-1) (R u v)) : ∀ n, A u n = A v n := by
  have same : K u = K v := by
    by_contra diff
    obtain ⟨h,t,_,ax,_,atop,_,room,_⟩ := forced u v reg pop (low_le lo (by omega)) diff
    have hh : i ≤ h := le_of_not_gt (fun lt => ax (x h lt))
    have tt : j ≤ t := by
      by_contra! lt
      have := y t lt
      omega
    omega
  have e : R u v = K u * (Contrast.S u - Contrast.S v) := by
    rw [decompose,pop,same]; ring
  apply equal_if u v
  apply glue lo
  rw [e]
  exact common_high u v same

theorem both_singular (su : ¬ Regular u) (sv : ¬ Regular v) (pop : Pop u = Pop v)
    (lo : Low (3*k-1) (R u v)) : ∀ n, A u n = A v n := by
  have e : R u v = K v * Contrast.S u - K u * Contrast.S v := by
    rw [decompose,pop]; ring
  apply equal_if u v
  apply glue lo
  rw [e]
  exact ((K_high v).mul (singular u su) (by omega)).sub
    ((K_high u).mul (singular v sv) (by omega))

def Half : Prop := ∀ i : ℕ, 0 < i → 2*i ≤ k →
    ¬ u.p.drop i <+: u.p ∧ ¬ u.p.drop i <+: u.q ∧
    ¬ u.q.drop i <+: u.p ∧ ¬ u.q.drop i <+: u.q

def startHalf (n : ℕ) := n/2+1

theorem clear (h : Half u) : ∀ i < startHalf k, ClearAt u i := by
  intro i hi
  by_cases z : i = 0
  · subst i; exact origin u
  obtain ⟨pp,pq,qp,qq⟩ := h i (by omega) (by unfold startHalf at hi; omega)
  simp [ClearAt,a,b,c,d,corr_digit,coeff_one,pp,pq,qp,qq,z]

theorem from_clear (hk : 1 ≤ k)
    (hu : ∀ i < startHalf k, ClearAt u i) (hv : ∀ i < startHalf k, ClearAt v i)
    (agree : ∀ n < 4*k, A u n = A v n) : ∀ n, A u n = A v n := by
  have lo := (read_cross u v (3*k-1)).mp (fun n h => agree n (by omega))
  have gap : k < startHalf k + startHalf k := by unfold startHalf; omega
  have p := recover_pop u v (low_le (initial_K u hu) gap)
    (low_le (initial_K v hv) gap) (low_le lo (by omega))
  have row (w : Dict k) (hw : ∀ i < startHalf k, ClearAt w i) :
      Low (startHalf k) (Rows w) := by
    intro i hi
    obtain ⟨aa,bb,cc,dd⟩ := hw i hi
    simp only [map_sub] at aa dd
    simp only [Rows,map_sub,map_add]
    omega
  have diag (w z : Dict k) (hw : ∀ i < startHalf k, ClearAt w i)
      (hz : ∀ i < startHalf k, ClearAt z i) : Low (startHalf k) (T w z) := by
    intro i hi
    obtain ⟨aa,_,_,dd⟩ := hw i hi
    obtain ⟨ee,_,_,ff⟩ := hz i hi
    simp only [map_sub] at aa dd ee ff
    simp only [T,map_sub,map_add]
    omega
  by_cases x : Regular u
  · exact margin u v hk x p (row u hu) (diag u v hu hv) gap lo
  by_cases y : Regular v
  · have rev := (read_cross v u (3*k-1)).mp (fun n h => (agree n (by omega)).symm)
    exact fun n => (margin v u hk y p.symm (row v hv) (diag v u hv hu) gap rev n).symm
  exact both_singular u v x y p lo

theorem half_cutoff (hk : 1 ≤ k) (hu : Half u)
    (agree : ∀ n < 4*k, A u n = A v n) : ∀ n, A u n = A v n := by
  have a := clear u hu
  have b := inherit_clear u v a (fun n h => agree n (by unfold startHalf at h; omega))
  exact from_clear u v hk a b agree

theorem from_short (h : Short u) : Half u := by
  intro i hi small
  exact h i hi (by omega)

/-- For m=j+4, cutoff 4m-5 with a promise only on the first dictionary.
    For every m the extremizers both satisfy it. -/
theorem half_sharp (j : ℕ) :
    (∀ u v : Dict (j+3), Half u →
      (∀ n ≤ 4*j+11, A u n = A v n) → ∀ n, A u n = A v n) ∧
    (∃ u v : Dict (j+3), Half u ∧ Half v ∧
      (∀ n < 4*j+11, A u n = A v n) ∧ A v (4*j+11) = A u (4*j+11) + 1) := by
  constructor
  · intro x y hx h
    exact half_cutoff x y (by omega) hx (fun i hi => h i (by omega))
  obtain ⟨x,y,hx,hy,w⟩ := (sharp_short j).2
  exact ⟨x,y,from_short x hx,from_short y hy,w⟩

#print axioms half_sharp

open scoped Classical
def exHalf (k : ℕ) :=
  ((Finset.range (startHalf k)).erase 0).biUnion (failed (k+1))

theorem exHalf_iff {k : ℕ} (u : Dict k) :
    (u.p,u.q) ∈ exHalf k ↔ ¬ Half u := by
  simp only [exHalf,Finset.mem_biUnion,Finset.mem_erase,Finset.mem_range,
    failed,Finset.mem_union,hits,Finset.mem_filter,Finset.mem_product,word_mem,
    u.hp,u.hq,occurs,source,other,Half,startHalf]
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

theorem exHalf_bound (k : ℕ) :
    (exHalf k).card ≤ 4 * (2^(startHalf k) - 1) * 2^(k+1) := by
  have point (i : ℕ) (hi : i ∈ (Finset.range (startHalf k)).erase 0) :
      (failed (k+1) i).card ≤ 4 * 2^i * 2^(k+1) := by
    obtain ⟨ne,h⟩ := Finset.mem_erase.mp hi
    rw [Finset.mem_range,startHalf] at h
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
    (Finset.erase_subset 0 (Finset.range (startHalf k))) (fun _ _ _ => Nat.zero_le _))
  rw [← Finset.sum_mul,← Finset.mul_sum]
  have e : (∑ i ∈ Finset.range (startHalf k), (2:ℕ)^i) = 2^(startHalf k) - 1 := by
    have := geo (startHalf k)
    omega
  rw [e]

#print axioms exHalf_iff
#print axioms exHalf_bound
theorem half_obstruction (hk : 1 ≤ k) (agree : ∀ n < 4*k, A u n = A v n)
    (diff : ¬∀ n, A u n = A v n) :
    ((u.p,u.q),(v.p,v.q)) ∈ exHalf k ×ˢ exHalf k := by
  rw [Finset.mem_product, exHalf_iff u, exHalf_iff v]
  exact ⟨fun h => diff (half_cutoff u v hk h agree),
    fun h => diff fun n => (half_cutoff v u hk h (fun i hi => (agree i hi).symm) n).symm⟩

theorem half_square (k : ℕ) :
    (exHalf k ×ˢ exHalf k).card ≤ (4 * (2^(startHalf k) - 1) * 2^(k+1))^2 := by
  rw [Finset.card_product, sq]
  exact Nat.mul_le_mul (exHalf_bound k) (exHalf_bound k)


#print axioms half_obstruction
#print axioms half_square
end
end Avoidance.Rigidity
