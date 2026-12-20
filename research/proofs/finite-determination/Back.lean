import Trace
import Refine

namespace Atlas
open Tile Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
noncomputable section
set_option maxHeartbeats 1200000
variable {i j k n : ℕ}

def rev (m : ℕ) (f : Series) (j : ℕ) : ℤ := if j ≤ m then coeff (m-j) f else 0

theorem sum_eq (n : ℕ) (f : ℕ → ℤ) : total n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,Finset.sum_range_succ,ih]

theorem rev_mul {f g : Series} (hf : High (i+1) f) (hg : High (j+1) g) (n : ℕ) :
    rev (i+j) (f*g) n =
      total (n+1) fun t => rev i f t * rev j g (n-t) := by
  rw [sum_eq]
  let s := (Finset.range (n+1)).filter fun t => t ≤ i ∧ n-t ≤ j
  let w := (Finset.antidiagonal (i+j-n)).filter fun x => x.1 ≤ i ∧ x.2 ≤ j
  have part : (∑ t ∈ s, coeff (i-t) f * coeff (j-(n-t)) g) =
      ∑ t ∈ Finset.range (n+1), rev i f t * rev j g (n-t) := by
    calc
      _ = ∑ t ∈ s, rev i f t * rev j g (n-t) := by
        apply Finset.sum_congr rfl
        intro t ht
        obtain ⟨_,l,r⟩ := Finset.mem_filter.mp ht
        rw [rev,rev,if_pos l,if_pos r]
      _ = _ := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro t ht nt
        simp [ht] at nt
        unfold rev
        split_ifs <;> omega
  rw [← part,rev]
  split
  · rename_i le
    rw [coeff_mul]
    calc
      _ = ∑ t ∈ w, coeff t.1 f * coeff t.2 g := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        rintro ⟨p,q⟩ e ne
        simp [e] at ne
        by_cases h : i+1 ≤ p
        · rw [hf p h,zero_mul]
        · rw [hg q (by omega),mul_zero]
      _ = _ := by
        symm
        apply Finset.sum_nbij' (fun t => (i-t,j-(n-t))) (fun x => i-x.1)
        · intro t ht
          simp [s] at ht
          simp [w]; omega
        · rintro ⟨p,q⟩ e
          simp [w] at e
          simp [s]; omega
        · intro t ht
          simp [s] at ht
          dsimp; omega
        · rintro ⟨p,q⟩ e
          simp [w] at e
          simp; omega
        · intro t _
          rfl
  · rename_i gt
    symm
    apply Finset.sum_eq_zero
    intro t ht
    simp [s] at ht
    omega

theorem rev_sub (m : ℕ) (f g : Series) (n : ℕ) :
    rev m (f-g) n = rev m f n - rev m g n := by
  unfold rev
  split <;> simp

theorem total_sub (n : ℕ) (f g : ℕ → ℤ) :
    total n f - total n g = total n (fun i => f i-g i) := by simp only [sum_eq,Finset.sum_sub_distrib]

theorem total_scalar (n : ℕ) (z : ℤ) (f : ℕ → ℤ) :
    z * total n f = total n (fun i => z*f i) := by simp only [sum_eq,Finset.mul_sum]

theorem cap_corr {p q : Word} (hp : p.length=k+1) (_hq : q.length=k+1) :
    High (k+1) (corr p q) := by
  intro i hi
  rw [corr_digit,if_neg (by omega)]

#print axioms rev_mul
end
end Atlas
