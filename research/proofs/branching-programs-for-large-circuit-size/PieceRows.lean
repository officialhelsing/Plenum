import ColumnBook

namespace CutBounds
open Finset
set_option autoImplicit false
noncomputable section

variable {p L : ℝ} {q s n : ℕ}

theorem priceAppend (k n : ℕ) (f : ℕ → Bool) (p : ℝ) :
    lengthBits (k+n) f p =
      lengthBits k f p + lengthBits n (fun i => f (k+i)) p :=
  sum_range_add (fun i => symbolPrice p (f i)) k n

/-- A longest affordable initial segment always exists on a nonempty row.
Only a terminal piece can fail to pay more than L minus two. -/
theorem longPart (lo : 1/4 ≤ p) (hi : p ≤ 3/4) (hl : 2 < L)
    (f : ℕ → Bool) (hn : 0 < n) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ k ≤ ⌈3*L⌉₊ ∧ lengthBits k f p ≤ L ∧
      (k < n → L-2 < lengthBits k f p) := by
  let A := (range (n+1)).filter (fun j => lengthBits j f p ≤ L)
  have start : 1 ∈ A := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    have h := (lengthWindow lo hi 1 f).2
    norm_num at h
    exact h.trans hl.le
  let k := A.max' ⟨1,start⟩
  have mem : k ∈ A := A.max'_mem _
  obtain ⟨lt,c⟩ := mem_filter.mp mem
  have hk := mem_range.mp lt
  have size : (k:ℝ) ≤ (⌈3*L⌉₊:ℕ) :=
    le_trans (by linarith [(lengthWindow lo hi k f).1]) (Nat.le_ceil (3*L))
  refine ⟨k,A.le_max' _ start,by omega,by exact_mod_cast size,c,?_⟩
  intro more
  by_contra! low
  have next : k+1 ∈ A := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    unfold lengthBits at *
    rw [sum_range_succ]
    linarith [(symbolWindow lo hi (f k)).2]
  exact (Nat.lt_irrefl k) (show k+1 ≤ k from A.le_max' _ next)

theorem rowPieces (lo : 1/4 ≤ p) (hi : p ≤ 3/4) (hl : 2 < L)
    (f : ℕ → Bool) (fit : s+n ≤ q) :
    ∃ U : Dictionary, U ⊆ book q ⌈3*L⌉₊ p L ∧
      (∀ i, (∃ C ∈ U, i ∈ C) ↔ s ≤ i ∧ i < s+n ∧ f (i-s) = true) ∧
      (U.card:ℝ)*(L-2) ≤ lengthBits n f p + (L-2) := by
  induction n using Nat.strong_induction_on generalizing s f with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      refine ⟨∅,empty_subset _,?_,?_⟩
      · intro i
        simp only [notMem_empty,false_and,exists_false,add_zero]
        exact iff_of_false id (by rintro ⟨a,b,_⟩; omega)
      · simp [lengthBits]; linarith
    obtain ⟨k,pos,kn,short,cheap,large⟩ := longPart lo hi hl f (Nat.pos_of_ne_zero hn)
    let C := onesAt s (n := k) (fun j => f j.val)
    have good : C ∈ book q ⌈3*L⌉₊ p L :=
      partOfBook f pos (by omega) short cheap
    by_cases last : k = n
    · subst k
      refine ⟨{C},singleton_subset_iff.mpr good,?_,?_⟩
      · intro i
        simpa only [mem_singleton,exists_eq_left] using atSpec s n i f
      · rw [card_singleton,Nat.cast_one,one_mul]
        linarith [(lengthWindow lo hi n f).1, Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨V,sub,spec,bill⟩ := ih (n-k) (by omega) (s := s+k)
      (fun i => f (k+i)) (by omega)
    refine ⟨insert C V,insert_subset good sub,?_,?_⟩
    · intro i
      rw [show (∃ X ∈ insert C V, i ∈ X) ↔ i ∈ C ∨ ∃ X ∈ V, i ∈ X by simp]
      rw [spec,atSpec]
      by_cases b : i < s+k
      · simp only [b,true_and,not_le.mpr b,false_and,or_false]
        exact ⟨fun h => ⟨h.1,by omega,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
      · rw [show k+(i-(s+k)) = i-s by omega]
        simp [b,show s+k ≤ i by omega,show s ≤ i by omega,show s+k+(n-k)=s+n by omega]
    · have inc : ((insert C V).card:ℝ) ≤ V.card+1 := by
        exact_mod_cast card_insert_le C V
      have eq := priceAppend k (n-k) f p
      rw [Nat.add_sub_of_le kn] at eq
      linarith [large (by omega),mul_le_mul_of_nonneg_right inc (sub_nonneg.mpr hl.le)]

#print axioms priceAppend
#print axioms longPart
#print axioms rowPieces
end
end CutBounds

