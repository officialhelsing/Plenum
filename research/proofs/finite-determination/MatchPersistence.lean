import EqualPopulation

namespace Avoidance.Single
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
noncomputable section
variable {k : ℕ} (u : Dict k) {i j : ℕ}

theorem read_match {p q : Word} (e : coeff i (corr p q) = 1) :
    p.drop i = q.take (p.length-i) := by
  rw [corr_digit] at e
  split at e
  · rename_i h
    have a := h.2
    rwa [List.prefix_iff_eq_take,List.length_drop] at a
  · contradiction

/-- A full row means identical prefixes, including at all later shifts. -/
theorem row_persists (p : Word) (hp : p.length = k+1)
    (a₁ : coeff i (corr p u.p) = 1) (b₁ : coeff i (corr p u.q) = 1)
    (le : i ≤ j) : coeff j (Cols u) = 0 := by
  have eq := (read_match a₁).symm.trans (read_match b₁)
  rw [hp] at eq
  have h := congrArg (List.take (k+1-j)) eq
  rw [List.take_take,List.take_take,min_eq_left (by omega)] at h
  have same (w : Word) (hw : w.length = k+1) :
      coeff j (corr w u.p) = coeff j (corr w u.q) := by
    simp only [corr_digit,List.prefix_iff_eq_take,List.length_drop,hw,h]
  simp only [Cols,a,b,c,d,map_sub,map_add,same u.p u.hp,same u.q u.hq,sub_self]

/-- A full column means identical suffixes, including at all later shifts. -/
theorem col_persists (q : Word) (a₁ : coeff i (corr u.p q) = 1)
    (c₁ : coeff i (corr u.q q) = 1) (le : i ≤ j) : coeff j (Rows u) = 0 := by
  have p := read_match a₁
  have r := read_match c₁
  rw [u.hp] at p
  rw [u.hq] at r
  have h := congrArg (List.drop (j-i)) (p.trans r.symm)
  rw [List.drop_drop,List.drop_drop,Nat.add_sub_of_le le] at h
  simp only [Rows,a,b,c,d,map_sub,map_add,corr_digit,u.hp,u.hq,h,sub_self]

theorem from_row (le : i ≤ j) (x : coeff i (Rows u) ≠ 0)
    (y : coeff j (Cols u) ≠ 0) : coeff i (Pop u) = 1 := by
  have top : ¬ (coeff i (corr u.p u.p) = 1 ∧ coeff i (corr u.p u.q) = 1) :=
    fun h => y (row_persists u u.p u.hp h.1 h.2 le)
  have bot : ¬ (coeff i (corr u.q u.p) = 1 ∧ coeff i (corr u.q u.q) = 1) :=
    fun h => y (row_persists u u.q u.hq h.1 h.2 le)
  have aa := bounds u.p u.p i
  have bb := bounds u.p u.q i
  have cc := bounds u.q u.p i
  have dd := bounds u.q u.q i
  simp only [Rows,Pop,a,b,c,d,map_add,map_sub] at x ⊢
  omega

theorem from_col (le : j ≤ i) (x : coeff i (Rows u) ≠ 0)
    (y : coeff j (Cols u) ≠ 0) : coeff j (Pop u) = 1 := by
  have left : ¬ (coeff j (corr u.p u.p) = 1 ∧ coeff j (corr u.q u.p) = 1) :=
    fun h => x (col_persists u u.p h.1 h.2 le)
  have right : ¬ (coeff j (corr u.p u.q) = 1 ∧ coeff j (corr u.q u.q) = 1) :=
    fun h => x (col_persists u u.q h.1 h.2 le)
  have aa := bounds u.p u.p j
  have bb := bounds u.p u.q j
  have cc := bounds u.q u.p j
  have dd := bounds u.q u.q j
  simp only [Cols,Pop,a,b,c,d,map_add,map_sub] at y ⊢
  omega

/-- The earlier shift of every nonzero summand of the product of imbalances
    has exactly one match. There is no endpoint or width restriction. -/
theorem earlier (x : coeff i (Rows u) ≠ 0) (y : coeff j (Cols u) ≠ 0) :
    coeff (min i j) (Pop u) = 1 := by
  rcases le_total i j with l|l
  · rw [min_eq_left l]; exact from_row u l x y
  · rw [min_eq_right l]; exact from_col u l x y

#print axioms earlier
end
end Avoidance.Single
