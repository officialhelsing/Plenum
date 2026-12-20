import OddLead

namespace Avoidance.Rigidity
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast PowerSeries
noncomputable section
variable {k : ℕ} (u : Dict k)

def Regular : Prop :=
  u.p.headD false ≠ u.q.headD false ∧ u.p.getLastD false ≠ u.q.getLastD false

theorem singular (bad : ¬ Regular u) : High k (S u) := by
  apply (all_high u).2.2.2.shorten
  simp only [Contrast.S,signedSum,map_add,map_sub,
    (corr_cap k _ _ u.hp (nonempty_p u)).top,
    (corr_cap k _ _ u.hp (nonempty_q u)).top,
    (corr_cap k _ _ u.hq (nonempty_p u)).top,
    (corr_cap k _ _ u.hq (nonempty_q u)).top,edge]
  by_cases hd : u.p.headD false = u.q.headD false
  · rw [hd]; ring
  have tl : u.p.getLastD false = u.q.getLastD false :=
    Classical.byContradiction fun ne => bad ⟨hd,ne⟩
  rw [tl]; ring

theorem last_drop (p : Word) (i : ℕ) (hi : i < p.length) :
    (p.drop i).getLastD false = p.getLastD false := by
  induction i generalizing p with
  | zero => rfl
  | succ i ih =>
    cases p with
    | nil => simp at hi
    | cons a r =>
      cases r with
      | nil => simp at hi
      | cons b s =>
        exact ih (b::s) (by simp at hi ⊢; omega)

theorem row_bound (p : Word) (i : ℕ) (hd : u.p.headD false ≠ u.q.headD false) :
    coeff i (corr p u.p) + coeff i (corr p u.q) ≤ 1 := by
  rw [corr_digit,corr_digit]
  split_ifs with h g
  · exfalso
    apply hd
    obtain ⟨s,hs⟩ := h.2
    obtain ⟨t,ht⟩ := g.2
    rw [← hs,← ht]
    cases e : p.drop i with
    | nil =>
      have z := congrArg List.length e
      rw [List.length_drop,List.length_nil] at z
      have := h.1
      omega
    | cons => rfl
  all_goals omega

theorem col_bound (q : Word) (i : ℕ) (tl : u.p.getLastD false ≠ u.q.getLastD false) :
    coeff i (corr u.p q) + coeff i (corr u.q q) ≤ 1 := by
  rw [corr_digit,corr_digit]
  split_ifs with h g
  · exfalso
    apply tl
    rw [← last_drop _ _ h.1,← last_drop _ _ g.1]
    have x := h.2
    have y := g.2
    rw [List.prefix_iff_eq_take,List.length_drop,u.hp] at x
    rw [List.prefix_iff_eq_take,List.length_drop,u.hq] at y
    rw [x,y]
  all_goals omega

theorem bounds (p q : Word) (i : ℕ) :
    0 ≤ coeff i (corr p q) ∧ coeff i (corr p q) ≤ 1 := by
  have := bit p q i
  omega

theorem unit_pair (reg : Regular u) (i : ℕ) :
    (coeff i (Rows u) = 0 ∧ coeff i (Cols u) = 0) ∨
    ((coeff i (Rows u) = 1 ∨ coeff i (Rows u) = -1) ∧
     (coeff i (Cols u) = 1 ∨ coeff i (Cols u) = -1)) := by
  have x := row_bound u u.p i reg.1
  have y := row_bound u u.q i reg.1
  have z := col_bound u u.p i reg.2
  have w := col_bound u u.q i reg.2
  have l := bounds u.p u.p i
  have m := bounds u.p u.q i
  have n := bounds u.q u.p i
  have o := bounds u.q u.q i
  simp only [Rows,Cols,a,b,c,d,map_sub,map_add]
  omega

#print axioms unit_pair
end
end Avoidance.Rigidity
