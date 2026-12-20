import HalfCutoff

namespace Avoidance.Rigidity
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast PowerSeries
noncomputable section
variable {k : ℕ} (u v : Dict k)

/- Reuse the coefficient argument of UpperDelay for the public Cap structure. -/
private theorem capMul {s t : Series} {j k : Nat} {a b : ℤ}
    (h : Cap s j a) (g : Cap t k b) : Cap (s*t) (j+k) (a*b) := by
  constructor
  · intro n hn
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨x,y⟩ hxy
    have eq : x+y=n := Finset.mem_antidiagonal.mp hxy
    by_cases hx : j < x
    · simp [h.above x hx]
    · simp [g.above y (by omega)]
  · rw [coeff_mul,Finset.sum_eq_single (j,k)]
    · simp [h.top,g.top]
    · rintro ⟨x,y⟩ hxy hne
      have eq : x+y=j+k := Finset.mem_antidiagonal.mp hxy
      by_cases hx : j < x
      · simp [h.above x hx]
      · have hy : k < y := by
          by_contra! h'
          have : x=j := by omega
          have : y=k := by omega
          subst x; subst y; contradiction
        simp [g.above y hy]
    · simp

theorem end_det (x y z w : Bool) :
    ((x ≠ y ∧ z ≠ w) ↔
      ¬ (2:ℤ) ∣ matchBit z x * matchBit w y - matchBit z y * matchBit w x) := by
  cases x <;> cases y <;> cases z <;> cases w <;> decide

theorem det_odd : Regular u ↔ ¬ (2:ℤ) ∣ coeff (2*k) (Det u) := by
  have aa := corr_cap k _ _ u.hp (nonempty_p u)
  have ab := corr_cap k _ _ u.hp (nonempty_q u)
  have ba := corr_cap k _ _ u.hq (nonempty_p u)
  have bb := corr_cap k _ _ u.hq (nonempty_q u)
  rw [two_mul,Det,determinant,map_sub,(capMul aa bb).top,(capMul ab ba).top]
  exact end_det _ _ _ _

theorem reg_K (reg : Regular u) : High (2*k-1) (K u) := by
  have z : coeff k (Rows u) = 0 ∧ coeff k (Cols u) = 0 := by
    rcases unit_pair u reg k with a|a
    · exact a
    rcases (end_cases u).1 with e|e <;> have := e k le_rfl <;> omega
  obtain ⟨_,x,y,_⟩ := all_high u
  exact (x.shorten z.1).mul (y.shorten z.2) (by omega)

theorem both_regular (su : Regular u) (sv : Regular v) (pop : Pop u = Pop v)
    (lo : Low (3*k-1) (R u v)) : ∀ n, A u n = A v n := by
  have e : R u v = K v * Contrast.S u - K u * Contrast.S v := by
    rw [decompose,pop]; ring
  apply equal_if u v
  apply glue lo
  rw [e]
  exact ((reg_K v sv).mul (all_high u).2.2.2 (by omega)).sub
    ((reg_K u su).mul (all_high v).2.2.2 (by omega))

theorem det_relation (pop : Pop u = Pop v) (lo : Low (3*k-1) (R u v)) :
    ∀ i < 3*k-1, (2:ℤ) ∣ coeff i (Rows u * (Det u - Det v)) := by
  have e : Contrast.S u = Rows u + 2 * (d u - b u) := by
    unfold Contrast.S signedSum Rows a b c d
    ring
  let f := (d u - b u) * (Det u - Det v) - Det u * T u v
  have rel : R u v = 4 * (Rows u * (Det u - Det v) + 2 * f) := by
    have t := t_diff u v pop
    rw [e] at t
    rw [Contrast.R,e]
    unfold f
    linear_combination -4 * Det u * t
  intro i hi
  have g := lo i hi
  rw [rel,show (4:Series) = 2+2 by norm_num,add_mul] at g
  simp only [two_mul,map_add] at g
  omega

/-- A single regular endpoint forces a late first row imbalance at equal
    population. Otherwise the mod-two determinant difference dies at its top. -/
theorem end_late {h : ℕ} (su : Regular u) (sv : ¬ Regular v) (p : Pop u = Pop v)
    (lo : Low (3*k-1) (R u v)) (hx : Low h (Rows u)) (ax : coeff h (Rows u) ≠ 0) :
    k ≤ h+1 := by
  by_contra! small
  have one := ((unit_pair u su h).resolve_left (fun x => ax x.1)).1
  have even : ∀ j ≤ 2*k, (2:ℤ) ∣ coeff j (Det u - Det v) := by
    intro j hj
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have step := odd_step (T := Det u - Det v) (j := j) hx (fun i hi => ih i hi (by omega))
      have a := det_relation u v p lo (h+j) (by omega)
      rcases one with x|x <;> rw [x] at step <;> omega
  have x := (det_odd u).mp su
  have y := mt (det_odd v).mpr sv
  have z := even (2*k) le_rfl
  rw [map_sub] at z
  omega

#print axioms end_late
#print axioms both_regular
end
end Avoidance.Rigidity
