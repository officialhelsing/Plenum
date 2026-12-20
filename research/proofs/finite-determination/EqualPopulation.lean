import EndpointParity

namespace Avoidance.Rigidity
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast PowerSeries
noncomputable section
variable {k : ℕ} (u v : Dict k)

/-- A word that overlaps itself at shift one does so at every shift below
    its length. Work directly with the literal suffix-prefix predicate. -/
theorem period_one (p : Word) (e : coeff 1 (corr p p) = 1)
    (i : ℕ) (hi : i < p.length) : coeff i (corr p p) = 1 := by
  rw [corr_digit] at e ⊢
  have a : p.drop 1 <+: p := by
    by_contra bad
    rw [if_neg (fun h => bad h.2)] at e
    exact zero_ne_one e
  apply if_pos
  refine ⟨hi,?_⟩
  induction i with
  | zero => simp
  | succ j ih =>
    have step : p.drop (j+1) <+: p.drop j := by
      obtain ⟨s,hs⟩ := a
      have z := congrArg (List.drop j) hs
      have le : j ≤ (p.drop 1).length := by rw [List.length_drop]; omega
      rw [List.drop_append_of_le_length le,List.drop_drop,Nat.add_comm 1 j] at z
      exact ⟨s,z⟩
    exact step.trans (ih (by omega))

theorem double_propagates (e : coeff 1 (a u) = 1 ∧ coeff 1 (d u) = 1)
    (i : ℕ) (hi : i ≤ k) : 2 ≤ coeff i (Pop u) := by
  have x := period_one u.p e.1 i (by rw [u.hp]; omega)
  have y := period_one u.q e.2 i (by rw [u.hq]; omega)
  have m := bounds u.p u.q i
  have n := bounds u.q u.p i
  simp only [Pop,a,b,c,d,map_add]
  omega

theorem single (reg : Regular u) (h : ℕ) (ax : coeff h (Rows u) ≠ 0) :
    coeff h (Pop u) = 1 := by
  have x := row_bound u u.p h reg.1
  have y := row_bound u u.q h reg.1
  have a₀ := bounds u.p u.p h
  have b₀ := bounds u.p u.q h
  have c₀ := bounds u.q u.p h
  have d₀ := bounds u.q u.q h
  simp only [Rows,Pop,a,b,c,d,map_sub,map_add] at ax ⊢
  omega

theorem end_conflict (hk : 1 ≤ k) (su : Regular u) (sv : ¬ Regular v)
    (p : Pop u = Pop v) (lo : Low (3*k-1) (R u v)) : K u = K v := by
  by_contra diff
  obtain ⟨h,t,hx,ax,_,atop,_,room,_⟩ := forced u v su p (low_le lo (by omega)) diff
  have late := end_late u v su sv p lo hx ax
  have pos : t ≠ 0 := by
    intro z
    subst t
    simp only [T,a,d,map_sub,map_add,corr_digit,u.hp,u.hq,v.hp,v.hq] at atop
    simp at atop
  have tt : t = 1 := by omega
  subst t
  have pair : (coeff 1 (a u) = 1 ∧ coeff 1 (d u) = 1) ∨
      (coeff 1 (a v) = 1 ∧ coeff 1 (d v) = 1) := by
    have w := bounds u.p u.p 1
    have x := bounds u.q u.q 1
    have y := bounds v.p v.p 1
    have z := bounds v.q v.q 1
    simp only [T,a,d,map_sub,map_add] at atop ⊢
    omega
  have one := single u su h ax
  rcases pair with e|e
  · have := double_propagates u e h (by omega)
    omega
  · rw [p] at one
    have := double_propagates v e h (by omega)
    omega

theorem mixed_equal (hk : 1 ≤ k) (su : Regular u) (sv : ¬ Regular v)
    (p : Pop u = Pop v) (lo : Low (3*k-1) (R u v)) : ∀ n, A u n = A v n := by
  have same := end_conflict u v hk su sv p lo
  have e : R u v = K u * (Contrast.S u - Contrast.S v) := by
    rw [decompose,p,same]; ring
  apply equal_if u v
  apply glue lo
  rw [e]
  exact common_high u v same

/-- No restriction on overlap positions, multiplicities or endpoints.
    The two population polynomials must coincide. -/
theorem population_cutoff (hk : 1 ≤ k) (p : Pop u = Pop v)
    (agree : ∀ n < 4*k, A u n = A v n) : ∀ n, A u n = A v n := by
  have lo := (read_cross u v (3*k-1)).mp (fun n h => agree n (by omega))
  by_cases x : Regular u
  · by_cases y : Regular v
    · exact both_regular u v x y p lo
    exact mixed_equal u v hk x y p lo
  by_cases y : Regular v
  · have rev := (read_cross v u (3*k-1)).mp (fun n h => (agree n (by omega)).symm)
    exact fun n => (mixed_equal v u hk y x p.symm rev n).symm
  exact both_singular u v x y p lo

theorem product_cutoff (hk : 1 ≤ k) (hu : Low (k+1) (K u)) (hv : Low (k+1) (K v))
    (agree : ∀ n < 4*k, A u n = A v n) : ∀ n, A u n = A v n := by
  have lo := (read_cross u v (k+1)).mp (fun n h => agree n (by omega))
  exact population_cutoff u v hk (recover_pop u v hu hv lo) agree

theorem product_sharp (j : ℕ) :
    (∀ x y : Dict (j+3), Low (j+4) (K x) → Low (j+4) (K y) →
      (∀ n ≤ 4*j+11, A x n = A y n) → ∀ n, A x n = A y n) ∧
    (∃ x y : Dict (j+3), Low (j+4) (K x) ∧ Low (j+4) (K y) ∧
      (∀ n < 4*j+11, A x n = A y n) ∧ A y (4*j+11) = A x (4*j+11) + 1) := by
  constructor
  · intro x y hx hy h
    exact product_cutoff x y (by omega) hx hy (fun i hi => h i (by omega))
  obtain ⟨x,y,hx,hy,w⟩ := (sharp_short j).2
  exact ⟨x,y,low_le (K_low x hx) (by unfold r; omega),
    low_le (K_low y hy) (by unfold r; omega),w⟩

theorem population_sharp (j : ℕ) :
    (∀ x y : Dict (j+3), Pop x = Pop y →
      (∀ n ≤ 4*j+11, A x n = A y n) → ∀ n, A x n = A y n) ∧
    (∃ x y : Dict (j+3), Pop x = Pop y ∧
      (∀ n < 4*j+11, A x n = A y n) ∧ A y (4*j+11) = A x (4*j+11) + 1) := by
  constructor
  · intro x y p h
    exact population_cutoff x y (by omega) p (fun i hi => h i (by omega))
  obtain ⟨x,y,hx,hy,g,w⟩ := (product_sharp j).2
  have lo := (read_cross x y (j+4)).mp (fun n h => g n (by omega))
  exact ⟨x,y,recover_pop x y hx hy lo,g,w⟩

#print axioms population_sharp
#print axioms population_cutoff
#print axioms product_sharp
end
end Avoidance.Rigidity
