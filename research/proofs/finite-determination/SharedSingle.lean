import FirstSingle

namespace Avoidance.Single
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
noncomputable section
variable {k : ℕ} (u v : Dict k) {h n : ℕ}

/-- A truncated version of recovery of total overlap counts. -/
theorem total_prefix (pre : NoneBefore u h) (pre' : NoneBefore v h) (bound : n ≤ h+h)
    (lo : Low n (R u v)) : Low n (Pop u - Pop v) := by
  have a := low_le (low_none u pre) bound
  have b := low_le (low_none v pre') bound
  have z := (low_add lo (a.right (Contrast.S v))).sub (b.right (Contrast.S u))
  have eq : R u v + K u * Contrast.S v - K v * Contrast.S u =
      (Contrast.S u * Contrast.S v) * (Pop u - Pop v) := by
    rw [decompose]; ring
  rw [eq] at z
  exact cancel_low (by simp [start_S]) z

theorem inherit_none (pre : NoneBefore u h) (lo : Low h (R u v)) : NoneBefore v h := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi e
    have pos := first_positive v (h := i) ⟨fun j hj => ih j hj (by omega),e⟩
    have z := total_prefix u v (h := i) (n := i+1)
      (fun j hj => pre j (by omega)) (fun j hj => ih j hj (by omega))
      (by omega) (low_le lo (by omega)) i (by omega)
    rw [map_sub,e] at z
    exact pre i hi (by omega)

theorem shared (f : First u h) (lo : Low (h+1) (R u v)) : First v h := by
  have pos := first_positive u f
  have pre' := inherit_none u v f.1 (low_le lo (by omega))
  have z := total_prefix u v f.1 pre' (by omega) lo h (by omega)
  rw [map_sub,f.2] at z
  exact ⟨pre',by omega⟩

theorem first_fork (f : First u h) (lo : Low (h+h+1) (R u v)) :
    First v h ∧ Low (h+h) (Pop u - Pop v) ∧
    2 * (coeff (h+h) (Pop u) - coeff (h+h) (Pop v)) =
      coeff h (Contrast.S u) - coeff h (Contrast.S v) := by
  have g := shared u v f (low_le lo (by omega))
  have p := total_prefix u v f.1 g.1 (le_refl (h+h)) (low_le lo (by omega))
  have z (w : Series) : Low 0 w := fun _ hi => False.elim (by omega)
  have a := leading (low_none u f.1) (z (Contrast.S v))
  have b := leading (low_none v g.1) (z (Contrast.S u))
  have c := leading p (z (Contrast.S u * Contrast.S v))
  simp only [add_zero,coeff_zero_eq_constantCoeff_apply,map_mul,start_S] at a b c
  have e := lo (h+h) (by omega)
  rw [decompose,map_add,map_sub,c,a,b,map_sub,(first_digits u f).2.2.2,
    (first_digits v g).2.2.2] at e
  exact ⟨g,p,by omega⟩

theorem bit_total (x y z w : Bool) :
    (2:ℤ) ∣ matchBit x z + matchBit x w + (matchBit y z + matchBit y w) := by
  cases x <;> cases y <;> cases z <;> cases w <;> decide

theorem even_last : (2:ℤ) ∣ coeff k (Pop u) := by
  simp only [Pop,a,b,c,d,map_add,
    (corr_cap k _ _ u.hp (nonempty_p u)).top,
    (corr_cap k _ _ u.hp (nonempty_q u)).top,
    (corr_cap k _ _ u.hq (nonempty_p u)).top,
    (corr_cap k _ _ u.hq (nonempty_q u)).top,edge]
  exact bit_total _ _ _ _

/-- At the boundary 2h=k the two possible signs cannot cause a change in
    the number of endpoint matches. The amount of change is at most one. -/
theorem boundary (f : First u h) (e : h+h = k) (lo : Low (k+1) (R u v)) :
    Pop u = Pop v := by
  subst k
  obtain ⟨g,p,r⟩ := first_fork u v f lo
  have a := even_last u
  have b := even_last v
  have x := (first_digits u f).2.2.1
  have y := (first_digits v g).2.2.1
  apply sub_eq_zero.mp
  apply glue _ ((all_high u).1.sub (all_high v).1)
  intro i hi
  by_cases lt : i < h+h
  · exact p i lt
  have : i = h+h := by omega
  rw [this,map_sub]
  omega

#print axioms shared
#print axioms first_fork
#print axioms boundary
end
end Avoidance.Single
