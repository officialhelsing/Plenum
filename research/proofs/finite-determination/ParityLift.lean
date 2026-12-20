import ExchangeCutoff
namespace Exchange.Fork
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single
noncomputable section
variable {k h i r j t N : ℕ}
set_option maxHeartbeats 900000

variable {D H S T : Series}

theorem divProduct {d : ℤ} (a : Series) (b : Series)
    (l : ∀ j ≤ i, d ∣ coeff j b) : d ∣ coeff i (a*b) := by
  rw [coeff_mul]
  apply Finset.dvd_sum
  rintro ⟨x,y⟩ mem
  have sum : x+y=i := Finset.mem_antidiagonal.mp mem
  exact dvd_mul_of_dvd_right (l y (by omega)) _

theorem divRecover {d : ℤ} (one : coeff 0 D = 1) (e : ∀ j < N, d ∣ coeff j (D*H)) :
    ∀ j < N, d ∣ coeff j H := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have z := e j hj
    have q : (0,j) ∈ Finset.antidiagonal j := by simp
    rw [coeff_mul,← Finset.add_sum_erase _ _ q] at z
    simp only [one,one_mul] at z
    apply (dvd_add_left ?_).mp z
    apply Finset.dvd_sum
    rintro ⟨x,y⟩ mem
    obtain ⟨ne,hit⟩ := Finset.mem_erase.mp mem
    have sum : x+y=j := Finset.mem_antidiagonal.mp hit
    have small : y<j := by
      by_contra! bad
      exact ne (Prod.ext (by simp; omega) (by simp; omega))
    exact dvd_mul_of_dvd_right (ih y small (by omega)) _

theorem fold (one : coeff 0 D = 1) (start : coeff 0 S = 2)
    (eq : Low N (D*H-S*T)) (lt : t<N) (pre : Low t H) :
    Low t T ∧ coeff t H = 2 * coeff t T := by
  have l : Low t (S*T) := by
    have z := low_le eq lt.le
    have p := pre.right D
    rw [mul_comm] at p
    intro j hj
    have a := z j hj
    rw [map_sub,p j hj] at a
    omega
  have c : constantCoeff S ≠ 0 := by rw [coeff_zero_eq_constantCoeff_apply] at start; omega
  have before := cancel_low c l
  have z := eq t lt
  have h0 (f : Series) : Low 0 f := fun j hj => by omega
  have a := leading (h0 D) pre
  have b := leading (h0 S) before
  simp only [zero_add,one,start,one_mul] at a b
  rw [map_sub,sub_eq_zero,a,b] at z
  exact ⟨before,z⟩

theorem foldBelow (eq : Low N (D*H-S*T)) (room : h+t<N)
    (gap : Low h (S-2)) (l : Low t T) :
    ∀ j < h+t, coeff j (D*H) = 2 * coeff j T := by
  intro j hj
  have z := eq j (by omega)
  have a := gap.mul l j hj
  rw [sub_mul,two_mul,map_sub,map_add] at a
  rw [map_sub] at z
  omega

theorem firstJump (eq : Low N (D*H-S*T)) (room : h+t<N)
    (gap : Low h (S-2)) (l : Low t T) :
    coeff (h+t) (D*H) =
      2 * coeff (h+t) T + coeff h (S-2) * coeff t T := by
  have z := eq (h+t) room
  have a := leading gap l
  rw [sub_mul,two_mul,map_sub,map_add] at a
  rw [map_sub] at z
  omega

theorem noLate (one : coeff 0 D = 1)
    (eq : Low N (D*H-S*T)) (room : h+(h+t)<N)
    (gap : Low h (S-2)) (sg : coeff h (S-2) = 1 ∨ coeff h (S-2) = -1)
    (l : Low t T) (size : -2 ≤ coeff t T ∧ coeff t T ≤ 2)
    (hi : High (h+t) H) : coeff t T = 0 := by
  have sub := foldBelow eq (by omega : h+t<N) gap l
  have evenH : ∀ j, (2:ℤ) ∣ coeff j H := by
    have d : ∀ j < h+t, (2:ℤ) ∣ coeff j (D*H) := fun j lt => by rw [sub j lt]; omega
    intro j
    by_cases b : j < h+t
    · exact divRecover one d j b
    · rw [hi j (by omega)]; simp
  have evenT : ∀ j ≤ h+t, (2:ℤ) ∣ coeff j T := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have a := odd_step (T:=T) (j:=j) gap (fun i l => ih i l (by omega))
      have b := eq (h+j) (by omega)
      have d := divProduct (i:=h+j) (d:=2) D H (fun i _ => evenH i)
      rw [map_sub] at b
      rw [sub_mul,two_mul,map_sub,map_add] at a
      rcases sg with e|e <;> rw [e] at a <;> omega
  have fourH : ∀ j, (4:ℤ) ∣ coeff j H := by
    have d : ∀ j < h+t, (4:ℤ) ∣ coeff j (D*H) := by
      intro j lt
      have := evenT j lt.le
      rw [sub j lt]; omega
    intro j
    by_cases b : j < h+t
    · exact divRecover one d j b
    · rw [hi j (by omega)]; simp
  have x := firstJump eq (by omega : h+t<N) gap l
  have y := divProduct (i:=h+t) (d:=4) D H (fun i _ => fourH i)
  have z := evenT (h+t) le_rfl
  rcases sg with e|e <;> rw [e] at x <;> omega

#print axioms noLate
end
end Exchange.Fork

