import SplitSharp
namespace Avoidance.OpenPair
open Avoidance.Words Avoidance.Overlap Avoidance.LongDelay PowerSeries
noncomputable section

theorem leading {a b : Series} {i j : ℕ} (p : Low i a) (q : Low j b) :
    coeff (i+j) (a*b) = coeff i a * coeff j b := by
  rw [coeff_mul,Finset.sum_eq_single (i,j)]
  · rintro ⟨x,y⟩ mem ne
    have sum : x+y=i+j := Finset.mem_antidiagonal.mp mem
    by_cases hx : x < i
    · simp [p x hx]
    have hy : y < j := by
      by_contra! he
      have : x=i := by omega
      have : y=j := by omega
      subst x; subst y; contradiction
    simp [q y hy]
  · simp

theorem first_nonzero {a : Series} (h : a ≠ 0) : ∃ i, Low i a ∧ coeff i a ≠ 0 := by
  classical
  have ex : ∃ i, coeff i a ≠ 0 := by
    by_contra! z
    apply h
    ext i
    simp [z]
  exact ⟨Nat.find ex,fun _ hi => not_ne_iff.mp (Nat.find_min ex hi),Nat.find_spec ex⟩

theorem product_zero {a b : Series} (h : a*b = 0) : a = 0 ∨ b = 0 := by
  by_contra! ne
  obtain ⟨i,p,x⟩ := first_nonzero ne.1
  obtain ⟨j,q,y⟩ := first_nonzero ne.2
  have e := leading p q
  rw [h,map_zero] at e
  exact mul_ne_zero x y e.symm

variable {m : ℕ} (u v : Pair m)

def SameProfile : Prop :=
  (B u = B v ∧ D u = D v) ∨ (B u = D v ∧ D u = B v)

theorem profile_iff :
    (∀ n, counts u n = counts v n) ↔ SameProfile u v := by
  constructor
  · intro eq
    have t := (two_samples u v).mp ⟨eq _,eq _⟩
    have e : avoid v = avoid u := by
      ext i
      rw [obs,obs,eq]
    have cr := cross u v t
    rw [e,sub_self,mul_zero] at cr
    have z : Z^m ≠ 0 := by
      intro he
      have bad := congrArg (coeff (R := ℤ) m) he
      rw [coeff_X_pow,map_zero,if_pos rfl] at bad
      contradiction
    have r : rate u ≠ 0 := by
      intro he
      have bad := rate_start u
      rw [he,map_zero] at bad
      contradiction
    have pr := (product_zero ((product_zero cr.symm).resolve_left z)).resolve_left r
    rw [split_factor u v t] at pr
    unfold total at t
    rcases product_zero pr with h|h
    · have b := sub_eq_zero.mp h
      rw [b] at t
      exact Or.inl ⟨b,add_left_cancel t⟩
    · have d := sub_eq_zero.mp h
      rw [d,add_comm (B u)] at t
      exact Or.inr ⟨add_left_cancel t,d⟩
  · intro eq
    rcases eq with ⟨a,b⟩|⟨a,b⟩
    · exact equal_all u v (by rw [total,total,a,b]) (by rw [delta_eq,delta_eq,a,b])
    · exact equal_all u v (by rw [total,total,a,b,add_comm])
        (by rw [delta_eq,delta_eq,a,b,mul_comm])

/-- The common observation is a complete test on a family exactly when
    its overlap-sum map has no unresolved split on that family. -/
theorem two_test (F : Set (Pair m)) :
    (∀ u ∈ F, ∀ v ∈ F, counts u (m+m-2) = counts v (m+m-2) →
      counts u (m+m-1) = counts v (m+m-1) → ∀ n, counts u n = counts v n) ↔
    (∀ u ∈ F, ∀ v ∈ F, total u = total v → SameProfile u v) := by
  constructor
  · intro ok u hu v hv t
    have h := (two_samples u v).mpr t
    exact (profile_iff u v).mp (ok u hu v hv h.1 h.2)
  · intro ok u hu v hv a b
    exact (profile_iff u v).mpr (ok u hu v hv ((two_samples u v).mp ⟨a,b⟩))

#print axioms profile_iff
#print axioms two_test
end
end Avoidance.OpenPair
