import RimProduct
namespace Rim
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity Avoidance.Single
open Boundary.TwoEnds PowerSeries
noncomputable section
variable {k : ℕ} (u v : Dict k)
set_option maxHeartbeats 1800000

theorem algebra (e f s a b c d : ℤ) (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1)
    (hs : e*s = 2 ∨ e*s = -2) (ha : 0 ≤ a ∧ a ≤ 2) (hb : 0 ≤ b ∧ b ≤ 2)
    (hc : 0 ≤ c ∧ c ≤ 2) (hd : 0 ≤ d ∧ d ≤ 2)
    (p : (2-0)*(2*e*0 + s*(2*f)) + (a-b)*(2*e*(2*f)) = 0)
    (q : (2-0)*(2*e*(-f*b) + s*0 + e*a*(2*f)) +
      (a-b)*(2*e*0 + s*(2*f)) + (c-d)*(2*e*(2*f)) = 0) :
    e*s = -2 ∧ a = 2 ∧ b = 0 ∧ c = d := by
  have ss : s = 2 ∨ s = -2 := by rcases he with rfl|rfl <;> omega
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> rcases ss with rfl|rfl <;>
    norm_num at p q ⊢ <;> omega

def Forced (u v : Dict k) : Prop :=
  Regular u ∧ Regular v ∧
  pop u 1 = 2 ∧ pop v 1 = 0 ∧ sig u 1 = -2 ∧
  pop u 2 = 2 ∧ pop v 2 = 0 ∧ pop u 3 = pop v 3

theorem forced (hk : 3 ≤ k) (pre : ∀ n < 4*k, A u n = A v n)
    (hu : rich u) (hv : bare v) : Forced u v := by
  obtain ⟨pu,su,au⟩ := (classify u (by omega) hu.1).1 hu.2
  obtain ⟨pv,sv,av⟩ := (classify v (by omega) hv.1).2 hv.2
  have ru := regular u hu.1
  have rv := regular v hv.1
  have hu₂ := inner u (by omega) _ au
  have hv₂ := inner v (by omega) _ av
  have zu := (all_high u).2.2.2
  have zv := (all_high v).2.2.2
  have z : High (2*k+1) (Contrast.S u * Contrast.S v) := zu.mul zv (by omega)
  have hpop : High (k-1+1) (Pop u - Pop v) := by
    have last : coeff k (Pop u-Pop v) = 0 := by
      rw [map_sub,last_two u hu.1,last_two v hv.1,sub_self]
    exact fun n hn => ((all_high u).1.sub (all_high v).1).shorten last n (by omega)
  have t₀ := top0 zu zv (by omega) (by omega)
  have t₁ := top1 zu zv (by omega) (by omega)
  have t₂ := top2 zu zv (by omega) (by omega)
  rw [← two_mul,Nat.sub_zero] at t₀
  rw [← two_mul] at t₁ t₂
  have p := vanish u v hk pre hu hv (k-1+2*k-1) (by omega) (by omega)
  have q := vanish u v hk pre hu hv (k-1+2*k-2) (by omega) (by omega)
  rw [top1 hpop z (by omega) (by omega)] at p
  rw [top2 hpop z (by omega) (by omega)] at q
  unfold pop at pu pv hu₂ hv₂
  simp only [t₀,t₁,t₂,(capS u).top,(capS v).top,sv,hu₂,hv₂,map_sub,pu,pv,
    show k-1-1=k-2 by omega,show k-1-2=k-3 by omega] at p q
  have all := algebra (orientation u) (orientation v) (coeff (k-1) (Contrast.S u))
    (pop u 2) (pop v 2) (pop u 3) (pop v 3) hu.1 hv.1 su
    (limits u ru 2) (limits v rv 2) (limits u ru 3) (limits v rv 3) p q
  exact ⟨ru,rv,pu,pv,all⟩

/-- The largest possible signed gap constrains both actual word dictionaries. -/
theorem two_gap (hk : 3 ≤ k) (pre : ∀ n < 4*k, A u n = A v n)
    (gap : (A u (4*k) : ℤ) - A v (4*k) = 2 ∨ (A u (4*k) : ℤ) - A v (4*k) = -2) :
    Forced u v ∨ Forced v u := by
  rw [last_value u v (by omega) pre] at gap
  rcases kinds u v (by omega) gap with h|h
  · exact .inl (forced u v hk pre h.1 h.2)
  · exact .inr (forced v u hk (fun n hn => (pre n hn).symm) h.1 h.2)

theorem one_gap (hk : 3 ≤ k) (pre : ∀ n < 4*k, A u n = A v n)
    (no : ¬(Forced u v ∨ Forced v u)) :
    -1 ≤ (A u (4*k) : ℤ) - A v (4*k) ∧ (A u (4*k) : ℤ) - A v (4*k) ≤ 1 := by
  have bnd := bounded u v (by omega) pre
  have h := mt (two_gap u v hk pre) no
  omega

#print axioms two_gap
#print axioms one_gap
end
end Rim
