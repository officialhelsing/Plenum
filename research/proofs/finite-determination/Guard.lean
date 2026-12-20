import ExchangeCutoff
import ExactRecovery
namespace Exchange
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single
noncomputable section
variable {k h i r j : ℕ}
set_option maxHeartbeats 900000

/-- Inspect only the earliest positive shift with any match, if one
    exists. Subsequent singleton shifts do not violate this condition. -/
def Guard (u : Dict k) (t : ℕ) : Prop :=
  ∀ j, 0 < j → j < t → (∀ i, 0 < i → i < j → coeff i (Pop u) = 0) →
    coeff j (Pop u) ≠ 1

theorem from_none {u : Dict k} {t : ℕ} (e : NoneBefore u t) : Guard u t :=
  fun j _ lt _ => e j lt

theorem recover_guard (u v : Dict k) (g : Guard u ((k+1)/2))
    (pre : ∀ n < 2*(k+1), A u n = A v n) : Pop u = Pop v := by
  classical
  by_cases s : Safe u
  · exact fast_recovery u v s pre
  have ex : ∃ h, h+h < k ∧ coeff h (Pop u) = 1 := by
    by_contra! no
    exact s no
  let h := Nat.find ex
  obtain ⟨room,sing⟩ := Nat.find_spec ex
  have f : First u h := by
    refine ⟨?_,sing⟩
    intro j lt a₁
    exact Nat.find_min ex lt ⟨by omega,a₁⟩
  by_contra bad
  apply g h (first_positive u f) (by omega) _ sing
  intro i pos sm
  by_contra nz
  exact bad (exchange_recovery u v f room pos sm nz pre)

/-- A sharp two-parameter recovery statement for arbitrary comparison
    dictionaries. Necessity follows by inclusion from the earlier result. -/
theorem exact_guard (k t N : ℕ) (hk : 3 ≤ k) :
    (∀ u v : Dict k, Guard u t → (∀ i < N, A u i = A v i) → Pop u = Pop v) ↔
      ((k+1)/2 ≤ t ∧ 2*(k+1) ≤ N) := by
  constructor
  · intro all
    apply (exact_window k t N hk).mp
    exact fun u v h => all u v (from_none h)
  · rintro ⟨tmin,nmin⟩ u v g pre
    exact recover_guard u v (fun i pos lt => g i pos (by omega))
      (fun n lt => pre n (by omega))

theorem guard_cutoff (u v : Dict k) (hk : 1 ≤ k) (g : Guard u ((k+1)/2))
    (pre : ∀ n < 4*k, A u n = A v n) : ∀ n, A u n = A v n :=
  population_cutoff u v hk (recover_guard u v g (fun n hn => pre n (by omega))) pre

theorem guard_sharp (j : ℕ) :
    (∀ u v : Dict (j+3), Guard u ((j+4)/2) →
      (∀ n ≤ 4*j+11, A u n = A v n) → ∀ n, A u n = A v n) ∧
    (∃ u v : Dict (j+3), Guard u ((j+4)/2) ∧ Guard v ((j+4)/2) ∧
      (∀ n < 4*j+11, A u n = A v n) ∧ A v (4*j+11) = A u (4*j+11) + 1) := by
  constructor
  · intro u v g pre
    exact guard_cutoff u v (by omega) g (fun i hi => pre i (by omega))
  · obtain ⟨u,v,a₁,b₁,w⟩ := (single_sharp j).2
    exact ⟨u,v,fun i _ le _ => a₁ i (by omega),fun i _ le _ => b₁ i (by omega),w⟩

#print axioms recover_guard
#print axioms exact_guard
#print axioms guard_sharp
end
end Exchange

