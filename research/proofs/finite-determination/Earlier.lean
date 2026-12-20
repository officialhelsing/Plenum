import Adjacent
import ExchangeCutoff

namespace Rim
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity Avoidance.Single
open Boundary.TwoEnds PowerSeries
noncomputable section
variable {k h : ℕ} (u v : Dict k)
set_option maxHeartbeats 2000000

theorem next_mul {f g : Series} (hf : Low h f) (hg : Low h g) :
    coeff (h+h+1) (f*g) = coeff h f * coeff (h+1) g + coeff (h+1) f * coeff h g := by
  let F : Finset (ℕ × ℕ) := {(h,h+1),(h+1,h)}
  have sub : F ⊆ Finset.antidiagonal (h+h+1) := by
    intro z hz
    simp [F] at hz
    rcases hz with rfl|rfl <;> rw [Finset.mem_antidiagonal] <;> dsimp <;> omega
  rw [coeff_mul,← Finset.sum_subset sub]
  · simp [F]
  · rintro ⟨a,b⟩ e ne
    have eq : a+b=h+h+1 := Finset.mem_antidiagonal.mp e
    simp [F] at ne
    by_cases lt : a < h
    · simp [hf a lt]
    have lt' : b < h := by omega
    simp [hg b lt']

theorem zero_s (j : ℕ) (z : coeff j (Pop u) = 0) : coeff j (Contrast.S u) = 0 := by
  have aa := bounds u.p u.p j
  have ab := bounds u.p u.q j
  have ba := bounds u.q u.p j
  have bb := bounds u.q u.q j
  simp only [Pop,Contrast.S,signedSum,a,b,c,d,map_add,map_sub] at z ⊢
  omega

theorem next_digit (fu : First u h) (fv : First v h)
    (pre : Low (h+h+2) (R u v)) (p : Low (h+h+1) (Pop u - Pop v))
    (sign : coeff h (Contrast.S u) = coeff h (Contrast.S v))
    (quiet : ∀ i, 0<i → i<h → coeff i (Pop u) = 0 ∧ coeff i (Pop v) = 0) :
    2 * (coeff (h+h+1) (Pop u)-coeff (h+h+1) (Pop v)) =
       coeff (h+h+1) (K u) - coeff (h+h+1) (K v) := by
  have same : Low 2 (Contrast.S u-Contrast.S v) := by
    intro j hj
    rw [map_sub,sub_eq_zero]
    by_cases a : j=0
    · rw [a,coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,start_S,start_S]
    have hp := first_positive u fu
    by_cases b : j = h
    · rwa [b]
    have z := quiet j (by omega) (by omega)
    rw [zero_s u _ z.1,zero_s v _ z.2]
  have km : Low (h+h+1) (K u - K v) := by
    intro j hj
    rw [map_sub,sub_eq_zero]
    by_cases lt : j < h+h
    · rw [low_none u fu.1 j lt,low_none v fv.1 j lt]
    rw [show j = h+h by omega,(first_digits u fu).2.2.2,(first_digits v fv).2.2.2,sign]
  have t := pre.sub ((low_none v fv.1).mul same)
  have eq : R u v - K v * (Contrast.S u-Contrast.S v) =
      (Pop u-Pop v)*(Contrast.S u*Contrast.S v) - (K u-K v)*Contrast.S v := by
    rw [decompose]; ring
  rw [eq] at t
  have empty (a : Series) : Low 0 a := by intro j hj; omega
  have x := leading p (empty (Contrast.S u*Contrast.S v))
  have y := leading km (empty (Contrast.S v))
  simp only [Nat.add_zero,coeff_zero_eq_constantCoeff_apply,map_mul,start_S,map_sub] at x y
  have e := t (h+h+1) (by omega)
  rw [map_sub,x,y] at e
  omega

def Early (u v : Dict k) := ∃ h, 0<h ∧ h+h+4 ≤ k ∧
  coeff h (Pop u) = 1 ∧ coeff h (Pop v) = 1 ∧
  ∀ i, 0<i → i<h → coeff i (Pop u) = 0 ∧ coeff i (Pop v) = 0

theorem nearer (hk : 3 ≤ k) (pre : ∀ n < 4*k, A u n = A v n)
    (diff : ¬∀ n, A u n = A v n) (tags : Forced u v) : Early u v := by
  obtain ⟨ru,rv,_,b₁,a₁,a₂,b₂,tie⟩ := tags
  obtain ⟨h,hp,room,su,sv,quiet⟩ := Exchange.obstruction u v (by omega) pre diff
  have fu : First u h := by
    refine ⟨?_,su⟩
    intro i lt
    by_cases e : i=0
    · rw [e,origin_two]; decide
    · rw [(quiet i (by omega) lt).1]; decide
  have lo := (read_cross u v (h+h+2)).mp (fun n hn => pre n (by omega))
  obtain ⟨fv,p,eq⟩ := first_fork u v fu (low_le lo (by omega))
  have sa := (first_digits u fu).2.2.1
  have sb := (first_digits v fv).2.2.1
  unfold pop at a₂ b₂ tie
  have le : h+h < k-2 := by
    by_contra! ge
    rcases ge.eq_or_lt with e|lt
    · rw [e] at a₂ b₂; omega
    · have z := p (k-2) lt
      rw [map_sub,a₂,b₂] at z; omega
  refine ⟨h,hp,?_,su,sv,quiet⟩
  by_contra! bad
  rw [show k-3=h+h by omega] at tie
  have sign : coeff h (Contrast.S u) = coeff h (Contrast.S v) := by omega
  have p' : Low (h+h+1) (Pop u - Pop v) := by
    intro j hj
    by_cases lt : j < h+h
    · exact p j lt
    rw [show j=h+h by omega,map_sub,tie,sub_self]
  have z := next_digit u v fu fv lo p' sign quiet
  have first := first_digits u fu
  have second := first_digits v fv
  rw [K,K,next_mul first.1 first.2.1,next_mul second.1 second.2.1] at z
  rw [show k-2=h+h+1 by omega] at a₂ b₂
  have x := edge_cap u ru (clear_of u (by omega) (.inl a₁)) (by omega) su
  have y := edge_cap v rv (clear_of v (by omega) (.inr b₁)) (by omega) sv
  dsimp only at x y
  omega

theorem tight (hk : 3 ≤ k) (pre : ∀ n < 4*k, A u n = A v n)
    (gap : (A u (4*k) : ℤ) - A v (4*k) = 2 ∨ (A u (4*k) : ℤ) - A v (4*k) = -2) :
    (Forced u v ∨ Forced v u) ∧ Early u v := by
  have diff : ¬∀ n, A u n = A v n := by intro e; have := e (4*k); omega
  have z := two_gap u v hk pre gap
  refine ⟨z,?_⟩
  rcases z with z|z
  · exact nearer u v hk pre diff z
  · obtain ⟨h,hp,le,sv,su,quiet⟩ := nearer v u hk (fun n hn => (pre n hn).symm)
      (fun e => diff (fun n => (e n).symm)) z
    exact ⟨h,hp,le,su,sv,fun i pi li => (quiet i pi li).symm⟩
#print axioms tight
end
end Rim
