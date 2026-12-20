import WindowProfile
namespace Exchange
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single
noncomputable section
variable {k h i r j : ℕ}
set_option maxHeartbeats 900000

variable (u v : Dict k)

theorem matchSigned (fu : First u h) (fv : First v h)
    (room : h+h < k) (p : Low (h+h) (Pop u - Pop v))
    (su : Profile u i r) (sv : Profile v i r) (eq : h=i+r)
    (sg : coeff h (Contrast.S u) = coeff h (Contrast.S v)) :
    Low (k+1-h) (Contrast.S u - Contrast.S v) := by
  subst h
  intro j hj
  rw [map_sub,sub_eq_zero]
  by_cases o : j=0
  · rw [o,coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,start_S,start_S]
  rcases lt_trichotomy j (i+r) with lt|e|gt
  · have hp := p j (by omega)
    rw [map_sub,sub_eq_zero] at hp
    rw [(earlier u fu room (by omega) lt).2.2.2.1,
        (earlier v fv room (by omega) lt).2.2.2.1,hp]
  · rw [e,sg]
  · have a₁ := su j gt (by omega)
    have b₁ := sv j gt (by omega)
    rw [sg] at a₁
    split at a₁ <;> rename_i z
    · rw [if_pos z] at b₁
      exact a₁.2.2.trans b₁.2.2.symm
    · rw [if_neg z] at b₁
      exact a₁.2.2.trans b₁.2.2.symm

private theorem entry (su : Profile u i r)
    (jl : i+r ≤ j) (ju : j+(i+r) ≤ k) :
    (coeff j (Rows u) = if j = i+r ∨ Repeats i r j (coeff (i+r) (Contrast.S u))
      then coeff (i+r) (Rows u) else 0) ∧
    (coeff j (Cols u) = if j = i+r ∨ Repeats i r j (coeff (i+r) (Contrast.S u))
      then coeff (i+r) (Cols u) else 0) := by
  rcases jl.eq_or_lt with e|lt
  · subst j; simp
  · have a₁ := su j lt ju
    simp only [lt.ne',false_or]
    split at a₁ <;> rename_i z
    · rw [if_pos z,if_pos z]; exact ⟨a₁.1,a₁.2.1⟩
    · rw [if_neg z,if_neg z]; exact ⟨a₁.1,a₁.2.1⟩

theorem matchProduct (fu : First u (i+r)) (fv : First v (i+r))
    (su : Profile u i r) (sv : Profile v i r)
    (sg : coeff (i+r) (Contrast.S u) = coeff (i+r) (Contrast.S v)) :
    Low (k+1) (K u - K v) := by
  intro n hn
  rw [map_sub,sub_eq_zero,K,K,coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨l,t⟩ hl
  have e : l+t=n := Finset.mem_antidiagonal.mp hl
  by_cases ll : l < i+r
  · simp [(first_digits u fu).1 l ll,(first_digits v fv).1 l ll]
  by_cases lt : t < i+r
  · simp [(first_digits u fu).2.1 t lt,(first_digits v fv).2.1 t lt]
  have a₁ := (entry u su (j:=l) (by omega) (by omega)).1
  have a₂ := (entry u su (j:=t) (by omega) (by omega)).2
  have b₁ := (entry v sv (j:=l) (by omega) (by omega)).1
  have b₂ := (entry v sv (j:=t) (by omega) (by omega)).2
  rw [a₁,a₂,b₁,b₂,sg]
  split <;> split <;> simp only [mul_zero,zero_mul,(sign_at u fu.2).2,(sign_at v fv.2).2,sg]

theorem recover (lo : Low (k+1) (R u v)) (km : Low (k+1) (K u-K v))
    (sm : Low (k+1-h) (Contrast.S u-Contrast.S v)) (fv : First v h) :
    Pop u = Pop v := by
  have m := low_le ((low_none v fv.1).mul sm) (show k+1 ≤ h+h+(k+1-h) by omega)
  have z := (low_add lo (km.right (Contrast.S v))).sub m
  have eq : R u v + (K u-K v)*Contrast.S v - K v*(Contrast.S u-Contrast.S v) =
      (Contrast.S u*Contrast.S v)*(Pop u-Pop v) := by
    rw [decompose]; ring
  rw [eq] at z
  have nz : constantCoeff (Contrast.S u*Contrast.S v) ≠ 0 := by simp [start_S]
  exact sub_eq_zero.mp (glue (cancel_low nz z) ((all_high u).1.sub (all_high v).1))

/-- A single earlier overlap in either direction forces recovery from the
    first 2m counts, when the first single match occurs at an early shift. -/
theorem exchange_recovery (fu : First u h) (room : h+h<k)
    (pos : 0<i) (sm : i<h) (nz : coeff i (Pop u) ≠ 0)
    (pre : ∀ n < 2*(k+1), A u n = A v n) : Pop u = Pop v := by
  have lo := (read_cross u v (k+1)).mp (fun n hn => pre n (by omega))
  obtain ⟨fv,p,link⟩ := first_fork u v fu (low_le lo (by omega))
  have p₀ := p i (by omega)
  rw [map_sub,sub_eq_zero] at p₀
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le sm.le
  obtain ⟨eu,su⟩ := window u fu room pos (by omega) nz
  obtain ⟨ev,sv⟩ := window v fv room pos (by omega) (by rw [← p₀]; exact nz)
  have sg : coeff (i+r) (Contrast.S u) = coeff (i+r) (Contrast.S v) := by
    have ax := (sign_at u fu.2).1
    have bx := (sign_at v fv.2).1
    omega
  exact recover u v lo (matchProduct u v fu fv su sv sg)
    (matchSigned u v fu fv room p su sv rfl sg) fv

/-- For the original unmodified words, a proper overlap before the first
    singleton on just one side rules out the last possible discrepancy. -/
theorem exchange_cutoff (hk : 1 ≤ k) (fu : First u h)
    (pos : 0<i) (sm : i<h) (nz : coeff i (Pop u) ≠ 0)
    (pre : ∀ n < 4*k, A u n = A v n) : ∀ n, A u n = A v n := by
  by_cases room : h+h<k
  · exact population_cutoff u v hk
      (exchange_recovery u v fu room pos sm nz (fun n hn => pre n (by omega))) pre
  · apply cutoff u v hk _ pre
    intro j hj
    exact fu.1 j (by omega)

theorem obstruction (hk : 1 ≤ k)
    (pre : ∀ n < 4*k, A u n = A v n) (diff : ¬∀ n, A u n = A v n) :
    ∃ h, 0<h ∧ h+h<k ∧ coeff h (Pop u) = 1 ∧ coeff h (Pop v) = 1 ∧
      ∀ i, 0<i → i<h → coeff i (Pop u) = 0 ∧ coeff i (Pop v) = 0 := by
  obtain ⟨h,pos,room,fu,fv,_,_⟩ := joint_obstruction u v hk pre diff
  refine ⟨h,pos,room,fu.2,fv.2,?_⟩
  intro i pi si
  constructor
  · by_contra nz
    exact diff (exchange_cutoff u v hk fu pi si nz pre)
  · by_contra nz
    have a₁ := exchange_cutoff v u hk fv pi si nz (fun n hn => (pre n hn).symm)
    exact diff (fun n => (a₁ n).symm)

#print axioms matchSigned
#print axioms matchProduct
#print axioms exchange_recovery
#print axioms exchange_cutoff
#print axioms obstruction
end
end Exchange

