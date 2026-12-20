import TraceGap
namespace Exchange.Fork
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single
noncomputable section
variable {k h i r j t N : ℕ}
set_option maxHeartbeats 900000

variable (u v : Dict k)

theorem det_origin : coeff 0 (Det u) = 1 := by
  have eq := factor u
  have g := congrArg (coeff 0) eq
  rw [show (4:Series) = 2+2 by norm_num,add_mul,two_mul,map_add,map_add,map_sub] at g
  have l := leading (a:=Pop u) (i:=0) (fun _ i => by omega)
    (b:=Contrast.S u) (j:=0) (fun _ i => by omega)
  have z := low_none u (h:=1) (by
    intro i hi
    rw [show i=0 by omega,origin_two]
    decide)
  have a₁ := z 0 (by omega)
  have zero : coeff 0 (Contrast.S u) = 2 := by rw [coeff_zero_eq_constantCoeff_apply,start_S]
  rw [zero_add,origin_two,zero] at l
  omega

theorem det_high : High (2*k+1) (Det u) := by
  have f (p q : Word) (hp : p.length=k+1) (nq : q≠[]) : High (k+1) (corr p q) :=
    fun i hi => (corr_cap k p q hp nq).above i hi
  exact ((f _ _ u.hp (nonempty_p u)).mul (f _ _ u.hq (nonempty_q u)) (by omega)).sub
        ((f _ _ u.hp (nonempty_q u)).mul (f _ _ u.hq (nonempty_p u)) (by omega))

theorem gap_eq (pre : ∀ n < 4*k, A u n = A v n) :
    Low (3*k-1) (Det u*(Contrast.S u-Contrast.S v)-Contrast.S u*(Det u-Det v)) := by
  intro j hj
  have g := (read_cross u v (3*k-1)).mp (fun n hn => pre n (by omega)) j hj
  have eq : R u v = -4*(Det u*(Contrast.S u-Contrast.S v)-Contrast.S u*(Det u-Det v)) := by
    unfold Contrast.R;ring
  rw [eq,neg_mul,show (4:Series) = 2+2 by norm_num,add_mul,two_mul,map_neg,map_add,map_add] at g
  omega

theorem must_split (hk : 2 ≤ k) (pre : ∀ n < 4*k, A u n = A v n)
    (diff : ¬∀ n, A u n = A v n) : ∃ t, coeff t (Contrast.S u-Contrast.S v) ≠ 0 := by
  by_contra! no
  have eq : Contrast.S u = Contrast.S v := by
    ext j
    have z := no j
    rwa [map_sub,sub_eq_zero] at z
  have z := gap_eq u v pre
  rw [eq,sub_self,mul_zero,zero_sub] at z
  have p : Low (2*k+1) (Contrast.S v*(Det u-Det v)) := by
    intro j hj
    have a₁ := z j (by omega)
    rwa [map_neg,neg_eq_zero] at a₁
  have d₁ := sub_eq_zero.mp (glue (cancel_low (by simp [start_S]) p)
    ((det_high u).sub (det_high v)))
  exact diff (equal_if u v (by rw [Contrast.R,eq,d₁,sub_self,mul_zero]))

theorem signed_gap (empty : ∀ i, 0<i → i<h → coeff i (Pop u)=0) :
    Low h (Contrast.S u-2) := by
  intro i lt
  rw [map_sub]
  by_cases z : i=0
  · rw [z,coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,start_S,map_ofNat,
      sub_self]
  have p := empty i (by omega) lt
  have aa := bounds u.p u.p i
  have bb := bounds u.p u.q i
  have cc := bounds u.q u.p i
  have dd := bounds u.q u.q i
  rw [show (2:Series) = 1+1 by norm_num,map_add,coeff_one,if_neg z]
  simp only [Pop,Contrast.S,a,b,c,d,signedSum,map_sub,map_add] at p ⊢
  omega

theorem singleParity (i : ℕ) : (coeff i (Pop u) = 1) ↔ ¬ (2:ℤ) ∣ coeff i (Contrast.S u) := by
  constructor
  · intro e
    have g := (sign_at u e).1
    omega
  · intro e
    have z := unique_trace u (t:=i) (by omega) le_rfl
    have size := signed_bound u i
    have rel : coeff i (Pop u) + coeff i (Contrast.S u) = 2*coeff i (a u+d u) := by
      simp only [Pop,Contrast.S,signedSum,a,b,c,d,map_add,map_sub]; ring
    omega

theorem bump (fu : First u h) (fv : First v h) (room : h+h < k)
    (early : ∀ i, 0<i → i<h → coeff i (Pop u)=0 ∧ coeff i (Pop v)=0)
    (pre : ∀ n < 4*k, A u n = A v n)
    (low : Low t (Contrast.S u-Contrast.S v)) (nz : coeff t (Contrast.S u-Contrast.S v)≠0) :
    h ≤ t ∧ h+t < k ∧
    (coeff t (Contrast.S u-Contrast.S v) = 2 ∨ coeff t (Contrast.S u-Contrast.S v) = -2) ∧
    (∀ j<h+t, coeff j (Pop u) = 1 ↔ coeff j (Pop v) = 1) ∧
    (coeff (h+t) (Pop u) = 1 ↔ coeff (h+t) (Pop v) ≠ 1) := by
  have pos := first_positive u fu
  have g := signed_gap u (fun i pi hi => (early i pi hi).1)
  have g' := signed_gap v (fun i pi hi => (early i pi hi).2)
  have ht : h≤t := by
    by_contra! bad
    have x := g t bad
    have y := g' t bad
    rw [map_sub] at x y nz
    omega
  have cap := (all_high u).2.2.2.sub (all_high v).2.2.2
  have tk : t≤k := by
    by_contra! bad
    exact nz (cap t bad)
  have sign : coeff h (Contrast.S u-2) = 1 ∨ coeff h (Contrast.S u-2) = -1 := by
    have a₁ := (sign_at u fu.2).1
    simp only [map_sub,show (2:Series)=1+1 by norm_num,map_add,coeff_one,
      if_neg (by omega : h≠0)]
    omega
  have eq := gap_eq u v pre
  have s0 : coeff 0 (Contrast.S u) = 2 := by rw [coeff_zero_eq_constantCoeff_apply,start_S]
  obtain ⟨dt,half⟩ := fold (det_origin u) s0 eq (by omega : t<3*k-1) low
  have near : h+t≤k := by
    by_contra! far
    have a₁ := signed_bound u t
    have b₁ := signed_bound v t
    have size : -2 ≤ coeff t (Det u-Det v) ∧ coeff t (Det u-Det v) ≤ 2 := by
      rw [map_sub] at half
      omega
    have zero := noLate (det_origin u) eq (by omega) g sign dt size (fun j hj => cap j (by omega))
    omega
  have unit := unit_diff u v fu fv ht near low nz half
  have old : ∀ i < h+t, (2:ℤ) ∣ coeff i (Contrast.S u-Contrast.S v) := by
    apply divRecover (det_origin u)
    intro i hi
    rw [foldBelow eq (by omega : h+t<3*k-1) g dt i hi];omega
  have hit := firstJump eq (by omega : h+t<3*k-1) g dt
  have step := odd_step (X:=Det u) (T:=Contrast.S u-Contrast.S v)
    (h:=0) (j:=h+t) (fun _ hi => by omega) old
  rw [zero_add,det_origin,one_mul] at step
  have odd : ¬ (2:ℤ) ∣ coeff (h+t) (Contrast.S u-Contrast.S v) := by
    rcases sign with e|e <;> rw [e] at hit <;> omega
  have opposite : coeff (h+t) (Pop u) = 1 ↔ coeff (h+t) (Pop v) ≠ 1 := by
    rw [map_sub] at odd
    rw [ne_eq,singleParity,singleParity]
    omega
  have strict : h+t<k := by
    by_contra! bad
    rw [show h+t=k by omega] at opposite
    have x := even_last u
    have y := even_last v
    omega
  refine ⟨ht,strict,by omega,?_,opposite⟩
  intro j hj
  have p := old j hj
  rw [map_sub] at p
  rw [singleParity,singleParity]
  omega

#print axioms must_split
#print axioms bump
end
end Exchange.Fork

