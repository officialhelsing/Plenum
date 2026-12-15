import TwoSamples

namespace Avoidance.OpenPair
open Avoidance.Words Avoidance.Overlap Avoidance.LongDelay PowerSeries
noncomputable section
variable {m : ℕ} (u v : Pair m)

/- Cap and corr_cap repeat the elementary endpoint calculation of UpperDelay
   under the new namespace so that no previous edition needs changing. -/
/-- A series supported through degree k, with named coefficient at k. -/
structure Cap (s : Series) (k : Nat) (v : ℤ) : Prop where
  above : ∀ n, k < n → coeff n s = 0
  top : coeff k s = v

def matchBit (a b : Bool) : ℤ := if a=b then 1 else 0
def edge (p q : Word) := matchBit (p.getLastD false) (q.headD false)

theorem corr_cap (k : Nat) (p q : Word) (hp : p.length=k+1) (hq : q ≠ []) :
    Cap (corr p q) k (edge p q) := by
  induction k generalizing p with
  | zero =>
    obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil (by intro h; simp [h] at hp : p ≠ [])
    have ht : t=[] := by simpa using hp
    subst t
    cases q with
    | nil => contradiction
    | cons b q =>
      constructor
      · intro n hn
        simp only [corr, mul_zero, add_zero, Avoidance.Overlap.C, coeff_C]
        simp [Nat.ne_of_gt hn]
      · cases a <;> cases b <;> simp [corr,Avoidance.Overlap.C,flag,indicator,edge,matchBit]
  | succ k ih =>
    obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil (by intro h; simp [h] at hp : p ≠ [])
    have ht : t.length=k+1 := by simpa using hp
    have g := ih t ht
    have last : edge (a::t) q = edge t q := by
      cases t with
      | nil => simp at ht
      | cons b t => rfl
    constructor
    · intro n hn
      obtain ⟨i,rfl⟩ : ∃ i, n=i+1 := ⟨n-1,by omega⟩
      simp only [corr,map_add,Avoidance.Overlap.C,coeff_C,coeff_succ_X_mul]
      simp [g.above i (by omega)]
    · simp only [corr,map_add,Avoidance.Overlap.C,coeff_C,coeff_succ_X_mul]
      simp [g.top,last]


theorem endpoint (u : Pair m) (i : ℕ) (hi : i+1 = m) :
    coeff i (B u) = coeff i (D u) := by
  have a := (corr_cap i _ _ (u.hp.trans hi.symm) (qn u)).top
  have b := (corr_cap i _ _ (u.hq.trans hi.symm) (pn u)).top
  have pp := (corr_cap i _ _ (u.hp.trans hi.symm) (pn u)).top
  have qq := (corr_cap i _ _ (u.hq.trans hi.symm) (qn u)).top
  rw [u.pp] at pp
  rw [u.qq] at qq
  have same : edge u.p u.p = edge u.q u.q := pp.symm.trans qq
  rw [B,D,a,b]
  suffices ∀ l r x y : Bool, matchBit l x = matchBit r y → matchBit l y = matchBit r x from
    this _ _ _ _ same
  decide

theorem tail_eq (eq : total u = total v) (i : ℕ) (hi : m ≤ i+1) :
    coeff i (B u) = coeff i (B v) ∧ coeff i (D u) = coeff i (D v) := by
  by_cases high : m ≤ i
  · simp [B,D,corr_digit,u.hp,u.hq,v.hp,v.hq,not_lt.mpr high]
  have x := endpoint u i (by omega)
  have y := endpoint v i (by omega)
  have z := congrArg (coeff i) eq
  rw [total,total,map_add,map_add] at z
  omega

theorem split_factor (eq : total u = total v) :
    delta v - delta u = (B u - B v)*(D u - B v) := by
  rw [delta_eq,delta_eq]
  unfold total at eq
  linear_combination B v * eq

theorem cutoff_product (eq : total u = total v) (n : ℕ) (hn : m+m ≤ n+4) :
    coeff n (delta v - delta u) = 0 := by
  rw [split_factor u v eq,coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ h
  have sum : i+j=n := Finset.mem_antidiagonal.mp h
  simp only [map_sub]
  by_cases p : m ≤ i+1
  · rw [(tail_eq u v eq i p).1,sub_self,zero_mul]
  by_cases q : m ≤ j+1
  · have c : coeff j (D u) = coeff j (B v) := by
      by_cases high : m ≤ j
      · simp [B,D,corr_digit,u.hq,v.hp,not_lt.mpr high]
      exact (endpoint u j (by omega)).symm.trans (tail_eq u v eq j q).1
    rw [c,sub_self,mul_zero]
  have e : i=j := by omega
  subst j
  have z := congrArg (coeff i) eq
  rw [total,total,map_add,map_add] at z
  unfold B D at *
  have b := bit u.p u.q i
  have d := bit u.q u.p i
  have a := bit v.p v.q i
  have c := bit v.q v.p i
  rw [mul_eq_zero]
  omega

theorem cancel_low {k : ℕ} {a b : Series} (ha : constantCoeff a ≠ 0)
    (h : Low k (a*b)) : Low k b := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have z := h n hn
    rw [coeff_mul,Finset.sum_eq_single (0,n)] at z
    · rw [coeff_zero_eq_constantCoeff_apply] at z
      exact (mul_eq_zero.mp z).resolve_left ha
    · rintro ⟨i,j⟩ mem ne
      have sum : i+j=n := Finset.mem_antidiagonal.mp mem
      have hj : j<n := by
        by_contra! ge
        have : j=n := by omega
        have : i=0 := by omega
        subst i; subst j; contradiction
      simp [ih j hj (by omega)]
    · simp

theorem cross (eq : total u = total v) :
    den u * den v * (avoid v - avoid u) = Z^m * (rate u * (delta v - delta u)) := by
  have same : rate v = rate u := by rw [rate_eq,rate_eq,eq]
  calc
    _ = den u * delta v - den v * delta u := by
      linear_combination den u * ident v - den v * ident u
    _ = _ := by rw [den_eq,den_eq,same]; ring

theorem equal_all (eq : total u = total v) (de : delta u = delta v) :
    ∀ n, counts u n = counts v n := by
  have z := cross u v eq
  rw [de,sub_self,mul_zero,mul_zero] at z
  intro n
  have nz : constantCoeff (den u * den v) ≠ 0 := by simp [start]
  have small : Low (n+1) (den u * den v * (avoid v - avoid u)) := by
    rw [z]
    intro i _; simp
  exact ((f_zero v u n).mp (cancel_low nz small n (by omega))).symm

theorem oriented_classifier (hm : 2 ≤ m) (hu : Oriented u) (hv : Oriented v) :
    counts u (m+m-1) = counts v (m+m-1) ↔ ∀ n, counts u n = counts v n := by
  refine ⟨?_,fun h => h _⟩
  intro h
  have eq := (one_sample u v hm (oriented_narrow u v hu hv)).mp h
  apply equal_all u v eq
  have same : D u = D v := by
    ext i
    by_cases lo : i+1 < m
    · rw [hu i lo,hv i lo]
    exact (tail_eq u v eq i (le_of_not_gt lo)).2
  have first : B u = B v := by
    unfold total at eq
    rw [same] at eq
    exact add_right_cancel eq
  rw [delta_eq,delta_eq,first,same]

theorem split_cutoff (hm : 4 ≤ m)
    (agree : ∀ n ≤ 3*m-5, counts u n = counts v n) : ∀ n, counts u n = counts v n := by
  have eq := (two_samples u v).mp ⟨agree _ (by omega),agree _ (by omega)⟩
  apply equal_all u v eq
  have pre : Low (3*m-4) (avoid v - avoid u) := by
    intro n hn
    exact (f_zero v u n).mpr (agree n (by omega)).symm
  have low := pre.right (den u * den v)
  rw [mul_comm (avoid v - avoid u),cross u v eq] at low
  have a : Low (m+m-4) (rate u * (delta v - delta u)) := by
    intro n hn
    have c := low (m+n) (by omega)
    rwa [coeff_X_pow_mul',if_pos (by omega),Nat.add_sub_cancel_left] at c
  have d := cancel_low (by rw [rate_start]; decide) a
  ext i
  have z : coeff i (delta v - delta u) = 0 := by
    by_cases hi : i < m+m-4
    · exact d i hi
    exact cutoff_product u v eq i (by omega)
  rw [map_sub] at z
  exact (sub_eq_zero.mp z).symm

#print axioms oriented_classifier
#print axioms split_cutoff
end
end Avoidance.OpenPair
