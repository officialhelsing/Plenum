import LongDelay

namespace Avoidance.OpenPair
open Avoidance.Words Avoidance.Overlap Avoidance.LongDelay PowerSeries
noncomputable section

/-- The identity for self-correlation says there is no nonempty proper border. -/
structure Pair (m : ℕ) where
  p : Word
  q : Word
  positive : 0 < m
  hp : p.length = m
  hq : q.length = m
  ne : p ≠ q
  pp : corr p p = 1
  qq : corr q q = 1

variable {m : ℕ}
def B (u : Pair m) := corr u.p u.q
def D (u : Pair m) := corr u.q u.p
def total (u : Pair m) := B u + D u
def avoid (u : Pair m) := G u.p u.q []
def counts (u : Pair m) := literal u.p u.q
def delta (u : Pair m) := determinant u.p u.q
def rate (u : Pair m) := signedSum u.p u.q
def den (u : Pair m) := denominator u.p u.q
def L : Series := 1 - 2*Z
def Low (m : ℕ) (s : Series) := ∀ i < m, coeff i s = 0

theorem obs (u : Pair m) (i : ℕ) : coeff i (avoid u) = (counts u i : ℤ) :=
  coeff_literal _ _ _

theorem pn (u : Pair m) : u.p ≠ [] := by
  intro h
  have := u.hp
  have := u.positive
  simp [h] at *
  omega

theorem qn (u : Pair m) : u.q ≠ [] := by
  intro h
  have := u.hq
  have := u.positive
  simp [h] at *
  omega

/- The next two unit-coefficient calculations are reused from UpperDelay. -/
theorem corr_constant (p q : Word) (hn : p ≠ []) :
    constantCoeff (corr p q) = flag p q := by
  cases p with
  | nil => contradiction
  | cons a t => simp [corr,Avoidance.Overlap.C,Z]

theorem den_constant (p q : Word) (pn : p ≠ []) (hl : p.length = q.length)
    (hn : p ≠ q) : constantCoeff (denominator p q) = 1 := by
  have qn : q ≠ [] := by intro h; apply pn; apply List.length_eq_zero_iff.mp; simpa [h] using hl
  have pq : ¬ p <+: q := fun h => hn (h.eq_of_length hl)
  have qp : ¬ q <+: p := fun h => hn (h.eq_of_length hl.symm).symm
  have pl : p.length ≠ 0 := fun h => pn (List.length_eq_zero_iff.mp h)
  simp [denominator,determinant,Z,pn,qn,pl,corr_constant,flag,indicator,pq,qp]


theorem start (u : Pair m) : constantCoeff (den u) = 1 :=
  den_constant _ _ (pn u) (u.hp.trans u.hq.symm) u.ne

theorem rate_eq (u : Pair m) : rate u = 2 - total u := by
  simp only [rate,signedSum,u.pp,u.qq,total,B,D]
  ring

theorem rate_start (u : Pair m) : constantCoeff (rate u) = 2 := by
  have a : ¬u.p <+: u.q := fun h => u.ne (h.eq_of_length (u.hp.trans u.hq.symm))
  have b : ¬u.q <+: u.p := fun h => u.ne (h.eq_of_length (u.hq.trans u.hp.symm)).symm
  simp [rate_eq,total,B,D,corr_constant,pn u,qn u,flag,indicator,a,b,map_ofNat]

theorem delta_eq (u : Pair m) : delta u = 1 - B u * D u := by
  simp [delta,determinant,u.pp,u.qq,B,D]

theorem den_eq (u : Pair m) : den u = L * delta u + Z^m * rate u := by
  simp [den,denominator,L,u.hp,delta,rate]

theorem ident (u : Pair m) : den u * avoid u = delta u :=
  correlation_identity _ _ (pn u) (u.hp.trans u.hq.symm) u.ne

theorem corr_digit (p q : Word) (i : ℕ) : coeff i (corr p q) =
    if i < p.length ∧ p.drop i <+: q then 1 else 0 := by
  induction p generalizing i with
  | nil => simp [corr]
  | cons a t ih =>
    cases i with
    | zero => simp [corr,Avoidance.Overlap.C,flag,indicator,Z]
    | succ i =>
      simp only [corr,map_add,Avoidance.Overlap.C,coeff_C,coeff_succ_X_mul]
      simp [ih]

theorem bit (p q : Word) (i : ℕ) :
    coeff i (corr p q) = 0 ∨ coeff i (corr p q) = 1 := by
  rw [corr_digit]
  split <;> simp

theorem high_zero (u : Pair m) {i : ℕ} (hi : m ≤ i) : coeff i (total u) = 0 := by
  simp [total,B,D,corr_digit,u.hp,u.hq,not_lt.mpr hi]

theorem no_return (u : Pair m) : Low m (B u * D u) := by
  intro n hn
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ hij
  have sum : i+j=n := Finset.mem_antidiagonal.mp hij
  simp only [B,D,corr_digit]
  split
  · next a =>
    split
    · next b =>
      have link : u.p.drop n <+: u.p := by
        rw [← sum,← List.drop_drop]
        exact (a.2.drop j).trans b.2
      have nz : n ≠ 0 := by
        intro eq
        have ii : i = 0 := by omega
        have h : u.p <+: u.q := by simpa [ii] using a.2
        exact u.ne (h.eq_of_length (u.hp.trans u.hq.symm))
      have c := corr_digit u.p u.p n
      rw [if_pos ⟨by rw [u.hp]; exact hn,link⟩,u.pp,coeff_one] at c
      simp [nz] at c
    · simp
  · simp

theorem Low.sub {a b : Series} (ha : Low m a) (hb : Low m b) : Low m (a-b) :=
  fun i hi => by simp [ha i hi,hb i hi]

theorem Low.mul {a b : Series} {k : ℕ} (ha : Low m a) (hb : Low k b) :
    Low (m+k) (a*b) := by
  intro n hn
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ hij
  have sum : i+j=n := Finset.mem_antidiagonal.mp hij
  by_cases h : i < m
  · simp [ha i h]
  · simp [hb j (by omega)]

theorem Low.right {a : Series} (ha : Low m a) (b : Series) : Low m (a*b) :=
  ha.mul (k := 0) (fun _ h => by omega)

theorem shift (m : ℕ) (b : Series) : Low m (Z^m * b) := by
  intro i hi
  rw [coeff_X_pow_mul',if_neg (by omega)]

theorem low_first (u : Pair m) : Low m (L * avoid u - 1) := by
  have h := ident u
  rw [den_eq,delta_eq] at h
  have eq : L * avoid u - 1 =
      (B u * D u) * (L * avoid u - 1) - Z^m * (rate u * avoid u) := by
    linear_combination h
  rw [eq]
  exact ((no_return u).right _).sub (shift m _)

theorem low_second (u : Pair m) :
    Low (m+m) (L^2 * avoid u - L + Z^m * rate u) := by
  have h := ident u
  rw [den_eq,delta_eq] at h
  have eq : L^2 * avoid u - L + Z^m * rate u =
      ((B u * D u) * L - Z^m * rate u) * (L * avoid u - 1) := by
    linear_combination L * h
  rw [eq]
  exact (((no_return u).right L).sub (shift m _)).mul (low_first u)

#print axioms no_return
#print axioms low_second
end
end Avoidance.OpenPair
