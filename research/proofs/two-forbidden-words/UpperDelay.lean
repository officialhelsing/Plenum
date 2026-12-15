import LongDelay

namespace Avoidance.UpperDelay
open Avoidance.Words Avoidance.Overlap Avoidance.LongDelay PowerSeries
noncomputable section

/-- A series supported through degree k, with named coefficient at k. -/
private structure Cap (s : Series) (k : Nat) (v : ℤ) : Prop where
  above : ∀ n, k < n → coeff n s = 0
  top : coeff k s = v

private theorem Cap.add {s t : Series} {k : Nat} {a b : ℤ}
    (h : Cap s k a) (g : Cap t k b) : Cap (s+t) k (a+b) :=
  ⟨fun n hn => by simp [h.above n hn,g.above n hn], by simp [h.top,g.top]⟩

private theorem Cap.sub {s t : Series} {k : Nat} {a b : ℤ}
    (h : Cap s k a) (g : Cap t k b) : Cap (s-t) k (a-b) :=
  ⟨fun n hn => by simp [h.above n hn,g.above n hn], by simp [h.top,g.top]⟩

private theorem Cap.mul {s t : Series} {j k : Nat} {a b : ℤ}
    (h : Cap s j a) (g : Cap t k b) : Cap (s*t) (j+k) (a*b) := by
  constructor
  · intro n hn
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨x,y⟩ hxy
    have eq : x+y=n := Finset.mem_antidiagonal.mp hxy
    by_cases hx : j < x
    · simp [h.above x hx]
    · simp [g.above y (by omega)]
  · rw [coeff_mul,Finset.sum_eq_single (j,k)]
    · simp [h.top,g.top]
    · rintro ⟨x,y⟩ hxy hne
      have eq : x+y=j+k := Finset.mem_antidiagonal.mp hxy
      by_cases hx : j < x
      · simp [h.above x hx]
      · have hy : k < y := by
          by_contra! h'
          have : x=j := by omega
          have : y=k := by omega
          subst x; subst y; contradiction
        simp [g.above y hy]
    · simp

private def matchBit (a b : Bool) : ℤ := if a=b then 1 else 0
private def edge (p q : Word) := matchBit (p.getLastD false) (q.headD false)

private theorem corr_cap (k : Nat) (p q : Word) (hp : p.length=k+1) (hq : q ≠ []) :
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

private def endpointDet (p q : Word) : ℤ := edge p p * edge q q - edge p q * edge q p
private def endpointSum (p q : Word) : ℤ := edge p p + edge q q - edge p q - edge q p

private theorem binary_endpoints (p q : Word) : endpointSum p q = 2*endpointDet p q := by
  unfold endpointSum endpointDet edge
  cases p.getLastD false <;> cases q.getLastD false <;>
    cases p.headD false <;> cases q.headD false <;> decide

private theorem corr_caps (k : Nat) (p q : Word) (hp : p.length=k+1) (hq : q.length=k+1) :
    Cap (determinant p q) (k+k) (endpointDet p q) ∧ Cap (signedSum p q) k (endpointSum p q) := by
  have pn : p ≠ [] := by intro he; simp [he] at hp
  have qn : q ≠ [] := by intro he; simp [he] at hq
  have a := corr_cap k p p hp pn
  have b := corr_cap k p q hp qn
  have c := corr_cap k q p hq pn
  have d := corr_cap k q q hq qn
  exact ⟨(a.mul d).sub (b.mul c), ((a.add d).sub b).sub c⟩

private theorem cap_cross (k : Nat) (p q r s : Word)
    (hp : p.length=k+1) (hq : q.length=k+1) (hr : r.length=k+1) (hs : s.length=k+1) :
    Cap (determinant r s * signedSum p q - determinant p q * signedSum r s) (k+k+k) 0 := by
  obtain ⟨a,b⟩ := corr_caps k p q hp hq
  obtain ⟨c,d⟩ := corr_caps k r s hr hs
  have e := (c.mul b).sub (a.mul d)
  convert e using 1
  rw [binary_endpoints,binary_endpoints]
  ring

private theorem corr_constant (p q : Word) (hn : p ≠ []) :
    constantCoeff (corr p q) = flag p q := by
  cases p with
  | nil => contradiction
  | cons a t => simp [corr,Avoidance.Overlap.C,Z]

private theorem den_constant (p q : Word) (pn : p ≠ []) (hl : p.length = q.length)
    (hn : p ≠ q) : constantCoeff (denominator p q) = 1 := by
  have qn : q ≠ [] := by intro h; apply pn; apply List.length_eq_zero_iff.mp; simpa [h] using hl
  have pq : ¬ p <+: q := fun h => hn (h.eq_of_length hl)
  have qp : ¬ q <+: p := fun h => hn (h.eq_of_length hl.symm).symm
  have pl : p.length ≠ 0 := fun h => pn (List.length_eq_zero_iff.mp h)
  simp [denominator,determinant,Z,pn,qn,pl,corr_constant,flag,indicator,pq,qp]

private theorem product_at {u d : Series} (hu : constantCoeff u = 1) (n : Nat)
    (h : ∀ j < n, coeff j d = 0) : coeff n (u*d) = coeff n d := by
  rw [coeff_mul,Finset.sum_eq_single (0,n)]
  · simp [coeff_zero_eq_constantCoeff_apply,hu]
  · rintro ⟨i,j⟩ hij hne
    have sum : i+j=n := Finset.mem_antidiagonal.mp hij
    have hj : j < n := by
      by_contra! ge
      have : j = n := by omega
      have : i = 0 := by omega
      subst i; subst j; contradiction
    simp [h j hj]
  · simp

/-- For binary dictionaries of two distinct words of common length k+1,
agreement of literal avoidance counts through length 4k implies agreement forever. -/
theorem finite_cutoff (k : Nat) (p q r s : Word)
    (hp : p.length=k+1) (hq : q.length=k+1) (hr : r.length=k+1) (hs : s.length=k+1)
    (pq : p≠q) (rs : r≠s) (agree : ∀ n ≤ 4*k, literal p q n = literal r s n) :
    ∀ n, literal p q n = literal r s n := by
  let u := denominator p q * denominator r s
  let d := G r s [] - G p q []
  let t := determinant r s * signedSum p q - determinant p q * signedSum r s
  have pn : p ≠ [] := by intro he; simp [he] at hp
  have rn : r ≠ [] := by intro he; simp [he] at hr
  have ea := correlation_identity p q pn (hp.trans hq.symm) pq
  have eb := correlation_identity r s rn (hr.trans hs.symm) rs
  have unit : constantCoeff u = 1 := by
    simp [u,den_constant p q pn (hp.trans hq.symm) pq,den_constant r s rn (hr.trans hs.symm) rs]
  have prod : u*d = Z^(k+1)*t := by
    dsimp [u,d,t]
    calc
      _ = denominator p q * determinant r s - denominator r s * determinant p q := by
        linear_combination denominator p q * eb - denominator r s * ea
      _ = _ := by simp only [denominator,hp,hr]; ring
  have cap : Cap t (k+k+k) 0 := cap_cross k p q r s hp hq hr hs
  have zero : ∀ n, coeff n d = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n ≤ 4*k
      · simp [d,coeff_literal,agree n small]
      · rw [← product_at unit n ih,prod,coeff_X_pow_mul',if_pos (by omega)]
        by_cases eq : n-(k+1)=k+k+k
        · rw [eq,cap.top]
        · exact cap.above _ (by omega)
  intro n
  have e := zero n
  simp only [d,map_sub,coeff_literal] at e
  omega

/-- For every pattern length m=k+4 the maximum first discrepancy, over
inequivalent dictionaries, lies in {4m−5,4m−4}. The upper half uses
a count difference witness of bounded length for each inequivalent pair. -/
theorem one_letter_gap (k : Nat) :
    ((∀ n < 4*k+11, literal (A₁ k) (A₂ k) n = literal (B₁ k) (B₂ k) n) ∧
      literal (B₁ k) (B₂ k) (4*k+11) = literal (A₁ k) (A₂ k) (4*k+11) + 1) ∧
    (∀ p q r s : Word, p.length=k+4 → q.length=k+4 → r.length=k+4 → s.length=k+4 →
      p≠q → r≠s → (∃ j, literal p q j ≠ literal r s j) →
        ∃ n ≤ 4*k+12, literal p q n ≠ literal r s n) := by
  refine ⟨first_divergence k,?_⟩
  intro p q r s hp hq hr hs pq rs ⟨j,hj⟩
  by_contra! eq
  apply hj
  apply finite_cutoff (k+3) p q r s hp hq hr hs pq rs
  exact fun n hn => eq n (by omega)

#print axioms finite_cutoff
#print axioms one_letter_gap

end
end Avoidance.UpperDelay
