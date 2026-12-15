import SplitLimit

namespace Avoidance.Contrast
open Avoidance.Words Avoidance.Overlap Avoidance.LongDelay Avoidance.OpenPair PowerSeries
noncomputable section

/-- Positive common width k+1. No restriction on proper borders. -/
structure Dict (k : ℕ) where
  p : Word
  q : Word
  hp : p.length = k+1
  hq : q.length = k+1
  ne : p ≠ q

variable {k : ℕ} (u : Dict k)
def a := corr u.p u.p
def b := corr u.p u.q
def c := corr u.q u.p
def d := corr u.q u.q
def Pop := (a u + b u) + (c u + d u)
def Rows := (a u + b u) - (c u + d u)
def Cols := (a u + c u) - (b u + d u)
def K := Rows u * Cols u
def S := signedSum u.p u.q
def Det := determinant u.p u.q
def Q := denominator u.p u.q
def F := G u.p u.q []
def A := literal u.p u.q

theorem nonempty_p : u.p ≠ [] := by
  intro h
  have e := u.hp
  simp [h] at e

theorem nonempty_q : u.q ≠ [] := by
  intro h
  have e := u.hq
  simp [h] at e

theorem identity : Q u * F u = Det u :=
  correlation_identity _ _ (nonempty_p u) (u.hp.trans u.hq.symm) u.ne

theorem start_Q : constantCoeff (Q u) = 1 :=
  den_constant _ _ (nonempty_p u) (u.hp.trans u.hq.symm) u.ne

theorem start_S : constantCoeff (S u) = 2 := by
  have pq : ¬ u.p <+: u.q := fun h => u.ne (h.eq_of_length (u.hp.trans u.hq.symm))
  have qp : ¬ u.q <+: u.p := fun h => u.ne (h.eq_of_length (u.hq.trans u.hp.symm)).symm
  simp [S,signedSum,corr_constant,nonempty_p u,nonempty_q u,flag,indicator,pq,qp]

theorem coeff_F (n : ℕ) : coeff n (F u) = (A u n : ℤ) := coeff_literal _ _ _

theorem factor : 4 * Det u = Pop u * S u - K u := by
  unfold Pop K S Rows Cols a b c d Det signedSum determinant
  ring

/-- High h means all coefficients at indices at least h vanish. -/
def High (h : ℕ) (s : Series) : Prop := ∀ i, h ≤ i → coeff i s = 0

theorem High.sub {h : ℕ} {x y : Series} (hx : High h x) (hy : High h y) :
    High h (x-y) := fun i hi => by simp [hx i hi,hy i hi]

theorem High.mul {h j t : ℕ} {x y : Series} (hx : High h x) (hy : High j y)
    (room : h+j ≤ t+1) : High t (x*y) := by
  intro n hn
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i,l⟩ hil
  have e : i+l=n := Finset.mem_antidiagonal.mp hil
  by_cases h : h ≤ i
  · simp [hx i h]
  · simp [hy l (by omega)]

theorem High.shorten {x : Series} (hx : High (k+1) x) (hk : coeff k x = 0) :
    High k x := by
  intro n hn
  by_cases eq : n=k
  · exact eq.symm ▸ hk
  exact hx n (by omega)

theorem all_high : High (k+1) (Pop u) ∧ High (k+1) (Rows u) ∧
    High (k+1) (Cols u) ∧ High (k+1) (S u) := by
  have aa := corr_cap k _ _ u.hp (nonempty_p u)
  have ab := corr_cap k _ _ u.hp (nonempty_q u)
  have ba := corr_cap k _ _ u.hq (nonempty_p u)
  have bb := corr_cap k _ _ u.hq (nonempty_q u)
  refine ⟨?_,?_,?_,?_⟩ <;> intro i hi <;>
    simp [Pop,Rows,Cols,a,b,c,d,S,signedSum,aa.above i hi,ab.above i hi,
      ba.above i hi,bb.above i hi]

theorem end_bits (x y z w : Bool) :
    let a := matchBit x z
    let b := matchBit x w
    let c := matchBit y z
    let d := matchBit y w
    (a+b-(c+d) = 0 ∨ a+c-(b+d) = 0) ∧
      (a+d-b-c = 0 ∨ (a+b-(c+d) = 0 ∧ a+c-(b+d) = 0)) := by
  cases x <;> cases y <;> cases z <;> cases w <;> decide

theorem end_cases : (High k (Rows u) ∨ High k (Cols u)) ∧
    (High k (S u) ∨ (High k (Rows u) ∧ High k (Cols u))) := by
  obtain ⟨_,row,col,ss⟩ := all_high u
  have h : (coeff k (Rows u) = 0 ∨ coeff k (Cols u) = 0) ∧
      (coeff k (S u) = 0 ∨ (coeff k (Rows u) = 0 ∧ coeff k (Cols u) = 0)) := by
    simp only [Rows,Cols,a,b,c,d,S,signedSum,map_add,map_sub,
      (corr_cap k _ _ u.hp (nonempty_p u)).top,
      (corr_cap k _ _ u.hp (nonempty_q u)).top,
      (corr_cap k _ _ u.hq (nonempty_p u)).top,
      (corr_cap k _ _ u.hq (nonempty_q u)).top]
    exact end_bits _ _ _ _
  exact ⟨h.1.imp row.shorten col.shorten,
    h.2.imp ss.shorten (fun hh => ⟨row.shorten hh.1,col.shorten hh.2⟩)⟩

theorem K_high : High (2*k) (K u) := by
  obtain ⟨_,row,col,_⟩ := all_high u
  rcases (end_cases u).1 with h|h
  · exact h.mul col (by omega)
  · exact row.mul h (by omega)

theorem common_high (v : Dict k) (eq : K u = K v) :
    High (3*k-1) (K u * (S u - S v)) := by
  have s := (all_high u).2.2.2.sub (all_high v).2.2.2
  rcases (end_cases u).2 with a|a
  · rcases (end_cases v).2 with b|b
    · exact (K_high u).mul (a.sub b) (by omega)
    · rw [eq]
      exact (b.1.mul b.2 (t := 2*k-1) (by omega)).mul s (by omega)
  · exact (a.1.mul a.2 (t := 2*k-1) (by omega)).mul s (by omega)

#print axioms K_high
#print axioms common_high
end
end Avoidance.Contrast
