import BudgetFull
import FiniteBridge

namespace SparseAudit.Sizes
open Finset Marked Visible Repeat
open scoped Classical
noncomputable section

/-- Only the combinatorial properties of the indexed masks. -/
def Dictionary (A : Type) [Fintype A] [DecidableEq A] (n m : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (D : J → Finset A),
    Fintype.card J ≤ (2^m)^2 ∧ Sparse D m n (listSize m n) ∧
    (∀ i, 2^m ≤ 2*(pencil D i).card) ∧ (∀ i, (pencil D i).card ≤ 2*2^m) ∧
    (∀ i v, v ≠ i → (pencil D i ∩ pencil D v).card ≤ m)

/-- Large hidden phase space is forbidden. The same phase table must
    realize walks for all panels, with repeated visits counted. -/
def Phases (A : Type) [Fintype A] (m : ℕ) : Prop :=
  ∃ (H : Type) (_ : Fintype H) (_ : Nonempty H) (z : H → Bits A),
    Fintype.card H ≤ 2^aux m ∧
    ∀ P : Finset A, P.card ≤ 2^m → ∀ i ∈ P, Nonempty (Tour z P i (2^congestion m))

theorem fixed {A : Type} [Fintype A] [DecidableEq A] {n m u : ℕ}
    (hn : 192 ≤ n) (hm : m=n*n) (lo : 48*n ≤ u) (hi : u ≤ 52*n)
    (addresses : Fintype.card A = (2^m)^2)
    (dic : Dictionary A n m) (phase : Phases A m) :
    Family (Fin (2^(m+u)*2^(m+u))) (2^(m+u)) (2^(m+u)*2^(4*u+3)) := by
  obtain ⟨J,js,D,j,geo,deg,upper,pairs⟩ := dic
  letI := js
  obtain ⟨H,hs,ne,z,count,walk⟩ := phase
  letI := hs
  letI := ne
  have par := params hn hm
  have big := par.enough
  obtain ⟨pos,short,bd,sl⟩ := basic par
  have tj : panel m n ≤ 2^m := le_trans (Nat.div_le_self _ _) short
  have tri : DataBounds D m n (listSize m n) (16*n) (panel m n) :=
    ⟨by omega,pos,geo,by omega,le_rfl,bd,sl,deg,upper,pairs,j,short,
      by rw [addresses]; exact incoming_room par⟩
  exact Bridge.visible_bound tri addresses (price par) (cap par) z
    (fun P hp => walk P (hp.trans tj)) count (by omega) (split par lo)
    (by omega) (room par lo)

/-- No subsequence. Both existence statements are required at every
    intermediate square, on the same address space. -/
def Designs : Prop := ∀ n : ℕ, 192 ≤ n →
  ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A),
    Fintype.card A = (2^(n*n))^2 ∧ Dictionary A n (n*n) ∧ Phases A (n*n)

theorem all_exponents (supply : Designs) (M : ℕ) (start : 46080 ≤ M) :
    Family (Fin (2^M * 2^M)) (2^M) (2^M * 2^(208 * Nat.sqrt M + 3)) := by
  obtain ⟨n,u,hn,lo,hi,rfl⟩ := window start
  obtain ⟨A,fa,da,card,dic,phase⟩ := supply n hn
  letI := fa
  letI := da
  obtain ⟨S,ne,bound,edits⟩ := fixed hn rfl lo hi card dic phase
  refine ⟨S,ne,bound.trans ?_,edits⟩
  have le : n ≤ Nat.sqrt (n*n+u) := Nat.le_sqrt.mpr (by omega)
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

#print axioms fixed
#print axioms all_exponents
end
end SparseAudit.Sizes

