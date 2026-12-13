import Pivot
import BudgetNat

namespace SparseAudit.Phase
open Finset Isolate Sizes
open scoped Classical
noncomputable section
variable {J : Type} [DecidableEq J] [Fintype J] {N : ℕ} [NeZero N]
  {rows : J → Finset (Fin N)} {P : Finset (Fin N)} {q : ℕ}

def free (row S : Finset (Fin N)) := ∀ x ∈ S, x ∉ row

/-- After r rounds, at most 2^(-r) of the panel remains. The estimate
    for a processed target only needs rows avoiding that remainder. -/
theorem peel (p : Isolates rows q) (small : P.card ≤ q) (r : ℕ) :
    ∃ S ⊆ P, 2^r*S.card ≤ P.card ∧
      ∀ i ∈ P, i ∉ S → ∀ z : Board J N → Word N,
        (∀ j, free (rows j) S → Moves rows z j) →
        Charge P z i ((4*(N:ℚ)^2)^r) := by
  induction r with
  | zero =>
    exact ⟨P,Subset.rfl,by simp,fun i hi ne => (ne hi).elim⟩
  | succ r ih =>
    obtain ⟨S,sp,left,known⟩ := ih
    obtain ⟨T,ts,reduce,priv⟩ := p S ((card_le_card sp).trans small)
    have one : 1 ≤ 4*(N:ℚ)^2 := by
      have a : (1:ℚ) ≤ N := by exact_mod_cast (show 1 ≤ N from NeZero.pos N)
      have b : (1:ℚ) ≤ (N:ℚ)^2 := one_le_pow₀ a
      linarith
    refine ⟨T,ts.trans sp,?_,?_⟩
    · rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ reduce).trans left
    intro i ip it z good
    have avoid (j) (v : free (rows j) S) : free (rows j) T := fun x h => v x (ts h)
    by_cases si : i ∈ S
    · obtain ⟨j,mem,only⟩ := priv i si it
      have av : free (rows j) T := by
        intro x xt hit
        exact it ((only x (ts xt) hit) ▸ xt)
      rw [pow_succ']
      apply pivot mem (good j av) (one_le_pow₀ one)
      intro k kp kj ki d
      have out : k ∉ S := fun ks => ki (only k ks kj)
      apply known k kp out
      intro l dis
      exact freeze (good l (avoid l dis)) (fun eq => dis i si (eq.symm ▸ mem)) d
    · apply charge_mono (known i ip si z (fun l av => good l (avoid l av)))
      exact pow_le_pow_right₀ one (Nat.le_succ r)

theorem whole (m : ℕ) (p : Isolates rows (2^m)) (small : P.card ≤ 2^m)
    (i : Fin N) (hi : i ∈ P) :
    Charge P (view rows) i ((4*(N:ℚ)^2)^(m+1)) := by
  obtain ⟨S,_,sz,done⟩ := peel p small (m+1)
  have out : i ∉ S := by
    intro si
    have pos := card_pos.mpr (show S.Nonempty from ⟨i,si⟩)
    have bad := (Nat.le_mul_of_pos_right (2^(m+1)) pos).trans (sz.trans small)
    rw [pow_succ] at bad
    have good : 0 < 2^m := by positivity
    omega
  exact done i hi out _ (fun j _ => view_moves rows j)

/-- The same table holds for all requests. The charge bound is exactly
    the one required by the finite amplification estimate. -/
theorem board (m : ℕ) (hm : 0 < m) :
    ∃ (H : Type) (_ : Fintype H) (_ : Nonempty H) (z : H → Word ((2^m)^2)),
      Fintype.card H ≤ 2^aux m ∧
      ∀ P : Finset (Fin ((2^m)^2)), P.card ≤ 2^m → ∀ i ∈ P,
        Charge P z i (2^congestion m) := by
  obtain ⟨J,fj,R,card,iso⟩ := rows_exist hm (Fintype.card_fin ((2^m)^2))
  letI := fj
  let N := (2^m)^2
  haveI : NeZero N := ⟨by unfold N; positivity⟩
  refine ⟨Board J N,inferInstance,inferInstance,view R,?_,?_⟩
  · simp only [Board,Dial,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool,card,aux,N]
    rw [← pow_mul,← pow_succ,← pow_mul,mul_comm m 2,mul_comm (2*m+1)]
  intro P hp i hi
  have v := whole m iso (hp.trans (Nat.le_refl _)) i hi
  have eq : (4*((((2:ℕ)^m)^2 : ℕ):ℚ)^2)^(m+1) = 2^congestion m := by
    push_cast
    rw [show (4:ℚ)=2^2 by norm_num,← pow_mul,← pow_mul,← pow_add,← pow_mul]
    unfold congestion
    ring
  rw [← eq]
  exact v

#print axioms peel
#print axioms board
end
end SparseAudit.Phase

