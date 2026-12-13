import UniformEdges
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

namespace SparseAudit.Marked
open Finset SparseAudit.OwnedMasks
open scoped Classical
noncomputable section

/-- Pad a short set of marked rows with empty slots. -/
theorem list_bound {R : Type} [Fintype R] (S : Finset (Finset R)) (L : ℕ)
    (short : ∀ x ∈ S, x.card ≤ L) : S.card ≤ (Fintype.card R + 1)^L := by
  have enc (x : ↥S) : ∃ f : Fin L → Option R,
      ∀ a, a ∈ x.val ↔ ∃ j, f j = some a := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (↥x.val) ≤ Fintype.card (Fin L) by simpa using short _ x.property)
    let f (j : Fin L) : Option R :=
      if h : ∃ t, e t = j then some h.choose.val else none
    refine ⟨f,fun a => ⟨fun ha => ?_,?_⟩⟩
    · let t : ↥x.val := ⟨a,ha⟩
      refine ⟨e t,?_⟩
      have hit : ∃ z, e z = e t := ⟨t,rfl⟩
      unfold f
      rw [dif_pos hit,e.injective hit.choose_spec]
    · rintro ⟨j,hj⟩
      unfold f at hj
      split at hj
      next h =>
        rw [← Option.some.inj hj]
        exact h.choose.property
      next => contradiction
  choose f hf using enc
  have inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    ext a
    rw [hf x a,hf y a,h]
  have card := Fintype.card_le_of_injective f inj
  simpa [Fintype.card_fun] using card

theorem small_fact (k q : ℕ) (h : k ≤ q) : k.factorial ≤ q^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ,pow_succ']
    exact Nat.mul_le_mul h (ih (by omega))

theorem block_bound (m r k : ℕ) (hr : r ≤ m) (hk : k ≤ 2^m) :
    blockMass m r k ≤ (2^m)^(2*k) := by
  cases k with
  | zero => simp [blockMass]
  | succ k =>
    simp only [blockMass]
    apply le_trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (small_fact _ _ hk)) (Nat.pow_le_pow_right (by decide : 0 < 2) hr))
    rw [← pow_add,← pow_succ]
    exact le_of_eq (congrArg (fun l => (2^m)^l) (by omega))

variable {J A : Type} [DecidableEq A] [Fintype A] [DecidableEq J] [Fintype J]
  (D : J → Finset A) (m L : ℕ)

omit [Fintype J] [DecidableEq J] in
theorem copy_bound (x : State J A) (legal : Legal D m L x) (short : L ≤ 2^m) :
    copies D m L x ≤ (2^m)^(2*L) := by
  have apart := partition_count (univ : Finset A) x
  have hx := legal.size
  have maxcount (v : A) : count x v ≤ 2^m := by
    have h := single_le_sum (f:=count x) (fun _ _ => Nat.zero_le _) (mem_univ v)
    omega
  have hprod : (∏ v, blockMass m (ordinary D x v) (count x v)) ≤
      ∏ v, (2^m)^(2 * count x v) :=
    prod_le_prod' (fun v _ => block_bound m _ _ (legal.cap v) (maxcount v))
  unfold copies
  apply le_trans (Nat.mul_le_mul_left _ hprod)
  rw [prod_pow_eq_pow_sum,← pow_add,← mul_sum]
  exact Nat.pow_le_pow_right (by positivity) (by omega)

def labelLimit (j a m L : ℕ) := (j * (a+1) + 1)^L * (2^m)^(2*L)

/-- Every owner multiplicity has its own factorial. The sum of
    multiplicities is at most the state's length, even with many owners. -/
theorem uniform_bound (short : L ≤ 2^m) :
    Fintype.card (Uniform D m L) ≤ labelLimit (Fintype.card J) (Fintype.card A) m L := by
  have legal (x) (hx : x ∈ states D m L) := ((state_iff D m L).mp hx).1
  have hh := list_bound (states D m L) L (fun x hx => (legal x hx).size)
  simp only [Row,Fintype.card_prod,Fintype.card_option] at hh
  unfold Uniform Labels labelLimit
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ _ : ↥(states D m L), (2^m)^(2*L) :=
      sum_le_sum fun x _ => copy_bound D m L _ (legal _ x.property) short
    _ = (states D m L).card * (2^m)^(2*L) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hh

#print axioms list_bound
#print axioms copy_bound
#print axioms uniform_bound
end
end SparseAudit.Marked

