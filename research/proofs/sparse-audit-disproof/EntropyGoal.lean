import TwoDesigns
import Mathlib.Analysis.SpecialFunctions.Log.Base

/- Formal statement of the published Sparse Audit Conjecture, p. 1.
   Points of S are distinct visible binary tables. Positive masses on S,
   extended by zero off S, represent every possible law on these tables.
   All probabilities and the exponent in the lower bound are real. -/
namespace SparseAudit.Entropy
open Finset Visible ExactRepair
open scoped Classical
noncomputable section

structure Law (Q : ℕ) where
  S : Finset (Bits (Fin (Q*Q)))
  mass : ↥S → ℝ
  positive : ∀ x, 0 < mass x
  total : ∑ x, mass x = 1

variable {Q : ℕ}

def admissible (p : Law Q) : Prop :=
  ∀ P : Finset (Fin (Q*Q)), P.card = Q → ∀ i ∈ P,
    ∃ g : Equiv.Perm p.S, Function.Involutive g ∧
      ∀ x, p.mass (g x) = p.mass x ∧ Edit (· ∈ P) i Q x.val (g x).val

def shannon (p : Law Q) : ℝ := -(∑ x, p.mass x * Real.logb 2 (p.mass x))

def Conjecture : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∀ p : Law (2^M), admissible p → ((2^M : ℕ) : ℝ)^(1+δ) ≤ shannon p

theorem base_two : Real.logb 2 2 = 1 := by
  exact div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'

/-- The entropy of the uniform law on the support is its log-cardinality.
    The edit is a permutation on the support, even when the original
    intermediate labels had repeated readings. -/
theorem from_family {K : ℕ} (h : Family (Fin (Q*Q)) Q K) :
    ∃ p : Law Q, (∀ x, p.mass x = (p.S.card:ℝ)⁻¹) ∧ admissible p ∧ shannon p ≤ K := by
  obtain ⟨S,ne,size,edit⟩ := h
  have pos : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  let p : Law Q := {
    S := S
    mass := fun _ => (S.card:ℝ)⁻¹
    positive := fun _ => inv_pos.mpr pos
    total := by simp [pos.ne'] }
  refine ⟨p,fun _ => rfl,?_,?_⟩
  · intro P hp i hi
    obtain ⟨g,inv,legal⟩ := edit P hp.le i hi
    exact ⟨g,inv,fun x => ⟨rfl,legal x⟩⟩
  · have eq : shannon p = Real.logb 2 (S.card:ℝ) := by
      simp [shannon,p,Real.logb_inv,pos.ne']
    have le : (S.card:ℝ) ≤ 2^K := by exact_mod_cast size
    rw [eq]
    have bound := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) pos le
    rw [Real.logb_pow,base_two,mul_one] at bound
    exact bound

theorem eventual_small (δ : ℝ) (hd : 0 < δ) (M₀ : ℕ) :
    ∃ M : ℕ, M₀ ≤ M ∧ 46080 ≤ M ∧
      ((2^M * 2^(208*Nat.sqrt M+3) : ℕ) : ℝ) < ((2^M : ℕ) : ℝ)^(1+δ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (211 / δ)
  let t := k + M₀ + 46080
  have ht : 46080 ≤ t := by unfold t; omega
  have wide : t ≤ t*t := Nat.le_mul_of_pos_left _ (by omega)
  have hb : M₀ ≤ t := by unfold t; omega
  refine ⟨t*t,hb.trans wide,ht.trans wide,?_⟩
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have le : (k:ℝ) ≤ t := by exact_mod_cast (show k ≤ t by unfold t; omega)
  have large := (div_lt_iff₀ hd).mp (hk.trans_le le)
  have strict := mul_lt_mul_of_pos_left large (by linarith : 0 < (t:ℝ))
  rw [Nat.sqrt_eq,← pow_add]
  push_cast
  apply (Real.logb_lt_logb_iff (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity),Real.logb_pow,Real.logb_pow,base_two]
  push_cast
  linarith only [ht1,strict]

theorem uniform_bound (supply : Sizes.Designs) (M : ℕ) (start : 46080 ≤ M) :
    ∃ p : Law (2^M), (∀ x, p.mass x = (p.S.card:ℝ)⁻¹) ∧ admissible p ∧
      shannon p ≤ ((2^M * 2^(208*Nat.sqrt M+3) : ℕ) : ℝ) :=
  from_family (Sizes.all_exponents supply M start)

/-- Conditional. The two finite designs have not been supplied here. -/
theorem contradiction_of_designs (supply : Sizes.Designs) : ¬Conjecture := by
  rintro ⟨δ,hd,M₀,claim⟩
  obtain ⟨M,large,start,strict⟩ := eventual_small δ hd M₀
  obtain ⟨p,_,good,small⟩ := uniform_bound supply M start
  exact (not_lt_of_ge ((claim M large p good).trans small)) strict

#print axioms from_family
#print axioms eventual_small
#print axioms uniform_bound
#print axioms contradiction_of_designs
end
end SparseAudit.Entropy

