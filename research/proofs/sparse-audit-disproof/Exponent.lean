import NoPower

/- The lower bound holds for arbitrary positive masses. The power upper
   bound holds on the whole tail of exponents for every fixed epsilon. -/
namespace SparseAudit.Entropy
open Finset
open scoped Classical
noncomputable section

variable {q : ℕ}

/-- Every mass class projects onto all Boolean patterns on the panel. -/
theorem patterns (p : Law q) (hp : admissible p) (x : ↥p.S)
    (P : Finset (Fin (q*q))) (hP : P.card = q) (b : ↥P → Bool) :
    ∃ y : ↥p.S, p.mass y = p.mass x ∧ ∀ i : ↥P, y.val i.val = b i := by
  suffices ∀ A : Finset ↥P, ∃ y : ↥p.S, p.mass y = p.mass x ∧
      ∀ i ∈ A, y.val i.val = b i by
    simpa using this univ
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨x, rfl, by simp⟩
  | @insert i A hi ih =>
    obtain ⟨y,m,ok⟩ := ih
    by_cases e : y.val i.val = b i
    · exact ⟨y,m,by simpa only [forall_mem_insert] using And.intro e ok⟩
    obtain ⟨g,_,legal⟩ := hp P hP i.val i.property
    obtain ⟨mass,flip,fix,_⟩ := legal y
    refine ⟨g y,mass.trans m,?_⟩
    rw [forall_mem_insert]
    constructor
    · cases h : y.val i.val <;> cases k : (g y).val i.val <;> cases l : b i <;>
        simp [h,k,l] at flip e ⊢
    · intro j hj
      have ne : j.val ≠ i.val := fun he => hi ((Subtype.ext he : j = i) ▸ hj)
      exact (fix j.val j.property ne).symm.trans (ok j hj)

theorem atom_bound (p : Law q) (hp : admissible p) (pos : 0 < q) (x : ↥p.S) :
    p.mass x ≤ ((2 : ℝ)^q)⁻¹ := by
  let e : Fin q ↪ Fin (q*q) :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_right q pos)⟩,
     fun _ _ h => Fin.ext (congrArg (fun x : Fin (q*q) => x.val) h)⟩
  let P := univ.map e
  have hP : P.card = q := by simp [P]
  choose f mass reads using patterns p hp x P hP
  have inj : Function.Injective f := by
    intro a b eq
    funext i
    rw [← reads a i, ← reads b i, eq]
  have bound : ∑ b, p.mass (f b) ≤ 1 := by
    rw [← p.total, ← sum_image inj.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => (p.positive y).le)
  simp only [mass,sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_coe,hP,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at bound
  rw [← one_div,le_div_iff₀ (by positivity),mul_comm]
  exact bound

theorem entropy_lower (p : Law q) (hp : admissible p) (pos : 0 < q) :
    (q : ℝ) ≤ shannon p := by
  have each (x : ↥p.S) : p.mass x * Real.logb 2 (p.mass x) ≤ p.mass x * (-(q:ℝ)) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (p.positive x)
      (atom_bound p hp pos x)
    rw [Real.logb_inv,Real.logb_pow,base_two,mul_one] at h
    exact mul_le_mul_of_nonneg_left h (p.positive x).le
  have upper := sum_le_sum (s:=univ) (fun x _ => each x)
  rw [← sum_mul,p.total,one_mul] at upper
  exact le_neg.mpr upper

theorem exponent_one (ε : ℝ) (he : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      (∀ p : Law (2^M), admissible p → ((2^M : ℕ) : ℝ) ≤ shannon p) ∧
      ∃ p : Law (2^M), admissible p ∧ (∀ x, p.mass x = (p.S.card:ℝ)⁻¹) ∧
        shannon p < ((2^M : ℕ) : ℝ)^(1+ε) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (211 / ε)
  refine ⟨46080 + (k+1)*(k+1), fun M high => ⟨fun p h => entropy_lower p h (by positivity),?_⟩⟩
  obtain ⟨p,u,good,small⟩ := SparseAudit.Phase.uniform_bound M (by omega)
  refine ⟨p,good,u,lt_of_le_of_lt small ?_⟩
  have big : k+1 ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by omega)
  have lo : (1:ℝ) ≤ Nat.sqrt M := by exact_mod_cast (show 1 ≤ Nat.sqrt M by omega)
  have gt : 211 < (Nat.sqrt M:ℝ) * ε := by
    apply (div_lt_iff₀ he).mp
    exact hk.trans_le (by exact_mod_cast (show k ≤ Nat.sqrt M by omega))
  have a := mul_lt_mul_of_pos_left gt (by linarith : 0 < (Nat.sqrt M:ℝ))
  have sq : (Nat.sqrt M:ℝ) * Nat.sqrt M ≤ M := by exact_mod_cast Nat.sqrt_le M
  have b := mul_le_mul_of_nonneg_right sq he.le
  rw [← pow_add]
  push_cast
  apply (Real.logb_lt_logb_iff (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity),Real.logb_pow,Real.logb_pow,base_two]
  push_cast
  linarith only [lo,a,b]

#check @exponent_one
#print axioms entropy_lower
#print axioms exponent_one
end
end SparseAudit.Entropy

