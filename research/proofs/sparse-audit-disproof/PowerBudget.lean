import WalkProduct

namespace SparseAudit.Repeat
open Finset Visible
open scoped Classical
noncomputable section

/-- The elementary half-life bound includes the endpoint u = 1. -/
theorem rational_defect (u : ℚ) (hi : u ≤ 1) (w : ℕ) :
    (1-u)^w * (1+(w:ℚ)*u) ≤ 1 := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [pow_succ,mul_assoc,Nat.cast_succ]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr hi) _)
    have h := mul_nonneg (add_nonneg (Nat.cast_nonneg (α:=ℚ) w) zero_le_one) (mul_self_nonneg u)
    linarith only [h]

theorem enough (a C : ℚ) (ha : 0 ≤ a) (w l : ℕ)
    (scale : a+1 ≤ w) (size : 2*C+1 ≤ (2:ℚ)^l) :
    let d := (1-1/(a+1))^(w*l)
    0 ≤ d ∧ 2*C*d ≤ 1-d := by
  let u := 1/(a+1)
  have pos : 0 < a+1 := by linarith

  have hv : u ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  have hw : 1 ≤ w*u := by
    unfold u
    rw [← mul_div_assoc,mul_one]
    exact (le_div_iff₀ pos).mpr (by simpa)
  have hu' := sub_nonneg.mpr hv
  have htwo : (1-u)^w * 2 ≤ 1 := by
    apply le_trans _ (rational_defect u hv w)
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hu' _)
  have hd := pow_nonneg hu' (w*l)
  have big := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hu' w) (by decide : (0:ℚ) ≤ 2)) htwo l
  rw [mul_pow,← pow_mul,one_pow] at big
  have hh := (mul_le_mul_of_nonneg_left size hd).trans big
  exact ⟨hd,by unfold u at hh; linarith only [hh]⟩

variable {A X H : Type} [Fintype A] [Fintype X] [Nonempty X] [Fintype H] [Nonempty H]
  {v : X → Bits A} {z : H → Bits A} {r t : ℕ} {C a : ℚ}

/-- The phase tables are common to all requests. Each request can use its own
    paths, but no request may change the space, initial law or observable. -/
theorem exact_product
    (base : Available v t r (1-1/(a+1))) (ha : 0 ≤ a)
    (w l : ℕ) (scale : a+1 ≤ w) (size : 2*C+1 ≤ (2:ℚ)^l)
    (tours : ∀ P : Finset A, P.card ≤ t → ∀ i ∈ P, Nonempty (Tour z P i C)) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (u : Y → Bits A),
      Fintype.card Y = Fintype.card X ^ (w*l) * Fintype.card H ∧
      ∀ P : Finset A, P.card ≤ t → ∀ i ∈ P, HasEdit u P i (r+1) := by
  obtain ⟨B,ft,ne,b,card,allB⟩ := amplify base (w*l)
  letI := ft
  letI := ne
  refine ⟨B × H,inferInstance,inferInstance,join b z,?_,?_⟩
  · rw [Fintype.card_prod,card]
  intro P hp i hi
  obtain ⟨K⟩ := allB P hp i hi
  obtain ⟨tour⟩ := tours P hp i hi
  obtain ⟨d0,cap⟩ := enough a C ha w l scale size
  exact repair hi d0 cap K tour

#print axioms enough
#print axioms exact_product
end
end SparseAudit.Repeat

