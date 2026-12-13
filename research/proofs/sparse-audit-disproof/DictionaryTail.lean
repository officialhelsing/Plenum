import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/- The sample is finite. An event may be impossible. We only assume
   an upper bound on the number of coincident hits of a fixed sublist. -/
namespace SparseAudit.Dictionary
open scoped Classical
variable {Ω I : Type} [DecidableEq I] (W : Finset Ω) (U : Finset I) (hits : Ω → Finset I)

def cover (F : Finset I) : Finset Ω := W.filter fun w => F ⊆ hits w

theorem extend_hits (F : Finset I) (h : ℕ) (allowed : ∀ w ∈ W, hits w ⊆ U)
    (many : ∀ w ∈ W, h + F.card ≤ (hits w).card) :
    (cover W hits F).card * h ≤
      ∑ j ∈ U \ F, (cover W hits (insert j F)).card := by
  let V := cover W hits F
  let g := fun (w : Ω) (j : I) => if j ∈ hits w then (1:ℕ) else 0
  have lower (w : Ω) (hw : w ∈ V) : h ≤ ∑ j ∈ U \ F, g w j := by
    obtain ⟨mem,sub⟩ := Finset.mem_filter.mp hw
    have eq : (U \ F).filter (fun j => j ∈ hits w) = hits w \ F := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨allowed w mem a.1,a.2⟩,a.1⟩⟩
    unfold g
    rw [← Finset.sum_filter,eq,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,
      Finset.card_sdiff_of_subset sub]
    have := many w mem
    omega
  have step := Finset.sum_le_sum (s := V) lower
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_comm] at step
  apply le_trans step
  apply Finset.sum_le_sum
  intro j _
  have eq : V.filter (fun w => j ∈ hits w) = cover W hits (insert j F) := by
    ext w
    simp only [V,cover,Finset.mem_filter,Finset.insert_subset_iff]
    exact ⟨fun a => ⟨a.1.1,a.2,a.1.2⟩,fun a => ⟨⟨a.1,a.2.2⟩,a.2.1⟩⟩
  dsimp only [g]
  rw [← Finset.sum_filter,eq]
  simp

/-- Integer form of a factorial-moment tail bound. The sample W may
    already be restricted to the bad event. M is the original mass. -/
theorem extension_bound (M d h s : ℕ) (allowed : ∀ w ∈ W, hits w ⊆ U)
    (many : ∀ w ∈ W, h + s ≤ (hits w).card)
    (joint : ∀ F ⊆ U, F.card = s → (cover W hits F).card * d^s ≤ M) :
    W.card * (h*d)^s ≤ M * U.card^s := by
  have recBound (r : ℕ) (F : Finset I) (sub : F ⊆ U) (sz : F.card + r = s) :
      (cover W hits F).card * h^r * d^s ≤ M * U.card^r := by
    induction r generalizing F with
    | zero =>
      rw [pow_zero,pow_zero,mul_one,mul_one]
      exact joint F sub (by omega)
    | succ r ih =>
      have step := extend_hits W U hits F h allowed
        (fun w hw => (Nat.add_le_add_left (show F.card ≤ s by omega) h).trans (many w hw))
      have nextBound (j : I) (hj : j ∈ U \ F) :
          (cover W hits (insert j F)).card * h^r * d^s ≤ M * U.card^r := by
        obtain ⟨mem,fresh⟩ := Finset.mem_sdiff.mp hj
        apply ih _ (Finset.insert_subset_iff.mpr ⟨mem,sub⟩)
        rw [Finset.card_insert_of_notMem fresh]
        omega
      calc
        _ = (cover W hits F).card * h * h^r * d^s := by rw [pow_succ]; ring
        _ ≤ (∑ j ∈ U \ F, (cover W hits (insert j F)).card) * h^r * d^s :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ step)
        _ = ∑ j ∈ U \ F, (cover W hits (insert j F)).card * h^r * d^s := by
          simp only [Finset.sum_mul]
        _ ≤ ∑ _j ∈ U \ F, M * U.card^r := Finset.sum_le_sum nextBound
        _ = (U \ F).card * (M * U.card^r) := by simp
        _ ≤ U.card * (M * U.card^r) :=
          Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
        _ = M * U.card^(r+1) := by rw [pow_succ]; ring
  have result := recBound s ∅ (Finset.empty_subset _) (by simp)
  simpa only [cover,Finset.empty_subset,Finset.filter_true,mul_pow,mul_assoc] using result

#print axioms extension_bound
end SparseAudit.Dictionary
