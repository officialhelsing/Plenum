import RangeSequences

namespace CutBounds
open Real Filter Topology
set_option autoImplicit false
noncomputable section

theorem edgeLog {e t loss : ℕ} {h : ℝ} (base : h ≤ t)
    (small : (loss:ℝ)+2 < h) (count : t ≤ bitsUsed e + loss) :
    0 < e ∧ h-((loss:ℝ)+2) ≤ binaryLog e := by
  have c : (t:ℝ) ≤ (bitsUsed e:ℝ) + loss := by exact_mod_cast count
  have p : 0 < e := by
    by_contra! nil
    have z : bitsUsed e ≤ 0 := Nat.clog_le_of_le_pow (by simp [Nat.eq_zero_of_le_zero nil])
    rw [Nat.eq_zero_of_le_zero z,Nat.cast_zero] at c
    linarith
  exact ⟨p,by linarith [(binaryCeiling e p).2]⟩

theorem nodeLog {w Δ t loss : ℕ} {h : ℝ} (base : h ≤ t)
    (wp : 0 < w) (dp : 0 < Δ)
    (count : t ≤ bitsUsed w + min (bitsUsed w) (bitsUsed Δ) + loss) :
    max (h/2) (h-binaryLog Δ) - ((loss:ℝ)+2) ≤ binaryLog w := by
  have a := (binaryCeiling w wp).2
  have b := (binaryCeiling Δ dp).2
  have x : (t:ℝ) ≤ (bitsUsed w:ℝ)+bitsUsed w+loss := by
    exact_mod_cast (show t ≤ bitsUsed w+bitsUsed w+loss by omega)
  have y : (t:ℝ) ≤ (bitsUsed w:ℝ)+bitsUsed Δ+loss := by
    exact_mod_cast (show t ≤ bitsUsed w+bitsUsed Δ+loss by omega)
  rw [sub_le_iff_le_add]
  exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) loss]) (by linarith)

/-- Lower half of the size theorem. The error sequence is fixed before
the choice of the graph, gate basis, vertex set or guess cap. -/
theorem lowerRange {n s r : ℕ → ℕ} (inf : Tendsto n atTop atTop)
    (valid : ∀ᶠ i in atTop, 0 < n i ∧ (n i)^2 ≤ s i ∧ s i ≤ 2^(n i)/n i)
    (few : Tendsto (fun i => (r i:ℝ)/mainTerm (s i)) atTop (𝓝 0)) :
    ∃ err : ℕ → ℝ,
      (∀ i, 0 ≤ err i) ∧
      Tendsto (fun i => err i / mainTerm (s i)) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∀ {V E : Type} [DecidableEq V] [DecidableEq E]
        (G : Program (Addr (n i)) V E) (full : Bool),
        Restricted G (r i) → (∀ y, Accepts G y ↔ ¬ realizable full (n i) (s i) y) →
        0 < G.edges.card ∧ mainTerm (s i) - err i ≤ binaryLog G.edges.card ∧
        ∀ W Δ, vertexModel G W Δ →
          max (mainTerm (s i)/2) (mainTerm (s i)-binaryLog Δ) - err i ≤ binaryLog W.card := by
  obtain ⟨limit,bound⟩ := rangedCut (s := s) inf valid few
  refine ⟨fun i => (cutLoss (n i) (s i) (r i):ℝ)+2,fun _ => by positivity,limit,?_⟩
  have large := (growingScale (growingThreshold (s := s) inf valid)).eventually
    (eventually_ge_atTop ((2:ℝ)^48))
  filter_upwards [valid,large,bound,limit.eventually_lt_const one_pos] with i ok big cut little
  intro V E dv de G full rep correct
  have h := sliceComparison (n := n i) (s := s i) ok big
  have p := h.2.1
  have base := h.2.2.1
  have small := (div_lt_iff₀ p).mp little
  rw [one_mul] at small
  obtain ⟨edges,nodes⟩ := cut G full rep correct
  obtain ⟨pos,num⟩ := edgeLog base small edges
  refine ⟨pos,num,?_⟩
  intro W Δ model
  exact nodeLog base (Finset.card_pos.mpr ⟨_,model.start⟩)
    (lt_of_lt_of_le (by decide : (0:ℕ)<2) model.cap) (nodes W Δ model)

#print axioms edgeLog
#print axioms nodeLog
#print axioms lowerRange
end
end CutBounds

