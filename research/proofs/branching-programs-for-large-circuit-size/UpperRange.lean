import Build
import Cost

namespace CutBounds.Ordered
open Finset
set_option autoImplicit false
open Filter Topology

theorem edgePositive {N Δ : ℕ} {V : Type} [DecidableEq V]
    {D : Graph N V} (l : Legal D Δ) (ne : D.root ≠ D.no) :
    0 < (program l).edges.card := by
  have step := l.step D.root l.root
  unfold legalAt at step
  have witness : (arcs (D.cmd D.root)).Nonempty := by
    cases eq : D.cmd D.root with
    | halt =>
      rw [eq] at step
      exact (ne (step.resolve_left l.initial)).elim
    | ask i f => exact ⟨_,mem_image_of_mem _ (mem_univ true)⟩
    | pick T =>
      rw [eq] at step
      obtain ⟨u,m⟩ := step.1
      exact ⟨_,mem_image_of_mem _ m⟩
  obtain ⟨a,m⟩ := witness
  exact card_pos.mpr ⟨(D.root,a),(edgeMem D).mpr ⟨l.root,m⟩⟩

theorem fromPower {w u : ℕ} (pos : 0 < w) (le : w ≤ 2^u) :
    binaryLog w ≤ u := by
  have e := binaryMono (by exact_mod_cast pos : (0:ℝ)<w)
    (by exact_mod_cast le : (w:ℝ) ≤ (2:ℝ)^u)
  rwa [binaryPower] at e

variable {n s : ℕ}

theorem cappedUpper (large : 4 ≤ n) (ok : admissible n s) (full : Bool)
    (Δ : ℕ) (two : 2 ≤ Δ) :
    ∃ (V : Type) (_ : DecidableEq V) (D : Graph (2^n) V) (l : Legal D Δ),
      (∀ x, Accepts (program l) x ↔ ¬ realizable full n s x) ∧
      Restricted (program l) 0 ∧ vertexModel (program l) D.nodes Δ ∧
      0 < D.nodes.card ∧
      binaryLog D.nodes.card ≤ max (mainTerm s/2) (mainTerm s-binaryLog Δ) + 32*s := by
  classical
  obtain ⟨V,inst,D,l,_,_,c,w⟩ := build _ (tableBits full n s) two
  have v : 0 < D.nodes.card := card_pos.mpr ⟨_,l.root⟩
  refine ⟨V,inst,D,l,?_,readOnce l,model l,v,(fromPower v w).trans (tierCost large ok two)⟩
  intro x
  rw [c]
  simp [easyTables]

theorem deterministicUpper (large : 4 ≤ n) (ok : admissible n s) (full hard : Bool) :
    ∃ (V : Type) (_ : DecidableEq V) (D : Graph (2^n) V) (l : Legal D 2),
      fixed D ∧ (∀ x, Accepts (program l) x ↔
        if hard then ¬ realizable full n s x else realizable full n s x) ∧
      Restricted (program l) 0 ∧ vertexModel (program l) D.nodes 2 ∧
      0 < D.nodes.card ∧ 0 < (program l).edges.card ∧
      binaryLog D.nodes.card ≤ mainTerm s + 32*s ∧
      binaryLog (program l).edges.card ≤ mainTerm s + 32*s := by
  classical
  obtain ⟨V,inst,D,l,ne,det,c,w,e⟩ := binaryBuild _ (tableBits full n s) hard
  have v : 0 < D.nodes.card := card_pos.mpr ⟨_,l.root⟩
  have p := edgePositive l ne
  refine ⟨V,inst,D,l,det,?_,readOnce l,model l,v,p,?_,(fromPower p e).trans (plainCost large ok)⟩
  · intro x
    rw [c]
    simp [easyTables]
  · exact (fromPower v (w.trans (Nat.pow_le_pow_right (by decide)
      (show descriptionBits n s + 3*n + 4 ≤ descriptionBits n s + 3*n + 5 by omega)))).trans
      (plainCost large ok)

#print axioms edgePositive
#print axioms fromPower
#print axioms cappedUpper
#print axioms deterministicUpper
end CutBounds.Ordered
