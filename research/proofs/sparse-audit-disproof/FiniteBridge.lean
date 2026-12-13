import PanelPolynomial
import DictionaryEdits
import Mathlib.FieldTheory.Finite.GaloisField

namespace SparseAudit.Bridge
open Finset Marked Visible Repeat
open scoped Classical
noncomputable section

theorem log_labels {j a m : ℕ} (h : 1 ≤ m)
    (hj : j ≤ (2^m)^2) (ha : a ≤ (2^m)^2) (L : ℕ) :
    labelLimit j a m L ≤ 2^(8*L*m) := by
  let q : ℕ := 2^m
  have hq : 2 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have h2 : 4 ≤ q^2 := by rw [sq]; exact Nat.mul_le_mul hq hq
  have ha1 : a+1 ≤ q^2 * 2 := by change a ≤ q^2 at ha; omega
  have hj' : j ≤ q^2 := hj
  have plus : j*(a+1)+1 ≤ q^6 := by
    apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul hj' ha1) 1)
    have x : 1 ≤ q^2*q^2 := Nat.mul_le_mul (show 1 ≤ q^2 by omega) (show 1 ≤ q^2 by omega)
    calc
      _ ≤ (q^2*q^2)*4 := by rw [← mul_assoc]; omega
      _ ≤ (q^2*q^2)*q^2 := Nat.mul_le_mul_left _ h2
      _ = q^6 := by ring
  unfold labelLimit
  apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left plus L))
  unfold q
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add]
  exact le_of_eq (congrArg (fun j : ℕ => (2:ℕ)^j) (by ring))

theorem log_total {j a m h R : ℕ} (hm : 1 ≤ m)
    (hj : j ≤ (2^m)^2) (ha : a ≤ (2^m)^2) (hh : h ≤ 2^R)
    (L w l : ℕ) :
    localSize j a m L w l h ≤ 2^(8*L*m*(w*l)+R) := by
  rw [pow_add,pow_mul (2:ℕ) (8*L*m)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (log_labels hm hj ha L) _) hh

/-- From the two independent finite designs to distinct observable tables.
    No matching assumption, hidden random seed or entropy bound is a premise. -/
theorem visible_bound {J A H : Type} [Fintype J] [DecidableEq J]
    [Fintype A] [DecidableEq A] [Fintype H] [Nonempty H]
    {m n L b t w l R u : ℕ} {C : ℚ} {D : J → Finset A}
    (h : DataBounds D m n L b t) (ha : Fintype.card A = (2^m)^2)
    (scale : penalty m L b+1 ≤ w) (size : 2*C+1 ≤ (2:ℚ)^l)
    (z : H → Bits A) (tours : ∀ P : Finset A, P.card ≤ t → ∀ i ∈ P, Nonempty (Tour z P i C))
    (count : Fintype.card H ≤ 2^R) (hu : 1 ≤ u)
    (split : 2^m*m < 2^u*t)
    (reserve : 3+3*u ≤ m)
    (room : 6*2^m + 1 + (8*L*m*(w*l)+R) ≤ 2^(m+u)) :
    Family (Fin (2^(m+u)*2^(m+u))) (2^(m+u)) (2^(m+u) * 2^(4*u+3)) := by
  let F := GaloisField 2 (2*u)
  letI : Fintype F := Fintype.ofFinite F
  have field : Fintype.card F = 2^(2*u) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 (2*u) (by omega)
  have hm : 1 ≤ m := by omega
  obtain ⟨Y,fy,ny,v,labels,edit⟩ := local_family h scale size z tours
  letI := fy
  letI := ny
  have bound := labels.trans (log_total hm h.indexes ha.le count L w l)
  have addr : 2^(m+u)*2^(m+u) ≤ Fintype.card F * Fintype.card A := by
    rw [field,ha,← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have digits : Fintype.card A ≤ Fintype.card F ^ m := by
    rw [ha,field,← pow_mul,← pow_mul,mul_comm m 2]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (by omega))
  have space : (2^(m+u)-1)*m < Fintype.card F * t := by
    have aux := Nat.mul_lt_mul_of_pos_left split (show 0 < 2^u by positivity)
    rw [field,two_mul,pow_add,pow_add, mul_assoc (2^u) (2^u)]
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ 1))
    rw [mul_comm (2^m),mul_assoc]
    exact aux
  have tag : 8*2^(m+u)*(Fintype.card F * Fintype.card F) =
      2^(m+u) * 2^(4*u+3) := by
    rw [field,← pow_add,show 2*u+2*u=4*u by omega,pow_add (2:ℕ) (4*u) 3]
    ring
  have tags : 8*2^(m+u)*(Fintype.card F * Fintype.card F) ≤ 2^(m+u)*2^(m+u) := by
    rw [tag]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  rw [← tag]
  exact Panels.full_panel F addr digits space tags v edit bound room (by omega)

#print axioms log_total
#print axioms visible_bound
end
end SparseAudit.Bridge

