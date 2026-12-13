import DirectHall
import EntropyGoal
import Simultaneous

/- The charge inequality replaces the conditional walk hypothesis.
   The statements here use the original positive-mass visible law. -/
namespace SparseAudit.Phase
open Finset Visible Repeat Marked Sizes RoutedTags Entropy
open scoped Classical
noncomputable section

theorem charged_product {N : ℕ} {X H : Type} [Fintype X] [Nonempty X] [Fintype H] [Nonempty H]
    {v : X → Bits (Fin N)} {z : H → Bits (Fin N)} {t r : ℕ} {a C : ℚ} (cn : 0 ≤ C)
    (base : Available v t r (1-1/(a+1))) (ha : 0 ≤ a)
    (w l : ℕ) (scale : a+1 ≤ w) (size : 2*C+1 ≤ (2:ℚ)^l)
    (credits : ∀ P : Finset (Fin N), P.card ≤ t → ∀ i ∈ P, Charge P z i C) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (u : Y → Bits (Fin N)),
      Fintype.card Y = Fintype.card X ^ (w*l) * Fintype.card H ∧
      ∀ P : Finset (Fin N), P.card ≤ t → ∀ i ∈ P, HasEdit u P i (r+1) := by
  obtain ⟨B,ft,ne,b,card,allB⟩ := amplify base (w*l)
  letI := ft
  letI := ne
  refine ⟨B × H,inferInstance,inferInstance,join b z,?_,?_⟩
  · rw [Fintype.card_prod,card]
  intro P hp i hi
  obtain ⟨K⟩ := allB P hp i hi
  have good := credits P hp i hi
  obtain ⟨_,cap⟩ := enough a C ha w l scale size
  exact Phase.repair K good hi cn cap

theorem charged_local {N : ℕ} {J H : Type} [Fintype J] [DecidableEq J] [Fintype H] [Nonempty H]
    {m n L b t w l : ℕ} {D : J → Finset (Fin N)} {C : ℚ} (cn : 0 ≤ C) (h : DataBounds D m n L b t)
    (scale : penalty m L b+1 ≤ w) (size : 2*C+1 ≤ (2:ℚ)^l)
    (z : H → Bits (Fin N)) (credits : ∀ P : Finset (Fin N), P.card ≤ t → ∀ i ∈ P, Charge P z i C) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (u : Y → Bits (Fin N)),
      Fintype.card Y ≤ localSize (Fintype.card J) (Fintype.card (Fin N)) m L w l (Fintype.card H) ∧
      LocalEdits u t (6*2^m+1) := by
  haveI := populated D m L
  have a0 : 0 ≤ penalty m L b :=
    mul_nonneg (loss_nonneg m b (1/(L:ℚ)) (div_nonneg zero_le_one (Nat.cast_nonneg L))) (by positivity)
  obtain ⟨Y,ft,ne,u,count,ed⟩ := charged_product cn (actual_kernels h) a0 w l scale size credits
  refine ⟨Y,ft,ne,u,?_,ed⟩
  rw [count]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (uniform_bound D m L h.short) _)

theorem charged_visible {N : ℕ} {J H : Type} [Fintype J] [DecidableEq J]
    [Fintype H] [Nonempty H]
    {m n L b t w l R u : ℕ} {C : ℚ} {D : J → Finset (Fin N)}
    (cn : 0 ≤ C) (h : DataBounds D m n L b t) (ha : Fintype.card (Fin N) = (2^m)^2)
    (scale : penalty m L b+1 ≤ w) (size : 2*C+1 ≤ (2:ℚ)^l)
    (z : H → Bits (Fin N)) (credits : ∀ P : Finset (Fin N), P.card ≤ t → ∀ i ∈ P, Charge P z i C)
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
  obtain ⟨Y,fy,ny,v,labels,edit⟩ := charged_local cn h scale size z credits
  letI := fy
  letI := ny
  have bound := labels.trans (Bridge.log_total hm h.indexes ha.le count L w l)
  have addr : 2^(m+u)*2^(m+u) ≤ Fintype.card F * Fintype.card (Fin N) := by
    rw [field,ha,← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have digits : Fintype.card (Fin N) ≤ Fintype.card F ^ m := by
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

theorem at_scale {n m u : ℕ}
    (hn : 192 ≤ n) (hm : m=n*n) (lo : 48*n ≤ u) (hi : u ≤ 52*n)
    :
    Family (Fin (2^(m+u)*2^(m+u))) (2^(m+u)) (2^(m+u)*2^(4*u+3)) := by
  have addresses := Fintype.card_fin ((2^m)^2)
  have dic := Blocks.dictionary_exists hn hm addresses
  have phase := board m (by rw [hm]; exact Nat.mul_pos (by omega) (by omega))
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
  exact charged_visible (by positivity) tri addresses (price par) (cap par) z
    (fun P hp => walk P (hp.trans tj)) count (by omega) (split par lo)
    (by omega) (room par lo)

theorem table_family (M : ℕ) (start : 46080 ≤ M) :
    Family (Fin (2^M * 2^M)) (2^M) (2^M * 2^(208 * Nat.sqrt M + 3)) := by
  obtain ⟨n,u,hn,lo,hi,rfl⟩ := window start
  obtain ⟨S,ne,bound,edits⟩ := at_scale hn rfl lo hi
  refine ⟨S,ne,bound.trans ?_,edits⟩
  have le : n ≤ Nat.sqrt (n*n+u) := Nat.le_sqrt.mpr (by omega)
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem uniform_bound (M : ℕ) (start : 46080 ≤ M) :
    ∃ p : Law (2^M), (∀ x, p.mass x = (p.S.card:ℝ)⁻¹) ∧ admissible p ∧
      shannon p ≤ ((2^M * 2^(208*Nat.sqrt M+3) : ℕ) : ℝ) :=
  from_family (table_family M start)

/-- Negation of the positive-power Shannon entropy bound. -/
theorem no_power_bound : ¬Conjecture := by
  rintro ⟨δ,hd,M₀,claim⟩
  obtain ⟨M,large,start,strict⟩ := eventual_small δ hd M₀
  obtain ⟨p,_,good,small⟩ := uniform_bound M start
  exact (not_lt_of_ge ((claim M large p good).trans small)) strict


#check @no_power_bound
#print axioms charged_visible
#print axioms table_family
#print axioms uniform_bound
#print axioms no_power_bound
end
end SparseAudit.Phase

