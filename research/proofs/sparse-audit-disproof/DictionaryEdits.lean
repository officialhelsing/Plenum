import PowerBudget
import UniformSize
import RoutedTags

/- Full local edits from a single dictionary and a single phase space.
   Every bound below is uniform in both the request and current label. -/
namespace SparseAudit.Marked
open Finset OwnedMasks Visible Repeat RoutedTags
open scoped Classical
noncomputable section
variable {J A H : Type} [DecidableEq J] [DecidableEq A] [Fintype J] [Fintype A]
  [Fintype H] [Nonempty H] {D : J → Finset A} {m n L b t w l : ℕ}

/-- All geometric assumptions are statements about the unmarked dictionary. -/
structure DataBounds (D : J → Finset A) (m n L b t : ℕ) : Prop where
  npos : 0 < n
  lpos : 0 < L
  geo : Sparse D m n L
  sat : 4*n ≤ m
  threshold : 16*n ≤ b
  budget : 8*(t*m) + 4*t ≤ L
  slack : 4*(L + (t+L/3)*m) ≤ 2^m
  deg : ∀ i, 2^m ≤ 2*(pencil D i).card
  maxdeg : ∀ i, (pencil D i).card ≤ 2*2^m
  codeg : ∀ i v, v ≠ i → (pencil D i ∩ pencil D v).card ≤ m
  indexes : Fintype.card J ≤ (2^m)^2
  short : L ≤ 2^m
  room : Fintype.card A + 2*2^m*L*2^(4*n) + L*2^m ≤ 2*2^m*2^m

def showRows (D : J → Finset A) (m L : ℕ) (x : Uniform D m L) := readBit D x.1.val

theorem actual_kernels (h : DataBounds D m n L b t) :
    Available (showRows D m L) t (6*2^m) (1-1/(penalty m L b+1)) := by
  intro P hp i hi
  have idx : IndexBounds univ (pencil D) m := by
    constructor
    · rw [card_univ]
      unfold scale
      exact_mod_cast h.indexes
    · intro j
      unfold scale
      exact_mod_cast h.maxdeg j
  have short : (L:ℚ) ≤ scale m := by unfold scale; exact_mod_cast h.short
  have small := Nat.mul_le_mul_right m hp
  have large := Nat.mul_le_mul_right m (Nat.add_le_add_right hp (L/3))
  obtain ⟨point,row⟩ := edge_bounds D m n L b P i h.npos h.lpos h.geo h.sat h.threshold
    (by have := h.budget; omega) (by have := h.slack; omega)
    (h.deg i) (h.codeg i) idx short h.room hi
  exact ⟨⟨edge D m L b P i,fun x y => (point x y).1,fun x y => (point x y).2.1,
    fun x y => (point x y).2.2,fun x => by linarith [(row x).1],fun x => (row x).2⟩⟩

def localSize (j a m L w l h : ℕ) := labelLimit j a m L ^ (w*l) * h

theorem local_family {C : ℚ} (h : DataBounds D m n L b t)
    (scale : penalty m L b+1 ≤ w) (size : 2*C+1 ≤ (2:ℚ)^l)
    (z : H → Bits A) (tours : ∀ P : Finset A, P.card ≤ t → ∀ i ∈ P, Nonempty (Tour z P i C)) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (u : Y → Bits A),
      Fintype.card Y ≤ localSize (Fintype.card J) (Fintype.card A) m L w l (Fintype.card H) ∧
      LocalEdits u t (6*2^m+1) := by
  haveI := populated D m L
  have a0 : 0 ≤ penalty m L b :=
    mul_nonneg (loss_nonneg m b (1/(L:ℚ)) (div_nonneg zero_le_one (Nat.cast_nonneg L))) (by positivity)
  obtain ⟨Y,ft,ne,u,count,ed⟩ := exact_product (actual_kernels h) a0 w l scale size tours
  refine ⟨Y,ft,ne,u,?_,ed⟩
  rw [count]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (uniform_bound D m L h.short) _)

#print axioms actual_kernels
#print axioms local_family
end
end SparseAudit.Marked

