import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/- An integer count of deletion-resilient binary columns. This proof uses
   no independence or probability axioms and permits adaptive deletions. -/
namespace SparseAudit.Columns
open Finset Module
open scoped Classical
noncomputable section

abbrev F := ZMod 2
abbrev V (K : Type) := K → F
abbrev Form (K : Type) := V K →ₗ[F] F
def score (a : F) : ℕ := if a=0 then 3 else 1

theorem shift_score : ∀ a b : ZMod 2, b ≠ 0 → score a + score (a+b) = 4 := by decide

variable {T K : Type} [Fintype T] [Fintype K]

theorem average (f : Form K) (hf : f ≠ 0) :
    (∑ x : V K, score (f x)) = 2 * Fintype.card (V K) := by
  obtain ⟨v,hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! e
    exact hf (LinearMap.ext e)
  have twice : (∑ x, (score (f x) + score (f (x+v)))) = Fintype.card (V K)*4 := by
    have each (x : V K) : score (f x)+score (f (x+v))=4 := by
      rw [map_add]
      exact shift_score _ _ hv
    simp only [each, sum_const,card_univ,smul_eq_mul]
  have eq : (∑ x, score (f (x+v))) = ∑ x, score (f x) :=
    Equiv.sum_comp (Equiv.addRight v) (fun x => score (f x))
  rw [sum_add_distrib,eq] at twice
  omega

def totalScore (w : T → V K) (f : Form K) : ℕ := ∏ t, score (f (w t))

theorem score_mass (f : Form K) (hf : f ≠ 0) :
    (∑ w : T → V K, totalScore w f) =
      2^Fintype.card T * Fintype.card (T → V K) := by
  unfold totalScore
  rw [← Fintype.prod_sum (fun (_ : T) x => score (f x))]
  simp [average f hf,mul_pow]

theorem card_V (K : Type) [Fintype K] : Fintype.card (V K) = 2^Fintype.card K := by
  simp [V,F,ZMod.card]

theorem room {Q h k : ℕ} (pos : 0<Q) (size : h=8*Q) (small : k≤Q) :
    2^k * 2^h < 3^(h-Q) := by
  rw [← pow_add]
  have step : 2^(9*Q) < 3^(7*Q) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  rw [show h-Q=7*Q by omega]
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) step

omit [Fintype K] in
/-- If a nonzero form vanishes on all undeleted columns, the score is large. -/
theorem expensive {Q : ℕ} (w : T → V K) (f : Form K) (B : Finset T)
    (hB : B.card ≤ Q) (bad : ∀ t, t ∉ B → f (w t)=0) :
    3^(Fintype.card T-Q) ≤ totalScore w f := by
  have small : 3^(Fintype.card T-Q) ≤ 3^Bᶜ.card := by
    rw [card_compl]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hB _)
  have eq : (∏ i ∈ Bᶜ, score (f (w i))) = 3^Bᶜ.card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro i hi
    simp [score,bad _ (mem_compl.mp hi)]
  rw [← eq] at small
  apply small.trans
  unfold totalScore
  exact prod_le_prod_of_subset_of_one_le' (subset_univ _) (fun i _ _ => by unfold score; split <;> decide)

theorem resilient (T K : Type) [Fintype T] [Fintype K] {Q : ℕ}
    (pos : 0<Q) (size : Fintype.card T=8*Q) (small : Fintype.card K≤Q) :
    ∃ w : T → V K, ∀ B : Finset T, B.card ≤ Q →
      Submodule.span F (Set.range (fun j : {i // i ∉ B} => w j.val)) = ⊤ := by
  let equiv : V K ≃ Form K := ((Pi.basisFun F K).constr F (M':=F)).toEquiv
  letI : Fintype (Form K) := Fintype.ofEquiv _ equiv
  let D : Finset (Form K) := univ.erase 0
  have cd : D.card ≤ 2^Fintype.card K := by
    rw [← card_V, Fintype.card_congr equiv]
    exact card_le_univ _
  have low : D.card * 2^Fintype.card T < 3^(Fintype.card T-Q) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ cd) (room pos size small)
  have tot : (∑ w : T → V K, ∑ f ∈ D, totalScore w f) <
      ∑ _w : T → V K, 3^(Fintype.card T-Q) := by
    rw [sum_comm]
    have eq : (∑ f ∈ D, ∑ w : T → V K, totalScore w f) =
        ∑ _f ∈ D, 2^Fintype.card T * Fintype.card (T → V K) :=
      sum_congr rfl (fun f hf => score_mass f (mem_erase.mp hf).1)
    rw [eq,sum_const,sum_const,card_univ,smul_eq_mul,smul_eq_mul,
        ← Nat.mul_assoc,Nat.mul_comm (Fintype.card (T → V K))]
    exact Nat.mul_lt_mul_of_pos_right low (Fintype.card_pos)
  obtain ⟨w,h⟩ : ∃ w : T → V K, (∑ f ∈ D, totalScore w f) < 3^(Fintype.card T-Q) := by
    by_contra! no
    exact (not_le_of_gt tot) (sum_le_sum fun x _ => no x)
  refine ⟨w, fun B hb => ?_⟩
  by_contra ne
  let S : Submodule F (V K) := Submodule.span F (Set.range (fun j : {i // i ∉ B} => w j.val))
  have proper : S < ⊤ := lt_top_iff_ne_top.mpr ne
  have ex : ∃ f : Form K, f ≠ 0 ∧ S ≤ LinearMap.ker f :=
    Submodule.exists_le_ker_of_lt_top (K:=F) (V:=V K) S proper
  obtain ⟨f,hf,ker⟩ := ex
  have gone (i : T) (out : i ∉ B) : f (w i)=0 :=
    ker (Submodule.subset_span (Set.mem_range.mpr ⟨⟨i,out⟩,rfl⟩))
  have one : totalScore w f ≤ ∑ g ∈ D, totalScore w g :=
    single_le_sum (f:=totalScore w) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hf,mem_univ _⟩)
  exact (not_le_of_gt h) ((expensive w f B hb gone).trans one)

#print axioms resilient

/-- A basis can always be taken from the surviving columns. Extend its
    coefficients by zero, so at most dim V columns carry a correction. -/
theorem short (w : T → V K) (B : Finset T)
    (span : Submodule.span F (Set.range (fun j : {i // i ∉ B} => w j.val)) = ⊤)
    (d : V K) :
    ∃ a : T → F, (∑ i, a i • w i) = d ∧
       (∑ i, if a i = 0 then (0:ℕ) else 1) ≤ Fintype.card K ∧
       ∀ i ∈ B, a i = 0 := by
  let col := fun j : {i // i ∉ B} => w j.val
  obtain ⟨J,p,inj,full,ind⟩ := exists_linearIndependent' F col
  let q : J → T := fun j => (p j).val
  have iq : Function.Injective q := fun _ _ h => inj (Subtype.ext h)
  letI := Fintype.ofInjective q iq
  let b := Basis.mk ind (full.trans span).ge
  have eq (j) : b j = w (q j) := Basis.mk_apply _ _ _
  have num : Fintype.card J = Fintype.card K := by
    rw [← finrank_eq_card_basis b]
    exact finrank_pi F
  let a := Function.extend q (fun j => b.repr d j) (fun _ => (0:F))
  have atcol (j) : a (q j) = b.repr d j := iq.extend_apply _ _ j
  have zero (i) (h : i ∉ Set.range q) : a i=0 :=
    Function.extend_apply' _ _ _ h
  refine ⟨a,?_,?_,?_⟩
  · refine Eq.trans ?_ (b.sum_repr d)
    symm
    apply Fintype.sum_of_injective q iq
    · intro i hi
      rw [zero i hi, zero_smul]
    · intro j
      rw [eq j, atcol j]
  · let u := fun i => if a i = 0 then (0:ℕ) else 1
    have e : (∑ j, u (q j)) = ∑ i, u i :=
      Fintype.sum_of_injective q iq _ _ (fun i h => by simp [u,zero i h]) (fun _ => rfl)
    change (∑ i, u i) ≤ _
    rw [← e, ← num]
    calc
      _ ≤ ∑ _j : J, (1:ℕ) := by
          apply sum_le_sum; intro j _; unfold u; split <;> decide
      _ = _ := by simp
  · intro i hi
    apply zero
    rintro ⟨j,rfl⟩
    exact (p j).property hi

#print axioms short

-- extension point
end
end SparseAudit.Columns
