import ResidualWalk

namespace CutBounds.Ordered
open Finset
set_option autoImplicit false
variable {N : ℕ}
abbrev Bits (N : ℕ) := Word (Fin N)
abbrev Bag (N : ℕ) := Finset (Bits N)

def narrow (A : Bag N) (i : Fin N) (b : Bool) := A.filter fun y => y i = b

def heavy (Y : Bag N) (b : ℕ) (i : Fin N) :=
  (univ.image (forbiddenAt Y i.val)).filter fun A => b < A.card

theorem initialBag (Y : Bag N) (x : Bits N) : forbiddenAt Y 0 x = Y := by
  simp [forbiddenAt]

theorem narrowNext (Y : Bag N) (x : Bits N) (i : Fin N) :
    narrow (forbiddenAt Y i.val x) i (x i) = forbiddenAt Y (i.val+1) x := by
  ext y
  simp only [narrow,forbiddenAt,mem_filter]
  constructor
  · rintro ⟨⟨a,d⟩,e⟩
    refine ⟨a,fun k hk => ?_⟩
    by_cases lt : k.val < i.val
    · exact d k lt
    have eq : k = i := Fin.ext (by omega)
    exact eq.symm ▸ e
  · rintro ⟨a,d⟩
    exact ⟨⟨a,fun k hk => d k (by omega)⟩,d i (by omega)⟩

theorem finalBag (Y : Bag N) (x : Bits N) :
    forbiddenAt Y N x = ∅ ↔ x ∉ Y := by
  constructor
  · intro e hx
    have m : x ∈ forbiddenAt Y N x := mem_filter.mpr ⟨hx,fun _ _ => rfl⟩
    exact notMem_empty _ (e ▸ m)
  · intro hx
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨a,d⟩ := mem_filter.mp hy
    have e : y = x := funext fun i => d i i.isLt
    exact hx (e ▸ a)

theorem lightBag {Y : Bag N} {b : ℕ} {i : Fin N} {x : Bits N}
    (h : forbiddenAt Y i.val x ∉ heavy Y b i) : (forbiddenAt Y i.val x).card ≤ b :=
  le_of_not_gt fun lt => h (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ x),lt⟩)

theorem heavyBound (Y : Bag N) (b : ℕ) (i : Fin N) :
    (heavy Y b i).card ≤ Y.card / (b+1) := by
  let H := heavy Y b i
  have sub : H.biUnion id ⊆ Y := by
    intro y hy
    obtain ⟨A,m,t⟩ := mem_biUnion.mp hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_filter.mp m).1
    exact (mem_filter.mp t).1
  have dis : (H : Set (Bag N)).PairwiseDisjoint id := by
    intro A ha B hb ne
    apply disjoint_left.mpr
    intro y ya yb
    obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    obtain ⟨z,_,rfl⟩ := mem_image.mp (mem_filter.mp hb).1
    have eq (k : Fin N) (l : k.val < i.val) : x k = z k :=
      ((mem_filter.mp ya).2 k l).symm.trans ((mem_filter.mp yb).2 k l)
    apply ne
    ext w
    simp only [forbiddenAt,mem_filter]
    exact and_congr_right (fun _ => ⟨fun d k l => (d k l).trans (eq k l),
      fun d k l => (d k l).trans (eq k l).symm⟩)
  apply (Nat.le_div_iff_mul_le (by omega : 0 < b+1)).mpr
  calc
    H.card * (b+1) = ∑ _A ∈ H, (b+1) := by simp
    _ ≤ ∑ A ∈ H, (id A).card := sum_le_sum fun _ m => (mem_filter.mp m).2
    _ = (H.biUnion id).card := (card_biUnion dis).symm
    _ ≤ _ := card_le_card sub

theorem unionPrice {α γ : Type} [DecidableEq γ] {A : Finset α} {F : α → Finset γ}
    {m : ℕ} (h : ∀ a ∈ A, (F a).card ≤ m) :
    (A.biUnion F).card ≤ A.card * m :=
  card_biUnion_le.trans ((sum_le_sum h).trans (by simp))

#print axioms initialBag
#print axioms narrowNext
#print axioms finalBag
#print axioms lightBag
#print axioms heavyBound
#print axioms unionPrice
end CutBounds.Ordered
