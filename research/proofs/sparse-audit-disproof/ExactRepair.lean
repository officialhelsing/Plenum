import HallRepair
import FiniteHallLocal
import Mathlib.Data.Fintype.EquivFin

/- Extract a matching from the actual walk hypotheses. All charges count
   repeated visits with multiplicity. The endpoint map can have large cost. -/
namespace SparseAudit.ExactRepair
open Finset
open scoped Classical
noncomputable section

def bit (P : Prop) : ℚ := if P then 1 else 0

theorem bit_nn (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> simp

theorem bit_le (P : Prop) : bit P ≤ 1 := by unfold bit; split <;> simp

theorem order {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  by_cases p : P
  · simp [bit, p, h p]
  · simpa [bit, p] using bit_nn Q

variable {I X : Type*} [Fintype I] [Fintype X]

def visits (len : I → ℕ) (w : I → ℕ → X) (x : X) : ℚ :=
  ∑ i, ∑ j ∈ range (len i), bit (w i j = x)

theorem bounded (len : I → ℕ) (w : I → ℕ → X) (z : X → ℚ) (C : ℚ)
    (hz : ∀ x, 0 ≤ z x) (bound : ∀ x, visits len w x ≤ C) :
    (∑ i, ∑ j ∈ range (len i), z (w i j)) ≤ C * ∑ x, z x := by
  have count (v : X) : (∑ x, bit (v=x) * z x) = z v := by
    simp [bit,ite_mul]
  calc
    _ = ∑ x, visits len w x * z x := by
      unfold visits
      simp only [sum_mul]
      rw [sum_comm (s:=univ) (t:=univ) (f:=fun x i =>
        ∑ j ∈ range (len i), bit (w i j=x) * z x)]
      apply sum_congr rfl
      intro i _
      rw [sum_comm (s:=univ) (t:=range (len i)) (f:=fun x j => bit (w i j=x) * z x)]
      simp only [count]
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (bound x) (hz x)

variable {L R : Type*} [Fintype L] [Fintype R]

/-- L and R are the labels with target bit zero and one. The two walks
    meet at a legal flip. Every same-side step can be combined with an
    incident base edge. They need only visit each vertex at most C times. -/
structure Routes (k : L → R → ℚ) (ok : L → R → Prop) (C : ℚ) where
  ends : L ≃ R
  n : L → ℕ
  m : L → ℕ
  l : L → ℕ → L
  r : L → ℕ → R
  start : ∀ i, l i 0 = i
  finish : ∀ i, r i (m i) = ends i
  flip : ∀ i, ok (l i (n i)) (r i 0)
  before : ∀ i j, j<n i → ∀ y, 0<k (l i (j+1)) y → ok (l i j) y
  after : ∀ i j, j<m i → ∀ x, 0<k x (r i j) → ok x (r i (j+1))
  leftCap : ∀ x, visits n (fun i j => l i (j+1)) x ≤ C
  rightCap : ∀ y, visits m r y ≤ C
  same : ∀ i, (∑ y, k i y) = ∑ x, k x (ends i)

variable {k : L → R → ℚ} {ok : L → R → Prop} {C δ : ℚ}

/-- Weighted loss along the walks for arbitrary cut functions. -/
theorem loss (p : Routes k ok C)
    (row : ∀ i, 1-δ ≤ ∑ y, k i y) (sub : ∀ i, ∑ y, k i y ≤ 1)
    (d0 : 0 ≤ δ) (a u : L → ℚ) (b v : R → ℚ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (bridge : ∀ i, a (p.l i (p.n i)) ≤ b (p.r i 0))
    (before : ∀ i j, j < p.n i → a (p.l i j) - a (p.l i (j+1)) ≤ u (p.l i (j+1)))
    (after : ∀ i j, j < p.m i → b (p.r i j) - b (p.r i (j+1)) ≤ v (p.r i j)) :
    (∑ i, a i * (1-∑ j, k i j)) - (∑ j, b j * (1-∑ i, k i j))
       ≤ C*δ*((∑ i, u i) + ∑ j, v j) := by
  let U := fun i => ∑ j ∈ range (p.n i), u (p.l i (j+1))
  let V := fun i => ∑ j ∈ range (p.m i), v (p.r i j)
  have step (i : L) : a i - b (p.ends i) ≤ U i + V i := by
    have l := HallRepair.path_charge (p.n i) (fun j => a (p.l i j))
      (fun j => u (p.l i (j+1))) (before i)
    have r := HallRepair.path_charge (p.m i) (fun j => b (p.r i j))
      (fun j => v (p.r i j)) (after i)
    simp only [p.start] at l
    simp only [p.finish] at r
    unfold U V
    linarith only [l,r,bridge i]
  have capped : ∑ i, (U i + V i) ≤ C * ((∑ i, u i) + ∑ j, v j) := by
    rw [sum_add_distrib,mul_add]
    exact add_le_add (bounded _ _ _ _ hu p.leftCap) (bounded _ _ _ _ hv p.rightCap)
  rw [← p.ends.sum_comp (fun j => b j * (1-∑ i, k i j)), ← sum_sub_distrib]
  calc
    _ ≤ ∑ i, (U i + V i)*δ := by
        apply sum_le_sum
        intro i _
        rw [← p.same, ← sub_mul]
        have non : 0 ≤ U i + V i :=
          add_nonneg (sum_nonneg (fun _ _ => hu _)) (sum_nonneg (fun _ _ => hv _))
        exact mul_le_mul (step i) (by linarith only [row i]) (sub_nonneg.mpr (sub i)) non
    _ ≤ _ := by
        rw [← sum_mul,mul_right_comm C δ]
        exact mul_le_mul_of_nonneg_right capped d0

theorem cardinal {T : Type*} [Fintype T] (a : Finset T) :
    (∑ i, bit (i ∈ a)) = (a.card : ℚ) := by
  classical
  letI : DecidablePred (fun i => i ∈ a) := fun i => Classical.propDecidable _
  have same : univ.filter (fun i => i ∈ a) = a := by ext; simp
  have eq := Finset.sum_boole (R:=ℚ) (fun i => i ∈ a) univ
  rw [same] at eq
  exact eq

theorem cut (p : Routes k ok C)
    (pos : ∀ i j, 0 ≤ k i j) (edge : ∀ i j, 0 < k i j → ok i j)
    (row : ∀ i, 1-δ ≤ ∑ y, k i y) (sub : ∀ i, ∑ y, k i y ≤ 1)
    (d0 : 0 ≤ δ) (cap : 2*C*δ ≤ 1-δ)
    (A : Finset L) (B : Finset R) (covers : ∀ i j, i ∈ A → ok i j → j ∈ B) :
    A.card ≤ B.card := by
  let a := fun i => bit (i ∈ A)
  let b := fun j => bit (j ∈ B)
  let u := fun i => bit (i ∉ A ∧ ∀ j, 0 < k i j → j ∈ B)
  let v := fun j => bit (j ∈ B ∧ ∀ i, 0 < k i j → i ∉ A)
  have hu : ∀ i, 0 ≤ u i := fun i => bit_nn _
  have hv : ∀ j, 0 ≤ v j := fun j => bit_nn _
  have col (j) : 1-δ ≤ ∑ i, k i j := by
    obtain ⟨i,rfl⟩ := p.ends.surjective j
    rw [← p.same]
    exact row i
  have left (i j) (h : 0 < k i j) : a i + u i ≤ b j := by
    by_cases yes : i ∈ A
    · simp [a,u,b,bit,yes,covers i j yes (edge i j h)]
    · have z : a i = 0 := by simp [a,bit,yes]
      rw [z,zero_add]
      exact order fun w => w.2 j h
  have right (i j) (h : 0 < k i j) : a i + v j ≤ b j := by
    by_cases yes : i ∈ A
    · have no : ¬ (j ∈ B ∧ ∀ x, 0 < k x j → x ∉ A) := fun w => w.2 i h yes
      have z : v j = 0 := if_neg no
      rw [z,add_zero]
      exact order (fun hi => covers i j hi (edge i j h))
    · have z : a i = 0 := by simp [a,bit,yes]
      rw [z,zero_add]
      exact order fun w => w.1
  have before (i j) (hj : j < p.n i) :
      a (p.l i j) - a (p.l i (j+1)) ≤ u (p.l i (j+1)) := by
    by_cases yes : p.l i j ∈ A
    · by_cases yes' : p.l i (j+1) ∈ A
      · have e : a (p.l i j) = a (p.l i (j+1)) := by simp [a,bit,yes,yes']
        rw [e,sub_self]
        exact hu _
      · have good : ∀ y, 0 < k (p.l i (j+1)) y → y ∈ B :=
          fun y h => covers _ y yes (p.before i j hj y h)
        have e : u (p.l i (j+1)) = 1 := if_pos ⟨yes',good⟩
        rw [e]
        simp [a,bit,yes,yes']
    · have z : a (p.l i j)=0 := if_neg yes
      rw [z]
      exact (sub_nonpos.mpr (bit_nn _)).trans (hu _)
  have after (i j) (hj : j < p.m i) :
      b (p.r i j) - b (p.r i (j+1)) ≤ v (p.r i j) := by
    by_cases yes : p.r i j ∈ B
    · by_cases yes' : p.r i (j+1) ∈ B
      · have e : b (p.r i j)=b (p.r i (j+1)) := by simp [b,bit,yes,yes']
        rw [e,sub_self]
        exact hv _
      · have good : ∀ x, 0 < k x (p.r i j) → x ∉ A :=
          fun x h hx => yes' (covers x _ hx (p.after i j hj x h))
        have e : v (p.r i j) = 1 := if_pos ⟨yes,good⟩
        rw [e]
        simp [b,bit,yes,yes']
    · have z : b (p.r i j) = 0 := if_neg yes
      rw [z]
      exact (sub_nonpos.mpr (bit_nn _)).trans (hv _)
  have bridge (i) : a (p.l i (p.n i)) ≤ b (p.r i 0) :=
    order (fun h => covers _ _ h (p.flip i))
  have q := HallRepair.hall_cut k a u b v pos left right hu hv δ C cap row col
    (loss p row sub d0 a u b v hu hv bridge before after)
  unfold a b at q
  rw [cardinal,cardinal] at q
  exact Nat.cast_le.mp q

theorem matching (p : Routes k ok C)
    (pos : ∀ i j, 0 ≤ k i j) (edge : ∀ i j, 0 < k i j → ok i j)
    (row : ∀ i, 1-δ ≤ ∑ y, k i y) (sub : ∀ i, ∑ y, k i y ≤ 1)
    (d0 : 0 ≤ δ) (cap : 2*C*δ ≤ 1-δ) :
    ∃ f : L ≃ R, ∀ i, ok i (f i) := by
  classical
  let N : L → Finset R := fun i => univ.filter (ok i)
  have test (A : Finset L) : A.card ≤ (A.biUnion N).card := by
    refine cut p pos edge row sub d0 cap A _ ?_
    intro i j hi h
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ j,h⟩⟩
  obtain ⟨f,inj,good⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp test
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,Fintype.card_congr p.ends⟩
  exact ⟨Equiv.ofBijective f bij, fun i => (mem_filter.mp (good i)).2⟩

#print axioms matching

variable {A : Type*} [Fintype A]

def distance (x y : A → Bool) := ∑ i, if x i = y i then (0:ℕ) else 1

def Edit (panel : A → Prop) (target : A) (budget : ℕ) (x y : A → Bool) : Prop :=
  x target ≠ y target ∧ (∀ i, panel i → i ≠ target → x i = y i) ∧
  distance x y ≤ budget

def Wait (panel : A → Prop) (x y : A → Bool) : Prop :=
  (∀ i, panel i → x i = y i) ∧ distance x y ≤ 1

theorem triangle (x y z : A → Bool) :
    distance x z ≤ distance x y + distance y z := by
  unfold distance
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : x i = y i
  · simp [h]
  · by_cases t : x i = z i <;> simp [t,h]

theorem dist_symm (x y : A → Bool) : distance x y = distance y x := by
  unfold distance
  simp only [@eq_comm Bool (x _) (y _)]

variable {P : A → Prop} {t : A} {b : ℕ} {x y z : A → Bool}

theorem flip_edit (e : Edit P t b x y) : Edit P t b y x :=
  ⟨Ne.symm e.1, fun i a c => (e.2.1 i a c).symm, by rw [dist_symm]; exact e.2.2⟩

theorem prepend (ht : P t) (s : Wait P x y) (e : Edit P t b y z) :
    Edit P t (b+1) x z := by
  refine ⟨fun h => e.1 ((s.1 t ht).symm.trans h),
    fun i a c => (s.1 i a).trans (e.2.1 i a c), ?_⟩
  have := triangle x y z
  have := e.2.2
  have := s.2
  omega

theorem append (ht : P t) (e : Edit P t b x y) (s : Wait P y z) :
    Edit P t (b+1) x z := by
  refine ⟨fun h => e.1 (h.trans (s.1 t ht).symm),
    fun i a c => (e.2.1 i a c).trans (s.1 i a), ?_⟩
  have := triangle x y z
  have := e.2.2
  have := s.2
  omega

/-- Concrete local hypotheses at a single fixed panel. Neither a cut estimate
    nor a Hall hypothesis is a field. A repeated phase counts on every visit. -/
structure Walks (X : L → A → Bool) (Y : R → A → Bool) (panel : A → Prop)
    (target : A) (w : L → R → ℚ) (bound : ℚ) where
  ends : L ≃ R
  n : L → ℕ
  m : L → ℕ
  l : L → ℕ → L
  r : L → ℕ → R
  start : ∀ i, l i 0 = i
  finish : ∀ i, r i (m i) = ends i
  first : ∀ i j, j<n i → Wait panel (X (l i j)) (X (l i (j+1)))
  second : ∀ i j, j<m i → Wait panel (Y (r i j)) (Y (r i (j+1)))
  flip : ∀ i, Edit panel target 1 (X (l i (n i))) (Y (r i 0))
  leftCap : ∀ x, visits n (fun i j => l i (j+1)) x ≤ bound
  rightCap : ∀ y, visits m r y ≤ bound
  same : ∀ i, (∑ y, w i y) = ∑ x, w x (ends i)

/-- The map is on the uniform labels. This theorem does not presume that
    distinct labels already determine distinct observed tables. -/
theorem exact_edit {X : L → A → Bool} {Y : R → A → Bool} (ht : P t)
    (p : Walks X Y P t k C)
    (pos : ∀ i j, 0 ≤ k i j)
    (base : ∀ i j, 0 < k i j → Edit P t b (X i) (Y j))
    (row : ∀ i, 1-δ ≤ ∑ y, k i y) (sub : ∀ i, ∑ y, k i y ≤ 1)
    (d0 : 0 ≤ δ) (cap : 2*C*δ ≤ 1-δ) :
    ∃ f : Equiv.Perm (L ⊕ R), Function.Involutive f ∧
      ∀ i, Edit P t (b+1) (Sum.elim X Y i) (Sum.elim X Y (f i)) := by
  let ok := fun i j => Edit P t (b+1) (X i) (Y j)
  have grow (i j) (h : 0 < k i j) : ok i j := by
    obtain ⟨a,c,d⟩ := base i j h
    exact ⟨a,c,by omega⟩
  let routes : Routes k ok C := {
    ends := p.ends, n := p.n, m := p.m, l := p.l, r := p.r,
    start := p.start, finish := p.finish,
    flip := fun i => by
      obtain ⟨a,c,d⟩ := p.flip i
      exact ⟨a,c,by omega⟩
    before := fun i j q y h => prepend ht (p.first i j q) (base _ y h)
    after := fun i j q x h => append ht (base x _ h) (p.second i j q)
    leftCap := p.leftCap, rightCap := p.rightCap, same := p.same }
  obtain ⟨e,well⟩ := matching routes pos grow row sub d0 cap
  let f : L ⊕ R → L ⊕ R := Sum.elim (fun i => Sum.inr (e i)) (fun j => Sum.inl (e.symm j))
  have inv : Function.Involutive f := by
    rintro (i|j) <;> simp [f]
  refine ⟨⟨f,f,inv,inv⟩,inv,?_⟩
  rintro (i|j)
  · exact well i
  · change Edit P t (b+1) (Y j) (X (e.symm j))
    have h := well (e.symm j)
    unfold ok at h
    rw [e.apply_symm_apply] at h
    exact flip_edit h

#print axioms exact_edit
end
end SparseAudit.ExactRepair

