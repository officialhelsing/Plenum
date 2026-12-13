import Amplify

/- Use a matching between two copies of the same label space. The target
   bit orients it into a genuine involution without a side label. -/
namespace SparseAudit.Repeat
open Finset ExactRepair Visible
open scoped Classical
noncomputable section

variable {A X H : Type} [Fintype A] [Fintype X] [Fintype H]
  {P : Finset A} {i : A} {r : ℕ} {d C : ℚ}
  {v : X → Bits A} {z : H → Bits A}

omit [Fintype X] in
theorem orient {b : ℕ} (f : Equiv.Perm X)
    (good : ∀ x, Edit (· ∈ P) i b (v x) (v (f x))) : HasEdit v P i b := by
  have back (x : X) : Edit (· ∈ P) i b (v x) (v (f.symm x)) := by
    have h := flip_edit (good (f.symm x))
    rw [f.apply_symm_apply] at h
    exact h
  let g := fun x => if v x i = false then f x else f.symm x
  refine ⟨g,?_,?_⟩
  · intro x
    by_cases e : v x i = false
    · have h : v (f x) i ≠ false := by rw [← e]; exact Ne.symm (good x).1
      simp [g,e,h]
    · have h : v (f.symm x) i = false := by
        have a := (back x).1
        cases ha : v x i
        · exact (e ha).elim
        · rw [ha] at a
          cases hb : v (f.symm x) i
          · rfl
          · exact (a hb.symm).elim
      simp [g,e,h]
  · intro x
    unfold g
    split
    · exact good x
    · exact back x

theorem complete {k : X → X → ℚ} (ht : i ∈ P)
    (p : Walks v v (· ∈ P) i k C)
    (pos : ∀ x y, 0 ≤ k x y)
    (base : ∀ x y, 0 < k x y → Edit (· ∈ P) i r (v x) (v y))
    (row : ∀ x, 1-d ≤ ∑ y, k x y) (sub : ∀ x, ∑ y, k x y ≤ 1)
    (d0 : 0 ≤ d) (cap : 2*C*d ≤ 1-d) : HasEdit v P i (r+1) := by
  let ok := fun x y => Edit (· ∈ P) i (r+1) (v x) (v y)
  have grow (x y) (h : 0 < k x y) : ok x y := by
    obtain ⟨a,c,b⟩ := base x y h
    exact ⟨a,c,by omega⟩
  let routes : Routes k ok C := {
    ends := p.ends, n := p.n, m := p.m, l := p.l, r := p.r,
    start := p.start, finish := p.finish,
    flip := fun x => by
      obtain ⟨a,c,b⟩ := p.flip x
      exact ⟨a,c,by omega⟩
    before := fun x j q y h => prepend ht (p.first x j q) (base _ y h)
    after := fun y j q x h => append ht (base x _ h) (p.second y j q)
    leftCap := p.leftCap, rightCap := p.rightCap, same := p.same }
  obtain ⟨f,well⟩ := matching routes pos grow row sub d0 cap
  exact orient f well

theorem visits_prod (n : H → ℕ) (w : H → ℕ → H) (a : X × H) :
    visits (fun b : X × H => n b.2) (fun b j => (b.1, w b.2 j)) a =
      visits n w a.2 := by
  rcases a with ⟨x,h⟩
  unfold visits
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single x]
  · simp [bit]
  · intro y _ hy
    simp [bit,hy]
  · simp

/-- On phases alone there is no base kernel. The final equal-mass
    condition of Walks is automatic for the zero matrix. -/
abbrev Tour (z : H → Bits A) (P : Finset A) (i : A) (C : ℚ) :=
  Walks z z (· ∈ P) i (fun _ _ => 0) C

variable (T : Thin v P i r d) (p : Tour z P i C)

def block (a b : X × H) : ℚ := if a.2=b.2 then T.k a.1 b.1 else 0

theorem total (a : X × H) :
    (∑ b, block T a b) = ∑ y, T.k a.1 y := by
  rw [Fintype.sum_prod_type]
  simp [block]

theorem reverse_total (a : X × H) :
    (∑ b, block T b a) = ∑ y, T.k a.1 y := by
  rw [Fintype.sum_prod_type]
  simp [block]
  exact sum_congr rfl fun y _ => T.symm y _

theorem shift_wait (u : Bits A) {x y : Bits A} (h : Wait (· ∈ P) x y) :
    Wait (· ∈ P) (plus u x) (plus u y) := by
  rw [swap u x,swap u y]
  refine ⟨fun j hj => by simp only [plus,h.1 j hj],?_⟩
  rw [shift]
  exact h.2

def withPhases : Walks (join v z) (join v z) (· ∈ P) i
    (block (H:=H) T) C where
  ends := Equiv.prodCongr (Equiv.refl X) p.ends
  n a := p.n a.2
  m a := p.m a.2
  l a j := (a.1,p.l a.2 j)
  r a j := (a.1,p.r a.2 j)
  start a := by simp [p.start]
  finish a := by simp [p.finish,Prod.map]
  first a j h := shift_wait _ (p.first a.2 j h)
  second a j h := shift_wait _ (p.second a.2 j h)
  flip a := by
    change Edit (· ∈ P) i 1 (plus (v a.1) _) (plus (v a.1) _)
    rw [swap (v a.1),swap (v a.1)]
    exact translated _ (p.flip a.2)
  leftCap a := by
    rw [visits_prod (X:=X) p.n (fun h j => p.l h (j+1)) a]
    exact p.leftCap _
  rightCap a := by
    rw [visits_prod (X:=X) p.m p.r a]
    exact p.rightCap _
  same a := by rw [total,reverse_total]; rfl

theorem repair (ht : i ∈ P) (d0 : 0 ≤ d) (cap : 2*C*d ≤ 1-d)
    (T : Thin v P i r d) (p : Tour z P i C) : HasEdit (join v z) P i (r+1) := by
  refine complete ht (withPhases T p) ?_ ?_ ?_ ?_ d0 cap
  · intro a b
    unfold block
    split
    · exact T.nn _ _
    · exact le_rfl
  · intro a b h
    unfold block at h
    split at h
    next he =>
      unfold join
      rw [he]
      exact translated _ (T.legal _ _ h)
    next => exact (lt_irrefl _ h).elim
  · intro a
    rw [total]
    exact T.lo _
  · intro a
    rw [total]
    exact T.hi _

#print axioms orient
#print axioms visits_prod
#print axioms repair
end
end SparseAudit.Repeat

