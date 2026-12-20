import Singleton
import Pencil
namespace Exchange.Fork
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single
noncomputable section
variable {k h i r j t N : ℕ}
set_option maxHeartbeats 900000

open Boundary.TwoEnds
def Shared (u v : Dict k) := ∀ n < 4*k, A u n = A v n
def Identical (u v : Dict k) := ∀ n, A u n = A v n

variable (u v w : Dict k)

private theorem scaled (hk : 1 ≤ k) (uv : Shared u v) (uw : Shared u w) (i : ℕ) :
    defect u v * coeff i (Contrast.S u - Contrast.S w) =
    defect u w * coeff i (Contrast.S u - Contrast.S v) := by
  have vw : Shared v w := fun j hj => (uv j hj).symm.trans (uw j hj)
  have z := (line u v w hk uv uw i).2
  have d₁ := last_value u v hk uv
  have d₂ := last_value u w hk uw
  have d₃ := last_value v w hk vw
  rw [map_sub,map_sub]
  linear_combination -z + coeff i (Contrast.S u) * (-d₁+d₂-d₃)

private theorem transport (hk : 1 ≤ k) (uv : Shared u v) (uw : Shared u w)
    (different : ¬Identical u v) (split : ¬Identical u w)
    (low : Low t (Contrast.S u-Contrast.S v)) (nz : coeff t (Contrast.S u-Contrast.S v) ≠ 0) :
    Low t (Contrast.S u-Contrast.S w) ∧ coeff t (Contrast.S u-Contrast.S w) ≠ 0 := by
  have a₁ := mt (all_iff u v hk uv).mpr different
  have a₂ := mt (all_iff u w hk uw).mpr split
  constructor
  · intro j hj
    have e := scaled u v w hk uv uw j
    rw [low j hj,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left a₁
  · intro z
    have e := scaled u v w hk uv uw t
    rw [z,mul_zero] at e
    exact nz ((mul_eq_zero.mp e.symm).resolve_left a₂)

private theorem pinned (hk : 1≤k) (uv : Shared u v) (different : ¬Identical u v)
    (low : Low t (Contrast.S u-Contrast.S v)) (nz : coeff t (Contrast.S u-Contrast.S v) ≠ 0) :
    coeff t (Contrast.S u-Contrast.S v)=2 ∨ coeff t (Contrast.S u-Contrast.S v)= -2 := by
  obtain ⟨_,r,_,_,_,_,_,_,lo,z,_⟩ := half_step u v hk uv different
  rcases lt_trichotomy t r with lt|eq|gt
  · exact False.elim (nz (lo t lt))
  · exact eq.symm ▸ z
  · have := low r gt;omega

theorem dichotomy (hk : 1≤k) (uv : Shared u v) (uw : Shared u w)
    (different : ¬Identical u v) : Identical u w ∨ Identical v w := by
  by_cases a₁ : Identical u w
  · exact Or.inl a₁
  right
  by_contra a₂
  have vw : Shared v w := fun j hj => (uv j hj).symm.trans (uw j hj)
  have vu : Shared v u := fun j hj => (uv j hj).symm
  have rev : ¬Identical v u := fun e => different (fun n => (e n).symm)
  obtain ⟨_,t,_,_,_,_,_,_,lo,z,_⟩ := half_step u v hk uv different
  have nz : coeff t (Contrast.S u-Contrast.S v) ≠ 0 := by omega
  have rlo : Low t (Contrast.S v-Contrast.S u) := by
    intro i hi
    have x := lo i hi
    rw [map_sub] at x ⊢
    omega
  have rnz : coeff t (Contrast.S v-Contrast.S u) ≠ 0 := by
    rw [map_sub] at nz ⊢
    omega
  obtain ⟨p,q⟩ := transport u v w hk uv uw different a₁ lo nz
  obtain ⟨r,s⟩ := transport v u w hk vu vw rev a₂ rlo rnz
  have x := pinned u w hk uw a₁ p q
  have y := pinned v w hk vw a₂ r s
  simp only [map_sub] at x y z
  omega

theorem equal_signed (hk : 1≤k) (uv : Shared u v) (different : ¬Identical u v)
    (same : Identical u w) : Contrast.S u = Contrast.S w := by
  by_contra ne
  exact different (collision u w v hk same (Or.inr ne) uv)

theorem split_bit (hk : 1≤k) (uv : Shared u v) (different : ¬Identical u v) :
    ∃ j, 0<j ∧ j<k ∧ ¬Same u v j ∧
      ∀ w, Shared u w →
        ((Identical u w ∧ Same u w j) ∨ (Identical v w ∧ ¬Same u w j)) := by
  obtain ⟨h,t,ph,_,small,_,_,_,_,_,_,last⟩ := half_step u v hk uv different
  refine ⟨h+t,by omega,small,last,?_⟩
  intro w uw
  rcases dichotomy u v w hk uv uw different with e|e
  · left
    refine ⟨e,?_⟩
    unfold Same
    rw [singleParity,singleParity,equal_signed u v w hk uv different e]
  · right
    refine ⟨e,?_⟩
    have vu : Shared v u := fun j hj => (uv j hj).symm
    have ne : ¬Identical v u := fun g => different (fun n => (g n).symm)
    unfold Same at last ⊢
    rw [singleParity,singleParity,← equal_signed v u w hk vu ne e,
        ← singleParity,← singleParity]
    exact last

/-- One common shift for the whole prefix class. There is no assertion
    that a prefix with two distinct continuations exists. -/
theorem one_bit (hk : 1≤k) :
    ∃ j, 0<j ∧ j≤k ∧ ∀ v w : Dict k, Shared u v → Shared u w →
      (Identical v w ↔ Same v w j) := by
  by_cases tied : ∀ v, Shared u v → Identical u v
  · refine ⟨k,hk,le_rfl,?_⟩
    intro v w uv uw
    constructor
    · intro _
      have x := even_last v
      have y := even_last w
      unfold Same;omega
    · exact fun _ n => (tied v uv n).symm.trans (tied w uw n)
  push Not at tied
  obtain ⟨v,uv,ne⟩ := tied
  obtain ⟨j,p,l,_,test⟩ := split_bit u v hk uv ne
  refine ⟨j,p,l.le,?_⟩
  intro x y ux uy
  constructor
  · intro same
    have eq : Contrast.S x = Contrast.S y := by
      by_contra bad
      have xu : Shared x u := fun i hi => (ux i hi).symm
      have xv : Shared x v := fun i hi => (xu i hi).trans (uv i hi)
      exact ne (fun n => (collision x y u hk same (Or.inr bad) xu n).symm.trans
        (collision x y v hk same (Or.inr bad) xv n))
    unfold Same
    rw [singleParity,singleParity,eq]
  · intro s
    rcases test x ux with ⟨a₁,b₁⟩|⟨a₁,b₁⟩ <;>
      rcases test y uy with ⟨a₂,b₂⟩|⟨a₂,b₂⟩
    · exact fun n => (a₁ n).symm.trans (a₂ n)
    · exact False.elim (b₂ (b₁.trans s))
    · exact False.elim (b₁ (b₂.trans s.symm))
    · exact fun n => (a₁ n).symm.trans (a₂ n)

#print axioms dichotomy
#print axioms split_bit
#print axioms one_bit
end
end Exchange.Fork

