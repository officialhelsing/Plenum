import Debt
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l p L J : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1900000
open scoped Classical
open Exchange.Traces Avoidance.ReturnGap.Fringe

theorem loss_read (hx : Member u x) (_hy : Member u y) (kn : k<n) :
    0≤coeff n (loss u x y) ∧ (0<coeff n (loss u x y) ↔ ∃ i w, Cut u x y n w i) := by
  have hp : Member u u.p := .inl rfl
  have hq : Member u u.q := .inr rfl
  have eq : coeff n (corr x y)=0 := by rw [corr_digit,hx.len,if_neg (by omega)]
  have ez : coeff n (if x=y then (1:Series) else 0)=0 := by
    split <;> simp [coeff_one,show n≠0 by omega]
  let count := fun (s : ℕ × ℕ) =>
    (if Cut u x y n u.p s.1 then (1:ℤ) else 0) +
    (if Cut u x y n u.q s.1 then (1:ℤ) else 0)
  have term (s : ℕ × ℕ) (mem : s ∈ Finset.antidiagonal n) :
      coeff s.1 (directSeries u x u.p) * coeff s.2 (corr u.p y) +
        coeff s.1 (directSeries u x u.q) * coeff s.2 (corr u.q y) = count s := by
    have e := Finset.mem_antidiagonal.mp mem
    rw [step hp e,step hq e]
  rw [loss,map_sub,map_sub,eq,ez,sub_zero,sub_zero,map_add,coeff_mul,coeff_mul,
    ←Finset.sum_add_distrib,Finset.sum_congr rfl term]
  have nn (s) (_ : s ∈ Finset.antidiagonal n) : 0≤count s := by
    unfold count;split_ifs <;> omega
  refine ⟨Finset.sum_nonneg nn,?_,?_⟩
  · intro pos
    by_contra none
    apply (ne_of_gt pos)
    apply Finset.sum_eq_zero
    intro s _
    exact (by simp [show ¬Cut u x y n u.p s.1 from fun e => none ⟨_,_,e⟩,
                      show ¬Cut u x y n u.q s.1 from fun e => none ⟨_,_,e⟩])
  rintro ⟨i,w,c⟩
  apply Finset.sum_pos' nn
  have fit := c.2.1
  refine ⟨(i,n-i),Finset.mem_antidiagonal.mpr (by simp;omega),?_⟩
  rcases c.1 with rfl|rfl <;> simp only [count,if_pos c] <;> split <;> omega

theorem debt_read (u : Dict k) (kn : k<n) :
    0<coeff n (debt u) ↔ ∃ x y i w, Member u x ∧ Member u y ∧ Cut u x y n w i := by
  have hp : Member u u.p := .inl rfl
  have hq : Member u u.q := .inr rfl
  obtain ⟨a₁,a₂⟩ := loss_read hp hp kn
  obtain ⟨b₁,b₂⟩ := loss_read hp hq kn
  obtain ⟨c₁,c₂⟩ := loss_read hq hp kn
  obtain ⟨d₁,d₂⟩ := loss_read hq hq kn
  simp only [debt,map_add]
  constructor
  · intro pos
    have e : 0<coeff n (loss u u.p u.p) ∨ 0<coeff n (loss u u.p u.q) ∨
      0<coeff n (loss u u.q u.p) ∨ 0<coeff n (loss u u.q u.q) := by omega
    rw [a₂,b₂,c₂,d₂] at e
    rcases e with ⟨i,w,z⟩|⟨i,w,z⟩|⟨i,w,z⟩|⟨i,w,z⟩
    · exact ⟨_,_,_,_,hp,hp,z⟩
    · exact ⟨_,_,_,_,hp,hq,z⟩
    · exact ⟨_,_,_,_,hq,hp,z⟩
    exact ⟨_,_,_,_,hq,hq,z⟩
  rintro ⟨x,y,i,w,hx,hy,z⟩
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · have := a₂.mpr ⟨_,_,z⟩;omega
  · have := b₂.mpr ⟨_,_,z⟩;omega
  · have := c₂.mpr ⟨_,_,z⟩;omega
  have := d₂.mpr ⟨_,_,z⟩;omega

theorem total_end (u : Dict k) (kn : k<n) : coeff n (total u)=0 := by
  have e (x y : Word) (hx : Member u x) : ¬Direct u x y n := by
    intro d
    have b := d.2.1
    rw [Edge,corr_digit,hx.len,if_neg (by omega)] at b
    contradiction
  have hp : Member u u.p := .inl rfl
  have hq : Member u u.q := .inr rfl
  simp [total,directSeries,e _ _ hp,e _ _ hq]

#print axioms debt_read

end
end Exchange.Reentry

