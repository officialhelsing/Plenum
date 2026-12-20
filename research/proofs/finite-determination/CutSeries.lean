import FirstCut
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1800000
open scoped Classical

def directSeries (u : Dict k) (x y : Word) : Series :=
  PowerSeries.mk fun i => if Direct u x y i then 1 else 0

def total (u : Dict k) : Series :=
  directSeries u u.p u.p + directSeries u u.p u.q +
  directSeries u u.q u.p + directSeries u u.q u.q

theorem step (hw : Member u w) (eq : i+j=n) :
    coeff i (directSeries u x w) * coeff j (corr w y) =
      if Cut u x y n w i then (1:ℤ) else 0 := by
  have e : n-i=j := by omega
  rw [directSeries,coeff_mk]
  by_cases ok : Direct u x w i
  · rw [if_pos ok,one_mul]
    rcases bit w y j with b|b <;> simp [Cut,hw,show i≤n by omega,ok,e,Edge,b]
  rw [if_neg ok,zero_mul,if_neg (fun a => ok a.2.2.1)]

theorem recurrence (hx : Member u x) (hy : Member u y) :
    Low (k+1) (corr x y - (if x=y then 1 else 0) -
      (directSeries u x u.p * corr u.p y + directSeries u x u.q * corr u.q y)) := by
  intro n nk
  have hp : Member u u.p := .inl rfl
  have hq : Member u u.q := .inr rfl
  have term (s : ℕ × ℕ) (mem : s ∈ Finset.antidiagonal n) :
      (coeff s.1 (directSeries u x u.p) * coeff s.2 (corr u.p y) +
        coeff s.1 (directSeries u x u.q) * coeff s.2 (corr u.q y)) =
      if ∃ w, Cut u x y n w s.1 then (1:ℤ) else 0 := by
    have eq := Finset.mem_antidiagonal.mp mem
    rw [step hp eq,step hq eq]
    by_cases a : ∃ w, Cut u x y n w s.1
    · rw [if_pos a]
      obtain ⟨w,v⟩ := a
      rcases v.1 with rfl|rfl
      · rw [if_pos v,if_neg (fun q => u.ne (v.unique hx hy (by omega) q).2),add_zero]
      · rw [if_pos v,if_neg (fun p => u.ne (p.unique hx hy (by omega) v).2),zero_add]
    rw [if_neg a,if_neg (fun p => a ⟨_,p⟩),if_neg (fun q => a ⟨_,q⟩),zero_add]
  rw [map_sub,map_sub,map_add,coeff_mul,coeff_mul,←Finset.sum_add_distrib,
    Finset.sum_congr rfl term]
  by_cases someCut : ∃ i w, Cut u x y n w i
  · obtain ⟨i,w,c⟩ := someCut
    have pn := c.2.2.1.1
    have le := c.2.1
    have main := join hx hy c.1 c.2.2.1.2.1 c.2.2.2 le (by omega)
    have unit0 : coeff n (if x=y then (1:Series) else 0) = 0 := by
      split <;> simp [coeff_one,show n≠0 by omega]
    unfold Edge at main
    rw [Finset.sum_eq_single (i,n-i)]
    · rw [main,unit0,if_pos (show ∃ w, Cut u x y n w i from ⟨_,c⟩)]
      decide
    · intro s mem ne
      apply if_neg
      rintro ⟨v,p⟩
      have eq := (p.unique hx hy (by omega) c).1
      have m := Finset.mem_antidiagonal.mp mem
      exact ne (Prod.ext eq (by simp;omega))
    · intro no
      exact (no (Finset.mem_antidiagonal.mpr (by simp;omega))).elim
  rw [Finset.sum_eq_zero (fun s _ => if_neg (fun q => someCut ⟨s.1,q⟩)),sub_zero]
  by_cases eq : n=0
  · subst n
    split
    · rename_i same
      rw [coeff_one,if_pos rfl]
      exact sub_eq_zero.mpr ((zero hx hy).mpr same)
    · rename_i ne
      have z := mt (zero hx hy).mp ne
      unfold Edge at z
      rw [map_zero,(bit x y 0).resolve_right z,sub_zero]
  have fail : coeff n (corr x y) ≠ 1 := fun e =>
    someCut (factorization hx hy (by omega) (by omega) e)
  rw [(bit x y n).resolve_right fail]
  split <;> simp [coeff_one,eq]

#print axioms recurrence
end
end Exchange.Reentry
