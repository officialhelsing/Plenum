import RunTotals
namespace Avoidance.Single
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast PowerSeries
noncomputable section
variable {h s : ℕ}

theorem run_ne {r t : ℕ} (x y : Word) (ne : r ≠ t) : run r x ≠ run t y := by
  intro eq
  have e : run r x <+: run t y := by rw [eq]
  exact ne ((run_prefix _ _ _ _).mp e).1

def shortLeft (h s : ℕ) (pos : 2 ≤ h) : Dict (2*h+s) :=
  ⟨lone h s,spaced h s,by simp [lone,run],by simp [spaced,run]; omega,
    run_ne _ _ (by omega)⟩

def shortRight (h s : ℕ) (pos : 2 ≤ h) : Dict (2*h+s) :=
  ⟨middle h s,finalTwo h s,by simp [middle,run]; omega,by simp [finalTwo,run]; omega,
    run_ne _ _ (by omega)⟩

theorem runs_cancel (pos : 2 ≤ h) (p : 1 ≤ s) (q : s < h) :
    let u := shortLeft h s pos
    let v := shortRight h s pos
    (∀ i, A u i = A v i) ∧ Pop u - Pop v = Z^(2*h) ∧
    Pop u = 2 + Z^h + 2*Z^(2*h) := by
  obtain ⟨aa,bb,cc,dd⟩ := pair_left p q
  obtain ⟨ee,ff,gg,hh⟩ := pair_right p q
  dsimp only
  refine ⟨equal_if _ _ ?_,?_,?_⟩
  · simp only [Contrast.R,Det,determinant,Contrast.S,signedSum,shortLeft,shortRight,
      aa,bb,cc,dd,ee,ff,gg,hh]
    ring
  · simp only [Pop,a,b,c,d,shortLeft,shortRight,aa,bb,cc,dd,ee,ff,gg,hh]
    rw [mul_comm 2 h,pow_mul]
    ring
  · simp only [Pop,a,b,c,d,shortLeft,aa,bb,cc,dd]
    rw [mul_comm 2 h,pow_mul]
    ring

theorem run_first (pos : 2 ≤ h) (p : 1 ≤ s) (q : s < h) :
    First (shortLeft h s pos) h := by
  have pop := (runs_cancel pos p q).2.2
  have e : ∀ i ≤ h, coeff i (Pop (shortLeft h s pos)) =
      (if i = 0 then 2 else 0) + (if i = h then 1 else 0) := by
    intro i hi
    rw [pop]
    simp only [show (2:Series) = 1+1 by norm_num,add_mul,one_mul,
      map_add,coeff_one,coeff_X_pow]
    split_ifs <;> omega
  constructor
  · intro i hi
    rw [e i hi.le]
    split_ifs <;> omega
  · rw [e h le_rfl]
    split_ifs <;> omega

theorem full_band (m h : ℕ) (lo : 2*h+2 ≤ m) (hi : m ≤ 4*h) :
    ∃ u v : Dict (m-1), First u h ∧ First v h ∧
      Pop u - Pop v = Z^(2*h) ∧ coeff (2*h) (Pop u) = coeff (2*h) (Pop v) + 1 ∧
      (∀ i, A u i = A v i) := by
  by_cases l : 3*h < m
  · exact failure_in_band m h l hi
  have pos : 2 ≤ h := by omega
  obtain ⟨s,w,p,q⟩ : ∃ s, m-1 = 2*h+s ∧ 1 ≤ s ∧ s < h :=
    ⟨m-1-2*h,by omega,by omega,by omega⟩
  rw [w]
  obtain ⟨agree,diff,_⟩ := runs_cancel pos p q
  have f := run_first pos p q
  have low := (read_cross (shortLeft h s pos) (shortRight h s pos) (h+1)).mp
    (fun i _ => agree i)
  refine ⟨_,_,f,shared _ _ f low,diff,?_,agree⟩
  have e := congrArg (coeff (2*h)) diff
  rw [map_sub,coeff_X_pow,if_pos rfl] at e
  omega

#print axioms full_band
end
end Avoidance.Single
