import ParityLift
namespace Exchange.Fork
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single
noncomputable section
variable {k h i r j t N : ℕ}
set_option maxHeartbeats 900000

theorem backward {X Y : ℕ → Option Bool} (xt : Hit N X X t) (yt : Hit N Y Y t)
    (e : Hit N X Y h) (lt : h<t) (room : h+t ≤ N) : Hit N Y X (t-h) := by
  intro j hj
  by_cases small : j<h
  · have f := e (t-h+j) (by omega)
    rw [show h+(t-h+j)=t+j by omega,xt j (by omega)] at f
    exact f.symm
  · have f := e (j-h) (by omega)
    rw [show h+(j-h)=j by omega] at f
    rw [show t-h+j=t+(j-h) by omega,yt (j-h) (by omega)]
    exact f.symm

variable (u : Dict k)
def diag (u : Dict k) := a u + d u - 2
def cycles (u : Dict k) := (a u-1)*(a u-1) + (d u-1)*(d u-1) + b u*c u + c u*b u

def paths (u : Dict k) (i j : ℕ) :=
  coeff i (a u-1)*coeff j (a u-1) + coeff i (d u-1)*coeff j (d u-1) +
  coeff i (b u)*coeff j (c u) + coeff i (c u)*coeff j (b u)

theorem count_paths (t : ℕ) :
    coeff t (cycles u) = ∑ x ∈ Finset.antidiagonal t, paths u x.1 x.2 := by
  simp only [cycles,paths,map_add,coeff_mul,Finset.sum_add_distrib]

theorem no_zero (i : ℕ) : paths u 0 i = 0 ∧ paths u i 0 = 0 := by
  obtain ⟨p,q,r,s⟩ := Boundary.OneSided.origin u
  simp [paths,p,q,r,s]

theorem good (i j : ℕ) : 0 ≤ paths u i j := by
  by_cases pi : i=0
  · rw [pi,(no_zero u j).1]
  by_cases pj : j=0
  · rw [pj,(no_zero u i).2]
  have bnd (x y : Word) (l : ℕ) := (bounds x y l).1
  simp only [paths,a,b,c,d,map_sub,coeff_one,if_neg pi,if_neg pj,sub_zero]
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (bnd _ _ _) (bnd _ _ _))
    (mul_nonneg (bnd _ _ _) (bnd _ _ _))) (mul_nonneg (bnd _ _ _) (bnd _ _ _)))
    (mul_nonneg (bnd _ _ _) (bnd _ _ _))

private theorem loopback {x y : Word} (hx : x.length = k+1) (hy : y.length = k+1)
    (p : coeff t (corr x x) = 1) (q : coeff t (corr y y) = 1)
    (lt : h<t) (room : h+t ≤ k) (e : coeff h (corr x y) = 1) :
    coeff (t-h) (corr y x) = 1 :=
  (literal_hit hy hx (by omega)).mpr (backward
    ((literal_hit hx hx (by omega : t≤k)).mp p) ((literal_hit hy hy (by omega)).mp q)
    ((literal_hit hx hy (by omega)).mp e) lt (by omega))

theorem present (f : First u h) (lt : h<t) (room : h+t≤k)
    (p : coeff t (a u) = 1) (q : coeff t (d u) = 1) : 0 < coeff t (cycles u) := by
  rw [count_paths]
  have hit : (h,t-h) ∈ Finset.antidiagonal t := Finset.mem_antidiagonal.mpr (by omega)
  refine Finset.sum_pos' (fun x _ => good u _ _) ⟨(h,t-h),hit,?_⟩
  have pos := first_positive u f
  have one := f.2
  simp only [Pop,a,b,c,d,map_add] at one
  unfold a at p
  unfold d at q
  simp only [paths,a,b,c,d,map_sub,coeff_one,if_neg (by omega : h≠0),
     if_neg (by omega : t-h≠0),sub_zero]
  have A := bounds u.p u.p h
  have B := bounds u.p u.q h
  have C := bounds u.q u.p h
  have D := bounds u.q u.q h
  rcases (show coeff h (corr u.p u.p) = 1 ∨ coeff h (corr u.p u.q) = 1 ∨
      coeff h (corr u.q u.p) = 1 ∨ coeff h (corr u.q u.q) = 1 by omega) with e|e|e|e
  · simp [e,loopback u.hp u.hp p p lt room e,show coeff h (corr u.p u.q)=0 by omega,
      show coeff h (corr u.q u.p)=0 by omega,show coeff h (corr u.q u.q)=0 by omega]
  · simp [e,loopback u.hp u.hq p q lt room e,show coeff h (corr u.p u.p)=0 by omega,
      show coeff h (corr u.q u.p)=0 by omega,show coeff h (corr u.q u.q)=0 by omega]
  · simp [e,loopback u.hq u.hp q p lt room e,show coeff h (corr u.p u.p)=0 by omega,
      show coeff h (corr u.p u.q)=0 by omega,show coeff h (corr u.q u.q)=0 by omega]
  · simp [e,loopback u.hq u.hq q q lt room e,show coeff h (corr u.p u.p)=0 by omega,
      show coeff h (corr u.p u.q)=0 by omega,show coeff h (corr u.q u.p)=0 by omega]

private theorem zero_prod {x y : Word} (hx : x.length = k+1) (hy : y.length = k+1)
    (nt : coeff t (corr x x) = 0) (le : t≤k) (eq : i+j=t) :
    coeff i (corr x y)*coeff j (corr y x) = 0 := by
  rcases bit x y i with lo|hi
  · rw [lo,zero_mul]
  rcases bit y x j with lo|hj
  · rw [lo,mul_zero]
  have e := ((literal_hit hx hy (by omega : i≤k)).mp hi).chain
    ((literal_hit hy hx (by omega : j≤k)).mp hj)
  rw [eq] at e
  have g := (literal_hit hx hx le).mpr e
  omega

theorem absent (le : t≤k) (p : coeff t (a u)=0) (q : coeff t (d u)=0) :
    coeff t (cycles u)=0 := by
  rw [count_paths]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ mem
  have eq : i+j=t := Finset.mem_antidiagonal.mp mem
  by_cases pi : i=0
  · subst i; exact (no_zero u j).1
  by_cases pj : j=0
  · subst j; exact (no_zero u i).2
  unfold a at p
  unfold d at q
  simp only [paths,a,b,c,d,map_sub,coeff_one,if_neg pi,if_neg pj,sub_zero,
    zero_prod u.hp u.hp p le eq,zero_prod u.hq u.hq q le eq,
    zero_prod u.hp u.hq p le eq,zero_prod u.hq u.hp q le eq,add_zero]

theorem expand_cycles : cycles u = diag u*diag u + 2*(diag u+1-Det u) := by
  unfold cycles diag a b c d Det determinant
  ring

#print axioms present
#print axioms absent
end
end Exchange.Fork

