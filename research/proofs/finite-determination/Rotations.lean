import Boundary
namespace Avoidance.ReturnGap
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork
noncomputable section
variable {k t h i r L : ℕ} (u v : Dict k)
set_option maxHeartbeats 1800000

theorem reflected {x y : Word} (hx : x.length=k+1) (hy : y.length=k+1)
    (xt : coeff t (corr x x)=1) (yt : coeff t (corr y y)=1)
    (xy : coeff i (corr x y)=1) (lt : i<t) (room : t+i ≤ k+1) (tk : t≤k) :
    coeff (t-i) (corr y x)=1 :=
  (literal_hit hy hx (by omega)).mpr (backward ((literal_hit hx hx tk).mp xt)
    ((literal_hit hy hy tk).mp yt) ((literal_hit hx hy (by omega)).mp xy) lt (by omega))

theorem reverseEdge {x y : Word} (hx : x.length=k+1) (hy : y.length=k+1)
    (xt : coeff t (corr x x)=1) (yt : coeff t (corr y y)=1)
    (bal : total x t=total y t) (xy : coeff i (corr x y)=1)
    (lt : i<t) (room : t+i≤k+2) (tk : t≤k) : coeff (t-i) (corr y x)=1 := by
  have x₁ := (literal_hit hx hx tk).mp xt
  have y₁ := (literal_hit hy hy tk).mp yt
  have a₁ := (literal_hit hx hy (by omega : i≤k)).mp xy
  apply (literal_hit hy hx (by omega : t-i≤k)).mpr
  intro j hj
  by_cases small : j<i
  · by_cases ok : t+j<k+1
    · have e := a₁ (t-i+j) (by omega)
      rw [show i+(t-i+j)=t+j by omega,x₁ j ok] at e
      exact e.symm
    rw [show t-i+j=t-1 by omega,show j=i-1 by omega]
    exact (extraBit hx xt bal a₁ (by omega) (by omega) tk).symm
  have q := a₁ (j-i) (by omega)
  rw [show i+(j-i)=j by omega] at q
  rw [show t-i+j=t+(j-i) by omega,y₁ (j-i) (by omega)]
  exact q.symm

theorem subtractTurn {x y : Word} (hx : x.length=k+1) (hy : y.length=k+1)
    (xt : coeff t (corr x x)=1) (yt : coeff t (corr y y)=1)
    (bal : total x t=total y t) (le : t≤i) (room : t+i≤k+2) (ik : i≤k) :
    coeff i (corr x y)=coeff (i-t) (corr x y) := by
  have x1 := (literal_hit hx hx (by omega : t≤k)).mp xt
  have y1 := (literal_hit hy hy (by omega : t≤k)).mp yt
  have same : coeff i (corr x y)=1 ↔ coeff (i-t) (corr x y)=1 := by
    rw [literal_hit hx hy ik,literal_hit hx hy (by omega : i-t≤k)]
    constructor
    · intro z j hj
      by_cases e : i+j<k+1
      · have a := x1 (i-t+j) (by omega)
        rw [show t+(i-t+j)=i+j by omega,z j e] at a
        exact a.symm
      · by_cases miss : j<t
        · rw [show i-t+j=i-1 by omega,show j=t-1 by omega]
          exact extraBit hx xt bal z (by omega) ik (by omega)
        have a := z (j-t) (by omega)
        rw [show i+(j-t)=i-t+j by omega] at a
        have b := y1 (j-t) (by omega)
        rw [show t+(j-t)=j by omega] at b
        exact a.trans b.symm
    · intro z
      have a := x1.chain z
      rwa [show t+(i-t)=i by omega] at a
  have p := bounds x y i
  have q := bounds x y (i-t)
  omega

theorem repeatLink {x y : Word} (hx : x.length=k+1) (hy : y.length=k+1)
    (a : coeff h (corr x y)=1) (b : coeff r (corr x y)=1) (hr : h<r)
    (le : r+(r-h)≤k) : coeff (r+(r-h)) (corr x y)=1 := by
  rw [literal_hit hx hy (by omega : h≤k)] at a
  rw [literal_hit hx hy (by omega : r≤k)] at b
  apply (literal_hit hx hy le).mpr
  intro j hj
  have u := b (r-h+j) (by omega)
  have v := a (r-h+j) (by omega)
  rw [show h+(r-h+j)=r+j by omega,b j (by omega)] at v
  rw [show r+(r-h)+j=r+(r-h+j) by omega]
  exact u.trans v.symm

theorem path_hit (ip : 0<i) (it : i<t) (tk : t≤k) (room : t+i≤k+2)
    (bal : total u.p t=total u.q t) (p : coeff t (a u)=1) (q : coeff t (d u)=1) :
    paths u i (t-i) = coeff i (Pop u) := by
  have term {x y : Word} (hx : x.length=k+1) (hy : y.length=k+1)
      (xt : coeff t (corr x x)=1) (yt : coeff t (corr y y)=1) (same : total x t=total y t) :
      coeff i (corr x y)*coeff (t-i) (corr y x)=coeff i (corr x y) := by
    rcases bit x y i with f|f
    · rw [f,zero_mul]
    rw [reverseEdge hx hy xt yt same f it room tk,mul_one]
  simp only [paths,Pop,a,b,c,d,map_add,map_sub,coeff_one,if_neg (by omega : i≠0),
    if_neg (by omega : t-i≠0),sub_zero,term u.hp u.hp p p rfl,term u.hq u.hq q q rfl,
    term u.hp u.hq p q bal,term u.hq u.hp q p bal.symm]
  ring

theorem only_two (hp : 0<h) (hr : h<r) (tr : t=h+r) (tk : t≤k)
    (room : t+h≤k+1) (ph : coeff h (Pop u)=1) (p : coeff t (a u)=1)
    (q : coeff t (d u)=1) (count : coeff t (cycles u)=2)
    (bal : total u.p t=total u.q t) (ip : 0<i) (it : i<t) (space : t+i≤k+2) (ih : i≠h) (ir : i≠r) :
    coeff i (Pop u)=0 := by
  have e := path_hit u hp (by omega) tk (by omega) bal p q
  rw [show t-h=r by omega,ph] at e
  have f : paths u r h = 1 := by rw [←e];unfold paths;ring
  rw [count_paths] at count
  let A := Finset.antidiagonal t
  have mh : (h,r) ∈ A := Finset.mem_antidiagonal.mpr (by omega)
  have mr : (r,h) ∈ A.erase (h,r) := by
    rw [Finset.mem_erase]; exact ⟨by simp;omega,Finset.mem_antidiagonal.mpr (by omega)⟩
  have mi : (i,t-i) ∈ (A.erase (h,r)).erase (r,h) := by
    rw [Finset.mem_erase,Finset.mem_erase]
    exact ⟨fun he => ir (congrArg Prod.fst he),fun he => ih (congrArg Prod.fst he),
      Finset.mem_antidiagonal.mpr (by omega)⟩
  let w := fun x : ℕ × ℕ => paths u x.1 x.2
  change ∑ x ∈ A, w x = 2 at count
  rw [← Finset.add_sum_erase _ w mh,← Finset.add_sum_erase _ w mr,
    ← Finset.add_sum_erase _ w mi] at count
  have rest : 0 ≤ ∑ x ∈ ((A.erase (h,r)).erase (r,h)).erase (i,t-i), w x :=
    Finset.sum_nonneg fun x _ => good u _ _
  have z : w (i,t-i) = coeff i (Pop u) := path_hit u ip it tk space bal p q
  have pos : 0 ≤ w (i,t-i) := good u _ _
  rw [show w (h,r) = 1 from e,show w (r,h) = 1 from f] at count
  omega

#print axioms subtractTurn
#print axioms repeatLink
#print axioms only_two
end
end Avoidance.ReturnGap
