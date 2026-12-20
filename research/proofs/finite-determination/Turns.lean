import PhaseTest
/- Adapted from Rotations.lean. Full turns are now supplied by the orbit argument. -/
namespace Avoidance.ReturnGap.Fringe
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork
noncomputable section
variable {k t h i j r L p : ℕ}
set_option maxHeartbeats 2000000


variable (u v : Dict k)
theorem reverseEdge {x y : Word} (hx : x.length=k+1) (hy : y.length=k+1)
    (xt : coeff t (corr x x)=1) (yt : coeff t (corr y y)=1)
    (ext : Complete k t L x y) (xy : coeff i (corr x y)=1)
    (lt : i<t) (room : i≤L) (tk : t≤k) : coeff (t-i) (corr y x)=1 := by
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
    have w := ext i room xy (t-i+j) (by omega) (by omega)
    rwa [show i+(t-i+j)-t=j by omega,eq_comm] at w
  have q := a₁ (j-i) (by omega)
  rw [show i+(j-i)=j by omega] at q
  rw [show t-i+j=t+(j-i) by omega,y₁ (j-i) (by omega)]
  exact q.symm

theorem subtractTurn {x y : Word} (hx : x.length=k+1) (hy : y.length=k+1)
    (xt : coeff t (corr x x)=1) (yt : coeff t (corr y y)=1)
    (ext : Complete k t L x y) (le : t≤i) (room : i≤L) (ik : i≤k) :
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
        · have w := ext i room ((literal_hit hx hy ik).mpr z) j (by omega) miss
          rwa [show i+j-t=i-t+j by omega] at w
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

theorem path_hit (ip : 0<i) (it : i<t) (tk : t≤k) (room : i≤L)
    (ext : ∀ {x y a b}, Phase u h x a → Phase u h y b → Complete k t L x y) (p : coeff t (a u)=1) (q : coeff t (d u)=1) :
    paths u i (t-i) = coeff i (Pop u) := by
  have term {x y : Word} (hx : x.length=k+1) (hy : y.length=k+1)
      (xt : coeff t (corr x x)=1) (yt : coeff t (corr y y)=1) (same : Complete k t L x y) :
      coeff i (corr x y)*coeff (t-i) (corr y x)=coeff i (corr x y) := by
    rcases bit x y i with f|f
    · rw [f,zero_mul]
    rw [reverseEdge hx hy xt yt same f it room tk,mul_one]
  have px : Phase u h u.p 0 := Or.inl ⟨rfl,rfl⟩
  have py : Phase u h u.q h := Or.inr ⟨rfl,rfl⟩
  simp only [paths,Pop,a,b,c,d,map_add,map_sub,coeff_one,if_neg (by omega : i≠0),
    if_neg (by omega : t-i≠0),sub_zero,term u.hp u.hp p p (ext px px),term u.hq u.hq q q (ext py py),
    term u.hp u.hq p q (ext px py),term u.hq u.hp q p (ext py px)]
  ring

theorem only_two (hp : 0<h) (hr : h<r) (tr : t=h+r) (tk : t≤k)
    (room : t+h≤k+1) (ph : coeff h (Pop u)=1) (p : coeff t (a u)=1)
    (q : coeff t (d u)=1) (count : coeff t (cycles u)=2)
    (bal : total u.p t=total u.q t) (ip : 0<i) (it : i<t) (space : i≤L) (ih : i≠h) (ir : i≠r) :
    (∀ {x y a b}, Phase u h x a → Phase u h y b → Complete k t L x y) →
    coeff i (Pop u)=0 := by
  intro ext
  have e := Avoidance.ReturnGap.path_hit u hp (by omega) tk (by omega) bal p q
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
  have z : w (i,t-i) = coeff i (Pop u) := path_hit u ip it tk space (h:=h) (@ext) p q
  have pos : 0 ≤ w (i,t-i) := good u _ _
  rw [show w (h,r) = 1 from e,show w (r,h) = 1 from f] at count
  omega

#print axioms only_two
#print axioms subtractTurn
end
end Avoidance.ReturnGap.Fringe
