import Front
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l p L J : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1900000
open scoped Classical
open Exchange.Traces Avoidance.ReturnGap.Fringe

variable (f : Rim u v h r t p L J)
include f

theorem Rim.small (hit : Live v i) (le : i≤L) : i=h ∨ i=r ∨ i=L := by
  obtain ⟨x,y,hx,hy,d⟩ := f.lift hit
  rcases lt_or_eq_of_le le with a|a
  · rcases f.early a hx hy d with e|e <;> omega
  omega

theorem Rim.short (hx : Member v x) (hy : Member v y) (a : Direct v x y i)
    (le : i≤L) : x=v.p ∧ y=v.q := by
  have q := f.small ⟨x,y,hx,hy,a⟩ le
  exact f.front (by omega) hx hy a

theorem Rim.oneSmall (di : Live v i) (dj : Live v j) (eq : i+j=3*r) (le : i≤L) :
    False := by
  have size := f.width
  have ht := f.z.eq
  have hr := f.rp
  have h4 := f.h4
  have p4 := f.p4
  have lp := f.lp
  have jp := f.jp
  have s := f.small di le
  obtain ⟨x,y,hx,hy,d⟩ := f.lift dj
  refine f.blocked (by omega : j<k) (by omega) ?_ hx hy d
  rcases s with e|e|e
  · rw [show j-h=J by omega];exact f.cJ
  · rw [show j-h=L by omega];exact f.cL
  rw [show j-h=r by omega];exact f.z.cr

theorem Rim.noPair (di : Live v i) (dj : Live v j) (eq : i+j=3*r) : False := by
  have size := f.width
  have ht := f.z.eq
  have hr := f.rp
  have h4 := f.h4
  have p4 := f.p4
  have lp := f.lp
  have jp := f.jp
  by_cases a : i≤L
  · exact f.oneSmall di dj eq a
  by_cases b : j≤L
  · exact f.oneSmall dj di (by omega) b
  obtain ⟨x,y,hx,hy,d⟩ := f.lift di
  obtain ⟨w,z,hw,hz,e⟩ := f.lift dj
  exact f.twoReverse eq (by omega) (by omega)
    (f.reverse (by omega) (by omega) hx hy d.2.1)
    (f.reverse (by omega) (by omega) hw hz e.2.1)

theorem Rim.minimal (e : Live v i) : h≤i := by
  have size := f.width
  have ht := f.z.eq
  have hr := f.rp
  have h4 := f.h4
  have p4 := f.p4
  have lp := f.lp
  have jp := f.jp
  by_cases b : i≤L
  · have s := f.small e b;omega
  omega

theorem Rim.long (hx : Member v x) (hy : Member v y) (hw : Member v w)
    (a : Direct v x y i) (b : Direct v y w j) : 2*r<i+j := by
  have size := f.width
  have ht := f.z.eq
  have hr := f.rp
  have h4 := f.h4
  have p4 := f.p4
  have lp := f.lp
  have jp := f.jp
  have lb := f.minimal ⟨x,y,hx,hy,a⟩
  have lc := f.minimal ⟨y,w,hy,hw,b⟩
  by_contra! bad
  have eq := f.short hx hy a (by omega)
  have eq' := f.short hy hw b (by omega)
  exact v.ne (eq'.1.symm.trans eq.2)

theorem Rim.noCut (hx : Member v x) (hy : Member v y) :
    ¬Cut v x y (3*r) w i := by
  have size := f.width
  have ht := f.z.eq
  have hr := f.rp
  have h4 := f.h4
  have p4 := f.p4
  have lp := f.lp
  have jp := f.jp
  rintro ⟨hw,_,a,c⟩
  have ik : i≤k := by
    have e := a.2.1
    rw [Edge,corr_digit,hx.len] at e
    split at e
    · omega
    contradiction
  have min₁ := f.minimal ⟨x,w,hx,hw,a⟩
  obtain ⟨j,z,hz,jl,b,d⟩ := factorization hw hy (by omega) (by omega) c
  have ab := f.long hx hw hz a b
  by_cases eq : j=3*r-i
  · exact f.noPair ⟨x,w,hx,hw,a⟩ ⟨w,z,hw,hz,b⟩ (by omega)
  obtain ⟨l,q,hq,ll,e,g⟩ := factorization hz hy (by omega) (by omega) d
  have be := f.long hw hz hq b e
  have ss := f.small ⟨x,w,hx,hw,a⟩ (by omega)
  have st := f.small ⟨z,q,hz,hq,e⟩ (by omega)
  have exact₁ : l=3*r-i-j := by
    by_contra ne
    obtain ⟨n,m,hm,nl,t₁,_⟩ := factorization hq hy (by omega) (by omega) g
    have en := f.long hz hq hm e t₁
    omega
  have s := f.short hx hw a (by omega)
  have t' := f.front (by omega : j=h ∨ j=r ∨ j=L ∨ j=J) hw hz b
  exact v.ne (t'.1.symm.trans s.2)

#print axioms Rim.noPair
#print axioms Rim.noCut

end
end Exchange.Reentry

