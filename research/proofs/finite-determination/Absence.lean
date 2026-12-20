import Overflow
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l p L J : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1900000
open scoped Classical
open Exchange.Traces Avoidance.ReturnGap.Fringe

theorem lowEdge (hx : Member u x) (hy : Member u y) (n : ℕ)
    (pos : 0<i) (small : i<n) (ik : i≤k) (hit : Edge x y i)
    (no : ∀ j, Live u j → n≤j) : False := by
  obtain ⟨j,w,hw,ji,d,_⟩ := factorization hx hy ik pos hit
  have := no j ⟨x,w,hx,hw,d⟩
  omega

variable (f : Rim u v h r t p L J)
include f

theorem Rim.lower (i : ℕ) (d : Live u i) : h≤i := by
  have size := f.width
  have ht := f.z.eq
  have hr := f.rp
  have h4 := f.h4
  have p4 := f.p4
  have lp := f.lp
  have jp := f.jp
  by_contra! sm
  obtain ⟨x,y,hx,hy,a⟩ := d
  have e := f.early (by omega) hx hy a
  omega

theorem Rim.witness : 0<coeff (3*r) (debt u) := by
  have size := f.width
  have ht := f.z.eq
  have hr := f.rp
  have h4 := f.h4
  have p4 := f.p4
  have lp := f.lp
  have jp := f.jp
  have hp : Member u u.p := .inl rfl
  have hq : Member u u.q := .inr rfl
  have b : Edge u.p u.q h := f.z.bh
  have a : Direct u u.p u.q h := by
    refine ⟨f.z.pos,b,?_⟩
    intro w hw i pos sm e _
    exact lowEdge hp hw h pos sm (by omega) e f.lower
  apply (debt_read u (by omega)).mpr
  refine ⟨u.p,u.q,h,u.q,hp,hq,hq,by omega,a,?_⟩
  apply join hq hq hp f.cJ _ (by omega) (by omega)
  rw [show 3*r-h-J=h by omega];exact b

theorem Rim.impossible : False := by
  have size := f.width
  have ht := f.z.eq
  have hr := f.rp
  have h4 := f.h4
  have p4 := f.p4
  have lp := f.lp
  have jp := f.jp
  have a : Quiet u 3 := by
    intro x y hx hy i pos sm e
    exact lowEdge hx hy h pos (by omega) (by omega) e f.lower
  have b : Quiet v 3 := by
    intro x y hx hy i pos sm e
    exact lowEdge hx hy h pos (by omega) (by omega) e (fun _ => f.minimal)
  have w : total u=total v := by
    ext i
    by_cases ik : i≤k
    · exact f.equal ik
    rw [total_end u (by omega : k<i),total_end v (by omega : k<i)]
  have eq := compareDebt a b (fun j hj => f.z.gap j (by omega)) w (3*r) (by omega)
  rw [map_sub,sub_eq_zero] at eq
  have yes := f.witness
  rw [eq] at yes
  obtain ⟨x,y,i,w,hx,hy,c⟩ := (debt_read v (by omega)).mp yes
  exact f.noCut hx hy c

omit f in
theorem exclude_boundary (z : Placed u v h r t) (sep : Separate u)
    (size : k+3=3*r) (h4 : 4≤h) (p4 : 4≤r-h) : False := by
  have e : Rim u v h r t (r-h) (r+(r-h)) (r+(r-h)+(r-h)) :=
    ⟨z,size,h4,p4,by omega,rfl,rfl,sep⟩
  exact e.impossible

#print axioms Rim.witness
#print axioms exclude_boundary

end
end Exchange.Reentry

