import Earlier
namespace Rim
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity Avoidance.Single
open Boundary.TwoEnds PowerSeries
noncomputable section
variable {k : ℕ} (u v : Dict k)
set_option maxHeartbeats 2000000

theorem no_window : ∀ x y z w a b c d : Bool,
    let e := (code x y z w a b c d).1
    (e = 1 ∨ e = -1) →
    (matchTwo x y a b + matchTwo x y c d + (matchTwo z w a b + matchTwo z w c d) = 0) →
    ¬(b=a ∧ y=x) ∧ ¬(b=c ∧ y=z) ∧ ¬(d=a ∧ w=x) ∧ ¬(d=c ∧ w=z) := by
  decide

theorem move_one (p q : Word) (hp : p.length = k+1) (hk : 0 < k)
    (h : coeff 1 (corr p q) = 1) :
    p.tail.headD false = q.headD false ∧
    p.getLastD false = (q.drop (k-1)).headD false := by
  have e := read_match h
  rw [hp,Nat.add_sub_cancel] at e
  constructor
  · rw [← List.drop_one,e]
    cases k with
    | zero => omega
    | succ k => cases q <;> rfl
  · have same := congrArg (List.drop (k-1)) e
    rw [List.drop_drop,show 1+(k-1)=k by omega,List.drop_take,show k-(k-1)=1 by omega] at same
    have size : (p.drop k).length = 1 := by simp [hp]
    rw [← last_drop p k (by omega)]
    cases ep : p.drop k with
    | nil => simp [ep] at size
    | cons a t =>
      rw [ep] at same size
      have t0 : t = [] := by simpa using size
      subst t
      cases eq : q.drop (k-1) with
      | nil => simp [eq] at same
      | cons b s => simpa [eq] using same

theorem first_empty (hk : 0 < k) (r : Regular u) (z : pop u 1 = 0) :
    coeff 1 (Pop u) = 0 := by
  have sign := (det_odd u).mp r
  rw [(capD u).top] at sign
  have kind : orientation u = 1 ∨ orientation u = -1 := by
    have cap : (orientation u,marker u) ∈ labels := by rw [literal u hk]; apply table
    simp [labels] at cap
    omega
  have e := congrArg Prod.fst (Boundary.TwoEnds.literal u hk)
  change orientation u = _ at e
  rw [e] at kind
  simp only [pop,Pop,a,b,c,d,map_add,readTwo hk _ _ u.hp u.hp,readTwo hk _ _ u.hp u.hq,
    readTwo hk _ _ u.hq u.hp,readTwo hk _ _ u.hq u.hq] at z
  obtain ⟨aa,ab,ba,bb⟩ := no_window _ _ _ _ _ _ _ _ kind z
  have x := mt (move_one u.p u.p u.hp hk) aa
  have y := mt (move_one u.p u.q u.hp hk) ab
  have w := mt (move_one u.q u.p u.hq hk) ba
  have t := mt (move_one u.q u.q u.hq hk) bb
  have A₁ := bit u.p u.p 1
  have B₁ := bit u.p u.q 1
  have C₁ := bit u.q u.p 1
  have D₁ := bit u.q u.q 1
  simp only [Pop,a,b,c,d,map_add]
  omega

/-- On the original binary words, gap two forces both ends of the overlap profile. -/
theorem restriction (hk : 3 ≤ k) (pre : ∀ n < 4*k, A u n = A v n)
    (gap : (A u (4*k) : ℤ) - A v (4*k) = 2 ∨ (A u (4*k) : ℤ) - A v (4*k) = -2) :
    (Forced u v ∨ Forced v u) ∧
    ∃ h, 2≤h ∧ h+h+4 ≤ k ∧ coeff h (Pop u) = 1 ∧ coeff h (Pop v) = 1 ∧
      ∀ i, 0<i → i<h → coeff i (Pop u) = 0 ∧ coeff i (Pop v) = 0 := by
  obtain ⟨cases,h,hp,room,x,y,q⟩ := tight u v hk pre gap
  refine ⟨cases,h,?_,room,x,y,q⟩
  by_contra! bad
  rw [show h=1 by omega] at x y
  rcases cases with f|f
  · have := first_empty v (by omega) f.2.1 f.2.2.2.1; omega
  · have := first_empty u (by omega) f.2.1 f.2.2.2.1; omega

#print axioms first_empty
#print axioms restriction
end
end Rim
