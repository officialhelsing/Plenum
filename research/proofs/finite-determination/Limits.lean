import TwoEnds
import ExactRecovery

namespace Boundary.TwoEnds
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.LongDelay Avoidance.Contrast PowerSeries
noncomputable section

def matchTwo (x y a b : Bool) : ℤ := if x=a ∧ y=b then 1 else 0

def code (x y z w a b c d : Bool) : ℤ × ℤ :=
  let u := matchBit y a
  let v := matchBit y c
  let p := matchBit w a
  let q := matchBit w c
  let t := matchTwo x y a b
  let r := matchTwo x y c d
  let s := matchTwo z w a b
  let l := matchTwo z w c d
  (u*q-v*p, 2*(t*q+u*l-(r*p+v*s))-(t+l-r-s))

def labels : List (ℤ × ℤ) :=
  [(0,0),(0,1),(0,-1),(1,0),(1,1),(1,2),(-1,0),(-1,-1),(-1,-2)]

set_option maxHeartbeats 3000000 in
theorem table : ∀ x y z w a b c d : Bool, code x y z w a b c d ∈ labels := by
  decide

theorem rangeCheck : ∀ x ∈ labels, ∀ y ∈ labels,
    -2 ≤ x.2*y.1-y.2*x.1 ∧ x.2*y.1-y.2*x.1 ≤ 2 := by
  decide

private theorem lengthTwo (x y : Word) (lx : x.length = 2) (ly : 2 ≤ y.length) :
    (if x <+: y then (1:ℤ) else 0) =
    matchTwo (x.headD false) (x.getLastD false) (y.headD false) (y.tail.headD false) := by
  rcases x with _|⟨a,_|⟨b,t⟩⟩
  · simp at lx
  · simp at lx
  · have e : t=[] := by simpa using lx
    subst t
    rcases y with _|⟨c,_|⟨d,s⟩⟩
    · simp at ly
    · simp at ly
    · simp [matchTwo,List.getLastD]

variable {k : ℕ}
theorem readTwo (hk : 0 < k) (x y : Word) (hx : x.length = k+1) (hy : y.length = k+1) :
    coeff (k-1) (corr x y) =
    matchTwo ((x.drop (k-1)).headD false) (x.getLastD false) (y.headD false) (y.tail.headD false) := by
  have lt : k-1 < x.length := by omega
  have r := lengthTwo (x.drop (k-1)) y (by rw [List.length_drop]; omega) (by omega)
  rw [Rigidity.last_drop x _ lt] at r
  rw [corr_digit]
  simpa only [lt,true_and] using r

variable (u v : Dict k)
theorem literal (hk : 0 < k) :
    (orientation u,marker u) =
      code ((u.p.drop (k-1)).headD false) (u.p.getLastD false)
           ((u.q.drop (k-1)).headD false) (u.q.getLastD false)
           (u.p.headD false) (u.p.tail.headD false)
           (u.q.headD false) (u.q.tail.headD false) := by
  simp only [orientation,marker,penultimate,Contrast.S,signedSum,map_add,map_sub,
    a,b,c,d,readTwo hk _ _ u.hp u.hp,readTwo hk _ _ u.hp u.hq,readTwo hk _ _ u.hq u.hp,
    readTwo hk _ _ u.hq u.hq,edge,code]

theorem bounded (hk : 0 < k) (agree : ∀ n < 4*k, A u n = A v n) :
    -2 ≤ (A u (4*k) : ℤ) - A v (4*k) ∧ (A u (4*k) : ℤ) - A v (4*k) ≤ 2 := by
  rw [last_value u v hk agree]
  exact rangeCheck (orientation u,marker u) (by rw [literal u hk]; apply table)
    (orientation v,marker v) (by rw [literal v hk]; apply table)

theorem old_to_half (safe : ¬Sharp.Risk u) : Rigidity.Half u := by
  intro i hi small
  have no : ¬Sharp.Hit u i := fun h => safe (Or.inl ⟨i,h,small⟩)
  simp only [Sharp.Hit,hi,show i ≤ k by omega,true_and,not_or] at no
  exact no

theorem subsumes (old : Sharp.Eligible u) : Single.Safe u := by
  rcases old with safe | bal
  · intro i hi
    by_cases zero : i = 0
    · subst i
      rw [Single.origin_two]
      decide
    obtain ⟨p,q,r,s⟩ := old_to_half u safe i (by omega) (by omega)
    simp [Pop,a,b,c,d,corr_digit,p,q,r,s]
  · exact (Single.low_iff u k).mp (low_le bal.1 (by omega))

theorem combined (hk : 0 < k)
    (ok : Single.Safe u ∨ Single.Safe v ∨ Pop u = Pop v ∨ defect u v = 0)
    (agree : ∀ n < 4*k, A u n = A v n) : ∀ n, A u n = A v n := by
  rcases ok with su|sv|p|e
  · exact Single.cutoff u v hk su agree
  · exact fun n => (Single.cutoff v u hk sv (fun i hi => (agree i hi).symm) n).symm
  · exact Rigidity.population_cutoff u v hk p agree
  · exact (all_iff u v hk agree).mpr e

#print axioms table
#print axioms rangeCheck
#print axioms readTwo
#print axioms literal
#print axioms bounded
#print axioms subsumes
#print axioms combined
end
end Boundary.TwoEnds
