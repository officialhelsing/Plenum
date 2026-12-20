import LiteralDelay
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l p L J : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1900000
open scoped Classical
open Exchange.Traces Avoidance.ReturnGap.Fringe
namespace Sharp

def smallU : Dict 4 :=
  ⟨[false,false,false,false,false],[true,true,false,true,true],rfl,rfl,by decide⟩
def smallV : Dict 4 :=
  ⟨[false,false,true,true,false],[false,true,true,false,true],rfl,rfl,by decide⟩

theorem edgeList (x y : Word) (i : ℕ) :
    Edge x y i ↔ i<x.length ∧ x.drop i <+: y := by
  rw [Edge,corr_digit]
  split <;> simp_all

theorem smallRaw :
    Data smallU (fun i => i≤4) noneAt noneAt (fun i => i=0 ∨ i=3 ∨ i=4) ∧
    Data smallV (fun i => i=0 ∨ i=4) (fun i => i=1 ∨ i=4) noneAt
      (fun i => i=0 ∨ i=3) := by
  constructor <;> constructor <;> intro i <;> rw [edgeList]
  all_goals
    rcases show 4<i ∨ i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega with hi|rfl|rfl|rfl|rfl|rfl
    · simp only [smallU,smallV,List.length_cons,List.length_nil,noneAt]
      omega
    all_goals first | decide | unfold noneAt;decide

theorem smallCuts :
    Cuts smallU (fun i => i=1) noneAt noneAt (fun i => i=3 ∨ i=4) ∧
    Cuts smallV (fun i => i=4) (fun i => i=1) noneAt (fun i => i=3) := by
  obtain ⟨q,w⟩ := smallRaw
  constructor <;> constructor <;> intro i
  all_goals
    simp only [splitAt,q.aa,q.bb,q.cc,q.dd,w.aa,w.bb,w.cc,w.dd,noneAt]
  all_goals
    constructor
    · rintro ⟨_,_,a,b⟩
      first | omega | by_contra e; first | apply a 1 <;> omega | apply b 1 <;> omega
    · intro e
      refine ⟨by omega,by omega,?_,?_⟩ <;> intros <;> omega

#print axioms smallRaw
#print axioms smallCuts

end Sharp
end
end Exchange.Reentry

