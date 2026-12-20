import UnitPrice
namespace Avoidance.ReturnGap
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork
noncomputable section
variable {k t h i r L : ℕ} (u v : Dict k)
set_option maxHeartbeats 1800000

def cost : Option Bool → ℤ
  | none => 2
  | some false => 0
  | some true => 1

theorem faithful (x y : Option Bool) (h : cost x=cost y) : x=y := by
  cases x with
  | none => cases y with
    | none => rfl
    | some y => cases y <;> simp [cost] at h
  | some x => cases y with
    | none => cases x <;> simp [cost] at h
    | some y => cases x <;> cases y <;> simp_all [cost]

def block (x : ℕ → Option Bool) (t i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range t, cost (x (i+j))

theorem roll (x : ℕ → Option Bool) (t i : ℕ) :
    block x (t+1) i = cost (x i) + block x t (i+1) := by
  unfold block
  rw [Finset.sum_range_succ',add_comm]
  simp [Nat.add_left_comm,Nat.add_comm]

theorem level {x : ℕ → Option Bool} (xt : Hit (k+1) x x t) (room : i+t≤k+1) :
    block x t i=block x t 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e := roll x t i
    unfold block at e
    rw [Finset.sum_range_succ,show i+t=t+i by omega,xt i (by omega)] at e
    change block x t i + cost (x i) = cost (x i) + block x t (i+1) at e
    rw [← ih (by omega)]
    omega

def total (x : Word) (t : ℕ) := block (stream x) t 0

theorem balanced {x y : Word} (hx : x.length=k+1) (hy : y.length=k+1)
    (xt : coeff t (corr x x)=1) (xy : coeff h (corr x y)=1)
    (room : h+t≤k) : total x t=total y t := by
  unfold total
  rw [← level ((literal_hit hx hx (by omega : t≤k)).mp xt)
    (show h+t ≤ k+1 by omega)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [zero_add,((literal_hit hx hy (by omega : h≤k)).mp xy) j (by omega)]

theorem extraBit {x y : Word} (hx : x.length=k+1) (xt : coeff t (corr x x)=1)
    (eq : total x t = total y t) (hit : Hit (k+1) (stream x) (stream y) i)
    (bound : i+t=k+2) (ik : i≤k) (tk : t≤k) :
    stream x (i-1) = stream y (t-1) := by
  have w := level ((literal_hit hx hx tk).mp xt) (show (i-1)+t≤k+1 by omega)
  unfold total at eq
  have e := w.trans eq
  generalize T : t-1=s at *
  have a₁ : block (stream x) s (i-1+1) = block (stream y) s 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [show i-1+1=i by omega,zero_add,hit j (by omega)]
  rw [show t=s+1 by omega,roll, a₁] at e
  have end₁ : block (stream y) (s+1) 0 =
      block (stream y) s 0 + cost (stream y s) := by
    unfold block
    rw [Finset.sum_range_succ,zero_add]
  rw [end₁] at e
  exact faithful _ _ (by omega)
#print axioms extraBit
end
end Avoidance.ReturnGap
