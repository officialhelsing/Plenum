import CoreRun
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1800000
open scoped Classical

theorem initial (z : Placed u v h r t) (room : t+r≤k+2)
    (pi : 0<i) (ir : i<r) :
    ¬Edge v.p v.p i ∧ ¬Edge v.q v.q i ∧ (Edge v.p v.q i → i=h) := by
  have lo := transfer u v z room
  obtain ⟨aa,dd,_,bb⟩ := residual v z.pos z.lt z.vb z.vr lo i ir.le
  simp only [map_sub,coeff_one,if_neg (by omega : i≠0),sub_zero] at aa dd
  simp only [Edge,← show a v=corr v.p v.p from rfl,← show d v=corr v.q v.q from rfl,
    ← show b v=corr v.p v.q from rfl,aa,dd,bb,map_add,Z,coeff_X_pow,if_neg ir.ne]
  split_ifs <;> omega

theorem forward (z : Placed u v h r t) (room : t+r≤k+2) (fit : h+(r-h)*n≤k) :
    Direct v v.p v.q (h+(r-h)*n) := by
  have hp := z.pos
  have lt := z.lt
  have sum : h+(r-h)=r := by omega
  have eq := z.eq
  have span := z.room
  have e := (literal_hit v.hp v.hq (by omega : h≤k)).mp z.vb
  have f := (literal_hit v.hp v.hq (by omega : h+(r-h)≤k)).mp (by rw [sum];exact z.vr)
  have ns (j : ℕ) (pj : 0<j) (jr : j<h+(r-h)) :
      ¬Hit (k+1) (stream v.p) (stream v.p) j ∧
      ¬Hit (k+1) (stream v.q) (stream v.q) j ∧
      (Hit (k+1) (stream v.p) (stream v.q) j → j=h) := by
    obtain ⟨a₁,a₂,a₃⟩ := initial z room pj (by omega : j<r)
    exact ⟨fun x => a₁ ((literal_hit v.hp v.hp (by omega)).mpr x),
      fun x => a₂ ((literal_hit v.hq v.hq (by omega)).mpr x),
      fun x => a₃ ((literal_hit v.hp v.hq (by omega)).mpr x)⟩
  refine ⟨by omega,repeated u v z n fit,?_⟩
  intro w hw i pi il a₁ a₂
  rcases hw with rfl|rfl
  · exact no_intermediate (n:=n) (by omega) hp e f (fun j p l => (ns j p l).1)
      (fun j p l => (ns j p l).2.2) (by omega) pi (by omega) (by omega)
      ((literal_hit v.hp v.hp (by omega)).mp a₁) ((literal_hit v.hp v.hq (by omega)).mp a₂)
  exact no_intermediate (n:=n) (by omega) hp (reverse_match e) (reverse_match f)
    (fun j p l x => (ns j p l).2.1 (reverse_back x))
    (fun j p l x => (ns j p l).2.2 (reverse_back x))
    (by omega) (by omega) pi (by omega)
    (reverse_match ((literal_hit v.hq v.hq (by omega)).mp a₂))
    (reverse_match ((literal_hit v.hp v.hq (by omega)).mp a₁))

theorem forced (z : Placed u v h r t) (room : t+r≤k+2) (fit : h+(r-h)*n≤k) :
    ∃ x y, Member u x ∧ Member u y ∧ Direct u x y (h+(r-h)*n) := by
  have hp := z.pos
  have sm := z.room
  have low : Low (k+1) (total u-total v) := (cross u v le_rfl).mp
    (fun i hi => z.gap i (by omega))
  have q := low (h+(r-h)*n) (by omega)
  rw [map_sub,sub_eq_zero] at q
  apply (presence u).mp
  rw [q]
  exact (presence v).mpr ⟨v.p,v.q,.inl rfl,.inr rfl,forward z room fit⟩

#print axioms forced
#print axioms forward
end
end Exchange.Reentry
