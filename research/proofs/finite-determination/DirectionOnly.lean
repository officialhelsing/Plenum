import FourCases
import Progression
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1800000
open scoped Classical

open Exchange.Traces Exchange.Diagonal Avoidance.ReturnGap.Fringe

theorem no_period (z : Placed u v h r t) (size : k+3=3*r) :
    ¬Edge u.q u.q (r-h) := by
  have hp := z.pos
  have lt := z.lt
  have ht := z.eq
  have span := z.room
  have neq : r-h≠h := by
    intro bad
    exact residue u v z (by rw [bad])
  have small := only_two u hp lt ht (by omega) (by omega) z.ph z.aa z.dd z.ret
    (balanced u.hp u.hq z.aa z.bh (by omega)) (by omega : 0<r-h) (by omega)
    (by omega) neq (by omega)
  have a₁ := bounds u.p u.p (r-h)
  have b₁ := bounds u.p u.q (r-h)
  have c₁ := bounds u.q u.p (r-h)
  simp only [Edge,Pop,a,b,c,d,map_add] at small ⊢
  omega

theorem forward_impossible (z : Placed u v h r t) (sep : Separate u)
    (size : k+3=3*r) (h4 : 4≤h) (p4 : 4≤r-h) :
    ¬Direct u u.p u.q (r+(r-h)) := by
  have ht := z.eq
  have hp : Member u u.p := .inl rfl
  have hq : Member u u.q := .inr rfl
  have xy : Edge u.p u.q h := z.bh
  have yx : Edge u.q u.p r := z.cr
  have yy : Edge u.q u.q t := z.dd
  have odd := (boundary_parity z sep size h4 p4).2.2
  have nz : (r-h)%(2*h)≠0 := by
    intro e
    obtain ⟨b,q⟩ := Nat.dvd_of_mod_eq_zero e
    rw [Nat.mul_assoc] at q
    omega
  let L := r+(r-h)
  let J := L+(r-h)
  have l : L=r+(r-h) := rfl
  have j : J=L+(r-h) := rfl
  intro b
  have bad := breaks z hp hq (by omega) (by omega) b
  have f : Forward k h (r-h) r t L J (stream u.p) (stream u.q) :=
    ⟨h4,p4,by omega,ht,l,j,size,xy.read hp hq (by omega),yx.read hq hp (by omega),
      yy.read hq hq (by omega),b.2.1.read hp hq (by omega)⟩
  have ps : ¬Link k (stream u.q) (stream u.q) (r-h) := by
    intro w
    exact no_period z size ((literal_hit u.hq u.hq (by omega)).mpr w)
  have nb := forward_again f sep.1 nz ps
  obtain ⟨na,nc,nd⟩ := other_three f sep.1 bad
  have next : ∃ x y, Member u x ∧ Member u y ∧ Direct u x y J := by
    rw [show J=h+(r-h)*3 by omega]
    exact forced z (by omega) (by omega)
  obtain ⟨x,y,ax,ay,dir⟩ := next
  have w := dir.2.1.read ax ay (by omega)
  rcases ax with rfl|rfl <;> rcases ay with rfl|rfl
  · exact na w
  · exact nb w
  · exact nc w
  exact nd w

theorem reverse_only (z : Placed u v h r t) (sep : Separate u)
    (size : k+3=3*r) (h4 : 4≤h) (p4 : 4≤r-h) :
    let L := r+(r-h)
    (∀ x y, Member u x → Member u y → (Direct u x y L ↔ x=u.q ∧ y=u.p)) ∧
    ¬Fills k t L u.q u.p ∧ t%2=1 := by
  dsimp only
  have ht := z.eq
  obtain ⟨na,nd,odd⟩ := boundary_parity z sep size h4 p4
  have nb := forward_impossible z sep size h4 p4
  have only (x y : Word) (a₁ : Member u x) (b₁ : Member u y)
      (d₁ : Direct u x y (r+(r-h))) : x=u.q ∧ y=u.p := by
    rcases a₁ with rfl|rfl <;> rcases b₁ with rfl|rfl
    · exact (na d₁.2.1).elim
    · exact (nb d₁).elim
    · exact ⟨rfl,rfl⟩
    exact (nd d₁.2.1).elim
  have yes : ∃ x y, Member u x ∧ Member u y ∧ Direct u x y (r+(r-h)) := by
    rw [show r+(r-h)=h+(r-h)*2 by omega]
    exact forced z (by omega) (by omega)
  obtain ⟨x,y,ax,ay,w⟩ := yes
  obtain ⟨rfl,rfl⟩ := only x y ax ay w
  refine ⟨?_,breaks z ax ay (by omega) (by omega) w,odd⟩
  intro x y hx hy
  refine ⟨only x y hx hy,?_⟩
  rintro ⟨rfl,rfl⟩
  exact w

#print axioms forward_impossible
#print axioms reverse_only
end
end Exchange.Reentry
