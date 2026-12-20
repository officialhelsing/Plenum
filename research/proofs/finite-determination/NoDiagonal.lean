import EndsApart
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1800000
open scoped Classical

open Exchange.Diagonal
variable {p L J : ℕ}

theorem no_short (z : Placed u v h r t) (pi : 0<i) (ih : i<h) :
    ¬Edge u.p u.p i ∧ ¬Edge u.q u.q i := by
  have hp := z.pos
  have hr := z.lt
  have ht := z.eq
  have sp := z.room
  have bal := balanced u.hp u.hq z.aa z.bh (by omega)
  have empty := only_two u hp hr ht (by omega) (by omega) z.ph z.aa z.dd z.ret bal
    pi (by omega) (by omega) (by omega) (by omega)
  have a₀ := bounds u.p u.p i
  have b₀ := bounds u.p u.q i
  have c₀ := bounds u.q u.p i
  have d₀ := bounds u.q u.q i
  simp only [Edge,Pop,a,b,c,d,map_add] at empty ⊢
  omega

theorem no_diagonal (z : Placed u v h r t) (sep : Separate u)
    (width : k+3=3*r) (h4 : 4≤h) (p4 : 4≤p) (rp : r=h+p)
    (lp : L=r+p) (jp : J=L+p) :
    ¬Edge u.p u.p L ∧ ¬Edge u.q u.q L := by
  have ht := z.eq
  have hp : Member u u.p := .inl rfl
  have hq : Member u u.q := .inr rfl
  have xy : Edge u.p u.q h := z.bh
  have yx : Edge u.q u.p r := z.cr
  have xx : Edge u.p u.p t := z.aa
  have yy : Edge u.q u.q t := z.dd
  have xy₁ := xy.read hp hq (by omega)
  have yx₁ := yx.read hq hp (by omega)
  have j3 : J=h+(r-h)*3 := by omega
  have next : ∃ x y, Member u x ∧ Member u y ∧ Direct u x y J := by
    rw [j3]
    exact forced z (by omega) (by omega)
  obtain ⟨x,y,ax,ay,dir⟩ := next
  have last := dir.2.1.read ax ay (by omega)
  constructor
  · intro self
    have f : Frame k h r p t L J (stream u.p) (stream u.q) :=
      ⟨h4,p4,rp,ht,lp,jp,width,xy₁,yx₁,xx.read hp hp (by omega),self.read hp hp (by omega)⟩
    obtain ⟨na,nc,nd⟩ := alternatives f sep.1
    rcases ax with rfl|rfl <;> rcases ay with rfl|rfl
    · exact na last
    · have cut := forward_cut f sep.1 (fun i a b hit =>
        (no_short z a b).1 ((literal_hit u.hp u.hp (by omega)).mpr hit)) last
      exact dir.2.2 u.p hp (J-h) (by omega) (by omega)
        ((literal_hit u.hp u.hp (by omega)).mpr cut) (by rw [show J-(J-h)=h by omega];exact xy)
    · exact nc last
    exact nd last
  intro self
  have f : Frame k h r p t L J (back k (stream u.q)) (back k (stream u.p)) :=
    ⟨h4,p4,rp,ht,lp,jp,width,reverse_match xy₁,reverse_match yx₁,
      reverse_match (yy.read hq hq (by omega)),reverse_match (self.read hq hq (by omega))⟩
  have rev : Apart (back k (stream u.q)) (back k (stream u.p)) :=
    fun e => sep.2 fun j l => (e j l).symm
  obtain ⟨na,nc,nd⟩ := alternatives f rev
  have w := reverse_match last
  rcases ax with rfl|rfl <;> rcases ay with rfl|rfl
  · exact nd w
  · have cut := forward_cut f rev (fun i a b hit =>
      (no_short z a b).2 ((literal_hit u.hq u.hq (by omega)).mpr (reverse_back hit))) w
    exact dir.2.2 u.q hq h (by omega) (by omega) xy
      ((literal_hit u.hq u.hq (by omega)).mpr (reverse_back cut))
  · exact nc w
  exact na w

#print axioms no_diagonal
end
end Exchange.Reentry
