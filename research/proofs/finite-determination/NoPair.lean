import Seam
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

theorem Rim.cL : Edge u.q u.p L := by
  rw [show L=r+(r-h) by have := f.rp;have := f.lp;omega]
  exact ((f.frame.refl.1 u.q u.p (.inr rfl) (.inl rfl)).mpr ⟨rfl,rfl⟩).2.1

theorem Rim.cJ : Edge u.q u.p J := by
  have size := f.width
  have ht := f.z.eq
  have hr := f.rp
  have h4 := f.h4
  have p4 := f.p4
  have lp := f.lp
  have jp := f.jp
  apply (literal_hit u.hq u.hp (by omega : J≤k)).mpr
  intro j fit
  rw [show J+j=L+(p+j) by omega,
    ((literal_hit u.hq u.hp (by omega : L≤k)).mp f.cL) _ (by omega),←f.stepX _ (by omega)]

theorem Rim.noCross (ik : i<k) (a : Edge u.p u.p i) (d : Edge u.q u.q i) :
    ¬Edge u.p u.q i ∧ ¬Edge u.q u.p i := by
  have aa := (literal_hit u.hp u.hp ik.le).mp a
  have dd := (literal_hit u.hq u.hq ik.le).mp d
  constructor
  · intro b
    apply f.sep.1
    intro j hj
    exact (aa j (by omega)).symm.trans ((literal_hit u.hp u.hq ik.le).mp b j (by omega))
  intro c
  apply f.sep.1
  intro j hj
  exact ((literal_hit u.hq u.hp ik.le).mp c j (by omega)).symm.trans (dd j (by omega))

theorem Rim.blocked (ik : i<k) (hi : h<i) (c : Edge u.q u.p (i-h))
    (hx : Member u x) (hy : Member u y) : ¬ Direct u x y i := by
  have pos := f.z.pos
  have hp : Member u u.p := .inl rfl
  have hq : Member u u.q := .inr rfl
  have b : Edge u.p u.q h := f.z.bh
  have b' : Edge u.p u.q (i-(i-h)) := by rwa [show i-(i-h)=h by omega]
  obtain ⟨nb,nc⟩ := f.noCross ik (join hp hp hq b c hi.le ik.le)
    (join hq hq hp c b' (by omega) ik.le)
  intro a
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact a.2.2 u.q hq h pos hi b c
  · exact nb a.2.1
  · exact nc a.2.1
  exact a.2.2 u.p hp (i-h) (by omega) (by omega) c b'

theorem Rim.twoReverse (ij : i+j=3*r) (ri : r<i) (rj : r<j)
    (ci : Edge u.q u.p i) (cj : Edge u.q u.p j) : False := by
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
  have d : Edge u.q u.q (2*r) := join hq hq hp f.cL
    (by rw [show 2*r-L=h by omega];exact b) (by omega) (by omega)
  have a : Edge u.p u.p (2*r) := join hp hp hq b
    (by rw [show 2*r-h=L by omega];exact f.cL) (by omega) (by omega)
  apply (f.noCross (by omega) a d).2
  apply (literal_hit u.hq u.hp (by omega : 2*r≤k)).mpr
  intro q fit
  rw [show 2*r+q=i+(j-r+q) by omega,
     ((literal_hit u.hq u.hp (by omega : i≤k)).mp ci) _ (by omega),
     ←((literal_hit u.hq u.hp (by omega : r≤k)).mp f.z.cr) (j-r+q) (by omega),
     show r+(j-r+q)=j+q by omega,
     ((literal_hit u.hq u.hp (by omega : j≤k)).mp cj) _ (by omega)]

theorem Rim.early (il : i<L) (hx : Member u x) (hy : Member u y)
    (dir : Direct u x y i) : i=h ∨ i=r := by
  have size := f.width
  have ht := f.z.eq
  have hr := f.rp
  have h4 := f.h4
  have p4 := f.p4
  have lp := f.lp
  have jp := f.jp
  by_contra! bad
  have ip := dir.1
  by_cases it : i<t
  · have s := only_two u f.z.pos f.z.lt ht (by omega) (by omega) f.z.ph f.z.aa f.z.dd f.z.ret
      (balanced u.hp u.hq f.z.aa f.z.bh (by omega)) ip it (by omega) bad.1 bad.2
    have e := dir.2.1
    have a₁ := bounds u.p u.p i
    have b₁ := bounds u.p u.q i
    have c₁ := bounds u.q u.p i
    have d₁ := bounds u.q u.q i
    simp only [Pop,a,b,c,d,map_add] at s
    unfold Edge at e
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> omega
  have ph {w : Word} (e : Member u w) : ∃ a, Phase u h w a := by
    rcases e with rfl|rfl
    · exact ⟨0,.inl ⟨rfl,rfl⟩⟩
    exact ⟨h,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨a,pa⟩ := ph hx
  obtain ⟨b,pb⟩ := ph hy
  have miss := breaks f.z hx hy (by omega) (by omega) dir
  have w := displacement f.z (by omega) pa pb dir.2.1 miss
  have g := Nat.gcd_pos_of_pos_left (i+a+t-b) (by omega : 0<t)
  omega

#print axioms Rim.twoReverse
#print axioms Rim.early

end
end Exchange.Reentry

