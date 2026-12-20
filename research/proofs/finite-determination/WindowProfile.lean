import Letters
namespace Exchange
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single
noncomputable section
variable {k h i r j : ℕ}
set_option maxHeartbeats 900000

variable (u : Dict k)
def Repeats (i r j : ℕ) (s : ℤ) : Prop := s = -1 ∧ r ∣ j-i
instance (i r j : ℕ) (s : ℤ) : Decidable (Repeats i r j s) := by
  unfold Repeats; infer_instance

def Profile (i r : ℕ) : Prop :=
  ∀ j, i+r < j → j+(i+r) ≤ k →
    if Repeats i r j (coeff (i+r) (Contrast.S u)) then
      coeff j (Rows u) = coeff (i+r) (Rows u) ∧
      coeff j (Cols u) = coeff (i+r) (Cols u) ∧
      coeff j (Contrast.S u) = coeff (i+r) (Contrast.S u)
    else coeff j (Rows u) = 0 ∧ coeff j (Cols u) = 0 ∧ coeff j (Contrast.S u) = 0

private theorem zeroes {p q : Word} (hp : p.length = k+1) (hq : q.length = k+1)
    (jj : j ≤ k) (neg : ¬Hit (k+1) (stream p) (stream q) j) :
    coeff j (corr p q) = 0 := by
  rcases bit p q j with e|e
  · exact e
  · exact False.elim (neg ((literal_hit hp hq jj).mp e))

private theorem double_even (hh : h < k+1) (x : Hit (k+1) (stream u.p) (stream u.p) h)
    (y : Hit (k+1) (stream u.q) (stream u.q) h) : (2:ℤ) ∣ coeff h (Pop u) := by
  have both : Hit (k+1) (stream u.p) (stream u.q) h ↔
      Hit (k+1) (stream u.q) (stream u.p) h := by
    constructor
    · intro e j hj
      exact (y j hj).trans ((e j hj).symm.trans (x j hj))
    · intro e j hj
      exact (x j hj).trans ((e j hj).symm.trans (y j hj))
  rw [← literal_hit u.hp u.hq (by omega), ← literal_hit u.hq u.hp (by omega)] at both
  have aa := (literal_hit u.hp u.hp (by omega)).mpr x
  have dd := (literal_hit u.hq u.hq (by omega)).mpr y
  have ab := bounds u.p u.q h
  have ba := bounds u.q u.p h
  simp only [Pop,a,b,c,d,map_add,aa,dd]
  omega

private theorem oriented (w : Linked (stream u.p) (stream u.q) (k+1) (k+1-i) i r)
    (room : i+r+(i+r)<k) (one : coeff (i+r) (Pop u) = 1)
    (anchor : coeff (i+r) (a u) = 1 ∨ coeff (i+r) (b u) = 1) :
    (2:ℤ) ∣ coeff (i+r+(i+r)) (Pop u) ∧ Profile u i r := by
  have rp := w.rp
  have ip := w.ip
  have aa := bounds u.p u.p (i+r)
  have ab := bounds u.p u.q (i+r)
  have ba := bounds u.q u.p (i+r)
  have bb := bounds u.q u.q (i+r)
  simp only [Pop,a,b,c,d,map_add] at one anchor
  rcases anchor with e|e
  · have t := (literal_hit u.hp u.hp (by omega)).mp e
    have short : k+1 < i+r+i+i := by
      by_contra! long
      have g := Linked.rotate w.xy w.yx w.xy w.yx t long
      have gg := (literal_hit u.hq u.hq (by omega)).mpr g
      omega
    obtain ⟨x,y⟩ := w.doubleSelf t
    refine ⟨double_even u (by omega) x y,?_⟩
    intro j hj jk
    obtain ⟨l,m,n,o⟩ := w.afterSelf t (b:=j-i) (by omega) (by omega) (by omega)
    rw [show i+(j-i)=j by omega] at l m n o
    have l' := zeroes u.hp u.hp (by omega) l
    have m' := zeroes u.hp u.hq (by omega) m
    have n' := zeroes u.hq u.hp (by omega) n
    have o' := zeroes u.hq u.hq (by omega) o
    simp only [Repeats,Rows,Cols,Contrast.S,signedSum,a,b,c,d,map_add,map_sub,l',m',n',o']
    split
    · rename_i z; have := z.1; omega
    · omega
  · have t := (literal_hit u.hp u.hq (by omega)).mp e
    obtain ⟨x,y⟩ := w.doubleCross t
    refine ⟨double_even u (by omega) x y,?_⟩
    intro j hj jk
    obtain ⟨l,m,n,o⟩ := w.afterCross t (b:=j-i) (by omega) (by omega)
    rw [show i+(j-i)=j by omega] at l m n o
    rw [← literal_hit u.hp u.hq (by omega)] at m
    have l' := zeroes u.hp u.hp (by omega) l
    have n' := zeroes u.hq u.hp (by omega) n
    have o' := zeroes u.hq u.hq (by omega) o
    have b' := bounds u.p u.q j
    simp only [Repeats,Rows,Cols,Contrast.S,signedSum,a,b,c,d,map_add,map_sub,l',n',o']
    split
    · rename_i z
      have := m.mpr z.2
      omega
    · rename_i z
      have no : coeff j (corr u.p u.q) ≠ 1 := fun e' => z ⟨by omega,m.mp e'⟩
      omega

theorem window (f : First u (i+r)) (room : i+r+(i+r)<k) (pos : 0<i) (rp : 0<r)
    (nz : coeff i (Pop u) ≠ 0) :
    (2:ℤ) ∣ coeff (i+r+(i+r)) (Pop u) ∧ Profile u i r := by
  have w := coupling u f room pos rp nz
  by_cases forward : coeff (i+r) (a u) = 1 ∨ coeff (i+r) (b u) = 1
  · exact oriented u w room f.2 forward
  let v : Dict k := ⟨u.q,u.p,u.hq,u.hp,Ne.symm u.ne⟩
  have pop : Pop v = Pop u := by
    simp only [Pop,a,b,c,d,v]; ring
  have sg : Contrast.S v = Contrast.S u := by simp only [Contrast.S,signedSum,v]; ring
  have row : Rows v = -Rows u := by simp only [Rows,a,b,c,d,v]; ring
  have col : Cols v = -Cols u := by simp only [Cols,a,b,c,d,v]; ring
  have backward : coeff (i+r) (a v) = 1 ∨ coeff (i+r) (b v) = 1 := by
    have aa := bounds u.p u.p (i+r)
    have ab := bounds u.p u.q (i+r)
    have ba := bounds u.q u.p (i+r)
    have bb := bounds u.q u.q (i+r)
    have one := f.2
    simp only [Pop,a,b,c,d,v,map_add] at forward one ⊢
    omega
  have e := oriented v w.flip room (by rw [pop,f.2]) backward
  simpa only [pop,Profile,sg,row,col,map_neg,neg_inj,neg_eq_zero] using e

#print axioms window
end
end Exchange

