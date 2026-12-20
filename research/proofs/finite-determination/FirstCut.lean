import Window
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1800000
open scoped Classical

def Member (u : Dict k) (w : Word) := w=u.p ∨ w=u.q
def Edge (x y : Word) (i : ℕ) := coeff i (corr x y)=1

def Direct (u : Dict k) (x y : Word) (i : ℕ) :=
  0<i ∧ Edge x y i ∧
  ∀ w, Member u w → ∀ l, 0<l → l<i → Edge x w l → Edge w y (i-l) → False

def Cut (u : Dict k) (x y : Word) (n : ℕ) (w : Word) (i : ℕ) :=
  Member u w ∧ i≤n ∧ Direct u x w i ∧ Edge w y (n-i)

theorem Member.len (e : Member u x) : x.length=k+1 := by
  rcases e with rfl|rfl
  · exact u.hp
  · exact u.hq

theorem Edge.read (e : Edge x y i) (hx : Member u x) (hy : Member u y) (le : i≤k) :
    Hit (k+1) (stream x) (stream y) i := (literal_hit hx.len hy.len le).mp e

theorem join (hx : Member u x) (hy : Member u y) (hw : Member u w)
    (a : Edge x w i) (b : Edge w y (n-i)) (ik : i≤n) (nk : n≤k) : Edge x y n := by
  have c := (a.read hx hw (by omega)).chain (b.read hw hy (by omega))
  rw [Nat.add_sub_of_le ik] at c
  exact (literal_hit hx.len hy.len nk).mpr c

-- Two cuts of the same overlap occur in the same length-(m+n) word.
theorem bridge (hx : Member u x) (hy : Member u y) (hw : Member u w) (hz : Member u z)
    (ij : i≤j) (jn : j≤n) (nk : n≤k) (a : Edge x w i) (b : Edge w y (n-i))
    (c : Edge x z j) (d : Edge z y (n-j)) : Edge w z (j-i) := by
  apply (literal_hit hw.len hz.len (by omega : j-i≤k)).mpr
  intro l hl
  by_cases left : j+l<k+1
  · have e := a.read hx hw (by omega) (j-i+l) (by omega)
    rw [show i+(j-i+l)=j+l by omega,c.read hx hz (by omega) l left] at e
    exact e.symm
  have e := b.read hw hy (by omega) (j+l-n) (by omega)
  have f := d.read hz hy (by omega) (j+l-n) (by omega)
  rw [show n-i+(j+l-n)=j-i+l by omega] at e
  rw [show n-j+(j+l-n)=l by omega] at f
  exact e.trans f.symm

theorem zero (hx : Member u x) (hy : Member u y) : Edge x y 0 ↔ x=y := by
  have init := Boundary.OneSided.origin u
  unfold Boundary.OneSided.ClearAt at init
  obtain ⟨aa,bb,cc,dd⟩ := init
  simp only [map_sub,coeff_one,ite_true,sub_eq_zero,a,b,c,d] at aa bb cc dd
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    simp [Edge,aa,bb,cc,dd,u.ne,Ne.symm u.ne]

theorem Cut.notBefore (hx : Member u x) (hy : Member u y) (nk : n≤k)
    (a : Cut u x y n w i) (b : Cut u x y n z j) : j≤i := by
  by_contra! ij
  have e := bridge hx hy a.1 b.1 ij.le b.2.1 nk a.2.2.1.2.1 a.2.2.2 b.2.2.1.2.1 b.2.2.2
  exact b.2.2.1.2.2 w a.1 i a.2.2.1.1 ij a.2.2.1.2.1 e

theorem Cut.unique (hx : Member u x) (hy : Member u y) (nk : n≤k)
    (a : Cut u x y n w i) (b : Cut u x y n z j) : i=j ∧ w=z := by
  have eq := le_antisymm (b.notBefore hx hy nk a) (a.notBefore hx hy nk b)
  have e := bridge hx hy a.1 b.1 eq.le b.2.1 nk a.2.2.1.2.1 a.2.2.2 b.2.2.1.2.1 b.2.2.2
  rw [eq,Nat.sub_self] at e
  exact ⟨eq,(zero a.1 b.1).mp e⟩

theorem factorization (_hx : Member u x) (hy : Member u y) (nk : n≤k)
    (pn : 0<n) (e : Edge x y n) : ∃ i w, Cut u x y n w i := by
  induction n using Nat.strong_induction_on generalizing y with
  | h n ih =>
    by_cases dir : Direct u x y n
    · exact ⟨n,y,hy,le_rfl,dir,by rw [Nat.sub_self]; exact (zero hy hy).mpr rfl⟩
    unfold Direct at dir
    push Not at dir
    obtain ⟨w,hw,l,pl,ln,a,b,_⟩ := dir pn e
    obtain ⟨i,z,hz,il,first,last⟩ := ih l ln hw (by omega) pl a
    refine ⟨i,z,hz,by omega,first,?_⟩
    apply join hz hy hw last _ (by omega) (by omega)
    rwa [show n-i-(l-i)=n-l by omega]

#print axioms factorization
#print axioms Cut.unique
end
end Exchange.Reentry
