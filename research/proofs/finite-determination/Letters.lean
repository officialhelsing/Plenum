import Windows
import FirstFork
namespace Exchange
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single
noncomputable section
variable {k h i r j : ℕ}
set_option maxHeartbeats 900000

/- The following three lemmas are copied from the earlier Strict.lean
   so that this proof has no dependency on the modulus-five test. -/
private theorem digit {p q : Word} (hp : p.length = k+1) (hq : q.length = k+1)
    (matchi : coeff i (corr p q) = 1) (j : ℕ) (hj : i+j ≤ k) :
    p[i+j]'(by omega) = q[j]'(by omega) := by
  have e := read_match matchi
  have t := congrArg (fun l : Word => l[j]?) e
  simp only [List.getElem?_drop,List.getElem?_take, show j < p.length-i by omega,
    if_true,List.getElem?_eq_getElem (show i+j < p.length by omega),
    List.getElem?_eq_getElem (show j < q.length by omega),Option.some.injEq] at t
  exact t

private theorem build {p q : Word} (hp : p.length = k+1) (hq : q.length = k+1)
    (hi : i ≤ k) (f : ∀ j, ∀ hj : i+j ≤ k, p[i+j]'(by omega) = q[j]'(by omega)) :
    coeff i (corr p q) = 1 := by
  rw [corr_digit,if_pos]
  refine ⟨by omega,?_⟩
  rw [List.prefix_iff_eq_take,List.length_drop]
  apply List.ext_getElem
  · simp only [List.length_drop,List.length_take]; omega
  · intro j a b
    rw [List.getElem_drop,List.getElem_take]
    apply f
    rw [List.length_drop] at a
    omega

/-- A simultaneous period permits removing the period from a shift,
provided the remaining overlap contains at least one period. -/
theorem shorten {p q : Word} (hp : p.length = k+1) (hq : q.length = k+1)
    (pi : coeff i (corr p p) = 1) (qi : coeff i (corr q q) = 1)
    (ih : i ≤ h) (room : i+h ≤ k+1) :
    coeff h (corr p q) = coeff (h-i) (corr p q) := by
  by_cases pos : k < h
  · have z : i = 0 := by omega
    rw [z,Nat.sub_zero]
  have down (e : coeff h (corr p q) = 1) : coeff (h-i) (corr p q) = 1 := by
    apply build hp hq (by omega)
    intro j hj
    by_cases a : h+j ≤ k
    · have u := digit hp hp pi (h-i+j) (by omega)
      simp only [show i+(h-i+j)=h+j by omega] at u
      exact u.symm.trans (digit hp hq e j a)
    · have u := digit hq hq qi (j-i) (by omega)
      have v := digit hp hq e (j-i) (by omega)
      simp only [show i+(j-i)=j by omega] at u
      simp only [show h+(j-i)=h-i+j by omega] at v
      exact v.trans u.symm
  have up (e : coeff (h-i) (corr p q) = 1) : coeff h (corr p q) = 1 := by
    apply build hp hq (by omega)
    intro j hj
    have t := digit hp hp pi (h-i+j) (by omega)
    simp only [show i+(h-i+j)=h+j by omega] at t
    exact t.trans (digit hp hq e j (by omega))
  have x := bounds p q h
  have y := bounds p q (h-i)
  omega


def stream (p : Word) (j : ℕ) := p[j]?

theorem literal_hit {p q : Word} (hp : p.length = k+1) (hq : q.length = k+1) (hi : i ≤ k) :
    coeff i (corr p q) = 1 ↔ Hit (k+1) (stream p) (stream q) i := by
  constructor
  · intro e j hj
    simp only [stream, List.getElem?_eq_getElem (show i+j<p.length by omega),
      List.getElem?_eq_getElem (show j<q.length by omega),digit hp hq e j (by omega)]
  · intro e
    apply build hp hq hi
    intro j hj
    have t := e j (by omega)
    simpa only [stream,List.getElem?_eq_getElem (show i+j<p.length by omega),
      List.getElem?_eq_getElem (show j<q.length by omega),Option.some.injEq] using t

variable (u : Dict k)

theorem earlier_ban (f : First u h) (room : h+h < k) (pos : 0 < i) (sm : i < h)
    (p : coeff i (a u) = 1) (q : coeff i (d u) = 1) : False := by
  have s := f.2
  apply f.1 (h-i) (by omega)
  unfold a at p
  unfold d at q
  simp only [Pop,a,b,c,d,map_add] at s ⊢
  rw [shorten u.hp u.hp p p sm.le (by omega), shorten u.hp u.hq p q sm.le (by omega),
    shorten u.hq u.hp q p sm.le (by omega), shorten u.hq u.hq q q sm.le (by omega)] at s
  exact s

theorem earlier (f : First u h) (room : h+h < k) (pos : 0 < i) (sm : i < h) :
    coeff i (a u) = 0 ∧ coeff i (d u) = 0 ∧ coeff i (b u) = coeff i (c u) ∧
      coeff i (Contrast.S u) = -coeff i (Pop u) ∧
      (coeff i (Pop u) ≠ 0 → coeff i (b u) = 1 ∧ coeff i (c u) = 1) := by
  obtain ⟨x,y,_,_⟩ := first_digits u f
  have l := x i sm
  have m := y i sm
  have z := earlier_ban u f room pos sm
  have aa := bounds u.p u.p i
  have ab := bounds u.p u.q i
  simp only [Rows,Cols,Pop,Contrast.S,signedSum,a,b,c,d,map_sub,map_add] at l m z ⊢
  have neg : coeff i (corr u.p u.p) ≠ 1 := fun yes => z yes (by omega)
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro nz
  constructor <;> omega

private theorem liftPeriods {X Y : ℕ → Option Bool} (xy : Hit (k+1) X Y i)
    (x : Hit (k+1-i) X X j) (y : Hit (k+1-i) Y Y j) (space : i+i+j ≤ k+1) :
    Hit (k+1) X X j := by
  intro t ht
  by_cases lo : j+t<k+1-i
  · exact x t lo
  have a := xy (t-i) (by omega)
  rw [show i+(t-i)=t by omega] at a
  rw [show j+t=i+(j+(t-i)) by omega,xy _ (by omega),y _ (by omega)]
  exact a.symm

theorem coupling (f : First u (i+r)) (room : i+r+(i+r)<k) (pos : 0<i) (rp : 0<r)
    (nz : coeff i (Pop u) ≠ 0) :
    Linked (stream u.p) (stream u.q) (k+1) (k+1-i) i r := by
  obtain ⟨b₁,c₁⟩ := (earlier u f room pos (show i<i+r by omega)).2.2.2.2 nz
  have xy := (literal_hit u.hp u.hq (by omega : i ≤ k)).mp b₁
  have yx := (literal_hit u.hq u.hp (by omega : i ≤ k)).mp c₁
  have ban (t : ℕ) (pt : 0<t) (st : t<i+r)
      (a₁ : Hit (k+1) (stream u.p) (stream u.p) t)
      (d₁ : Hit (k+1) (stream u.q) (stream u.q) t) : False :=
    earlier_ban u f room pt st ((literal_hit u.hp u.hp (by omega)).mpr a₁)
      ((literal_hit u.hq u.hq (by omega)).mpr d₁)
  have early (t : ℕ) (pt : 0<t) (st : t<r) :
      ¬ Hit (k+1-i) (stream u.p) (stream u.p) t ∧
      ¬ Hit (k+1-i) (stream u.q) (stream u.q) t := by
    have tw (X Y : ℕ → Option Bool) (w : Hit (k+1) X Y i) :
        Hit (k+1) X Y (i+t) ↔ Hit (k+1-i) Y Y t := by
      constructor
      · intro g j hj
        rw [← w (t+j) (by omega),← Nat.add_assoc]
        exact g j (by omega)
      · intro g j hj
        rw [Nat.add_assoc,w _ (by omega),g _ (by omega)]
    have eq := (earlier u f room (i:=i+t) (by omega) (by omega)).2.2.1
    have same : Hit (k+1-i) (stream u.p) (stream u.p) t ↔
        Hit (k+1-i) (stream u.q) (stream u.q) t := by
      unfold b c at eq
      rw [← tw _ _ yx,← tw _ _ xy,← literal_hit u.hq u.hp (by omega),
        ← literal_hit u.hp u.hq (by omega),eq]
    have no (a₁ : Hit (k+1-i) (stream u.p) (stream u.p) t) : False := by
      have d₁ := same.mp a₁
      exact ban t pt (by omega) (liftPeriods xy a₁ d₁ (by omega))
        (liftPeriods yx d₁ a₁ (by omega))
    exact ⟨no,fun d₁ => no (same.mpr d₁)⟩
  exact ⟨by omega,pos,rp,xy,yx,ban,fun t p s => (early t p s).1,
    fun t p s => (early t p s).2⟩

#print axioms earlier
#print axioms coupling
end
end Exchange

