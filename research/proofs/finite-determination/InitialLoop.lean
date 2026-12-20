import FirstReturn
import PrefixParity

namespace Exchange.Reentry.Initial
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast PowerSeries
open scoped Classical
noncomputable section
variable {k h i t : ℕ} {u v : Dict k} {x y : Word}
set_option maxHeartbeats 2200000

/-- The only permitted positive link before t is the forward link at h. -/
def Strip (v : Dict k) (h t : ℕ) : Prop :=
  ∀ a b, Member v a → Member v b → ∀ j, 0<j → j<t →
    Edge a b j → j=h ∧ a=v.p ∧ b=v.q

def G (h t : ℕ) : Series :=
  PowerSeries.mk fun i => if i<t ∧ h ∣ i then 1 else 0

theorem only_loop (_hk : 3≤k) (ph : 0<h) (ht : h<t) (tk : t≤k)
    (qu : Quiet u h) (self : Edge u.p u.p h) (sv : Strip v h t)
    (pre : ∀ n<4*k, A u n=A v n)
    (hx : Member u x) (hy : Member u y) (lt : i<t) (b : Direct u x y i) :
    i=h ∧ x=u.p ∧ y=u.p := by
  have qv : Quiet v h := by
    intro a c ma mc j pos small e
    exact (ne_of_lt small) (sv a c ma mc _ pos (by omega) e).1
  have p := b.1
  have equal := (read_beyond qu qv (l:=k+1) (by omega)).mp
    (fun n hn => pre n (by omega)) i (by omega)
  rw [statistic,statistic,map_sub,map_sub,lowDebt u i (by omega),
    lowDebt v i (by omega),sub_zero,sub_zero] at equal
  have cap : coeff i (total v) ≤ if i=h then 1 else 0 := by
    have test (a c : Word) (ma : Member v a) (mc : Member v c)
        (e : Direct v a c i) := sv a c ma mc i p lt e.2.1
    have pp : Member v v.p := .inl rfl
    have qq : Member v v.q := .inr rfl
    have na : ¬Direct v v.p v.p i := fun e => v.ne (test _ _ pp pp e).2.2
    have nc : ¬Direct v v.q v.p i := fun e => v.ne (test _ _ qq pp e).2.2
    have nd : ¬Direct v v.q v.q i := fun e => v.ne (test _ _ qq qq e).2.1.symm
    simp only [total,directSeries,map_add,coeff_mk,if_neg na,if_neg nc,if_neg nd]
    by_cases c : Direct v v.p v.q i
    · rw [if_pos c,if_pos (test _ _ pp qq c).1];omega
    rw [if_neg c];split <;> omega
  have hd : Direct u u.p u.p h := by
    refine ⟨ph,self,?_⟩
    intro w hw j pj small e _
    exact qu u.p w (.inl rfl) hw j pj small e
  rw [←equal] at cap
  simp only [total,directSeries,map_add,coeff_mk] at cap
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · rw [if_pos b] at cap
    exact ⟨by split_ifs at cap <;> omega,rfl,rfl⟩
  all_goals
    rw [if_pos b] at cap
    have e : i=h := by split_ifs at cap <;> omega
    subst i
    rw [if_pos hd] at cap
    split_ifs at cap <;> omega

theorem repeat_only
    (only : ∀ {i a b}, Member u a → Member u b → i<t → Direct u a b i →
      i=h ∧ a=u.p ∧ b=u.p)
    (hx : Member u x) (hy : Member u y) (tk : t≤k)
    (pos : 0<i) (lt : i<t) (edge : Edge x y i) :
    h ∣ i ∧ x=u.p ∧ y=u.p := by
  induction i using Nat.strong_induction_on generalizing x with
  | h i ih =>
    obtain ⟨j,w,hw,ji,d,b⟩ := factorization hx hy (by omega) pos edge
    obtain ⟨eq,s,e⟩ := only hx hw (by omega) d
    by_cases same : j=i
    · rw [show i-j=0 by omega] at b
      exact ⟨by rw [←same,eq],s,((zero hw hy).mp b).symm.trans e⟩
    have pj := d.1
    obtain ⟨div,_,last⟩ := ih (i-j) (by omega) hw (by omega) (by omega) b
    have sum := dvd_add (show h ∣ j by rw [eq]) div
    rw [Nat.add_sub_of_le ji] at sum
    exact ⟨sum,s,last⟩

theorem low_matrix (hk : 3≤k) (ph : 0<h) (ht : h<t) (tk : t≤k)
    (qu : Quiet u h) (self : Edge u.p u.p h) (sv : Strip v h t)
    (pre : ∀ n<4*k, A u n=A v n) :
    Low t (Det u-G h t) ∧ Low t (Contrast.S u-(1+G h t)) := by
  have edge {j : ℕ} {a b : Word} (ha : Member u a) (hb : Member u b)
      (p : 0<j) (l : j<t) (e : Edge a b j) :=
    repeat_only (fun ax bx ii d => only_loop hk ph ht tk qu self sv pre ax bx ii d)
      ha hb tk p l e
  have pp : Member u u.p := .inl rfl
  have qq : Member u u.q := .inr rfl
  have digit (a b : Word) (j : ℕ) :
      coeff j (corr a b)=if Edge a b j then 1 else 0 := by
    unfold Edge
    rw [corr_digit]
    split <;> simp
  have aa : Low t (corr u.p u.p-G h t) := by
    intro j l
    have eq : Edge u.p u.p j ↔ j<t ∧ h ∣ j := by
      constructor
      · intro e
        by_cases a : j=0
        · exact ⟨l,by rw [a];exact dvd_zero _⟩
        exact ⟨l,(edge pp pp (by omega) l e).1⟩
      exact fun e => Return.power pp self e.2 (by omega)
    rw [map_sub,digit,eq,G,coeff_mk]
    split_ifs <;> omega
  have base (a b : Word) (ha : Member u a) (hb : Member u b)
      (ne : a≠u.p ∨ b≠u.p) :
      Low t (corr a b-(if a=b then 1 else 0)) := by
    intro j l
    rw [map_sub,digit]
    by_cases z : j=0
    · subst j
      rw [zero ha hb]
      split <;> simp
    have no : ¬Edge a b j := by
      intro e
      have s := edge ha hb (by omega) l e
      exact ne.elim (fun a => a s.2.1) (fun b => b s.2.2)
    rw [if_neg no]
    split <;> simp [coeff_one,z]
  have ab := base _ _ pp qq (.inr (Ne.symm u.ne))
  have ba := base _ _ qq pp (.inl (Ne.symm u.ne))
  have bb := base _ _ qq qq (.inl (Ne.symm u.ne))
  simp only [u.ne,Ne.symm u.ne,if_false,if_true,sub_zero] at ab ba bb
  constructor
  · convert (low_add (aa.right (corr u.q u.q)) (bb.right (G h t))).sub
      (ab.right (corr u.q u.p)) using 1
    unfold Det determinant
    ring
  · convert ((low_add aa bb).sub ab).sub ba using 1
    unfold Contrast.S signedSum
    ring

/-- A certificate for the cross-link side suffices without a profile hypothesis
    on the loop side. Bit a of the certificate is coefficient 3*k-a of w. -/
theorem no_split (hk : 3≤k) (ph : 0<h) (ht : h<t) (tk : t≤k)
    (qu : Quiet u h) (self : Edge u.p u.p h) (sv : Strip v h t)
    (pre : ∀ n<4*k, A u n=A v n) (w : Series)
    (ds : ∀ i, t≤i → i<2*k+1 → (2:ℤ) ∣ coeff (3*k-i) (Contrast.S v*w))
    (sd : ∀ i, t≤i → i<k → (2:ℤ) ∣ coeff (3*k-i) (Det v*w))
    (bad : ¬(2:ℤ) ∣ (coeff (3*k) (G h t*(Contrast.S v*w)-
      (1+G h t)*(Det v*w))-coeff 1 w)) :
    ∀ n, A u n=A v n := by
  obtain ⟨df,sg⟩ := low_matrix hk ph ht tk qu self sv pre
  have gh (i : ℕ) (hi : k≤i) : coeff i (G h t)=0 := by
    rw [G,coeff_mk,if_neg (by omega)]
  refine Avoidance.UnitTotals.Prefix.prefix_forces_equality u v hk pre df sg
    (fun i hi => gh i (by omega)) ?_ w ds sd bad
  intro i hi
  rw [map_add,gh i hi,coeff_one,if_neg (by omega),zero_add]

#print axioms low_matrix
#print axioms no_split
end
end Exchange.Reentry.Initial
