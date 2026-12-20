import PeriodChoice
namespace Exchange.Fork
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Avoidance.LongDelay Boundary.TwoEnds
noncomputable section
variable {k h i r j t N : ℕ} (u v : Dict k) {B Y : Series}
set_option maxHeartbeats 1100000


def Early (x : Word) (t : ℕ) : Prop :=
  ∃ j, 0<j ∧ j<t ∧ j+t≤x.length ∧ coeff j (corr x x)=1

def BothEarly (u : Dict k) (t : ℕ) : Prop := Early u.p t ∧ Early u.q t

theorem transfer_word {x y : Word} (hx : x.length=k+1) (hy : y.length=k+1)
    (small : i≤k) (pos : 0<i) (dest : j≤k) (room : i+j≤k+1)
    (first : ∀ r, 0<r → r<i → coeff r (corr x x) ≠ 1)
    (p : coeff i (corr x x)=1) (q : coeff i (corr y y)=1)
    (z : coeff j (corr x x)=1) : coeff j (corr y y)=1 := by
  have a₁ := (literal_hit hx hx small).mp p
  have a₂ := (literal_hit hy hy small).mp q
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases zero : j=0
    · apply (literal_hit hy hy dest).mpr
      rw [zero];intro l _;simp
    rcases lt_trichotomy i j with lt|eq|gt
    · have f := a₁.minus ((literal_hit hx hx dest).mp z) lt.le room
      have g := ih (j-i) (by omega) (by omega) (by omega)
        ((literal_hit hx hx (by omega : j-i≤k)).mpr f)
      have link := a₂.chain ((literal_hit hy hy (by omega : j-i≤k)).mp g)
      rw [Nat.add_sub_cancel' lt.le] at link
      exact (literal_hit hy hy dest).mpr link
    · exact eq ▸ q
    · exact False.elim (first j (by omega) gt z)

theorem traced (cu : Clear u) (cv : Clear v) (small : t<k)
    (lo : Low t (Contrast.S u-Contrast.S v)) (lt : i<t) :
    coeff i (a u)+coeff i (d u) = coeff i (a v)+coeff i (d v) := by
  have e := lo i lt
  rw [map_sub,sub_eq_zero] at e
  rw [← map_add,← map_add,cu i (by omega),cv i (by omega),e]

/-- A word gaining period t cannot have any previous period that fits beside it. -/
theorem new_period {x : Word} (hx : x.length = k+1) (tk : t<k)
    (carry : ∀ i, 0<i → i<t → coeff i (corr x x)=1 → Period v i)
    (no : ¬Period v t) (p : coeff t (corr x x)=1) : ¬Early x t := by
  classical
  intro e
  let r := Nat.find e
  have info : 0<r ∧ r<t ∧ r+t≤x.length ∧ coeff r (corr x x)=1 := Nat.find_spec e
  rw [hx] at info
  obtain ⟨rp,rt,room,step⟩ := info
  have least : ∀ j, 0<j → j<r → coeff j (corr x x) ≠ 1 := by
    intro j jp jr one
    exact Nat.find_min e jr ⟨jp,by omega,by omega,one⟩
  apply no
  rcases carry r rp rt step with f|f
  · exact .inl (transfer_word hx v.hp (by omega) rp tk.le room least step f p)
  · exact .inr (transfer_word hx v.hq (by omega) rp tk.le room least step f p)

/-- The early self digits of two short-period words cannot be covered by one word. -/
theorem two_needed {x : Word} (hx : x.length=k+1)
    (eq : ∀ i, 0<i → i<t → i+t≤k+1 →
      coeff i (corr x x) = coeff i (a v)+coeff i (d v)) :
    ¬ BothEarly v t := by
  classical
  rintro ⟨⟨l,lp,lt,lr,pl⟩,⟨m,mp,mt,mr,pm⟩⟩
  rw [v.hp] at lr
  rw [v.hq] at mr
  have el := eq l lp lt lr
  have em := eq m mp mt mr
  have bl := bounds v.q v.q l
  have bm := bounds v.p v.p m
  have xl := bounds x x l
  have xm := bounds x x m
  unfold a d at el em
  have ex : Early x t := ⟨l,lp,lt,by omega,by omega⟩
  let r := Nat.find ex
  have info : 0<r ∧ r<t ∧ r+t≤x.length ∧ coeff r (corr x x)=1 := Nat.find_spec ex
  rw [hx] at info
  obtain ⟨rp,rt,room,step⟩ := info
  have least : ∀ j, 0<j → j<r → coeff j (corr x x) ≠ 1 := by
    intro j jp jr one
    exact Nat.find_min ex jr ⟨jp,by omega,by omega,one⟩
  have link := eq r rp rt room
  unfold a d at link
  have rp₁ := bounds v.p v.p r
  have rq₁ := bounds v.q v.q r
  by_cases onp : coeff r (corr v.p v.p)=1
  · have := transfer_word hx v.hp (by omega) rp (by omega : m≤k)
      (by omega) least step onp (by omega)
    omega
  · have := transfer_word hx v.hq (by omega) rp (by omega : l≤k)
      (by omega) least step (by omega) (by omega)
    omega

theorem sparse_period (cu : Clear u) (cv : Clear v) (tk : t<k)
    (lo : Low t (Contrast.S u-Contrast.S v))
    (p : Period u t) (q : ¬ Period v t) :
    ¬ BothEarly u t ∧ ¬ BothEarly v t := by
  have carry (i : ℕ) (si : i<t) : Period u i → Period v i := by
    have a₁ := lo i si
    rw [map_sub,sub_eq_zero] at a₁
    rw [sign_period u cu (by omega),sign_period v cv (by omega),a₁]
    exact id
  rcases p with left|right
  · have late := new_period v u.hp tk (fun i _ si e => carry i si (.inl e)) q left
    refine ⟨fun pair => late pair.1,two_needed v u.hq ?_⟩
    intro i ip si ri
    have e : coeff i (a u) ≠ 1 := fun h => late ⟨i,ip,si,by rw [u.hp];omega,h⟩
    have b₁ : 0≤ coeff i (a u) ∧ coeff i (a u)≤1 := bounds u.p u.p i
    have z := traced u v cu cv tk lo si
    rw [show coeff i (a u)=0 by omega,zero_add] at z
    exact z
  · have late := new_period v u.hq tk (fun i _ si e => carry i si (.inr e)) q right
    refine ⟨fun pair => late pair.2,two_needed v u.hp ?_⟩
    intro i ip si ri
    have e : coeff i (d u) ≠ 1 := fun h => late ⟨i,ip,si,by rw [u.hq];omega,h⟩
    have b₁ : 0≤ coeff i (d u) ∧ coeff i (d u)≤1 := bounds u.q u.q i
    have z := traced u v cu cv tk lo si
    rw [show coeff i (d u)=0 by omega,add_zero] at z
    exact z

theorem both_force (hk : 0<k) (pre : Shared u v)
    (test : Test k B Y) (sol : fits u B Y) (lo : Low t B) (nz : coeff t B ≠ 0)
    (early : BothEarly u t ∨ BothEarly v t) : Identical u v := by
  by_contra diff
  obtain ⟨cu,cv⟩ := split_clear u v hk pre diff
  have rel := direction u v hk pre test sol
  have cw : weight u B Y ≠ 0 := by
    intro bad
    have e := rel t
    rw [bad,neg_zero,zero_mul] at e
    exact diff ((all_iff u v hk pre).mpr ((mul_eq_zero.mp e.symm).resolve_right nz))
  obtain ⟨_,_,_,sm,_,_,jump⟩ := identified u v hk pre diff test sol lo nz
  have tk : t < k := by omega
  have low : Low t (Contrast.S u-Contrast.S v) := by
    intro i hi
    have e := rel i
    rw [lo i hi,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr cw)
  have flip := (first_period u v hk pre diff low jump tk).2
  by_cases p : Period u t
  · have no := sparse_period u v cu cv tk low p (flip.mp p)
    exact early.elim no.1 no.2
  · have rev : Low t (Contrast.S v-Contrast.S u) := by
      intro i hi
      have e := low i hi
      rw [map_sub] at e ⊢
      omega
    have no := sparse_period v u cv cu tk rev (by by_contra z;exact p (flip.mpr z)) p
    exact early.elim no.2 no.1

#print axioms sparse_period
#print axioms both_force
#print axioms transfer_word
#print axioms new_period
#print axioms two_needed
end
end Exchange.Fork
