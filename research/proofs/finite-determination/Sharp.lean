import TwoShifts

namespace Boundary.Sharp
open Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Boundary.OneSided PowerSeries
noncomputable section
variable {k : ℕ} (u v : Dict k)

/-- Shifts are measured from the first position. Allow either self-match. -/
def Hit (i : ℕ) : Prop :=
  0 < i ∧ i ≤ k ∧ (u.p.drop i <+: u.p ∨ u.p.drop i <+: u.q ∨
    u.q.drop i <+: u.p ∨ u.q.drop i <+: u.q)

def Risk : Prop :=
  (∃ i, Hit u i ∧ 2*i ≤ k) ∨
  (∃ i j, Hit u i ∧ Hit u j ∧ i < j ∧ 2*i+j < 2*k)

theorem miss_iff (i : ℕ) : ¬Hit u i ↔ ClearAt u i := by
  by_cases zero : i = 0
  · subst i
    exact iff_of_true (by simp [Hit]) (origin u)
  by_cases inside : i ≤ k
  · have pos : 0 < i := by omega
    have hp : i < u.p.length := by rw [u.hp]; omega
    have hq : i < u.q.length := by rw [u.hq]; omega
    simp only [ClearAt,a,b,c,d,map_sub,corr_digit,coeff_one]
    simp [Hit,zero,inside,pos,hp,hq]
  · have hp : ¬i < u.p.length := by rw [u.hp]; omega
    have hq : ¬i < u.q.length := by rw [u.hq]; omega
    simp only [ClearAt,a,b,c,d,map_sub,corr_digit,coeff_one]
    simp [Hit,zero,inside,hp,hq]

theorem short_safe (h : Short u) : ¬Risk u := by
  have bound (i : ℕ) (hi : Hit u i) : 2*k ≤ 3*i := by
    by_contra! bad
    obtain ⟨p,q,o⟩ := hi
    obtain ⟨aa,bb,cc,dd⟩ := h i p bad
    exact o.elim aa (fun z => z.elim bb (fun y => y.elim cc dd))
  rintro (⟨i,hi,f⟩ | ⟨i,j,hi,_,ij,f⟩)
  · have := bound i hi
    have := hi.1
    omega
  · have := bound i hi
    omega

theorem safe_cutoff (hk : 3 ≤ k) (safe : ¬Risk u)
    (agree : ∀ n < 4*k, A u n = A v n) : ∀ n, A u n = A v n := by
  by_cases early : ∃ t, Hit u t ∧ 3*t < 2*k
  · obtain ⟨t,ht,h⟩ := early
    have room : k+1 ≤ t+t := by
      by_contra! no
      exact safe (Or.inl ⟨t,ht,by omega⟩)
    apply Boundary.TwoShifts.cutoff u v (t:=t) (j:=2*k-2*t)
      (by omega) (by omega) room (by omega) _ (by omega) agree
    intro i hi ne
    apply (miss_iff u i).mp
    intro hit
    rcases lt_or_gt_of_ne ne with sm|bg
    · exact safe (Or.inr ⟨i,t,hit,ht,sm,by omega⟩)
    · exact safe (Or.inr ⟨t,i,ht,hit,bg,by omega⟩)
  · have h : Short u := by
      intro i pos small
      have no : ¬Hit u i := fun e => early ⟨i,e,small⟩
      have hle : i ≤ k := by omega
      simpa [Hit,pos,hle] using no
    exact Boundary.OneSided.cutoff u v (by omega) h agree

/-- A sharp bound with a condition on just one of the two dictionaries.
    At width m=j+4 the last test index is 4m−5=4j+11. -/
theorem sharp (j : ℕ) :
    (∀ u v : Dict (j+3), (¬Risk u ∨ ¬Risk v) →
      (∀ n ≤ 4*j+11, A u n = A v n) → ∀ n, A u n = A v n) ∧
    (∃ u v : Dict (j+3), ¬Risk u ∧ ¬Risk v ∧
      (∀ n < 4*j+11, A u n = A v n) ∧ A v (4*j+11) = A u (4*j+11) + 1) := by
  constructor
  · intro x y safe a
    rcases safe with hx|hy
    · exact safe_cutoff x y (by omega) hx fun i hi => a i (by omega)
    · exact fun n => (safe_cutoff y x (by omega) hy
        (fun i hi => (a i (by omega)).symm) n).symm
  · obtain ⟨x,y,hx,hy,w⟩ := (sharp_short j).2
    exact ⟨x,y,short_safe x hx,short_safe y hy,w⟩

#print axioms miss_iff
#print axioms short_safe
#print axioms safe_cutoff
#print axioms sharp
end
end Boundary.Sharp

