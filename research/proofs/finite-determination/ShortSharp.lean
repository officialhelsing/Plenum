import ContrastCutoff
import SplitSharp

namespace Avoidance.Contrast
open Avoidance.Words Avoidance.Overlap Avoidance.LongDelay Avoidance.OpenPair PowerSeries
noncomputable section

/-- For width k+1, no positive shift smaller than 2k/3 makes
    a suffix-prefix match in either direction, including self matches. -/
def Short {k : ℕ} (u : Dict k) : Prop :=
  ∀ i : ℕ, 0 < i → 3*i < 2*k →
    ¬ u.p.drop i <+: u.p ∧ ¬ u.p.drop i <+: u.q ∧
    ¬ u.q.drop i <+: u.p ∧ ¬ u.q.drop i <+: u.q

def r (k : ℕ) := (2*k+2)/3

variable {k : ℕ} (u v : Dict k)
theorem short_iff : Short u ↔
    Low (r k) (a u - 1) ∧ Low (r k) (b u) ∧
    Low (r k) (c u) ∧ Low (r k) (d u - 1) := by
  have neq₁ : ¬ u.p <+: u.q := fun h => u.ne (h.eq_of_length (u.hp.trans u.hq.symm))
  have neq₂ : ¬ u.q <+: u.p := fun h => u.ne (h.eq_of_length (u.hq.trans u.hp.symm)).symm
  have z (i : ℕ) (hi : i < r k) : i < u.p.length ∧ i < u.q.length := by
    rw [u.hp,u.hq]
    unfold r at hi
    omega
  constructor
  · intro short
    have point (i : ℕ) (hi : i < r k) :
        coeff i (a u - 1) = 0 ∧ coeff i (b u) = 0 ∧
        coeff i (c u) = 0 ∧ coeff i (d u - 1) = 0 := by
      obtain ⟨ip,iq⟩ := z i hi
      by_cases zero : i=0
      · subst i
        simp only [a,b,c,d,map_sub,corr_digit,coeff_one]
        simp [ip,iq,neq₁,neq₂]
      · obtain ⟨pp,pq,qp,qq⟩ := short i (by omega) (by unfold r at hi; omega)
        simp only [a,b,c,d,map_sub,corr_digit,coeff_one]
        simp [pp,pq,qp,qq,zero]
    exact ⟨fun i h => (point i h).1,fun i h => (point i h).2.1,
      fun i h => (point i h).2.2.1,fun i h => (point i h).2.2.2⟩
  · rintro ⟨aa,bb,cc,dd⟩ i pos small
    have hi : i < r k := by unfold r; omega
    obtain ⟨ip,iq⟩ := z i hi
    have all := And.intro (aa i hi) (And.intro (bb i hi) (And.intro (cc i hi) (dd i hi)))
    simp only [a,b,c,d,map_sub,corr_digit,coeff_one] at all
    simpa [ip,iq,Nat.ne_of_gt pos] using all

theorem K_low (short : Short u) : Low (r k+r k) (K u) := by
  obtain ⟨x,y,z,w⟩ := (short_iff u).mp short
  have row : Low (r k) (Rows u) := by
    rw [show Rows u = (a u-1+b u)-(c u+(d u-1)) by unfold Rows; ring]
    exact (low_add x y).sub (low_add z w)
  have col : Low (r k) (Cols u) := by
    rw [show Cols u = (a u-1+c u)-(b u+(d u-1)) by unfold Cols; ring]
    exact (low_add x z).sub (low_add y w)
  exact row.mul col

theorem S_low (short : Short u) : Low (r k) (S u - 2) := by
  obtain ⟨x,y,z,w⟩ := (short_iff u).mp short
  rw [show S u - 2 = (a u-1)+(d u-1)-(b u+c u) by
    unfold S signedSum a b c d; ring]
  exact (low_add x w).sub (low_add y z)

theorem short_cutoff (hk : 1 ≤ k) (hu : Short u) (hv : Short v)
    (agree : ∀ n < 4*k, A u n = A v n) : ∀ n, A u n = A v n := by
  have two : k+1 ≤ r k + r k := by unfold r; omega
  have three : 2*k ≤ r k + r k + r k := by unfold r; omega
  have h : Low (r k) (S u - S v) := by
    rw [show S u - S v = (S u - 2) - (S v - 2) by ring]
    exact (S_low u hu).sub (S_low v hv)
  exact contrast_cutoff u v hk (low_le (K_low u hu) two) (low_le (K_low v hv) two)
    (low_le ((K_low v hv).mul h) three) agree

/- Recorded identities for the extremizers from LongDelay.lean. In that
   edition they are private. We reuse the run lemmas from SplitSharp. -/
private theorem A_rows (k : Nat) :
    corr (A₁ k) (A₁ k) = 1+Z^(k+3) ∧ corr (A₁ k) (A₂ k) = Z^(k+2) ∧
    corr (A₂ k) (A₁ k) = 0 ∧ corr (A₂ k) (A₂ k) = 1+Z^(k+3) := by
  have aa := corr_same (k+1) false [false]
  have ab := corr_opposite (k+2) false [true,false] (List.replicate (k+1) false ++ [true,true])
  have ba := corr_shorter (k+1) (k+2) (by omega) false [true] [true,false]
  have bb := corr_opposite (k+1) false [true,true] (List.replicate (k+1) false ++ [true,true])
  change corr (A₁ k) (A₁ k) = 1 + Z^(k+2) * corr [true,false] (A₁ k) at aa
  change corr (A₁ k) (A₂ k) = Z^(k+2) * corr [true,false] (A₂ k) at ab
  change corr (List.replicate (k+1) false ++ [true,true]) (A₁ k) =
    Z^(k+1) * corr [true,true] (A₁ k) at ba
  change corr (List.replicate (k+1) false ++ [true,true]) (A₂ k) =
    Z^(k+1) * corr [true,true] (A₂ k) at bb
  have aab : corr [true,false] (A₁ k) = Z := by
    simp [corr,Avoidance.Overlap.C,flag,indicator,A₁,List.replicate_succ]
  have abb : corr [true,false] (A₂ k) = 1 := by
    simp [corr,Avoidance.Overlap.C,flag,indicator,A₂,List.replicate_succ]
  have bab : corr [true,true] (A₁ k) = 0 := by
    simp [corr,Avoidance.Overlap.C,flag,indicator,A₁,List.replicate_succ]
  have bbb : corr [true,true] (A₂ k) = Z := by
    simp [corr,Avoidance.Overlap.C,flag,indicator,A₂,List.replicate_succ]
  refine ⟨?_,by rw [ab,abb,mul_one],?_,?_⟩
  · rw [aa,aab,pow_succ Z (k+2)]
  · change Avoidance.Overlap.C (A₂ k) (A₁ k) + Z * corr _ _ = 0
    have h : Avoidance.Overlap.C (A₂ k) (A₁ k) = 0 :=
      c_false (by simp [A₁,A₂,List.replicate_succ])
    rw [h, ba, bab]; ring
  · change Avoidance.Overlap.C (A₂ k) (A₂ k) + Z * corr _ _ = _
    rw [c_true (List.prefix_refl _),bb,bbb,pow_succ Z (k+2),pow_succ Z (k+1)]
    ring

private theorem B_rows (k : Nat) :
    corr (B₁ k) (B₁ k) = 1 ∧ corr (B₁ k) (B₂ k) = Z^(k+3) ∧
    corr (B₂ k) (B₁ k) = Z^(k+2)+Z^(k+3) ∧ corr (B₂ k) (B₂ k) = 1 := by
  have aa := corr_same (k+2) false []
  have bb := corr_same (k+1) true [false]
  change corr (B₁ k) (B₁ k) = 1 + Z^(k+3) * corr [true] (B₁ k) at aa
  change corr (B₂ k) (B₂ k) = 1 + Z^(k+2) * corr [false,false] (B₂ k) at bb
  have ab : corr (B₁ k) (B₂ k) = Z^(k+3) * corr [true] (B₂ k) := by
    unfold B₁ B₂
    exact corr_opposite _ false _ (List.replicate (k+1) true ++ [false,false])
  have ba : corr (B₂ k) (B₁ k) = Z^(k+2) * corr [false,false] (B₁ k) := by
    unfold B₁ B₂
    exact corr_opposite _ true _ (List.replicate (k+2) false ++ [true])
  have h₁ : corr [true] (B₁ k) = 0 := by
    simp [corr,Avoidance.Overlap.C,flag,indicator,B₁,List.replicate_succ]
  have h₂ : corr [true] (B₂ k) = 1 := by
    simp [corr,Avoidance.Overlap.C,flag,indicator,B₂,List.replicate_succ]
  have h₃ : corr [false,false] (B₁ k) = 1+Z := by
    simp [corr,Avoidance.Overlap.C,flag,indicator,B₁,List.replicate_succ]
  have h₄ : corr [false,false] (B₂ k) = 0 := by
    simp [corr,Avoidance.Overlap.C,flag,indicator,B₂,List.replicate_succ]
  rw [aa,ab,ba,bb,h₁,h₂,h₃,h₄,pow_succ Z (k+2)]
  simp [mul_add]


def firstDict (j : ℕ) : Dict (j+3) :=
  ⟨A₁ j,A₂ j,by simp [A₁],by simp [A₂],by simp [A₁,A₂,List.replicate_succ]⟩

def secondDict (j : ℕ) : Dict (j+3) :=
  ⟨B₁ j,B₂ j,by simp [B₁],by simp [B₂],by simp [B₁,B₂,List.replicate_succ]⟩

theorem witness_short (j : ℕ) :
    Short (firstDict j) ∧ Short (secondDict j) := by
  obtain ⟨aa,ab,ba,bb⟩ := A_rows j
  obtain ⟨cc,cd,dc,dd⟩ := B_rows j
  have l₂ : Low (r (j+3)) (Z^(j+2)) := by
    intro i hi
    unfold r at hi
    rw [coeff_X_pow,if_neg (by omega)]
  have l₃ : Low (r (j+3)) (Z^(j+3)) := by
    intro i hi
    unfold r at hi
    rw [coeff_X_pow,if_neg (by omega)]
  have z : Low (r (j+3)) 0 := fun i _ => map_zero _
  rw [short_iff,short_iff]
  simp only [firstDict,secondDict,a,b,c,d,aa,ab,ba,bb,cc,cd,dc,dd,
    add_sub_cancel_left,sub_self]
  exact ⟨⟨l₃,l₂,z,l₃⟩,⟨z,l₃,low_add l₂ l₃,z⟩⟩

/-- Width m=j+4. In the full short-overlap class 4m-5 is necessary
    and sufficient. The same lower witness has maximum overlap two. -/
theorem sharp_short (j : ℕ) :
    (∀ u v : Dict (j+3), Short u → Short v →
      (∀ n ≤ 4*j+11, A u n = A v n) → ∀ n, A u n = A v n) ∧
    (∃ u v : Dict (j+3), Short u ∧ Short v ∧
      (∀ n < 4*j+11, A u n = A v n) ∧ A v (4*j+11) = A u (4*j+11) + 1) := by
  constructor
  · intro u v hu hv h
    exact short_cutoff u v (by omega) hu hv fun n hn => h n (by omega)
  · exact ⟨firstDict j,secondDict j,(witness_short j).1,(witness_short j).2,first_divergence j⟩

#print axioms short_iff
#print axioms short_cutoff
#print axioms sharp_short
end
end Avoidance.Contrast
