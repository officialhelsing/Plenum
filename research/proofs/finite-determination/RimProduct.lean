import Rim
namespace Rim
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity Avoidance.Single
open Boundary.TwoEnds PowerSeries
noncomputable section
variable {k : ℕ} (u v : Dict k)
set_option maxHeartbeats 1500000

theorem regular (hw : orientation u = 1 ∨ orientation u = -1) : Regular u := by
  apply (det_odd u).mpr
  rw [(capD u).top]
  omega

theorem limits (hu : Regular u) (j : ℕ) : 0 ≤ pop u j ∧ pop u j ≤ 2 := by
  have r := row_bound u u.p (k-j) hu.1
  have s := row_bound u u.q (k-j) hu.1
  have x := bounds u.p u.p (k-j)
  have y := bounds u.p u.q (k-j)
  have z := bounds u.q u.p (k-j)
  have t := bounds u.q u.q (k-j)
  simp only [pop,Pop,a,b,c,d,map_add]
  omega

theorem last_two (hw : orientation u = 1 ∨ orientation u = -1) :
    coeff k (Pop u) = 2 := by
  have e := (capS u).top
  have a₁ := limits u (regular u hw) 0
  have x := bounds u.p u.p k
  have y := bounds u.p u.q k
  have z := bounds u.q u.p k
  have t := bounds u.q u.q k
  simp only [pop,Pop,a,b,c,d,Contrast.S,signedSum,Nat.sub_zero,map_add,map_sub] at a₁ e ⊢
  omega

theorem flat (hu : Regular u) (i : ℕ) (h : coeff i (Pop u) = 0 ∨ coeff i (Pop u) = 2) :
    coeff i (Rows u) = 0 ∧ coeff i (Cols u) = 0 := by
  have r := row_bound u u.p i hu.1
  have s := row_bound u u.q i hu.1
  have t := col_bound u u.p i hu.2
  have w := col_bound u u.q i hu.2
  have x := bounds u.p u.p i
  have y := bounds u.p u.q i
  have z := bounds u.q u.p i
  have l := bounds u.q u.q i
  simp only [Rows,Cols,Pop,a,b,c,d,map_add,map_sub] at h ⊢
  omega

theorem cut (hk : 3 ≤ k) (hw : orientation u = 1 ∨ orientation u = -1)
    (hp : pop u 1 = 0 ∨ pop u 1 = 2) : High (2*k-3) (K u) := by
  have reg := regular u hw
  have one := flat u reg k (.inr (last_two u hw))
  have two := flat u reg (k-1) hp
  obtain ⟨_,x,y,_⟩ := all_high u
  have a₁ : High (k-1+1) (Rows u) := fun n hn => x.shorten one.1 n (by omega)
  have a₂ : High (k-1+1) (Cols u) := fun n hn => y.shorten one.2 n (by omega)
  exact (a₁.shorten two.1).mul (a₂.shorten two.2) (by omega)

theorem vanish (hk : 3 ≤ k) (pre : ∀ n < 4*k, A u n = A v n)
    (hu : rich u) (hv : bare v) (i : ℕ) (li : 3*k-3 ≤ i) (hi : i < 3*k-1) :
    coeff i ((Pop u-Pop v)*(Contrast.S u*Contrast.S v)) = 0 := by
  have r := ((read_cross u v (3*k-1)).mp (fun n hn => pre n (by omega))) i hi
  have au := ((classify u (by omega) hu.1).1 hu.2).1
  have bv := ((classify v (by omega) hv.1).2 hv.2).1
  have aa : High (3*k-3) (K u*Contrast.S v) :=
    (cut u hk hu.1 (.inr au)).mul (all_high v).2.2.2 (by omega)
  have bb : High (3*k-3) (K v*Contrast.S u) :=
    (cut v hk hv.1 (.inl bv)).mul (all_high u).2.2.2 (by omega)
  rw [decompose,map_add,map_sub,aa i li,bb i li,sub_zero,add_zero] at r
  exact r

variable {f g : Series} {i j : ℕ}

theorem top0 (a₁ : High (i+1) f) (a₂ : High (j+1) g) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    coeff (i+j-0) (f*g) =
      coeff i f * coeff j g := by
  let F : Finset (ℕ × ℕ) := {(i,j)}
  have sub : F ⊆ Finset.antidiagonal (i+j-0) := by
    intro z hz
    simp [F] at hz
    rcases hz with rfl
    rw [Finset.mem_antidiagonal]
    rfl
  rw [coeff_mul,← Finset.sum_subset sub]
  · simp [F]
  · rintro ⟨p,q⟩ e ne
    have eq : p+q=i+j-0 := Finset.mem_antidiagonal.mp e
    simp [F] at ne
    by_cases h₁ : i+1 ≤ p
    · simp [a₁ p h₁]
    have h₂ : j+1 ≤ q := by omega
    simp [a₂ q h₂]

theorem top1 (a₁ : High (i+1) f) (a₂ : High (j+1) g) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    coeff (i+j-1) (f*g) =
      coeff i f * coeff (j-1) g + coeff (i-1) f * coeff j g := by
  let F : Finset (ℕ × ℕ) := {(i,(j-1)),((i-1),j)}
  have sub : F ⊆ Finset.antidiagonal (i+j-1) := by
    intro z hz
    simp [F] at hz
    rcases hz with rfl|rfl <;> rw [Finset.mem_antidiagonal] <;> dsimp <;> omega
  rw [coeff_mul,← Finset.sum_subset sub]
  · simp [F,show i ≠ i-1 by omega]
  · rintro ⟨p,q⟩ e ne
    have eq : p+q=i+j-1 := Finset.mem_antidiagonal.mp e
    simp [F] at ne
    by_cases h₁ : i+1 ≤ p
    · simp [a₁ p h₁]
    have h₂ : j+1 ≤ q := by omega
    simp [a₂ q h₂]

theorem top2 (a₁ : High (i+1) f) (a₂ : High (j+1) g) (hi : 2 ≤ i) (hj : 2 ≤ j) :
    coeff (i+j-2) (f*g) =
      coeff i f * coeff (j-2) g + coeff (i-1) f * coeff (j-1) g + coeff (i-2) f * coeff j g := by
  let F : Finset (ℕ × ℕ) := {(i,(j-2)),((i-1),(j-1)),((i-2),j)}
  have sub : F ⊆ Finset.antidiagonal (i+j-2) := by
    intro z hz
    simp [F] at hz
    rcases hz with rfl|rfl|rfl <;> rw [Finset.mem_antidiagonal] <;> dsimp <;> omega
  rw [coeff_mul,← Finset.sum_subset sub]
  · simp [F,show i ≠ i-1 by omega,show i ≠ i-2 by omega,show i-1 ≠ i-2 by omega]; ring
  · rintro ⟨p,q⟩ e ne
    have eq : p+q=i+j-2 := Finset.mem_antidiagonal.mp e
    simp [F] at ne
    by_cases h₁ : i+1 ≤ p
    · simp [a₁ p h₁]
    have h₂ : j+1 ≤ q := by omega
    simp [a₂ q h₂]

#print axioms vanish
end
end Rim
