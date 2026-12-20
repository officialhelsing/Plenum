import OneSided
import Profile

namespace Boundary.TwoShifts
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast PowerSeries Boundary.OneSided
noncomputable section
variable {k : ℕ} (u v : Dict k)

/-- A pointwise digit identity, not the product of series. -/
theorem digit (i : ℕ) :
    coeff i (Rows u) * coeff i (Cols u) =
      (2 - coeff i (Pop u)) * coeff i (S u) := by
  simp only [Rows,Cols,Pop,Avoidance.Contrast.S,signedSum,a,b,c,d,map_sub,map_add]
  rcases bit u.p u.p i with x|x <;> rcases bit u.p u.q i with y|y <;>
    rcases bit u.q u.p i with z|z <;> rcases bit u.q u.q i with w|w <;>
    rw [x,y,z,w] <;> decide

theorem vanish {i : ℕ} (h : ClearAt u i) :
    coeff i (Rows u) = 0 ∧ coeff i (Cols u) = 0 ∧
    coeff i (S u) = coeff i 1 + coeff i 1 := by
  obtain ⟨aa,bb,cc,dd⟩ := h
  simp only [map_sub] at aa dd
  rw [show S u = a u + d u - b u - c u by rfl]
  simp only [Rows,Cols,map_add,map_sub]
  omega

theorem same_clear (pop : Pop u = Pop v) (i : ℕ) (hu : ClearAt u i) :
    ClearAt v i := by
  by_cases z : i = 0
  · subst i; exact origin v
  obtain ⟨aa,bb,cc,dd⟩ := hu
  have eq := congrArg (coeff (R:=ℤ) i) pop
  simp only [Pop,map_add] at eq
  simp only [map_sub,coeff_one,z,if_false] at aa dd
  have a' : 0 ≤ coeff i (a v) := by rcases bit v.p v.p i with e|e <;> simp [a,e]
  have b' : 0 ≤ coeff i (b v) := by rcases bit v.p v.q i with e|e <;> simp [b,e]
  have c' : 0 ≤ coeff i (c v) := by rcases bit v.q v.p i with e|e <;> simp [c,e]
  have d' : 0 ≤ coeff i (d v) := by rcases bit v.q v.q i with e|e <;> simp [d,e]
  simp only [ClearAt,map_sub,coeff_one,z,if_false]
  omega

/-- One of the three factors must vanish at the first possible shift t. -/
theorem cancel_front {t : ℕ} (pos : 1 ≤ t) (pop : Pop u = Pop v)
    (pre : ∀ i < t, ClearAt u i) (lo : Low (t+t+1) (R u v)) :
    coeff t (Rows v) = 0 ∨ coeff t (Cols v) = 0 ∨ coeff t (S u-S v) = 0 := by
  have pre' : ∀ i < t, ClearAt v i := fun i hi => same_clear u v pop i (pre i hi)
  have sd : Low t (S u - S v) := by
    intro i hi
    rw [map_sub,(vanish u (pre i hi)).2.2,(vanish v (pre' i hi)).2.2,sub_self]
  have mixed := low_le ((initial_K v pre').mul sd) (show t+t+1 ≤ t+t+t by omega)
  have z := mixed.sub lo
  have id : K v * (S u - S v) - R u v = S v * (K u - K v) := by
    rw [decompose,pop]; ring
  rw [id] at z
  have nz : constantCoeff (S v) ≠ 0 := by rw [start_S]; decide
  have e := cancel_low nz z (t+t) (Nat.lt_succ_self _)
  have top (x : Dict k) (p : ∀ i < t, ClearAt x i) :
      coeff (t+t) (K x) = coeff t (Rows x) * coeff t (Cols x) :=
    leading (a:=Rows x) (b:=Cols x) (fun i hi => (vanish x (p i hi)).1)
      (fun i hi => (vanish x (p i hi)).2.1)
  rw [map_sub,top u pre,top v pre',digit u,digit v,pop,← mul_sub] at e
  rcases mul_eq_zero.mp e with a0|s0
  · have p := digit v t
    rw [a0,zero_mul] at p
    exact (mul_eq_zero.mp p).imp_right Or.inl
  · exact Or.inr (Or.inr (by rw [map_sub,s0]))

/-- Only u is required to have no proper shift below j except possibly t.
    The second dictionary v is arbitrary. -/
theorem cutoff {t j : ℕ} (hk : 2 ≤ k) (inside : t < k)
    (room : k+1 ≤ t+t) (budget : 2*k ≤ t+t+j)
    (gap : ∀ i < j, i ≠ t → ClearAt u i)
    (order : t < j)
    (agree : ∀ n < 4*k, A u n = A v n) : ∀ n, A u n = A v n := by
  have lo := (read_cross u v (3*k-1)).mp (fun n h => agree n (by omega))
  have pre : ∀ i < t, ClearAt u i := fun i hi => gap i (by omega) (by omega)
  have pre' := inherit_clear u v pre (fun n hn => agree n (by omega))
  have ku := low_le (initial_K u pre) room
  have kv := low_le (initial_K v pre') room
  have pop := recover_pop u v ku kv (low_le lo (by omega))
  have vacant (i : ℕ) (hi : i < j) (hne : i ≠ t) :
      coeff i (Rows v) = 0 ∧ coeff i (Cols v) = 0 ∧ coeff i (S u-S v) = 0 := by
    have g := gap i hi hne
    obtain ⟨x,y,z⟩ := vanish v (same_clear u v pop i g)
    exact ⟨x,y,by rw [map_sub,z,(vanish u g).2.2,sub_self]⟩
  have row : Low t (Rows v) := fun i h => (vacant i (by omega) (by omega)).1
  have col : Low t (Cols v) := fun i h => (vacant i (by omega) (by omega)).2.1
  have dif : Low t (S u-S v) := fun i h => (vacant i (by omega) (by omega)).2.2
  apply contrast_cutoff u v (by omega) ku kv _ agree
  unfold K
  rcases cancel_front u v (t:=t) (by omega) pop pre (low_le lo (by omega)) with x|y|z
  · have a0 : Low j (Rows v) := by
      intro i hi; by_cases e : i=t
      · exact e.symm ▸ x
      · exact (vacant i hi e).1
    exact low_le ((a0.mul col).mul dif) (by omega)
  · have b0 : Low j (Cols v) := by
      intro i hi; by_cases e : i=t
      · exact e.symm ▸ y
      · exact (vacant i hi e).2.1
    exact low_le ((row.mul b0).mul dif) (by omega)
  · have c0 : Low j (S u-S v) := by
      intro i hi; by_cases e : i=t
      · exact e.symm ▸ z
      · exact (vacant i hi e).2.2
    exact low_le ((row.mul col).mul c0) budget

#print axioms digit
#print axioms cancel_front
#print axioms cutoff
end
end Boundary.TwoShifts

