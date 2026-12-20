import ReturnPaths
namespace Exchange.Fork
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single
noncomputable section
variable {k h i r j t N : ℕ}
set_option maxHeartbeats 900000

variable (u v : Dict k)

-- The prefix/suffix restriction here uses the same argument as MatchPersistence.
theorem row_empty (w : Word) (hw : w.length = k+1)
    (x : coeff i (corr w u.p) = 1) (y : coeff i (corr w u.q) = 1) (le : i≤t) :
    coeff t (Contrast.S u) = 0 := by
  have eq := (read_match x).symm.trans (read_match y)
  rw [hw] at eq
  have small := congrArg (List.take (k+1-t)) eq
  rw [List.take_take,List.take_take,min_eq_left (by omega)] at small
  have same (p : Word) (hp : p.length = k+1) :
      coeff t (corr p u.p) = coeff t (corr p u.q) := by
    simp only [corr_digit,List.prefix_iff_eq_take,List.length_drop,hp,small]
  simp only [Contrast.S,signedSum,map_add,map_sub,same u.p u.hp,same u.q u.hq]
  ring

theorem col_empty (w : Word)
    (x : coeff i (corr u.p w) = 1) (y : coeff i (corr u.q w) = 1) (le : i≤t) :
    coeff t (Contrast.S u) = 0 := by
  have p := read_match x
  have q := read_match y
  rw [u.hp] at p
  rw [u.hq] at q
  have eq := congrArg (List.drop (t-i)) (p.trans q.symm)
  rw [List.drop_drop,List.drop_drop,Nat.add_sub_of_le le] at eq
  simp only [Contrast.S,signedSum,map_add,map_sub,corr_digit,u.hp,u.hq,eq]
  ring

theorem unique_trace (nz : coeff t (Contrast.S u) ≠ 0) (le : i≤t) :
    coeff i (a u+d u) = max (coeff i (Contrast.S u)) 0 := by
  have p : ¬(coeff i (corr u.p u.p)=1 ∧ coeff i (corr u.p u.q)=1) :=
    fun e => nz (row_empty u u.p u.hp e.1 e.2 le)
  have q : ¬(coeff i (corr u.q u.p)=1 ∧ coeff i (corr u.q u.q)=1) :=
    fun e => nz (row_empty u u.q u.hq e.1 e.2 le)
  have r : ¬(coeff i (corr u.p u.p)=1 ∧ coeff i (corr u.q u.p)=1) :=
    fun e => nz (col_empty u u.p e.1 e.2 le)
  have s : ¬(coeff i (corr u.p u.q)=1 ∧ coeff i (corr u.q u.q)=1) :=
    fun e => nz (col_empty u u.q e.1 e.2 le)
  have aa := bounds u.p u.p i
  have bb := bounds u.p u.q i
  have cc := bounds u.q u.p i
  have dd := bounds u.q u.q i
  simp only [Contrast.S,signedSum,a,d,map_add,map_sub]
  omega

theorem start_diag : coeff 0 (diag u) = 0 := by
  obtain ⟨x,_,_,y⟩ := Boundary.OneSided.origin u
  simp only [map_sub,coeff_one,↓reduceIte] at x y
  rw [diag,map_sub,map_add,show (2 : Series)=1+1 by norm_num,map_add,coeff_one,if_pos rfl]
  omega

theorem cycle_diff (pre : Low t (Contrast.S u-Contrast.S v))
    (nu : coeff t (Contrast.S u) ≠ 0) (nv : coeff t (Contrast.S v) ≠ 0) :
    coeff t (cycles u)-coeff t (cycles v) =
      2*(coeff t (a u+d u)-coeff t (a v+d v)-coeff t (Det u-Det v)) := by
  have a₁ : Low t (diag u-diag v) := by
    intro j hj
    have z := pre j hj
    rw [map_sub,sub_eq_zero] at z
    rw [map_sub,diag,diag,map_sub,map_sub,unique_trace u nu hj.le,unique_trace v nv hj.le,z,sub_self]
  have b₁ : Low 1 (diag u+diag v) := by
    intro j hj
    rw [show j=0 by omega,map_add,start_diag,start_diag,add_zero]
  have z := a₁.mul b₁ t (by omega)
  rw [show (diag u-diag v)*(diag u+diag v)=diag u*diag u-diag v*diag v by ring,map_sub] at z
  rw [expand_cycles,expand_cycles,two_mul,two_mul]
  simp only [map_add,map_sub] at z ⊢
  simp only [diag,map_sub,map_add] at z ⊢
  omega

theorem extreme (f : First u h) (lt : h<t) (room : h+t≤k)
    (pre : Low t (Contrast.S u-Contrast.S v))
    (p : coeff t (Contrast.S u)=2) (q : coeff t (Contrast.S v) = -2)
    (diff : coeff t (Det u-Det v) = 2) : False := by
  have z := cycle_diff u v pre (by omega) (by omega)
  rw [unique_trace u (t:=t) (by omega) le_rfl,
    unique_trace v (t:=t) (by omega) le_rfl] at z
  have x := unique_trace u (t:=t) (by omega) le_rfl
  have y := unique_trace v (t:=t) (by omega) le_rfl
  have aa := bounds u.p u.p t
  have dd := bounds u.q u.q t
  have a₂ := bounds v.p v.p t
  have d₂ := bounds v.q v.q t
  simp only [map_add,a,d] at x y
  have yes := present u f lt room (by unfold a; omega) (by unfold d; omega)
  have no := absent v (by omega : t≤k) (by unfold a; omega) (by unfold d; omega)
  omega

theorem signed_bound (t : ℕ) : -2 ≤ coeff t (Contrast.S u) ∧ coeff t (Contrast.S u) ≤ 2 := by
  have aa := bounds u.p u.p t
  have bb := bounds u.p u.q t
  have cc := bounds u.q u.p t
  have dd := bounds u.q u.q t
  simp only [Contrast.S,signedSum,map_add,map_sub]
  omega

theorem unit_diff (fu : First u h) (fv : First v h) (le : h≤t) (room : h+t≤k)
    (pre : Low t (Contrast.S u-Contrast.S v)) (nz : coeff t (Contrast.S u-Contrast.S v) ≠ 0)
    (half : coeff t (Contrast.S u-Contrast.S v) = 2*coeff t (Det u-Det v)) :
    coeff t (Det u-Det v) = 1 ∨ coeff t (Det u-Det v) = -1 := by
  have b₁ := signed_bound u t
  have b₂ := signed_bound v t
  rw [map_sub] at nz half
  rcases le.eq_or_lt with e|lt
  · subst t
    have x := (sign_at u fu.2).1
    have y := (sign_at v fv.2).1
    omega
  · have a₁ := extreme u v fu lt room pre
    have rev : Low t (Contrast.S v-Contrast.S u) := by
      intro j hj
      have z := pre j hj
      rw [map_sub] at z ⊢
      omega
    have a₂ := extreme v u fv lt room rev
    by_contra! bad
    by_cases pos : coeff t (Contrast.S u) = 2
    · exact a₁ pos (by omega) (by omega)
    · apply a₂ (by omega) (by omega)
      rw [map_sub] at half bad ⊢
      omega

#print axioms unique_trace
#print axioms cycle_diff
#print axioms unit_diff
end
end Exchange.Fork

