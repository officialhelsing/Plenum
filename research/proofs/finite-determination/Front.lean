import NoPair
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l p L J : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1900000
open scoped Classical
open Exchange.Traces Avoidance.ReturnGap.Fringe

def Live (u : Dict k) (i : ℕ) := ∃ x y, Member u x ∧ Member u y ∧ Direct u x y i

theorem direct_cap (ik : i<k) (s : Separate u) (nb : ¬ Edge u.p u.q i)
    (c : Edge u.q u.p i) : coeff i (total u) ≤ 1 := by
  have na : ¬ Edge u.p u.p i := by
    intro a
    apply s.2
    intro j fit
    unfold back
    have w := ((literal_hit u.hp u.hp ik.le).mp a) (k-i-j) (by omega)
    rw [show i+(k-i-j)=k-j by omega] at w
    have w' := ((literal_hit u.hq u.hp ik.le).mp c) (k-i-j) (by omega)
    rw [show i+(k-i-j)=k-j by omega] at w'
    exact w.trans w'.symm
  have nd : ¬ Edge u.q u.q i := by
    intro d
    apply s.1
    intro j fit
    exact (((literal_hit u.hq u.hp ik.le).mp c) j (by omega)).symm.trans
      (((literal_hit u.hq u.hq ik.le).mp d) j (by omega))
  have za : ¬Direct u u.p u.p i := fun e => na e.2.1
  have zb : ¬Direct u u.p u.q i := fun e => nb e.2.1
  have zd : ¬Direct u u.q u.q i := fun e => nd e.2.1
  simp only [total,directSeries,map_add,coeff_mk,if_neg za,if_neg zb,if_neg zd]
  split <;> omega

theorem pop_cap (u : Dict k) (i : ℕ) : coeff i (total u) ≤ coeff i (Pop u) := by
  have le (x y : Word) : coeff i (directSeries u x y) ≤ coeff i (corr x y) := by
    rw [directSeries,coeff_mk]
    split
    · rename_i e;exact le_of_eq e.2.1.symm
    exact (bounds x y i).1
  have e := add_le_add (add_le_add (add_le_add (le u.p u.p) (le u.p u.q))
    (le u.q u.p)) (le u.q u.q)
  simpa only [total,Pop,a,b,c,d,map_add,add_assoc] using e

theorem corner (dir : Direct v v.p v.q i) (cap : coeff i (total v) ≤ 1)
    (hx : Member v x) (hy : Member v y) (d : Direct v x y i) : x=v.p ∧ y=v.q := by
  simp only [total,map_add,directSeries,coeff_mk,if_pos dir] at cap
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · rw [if_pos d] at cap; split_ifs at cap <;> omega
  · exact ⟨rfl,rfl⟩
  · rw [if_pos d] at cap; split_ifs at cap <;> omega
  rw [if_pos d] at cap; split_ifs at cap <;> omega

variable (f : Rim u v h r t p L J)
include f

theorem Rim.equal (ik : i≤k) : coeff i (total u)=coeff i (total v) := by
  have room := f.z.room
  have pos := f.z.pos
  have ht := f.z.eq
  have lo : Low (k+1) (total u-total v) :=
    (cross u v le_rfl).mp (fun j hj => f.z.gap j (by omega))
  exact sub_eq_zero.mp (by rw [←map_sub];exact lo i (by omega))

theorem Rim.lift (d : Live v i) : Live u i := by
  obtain ⟨x,y,hx,hy,dir⟩ := d
  have ik : i≤k := by
    have e := dir.2.1
    rw [Edge,corr_digit,hx.len] at e
    split at e <;> simp_all only [zero_ne_one]
    omega
  apply (presence u).mp
  rw [f.equal ik]
  exact (presence v).mpr ⟨x,y,hx,hy,dir⟩

theorem Rim.front (a : i=h ∨ i=r ∨ i=L ∨ i=J)
    (hx : Member v x) (hy : Member v y) (d : Direct v x y i) : x=v.p ∧ y=v.q := by
  have size := f.width
  have ht := f.z.eq
  have hr := f.rp
  have h4 := f.h4
  have p4 := f.p4
  have lp := f.lp
  have jp := f.jp
  have ik : i<k := by omega
  have on : Direct v v.p v.q i := by
    have e : ∃ n, i=h+(r-h)*n := by
      rcases a with e|e|e|e
      · exact ⟨0,by omega⟩
      · exact ⟨1,by omega⟩
      · exact ⟨2,by omega⟩
      exact ⟨3,by omega⟩
    obtain ⟨n,rfl⟩ := e
    exact forward f.z (by omega) ik.le
  refine corner on ?_ hx hy d
  rw [←f.equal ik.le]
  rcases a with rfl|rfl|rfl|rfl
  · exact (pop_cap u _).trans (le_of_eq f.z.ph)
  · exact (pop_cap u _).trans (le_of_eq f.z.pr)
  · have eq : i=r+(r-h) := by omega
    have a := f.frame.refl.1 u.p u.p (.inl rfl) (.inl rfl)
    have b := f.frame.refl.1 u.p u.q (.inl rfl) (.inr rfl)
    have e := f.frame.refl.1 u.q u.q (.inr rfl) (.inr rfl)
    rw [←eq] at a b e
    have na : ¬Direct u u.p u.p i := fun w => u.ne (a.mp w).1
    have nb : ¬Direct u u.p u.q i := fun w => u.ne (b.mp w).1
    have nd : ¬Direct u u.q u.q i := fun w => u.ne (e.mp w).2.symm
    simp only [total,directSeries,map_add,coeff_mk,if_neg na,if_neg nb,if_neg nd]
    split <;> omega
  exact direct_cap ik f.sep f.noJ f.cJ

#print axioms Rim.front

end
end Exchange.Reentry

