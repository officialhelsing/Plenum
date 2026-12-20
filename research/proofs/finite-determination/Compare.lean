import Decode

namespace Atlas
open Tile Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Boundary.TwoEnds Rim
noncomputable section
variable {k : ℕ} (u v : Dict k) {a b : ℕ → Tile}
set_option maxHeartbeats 2000000

theorem rev_sign (h : Model u a) (unit : orientation u = 1 ∨ orientation u = -1)
    (n : ℕ) : sign (a n) = orientation u * rev k (Contrast.S u) n := by
  by_cases le : n ≤ k
  · rw [(reading u h unit n le).2,sig,rev,if_pos le]
  · unfold Model at h
    simp only [sign,h,rev,if_neg le,mul_zero,add_zero,sub_zero]

theorem rev_det (h : Model u a) (unit : orientation u = 1 ∨ orientation u = -1)
    (n : ℕ) : det a n = orientation u * rev (2*k) (Det u) n := by
  have h₁ := cap_corr u.hp u.hp
  have h₂ := cap_corr u.hp u.hq
  have h₃ := cap_corr u.hq u.hp
  have h₄ := cap_corr u.hq u.hq
  unfold Model at h
  unfold det
  rw [two_mul,Det,determinant]
  rcases unit with e|e
  · rw [e,one_mul,rev_sub,rev_mul h₁ h₄,rev_mul h₂ h₃,total_sub]
    apply total_congr
    intro i _
    simp [term,h,row,col,e]
  · rw [e,neg_one_mul,mul_comm (corr u.p u.p),mul_comm (corr u.p u.q),rev_sub,
      neg_sub,rev_mul h₃ h₂,rev_mul h₄ h₁,total_sub]
    apply total_congr
    intro i _
    simp [term,h,row,col,e]

theorem rev_times (ha : Model u a) (hb : Model v b)
    (eu : orientation u = 1 ∨ orientation u = -1)
    (ev : orientation v = 1 ∨ orientation v = -1) (n : ℕ) :
    times a b n = (orientation u * orientation v) * rev (3*k) (Det u * Contrast.S v) n := by
  have hd : High (2*k+1) (Det u) := fun i e => (capD u).above i (by omega)
  rw [show 3*k=2*k+k by omega,rev_mul hd (all_high v).2.2.2, total_scalar]
  apply total_congr
  intro i _
  rw [rev_det u ha eu,rev_sign v hb ev]
  ring

theorem zeros (ha : Model u a) (hb : Model v b)
    (eu : orientation u = 1 ∨ orientation u = -1)
    (ev : orientation v = 1 ∨ orientation v = -1)
    (hk : 3 ≤ k) (pre : ∀ n < 4*k, Contrast.A u n = Contrast.A v n)
    (n : ℕ) (ge : 2 ≤ n) : cross a b n = 0 := by
  have lo := (read_cross u v (3*k-1)).mp (fun i hi => pre i (by omega))
  have e : rev (3*k) (Det u * Contrast.S v) n =
      rev (3*k) (Det v * Contrast.S u) n := by
    unfold rev
    split
    · have z := lo (3*k-n) (by omega)
      rw [Contrast.R,show (4:Series)=1+1+1+1 by norm_num,add_mul,add_mul,add_mul,one_mul,
          map_add,map_add,map_add,map_sub] at z
      omega
    · rfl
  rw [cross,rev_times u v ha hb eu ev,rev_times v u hb ha ev eu,e,
    mul_comm (orientation v),sub_self]

theorem initial (ha : Model u a) (eu : orientation u = 1 ∨ orientation u = -1) :
    a 0 = I := by
  have h := reading u ha eu 0 (by omega)
  have hp : weight (a 0) = 2 := h.1.trans (last_two u eu)
  have hs : sign (a 0) = 2 := by
    rw [h.2,sig,Nat.sub_zero,(capS u).top]
    rcases eu with e|e <;> rw [e] <;> decide
  generalize a 0 = m at *
  cases m <;> simp [weight,cell,has,sign] at *

theorem starts (ha : Model u a) (hb : Model v b) (hu : rich u) (hv : bare v)
    (hk : 3 ≤ k) (pre : ∀ n < 4*k, Contrast.A u n = Contrast.A v n) :
    a 1 = J ∧ a 2 = I ∧ b 1 = O ∧ b 2 = O := by
  obtain ⟨_,_,p,q,s,r,t,_⟩ := Rim.forced u v hk pre hu hv
  have l := reading u ha hu.1 1 (by omega)
  have z := reading u ha hu.1 2 (by omega)
  have m := reading v hb hv.1 1 (by omega)
  have n := reading v hb hv.1 2 (by omega)
  have si : sig u 2 = 2 := by
    have mid := ((classify u (by omega) hu.1).1 hu.2).2.2
    rw [sig,inner u (by omega) _ mid,r]
    rcases hu.1 with e|e <;> rw [e] <;> decide
  have id : ∀ w : Tile, weight w = 2 → sign w = 2 → w = I := by intro w; cases w <;> decide
  have sw : ∀ w : Tile, weight w = 2 → sign w = -2 → w = J := by intro w; cases w <;> decide
  have none : ∀ w : Tile, weight w = 0 → w = O := by intro w; cases w <;> decide
  exact ⟨sw _ (l.1.trans p) (l.2.trans s),id _ (z.1.trans r) (z.2.trans si),
    none _ (m.1.trans q),none _ (n.1.trans t)⟩

theorem survive (hu : rich u) (hv : bare v) (hk : 3 ≤ k)
    (pre : ∀ n < 4*k, Contrast.A u n = Contrast.A v n) :
    ∃ s, s ∈ states 10 := by
  obtain ⟨a,ha⟩ := model u (regular u hu.1)
  obtain ⟨b,hb⟩ := model v (regular v hv.1)
  obtain ⟨l,z,m,n⟩ := starts u v ha hb hu hv hk pre
  exact ⟨_,trace (geometry u ha) (geometry v hb) (initial u ha hu.1) l z
    (initial v hb hv.1) m n (fun j ge _ => zeros u v ha hb hu.1 hv.1 hk pre j (by omega)) 10 le_rfl⟩

#print axioms survive
end
end Atlas
