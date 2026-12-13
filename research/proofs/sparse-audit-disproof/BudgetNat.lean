import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity

namespace SparseAudit.Sizes

def listSize (m n : ℕ) := 2^(m-8*n)
def panel (m n : ℕ) := listSize m n / (m*m)
def rounds (n : ℕ) := 2^(36*n+1)
def bits (n : ℕ) := 2^(3*n)
def aux (m : ℕ) := 32768 * 2^m * m * (2*m+1)
def congestion (m : ℕ) := (2+4*m)*(m+1)

theorem window {M : ℕ} (h : 46080 ≤ M) :
    ∃ n u, 192 ≤ n ∧ 48*n ≤ u ∧ u ≤ 52*n ∧ M=n*n+u := by
  induction M,h using Nat.le_induction with
  | base => exact ⟨192,9216,by decide,by decide,by decide,by decide⟩
  | succ M _ ih =>
    obtain ⟨n,u,hn,hl,hu,rfl⟩ := ih
    by_cases last : u=52*n
    · refine ⟨n+1,50*n,by omega,by omega,by omega,?_⟩
      rw [last]
      ring
    · exact ⟨n,u+1,hn,by omega,by omega,by omega⟩

theorem square {n : ℕ} (h : 4 ≤ n) : n*n ≤ 2^n := by
  induction n,h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    have := Nat.mul_le_mul_right n hn
    nlinarith

structure Params (n m L t : ℕ) : Prop where
  large : 192 ≤ n
  enough : 192*n ≤ m
  small : m ≤ 2^n
  factor : 2^m = L * 2^(8*n)
  tp : 1 ≤ t
  low : t*(m*m) ≤ L
  high : L ≤ 2*t*(m*m)

variable {n m L t : ℕ}

theorem params (hn : 192 ≤ n) (hm : m=n*n) :
    Params n m (listSize m n) (panel m n) := by
  let l := listSize m n
  let p := panel m n
  have large : 192*n ≤ m := hm.symm ▸ Nat.mul_le_mul_right n hn
  have sq : m ≤ 2^n := hm.symm ▸ square (by omega)
  have h : 0 < m*m := Nat.mul_pos (by omega) (by omega)
  have lo : m*m ≤ l := by
    apply le_trans (Nat.mul_le_mul sq sq)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have pos : 1 ≤ p := (Nat.le_div_iff_mul_le h).mpr (by simpa)
  refine ⟨hn,large,sq,?_,pos,Nat.div_mul_le_self _ _,?_⟩
  · unfold listSize
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  have next : l < (p+1)*(m*m) := (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self p)
  exact next.le.trans (Nat.mul_le_mul_right _ (by omega : p+1 ≤ 2*p))

theorem grow8 (h : Params n m L t) : 4*(1+2*m) ≤ 2^(8*n) := by
  have hn := h.large
  have s := h.small
  have g := h.enough
  have e : 2^(n+4) ≤ 2^(8*n) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at e
  omega

theorem basic (h : Params n m L t) :
    0 < L ∧ L ≤ 2^m ∧ 8*(t*m)+4*t ≤ L ∧ 4*(L+(t+L/3)*m) ≤ 2^m := by
  have hn := h.large
  have hm := h.enough
  have lo := h.low
  have tx : t ≤ L := by
    apply le_trans _ lo
    exact Nat.le_mul_of_pos_right t (Nat.mul_pos (by omega) (by omega))
  have tp := h.tp
  refine ⟨by omega,?_,?_,?_⟩
  · rw [h.factor]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  · have cost : 8*m+4 ≤ m*m := by nlinarith
    rw [show 8*(t*m)+4*t=t*(8*m+4) by ring]
    exact (Nat.mul_le_mul_left _ cost).trans lo
  · have b := Nat.mul_le_mul_right m (show t+L/3 ≤ 2*L by omega)
    rw [h.factor]
    apply le_trans _ (Nat.mul_le_mul_left L (grow8 h))
    nlinarith

theorem incoming_room (h : Params n m L t) :
    (2^m)^2+2*2^m*L*2^(4*n)+L*2^m ≤ 2*2^m*2^m := by
  have hn := h.large
  have h4 : 2^(4*n+2) ≤ 2^(8*n) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at h4
  have g : 1 ≤ 2^(4*n) := Nat.one_le_two_pow
  have b : L*(2*2^(4*n)+1) ≤ 2^m := by
    rw [h.factor]
    exact Nat.mul_le_mul_left _ (by omega)
  have key := Nat.mul_le_mul_left (2^m) b
  nlinarith only [key]

theorem split (h : Params n m L t) (hu : 48*n ≤ u) : 2^m*m < 2^u*t := by
  have hn := h.large
  have p := h.tp
  have a : m*m*m ≤ 2^(n+n+n) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul h.small h.small) h.small
  rw [h.factor]
  calc
    _ ≤ (2*t*(m*m))*2^(8*n)*m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h.high)
    _ = 2^(1+8*n)*(m*m*m)*t := by rw [pow_add,pow_one]; ring
    _ ≤ 2^(1+8*n)*2^(n+n+n)*t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)
    _ < _ := by
      rw [← pow_add]
      exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) (by omega)) p

#print axioms window
#print axioms basic
#print axioms split
end SparseAudit.Sizes

