import Pulse
import Cycle

namespace Readers.Limit
open Readers.Cycle Readers.Pulse
set_option autoImplicit false

/-- The inverse of the adjacent-difference transform on reverse stored blocks. -/
def restore : Block → Block
  | [] => []
  | b :: w => (b != lamp (restore w)) :: restore w

theorem left (w : Block) : restore (tick w) = w := by
  induction w <;> simp_all [restore,tick]

theorem right (w : Block) : tick (restore w) = w := by
  induction w <;> simp_all [restore,tick]

def undo (ps : List Block) := ps.map restore

theorem inverse (ps : List Block) : undo (next ps) = ps ∧ next (undo ps) = ps := by
  induction ps <;> simp_all [undo,next,left,right]

def check (ps : List Block) := 1 < mass ps ∧ Thin false (bright 0 ps) (bright 1 ps)

theorem half {ps : List Block} (h : check ps) : 0 < mass (next ps) ∧ mass ps = 2 * mass (next ps) := by
  have e : enabled ⟨[],[],ps⟩ := ⟨h.1,rfl,h.2⟩
  exact ⟨(decreases e).1,descent e⟩

theorem full {k : ℕ} (p : 0 < k) (ps : List Block)
    (a : ∀ i < k, check (iter next ps i)) : 2^k ≤ mass ps := by
  induction k generalizing ps with
  | zero => omega
  | succ k ih =>
    have b := half (a 0 (by omega))
    change 0 < mass (next ps) ∧ mass ps = 2 * mass (next ps) at b
    rw [b.2,pow_succ]
    by_cases h : k = 0
    · rw [h,pow_zero]
      omega
    · have c := ih (by omega) (next ps) (fun i hi => by
        rw [Cycle.shift]
        exact a (i+1) (by omega))
      omega

/-- A legal move on a completed bundle. The inverse half is free. -/
def allowed (k : ℕ) (ps : List Block) (t : ℕ) :=
  low k t → check (view k next ps t)

theorem toll {k : ℕ} (p : 0 < k) (ps : List Block) (t : ℕ)
    (h : ∀ j < 2*k, allowed k ps (t+j)) : 2^k ≤ ps.length := by
  apply Nat.le_trans _ (lampCount ps)
  apply full p
  intro i hi
  obtain ⟨j,jl,eq⟩ := cover p hi t
  have l : low k (t+j) := eq.trans_lt hi
  have a := h j jl l
  rw [view,height,if_pos l,eq] at a
  exact a

theorem interpolate (L : ℕ) (p : 0 < L) : ∃ j : ℕ, L ≤ 2^j ∧ 2^j < 2*L := by
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases z : L = 0
    · exact ⟨0,by simp [z]⟩
    obtain ⟨j,a,b⟩ := ih (by omega)
    by_cases h : L+1 ≤ 2^j
    · exact ⟨j,h,by omega⟩
    · exact ⟨j+1,by rw [pow_succ]; omega,by rw [pow_succ]; omega⟩

/-- For a proposed n-step prefix walk, each scale either returns to the
    original vertex after two halves, or already has a closed bundle.
    Only the latter case requires all the move tests at that scale.
    The digit and block syntax imply this alternative in the written proof. -/
def Scales {A : Type} (w : ℕ → A) (N n : ℕ) :=
  ∀ j : ℕ, let k := 2^j
    2*k ≤ n → w (2*k) = w 0 ∨
      ∃ (ps : List Block) (t : ℕ), ps.length ≤ N ∧ ∀ i < 2*k, allowed k ps (t+i)

theorem bound {A : Type} {w : ℕ → A} {N n L : ℕ} (cap : N < 2^L) (p : 0 < L)
    (simple : ∀ i, 0 < i → i ≤ n → w i ≠ w 0) (h : Scales w N n) :
    n < 4*L := by
  obtain ⟨j,a,b⟩ := interpolate L p
  by_contra bad
  have long : 2 * 2^j ≤ n := by omega
  rcases h j long with e | ⟨ps,t,s,o⟩
  · exact simple _ (by omega) long e
  · have paid := toll (k := 2^j) (by omega) ps t o
    have power : (2 : ℕ)^L ≤ 2^(2^j) := Nat.pow_le_pow_right (by decide) a
    omega

#print axioms left
#print axioms right
#print axioms inverse
#print axioms half
#print axioms full
#print axioms toll
#print axioms interpolate
#print axioms bound
end Readers.Limit
