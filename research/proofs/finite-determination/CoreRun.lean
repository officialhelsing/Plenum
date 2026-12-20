import Observe
namespace Exchange.Reentry
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Avoidance.Single Exchange Exchange.Fork Avoidance.ReturnGap
noncomputable section
variable {k h i j r t n l : ℕ} {u v : Dict k} {x y w z : Word}
set_option maxHeartbeats 1800000
open scoped Classical

variable {p : ℕ} {X Y : ℕ → Option Bool}

theorem reverse_match (e : Hit (k+1) X Y i) :
    Hit (k+1) (fun j => Y (k-j)) (fun j => X (k-j)) i := by
  intro j hj
  have a := e (k-(i+j)) (by omega)
  rw [show i+(k-(i+j))=k-j by omega] at a
  exact a.symm

theorem reverse_back (e : Hit (k+1) (fun j => Y (k-j)) (fun j => X (k-j)) i) :
    Hit (k+1) X Y i := by
  intro j hj
  have a := e (k-(i+j)) (by omega)
  dsimp only at a
  rw [show k-(i+(k-(i+j)))=j by omega,show k-(k-(i+j))=i+j by omega] at a
  exact a.symm

-- The prefix is the only part of X not already known to repeat at distance p.
theorem no_intermediate (pp : 0<p) (hp : 0<h)
    (e : Hit (k+1) X Y h) (f : Hit (k+1) X Y (h+p))
    (no : ∀ a, 0<a → a<h+p → ¬Hit (k+1) X X a)
    (short : ∀ a, 0<a → a<h+p → Hit (k+1) X Y a → a=h)
    (ln : l+j≤k) (pl : 0<l) (pj : 0<j) (form : l+j=h+p*n)
    (per : Hit (k+1) X X l) (link : Hit (k+1) X Y j) : False := by
  have ge : h+p≤l := by
    by_contra! lt
    exact no l pl lt per
  have suffix (a : ℕ) (lo : h≤a) (hi : p+a≤k) : X (p+a)=X a := by
    have w := f (a-h) (by omega)
    have v := e (a-h) (by omega)
    rw [show h+p+(a-h)=p+a by omega] at w
    rw [show h+(a-h)=a by omega] at v
    exact w.trans v.symm
  apply no p pp (by omega)
  intro a ha
  by_cases start : h≤a
  · exact suffix a start (by omega)
  by_cases long : p+a≤j
  · have w := suffix (l+a) (by omega) (by omega)
    rw [show p+(l+a)=l+(p+a) by omega,per (p+a) (by omega),per a (by omega)] at w
    exact w
  have eq := short j pj (by omega) link
  have ep : l=p*n := by omega
  have step (b : ℕ) (pos : 0<b) (le : p*b+a≤k) : X (p*b+a)=X (p+a) := by
    induction b with
    | zero => omega
    | succ b ih =>
      rw [Nat.mul_succ] at le ⊢
      by_cases zero : b=0
      · subst b
        rw [Nat.mul_zero,zero_add]

      have geq := Nat.mul_le_mul_left p (show 1≤b by omega)
      rw [Nat.mul_one] at geq
      have w := suffix (p*b+a) (by omega) (by omega)
      rw [show p+(p*b+a)=p*b+p+a by omega] at w
      exact w.trans (ih (by omega) (by omega))
  have pn : 0<n := by
    by_contra! w
    rw [show n=0 by omega, Nat.mul_zero] at ep
    omega
  have w := step n pn (by omega)
  rw [←ep,per a (by omega)] at w
  exact w.symm

#print axioms no_intermediate
end
end Exchange.Reentry
