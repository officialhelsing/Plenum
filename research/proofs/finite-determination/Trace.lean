import Atlas
import Mathlib.Tactic.Ring
namespace Atlas
open Tile
set_option maxHeartbeats 1200000

theorem total_congr {n : ℕ} {f g : ℕ → ℤ} (h : ∀ i < n, f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,ih (fun i hi => h i (by omega)),h n (by omega)]

theorem change_first {n : ℕ} {f g : ℕ → ℤ} (hn : 0 < n) (h : ∀ i, 0 < i → i < n → f i = g i) :
    total n f = total n g + (f 0 - g 0) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n; simp [total]
    rw [total,total,ih (by omega) (fun i pi hi => h i pi (by omega)),h n (by omega) (by omega)]
    ring

variable {a b x y : ℕ → Tile} {n : ℕ}

theorem det_congr (h : ∀ i < n, a i = x i) (j : ℕ) (hj : j < n) :
    det a j = det x j := by
  apply total_congr
  intro i hi
  rw [h i (by omega),h (j-i) (by omega)]

theorem det_next (h : ∀ i < n, a i = x i) (pos : 0 < n) (zero : a 0 = I) (e : x n = O) :
    det a n = det x n + cell (a n) false false + cell (a n) true true := by
  have hx := (h 0 pos).symm.trans zero
  unfold det
  rw [total,total,change_first pos (g:=fun i => term (x i) (x (n-i)))
      (by intro i pi lt; rw [h i lt,h (n-i) (by omega)])]
  simp only [Nat.sub_zero,Nat.sub_self,hx,zero,e]
  simp [term,cell,has]
  ring

theorem times_next (ha : ∀ i < n, a i = x i) (hb : ∀ i < n, b i = y i)
    (pos : 0 < n) (za : a 0 = I) (zb : b 0 = I) (ex : x n = O) (ey : y n = O) :
    times a b n = times x y n + sign (b n) +
      (cell (a n) false false + cell (a n) true true)*2 := by
  have ax : det a 0 = 1 := by simp [det,total,za,term,cell,has]
  have bx := (hb 0 pos).symm.trans zb
  have cx := (det_congr ha 0 pos).symm.trans ax
  unfold times
  rw [total,total,change_first pos (g:=fun i => det x i * sign (y (n-i)))
     (by intro i pi hi; rw [det_congr ha i hi,hb _ (by omega)])]
  rw [det_next ha pos za ex,Nat.sub_self,zb,bx,Nat.sub_zero,ax,cx,ey]
  rw [show sign I = 2 by decide,show sign O = 0 by decide]
  ring

theorem update (ha : ∀ i < n, a i = x i) (hb : ∀ i < n, b i = y i)
    (pos : 0 < n) (za : a 0 = I) (zb : b 0 = I) (ex : x n = O) (ey : y n = O) :
    cross a b n = cross x y n + weight (a n) - weight (b n) := by
  unfold cross
  rw [times_next ha hb pos za zb ex ey,times_next hb ha pos zb za ey ex]
  unfold sign weight
  ring

def Law (a : ℕ → Tile) : Prop :=
  ∀ n i j, j < i → i < n → ∀ x y, has (a n) x y = true →
    ∀ d c, has (a i) x c = true → has (a (n-i+j)) d y = true →
      has (a j) d c = true

def upto (a : ℕ → Tile) (n : ℕ) := (List.range n).map a

theorem read_prefix (a : ℕ → Tile) (j : ℕ) (h : j < n) : atT (upto a n) j = a j := by
  simp [upto,atT,h]

theorem fit (h : Law a) (x y : Bool) (e : has (a n) x y = true) :
    fits n (upto a n) x y = true := by
  simp only [fits,List.all_eq_true,List.mem_range]
  intro i hi j hj
  rw [read_prefix _ i hi,read_prefix _ (n-i+j) (by omega),read_prefix _ j (by omega)]
  have t := h n i j hj hi x y e
  simp only [one,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  have q (v w r : Bool) (p : v = true → w = true → r = true) :
      (v = false ∨ w = false) ∨ r = true := by
    cases v <;> cases w <;> simp_all
  exact ⟨⟨⟨q _ _ _ (t false false),q _ _ _ (t true false)⟩,
    q _ _ _ (t false true)⟩,q _ _ _ (t true true)⟩

theorem member (h : Law a) (n : ℕ) : a n ∈ allowed n (upto a n) := by
  rw [allowed,List.mem_filter]
  refine ⟨by cases a n <;> simp [tiles],?_⟩
  have e := fit (n:=n) h
  cases z : a n <;> rw [z] at e <;> simp only [permit,Bool.and_eq_true]
  · exact e false false rfl
  · exact e false true rfl
  · exact e true false rfl
  · exact e true true rfl
  · exact ⟨e false false rfl,e true true rfl⟩
  · exact ⟨e false true rfl,e true false rfl⟩

theorem trace (ha : Law a) (hb : Law b)
    (a₀ : a 0 = I) (a₁ : a 1 = J) (a₂ : a 2 = I)
    (b₀ : b 0 = I) (b₁ : b 1 = O) (b₂ : b 2 = O)
    (zero : ∀ n, 3 ≤ n → n ≤ 12 → cross a b n = 0)
    (l : ℕ) (le : l ≤ 10) : (upto a (l+3),upto b (l+3)) ∈ states l := by
  induction l with
  | zero =>
    simp [upto,show List.range 3 = [0,1,2] by decide,a₀,a₁,a₂,b₀,b₁,b₂,states]
  | succ l ih =>
    let n := l+3
    rw [states,List.mem_flatMap]
    refine ⟨(upto a n,upto b n),ih (by omega),?_⟩
    have off (v : ℕ → Tile) : atT (upto v n) n = O := by simp [atT,upto]
    have step := update (n:=n) (a:=a) (b:=b) (fun i hi => (read_prefix a i hi).symm) (fun i hi => (read_prefix b i hi).symm) (by unfold n; omega)
      a₀ b₀ (off a) (off b)
    have val := step.symm.trans (zero n (by unfold n; omega) (by unfold n; omega))
    unfold children extend
    rw [List.mem_flatMap]
    refine ⟨a n,member ha n,?_⟩
    rw [List.mem_map]
    refine ⟨b n,List.mem_filter.mpr ⟨member hb n,beq_iff_eq.mpr val⟩,?_⟩
    change (upto a n ++ [a n],upto b n ++ [b n]) = (upto a (n+1),upto b (n+1))
    simp [upto,List.range_succ]

#print axioms trace
end Atlas
