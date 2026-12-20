import Back
namespace Atlas
open Tile Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity PowerSeries
open Boundary.TwoEnds Exchange
noncomputable section
variable {k : ℕ} (u : Dict k)
set_option maxHeartbeats 1800000

theorem table_of (a b c d : ℤ) (pa : 0 ≤ a) (pb : 0 ≤ b) (pc : 0 ≤ c) (pd : 0 ≤ d)
    (ab : a+b≤1) (cd : c+d≤1) (ac : a+c≤1) (bd : b+d≤1) :
    ∃ m : Tile, cell m false false = a ∧ cell m false true = b ∧
      cell m true false = c ∧ cell m true true = d := by
  by_cases x : a=1
  · by_cases y : d=1
    · exact ⟨I,by simp [cell,has]; omega⟩
    · exact ⟨A,by simp [cell,has]; omega⟩
  by_cases y : d=1
  · exact ⟨D,by simp [cell,has]; omega⟩
  by_cases p : b=1
  · by_cases q : c=1
    · exact ⟨J,by simp [cell,has]; omega⟩
    · exact ⟨B,by simp [cell,has]; omega⟩
  by_cases q : c=1
  · exact ⟨C,by simp [cell,has]; omega⟩
  · exact ⟨O,by simp [cell,has]; omega⟩

def row (x : Bool) := if orientation u = 1 then (if x then u.q else u.p) else (if x then u.p else u.q)
def col (y : Bool) := if y then u.q else u.p

theorem rl (x : Bool) : (row u x).length = k+1 := by
  unfold row; split_ifs <;> first | exact u.hp | exact u.hq
theorem cl (y : Bool) : (col u y).length = k+1 := by
  cases y
  · exact u.hp
  · exact u.hq

def Model (w : ℕ → Tile) := ∀ n x y, cell (w n) x y = rev k (corr (row u x) (col u y)) n

theorem model (reg : Regular u) : ∃ w, Model u w := by
  have find : ∀ n, ∃ t, ∀ x y, cell t x y = rev k (corr (row u x) (col u y)) n := by
    intro n
    by_cases ok : n ≤ k
    · let i := k-n
      have ra := row_bound u u.p i reg.1
      have rb := row_bound u u.q i reg.1
      have ca := col_bound u u.p i reg.2
      have cb := col_bound u u.q i reg.2
      have aa := (bounds u.p u.p i).1
      have ab := (bounds u.p u.q i).1
      have ba := (bounds u.q u.p i).1
      have bb := (bounds u.q u.q i).1
      by_cases e : orientation u = 1
      · obtain ⟨t,a,b,c,d⟩ := table_of _ _ _ _ aa ab ba bb ra rb ca cb
        refine ⟨t,?_⟩
        intro x y
        cases x <;> cases y <;> simp only [rev,if_pos ok,row,if_pos e,col] <;> assumption
      · obtain ⟨t,a,b,c,d⟩ := table_of _ _ _ _ ba bb aa ab rb ra (by omega) (by omega)
        refine ⟨t,?_⟩
        intro x y
        cases x <;> cases y <;> simp only [rev,if_pos ok,row,if_neg e,col] <;> assumption
    · exact ⟨O,fun x y => by simp [rev,ok,cell,has]⟩
  exact ⟨fun n => Classical.choose (find n),fun n => Classical.choose_spec (find n)⟩

variable {w : ℕ → Tile}

theorem access (h : Model u w) (n : ℕ) (x y : Bool) :
    has (w n) x y = true ↔ n ≤ k ∧
      Hit (k+1) (stream (row u x)) (stream (col u y)) (k-n) := by
  rw [← literal_hit (rl u x) (cl u y) (by omega)]
  have eq := h n x y
  unfold rev cell at eq
  by_cases le : n ≤ k
  · rw [if_pos le] at eq
    rw [← eq]
    by_cases hh : has (w n) x y = true <;> simp [le,hh]
  · rw [if_neg le] at eq
    simp [le]
    split at eq
    · contradiction
    · simp_all

theorem geometry (h : Model u w) : Law w := by
  intro n i j ji in' x y en d c ei ef
  obtain ⟨le,e⟩ := (access u h n x y).mp en
  obtain ⟨_,r⟩ := (access u h i x c).mp ei
  obtain ⟨_,s⟩ := (access u h _ d y).mp ef
  apply (access u h j d c).mpr
  refine ⟨by omega,?_⟩
  intro l hl
  have p := r l (by omega)
  have q := e (n-i+l) (by omega)
  have t := s (n-i+l) (by omega)
  rw [show k-(n-i+j)+(n-i+l)=k-j+l by omega] at t
  rw [show k-n+(n-i+l)=k-i+l by omega] at q
  exact t.trans (q.symm.trans p)

theorem reading (h : Model u w) (unit : orientation u = 1 ∨ orientation u = -1)
    (n : ℕ) (le : n ≤ k) : weight (w n) = Rim.pop u n ∧ sign (w n) = Rim.sig u n := by
  unfold Model at h
  simp only [weight,sign,h,rev,if_pos le,Rim.pop,Rim.sig,Pop,Contrast.S,
    signedSum,a,b,c,d,map_add,map_sub,row,col]
  rcases unit with e|e <;> rw [e] <;> constructor <;> norm_num <;> ring

#print axioms geometry
end
end Atlas
