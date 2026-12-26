import OneState
namespace OneState
variable {R : Trace} {L : Int}

theorem last_write (hit : Hit R L) {j : Int} (hj : 0 ≤ j) (jl : j ≤ L) :
    ∃ i, i ≤ R.T ∧ R.pos i = j ∧ R.tape (R.T+1) j = (R.δ (R.tape i j)).write ∧
      (j < R.pos R.T → (R.δ (R.tape i j)).move = 1) ∧
      (R.pos R.T < j → (R.δ (R.tape i j)).move = -1) := by
  obtain ⟨b,hb,eb⟩ := hit
  obtain ⟨u,_,hu,eu⟩ := visit R (Nat.zero_le _) hb (by rw [R.start]; exact hj) (by omega)
  obtain ⟨i,hi,ei,no⟩ := last (fun t => R.pos t = j) (Nat.le_trans hu hb) eu
  have ink := R.ink i hi
  rw [ei] at ink
  have stable := unchanged R j (show i+1 ≤ R.T+1 by omega) (Nat.le_refl _)
      (fun t h l => no t (by omega) (by omega))
  refine ⟨i,hi,ei,stable.trans ink,?_,?_⟩
  · intro h
    have ne : i ≠ R.T := by intro e; rw [e] at ei; omega
    have step := R.step i (by omega)
    rw [ei] at step
    have unit := R.unit (R.tape i j)
    by_cases e : (R.δ (R.tape i j)).move = 1
    · exact e
    obtain ⟨t,ht,lt,et⟩ := visit R (show i+1 ≤ R.T by omega) (Nat.le_refl _) (j := j)
       (by omega) (by omega)
    exact False.elim (no t (by omega) lt et)
  · intro h
    have ne : i ≠ R.T := by intro e; rw [e] at ei; omega
    have step := R.step i (by omega)
    rw [ei] at step
    have unit := R.unit (R.tape i j)
    by_cases e : (R.δ (R.tape i j)).move = -1
    · exact e
    obtain ⟨t,ht,lt,et⟩ := visit_left R (show i+1 ≤ R.T by omega) (Nat.le_refl _) (j := j)
       (by omega) (by omega)
    exact False.elim (no t (by omega) lt et)

theorem blank_stop (fr : Framed R L) (hit : Hit R L) : R.tape R.T (R.pos R.T) = 0 := by
  apply Classical.byContradiction
  intro ne
  have h := (earlier fr hit _ ne).1
  rw [R.stop] at h
  contradiction

theorem real_read (fr : Framed R L) (hit : Hit R L) {i} (ht : i < R.T) :
    R.tape i (R.pos i) ≠ 0 := by
  intro e
  have h := R.live i ht
  rw [e,← blank_stop fr hit,R.stop] at h
  contradiction

def Source (R : Trace) (dir : Int) (z : Fin 4) :=
  ∃ x : Fin 4, x ≠ 0 ∧ (R.δ x).write = z ∧ (R.δ x).move = dir

theorem source_at (fr : Framed R L) (hit : Hit R L) {j dir : Int} (hj : 0 ≤ j) (jl : j ≤ L)
    (side : (j < R.pos R.T ∧ dir = 1) ∨ (R.pos R.T < j ∧ dir = -1)) :
    Source R dir (R.tape (R.T+1) j) := by
  obtain ⟨i,hi,ei,ink,right,left⟩ := last_write hit hj jl
  have ne : i ≠ R.T := by intro e; rw [e] at ei; omega
  have raw := real_read fr hit (show i < R.T by omega)
  rw [ei] at raw
  refine ⟨_,raw,ink.symm,?_⟩
  rcases side with ⟨h,rfl⟩|⟨h,rfl⟩
  · exact right h
  · exact left h

theorem inside (fr : Framed R L) (hit : Hit R L) (lo : 0 ≤ R.pos R.T) (le : R.pos R.T ≤ L) :
    Source R 1 0 := by
  have raw := fr.raw _ lo le
  have endb := blank_stop fr hit
  have some_hit : ∃ t, t < R.T ∧ R.pos t = R.pos R.T := by
    apply Classical.byContradiction
    intro hn
    have eq := unchanged R (R.pos R.T) (Nat.zero_le R.T) (by omega) (fun t _ l h => hn ⟨t,l,h⟩)
    exact raw (eq.symm.trans endb)
  obtain ⟨u,hu,eu⟩ := some_hit
  obtain ⟨i,hi,ei,no⟩ := last (fun t => R.pos t = R.pos R.T) (show u ≤ R.T-1 by omega) eu
  have ink := R.ink i (by omega)
  have stable := unchanged R (R.pos R.T) (show i+1 ≤ R.T by omega) (by omega)
    (fun t g l => no t (by omega) (by omega))
  rw [← ei] at stable endb
  have wr := ink.symm.trans (stable.symm.trans endb)
  have nz := real_read fr hit (show i < R.T by omega)
  exact ⟨_,nz,wr,(earlier fr hit _ nz).2 wr⟩

theorem forced (dir : Int) (a : Source R dir 1) (b : Source R dir 2)
    {z} (c : Source R dir z) (sep : ends z) :
    ∀ x, x ≠ 0 → (R.δ x).move = dir := by
  obtain ⟨u,nu,eu,mu⟩ := a
  obtain ⟨v,nv,ev,mv⟩ := b
  obtain ⟨w,nw,ew,mw⟩ := c
  have uv : u ≠ v := by intro e; rw [e,ev] at eu; contradiction
  have uw : u ≠ w := by intro e; rw [e,ew] at eu; rcases sep with h|h <;> omega
  have vw : v ≠ w := by intro e; rw [e,ew] at ev; rcases sep with h|h <;> omega
  intro x nx
  have e : x = u ∨ x = v ∨ x = w := by omega
  rcases e with rfl|rfl|rfl <;> assumption

theorem direct (fr : Framed R L) (hit : Hit R L) {dir : Int}
    (all : ∀ x, x ≠ 0 → (R.δ x).move = dir) :
    ∀ t, t ≤ R.T → R.pos t = (t : Int) * dir := by
  intro t
  induction t with
  | zero => intro; simp [R.start]
  | succ i ih =>
    intro h
    rw [R.step i (by omega),all _ (real_read fr hit (by omega)),ih (by omega),
        Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem impossible_right (fr : Framed R L) (out : Written R L)
    (all : ∀ x, x ≠ 0 → (R.δ x).move = 1) : False := by
  have hit := must_hit fr out
  have pos (i) (hi : i ≤ R.T) : R.pos i = (i : Int) := by
    simpa using direct fr hit all i hi
  have point (j : Int) (hj : 0 ≤ j) (jl : j ≤ L) :
      R.tape (R.T+1) j = (R.δ (R.tape 0 j)).write := by
    obtain ⟨i,hi,ei,ink,_⟩ := last_write hit hj jl
    have eq := unchanged R j (Nat.zero_le i) (by omega)
        (by intro t ht lt; rw [pos t (by omega)]; rw [pos _ hi] at ei; omega)
    rwa [eq] at ink
  have big := fr.big
  obtain ⟨j,hj,lj,e⟩ := fr.prior _ (fr.raw L (by omega) (by omega))
  have dat := out.data _ hj lj
  have sep := out.terminal
  rw [point j hj (by omega),e] at dat
  rw [point L (by omega) (by omega)] at sep
  rcases dat with h|h <;> rcases sep with e'|e' <;> omega

theorem no_0101 (fr : Framed R L) (out : Written R L) : False := by
  have hit := must_hit fr out
  have big := fr.big
  by_cases h : 2 ≤ R.pos R.T
  · have a := source_at fr hit (j:=0) (dir:=1) (by omega) (by omega) (.inl ⟨by omega,rfl⟩)
    have b := source_at fr hit (j:=1) (dir:=1) (by omega) (by omega) (.inl ⟨by omega,rfl⟩)
    rw [out.a] at a
    rw [out.b] at b
    apply impossible_right fr out
    by_cases l : R.pos R.T ≤ L
    · exact forced _ a b (inside fr hit (by omega) l) (.inl rfl)
    · exact forced _ a b (source_at fr hit (j:=L) (by omega) (by omega)
        (.inl ⟨by omega,rfl⟩)) out.terminal
  · have c := source_at fr hit (j:=2) (dir:=-1) (by omega) (by omega) (.inr ⟨by omega,rfl⟩)
    have d := source_at fr hit (j:=3) (dir:=-1) (by omega) (by omega) (.inr ⟨by omega,rfl⟩)
    rw [out.c] at c
    rw [out.d] at d
    have all := forced _ c d (source_at fr hit (j:=L) (by omega) (by omega)
      (.inr ⟨by omega,rfl⟩)) out.terminal
    obtain ⟨b,hb,eb⟩ := hit
    have e := direct fr (show Hit R L from ⟨b,hb,eb⟩) all b hb
    omega

#print axioms last_write
#print axioms earlier
#print axioms inside
#print axioms no_0101
end OneState
