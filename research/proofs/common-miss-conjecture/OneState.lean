/- A one-state transducer in the frozen four-symbol alphabet.
   The final index T denotes the halting transition, not a time bound. -/
namespace OneState
structure Rule where
  write : (Fin 4)
  move : Int
  halt : Bool
structure Trace where
  δ : (Fin 4) → Rule
  pos : Nat → Int
  tape : Nat → Int → (Fin 4)
  T : Nat
  start : pos 0 = 0
  unit : ∀ z, -1 ≤ (δ z).move ∧ (δ z).move ≤ 1
  step : ∀ i, i < T → pos (i+1) = pos i + (δ (tape i (pos i))).move
  live : ∀ i, i < T → (δ (tape i (pos i))).halt = false
  stop : (δ (tape T (pos T))).halt = true
  ink : ∀ i, i ≤ T → tape (i+1) (pos i) = (δ (tape i (pos i))).write
  rest : ∀ i, i ≤ T → ∀ j, pos i ≠ j → tape (i+1) j = tape i j

def bit (x : (Fin 4)) := x = 1 ∨ x = 2
def ends (x : (Fin 4)) := x = 0 ∨ x = 3

structure Framed (R : Trace) (L : Int) : Prop where
  big : 4 ≤ L
  raw : ∀ j, 0 ≤ j → j ≤ L → R.tape 0 j ≠ 0
  prior : ∀ z : (Fin 4), z ≠ 0 → ∃ j, 0 ≤ j ∧ j < L ∧ R.tape 0 j = z
  body : bit (R.tape 0 L)

structure Written (R : Trace) (L : Int) : Prop where
  data : ∀ j, 0 ≤ j → j < L → bit (R.tape (R.T+1) j)
  terminal : ends (R.tape (R.T+1) L)
  a : R.tape (R.T+1) 0 = 1
  b : R.tape (R.T+1) 1 = 2
  c : R.tape (R.T+1) 2 = 1
  d : R.tape (R.T+1) 3 = 2

theorem first (P : Nat → Prop) (n) (h : P n) :
    ∃ i, i ≤ n ∧ P i ∧ ∀ t, t < i → ¬P t := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ t, t < n ∧ P t
    · obtain ⟨t,lt,pt⟩ := e
      obtain ⟨i,hi,pi,g⟩ := ih t lt pt
      exact ⟨i,by omega,pi,g⟩
    · exact ⟨n,Nat.le_refl _,h,fun t ht pt => e ⟨t,ht,pt⟩⟩

theorem last (P : Nat → Prop) {i n} (le : i ≤ n) (h : P i) :
    ∃ t, t ≤ n ∧ P t ∧ ∀ u, t < u → u ≤ n → ¬P u := by
  classical
  induction n with
  | zero => exact ⟨i,le,h,by intro u hu lu; omega⟩
  | succ n ih =>
    by_cases e : P (n+1)
    · exact ⟨_,Nat.le_refl _,e,by intro u hu lu; omega⟩
    · have ne : i ≠ n+1 := by rintro rfl; contradiction
      obtain ⟨t,ht,pt,z⟩ := ih (by omega)
      refine ⟨t,by omega,pt,?_⟩
      intro u hu lu
      by_cases l : u ≤ n
      · exact z u hu l
      · rwa [show u = n+1 by omega]

variable {R : Trace} {L : Int}

theorem unchanged (R : Trace) (j : Int) {a b} (ab : a ≤ b) (endb : b ≤ R.T+1)
    (free : ∀ t, a ≤ t → t < b → R.pos t ≠ j) : R.tape b j = R.tape a j := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ b ih =>
    by_cases eq : a = b+1
    · rw [eq]
    · rw [R.rest b (by omega) j (free b (by omega) (by omega))]
      exact ih (by omega) (by omega) (fun t h k => free _ h (by omega))

theorem visit (R : Trace) {j : Int} {a b} (ab : a ≤ b) (endb : b ≤ R.T)
    (start : R.pos a ≤ j) (finish : j ≤ R.pos b) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ R.pos t = j := by
  induction b with
  | zero => exact ⟨0,by omega,by omega,by rw [show a=0 by omega] at start; omega⟩
  | succ b ih =>
    by_cases e : R.pos (b+1) = j
    · exact ⟨_,ab,Nat.le_refl _,e⟩
    · have ne : a ≠ b+1 := by intro e'; rw [e'] at start; omega
      have st := R.step b (by omega)
      have unit := R.unit (R.tape b (R.pos b))
      obtain ⟨t,ht,lt,eq⟩ := ih (by omega) (by omega) (by omega)
      exact ⟨t,ht,by omega,eq⟩

theorem visit_left (R : Trace) {j : Int} {a b} (ab : a ≤ b) (endb : b ≤ R.T)
    (start : R.pos a ≥ j) (finish : j ≥ R.pos b) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ R.pos t = j := by
  induction b with
  | zero => exact ⟨0,by omega,by omega,by rw [show a=0 by omega] at start; omega⟩
  | succ b ih =>
    by_cases e : R.pos (b+1) = j
    · exact ⟨_,ab,Nat.le_refl _,e⟩
    · have ne : a ≠ b+1 := by intro e'; rw [e'] at start; omega
      have st := R.step b (by omega)
      have unit := R.unit (R.tape b (R.pos b))
      obtain ⟨t,ht,lt,eq⟩ := ih (by omega) (by omega) (by omega)
      exact ⟨t,ht,by omega,eq⟩

def Hit (R : Trace) (L : Int) := ∃ t, t ≤ R.T ∧ R.pos t = L

theorem must_hit (fr : Framed R L) (out : Written R L) : Hit R L := by
  apply Classical.byContradiction
  intro hn
  have eq := unchanged R L (Nat.zero_le (R.T+1)) (Nat.le_refl _)
    (fun t _ ht h => hn ⟨t,by omega,h⟩)
  have h := out.terminal
  rw [eq] at h
  rcases fr.body with hb|hb <;> rcases h with he|he <;> omega

theorem fresh (R : Trace) {j : Int} {b} (hb : b ≤ R.T)
    (nonneg : 0 ≤ j) (lt : j < R.pos b) :
    ∃ i, i < b ∧ R.pos i = j ∧ R.tape i (R.pos i) = R.tape 0 j := by
  obtain ⟨u,_,hu,eu⟩ := visit R (Nat.zero_le _) hb (by rw [R.start]; exact nonneg) (by omega)
  obtain ⟨i,hi,ei,free⟩ := first (fun i => R.pos i = j) u eu
  change R.pos i = j at ei
  have ne : u ≠ b := by intro e; rw [e] at eu; omega
  refine ⟨i,by omega,ei,?_⟩
  rw [ei]; exact unchanged R j (Nat.zero_le _) (by omega) (fun t _ h => free t h)

theorem earlier (fr : Framed R L) (hit : Hit R L) (z : (Fin 4)) (nz : z ≠ 0) :
    (R.δ z).halt = false ∧ ((R.δ z).write = 0 → (R.δ z).move = 1) := by
  obtain ⟨b,hb,eb⟩ := hit
  obtain ⟨j,hj,lj,ej⟩ := fr.prior z nz
  obtain ⟨i,hi,ei,raw⟩ := fresh R hb hj (by omega)
  rw [ej] at raw
  have live := R.live i (by omega)
  rw [raw] at live
  refine ⟨live,?_⟩
  intro wr
  have blank : (R.δ 0).halt = true := by
    have zz : R.tape R.T (R.pos R.T) = 0 := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨k,hk,lk,ek⟩ := fr.prior _ ne
      obtain ⟨u,hu,_,eu⟩ := fresh R hb hk (by omega)
      have h := R.live u (by omega)
      rw [eu,ek,R.stop] at h
      contradiction
    rw [← zz]; exact R.stop
  have step := R.step i (by omega)
  rw [raw] at step
  have unit := R.unit z
  by_cases go : (R.δ z).move = 1
  · exact go
  obtain ⟨v,hv,lv,ev⟩ := visit R (show i+1 ≤ b by omega) hb (j := j) (by omega) (by omega)
  obtain ⟨t,ht,⟨gt,et⟩,free⟩ := first (fun t => i+1 ≤ t ∧ R.pos t = j) v ⟨hv,ev⟩
  have ne : v ≠ b := by intro e; rw [e] at ev; omega
  have e := unchanged R j gt (by omega) (fun t g l h => free t l ⟨g,h⟩)
  have ew := R.ink i (by omega)
  rw [raw,wr,ei] at ew
  have h := R.live t (by omega)
  rw [et,e,ew,blank] at h
  contradiction

end OneState
