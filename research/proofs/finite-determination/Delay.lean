import Std

namespace Avoidance.Words

abbrev Word := List Bool
abbrev Dict := Fin 16 × Fin 16
abbrev State := Bool × Bool × Bool
abbrev V := State → Int

def number (a b c d : Bool) : Nat :=
  8 * a.toNat + 4 * b.toNat + 2 * c.toNat + d.toNat

def allowed (D : Dict) (a b c d : Bool) : Bool :=
  number a b c d != D.1.val && number a b c d != D.2.val

/-- The list infix relation means an actual contiguous occurrence. -/
def Avoids (D : Dict) (w : Word) : Prop :=
  ∀ a b c d, [a,b,c,d] <:+: w → allowed D a b c d = true

def ok (D : Dict) : Word → Bool
  | a::b::c::d::t => allowed D a b c d && ok D (b::c::d::t)
  | _ => true

private theorem shortAvoid (D : Dict) {w : Word} (h : w.length < 4) : Avoids D w := by
  intro a b c d hf
  have := hf.sublist.length_le
  simp at this
  omega

theorem ok_iff_avoids (D : Dict) : ∀ w, ok D w = true ↔ Avoids D w
  | [] | [_] | [_,_] | [_,_,_] => by
    constructor
    · intro _; apply shortAvoid; simp
    · intro _; rfl
  | a::b::c::d::t => by
    rw [ok, Bool.and_eq_true, ok_iff_avoids D (b::c::d::t)]
    constructor
    · rintro ⟨h, tail⟩ i j k l occ
      rcases List.infix_cons_iff.mp occ with head | rest
      · simpa using (show allowed D i j k l = true from by
          simp at head
          obtain ⟨rfl,rfl,rfl,rfl⟩ := head
          exact h)
      · exact tail _ _ _ _ rest
    · intro h
      exact ⟨h _ _ _ _ (List.IsPrefix.isInfix (by simp)), fun i j k l occ =>
        h i j k l (List.infix_cons occ)⟩

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem words_count (w : Word) (n : Nat) : (words n).count w = if w.length = n then 1 else 0 := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words, List.count_eq_zero_of_not_mem]
    | cons bit t =>
      cases bit <;> simp [words, List.count_eq_countP, List.countP_map, Function.comp_def] <;>
        simpa [List.count_eq_countP] using ih t

/-- Literal count, including the empty word. -/
def count (D : Dict) (n : Nat) : Nat := (words n).countP (ok D)

def step (D : Dict) (v : V) : V := fun (a,b,c) =>
  (if allowed D a b c false then v (b,c,false) else 0) +
  (if allowed D a b c true then v (b,c,true) else 0)

def walk (D : Dict) : Nat → V
  | 0 => fun _ => 1
  | n+1 => step D (walk D n)

def total (v : V) : Int :=
  v (false,false,false) + v (false,false,true) +
  v (false,true,false) + v (false,true,true) +
  v (true,false,false) + v (true,false,true) +
  v (true,true,false) + v (true,true,true)

private theorem extensions (D : Dict) (n : Nat) (a b c : Bool) :
    ((words n).countP (fun t => ok D (a::b::c::t)) : Int) = walk D n (a,b,c) := by
  induction n generalizing a b c with
  | zero => rfl
  | succ n ih =>
    simp only [words, List.countP_append, List.countP_map, Function.comp_def, Int.natCast_add,
      walk, step]
    cases h : allowed D a b c false <;> cases k : allowed D a b c true <;>
      simp [ok, h, k, ih]

theorem count_eq_walk (D : Dict) (n : Nat) : (count D (n+3) : Int) = total (walk D n) := by
  simp only [count, words, List.countP_append, List.countP_map, Function.comp_def,
    Int.natCast_add, extensions, total]
  omega

theorem short_counts (D : Dict) : count D 0 = 1 ∧ count D 1 = 2 ∧ count D 2 = 4 := by
  exact ⟨rfl,rfl,rfl⟩

/-- Number of length-eleven words obtained from the eight suffix states. -/
def key (D : Dict) : Int := total (walk D 8)

/-- Eight previous terms in chronological order, with zero padding. -/
def coefficients : Int → List Int
  | 460 => [0, 0, -1, 0, -2, 2, -1, 2]
  | 464 => [0, 0, 0, 0, 0, -1, 0, 2]
  | 488 => [0, 0, 1, 0, -2, 0, 0, 2]
  | 582 => [0, 0, 0, 0, -2, 2, -1, 2]
  | 592 => [0, 0, 0, 0, 2, -2, 0, 2]
  | 597 => [0, 0, -1, 1, 0, -1, 0, 2]
  | 600 => [0, 0, 0, 0, -2, 2, -1, 2]
  | 608 => [0, 0, 0, 0, 2, -2, 0, 2]
  | 609 => [0, 0, 0, 1, -2, 0, 0, 2]
  | 620 => [0, 0, 1, 0, 0, -1, 0, 2]
  | 678 => [0, 0, 0, 1, -2, 0, 0, 2]
  | 702 => [0, 0, 0, -1, 1, -1, 0, 2]
  | 703 => [0, 0, -1, -1, 0, 1, 1, 1]
  | 730 => [0, 0, 0, 0, 0, 1, -1, 2]
  | 743 => [0, 0, 0, -1, 1, -1, 0, 2]
  | 800 => [0, 0, 0, -1, 0, 1, 1, 1]
  | 809 => [0, 0, 1, 0, 1, 0, 1, 1]
  | 812 => [0, 0, 0, 1, 0, -1, 0, 2]
  | 838 => [0, 0, 0, 0, 1, 2, 0, 1]
  | 861 => [0, 0, 1, 0, 0, 1, -1, 2]
  | 886 => [0, 0, 0, 1, 1, 0, 1, 1]
  | 928 => [0, 0, 0, 0, -1, 0, 0, 2]
  | 1008 => [0, 0, 0, 0, 0, 1, 1, 1]
  | _ => []

def dot : List Int → (Nat → Int) → Int
  | [], _ => 0
  | c::cs, f => c * f 0 + dot cs (fun i => f (i+1))

private theorem dot_congr (cs : List Int) {f g : Nat → Int}
    (h : ∀ i, i < cs.length → f i = g i) : dot cs f = dot cs g := by
  induction cs generalizing f g with
  | nil => rfl
  | cons c cs ih =>
    simp only [dot]
    rw [h 0 (by simp)]
    congr 1
    apply ih
    intro i hi
    apply h
    simpa using hi

private theorem step_dot (D : Dict) (cs : List Int) (f : Nat → V) (q : State) :
    step D (fun r => dot cs (fun i => f i r)) q = dot cs (fun i => step D (f i) q) := by
  induction cs generalizing f with
  | nil => obtain ⟨a,b,c⟩ := q; simp [dot, step]
  | cons x xs ih =>
    simp only [dot, ← ih]
    obtain ⟨a,b,c⟩ := q
    cases h : allowed D a b c false <;> cases k : allowed D a b c true <;>
      simp [step,h,k,Int.mul_add] <;> omega

private theorem total_dot (cs : List Int) (f : Nat → V) :
    total (fun r => dot cs (fun i => f i r)) = dot cs (fun i => total (f i)) := by
  induction cs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [dot]
    rw [← ih (fun i => f (i+1))]
    simp only [total, Int.mul_add]
    omega

private def StartCert (D : Dict) : Prop := ∀ a b c : Bool,
  walk D 8 (a,b,c) = dot (coefficients (key D)) (fun i => walk D i (a,b,c))

private instance (D : Dict) : Decidable (StartCert D) := by unfold StartCert; infer_instance

set_option maxHeartbeats 0 in
private theorem start_cert : ∀ a b : Fin 16, a < b → StartCert (a,b) := by decide

private theorem shifted_cert (D : Dict) (hD : D.1 < D.2) (n : Nat) :
    walk D (n+8) = fun q => dot (coefficients (key D)) (fun i => walk D (n+i) q) := by
  induction n with
  | zero =>
    funext ⟨a,b,c⟩
    simpa using start_cert D.1 D.2 hD a b c
  | succ n ih =>
    funext q
    simp only [Nat.succ_add]
    change step D (walk D (n+8)) q = dot _ (fun i => step D (walk D (n+i)) q)
    rw [ih, step_dot]

private theorem recurrence (D : Dict) (hD : D.1 < D.2) (n : Nat) :
    total (walk D (n+8)) = dot (coefficients (key D)) (fun i => total (walk D (n+i))) := by
  rw [shifted_cert D hD n, total_dot]

private def initial : Int → List Int
  | 460 => [8, 14, 24, 41, 68, 111, 180, 289]
  | 464 => [8, 14, 24, 40, 66, 108, 176, 286]
  | 488 => [8, 14, 24, 41, 68, 112, 184, 300]
  | 582 => [8, 14, 24, 41, 70, 119, 202, 343]
  | 592 => [8, 14, 24, 40, 68, 116, 200, 344]
  | 597 => [8, 14, 24, 41, 70, 120, 205, 350]
  | 600 => [8, 14, 24, 42, 72, 122, 208, 354]
  | 608 => [8, 14, 24, 41, 70, 120, 206, 354]
  | 609 => [8, 14, 24, 41, 70, 120, 206, 354]
  | 620 => [8, 14, 24, 41, 70, 120, 207, 358]
  | 678 => [8, 14, 25, 44, 76, 132, 228, 393]
  | 702 => [8, 14, 24, 42, 74, 130, 228, 400]
  | 703 => [8, 14, 25, 44, 77, 134, 233, 405]
  | 730 => [8, 14, 25, 44, 77, 135, 237, 416]
  | 743 => [8, 14, 25, 44, 78, 137, 241, 423]
  | 800 => [8, 14, 25, 45, 80, 142, 253, 450]
  | 809 => [8, 14, 25, 44, 79, 141, 253, 452]
  | 812 => [8, 14, 25, 45, 80, 143, 255, 455]
  | 838 => [8, 14, 25, 45, 81, 145, 260, 467]
  | 861 => [8, 14, 25, 45, 81, 146, 264, 477]
  | 886 => [8, 14, 25, 45, 82, 149, 270, 489]
  | 928 => [8, 14, 25, 45, 82, 150, 275, 505]
  | 1008 => [8, 14, 26, 48, 88, 162, 298, 548]
  | _ => []

set_option maxHeartbeats 0 in
private theorem initial_cert : ∀ a b : Fin 16, a < b → ∀ i : Fin 8,
    total (walk (a,b) i.val) = (initial (key (a,b)))[i.val]! := by decide

set_option maxHeartbeats 0 in
private theorem coeff_bound : ∀ a b : Fin 16, a < b →
    (coefficients (key (a,b))).length ≤ 8 := by decide

private theorem key_classifies (D E : Dict) (hD : D.1 < D.2) (hE : E.1 < E.2)
    (hk : key D = key E) (m : Nat) : total (walk D m) = total (walk E m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m < 8
    · exact (initial_cert D.1 D.2 hD ⟨m,hm⟩).trans
        (by rw [hk]; exact (initial_cert E.1 E.2 hE ⟨m,hm⟩).symm)
    · obtain ⟨n, rfl⟩ : ∃ n, m = n+8 := ⟨m-8, by omega⟩
      rw [recurrence D hD, recurrence E hE, hk]
      apply dot_congr
      intro i hi
      have bound : (coefficients (key E)).length ≤ 8 := coeff_bound E.1 E.2 hE
      apply ih
      omega

private theorem lift_counts (D E : Dict)
    (h : ∀ m, total (walk D m) = total (walk E m)) : ∀ n, count D n = count E n
  | 0 | 1 | 2 => rfl
  | m+3 => by
    have eq := h m
    rw [← count_eq_walk, ← count_eq_walk] at eq
    omega

/-- Among sorted pairs of distinct four-bit patterns, the count at eleven is complete. -/
theorem length_eleven_classifies (D E : Dict) (hD : D.1 < D.2) (hE : E.1 < E.2) :
    count D 11 = count E 11 ↔ ∀ n, count D n = count E n := by
  constructor
  · intro h
    apply lift_counts
    apply key_classifies D E hD hE
    exact (count_eq_walk D 8).symm.trans ((congrArg Int.ofNat h).trans (count_eq_walk E 8))
  · intro h; exact h 11

def A : Dict := (2,11)
def B : Dict := (1,12)

private theorem early : ∀ i : Fin 8, total (walk A i.val) = total (walk B i.val) := by decide

theorem sharp_witness :
    (∀ n, n < 11 → count A n = count B n) ∧ count A 11 = 608 ∧ count B 11 = 609 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    match n with
    | 0 | 1 | 2 => rfl
    | m+3 =>
      have h := early ⟨m, by omega⟩
      change total (walk A m) = total (walk B m) at h
      rw [← count_eq_walk, ← count_eq_walk] at h
      omega
  · have h := count_eq_walk A 8
    have v : total (walk A 8) = 608 := by decide
    change (count A 11 : Int) = _ at h
    omega
  · have h := count_eq_walk B 8
    have v : total (walk B 8) = 609 := by decide
    change (count B 11 : Int) = _ at h
    omega

#print axioms length_eleven_classifies
#print axioms sharp_witness
#print axioms ok_iff_avoids
#print axioms words_count

end Avoidance.Words
