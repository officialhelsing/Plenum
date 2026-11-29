import Std

namespace Plenum.WindingCuts

universe u v

-- Edge offsets here have not yet been put into a spanning-tree gauge.
theorem proper_iff_edge_lifts {V : Type u} {E : Type v} (src dst : E → V) :
    (∃ c : V → Int, ∀ e, c (dst e) % 3 ≠ c (src e) % 3) ↔
    (∃ h : V → Int, ∃ k : E → Int, ∀ e,
      1 ≤ h (dst e) - h (src e) + 3*k e ∧ h (dst e) - h (src e) + 3*k e ≤ 2) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun e => -((c (dst e) - c (src e)) / 3), ?_⟩
    intro e
    have := hc e
    dsimp only
    omega
  · rintro ⟨h, k, hk⟩
    refine ⟨h, ?_⟩
    intro e
    obtain ⟨hl, hu⟩ := hk e
    omega

theorem center_cycle_cut (f b : Int) (h : 3 ≤ f+b) :
    f-b ≤ 2*((2*f-b)/3) ∧ (f-b = 2*((2*f-b)/3) ↔ f+b = 4) := by omega

theorem triangle_steps (a b c : Int) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (h : (a+b+c)%3 = 0) : a = b ∧ b = c := by omega

-- A midpoint certificate for all split directions of sufficient width.
-- The integer coordinates are centered and scaled. A real midpoint is expressed
-- by 2*p = left+right, so the certificate can be checked with integer arithmetic.
abbrev Point (I : Type u) := I → Int

def dot {I : Type u} (indices : List I) (a p : Point I) : Int :=
  (indices.map (fun i => a i * p i)).sum

def unitSign (x : Int) : Int := if x < 0 then -1 else if 0 < x then 1 else 0
def direction {I : Type u} (a : Point I) : Point I := fun i => unitSign (a i)
def mass {I : Type u} (indices : List I) (a : Point I) := dot indices a (direction a)
def box {I : Type u} (radius : Int) (p : Point I) := ∀ i, -radius ≤ p i ∧ p i ≤ radius

theorem dot_add {I : Type u} (ids : List I) (a p q : Point I) :
    dot ids a (fun i => p i + q i) = dot ids a p + dot ids a q := by
  induction ids with
  | nil => rfl
  | cons i is ih =>
    simp only [dot, List.map_cons, List.sum_cons, Int.mul_add] at ih ⊢
    omega

theorem dot_sub {I : Type u} (ids : List I) (a p q : Point I) :
    dot ids a (fun i => p i - q i) = dot ids a p - dot ids a q := by
  induction ids with
  | nil => rfl
  | cons i is ih =>
    simp only [dot, List.map_cons, List.sum_cons, Int.mul_sub] at ih ⊢
    omega

def survives {I : Type u} (ids : List I) (offset : Point I → Int) (gap radius : Int) :
    Nat → Point I → Prop
  | 0, p => box radius p
  | steps+1, p => ∀ (a : Point I) (lo : Int), gap ≤ mass ids a →
      (((offset a + dot ids a p ≤ lo ∨ lo + gap ≤ offset a + dot ids a p) ∧
        survives ids offset gap radius steps p) ∨
       ∃ l r : Point I, (∀ i, 2*p i = l i + r i) ∧
         offset a + dot ids a l ≤ lo ∧ lo + gap ≤ offset a + dot ids a r ∧
         survives ids offset gap radius steps l ∧ survives ids offset gap radius steps r)

theorem survive_rounds {I : Type u} (ids : List I) (offset : Point I → Int)
    (gap radius : Int) (steps : Nat) (p : Point I) (hp : box (radius - steps) p) :
    survives ids offset gap radius steps p := by
  induction steps generalizing p with
  | zero => simpa [survives] using hp
  | succ s ih =>
    intro a lo hwide
    by_cases outside : offset a + dot ids a p ≤ lo ∨ lo+gap ≤ offset a + dot ids a p
    · left
      refine ⟨outside, ih p ?_⟩
      intro i
      obtain ⟨hl, hr⟩ := hp i
      constructor <;> omega
    · right
      let q := direction a
      have hq (i : I) : -1 ≤ q i ∧ q i ≤ 1 := by
        dsimp [q, direction, unitSign]
        split <;> simp_all
        split <;> omega
      change gap ≤ dot ids a q at hwide
      refine ⟨fun i => p i - q i, fun i => p i + q i, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        dsimp only
        omega
      · rw [dot_sub]
        omega
      · rw [dot_add]
        omega
      · apply ih
        intro i
        obtain ⟨hl, hr⟩ := hp i
        obtain ⟨ql, qr⟩ := hq i
        dsimp only
        constructor <;> omega
      · apply ih
        intro i
        obtain ⟨hl, hr⟩ := hp i
        obtain ⟨ql, qr⟩ := hq i
        dsimp only
        constructor <;> omega

#print axioms proper_iff_edge_lifts
#print axioms center_cycle_cut
#print axioms triangle_steps
#print axioms survive_rounds

end Plenum.WindingCuts
