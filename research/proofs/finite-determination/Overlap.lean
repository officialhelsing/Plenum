import Delay
import OverlapLib.Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination

/-! The two-word correlation identity as an equality of series counting literal words.
The local replay rebuilds missing bundled mathlib modules in a local library directory.
The proof uses prefix cylinders and the first forbidden occurrence seen from the right. -/
namespace Avoidance.Overlap
open Avoidance.Words
open PowerSeries

abbrev Series := PowerSeries ℤ
noncomputable abbrev Z := (PowerSeries.X : Series)

def Safe (p q w : Word) : Prop := ¬ p <:+: w ∧ ¬ q <:+: w

noncomputable section
open Classical

def indicator (P : Prop) : ℤ := if P then 1 else 0

def good (p q r w : Word) : ℤ := indicator (r <+: w ∧ Safe p q w)
def hit (p q i w : Word) : ℤ := indicator (w ≠ [] ∧ i <+: w ∧ Safe p q w.tail)
def flag (r i : Word) : ℤ := indicator (r <+: i)

def bump (a : Bool) (f : Word → ℤ) : Word → ℤ
  | [] => 0
  | b::t => if a = b then f t else 0

def mass (f : Word → ℤ) : Series := PowerSeries.mk fun n => ((words n).map f).sum

def G (p q r : Word) := mass (good p q r)
def H (p q i : Word) := mass (hit p q i)
def C (r i : Word) : Series := PowerSeries.C (flag r i)

private theorem safe_cons (p q : Word) (x : Bool) (t : Word) :
    Safe p q (x::t) ↔ Safe p q t ∧ ¬p <+: x::t ∧ ¬q <+: x::t := by
  simp only [Safe, List.infix_cons_iff, not_or]
  tauto

private theorem point_step (p q : Word) (hlen : p.length = q.length) (hne : p ≠ q)
    (a : Bool) (r : Word) (hr : (a::r).length ≤ p.length) (w : Word) :
    bump a (good p q r) w = good p q (a::r) w +
      flag (a::r) p * hit p q p w + flag (a::r) q * hit p q q w := by
  cases w with
  | nil => simp [good, hit, bump, indicator]
  | cons b t =>
    have shortQ : (a::r).length ≤ q.length := by omega
    have hp (e : p <+: b::t) : ((a::r) <+: p) ↔ ((a::r) <+: b::t) :=
      ⟨fun h => h.trans e, fun h => List.prefix_of_prefix_length_le h e hr⟩
    have hq (e : q <+: b::t) : ((a::r) <+: q) ↔ ((a::r) <+: b::t) :=
      ⟨fun h => h.trans e, fun h => List.prefix_of_prefix_length_le h e shortQ⟩
    have dis (e : p <+: b::t) (f : q <+: b::t) : False :=
      hne ((List.prefix_of_prefix_length_le e f hlen.le).eq_of_length hlen)
    by_cases v : Safe p q t
    · by_cases e : p <+: b::t
      · have f : ¬ q <+: b::t := dis e
        simp [bump, good, flag, hit, indicator, safe_cons, v, e, f, hp e, List.cons_prefix_cons,
          ite_and]
      · by_cases f : q <+: b::t
        · simp [bump, good, flag, hit, indicator, safe_cons, v, e, f, hq f, List.cons_prefix_cons,
            ite_and]
        · simp [bump, good, flag, hit, indicator, safe_cons, v, e, f, List.cons_prefix_cons,
            ite_and]
    · simp [bump, good, flag, hit, indicator, safe_cons, v]

private theorem sum_add (ws : List Word) (f g : Word → ℤ) :
    (ws.map (fun w => f w + g w)).sum = (ws.map f).sum + (ws.map g).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_scale (ws : List Word) (c : ℤ) (f : Word → ℤ) :
    (ws.map (fun w => c * f w)).sum = c * (ws.map f).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [ih, mul_add]

private theorem mass_add (f g : Word → ℤ) :
    mass (fun w => f w + g w) = mass f + mass g := by
  ext n
  simp only [mass, coeff_mk, map_add, sum_add]

private theorem mass_scale (c : ℤ) (f : Word → ℤ) :
    mass (fun w => c * f w) = PowerSeries.C c * mass f := by
  ext n
  simp only [mass, sum_scale, PowerSeries.coeff_C_mul, coeff_mk]

private theorem mass_bump (a : Bool) (f : Word → ℤ) : mass (bump a f) = Z * mass f := by
  ext n
  cases n with
  | zero => simp [mass, words, bump]
  | succ n =>
    rw [coeff_succ_X_mul]
    cases a <;> simp [mass, words, List.map_map, Function.comp_def, bump]

private theorem prefix_step (p q : Word) (hlen : p.length = q.length) (hne : p ≠ q)
    (a : Bool) (r : Word) (hr : (a::r).length ≤ p.length) :
    Z * G p q r = G p q (a::r) + C (a::r) p * H p q p + C (a::r) q * H p q q := by
  unfold G H C
  rw [← mass_bump, ← mass_scale, ← mass_scale, ← mass_add, ← mass_add]
  exact congrArg mass (funext (point_step p q hlen hne a r hr))

/-- Polynomial in the shift marking each nonempty suffix of r that is a prefix of i. -/
def corr : Word → Word → Series
  | [], _ => 0
  | a::r, i => C (a::r) i + Z * corr r i

theorem prefix_equation (p q r : Word) (hlen : p.length = q.length) (hne : p ≠ q)
    (hr : r.length ≤ p.length) :
    Z ^ r.length * G p q [] = G p q r + corr r p * H p q p + corr r q * H p q q := by
  induction r with
  | nil => simp [corr]
  | cons a r ih =>
    have h := ih (by simp at hr; omega)
    have step := prefix_step p q hlen hne a r hr
    simp only [List.length_cons, pow_succ, corr]
    linear_combination Z * h + step

private theorem forbidden_prefix (p q : Word) :
    G p q p = 0 ∧ G p q q = 0 := by
  have annihilate (r : Word) (hr : r = p ∨ r = q) (w : Word) : good p q r w = 0 := by
    simp only [good, indicator, ite_eq_right_iff]
    rintro ⟨hp,hs⟩
    rcases hr with rfl | rfl
    · exact (hs.1 hp.isInfix).elim
    · exact (hs.2 hp.isInfix).elim
  have pzero : good p q p = fun _ => 0 := funext (annihilate p (Or.inl rfl))
  have qzero : good p q q = fun _ => 0 := funext (annihilate q (Or.inr rfl))
  constructor <;> ext n <;> simp [G, mass, pzero, qzero]

private def emptyWord (w : Word) : ℤ := indicator (w = [])

private theorem split_letter (p q : Word) (hp : p ≠ []) (hq : q ≠ []) (w : Word) :
    good p q [] w = emptyWord w + good p q [false] w + good p q [true] w := by
  cases w with
  | nil => simp [emptyWord, good, Safe, indicator, hp, hq]
  | cons a w => cases a <;> simp [emptyWord, good, indicator]

private theorem mass_empty : mass emptyWord = 1 := by
  ext n
  cases n with
  | zero => simp [emptyWord, mass, words, indicator]
  | succ n => simp [emptyWord, mass, words, indicator, List.map_map, Function.comp_def,
      coeff_one]

private theorem first_letters (i : Word) (hi : i ≠ []) : C [false] i + C [true] i = 1 := by
  cases i with
  | nil => contradiction
  | cons a t => cases a <;> simp [C, flag, indicator]

theorem extension_equation (p q : Word) (hp : p ≠ []) (hlen : p.length = q.length)
    (hne : p ≠ q) : (1-2*Z)*G p q [] + H p q p + H p q q = 1 := by
  have hq : q ≠ [] := fun h => hp (List.length_eq_zero_iff.mp (by simpa [h] using hlen))
  have hl : 1 ≤ p.length := List.length_pos_iff.mpr hp
  have partition : G p q [] = 1 + G p q [false] + G p q [true] := by
    rw [← mass_empty]
    unfold G
    rw [← mass_add, ← mass_add]
    exact congrArg mass (funext (split_letter p q hp hq))
  have f := prefix_step p q hlen hne false [] hl
  have t := prefix_step p q hlen hne true [] hl
  linear_combination partition - f - t - H p q p * (first_letters p hp) -
    H p q q * (first_letters q hq)

def determinant (p q : Word) : Series := corr p p * corr q q - corr p q * corr q p
def signedSum (p q : Word) : Series := corr p p + corr q q - corr p q - corr q p
def denominator (p q : Word) : Series :=
  (1 - 2*Z)*determinant p q + Z^p.length * signedSum p q

/-- The ordinary series G for literal avoiding words satisfies the two-pattern
correlation identity for every distinct pair of positive equal-length words. -/
theorem correlation_identity (p q : Word) (hp : p ≠ []) (hlen : p.length = q.length)
    (hne : p ≠ q) : denominator p q * G p q [] = determinant p q := by
  obtain ⟨gp,gq⟩ := forbidden_prefix p q
  have e₁ := prefix_equation p q p hlen hne (le_refl _)
  have e₂ := prefix_equation p q q hlen hne hlen.ge
  rw [gp, zero_add] at e₁
  rw [gq, zero_add, ← hlen] at e₂
  unfold denominator signedSum determinant
  linear_combination (corr p p * corr q q - corr p q * corr q p) *
    (extension_equation p q hp hlen hne) +
    (corr q q - corr q p) * e₁ + (corr p p - corr p q) * e₂

#print axioms correlation_identity

end
end Avoidance.Overlap
