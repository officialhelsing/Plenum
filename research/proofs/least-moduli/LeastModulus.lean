import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace Plenum.FixedCofactor

/-- A modulus in the shifted-divisor criterion, with the cofactor q fixed. -/
def Admits (q p d : ℕ) : Prop :=
  ∃ a u : ℕ, 0 < a ∧ 0 < u ∧ d = 4*a*u ∧ d ∣ q+1 ∧ q ∣ p+a*d

def halfUp (e : ℕ) := (e+1)/2

theorem exponent_pairs {l t q p d : ℕ} (prime : l.Prime) (hq : q+1 = 4*l^t) :
    Admits q p d ↔ ∃ s x : ℕ, x ≤ s ∧ s ≤ t ∧ d = 4*l^s ∧ q ∣ p+4*l^(s+x) := by
  constructor
  · rintro ⟨a,u,_,_,rfl,hd,hit⟩
    rw [hq, Nat.mul_assoc] at hd
    have hv := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp hd
    obtain ⟨s,st,vs⟩ := (Nat.dvd_prime_pow prime).mp hv
    have ha : a ∣ l^s := vs ▸ Nat.dvd_mul_right a u
    obtain ⟨x,xs,ax⟩ := (Nat.dvd_prime_pow prime).mp ha
    refine ⟨s,x,xs,st,by rw [Nat.mul_assoc,vs],?_⟩
    rw [Nat.mul_assoc 4 a u,vs,ax] at hit
    simpa only [pow_add, mul_left_comm, mul_assoc, mul_comm] using hit
  · rintro ⟨s,x,xs,st,rfl,hit⟩
    have prod : l^x * l^(s-x) = l^s := by rw [← pow_add]; congr 1; omega
    refine ⟨l^x,l^(s-x),pow_pos prime.pos _,pow_pos prime.pos _,?_,?_,?_⟩
    · rw [Nat.mul_assoc,prod]
    · rw [hq]; exact Nat.mul_dvd_mul_left 4 (pow_dvd_pow l st)
    · simpa only [pow_add, mul_left_comm, mul_assoc, mul_comm] using hit

/-- The cutoff decision uses at most 2t+1 exponents and no coefficient search. -/
theorem cutoff_iff {l t q p B : ℕ} (prime : l.Prime) (hq : q+1 = 4*l^t) :
    (∃ d ≤ B, Admits q p d) ↔
      ∃ e ≤ 2*t, q ∣ p+4*l^e ∧ 4*l^(halfUp e) ≤ B := by
  constructor
  · rintro ⟨d,db,ok⟩
    obtain ⟨s,x,xs,st,rfl,hit⟩ := (exponent_pairs prime hq).mp ok
    have h : halfUp (s+x) ≤ s := by unfold halfUp; omega
    exact ⟨s+x,by omega,hit,le_trans (Nat.mul_le_mul_left 4
      (Nat.pow_le_pow_right prime.pos h)) db⟩
  · rintro ⟨e,et,hit,db⟩
    refine ⟨_,db,(exponent_pairs prime hq).mpr ⟨halfUp e,e/2,?_,?_,rfl,?_⟩⟩
    · unfold halfUp; omega
    · unfold halfUp; omega
    · have sum : halfUp e + e/2 = e := by unfold halfUp; omega
      rwa [sum]

theorem least_modulus {l t q p r : ℕ} (prime : l.Prime) (hq : q+1 = 4*l^t)
    (rt : r ≤ 2*t) (hit : q ∣ p+4*l^r) (first : ∀ i < r, ¬ q ∣ p+4*l^i) :
    Admits q p (4*l^(halfUp r)) ∧ ∀ d, Admits q p d → 4*l^(halfUp r) ≤ d := by
  constructor
  · apply (exponent_pairs prime hq).mpr
    refine ⟨halfUp r,r/2,?_,?_,rfl,?_⟩
    · unfold halfUp; omega
    · unfold halfUp; omega
    · have sum : halfUp r + r/2 = r := by unfold halfUp; omega
      rwa [sum]
  · intro d ok
    obtain ⟨e,_,he,bound⟩ := (cutoff_iff prime hq).mp ⟨d,le_rfl,ok⟩
    have re : r ≤ e := by
      by_contra! h
      exact first e h he
    have mono : halfUp r ≤ halfUp e := by unfold halfUp; omega
    exact le_trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right prime.pos mono)) bound

private theorem wrap {h q : ℕ} (hq : q+1=2^h) (e : ℕ) :
    2^e ≡ 2^(e%h) [MOD q] := by
  have period : 2^h ≡ 1 [MOD q] := by rw [← hq]; simp [Nat.ModEq]
  have decomp := Nat.mod_add_div e h
  calc
    2^e = 2^(e%h) * (2^h)^(e/h) := by
      rw [← pow_mul, ← pow_add, decomp]
    _ ≡ 2^(e%h) * 1^(e/h) [MOD q] := (period.pow _).mul_left _
    _ = 2^(e%h) := by simp

private theorem distinct {p q t i j : ℕ} (hq : q+1=4*2^(t+1)) (hi : i<t+3) (hj : j<t+3)
    (a : q ∣ p+4*2^i) (b : q ∣ p+4*2^j) : i=j := by
  have h : 4*2^i ≡ 4*2^j [MOD q] :=
    Nat.ModEq.add_left_cancel' p ((Nat.modEq_zero_iff_dvd.mpr a).trans
      (Nat.modEq_zero_iff_dvd.mpr b).symm)
  have inv : 4*2^(t+1) ≡ 1 [MOD q] := by rw [← hq]; simp [Nat.ModEq]
  have cancel : ∀ n : ℕ, (4*2^n)*2^(t+1) ≡ 2^n [MOD q] := by
    intro n
    simpa only [one_mul, mul_right_comm] using inv.mul_right (2^n)
  have same := (cancel i).symm.trans ((h.mul_right _).trans (cancel j))
  have bound (n : ℕ) (hn : n<t+3) : 2^n < q := by
    have small := Nat.pow_le_pow_right (by decide : 0<2) (show n≤t+2 by omega)
    have pos : 0 < 2^t := pow_pos (by decide) _
    simp only [pow_succ] at hq small
    omega
  have eq := same.eq_of_lt_of_lt (bound i hi) (bound j hj)
  exact (Nat.pow_right_injective (by decide : 2 ≤ 2)) eq

/-- Write h=t+3. Exactly one exponent below h can hit any given input. -/
theorem mersenne_spectrum {q p t : ℕ} (hq : q+1=4*2^(t+1)) :
    (∃ d, Admits q p d) ↔ ∃ r, r<t+3 ∧ q ∣ p+4*2^r := by
  constructor
  · rintro ⟨d,ok⟩
    obtain ⟨s,x,_,_,_,hit⟩ := (exponent_pairs Nat.prime_two hq).mp ok
    have hpower : q+1=2^(t+3) := by rw [hq]; simp only [pow_succ]; ring
    have cong := ((wrap hpower (s+x)).mul_left 4).add_left p
    exact ⟨_,Nat.mod_lt _ (by omega),Nat.modEq_zero_iff_dvd.mp
      (cong.symm.trans (Nat.modEq_zero_iff_dvd.mpr hit))⟩
  · rintro ⟨r,hr,hit⟩
    obtain ⟨d,_,ok⟩ := (cutoff_iff Nat.prime_two hq).mpr
      ⟨r,by omega,hit,le_rfl⟩
    exact ⟨d,ok⟩

theorem mersenne_sharp {q p t r : ℕ} (hq : q+1=4*2^(t+1)) (hr : r<t+3)
    (hit : q ∣ p+4*2^r) :
    Admits q p (4*2^(halfUp r)) ∧ (∀ d, Admits q p d → 4*2^(halfUp r) ≤ d) ∧
    (∀ i, i<t+3 → q ∣ p+4*2^i → i=r) := by
  have only (i : ℕ) (ih : i<t+3) (ok : q ∣ p+4*2^i) := distinct hq ih hr ok hit
  have least := least_modulus Nat.prime_two hq (by omega : r≤2*(t+1)) hit (by
    intro i ir ok
    have := only i (by omega) ok
    omega)
  exact ⟨least.1,least.2,only⟩

theorem sharp_uniform_cutoff {q t B : ℕ} (hq : q+1=4*2^(t+1)) :
    (∀ p : ℕ, 0<p → (∃ d, Admits q p d) → ∃ d ≤ B, Admits q p d) ↔
      4*2^(halfUp (t+2)) ≤ B := by
  have pos : 0 < 2^(t+1) := pow_pos (by decide) _
  constructor
  · intro uniform
    have double : 4*2^(t+2) = 2*(q+1) := by rw [hq]; simp only [pow_succ]; ring
    have hit : q ∣ q-2+4*2^(t+2) := ⟨3,by omega⟩
    have h := mersenne_sharp hq (by omega : t+2<t+3) hit
    obtain ⟨d,db,ok⟩ := uniform (q-2) (by omega) ⟨_,h.1⟩
    exact (h.2.1 d ok).trans db
  · intro bound p _ possible
    obtain ⟨r,hr,hit⟩ := (mersenne_spectrum hq).mp possible
    have least := (mersenne_sharp hq hr hit).1
    have mono : halfUp r ≤ halfUp (t+2) := by unfold halfUp; omega
    exact ⟨_, (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 0<2) mono)).trans bound, least⟩

set_option maxRecDepth 4096 in
theorem example_379 : Nat.Prime 127 ∧ Nat.Prime 379 ∧ Admits 127 379 32 ∧
    (∀ d, Admits 127 379 d → 32 ≤ d) ∧
    4*96*12128*18192 = 379*(12128*18192+96*18192+96*12128) := by
  have h := mersenne_sharp (t:=4) (q:=127) (p:=379) (r:=6) (by decide) (by decide) (by decide)
  exact ⟨by decide +kernel,by decide +kernel,h.1,h.2.1,by decide⟩

#print axioms exponent_pairs
#print axioms cutoff_iff
#print axioms least_modulus
#print axioms mersenne_spectrum
#print axioms mersenne_sharp
#print axioms sharp_uniform_cutoff
#print axioms example_379
end Plenum.FixedCofactor
