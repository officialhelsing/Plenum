import Overlap

namespace Avoidance.LongDelay
open Avoidance.Words Avoidance.Overlap PowerSeries
noncomputable section

def A₁ (k : Nat) : Word := List.replicate (k+2) false ++ [true,false]
def A₂ (k : Nat) : Word := true :: (List.replicate (k+1) false ++ [true,true])
def B₁ (k : Nat) : Word := List.replicate (k+3) false ++ [true]
def B₂ (k : Nat) : Word := List.replicate (k+2) true ++ [false,false]

private theorem shorter_run (b : Bool) (j k : Nat) (h : j < k) (u v : Word) :
    ¬ (List.replicate j b ++ (!b)::u) <+: (List.replicate k b ++ v) := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => cases b <;> simp [List.replicate_succ]
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k => simpa [List.replicate_succ] using ih k (by omega)

private theorem c_true {r i : Word} (h : r <+: i) : Avoidance.Overlap.C r i = 1 := by
  simp [Avoidance.Overlap.C,flag,indicator,h]

private theorem c_false {r i : Word} (h : ¬r <+: i) : Avoidance.Overlap.C r i = 0 := by
  simp [Avoidance.Overlap.C,flag,indicator,h]

private theorem corr_run (j : Nat) (b : Bool) (t i : Word)
    (h : ∀ s, 0 < s → s ≤ j → ¬ (List.replicate s b ++ t) <+: i) :
    corr (List.replicate j b ++ t) i = Z^j * corr t i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hc := c_false (h (j+1) (by omega) (by omega))
    rw [List.replicate_succ, List.cons_append] at hc ⊢
    rw [corr, hc, zero_add, ih (fun s hs ht => h s hs (by omega)), pow_succ]
    ring

private theorem corr_opposite (k : Nat) (b : Bool) (t i : Word) :
    corr (List.replicate k b ++ t) ((!b)::i) = Z^k * corr t ((!b)::i) := by
  apply corr_run
  intro s hs _
  cases s with
  | zero => omega
  | succ s => cases b <;> simp [List.replicate_succ]

private theorem corr_shorter (j k : Nat) (h : j < k) (b : Bool) (t i : Word) :
    corr (List.replicate j b ++ (!b)::t) (List.replicate k b ++ i) =
      Z^j * corr ((!b)::t) (List.replicate k b ++ i) :=
  corr_run _ _ _ _ (fun s _ hs => shorter_run b s k (by omega) t i)

private theorem corr_same (k : Nat) (b : Bool) (t : Word) :
    let p := List.replicate (k+1) b ++ (!b)::t
    corr p p = 1 + Z^(k+1) * corr ((!b)::t) p := by
  dsimp only
  generalize h : List.replicate (k+1) b ++ (!b)::t = p
  conv => lhs; lhs; rw [← h, List.replicate_succ, List.cons_append]
  rw [corr, c_true (by simp [← h, List.replicate_succ])]
  have sh := corr_shorter k (k+1) (by omega) b t ((!b)::t)
  rw [h] at sh
  rw [sh, pow_succ]
  ring

private theorem A_rows (k : Nat) :
    corr (A₁ k) (A₁ k) = 1+Z^(k+3) ∧ corr (A₁ k) (A₂ k) = Z^(k+2) ∧
    corr (A₂ k) (A₁ k) = 0 ∧ corr (A₂ k) (A₂ k) = 1+Z^(k+3) := by
  have aa := corr_same (k+1) false [false]
  have ab := corr_opposite (k+2) false [true,false] (List.replicate (k+1) false ++ [true,true])
  have ba := corr_shorter (k+1) (k+2) (by omega) false [true] [true,false]
  have bb := corr_opposite (k+1) false [true,true] (List.replicate (k+1) false ++ [true,true])
  change corr (A₁ k) (A₁ k) = 1 + Z^(k+2) * corr [true,false] (A₁ k) at aa
  change corr (A₁ k) (A₂ k) = Z^(k+2) * corr [true,false] (A₂ k) at ab
  change corr (List.replicate (k+1) false ++ [true,true]) (A₁ k) =
    Z^(k+1) * corr [true,true] (A₁ k) at ba
  change corr (List.replicate (k+1) false ++ [true,true]) (A₂ k) =
    Z^(k+1) * corr [true,true] (A₂ k) at bb
  have aab : corr [true,false] (A₁ k) = Z := by
    simp [corr,Avoidance.Overlap.C,flag,indicator,A₁,List.replicate_succ]
  have abb : corr [true,false] (A₂ k) = 1 := by
    simp [corr,Avoidance.Overlap.C,flag,indicator,A₂,List.replicate_succ]
  have bab : corr [true,true] (A₁ k) = 0 := by
    simp [corr,Avoidance.Overlap.C,flag,indicator,A₁,List.replicate_succ]
  have bbb : corr [true,true] (A₂ k) = Z := by
    simp [corr,Avoidance.Overlap.C,flag,indicator,A₂,List.replicate_succ]
  refine ⟨?_,by rw [ab,abb,mul_one],?_,?_⟩
  · rw [aa,aab,pow_succ Z (k+2)]
  · change Avoidance.Overlap.C (A₂ k) (A₁ k) + Z * corr _ _ = 0
    have h : Avoidance.Overlap.C (A₂ k) (A₁ k) = 0 :=
      c_false (by simp [A₁,A₂,List.replicate_succ])
    rw [h, ba, bab]; ring
  · change Avoidance.Overlap.C (A₂ k) (A₂ k) + Z * corr _ _ = _
    rw [c_true (List.prefix_refl _),bb,bbb,pow_succ Z (k+2),pow_succ Z (k+1)]
    ring

private theorem B_rows (k : Nat) :
    corr (B₁ k) (B₁ k) = 1 ∧ corr (B₁ k) (B₂ k) = Z^(k+3) ∧
    corr (B₂ k) (B₁ k) = Z^(k+2)+Z^(k+3) ∧ corr (B₂ k) (B₂ k) = 1 := by
  have aa := corr_same (k+2) false []
  have bb := corr_same (k+1) true [false]
  change corr (B₁ k) (B₁ k) = 1 + Z^(k+3) * corr [true] (B₁ k) at aa
  change corr (B₂ k) (B₂ k) = 1 + Z^(k+2) * corr [false,false] (B₂ k) at bb
  have ab : corr (B₁ k) (B₂ k) = Z^(k+3) * corr [true] (B₂ k) := by
    unfold B₁ B₂
    exact corr_opposite _ false _ (List.replicate (k+1) true ++ [false,false])
  have ba : corr (B₂ k) (B₁ k) = Z^(k+2) * corr [false,false] (B₁ k) := by
    unfold B₁ B₂
    exact corr_opposite _ true _ (List.replicate (k+2) false ++ [true])
  have h₁ : corr [true] (B₁ k) = 0 := by
    simp [corr,Avoidance.Overlap.C,flag,indicator,B₁,List.replicate_succ]
  have h₂ : corr [true] (B₂ k) = 1 := by
    simp [corr,Avoidance.Overlap.C,flag,indicator,B₂,List.replicate_succ]
  have h₃ : corr [false,false] (B₁ k) = 1+Z := by
    simp [corr,Avoidance.Overlap.C,flag,indicator,B₁,List.replicate_succ]
  have h₄ : corr [false,false] (B₂ k) = 0 := by
    simp [corr,Avoidance.Overlap.C,flag,indicator,B₂,List.replicate_succ]
  rw [aa,ab,ba,bb,h₁,h₂,h₃,h₄,pow_succ Z (k+2)]
  simp [mul_add]

private theorem first_coeff {u d : Series} {N : Nat}
    (unit : constantCoeff u = 1) (prod : u * d = Z^N) :
    ∀ n, n ≤ N → coeff n d = if n = N then 1 else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have top := congrArg (coeff (R := ℤ) n) prod
    rw [coeff_X_pow, coeff_mul, Finset.sum_eq_single (0,n)] at top
    · simpa [coeff_zero_eq_constantCoeff_apply, unit] using top
    · rintro ⟨i,j⟩ hij hne
      have sum : i+j = n := Finset.mem_antidiagonal.mp hij
      have hj : j < n := by
        by_contra! he
        have : j = n := by omega
        have : i = 0 := by omega
        subst i; subst j; contradiction
      rw [ih j hj (by omega), if_neg (by omega), mul_zero]
    · simp

private theorem product_witness (k : Nat) :
    let u := denominator (A₁ k) (A₂ k) * denominator (B₁ k) (B₂ k)
    constantCoeff u = 1 ∧
    u * (G (B₁ k) (B₂ k) [] - G (A₁ k) (A₂ k) []) = Z^(4*k+11) := by
  dsimp only
  obtain ⟨aa,ab,ba,bb⟩ := A_rows k
  obtain ⟨cc,cd,dc,dd⟩ := B_rows k
  have al : (A₁ k).length = k+4 := by simp [A₁]
  have ar : (A₂ k).length = k+4 := by simp [A₂]
  have bl : (B₁ k).length = k+4 := by simp [B₁]
  have br : (B₂ k).length = k+4 := by simp [B₂]
  have ha : A₁ k ≠ A₂ k := by simp [A₁,A₂,List.replicate_succ]
  have hb : B₁ k ≠ B₂ k := by simp [B₁,B₂,List.replicate_succ]
  have ea := correlation_identity (A₁ k) (A₂ k) (by simp [A₁]) (al.trans ar.symm) ha
  have eb := correlation_identity (B₁ k) (B₂ k) (by simp [B₁]) (bl.trans br.symm) hb
  constructor
  · simp [denominator,determinant,al,bl,aa,ab,ba,bb,cc,cd,dc,dd,Z,map_pow]
  · calc
      _ = denominator (A₁ k) (A₂ k) * determinant (B₁ k) (B₂ k) -
          denominator (B₁ k) (B₂ k) * determinant (A₁ k) (A₂ k) := by
        linear_combination denominator (A₁ k) (A₂ k) * eb - denominator (B₁ k) (B₂ k) * ea
      _ = Z^(k+4) * (Z^(k+3) * (Z^(k+2))^2) := by
        simp only [denominator,determinant,signedSum,al,bl,aa,ab,ba,bb,cc,cd,dc,dd]
        ring
      _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega

/-- Literal count of length-n binary words avoiding both patterns. -/
noncomputable def literal (p q : Word) (n : Nat) : Nat :=
  (words n).countP (fun w => @decide (Safe p q w) (Classical.propDecidable _))

theorem coeff_literal (p q : Word) (n : Nat) : coeff n (G p q []) = (literal p q n : ℤ) := by
  classical
  simp only [G,mass,coeff_mk,literal]
  induction words n with
  | nil => rfl
  | cons w ws ih =>
    by_cases h : Safe p q w <;> simp [good,indicator,h,ih,add_comm]

/-- For m = k+4, the two explicit dictionaries first separate at 4m−5, by one. -/
theorem first_divergence (k : Nat) :
    (∀ n, n < 4*k+11 → literal (A₁ k) (A₂ k) n = literal (B₁ k) (B₂ k) n) ∧
    literal (B₁ k) (B₂ k) (4*k+11) = literal (A₁ k) (A₂ k) (4*k+11) + 1 := by
  obtain ⟨unit,prod⟩ := product_witness k
  have h := first_coeff unit prod
  constructor
  · intro n hn
    have e := h n hn.le
    rw [map_sub, coeff_literal, coeff_literal, if_neg (by omega)] at e
    omega
  · have e := h (4*k+11) (le_refl _)
    rw [map_sub, coeff_literal, coeff_literal, if_pos rfl] at e
    omega

#print axioms first_divergence

end
end Avoidance.LongDelay
