import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/- A finite-injection valuation estimate and the nonvanishing of the
labelled coefficient. The coding interpretation is proved in the article. -/
namespace ProjectiveBatch

def points (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => 1 + q * points q s

theorem points_mod_four (l s : ℕ) :
    ∃ k, points (2 ^ (l + 2)) (s + 1) = 1 + 4 * k := by
  refine ⟨2 ^ l * points (2 ^ (l + 2)) s, ?_⟩
  conv_lhs => unfold points
  ring

theorem val_next {N : ℕ} (h : ∃ k, N = 1 + 4*k) :
    padicValNat 2 (N + 1) = 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [show 1+4*k+1 = 2*(1+2*k) by omega,
    padicValNat.mul (by decide) (by omega),
    padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 1+2*k)]
  simp

theorem shifted_bound {N l j : ℕ} (hl : 2 ≤ l)
    (hN : padicValNat 2 (N+1) = 1)
    (lower : ∀ k, k ≤ N → padicValNat 2 (N.descFactorial k) ≤ l*k)
    (hj : 0 < j) (hupper : j ≤ N+1) :
    padicValNat 2 ((N+1).descFactorial j) < l*j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hk : k ≤ N := by omega
  have valid := (Nat.descFactorial_pos.mpr hk).ne'
  rw [Nat.succ_descFactorial_succ, padicValNat.mul (by omega) valid, hN, Nat.mul_succ]
  have := lower k hk
  omega

private def negligible (r : ℚ) : Prop := r = 0 ∨ 0 < padicValRat 2 r

private theorem negligible_add {a b : ℚ} (ha : negligible a) (hb : negligible b) :
    negligible (a+b) := by
  rcases ha with rfl | ha
  · simpa [negligible] using hb
  rcases hb with rfl | hb
  · simpa [negligible] using Or.inr ha
  by_cases hz : a+b=0
  · exact Or.inl hz
  · exact Or.inr (lt_of_lt_of_le (lt_min ha hb) (padicValRat.min_le_padicValRat_add hz))

private theorem negligible_sum {ι : Type*} (S : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ S, negligible (f i)) : negligible (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [negligible]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact negligible_add (hf a (by simp)) (ih (fun i hi => hf i (by simp [hi])))

def correction (M l j : ℕ) (w : ℤ) : ℚ :=
  ((2:ℚ)^l)^j * w / (M.descFactorial j : ℚ)

private theorem negligible_correction {M l j : ℕ} (w : ℤ) (hj : j ≤ M)
    (h : padicValNat 2 (M.descFactorial j) < l*j) :
    negligible (correction M l j w) := by
  by_cases hw : w = 0
  · simp [hw, correction, negligible]
  have hd : (M.descFactorial j : ℚ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hj).ne'
  have hn : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  have hv : 0 ≤ padicValRat 2 (w : ℚ) := by simp [padicValRat.of_int, padicValInt]
  right
  rw [correction, padicValRat.div (mul_ne_zero (by positivity) hn) hd,
    padicValRat.mul (by positivity) hn, padicValRat.pow, padicValRat.pow,
    padicValRat.of_nat]
  have htwo : padicValRat 2 (2:ℚ) = 1 := padicValRat.self (by decide)
  rw [htwo, mul_one, mul_comm (j:ℤ) (l:ℤ)]
  exact sub_pos.mpr (lt_of_lt_of_le (by exact_mod_cast h) (le_add_of_nonneg_right hv))

/-- Any finite coefficient expansion of the indicated form survives cancellation.
The signed integer weights can be arbitrary, including zero. -/
theorem normalized_nonzero {ι : Type*} (S : Finset ι) (deg : ι → ℕ)
    (weight : ι → ℤ) (l s : ℕ)
    (lower : ∀ k, k ≤ points (2^(l+2)) (s+1) →
      padicValNat 2 ((points (2^(l+2)) (s+1)).descFactorial k) ≤ (l+2)*k)
    (rangeJ : ∀ i ∈ S, 0 < deg i ∧ deg i ≤ points (2^(l+2)) (s+1)+1) :
    1 + ∑ i ∈ S, correction (points (2^(l+2)) (s+1)+1) (l+2) (deg i) (weight i) ≠ 0 := by
  have small := negligible_sum S _ (fun i hi =>
    negligible_correction (weight i) (rangeJ i hi).2
      (shifted_bound (by omega) (val_next (points_mod_four l s)) lower
        (rangeJ i hi).1 (rangeJ i hi).2))
  intro vanish
  have hs : (∑ i ∈ S, correction (points (2^(l+2)) (s+1)+1) (l+2) (deg i) (weight i)) = -1 := by linarith
  rw [hs] at small
  simp [negligible] at small

#print axioms points_mod_four
#print axioms shifted_bound
#print axioms normalized_nonzero

/-- Expanding partial injections row by row. A skipped row contributes 1.
The argument d counts fixed labelled columns. The completion factor at a leaf
is 1/(M)_d, multiplied by the d powers of the field size. -/
noncomputable def rook {α : Type*} [DecidableEq α] (M l : ℕ) :
    List (α → ℤ) → Finset α → ℕ → ℚ
  | [], _, d => correction M l d 1
  | a :: rows, S, d => rook M l rows S d +
      ∑ x ∈ S, (a x : ℚ) * rook M l rows (S.erase x) (d+1)

private theorem negligible_int_mul (w : ℤ) {r : ℚ} (h : negligible r) :
    negligible ((w : ℚ)*r) := by
  rcases h with rfl | h
  · simp [negligible]
  by_cases hw : w=0
  · simp [hw,negligible]
  have hr : r ≠ 0 := by intro hz; simp [hz] at h
  have hwq : (w:ℚ) ≠ 0 := by exact_mod_cast hw
  right
  rw [padicValRat.mul hwq hr]
  have : 0 ≤ padicValRat 2 (w:ℚ) := by simp [padicValRat.of_int, padicValInt]
  omega

private theorem rook_close {α : Type*} [DecidableEq α] {M l : ℕ}
    (bound : ∀ j, 0 < j → j ≤ M → padicValNat 2 (M.descFactorial j) < l*j)
    (rows : List (α → ℤ)) (S : Finset α) (d : ℕ) (room : d + S.card ≤ M) :
    negligible (rook M l rows S d - if d=0 then 1 else 0) := by
  induction rows generalizing S d with
  | nil =>
    by_cases hd : d=0
    · simp [hd,rook,correction,negligible]
    · simpa [rook, hd] using negligible_correction (M:=M) (l:=l) 1 (by omega : d ≤ M)
        (bound d (by omega) (by omega))
  | cons row rows ih =>
    rw [rook, add_sub_right_comm]
    apply negligible_add (ih S d room)
    apply negligible_sum
    intro x hx
    apply negligible_int_mul
    have := ih (S.erase x) (d+1) (by rw [Finset.card_erase_of_mem hx]; have := Finset.card_pos.mpr ⟨x,hx⟩; omega)
    simpa using this

theorem rook_nonzero {α : Type*} [DecidableEq α] (l s : ℕ)
    (lower : ∀ k, k ≤ points (2^(l+2)) (s+1) →
      padicValNat 2 ((points (2^(l+2)) (s+1)).descFactorial k) ≤ (l+2)*k)
    (rows : List (α → ℤ)) (S : Finset α)
    (hc : S.card = points (2^(l+2)) (s+1)+1) :
    rook (points (2^(l+2)) (s+1)+1) (l+2) rows S 0 ≠ 0 := by
  have h := rook_close (fun _ hj hu =>
    shifted_bound (by omega) (val_next (points_mod_four l s)) lower hj hu) rows S 0 (by omega)
  intro hzero
  simp [hzero,negligible] at h

#print axioms rook_nonzero

private theorem points_lt_pow (q a : ℕ) (hq : 2 ≤ q) : points q a < q^a := by
  induction a with
  | zero => simp [points]
  | succ a ih =>
    rw [points, pow_succ]
    have := Nat.mul_le_mul_left q (Nat.succ_le_of_lt ih)
    nlinarith

private theorem points_add (q a b : ℕ) :
    points q (a+b) = points q a + q^a * points q b := by
  induction a with
  | zero => simp [points]
  | succ a ih => rw [Nat.succ_add, points, ih, points, pow_succ]; ring

/-- A factor i with valuation exceeding e*a determines an earlier index
of valuation exactly e*a. That index recovers a and then i. -/
private theorem slot_value {e s i a : ℕ} (he : 0 < e)
    (hi : i < points (2^e) s)
    (hd : e*a < padicValNat 2 (points (2^e) s-i)) :
    points (2^e) a ≤ i ∧ padicValNat 2 (i-points (2^e) a) = e*a := by
  let q := 2^e
  change i < points q s at hi
  have hq : 2 ≤ q := by exact Nat.le_self_pow (by omega) 2
  have ht : 0 < q^a := by positivity
  have hp : 2 * q^a ∣ points q s - i := by
    have := (pow_dvd_pow 2 (Nat.succ_le_of_lt hd)).trans
      (pow_padicValNat_dvd : 2^(padicValNat 2 (points q s-i)) ∣ points q s-i)
    simpa [q, pow_mul, pow_succ, Nat.mul_comm] using this
  have ha : a < s := by
    by_contra! hs
    have hlarge := Nat.pow_le_pow_right (by omega : 0 < q) hs
    have hsmall := points_lt_pow q s hq
    have hpos : 0 < points q s-i := by change i < points q s at hi; omega
    have := Nat.le_of_dvd hpos hp
    omega
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt ha)
  have decomp : points q s = points q a + q^a + (2*q^a)*(2^(e-1)*points q b) := by
    rw [show s=a+(b+1) by omega, points_add, points]
    have heq : q = 2*2^(e-1) := by
      calc q = 2^((e-1)+1) := by dsimp [q]; congr 1; omega
           _ = _ := by rw [pow_succ, Nat.mul_comm]
    conv_lhs => arg 2; arg 2; arg 2; arg 1; rw [heq]
    ring
  have hm : i % (2*q^a) = points q a + q^a := by
    have eq := (Nat.modEq_iff_dvd' (by omega : i ≤ points q s)).mpr hp
    change i % (2*q^a) = points q s % (2*q^a) at eq
    rw [eq,decomp,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by have := points_lt_pow q a hq; omega)]
  have hrestore := Nat.mod_add_div i (2*q^a)
  rw [hm] at hrestore
  have hle : points q a ≤ i := by omega
  refine ⟨hle, ?_⟩
  have rep : i - points q a = q^a * (1+2*(i/(2*q^a))) := by
    rw [Nat.sub_eq_iff_eq_add hle]; nlinarith
  rw [rep, padicValNat.mul (by positivity) (by positivity),
    padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 1+2*(i/(2*q^a))), Nat.add_zero]
  simp [q, ← pow_mul]

private theorem val_desc_sum (N k : ℕ) (hk : k ≤ N) :
    padicValNat 2 (N.descFactorial k) = ∑ i ∈ Finset.range k, padicValNat 2 (N-i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, padicValNat.mul (by omega)
      (Nat.descFactorial_pos.mpr (by omega)).ne', Finset.sum_range_succ, ih (by omega)]
    omega

/-- The falling-factorial bound, proved independently by a finite injection. -/
theorem projective_bound (e s k : ℕ) (he : 0 < e) (hk : k ≤ points (2^e) s) :
    padicValNat 2 ((points (2^e) s).descFactorial k) ≤ e*k := by
  let N := points (2^e) s
  let Slots := (i : Fin k) × Fin (padicValNat 2 (N-i.val))
  let dest (u : Slots) : Fin k × Fin e :=
    (⟨u.1.val - points (2^e) (u.2.val/e), by have := u.1.isLt; omega⟩,
     ⟨u.2.val % e, Nat.mod_lt _ he⟩)
  have slot (u : Slots) := slot_value (e:=e) (s:=s) (i:=u.1.val) (a:=u.2.val/e) he
    (lt_of_lt_of_le u.1.isLt hk)
    (lt_of_le_of_lt (Nat.mul_div_le u.2.val e) u.2.isLt)
  have inj : Function.Injective dest := by
    intro u v huv
    have fst := congrArg (fun z : Fin k × Fin e => z.1.val) huv
    have snd := congrArg (fun z : Fin k × Fin e => z.2.val) huv
    dsimp [dest] at fst snd
    have same := congrArg (padicValNat 2) fst
    rw [(slot u).2,(slot v).2] at same
    have quot : u.2.val/e = v.2.val/e := Nat.eq_of_mul_eq_mul_left he same
    rw [quot] at fst
    have su := (slot u).1
    rw [quot] at su
    have sv := (slot v).1
    have fi : u.1.val = v.1.val := by omega
    have fu := Nat.mod_add_div u.2.val e
    have fv := Nat.mod_add_div v.2.val e
    rw [quot,snd] at fu
    have se : u.2.val = v.2.val := by omega
    obtain ⟨i,x⟩ := u
    obtain ⟨j,y⟩ := v
    dsimp at fi se
    cases Fin.ext fi
    cases Fin.ext se
    rfl
  have card := Fintype.card_le_of_injective dest inj
  rw [val_desc_sum _ _ hk, ← Fin.sum_univ_eq_sum_range (fun i => padicValNat 2 (points (2^e) s-i)) k]
  simpa [Slots, N, Fintype.card_sigma, Nat.mul_comm] using card

theorem projective_rook_nonzero {α : Type*} [DecidableEq α] (l s : ℕ)
    (rows : List (α → ℤ)) (S : Finset α)
    (hc : S.card = points (2^(l+2)) (s+1)+1) :
    rook (points (2^(l+2)) (s+1)+1) (l+2) rows S 0 ≠ 0 :=
  rook_nonzero l s (fun k hk => projective_bound _ _ k (by omega) hk) rows S hc

#print axioms projective_bound
#print axioms projective_rook_nonzero

/-- The ordinary weighted permutation sum, computed by expanding a row.
If there are fewer rows than columns, all remaining rows have weight 1. -/
noncomputable def matching {α : Type*} [DecidableEq α] (Q : ℚ) :
    List (α → ℤ) → Finset α → ℚ
  | [], S => S.card.factorial
  | a :: rows, S => ∑ x ∈ S, (1+Q*a x)*matching Q rows (S.erase x)

private theorem skip_uniform {α : Type*} [DecidableEq α] (Q : ℚ)
    (rows : List (α → ℤ)) (S : Finset α) (room : rows.length < S.card) :
    ∑ x ∈ S, matching Q rows (S.erase x) = matching Q rows S := by
  induction rows generalizing S with
  | nil =>
    simp only [matching]
    calc
      _ = ∑ _x ∈ S, (((S.card-1).factorial : ℕ) : ℚ) := by
        apply Finset.sum_congr rfl; intro x hx; rw [Finset.card_erase_of_mem hx]
      _ = _ := by
        have hn : S.card-1+1 = S.card := by change 0 < S.card at room; omega
        have fac := Nat.factorial_succ (S.card-1)
        rw [hn] at fac
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact_mod_cast fac.symm
  | cons a rows ih =>
    simp only [matching]
    rw [Finset.sum_comm' (t':=S) (s':=fun y => S.erase y)
      (fun x y => by simp [Finset.mem_erase, ne_comm]; tauto)]
    apply Finset.sum_congr rfl
    intro y hy
    have swap (x : α) : (S.erase x).erase y = (S.erase y).erase x := by
      ext z; simp only [Finset.mem_erase]; tauto
    simp_rw [swap]
    rw [← Finset.mul_sum, ih (S.erase y) (by rw [Finset.card_erase_of_mem hy]; simp at room; omega)]

private theorem rook_eq_matching {α : Type*} [DecidableEq α] (M l : ℕ)
    (rows : List (α → ℤ)) (S : Finset α) (d : ℕ) (total : d+S.card=M)
    (room : rows.length ≤ S.card) :
    rook M l rows S d = ((2:ℚ)^l)^d * matching ((2:ℚ)^l) rows S / M.factorial := by
  induction rows generalizing S d with
  | nil =>
    simp only [rook,matching,correction,Int.cast_one,mul_one]
    have hp : (M.descFactorial d : ℚ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : d≤M)).ne'
    have hfac := Nat.factorial_mul_descFactorial (by omega : d ≤ M)
    rw [show M-d=S.card by omega] at hfac
    have prodEq : (M.factorial : ℚ) = S.card.factorial * (M.descFactorial d : ℚ) := by exact_mod_cast hfac.symm
    rw [prodEq]
    field_simp
  | cons a rows ih =>
    have hlen : rows.length < S.card := by simpa using room
    rw [rook, ih S d total (by omega), ← skip_uniform ((2:ℚ)^l) rows S hlen, matching]
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rw [ih (S.erase x) (d+1) (by rw [Finset.card_erase_of_mem hx]; omega)
      (by rw [Finset.card_erase_of_mem hx]; omega),pow_succ]
    ring

/-- Nonvanishing of the actual row-expanded permanent for arbitrary integer
perturbations of an all-ones matrix. There is no arithmetic hypothesis. -/
theorem matching_nonzero {α : Type*} [DecidableEq α] (l s : ℕ)
    (rows : List (α → ℤ)) (S : Finset α)
    (hc : S.card = points (2^(l+2)) (s+1)+1) (room : rows.length ≤ S.card) :
    matching ((2:ℚ)^(l+2)) rows S ≠ 0 := by
  have h := projective_rook_nonzero l s rows S hc
  rw [rook_eq_matching _ _ rows S 0 (by omega) room] at h
  aesop

#print axioms matching_nonzero
end ProjectiveBatch
