import SplitLimit
namespace Avoidance.OpenPair
open Avoidance.Words Avoidance.Overlap Avoidance.LongDelay PowerSeries
noncomputable section

def P (k : ℕ) : Word := List.replicate (k+4) false ++ [true]
def Q (k : ℕ) : Word := List.replicate (k+2) true ++ [false,false,false]
def R (k : ℕ) : Word := false :: true :: (List.replicate (k+1) false ++ [true,true])
def S (k : ℕ) : Word := List.replicate (k+2) true ++ [false,true,false]

/- The run-stripping lemmas are the ones from LongDelay, whose local names
   are private in that edition. -/
theorem shorter_run (b : Bool) (j k : Nat) (h : j < k) (u v : Word) :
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

theorem c_true {r i : Word} (h : r <+: i) : Avoidance.Overlap.C r i = 1 := by
  simp [Avoidance.Overlap.C,flag,indicator,h]

theorem c_false {r i : Word} (h : ¬r <+: i) : Avoidance.Overlap.C r i = 0 := by
  simp [Avoidance.Overlap.C,flag,indicator,h]

theorem corr_run (j : Nat) (b : Bool) (t i : Word)
    (h : ∀ s, 0 < s → s ≤ j → ¬ (List.replicate s b ++ t) <+: i) :
    corr (List.replicate j b ++ t) i = Z^j * corr t i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hc := c_false (h (j+1) (by omega) (by omega))
    rw [List.replicate_succ, List.cons_append] at hc ⊢
    rw [corr, hc, zero_add, ih (fun s hs ht => h s hs (by omega)), pow_succ]
    ring

theorem corr_opposite (k : Nat) (b : Bool) (t i : Word) :
    corr (List.replicate k b ++ t) ((!b)::i) = Z^k * corr t ((!b)::i) := by
  apply corr_run
  intro s hs _
  cases s with
  | zero => omega
  | succ s => cases b <;> simp [List.replicate_succ]

theorem corr_shorter (j k : Nat) (h : j < k) (b : Bool) (t i : Word) :
    corr (List.replicate j b ++ (!b)::t) (List.replicate k b ++ i) =
      Z^j * corr ((!b)::t) (List.replicate k b ++ i) :=
  corr_run _ _ _ _ (fun s _ hs => shorter_run b s k (by omega) t i)

theorem corr_same (k : Nat) (b : Bool) (t : Word) :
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


private theorem p_self (k : ℕ) : corr (P k) (P k) = 1 := by
  have h : corr (P k) (P k) = 1 + Z^(k+4) * corr [true] (P k) :=
    corr_same (k+3) false []
  rw [h]
  simp [P,corr,Avoidance.Overlap.C,flag,indicator,List.replicate_succ]

private theorem q_self (k : ℕ) : corr (Q k) (Q k) = 1 := by
  have h : corr (Q k) (Q k) = 1 + Z^(k+2) * corr [false,false,false] (Q k) :=
    corr_same (k+1) true [false,false]
  rw [h]
  simp [Q,corr,Avoidance.Overlap.C,flag,indicator,List.replicate_succ]

private theorem s_self (k : ℕ) : corr (S k) (S k) = 1 := by
  have h : corr (S k) (S k) = 1 + Z^(k+2) * corr [false,true,false] (S k) :=
    corr_same (k+1) true [true,false]
  rw [h]
  simp [S,corr,Avoidance.Overlap.C,flag,indicator,List.replicate_succ]

private theorem r_self (k : ℕ) : corr (R k) (R k) = 1 := by
  let tail := List.replicate (k+1) false ++ [true,true]
  have a : corr tail (R k) = Z^(k+1) * corr [true,true] (R k) := by
    apply corr_run
    intro s hs _
    obtain ⟨i,rfl⟩ : ∃ i, s=i+1 := ⟨s-1,by omega⟩
    cases i <;> simp [R,List.replicate_succ]
  have b : corr [true,true] (R k) = 0 := by
    simp [R,corr,Avoidance.Overlap.C,flag,indicator]
  have e : Avoidance.Overlap.C (true::tail) (R k) = 0 := c_false (by simp [R])
  change Avoidance.Overlap.C (R k) (R k) + Z * (Avoidance.Overlap.C (true::tail) (R k) +
    Z * corr tail (R k)) = 1
  rw [c_true (List.prefix_refl _),e,a,b]
  ring

def left (k : ℕ) : Pair (k+5) :=
  ⟨P k,Q k,by omega,by simp [P],by simp [Q],
    by simp [P,Q,List.replicate_succ],p_self k,q_self k⟩
def right (k : ℕ) : Pair (k+5) :=
  ⟨R k,S k,by omega,by simp [R],by simp [S],
    by simp [R,S,List.replicate_succ],r_self k,s_self k⟩

theorem overlaps (k : ℕ) :
    B (left k) = Z^(k+4) ∧ D (left k) = Z^(k+2) + Z^(k+3) + Z^(k+4) ∧
    B (right k) = Z^(k+3) + Z^(k+4) ∧ D (right k) = Z^(k+2) + Z^(k+4) := by
  have pq : corr (P k) (Q k) = Z^(k+4) * corr [true] (Q k) := by
    unfold P Q
    rw [List.replicate_succ (n := k+1),List.cons_append]
    exact corr_opposite (k+4) false _ _
  have qp : corr (Q k) (P k) = Z^(k+2) * corr [false,false,false] (P k) := by
    unfold P Q
    rw [List.replicate_succ (n := k+3),List.cons_append]
    exact corr_opposite (k+2) true _ _
  have sr : corr (S k) (R k) = Z^(k+2) * corr [false,true,false] (R k) :=
    corr_opposite (k+2) true _ _
  have rs : corr (R k) (S k) = Z^(k+3) * corr [true,true] (S k) := by
    let t := List.replicate (k+1) false ++ [true,true]
    have h : corr t (S k) = Z^(k+1) * corr [true,true] (S k) := by
      unfold S
      rw [List.replicate_succ (n := k+1),List.cons_append]
      exact corr_opposite (k+1) false _ _
    have a : Avoidance.Overlap.C (R k) (S k) = 0 := c_false (by simp [R,S,List.replicate_succ])
    have b : Avoidance.Overlap.C (true::t) (S k) = 0 := c_false (by simp [t,S,List.replicate_succ])
    change Avoidance.Overlap.C (R k) (S k) + Z * (Avoidance.Overlap.C (true::t) (S k) +
      Z * corr t (S k)) = _
    rw [a,b,h,pow_succ Z (k+2),pow_succ Z (k+1)]
    ring
  change corr (P k) (Q k) = _ ∧ corr (Q k) (P k) = _ ∧
    corr (R k) (S k) = _ ∧ corr (S k) (R k) = _
  rw [pq,qp,rs,sr]
  simp [P,Q,R,S,corr,Avoidance.Overlap.C,flag,indicator,List.replicate_succ,pow_succ]
  all_goals repeat' apply And.intro
  all_goals ring

/-- The same totals hide different assignments to the two directions.
    The count gap at the sharp length is exactly two. -/
theorem split_witness (k : ℕ) :
    (∀ n < 3*k+10, counts (left k) n = counts (right k) n) ∧
      counts (left k) (3*k+10) = counts (right k) (3*k+10) + 2 := by
  obtain ⟨a,b,c,d⟩ := overlaps k
  have eq : total (right k) = total (left k) := by
    rw [total,total,a,b,c,d]
    ring
  have diff : delta (left k) - delta (right k) = Z^(k+2)*Z^(k+3) := by
    rw [delta_eq,delta_eq,a,b,c,d]
    ring
  let N := 3*k+10
  let r := rate (right k)
  let U := den (right k) * den (left k)
  let f := avoid (left k) - avoid (right k)
  have e : U * f = Z^N * r := by
    dsimp only [U,f,r]
    rw [cross _ _ eq,diff]
    have pow : Z^N = Z^(k+5)*Z^(k+2)*Z^(k+3) := by
      rw [← pow_add,← pow_add]; congr 1; dsimp [N]; omega
    rw [pow]
    ring
  have unit : constantCoeff U = 1 := by simp [U,start]
  have low : Low N f := by
    apply cancel_low (a := U) (by rw [unit]; decide)
    rw [e]
    exact shift _ _
  have top : coeff N f = 2 := by
    have t := congrArg (coeff (R := ℤ) N) e
    rw [coeff_X_pow_mul',if_pos (by omega),Nat.sub_self,coeff_zero_eq_constantCoeff_apply,
      coeff_mul,Finset.sum_eq_single (0,N)] at t
    · simpa [unit,coeff_zero_eq_constantCoeff_apply,r,rate_start] using t
    · rintro ⟨i,j⟩ hij hne
      have sum : i+j=N := Finset.mem_antidiagonal.mp hij
      have hj : j < N := by
        by_contra! he
        have : j = N := by omega
        have : i = 0 := by omega
        subst i; subst j; contradiction
      simp [low j hj]
    · simp
  constructor
  · intro n hn
    exact (f_zero _ _ n).mp (low n hn)
  · change counts (left k) N = counts (right k) N + 2
    dsimp only [f] at top
    rw [map_sub,obs,obs] at top
    omega

theorem sharp (k : ℕ) :
    (∀ u v : Pair (k+5), (∀ n ≤ 3*k+10, counts u n = counts v n) →
      ∀ n, counts u n = counts v n) ∧
    (∃ u v : Pair (k+5), (∀ n < 3*k+10, counts u n = counts v n) ∧
      counts u (3*k+10) = counts v (3*k+10) + 2) := by
  refine ⟨?_,left k,right k,split_witness k⟩
  intro u v h
  exact split_cutoff u v (by omega) (fun n hn => h n (by omega))

#print axioms split_witness
#print axioms sharp
end
end Avoidance.OpenPair
