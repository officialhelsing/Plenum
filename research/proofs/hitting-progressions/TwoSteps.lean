import Density
namespace ProgressionBound

def mark (M P x : Nat) : Nat :=
  if ((x+1)*M)%P < M then 1 else 0

theorem binary_mark (M P : Nat) : Binary (mark M P) := by
  intro i
  unfold mark
  split <;> omega

theorem carry {r s P : Nat} (lo : r<P) (small : s≤P) (cross : P≤r+s) :
    (r+s)%P=r+s-P := by
  rw [Nat.mod_eq_sub_mod cross, Nat.mod_eq_of_lt (by omega : r+s-P<P)]

theorem mark_count {M P : Nat} (hp : 0<P) (le : M≤P) (n : Nat) :
    P * total n (mark M P) + (n*M)%P = n*M := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mod_lt (n*M) hp
    have e : ((n+1)*M)%P = ((n*M)%P+M)%P := by
      rw [Nat.succ_mul,Nat.mod_add_mod]
    rw [total_succ,Nat.mul_add,e,Nat.succ_mul]
    unfold mark at *
    rw [e]
    by_cases cross : P ≤ (n*M)%P+M
    · rw [carry h le cross,if_pos (by omega : (n*M)%P+M-P<M),Nat.mul_one]
      omega
    · rw [Nat.mod_eq_of_lt (show (n*M)%P+M<P by omega),
        if_neg (by omega : ¬(n*M)%P+M<M),Nat.mul_zero]
      omega

theorem mark_hits {M P k d s : Nat} (hp : 0<P) (hk : 0<k)
    (step : (d*M)%P = s%P) (small : s≤M) (le : M≤P)
    (cover : P≤M+(k-1)*s) (x : Nat) : 1 ≤ win (mark M P) d k x := by
  apply Classical.byContradiction
  intro miss
  let z := fun j => ((x+j*d+1)*M)%P
  have outside : ∀ j, j<k → M ≤ z j := by
    intro j hj
    have a := term_le hj (fun i => mark M P (x+i*d))
    by_cases l : z j < M
    · have val : mark M P (x+j*d) = 1 := if_pos l
      rw [val] at a
      exact False.elim (miss a)
    · omega
  have stepEq : ∀ j, z (j+1) = (z j + s)%P := by
    intro j
    unfold z
    rw [show x+(j+1)*d+1=x+j*d+1+d by rw [Nat.succ_mul]; omega,
      Nat.add_mul, Nat.add_mod, step, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_add_mod]
  have grow : ∀ j, j<k → M+j*s ≤ z j := by
    intro j
    induction j with
    | zero => intro _; simpa using outside 0 hk
    | succ j ih =>
      intro hj
      have prior := ih (by omega)
      have limit : z j < P := Nat.mod_lt _ hp
      have next := outside (j+1) hj
      rw [stepEq] at next ⊢
      rw [Nat.succ_mul]
      by_cases cross : P ≤ z j + s
      · rw [carry limit (by omega : s ≤ P) cross] at next
        omega
      · rw [Nat.mod_eq_of_lt (by omega : z j + s < P)]
        omega
  have top := grow (k-1) (by omega)
  have belowP : z (k-1)<P := Nat.mod_lt _ hp
  omega

def pairSteps (k t d : Nat) : Prop := d=1 ∨ d=k*t

theorem sharp_pair (k t : Nat) (hk : 0<k) :
    let M := 1+(k-1)*t
    let P := 1+(k-1)*t*k
    (∀ h, Hits h (pairSteps k t) k → ∀ n,
      M*n ≤ P*total (k*t+k*(k*t)+n) h) ∧
    ∃ g, Binary g ∧ Hits g (pairSteps k t) k ∧
      (∀ i, g (P+i)=g i) ∧
      (∀ n, P*total n g + (n*M)%P=n*M) := by
  let a := (k-1)*t
  let M := 1+a
  let P := 1+a*k
  have hP : 0<P := by unfold P; omega
  have hM : M≤P := by
    have := Nat.mul_le_mul_left a hk
    rw [Nat.mul_one] at this
    unfold M P
    omega
  have cover : P = M+(k-1)*a := by
    unfold P M
    have hh : k*a=(k-1)*a+a := by
      rw [← Nat.succ_mul,show (k-1).succ=k by omega]
    rw [Nat.mul_comm a k]
    omega
  refine ⟨fun h hit => two_step_lower hk hit (Or.inl rfl) (Or.inr rfl),
    mark M P,binary_mark M P,?_,?_,mark_count hP hM⟩
  · intro d hd x
    rcases hd with rfl | rfl
    · have w := Nat.mul_le_mul_left (k-1) (show a≤M by unfold M; omega)
      exact mark_hits (d:=1) (s:=M) hP hk (by simp) (Nat.le_refl _) hM (by omega) x
    · have eq : k*t*M = t*P + a := by
        unfold M P
        have r : k*t = a+t := by
          unfold a
          rw [← Nat.succ_mul,show (k-1).succ=k by omega]
        have u : k*t*a = t*(a*k) := by
          rw [Nat.mul_comm k t, Nat.mul_assoc, Nat.mul_comm k a]
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add t, Nat.mul_one, u]
        omega
      have sm : a ≤ M := by unfold M; omega
      exact mark_hits (s:=a) hP hk (by rw [eq]; simp) sm hM (Nat.le_of_eq cover) x
  · intro i
    change mark M P (P+i)=mark M P i
    unfold mark
    rw [Nat.add_assoc P i 1, Nat.add_mul]
    simp

#print axioms sharp_pair
end ProgressionBound

