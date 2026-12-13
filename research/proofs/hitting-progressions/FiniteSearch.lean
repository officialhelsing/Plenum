import TwoSteps

namespace ProgressionBound

/-- Extend a word of exactly n bits by zero. Legality tests only inspect the word. -/
def word {n : Nat} (w : Fin n → Bool) (i : Nat) : Nat :=
  if h : i < n then (w ⟨i,h⟩).toNat else 0

theorem word_binary {n : Nat} (w : Fin n → Bool) : Binary (word w) := by
  intro i
  unfold word
  split
  · rename_i t
    cases w ⟨i,t⟩ <;> decide
  · exact Nat.zero_le _

def BlockMinimum (D : Nat → Prop) (k n a : Nat) : Prop :=
  (∃ w : Fin n → Bool, Legal D k n (word w) ∧ total n (word w) = a) ∧
    ∀ w : Fin n → Bool, Legal D k n (word w) → a ≤ total n (word w)

theorem to_finite {D : Nat → Prop} {k n : Nat} {f : Nat → Nat}
    (hf : Legal D k n f) :
    ∃ w : Fin n → Bool, Legal D k n (word w) ∧ total n (word w) = total n f := by
  let w := fun i : Fin n => decide (f i.val = 1)
  have eq : ∀ i, i < n → word w i = f i := by
    intro i hi
    have l := hf.1 i
    by_cases h : f i=1
    · simp [word,hi,w,h]
    · have hz : f i=0 := by omega
      simp [word,hi,w,hz]
  refine ⟨w,⟨word_binary w,?_⟩,?_⟩
  · intro d hd x hfit
    apply Nat.le_trans (hf.2 d hd x hfit)
    apply total_mono
    intro j hj
    have t := Nat.mul_le_mul_right d (show j≤k-1 by omega)
    exact Nat.le_of_eq (eq (x+j*d) (by omega)).symm
  · exact Nat.le_antisymm (total_mono fun i hi => Nat.le_of_eq (eq i hi))
      (total_mono fun i hi => Nat.le_of_eq (eq i hi).symm)

theorem finite_equivalence {D : Nat → Prop} {k n a : Nat} :
    Minimum D k n a ↔ BlockMinimum D k n a := by
  constructor
  · rintro ⟨⟨f,hf,eq⟩,s⟩
    obtain ⟨w,h,e⟩ := to_finite hf
    exact ⟨⟨w,h,e.trans eq⟩,fun w => s (word w)⟩
  · rintro ⟨⟨w,hw,eq⟩,s⟩
    refine ⟨⟨word w,hw,eq⟩,?_⟩
    intro f hf
    obtain ⟨v,h,e⟩ := to_finite hf
    rw [← e]
    exact s v h

/-- Convert the displaced prefix bound to a uniform fixed counting error. -/
theorem remove_offset {A B s : Nat} {h : Nat → Nat}
    (count : ∀ n, A*n ≤ B*total (s+n) h) (n : Nat) :
    A*n ≤ B*total n h + A*s := by
  by_cases small : n<s
  · have := Nat.mul_le_mul_left A (Nat.le_of_lt small)
    omega
  have eq := Nat.add_sub_of_le (show s≤n by omega)
  have bound := count (n-s)
  rw [eq] at bound
  have e : A*n=A*s + A*(n-s) := by rw [← Nat.mul_add,eq]
  omega

theorem pair_counts (k t : Nat) (hk : 0 < k) :
    let M := 1+(k-1)*t
    let P := 1+(k-1)*t*k
    (∀ h, Hits h (pairSteps k t) k → ∀ n,
      M*n ≤ P*total n h + M*(k*t+k*(k*t))) ∧
    ∃ g, Binary g ∧ Hits g (pairSteps k t) k ∧
      (∀ i, g (P+i)=g i) ∧
      (∀ n, M*n ≤ P*total n g + P ∧ P*total n g ≤ M*n + P) := by
  obtain ⟨lo,g,hg,hit,per,c⟩ := sharp_pair k t hk
  refine ⟨fun h hh => remove_offset (lo h hh),g,hg,hit,per,?_⟩
  intro n
  have e := c n
  have h := Nat.mod_lt (n*(1+(k-1)*t)) (show 0<1+(k-1)*t*k by omega)
  rw [Nat.mul_comm (1+(k-1)*t) n]
  omega

#print axioms finite_equivalence
#print axioms pair_counts
end ProgressionBound

