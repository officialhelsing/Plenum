import NatBus

namespace CutBounds
set_option autoImplicit false
variable {α : Type} {full : Bool} {S T : Set (Wire α)} {p : ℕ}

def indicatorAt (x : α → ℕ) (j : ℕ) : Wire α := fun i => decide (x i = j)
def literalAt (x : α → ℕ) (j : ℕ) (b : Bool) : Wire α :=
  fun i => if b then (x i).testBit j else !((x i).testBit j)
def literals (T : Set (Wire α)) (x : α → ℕ) (w : ℕ) :=
  ∀ j, j < w → ∀ b, literalAt x j b ∈ T

theorem prefixStep (x : α → ℕ) (j : ℕ) :
    indicatorAt x j = gate both (indicatorAt (fun i => x i/2) (j/2))
      (literalAt x 0 (j.testBit 0)) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  by_cases h : j % 2 = 1 <;>
    simp [indicatorAt,literalAt,gate,both,h] <;> omega

/-- Every requested index has an indicator. The same higher prefixes are
shared across all children, including a possible unpaired last child. -/
theorem prefixNet (d : Net full S p T) (hc : hasConst S) (w R : ℕ)
    (x : α → ℕ) (small : ∀ i, x i < 2^w) (lit : literals T x w) :
    ∃ k U, Net full S k U ∧ T ⊆ U ∧ k ≤ p+2*R+w ∧
      ∀ j, j < R → indicatorAt x j ∈ U := by
  induction w generalizing x R with
  | zero =>
    refine ⟨_,T,d,Set.Subset.rfl,by omega,?_⟩
    intro j _
    have z : x = fun _ => 0 := by
      funext i
      have h := small i
      rw [pow_zero] at h
      omega
    rw [z]
    exact retain d (hc (decide (0 = j)))
  | succ w ih =>
    have narrow (i : α) : x i / 2 < 2^w := by
      have h := small i
      rw [pow_succ] at h
      omega
    have next : literals T (fun i => x i/2) w := by
      intro j hj b
      have e : literalAt (fun i => x i/2) j b = literalAt x (j+1) b := by
        funext i
        simp only [literalAt,Nat.testBit_add_one]
      rw [e]
      exact lit (j+1) (by omega) b
    obtain ⟨k,U,e,s,cost,parents⟩ := ih ((R+1)/2) _ narrow next
    have step : ∀ l V j, j < R → Net full S l V → U ⊆ V →
        ∃ W, Net full S (l+1) W ∧ V ⊆ W ∧ indicatorAt x j ∈ W := by
      intro l V j hj f sub
      have a := sub (parents (j/2) (by omega))
      have b := sub (s (lit 0 (by omega) (j.testBit 0)))
      rw [prefixStep x j]
      exact ⟨_, Net.add f (op := both) (Or.inr (Or.inl rfl)) a b,
        Set.subset_insert _ _,Set.mem_insert _ _⟩
    obtain ⟨V,f,sub,all⟩ := makeBits (F := indicatorAt x) (D := 1) e R step
    exact ⟨_,V,f,s.trans sub,by omega,all⟩

theorem polarity (full : Bool) (n : ℕ) :
    ∃ U, Net full (primary full n) n U ∧ literals U (fun i => i.val) n := by
  have baseNet : Net full (primary full n) 0 (primary full n) := .start
  have input (j : ℕ) (hj : j < n) :
      (fun i => i.val.testBit j) ∈ primary full n :=
    Or.inr (Or.inl ⟨⟨j,hj⟩,rfl⟩)
  have one : ∀ k U j, j < n → Net full (primary full n) k U → primary full n ⊆ U →
      ∃ V, Net full (primary full n) (k+1) V ∧ U ⊆ V ∧ (fun i => !(i.val.testBit j)) ∈ V := by
    intro k U j hj d sub
    have h := sub (input j hj)
    exact ⟨_,Net.add d (op := invertBit) (Or.inr (Or.inr (Or.inr rfl))) h h,
      Set.subset_insert _ _,Set.mem_insert _ _⟩
  obtain ⟨V,f,sub,all⟩ := makeBits (F := fun j i => !(i.val.testBit j)) (D := 1) baseNet n one
  rw [one_mul,Nat.zero_add] at f
  refine ⟨V,f,?_⟩
  intro j hj b
  cases b
  · exact all j hj
  · exact sub (input j hj)

def colIdx {n : ℕ} (d : ℕ) (i : Addr n) := i.val % 2^d
def rowIdx {n : ℕ} (d : ℕ) (i : Addr n) := i.val / 2^d

theorem rowAndColumn (full : Bool) (n d R : ℕ) (hd : d ≤ n) :
    ∃ k U, Net full (primary full n) k U ∧ k ≤ 2*n+2*2^d+2*R ∧
      (∀ j, j < 2^d → indicatorAt (colIdx d) j ∈ U) ∧
      (∀ j, j < R → indicatorAt (rowIdx d) j ∈ U) := by
  obtain ⟨T,h,lit⟩ := polarity full n
  have cols : literals T (colIdx d) d := by
    intro j hj b
    have eq : literalAt (colIdx d) j b =
        literalAt (fun i : Addr n => i.val) j b := by
      funext i
      simp only [literalAt,colIdx,Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and]
    rw [eq]
    exact lit j (by omega) b
  obtain ⟨_,U,e,sub,cost,ind⟩ := prefixNet h primaryConst d (2^d) (colIdx d)
    (fun _ => Nat.mod_lt _ (by positivity)) cols
  have rows : literals U (rowIdx d) (n-d) := by
    intro j hj b
    have eq : literalAt (rowIdx d) j b = literalAt (fun i : Addr n => i.val) (j+d) b := by
      funext i
      simp only [literalAt,rowIdx,Nat.testBit_add]
    rw [eq]
    exact sub (lit (j+d) (by omega) b)
  have small (i : Addr n) : rowIdx d i < 2^(n-d) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^d)).mpr
    rw [←pow_add,Nat.sub_add_cancel hd]
    exact i.isLt
  obtain ⟨_,V,f,s,price,ys⟩ := prefixNet e primaryConst (n-d) R _ small rows
  exact ⟨_,V,f,by omega,fun j hj => s (ind j hj),ys⟩

#print axioms prefixStep
#print axioms prefixNet
#print axioms polarity
#print axioms rowAndColumn
end CutBounds

