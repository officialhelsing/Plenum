import Std

namespace Plenum.CubicResidual

theorem extend_partial {V : Type} (edge : V → V → Prop) (fixed : V → Option V)
    (valid : ∀ u v, fixed u = some v → edge u v ∧ fixed v = some u) :
    (∃ m : V → V, (∀ u, edge u (m u) ∧ m (m u) = u) ∧
      ∀ u v, fixed u = some v → m u = v) ↔
    (∃ f : V → V, ∀ u, fixed u = none →
      edge u (f u) ∧ fixed (f u) = none ∧ f (f u) = u) := by
  constructor
  · rintro ⟨m, hm, extn⟩
    refine ⟨m, ?_⟩
    intro u hu
    refine ⟨(hm u).1, ?_, (hm u).2⟩
    cases h : fixed (m u) with
    | none => rfl
    | some v =>
      have hv : v = u := (extn (m u) v h).symm.trans (hm u).2
      subst v
      have hbad := (valid (m u) u h).2
      rw [hu] at hbad
      contradiction
  · rintro ⟨f, hf⟩
    let m := fun u => (fixed u).getD (f u)
    refine ⟨m, ?_, ?_⟩
    · intro u
      cases h : fixed u with
      | none =>
        obtain ⟨he, hfree, hinv⟩ := hf u h
        simpa [m, h, hfree] using And.intro he hinv
      | some v =>
        obtain ⟨he, hinv⟩ := valid u v h
        simp [m, h, hinv, he]
    · intro u v h
      simp [m, h]

def survivalTable : List (Nat × Nat) :=
  [(14,17), (6,7), (3,6), (4,12), (5,6), (3,6), (6,7), (4,5)]

theorem table_ratio : ∀ row ∈ survivalTable, 7 * row.1 ≤ 6 * row.2 := by decide

def product : List Nat → Nat
  | [] => 1
  | x :: xs => x * product xs

theorem block_product (rows : List (Nat × Nat))
    (h : ∀ row ∈ rows, 7 * row.1 ≤ 6 * row.2) :
    7 ^ rows.length * product (rows.map Prod.fst) ≤
    6 ^ rows.length * product (rows.map Prod.snd) := by
  induction rows with
  | nil => simp
  | cons a rest ih =>
    have ha := h a (by simp)
    have hr := ih (fun b hb => h b (by simp [hb]))
    have hp := Nat.mul_le_mul ha hr
    simpa only [List.length_cons, Nat.pow_succ, List.map_cons, product,
      Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hp

theorem sum_over_boundaries (a b : Nat) (rows : List (Nat × Nat))
    (h : ∀ row ∈ rows, a * row.1 ≤ b * row.2) :
    a * (rows.map Prod.fst).sum ≤ b * (rows.map Prod.snd).sum := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (by simp [hy]))
    simpa only [List.map_cons, List.sum_cons, Nat.mul_add] using Nat.add_le_add hx hs

theorem odd_path_sizes (sizes : List Nat) (h : ∀ x ∈ sizes, x % 2 = 1) :
    sizes.sum % 2 = sizes.length % 2 := by
  induction sizes with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons]
    omega

#print axioms extend_partial
#print axioms table_ratio
#print axioms block_product
#print axioms sum_over_boundaries
#print axioms odd_path_sizes

end Plenum.CubicResidual
