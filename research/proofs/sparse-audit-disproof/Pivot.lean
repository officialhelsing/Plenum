import Cursor

namespace SparseAudit.Phase
open Finset Function
open scoped Classical
noncomputable section
variable {J : Type} [DecidableEq J] [Fintype J] {N : ℕ} [NeZero N]
    {rows : J → Finset (Fin N)} {z : Board J N → Word N}
    {P : Finset (Fin N)} {C : ℚ} {j : J} {i : Fin N}

def fixAt (j : J) (k : ℕ) (s : Bool) (h : Board J N) := update h j (frame N k s)

/-- Aggregate the two orientations of a position. -/
theorem local_sum {a b c : Board J N → ℚ} (k : Fin N) (hc : 1 ≤ C)
    (non : ∀ x, 0 ≤ c x)
    (each : ∀ s : Bool,
      (∑ h, a (fixAt j k.val s h)) - (∑ h, b (fixAt j (k.val+1) s h)) ≤
        C * ((∑ h, c (fixAt j k.val s h)) + ∑ h, c (fixAt j (k.val+1) s h))) :
    layer j a k.val - layer j b (k.val+1) ≤ C * (4 * N * ∑ x, c x) := by
  have m := sum_le_sum (s:=univ) (fun s _ => each s)
  simp only [← mul_sum, sum_sub_distrib, sum_add_distrib,fixAt] at m
  apply le_trans m
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hc)
  have p := layer_cap j non k.val k.isLt.le
  have q := layer_cap j non (k.val+1) k.isLt
  unfold layer at p q
  linarith only [p,q]

omit [Fintype J] in
theorem slow_fixed {a c : Board J N → ℚ} (slow : Slow P z c a) (k : ℕ) (s : Bool) :
    Slow P (z ∘ fixAt j k s) (c ∘ fixAt j k s) (a ∘ fixAt j k s) :=
  fun _ _ h => slow _ _ h

theorem immediate {a b c : Board J N → ℚ} (hc : 1 ≤ C)
    (non : ∀ x, 0 ≤ c x) (k : Fin N)
    (step : ∀ s h, a (fixAt j k.val s h) - b (fixAt j (k.val+1) s h) ≤
        c (fixAt j k.val s h) + c (fixAt j (k.val+1) s h)) :
    layer j a k.val - layer j b (k.val+1) ≤ C * (4 * N * ∑ x, c x) := by
  apply local_sum k hc non
  intro s
  apply le_trans _ (le_mul_of_one_le_left
    (add_nonneg (sum_nonneg (fun _ _ => non _)) (sum_nonneg (fun _ _ => non _))) hc)
  rw [← sum_sub_distrib, ← sum_add_distrib]
  exact sum_le_sum (fun h _ => step s h)

/-- A pivot row is allowed to meet earlier targets. Freeze this row and
    use the earlier estimate at every such encounter. -/
theorem pivot (member : i ∈ rows j) (move : Moves rows z j) (hc : 1 ≤ C)
    (prior : ∀ k ∈ P, k ∈ rows j → k ≠ i → ∀ p : Dial N,
      Charge P (fun h => z (update h j p)) k C) :
    Charge P z i (4*(N:ℚ)^2*C) := by
  intro a b c non sa sb flip
  let d := C * (4 * N * ∑ x, c x)
  have step (f : Board J N → ℚ) (slow : Slow P z c f) (k : ℕ) (hk : k<N)
      (ne : k≠i.val) : layer j f k - layer j f (k+1) ≤ d := by
    let x : Fin N := ⟨k,hk⟩
    by_cases mem : x ∈ rows j
    · have effect (s : Bool) (h : Board J N) :
          z (fixAt j (k+1) s h) = toggle x (z (fixAt j k s h)) := by
        simpa only [advance,if_pos mem] using move h s x
      by_cases seen : x ∈ P
      · apply local_sum x hc non
        intro s
        let u := fixAt (N:=N) j k s
        let v := fixAt (N:=N) j (k+1) s
        apply synchronize (prior x seen mem (fun e => ne (congrArg Fin.val e)) (frame N k s))
          (f ∘ u) (f ∘ v) (c ∘ u) (c ∘ v) (fun _ => non _) (fun _ => non _)
          (slow_fixed slow k s)
        · intro l r e
          apply slow
          change Quiet P (z (fixAt j (k+1) s l)) (z (fixAt j (k+1) s r))
          rw [effect,effect]
          exact e
        · intro l r e
          apply slow
          apply Or.inl
          exact (effect s r).trans e
      · apply immediate hc non x
        exact fun s h => slow _ _ (Or.inr ⟨x,seen,effect s h⟩)
    · apply immediate hc non x
      intro s h
      apply slow
      apply Or.inl
      simpa only [advance,if_neg mem] using move h s x
  have edge : layer j a i.val - layer j b (i.val+1) ≤ d := by
    apply immediate hc non i
    intro s h
    apply flip
    simpa only [advance,if_pos member] using move h s i
  have bound := circle (layer j a) (layer j b) d i (close j a) (close j b)
    (step a sa) (step b sb) edge
  have agg := sum_le_sum (s:=univ) (fun k _ => bound k)
  rw [sum_sub_distrib,layer_sum,layer_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_sub] at agg
  have nz : 0 < (N:ℚ) := by exact_mod_cast NeZero.pos N
  apply le_of_mul_le_mul_left _ (show 0 < 2*(N:ℚ) by positivity)
  apply le_trans agg
  have extra : 0 ≤ (N:ℚ) * (N*d) := mul_nonneg nz.le (mul_nonneg nz.le
    (mul_nonneg (zero_le_one.trans hc) (mul_nonneg (by positivity) (sum_nonneg fun x _ => non x))))
  unfold d at *
  linarith only [extra]

#print axioms pivot
end
end SparseAudit.Phase

