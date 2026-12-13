import OwnerDelete

namespace SparseAudit.Marked
noncomputable section
open scoped Classical
variable {J A : Type} [DecidableEq J] [DecidableEq A] [Fintype A] [Fintype J]
    (D : J → Finset A) (m n L b : ℕ) (P : Finset A)

theorem removal_full (hn : 0 < n) (hl : 0 < L) (geo : Sparse D m n L)
    (hb : 16*n ≤ b) (budget : 8*(P.card*m) + 4*P.card ≤ L)
    (x : State J A) (hx : x ∈ states D m L) :
    1 ≤ available (states D m L) (conserve D m L P)
      (dropLimit D b (1/(L:ℚ)) Finset.univ (pencil D) P) x := by
  have legal := ((state_iff D m L).mp hx).1
  let S := allowed D m L P x
  let C := kept D b P x
  let h : ℚ := 1/(L:ℚ)
  change 1 ≤ ∑ y ∈ states D m L,
    if conserve D m L P x y then dropLimit D b h Finset.univ (pencil D) P x y else 0
  rw [← Finset.sum_filter]
  change 1 ≤ ∑ y ∈ S, dropLimit D b h Finset.univ (pencil D) P x y
  by_cases short : x.card < L
  · have self : x ∈ S := Finset.mem_filter.mpr ⟨hx,short,by simp,by simp [dist]⟩
    apply le_trans _ (Finset.single_le_sum
      (fun y _ => limit_nn D L b Finset.univ (pencil D) P x y) self)
    have a := one_nn D L b x x
    have s : 0 ≤ singles D x b h Finset.univ (pencil D) x :=
      add_nonneg (Finset.sum_nonneg fun j _ => a (j,none)) (Finset.sum_nonneg fun v _ =>
        Finset.sum_nonneg fun j _ => a (j,some v))
    have p : 0 ≤ pairs D x b h (pencil D) P x :=
      Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun k _ => two_nn D L b x x v j k
    rw [dropLimit,spike,if_pos rfl]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right s) p
  have full : x.card = L := le_antisymm legal.size (le_of_not_gt short)
  have sub : C ⊆ x := Finset.filter_subset _ _
  have trimSize : C.card ≤ L := (Finset.card_le_card sub).trans legal.size
  have quota : 4*((L:ℚ)-C.card) + 2*P.card ≤ L := by
    have raw : 4*(L-C.card) + 2*P.card ≤ L := by
      simpa only [full] using few_exclusions D m n L b P x hn geo legal hb budget
    have cast : (4:ℚ)*↑(L-C.card) + 2*P.card ≤ L := by exact_mod_cast raw
    rwa [Nat.cast_sub trimSize] at cast
  have exactSize : ((solo P C).card:ℚ) + ∑ v ∈ P, (count C v:ℚ) =
      L - ((L:ℚ)-C.card) := by
    rw [sub_sub_cancel]
    exact_mod_cast partition_count P C
  have lossBound := loss_count P x sub
  rw [full] at lossBound
  have lower := removal_quota P (count C) (count x) (solo P C).card ((L:ℚ)-C.card) L
    (by exact_mod_cast hl) (fun v _ => count_mono x sub v) exactSize lossBound quota
  simp only [dropLimit,Finset.sum_add_distrib]
  exact lower.trans (add_le_add ((singles_lower D m n L b P x geo hx).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun y _ => spike_nonneg y x 1 zero_le_one)))
    (pairs_lower D m n L b P x geo hx))

/-- Every row of the actual two-stage transition has mass one. No hypothesis
    on any row sum, any subset of states, or any choice of predecessors. -/
theorem stochastic (hn : 0 < n) (hl : 0 < L) (geo : Sparse D m n L)
    (sat : 4*n ≤ m) (hb : 16*n ≤ b) (budget : 8*(P.card*m) + 4*P.card ≤ L)
    (slack : 4*(L + (P.card + L/3)*m) ≤ 2^m)
    (i : A) (deg : 2^m ≤ 2*(pencil D i).card)
    (codeg : ∀ v ≠ i, (pencil D i ∩ pencil D v).card ≤ m)
    (x : State J A) (hx : x ∈ states D m L) :
    ∑ z ∈ states D m L, transition D m L b (states D m L) Finset.univ (pencil D) P i x z = 1 :=
  transition_full D m L b _ Finset.univ (pencil D) P i x
    (removal_full D m n L b P hn hl geo hb budget x hx)
    (fun y => insertion_full D m n L P i y hn geo sat deg codeg slack)

#print axioms removal_full
#print axioms stochastic
end
end SparseAudit.Marked
