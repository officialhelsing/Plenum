import OwnerInsert

namespace SparseAudit.Marked
noncomputable section
open scoped Classical

variable {J A : Type} [DecidableEq J] [DecidableEq A] [Fintype A]
    (D : J → Finset A) (m n L b : ℕ) (P : Finset A) (x : State J A)

def carries (e : Row J A) : Prop := ∃ v ∈ P, e.2 = some v

def solo : State J A := x.filter fun e => ¬ carries P e

def kept : State J A := x.filter fun e =>
  impact D x e ≤ b ∧ ∀ v ∈ P, v ∈ D e.1 → e.2 = some v

def groupAt (v : A) : State J A := x.filter fun e => e.2 = some v

omit [DecidableEq J] [Fintype A] in
theorem group_card (v : A) : (groupAt x v).card = count x v := by
  unfold groupAt count
  rw [← Finset.sum_filter]
  simp

omit [DecidableEq J] [Fintype A] in
theorem partition_count :
    (solo P x).card + ∑ v ∈ P, count x v = x.card := by
  unfold solo count
  rw [Finset.sum_comm]
  have eq : ∑ e ∈ x, ∑ v ∈ P, (if e.2 = some v then (1:ℕ) else 0) =
      (x.filter (carries P)).card := by
    have boole : (x.filter (carries P)).card = ∑ e ∈ x, if carries P e then 1 else 0 := by
      rw [← Finset.sum_filter]
      simp
    rw [boole]
    apply Finset.sum_congr rfl
    intro e _
    cases a : e.2 with
    | none => simp [carries,a]
    | some v => simp [carries,a,Finset.sum_ite_eq]
  rw [eq,add_comm,Finset.filter_card_add_filter_neg_card_eq_card]

omit [DecidableEq J] [Fintype A] in
theorem loss_count {C : State J A} (sub : C ⊆ x) :
    ∑ v ∈ P, ((count x v : ℚ) - count C v) ≤ (x.card : ℚ) - C.card := by
  have mono : (solo P C).card ≤ (solo P x).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ sub)
  have one := partition_count P x
  have two := partition_count P C
  rw [Finset.sum_sub_distrib]
  have h : (∑ v ∈ P, (count x v:ℚ)) + C.card ≤ x.card + ∑ v ∈ P, (count C v:ℚ) := by
    exact_mod_cast (show ∑ v ∈ P, count x v + C.card ≤ x.card + ∑ v ∈ P, count C v by omega)
  linarith only [h]

omit [DecidableEq J] [Fintype A] in
theorem count_mono {y : State J A} (sub : y ⊆ x) (v : A) : count y v ≤ count x v :=
  Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

omit [DecidableEq J] in
theorem impact_mono {y : State J A} (sub : y ⊆ x) (e : Row J A) :
    impact D y e ≤ impact D x e := by
  apply Finset.sum_le_sum
  intro v _
  unfold extra
  split
  · next ok =>
    rw [if_pos ⟨ok.1,ok.2.1,ne_of_gt ((Nat.pos_of_ne_zero ok.2.2).trans_le (count_mono x sub v))⟩]
  · exact Nat.zero_le _

theorem total_impact (geo : Sparse D m n L) (legal : Legal D m L x) :
    ∑ e ∈ x, impact D x e ≤ n*(L+L) := by
  let V := Finset.univ.filter fun i => count x i ≠ 0
  have size : V.card ≤ x.card := by
    have lo : ∑ _v ∈ V, 1 ≤ ∑ v ∈ V, count x v :=
      Finset.sum_le_sum fun _ hv => Nat.pos_of_ne_zero (Finset.mem_filter.mp hv).2
    have hi : ∑ v, count x v ≤ x.card := by exact_mod_cast count_sum x
    simpa using lo.trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ V) (fun _ _ _ => Nat.zero_le _)).trans hi)
  have eq : ∑ e ∈ x, impact D x e = ∑ i ∈ V, ordinary D x i := by
    unfold impact
    rw [Finset.sum_comm]
    dsimp only [V]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases o : count x v = 0 <;> simp [o,extra,ordinary]
  rw [eq]
  have ix : (indices x).card ≤ L := Finset.card_image_le.trans legal.size
  exact (ordinary_sum_le D m L x V legal).trans ((geo.incidence _ ix V).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add ix (size.trans legal.size))))

theorem few_exclusions (hn : 0 < n) (geo : Sparse D m n L) (legal : Legal D m L x)
    (hb : 16*n ≤ b) (budget : 8*(P.card*m) + 4*P.card ≤ L) :
    4*(x.card - (kept D b P x).card) + 2*P.card ≤ L := by
  let H := x.filter fun e => b < impact D x e
  let B := x.filter fun e => ∃ v ∈ P, v ∈ D e.1 ∧ e.2 ≠ some v
  have hH : 8*H.card ≤ L := by
    have lo : ∑ _e ∈ H, (16*n) ≤ ∑ e ∈ H, impact D x e :=
      Finset.sum_le_sum fun _ he => hb.trans (Finset.mem_filter.mp he).2.le
    have hi := lo.trans ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans
      (total_impact D m n L x geo legal))
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hi
    have mul : n*(8*H.card) ≤ n*L := by linarith only [hi]
    exact Nat.le_of_mul_le_mul_left mul hn
  have hB : B.card ≤ P.card*m := by
    let g (e : Row J A) (i : A) := if i ∈ D e.1 ∧ e.2 ≠ some i then (1:ℕ) else 0
    have step : ∑ _e ∈ B, 1 ≤ ∑ e ∈ B, ∑ i ∈ P, g e i := by
      apply Finset.sum_le_sum
      intro e he
      obtain ⟨i,hi,h⟩ := (Finset.mem_filter.mp he).2
      exact le_trans (by simp [g,h]) (Finset.single_le_sum
        (f := g e) (fun _ _ => Nat.zero_le _) hi)
    have cmp : ∑ e ∈ B, ∑ i ∈ P, g e i ≤ ∑ e ∈ x, ∑ i ∈ P, g e i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_comm (s := x)] at cmp
    have hi : ∑ i ∈ P, ordinary D x i ≤ ∑ _i ∈ P, m :=
      Finset.sum_le_sum (fun i _ => legal.cap i)
    simpa using step.trans (cmp.trans hi)
  have cover : x ⊆ kept D b P x ∪ (H ∪ B) := by
    intro e he
    by_cases heavy : b < impact D x e
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,heavy⟩))
    by_cases bad : ∃ v ∈ P, v ∈ D e.1 ∧ e.2 ≠ some v
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,bad⟩))
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,le_of_not_gt heavy,
      fun v hv inc => Classical.byContradiction fun ne => bad ⟨v,hv,inc,ne⟩⟩)
  have tot := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have rest := Finset.card_union_le H B
  omega

#print axioms few_exclusions
end
end SparseAudit.Marked
