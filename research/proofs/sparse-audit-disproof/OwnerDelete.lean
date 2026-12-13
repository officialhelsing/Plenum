import OwnerSurvivors

namespace SparseAudit.Marked
noncomputable section
open scoped Classical
variable {J A : Type} [DecidableEq J] [DecidableEq A] [Fintype A] [Fintype J]
    (D : J → Finset A) (m n L b : ℕ) (P : Finset A) (x : State J A)

def allowed : Finset (State J A) := (states D m L).filter fun y => conserve D m L P x y

omit [Fintype J] in
theorem erase_cost (geo : Sparse D m n L) {e : Row J A} (he : e ∈ x) :
    dist D x (x.erase e) ≤ 2*2^m := by
  have h := distance_insert D m n L geo (Finset.notMem_erase e x)
  rw [Finset.insert_erase he,distance_swap] at h
  exact h

omit [Fintype J] [Fintype A] in
theorem read_erase {e : Row J A} (he : e ∈ x) (i : A) :
    readBit D x i = if i ∈ D e.1 then !(readBit D (x.erase e) i)
      else readBit D (x.erase e) i := by
  simpa only [Finset.insert_erase he] using read_insert D (Finset.notMem_erase e x) i

omit [Fintype J] in
theorem one_nn (y : State J A) (e : Row J A) :
    0 ≤ oneBack D y b (1/(L:ℚ)) e x := by
  unfold oneBack
  split
  · exact spike_nonneg _ _ _ (mul_nonneg (by decide) (div_nonneg zero_le_one (Nat.cast_nonneg _)))
  · exact le_rfl

omit [Fintype J] in
theorem two_nn (y : State J A) (v : A) (j k : J) :
    0 ≤ twoBack D y b (1/(L:ℚ)) v j k x := by
  unfold twoBack
  dsimp only
  split
  · exact spike_nonneg _ _ _ (div_nonneg
      (mul_nonneg (by decide) (div_nonneg zero_le_one (Nat.cast_nonneg _)))
      (add_nonneg (Nat.cast_nonneg _) (by decide)))
  · exact le_rfl

theorem singles_pay (y : State J A) {e : Row J A} (pr : proper D e) :
    oneBack D y b (1/(L:ℚ)) e x ≤ singles D y b (1/(L:ℚ)) Finset.univ (pencil D) x := by
  have h := one_nn D L b x y
  have nn (i : A) (_ : i ∈ (Finset.univ : Finset A)) :
      0 ≤ ∑ j ∈ pencil D i, oneBack D y b (1/(L:ℚ)) (j,some i) x :=
    Finset.sum_nonneg fun j _ => h (j,some i)
  unfold singles
  rcases e with ⟨j,_|i⟩
  · exact le_add_of_le_of_nonneg
      (Finset.single_le_sum (fun k _ => h (k,none)) (Finset.mem_univ j)) (Finset.sum_nonneg nn)
  · have hj : j ∈ pencil D i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,pr i rfl⟩
    exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun k _ => h (k,none))
      ((Finset.single_le_sum (fun k _ => h (k,some i)) hj).trans
        (Finset.single_le_sum nn (Finset.mem_univ i)))

theorem singles_lower (geo : Sparse D m n L) (hx : x ∈ states D m L) :
    (2/(L:ℚ))*(solo P (kept D b P x)).card ≤
      ∑ y ∈ allowed D m L P x, singles D y b (1/(L:ℚ)) Finset.univ (pencil D) x := by
  let U := solo P (kept D b P x)
  have sub : U ⊆ x := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have inj : Set.InjOn (fun e => x.erase e) (↑U : Set (Row J A)) := by
    intro e he f _ eq
    by_contra ne
    have mem : e ∈ x.erase f := Finset.mem_erase.mpr ⟨ne,sub he⟩
    rw [← show x.erase e = x.erase f from eq] at mem
    exact Finset.notMem_erase e x mem
  rw [mul_comm]
  refine paid_image U _ _ (fun e => x.erase e) _ ?nn inj ?_
  case nn =>
    intro y
    have h := one_nn D L b x y
    exact add_nonneg (Finset.sum_nonneg fun k _ => h (k,none))
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => h (k,some i))
  · intro e he
    obtain ⟨hc,noPanel⟩ := Finset.mem_filter.mp he
    obtain ⟨inX,light,safe⟩ := Finset.mem_filter.mp hc
    obtain ⟨legal,pr⟩ := (state_iff D m L).mp hx
    constructor
    · apply Finset.mem_filter.mpr
      refine ⟨substate D m L hx (Finset.erase_subset _ _),
        (Finset.card_erase_lt_of_mem inX).trans_le legal.size,?_,?_⟩
      · intro v hv
        rw [read_erase D x inX v,if_neg (fun inc => noPanel ⟨v,hv,safe v hv inc⟩)]
      · exact (erase_cost D m n L x geo inX).trans (Nat.mul_le_mul_right _ (by decide))
    · apply le_trans _ (singles_pay D L b x (x.erase e) (pr e inX))
      have small := (impact_mono D x (Finset.erase_subset e x) e).trans light
      rw [oneBack,if_pos ⟨Finset.notMem_erase _ _,small⟩,spike,Finset.insert_erase inX,if_pos rfl]
      exact le_of_eq (by ring)
def contribution (v : A) (j k : J) : ℚ :=
  ∑ y ∈ allowed D m L P x, twoBack D y b (1/(L:ℚ)) v j k x

theorem ordered_pair (geo : Sparse D m n L) (hx : x ∈ states D m L)
    {v : A} {j k : J} (hj : (j,some v) ∈ kept D b P x)
    (hk : (k,some v) ∈ kept D b P x) (ne : (j,some v) ≠ (k,some v)) :
    16*(1/(L:ℚ))/(count x v:ℚ) ≤ contribution D m L b P x v j k := by
  let e : Row J A := (j,some v)
  let f : Row J A := (k,some v)
  let z := x.erase f
  let y := z.erase e
  obtain ⟨ej,lj,sj⟩ := Finset.mem_filter.mp hj
  obtain ⟨ek,lk,sk⟩ := Finset.mem_filter.mp hk
  obtain ⟨legal,pr⟩ := (state_iff D m L).mp hx
  have ez : e ∈ z := Finset.mem_erase.mpr ⟨ne,ej⟩
  have sub : z ⊆ x := Finset.erase_subset _ _
  have sub' : y ⊆ z := Finset.erase_subset _ _
  have ey : e ∉ y := Finset.notMem_erase _ _
  have fz : f ∉ z := Finset.notMem_erase _ _
  have back : insert e y = z := Finset.insert_erase ez
  have orig : insert f z = x := Finset.insert_erase ek
  have hy : y ∈ allowed D m L P x := by
    apply Finset.mem_filter.mpr
    refine ⟨substate D m L hx (sub'.trans sub),
      (Finset.card_erase_lt_of_mem ez).trans_le ((Finset.card_le_card sub).trans legal.size),?_,?_⟩
    · intro i hi
      have iffHit : i ∈ D f.1 ↔ i ∈ D e.1 := by
        constructor
        · intro h
          have a : v = i := Option.some.inj (sk i hi h)
          subst i
          exact pr _ ej _ rfl
        · intro h
          have a : v = i := Option.some.inj (sj i hi h)
          subst i
          exact pr _ ek _ rfl
      have one := read_erase D x (e := f) ek i
      have two := read_erase D z ez i
      change readBit D x i = readBit D (z.erase e) i
      change readBit D x i = if i ∈ D f.1 then !(readBit D z i) else readBit D z i at one
      rw [one,two]
      by_cases inc : i ∈ D e.1 <;> simp [iffHit,inc]
    · have first : dist D x z ≤ 2*2^m := erase_cost D m n L x geo ek
      have second : dist D z y ≤ 2*2^m := erase_cost D m n L z geo ez
      exact (distance_chain D x z y).trans (by omega)
  have eq : (count x v:ℚ) = (count y v:ℚ)+2 := by
    have a := count_insert z fz v
    have c := count_insert y ey v
    rw [orig,if_pos (show f.2 = some v from rfl)] at a
    rw [back,if_pos (show e.2 = some v from rfl)] at c
    exact_mod_cast (show count x v = count y v + 2 by omega)
  have low := (impact_mono D x (sub'.trans sub) e).trans lj
  have low' := (impact_mono D x sub f).trans lk
  apply le_trans _ (Finset.single_le_sum (fun t _ => two_nn D L b x t v j k) hy)
  change _ ≤ if e ∉ y ∧ f ∉ insert e y ∧ impact D y e ≤ b ∧ impact D (insert e y) f ≤ b
    then spike (insert f (insert e y)) (16*(1/(L:ℚ))/((count y v:ℚ)+2)) x else 0
  rw [back,if_pos ⟨ey,fz,low,low'⟩,orig,spike,if_pos rfl,eq]

theorem pair_group (geo : Sparse D m n L) (hx : x ∈ states D m L) (v : A) :
    (16/(L:ℚ)) * ((count (kept D b P x) v:ℚ)*((count (kept D b P x) v:ℚ)-1)/(count x v:ℚ))
    ≤ ∑ j ∈ pencil D v, ∑ k ∈ pencil D v, contribution D m L b P x v j k := by
  let C := kept D b P x
  let U := groupAt C v
  let r := 16*(1/(L:ℚ))/(count x v:ℚ)
  let g := contribution D m L b P x v
  have sub : U ⊆ x := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  obtain ⟨legal,pr⟩ := (state_iff D m L).mp hx
  have valid (e : Row J A) (he : e ∈ U) :
      e.1 ∈ pencil D v ∧ (e.1,some v) ∈ C ∧ (e.1,some v) = e := by
    obtain ⟨mem,o⟩ := Finset.mem_filter.mp he
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,pr e (sub he) v o⟩,
      by rw [← o]; exact mem,by rw [← o]⟩
  have nn (j k : J) : 0 ≤ g j k := Finset.sum_nonneg fun t _ => two_nn D L b x t v j k
  have each (e : Row J A) (he : e ∈ U) :
      e.1 ∈ pencil D v ∧ ((U.card:ℚ)-1)*r ≤ ∑ k ∈ pencil D v, g e.1 k := by
    refine ⟨(valid _ he).1,?_⟩
    have card : ((U.erase e).card:ℚ) = (U.card:ℚ)-1 := by
      rw [Finset.card_erase_of_mem he,Nat.cast_sub (Finset.card_pos.mpr ⟨e,he⟩),Nat.cast_one]
    rw [← card]
    apply paid_image (U.erase e) _ _ Prod.fst _ (nn e.1)
      (legal.distinct.mono ((Finset.erase_subset e U).trans sub))
    intro f hf
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hf
    refine ⟨(valid _ mem).1,ordered_pair D m n L b P x geo hx
      (valid _ he).2.1 (valid _ mem).2.1 ?_⟩
    rwa [(valid _ he).2.2,(valid _ mem).2.2,ne_comm]
  apply le_trans _ (paid_image U (pencil D v) (fun j => ∑ k ∈ pencil D v, g j k)
    Prod.fst (((U.card:ℚ)-1)*r) (fun j => Finset.sum_nonneg fun k _ => nn j k)
    (legal.distinct.mono sub) each)
  have eq : U.card = count (kept D b P x) v := group_card C v
  rw [eq]
  dsimp only [r]
  exact le_of_eq (by ring)

theorem pairs_lower (geo : Sparse D m n L) (hx : x ∈ states D m L) :
    (16/(L:ℚ)) * ∑ v ∈ P,
      (count (kept D b P x) v:ℚ)*((count (kept D b P x) v:ℚ)-1)/(count x v:ℚ)
    ≤ ∑ y ∈ allowed D m L P x, pairs D y b (1/(L:ℚ)) (pencil D) P x := by
  unfold pairs
  rw [Finset.mul_sum, Finset.sum_comm (s := allowed D m L P x)]
  apply Finset.sum_le_sum
  intro v _
  rw [Finset.sum_comm (s := allowed D m L P x)]
  apply le_trans (pair_group D m n L b P x geo hx v)
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.sum_comm (s := allowed D m L P x)]
  exact le_rfl

#print axioms singles_lower
#print axioms pairs_lower
end
end SparseAudit.Marked
