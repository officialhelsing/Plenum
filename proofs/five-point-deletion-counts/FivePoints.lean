import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

namespace PairDeletion.FivePoints
open Finset
abbrev Edge := Fin 10
abbrev Vertex := Fin 5
def ends : Edge → Vertex × Vertex :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def touches (e : Edge) (d : Vertex) : Prop := d=(ends e).1 ∨ d=(ends e).2
instance (e d) : Decidable (touches e d) := inferInstanceAs (Decidable (_ ∨ _))
def Separate (e f : Edge) : Prop := ∀ v : Vertex, touches e v → ¬ touches f v
instance (e f) : Decidable (Separate e f) :=
  inferInstanceAs (Decidable (∀ v : Vertex, touches e v → ¬ touches f v))
def star (d : Vertex) := univ.filter (touches · d)
private theorem star_size : ∀ v : Vertex, (star v).card = 4 := by decide
theorem enumerates_pairs : ∀ i j : Vertex, i < j → ∃ e : Edge,
    ends e=(i,j) ∧ ∀ f : Edge, ends f=(i,j) → f=e := by decide
theorem ordered_edges : ∀ e : Edge, (ends e).1 < (ends e).2 := by decide

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
def weight (p : Vertex → G) (e : Edge) := p (ends e).1 + p (ends e).2
def fiber (p : Vertex → G) (r : G) := univ.filter (fun e => weight p e = r)
def hist (p : Vertex → G) (r : G) := (fiber p r).card
def total (p : Vertex → G) := ([0,1,2,3,4].map p).sum
def loss (p : Vertex → G) (d : Vertex) :=
  ((star d).filter fun e => hist p (weight p e)=1).card

omit [DecidableEq G] in
private theorem incident_cancel (p : Vertex → G) (hp : Function.Injective p) {e f : Edge}
    {d : Vertex} (he : touches e d) (hf : touches f d)
    (h : weight p e = weight p f) : e=f := by
  have ei : ∀ i j : Edge, ends i = ends j → i=j := by decide
  have o₁ := ordered_edges e
  have o₂ := ordered_edges f
  apply ei
  change p _ + p _ = p _ + p _ at h
  rcases he with he|he <;> rcases hf with hf|hf
  · rw [← he,← hf] at h
    exact Prod.ext (he.symm.trans hf) (hp (add_left_cancel h))
  · rw [← he,← hf,add_comm (p (ends f).1)] at h
    have eq := hp (add_left_cancel h)
    have rev : (ends e).2 < (ends e).1 := by rw [eq,← he,hf]; exact o₂
    exact False.elim (lt_asymm o₁ rev)
  · rw [← he,← hf,add_comm (p (ends e).1)] at h
    have eq := hp (add_left_cancel h)
    have rev : (ends e).2 < (ends e).1 := by rw [eq,← he,hf]; exact o₂
    exact False.elim (lt_asymm o₁ rev)
  · rw [← he,← hf] at h
    exact Prod.ext (hp (add_right_cancel h)) (he.symm.trans hf)

private theorem incident_iff_total (p : Vertex → G) (hp : Function.Injective p)
    (r : G) (d : Vertex) (many : 1 < hist p r) :
    (∃ e, weight p e = r ∧ touches e d) ↔ total p ≠ r+r+p d := by
  obtain ⟨e,he,f,hf,ne⟩ := one_lt_card.mp many
  have hew : weight p e = r := (mem_filter.mp he).2
  have hfw : weight p f = r := (mem_filter.mp hf).2
  have sep : Separate e f := fun _ a b => ne (incident_cancel p hp a b (hew.trans hfw.symm))
  have coverage : ∀ i j : Edge, Separate i j → ∃ v : Vertex,
      ([((ends i).1),((ends i).2),((ends j).1),((ends j).2),v] : List Vertex).Perm [0,1,2,3,4] ∧
      ∀ w, (touches i w ∨ touches j w) ↔ w ≠ v := by decide
  obtain ⟨v,perm,cover⟩ := coverage e f sep
  have tsum : total p = r+r+p v := by
    have hs := (perm.map p).sum_eq
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hs
    calc
      total p = weight p e + weight p f + p v := by
        simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,← hs,weight]
        abel
      _ = _ := by rw [hew,hfw]
  have all : ∀ g, weight p g=r → g=e ∨ g=f := by
    intro g hg
    by_contra! hn
    have s₁ : Separate g e := fun _ a b => hn.1 (incident_cancel p hp a b (hg.trans hew.symm))
    have s₂ : Separate g f := fun _ a b => hn.2 (incident_cancel p hp a b (hg.trans hfw.symm))
    have noThird : ∀ i j k : Edge, Separate i j → Separate k i → ¬ Separate k j := by decide
    exact noThird e f g sep s₁ s₂
  rw [tsum,ne_eq,add_right_inj,hp.eq_iff]
  constructor
  · rintro ⟨g,hg,hgd⟩
    rcases all g hg with rfl | rfl
    · exact ((cover d).mp (Or.inl hgd)).symm
    · exact ((cover d).mp (Or.inr hgd)).symm
  · intro ne'
    rcases (cover d).mpr (Ne.symm ne') with h | h
    · exact ⟨e,hew,h⟩
    · exact ⟨f,hfw,h⟩

variable [Fintype G]

/-- Compare literal representation multiplicities before and after removing a mark. -/
def literalLoss (p : Vertex → G) (d : Vertex) :=
  (univ.filter fun r => hist p r = 1 ∧
    ((fiber p r).filter (fun e => ¬ touches e d)).card = 0).card

theorem loss_eq_literal (p : Vertex → G) (hp : Function.Injective p) (d : Vertex) :
    loss p d = literalLoss p d := by
  classical
  let good := (star d).filter (fun e => hist p (weight p e)=1)
  have im : good.image (weight p) = univ.filter (fun r => hist p r = 1 ∧
      ((fiber p r).filter (fun e => ¬ touches e d)).card=0) := by
    ext r
    simp only [mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨e,he,rfl⟩
      obtain ⟨hs,hc⟩ := mem_filter.mp he
      refine ⟨hc,card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)⟩
      intro f hf
      obtain ⟨hf₁,hf₂⟩ := mem_filter.mp hf
      have he₁ : e ∈ fiber p (weight p e) := by simp [fiber]
      have subs := card_le_one.mp (show (fiber p (weight p e)).card≤1 from hc.le)
      exact hf₂ ((subs f hf₁ e he₁) ▸ (mem_filter.mp hs).2)
    · rintro ⟨hc,none⟩
      have pos : 0 < (fiber p r).card := by change 0 < hist p r; omega
      obtain ⟨e,he⟩ := card_pos.mp pos
      have hr := (mem_filter.mp he).2
      have ht : touches e d := by
        by_contra nt
        have : e ∈ (fiber p r).filter (fun f => ¬ touches f d) := mem_filter.mpr ⟨he,nt⟩
        rw [card_eq_zero.mp none] at this
        exact (notMem_empty e) this
      exact ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht⟩,hr ▸ hc⟩,hr⟩
  change good.card = _
  unfold literalLoss
  rw [← im,card_image_of_injOn]
  intro e he f hf eq
  exact incident_cancel p hp (mem_filter.mp (mem_filter.mp he).1).2
    (mem_filter.mp (mem_filter.mp hf).1).2 eq

theorem exact_decoder (p : Vertex → G) (hp : Function.Injective p) (d : Vertex) :
    loss p d + (univ.filter (fun r => 1 < hist p r ∧ total p ≠ r+r+p d)).card = 4 := by
  classical
  let bad := (star d).filter (fun e => hist p (weight p e) ≠ 1)
  have hs := filter_card_add_filter_neg_card_eq_card (p := fun e => hist p (weight p e)=1) (s := star d)
  change loss p d + bad.card = _ at hs
  rw [star_size] at hs
  suffices image : bad.image (weight p) = univ.filter (fun r => 1 < hist p r ∧ total p ≠ r+r+p d) by
    rw [← image,card_image_of_injOn]
    · exact hs
    · intro e he f hf h
      exact incident_cancel p hp (mem_filter.mp (mem_filter.mp he).1).2
        (mem_filter.mp (mem_filter.mp hf).1).2 h
  ext r
  simp only [mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨e,he,rfl⟩
    have pos : 0<hist p (weight p e) := card_pos.mpr ⟨e,by simp [fiber]⟩
    have many : 1 < hist p (weight p e) := by
      have := (mem_filter.mp he).2
      omega
    exact ⟨many,(incident_iff_total p hp _ d many).mp ⟨e,rfl,(mem_filter.mp (mem_filter.mp he).1).2⟩⟩
  · rintro ⟨many,nt⟩
    obtain ⟨e,hr,ht⟩ := (incident_iff_total p hp r d many).mpr nt
    exact ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht⟩,by rw [hr]; omega⟩,hr⟩

theorem histogram_moment (p : Vertex → G) : (∑ r : G, hist p r • r) = 4 • total p := by
  calc
    _ = ∑ e : Edge, weight p e := by
      simpa [hist,fiber] using (Finset.sum_fiberwise' (univ : Finset Edge) (weight p) (id : G → G))
    _ = _ := by
      simp [Fin.sum_univ_succ,weight,ends,total]
      abel

theorem count_determined (p q : Vertex → G) (hp : Function.Injective p) (hq : Function.Injective q)
    (recover : Function.Injective (fun x : G => (4:ℕ) • x)) (H : hist p = hist q)
    {d e : Vertex} (mark : p d=q e) : loss p d=loss q e := by
  have ht : total p=total q := recover (by
    change 4 • total p = 4 • total q
    rw [← histogram_moment,← histogram_moment,H])
  have left := exact_decoder p hp d
  rw [H,ht,mark] at left
  exact Nat.add_right_cancel (left.trans (exact_decoder q hq e).symm)

#print axioms count_determined

theorem odd_cyclic_count_determined {n : ℕ} [NeZero n] (odd : Odd n)
    (p q : Vertex → ZMod n) (hp : Function.Injective p) (hq : Function.Injective q)
    (H : hist p = hist q) {d e : Vertex} (mark : p d = q e) : loss p d=loss q e := by
  apply count_determined p q hp hq _ H mark
  have h₂ : Nat.Coprime 2 n := Nat.coprime_two_left.mpr odd
  have h₄ : Nat.Coprime 4 n := h₂.mul_left h₂
  have hu := (ZMod.isUnit_iff_coprime 4 n).mpr h₄
  intro x y h
  exact hu.mul_left_cancel (by simpa [nsmul_eq_mul] using h)

#print axioms odd_cyclic_count_determined

/-- Two enumerated five-sets have identical histograms but disagree at one common mark. -/
def Ambiguous (n : ℕ) := ∃ p q : Vertex → ZMod n, Function.Injective p ∧ Function.Injective q ∧
    (∀ r, hist p r=hist q r) ∧ ∃ d e, p d=q e ∧ loss p d ≠ loss q e

private def coordinate (m : ℕ) (i : Vertex) := if i=4 then m else i.val
private def family (m : ℕ) (i : Vertex) : ZMod (2*m) := coordinate m i
private def rawWeight (m : ℕ) (e : Edge) :=
  coordinate m (ends e).1 + coordinate m (ends e).2

private theorem raw_pattern {m : ℕ} (hm : 6≤m) (e f : Edge) :
    rawWeight m e=rawWeight m f ↔ rawWeight 6 e=rawWeight 6 f := by
  have bound : ∀ i : Edge, (ends i).1 ≠ 4 ∧
      ((ends i).2=4 ∨ (ends i).1.val+(ends i).2.val≤5) := by decide
  obtain ⟨h₁,h₂⟩ := bound e
  obtain ⟨h₃,h₄⟩ := bound f
  simp only [rawWeight,coordinate,if_neg h₁,if_neg h₃]
  by_cases a : (ends e).2=4 <;> by_cases b : (ends f).2=4
  · simp [a,b]
  · have := h₄.resolve_left b
    simp only [if_pos a,if_neg b]; omega
  · have := h₂.resolve_left a
    simp only [if_neg a,if_pos b]; omega
  · simp [a,b]

private theorem weight_value {m : ℕ} [NeZero (2*m)] (hm : 6≤m) (e : Edge) :
    (weight (family m) e).val=rawWeight m e := by
  change (((coordinate m (ends e).1 : ℕ) : ZMod (2*m)) + (coordinate m (ends e).2 : ℕ)).val = _
  rw [← Nat.cast_add,ZMod.val_natCast,Nat.mod_eq_of_lt]
  · rfl
  · have bound : ∀ i : Edge, (ends i).1 ≠ 4 := by decide
    have a := (ends e).1.isLt
    have b := (ends e).2.isLt
    simp only [coordinate,if_neg (bound e)]
    split_ifs <;> omega

omit [Fintype G] in
private theorem loss_comparison {K : Type*} [AddCommGroup K] [DecidableEq K]
    (p : Vertex → G) (q : Vertex → K)
    (eq : ∀ i j, weight p i = weight p j ↔ weight q i = weight q j) (d : Vertex) :
    loss p d = loss q d := by
  have hc e : hist p (weight p e) = hist q (weight q e) := by
    simp only [hist,fiber]
    congr 1
    ext j
    simp only [mem_filter,mem_univ,true_and,eq]
  simp only [loss,hc]

theorem even_ambiguity (m : ℕ) (hm : 3 ≤ m) : Ambiguous (2*m) := by
  by_cases large : 6≤m
  · haveI : NeZero (2*m) := ⟨by omega⟩
    let p := family m
    let q (i : Vertex) := p i + (m : ZMod (2*m))
    have hp : Function.Injective p := by
      intro a b h
      have small : ∀ i : Vertex, coordinate m i < 2*m := by
        intro i
        have := i.isLt
        simp only [coordinate]
        split_ifs <;> omega
      have hv := congrArg ZMod.val h
      change ((coordinate m a : ZMod (2*m))).val = ((coordinate m b : ZMod (2*m))).val at hv
      simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (small _)] at hv
      simp only [coordinate] at hv
      have ha := a.isLt
      have hb := b.isLt
      by_cases ea : a=4 <;> by_cases eb : b=4
      · exact ea.trans eb.symm
      · simp only [if_pos ea,if_neg eb] at hv; omega
      · simp only [if_neg ea,if_pos eb] at hv; omega
      · exact Fin.ext (by simpa only [if_neg ea,if_neg eb] using hv)
    have twice : (m : ZMod (2*m))+(m : ZMod (2*m))=0 := by
      rw [← Nat.cast_add,← two_mul,ZMod.natCast_self]
    have same (e : Edge) : weight q e = weight p e := by
      change (p _+_)+(p _+_) = p _+p _
      rw [add_add_add_comm,twice,add_zero]
    have pattern (e f : Edge) : weight p e=weight p f ↔ weight (family 6) e=weight (family 6) f := by
      rw [← (ZMod.val_injective (2*m)).eq_iff,← (ZMod.val_injective (2*6)).eq_iff]
      change (weight (family m) e).val = (weight (family m) f).val ↔ _
      simp only [weight_value large,weight_value (m:=6) (by decide),raw_pattern large]
    refine ⟨p,q, hp, fun _ _ h => hp (add_right_cancel h), ?_, 0,4,?_,?_⟩
    · intro r; simp only [hist,fiber,same]
    · change ((0:ℕ) : ZMod (2*m)) = (m : ZMod (2*m)) + m
      simpa using twice.symm
    · rw [loss_comparison q p (fun i j => by simp only [same]) 4,
          loss_comparison p (family 6) pattern 4,loss_comparison p (family 6) pattern 0]
      decide
  · have cases : m=3 ∨ m=4 ∨ m=5 := by omega
    rcases cases with rfl|rfl|rfl
    · refine ⟨![0,1,2,3,4],![3,4,5,0,1],by decide,by decide,by decide,0,3,by decide,by decide⟩
    · refine ⟨![0,1,2,4,5],![4,5,6,0,1],by decide,by decide,by decide,0,3,by decide,by decide⟩
    · refine ⟨![0,1,2,3,5],![5,6,7,8,0],by decide,by decide,by decide,0,4,by decide,by decide⟩

#print axioms even_ambiguity

theorem five_point_parity {n : ℕ} [NeZero n] (hn : 5≤n) : Ambiguous n ↔ Even n := by
  constructor
  · rintro ⟨p,q,hp,hq,H,d,e,mark,ne⟩
    rcases Nat.even_or_odd n with even|odd
    · exact even
    · exact False.elim (ne (odd_cyclic_count_determined odd p q hp hq (funext H) mark))
  · rintro ⟨m,hm⟩
    have h : n=2*m := by omega
    rw [h]
    exact even_ambiguity m (by omega)

#print axioms loss_eq_literal
#print axioms five_point_parity
end PairDeletion.FivePoints
