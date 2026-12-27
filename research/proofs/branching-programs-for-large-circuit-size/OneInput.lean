import GraphBound

namespace CutBounds
open Finset
set_option autoImplicit false
variable {ι V E : Type} [DecidableEq ι] [Fintype ι]

def sliceAt (I : Finset ι) (x : Word ι) :=
  univ.filter fun y : Word ι => ∀ i ∈ I, y i = x i

theorem face (I J : Finset ι) (x : Word ι) :
    2^(J \ I).card ≤ ((sliceAt I x).image (bits J)).card := by
  rw [←card_powerset]
  apply card_le_card_of_injOn (fun T : Finset ι => T ∪ (bits (J ∩ I) x))
  · intro T hT
    have sub := mem_powerset.mp hT
    let y : Word ι := fun i => if i ∈ I then x i else decide (i ∈ T)
    have hs : y ∈ sliceAt I x := mem_filter.mpr ⟨mem_univ _,fun i hi => if_pos hi⟩
    refine mem_image.mpr ⟨y,hs,?_⟩
    ext i
    by_cases hi : i ∈ I
    · have h : i ∉ T := fun hm => (mem_sdiff.mp (sub hm)).2 hi
      simp [bits,y,hi,h]
    · by_cases ht : i ∈ T
      · have j := (mem_sdiff.mp (sub ht)).1
        simp [bits,y,hi,ht,j]
      · simp [bits,y,hi,ht]
  · intro S hs T ht eq
    change S ∪ bits (J ∩ I) x = T ∪ bits (J ∩ I) x at eq
    ext i
    by_cases hi : i ∈ I
    · have h : i ∉ T := fun hm => (mem_sdiff.mp (mem_powerset.mp ht hm)).2 hi
      have k : i ∉ S := fun hm => (mem_sdiff.mp (mem_powerset.mp hs hm)).2 hi
      simp [h,k]
    · have hh : i ∈ S ∪ bits (J ∩ I) x ↔ i ∈ T ∪ bits (J ∩ I) x := by rw [eq]
      simpa [bits,hi] using hh

theorem cubeFromProduct {F : Word ι → Prop} {b : ℕ} (small : SmallProduct F b) :
    Holes F (2*b+1) := by
  intro I x sub
  by_contra! large
  obtain ⟨D,hd,sz⟩ := exists_subset_card_eq
    (show b+1 ≤ (univ \ I).card by omega)
  have whole : ∀ y ∈ sliceAt I x, ∀ z ∈ sliceAt I x, F (merge D y z) := by
    intro y hy z hz
    apply sub
    intro i hi
    unfold merge
    split
    · exact (mem_filter.mp hy).2 i hi
    · exact (mem_filter.mp hz).2 i hi
  have strict (J : Finset ι) (h : b < (J \ I).card) :
      2^b < ((sliceAt I x).image (bits J)).card := by
    apply lt_of_lt_of_le _ (face I J x)
    exact Nat.pow_lt_pow_right (by decide) h
  have first : b < (D \ I).card := by
    have eq : D \ I = D := by
      ext i
      exact ⟨fun h => (mem_sdiff.mp h).1,fun h => mem_sdiff.mpr ⟨h,(mem_sdiff.mp (hd h)).2⟩⟩
    rw [eq,sz]; exact Nat.lt_succ_self _
  have second : b < ((univ \ D) \ I).card := by
    rw [sdiff_right_comm,card_sdiff_of_subset hd]
    omega
  rcases small _ _ whole with h|h
  · exact (strict _ first).not_ge h
  · exact (strict _ second).not_ge h

theorem fromProducts [DecidableEq E] (G : Program ι V E)
    {F : Word ι → Prop} {r b : ℕ} (S : Finset (Word ι))
    (success : ∀ x ∈ S, Accepts G x) (sound : ∀ z, Accepts G z → F z)
    (small : SmallProduct F b) (budget : Restricted G r) :
    S.card ≤ G.edges.card * (price (Fintype.card ι) r (2*b+1))^2 *
      2^(2*(2*b+1)+2*(r+(2*b+1))+1) := by
  apply graphBound G S success sound (cubeFromProduct small) _ le_rfl budget
  intro P T ht
  have larger : (2:ℕ)^b ≤ 2^(2*b+1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact (small P T ht).imp (fun h => h.trans larger) (fun h => h.trans larger)

#print axioms face
#print axioms cubeFromProduct
#print axioms fromProducts
end CutBounds
