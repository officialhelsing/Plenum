import Packed
import BooleanNet

namespace CutBounds
open Finset
set_option autoImplicit false
noncomputable section

abbrev Addr (n : ℕ) := Fin (2^n)
def primary (full : Bool) (n : ℕ) : Set (Wire (Addr n)) :=
  {w | (∃ b : Bool, w = fun _ => b) ∨
       (∃ j : Fin n, w = fun i => i.val.testBit j.val) ∨
       (full = true ∧ ∃ j : Fin n, w = fun i => !(i.val.testBit j.val))}
def outputAt (n t : ℕ) (f : ℕ → Bool) : Wire (Addr n) := fun i => zeroPad t f i.val
def realizable (full : Bool) (n s : ℕ) (w : Wire (Addr n)) :=
  ∃ (k : ℕ) (U : Set (Wire (Addr n))), Net full (primary full n) k U ∧ w ∈ U ∧ k ≤ s
def truncateAt (n i : ℕ) : Addr n := ⟨i % 2^n,Nat.mod_lt _ (by positivity)⟩
def selectKeep (n t c : ℕ) : Addr n → Addr n :=
  fun i => truncateAt n (address t c i.val)
def selectXor (n c : ℕ) : Addr n → Addr n :=
  fun i => truncateAt n (i.val-firstRight c)
def sliceFlag (n t : ℕ) : Wire (Addr n) := fun i => decide (i.val < t)
def useFlag (n t c : ℕ) : Wire (Addr n) := fun i => decide (dropSite t c i.val)

def routed (full : Bool) (n t c M : ℕ) :=
  ∃ (k : ℕ) (U : Set (Wire (Addr n))), Net full (primary full n) k U ∧ k ≤ M ∧
    sliceFlag n t ∈ U ∧ useFlag n t c ∈ U ∧
    (∀ w ∈ primary full n, w ∘ selectKeep n t c ∈ U) ∧
    (∀ w ∈ primary full n, w ∘ selectXor n c ∈ U)

theorem maskedAddress {t n : ℕ} (h : t ≤ 2^n) (c : ℕ) (f g : ℕ → Bool) :
    answer (sliceFlag n t) (useFlag n t c)
      (outputAt n (t-rightCount t c) f ∘ selectKeep n t c)
      (outputAt n (rightCount t c) g ∘ selectXor n c) =
    fun i => unpackBits t c (zeroPad (t-rightCount t c) f)
      (zeroPad (rightCount t c) g) i.val := by
  funext i
  have small : i.val-firstRight c < 2^n := lt_of_le_of_lt (Nat.sub_le _ _) i.isLt
  by_cases hi : i.val < t
  · have ok : address t c i.val < 2^n := lt_of_lt_of_le (keptAddr t c _ hi)
      (le_trans (Nat.sub_le _ _) h)
    simp only [answer,sliceFlag,useFlag,decide_eq_true_eq,Function.comp_apply,
      outputAt,selectKeep,selectXor,truncateAt,Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt ok,unpackBits]
  · simp [answer,sliceFlag,hi,unpackBits]

theorem composeLookups {t n c M a b : ℕ} {full : Bool} {U V : Set (Wire (Addr n))}
    (h : t ≤ 2^n) (x : LetterSet) (w : routed full n t c M)
    (d : Net full (primary full n) a U)
    (u : outputAt n (t-rightCount t c) (keepBits t c x) ∈ U)
    (e : Net full (primary full n) b V)
    (v : outputAt n (rightCount t c) (xorBits c x) ∈ V) :
    realizable full n (M+a+b+6) (outputAt n t (atBit x)) := by
  obtain ⟨k,R,hk,km,sl,use,ad,ax⟩ := w
  obtain ⟨D,dd,sub,left⟩ := feed hk d (selectKeep n t c) ad
  obtain ⟨E,de,sub',right⟩ := feed dd e (selectXor n c) (fun y hy => sub (ax y hy))
  obtain ⟨F,df,out⟩ := finishDecode de (sub' (sub sl)) (sub' (sub use))
    (sub' (left _ u)) (right _ v)
  rw [maskedAddress h,decodeTable] at out
  exact ⟨_,F,df,out,by omega⟩

def whole (n t : ℕ) (x : Word (Fin t)) : Wire (Addr n) :=
  fun i => if h : i.val < t then x ⟨i.val,h⟩ else false

theorem embedWord (n t : ℕ) (x : Word (Fin t)) :
    outputAt n t (atBit (unpack (bits univ x))) = whole n t x := by
  funext i
  by_cases h : i.val < t
  · have a : i.val ∈ unpack (bits univ x) ↔ x ⟨i.val,h⟩ = true := by
      constructor
      · intro hi
        obtain ⟨j,hj,eq⟩ := mem_image.mp hi
        rw [show (⟨i.val,h⟩ : Fin t) = j from Fin.ext eq.symm]
        exact (mem_filter.mp hj).2
      · intro hi
        exact mem_image.mpr ⟨⟨i.val,h⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
    simp [outputAt,zeroPad,h,whole,atBit,a]
  · simp [outputAt,zeroPad,h,whole]

#print axioms maskedAddress
#print axioms composeLookups
#print axioms embedWord
end
end CutBounds

