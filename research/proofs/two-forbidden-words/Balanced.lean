import ShortSharp
namespace Avoidance.Contrast
open Avoidance.OpenPair
noncomputable section
variable {k : ℕ} (u v : Dict k)

/-- A condition on an individual dictionary, allowing different gaps
    in the signed sum and the product of the two imbalances. -/
def Balanced : Prop :=
  Low (k+1) (K u) ∧ ∃ j : ℕ, Low j (S u - 2) ∧ Low (2*k-j) (K u)

theorem short_balanced (hk : 1 ≤ k) (h : Short u) : Balanced u := by
  have a := K_low u h
  exact ⟨low_le a (by unfold r; omega),r k,S_low u h,low_le a (by unfold r; omega)⟩

theorem mix {i j : ℕ} (le : j ≤ i) (a : Low i (S u - 2))
    (b : Low j (S v - 2)) (c : Low (2*k-j) (K v)) :
    Low (2*k) (K v * (S u - S v)) := by
  have z := (low_le a le).sub b
  rw [show S u - 2 - (S v - 2) = S u - S v by ring] at z
  exact low_le (c.mul z) (by omega)

theorem balanced_cutoff (hk : 1 ≤ k) (hu : Balanced u) (hv : Balanced v)
    (agree : ∀ n < 4*k, A u n = A v n) : ∀ n, A u n = A v n := by
  obtain ⟨u₀,i,ui,ki⟩ := hu
  obtain ⟨v₀,j,vj,kj⟩ := hv
  rcases le_total j i with h|h
  · exact contrast_cutoff u v hk u₀ v₀ (mix u v h ui vj kj) agree
  · exact fun n => (contrast_cutoff v u hk v₀ u₀ (mix v u h vj ui ki)
      (fun l hl => (agree l hl).symm) n).symm

theorem sharp_balanced (j : ℕ) :
    (∀ u v : Dict (j+3), Balanced u → Balanced v →
      (∀ n ≤ 4*j+11, A u n = A v n) → ∀ n, A u n = A v n) ∧
    (∃ u v : Dict (j+3), Balanced u ∧ Balanced v ∧
      (∀ n < 4*j+11, A u n = A v n) ∧ A v (4*j+11) = A u (4*j+11) + 1) := by
  constructor
  · intro u v hu hv h
    exact balanced_cutoff u v (by omega) hu hv fun n hn => h n (by omega)
  · obtain ⟨u,v,hu,hv,h⟩ := (sharp_short j).2
    exact ⟨u,v,short_balanced u (by omega) hu,short_balanced v (by omega) hv,h⟩

#print axioms short_balanced
#print axioms sharp_balanced
end
end Avoidance.Contrast
