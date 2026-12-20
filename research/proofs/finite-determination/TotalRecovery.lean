import OptimalWindow
namespace Avoidance.Single
open Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast PowerSeries
noncomputable section

def fiveA : Dict 4 := ⟨[false,false,false,false,false],[false,false,false,true,false],
  rfl,rfl,by decide⟩
def fiveB : Dict 4 := ⟨[false,false,false,false,false],[false,true,false,true,false],
  rfl,rfl,by decide⟩

theorem width_five :
    (∀ i, A fiveA i = A fiveB i) ∧ Pop fiveA ≠ Pop fiveB := by
  constructor
  · apply equal_if
    simp [Contrast.R,Det,determinant,Contrast.S,signedSum,fiveA,fiveB,
      corr,Avoidance.Overlap.C,flag,indicator]
    ring
  · intro eq
    have e := congrArg (coeff 3) eq
    simp only [Pop,a,b,c,d,map_add,corr_digit,fiveA,fiveB] at e
    simp at e

theorem sharp_failure (k : ℕ) (hk : 3 ≤ k) :
    ∃ u v : Dict k, NoneBefore u ((k+1)/2-1) ∧ NoneBefore v ((k+1)/2-1) ∧
      (∀ i, A u i = A v i) ∧ Pop u ≠ Pop v := by
  by_cases w : k=4
  · subst k
    have e (u : Dict 4) : NoneBefore u ((4+1)/2-1) := by
      intro i hi
      rw [show i=0 by omega,origin_two]
      omega
    exact ⟨fiveA,fiveB,e _,e _,width_five⟩
  obtain ⟨u,v,f,g,_,diff,agree⟩ := full_band (k+1) ((k+1)/2-1) (by omega) (by omega)
  refine ⟨u,v,f.1,g.1,agree,?_⟩
  intro eq
  rw [eq] at diff
  omega

/-- For every width m=k+1 at least four, floor(m/2) is the exact
    threshold for the promise "no singleton at any shift i < t".
    The upper statement needs the promise on one side and only 2m counts.
    Lower examples obey it on both sides and agree even at all lengths. -/
theorem recovery_threshold (k t : ℕ) (hk : 3 ≤ k) :
    ((k+1)/2 ≤ t ↔
      ∀ u v : Dict k, NoneBefore u t →
        (∀ i < 2*(k+1), A u i = A v i) → Pop u = Pop v) ∧
    ((k+1)/2 ≤ t ↔
      ∀ u v : Dict k, NoneBefore u t → NoneBefore v t →
        (∀ i, A u i = A v i) → Pop u = Pop v) := by
  have forward (bound : (k+1)/2 ≤ t) (u v : Dict k) (p : NoneBefore u t)
      (a : ∀ i < 2*(k+1), A u i = A v i) : Pop u = Pop v :=
    fast_recovery u v (fun i hi => p i (by omega)) a
  have back (recovers : ∀ u v : Dict k, NoneBefore u t → NoneBefore v t →
      (∀ i, A u i = A v i) → Pop u = Pop v) : (k+1)/2 ≤ t := by
    by_contra! low
    obtain ⟨u,v,f,g,a,e⟩ := sharp_failure k hk
    exact e (recovers u v (fun i hi => f i (by omega))
      (fun i hi => g i (by omega)) a)
  exact ⟨⟨forward,fun r => back fun u v f _ a => r u v f (fun i _ => a i)⟩,
    ⟨fun b u v f _ a => forward b u v f (fun i _ => a i),back⟩⟩

#print axioms recovery_threshold
end
end Avoidance.Single
