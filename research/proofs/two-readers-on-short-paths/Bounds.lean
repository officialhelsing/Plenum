import Tableau

namespace Readers.Bounds
open Readers.Pulse Readers.Tableau Readers.Fold
set_option autoImplicit false

abbrev Label := ∀ d : ℕ, List Block → Obstruction.Base d → ℕ → Prop

def Correct (S : System) (f : Label) :=
  ∀ d c b, Laws (2*2^d) (live S c b) (f d c b)

def more (S : System) (f : Label) : Label := fun d c b i =>
  live S c b i ∧ (i+1=2*2^d ∨ (i+1<2*2^d ∧ f d c b (i+1)))

def search (S : System) : ℕ → Label
  | 0 => fun d c b i => live S c b i ∧ i+1=2*2^d
  | k+1 => more S (search S k)

theorem distance (S : System) (d : ℕ) (c : List Block) (b : Obstruction.Base d)
    (k i : ℕ) (p : i < 2*2^d) : search S k d c b i ↔
      Yes S c b i ∧ 2*2^d ≤ i+1+k := by
  induction k generalizing i with
  | zero =>
    rw [search]
    constructor
    · rintro ⟨v,e⟩
      refine ⟨?_,by omega⟩
      intro j h q
      rwa [show j=i by omega]
    · rintro ⟨v,e⟩
      exact ⟨v i (by omega) p,by omega⟩
  | succ k ih =>
    rw [search,more]
    constructor
    · rintro ⟨v,e|⟨q,t⟩⟩
      · refine ⟨?_,by omega⟩
        intro j h u
        rwa [show j=i by omega]
      · obtain ⟨a,z⟩ := (ih _ q).mp t
        refine ⟨?_,by omega⟩
        intro j h u
        by_cases w : j=i
        · rwa [w]
        · exact a j (by omega) u
    · rintro ⟨v,e⟩
      refine ⟨v i (by omega) p,?_⟩
      by_cases t : i+1=2*2^d
      · exact .inl t
      · exact .inr ⟨by omega,(ih _ (by omega)).mpr
          ⟨fun j h u => v j (by omega) u,by omega⟩⟩

theorem limited {S : System} {R : ℕ} (bound : Radius S R) :
    Correct S (search S R) := by
  intro d c b i p v
  have e (j : ℕ) (h : j < 2*2^d) :
      search S R d c b j ↔ Yes S c b j :=
    (distance _ _ _ _ _ j h).trans ⟨And.left,fun y => ⟨y,bound d c b j h y⟩⟩
  have law := existsRule _ (live S c b) i p v
  exact ⟨fun q t => (e i p).trans ((law.1 q t).trans (e _ q).symm),
    fun stop => (e i p).trans (law.2 stop)⟩

theorem equality {S : System} {f : Label} (ok : Correct S f)
    {d : ℕ} {c : List Block} (pass : ∀ k, 0 ≤ k → k ≤ 2^d → test S (2^d) c k)
    (x y : Fin (2^d) → Bool) : f d c (Obstruction.sample x y) 0 ↔ x = y := by
  have t := Obstruction.initial x y
  rw [forced (ok d c _) 0 t.1 ⟨t,pass _ (Nat.zero_le _) (Nat.zero_le _)⟩]
  refine Iff.trans ?_ (Obstruction.survives x y)
  exact ⟨fun h j a b => (h j a b).1,fun h j a b =>
    ⟨h j a b,pass _ (by omega) (by unfold left; omega)⟩⟩

/-- Uniform state count across d and all installed columns. A cut may
    depend on the first string. A continuation may depend on the second. -/
def Fits (f : Label) (K : ℕ) :=
  ∀ d c, ∃ (cut : (Fin (2^d) → Bool) → Fin K)
    (finish : Fin K → (Fin (2^d) → Bool) → Prop),
    ∀ x y, finish (cut x) y ↔ f d c (Obstruction.sample x y) 0

theorem lower {S : System} {f : Label} (ok : Correct S f)
    {K d : ℕ} (fits : Fits f K) (u : Runs S (2^d)) : 2^(2^d) ≤ K := by
  obtain ⟨c,a⟩ := implant u (Nat.le_refl _)
  rw [Nat.sub_self] at a
  obtain ⟨cut,finish,z⟩ := fits d c
  have eq (x y) := (z x y).trans (equality ok a x y)
  have inj : Function.Injective cut := by
    intro x y e
    have t := (eq x x).mpr rfl
    rw [e] at t
    exact ((eq y x).mp t).symm
  simpa only [Fintype.card_pi_const,Fintype.card_bool,Fintype.card_fin] using
    Fintype.card_le_of_injective cut inj

theorem finiteBound {S : System} {f : Label} (ok : Correct S f)
    {K : ℕ} (fits : Fits f K) : Bounded S K := by
  intro n u
  by_contra big
  have h : ∃ d : ℕ, 2^d ≤ n ∧ n < 2^(d+1) := by
    have q : ∃ d : ℕ, n < 2^(d+1) :=
      ⟨n, Nat.lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self⟩
    let d := Nat.find q
    refine ⟨d,?_,Nat.find_spec q⟩
    by_cases e : d=0
    · rw [e,pow_zero]
      omega
    · by_contra a
      have h := Nat.find_min q (show d-1 < Nat.find q by change d-1 < d; omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at h
      omega
  obtain ⟨d,p,t⟩ := h
  have a := lower ok fits (cutRun u p)
  have b : d < 2^d := Nat.lt_two_pow_self
  have z := Nat.pow_le_pow_right (by decide : 0 < 2) b
  omega

/-- An interface for finite raw-word recognizers. The regular-language
    instantiation via the local successor and a cut is a separate proof. -/
structure Recognition (S : System) (reg : Label → Prop) : Prop where
  terminal : reg (search S 0)
  propagate : ∀ f, reg f → reg (more S f)
  factor : ∀ f, reg f → ∃ K, Fits f K

theorem dichotomy {S : System} {reg : Label → Prop} (h : Recognition S reg) :
    (∃ f, reg f ∧ Correct S f) ↔ ∃ H, Bounded S H := by
  constructor
  · rintro ⟨f,t,ok⟩
    obtain ⟨K,v⟩ := h.factor f t
    exact ⟨K,finiteBound ok v⟩
  · rintro ⟨H,a⟩
    have t (r) : reg (search S r) := by
      induction r with
      | zero => exact h.terminal
      | succ r ih => exact h.propagate _ ih
    exact ⟨_,t (2*H),limited ((exactRadius S (2*H)).mpr (by rwa [show 2*H/2=H by omega]))⟩

#print axioms distance
#print axioms limited
#print axioms equality
#print axioms lower
#print axioms finiteBound
#print axioms dichotomy
end Readers.Bounds
