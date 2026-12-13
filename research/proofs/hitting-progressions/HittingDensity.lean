import Mathlib.Order.LiminfLimsup

import Mathlib.Algebra.BigOperators.Ring.Finset

import FiniteSearch
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Topology

namespace ProgressionBound

/-- f 0 records whether the positive integer 1 is marked. -/
noncomputable def proportion (f : ℕ → ℕ) (n : ℕ) : ℝ := (total n f : ℝ) / (n : ℝ)

def densities (D : ℕ → Prop) (k : ℕ) : Set ℝ :=
  {δ | ∃ f, Binary f ∧ Hits f D k ∧ Tendsto (proportion f) atTop (𝓝 δ)}

noncomputable def infDensity (D : ℕ → Prop) (k : ℕ) : ℝ := sInf (densities D k)

theorem lower_normalized {A B C n : ℕ} {f : ℕ → ℕ} (hn : 0<n)
    (h : A*n ≤ B*total n f + C) :
    (A : ℝ) - (C : ℝ)/n ≤ (B : ℝ)*proportion f n := by
  have hh : (A : ℝ)*n ≤ (B : ℝ)*total n f + C := by exact_mod_cast h
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  rw [sub_le_iff_le_add, proportion, ← mul_div_assoc, ← add_div, le_div_iff₀ pn]
  exact hh

theorem upper_normalized {A B C n : ℕ} {f : ℕ → ℕ} (hn : 0<n)
    (h : B*total n f ≤ A*n + C) :
    (B : ℝ)*proportion f n ≤ (A : ℝ) + (C : ℝ)/n := by
  have hh : (B : ℝ)*total n f ≤ (A : ℝ)*n + C := by exact_mod_cast h
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  rw [proportion, ← mul_div_assoc, div_le_iff₀ pn, add_mul, div_mul_cancel₀ _ pn.ne']
  exact hh

theorem lower_limit {A B C : ℕ} {f : ℕ → ℕ} {δ : ℝ}
    (pB : 0 < B) (lower : ∀ n, A*n ≤ B*total n f + C)
    (lim : Tendsto (proportion f) atTop (𝓝 δ)) : (A : ℝ)/B ≤ δ := by
  have t : Tendsto (fun n : ℕ => (A : ℝ)-(C : ℝ)/n) atTop (𝓝 (A:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(A:ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat C)
  have e : ∀ᶠ n : ℕ in atTop, (A : ℝ) - (C : ℝ)/n ≤ (B : ℝ)*proportion f n :=
    (eventually_gt_atTop 0).mono (fun n hn => lower_normalized hn (lower n))
  have h : (A : ℝ) ≤ (B : ℝ)*δ :=
    le_of_tendsto_of_tendsto t (lim.const_mul (B : ℝ)) e
  rw [div_le_iff₀ (by exact_mod_cast pB : (0:ℝ)<B), mul_comm]
  exact h

theorem count_limit {A B C : ℕ} {f : ℕ → ℕ} (pB : 0<B)
    (counts : ∀ n, A*n ≤ B*total n f + C ∧ B*total n f ≤ A*n + C) :
    Tendsto (proportion f) atTop (𝓝 ((A : ℝ)/B)) := by
  have u := tendsto_const_div_atTop_nhds_zero_nat (C:ℝ)
  have lo : Tendsto (fun n : ℕ => (A : ℝ)-(C : ℝ)/n) atTop (𝓝 (A:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(A:ℝ))).sub u
  have hi : Tendsto (fun n : ℕ => (A : ℝ)+(C : ℝ)/n) atTop (𝓝 (A:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(A:ℝ))).add u
  have e1 : ∀ᶠ n : ℕ in atTop, (A : ℝ) - (C : ℝ)/n ≤ (B : ℝ)*proportion f n :=
    (eventually_gt_atTop 0).mono (fun n hn => lower_normalized hn (counts n).1)
  have e2 : ∀ᶠ n : ℕ in atTop, (B : ℝ)*proportion f n ≤ (A : ℝ) + (C : ℝ)/n :=
    (eventually_gt_atTop 0).mono (fun n hn => upper_normalized hn (counts n).2)
  have mid : Tendsto (fun n => (B : ℝ)*proportion f n) atTop (𝓝 (A:ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi e1 e2
  have nz : (B : ℝ) ≠ 0 := by positivity
  simpa only [mul_div_cancel_left₀ _ nz] using mid.div_const (B : ℝ)

theorem translation_density {D : ℕ → Prop} {k b m c R u : ℕ} (hb : D b)
    (hu : u ≤ R) (hm : 0<m) (hmk : m ≤ k) (p : Path D k R u (u+m*b) c)
    {δ : ℝ} (hd : δ ∈ densities D k) :
    ((1 + (k-m)*c : ℕ) : ℝ) / (m + (k-m)*c*k : ℕ) ≤ δ := by
  obtain ⟨f,_,hf,lim⟩ := hd
  exact lower_limit (by omega : 0 < m+(k-m)*c*k)
    (remove_offset (prefix_bound hf hb hu hm hmk p)) lim

theorem pair_minimum (k t : ℕ) (hk : 0<k) :
    let M := 1+(k-1)*t
    let P := 1+(k-1)*t*k
    IsLeast (densities (pairSteps k t) k) ((M:ℝ)/P) ∧
      infDensity (pairSteps k t) k = (M:ℝ)/P := by
  let M := 1+(k-1)*t
  let P := 1+(k-1)*t*k
  have pP : 0<P := by unfold P; omega
  obtain ⟨lower,g,bin,hit,_,cnt⟩ := pair_counts k t hk
  have least : IsLeast (densities (pairSteps k t) k) ((M:ℝ)/P) := by
    refine ⟨⟨g,bin,hit,count_limit pP cnt⟩,?_⟩
    rintro δ ⟨f,_,hf,lim⟩
    exact lower_limit pP (lower f hf) lim
  exact ⟨least,least.csInf_eq⟩

theorem width_bound {a n s r : ℕ} (lo : a ≤ n) (hn : 0<n) (hr : 0<r) (len : r*s ≤ n) :
    ((a+s : ℕ) : ℝ) / (n+s : ℕ) - (a:ℝ)/n ≤ 1/(r:ℝ) := by
  have bound := (bracket_precision lo len).2
  have hnat : r*(n*(a+s)) ≤ n*(n+s)+r*(a*(n+s)) := by
    rw [Nat.mul_sub] at bound
    omega
  have h : (r:ℝ)*(n*(a+(s:ℝ))) ≤ n*(n+(s:ℝ))+r*(a*(n+(s:ℝ))) := by
    exact_mod_cast hnat
  have x : (0:ℝ) < n := by exact_mod_cast hn
  have y : (0:ℝ) < r := by exact_mod_cast hr
  have z : (0:ℝ) < (n:ℝ)+s := by positivity
  push_cast
  rw [div_sub_div _ _ z.ne' x.ne',div_le_div_iff₀ (mul_pos z x) y]
  linarith only [h]

/-- The minimum in the certificate is over n bits, whereas the infimum
    below ranges over all infinite binary words with a real natural density. -/
theorem interval (D : ℕ → Prop) {k n s r : ℕ} (hk : 0<k) (hn : 0<n) (hr : 0<r)
    (span : ∀ d, D d → (k-1)*d ≤ s) (len : r*s ≤ n) :
    ∃ a, BlockMinimum D k n a ∧
      (a : ℝ)/n ≤ infDensity D k ∧
      infDensity D k ≤ ((a+s : ℕ) : ℝ)/(n+s : ℕ) ∧
      ((a+s : ℕ) : ℝ)/(n+s : ℕ) ∈ densities D k ∧
      ((a+s : ℕ) : ℝ)/(n+s : ℕ) - (a:ℝ)/n ≤ 1/(r:ℝ) := by
  obtain ⟨a,minimum,small,lower,g,bin,hit,_,cnt⟩ := density_bracket D hk hn span
  have low : ∀ δ ∈ densities D k, (a:ℝ)/n ≤ δ := by
    rintro δ ⟨f,hb,hf,lim⟩
    exact lower_limit hn (lower f hb hf) lim
  have witness : ((a+s : ℕ) : ℝ)/(n+s : ℕ) ∈ densities D k :=
    ⟨g,bin,hit,count_limit (by omega : 0<n+s) cnt⟩
  exact ⟨a,finite_equivalence.mp minimum,le_csInf ⟨_,witness⟩ low,
    csInf_le ⟨(a:ℝ)/n,fun _ hx => low _ hx⟩ witness,witness,width_bound small hn hr len⟩

/-- An explicit finite input size for every finite set of prescribed steps.
    No bound on the steps or separate approximation assumption is required. -/
theorem finite_steps (D : Finset ℕ) (k r : ℕ) (hk : 0<k) (hr : 0<r) :
    let s := (k-1)*D.sup id
    let n := r*s+1
    ∃ a, BlockMinimum (fun d => d ∈ D) k n a ∧
      (a : ℝ)/n ≤ infDensity (fun d => d ∈ D) k ∧
      infDensity (fun d => d ∈ D) k ≤ ((a+s : ℕ) : ℝ)/(n+s : ℕ) ∧
      ((a+s : ℕ) : ℝ)/(n+s : ℕ) ∈ densities (fun d => d ∈ D) k ∧
      ((a+s : ℕ) : ℝ)/(n+s : ℕ) - (a:ℝ)/n ≤ 1/(r:ℝ) := by
  dsimp only
  apply interval _ hk (Nat.succ_pos _) hr _ (Nat.le_succ _)
  intro d hd
  exact Nat.mul_le_mul_left _ (Finset.le_sup (f:=id) hd)

#print axioms translation_density
#print axioms pair_minimum
#print axioms interval
#print axioms finite_steps
end ProgressionBound


open Filter Topology
namespace ProgressionBound

/-- The positive-index statement. Membership of 0 is ignored throughout. -/
def Meets (H : Set ℕ) (D : ℕ → Prop) (k : ℕ) : Prop :=
  ∀ d, D d → ∀ a : ℕ, 0 < a → ∃ j : ℕ, j < k ∧ a+j*d ∈ H

open scoped Classical in
noncomputable def actualCount (H : Set ℕ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i => i+1 ∈ H)).card

def actualDensities (D : ℕ → Prop) (k : ℕ) : Set ℝ :=
  {δ | ∃ H : Set ℕ, Meets H D k ∧
    Tendsto (fun n : ℕ => (actualCount H n : ℝ)/n) atTop (𝓝 δ)}

theorem positive_total_iff (g : ℕ → ℕ) (k : ℕ) :
    1 ≤ total k g ↔ ∃ j, j < k ∧ 0 < g j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [total_succ]
    constructor
    · intro h
      by_cases e : 0 < g k
      · exact ⟨k,Nat.lt_succ_self k,e⟩
      obtain ⟨j,hj,hg⟩ := ih.mp (by omega)
      exact ⟨j,by omega,hg⟩
    · rintro ⟨j,hj,hg⟩
      by_cases eq : j=k
      · subst j; omega
      have := ih.mpr ⟨j,by omega,hg⟩
      omega

theorem meets_iff {H : Set ℕ} {f : ℕ → ℕ} {D : ℕ → Prop} {k : ℕ}
    (enc : ∀ i, i+1 ∈ H ↔ 0 < f i) : Meets H D k ↔ Hits f D k := by
  constructor
  · intro meet d hd x
    obtain ⟨j,hj,m⟩ := meet d hd (x+1) (by omega)
    rw [show x+1+j*d=x+j*d+1 by omega] at m
    exact (positive_total_iff _ k).mpr ⟨j,hj,(enc _).mp m⟩
  · intro hit d hd a ha
    obtain ⟨j,hj,m⟩ := (positive_total_iff _ k).mp (hit d hd (a-1))
    have e := (enc (a-1+j*d)).mpr m
    rw [show a-1+j*d+1=a+j*d by omega] at e
    exact ⟨j,hj,e⟩

theorem count_eq {H : Set ℕ} {f : ℕ → ℕ} (bin : Binary f)
    (enc : ∀ i, i+1 ∈ H ↔ 0 < f i) (n : ℕ) : actualCount H n = total n f := by
  classical
  unfold actualCount
  induction n with
  | zero => simp
  | succ n ih =>
    rw [total_succ, Finset.range_add_one, Finset.filter_insert]
    have h := bin n
    by_cases pos : n+1 ∈ H
    · have one : f n=1 := by have := (enc n).mp pos; omega
      rw [if_pos pos, Finset.card_insert_of_notMem, ih,one]
      simp
    · have none : f n=0 := by have := mt (enc n).mpr pos; omega
      rw [if_neg pos, ih, none, Nat.add_zero]

theorem original_iff (D : ℕ → Prop) (k : ℕ) :
    actualDensities D k = densities D k := by
  classical
  ext δ
  constructor
  · rintro ⟨H,meet,lim⟩
    let f := fun i : ℕ => if i+1 ∈ H then 1 else 0
    have bin : Binary f := by intro i; unfold f; split <;> omega
    have enc : ∀ i, i+1 ∈ H ↔ 0 < f i := by
      intro i
      by_cases h : i+1 ∈ H <;> simp [f,h]
    refine ⟨f,bin,(meets_iff enc).mp meet,?_⟩
    simpa only [count_eq bin enc, proportion] using lim
  · rintro ⟨f,bin,hit,lim⟩
    let H : Set ℕ := {a | 0 < f (a-1)}
    have enc : ∀ i, i+1 ∈ H ↔ 0 < f i := by intro i; simp [H]
    refine ⟨H,(meets_iff enc).mpr hit,?_⟩
    simpa only [count_eq bin enc, proportion] using lim

/-- The source question for an arbitrary finite set of steps and any requested
    positive inverse error r. The upper endpoint is an actual natural density. -/
theorem zheng_estimate (D : Finset ℕ) (k r : ℕ) (hk : 0<k) (hr : 0<r) :
    let s := (k-1)*D.sup id
    let n := r*s+1
    let values := actualDensities (fun d => d ∈ D) k
    ∃ a, BlockMinimum (fun d => d ∈ D) k n a ∧
      (a : ℝ)/n ≤ sInf values ∧
      sInf values ≤ ((a+s : ℕ) : ℝ)/(n+s : ℕ) ∧
      ((a+s : ℕ) : ℝ)/(n+s : ℕ) ∈ values ∧
      ((a+s : ℕ) : ℝ)/(n+s : ℕ) - (a:ℝ)/n ≤ 1/(r:ℝ) := by
  simpa only [original_iff,infDensity] using finite_steps D k r hk hr

theorem exact_pair (k t : ℕ) (hk : 0<k) :
    let M := 1+(k-1)*t
    let P := 1+(k-1)*t*k
    IsLeast (actualDensities (fun d => d=1 ∨ d=k*t) k) ((M:ℝ)/P) ∧
    sInf (actualDensities (fun d => d=1 ∨ d=k*t) k) = (M:ℝ)/P := by
  simpa only [original_iff, infDensity, pairSteps] using pair_minimum k t hk

#print axioms original_iff
#print axioms zheng_estimate
#print axioms exact_pair
end ProgressionBound


open Filter Topology
namespace ProgressionBound

/-- This statement does not require the frequency of the marks to converge. -/
theorem count_lower_density {A B C : ℕ} {f : ℕ → ℕ} (bin : Binary f) (pB : 0<B)
    (counts : ∀ n, A*n ≤ B*total n f + C) :
    (A : ℝ)/B ≤ liminf (proportion f) atTop := by
  have nonneg : IsBoundedUnder (· ≥ ·) atTop (proportion f) := by
    refine ⟨0, eventually_map.mpr (Eventually.of_forall (fun n => ?_))⟩
    change (0 : ℝ) ≤ (total n f : ℝ)/n
    positivity
  have upper : IsBoundedUnder (· ≤ ·) atTop (proportion f) := by
    refine ⟨1,eventually_map.mpr ((eventually_gt_atTop (0:ℕ)).mono ?_)⟩
    intro n hn
    have le : total n f ≤ n := by
      simpa using (below (n:=n) (a:=1) (f:=f) (fun i _ => bin i))
    change (total n f : ℝ)/n ≤ 1
    rw [div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<n),one_mul]
    exact_mod_cast le
  refine (le_liminf_iff upper.isCoboundedUnder_ge nonneg).mpr ?_
  intro y hy
  have pos : (0:ℝ)<B := by exact_mod_cast pB
  have less : y*(B:ℝ)<A := (lt_div_iff₀ pos).mp hy
  have t : Tendsto (fun n : ℕ => (A : ℝ)-(C : ℝ)/n) atTop (𝓝 (A:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(A:ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat C)
  have eventually := t.eventually (lt_mem_nhds less)
  refine (eventually.and (eventually_gt_atTop 0)).mono ?_
  intro n h
  have v : y*(B:ℝ) < (A : ℝ) - (C : ℝ)/n := h.1
  rw [mul_comm] at v
  exact lt_of_mul_lt_mul_left (lt_of_lt_of_le v (lower_normalized h.2 (counts n))) pos.le

theorem signed_lower_density {H : Set ℕ} {D : ℕ → Prop} {k b m c R u : ℕ}
    (hit : Meets H D k) (hb : D b) (hu : u ≤ R) (hm : 0<m) (hmk : m ≤ k)
    (p : Path D k R u (u+m*b) c) :
    ((1 + (k-m)*c : ℕ) : ℝ) / (m + (k-m)*c*k : ℕ) ≤
      liminf (fun n : ℕ => (actualCount H n : ℝ)/n) atTop := by
  classical
  let f := fun i : ℕ => if i+1 ∈ H then 1 else 0
  have bin : Binary f := by intro i; unfold f; split <;> omega
  have enc : ∀ i, i+1 ∈ H ↔ 0 < f i := by
    intro i
    by_cases h : i+1 ∈ H <;> simp [f,h]
  have h := prefix_bound ((meets_iff enc).mp hit) hb hu hm hmk p
  have t := count_lower_density bin (by omega : 0<m+(k-m)*c*k) (remove_offset h)
  simpa only [count_eq bin enc, proportion] using t

#print axioms signed_lower_density
#check signed_lower_density
end ProgressionBound


#print ProgressionBound.win
#print ProgressionBound.Hits
#print ProgressionBound.BlockMinimum
#print ProgressionBound.actualCount
#print ProgressionBound.Meets
#print ProgressionBound.actualDensities
#print ProgressionBound.Path
#check ProgressionBound.original_iff
#check ProgressionBound.translation_density
#check ProgressionBound.zheng_estimate
#check ProgressionBound.exact_pair
