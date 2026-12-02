import Classification

/-! Exact depth of proper-prime-divisor filters for the shifted target at 76441.
    Classification.lean is the unchanged nine-row certificate of the earlier paper. -/
namespace Plenum.FilterDepth
open Plenum.ShiftedCofactor

abbrev Triple := Nat × Nat × Nat

def modulus (x : Triple) : Nat := 4 * x.1 * x.2.1
def cofactor (x : Triple) : Nat := x.2.2
def Legal (x : Triple) : Prop :=
  0 < x.1 ∧ 0 < x.2.1 ∧ modulus x ∣ cofactor x + 1 ∧
    cofactor x ∣ 76441 + x.1 * modulus x

instance (x : Triple) : Decidable (Legal x) := by unfold Legal; infer_instance

/-- Proper divisibility leaves a prime cofactor eligible even when it is itself selected. -/
def blocks (q k : Nat) : Bool := decide (1 < q ∧ q < k ∧ q ∣ k)
def passes (qs : List Nat) (k : Nat) : Bool := qs.all (fun q => !(blocks q k))

def IsMinimum (qs : List Nat) (n : Nat) : Prop :=
  (∃ x, Legal x ∧ passes qs (cofactor x) = true ∧ modulus x = n) ∧
  ∀ x, Legal x → passes qs (cofactor x) = true → n ≤ modulus x

def small : List Triple :=
  [(4,1,143), (2,2,879), (4,1,1391), (17,1,611), (1,29,25519),
   (5,14,279), (121,1,4355), (158,1,5687), (3,55,659)]

private def orient (a b u : Nat) : Triple :=
  (a,u,4*a*u*((a+b)/(4*a*u*b-76441))-1)

private def orientedRows := rows.flatMap fun (s,t,u) => [orient s t u, orient t s u]

private theorem orient_value {a b u c g k : Nat} (hg : 0 < g)
    (prodEq : 4*a*u*b=76441+g) (sumEq : a+b=c*g) (key : k+1=4*a*u*c) :
    orient a b u = (a,u,k) := by
  have h : 4*a*u*b-76441=g := by omega
  have gap : 4*a*u*c-1=k := by omega
  simp only [orient,h,sumEq,Nat.mul_div_cancel _ hg,gap]

theorem bounded_candidates (x : Triple) (hx : Legal x) (d : modulus x ≤ 660) : x ∈ small := by
  rcases x with ⟨a,u,k⟩
  change 0<a ∧ 0<u ∧ 4*a*u ∣ k+1 ∧ k ∣ 76441+a*(4*a*u) at hx
  obtain ⟨ha,hu,res,dv⟩ := hx
  obtain ⟨b,c,g,hb,hc,hg,pr,su,key⟩ := recover (by decide : 0<76441) ha hu dv res
  have he := orient_value hg pr su key
  have hmem : (a,u,k) ∈ orientedRows := by
    apply List.mem_flatMap.mpr
    rcases Nat.le_total a b with hab | hba
    · exact ⟨(a,b,u),(row_certificate ha hu hc hg hab pr su).1,by simp [he]⟩
    · have pr' : 4*b*u*a=76441+g := by
        simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using pr
      exact ⟨(b,a,u),(row_certificate hb hu hc hg hba pr' ((Nat.add_comm b a).trans su)).1,
        by simp [he]⟩
  have all : orientedRows.all (fun t => decide (modulus t ≤ 660 → t ∈ small)) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp all _ hmem)) d

theorem listed_legal {x : Triple} (hx : x ∈ small) : Legal x := by
  have h : small.all (fun t => decide (Legal t)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hx)

/-- Check attainment and exclude every cheaper retained row. -/
def certificate (qs : List Nat) (n : Nat) : Bool :=
  small.any (fun x => decide (modulus x = n) && passes qs (cofactor x)) &&
  small.all (fun x => decide (n ≤ modulus x) || !(passes qs (cofactor x)))

theorem minimum_iff (qs : List Nat) {n : Nat} (hn : n ≤ 660) :
    IsMinimum qs n ↔ certificate qs n = true := by
  constructor
  · rintro ⟨⟨x,hx,px,ex⟩,lower⟩
    simp only [certificate, Bool.and_eq_true]
    constructor
    · exact List.any_eq_true.mpr ⟨x,bounded_candidates x hx (ex ▸ hn),by simp [ex,px]⟩
    · apply List.all_eq_true.mpr
      intro x hx
      cases hp : passes qs (cofactor x) with
      | false => simp
      | true => simp [lower x (listed_legal hx) hp]
  · intro h
    simp only [certificate, Bool.and_eq_true] at h
    obtain ⟨ha,hb⟩ := h
    obtain ⟨x,hx,hp⟩ := List.any_eq_true.mp ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hm,hp⟩ := hp
    refine ⟨⟨x,listed_legal hx,hp,hm⟩,?_⟩
    intro y hy py
    by_cases le : modulus y ≤ 660
    · have h := List.all_eq_true.mp hb y (bounded_candidates y hy le)
      simp [py] at h
      exact h
    · omega

theorem prime_survives {k : Nat} (pr : Prime k) (qs : List Nat) : passes qs k = true := by
  apply List.all_eq_true.mpr
  intro q _
  have h : ¬ (1 < q ∧ q < k ∧ q ∣ k) := fun hh => pr.2 ⟨q,hh⟩
  simp [blocks,h]

theorem universal_ceiling (qs : List Nat) :
    ∃ x, Legal x ∧ passes qs (cofactor x) = true ∧ modulus x = 660 := by
  have pr : Prime 659 := ((classification 3 55 659).2 ⟨rfl,rfl,rfl⟩).2.2.1
  exact ⟨(3,55,659),by decide,prime_survives pr qs,rfl⟩

theorem bounded_witness_transfer {p a u k : Nat} (h : Solution p a u k)
    (bound : (4*a*u)^2 ≤ p) (qs : List Nat) :
    ∃ a u k : Nat, 0<a ∧ 0<u ∧ 4*a*u ∣ k+1 ∧ k ∣ p+a*(4*a*u) ∧
      passes qs k = true ∧ (4*a*u)^2 ≤ p :=
  ⟨a,u,k,h.1,h.2.1,h.2.2.2.1,h.2.2.2.2,prime_survives h.2.2.1 qs,bound⟩

/-- Prime divisors that can block a candidate at or below the ceiling. -/
def support : List Nat := [3,5,11,13,31,47,67,107,151,293]
private def tag (q : Nat) := if q ∈ support then q else 0
private def tags := 0 :: support

private def known (k q : Nat) : Bool :=
  !(blocks q k) || decide (q ∈ support) ||
    support.any (fun f => decide (1 < f ∧ f < q ∧ f ∣ q))

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem prime_support {x : Triple} (hx : x ∈ small) {q : Nat} (hp : Prime q)
    (h : blocks q (cofactor x) = true) : q ∈ support := by
  have checked : small.all (fun t =>
      (List.range (cofactor t)).all (known (cofactor t))) = true := by decide +kernel
  have hh := of_decide_eq_true h
  have hk := List.all_eq_true.mp (List.all_eq_true.mp checked _ hx) q
    (List.mem_range.mpr hh.2.1)
  by_cases hn : q ∈ support
  · exact hn
  have factor : support.any (fun f => decide (1 < f ∧ f < q ∧ f ∣ q)) = true := by
    simpa [known,h,hn] using hk
  obtain ⟨f,_,hf⟩ := List.any_eq_true.mp factor
  exact False.elim (hp.2 ⟨f,of_decide_eq_true hf⟩)

private theorem passes_tag {x : Triple} (hx : x ∈ small) (qs : List Nat)
    (hp : ∀ q ∈ qs, Prime q) :
    passes (qs.map tag) (cofactor x) = passes qs (cofactor x) := by
  induction qs with
  | nil => rfl
  | cons q rest ih =>
    have hq := hp q (by simp)
    have hr := ih (fun r h => hp r (by simp [h]))
    have one : blocks (tag q) (cofactor x) = blocks q (cofactor x) := by
      by_cases mem : q ∈ support
      · simp [tag,mem]
      · have h : blocks q (cofactor x) = false := by
          cases e : blocks q (cofactor x) with
          | false => rfl
          | true => exact False.elim (mem (prime_support hx hq e))
        rw [h]
        simp [tag,mem,blocks]
    simpa only [List.map_cons,passes,List.all_cons,one] using
      congrArg (fun z => !(blocks q (cofactor x)) && z) hr

private theorem scans_agree {xs : List α} {f g : α → Bool} (h : ∀ x ∈ xs, f x = g x) :
    xs.any f = xs.any g ∧ xs.all f = xs.all g := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a rest ih =>
    obtain ⟨ha,hb⟩ := ih (fun x hx => h x (by simp [hx]))
    simp only [List.any_cons, List.all_cons, h a (by simp), ha, hb, and_self]

private theorem cert_congr (xs qs : List Nat) (n : Nat)
    (matchRows : ∀ x ∈ small, passes xs (cofactor x) = passes qs (cofactor x)) :
    certificate xs n = certificate qs n := by
  unfold certificate
  have eq1 : ∀ x ∈ small, (decide (modulus x = n) && passes xs (cofactor x)) =
      (decide (modulus x = n) && passes qs (cofactor x)) := by
    intro x h; rw [matchRows x h]
  have eq2 : ∀ x ∈ small, (decide (n ≤ modulus x) || !(passes xs (cofactor x))) =
      (decide (n ≤ modulus x) || !(passes qs (cofactor x))) := by
    intro x h; rw [matchRows x h]
  rw [(scans_agree eq1).1, (scans_agree eq2).2]

private theorem cert_tag (qs : List Nat) (hp : ∀ q ∈ qs, Prime q) (n : Nat) :
    certificate (qs.map tag) n = certificate qs n :=
  cert_congr _ _ _ (fun _ h => passes_tag h qs hp)

private theorem tag_mem (q : Nat) : tag q ∈ tags := by
  by_cases h : q ∈ support <;> simp [tag,tags,h]

private theorem retained {f : Nat} (hf : f ∈ support) (nz : f ≠ 0) (qs : List Nat) :
    f ∈ qs.map tag ↔ f ∈ qs := by
  constructor
  · intro h
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp h
    by_cases h : q ∈ support
    · have hh : q = f := by simpa [tag,h] using eq
      exact hh ▸ hq
    · simp [tag,h] at eq; omega
  · intro h
    exact List.mem_map.mpr ⟨f,h,by simp [tag,hf]⟩

def pairDepth (qs : List Nat) : Nat :=
  if 13 ∈ qs ∧ 3 ∈ qs then 632 else if 13 ∈ qs ∧ 293 ∈ qs then 280 else 16

def optimalTriple (qs : List Nat) : Prop := 3 ∈ qs ∧ 13 ∈ qs ∧ (11 ∈ qs ∨ 47 ∈ qs)
instance (qs : List Nat) : Decidable (optimalTriple qs) := by unfold optimalTriple; infer_instance

theorem two_prime_depth (p q : Nat) (hp : Prime p) (hq : Prime q) :
    IsMinimum [p,q] (pairDepth [p,q]) := by
  have valid : ∀ r ∈ [p,q], Prime r := by simp_all
  have h : tags.all (fun i => tags.all (fun j =>
      certificate [i,j] (pairDepth [i,j]))) = true := by decide +kernel
  have hc := List.all_eq_true.mp (List.all_eq_true.mp h _ (tag_mem p)) _ (tag_mem q)
  have eq : pairDepth ([p,q].map tag) = pairDepth [p,q] := by
    unfold pairDepth
    simp only [retained (f:=13) (by decide) (by decide), retained (f:=3) (by decide) (by decide),
        retained (f:=293) (by decide) (by decide)]
  change certificate ([p,q].map tag) (pairDepth ([p,q].map tag)) = true at hc
  rw [eq,cert_tag [p,q] valid] at hc
  apply (minimum_iff _ ?_).2 hc
  unfold pairDepth
  split <;> (try split) <;> decide

theorem three_prime_optimal (p q r : Nat) (hp : Prime p) (hq : Prime q) (hr : Prime r) :
    IsMinimum [p,q,r] 660 ↔ optimalTriple [p,q,r] := by
  have valid : ∀ z ∈ [p,q,r], Prime z := by simp_all
  have h : tags.all (fun i => tags.all (fun j => tags.all (fun k =>
      decide ((certificate [i,j,k] 660 = true) ↔ optimalTriple [i,j,k])))) = true := by decide +kernel
  have hc := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h _ (tag_mem p)) _
      (tag_mem q)) _ (tag_mem r)
  have equiv := of_decide_eq_true hc
  change certificate ([p,q,r].map tag) 660 = true ↔ optimalTriple ([p,q,r].map tag) at equiv
  rw [cert_tag _ valid] at equiv
  rw [minimum_iff _ (by decide : 660 ≤ 660), equiv]
  unfold optimalTriple
  rw [retained (f:=3) (by decide) (by decide), retained (f:=13) (by decide) (by decide),
      retained (f:=11) (by decide) (by decide), retained (f:=47) (by decide) (by decide)]

theorem empty_depth : IsMinimum [] 16 := (minimum_iff [] (by decide)).2 (by decide +kernel)

theorem attainable_extrema :
    IsMinimum [3,13] 632 ∧ IsMinimum [13,293] 280 ∧
    IsMinimum [3,11,13] 660 ∧ IsMinimum [3,13,47] 660 := by
  exact ⟨(minimum_iff [3,13] (n:=632) (by decide)).2 (by decide +kernel),
    (minimum_iff [13,293] (n:=280) (by decide)).2 (by decide +kernel),
    (minimum_iff [3,11,13] (n:=660) (by decide)).2 (by decide +kernel),
    (minimum_iff [3,13,47] (n:=660) (by decide)).2 (by decide +kernel)⟩

/-- The factored condition whose eight minimal terms are the eight minimal filters. -/
def obstruction (qs : List Nat) : Prop :=
  (3 ∈ qs ∨ (31 ∈ qs ∧ 293 ∈ qs)) ∧
  ((13 ∈ qs ∧ (11 ∈ qs ∨ 47 ∈ qs)) ∨
    (11 ∈ qs ∧ 47 ∈ qs ∧ 107 ∈ qs ∧ 151 ∈ qs ∧ (5 ∈ qs ∨ 67 ∈ qs)))
instance (qs : List Nat) : Decidable (obstruction qs) := by unfold obstruction; infer_instance

private def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | a :: rest => let tail := subsets rest; tail ++ tail.map (List.cons a)

private theorem filter_listed (xs : List Nat) (f : Nat → Bool) :
    xs.filter f ∈ subsets xs := by
  induction xs with
  | nil => simp [subsets]
  | cons a rest ih =>
    cases e : f a with
    | false => simp [subsets,e,ih]
    | true =>
      rw [List.filter_cons]
      simp only [e,if_true,subsets,List.mem_append,List.mem_map]
      exact Or.inr ⟨_,ih,rfl⟩

theorem all_filter_obstruction (qs : List Nat) (hp : ∀ q ∈ qs, Prime q) :
    IsMinimum qs 660 ↔ obstruction qs := by
  let normalized := support.filter (fun q => decide (q ∈ qs))
  have keep {q : Nat} (hq : q ∈ support) : q ∈ normalized ↔ q ∈ qs := by
    simp [normalized,hq]
  have matchRows : ∀ x ∈ small, passes normalized (cofactor x) = passes qs (cofactor x) := by
    intro x hx
    apply Bool.eq_iff_iff.mpr
    change ((normalized.all _ = true) ↔ (qs.all _ = true))
    rw [List.all_eq_true, List.all_eq_true]
    constructor
    · intro h q hq
      cases e : blocks q (cofactor x) with
      | false => rfl
      | true =>
        have key := prime_support hx (hp q hq) e
        have conflict := h q ((keep key).mpr hq)
        simp [e] at conflict
    · intro h q hq
      exact h q (of_decide_eq_true (List.mem_filter.mp hq).2)
  have data : (subsets support).all (fun s => decide ((certificate s 660 = true) ↔ obstruction s)) = true :=
    by decide +kernel
  have hit : normalized ∈ subsets support := filter_listed _ _
  have norm := of_decide_eq_true (List.all_eq_true.mp data normalized hit)
  have a := cert_congr normalized qs 660 matchRows
  rw [minimum_iff _ (by decide : 660 ≤ 660), ← a, norm]
  unfold obstruction
  simp only [keep (q:=3) (by decide), keep (q:=31) (by decide), keep (q:=293) (by decide),
    keep (q:=13) (by decide), keep (q:=11) (by decide), keep (q:=47) (by decide),
    keep (q:=107) (by decide), keep (q:=151) (by decide), keep (q:=5) (by decide),
    keep (q:=67) (by decide)]

def patterns : List (List Nat) :=
  [[3,11,13], [3,13,47], [11,13,31,293], [13,31,47,293],
   [3,5,11,47,107,151], [3,11,47,67,107,151],
   [5,11,31,47,107,151,293], [11,31,47,67,107,151,293]]

def containsPattern (qs f : List Nat) : Bool := f.all (fun v => decide (v ∈ qs))

theorem exact_patterns (qs : List Nat) (hp : ∀ q ∈ qs, Prime q) :
    IsMinimum qs 660 ↔ patterns.any (containsPattern qs) = true := by
  rw [all_filter_obstruction qs hp]
  let normalized := support.filter (fun q => decide (q ∈ qs))
  have keep {q : Nat} (hq : q ∈ support) : q ∈ normalized ↔ q ∈ qs := by
    simp [normalized,hq]
  have same : obstruction normalized ↔ obstruction qs := by
    unfold obstruction
    simp only [keep (q:=3) (by decide), keep (q:=31) (by decide), keep (q:=293) (by decide),
      keep (q:=13) (by decide), keep (q:=11) (by decide), keep (q:=47) (by decide),
      keep (q:=107) (by decide), keep (q:=151) (by decide), keep (q:=5) (by decide),
      keep (q:=67) (by decide)]
  have data : (subsets support).all (fun s =>
      decide (obstruction s ↔ patterns.any (containsPattern s) = true)) = true := by decide +kernel
  have hit : normalized ∈ subsets support := filter_listed _ _
  have norm := of_decide_eq_true (List.all_eq_true.mp data normalized hit)
  have supported : patterns.all (fun f => f.all (fun q => decide (q ∈ support))) = true := by decide
  have invariant : ∀ f ∈ patterns, containsPattern normalized f = containsPattern qs f := by
    intro f hf
    unfold containsPattern
    apply (scans_agree _).2
    intro q hq
    have mem := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp supported f hf) q hq)
    simp only [keep mem]
  rw [← same, norm, (scans_agree invariant).1]

theorem patterns_irredundant : patterns.length = 8 ∧ patterns.Nodup ∧
    patterns.all (fun f => f.all (fun q =>
      !(patterns.any (containsPattern (f.filter (fun v => v != q)))))) = true := by decide +kernel

#print axioms bounded_candidates
#print axioms minimum_iff
#print axioms universal_ceiling
#print axioms two_prime_depth
#print axioms three_prime_optimal
#print axioms empty_depth
#print axioms attainable_extrema
#print axioms bounded_witness_transfer
#print axioms all_filter_obstruction
#print axioms exact_patterns
#print axioms patterns_irredundant
end Plenum.FilterDepth
