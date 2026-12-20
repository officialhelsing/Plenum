import TwoGap
namespace Rim
open Avoidance Avoidance.Words Avoidance.Overlap Avoidance.OpenPair Avoidance.Contrast Avoidance.Rigidity Avoidance.Single
open Boundary.TwoEnds PowerSeries
noncomputable section
variable {k h : ℕ} (u v : Dict k)
set_option maxHeartbeats 2000000

theorem fill (x : Bool) (w : Word) (e : w <+: (x::w)) : w = List.replicate w.length x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.cons_prefix_cons] at e
    obtain ⟨rfl,e⟩ := e
    rw [List.length_cons,List.replicate_succ,← ih e]

def constant_link (p q : Word) (k : ℕ) : Prop :=
  (p.drop (k-1)).headD false = p.getLastD false ∧
  p.getLastD false = q.headD false ∧ q.headD false = q.tail.headD false

theorem repeated (p q : Word) (hp : p.length = k+1) (ht : h+1 ≤ k)
    (e : coeff h (corr p q) = 1) (f : coeff (h+1) (corr p q) = 1) :
    constant_link p q k := by
  have a₁ := read_match e
  have a₂ := read_match f
  have eq : p.drop (h+1) <+: p.drop h := by
    rw [a₁,a₂]
    have pre := List.take_prefix (p.length-(h+1)) (q.take (p.length-h))
    rwa [List.take_take,min_eq_left (by omega)] at pre
  rw [← List.drop_drop] at eq
  obtain ⟨x,w,ew⟩ := List.exists_cons_of_ne_nil
    (show p.drop h ≠ [] from by
      intro zz; have z := congrArg List.length zz; simp [hp] at z; omega)
  rw [ew] at eq
  have wf := fill x w eq
  have le := congrArg List.length ew
  rw [List.length_drop,hp,List.length_cons] at le
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show w.length ≠ 0 by omega)
  rw [hn,List.replicate_succ] at wf
  rw [wf] at ew
  have len := last_drop p h (by omega)
  rw [ew] at len
  have lv : p.getLastD false = x := by
    rw [← len,show x::x::List.replicate n x = List.replicate (n+2) x by
      rw [List.replicate_succ,List.replicate_succ]]
    have g : List.replicate (n+2) x ≠ [] := by simp
    exact (List.mem_replicate.mp (List.getLast_mem g)).2
  have drop : (p.drop (k-1)).headD false = x := by
    rw [show k-1 = h+n by omega,← List.drop_drop,ew,
      show x::x::List.replicate n x = List.replicate (n+2) x by
        rw [List.replicate_succ,List.replicate_succ],List.drop_replicate]
    simp [List.replicate_succ]
  have pre : (x::x::List.replicate n x) <+: q := by
    rw [← ew,a₁]; exact List.take_prefix _ _
  obtain ⟨z,rfl⟩ := pre
  exact ⟨drop.trans lv.symm,lv,rfl⟩

def clear (u : Dict k) :=
  ¬ constant_link u.p u.p k ∧ ¬ constant_link u.p u.q k ∧
  ¬ constant_link u.q u.p k ∧ ¬ constant_link u.q u.q k

theorem test : ∀ x y z w a b c d : Bool,
    let e := (code x y z w a b c d).1
    let aa := matchTwo x y a b
    let ab := matchTwo x y c d
    let ba := matchTwo z w a b
    let bb := matchTwo z w c d
    (e*(aa+bb-ab-ba) = -2 ∨ aa+ab+(ba+bb) = 0) →
    ¬ (x=y ∧ y=a ∧ a=b) ∧ ¬ (x=y ∧ y=c ∧ c=d) ∧
    ¬ (z=w ∧ w=a ∧ a=b) ∧ ¬ (z=w ∧ w=c ∧ c=d) := by decide

theorem clear_of (hk : 0 < k) (g : sig u 1 = -2 ∨ pop u 1 = 0) : clear u := by
  have e := congrArg Prod.fst (Boundary.TwoEnds.literal u hk)
  change orientation u = _ at e
  simp only [sig,e,pop,Pop,a,b,c,d,Contrast.S,signedSum,map_add,map_sub,
    readTwo hk _ _ u.hp u.hp,readTwo hk _ _ u.hp u.hq,readTwo hk _ _ u.hq u.hp,
    readTwo hk _ _ u.hq u.hq] at g
  exact test _ _ _ _ _ _ _ _ g

theorem edge_cap (r : Regular u) (z : clear u) (ht : h+1 ≤ k) (one : coeff h (Pop u) = 1) :
    let n := coeff h (Rows u)*coeff (h+1) (Cols u) + coeff (h+1) (Rows u)*coeff h (Cols u)
    (-2 ≤ n) ∧ n ≤ 2 ∧ (n = 2 → coeff h (Contrast.S u) = -1) ∧
      (n = -2 → coeff h (Contrast.S u) = 1) := by
  have aa := fun (e : coeff h (corr u.p u.p) = 1) f => z.1 (repeated _ _ u.hp ht e f)
  have ab := fun (e : coeff h (corr u.p u.q) = 1) f => z.2.1 (repeated _ _ u.hp ht e f)
  have ba := fun (e : coeff h (corr u.q u.p) = 1) f => z.2.2.1 (repeated _ _ u.hq ht e f)
  have bb := fun (e : coeff h (corr u.q u.q) = 1) f => z.2.2.2 (repeated _ _ u.hq ht e f)
  have row₁ := row_bound u u.p (h+1) r.1
  have row₂ := row_bound u u.q (h+1) r.1
  have col₁ := col_bound u u.p (h+1) r.2
  have col₂ := col_bound u u.q (h+1) r.2
  have ua := bounds u.p u.p (h+1)
  have ub := bounds u.p u.q (h+1)
  have uc := bounds u.q u.p (h+1)
  have ud := bounds u.q u.q (h+1)
  simp only [Rows,Cols,Pop,Contrast.S,signedSum,a,b,c,d,map_add,map_sub] at one ⊢
  rcases bit u.p u.p h with ha|ha <;> rcases bit u.p u.q h with hb|hb <;>
    rcases bit u.q u.p h with hc|hc <;> rcases bit u.q u.q h with hd|hd <;>
    simp [ha,hb,hc,hd] at one aa ab ba bb ⊢ <;> omega

#print axioms edge_cap
end
end Rim
