import ProgressionBound
namespace ProgressionBound

def Binary (f : Nat → Nat) : Prop := ∀ i, f i ≤ 1

def Legal (D : Nat → Prop) (k n : Nat) (f : Nat → Nat) : Prop :=
  Binary f ∧ ∀ d, D d → ∀ x, x+(k-1)*d < n → 1 ≤ win f d k x

def Minimum (D : Nat → Prop) (k n a : Nat) : Prop :=
  (∃ f, Legal D k n f ∧ total n f = a) ∧
  (∀ f, Legal D k n f → a ≤ total n f)

theorem least_nat (P : Nat → Prop) (x : Nat) (ok : P x) :
    ∃ m, P m ∧ ∀ y, P y → m ≤ y := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases alt : ∃ t, t < x ∧ P t
    · obtain ⟨t,h,p⟩ := alt
      exact ih t h p
    · refine ⟨x,ok,?_⟩
      intro y py
      exact Nat.le_of_not_gt (fun h => alt ⟨y,h,py⟩)

theorem finite_minimum (D : Nat → Prop) {k : Nat} (n : Nat) (pos : 0 < k) :
    ∃ a, Minimum D k n a ∧ a ≤ n := by
  let P := fun m => ∃ f, Legal D k n f ∧ total n f = m
  have base : P n := by
    refine ⟨fun _ => 1, ⟨fun _ => Nat.le_refl _,?_⟩,?_⟩
    · intro d _ x _
      simp [win,total_const]; exact pos
    · simp [total_const]
  obtain ⟨a,ha,h⟩ := least_nat P n base
  exact ⟨a,⟨ha,fun f hf => h _ ⟨f,hf,rfl⟩⟩,h n base⟩

theorem append_total (f : Nat → Nat) (n t : Nat) :
    total (t+n) f = total t f + total n (fun i => f (t+i)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ, total_succ, ih, total_succ n, Nat.add_assoc]

theorem lower_all {D : Nat → Prop} {k n a : Nat} (hn : 0<n) (ha : Minimum D k n a)
    {f : Nat → Nat} (bin : Binary f) (hf : Hits f D k) (t : Nat) :
    a*t ≤ n*total t f + a*n := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t < n
    · have := Nat.mul_le_mul_left a (Nat.le_of_lt h)
      omega
    let x := t-n
    have xt : x+n=t := Nat.sub_add_cancel (by omega)
    have prior := ih x (by omega)
    have legal : Legal D k n (fun i => f (x+i)) := by
      refine ⟨fun _ => bin _,?_⟩
      intro d hd y _
      simpa [win,Nat.add_assoc] using hf d hd (x+y)
    have last := Nat.mul_le_mul_left n (ha.2 _ legal)
    rw [Nat.mul_comm n a] at last
    rw [← xt,Nat.mul_add,append_total,Nat.mul_add n]
    omega

def pad (f : Nat → Nat) (n s i : Nat) : Nat :=
  if i % (n+s) < n then f (i % (n+s)) else 1

theorem pad_step (f : Nat → Nat) (n s i : Nat) :
    pad f n s (n+s+i) = pad f n s i := by
  simp [pad]

theorem pad_total (f : Nat → Nat) (n s : Nat) :
    total (n+s) (pad f n s) = total n f + s := by
  have first : total n (pad f n s) = total n f := by
    have h : ∀ i, i<n → pad f n s i = f i := by
      intro i hi
      simp [pad,Nat.mod_eq_of_lt (show i<n+s by omega),hi]
    exact Nat.le_antisymm (total_mono fun i hi => Nat.le_of_eq (h i hi))
      (total_mono fun i hi => Nat.le_of_eq (h i hi).symm)
  have last : total s (fun i => pad f n s (n+i)) = total s (fun _ => 1) := by
    have h : ∀ i, i<s → pad f n s (n+i) = 1 := by
      intro i hi
      simp [pad,Nat.mod_eq_of_lt (show n+i<n+s by omega),show ¬n+i<n by omega]
    exact Nat.le_antisymm (total_mono fun i hi => Nat.le_of_eq (h i hi))
      (total_mono fun i hi => Nat.le_of_eq (h i hi).symm)
  rw [append_total,first,last,total_const,Nat.mul_one]

theorem pad_hits {D : Nat → Prop} {k n s : Nat} (pos : 0<k)
    (span : ∀ d, D d → (k-1)*d ≤ s) {f : Nat → Nat} (hf : Legal D k n f) :
    Hits (pad f n s) D k := by
  intro d hd x
  let y := x % (n+s)
  have modadd : ∀ u, y+u<n+s → (x+u)%(n+s)=y+u := by
    intro u hu
    rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (show x%(n+s)+u<n+s from hu)]
  by_cases high : n ≤ y
  · have h := term_le pos (fun j => pad f n s (x+j*d))
    have eq : pad f n s (x+0*d) = 1 := by
      have : ¬ x%(n+s) < n := Nat.not_lt.mpr high
      simp [pad,this]
    rw [eq] at h
    exact h
  by_cases fit : y+(k-1)*d < n
  · apply Nat.le_trans (hf.2 d hd y fit)
    unfold win
    apply total_mono
    intro i hi
    have := Nat.mul_le_mul_right d (show i≤k-1 by omega)
    have bound : y+i*d<n := by omega
    simp [pad,modadd (i*d) (by omega),bound]
  · have lim := span d hd
    have h := term_le (show k-1 < k by omega) (fun j => pad f n s (x+j*d))
    have eq : pad f n s (x+(k-1)*d) = 1 := by
      simp [pad,modadd ((k-1)*d) (by omega),fit]
    rw [eq] at h
    exact h

theorem periodic_counts {f : Nat → Nat} {p w : Nat} (hp : 0 < p)
    (per : ∀ i, f (p+i)=f i) (bin : Binary f) (mass : total p f=w)
    (t : Nat) :
    w*t ≤ p*total t f + p*p ∧ p*total t f ≤ w*t + p*p := by
  have upper : ∀ b, total b f ≤ b := by
    intro b
    simpa using (below (n:=b) (a:=1) (f:=f) (fun i _ => bin i))
  have hw : w ≤ p := mass ▸ upper p
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : t<p
    · have l := Nat.mul_le_mul hw (Nat.le_of_lt small)
      have r := Nat.mul_le_mul_left p (Nat.le_trans (upper t) (Nat.le_of_lt small))
      omega
    let x := t-p
    have eq : p+x=t := Nat.add_sub_of_le (by omega)
    obtain ⟨l,r⟩ := ih x (by omega)
    have split : total t f=w+total x f := by
      rw [← eq,append_total,mass]
      simp only [per]
    rw [split, ← eq, Nat.mul_add, Nat.mul_add p w, Nat.mul_comm w p]
    omega

/-- A finite minimization brackets every asymptotic hitting density from below.
A periodic binary set attains the upper endpoint with bounded counting error. -/
theorem density_bracket (D : Nat → Prop) {k n s : Nat} (hk : 0<k) (hn : 0<n)
    (span : ∀ d, D d → (k-1)*d ≤ s) :
    ∃ a, Minimum D k n a ∧ a ≤ n ∧
      (∀ f, Binary f → Hits f D k → ∀ t, a*t ≤ n*total t f + a*n) ∧
      ∃ g, Binary g ∧ Hits g D k ∧ (∀ i, g (n+s+i) = g i) ∧
        ∀ t, (a+s)*t ≤ (n+s)*total t g + (n+s)*(n+s) ∧
          (n+s)*total t g ≤ (a+s)*t + (n+s)*(n+s) := by
  obtain ⟨a,ha,le⟩ := finite_minimum D n hk
  obtain ⟨f,hf,hfa⟩ := ha.1
  have b : Binary (pad f n s) := by
    intro i
    unfold pad
    split
    · exact hf.1 _
    · exact Nat.le_refl _
  have wt := pad_total f n s
  rw [hfa] at wt
  exact ⟨a,ha,le,fun _ bin hit => lower_all hn ha bin hit,
    pad f n s,b,pad_hits hk span hf,pad_step f n s,
    periodic_counts (by omega) (pad_step f n s) b wt⟩

theorem bracket_precision {a n s r : Nat} (ha : a ≤ n) (hr : r*s ≤ n) :
    a*(n+s) ≤ n*(a+s) ∧ r*(n*(a+s) - a*(n+s)) ≤ n*(n+s) := by
  have mno := Nat.mul_le_mul_right s ha
  have gap : n*(a+s) - a*(n+s) ≤ n*s := by
    rw [Nat.mul_add,Nat.mul_add a,Nat.mul_comm n a]
    omega
  constructor
  · rw [Nat.mul_add,Nat.mul_add n a,Nat.mul_comm n a]
    omega
  · apply Nat.le_trans (Nat.mul_le_mul_left r gap)
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left n (by omega)

#print axioms density_bracket
#print axioms bracket_precision
end ProgressionBound

