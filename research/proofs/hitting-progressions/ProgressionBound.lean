import Init

/- Finite prefix inequality for hitting simultaneous progressions.
   Addresses start at 0. A positive value means that an address was selected.
   The inequality also permits multiple marks at one address. -/
namespace ProgressionBound

def total (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec 0 (fun i s => s + f i) n

@[simp] theorem total_zero (f : Nat → Nat) : total 0 f = 0 := rfl
theorem total_succ (n : Nat) (f : Nat → Nat) :
    total (n+1) f = total n f + f n := rfl

theorem total_mono {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i ≤ g i) : total n f ≤ total n g := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [total_succ]
    exact Nat.add_le_add (ih fun i l => h i (by omega)) (h n (by omega))

theorem total_add (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total_succ, ih]; omega

theorem total_const (n a : Nat) : total n (fun _ => a) = n*a := by
  induction n with
  | zero => simp
  | succ n ih => rw [total_succ, ih, Nat.succ_mul]

theorem transpose (n m : Nat) (f : Nat → Nat → Nat) :
    total n (fun i => total m (f i)) =
      total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp [total_const]
  | succ n ih =>
    rw [total_succ, ih]
    simp only [total_succ, total_add]

theorem term_le {n i : Nat} (hi : i < n) (f : Nat → Nat) :
    f i ≤ total n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total_succ]
    by_cases h : i = n
    · subst i; omega
    · have := ih (by omega); omega

theorem below {n a : Nat} {f : Nat → Nat} (h : ∀ i, i<n → f i ≤ a) :
    total n f ≤ n*a := by
  rw [← total_const n a]
  exact total_mono h

theorem shift_le (h : Nat → Nat) {n t cap : Nat} (fit : t+n ≤ cap) :
    total n (fun i => h (t+i)) ≤ total cap h := by
  have e : total t h + total n (fun i => h (t+i)) = total (t+n) h := by
    induction n with
    | zero => simp
    | succ j ih =>
      rw [total_succ, ← Nat.add_assoc, ih (by omega), Nat.add_succ, total_succ]
  have monotone : ∀ a b : Nat, a ≤ b → total a h ≤ total b h := by
    intro a b
    induction b with
    | zero =>
      intro hab
      have : a = 0 := by omega
      subst a
      exact Nat.le_refl _
    | succ b ih =>
      intro hab
      by_cases eq : a = b+1
      · subst a; exact Nat.le_refl _
      · rw [total_succ]; have := ih (by omega); omega
  have := monotone _ _ fit
  omega

def win (h : Nat → Nat) (d k x : Nat) : Nat := total k (fun i => h (x+i*d))

theorem slide (h : Nat → Nat) (d k x : Nat) :
    win h d k x + h (x+k*d) = h x + win h d k (x+d) := by
  induction k with
  | zero => simp [win]
  | succ k ih =>
    have e : x+(k+1)*d = x+d+k*d := by rw [Nat.succ_mul]; omega
    unfold win at *
    rw [total_succ, total_succ, e, ih, Nat.add_assoc]

def Hits (h : Nat → Nat) (D : Nat → Prop) (k : Nat) : Prop :=
  ∀ d, D d → ∀ x, 1 ≤ win h d k x

def gain (h : Nat → Nat) (u v x : Nat) : Nat := h (v+x) - h (u+x)

inductive Path (D : Nat → Prop) (k R : Nat) : Nat → Nat → Nat → Prop
  | same (x : Nat) (hx : x ≤ R) : Path D k R x x 0
  | up (x d : Nat) (hd : D d) (hx : x+k*d ≤ R) : Path D k R x (x+k*d) 1
  | down (x d : Nat) (hd : D d) (hx : x+k*d ≤ R) : Path D k R (x+k*d) x 1
  | append {x y z c e : Nat} (p : Path D k R x y c) (q : Path D k R y z e) :
      Path D k R x z (c+e)

theorem upper_window (h : Nat → Nat) {d k t n cap : Nat}
    (fit : ∀ j, j < k → t+j*d+n ≤ cap) :
    total n (fun i => win h d k (t+i)) ≤ k*total cap h := by
  unfold win
  rw [transpose n k (fun i j => h (t+i+j*d))]
  apply below
  intro j hj
  apply Nat.le_trans _ (shift_le h (fit j hj))
  apply total_mono
  intro i _
  have e : t+i+j*d=t+j*d+i := by omega
  simp only [e, Nat.le_refl]

theorem edge (h : Nat → Nat) {d k t u v n cap : Nat}
    (fit : ∀ j, j<k → t+j*d+n ≤ cap)
    (extra : ∀ i, 1 + gain h u v i ≤ win h d k (t+i)) :
    total n (gain h u v) ≤ k * total cap h - n := by
  have hsum := Nat.le_trans (total_mono (n:=n) (f:=fun i => 1+gain h u v i)
    (g:=fun i => win h d k (t+i)) (fun i _ => extra i)) (upper_window h fit)
  rw [total_add n (fun _ => 1) (gain h u v), total_const, Nat.mul_one] at hsum
  omega

theorem path_gain {h : Nat → Nat} {D : Nat → Prop} {k R u v a n cap c : Nat}
    (hits : Hits h D k) (p : Path D k R u v c) (fit : R+a+n ≤ cap) :
    total n (gain h (u+a) (v+a)) ≤ c*(k*total cap h - n) := by
  induction p with
  | same x hx =>
    change total n (fun i => h (x+a+i) - h (x+a+i)) ≤ 0 * _
    simp [total_const]
  | up x d hd hx =>
    rw [Nat.one_mul]
    apply edge h (d:=d) (t:=x+a+d)
    · intro j hj
      have w := Nat.mul_le_mul_right d (show j+1≤k from hj)
      rw [Nat.succ_mul] at w
      omega
    · intro i
      have w := slide h d k (x+a+i)
      have z := hits d hd (x+a+i)
      have z' := hits d hd (x+a+i+d)
      unfold gain
      rw [show x+k*d+a+i=x+a+i+k*d by omega, show x+a+d+i=x+a+i+d by omega]
      omega
  | down x d hd hx =>
    rw [Nat.one_mul]
    apply edge h (d:=d) (t:=x+a)
    · intro j hj
      have w := Nat.mul_le_mul_right d (Nat.le_of_lt hj)
      omega
    · intro i
      have w := slide h d k (x+a+i)
      have z := hits d hd (x+a+i+d)
      have z' := hits d hd (x+a+i)
      unfold gain
      rw [show x+k*d+a+i=x+a+i+k*d by omega]
      omega
  | @append x y z b e p q ih ig =>
    rw [Nat.add_mul]
    apply Nat.le_trans _ (Nat.add_le_add ih ig)
    rw [← total_add]
    apply total_mono
    intro i _
    unfold gain
    omega

theorem split_window (h : Nat → Nat) {b m k u x : Nat}
    (hm : 0<m) (hit : 1 ≤ win h b k (u+x)) :
    1 ≤ win h b m (u+x) +
      total (k-m) (fun j => gain h (u+j*b) (u+m*b+j*b) x) := by
  apply Classical.byContradiction
  intro bad
  have vanish : ∀ i, i < k → h (u+x+i*b)=0 := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      by_cases small : i<m
      · have ti := term_le small (fun j => h (u+x+j*b))
        unfold win at bad
        omega
      · have prior := ih (i-m) (by omega) (by omega)
        have tj := term_le (show i-m<k-m by omega)
          (fun j => gain h (u+j*b) (u+m*b+j*b) x)
        have eq : i*b=(i-m)*b+m*b := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have a : u+m*b+(i-m)*b+x=u+x+i*b := by omega
        have b' : u+(i-m)*b+x=u+x+(i-m)*b := by omega
        unfold gain at *
        simp only [a,b',prior,Nat.sub_zero] at tj
        omega
  have z := below (n:=k) (a:=0) (f:=fun j => h (u+x+j*b))
    (fun j hj => Nat.le_of_eq (vanish j hj))
  unfold win at hit
  rw [Nat.mul_zero] at z
  omega

theorem prefix_bound {h : Nat → Nat} {D : Nat → Prop} {k R u b m c : Nat}
    (hits : Hits h D k) (hb : D b) (hu : u ≤ R) (hm : 0<m) (hmk : m ≤ k)
    (p : Path D k R u (u+m*b) c) (n : Nat) :
    (1+(k-m)*c)*n ≤ (m+(k-m)*c*k)*total (R+k*b+n) h := by
  let cap := R+k*b+n
  let M := total cap h
  have fits : ∀ i, i < k → u+i*b+n ≤ cap := by
    intro i hi
    have := Nat.mul_le_mul_right b (Nat.le_of_lt hi)
    unfold cap
    omega
  have floor : n ≤ k*M := by
    have hw := upper_window h fits
    have hh := total_mono (n:=n) (f:=fun _ => 1) (g:=fun i => win h b k (u+i))
      (fun i _ => hits b hb (u+i))
    rw [total_const,Nat.mul_one] at hh
    exact Nat.le_trans hh hw
  let f := fun x => win h b m (u+x)
  let g := fun x j => gain h (u+j*b) (u+m*b+j*b) x
  have lo := total_mono (n:=n) (f:=fun _ => 1)
    (g:=fun x => f x + total (k-m) (g x))
    (fun x _ => split_window h hm (hits b hb (u+x)))
  rw [total_const,Nat.mul_one,total_add n f (fun x => total (k-m) (g x)),
    transpose n (k-m) g] at lo
  have first : total n f ≤ m*M :=
    upper_window h (fun i hi => fits i (by omega))
  have rest : total (k-m) (fun j => total n (fun x => g x j)) ≤ (k-m)*(c*(k*M-n)) := by
    apply below
    intro j hj
    apply path_gain (a:=j*b) hits p
    have := Nat.mul_le_mul_right b (show j ≤ k by omega)
    unfold cap
    omega
  have hsum := Nat.le_trans lo (Nat.add_le_add first rest)
  rw [← Nat.mul_assoc, Nat.mul_sub] at hsum
  have aux := Nat.mul_le_mul_left ((k-m)*c) floor
  change (1+(k-m)*c)*n ≤ (m+(k-m)*c*k)*M
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc ((k-m)*c) k M]
  omega

theorem repeat_unit {D : Nat → Prop} (one : D 1) (k t R : Nat)
    (bound : k*t ≤ R) : Path D k R 0 (k*t) t := by
  induction t with
  | zero => simpa using (Path.same (D:=D) (k:=k) 0 (Nat.zero_le R))
  | succ t ih =>
    rw [Nat.mul_succ] at bound
    have p := ih (by omega)
    have q := Path.up (k:=k) (R:=R) (k*t) 1 one (by simp; exact bound)
    simpa [Nat.mul_succ] using Path.append p q

theorem two_step_lower {h : Nat → Nat} {D : Nat → Prop} {k t : Nat}
    (hk : 0<k) (hits : Hits h D k) (one : D 1) (long : D (k*t)) (n : Nat) :
    (1+(k-1)*t)*n ≤ (1+(k-1)*t*k)*total (k*t+k*(k*t)+n) h := by
  have p : Path D k (k*t) 0 (0+1*(k*t)) t := by
    simpa using repeat_unit one k t (k*t) (Nat.le_refl _)
  exact prefix_bound hits long (Nat.zero_le _) (Nat.zero_lt_succ 0) hk p n

#print axioms prefix_bound
#print axioms two_step_lower
end ProgressionBound

