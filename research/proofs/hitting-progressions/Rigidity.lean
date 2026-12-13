import TwoSteps

/- A local certificate and the rigidity of the optimal periodic word. -/
namespace ProgressionBound.Rigidity

def Period (p : Nat) (f : Nat → Nat) := ∀ x, f (x+p)=f x

theorem join (f : Nat → Nat) (d n m x : Nat) :
    win f d (n+m) x = win f d n x + win f d m (x+n*d) := by
  unfold win
  rw [append_total]
  simp only [Nat.add_mul, Nat.add_assoc]

theorem head (f : Nat → Nat) (d n x : Nat) :
    win f d (1+n) x = f x + win f d n (x+d) := by
  rw [join]
  simp [win,total_succ]

theorem group (f : Nat → Nat) (d n m x : Nat) :
    win f d (n*m) x = win (win f d m) (m*d) n x := by
  induction n with
  | zero => simp [win]
  | succ n ih =>
    rw [Nat.succ_mul, join, ih, Nat.mul_assoc]
    exact (total_succ n (fun i => win f d m (x+i*(m*d)))).symm

theorem lower {f : Nat → Nat} {a : Nat} (d n x : Nat) (h : ∀ i, a ≤ f i) :
    n*a ≤ win f d n x := by
  rw [← total_const n a]
  exact total_mono fun _ _ => h _

theorem point {f : Nat → Nat} {i d n x : Nat} (hi : i<n) :
    f (x+i*d) ≤ win f d n x := term_le hi (fun j => f (x+j*d))

theorem positive {f : Nat → Nat} {d n x : Nat} (h : 0 < win f d n x) :
    ∃ i, i<n ∧ 0 < f (x+i*d) := by
  apply Classical.byContradiction
  intro z
  have zero : win f d n x ≤ n*0 := by
    apply below
    intro i hi
    exact Nat.le_of_not_lt (fun hp => z ⟨i,hi,hp⟩)
  omega

theorem local_bound {k t : Nat} {h : Nat → Nat} (hit : Hits h (pairSteps k t) k) (x : Nat) :
    1+(k-1)*t ≤ win h 1 (1+(k-1)*t*k) x := by
  obtain ⟨j,hj,atj⟩ := positive (hit _ (Or.inr rfl) x)
  have unit := hit _ (Or.inl rfl)
  let a := j*t
  let b := (k-1)*t-a
  have le : a ≤ (k-1)*t := Nat.mul_le_mul_right t (by omega)
  have id : 1+(k-1)*t*k = a*k+(1+b*k) := by
    have eq : (k-1)*t=a+b := by unfold b; omega
    rw [eq, Nat.add_mul]; omega
  have lo (n y : Nat) : n ≤ win h 1 (n*k) y := by
    rw [group]
    simpa only [Nat.mul_one] using lower (k*1) n y unit
  have aj : j*(k*t)=a*k := by unfold a; rw [Nat.mul_comm k t, Nat.mul_assoc]
  rw [aj] at atj
  rw [id, join, Nat.mul_one, head]
  have := lo a x
  have := lo b (x+a*k+1)
  unfold b at *
  omega

theorem period_win {p : Nat} {f : Nat → Nat} (per : Period p f) (d n : Nat) :
    Period p (win f d n) := by
  intro x
  unfold win
  unfold Period at per
  simp only [show ∀ i, x+p+i*d=x+i*d+p from fun i => by omega, per]

theorem cycle {p : Nat} {f : Nat → Nat} (per : Period p f) (x : Nat) :
    win f 1 p x = total p f := by
  induction x with
  | zero => simp [win]
  | succ x ih =>
    have a := slide f 1 p x
    rw [Nat.mul_one, per, ih] at a
    omega

theorem mass {p : Nat} {f : Nat → Nat} (per : Period p f) (d n : Nat) :
    total p (win f d n) = n * total p f := by
  unfold win
  rw [transpose p n (fun i j => f (i+j*d))]
  have eq (j : Nat) : total p (fun i => f (i+j*d)) = total p f := by
    simpa [win, Nat.add_comm] using cycle per (j*d)
  simp only [eq, total_const]

theorem excess_mass {p : Nat} {f : Nat → Nat} (lo : ∀ i, 1≤f i) :
    total p (fun i => f i-1)+p = total p f := by
  have e : (fun i => f i-1+1)=f := funext fun i => Nat.sub_add_cancel (lo i)
  have a := total_add p (fun i => f i-1) (fun _ => 1)
  rw [e, total_const, Nat.mul_one] at a
  exact a.symm

theorem full {p : Nat} {f : Nat → Nat} (per : Period p f) (hp : 0<p)
    (z : total p f=0) (x : Nat) : f x=0 := by
  have a := point (x:=x) (d:=1) (f:=f) hp
  rw [cycle per,z,Nat.zero_mul,Nat.add_zero] at a
  omega

theorem saturated {p : Nat} {h : Nat → Nat} {m n : Nat} (per : Period p h)
    (hp : 0<p) (lo : ∀ x, m ≤ win h 1 n x) (eq : n*total p h=p*m) :
    ∀ x, win h 1 n x = m := by
  let e := fun x => win h 1 n x - m
  have ep : Period p e := fun x => by unfold e; rw [period_win per 1 n x]
  have a := total_add p e (fun _ => m)
  have u : (fun i => e i + m) = win h 1 n := funext fun i => Nat.sub_add_cancel (lo i)
  rw [u, total_const, mass per, eq] at a
  intro x
  have z := full ep hp (by omega) x
  have := lo x
  unfold e at z
  omega

theorem induced {p : Nat} {h : Nat → Nat} {m : Nat} (hlo : ∀ x, win h 1 p x = m) :
    Period p h := by
  intro x
  have e := slide h 1 p x
  rw [hlo,hlo,Nat.mul_one] at e
  omega


def excess (h : Nat → Nat) (k x : Nat) := win h 1 k (x+1)-1

theorem balance {h : Nat → Nat} {k q : Nat} (unit : ∀ x, 1 ≤ win h 1 k x)
    (eq : ∀ x, win h 1 (1+q*k) x=1+q) (x : Nat) :
    h x + win (excess h k) k q x = 1 := by
  have a := eq x
  rw [head, group, Nat.mul_one] at a
  have b := excess_mass (p:=q) (f:=fun i => win h 1 k (x+1+i*k)) (fun i => unit _)
  change h x + total q (fun i => win h 1 k (x+1+i*k))=1+q at a
  simp only [] at b
  unfold win excess
  simp only [show ∀ i, x+i*k+1=x+1+i*k from fun i => by omega]
  omega

theorem separated {k t q : Nat} {h e : Nat → Nat}
    (hk : 1<k) (ht : 0<t) (qt : q=(k-1)*t)
    (long : ∀ x, 1 ≤ win h (k*t) k x) (bal : ∀ x, h x + win e k q x = 1)
    {x : Nat} (ex : 0 < e x) (r : Nat) (hr : 0<r) (endp : r<k*t) :
    e (x+r*k)=0 := by
  have hq : 0<q := qt ▸ Nat.mul_pos (by omega) ht
  by_cases small : r<q
  · have a := bal x
    rw [show q=1+(q-1) by omega,head] at a
    have b := point (x:=x+k) (f:=e) (d:=k) (n:=q-1) (i:=r-1) (by omega)
    have sh : x+k+(r-1)*k=x+r*k := by
      rw [Nat.add_assoc, Nat.add_comm k, ← Nat.succ_mul, show (r-1).succ=r by omega]
    rw [sh] at b
    omega
  · obtain ⟨i,hi,hit⟩ := positive (long x)
    have a := bal (x+i*(k*t))
    by_cases z : i=0
    · subst i
      have b := point (x:=x) (f:=e) (d:=k) hq
      simp only [Nat.zero_mul,Nat.add_zero] at a b hit
      omega
    have bot : i*t ≤ q := qt ▸ Nat.mul_le_mul_right t (by omega)
    have top : t ≤ i*t := by simpa using Nat.mul_le_mul_right t (show 1≤i by omega)
    have kt : k*t=q+t := by rw [qt,← Nat.succ_mul,show (k-1).succ=k by omega]
    have b := point (x:=x+i*(k*t)) (d:=k) (f:=e) (n:=q) (i:=r-i*t) (by omega)
    have sh : x+i*(k*t)+(r-i*t)*k=x+r*k := by
      rw [Nat.mul_comm k t, ← Nat.mul_assoc, Nat.add_assoc, ← Nat.add_mul]
      rw [Nat.add_sub_of_le (show i*t≤r by omega)]
    rw [sh] at b
    omega

theorem sparse {k d : Nat} {e : Nat → Nat} (bin : Binary e)
    (sep : ∀ {x}, 0<e x → ∀ r, 0<r → r<d → e (x+r*k)=0) :
    ∀ x, win e k d x ≤ 1 := by
  suffices ∀ n, n≤d → ∀ x, win e k n x ≤ 1 from this d (Nat.le_refl d)
  intro n
  induction n with
  | zero => simp [win]
  | succ n ih =>
    intro hn x
    rw [Nat.add_comm n 1, head]
    by_cases zero : e x=0
    · rw [zero,Nat.zero_add]
      exact ih (by omega) _
    · have bound : win e k n (x+k) ≤ n*0 := by
        apply below
        intro i hi
        have b := sep (x:=x) (by omega) (i+1) (by omega) (by omega)
        rw [Nat.succ_mul,show x+(i*k+k)=x+k+i*k by omega] at b
        exact Nat.le_of_eq b
      have := bin x
      omega

theorem total_of_constant {n a : Nat} {f : Nat → Nat} (c : ∀ x, f x = a) :
    total n f = n*a := by
  rw [show f=(fun _ => a) from funext c, total_const]

theorem jump {p : Nat} {f : Nat → Nat} (per : Period p f) (x m : Nat) :
    f (x+m*p)=f x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, per, ih]

theorem stride_cycle {p q k : Nat} {f : Nat → Nat} (per : Period p f)
    (ps : p=1+q*k) (x : Nat) : win f k p x = total p f := by
  have rot : Period k (win f k p) := by
    intro i
    have eq := slide f k p i
    rw [Nat.mul_comm p k, jump per] at eq
    omega
  have one : Period 1 (win f k p) := by
    intro i
    rw [← jump rot (i+1) q, Nat.add_assoc, ← ps, period_win per k p i]
  have same (y : Nat) : win f k p y = win f k p 0 := by
    induction y with
    | zero => rfl
    | succ y ih => rw [one y, ih]
  have eq := mass per k p
  rw [total_of_constant same] at eq
  rw [same]
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0<p) eq

def gap (e : Nat → Nat) (k d x : Nat) := 1-win e k d x

theorem recover {p q k d r : Nat} {e : Nat → Nat}
    (per : Period p e) (ps : p=1+q*k) (pd : p=1+r*d)
    (sum : total p e=r) (sp : ∀ x, win e k d x≤1) (x : Nat) :
    e x = win (gap e k d) (d*k) r (x+k) := by
  have eq := stride_cycle per ps x
  rw [sum, show win e k p x = e x + win (win e k d) (d*k) r (x+k) by
    rw [pd, head, group]] at eq
  let u := fun i => win e k d (x+k+i*(d*k))
  have a := total_add r (fun i => 1-u i) u
  have b : (fun i => 1-u i+u i)=(fun _ => 1) := funext fun i => Nat.sub_add_cancel (sp _)
  rw [b,total_const,Nat.mul_one] at a
  change e x + total r u = r at eq
  change e x = total r (fun i => 1-u i)
  omega

theorem gap_mass {p k d r : Nat} {e : Nat → Nat}
    (per : Period p e) (pd : p=1+r*d)
    (sum : total p e=r) (sp : ∀ x, win e k d x≤1) :
    total p (gap e k d) = 1 := by
  have a := total_add p (gap e k d) (win e k d)
  have b : (fun i => gap e k d i+win e k d i)=(fun _ => 1) :=
    funext fun i => Nat.sub_add_cancel (sp i)
  rw [b,total_const,Nat.mul_one,mass per,sum,Nat.mul_comm d r] at a
  omega

theorem align_at {p : Nat} {f : Nat → Nat} (per : Period p f)
    (hp : 0<p) (sum : total p f=1) :
    ∃ a, a<p ∧ ∀ i, f (a+i) = if i%p=0 then 1 else 0 := by
  obtain ⟨a,ha,hit⟩ := positive (f:=f) (d:=1) (n:=p) (x:=0) (by rw [cycle per,sum]; decide)
  simp only [Nat.zero_add,Nat.mul_one] at hit
  refine ⟨a,ha,fun i => ?_⟩
  have all := cycle per a
  rw [sum, show p=1+(p-1) by omega, head] at all
  have hi := Nat.mod_lt i hp
  have go : f (a+i) = f (a+i%p) := by
    rw [← jump per (a+i%p) (i/p), Nat.add_assoc,Nat.mul_comm (i/p), Nat.mod_add_div]
  rw [go]
  split
  · rename_i z
    rw [z,Nat.add_zero]
    omega
  · have b := point (f:=f) (d:=1) (x:=a+1) (i:=i%p-1) (n:=p-1) (by omega)
    rw [Nat.mul_one,show a+1+(i%p-1)=a+i%p by omega] at b
    omega

theorem shifted {f g : Nat → Nat} {a b : Nat} (eq : ∀ i, f (a+i)=g (b+i))
    (d n x : Nat) : win f d n (a+x)=win g d n (b+x) := by
  unfold win
  simp only [Nat.add_assoc,eq]

def Opt (h : Nat → Nat) (k t : Nat) :=
  Hits h (pairSteps k t) k ∧
    ∃ n, 0<n ∧ Period n h ∧ (1+(k-1)*t*k)*total n h=n*(1+(k-1)*t)

theorem flag {h : Nat → Nat} {k t : Nat} (hk : 1<k) (ht : 0<t)
    (opt : Opt h k t) :
    let q := (k-1)*t
    let p := 1+q*k
    let d := k*t
    let e := excess h k
    let g := gap e k d
    Period p h ∧
    (∀ x, h x + win e k q x=1) ∧
    (∀ x, e x = win g (d*k) (k-1) (x+k)) ∧
    (∃ a, a<p ∧ ∀ i, g (a+i)=if i%p=0 then 1 else 0) := by
  let q := (k-1)*t
  let p := 1+q*k
  let d := k*t
  let e := excess h k
  have hq : 0<q := Nat.mul_pos (by omega) ht
  have hp : 0<p := by unfold p; omega
  have pd : p=1+(k-1)*d := by
    unfold p q d
    rw [Nat.mul_assoc, Nat.mul_comm t k]
  obtain ⟨hit,n,hn,per,eq⟩ := opt
  have unit := hit _ (Or.inl rfl)
  have all := saturated per hn (local_bound hit) eq
  have ph : Period p h := induced all
  have pe : Period p e := by
    intro x
    unfold e excess
    rw [show x+p+1=x+1+p by omega, period_win ph 1 k (x+1)]
  have mh : total p h = 1+q := by
    have a := all 0
    rw [cycle ph] at a
    exact a
  have se : total p e=k-1 := by
    have a := excess_mass (p:=p) (f:=fun i => win h 1 k (i+1)) (fun i => unit _)
    change total p e + p = total p (fun i => win h 1 k (i+1)) at a
    have b := cycle (period_win ph 1 k) 1
    rw [mass ph,mh,Nat.mul_add,Nat.mul_one,Nat.mul_comm k q] at b
    change total p (fun i => win h 1 k (1+i*1)) = k + q*k at b
    simp only [Nat.mul_one, Nat.add_comm 1] at b
    change total p (fun i => win h 1 k (i+1)) = k+q*k at b
    rw [b] at a
    have ps : p=1+q*k := rfl
    omega
  have bal : ∀ x, h x + win e k q x=1 := balance unit all
  have bin : Binary e := by
    intro x
    have a := point (x:=x) (d:=k) (f:=e) hq
    rw [Nat.zero_mul,Nat.add_zero] at a
    have := bal x
    omega
  have sp : ∀ x, win e k d x ≤ 1 :=
    sparse bin (fun {_} => separated hk ht rfl (hit _ (Or.inr rfl)) bal)
  have pg : Period p (gap e k d) := by
    intro x
    unfold gap
    rw [period_win pe k d x]
  exact ⟨ph,bal,recover pe (q:=q) rfl pd se sp, align_at pg hp (gap_mass pe pd se sp)⟩

/-- Periods of the input words are arbitrary and need not agree. -/
theorem one_orbit {h f : Nat → Nat} {k t : Nat} (hk : 1<k) (ht : 0<t)
    (oh : Opt h k t) (of' : Opt f k t) :
    ∃ s, ∀ x, h x=f (s+x) := by
  let q := (k-1)*t
  let p := 1+q*k
  let d := k*t
  obtain ⟨ph,balh,eh,a,ha,ga⟩ := flag hk ht oh
  obtain ⟨_,balf,ef,b,_,gb⟩ := flag hk ht of'
  have ge : ∀ i, gap (excess h k) k d (a+i)=gap (excess f k) k d (b+i) := by
    intro i
    exact (ga i).trans (gb i).symm
  have ee : ∀ i, excess h k (a+i) = excess f k (b+i) := by
    intro i
    rw [eh,ef,Nat.add_assoc,Nat.add_assoc]
    exact shifted ge (d*k) (k-1) (i+k)
  have same (x : Nat) : h (a+x)=f (b+x) := by
    have z := balh (a+x)
    rw [shifted ee k q x] at z
    have y := balf (b+x)
    exact Nat.add_right_cancel (z.trans y.symm)
  refine ⟨b+(p-a),fun x => ?_⟩
  have z := same (p-a+x)
  have ap : a≤p := Nat.le_of_lt ha
  rw [← Nat.add_assoc,Nat.add_sub_of_le ap,Nat.add_comm p x,ph x,← Nat.add_assoc] at z
  exact z


theorem period_divides {h : Nat → Nat} {k t n : Nat} (hk : 1<k) (ht : 0<t)
    (opt : Opt h k t) (pn : Period n h) : (1+(k-1)*t*k) ∣ n := by
  let e := excess h k
  have pe : Period n e := by
    intro i
    unfold e excess
    rw [show i+n+1=i+1+n by omega,period_win pn 1 k]
  have pg : Period n (gap e k (k*t)) := by
    intro i
    unfold gap
    rw [period_win pe k (k*t)]
  obtain ⟨_,_,_,a,_,form⟩ := flag hk ht opt
  have at0 := form 0
  simp only [Nat.add_zero, Nat.zero_mod, if_true] at at0
  have obs := form n
  rw [pg a, at0] at obs
  apply Nat.dvd_of_mod_eq_zero
  split at obs
  · assumption
  · contradiction

theorem carry_optimal {k t : Nat} (hk : 1<k) :
    let m := 1+(k-1)*t
    let p := 1+(k-1)*t*k
    Opt (mark m p) k t := by
  let m := 1+(k-1)*t
  let p := 1+(k-1)*t*k
  have hp : 0<p := by unfold p; omega
  have le : m≤p := by
    have a := Nat.mul_le_mul_left ((k-1)*t) (show 1≤k by omega)
    rw [Nat.mul_one] at a
    unfold m p
    omega
  obtain ⟨_,g,_,hit,per,cnt⟩ := sharp_pair k t (by omega)
  have equal (n : Nat) : total n g = total n (mark m p) := by
    apply Nat.eq_of_mul_eq_mul_left hp
    exact Nat.add_right_cancel ((cnt n).trans (mark_count hp le n).symm)
  have same : mark m p = g := by
    funext i
    have a := equal (i+1)
    rw [total_succ, total_succ, equal i] at a
    exact (Nat.add_left_cancel a).symm
  change Opt (mark m p) k t
  rw [same]
  refine ⟨hit,p,hp,fun i => by rw [Nat.add_comm]; exact per i,?_⟩
  have z := cnt p
  change p * total p g + (p*m)%p=p*m at z
  simpa only [Nat.mul_mod_right,Nat.add_zero] using z

/-- Among all periods there is exactly one optimal orbit. Every period of
    an optimizer is a multiple of the displayed period. -/
theorem classification {k t : Nat} (hk : 1<k) (ht : 0<t) :
    let m := 1+(k-1)*t
    let p := 1+(k-1)*t*k
    Opt (mark m p) k t ∧ ∀ h, Opt h k t →
      Period p h ∧ (∀ n, Period n h → p ∣ n) ∧ ∃ s, ∀ x, h x=mark m p (s+x) := by
  refine ⟨carry_optimal hk,fun h opt => ?_⟩
  exact ⟨(flag hk ht opt).1,fun _ => period_divides hk ht opt,
         one_orbit hk ht opt (carry_optimal hk)⟩

end ProgressionBound.Rigidity


namespace ProgressionBound
#print Rigidity.Opt
#check Rigidity.classification
#print axioms Rigidity.local_bound
#print axioms Rigidity.one_orbit
#print axioms Rigidity.classification
end ProgressionBound
