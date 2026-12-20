import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Divisibility.Basic
namespace Exchange
variable {α : Type} {X Y Z : ℕ → α} {n N h i r b d a : ℕ}

def Hit (n : ℕ) (X Y : ℕ → α) (a : ℕ) : Prop :=
  ∀ j, a+j < n → X (a+j) = Y j

theorem Hit.restrict (e : Hit n X Y a) (le : N ≤ n) : Hit N X Y a :=
  fun j hj => e j (by omega)

theorem Hit.chain (e : Hit n X Y a) (f : Hit n Y Z b) : Hit n X Z (a+b) := by
  intro j hj
  rw [Nat.add_assoc, e _ (by omega), f _ (by omega)]

theorem Hit.minus (e : Hit n X X a) (f : Hit n X X b)
    (ab : a ≤ b) (room : a+b ≤ n) : Hit n X X (b-a) := by
  intro j hj
  by_cases ok : b+j < n
  · have z := e (b-a+j) (by omega)
    rw [show a+(b-a+j)=b+j by omega,f j ok] at z
    exact z.symm
  · have z := f (j-a) (by omega)
    rw [show b+(j-a)=b-a+j by omega] at z
    have t := e (j-a) (by omega)
    rw [show a+(j-a)=j by omega] at t
    exact z.trans t.symm

theorem Hit.prefix (e : Hit n X Y a) (p : Hit n X X d) (le : N+a ≤ n) :
    Hit N Y Y d := by
  intro j hj
  rw [← e (d+j) (by omega), ← e j (by omega), show a+(d+j)=d+(a+j) by omega,
      p _ (by omega)]

theorem Hit.fill (e : Hit n X Y a) (p : Hit n Y Y d)
    (q : Hit N X X d) (le : a+d ≤ N) : Hit n X X d := by
  intro j hj
  by_cases lo : j < a
  · exact q _ (by omega)
  · rw [show d+j=a+(d+(j-a)) by omega,e _ (by omega),p _ (by omega)]
    have z := e (j-a) (by omega)
    rw [show a+(j-a)=j by omega] at z
    exact z.symm

theorem Hit.raisePeriod (e : Hit n X X a) (q : Hit N X X d) (pos : 0 < a) (room : a+d ≤ N) :
    Hit n X X d := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases lo : d+j < N
    · exact q j lo
    have z := e (j-a) (by omega)
    rw [show a+(j-a)=j by omega] at z
    rw [show d+j=a+(d+(j-a)) by omega,e _ (by omega),ih (j-a) (by omega) (by omega)]
    exact z.symm

/-- The two length-N prefixes are coupled by exchanging the words at shift i. -/
structure Linked (X Y : ℕ → α) (n N i r : ℕ) : Prop where
  split : n = N+i
  ip : 0 < i
  rp : 0 < r
  xy : Hit n X Y i
  yx : Hit n Y X i
  ban : ∀ d, 0 < d → d < i+r → Hit n X X d → Hit n Y Y d → False
  firstX : ∀ d, 0 < d → d < r → ¬ Hit N X X d
  firstY : ∀ d, 0 < d → d < r → ¬ Hit N Y Y d

namespace Linked
variable (w : Linked X Y n N i r)
include w

theorem flip : Linked Y X n N i r :=
  ⟨w.split,w.ip,w.rp,w.yx,w.xy,fun d a b u v => w.ban d a b v u,w.firstY,w.firstX⟩

theorem transcode (e : Hit n X Y i) (Z : ℕ → α) (a : ℕ) :
    Hit n X Z (i+a) ↔ Hit N Y Z a := by
  have := w.split
  constructor
  · intro f j hj
    rw [← e (a+j) (by omega), ← Nat.add_assoc]
    exact f j (by omega)
  · intro f j hj
    rw [Nat.add_assoc, e _ (by omega), f _ (by omega)]

theorem forbid (hx : Hit N X X d) (hy : Hit N Y Y d) (pos : 0 < d)
    (sm : d < i+r) (space : i+d ≤ N) : False := by
  have hsplit := w.split
  have ext (U V : ℕ → α) (e : Hit n U V i) (a : Hit N U U d) (b : Hit N V V d) :
      Hit n U U d := by
    intro j hj
    by_cases lo : d+j<N
    · exact a j lo
    have z := e (j-i) (by omega)
    rw [show i+(j-i)=j by omega] at z
    rw [show d+j=i+(d+(j-i)) by omega,e _ (by omega),b _ (by omega)]
    exact z.symm
  exact w.ban d pos sm (ext X Y w.xy hx hy) (ext Y X w.yx hy hx)

theorem onlyOne (p : Hit n X X d) (pos : 0 < d) (sm : d < i+r)
    (space : i+d ≤ N) : False := by
  have hsplit := w.split
  exact w.forbid (p.restrict (by omega)) (w.xy.prefix p (by omega)) pos sm space

theorem noSecond (e : Hit N Y X r) (f : Hit N Y X b)
    (rb : r < b) (space : i+r+b ≤ N) (sm : b < i) : False := by
  have := w.split
  have p := (w.transcode w.xy X r).mpr e
  have q := (w.transcode w.xy X b).mpr f
  exact w.onlyOne (p.minus q (by omega) (by omega)) (by omega) (by omega) (by omega)

theorem noOpposite (e : Hit N Y X r) (f : Hit N X Y b)
    (space : i+r+b ≤ N) (sm : b < i) : False := by
  have := w.rp
  exact w.forbid (by simpa [Nat.add_comm] using f.chain e)
    (e.chain f) (by omega) (by omega) (by omega)

theorem noLoopLeft (e : Hit N Y X a) (f : Hit N X X d)
    (space : i+a+d ≤ N) (pos : 0 < d) (sm : d < i+r) : False := by
  have := w.split
  have pref : Hit (a+d) Y Y d := (w.xy.restrict (N:=N) (by omega)).prefix f (by omega)
  exact w.forbid f (e.fill f pref (by omega)) pos sm (by omega)

theorem noLoopRight (e : Hit N Y X a) (f : Hit N Y Y d)
    (space : i+a+d ≤ N) (pos : 0 < d) (sm : d < i+r) : False := by
  have := w.split
  have pref : Hit (i+d) X X d := e.prefix f (by omega)
  have g := (w.xy.restrict (N:=N) (by omega)).fill f pref (by omega)
  exact w.forbid g f pos sm (by omega)

theorem noOtherLoop (e : Hit N Y Y r) (f : Hit N X X b)
    (space : i+r+b ≤ N) (pos : 0 < b) : False := by
  have := w.split
  have := w.ip
  have := w.rp
  have pref : Hit (b+r) X X r := (w.yx.restrict (N:=N) (by omega)).prefix e (by omega)
  exact w.forbid (f.raisePeriod pref pos (by omega)) e (by omega) (by omega) (by omega)

theorem multiples (e : Hit N Y Y r) (space : i+r+b ≤ N) (pos : 0 < b) :
    Hit N Y Y b ↔ r ∣ b := by
  have := w.rp
  constructor
  · intro f
    induction b using Nat.strong_induction_on with
    | h b ih =>
      rcases lt_trichotomy b r with lt|eq|gt
      · exact False.elim (w.firstY b pos lt f)
      · rw [eq]; exact Nat.dvd_refl r
      · have hd := ih (b-r) (by omega) (by omega) (by omega) (e.minus f (by omega) (by omega))
        simpa [Nat.sub_add_cancel (Nat.le_of_lt gt)] using Nat.dvd_add hd (Nat.dvd_refl r)
  · rintro ⟨l,rfl⟩
    clear space pos
    induction l with
    | zero => intro j _; simp
    | succ t ih =>
      rw [Nat.mul_succ]
      exact ih.chain e
/- Rotating a comparison through a half turn preserves it whenever
    the compared part contains at least two half turns. -/
omit w in
theorem rotate {U V : ℕ → α} (xy : Hit n X Y i) (yx : Hit n Y X i)
    (uv : Hit n U V i) (vu : Hit n V U i) (e : Hit n X U h)
    (room : h+i+i ≤ n) : Hit n Y V h := by
  intro j hj
  by_cases t : j<i
  · rw [← xy (h+j) (by omega), show i+(h+j)=h+(i+j) by omega,
      e _ (by omega),uv _ (by omega)]
  · have z := vu (j-i) (by omega)
    rw [show i+(j-i)=j by omega] at z
    rw [show h+j=i+(h+(j-i)) by omega,yx _ (by omega),e _ (by omega)]
    exact z.symm

theorem doubleSelf (e : Hit n X X (i+r)) :
    Hit n X X (i+r+(i+r)) ∧ Hit n Y Y (i+r+(i+r)) := by
  refine ⟨e.chain e,?_⟩
  intro j hj
  have f := (w.xy.chain w.yx) (r+j)
  have g := e (i+j) (by omega)
  rw [show i+r+(i+j)=i+i+(r+j) by omega,f (by omega),w.xy j (by omega)] at g
  rw [show i+r+(i+r)+j=i+(i+r+(r+j)) by omega,w.yx _ (by omega),
    e _ (by omega)]
  exact g

theorem doubleCross (e : Hit n X Y (i+r)) :
    Hit n X X (i+r+(i+r)) ∧ Hit n Y Y (i+r+(i+r)) := by
  have := w.split
  have p := (w.transcode w.xy Y r).mp e
  have g := p.chain p
  constructor
  · intro j hj
    rw [show i+r+(i+r)+j=i+(r+r+(i+j)) by omega,
      w.xy _ (by omega), g _ (by omega),w.yx j (by omega)]
  · intro j hj
    rw [show i+r+(i+r)+j=i+i+(r+r+j) by omega,
      (w.yx.chain w.xy) _ (by omega),g _ (by omega)]

theorem afterSelf (e : Hit n X X (i+r)) (rb : r < b)
    (space : i+r+b ≤ N) (sm : b < i) :
    ¬Hit n X X (i+b) ∧ ¬Hit n X Y (i+b) ∧
    ¬Hit n Y X (i+b) ∧ ¬Hit n Y Y (i+b) := by
  have t := (w.transcode w.xy X r).mp e
  rw [w.transcode w.xy X b,w.transcode w.xy Y b,
      w.flip.transcode w.yx X b,w.flip.transcode w.yx Y b]
  exact ⟨fun f => w.noSecond t f rb space sm,
    fun f => w.noLoopRight t f space (by omega) (by omega),
    fun f => w.noLoopLeft t f space (by omega) (by omega),
    fun f => w.noOpposite t f space sm⟩

theorem afterCross (e : Hit n X Y (i+r)) (rb : r < b)
    (space : i+r+b ≤ N) :
    ¬Hit n X X (i+b) ∧ (Hit n X Y (i+b) ↔ r ∣ b) ∧
    ¬Hit n Y X (i+b) ∧ ¬Hit n Y Y (i+b) := by
  have t := (w.transcode w.xy Y r).mp e
  have := w.ip
  have := w.rp
  rw [w.transcode w.xy X b,w.transcode w.xy Y b,
      w.flip.transcode w.yx X b,w.flip.transcode w.yx Y b]
  exact ⟨fun f => w.noLoopRight f t (by omega) (by omega) (by omega),
    w.multiples t space (by omega),
    fun f => w.noOtherLoop t f space (by omega),
    fun f => w.flip.noLoopLeft f t (by omega) (by omega) (by omega)⟩

end Linked
#print axioms Linked.afterSelf
#print axioms Linked.afterCross
#print axioms Linked.doubleSelf
#print axioms Linked.doubleCross
end Exchange

