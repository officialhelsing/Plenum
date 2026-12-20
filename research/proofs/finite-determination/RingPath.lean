import Progression
import Mathlib.Data.Nat.ModEq
namespace Exchange.Traces
variable {α : Type} {t p a b : ℕ}
set_option maxHeartbeats 900000

theorem walk_unique (co : Nat.Coprime t p) (x : ℕ) {n m : ℕ} (hn : n<t) (hm : m<t)
    (same : (x+n*p)%t=(x+m*p)%t) : n=m := by
  have e : n ≡ m [MOD t] :=
    Nat.ModEq.cancel_right_of_coprime co (Nat.ModEq.add_left_cancel' x same)
  change n%t=m%t at e
  rwa [Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hm] at e

theorem reach (co : Nat.Coprime t p) (x : ℕ) (bt : b<t) :
    ∃ n<t, (x+n*p)%t=b := by
  let f : Fin t → Fin t := fun j => ⟨(x+j.val*p)%t,Nat.mod_lt _ (by omega)⟩
  have inj : Function.Injective f :=
    fun i j eq => Fin.ext (walk_unique co x i.isLt j.isLt (congrArg Fin.val eq))
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj ⟨b,bt⟩
  exact ⟨i.val,i.isLt,congrArg Fin.val hi⟩

-- The first point past one cut lies on the path ending at the other.
theorem arc (co : Nat.Coprime t p) (at' : a<t) (bt : b<t) (ne : a≠b)
    (f : ℕ → α) (agree : ∀ i, i<t → i≠a → i≠b → f i=f ((i+p)%t)) :
    f ((a+p)%t)=f b := by
  obtain ⟨n,hn,endp⟩ := reach co a bt
  have pn : 0<n := by
    by_contra! e
    rw [show n=0 by omega,zero_mul,add_zero,Nat.mod_eq_of_lt at'] at endp
    exact ne endp
  have walk (m : ℕ) (pm : 0<m) (mn : m≤n) :
      f ((a+p)%t)=f ((a+m*p)%t) := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases zero : m=0
      · rw [zero];simp
      have na : (a+m*p)%t≠a := by
        intro e
        have q := walk_unique co a (n:=m) (m:=0) (by omega) (by omega)
          (by simpa [Nat.mod_eq_of_lt at'] using e)
        omega
      have nb : (a+m*p)%t≠b := by
        intro e
        have q := walk_unique co a (by omega : m<t) hn (e.trans endp.symm)
        omega
      have q := agree _ (Nat.mod_lt _ (by omega)) na nb
      rw [Nat.mod_add_mod] at q
      rw [Nat.succ_mul,←Nat.add_assoc]
      exact (ih (by omega) (by omega)).trans q
  exact (walk n pn le_rfl).trans (congrArg f endp)

theorem spread (co : Nat.Coprime t p) (bt : b<t) (F : ℕ → Prop)
    (stop : F b) (back : ∀ i, i<t → F ((i+p)%t) → F i) (j : ℕ) (jt : j<t) : F j := by
  obtain ⟨n,_,hit⟩ := reach co j bt
  have main (l : ℕ) (lt : l<t) (n : ℕ) (eq : (l+n*p)%t=b) : F l := by
    induction n generalizing l with
    | zero =>
      rw [zero_mul,add_zero,Nat.mod_eq_of_lt lt] at eq
      rwa [eq]
    | succ n ih =>
      apply back l lt
      apply ih _ (Nat.mod_lt _ (by omega))
      rw [Nat.mod_add_mod,show l+p+n*p=l+n.succ*p by rw [Nat.succ_mul]; omega,eq]
  exact main j jt n hit

#print axioms arc
#print axioms spread
end Exchange.Traces
