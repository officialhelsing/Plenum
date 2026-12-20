import RingPath
namespace Exchange.Traces
variable {α : Type} {t p k r L : ℕ} {X Y : ℕ → α}
set_option maxHeartbeats 1300000

theorem mirror (co : Nat.Coprime t p) (pt : p<t) (pp : 4≤p)
    (lr : L=r+p) (width : k+3=L+t) (rp : p<r)
    (xt : Hit (k+1) X X t) (yt : Hit (k+1) Y Y t)
    (u : Hit (k+1) Y X r) (v : Hit (k+1) Y X L) :
    ∀ j, j≤k → X j=Y (k-j) := by
  have red (j : ℕ) (jt : j<t) : X ((j+p)%t)=X (j+p) := by
    by_cases sm : j+p<t
    · rw [Nat.mod_eq_of_lt sm]
    rw [Nat.mod_eq_sub_mod (by omega : t≤j+p),Nat.mod_eq_of_lt (by omega)]
    have e := xt (j+p-t) (by omega)
    rw [show t+(j+p-t)=j+p by omega] at e
    exact e.symm
  have first (j : ℕ) (fit : j+2<t) : X j=X ((j+p)%t) := by
    rw [red j (by omega),←u (j+p) (by omega),show r+(j+p)=L+j by omega,v j (by omega)]
  have last₁ := arc co (by omega : t-2<t) (by omega : t-1<t) (by omega) X
    (fun j jt a b => first j (by omega))
  have last₂ := arc co (by omega : t-1<t) (by omega : t-2<t) (by omega) X
    (fun j jt a b => first j (by omega))
  rw [red _ (by omega),show t-2+p=t+(p-2) by omega,xt _ (by omega)] at last₁
  rw [red _ (by omega),show t-1+p=t+(p-1) by omega,xt _ (by omega)] at last₂
  let F := fun j => X j=Y (k-j)
  have e₁ : F (t-1) := by
    unfold F
    rw [show k-(t-1)=r+(p-2) by omega,u _ (by omega),last₁]
  have e₂ : F (t-2) := by
    unfold F
    rw [show k-(t-2)=r+(p-1) by omega,u _ (by omega),last₂]
  have step (j : ℕ) (jt : j<t) (e : F ((j+p)%t)) : F j := by
    by_cases eq : j=t-1
    · rwa [eq]
    by_cases eq' : j=t-2
    · rwa [eq']
    have sm : j+2<t := by omega
    have y : Y (k-(j+p)%t)=Y (k-(j+p)) := by
      by_cases lt : j+p<t
      · rw [Nat.mod_eq_of_lt lt]
      rw [Nat.mod_eq_sub_mod (by omega : t≤j+p),Nat.mod_eq_of_lt (by omega),
        show k-(j+p-t)=t+(k-(j+p)) by omega,yt _ (by omega)]
    unfold F at e ⊢
    rw [first j sm,e,y,show k-(j+p)=r+(t-3-j) by omega,
      show k-j=L+(t-3-j) by omega,u _ (by omega),v _ (by omega)]
  intro j jk
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases small : j<t
    · exact spread co (by omega : t-1<t) F e₁ step j small
    have e := ih (j-t) (by omega) (by omega)
    rw [show k-(j-t)=t+(k-j) by omega,yt _ (by omega)] at e
    have a := xt (j-t) (by omega)
    rw [show t+(j-t)=j by omega] at a
    exact a.trans e
#print axioms mirror
end Exchange.Traces
