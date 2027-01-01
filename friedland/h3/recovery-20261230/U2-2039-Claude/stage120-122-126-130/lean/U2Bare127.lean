import U2Bare126
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
variable {u:Plan}

theorem mass127 (hg:g<a) (hp:prev a g<a)
    (hi:u.i g<a) (hj:u.j g<a) (money:u.P g+u.Q g=m)
    (big:∀t,t<a→m≤count a r t):
    (a-3)*m≤sumV (M a r u g) a:=by
  let take (i w:Nat):Nat→Nat:=fun t=>if t=i then w else 0
  have charge:=mono126 (u:=fun _=>m) (n:=a)
    (v:=fun t=>M a r u g t + (take g m t + (take (prev a g) m t +
      (take (u.i g) (u.P g) t + take (u.j g) (u.Q g) t))))
    (by
      intro t ht
      have top:=big t ht
      simp only [take,M,active]
      split <;> rename_i c
      · rcases c with c|c
        · rw [if_pos c];omega
        rw [if_pos c];omega
      split <;> rename_i ie
      · omega
      split <;> rename_i je
      · omega
      omega)
  rw [const126,split126,split126,split126,split126,
    show sumV (take g m) a=m from one126 m hg,
    show sumV (take (prev a g) m) a=m from one126 m hp,
    show sumV (take (u.i g) (u.P g)) a=u.P g from one126 _ hi,
    show sumV (take (u.j g) (u.Q g)) a=u.Q g from one126 _ hj] at charge
  rw [Nat.sub_mul]
  omega

def ar127 (a g:Nat):Nat:=(g+1)%a
def br127 (a g:Nat):Nat:=(g+(a-3))%a
def half127 (a m:Nat):Plan:=⟨ar127 a,br127 a,fun _=>m/2,fun _=>m-m/2⟩

def perm127 (a:Nat) (f:Nat→Nat) (k:Nat):Prop:=
  sumV (fun i=>if f i=k then 1 else 0) a=1
theorem num127 (ha:a=5 ∨ a=6) (hk:i<a):
    perm127 a (ar127 a) i ∧ perm127 a (br127 a) i:=by
  have small:∀a:Fin 7, a.val=5 ∨ a.val=6→∀i:Fin a.val,
      sumV (fun g=>if ar127 a.val g=i.val then 1 else 0) a.val=1 ∧
      sumV (fun g=>if br127 a.val g=i.val then 1 else 0) a.val=1:=by decide +kernel
  exact small ⟨a,by omega⟩ ha ⟨i,hk⟩

theorem apply127 {f:Nat→Nat} (h:perm127 a f i) (v:Nat):
    sumV (fun g=>if f g=i then v else 0) a=v:=by
  have y:=factor126 (n:=a) v (fun g=>if f g=i then 1 else 0)
  unfold perm127 at h
  rw [h,Nat.one_mul] at y
  have e:(fun g=>(if f g=i then 1 else 0)*v)=(fun g=>if f g=i then v else 0):=by
    funext g
    split <;>simp
  rwa [e] at y

theorem pay127 (ha:a=5 ∨ a=6) (hi:i<a) (price:m≤count a r i):
    load a r (half127 a m) i=true:=by
  obtain ⟨l,k⟩:=num127 ha hi
  unfold load
  apply decide_eq_true
  change sumV (fun t=>if ar127 a t=i then m/2 else 0) a + sumV (fun t=>if br127 a t=i then m-m/2 else 0) a≤count a r i
  rw [apply127 l,apply127 k]
  omega

#print axioms mass127
#print axioms pay127
end RectangularH3.U2Jan.Num120
