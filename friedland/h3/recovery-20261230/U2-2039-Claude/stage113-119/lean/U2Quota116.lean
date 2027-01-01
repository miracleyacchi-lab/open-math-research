import U2Ord115
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}
variable {P Q:ℕ} {J U:Type} {g i j:Fin a}

structure Quota116 (prv nxt:Fin a→Fin a) (d f:Fin a→ℕ) (K l:ℕ) (g:Fin a) where
  i:Fin a
  j:Fin a
  P:ℕ
  Q:ℕ
  M:Fin a→ℕ
  F:Fin a→ℕ
  ig:i≠g
  jg:j≠g
  ij:i≠j
  ni:nxt i≠g
  nj:nxt j≠g
  z0:M g=0
  z1:M (prv g)=0
  z2:F g=0
  room:∀t,M t≤size115 prv d f t
  mi:P+M i≤size115 prv d f i
  mj:Q+M j≤size115 prv d f j
  roomF:∀t,F t≤f t
  fi:F i+(P-d i)≤f i
  fj:F j+(Q-d j)≤f j
  hp:d i+1≤P
  hq:d j+1≤Q
  hl:2≤l
  pay:Inequality113 P (d i) Q (d j) K l M F

def uses116 (p:Site111 prv nxt d f K l g) (t:IBPt prv d f):Prop:=
  (∃r,seat104 p.i p.e r=t) ∨ (∃r,seat104 p.j p.e' r=t)

theorem Quota116.site (u:Quota116 prv nxt d f K l g)
    (ne:∀t,prv t≠t) (pn:∀t,prv (nxt t)=t) (np:∀t,nxt (prv t)=t)
    (e:Fin u.P↪Lab prv d f u.i) (e':Fin u.Q↪Lab prv d f u.j):
    ∃p:Site111 prv nxt d f K l g,∀t,uses116 p t→
      (∃r,seat104 u.i e r=t) ∨ (∃r,seat104 u.j e' r=t):=by
  obtain ⟨L,left⟩:=choose114 prv (Nat.le_of_succ_le u.hp) u.fi
  obtain ⟨R,right⟩:=choose114 prv (Nat.le_of_succ_le u.hq) u.fj
  obtain ⟨ord,hord,hl,hr⟩:=ord115 e e' u.ij u.room u.mi u.mj
  have has (r:Fin (number113 u.M)):0<u.M (ord r).1:=by
    rw [hord]
    exact Nat.zero_lt_of_lt (enum113 u.M r).2.isLt
  have blocks:Blocks107 nxt g u.i u.j e e' ord:=by
    refine ⟨u.ig,u.jg,u.ij,u.ni,u.nj,?_,?_,hl,hr⟩
    · intro t ht
      exact (has t).ne ((congrArg u.M ht).trans u.z0).symm
    intro t ht
    have hg:(ord t).1=prv g:=(pn _).symm.trans (congrArg prv ht)
    exact (has t).ne ((congrArg u.M hg).trans u.z1).symm
  let free:=reserve114 (d:=d) f u.F u.roomF
  have layout:Layout108 g L R ord free (slots113 u.M u.F):=by
    refine ⟨ne _,ne _,fun r t=>(left r).sep (right t) u.ij,
      fun r t=>(left t).free u.roomF r,fun r t=>(right t).free u.roomF r,
      fun r t=>(left r).away u.ig ?_ t,fun r t=>(right r).away u.jg ?_ t,
      own115 u.roomF u.z2,avail115 u.roomF ord hord⟩
    · intro hi
      exact u.ni ((congrArg nxt hi).trans (np _))
    intro hj
    exact u.nj ((congrArg nxt hj).trans (np _))
  let p:Site111 prv nxt d f K l g:=
    ⟨u.i,u.j,u.P,u.Q,e,e',L,R,number113 u.M,number113 u.F,ord,free,slots113 u.M u.F,
     blocks,layout,u.hp,u.hq,u.hl,convert113 _ _ u.hl u.pay⟩
  exact ⟨p,fun _ h=>h⟩

#print axioms Quota116.site
end
end RectangularH3.U2Jan
