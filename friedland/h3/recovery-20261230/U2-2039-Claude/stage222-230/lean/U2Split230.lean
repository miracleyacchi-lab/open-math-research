import U2Split229
import U2Split228
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)

def pivot (i:Fin a) (t:Fin 3) (j:Fin (u.n i t)):u.Point:=
  if h:j.val<u.h i then u.L i ⟨j.val,h⟩ else u.atPos i t j

theorem info (i:Fin a) (t:Fin 3) (j:Fin (u.n i t)):
    u.blk (u.pivot i t j)=i ∧ u.num (u.pivot i t j)=j.val ∧
    u.tag (u.pivot i t j)=(if j.val<u.h i then 0 else t):=by
  rw [pivot]
  split
  · exact ⟨rfl,rfl,rfl⟩
  exact ⟨rfl,rfl,rfl⟩

theorem plive (i:Fin a) (t:Fin 3) {g:Fin a} (w:send i t=g) (j:Fin (u.n i t)):
    u.live g (u.pivot i t j):=by
  rw [pivot]
  split
  · rename_i h
    let x:u.Link:=⟨i,⟨j.val,h⟩,false⟩
    change u.live g (u.head x)
    refine ⟨fun y eq=>?_,fun y eq=>(u.apart x y eq).elim⟩
    rw [←u.hinj eq]
    refine ⟨rfl,?_⟩
    change recv i g
    rw [←w,send]
    split
    · exact .inr rfl
    exact .inl rfl
  rename_i h
  refine ⟨fun x e=>?_,fun _ _=>w.symm⟩
  have eq:=congrArg u.blk e
  have ep:=congrArg u.num e
  rw [bpos,(u.shape x).1] at eq
  rw [npos,(u.shape x).2.1] at ep
  exact (h (by have y:=congrArg u.h eq;omega)).elim

theorem notHead {p:u.Point} (h:u.h (u.blk p)≤u.num p):¬∃x,u.head x=p:=by
  rintro ⟨x,rfl⟩
  rw [(u.shape x).1,(u.shape x).2.1] at h
  exact (not_le.mpr x.2.1.isLt) h

theorem raw {p:u.Point} (h:¬∃x,u.head x=p) (t:¬∃x,u.tail x=p):
    u.label p=p ∧ u.frame p=.base p ∧ ∀g,u.usable g p:=by
  have v:u.label p=p:=by rw [label,dif_neg t]
  exact ⟨v,by rw [frame,dif_neg h,v],fun _=>
    ⟨fun x e=>(h ⟨x,e.symm⟩).elim,fun x e=>(t ⟨x,e.symm⟩).elim⟩⟩

theorem spare {p:u.Point} (h:3*u.D≤u.num p):
    u.label p=p ∧ u.frame p=.base p ∧ ∀g,u.usable g p:=by
  refine u.raw (u.notHead (by have:=u.last (u.blk p);omega)) ?_
  rintro ⟨x,rfl⟩
  exact (not_le.mpr (u.shape x).2.2.2.2.1) h

theorem single (i:Fin a):
    u.label (u.star i)=u.star i ∧ u.frame (u.star i)=.base (u.star i) ∧ ∀g,u.usable g (u.star i):=by
  apply u.raw
  · rintro ⟨x,e⟩
    have h:=congrArg u.tag e
    rw [(u.shape x).2.2.1] at h
    change (if x.2.2 then 1 else 0)=(2:Fin 3) at h
    split at h <;>omega
  rintro ⟨x,e⟩
  exact (u.shape x).2.2.2.2.2 (congrArg u.tag e)

theorem rowOk (p:u.Point):u.usable (u.blk p) p:=
  ⟨fun x h=>.inl (by rw [h,(u.shape x).1]),fun _ _=>.inl rfl⟩

theorem pickOk {i g:Fin a} (j:Fin (u.h i)) (h:u.pick i j=g):u.usable g (u.R i j):=by
  let x:u.Link:=⟨i,j,true⟩
  change u.usable g (u.head x)
  refine ⟨fun y eq=>.inr ?_,fun y eq=>(u.apart x y eq).elim⟩
  rw [←u.hinj eq]
  exact h.symm

#print axioms plive
#print axioms pickOk
end Plan
end
end RectangularH3.U2Jan.Split
