import U2Split224
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)

def label (p:u.Point):u.Point:=
  if h:∃x,u.tail x=p then u.head h.choose else p

theorem copy (x:u.Link):u.label (u.tail x)=u.head x:=by
  have h:∃y,u.tail y=u.tail x:=⟨x,rfl⟩
  rw [label,dif_pos h,u.tinj h.choose_spec]

theorem keep (x:u.Link):u.label (u.head x)=u.head x:=by
  rw [label,dif_neg]
  exact fun ⟨y,e⟩=>u.apart x y e.symm

theorem unique (S:u.Point→Prop) (no:∀x,S (u.head x)→S (u.tail x)→False)
    {p q:u.Point} (hp:S p) (hq:S q) (he:u.label p=u.label q):p=q:=by
  unfold label at he
  split at he
  · rename_i h
    split at he
    · rename_i k
      exact h.choose_spec.symm.trans ((congrArg u.tail (u.hinj he)).trans k.choose_spec)
    exact (no _ (he.symm ▸ hq) (h.choose_spec.symm ▸ hp)).elim
  split at he
  · rename_i h
    exact (no _ (he ▸ hp) (h.choose_spec.symm ▸ hq)).elim
  exact he

def frame (p:u.Point):Slot218 u.Point:=
  if h:∃x,u.head x=p then
    let i:=h.choose.1
    let j:=h.choose.2.1
    if h.choose.2.2 then .right (u.L i j) (u.R i j) else .left (u.L i j) (u.R i j)
  else .base (u.label p)

theorem pair (i:Fin a) (j:Fin (u.h i)):
    u.frame (u.L i j)=.left (u.L i j) (u.R i j) ∧
    u.frame (u.R i j)=.right (u.L i j) (u.R i j):=by
  have aux (b:Bool):
      u.frame (u.head ⟨i,j,b⟩)=
      if b then .right (u.L i j) (u.R i j) else .left (u.L i j) (u.R i j):=by
    have h:∃x,u.head x=u.head ⟨i,j,b⟩:=⟨_,rfl⟩
    rw [frame,dif_pos h,u.hinj h.choose_spec]
  exact ⟨aux false,aux true⟩

theorem incoming (x:u.Link):u.frame (u.tail x)=.base (u.head x):=by
  rw [frame,dif_neg,u.copy]
  exact fun ⟨y,e⟩=>u.apart y x e

theorem own (p:u.Point):At218 u.blk u.frame (u.blk p) (u.label p):=by
  by_cases h:∃x,u.head x=p
  · obtain ⟨x,rfl⟩:=h
    rw [u.keep,(u.shape x).1]
    rcases x with ⟨i,j,_|_⟩ <;>
      exact .inr ⟨u.L i j,u.R i j,_,_,rfl,rfl,(u.pair i j).1,(u.pair i j).2,by first | exact .inl rfl | exact .inr rfl⟩
  exact .inl ⟨p,rfl,by rw [frame,dif_neg h]⟩
#print axioms unique
#print axioms own
end Plan
end
end RectangularH3.U2Jan.Split
