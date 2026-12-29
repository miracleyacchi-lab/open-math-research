import Cost929
namespace RectangularH3.Join914.Odd
open Backwards107 Backwards107.U1AllOwner Backwards107.U1AllOwner.Pair61 V24Central.Paired70 Outside Outside.Batch Outside.Batch.Atlas Shared155
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9200000
set_option maxRecDepth 96000
variable {a b c r s v p w n : ℕ}
open Block
variable (D:Atlas s v w c r) (m:Fin v) (h:Bool) (S U V K:Fin r)
def aux (i:Fin (reserved h)):Fin r:=
  if i.val=0 then S else if i.val=1 then U else if i.val=2 then V else K
abbrev Markers:=fun (s v w c r:ℕ) (D:Atlas s v w c r) (m:Fin v)=>
   Option (Slot s) ⊕ Point D.z (.inl m)
def used : Markers s v w c r D m → Fin r:= Sum.elim (D.duo m) (D.guest (.inl m))
def Far (l:Fin r):Prop:= (∀ i,D.duo m i≠l) ∧ ∀ t,D.guest (.inl m) t≠l
structure Private (i:Fin s) : Prop where
  k:h=true → K=D.seat (.inl m) (0:Fin 2) i
  spare:h=false → Far D m K
  su:S≠U
  sv:S≠V
  sk:S≠K
  uv:U≠V
  uk:U≠K
  vk:V≠K
  fs:Far D m S
  fu:Far D m U
  fv:Far D m V
variable {D m h S U V K} {i:Fin s}
theorem usedInj (D:Atlas s v w c r) (m:Fin v):Function.Injective (used D m):=by
  have dis (l t) (e:D.duo m l=D.guest (.inl m) t):False:=
    Atlas.different t ((congrArg D.project.home e.symm).trans (D.sameHome m l))
  rintro (l|t) (j|k) e
  · exact congrArg Sum.inl (D.noRepeat m e)
  · exact (dis l k e).elim
  · exact (dis j t e.symm).elim
  exact congrArg Sum.inr (Atlas.guests e)
theorem Private.safe (pr:Private D m h S U V K i) (t:Fin (reserved h)):
    Far D m (aux h S U V K t):=by
  unfold aux
  split_ifs
  · exact pr.fs
  · exact pr.fu
  · exact pr.fv
  apply pr.spare
  have:=t.isLt
  cases h
  · rfl
  change t.val<3 at this
  omega

theorem Private.inj (pr:Private D m h S U V K i):
    Function.Injective (Sum.elim (used D m) (aux h S U V K)):=by
  have dis (l t) (e:used D m l=aux h S U V K t):False:=by
    rcases l with x|y
    · exact (pr.safe t).1 x e
    exact (pr.safe t).2 y e
  rintro (l|t) (j|k) e
  · exact congrArg Sum.inl (usedInj D m e)
  · exact (dis l k e).elim
  · exact (dis j t e.symm).elim
  apply congrArg Sum.inr
  apply Fin.ext
  have a:=pr.su
  have b:=pr.sv
  have c:=pr.sk
  have d:=pr.uv
  have f:=pr.uk
  have g:=pr.vk
  have hx:reserved h≤4:=by cases h <;> decide
  change aux h S U V K t=aux h S U V K k at e
  unfold aux at e
  split_ifs at e <;> omega

theorem fillAux {I:Type} [Fintype I] (lab:I→Fin r) (inj:Function.Injective lab)
    (eq:n+Fintype.card I=r) (pres:I→Vec a b) (free:Fin n→Vec a b):
    ∃ z:xyLabel a b r→ℂ,(∀ i,readAt z (lab i)=pres i) ∧
      (∀ j,∃ t, t∉Set.range lab ∧ readAt z t=free j):=by
  let R:=Set.range lab
  have m:Fintype.card (↥R)=Fintype.card I:= (Fintype.card_congr (Equiv.ofInjective _ inj)).symm
  have l:Fintype.card (Fin n)=Fintype.card (↥Rᶜ):=by
    rw [Fintype.card_fin,Fintype.card_compl_set,m,Fintype.card_fin]
    omega
  let side:=Fintype.equivOfCardEq l
  let all:=(Equiv.sumCongr (Equiv.ofInjective _ inj) side).trans (Equiv.sumCompl (·∈R))
  let f:=(Sum.elim pres free) ∘ all.symm
  let z:xyLabel a b r→ℂ:=fun (i,j)=>Sum.elim (f i).1 (f i).2 j
  have val (i):readAt z (all i)=Sum.elim pres free i:=by
    change f (all i)=_
    simp [f]
  exact ⟨z,fun i=>val (.inl i),fun j=>⟨_,(side j).property,val (.inr j)⟩⟩

theorem keep (z:xyLabel a b r→ℂ) (l:Fin r) (ne:l≠S):
    readAt (rewire z S U V K) l=readAt z l:=by
  ext x <;>simp [readAt,colX,colY,rewire,ne]
theorem replaceAt (z:xyLabel a b r→ℂ) :
    readAt (rewire z S U V K) S=((readAt z U).1+(readAt z K).1,(readAt z V).2):=by
  ext x <;>simp [readAt,colX,colY,rewire]
#print axioms fillAux
end
end RectangularH3.Join914.Odd
