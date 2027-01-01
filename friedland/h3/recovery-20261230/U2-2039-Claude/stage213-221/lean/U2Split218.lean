import U2Split217
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 45000
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {m P h Q h' s z:ℕ} {I J:Type} {Z':ι→Fin (m+2)→ℂ}
variable {Λ:Type} [DecidableEq Λ] [Fintype Λ] {D:ι→Λ→ℂ} {b c n:ℕ}
variable {e:Fin P↪ι} {f:Fin Q↪ι} {d:Fin h↪Fin P} {d':Fin h'↪Fin Q}
    {w:Extra91 s z→ι} {G:Extra91 s z→Λ→ℂ}
    {ord:J↪ι} {idt:Fin n↪Λ} {free:I→ι} {slots:J→Finset I}

inductive Slot218 (Λ:Type)
  | base (x:Λ)
  | left (x z:Λ)
  | right (x z:Λ)
deriving DecidableEq

def Slot218.first :Slot218 Λ→Λ
  | .base x | .left x _ | .right x _=>x

def Slot218.vec :Slot218 Λ→Λ→ℂ
  | .base x=>atom215 x
  | .left x z=>atom215 x-atom215 z
  | .right x z=>atom215 x+atom215 z

def At218 (blk:ι→Fin a) (F:ι→Slot218 Λ) (g:Fin a) (u:Λ):Prop:=
  (∃i,blk i=g ∧ F i=.base u) ∨
  (∃i j x z,blk i=g ∧ blk j=g ∧ F i=.left x z ∧ F j=.right x z ∧ (u=x ∨ u=z))

variable {F:ι→Slot218 Λ}

omit [Fintype ι] [DecidableEq ι] [Fintype Λ] in
theorem pair218 {i j:ι} {x z:Λ} (p:F i=.left x z) (q:F j=.right x z):
    Pair215 (Slot218.vec ∘ F) i j x z:=by
  exact ⟨by rw [Function.comp_apply,p];rfl,by rw [Function.comp_apply,q];rfl⟩

omit [Fintype ι] [DecidableEq ι] [Fintype Λ] in
theorem At218.reach {u:Λ} (v:At218 blk F g u):Reach215 blk (Slot218.vec ∘ F) g u:=by
  rcases v with ⟨i,hi,s⟩|⟨i,j,x,z,hi,hj,p,q,h⟩
  · exact subset_span ⟨i,hi,by rw [Function.comp_apply,s];rfl⟩
  have k:=(pair218 p q).reach hi hj
  rcases h with rfl|rfl
  · exact k.1
  exact k.2

structure Table218 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (pt p q:κ→ι) (toG:κ→Fin a) (F:ι→Slot218 Λ) (b:ℕ):Prop where
  slots:∀k,blk (p k)=blk (pt k) ∧ tag (p k)=0 ∧ blk (q k)=blk (pt k) ∧ tag (q k)=1
  dest:∀k,tag (pt k)≠2→toG k=out181 tag blk A B (pt k)
  pair:∀k,∃x z,F (p k)=.left x z ∧ F (q k)=.right x z ∧ At218 blk F (nxt (blk (pt k))) x ∧
    (tag (pt k)=2→∀g,g≠toG k→(g=A (blk (pt k)) ∨ g=B (blk (pt k)))→At218 blk F g z)
  cover:∀u,∃e:Fin b↪Λ,∀i,At218 blk F (blk u) (e i) ∨ At218 blk F (nxt (blk u)) (e i)

omit [Fintype ι] [DecidableEq ι] [Fintype Λ] in
theorem Table218.data (v:Table218 blk nxt A B tag pt p q toG F b):
    Diagram185 blk nxt A B tag pt p q toG (Slot218.vec ∘ F) ∧
    ∀u,Covers190 blk nxt (Slot218.vec ∘ F) u b:=by
  refine ⟨diagram215 v.slots v.dest ?_,fun u=>?_⟩
  · intro k
    obtain ⟨x,z,hp,hq,first,last⟩:=v.pair k
    exact ⟨x,z,pair218 hp hq,first.reach,fun h g e a=>(last h g e a).reach⟩
  obtain ⟨e,he⟩:=v.cover u
  exact cover217 u e (fun i=>(he i).imp At218.reach At218.reach)

#print axioms Table218.data
end
end RectangularH3.U2Jan
