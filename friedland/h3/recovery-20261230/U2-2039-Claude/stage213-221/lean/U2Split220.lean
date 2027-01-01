import U2Split219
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
variable {F:ι→Slot218 Λ}

def Token220 (blk:ι→Fin a) (A B:Fin a→Fin a) (pt p q:κ→ι) (toG:κ→Fin a)
    (tag:ι→Fin 3) (F:ι→Slot218 Λ) (g:Fin a) (u:ι) (y:Λ):Prop:=
  F u=.base y ∨
  ∃k x,toG k=g ∧ pt k=u ∧ (g=A (blk u) ∨ g=B (blk u)) ∧
    tag (p k)=0 ∧ tag (q k)=1 ∧ F (p k)=.left x y ∧ F (q k)=.right x y

structure Star220 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (pt p q:κ→ι) (toG:κ→Fin a) (F:ι→Slot218 Λ) (g:Fin a)
    (m:ℕ) (w:Extra91 s z→ι) (extra:Extra91 s z→Λ):Prop where
  star:∀i,tag (w i)=2
  safe:∀i,blk (w i)≠g ∧ nxt (blk (w i))≠g
  agree:∀i j,w i=w j→dir91 m i=dir91 m j
  token:∀i,Token220 blk A B pt p q toG tag F g (w i) (extra i)

omit [Fintype ι] [DecidableEq ι] [Fintype Λ] in
theorem Star220.realize {extra:Extra91 s z→Λ}
    (v:Star220 blk nxt A B tag pt p q toG F g m w extra):
    ∃G:Extra91 s z→Λ→ℂ,Star210 blk nxt A B tag pt p q toG (Slot218.vec ∘ F) g m w G ∧
      ∀i,Label216 (G i) (extra i):=by
  let D:=Slot218.vec ∘ F
  have one (i:Extra91 s z):∃u:Λ→ℂ,Label216 u (extra i) ∧
      (u=D (w i) ∨ ∃k,toG k=g ∧ pt k=w i ∧ (g=A (blk (w i)) ∨ g=B (blk (w i))) ∧
        tag (p k)=0 ∧ tag (q k)=1 ∧ u=D (q k)-D (p k)):=by
    rcases v.token i with plain | ⟨k,x,kt,kp,act,hp,hq,sp,sq⟩
    · exact ⟨_,label219 _,.inl (by unfold D;rw [Function.comp_apply,plain];rfl)⟩
    exact ⟨D (q k)-D (p k),⟨2,by norm_num,(pair218 sp sq).eq.2⟩,.inr ⟨k,kt,kp,act,hp,hq,rfl⟩⟩
  choose G h a using one
  exact ⟨G,⟨v.star,v.safe,v.agree,a⟩,h⟩

#print axioms Star220.realize
end
end RectangularH3.U2Jan
