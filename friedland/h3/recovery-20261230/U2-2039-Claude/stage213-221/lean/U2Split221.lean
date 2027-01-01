import U2Split220
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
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

structure Local221 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (pt p q:κ→ι) (toG:κ→Fin a) (F:ι→Slot218 Λ) (g:Fin a)
    (e:Fin P↪ι) (f:Fin Q↪ι) (d:Fin h↪Fin P) (d':Fin h'↪Fin Q)
    (m:ℕ) (w:Extra91 s z→ι) (extra:Extra91 s z→Λ)
    (ord:J↪ι) (free:I→ι) (slots:J→Finset I):Prop where
  one:Side209 blk nxt A B tag pt p q toG g e d
  two:Side209 blk nxt A B tag pt p q toG g f d'
  diff:∀i j,e i≠f j
  marks:Star220 blk nxt A B tag pt p q toG F g m w extra
  offL:∀i j,ord j≠e i
  offR:∀i j,ord j≠f i
  plain:Separate202 ord tag
  ext:∀j,blk (ord j)≠g ∧ nxt (blk (ord j))≠g
  reach:∀j i,i∈slots j→blk (ord j)=blk (free i) ∧ tag (ord j)=tag (free i)

variable {F:ι→Slot218 Λ} {extra:Extra91 s z→Λ}

theorem Local221.ready [Fintype I] [DecidableEq I] [Fintype J]
    (v:Local221 blk nxt A B tag pt p q toG F g e f d d' m w extra ord free slots)
    (r:Index212 n P Q s z I↪Λ) (lin:Locate219 idt F e f extra free r)
    (size:b=n+K) (fit:c=Nat.card (zset193 blk nxt g)+(m+2))
    (basis:∀i,At218 blk F g (idt i))
    (hp:h+1≤P) (hq:h'+1≤Q) (cond:Cond95 P h Q h' K m s z slots):
    Ready204 b c blk nxt A B tag pt p q toG (Slot218.vec ∘ F) g:=by
  obtain ⟨G,act,add⟩:=v.marks.realize
  have a:Wires211 blk nxt A B tag pt p q toG (Slot218.vec ∘ F) g e f d d' m w G ord free slots:=
    ⟨v.one,v.two,v.diff,act,v.offL,v.offR,v.plain,v.ext,v.reach⟩
  exact a.finish r (locate219 r extra lin add) size fit (fun i=>(basis i).reach) hp hq cond

def Can221 (b c:ℕ) (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (pt p q:κ→ι) (toG:κ→Fin a) (F:ι→Slot218 Λ) (g:Fin a):Prop:=
  ∃(n K m P Q h h' s z N L:ℕ) (idt:Fin n↪Λ) (e:Fin P↪ι) (f:Fin Q↪ι)
    (d:Fin h↪Fin P) (d':Fin h'↪Fin Q) (w:Extra91 s z→ι) (extra:Extra91 s z→Λ)
    (ord:Fin N↪ι) (free:Fin L→ι) (slots:Fin N→Finset (Fin L))
    (r:Index212 n P Q s z (Fin L)↪Λ),
    Local221 blk nxt A B tag pt p q toG F g e f d d' m w extra ord free slots ∧
    Locate219 idt F e f extra free r ∧ b=n+K ∧ c=Nat.card (zset193 blk nxt g)+(m+2) ∧
    (∀i,At218 blk F g (idt i)) ∧ h+1≤P ∧ h'+1≤Q ∧ Cond95 P h Q h' K m s z slots

theorem split221 [Fintype κ] {r:ℕ} (cnt:Fintype.card ι=r)
    (ok:Table218 blk nxt A B tag pt p q toG F b)
    (each:∀g,Can221 b c blk nxt A B tag pt p q toG F g):
    GridSpan a b c r:=by
  obtain ⟨d,hf⟩:=ok.data
  refine finish204 cnt d hf fun g=>?_
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,r,u,lin,sz,fit,vs,hp,hq,cond⟩:=each g
  exact u.ready r lin sz fit vs hp hq cond

#print axioms split221
end
end RectangularH3.U2Jan
