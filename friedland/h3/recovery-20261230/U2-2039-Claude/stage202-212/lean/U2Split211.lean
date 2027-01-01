import U2Split210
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

structure Wires211 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (pt p q:κ→ι) (toG:κ→Fin a) (D:ι→Λ→ℂ) (g:Fin a)
    (e:Fin P↪ι) (f:Fin Q↪ι) (d:Fin h↪Fin P) (d':Fin h'↪Fin Q)
    (m:ℕ) (w:Extra91 s z→ι) (G:Extra91 s z→Λ→ℂ)
    (ord:J↪ι) (free:I→ι) (slots:J→Finset I):Prop where
  one:Side209 blk nxt A B tag pt p q toG g e d
  two:Side209 blk nxt A B tag pt p q toG g f d'
  diff:∀i j,e i≠f j
  marks:Star210 blk nxt A B tag pt p q toG D g m w G
  offL:∀i j,ord j≠e i
  offR:∀i j,ord j≠f i
  plain:Separate202 ord tag
  ext:∀j,blk (ord j)≠g ∧ nxt (blk (ord j))≠g
  reach:∀j i,i∈slots j→blk (ord j)=blk (free i) ∧ tag (ord j)=tag (free i)

omit [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ] in
theorem Wires211.third
    (c:Wires211 blk nxt A B tag pt p q toG D g e f d d' m w G ord free slots)
    (left:Fin P→Fin (m+2)→ℂ) (right:Fin Q→Fin (m+2)→ℂ):
    ∃Z:ι→Fin (m+2)→ℂ,(∀i,Z (e i)=left i) ∧ (∀i,Z (f i)=right i) ∧
      (∀i,Z (w i)=Pi.single (dir91 m i) 1) ∧ (∀t,blk t=g ∨ nxt (blk t)=g→Z t=0):=by
  obtain ⟨base,b,h⟩:=c.marks.base
  obtain ⟨Z,a1,a2,keep⟩:=fill206 e f c.diff left right base
  refine ⟨Z,a1,a2,fun i=>?_,fun t v=>?_⟩
  · have l:∀j,e j≠w i:=fun j he=>c.one.norm j (by rw [he,c.marks.star])
    have r:∀j,f j≠w i:=fun j he=>c.two.norm j (by rw [he,c.marks.star])
    rw [keep _ l r,b]
  have l:∀j,e j≠t:=by
    rintro j rfl
    exact v.elim (c.one.clear j).1 (c.one.clear j).2
  have r:∀j,f j≠t:=by
    rintro j rfl
    exact v.elim (c.two.clear j).1 (c.two.clear j).2
  rw [keep _ l r,h t v]

#print axioms Wires211.third
end
end RectangularH3.U2Jan
