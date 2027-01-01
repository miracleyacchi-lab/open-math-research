import U2Split205
import U2Split211
import U2Split212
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

theorem Wires211.make [Fintype I] [DecidableEq I]
    (c:Wires211 blk nxt A B tag pt p q toG D g e f d d' m w G ord free slots)
    (lin:Free212 (view212 D idt e f G free)):
    Can205 blk nxt A B tag pt p q toG D g P h Q h' K m s z idt slots:=by
  intro U V extra y hu hv
  obtain ⟨R,nr,rr⟩:=complete102 d U.W hu.2
  obtain ⟨S,ns,rs⟩:=complete102 d' V.W hv.2
  obtain ⟨C,sp,nz,ce,cf,bak⟩:=combine207 blk tag e f c.diff c.one.uniform c.two.uniform R S nr ns
  obtain ⟨Y,zero,ye,yf,ys,freeY⟩:=fit212 lin (demand209 R U) (demand209 S V) extra y
  obtain ⟨Z,ze,zf,zs,z0⟩:=c.third U.z V.z
  obtain ⟨u,ue,uf,dist⟩:=slopes208 blk tag e f c.diff c.one.all c.two.all U.s V.s hu.1 hv.1
  obtain ⟨v,ve,vf,_⟩:=fill206 e f c.diff U.v V.v (fun _=>0)
  have stars:∀t,tag t=2→C t=Pi.single t 1:=by
    intro t ht
    exact bak t (fun i eq=>c.one.norm i (by rw [eq,ht])) (fun i eq=>c.two.norm i (by rw [eq,ht]))
  refine ⟨Y,Z,C,ord,u,v,zero,dist,
    ⟨⟨e,e ∘ d,?_,c.offL⟩,⟨f,f ∘ d',?_,c.offR⟩,c.marks.realize Y extra stars zs ys,
       z0,c.plain,?_,?_,sp,nz⟩⟩
  · exact c.one.install nr rr ce ue ve ze ye
  · exact c.two.install ns rs cf uf vf zf yf
  · intro j t
    exact t.elim (c.ext j).1 (c.ext j).2
  intro j i hi
  exact subset_span ⟨free i,c.reach j i hi,freeY i⟩

theorem Wires211.ready [Fintype I] [DecidableEq I] [Fintype J]
    (c₀:Wires211 blk nxt A B tag pt p q toG D g e f d d' m w G ord free slots)
    (lin:Free212 (view212 D idt e f G free))
    (size:b=n+K) (fit:c=Nat.card (zset193 blk nxt g)+(m+2))
    (basis:∀i,Pi.single (idt i) (1:ℂ)∈block190 blk D g)
    (hp:h+1≤P) (hq:h'+1≤Q) (cond:Cond95 P h Q h' K m s z slots):
    Ready204 b c blk nxt A B tag pt p q toG D g:=
  ready205 idt slots size fit basis hp hq cond (c₀.make lin)

#print axioms Wires211.ready
end
end RectangularH3.U2Jan
