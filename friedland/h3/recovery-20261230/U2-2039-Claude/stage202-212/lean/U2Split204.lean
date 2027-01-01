import U2Split203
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
variable {Λ:Type} [DecidableEq Λ] [Fintype Λ] {D:ι→Λ→ℂ} {b c:ℕ}

def Dist204 (blk:ι→Fin a) (tag:ι→Fin 3) (uo:ι→ℂ):Prop:=
  ∀j u,j≠u→blk j=blk u→tag j=tag u→uo j≠uo u

def Same204 (blk:ι→Fin a) (tag:ι→Fin 3) (A B:Fin a→Fin a)
    (g:Fin a) (s t:ι→ℂ):Prop:=
  ∀i,out181 tag blk A B i=g→t i=s i

omit [Fintype ι] in
theorem Active198.parameters {U:Pack77 P h K l ℂ} {e:Fin P↪ι} {r:Fin h→ι} {s v:ι→ℂ}
    (h:Active198 blk tag A B uo vsc pt p q toG g Y Z C U e r)
    (hs:Same204 blk tag A B g uo s) (hv:Same204 blk tag A B g vsc v):
    Active198 blk tag A B s v pt p q toG g Y Z C U e r:=
  ⟨h.mono,h.norm,h.send,fun i=>(hs _ (h.send i)).trans (h.slopes i),
    fun i=>(hv _ (h.send i)).trans (h.speeds i),h.first,h.last,h.ref,h.row,h.chosen⟩

theorem Layout203.parameters {V₀:ι→Fin K→ℂ}
    {U:Pack77 P h K (m+2) ℂ} {V:Pack77 Q h' K (m+2) ℂ}
    {extra:Extra91 s z→Fin K→ℂ} {ord:J↪ι} {y:I→Fin K→ℂ} {slots:J→Finset I} {s v:ι→ℂ}
    (fit:Layout203 blk nxt A B tag uo vsc pt p q toG g V₀ Z' C U V extra ord y slots)
    (hs:Same204 blk tag A B g uo s) (hv:Same204 blk tag A B g vsc v):
    Layout203 blk nxt A B tag s v pt p q toG g V₀ Z' C U V extra ord y slots:=by
  obtain ⟨e,r,h,o⟩:=fit.first
  obtain ⟨e',r',h',o'⟩:=fit.second
  exact ⟨⟨e,r,h.parameters hs hv,o⟩,⟨e',r',h'.parameters hs hv,o'⟩,
    fit.stars,fit.zero,fit.sep,fit.free,fit.allowed,fit.sparse,fit.nz⟩

def Ready204 (b c:ℕ) (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (pt p q:κ→ι) (toG:κ→Fin a) (D:ι→Λ→ℂ) (g:Fin a):Prop:=
  ∃(s v:ι→ℂ),Dist204 blk tag s ∧
    ∀u w,Same204 blk tag A B g s u→Same204 blk tag A B g v w→
      Cell195 b c blk nxt A B tag u w pt p q toG D g

theorem finish204 [Fintype κ] {r:ℕ}
    (cnt:Fintype.card ι=r)
    (d:Diagram185 blk nxt A B tag pt p q toG D)
    (hF:∀u,Covers190 blk nxt D u b)
    (cells:∀g,Ready204 b c blk nxt A B tag pt p q toG D g):
    GridSpan a b c r:=by
  choose s v dist cell using cells
  let dst:=out181 tag blk A B
  refine grid195 blk nxt A B tag (fun i=>s (dst i) i) (fun i=>v (dst i) i)
    pt p q toG D cnt d ?_ hF (fun g=>cell g _ _ ?_ ?_)
  · intro i j ne e h
    have eq:dst j=dst i:=by simp only [dst,out181,e,h]
    rw [eq]
    exact dist _ i j ne e h
  · intro i e
    exact congrArg (fun x=>s x i) (show dst i=g from e)
  intro i e
  exact congrArg (fun x=>v x i) (show dst i=g from e)

#print axioms finish204
end
end RectangularH3.U2Jan
