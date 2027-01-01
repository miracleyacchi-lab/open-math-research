import U2Split202
import U2Split195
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

structure Layout203 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3) (uo vsc:ι→ℂ)
    (pt p q:κ→ι) (toG:κ→Fin a) (g:Fin a) (D:ι→Fin K→ℂ) (Z:ι→Fin (m+2)→ℂ) (C:Matrix ι ι ℂ)
    (U:Pack77 P h K (m+2) ℂ) (V:Pack77 Q h' K (m+2) ℂ)
    (extra:Extra91 s z→Fin K→ℂ) (ord:J↪ι) (y:I→Fin K→ℂ) (slots:J→Finset I):Prop where
  first:∃e r,Active198 blk tag A B uo vsc pt p q toG g (move183 C D) Z C U e r ∧ ∀i j,ord j≠e i
  second:∃e r,Active198 blk tag A B uo vsc pt p q toG g (move183 C D) Z C V e r ∧ ∀i j,ord j≠e i
  stars:∀i,Marked202 blk tag A B pt p q toG g D Z C extra i
  zero:∀i,i∈zset193 blk nxt g→Z i=0
  sep:Separate202 ord tag
  free:∀j,ord j∉zset193 blk nxt g
  allowed:∀j i,i∈slots j→y i∈avail201 blk tag D (ord j)
  sparse:Sparse183 blk tag C
  nz:C.det≠0

theorem Layout203.full [Fintype J]
    {D:ι→Fin K→ℂ} {U:Pack77 P h K (m+2) ℂ} {V:Pack77 Q h' K (m+2) ℂ}
    {extra:Extra91 s z→Fin K→ℂ} {R:J→Fin K→ℂ} {T:J→Fin (m+2)→ℂ}
    {ord:J↪ι} {y:I→Fin K→ℂ} {slots:J→Finset I}
    (fit:Layout203 blk nxt A B tag uo vsc pt p q toG g D Z' C U V extra ord y slots)
    (ok:∀j,R j∈allowed96 y (slots j))
    (top:added91 U V extra ⊔ span ℂ (Set.range (fun j=>tensor (R j) (T j)))=⊤):
    ∃(M:Matrix ι ι ℂ) (W:ι→Fin (m+2)→ℂ),Sparse183 blk tag M ∧ M.det≠0 ∧
      (∀i,i∈zset193 blk nxt g→W i=0) ∧
      short191 blk tag A B uo vsc pt p q toG g (move183 M D) W M=⊤:=by
  have h:∀j,R j∈avail201 blk tag D (ord j):=by
    intro j
    have e:allowed96 y (slots j)≤avail201 blk tag D (ord j):=by
      apply span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact fit.allowed _ _ hi
    exact e (ok j)
  obtain ⟨M,sp,nz,hit,eq⟩:=alter201 C fit.sparse fit.nz D ord R T _ h top
  obtain ⟨W,hw,ew⟩:=patch106 (V:=fun _=>Fin (m+2)→ℂ) ord T Z'
  refine ⟨M,W,sp,nz,fun i hv=>?_,?_⟩
  · exact (ew i (fun j he=>fit.free j (he.symm ▸ hv))).trans (fit.zero i hv)
  obtain ⟨u,r,left,noL⟩:=fit.first
  obtain ⟨v,t,right,noR⟩:=fit.second
  have apart:∀i,tag i=2→∀j,ord j≠i:=fun i hi j he=>fit.sep j (he.symm ▸ hi)
  have fin:Fits199 blk tag A B uo vsc pt p q toG g D W M U V extra (fun j=>move183 M D (ord j)) T:=by
    refine ⟨⟨u,r,left.change (fun i=>eq _ (noL i)) (fun i=>ew _ (noL i))⟩,
      ⟨v,t,right.change (fun i=>eq _ (noR i)) (fun i=>ew _ (noR i))⟩,?_,fun j=>⟨ord j,rfl,hw j⟩⟩
    exact fun i=>(fit.stars i).change (fun u h=>eq _ (apart u h)) (fun u h=>ew _ (apart u h))
  exact fin.full sp nz hit

#print axioms Layout203.full
end
end RectangularH3.U2Jan
