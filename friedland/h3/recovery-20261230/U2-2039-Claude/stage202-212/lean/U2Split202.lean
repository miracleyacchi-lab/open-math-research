import U2Split201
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

theorem Active198.change {U:Pack77 P h K l ℂ} {e:Fin P↪ι} {r:Fin h→ι}
    {D:ι→Fin K→ℂ} {C':Matrix ι ι ℂ} {Z₁:ι→Fin l→ℂ}
    (h:Active198 blk tag A B uo vsc pt p q toG g (move183 C D) Z C U e r)
    (eq:∀i,C' (e i)=C (e i)) (eq':∀i,Z₁ (e i)=Z (e i)):
    Active198 blk tag A B uo vsc pt p q toG g (move183 C' D) Z₁ C' U e r:=by
  refine ⟨h.mono,h.norm,h.send,h.slopes,h.speeds,fun i=>?_,fun i=>(eq' i).trans (h.last i),
    h.ref,fun j t=>?_,h.chosen⟩
  · rw [←h.first i]
    simp only [move183,eq]
  simp only [eq]
  exact h.row j t

def Separate202 (ord:J→ι) (tag:ι→Fin 3):Prop:=∀j,tag (ord j)≠2

def Marked202 (blk:ι→Fin a) (tag:ι→Fin 3) (A B:Fin a→Fin a)
    (pt p q:κ→ι) (toG:κ→Fin a) (g:Fin a) (D:ι→Fin K→ℂ) (Z:ι→Fin (m+2)→ℂ) (C:Matrix ι ι ℂ)
    (extra:Extra91 s z→Fin K→ℂ) (i:Extra91 s z):Prop:=
  (∃u,tag u=2 ∧ move183 C D u=extra i ∧ Z u=Pi.single (dir91 m i) 1) ∨
  (∃k,toG k=g ∧ tag (pt k)=2 ∧ (g=A (blk (pt k)) ∨ g=B (blk (pt k))) ∧
    tag (p k)=0 ∧ tag (q k)=1 ∧ D (q k)-D (p k)=extra i ∧ Z (pt k)=Pi.single (dir91 m i) 1)

omit [DecidableEq ι] in
theorem Marked202.change {D:ι→Fin K→ℂ} {C':Matrix ι ι ℂ} {Z₁:ι→Fin (m+2)→ℂ}
    {extra:Extra91 s z→Fin K→ℂ} {i:Extra91 s z}
    (h:Marked202 blk tag A B pt p q toG g D Z' C extra i)
    (eq:∀t,tag t=2→C' t=C t) (eq':∀t,tag t=2→Z₁ t=Z' t):
    Arg199 blk tag A B pt p q toG g D Z₁ C' extra i:=by
  rcases h with ⟨t,mk,dr,v⟩|⟨k,d,mk,w,hp,hq,e,v⟩
  · refine .inl ⟨t,?_,(eq' t mk).trans v⟩
    rw [←dr]
    simp only [move183,eq t mk]
  exact .inr ⟨k,d,mk,w,hp,hq,e,(eq' _ mk).trans v⟩

#print axioms Marked202.change
end
end RectangularH3.U2Jan
