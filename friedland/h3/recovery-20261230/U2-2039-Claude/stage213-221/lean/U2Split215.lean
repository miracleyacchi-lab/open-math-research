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
variable {Λ:Type} [DecidableEq Λ] [Fintype Λ] {D:ι→Λ→ℂ} {b c n:ℕ}

def atom215 (x:Λ):Λ→ℂ:=Pi.single x 1

def Reach215 (blk:ι→Fin a) (D:ι→Λ→ℂ) (g:Fin a) (x:Λ):Prop:=
  atom215 x∈block190 blk D g

def Pair215 (D:ι→Λ→ℂ) (i j:ι) (x z:Λ):Prop:=
  D i=atom215 x - atom215 z ∧ D j=atom215 x + atom215 z

omit [Fintype Λ] [Fintype ι] [DecidableEq ι] in
theorem Pair215.eq {i j:ι} {x z:Λ} (h:Pair215 D i j x z):
    D i+D j=(2:ℂ) • atom215 x ∧ D j-D i=(2:ℂ) • atom215 z:=by
  rw [h.1,h.2,two_smul ℂ,two_smul ℂ]
  constructor <;>abel

omit [Fintype Λ] [Fintype ι] [DecidableEq ι] in
theorem Pair215.reach {i j:ι} {x z:Λ} (h:Pair215 D i j x z)
    (u:blk i=g) (v:blk j=g):Reach215 blk D g x ∧ Reach215 blk D g z:=by
  have a:D i∈block190 blk D g:=subset_span ⟨i,u,rfl⟩
  have b:D j∈block190 blk D g:=subset_span ⟨j,v,rfl⟩
  have undo (w:Λ→ℂ) (hw:(2:ℂ) • w ∈ block190 blk D g):w∈block190 blk D g:=by
    have e:=Submodule.smul_mem _ (2:ℂ)⁻¹ hw
    rwa [inv_smul_smul₀ (by norm_num:(2:ℂ)≠0)] at e
  exact ⟨undo _ (h.eq.1 ▸ add_mem a b),undo _ (h.eq.2 ▸ sub_mem b a)⟩

omit [Fintype Λ] [Fintype ι] [DecidableEq ι] in
theorem diagram215
    (pos:∀k,blk (p k)=blk (pt k) ∧ tag (p k)=0 ∧ blk (q k)=blk (pt k) ∧ tag (q k)=1)
    (dest:∀k,tag (pt k)≠2→toG k=out181 tag blk A B (pt k))
    (cols:∀k,∃x z,Pair215 D (p k) (q k) x z ∧ Reach215 blk D (nxt (blk (pt k))) x ∧
      (tag (pt k)=2→∀g,g≠toG k→(g=A (blk (pt k)) ∨ g=B (blk (pt k)))→Reach215 blk D g z)):
    Diagram185 blk nxt A B tag pt p q toG D:=by
  refine ⟨pos,dest,fun k=>?_,fun k mk g ne hit=>?_⟩
  · obtain ⟨_,_,e,h,_⟩:=cols k
    rw [e.eq.1]
    exact Submodule.smul_mem _ _ h
  obtain ⟨_,_,e,_,h⟩:=cols k
  rw [e.eq.2]
  exact Submodule.smul_mem _ _ (h mk g ne hit)

#print axioms diagram215
end
end RectangularH3.U2Jan
