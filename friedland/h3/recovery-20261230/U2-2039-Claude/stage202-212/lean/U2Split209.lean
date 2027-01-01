import U2Split208
import U2Split198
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
variable {P h:ℕ}

structure Side209 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (pt p q:κ→ι) (toG:κ→Fin a) (g:Fin a) (e:Fin P↪ι) (d:Fin h↪Fin P):Prop where
  uniform:mono207 blk tag e
  all:entire208 blk tag e
  norm:∀i,tag (e i)≠2
  send:∀i,out181 tag blk A B (e i)=g
  clear:∀i,blk (e i)≠g ∧ nxt (blk (e i))≠g
  chosen:∀j i,∃k,pt k=e i ∧ toG k=g ∧
    ((p k=e (d j) ∧ tag (q k)≠tag (e i)) ∨ (q k=e (d j) ∧ tag (p k)≠tag (e i)))

def demand209 (R:Matrix (Fin P) (Fin P) ℂ) (U:Pack77 P h K l ℂ) (j:Fin P):Fin K→ℂ:=
  ∑i,R j i • U.Y i

theorem Side209.install {e:Fin P↪ι} {d:Fin h↪Fin P} {R:Matrix (Fin P) (Fin P) ℂ}
    {U:Pack77 P h K l ℂ} {D:ι→Fin K→ℂ}
    (v:Side209 blk nxt A B tag pt p q toG g e d)
    (nz:R.det≠0) (row:∀j,R (d j)=U.W j)
    (hc:∀i,C (e i)=putRows103 e R⁻¹ i)
    (hs:∀i,uo (e i)=U.s i) (hv:∀i,vsc (e i)=U.v i) (hz:∀i,Z (e i)=U.z i)
    (hd:∀i,D (e i)=demand209 R U i):
    Active198 blk tag A B uo vsc pt p q toG g (move183 C D) Z C U e (e ∘ d):=by
  have right:=Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr nz)
  have left:=Matrix.nonsing_inv_mul R (isUnit_iff_ne_zero.mpr nz)
  refine ⟨v.uniform.2,v.norm,v.send,hs,hv,?_,hz,?_,?_,v.chosen⟩
  · intro i
    unfold move183
    rw [hc]
    exact draw103 e R R⁻¹ left U.Y D hd i
  · exact fun j i=>⟨v.uniform.1 i (d j),v.uniform.2 i (d j)⟩
  intro j t
  simp only [←row,hc]
  exact decode103 e R R⁻¹ right (d j) t

#print axioms Side209.install
end
end RectangularH3.U2Jan
