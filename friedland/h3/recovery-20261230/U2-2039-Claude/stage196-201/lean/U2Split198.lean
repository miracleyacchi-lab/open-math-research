import U2Split197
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

omit [Fintype ι] in
theorem extend198 (e:Fin P↪ι) (V:Submodule ℂ (ι→ℂ)) (W:Fin h→Fin P→ℂ)
    (tag:ι→Fin 3) (u:ι)
    (hit:∀j,∃v∈V,∀t,tag t=tag u→v t=put102 e (W j) t)
    (w:Fin P→ℂ) (hw:w∈span ℂ (Set.range W)):
    ∃v∈V,∀t,(level181 ∘ tag) t=(level181 ∘ tag) u→v t=wext (le_refl P) e w t:=by
  suffices ht:∃v∈V,∀t,tag t=tag u→v t=put102 e w t by
    obtain ⟨v,hv,g⟩:=ht
    exact ⟨v,hv,fun t he=>g t (inject181 he)⟩
  induction hw using Submodule.span_induction with
  | mem w h=>obtain ⟨j,rfl⟩:=h;exact hit j
  | zero=>exact ⟨0,zero_mem _,fun t _=>by simp⟩
  | add x y _ _ ex ey=>
    obtain ⟨v,hv,f⟩:=ex
    obtain ⟨v',hv',f'⟩:=ey
    exact ⟨v+v',add_mem hv hv',fun t ht=>by rw [Pi.add_apply,map_add,Pi.add_apply,f t ht,f' t ht]⟩
  | smul a x _ ex=>
    obtain ⟨v,hv,f⟩:=ex
    exact ⟨a • v,Submodule.smul_mem _ a hv,fun t ht=>by rw [Pi.smul_apply,map_smul,Pi.smul_apply,f t ht]⟩

structure Active198 (blk:ι→Fin a) (tag:ι→Fin 3) (A B:Fin a→Fin a) (uo vsc:ι→ℂ)
    (pt p q:κ→ι) (toG:κ→Fin a) (g:Fin a) (Y:ι→Fin K→ℂ) (Z:ι→Fin l→ℂ) (C:Matrix ι ι ℂ)
    (U:Pack77 P h K l ℂ) (e:Fin P↪ι) (r:Fin h→ι):Prop where
  mono:∀i j,tag (e i)=tag (e j)
  norm:∀i,tag (e i)≠2
  send:∀i,out181 tag blk A B (e i)=g
  slopes:∀i,uo (e i)=U.s i
  speeds:∀i,vsc (e i)=U.v i
  first:∀i,Y (e i)=U.Y i
  last:∀i,Z (e i)=U.z i
  ref:∀j i,blk (e i)=blk (r j) ∧ tag (e i)=tag (r j)
  row:∀j t,(∑i,U.W j i*C (e i) t)=if r j=t then 1 else 0
  chosen:∀j i,∃k,pt k=e i ∧ toG k=g ∧
    ((p k=r j ∧ tag (q k)≠tag (e i)) ∨ (q k=r j ∧ tag (p k)≠tag (e i)))

theorem Active198.embed {U:Pack77 P h K l ℂ} {e:Fin P↪ι} {r:Fin h→ι}
    (z:Active198 blk tag A B uo vsc pt p q toG g Y Z C U e r) (nz:C.det≠0):
    U.space ≤ short191 blk tag A B uo vsc pt p q toG g Y Z C:=by
  apply le_trans _ normal196
  apply Matches99.embedded (e:=e)
  refine ⟨fun i j=>congrArg level181 (z.mono i j),z.slopes,z.speeds,z.first,z.last,z.send,?_⟩
  intro w hw i
  apply extend198 e _ U.W tag (e i) _ w hw
  intro j
  obtain ⟨k,pos,dest,side⟩:=z.chosen j i
  exact draw197 blk tag C pt p q toG g _ k e (U.W j) (r j) nz pos (z.norm i) dest (z.ref j) side (z.row j)

#print axioms Active198.embed
end
end RectangularH3.U2Jan
