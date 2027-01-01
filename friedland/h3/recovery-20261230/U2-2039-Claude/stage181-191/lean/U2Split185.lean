import U2Split182
import U2Split184
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 45000
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial

structure Diagram185 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (pt p q:κ→ι) (toG:κ→Fin a) (D:ι→E):Prop where
  slots:∀k,blk (p k)=blk (pt k) ∧ tag (p k)=0 ∧ blk (q k)=blk (pt k) ∧ tag (q k)=1
  dest:∀k,tag (pt k)≠2→toG k=out181 tag blk A B (pt k)
  join:∀k,D (p k)+D (q k) ∈ span ℂ (D '' {t|blk t=nxt (blk (pt k))})
  diff:∀k,tag (pt k)=2→∀g,g≠toG k→(g=A (blk (pt k)) ∨ g=B (blk (pt k)))→
      D (q k)-D (p k) ∈ span ℂ (D '' {t|blk t=g})

omit [Fintype ι] [DecidableEq ι] in
theorem map185 (φ:E→ₗ[ℂ](Fin b→ℂ)) (D:ι→E) (s:Set ι) (v:E) (h:v∈span ℂ (D '' s)):
    φ v ∈ span ℂ ((φ ∘ D) '' s):=by
  rw [Set.image_comp,←Submodule.map_span]
  exact ⟨v,h,rfl⟩

variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3}
    {pt p q:κ→ι} {toG:κ→Fin a} {D:ι→E}

omit [Fintype ι] [DecidableEq ι] in
theorem Diagram185.transform (d:Diagram185 blk nxt A B tag pt p q toG D) (φ:E→ₗ[ℂ](Fin b→ℂ)):
    Diagram185 blk nxt A B tag pt p q toG (φ ∘ D):=by
  refine ⟨d.slots,d.dest,fun k=>?_,fun k z g ne e=>?_⟩
  · simpa only [map_add,Function.comp_apply] using map185 φ D _ _ (d.join k)
  simpa only [map_sub,Function.comp_apply] using map185 φ D _ _ (d.diff k z g ne e)

theorem Diagram185.realize {D:ι→Fin b→ℂ} (d:Diagram185 blk nxt A B tag pt p q toG D)
    (C:Matrix ι ι ℂ) (h:Sparse183 blk tag C):
    Setup182 blk nxt A B tag (move183 C D) pt toG (fun k=>pair184 blk tag C (p k) (q k)):=by
  have rows:=fun k=>line184 blk tag C h D (p k) (q k) (d.slots k).2.1 (d.slots k).2.2.2
  refine ⟨fun k j e=>?_,d.dest,fun k=>?_,fun k z g ne e=>?_⟩
  · obtain ⟨bp,tp,bq,tq⟩:=d.slots k
    simp only [pair184,mask183,bp,tp,bq,tq] at e
    by_contra bad
    have n0:¬(blk j=blk (pt k) ∧ tag j=0):=fun v=>bad ⟨v.1,by simp [v.2]⟩
    have n1:¬(blk j=blk (pt k) ∧ tag j=1):=fun v=>bad ⟨v.1,by simp [v.2]⟩
    simp [n0,n1] at e
  · rw [(rows k).1,(rows k).2,←smul_add]
    exact inherit184 blk tag C h D _ _ (d.join k)
  rw [(rows k).1,(rows k).2,←smul_sub]
  exact inherit184 blk tag C h D _ _ (d.diff k z g ne e)

#print axioms Diagram185.realize
end
end RectangularH3.U2Jan
