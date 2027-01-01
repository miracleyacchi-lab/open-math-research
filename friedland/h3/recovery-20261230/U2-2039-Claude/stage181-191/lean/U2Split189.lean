import U2Split187
import U2Split188
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 45000
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial
variable [Fintype κ]

theorem Diagram185.complete {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3}
    {pt p q:κ→ι} {toG:κ→Fin a} {D:ι→E}
    (d:Diagram185 blk nxt A B tag pt p q toG D) (uo vsc:ι→ℂ)
    (dist:∀j u,j≠u→blk j=blk u→tag j=tag u→uo j≠uo u)
    (hF:∀u,∃φ:E→ₗ[ℂ](Fin b→ℂ),full187 blk nxt u (φ ∘ D))
    (hG:∀g,∃(φ:E→ₗ[ℂ](Fin b→ℂ)) (C:Matrix ι ι ℂ) (z:ι→Fin c→ℂ),
       Sparse183 blk tag C ∧ hit187 blk nxt A B tag uo vsc pt p q toG g (φ ∘ D) C z):
    ComplexSpanD a b c (Fintype.card ι):=by
  classical
  choose θ f using hF
  choose ψ T v spec using hG
  let φ:ι ⊕ Fin a→E→ₗ[ℂ](Fin b→ℂ):=Sum.elim θ ψ
  let R:ι ⊕ Fin a→Matrix ι ι ℂ:=Sum.elim (fun _=>1) T
  let Z:ι ⊕ Fin a→ι→Fin c→ℂ:=Sum.elim (fun _=>0) v
  have sp:∀j,Sparse183 blk tag (R j):=by
    rintro (j|g)
    · exact sparseId188 _ _
    exact (spec g).1
  refine poly187 blk nxt A B tag uo vsc pt p q toG (mix188 (fun j=>φ j ∘ D))
    (matrix188 R) (mix188 Z) dist ⟨1,one_ne_zero,fun x _=>?_⟩ (fun u=>?_) (fun g=>?_)
  · dsimp only
    rw [linear188]
    have w : (∑j,⇑(x j • φ j))=⇑(∑j,x j • φ j : E→ₗ[ℂ](Fin b→ℂ)):=by
      funext y
      simp only [Finset.sum_apply,LinearMap.sum_apply]
    rw [w]
    exact d.transform _
  · refine ⟨Pi.single (Sum.inl u) 1,?_⟩
    rw [sample188,sparse188 _ _ R _ (sp _)]
    change full187 blk nxt u (move183 1 (θ u ∘ D))
    rw [fixed188]
    exact f u
  refine ⟨Pi.single (Sum.inr g) 1,?_⟩
  rw [sample188,sample188,sparse188 _ _ R _ (sp _)]
  exact (spec g).2

#print axioms Diagram185.complete
end
end RectangularH3.U2Jan
