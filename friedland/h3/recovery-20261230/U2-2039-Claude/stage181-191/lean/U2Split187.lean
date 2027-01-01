import U2Split186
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

def full187 (blk:ι→Fin a) (nxt:Fin a→Fin a) (u:ι) (y:ι→Fin b→ℂ):Prop:=
  span ℂ (y '' {j|blk j=blk u}) ⊔ span ℂ (y '' {t|blk t=nxt (blk u)})=⊤

def hit187 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (uo vsc:ι→ℂ) (pt p q:κ→ι) (toG:κ→Fin a)
    (g:Fin a) (D:ι→Fin b→ℂ) (C:Matrix ι ι ℂ) (z:ι→Fin c→ℂ):Prop:=
  span ℂ (family176 blk nxt (level181 ∘ tag) uo vsc (out181 tag blk A B) (mark181 tag blk A B)
    (move183 C D) z pt toG (fun k=>pair184 blk tag C (p k) (q k)) g)=⊤

theorem poly187 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (uo vsc:ι→ℂ) (pt p q:κ→ι) (toG:κ→Fin a)
    (D:ι→Fin b→MvPolynomial σ ℂ) (R:Matrix ι ι (MvPolynomial σ ℂ)) (Z:ι→Fin c→MvPolynomial σ ℂ)
    (dist:∀j u,j≠u→blk j=blk u→tag j=tag u→uo j≠uo u)
    (safe:Holds177 (fun x=>Diagram185 blk nxt A B tag pt p q toG (fun j=>evV x (D j))))
    (hF:∀u,∃x:σ→ℂ,full187 blk nxt u (move183 (change186 blk tag x R) (fun j=>evV x (D j))))
    (hG:∀g,∃x:σ→ℂ,hit187 blk nxt A B tag uo vsc pt p q toG g (fun j=>evV x (D j))
        (change186 blk tag x R) (fun j=>evV x (Z j))):
    ComplexSpanD a b c (Fintype.card ι):=by
  refine generic180 blk nxt (level181 ∘ tag) uo vsc (out181 tag blk A B) (mark181 tag blk A B)
    (poly186 blk tag R D) Z pt toG (fun k=>pair184 blk tag (keep186 blk tag R) (p k) (q k))
    (fun j u ne eq=>or_iff_not_imp_left.mpr fun he=>dist j u ne eq (inject181 (not_not.mp he)))
    (fun j u he hl=>?_) (fun u=>?_) ?_ (fun g=>?_)
  · simp only [out181,inject181 hl,he]
  · obtain ⟨x,e⟩:=hF u
    exact ⟨x,by rw [mv186];exact e⟩
  · obtain ⟨f,nz,h⟩:=safe
    refine ⟨f,nz,fun x hx=>?_⟩
    dsimp only
    rw [mv186,pair186]
    exact compat182 _ _ _ _ _ _ _ _ _ _ _ ((h x hx).realize _ (sparse186 blk tag x R))
  obtain ⟨x,e⟩:=hG g
  refine ⟨x,?_⟩
  unfold fam179
  rw [mv186,pair186]
  exact e

#print axioms poly187
end
end RectangularH3.U2Jan
