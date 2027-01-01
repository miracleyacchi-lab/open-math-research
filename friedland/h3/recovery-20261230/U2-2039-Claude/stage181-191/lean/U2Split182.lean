import U2Split181
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 45000
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial

def Setup182 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (y:ι→Fin b→ℂ) (pt:κ→ι) (toG:κ→Fin a) (w:κ→ι→ℂ):Prop:=
  (∀k j,w k j≠0→blk j=blk (pt k) ∧ tag j≠2) ∧
  (∀k,tag (pt k)≠2→toG k=out181 tag blk A B (pt k)) ∧
  (∀k,sub181 tag y (w k) 0 + sub181 tag y (w k) 1 ∈
      span ℂ (y '' {t|blk t=nxt (blk (pt k))})) ∧
  (∀k,tag (pt k)=2→∀g,g≠toG k→(g=A (blk (pt k)) ∨ g=B (blk (pt k)))→
      sub181 tag y (w k) 1 - sub181 tag y (w k) 0 ∈ span ℂ (y '' {t|blk t=g}))

theorem compat182 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (uo vsc:ι→ℂ) (y:ι→Fin b→ℂ) (pt:κ→ι) (toG:κ→Fin a) (w:κ→ι→ℂ)
    (h:Setup182 blk nxt A B tag y pt toG w):
    Compatible180 blk nxt (level181 ∘ tag) uo vsc (out181 tag blk A B)
      (mark181 tag blk A B) y pt toG w:=by
  obtain ⟨h0,h1,h2,h3⟩:=h
  refine ⟨fun k j e=>(h0 k j e).1,fun k j e=>?_,fun k j e he=>?_,fun k=>?_,?_⟩
  · simp [mark181,(h0 k j e).2]
  · have hn:tag (pt k)≠2:=by rw [←inject181 he];exact (h0 k j e).2
    simp [mark181,hn]
  · rw [ordinary181 tag y _ (fun j e=>(h0 k j e).2)]
    exact h2 k
  intro k g hg
  by_cases z:tag (pt k)=2
  · rw [special174 (level181 ∘ tag) uo vsc (out181 tag blk A B) (mark181 tag blk A B) y (pt k) (w k) g (fun j e he=>(h0 k j e).2 ((inject181 he).trans z)),
      special181 _ _ _ _ z]
    by_cases v:g=A (blk (pt k)) ∨ g=B (blk (pt k))
    · simpa [mark181,z,v] using h3 k z g hg v
    · simp [mark181,z,v]
  rw [on174 _ _ _ _ _ _ _ _ _ (by simp [mark181,z]),if_neg (by rwa [←h1 k z])]
  exact zero_mem _

#print axioms compat182
end
end RectangularH3.U2Jan
