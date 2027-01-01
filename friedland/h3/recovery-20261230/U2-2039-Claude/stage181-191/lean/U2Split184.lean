import U2Split183
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 45000
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial

theorem inherit184 (blk:ι→Fin a) (tag:ι→Fin 3) (C:Matrix ι ι ℂ)
    (h:Sparse183 blk tag C) (D:ι→E) (g:Fin a) (v:E)
    (hv:v∈span ℂ (D '' {i|blk i=g})):
    C.det • v∈span ℂ (move183 C D '' {i|blk i=g}):=by
  induction hv using Submodule.span_induction with
  | mem x hx=>
    obtain ⟨p,hp,rfl⟩:=hx
    rw [← recover183 blk tag C h D p]
    apply Submodule.sum_mem
    intro j _
    by_cases e:blk j=blk p ∧ tag j=tag p
    · exact Submodule.smul_mem _ _ (subset_span ⟨j,e.1.trans hp,rfl⟩)
    simp [mask183,e]
  | zero=>simp
  | add x y _ _ hx hy=>rw [smul_add];exact add_mem hx hy
  | smul r x _ hx=>rw [smul_comm];exact Submodule.smul_mem _ _ hx

def pair184 {R:Type*} [CommRing R] (blk:ι→Fin a) (tag:ι→Fin 3) (C:Matrix ι ι R)
    (p q j:ι):R:=mask183 blk tag C p j + mask183 blk tag C q j

theorem line184 (blk:ι→Fin a) (tag:ι→Fin 3) (C:Matrix ι ι ℂ)
    (h:Sparse183 blk tag C) (D:ι→Fin b→ℂ) (p q:ι) (hp:tag p=0) (hq:tag q=1):
    sub181 tag (move183 C D) (pair184 blk tag C p q) 0=C.det • D p ∧
    sub181 tag (move183 C D) (pair184 blk tag C p q) 1=C.det • D q:=by
  rw [←recover183 blk tag C h D p,←recover183 blk tag C h D q]
  constructor <;>refine sum_congr rfl fun j _=>?_
  all_goals
    have t:tag j=0 ∨ tag j=1 ∨ tag j=2:=by omega
    rcases t with r|r|r <;>simp [pair184,mask183,r,hp,hq]

#print axioms line184
end
end RectangularH3.U2Jan
