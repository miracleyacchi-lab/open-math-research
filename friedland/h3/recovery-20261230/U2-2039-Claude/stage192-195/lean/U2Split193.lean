import U2Split191
import U2Split192
import U2Drop62
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 45000
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial
variable {K l m:ℕ}

def zset193 (blk:ι→Fin a) (nxt:Fin a→Fin a) (g:Fin a):Set ι:=
  {t|blk t=g ∨ nxt (blk t)=g}

theorem reduce193 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (uo vsc:ι→ℂ) (pt p q:κ→ι) (toG:κ→Fin a)
    (g:Fin a) (D:ι→E) (ψ:E→ₗ[ℂ](Fin K→ℂ)) (C:Matrix ι ι ℂ) (Z:ι→Fin l→ℂ)
    (size:b=m+K) [Fintype (zset193 blk nxt g)] (fit:c=Fintype.card (zset193 blk nxt g)+l)
    (h:Sparse183 blk tag C) (nz:C.det≠0) (v:Enough192 (block190 blk D g) ψ m)
    (zero:∀i,i∈zset193 blk nxt g→Z i=0)
    (full:short191 blk tag A B uo vsc pt p q toG g (move183 C (ψ ∘ D)) Z C=⊤):
    ∃(φ:E→ₗ[ℂ](Fin b→ℂ)) (z:ι→Fin c→ℂ),
       hit187 blk nxt A B tag uo vsc pt p q toG g (φ ∘ D) C z:=by
  obtain ⟨φ,P,hP,eq⟩:=first192 blk tag C D g ψ size h nz v
  obtain ⟨z,Q,s,hQ,eq'⟩:=drop62 (zset193 blk nxt g) fit Z zero
  refine ⟨φ,z,project191 blk nxt A B tag uo vsc pt p q toG g (φ ∘ D) C z P Q s hP hQ ?_⟩
  have e:Q.mulVec ∘ z=Z:=funext eq'
  rw [eq,e]
  exact full

#print axioms reduce193
end
end RectangularH3.U2Jan
