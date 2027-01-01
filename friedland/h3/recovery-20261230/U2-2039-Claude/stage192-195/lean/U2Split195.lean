import U2Split189
import U2Split193
import U2Split194
import U2Stage61
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 45000
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a b c:Nat}
variable {Λ:Type} [Fintype Λ] [DecidableEq Λ]

def Cell195 (b c:ℕ) (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (uo vsc:ι→ℂ) (pt p q:κ→ι) (toG:κ→Fin a) (D:ι→Λ→ℂ) (g:Fin a):Prop:=
  ∃(m K l:ℕ) (e:Fin m↪Λ) (Y:Λ→Fin K→ℂ) (C:Matrix ι ι ℂ) (Z:ι→Fin l→ℂ),
    b=m+K ∧ c=Nat.card (zset193 blk nxt g)+l ∧
    (∀i,Pi.single (e i) (1:ℂ)∈block190 blk D g) ∧ (∀i,Y (e i)=0) ∧
    Sparse183 blk tag C ∧ C.det≠0 ∧ (∀i,i∈zset193 blk nxt g→Z i=0) ∧
    short191 blk tag A B uo vsc pt p q toG g (move183 C (expand194 Y ∘ D)) Z C=⊤

variable [Fintype κ] {r:ℕ}
theorem grid195 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (uo vsc:ι→ℂ) (pt p q:κ→ι) (toG:κ→Fin a) (D:ι→Λ→ℂ)
    (cnt:Fintype.card ι=r)
    (d:Diagram185 blk nxt A B tag pt p q toG D)
    (dist:∀j u,j≠u→blk j=blk u→tag j=tag u→uo j≠uo u)
    (hF:∀u,Covers190 blk nxt D u b)
    (cells:∀g,Cell195 b c blk nxt A B tag uo vsc pt p q toG D g):
    GridSpan a b c r:=by
  classical
  have big:ComplexSpanD a b c (Fintype.card ι):=by
    apply d.complete uo vsc dist (fun u=>cover190 _ _ _ u (hF u))
    intro g
    obtain ⟨m,K,l,e,Y,C,Z,sz,ht,ok,zero,h,nz,z0,top⟩:=cells g
    have en:Enough192 (block190 blk D g) (expand194 Y) m:=by
      apply enough194 _ _ e ok
      intro i
      rw [expand194_single,zero]
    rw [Nat.card_eq_fintype_card] at ht
    obtain ⟨φ,z,v⟩:=reduce193 blk nxt A B tag uo vsc pt p q toG g D _ C Z sz ht h nz en z0 top
    exact ⟨φ,C,z,h,v⟩
  change ComplexSpan a b c (Fintype.card ι) at big
  rw [cnt] at big
  exact grid_of_complex big

#print axioms grid195
end
end RectangularH3.U2Jan
