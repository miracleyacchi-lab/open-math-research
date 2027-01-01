import U2Split179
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

def Compatible180 (blk:ι→Fin a) (nxt:Fin a→Fin a)
    (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (y:ι→Fin b→ℂ) (pt:κ→ι) (toG:κ→Fin a) (w:κ→ι→ℂ):Prop:=
  (∀k j,w k j≠0→blk j=blk (pt k)) ∧
  (∀k j,w k j≠0→v j=0) ∧
  (∀k j,w k j≠0→lc j=lc (pt k)→v (pt k)=0) ∧
  (∀k,∑ j,w k j • y j ∈ span ℂ (y '' {t|blk t=nxt (blk (pt k))})) ∧
  (∀k g,g≠toG k→ route174 lc uo vsc dst v y (pt k) (w k) g ∈ span ℂ (y '' {t|blk t=g}))

theorem generic180 (blk:ι→Fin a) (nxt:Fin a→Fin a)
    (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (Y:ι→Fin b→MvPolynomial σ ℂ) (Z:ι→Fin c→MvPolynomial σ ℂ)
    (pt:κ→ι) (toG:κ→Fin a) (W:κ→ι→MvPolynomial σ ℂ)
    (hdist:∀j u,j≠u→blk j=blk u→(lc j≠lc u ∨ uo j≠uo u))
    (hdst:∀j u,blk j=blk u→lc j=lc u→dst j=dst u)
    (hF:∀u,∃x:σ→ℂ,span ℂ ((fun t=>evV x (Y t)) '' {j|blk j=blk u}) ⊔
       span ℂ ((fun t=>evV x (Y t)) '' {t|blk t=nxt (blk u)})=⊤)
    (ok:Holds177 (fun x=>Compatible180 blk nxt lc uo vsc dst v (fun j=>evV x (Y j))
      pt toG (fun k j=>eval x (W k j))))
    (hit:∀g,∃x,span ℂ (fam179 blk nxt lc uo vsc dst v Y Z pt toG W g x)=⊤):
    ComplexSpanD a b c (Fintype.card ι):=by
  have adj:=Holds177.each (P:=fun u x=>span ℂ ((fun t=>evV x (Y t)) '' {j|blk j=blk u}) ⊔
      span ℂ ((fun t=>evV x (Y t)) '' {t|blk t=nxt (blk u)})=⊤)
      (fun u=>first179 Y _ _ (hF u))
  have all:=Holds177.each (P:=fun g x=>span ℂ (fam179 blk nxt lc uo vsc dst v Y Z pt toG W g x)=⊤)
      (fun g=>one179 blk nxt lc uo vsc dst v Y Z pt toG W g (hit g))
  obtain ⟨x,⟨inB,off,same,cross,kill⟩,both,each⟩:=(ok.and (adj.and all)).get
  exact routed176 blk nxt lc uo vsc dst v (fun u=>evV x (Y u)) (fun u=>evV x (Z u))
    hdist hdst both pt toG (fun k j=>eval x (W k j)) inB off same cross kill each

#print axioms generic180
end
end RectangularH3.U2Jan
