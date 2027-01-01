import U2Split185
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 45000
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial

def change186 (blk:ι→Fin a) (tag:ι→Fin 3) (x:σ→ℂ) (R:Matrix ι ι (MvPolynomial σ ℂ)):
    Matrix ι ι ℂ:=Matrix.of fun j i=>
  if blk j=blk i ∧ tag j=tag i then eval x (R j i) else 0

def keep186 (blk:ι→Fin a) (tag:ι→Fin 3) (R:Matrix ι ι (MvPolynomial σ ℂ)):
    Matrix ι ι (MvPolynomial σ ℂ):=Matrix.of fun j i=>
  if blk j=blk i ∧ tag j=tag i then R j i else 0

omit [Fintype ι] [DecidableEq ι] in
theorem sparse186 (blk:ι→Fin a) (tag:ι→Fin 3) (x:σ→ℂ) (R:Matrix ι ι (MvPolynomial σ ℂ)):
    Sparse183 blk tag (change186 blk tag x R):=by
  intro j i h
  by_contra z
  simp [change186,z] at h

def poly186 (blk:ι→Fin a) (tag:ι→Fin 3) (R:Matrix ι ι (MvPolynomial σ ℂ))
    (D:ι→Fin b→MvPolynomial σ ℂ) (j:ι) (k:Fin b):MvPolynomial σ ℂ:=
  ∑i,keep186 blk tag R j i * D i k

omit [DecidableEq ι] in
theorem mv186 (blk:ι→Fin a) (tag:ι→Fin 3) (R:Matrix ι ι (MvPolynomial σ ℂ))
    (D:ι→Fin b→MvPolynomial σ ℂ) (x:σ→ℂ):
    (fun j=>evV x (poly186 blk tag R D j))=
       move183 (change186 blk tag x R) (fun j=>evV x (D j)):=by
  funext j k
  simp only [evV,poly186,move183,map_sum,map_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun i _=>?_
  simp [keep186,change186,apply_ite (eval x)]

theorem adj186 (blk:ι→Fin a) (tag:ι→Fin 3) (R:Matrix ι ι (MvPolynomial σ ℂ)) (x:σ→ℂ)
    (p j:ι):
    eval x (mask183 blk tag (keep186 blk tag R) p j)=mask183 blk tag (change186 blk tag x R) p j:=by
  have e:(eval x).mapMatrix (keep186 blk tag R)=change186 blk tag x R:=by
    ext t i
    simp [keep186,change186,apply_ite (eval x)]
  have a:=(eval x).map_adjugate (keep186 blk tag R)
  change (eval x).mapMatrix (keep186 blk tag R).adjugate= ((eval x).mapMatrix (keep186 blk tag R)).adjugate at a
  rw [e] at a
  have b:eval x ((keep186 blk tag R).adjugate p j)=(change186 blk tag x R).adjugate p j:=
    congrFun (congrFun a p) j
  simp [mask183,apply_ite (eval x),b]

theorem pair186 (blk:ι→Fin a) (tag:ι→Fin 3) (R:Matrix ι ι (MvPolynomial σ ℂ)) (x:σ→ℂ)
    (p q:κ→ι):
    (fun k j=>eval x (pair184 blk tag (keep186 blk tag R) (p k) (q k) j))=
      fun k=>pair184 blk tag (change186 blk tag x R) (p k) (q k):=by
  funext k j
  simp only [pair184,map_add,adj186]

#print axioms pair186
end
end RectangularH3.U2Jan
