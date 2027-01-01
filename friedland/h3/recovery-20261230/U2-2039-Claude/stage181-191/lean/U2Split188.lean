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
variable {J:Type*} [Fintype J]

def blend188 (v:J→ℂ):MvPolynomial J ℂ:=∑j,X j * C (v j)

theorem at188 [DecidableEq J] (v:J→ℂ) (i:J):
    eval (Pi.single i 1) (blend188 v)=v i:=by
  simp [blend188,map_sum,Pi.single_apply,ite_mul]

def matrix188 (R:J→Matrix ι ι ℂ):Matrix ι ι (MvPolynomial J ℂ):=
  Matrix.of fun u v=>blend188 fun j=>R j u v

omit [Fintype ι] [DecidableEq ι] in
theorem sparse188 [DecidableEq J] (blk:ι→Fin a) (tag:ι→Fin 3) (R:J→Matrix ι ι ℂ) (i:J)
    (e:Sparse183 blk tag (R i)):
    change186 blk tag (Pi.single i 1) (matrix188 R)=R i:=by
  ext u v
  simp only [change186,matrix188,Matrix.of_apply,at188]
  split
  · rfl
  next h=>exact (not_not.mp (fun hz=>h (e u v hz))).symm

def mix188 (S:J→ι→Fin b→ℂ) (t:ι) (k:Fin b):MvPolynomial J ℂ:=
  blend188 fun j=>S j t k

omit [Fintype ι] [DecidableEq ι] in
theorem sample188 [DecidableEq J] (S:J→ι→Fin b→ℂ) (i:J):
    (fun t=>evV (Pi.single i 1) (mix188 S t))=S i:=by
  funext t k
  simp only [evV,mix188,at188]

omit [Fintype ι] [DecidableEq ι] in
theorem linear188 (D:ι→E) (φ:J→E→ₗ[ℂ](Fin b→ℂ)) (x:J→ℂ):
    (fun t=>evV x (mix188 (fun j=>φ j ∘ D) t))=(∑j,x j • φ j) ∘ D:=by
  funext t k
  simp only [evV,mix188,blend188,map_sum,map_mul,eval_X,eval_C,Function.comp_apply,
    Finset.sum_apply,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]

omit [Fintype ι] in
theorem sparseId188 (blk:ι→Fin a) (tag:ι→Fin 3):Sparse183 blk tag (1:Matrix ι ι ℂ):=by
  intro j i h
  by_cases he:j=i
  · simp [he]
  simp [he] at h

theorem fixed188 (D:ι→E):move183 (1:Matrix ι ι ℂ) D=D:=by
  funext j
  simp [move183,Matrix.one_apply,ite_smul]

#print axioms linear188
end
end RectangularH3.U2Jan
