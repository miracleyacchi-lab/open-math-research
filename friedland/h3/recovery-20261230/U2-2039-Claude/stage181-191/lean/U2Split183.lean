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

def move183 (C:Matrix ι ι ℂ) (D:ι→E) (j:ι):E:=∑i,C j i • D i

def mask183 {R : Type*} [CommRing R] (blk:ι→Fin a) (tag:ι→Fin 3)
    (C:Matrix ι ι R) (p j:ι):R:=
  if blk j=blk p ∧ tag j=tag p then C.adjugate p j else 0

def Sparse183 {R:Type*} [Zero R] (blk:ι→Fin a) (tag:ι→Fin 3) (C:Matrix ι ι R):Prop:=
  ∀j i,C j i≠0→blk j=blk i ∧ tag j=tag i

theorem calc183 (blk:ι→Fin a) (tag:ι→Fin 3) (C:Matrix ι ι ℂ)
    (h:Sparse183 blk tag C) (p i:ι):
    ∑j,mask183 blk tag C p j * C j i=if p=i then C.det else 0:=by
  by_cases e:blk i=blk p ∧ tag i=tag p
  · have w:(C.adjugate*C) p i=if p=i then C.det else 0:=by
      rw [Matrix.adjugate_mul]
      simp [Matrix.smul_apply,Matrix.one_apply,mul_ite]
    rw [←w,Matrix.mul_apply]
    refine sum_congr rfl fun j _=>?_
    by_cases z:C j i=0
    · simp [z]
    obtain ⟨hb,ht⟩:=h j i z
    simp [mask183,hb,ht,e.1,e.2]
  have ne:p≠i:=by rintro rfl;exact e ⟨rfl,rfl⟩
  rw [if_neg ne]
  apply sum_eq_zero
  intro j _
  by_cases z:C j i=0
  · simp [z]
  obtain ⟨hb,ht⟩:=h j i z
  simp only [mask183,hb,ht,if_neg e,zero_mul]

theorem recover183 (blk:ι→Fin a) (tag:ι→Fin 3) (C:Matrix ι ι ℂ)
    (h:Sparse183 blk tag C) (D:ι→E) (p:ι):
    ∑j,mask183 blk tag C p j • move183 C D j=C.det • D p:=by
  simp only [move183,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp only [← Finset.sum_smul,calc183 blk tag C h]
  simp [ite_smul]

#print axioms recover183
end
end RectangularH3.U2Jan
