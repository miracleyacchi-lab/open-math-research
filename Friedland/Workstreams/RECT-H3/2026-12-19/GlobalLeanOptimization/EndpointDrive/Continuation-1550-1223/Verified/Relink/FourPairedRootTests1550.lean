import FourPairedDiag1550
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- At a root of a single factor, cancel only the two other invertible
factors. This is a pointwise exact image equivalence, not a simple-root
assumption on the full product. -/
theorem paired_eval_sandwich1550 {l:ℕ} (A B C:Matrix (Fin l) (Fin l) ℂ)
    (hA:A.det≠0) (hC:C.det≠0) (f:Fin l→ℂ) :
    (∃x,(A*B*C).mulVec x=f) ↔ ∃u,B.mulVec u=A⁻¹.mulVec f := by
  classical
  have hAi:=Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
  have hAi':=Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)
  have hCi:=Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hC)
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨C.mulVec x,?_⟩
    rw [←hx]
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,←Matrix.mul_assoc,←Matrix.mul_assoc,hAi,Matrix.one_mul]
  · rintro ⟨u,hu⟩
    refine ⟨C⁻¹.mulVec u,?_⟩
    have hCx : C.mulVec (C⁻¹.mulVec u)=u := by rw [Matrix.mulVec_mulVec,hCi,Matrix.one_mulVec]
    calc
      (A*B*C).mulVec (C⁻¹.mulVec u) = A.mulVec (B.mulVec (C.mulVec (C⁻¹.mulVec u))) := by
        simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
      _ = f := by rw [hCx,hu,Matrix.mulVec_mulVec,hAi',Matrix.one_mulVec]

theorem paired_eval_diag_image1550 {l:ℕ} (d f:Fin l→ℂ) :
    (∃x,(Matrix.diagonal d).mulVec x=f) ↔ ∀j,d j=0→f j=0 := by
  classical
  constructor
  · rintro ⟨x,hx⟩ j hj
    have he:=congrFun hx j
    rw [Matrix.mulVec_diagonal,hj,zero_mul] at he
    exact he.symm
  · intro h
    refine ⟨fun j=>f j/d j,?_⟩
    funext j
    rw [Matrix.mulVec_diagonal]
    by_cases hj:d j=0
    · rw [hj,zero_mul,h j hj]
    · field_simp [hj]

/-- At a repeated diagonal root every zero coordinate contributes its
own actual left covector, transported through the preceding invertible
factor. Two zero coordinates are not silently merged. -/
theorem paired_eval_diag_tests1550 {l:ℕ}
    (A C:Matrix (Fin l) (Fin l) ℂ) (d f:Fin l→ℂ)
    (hA:A.det≠0) (hC:C.det≠0) :
    (∃x,(A*Matrix.diagonal d*C).mulVec x=f) ↔
      ∀j,d j=0→dotProduct (fun i=>A⁻¹ j i) f=0 := by
  rw [paired_eval_sandwich1550 A (Matrix.diagonal d) C hA hC,paired_eval_diag_image1550]
  rfl

/-- An actual rank-one left-kernel criterion for the *central* cyclic
factor transports through the same preceding invertible matrix. -/
theorem paired_eval_single_test1550 {l:ℕ}
    (A B C:Matrix (Fin l) (Fin l) ℂ) (f ζ:Fin l→ℂ)
    (hA:A.det≠0) (hC:C.det≠0)
    (hB:∀u:Fin l→ℂ,(∃x,B.mulVec x=u)↔dotProduct ζ u=0) :
    (∃x,(A*B*C).mulVec x=f) ↔ dotProduct (ζ ᵥ* A⁻¹) f=0 := by
  rw [paired_eval_sandwich1550 A B C hA hC,hB,dotProduct_mulVec]

#print axioms paired_eval_sandwich1550
#print axioms paired_eval_diag_image1550
#print axioms paired_eval_diag_tests1550
#print axioms paired_eval_single_test1550
end
end RectangularH3.Four.V24
