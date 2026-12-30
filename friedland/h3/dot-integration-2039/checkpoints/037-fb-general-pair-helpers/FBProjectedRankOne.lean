import FBIntegerAugmentation
import FBAugmentLift
import FBRadixRect
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
open Matrix
open scoped BigOperators
namespace RectangularH3.FBOriginalV24

variable {K N D W G H : Type*} [CommRing K]
variable [Fintype N] [Fintype D]

def outer (v : N → K) (w : D → K) : Matrix N D K := fun n d => v n * w d

/-- All four genuine V.4 correction types have rank-one raw columns, hence
    quotienting their source and target separately gives exactly the same
    projected row, not an unconstrained replacement. -/
theorem projected_outer (J : Matrix W N K) (F : Matrix G D K)
    (v : N → K) (w : D → K) (j : W) (g : G) :
    (J * outer v w * F.transpose) j g = J.mulVec v j * F.mulVec w g := by
  have src (u : D) : (J * outer v w) j u = J.mulVec v j * w u := by
    simp only [Matrix.mul_apply, outer, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  rw [Matrix.mul_apply]
  simp only [src, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ac_rfl

section Field
variable [Fintype H] [DecidableEq H]
variable {F0 : Type*} [Field F0]

/-- Given an actual selected projected square matrix with a verified right
    inverse, the rank-one physical correction family spans the complete
    residual space. No arbitrary normal assignment occurs. -/
theorem selected_outer_onto (J : Matrix W N F0) (F : Matrix G D F0)
    (v : H → N → F0) (w : H → D → F0) (e : W × G ≃ H)
    (M L : Matrix H H F0)
    (entries : ∀ i j, M i j = J.mulVec (v i) (e.symm j).1 * F.mulVec (w i) (e.symm j).2)
    (inv : M*L=1) (R : Matrix W G F0) :
    ∃ l : H → F0, (∑ i, l i • (J * outer (v i) (w i) * F.transpose)) = R := by
  have sur : Function.Surjective M.mulVec :=
    Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨L,inv⟩
  have unitM := Matrix.mulVec_surjective_iff_isUnit.mp sur
  have unitD := (Matrix.isUnit_iff_isUnit_det M).mp unitM
  have unitT : IsUnit M.transpose.det := by simpa only [Matrix.det_transpose] using unitD
  have surt : Function.Surjective M.transpose.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr unitT)
  obtain ⟨l,h⟩ := surt (fun j => R (e.symm j).1 (e.symm j).2)
  refine ⟨l,?_⟩
  ext j g
  have z := congrFun h (e (j,g))
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, entries,
    Equiv.symm_apply_apply] at z
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    projected_outer, Matrix.mulVec, dotProduct, mul_comm] using z
end Field

/-- Move exact Nat product digits into the same field-valued row evaluation.
    No evaluation of a large noncomputable matrix is needed in a certificate. -/
theorem projected_nat_value {p : Nat} {n h : Nat}
    (V : Fin n → Fin h → Nat) (J : Fin n → Nat) (P : Fin h → Nat)
    (check : ∀ i, P i = (∑ j, J j * V j i)%p) (i : Fin h) :
    (P i : ZMod p) = ∑ j, (J j : ZMod p) * (V j i : ZMod p) := by
  rw [check i]
  simp

#print axioms projected_outer
#print axioms selected_outer_onto
#print axioms projected_nat_value
end RectangularH3.FBOriginalV24
