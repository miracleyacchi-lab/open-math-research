import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/- Exact common-open lemma for the original ordered-pair augmentation and
   radial rank conditions. This is source-only until strict/K verification. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators

variable {K X I : Type*} [Field K] [Infinite K] [Fintype I]
variable {Rows Cols : I→Type*} [∀ i,Fintype (Rows i)] [∀ i,Fintype (Cols i)]
variable [∀ i,DecidableEq (Rows i)]

/-- Any finite collection of polynomial matrices singly witnessed onto
    admits one common actual evaluation, even with an extra nonzero raw
    polynomial condition. Instead of selecting a new minor, use an actual
    field-valued right inverse at each individual witness and the determinant
    of the resulting square polynomial product. -/
theorem common_polynomial_surjective
    (M : ∀ i, Matrix (Rows i) (Cols i) (MvPolynomial X K))
    (each : ∀ i, ∃ x : X→K, Function.Surjective ((M i).map (MvPolynomial.eval x)).mulVec)
    (q : MvPolynomial X K) (hq : q≠0) :
    ∃ x : X→K, MvPolynomial.eval x q≠0 ∧
      ∀ i, Function.Surjective ((M i).map (MvPolynomial.eval x)).mulVec := by
  classical
  choose u hu using each
  choose R hR using fun i => Matrix.mulVec_surjective_iff_exists_right_inverse.mp (hu i)
  let B (i : I) : Matrix (Rows i) (Rows i) (MvPolynomial X K) := M i * (R i).map MvPolynomial.C
  let p (i : I) : MvPolynomial X K := (B i).det
  have evalB (i : I) (x : X→K) :
      (B i).map (MvPolynomial.eval x) = (M i).map (MvPolynomial.eval x) * R i := by
    ext j k
    simp [B,Matrix.mul_apply]
  have evalp (i : I) (x : X→K) : MvPolynomial.eval x (p i) = ((B i).map (MvPolynomial.eval x)).det := by
    exact RingHom.map_det _ _
  have hp (i : I) : p i≠0 := by
    intro e
    have t := evalp i (u i)
    rw [e, map_zero, evalB, hR] at t
    simp at t
  let joint := q * ∏ i,p i
  have hjoint : joint≠0 := mul_ne_zero hq (Finset.prod_ne_zero_iff.mpr (fun i _ => hp i))
  obtain ⟨x,hx⟩ : ∃ x : X→K, MvPolynomial.eval x joint≠0 := by
    by_contra! h
    apply hjoint
    apply MvPolynomial.funext
    intro x
    simpa using h x
  have jointEval : MvPolynomial.eval x joint = MvPolynomial.eval x q * ∏ i,MvPolynomial.eval x (p i) := by simp [joint]
  rw [jointEval] at hx
  refine ⟨x,left_ne_zero_of_mul hx,?_⟩
  intro i
  have hEval : MvPolynomial.eval x (p i)≠0 := by
    intro e
    have z : (∏ j : I,MvPolynomial.eval x (p j))=0 := Finset.prod_eq_zero (Finset.mem_univ i) e
    apply hx
    rw [z,mul_zero]
  have unitDet : IsUnit (((M i).map (MvPolynomial.eval x) * R i).det) := by
    rw [←evalB,←evalp]
    exact isUnit_iff_ne_zero.mpr hEval
  have unitM := (Matrix.isUnit_iff_isUnit_det _).mpr unitDet
  have ontoB : Function.Surjective (((M i).map (MvPolynomial.eval x) * R i).mulVec) :=
    Matrix.mulVec_surjective_iff_isUnit.mpr unitM
  intro y
  obtain ⟨z,hz⟩ := ontoB y
  refine ⟨(R i).mulVec z,?_⟩
  rwa [Matrix.mulVec_mulVec]

#print axioms common_polynomial_surjective
end RectangularH3.FBOriginalV24
