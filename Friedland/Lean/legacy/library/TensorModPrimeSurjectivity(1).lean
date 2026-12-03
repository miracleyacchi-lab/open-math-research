import Mathlib

/-!
# Lifting a finite-field right inverse to complex surjectivity

Suppose an integer matrix A admits a right inverse B after reduction modulo
an integer q with 0 ≠ 1 in ZMod q. Then det (A * B) is nonzero in ZMod q,
so is a nonzero integer. The matrix A * B is therefore invertible over ℂ,
and A is surjective over ℂ.

The result works in particular for q=2,3,5. The finite-field right-inverse
identity remains a separate obligation to be verified by the Lean kernel.
-/

namespace TensorFiniteFieldLift

/-- A right inverse over `ZMod q`, for `q > 1`, certifies that an integer
matrix is surjective when interpreted over the complex numbers. -/
theorem surjective_complex_of_mod_right_inverse
    {q : ℕ} (hq : (0 : ZMod q) ≠ 1)
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix I J ℤ) (B : Matrix J I ℤ)
    (hab : A.map (Int.castRingHom (ZMod q)) *
      B.map (Int.castRingHom (ZMod q)) = 1) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let C := A * B
  have hdet : ((C.det : ℤ) : ZMod q) = 1 := by
    change (Int.castRingHom (ZMod q)) C.det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply,
      show C = A * B from rfl, Matrix.map_mul, hab, Matrix.det_one]
  have hne : C.det ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at hdet
    exact hq hdet
  have hunit : IsUnit (C.map (Int.castRingHom ℂ)).det := by
    apply isUnit_iff_ne_zero.mpr
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    change (C.det : ℂ) ≠ 0
    exact_mod_cast hne
  have hsur : Function.Surjective (C.map (Int.castRingHom ℂ)).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr hunit)
  intro y
  obtain ⟨x, hx⟩ := hsur y
  refine ⟨(B.map (Int.castRingHom ℂ)).mulVec x, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
  exact hx

/-- Specialization used by the 7 × 28 × 28 base certificate. -/
theorem surjective_complex_of_mod_five
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix I J ℤ) (B : Matrix J I ℤ)
    (hab : A.map (Int.castRingHom (ZMod 5)) *
      B.map (Int.castRingHom (ZMod 5)) = 1) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec :=
  surjective_complex_of_mod_right_inverse (q := 5) (by decide) A B hab

/-- Specialization used by the 7 × 29 × 29 border certificate. -/
theorem surjective_complex_of_mod_three
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix I J ℤ) (B : Matrix J I ℤ)
    (hab : A.map (Int.castRingHom (ZMod 3)) *
      B.map (Int.castRingHom (ZMod 3)) = 1) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec :=
  surjective_complex_of_mod_right_inverse (q := 3) (by decide) A B hab

end TensorFiniteFieldLift
