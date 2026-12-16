import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Lift certificates from reduction modulo n to characteristic zero

No map from ZMod n into a characteristic-zero field is assumed.
The proof lifts a modular right inverse entrywise to integers and uses the
fact that a determinant reducing to 1 cannot have been zero. This avoids
choosing or computing a square ambient minor during certificate replay.
-/

namespace RectangularH3

open Matrix

section Base

variable {I J F : Type*} [Fintype I] [Fintype J] [DecidableEq I]
  [Field F] [CharZero F]

/-- One nonzero modular determinant suffices for a nonzero characteristic-zero
determinant. There is no primality premise. -/
theorem int_det_nonzero_of_mod {p : ℕ} (A : Matrix I I ℤ)
    (h : (A.map (Int.castRingHom (ZMod p))).det ≠ 0) :
    (A.map (Int.castRingHom F)).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h ⊢
  intro hz
  have hcast : ((A.det : ℤ) : F) = (0 : F) := hz
  have hz' : A.det = 0 := Int.cast_eq_zero.mp hcast
  exact h (by rw [hz', map_zero])

/-- Use a modular right inverse for a possibly rectangular integer matrix.
Neither the lifted square product nor its determinant is evaluated. -/
theorem int_matrix_surjective_of_mod_rightInverse {p : ℕ} [Nontrivial (ZMod p)]
    (A : Matrix I J ℤ) (B : Matrix J I (ZMod p))
    (hAB : A.map (Int.castRingHom (ZMod p)) * B = 1) :
    Function.Surjective (A.map (Int.castRingHom F)).mulVec := by
  let B₀ : Matrix J I ℤ := B.map ZMod.cast
  have hB : B₀.map (Int.castRingHom (ZMod p)) = B := by
    ext j i
    exact ZMod.intCast_zmod_cast (B j i)
  have h₀ : ((A * B₀).map (Int.castRingHom (ZMod p))).det ≠ 0 := by
    rw [Matrix.map_mul, hB, hAB, Matrix.det_one]
    exact one_ne_zero
  have hdet : ((A * B₀).map (Int.castRingHom F)).det ≠ 0 :=
    int_det_nonzero_of_mod _ h₀
  let A' : Matrix I J F := A.map (Int.castRingHom F)
  let B' : Matrix J I F := B₀.map (Int.castRingHom F)
  have hdet' : (A' * B').det ≠ 0 := by
    simpa only [A', B', Matrix.map_mul] using hdet
  have hs : Function.Surjective (A' * B').mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet'))
  intro y
  obtain ⟨u, hu⟩ := hs y
  exact ⟨B'.mulVec u, (Matrix.mulVec_mulVec _ _ _).trans hu⟩

/-- A compact block proof of modular surjectivity can be lifted directly;
there is no need to emit the modular right inverse. -/
theorem int_matrix_surjective_of_mod {p : ℕ} [Nontrivial (ZMod p)]
    (A : Matrix I J ℤ)
    (h : Function.Surjective (A.map (Int.castRingHom (ZMod p))).mulVec) :
    Function.Surjective (A.map (Int.castRingHom F)).mulVec := by
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  exact int_matrix_surjective_of_mod_rightInverse A B hB

/-- Square finite-field kernel certificates imply characteristic-zero
surjectivity. Requires a field structure for the modular matrix. -/
theorem int_square_surjective_of_mod_injective {p : ℕ} [Fact p.Prime]
    (A : Matrix I I ℤ)
    (h : Function.Injective (A.map (Int.castRingHom (ZMod p))).mulVec) :
    Function.Surjective (A.map (Int.castRingHom F)).mulVec := by
  have hu : IsUnit (A.map (Int.castRingHom (ZMod p))) :=
    Matrix.mulVec_injective_iff_isUnit.mp h
  have hs : Function.Surjective (A.map (Int.castRingHom (ZMod p))).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr hu
  exact int_matrix_surjective_of_mod (F := F) A hs

end Base

#print axioms int_det_nonzero_of_mod
#print axioms int_matrix_surjective_of_mod_rightInverse
#print axioms int_matrix_surjective_of_mod
#print axioms int_square_surjective_of_mod_injective

end RectangularH3
