import Mathlib

namespace RectangularH3.ElevenCore

/-- Reduction of an integral determinant cannot be nonzero if the
original determinant vanishes. -/
theorem integral_det_ne_zero_of_mod
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ)
    (h : (A.map (Int.castRingHom (ZMod 1009))).det ≠ 0) :
    A.det ≠ 0 := by
  intro hz
  apply h
  rw [← RingHom.map_det]
  simp [hz]

/-- A nonzero residue-field determinant supplies a nonzero complex
determinant of the same literal integer matrix. -/
theorem complex_det_ne_zero_of_mod
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ)
    (h : (A.map (Int.castRingHom (ZMod 1009))).det ≠ 0) :
    (A.map (Int.castRingHom ℂ)).det ≠ 0 := by
  rw [← RingHom.map_det]
  exact_mod_cast integral_det_ne_zero_of_mod A h

/-- A checked inverse implies a nonzero determinant without relying on
a rank computation outside the kernel. -/
theorem det_ne_zero_of_left_inverse
    {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (A C : Matrix ι ι K) (h : C * A = 1) :
    A.det ≠ 0 := by
  intro hz
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at hd
  exact zero_ne_one hd

#print axioms integral_det_ne_zero_of_mod
#print axioms complex_det_ne_zero_of_mod
#print axioms det_ne_zero_of_left_inverse

end RectangularH3.ElevenCore
