import FiveCorePhysicalPairCertificate
import Mathlib.Data.ZMod.Basic

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix

/-- Reuse the original accepted modular radial left inverse to make
the physical pivot a nonzero characteristic-zero determinant,
without recomputing any determinant on the concrete matrices. -/
theorem physical_pivot_det_nonzero_of_checked_left_inverse
    {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℤ)
    (B : Matrix I I (ZMod 1009))
    (h : B * A.map (Int.castRingHom (ZMod 1009)) = 1) :
    (A.map (Int.castRingHom ℂ)).det ≠ 0 := by
  have hc := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_one] at hc
  have hn : (A.map (Int.castRingHom (ZMod 1009))).det ≠ 0 := by
    intro h
    simp only [h,mul_zero] at hc
    exact (show (0 : ZMod 1009) ≠ 1 from by decide +kernel) hc
  have hA : A.det ≠ 0 := by
    intro h
    apply hn
    change ((Int.castRingHom (ZMod 1009)).mapMatrix A).det = 0
    rw [← RingHom.map_det, h,map_zero]
  change ((Int.castRingHom ℂ).mapMatrix A).det ≠ 0
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.mpr hA

#print axioms physical_pivot_det_nonzero_of_checked_left_inverse
end RectangularH3.FiveCorePoles.Cotangent
