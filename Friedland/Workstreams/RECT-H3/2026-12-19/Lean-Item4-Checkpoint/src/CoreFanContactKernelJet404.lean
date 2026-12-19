import CoreFanWeightedKernelArc381
import ProjectivePolynomialMotion132

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap RectangularH3.Projective
noncomputable section
variable {I J : Type*} [Fintype J]

/-- The normal component of the derivative of a moving kernel section
does not depend on which exact section with the given initial value was
chosen. Thus sections in (Z_i) can be used to test the same normal
derivative obtained from a common extension in (Z). -/
theorem contact_kernel_jet_unique404
    (A : Matrix I J (Polynomial ℂ))
    (U V : Matrix J Unit (Polynomial ℂ))
    (hU : A*U=0) (hV : A*V=0) (hSeed : atParam U 0=atParam V 0) :
    (ker (atParam A 0).mulVecLin).mkQ ((pCoeff 1 U).col ()) =
      (ker (atParam A 0).mulVecLin).mkQ ((pCoeff 1 V).col ()) := by
  have hu := congrArg (pCoeff 1) hU
  have hv := congrArg (pCoeff 1) hV
  rw [pCoeff_mul_one,coeff_zero_matrix132 A,coeff_zero_matrix132 U] at hu
  rw [pCoeff_mul_one,coeff_zero_matrix132 A,coeff_zero_matrix132 V,← hSeed] at hv
  have h := add_left_cancel (hu.trans hv.symm)
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply LinearMap.mem_ker.mp
  rw [Submodule.ker_mkQ]
  apply LinearMap.mem_ker.mpr
  rw [map_sub,sub_eq_zero]
  exact congrArg (fun M : Matrix I Unit ℂ => M.col ()) h

#print axioms contact_kernel_jet_unique404
end
end RectangularH3.FortyEight.SmallWide
