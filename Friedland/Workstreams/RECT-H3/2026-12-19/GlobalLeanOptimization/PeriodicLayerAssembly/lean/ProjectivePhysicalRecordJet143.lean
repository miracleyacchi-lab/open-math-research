import ProjectiveRecordCurve
import ProjectiveActualRecordTransport
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
namespace RectangularH3.Projective
open Matrix Polynomial
noncomputable section
variable {I W T V : Type*} [Fintype I] [Fintype W] [Fintype V]
  [DecidableEq I] [DecidableEq W]

theorem physical_record_fraction_jet143 (p : ChartDirections ℂ I W T V)
    (B : Matrix I I ℂ[X]) (M : Matrix I I ℂ) (z : V → ℂ)
    (hM : pCoeff 0 B * M=1) (hB : pCoeff 1 B=mix z p.owner) :
    HasDerivAt (fun t : ℂ => fun j : W×T => (recordN p B z j.1 j.2).eval t / B.det.eval t)
      (actualMatrix p M *ᵥ z) 0 := by
  apply hasDerivAt_pi.2
  rintro ⟨i,j⟩
  have hd : B.det.eval 0 ≠ 0 := by
    rw [eval_det,← coeff0_eval]
    exact isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse hM)
  have h0 := congrFun (congrFun (recordN_zero p B M z hM) i) j
  have h1 := congrFun (congrFun (recordN_one p B M z hM hB) i) j
  change (recordN p B z i j).coeff 0 = B.det.eval 0 * (p.selector*M*p.domain) i j at h0
  change (recordN p B z i j).coeff 1 =
    B.det.coeff 1 * (p.selector*M*p.domain) i j + B.det.eval 0 * mixedAction p M z i j at h1
  let Q := (recordN p B z i j)
  have h := (Q.hasDerivAt (0:ℂ)).fun_div (B.det.hasDerivAt (0:ℂ)) hd
  refine h.congr_deriv ?_
  change (Q.derivative.eval 0 * B.det.eval 0 - Q.eval 0 * B.det.derivative.eval 0) /
    B.det.eval 0^2 = (actualMatrix p M *ᵥ z) (i,j)
  rw [derivative_at_origin,derivative_at_origin,← coeff_zero_eq_eval_zero Q]
  change Q.coeff 0 = _ at h0
  change Q.coeff 1 = _ at h1
  rw [h0,h1,mixed_action_entry]
  apply (div_eq_iff (pow_ne_zero _ hd)).mpr
  ring

#print axioms physical_record_fraction_jet143
end
end RectangularH3.Projective
