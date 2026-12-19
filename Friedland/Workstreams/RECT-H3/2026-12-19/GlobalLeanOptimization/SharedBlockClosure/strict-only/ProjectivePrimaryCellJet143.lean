import ProjectiveActualRecordTransport
import Mathlib.Analysis.Calculus.Deriv.Add
namespace RectangularH3.Projective
open Matrix Filter
open scoped Topology
noncomputable section
variable {W : Type*} [Fintype W]

/-- Both factors belong to the same actual incidence arc. This is the
literal first-order cell constraint required by the primary-cell fee. -/
theorem primary_cell_jet_from_actual_incidence143
    (q a : ℂ → W → ℂ) (dq da : W → ℂ)
    (hq : ∀ i, HasDerivAt (fun t => q t i) (dq i) 0)
    (ha : ∀ i, HasDerivAt (fun t => a t i) (da i) 0)
    (hzero : ∀ᶠ t in 𝓝 (0:ℂ), q t ⬝ᵥ a t=0) :
    q 0 ⬝ᵥ da + dq ⬝ᵥ a 0=0 := by
  have h : HasDerivAt (fun t => q t ⬝ᵥ a t)
      (∑ i : W, (dq i * a 0 i + q 0 i * da i)) 0 := by
    exact HasDerivAt.fun_sum (fun i _ => (hq i).mul (ha i))
  have h' : HasDerivAt (fun t => q t ⬝ᵥ a t) 0 0 :=
    (hasDerivAt_const (0:ℂ) (0:ℂ)).congr_of_eventuallyEq (hzero.mono fun _ ht => ht)
  simpa [dotProduct,Finset.sum_add_distrib,add_comm] using h.unique h'

#print axioms primary_cell_jet_from_actual_incidence143
end
end RectangularH3.Projective
