import FiveCoreActualOriginalCriterion

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix
open scoped BigOperators

/-- Every row variation annihilating the same exact radial span factors
through the actual quotient, not a new choice of quotient coordinates. -/
theorem quotient_motion_factors
    (R : Matrix I J ℂ) (P : Matrix K I ℂ) (D : Matrix K I ℂ)
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
    (hex : LinearMap.range R.mulVecLin = LinearMap.ker P.mulVecLin)
    (hp : Function.Surjective P.mulVec) (hDR : D * R = 0) :
    ∃ S : Matrix K K ℂ, D = S * P := by
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hp
  refine ⟨D*B,?_⟩
  classical
  apply Matrix.ext_of_mulVec_single
  intro c
  let v : I → ℂ := Pi.single c 1
  have H : P *ᵥ (v - B *ᵥ (P *ᵥ v)) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec,hB,Matrix.one_mulVec,sub_self]
  have HK : v - B *ᵥ (P *ᵥ v) ∈ LinearMap.range R.mulVecLin := by
    rw [hex]
    exact LinearMap.mem_ker.mpr H
  obtain ⟨w,hw⟩ := HK
  have hzero : D *ᵥ (v - B *ᵥ (P *ᵥ v)) = 0 := by
    change R *ᵥ w = _ at hw
    rw [← hw, Matrix.mulVec_mulVec,hDR,Matrix.zero_mulVec]
  rw [Matrix.mulVec_sub, sub_eq_zero] at hzero
  change D *ᵥ v = (D * B * P) *ᵥ v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  exact hzero

/-- Compare an arbitrary jet satisfying the linearized radial equations
against the derivative of the given actual chart. The difference is a
common quotient basis motion on the same variables. -/
theorem physical_jet_eq_chart_add_basis
    {a b H R : ℕ}
    (X U : Fin R → Fin a → ℂ) (Y V : Fin R → Fin b → ℂ)
    (P D D₀ : Matrix (Fin H) (Fin a × Fin b) ℂ)
    (hex : LinearMap.range (radialColumns X Y).mulVecLin = LinearMap.ker P.mulVecLin)
    (hp : Function.Surjective P.mulVec)
    (hD : D * radialColumns X Y + P * radialDiff X U Y V = 0)
    (hD₀ : D₀ * radialColumns X Y + P * radialDiff X U Y V = 0) :
    ∃ S : Matrix (Fin H) (Fin H) ℂ, D = D₀ + S*P := by
  have heq : D * radialColumns X Y = D₀ * radialColumns X Y := add_right_cancel (hD.trans hD₀.symm)
  have hd : (D-D₀) * radialColumns X Y = 0 := by rw [Matrix.sub_mul,heq,sub_self]
  obtain ⟨S,hS⟩ := quotient_motion_factors (radialColumns X Y) P (D-D₀) hex hp hd
  refine ⟨S,?_⟩
  rw [← hS,add_comm D₀,sub_add_cancel]

#print axioms physical_jet_eq_chart_add_basis
end RectangularH3.FiveCorePoles.Cotangent
