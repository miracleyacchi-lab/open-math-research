import ThirdG7StackedCentre1624
import ThirdG7DonorResidual1445

namespace RectangularH3.ThirdG9
open Matrix
open scoped BigOperators
variable {K I P Q : Type*} [Field K] [Fintype I] [DecidableEq I]
  [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- The actual zero-pivot left representative has no radical against all
actual zero-pivot right representatives. No new pairing is chosen. -/
theorem g7_actual_left_representative_zero
    (U : Matrix I P K) (V : Matrix Q I K) (p : P → I) (q : Q → I)
    (hp : (U.submatrix p id).det ≠ 0)
    (hq : (Vᵀ.submatrix q id).det ≠ 0) (hVU : V * U = 0)
    (x : I → K) (hx : V *ᵥ x = 0) (hxp : x ∘ p = 0)
    (hpair : ∀ y : I → K, Uᵀ *ᵥ y = 0 → y ∘ q = 0 → dotProduct x y = 0) :
    x = 0 := by
  have hUV : Uᵀ * Vᵀ = 0 := by
    rw [← Matrix.transpose_mul, hVU, Matrix.transpose_zero]
  have hall (y : I → K) (hy : Uᵀ *ᵥ y = 0) : dotProduct x y = 0 := by
    let z := actualCentreLiftCoords Vᵀ q y
    let y' := y - Vᵀ *ᵥ z
    have hz := actualCentreLift_erase Uᵀ Vᵀ q hq hUV y hy
    have hy' : dotProduct x y' = 0 := hpair y' hz.1 hz.2
    have hlift : dotProduct x (Vᵀ *ᵥ z) = 0 := by
      rw [Matrix.dotProduct_transpose_mulVec, hx, dotProduct_zero]
    have he : y = y' + Vᵀ *ᵥ z := (sub_add_cancel _ _).symm
    rw [he, dotProduct_add, hy',hlift, add_zero]
  let X := LinearMap.range U.mulVecLin
  have hmem : x ∈ X := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff X x).1
    intro f hf
    have hc (i : P) : f (U.col i) = 0 := by
      apply ((Submodule.mem_dualAnnihilator f).mp hf)
      change U.col i ∈ LinearMap.range U.mulVecLin
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨i,rfl⟩
    have hvec : Uᵀ *ᵥ g7LinearCoeffs f = 0 := by
      funext i
      change dotProduct (U.col i) (g7LinearCoeffs f) = 0
      rw [dotProduct_comm]
      exact (g7_diagonal_in_actual_frame f (U.col i)).symm.trans (hc i)
    exact (g7_diagonal_in_actual_frame f x).trans
      ((dotProduct_comm _ _).trans (hall _ hvec))
  obtain ⟨z,hz⟩ := hmem
  change U *ᵥ z = x at hz
  have hz0 : (U.submatrix p id) *ᵥ z = 0 := by
    trans x ∘ p
    · exact congrArg (· ∘ p) hz
    · exact hxp
  have hv : z = 0 := by
    rw [← Matrix.one_mulVec z,
      ← Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp),
      ← Matrix.mulVec_mulVec, hz0, Matrix.mulVec_zero]
  rw [← hz, hv, Matrix.mulVec_zero]

#print axioms g7_actual_left_representative_zero
end RectangularH3.ThirdG9
