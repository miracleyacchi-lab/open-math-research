import FiveCorePolesRadial

namespace RectangularH3.FiveCorePoles
open Matrix

/-- A certified maximal submatrix suffices even when the literal augmented
radial array contains redundant rows: retain the whole span, not just the
span of the pivot subset. -/
theorem reserve_quotient_exact_of_selected {J N I K : Type*}
    [Fintype J] [Fintype N] [Fintype I] [Fintype K]
    [DecidableEq I] [DecidableEq K]
    (A : Matrix J N ℤ) (F : Matrix K N ℤ)
    (rows : I → J) (cols : I → N) (inv : Matrix I I (ZMod 1009))
    (hInv : inv * (A.map (Int.castRingHom (ZMod 1009))).submatrix rows cols = 1)
    (hF : Function.Surjective (overC F).mulVec)
    (hzero : A * Fᵀ = 0)
    (hsize : Fintype.card I + Fintype.card K = Fintype.card N) :
    LinearMap.range (overC Aᵀ).mulVecLin = LinearMap.ker (overC F).mulVecLin := by
  let P : Matrix I N ℤ := A.submatrix rows id
  have hPinj : Function.Injective (overC Pᵀ).mulVec := by
    apply radial_injective_of_mod_cols P cols inv
    exact hInv
  have hPzero : P * Fᵀ = 0 := by
    ext i k
    simpa only [P, Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.zero_apply] using
      (congrFun (congrFun hzero (rows i)) k)
  have hP := quotient_exact_of_checked_radial P F hPinj hF hPzero hsize
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    have ht : F * Aᵀ = 0 := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero]
        using congrArg Matrix.transpose hzero
    have hz : overC F * overC Aᵀ = 0 := by
      rw [overC, overC, ← Matrix.map_mul, ht, Matrix.map_zero]
      exact (Int.castRingHom ℂ).map_zero
    change ((overC F).mulVecLin.comp (overC Aᵀ).mulVecLin) v = 0
    rw [← Matrix.mulVecLin_mul, hz, Matrix.mulVecLin_zero]
    rfl
  · rw [← hP, Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨rows i, rfl⟩

#print axioms reserve_quotient_exact_of_selected
end RectangularH3.FiveCorePoles
