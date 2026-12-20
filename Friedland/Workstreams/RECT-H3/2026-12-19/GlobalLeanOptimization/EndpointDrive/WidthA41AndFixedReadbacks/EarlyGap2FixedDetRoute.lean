import EarlyGap2LocalDetTransfer
import Gap2PackedTilesFinal

namespace RectangularH3.Gap2Legacy
noncomputable section

/-- Attach the fixed checked 61-square minor to a candidate from the physical lift.
There is no determinant computation in characteristic zero. -/
theorem fixedLeading_det_of_readback
    (A : Matrix (Fin 61) (Fin 61) Gap2Local)
    (C : Matrix (Fin 61) (Fin 61) ℂ)
    (hred : ∀ i j, gap2Residue (A i j) = leading i j)
    (hreal : ∀ i j, gap2Complex (A i j) = C i j) :
    C.det ≠ 0 := by
  have red : A.map gap2Residue = leading := Matrix.ext hred
  have real : A.map gap2Complex = C := Matrix.ext hreal
  rw [← real]
  exact gap2_det_complex_of_residue A (red.symm ▸ tiles_det_ne_zero)

/-- Use equations over the residue field to check a localized division;
the denominator proof is a unit condition, not a cast from the residue field. -/
theorem gap2_residue_mk_spec (x : ℤ) (y : gap2Denoms) (v : ZMod 1009) :
    gap2Residue (IsLocalization.mk' Gap2Local x y) = v ↔
      (x : ZMod 1009) = ((y : ℤ) : ZMod 1009) * v :=
  IsLocalization.lift_mk'_spec (M := gap2Denoms) _ x v y

/-- The same division is read back on the complex chart by its multiplicative
equation. A single localized antecedent fixes both specializations. -/
theorem gap2_complex_mk_spec (x : ℤ) (y : gap2Denoms) (v : ℂ) :
    gap2Complex (IsLocalization.mk' Gap2Local x y) = v ↔
      (x : ℂ) = ((y : ℤ) : ℂ) * v :=
  IsLocalization.lift_mk'_spec (M := gap2Denoms) _ x v y

#print axioms fixedLeading_det_of_readback
#print axioms gap2_residue_mk_spec
#print axioms gap2_complex_mk_spec
end
end RectangularH3.Gap2Legacy
