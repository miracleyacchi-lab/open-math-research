import G29Singleton74Surjective
import G29Singleton74Allowed
import G29LiteralCoordinateSurj

namespace RectangularH3.External.G29
open RectangularH3.Packet Matrix
noncomputable section

/-- An actual witness on the literal block. The same recipe can be
consumed by the full roster whenever its two checked star slots agree. -/
theorem block74_witness :
    ∃ x y, Function.Surjective (wideBlock classify (37 : Fin 38) rows74 x y).mulVec :=
  ⟨x74, y74, surjective_of_literal_coordinate_rows _ cell74 point74 point_cell74 entry74⟩

theorem block74_legal_witness {P : ListOf 608 75}
    (h363 : P 363 = axis 74) (h594 : P 594 = axis 74) :
    (∀ i, WideBlockAllowed owner P exp01 (rows74 i)) ∧
    (∀ i k, classify k ≠ (37 : Fin 38) → (rows74 i).2 k = 0) ∧
    ∃ x y, Function.Surjective (wideBlock classify (37 : Fin 38) rows74 x y).mulVec :=
  ⟨rows74_allowed h363 h594, rows74_support, block74_witness⟩

#print axioms block74_witness
#print axioms block74_legal_witness
end
end RectangularH3.External.G29
