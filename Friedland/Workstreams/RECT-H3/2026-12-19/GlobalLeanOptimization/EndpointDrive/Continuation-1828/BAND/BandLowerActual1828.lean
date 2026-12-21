import BandLowerPrefix1828
import UnitUpperMulVec1828
import BandPhysicalArmsComplete1552

namespace RectangularH3.BandCoordinate.Mixed1522
open Gale Matrix
open scoped BigOperators

/-- The reduced physical operator and inverse candidate are both fixed. -/
theorem donor_injective_of_lower_rows1828 (h : ∀ r, rowLowerChecked1828 r) :
    Function.Injective (donorReduced1522 L H pi eta).mulVec := by
  apply RectangularH3.mulVec_injective_of_unit_upper_product1828
    (fun x : Ot × Gt => 10*x.1.val+x.2.val) U1624 _
  intro r s hs
  change (∑ j : Dt × Qt, (canonU1624 (flatU1624 r) j : ZMod 1009) *
      donorReduced1522 L H pi eta j (s.1,s.2)) = _
  have he := h (flatU1624 r) s.1 s.2 hs
  have hEq : (10*s.1.val+s.2.val = (flatU1624 r).val) ↔ r = s := by
    constructor
    · intro hh
      change 10*s.1.val+s.2.val = 10*r.1.val+r.2.val at hh
      apply Prod.ext
      · apply Fin.ext; omega
      · apply Fin.ext; omega
    · rintro rfl; rfl
  calc
    _ = (if 10*s.1.val+s.2.val = (flatU1624 r).val then 1 else 0) := he
    _ = _ := by simp only [hEq]

#print axioms donor_injective_of_lower_rows1828
end RectangularH3.BandCoordinate.Mixed1522

namespace RectangularH3.BandCoordinate1522
theorem grid_of_lower_rows1828
    (h : ∀ r, RectangularH3.BandCoordinate.Mixed1522.rowLowerChecked1828 r) : GridSpan 13 13 95 135 :=
  grid_13_13_95_of_coordinate_1201552 (RectangularH3.BandCoordinate.Mixed1522.donor_injective_of_lower_rows1828 h)
#print axioms grid_of_lower_rows1828
end RectangularH3.BandCoordinate1522
