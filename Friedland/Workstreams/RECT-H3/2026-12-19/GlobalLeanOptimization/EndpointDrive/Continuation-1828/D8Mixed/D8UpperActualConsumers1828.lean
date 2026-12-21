import UnitUpperMulVec1828
import D8SmallMixedData1552
import D8LargePivotFromExistingArms1624
open scoped BigOperators

namespace RectangularH3.D8Coordinate.Small1552
open Gale Matrix
def lexKey1828 (i : Ot × Gt) : Nat := 8*i.1.val+i.2.val

theorem smallGale_injective_of_lower_cells1828
    (U : Matrix (Ot × Gt) (Dt × Qt) GaleF1422)
    (h : ∀ i j, lexKey1828 j ≤ lexKey1828 i →
      (∑ l : Dt × Qt, U i l * donorReduced1522 L H pi eta l j) =
        if i=j then 1 else 0) :
    Function.Injective (galeReduced1422 L H).mulVec :=
  galeReduced_inj_of_donorReduced1522 L H pi eta hL hPi
    (mulVec_injective_of_unit_upper_product1828 lexKey1828 U
      (donorReduced1522 L H pi eta) h)

#print axioms smallGale_injective_of_lower_cells1828
end RectangularH3.D8Coordinate.Small1552

namespace RectangularH3.D8Coordinate.Large1624
open Gale Matrix
def lexKey1828 (i : Ot × Gt) : Nat := 8*i.1.val+i.2.val

theorem largeGale_injective_of_lower_cells1828
    (U : Matrix (Ot × Gt) (Dt × Qt) GaleF1422)
    (h : ∀ i j, lexKey1828 j ≤ lexKey1828 i →
      (∑ l : Dt × Qt, U i l * donorReduced1522 L H pi eta l j) =
        if i=j then 1 else 0) :
    Function.Injective (galeReduced1422 L H).mulVec :=
  galeReduced_inj_of_donorReduced1522 L H pi eta hL hPi_from_existing_arm_normalizations1624
    (mulVec_injective_of_unit_upper_product1828 lexKey1828 U
      (donorReduced1522 L H pi eta) h)

#print axioms largeGale_injective_of_lower_cells1828
end RectangularH3.D8Coordinate.Large1624
