import BandCoordinateGrid1522
import BandPhysicalArm951522
import GaleDonorElimination1522
import BandPhysicalMark11552
import BandPhysicalMark21552
import BandPhysicalMark31552
import BandPhysicalMark41552
import BandPhysicalMark51552
import BandPhysicalMark61552
import BandPhysicalMark71552
import BandPhysicalMark81552
import BandPhysicalMark91552
import BandPhysicalMark101552
import BandPhysicalMark111552
import BandPhysicalMark121552
import BandPhysicalMark131552
import BandPhysicalMark141552
import BandPhysicalMark151552
import BandPhysicalMark161552
namespace RectangularH3.BandCoordinate1522
open RectangularH3.Gale RectangularH3.BandCoordinate1458 RectangularH3.BandCoordinate.Mixed1522
open RectangularH3.BandPilotGale Matrix
theorem arms_complete1552 (t : Big) (z : Fin 34 → ZMod 1009)
    (hz : armsZero1422 rawX rawY (mark1532 t) (fun j i => fullN.mulVec z (j,i))) :
    ∃ w, z = (H t).mulVec w := by
  cases t with
  | inl i =>
    fin_cases i
    · exact actual_mark95_arm_containment1522 z hz
    · exact actual_mark1_arm_containment1552 z hz
    · exact actual_mark2_arm_containment1552 z hz
    · exact actual_mark3_arm_containment1552 z hz
    · exact actual_mark4_arm_containment1552 z hz
  | inr i =>
    fin_cases i
    · exact actual_mark5_arm_containment1552 z hz
    · exact actual_mark6_arm_containment1552 z hz
    · exact actual_mark7_arm_containment1552 z hz
    · exact actual_mark8_arm_containment1552 z hz
    · exact actual_mark9_arm_containment1552 z hz
    · exact actual_mark10_arm_containment1552 z hz
    · exact actual_mark11_arm_containment1552 z hz
    · exact actual_mark12_arm_containment1552 z hz
    · exact actual_mark13_arm_containment1552 z hz
    · exact actual_mark14_arm_containment1552 z hz
    · exact actual_mark15_arm_containment1552 z hz
    · exact actual_mark16_arm_containment1552 z hz

theorem grid_13_13_95_of_coordinate_mixed1552
    (hRed : Function.Injective (galeReduced1422 lInt H).mulVec) : GridSpan 13 13 95 135 :=
  grid_13_13_95_of_coordinate_arms1522 H arms_complete1552 hRed
theorem grid_13_13_95_of_coordinate_1201552
    (h : Function.Injective (donorReduced1522 lInt H pi eta).mulVec) : GridSpan 13 13 95 135 :=
  grid_13_13_95_of_coordinate_mixed1552 (galeReduced_inj_of_donorReduced1522 lInt H pi eta hL hPi h)
#print axioms grid_13_13_95_of_coordinate_1201552
#print axioms arms_complete1552
#print axioms grid_13_13_95_of_coordinate_mixed1552
end RectangularH3.BandCoordinate1522
