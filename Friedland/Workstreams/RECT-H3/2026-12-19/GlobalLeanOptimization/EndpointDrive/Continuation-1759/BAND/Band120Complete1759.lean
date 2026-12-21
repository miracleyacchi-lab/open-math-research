import BandRowGroup0To81703
import BandRowGroup8To241703
import BandRowGroup24To401759
import BandRowGroup40To561703
import BandRowGroup56To721703
import BandRowGroup72To881703
import BandRowGroup88To1041703
import BandRowGroup104To1201703

namespace RectangularH3.BandCoordinate.Mixed1522
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000
theorem all_inverse_rows1759 (r : Fin 120) : rowChecked1624 r := by
  by_cases h8 : r.val < 8
  · exact rows_0_8_1703 r h8
  by_cases h24 : r.val < 24
  · exact rows_8_24_1703 r (by omega) h24
  by_cases h40 : r.val < 40
  · exact rows_24_40_1759 r (by omega) h40
  by_cases h56 : r.val < 56
  · exact rows_40_56_1703 r (by omega) h56
  by_cases h72 : r.val < 72
  · exact rows_56_72_1703 r (by omega) h72
  by_cases h88 : r.val < 88
  · exact rows_72_88_1703 r (by omega) h88
  by_cases h104 : r.val < 104
  · exact rows_88_104_1703 r (by omega) h104
  exact rows_104_120_1703 r (by omega) r.isLt

theorem band_donor_injective1759 :
    Function.Injective (Gale.donorReduced1522 L H pi eta).mulVec :=
  donor_injective_of_rows1624 all_inverse_rows1759

#print axioms band_donor_injective1759
end RectangularH3.BandCoordinate.Mixed1522
