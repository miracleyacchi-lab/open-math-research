import BandLowerActual1828
import BandGroupLower0To81828
import BandGroupLower8To241828
import BandGroupLower24To381828
import BandGroupLower38To481854
import BandGroupLower48To601828
import BandGroupLower60To721828
import BandGroupLower72To881828
import BandGroupLower88To1041828
import BandGroupLower104To1201828
namespace RectangularH3.BandCoordinate.Mixed1522
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000
theorem all_lower_rows1854 (r : Fin 120) : rowLowerChecked1828 r := by
  by_cases h8 : r.val < 8
  · exact rowsLower0to8_1828 r h8
  by_cases h24 : r.val < 24
  · exact rowsLower8to24_1828 r (by omega) h24
  by_cases h38 : r.val < 38
  · exact rowsLower24to38_1828 r (by omega) h38
  by_cases h48 : r.val < 48
  · exact rowsLower38to48_1854 r (by omega) h48
  by_cases h60 : r.val < 60
  · exact rowsLower48to60_1828 r (by omega) h60
  by_cases h72 : r.val < 72
  · exact rowsLower60to72_1828 r (by omega) h72
  by_cases h88 : r.val < 88
  · exact rowsLower72to88_1828 r (by omega) h88
  by_cases h104 : r.val < 104
  · exact rowsLower88to104_1828 r (by omega) h104
  exact rowsLower104to120_1828 r (by omega) r.isLt

#print axioms all_lower_rows1854
end RectangularH3.BandCoordinate.Mixed1522
namespace RectangularH3.BandCoordinate1522
theorem grid_13_13_95_lower1854 : GridSpan 13 13 95 135 :=
  grid_of_lower_rows1828 RectangularH3.BandCoordinate.Mixed1522.all_lower_rows1854
#print axioms grid_13_13_95_lower1854
end RectangularH3.BandCoordinate1522
