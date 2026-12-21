import BandC12Tile01331
import BandC12Tile11331
import BandC12Tile21331
import BandC12Tile31331
import BandC12Tile41331
import BandC12Tile51331
import BandC12Tile61331
import BandC12Tile71331
import BandC12Tile81331
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
theorem c12_actual_words1331 (j : Fin 34) :
  win0CRead 12 j = (c12Words1331 j : ZMod 1009) := by
  fin_cases j
  · exact c12_tile0_1331 0
  · exact c12_tile0_1331 1
  · exact c12_tile0_1331 2
  · exact c12_tile0_1331 3
  · exact c12_tile1_1331 0
  · exact c12_tile1_1331 1
  · exact c12_tile1_1331 2
  · exact c12_tile1_1331 3
  · exact c12_tile2_1331 0
  · exact c12_tile2_1331 1
  · exact c12_tile2_1331 2
  · exact c12_tile2_1331 3
  · exact c12_tile3_1331 0
  · exact c12_tile3_1331 1
  · exact c12_tile3_1331 2
  · exact c12_tile3_1331 3
  · exact c12_tile4_1331 0
  · exact c12_tile4_1331 1
  · exact c12_tile4_1331 2
  · exact c12_tile4_1331 3
  · exact c12_tile5_1331 0
  · exact c12_tile5_1331 1
  · exact c12_tile5_1331 2
  · exact c12_tile5_1331 3
  · exact c12_tile6_1331 0
  · exact c12_tile6_1331 1
  · exact c12_tile6_1331 2
  · exact c12_tile6_1331 3
  · exact c12_tile7_1331 0
  · exact c12_tile7_1331 1
  · exact c12_tile7_1331 2
  · exact c12_tile7_1331 3
  · exact c12_tile8_1331 0
  · exact c12_tile8_1331 1
#print axioms c12_actual_words1331
end RectangularH3.LowDeficit.BAND
