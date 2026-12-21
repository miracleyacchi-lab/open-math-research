import BandTrueTileArithmetic1552
import BandTrueTileRead01552
import BandTrueTileRead11552
import BandTrueTileRead21552
import BandTrueTileRead31552
import BandTrueTileRead41552

namespace RectangularH3.BandCoordinate.Mixed1522.TrueTile
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem actual_BAND_left_inverse_tile1552 (i k : Fin 4) :
    (∑ j : Dt × Qt, (uu i j : ZMod 1009) *
      donorReduced1522 L H pi eta j (col k)) = (target4 i k : ZMod 1009) := by
  have hr (j : Dt × Qt) : donorReduced1522 L H pi eta j (col k) = (rr j k : ZMod 1009) := by
    rcases j with ⟨d,q⟩
    fin_cases d
    · exact (read0 q k).symm
    · exact (read1 q k).symm
    · exact (read2 q k).symm
    · exact (read3 q k).symm
    · exact (read4 q k).symm
  simp_rw [hr]
  exact arithmetic4 i k
#print axioms actual_BAND_left_inverse_tile1552

end RectangularH3.BandCoordinate.Mixed1522.TrueTile
