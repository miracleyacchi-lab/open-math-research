import BandTrueTileData1552

namespace RectangularH3.BandCoordinate.Mixed1522.TrueTile
open Gale Matrix RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem read4 : ∀ (q : Qt) (k : Fin 4),
    (rr (4,q) k : ZMod 1009) = donorReduced1522 L H pi eta (4,q) (col k) := by
  decide +kernel
#print axioms read4

end RectangularH3.BandCoordinate.Mixed1522.TrueTile
