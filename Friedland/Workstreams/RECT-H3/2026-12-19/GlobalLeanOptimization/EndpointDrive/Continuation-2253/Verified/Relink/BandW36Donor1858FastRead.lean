import Band91ArmFast1271858Physical
import BandW36Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW36Donor1858FastLabel : Fin 134 := 127

theorem bandW36Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW36Physical1858A i j : ZMod 1009) = armPhysical1818 bandW36Donor1858FastLabel i j :=
  (ArmFast1271858PhysicalExact i j).symm

#print axioms bandW36Donor1858FastRead
end RectangularH3.LowDeficit.BAND
