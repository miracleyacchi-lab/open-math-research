import Band91ArmFast1061858Physical
import BandW15Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW15Donor1858FastLabel : Fin 134 := 106

theorem bandW15Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW15Physical1858A i j : ZMod 1009) = armPhysical1818 bandW15Donor1858FastLabel i j :=
  (ArmFast1061858PhysicalExact i j).symm

#print axioms bandW15Donor1858FastRead
end RectangularH3.LowDeficit.BAND
