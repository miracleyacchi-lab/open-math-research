import Band91ArmFast951858Physical
import BandW4Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW4Donor1858FastLabel : Fin 134 := 95

theorem bandW4Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW4Physical1858A i j : ZMod 1009) = armPhysical1818 bandW4Donor1858FastLabel i j :=
  (ArmFast951858PhysicalExact i j).symm

#print axioms bandW4Donor1858FastRead
end RectangularH3.LowDeficit.BAND
