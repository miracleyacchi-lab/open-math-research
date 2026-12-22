import Band91ArmFast1241858Physical
import BandW33Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW33Donor1858FastLabel : Fin 134 := 124

theorem bandW33Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW33Physical1858A i j : ZMod 1009) = armPhysical1818 bandW33Donor1858FastLabel i j :=
  (ArmFast1241858PhysicalExact i j).symm

#print axioms bandW33Donor1858FastRead
end RectangularH3.LowDeficit.BAND
