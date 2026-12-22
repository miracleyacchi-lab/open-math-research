import Band91ArmFast1211858Physical
import BandW30Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW30Donor1858FastLabel : Fin 134 := 121

theorem bandW30Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW30Physical1858A i j : ZMod 1009) = armPhysical1818 bandW30Donor1858FastLabel i j :=
  (ArmFast1211858PhysicalExact i j).symm

#print axioms bandW30Donor1858FastRead
end RectangularH3.LowDeficit.BAND
