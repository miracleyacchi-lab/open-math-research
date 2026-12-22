import Band91ArmFast1081858Physical
import BandW17Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW17Donor1858FastLabel : Fin 134 := 108

theorem bandW17Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW17Physical1858A i j : ZMod 1009) = armPhysical1818 bandW17Donor1858FastLabel i j :=
  (ArmFast1081858PhysicalExact i j).symm

#print axioms bandW17Donor1858FastRead
end RectangularH3.LowDeficit.BAND
