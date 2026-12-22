import Band91ArmFast1071858Physical
import BandW16Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW16Donor1858FastLabel : Fin 134 := 107

theorem bandW16Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW16Physical1858A i j : ZMod 1009) = armPhysical1818 bandW16Donor1858FastLabel i j :=
  (ArmFast1071858PhysicalExact i j).symm

#print axioms bandW16Donor1858FastRead
end RectangularH3.LowDeficit.BAND
