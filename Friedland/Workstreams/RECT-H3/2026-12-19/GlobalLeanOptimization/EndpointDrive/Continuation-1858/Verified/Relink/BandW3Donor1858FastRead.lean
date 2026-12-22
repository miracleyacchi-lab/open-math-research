import Band91ArmFast941858Physical
import BandW3Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW3Donor1858FastLabel : Fin 134 := 94

theorem bandW3Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW3Physical1858A i j : ZMod 1009) = armPhysical1818 bandW3Donor1858FastLabel i j :=
  (ArmFast941858PhysicalExact i j).symm

#print axioms bandW3Donor1858FastRead
end RectangularH3.LowDeficit.BAND
