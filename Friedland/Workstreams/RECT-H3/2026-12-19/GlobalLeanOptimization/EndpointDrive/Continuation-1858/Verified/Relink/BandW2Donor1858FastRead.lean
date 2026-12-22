import Band91ArmFast931858Physical
import BandW2Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW2Donor1858FastLabel : Fin 134 := 93

theorem bandW2Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW2Physical1858A i j : ZMod 1009) = armPhysical1818 bandW2Donor1858FastLabel i j :=
  (ArmFast931858PhysicalExact i j).symm

#print axioms bandW2Donor1858FastRead
end RectangularH3.LowDeficit.BAND
