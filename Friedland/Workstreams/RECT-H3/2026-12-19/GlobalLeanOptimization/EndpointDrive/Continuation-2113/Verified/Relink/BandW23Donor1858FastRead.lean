import Band91ArmFast1141858Physical
import BandW23Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW23Donor1858FastLabel : Fin 134 := 114

theorem bandW23Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW23Physical1858A i j : ZMod 1009) = armPhysical1818 bandW23Donor1858FastLabel i j :=
  (ArmFast1141858PhysicalExact i j).symm

#print axioms bandW23Donor1858FastRead
end RectangularH3.LowDeficit.BAND
