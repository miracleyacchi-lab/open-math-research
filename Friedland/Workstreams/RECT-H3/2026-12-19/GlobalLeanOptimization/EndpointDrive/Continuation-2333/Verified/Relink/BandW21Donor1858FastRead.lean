import Band91ArmFast1121858Physical
import BandW21Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW21Donor1858FastLabel : Fin 134 := 112

theorem bandW21Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW21Physical1858A i j : ZMod 1009) = armPhysical1818 bandW21Donor1858FastLabel i j :=
  (ArmFast1121858PhysicalExact i j).symm

#print axioms bandW21Donor1858FastRead
end RectangularH3.LowDeficit.BAND
