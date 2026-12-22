import Band91ArmFast1231858Physical
import BandW32Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW32Donor1858FastLabel : Fin 134 := 123

theorem bandW32Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW32Physical1858A i j : ZMod 1009) = armPhysical1818 bandW32Donor1858FastLabel i j :=
  (ArmFast1231858PhysicalExact i j).symm

#print axioms bandW32Donor1858FastRead
end RectangularH3.LowDeficit.BAND
