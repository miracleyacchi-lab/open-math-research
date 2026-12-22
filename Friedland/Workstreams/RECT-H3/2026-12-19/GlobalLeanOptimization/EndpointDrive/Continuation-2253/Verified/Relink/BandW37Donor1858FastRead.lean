import Band91ArmFast1281858Physical
import BandW37Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW37Donor1858FastLabel : Fin 134 := 128

theorem bandW37Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW37Physical1858A i j : ZMod 1009) = armPhysical1818 bandW37Donor1858FastLabel i j :=
  (ArmFast1281858PhysicalExact i j).symm

#print axioms bandW37Donor1858FastRead
end RectangularH3.LowDeficit.BAND
