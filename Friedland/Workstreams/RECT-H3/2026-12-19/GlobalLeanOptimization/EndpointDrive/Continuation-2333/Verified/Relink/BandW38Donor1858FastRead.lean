import Band91ArmFast1291858Physical
import BandW38Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW38Donor1858FastLabel : Fin 134 := 129

theorem bandW38Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW38Physical1858A i j : ZMod 1009) = armPhysical1818 bandW38Donor1858FastLabel i j :=
  (ArmFast1291858PhysicalExact i j).symm

#print axioms bandW38Donor1858FastRead
end RectangularH3.LowDeficit.BAND
