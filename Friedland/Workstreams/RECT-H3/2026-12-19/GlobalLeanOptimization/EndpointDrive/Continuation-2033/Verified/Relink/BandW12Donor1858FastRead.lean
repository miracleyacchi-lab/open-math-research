import Band91ArmFast1031858Physical
import BandW12Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW12Donor1858FastLabel : Fin 134 := 103

theorem bandW12Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW12Physical1858A i j : ZMod 1009) = armPhysical1818 bandW12Donor1858FastLabel i j :=
  (ArmFast1031858PhysicalExact i j).symm

#print axioms bandW12Donor1858FastRead
end RectangularH3.LowDeficit.BAND
