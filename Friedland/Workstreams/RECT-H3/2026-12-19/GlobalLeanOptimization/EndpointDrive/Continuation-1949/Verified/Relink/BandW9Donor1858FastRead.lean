import Band91ArmFast1001858Physical
import BandW9Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW9Donor1858FastLabel : Fin 134 := 100

theorem bandW9Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW9Physical1858A i j : ZMod 1009) = armPhysical1818 bandW9Donor1858FastLabel i j :=
  (ArmFast1001858PhysicalExact i j).symm

#print axioms bandW9Donor1858FastRead
end RectangularH3.LowDeficit.BAND
