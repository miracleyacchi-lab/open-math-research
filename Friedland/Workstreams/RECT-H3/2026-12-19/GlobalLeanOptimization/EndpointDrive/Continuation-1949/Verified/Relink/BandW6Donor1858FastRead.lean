import Band91ArmFast971858Physical
import BandW6Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW6Donor1858FastLabel : Fin 134 := 97

theorem bandW6Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW6Physical1858A i j : ZMod 1009) = armPhysical1818 bandW6Donor1858FastLabel i j :=
  (ArmFast971858PhysicalExact i j).symm

#print axioms bandW6Donor1858FastRead
end RectangularH3.LowDeficit.BAND
