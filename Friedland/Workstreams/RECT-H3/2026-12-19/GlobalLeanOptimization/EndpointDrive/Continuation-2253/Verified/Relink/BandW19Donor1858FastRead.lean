import Band91ArmFast1101858Physical
import BandW19Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW19Donor1858FastLabel : Fin 134 := 110

theorem bandW19Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW19Physical1858A i j : ZMod 1009) = armPhysical1818 bandW19Donor1858FastLabel i j :=
  (ArmFast1101858PhysicalExact i j).symm

#print axioms bandW19Donor1858FastRead
end RectangularH3.LowDeficit.BAND
