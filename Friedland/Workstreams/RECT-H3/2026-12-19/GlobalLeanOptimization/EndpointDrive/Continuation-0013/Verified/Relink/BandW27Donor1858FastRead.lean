import Band91ArmFast1181858Physical
import BandW27Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW27Donor1858FastLabel : Fin 134 := 118

theorem bandW27Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW27Physical1858A i j : ZMod 1009) = armPhysical1818 bandW27Donor1858FastLabel i j :=
  (ArmFast1181858PhysicalExact i j).symm

#print axioms bandW27Donor1858FastRead
end RectangularH3.LowDeficit.BAND
