import Band91ArmFast1191858Physical
import BandW28Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW28Donor1858FastLabel : Fin 134 := 119

theorem bandW28Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW28Physical1858A i j : ZMod 1009) = armPhysical1818 bandW28Donor1858FastLabel i j :=
  (ArmFast1191858PhysicalExact i j).symm

#print axioms bandW28Donor1858FastRead
end RectangularH3.LowDeficit.BAND
