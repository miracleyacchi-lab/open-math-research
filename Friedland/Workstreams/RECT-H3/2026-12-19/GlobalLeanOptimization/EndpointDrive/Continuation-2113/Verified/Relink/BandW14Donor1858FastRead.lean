import Band91ArmFast1051858Physical
import BandW14Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW14Donor1858FastLabel : Fin 134 := 105

theorem bandW14Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW14Physical1858A i j : ZMod 1009) = armPhysical1818 bandW14Donor1858FastLabel i j :=
  (ArmFast1051858PhysicalExact i j).symm

#print axioms bandW14Donor1858FastRead
end RectangularH3.LowDeficit.BAND
