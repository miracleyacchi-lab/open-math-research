import Band91ArmFast961858Physical
import BandW5Physical1858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


abbrev bandW5Donor1858FastLabel : Fin 134 := 96

theorem bandW5Donor1858FastRead (i : Fin 24) (j : Fin 35) :
    (BandW5Physical1858A i j : ZMod 1009) = armPhysical1818 bandW5Donor1858FastLabel i j :=
  (ArmFast961858PhysicalExact i j).symm

#print axioms bandW5Donor1858FastRead
end RectangularH3.LowDeficit.BAND
