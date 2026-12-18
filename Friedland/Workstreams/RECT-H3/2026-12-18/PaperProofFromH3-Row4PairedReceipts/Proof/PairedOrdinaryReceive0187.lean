import PairedSeatAssembly187
import PairedOrdinaryFrames0187
import PairedOrdinaryUnitRank0186

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split186
noncomputable section

abbrev addr0 := withSplitAddress roster coreWidth tailWidth ink

abbrev Physical0 (s : Fin 44) :=
  PhysicalMiddleSeat (c:=131) roster next addr0 midFrames0 (0 : Fin 16) (mark0 s)

theorem receiver0_of_physical (p : ∀ s : Fin 44, Physical0 s) :
    Nonempty (PairedReceiptCertificate (b:=71) (c:=131) roster next addr0 (0:Fin 16)) :=
  paired_certificate_of_physical_seats roster next addr0 midFrames0 0 noFixed
    (show Fin 87 ⊕ Fin 44 ≃ Fin 131 from finSumFinEquiv)
    mark0 slot0 incomingFits exterior0 markFits0 p

def actualSeat00 : Physical0 0 where
  matrix := unitPoly unit00 frame0 ()
  rows x j := middleRaw x (mid00 j)
  rank := unit00_local_rank frame0
  project x _ j := by
    rw [middleChart,middlePoly,midFrames0_at0]
    exact (unit00_exact_col frame0 x j).symm
  origin x z hx j :=
    ordinary_slot00_origin (middleRaw x) z (middleChart roster midFrames0 x) hx.1 hx.2 j

#print axioms receiver0_of_physical
#print axioms actualSeat00
end
end RectangularH3.SmallWide.Paired186.Ordinary
