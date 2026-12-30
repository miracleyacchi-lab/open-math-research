import FBV4QR125OfferV2_2039
import FiniteV4LastThreeDirectPaid2039

namespace RectangularH3.FBOriginalV24
open RectangularH3 RectangularH3.PaperPencil RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

theorem v4_row125_offer_of_pair1 (h1:V4LocalWitness 1):V4OrbitOffer2039 25 25 125:=by
  change ∃ mark:Fin 6↪Fin 452,
    QROriginalOrbitSeed2039 (a:=25) (b:=25) (c:=125) (R:=Fin 19) (B:=Fin 19) mark
  exact v4_qr_row125_original_offer_of_pair1 h1

theorem v4_row125_grid_of_pair1 (h1:V4LocalWitness 1):GridSpan 25 25 125 452:=
  v4_grid_25_125_of_orbit2039 (v4_row125_offer_of_pair1 h1)

def v4_row125_paid_of_pair1 (h1:V4LocalWitness 1):GridPaidSoundChecker2039 PostDPFB2039:=
  v4LiteralRow125Paid2039 (v4_row125_offer_of_pair1 h1)

#print axioms v4_row125_offer_of_pair1
#print axioms v4_row125_grid_of_pair1
#print axioms v4_row125_paid_of_pair1
end RectangularH3.FBOriginalV24
