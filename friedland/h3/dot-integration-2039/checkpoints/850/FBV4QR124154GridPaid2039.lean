import FBV4QR124154Offer2039
import FiniteV4LastThreeDirectPaid2039
import FBV4DistinctPair1OriginalFinalV5_2039

namespace RectangularH3.FBOriginalV24
open RectangularH3 RectangularH3.PaperPencil RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

theorem v4_row124_offer_pending (h5:V4LocalWitness 5)
    (h6:V4LocalWitness 6):V4OrbitOffer2039 25 25 124:=by
  change ∃ mark:Fin 6↪Fin 451,
    QROriginalOrbitSeed2039 (a:=25) (b:=25) (c:=124) (R:=Fin 19) (B:=Fin 19) mark
  exact v4_qr_row124_original_offer_pending v4_local_pair1_distinct_structural2039 h5 h6

theorem v4_row124_grid_pending (h5:V4LocalWitness 5)
    (h6:V4LocalWitness 6):GridSpan 25 25 124 451:=
  v4_grid_25_124_of_orbit2039 (v4_row124_offer_pending h5 h6)

def v4_row124_paid_pending (h5:V4LocalWitness 5)
    (h6:V4LocalWitness 6):GridPaidSoundChecker2039 PostDPFB2039:=
  v4LiteralRow124Paid2039 (v4_row124_offer_pending h5 h6)

theorem v4_row154_offer_pending (h8:V4LocalWitness 8) (h9:V4LocalWitness 9)
    (h10:V4LocalWitness 10) (h11:V4LocalWitness 11):V4OrbitOffer2039 27 27 154:=by
  change ∃ mark:Fin 6↪Fin 545,
    QROriginalOrbitSeed2039 (a:=27) (b:=27) (c:=154) (R:=Fin 21) (B:=Fin 21) mark
  exact v4_qr_row154_original_offer_pending h8 h9 h10 h11

theorem v4_row154_grid_pending (h8:V4LocalWitness 8) (h9:V4LocalWitness 9)
    (h10:V4LocalWitness 10) (h11:V4LocalWitness 11):GridSpan 27 27 154 545:=
  v4_grid_27_154_of_orbit2039 (v4_row154_offer_pending h8 h9 h10 h11)

def v4_row154_paid_pending (h8:V4LocalWitness 8) (h9:V4LocalWitness 9)
    (h10:V4LocalWitness 10) (h11:V4LocalWitness 11):GridPaidSoundChecker2039 PostDPFB2039:=
  v4LiteralRow154Paid2039 (v4_row154_offer_pending h8 h9 h10 h11)

#print axioms v4_row124_offer_pending
#print axioms v4_row124_grid_pending
#print axioms v4_row124_paid_pending
#print axioms v4_row154_offer_pending
#print axioms v4_row154_grid_pending
#print axioms v4_row154_paid_pending
end RectangularH3.FBOriginalV24
