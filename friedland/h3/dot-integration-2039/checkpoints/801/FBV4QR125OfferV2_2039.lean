import FBV4QR125Layout2039
import QRLayoutOrbitOfferV4_2039
import FBV4Row125LocalOfPair1_2039

namespace RectangularH3.FBOriginalV24
open RectangularH3.FAOriginalQR2039 RectangularH3.PaperPencil

theorem v4_qr_row125_original_offer_of_pair1 (h1:V4LocalWitness 1):
    ∃ mark:Fin 6↪Fin 452,
      QROriginalOrbitSeed2039 (a:=25) (b:=25) (c:=125)
        (R:=Fin 19) (B:=Fin 19) mark :=by
  have hk:2≤(6:Nat):=by decide
  have localWitness:∀i j:QRBlock 6 (1+0),
      QRLocalWitness2039 (qrLayoutPairSpec2039 v4QR125Layout hk v4QR125Free i j):=by
    intro i j
    rw [v4QR125_pair_spec_eq i j]
    exact v4ToQRLocalWitness _
      (v4_row125_local_of_pair1 h1 (v4QR125BlockId i) (v4QR125BlockId j))
  exact qrLayoutOrbitOffer2039 (c:=125) v4QR125Layout hk v4QR125Free (by decide) localWitness

#print axioms v4_qr_row125_original_offer_of_pair1
end RectangularH3.FBOriginalV24
