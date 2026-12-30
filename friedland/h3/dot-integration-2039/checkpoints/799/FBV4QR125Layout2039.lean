import FBV4ToQRLocalWitnessV2_2039
import QRRegularLayoutDataV2_2039

namespace RectangularH3.FBOriginalV24
open RectangularH3.FAOriginalQR2039
noncomputable section

def v4QR125Shapes:QRRegularShapes2039:=⟨4,28,1,5,1,5⟩

theorem v4QR125Counts:
    QRRegularCountsOK2039 v4QR125Shapes 25 25 452 6 1 0:=by
  decide +kernel

def v4QR125Layout:QRLayout2039 25 25 452 6 (1+0):=
  qrRegularLayout2039 v4QR125Shapes v4QR125Counts

theorem v4QR125Free:∀i,0<v4QR125Layout.width i-qrMarked2039 i:=
  qrRegularLayoutFree2039 v4QR125Shapes v4QR125Counts

def v4QR125BlockId : QRBlock 6 (1+0)→V4BlockIndex 0
  | .inl j=>⟨j.val,by
      change j.val<7
      have h:=j.isLt
      omega⟩
  | .inr j=>⟨6+j.val,by
      change 6+j.val<7
      have h:=j.isLt
      omega⟩

theorem v4QR125_raw_read:∀i j:QRBlock 6 (1+0),
    qrLayoutPairKey2039 v4QR125Layout i j=
      (v4QRSpec (v4pairDispatch 0 (v4QR125BlockId i) (v4QR125BlockId j))).raw:=by
  decide +kernel

theorem v4QR125_pair_spec_eq (i j:QRBlock 6 (1+0)):
    qrLayoutPairSpec2039 v4QR125Layout (by decide) v4QR125Free i j=
      v4QRSpec (v4pairDispatch 0 (v4QR125BlockId i) (v4QR125BlockId j)):=by
  apply QRPairSpec2039.raw_inj
  rw [qrLayoutPairSpec_raw2039]
  exact v4QR125_raw_read i j

#print axioms v4QR125Counts
#print axioms v4QR125Free
#print axioms v4QR125_raw_read
#print axioms v4QR125_pair_spec_eq
end
end RectangularH3.FBOriginalV24
