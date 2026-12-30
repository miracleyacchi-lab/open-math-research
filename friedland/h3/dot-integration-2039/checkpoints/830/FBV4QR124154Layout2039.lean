import FBV4ToQRLocalWitnessV2_2039
import QRRegularLayoutDataV2_2039

namespace RectangularH3.FBOriginalV24
open RectangularH3.FAOriginalQR2039
noncomputable section

def v4QR124Shapes:QRRegularShapes2039:=⟨4,28,1,6,1,6⟩

theorem v4QR124Counts:
    QRRegularCountsOK2039 v4QR124Shapes 25 25 451 6 1 0:=by
  decide +kernel

def v4QR124Layout:QRLayout2039 25 25 451 6 (1+0):=
  qrRegularLayout2039 v4QR124Shapes v4QR124Counts

theorem v4QR124Free:∀i,0<v4QR124Layout.width i-qrMarked2039 i:=
  qrRegularLayoutFree2039 v4QR124Shapes v4QR124Counts

def v4QR124BlockId : QRBlock 6 (1+0)→V4BlockIndex 1
  | .inl j=>⟨j.val,by
      change j.val<7
      have h:=j.isLt
      omega⟩
  | .inr j=>⟨6+j.val,by
      change 6+j.val<7
      have h:=j.isLt
      omega⟩

theorem v4QR124_raw_read:∀i j:QRBlock 6 (1+0),
    qrLayoutPairKey2039 v4QR124Layout i j=
      (v4QRSpec (v4pairDispatch 1 (v4QR124BlockId i) (v4QR124BlockId j))).raw:=by
  decide +kernel

theorem v4QR124_pair_spec_eq (i j:QRBlock 6 (1+0)):
    qrLayoutPairSpec2039 v4QR124Layout (by decide) v4QR124Free i j=
      v4QRSpec (v4pairDispatch 1 (v4QR124BlockId i) (v4QR124BlockId j)):=by
  apply QRPairSpec2039.raw_inj
  rw [qrLayoutPairSpec_raw2039]
  exact v4QR124_raw_read i j

def v4QR154Shapes:QRRegularShapes2039:=⟨4,29,1,3,1,4⟩

theorem v4QR154Counts:
    QRRegularCountsOK2039 v4QR154Shapes 27 27 545 6 2 1:=by
  decide +kernel

def v4QR154Layout:QRLayout2039 27 27 545 6 (2+1):=
  qrRegularLayout2039 v4QR154Shapes v4QR154Counts

theorem v4QR154Free:∀i,0<v4QR154Layout.width i-qrMarked2039 i:=
  qrRegularLayoutFree2039 v4QR154Shapes v4QR154Counts

def v4QR154BlockId : QRBlock 6 (2+1)→V4BlockIndex 2
  | .inl j=>⟨j.val,by
      change j.val<9
      have h:=j.isLt
      omega⟩
  | .inr j=>⟨6+j.val,by
      change 6+j.val<9
      have h:=j.isLt
      omega⟩

theorem v4QR154_raw_read:∀i j:QRBlock 6 (2+1),
    qrLayoutPairKey2039 v4QR154Layout i j=
      (v4QRSpec (v4pairDispatch 2 (v4QR154BlockId i) (v4QR154BlockId j))).raw:=by
  decide +kernel

theorem v4QR154_pair_spec_eq (i j:QRBlock 6 (2+1)):
    qrLayoutPairSpec2039 v4QR154Layout (by decide) v4QR154Free i j=
      v4QRSpec (v4pairDispatch 2 (v4QR154BlockId i) (v4QR154BlockId j)):=by
  apply QRPairSpec2039.raw_inj
  rw [qrLayoutPairSpec_raw2039]
  exact v4QR154_raw_read i j

#print axioms v4QR124Counts
#print axioms v4QR124Free
#print axioms v4QR124_raw_read
#print axioms v4QR124_pair_spec_eq
#print axioms v4QR154Counts
#print axioms v4QR154Free
#print axioms v4QR154_raw_read
#print axioms v4QR154_pair_spec_eq
end
end RectangularH3.FBOriginalV24
