import QRFixedKey03SplitAFrom02V1_2039
import QRFixedKey03SplitBV7_2039
import QRFixedKey03SplitEntriesV8_2039
import QRFixedKey03MediumInverseFinalV1_2039
namespace RectangularH3.FAOriginalQR2039.FixedKey03
open Matrix RectangularH3.FBOriginalV24
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def cert : QRProjectedCertificate2039 (W:=Fin 3) (G:=Fin 14) (qrIntegerA factors) (qrIntegerB factors)
    (fun h=>qrIntegerV factors (pick h)) (fun h=>qrIntegerW factors (pick h)) where
  J := J
  F := F
  pA := pa
  fA := fa
  pB := pb
  fB := fb
  coverA := coverA
  coverB := coverB
  annA := annA
  annB := annB
  idA := idA
  idB := idB
  invA := invA
  invB := invB
  pivA := pivA
  pivB := pivB
  flatten := flat
  Cproj := M
  Cinv := Minv
  entries := entries
  cinv := cinv
theorem localWitness : QRLocalWitness2039 p := qr_integer_localWitness2039 factors pick cert
#print axioms cert
#print axioms localWitness
end
end RectangularH3.FAOriginalQR2039.FixedKey03
