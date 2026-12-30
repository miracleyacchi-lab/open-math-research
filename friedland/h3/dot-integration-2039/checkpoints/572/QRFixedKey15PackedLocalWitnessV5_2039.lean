import QRFixedKey15PhysicalAFrom14V1_2039
import QRFixedKey15PhysicalBV3_2039
import QRFixedKey15PhysicalPackedEntriesV3_2039
import QRFixedKey15CompactInverseFinalV5_2039
namespace RectangularH3.FAOriginalQR2039.FixedKey15
open Matrix RectangularH3.FBOriginalV24 RectangularH3.FAOriginalQR2039.FixedKey15Packed
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
def cert : QRProjectedCertificate2039 (W:=Fin 8) (G:=Fin 14)
    (qrIntegerA factors) (qrIntegerB factors)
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
  flatten := flatEquiv
  Cproj := natZMatrix 1009 Mnat
  Cinv := IMInv
  entries := entries
  cinv := inverseOriginal
theorem localWitness : QRLocalWitness2039 p := qr_integer_localWitness2039 factors pick cert
#print axioms cert
#print axioms localWitness
end
end RectangularH3.FAOriginalQR2039.FixedKey15
