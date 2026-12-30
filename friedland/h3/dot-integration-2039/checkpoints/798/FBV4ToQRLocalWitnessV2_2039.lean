import FBV4ToQRLocalEntriesV4_2039
import FBV4LocalSelectedIntoFull
namespace RectangularH3.FBOriginalV24
open FAOriginalQR2039 Matrix
noncomputable section
theorem v4ToQRLocalWitness (p:Fin 19) (h:V4LocalWitness p):QRLocalWitness2039 (v4QRSpec p):=by
  classical
  obtain ⟨D,hD⟩:=h
  let E:=v4ToQRFactors p D
  refine ⟨E,?_⟩
  exact v4_selected_into_full_ambient
    (qrlocalA (v4QRSpec p) E) (qrlocalB (v4QRSpec p) E) (qrlocalCorr (v4QRSpec p) E)
    (v4localA p D) (v4localB p D) (v4localCorr p D)
    (v4ToQRLabel p) (v4ToQR_aRead p D) (v4ToQR_bRead p D) (v4ToQR_cRead p D)
    (augmentMatrix_formula_of_surjective _ _ _ hD)
#print axioms v4ToQRLocalWitness
end
end RectangularH3.FBOriginalV24
